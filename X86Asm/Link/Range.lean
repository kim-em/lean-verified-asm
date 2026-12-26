/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Link.Model

/-!
# Range: the relocations the code model allows are representable

The encoder's `Fixup.value L pc f R` (in `X86Asm.Encode.Resolve`) is the static linker's
arithmetic: `S + A`, or `S + A - P` for the PC-relative kinds, with `S` the symbol's binding or
its modifier's value, and an overflow error when the result does not fit the field
(`RelocKind.range`). With the link model's values (`LinkModel.symValue`, the binding, and
`modValue`: the GOT slot, the PLT entry (`LinkCore.plt`, not the callee), the TLS offsets):

* `CodeModel.kindOk cm pre k`: the kinds the code model allows for a symbol that is remote
  (`pre`: indirect and not `inUnit`, `LinkCore.remote`) or not: no 8- or 16-bit
  kinds; the 32-bit absolute kinds (`R_X86_64_32`, `_32S`) only under `nonPic` and, like
  `R_X86_64_PC32`/`_PC64` (together the `RelocKind.direct` kinds), only for a symbol that is not
  remote;
* `LinkModel.SmallModel` and `LinkModel.SiteOk`: the small-model assumption, for layout bounds
  `L` (`Layout`), one premise for each code model's image and two for TLS, each the statement of
  the ABI or of `ld` it models. The addresses the code reaches directly (`LinkModel.Reached`: the
  bindings of names that are not remote, PLT entries, GOT slots) are, under `nonPic`, in the
  image `[floor, 2 ^ 31 - top)`, and so is each patched PC-relative field; under `pie` and
  `pic` the image may be anywhere, and each PC-relative fixup's own target is within
  `2 ^ 31 - reach - 1` of its anchor (the end of its instruction, `g` bytes past the field; a
  data word's field). A static TLS offset is in `[-(2 ^ 31 - tlsStatic), 0]` and a module offset in
  `[0, 2 ^ 31 - tlsBlock]`. A remote name's binding (another module, or 0) may be anywhere. An
  `inUnit` name's binding (a static definition, or a copy) is in the unit, so reached. In
  particular a small-model executable may call a function of a DSO mapped far away: only its PLT
  entry need be near. The link checker takes `Check.layout`: `floor = 2 ^ 22` (GNU `ld`'s non-PIC
  base), `top = reach = 2 ^ 24` (the psABI's small models: every symbol below `2 ^ 31 - 2 ^ 24`,
  and within `2 ^ 31 - 2 ^ 24 - 1` of every instruction's end) and
  `tlsStatic = tlsBlock = 2 ^ 22` (link contracts: the static TLS size `ld` subtracts, the end
  of the TLS segment rounded up to its alignment, less its start, is at most `2 ^ 31 - 2 ^ 22`
  bytes, and so is the segment's size);
* `RelocKind.addendRange L cm g`: for each kind of a field of at most 32 bits, the exact addends
  `A` (the fixup's) for which every value the premises allow gives a value that fits: for
  `R_X86_64_32` (`S + A` in `[0, 2 ^ 32)`, `S` in the image) `[-floor, 2 ^ 31 + top]`; for
  `R_X86_64_32S` (`S + A` in `[-2 ^ 31, 2 ^ 31)`) `[-2 ^ 31 - floor, top]`; for the 32-bit
  PC-relative kinds (`pcRange`), under `nonPic` (`S - P` within `2 ^ 31 - floor - top - 1` of 0)
  `[-(floor + top) - 1, floor + top]`, and under `pie` and `pic` (`S - P` is `g` plus a distance
  within `2 ^ 31 - reach - 1` of 0) `[-reach - 1 - g, reach - g]`, that is `[-reach - 1, reach]`
  on the addend as written; for `R_X86_64_TPOFF32` `[-tlsStatic, 2 ^ 31 - 1]`, and for
  `_DTPOFF32` `[-2 ^ 31, tlsBlock - 1]`. The ranges are exact: just past either end, some value the premises
  allow overflows the field (`addendRange_exact`). A 64-bit field takes any addend: the
  linker's value is `S + A - P` modulo `2 ^ 64` (`RelocKind.linked`);
* `Fixup.value_ok`: then every fixup of a `kindOk` kind, at a site the model allows, whose
  addend is in its kind's range resolves, without overflow, to its exact value (modulo `2 ^ 64`
  in a 64-bit field).

`X86Asm.Link.Relocs` connects this to the program: the link checker reports every emitted
relocation (the encoder's fixups, and the data words') that is not `kindOk`, or whose addend is
outside its kind's range for the checker's bounds (`Check.layout`) and its gap (`itemGap`), so
a checked program's relocations are representable (`Program.relocs_ok`), with no premise on the
addends.
-/

@[expose] public section

open VerifiedAsm
namespace X86Asm

open Encode

/-- The relocation of a reference (as the encoder and `as` emit it), if it has one. -/
def Ref.kind? (r : Ref) : Option RelocKind :=
  let (bytes, pcrel, signed) := match r.field with
    | .abs n s => (n, false, s)
    | .pcrel n => (n, true, false)
  (RelocKind.ofField bytes pcrel signed).withModifier r.mod

/-- `k'` is `k`, or a relaxable variant of it. -/
def RelocKind.sameRange (k k' : RelocKind) : Bool :=
  k == k' || (k == .gotpcrel && (k' == .gotpcrelx || k' == .rexGotpcrelx))

/-- The kinds the code-model rules allow under `cm` for a symbol that is remote (`pre`: indirect,
that is preemptible or nullable, and not `inUnit`) or not: no 8- or 16-bit kinds;
the 32-bit absolute kinds (`R_X86_64_32`, `_32S`) only under `nonPic`, and like
`R_X86_64_PC32`/`_PC64` only for a symbol that is not remote (a remote one's address need not be
near the code, or be fixed at link time); the GOT, PLT and TLS kinds and the 64-bit absolute
word always. -/
def CodeModel.kindOk (cm : CodeModel) (pre : Bool) : RelocKind → Bool
  | .abs8 | .abs16 | .pc8 | .pc16 => false
  | .abs32 | .abs32s => cm == .nonPic && !pre
  | .pc32 | .pc64 => !pre
  | _ => true

/-- The kinds without modifier narrower than 64 bits, or PC-relative: those that need the
symbol's address fixed at link time (and, but for the 64-bit PC-relative one, near the code).
Against a symbol defined in another object of a non-PIC executable `ld` resolves them statically;
against a shared library's data object referred to from a read-only section, by giving the
executable a copy of the object (`R_X86_64_COPY`, psABI). -/
def Encode.RelocKind.direct : RelocKind → Bool
  | .abs8 | .abs16 | .pc8 | .pc16 | .abs32 | .abs32s | .pc32 | .pc64 => true
  | _ => false

/-- For a remote symbol, exactly the kinds that are not `direct` are allowed. -/
theorem CodeModel.kindOk_true (cm : CodeModel) (k : RelocKind) :
    CodeModel.kindOk cm true k = !k.direct := by
  cases k <;> simp [CodeModel.kindOk, RelocKind.direct]

/-- A kind that is not `direct` is allowed whatever the symbol. -/
theorem CodeModel.kindOk_of_not_direct (cm : CodeModel) (pre : Bool) {k : RelocKind}
    (hk : k.direct = false) : CodeModel.kindOk cm pre k = true := by
  cases k <;> simp_all [CodeModel.kindOk, RelocKind.direct]

/-! ## The small model -/

/-- The bounds of the small model's layout, one for each premise, each the statement of the
ABI or of `ld` it models (see the module documentation and `Check.layout`):

* `floor`, `top`: under `nonPic` every address the code reaches, and every patched field, lies
  in `[floor, 2 ^ 31 - top)` (the image, from `ld`'s base up, below the psABI's small-model
  limit);
* `reach`: under `pie` and `pic` the image may be anywhere, and each PC-relative fixup's target
  is within `2 ^ 31 - reach - 1` of its anchor (the end of its
  instruction; the field, for a data word): the psABI's distance limit;
* `tlsStatic`: a static TLS offset (`@tpoff`) is in `[-(2 ^ 31 - tlsStatic), 0]`. GNU `ld`
  computes it as the symbol's module offset less the static TLS size it subtracts,
  `align_up(p_vaddr + p_memsz, p_align) - p_vaddr` for the `PT_TLS` segment (measured black
  box: the link oracle's `tpAlignSample`): x86-64's TLS variant II, where the block lies just below the thread
  pointer (the TCB), at an address aligned to `p_align`. So the premise is that this size, at
  least `p_memsz` and `align_up(p_memsz, p_align)` for an aligned start, is at most
  `2 ^ 31 - tlsStatic`;
* `tlsBlock`: a module offset (`@dtpoff`, from the start of the module's TLS block) is in
  `[0, 2 ^ 31 - tlsBlock]`: the segment's `p_memsz` is at most `2 ^ 31 - tlsBlock`. -/
structure Layout where
  floor : Nat
  top : Nat
  reach : Nat
  tlsStatic : Nat
  tlsBlock : Nat
  deriving DecidableEq, Repr

/-- `x` lies in the `nonPic` image `[floor, 2 ^ 31 - top)`. -/
def InImage (L : Layout) (x : Int) : Prop := L.floor ≤ x ∧ x + L.top < 2 ^ 31

/-- A distance `d` within the `pie`/`pic` limit, `|d| ≤ 2 ^ 31 - reach - 1`. -/
def Near (L : Layout) (d : Int) : Prop := d.natAbs + L.reach < 2 ^ 31

/-- The addresses the code reaches directly: the bindings of names that are not remote (local
definitions, and for an `inUnit` name the unit's definition or copy) and the values of the
PC-relative modifiers (PLT entries or local call targets, GOT slots, the TLS GOT slots). A remote
name's binding (another module, or 0 for an undefined weak name) may be anywhere. -/
def LinkModel.Reached (M : Link.LinkModel) (x : Int) : Prop :=
  (∃ l, M.remote l = false ∧ M.symValue l = some x) ∨
    ∃ md l, md.pcRelative = true ∧ M.modValue md l = some x

/-- The premise on the site of a PC-relative fixup with target `S` whose field is at `P` and
whose anchor is `g` bytes past it (`P + g`: the end of its instruction; `g = 0` for a data word,
anchored at its field): under `nonPic` the field is in the image (`InImage`; the target is,
by `SmallModel.image`); under `pie` and `pic` the fixup's own target is near the anchor
(`Near`). Only the distance the value uses is bounded: the psABI's limit, every symbol within
`2 ^ 31 - 2 ^ 24 - 1` of every instruction's end, implies it for each pair. -/
def LinkModel.SiteOk (cm : CodeModel) (L : Layout) (P : Int) (g : Nat) (S : Int) : Prop :=
  if cm = .nonPic then InImage L P else Near L (S - (P + g))

/-- The small-model assumption for `M` under `cm`, for the layout bounds `L` (see the module
documentation); the premise on each PC-relative fixup's site is `LinkModel.SiteOk`. -/
structure LinkModel.SmallModel (M : Link.LinkModel) (cm : CodeModel) (L : Layout) : Prop where
  /-- Under `nonPic`, every address the code reaches is in the image. -/
  image : cm = .nonPic → ∀ x, LinkModel.Reached M x → InImage L x
  /-- The static TLS offsets are in `[-(2 ^ 31 - tlsStatic), 0]`, -/
  tpoff : ∀ l x, M.tpoff l = some x → -(2 ^ 31 - L.tlsStatic : Int) ≤ x.toInt ∧ x.toInt ≤ 0
  /-- and the module offsets in `[0, 2 ^ 31 - tlsBlock]`. -/
  dtpoff : ∀ l x, M.dtpoff l = some x → 0 ≤ x.toInt ∧ x.toInt + L.tlsBlock ≤ 2 ^ 31

/-! ## The addend ranges -/

/-- The fixup addends of the 32-bit PC-relative kinds for which the value fits: under `nonPic`,
`S - P` is a difference of two addresses of the image; under `pie` and `pic`, `S - P` is the
distance from the anchor, plus `g`. -/
def pcRange (L : Layout) (cm : CodeModel) (g : Nat) : Int × Int :=
  if cm = .nonPic then (-(L.floor + L.top : Int) - 1, L.floor + L.top)
  else (-(L.reach : Int) - 1 - g, L.reach - g)

/-- The addends (the fixup's `A`) of a fixup of kind `k`, at a site whose anchor is `g` bytes
past its field, for which the layout bounds `L` under `cm` (`LinkModel.SmallModel`,
`LinkModel.SiteOk`) prove that the value fits the field: for each 32-bit kind the code model
allows, every value the layout allows gives `S + A` (or `S + A - P`) in the field's range, and
the range is exact (`addendRange_exact`). `none` for a 64-bit kind, which takes any addend (the
linker computes modulo `2 ^ 64`), and for the 8- and 16-bit kinds, which the code model never
allows (`CodeModel.kindOk`). See the module documentation. -/
def Encode.RelocKind.addendRange (L : Layout) (cm : CodeModel) (g : Nat) :
    RelocKind → Option (Int × Int)
  -- `S` in `[floor, 2 ^ 31 - top)` (`nonPic`, the only model allowing the absolute kinds).
  | .abs32 => some (-L.floor, 2 ^ 31 + L.top)
  | .abs32s => some (-2 ^ 31 - L.floor, L.top)
  | .pc32 | .gotpcrel | .gotpcrelx | .rexGotpcrelx | .plt32 | .gottpoff | .tlsgd | .tlsld =>
    some (pcRange L cm g)
  -- `S` in `[-(2 ^ 31 - tlsStatic), 0]`, and in `[0, 2 ^ 31 - tlsBlock]`.
  | .tpoff32 => some (-L.tlsStatic, 2 ^ 31 - 1)
  | .dtpoff32 => some (-2 ^ 31, L.tlsBlock - 1)
  | .abs8 | .abs16 | .pc8 | .pc16 | .abs64 | .pc64 | .tpoff64 | .dtpoff64 => none

/-- Whether the addend `A` of a fixup of kind `k` whose anchor is `g` bytes past its field is
in its range (`RelocKind.addendRange`; any addend for a kind without one). -/
def Encode.RelocKind.addendOk (L : Layout) (cm : CodeModel) (g : Nat) (k : RelocKind)
    (A : Int) : Bool :=
  match k.addendRange L cm g with
  | some (lo, hi) => decide (lo ≤ A ∧ A ≤ hi)
  | none => true

/-- The values `S` (or `S - P`) the layout bounds `L` allow a fixup of kind `k` under `cm`, at a
site whose anchor is `g` bytes past its field (as in `Fixup.value_ok`): for the absolute kinds
`S` in the image; for the PC-relative ones a difference of two addresses of the image under
`nonPic`, and otherwise a distance within the limit, plus `g`; for the TLS offsets their
intervals. -/
def Encode.RelocKind.WindowValue (L : Layout) (cm : CodeModel) (g : Nat) (k : RelocKind)
    (d : Int) : Prop :=
  match k with
  | .abs32 | .abs32s => InImage L d
  | .pc32 | .gotpcrel | .gotpcrelx | .rexGotpcrelx | .plt32 | .gottpoff | .tlsgd | .tlsld =>
    if cm = .nonPic then ∃ S P, InImage L S ∧ InImage L P ∧ d = S - P
    else ∃ x, Near L x ∧ d = x + g
  | .tpoff32 => -(2 ^ 31 - L.tlsStatic : Int) ≤ d ∧ d ≤ 0
  | .dtpoff32 => 0 ≤ d ∧ d + L.tlsBlock ≤ 2 ^ 31
  | _ => False

/-- **The addend ranges are exact.** For bounds that leave each premise room
(`floor + top < 2 ^ 30`, `reach < 2 ^ 30`, `tlsStatic < 2 ^ 30`, `tlsBlock < 2 ^ 30`), just past either end of a kind's
addend range some value the layout allows overflows the field: the checker's ranges (for
`Check.layout`) are the widest the range argument proves. -/
theorem Encode.RelocKind.addendRange_exact {L : Layout} (hb : L.floor + L.top < 2 ^ 30)
    (hr : L.reach < 2 ^ 30) (ht : L.tlsStatic < 2 ^ 30)
    (hb' : L.tlsBlock < 2 ^ 30) {cm : CodeModel} {g : Nat}
    {k : RelocKind} {lo hi : Int} (h : k.addendRange L cm g = some (lo, hi)) :
    ∃ flo fhi, k.range = some (flo, fhi) ∧
      (∃ d, k.WindowValue L cm g d ∧ ¬(flo ≤ d + (hi + 1) ∧ d + (hi + 1) ≤ fhi)) ∧
      (∃ d, k.WindowValue L cm g d ∧ ¬(flo ≤ d + (lo - 1) ∧ d + (lo - 1) ≤ fhi)) := by
  obtain ⟨a, b, r, t, u⟩ := L
  have w : ∀ x : Int, InImage ⟨a, b, r, t, u⟩ x ↔ a ≤ x ∧ x + b < 2 ^ 31 := fun x => by
    simp only [InImage]
  have n : ∀ x : Int, Near ⟨a, b, r, t, u⟩ x ↔ x.natAbs + r < 2 ^ 31 := fun x => by
    simp only [Near]
  dsimp only at hb hr ht hb'
  cases k <;> simp only [RelocKind.addendRange, reduceCtorEq, Option.some.injEq,
    Prod.mk.injEq] at h
  case abs32 | abs32s =>
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, _, rfl, ⟨2 ^ 31 - b - 1, ?_, ?_⟩, ⟨a, ?_, ?_⟩⟩ <;>
      (try simp only [RelocKind.WindowValue, w]) <;> omega
  case tpoff32 =>
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, _, rfl, ⟨0, ?_, ?_⟩, ⟨-(2 ^ 31 - t), ?_, ?_⟩⟩ <;>
      (try simp only [RelocKind.WindowValue]) <;> omega
  case dtpoff32 =>
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, _, rfl, ⟨2 ^ 31 - u, ?_, ?_⟩, ⟨0, ?_, ?_⟩⟩ <;>
      (try simp only [RelocKind.WindowValue]) <;> omega
  all_goals
    refine ⟨_, _, rfl, ?_⟩
    simp only [RelocKind.WindowValue, pcRange] at h ⊢
    by_cases hc : cm = .nonPic
    · simp only [hc, ↓reduceIte, Prod.mk.injEq, w] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨2 ^ 31 - b - 1 - a, ⟨2 ^ 31 - b - 1, a, by omega, by omega, by omega⟩, by omega⟩,
        ⟨a - (2 ^ 31 - b - 1), ⟨a, 2 ^ 31 - b - 1, by omega, by omega, by omega⟩, by omega⟩⟩
    · simp only [hc, ↓reduceIte, Prod.mk.injEq, n] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨2 ^ 31 - r - 1 + g, ⟨2 ^ 31 - r - 1, by omega, by omega⟩, by omega⟩,
        ⟨-(2 ^ 31 - r - 1) + g, ⟨-(2 ^ 31 - r - 1), by omega, by omega⟩, by omega⟩⟩

/-- The value the linker writes for a fixup of kind `k` whose `S + A - P` (or `S + A`) is `x`:
`x` itself in a field of at most 32 bits (where the addend range makes it fit), `x` modulo
`2 ^ 64`, as a signed value, in a 64-bit one (`Fixup.value`'s arithmetic). -/
def Encode.RelocKind.linked (k : RelocKind) (x : Int) : Int :=
  if k.range.isSome then x else signed 64 x

theorem signed_eq_of_small {v : Int} (h1 : -2 ^ 63 ≤ v) (h2 : v < 2 ^ 63) : signed 64 v = v :=
  Int.bmod_eq_of_le (by omega) (by omega)

namespace Encode

/-- The value `S` a fixup uses: the binding, or its modifier's value. -/
def Fixup.target (L : Kraken.Label → Option Int) (R : SymModifier → Kraken.Label → Option Int)
    (f : Fixup) : Option Int :=
  match f.kind.modifier? with
  | none => L f.symbol
  | some m => R m f.symbol

theorem Fixup.value_eq {L : Kraken.Label → Option Int} {pc : Int} {f : Fixup}
    {R : SymModifier → Kraken.Label → Option Int} {S : Int} (hS : f.target L R = some S) :
    f.value L pc R =
      (let v := S + f.addend - (if f.kind.pcrel then pc + f.offset else 0)
       let v := match f.kind with | .abs32 => v % 2 ^ 64 | _ => signed 64 v
       match f.kind.range with
       | some (lo, hi) => if lo ≤ v ∧ v ≤ hi then .ok v else .error (.overflow f v)
       | none => .ok (signed 64 v)) := by
  simp only [Fixup.target] at hS
  simp only [Fixup.value]
  split <;> rename_i h <;> rw [h] at hS <;> simp only [hS] <;> rfl

end Encode

/-- The TLS offsets are in their intervals. -/
theorem modValue_tls {M : Link.LinkModel} {cm : CodeModel} {L : Layout}
    (hsm : LinkModel.SmallModel M cm L) {l : Kraken.Label} {S : Int} :
    (M.modValue .tpoff l = some S → -(2 ^ 31 - L.tlsStatic : Int) ≤ S ∧ S ≤ 0) ∧
      (M.modValue .dtpoff l = some S → 0 ≤ S ∧ S + L.tlsBlock ≤ 2 ^ 31) := by
  constructor <;> intro h <;>
    simp only [Link.LinkModel.modValue, Option.map_eq_some_iff] at h <;>
    obtain ⟨x, hx, rfl⟩ := h
  · exact hsm.tpoff _ _ hx
  · exact hsm.dtpoff _ _ hx

/-- A PC-relative fixup's value fits a 32-bit field when its target is reached, its site is as
the small model says (`LinkModel.SiteOk`), and its addend is in `pcRange`. -/
theorem pc_fits {M : Link.LinkModel} {cm : CodeModel} {L : Layout}
    (hsm : LinkModel.SmallModel M cm L) {S P A : Int} {g : Nat} (hS : LinkModel.Reached M S)
    (hP : LinkModel.SiteOk cm L P g S)
    (hA : (pcRange L cm g).1 ≤ A ∧ A ≤ (pcRange L cm g).2) :
    -2 ^ 31 ≤ S + A - P ∧ S + A - P ≤ 2 ^ 31 - 1 := by
  unfold LinkModel.SiteOk at hP; unfold pcRange at hA
  by_cases hc : cm = .nonPic
  · simp only [hc, ↓reduceIte] at hP hA
    have := hsm.image hc S hS; unfold InImage at this hP; omega
  · simp only [hc, ↓reduceIte] at hP hA
    unfold Near at hP; omega

theorem signed_signed (x : Int) : signed 64 (signed 64 x) = signed 64 x := Int.bmod_bmod

open Encode in
/-- **Range.** Under the small model, a fixup of a kind the code model allows, at a site the
model allows (`LinkModel.SiteOk`, for a PC-relative one, whose anchor is `g` bytes past its
field), whose addend is in its kind's range (`RelocKind.addendOk`), resolves without overflow:
`S + A - P` (or `S + A`) is its exact value in a field of at most 32 bits, and its value modulo
`2 ^ 64` in a 64-bit one (`RelocKind.linked`), whatever the addend. -/
theorem Fixup.value_ok {M : Link.LinkModel} {cm : CodeModel} {L : Layout}
    (hsm : LinkModel.SmallModel M cm L) (f : Fixup)
    (hk : CodeModel.kindOk cm (M.remote f.symbol) f.kind = true)
    (pc : Int) (g : Nat) (hA : f.kind.addendOk L cm g f.addend = true) {S : Int}
    (hS : f.target M.symValue M.modValue = some S)
    (hP : f.kind.pcrel = true → LinkModel.SiteOk cm L (pc + f.offset) g S) :
    f.value M.symValue pc M.modValue =
      .ok (f.kind.linked (S + f.addend - (if f.kind.pcrel then pc + f.offset else 0))) := by
  rw [Fixup.value_eq hS]
  obtain ⟨offset, kind, symbol, addend⟩ := f
  simp only [Fixup.target] at hS
  dsimp only at hk hP hA hS ⊢
  cases kind <;> simp only [CodeModel.kindOk, Bool.false_eq_true] at hk <;>
    simp only [RelocKind.addendOk, RelocKind.addendRange, decide_eq_true_eq] at hA <;>
    dsimp only [RelocKind.range, RelocKind.pcrel, RelocKind.modifier?, RelocKind.linked] at hP hS ⊢ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_zero, forall_const, Option.isSome_some,
      Option.isSome_none] at hP ⊢
  case abs32 =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
    have := hsm.image hk.1 S (Or.inl ⟨symbol, hk.2, hS⟩); unfold InImage at this
    rw [Int.emod_eq_of_lt (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]
  case abs32s =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
    have := hsm.image hk.1 S (Or.inl ⟨symbol, hk.2, hS⟩); unfold InImage at this
    rw [signed_eq_of_small (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]
  case abs64 | pc64 | tpoff64 | dtpoff64 => rw [signed_signed]
  case pc32 =>
    simp only [Bool.not_eq_true'] at hk
    have := pc_fits hsm (Or.inl ⟨symbol, hk, hS⟩) hP hA
    rw [signed_eq_of_small (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]
  case tpoff32 =>
    have := (modValue_tls hsm).1 hS
    rw [signed_eq_of_small (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]
  case dtpoff32 =>
    have := (modValue_tls hsm).2 hS
    rw [signed_eq_of_small (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]
  all_goals
    have := pc_fits hsm (Or.inr ⟨_, _, rfl, hS⟩) hP hA
    rw [signed_eq_of_small (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]

end X86Asm
