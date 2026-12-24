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
* `LinkModel.SmallModel`: the small-model assumption, with margins `m` (`Margin`). The addresses
  the code reaches directly (the bindings of names that are not remote, PLT entries, GOT slots,
  the patched fields) lie in one window `[lo + low, lo + 2 ^ 31 - high)`, starting at `low` under
  `nonPic` (`lo = 0`: the image from `low` up, every address below `2 ^ 31 - high`); the TLS
  offsets are within `2 ^ 31 - high` of zero; a remote name's binding (another module, or 0) may
  be anywhere in the canonical address space. An `inUnit` name's binding (a static definition,
  or a copy) is in the unit, so in the window. In particular a small-model executable may call a
  function of a DSO mapped far away: only its PLT entry need be near. The link checker takes
  `Check.margin`: `low = 2 ^ 22` (GNU `ld`'s non-PIC base) and `high = 2 ^ 24` (the psABI's
  small model: every symbol below `2 ^ 31 - 2 ^ 24`);
* `RelocKind.addendRange m`: for each kind of a field of at most 32 bits, the exact addends `A`
  (the fixup's) for which every `S` (and `P`) the window allows gives a value that fits: for
  `R_X86_64_32` (`S + A` in `[0, 2 ^ 32)`, `S` in `[low, 2 ^ 31 - high)`)
  `[-low, 2 ^ 31 + high]`; for `R_X86_64_32S` (`S + A` in `[-2 ^ 31, 2 ^ 31)`)
  `[-2 ^ 31 - low, high]`; for the 32-bit PC-relative kinds (`S - P` within
  `2 ^ 31 - low - high - 1` of 0) `[-(low + high) - 1, low + high]`; for
  `R_X86_64_TPOFF32`/`_DTPOFF32` (`|S| ≤ 2 ^ 31 - high - 1`) `[-high - 1, high]`. The ranges
  are exact: just past either end, some `S` (and `P`) of the window overflows the field
  (`addendRange_exact`). A 64-bit field takes any addend: the linker's value is `S + A - P`
  modulo `2 ^ 64` (`RelocKind.linked`);
* `Fixup.value_ok`: then every fixup of a `kindOk` kind whose addend is in its kind's range
  resolves, without overflow, to its exact value (modulo `2 ^ 64` in a 64-bit field).

`X86Asm.Link.Relocs` connects this to the program: the link checker reports every emitted
relocation (the encoder's fixups, and the data words') that is not `kindOk`, or whose addend is
outside its kind's range for the checker's margins (`Check.margin`), so a checked
program's relocations are representable (`Program.relocs_ok`), with no premise on the addends.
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

/-- The margins of the small model's window `[lo + low, lo + 2 ^ 31 - high)`: under `nonPic`
(`lo = 0`) `low` is the lowest address of the image, and `high` how far below `2 ^ 31` every
address the code reaches stays. -/
structure Margin where
  low : Nat
  high : Nat
  deriving DecidableEq, Repr

/-- `x` lies in the window `[lo + m.low, lo + 2 ^ 31 - m.high)`. -/
def InWindow (lo : Int) (m : Margin) (x : Int) : Prop := lo + m.low ≤ x ∧ x + m.high < lo + 2 ^ 31

/-- The small-model assumption for `M` under `cm`, with window start `lo` and margins `m`
(see the module documentation). -/
structure LinkModel.SmallModel (M : Link.LinkModel) (cm : CodeModel) (lo : Int) (m : Margin) :
    Prop where
  low : cm = .nonPic → lo = 0
  /-- The window is well inside the 64-bit address space (as user space always is). -/
  canonical : -2 ^ 62 ≤ lo ∧ lo ≤ 2 ^ 62
  /-- The binding of a name that is not remote (its local definition, or for an `inUnit` name
  the unit's definition or copy) is in the window; -/
  bind : ∀ l x, M.remote l = false → M.bind l = some x → InWindow lo m x.toInt
  /-- a remote one's may be anywhere in the canonical address space (another module, or 0 for
  an undefined weak name). -/
  bindAny : ∀ l x, M.bind l = some x → x.toInt.natAbs ≤ 2 ^ 62
  /-- The PLT entries (or local call targets) are in the window. -/
  plt : ∀ l x, M.plt l = some x → InWindow lo m x.toInt
  got : ∀ l x, M.got l = some x → InWindow lo m x.toInt
  gottpoff : ∀ l x, M.gottpoff l = some x → InWindow lo m x.toInt
  tlsgd : ∀ l x, M.tlsgd l = some x → InWindow lo m x.toInt
  tlsld : ∀ l x, M.tlsld l = some x → InWindow lo m x.toInt
  /-- The thread-pointer and module offsets are within `2 ^ 31 - high` of zero. -/
  tpoff : ∀ l x, M.tpoff l = some x → x.toInt.natAbs + m.high < 2 ^ 31
  dtpoff : ∀ l x, M.dtpoff l = some x → x.toInt.natAbs + m.high < 2 ^ 31

/-! ## The addend ranges -/

/-- The addends (the fixup's `A`) of a fixup of kind `k` for which the window of margins `m`
(`LinkModel.SmallModel`) proves that the value fits the field: for each 32-bit kind the code
model allows, every `S` (and `P`) of the window gives `S + A` (or `S + A - P`) in the field's
range, and the range is exact (`addendRange_exact`). `none` for a 64-bit kind, which takes any
addend (the linker computes modulo `2 ^ 64`), and for the 8- and 16-bit kinds, which the code
model never allows (`CodeModel.kindOk`). See the module documentation. -/
def Encode.RelocKind.addendRange (m : Margin) : RelocKind → Option (Int × Int)
  -- `S` in `[low, 2 ^ 31 - high)` (`nonPic`, the only model allowing the absolute kinds).
  | .abs32 => some (-m.low, 2 ^ 31 + m.high)
  | .abs32s => some (-2 ^ 31 - m.low, m.high)
  -- `S - P` within `2 ^ 31 - low - high - 1` of 0.
  | .pc32 | .gotpcrel | .gotpcrelx | .rexGotpcrelx | .plt32 | .gottpoff | .tlsgd | .tlsld =>
    some (-(m.low + m.high : Int) - 1, m.low + m.high)
  -- `|S| ≤ 2 ^ 31 - high - 1`.
  | .tpoff32 | .dtpoff32 => some (-m.high - 1, m.high)
  | .abs8 | .abs16 | .pc8 | .pc16 | .abs64 | .pc64 | .tpoff64 | .dtpoff64 => none

/-- Whether the addend `A` of a fixup of kind `k` is in its range for margins `m`
(`RelocKind.addendRange`; any addend for a kind without one). -/
def Encode.RelocKind.addendOk (m : Margin) (k : RelocKind) (A : Int) : Bool :=
  match k.addendRange m with
  | some (lo, hi) => decide (lo ≤ A ∧ A ≤ hi)
  | none => true

/-- The values `S` (or `S - P`) the window of margins `m` allows a fixup of kind `k` (as in
`Fixup.value_ok`, with `lo = 0`, which does not change a difference): for the absolute kinds
`S` in the window; for the PC-relative ones a difference of two addresses of the window; for
the TLS offsets `|S| + high < 2 ^ 31`. -/
def Encode.RelocKind.WindowValue (m : Margin) (k : RelocKind) (d : Int) : Prop :=
  match k with
  | .abs32 | .abs32s => InWindow 0 m d
  | .pc32 | .gotpcrel | .gotpcrelx | .rexGotpcrelx | .plt32 | .gottpoff | .tlsgd | .tlsld =>
    ∃ S P, InWindow 0 m S ∧ InWindow 0 m P ∧ d = S - P
  | .tpoff32 | .dtpoff32 => d.natAbs + m.high < 2 ^ 31
  | _ => False

/-- **The addend ranges are exact.** For a window that is not empty (`low + high < 2 ^ 30`
say), just past either end of a kind's addend range some value the window allows overflows the
field: the checker's ranges (for `Check.margin`) are the widest the range argument proves. -/
theorem Encode.RelocKind.addendRange_exact {m : Margin} (hm : m.low + m.high < 2 ^ 30)
    {k : RelocKind} {lo hi : Int} (h : k.addendRange m = some (lo, hi)) :
    ∃ flo fhi, k.range = some (flo, fhi) ∧
      (∃ d, k.WindowValue m d ∧ ¬(flo ≤ d + (hi + 1) ∧ d + (hi + 1) ≤ fhi)) ∧
      (∃ d, k.WindowValue m d ∧ ¬(flo ≤ d + (lo - 1) ∧ d + (lo - 1) ≤ fhi)) := by
  obtain ⟨a, b⟩ := m
  have w : ∀ x : Int, InWindow 0 ⟨a, b⟩ x ↔ a ≤ x ∧ x + b < 2 ^ 31 := fun x => by
    simp only [InWindow]; omega
  dsimp only at hm
  cases k <;> simp only [RelocKind.addendRange, reduceCtorEq, Option.some.injEq,
    Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> refine ⟨_, _, rfl, ?_, ?_⟩ <;>
    simp only [RelocKind.WindowValue, w]
  case abs32.refine_1 | abs32s.refine_1 => exact ⟨2 ^ 31 - b - 1, by omega, by omega⟩
  case abs32.refine_2 | abs32s.refine_2 => exact ⟨a, by omega, by omega⟩
  case tpoff32.refine_1 | dtpoff32.refine_1 => exact ⟨2 ^ 31 - b - 1, by omega, by omega⟩
  case tpoff32.refine_2 | dtpoff32.refine_2 => exact ⟨-(2 ^ 31 - b - 1), by omega, by omega⟩
  all_goals first
    | exact ⟨2 ^ 31 - b - 1 - a, ⟨2 ^ 31 - b - 1, a, by omega, by omega, by omega⟩, by omega⟩
    | exact ⟨a - (2 ^ 31 - b - 1), ⟨a, 2 ^ 31 - b - 1, by omega, by omega, by omega⟩, by omega⟩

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

theorem symValue_window {M : Link.LinkModel} {cm : CodeModel} {lo : Int} {m : Margin}
    (hsm : LinkModel.SmallModel M cm lo m) {l : Kraken.Label} (hl : M.remote l = false) {S : Int}
    (h : M.symValue l = some S) : InWindow lo m S := by
  simp only [Link.LinkModel.symValue, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h; exact hsm.bind _ _ hl hx

theorem symValue_canonical {M : Link.LinkModel} {cm : CodeModel} {lo : Int} {m : Margin}
    (hsm : LinkModel.SmallModel M cm lo m) {l : Kraken.Label} {S : Int}
    (h : M.symValue l = some S) : S.natAbs ≤ 2 ^ 62 := by
  simp only [Link.LinkModel.symValue, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h; exact hsm.bindAny _ _ hx

/-- The PC-relative modifiers' values (GOT slots, PLT targets) are in the window. -/
theorem modValue_window {M : Link.LinkModel} {cm : CodeModel} {lo : Int} {m : Margin}
    (hsm : LinkModel.SmallModel M cm lo m) {md : SymModifier} (hm : md.pcRelative = true)
    {l : Kraken.Label} {S : Int} (h : M.modValue md l = some S) : InWindow lo m S := by
  cases md <;> simp only [SymModifier.pcRelative, Bool.false_eq_true] at hm <;>
    simp only [Link.LinkModel.modValue, Option.map_eq_some_iff] at h <;>
    obtain ⟨x, hx, rfl⟩ := h
  · exact hsm.got _ _ hx
  · exact hsm.plt _ _ hx
  · exact hsm.gottpoff _ _ hx
  · exact hsm.tlsgd _ _ hx
  · exact hsm.tlsld _ _ hx

/-- The TLS offsets are small. -/
theorem modValue_small {M : Link.LinkModel} {cm : CodeModel} {lo : Int} {m : Margin}
    (hsm : LinkModel.SmallModel M cm lo m) {md : SymModifier} (hm : md.pcRelative = false)
    {l : Kraken.Label} {S : Int} (h : M.modValue md l = some S) : S.natAbs + m.high < 2 ^ 31 := by
  cases md <;> simp only [SymModifier.pcRelative, Bool.true_eq_false] at hm <;>
    simp only [Link.LinkModel.modValue, Option.map_eq_some_iff] at h <;>
    obtain ⟨x, hx, rfl⟩ := h
  · exact hsm.tpoff _ _ hx
  · exact hsm.dtpoff _ _ hx

theorem signed_signed (x : Int) : signed 64 (signed 64 x) = signed 64 x := Int.bmod_bmod

open Encode in
/-- **Range.** Under the small model, a fixup of a kind the code model allows, whose addend is in
its kind's range (`RelocKind.addendOk`), resolves without overflow: `S + A - P` (or `S + A`) is
its exact value in a field of at most 32 bits, and its value modulo `2 ^ 64` in a 64-bit one
(`RelocKind.linked`), whatever the addend. -/
theorem Fixup.value_ok {M : Link.LinkModel} {cm : CodeModel} {lo : Int} {m : Margin}
    (hsm : LinkModel.SmallModel M cm lo m) (f : Fixup)
    (hk : CodeModel.kindOk cm (M.remote f.symbol) f.kind = true)
    (pc : Int) (hP : f.kind.pcrel = true → InWindow lo m (pc + f.offset))
    (hA : f.kind.addendOk m f.addend = true) {S : Int}
    (hS : f.target M.symValue M.modValue = some S) :
    f.value M.symValue pc M.modValue =
      .ok (f.kind.linked (S + f.addend - (if f.kind.pcrel then pc + f.offset else 0))) := by
  rw [Fixup.value_eq hS]
  obtain ⟨offset, kind, symbol, addend⟩ := f
  simp only [Fixup.target] at hS
  dsimp only at hk hP hA hS ⊢
  have hlo := hsm.canonical
  cases kind <;> simp only [CodeModel.kindOk, Bool.false_eq_true] at hk <;>
    simp only [RelocKind.addendOk, RelocKind.addendRange, decide_eq_true_eq] at hA <;>
    dsimp only [RelocKind.range, RelocKind.pcrel, RelocKind.modifier?, RelocKind.linked] at hP hS ⊢ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_zero, forall_const, Option.isSome_some,
      Option.isSome_none] at hP ⊢
  case abs32 =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
    have := symValue_window hsm hk.2 hS; have h0 := hsm.low hk.1; unfold InWindow at this
    rw [Int.emod_eq_of_lt (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]
  case abs32s =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
    have := symValue_window hsm hk.2 hS; have h0 := hsm.low hk.1; unfold InWindow at this
    rw [signed_eq_of_small (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]
  case abs64 | pc64 | tpoff64 | dtpoff64 => rw [signed_signed]
  case pc32 =>
    simp only [Bool.not_eq_true'] at hk
    have := symValue_window hsm hk hS; unfold InWindow at this hP
    rw [signed_eq_of_small (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]
  case tpoff32 | dtpoff32 =>
    have := modValue_small hsm rfl hS
    rw [signed_eq_of_small (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]
  all_goals
    have := modValue_window hsm rfl hS; unfold InWindow at this hP
    rw [signed_eq_of_small (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]

end X86Asm
