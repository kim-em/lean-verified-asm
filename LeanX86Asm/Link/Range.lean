/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Link.Model

/-!
# Range: the code-model rules make every relocation representable

The encoder's `Fixup.value L pc f R` (in `LeanX86Asm.Encode.Resolve`) is the static linker's
arithmetic: `S + A`, or `S + A - P` for the PC-relative kinds, with `S` the symbol's binding or
its modifier's value, and an overflow error when the result does not fit the field
(`RelocKind.range`). With the link model's values (`LinkModel.symValue`, `modValue`):

* `CodeModel.kindOk cm k`: the kinds the code-model checker lets through under `cm`: no 8- or
  16-bit kinds, and the 32-bit absolute kinds (`R_X86_64_32`, `_32S`) only under `nonPic`;
* `Check.refErrors_nil_kindOk`: a reference the checker accepts, other than one `as` resolves
  itself, has a kind (`Ref.kind?`) with `kindOk`;
* `LinkModel.SmallModel`: the small-model assumption. Every address the image uses (bindings,
  GOT slots, the patched fields) lies in one window of `2 ^ 31 - 2 a` bytes, starting at `a`
  under `nonPic` (the low 2 GiB), with addends `|A| ≤ a`, and the TLS offsets are within
  `2 ^ 31 - a` of zero;
* `Fixup.value_ok`: then every fixup of a `kindOk` kind resolves, without overflow, to its
  exact value;
* `representable`: the two together: a checked reference's relocation is representable.

The encoder emits the relaxable GOT kinds (`R_X86_64_GOTPCRELX`, `_REX_GOTPCRELX`) where
`Ref.kind?` says `R_X86_64_GOTPCREL` (`RelocKind.sameRange`); the agreement of `Ref.kind?`
with the encoder's fixups is tested (`tests/LinkTests.lean`).
-/

namespace LeanX86Asm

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

/-- The kinds the code-model rules allow under `cm`. -/
def CodeModel.kindOk (cm : CodeModel) : RelocKind → Bool
  | .abs8 | .abs16 | .pc8 | .pc16 => false
  | .abs32 | .abs32s => cm == .nonPic
  | _ => true

theorem CodeModel.kindOk_of_sameRange {cm : CodeModel} {k k' : RelocKind}
    (h : RelocKind.sameRange k k' = true) (hk : cm.kindOk k = true) : cm.kindOk k' = true := by
  cases k <;> cases k' <;> simp_all [RelocKind.sameRange, CodeModel.kindOk]

theorem RelocKind.ofField_abs (n : Nat) (s : Bool) : RelocKind.ofField n false s =
    if n = 1 then .abs8 else if n = 2 then .abs16 else if n = 4 then (if s then .abs32s else .abs32)
    else .abs64 := by
  unfold RelocKind.ofField
  rcases n with _ | _ | _ | _ | _ | n <;> simp

theorem RelocKind.ofField_pc (n : Nat) (s : Bool) : RelocKind.ofField n true s =
    if n = 1 then .pc8 else if n = 2 then .pc16 else if n = 4 then .pc32 else .pc64 := by
  unfold RelocKind.ofField
  rcases n with _ | _ | _ | _ | _ | n <;> simp

/-- A modifier's relocation is never one `kindOk` excludes. -/
theorem RelocKind.withModifier_some_kindOk (cm : CodeModel) {k k' : RelocKind} {m : SymModifier}
    (h : k.withModifier (some m) = some k') : cm.kindOk k' = true := by
  cases m <;> cases k <;> simp [RelocKind.withModifier] at h <;> subst h <;> rfl

/-- A reference the code-model checker accepts, other than one `as` resolves, has an allowed
kind. -/
theorem Check.refError?_none_kindOk {cm : CodeModel} {iePic w pre here : Bool} {r : Ref}
    (h : Check.refError? cm iePic w pre here r = none) (hres : r.resolvedByAs pre here = false)
    {k : RelocKind} (hk : r.kind? = some k) : cm.kindOk k = true := by
  obtain ⟨l, mod, field, inCode⟩ := r
  cases mod with
  | some m => exact RelocKind.withModifier_some_kindOk cm hk
  | none =>
    simp only [Ref.kind?, RelocKind.withModifier, Option.some.injEq] at hk
    subst hk
    simp only [Check.refError?, hres] at h
    have hn : ∀ n : Nat, n = 1 ∨ n = 2 ∨ n = 4 ∨ (n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) := by omega
    cases field with
    | abs n s =>
      rw [RelocKind.ofField_abs]
      rcases hn n with rfl | rfl | rfl | ⟨h1, h2, h4⟩ <;> cases s <;> cases pre <;> cases cm <;>
        simp_all [Field.bytes, Field.isAbs, CodeModel.kindOk]
    | pcrel n =>
      rw [RelocKind.ofField_pc]
      rcases hn n with rfl | rfl | rfl | ⟨h1, h2, h4⟩ <;> cases pre <;>
        simp_all [Field.bytes, Field.isAbs, CodeModel.kindOk, Ref.resolvedByAs]

theorem Check.refErrors_nil_kindOk {cm : CodeModel} {iePic : Bool} {pos : Pos}
    {sec : SectionName} {pre here : Bool} {r : Ref}
    (h : Check.refErrors cm iePic pos sec pre here r = []) (hres : r.resolvedByAs pre here = false)
    {k : RelocKind} (hk : r.kind? = some k) : cm.kindOk k = true := by
  simp only [Check.refErrors, List.map_eq_nil_iff, Option.toList_eq_nil_iff] at h
  exact Check.refError?_none_kindOk h hres hk

/-! ## The small model -/

/-- `x` lies in the window `[lo + a, lo + 2 ^ 31 - a)`. -/
def InWindow (lo : Int) (a : Nat) (x : Int) : Prop := lo + a ≤ x ∧ x + a < lo + 2 ^ 31

/-- The small-model assumption for `M` under `cm`, with window start `lo` and addend bound `a`
(see the module documentation). -/
structure LinkModel.SmallModel (M : Link.LinkModel) (cm : CodeModel) (lo : Int) (a : Nat) :
    Prop where
  low : cm = .nonPic → lo = 0
  /-- The window is well inside the 64-bit address space (as user space always is). -/
  canonical : -2 ^ 62 ≤ lo ∧ lo ≤ 2 ^ 62
  bind : ∀ l x, M.bind l = some x → InWindow lo a x.toInt
  got : ∀ l x, M.got l = some x → InWindow lo a x.toInt
  gottpoff : ∀ l x, M.gottpoff l = some x → InWindow lo a x.toInt
  tlsgd : ∀ l x, M.tlsgd l = some x → InWindow lo a x.toInt
  tlsld : ∀ l x, M.tlsld l = some x → InWindow lo a x.toInt
  tpoff : ∀ l x, M.tpoff l = some x → x.toInt.natAbs + a < 2 ^ 31
  dtpoff : ∀ l x, M.dtpoff l = some x → x.toInt.natAbs + a < 2 ^ 31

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

theorem symValue_window {M : Link.LinkModel} {cm : CodeModel} {lo : Int} {a : Nat}
    (hsm : LinkModel.SmallModel M cm lo a) {l : Kraken.Label} {S : Int}
    (h : M.symValue l = some S) : InWindow lo a S := by
  simp only [Link.LinkModel.symValue, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h; exact hsm.bind _ _ hx

/-- The PC-relative modifiers' values (GOT slots, PLT targets) are in the window. -/
theorem modValue_window {M : Link.LinkModel} {cm : CodeModel} {lo : Int} {a : Nat}
    (hsm : LinkModel.SmallModel M cm lo a) {m : SymModifier} (hm : m.pcRelative = true)
    {l : Kraken.Label} {S : Int} (h : M.modValue m l = some S) : InWindow lo a S := by
  simp only [Link.LinkModel.modValue, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  cases m <;> simp only [SymModifier.pcRelative, Bool.false_eq_true] at hm
  · exact hsm.got _ _ hx
  · exact hsm.bind _ _ hx
  · exact hsm.gottpoff _ _ hx
  · exact hsm.tlsgd _ _ hx
  · exact hsm.tlsld _ _ hx

/-- The TLS offsets are small. -/
theorem modValue_small {M : Link.LinkModel} {cm : CodeModel} {lo : Int} {a : Nat}
    (hsm : LinkModel.SmallModel M cm lo a) {m : SymModifier} (hm : m.pcRelative = false)
    {l : Kraken.Label} {S : Int} (h : M.modValue m l = some S) : S.natAbs + a < 2 ^ 31 := by
  simp only [Link.LinkModel.modValue, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  cases m <;> simp only [SymModifier.pcRelative, Bool.true_eq_false] at hm
  · exact hsm.tpoff _ _ hx
  · exact hsm.dtpoff _ _ hx

open Encode in
/-- **Range.** Under the small model, a fixup of a kind the code model allows resolves without
overflow: `S + A - P` (or `S + A`) is its exact value. -/
theorem Fixup.value_ok {M : Link.LinkModel} {cm : CodeModel} {lo : Int} {a : Nat}
    (hsm : LinkModel.SmallModel M cm lo a) (f : Fixup) (hk : cm.kindOk f.kind = true)
    (pc : Int) (hP : f.kind.pcrel = true → InWindow lo a (pc + f.offset))
    (hA : f.addend.natAbs ≤ a) {S : Int} (hS : f.target M.symValue M.modValue = some S) :
    f.value M.symValue pc M.modValue =
      .ok (S + f.addend - (if f.kind.pcrel then pc + f.offset else 0)) := by
  rw [Fixup.value_eq hS]
  obtain ⟨offset, kind, symbol, addend⟩ := f
  simp only [Fixup.target] at hS
  dsimp only at hk hP hA hS ⊢
  have hA' : -(a : Int) ≤ addend ∧ addend ≤ a := by omega
  have hlo := hsm.canonical
  cases kind <;> simp only [CodeModel.kindOk, Bool.false_eq_true] at hk <;>
    dsimp only [RelocKind.range, RelocKind.pcrel, RelocKind.modifier?] at hP hS ⊢ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_zero, forall_const] at hP ⊢
  case abs32 =>
    have := symValue_window hsm hS; have h0 := hsm.low (by simpa using hk); unfold InWindow at this
    rw [Int.emod_eq_of_lt (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]
  case abs32s =>
    have := symValue_window hsm hS; have h0 := hsm.low (by simpa using hk); unfold InWindow at this
    rw [signed_eq_of_small (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]
  case abs64 =>
    have := symValue_window hsm hS; unfold InWindow at this
    have e : signed 64 (S + addend) = S + addend := signed_eq_of_small (by omega) (by omega)
    rw [e, e]
  case pc64 =>
    have := symValue_window hsm hS; unfold InWindow at this hP
    have e : signed 64 (S + addend - (pc + offset)) = S + addend - (pc + offset) :=
      signed_eq_of_small (by omega) (by omega)
    rw [e, e]
  case pc32 =>
    have := symValue_window hsm hS; unfold InWindow at this hP
    rw [signed_eq_of_small (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]
  case tpoff64 | dtpoff64 =>
    have := modValue_small hsm rfl hS
    have e : signed 64 (S + addend) = S + addend := signed_eq_of_small (by omega) (by omega)
    rw [e, e]
  case tpoff32 | dtpoff32 =>
    have := modValue_small hsm rfl hS
    rw [signed_eq_of_small (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]
  all_goals
    have := modValue_window hsm rfl hS; unfold InWindow at this hP
    rw [signed_eq_of_small (by omega) (by omega), ite_eq_left ⟨by omega, by omega⟩]

/-- **Range, end to end.** A reference the code-model checker accepts (`refErrors` is empty),
other than one `as` resolves itself, is representable: the encoder's fixup for it (of its kind,
or a relaxable variant) resolves without overflow under the small model. -/
theorem representable {cm : CodeModel} {iePic : Bool} {pos : Pos} {sec : SectionName}
    {pre here : Bool} {r : Ref} (h : Check.refErrors cm iePic pos sec pre here r = [])
    (hres : r.resolvedByAs pre here = false) {k : RelocKind} (hk : r.kind? = some k)
    {M : Link.LinkModel} {lo : Int} {a : Nat} (hsm : LinkModel.SmallModel M cm lo a)
    (f : Fixup) (hf : RelocKind.sameRange k f.kind = true)
    (pc : Int) (hP : f.kind.pcrel = true → InWindow lo a (pc + f.offset))
    (hA : f.addend.natAbs ≤ a) {S : Int} (hS : f.target M.symValue M.modValue = some S) :
    f.value M.symValue pc M.modValue =
      .ok (S + f.addend - (if f.kind.pcrel then pc + f.offset else 0)) :=
  Fixup.value_ok hsm f
    (CodeModel.kindOk_of_sameRange hf (Check.refErrors_nil_kindOk h hres hk)) pc hP hA hS

end LeanX86Asm
