/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Feature
public import X86Asm.Encode.Lower

/-!
# The instruction checker

An instruction is accepted exactly when the encoder accepts it and the CPU features it needs
are enabled (`checkInstr_ok_iff`). There is no separate list of encodable forms: encodability
is defined by `X86Asm.Encode.encode`.

Rejections fall into three classes, which the tests keep apart:

* `unsupported`: outside the library's instruction set (AVX, AVX-512, SSSE3, SSE4.1, SHA,
  `.align` padding, constant expressions that are not a single relocation). GNU `as` accepts
  these.
* `unencodable`: no x86-64 encoding (`%ah` with REX, `%rsp` as an index, an 8-bit `lea`, ...).
  GNU `as` rejects these too.
* `featureDisabled`: encodable, but needs a CPU feature that is not enabled.
-/

@[expose] public section

namespace X86Asm

open Encode

/-- The CPU features enabled for a compilation. -/
abbrev FeatureSet := List Feature

/-- The optional CPU features an instruction needs. -/
def features : Instr → List Feature
  | .regular _ _ op _ =>
    match op with
    | .popcnt .. => [.popcnt]
    | .lzcnt .. => [.lzcnt]
    | .tzcnt .. => [.bmi1]
    | .cmpxchg16b .. => [.cx16]
    | .adcx .. | .adox .. => [.adx]
    | .mulx .. | .rorx .. | .shlx .. | .sarx .. | .shrx .. => [.bmi2]
    | _ => []
  | .avx _ _ op =>
    match op with
    | .vfmadd132ss .. | .vfmadd132sd .. | .vfmadd213ss .. | .vfmadd213sd ..
    | .vfmadd231ss .. | .vfmadd231sd .. | .vfmsub132ss .. | .vfmsub132sd ..
    | .vfmsub213ss .. | .vfmsub213sd .. | .vfmsub231ss .. | .vfmsub231sd ..
    | .vfnmadd132ss .. | .vfnmadd132sd .. | .vfnmadd213ss .. | .vfnmadd213sd ..
    | .vfnmadd231ss .. | .vfnmadd231sd .. | .vfnmsub132ss .. | .vfnmsub132sd ..
    | .vfnmsub213ss .. | .vfnmsub213sd .. | .vfnmsub231ss .. | .vfnmsub231sd .. => [.fma]
    | _ => []

/-- Why the checker rejects an instruction. -/
inductive InstrCheckError where
  /-- Outside the supported instruction set. -/
  | unsupported (e : EncodeError)
  /-- Not encodable. -/
  | unencodable (e : EncodeError)
  /-- Needs a CPU feature that is not enabled. -/
  | featureDisabled (f : Feature)
  deriving Repr

instance : ToString InstrCheckError where
  toString
    | .unsupported e => s!"unsupported: {e}"
    | .unencodable e => s!"unencodable: {e}"
    | .featureDisabled f => s!"needs CPU feature {f}"

/-- Check an instruction against the enabled features, returning its encoding. -/
def checkInstr (fs : FeatureSet) (i : Instr) (bs : BranchSize := .near) (movabs : Bool := false) :
    Except InstrCheckError Fragment :=
  match encode i bs movabs with
  | .error e => .error (if e.isUnsupported then .unsupported e else .unencodable e)
  | .ok frag =>
    match (features i).find? (· ∉ fs) with
    | some f => .error (.featureDisabled f)
    | none => .ok frag

/-- The checker accepts an instruction exactly when it encodes and its features are enabled. -/
theorem checkInstr_ok_iff (fs : FeatureSet) (i : Instr) (bs : BranchSize) (movabs : Bool)
    (frag : Fragment) :
    checkInstr fs i bs movabs = .ok frag ↔
      encode i bs movabs = .ok frag ∧ ∀ f ∈ features i, f ∈ fs := by
  unfold checkInstr
  split
  · rename_i e h
    split <;> simp [h]
  · rename_i frag' h
    simp only [h, Except.ok.injEq]
    split
    · rename_i f hf
      have := List.find?_some hf
      have hm := List.mem_of_find?_eq_some hf
      simp only [decide_eq_true_eq] at this
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ hall
      exact this (hall f hm)
    · rename_i hf
      simp only [List.find?_eq_none, decide_eq_true_eq, Decidable.not_not] at hf
      simp only [Except.ok.injEq]
      exact ⟨fun h => ⟨h, hf⟩, fun h => h.1⟩

/-- The checker reports `unsupported e` exactly when the encoder rejects the instruction with an
error `e` of the unsupported class. -/
theorem checkInstr_unsupported_iff (fs : FeatureSet) (i : Instr) (bs : BranchSize)
    (movabs : Bool) (e : EncodeError) :
    checkInstr fs i bs movabs = .error (.unsupported e) ↔
      encode i bs movabs = .error e ∧ e.isUnsupported = true := by
  unfold checkInstr
  split
  · rename_i e' h
    rw [h]
    split <;> simp_all <;> (rintro rfl; assumption)
  · rename_i frag h
    rw [h]
    split <;> simp

/-- The checker reports `unencodable e` exactly when the encoder rejects the instruction with an
error `e` of the unencodable class. -/
theorem checkInstr_unencodable_iff (fs : FeatureSet) (i : Instr) (bs : BranchSize)
    (movabs : Bool) (e : EncodeError) :
    checkInstr fs i bs movabs = .error (.unencodable e) ↔
      encode i bs movabs = .error e ∧ e.isUnsupported = false := by
  unfold checkInstr
  split
  · rename_i e' h
    rw [h]
    split <;> simp_all <;> (rintro rfl; assumption)
  · rename_i frag h
    rw [h]
    split <;> simp

/-- The checker reports `featureDisabled f` exactly when the instruction encodes and `f` is the
first of its features that is not enabled. -/
theorem checkInstr_featureDisabled_iff (fs : FeatureSet) (i : Instr) (bs : BranchSize)
    (movabs : Bool) (f : Feature) :
    checkInstr fs i bs movabs = .error (.featureDisabled f) ↔
      (∃ frag, encode i bs movabs = .ok frag) ∧ (features i).find? (· ∉ fs) = some f := by
  unfold checkInstr
  split
  · rename_i e' h
    simp only [h, reduceCtorEq, exists_const, false_and, iff_false]
    split <;> simp
  · rename_i frag h
    simp only [h, Except.ok.injEq, exists_eq', true_and]
    split
    · rename_i f' hf
      rw [hf]; simp
    · rename_i hf
      rw [hf]; simp

end X86Asm
