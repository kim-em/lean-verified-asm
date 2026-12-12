/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Feature
import LeanX86Asm.Encode.Lower

/-!
# The instruction checker

An instruction is accepted exactly when the encoder accepts it and the CPU features it needs
are enabled (`checkInstr_ok_iff`). There is no separate list of encodable forms: encodability
is defined by `LeanX86Asm.Encode.encode`.

Rejections fall into three classes, which the tests keep apart:

* `unsupported`: outside the library's instruction set (AVX, AVX-512, BMI2, ADX, SSSE3,
  SSE4.1, SHA, `.align` padding, constant expressions that are not a single relocation). GNU
  `as` accepts these.
* `unencodable`: no x86-64 encoding (`%ah` with REX, `%rsp` as an index, an 8-bit `lea`, ...).
  GNU `as` rejects these too.
* `featureDisabled`: encodable, but needs a CPU feature that is not enabled.
-/

namespace LeanX86Asm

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
    | _ => []
  | .avx .. => []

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

end LeanX86Asm
