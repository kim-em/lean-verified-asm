/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Feature
public import AArch64Asm.Encode.Encode

/-!
# The AArch64 instruction checker

An instruction is accepted exactly when the encoder accepts it and the features it needs are
enabled (`checkInstr_ok_iff`). There is no separate list of encodable forms: encodability is
defined by `AArch64Asm.Encode.encode`.

Rejections fall into three classes:

* `unsupported`: outside the encoder's instruction set (literal loads, a relocation modifier
  outside the instruction forms that take it, constant expressions no field takes). GNU `as`
  accepts many of these.
* `unencodable`: no A64 encoding (an immediate out of range, a register of the wrong width,
  an unpredictable writeback or pair load, a store-exclusive status register that is also a
  stored register or the base, a `casp` of registers that are not even-numbered pairs), or a
  form GNU `as` would silently assemble as a different instruction (`ldr` with an unscaled
  offset, `add` of a negative immediate, `movz #-1`): `docs/ASM-aarch64.md` lists them.
* `featureDisabled`: encodable, but needs a feature that is not enabled: `retaa`/`retab`
  without `pauth`; the atomic memory operations (`ldadd`, `ldclr`, `ldeor`, `ldset`, `swp`),
  `cas` and `casp`, at every size and ordering, without `lse`; `ldapr`, `ldaprb` and `ldaprh`
  without `rcpc`. The other milestone 20 forms (`dmb`, `clrex`, `ldar`/`stlr` and the
  exclusives) are in the Armv8.0-A baseline.
-/

@[expose] public section

namespace AArch64Asm

open Kraken.AArch64
open AArch64Asm.Encode
open VerifiedAsm.Encode (Fragment)

/-- The features enabled for a compilation. -/
abbrev FeatureSet := List Feature

/-- The optional features an instruction needs. -/
def features (i : Instr) : List Feature :=
  match i with
  | ⟨_, .RETA _⟩ => [.pauth]
  | ⟨_, .LDAPR ..⟩ | ⟨_, .LDAPRB ..⟩ | ⟨_, .LDAPRH ..⟩ => [.rcpc]
  | ⟨_, .ATOMIC ..⟩ | ⟨_, .ATOMICB ..⟩ | ⟨_, .ATOMICH ..⟩ | ⟨_, .CAS ..⟩ | ⟨_, .CASB ..⟩
  | ⟨_, .CASH ..⟩ | ⟨_, .CASP ..⟩ => [.lse]
  | _ => []

/-- Why the checker rejects an instruction. -/
inductive InstrCheckError where
  /-- Outside the supported instruction set. -/
  | unsupported (e : EncodeError)
  /-- Not encodable (or silently rewritten by GNU `as`). -/
  | unencodable (e : EncodeError)
  /-- Needs a feature that is not enabled. -/
  | featureDisabled (f : Feature)
  deriving Repr

instance : ToString InstrCheckError where
  toString
    | .unsupported e => s!"unsupported: {e}"
    | .unencodable e => s!"unencodable: {e}"
    | .featureDisabled f => s!"needs feature {f}"

/-- Check an instruction against the enabled features, returning its encoding. -/
def checkInstr (fs : FeatureSet) (i : Instr) : Except InstrCheckError (Fragment RelocKind) :=
  match encode i with
  | .error e => .error (if e.isUnsupported then .unsupported e else .unencodable e)
  | .ok frag =>
    match (features i).find? (· ∉ fs) with
    | some f => .error (.featureDisabled f)
    | none => .ok frag

/-- The checker accepts an instruction exactly when it encodes and its features are enabled. -/
theorem checkInstr_ok_iff (fs : FeatureSet) (i : Instr) (frag : Fragment RelocKind) :
    checkInstr fs i = .ok frag ↔ encode i = .ok frag ∧ ∀ f ∈ features i, f ∈ fs := by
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
theorem checkInstr_unsupported_iff (fs : FeatureSet) (i : Instr) (e : EncodeError) :
    checkInstr fs i = .error (.unsupported e) ↔ encode i = .error e ∧ e.isUnsupported = true := by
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
theorem checkInstr_unencodable_iff (fs : FeatureSet) (i : Instr) (e : EncodeError) :
    checkInstr fs i = .error (.unencodable e) ↔
      encode i = .error e ∧ e.isUnsupported = false := by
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
theorem checkInstr_featureDisabled_iff (fs : FeatureSet) (i : Instr) (f : Feature) :
    checkInstr fs i = .error (.featureDisabled f) ↔
      (∃ frag, encode i = .ok frag) ∧ (features i).find? (· ∉ fs) = some f := by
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

end AArch64Asm
