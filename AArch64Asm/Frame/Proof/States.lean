/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.States
public import AArch64Asm.Frame.Proof.StateSteps

/-!
# The frame code's states: proofs

Milestone 20, step 20.14d. **The ghosts follow the code**: one op per instruction
(`proOps_length`, `epiOps_length`), so the ghost after `k` ops describes the state after `k`
instructions.
-/

open Kraken.AArch64

@[expose] public section

namespace AArch64Asm.Frame

/-! ## One op per instruction -/

theorem pairs_length {α : Type} : ∀ l : List α, (pairs l).length = (l.length + 1) / 2
  | [] => by simp [pairs]
  | [_] => by simp [pairs]
  | _ :: _ :: l => by simp only [pairs, List.length_cons, pairs_length l]; omega

theorem storesProg_length (depth : Nat) :
    ∀ l : List (XReg × Nat × List VerifiedAsm.CfiDirective),
      (storesProg depth l).prog.length = (l.length + 1) / 2
  | [] => rfl
  | [x] => by rw [storesProg_one]; simp
  | x :: y :: l => by
    rw [storesProg_cons₂, List.length_cons, storesProg_length depth l]
    simp only [List.length_cons]
    omega

theorem reloadsProg_length (depth : Nat) :
    ∀ l : List (XReg × Nat × List VerifiedAsm.CfiDirective),
      (reloadsProg depth l).prog.length = (l.length + 1) / 2
  | [] => rfl
  | [x] => by rw [reloadsProg_one]; simp
  | x :: y :: l => by
    rw [reloadsProg_cons₂, List.length_append, reloadsProg_length depth l]
    simp only [List.length_cons, List.length_nil]
    omega

theorem storeOps_length {α : Type} (mk : Nat → ProOp) (l : List α) :
    (storeOps mk l).length = (l.length + 1) / 2 := by
  simp [storeOps, pairs_length]

theorem movScratch_length (r : XReg) (n : Nat) : (movScratch n).length = (movInto r n).length := by
  simp [movScratch, movInto_length]

theorem realignOps_length (d : Nat) (a : Adjust) (k : Nat) :
    (realignOps d a).length + 1 = (realignProg a k).length := by
  cases a with
  | none => rfl
  | imm n => rfl
  | shifted hi lo => by_cases h : lo = 0 <;> simp [realignOps, realignProg, h]
  | reg n => simp [realignOps, realignProg, movScratch_length .X16]

theorem subSpOps_length (a : Adjust) : (subSpOps a).length = (subSp a).length := by
  cases a with
  | none => rfl
  | imm n => rfl
  | shifted hi lo => by_cases h : lo = 0 <;> simp [subSpOps, subSp, h]
  | reg n => simp [subSpOps, subSp, movScratch_length .X16]

theorem addSpOps_length (a : Adjust) : (addSpOps a).length = (addSp a).length := by
  cases a with
  | none => rfl
  | imm n => rfl
  | shifted hi lo => by_cases h : lo = 0 <;> simp [addSpOps, addSp, h]
  | reg n => simp [addSpOps, addSp, movScratch_length .X16]

/-- A step of a prologue: the record's push, a `sub sp`, `setFp`, the realignment. -/
def Step.IsPro : Step → Prop
  | .pushRecord _ | .down _ | .setFp | .realign .. => True
  | .fromFp | .up _ | .popRecord _ => False

/-- A step of an epilogue: an `add sp`, `fromFp`, the record's pop. -/
def Step.IsEpi : Step → Prop
  | .up _ | .fromFp | .popRecord _ => True
  | .pushRecord _ | .down _ | .setFp | .realign .. => False

theorem ProOp.ofStep_length (d : Nat) {s : Step} (h : s.IsPro) :
    (ProOp.ofStep d s).length = (stepProg s).length := by
  cases s with
  | pushRecord n => rfl
  | down n => exact subSpOps_length _
  | setFp => rfl
  | realign a k =>
    simp only [ProOp.ofStep, List.length_append, List.length_singleton, stepProg]
    exact realignOps_length d a k
  | fromFp => exact h.elim
  | up _ => exact h.elim
  | popRecord _ => exact h.elim

theorem EpiOp.ofStep_length (f : Nat) {s : Step} (h : s.IsEpi) :
    (EpiOp.ofStep f s).length = (stepProg s).length := by
  cases s with
  | up n => exact addSpOps_length _
  | fromFp => rfl
  | popRecord n => rfl
  | pushRecord _ => exact h.elim
  | down _ => exact h.elim
  | setFp => exact h.elim
  | realign _ _ => exact h.elim

theorem flatMap_ofStep_length (d : Nat) {l : List Step} (h : ∀ s ∈ l, s.IsPro) :
    (l.flatMap (ProOp.ofStep d)).length = (l.flatMap stepProg).length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [List.flatMap_cons, List.length_append]
    rw [ProOp.ofStep_length d (h s (by simp)), ih fun s hs => h s (by simp [hs])]

theorem flatMap_epiOfStep_length (f : Nat) {l : List Step} (h : ∀ s ∈ l, s.IsEpi) :
    (l.flatMap (EpiOp.ofStep f)).length = (l.flatMap stepProg).length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [List.flatMap_cons, List.length_append]
    rw [EpiOp.ofStep_length f (h s (by simp)), ih fun s hs => h s (by simp [hs])]

namespace FrameConfig

variable (cfg : FrameConfig)

theorem prologue_isPro : ∀ s ∈ cfg.prologue, s.IsPro := by
  intro s hs
  cases s <;> first
    | trivial
    | (exfalso
       simp only [FrameConfig.prologue, prologueOf] at hs
       split at hs <;> simp at hs)

theorem epilogue_isEpi : ∀ s ∈ cfg.epilogue, s.IsEpi := by
  intro s hs
  cases s <;> first
    | trivial
    | (exfalso
       simp only [FrameConfig.epilogue, epilogueOf] at hs
       split at hs <;> simp at hs)

end FrameConfig

/-- **One op per instruction of the prologue.** -/
theorem proOps_length (cfg : FrameConfig) :
    (geometry cfg).proOps.length = (geometry cfg).enterProg.length := by
  have hpro := cfg.prologue_isPro
  rw [Geometry.enterProg_eq, Geometry.proOps]
  simp only [geometry_prologue] at hpro ⊢
  have hsv : (storeOps ProOp.saves (geometry cfg).saveSlots).length =
      (geometry cfg).saveProg.prog.length := by
    rw [storeOps_length, Geometry.saveProg, storesProg_length, List.length_map]
  have hgp : (storeOps ProOp.gps (geometry cfg).gpRegs).length =
      (geometry cfg).gpSaveProg.prog.length := by
    rw [storeOps_length, Geometry.gpSaveProg, storesProg_length]
  cases hp : cfg.prologue with
  | nil => simp only [List.length_append, hsv, hgp]
  | cons s rest =>
    rw [hp] at hpro
    simp only [List.length_append, hsv, hgp,
      ProOp.ofStep_length _ (hpro s (by simp)),
      flatMap_ofStep_length _ fun s hs => hpro s (List.mem_cons_of_mem _ hs)]

theorem reloadOps_length (g : Geometry) : g.reloadOps.length = g.reloadProg.prog.length := by
  rw [Geometry.reloadOps, Geometry.reloadProg, reloadsProg_length]
  simp [pairs_length]

/-- **One op per instruction of the epilogue.** -/
theorem epiOps_length (cfg : FrameConfig) :
    (geometry cfg).epiOps.length = (geometry cfg).leaveProg.length := by
  have hepi := cfg.epilogue_isEpi
  rw [Geometry.epiOps]
  simp only [geometry_epilogue] at hepi ⊢
  cases h : cfg.epilogue.reverse with
  | nil =>
    rw [List.reverse_eq_nil_iff] at h
    rw [Geometry.leaveProg_eq_nil _ (by rw [geometry_epilogue, h]), reloadOps_length]
  | cons last init =>
    have h' : cfg.epilogue = init.reverse ++ [last] := by
      rw [← List.reverse_reverse cfg.epilogue, h]; simp
    rw [Geometry.leaveProg_eq_snoc _ (by rw [geometry_epilogue, h'])]
    rw [h'] at hepi
    simp only [List.length_append, reloadOps_length,
      EpiOp.ofStep_length _ (hepi last (by simp)),
      flatMap_epiOfStep_length _ fun s hs => hepi s (List.mem_append_left _ hs)]

end AArch64Asm.Frame
