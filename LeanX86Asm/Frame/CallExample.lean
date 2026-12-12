/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

import Kraken.Tactics
import Kraken.SeparationTactics
import Kraken.X64.Parser
public import LeanX86Asm.Frame.Body

/-!
# Example: a procedure that calls a local helper and keeps a spill across the call

`exProg` is the whole program: the procedure `fnProg exCfg (bodyProg exParts)` followed by the
helper `frames_ex_helper` (which just returns). The procedure has one 8-byte spill slot. Its body

    movq %rdi, (%rsp)          (spill the argument)
    call frames_ex_helper
    movq (%rsp), %rax          (reload it)

returns its argument. `ex_correct` proves it, with `function_correct_calls`: a guarded run of
the whole program from `SysV.Call` to `SysV.Ret` with `%rax` = the entry `%rdi`, every call
aligned. The spill survives the call because the call rule hands the slot's contents to the
callee as part of the memory it leaves alone (`FrameInvS`, with the slot predicate
`Slot rdi B ⋆ Owned 16 (B + 8)`).
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Std.ExtHashMap

@[expose] public section

namespace LeanX86Asm.Frame.CallExample

/-- One 8-byte spill slot, not a leaf: `frameSize = 24`, no saves, `%rsp = E - 24` in the
body. -/
def exCfg : FrameConfig := { slots := [{ size := 8, purpose := .spill }] }

def spill : _root_.Program := ⸨prog| movq %rdi, (%rsp) ⸩
def reload : _root_.Program := ⸨prog| movq (%rsp), %rax ⸩

def exParts : List BodyPart := [.seg spill, callLabel "frames_ex_helper", .seg reload]

def helper : _root_.Program := .label "frames_ex_helper" :: retInstr

/-- The whole program. -/
def exProg : _root_.Program := [] ++ (fnProg exCfg (bodyProg exParts) ++ helper)

theorem exCfg_static : exCfg.static = true := by decide
theorem exCfg_frameBytes : exCfg.frameBytes = 24 := by decide

/-! ## The two segments -/

theorem spill_spec {_ : WellFormedLayout spill} (A : BitVec 64) (F : Mem 64 → Prop) :
    FragmentSpec spill
      (fun s => s.regs.rsp.toBitVec = A ∧ (s.dmem =⋆ Owned 8 A ⋆ F))
      (fun s s' => s'.regs = s.regs ∧ s'.zmms = s.zmms ∧ s'.status = s.status ∧ s'.df = s.df ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧ (s'.dmem =⋆ Slot s.regs.rdi A ⋆ F)) := by
  rintro s ⟨hA, hmem⟩
  obtain ⟨bs, hbs, hmem1⟩ := Owned.elim hmem
  have hst := Mem.storeInt_sep _ 8 bs _ _ ⟨hmem1, hbs⟩ s.regs.rdi.toBitVec.toInt
  change Eventually (step1 spill.toExecutable) _ ⟨s, spill.toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true })
    rw [hA]
    exact hmem1
  case h_len => exact hbs
  kstep
  tactic =>
  subst hA
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simpa (config := { zetaDelta := true }) using hst

theorem reload_spec {_ : WellFormedLayout reload} (A : BitVec 64) (v : UInt64) (F : Mem 64 → Prop) :
    FragmentSpec reload
      (fun s => s.regs.rsp.toBitVec = A ∧ (s.dmem =⋆ Slot v A ⋆ F))
      (fun s s' => s'.regs = { s.regs with rax := v } ∧ s'.zmms = s.zmms ∧
        s'.status = s.status ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧
        s'.dmem = s.dmem) := by
  rintro s ⟨hA, hmem⟩
  change Eventually (step1 reload.toExecutable) _ ⟨s, reload.toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true })
    rw [hA]
    exact hmem
  case h_len => exact Int.toBytes_length _ _
  kstep
  tactic =>
  subst hA
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp (config := { zetaDelta := true }) [roundtrip]

/-! ## The helper -/

/-- `frames_ex_helper` (just `ret`), run in the whole program: from any state just after a
call with return address `ra'`, it returns there with `SysV.Ret`, for any reservation `n` and
rest of memory `F`. -/
theorem helper_spec [l : WellFormedLayout exProg] (n : Nat) (F : Mem 64 → Prop) (ra' : Int64)
    (s : MachineData) (hs : SysV.Call n F ra' s) :
    Eventually (gstep RspAligned exProg.toExecutable)
      (fun st => st.pc = ra' ∧ SysV.Ret n F ra' s st.data ∧ True)
      ⟨s, @Kraken.Labels.label! exProg.toExecutable.labels "frames_ex_helper"⟩ := by
  let F₀ := fnProg exCfg (bodyProg exParts)
  let lH := layoutRight (p₁ := F₀) (layoutRight (p₁ := ([] : _root_.Program)) l)
  have sH : @Sub helper lH.toLayout exProg l.toLayout (0 + F₀.length) :=
    (Sub.right (l := layoutRight (p₁ := ([] : _root_.Program)) l) F₀ helper).trans
      (Sub.right (l := l) [] _)
  have sR : @Sub retInstr (layoutRight (p₁ := [.label "frames_ex_helper"]) lH).toLayout
      helper lH.toLayout 1 :=
    Sub.right (l := lH) [.label "frames_ex_helper"] retInstr
  -- The label is the helper's first directive, of size 0, so its address is the `ret`'s.
  have hlbl : @Kraken.Labels.label? helper.toExecutable.labels "frames_ex_helper" =
      some (helper.toExecutable.addrOf 0) :=
    Kraken.label?_eq_some_addrOf (p := helper) (k := 0) rfl
  have hstart : @Kraken.Labels.label! exProg.toExecutable.labels "frames_ex_helper" =
      (@Kraken.Program.toExecutable _ _ retInstr
        (layoutRight (p₁ := [.label "frames_ex_helper"]) lH).toLayout).startAddr := by
    rw [Kraken.Labels.label!_of_label? (sH.labels _ _ hlbl)]
    have h0 := @Sub.addr _ (layoutRight (p₁ := [.label "frames_ex_helper"]) lH).toLayout _ _ _
      sR 0 (Nat.zero_le _)
    rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at h0
    refine Eq.trans ?_ h0.symm
    have hc : helper.toExecutable.program[0]? =
        some { directive := .label "frames_ex_helper", size := 0 } := by
      rfl
    rw [helper.toExecutable.addrOf_succ hc]
    simp
  obtain ⟨-, hdf, hm⟩ := hs
  rw [hstart]
  refine eventually_weaken _ _ _ _ ?_ (GEventually.of_sub (sR.trans sH) (fun _ h => by cases h)
    (@GEventually.of_noCalls retInstr (layoutRight (p₁ := [.label "frames_ex_helper"]) lH).toLayout
      rfl RspAligned _ _
      (@ret_spec (layoutRight (p₁ := [.label "frames_ex_helper"]) lH) _ ra' _ s rfl hm)))
  rintro st ⟨hpc, hr, -, -, hd, -, -, hmem⟩
  refine ⟨hpc, ⟨by rw [hr], by rw [hd, hdf], ?_, ?_⟩, trivial⟩
  · simp [SysV.SavedRegs, hr]
  · rw [hmem]
    exact Owned.intro hm (Int.toBytes_length _ _)

/-! ## The procedure -/

/-- The result: `%rax` is the entry `%rdi`. -/
def Result (t s : MachineData) : Prop := s.regs.rax = t.regs.rdi

def resultClobbers : Clobbers := { gprs := [.rax] }

theorem result_readsOnly (t : MachineData) : ReadsOnly resultClobbers (Result t) := by
  rintro s s' ⟨hg, -⟩ h
  have := hg .rax (by simp [resultClobbers])
  simp only [Result] at h ⊢
  rw [← h]
  exact UInt64.toBitVec_inj.mp this

/-- **The example procedure is correct**: it returns its argument, and every call executed
(its own call of the helper) is aligned. -/
theorem ex_correct [l : WellFormedLayout exProg] (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hcall : SysV.Call (exCfg.frameBytes + 8) R ra t) :
    Eventually (gstep RspAligned exProg.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret (exCfg.frameBytes + 8) R ra t st.data ∧ Result t st.data)
      ⟨t, exProg.toExecutable.addrOf 0⟩ := by
  have hok : ∀ b ∈ exParts, b.ok = true := by decide
  have hdisj : resultClobbers.disjoint exCfg.leaveClobbers = true := by decide
  refine @function_correct_calls exCfg exCfg_static 8 (by rw [exCfg_frameBytes]; omega) exParts
    hok [] helper l R R ra Result resultClobbers t hdisj (result_readsOnly t) ?_ hcall
  -- The slot area, with the spilled argument in the first 8 bytes.
  let B := slotBase exCfg t
  let S := Slot t.regs.rdi B ⋆ Owned 16 (B + 8)
  have hrz : exCfg.useRedZone = false := by decide
  have hsp : ∀ s, FrameInvS exCfg 8 S R ra t s ∨ FrameInv exCfg 8 R ra t s →
      s.regs.rsp.toBitVec = B := by
    rintro s (h | h) <;>
    · rw [h.2.1, FrameConfig.bodyRsp, hrz]; rfl
  have hS : ∀ m, S m → Owned exCfg.frameSize B m := by
    intro m hm
    have : exCfg.frameSize = 8 + 16 := by decide
    rw [this, Owned.split 8 16 B (by omega)]
    exact sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) hm
  refine ⟨fun s => FrameInvS exCfg 8 S R ra t s, ?_, fun s => FrameInvS exCfg 8 S R ra t s, ?_,
    fun s => FrameInv exCfg 8 R ra t s ∧ Result t s, ?_, fun _ h => h⟩
  · -- `movq %rdi, (%rsp)`
    have h24 : exCfg.frameSize = 8 + 16 := by decide
    refine FragmentSpec.weaken (spill_spec B (RetCell ra t.regs.rsp.toBitVec ⋆
      SaveArea exCfg.saveList t.regs t.regs.rsp.toBitVec ⋆ Owned 16 (B + 8) ⋆ Reserve 8 B ⋆ R))
      ?_ ?_
    · rintro s ⟨hinv, -⟩
      refine ⟨hsp s (.inr hinv), ?_⟩
      have hm := hinv.2.2.2.2.2
      rw [h24, Owned.split 8 16 _ (by omega)] at hm
      change s.dmem =⋆ _ ⋆ _ ⋆ (Owned 8 B ⋆ Owned 16 (B + 8)) ⋆ Reserve 8 B ⋆ R at hm
      have : s.dmem =⋆ Owned 8 B ⋆ RetCell ra t.regs.rsp.toBitVec ⋆
          SaveArea exCfg.saveList t.regs t.regs.rsp.toBitVec ⋆ Owned 16 (B + 8) ⋆
          Reserve 8 B ⋆ R := by ecancel
      simpa only [sep_assoc] using this
    · rintro s s' ⟨hinv, hag⟩ ⟨hregs, -, -, hdf, -, -, hm⟩
      have hrdi : s.regs.rdi = t.regs.rdi :=
        UInt64.toBitVec_inj.mp (hag.1 .rdi
          (by rw [show exCfg.enterClobbers.gprs = [.rsp] from rfl]; simp))
      obtain ⟨hE, hsp', hfp, hq, hdf0, -⟩ := hinv
      refine ⟨hE, by rw [hregs]; exact hsp', fun h => by rw [hregs]; exact hfp h,
        fun q hq' => by rw [hregs]; exact hq q hq', by rw [hdf]; exact hdf0, ?_⟩
      rw [hrdi] at hm
      change s'.dmem =⋆ _ ⋆ _ ⋆ (Slot t.regs.rdi B ⋆ Owned 16 (B + 8)) ⋆ Reserve 8 B ⋆ R
      ecancel
  · -- `call frames_ex_helper`: the slots `S` and the rest `R` are handed to the helper and
    -- come back unchanged.
    refine ⟨rfl, Nat.le_refl _, S, R, S, R,
      fun _ => @Kraken.Labels.label! exProg.toExecutable.labels "frames_ex_helper",
      fun _ _ => True, fun _ h => h, fun s _ ret => ?_, fun s _ s' _ hc => helper_spec _ _ _ s' hc,
      fun _ _ _ h _ => h⟩
    exact @interp_callLabel exProg.toExecutable.labels _ s _ ret
  · -- `movq (%rsp), %rax`
    refine FragmentSpec.weaken (reload_spec B t.regs.rdi (RetCell ra t.regs.rsp.toBitVec ⋆
      SaveArea exCfg.saveList t.regs t.regs.rsp.toBitVec ⋆ Owned 16 (B + 8) ⋆ Reserve 8 B ⋆ R))
      ?_ ?_
    · intro s hinv
      refine ⟨hsp s (.inl hinv), ?_⟩
      have hm := hinv.2.2.2.2.2
      change s.dmem =⋆ _ ⋆ _ ⋆ (Slot t.regs.rdi B ⋆ Owned 16 (B + 8)) ⋆ Reserve 8 B ⋆ R at hm
      have : s.dmem =⋆ Slot t.regs.rdi B ⋆ RetCell ra t.regs.rsp.toBitVec ⋆
          SaveArea exCfg.saveList t.regs t.regs.rsp.toBitVec ⋆ Owned 16 (B + 8) ⋆
          Reserve 8 B ⋆ R := by ecancel
      simpa only [sep_assoc] using this
    · rintro s s' hinv ⟨hregs, -, -, hdf, -, -, hm⟩
      obtain ⟨hE, hsp', hfp, hq, hdf0, hm0⟩ := hinv
      have hinv' : FrameInvS exCfg 8 S R ra t s' :=
        ⟨hE, by rw [hregs]; exact hsp', fun h => by rw [hregs]; exact hfp h,
          fun q hq' => by rw [hregs]; cases q <;> exact hq _ hq', by rw [hdf]; exact hdf0,
          by rw [hm]; exact hm0⟩
      exact ⟨hinv'.toFrameInv hS, by rw [Result, hregs]⟩

end LeanX86Asm.Frame.CallExample
