/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

import Kraken.Tactics
import Kraken.SeparationTactics
import Kraken.X64.Parser
public import X86Asm.Frame.Body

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

Two more examples use the same frame and helper: `memCall_correct` calls through
`call *(%rax)`, and `condCall_correct` calls on one side of a `je` only, by
`function_correct_grun`.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Parser
open Kraken.X64.Stack
open Std.ExtHashMap

@[expose] public section

open VerifiedAsm
namespace X86Asm.Frame.CallExample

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

/-- `frames_ex_helper` (just `ret`), run in a whole program `[] ++ (fnProg cfg body ++ helper)`:
from any state just after a call with return address `ra'`, it returns there with `SysV.Ret`,
for any reservation `n` and rest of memory `F`, and the run stops at that return (the first state matching `Returned`). -/
theorem helper_spec (cfg : FrameConfig) (body : _root_.Program)
    [l : WellFormedLayout ([] ++ (fnProg cfg body ++ helper))] (n : Nat) (F : Mem 64 → Prop)
    (ra' : Int64) (s : MachineData) (hs : SysV.Call n F ra' s) :
    Eventually (gstepUntil machine RspAligned ([] ++ (fnProg cfg body ++ helper)).toExecutable
        (Returned ra' s))
      (fun st => st.pc = ra' ∧ SysV.Ret n F ra' s st.data ∧ True)
      ⟨s, @Kraken.Labels.label! ([] ++ (fnProg cfg body ++ helper)).toExecutable.labels
        "frames_ex_helper"⟩ := by
  let F₀ := fnProg cfg body
  let lH := layoutRight (p₁ := F₀) (layoutRight (p₁ := ([] : _root_.Program)) l)
  have sH : @Sub _ _ helper lH.toLayout ([] ++ (fnProg cfg body ++ helper)) l.toLayout
      (0 + F₀.length) :=
    (Sub.right (l := layoutRight (p₁ := ([] : _root_.Program)) l) F₀ helper).trans
      (Sub.right (l := l) [] _)
  have sR : @Sub _ _ retInstr (layoutRight (p₁ := [.label "frames_ex_helper"]) lH).toLayout
      helper lH.toLayout 1 :=
    Sub.right (l := lH) [.label "frames_ex_helper"] retInstr
  have sRW := sR.trans sH
  -- The label is the helper's first directive, of size 0, so its address is the `ret`'s.
  have hlbl : @Kraken.Labels.label? helper.toExecutable.labels "frames_ex_helper" =
      some (helper.toExecutable.addrOf 0) :=
    Kraken.label?_eq_some_addrOf (p := helper) (k := 0) rfl
  have hstart : @Kraken.Labels.label! ([] ++ (fnProg cfg body ++ helper)).toExecutable.labels
      "frames_ex_helper" =
      ([] ++ (fnProg cfg body ++ helper)).toExecutable.addrOf (0 + F₀.length + 1 + 0) := by
    rw [Kraken.Labels.label!_of_label? (sH.labels _ _ hlbl)]
    have h0 := @Sub.addr _ _ _ (layoutRight (p₁ := [.label "frames_ex_helper"]) lH).toLayout _ _ _
      sRW 0 (Nat.zero_le _)
    have h1 := @Sub.addr _ _ _ (layoutRight (p₁ := [.label "frames_ex_helper"]) lH).toLayout _ _ _
      sR 0 (Nat.zero_le _)
    refine Eq.trans ?_ (h1.symm.trans h0)
    have hc : helper.toExecutable.program[0]? =
        some { directive := .label "frames_ex_helper", size := 0 } := by
      rfl
    rw [helper.toExecutable.addrOf_succ hc]
    simp
  have hk : ([] ++ (fnProg cfg body ++ helper))[0 + F₀.length + 1 + 0]? =
      some (.instr (.regular .W64 .W64 .ret false)) := by
    rw [@Sub.get _ _ _ (layoutRight (p₁ := [.label "frames_ex_helper"]) lH).toLayout _ _ _ sRW 0
      (by decide)]
    rfl
  obtain ⟨-, hdf, hm⟩ := hs
  rw [hstart]
  refine eventually_weaken _ _ _ _ ?_ (ret_stepUntil hk s _ ra' _
    (fun ⟨_, h⟩ => by simp at h) rfl hm)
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
    Eventually (gstep machine RspAligned exProg.toExecutable)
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
    refine FragmentSpec.weaken (M := X86Asm.machine) (spill_spec B (RetCell ra t.regs.rsp.toBitVec ⋆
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
      fun _ _ => True, fun _ h => h, fun s _ => @targetIs_label _ l.toLayout _ _ s,
      fun s _ s' _ hc => @helper_spec exCfg (bodyProg exParts) l _ _ _ s' hc, fun _ _ _ h _ => h⟩
  · -- `movq (%rsp), %rax`
    refine FragmentSpec.weaken (M := X86Asm.machine) (reload_spec B t.regs.rdi (RetCell ra t.regs.rsp.toBitVec ⋆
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

/-! ## A memory-indirect call: `call *(%rax)`

The same frame; the body is the single call `call *(%rax)`, where the caller passes in `%rax` a
pointer to a readable cell holding the helper's address. -/

/-- `(%rax)`. -/
def raxCell : AddrExpr := { base := some (.reg .rax), idx := none, disp := .int64 0, seg := none }

def memParts : List BodyPart := [Frame.call (.mem raxCell)]

def memProg : _root_.Program := [] ++ (fnProg exCfg (bodyProg memParts) ++ helper)

/-- The helper's address, as the 8-byte cell value. -/
abbrev helperCell [WellFormedLayout memProg] : UInt64 :=
  UInt64.ofBitVec (@Kraken.Labels.label! memProg.toExecutable.labels "frames_ex_helper").toBitVec

theorem trivial_readsOnly (t : MachineData) : ReadsOnly {} (fun _ : MachineData => True) :=
  fun _ _ _ h => h

/-- **The memory-indirect call example is correct**: with `%rax` pointing at a cell holding the
helper's address (in the caller's memory `R`), the procedure calls the helper through the cell
and returns, every call aligned. -/
theorem memCall_correct [l : WellFormedLayout memProg] (R₀ : Mem 64 → Prop) (ra : Int64)
    (t : MachineData)
    (hcall : SysV.Call (exCfg.frameBytes + 8) (Slot helperCell t.regs.rax.toBitVec ⋆ R₀) ra t) :
    Eventually (gstep machine RspAligned memProg.toExecutable)
      (fun st => st.pc = ra ∧
        SysV.Ret (exCfg.frameBytes + 8) (Slot helperCell t.regs.rax.toBitVec ⋆ R₀) ra t st.data ∧
        True)
      ⟨t, memProg.toExecutable.addrOf 0⟩ := by
  have hok : ∀ b ∈ memParts, b.ok = true := by decide
  refine @function_correct_calls exCfg exCfg_static 8 (by rw [exCfg_frameBytes]; omega) memParts
    hok [] helper l _ _ ra (fun _ _ => True) {} t (by decide) (trivial_readsOnly t) ?_
    hcall
  let B := slotBase exCfg t
  let S := Owned exCfg.frameSize B
  refine ⟨fun s => FrameInv exCfg 8 (Slot helperCell t.regs.rax.toBitVec ⋆ R₀) ra t s,
    ⟨rfl, Nat.le_refl _, S, Slot helperCell t.regs.rax.toBitVec ⋆ R₀, S,
      Slot helperCell t.regs.rax.toBitVec ⋆ R₀,
      fun _ => @Kraken.Labels.label! memProg.toExecutable.labels "frames_ex_helper",
      fun _ _ => True, fun _ h => h.1, fun s hs => ?_,
      fun s _ s' _ hc => @helper_spec exCfg (bodyProg memParts) l _ _ _ s' hc,
      fun _ _ _ h _ => h⟩, fun _ h => ⟨h, trivial⟩⟩
  -- The target: the cell at `%rax` (= the entry `%rax`) holds the helper's address.
  obtain ⟨hinv, hag⟩ := hs
  have hrax : s.regs.rax = t.regs.rax := UInt64.toBitVec_inj.mp (hag.1 .rax
    (by rw [show exCfg.enterClobbers.gprs = [.rsp] from rfl]; simp))
  have haddr : ∀ p, @MachineData.linear ⟨.W64⟩ s raxCell.seg
      (@AddrExpr.interp memProg.toExecutable.labels _ ⟨.W64⟩ raxCell s.regs p) =
      t.regs.rax.toBitVec := by
    intro p
    simp [MachineData.linear, AddrExpr.interp, raxCell, ConstExpr.interp!, BitVec.toAddressSize,
      BitVec.signed, BitVec.take, Reg64s.get64, hrax]
  have hm := hinv.2.2.2.2.2
  rw [← sep_assoc] at hm
  change s.dmem =⋆ _ ⋆ _ ⋆ Owned exCfg.frameSize (slotBase exCfg t) ⋆
    Reserve 8 (slotBase exCfg t) ⋆ _ ⋆ R₀ at hm
  have hcell := @targetIs_mem _ l.toLayout (([] : _root_.Program).length + exCfg.enterProg.length) raxCell s
    (Int.toBytes 8 helperCell.toBitVec.toInt) _
    (by
      rw [haddr]
      have : s.dmem =⋆ Slot helperCell t.regs.rax.toBitVec ⋆
          (RetCell ra t.regs.rsp.toBitVec ⋆ SaveArea exCfg.saveList t.regs t.regs.rsp.toBitVec ⋆
            Owned exCfg.frameSize (slotBase exCfg t) ⋆ Reserve 8 (slotBase exCfg t) ⋆ R₀) := by
        have : s.dmem =⋆ Slot helperCell t.regs.rax.toBitVec ⋆ RetCell ra t.regs.rsp.toBitVec ⋆
            SaveArea exCfg.saveList t.regs t.regs.rsp.toBitVec ⋆
            Owned exCfg.frameSize (slotBase exCfg t) ⋆
            Reserve 8 (slotBase exCfg t) ⋆ R₀ := by ecancel
        simpa only [sep_assoc] using this
      exact this)
    (Int.toBytes_length _ _)
  have he : Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 helperCell.toBitVec.toInt)))
      = @Kraken.Labels.label! memProg.toExecutable.labels "frames_ex_helper" := by
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    simp
  rw [he] at hcell
  exact hcell

/-! ## A conditional call: `test; je .Lskip; call helper; .Lskip:`

The body is not a sequence of parts (the call is skipped on one path), so this example uses
`function_correct_grun` directly, with a guarded run of the whole body built by hand. -/

def condBody : _root_.Program := ⸨prog|
  testq %rdi, %rdi
  je .Lskip
  call frames_ex_helper
.Lskip:
⸩

def condProg : _root_.Program := [] ++ (fnProg exCfg condBody ++ helper)

theorem condBody_length : condBody.length = 4 := rfl

/-- **The conditional-call example is correct**: whichever way the branch goes, the procedure
returns with `SysV.Ret`, every call executed aligned. -/
theorem condCall_correct [l : WellFormedLayout condProg] (R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) (hcall : SysV.Call (exCfg.frameBytes + 8) R ra t) :
    Eventually (gstep machine RspAligned condProg.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret (exCfg.frameBytes + 8) R ra t st.data ∧ True)
      ⟨t, condProg.toExecutable.addrOf 0⟩ := by
  let n := ([] : _root_.Program).length + exCfg.enterProg.length
  letI lB := (bodyLayout (cfg := exCfg) (body := condBody) (X := []) (Y := helper) l).toLayout
  have sB : Sub condBody condProg n := Sub.fnBody exCfg condBody [] helper (l := l)
  have hget : ∀ k : Nat, k < 4 → condProg[n + k]? = condBody[k]? := fun k hk => sB.get k hk
  have haddr : ∀ k : Nat, k ≤ 4 → condBody.toExecutable.addrOf k =
      condProg.toExecutable.addrOf (n + k) := fun k hk => @Sub.addr _ _ _ _ _ _ _ sB k hk
  refine function_correct_grun exCfg exCfg_static 8 (by rw [exCfg_frameBytes]; omega) condBody
    [] helper (l := l) R R ra (fun _ _ => True) {} t (by decide) (trivial_readsOnly t) ?_ hcall
  rw [condBody_length]
  -- `testq %rdi, %rdi`: only the flags change.
  refine GRun.trans (b := condProg.toExecutable.addrOf (n + 1))
    (Q := fun _ s => FrameInv exCfg 8 R ra t s) ?_ fun _ _ => ?_
  · rintro s ⟨hinv, -⟩
    refine geventually_of_interp (hget 0 (by decide)) (fun h => absurd h (by decide)) ?_
    simp [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All, RegOrMem.interp,
      Operand.interp]
    exact ⟨hinv, hinv⟩
  -- `je .Lskip`, then either straight to `.Lskip`, or the call first.
  intro s hinv
  have hlbl : @Kraken.Labels.label? condBody.toExecutable.labels ".Lskip" =
      some (condBody.toExecutable.addrOf 3) :=
    Kraken.label?_eq_some_addrOf (p := condBody) (k := 3) rfl
  have hskip : @Kraken.Labels.label! condProg.toExecutable.labels ".Lskip" =
      condProg.toExecutable.addrOf (n + 3) := by
    rw [Kraken.Labels.label!_of_label? (sB.labels _ _ hlbl), haddr 3 (by decide)]
  have hlab := GRun.label (W := condProg) (k := n + 3) (lbl := ".Lskip")
    (by rw [hget 3 (by decide)]; rfl) RspAligned (FrameInv exCfg 8 R ra t)
  refine eventually_trans _ _ _ _ (jcc_step (W := condProg) (k := n + 1) (cc := .z)
    (lbl := ".Lskip") (post := fun st => (st.pc = condProg.toExecutable.addrOf (n + 3) ∨
      st.pc = condProg.toExecutable.addrOf (n + 2)) ∧ st.data = s)
    (by rw [hget 1 (by decide)]; rfl) ⟨.inl hskip, rfl⟩ ⟨.inr rfl, rfl⟩) ?_
  rintro ⟨s', pc⟩ ⟨hpc | hpc, hs'⟩ <;> dsimp only at hpc hs' <;> subst hpc <;> rw [hs']
  · -- Taken: the label.
    exact eventually_weaken _ _ _ _ (fun st ⟨hpc, h⟩ => ⟨hpc, by rw [h]; exact ⟨hinv, trivial⟩⟩)
      (hlab s hinv)
  · -- Not taken: the call, then the label.
    have hrule := call_rule exCfg exCfg_static (by decide) (Nat.le_refl 8) (by decide)
      (W := condProg) (j := n + 2) (hget 2 (by decide))
      (S := Owned exCfg.frameSize (slotBase exCfg t)) (R := R)
      (S' := Owned exCfg.frameSize (slotBase exCfg t)) (R' := R) (ra := ra) (t := t)
      (P := FrameInv exCfg 8 R ra t) (M := fun _ _ => True)
      (fun _ => @Kraken.Labels.label! condProg.toExecutable.labels "frames_ex_helper")
      (fun s _ => @targetIs_label _ l.toLayout _ _ s)
      (fun _ h => FrameInvS.of_frameInv h)
      (fun s _ s' _ hc => @helper_spec exCfg condBody l _ _ _ s' hc)
    refine eventually_trans _ _ _ _ (hrule s hinv) ?_
    rintro ⟨s2, pc⟩ ⟨hpc, hinv2, -⟩
    dsimp only at hpc; subst hpc
    exact eventually_weaken _ _ _ _ (fun st ⟨hpc, h⟩ => ⟨hpc, by
      rw [h]; exact ⟨hinv2.toFrameInv (fun _ h => h), trivial⟩⟩)
      (hlab s2 (hinv2.toFrameInv (fun _ h => h)))

end X86Asm.Frame.CallExample
