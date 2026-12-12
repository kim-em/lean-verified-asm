/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

import Kraken.Tactics
import Kraken.SeparationTactics
import Kraken.X64.Parser
public import Kraken.X64.Sep
public import LeanX86Asm.Frame.Dynamic

/-!
# The stack protector: contracts

The contracts of the canary blocks of `Frame.Code`, with the guard at `%fs:0x28` (glibc's
thread control block convention) given as a separation-logic cell `Slot g G`,
`G = fsBase + 0x28`.

* `canaryStore_spec`: the prologue's canary store copies the guard to the canary slot and leaves
  `%r11` zero (the guard is not left in a register).
* `canaryCheckProg_rbp`, `canaryCheckProg_rsp`: the comparison leaves `ZF` set exactly when the
  canary equals the guard (`CheckPost`), changing nothing but `%r11` and the flags.
* `canaryCheck_branch`, `canaryCheck_contract`: the epilogue's check followed by `jne fail` falls
  through on an intact canary and reaches `fail` (where `Frame.failPath` calls
  `__stack_chk_fail`) on an overwritten one.

Where the canary slot is (above every slot, below the saved registers) is
`FrameConfig.canary_between`.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

@[expose] public section

namespace LeanX86Asm.Frame

theorem fsAddr (b : BitVec 64) : b + BitVec.setWidth 64
    (BitVec.ofInt 64 0 + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 40)) = b + 40#64 := by
  congr 1

theorem fsAddr' (b : BitVec 64) : b + BitVec.setWidth 64
    (BitVec.ofInt 64 0 + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.ofNat 40).toInt) = b + 40#64 := by
  congr 1

theorem xor_zf (c g : UInt64) : (c.toBitVec ^^^ g.toBitVec == 0#64) = decide (c = g) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    apply UInt64.toBitVec_inj.mp
    have := congrArg (· ^^^ g.toBitVec) h
    simpa [BitVec.xor_assoc] using this
  · rintro rfl; simp

theorem addrOffNat (v : UInt64) (off : Nat) : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 v.toNat).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.ofNat off).toInt) = v.toBitVec + BitVec.ofNat 64 off := by
  have h : BitVec.ofInt 64 (Int64.ofNat off).toInt = BitVec.ofNat 64 off := by
    rw [Int64.toInt, BitVec.ofInt_toInt]; rfl
  rw [h]
  simp

set_option maxHeartbeats 1000000 in
theorem canaryStore_spec (off : Nat) [WellFormedLayout (canaryStoreProg off)] (G A : BitVec 64)
    (g : UInt64) (F : Mem 64 → Prop) :
    FragmentSpec (canaryStoreProg off)
      (fun s => s.fsBase.toBitVec + 40#64 = G ∧ s.regs.rsp.toBitVec + BitVec.ofNat 64 off = A ∧
        (s.dmem =⋆ Slot g G ⋆ Owned 8 A ⋆ F))
      (fun s s' => s'.regs = { s.regs with r11 := 0 } ∧ s'.zmms = s.zmms ∧ s'.df = s.df ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧ (s'.dmem =⋆ Slot g G ⋆ Slot g A ⋆ F)) := by
  rintro s ⟨hG, hA, hm⟩
  have hm1 := hm
  rw [Std.ExtHashMap.sep_assoc] at hm1
  have hm2 := hm
  rw [Std.ExtHashMap.sep_comm (Slot g G), Std.ExtHashMap.sep_assoc] at hm2
  obtain ⟨bs, hbs, hmem1⟩ := Owned.elim hm2
  clear hm2
  change Eventually (step1 (canaryStoreProg off).toExecutable) _ ⟨s, (canaryStoreProg off).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) only
    rw [fsAddr, hG]
    exact hm1
  case h_len => exact Int.toBytes_length _ _
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) only
    rw [addrOffNat, hA]
    exact hmem1
  case h_len => exact hbs
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true }) only [addrOffNat, hA]
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have h := Mem.storeInt_sep _ 8 bs _ _ ⟨hmem1, hbs⟩ g.toBitVec.toInt
    rw [Std.ExtHashMap.sep_assoc, ← Std.ExtHashMap.sep_assoc (Eq _) (Eq _),
      Std.ExtHashMap.sep_comm (Eq (List.At _ G)), Std.ExtHashMap.sep_assoc]
    exact h

attribute [local kstep] guardAddr guardOffset

/-- The canary's address expression from `%rbp` (dynamic frames). -/
abbrev rbpAddr (off : Int) : AddrExpr :=
  { base := some (.reg .rbp), idx := none, disp := .int64 (.ofInt off), seg := none }

/-- The canary's address expression from `%rsp` (static frames). -/
abbrev rspAddr (off : Nat) : AddrExpr :=
  { base := some (.reg .rsp), idx := none, disp := .int64 (.ofNat off), seg := none }

set_option maxHeartbeats 1000000 in
theorem canaryCheckProg_rbp (off : Int) [WellFormedLayout (canaryCheckProg (rbpAddr off))]
    (G A : BitVec 64) (c g : UInt64) (F : Mem 64 → Prop) :
    FragmentSpec (canaryCheckProg (rbpAddr off))
      (fun s => s.fsBase.toBitVec + 40#64 = G ∧ s.regs.rbp.toBitVec + BitVec.ofInt 64 off = A ∧
        (s.dmem =⋆ Slot g G ⋆ Slot c A ⋆ F))
      (fun s s' => s'.regs = { s.regs with r11 := c ^^^ g } ∧ s'.status.zf = decide (c = g) ∧
        s'.zmms = s.zmms ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧
        s'.dmem = s.dmem) := by
  rintro s ⟨hG, hA, hm⟩
  have hm1 : s.dmem =⋆ Slot c A ⋆ (Slot g G ⋆ F) := by
    rw [Std.ExtHashMap.sep_comm (Slot g G), Std.ExtHashMap.sep_assoc] at hm; exact hm
  have hm2 : s.dmem =⋆ Slot g G ⋆ (Slot c A ⋆ F) := by
    rw [Std.ExtHashMap.sep_assoc] at hm; exact hm
  clear hm
  change Eventually (step1 (canaryCheckProg (rbpAddr off)).toExecutable) _
    ⟨s, (canaryCheckProg (rbpAddr off)).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) only
    rw [addrOff, hA]
    exact hm1
  case h_len => exact Int.toBytes_length _ _
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) only [guardAddr, guardOffset, ConstExpr.interp!]
    rw [fsAddr', hG]
    exact hm2
  case h_len => exact Int.toBytes_length _ _
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp (config := { zetaDelta := true }) only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · simp (config := { zetaDelta := true }) only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact xor_zf c g

set_option maxHeartbeats 1000000 in
theorem canaryCheckProg_rsp (off : Nat) [WellFormedLayout (canaryCheckProg (rspAddr off))]
    (G A : BitVec 64) (c g : UInt64) (F : Mem 64 → Prop) :
    FragmentSpec (canaryCheckProg (rspAddr off))
      (fun s => s.fsBase.toBitVec + 40#64 = G ∧ s.regs.rsp.toBitVec + BitVec.ofNat 64 off = A ∧
        (s.dmem =⋆ Slot g G ⋆ Slot c A ⋆ F))
      (fun s s' => s'.regs = { s.regs with r11 := c ^^^ g } ∧ s'.status.zf = decide (c = g) ∧
        s'.zmms = s.zmms ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧
        s'.dmem = s.dmem) := by
  rintro s ⟨hG, hA, hm⟩
  have hm1 : s.dmem =⋆ Slot c A ⋆ (Slot g G ⋆ F) := by
    rw [Std.ExtHashMap.sep_comm (Slot g G), Std.ExtHashMap.sep_assoc] at hm; exact hm
  have hm2 : s.dmem =⋆ Slot g G ⋆ (Slot c A ⋆ F) := by
    rw [Std.ExtHashMap.sep_assoc] at hm; exact hm
  clear hm
  change Eventually (step1 (canaryCheckProg (rspAddr off)).toExecutable) _
    ⟨s, (canaryCheckProg (rspAddr off)).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) only
    rw [addrOffNat, hA]
    exact hm1
  case h_len => exact Int.toBytes_length _ _
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) only [guardAddr, guardOffset, ConstExpr.interp!]
    rw [fsAddr', hG]
    exact hm2
  case h_len => exact Int.toBytes_length _ _
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp (config := { zetaDelta := true }) only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · simp (config := { zetaDelta := true }) only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact xor_zf c g

/-- The post-condition of the canary comparison: `%r11 = canary ^ guard`, `ZF` iff equal, nothing
else changed but the flags. -/
def CheckPost (c g : UInt64) (s s' : MachineData) : Prop :=
  s'.regs = { s.regs with r11 := c ^^^ g } ∧ s'.status.zf = decide (c = g) ∧
    s'.zmms = s.zmms ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧
    s'.dmem = s.dmem

theorem canaryCheckProg_rbp_closed (off : Int) :
    (canaryCheckProg (rbpAddr off)).usedLabels = [] := rfl

theorem canaryCheckProg_rsp_closed (off : Nat) :
    (canaryCheckProg (rspAddr off)).usedLabels = [] := rfl

/-- **The epilogue's canary check branches on the comparison.** For any check `canaryCheckProg a`
meeting `CheckPost` (`canaryCheckProg_rbp`, `canaryCheckProg_rsp`) followed by `jne fail` and
code `rest` defining `fail` (at index `j` of `rest`): from the check's precondition, the run
reaches the instruction after the `jne` with the canary intact (`c = g`), or the label `fail`
(where `Frame.failPath` calls `__stack_chk_fail`) when it was overwritten (`c ≠ g`), with only
`%r11` and the flags changed either way. -/
theorem canaryCheck_branch (a : AddrExpr) (fail : Kraken.Label) (rest : _root_.Program)
    (hc : (canaryCheckProg a).usedLabels = [])
    [l : WellFormedLayout (canaryCheckProg a ++ (jneFail fail ++ rest))] (j : Nat)
    (hj : rest.findIdx? (·.isLabel fail) = some j) (P : MachineData → Prop) (c g : UInt64)
    (h : @FragmentSpec (canaryCheckProg a) (layoutLeft l) P (CheckPost c g)) (s : MachineData)
    (hs : P s) :
    Eventually (step1 (canaryCheckProg a ++ (jneFail fail ++ rest)).toExecutable)
      (fun st => CheckPost c g s st.data ∧
        (c = g ∧ st.pc = (canaryCheckProg a ++ (jneFail fail ++ rest)).toExecutable.addrOf 3 ∨
         c ≠ g ∧ st.pc = (canaryCheckProg a ++ (jneFail fail ++ rest)).toExecutable.addrOf (3 + j)))
      ⟨s, (canaryCheckProg a ++ (jneFail fail ++ rest)).toExecutable.startAddr⟩ := by
  have hl := Feasibility.Eventually.lift_left (p₁ := canaryCheckProg a) (p₂ := jneFail fail ++ rest)
    (l := l) (closed_of_nil hc) (Q := CheckPost c g s) (s := s) (h s hs)
  refine eventually_trans _ _ _ _ hl ?_
  rintro ⟨s', pc⟩ ⟨hpc, hq⟩
  dsimp only at hpc hq
  subst hpc
  have hk : (canaryCheckProg a ++ (jneFail fail ++ rest))[2]? =
      some (.instr (.regular .W64 .W64 (.jcc .nz fail) false)) := by
    simp [canaryCheckProg, jneFail]
  have hj' : (canaryCheckProg a ++ (jneFail fail ++ rest)).findIdx? (·.isLabel fail) =
      some (3 + j) := by
    simp only [Kraken.Directive.isLabel] at hj
    simp [canaryCheckProg, jneFail, List.findIdx?_cons, Kraken.Directive.isLabel]
    exact ⟨j, hj, by omega⟩
  refine step1_jcc (k := 2) hk hj' ?_
  have hz := hq.2.1
  simp only [CondCode.interp, hz]
  by_cases hcg : c = g
  · simp only [decide_eq_true hcg, Bool.not_true]
    exact .done _ ⟨hq, .inl ⟨hcg, rfl⟩⟩
  · simp only [decide_eq_false hcg, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨hq, .inr ⟨hcg, rfl⟩⟩

/-- The canary's address in the body of a frame: from `%rbp` in a dynamic frame, else from
`%rsp` (`FrameConfig.canaryAddr`). -/
def canaryLoc (cfg : FrameConfig) (s : MachineData) : BitVec 64 :=
  if cfg.dynamic then s.regs.rbp.toBitVec + BitVec.ofInt 64 cfg.canaryRbpOffset
  else s.regs.rsp.toBitVec + BitVec.ofNat 64 cfg.canaryOffset

/-- **The epilogue contract of the stack protector.** In a protected epilogue (the canary check
`cfg.canaryCheck fail` followed by code `rest` that defines `fail`), with the guard `g` at
`%fs:0x28` and the canary slot holding `c`: an intact canary (`c = g`) falls through to the
epilogue proper, an overwritten one (`c ≠ g`) reaches `fail`. Only `%r11` (left as `c ^ g`) and
the flags change. -/
theorem canaryCheck_contract (cfg : FrameConfig) (fail : Kraken.Label) (rest : _root_.Program)
    [l : WellFormedLayout (canaryCheckProg cfg.canaryAddr ++ (jneFail fail ++ rest))] (j : Nat)
    (hj : rest.findIdx? (·.isLabel fail) = some j) (G A : BitVec 64) (c g : UInt64)
    (F : Mem 64 → Prop) (s : MachineData) (hG : s.fsBase.toBitVec + 40#64 = G)
    (hA : canaryLoc cfg s = A) (hm : s.dmem =⋆ Slot g G ⋆ Slot c A ⋆ F) :
    Eventually (step1 (canaryCheckProg cfg.canaryAddr ++ (jneFail fail ++ rest)).toExecutable)
      (fun st => CheckPost c g s st.data ∧
        (c = g ∧ st.pc =
            (canaryCheckProg cfg.canaryAddr ++ (jneFail fail ++ rest)).toExecutable.addrOf 3 ∨
         c ≠ g ∧ st.pc =
            (canaryCheckProg cfg.canaryAddr ++ (jneFail fail ++ rest)).toExecutable.addrOf (3 + j)))
      ⟨s, (canaryCheckProg cfg.canaryAddr ++ (jneFail fail ++ rest)).toExecutable.startAddr⟩ := by
  unfold canaryLoc at hA
  by_cases hd : cfg.dynamic = true
  · have ha : cfg.canaryAddr = rbpAddr cfg.canaryRbpOffset := by
      simp [FrameConfig.canaryAddr, hd]
    rw [ite_eq_left hd] at hA
    refine canaryCheck_branch _ fail rest (by rw [ha]; rfl) j hj _ c g
      (@FragmentSpec.of_eq _ _ (congrArg canaryCheckProg ha) _ _
        (fun {_} => canaryCheckProg_rbp _ G A c g F) (layoutLeft l)) s ⟨hG, hA, hm⟩
  · have ha : cfg.canaryAddr = rspAddr cfg.canaryOffset := by
      simp [FrameConfig.canaryAddr, hd]
    rw [ite_eq_right hd] at hA
    refine canaryCheck_branch _ fail rest (by rw [ha]; rfl) j hj _ c g
      (@FragmentSpec.of_eq _ _ (congrArg canaryCheckProg ha) _ _
        (fun {_} => canaryCheckProg_rsp _ G A c g F) (layoutLeft l)) s ⟨hG, hA, hm⟩

end LeanX86Asm.Frame
