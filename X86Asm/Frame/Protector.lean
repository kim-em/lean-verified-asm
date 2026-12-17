/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

import Kraken.Tactics
import Kraken.SeparationTactics
import Kraken.X64.Parser
public import Kraken.X64.Sep
public import X86Asm.Frame.Dynamic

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

* `canaryStore_phase`, `spTail_spec`, `function_correct_dyn_sp`: the store, check and failure
  path composed with a dynamic frame (`fnProgSP`, the order `Frame.function` emits): an intact
  canary returns with `SysV.Ret`, an overwritten one reaches the failure label.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

@[expose] public section

open VerifiedAsm
namespace X86Asm.Frame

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
  have hl := machine.run_left (p₁ := canaryCheckProg a) (p₂ := jneFail fail ++ rest)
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
      (@FragmentSpec.of_eq X86Asm.machine _ _ (congrArg canaryCheckProg ha) _ _
        (fun {_} => canaryCheckProg_rbp _ G A c g F) (layoutLeft l)) s ⟨hG, hA, hm⟩
  · have ha : cfg.canaryAddr = rspAddr cfg.canaryOffset := by
      simp [FrameConfig.canaryAddr, hd]
    rw [ite_eq_right hd] at hA
    refine canaryCheck_branch _ fail rest (by rw [ha]; rfl) j hj _ c g
      (@FragmentSpec.of_eq X86Asm.machine _ _ (congrArg canaryCheckProg ha) _ _
        (fun {_} => canaryCheckProg_rsp _ G A c g F) (layoutLeft l)) s ⟨hG, hA, hm⟩

/-! ## A protected dynamic frame -/

open Std.ExtHashMap

/-- The registers the canary store and check change besides the frame's: `%r11` and the flags. -/
def checkClobbers : Clobbers := { gprs := [.r11], flags := true }

/-- The canary's slot: `canaryOffset` above the slot area base. -/
abbrev canarySlot (cfg : FrameConfig) (t : MachineData) : BitVec 64 :=
  slotBase cfg t + BitVec.ofNat 64 cfg.canaryOffset

/-- The guard's address, `%fs:0x28`. -/
abbrev guardLoc (t : MachineData) : BitVec 64 := t.fsBase.toBitVec + 40#64

/-- The slot area without the canary's slot. -/
def CanaryRest (cfg : FrameConfig) (t : MachineData) : Mem 64 → Prop :=
  Owned cfg.canaryOffset (slotBase cfg t) ⋆
    Owned (cfg.frameSize - cfg.canaryOffset - 8) (canarySlot cfg t + 8#64)

theorem owned_canary_split (cfg : FrameConfig) (t : MachineData) (hsp : cfg.stackProtector = true)
    (hfs : cfg.frameSize < 2 ^ 64) :
    Owned cfg.frameSize (slotBase cfg t) =
      Owned 8 (canarySlot cfg t) ⋆ CanaryRest cfg t := by
  have hw := cfg.canary_within hsp
  have e0 : Owned cfg.frameSize (slotBase cfg t) =
      Owned (cfg.canaryOffset + (8 + (cfg.frameSize - cfg.canaryOffset - 8))) (slotBase cfg t) := by
    congr 1; omega
  rw [e0, Owned.split _ _ _ (by omega), Owned.split _ _ _ (by omega), CanaryRest]
  ext m
  simp only [canarySlot]
  constructor <;> intro h <;> ecancel

theorem get_r11_update (q : CalleeSaved) (regs : Reg64s) (v : UInt64) :
    q.get { regs with r11 := v } = q.get regs := by
  cases q <;> rfl

theorem checkClobbers_agree (s s' : MachineData) (v : UInt64)
    (hr : s'.regs = { s.regs with r11 := v }) (hz : s'.zmms = s.zmms) (hd : s'.df = s.df)
    (hf : s'.fsBase = s.fsBase) (hg : s'.gsBase = s.gsBase) : checkClobbers.Agree s s' := by
  refine ⟨fun r hr' => ?_, fun _ _ => by rw [hz], fun h => absurd h (by simp [checkClobbers]),
    fun _ => hd, hf, hg⟩
  rw [hr]
  cases r <;> first | rfl | exact absurd List.mem_cons_self hr'

/-- **The prologue's canary store**, after `enter`: the guard `g` (at `%fs:0x28`) is copied into
the canary slot, and the dynamic frame invariant holds with the canary slot holding `g`. -/
theorem canaryStore_phase (cfg : FrameConfig) (hdyn : cfg.dynamic = true)
    (hsp : cfg.stackProtector = true) (e : Nat) (hd : cfg.frameBytes + e < 2 ^ 64)
    (R0 : Mem 64 → Prop) (g : UInt64) (ra : Int64) (t s1 : MachineData)
    (hinv : FrameInv cfg e (Slot g (guardLoc t) ⋆ R0) ra t s1) (hfs : s1.fsBase = t.fsBase) :
    ∀ [WellFormedLayout (canaryStoreProg cfg.canaryOffset)],
    FragmentSpec (canaryStoreProg cfg.canaryOffset) (fun s => s = s1)
      (fun _ s2 => FrameInvS cfg e (Slot g (canarySlot cfg t) ⋆ CanaryRest cfg t)
        (Slot g (guardLoc t) ⋆ R0) ra t s2 ∧ checkClobbers.Agree s1 s2) := by
  intro l
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv
  have hfs' : cfg.frameSize < 2 ^ 64 := by
    have : cfg.frameSize ≤ cfg.frameBytes := by unfold FrameConfig.frameBytes; omega
    omega
  have hB : s1.regs.rsp.toBitVec = slotBase cfg t := by
    rw [h2, FrameConfig.bodyRsp, redZone_of_dynamic hdyn]; rfl
  refine FragmentSpec.weaken (M := X86Asm.machine) (canaryStore_spec cfg.canaryOffset (guardLoc t) (canarySlot cfg t) g
    (RetCell ra t.regs.rsp.toBitVec ⋆ (SaveArea cfg.saveList t.regs t.regs.rsp.toBitVec ⋆
      (CanaryRest cfg t ⋆ (Reserve e (slotBase cfg t) ⋆ R0))))) ?_ ?_
  · rintro s rfl
    refine ⟨by rw [hfs], by rw [hB], ?_⟩
    have hm := h6
    clear h6
    rw [owned_canary_split cfg t hsp hfs'] at hm
    simp only [canarySlot, slotBase] at hm ⊢
    simp only [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm, Std.ExtHashMap.sep_comm_l] at hm ⊢
    exact hm
  · rintro s s2 rfl ⟨hr, hz, hd2, hf, hg, hm⟩
    refine ⟨⟨h1, by rw [hr]; exact h2, fun hfp => by rw [hr]; exact h3 hfp,
      fun q hq => by rw [hr, get_r11_update]; exact h4 q hq, by rw [hd2]; exact h5, ?_⟩,
      checkClobbers_agree _ _ _ hr hz hd2 hf hg⟩
    simp only [canarySlot, slotBase] at hm ⊢
    simp only [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm, Std.ExtHashMap.sep_comm_l] at hm ⊢
    exact hm

/-- A run of `p₂` from its directive `k` is a run of `p₁ ++ p₂` from directive `p₁.length + k`. -/
theorem lift_right_at {p₁ p₂ : _root_.Program} [l : WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₂.usedLabels ⊆ Kraken.Program.labels p₂) (k : Nat) {post : MachineState → Prop}
    {s : MachineData}
    (h : letI := l.drop p₁
      Eventually (step1 p₂.toExecutable) post ⟨s, p₂.toExecutable.addrOf k⟩) :
    Eventually (step1 (p₁ ++ p₂).toExecutable) post
      ⟨s, (p₁ ++ p₂).toExecutable.addrOf (p₁.length + k)⟩ := by
  have := Eventually.append_right p₁ p₂ hbound _ _ h
  rw [← VerifiedAsm.Layout.addrOf_drop p₁ p₂ (l := l.toLayout) k]
  exact this

theorem popsProg_instrs : ∀ (rs : List CalleeSaved), ∀ x ∈ popsProg rs, ∃ i, x = .instr i
  | [] => by simp [popsProg]
  | r :: rs => by
    intro x hx
    simp only [popsProg, List.mem_append] at hx
    rcases hx with hx | hx
    · exact popsProg_instrs rs x hx
    · cases r <;> simp_all [popInstr]

theorem leaveProg_instrs (cfg : FrameConfig) : ∀ x ∈ cfg.leaveProg, ∃ i, x = .instr i := by
  intro x hx
  simp only [FrameConfig.leaveProg, List.mem_append] at hx
  rcases hx with hx | hx | hx
  · unfold FrameConfig.deallocProg at hx
    split at hx
    · simp_all [rspFromRbp]
    · split at hx <;> simp_all [addRsp]
  · exact popsProg_instrs _ x hx
  · unfold FrameConfig.fpRestoreProg at hx
    split at hx <;> simp_all [popRbp]

/-- The failure path's code. -/
def failProg (fail : Kraken.Label) (cm : CodeModel) : _root_.Program := (failPath fail cm).prog

theorem usedLabels_failProg (fail : Kraken.Label) (cm : CodeModel) :
    (failProg fail cm).usedLabels = [] := by
  cases cm <;> rfl

/-- The code after the body of a protected dynamic frame: the canary check, the branch to the
failure path, the epilogue, `ret`, and the failure path. -/
def spTail (cfg : FrameConfig) (fail : Kraken.Label) (cm : CodeModel) : _root_.Program :=
  canaryCheckProg cfg.canaryAddr ++ (jneFail fail ++ (cfg.leaveProg ++ (retInstr ++ failProg fail cm)))

theorem findIdx_fail (cfg : FrameConfig) (fail : Kraken.Label) (cm : CodeModel) :
    (cfg.leaveProg ++ (retInstr ++ failProg fail cm)).findIdx? (·.isLabel fail) =
      some (cfg.leaveProg.length + 1) := by
  have h0 : cfg.leaveProg.findIdx? (·.isLabel fail) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨i, rfl⟩ := leaveProg_instrs cfg x hx
    rfl
  rw [List.findIdx?_append, h0]
  simp [retInstr, failProg, failPath, List.findIdx?_cons, Kraken.Directive.isLabel]
  omega

theorem canaryLoc_dyn (cfg : FrameConfig) (hdyn : cfg.dynamic = true) (t s : MachineData)
    (hbp : s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 8) :
    canaryLoc cfg s = canarySlot cfg t := by
  simp only [canaryLoc, hdyn, ↓reduceIte, hbp, canarySlot, slotBase,
    FrameConfig.canaryRbpOffset]
  have : BitVec.ofInt 64 ((cfg.canaryOffset : Int) - cfg.frameBytes + 8) =
      BitVec.ofNat 64 cfg.canaryOffset - BitVec.ofNat 64 cfg.frameBytes + 8#64 := by
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_neg,
      BitVec.ofInt_natCast, BitVec.ofInt_natCast]
    have : BitVec.ofInt 64 8 = 8#64 := rfl
    rw [this]; bv_omega
  rw [this]; bv_omega

set_option maxHeartbeats 1000000 in
/-- **The protected epilogue of a dynamic frame**: from the dynamic frame invariant with the
canary slot holding `c` and the guard `g` at `%fs:0x28`, the code after the body returns to
`ra` with `SysV.Ret` if the canary is intact (`c = g`), and reaches the failure label (whose
next instruction calls `__stack_chk_fail`) otherwise. -/
theorem spTail_spec (cfg : FrameConfig) (hdyn : cfg.dynamic = true)
    (hsp : cfg.stackProtector = true) (e : Nat) (hd : cfg.frameBytes + e < 2 ^ 64)
    (fail : Kraken.Label) (cm : CodeModel) [l : WellFormedLayout (spTail cfg fail cm)]
    (R0' : Mem 64 → Prop) (g c : UInt64) (ra : Int64) (t s2 : MachineData)
    (SR : UInt64 → Mem 64 → Prop) (hSR : ∀ c m, SR c m → CanaryRest cfg t m)
    (hinv : FrameInvD cfg e (Slot c (canarySlot cfg t) ⋆ SR c) (Slot g (guardLoc t) ⋆ R0') ra t s2)
    (hfs : s2.fsBase = t.fsBase) :
    Eventually (step1 (spTail cfg fail cm).toExecutable)
      (fun st => (c = g ∧ st.pc = ra ∧ SysV.Ret (cfg.frameBytes + e) (Slot g (guardLoc t) ⋆ R0') ra t st.data ∧
          (checkClobbers ∪ (cfg.leaveClobbers ∪ cfg.leaveClobbers)).Agree s2 st.data) ∨
        (c ≠ g ∧ st.pc = (spTail cfg fail cm).toExecutable.addrOf (3 + (cfg.leaveProg.length + 1))))
      ⟨s2, (spTail cfg fail cm).toExecutable.startAddr⟩ := by
  obtain ⟨h1, he, hlo, hhi, hbp, hq, hdf, hm⟩ := hinv
  have hfs' : cfg.frameSize < 2 ^ 64 := by
    have : cfg.frameSize ≤ cfg.frameBytes := by unfold FrameConfig.frameBytes; omega
    omega
  have hm' : s2.dmem =⋆ Slot g (guardLoc t) ⋆ Slot c (canarySlot cfg t) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (SaveArea cfg.saveList t.regs t.regs.rsp.toBitVec ⋆
        (SR c ⋆ (Reserve e (slotBase cfg t) ⋆ R0')))) := by
    simp only [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm, Std.ExtHashMap.sep_comm_l] at hm ⊢
    exact hm
  have hc := canaryCheck_contract cfg fail (cfg.leaveProg ++ (retInstr ++ failProg fail cm))
    (l := l) (cfg.leaveProg.length + 1) (findIdx_fail cfg fail cm) (guardLoc t) (canarySlot cfg t)
    c g _ s2 (by rw [hfs]) (canaryLoc_dyn cfg hdyn t s2 hbp) hm'
  refine eventually_trans _ _ _ _ hc ?_
  rintro ⟨s3, pc⟩ ⟨⟨hr3, hz3, hzm3, hd3, hf3, hg3, hm3⟩, hbr⟩
  dsimp only at hbr hr3 hzm3 hd3 hf3 hg3 hm3
  rcases hbr with ⟨hcg, rfl⟩ | ⟨hcg, rfl⟩
  rotate_left
  · exact .done _ (.inr ⟨hcg, rfl⟩)
  subst hcg
  have hag3 : checkClobbers.Agree s2 s3 :=
    checkClobbers_agree _ _ _ hr3 hzm3 hd3 hf3 hg3
  -- the frame invariant after the check (only `%r11` and the flags changed)
  have hinv3 : FrameInvD cfg e (Slot c (canarySlot cfg t) ⋆ SR c) (Slot c (guardLoc t) ⋆ R0') ra t s3 := by
    refine ⟨h1, he, by rw [hr3]; exact hlo, by rw [hr3]; exact hhi, by rw [hr3]; exact hbp,
      fun q hq' => by rw [hr3, get_r11_update]; exact hq q hq', by rw [hd3]; exact hdf, ?_⟩
    rw [hm3]; exact hm
  have hS : ∀ m, (Slot c (canarySlot cfg t) ⋆ SR c) m → Owned cfg.frameSize (slotBase cfg t) m := by
    intro m hm0
    rw [owned_canary_split cfg t hsp hfs']
    exact Std.ExtHashMap.sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (hSR c) hm0
  have e3 : (3 : Nat) = (canaryCheckProg cfg.canaryAddr).length + ((jneFail fail).length + 0) := rfl
  rw [e3]
  refine lift_right_at (l := l) (by
    intro x hx
    have hj : (jneFail fail).usedLabels = [fail] := rfl
    have hr : retInstr.usedLabels = [] := rfl
    rw [usedLabels_append, usedLabels_append, usedLabels_leaveProg, usedLabels_append,
      usedLabels_failProg, hj, hr] at hx
    simp only [List.append_nil, List.mem_singleton] at hx
    subst hx
    exact List.mem_filterMap.2 ⟨.label x, by simp [failProg, failPath], rfl⟩) _ ?_
  refine lift_right_at (l := l.drop (canaryCheckProg cfg.canaryAddr)) (closed_of_nil (by
    rw [usedLabels_append, usedLabels_leaveProg, usedLabels_append, usedLabels_failProg]; rfl)) _ ?_
  rw [Kraken.Executable.addrOf_zero]
  refine FragmentSpec.seq_exit (M := X86Asm.machine) (l := (l.drop (canaryCheckProg cfg.canaryAddr)).drop (jneFail fail))
    (closed_of_nil (usedLabels_leaveProg cfg))
    (closed_of_nil (by rw [usedLabels_append, usedLabels_failProg]; rfl))
    (@leave_dyn_spec cfg hdyn e _ _ ra t hd hS (layoutLeft _)) hinv3 ?_
  rintro s4 ⟨⟨hsp4, hsaved, hdf4, hm4⟩, hag4⟩
  refine Eventually.append_left (layout := layoutRight _) _ _ (closed_of_nil rfl) _ _ ?_
  refine eventually_weaken _ _ _ _ ?_ (@ret_spec ((layoutRight _).take retInstr) _ ra _ s4 hsp4 hm4)
  rintro st ⟨hpc, hr5, hz5, hs5, hd5, hf5, hg5, hm5⟩
  have hag5 : cfg.leaveClobbers.Agree s4 st.data := by
    refine ⟨fun r hr => ?_, fun v _ => by rw [hz5], fun _ => hs5, fun _ => hd5, hf5, hg5⟩
    rw [hr5]
    cases r <;> first | rfl | exact absurd List.mem_cons_self hr
  refine .inl ⟨rfl, hpc, ⟨?_, by rw [hd5, hdf4], ?_, ?_⟩, hag3.trans (hag4.trans hag5)⟩
  · rw [hr5]
  · have h := fun q => (get_rsp_update q s4.regs _).symm.trans (hsaved q)
    simp only [SysV.SavedRegs, hr5]
    exact ⟨h .rbx, h .rbp, h .r12, h .r13, h .r14, h .r15⟩
  · rw [hm5]
    exact Owned.intro hm4 (Int.toBytes_length _ _)

/-- A protected function with a dynamic frame: the prologue, the canary store, the body, the
canary check and branch to `fail`, the epilogue, `ret`, and the failure path (`fail:` and the
call to `__stack_chk_fail`), in the order `Frame.function` emits them. -/
def fnProgSP (cfg : FrameConfig) (body : _root_.Program) (fail : Kraken.Label) (cm : CodeModel) :
    _root_.Program :=
  cfg.enterProg ++ (canaryStoreProg cfg.canaryOffset ++ (body ++ spTail cfg fail cm))

/-- **Prologue, canary store, body, canary check and epilogue compose for a protected dynamic
frame.** As `function_correct_dyn`, for a configuration with `cfg.stackProtector`: the guard `g`
is at `%fs:0x28` (in `R`, as `Slot g (guardLoc t)`), the body starts with the canary slot holding
`g` and must keep the guard and `%fs` base; it may change the canary slot to any `c`, about
which it establishes `K c`. Then for some such `c`: if `c = g` the procedure returns with
`SysV.Ret` and `Q`, and otherwise it reaches the failure label, whose next instruction calls
`__stack_chk_fail`. (`function_correct_dyn_sp_intact`: a body that keeps the canary returns.) -/
theorem function_correct_dyn_sp (cfg : FrameConfig) (hdyn : cfg.dynamic = true)
    (hre : cfg.realign = false) (hsp : cfg.stackProtector = true) (e : Nat)
    (hd : cfg.frameBytes + e < 2 ^ 64) (body : _root_.Program)
    (hlbl : body.usedLabels ⊆ Kraken.Program.labels body) (fail : Kraken.Label) (cm : CodeModel)
    [l : WellFormedLayout (fnProgSP cfg body fail cm)] (R0 R0' : Mem 64 → Prop) (g : UInt64)
    (ra : Int64) (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (he : e ≤ (slotBase cfg t).toNat)
    (SR : UInt64 → Mem 64 → Prop) (hSR : ∀ c m, SR c m → CanaryRest cfg t m)
    (K : UInt64 → Prop)
    (hdisj : d.disjoint (checkClobbers ∪ cfg.leaveClobbers) = true) (hQ : ReadsOnly d (Q t))
    (hbody : @FragmentSpec body (layoutLeft (layoutRight (layoutRight l)))
        (fun s => FrameInvD cfg e (Slot g (canarySlot cfg t) ⋆ CanaryRest cfg t)
            (Slot g (guardLoc t) ⋆ R0) ra t s ∧ (cfg.enterClobbers ∪ checkClobbers).Agree t s)
        (fun _ s => ∃ c, K c ∧ FrameInvD cfg e (Slot c (canarySlot cfg t) ⋆ SR c)
            (Slot g (guardLoc t) ⋆ R0') ra t s ∧ s.fsBase = t.fsBase ∧ Q t s))
    (hcall : SysV.Call (cfg.frameBytes + e) (Slot g (guardLoc t) ⋆ R0) ra t) :
    Eventually (step1 (fnProgSP cfg body fail cm).toExecutable)
      (fun st => ∃ c, K c ∧
        ((c = g ∧ st.pc = ra ∧
            SysV.Ret (cfg.frameBytes + e) (Slot g (guardLoc t) ⋆ R0') ra t st.data ∧ Q t st.data) ∨
          (c ≠ g ∧ st.pc = (fnProgSP cfg body fail cm).toExecutable.addrOf (cfg.enterProg.length +
            ((canaryStoreProg cfg.canaryOffset).length +
              (body.length + (3 + (cfg.leaveProg.length + 1))))))))
      ⟨t, (fnProgSP cfg body fail cm).toExecutable.startAddr⟩ := by
  have hct : (spTail cfg fail cm).usedLabels ⊆ Kraken.Program.labels (spTail cfg fail cm) := by
    intro x hx
    have hj : (jneFail fail).usedLabels = [fail] := rfl
    have hr : retInstr.usedLabels = [] := rfl
    have hc : (canaryCheckProg cfg.canaryAddr).usedLabels = [] := by
      unfold FrameConfig.canaryAddr; split <;> rfl
    rw [spTail, usedLabels_append, usedLabels_append, usedLabels_append, usedLabels_leaveProg,
      usedLabels_append, usedLabels_failProg, hj, hr, hc] at hx
    simp only [List.nil_append, List.append_nil, List.mem_singleton] at hx
    subst hx
    exact List.mem_filterMap.2 ⟨.label x, by simp [spTail, failProg, failPath], rfl⟩
  have hcl : (body ++ spTail cfg fail cm).usedLabels ⊆
      Kraken.Program.labels (body ++ spTail cfg fail cm) := by
    intro x hx
    rw [usedLabels_append] at hx
    simp only [Kraken.Program.labels, List.filterMap_append, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact .inl (hlbl hx)
    · exact .inr (hct hx)
  have hcl2 : (canaryStoreProg cfg.canaryOffset ++ (body ++ spTail cfg fail cm)).usedLabels ⊆
      Kraken.Program.labels (canaryStoreProg cfg.canaryOffset ++ (body ++ spTail cfg fail cm)) := by
    intro x hx
    rw [usedLabels_append] at hx
    simp only [Kraken.Program.labels, List.filterMap_append, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · cases hx
    · have := hcl hx
      simp only [Kraken.Program.labels, List.filterMap_append, List.mem_append] at this
      exact .inr this
  refine FragmentSpec.seq_exit (M := X86Asm.machine) (l := l) (closed_of_nil (usedLabels_enterProg cfg)) hcl2
    (@enter_spec_gen cfg hre e _ ra t hd (layoutLeft l)) ⟨rfl, hcall⟩ ?_
  rintro s1 ⟨hinv1, hag1⟩
  refine FragmentSpec.seq_exit (M := X86Asm.machine) (l := layoutRight l) (closed_of_nil rfl) hcl
    (@canaryStore_phase cfg hdyn hsp e hd R0 g ra t s1 hinv1 hag1.2.2.2.2.1
      (layoutLeft (layoutRight l))) rfl ?_
  rintro s2 ⟨hinv2, hag2⟩
  refine FragmentSpec.seq_exit (M := X86Asm.machine) (l := layoutRight (layoutRight l)) hlbl hct
    hbody ⟨hinv2.toD hdyn he, hag1.trans hag2⟩ ?_
  rintro s3 ⟨c, hk, hinv3, hfs3, hq3⟩
  refine eventually_weaken _ _ _ _ ?_
    (@spTail_spec cfg hdyn hsp e hd fail cm (layoutRight (layoutRight (layoutRight l))) R0' g c ra
      t s3 SR hSR hinv3 hfs3)
  rintro st (⟨rfl, hpc, hret, hag⟩ | ⟨hne, hpc⟩)
  · refine ⟨c, hk, .inl ⟨rfl, hpc, hret, Clobbers.frame hdisj hQ (Clobbers.Agree.mono ?_ hag) hq3⟩⟩
    refine ⟨fun r hr => ?_, fun v hv => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp_all [List.mem_append]
  · refine ⟨c, hk, .inr ⟨hne, hpc.trans ?_⟩⟩
    exact (VerifiedAsm.Layout.addrOf_drop (l := (l.toLayout.drop _).drop _) body (spTail cfg fail cm) _).trans
      ((VerifiedAsm.Layout.addrOf_drop (l := l.toLayout.drop _) (canaryStoreProg cfg.canaryOffset) _ _).trans
        (VerifiedAsm.Layout.addrOf_drop (l := l.toLayout) cfg.enterProg _ _))

/-- **A body that keeps the canary returns.** `function_correct_dyn_sp` with the body leaving the
canary slot holding the guard `g`: the procedure goes from `SysV.Call` to `SysV.Ret` with `Q`. -/
theorem function_correct_dyn_sp_intact (cfg : FrameConfig) (hdyn : cfg.dynamic = true)
    (hre : cfg.realign = false) (hsp : cfg.stackProtector = true) (e : Nat)
    (hd : cfg.frameBytes + e < 2 ^ 64) (body : _root_.Program)
    (hlbl : body.usedLabels ⊆ Kraken.Program.labels body) (fail : Kraken.Label) (cm : CodeModel)
    [l : WellFormedLayout (fnProgSP cfg body fail cm)] (R0 R0' : Mem 64 → Prop) (g : UInt64)
    (ra : Int64) (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (he : e ≤ (slotBase cfg t).toNat)
    (SR : UInt64 → Mem 64 → Prop) (hSR : ∀ c m, SR c m → CanaryRest cfg t m)
    (hdisj : d.disjoint (checkClobbers ∪ cfg.leaveClobbers) = true) (hQ : ReadsOnly d (Q t))
    (hbody : @FragmentSpec body (layoutLeft (layoutRight (layoutRight l)))
        (fun s => FrameInvD cfg e (Slot g (canarySlot cfg t) ⋆ CanaryRest cfg t)
            (Slot g (guardLoc t) ⋆ R0) ra t s ∧ (cfg.enterClobbers ∪ checkClobbers).Agree t s)
        (fun _ s => FrameInvD cfg e (Slot g (canarySlot cfg t) ⋆ SR g)
            (Slot g (guardLoc t) ⋆ R0') ra t s ∧ s.fsBase = t.fsBase ∧ Q t s))
    (hcall : SysV.Call (cfg.frameBytes + e) (Slot g (guardLoc t) ⋆ R0) ra t) :
    Eventually (step1 (fnProgSP cfg body fail cm).toExecutable)
      (fun st => st.pc = ra ∧
        SysV.Ret (cfg.frameBytes + e) (Slot g (guardLoc t) ⋆ R0') ra t st.data ∧ Q t st.data)
      ⟨t, (fnProgSP cfg body fail cm).toExecutable.startAddr⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (function_correct_dyn_sp cfg hdyn hre hsp e hd body hlbl
    fail cm R0 R0' g ra Q d t he SR hSR (· = g) hdisj hQ
    (FragmentSpec.weaken (M := X86Asm.machine) hbody (fun _ h => h) fun _ _ _ h => ⟨g, rfl, h⟩) hcall)
  rintro st ⟨c, rfl, ⟨_, h⟩ | ⟨hne, _⟩⟩
  · exact h
  · exact absurd rfl hne

end X86Asm.Frame
