/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

import Kraken.Tactics
import Kraken.SeparationTactics
import Kraken.X64.Parser
public import Kraken.X64.Sep
public import X86Asm.Frame.Spec
public import X86Asm.Step
public import X86Asm.Feasibility.JumpTable

/-!
# The dynamic area: contracts

The contracts of the dynamic-area blocks of `Frame.Code` and of a whole procedure with a dynamic
area.

* `dynAllocProg_spec`: `dynAllocProg` moves `%rsp` from `C` down to
  `dynTarget C N k O = ((C - N) & -2^k) - O` (clobbering only `%r11` and the flags), touching
  only memory in the callees' reservation (`Reserve d C`), with the page probes inside it
  (each load or `orq $0` is a no-op on memory). `dynBlock_le` and `dynBlock_aligned` show the
  block `[T + O, T + O + N)` lies below `C` and is `2^k`-aligned; a size that would wrap traps
  (`ud2`).
* `mark_spec`, `release_spec`, `mark_dynAlloc_release`: saving `%rsp` in an `%rbp` slot and
  restoring it releases the allocation, leaving every register but `%r11` and the result
  register as before, and memory as before.
* `FrameInvD`: the frame invariant with the dynamic area `[%rsp, slotBase)` taken from the
  callees' reservation. Static slots are addressed from `%rbp = E - 8`, which no allocation
  changes, so the slot area predicate `S` is untouched by `FrameInvD.dynAllocProg`.
* `leave_dyn_spec`, `function_correct_dyn`: the epilogue restores `%rsp` from `%rbp`, so the
  composition theorem holds for dynamic frames, with a slot area of any size. The protected
  form is `function_correct_dyn_sp` in `X86Asm.Frame.Protector`.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

@[expose] public section

open VerifiedAsm
namespace X86Asm.Frame

theorem step1_jcc {W : _root_.Program} [WellFormedLayout W] {k j : Nat} {cc : CondCode}
    {lbl : Kraken.Label} (hk : W[k]? = some (.instr (.regular .W64 .W64 (.jcc cc lbl) false)))
    (hj : W.findIdx? (·.isLabel lbl) = some j) {post : MachineState → Prop} {s : MachineData}
    (h : if cc.interp s.status = true then
        Eventually (step1 W.toExecutable) post ⟨s, W.toExecutable.addrOf j⟩
      else Eventually (step1 W.toExecutable) post ⟨s, W.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 W.toExecutable) post ⟨s, W.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, Operation.interp,
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf hj)]
  split <;> simp_all [Kraken.Effects.All]

theorem step1_jmp {W : _root_.Program} [WellFormedLayout W] {k j : Nat} {b : Bool}
    {lbl : Kraken.Label} (hk : W[k]? = some (.instr (.regular .W64 .W64
      (.jmp (.rel (.sub (.label lbl) .after_current_instruction)) b) false)))
    (hj : W.findIdx? (·.isLabel lbl) = some j) {post : MachineState → Prop} {s : MachineData}
    (h : Eventually (step1 W.toExecutable) post ⟨s, W.toExecutable.addrOf j⟩) :
    Eventually (step1 W.toExecutable) post ⟨s, W.toExecutable.addrOf k⟩ := by
  refine step_at hk ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp, ConstExpr.interp!,
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf hj)]
  have e : ∀ a b : Int64, a + (b - a) = b := fun a b => by grind
  simp_all [Kraken.Effects.All]

/-- A proposition hidden from tactics (so `kstep` ignores hypotheses about the program). -/
structure Hide (p : Prop) : Prop where
  get : p

theorem sub_borrow (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  have := a.isLt; have := b.isLt
  by_cases h : a.toNat < b.toNat
  · simp only [BitVec.unsigned, BitVec.toNat_sub, h, decide_true, bne_iff_ne, ne_eq]
    omega
  · simp only [BitVec.unsigned, BitVec.toNat_sub, h, decide_false, bne_eq_false_iff_eq]
    omega

theorem ofNat_shift0 (x : BitVec 64) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) = x := by
  simp

theorem sub4096 {x : Nat} (h : 4096 ≤ x) (h' : x < 2 ^ 64) :
    (18446744073709547520 + x) % 18446744073709551616 = x - 4096 := by omega

theorem addr0 (v : BitVec 64) : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 v.toNat).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 0)) = v := by simp

theorem addr0' (v : BitVec 64) : BitVec.setWidth 64 (BitVec.ofInt 64
    (BitVec.ofNat 64 ({ toBitVec := v } : UInt64).toNat).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 0)) = v := by simp

theorem sw4096 : BitVec.setWidth 64 (Int64.ofNat probeInterval).toBitVec = 4096#64 := rfl

theorem addrM8 (v : BitVec 64) : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 v.toNat).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (-8 : Int64).toInt) = v - 8#64 := by
  have : (-8 : Int64).toInt = -8 := by decide
  rw [this]; simp; bv_omega

theorem addrM8u (v : UInt64) : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 v.toNat).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (-8 : Int64).toInt) = v.toBitVec - 8#64 := by
  rw [← UInt64.toNat_toBitVec]; exact addrM8 _

theorem imm_val (n : Nat) : BitVec.setWidth 64 (Int64.ofNat n).toBitVec = BitVec.ofNat 64 n := by
  simp

theorem probe_splitN {m : Mem 64} {d w : Nat} {C P : BitVec 64} {F : Mem 64 → Prop}
    (hm : m =⋆ Reserve d C ⋆ F) (hdC : d ≤ C.toNat) (hlo : C.toNat - d ≤ P.toNat)
    (hhi : P.toNat + w ≤ C.toNat) :
    ∃ bs : List UInt8, ∃ G : Mem 64 → Prop, bs.length = w ∧ (m =⋆ Eq (bs.At P) ⋆ G) ∧
      ∀ m', (m' =⋆ Owned w P ⋆ G) → (m' =⋆ Reserve d C ⋆ F) := by
  have hC := C.isLt
  obtain ⟨a, ha⟩ : ∃ a, a = P.toNat - (C.toNat - d) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = C.toNat - P.toNat - w := ⟨_, rfl⟩
  have hd : d = a + (w + b) := by omega
  have hsplit : Reserve d C = Owned a (C - .ofNat 64 d) ⋆ (Owned w P ⋆ Owned b (P + .ofNat 64 w)) := by
    have e0 : Owned d (C - .ofNat 64 d) = Owned (a + (w + b)) (C - .ofNat 64 d) := by rw [← hd]
    rw [Reserve, e0, Owned.split _ _ _ (by omega), Owned.split _ _ _ (by omega)]
    have e1 : C - BitVec.ofNat 64 d + BitVec.ofNat 64 a = P := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [e1]
  rw [hsplit] at hm
  let G := Owned a (C - .ofNat 64 d) ⋆ (Owned b (P + .ofNat 64 w) ⋆ F)
  have hm' : m =⋆ Owned w P ⋆ G := by simp only [G]; ecancel
  obtain ⟨bs, hbs, h1⟩ := Owned.elim hm'
  refine ⟨bs, G, hbs, h1, fun m' h' => ?_⟩
  rw [hsplit]
  simp only [G] at h'
  ecancel

theorem probe_split {m : Mem 64} {d : Nat} {C P : BitVec 64} {F : Mem 64 → Prop}
    (hm : m =⋆ Reserve d C ⋆ F) (hdC : d ≤ C.toNat) (hlo : C.toNat - d ≤ P.toNat)
    (hhi : P.toNat + 8 ≤ C.toNat) :
    ∃ bs : List UInt8, ∃ G : Mem 64 → Prop, bs.length = 8 ∧ (m =⋆ Eq (bs.At P) ⋆ G) ∧
      ∀ m', (m' =⋆ Owned 8 P ⋆ G) → (m' =⋆ Reserve d C ⋆ F) :=
  probe_splitN hm hdC hlo hhi

set_option maxHeartbeats 1000000 in
/-- The probe loop from its conditional branch (index 12), with the flags of
`cmpq $4096, %r11` (`R` the remaining distance). -/
theorem dynLoop_run12 (size : DynSize) (k O : Nat) (lbl : String)
    [WellFormedLayout (dynAllocProg size k O lbl)]
    (C T : BitVec 64) (d : Nat) (F : Mem 64 → Prop) (post : MachineState → Prop)
    (hTd : C.toNat - d ≤ T.toNat) (hdC : d ≤ C.toNat) :
    ∀ R : Nat, ∀ s : MachineData, ∀ X : BitVec 64,
      s.regs.rsp.toBitVec = X → s.regs.r11.toBitVec = BitVec.ofNat 64 R → R ≤ X.toNat →
      X.toNat - R = T.toNat → X.toNat ≤ C.toNat → (s.dmem =⋆ Reserve d C ⋆ F) →
      s.status.cf = decide (R < 4096) →
      (∀ s' : MachineData, (∃ v, s'.regs = { s.regs with rsp := .ofBitVec T, r11 := v }) →
        s'.zmms = s.zmms → s'.df = s.df → s'.fsBase = s.fsBase → s'.gsBase = s.gsBase →
        (s'.dmem =⋆ Reserve d C ⋆ F) →
        post ⟨s', (dynAllocProg size k O lbl).toExecutable.addrOf 22⟩) →
      Eventually (step1 (dynAllocProg size k O lbl).toExecutable) post
        ⟨s, (dynAllocProg size k O lbl).toExecutable.addrOf 12⟩ := by
  intro R
  induction R using Nat.strongRecOn with
  | _ R ih =>
  intro s X hX hR hRX hXT hXC hm hcf hpost
  have hXlt := X.isLt
  have hXn : s.regs.rsp.toNat = X.toNat := by rw [← UInt64.toNat_toBitVec, hX]
  refine step1_jcc (k := 12) (j := 20) (cc := .c) (lbl := lbl ++ "_last") ?_ ?_ ?_
  · cases size <;> rfl
  · cases size <;>
      simp [dynAllocProg, dynHead, dynLoop, subSize, List.findIdx?_cons, Kraken.Directive.isLabel]
  simp only [CondCode.interp, hcf]
  split
  next hc =>
    have hR4 : R < 4096 := by simpa using hc
    have hp := Hide.mk hpost
    clear ih hpost
    cases size
    all_goals
      sym =>
      kstep 1
      tactic =>
      refine .done _ (hp.get _ ⟨s.regs.r11, ?_⟩ rfl rfl rfl rfl hm)
      simp (config := { zetaDelta := true }) only [ofNat_shift0]
      congr 1
      apply UInt64.toBitVec_inj.mp
      simp only [hX, hR]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
  next hc =>
    have hR4 : 4096 ≤ R := by simp only [decide_eq_true_eq] at hc; omega
    have hX4 : 4096 ≤ X.toNat := by omega
    have hP : (X - 4096#64).toNat = X.toNat - 4096 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨bs, G, hbs, hmem1, hback⟩ := probe_split (P := X - 4096#64) hm hdC (by omega) (by omega)
    have hih := Hide.mk ih
    have hp := Hide.mk hpost
    clear ih hpost
    cases size
    all_goals
      sym =>
      kstep 1
      kstep
      case h_mem => tactic =>
        simp (config := { zetaDelta := true }) only
        refine (fun a (ha : a = X - 4096#64) => (ha ▸ hmem1 : (Eq (bs.At a) ⋆ G) s.dmem)) _ ?_
        simp only [addr0, ofNat_shift0, sw4096, hX]
      case h_len => exact hbs
      kstep
      case h_mem => tactic =>
        simp (config := { zetaDelta := true }) only
        refine (fun a (ha : a = X - 4096#64) => (ha ▸ hmem1 : (Eq (bs.At a) ⋆ G) s.dmem)) _ ?_
        simp only [addr0', ofNat_shift0, sw4096, hX]
      case h_len => exact hbs
      kstep 1
      tactic =>
      refine step1_jmp (k := 16) (j := 10) (lbl := lbl ++ "_probe") (b := false) ?_ ?_ ?_
      · rfl
      · simp [dynAllocProg, dynHead, dynLoop, subSize, List.findIdx?_cons, Kraken.Directive.isLabel]
      sym =>
      kstep 1
      tactic =>
      simp (config := { zetaDelta := true }) only [addr0', ofNat_shift0, sw4096]
      refine hih.get (R - 4096) (by omega) _ (X - 4096#64) ?_ ?_ (by omega) (by omega) (by omega) ?_ ?_ ?_
      · show s.regs.rsp.toBitVec - 4096#64 = X - 4096#64
        rw [hX]
      · show s.regs.r11.toBitVec - 4096#64 = BitVec.ofNat 64 (R - 4096)
        rw [hR]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      · rw [hX]
        exact hback _ (Owned.intro (Mem.storeInt_sep _ 8 bs _ _ ⟨hmem1, hbs⟩ _) (Int.toBytes_length _ _))
      · simp (config := { zetaDelta := true }) only [sub_borrow, hR]
        have hRlt : R < 2 ^ 64 := by have := X.isLt; omega
        simp only [decide_eq_decide, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      · rintro s' ⟨v, hv⟩ hz hd hf hg hm'
        exact hp.get s' ⟨v, by rw [hv]⟩ hz hd hf hg hm'

set_option maxHeartbeats 1000000 in
theorem dynLoop_run (size : DynSize) (k O : Nat) (lbl : String)
    [WellFormedLayout (dynAllocProg size k O lbl)]
    (C T : BitVec 64) (d : Nat) (F : Mem 64 → Prop) (post : MachineState → Prop)
    (hTd : C.toNat - d ≤ T.toNat) (hdC : d ≤ C.toNat) :
    ∀ R : Nat, ∀ s : MachineData, ∀ X : BitVec 64,
      s.regs.rsp.toBitVec = X → s.regs.r11.toBitVec = BitVec.ofNat 64 R → R ≤ X.toNat →
      X.toNat - R = T.toNat → X.toNat ≤ C.toNat → (s.dmem =⋆ Reserve d C ⋆ F) →
      (∀ s' : MachineData, (∃ v, s'.regs = { s.regs with rsp := .ofBitVec T, r11 := v }) →
        s'.zmms = s.zmms → s'.df = s.df → s'.fsBase = s.fsBase → s'.gsBase = s.gsBase →
        (s'.dmem =⋆ Reserve d C ⋆ F) →
        post ⟨s', (dynAllocProg size k O lbl).toExecutable.addrOf 22⟩) →
      Eventually (step1 (dynAllocProg size k O lbl).toExecutable) post
        ⟨s, (dynAllocProg size k O lbl).toExecutable.addrOf 10⟩ := by
  intro R s X hX hR hRX hXT hXC hm hpost
  have hp := Hide.mk hpost
  clear hpost
  have hRlt : R < 2 ^ 64 := by have := X.isLt; omega
  cases size
  all_goals
    sym =>
    kstep 1
    tactic =>
    refine dynLoop_run12 _ k O lbl C T d F post hTd hdC R _ X hX hR hRX hXT hXC hm ?_ ?_
    · simp (config := { zetaDelta := true }) only [sub_borrow, ofNat_shift0, sw4096, hR]
      simp only [decide_eq_decide, BitVec.toNat_ofNat]
      omega
    · intro s' h1 h2 h3 h4 h5 h6
      exact hp.get s' h1 h2 h3 h4 h5 h6

/-- The value of a dynamic size in a register file. -/
def DynSize.value : DynSize → Reg64s → BitVec 64
  | .reg r, regs => regs.get64 r
  | .imm n, _ => BitVec.ofNat 64 n

/-- The rounding mask of `dynAlloc`, `-2^k`. -/
def dynMask (k : Nat) : BitVec 64 := (-(Int64.ofNat (2 ^ k))).toBitVec

/-- The new `%rsp` of `dynAlloc` from `%rsp = C` and size `N`. -/
def dynTarget (C N : BitVec 64) (k O : Nat) : BitVec 64 :=
  ((C - N) &&& dynMask k) - BitVec.ofNat 64 O

theorem mask_val (k : Nat) : BitVec.setWidth 64 (-Int64.ofNat (2 ^ k)).toBitVec = dynMask k := by
  simp [dynMask]

set_option maxHeartbeats 1000000 in
theorem dynHead_run_imm (n k O : Nat) (lbl : String)
    [WellFormedLayout (dynAllocProg (.imm n) k O lbl)]
    (C : BitVec 64) (post : MachineState → Prop)
    (hn : n < 2 ^ 31) (hO : O < 2 ^ 31)
    (hN : n ≤ C.toNat) (hA : O ≤ ((C - BitVec.ofNat 64 n) &&& dynMask k).toNat)
    (s : MachineData) (hC : s.regs.rsp.toBitVec = C)
    (hpost : ∀ s' : MachineData,
      s'.regs = { s.regs with r11 := .ofBitVec (C - dynTarget C (BitVec.ofNat 64 n) k O) } →
      s'.status.zf = (C - dynTarget C (BitVec.ofNat 64 n) k O == 0#64) →
      s'.zmms = s.zmms → s'.df = s.df → s'.fsBase = s.fsBase → s'.gsBase = s.gsBase →
      s'.dmem = s.dmem →
      Eventually (step1 (dynAllocProg (.imm n) k O lbl).toExecutable) post
        ⟨s', (dynAllocProg (.imm n) k O lbl).toExecutable.addrOf 8⟩) :
    Eventually (step1 (dynAllocProg (.imm n) k O lbl).toExecutable) post
      ⟨s, (dynAllocProg (.imm n) k O lbl).toExecutable.addrOf 0⟩ := by
  have hCn : s.regs.rsp.toNat = C.toNat := by rw [← UInt64.toNat_toBitVec, hC]
  have hClt := C.isLt
  have hp := Hide.mk hpost
  have hh := Hide.mk (And.intro hn (And.intro hO (And.intro hN hA)))
  clear hpost hn hO hN hA
  sym =>
  kstep 2
  tactic =>
  refine step1_jcc (k := 2) (j := 17) (cc := .c) (lbl := lbl ++ "_overflow") ?_ ?_ ?_
  · rfl
  · simp [dynAllocProg, dynHead, dynLoop, subSize, List.findIdx?_cons, Kraken.Directive.isLabel]
  simp (config := { zetaDelta := true }) only [CondCode.interp, sub_borrow, ofNat_shift0, imm_val, hC]
  rw [ite_eq_right (by have := hh.get.2.2.1; simp only [BitVec.toNat_ofNat, decide_eq_true_eq]; omega)]
  sym =>
  kstep 2
  tactic =>
  refine step1_jcc (k := 5) (j := 17) (cc := .c) (lbl := lbl ++ "_overflow") ?_ ?_ ?_
  · rfl
  · simp [dynAllocProg, dynHead, dynLoop, subSize, List.findIdx?_cons, Kraken.Directive.isLabel]
  simp (config := { zetaDelta := true }) only [CondCode.interp, sub_borrow, ofNat_shift0, imm_val,
    mask_val]
  rw [ite_eq_right (by
    have := hh.get.2.2.2; have := hh.get.2.1
    simp only [BitVec.toNat_ofNat, decide_eq_true_eq]; omega)]
  sym =>
  kstep 2
  tactic =>
  refine hp.get _ ?_ ?_ rfl rfl rfl rfl rfl
  · simp (config := { zetaDelta := true }) only [ofNat_shift0]
    congr 1
    apply UInt64.toBitVec_inj.mp
    simp only [hC, dynTarget]
    exact (BitVec.sub_eq_add_neg _ _).symm
  · simp (config := { zetaDelta := true }) only [ofNat_shift0]
    rw [hC, dynTarget, ← BitVec.sub_eq_add_neg]
    rfl

set_option maxHeartbeats 4000000 in
theorem dynHead_run_reg (r : Reg64) (k O : Nat) (lbl : String)
    [WellFormedLayout (dynAllocProg (.reg r) k O lbl)]
    (C N : BitVec 64) (post : MachineState → Prop)
    (hr : r ≠ .rsp) (hr' : r ≠ .r11) (hO : O < 2 ^ 31)
    (hN : N.toNat ≤ C.toNat) (hA : O ≤ ((C - N) &&& dynMask k).toNat)
    (s : MachineData) (hC : s.regs.rsp.toBitVec = C) (hNv : s.regs.get64 r = N)
    (hpost : ∀ s' : MachineData,
      s'.regs = { s.regs with r11 := .ofBitVec (C - dynTarget C N k O) } →
      s'.status.zf = (C - dynTarget C N k O == 0#64) →
      s'.zmms = s.zmms → s'.df = s.df → s'.fsBase = s.fsBase → s'.gsBase = s.gsBase →
      s'.dmem = s.dmem →
      Eventually (step1 (dynAllocProg (.reg r) k O lbl).toExecutable) post
        ⟨s', (dynAllocProg (.reg r) k O lbl).toExecutable.addrOf 8⟩) :
    Eventually (step1 (dynAllocProg (.reg r) k O lbl).toExecutable) post
      ⟨s, (dynAllocProg (.reg r) k O lbl).toExecutable.addrOf 0⟩ := by
  have hCn : s.regs.rsp.toNat = C.toNat := by rw [← UInt64.toNat_toBitVec, hC]
  have hClt := C.isLt
  have hp := Hide.mk hpost
  have hh := Hide.mk (And.intro hO (And.intro hN hA))
  clear hpost hO hN hA
  cases r
  all_goals first
    | exact absurd rfl hr
    | exact absurd rfl hr'
    | skip
  all_goals
    clear hr hr'
    simp only [Reg64s.get64] at hNv
    sym =>
    kstep 2
    tactic =>
    refine step1_jcc (k := 2) (j := 17) (cc := .c) (lbl := lbl ++ "_overflow") ?_ ?_ ?_
    · rfl
    · simp [dynAllocProg, dynHead, dynLoop, subSize, List.findIdx?_cons, Kraken.Directive.isLabel]
    simp (config := { zetaDelta := true }) only [CondCode.interp, sub_borrow, ofNat_shift0, hC, hNv]
    rw [ite_eq_right (by have := hh.get.2.1; simp only [decide_eq_true_eq]; omega)]
    sym =>
    kstep 2
    tactic =>
    refine step1_jcc (k := 5) (j := 17) (cc := .c) (lbl := lbl ++ "_overflow") ?_ ?_ ?_
    · rfl
    · simp [dynAllocProg, dynHead, dynLoop, subSize, List.findIdx?_cons, Kraken.Directive.isLabel]
    simp (config := { zetaDelta := true }) only [CondCode.interp, sub_borrow, ofNat_shift0,
      mask_val, imm_val]
    rw [ite_eq_right (by
      have := hh.get.2.2; have := hh.get.1
      simp only [BitVec.toNat_ofNat, decide_eq_true_eq]; omega)]
    sym =>
    kstep 2
    tactic =>
    refine hp.get _ ?_ ?_ rfl rfl rfl rfl rfl
    · simp (config := { zetaDelta := true }) only [ofNat_shift0]
      congr 1
      apply UInt64.toBitVec_inj.mp
      simp only [hC, dynTarget]
      exact (BitVec.sub_eq_add_neg _ _).symm
    · simp (config := { zetaDelta := true }) only [ofNat_shift0]
      rw [hC, dynTarget, ← BitVec.sub_eq_add_neg]
      rfl

theorem dynAllocProg_length (size : DynSize) (k O : Nat) (lbl : String) :
    (dynAllocProg size k O lbl).length = 23 := by cases size <;> rfl

/-- The side conditions on a size operand (`Frame.dynAlloc` checks them). -/
def DynSize.ok : DynSize → Prop
  | .reg r => r ≠ .rsp ∧ r ≠ .r11
  | .imm n => n < 2 ^ 31

/-- The rounded block address `(C - N) & -2^k`. -/
abbrev dynBlock (C N : BitVec 64) (k : Nat) : BitVec 64 := (C - N) &&& dynMask k

theorem dynBlock_le (C N : BitVec 64) (k : Nat) (hN : N.toNat ≤ C.toNat) :
    (dynBlock C N k).toNat + N.toNat ≤ C.toNat := by
  have h1 : (dynBlock C N k).toNat ≤ (C - N).toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have h2 : (C - N).toNat = C.toNat - N.toNat := by
    rw [BitVec.toNat_sub]; have := C.isLt; omega
  omega

theorem dynTarget_toNat (C N : BitVec 64) (k O : Nat) (hO : O < 2 ^ 31)
    (hA : O ≤ (dynBlock C N k).toNat) :
    (dynTarget C N k O).toNat = (dynBlock C N k).toNat - O := by
  unfold dynTarget
  unfold dynBlock at *
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (dynBlock C N k).isLt
  have : O % 2 ^ 64 = O := Nat.mod_eq_of_lt (by omega)
  omega

theorem addrM1 (v : BitVec 64) : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 v.toNat).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (-1 : Int64).toInt) = v - 1#64 := by
  have : (-1 : Int64).toInt = -1 := by decide
  rw [this]; simp; bv_omega

/-- The final label of `dynAllocProg` takes no space. -/
theorem dynAllocProg_addr22 (size : DynSize) (k O : Nat) (lbl : String)
    [l : WellFormedLayout (dynAllocProg size k O lbl)] :
    (dynAllocProg size k O lbl).toExecutable.addrOf 22 =
      (dynAllocProg size k O lbl).toExecutable.addrOf (dynAllocProg size k O lbl).length := by
  rw [dynAllocProg_length]
  refine (Feasibility.JumpTable.addrOf_eq_of_zeroSize _ (a := 22) (b := 23) (by omega) ?_).symm
  intro j h1 h2
  obtain rfl : j = 22 := by omega
  cases size <;> exact ⟨_, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
/-- **`dynAlloc`'s allocation sequence.** From `%rsp = C` and a size `N` (register or
constant) with no overflow, it ends with `%rsp = dynTarget C N k O`, changing only `%rsp`,
`%r11` and the flags, and keeping the memory assertion `Reserve d C ⋆ F` for every `F` (the
probes read or rewrite bytes of `[T, C)` with their own values; a zero distance, `T = C`,
touches nothing). -/
theorem dynAllocProg_spec (size : DynSize) (k O : Nat) (lbl : String)
    [WellFormedLayout (dynAllocProg size k O lbl)]
    (C N : BitVec 64) (d : Nat) (F : Mem 64 → Prop) (hsz : size.ok) (hO : O < 2 ^ 31)
    (hN : N.toNat ≤ C.toNat) (hA : O ≤ (dynBlock C N k).toNat) (hdC : d ≤ C.toNat)
    (hTd : C.toNat - d ≤ (dynTarget C N k O).toNat) :
    FragmentSpec (dynAllocProg size k O lbl)
      (fun s => s.regs.rsp.toBitVec = C ∧ size.value s.regs = N ∧ (s.dmem =⋆ Reserve d C ⋆ F))
      (fun s s' => (∃ v, s'.regs = { s.regs with rsp := .ofBitVec (dynTarget C N k O), r11 := v }) ∧
        s'.zmms = s.zmms ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧
        (s'.dmem =⋆ Reserve d C ⋆ F)) := by
  rintro s ⟨hC, hNv, hm⟩
  change Eventually (step1 (dynAllocProg size k O lbl).toExecutable) _
    ⟨s, (dynAllocProg size k O lbl).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  have hT := dynTarget_toNat C N k O hO hA
  have hB := dynBlock_le C N k hN
  have hClt := C.isLt
  have hTC : (dynTarget C N k O).toNat ≤ C.toNat := by unfold dynBlock at hB hT; omega
  have hCT : (C - dynTarget C N k O).toNat = C.toNat - (dynTarget C N k O).toNat := by
    rw [BitVec.toNat_sub]; omega
  have key : ∀ s' : MachineData,
      s'.regs = { s.regs with r11 := .ofBitVec (C - dynTarget C N k O) } →
      s'.status.zf = (C - dynTarget C N k O == 0#64) →
      s'.zmms = s.zmms → s'.df = s.df → s'.fsBase = s.fsBase → s'.gsBase = s.gsBase →
      s'.dmem = s.dmem →
      Eventually (step1 (dynAllocProg size k O lbl).toExecutable)
        (fun st => st.pc = (dynAllocProg size k O lbl).toExecutable.addrOf
            (dynAllocProg size k O lbl).length ∧
          (∃ v, st.data.regs = { s.regs with rsp := .ofBitVec (dynTarget C N k O), r11 := v }) ∧
          st.data.zmms = s.zmms ∧ st.data.df = s.df ∧ st.data.fsBase = s.fsBase ∧
          st.data.gsBase = s.gsBase ∧ (st.data.dmem =⋆ Reserve d C ⋆ F))
        ⟨s', (dynAllocProg size k O lbl).toExecutable.addrOf 8⟩ := by
    intro s' hr hz hzm hd hf hg hm'
    refine step1_jcc (k := 8) (j := 22) (cc := .z) (lbl := lbl ++ "_done") ?_ ?_ ?_
    · cases size <;> rfl
    · cases size <;>
        simp [dynAllocProg, dynHead, dynLoop, subSize, List.findIdx?_cons, Kraken.Directive.isLabel]
    simp only [CondCode.interp, hz]
    split
    next h0 =>
      -- Zero distance: `T = C`, nothing moves.
      have hTe : dynTarget C N k O = C := by
        have := beq_iff_eq.mp h0
        apply BitVec.eq_of_toNat_eq
        have h' := congrArg BitVec.toNat this
        simp only [BitVec.toNat_ofNat] at h'
        omega
      refine .done _ ⟨dynAllocProg_addr22 size k O lbl, ⟨s'.regs.r11, ?_⟩, hzm, hd, hf, hg,
        (by rw [hm']; exact hm)⟩
      show s'.regs = _
      rw [hr, hTe, ← hC]
    next h0 =>
      have hlt : (dynTarget C N k O).toNat < C.toNat := by
        have hne : C - dynTarget C N k O ≠ 0#64 := fun h => by simp [h] at h0
        have : (C - dynTarget C N k O).toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by simp [h]))
        omega
      have hP : (C - 1#64).toNat = C.toNat - 1 := by
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
      have hm'' : s'.dmem =⋆ Reserve d C ⋆ F := by rw [hm']; exact hm
      obtain ⟨bs, G, hbs, hmem1, -⟩ := probe_splitN (w := 1) (P := C - 1#64)
        hm'' hdC (by omega) (by omega)
      have hC' : s'.regs.rsp.toBitVec = C := by rw [hr]; exact hC
      have hr11 : s'.regs.r11.toBitVec = BitVec.ofNat 64 (C - dynTarget C N k O).toNat := by
        rw [hr]
        show C - dynTarget C N k O = _
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
      have hrr := Hide.mk hr
      clear hr hm' hz h0
      cases size
      all_goals
        sym =>
        kstep
        case h_mem => tactic =>
          simp (config := { zetaDelta := true })
          rw [hC', show C + 18446744073709551615#64 = C - 1#64 by bv_omega]
          exact hmem1
        case h_len => exact hbs
        kstep 1
        tactic =>
        simp (config := { zetaDelta := true }) only [ofNat_shift0, sw4096]
        refine dynLoop_run12 _ k O lbl C (dynTarget C N k O) d F _ hTd hdC
          (C - dynTarget C N k O).toNat _ C hC' hr11 (by omega) (by omega) (Nat.le_refl _) hm''
          ?_ ?_
        · simp (config := { zetaDelta := true }) only [sub_borrow, hr11]
          simp only [decide_eq_decide, BitVec.toNat_ofNat]
          omega
        rintro s3 ⟨v, hv⟩ hz3 hd3 hf3 hg3 hm3
        refine ⟨dynAllocProg_addr22 _ k O lbl, ⟨v, ?_⟩, hz3.trans hzm, hd3.trans hd,
          hf3.trans hf, hg3.trans hg, hm3⟩
        show s3.regs = _
        rw [hv, hrr.get]
  cases size with
  | reg r =>
    exact dynHead_run_reg r k O lbl C N _ hsz.1 hsz.2 hO hN hA s hC hNv key
  | imm n =>
    simp only [DynSize.value] at hNv
    subst hNv
    have hn' : (BitVec.ofNat 64 n).toNat = n := by
      simp only [DynSize.ok] at hsz; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    exact dynHead_run_imm n k O lbl C _ hsz hO (hn' ▸ hN) hA s hC key

theorem mask_toNat (k : Nat) (hk : k < 64) : (-(Int64.ofNat (2 ^ k))).toBitVec.toNat = 2 ^ 64 - 2 ^ k := by
  simp only [Int64.toBitVec_neg, BitVec.toNat_neg]
  have h1 : (Int64.ofNat (2 ^ k)).toBitVec.toNat = 2 ^ k := by
    simp
    exact Nat.pow_lt_pow_right (by omega) hk
  rw [h1]
  have : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  have : 0 < 2 ^ k := Nat.two_pow_pos k
  exact Nat.mod_eq_of_lt (by omega)

theorem and_mask_mod (x : Nat) (k : Nat) (hk : k < 64) : (x &&& (2 ^ 64 - 2 ^ k)) % 2 ^ k = 0 := by
  rw [Nat.and_mod_two_pow]
  have : (2 ^ 64 - 2 ^ k) % 2 ^ k = 0 := by
    have : 2 ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
    rw [this, ← Nat.sub_one_mul]; exact Nat.mul_mod_left _ _
  rw [this, Nat.and_zero]

/-- **The block is aligned**: `dynBlock` is a multiple of `2 ^ k`. -/
theorem dynBlock_aligned (C N : BitVec 64) (k : Nat) (hk : k < 64) :
    (dynBlock C N k).toNat % 2 ^ k = 0 := by
  rw [dynBlock, BitVec.toNat_and, dynMask, mask_toNat k hk]
  exact and_mask_mod _ k hk

theorem leaO (v : UInt64) (O : Nat) (hO : O < 2 ^ 63) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 v.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.ofNat O).toInt) = v.toBitVec + BitVec.ofNat 64 O := by
  have h : (Int64.ofNat O).toInt = O := by
    rw [Int64.toInt_ofNat_of_lt (by omega)]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp

set_option maxHeartbeats 1000000 in
theorem dynResult_spec (O : Nat) (dst : Reg64) (hO : O < 2 ^ 31) [WellFormedLayout (dynResult O dst)] :
    FragmentSpec (dynResult O dst) (fun _ => True)
      (fun s s' => s'.regs = s.regs.set64 dst (s.regs.rsp.toBitVec + BitVec.ofNat 64 O) ∧
        s'.zmms = s.zmms ∧ s'.status = s.status ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧
        s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) := by
  rintro s -
  change Eventually (step1 (dynResult O dst).toExecutable) _ ⟨s, (dynResult O dst).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [leaO _ O (by omega)]

theorem addrOff (v : UInt64) (off : Int) : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 v.toNat).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.ofInt off).toInt) = v.toBitVec + BitVec.ofInt 64 off := by
  have h : BitVec.ofInt 64 (Int64.ofInt off).toInt = BitVec.ofInt 64 off := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, Int64.toInt_ofInt]
    rw [show Int64.size = ((2^64:Nat):Int) by rfl, Int.bmod_emod]
  rw [h]
  simp


set_option maxHeartbeats 1000000 in
theorem mark_spec (off : Int) [WellFormedLayout (markProg off)] (A : BitVec 64) (F : Mem 64 → Prop) :
    FragmentSpec (markProg off)
      (fun s => s.regs.rbp.toBitVec + BitVec.ofInt 64 off = A ∧ (s.dmem =⋆ Owned 8 A ⋆ F))
      (fun s s' => s'.regs = s.regs ∧ s'.zmms = s.zmms ∧ s'.status = s.status ∧ s'.df = s.df ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧ (s'.dmem =⋆ Slot s.regs.rsp A ⋆ F)) := by
  rintro s ⟨hA, hm⟩
  obtain ⟨bs, hbs, hmem1⟩ := Owned.elim hm
  change Eventually (step1 (markProg off).toExecutable) _ ⟨s, (markProg off).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) only
    rw [addrOff, hA]
    exact hmem1
  case h_len => exact hbs
  kstep
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [addrOff, hA]
  exact Mem.storeInt_sep _ 8 bs _ _ ⟨hmem1, hbs⟩ _

set_option maxHeartbeats 1000000 in
theorem release_spec (off : Int) [WellFormedLayout (releaseProg off)] (A : BitVec 64) (v : UInt64)
    (F : Mem 64 → Prop) :
    FragmentSpec (releaseProg off)
      (fun s => s.regs.rbp.toBitVec + BitVec.ofInt 64 off = A ∧ (s.dmem =⋆ Slot v A ⋆ F))
      (fun s s' => s'.regs = { s.regs with rsp := v } ∧ s'.zmms = s.zmms ∧ s'.status = s.status ∧
        s'.df = s.df ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) := by
  rintro s ⟨hA, hm⟩
  change Eventually (step1 (releaseProg off).toExecutable) _ ⟨s, (releaseProg off).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) only
    rw [addrOff, hA]
    exact hm
  case h_len => exact Int.toBytes_length _ _
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp (config := { zetaDelta := true }) only [roundtrip]

theorem dynAllocProg_closed (size : DynSize) (k O : Nat) (lbl : String) :
    (dynAllocProg size k O lbl).usedLabels ⊆ Kraken.Program.labels (dynAllocProg size k O lbl) := by
  cases size <;> simp [dynAllocProg, dynHead, dynLoop, subSize, _root_.Program.usedLabels,
    Kraken.Program.labels, Directive.usedLabels, Instr.usedLabels, Operation.usedLabels,
    RelRegOrMem.usedLabels, ConstExpr.usedLabels, Operand.usedLabels, RegOrMem.usedLabels,
    AddrExpr.usedLabels]

theorem get64_rsp_update (regs : Reg64s) (v : UInt64) (q : Reg64) (h : q ≠ .rsp) :
    ({ regs with rsp := v } : Reg64s).get64 q = regs.get64 q := by
  cases q <;> first | exact absurd rfl h | rfl

theorem get64_rsp_r11_update (regs : Reg64s) (v w : UInt64) (q : Reg64) (h : q ≠ .rsp)
    (h' : q ≠ .r11) : ({ regs with rsp := v, r11 := w } : Reg64s).get64 q = regs.get64 q := by
  cases q <;> first | exact absurd rfl h | exact absurd rfl h' | rfl

set_option maxHeartbeats 1000000 in
/-- **`Frame.release` restores `Frame.mark`, across a `dynAlloc`.** Mark (save `%rsp` in the
slot at `%rbp + off`), allocate, take the block's address, release: `%rsp` is back where it was
at the mark, `%rbp` and every register but `%r11` and `%dst` are unchanged, the slot holds the
mark and the rest of memory (`Reserve d C ⋆ F`, so the static slots and everything above) is as
before. -/
theorem mark_dynAlloc_release (off : Int) (size : DynSize) (k O : Nat) (lbl : String) (dst : Reg64)
    [l : WellFormedLayout (markProg off ++ (dynAllocProg size k O lbl ++
      (dynResult O dst ++ releaseProg off)))]
    (C N A : BitVec 64) (d : Nat) (F : Mem 64 → Prop) (hsz : size.ok) (hO : O < 2 ^ 31)
    (hN : N.toNat ≤ C.toNat) (hA : O ≤ (dynBlock C N k).toNat) (hdC : d ≤ C.toNat)
    (hTd : C.toNat - d ≤ (dynTarget C N k O).toNat) (hdst : dst ≠ .rbp) :
    FragmentSpec (markProg off ++ (dynAllocProg size k O lbl ++ (dynResult O dst ++ releaseProg off)))
      (fun s => s.regs.rsp.toBitVec = C ∧ size.value s.regs = N ∧
        s.regs.rbp.toBitVec + BitVec.ofInt 64 off = A ∧ (s.dmem =⋆ Owned 8 A ⋆ (Reserve d C ⋆ F)))
      (fun s s' => (∀ q : Reg64, q ≠ .r11 → q ≠ dst → s'.regs.get64 q = s.regs.get64 q) ∧
        s'.zmms = s.zmms ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧
        (s'.dmem =⋆ Slot s.regs.rsp A ⋆ (Reserve d C ⋆ F))) := by
  refine FragmentSpec.seq (M := X86Asm.machine) (closed_of_nil rfl)
    (by
      intro x hx
      change x ∈ _root_.Program.usedLabels _ at hx
      rw [usedLabels_append, usedLabels_append] at hx
      simp only [List.mem_append] at hx
      rcases hx with hx | hx | hx
      · simp only [Kraken.Program.labels, List.filterMap_append, List.mem_append]
        exact .inl (dynAllocProg_closed size k O lbl hx)
      · cases hx
      · cases hx)
    (FragmentSpec.weaken (M := X86Asm.machine) (@mark_spec off (layoutLeft l) A (Reserve d C ⋆ F))
      (P' := fun s => s.regs.rsp.toBitVec = C ∧ size.value s.regs = N ∧
        s.regs.rbp.toBitVec + BitVec.ofInt 64 off = A ∧ (s.dmem =⋆ Owned 8 A ⋆ (Reserve d C ⋆ F)))
      (fun s ⟨_, _, h3, h4⟩ => ⟨h3, h4⟩) (fun _ _ _ h => h)) ?_
  rintro s ⟨hC, hNv, hAo, -⟩
  refine FragmentSpec.seq (M := X86Asm.machine) (l := layoutRight l) (dynAllocProg_closed size k O lbl)
    (closed_of_nil rfl)
    (FragmentSpec.weaken (M := X86Asm.machine) (@dynAllocProg_spec size k O lbl (layoutLeft (layoutRight l)) C N d
        (Slot s.regs.rsp A ⋆ F) hsz hO hN hA hdC hTd) ?_ (fun _ _ _ h => h)) ?_
  · rintro s1 ⟨hr1, -, -, -, -, -, hm1⟩
    refine ⟨by rw [hr1, hC], by rw [hr1, hNv], ?_⟩
    ecancel
  rintro s1 ⟨hr1, hz1, hs1, hd1, hf1, hg1, hm1⟩
  refine FragmentSpec.seq (M := X86Asm.machine) (l := layoutRight (layoutRight l)) (closed_of_nil rfl) (closed_of_nil rfl)
    (FragmentSpec.weaken (M := X86Asm.machine) (@dynResult_spec O dst hO (layoutLeft (layoutRight (layoutRight l))))
      (fun _ _ => trivial) (fun _ _ _ h => h)) ?_
  rintro s2 ⟨⟨v, hr2⟩, hz2, hd2, hf2, hg2, hm2⟩
  refine FragmentSpec.weaken (M := X86Asm.machine) (@release_spec off (layoutRight (layoutRight (layoutRight l))) A
    s.regs.rsp (Reserve d C ⋆ F)) ?_ ?_
  · rintro s3 ⟨hr3, -, -, -, -, -, hm3⟩
    refine ⟨?_, ?_⟩
    · have : s3.regs.rbp = s.regs.rbp := by
        have h := Regs.get64_set64_ne s2.regs (x := dst) (y := .rbp)
          (s2.regs.rsp.toBitVec + BitVec.ofNat 64 O) (Ne.symm hdst)
        rw [← hr3] at h
        have h' : s3.regs.rbp.toBitVec = s2.regs.rbp.toBitVec := h
        rw [hr2, hr1] at h'
        exact UInt64.toBitVec_inj.mp h'
      rw [this, hAo]
    · rw [hm3]; ecancel
  · rintro s3 s4 ⟨hr3, hz3, hs3, hd3, hf3, hg3, hm3⟩ ⟨hr4, hz4, hs4, hd4, hf4, hg4, hm4⟩
    refine ⟨fun q hq hq' => ?_, by rw [hz4, hz3, hz2, hz1], by rw [hd4, hd3, hd2, hd1],
      by rw [hf4, hf3, hf2, hf1], by rw [hg4, hg3, hg2, hg1], by rw [hm4, hm3]; ecancel⟩
    by_cases hqr : q = .rsp
    · subst hqr; rw [hr4]; rfl
    · rw [hr4, get64_rsp_update _ _ _ hqr, hr3, Regs.get64_set64_ne _ _ hq', hr2,
        get64_rsp_r11_update _ _ _ _ hqr hq, hr1]

/-! ## Dynamic frames -/

/-- **The frame invariant of a dynamic frame**: `FrameInvS` except for `%rsp`, which is anywhere
in the callees' reservation below the slot area base `B` (the dynamic area is `[%rsp, B)`), with
the frame pointer always set up. -/
def FrameInvD (cfg : FrameConfig) (e : Nat) (S R : Mem 64 → Prop) (ra : Int64)
    (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  e ≤ (slotBase cfg t).toNat ∧
  (slotBase cfg t).toNat - e ≤ s.regs.rsp.toBitVec.toNat ∧
  s.regs.rsp.toBitVec.toNat ≤ (slotBase cfg t).toNat ∧
  s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 8 ∧
  (∀ q, q ∉ cfg.saveList → q.get s.regs = q.get t.regs) ∧
  s.df = false ∧
  (s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ SaveArea cfg.saveList t.regs t.regs.rsp.toBitVec ⋆
    S ⋆ Reserve e (slotBase cfg t) ⋆ R)

theorem fp_of_dynamic {cfg : FrameConfig} (h : cfg.dynamic = true) : cfg.fp = true := by
  simp [FrameConfig.fp, h]

theorem redZone_of_dynamic {cfg : FrameConfig} (h : cfg.dynamic = true) :
    cfg.useRedZone = false := by
  simp [FrameConfig.useRedZone, h]

/-- At the start of the body, a dynamic frame's dynamic area is empty. -/
theorem FrameInvS.toD {cfg : FrameConfig} {e S R ra t s} (h : FrameInvS cfg e S R ra t s)
    (hdyn : cfg.dynamic = true) (he : e ≤ (slotBase cfg t).toNat) :
    FrameInvD cfg e S R ra t s := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hB : s.regs.rsp.toBitVec = slotBase cfg t := by
    rw [h2, FrameConfig.bodyRsp, redZone_of_dynamic hdyn]; rfl
  exact ⟨h1, he, by rw [hB]; omega, by rw [hB]; omega, h3 (fp_of_dynamic hdyn), h4, h5, h6⟩

/-- The reservation below `B`, split at `C` (between `B - e` and `B`). -/
theorem reserve_split_at (e : Nat) (B C : BitVec 64) (he : e ≤ B.toNat)
    (hlo : B.toNat - e ≤ C.toNat) (hhi : C.toNat ≤ B.toNat) :
    Reserve e B = Reserve (C.toNat - (B.toNat - e)) C ⋆ Owned (B.toNat - C.toNat) C := by
  obtain ⟨a, ha⟩ : ∃ a, a = C.toNat - (B.toNat - e) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = B.toNat - C.toNat := ⟨_, rfl⟩
  rw [← ha, ← hb]
  have hd : e = a + b := by omega
  have e0 : Owned e (B - .ofNat 64 e) = Owned (a + b) (B - .ofNat 64 e) := by rw [← hd]
  rw [Reserve, Reserve, e0, Owned.split _ _ _ (by have := B.isLt; omega)]
  have e1 : B - BitVec.ofNat 64 e + BitVec.ofNat 64 a = C := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := B.isLt; omega
  have e2 : B - BitVec.ofNat 64 e = C - BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := B.isLt; have := C.isLt; omega
  rw [e1, ← e2]

/-- `dynAlloc`'s new `%rsp` is 16-byte aligned (the alignment is at least 16 and the outgoing
area a multiple of 16). -/
theorem dynTarget_aligned (C N : BitVec 64) (k O : Nat) (hk : 4 ≤ k) (hk' : k < 64)
    (hO16 : O % 16 = 0) (hO : O < 2 ^ 31) (hA : O ≤ (dynBlock C N k).toNat) :
    (dynTarget C N k O).toNat % 16 = 0 := by
  rw [dynTarget_toNat C N k O hO hA]
  have h := dynBlock_aligned C N k hk'
  have : (dynBlock C N k).toNat % 16 = 0 := by
    have : 2 ^ k = 2 ^ (k - 4) * 16 := by
      rw [show (16 : Nat) = 2 ^ 4 by rfl, ← Nat.pow_add]; congr 1; omega
    rw [this] at h
    have h' := Nat.mod_mul_left_mod (dynBlock C N k).toNat (2 ^ (k - 4)) 16
    rw [h] at h'
    omega
  omega

set_option maxHeartbeats 1000000 in
/-- **`dynAlloc` in a dynamic frame.** From the frame invariant with `%rsp = C`, the allocation
sequence keeps the frame invariant (same slot contents `S`, same rest of memory `R`, `%rbp`
and every callee-saved register unchanged), with `%rsp` at the new target, provided the target
is still in the callees' reservation. -/
theorem FrameInvD.dynAllocProg (cfg : FrameConfig) (e : Nat) (S R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) (size : DynSize) (k O : Nat) (lbl : String)
    [WellFormedLayout (dynAllocProg size k O lbl)] (C N : BitVec 64) (hsz : size.ok)
    (hO : O < 2 ^ 31) (hN : N.toNat ≤ C.toNat) (hA : O ≤ (dynBlock C N k).toNat)
    (hTd : (slotBase cfg t).toNat - e ≤ (dynTarget C N k O).toNat) :
    FragmentSpec (dynAllocProg size k O lbl)
      (fun s => FrameInvD cfg e S R ra t s ∧ s.regs.rsp.toBitVec = C ∧ size.value s.regs = N)
      (fun s s' => FrameInvD cfg e S R ra t s' ∧
        s'.regs.rsp.toBitVec = dynTarget C N k O ∧
        (∀ q : Reg64, q ≠ .rsp → q ≠ .r11 → s'.regs.get64 q = s.regs.get64 q) ∧
        s'.zmms = s.zmms ∧ s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase) := by
  intro s ⟨⟨h1, he, hlo, hhi, hbp, hq, hdf, hm⟩, hC, hNv⟩
  generalize hB : slotBase cfg t = B at *
  rw [hC] at hlo hhi
  have hT := dynTarget_toNat C N k O hO hA
  have hBl := dynBlock_le C N k hN
  rw [reserve_split_at e B C he hlo hhi] at hm
  let F : Mem 64 → Prop := Owned (B.toNat - C.toNat) C ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
    (SaveArea cfg.saveList t.regs t.regs.rsp.toBitVec ⋆ (S ⋆ R)))
  have hm' : s.dmem =⋆ Reserve (C.toNat - (B.toNat - e)) C ⋆ F := by simp only [F]; ecancel
  refine eventually_weaken _ _ _ _ ?_ (dynAllocProg_spec size k O lbl C N (C.toNat - (B.toNat - e)) F
    hsz hO hN hA (by omega) (by omega) s ⟨hC, hNv, hm'⟩)
  rintro ⟨s'', pc⟩ ⟨hpc, ⟨v, hv⟩, hz, hd, hf, hg, hm''⟩
  refine ⟨hpc, ?_⟩
  dsimp only at hv hz hd hf hg hm'' ⊢
  have hrsp : s''.regs.rsp.toBitVec = dynTarget C N k O := by rw [hv]
  have hget : ∀ q : Reg64, q ≠ .rsp → q ≠ .r11 → s''.regs.get64 q = s.regs.get64 q := by
    intro q h h'; rw [hv]; exact get64_rsp_r11_update _ _ _ _ h h'
  simp only [FrameInvD, hB]
  refine ⟨⟨h1, he, by rw [hrsp]; omega, by rw [hrsp]; omega, ?_, ?_, by rw [hd, hdf], ?_⟩,
    hrsp, hget, hz, hf, hg⟩
  · rw [← hbp, hv]
  · intro q hq'
    rw [← hq q hq', hv]
    cases q <;> rfl
  · rw [reserve_split_at e B C he hlo hhi]
    simp only [F] at hm''
    ecancel

set_option maxHeartbeats 1000000 in
theorem rspFromRbp_spec (off : Int) [WellFormedLayout (rspFromRbp off)] :
    FragmentSpec (rspFromRbp off) (fun _ => True)
      (fun s s' => s'.regs = { s.regs with
          rsp := .ofBitVec (s.regs.rbp.toBitVec + BitVec.ofInt 64 off) } ∧
        s'.zmms = s.zmms ∧ s'.status = s.status ∧ s'.df = s.df ∧ s'.fsBase = s.fsBase ∧
        s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) := by
  rintro s -
  change Eventually (step1 (rspFromRbp off).toExecutable) _ ⟨s, (rspFromRbp off).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [addrOff]

set_option maxHeartbeats 1000000 in
theorem leave_dyn_spec (cfg : FrameConfig) (hdyn : cfg.dynamic = true) (e : Nat)
    (S R : Mem 64 → Prop) (ra : Int64) (t : MachineData) (hd : cfg.frameBytes + e < 2 ^ 64)
    (hS : ∀ m, S m → Owned cfg.frameSize (slotBase cfg t) m) :
    ∀ [WellFormedLayout cfg.leaveProg],
    FragmentSpec cfg.leaveProg (FrameInvD cfg e S R ra t)
      (fun s s' => AfterLeave cfg e R ra t s' ∧ cfg.leaveClobbers.Agree s s') := by
  intro l
  have hs := cfg.saves_eq
  have hfp := fp_of_dynamic hdyn
  have hpb : 8 * cfg.pushes.length ≤ cfg.frameBytes := by rw [FrameConfig.frameBytes, hs]; omega
  generalize hE : t.regs.rsp.toBitVec = E
  generalize ha : (8 * cfg.fpSaves) = a
  generalize hb : (8 * cfg.pushes.length) = b
  have hB : E - .ofNat 64 cfg.frameBytes =
      E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize := by
    rw [FrameConfig.frameBytes, hs, ← ha, ← hb, Nat.mul_add]
    simp only [BitVec.ofNat_add]; grind
  change @FragmentSpec (cfg.deallocProg ++ (popsProg cfg.pushes ++ cfg.fpRestoreProg)) l _ _
  letI : WellFormedLayout (cfg.deallocProg ++ (popsProg cfg.pushes ++ cfg.fpRestoreProg)) := l
  have hfa : a = 8 := by rw [← ha]; simp [FrameConfig.fpSaves, hfp]
  have hdp : cfg.deallocProg = rspFromRbp (-(8 * cfg.pushes.length : Int)) := by
    simp [FrameConfig.deallocProg, hdyn]
  have h1 : @FragmentSpec cfg.deallocProg (layoutLeft l)
      (fun s => s.regs.rbp.toBitVec = E - 8)
      (fun s s' => s'.regs = { s.regs with rsp := UInt64.ofBitVec (E - .ofNat 64 a - .ofNat 64 b) } ∧
        s'.zmms = s.zmms ∧ s'.status = s.status ∧ s'.df = s.df ∧
        s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase ∧ s'.dmem = s.dmem) := by
    refine @FragmentSpec.of_eq X86Asm.machine _ _ hdp _ _ (fun {_} => ?_) (layoutLeft l)
    refine FragmentSpec.weaken (M := X86Asm.machine) (rspFromRbp_spec _) (fun _ _ => trivial) ?_
    rintro s s' hbp ⟨hr, hz, hs', hd', hf, hg, hm⟩
    refine ⟨?_, hz, hs', hd', hf, hg, hm⟩
    have hpl : 8 * cfg.pushes.length < 2 ^ 64 := by rw [FrameConfig.frameBytes] at hd; omega
    have hx : E - 8 + BitVec.ofInt 64 (-(8 * (cfg.pushes.length : Int))) =
        E - 8#64 - BitVec.ofNat 64 (8 * cfg.pushes.length) := by
      rw [BitVec.ofInt_neg, show ((8 * (cfg.pushes.length : Int)) : Int) =
        ((8 * cfg.pushes.length : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast,
        BitVec.sub_eq_add_neg (E - 8#64)]
      rfl
    rw [hr, hbp, hfa, ← hb, hx]
  refine FragmentSpec.seq (M := X86Asm.machine) (closed_of_nil (usedLabels_deallocProg cfg))
    (closed_of_nil (by rw [usedLabels_append, usedLabels_popsProg, usedLabels_fpRestoreProg]; rfl))
    (FragmentSpec.weaken (M := X86Asm.machine) h1 (P' := FrameInvD cfg e S R ra t) ?_ (fun _ _ _ h => h)) ?_
  · rintro s ⟨-, -, -, -, hbp, -⟩
    rw [hbp, hE]
  rintro s0 ⟨hal, -, -, -, hbp0, hq0, hdf0, hm0⟩
  have hm0 : s0.dmem =⋆ RetCell ra E ⋆ SaveArea cfg.saveList t.regs E ⋆
      Owned cfg.frameSize (E - .ofNat 64 cfg.frameBytes) ⋆ Reserve e (E - .ofNat 64 cfg.frameBytes) ⋆ R := by
    simp only [slotBase, hE] at hm0 hS
    exact Std.ExtHashMap.sep_mono (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      hS h) (fun _ h => h) h) (fun _ h => h) hm0
  rw [FrameConfig.saveList, SaveArea.append, cfg.fpList_length, ha, hB] at hm0
  have h2 := @pops_spec cfg.pushes (by omega) t.regs (E - .ofNat 64 a)
    (SaveArea cfg.fpList t.regs E ⋆ (RetCell ra E ⋆
      (Owned cfg.frameSize (E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize) ⋆
        (Reserve e (E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize) ⋆ R))))
    (layoutLeft (layoutRight l))
  rw [hb] at h2
  refine FragmentSpec.seq (M := X86Asm.machine) (l := layoutRight l) (closed_of_nil (usedLabels_popsProg _))
    (closed_of_nil (usedLabels_fpRestoreProg cfg)) (FragmentSpec.weaken (M := X86Asm.machine) h2 ?_ (fun _ _ _ h => h)) ?_
  · rintro s1 ⟨hr1, -, -, -, -, -, hm1⟩
    refine ⟨by rw [hr1], ?_⟩
    rw [hm1]; ecancel
  rintro s1 ⟨hr1, hz1, hs1, hd1, hf1, hg1, hm1⟩
  have h3 := @fpRestoreProg_spec cfg E t.regs
    (SaveArea cfg.pushes t.regs (E - .ofNat 64 a) ⋆ (RetCell ra E ⋆
      (Owned cfg.frameSize (E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize) ⋆
        (Reserve e (E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize) ⋆ R))))
    (layoutRight (layoutRight l))
  rw [ha] at h3
  refine FragmentSpec.weaken (M := X86Asm.machine) h3 ?_ ?_
  · rintro s2 ⟨hr2, -, -, -, -, -, -, -, hm2⟩
    refine ⟨hr2, ?_⟩
    rw [hm2, hm1]; ecancel
  rintro s2 s3 ⟨hr2, ho2, hq2, hz2, hs2, hd2, hf2, hg2, hm2⟩ ⟨hr3, hz3, hs3, hd3, hf3, hg3, hm3⟩
  -- every callee-saved register is restored
  have hq1 : ∀ q : CalleeSaved, q.get s1.regs = q.get s0.regs := by
    intro q; rw [hr1, get_rsp_update]
  have hq3 : ∀ q : CalleeSaved, q.get s3.regs =
      if cfg.fp = true ∧ q = .rbp then q.get t.regs else q.get s2.regs := by
    intro q; rw [hr3]
    by_cases hfp : cfg.fp = true
    · simp only [hfp, ↓reduceIte, true_and, get_set]
      split
      · subst_vars; rfl
      · exact get_rsp_update _ _ _
    · simp [hfp]
  have hsaved : ∀ q : CalleeSaved, q.get s3.regs = q.get t.regs := by
    intro q
    rw [hq3]; split
    · rfl
    · rw [hq2]; split
      · rfl
      · rw [hq1, hq0]
        simp only [FrameConfig.saveList, FrameConfig.fpList, List.mem_append, not_or]
        refine ⟨?_, ‹_›⟩
        split
        · simp_all
        · exact absurd hfp ‹_›
  have hunch : ∀ q : CalleeSaved, q ∉ cfg.pushes → (cfg.fp = true → q ≠ .rbp) →
      q.get s3.regs = q.get s0.regs := by
    intro q hq hfq
    rw [hq3]
    simp only [show ¬(cfg.fp = true ∧ q = .rbp) from fun h => hfq h.1 h.2, ↓reduceIte]
    rw [hq2]
    simp only [hq, ↓reduceIte, hq1]
  have ho : OthersEq s0.regs s3.regs := by
    refine (OthersEq.trans ?_ ho2).trans ?_
    · rw [hr1]; exact OthersEq.rsp _ _
    · rw [hr3]; split
      · exact (OthersEq.rsp _ _).trans (OthersEq.set _ _ _)
      · exact OthersEq.refl _
  have hrsp3 : s3.regs.rsp.toBitVec = E := by
    rw [hr3]; split
    · rw [rsp_set]
    · exact absurd hfp ‹_›
  refine ⟨⟨by rw [hrsp3, hE], hsaved, by rw [hd3, hd2, hd1, hdf0], ?_⟩, ?_⟩
  · -- memory
    rw [hm3, hm2, hm1, hE]
    have hsa := SaveArea.owned cfg.saveList t.regs
      (by rw [cfg.saveList_length]; rw [FrameConfig.frameBytes] at hd; omega) E
    rw [FrameConfig.saveList, SaveArea.append, cfg.fpList_length, ha] at hsa
    have hm0' := hsa _ _ (by
      refine cast (congrFun ?_ _) hm0
      ecancel)
    rw [← FrameConfig.saveList, cfg.saveList_length] at hm0'
    have hfb : cfg.frameBytes + e = 8 * cfg.saves + cfg.frameSize + 0 + e := by
      rw [FrameConfig.frameBytes]; omega
    rw [hfb, reserve_split _ _ _ _ _ (by omega), Owned.zero, Std.ExtHashMap.emp_sep]
    have hB' : E - .ofNat 64 (8 * cfg.saves) - .ofNat 64 cfg.frameSize - .ofNat 64 0 =
        E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize := by
      rw [← hB, FrameConfig.frameBytes]; simp only [BitVec.ofNat_add]; grind
    have hB'' : E - .ofNat 64 (8 * cfg.saves) - .ofNat 64 cfg.frameSize =
        E - .ofNat 64 a - .ofNat 64 b - .ofNat 64 cfg.frameSize := by
      rw [← hB, FrameConfig.frameBytes]; simp only [BitVec.ofNat_add]; grind
    rw [hB', hB'']
    refine cast (congrFun ?_ _) hm0'
    ecancel
  · -- clobbers
    refine ⟨fun r hr => ?_, fun v _ => by rw [hz3, hz2, hz1], fun hfl => ?_,
      fun _ => hd3.trans (hd2.trans hd1), hf3.trans (hf2.trans hf1), hg3.trans (hg2.trans hg1)⟩
    · refine get64_eq ho r (fun h => hr (h ▸ List.mem_cons_self)) fun q hqr => ?_
      refine hunch q (fun hq => hr ?_) (fun hfp h => hr ?_)
      · simp only [FrameConfig.leaveClobbers, List.cons_append, List.mem_cons, List.mem_append,
          List.mem_map]
        exact .inr (.inr ⟨q, hq, hqr⟩)
      · simp [FrameConfig.leaveClobbers, hfp, ← hqr, h, CalleeSaved.reg64]
    · rw [hs3, hs2, hs1]


/-- **Prologue, body and epilogue compose for a dynamic frame.** As `function_correct`, but for a
configuration with a dynamic area (`cfg.dynamic`): the body runs under the dynamic frame
invariant `FrameInvD`, so it may move `%rsp` anywhere in the callees' reservation (with
`dynAllocProg`, `releaseProg`, …), and may refine the slot area predicate to any `S'` that
implies ownership of the slot area. The epilogue recovers the save area from `%rbp`. The slot
area may be of any size (a probed allocation of a page or more included). -/
theorem function_correct_dyn (cfg : FrameConfig) (hdyn : cfg.dynamic = true)
    (hre : cfg.realign = false) (e : Nat)
    (hd : cfg.frameBytes + e < 2 ^ 64) (body : _root_.Program)
    (hlbl : body.usedLabels ⊆ Kraken.Program.labels body)
    [l : WellFormedLayout (fnProg cfg body)] (R R' S' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (he : e ≤ (slotBase cfg t).toNat)
    (hS' : ∀ m, S' m → Owned cfg.frameSize (slotBase cfg t) m)
    (hdisj : d.disjoint cfg.leaveClobbers = true) (hQ : ReadsOnly d (Q t))
    (hbody : @FragmentSpec body (layoutLeft (layoutRight l))
        (fun s => FrameInvD cfg e (Owned cfg.frameSize (slotBase cfg t)) R ra t s ∧
          cfg.enterClobbers.Agree t s)
        (fun _ s => FrameInvD cfg e S' R' ra t s ∧ Q t s))
    (hcall : SysV.Call (cfg.frameBytes + e) R ra t) :
    Eventually (step1 (fnProg cfg body).toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret (cfg.frameBytes + e) R' ra t st.data ∧ Q t st.data)
      ⟨t, (fnProg cfg body).toExecutable.startAddr⟩ := by
  have hcl : (body ++ (cfg.leaveProg ++ retInstr)).usedLabels ⊆
      Kraken.Program.labels (body ++ (cfg.leaveProg ++ retInstr)) := by
    intro x hx
    rw [usedLabels_append, usedLabels_append, usedLabels_leaveProg] at hx
    simp only [List.nil_append, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [Kraken.Program.labels, List.filterMap_append, List.mem_append]
      exact .inl (hlbl hx)
    · cases hx
  refine FragmentSpec.seq_exit (M := X86Asm.machine) (l := l) (closed_of_nil (usedLabels_enterProg cfg)) hcl
    (@enter_spec_gen cfg hre e R ra t hd (layoutLeft l)) ⟨rfl, hcall⟩ ?_
  rintro s1 ⟨hinv1, hag1⟩
  refine FragmentSpec.seq_exit (M := X86Asm.machine) (l := layoutRight l) hlbl
    (closed_of_nil (by rw [usedLabels_append, usedLabels_leaveProg]; rfl))
    hbody ⟨(FrameInvS.of_frameInv hinv1).toD hdyn he, hag1⟩ ?_
  rintro s2 ⟨hinv2, hq2⟩
  refine FragmentSpec.seq_exit (M := X86Asm.machine) (l := layoutRight (layoutRight l))
    (closed_of_nil (usedLabels_leaveProg cfg)) (closed_of_nil rfl)
    (@leave_dyn_spec cfg hdyn e S' R' ra t hd hS' (layoutLeft (layoutRight (layoutRight l))))
    hinv2 ?_
  rintro s3 ⟨⟨hsp3, hsaved, hdf3, hm3⟩, hag3⟩
  refine eventually_weaken _ _ _ _ ?_
    (@ret_spec (layoutRight (layoutRight (layoutRight l))) _ ra _ s3 hsp3 hm3)
  rintro st ⟨hpc, hr4, hz4, hs4, hd4, hf4, hg4, hm4⟩
  have hag4 : cfg.leaveClobbers.Agree s3 st.data := by
    refine ⟨fun r hr => ?_, fun v _ => by rw [hz4], fun _ => hs4, fun _ => hd4, hf4, hg4⟩
    rw [hr4]
    cases r <;> first | rfl | exact absurd List.mem_cons_self hr
  refine ⟨hpc, ⟨?_, by rw [hd4, hdf3], ?_, ?_⟩, ?_⟩
  · rw [hr4]
  · have h := fun q => (get_rsp_update q s3.regs _).symm.trans (hsaved q)
    simp only [SysV.SavedRegs, hr4]
    exact ⟨h .rbx, h .rbp, h .r12, h .r13, h .r14, h .r15⟩
  · rw [hm4]
    exact Owned.intro hm3 (Int.toBytes_length _ _)
  · exact Clobbers.frame hdisj hQ (Clobbers.agree_union_self (hag3.trans hag4)) hq2

end X86Asm.Frame
