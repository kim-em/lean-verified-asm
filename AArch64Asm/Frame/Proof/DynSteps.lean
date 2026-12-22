/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.DynStates
public import AArch64Asm.Frame.Proof.StateSteps

/-!
# `sp` at the states of a dynamic-area part

Milestone 21, step 21.5b: the step invariants (`always_of_part_inv`'s `J`) that bound `sp` at
every state of a dynamic body's parts, so that `BodyInvD` can ask for `sp` within the
reservation (`InReserve`) at every state, an allocation's descent included.

* **Parts that keep `sp`** (`SpShape`: every directive keeps `sp`, `Directive.keepsSp`, but the
  last, which falls through or stores): `sp` as at the start or at the end (`SpInv`), kept by
  every step (`step1_spInv`). The checks and the result of an allocation, a mark and a release
  have it (`dynCheck_spShape`, `dynResult_spShape`, `markProg_spShape`, `releaseProg_spShape`).
* **The descent** (`dynDescent`), from `sp = C` with `x16 = T`: a table of facts by index
  (`DescK`, through `AtIdx`) with `T ≤ sp ≤ C` at each instruction (`DescK.sp`), kept by every
  step (`step1_descK`): the distances into `x16` and `x17`, then `sp = T + r + 4096 n` with
  `x16 = n` at the loop's head, a page lower after its `sub`, then `T + r` and `T`. A probe's
  step is the one given (`probe_next`): it changes nothing, and whether it steps at all is the
  run's matter.
* **The pieces of an allocation** (`dynAlloc_pieces`, `dynCheck_closed`, `dynDescent_closed`,
  `dynResult_closed`) are each a part of their own, for `body_seg`
  (`AArch64Asm.Frame.Proof.DynBody`).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

open Emit (ins)

/-- **The `sp` shape of a part**: each of its directives keeps `sp` (`Directive.keepsSp`), but
the last, which falls through or is a store (a release's `mov sp, x16`, a mark's store). -/
def SpShape (p : Code) : Prop :=
  ∀ j d, p[j]? = some d →
    Directive.keepsSp d = true ∨ (j + 1 = p.length ∧ (fallsB d = true ∨ IsStore d))

theorem SpShape.of_all {p : Code} (h : keepsSpB p = true) : SpShape p :=
  fun _ _ hd => .inl (List.all_eq_true.mp h _ (List.mem_of_getElem? hd))

/-- **The part's `sp` invariant**: `sp` as at the part's start, or the part's end. -/
def SpInv (p : Code) [Layout p] (v : UInt64) (st : MachineState) : Prop :=
  st.data.regs.SP = v ∨ st.pc = p.toExecutable.addrOf p.length

/-- A step whose next states have a property has it. -/
theorem step1_of_nexts {X : Executable} {st : MachineState} {P Q : MachineState → Prop}
    (h : step1 X st P) (hn : Nexts Q (effOf X st)) : step1 X st Q := by
  change (effOf X st).All _ at h ⊢
  rw [all_iff_resolvesTo] at h ⊢
  intro ls o hr
  obtain ⟨st', rfl, -⟩ := h ls o hr
  exact ⟨st', rfl, hn ls st' hr⟩

/-- **`SpInv` is kept by every step** of a part with its `sp` shape (`always_of_part_inv`'s step
invariant). -/
theorem step1_spInv {p : Code} [l : WellFormedLayout p] (hp : SpShape p) {v : UInt64} {j : Nat}
    {d : Directive} (hd : p[j]? = some d) (hpos : 0 < l.size j) {u : MachineData}
    (hJ : SpInv p v ⟨u, p.toExecutable.addrOf j⟩) {P : MachineState → Prop}
    (h : step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
      ⟨u, p.toExecutable.addrOf j⟩ P) :
    step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
      ⟨u, p.toExecutable.addrOf j⟩ (SpInv p v) := by
  have hv : u.regs.SP = v := hJ.resolve_right fun h => addrOf_ne_end hd hpos h
  rcases hp j d hd with hk | ⟨hj, hf | hs⟩
  · change (effOf _ _).All _ at h ⊢
    rw [effOf_at_withResolver _ hd hpos u] at h ⊢
    exact all_imp (@Directive.interp_keepsSp p.toExecutable.labels _ d hk u _ _ _ _ _ v
      (fun _ h => KeepsSp.done (h.trans hv)) (fun _ _ h => KeepsSp.done (h.trans hv)) P h)
      fun _ h => .inl h.2
  all_goals refine step1_of_nexts h ?_; rw [effOf_at_withResolver _ hd hpos u]
  · exact @Nexts.interp_of_fallsB p.toExecutable.labels _ _ d hf _ _ _ _
      fun _ => Nexts.done (Or.inr (by rw [hj]))
  · exact @Nexts.interp_of_store _ p.toExecutable.labels _ d hs _ _ _ _
      fun _ => Nexts.done (Or.inr (by rw [hj]))

/-! ## The descent's steps -/

section Steps

variable {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p] {k : Nat}
  {s : MachineData}

/-- `ubfm d, n, #12, #63` (`lsr d, n, #12`). -/
theorem lsr12_step {d n : XReg} (hk : p[k]? = some (ins (.UBFM (xz d) (xz n) 12 63))) :
    StepTo R p k s { s with
      regs := s.regs.setXReg d (evalUBFM (w := .W64) (s.regs.getXReg n).toBitVec 12 63) } :=
  step_at hk fun _ _ _ => by
    rw [Interp.ubfm]
    simp only [xz, getRegOrZr_low_reg, setRegOrZr_low_reg, BitVec.setWidth_eq]

/-- `and d, n, #c` (a logical immediate). -/
theorem andImm_step {d n : XReg} {c : Int64}
    (hk : p[k]? = some (ins (.AND_i (xs d) (xz n) (.int64 c)))) :
    StepTo R p k s { s with
      regs := s.regs.setXReg d ((s.regs.getXReg n).toBitVec &&& BitVec.ofInt 64 c.toInt) } :=
  step_at hk fun _ _ _ => by
    rw [Interp.and_imm]
    simp [xz, xs]

/-- `cbz r, lbl` with `r = 0`, `lbl` defined at `j`: to `j`. -/
theorem cbz_taken_step {r : XReg} {lbl : Kraken.Label} {j : Nat} (hj : p[j]? = some (.label lbl))
    (hk : p[k]? = some (ins (.CBZ (xz r) (.label lbl)))) (hz : s.regs.getXReg r = 0) :
    StepToAt R p k j s s := by
  have hv : s.regs.getRegOrZr (xz r) = (s.regs.getXReg r).toBitVec := by simp [xz]
  show step1 _ _ _
  rw [Step.step1_at R hk, Interp.cbz, hv, label_target hj, hz]
  rfl

/-- `cbz r, lbl` with `r ≠ 0`: on. -/
theorem cbz_not_step {r : XReg} {lbl : Kraken.Label}
    (hk : p[k]? = some (ins (.CBZ (xz r) (.label lbl)))) (hz : s.regs.getXReg r ≠ 0) :
    StepTo R p k s s := by
  have hv : s.regs.getRegOrZr (xz r) = (s.regs.getXReg r).toBitVec := by simp [xz]
  have : (s.regs.getXReg r).toBitVec ≠ 0 := fun h => hz (UInt64.toBitVec_inj.mp h)
  refine step_at hk fun _ _ _ => ?_
  rw [Interp.cbz, hv]
  simp only [this, ↓reduceIte]

/-- **A probe that steps steps on**, to the next directive with nothing changed: its load is
to `xzr`. (Whether it steps at all, the address's readability, is not asked: the given step
`h` has.) -/
theorem probe_next (hk : p[k]? = some probeInstr) {P : MachineState → Prop}
    (h : step1 (Executable.withResolver p.toExecutable R) ⟨s, p.toExecutable.addrOf k⟩ P) :
    StepTo R p k s s := by
  refine step1_of_nexts h ?_
  rw [effOf_at_withResolver R hk (size_pos_of_instr hk) s]
  simp only [probeInstr, ins, Directive.interp, Instr.interp]
  refine Nexts.exec ?_
  simp only [Operation.interp, AddrOrLit.interpLoad]
  unfold AddrExpr.interpLoad
  refine Nexts.checkSPAlignment ?_
  exact Nexts.load_self fun v => Nexts.done (by simp [spAddr])

end Steps

/-! ## Indices of a part's own executable -/

/-- **Two directives of positive size at one address are one.** -/
theorem idx_eq_of_addrOf {p : Code} [l : WellFormedLayout p] {a b : Nat} {da db : Directive}
    (ha : p[a]? = some da) (hpa : 0 < l.size a) (hb : p[b]? = some db) (hpb : 0 < l.size b)
    (h : p.toExecutable.addrOf a = p.toExecutable.addrOf b) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · have := addrOf_ne_of_pos (n := b - a) ha hpa (by omega)
    rw [Nat.add_sub_cancel' (Nat.le_of_lt hab)] at this
    exact absurd h.symm this
  · exact hab
  · have := addrOf_ne_of_pos (n := a - b) hb hpb (by omega)
    rw [Nat.add_sub_cancel' (Nat.le_of_lt hab)] at this
    exact absurd h this

/-- **A table of facts by index**: at a state at the address of a directive of positive size,
the fact for its index. -/
def AtIdx (p : Code) [l : Layout p] (K : Nat → MachineData → Prop) (st : MachineState) : Prop :=
  ∀ j d, p[j]? = some d → 0 < l.size j → st.pc = p.toExecutable.addrOf j → K j st.data

/-- `AtIdx` at an instruction's address, from its fact. -/
theorem AtIdx.of_instr {p : Code} [l : WellFormedLayout p] {K : Nat → MachineData → Prop}
    {m : Nat} {i : Instr} (hm : p[m]? = some (.instr i)) {u : MachineData} (hK : K m u) :
    AtIdx p K ⟨u, p.toExecutable.addrOf m⟩ := fun j _ hd hpos hpc => by
  obtain rfl := idx_eq_of_addrOf hd hpos hm (size_pos_of_instr hm) hpc.symm
  exact hK

/-- `AtIdx` at a label's address, from the next instruction's fact. -/
theorem AtIdx.of_label {p : Code} [l : WellFormedLayout p] {K : Nat → MachineData → Prop}
    {m : Nat} {lbl : Kraken.Label} {i : Instr} (hm : p[m]? = some (.label lbl))
    (hm' : p[m + 1]? = some (.instr i)) {u : MachineData} (hK : K (m + 1) u) :
    AtIdx p K ⟨u, p.toExecutable.addrOf m⟩ := by
  rw [← addrOf_label_succ hm]
  exact AtIdx.of_instr hm' hK

/-- `AtIdx` at the end. -/
theorem AtIdx.at_end {p : Code} [l : WellFormedLayout p] {K : Nat → MachineData → Prop}
    {u : MachineData} : AtIdx p K ⟨u, p.toExecutable.addrOf p.length⟩ :=
  fun _ _ hd hpos hpc => absurd hpc (addrOf_ne_end hd hpos).symm

/-- `AtIdx` at a label at the end. -/
theorem AtIdx.of_label_end {p : Code} [l : WellFormedLayout p] {K : Nat → MachineData → Prop}
    {m : Nat} {lbl : Kraken.Label} (hm : p[m]? = some (.label lbl)) (he : m + 1 = p.length)
    {u : MachineData} : AtIdx p K ⟨u, p.toExecutable.addrOf m⟩ := by
  rw [← addrOf_label_succ hm, he]
  exact AtIdx.at_end

/-- A determined step to a state in `AtIdx` is a step in it. -/
theorem step1_atIdx {p : Code} [Layout p] {X : Executable} {st : MachineState}
    {K : Nat → MachineData → Prop} {u' : MachineData} {m : Nat}
    (h : step1 X st (· = ⟨u', p.toExecutable.addrOf m⟩))
    (hK : AtIdx p K ⟨u', p.toExecutable.addrOf m⟩) : step1 X st (AtIdx p K) :=
  all_imp h fun _ he => he ▸ hK

/-! ## The descent -/

/-- **The descent's facts by index** (`dynDescent`), from `sp = C` with `x16 = T`: with
`R = C − T`, `q = R / 4096` and `r = R % 4096`, the distances computed into `x16` and `x17`, then
`sp = T + r + 4096 n` with `x16 = n` at the loop's head, a page lower after its `sub`, and
`T + r`, then `T`, after it. Each has `T ≤ sp ≤ C`. -/
def DescK (C T : Nat) : Nat → MachineData → Prop
  | 0, u => u.regs.SP.toBitVec.toNat = C ∧ (u.regs.getXReg .X16).toBitVec.toNat = T
  | 1, u => u.regs.SP.toBitVec.toNat = C ∧ (u.regs.getXReg .X17).toBitVec.toNat = C - T
  | 2, u => u.regs.SP.toBitVec.toNat = C ∧ (u.regs.getXReg .X17).toBitVec.toNat = C - T ∧
      (u.regs.getXReg .X16).toBitVec.toNat = (C - T) / 4096
  | 3, u => u.regs.SP.toBitVec.toNat = C ∧
      (u.regs.getXReg .X17).toBitVec.toNat = (C - T) % 4096 ∧
      (u.regs.getXReg .X16).toBitVec.toNat = (C - T) / 4096
  | 5, u => (u.regs.getXReg .X17).toBitVec.toNat = (C - T) % 4096 ∧
      1 ≤ (u.regs.getXReg .X16).toBitVec.toNat ∧
      (u.regs.getXReg .X16).toBitVec.toNat ≤ (C - T) / 4096 ∧
      u.regs.SP.toBitVec.toNat = T + (C - T) % 4096 + 4096 * (u.regs.getXReg .X16).toBitVec.toNat
  | 6, u | 7, u => (u.regs.getXReg .X17).toBitVec.toNat = (C - T) % 4096 ∧
      1 ≤ (u.regs.getXReg .X16).toBitVec.toNat ∧
      (u.regs.getXReg .X16).toBitVec.toNat ≤ (C - T) / 4096 ∧
      u.regs.SP.toBitVec.toNat + 4096 =
        T + (C - T) % 4096 + 4096 * (u.regs.getXReg .X16).toBitVec.toNat
  | 8, u => (u.regs.getXReg .X17).toBitVec.toNat = (C - T) % 4096 ∧
      (u.regs.getXReg .X16).toBitVec.toNat < (C - T) / 4096 ∧
      u.regs.SP.toBitVec.toNat = T + (C - T) % 4096 + 4096 * (u.regs.getXReg .X16).toBitVec.toNat
  | 10, u => (u.regs.getXReg .X17).toBitVec.toNat = (C - T) % 4096 ∧
      u.regs.SP.toBitVec.toNat = T + (C - T) % 4096
  | 11, u => (u.regs.getXReg .X17).toBitVec.toNat = (C - T) % 4096 ∧ (C - T) % 4096 ≠ 0 ∧
      u.regs.SP.toBitVec.toNat = T + (C - T) % 4096
  | 12, u => u.regs.SP.toBitVec.toNat = T
  | _, _ => True

/-- **The descent's instructions**: the indices of its directives of positive size (all but its
three labels). -/
theorem descent_idx {lbl : String} [l : WellFormedLayout (dynDescent lbl)] {j : Nat}
    {d : Directive} (hd : (dynDescent lbl)[j]? = some d) (hpos : 0 < l.size j) :
    j ∈ [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12] := by
  have hj : j < 14 := (List.getElem?_eq_some_iff.mp hd).1
  have hnl : ∀ lb, d ≠ .label lb := by
    rintro lb rfl
    simp [Kraken.Layout.size, hd] at hpos
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    first
      | decide
      | exact (hnl _ (by simpa [dynDescent] using hd.symm)).elim
      | omega

/-- **Every fact of the table bounds `sp`**: `T ≤ sp ≤ C`, at the descent's instructions. -/
theorem DescK.sp {C T j : Nat} {u : MachineData} (hT : T ≤ C) (h : DescK C T j u)
    (hj : j ∈ [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12]) :
    T ≤ u.regs.SP.toBitVec.toNat ∧ u.regs.SP.toBitVec.toNat ≤ C := by
  have hdiv := Nat.div_add_mod (C - T) 4096
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [DescK] at h <;> omega

/-- **The descent's table is kept by every step** (`always_of_part_inv`'s step invariant), from
`T ≤ C < 2^64`: each instruction's fact gives the next one's, or the taken branch's target's,
or the end. -/
theorem step1_descK {lbl : String} [l : WellFormedLayout (dynDescent lbl)] {C T : Nat}
    (hT : T ≤ C) (hC : C < 2 ^ 64) {j : Nat} {d : Directive}
    (hd : (dynDescent lbl)[j]? = some d) (hpos : 0 < l.size j) {u : MachineData}
    (hJ : AtIdx (dynDescent lbl) (DescK C T) ⟨u, (dynDescent lbl).toExecutable.addrOf j⟩)
    {P : MachineState → Prop}
    (h : step1 (Executable.withResolver (dynDescent lbl).toExecutable
        (Executable.resolver (dynDescent lbl).toExecutable))
      ⟨u, (dynDescent lbl).toExecutable.addrOf j⟩ P) :
    step1 (Executable.withResolver (dynDescent lbl).toExecutable
        (Executable.resolver (dynDescent lbl).toExecutable))
      ⟨u, (dynDescent lbl).toExecutable.addrOf j⟩ (AtIdx (dynDescent lbl) (DescK C T)) := by
  have hK := hJ j d hd hpos rfl
  have hj : j < 14 := (List.getElem?_eq_some_iff.mp hd).1
  have hdiv := Nat.div_add_mod (C - T) 4096
  have hsp := u.regs.SP.toBitVec.isLt
  have h16 := (u.regs.getXReg .X16).toBitVec.isLt
  have h17 := (u.regs.getXReg .X17).toBitVec.isLt
  have hz : ∀ r : XReg, u.regs.getXReg r = 0 ↔ (u.regs.getXReg r).toBitVec.toNat = 0 := fun r =>
    ⟨fun h => by rw [h]; rfl, fun h => UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)⟩
  have hnl : ∀ lb, d ≠ .label lb := by
    rintro lb rfl
    simp [Kraken.Layout.size, hd] at hpos
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · -- `sub x17, sp, x16, uxtx`
    refine step1_atIdx (subUxtx_step (d := xs .X17) (src := spReg) (m := .X16) rfl)
      (AtIdx.of_instr (m := 1) rfl ?_)
    simp only [DescK] at hK ⊢
    simp only [xs, spReg, setRegOrSp_low_reg, getRegOrSp_low_sp, BitVec.setWidth_eq,
      SP_setXReg', getXReg_setXReg, ↓reduceIte, UInt64.toBitVec_ofBitVec, BitVec.toNat_sub]
    omega
  · -- `lsr x16, x17, #12`
    refine step1_atIdx (lsr12_step (d := .X16) (n := .X17) rfl) (AtIdx.of_instr (m := 2) rfl ?_)
    simp only [DescK] at hK ⊢
    simp only [SP_setXReg', getXReg_setXReg, ↓reduceIte, reduceCtorEq, UInt64.toBitVec_ofBitVec,
      ubfm_lsr12]
    omega
  · -- `and x17, x17, #4095`
    refine step1_atIdx (andImm_step (d := .X17) (n := .X17) rfl) (AtIdx.of_instr (m := 3) rfl ?_)
    simp only [DescK] at hK ⊢
    simp only [SP_setXReg', getXReg_setXReg, ↓reduceIte, reduceCtorEq, UInt64.toBitVec_ofBitVec,
      and4095]
    omega
  · -- `cbz x16, rest`
    simp only [DescK] at hK
    by_cases h0 : u.regs.getXReg .X16 = 0
    · refine step1_atIdx (cbz_taken_step (j := 9) rfl rfl h0)
        (AtIdx.of_label (m := 9) rfl rfl ?_)
      have := (hz _).mp h0
      simp only [DescK]
      omega
    · refine step1_atIdx (cbz_not_step rfl h0) (AtIdx.of_label (m := 4) rfl rfl ?_)
      have := mt (hz _).mpr h0
      simp only [DescK]
      omega
  · exact (hnl _ (by simpa [dynDescent] using hd.symm)).elim
  · -- `sub sp, sp, #1, lsl #12`
    refine step1_atIdx (subImm_step (d := spReg) (src := spReg) (n := 1) (hi := true)
      (by decide) rfl) (AtIdx.of_instr (m := 6) rfl ?_)
    simp only [DescK] at hK ⊢
    simp only [spReg, setRegOrSp_low_sp, getRegOrSp_low_sp, BitVec.setWidth_eq, ↓reduceIte,
      BitVec.toNat_sub, BitVec.toNat_ofNat, getXReg_withSp]
    omega
  · -- the probe
    refine step1_atIdx (probe_next rfl h) (AtIdx.of_instr (m := 7) rfl ?_)
    exact hK
  · -- `sub x16, x16, #1`
    refine step1_atIdx (subImm_step (d := xs .X16) (src := xs .X16) (n := 1) (hi := false)
      (by decide) rfl) (AtIdx.of_instr (m := 8) rfl ?_)
    simp only [DescK] at hK ⊢
    simp only [xs, setRegOrSp_low_reg, getRegOrSp_low_reg, BitVec.setWidth_eq, SP_setXReg',
      getXReg_setXReg, ↓reduceIte, reduceCtorEq, Bool.false_eq_true, UInt64.toBitVec_ofBitVec,
      BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · -- `cbnz x16, loop`
    simp only [DescK] at hK
    by_cases h0 : u.regs.getXReg .X16 = 0
    · refine step1_atIdx (cbnz_not_step rfl h0) (AtIdx.of_label (m := 9) rfl rfl ?_)
      have := (hz _).mp h0
      simp only [DescK]
      omega
    · refine step1_atIdx (cbnz_taken_step (j := 4) rfl rfl h0)
        (AtIdx.of_label (m := 4) rfl rfl ?_)
      have := mt (hz _).mpr h0
      simp only [DescK]
      omega
  · exact (hnl _ (by simpa [dynDescent] using hd.symm)).elim
  · -- `cbz x17, done`
    simp only [DescK] at hK
    by_cases h0 : u.regs.getXReg .X17 = 0
    · exact step1_atIdx (cbz_taken_step (j := 13) rfl rfl h0) (AtIdx.of_label_end rfl rfl)
    · refine step1_atIdx (cbz_not_step rfl h0) (AtIdx.of_instr (m := 11) rfl ?_)
      have := mt (hz _).mpr h0
      simp only [DescK]
      omega
  · -- `sub sp, sp, x17, uxtx`
    refine step1_atIdx (subUxtx_step (d := spReg) (src := spReg) (m := .X17) rfl)
      (AtIdx.of_instr (m := 12) rfl ?_)
    simp only [DescK] at hK ⊢
    simp only [spReg, setRegOrSp_low_sp, getRegOrSp_low_sp, BitVec.setWidth_eq,
      BitVec.toNat_sub]
    omega
  · -- the last probe
    exact step1_atIdx (probe_next rfl h) (AtIdx.of_label_end rfl rfl)
  · exact (hnl _ (by simpa [dynDescent] using hd.symm)).elim
  · omega

/-! ## The pieces of the dynamic parts -/

/-- A part all of whose directives but the last keep `sp`, the last falling through or a store,
has its `sp` shape. -/
theorem SpShape.snoc {p : Code} {d : Directive} (hp : keepsSpB p = true)
    (hd : fallsB d = true ∨ IsStore d) : SpShape (p ++ [d]) := by
  intro j d' hj
  have hlt := (List.getElem?_eq_some_iff.mp hj).1
  simp only [List.length_append, List.length_singleton] at hlt
  by_cases h : j < p.length
  · rw [List.getElem?_append_left h] at hj
    exact .inl (List.all_eq_true.mp hp _ (List.mem_of_getElem? hj))
  · have hj' : j = p.length := by omega
    subst hj'
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    cases hj
    exact .inr ⟨by simp, hd⟩

theorem keepsSpB_append {p q : Code} (hp : keepsSpB p = true) (hq : keepsSpB q = true) :
    keepsSpB (p ++ q) = true := by
  simp only [keepsSpB, List.all_append, Bool.and_eq_true] at hp hq ⊢
  exact ⟨hp, hq⟩

theorem fpBelowX17_keepsSp (m : Nat) : keepsSpB (fpBelowX17 m) = true :=
  keepsSpB_append (keepsSpB_movInto _ _) (by
    simp [keepsSpB, Directive.keepsSp, Operation.writesSp, ins, RegOrSp.isSp, xs])

/-- **A mark keeps `sp`.** -/
theorem markProg_keepsSp (m : Nat) : keepsSpB (markProg m) = true := by
  unfold markProg storeMark
  split
  · simp [keepsSpB, Directive.keepsSp, Operation.writesSp, ins, addImm, RegOrSp.isSp, xs]
  · have h := fpBelowX17_keepsSp m
    simp only [keepsSpB, List.all_cons, List.all_append, List.all_nil] at h ⊢
    simp [h, Directive.keepsSp, Operation.writesSp, ins, addImm, RegOrSp.isSp, xs, x17Addr,
      AddrExpr.writesSp]

theorem markProg_spShape (m : Nat) : SpShape (markProg m) := SpShape.of_all (markProg_keepsSp m)

/-- **A release keeps `sp`** until its last instruction, `mov sp, x16`. -/
theorem releaseProg_spShape (m : Nat) (lbl : String) : SpShape (releaseProg m lbl) := by
  have hl : keepsSpB (loadMark m) = true := by
    unfold loadMark; split
    · simp [keepsSpB, Directive.keepsSp, Operation.writesSp, ins]
    · exact keepsSpB_append (fpBelowX17_keepsSp m)
        (by simp [keepsSpB, Directive.keepsSp, Operation.writesSp, ins, x17Addr,
          AddrExpr.writesSp, AddrOrLit.writesSp])
  rw [releaseProg, show ∀ a b c d e : Directive, loadMark m ++ [a, b, c, d, e] =
    (loadMark m ++ [a, b, c, d]) ++ [e] by simp]
  exact SpShape.snoc (keepsSpB_append hl (by
    simp [keepsSpB, Directive.keepsSp, Operation.writesSp, ins, trapInstr, spReg]))
    (.inl rfl)

/-- **An allocation's checks keep `sp`** (`dynCheck_noSp`). -/
theorem dynCheck_spShape (size : DynSize) (kk O : Nat) (lbl : String) :
    SpShape (dynCheck size kk O lbl) :=
  SpShape.of_all (dynCheck_noSp size kk O lbl)

/-- **An allocation's result keeps `sp`.** -/
theorem dynResult_keepsSp (O : Nat) (dst : XReg) : keepsSpB (dynResult O dst) = true := by
  unfold dynResult; split
  · simp [keepsSpB, Directive.keepsSp, Operation.writesSp, ins, addImm, RegOrSp.isSp, xs]
  · exact keepsSpB_append (keepsSpB_movInto _ _)
      (by simp [keepsSpB, Directive.keepsSp, Operation.writesSp, ins, RegOrSp.isSp, xs])

theorem dynResult_spShape (O : Nat) (dst : XReg) : SpShape (dynResult O dst) :=
  SpShape.of_all (dynResult_keepsSp O dst)

theorem dynCheck_closed (size : DynSize) (kk O : Nat) (lbl : String) :
    LabelClosed (dynCheck size kk O lbl) := by
  intro l hl
  simp only [dynCheck, List.flatMap_append, flatMap_usedLabels_safe (prep_safe size),
    flatMap_usedLabels_safe (subsOut_safe _), List.nil_append, List.append_nil] at hl
  have hl' : l ∈ [dynTrap lbl, dynOk lbl] := hl
  have hc : ∀ x ∈ [dynTrap lbl, dynOk lbl],
      x ∈ Kraken.Program.labels (dynCheck size kk O lbl) := fun x hx => by
    unfold dynCheck; exact mem_labels_append_right hx
  exact hc l hl'

theorem dynDescent_closed (lbl : String) : LabelClosed (dynDescent lbl) := by
  intro l hl
  have hl' : l ∈ [dynRest lbl, dynLoopLabel lbl, dynDone lbl] := hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
  rcases hl' with rfl | rfl | rfl <;> simp [Kraken.Program.labels, dynDescent, ins, subImm,
    probeInstr]

theorem dynResult_closed (O : Nat) (dst : XReg) : LabelClosed (dynResult O dst) :=
  closed_of_safe (dynResult_safe O dst)

/-- **The pieces of an allocation keep memory and are resolver-free.** -/
theorem dynAlloc_pieces (size : DynSize) (kk O : Nat) (lbl : String) (dst : XReg) :
    (dynCheck size kk O lbl).all keepsMemB = true ∧ (dynDescent lbl).all keepsMemB = true ∧
      (dynResult O dst).all keepsMemB = true ∧ resolverFreeB (dynCheck size kk O lbl) = true ∧
      resolverFreeB (dynDescent lbl) = true ∧ resolverFreeB (dynResult O dst) = true := by
  have h1 := dynAlloc_keepsMem size kk O lbl dst
  have h2 := dynAlloc_symFree size kk O lbl dst
  simp only [resolverFreeB, dynAllocProg, List.all_append, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨h1.1.1, h1.1.2, h1.2, h2.1.1, h2.1.2, h2.2⟩

end AArch64Asm.Frame
