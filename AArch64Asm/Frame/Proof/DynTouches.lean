/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.DynSteps
public import AArch64Asm.Frame.Proof.Touch

/-!
# What a dynamic allocation touches

Milestone 21, step 21.6: the probe coverage of a dynamic allocation (`Frame.dynAlloc`), over the
raw paths of its descent (`dynDescent`), from `sp = C` with `x16 = T` (`DescK C T 0`):

* `dynAlloc_touches`: every prefix of the descent's run from its start touches only `[T, C)`,
  each touch at most a page below the lowest so far from `C` (`Stride 4096 C`), and at its end
  `sp = T` with the lowest touch at most `T`: the allocation's final probe, or for a distance
  that is a whole number of pages the loop's last probe, or for a zero distance no touch at all.
* `dynCheck_touchFree`, `dynResult_touchFree`: the allocation's checks and its result are
  register-only (`Touch.touchFree`), so they touch nothing, and the allocation's touches are its
  descent's.

The run is tabulated by index as `DescK` is (`AArch64Asm.Frame.Proof.DynSteps`), with the
lowest touch against `sp` at each index (`DescT`), and each step's touches come from the
instruction lemmas (`AArch64Asm.Frame.Proof.Touch`), with no premise on memory: a probe touches
`sp` whether or not it is readable, and one that is not reaches no next state.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Writes
open AArch64Asm.Atomic.RawStep (T)

@[expose] public section

namespace AArch64Asm.Frame

open Emit (ins)
open Touch

/-! ## Steps at an index -/

/-- The effect tree of one step, of the AArch64 effect machine. -/
abbrev effA (e : Executable) (st : MachineState) : Effects := EffectMachine.eff (M := machine) e st

section At

variable {p : Code} [l : WellFormedLayout p] {R : SymbolResolver} {k : Nat} {u : MachineData}
  {ns : List Node} {st' : MachineState}

/-- A raw path of the step at index `k` is one of its directive's. -/
theorem path_at {d : Directive} (hd : p[k]? = some d) (hpos : 0 < l.size k)
    {o : Outcome MachineData}
    (hp : Path (effA (Executable.withResolver p.toExecutable R) ⟨u, p.toExecutable.addrOf k⟩) ns o)
        :
    Path (T p.toExecutable.labels R d u ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
      (p.toExecutable.addrOf (k + 1))) ns o := by
  have h := effOf_at_withResolver R hd hpos u
  change Path (effOf _ _) ns o at hp
  rw [h] at hp
  exact hp

/-- A register-only instruction's step touches nothing. -/
theorem touched_free {i : Instr} (hd : p[k]? = some (.instr i)) (hf : touchFree i.operation = true)
    (hp : Path (effA (Executable.withResolver p.toExecutable R) ⟨u, p.toExecutable.addrOf k⟩) ns
      (.next st')) : touched ns = [] :=
  touchFree_touches hf ns st' (path_at hd (size_pos_of_instr hd) hp)

/-- A step of register-only code touches nothing. -/
theorem touched_freeB (hc : touchFreeB p = true) {d : Directive} (hd : p[k]? = some d)
    (hpos : 0 < l.size k)
    (hp : Path (effA (Executable.withResolver p.toExecutable R) ⟨u, p.toExecutable.addrOf k⟩) ns
      (.next st')) : touched ns = [] :=
  touchFreeD_touches (List.all_eq_true.mp hc d (List.mem_of_getElem? hd)) ns st'
    (path_at hd hpos hp)

/-- The probe's step touches `sp`, and changes nothing. -/
theorem touched_probe (hd : p[k]? = some probeInstr)
    (hp : Path (effA (Executable.withResolver p.toExecutable R) ⟨u, p.toExecutable.addrOf k⟩) ns
      (.next st')) :
    touched ns = [u.regs.SP.toBitVec.toNat] ∧ st' = ⟨u, p.toExecutable.addrOf (k + 1)⟩ := by
  have h := path_at hd (size_pos_of_instr hd) hp
  exact ⟨probe_touches ns st' h, probe_next_eq h⟩

/-- A determined step's raw paths go where it does. -/
theorem next_of_stepToAt {k' : Nat} {s' : MachineData} (h : StepToAt R p k k' u s')
    (hp : Path (effA (Executable.withResolver p.toExecutable R) ⟨u, p.toExecutable.addrOf k⟩) ns
      (.next st')) : st' = ⟨s', p.toExecutable.addrOf k'⟩ := by
  unfold effA at hp
  exact VerifiedAsm.step_next (M := machine) (P := (· = ⟨s', p.toExecutable.addrOf k'⟩)) h
    hp.resolvesTo

end At

/-! ## The descent -/

/-- `sp`, as a number. -/
abbrev spN (u : MachineData) : Nat := u.regs.SP.toBitVec.toNat

/-- **The descent's touches by index**: `DescK`, with the lowest touch so far (from `C`) against
`sp`: no touch before the loop; at most `sp` at the loop's head, after its probe and at the
rest; a page above `sp` after the loop's `sub`, and above `sp = T < C` after the rest's; at the
end (index 14), `sp = T` and the lowest touch at most `T`. Labels have no state. -/
def DescT (C T : Nat) : Nat → MachineData → List Nat → Prop
  | 0, u, l => DescK C T 0 u ∧ l = []
  | 1, u, l => DescK C T 1 u ∧ l = []
  | 2, u, l => DescK C T 2 u ∧ l = []
  | 3, u, l => DescK C T 3 u ∧ l = []
  | 5, u, l => DescK C T 5 u ∧ lowest C l ≤ spN u
  | 6, u, l => DescK C T 6 u ∧ lowest C l ≤ spN u + 4096
  | 7, u, l => DescK C T 7 u ∧ lowest C l ≤ spN u
  | 8, u, l => DescK C T 8 u ∧ lowest C l ≤ spN u
  | 10, u, l => DescK C T 10 u ∧ lowest C l ≤ spN u
  | 11, u, l => DescK C T 11 u ∧ lowest C l ≤ spN u
  | 12, u, l => DescK C T 12 u ∧ lowest C l ≤ spN u + 4096 ∧ spN u < C
  | 14, u, l => spN u = T ∧ lowest C l ≤ T
  | _, _, _ => False

/-- The descent's run state: its touches keep the stride from `C` and stay in `[T, C)`, and the
state is at an index of the table. -/
def DescI (lbl : String) [Layout (dynDescent lbl)] (C T : Nat) (log : List Nat)
    (st : MachineState) : Prop :=
  Stride 4096 C log ∧ (∀ a ∈ log, T ≤ a ∧ a < C) ∧
    ∃ j, st.pc = (dynDescent lbl).toExecutable.addrOf j ∧ DescT C T j st.data log

section Descent

variable {lbl : String} [l : WellFormedLayout (dynDescent lbl)] {C T : Nat}

/-- The descent's executable, linked against its own resolver. -/
abbrev descExe (lbl : String) [Layout (dynDescent lbl)] : Executable :=
  Executable.withResolver (dynDescent lbl).toExecutable
    (Executable.resolver (dynDescent lbl).toExecutable)

/-- The own resolver of the descent. -/
abbrev descR (lbl : String) [Layout (dynDescent lbl)] : SymbolResolver :=
  Executable.resolver (dynDescent lbl).toExecutable

/-- **`DescK` at a determined step's target**, from `step1_descK`, along a raw path. -/
private theorem descK_next (hT : T ≤ C) (hC : C < 2 ^ 64) {j j' j'' : Nat} {i i'' : Instr}
    {u u' : MachineData} {ns : List Node} {st' : MachineState}
    (hd : (dynDescent lbl)[j]? = some (.instr i)) (hK : DescK C T j u)
    (hs : StepToAt (descR lbl) (dynDescent lbl) j j' u u')
    (hp : Path (effA (descExe lbl) ⟨u, (dynDescent lbl).toExecutable.addrOf j⟩) ns (.next st'))
    (hd'' : (dynDescent lbl)[j'']? = some (.instr i''))
    (he : (dynDescent lbl).toExecutable.addrOf j' = (dynDescent lbl).toExecutable.addrOf j'') :
    DescK C T j'' u' := by
  have h1 := step1_descK hT hC hd (size_pos_of_instr hd) (AtIdx.of_instr hd hK) hs
  have h2 := VerifiedAsm.step_next (M := machine) h1 hp.resolvesTo
  rw [next_of_stepToAt hs hp] at h2
  exact h2 j'' _ hd'' (size_pos_of_instr hd'') he

/-- **Each step of the descent keeps the table**, and its touches keep the stride from the
lowest so far and stay in `[T, C)`. -/
theorem descT_step (hT : T ≤ C) (hC : C < 2 ^ 64) {j : Nat} {u : MachineData} {log : List Nat}
    (hJ : DescT C T j u log) (hj : j ≠ 14) {ns : List Node} {st' : MachineState}
    (hp : Path (effA (descExe lbl) ⟨u, (dynDescent lbl).toExecutable.addrOf j⟩) ns (.next st')) :
    (Stride 4096 (lowest C log) (touched ns) ∧ ∀ a ∈ touched ns, T ≤ a ∧ a < C) ∧
      ∃ j', st'.pc = (dynDescent lbl).toExecutable.addrOf j' ∧
        DescT C T j' st'.data (log ++ touched ns) := by
  have hdiv := Nat.div_add_mod (C - T) 4096
  have hsp := u.regs.SP.toBitVec.isLt
  have hz : ∀ r : XReg, u.regs.getXReg r = 0 ↔ (u.regs.getXReg r).toBitVec.toNat = 0 :=
    fun r => ⟨fun h => by rw [h]; rfl, fun h => UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)⟩
  have hl : ∀ {m : Nat} {lb : Kraken.Label}, (dynDescent lbl)[m]? = some (.label lb) →
      (dynDescent lbl).toExecutable.addrOf m = (dynDescent lbl).toExecutable.addrOf (m + 1) :=
    fun hm => (addrOf_label_succ hm).symm
  -- a step that touches nothing, to `j'` with the state `u'`
  have free : ∀ {i : Instr} {j' : Nat} {u' : MachineData},
      (dynDescent lbl)[j]? = some (.instr i) → touchFree i.operation = true →
      StepToAt (descR lbl) (dynDescent lbl) j j' u u' → ∀ j₀, (dynDescent lbl).toExecutable.addrOf
          j' = (dynDescent lbl).toExecutable.addrOf j₀ →
        DescT C T j₀ u' log →
        (Stride 4096 (lowest C log) (touched ns) ∧ ∀ a ∈ touched ns, T ≤ a ∧ a < C) ∧
          ∃ j', st'.pc = (dynDescent lbl).toExecutable.addrOf j' ∧
            DescT C T j' st'.data (log ++ touched ns) := by
    intro i j' u' hd hf hs j₀ he hT'
    have h0 := touched_free hd hf hp
    rw [h0, List.append_nil, next_of_stepToAt hs hp]
    exact ⟨⟨trivial, by simp⟩, j₀, he, hT'⟩
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · -- `sub x17, sp, x16, uxtx`
    obtain ⟨hK, rfl⟩ := hJ
    have hs := subUxtx_step (R := descR lbl) (p := dynDescent lbl) (s := u) (k := 0) (d := xs .X17)
        (src := spReg)
      (m := .X16) rfl
    exact free rfl rfl hs 1 rfl
      ⟨descK_next hT hC rfl hK hs hp rfl rfl, rfl⟩
  · -- `lsr x16, x17, #12`
    obtain ⟨hK, rfl⟩ := hJ
    have hs := lsr12_step (R := descR lbl) (p := dynDescent lbl) (s := u) (k := 1) (d := .X16)
        (n := .X17) rfl
    exact free rfl rfl hs 2 rfl
      ⟨descK_next hT hC rfl hK hs hp rfl rfl, rfl⟩
  · -- `and x17, x17, #4095`
    obtain ⟨hK, rfl⟩ := hJ
    have hs := andImm_step (R := descR lbl) (p := dynDescent lbl) (s := u) (k := 2) (d := .X17)
        (n := .X17) rfl
    exact free rfl rfl hs 3 rfl
      ⟨descK_next hT hC rfl hK hs hp rfl rfl, rfl⟩
  · -- `cbz x16, rest`
    obtain ⟨hK, rfl⟩ := hJ
    have hK' := hK
    simp only [DescK] at hK'
    by_cases h0 : u.regs.getXReg .X16 = 0
    · have hs := cbz_taken_step (R := descR lbl) (p := dynDescent lbl) (s := u) (k := 3) (j := 9)
        rfl rfl h0
      exact free rfl rfl hs 10 (hl rfl)
        ⟨descK_next hT hC rfl hK hs hp rfl (hl rfl), by simp only [spN, lowest_nil]; omega⟩
    · have hs := cbz_not_step (R := descR lbl) (p := dynDescent lbl) (s := u) (k := 3) rfl h0
      exact free rfl rfl hs 5 (hl rfl)
        ⟨descK_next hT hC rfl hK hs hp rfl (hl rfl), by simp only [spN, lowest_nil]; omega⟩
  · exact hJ.elim
  · -- `sub sp, sp, #1, lsl #12`
    obtain ⟨hK, hlo⟩ := hJ
    have hK' := hK
    simp only [DescK] at hK'
    have hs := subImm_step (R := descR lbl) (p := dynDescent lbl) (s := u) (k := 5) (d := spReg)
        (src := spReg)
      (n := 1) (hi := true) (by decide) rfl
    refine free rfl rfl hs 6 rfl
      ⟨descK_next hT hC rfl hK hs hp rfl rfl, ?_⟩
    simp only [spN, spReg, setRegOrSp_low_sp, getRegOrSp_low_sp, BitVec.setWidth_eq, ↓reduceIte,
      BitVec.toNat_sub, BitVec.toNat_ofNat] at hlo ⊢
    omega
  · -- the loop's probe
    obtain ⟨hK, hlo⟩ := hJ
    have hK' := hK
    simp only [DescK] at hK'
    obtain ⟨h1, rfl⟩ := touched_probe (p := dynDescent lbl) (k := 6) rfl hp
    rw [h1]
    refine ⟨⟨⟨hlo, trivial⟩, ?_⟩, 7, rfl, hK, ?_⟩
    · simp only [List.mem_singleton]
      rintro a rfl
      have := DescK.sp hT hK (by simp)
      constructor <;> omega
    · rw [lowest_append]
      simp only [lowest_cons, lowest_nil]
      exact Nat.min_le_right _ _
  · -- `sub x16, x16, #1`
    obtain ⟨hK, hlo⟩ := hJ
    have hs := subImm_step (R := descR lbl) (p := dynDescent lbl) (s := u) (k := 7) (d := xs .X16)
        (src := xs .X16)
      (n := 1) (hi := false) (by decide) rfl
    refine free rfl rfl hs 8 rfl
      ⟨descK_next hT hC rfl hK hs hp rfl rfl, ?_⟩
    simpa [spN, xs, setRegOrSp_low_reg] using hlo
  · -- `cbnz x16, loop`
    obtain ⟨hK, hlo⟩ := hJ
    by_cases h0 : u.regs.getXReg .X16 = 0
    · have hs := cbnz_not_step (R := descR lbl) (p := dynDescent lbl) (s := u) (k := 8) rfl h0
      exact free rfl rfl hs 10 (hl rfl)
        ⟨descK_next hT hC rfl hK hs hp rfl (hl rfl), hlo⟩
    · have hs := cbnz_taken_step (R := descR lbl) (p := dynDescent lbl) (s := u) (k := 8) (j := 4)
        rfl rfl h0
      exact free rfl rfl hs 5 (hl rfl)
        ⟨descK_next hT hC rfl hK hs hp rfl (hl rfl), hlo⟩
  · exact hJ.elim
  · -- `cbz x17, done`
    obtain ⟨hK, hlo⟩ := hJ
    have hK' := hK
    simp only [DescK] at hK'
    by_cases h0 : u.regs.getXReg .X17 = 0
    · have hs := cbz_taken_step (R := descR lbl) (p := dynDescent lbl) (s := u) (k := 10) (j := 13)
        rfl rfl h0
      have := (hz _).mp h0
      have hT' : spN u = T := by simp only [spN]; omega
      refine free rfl rfl hs 14 (hl rfl) ⟨hT', ?_⟩
      omega
    · have hs := cbz_not_step (R := descR lbl) (p := dynDescent lbl) (s := u) (k := 10) rfl h0
      exact free rfl rfl hs 11 rfl
        ⟨descK_next hT hC rfl hK hs hp rfl rfl, hlo⟩
  · -- `sub sp, sp, x17, uxtx`
    obtain ⟨hK, hlo⟩ := hJ
    have hK' := hK
    simp only [DescK] at hK'
    have hs := subUxtx_step (R := descR lbl) (p := dynDescent lbl) (s := u) (k := 11) (d := spReg)
        (src := spReg)
      (m := .X17) rfl
    refine free rfl rfl hs 12 rfl
      ⟨descK_next hT hC rfl hK hs hp rfl rfl, ?_⟩
    simp only [spN, spReg, setRegOrSp_low_sp, getRegOrSp_low_sp, BitVec.setWidth_eq,
      BitVec.toNat_sub] at hlo ⊢
    have := (u.regs.getXReg .X17).toBitVec.isLt
    constructor <;> omega
  · -- the last probe
    obtain ⟨hK, hlo, hTC⟩ := hJ
    simp only [DescK] at hK
    obtain ⟨h1, rfl⟩ := touched_probe (p := dynDescent lbl) (k := 12) rfl hp
    rw [h1]
    refine ⟨⟨⟨hlo, trivial⟩, ?_⟩, 14, hl rfl, ?_⟩
    · simp only [List.mem_singleton]
      rintro a rfl
      simp only [spN] at hTC
      constructor <;> omega
    · refine ⟨hK, ?_⟩
      rw [lowest_append]
      simp only [lowest_cons, lowest_nil] at hK ⊢
      omega
  · exact hJ.elim
  · exact absurd rfl hj
  · exact hJ.elim

/-- **What a dynamic allocation's descent touches** (milestone 21, step 21.6), from `sp = C`
with `x16 = T ≤ C`: along every raw prefix of its run, the touches are in `[T, C)`, each at most
a page below the lowest so far from `C`, and at the end `sp = T` with the lowest touch at most
`T`, so `sp` is at or below a touched address (`callGuard_dynAlloc` at the calls after it). -/
theorem dynAlloc_touches (hT : T ≤ C) (hC : C < 2 ^ 64) {u : MachineData} (h0 : DescK C T 0 u)
    {log : List Nat} {st : MachineState}
    (hr : ReachT machine (descExe lbl)
      (fun st => st.pc = (dynDescent lbl).toExecutable.addrOf (dynDescent lbl).length)
      ⟨u, (dynDescent lbl).toExecutable.addrOf 0⟩ log st) :
    Stride 4096 C log ∧ (∀ a ∈ log, T ≤ a ∧ a < C) ∧
      (st.pc = (dynDescent lbl).toExecutable.addrOf (dynDescent lbl).length →
        spN st.data = T ∧ lowest C log ≤ T) := by
  have hI : DescI lbl C T log st := by
    refine ReachT.induct (I := DescI lbl C T) ⟨trivial, by simp, 0, rfl, h0, rfl⟩ ?_ hr
    rintro log ⟨x, pc⟩ ns st' ⟨hS, hB, j, hpc, hJ⟩ hns hp
    simp only at hpc
    subst hpc
    have hj : j ≠ 14 := by rintro rfl; exact hns rfl
    obtain ⟨⟨hS', hB'⟩, j', hpc', hJ'⟩ := descT_step hT hC hJ hj hp
    refine ⟨Stride.append hS hS', fun a ha => ?_, j', hpc', hJ'⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact hB a ha
    · exact hB' a ha
  obtain ⟨hS, hB, j, hpc, hJ⟩ := hI
  refine ⟨hS, hB, fun hend => ?_⟩
  have hne : ∀ {i : Instr}, (dynDescent lbl)[j]? = some (.instr i) → False := fun hd =>
    addrOf_ne_end hd (size_pos_of_instr hd) (hpc.symm.trans hend)
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    first | exact hJ.elim | exact (hne rfl).elim | exact hJ

end Descent

/-! ## The checks and the result -/

/-- **An allocation's checks touch nothing**: they are register-only, and the trap. -/
theorem dynCheck_touchFree (size : DynSize) (kk O : Nat) (lbl : String) :
    touchFreeB (dynCheck size kk O lbl) = true := by
  have hp : touchFreeB size.prep = true := by
    cases size with
    | reg r => rfl
    | imm n => exact touchFreeB_movInto _ _
  have ho : touchFreeB (subsOut O) = true := by
    unfold subsOut; split
    · rfl
    · exact touchFreeB_append (touchFreeB_movInto _ _) rfl
  unfold dynCheck
  refine touchFreeB_append (touchFreeB_append (touchFreeB_append hp rfl) ho) rfl

/-- **An allocation's result touches nothing.** -/
theorem dynResult_touchFree (O : Nat) (dst : XReg) : touchFreeB (dynResult O dst) = true := by
  unfold dynResult; split
  · rfl
  · exact touchFreeB_append (touchFreeB_movInto _ _) rfl

end AArch64Asm.Frame
