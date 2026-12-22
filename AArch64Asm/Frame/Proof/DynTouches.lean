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
raw paths of its descent (`dynDescent`) wherever it sits in a function's code (`Sub`, placed at
index `i` of `W`), from `sp = C` with `x16 = T` (`DescK C T 0`):

* `dynAlloc_touches`: every prefix of the descent's run from its start touches only `[T, C)`,
  each touch at most a page below the lowest so far from `C` (`Stride 4096 C`), and at its end
  `sp = T` with the lowest touch at most `T`: the allocation's final probe, or for a distance
  that is a whole number of pages the loop's last probe, or for a zero distance no touch at all.
* `dynAlloc_attempts`: the same bounds for a logged prefix plus one attempted step
  (`VerifiedAsm.Writes.ReachA`), so the probe that faults on the guard page is covered too.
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

/-- A register-only instruction's step touches nothing, along every resolution. -/
theorem touched_free {i : Instr} (hd : p[k]? = some (.instr i)) (hf : touchFree i.operation = true)
    {o : Outcome MachineData}
    (hp : Path (effA (Executable.withResolver p.toExecutable R) ⟨u, p.toExecutable.addrOf k⟩) ns
      o) : touched ns = [] :=
  touchFree_nil hf (path_at hd (size_pos_of_instr hd) hp)

/-- A step of register-only code touches nothing, along every resolution. -/
theorem touched_freeB (hc : touchFreeB p = true) {d : Directive} (hd : p[k]? = some d)
    (hpos : 0 < l.size k) {o : Outcome MachineData}
    (hp : Path (effA (Executable.withResolver p.toExecutable R) ⟨u, p.toExecutable.addrOf k⟩) ns
      o) : touched ns = [] :=
  List.prefix_nil.mp
    ((touchFreeD_touches (List.all_eq_true.mp hc d (List.mem_of_getElem? hd))).prefix
    (path_at hd hpos hp))

/-- The probe's step touches `sp`, and changes nothing. -/
theorem touched_probe (hd : p[k]? = some probeInstr)
    (hp : Path (effA (Executable.withResolver p.toExecutable R) ⟨u, p.toExecutable.addrOf k⟩) ns
      (.next st')) :
    touched ns = [u.regs.SP.toBitVec.toNat] ∧ st' = ⟨u, p.toExecutable.addrOf (k + 1)⟩ := by
  have h := path_at hd (size_pos_of_instr hd) hp
  exact ⟨probe_touches.next h, probe_next_eq h⟩

/-- **The probe's attempt touches at most `sp`**: a rejected probe (of an unmapped page) has
touched `sp`, or nothing (an unaligned `sp`). -/
theorem touched_probe_any (hd : p[k]? = some probeInstr) {o : Outcome MachineData}
    (hp : Path (effA (Executable.withResolver p.toExecutable R) ⟨u, p.toExecutable.addrOf k⟩) ns
      o) :
    touched ns <+: [u.regs.SP.toBitVec.toNat] :=
  probe_touches.prefix (path_at hd (size_pos_of_instr hd) hp)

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

/-- **Each attempted step of the descent keeps the stride and the range**, a rejected one (a
probe of an unmapped page) included: its touches are a prefix of the completed step's. -/
theorem descT_attempt (hT : T ≤ C) {j : Nat} {u : MachineData} {log : List Nat}
    (hJ : DescT C T j u log) (hj : j ≠ 14) {ns : List Node} {o : Outcome MachineData}
    (hp : Path (effA (descExe lbl) ⟨u, (dynDescent lbl).toExecutable.addrOf j⟩) ns o) :
    Stride 4096 (lowest C log) (touched ns) ∧ ∀ a ∈ touched ns, T ≤ a ∧ a < C := by
  have hsp := u.regs.SP.toBitVec.isLt
  have hdiv := Nat.div_add_mod (C - T) 4096
  -- a probe at `sp` within `[T, C)`, `sp` at most a page below the lowest so far
  have probe : ∀ {k : Nat}, (dynDescent lbl)[k]? = some probeInstr → k = j →
      lowest C log ≤ spN u + 4096 → T ≤ spN u → spN u < C →
      Stride 4096 (lowest C log) (touched ns) ∧ ∀ a ∈ touched ns, T ≤ a ∧ a < C := by
    rintro k hk rfl hlo h1 h2
    rcases List.prefix_cons_iff.mp (touched_probe_any hk hp) with h | ⟨_, he, h⟩
    · rw [h]; exact ⟨trivial, by simp⟩
    · rw [he, List.prefix_nil.mp h]
      refine ⟨⟨hlo, trivial⟩, ?_⟩
      simp only [List.mem_singleton]
      rintro a rfl
      exact ⟨h1, h2⟩
  have free : ∀ {i : Instr}, (dynDescent lbl)[j]? = some (.instr i) → touchFree i.operation = true →
      Stride 4096 (lowest C log) (touched ns) ∧ ∀ a ∈ touched ns, T ≤ a ∧ a < C := by
    intro i hd hf
    rw [touched_free hd hf hp]
    exact ⟨trivial, by simp⟩
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · exact free rfl rfl
  · exact free rfl rfl
  · exact free rfl rfl
  · exact free rfl rfl
  · exact hJ.elim
  · exact free rfl rfl
  · obtain ⟨hK, hlo⟩ := hJ
    have := DescK.sp hT hK (by simp)
    simp only [DescK] at hK
    unfold spN at *
    exact probe rfl rfl (by omega) (by omega) (by omega)
  · exact free rfl rfl
  · exact free rfl rfl
  · exact hJ.elim
  · exact free rfl rfl
  · exact free rfl rfl
  · obtain ⟨hK, hlo, hTC⟩ := hJ
    simp only [DescK] at hK
    exact probe rfl rfl hlo (by simp only [spN] at hK ⊢; omega) hTC
  · exact hJ.elim
  · exact absurd rfl hj
  · exact hJ.elim

end Descent

/-! ## The descent in a unit -/

section Embedded

variable {lbl : String} {W : Code} [lW : WellFormedLayout W]
  [lp : WellFormedLayout (dynDescent lbl)] {i : Nat} {C T : Nat}

/-- **The descent's step in the unit is its own**: at an instruction of the descent placed in
`W` at index `i` (`Sub`), linked against any resolver, the step is the descent's, in its own
executable (L1, label-closed; L4, resolver-free). -/
theorem eff_descent (hsub : Sub (dynDescent lbl) W i) (Rs : SymbolResolver) {j : Nat}
    {ins : Instr} (hd : (dynDescent lbl)[j]? = some (.instr ins)) (u : MachineData) :
    effA (Executable.withResolver W.toExecutable Rs) ⟨u, W.toExecutable.addrOf (i + j)⟩ =
      effA (descExe lbl) ⟨u, (dynDescent lbl).toExecutable.addrOf j⟩ := by
  have hj : j ≤ (dynDescent lbl).length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hd).1
  rw [← hsub.addr j hj]
  have hpos := size_pos_of_instr hd
  have hin : Kraken.Program.ContainsAddr (dynDescent lbl)
      ((dynDescent lbl).toExecutable.addrOf j) := by
    obtain ⟨pre, hpre, -⟩ := Kraken.Program.directivesAtAddress_addrOf (dynDescent lbl) hd hpos
    exact Kraken.Program.containsAddr_of_mem_directivesAtAddress (dynDescent lbl)
      (c := { directive := .instr ins, size := lp.size j }) (by rw [hpre]; simp) hpos
  have hfree : ResolverFree machine (dynDescent lbl) :=
    resolverFree_of_resolverFreeB (dynAlloc_pieces (.imm 0) 0 0 lbl .X0).2.2.2.2.1
  have hcl : machine.Closed (dynDescent lbl) := dynDescent_closed lbl
  have h1 := eff_of_sub (M := machine) Rs hsub hcl
    (st := ⟨u, (dynDescent lbl).toExecutable.addrOf j⟩) hin
  have h2 := EffectMachine.eff_withResolver_of_free (M := machine) Rs _ hfree
  have h3 := EffectMachine.eff_withResolver_of_free (M := machine)
    (Executable.resolver (dynDescent lbl).toExecutable) _ hfree
  unfold effA descExe
  exact h1.trans ((congrFun h2 _).trans (congrFun h3 _).symm)

/-- The descent's run state in the unit: the stride and the range from `C`, and the table
(`DescT`) at the descent's index, placed at `i`. -/
def DescW (W : Code) [Layout W] (i C T : Nat) (log : List Nat)
    (st : MachineState) : Prop :=
  Stride 4096 C log ∧ (∀ a ∈ log, T ≤ a ∧ a < C) ∧
    ∃ j, st.pc = W.toExecutable.addrOf (i + j) ∧ DescT C T j st.data log

omit lW lp in
/-- The table's indices short of the end are instructions. -/
theorem descT_instr {j : Nat} {u : MachineData} {log : List Nat} (hJ : DescT C T j u log)
    (hj : j ≠ 14) : ∃ ins, (dynDescent lbl)[j]? = some (.instr ins) := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    first | exact ⟨_, rfl⟩ | exact hJ.elim | exact absurd rfl hj

/-- **The descent's prefixes in the unit keep the table.** -/
theorem descW_reach (hsub : Sub (dynDescent lbl) W i) (Rs : SymbolResolver) (hT : T ≤ C)
    (hC : C < 2 ^ 64) {u : MachineData} (h0 : DescK C T 0 u) {log : List Nat} {st : MachineState}
    (hr : ReachT machine (Executable.withResolver W.toExecutable Rs)
      (fun st => st.pc = W.toExecutable.addrOf (i + (dynDescent lbl).length))
      ⟨u, W.toExecutable.addrOf i⟩ log st) : DescW W i C T log st := by
  refine ReachT.induct (I := DescW W i C T) ⟨trivial, by simp, 0, rfl, h0, rfl⟩ ?_ hr
  rintro log ⟨x, pc⟩ ns st' ⟨hS, hB, j, hpc, hJ⟩ hns hp
  simp only at hpc
  subst hpc
  have hj : j ≠ 14 := by rintro rfl; exact hns rfl
  obtain ⟨ins, hd⟩ := descT_instr (lbl := lbl) hJ hj
  have he := eff_descent hsub Rs hd x
  unfold effA at he
  rw [he] at hp
  obtain ⟨⟨hS', hB'⟩, j', hpc', hJ'⟩ := descT_step hT hC hJ hj hp
  have hj' : ∃ d, (dynDescent lbl)[j']? = some d ∨ j' = 14 := by
    rcases j' with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j' <;>
      first | exact ⟨_, .inl rfl⟩ | exact ⟨.label "", .inr rfl⟩ | exact hJ'.elim
  have hle : j' ≤ (dynDescent lbl).length := by
    obtain ⟨d, hd' | rfl⟩ := hj'
    · exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp hd').1
    · exact Nat.le_of_eq rfl
  refine ⟨Stride.append hS hS', fun a ha => ?_, j', by rw [hpc', hsub.addr j' hle], hJ'⟩
  rcases List.mem_append.mp ha with ha | ha
  · exact hB a ha
  · exact hB' a ha

/-- **What a dynamic allocation's descent touches** (milestone 21, step 21.6), as it runs in a
unit `W` (at index `i`, `Sub`, linked against any resolver), from `sp = C` with `x16 = T ≤ C`
(`DescK C T 0`): along every raw prefix of its run, the touches are in `[T, C)`, each at most a
page below the lowest so far from `C`, and at the end `sp = T` with the lowest touch, seeded
by `C`, at most `T` (`callerGuard_dynAlloc` at the calls after it). That is a touched address
only when the descent moved `sp`: for `T < C` some touch is at or below `T`; for `T = C` both
`cbz`s skip the probes and the log is empty, the minimum being the seed `C = T`. -/
theorem dynAlloc_touches (hsub : Sub (dynDescent lbl) W i) (Rs : SymbolResolver) (hT : T ≤ C)
    (hC : C < 2 ^ 64) {u : MachineData} (h0 : DescK C T 0 u) {log : List Nat} {st : MachineState}
    (hr : ReachT machine (Executable.withResolver W.toExecutable Rs)
      (fun st => st.pc = W.toExecutable.addrOf (i + (dynDescent lbl).length))
      ⟨u, W.toExecutable.addrOf i⟩ log st) :
    Stride 4096 C log ∧ (∀ a ∈ log, T ≤ a ∧ a < C) ∧
      (st.pc = W.toExecutable.addrOf (i + (dynDescent lbl).length) →
        spN st.data = T ∧ lowest C log ≤ T ∧ (T < C → ∃ a ∈ log, a ≤ T)) := by
  obtain ⟨hS, hB, j, hpc, hJ⟩ := descW_reach hsub Rs hT hC h0 hr
  refine ⟨hS, hB, fun hend => ?_⟩
  by_cases hj : j = 14
  · subst hj
    refine ⟨hJ.1, hJ.2, fun hlt => ?_⟩
    rcases lowest_eq_or_mem C log with h | h
    · have := hJ.2; omega
    · exact ⟨_, h, hJ.2⟩
  · obtain ⟨ins, hd⟩ := descT_instr (lbl := lbl) hJ hj
    have hlt : j < (dynDescent lbl).length := (List.getElem?_eq_some_iff.mp hd).1
    have hWd : W[i + j]? = some (.instr ins) := (hsub.get j hlt).trans hd
    exact absurd (hend.symm.trans hpc) (addrOf_ne_of_lt hWd (size_pos_of_instr hWd) (by omega))

/-- **What a dynamic allocation's descent attempts**: `dynAlloc_touches`' stride and range over
every attempted prefix (`ReachA`), whose last step may be rejected: a probe that faults (on the
guard page) has touched its address, within the bounds. -/
theorem dynAlloc_attempts (hsub : Sub (dynDescent lbl) W i) (Rs : SymbolResolver) (hT : T ≤ C)
    (hC : C < 2 ^ 64) {u : MachineData} (h0 : DescK C T 0 u) {log : List Nat}
    (hr : ReachA machine (Executable.withResolver W.toExecutable Rs)
      (fun st => st.pc = W.toExecutable.addrOf (i + (dynDescent lbl).length))
      ⟨u, W.toExecutable.addrOf i⟩ log) :
    Stride 4096 C log ∧ ∀ a ∈ log, T ≤ a ∧ a < C := by
  cases hr with
  | @mk log₀ st ns o hr hns hp =>
  obtain ⟨hS, hB, j, hpc, hJ⟩ := descW_reach hsub Rs hT hC h0 hr
  obtain ⟨x, pc⟩ := st
  simp only at hpc
  subst hpc
  have hj : j ≠ 14 := by rintro rfl; exact hns rfl
  obtain ⟨ins, hd⟩ := descT_instr (lbl := lbl) hJ hj
  have he := eff_descent hsub Rs hd x
  unfold effA at he
  rw [he] at hp
  obtain ⟨hS', hB'⟩ := descT_attempt hT hJ hj hp
  refine ⟨Stride.append hS hS', fun a ha => ?_⟩
  rcases List.mem_append.mp ha with ha | ha
  · exact hB a ha
  · exact hB' a ha

end Embedded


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
