/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Peephole.Refines

/-!
# Peephole: the simulation

`Peephole.refines` starts both programs in the same state and needs every run of the original
to reach a stop. `Peephole.simulation` needs neither: it is a step of a backward simulation.

* **The relation** `Related j s u`: the original at the start of its block `j` in state `s`,
  the output at the start of its block `j` in state `u`, and `AgreeD (L j) s u`: the states agree
  on every register and on the flags live there; *their memories are arbitrary* (each run keeps
  its own: the pass's windows and the directives between stops neither read nor write memory).
  So the two runs may start with different return addresses (each layout's own) on the stack, or
  anything else different in memory.
* **The step**: from related states, every run of the output reaches (`Eventually`, so it
  cannot run forever) the start of a block `j'` in a state `u'` for which the original has a run
  (`Reach`, a sequence of Kraken steps, each to a state all of whose properties hold of every
  successor of that step) to the start of block `j'` in a state `s'`, and either `j'` is an exit
  (a stop of positive size, or the end) and the states agree there on the flags observed there,
  or the original's run takes at least one step and the states are related again. Neither run
  changes its memory on the way.

Iterating the step relates every run of the output to a run of the original up to the next
exit: an output run that never reaches an exit is matched by an original run that never does
either (each step of the simulation takes the original at least one step), and an output run
that reaches an exit is matched by an original run that reaches the same exit, in a state that
agrees on everything observed there. Nothing is assumed about the original's runs terminating.

What this does not cover is stated in `docs/ASM.md` ("The peephole pass"): code addresses held in
registers (the registers must be equal), and executing the stops themselves (`call`, `ret`, memory
accesses), so the statement is about the runs between stops.
-/

@[expose] public section

namespace LeanX86Asm.Peephole

open Kraken (Layout WellFormedLayout Labels label!)

local notation "⟪" p ", " k "⟫" => Kraken.Executable.addrOf (Kraken.Program.toExecutable p) k

/-! ## Runs of the original -/

/-- **A possible step** of a program to the next stop: from `st` it executes a directive of
positive size that is not a stop (`S`), the step does not fault (every one of its branches has a
successor: `step1 e st (fun _ => True)`), and `st'` has every property all the successors of that
step have. -/
def PStep (S : Directive → Bool) (e : Executable) (st st' : MachineState) : Prop :=
  (∃ c ∈ Kraken.Executable.directivesAtAddress e st.pc, 0 < c.size ∧ S c.directive = false) ∧
    step1 e st (fun _ => True) ∧ ∀ P, step1 e st P → P st'

/-- `Reach S e n st st'`: a run of `n` possible steps from `st` to `st'`. -/
inductive Reach (S : Directive → Bool) (e : Executable) : Nat → MachineState → MachineState → Prop
  | refl (st : MachineState) : Reach S e 0 st st
  | step {n : Nat} {st mid st' : MachineState} :
      PStep S e st mid → Reach S e n mid st' → Reach S e (n + 1) st st'

theorem Reach.trans {S : Directive → Bool} {e : Executable} {n m : Nat}
    {a b c : MachineState} (h : Reach S e n a b) (h' : Reach S e m b c) : Reach S e (n + m) a c := by
  induction h with
  | refl => simpa using h'
  | step hs _ ih => rw [Nat.add_right_comm]; exact .step hs (ih h')

theorem Reach.one {S : Directive → Bool} {e : Executable} {a b : MachineState}
    (h : PStep S e a b) : Reach S e 1 a b := .step h (.refl b)

/-- A step of a kind that may be in a window never faults. -/
theorem stepAt_true {p : _root_.Program} [Layout p] (k : Nat) (K : Kind) (hK : K.inWindow = true)
    (s : MachineData) : StepAt p k K.toDirective s (fun _ => True) := by
  cases K with
  | run i => exact (stepAt_run _ _ _ _).mpr fun _ => trivial
  | jcc cc l => exact (stepAt_jcc _ _ _ _ _).mpr (by split <;> trivial)
  | jmp l => exact (stepAt_jmp _ _ _ _).mpr trivial
  | label l => simp [Kind.inWindow] at hK
  | stop => simp [Kind.inWindow] at hK

/-- A possible step at the directive `k`. -/
theorem pstep_intro {p : _root_.Program} [l : WellFormedLayout p] {k : Nat} {d : Directive}
    (hd : p[k]? = some d) (hz : 0 < l.size k) (hS : isStop p d = false) {s : MachineData}
    (hok : StepAt p k d s (fun _ => True))
    {st' : MachineState} (h : ∀ P, StepAt p k d s P → P st') :
    PStep (isStop p) (Kraken.Program.toExecutable p) ⟨s, ⟪p, k⟫⟩ st' := by
  refine ⟨?_, (step1_iff hd hz s _).mpr hok, fun P hP => h P ((step1_iff hd hz s P).mp hP)⟩
  obtain ⟨pre, hpre, -⟩ := Kraken.Program.directivesAtAddress_addrOf p hd hz
  exact ⟨_, hpre ▸ List.mem_append_right _ List.mem_cons_self, hz, hS⟩

/-! ## Memory -/

/-- **Agreement but for memory**: `s` and `t` agree on everything except memory and the flags
outside `L`. -/
def AgreeD (L : Flags) (s t : MachineData) : Prop := Agree L { s with dmem := t.dmem } t

theorem AgreeD.mono {L L' : Flags} (hs : L'.sub L = true) {s t : MachineData}
    (h : AgreeD L s t) : AgreeD L' s t := Agree.mono hs h

theorem RInstr.run_dmem (i : RInstr) (s : MachineData) (m : DataMem) (x : StatusFlags) :
    i.run { s with dmem := m } x = { i.run s x with dmem := m } := by
  cases i with
  | alu op w d src => cases op <;> simp [RInstr.run, MachineData.setReg, Src.val]
  | shl w d n => simp only [RInstr.run]; split <;> simp [MachineData.setReg]
  | lea w d b i k => simp [RInstr.run, MachineData.setReg, leaValue]
  | _ => simp [RInstr.run, MachineData.setReg, Src.val]

theorem RInstr.dmem_run (i : RInstr) (s : MachineData) (x : StatusFlags) :
    (i.run s x).dmem = s.dmem := by
  cases i with
  | alu op w d src => cases op <;> simp [RInstr.run, MachineData.setReg]
  | shl w d n => simp only [RInstr.run]; split <;> simp [MachineData.setReg]
  | _ => simp [RInstr.run, MachineData.setReg]

theorem Win.dmem {ks : List Kind} {s : MachineData} {e : Exit} {t : MachineData}
    (h : Win ks s e t) : t.dmem = s.dmem := by
  induction h with
  | nil => rfl
  | run x _ ih => rw [ih, RInstr.dmem_run]
  | jccTaken => rfl
  | jccFall _ _ ih => exact ih
  | jmp => rfl

theorem Win.with_dmem {ks : List Kind} {s : MachineData} {e : Exit} {t : MachineData}
    (h : Win ks s e t) (m : DataMem) : Win ks { s with dmem := m } e { t with dmem := m } := by
  induction h with
  | nil => exact .nil _
  | run x _ ih => exact .run x (by rw [RInstr.run_dmem]; exact ih)
  | jccTaken hc => exact .jccTaken hc
  | jccFall hc _ ih => exact .jccFall hc ih
  | jmp => exact .jmp

theorem with_dmem_self (s : MachineData) : { s with dmem := s.dmem } = s := rfl

theorem with_dmem_dmem (s : MachineData) (a b : DataMem) :
    { { s with dmem := a } with dmem := b } = { s with dmem := b } := rfl

/-! ## The simulation -/

section Simulation

variable {cfg : Config} {p : _root_.Program} {pl : Plan} [lp : WellFormedLayout p]
  [lq : WellFormedLayout pl.output]

/-- **A window of the original runs**: a run of the rest of a window (from its directive `d`)
is a run of the original program, of at least one step, to where the window is left. -/
theorem win_reach (hv : pl.Valid cfg p) {j : Nat} (hj : j < pl.blocks.length)
    {old new : List Kind} (hb : pl.blocks[j] = .rw old new) :
    ∀ (r d : Nat), old.length - d = r → d < old.length → ∀ s e t, Win (old.drop d) s e t →
      ∃ n, 0 < n ∧ Reach (isStop p) (Kraken.Program.toExecutable p) n ⟨s, ⟪p, oStart pl.blocks j + d⟫⟩
        ⟨t, ⟪p, exitPos (oStart pl.blocks j) old.length (pl.idx p.length) e⟫⟩
  | 0, d, hr, hd, _, _, _, _ => by omega
  | r + 1, d, hr, hdd, s, e, t, hw => by
    have hc := hv.rw j hj old new hb
    have hd := hv.rw_get hj hb hdd
    have hz := size_window hv hj hb hdd
    have hkind := hc.oldKind _ (List.getElem_mem hdd)
    have hwin := hc.oldWin _ (List.getElem_mem hdd)
    have hlive := live_at hv hd
    have hS : isStop p old[d].toDirective = false := by
      simp only [isStop, hkind, beq_eq_false_iff_ne, ne_eq]
      rintro h; rw [h] at hwin; simp [Kind.inWindow] at hwin
    -- the rest of the window after this directive
    have next : ∀ s', Win (old.drop (d + 1)) s' e t →
        PStep (isStop p) (Kraken.Program.toExecutable p) ⟨s, ⟪p, oStart pl.blocks j + d⟫⟩
          ⟨s', ⟪p, oStart pl.blocks j + d + 1⟫⟩ →
        ∃ n, 0 < n ∧ Reach (isStop p) (Kraken.Program.toExecutable p) n
          ⟨s, ⟪p, oStart pl.blocks j + d⟫⟩
          ⟨t, ⟪p, exitPos (oStart pl.blocks j) old.length (pl.idx p.length) e⟫⟩ := by
      intro s' hw' hstep
      by_cases h : d + 1 < old.length
      · obtain ⟨n, -, hn⟩ := win_reach hv hj hb r (d + 1) (by omega) h s' e t hw'
        exact ⟨n + 1, by omega, .step hstep (by simpa [Nat.add_assoc] using hn)⟩
      · have : old.drop (d + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [this, win_nil] at hw'
        obtain ⟨rfl, rfl⟩ := hw'
        have h' : oStart pl.blocks j + old.length = oStart pl.blocks j + d + 1 := by omega
        exact ⟨1, by omega, by simpa [exitPos, h'] using Reach.one hstep⟩
    rw [List.drop_eq_getElem_cons hdd] at hw
    generalize old[d] = K at hw hd hkind hlive hwin hS
    cases K with
    | run i =>
      cases hw with
      | run x hw' =>
        exact next _ hw' (pstep_intro hd hz hS (stepAt_true _ _ rfl _) fun P hP => (stepAt_run _ _ _ _).mp hP x)
    | jcc cc l =>
      cases hw with
      | jccTaken hcc =>
        have ht := live_target hlive hkind rfl
        refine ⟨1, by omega, Reach.one (pstep_intro hd hz hS (stepAt_true _ _ rfl _) fun P hP => ?_)⟩
        rw [stepAt_jcc] at hP
        simp only [hcc, ↓reduceIte] at hP
        simpa [exitPos, label_eq_addrOf ht] using hP
      | jccFall hcc hw' =>
        exact next _ hw' (pstep_intro hd hz hS (stepAt_true _ _ rfl _) fun P hP => by
          rw [stepAt_jcc] at hP; simpa [hcc] using hP)
    | jmp l =>
      cases hw with
      | jmp =>
        have ht := live_target hlive hkind rfl
        refine ⟨1, by omega, Reach.one (pstep_intro hd hz hS (stepAt_true _ _ rfl _) fun P hP => ?_)⟩
        rw [stepAt_jmp] at hP
        simpa [exitPos, label_eq_addrOf ht] using hP
    | label l => simp [Kind.inWindow] at hwin
    | stop => simp [Kind.inWindow] at hwin

end Simulation

/-- **Where a step of the simulation ends** (see the module documentation), for a step from
the start of block `j` with the original in state `s` and the output's memory `m`: the output is
at the start of a block `j'`, and the original has a run of `n` steps from block `j` in state `s`
to block `j'` in a state `s'`; neither memory has changed; and either `j'` is an exit and the
states agree there but for memory and the flags not observed there, or `n > 0` and the states
are related again. -/
def SimPost (cfg : Config) (p : _root_.Program) (pl : Plan) [Layout p] [Layout pl.output]
    (j : Nat) (s : MachineData) (m : DataMem) (st : MachineState) : Prop :=
  ∃ j' s' n, j' ≤ pl.blocks.length ∧
    Reach (isStop p) (Kraken.Program.toExecutable p) n ⟨s, ⟪p, oStart pl.blocks j⟫⟩
      ⟨s', ⟪p, oStart pl.blocks j'⟫⟩ ∧
    st.pc = ⟪pl.output, nStart pl.blocks j'⟫ ∧ s'.dmem = s.dmem ∧ st.data.dmem = m ∧
    ((IsExit p pl.blocks j' ∧ AgreeD (exitLive cfg pl.blocks j') s' st.data) ∨
      (0 < n ∧ AgreeD (pl.L p.length (oStart pl.blocks j')) s' st.data))

section Simulation

variable {cfg : Config} {p : _root_.Program} {pl : Plan} [lp : WellFormedLayout p]
  [lq : WellFormedLayout pl.output]

theorem simPost_exit (hv : pl.Valid cfg p) {j : Nat} (hj : j ≤ pl.blocks.length)
    (hx : IsExit p pl.blocks j) {s u : MachineData}
    (h : AgreeD (pl.L p.length (oStart pl.blocks j)) s u) :
    SimPost cfg p pl j s u.dmem ⟨u, ⟪pl.output, nStart pl.blocks j⟫⟩ :=
  ⟨j, s, 0, hj, .refl _, rfl, rfl, rfl, .inl ⟨hx, h.mono (live_exit hv hx)⟩⟩

/-- One step to the start of block `j'`, with the original's step `hstep`. -/
theorem simPost_step {j j' : Nat} (hj' : j' ≤ pl.blocks.length) {s s' u' : MachineData}
    {m : DataMem}
    (hstep : PStep (isStop p) (Kraken.Program.toExecutable p) ⟨s, ⟪p, oStart pl.blocks j⟫⟩
      ⟨s', ⟪p, oStart pl.blocks j'⟫⟩)
    (hm : s'.dmem = s.dmem) (hm' : u'.dmem = m)
    (h : AgreeD (pl.L p.length (oStart pl.blocks j')) s' u') :
    SimPost cfg p pl j s m ⟨u', ⟪pl.output, nStart pl.blocks j'⟫⟩ :=
  ⟨j', s', 1, hj', Reach.one hstep, rfl, hm, hm', .inr ⟨by omega, h⟩⟩

/-- **The simulation** (see the module documentation): if the checker accepts a plan, then from
the start of any block `j`, with the original in state `s` and the output in a state `u` that
agrees with `s` on everything but memory and the flags dead there, every run of the output
reaches the start of a block where `SimPost` holds: the original has a matching run there. -/
theorem simulation (hok : pl.ok cfg p = true) {j : Nat} (hj : j ≤ pl.blocks.length)
    (s u : MachineData) (h : AgreeD (pl.L p.length (oStart pl.blocks j)) s u) :
    Eventually (cstep (isStop pl.output) (Kraken.Program.toExecutable pl.output))
      (SimPost cfg p pl j s u.dmem) ⟨u, ⟪pl.output, nStart pl.blocks j⟫⟩ := by
  have hv := Plan.ok_valid hok
  suffices H : ∀ r j, pl.blocks.length - j = r → j ≤ pl.blocks.length → ∀ s u,
      AgreeD (pl.L p.length (oStart pl.blocks j)) s u →
      Eventually (cstep (isStop pl.output) (Kraken.Program.toExecutable pl.output))
        (SimPost cfg p pl j s u.dmem) ⟨u, ⟪pl.output, nStart pl.blocks j⟫⟩ from
    H _ j rfl hj s u h
  intro r
  induction r with
  | zero =>
    intro j hr hj s u h
    obtain rfl : j = pl.blocks.length := by omega
    exact .done _ (simPost_exit hv hj (.inl rfl) h)
  | succ r ihr =>
    intro j hr hj s u hag
    have hj' : j < pl.blocks.length := by omega
    have hs0 := hag
    cases hb : pl.blocks[j] with
    | keep d =>
      have hd := hv.keep_get hj' hb
      have hd' := Plan.keep_tget hj' hb (pl := pl)
      have hs1 : oStart pl.blocks (j + 1) = oStart pl.blocks j + 1 := by
        rw [Plan.oStart_succ hj', hb]; rfl
      have hn1 : nStart pl.blocks (j + 1) = nStart pl.blocks j + 1 := by
        rw [Plan.nStart_succ hj', hb]; rfl
      by_cases hzd : zeroSize d = true
      · have ho : ⟪p, oStart pl.blocks (j + 1)⟫ = ⟪p, oStart pl.blocks j⟫ := by
          rw [hs1, addrOf_succ_zero ((size_eq_zero_iff hd).mpr hzd)]
        have hn : ⟪pl.output, nStart pl.blocks (j + 1)⟫ = ⟪pl.output, nStart pl.blocks j⟫ := by
          rw [hn1, addrOf_succ_zero ((size_eq_zero_iff hd').mpr hzd)]
        have := ihr (j + 1) (by omega) (by omega) s u
          (by rw [hs1]; exact hag.mono (live_zero hv hd hzd))
        rw [hn] at this
        refine eventually_weaken _ _ _ _ (fun st hst => ?_) this
        obtain ⟨j', s', n, hj'', hr', hpc, hm, hm', hx⟩ := hst
        exact ⟨j', s', n, hj'', by rw [ho] at hr'; exact hr', hpc, hm, hm', hx⟩
      · have hzd' : zeroSize d = false := by simpa using hzd
        by_cases hS : isStop p d = true
        · exact .done _ (simPost_exit hv hj (.inr ⟨d, by simp [hb, hj'], hS, hzd'⟩) hag)
        have hS : isStop p d = false := by simpa using hS
        have hzo : 0 < lp.size (oStart pl.blocks j) :=
          Nat.pos_of_ne_zero fun h0 => hzd ((size_eq_zero_iff hd).mp h0)
        have hzn : 0 < lq.size (nStart pl.blocks j) :=
          Nat.pos_of_ne_zero fun h0 => hzd ((size_eq_zero_iff hd').mp h0)
        have hlive := live_at hv hd
        have hS' : isStop pl.output d = false := by rw [hv.isStop_output]; exact hS
        obtain ⟨K, hK⟩ : ∃ K, classify (labelSet p).contains d = K := ⟨_, rfl⟩
        have hKs : K ≠ .stop := by
          rintro rfl
          simp [isStop, hK] at hS
        have hdK := classify_toDirective hK hKs
        subst hdK
        cases K with
        | run i =>
          refine .step _ _ (cstep_intro hd' hzn hS' ?_) fun _ h => h
          rw [stepAt_run]
          intro x
          have hl := live_kind hlive hK rfl
          simp only [KindLive] at hl
          rw [← hn1]
          refine .done _ <| simPost_step (j' := j + 1) (by omega) (s' := i.run s x)
            (pstep_intro hd hzo hS (stepAt_true _ _ rfl _) fun P hP => by
              rw [hs1]; exact (stepAt_run _ _ _ _).mp hP x)
            (RInstr.dmem_run _ _ _) (RInstr.dmem_run _ _ _) ?_
          have := Agree.run hl hag x
          rw [RInstr.run_dmem] at this
          rw [hs1]
          simpa [AgreeD, RInstr.dmem_run] using this
        | jcc cc l =>
          have hl := live_kind hlive hK rfl
          simp only [KindLive, Flags.union_sub] at hl
          have ht := live_target hlive hK rfl
          have hcc : cc.interp s.status = cc.interp u.status :=
            FlagsAgree.cond (hag.2.mono hl.1.1)
          refine .step _ _ (cstep_intro hd' hzn hS' ?_) fun _ h => h
          rw [stepAt_jcc, ← hcc]
          by_cases hc0 : cc.interp s.status = true
          · simp only [hc0, ↓reduceIte]
            obtain ⟨jl, hjl, hol, hbl⟩ := hv.label_block ht
            rw [label_eq_addrOf (Plan.keep_tget hjl hbl)]
            refine .done _ <| simPost_step (Nat.le_of_lt hjl) (s' := s)
              (pstep_intro hd hzo hS (stepAt_true _ _ rfl _) fun P hP => ?_) rfl rfl (by rw [hol]; exact hag.mono hl.2)
            rw [stepAt_jcc] at hP
            simp only [hc0, ↓reduceIte] at hP
            rwa [label_eq_addrOf ht, ← hol] at hP
          · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
            rw [← hn1]
            refine .done _ <| simPost_step (j' := j + 1) (by omega) (s' := s)
              (pstep_intro hd hzo hS (stepAt_true _ _ rfl _) fun P hP => ?_) rfl rfl
              (by rw [hs1]; exact hag.mono hl.1.2)
            rw [stepAt_jcc] at hP
            simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hP
            rwa [hs1]
        | jmp l =>
          have hl := live_kind hlive hK rfl
          simp only [KindLive] at hl
          have ht := live_target hlive hK rfl
          refine .step _ _ (cstep_intro hd' hzn hS' ?_) fun _ h => h
          rw [stepAt_jmp]
          obtain ⟨jl, hjl, hol, hbl⟩ := hv.label_block ht
          rw [label_eq_addrOf (Plan.keep_tget hjl hbl)]
          refine .done _ <| simPost_step (Nat.le_of_lt hjl) (s' := s)
            (pstep_intro hd hzo hS (stepAt_true _ _ rfl _) fun P hP => ?_) rfl rfl (by rw [hol]; exact hag.mono hl)
          rw [stepAt_jmp] at hP
          rwa [label_eq_addrOf ht, ← hol] at hP
        | label l => simp [zeroSize, Kind.toDirective] at hzd
        | stop => exact absurd rfl hKs
    | rw old new =>
      have hc := hv.rw j hj' old new hb
      have hws : WinSound old new (oStart pl.blocks j) (pl.L p.length) (pl.idx p.length) :=
        rewrite_sound hc.rule (fun i hi => live_kind (live_at hv (hv.rw_get hj' hb hi))
          (hc.oldKind _ (List.getElem_mem hi)) (hc.oldWin _ (List.getElem_mem hi))) hc.next
      have hpos : 0 < old.length := List.length_pos_iff.mpr hc.ne
      refine eventually_window new (nStart pl.blocks j) u (fun i hi => Plan.rw_tget hj' hb hi)
        (fun K hK => ⟨hc.newWin K hK, ?_⟩) ?_
      · rw [hv.isStop_output]
        simp only [isStop, hc.newKind K hK, beq_eq_false_iff_ne, ne_eq]
        rintro rfl
        simpa [Kind.inWindow] using hc.newWin _ hK
      intro e' t' hw'
      obtain ⟨e, t₁, hwo, hex, hag'⟩ := hws _ u hag e' t' hw'
      have hwo' := hwo.with_dmem s.dmem
      have ht₁ : t₁.dmem = u.dmem := hwo.dmem
      have ht' : t'.dmem = u.dmem := hw'.dmem
      obtain ⟨n, hn, hreach⟩ := win_reach hv hj' hb _ 0 rfl hpos s e _ (by simpa using hwo')
      have hag'' : AgreeD (pl.L p.length (exitPos (oStart pl.blocks j) old.length
          (pl.idx p.length) e')) { t₁ with dmem := s.dmem } t' := by
        rw [← hex]
        have : { { t₁ with dmem := s.dmem } with dmem := t'.dmem } = t₁ := by
          rw [with_dmem_dmem, ht', ← ht₁]
        simpa [AgreeD, this] using hag'
      rw [hex] at hreach
      refine .done _ ?_
      cases e' with
      | fall =>
        have hs1 : oStart pl.blocks (j + 1) = oStart pl.blocks j + old.length := by
          rw [Plan.oStart_succ hj', hb]; simp [Block.src]
        have hn1 : nStart pl.blocks (j + 1) = nStart pl.blocks j + new.length := by
          rw [Plan.nStart_succ hj', hb]; simp [Block.tgt]
        refine ⟨j + 1, { t₁ with dmem := s.dmem }, n, by omega, by simpa [exitPos, hs1] using hreach, by simp [hn1], rfl, ht',
          .inr ⟨hn, by rw [hs1]; simpa [exitPos] using hag''⟩⟩
      | jump l =>
        obtain ⟨K, hK, hKt⟩ := hw'.target
        have ht := hc.newTarget K hK l hKt
        obtain ⟨jl, hjl, hol, hbl⟩ := hv.label_block ht
        refine ⟨jl, { t₁ with dmem := s.dmem }, n, Nat.le_of_lt hjl, by simpa [exitPos, hol] using hreach,
          by simp only; rw [label_eq_addrOf (Plan.keep_tget hjl hbl)], rfl, ht',
          .inr ⟨hn, by rw [hol]; simpa [exitPos] using hag''⟩⟩

end Simulation

end LeanX86Asm.Peephole
