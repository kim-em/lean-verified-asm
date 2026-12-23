/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Effect

/-!
# Segments of raw runs

Milestone 20, step 20.14b: the machine-generic glue of the trace-level frame contracts
(`AArch64Asm.Frame.Trace`). A function's run is cut into segments at first stops (its prologue,
its body, each call's routing and callee, its epilogue); these lemmas move a guarantee's facts
between the whole and its segments.

* **The trace.** `Reach.mem_src`: every source state of a raw prefix is reached by a shorter
  prefix, and is not a stop. `Reach.splitFirst`: `Reach.split`, with the first alternative
  strictly before the first stop. `Reach.split_always_src`: `Reach.split_always`, also recording a
  property of the derivation's source states (that they are not the derivation's own stop).
  `Always.guardStop`: the states of a derivation whose steps are not from `H` satisfy `H` only
  at its end. `Always.cutFin`: a derivation cut at its final states, so a split along it is at
  the first final state of the trace.
* **The invariant.** `Guarantee.strengthen` adds a fact proved of every reachable state;
  `Guarantee.withPost` puts the postcondition at stops into the invariant.
* **The stop.** `Guarantee.stopOr` widens the stop by a condition that no reachable state before
  the stop meets; `Guarantee.narrowStop` narrows it when the postcondition at the first stop
  gives the narrower one.
* **Failures by segment.** `Run.failsOn r p n` counts the `false` labels on the transitions
  among the first `n` whose index satisfies `p`, **only before the run's first stop** (after it
  a `Run`'s labels are unconstrained). `Run.finFail_of_cover`: finitely many index sets covering
  the run, each with boundedly many failures, give `FinFail`. `Run.InSeg r i H`: the indices of
  the segment from state `i` up to (not including) its first `H` state, or all of them from `i`
  if none comes. `Run.failsOn_inSeg`: the segment's failures are those of the run from `i` cut
  at `H` (`Run.drop`, `Run.recast`), so a callee's rely bounds them. `Live.of_cover`: the
  liveness corollary for a run cut into segments.
* **The total case.** `Run.finFail_of_noFalse`, `Guarantee.total`: a run that passes no `false`
  label before its first stop needs no rely.
-/

@[expose] public section

namespace VerifiedAsm

open ResolverMachine

variable {M : Machine} [ResolverMachine M] [EffectMachine M]
  {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
  {stop S S' : Kraken.MachineState M.Data → Prop} {x : Kraken.MachineState M.Data}

/-- `All` is monotone in its postcondition. -/
theorem all_imp {Data : Type} {t : Kraken.Effects Data} {P P' : Kraken.MachineState Data → Prop}
    (h : t.All P) (hp : ∀ st, P st → P' st) : t.All P' := by
  rw [all_iff_resolvesTo] at h ⊢
  intro ls o hr
  obtain ⟨st, rfl, hst⟩ := h ls o hr
  exact ⟨st, rfl, hp st hst⟩

/-! ## The trace -/

/-- **A source state of a raw prefix is reached**, by a shorter prefix, and is not a stop. -/
theorem Reach.mem_src {tr : List (Kraken.MachineState M.Data × List Bool)}
    {st : Kraken.MachineState M.Data} (h : Reach M R e stop x tr st) :
    ∀ p ∈ tr, ∃ tr', Reach M R e stop x tr' p.1 ∧ ¬ stop p.1 := by
  induction h with
  | refl => simp
  | @step tr st st' ls hr hns _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ih p hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨tr, hr, hns⟩

/-- **The trace split at a first stop, strictly**: a prefix up to `S₂` is one strictly before
its first `S₁` state, or one to its first `S₁` state `m` followed by a prefix from `m` (empty when
the prefix ends at `m`). -/
theorem Reach.splitFirst {S₁ S₂ : Kraken.MachineState M.Data → Prop}
    {tr : List (Kraken.MachineState M.Data × List Bool)} {st : Kraken.MachineState M.Data}
    (h : Reach M R e S₂ x tr st) :
    (Reach M R e S₁ x tr st ∧ ¬ S₁ st) ∨
      ∃ tr₁ m tr₂, tr = tr₁ ++ tr₂ ∧ Reach M R e S₁ x tr₁ m ∧ S₁ m ∧ Reach M R e S₂ m tr₂ st := by
  rcases h.split (S₁ := S₁) with h | h
  · by_cases hs : S₁ st
    · exact .inr ⟨tr, st, [], (List.append_nil _).symm, h, hs, .refl⟩
    · exact .inl ⟨h, hs⟩
  · exact .inr h

/-- The empty prefix ends where it starts. -/
theorem Reach.nil_eq {st : Kraken.MachineState M.Data} (h : Reach M R e stop x [] st) : st = x := by
  generalize hn : ([] : List (Kraken.MachineState M.Data × List Bool)) = tr at h
  cases h with
  | refl => rfl
  | step => exact absurd hn.symm (by simp)

/-- **The states of a guarded derivation are its stop only at its end**: when no step is from
an `H` state, every state is in `H` only if it is in the final predicate. -/
theorem Always.guardStop {State : Type} {I F H : State → Prop} {T : State → @Post State → Prop}
    {x : State} (hT : ∀ st P, T st P → ¬ H st) (h : Always I T F x) :
    Always (fun st => I st ∧ (H st → F st)) T F x := by
  induction h with
  | done s hp => exact .done s ⟨⟨hp.1, fun _ => hp.2⟩, hp.2⟩
  | step s mid hs _ ih => exact .step s mid ⟨⟨hs.1, fun hH => absurd hH (hT s mid hs.2)⟩, hs.2⟩ ih

/-- **A derivation cut at its final states**: a derivation that steps from a final state may stop
there instead, so every step is from a state that is not final. Splitting a trace along it
(`Reach.split_always_src`, with `G` the step's `¬ F`) cuts at the **first** final state. -/
theorem Always.cutFin {State : Type} {I F : State → Prop} {T : State → @Post State → Prop}
    {x : State} (h : Always I T F x) : Always I (fun st P => ¬ F st ∧ T st P) F x := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid hs _ ih =>
    by_cases hf : F s
    · exact .done s ⟨hs.1, hf⟩
    · exact .step s mid ⟨hs.1, hf, hs.2⟩ ih

section Always

variable {I F G : Kraken.MachineState M.Data → Prop}
  {T : Kraken.MachineState M.Data → @Post (Kraken.MachineState M.Data) → Prop}
  (hT : ∀ st P, T st P → ¬ stop st ∧ stepWith R e st P) (hG : ∀ st P, T st P → G st)
include hT hG

/-- **`Reach.split_always`, with the derivation's source states in `G`** (a property every step
of the derivation has of its source, `hG`: say, not its own stop). -/
theorem Reach.split_always_src {tr : List (Kraken.MachineState M.Data × List Bool)}
    {st : Kraken.MachineState M.Data} (h : Reach M R e stop x tr st) (hpre : Always I T F x) :
    (Always I T F st ∧ ∀ p ∈ tr, I p.1 ∧ G p.1) ∨
      ∃ tr₁ m tr₂, tr = tr₁ ++ tr₂ ∧ Reach M R e stop x tr₁ m ∧ (∀ p ∈ tr₁, I p.1 ∧ G p.1) ∧
        I m ∧ F m ∧ Reach M R e stop m tr₂ st := by
  induction h with
  | refl => exact .inl ⟨hpre, by simp⟩
  | @step tr st st' ls hr hns hres ih =>
    rcases ih with ⟨hA, hI⟩ | ⟨tr₁, m, tr₂, rfl, h₁, hI₁, hIm, hFm, h₂⟩
    · cases hA with
      | done _ hd =>
        exact .inr ⟨tr, st, [(st, ls)], rfl, hr, hI, hd.1, hd.2,
          by simpa using Reach.refl.step hns hres⟩
      | step _ mid hst hmid =>
        refine .inl ⟨hmid st' (step_next (hT st mid hst.2).2 hres), fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact hI p hp
        · simp only [List.mem_singleton] at hp
          subst hp
          exact ⟨hst.1, hG _ _ hst.2⟩
    · exact .inr ⟨tr₁, m, tr₂ ++ [(st, ls)], by simp, h₁, hI₁, hIm, hFm, h₂.step hns hres⟩

/-- **`Run.exit_always`, with the derivation's source states in `G`**: a run that never stops
leaves the derivation at a state in `I` and `F`, every earlier state in `I` and `G`. -/
theorem Run.exit_always_src (r : Run M R e stop x) (hns : ∀ n, ¬ stop (r.st n))
    (hpre : Always I T F x) :
    ∃ n, I (r.st n) ∧ F (r.st n) ∧ ∀ m < n, I (r.st m) ∧ G (r.st m) := by
  suffices h : ∀ y, Always I T F y → ∀ j, y = r.st j → (∀ m < j, I (r.st m) ∧ G (r.st m)) →
      ∃ n, I (r.st n) ∧ F (r.st n) ∧ ∀ m < n, I (r.st m) ∧ G (r.st m) from
    h x hpre 0 r.zero.symm (by simp)
  intro y hy
  induction hy with
  | done _ hd => intro j hj hI; subst hj; exact ⟨j, hd.1, hd.2, hI⟩
  | step _ mid hst _ ih =>
    intro j hj hI
    subst hj
    refine ih (r.st (j + 1)) ?_ (j + 1) rfl fun m hm => ?_
    · exact step_next (hT _ mid hst.2).2 (r.step j fun m _ => hns m)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · exact hI m hm
      · exact ⟨hst.1, hG _ _ hst.2⟩

/-- **A guarded `Always` prefix, then a continuation chosen from its actual exit**: 20.14a's
`Guarantee.always_then`, with the continuation asked only from the states a prefix of the trace
exits the derivation at (`Reach`, its source states in `I` and `G`), not from every state in `I`
and `F`. A state of the prefix in `F` is the continuation's. -/
theorem Guarantee.always_then_reach {J Q : Kraken.MachineState M.Data → Kraken.MachineState M.Data → Prop}
    (hpre : Always I T F x)
    (hk : ∀ tr m, Reach M R e stop x tr m → (∀ p ∈ tr, I p.1 ∧ G p.1) → I m → F m →
      Guarantee M R e stop (J m) (Q m) m) :
    Guarantee M R e stop (fun st => (I st ∧ ¬ F st) ∨ ∃ m, I m ∧ F m ∧ J m st)
      (fun st => ∃ m, I m ∧ F m ∧ Q m st) x := by
  refine ⟨⟨fun tr st ls hr hns hrej => ?_, fun tr st hr => ?_, fun tr st hr hs => ?_⟩,
    fun r hf => ?_⟩
  · rcases hr.split_always_src hT hG hpre with ⟨hA, hsrc⟩ | ⟨tr₁, m, tr₂, -, h₁, hs₁, hIm, hFm, h₂⟩
    · cases hA with
      | done _ hd => exact (hk tr st hr hsrc hd.1 hd.2).safe.no_reject [] st ls .refl hns hrej
      | step _ mid hst _ => exact step_not_reject (hT st mid hst.2).2 hrej
    · exact (hk tr₁ m h₁ hs₁ hIm hFm).safe.no_reject _ _ ls h₂ hns hrej
  · rcases hr.split_always_src hT hG hpre with ⟨hA, hsrc⟩ | ⟨tr₁, m, tr₂, -, h₁, hs₁, hIm, hFm, h₂⟩
    · by_cases hF : F st
      · exact .inr ⟨st, Always.init hA, hF,
          (hk tr st hr hsrc (Always.init hA) hF).safe.inv [] st .refl⟩
      · exact .inl ⟨Always.init hA, hF⟩
    · exact .inr ⟨m, hIm, hFm, (hk tr₁ m h₁ hs₁ hIm hFm).safe.inv _ _ h₂⟩
  · rcases hr.split_always_src hT hG hpre with ⟨hA, hsrc⟩ | ⟨tr₁, m, tr₂, -, h₁, hs₁, hIm, hFm, h₂⟩
    · cases hA with
      | done _ hd => exact ⟨st, hd.1, hd.2, (hk tr st hr hsrc hd.1 hd.2).safe.post [] st .refl hs⟩
      | step _ mid hst _ => exact absurd hs (hT st mid hst.2).1
    · exact ⟨m, hIm, hFm, (hk tr₁ m h₁ hs₁ hIm hFm).safe.post _ _ h₂ hs⟩
  · by_cases hs : ∃ n, stop (r.st n)
    · exact hs
    · have hs' : ∀ n, ¬ stop (r.st n) := fun n h => hs ⟨n, h⟩
      obtain ⟨n, hIn, hFn, hlt⟩ := r.exit_always_src hT hG hs' hpre
      have hsrc : ∀ p ∈ r.trace n, I p.1 ∧ G p.1 := by
        intro p hp
        simp only [Run.trace, List.mem_map, List.mem_range] at hp
        obtain ⟨m, hm, rfl⟩ := hp
        exact hlt m hm
      obtain ⟨n', hn'⟩ := (hk _ _ (r.reach n fun m _ => hs' m) hsrc hIn hFn).live
        (r.drop n fun m _ => hs' m) (hf.drop n fun m _ => hs' m)
      exact absurd hn' (hs' _)

end Always

/-! ## Chains of determined steps -/

section Chain

variable {c : Nat → Kraken.MachineState M.Data} {n : Nat}

/-- **A raw prefix from the start of a chain of `n` determined steps**: each `c i`, for `i < n`,
is not a stop and steps exactly to `c (i + 1)`. A prefix from `c 0` is strictly inside the chain
(at `c` of its length, every source a chain state), or runs the whole chain, its first `n`
transitions, to `c n`, then a prefix from `c n`. The cut is by count: a chain state may satisfy
any predicate the end does. -/
theorem Reach.chain (hc : ∀ i < n, ¬ stop (c i) ∧ stepWith R e (c i) (· = c (i + 1)))
    {tr : List (Kraken.MachineState M.Data × List Bool)} {u : Kraken.MachineState M.Data}
    (h : Reach M R e stop (c 0) tr u) :
    (tr.length < n ∧ u = c tr.length ∧ ∀ p ∈ tr, ∃ i < n, p.1 = c i) ∨
      ∃ trS trV, tr = trS ++ trV ∧ trS.length = n ∧ Reach M R e stop (c 0) trS (c n) ∧
        (∀ p ∈ trS, ∃ i < n, p.1 = c i) ∧ Reach M R e stop (c n) trV u := by
  induction h with
  | refl =>
    by_cases hn : n = 0
    · subst hn
      exact .inr ⟨[], [], rfl, rfl, .refl, by simp, .refl⟩
    · exact .inl ⟨by simp only [List.length_nil]; omega, rfl, by simp⟩
  | @step tr st st' ls hr hns hres ih =>
    rcases ih with ⟨hlt, rfl, hsrc⟩ | ⟨trS, trV, rfl, hlen, hS, hsrc, hV⟩
    · have hst' : st' = c (tr.length + 1) :=
        step_next (P := (· = c (tr.length + 1))) (hc _ hlt).2 hres
      subst hst'
      have hsrc' : ∀ p ∈ tr ++ [(c tr.length, ls)], ∃ i < n, p.1 = c i := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hsrc p hp
        · simp only [List.mem_singleton] at hp
          subst hp
          exact ⟨_, hlt, rfl⟩
      by_cases hl : tr.length + 1 < n
      · exact .inl ⟨by simpa using hl, by simp, hsrc'⟩
      · have hl' : tr.length + 1 = n := by omega
        refine .inr ⟨tr ++ [(c tr.length, ls)], [], by simp, by simp [hl'], ?_, hsrc', ?_⟩
        · rw [← hl']
          exact hr.step hns hres
        · rw [← hl']
          exact .refl
    · exact .inr ⟨trS, trV ++ [(st, ls)], by simp, hlen, hS, hsrc, hV.step hns hres⟩

/-- **A chain's own prefix**: a raw prefix from `c 0` runs the whole chain to `c n`. -/
theorem Reach.chain_exists (hc : ∀ i < n, ¬ stop (c i) ∧ stepWith R e (c i) (· = c (i + 1))) :
    ∃ trS, trS.length = n ∧ Reach M R e stop (c 0) trS (c n) ∧ ∀ p ∈ trS, ∃ i < n, p.1 = c i := by
  suffices h : ∀ k ≤ n, ∃ tr, tr.length = k ∧ Reach M R e stop (c 0) tr (c k) ∧
      ∀ p ∈ tr, ∃ i < n, p.1 = c i from h n (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => exact ⟨[], rfl, .refl, by simp⟩
  | succ k ih =>
    obtain ⟨tr, hlen, hr, hsrc⟩ := ih (by omega)
    obtain ⟨ls, st, hres, rfl⟩ :=
      ResolvesTo.exists_of_all ((EffectMachine.step_eq _ _ _ _).mp (hc k (by omega)).2)
    refine ⟨tr ++ [(c k, ls)], by simp [hlen], hr.step (hc k (by omega)).1 hres, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact hsrc p hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨k, by omega, rfl⟩

/-- **A run from the start of a chain** is at `c i` for every `i ≤ n`, when it never stops. -/
theorem Run.chain_st (hc : ∀ i < n, ¬ stop (c i) ∧ stepWith R e (c i) (· = c (i + 1)))
    (r : Run M R e stop (c 0)) (hs : ∀ m, ¬ stop (r.st m)) : ∀ i ≤ n, r.st i = c i
  | 0, _ => r.zero
  | i + 1, hi => by
    have h := r.step i fun m _ => hs m
    rw [Run.chain_st hc r hs i (by omega)] at h
    exact step_next (P := (· = c (i + 1))) (hc i (by omega)).2 h

/-- **A chain of determined steps, then a guarantee from its end**: a guarantee from its start,
with the chain's states in the invariant. -/
theorem Guarantee.chain_then {I Q : Kraken.MachineState M.Data → Prop}
    (hc : ∀ i < n, ¬ stop (c i) ∧ stepWith R e (c i) (· = c (i + 1)))
    (h : Guarantee M R e stop I Q (c n)) :
    Guarantee M R e stop (fun st => (∃ i < n, st = c i) ∨ I st) Q (c 0) := by
  refine ⟨⟨fun tr st ls hr hns hrej => ?_, fun tr st hr => ?_, fun tr st hr hs => ?_⟩,
    fun r hf => ?_⟩
  · rcases hr.chain hc with ⟨hlt, rfl, -⟩ | ⟨trS, trV, -, -, -, -, hV⟩
    · exact step_not_reject (hc _ hlt).2 hrej
    · exact h.safe.no_reject _ _ ls hV hns hrej
  · rcases hr.chain hc with ⟨hlt, rfl, -⟩ | ⟨trS, trV, -, -, -, -, hV⟩
    · exact .inl ⟨_, hlt, rfl⟩
    · exact .inr (h.safe.inv _ _ hV)
  · rcases hr.chain hc with ⟨hlt, rfl, -⟩ | ⟨trS, trV, -, -, -, -, hV⟩
    · exact absurd hs (hc _ hlt).1
    · exact h.safe.post _ _ hV hs
  · by_cases hs : ∃ m, stop (r.st m)
    · exact hs
    · have hs' : ∀ m, ¬ stop (r.st m) := fun m h => hs ⟨m, h⟩
      have hn : r.st n = c n := Run.chain_st hc r hs' n (Nat.le_refl _)
      have h' : Guarantee M R e stop I Q (r.st n) := hn ▸ h
      obtain ⟨m, hm⟩ := h'.live (r.drop n fun m _ => hs' m) (hf.drop n fun m _ => hs' m)
      exact absurd hm (hs' _)

end Chain

/-! ## The invariant -/

/-- **Add a fact of every reachable state to the invariant.** -/
theorem Guarantee.strengthen {I Q P : Kraken.MachineState M.Data → Prop}
    (h : Guarantee M R e stop I Q x) (hP : ∀ tr st, Reach M R e stop x tr st → P st) :
    Guarantee M R e stop (fun st => I st ∧ P st) Q x :=
  ⟨⟨h.safe.no_reject, fun tr st hr => ⟨h.safe.inv tr st hr, hP tr st hr⟩, h.safe.post⟩, h.live⟩

/-- **The postcondition at every reachable stop, in the invariant.** -/
theorem Guarantee.withPost {I Q : Kraken.MachineState M.Data → Prop}
    (h : Guarantee M R e stop I Q x) :
    Guarantee M R e stop (fun st => I st ∧ (stop st → Q st)) Q x :=
  h.strengthen fun tr st hr hs => h.safe.post tr st hr hs

/-! ## The stop -/

/-- **The same stop, restated.** -/
theorem Guarantee.congrStop {I Q : Kraken.MachineState M.Data → Prop} (hS : ∀ st, S st ↔ S' st)
    (h : Guarantee M R e S I Q x) : Guarantee M R e S' I Q x := by
  obtain rfl : S = S' := funext fun st => propext (hS st)
  exact h

/-- A prefix up to `S ∨ S'` is one up to `S`. -/
theorem Reach.of_or {tr : List (Kraken.MachineState M.Data × List Bool)}
    {st : Kraken.MachineState M.Data} (h : Reach M R e (fun st => S st ∨ S' st) x tr st) :
    Reach M R e S x tr st := by
  induction h with
  | refl => exact .refl
  | step _ hns hres ih => exact ih.step (fun h => hns (.inl h)) hres

/-- **Changing a prefix's stop**: a prefix none of whose sources is in `S'` is one up to `S'`. -/
theorem Reach.restop {S S' : Kraken.MachineState M.Data → Prop}
    {tr : List (Kraken.MachineState M.Data × List Bool)} {st : Kraken.MachineState M.Data}
    (h : Reach M R e S x tr st) (hn : ∀ p ∈ tr, ¬ S' p.1) : Reach M R e S' x tr st := by
  revert hn
  induction h with
  | refl => exact fun _ => .refl
  | @step tr st st' ls _ _ hres ih =>
    intro hn
    exact (ih fun p hp => hn p (List.mem_append_left _ hp)).step (hn (st, ls) (by simp)) hres

/-- A prefix up to `S` whose states before its end are not in `S'` is one up to `S ∨ S'`. -/
theorem Reach.to_or {tr : List (Kraken.MachineState M.Data × List Bool)}
    {st : Kraken.MachineState M.Data} (h : Reach M R e S x tr st)
    (hn : ∀ tr st, Reach M R e S x tr st → ¬ S st → ¬ S' st) :
    Reach M R e (fun st => S st ∨ S' st) x tr st := by
  induction h with
  | refl => exact .refl
  | step hr hns hres ih => exact ih.step (fun h => h.elim hns (hn _ _ hr hns)) hres

/-- **Widening the stop**: when no reachable state before the first `S` state is in `S'`, the
first `S ∨ S'` state is the first `S` state. -/
theorem Guarantee.stopOr {I Q : Kraken.MachineState M.Data → Prop}
    (h : Guarantee M R e S I Q x) (hn : ∀ tr st, Reach M R e S x tr st → ¬ S st → ¬ S' st) :
    Guarantee M R e (fun st => S st ∨ S' st) I Q x := by
  refine ⟨⟨fun tr st ls hr hns hrej => h.safe.no_reject tr st ls hr.of_or
      (fun h => hns (.inl h)) hrej,
    fun tr st hr => h.safe.inv tr st hr.of_or, fun tr st hr hs => ?_⟩, fun r hf => ?_⟩
  · rcases hs with hs | hs
    · exact h.safe.post tr st hr.of_or hs
    · by_cases hS : S st
      · exact h.safe.post tr st hr.of_or hS
      · exact absurd hs (hn tr st hr.of_or hS)
  · by_cases hs : ∃ n, S (r.st n) ∨ S' (r.st n)
    · exact hs
    · have hs' : ∀ n, ¬ (S (r.st n) ∨ S' (r.st n)) := fun n h => hs ⟨n, h⟩
      let r' : Run M R e S x := r.recast fun n _ m _ => hs' m
      obtain ⟨K, hK⟩ := hf
      obtain ⟨n, hn⟩ := h.live r'
        ⟨K, fun n _ => (Run.fails_eq r r' (fun _ => rfl) n) ▸ hK n fun m _ => hs' m⟩
      exact absurd (.inl hn) (hs' n)

/-- **Narrowing the stop**: when the postcondition at the first `S ∨ S'` state gives `S`, a
run never stops at an `S'` state outside `S`, so the first `S` state is its first stop. -/
theorem Guarantee.narrowStop {I Q : Kraken.MachineState M.Data → Prop}
    (h : Guarantee M R e (fun st => S st ∨ S' st) I Q x) (hQ : ∀ st, I st → Q st → S st) :
    Guarantee M R e S (fun st => I st ∧ ¬ (S' st ∧ ¬ S st)) Q x := by
  -- A prefix up to `S` is one up to `S ∨ S'`: no earlier state is in `S'`.
  have hr : ∀ tr st, Reach M R e S x tr st → Reach M R e (fun st => S st ∨ S' st) x tr st ∧
      ¬ (S' st ∧ ¬ S st) := by
    intro tr st h
    induction h with
    | refl =>
      refine ⟨.refl, fun ⟨h1, h2⟩ => h2 ?_⟩
      exact hQ x (h.safe.inv [] x .refl) (h.safe.post [] x .refl (.inr h1))
    | @step tr st st' ls hr hns hres ih =>
      have hr' := ih.1.step (fun h => h.elim hns fun h' => ih.2 ⟨h', hns⟩) hres
      refine ⟨hr', fun ⟨h1, h2⟩ => h2 ?_⟩
      exact hQ _ (h.safe.inv _ _ hr') (h.safe.post _ _ hr' (.inr h1))
  refine ⟨⟨fun tr st ls hr' hns hrej => ?_, fun tr st hr' => ⟨h.safe.inv tr st (hr _ _ hr').1,
      (hr _ _ hr').2⟩, fun tr st hr' hs => h.safe.post tr st (hr _ _ hr').1 (.inl hs)⟩,
    fun r hf => ?_⟩
  · exact h.safe.no_reject tr st ls (hr _ _ hr').1
      (fun h' => h'.elim hns fun h' => (hr _ _ hr').2 ⟨h', hns⟩) hrej
  · by_cases hs : ∃ n, S (r.st n)
    · exact hs
    · have hs' : ∀ n, ¬ S (r.st n) := fun n h => hs ⟨n, h⟩
      -- The run never meets `S'` either: its prefixes are prefixes up to `S`.
      have hs'' : ∀ n, ¬ S' (r.st n) := fun n h' =>
        (hr _ _ (r.reach n fun m _ => hs' m)).2 ⟨h', hs' n⟩
      let r' : Run M R e (fun st => S st ∨ S' st) x :=
        r.recast fun n _ m _ => hs' m
      obtain ⟨K, hK⟩ := hf
      obtain ⟨n, hn⟩ := h.live r'
        ⟨K, fun n _ => (Run.fails_eq r r' (fun _ => rfl) n) ▸ hK n fun m _ => hs' m⟩
      rcases hn with hn | hn
      · exact (hs' n hn).elim
      · exact (hs'' n hn).elim

/-! ## Failures by segment -/

namespace Run

open Classical in
/-- **The failures on the transitions in `p`**: the `false` labels of the transitions among the
first `n` whose index satisfies `p`, counted only before the run's first stop (after it, a
`Run`'s labels are unconstrained). -/
noncomputable def failsOn (r : Run M R e stop x) (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => failsOn r p n +
      if p n ∧ ∀ m ≤ n, ¬ stop (r.st m) then (r.lab n).count false else 0

variable (r : Run M R e stop x)

theorem failsOn_mono {p : Nat → Prop} {m n : Nat} (h : m ≤ n) : r.failsOn p m ≤ r.failsOn p n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
    · rw [h]; exact Nat.le_refl _

/-- Before the first stop, the run's failures are those on every transition. -/
theorem fails_eq_failsOn {n : Nat} (hn : ∀ m < n, ¬ stop (r.st m)) :
    r.fails n = r.failsOn (fun _ => True) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Run.fails, failsOn, ih fun m hm => hn m (by omega),
      ite_eq_left ⟨trivial, fun m hm => hn m (by omega)⟩]

/-- The failures on `p` are at most those on `q₁` and on `q₂`, when `p` is covered by them. -/
theorem failsOn_le_add {p q₁ q₂ : Nat → Prop} (h : ∀ m, p m → q₁ m ∨ q₂ m) (n : Nat) :
    r.failsOn p n ≤ r.failsOn q₁ n + r.failsOn q₂ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [failsOn]
    by_cases hp : p n ∧ ∀ m ≤ n, ¬ stop (r.st m)
    · rw [ite_eq_left hp]
      rcases h n hp.1 with h1 | h2
      · rw [ite_eq_left ⟨h1, hp.2⟩]; split <;> omega
      · rw [ite_eq_left (⟨h2, hp.2⟩ : q₂ n ∧ _)]; split <;> omega
    · rw [ite_eq_right hp]; split <;> split <;> omega

/-- **Failures by a finite cover**: when every index is in one of the sets `segs` or in none of
them, and the failures on each set and on the rest are bounded, the run's are. -/
theorem finFail_of_cover (segs : List (Nat → Prop))
    (hseg : ∀ c ∈ segs, ∃ K, ∀ n, r.failsOn c n ≤ K)
    (hout : ∃ K, ∀ n, r.failsOn (fun m => ∀ c ∈ segs, ¬ c m) n ≤ K) : r.FinFail := by
  induction segs with
  | nil =>
    obtain ⟨K, hK⟩ := hout
    refine ⟨K, fun n hn => ?_⟩
    rw [r.fails_eq_failsOn hn]
    exact Nat.le_trans (r.failsOn_le_add (q₁ := fun m => ∀ c ∈ ([] : List (Nat → Prop)), ¬ c m)
      (q₂ := fun _ => False) (fun _ _ => .inl (by simp)) n) (by
        have : ∀ n, r.failsOn (fun _ => False) n = 0 := fun n => by
          induction n with
          | zero => rfl
          | succ n ih => simp [failsOn, ih]
        rw [this]; exact hK n)
  | cons c segs ih =>
    obtain ⟨Kc, hKc⟩ := hseg c (by simp)
    obtain ⟨K, hK⟩ := hout
    refine ih (fun c' hc' => hseg c' (by simp [hc'])) ⟨Kc + K, fun n => ?_⟩
    refine Nat.le_trans (r.failsOn_le_add (q₁ := c)
      (q₂ := fun m => ∀ c' ∈ c :: segs, ¬ c' m) (fun m hm => ?_) n) ?_
    · by_cases hcm : c m
      · exact .inl hcm
      · refine .inr fun c' hc' => ?_
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hcm
        · exact hm c' hc'
    · have := hKc n; have := hK n; omega

/-- **The segment from state `i` at the boundary `H`**: the indices from `i` up to, not
including, the first `H` state at or after `i`, or every index from `i` when none comes. -/
def InSeg (i : Nat) (H : Kraken.MachineState M.Data → Prop) (m : Nat) : Prop :=
  i ≤ m ∧ ∀ k, i ≤ k → k ≤ m → ¬ H (r.st k)

/-- Past the indices in `p`, the failures on `p` do not grow. -/
theorem failsOn_const {p : Nat → Prop} {a b : Nat} (hab : a ≤ b)
    (h : ∀ m, a ≤ m → m < b → ¬ p m) : r.failsOn p b = r.failsOn p a := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, failsOn, ih (by omega) fun m h1 h2 => h m h1 (by omega),
      ite_eq_right fun h' => h _ (by omega) (by omega) h'.1, Nat.add_zero]

/-- The run from `i`, cut at `H`, when every stop is an `H` state. -/
abbrev cutAt (i : Nat) (hi : ∀ m < i, ¬ stop (r.st m)) (H : Kraken.MachineState M.Data → Prop)
    (hH : ∀ st, stop st → H st) : Run M R e H (r.st i) :=
  (r.drop i hi).recast fun _ hn m hm hs => hn m hm (hH _ hs)

/-- **A segment's failures are those of the run from its start**, cut at its boundary: when no
state before `i` is a stop and every stop is an `H` state, the transitions of `InSeg i H` are
among the first-stop segment of the run from `i` cut at `H` (`cutAt`), so that run's rely bounds
them. -/
theorem failsOn_inSeg {i : Nat} (hi : ∀ m < i, ¬ stop (r.st m))
    {H : Kraken.MachineState M.Data → Prop} (hH : ∀ st, stop st → H st)
    (hf : (r.cutAt i hi H hH).FinFail) : ∃ K, ∀ n, r.failsOn (r.InSeg i H) n ≤ K := by
  obtain ⟨K, hK⟩ := hf
  -- The segment's failures among the first `i + n` are at most the cut run's among its first `n`.
  have hA : ∀ n, r.failsOn (r.InSeg i H) (i + n) ≤ (r.cutAt i hi H hH).fails n := by
    intro n
    induction n with
    | zero =>
      rw [Nat.add_zero, failsOn_const r (Nat.zero_le i) fun m _ hm h => absurd h.1 (by omega)]
      exact Nat.zero_le _
    | succ n ih =>
      rw [← Nat.add_assoc, failsOn, Run.fails]
      have : (r.cutAt i hi H hH).lab n = r.lab (i + n) := by
        simp [cutAt, Run.recast, Run.drop, Nat.add_comm]
      rw [this]
      split <;> omega
  refine ⟨K, fun n => ?_⟩
  by_cases hstop : ∃ k, k < n - i ∧ H ((r.cutAt i hi H hH).st k)
  · obtain ⟨k, ⟨_, hHk⟩, hlt⟩ := exists_first hstop
    have hHk' : H (r.st (i + k)) := by simpa [cutAt, Run.recast, Run.drop, Nat.add_comm] using hHk
    by_cases hn : n ≤ i + k
    · refine Nat.le_trans (r.failsOn_mono hn) (Nat.le_trans (hA k) (hK k fun m hm h => ?_))
      exact hlt m hm ⟨by omega, h⟩
    · rw [failsOn_const r (show i + k ≤ n by omega) fun m h1 _ h => h.2 (i + k) (by omega) h1 hHk']
      exact Nat.le_trans (hA k) (hK k fun m hm h => hlt m hm ⟨by omega, h⟩)
  · refine Nat.le_trans (r.failsOn_mono (show n ≤ i + (n - i) by omega))
      (Nat.le_trans (hA _) (hK _ fun m hm h => hstop ⟨m, hm, h⟩))

end Run

/-- **Liveness by segments**: a live guarantee's run whose finitely many segments and whose rest
each pass boundedly many failures reaches a stop. -/
theorem Live.of_cover (h : Live M R e stop x) (r : Run M R e stop x) (segs : List (Nat → Prop))
    (hseg : ∀ c ∈ segs, ∃ K, ∀ n, r.failsOn c n ≤ K)
    (hout : ∃ K, ∀ n, r.failsOn (fun m => ∀ c ∈ segs, ¬ c m) n ≤ K) : ∃ n, stop (r.st n) :=
  h r (r.finFail_of_cover segs hseg hout)

/-! ## The total case -/

/-- **A run with no failure before its first stop meets the rely.** -/
theorem Run.finFail_of_noFalse (r : Run M R e stop x)
    (h : ∀ n, (∀ m ≤ n, ¬ stop (r.st m)) → false ∉ r.lab n) : r.FinFail := by
  suffices h0 : ∀ n, (∀ m < n, ¬ stop (r.st m)) → r.fails n = 0 from
    ⟨0, fun n hn => Nat.le_of_eq (h0 n hn)⟩
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Run.fails, ih fun m hm => hn m (by omega),
      List.count_eq_zero.mpr (h n fun m hm => hn m (by omega))]

/-- **The total case**: a guarantee's run that passes no `false` label before its first stop
reaches a stop, with no rely. -/
theorem Guarantee.total {I Q : Kraken.MachineState M.Data → Prop} (h : Guarantee M R e stop I Q x)
    (r : Run M R e stop x) (hr : ∀ n, (∀ m ≤ n, ¬ stop (r.st m)) → false ∉ r.lab n) :
    ∃ n, stop (r.st n) :=
  h.live r (r.finFail_of_noFalse hr)

end VerifiedAsm
