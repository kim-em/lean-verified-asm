/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Effect

/-!
# Budgeted steps: the proof technique for raw guarantees

A block that retries a store-exclusive has no total derivation: the environment may fail the
store forever. Its raw guarantees (`Guarantee`, `VerifiedAsm.Effect`) are proved instead by a
total derivation of a **budgeted** step, whose state carries a failure budget `n`, a ghost: at
a store-exclusive's labelled outcome (`exclusive_pass`), `true` keeps the budget and `false` is
allowed only at `n + 1`, and leaves `n` (`AllB`). The budget is a fresh, non-resetting `Nat` for
the invocation. It appears only in this proof technique, never in a contract.

* `AllB t n P`: `Effects.All` under the budget `n`; `budget M R e` is the budgeted step of `e` on
  (state, remaining budget). `AllB_of_resolvesTo` and `AllB_not_reject` read it as resolutions
  that pass at most `n` failures.
* `AllB_of_All`, `Eventually.toBudget`: total steps and runs embed, with a budget that does not
  grow. `budget_at` is L3 under a budget.
* **Budget transport**: `AllB_anti` (a smaller budget explores fewer branches) and
  `Always.budget_anti`, for guarded segments whose final predicate is over (state, budget) and
  `DownClosed`; `Always.budget_at` and `Always.budget_at_all`, one guarded step (L3), the latter
  from the step's `Effects.All`.
* **Adequacy** (`Guarantee.ofBudget`): a guarded budgeted `Always`, for every initial budget,
  gives the raw guarantees. A prefix with `k` failures is followed by the derivation from budget
  `k`, so it keeps the invariant, rejects nowhere and meets the postcondition at its first stop;
  a run whose first-stop segment fails `K` times is followed by the derivation from budget `K`,
  whose well-foundedness makes it stop.
-/

open Kraken (Layout WellFormedLayout)

@[expose] public section

namespace VerifiedAsm

open ResolverMachine

/-- `Effects.All` under a failure budget: at `exclusive_pass`, `true` keeps the budget; `false`
needs `n + 1`, and leaves `n`. The postcondition sees the state and the budget left. -/
def AllB {Data : Type} : Kraken.Effects Data → Nat →
    (Kraken.MachineState Data × Nat → Prop) → Prop
  | .done st, n, P => P (st, n)
  | @Kraken.Effects.undefined _ α _ k, n, P => ∀ v : α, AllB (k v) n P
  | .exclusive_pass k, 0, P => AllB (k true) 0 P
  | .exclusive_pass k, n + 1, P => AllB (k true) (n + 1) P ∧ AllB (k false) n P
  | .require_read_access _ k, n, P => AllB (k ()) n P
  | .require_write_access _ k, n, P => AllB (k ()) n P
  | .require_exec_access _ k, n, P => AllB (k ()) n P
  | _, _, _ => False

section AllB

variable {Data : Type}

@[simp] theorem AllB_done (st : Kraken.MachineState Data) (n : Nat)
    (P : Kraken.MachineState Data × Nat → Prop) : AllB (.done st) n P = P (st, n) := rfl

@[simp] theorem AllB_exclusive_pass_zero (k : Bool → Kraken.Effects Data)
    (P : Kraken.MachineState Data × Nat → Prop) :
    AllB (.exclusive_pass k) 0 P = AllB (k true) 0 P := rfl

@[simp] theorem AllB_exclusive_pass_succ (k : Bool → Kraken.Effects Data) (n : Nat)
    (P : Kraken.MachineState Data × Nat → Prop) :
    AllB (.exclusive_pass k) (n + 1) P = (AllB (k true) (n + 1) P ∧ AllB (k false) n P) := rfl

@[simp] theorem AllB_undefined {α : Type} [Kraken.NondetSupportingType α]
    (k : α → Kraken.Effects Data) (n : Nat) (P : Kraken.MachineState Data × Nat → Prop) :
    AllB (.undefined k) n P = ∀ v, AllB (k v) n P := rfl

@[simp] theorem AllB_require_read_access (span) (k : Unit → Kraken.Effects Data) (n : Nat)
    (P : Kraken.MachineState Data × Nat → Prop) :
    AllB (.require_read_access span k) n P = AllB (k ()) n P := rfl

@[simp] theorem AllB_require_write_access (span) (k : Unit → Kraken.Effects Data) (n : Nat)
    (P : Kraken.MachineState Data × Nat → Prop) :
    AllB (.require_write_access span k) n P = AllB (k ()) n P := rfl

@[simp] theorem AllB_require_exec_access (span) (k : Unit → Kraken.Effects Data) (n : Nat)
    (P : Kraken.MachineState Data × Nat → Prop) :
    AllB (.require_exec_access span k) n P = AllB (k ()) n P := rfl

/-- Kraken's `require_access` (a span that may wrap), under a budget. -/
@[simp] theorem AllB_require_access_write (addr : BitVec 64) (bytes : UInt64)
    (ok : Unit → Kraken.Effects Data) (n : Nat) (P : Kraken.MachineState Data × Nat → Prop) :
    AllB (Kraken.require_access .require_write_access addr bytes ok) n P = AllB (ok ()) n P := by
  dsimp only [Kraken.require_access]
  split <;> rfl

@[simp] theorem AllB_require_access_read (addr : BitVec 64) (bytes : UInt64)
    (ok : Unit → Kraken.Effects Data) (n : Nat) (P : Kraken.MachineState Data × Nat → Prop) :
    AllB (Kraken.require_access .require_read_access addr bytes ok) n P = AllB (ok ()) n P := by
  dsimp only [Kraken.require_access]
  split <;> rfl

theorem AllB_mono {t : Kraken.Effects Data} {n : Nat}
    {P P' : Kraken.MachineState Data × Nat → Prop} (hP : ∀ y, P y → P' y) (h : AllB t n P) :
    AllB t n P' := by
  induction t generalizing n with
  | done st => exact hP _ h
  | undefined k ih => exact fun v => ih v (h v)
  | exclusive_pass k ih =>
    cases n with
    | zero => exact ih true h
    | succ n => exact ⟨ih true h.1, ih false h.2⟩
  | require_read_access _ k ih => exact ih () h
  | require_write_access _ k ih => exact ih () h
  | require_exec_access _ k ih => exact ih () h
  | _ => exact h

/-- A resolution passing at most `n` failures is covered by the budget `n`, and leaves the
budget less its failures. -/
theorem AllB_of_resolvesTo {t : Kraken.Effects Data} {ls : List Bool}
    {st' : Kraken.MachineState Data} (hr : ResolvesTo t ls (.next st')) :
    ∀ {n : Nat} {P : Kraken.MachineState Data × Nat → Prop}, AllB t n P →
      ls.count false ≤ n → P (st', n - ls.count false) := by
  generalize ho : (Outcome.next st' : Outcome Data) = o at hr
  induction hr with
  | done st => intro n P h _; cases ho; simpa using h
  | reject _ => cases ho
  | undefined v _ ih => intro n P h hk; exact ih ho (h v) hk
  | @pass k ls o b _ ih =>
    intro n P h hk
    cases b with
    | true =>
      simp only [List.count_cons, beq_iff_eq, Bool.true_eq_false,
        ↓reduceIte, Nat.add_zero] at hk ⊢
      cases n with
      | zero => exact ih ho h hk
      | succ n => exact ih ho h.1 hk
    | false =>
      simp only [List.count_cons_self] at hk ⊢
      cases n with
      | zero => omega
      | succ n =>
        have := ih ho h.2 (by omega)
        rwa [show n + 1 - (List.count false ls + 1) = n - List.count false ls by omega]
  | read _ ih => intro n P h hk; exact ih ho h hk
  | write _ ih => intro n P h hk; exact ih ho h hk
  | exec _ ih => intro n P h hk; exact ih ho h hk

/-- No rejection passing at most `n` failures is covered by the budget `n`. -/
theorem AllB_not_reject {t : Kraken.Effects Data} {ls : List Bool}
    (hr : ResolvesTo t ls .reject) :
    ∀ {n : Nat} {P : Kraken.MachineState Data × Nat → Prop}, AllB t n P →
      ls.count false ≤ n → False := by
  generalize ho : (Outcome.reject : Outcome Data) = o at hr
  induction hr with
  | done st => cases ho
  | @reject t hrj =>
    intro n P h _
    cases t <;> cases n <;> simp_all [IsReject, AllB]
  | undefined v _ ih => intro n P h hk; exact ih ho (h v) hk
  | pass b _ ih =>
    intro n P h hk
    cases b with
    | true =>
      simp only [List.count_cons, beq_iff_eq, Bool.true_eq_false, ↓reduceIte,
        Nat.add_zero] at hk
      cases n with
      | zero => exact ih ho h hk
      | succ n => exact ih ho h.1 hk
    | false =>
      simp only [List.count_cons_self] at hk
      cases n with
      | zero => omega
      | succ n => exact ih ho h.2 (by omega)
  | read _ ih => intro n P h hk; exact ih ho h hk
  | write _ ih => intro n P h hk; exact ih ho h hk
  | exec _ ih => intro n P h hk; exact ih ho h hk

/-- **Total steps embed** in budgeted ones, with a budget that does not grow. -/
theorem AllB_of_All {t : Kraken.Effects Data} {P : Kraken.MachineState Data → Prop}
    (h : t.All P) (n : Nat) : AllB t n (fun y => P y.1 ∧ y.2 ≤ n) := by
  induction t generalizing n with
  | done st => exact ⟨h, Nat.le_refl _⟩
  | undefined k ih => exact fun v => ih v (h v) n
  | exclusive_pass k ih =>
    cases n with
    | zero => exact ih true (h true) 0
    | succ n =>
      exact ⟨ih true (h true) (n + 1),
        AllB_mono (fun y hy => ⟨hy.1, by omega⟩) (ih false (h false) n)⟩
  | require_read_access _ k ih => exact ih () h n
  | require_write_access _ k ih => exact ih () h n
  | require_exec_access _ k ih => exact ih () h n
  | _ => exact h

/-- **A smaller budget explores fewer branches**: what a run reaches at the budget `m ≤ n`, it
reaches at `n` too, with at least as much budget left. -/
theorem AllB_anti {t : Kraken.Effects Data} {n m : Nat} (hmn : m ≤ n)
    {P : Kraken.MachineState Data × Nat → Prop} (h : AllB t n P) :
    AllB t m (fun y => ∃ n', y.2 ≤ n' ∧ P (y.1, n')) := by
  induction t generalizing n m with
  | done st => exact ⟨n, hmn, h⟩
  | undefined k ih => exact fun v => ih v hmn (h v)
  | exclusive_pass k ih =>
    cases m with
    | zero =>
      cases n with
      | zero => exact ih true (Nat.le_refl _) h
      | succ n => exact ih true (Nat.zero_le _) h.1
    | succ m =>
      cases n with
      | zero => omega
      | succ n => exact ⟨ih true hmn h.1, ih false (by omega) h.2⟩
  | require_read_access _ k ih => exact ih () hmn h
  | require_write_access _ k ih => exact ih () hmn h
  | require_exec_access _ k ih => exact ih () hmn h
  | _ => exact h

end AllB

variable {M : Machine} [ResolverMachine M] [EffectMachine M]

variable (M) in
/-- The budgeted step of `e` linked against `R`, on (state, remaining budget). -/
def budget (R : Resolver M) (e : Kraken.Executable M.A.Instr M.A.Const)
    (y : Kraken.MachineState M.Data × Nat)
    (P : Kraken.MachineState M.Data × Nat → Prop) : Prop :=
  AllB (eff R e y.1) y.2 P

/-- **Total runs embed** in budgeted ones, with a budget that does not grow. -/
theorem Eventually.toBudget {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {Q : Kraken.MachineState M.Data → Prop} {x : Kraken.MachineState M.Data}
    (h : Eventually (stepWith R e) Q x) (n : Nat) :
    Eventually (budget M R e) (fun y => Q y.1 ∧ y.2 ≤ n) (x, n) := by
  induction h generalizing n with
  | done s hq => exact .done _ ⟨hq, Nat.le_refl _⟩
  | step s mid hs _ ih =>
    refine .step _ _ (AllB_of_All ((EffectMachine.step_eq R e s mid).mp hs) n) fun y ⟨hm, hy⟩ => ?_
    exact eventually_weaken _ _ _ _ (fun z ⟨hq, hz⟩ => ⟨hq, Nat.le_trans hz hy⟩) (ih y.1 hm y.2)

/-- **L3 under a budget**: one positive-size directive. -/
theorem budget_at (R : Resolver M) {p : M.Prog} [l : WellFormedLayout p] {k : Nat}
    {d : Kraken.Directive M.A.Instr M.A.Const} (hd : p[k]? = some d) (hpos : 0 < l.size k)
    {Q : Kraken.MachineState M.Data × Nat → Prop} {s : M.Data} {n : Nat}
    (h : AllB (interp p.toExecutable.labels R d s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)) n
      (Eventually (budget M R p.toExecutable) Q)) :
    Eventually (budget M R p.toExecutable) Q (⟨s, p.toExecutable.addrOf k⟩, n) :=
  .step _ _ (by
    show AllB (eff _ _ _) n _
    rw [EffectMachine.eff_at R hd hpos s]
    exact h) fun _ h => h

/-! ## Adequacy -/

section Adequacy

variable {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop I Q : Kraken.MachineState M.Data → Prop}
  {x : Kraken.MachineState M.Data}

/-- The guarded budgeted step of an `Always` derivation. -/
abbrev BStep (M : Machine) [ResolverMachine M] [EffectMachine M]
    (R : Resolver M) (e : Kraken.Executable M.A.Instr M.A.Const)
    (stop I : Kraken.MachineState M.Data → Prop) (y : Kraken.MachineState M.Data × Nat)
    (P : Kraken.MachineState M.Data × Nat → Prop) : Prop :=
  I y.1 ∧ (¬ stop y.1 ∧ budget M R e y P)

/-- A raw prefix with `fails tr` failures is followed by the budgeted derivation. -/
theorem Reach.budget {tr : List (Kraken.MachineState M.Data × List Bool)}
    {st : Kraken.MachineState M.Data} (hr : Reach M R e stop x tr st) {n : Nat}
    (hn : fails tr ≤ n)
    (h : Eventually (BStep M R e stop I) (fun y => I y.1 ∧ (stop y.1 ∧ Q y.1)) (x, n)) :
    Eventually (BStep M R e stop I) (fun y => I y.1 ∧ (stop y.1 ∧ Q y.1)) (st, n - fails tr) := by
  induction hr generalizing n with
  | refl => simpa using h
  | @step tr st st' ls _ hns hres ih =>
    simp only [fails_append, fails_singleton] at hn ⊢
    have hd := ih (by omega) h
    cases hd with
    | done _ hd => exact absurd hd.2.1 hns
    | step _ mid hs hmid =>
      have := AllB_of_resolvesTo hres hs.2.2 (by omega)
      rw [show n - (fails tr + List.count false ls) = n - fails tr - List.count false ls by omega]
      exact hmid _ this

/-- **Budget adequacy**: a guarded budgeted `Always`, for every initial budget, gives the raw
guarantees. -/
theorem Guarantee.ofBudget
    (h : ∀ n, Always (fun y : Kraken.MachineState M.Data × Nat => I y.1)
      (fun y P => ¬ stop y.1 ∧ budget M R e y P) (fun y => stop y.1 ∧ Q y.1) (x, n)) :
    Guarantee M R e stop I Q x := by
  refine ⟨⟨fun tr st ls hr hns hrej => ?_, fun tr st hr => ?_, fun tr st hr hs => ?_⟩,
    fun r hf => ?_⟩
  · have hd := hr.budget (n := fails tr + ls.count false) (by omega) (h _)
    cases hd with
    | done _ hd => exact hns hd.2.1
    | step _ mid hs _ =>
      exact AllB_not_reject hrej hs.2.2 (by omega)
  · cases hr.budget (Nat.le_refl _) (h _) with
    | done _ hd => exact hd.1
    | step _ _ hs _ => exact hs.1
  · cases hr.budget (Nat.le_refl _) (h _) with
    | done _ hd => exact hd.2.2
    | step _ _ hb _ => exact absurd hs hb.2.1
  · by_cases hs : ∃ n, stop (r.st n)
    · exact hs
    · have hs' : ∀ n, ¬ stop (r.st n) := fun n h => hs ⟨n, h⟩
      obtain ⟨K, hK⟩ := hf
      have hK' : ∀ n, r.fails n ≤ K := fun n => hK n fun m _ => hs' m
      suffices hc : ∀ y, Eventually (BStep M R e stop I) (fun y => I y.1 ∧ (stop y.1 ∧ Q y.1)) y →
          ∀ j, y = (r.st j, K - r.fails j) → False from
        (hc _ (h K) 0 (by rw [r.zero]; rfl)).elim
      intro y hy
      induction hy with
      | done _ hd => intro j hj; subst hj; exact hs' j hd.2.1
      | step _ mid hst _ ih =>
        intro j hj
        subst hj
        have hfj : r.fails j + (r.lab j).count false ≤ K := hK' (j + 1)
        have := AllB_of_resolvesTo (r.step j fun m _ => hs' m) hst.2.2 (by omega)
        refine ih _ this (j + 1) ?_
        simp only [Run.fails]
        congr 1
        omega

end Adequacy

/-! ## Budget transport

Guarded budgeted segments (`Always` over the budgeted step, a first-stop guard) whose final
predicate is over the state and the budget left. A retry body ends at its stop or back at its
loop head with less budget, so the final predicate is not the guard. -/

section Transport

variable {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop I : Kraken.MachineState M.Data → Prop}

/-- A predicate over (state, budget) closed under lowering the budget. -/
def DownClosed {S : Type} (Φ : S × Nat → Prop) : Prop :=
  ∀ x n m, m ≤ n → Φ (x, n) → Φ (x, m)

theorem DownClosed.of_state {S : Type} (Q : S → Prop) : DownClosed (fun y : S × Nat => Q y.1) :=
  fun _ _ _ _ h => h

theorem DownClosed.or {S : Type} {Φ Ψ : S × Nat → Prop} (h₁ : DownClosed Φ) (h₂ : DownClosed Ψ) :
    DownClosed (fun y => Φ y ∨ Ψ y) :=
  fun x n m hmn h => h.elim (fun h => .inl (h₁ x n m hmn h)) (fun h => .inr (h₂ x n m hmn h))

theorem DownClosed.and {S : Type} {Φ Ψ : S × Nat → Prop} (h₁ : DownClosed Φ) (h₂ : DownClosed Ψ) :
    DownClosed (fun y => Φ y ∧ Ψ y) :=
  fun x n m hmn h => ⟨h₁ x n m hmn h.1, h₂ x n m hmn h.2⟩

theorem DownClosed.lt {S : Type} (k : Nat) : DownClosed (fun y : S × Nat => y.2 < k) :=
  fun _ _ _ hmn h => Nat.lt_of_le_of_lt hmn h

/-- **A guarded budgeted segment holds at every smaller budget**, for a down-closed final
predicate. -/
theorem Always.budget_anti {Φ : Kraken.MachineState M.Data × Nat → Prop} (hΦ : DownClosed Φ)
    {x : Kraken.MachineState M.Data} {n m : Nat} (hmn : m ≤ n)
    (h : Always (fun y : Kraken.MachineState M.Data × Nat => I y.1)
      (fun y P => ¬ stop y.1 ∧ budget M R e y P) Φ (x, n)) :
    Always (fun y : Kraken.MachineState M.Data × Nat => I y.1)
      (fun y P => ¬ stop y.1 ∧ budget M R e y P) Φ (x, m) := by
  unfold Always at h ⊢
  suffices H : ∀ y, Eventually (fun (y : Kraken.MachineState M.Data × Nat) P =>
      I y.1 ∧ (¬ stop y.1 ∧ budget M R e y P)) (fun y => I y.1 ∧ Φ y) y →
      ∀ m, m ≤ y.2 → Eventually (fun (y : Kraken.MachineState M.Data × Nat) P =>
        I y.1 ∧ (¬ stop y.1 ∧ budget M R e y P)) (fun y => I y.1 ∧ Φ y) (y.1, m) from
    H _ h m hmn
  intro y hy
  induction hy with
  | done y hy => intro m hm; exact .done _ ⟨hy.1, hΦ _ _ _ hm hy.2⟩
  | step y P hs _ ih =>
    intro m hm
    refine .step _ (fun z => ∃ n', z.2 ≤ n' ∧ P (z.1, n')) ⟨hs.1, hs.2.1, AllB_anti hm hs.2.2⟩ ?_
    rintro z ⟨n', hz, hP⟩
    exact ih _ hP _ hz

/-- **One guarded budgeted step** at a positive-size directive (L3): its `interp` under the
budget, into the segment's continuations. -/
theorem Always.budget_at (R : Resolver M) {p : M.Prog} [l : WellFormedLayout p] {k : Nat}
    {d : Kraken.Directive M.A.Instr M.A.Const} (hd : p[k]? = some d) (hpos : 0 < l.size k)
    {Φ : Kraken.MachineState M.Data × Nat → Prop} {s : M.Data} {n : Nat}
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    (h : AllB (interp p.toExecutable.labels R d s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)) n
      (Always (fun y : Kraken.MachineState M.Data × Nat => I y.1)
        (fun y P => ¬ stop y.1 ∧ budget M R p.toExecutable y P) Φ)) :
    Always (fun y : Kraken.MachineState M.Data × Nat => I y.1)
      (fun y P => ¬ stop y.1 ∧ budget M R p.toExecutable y P) Φ
      (⟨s, p.toExecutable.addrOf k⟩, n) :=
  .step _ _ ⟨hI, hns, by
    show AllB (eff _ _ _) n _
    rw [EffectMachine.eff_at R hd hpos s]
    exact h⟩ fun _ h => h

/-- **One guarded step from its `Effects.All`**: every outcome satisfies `Q`, and the segment
continues from each at the same budget; the budget the step leaves is at most `n`, which a
down-closed final predicate absorbs. -/
theorem Always.budget_at_all (R : Resolver M) {p : M.Prog} [l : WellFormedLayout p] {k : Nat}
    {d : Kraken.Directive M.A.Instr M.A.Const} (hd : p[k]? = some d) (hpos : 0 < l.size k)
    {Φ : Kraken.MachineState M.Data × Nat → Prop} (hΦ : DownClosed Φ) {s : M.Data} {n : Nat}
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hns : ¬ stop ⟨s, p.toExecutable.addrOf k⟩)
    {Q : Kraken.MachineState M.Data → Prop}
    (hall : (interp p.toExecutable.labels R d s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All Q)
    (h : ∀ st, Q st → Always (fun y : Kraken.MachineState M.Data × Nat => I y.1)
        (fun y P => ¬ stop y.1 ∧ budget M R p.toExecutable y P) Φ (st, n)) :
    Always (fun y : Kraken.MachineState M.Data × Nat => I y.1)
      (fun y P => ¬ stop y.1 ∧ budget M R p.toExecutable y P) Φ
      (⟨s, p.toExecutable.addrOf k⟩, n) :=
  Always.budget_at R hd hpos hI hns
    (AllB_mono (fun y hy => Always.budget_anti hΦ hy.2 (h y.1 hy.1)) (AllB_of_All hall n))

end Transport

end VerifiedAsm
