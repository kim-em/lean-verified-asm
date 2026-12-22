/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.OmniSemantics
public import VerifiedAsm.Linked

/-!
# Effect-backed machines and raw runs

Kraken's step relation is `Effects.All` of the effect tree a step produces: a property holds of
every result when it holds of every resolution of every choice (`undefined`, and a
store-exclusive's labelled outcome `exclusive_pass`), and fails at every fault. That is enough
for total contracts (`Verified`, `Linked`), which are `Eventually` derivations. A block that
retries a store-exclusive is not total: the environment may fail the store forever. Its contract
is a guarantee about the **raw runs** of the effect tree, the sequences of its resolutions, under
a rely about the labels they pass. This module defines them.

* **One step.** `ResolvesTo t ls o`: one resolution of the effect tree `t`, passing the
  `exclusive_pass` labels `ls` (in order) and ending in `o`, a next state or a terminal
  `reject` (`IsReject`: every fault constructor, `unimplemented`, `halt`, `nonmem_load` and
  `nonmem_store`). It follows `Effects.All` exactly: `require_*` nodes are traversed without a
  permission check, and `undefined` branches with no label (`all_iff_resolvesTo`).
* **The machine.** `EffectMachine M` is what raw runs need of a machine `M`: its step's effect
  tree linked against a resolver (`eff`, with `step_eq : stepWith R e st P ↔ (eff R e st).All P`),
  and four laws, stated on
  effects so that they apply to raw runs as well as to `Eventually`:
  - **L1** (`eff_mono`), effect equality at covered pcs: where `q`'s directives are a
    label-closed `p`'s after zero-size ones, `p` and `q` linked against the same resolver have
    the same effects;
  - **L2** (`eff_inert`), the inert step: where `p` has only zero-size directives (outside its
    code, at its end, inside an instruction), the step stutters;
  - **L3** (`eff_at`), a positive-size directive's step is its `interp`;
  - **L4** (`eff_of_free`), resolver independence of `ResolverFree` code.

  The zero-step law **L3₀** (a zero-size directive at `k` is at the address of `k + 1`, so it
  adds no step) is a layout fact, `addrOf_succ_of_size_zero`, not a law. The instances are
  `AArch64Asm.effectMachine` and `X86Asm.effectMachine`.
* **Runs.** `Reach M R e stop x tr st`: a finite raw prefix of `e` linked against `R`, from `x`
  to `st`, whose states before `st` are not stops; `tr` lists each transition's source state and
  labels, so a proof can state invariants of trace segments and count failures on the same trace
  (`fails`). A `Run` is an infinite raw run **cut at its first stop**: its transitions are
  constrained only until the first stop. `Run.FinFail` is the rely: the run's first-stop segment passes finitely many
  `false` labels.
* **Guarantees.** `Safe` (no rejection on any prefix of the first-stop segment, an invariant at
  each of its states, the postcondition at the first stop), `Live` (every run satisfying
  `FinFail` reaches a stop) and `Confined` (before the first stop the pc stays inside a set of
  addresses). `Guarantee` is `Safe ∧ Live`. A run that ends in a rejection is not a `Run`;
  `Safe.no_reject` excludes those, so together they cover every maximal run.

The generic theorems:
* `confined_of_live`: confinement is a consequence of liveness, where every state outside stutters
  (L2, for a fragment's own executable). An escaped state would stutter forever, with finitely
  many failures.
* `Guarantee.transfer`: a guarantee moves to another executable with the same effects inside, given
  confinement; `Guarantee.lift` is the case of a fragment's own executable and a unit it
  embeds in (`Embeds`, which L1 gives for a label-closed fragment: `Embeds.of_sub`).
* `Guarantee.seq`: sequencing at the first stop of a raw first part, with the continuation chosen
  from the state the first part stops in. `Reach.split` is its trace split.
* `Guarantee.always_then`: a guarded `Always` prefix (its steps raw steps from states that are not
  the outer stop), with its own final predicate, then a continuation chosen from the prefix's
  actual exit state. `Reach.split_always` and `Run.exit_always` keep the prefix's visited states
  and labels. `Guarantee.ofAlways` is the case with no continuation: a guarded total derivation.
-/

open Kraken (Layout WellFormedLayout)

@[expose] public section

namespace VerifiedAsm

/-! ## Resolving one effect tree -/

/-- How one resolution of an effect tree ends: a next state, or a terminal rejection. -/
inductive Outcome (Data : Type) where
  | next (st : Kraken.MachineState Data)
  | reject

/-- The leaves that `Effects.All` maps to `False`: every fault constructor, `unimplemented`,
`halt`, `nonmem_load` and `nonmem_store`. -/
def IsReject {Data : Type} : Kraken.Effects Data → Prop
  | .unimplemented _ | .gp_unaligned .. | .divide_error | .invalid_opcode | .halt
  | .unaligned_sp _ | .alignment_fault .. | .data_abort .. | .breakpoint _ | .pac_fail
  | .nonmem_load .. | .nonmem_store .. => True
  | _ => False

/-- `ResolvesTo t ls o`: one resolution of `t`, passing the `exclusive_pass` labels `ls` in
order, and ending in `o`. It follows `Effects.All`: `require_*` nodes are traversed, `undefined`
branches with no label, `exclusive_pass` with its label. -/
inductive ResolvesTo {Data : Type} : Kraken.Effects Data → List Bool → Outcome Data → Prop
  | done (st : Kraken.MachineState Data) : ResolvesTo (.done st) [] (.next st)
  | reject {t : Kraken.Effects Data} : IsReject t → ResolvesTo t [] .reject
  | undefined {α : Type} [Kraken.NondetSupportingType α] {k : α → Kraken.Effects Data}
      {ls : List Bool} {o : Outcome Data} (v : α) :
      ResolvesTo (k v) ls o → ResolvesTo (.undefined k) ls o
  | pass {k : Bool → Kraken.Effects Data} {ls : List Bool} {o : Outcome Data} (b : Bool) :
      ResolvesTo (k b) ls o → ResolvesTo (.exclusive_pass k) (b :: ls) o
  | read {span} {k : Unit → Kraken.Effects Data} {ls : List Bool} {o : Outcome Data} :
      ResolvesTo (k ()) ls o → ResolvesTo (.require_read_access span k) ls o
  | write {span} {k : Unit → Kraken.Effects Data} {ls : List Bool} {o : Outcome Data} :
      ResolvesTo (k ()) ls o → ResolvesTo (.require_write_access span k) ls o
  | exec {span} {k : Unit → Kraken.Effects Data} {ls : List Bool} {o : Outcome Data} :
      ResolvesTo (k ()) ls o → ResolvesTo (.require_exec_access span k) ls o

theorem IsReject.not_all {Data : Type} {t : Kraken.Effects Data} (h : IsReject t)
    {P : Kraken.MachineState Data → Prop} : ¬ t.All P := by
  cases t <;> simp_all [IsReject, Kraken.Effects.All]

/-- Every resolution of a tree whose results all satisfy `P` ends in a state satisfying `P`. -/
theorem ResolvesTo.sound {Data : Type} {t : Kraken.Effects Data} {ls : List Bool}
    {o : Outcome Data} (h : ResolvesTo t ls o) {P : Kraken.MachineState Data → Prop}
    (hall : t.All P) : ∃ st, o = .next st ∧ P st := by
  induction h with
  | done st => exact ⟨st, rfl, hall⟩
  | reject hr => exact absurd hall hr.not_all
  | undefined v _ ih => exact ih (hall v)
  | pass b _ ih => exact ih (hall b)
  | read _ ih => exact ih hall
  | write _ ih => exact ih hall
  | exec _ ih => exact ih hall

/-- A resolution of a tree all of whose results satisfy `P` is not a rejection. -/
theorem ResolvesTo.not_reject {Data : Type} {t : Kraken.Effects Data} {ls : List Bool}
    (h : ResolvesTo t ls .reject) {P : Kraken.MachineState Data → Prop} (hall : t.All P) :
    False := by
  obtain ⟨_, he, _⟩ := h.sound hall
  cases he

/-- The next state of a resolution of a tree all of whose results satisfy `P` satisfies `P`. -/
theorem ResolvesTo.next_of_all {Data : Type} {t : Kraken.Effects Data} {ls : List Bool}
    {st : Kraken.MachineState Data} (h : ResolvesTo t ls (.next st))
    {P : Kraken.MachineState Data → Prop} (hall : t.All P) : P st := by
  obtain ⟨_, he, hp⟩ := h.sound hall
  cases he
  exact hp

/-- **Adequacy**: `All` is "every resolution ends in a next state satisfying `P`". -/
theorem all_iff_resolvesTo {Data : Type} (t : Kraken.Effects Data)
    (P : Kraken.MachineState Data → Prop) :
    t.All P ↔ ∀ ls o, ResolvesTo t ls o → ∃ st, o = .next st ∧ P st := by
  refine ⟨fun h _ _ hr => hr.sound h, fun h => ?_⟩
  induction t with
  | done st =>
    obtain ⟨_, he, hp⟩ := h _ _ (.done st)
    cases he
    exact hp
  | undefined k ih => exact fun v => ih v fun ls o hr => h ls o (.undefined v hr)
  | exclusive_pass k ih => exact fun b => ih b fun ls o hr => h _ o (.pass b hr)
  | require_read_access _ k ih => exact ih () fun ls o hr => h ls o (.read hr)
  | require_write_access _ k ih => exact ih () fun ls o hr => h ls o (.write hr)
  | require_exec_access _ k ih => exact ih () fun ls o hr => h ls o (.exec hr)
  | _ =>
    obtain ⟨_, he, _⟩ := h _ _ (.reject (by simp [IsReject]))
    cases he

/-- **A tree all of whose results satisfy `P` has a resolution**, to a next state satisfying `P`
(every choice type is inhabited, by `NondetSupportingType.from_hash`): so a raw run exists from
every state where the step holds. -/
theorem ResolvesTo.exists_of_all {Data : Type} {t : Kraken.Effects Data}
    {P : Kraken.MachineState Data → Prop} (h : t.All P) :
    ∃ ls st, ResolvesTo t ls (.next st) ∧ P st := by
  induction t with
  | done st => exact ⟨[], st, .done st, h⟩
  | undefined k ih =>
    obtain ⟨ls, st, hr, hp⟩ := ih (Kraken.NondetSupportingType.from_hash 0) (h _)
    exact ⟨ls, st, .undefined _ hr, hp⟩
  | exclusive_pass k ih =>
    obtain ⟨ls, st, hr, hp⟩ := ih true (h true)
    exact ⟨true :: ls, st, .pass true hr, hp⟩
  | require_read_access _ k ih =>
    obtain ⟨ls, st, hr, hp⟩ := ih () h
    exact ⟨ls, st, .read hr, hp⟩
  | require_write_access _ k ih =>
    obtain ⟨ls, st, hr, hp⟩ := ih () h
    exact ⟨ls, st, .write hr, hp⟩
  | require_exec_access _ k ih =>
    obtain ⟨ls, st, hr, hp⟩ := ih () h
    exact ⟨ls, st, .exec hr, hp⟩
  | _ => simp [Kraken.Effects.All] at h

/-- The only resolution of `done st`. -/
theorem ResolvesTo.done_inv {Data : Type} {st : Kraken.MachineState Data} {ls : List Bool}
    {o : Outcome Data} (h : ResolvesTo (.done st) ls o) : ls = [] ∧ o = .next st := by
  cases h with
  | done => exact ⟨rfl, rfl⟩
  | reject hr => exact absurd hr (by simp [IsReject])

/-! ## Effect-backed machines -/

open ResolverMachine

/-- A machine whose step is `Effects.All` of an effect tree, with the layout laws L1–L4 (see the
module docstring). -/
class EffectMachine (M : Machine) [ResolverMachine M] where
  /-- The effect tree of one step of `e` linked against `R`, from `st`. -/
  eff : Resolver M → Kraken.Executable M.A.Instr M.A.Const → Kraken.MachineState M.Data →
    Kraken.Effects M.Data
  step_eq : ∀ R e st P, stepWith R e st P ↔ (eff R e st).All P
  /-- **L1**: effect equality at covered pcs, under one resolver. -/
  eff_mono : ∀ (R : Resolver M) {p q : M.Prog} [Layout p] [Layout q],
    p.toExecutable.labels ⊆ q.toExecutable.labels → M.Closed p →
    ∀ st : Kraken.MachineState M.Data,
      Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress st.pc)
        (p.toExecutable.directivesAtAddress st.pc) →
      eff R q.toExecutable st = eff R p.toExecutable st
  /-- **L2**: the inert step. -/
  eff_inert : ∀ (R : Resolver M) {p : M.Prog} [Layout p] (st : Kraken.MachineState M.Data),
    Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress st.pc) [] →
      eff R p.toExecutable st = .done st
  /-- **L3**: one positive-size directive. -/
  eff_at : ∀ (R : Resolver M) {p : M.Prog} [l : WellFormedLayout p] {k : Nat}
    {d : Kraken.Directive M.A.Instr M.A.Const}, p[k]? = some d → 0 < l.size k →
    ∀ s : M.Data, eff R p.toExecutable ⟨s, p.toExecutable.addrOf k⟩ =
      interp p.toExecutable.labels R d s ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)
  /-- **L4**: resolver independence. -/
  eff_of_free : ∀ (R : Resolver M) (p : M.Prog) [Layout p], ResolverFree M p →
    eff R p.toExecutable = eff (resolver p.toExecutable) p.toExecutable

export EffectMachine (eff)

/-- **L3₀**, the zero-step law: a zero-size directive at `k` has the address of `k + 1`, so it
adds no step to a run. A layout fact (Kraken's `addrOf_succ`). -/
theorem addrOf_succ_of_size_zero {Instr Const : Type} {p : Kraken.Program Instr Const}
    [l : Layout p] {k : Nat} (hk : k < p.length) (hz : l.size k = 0) :
    p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
  have hc : p.toExecutable.program[k]? =
      some { directive := p[k], size := l.size k } := by
    simp [Kraken.Layout.apply_getElem?, List.getElem?_eq_getElem hk]
  rw [p.toExecutable.addrOf_succ hc, hz]
  simp

variable {M : Machine} [ResolverMachine M] [EffectMachine M]

/-- L1 at a `Sub` placement. -/
theorem eff_of_sub (R : Resolver M) {p W : M.Prog} {_ : Layout p} {_ : Layout W} {i : Nat}
    (hsub : Sub p W i) (hcl : M.Closed p) {st : Kraken.MachineState M.Data}
    (hpc : Kraken.Program.ContainsAddr p st.pc) :
    eff R W.toExecutable st = eff R p.toExecutable st :=
  EffectMachine.eff_mono R hsub.labels hcl st (hsub.dirs st.pc hpc)

/-- L2 outside `p`'s code. -/
theorem eff_outside (R : Resolver M) {p : M.Prog} [Layout p] {st : Kraken.MachineState M.Data}
    (hpc : ¬ Kraken.Program.ContainsAddr p st.pc) :
    eff R p.toExecutable st = .done st :=
  EffectMachine.eff_inert R st (zeroSizePrefix_nil_of_not_containsAddr hpc)

/-- A step is `All` of the effects (`step_eq`), read as resolutions. -/
theorem step_next {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {st st' : Kraken.MachineState M.Data}
    {P : Kraken.MachineState M.Data → Prop} {ls : List Bool} (h : stepWith R e st P)
    (hr : ResolvesTo (eff R e st) ls (.next st')) : P st' :=
  hr.next_of_all ((EffectMachine.step_eq R e st P).mp h)

theorem step_not_reject {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {st : Kraken.MachineState M.Data} {P : Kraken.MachineState M.Data → Prop} {ls : List Bool}
    (h : stepWith R e st P) (hr : ResolvesTo (eff R e st) ls .reject) : False :=
  hr.not_reject ((EffectMachine.step_eq R e st P).mp h)

/-! ## Raw runs -/

variable (M) in
/-- `Reach M R e stop x tr st`: a finite raw prefix from `x` to `st`, every state before `st` not
a stop (`st` may be one). `tr` lists each transition's source state and labels, in order. -/
inductive Reach (R : Resolver M) (e : Kraken.Executable M.A.Instr M.A.Const)
    (stop : Kraken.MachineState M.Data → Prop) (x : Kraken.MachineState M.Data) :
    List (Kraken.MachineState M.Data × List Bool) → Kraken.MachineState M.Data → Prop
  | refl : Reach R e stop x [] x
  | step {tr : List (Kraken.MachineState M.Data × List Bool)} {st st' : Kraken.MachineState M.Data}
      {ls : List Bool} : Reach R e stop x tr st → ¬ stop st →
      ResolvesTo (eff R e st) ls (.next st') → Reach R e stop x (tr ++ [(st, ls)]) st'

/-- The number of `false` labels a trace passes. -/
def fails {S : Type} (tr : List (S × List Bool)) : Nat :=
  (tr.map fun p => p.2.count false).sum

@[simp] theorem fails_nil {S : Type} : fails ([] : List (S × List Bool)) = 0 := rfl

@[simp] theorem fails_append {S : Type} (a b : List (S × List Bool)) :
    fails (a ++ b) = fails a + fails b := by
  simp [fails]

@[simp] theorem fails_singleton {S : Type} (s : S) (ls : List Bool) :
    fails [(s, ls)] = ls.count false := by
  simp [fails]

variable (M) in
/-- A raw run from `x`, **cut at its first stop**: infinite, or reaching a stop, after which `st`
and `lab` are unconstrained. -/
structure Run (R : Resolver M) (e : Kraken.Executable M.A.Instr M.A.Const)
    (stop : Kraken.MachineState M.Data → Prop) (x : Kraken.MachineState M.Data) where
  st : Nat → Kraken.MachineState M.Data
  lab : Nat → List Bool
  zero : st 0 = x
  step : ∀ n, (∀ m ≤ n, ¬ stop (st m)) → ResolvesTo (eff R e (st n)) (lab n) (.next (st (n + 1)))

namespace Run

variable {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop}
  {x : Kraken.MachineState M.Data}

/-- The number of `false` labels on the first `n` transitions. -/
def fails (r : Run M R e stop x) : Nat → Nat
  | 0 => 0
  | n + 1 => r.fails n + (r.lab n).count false

/-- **The rely**: the first-stop segment passes finitely many `false` labels. -/
def FinFail (r : Run M R e stop x) : Prop :=
  ∃ K, ∀ n, (∀ m < n, ¬ stop (r.st m)) → r.fails n ≤ K

theorem fails_mono (r : Run M R e stop x) {m n : Nat} (h : m ≤ n) : r.fails m ≤ r.fails n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
    · rw [h]; exact Nat.le_refl _

/-- Runs with the same labels fail the same, whatever their executables and stops. -/
theorem fails_eq {R' : Resolver M} {e' : Kraken.Executable M.A.Instr M.A.Const}
    {stop' : Kraken.MachineState M.Data → Prop} {x' : Kraken.MachineState M.Data}
    (r : Run M R e stop x) (r' : Run M R' e' stop' x') (h : ∀ n, r.lab n = r'.lab n) :
    ∀ n, r.fails n = r'.fails n
  | 0 => rfl
  | n + 1 => by rw [Run.fails, Run.fails, fails_eq r r' h n, h n]

/-- The trace of the first `n` transitions. -/
def trace (r : Run M R e stop x) (n : Nat) : List (Kraken.MachineState M.Data × List Bool) :=
  (List.range n).map fun m => (r.st m, r.lab m)

theorem fails_trace (r : Run M R e stop x) (n : Nat)
    : VerifiedAsm.fails (r.trace n) = r.fails n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [trace, List.range_succ, Run.fails, ← ih, VerifiedAsm.fails]

/-- A run's prefix before its first stop is a `Reach`, with the run's trace. -/
theorem reach (r : Run M R e stop x) : ∀ n, (∀ m < n, ¬ stop (r.st m)) →
    Reach M R e stop x (r.trace n) (r.st n)
  | 0, _ => by rw [r.zero]; exact .refl
  | n + 1, h => by
    have := (r.reach n fun m hm => h m (by omega)).step (h n (by omega))
      (r.step n fun m hm => h m (by omega))
    simpa [trace, List.range_succ] using this

/-- The run from its `k`-th state, when no earlier state is a stop. -/
def drop (r : Run M R e stop x) (k : Nat) (hk : ∀ m < k, ¬ stop (r.st m)) :
    Run M R e stop (r.st k) where
  st n := r.st (n + k)
  lab n := r.lab (n + k)
  zero := by simp
  step n hn := by
    have := r.step (n + k) fun m hm => by
      by_cases hmk : m < k
      · exact hk m hmk
      · have := hn (m - k) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at this
    rwa [Nat.add_right_comm] at this

theorem fails_drop (r : Run M R e stop x) (k : Nat) (hk : ∀ m < k, ¬ stop (r.st m)) (n : Nat) :
    (r.drop k hk).fails n + r.fails k = r.fails (n + k) := by
  induction n with
  | zero => simp [Run.fails]
  | succ n ih =>
    simp only [Run.fails, drop, Nat.add_right_comm n 1 k] at ih ⊢
    omega

theorem FinFail.drop {r : Run M R e stop x} (h : r.FinFail) (k : Nat)
    (hk : ∀ m < k, ¬ stop (r.st m)) : (r.drop k hk).FinFail := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun n hn => ?_⟩
  have := hK (n + k) fun m hm => by
    by_cases hmk : m < k
    · exact hk m hmk
    · have := hn (m - k) (by omega)
      simp only [Run.drop] at this
      rwa [Nat.sub_add_cancel (by omega)] at this
  have := r.fails_drop k hk n
  omega

/-- `st` followed by the run `r` from its successor. -/
def cons {st st' : Kraken.MachineState M.Data} {ls : List Bool} (r : Run M R e stop st')
    (_h0 : ¬ stop st) (h : ResolvesTo (eff R e st) ls (.next st')) : Run M R e stop st where
  st n := match n with
    | 0 => st
    | n + 1 => r.st n
  lab n := match n with
    | 0 => ls
    | n + 1 => r.lab n
  zero := rfl
  step n hn := match n with
    | 0 => by simpa [r.zero] using h
    | n + 1 => r.step n fun m hm => hn (m + 1) (by omega)

theorem fails_cons {st st' : Kraken.MachineState M.Data} {ls : List Bool} (r : Run M R e stop st')
    (h0 : ¬ stop st) (h : ResolvesTo (eff R e st) ls (.next st')) (n : Nat) :
    (r.cons h0 h).fails (n + 1) = ls.count false + r.fails n := by
  induction n with
  | zero => simp [Run.fails, cons]
  | succ n ih =>
    rw [Run.fails, ih]
    simp only [Run.fails, cons]
    omega

/-- The run that stays at `st` forever, at a state that stutters. -/
def const (st : Kraken.MachineState M.Data) (h : eff R e st = .done st) : Run M R e stop st where
  st _ := st
  lab _ := []
  zero := rfl
  step _ _ := by rw [h]; exact .done st

/-- The same run, cut at another stop, when that stop's absence up to `n` gives the first's. -/
def recast {stop' : Kraken.MachineState M.Data → Prop} (r : Run M R e stop x)
    (h : ∀ n, (∀ m ≤ n, ¬ stop' (r.st m)) → ∀ m ≤ n, ¬ stop (r.st m)) : Run M R e stop' x where
  st := r.st
  lab := r.lab
  zero := r.zero
  step n hn := r.step n (h n hn)

end Run

/-- **Safety**: from `x`, no prefix of the first-stop segment reaches a rejection, every state
of it satisfies `inv` (the last included), and its first stop satisfies `post`. -/
structure Safe (M : Machine) [ResolverMachine M] [EffectMachine M]
    (R : Resolver M) (e : Kraken.Executable M.A.Instr M.A.Const)
    (stop inv post : Kraken.MachineState M.Data → Prop)
    (x : Kraken.MachineState M.Data) : Prop where
  no_reject : ∀ tr st ls, Reach M R e stop x tr st → ¬ stop st →
    ¬ ResolvesTo (eff R e st) ls .reject
  inv : ∀ tr st, Reach M R e stop x tr st → inv st
  post : ∀ tr st, Reach M R e stop x tr st → stop st → post st

/-- **Liveness under the rely**: every run from `x` whose first-stop segment passes finitely many
`false` labels reaches a stop. -/
def Live (M : Machine) [ResolverMachine M] [EffectMachine M]
    (R : Resolver M) (e : Kraken.Executable M.A.Instr M.A.Const)
    (stop : Kraken.MachineState M.Data → Prop)
    (x : Kraken.MachineState M.Data) : Prop :=
  ∀ r : Run M R e stop x, r.FinFail → ∃ n, stop (r.st n)

/-- **Confinement**: before its first stop, a run from `x` stays at pcs satisfying `inside`. -/
def Confined (M : Machine) [ResolverMachine M] [EffectMachine M]
    (R : Resolver M) (e : Kraken.Executable M.A.Instr M.A.Const)
    (stop : Kraken.MachineState M.Data → Prop)
    (inside : Int64 → Prop) (x : Kraken.MachineState M.Data) : Prop :=
  ∀ tr st, Reach M R e stop x tr st → ¬ stop st → inside st.pc

/-- The raw guarantees: `Safe` and `Live`. -/
structure Guarantee (M : Machine) [ResolverMachine M] [EffectMachine M]
    (R : Resolver M) (e : Kraken.Executable M.A.Instr M.A.Const)
    (stop inv post : Kraken.MachineState M.Data → Prop)
    (x : Kraken.MachineState M.Data) : Prop where
  safe : Safe M R e stop inv post x
  live : Live M R e stop x

/-- **Guarding a total derivation at its stops**: when every step from a stop stutters, a
derivation needs no step from a stop. -/
theorem Eventually.guard {State : Type} {T : State → @Post State → Prop} {stop Q : State → Prop}
    {x : State} (hinert : ∀ st P, stop st → T st P → P st) (h : Eventually T Q x) :
    Eventually (fun st P => ¬ stop st ∧ T st P) Q x := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hs _ ih =>
    by_cases hst : stop s
    · exact ih s (hinert s mid hst hs)
    · exact .step s mid ⟨hst, hs⟩ ih

/-- The least witness. -/
theorem exists_first {p : Nat → Prop} (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m < n, ¬ p m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hm : ∃ m < n, p m
    · obtain ⟨m, hmn, hpm⟩ := hm
      exact ih m hmn hpm
    · exact ⟨n, hn, fun m hmn hpm => hm ⟨m, hmn, hpm⟩⟩

section Generic

variable {R R' : Resolver M} {e e' : Kraken.Executable M.A.Instr M.A.Const}
  {stop S₁ S₂ : Kraken.MachineState M.Data → Prop}
  {x : Kraken.MachineState M.Data}

/-- From a stop, the only prefix is the empty one. -/
theorem Reach.of_stop (hx : stop x) {tr : List (Kraken.MachineState M.Data × List Bool)}
    {st : Kraken.MachineState M.Data} (h : Reach M R e stop x tr st) : tr = [] ∧ st = x := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | step _ hns _ ih => exact absurd (ih.2 ▸ hx) hns

/-- Prepending a prefix to a run that never stops and fails finitely often. -/
theorem Reach.prepend {tr : List (Kraken.MachineState M.Data × List Bool)}
    {st : Kraken.MachineState M.Data} (h : Reach M R e stop x tr st) :
    ∀ r : Run M R e stop st, (∀ n, ¬ stop (r.st n)) → (∃ K, ∀ n, r.fails n ≤ K) →
      ∃ r' : Run M R e stop x, (∀ n, ¬ stop (r'.st n)) ∧ ∃ K, ∀ n, r'.fails n ≤ K := by
  induction h with
  | refl => exact fun r hr hK => ⟨r, hr, hK⟩
  | @step tr st st' ls _ hns hres ih =>
    intro r hr ⟨K, hK⟩
    refine ih (r.cons hns hres) (fun n => ?_) ⟨ls.count false + K, fun n => ?_⟩
    · cases n with
      | zero => exact hns
      | succ n => exact hr n
    · cases n with
      | zero => exact Nat.zero_le _
      | succ n => rw [Run.fails_cons]; have := hK n; omega

/-- **Confinement from liveness**: where every state outside stutters, a live run stays
inside before its first stop. -/
theorem confined_of_live {inside : Int64 → Prop}
    (hin : ∀ st : Kraken.MachineState M.Data, ¬ inside st.pc → eff R e st = .done st)
    (h : Live M R e stop x) : Confined M R e stop inside x := by
  intro tr st hr hns
  refine Classical.byContradiction fun hout => ?_
  obtain ⟨r, hrs, K, hK⟩ := hr.prepend (Run.const st (hin st hout)) (fun _ => hns)
    ⟨0, fun n => by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih => simpa [Run.fails, Run.const] using ih⟩
  obtain ⟨n, hn⟩ := h r ⟨K, fun n _ => hK n⟩
  exact hrs n hn

theorem Guarantee.weaken {inv post inv' post' : Kraken.MachineState M.Data → Prop}
    (h : Guarantee M R e stop inv post x) (hi : ∀ st, inv st → inv' st)
    (hp : ∀ st, inv st → post st → post' st) : Guarantee M R e stop inv' post' x :=
  ⟨⟨h.safe.no_reject, fun tr st hr => hi st (h.safe.inv tr st hr),
    fun tr st hr hs => hp st (h.safe.inv tr st hr) (h.safe.post tr st hr hs)⟩, h.live⟩

/-- Confinement, as part of the invariant. -/
theorem Guarantee.withConfined {inv post : Kraken.MachineState M.Data → Prop}
    {inside : Int64 → Prop} (h : Guarantee M R e stop inv post x)
    (hc : Confined M R e stop inside x) :
    Guarantee M R e stop (fun st => inv st ∧ (¬ stop st → inside st.pc)) post x :=
  ⟨⟨h.safe.no_reject, fun tr st hr => ⟨h.safe.inv tr st hr, hc tr st hr⟩, h.safe.post⟩, h.live⟩

/-- At a stop, every guarantee holds whose invariant and postcondition hold there. -/
theorem Guarantee.at_stop {inv post : Kraken.MachineState M.Data → Prop} (hx : stop x)
    (hi : inv x) (hp : post x) : Guarantee M R e stop inv post x := by
  refine ⟨⟨fun tr st ls hr hns => ?_, fun tr st hr => ?_, fun tr st hr _ => ?_⟩,
    fun r _ => ⟨0, by rw [r.zero]; exact hx⟩⟩
  · obtain ⟨-, rfl⟩ := hr.of_stop hx
    exact absurd hx hns
  · obtain ⟨-, rfl⟩ := hr.of_stop hx
    exact hi
  · obtain ⟨-, rfl⟩ := hr.of_stop hx
    exact hp

/-- **One step to a stop**: if the step from `x`, not a stop, leads only to `y`, a stop, then
`y` is reached and `post` holds there. -/
theorem Safe.post_of_step {inv post : Kraken.MachineState M.Data → Prop}
    {y : Kraken.MachineState M.Data} (h : Safe M R e stop inv post x) (hx : ¬ stop x)
    (hstep : stepWith R e x (· = y)) (hy : stop y) : post y := by
  obtain ⟨ls, st, hr, rfl⟩ :=
    ResolvesTo.exists_of_all ((EffectMachine.step_eq R e x _).mp hstep)
  exact h.post _ _ (.step .refl hx hr) hy

/-! ### Another executable with the same effects inside -/

section Transfer

variable {inside : Int64 → Prop}
  (hemb : ∀ st : Kraken.MachineState M.Data, inside st.pc → eff R' e' st = eff R e st)
  (hconf : Confined M R e stop inside x)
include hemb hconf

theorem Reach.transfer_of {tr : List (Kraken.MachineState M.Data × List Bool)}
    {st : Kraken.MachineState M.Data} (h : Reach M R' e' stop x tr st)
    : Reach M R e stop x tr st := by
  induction h with
  | refl => exact .refl
  | step _ hns hres ih =>
    exact ih.step hns (hemb _ (hconf _ _ ih hns) ▸ hres)

/-- **A guarantee moves to an executable with the same effects inside**, given confinement. -/
theorem Guarantee.transfer {inv post : Kraken.MachineState M.Data → Prop}
    (h : Guarantee M R e stop inv post x) : Guarantee M R' e' stop inv post x := by
  refine ⟨⟨fun tr st ls hr hns hrej => ?_, fun tr st hr => h.safe.inv tr st
    (Reach.transfer_of hemb hconf hr), fun tr st hr => h.safe.post tr st
    (Reach.transfer_of hemb hconf hr)⟩, fun r hf => ?_⟩
  · have hr' := Reach.transfer_of hemb hconf hr
    exact h.safe.no_reject tr st ls hr' hns (hemb _ (hconf _ _ hr' hns) ▸ hrej)
  · by_cases hs : ∃ n, stop (r.st n)
    · exact hs
    · have hs' : ∀ n, ¬ stop (r.st n) := fun n h => hs ⟨n, h⟩
      let r' : Run M R e stop x :=
        { st := r.st, lab := r.lab, zero := r.zero,
          step := fun n hn => by
            have hr := Reach.transfer_of hemb hconf (r.reach n fun m _ => hs' m)
            exact hemb _ (hconf _ _ hr (hs' n)) ▸ r.step n hn }
      obtain ⟨K, hK⟩ := hf
      exact h.live r' ⟨K, fun n hn => (Run.fails_eq r r' (fun _ => rfl) n) ▸ hK n hn⟩

end Transfer

/-! ### Sequencing at a first stop -/

/-- **The trace split at a first stop**: a prefix up to `S₂` is a prefix up to `S₁`, or one up
to a first `S₁` state `m` followed by a prefix from `m`. -/
theorem Reach.split {tr : List (Kraken.MachineState M.Data × List Bool)}
    {st : Kraken.MachineState M.Data} (h : Reach M R e S₂ x tr st) :
    Reach M R e S₁ x tr st ∨
      ∃ tr₁ m tr₂, tr = tr₁ ++ tr₂ ∧ Reach M R e S₁ x tr₁ m ∧ S₁ m ∧ Reach M R e S₂ m tr₂ st := by
  induction h with
  | refl => exact .inl .refl
  | @step tr st st' ls _ hns hres ih =>
    rcases ih with ih | ⟨tr₁, m, tr₂, rfl, h₁, hm, h₂⟩
    · by_cases h1 : S₁ st
      · exact .inr ⟨tr, st, [(st, ls)], rfl, ih, h1, by simpa using Reach.refl.step hns hres⟩
      · exact .inl (ih.step h1 hres)
    · exact .inr ⟨tr₁, m, tr₂ ++ [(st, ls)], by simp, h₁, hm, h₂.step hns hres⟩

/-- **Sequencing at the first stop of a raw first part**, with the continuation chosen from the
state the first part stops in. The phase premise: before its first stop, the first part's
states (which satisfy `I₁`) are not stops of the whole. -/
theorem Guarantee.seq {I₁ Q₁ : Kraken.MachineState M.Data → Prop}
    {J Q₂ : Kraken.MachineState M.Data → Kraken.MachineState M.Data → Prop}
    (h₁ : Guarantee M R e S₁ I₁ Q₁ x)
    (h₂ : ∀ m, S₁ m → I₁ m → Q₁ m → Guarantee M R e S₂ (J m) (Q₂ m) m)
    (hphase : ∀ st, I₁ st → ¬ S₁ st → ¬ S₂ st) :
    Guarantee M R e S₂ (fun st => I₁ st ∨ ∃ m, S₁ m ∧ Q₁ m ∧ J m st)
      (fun st => ∃ m, S₁ m ∧ Q₁ m ∧ Q₂ m st) x := by
  have hk : ∀ tr₁ m, Reach M R e S₁ x tr₁ m → S₁ m → Guarantee M R e S₂ (J m) (Q₂ m) m :=
    fun tr₁ m h hm => h₂ m hm (h₁.safe.inv _ _ h) (h₁.safe.post _ _ h hm)
  refine ⟨⟨fun tr st ls hr hns hrej => ?_, fun tr st hr => ?_, fun tr st hr hs => ?_⟩,
    fun r hf => ?_⟩
  · rcases hr.split (S₁ := S₁) with h | ⟨tr₁, m, tr₂, -, h₁', hm, h₂'⟩
    · by_cases h1 : S₁ st
      · exact (hk _ _ h h1).safe.no_reject [] st ls .refl hns hrej
      · exact h₁.safe.no_reject tr st ls h h1 hrej
    · exact (hk _ _ h₁' hm).safe.no_reject _ _ ls h₂' hns hrej
  · rcases hr.split (S₁ := S₁) with h | ⟨tr₁, m, tr₂, -, h₁', hm, h₂'⟩
    · exact .inl (h₁.safe.inv _ _ h)
    · exact .inr ⟨m, hm, h₁.safe.post _ _ h₁' hm, (hk _ _ h₁' hm).safe.inv _ _ h₂'⟩
  · rcases hr.split (S₁ := S₁) with h | ⟨tr₁, m, tr₂, -, h₁', hm, h₂'⟩
    · by_cases h1 : S₁ st
      · exact ⟨st, h1, h₁.safe.post _ _ h h1, (hk _ _ h h1).safe.post [] st .refl hs⟩
      · exact absurd hs (hphase st (h₁.safe.inv _ _ h) h1)
    · exact ⟨m, hm, h₁.safe.post _ _ h₁' hm, (hk _ _ h₁' hm).safe.post _ _ h₂' hs⟩
  · by_cases hs : ∃ n, S₂ (r.st n)
    · exact hs
    · have hs' : ∀ n, ¬ S₂ (r.st n) := fun n h => hs ⟨n, h⟩
      let r₁ : Run M R e S₁ x := r.recast fun n _ m _ => hs' m
      obtain ⟨K, hK⟩ := hf
      have hf₁ : r₁.FinFail :=
        ⟨K, fun n _ => (Run.fails_eq r r₁ (fun _ => rfl) n) ▸ hK n fun m _ => hs' m⟩
      obtain ⟨n₀, hn₀, hlt⟩ := exists_first (h₁.live r₁ hf₁)
      have hreach : Reach M R e S₁ x (r₁.trace n₀) (r.st n₀) := r₁.reach n₀ hlt
      obtain ⟨n', hn'⟩ := (hk _ _ hreach hn₀).live (r.drop n₀ fun m _ => hs' m)
        (Run.FinFail.drop ⟨K, hK⟩ n₀ fun m _ => hs' m)
      exact absurd hn' (hs' _)

/-! ### A guarded `Always` prefix, then a continuation -/

section Always

variable {I F : Kraken.MachineState M.Data → Prop}
  {T : Kraken.MachineState M.Data → @Post (Kraken.MachineState M.Data) → Prop}
  (hT : ∀ st P, T st P → ¬ stop st ∧ stepWith R e st P)
include hT

/-- **The trace split of a guarded `Always` prefix**: a raw prefix up to the outer stop is
still inside the prefix's derivation (`Always` holds at its last state, and `I` at every source
state), or it left the derivation at a state `m` satisfying `I` and the final predicate `F`,
with the prefix's visited states and labels `tr₁` (each satisfying `I`) kept, followed by a
prefix from `m`. -/
theorem Reach.split_always {tr : List (Kraken.MachineState M.Data × List Bool)}
    {st : Kraken.MachineState M.Data} (h : Reach M R e stop x tr st) (hpre : Always I T F x) :
    (Always I T F st ∧ ∀ p ∈ tr, I p.1) ∨
      ∃ tr₁ m tr₂, tr = tr₁ ++ tr₂ ∧ Reach M R e stop x tr₁ m ∧ (∀ p ∈ tr₁, I p.1) ∧ I m ∧ F m ∧
        Reach M R e stop m tr₂ st := by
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
          exact hst.1
    · exact .inr ⟨tr₁, m, tr₂ ++ [(st, ls)], by simp, h₁, hI₁, hIm, hFm, h₂.step hns hres⟩

/-- **A run that never stops leaves a guarded `Always` prefix**: at some index `n`, at a state
satisfying `I` and `F`, every earlier state satisfying `I`. -/
theorem Run.exit_always (r : Run M R e stop x) (hns : ∀ n, ¬ stop (r.st n))
    (hpre : Always I T F x) :
    ∃ n, I (r.st n) ∧ F (r.st n) ∧ ∀ m < n, I (r.st m) := by
  suffices h : ∀ y, Always I T F y → ∀ j, y = r.st j → (∀ m < j, I (r.st m)) →
      ∃ n, I (r.st n) ∧ F (r.st n) ∧ ∀ m < n, I (r.st m) from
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
      · exact hst.1

/-- **A guarded `Always` prefix, then a continuation chosen from its exit state.** The prefix's
steps are raw steps from states that are not the outer stop (`hT`); it ends in `F`, which need
not be a stop. From every state the prefix can end in, the continuation's guarantee. -/
theorem Guarantee.always_then {J Q : Kraken.MachineState M.Data → Kraken.MachineState M.Data → Prop}
    (hpre : Always I T F x) (hk : ∀ m, I m → F m → Guarantee M R e stop (J m) (Q m) m) :
    Guarantee M R e stop (fun st => I st ∨ ∃ m, I m ∧ F m ∧ J m st)
      (fun st => ∃ m, I m ∧ F m ∧ Q m st) x := by
  refine ⟨⟨fun tr st ls hr hns hrej => ?_, fun tr st hr => ?_, fun tr st hr hs => ?_⟩,
    fun r hf => ?_⟩
  · rcases hr.split_always hT hpre with ⟨hA, -⟩ | ⟨tr₁, m, tr₂, -, -, -, hIm, hFm, h₂⟩
    · cases hA with
      | done _ hd => exact (hk st hd.1 hd.2).safe.no_reject [] st ls .refl hns hrej
      | step _ mid hst _ => exact step_not_reject (hT st mid hst.2).2 hrej
    · exact (hk m hIm hFm).safe.no_reject _ _ ls h₂ hns hrej
  · rcases hr.split_always hT hpre with ⟨hA, -⟩ | ⟨tr₁, m, tr₂, -, -, -, hIm, hFm, h₂⟩
    · exact .inl (Always.init hA)
    · exact .inr ⟨m, hIm, hFm, (hk m hIm hFm).safe.inv _ _ h₂⟩
  · rcases hr.split_always hT hpre with ⟨hA, -⟩ | ⟨tr₁, m, tr₂, -, -, -, hIm, hFm, h₂⟩
    · cases hA with
      | done _ hd => exact ⟨st, hd.1, hd.2, (hk st hd.1 hd.2).safe.post [] st .refl hs⟩
      | step _ mid hst _ => exact absurd hs (hT st mid hst.2).1
    · exact ⟨m, hIm, hFm, (hk m hIm hFm).safe.post _ _ h₂ hs⟩
  · by_cases hs : ∃ n, stop (r.st n)
    · exact hs
    · have hs' : ∀ n, ¬ stop (r.st n) := fun n h => hs ⟨n, h⟩
      obtain ⟨n, hIn, hFn, -⟩ := r.exit_always hT hs' hpre
      obtain ⟨n', hn'⟩ := (hk _ hIn hFn).live (r.drop n fun m _ => hs' m)
        (hf.drop n fun m _ => hs' m)
      exact absurd hn' (hs' _)

/-- **A guarded total derivation** gives the raw guarantees, with no rely. -/
theorem Guarantee.ofAlways {Q : Kraken.MachineState M.Data → Prop}
    (h : Always I T (fun st => stop st ∧ Q st) x) : Guarantee M R e stop I Q x :=
  (Guarantee.always_then hT h (J := fun m st => st = m) (Q := fun m st => st = m)
    fun _ _ hFm => Guarantee.at_stop hFm.1 rfl rfl).weaken
    (fun _ h => h.elim id fun ⟨_, hIm, _, he⟩ => he ▸ hIm)
    (fun _ _ ⟨_, _, hFm, he⟩ => he ▸ hFm.2)

end Always

end Generic

/-! ## Fragments in a unit -/

open Kraken (Program) in
/-- **`p` embeds in `W`**: under every resolver, the step of `W` at an address of `p`'s code has
`p`'s effects. L1 gives it for a label-closed part (`Embeds.of_sub`); it is the evidence that
sequencing and lifting need. -/
def Embeds (M : Machine) [ResolverMachine M] [EffectMachine M] (p : M.Prog) [Layout p]
    (W : M.Prog) [Layout W] : Prop :=
  ∀ (R : Resolver M) (st : Kraken.MachineState M.Data), Program.ContainsAddr p st.pc →
    eff R W.toExecutable st = eff R p.toExecutable st

theorem Embeds.of_sub {p W : M.Prog} {_ : Layout p} {_ : Layout W} {i : Nat} (hsub : Sub p W i)
    (hcl : M.Closed p) : Embeds M p W :=
  fun R _ hpc => eff_of_sub R hsub hcl hpc

/-- **The lift**: a guarantee of `p`'s own executable is one of a unit `p` embeds in, from the
same state. Confinement comes from liveness (`confined_of_live`, with L2). -/
theorem Guarantee.lift {p W : M.Prog} [Layout p] [Layout W] (hemb : Embeds M p W)
    (R : Resolver M) {stop inv post : Kraken.MachineState M.Data → Prop}
    {x : Kraken.MachineState M.Data}
    (h : Guarantee M R p.toExecutable stop inv post x) :
    Guarantee M R W.toExecutable stop inv post x :=
  h.transfer (fun st hpc => hemb R st hpc)
    (confined_of_live (fun _ hpc => eff_outside R hpc) h.live)

/-- A guarantee of `p`'s own executable, with confinement to `p`'s code in the invariant. -/
theorem Guarantee.confined {p : M.Prog} [Layout p] {R : Resolver M}
    {stop inv post : Kraken.MachineState M.Data → Prop} {x : Kraken.MachineState M.Data}
    (h : Guarantee M R p.toExecutable stop inv post x) :
    Confined M R p.toExecutable stop (Kraken.Program.ContainsAddr p) x :=
  confined_of_live (fun _ hpc => eff_outside R hpc) h.live

end VerifiedAsm
