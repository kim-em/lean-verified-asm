/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Effect

/-!
# Performed writes over raw effect paths

`ResolvesTo` (`VerifiedAsm.Effect`) reads an effect tree as resolutions that record only the
`exclusive_pass` labels. The building-block invariants (step 20.22) need more: which memory a
resolution writes. Kraken's trees ask for permission before a decision and before every store
(its permission convention, PLAN.md section "Building-block invariants"), so a resolution's
**nodes** say what it writes:

* `Path t ns o`: a resolution of `t` with every node it passes, in order (`Node`), ending in
  `o`. `ResolvesTo` is its label projection (`Path.resolvesTo`, `ResolvesTo.path`).
* `required ns`: every write requirement on the path, the over-approximation a prefix bound uses.
* `performed ns`: the writes the path performs. A write requirement is performed when no
  branch node (`undefined`, `exclusive_pass`) and no write requirement to an overlapping span
  follows it, and no `exclusive_pass false` precedes it. So a failed store-exclusive's final
  write requirement under `Access.check` is a permission check, a compare-and-swap that writes
  back (its path has no `exclusive_pass`) performs its write, and a store of unchanged bytes is
  still a write. The rule is applied to completed single-instruction paths only, where the
  instruction-level lemmas check it case by case (`AArch64Asm.Atomic.RawStep`).
* `ReachW M R e stop x log st`: `Reach` with the performed writes so far; `ReachW.induct` is
  Floyd induction over it, `ReachW.reach` and `Reach.reachW` relate it to `Reach`.

Nothing here is a machine: the spans are Kraken's (`Std.Rco AddressBound`).
-/

@[expose] public section

namespace VerifiedAsm

namespace Writes

/-- A byte span, as Kraken's permission nodes carry it. -/
abbrev Span := Std.Rco Kraken.AddressBound

/-- Two spans share a byte: both are nonempty and they intersect. An empty span overlaps
nothing, so it never hides an earlier write in `performed`. -/
def Span.overlaps (a b : Span) : Bool :=
  a.lower < a.upper && b.lower < b.upper && a.lower < b.upper && b.lower < a.upper

/-- An empty span overlaps nothing. -/
theorem Span.overlaps_of_empty_right {a b : Span} (h : b.upper ≤ b.lower) :
    a.overlaps b = false := by
  simp only [Span.overlaps, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact .inl (.inl (.inr (Std.not_lt.mpr h)))

/-- An empty span overlaps nothing. -/
theorem Span.overlaps_of_empty_left {a b : Span} (h : a.upper ≤ a.lower) :
    a.overlaps b = false := by
  simp only [Span.overlaps, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact .inl (.inl (.inl (Std.not_lt.mpr h)))

/-- One node a resolution passes. -/
inductive Node where
  /-- An `undefined` choice. -/
  | choice
  /-- An `exclusive_pass`, with its outcome. -/
  | pass (b : Bool)
  /-- A read requirement. -/
  | read (sp : Span)
  /-- A write requirement. -/
  | write (sp : Span)
  /-- An execute requirement. -/
  | exec

/-- A branch node: an `undefined` or an `exclusive_pass`. -/
def Node.isBranch : Node → Bool
  | .choice | .pass _ => true
  | _ => false

/-- **A resolution of `t` with its nodes**, in order, ending in `o`. It follows `ResolvesTo`:
`require_*` nodes are traversed, `undefined` branches by a choice, `exclusive_pass` by its
outcome. -/
inductive Path {Data : Type} : Kraken.Effects Data → List Node → Outcome Data → Prop
  | done (st : Kraken.MachineState Data) : Path (.done st) [] (.next st)
  | reject {t : Kraken.Effects Data} : IsReject t → Path t [] .reject
  | undefined {α : Type} [Kraken.NondetSupportingType α] {k : α → Kraken.Effects Data}
      {ns : List Node} {o : Outcome Data} (v : α) :
      Path (k v) ns o → Path (.undefined k) (.choice :: ns) o
  | pass {k : Bool → Kraken.Effects Data} {ns : List Node} {o : Outcome Data} (b : Bool) :
      Path (k b) ns o → Path (.exclusive_pass k) (.pass b :: ns) o
  | read {sp : Span} {k : Unit → Kraken.Effects Data} {ns : List Node} {o : Outcome Data} :
      Path (k ()) ns o → Path (.require_read_access sp k) (.read sp :: ns) o
  | write {sp : Span} {k : Unit → Kraken.Effects Data} {ns : List Node} {o : Outcome Data} :
      Path (k ()) ns o → Path (.require_write_access sp k) (.write sp :: ns) o
  | exec {sp : Std.Rco Int64} {k : Unit → Kraken.Effects Data} {ns : List Node} {o : Outcome Data} :
      Path (k ()) ns o → Path (.require_exec_access sp k) (.exec :: ns) o

/-- The `exclusive_pass` labels of a node list. -/
def labelsOf : List Node → List Bool
  | [] => []
  | .pass b :: ns => b :: labelsOf ns
  | _ :: ns => labelsOf ns

theorem Path.resolvesTo {Data : Type} {t : Kraken.Effects Data} {ns : List Node}
    {o : Outcome Data} (h : Path t ns o) : ResolvesTo t (labelsOf ns) o := by
  induction h with
  | done st => exact .done st
  | reject hr => exact .reject hr
  | undefined v _ ih => exact .undefined v ih
  | pass b _ ih => exact .pass b ih
  | read _ ih => exact .read ih
  | write _ ih => exact .write ih
  | exec _ ih => exact .exec ih

theorem ResolvesTo.path {Data : Type} {t : Kraken.Effects Data} {ls : List Bool}
    {o : Outcome Data} (h : ResolvesTo t ls o) : ∃ ns, labelsOf ns = ls ∧ Path t ns o := by
  induction h with
  | done st => exact ⟨[], rfl, .done st⟩
  | reject hr => exact ⟨[], rfl, .reject hr⟩
  | undefined v _ ih => obtain ⟨ns, rfl, h⟩ := ih; exact ⟨.choice :: ns, rfl, .undefined v h⟩
  | pass b _ ih => obtain ⟨ns, rfl, h⟩ := ih; exact ⟨.pass b :: ns, rfl, .pass b h⟩
  | @read sp _ _ _ _ ih => obtain ⟨ns, rfl, h⟩ := ih; exact ⟨.read sp :: ns, rfl, .read h⟩
  | @write sp _ _ _ _ ih => obtain ⟨ns, rfl, h⟩ := ih; exact ⟨.write sp :: ns, rfl, .write h⟩
  | exec _ ih => obtain ⟨ns, rfl, h⟩ := ih; exact ⟨.exec :: ns, rfl, .exec h⟩

/-! ### Paths, node by node -/

section Inversion
variable {Data : Type} {ns : List Node} {o : Outcome Data}

theorem path_done_iff {x : Kraken.MachineState Data} :
    Path (.done x) ns o ↔ ns = [] ∧ o = .next x := by
  constructor
  · intro h; cases h with
    | done => exact ⟨rfl, rfl⟩
    | reject h => exact h.elim
  · rintro ⟨rfl, rfl⟩; exact .done _

theorem path_exec_iff {sp : Std.Rco Int64} {k : Unit → Kraken.Effects Data} :
    Path (.require_exec_access sp k) ns o ↔ ∃ ns', ns = .exec :: ns' ∧ Path (k ()) ns' o := by
  constructor
  · intro h; cases h with
    | exec h => exact ⟨_, rfl, h⟩
    | reject h => exact h.elim
  · rintro ⟨ns', rfl, h⟩; exact .exec h

theorem path_read_iff {sp : Span} {k : Unit → Kraken.Effects Data} :
    Path (.require_read_access sp k) ns o ↔ ∃ ns', ns = .read sp :: ns' ∧ Path (k ()) ns' o := by
  constructor
  · intro h; cases h with
    | read h => exact ⟨_, rfl, h⟩
    | reject h => exact h.elim
  · rintro ⟨ns', rfl, h⟩; exact .read h

theorem path_write_iff {sp : Span} {k : Unit → Kraken.Effects Data} :
    Path (.require_write_access sp k) ns o ↔ ∃ ns', ns = .write sp :: ns' ∧ Path (k ()) ns' o := by
  constructor
  · intro h; cases h with
    | write h => exact ⟨_, rfl, h⟩
    | reject h => exact h.elim
  · rintro ⟨ns', rfl, h⟩; exact .write h

theorem path_pass_iff {k : Bool → Kraken.Effects Data} :
    Path (.exclusive_pass k) ns o ↔ ∃ b ns', ns = .pass b :: ns' ∧ Path (k b) ns' o := by
  constructor
  · intro h; cases h with
    | pass b h => exact ⟨b, _, rfl, h⟩
    | reject h => exact h.elim
  · rintro ⟨b, ns', rfl, h⟩; exact .pass b h

theorem path_undefined_iff {α : Type} [Kraken.NondetSupportingType α]
    {k : α → Kraken.Effects Data} :
    Path (.undefined k) ns o ↔ ∃ v ns', ns = .choice :: ns' ∧ Path (k v) ns' o := by
  constructor
  · intro h; cases h with
    | undefined v h => exact ⟨v, _, rfl, h⟩
    | reject h => exact h.elim
  · rintro ⟨v, ns', rfl, h⟩; exact .undefined v h

/-- A path's outcome is a next state meeting every property of the tree's `All`. -/
theorem Path.sound {t : Kraken.Effects Data} (h : Path t ns o) {P : Kraken.MachineState Data → Prop}
    (hall : t.All P) : ∃ st, o = .next st ∧ P st :=
  h.resolvesTo.sound hall

end Inversion

/-! ### Required and performed writes -/

/-- Every write requirement of a node list: what a prefix bound over-approximates. -/
def required : List Node → List Span
  | [] => []
  | .write sp :: ns => sp :: required ns
  | _ :: ns => required ns

/-- A write requirement is still to be counted: no branch node and no write requirement to an
overlapping span follows it. -/
def lastWrite (sp : Span) (ns : List Node) : Bool :=
  ns.all fun n => !n.isBranch && match n with | .write sp' => !sp.overlaps sp' | _ => true

/-- **Performed writes**, with `failed` set once the path has passed an `exclusive_pass false`
(after which no write requirement is a write). -/
def performedFrom : Bool → List Node → List Span
  | _, [] => []
  | _, .pass false :: ns => performedFrom true ns
  | failed, .write sp :: ns =>
    (if !failed && lastWrite sp ns then [sp] else []) ++ performedFrom failed ns
  | failed, _ :: ns => performedFrom failed ns

/-- **The writes a path performs** (module docstring). -/
def performed (ns : List Node) : List Span := performedFrom false ns

theorem performedFrom_sub_required (failed : Bool) (ns : List Node) :
    ∀ sp ∈ performedFrom failed ns, sp ∈ required ns := by
  induction ns generalizing failed with
  | nil => simp [performedFrom]
  | cons n ns ih =>
    cases n with
    | pass b =>
      cases b
      · simpa [performedFrom, required] using ih true
      · simpa [performedFrom, required] using ih failed
    | write sp' =>
      intro sp h
      simp only [performedFrom, List.mem_append] at h
      rcases h with h | h
      · split at h
        · simp at h; simp [required, h]
        · simp at h
      · exact List.mem_cons_of_mem _ (ih failed sp h)
    | choice => simpa [performedFrom, required] using ih failed
    | read _ => simpa [performedFrom, required] using ih failed
    | exec => simpa [performedFrom, required] using ih failed

/-- Every performed write is a requirement. -/
theorem performed_sub_required (ns : List Node) : ∀ sp ∈ performed ns, sp ∈ required ns :=
  performedFrom_sub_required false ns

/-- After an `exclusive_pass false`, nothing is performed. -/
theorem performedFrom_true : ∀ ns : List Node, performedFrom true ns = []
  | [] => rfl
  | n :: ns => by
    cases n with
    | pass b => cases b <;> simpa [performedFrom] using performedFrom_true ns
    | write sp => simpa [performedFrom] using performedFrom_true ns
    | choice => simpa [performedFrom] using performedFrom_true ns
    | read _ => simpa [performedFrom] using performedFrom_true ns
    | exec => simpa [performedFrom] using performedFrom_true ns

/-- **A path through an `exclusive_pass false` performs nothing**: a write requirement before it
has a branch after it, and none after it is a write. -/
theorem performed_of_pass_false {ns : List Node} (h : Node.pass false ∈ ns) :
    performed ns = [] := by
  suffices ∀ failed, performedFrom failed ns = [] from this false
  induction ns with
  | nil => cases h
  | cons n ns ih =>
    intro failed
    rcases List.mem_cons.mp h with rfl | h'
    · exact performedFrom_true ns
    have hl : ∀ sp, lastWrite sp ns = false := fun sp => by
      simp only [lastWrite, List.all_eq_false]
      exact ⟨_, h', by simp [Node.isBranch]⟩
    have ih' := ih h'
    clear h ih
    cases n with
    | pass b => cases b <;> simp [performedFrom, ih']
    | write sp => simp [performedFrom, hl, ih']
    | choice => simpa [performedFrom] using ih' failed
    | read _ => simpa [performedFrom] using ih' failed
    | exec => simpa [performedFrom] using ih' failed

/-- A list with no write requirement performs nothing. -/
theorem performed_eq_nil_of_required {ns : List Node} (h : required ns = []) :
    performed ns = [] := by
  cases hp : performed ns with
  | nil => rfl
  | cons sp _ =>
    have := performed_sub_required ns sp (by rw [hp]; exact List.mem_cons_self)
    simp [h] at this

end Writes

open Writes ResolverMachine

variable {M : Machine} [ResolverMachine M] [EffectMachine M]

variable (M) in
/-- **A logged raw prefix**: `Reach`, with the writes performed so far, in order. -/
inductive ReachW (R : Resolver M) (e : Kraken.Executable M.A.Instr M.A.Const)
    (stop : Kraken.MachineState M.Data → Prop) (x : Kraken.MachineState M.Data) :
    List Span → Kraken.MachineState M.Data → Prop
  | refl : ReachW R e stop x [] x
  | step {log : List Span} {st st' : Kraken.MachineState M.Data} {ns : List Node} :
      ReachW R e stop x log st → ¬ stop st →
      Path (eff R e st) ns (.next st') → ReachW R e stop x (log ++ performed ns) st'

theorem ReachW.reach {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop} {x st : Kraken.MachineState M.Data}
    {log : List Span} (h : ReachW M R e stop x log st) : ∃ tr, Reach M R e stop x tr st := by
  induction h with
  | refl => exact ⟨[], .refl⟩
  | step _ hns hp ih => obtain ⟨tr, h⟩ := ih; exact ⟨_, h.step hns hp.resolvesTo⟩

theorem Reach.reachW {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop} {x st : Kraken.MachineState M.Data}
    {tr : List (Kraken.MachineState M.Data × List Bool)} (h : Reach M R e stop x tr st) :
    ∃ log, ReachW M R e stop x log st := by
  induction h with
  | refl => exact ⟨[], .refl⟩
  | step _ hns hr ih =>
    obtain ⟨log, h⟩ := ih
    obtain ⟨ns, -, hp⟩ := Writes.ResolvesTo.path hr
    exact ⟨_, h.step hns hp⟩

/-- **Floyd induction** over logged prefixes. -/
theorem ReachW.induct {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop} {x : Kraken.MachineState M.Data}
    {I : List Span → Kraken.MachineState M.Data → Prop} (h0 : I [] x)
    (hs : ∀ log st ns st', I log st → ¬ stop st → Path (eff R e st) ns (.next st') →
      I (log ++ performed ns) st') :
    ∀ {log st}, ReachW M R e stop x log st → I log st := by
  intro log st h
  induction h with
  | refl => exact h0
  | step _ hns hp ih => exact hs _ _ _ _ ih hns hp

/-- Logged prefixes compose. -/
theorem ReachW.trans {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop} {x y st : Kraken.MachineState M.Data}
    {log log' : List Span} (h₁ : ReachW M R e stop x log y) (h₂ : ReachW M R e stop y log' st) :
    ReachW M R e stop x (log ++ log') st := by
  induction h₂ with
  | refl => simpa using h₁
  | step _ hns hp ih => simpa [List.append_assoc] using ih.step hns hp

/-- A logged prefix from a stop is empty. -/
theorem ReachW.of_stop {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop} {x st : Kraken.MachineState M.Data}
    {log : List Span} (hx : stop x) (h : ReachW M R e stop x log st) : log = [] ∧ st = x := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | step _ hns _ ih => exact absurd (ih.2 ▸ hx) hns

/-- **A logged prefix at its first step**: empty, or a first step from `x`, not a stop, then a
logged prefix from its successor. -/
theorem ReachW.first {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop} {x st : Kraken.MachineState M.Data}
    {log : List Span} (h : ReachW M R e stop x log st) :
    (log = [] ∧ st = x) ∨ ∃ ns x₁ log', ¬ stop x ∧ Path (eff R e x) ns (.next x₁) ∧
      ReachW M R e stop x₁ log' st ∧ log = performed ns ++ log' := by
  induction h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | step h₀ hns hp ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨ns₀, x₁, log₀, hx, hp₀, hr, rfl⟩
    · exact .inr ⟨_, _, [], hns, hp, .refl, by simp⟩
    · exact .inr ⟨ns₀, x₁, _, hx, hp₀, hr.step hns hp, by simp⟩

end VerifiedAsm
