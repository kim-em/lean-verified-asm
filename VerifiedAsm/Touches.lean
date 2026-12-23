/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Writes

/-!
# Touched addresses over raw effect paths

Milestone 21, step 21.6: the stack-probe bounds are over the addresses a run **touches**, its
reads and writes. `Reach` records no spans, so they are read out of the effect tree, from the
permission nodes a raw path passes (`VerifiedAsm.Writes.Path`):

* `touched ns`: the lowest address of each read and write requirement on a path, in order (the
  execute checks are not touches).
* `Touches t as`: every resolution of `t` to a next state touches exactly `as`, and every
  resolution, a rejected one included, a prefix of it.
* `ReachT M R e stop x log st`: `Reach` with the addresses touched so far; `ReachT.induct` is Floyd
  induction over it, `ReachT.reach` and `Reach.reachT` relate it to `Reach`. `ReachA M R e stop x
  log`: a logged prefix and one more attempted step, which may be rejected (a faulting probe):
  the bounds are stated over these too. `ReachO M R e stop own x log olog st`: `ReachT` with the
  touches of the steps taken at `own` states as well (`olog`, an activation's own touches, its
  callees' excluded); every `ReachT` run has one (`ReachT.reachO`).
* `Stride n lo l`: each address of `l` is at most `n` below the lowest address so far, from `lo`
  (`lowest lo l` at the end). Only the touches that extend the touched stack downward, each a
  new lowest, can fail it.
* `Gaps first n lo l`: the docs' form, from the caller's lowest touch `lo`: the first new lowest is
  at most `first` below `lo`, every later one at most `n` below the previous one. A stride from
  the entry `sp` `E` over touches below `E` gives it for every `lo ≤ E + m`, with
  `first = m + n` (`Stride.gaps`).

The addresses are natural numbers, the span's lower bound (`Std.Rco AddressBound`): a touch that
wraps is two spans, the second from 0, and the stride theorems exclude it by their no-wrap
premises.
-/

@[expose] public section

namespace VerifiedAsm

namespace Writes

/-- **The touched addresses of a path**: the lowest address of each read and write requirement,
in order. -/
def touched : List Node → List Nat
  | [] => []
  | .read sp :: ns => sp.lower.val :: touched ns
  | .write sp :: ns => sp.lower.val :: touched ns
  | _ :: ns => touched ns

@[simp] theorem touched_nil : touched [] = [] := rfl
@[simp] theorem touched_read (sp : Span) (ns : List Node) :
    touched (.read sp :: ns) = sp.lower.val :: touched ns := rfl
@[simp] theorem touched_write (sp : Span) (ns : List Node) :
    touched (.write sp :: ns) = sp.lower.val :: touched ns := rfl
@[simp] theorem touched_exec (ns : List Node) : touched (.exec :: ns) = touched ns := rfl
@[simp] theorem touched_choice (ns : List Node) : touched (.choice :: ns) = touched ns := rfl
@[simp] theorem touched_pass (b : Bool) (ns : List Node) :
    touched (.pass b :: ns) = touched ns := rfl

/-- **What a tree touches**: every resolution of `t` to a next state touches exactly `as`, and
every resolution, a rejected one included, a prefix of `as`. Kraken asks for an access before it
performs it, so a step that faults on an access (a probe of an unmapped page) has touched it. -/
def Touches {Data : Type} (t : Kraken.Effects Data) (as : List Nat) : Prop :=
  ∀ ns o, Path t ns o → touched ns <+: as ∧ ∀ st, o = .next st → touched ns = as

/-- **Every tree has a resolution**: each node is traversed (an `undefined` by any choice, an
`exclusive_pass` by either outcome) until a next state or a rejection. -/
theorem path_exists {Data : Type} : ∀ t : Kraken.Effects Data, ∃ ns o, Path t ns o
  | .done st => ⟨[], _, .done st⟩
  | .unimplemented _ | .gp_unaligned .. | .divide_error | .invalid_opcode | .halt
  | .unaligned_sp _ | .alignment_fault .. | .data_abort .. | .breakpoint _ | .pac_fail
  | .nonmem_load .. | .nonmem_store .. => ⟨[], _, .reject trivial⟩
  | @Kraken.Effects.undefined _ α _ k => by
    obtain ⟨ns, o, h⟩ := path_exists (k (Kraken.NondetSupportingType.from_hash 0))
    exact ⟨_, _, .undefined _ h⟩
  | .exclusive_pass k => by
    obtain ⟨ns, o, h⟩ := path_exists (k true)
    exact ⟨_, _, .pass true h⟩
  | .require_read_access _ k => by
    obtain ⟨ns, o, h⟩ := path_exists (k ())
    exact ⟨_, _, .read h⟩
  | .require_write_access _ k => by
    obtain ⟨ns, o, h⟩ := path_exists (k ())
    exact ⟨_, _, .write h⟩
  | .require_exec_access _ k => by
    obtain ⟨ns, o, h⟩ := path_exists (k ())
    exact ⟨_, _, .exec h⟩

theorem Touches.next {Data : Type} {t : Kraken.Effects Data} {as : List Nat} (h : Touches t as)
    {ns : List Node} {st : Kraken.MachineState Data} (hp : Path t ns (.next st)) :
    touched ns = as :=
  (h ns _ hp).2 st rfl

theorem Touches.prefix {Data : Type} {t : Kraken.Effects Data} {as : List Nat} (h : Touches t as)
    {ns : List Node} {o : Outcome Data} (hp : Path t ns o) : touched ns <+: as :=
  (h ns o hp).1

end Writes

/-! ## Strides -/

/-- The lowest of `lo` and the addresses of `l`. -/
def lowest (lo : Nat) (l : List Nat) : Nat := l.foldl min lo

@[simp] theorem lowest_nil (lo : Nat) : lowest lo [] = lo := rfl
@[simp] theorem lowest_cons (lo a : Nat) (l : List Nat) :
    lowest lo (a :: l) = lowest (min lo a) l := rfl

theorem lowest_append (lo : Nat) (l₁ l₂ : List Nat) :
    lowest lo (l₁ ++ l₂) = lowest (lowest lo l₁) l₂ := by
  simp [lowest, List.foldl_append]

theorem lowest_le (lo : Nat) : ∀ l : List Nat, lowest lo l ≤ lo
  | [] => Nat.le_refl _
  | a :: l => Nat.le_trans (lowest_le (min lo a) l) (Nat.min_le_left _ _)

/-- The lowest is the seed or one of the addresses. -/
theorem lowest_eq_or_mem : ∀ (lo : Nat) (l : List Nat), lowest lo l = lo ∨ lowest lo l ∈ l
  | _, [] => .inl rfl
  | lo, a :: l => by
    rcases lowest_eq_or_mem (min lo a) l with h | h
    · rw [lowest_cons, h]
      rcases Nat.le_total lo a with h' | h'
      · exact .inl (Nat.min_eq_left h')
      · exact .inr (by rw [Nat.min_eq_right h']; simp)
    · exact .inr (by rw [lowest_cons]; exact List.mem_cons_of_mem _ h)

/-- **The lowest touch below the seed is a touch.** -/
theorem lowest_mem_of_lt {lo : Nat} {l : List Nat} (h : lowest lo l < lo) : lowest lo l ∈ l :=
  (lowest_eq_or_mem lo l).resolve_left (Nat.ne_of_lt h)

theorem lowest_le_of_mem {a : Nat} : ∀ {lo : Nat} {l : List Nat}, a ∈ l → lowest lo l ≤ a
  | lo, b :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (lowest_le _ l) (Nat.min_le_right _ _)
    · exact lowest_le_of_mem (lo := min lo b) h

theorem lowest_mono {lo lo' : Nat} (h : lo ≤ lo') : ∀ l : List Nat, lowest lo l ≤ lowest lo' l
  | [] => h
  | a :: l => lowest_mono (by omega) l

theorem le_lowest {x lo : Nat} (hlo : x ≤ lo) : ∀ {l : List Nat}, (∀ a ∈ l, x ≤ a) →
    x ≤ lowest lo l
  | [], _ => hlo
  | a :: l, h => by
    have := h a (by simp)
    exact le_lowest (lo := min lo a) (by omega) fun b hb => h b (by simp [hb])

/-- **The probe stride**: each address of `l` is at most `n` below the lowest so far, from
`lo`. Only a new lowest can fail it. -/
def Stride (n : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | lo, a :: l => lo ≤ a + n ∧ Stride n (min lo a) l

@[simp] theorem stride_nil (n lo : Nat) : Stride n lo [] := trivial

theorem stride_cons {n lo a : Nat} {l : List Nat} :
    Stride n lo (a :: l) ↔ lo ≤ a + n ∧ Stride n (min lo a) l := Iff.rfl

theorem Stride.append {n : Nat} : ∀ {lo : Nat} {l₁ l₂ : List Nat},
    Stride n lo l₁ → Stride n (lowest lo l₁) l₂ → Stride n lo (l₁ ++ l₂)
  | _, [], _, _, h₂ => h₂
  | _, _ :: _, _, ⟨ha, h₁⟩, h₂ => ⟨ha, Stride.append h₁ h₂⟩

theorem Stride.left {n : Nat} : ∀ {lo : Nat} {l₁ l₂ : List Nat},
    Stride n lo (l₁ ++ l₂) → Stride n lo l₁
  | _, [], _, _ => trivial
  | _, _ :: _, _, ⟨ha, h⟩ => ⟨ha, Stride.left h⟩

theorem Stride.right {n : Nat} : ∀ {lo : Nat} {l₁ l₂ : List Nat},
    Stride n lo (l₁ ++ l₂) → Stride n (lowest lo l₁) l₂
  | _, [], _, h => h
  | lo, a :: l₁, l₂, h => Stride.right (lo := min lo a) (l₁ := l₁) (l₂ := l₂) h.2

/-- A lower start is weaker. -/
theorem Stride.mono {n : Nat} : ∀ {lo lo' : Nat} {l : List Nat}, lo' ≤ lo →
    Stride n lo l → Stride n lo' l
  | _, _, [], _, _ => trivial
  | _, _, _ :: _, h, ⟨ha, hs⟩ => ⟨by omega, Stride.mono (by omega) hs⟩

/-- A wider stride is weaker. -/
theorem Stride.widen {n n' : Nat} (hn : n ≤ n') : ∀ {lo : Nat} {l : List Nat},
    Stride n lo l → Stride n' lo l
  | _, [], _ => trivial
  | _, _ :: _, ⟨ha, hs⟩ => ⟨by omega, Stride.widen hn hs⟩

/-- **Strides chain**: touches keeping the stride from `lo`, whose lowest is at most `C`, then
touches keeping it from `C` (a later run from `sp = C`), keep it from `lo`. -/
theorem Stride.chain {n lo C : Nat} {l₁ l₂ : List Nat} (h₁ : Stride n lo l₁)
    (hC : lowest lo l₁ ≤ C) (h₂ : Stride n C l₂) : Stride n lo (l₁ ++ l₂) :=
  h₁.append (h₂.mono hC)

/-- A prefix of the touches keeps the stride. -/
theorem Stride.of_prefix {n lo : Nat} {log l l' : List Nat} (hp : l' <+: l)
    (h : Stride n lo (log ++ l)) : Stride n lo (log ++ l') := by
  obtain ⟨r, rfl⟩ := hp
  rw [← List.append_assoc] at h
  exact h.left

/-- Addresses at or above `x`, from a start at most `x + n`, keep the stride. -/
theorem Stride.of_ge {n x : Nat} : ∀ {lo : Nat} {l : List Nat}, lo ≤ x + n →
    (∀ a ∈ l, x ≤ a) → Stride n lo l
  | _, [], _, _ => trivial
  | _, a :: l, hlo, h => by
    have := h a (by simp)
    exact ⟨by omega, Stride.of_ge (by omega) fun b hb => h b (by simp [hb])⟩

/-- **The docs' form of the bounds**: from the caller's lowest touch `lo`, the first new lowest
at most `first` below it, every later one at most `n` below the previous one. -/
def Gaps (first n : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | lo, a :: l => lo ≤ a + first ∧ (if a < lo then Stride n a l else Gaps first n lo l)

theorem Stride.gaps_of_le {n first : Nat} (hn : n ≤ first) : ∀ {s lo : Nat} {l : List Nat},
    Stride n s l → lo ≤ s → Gaps first n lo l
  | _, _, [], _, _ => trivial
  | s, lo, a :: l, ⟨ha, hs⟩, hlo => by
    refine ⟨by omega, ?_⟩
    split
    · exact Stride.mono (by omega) hs
    · exact Stride.gaps_of_le hn hs (by omega)

/-- **A stride from the entry `sp` gives the docs' bounds**: over touches below `E`, for a
caller's lowest touch `lo ≤ E + m`, the first new lowest is at most `m + n` below `lo` and every
later one at most `n` below the previous one. -/
theorem Stride.gaps {n m E lo : Nat} {l : List Nat} (h : Stride n E l) (hb : ∀ a ∈ l, a < E)
    (hlo : lo ≤ E + m) : Gaps (m + n) n lo l := by
  by_cases hle : lo ≤ E
  · exact Stride.gaps_of_le (by omega) h hle
  · cases l with
    | nil => trivial
    | cons a l =>
      have haE := hb a (by simp)
      obtain ⟨ha, hs⟩ := h
      refine ⟨by omega, ?_⟩
      split
      · rwa [Nat.min_eq_right (by omega)] at hs
      · omega

/-! ## Logged prefixes -/

open Writes ResolverMachine

variable {M : Machine} [ResolverMachine M] [EffectMachine M]

variable (M) in
/-- **A raw prefix with its touches**: `Reach`, with the addresses touched so far, in order. -/
inductive ReachT (R : Resolver M) (e : Kraken.Executable M.A.Instr M.A.Const)
    (stop : Kraken.MachineState M.Data → Prop) (x : Kraken.MachineState M.Data) :
    List Nat → Kraken.MachineState M.Data → Prop
  | refl : ReachT R e stop x [] x
  | step {log : List Nat} {st st' : Kraken.MachineState M.Data} {ns : List Node} :
      ReachT R e stop x log st → ¬ stop st →
      Path (eff R e st) ns (.next st') → ReachT R e stop x (log ++ touched ns) st'

theorem ReachT.reach {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop} {x st : Kraken.MachineState M.Data}
    {log : List Nat} (h : ReachT M R e stop x log st) : ∃ tr, Reach M R e stop x tr st := by
  induction h with
  | refl => exact ⟨[], .refl⟩
  | step _ hns hp ih => obtain ⟨tr, h⟩ := ih; exact ⟨_, h.step hns hp.resolvesTo⟩

theorem Reach.reachT {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop} {x st : Kraken.MachineState M.Data}
    {tr : List (Kraken.MachineState M.Data × List Bool)} (h : Reach M R e stop x tr st) :
    ∃ log, ReachT M R e stop x log st := by
  induction h with
  | refl => exact ⟨[], .refl⟩
  | step _ hns hr ih =>
    obtain ⟨log, h⟩ := ih
    obtain ⟨ns, -, hp⟩ := Writes.ResolvesTo.path hr
    exact ⟨_, h.step hns hp⟩

/-- **Floyd induction** over prefixes with their touches. -/
theorem ReachT.induct {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop} {x : Kraken.MachineState M.Data}
    {I : List Nat → Kraken.MachineState M.Data → Prop} (h0 : I [] x)
    (hs : ∀ log st ns st', I log st → ¬ stop st → Path (eff R e st) ns (.next st') →
      I (log ++ touched ns) st') :
    ∀ {log st}, ReachT M R e stop x log st → I log st := by
  intro log st h
  induction h with
  | refl => exact h0
  | step _ hns hp ih => exact hs _ _ _ _ ih hns hp

/-- **Floyd induction with the prefix's trace**: the invariant may name the `Reach` trace of
the prefix, so that facts proved over `Reach` (a state table by step count) apply. -/
theorem ReachT.induct_reach {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop} {x : Kraken.MachineState M.Data}
    {I : List (Kraken.MachineState M.Data × List Bool) → List Nat →
      Kraken.MachineState M.Data → Prop} (h0 : I [] [] x)
    (hs : ∀ tr log st ns st', Reach M R e stop x tr st → I tr log st → ¬ stop st →
      Path (eff R e st) ns (.next st') →
      I (tr ++ [(st, labelsOf ns)]) (log ++ touched ns) st') :
    ∀ {log st}, ReachT M R e stop x log st → ∃ tr, Reach M R e stop x tr st ∧ I tr log st := by
  intro log st h
  induction h with
  | refl => exact ⟨[], .refl, h0⟩
  | step _ hns hp ih =>
    obtain ⟨tr, hr, hI⟩ := ih
    exact ⟨_, hr.step hns hp.resolvesTo, hs _ _ _ _ _ hr hI hns hp⟩

/-- Prefixes with touches compose. -/
theorem ReachT.trans {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop} {x y st : Kraken.MachineState M.Data}
    {log log' : List Nat} (h₁ : ReachT M R e stop x log y) (h₂ : ReachT M R e stop y log' st) :
    ReachT M R e stop x (log ++ log') st := by
  induction h₂ with
  | refl => simpa using h₁
  | step _ hns hp ih => simpa [List.append_assoc] using ih.step hns hp

variable (M) in
/-- **A raw prefix with an activation's own touches**: `ReachT`, with also `olog`, the touches
of the steps taken from the states `own` holds at, in order. A step from any other state (a
callee's, for an activation whose own states `own` names) adds to the log only. -/
inductive ReachO (R : Resolver M) (e : Kraken.Executable M.A.Instr M.A.Const)
    (stop : Kraken.MachineState M.Data → Prop) (own : Kraken.MachineState M.Data → Prop)
    (x : Kraken.MachineState M.Data) :
    List Nat → List Nat → Kraken.MachineState M.Data → Prop
  | refl : ReachO R e stop own x [] [] x
  | own {log olog : List Nat} {st st' : Kraken.MachineState M.Data} {ns : List Node} :
      ReachO R e stop own x log olog st → ¬ stop st → own st →
      Path (eff R e st) ns (.next st') →
      ReachO R e stop own x (log ++ touched ns) (olog ++ touched ns) st'
  | other {log olog : List Nat} {st st' : Kraken.MachineState M.Data} {ns : List Node} :
      ReachO R e stop own x log olog st → ¬ stop st → ¬ own st →
      Path (eff R e st) ns (.next st') → ReachO R e stop own x (log ++ touched ns) olog st'

/-- The own touches are among the touches. -/
theorem ReachO.reachT {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop own : Kraken.MachineState M.Data → Prop} {x st : Kraken.MachineState M.Data}
    {log olog : List Nat}
    (h : ReachO M R e stop own x log olog st) : ReachT M R e stop x log st := by
  induction h with
  | refl => exact .refl
  | own _ hns _ hp ih => exact ih.step hns hp
  | other _ hns _ hp ih => exact ih.step hns hp

/-- **Every logged prefix has its own touches**, for any `own`. -/
theorem ReachT.reachO {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop} (own : Kraken.MachineState M.Data → Prop)
    {x st : Kraken.MachineState M.Data} {log : List Nat} (h : ReachT M R e stop x log st) :
    ∃ olog, ReachO M R e stop own x log olog st := by
  induction h with
  | refl => exact ⟨[], .refl⟩
  | @step _ st _ _ _ hns hp ih =>
    obtain ⟨olog, h⟩ := ih
    by_cases ho : own st
    · exact ⟨_, h.own hns ho hp⟩
    · exact ⟨_, h.other hns ho hp⟩

/-- **Floyd induction over prefixes with their own touches**, with the prefix's trace. -/
theorem ReachO.induct_reach {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop own : Kraken.MachineState M.Data → Prop} {x : Kraken.MachineState M.Data}
    {I : List (Kraken.MachineState M.Data × List Bool) → List Nat →
      Kraken.MachineState M.Data → Prop} (h0 : I [] [] x)
    (hs : ∀ tr olog st ns st', Reach M R e stop x tr st → I tr olog st → ¬ stop st → own st →
      Path (eff R e st) ns (.next st') →
      I (tr ++ [(st, labelsOf ns)]) (olog ++ touched ns) st')
    (ho : ∀ tr olog st ns st', Reach M R e stop x tr st → I tr olog st → ¬ stop st → ¬ own st →
      Path (eff R e st) ns (.next st') → I (tr ++ [(st, labelsOf ns)]) olog st') :
    ∀ {log olog st}, ReachO M R e stop own x log olog st →
      ∃ tr, Reach M R e stop x tr st ∧ I tr olog st := by
  intro log olog st h
  induction h with
  | refl => exact ⟨[], .refl, h0⟩
  | own _ hns how hp ih =>
    obtain ⟨tr, hr, hI⟩ := ih
    exact ⟨_, hr.step hns hp.resolvesTo, hs _ _ _ _ _ hr hI hns how hp⟩
  | other _ hns how hp ih =>
    obtain ⟨tr, hr, hI⟩ := ih
    exact ⟨_, hr.step hns hp.resolvesTo, ho _ _ _ _ _ hr hI hns how hp⟩

variable (M) in
/-- **An attempted prefix**: a logged prefix, then one more step attempted from its last state
(not a stop) along any resolution, to a next state or to a rejection, with the touches of both.
A step that faults on an access (a probe of the guard page, which is what the guard page is for)
is an attempt whose log has the access. Every logged prefix but the empty one is an attempt
(`ReachA.of_reachT`). -/
inductive ReachA (R : Resolver M) (e : Kraken.Executable M.A.Instr M.A.Const)
    (stop : Kraken.MachineState M.Data → Prop) (x : Kraken.MachineState M.Data) :
    List Nat → Prop
  | mk {log : List Nat} {st : Kraken.MachineState M.Data} {ns : List Node}
      {o : Outcome M.Data} : ReachT M R e stop x log st → ¬ stop st → Path (eff R e st) ns o →
      ReachA R e stop x (log ++ touched ns)

theorem ReachA.of_reachT {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop} {x st : Kraken.MachineState M.Data}
    {log : List Nat} (h : ReachT M R e stop x log st) : log = [] ∨ ReachA M R e stop x log := by
  cases h with
  | refl => exact .inl rfl
  | step h hns hp => exact .inr (.mk h hns hp)

/-- A prefix from a stop touches nothing. -/
theorem ReachT.of_stop {R : Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop} {x st : Kraken.MachineState M.Data}
    {log : List Nat} (hx : stop x) (h : ReachT M R e stop x log st) : log = [] ∧ st = x := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | step _ hns _ ih => exact absurd (ih.2 ▸ hx) hns

end VerifiedAsm
