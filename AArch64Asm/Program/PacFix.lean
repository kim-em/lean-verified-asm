/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Program.Pac

/-!
# The PAC check's fixpoint: convergence, coverage and typings

Milestone 21, step 21.10b. Three facts about `Pac.pacIssues`'s certificate (`certOf`), for every
code section entry, whatever its directives:

* **convergence** (`certOf_ok`): `solve` reaches a fixpoint within its fuel, so the check's
  "internal: the trace did not converge" never fires. Each pass only joins flows into the label
  states (`growPass_grows`), so the states form an ascending chain; a state's rank (`rank`: its
  unknown fields, plus one when reachable) is at most 8 and grows strictly when the state does
  (`rank_lt`), so at most `8 · |labels|` passes change anything (`solve_ok`). The transfer need
  not be monotone for this: it only bears on whether the fixpoint is the least one, which
  nothing uses;
* **coverage** (`certOf_covers`): at the fixpoint every flow the trace computes, an edge or a
  fallthrough into a label, is covered by its label's state, and the states before the
  directives are `walk`'s recurrence (`certOf_step`). So the check's coverage and "internal"
  reasons never fire either (`dirIssues_nil`): a directive's issues are its real obligations'
  (`RealOk`);
* **typings** (`Typing`, `Typing.Valid`, `certOf_typed`): a predicate on the states before each
  directive and on each label's state, closed under the label joins and preserved by every
  directive's transfer, holds of the certificate. `entryIssues_nil` is the resulting
  completeness criterion for a code section entry: a valid typing under which every directive's
  real obligations hold, the section has no data, nothing falls off the end, and no alignment
  pads the authentication window (an alignment is allowed where the typed states are not
  authenticated, as the check's own `entryIssues` asks).

The completeness proof for the code `Frame.functionWith` emits builds on them (step 21.10b).
-/

@[expose] public section

open VerifiedAsm
open Kraken.AArch64

namespace AArch64Asm.Pac

/-! ## The order -/

theorem flatLe_refl {α : Type} [DecidableEq α] (a : Option α) : flatLe a a = true := by
  simp [flatLe]

theorem Val.le_refl (a : Val) : a.le a = true := by simp [Val.le]

theorem St.le_refl (a : St) : a.le a = true := by
  simp [St.le, flatLe_refl, Val.le_refl]

theorem le_refl (a : Option St) : le a a = true := by
  cases a <;> simp [le, St.le_refl]

theorem flatLe_join_left {α : Type} [DecidableEq α] (a b : Option α) :
    flatLe a (flatJoin a b) = true := by
  unfold flatLe flatJoin; split <;> simp

theorem flatLe_join_right {α : Type} [DecidableEq α] (a b : Option α) :
    flatLe b (flatJoin a b) = true := by
  unfold flatLe flatJoin; split <;> simp_all

theorem Val.le_join_left (a b : Val) : a.le (a.join b) = true := by
  unfold Val.le Val.join; split <;> simp

theorem Val.le_join_right (a b : Val) : b.le (a.join b) = true := by
  unfold Val.le Val.join; split <;> simp_all

theorem le_join_left (a b : Option St) : le a (join a b) = true := by
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · rfl
  · exact le_refl _
  · simp [le, join, St.le, St.join, flatLe_join_left, Val.le_join_left]

theorem le_join_right (a b : Option St) : le b (join a b) = true := by
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · exact le_refl _
  · rfl
  · simp [le, join, St.le, St.join, flatLe_join_right, Val.le_join_right]

theorem flatLe_trans {α : Type} [DecidableEq α] {a b c : Option α} (h₁ : flatLe a b = true)
    (h₂ : flatLe b c = true) : flatLe a c = true := by
  simp only [flatLe, Bool.or_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at *
  rcases h₂ with h | h
  · exact .inl h
  · subst h; exact h₁

theorem Val.le_trans {a b c : Val} (h₁ : a.le b = true) (h₂ : b.le c = true) : a.le c = true := by
  simp only [Val.le, Bool.or_eq_true, decide_eq_true_eq] at *
  rcases h₂ with h | h
  · exact .inl h
  · subst h; exact h₁

theorem le_trans {a b c : Option St} (h₁ : le a b = true) (h₂ : le b c = true) :
    le a c = true := by
  rcases a with _ | a
  · rfl
  rcases b with _ | b
  · cases h₁
  rcases c with _ | c
  · cases h₂
  simp only [le, St.le, Bool.and_eq_true] at *
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h₁
  obtain ⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩ := h₂
  exact ⟨⟨⟨⟨⟨⟨flatLe_trans a1 b1, flatLe_trans a2 b2⟩, Val.le_trans a3 b3⟩, flatLe_trans a4 b4⟩,
    flatLe_trans a5 b5⟩, flatLe_trans a6 b6⟩, flatLe_trans a7 b7⟩

theorem flatLe_antisymm {α : Type} [DecidableEq α] {a b : Option α} (h₁ : flatLe a b = true)
    (h₂ : flatLe b a = true) : a = b := by
  simp only [flatLe, Bool.or_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at *
  rcases h₁ with h | h
  · rcases h₂ with h' | h'
    · rw [h, h']
    · exact h'.symm
  · exact h

theorem Val.le_antisymm {a b : Val} (h₁ : a.le b = true) (h₂ : b.le a = true) : a = b := by
  simp only [Val.le, Bool.or_eq_true, decide_eq_true_eq] at *
  rcases h₁ with h | h
  · rcases h₂ with h' | h'
    · rw [h, h']
    · exact h'.symm
  · exact h

theorem le_antisymm {a b : Option St} (h₁ : le a b = true) (h₂ : le b a = true) : a = b := by
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · cases h₂
  · cases h₁
  simp only [le, St.le, Bool.and_eq_true] at *
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h₁
  obtain ⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩ := h₂
  rcases a with ⟨_, _, _, _, _, _, _⟩
  rcases b with ⟨_, _, _, _, _, _, _⟩
  simp only at *
  rw [flatLe_antisymm a1 b1, flatLe_antisymm a2 b2, Val.le_antisymm a3 b3, flatLe_antisymm a4 b4,
    flatLe_antisymm a5 b5, flatLe_antisymm a6 b6, flatLe_antisymm a7 b7]

theorem flatJoin_of_le {α : Type} [DecidableEq α] {a b : Option α} (h : flatLe b a = true) :
    flatJoin a b = a := by
  simp only [flatLe, Bool.or_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at h
  unfold flatJoin
  split
  · rfl
  · rcases h with h | h
    · exact h.symm
    · subst h; contradiction

theorem Val.join_of_le {a b : Val} (h : b.le a = true) : a.join b = a := by
  simp only [Val.le, Bool.or_eq_true, decide_eq_true_eq] at h
  unfold Val.join
  split
  · rfl
  · rcases h with h | h
    · exact h.symm
    · subst h; contradiction

/-- A join with something below is the same. -/
theorem join_of_le {a b : Option St} (h : le b a = true) : join a b = a := by
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · cases h
  · rfl
  simp only [le, St.le, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h
  simp only [join, St.join, flatJoin_of_le a1, flatJoin_of_le a2, Val.join_of_le a3,
    flatJoin_of_le a4, flatJoin_of_le a5, flatJoin_of_le a6, flatJoin_of_le a7]

/-! ## The rank: how many fields are unknown -/

/-- One for an unknown value. -/
def topOf {α : Type} (a : Option α) : Nat := if a.isNone then 1 else 0

/-- The unknown fields of a state. -/
def St.tops (σ : St) : Nat :=
  topOf σ.sp + topOf σ.fp + (if σ.lr = .other then 1 else 0) + topOf σ.slot + topOf σ.c16 +
    topOf σ.copy + topOf σ.ph

/-- **The rank of a point**: 0 unreachable, else one more than its unknown fields. -/
def rank : Option St → Nat
  | none => 0
  | some σ => σ.tops + 1

theorem rank_le (a : Option St) : rank a ≤ 8 := by
  rcases a with _ | σ
  · simp [rank]
  · simp only [rank, St.tops, topOf]
    repeat' split
    all_goals omega

theorem topOf_le {α : Type} [DecidableEq α] {a b : Option α} (h : flatLe a b = true) :
    topOf a ≤ topOf b ∧ (a ≠ b → topOf a < topOf b) := by
  simp only [flatLe, Bool.or_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at h
  rcases h with rfl | rfl
  · cases a <;> simp [topOf]
  · simp

theorem valTop_le {a b : Val} (h : a.le b = true) :
    (if a = .other then 1 else 0) ≤ (if b = .other then 1 else 0) ∧
      (a ≠ b → (if a = .other then 1 else 0) < (if b = .other then 1 else 0)) := by
  simp only [Val.le, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | rfl
  · cases a <;> simp
  · simp

/-- **The rank grows with the order, strictly when the point changes.** -/
theorem rank_lt {a b : Option St} (h : le a b = true) :
    rank a ≤ rank b ∧ (a ≠ b → rank a < rank b) := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp
  · simp [rank]
  · cases h
  simp only [le, St.le, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h
  have t1 := topOf_le a1; have t2 := topOf_le a2; have t3 := valTop_le a3
  have t4 := topOf_le a4; have t5 := topOf_le a5; have t6 := topOf_le a6
  have t7 := topOf_le a7
  simp only [rank, St.tops]
  refine ⟨by omega, fun hne => ?_⟩
  have : a.sp ≠ b.sp ∨ a.fp ≠ b.fp ∨ a.lr ≠ b.lr ∨ a.slot ≠ b.slot ∨ a.c16 ≠ b.c16 ∨
      a.copy ≠ b.copy ∨ a.ph ≠ b.ph := by
    refine Classical.byContradiction fun hc => hne ?_
    simp only [not_or, Decidable.not_not] at hc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc
    rcases a with ⟨⟩; rcases b with ⟨⟩; simp_all
  rcases this with h | h | h | h | h | h | h
  · have := t1.2 h; omega
  · have := t2.2 h; omega
  · have := t3.2 h; omega
  · have := t4.2 h; omega
  · have := t5.2 h; omega
  · have := t6.2 h; omega
  · have := t7.2 h; omega

/-! ## The label maps only grow -/

/-- `H'` is above `H` at every label. -/
def Grows (H H' : LabelMap) : Prop := ∀ l, le (H.get? l) (H'.get? l) = true

theorem Grows.refl (H : LabelMap) : Grows H H := fun _ => le_refl _

theorem Grows.trans {H₁ H₂ H₃ : LabelMap} (h₁ : Grows H₁ H₂) (h₂ : Grows H₂ H₃) : Grows H₁ H₃ :=
  fun l => le_trans (h₁ l) (h₂ l)

theorem add_get (H : LabelMap) (l : Kraken.Label) (s : Option St) (l' : Kraken.Label) :
    (H.add l s).get? l' = if l = l' then join (H.get? l) s else H.get? l' := by
  unfold LabelMap.add
  split
  · rename_i x hx
    rw [Std.HashMap.get?_insert]
    by_cases h : l = l'
    · subst h; simp only [beq_self_eq_true, ite_true]; exact hx.symm
    · have : (l == l') = false := by simpa using h
      simp only [this, h, Bool.false_eq_true, ite_false]
  · rename_i hx
    by_cases h : l = l'
    · subst h
      simp only [ite_true]
      rcases hH : H.get? l with _ | y <;> rcases s with _ | z <;> simp_all [join]
    · simp only [h, ite_false]

theorem add_grows (H : LabelMap) (l : Kraken.Label) (s : Option St) : Grows H (H.add l s) := by
  intro l'
  rw [add_get]
  split
  · subst_vars; exact le_join_left _ _
  · exact le_refl _

theorem le_add (H : LabelMap) (l : Kraken.Label) (s : Option St) :
    le s ((H.add l s).get? l) = true := by
  rw [add_get]; simp [le_join_right]

/-- Joining a list of flows grows the map. -/
theorem foldl_add_grows (fs : List (Kraken.Label × Option St)) (H : LabelMap) :
    Grows H (fs.foldl (fun H (l, s) => H.add l s) H) := by
  induction fs generalizing H with
  | nil => exact Grows.refl _
  | cons f fs ih => exact (add_grows H f.1 f.2).trans (ih _)

/-- Every flow joined is below the result. -/
theorem le_foldl_add (fs : List (Kraken.Label × Option St)) (H : LabelMap) :
    ∀ f ∈ fs, le f.2 ((fs.foldl (fun H (l, s) => H.add l s) H).get? f.1) = true := by
  induction fs generalizing H with
  | nil => intro f hf; cases hf
  | cons g fs ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact le_trans (le_add H f.1 f.2) (foldl_add_grows fs _ f.1)
    · exact ih _ f hf

/-! ## The pass, as a fold -/

theorem push_get_lt {α : Type} {xs : Array α} {x : α} {i : Nat} (h : i < xs.size) :
    (xs.push x)[i]? = xs[i]? := by
  rw [Array.getElem?_push]; split
  · omega
  · rfl

theorem push_get_eq {α : Type} {xs : Array α} {x : α} {i : Nat} (h : i = xs.size) :
    (xs.push x)[i]? = some x := by
  rw [Array.getElem?_push]; split
  · rfl
  · omega

/-- One step of `growPass`: join the directive's flows, then push its state after. -/
def growStep (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive) :
    LabelMap × Array (Option St) → Nat → LabelMap × Array (Option St) :=
  fun (H, C) j =>
    let σ := C[j]?.getD none
    match ds[j]? with
    | some d =>
      let H := (edgeFlows cx here ds j σ d).foldl (fun H (l, s) => H.add l s) H
      (H, C.push (flowAt cx here ds (H.get? ·) C j σ d))
    | none => (H, C.push none)

theorem growPass_eq (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive)
    (H : LabelMap) :
    growPass cx here ds H = ((List.range ds.size).foldl (growStep cx here ds) (H, #[none])).1 :=
  rfl

/-- One step of `walk`. -/
def walkStep (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive)
    (H : Kraken.Label → Option St) : Array (Option St) → Nat → Array (Option St) :=
  fun C j => C.push (match ds[j]? with
    | some d => flowAt cx here ds H C j (C[j]?.getD none) d
    | none => none)

theorem walk_eq (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive)
    (H : Kraken.Label → Option St) :
    walk cx here ds H = (List.range ds.size).foldl (walkStep cx here ds H) #[none] := rfl

theorem growStep_grows (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive)
    (x : LabelMap × Array (Option St)) (j : Nat) : Grows x.1 (growStep cx here ds x j).1 := by
  rcases x with ⟨H, C⟩
  simp only [growStep]
  split
  · exact foldl_add_grows _ _
  · exact Grows.refl _

theorem foldl_growStep_grows (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive)
    (js : List Nat) (x : LabelMap × Array (Option St)) :
    Grows x.1 (js.foldl (growStep cx here ds) x).1 := by
  induction js generalizing x with
  | nil => exact Grows.refl _
  | cons j js ih => exact (growStep_grows cx here ds x j).trans (ih _)

/-- **A pass only grows the label states.** -/
theorem growPass_grows (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive)
    (H : LabelMap) : Grows H (growPass cx here ds H) :=
  foldl_growStep_grows cx here ds _ (H, #[none])

/-! ## The flows go to the entry's own labels -/

theorem mem_dirLabels {ds : Array Directive} {j : Nat} {l : Kraken.Label}
    (h : ds[j]? = some (.label l)) : l ∈ dirLabels ds := by
  simp only [dirLabels, List.mem_filterMap]
  exact ⟨.label l, by simpa using Array.mem_of_getElem? h, rfl⟩

theorem hereOf_mem {ds : Array Directive} {l : Kraken.Label} (h : hereOf ds l = true) :
    l ∈ dirLabels ds := by
  simpa [hereOf, Std.HashSet.contains_ofList] using h

theorem kind_dest {cx : Ctx} {here : Kraken.Label → Bool} {ds : Array Directive} {j : Nat}
    {i : Instr} {d : Dest}
    (h : kind cx here ds j i = .jump d ∨ kind cx here ds j i = .cond d) :
    ∃ c, dest cx here c = d := by
  rcases h with h | h <;> unfold kind at h <;> (repeat' split at h) <;>
    first | (cases h; exact ⟨_, rfl⟩) | cases h

theorem dest_edge {cx : Ctx} {here : Kraken.Label → Bool} {c : ConstExpr} {l : Kraken.Label}
    (h : dest cx here c = .edge l) : here l = true := by
  unfold dest at h
  split at h
  · rename_i l'
    repeat' split at h
    all_goals (cases h <;> assumption)
  · cases h

/-- **Every flow of a directive goes to a label the entry defines.** -/
theorem edgeFlows_mem {cx : Ctx} {ds : Array Directive} {j : Nat} {σ : Option St}
    {d : Directive} (hd : ds[j]? = some d) :
    ∀ f ∈ edgeFlows cx (hereOf ds) ds j σ d, f.1 ∈ dirLabels ds := by
  intro f hf
  cases d with
  | label l =>
    simp only [edgeFlows] at hf
    split at hf
    · cases hf
    · simp only [List.mem_singleton] at hf; subst hf; exact mem_dirLabels hd
  | instr i =>
    simp only [edgeFlows] at hf
    split at hf
    · rename_i l hk
      simp only [List.mem_singleton] at hf; subst hf
      obtain ⟨c, hc⟩ := kind_dest (.inl hk)
      exact hereOf_mem (dest_edge hc)
    · rename_i l hk
      simp only [List.mem_singleton] at hf; subst hf
      obtain ⟨c, hc⟩ := kind_dest (.inr hk)
      exact hereOf_mem (dest_edge hc)
    · simp only [List.mem_filterMap] at hf
      obtain ⟨c, -, hc⟩ := hf
      split at hc
      · cases hc; exact hereOf_mem (dest_edge (by assumption))
      · cases hc
    · cases hf
  | byteArray _ => cases hf
  | word _ _ => cases hf

/-- The keys of a label map are among `L`. -/
def Keys (H : LabelMap) (L : List Kraken.Label) : Prop := ∀ l, (H.get? l).isSome → l ∈ L

theorem Keys.add {H : LabelMap} {L : List Kraken.Label} (hk : Keys H L) {l : Kraken.Label}
    (hl : l ∈ L) (s : Option St) : Keys (H.add l s) L := by
  intro l' h
  rw [add_get] at h
  split at h
  · subst_vars; exact hl
  · exact hk l' h

theorem Keys.foldl {H : LabelMap} {L : List Kraken.Label} (hk : Keys H L)
    (fs : List (Kraken.Label × Option St)) (hfs : ∀ f ∈ fs, f.1 ∈ L) :
    Keys (fs.foldl (fun H (l, s) => H.add l s) H) L := by
  induction fs generalizing H with
  | nil => exact hk
  | cons f fs ih =>
    exact ih (hk.add (hfs f List.mem_cons_self) f.2)
      (fun g hg => hfs g (List.mem_cons_of_mem _ hg))

theorem keys_foldl_growStep {cx : Ctx} {ds : Array Directive} (js : List Nat)
    (x : LabelMap × Array (Option St)) (hk : Keys x.1 (dirLabels ds)) :
    Keys (js.foldl (growStep cx (hereOf ds) ds) x).1 (dirLabels ds) := by
  induction js generalizing x with
  | nil => exact hk
  | cons j js ih =>
    apply ih
    rcases x with ⟨H, C⟩
    simp only [growStep]
    split
    · rename_i d hd
      exact hk.foldl _ (edgeFlows_mem hd)
    · exact hk

theorem keys_growPass {cx : Ctx} {ds : Array Directive} {H : LabelMap}
    (hk : Keys H (dirLabels ds)) : Keys (growPass cx (hereOf ds) ds H) (dirLabels ds) :=
  keys_foldl_growStep _ (H, #[none]) hk

/-! ## Convergence -/

/-- The potential: the labels' ranks, summed (with repetitions). -/
def potential (L : List Kraken.Label) (H : LabelMap) : Nat := (L.map fun l => rank (H.get? l)).sum

theorem potential_le (L : List Kraken.Label) (H : LabelMap) : potential L H ≤ 8 * L.length := by
  unfold potential
  induction L with
  | nil => simp
  | cons l L ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := rank_le (H.get? l); omega

theorem potential_mono {L : List Kraken.Label} {H H' : LabelMap} (hg : Grows H H') :
    potential L H ≤ potential L H' := by
  unfold potential
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons, List.sum_cons]; have := (rank_lt (hg l)).1; omega

theorem potential_lt {L : List Kraken.Label} {H H' : LabelMap} (hg : Grows H H') {l : Kraken.Label}
    (hl : l ∈ L) (hne : H'.get? l ≠ H.get? l) : potential L H < potential L H' := by
  unfold potential
  induction L with
  | nil => cases hl
  | cons l' L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hm := potential_mono (L := L) hg
    unfold potential at hm
    rcases List.mem_cons.mp hl with rfl | hl
    · have := (rank_lt (hg l)).2 (Ne.symm hne); omega
    · have := ih hl; have := (rank_lt (hg l')).1; omega

/-- **`solve` converges**: with `8 · |L|` fuel beyond what the potential already gives, each pass
that changes a label raises the potential. -/
theorem solve_ok (cx : Ctx) (ds : Array Directive) :
    ∀ (n : Nat) (H : LabelMap), Keys H (dirLabels ds) →
      8 * (dirLabels ds).length + 1 ≤ n + potential (dirLabels ds) H →
      (solve cx (hereOf ds) ds (dirLabels ds) n H).2 = true
  | 0, H, _, hb => by have := potential_le (dirLabels ds) H; omega
  | n + 1, H, hk, hb => by
    simp only [solve]
    split
    · rfl
    · rename_i hne
      simp only [List.all_eq_true, beq_iff_eq, Classical.not_forall] at hne
      obtain ⟨l, hl, hne⟩ := hne
      have hlt := potential_lt (growPass_grows cx (hereOf ds) ds H) hl hne
      exact solve_ok cx ds n _ (keys_growPass hk) (by omega)

/-- **What `solve` returns is a fixpoint of `growPass`**, with its keys among the labels, and
any property of label maps that `growPass` preserves holds of it. -/
theorem solve_spec (cx : Ctx) (ds : Array Directive) (Q : LabelMap → Prop)
    (hQ : ∀ H, Keys H (dirLabels ds) → Q H → Q (growPass cx (hereOf ds) ds H)) :
    ∀ (n : Nat) (H : LabelMap), Keys H (dirLabels ds) → Q H →
      Keys (solve cx (hereOf ds) ds (dirLabels ds) n H).1 (dirLabels ds) ∧
        Q (solve cx (hereOf ds) ds (dirLabels ds) n H).1 ∧
        ((solve cx (hereOf ds) ds (dirLabels ds) n H).2 = true →
          ∀ l, (growPass cx (hereOf ds) ds (solve cx (hereOf ds) ds (dirLabels ds) n H).1).get? l =
            (solve cx (hereOf ds) ds (dirLabels ds) n H).1.get? l)
  | 0, H, hk, hq => ⟨hk, hq, fun h => by cases h⟩
  | n + 1, H, hk, hq => by
    simp only [solve]
    split
    · rename_i hall
      refine ⟨hk, hq, fun _ l => ?_⟩
      simp only [List.all_eq_true, beq_iff_eq] at hall
      by_cases hl : l ∈ dirLabels ds
      · exact hall l hl
      · have h1 : (growPass cx (hereOf ds) ds H).get? l = none := by
          cases h : (growPass cx (hereOf ds) ds H).get? l
          · rfl
          · exact absurd (keys_growPass (cx := cx) hk l (by rw [h]; rfl)) hl
        have h2 : H.get? l = none := by
          cases h : H.get? l
          · rfl
          · exact absurd (hk l (by rw [h]; rfl)) hl
        rw [h1, h2]
    · exact solve_spec cx ds Q hQ n _ (keys_growPass hk) (hQ H hk hq)

theorem keys_empty (L : List Kraken.Label) : Keys ({} : LabelMap) L := by
  intro l h; simp at h

/-- **The check's fixpoint converges**, for every code section entry. -/
theorem certOf_ok (cx : Ctx) (ds : Array Directive) : (certOf cx ds).ok = true := by
  simp only [certOf]
  exact solve_ok cx ds _ _ (keys_empty _) (by simp [fuelOf]; omega)

/-! ## The certificate's recurrence and coverage -/

/-- `flowAt` with the states before the directives as a function. -/
def flowAtF (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive)
    (H : Kraken.Label → Option St) (C : Nat → Option St) (j : Nat) (σ : Option St) :
    Directive → Option St
  | .label l => if cx.entry l then some St.entry else H l
  | .instr i =>
    match kind cx here ds j i with
    | .plain | .call | .cond _ => σ.map (next · i)
    | .loop => (C (j - 3)).map counted
    | _ => none
  | .byteArray _ | .word .. => σ

theorem flowAt_eq (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive)
    (H : Kraken.Label → Option St) (C : Array (Option St)) (j : Nat) (σ : Option St)
    (d : Directive) :
    flowAt cx here ds H C j σ d = flowAtF cx here ds H (fun i => C[i]?.getD none) j σ d := by
  cases d <;> rfl

/-- The fold of `walkStep` over `range k`: an array of `k + 1` states. -/
theorem walk_prefix (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive)
    (H : Kraken.Label → Option St) :
    ∀ k, ((List.range k).foldl (walkStep cx here ds H) #[none]).size = k + 1
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [walkStep, walk_prefix cx here ds H k]

theorem walk_stable (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive)
    (H : Kraken.Label → Option St) :
    ∀ m k, k ≤ m → ∀ i < k + 1,
      ((List.range m).foldl (walkStep cx here ds H) #[none])[i]? =
        ((List.range k).foldl (walkStep cx here ds H) #[none])[i]?
  | m, k, hk, i, hi => by
    induction m with
    | zero => have : k = 0 := by omega
              subst this; rfl
    | succ m ih =>
      rcases Nat.lt_or_ge m k with h | h
      · have : k = m + 1 := by omega
        subst this; rfl
      · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp only [walkStep]
        rw [push_get_lt (by rw [walk_prefix]; omega)]
        exact ih h

theorem walk_succ (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive)
    (H : Kraken.Label → Option St) (k : Nat) (hk : k < ds.size) :
    ((List.range (k + 1)).foldl (walkStep cx here ds H) #[none])[k + 1]? =
      some (flowAt cx here ds H ((List.range k).foldl (walkStep cx here ds H) #[none]) k
        (((List.range k).foldl (walkStep cx here ds H) #[none])[k]?.getD none) ds[k]) := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [walkStep, Array.getElem?_eq_getElem hk]
  have := walk_prefix cx here ds H k
  rw [← this, Array.getElem?_push_size]

theorem flowAtF_congr {cx : Ctx} {here : Kraken.Label → Bool} {ds : Array Directive}
    {H : Kraken.Label → Option St} {C C' : Nat → Option St} {j : Nat} {σ : Option St}
    {d : Directive} (h : C (j - 3) = C' (j - 3)) :
    flowAtF cx here ds H C j σ d = flowAtF cx here ds H C' j σ d := by
  cases d <;> simp only [flowAtF, h]

/-- **The certificate's states**: `C 0 = none`, and `C (j + 1)` is the flow of `ds[j]` from
`C j`, with the label states `H`. -/
theorem certOf_step (cx : Ctx) (ds : Array Directive) :
    (certOf cx ds).C 0 = none ∧
      ∀ j (h : j < ds.size), (certOf cx ds).C (j + 1) =
        flowAtF cx (hereOf ds) ds (certOf cx ds).H (certOf cx ds).C j ((certOf cx ds).C j) ds[j] := by
  generalize hH : ((solve cx (hereOf ds) ds (dirLabels ds) (fuelOf (dirLabels ds)) {}).1.get? ·) = H
  have hC : (certOf cx ds).C = fun i =>
      ((List.range ds.size).foldl (walkStep cx (hereOf ds) ds H) #[none])[i]?.getD none := by
    funext i; simp [certOf, walk_eq, ← hH]
  have hH' : (certOf cx ds).H = H := by funext l; simp [certOf, ← hH]
  rw [hC, hH']
  constructor
  · dsimp only
    rw [walk_stable _ _ _ _ ds.size 0 (Nat.zero_le _) 0 (by omega)]
    rfl
  · intro j hj
    dsimp only
    rw [walk_stable _ _ _ _ ds.size (j + 1) (by omega) (j + 1) (by omega), walk_succ _ _ _ _ j hj,
      Option.getD_some, flowAt_eq, walk_stable _ _ _ _ ds.size j (by omega) j (by omega)]
    apply flowAtF_congr
    rw [walk_stable _ _ _ _ ds.size j (by omega) (j - 3) (by omega)]

/-- At a fixpoint `H`, every intermediate map of the pass from `H` is `H`, and the pass's states
are `walk`'s. -/
theorem fixed_pass (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive) (H : LabelMap)
    (hfix : ∀ l, (growPass cx here ds H).get? l = H.get? l) :
    ∀ k, k ≤ ds.size →
      (∀ l, ((List.range k).foldl (growStep cx here ds) (H, #[none])).1.get? l = H.get? l) ∧
      ((List.range k).foldl (growStep cx here ds) (H, #[none])).2 =
        (List.range k).foldl (walkStep cx here ds (H.get? ·)) #[none]
  | 0, _ => ⟨fun _ => rfl, rfl⟩
  | k + 1, hk => by
    obtain ⟨ih1, ih2⟩ := fixed_pass cx here ds H hfix k (by omega)
    have hsand : ∀ l, ((List.range (k + 1)).foldl (growStep cx here ds) (H, #[none])).1.get? l =
        H.get? l := by
      intro l
      have h1 := foldl_growStep_grows cx here ds (List.range (k + 1)) (H, #[none]) l
      have h2 : Grows ((List.range (k + 1)).foldl (growStep cx here ds) (H, #[none])).1
          (growPass cx here ds H) := by
        rw [growPass_eq]
        rw [show ds.size = (k + 1) + (ds.size - (k + 1)) by omega,
          List.range_add (n := k + 1) (m := ds.size - (k + 1)), List.foldl_append]
        exact foldl_growStep_grows _ _ _ _ _
      have h2' := h2 l
      rw [hfix] at h2'
      exact le_antisymm h2' h1
    refine ⟨hsand, ?_⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    generalize hx : (List.range k).foldl (growStep cx here ds) (H, #[none]) = x at ih1 ih2 hsand
    rcases x with ⟨Hk, Ck⟩
    simp only at ih2
    subst ih2
    have hsand' := hsand
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hx] at hsand'
    simp only [growStep, walkStep] at hsand' ⊢
    split
    · rename_i d hd
      simp only [hd] at hsand' ⊢
      congr 2
      funext l
      exact hsand' l
    · rename_i hd
      simp

/-- **Coverage**: at the check's fixpoint, every flow of every directive, from the certificate's
state before it, is covered by its label's state. -/
theorem certOf_covers (cx : Ctx) (ds : Array Directive) :
    ∀ j (h : j < ds.size), ∀ f ∈ edgeFlows cx (hereOf ds) ds j ((certOf cx ds).C j) ds[j],
      le f.2 ((certOf cx ds).H f.1) = true := by
  intro j hj f hf
  have hs := solve_spec cx ds (fun _ => True) (fun _ _ _ => trivial) (fuelOf (dirLabels ds)) {}
    (keys_empty _) trivial
  have hok : (solve cx (hereOf ds) ds (dirLabels ds) (fuelOf (dirLabels ds)) {}).2 = true :=
    certOf_ok cx ds
  have hfix := hs.2.2 hok
  generalize hHm : (solve cx (hereOf ds) ds (dirLabels ds) (fuelOf (dirLabels ds)) {}).1 = Hm at hfix
  have hC : ∀ i, (certOf cx ds).C i = (walk cx (hereOf ds) ds (Hm.get? ·))[i]?.getD none := by
    intro i; simp [certOf, hHm]
  have hH : ∀ l, (certOf cx ds).H l = Hm.get? l := by intro l; simp [certOf, hHm]
  obtain ⟨-, hpre⟩ := fixed_pass cx (hereOf ds) ds Hm hfix j (by omega)
  obtain ⟨hpost, -⟩ := fixed_pass cx (hereOf ds) ds Hm hfix (j + 1) (by omega)
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hpost
  generalize hx : (List.range j).foldl (growStep cx (hereOf ds) ds) (Hm, #[none]) = x at hpre hpost
  rcases x with ⟨Hk, Ck⟩
  simp only at hpre
  have hσ : Ck[j]?.getD none = (certOf cx ds).C j := by
    rw [hC, hpre, walk_eq, walk_stable _ _ _ _ ds.size j (by omega) j (by omega)]
  simp only [growStep, Array.getElem?_eq_getElem hj] at hpost
  rw [hσ] at hpost
  have := le_foldl_add _ Hk f hf
  rw [hpost, ← hH] at this
  exact this

/-! ## Typings -/

/-- A predicate on a point: nothing of an unreachable one. -/
def Ok (P : St → Prop) : Option St → Prop
  | none => True
  | some x => P x

/-- **A typing** of a code section entry: `T j` the states allowed before directive `j`, `L l`
those at the label `l` (an unreachable point is always allowed). -/
structure Typing where
  T : Nat → St → Prop
  L : Kraken.Label → St → Prop

/-- **A valid typing**: each label's states are closed under joins, and every directive's flows
and transfer, from states of the typing (and label states of the typing), give states of the
typing. -/
structure Typing.Valid (cx : Ctx) (ds : Array Directive) (ty : Typing) : Prop where
  join : ∀ l a b, Ok (ty.L l) a → Ok (ty.L l) b → Ok (ty.L l) (join a b)
  flows : ∀ j (h : j < ds.size) (C : Nat → Option St), (∀ i ≤ j, Ok (ty.T i) (C i)) →
    ∀ f ∈ edgeFlows cx (hereOf ds) ds j (C j) ds[j], Ok (ty.L f.1) f.2
  step : ∀ j (h : j < ds.size) (Hf : Kraken.Label → Option St) (C : Nat → Option St),
    (∀ l, Ok (ty.L l) (Hf l)) → (∀ i ≤ j, Ok (ty.T i) (C i)) →
    Ok (ty.T (j + 1)) (flowAtF cx (hereOf ds) ds Hf C j (C j) ds[j])

theorem Typing.Valid.foldl_add {cx : Ctx} {ds : Array Directive} {ty : Typing}
    (hv : ty.Valid cx ds) {H : LabelMap} (hH : ∀ l, Ok (ty.L l) (H.get? l))
    (fs : List (Kraken.Label × Option St)) (hfs : ∀ f ∈ fs, Ok (ty.L f.1) f.2) :
    ∀ l, Ok (ty.L l) ((fs.foldl (fun H (l, s) => H.add l s) H).get? l) := by
  induction fs generalizing H with
  | nil => exact hH
  | cons f fs ih =>
    apply ih _ (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    intro l
    rw [add_get]
    split
    · subst_vars; exact hv.join _ _ _ (hH _) (hfs f List.mem_cons_self)
    · exact hH l

/-- A pass keeps a valid typing: its label maps and its states stay in it. -/
theorem Typing.Valid.pass {cx : Ctx} {ds : Array Directive} {ty : Typing}
    (hv : ty.Valid cx ds) (H : LabelMap) (hH : ∀ l, Ok (ty.L l) (H.get? l)) :
    ∀ k, k ≤ ds.size →
      (∀ l, Ok (ty.L l) (((List.range k).foldl (growStep cx (hereOf ds) ds) (H, #[none])).1.get? l)) ∧
      ((List.range k).foldl (growStep cx (hereOf ds) ds) (H, #[none])).2.size = k + 1 ∧
      ∀ i ≤ k, Ok (ty.T i)
        (((List.range k).foldl (growStep cx (hereOf ds) ds) (H, #[none])).2[i]?.getD none)
  | 0, _ => ⟨hH, rfl, fun i hi => by
      have : i = 0 := by omega
      subst this; trivial⟩
  | k + 1, hk => by
    obtain ⟨ih1, ih2, ih3⟩ := hv.pass H hH k (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hx : (List.range k).foldl (growStep cx (hereOf ds) ds) (H, #[none]) = x at ih1 ih2 ih3
    rcases x with ⟨Hk, Ck⟩
    simp only at ih1 ih2 ih3
    have hj : k < ds.size := by omega
    simp only [growStep, Array.getElem?_eq_getElem hj]
    have hflows := hv.flows k hj (fun i => Ck[i]?.getD none) ih3
    have hL := hv.foldl_add ih1 _ hflows
    refine ⟨hL, by simp [ih2], fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · rw [push_get_lt (by omega)]
      exact ih3 i (by omega)
    · have : i = k + 1 := by omega
      subst this
      rw [push_get_eq (by omega), Option.getD_some, flowAt_eq]
      exact hv.step k hj _ _ hL ih3

/-- **A valid typing holds of the certificate.** -/
theorem certOf_typed {cx : Ctx} {ds : Array Directive} {ty : Typing} (hv : ty.Valid cx ds)
    (hempty : ∀ l, Ok (ty.L l) none := fun _ => trivial) :
    (∀ l, Ok (ty.L l) ((certOf cx ds).H l)) ∧ ∀ j ≤ ds.size, Ok (ty.T j) ((certOf cx ds).C j) := by
  have hs := solve_spec cx ds (fun H => ∀ l, Ok (ty.L l) (H.get? l))
    (fun H _ hq => by
      have := (hv.pass H hq ds.size (Nat.le_refl _)).1
      rwa [growPass_eq])
    (fuelOf (dirLabels ds)) {} (keys_empty _) (fun l => by simp [hempty])
  obtain ⟨-, hq, -⟩ := hs
  refine ⟨fun l => by simpa [certOf] using hq l, fun j hj => ?_⟩
  -- The walk with the final map is a pass that never changes it: its states are typed.
  generalize hHm : (solve cx (hereOf ds) ds (dirLabels ds) (fuelOf (dirLabels ds)) {}).1 = Hm at hq
  have hC : (certOf cx ds).C = fun i => (walk cx (hereOf ds) ds (Hm.get? ·))[i]?.getD none := by
    funext i; simp [certOf, hHm]
  rw [hC]
  have key : ∀ k, k ≤ ds.size → ∀ i ≤ k, Ok (ty.T i)
      (((List.range k).foldl (walkStep cx (hereOf ds) ds (Hm.get? ·)) #[none])[i]?.getD none) := by
    intro k
    induction k with
    | zero => intro _ i hi; have : i = 0 := by omega
              subst this; trivial
    | succ k ih =>
      intro hk i hi
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [walkStep, Array.getElem?_eq_getElem (show k < ds.size by omega)]
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · rw [push_get_lt (by rw [walk_prefix]; omega)]
        exact ih (by omega) i (by omega)
      · have : i = k + 1 := by omega
        subst this
        rw [push_get_eq (by rw [walk_prefix]), Option.getD_some, flowAt_eq]
        exact hv.step k (by omega) _ _ hq (ih (by omega))
  exact key ds.size (Nat.le_refl _) j hj

/-! ## The real obligations -/

/-- **The obligations of a transfer** of kind `k` from `σ` that are not coverage: the
`KindRule` without its flows' `le`. -/
def KindOk (cx : Ctx) (here : Kraken.Label → Bool) (σ : Option St) : Kind → Prop
  | .plain | .stop => True
  | .call | .loop => Straight σ = false
  | .ret r => ∀ x, σ = some x → RetOk r x = true
  | .retaa k => ∀ x, σ = some x → AuthOk k x = true
  | .jump d => (Straight σ = true → d.isEdge = false) ∧ DestOk σ d
  | .cond d => Straight σ = false ∧ DestOk σ d
  | .dispatch cs => Straight σ = false ∧ ∀ c ∈ cs, DestOk σ (dest cx here (.label c))
  | .bad _ => σ = none
where
  /-- A transfer to `d` that is not an edge: a tail call, or unreachable. -/
  DestOk (σ : Option St) : Dest → Prop
    | .edge _ => True
    | .exit => TailOk σ = true
    | .bad => σ = none

/-- **The real obligations of the directive `d` at `ds[j]`**, from `σ` before it: `DirRule`
without coverage and the certificate's own recurrence. -/
def RealOk (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive) (j : Nat)
    (σ : Option St) : Directive → Prop
  | .label l => if cx.entry l = true then TailOk σ = true else Straight σ = false
  | .instr i =>
    (∀ x, σ = some x → InstrOk i x) ∧ (Authed σ = true → windowOk ds j i = true) ∧
      adrpPaired ds j i = true ∧ KindOk cx here σ (kind cx here ds j i)
  | .byteArray _ | .word .. => True

theorem edgeIssues_nil {H : Kraken.Label → Option St} {σ s : Option St} {d : Dest}
    (hd : KindOk.DestOk σ d) (hc : ∀ l, d = .edge l → le s (H l) = true) :
    edgeIssues H σ s d = [] := by
  cases d with
  | edge l => simp [edgeIssues, need, hc l rfl]
  | exit => simp only [KindOk.DestOk] at hd; simp [edgeIssues, need, hd]
  | bad => simp only [KindOk.DestOk] at hd; simp [edgeIssues, need, hd]

/-- **A directive's issues are its real obligations'** at the check's certificate. -/
theorem dirIssues_nil (cx : Ctx) (ds : Array Directive) (j : Nat) (hj : j < ds.size)
    (hr : RealOk cx (hereOf ds) ds j ((certOf cx ds).C j) ds[j]) :
    dirIssues cx (hereOf ds) ds (certOf cx ds).C (certOf cx ds).H j ds[j] = [] := by
  have hstep := (certOf_step cx ds).2 j hj
  have hcov := certOf_covers cx ds j hj
  generalize hC : (certOf cx ds).C = C at hstep hcov hr
  generalize hH : (certOf cx ds).H = H at hstep hcov
  generalize hd : ds[j] = d at hstep hcov hr
  cases d with
  | label l =>
    simp only [RealOk] at hr
    simp only [flowAtF] at hstep
    simp only [dirIssues]
    split
    · rename_i he
      simp only [he, ite_true] at hr hstep
      simp [need, hr, hstep]
    · rename_i he
      simp only [he, Bool.false_eq_true, ite_false] at hr hstep
      have hc := hcov (l, C j) (by simp [edgeFlows, he])
      simp [need, hr, hstep, hc]
  | instr i =>
    obtain ⟨h1, h2, h3, h4⟩ := hr
    simp only [dirIssues, List.append_eq_nil_iff]
    refine ⟨⟨⟨?_, ?_⟩, by simp [need, h3]⟩, ?_⟩
    · rcases hσ : C j with _ | x
      · rfl
      · have := h1 x hσ
        simp only [pointIssues, instrIssues, List.append_eq_nil_iff]
        refine ⟨?_, ?_⟩
        · cases hs : isSign i
          · simp [need]
          · simp [need, this.1 hs]
        cases hk : authKey i with
        | none => rfl
        | some k => simp [need, this.2 k hk]
    · cases ha : Authed (C j) <;> simp_all [need]
    · simp only [flowAtF] at hstep
      generalize hk : kind cx (hereOf ds) ds j i = k at h4 hstep hcov
      simp only [edgeFlows, hk] at hcov
      cases k with
      | plain => simp [kindIssues, need, hstep, le_refl]
      | call => simp only [KindOk] at h4; simp [kindIssues, need, hstep, le_refl, h4]
      | stop => rfl
      | ret r =>
        simp only [KindOk] at h4
        simp only [kindIssues]
        split
        · rename_i x hx; simp [need, h4 x hx]
        · rfl
      | retaa k =>
        simp only [KindOk] at h4
        simp only [kindIssues]
        split
        · rename_i x hx; simp [need, h4 x hx]
        · rfl
      | jump d =>
        simp only [KindOk] at h4
        simp only [kindIssues, List.append_eq_nil_iff]
        refine ⟨?_, edgeIssues_nil h4.2 fun l' hl => by
          cases hl; exact hcov (l', (C j).map (next · i)) (by simp)⟩
        cases hs : Straight (C j)
        · simp [need]
        · simp [need, h4.1 hs]
      | cond d =>
        simp only [KindOk] at h4
        simp only [kindIssues, List.append_eq_nil_iff]
        refine ⟨⟨by simp [need, h4.1], edgeIssues_nil h4.2 fun l' hl => by
          cases hl; exact hcov (l', (C j).map (next · i)) (by simp)⟩, by simp [need, hstep, le_refl]⟩
      | loop =>
        simp only [KindOk] at h4
        simp [kindIssues, need, hstep, le_refl, h4]
      | dispatch cs =>
        simp only [KindOk] at h4
        simp only [kindIssues, List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
        refine ⟨by simp [need, h4.1], fun c hc => edgeIssues_nil (h4.2 c hc) fun l hl =>
          hcov (l, (C j).map (next · i)) ?_⟩
        simp only [List.mem_filterMap]
        exact ⟨c, hc, by rw [hl]⟩
      | bad why =>
        simp only [KindOk] at h4
        simp [kindIssues, need, h4]
  | byteArray _ => simp [dirIssues, need, flowAtF] at hstep ⊢; simp [hstep, le_refl]
  | word _ _ => simp [dirIssues, need, flowAtF] at hstep ⊢; simp [hstep, le_refl]

/-- The directives among items. -/
def krakenCount : List Item → Nat
  | [] => 0
  | .kraken _ :: r => krakenCount r + 1
  | _ :: r => krakenCount r

theorem codePads_go_le : ∀ (n : Nat) (l : List (Item × Nat)) (jk : Nat × Nat),
    jk ∈ codePads.go n l → jk.1 ≤ n + krakenCount (l.map Prod.fst)
  | _, [], _, h => by simp [codePads.go] at h
  | n, (it, k) :: r, jk, h => by
    cases it with
    | kraken d =>
      have := codePads_go_le (n + 1) r jk h
      simp only [List.map_cons, krakenCount]; omega
    | align a b =>
      simp only [codePads.go, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · have := codePads_go_le n r jk h; simpa [krakenCount] using this
    | _ => have := codePads_go_le n r jk h; simpa [krakenCount] using this

theorem krakenCount_eq : ∀ items : List Item, krakenCount items = (codeDirs items).size
  | [] => rfl
  | it :: r => by
    have := krakenCount_eq r
    cases it <;> simp_all [krakenCount, codeDirs]

/-- An alignment pads before a directive or at the end. -/
theorem codePads_le (items : List Item) : ∀ jk ∈ codePads items, jk.1 ≤ (codeDirs items).size := by
  intro jk h
  have := codePads_go_le 0 items.zipIdx jk h
  rw [List.zipIdx_map_fst, krakenCount_eq] at this
  omega

/-- **The completeness criterion for a code section entry**: a valid typing under which every
directive's real obligations hold, no data, nothing reaching the end, and no alignment where a
typed state is authenticated (in the window between the authentication and the return), gives
no issue. -/
theorem entryIssues_nil (cx : Ctx) (si : Nat) (s : Section) (ty : Typing)
    (hv : ty.Valid cx (codeDirs s.items))
    (hreal : ∀ j (h : j < (codeDirs s.items).size) (σ : Option St), Ok (ty.T j) σ →
      RealOk cx (hereOf (codeDirs s.items)) (codeDirs s.items) j σ (codeDirs s.items)[j])
    (hend : ∀ x, ty.T (codeDirs s.items).size x → False)
    (hdata : ∀ it ∈ s.items, execData it = false)
    (hpads : ∀ jk ∈ codePads s.items, ∀ σ, Ok (ty.T jk.1) σ → Authed σ = false) :
    entryIssues cx si s = [] := by
  have ht := (certOf_typed hv).2
  have hstart := (certOf_step cx (codeDirs s.items)).1
  unfold entryIssues
  simp only [certOf_ok, List.append_eq_nil_iff, List.map_eq_nil_iff, List.flatMap_eq_nil_iff,
    List.filterMap_eq_nil_iff]
  refine ⟨⟨⟨⟨⟨by simp, fun it hit => by simp [hdata it.1 (List.fst_mem_of_mem_zipIdx hit)]⟩,
    fun j hj => ?_⟩, fun jk hjk => ?_⟩, by simp [need, hstart]⟩, ?_⟩
  · have hj' := List.mem_range.mp hj
    rw [Array.getElem?_eq_getElem hj']
    simp only [List.map_eq_nil_iff]
    exact dirIssues_nil cx _ j hj' (hreal j hj' _ (ht j (by omega)))
  · have hle := codePads_le s.items jk hjk
    have := hpads jk hjk _ (ht jk.1 hle)
    simp [need, this]
  · have := ht _ (Nat.le_refl _)
    rcases h : (certOf cx (codeDirs s.items)).C (codeDirs s.items).size with _ | x
    · simp [need]
    · rw [h] at this; exact absurd this (hend x)

end AArch64Asm.Pac
