/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.GuardStep
public import Std.Data.TreeSet.Lemmas

/-!
# The code shape of the caller's guard

Milestone 21, step 21.6: the static facts about a body that the caller's guard
(`AArch64Asm.Frame.Proof.DynGuard`) reads its steps from, which `Frame.function` checks for
every function it emits (`guardCheck`, in `AArch64Asm.Frame.Function`).

* `ownPosFrom`, `BodyPos`: the body's own positions (every index of a part but an early return,
  whose first is its exit, and the body's end) and their addresses. `BodyRows`: each is body-row
  code (`bodyCode`), the code `BodyInvPD` asks about.
* `GuardCode`: at each own position that is not an exit, a label followed by an own position,
  or an instruction whose step the guard can read from `Writes.ofInstr` and its kind
  (`InstrOk`): in a dynamic frame it does not write `x29`; a call returns to an own position;
  a `br` goes to a `dispatch` part's declared targets, own labels (`TargetOk`); anything else
  is not a return, falls through to an own position, branches only to own labels (`BrOk`), and
  keeps `sp`, or, in a dynamic frame only, lowers it onto a probe (an allocation's descent) or
  is a release's `mov sp, x16` after its check (`relLabel`: `cmp sp, x16; b.ls l; brk; l:`),
  whose label no other branch targets.
* **The check at emission**: `guardCheck_sound`, a body `guardCheck` accepts has `GuardCode` and
  `BodyRows` (from what its tables mean, `TabsSound`: each bit and set read back as the
  property it stands for, and the releases' labels distinct, `allNew_unique`), and
  `function_guard`, so every function `Frame.function` emits has both.
* The address facts: the patterns' addresses are reached only through their own code
  (`succ_ne_mov`, `succ_ne_bls`, `label_ne_mov`, `label_ne_bls`, `start_ne_rel`), and the
  pattern's steps (`path_cmp`, `path_bls`, `path_mov`, `path_trap`).
* `own_row`: an own position is an exit's address or an own instruction's, with its shape.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Writes
open AArch64Asm.Link
open AArch64Asm.Emit (ins)
open AArch64Asm.Frame.FnPart (branchTarget? isReturn)

@[expose] public section

namespace AArch64Asm.Frame

/-! ## The body's own positions -/

theorem partPos_of_ne (c : CheckedFrameConfig) (k : Nat) {pt : FnPart}
    (h : pt ≠ .earlyReturn) : partPos c k pt = List.range' k (partCode c pt).length := by
  cases pt <;> first | rfl | exact absurd rfl h

theorem self_mem_ownPosFrom (c : CheckedFrameConfig) :
    ∀ (k : Nat) (ps : List FnPart), k ∈ ownPosFrom c k ps
  | k, [] => List.mem_singleton_self k
  | k, pt :: ps => by
    rw [ownPosFrom]
    by_cases hpt : pt = .earlyReturn
    · subst hpt
      exact List.mem_append_left _ (List.mem_singleton_self k)
    · rw [partPos_of_ne c k hpt]
      rcases Nat.eq_zero_or_pos (partCode c pt).length with h0 | hpos
      · refine List.mem_append_right _ ?_
        have := self_mem_ownPosFrom c (k + (partCode c pt).length) ps
        rw [h0, Nat.add_zero] at this ⊢
        exact this
      · exact List.mem_append_left _ (List.mem_range'_1.mpr ⟨Nat.le_refl _, by omega⟩)

/-- **The body's own code, by position**: the addresses, linked in `W` from index `start`, of
the body's own positions (`ownPosFrom`). -/
def BodyPos (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Layout W] (start : Nat)
    (pc : Int64) : Prop :=
  ∃ x ∈ ownPosFrom c 0 parts, pc = W.toExecutable.addrOf (start + (enter c).prog.length + x)

theorem exists_of_isLabelAt {p : Code} {y : Nat} (h : isLabelAt p y = true) :
    ∃ l, p[y]? = some (.label l) := by
  unfold isLabelAt at h
  split at h
  · rename_i l hl
    exact ⟨l, hl⟩
  · cases h

/-- **The body's own positions are its body-row code** (a static fact about the emitted CFI,
decided for a given body): each, past the prologue, is an index of `bodyIdx`, or labels up to
one (a label's address is its next directive's). -/
def BodyRows (c : CheckedFrameConfig) (name : String) (parts : List FnPart) : Prop :=
  ∀ x ∈ ownPosFrom c 0 parts, ∃ m ∈ bodyIdx c parts, (enter c).prog.length + x ≤ m ∧
    (List.range' ((enter c).prog.length + x) (m - ((enter c).prog.length + x))).all
      (isLabelAt (fnProg c name parts)) = true

instance (c : CheckedFrameConfig) (name : String) (parts : List FnPart) :
    Decidable (BodyRows c name parts) := by
  unfold BodyRows; infer_instance

/-! ## A linked copy -/

/-- **`q` linked in `W` from index `b`**: each directive of `q` at its place, but a `bl sym`,
which may be linked to a `bl` by an offset (`LinkedAs`). -/
def LinkedAt (W : Code) (b : Nat) (q : Code) : Prop :=
  ∀ i d, q[i]? = some d → ∃ d', W[b + i]? = some d' ∧
    (d' = d ∨ ∃ sym off, Seq.bl sym = [d] ∧ Seq.blRel off = [d'])

theorem LinkedAs.get' : ∀ {p q : Code} {i : Nat} {d : Directive}, LinkedAs p q →
    p[i]? = some d → ∃ d', q[i]? = some d' ∧
      (d' = d ∨ ∃ sym off, Seq.bl sym = [d] ∧ Seq.blRel off = [d'])
  | [], [], _, _, _, h => by simp at h
  | d :: _, d' :: _, 0, _, ⟨hd, _⟩, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢
    subst h
    exact ⟨d', rfl, hd⟩
  | _ :: _, _ :: _, i + 1, _, ⟨_, h⟩, hi => by
    simp only [List.getElem?_cons_succ] at hi ⊢
    exact LinkedAs.get' h hi

/-- **A linked function is linked at its place** in the unit. -/
theorem linkedAt_of {q fl : Code} (h : LinkedAs q fl) (before after : Code) :
    LinkedAt (before ++ (fl ++ after)) before.length q := fun i d hd => by
  obtain ⟨d', hd', h'⟩ := LinkedAs.get' h hd
  refine ⟨d', ?_, h'⟩
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hd').1]
  exact hd'

namespace LinkedAt

variable {W : Code} {b : Nat} {q : Code}

/-- A label is linked as itself. -/
theorem label (h : LinkedAt W b q) {i : Nat} {l : Kraken.Label} (hd : q[i]? = some (.label l)) :
    W[b + i]? = some (.label l) := by
  obtain ⟨d', hd', h' | ⟨sym, off, h1, -⟩⟩ := h i _ hd
  · rw [hd', h']
  · simp [Seq.bl] at h1

/-- A directive other than a `bl sym` is linked as itself. -/
theorem eq (h : LinkedAt W b q) {i : Nat} {d : Directive} (hd : q[i]? = some d)
    (hbl : ∀ sym, Seq.bl sym ≠ [d]) : W[b + i]? = some d := by
  obtain ⟨d', hd', h' | ⟨sym, off, h1, -⟩⟩ := h i _ hd
  · rw [hd', h']
  · exact absurd h1 (hbl sym)

/-- **An instruction is linked as an instruction**: itself, or for a `bl sym` a `bl` by an
offset, a call as well. -/
theorem instr (h : LinkedAt W b q) {i : Nat} {ins : Instr} (hd : q[i]? = some (.instr ins)) :
    ∃ ins', W[b + i]? = some (.instr ins') ∧
      (ins' = ins ∨ isCall (.instr ins) = true ∧ isCall (.instr ins') = true ∧
        Writes.ofInstr ins' = { xregs := [.X30] }) := by
  obtain ⟨d', hd', h' | ⟨sym, off, h1, h2⟩⟩ := h i _ hd
  · subst h'
    exact ⟨ins, hd', .inl rfl⟩
  · simp only [Seq.bl, List.cons.injEq, and_true] at h1
    simp only [Seq.blRel, List.cons.injEq, and_true] at h2
    subst h2
    cases h1
    exact ⟨_, hd', .inr ⟨rfl, rfl, rfl⟩⟩

end LinkedAt

/-- **A label run keeps the address**: from `i` up to `m`, over labels of `q` linked in `W` from
`b`. -/
theorem addrOf_labels {W : Code} [WellFormedLayout W] {q : Code} {b : Nat}
    (hq : LinkedAt W b q) :
    ∀ (n i : Nat), (List.range' i n).all (isLabelAt q) = true →
      W.toExecutable.addrOf (b + i) = W.toExecutable.addrOf (b + (i + n))
  | 0, i, _ => rfl
  | n + 1, i, h => by
    rw [List.range'_succ, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨l, hl⟩ := exists_of_isLabelAt h.1
    have h1 := addrOf_label_succ (hq.label hl)
    rw [← h1, show b + i + 1 = b + (i + 1) by omega, addrOf_labels hq n (i + 1) h.2]
    congr 2
    omega

/-- **An own position is body-row code** (`BodyRows`): its address is a `bodyIdx` index's. -/
theorem BodyRows.bodyCode {c : CheckedFrameConfig} {name : String} {parts : List FnPart}
    (h : BodyRows c name parts) {W : Code} [WellFormedLayout W] {b : Nat}
    (hq : LinkedAt W b (fnProg c name parts)) {pc : Int64} (hp : BodyPos c parts W b pc) :
    AArch64Asm.Frame.bodyCode c parts W b pc := by
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨m, hm, hle, hl⟩ := h x hx
  refine ⟨m, hm, ?_⟩
  have := addrOf_labels hq _ _ hl
  rw [Nat.add_sub_cancel' hle, ← Nat.add_assoc] at this
  exact this

/-! ## The guard's code shape -/

section Shape

variable (c : CheckedFrameConfig) (name : String) (parts : List FnPart)

/-- **An own index** of `fnProg`: past the prologue, at an own position. -/
def OwnIdx (i : Nat) : Prop :=
  (enter c).prog.length ≤ i ∧ i - (enter c).prog.length ∈ ownPosFrom c 0 parts

instance (i : Nat) : Decidable (OwnIdx c parts i) := by unfold OwnIdx; infer_instance

/-- **A branch target of the instruction at `i`**: a label defined at an own index, which no
release's check at an own index uses, but the `b.ls` at `i`'s own. -/
def BrOk (i : Nat) (l : Kraken.Label) : Prop :=
  (∃ z < (fnProg c name parts).length, OwnIdx c parts z ∧
      (fnProg c name parts)[z]? = some (.label l)) ∧
    ∀ j < (fnProg c name parts).length, OwnIdx c parts j →
      relLabel (fnProg c name parts) j = some l → j = i + 3

/-- **A `br`'s declared target**: a label defined at an own index, which no release's check at
an own index uses. -/
def TargetOk (l : Kraken.Label) : Prop :=
  (∃ z < (fnProg c name parts).length, OwnIdx c parts z ∧
      (fnProg c name parts)[z]? = some (.label l)) ∧
    ∀ j < (fnProg c name parts).length, OwnIdx c parts j →
      relLabel (fnProg c name parts) j ≠ some l

/-- **The direct branch target of the instruction at `i`** (`branchTarget?`): none, or a label
it may branch to (`BrOk`). -/
def BrTargetOk (i : Nat) : Option ConstExpr → Prop
  | none => True
  | some (.label l) => BrOk c name parts i l
  | some _ => False

instance (i : Nat) (t : Option ConstExpr) : Decidable (BrTargetOk c name parts i t) := by
  unfold BrTargetOk BrOk; split <;> infer_instance

/-- **The guard's shape of the instruction at own index `i`**: in a dynamic frame it does not
write `x29`; a call is in a frame with a record and returns to an own index; a `br` is read
from its targets; anything else is not a return, falls through to an own index, branches only
to `BrOk` labels, and keeps `sp`, or, in a dynamic frame, lowers it onto a probe or is a
release's `mov sp, x16` after its check. -/
def InstrOk (i : Nat) (ins : Instr) : Prop :=
  (c.cfg.dynamic = true → ∀ r ∈ (Writes.ofInstr ins).xregs, r ≠ .X29) ∧
    if isCall (.instr ins) = true then c.cfg.record = true ∧ OwnIdx c parts (i + 1)
    else if isBrDir (.instr ins) = true then True
    else isReturn ins = false ∧ OwnIdx c parts (i + 1) ∧
      BrTargetOk c name parts i (branchTarget? ins) ∧
      ((Writes.ofInstr ins).sp = false ∨ c.cfg.dynamic = true ∧
        ((fnProg c name parts)[i + 1]? = some probeInstr ∨
          ((enter c).prog.length + 4 ≤ i ∧ (relLabel (fnProg c name parts) i).isSome)))

instance (i : Nat) (ins : Instr) : Decidable (InstrOk c name parts i ins) := by
  unfold InstrOk; infer_instance

/-- **The guard's shape at own index `i`**: a label followed by an own index, or an instruction
with its shape (`InstrOk`). -/
def RowOk (i : Nat) : Prop :=
  match (fnProg c name parts)[i]? with
  | some (.label _) => OwnIdx c parts (i + 1)
  | some (.instr ins) => InstrOk c name parts i ins
  | _ => False

instance (i : Nat) : Decidable (RowOk c name parts i) := by
  unfold RowOk; split <;> infer_instance

/-- **An exit's shape** at index `j`: an instruction other than a call (the epilogue's first). -/
def ExitOk (j : Nat) : Prop :=
  match (fnProg c name parts)[j]? with
  | some (.instr ins) => isCall (.instr ins) = false
  | _ => False

instance (j : Nat) : Decidable (ExitOk c name parts j) := by
  unfold ExitOk; split <;> infer_instance

/-- **The guard's code shape of a function's body** (a static fact, decided for a given
body): every own position but an exit has its row's shape (`RowOk`), every `dispatch` part's
declared target is an own label (`TargetOk`), and every exit is an instruction other than a call
(`ExitOk`). -/
def GuardCode : Prop :=
  (∀ x ∈ ownPosFrom c 0 parts, x ∉ exits c parts →
      RowOk c name parts ((enter c).prog.length + x)) ∧
    (∀ bb ∈ dispatchBrs c parts, ∀ l ∈ bb.2, TargetOk c name parts l) ∧
    ∀ x ∈ exits c parts, ExitOk c name parts ((enter c).prog.length + x)

instance : Decidable (GuardCode c name parts) := by
  unfold GuardCode TargetOk; infer_instance

end Shape

/-! ## The check at emission -/

theorem isSet_markAll : ∀ (xs : List Nat) (a : Array Bool) (j : Nat),
    isSet (markAll xs a) j = true → isSet a j = true ∨ j ∈ xs
  | [], _, _, h => .inl h
  | x :: xs, a, j, h => by
    rcases isSet_markAll xs (a.setIfInBounds x true) j h with h | h
    · by_cases hx : x = j
      · exact .inr (hx ▸ List.mem_cons_self ..)
      · left
        simpa [isSet, Array.getElem?_setIfInBounds, hx] using h
    · exact .inr (List.mem_cons_of_mem _ h)

/-- A bit set in a blank array is one of the marked indices. -/
theorem mem_of_isSet {xs : List Nat} {n j : Nat}
    (h : isSet (markAll xs (Array.replicate n false)) j = true) : j ∈ xs := by
  rcases isSet_markAll xs _ j h with h | h
  · simp only [isSet, Array.getElem?_replicate] at h
    split at h <;> simp at h
  · exact h

theorem allNew_fresh : ∀ (ps : List (Kraken.Label × Nat)) (s : Std.TreeSet Kraken.Label compare),
    allNew ps s = true → ∀ p ∈ ps, s.contains p.1 = false
  | [], _, _, _, hp => nomatch hp
  | (l, x) :: ps, s, h, p, hp => by
    simp only [allNew, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · have := allNew_fresh ps _ h.2 p hp
      rw [Std.TreeSet.contains_insert, Bool.or_eq_false_iff] at this
      exact this.2

/-- The labels `allNew` accepts are distinct: one index per label. -/
theorem allNew_unique : ∀ {ps : List (Kraken.Label × Nat)} {s : Std.TreeSet Kraken.Label compare},
    allNew ps s = true → ∀ {l : Kraken.Label} {j j' : Nat}, (l, j) ∈ ps → (l, j') ∈ ps → j = j'
  | [], _, _, _, _, _, hj, _ => nomatch hj
  | (l₀, x) :: ps, s, h, l, j, j', hj, hj' => by
    simp only [allNew, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    have fresh := allNew_fresh ps _ h.2
    have hin : (s.insert l₀).contains l₀ = true := Std.TreeSet.contains_insert_self
    rcases List.mem_cons.mp hj with he | hj <;> rcases List.mem_cons.mp hj' with he' | hj'
    · cases he; cases he'; rfl
    · cases he
      exact absurd (fresh _ hj') (by simp [hin])
    · cases he'
      exact absurd (fresh _ hj) (by simp [hin])
    · exact allNew_unique h.2 hj hj'

section Check

variable {c : CheckedFrameConfig} {name : String} {parts : List FnPart}

/-- **What `guardCheck`'s tables mean** for the function, with `sites` its release checks. -/
structure TabsSound (c : CheckedFrameConfig) (name : String) (parts : List FnPart)
    (T : GuardTabs) (sites : List (Kraken.Label × Nat)) : Prop where
  dyn : T.dyn = c.cfg.dynamic
  record : T.record = c.cfg.record
  code : T.code = (fnProg c name parts).toArray
  n0 : T.n0 = (enter c).prog.length
  own : ∀ j, isSet T.own j = true → OwnIdx c parts j
  exit : ∀ x, isSet T.exit x = true → x ∈ exits c parts
  body : ∀ m, isSet T.body m = true → m ∈ bodyIdx c parts
  defs : ∀ l, T.defs.contains l = true → ∃ z < (fnProg c name parts).length, OwnIdx c parts z ∧
    (fnProg c name parts)[z]? = some (.label l)
  site : ∀ j l, OwnIdx c parts j → relLabel (fnProg c name parts) j = some l → (l, j) ∈ sites
  rels : ∀ l j, (l, j) ∈ sites → T.rels.contains l = true
  uniq : ∀ {l j j'}, (l, j) ∈ sites → (l, j') ∈ sites → j = j'

theorem guardTabs_sound
    (h : allNew (relSites (fnProg c name parts).toArray (enter c).prog.length
      (ownPosFrom c 0 parts)) {} = true) :
    TabsSound c name parts (guardTabs c (fnProg c name parts).toArray (exits c parts)
      (bodyIdx c parts) (ownPosFrom c 0 parts)
      (relSites (fnProg c name parts).toArray (enter c).prog.length (ownPosFrom c 0 parts)))
      (relSites (fnProg c name parts).toArray (enter c).prog.length (ownPosFrom c 0 parts)) where
  dyn := rfl
  record := rfl
  code := rfl
  n0 := rfl
  own j hj := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_of_isSet hj)
    exact ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact hx⟩
  exit _ hx := mem_of_isSet hx
  body _ hm := mem_of_isSet hm
  defs l hl := by
    simp only [guardTabs, Std.TreeSet.contains_ofList, List.contains_iff_mem, ownLabels,
      List.mem_filterMap] at hl
    obtain ⟨x, hx, he⟩ := hl
    split at he
    · rename_i l' hq
      cases he
      rw [List.getElem?_toArray] at hq
      exact ⟨_, (List.getElem?_eq_some_iff.mp hq).1,
        ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact hx⟩, hq⟩
    · cases he
  site j l hj hr := by
    simp only [relSites, List.mem_filterMap]
    refine ⟨j - (enter c).prog.length, hj.2, ?_⟩
    rw [Nat.add_sub_cancel' hj.1, relLabelA_toArray, hr]
    rfl
  rels l j hs := by
    simp only [guardTabs, Std.TreeSet.contains_ofList, List.contains_iff_mem, List.mem_map]
    exact ⟨_, hs, rfl⟩
  uniq := allNew_unique h

variable {T : GuardTabs} {sites : List (Kraken.Label × Nat)}

theorem brOk_sound (hT : TabsSound c name parts T sites) {i : Nat} {l : Kraken.Label}
    (h : T.brOk i l = true) : BrOk c name parts i l := by
  simp only [GuardTabs.brOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_true_eq] at h
  refine ⟨hT.defs l h.1, fun j _ hj hr => ?_⟩
  have hs := hT.site j l hj hr
  rcases h.2 with h0 | ⟨ho, hr'⟩
  · rw [hT.rels l j hs] at h0
    cases h0
  · rw [hT.code, relLabelA_toArray] at hr'
    exact hT.uniq hs (hT.site _ _ (hT.own _ ho) hr')

theorem targetOk_sound (hT : TabsSound c name parts T sites) {l : Kraken.Label}
    (h : T.targetOk l = true) : TargetOk c name parts l := by
  simp only [GuardTabs.targetOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  refine ⟨hT.defs l h.1, fun j _ hj hr => ?_⟩
  rw [hT.rels l j (hT.site j l hj hr)] at h
  exact absurd h.2 (by decide)

theorem brTargetOk_sound (hT : TabsSound c name parts T sites) {i : Nat} :
    ∀ {t : Option ConstExpr}, T.brTargetOk i t = true → BrTargetOk c name parts i t
  | none, _ => trivial
  | some e, h => by
    cases e
    all_goals first | exact brOk_sound hT h | exact absurd h (by simp [GuardTabs.brTargetOk])

theorem instrOk_sound (hT : TabsSound c name parts T sites) {i : Nat} {ins : Instr}
    (h : T.instrOk i ins = true) : InstrOk c name parts i ins := by
  unfold GuardTabs.instrOk at h
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, hT.dyn,
    decide_eq_true_eq] at h
  refine ⟨fun hd => h.1.resolve_left (by rw [hd]; decide), ?_⟩
  have h2 := h.2
  cases hc : isCall (.instr ins)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    cases hb : isBrDir (.instr ins)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_true_eq] at h2
      obtain ⟨⟨⟨hr, ho⟩, ht⟩, hs⟩ := h2
      refine ⟨hr, hT.own _ ho, brTargetOk_sound hT ht, ?_⟩
      rw [hT.code, List.getElem?_toArray, hT.n0, relLabelA_toArray] at hs
      rcases hs with hs | ⟨hd, hs | hs⟩
      · exact .inl hs
      · exact .inr ⟨hd, .inl hs⟩
      · exact .inr ⟨hd, .inr hs⟩
    · simp only [↓reduceIte]
  · simp only [hc, ↓reduceIte, Bool.and_eq_true, hT.record] at h2 ⊢
    exact ⟨h2.1, hT.own _ h2.2⟩

theorem rowOk_sound (hT : TabsSound c name parts T sites) {i : Nat} (h : T.rowOk i = true) :
    RowOk c name parts i := by
  unfold GuardTabs.rowOk at h
  rw [hT.code, List.getElem?_toArray] at h
  unfold RowOk
  split at h
  · rename_i l hq
    rw [hq]
    exact hT.own _ h
  · rename_i ins hq
    rw [hq]
    exact instrOk_sound hT h
  · cases h

theorem exitOk_sound (hT : TabsSound c name parts T sites) {j : Nat} (h : T.exitOk j = true) :
    ExitOk c name parts j := by
  unfold GuardTabs.exitOk at h
  rw [hT.code, List.getElem?_toArray] at h
  unfold ExitOk
  split at h
  · rename_i ins hq
    rw [hq]
    simpa using h
  · cases h

/-- From `rowsOk` at every own index, every own index reaches body-row code over labels. -/
theorem rows_of (hT : TabsSound c name parts T sites)
    (hall : ∀ j, OwnIdx c parts j → T.rowsOk j = true) (i : Nat) (hi : OwnIdx c parts i) :
    ∃ m ∈ bodyIdx c parts, i ≤ m ∧
      (List.range' i (m - i)).all (isLabelAt (fnProg c name parts)) = true := by
  have h := hall i hi
  unfold GuardTabs.rowsOk at h
  rw [hT.code, List.getElem?_toArray, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hb | ⟨hl, ho⟩
  · exact ⟨i, hT.body _ hb, Nat.le_refl _, by simp⟩
  · split at hl
    · rename_i l hq
      have hlt : i < (fnProg c name parts).length := (List.getElem?_eq_some_iff.mp hq).1
      obtain ⟨m, hm, hle, hall'⟩ := rows_of hT hall (i + 1) (hT.own _ ho)
      refine ⟨m, hm, by omega, ?_⟩
      rw [show m - i = (m - (i + 1)) + 1 by omega, List.range'_succ, List.all_cons, hall',
        Bool.and_true]
      simp [isLabelAt, hq]
    · cases hl
termination_by (fnProg c name parts).length - i

/-- A `dispatch` `br`'s declared targets are its part's (`FnPart.brTargets`): `guardCheck`
reads each part's list once. -/
theorem mem_brTargets {bb : Nat × List Kraken.Label} {l : Kraken.Label} (hl : l ∈ bb.2) :
    ∀ {k : Nat} {ps : List FnPart}, bb ∈ dispatchBrsFrom c k ps → l ∈ FnPart.brTargets ps
  | _, [], h => by simp [dispatchBrsFrom] at h
  | k, p :: ps, h => by
    cases p with
    | dispatch f ts =>
      simp only [dispatchBrsFrom, List.mem_append, List.mem_filterMap] at h
      simp only [FnPart.brTargets, List.mem_append]
      rcases h with ⟨⟨d, j⟩, -, he⟩ | h
      · split at he
        · cases he; exact .inl hl
        · cases he
      · exact .inr (mem_brTargets hl h)
    | earlyReturn =>
      simp only [dispatchBrsFrom, FnPart.brTargets] at h ⊢; exact mem_brTargets hl h
    | code => simp only [dispatchBrsFrom, FnPart.brTargets] at h ⊢; exact mem_brTargets hl h
    | dynAlloc => simp only [dispatchBrsFrom, FnPart.brTargets] at h ⊢; exact mem_brTargets hl h
    | alloca => simp only [dispatchBrsFrom, FnPart.brTargets] at h ⊢; exact mem_brTargets hl h
    | mark => simp only [dispatchBrsFrom, FnPart.brTargets] at h ⊢; exact mem_brTargets hl h
    | release => simp only [dispatchBrsFrom, FnPart.brTargets] at h ⊢; exact mem_brTargets hl h

/-- **The check is sound**: a body `guardCheck` accepts has the guard's code shape and its own
positions are body-row code. -/
theorem guardCheck_sound (h : guardCheck c name parts = true) :
    GuardCode c name parts ∧ BodyRows c name parts := by
  rw [guardCheck_eq] at h
  simp only [guardCheckOf, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hnew, hown⟩, hdisp⟩, hex⟩ := h
  have hT := guardTabs_sound hnew
  have hall : ∀ j, OwnIdx c parts j → GuardTabs.rowsOk _ j = true := fun j hj => by
    have := (hown _ hj.2).2
    rwa [Nat.add_sub_cancel' hj.1] at this
  refine ⟨⟨fun x hx hne => ?_, fun bb hbb l hl => targetOk_sound hT ?_,
    fun x hx => exitOk_sound hT ?_⟩, fun x hx => ?_⟩
  · have h1 := (hown x hx).1
    rw [Bool.or_eq_true] at h1
    rcases h1 with he | hr
    · exact absurd (hT.exit _ he) hne
    · exact rowOk_sound hT hr
  · exact hdisp l (mem_brTargets hl hbb)
  · rw [← hT.n0]; exact hex x hx
  · exact rows_of hT hall _ ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact hx⟩

end Check

/-- **Emission checks the guard's code**: every function that `Frame.function` emits, static or
dynamic, has the guard's code shape (`GuardCode`) and its own positions are body-row code
(`BodyRows`). -/
theorem function_guard {cfg : FrameConfig} {name : String} {parts : List FnPart}
    {items : List Item} (hf : Frame.function cfg name parts = .ok items)
    {c : CheckedFrameConfig} (hc : cfg.checked = .ok c) :
    GuardCode c name parts ∧ BodyRows c name parts := by
  refine guardCheck_sound ?_
  cases hg : guardCheck c name parts
  · exfalso
    simp only [Frame.function, hc, hg, Bool.not_false, ↓reduceIte, bind,
      Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hf
    repeat' split at hf
    all_goals cases hf
  · rfl


/-- A direct branch target the guard accepts is an own label (`BrOk`). -/
theorem BrTargetOk.label {c : CheckedFrameConfig} {name : String} {parts : List FnPart}
    {i : Nat} {t : ConstExpr} (h : BrTargetOk c name parts i (some t)) :
    ∃ l, t = .label l ∧ BrOk c name parts i l := by
  cases t
  all_goals first | exact ⟨_, rfl, h⟩ | exact (h : False).elim

/-! ## Release checks -/

variable {q : Code} {j : Nat} {l : Kraken.Label}

theorem relLabel_spec (h : relLabel q j = some l) :
    4 ≤ j ∧ q[j]? = some movSpX16 ∧ q[j - 1]? = some (.label l) ∧ q[j - 2]? = some trapInstr ∧
      q[j - 3]? = some (blsTo l) ∧ q[j - 4]? = some cmpSpX16 := by
  unfold relLabel at h
  split at h
  · rename_i l' hl
    split at h
    · rename_i hc
      cases h
      exact ⟨hc.1, hc.2.1, hl, hc.2.2⟩
    · cases h
  · cases h

/-! ## Addresses of a release's check -/

section Addr

variable {W : Code} [lW : WellFormedLayout W] {b : Nat} (hq : LinkedAt W b q)
include hq

omit lW in
theorem instr_at {m : Nat} {ins : Instr} (hm : q[m]? = some (.instr ins)) :
    ∃ ins', W[b + m]? = some (.instr ins') := by
  obtain ⟨ins', h, -⟩ := hq.instr hm
  exact ⟨ins', h⟩

omit lW in
/-- The pattern's instructions, linked. -/
theorem rel_at (h : relLabel q j = some l) :
    W[b + j]? = some movSpX16 ∧ W[b + (j - 2)]? = some trapInstr ∧
      W[b + (j - 3)]? = some (blsTo l) ∧ W[b + (j - 4)]? = some cmpSpX16 := by
  obtain ⟨-, h0, -, h2, h3, h4⟩ := relLabel_spec h
  exact ⟨hq.eq h0 (by simp [Seq.bl, movSpX16, addImm, Emit.ins]),
    hq.eq h2 (by simp [Seq.bl, trapInstr, Emit.ins]),
    hq.eq h3 (by simp [Seq.bl, blsTo, Emit.ins]), hq.eq h4 (by simp [Seq.bl, cmpSpX16, Emit.ins])⟩

/-- **The fall-through of an instruction other than a trap is not a release's `mov`**: a
`brk` and the label are between them, or the instruction is past it. -/
theorem succ_ne_mov {m : Nat} {ins : Instr} (hm : q[m]? = some (.instr ins))
    (hnt : q[m]? ≠ some trapInstr) (h : relLabel q j = some l) :
    W.toExecutable.addrOf (b + (m + 1)) ≠ W.toExecutable.addrOf (b + j) := by
  obtain ⟨hj4, -, h1, h2, -, -⟩ := relLabel_spec h
  obtain ⟨-, hbrk, -, -⟩ := rel_at hq h
  obtain ⟨ins', hW⟩ := instr_at hq hm
  rcases Nat.lt_or_ge (m + 1) (j - 1) with hlt | hge
  · exact fun he => addrOf_ne_of_between hbrk (size_pos_of_instr hbrk) (by omega) (by omega)
      he.symm
  · rcases Nat.lt_or_ge (m + 1) (j + 1) with hlt' | hge'
    · rcases Nat.lt_or_ge m (j - 1) with h3 | h3
      · rw [show m = j - 2 by omega] at hm hnt; exact absurd h2 hnt
      · rw [show m = j - 1 by omega] at hm; rw [hm] at h1; cases h1
    · exact addrOf_ne_of_between hW (size_pos_of_instr hW) (by omega) (by omega)

/-- **The fall-through of an instruction is a release's `b.ls` only from its `cmp`**. -/
theorem succ_ne_bls {m : Nat} {ins : Instr} (hm : q[m]? = some (.instr ins)) (hne : m + 4 ≠ j)
    (h : relLabel q j = some l) :
    W.toExecutable.addrOf (b + (m + 1)) ≠ W.toExecutable.addrOf (b + (j - 3)) := by
  obtain ⟨hj4, -⟩ := relLabel_spec h
  obtain ⟨-, -, -, hcmp⟩ := rel_at hq h
  obtain ⟨ins', hW⟩ := instr_at hq hm
  rcases Nat.lt_or_ge (m + 1) (j - 3) with hlt | hge
  · exact fun he => addrOf_ne_of_between hcmp (size_pos_of_instr hcmp) (by omega) (by omega)
      he.symm
  · exact addrOf_ne_of_between hW (size_pos_of_instr hW) (by omega) (by omega)

/-- **A label is not at a release's `b.ls`**: the `cmp` or the `b.ls` is between them. -/
theorem label_ne_bls {z : Nat} {l' : Kraken.Label} (hz : q[z]? = some (.label l'))
    (h : relLabel q j = some l) :
    W.toExecutable.addrOf (b + z) ≠ W.toExecutable.addrOf (b + (j - 3)) := by
  obtain ⟨hj4, -, -, -, h3, -⟩ := relLabel_spec h
  obtain ⟨-, -, hbls, hcmp⟩ := rel_at hq h
  rcases Nat.lt_or_ge z (j - 3) with hlt | hge
  · exact fun he => addrOf_ne_of_between hcmp (size_pos_of_instr hcmp) (by omega) (by omega)
      he.symm
  · rcases Nat.lt_or_ge (j - 3) z with h' | h'
    · exact addrOf_ne_of_between hbls (size_pos_of_instr hbls) (by omega) (by omega)
    · rw [show z = j - 3 by omega, h3] at hz; cases hz

/-- **A label at a release's `mov` is its check's label**. -/
theorem label_ne_mov {z : Nat} {l' : Kraken.Label} (hz : q[z]? = some (.label l'))
    (h : relLabel q j = some l) (hl : l' ≠ l) :
    W.toExecutable.addrOf (b + z) ≠ W.toExecutable.addrOf (b + j) := by
  obtain ⟨hj4, h0, h1, -⟩ := relLabel_spec h
  obtain ⟨hmov, hbrk, -, -⟩ := rel_at hq h
  rcases Nat.lt_or_ge z (j - 1) with hlt | hge
  · exact fun he => addrOf_ne_of_between hbrk (size_pos_of_instr hbrk) (by omega) (by omega)
      he.symm
  · rcases Nat.lt_or_ge j z with h' | h'
    · exact addrOf_ne_of_between hmov (size_pos_of_instr hmov) (by omega) (by omega)
    · rcases Nat.lt_or_ge z j with h'' | h''
      · rw [show z = j - 1 by omega, h1] at hz; cases hz; exact absurd rfl hl
      · rw [show z = j by omega, h0] at hz; cases hz

/-- **A start before a release's `cmp` is at neither its `b.ls` nor its `mov`**. -/
theorem start_ne_rel {o : Nat} (ho : o + 4 ≤ j) (h : relLabel q j = some l) :
    W.toExecutable.addrOf (b + o) ≠ W.toExecutable.addrOf (b + j) ∧
      W.toExecutable.addrOf (b + o) ≠ W.toExecutable.addrOf (b + (j - 3)) := by
  obtain ⟨-, -, -, hcmp⟩ := rel_at hq h
  exact ⟨fun he => addrOf_ne_of_between hcmp (size_pos_of_instr hcmp) (by omega) (by omega)
      he.symm,
    fun he => addrOf_ne_of_between hcmp (size_pos_of_instr hcmp) (by omega) (by omega) he.symm⟩

end Addr

/-! ## The steps of a release's check -/

section Steps

variable {W : Code} [lW : WellFormedLayout W] {R : SymbolResolver} {k : Nat} {u : MachineData}
  {ns : List Node} {st' : MachineState}

/-- **`cmp sp, x16`** sets the flags of `sp − x16`, and nothing else. -/
theorem path_cmp (hk : W[k]? = some cmpSpX16)
    (hp : Path (effA (Executable.withResolver W.toExecutable R) ⟨u, W.toExecutable.addrOf k⟩) ns
      (.next st')) :
    st' = ⟨{ u with
      status := StatusFlags.subs (u.regs.SP.toBitVec - (u.regs.getXReg .X16).toBitVec)
        u.regs.SP.toBitVec (u.regs.getXReg .X16).toBitVec }, W.toExecutable.addrOf (k + 1)⟩ :=
  next_of_stepToAt (step_at hk fun _ _ _ => by
    rw [extX, Interp.cmp_ext]
    simp only [apply_extend_uxtx, getRegOrZr64_xz]
    simp [spReg]) hp

/-- **`b.ls l`**, with `l` defined at `j`: the state unchanged, at `j` when `ls` holds, or at
the next address. -/
theorem path_bls {j : Nat} {l : Kraken.Label} (hj : W[j]? = some (.label l))
    (hk : W[k]? = some (blsTo l))
    (hp : Path (effA (Executable.withResolver W.toExecutable R) ⟨u, W.toExecutable.addrOf k⟩) ns
      (.next st')) :
    st'.data = u ∧ (st'.pc = W.toExecutable.addrOf j ∧ CondCode.LS.interp u.status = true ∨
      st'.pc = W.toExecutable.addrOf (k + 1)) := by
  cases hc : CondCode.LS.interp u.status
  · have h : StepToAt R W k (k + 1) u u := by
      show step1 _ _ _
      rw [Step.step1_at R hk, Interp.b_cond, hc]; rfl
    rw [next_of_stepToAt h hp]; simp
  · have h : StepToAt R W k j u u := by
      show step1 _ _ _
      rw [Step.step1_at R hk, Interp.b_cond, hc, label_target hj]; rfl
    rw [next_of_stepToAt h hp]; simp

/-- **`mov sp, x16`** sets `sp` to `x16`, at the next address. -/
theorem path_mov (hk : W[k]? = some movSpX16)
    (hp : Path (effA (Executable.withResolver W.toExecutable R) ⟨u, W.toExecutable.addrOf k⟩) ns
      (.next st')) :
    st'.pc = W.toExecutable.addrOf (k + 1) ∧
      st'.data.regs.SP.toBitVec = (u.regs.getXReg .X16).toBitVec := by
  rw [next_of_stepToAt (addImm_step (by decide) hk) hp]
  simp [spReg, xs]

/-- **A trap has no next state**. -/
theorem path_trap (hk : W[k]? = some trapInstr)
    (hp : Path (effA (Executable.withResolver W.toExecutable R) ⟨u, W.toExecutable.addrOf k⟩) ns
      (.next st')) : False := by
  have h := path_at hk (size_pos_of_instr hk) hp
  have hn : Nexts (fun _ => False)
      (AArch64Asm.Atomic.RawStep.T W.toExecutable.labels R trapInstr u
        ⟨W.toExecutable.addrOf k, W.toExecutable.addrOf (k + 1)⟩
        (W.toExecutable.addrOf (k + 1))) := by
    simp only [AArch64Asm.Atomic.RawStep.T, Directive.interp, Instr.interp, trapInstr, ins,
      Operation.interp]
    exact Nexts.exec (Nexts.reject trivial)
  exact hn _ _ h.resolvesTo

end Steps

/-! ## Jumps -/

/-- **A register branch does not write `sp`**. -/
theorem sp_of_isBr {ins : Instr} (h : isBrDir (.instr ins) = true) :
    (Writes.ofInstr ins).sp = false := by
  obtain ⟨w, op⟩ := ins
  cases op <;> simp [isBrDir, FnPart.isBr] at h
  simp [Writes.ofInstr, Writes.ofOp]

section Jumps

variable {L : Kraken.Labels} {Rs : SymbolResolver} {p : Std.Rco Int64} {a : Int64}

/-- **A jump of an instruction other than a call or a return is a direct branch's**, to its
target. -/
theorem jmp_target {ins : Instr} (hc : isCall (.instr ins) = false) (hr : isReturn ins = false)
    (h : JmpOk ins.operation p a) : ∃ t, branchTarget? ins = some t ∧ a = t.evalBranchTarget p := by
  obtain ⟨w, op⟩ := ins
  cases op <;> simp [JmpOk] at h <;> simp_all [isCall, isReturn, branchTarget?]

/-- **An operation that writes `sp` does not jump**. -/
theorem not_jmp_of_sp {ins : Instr} (hs : (Writes.ofInstr ins).sp = true) :
    ¬JmpOk ins.operation p a := by
  obtain ⟨w, op⟩ := ins
  cases op <;> simp [JmpOk] <;> simp [Writes.ofInstr, Writes.ofOp] at hs

end Jumps

/-! ## Own positions to their rows -/

section Norm

variable {c : CheckedFrameConfig} {name : String} {parts : List FnPart} {W : Code}
  [WellFormedLayout W] {b : Nat}

/-- **An own index is at an exit or at an own instruction** with its shape (`InstrOk`), over
the labels between them (`GuardCode`). -/
theorem own_row (hG : GuardCode c name parts) (hq : LinkedAt W b (fnProg c name parts)) :
    ∀ (n i : Nat), (fnProg c name parts).length - i = n → OwnIdx c parts i →
      (∃ x ∈ exits c parts,
          W.toExecutable.addrOf (b + i) = W.toExecutable.addrOf (b + (enter c).prog.length + x)) ∨
        ∃ m ins, OwnIdx c parts m ∧ (fnProg c name parts)[m]? = some (.instr ins) ∧
          InstrOk c name parts m ins ∧ W.toExecutable.addrOf (b + i) = W.toExecutable.addrOf (b + m)
  | n, i, hn, hi => by
    by_cases hx : i - (enter c).prog.length ∈ exits c parts
    · refine .inl ⟨_, hx, ?_⟩
      rw [Nat.add_assoc, Nat.add_sub_cancel' hi.1]
    have hR := hG.1 _ hi.2 hx
    rw [Nat.add_sub_cancel' hi.1] at hR
    unfold RowOk at hR
    split at hR
    · rename_i l hl
      have hlt := (List.getElem?_eq_some_iff.mp hl).1
      have h1 : W.toExecutable.addrOf (b + (i + 1)) = W.toExecutable.addrOf (b + i) := by
        rw [← Nat.add_assoc]; exact addrOf_label_succ (hq.label hl)
      rw [← h1]
      exact own_row hG hq (n - 1) (i + 1) (by omega) hR
    · rename_i ins hk
      exact .inr ⟨i, ins, hi, hk, hR, rfl⟩
    · exact hR.elim
  termination_by n => n

end Norm

end AArch64Asm.Frame
