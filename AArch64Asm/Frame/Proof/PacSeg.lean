/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.PacSteps

/-!
# Typing a section entry piece by piece

Milestone 21, step 21.10b. A section entry of generated functions is read as **segments**
(`Seg`): runs of directives, each with its own typing of the states before its directives. The
typing of the whole entry (`tyAt`) is the segments' one after another, and it is valid with its
real obligations met (`segs_valid`, the premises of `Pac.entryIssues_nil`) when each segment's
directives meet theirs (`SegOk`), where the state after a segment's last directive must be of
the next segment's first typing. The probe loops' back edges read the state three directives
before them (`Pac.flowAtF`'s `.loop`): a loop's head in a segment is followed by the rest of the
loop there (`LoopFree`), and no segment starting with the loop's `sub sp, sp, #1, lsl #12`
follows a label (`segs_valid`'s seam premise; a straight prologue may start with that `sub`), so
a loop lies in one segment (`loop_local`).

The segments the frame code uses: the function's label (`labelSeg_ok`), straight code from the
states of a predicate (`straightSeg_ok`, the prologue and the epilogues), the prologue's probe
loop (`loopSeg_ok`), and the body's code under any typing of its states (`typedSeg_ok`; for a
`Closed` typing of placed directives, `closedSeg_ok`). A body typing is any refinement of the
body's states closed under the check's transfers, keyed to each placed instruction's kind (a
probe loop's `cbnz` goes on only through its exit, `Kind.Falls`), so facts the incoming
transfers establish (an unsigned `x30` after a call, an unknown `sp` after a dynamic
allocation) carry across labels and from one segment to the next.
-/

@[expose] public section

open VerifiedAsm
open Kraken.AArch64

namespace AArch64Asm.Pac.Gen

/-! ## Segments -/

/-- **A segment**: directives, with the states allowed before each (`T i` before `D[i]`). -/
structure Seg where
  D : List Directive
  T : Nat → St → Prop

/-- The directives of segments, one after another. -/
def segDirs (ss : List Seg) : List Directive := ss.flatMap (·.D)

@[simp] theorem segDirs_nil : segDirs [] = [] := rfl
@[simp] theorem segDirs_cons (s : Seg) (ss : List Seg) : segDirs (s :: ss) = s.D ++ segDirs ss :=
  rfl
theorem segDirs_append (a b : List Seg) : segDirs (a ++ b) = segDirs a ++ segDirs b := by
  simp [segDirs, List.flatMap_append]

/-- **The typing of segments**: before directive `j`, its segment's typing; nothing past the
end. -/
def tyAt : List Seg → Nat → St → Prop
  | [], _ => fun _ => False
  | s :: ss, j => if j < s.D.length then s.T j else tyAt ss (j - s.D.length)

/-- A segment's typing, then `Tn` from its end. -/
def Seg.after (s : Seg) (Tn : St → Prop) (i : Nat) : St → Prop :=
  if i < s.D.length then s.T i else Tn

/-- `sub sp, sp, #1, lsl #12`, the probe loop's first instruction. -/
def subsp1 : Directive := Frame.subImm Frame.spReg Frame.spReg 1 true

/-- **No loop leaves the segment**: a loop's head in it (`l: sub sp, sp, #1, lsl #12`) is followed
by the rest of the loop in it. (A head split between segments, a label ending one and the
`sub` starting the next, is `segs_valid`'s seam premise.) -/
def LoopFree (D : List Directive) : Prop :=
  ∀ i l, D[i + 1]? = some subsp1 → D[i]? = some (.label l) → i + 4 < D.length

/-- A segment of no probe loop's instruction is loop-free. -/
theorem loopFree_of {D : List Directive} (h : subsp1 ∉ D) : LoopFree D :=
  fun _ _ h1 _ => absurd (List.mem_of_getElem? h1) h

/-- **A segment's obligations**, at the offset `off` of the entry `ds`, with `Tn` the next
segment's first typing and `L` the label typing: the real obligations of each directive from
the segment's states, its flows into labels, and its transfer (a probe loop's back edge reads
the state three directives before, in the same segment). -/
structure SegOk (cx : Ctx) (ds : Array Directive) (L : Kraken.Label → St → Prop) (off : Nat)
    (s : Seg) (Tn : St → Prop) : Prop where
  real : ∀ i (h : i < s.D.length) σ, Ok (s.T i) σ → RealOk cx (hereOf ds) ds (off + i) σ s.D[i]
  flows : ∀ i (h : i < s.D.length) (C : Nat → Option St), Ok (s.T i) (C (off + i)) →
    ∀ f ∈ edgeFlows cx (hereOf ds) ds (off + i) (C (off + i)) s.D[i], Ok (L f.1) f.2
  step : ∀ i (h : i < s.D.length) (Hf : Kraken.Label → Option St) (C : Nat → Option St),
    (∀ l, Ok (L l) (Hf l)) → Ok (s.T i) (C (off + i)) →
    (∀ l, loopAt ds (off + i) l = true → 4 ≤ i ∧ Ok (s.T (i - 3)) (C (off + i - 3))) →
    Ok (s.after Tn (i + 1)) (flowAtF cx (hereOf ds) ds Hf C (off + i) (C (off + i)) s.D[i])

/-! ## Locating a directive -/

theorem locate : ∀ (ss : List Seg) (j : Nat), j < (segDirs ss).length →
    ∃ pre s post i, ss = pre ++ s :: post ∧ j = (segDirs pre).length + i ∧ i < s.D.length
  | [], j, h => by simp at h
  | s :: ss, j, h => by
    by_cases hj : j < s.D.length
    · exact ⟨[], s, ss, j, rfl, by simp, hj⟩
    · simp only [segDirs_cons, List.length_append] at h
      obtain ⟨pre, s', post, i, he, hi, hlt⟩ := locate ss (j - s.D.length) (by omega)
      refine ⟨s :: pre, s', post, i, by simp [he], ?_, hlt⟩
      simp only [segDirs_cons, List.length_append]; omega

theorem locate_unique : ∀ {pre pre' post post' : List Seg} {s s' : Seg} {i i' : Nat},
    pre ++ s :: post = pre' ++ s' :: post' → (segDirs pre).length + i = (segDirs pre').length + i' →
    i < s.D.length → i' < s'.D.length → pre = pre' ∧ s = s' ∧ post = post' ∧ i = i'
  | [], [], _, _, _, _, _, _, he, hj, _, _ => by
    simp only [List.nil_append, List.cons.injEq] at he
    exact ⟨rfl, he.1, he.2, by simpa using hj⟩
  | [], p :: pre', _, _, _, _, _, _, he, hj, hi, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, -⟩ := he
    simp only [segDirs_nil, List.length_nil, Nat.zero_add, segDirs_cons, List.length_append] at hj
    omega
  | p :: pre, [], _, _, _, _, _, _, he, hj, _, hi' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, -⟩ := he
    simp only [segDirs_nil, List.length_nil, Nat.zero_add, segDirs_cons, List.length_append] at hj
    omega
  | p :: pre, q :: pre', _, _, _, _, _, _, he, hj, hi, hi' => by
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    simp only [segDirs_cons, List.length_append] at hj
    obtain ⟨h1, h2, h3, h4⟩ := locate_unique he (by omega) hi hi'
    exact ⟨by rw [h1], h2, h3, h4⟩

theorem tyAt_at : ∀ (pre : List Seg) (s : Seg) (post : List Seg) (i : Nat), i ≤ s.D.length →
    tyAt (pre ++ s :: post) ((segDirs pre).length + i) = s.after (tyAt post 0) i
  | [], s, post, i, hi => by
    simp only [List.nil_append, segDirs_nil, List.length_nil, Nat.zero_add, tyAt, Seg.after]
    split
    · rfl
    · rw [show i - s.D.length = 0 by omega]
  | p :: pre, s, post, i, hi => by
    simp only [List.cons_append, segDirs_cons, List.length_append, tyAt]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), show p.D.length + (segDirs pre).length + i - p.D.length =
      (segDirs pre).length + i by omega]
    exact tyAt_at pre s post i hi

theorem tyAt_end : ∀ (ss : List Seg) (x : St), tyAt ss (segDirs ss).length x → False
  | [], _, h => h
  | s :: ss, x, h => by
    simp only [tyAt, segDirs_cons, List.length_append] at h
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), show s.D.length + (segDirs ss).length - s.D.length =
      (segDirs ss).length by omega] at h
    exact tyAt_end ss x h

theorem segDirs_get (pre : List Seg) (s : Seg) (post : List Seg) {i : Nat} (hi : i < s.D.length) :
    (segDirs (pre ++ s :: post))[(segDirs pre).length + i]? = some s.D[i] := by
  rw [segDirs_append, segDirs_cons, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem loopAt_spec {ds : Array Directive} {j : Nat} {l : Kraken.Label}
    (h : loopAt ds j l = true) :
    4 ≤ j ∧ ds[j - 4]? = some (.label l) ∧ ds[j - 3]? = some subsp1 := by
  simp only [loopAt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩

/-- **A probe loop lies in one segment**: its back edge is at least four directives into it. -/
theorem loop_local {ss : List Seg} (hlf : ∀ s ∈ ss, LoopFree s.D)
    (hseam : ∀ pre s post, ss = pre ++ s :: post → s.D[0]? = some subsp1 →
      ∀ l, (segDirs pre).getLast? ≠ some (.label l)) {pre post : List Seg} {s : Seg}
    {i : Nat} (he : ss = pre ++ s :: post) (hi : i < s.D.length) {l : Kraken.Label}
    (h : loopAt (segDirs ss).toArray ((segDirs pre).length + i) l = true) : 4 ≤ i := by
  obtain ⟨h4, hlab, hsub⟩ := loopAt_spec h
  have hlen : (segDirs pre).length + i < (segDirs ss).length := by
    rw [he, segDirs_append, segDirs_cons]; simp; omega
  obtain ⟨pre', s', post', i', he', hj', hi'⟩ :=
    locate ss ((segDirs pre).length + i - 3) (by omega)
  have hget : ∀ k, k < s'.D.length → (segDirs ss).toArray[(segDirs pre').length + k]? =
      s'.D[k]? := fun k hk => by
    rw [List.getElem?_toArray, he', segDirs_get pre' s' post' hk, List.getElem?_eq_getElem hk]
  have hlf' := hlf s' (by rw [he']; simp)
  rcases i' with _ | i''
  · rw [hj', Nat.add_zero, show (segDirs pre').length = (segDirs pre').length + 0 from rfl,
      hget 0 hi'] at hsub
    refine absurd ?_ (hseam pre' s' post' he' hsub l)
    have hl4 : (segDirs pre).length + i - 4 = (segDirs pre').length - 1 := by omega
    rw [hl4, List.getElem?_toArray, he', segDirs_append,
      List.getElem?_append_left (by omega)] at hlab
    rw [List.getLast?_eq_getElem?]; exact hlab
  · rw [hj', hget _ hi'] at hsub
    have hl4 : (segDirs pre).length + i - 4 = (segDirs pre').length + i'' := by omega
    rw [hl4, hget _ (by omega)] at hlab
    have := hlf' i'' l hsub hlab
    obtain ⟨rfl, rfl, -, rfl⟩ := locate_unique (he.symm.trans he')
      (show (segDirs pre).length + i = (segDirs pre').length + (i'' + 4) by omega) hi this
    omega

/-! ## The whole entry -/

/-- **Segments meeting their obligations give a valid typing**, under which every directive's
real obligations hold and nothing reaches the end: the premises of `Pac.entryIssues_nil`. -/
theorem segs_valid (cx : Ctx) (ss : List Seg) (L : Kraken.Label → St → Prop)
    (hjoin : ∀ l a b, Ok (L l) a → Ok (L l) b → Ok (L l) (join a b))
    (hseg : ∀ pre s post, ss = pre ++ s :: post →
      SegOk cx (segDirs ss).toArray L (segDirs pre).length s (tyAt post 0))
    (hlf : ∀ s ∈ ss, LoopFree s.D)
    (hseam : ∀ pre s post, ss = pre ++ s :: post → s.D[0]? = some subsp1 →
      ∀ l, (segDirs pre).getLast? ≠ some (.label l)) :
    Typing.Valid cx (segDirs ss).toArray ⟨tyAt ss, L⟩ ∧
      (∀ j (h : j < (segDirs ss).toArray.size) σ, Ok (tyAt ss j) σ →
        RealOk cx (hereOf (segDirs ss).toArray) (segDirs ss).toArray j σ
          (segDirs ss).toArray[j]) ∧
      (∀ x, tyAt ss (segDirs ss).toArray.size x → False) := by
  have hat : ∀ j (h : j < (segDirs ss).toArray.size), ∃ pre s post i, ss = pre ++ s :: post ∧
      j = (segDirs pre).length + i ∧ ∃ hi : i < s.D.length,
        (segDirs ss).toArray[j] = s.D[i] ∧ tyAt ss j = s.T i ∧
        tyAt ss (j + 1) = s.after (tyAt post 0) (i + 1) := by
    intro j h
    obtain ⟨pre, s, post, i, he, hj, hi⟩ := locate ss j (by simpa using h)
    refine ⟨pre, s, post, i, he, hj, hi, ?_, ?_, ?_⟩
    · have := segDirs_get pre s post hi
      rw [← he, ← hj] at this
      rw [← List.getElem?_toArray, Array.getElem?_eq_getElem h] at this
      exact Option.some.inj this
    · rw [he, hj, tyAt_at pre s post i (by omega), Seg.after, ite_eq_left_iff.mpr (fun h' => absurd hi h')]
    · rw [he, hj, Nat.add_assoc, tyAt_at pre s post (i + 1) hi]
  refine ⟨⟨hjoin, fun j h C hC => ?_, fun j h Hf C hL hC => ?_⟩, fun j h σ hσ => ?_, ?_⟩
  · obtain ⟨pre, s, post, i, he, rfl, hi, hd, hT, -⟩ := hat j h
    rw [hd]
    exact (hseg pre s post he).flows i hi C (hT ▸ hC _ (Nat.le_refl _))
  · obtain ⟨pre, s, post, i, he, rfl, hi, hd, hT, hT'⟩ := hat _ h
    change Ok (tyAt ss _) _
    rw [hd, hT']
    refine (hseg pre s post he).step i hi Hf C hL (hT ▸ hC _ (Nat.le_refl _)) fun l hl => ?_
    have h4 := loop_local hlf hseam he hi hl
    refine ⟨h4, ?_⟩
    have := hC ((segDirs pre).length + i - 3) (by omega)
    change Ok (tyAt ss _) _ at this
    rw [show (segDirs pre).length + i - 3 = (segDirs pre).length + (i - 3) by omega] at this ⊢
    rwa [he, tyAt_at pre s post (i - 3) (by omega), Seg.after,
      ite_eq_left_iff.mpr (fun h' => absurd (by omega) h')] at this
  · obtain ⟨pre, s, post, i, he, rfl, hi, hd, hT, -⟩ := hat j h
    rw [hd]
    exact (hseg pre s post he).real i hi σ (hT ▸ hσ)
  · intro x hx
    exact tyAt_end ss x (by simpa using hx)

/-! ## Kinds -/

/-- An instruction that transfers control otherwise than to the next directive, or may. -/
def isBranchy : Instr → Bool
  | ⟨_, .RET _⟩ | ⟨_, .RETA _⟩ | ⟨_, .BR _⟩ | ⟨_, .B _⟩ | ⟨_, .B_cond _ _⟩ | ⟨_, .CBZ _ _⟩
  | ⟨_, .CBNZ _ _⟩ | ⟨_, .TBZ _ _ _⟩ | ⟨_, .TBNZ _ _ _⟩ | ⟨_, .BL _⟩ | ⟨_, .BLR _⟩ | ⟨_, .BRK _⟩
  | ⟨_, .UDF _⟩ => true
  | _ => false

theorem kind_plain {cx : Ctx} {here : Kraken.Label → Bool} {ds : Array Directive} {j : Nat}
    {i : Instr} (h : isBranchy i = false) : kind cx here ds j i = .plain := by
  rcases i with ⟨w, op⟩
  cases op <;> first | rfl | simp [isBranchy] at h

theorem kind_loop {cx : Ctx} {here : Kraken.Label → Bool} {ds : Array Directive} {j : Nat}
    {i : Instr} (h : kind cx here ds j i = .loop) : ∃ l, loopAt ds j l = true := by
  unfold kind at h
  repeat' split at h
  all_goals first
    | (rename_i hc; simp only [Bool.and_eq_true] at hc; exact ⟨_, hc.1.2⟩)
    | cases h

theorem Straight_none : Straight none = false := rfl

theorem straight_body {σ : St} (h : σ.ph = some .body) : Straight (some σ) = false := by
  simp [Straight, Authed, Unsigned, h]

theorem authed_body {σ : St} (h : σ.ph = some .body) : Authed (some σ) = false := by
  simp [Authed, h]

/-! ## The function's label -/

/-- **The function's label** as a segment: nothing reaches it but by a call (or a branch, which
the label typing `L name` covers with the entry state), and after it the state is the entry's. -/
theorem labelSeg_ok {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {off : Nat} {name : Kraken.Label} {Tn : St → Prop} (hL : ∀ σ, L name σ → Tn σ)
    (hT : Tn St.entry) :
    SegOk cx ds L off ⟨[.label name], fun _ _ => False⟩ Tn := by
  refine ⟨fun i hi σ hσ => ?_, fun i hi C hC f hf => ?_, fun i hi Hf C hH hC _ => ?_⟩ <;>
    simp only [List.length_singleton, Nat.lt_one_iff] at hi <;> subst hi
  · rcases σ with _ | σ
    · simp only [List.getElem_singleton, RealOk]; split <;> rfl
    · exact hσ.elim
  · rcases hc : C (off + 0) with _ | x
    · simp only [List.getElem_singleton, edgeFlows, hc] at hf
      split at hf
      · cases hf
      · simp only [List.mem_singleton] at hf; subst hf; trivial
    · rw [hc] at hC; exact hC.elim
  · simp only [List.getElem_singleton, flowAtF, Seg.after, List.length_singleton, Nat.lt_irrefl,
      ite_false]
    split
    · exact hT
    · have := hH name
      revert this
      cases Hf name with
      | none => intro; trivial
      | some x => exact hL x

/-! ## Straight code -/

/-- The states of straight code from the states `P`. -/
def straightT (P : St → Prop) (D : List Directive) (i : Nat) (x : St) : Prop :=
  ∃ σ, P σ ∧ x = run σ (D.take i)

theorem run_take_succ {D : List Directive} {i : Nat} (h : i < D.length) (σ : St) :
    run σ (D.take (i + 1)) = nextD (run σ (D.take i)) D[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, run_append]; rfl

theorem kindOk_none (cx : Ctx) (here : Kraken.Label → Bool) (k : Kind) : KindOk cx here none k := by
  cases k with
  | jump d => exact ⟨(fun h => by cases h), by cases d <;> trivial⟩
  | cond d =>
    refine ⟨rfl, ?_⟩
    cases d <;> trivial
  | dispatch cs => exact ⟨rfl, fun c _ => by cases dest cx here (.label c) <;> trivial⟩
  | ret r => intro x hx; cases hx
  | retaa k => intro x hx; cases hx
  | _ => first | trivial | rfl

theorem edgeFlows_none {cx : Ctx} {here : Kraken.Label → Bool} {ds : Array Directive} {j : Nat}
    {d : Directive} : ∀ f ∈ edgeFlows cx here ds j none d, f.2 = none := by
  intro f hf
  cases d with
  | label l =>
    simp only [edgeFlows] at hf
    split at hf
    · cases hf
    · simp only [List.mem_singleton] at hf; subst hf; rfl
  | instr i =>
    simp only [edgeFlows, Option.map_none] at hf
    split at hf
    · simp only [List.mem_singleton] at hf; subst hf; rfl
    · simp only [List.mem_singleton] at hf; subst hf; rfl
    · simp only [List.mem_filterMap] at hf
      obtain ⟨c, -, hc⟩ := hf
      split at hc
      · cases hc; rfl
      · cases hc
    · cases hf
  | byteArray _ => cases hf
  | word _ _ => cases hf

/-- **Straight code** as a segment, from the states `P`: no label, every instruction's
obligations met from the states the code computes, each transfer to the next directive or out
of the function (`ret`, `retaa`). -/
theorem straightSeg_ok {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {off : Nat} {P : St → Prop} {D : List Directive} {Tn : St → Prop}
    (hD : ∀ i (h : i < D.length), ∃ x, D[i] = .instr x)
    (hadrp : ∀ i x, D[i]? = some (.instr x) → adrpPaired ds (off + i) x = true)
    (hkind : ∀ i x, D[i]? = some (.instr x) → kind cx (hereOf ds) ds (off + i) x = .plain ∨
      (∃ r, kind cx (hereOf ds) ds (off + i) x = .ret r) ∨
      (∃ k, kind cx (hereOf ds) ds (off + i) x = .retaa k))
    (hok : ∀ i x, D[i]? = some (.instr x) → ∀ σ, P σ →
      InstrOk x (run σ (D.take i)) ∧
      (Authed (some (run σ (D.take i))) = true → windowOk ds (off + i) x = true) ∧
      (∀ r, kind cx (hereOf ds) ds (off + i) x = .ret r → RetOk r (run σ (D.take i)) = true) ∧
      (∀ k, kind cx (hereOf ds) ds (off + i) x = .retaa k → AuthOk k (run σ (D.take i)) = true) ∧
      (kind cx (hereOf ds) ds (off + i) x = .plain → i + 1 = D.length → Tn (run σ D))) :
    SegOk cx ds L off ⟨D, straightT P D⟩ Tn := by
  refine ⟨fun i hi σ hσ => ?_, fun i hi C hC f hf => ?_, fun i hi Hf C _ hC _ => ?_⟩
  · obtain ⟨x, hx⟩ := hD i hi
    have hx' : D[i]? = some (.instr x) := by rw [List.getElem?_eq_getElem hi, hx]
    simp only [hx, RealOk]
    refine ⟨fun y hy => ?_, fun ha => ?_, hadrp i x hx', ?_⟩
    · subst hy
      obtain ⟨σ, hP, rfl⟩ := hσ
      exact (hok i x hx' σ hP).1
    · rcases σ with _ | y
      · cases ha
      · obtain ⟨σ, hP, rfl⟩ := hσ
        exact (hok i x hx' σ hP).2.1 ha
    · rcases σ with _ | y
      · exact kindOk_none _ _ _
      · obtain ⟨σ, hP, rfl⟩ := hσ
        obtain ⟨-, -, hr, ha, -⟩ := hok i x hx' σ hP
        rcases hkind i x hx' with hk | ⟨r, hk⟩ | ⟨k, hk⟩ <;> simp only [hk, KindOk]
        · intro y hy; cases hy; exact hr r hk
        · intro y hy; cases hy; exact ha k hk
  · obtain ⟨x, hx⟩ := hD i hi
    have hx' : D[i]? = some (.instr x) := by rw [List.getElem?_eq_getElem hi, hx]
    simp only [hx, edgeFlows] at hf
    rcases hkind i x hx' with hk | ⟨r, hk⟩ | ⟨k, hk⟩ <;> simp [hk] at hf
  · obtain ⟨x, hx⟩ := hD i hi
    have hx' : D[i]? = some (.instr x) := by rw [List.getElem?_eq_getElem hi, hx]
    simp only [hx, flowAtF]
    rcases hkind i x hx' with hk | ⟨r, hk⟩ | ⟨k, hk⟩ <;> simp only [hk]
    · rcases hc : C (off + i) with _ | y
      · trivial
      · rw [hc] at hC
        obtain ⟨σ, hP, rfl⟩ := hC
        simp only [Option.map_some, Seg.after]
        have hnext : next (run σ (D.take i)) x = run σ (D.take (i + 1)) := by
          rw [run_take_succ hi, hx]; rfl
        rw [hnext]
        split
        · exact ⟨σ, hP, rfl⟩
        · rename_i hn
          have hn' : ¬i + 1 < D.length := hn
          rw [List.take_of_length_le (by omega)]
          exact (hok i x hx' σ hP).2.2.2.2 hk (by have : i < D.length := hi; omega)
    · trivial
    · trivial

/-! ## Typed code -/

/-- An instruction the trace may follow to the next directive: all but `ret`, `retaa`/`retab`,
`br`, `b`, `brk` and `udf`. -/
def falls : Instr → Bool
  | ⟨_, .RET _⟩ | ⟨_, .RETA _⟩ | ⟨_, .BR _⟩ | ⟨_, .B _⟩ | ⟨_, .BRK _⟩ | ⟨_, .UDF _⟩ => false
  | _ => true

/-- **The kinds the trace follows to the next directive**: plain instructions, calls and
conditional branches (`Pac.flowAtF`; a probe loop's `cbnz` goes on only through its exit). -/
def _root_.AArch64Asm.Pac.Kind.Falls (k : Kind) : Prop := k = .plain ∨ k = .call ∨ ∃ d, k = .cond d

/-- **A transfer to the next directive is of an instruction that `falls`.** -/
theorem falls_of_kind {cx : Ctx} {here : Kraken.Label → Bool} {ds : Array Directive} {j : Nat}
    {x : Instr} (h : kind cx here ds j x = .plain ∨ kind cx here ds j x = .call ∨
      ∃ d, kind cx here ds j x = .cond d) : falls x = true := by
  unfold falls
  split
  all_goals first
    | rfl
    | (exfalso
       rcases h with h | h | ⟨d, h⟩ <;> simp only [kind] at h <;> (repeat' split at h) <;>
         cases h)

theorem kind_loop' {cx : Ctx} {here : Kraken.Label → Bool} {ds : Array Directive} {j : Nat}
    {x : Instr} (h : kind cx here ds j x = .loop) :
    ∃ r l, x = ⟨.W64, .CBNZ r (.label l)⟩ ∧ loopAt ds j l = true := by
  unfold kind at h
  repeat' split at h
  all_goals first
    | (rename_i hc; simp only [Bool.and_eq_true] at hc; exact ⟨_, _, rfl, hc.1.2⟩)
    | cases h

/-- **What a body instruction's transfer needs**, from the states `P` before it: a branch goes
to a label of the entry whose typing includes the states after it, a dispatch to such labels;
no return or exit. (The next directive's states, and a probe loop's exit, are `typedSeg_ok`'s
other premises.) -/
def KindT (cx : Ctx) (here : Kraken.Label → Bool) (P : St → Prop) (x : Instr)
    (L : Kraken.Label → St → Prop) : Kind → Prop
  | .plain | .call | .stop | .loop => True
  | .jump d | .cond d => ∃ l, d = .edge l ∧ ∀ σ, P σ → L l (next σ x)
  | .dispatch cs => ∀ c ∈ cs, ∃ l, dest cx here (.label c) = .edge l ∧ ∀ σ, P σ → L l (next σ x)
  | _ => False

/-- **The labels the check's edges from an instruction go to**, placed at `ds[j]`: those of
`Pac.edgeFlows` (a branch's to an edge of the entry, a dispatch's to its cases' edges; none
from a probe loop's back edge). -/
def edgeLabels (cx : Ctx) (here : Kraken.Label → Bool) (ds : Array Directive) (j : Nat)
    (x : Instr) : List Kraken.Label :=
  (edgeFlows cx here ds j none (.instr x)).map Prod.fst

theorem mem_edgeFlows {cx : Ctx} {here : Kraken.Label → Bool} {ds : Array Directive} {j : Nat}
    {x : Instr} {σ : Option St} {f : Kraken.Label × Option St}
    (hf : f ∈ edgeFlows cx here ds j σ (.instr x)) :
    f.1 ∈ edgeLabels cx here ds j x ∧ f.2 = σ.map (next · x) := by
  simp only [edgeLabels, edgeFlows, List.mem_map] at hf ⊢
  split at hf
  · simp only [List.mem_singleton] at hf; subst hf; simp
  · simp only [List.mem_singleton] at hf; subst hf; simp
  · simp only [List.mem_filterMap] at hf
    obtain ⟨c, hc, hf⟩ := hf
    split at hf
    · cases hf
      refine ⟨⟨(_, none), ?_, rfl⟩, rfl⟩
      simp only [List.mem_filterMap]
      exact ⟨c, hc, by rename_i h'; simp [h']⟩
    · cases hf
  · cases hf

/-- **Edge-ness gives `KindT`**: a transfer whose branches go to edges of the entry
(`KindT` with any label typing) goes to the label typing `L` when each label of its edges
(`edgeLabels`) has the states after it. -/
theorem kindT_close {cx : Ctx} {here : Kraken.Label → Bool} {ds : Array Directive} {j : Nat}
    {x : Instr} {P : St → Prop} {L : Kraken.Label → St → Prop}
    (hE : KindT cx here P x (fun _ _ => True) (kind cx here ds j x))
    (hL : ∀ l ∈ edgeLabels cx here ds j x, ∀ σ, P σ → L l (next σ x)) :
    KindT cx here P x L (kind cx here ds j x) := by
  simp only [edgeLabels, edgeFlows] at hL
  generalize kind cx here ds j x = k at hE hL ⊢
  cases k with
  | plain | call | stop | loop => trivial
  | ret r => exact hE.elim
  | retaa k => exact hE.elim
  | bad w => exact hE.elim
  | jump d =>
    obtain ⟨l, rfl, -⟩ := hE
    exact ⟨l, rfl, hL l (by simp)⟩
  | cond d =>
    obtain ⟨l, rfl, -⟩ := hE
    exact ⟨l, rfl, hL l (by simp)⟩
  | dispatch cs =>
    intro c hc
    obtain ⟨l, hl, -⟩ := hE c hc
    exact ⟨l, hl, hL l (List.mem_map.mpr ⟨(l, none),
      List.mem_filterMap.mpr ⟨c, hc, by rw [hl]; rfl⟩, rfl⟩)⟩

/-- An instruction with no direct target and no `br` has no edges. -/
theorem edgeLabels_nil {cx : Ctx} {here : Kraken.Label → Bool} {ds : Array Directive} {j : Nat}
    {x : Instr} (ht : Frame.FnPart.branchTarget? x = none) (hb : Frame.FnPart.isBr x = false) :
    edgeLabels cx here ds j x = [] := by
  rcases x with ⟨w, op⟩
  cases op
  case BL t =>
    cases t <;> simp only [edgeLabels, edgeFlows, kind] <;> (repeat' split) <;>
      (try split at *) <;> simp_all
  all_goals
    simp_all [edgeLabels, edgeFlows, kind, Frame.FnPart.branchTarget?, Frame.FnPart.isBr] <;>
    (repeat' split) <;> simp_all

theorem ok_imp {A B : St → Prop} (h : ∀ σ, A σ → B σ) {o : Option St} (ho : Ok A o) : Ok B o := by
  rcases o with _ | x
  · trivial
  · exact h x ho

theorem ok_next {A B : St → Prop} {x : Instr} (h : ∀ σ, A σ → B (next σ x)) {o : Option St}
    (ho : Ok A o) : Ok B (o.map (next · x)) := by
  rcases o with _ | y
  · trivial
  · exact h y ho

/-- **Typed body code** as a segment: the states before its directives (`T i`) are in the
body's phase (so no straight-line restriction applies), no instruction signing or authenticating
at them and its transfer valid (`KindT`) when some state reaches it (as `Pac.RealOk` asks; its
`adrp` pairing everywhere); a
label's typing includes the states before it, and its states those after it; an instruction
the trace follows to the next directive (`Kind.Falls`) takes the states before it to those after
it, its branches go to labels of
the entry whose typings include the states they carry (`KindT`), and a probe loop's exit, from
the states three directives before it, to those after it. The typing is any refinement of the
body's states, so facts the incoming transfers establish (an unsigned `x30` after a call, an
unknown `sp` after a dynamic allocation) carry across labels and segments. -/
theorem typedSeg_ok {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {off : Nat} {T : Nat → St → Prop} {D : List Directive} {Tn : St → Prop}
    (hph : ∀ i σ, i < D.length → T i σ → σ.ph = some .body)
    (hlab : ∀ (i : Nat) l, D[i]? = some (Kraken.Directive.label l) →
      cx.entry l = false ∧ (∀ σ, T i σ → L l σ) ∧ ∀ σ, L l σ → Seg.after ⟨D, T⟩ Tn (i + 1) σ)
    (hins : ∀ (i : Nat) x, D[i]? = some (Kraken.Directive.instr x) →
      adrpPaired ds (off + i) x = true ∧ (∀ σ, T i σ → isSign x = false ∧ authKey x = none) ∧
      ((kind cx (hereOf ds) ds (off + i) x).Falls →
        ∀ σ, T i σ → Seg.after ⟨D, T⟩ Tn (i + 1) (next σ x)) ∧
      ((∃ σ, T i σ) → KindT cx (hereOf ds) (T i) x L (kind cx (hereOf ds) ds (off + i) x)) ∧
      (kind cx (hereOf ds) ds (off + i) x = .loop → 4 ≤ i →
        ∀ σ, T (i - 3) σ → Seg.after ⟨D, T⟩ Tn (i + 1) (counted σ)))
    (hdata : ∀ (i : Nat) d, D[i]? = some d → (∀ x, d ≠ .instr x) → (∀ l, d ≠ .label l) →
      ∀ σ, T i σ → Seg.after ⟨D, T⟩ Tn (i + 1) σ) :
    SegOk cx ds L off ⟨D, T⟩ Tn := by
  have hst : ∀ i, i < D.length → ∀ o : Option St, Ok (T i) o → Straight o = false := by
    intro i hi o h; rcases o with _ | x
    · rfl
    · exact straight_body (hph i x hi h)
  refine ⟨fun i hi σ hσ => ?_, fun i hi C hC f hf => ?_, fun i hi Hf C hH hC hloop => ?_⟩
  · have hi' : i < D.length := hi
    have hget := List.getElem?_eq_getElem hi'
    change RealOk cx (hereOf ds) ds (off + i) σ D[i]
    generalize D[i] = d at hget ⊢
    cases d with
    | label l =>
      simp only [RealOk, (hlab i l hget).1, Bool.false_eq_true, ite_false]
      exact hst i hi σ hσ
    | instr x =>
      obtain ⟨ha, hsk, -, hK, -⟩ := hins i x hget
      refine ⟨fun y hy => ?_, fun h => ?_, ha, ?_⟩
      · subst hy
        obtain ⟨hs, hk⟩ := hsk y hσ
        exact ⟨(fun h => by rw [hs] at h; cases h), (fun k h => by rw [hk] at h; cases h)⟩
      · rcases σ with _ | y
        · cases h
        · rw [authed_body (hph i y hi hσ)] at h; cases h
      · rcases σ with _ | y
        · exact kindOk_none _ _ _
        have hK := hK ⟨y, hσ⟩
        have h0 := hst i hi (some y) hσ
        revert hK
        cases kind cx (hereOf ds) ds (off + i) x <;> intro hK <;>
          simp only [KindT, KindOk, KindOk.DestOk] at hK ⊢
        all_goals first
          | trivial
          | exact h0
          | exact hK.elim
          | (obtain ⟨l, rfl, -⟩ := hK; exact ⟨(fun h => by rw [h0] at h; cases h), trivial⟩)
          | (obtain ⟨l, rfl, -⟩ := hK; exact ⟨h0, trivial⟩)
          | (refine ⟨h0, fun c hc => ?_⟩; obtain ⟨l, hl, -⟩ := hK c hc; rw [hl]; trivial)
    | byteArray _ => trivial
    | word _ _ => trivial
  · have hi' : i < D.length := hi
    have hget := List.getElem?_eq_getElem hi'
    change f ∈ edgeFlows cx (hereOf ds) ds (off + i) (C (off + i)) D[i] at hf
    generalize D[i] = d at hget hf
    cases d with
    | label l =>
      simp only [edgeFlows, (hlab i l hget).1, Bool.false_eq_true, ite_false,
        List.mem_singleton] at hf
      subst hf
      exact ok_imp (hlab i l hget).2.1 hC
    | instr x =>
      obtain ⟨-, -, -, hK, -⟩ := hins i x hget
      rcases hc : C (off + i) with _ | y
      · rw [hc] at hf; rw [edgeFlows_none f hf]; trivial
      rw [hc] at hf hC
      have hK := hK ⟨y, hC⟩
      simp only [edgeFlows] at hf
      generalize kind cx (hereOf ds) ds (off + i) x = k at hK hf
      cases k with
      | jump d =>
        obtain ⟨l, rfl, hl⟩ := hK
        simp only [List.mem_singleton] at hf; subst hf
        exact ok_next hl hC
      | cond d =>
        obtain ⟨l, rfl, hl⟩ := hK
        simp only [List.mem_singleton] at hf; subst hf
        exact ok_next hl hC
      | dispatch cs =>
        simp only [List.mem_filterMap] at hf
        obtain ⟨c, hc, hf⟩ := hf
        obtain ⟨l, hl, hL⟩ := hK c hc
        simp only [hl, Option.some.injEq] at hf; subst hf
        exact ok_next hL hC
      | _ => cases hf
    | byteArray _ => cases hf
    | word _ _ => cases hf
  · have hi' : i < D.length := hi
    have hget := List.getElem?_eq_getElem hi'
    change Ok (Seg.after ⟨D, T⟩ Tn (i + 1))
      (flowAtF cx (hereOf ds) ds Hf C (off + i) (C (off + i)) D[i])
    generalize hd : D[i] = d at hget ⊢
    cases d with
    | label l =>
      simp only [flowAtF, (hlab i l hget).1, Bool.false_eq_true, ite_false]
      exact ok_imp (hlab i l hget).2.2 (hH l)
    | instr x =>
      obtain ⟨-, -, hn, -, hlp⟩ := hins i x hget
      simp only [flowAtF]
      cases hk : kind cx (hereOf ds) ds (off + i) x
      all_goals first
        | trivial
        | exact ok_next (hn (.inl hk)) hC
        | exact ok_next (hn (.inr (.inl hk))) hC
        | exact ok_next (hn (.inr (.inr ⟨_, hk⟩))) hC
        | skip
      obtain ⟨-, l, -, hl⟩ := kind_loop' hk
      obtain ⟨h4, h3⟩ := hloop l hl
      rcases hc : C (off + i - 3) with _ | y
      · trivial
      · rw [hc] at h3
        exact hlp hk h4 y h3
    | byteArray b =>
      have := hdata i _ hget (fun _ h => by cases h) (fun _ h => by cases h)
      simp only [flowAtF]
      rcases hc : C (off + i) with _ | y
      · trivial
      · rw [hc] at hC; exact this y hC
    | word n e =>
      have := hdata i _ hget (fun _ h => by cases h) (fun _ h => by cases h)
      simp only [flowAtF]
      rcases hc : C (off + i) with _ | y
      · trivial
      · rw [hc] at hC; exact this y hC

/-- **A closed typing** of directives `D`, `T i` before `D[i]`, with the label typing `L`, the
next directive's states `Tn`, and `K i x` the kind of the instruction `x` at `D[i]` where it is
placed: a label's typing includes the states before it and its states those after it; an
instruction the trace follows to the next directive (`Kind.Falls`) takes its states to the next
ones, each edge the check follows from it (`E i x`, its `edgeLabels`) to that label's typing,
and a probe loop's `cbnz` (with the loop's `sub sp` three directives before) the states there,
through the loop's exit (`counted`), to the next ones; data passes them on. The transfers are
the check's, keyed to the placed instruction's kind and edges: a probe loop's `cbnz` neither
falls through nor branches back, a dispatch's `br` goes to its cases, and a branch out of the
entry asks nothing of a label. -/
structure Closed (D : List Directive) (T : Nat → St → Prop) (L : Kraken.Label → St → Prop)
    (Tn : St → Prop) (K : Nat → Instr → Kind) (E : Nat → Instr → List Kraken.Label) :
    Prop where
  lab : ∀ (i : Nat) l, D[i]? = some (Kraken.Directive.label l) →
    (∀ σ, T i σ → L l σ) ∧ ∀ σ, L l σ → Seg.after ⟨D, T⟩ Tn (i + 1) σ
  fall : ∀ (i : Nat) x, D[i]? = some (Kraken.Directive.instr x) → (K i x).Falls →
    ∀ σ, T i σ → Seg.after ⟨D, T⟩ Tn (i + 1) (next σ x)
  edge : ∀ (i : Nat) x l, D[i]? = some (Kraken.Directive.instr x) → l ∈ E i x → ∀ σ, T i σ →
    L l (next σ x)
  loop : ∀ (i : Nat) x, D[i]? = some (Kraken.Directive.instr x) → K i x = .loop →
    4 ≤ i → D[i - 3]? = some subsp1 → ∀ σ, T (i - 3) σ → Seg.after ⟨D, T⟩ Tn (i + 1) (counted σ)
  data : ∀ (i : Nat) d, D[i]? = some d → (∀ x, d ≠ .instr x) → (∀ l, d ≠ .label l) →
    ∀ σ, T i σ → Seg.after ⟨D, T⟩ Tn (i + 1) σ

theorem after_const {D : List Directive} {B Tn : St → Prop} (hTn : ∀ σ, B σ → Tn σ) (k : Nat)
    {σ : St} (h : B σ) : Seg.after ⟨D, fun _ => B⟩ Tn k σ := by
  simp only [Seg.after]; split
  · exact h
  · exact hTn σ h

/-- A probe loop's exit in placed directives: its `sub sp` three directives before. -/
theorem loop_placed {ds : Array Directive} {off : Nat} {D : List Directive}
    (hplace : ∀ k (h : k < D.length), ds[off + k]? = some D[k]) {i : Nat} (hi : i < D.length)
    {l : Kraken.Label} (hl : loopAt ds (off + i) l = true) (h4 : 4 ≤ i) :
    D[i - 3]? = some subsp1 := by
  obtain ⟨-, -, h3⟩ := loopAt_spec hl
  rw [show off + i - 3 = off + (i - 3) by omega, hplace (i - 3) (by omega)] at h3
  rw [List.getElem?_eq_getElem (by omega)]; exact h3

/-- `typedSeg_ok` for a closed typing of placed directives: the label typing's part of each
transfer's `KindT` comes from the closure's edges (`kindT_close`), so the premise asks only that
the branches go to edges of the entry (`KindT` with any label typing), and only where some state
of the typing reaches the instruction. -/
theorem closedSeg_ok {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {off : Nat} {T : Nat → St → Prop} {D : List Directive} {Tn : St → Prop}
    (hplace : ∀ k (h : k < D.length), ds[off + k]? = some D[k])
    (hph : ∀ i σ, i < D.length → T i σ → σ.ph = some .body)
    (hcl : Closed D T L Tn (fun i x => kind cx (hereOf ds) ds (off + i) x)
      (fun i x => edgeLabels cx (hereOf ds) ds (off + i) x))
    (hlab : ∀ l, Kraken.Directive.label l ∈ D → cx.entry l = false)
    (hins : ∀ (i : Nat) x, D[i]? = some (Kraken.Directive.instr x) →
      adrpPaired ds (off + i) x = true ∧ (∀ σ, T i σ → isSign x = false ∧ authKey x = none) ∧
      ((∃ σ, T i σ) →
        KindT cx (hereOf ds) (T i) x (fun _ _ => True) (kind cx (hereOf ds) ds (off + i) x))) :
    SegOk cx ds L off ⟨D, T⟩ Tn := by
  refine typedSeg_ok hph (fun i l h => ⟨hlab l (List.mem_of_getElem? h), hcl.lab i l h⟩)
    (fun i x h => ?_) hcl.data
  obtain ⟨h1, h2, h4⟩ := hins i x h
  refine ⟨h1, h2, hcl.fall i x h, fun hex => kindT_close (h4 hex) (fun l hl => hcl.edge i x l h hl),
    fun hk h4' σ hσ => ?_⟩
  have hi : i < D.length := (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨r, l, rfl, hl⟩ := kind_loop' hk
  exact hcl.loop i _ h hk h4' (loop_placed hplace hi hl h4') σ hσ

/-! ## The prologue's probe loop -/

/-- The probe loop from its head: `lbl: sub sp, sp, #1, lsl #12; ldr xzr, [sp];
sub x16, x16, #1; cbnz x16, lbl` (`Frame.loopProg` without the `movz`/`movk`). -/
def loopTail (lbl : Kraken.Label) : List Directive :=
  [.label lbl, subsp1, Frame.probeInstr, Frame.subImm (Frame.xs .X16) (Frame.xs .X16) 1,
   Emit.ins (.CBNZ (Frame.xz .X16) (.label lbl))]

theorem loopProg_eq (lbl : Kraken.Label) (q : Nat) :
    Frame.loopProg lbl q = Frame.movInto .X16 q ++ loopTail lbl := rfl

theorem after_lt {s : Seg} {Tn : St → Prop} {i : Nat} (h : i < s.D.length) :
    s.after Tn i = s.T i := by
  simp [Seg.after, h]

/-- The loop's states: exactly `σL` at its head, then any state of the body's phase. -/
def loopT (σL : St) (i : Nat) (x : St) : Prop := if i < 2 then x = σL else x.ph = some .body

theorem next_ph {σ : St} {x : Instr} (hs : isSign x = false) (ha : authKey x = none) :
    (next σ x).ph = σ.ph := phaseAfter_of hs ha _

/-- **The probe loop** as a segment: entered with `σL` (the label's only state, so the back edge
reads it three directives before), it leaves with `counted σL`. -/
theorem loopSeg_ok {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {off : Nat} {lbl : Kraken.Label} {σL : St} {Tn : St → Prop}
    (hplace : ∀ i (h : i < (loopTail lbl).length), ds[off + i]? = some (loopTail lbl)[i])
    (hent : cx.entry lbl = false) (hL : ∀ σ, L lbl σ ↔ σ = σL) (hph : σL.ph = some .body)
    (hTn : Tn (counted σL)) :
    SegOk cx ds L off ⟨loopTail lbl, loopT σL⟩ Tn := by
  have hkind : kind cx (hereOf ds) ds (off + 4) (⟨.W64, .CBNZ (Frame.xz .X16) (.label lbl)⟩) =
      .loop := by
    have h0 := hplace 0 (by simp [loopTail]); have h1 := hplace 1 (by simp [loopTail])
    have h2 := hplace 2 (by simp [loopTail]); have h3 := hplace 3 (by simp [loopTail])
    simp only [Nat.add_zero] at h0
    simp only [kind, loopAt, Frame.xz, isX16, show off + 4 - 4 = off by omega,
      show off + 4 - 3 = off + 1 by omega, show off + 4 - 2 = off + 2 by omega,
      show off + 4 - 1 = off + 3 by omega, h0, h1, h2, h3, hent]
    simp [loopTail, subsp1]
  have hst : ∀ i σ, Ok (loopT σL i) σ → Straight σ = false := by
    intro i σ h
    rcases σ with _ | x
    · rfl
    · apply straight_body
      simp only [Ok, loopT] at h; split at h
      · subst h; exact hph
      · exact h
  refine ⟨fun i hi σ hσ => ?_, fun i hi C hC f hf => ?_, fun i hi Hf C hH hC hloop => ?_⟩
  · have hS := hst i σ hσ
    have hA : Authed σ = false := by
      rcases σ with _ | x
      · rfl
      · simp only [Straight, Bool.or_eq_false_iff] at hS; exact hS.1
    have hI : ∀ x : Instr, isSign x = false → authKey x = none → ∀ y, InstrOk x y :=
      fun x hs ha y => ⟨(fun h => by rw [hs] at h; cases h), (fun k h => by rw [ha] at h; cases h)⟩
    have hW : ∀ j x, Authed σ = true → windowOk ds j x = true := fun j x h => by
      rw [hA] at h; cases h
    match i, hi with
    | 0, _ => simp [loopTail, RealOk, hent, hS]
    | 1, _ => exact ⟨fun y _ => hI _ rfl rfl y, hW _ _, rfl, trivial⟩
    | 2, _ => exact ⟨fun y _ => hI _ rfl rfl y, hW _ _, rfl, trivial⟩
    | 3, _ => exact ⟨fun y _ => hI _ rfl rfl y, hW _ _, rfl, trivial⟩
    | 4, _ =>
      refine ⟨fun y _ => hI _ rfl rfl y, hW _ _, rfl, ?_⟩
      show KindOk cx (hereOf ds) σ (kind cx (hereOf ds) ds (off + 4) _)
      rw [hkind]; exact hS
  · match i, hi with
    | 0, _ =>
      simp only [loopTail, List.getElem_cons_zero, edgeFlows, hent, Bool.false_eq_true,
        ite_false, List.mem_singleton] at hf
      subst hf
      rcases hc : C (off + 0) with _ | x
      · trivial
      · rw [hc] at hC; simp only [Ok, loopT] at hC; exact (hL x).2 (by simpa using hC)
    | 1, _ => cases hf
    | 2, _ => cases hf
    | 3, _ => cases hf
    | 4, _ =>
      change f ∈ edgeFlows cx (hereOf ds) ds (off + 4) _ (.instr ⟨.W64, .CBNZ _ _⟩) at hf
      simp only [edgeFlows, hkind] at hf; cases hf
  · have hT2 : ∀ k o, Ok (loopT σL k) o → Ok (loopT σL 2) o := by
      intro k o h
      rcases o with _ | x
      · trivial
      · simp only [Ok, loopT, show ¬(2 < 2) by omega, ite_false] at h ⊢
        split at h
        · subst h; exact hph
        · exact h
    have hnext : ∀ o, Ok (loopT σL 2) o → ∀ x : Instr, isSign x = false → authKey x = none →
        ∀ k, 2 ≤ k → Ok (loopT σL k) (o.map (next · x)) := by
      intro o ho x hs ha k hk
      rcases o with _ | y
      · trivial
      · simp only [Ok, loopT, show ¬(2 < 2) by omega, ite_false] at ho
        simp only [Option.map_some, Ok, loopT, show ¬(k < 2) by omega, ite_false]
        rw [next_ph hs ha]; exact ho
    match i, hi with
    | 0, _ =>
      simp only [loopTail, List.getElem_cons_zero, flowAtF, hent, Bool.false_eq_true, ite_false,
        Seg.after, List.length_cons, List.length_nil]
      have := hH lbl
      revert this
      cases Hf lbl with
      | none => intro; trivial
      | some x => intro h; exact (hL x).1 h
    | 1, _ =>
      show Ok (Seg.after ⟨loopTail lbl, loopT σL⟩ Tn 2) ((C (off + 1)).map (next · _))
      rw [after_lt (by simp [loopTail])]
      exact hnext _ (hT2 1 _ hC) _ rfl rfl 2 (Nat.le_refl _)
    | 2, _ =>
      show Ok (Seg.after ⟨loopTail lbl, loopT σL⟩ Tn 3) ((C (off + 2)).map (next · _))
      rw [after_lt (by simp [loopTail])]
      exact hnext _ (hT2 2 _ hC) _ rfl rfl 3 (by omega)
    | 3, _ =>
      show Ok (Seg.after ⟨loopTail lbl, loopT σL⟩ Tn 4) ((C (off + 3)).map (next · _))
      rw [after_lt (by simp [loopTail])]
      exact hnext _ (hT2 3 _ hC) _ rfl rfl 4 (by omega)
    | 4, _ =>
      change Ok (Seg.after _ Tn 5) (flowAtF cx (hereOf ds) ds Hf C (off + 4) _
        (.instr ⟨.W64, .CBNZ _ _⟩))
      simp only [flowAtF, hkind, Seg.after, loopTail, List.length_cons, List.length_nil,
        Nat.lt_irrefl, ite_false]
      have hl : loopAt ds (off + 4) lbl = true := by
        have h0 := hplace 0 (by simp [loopTail]); have h1 := hplace 1 (by simp [loopTail])
        have h2 := hplace 2 (by simp [loopTail]); have h3 := hplace 3 (by simp [loopTail])
        simp only [Nat.add_zero] at h0
        simp only [loopAt, show off + 4 - 4 = off by omega, show off + 4 - 3 = off + 1 by omega,
          show off + 4 - 2 = off + 2 by omega, show off + 4 - 1 = off + 3 by omega, h0, h1, h2, h3]
        simp [loopTail, subsp1]
      obtain ⟨-, h3⟩ := hloop lbl hl
      rcases hc : C (off + 4 - 3) with _ | x
      · trivial
      · rw [hc] at h3; simp only [Ok, loopT, show 4 - 3 < 2 by omega, ite_true] at h3
        subst h3; exact hTn

end AArch64Asm.Pac.Gen
