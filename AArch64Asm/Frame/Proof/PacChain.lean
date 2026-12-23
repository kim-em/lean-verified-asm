/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.PacFrame

/-!
# Chaining segments into a section's typing

Milestone 21, step 21.10b. `Gen.segs_valid` asks of each segment that the state after its last
directive be of the next segment's first typing (`tyAt post 0`), which reads past empty
segments. Here each segment comes with an interface (`GSeg`): the states it is entered from
(`In`), the states it leaves in (`Out`), and the typing of its labels (`lab`). The segments are
**linked** (`LinkedFrom`) when each one's `Out` is in the next one's `In`; each one passes its
`In` (`GSeg.Pass`: to its first typing, or through to its `Out` when it is empty). Then every
segment's `Out` is in the typing after it (`out_tyAt`), and its obligations may be proved for any
such `Tn`.

The label typing is the segments' own (`labOf`): a label's states are those of the segment that
defines it, which is unique when the section defines each label once (`labOf_iff`). The probe
loops' locality (`Gen.LoopFree`, the seam premise) is a fold over the segments too (`SeamFrom`).
`chain_valid` puts these together into `segs_valid`'s premises.
-/

@[expose] public section

open VerifiedAsm
open Kraken.AArch64

namespace AArch64Asm.Pac.Gen

/-! ## Segments with interfaces -/

/-- **A segment with its interface**: its labels typed by `lab`, entered from `In`, left in
`Out`. -/
structure GSeg where
  seg : Seg
  lab : Kraken.Label → St → Prop
  In : St → Prop
  Out : St → Prop

/-- The segments of interfaced segments. -/
def segsOf (gs : List GSeg) : List Seg := gs.map (·.seg)

@[simp] theorem segsOf_nil : segsOf [] = [] := rfl
@[simp] theorem segsOf_cons (g : GSeg) (gs : List GSeg) : segsOf (g :: gs) = g.seg :: segsOf gs :=
  rfl
@[simp] theorem segsOf_append (a b : List GSeg) : segsOf (a ++ b) = segsOf a ++ segsOf b := by
  simp [segsOf]

/-- The directives of interfaced segments. -/
abbrev gDirs (gs : List GSeg) : List Directive := segDirs (segsOf gs)

@[simp] theorem gDirs_nil : gDirs [] = [] := rfl
@[simp] theorem gDirs_cons (g : GSeg) (gs : List GSeg) : gDirs (g :: gs) = g.seg.D ++ gDirs gs :=
  rfl
@[simp] theorem gDirs_append (a b : List GSeg) : gDirs (a ++ b) = gDirs a ++ gDirs b := by
  simp [gDirs, segDirs_append]

/-! ## Linking -/

/-- **Linked from `P`**: `P` is in the first segment's `In`, each segment's `Out` in the next's. -/
def LinkedFrom : (St → Prop) → List GSeg → Prop
  | _, [] => True
  | P, g :: gs => (∀ σ, P σ → g.In σ) ∧ LinkedFrom g.Out gs

/-- The states the segments leave in, from `P`: the last one's `Out`, or `P` when there is
none. -/
def outOf : (St → Prop) → List GSeg → St → Prop
  | P, [] => P
  | _, g :: gs => outOf g.Out gs

theorem outOf_append : ∀ (P : St → Prop) (A B : List GSeg),
    outOf P (A ++ B) = outOf (outOf P A) B
  | _, [], _ => rfl
  | _, g :: A, B => outOf_append g.Out A B

theorem linkedFrom_append : ∀ (P : St → Prop) (A B : List GSeg),
    LinkedFrom P (A ++ B) ↔ LinkedFrom P A ∧ LinkedFrom (outOf P A) B
  | _, [], _ => by simp [LinkedFrom, outOf]
  | P, g :: A, B => by
    simp only [List.cons_append, LinkedFrom, outOf, linkedFrom_append g.Out A B, and_assoc]

theorem linkedFrom_mono {P Q : St → Prop} (h : ∀ σ, P σ → Q σ) :
    ∀ {gs : List GSeg}, LinkedFrom Q gs → LinkedFrom P gs
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => ⟨fun σ hp => h1 σ (h σ hp), h2⟩

theorem outOf_mono {P Q : St → Prop} (h : ∀ σ, P σ → Q σ) :
    ∀ (gs : List GSeg) (σ : St), outOf P gs σ → outOf Q gs σ
  | [], σ, hp => h σ hp
  | _ :: _, _, hp => hp

/-- **A segment passes its `In`**: to its first typing, or, when it is empty, to its `Out`. -/
def GSeg.Pass (g : GSeg) : Prop :=
  (g.seg.D ≠ [] → ∀ σ, g.In σ → g.seg.T 0 σ) ∧ (g.seg.D = [] → ∀ σ, g.In σ → g.Out σ)

theorem tyAt_zero_cons (s : Seg) (ss : List Seg) :
    tyAt (s :: ss) 0 = if 0 < s.D.length then s.T 0 else tyAt ss 0 := by
  simp only [tyAt, Nat.zero_sub]

/-- **The typing after a segment** holds of its `Out`, when the rest is linked from it, passes,
and leaves nothing. -/
theorem out_tyAt : ∀ (post : List GSeg) (Q : St → Prop), LinkedFrom Q post →
    (∀ h ∈ post, h.Pass) → (∀ σ, outOf Q post σ → False) → ∀ σ, Q σ → tyAt (segsOf post) 0 σ
  | [], _, _, _, hend, σ, hq => hend σ hq
  | h :: post, _, ⟨h1, h2⟩, hp, hend, σ, hq => by
    rw [segsOf_cons, tyAt_zero_cons]
    have hph := hp h List.mem_cons_self
    split
    · rename_i hl
      exact hph.1 (List.ne_nil_of_length_pos hl) σ (h1 σ hq)
    · rename_i hl
      exact out_tyAt post h.Out h2 (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hend σ
        (hph.2 (List.eq_nil_of_length_eq_zero (by omega)) σ (h1 σ hq))

theorem linked_at {P : St → Prop} {gs pre post : List GSeg} {g : GSeg}
    (h : LinkedFrom P gs) (he : gs = pre ++ g :: post) : LinkedFrom g.Out post := by
  subst he
  exact ((linkedFrom_append P pre (g :: post)).mp h).2.2

theorem outOf_at {P : St → Prop} {pre post : List GSeg} {g : GSeg} :
    outOf P (pre ++ g :: post) = outOf g.Out post := by
  rw [outOf_append]; rfl

/-! ## Every segment at its offset -/

/-- **`G` at every segment**, with its offset in the directives from `off`. -/
def AllAt (G : Nat → GSeg → Prop) : Nat → List GSeg → Prop
  | _, [] => True
  | off, g :: gs => G off g ∧ AllAt G (off + g.seg.D.length) gs

theorem allAt_append (G : Nat → GSeg → Prop) : ∀ (off : Nat) (A B : List GSeg),
    AllAt G off (A ++ B) ↔ AllAt G off A ∧ AllAt G (off + (gDirs A).length) B
  | off, [], B => by simp [AllAt]
  | off, g :: A, B => by
    simp only [List.cons_append, AllAt, allAt_append G (off + g.seg.D.length) A B, gDirs_cons,
      List.length_append, Nat.add_assoc, and_assoc]

theorem allAt_get {G : Nat → GSeg → Prop} {off : Nat} {pre post : List GSeg} {g : GSeg}
    (h : AllAt G off (pre ++ g :: post)) : G (off + (gDirs pre).length) g :=
  ((allAt_append G off pre (g :: post)).mp h).2.1

theorem allAt_imp {G G' : Nat → GSeg → Prop} (h : ∀ off g, G off g → G' off g) :
    ∀ {off : Nat} {gs : List GSeg}, AllAt G off gs → AllAt G' off gs
  | _, [], _ => trivial
  | _, _ :: _, ⟨h1, h2⟩ => ⟨h _ _ h1, allAt_imp h h2⟩

/-- **Directives placed** at `off` in `ds`. -/
def Placed (ds : Array Directive) (off : Nat) (D : List Directive) : Prop :=
  ∀ k (h : k < D.length), ds[off + k]? = some D[k]

theorem placed_append {ds : Array Directive} {off : Nat} {A B : List Directive}
    (h : Placed ds off (A ++ B)) : Placed ds off A ∧ Placed ds (off + A.length) B := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have := h k (by simp; omega)
    rwa [List.getElem_append_left hk] at this
  · have h' := h (A.length + k) (by simp; omega)
    have e : (A ++ B)[A.length + k]'(by simp; omega) = B[k] := by simp
    rw [e, ← Nat.add_assoc] at h'
    exact h'

theorem placed_allAt : ∀ {ds : Array Directive} {off : Nat} {gs : List GSeg},
    Placed ds off (gDirs gs) → AllAt (fun off g => Placed ds off g.seg.D) off gs
  | _, _, [], _ => trivial
  | _, _, _ :: _, h => by
    rw [gDirs_cons] at h
    obtain ⟨h1, h2⟩ := placed_append h
    exact ⟨h1, placed_allAt h2⟩

theorem placed_self (D : List Directive) : Placed D.toArray 0 D := by
  intro k hk
  simp [List.getElem?_eq_getElem hk]

/-! ## The labels -/

/-- **The label typing of segments**: the states of every segment defining the label. -/
def labOf (gs : List GSeg) (l : Kraken.Label) (σ : St) : Prop :=
  ∀ g ∈ gs, Kraken.Directive.label l ∈ g.seg.D → g.lab l σ

/-- The labels of directives. -/
def labelsOf (D : List Directive) : List Kraken.Label :=
  D.filterMap fun
    | .label l => some l
    | _ => none

theorem dirLabels_toArray (D : List Directive) : dirLabels D.toArray = labelsOf D := rfl

theorem mem_labelsOf {D : List Directive} {l : Kraken.Label} :
    l ∈ labelsOf D ↔ Kraken.Directive.label l ∈ D := by
  simp only [labelsOf, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, he⟩
    cases d <;> simp_all
  · intro h; exact ⟨_, h, rfl⟩

theorem labelsOf_gDirs (gs : List GSeg) :
    labelsOf (gDirs gs) = gs.flatMap (labelsOf ·.seg.D) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [gDirs_cons, List.flatMap_cons, ← ih]
    simp [labelsOf, List.filterMap_append]

theorem mem_gDirs {gs : List GSeg} {g : GSeg} (hg : g ∈ gs) {d : Directive} (hd : d ∈ g.seg.D) :
    d ∈ gDirs gs := by
  simp only [gDirs, segDirs, segsOf, List.flatMap_map, List.mem_flatMap]
  exact ⟨g, hg, hd⟩

/-- **The segment defining a label is unique**, when the segments define each label once. -/
theorem seg_unique : ∀ {gs : List GSeg}, (labelsOf (gDirs gs)).Nodup → ∀ {g g' : GSeg}, g ∈ gs →
    g' ∈ gs → ∀ {l : Kraken.Label}, Kraken.Directive.label l ∈ g.seg.D →
      Kraken.Directive.label l ∈ g'.seg.D → g = g'
  | [], _, _, _, hg, _, _, _, _ => by cases hg
  | h :: t, hnd, g, g', hg, hg', l, hl, hl' => by
    rw [gDirs_cons, labelsOf, List.filterMap_append] at hnd
    obtain ⟨-, hnt, hd⟩ := List.nodup_append.mp hnd
    have hd' : ∀ x, Kraken.Directive.label x ∈ h.seg.D → Kraken.Directive.label x ∈ gDirs t →
        False := fun x h1 h2 => hd x (mem_labelsOf.mpr h1) x (mem_labelsOf.mpr h2) rfl
    rcases List.mem_cons.mp hg with e | ht <;> rcases List.mem_cons.mp hg' with e' | ht'
    · rw [e, e']
    · subst e; exact (hd' l hl (mem_gDirs ht' hl')).elim
    · subst e'; exact (hd' l hl' (mem_gDirs ht hl)).elim
    · exact seg_unique hnt ht ht' hl hl'

/-- **A label's typing is its segment's**, when the segments define each label once. -/
theorem labOf_iff {gs : List GSeg} (hnd : (labelsOf (gDirs gs)).Nodup) {g : GSeg} (hg : g ∈ gs)
    {l : Kraken.Label} (hl : Kraken.Directive.label l ∈ g.seg.D) (σ : St) :
    labOf gs l σ ↔ g.lab l σ := by
  refine ⟨fun h => h g hg hl, fun h g' hg' hl' => ?_⟩
  rw [seg_unique hnd hg' hg hl' hl]; exact h

theorem ok_forall {ι : Type} {S : List ι} {C : ι → Prop} {P : ι → St → Prop} :
    ∀ o : Option St, Ok (fun σ => ∀ i ∈ S, C i → P i σ) o ↔ ∀ i ∈ S, C i → Ok (P i) o
  | none => by simp [Ok]
  | some _ => Iff.rfl

theorem labOf_join {gs : List GSeg}
    (h : ∀ g ∈ gs, ∀ l, Kraken.Directive.label l ∈ g.seg.D → ∀ a b, Ok (g.lab l) a →
      Ok (g.lab l) b → Ok (g.lab l) (join a b)) (l : Kraken.Label)
    (a b : Option St) (ha : Ok (labOf gs l) a) (hb : Ok (labOf gs l) b) :
    Ok (labOf gs l) (join a b) := by
  have e : labOf gs l = fun σ => ∀ g ∈ gs, Kraken.Directive.label l ∈ g.seg.D → g.lab l σ := rfl
  rw [e, ok_forall] at ha hb ⊢
  exact fun g hg hl => h g hg l hl a b (ha g hg hl) (hb g hg hl)

/-- The states of a label that is one value's: closed under joins. -/
theorem eq_join {σ₀ : St} (a b : Option St) (ha : Ok (· = σ₀) a) (hb : Ok (· = σ₀) b) :
    Ok (· = σ₀) (join a b) := by
  rcases a with _ | a
  · exact hb
  rcases b with _ | b
  · exact ha
  simp only [Ok] at ha hb
  cases ha; cases hb
  show St.join σ₀ σ₀ = σ₀
  simp [St.join, flatJoin, Val.join]

theorem true_join (a b : Option St) : Ok (fun _ => True) (join a b) := by
  rcases a with _ | a <;> rcases b with _ | b <;> trivial

/-! ## The probe loops' seams -/

/-- Directives ending with a label. -/
def endsLab (D : List Directive) : Bool :=
  match D.getLast? with
  | some (.label _) => true
  | _ => false

/-- **No segment starting with the loop's `sub` follows a label**, `b` whether the directives
before end with one. -/
def SeamFrom : Bool → List GSeg → Prop
  | _, [] => True
  | b, g :: gs => (b = true → g.seg.D[0]? ≠ some subsp1) ∧
      SeamFrom (if g.seg.D = [] then b else endsLab g.seg.D) gs

/-- Whether directives end with a label, `b` for none. -/
def endsLabOr (b : Bool) (D : List Directive) : Bool := if D = [] then b else endsLab D

theorem endsLabOr_append (b : Bool) (A B : List Directive) :
    endsLabOr b (A ++ B) = endsLabOr (endsLabOr b A) B := by
  unfold endsLabOr endsLab
  by_cases hB : B = []
  · subst hB; simp
  · have hB' : B.getLast? ≠ none := by simpa using hB
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hB'
    simp [hB, hx]

theorem seamFrom_append : ∀ (b : Bool) (A B : List GSeg),
    SeamFrom b (A ++ B) ↔ SeamFrom b A ∧ SeamFrom (endsLabOr b (gDirs A)) B
  | b, [], B => by simp [SeamFrom, endsLabOr]
  | b, g :: A, B => by
    simp only [List.cons_append, SeamFrom, seamFrom_append _ A B, gDirs_cons, and_assoc]
    rw [endsLabOr_append]; rfl

theorem endsLabOr_false {D : List Directive} {l : Kraken.Label}
    (h : D.getLast? = some (.label l)) : endsLabOr false D = true := by
  have : D ≠ [] := by rintro rfl; cases h
  simp [endsLabOr, this, endsLab, h]

/-- **The seam premise** from `SeamFrom`. -/
theorem seam_of {gs : List GSeg} (h : SeamFrom false gs) :
    ∀ pre s post, segsOf gs = pre ++ s :: post → s.D[0]? = some subsp1 →
      ∀ l, (segDirs pre).getLast? ≠ some (.label l) := by
  intro pre s post he hs l hl
  obtain ⟨pre', r, hgs, hpre, hr⟩ := List.map_eq_append_iff.mp he
  obtain ⟨g, post', hr', hg, -⟩ := List.map_eq_cons_iff.mp hr
  subst hgs hr' hpre hg
  have := ((seamFrom_append false pre' (g :: post')).mp h).2.1
  exact this (endsLabOr_false hl) hs

/-! ## The whole section -/

/-- **Interfaced segments give `segs_valid`'s conclusion**: linked from nothing (the first is a
function's label) to nothing (the last a return), each passing its `In`, their labels defined
once and typed join-closed, loop-free with no seam after a label, and each segment's obligations
met, where it is placed and with every probe loop's back edge four directives into it
(`Gen.loop_local`), for every `Tn` its `Out` is in. -/
theorem chain_valid (cx : Ctx) (gs : List GSeg)
    (hnd : (labelsOf (gDirs gs)).Nodup)
    (hlink : LinkedFrom (fun _ => False) gs) (hend : ∀ σ, outOf (fun _ => False) gs σ → False)
    (hpass : ∀ g ∈ gs, g.Pass)
    (hjoin : ∀ g ∈ gs, ∀ l, Kraken.Directive.label l ∈ g.seg.D → ∀ a b, Ok (g.lab l) a →
      Ok (g.lab l) b → Ok (g.lab l) (join a b))
    (hlf : ∀ g ∈ gs, LoopFree g.seg.D) (hseam : SeamFrom false gs)
    (hgood : AllAt (fun off g => Placed (gDirs gs).toArray off g.seg.D →
      (∀ i < g.seg.D.length, ∀ l, loopAt (gDirs gs).toArray (off + i) l = true → 4 ≤ i) →
      ∀ Tn, (∀ σ, g.Out σ → Tn σ) → SegOk cx (gDirs gs).toArray (labOf gs) off g.seg Tn) 0 gs) :
    Typing.Valid cx (gDirs gs).toArray ⟨tyAt (segsOf gs), labOf gs⟩ ∧
      (∀ j (h : j < (gDirs gs).toArray.size) σ, Ok (tyAt (segsOf gs) j) σ →
        RealOk cx (hereOf (gDirs gs).toArray) (gDirs gs).toArray j σ (gDirs gs).toArray[j]) ∧
      (∀ x, tyAt (segsOf gs) (gDirs gs).toArray.size x → False) := by
  refine segs_valid cx (segsOf gs) (labOf gs) (labOf_join hjoin) (fun pre s post he => ?_)
    (fun s hs => ?_) (seam_of hseam)
  · obtain ⟨pre', r, hgs, hpre, hr⟩ := List.map_eq_append_iff.mp he
    obtain ⟨g, post', hr', hg, hpost⟩ := List.map_eq_cons_iff.mp hr
    subst hgs hr' hpre hg hpost
    have hG := allAt_get hgood
    rw [Nat.zero_add] at hG
    have hpl := allAt_get (placed_allAt (placed_self (gDirs (pre' ++ g :: post'))))
    rw [Nat.zero_add] at hpl
    refine hG hpl (fun i hi l h => loop_local (ss := segsOf (pre' ++ g :: post'))
      (pre := segsOf pre') (post := segsOf post')
      (fun s hs => by obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hs; exact hlf g' hg')
      (seam_of hseam) (by simp) hi h) _ (out_tyAt post' g.Out (linked_at hlink rfl)
      (fun h hh => hpass h (by simp [hh])) (fun σ hσ => hend σ (by rw [outOf_at]; exact hσ)))
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
    exact hlf g hg

end AArch64Asm.Pac.Gen
