/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Layout

/-!
# What the section layout computes

`Layout.layout` is a nested fold over the program's section entries and their items. This file
states what the fold computes, as facts about one item:

* **offsets** (`offset_succ`): within a section entry, item `ii + 1` is at item `ii`'s offset
  plus its size (`itemSize`); `outer_offsets` gives an entry's offsets from the size its section
  name had before it, and `offset_zero` that an entry's first item is at its start
  (`entryStart`, the size its section name has after the entries before it);
* **labels** (`labels_of_fresh`): a label defined by exactly one item of the program, at
  `(si, ii)`, is at that item's section name and offset;
* **sizes** (`end_le_size`): every item ends by the layout's size of its section name, which
  the checker bounds (`sizeErrors`).

With `CheckedProgram.finalLayout_eq` (a checked program's layout is `layout · fun _ => false`)
these are facts about the layout `check` used. They are the layout half of deriving the image
premises of the byte bridges (`Link.ImageMatch`, and the atomic blocks' `ImageMatchL` and
`LabelsAt`) from a checked program.
-/

@[expose] public section
open VerifiedAsm

namespace AArch64Asm.Layout

open Kraken.AArch64

/-- The state of the inner fold: the entry's offsets so far, the offset, the labels. -/
abbrev InnerState := Array Nat × Nat × Std.HashMap Kraken.Label (String × Nat)

/-- The labels after one item of the inner fold: a label item's label at `(n, off)`, unless
the map has it. -/
def innerLabs (n : String) (off : Nat) (it : Item)
    (labels : Std.HashMap Kraken.Label (String × Nat)) : Std.HashMap Kraken.Label (String × Nat) :=
  match it with
  | .kraken (.label l) => if labels.contains l then labels else labels.insert l (n, off)
  | _ => labels

/-- One item of the inner fold, as `layout` has it. -/
def innerStep (relaxed : ItemPos → Bool) (si : Nat) (n : String) :
    InnerState → Item × Nat → InnerState :=
  fun (o, off, labels) (it, ii) =>
    (o.push off, off + itemSize (relaxed (si, ii)) off it, innerLabs n off it labels)

theorem innerLabs_keep {n : String} {off : Nat} {it : Item}
    {labels : Std.HashMap Kraken.Label (String × Nat)} {lb : Kraken.Label} {v : String × Nat}
    (h : labels[lb]? = some v) : (innerLabs n off it labels)[lb]? = some v := by
  unfold innerLabs
  split
  · rename_i l'
    split
    · exact h
    · rename_i hc
      rw [Std.HashMap.getElem?_insert]
      split
      · rename_i heq
        have : l' = lb := by simpa using heq
        subst this
        exact absurd (by rw [Std.HashMap.contains_eq_isSome_getElem?, h]; rfl) hc
      · exact h
  · exact h

theorem innerLabs_other {n : String} {off : Nat} {it : Item}
    {labels : Std.HashMap Kraken.Label (String × Nat)} {lb : Kraken.Label}
    (h : it ≠ .kraken (.label lb)) : (innerLabs n off it labels)[lb]? = labels[lb]? := by
  unfold innerLabs
  split
  · rename_i l'
    split
    · rfl
    · rw [Std.HashMap.getElem?_insert]
      split
      · rename_i heq
        have : l' = lb := by simpa using heq
        subst this
        exact absurd rfl h
      · rfl
  · rfl

theorem innerLabs_new {n : String} {off : Nat}
    {labels : Std.HashMap Kraken.Label (String × Nat)} {lb : Kraken.Label}
    (h : labels[lb]? = none) :
    (innerLabs n off (.kraken (.label lb)) labels)[lb]? = some (n, off) := by
  have hc : labels.contains lb = false := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, h]; rfl
  simp [innerLabs, hc]

/-- The offsets the inner fold gives items `n, n + 1, …` from offset `off`. -/
def itemOffsets (relaxed : ItemPos → Bool) (si : Nat) : List Item → Nat → Nat → List Nat
  | [], _, _ => []
  | it :: l, n, off =>
    off :: itemOffsets relaxed si l (n + 1) (off + itemSize (relaxed (si, n)) off it)

/-- The offset after the items. -/
def itemEnd (relaxed : ItemPos → Bool) (si : Nat) : List Item → Nat → Nat → Nat
  | [], _, off => off
  | it :: l, n, off => itemEnd relaxed si l (n + 1) (off + itemSize (relaxed (si, n)) off it)

theorem length_itemOffsets (relaxed : ItemPos → Bool) (si : Nat) :
    ∀ (l : List Item) (n off : Nat), (itemOffsets relaxed si l n off).length = l.length
  | [], _, _ => rfl
  | _ :: l, n, _ => by simp [itemOffsets, length_itemOffsets relaxed si l (n + 1)]

theorem itemOffsets_zero (relaxed : ItemPos → Bool) (si : Nat) (it : Item) (l : List Item)
    (n off : Nat) : (itemOffsets relaxed si (it :: l) n off)[0]? = some off := rfl

/-- Item `j + 1`'s offset is item `j`'s plus its size. -/
theorem itemOffsets_succ (relaxed : ItemPos → Bool) (si : Nat) :
    ∀ (l : List Item) (n off j : Nat) (it : Item) (o : Nat), l[j]? = some it →
      (itemOffsets relaxed si l n off)[j]? = some o → j + 1 < l.length →
      (itemOffsets relaxed si l n off)[j + 1]? =
        some (o + itemSize (relaxed (si, n + j)) o it)
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | a :: l, n, off, 0, it, o, hj, ho, hlen => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simp only [itemOffsets, List.getElem?_cons_zero, Option.some.injEq] at ho
    subst ho
    cases l with
    | nil => simp at hlen
    | cons b l' => rfl
  | a :: l, n, off, j + 1, it, o, hj, ho, hlen => by
    rw [List.getElem?_cons_succ] at hj
    have ho' : (itemOffsets relaxed si l (n + 1) (off + itemSize (relaxed (si, n)) off a))[j]? =
        some o := ho
    have hl : j + 1 < l.length := by rw [List.length_cons] at hlen; omega
    show (itemOffsets relaxed si l (n + 1) (off + itemSize (relaxed (si, n)) off a))[j + 1]? = _
    rw [itemOffsets_succ relaxed si l (n + 1) _ j it o hj ho' hl]
    rw [show n + 1 + j = n + (j + 1) by omega]

/-- The end offset is at least the start. -/
theorem le_itemEnd (relaxed : ItemPos → Bool) (si : Nat) :
    ∀ (l : List Item) (n off : Nat), off ≤ itemEnd relaxed si l n off
  | [], _, _ => Nat.le_refl _
  | _ :: l, n, _ =>
    Nat.le_trans (Nat.le_add_right _ _) (le_itemEnd relaxed si l (n + 1) _)

/-- Every item ends by the end offset. -/
theorem itemOffsets_le_end (relaxed : ItemPos → Bool) (si : Nat) :
    ∀ (l : List Item) (n off j : Nat) (it : Item) (o : Nat), l[j]? = some it →
      (itemOffsets relaxed si l n off)[j]? = some o →
      o + itemSize (relaxed (si, n + j)) o it ≤ itemEnd relaxed si l n off
  | [], _, _, _, _, _, h, _ => by simp at h
  | a :: l, n, off, 0, it, o, hj, ho => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simp only [itemOffsets, List.getElem?_cons_zero, Option.some.injEq] at ho
    subst ho
    exact le_itemEnd relaxed si l (n + 1) _
  | a :: l, n, off, j + 1, it, o, hj, ho => by
    rw [List.getElem?_cons_succ] at hj
    have := itemOffsets_le_end relaxed si l (n + 1) _ j it o hj ho
    rwa [show n + 1 + j = n + (j + 1) by omega] at this

/-- The inner fold's offsets. -/
theorem inner_offsets (relaxed : ItemPos → Bool) (si : Nat) (nm : String) :
    ∀ (l : List Item) (n : Nat) (o : Array Nat) (off : Nat) labs,
      ((l.zipIdx n).foldl (innerStep relaxed si nm) (o, off, labs)).1.toList =
        o.toList ++ itemOffsets relaxed si l n off
  | [], _, _, _, _ => by simp [itemOffsets]
  | it :: l, n, o, off, labs => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [show innerStep relaxed si nm (o, off, labs) (it, n) = (o.push off, _, _) from rfl,
      inner_offsets relaxed si nm l (n + 1)]
    simp [itemOffsets]

/-- The inner fold's end offset. -/
theorem inner_end (relaxed : ItemPos → Bool) (si : Nat) (nm : String) :
    ∀ (l : List Item) (n : Nat) (o : Array Nat) (off : Nat) labs,
      ((l.zipIdx n).foldl (innerStep relaxed si nm) (o, off, labs)).2.1 =
        itemEnd relaxed si l n off
  | [], _, _, _, _ => rfl
  | it :: l, n, o, off, labs => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [show innerStep relaxed si nm (o, off, labs) (it, n) = (o.push off, _, _) from rfl,
      inner_end relaxed si nm l (n + 1)]
    rfl

theorem innerStep_eq (relaxed : ItemPos → Bool) (si : Nat) (nm : String) (o : Array Nat)
    (off : Nat) labs (it : Item) (n : Nat) :
    innerStep relaxed si nm (o, off, labs) (it, n) =
      (o.push off, off + itemSize (relaxed (si, n)) off it, innerLabs nm off it labs) := rfl

/-- The inner fold keeps a label already there. -/
theorem inner_keep (relaxed : ItemPos → Bool) (si : Nat) (nm : String) (lb : Kraken.Label)
    (v : String × Nat) :
    ∀ (l : List Item) (n : Nat) (o : Array Nat) (off : Nat) labs, labs[lb]? = some v →
      ((l.zipIdx n).foldl (innerStep relaxed si nm) (o, off, labs)).2.2[lb]? = some v
  | [], _, _, _, _, h => h
  | it :: l, n, o, off, labs, h => by
    simp only [List.zipIdx_cons, List.foldl_cons, innerStep_eq]
    exact inner_keep relaxed si nm lb v l (n + 1) _ _ _ (innerLabs_keep h)

/-- The inner fold adds no label the items do not define. -/
theorem inner_none (relaxed : ItemPos → Bool) (si : Nat) (nm : String) (lb : Kraken.Label) :
    ∀ (l : List Item) (n : Nat) (o : Array Nat) (off : Nat) labs, labs[lb]? = none →
      (∀ it ∈ l, it ≠ .kraken (.label lb)) →
      ((l.zipIdx n).foldl (innerStep relaxed si nm) (o, off, labs)).2.2[lb]? = none
  | [], _, _, _, _, h, _ => h
  | it :: l, n, o, off, labs, h, hl => by
    simp only [List.zipIdx_cons, List.foldl_cons, innerStep_eq]
    exact inner_none relaxed si nm lb l (n + 1) _ _ _
      ((innerLabs_other (hl it (by simp))).trans h) (fun x hx => hl x (by simp [hx]))

/-- **The inner fold's label**: a label not yet in the map, first defined by item `j`, is at
the entry's section name and item `j`'s offset. -/
theorem inner_first (relaxed : ItemPos → Bool) (si : Nat) (nm : String) (lb : Kraken.Label) :
    ∀ (l : List Item) (n : Nat) (o : Array Nat) (off : Nat) labs (j : Nat) (x : Nat),
      labs[lb]? = none → l[j]? = some (.kraken (.label lb)) →
      (∀ j' < j, l[j']? ≠ some (.kraken (.label lb))) →
      (itemOffsets relaxed si l n off)[j]? = some x →
      ((l.zipIdx n).foldl (innerStep relaxed si nm) (o, off, labs)).2.2[lb]? = some (nm, x)
  | [], _, _, _, _, _, _, _, h, _, _ => by simp at h
  | it :: l, n, o, off, labs, 0, x, h, hj, _, hx => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simp only [itemOffsets, List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    simp only [List.zipIdx_cons, List.foldl_cons, innerStep_eq]
    exact inner_keep _ _ _ _ _ _ _ _ _ _ (innerLabs_new h)
  | it :: l, n, o, off, labs, j + 1, x, h, hj, hfirst, hx => by
    simp only [List.zipIdx_cons, List.foldl_cons, innerStep_eq]
    rw [List.getElem?_cons_succ] at hj
    have h0 : it ≠ .kraken (.label lb) := fun e => hfirst 0 (by omega) (by simp [e])
    exact inner_first relaxed si nm lb l (n + 1) _ _ _ j x ((innerLabs_other h0).trans h) hj
      (fun j' hj' => by simpa using hfirst (j' + 1) (by omega)) hx

/-! ## The outer fold -/

/-- The state of the outer fold: the offsets of the entries so far, the size of each section
name, the labels. -/
abbrev OuterState :=
  Array (Array Nat) × Std.HashMap String Nat × Std.HashMap Kraken.Label (String × Nat)

/-- One section entry of the outer fold, as `layout` has it. -/
def outerStep (relaxed : ItemPos → Bool) : OuterState → Section × Nat → OuterState :=
  fun (offsets, sizes, labels) (s, si) =>
    let r := s.items.zipIdx.foldl (innerStep relaxed si s.name.name)
      (#[], sizes.getD s.name.name 0, labels)
    (offsets.push r.1, sizes.insert s.name.name r.2.1, r.2.2)

theorem layout_offsets (p : Program) (relaxed : ItemPos → Bool) :
    (layout p relaxed).offsets =
      (p.sections.zipIdx.foldl (outerStep relaxed) (#[], {}, {})).1 := rfl

theorem layout_labels (p : Program) (relaxed : ItemPos → Bool) :
    (layout p relaxed).labels =
      (p.sections.zipIdx.foldl (outerStep relaxed) (#[], {}, {})).2.2 := rfl

/-- The inner fold of an entry `s` at index `si`, from the outer state's sizes and labels. -/
abbrev innerOf (relaxed : ItemPos → Bool) (sizes : Std.HashMap String Nat)
    (labs : Std.HashMap Kraken.Label (String × Nat)) (s : Section) (si : Nat) : InnerState :=
  s.items.zipIdx.foldl (innerStep relaxed si s.name.name) (#[], sizes.getD s.name.name 0, labs)

theorem outerStep_eq (relaxed : ItemPos → Bool) (offs : Array (Array Nat))
    (sizes : Std.HashMap String Nat) (labs : Std.HashMap Kraken.Label (String × Nat))
    (s : Section) (si : Nat) :
    outerStep relaxed (offs, sizes, labs) (s, si) =
      (offs.push (innerOf relaxed sizes labs s si).1,
        sizes.insert s.name.name (innerOf relaxed sizes labs s si).2.1,
        (innerOf relaxed sizes labs s si).2.2) := rfl

/-- The outer fold keeps the offsets of the entries before. -/
theorem outer_prefix (relaxed : ItemPos → Bool) :
    ∀ (secs : List Section) (n : Nat) offs sizes labs (k : Nat), k < offs.size →
      ((secs.zipIdx n).foldl (outerStep relaxed) (offs, sizes, labs)).1[k]? = offs[k]?
  | [], _, _, _, _, _, _ => rfl
  | s :: secs, n, offs, sizes, labs, k, hk => by
    simp only [List.zipIdx_cons, List.foldl_cons, outerStep_eq]
    rw [outer_prefix relaxed secs (n + 1) _ _ _ k (by simp; omega)]
    simp [Array.getElem?_push, show k ≠ offs.size by omega]

/-- The outer fold's section sizes only grow. -/
theorem outer_sizes_mono (relaxed : ItemPos → Bool) (nm : String) :
    ∀ (secs : List Section) (n : Nat) offs sizes labs,
      sizes.getD nm 0 ≤
        ((secs.zipIdx n).foldl (outerStep relaxed) (offs, sizes, labs)).2.1.getD nm 0
  | [], _, _, _, _ => Nat.le_refl _
  | s :: secs, n, offs, sizes, labs => by
    simp only [List.zipIdx_cons, List.foldl_cons, outerStep_eq]
    refine Nat.le_trans ?_ (outer_sizes_mono relaxed nm secs (n + 1) _ _ _)
    rw [Std.HashMap.getD_insert]
    split
    · rename_i heq
      have : s.name.name = nm := by simpa using heq
      subst this
      rw [innerOf, inner_end]
      exact le_itemEnd _ _ _ _ _
    · exact Nat.le_refl _

/-- **The outer fold's offsets**: entry `si`'s offsets are its items' (`itemOffsets`), from the
size its section name had before it. -/
theorem outer_offsets (relaxed : ItemPos → Bool) :
    ∀ (secs : List Section) (n : Nat) offs sizes labs (si : Nat) (s : Section),
      secs[si]? = some s → ∃ arr start,
        ((secs.zipIdx n).foldl (outerStep relaxed) (offs, sizes, labs)).1[offs.size + si]? =
          some arr ∧
        arr.toList = itemOffsets relaxed (n + si) s.items 0 start ∧
        itemEnd relaxed (n + si) s.items 0 start ≤
          ((secs.zipIdx n).foldl (outerStep relaxed) (offs, sizes, labs)).2.1.getD s.name.name 0
  | [], _, _, _, _, _, _, h => by simp at h
  | s₀ :: secs, n, offs, sizes, labs, 0, s, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.zipIdx_cons, List.foldl_cons, outerStep_eq]
    refine ⟨(innerOf relaxed sizes labs s₀ n).1, sizes.getD s₀.name.name 0, ?_, ?_, ?_⟩
    · rw [outer_prefix relaxed secs (n + 1) _ _ _ _ (by simp)]
      simp
    · rw [inner_offsets]; simp
    · refine Nat.le_trans ?_ (outer_sizes_mono relaxed _ secs (n + 1) _ _ _)
      rw [Std.HashMap.getD_insert_self, innerOf, inner_end]
      simp
  | s₀ :: secs, n, offs, sizes, labs, si + 1, s, h => by
    rw [List.getElem?_cons_succ] at h
    simp only [List.zipIdx_cons, List.foldl_cons, outerStep_eq]
    obtain ⟨arr, start, h1, h2, h3⟩ := outer_offsets relaxed secs (n + 1) _ _ _ si s h
    refine ⟨arr, start, ?_, ?_, ?_⟩
    · rw [← h1, Array.size_push, show offs.size + 1 + si = offs.size + (si + 1) by omega]
    · rw [h2, show n + 1 + si = n + (si + 1) by omega]
    · rwa [show n + 1 + si = n + (si + 1) by omega] at h3

/-- The outer fold keeps a label already there. -/
theorem outer_keep (relaxed : ItemPos → Bool) (lb : Kraken.Label) (v : String × Nat) :
    ∀ (secs : List Section) (n : Nat) offs sizes labs, labs[lb]? = some v →
      ((secs.zipIdx n).foldl (outerStep relaxed) (offs, sizes, labs)).2.2[lb]? = some v
  | [], _, _, _, _, h => h
  | s :: secs, n, offs, sizes, labs, h => by
    simp only [List.zipIdx_cons, List.foldl_cons, outerStep_eq]
    exact outer_keep relaxed lb v secs (n + 1) _ _ _ (inner_keep _ _ _ _ _ _ _ _ _ _ h)

/-- **The outer fold's label**: a label not yet in the map, first defined by item `ii` of entry
`si`, is at that entry's section name and that item's offset. -/
theorem outer_first (relaxed : ItemPos → Bool) (lb : Kraken.Label) :
    ∀ (secs : List Section) (n : Nat) offs sizes labs (si ii : Nat) (s : Section),
      labs[lb]? = none → secs[si]? = some s → s.items[ii]? = some (.kraken (.label lb)) →
      (∀ si' < si, ∀ s', secs[si']? = some s' → ∀ it ∈ s'.items, it ≠ .kraken (.label lb)) →
      (∀ j' < ii, s.items[j']? ≠ some (.kraken (.label lb))) →
      ∃ arr x,
        ((secs.zipIdx n).foldl (outerStep relaxed) (offs, sizes, labs)).1[offs.size + si]? =
          some arr ∧ arr[ii]? = some x ∧
        ((secs.zipIdx n).foldl (outerStep relaxed) (offs, sizes, labs)).2.2[lb]? =
          some (s.name.name, x)
  | [], _, _, _, _, _, _, _, _, h, _, _, _ => by simp at h
  | s₀ :: secs, n, offs, sizes, labs, 0, ii, s, h, hs, hii, _, hfirst => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    simp only [List.zipIdx_cons, List.foldl_cons, outerStep_eq]
    have hlen : ii < s₀.items.length := (List.getElem?_eq_some_iff.mp hii).1
    obtain ⟨x, hx⟩ : ∃ x, (itemOffsets relaxed n s₀.items 0 (sizes.getD s₀.name.name 0))[ii]? =
        some x :=
      ⟨_, List.getElem?_eq_getElem (by rw [length_itemOffsets]; exact hlen)⟩
    refine ⟨(innerOf relaxed sizes labs s₀ n).1, x, ?_, ?_, ?_⟩
    · rw [outer_prefix relaxed secs (n + 1) _ _ _ _ (by simp)]
      simp
    · rw [← Array.getElem?_toList, inner_offsets]
      simpa using hx
    · apply outer_keep
      exact inner_first relaxed n s₀.name.name lb s₀.items 0 #[] _ _ ii x h hii hfirst hx
  | s₀ :: secs, n, offs, sizes, labs, si + 1, ii, s, h, hs, hii, hbefore, hfirst => by
    rw [List.getElem?_cons_succ] at hs
    simp only [List.zipIdx_cons, List.foldl_cons, outerStep_eq]
    have h0 : (innerOf relaxed sizes labs s₀ n).2.2[lb]? = none :=
      inner_none relaxed n s₀.name.name lb s₀.items 0 #[] _ _ h
        (hbefore 0 (by omega) s₀ rfl)
    obtain ⟨arr, x, h1, h2, h3⟩ := outer_first relaxed lb secs (n + 1) _ _ _ si ii s h0 hs hii
      (fun si' hsi' s' hs' => hbefore (si' + 1) (by omega) s' (by simpa using hs')) hfirst
    refine ⟨arr, x, ?_, h2, h3⟩
    rw [← h1, Array.size_push, show offs.size + 1 + si = offs.size + (si + 1) by omega]

/-- The outer fold keeps the offsets of the entries before, over any list of entries. -/
theorem outer_prefix_list (relaxed : ItemPos → Bool) :
    ∀ (xs : List (Section × Nat)) offs sizes labs (k : Nat), k < offs.size →
      (xs.foldl (outerStep relaxed) (offs, sizes, labs)).1[k]? = offs[k]?
  | [], _, _, _, _, _ => rfl
  | (s, si) :: xs, offs, sizes, labs, k, hk => by
    simp only [List.foldl_cons, outerStep_eq]
    rw [outer_prefix_list relaxed xs _ _ _ k (by simp; omega)]
    simp [Array.getElem?_push, show k ≠ offs.size by omega]

/-- The outer fold pushes one offset array per entry. -/
theorem outer_size (relaxed : ItemPos → Bool) :
    ∀ (xs : List (Section × Nat)) offs sizes labs,
      (xs.foldl (outerStep relaxed) (offs, sizes, labs)).1.size = offs.size + xs.length
  | [], _, _, _ => rfl
  | (s, si) :: xs, offs, sizes, labs => by
    simp only [List.foldl_cons, outerStep_eq]
    rw [outer_size relaxed xs]
    simp; omega

/-! ## The layout's facts -/

/-- **A fresh label's place**: a label defined by exactly one item of the program, item `ii` of
entry `si`, is at that entry's section name and that item's offset. -/
theorem labels_of_fresh (p : Program) (relaxed : ItemPos → Bool) {si ii : Nat} {s : Section}
    {lb : Kraken.Label} (hs : p.sections[si]? = some s)
    (hii : s.items[ii]? = some (.kraken (.label lb)))
    (hfresh : ∀ si' ii' s', p.sections[si']? = some s' →
      s'.items[ii']? = some (.kraken (.label lb)) → si' = si ∧ ii' = ii) :
    (layout p relaxed).labels[lb]? = some (s.name.name, (layout p relaxed).offset (si, ii)) := by
  obtain ⟨arr, x, h1, h2, h3⟩ := outer_first relaxed lb p.sections 0 #[] {} {} si ii s
    (by simp) hs hii
    (fun si' hsi' s' hs' it hit he => by
      obtain ⟨ii', hii'⟩ := List.mem_iff_getElem?.mp hit
      have := (hfresh si' ii' s' hs' (he ▸ hii')).1
      omega)
    (fun j' hj' he => by have := (hfresh si j' s hs he).2; omega)
  rw [layout_labels, h3, Layout.offset, layout_offsets]
  simp only [Array.size_empty, Nat.zero_add] at h1
  simp [h1, h2]

/-- **Where an entry starts**: the size its section name `nm` has after the entries before
entry `si`. Entry `si`'s first item is there (`offset_zero`); an empty entry occupies no bytes
there. -/
def entryStart (p : Program) (relaxed : ItemPos → Bool) (si : Nat) (nm : String) : Nat :=
  ((p.sections.zipIdx.take si).foldl (outerStep relaxed) (#[], {}, {})).2.1.getD nm 0

/-- **An entry's first item is at its start** (`entryStart`). -/
theorem offset_zero (p : Program) (relaxed : ItemPos → Bool) {si : Nat} {s : Section}
    {it : Item} (hs : p.sections[si]? = some s) (h0 : s.items[0]? = some it) :
    (layout p relaxed).offset (si, 0) = entryStart p relaxed si s.name.name := by
  have hlt : si < p.sections.zipIdx.length := by
    rw [List.length_zipIdx]; exact (List.getElem?_eq_some_iff.mp hs).1
  have hget : p.sections.zipIdx[si] = (s, si) := by
    rw [List.getElem_zipIdx]
    simp [(List.getElem?_eq_some_iff.mp hs).2]
  have hsplit : p.sections.zipIdx =
      p.sections.zipIdx.take si ++ (s, si) :: p.sections.zipIdx.drop (si + 1) := by
    conv => lhs; rw [← List.take_append_drop si p.sections.zipIdx]
    rw [List.drop_eq_getElem_cons hlt, hget]
  have hlen : (p.sections.zipIdx.take si).length = si := by
    rw [List.length_take]; omega
  obtain ⟨offs, sizes, labs, hX⟩ : ∃ offs sizes labs,
      (p.sections.zipIdx.take si).foldl (outerStep relaxed) (#[], {}, {}) = (offs, sizes, labs) :=
    ⟨_, _, _, rfl⟩
  have hsize : offs.size = si := by
    have := outer_size relaxed (p.sections.zipIdx.take si) #[] {} {}
    rw [hX, hlen] at this; simpa using this
  have hstart : entryStart p relaxed si s.name.name = sizes.getD s.name.name 0 := by
    rw [entryStart, hX]
  obtain ⟨it₀, rest, hitems⟩ : ∃ it₀ rest, s.items = it₀ :: rest := by
    cases h : s.items with
    | nil => rw [h] at h0; simp at h0
    | cons a l => exact ⟨a, l, rfl⟩
  simp only [Layout.offset, layout_offsets]
  rw [hsplit, List.foldl_append, hX, List.foldl_cons, outerStep_eq,
    outer_prefix_list relaxed _ _ _ _ si (by simp [hsize])]
  rw [hstart]
  simp only [Array.getElem?_push, hsize, ↓reduceIte, Option.bind_some]
  rw [← Array.getElem?_toList, innerOf, inner_offsets, hitems]
  simp [itemOffsets]

/-- **Item offsets**: item `ii + 1` of an entry is at item `ii`'s offset plus its size. -/
theorem offset_succ (p : Program) (relaxed : ItemPos → Bool) {si ii : Nat} {s : Section}
    {it : Item} (hs : p.sections[si]? = some s) (hii : s.items[ii]? = some it)
    (hlen : ii + 1 < s.items.length) :
    (layout p relaxed).offset (si, ii + 1) =
      (layout p relaxed).offset (si, ii) +
        itemSize (relaxed (si, ii)) ((layout p relaxed).offset (si, ii)) it := by
  obtain ⟨arr, start, h1, h2, -⟩ := outer_offsets relaxed p.sections 0 #[] {} {} si s hs
  simp only [Array.size_empty, Nat.zero_add] at h1 h2
  have hlen' : ii < (itemOffsets relaxed si s.items 0 start).length := by
    rw [length_itemOffsets]; omega
  have ho := itemOffsets_succ relaxed si s.items 0 start ii it _ hii
    (List.getElem?_eq_getElem hlen') hlen
  simp only [Layout.offset, layout_offsets, h1, Option.bind_some]
  rw [← Array.getElem?_toList, ← Array.getElem?_toList, h2, ho, List.getElem?_eq_getElem hlen',
    Nat.zero_add]
  rfl

/-- The layout's size of a section name is at least the outer fold's (the local commons only
add to `.bss`). -/
theorem sizes_le_layout (p : Program) (relaxed : ItemPos → Bool) (nm : String) :
    (p.sections.zipIdx.foldl (outerStep relaxed) (#[], {}, {})).2.1.getD nm 0 ≤
      (layout p relaxed).sizes.getD nm 0 := by
  have hfold : ∀ (xs : List (Kraken.Label × Nat × Nat)) (off : Nat)
      (cs : Std.HashMap Kraken.Label Nat),
      off ≤ (xs.foldl (init := (off, cs)) fun (off, cs) (name, size, align) =>
        let start := off + padding (max align 1) off
        (start + size, if cs.contains name then cs else cs.insert name start)).1 := by
    intro xs
    induction xs with
    | nil => intro off cs; exact Nat.le_refl _
    | cons x xs ih =>
      intro off cs
      obtain ⟨name, size, align⟩ := x
      simp only [List.foldl_cons]
      exact Nat.le_trans (by omega) (ih _ _)
  simp only [layout]
  split
  · exact Nat.le_refl _
  · rw [Std.HashMap.getD_insert]
    split
    · rename_i heq
      have : ".bss" = nm := by simpa using heq
      subst this
      exact hfold _ _ _
    · exact Nat.le_refl _

/-- **An item ends within its section**: item `ii` of entry `si` ends by the layout's size of
the entry's section name. -/
theorem end_le_size (p : Program) (relaxed : ItemPos → Bool) {si ii : Nat} {s : Section}
    {it : Item} (hs : p.sections[si]? = some s) (hii : s.items[ii]? = some it) :
    (layout p relaxed).offset (si, ii) +
        itemSize (relaxed (si, ii)) ((layout p relaxed).offset (si, ii)) it ≤
      (layout p relaxed).sizes.getD s.name.name 0 := by
  obtain ⟨arr, start, h1, h2, h3⟩ := outer_offsets relaxed p.sections 0 #[] {} {} si s hs
  simp only [Array.size_empty, Nat.zero_add] at h1 h2 h3
  have hlen : ii < (itemOffsets relaxed si s.items 0 start).length := by
    rw [length_itemOffsets]; exact (List.getElem?_eq_some_iff.mp hii).1
  have hoff : (layout p relaxed).offset (si, ii) =
      (itemOffsets relaxed si s.items 0 start)[ii] := by
    simp only [Layout.offset, layout_offsets, h1, Option.bind_some]
    rw [← Array.getElem?_toList, h2, List.getElem?_eq_getElem hlen]
    rfl
  have := itemOffsets_le_end relaxed si s.items 0 start ii it _ hii
    (List.getElem?_eq_getElem hlen)
  rw [Nat.zero_add] at this
  rw [hoff]
  exact Nat.le_trans this (Nat.le_trans h3 (sizes_le_layout p relaxed _))

end AArch64Asm.Layout
