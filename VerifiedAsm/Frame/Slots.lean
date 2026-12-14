/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

/-!
# Stack slots and their placement

The architecture-neutral part of a frame description: stack slots (`SlotSpec`: size, alignment,
purpose) and their placement (`place`: each slot, in a given order, at the next multiple of its
alignment), with the facts a frame layout builds on (`mem_place`: each placed slot is aligned
and within the placement; `place_pairwise`: placed slots don't overlap). An architecture's
frame layout (for x86-64, `X86Asm.Frame.Layout`) chooses the order and the base, and places the
saved registers and the return address.
-/

@[expose] public section

namespace VerifiedAsm.Frame

/-- What a stack slot is for: a local, a spill, the stack arguments of the calls the function
makes (`outgoingArgs`), or the register save area of a variadic function. Only a purpose:
where each kind of slot goes (for example the outgoing arguments at the bottom of the frame,
where the calling convention expects them) is the target's frame layout's choice, through the
order it gives `place`. -/
inductive SlotPurpose where
  | «local» | spill | outgoingArgs
  /-- The register save area of a variadic function. -/
  | regSaveArea
  deriving DecidableEq, Repr, Inhabited

/-- A stack slot: `size` bytes aligned to `2 ^ log2Align`. -/
structure SlotSpec where
  size : Nat
  log2Align : Nat := 3
  purpose : SlotPurpose := .local
  deriving DecidableEq, Repr, Inhabited

/-- The slot's alignment in bytes. -/
def SlotSpec.align (s : SlotSpec) : Nat := 2 ^ s.log2Align

theorem SlotSpec.align_pos (s : SlotSpec) : 0 < s.align := Nat.two_pow_pos _

/-- `x` rounded up to a multiple of `a`. -/
def alignUp (x a : Nat) : Nat := (x + a - 1) / a * a

theorem le_alignUp (x : Nat) {a : Nat} (ha : 0 < a) : x ≤ alignUp x a := by
  have h1 := Nat.div_add_mod (x + a - 1) a
  have h2 := Nat.mod_lt (x + a - 1) ha
  simp only [alignUp, Nat.mul_comm _ a]
  omega

theorem alignUp_mod (x a : Nat) : alignUp x a % a = 0 := Nat.mul_mod_left _ _

theorem alignUp_lt (x : Nat) {a : Nat} (ha : 0 < a) : alignUp x a < x + a := by
  have h1 := Nat.div_add_mod (x + a - 1) a
  simp only [alignUp, Nat.mul_comm _ a]
  omega

/-- The slot with index `i` (a zero-size slot if out of range). -/
def slotAt (slots : List SlotSpec) (i : Nat) : SlotSpec := slots[i]?.getD { size := 0 }

/-- Place the slots with the indices `is`, in order, from `cur` upwards, each at the next
multiple of its alignment. Returns `(index, offset)` pairs. -/
def place (slots : List SlotSpec) : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | i :: is, cur =>
    let o := alignUp cur (slotAt slots i).align
    (i, o) :: place slots is (o + (slotAt slots i).size)

/-- The end of the placement. -/
def placeEnd (slots : List SlotSpec) : List Nat → Nat → Nat
  | [], cur => cur
  | i :: is, cur => placeEnd slots is (alignUp cur (slotAt slots i).align + (slotAt slots i).size)

theorem le_placeEnd (slots : List SlotSpec) (is : List Nat) (cur : Nat) :
    cur ≤ placeEnd slots is cur := by
  induction is generalizing cur with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    exact Nat.le_trans (Nat.le_trans (le_alignUp cur (slotAt slots i).align_pos)
      (Nat.le_add_right _ _)) (ih _)

theorem place_fst (slots : List SlotSpec) (is : List Nat) (cur : Nat) :
    (place slots is cur).map Prod.fst = is := by
  induction is generalizing cur with
  | nil => rfl
  | cons i is ih => simp [place, ih]

theorem mem_place (slots : List SlotSpec) (is : List Nat) (cur : Nat) :
    ∀ e ∈ place slots is cur, cur ≤ e.2 ∧ e.2 % (slotAt slots e.1).align = 0 ∧
      e.2 + (slotAt slots e.1).size ≤ placeEnd slots is cur := by
  induction is generalizing cur with
  | nil => simp [place]
  | cons i is ih =>
    intro e he
    simp only [place, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨le_alignUp cur (slotAt slots i).align_pos, alignUp_mod _ _, le_placeEnd _ _ _⟩
    · obtain ⟨h1, h2, h3⟩ := ih _ e he
      exact ⟨Nat.le_trans (Nat.le_trans (le_alignUp cur (slotAt slots i).align_pos)
        (Nat.le_add_right _ _)) h1, h2, h3⟩

/-- Each placed slot ends before every later one starts. -/
theorem place_pairwise (slots : List SlotSpec) (is : List Nat) (cur : Nat) :
    (place slots is cur).Pairwise fun a b => a.2 + (slotAt slots a.1).size ≤ b.2 := by
  induction is generalizing cur with
  | nil => exact .nil
  | cons i is ih =>
    refine .cons (fun e he => (mem_place slots is _ e he).1) (ih _)

theorem pairwise_or {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b ∨ R b a := by
  induction h with
  | nil => cases ha
  | @cons x l hx _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact .inl (hx _ hb')
    · exact .inr (hx _ ha')
    · exact ih ha' hb'

theorem mem_of_lookup {l : List (Nat × Nat)} {i o : Nat} (h : l.lookup i = some o) :
    (i, o) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons e l ih =>
    obtain ⟨j, p⟩ := e
    by_cases hij : i = j
    · subst hij
      simp only [List.lookup, BEq.rfl, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · have : (i == j) = false := by simpa using hij
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_isSome {l : List (Nat × Nat)} {i : Nat} (h : i ∈ l.map Prod.fst) :
    (l.lookup i).isSome := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    obtain ⟨j, p⟩ := e
    by_cases hij : i = j
    · subst hij; simp [List.lookup]
    · have : (i == j) = false := by simpa using hij
      simp only [List.lookup, this]
      simp only [List.map_cons, List.mem_cons] at h
      exact ih (h.resolve_left hij)

end VerifiedAsm.Frame
