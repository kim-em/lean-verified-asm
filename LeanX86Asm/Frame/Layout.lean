/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Frame.Config

/-!
# Frame layout

The frame of a function with configuration `cfg`, from the CFA (the value of `%rsp` before the
`call`, so the return address is at `CFA - 8`) down:

    CFA - 8                 return address
    CFA - 16                saved %rbp (if there is a frame pointer; %rbp then points here)
    ...                     the other saved registers (`pushes`), 8 bytes each, in order
    CFA - 8 - 8k            end of the save area (k = number of 8-byte saves)
    CFA - 8 - 8k - N        the slot area base `B`: N = `frameSize` bytes holding the slots
                            (at `B + offset i`) and padding

`%rsp` in the body is `B`, except in the red zone (`%rsp` stays at `CFA - 8 - 8k`, so the
slots are below it) and after realignment (over-aligned slots: `%rsp` is `B` rounded down to the
largest slot alignment, and the slots are addressed from it).

Proved here (all for every configuration):
* `slots_disjoint`: distinct slots don't overlap;
* `slot_aligned`: each slot offset is a multiple of the slot's alignment, so with a base aligned to
  the largest slot alignment, each slot is aligned (`slot_addr_aligned`);
* `slot_within`: each slot lies within the slot area, which lies within the `frameSize` bytes;
* `frame_aligned`: `8k + N ≡ 8 (mod 16)` unless the function is a slot-less leaf, so with
  `%rsp ≡ 8 (mod 16)` on entry, `B` is 16-byte aligned (`base_aligned`) — in particular at
  every call site, since outgoing arguments are at the bottom (`outgoing_first`);
* `redZone_fits`: in the red zone the frame takes at most 128 bytes below `%rsp`, and only leaf
  functions use it.
-/

@[expose] public section

namespace LeanX86Asm.Frame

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

namespace FrameConfig

variable (cfg : FrameConfig)

/-- The largest slot alignment (log 2). -/
def maxLog2Align : Nat := cfg.slots.foldl (fun m s => max m s.log2Align) 0

/-- Some slot needs more than the 16-byte alignment the ABI gives the stack. -/
def overAligned : Bool := cfg.maxLog2Align > 4

/-- A frame pointer is used: requested, or forced by a dynamic area or over-aligned slots. -/
def fp : Bool := cfg.framePointer || cfg.dynamic || cfg.overAligned

/-- `%rsp` is realigned (rounded down to the largest slot alignment) after the allocation. -/
def realign : Bool := cfg.overAligned

/-- The callee-saved registers pushed after the frame pointer, in push order: `saved` without
duplicates, and without `%rbp` when it is the frame pointer. -/
def pushes : List CalleeSaved :=
  (cfg.saved.filter fun r => !(cfg.fp && r == .rbp)).eraseDups

/-- The number of 8-byte saves below the return address: the pushes and the frame pointer. -/
def saves : Nat := cfg.pushes.length + (if cfg.fp then 1 else 0)

/-- The placement order: outgoing-argument slots first (so the first is at offset 0, at `%rsp`
in the body), then the others, each group in index order. -/
def order : List Nat :=
  (List.range cfg.slots.length).filter (fun i => (slotAt cfg.slots i).purpose == .outgoingArgs) ++
  (List.range cfg.slots.length).filter (fun i => (slotAt cfg.slots i).purpose != .outgoingArgs)

/-- `(index, offset)` of every slot, offsets from the slot area base. -/
def placement : List (Nat × Nat) := place cfg.slots cfg.order 0

/-- The bytes the slots span. -/
def slotArea : Nat := placeEnd cfg.slots cfg.order 0

/-- The offset of slot `i` from the slot area base. -/
def offset (i : Nat) : Nat := (cfg.placement.lookup i).getD 0

/-- The bytes below the save area: the slot area, padded so that the base is 16-byte aligned
(`8 * saves + frameSize ≡ 8 mod 16`). A leaf without slots needs nothing. -/
def frameSize : Nat :=
  if cfg.leaf && cfg.slots.isEmpty then 0
  else alignUp cfg.slotArea 16 + (if cfg.saves % 2 = 0 then 8 else 0)

/-- The frame is kept in the red zone: a leaf, with a frame of at most 128 bytes, no dynamic area
and no over-aligned slots. `%rsp` is not adjusted for the slots. -/
def useRedZone : Bool :=
  cfg.redZone && cfg.leaf && !cfg.dynamic && !cfg.overAligned && cfg.frameSize ≤ 128

/-- `%rsp` is moved down by `frameSize` in the prologue. -/
def allocates : Bool := !cfg.useRedZone && cfg.frameSize != 0

/-- The stack the frame needs below the return address (its part of `SysV.Call`'s
reservation; a non-leaf function also needs its callees'). Over-aligned frames need up to
`2 ^ maxLog2Align - 16` more for the realignment, and dynamic areas their allocations. -/
def frameBytes : Nat := 8 * cfg.saves + cfg.frameSize

/-- The offset of slot `i` from `%rsp` in the body (negative in the red zone). -/
def spOffset (i : Nat) : Int :=
  if cfg.useRedZone then (cfg.offset i : Int) - cfg.frameSize else cfg.offset i

/-- The offset of slot `i` from the CFA (not meaningful after realignment). -/
def cfaOffset (i : Nat) : Int := (cfg.offset i : Int) - (8 + cfg.frameBytes)

/-- The offset of slot `i` from `%rbp`, with a frame pointer and no realignment: `%rbp` is at
`CFA - 16`. -/
def rbpOffset (i : Nat) : Int := cfg.cfaOffset i + 16

/-! ## Layout theorems -/

theorem order_mem {i : Nat} (hi : i < cfg.slots.length) : i ∈ cfg.order := by
  simp only [order, List.mem_append, List.mem_filter, List.mem_range]
  by_cases h : (slotAt cfg.slots i).purpose = .outgoingArgs <;> simp [h, hi]

theorem mem_placement {i : Nat} (hi : i < cfg.slots.length) : (i, cfg.offset i) ∈ cfg.placement := by
  have hs := lookup_isSome (l := cfg.placement) (i := i)
    (by rw [placement, place_fst]; exact cfg.order_mem hi)
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
  rw [offset, ho]
  exact mem_of_lookup ho

/-- **Slots don't overlap.** -/
theorem slots_disjoint {i j : Nat} (hi : i < cfg.slots.length) (hj : j < cfg.slots.length)
    (hij : i ≠ j) :
    cfg.offset i + (slotAt cfg.slots i).size ≤ cfg.offset j ∨
      cfg.offset j + (slotAt cfg.slots j).size ≤ cfg.offset i :=
  pairwise_or (place_pairwise cfg.slots cfg.order 0) (cfg.mem_placement hi) (cfg.mem_placement hj)
    (fun h => hij (Prod.mk.inj h).1)

/-- **Each slot offset is aligned.** -/
theorem slot_aligned {i : Nat} (hi : i < cfg.slots.length) :
    cfg.offset i % (slotAt cfg.slots i).align = 0 :=
  (mem_place cfg.slots cfg.order 0 _ (cfg.mem_placement hi)).2.1

/-- **Each slot lies within the slot area.** -/
theorem slot_within {i : Nat} (hi : i < cfg.slots.length) :
    cfg.offset i + (slotAt cfg.slots i).size ≤ cfg.slotArea :=
  (mem_place cfg.slots cfg.order 0 _ (cfg.mem_placement hi)).2.2

/-- **The slot area lies within the frame.** -/
theorem slotArea_le : cfg.slotArea ≤ cfg.frameSize := by
  unfold frameSize
  split
  · rename_i h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    simp [slotArea, order, h.2, placeEnd]
  · exact Nat.le_trans (le_alignUp _ (by decide)) (Nat.le_add_right _ _)

theorem slot_within_frame {i : Nat} (hi : i < cfg.slots.length) :
    cfg.offset i + (slotAt cfg.slots i).size ≤ cfg.frameSize :=
  Nat.le_trans (cfg.slot_within hi) cfg.slotArea_le

theorem slot_log2Align_le {i : Nat} (hi : i < cfg.slots.length) :
    (slotAt cfg.slots i).log2Align ≤ cfg.maxLog2Align := by
  have key : ∀ (l : List SlotSpec) (m : Nat), ∀ s ∈ l,
      s.log2Align ≤ l.foldl (fun m s => max m s.log2Align) m := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons x l ih =>
      intro m s hs
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hs with rfl | hs
      · have : ∀ (l : List SlotSpec) (m : Nat), m ≤ l.foldl (fun m s => max m s.log2Align) m := by
          intro l; induction l with
          | nil => intro m; exact Nat.le_refl _
          | cons y l ih => intro m; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
        exact Nat.le_trans (Nat.le_max_right _ _) (this _ _)
      · exact ih _ _ hs
  exact key _ _ _ (by simp [slotAt, List.getElem?_eq_getElem hi])

/-- **Each slot is aligned**, given a slot area base aligned to the largest slot alignment (the
16 bytes the ABI provides, or the realigned `%rsp`). -/
theorem slot_addr_aligned {i : Nat} (hi : i < cfg.slots.length) {base : Nat}
    (hb : base % 2 ^ cfg.maxLog2Align = 0) :
    (base + cfg.offset i) % (slotAt cfg.slots i).align = 0 := by
  have hdvd : (slotAt cfg.slots i).align ∣ 2 ^ cfg.maxLog2Align :=
    Nat.pow_dvd_pow 2 (cfg.slot_log2Align_le hi)
  have h1 : (slotAt cfg.slots i).align ∣ base :=
    Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero hb)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add h1 (Nat.dvd_of_mod_eq_zero (cfg.slot_aligned hi)))

/-- **The slot area base is 16-byte aligned**: the saves and the frame take `8 mod 16` bytes,
so with `%rsp ≡ 8 (mod 16)` on entry the base is a multiple of 16. -/
theorem frame_aligned (h : cfg.leaf = false ∨ cfg.slots ≠ []) :
    cfg.frameBytes % 16 = 8 := by
  have hm := alignUp_mod cfg.slotArea 16
  have hfs : cfg.frameSize = alignUp cfg.slotArea 16 + (if cfg.saves % 2 = 0 then 8 else 0) := by
    have hc : (cfg.leaf && cfg.slots.isEmpty) = false := by
      rcases h with h | h
      · simp [h]
      · simp [h]
    unfold frameSize
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
  rw [frameBytes, hfs]
  split <;> omega

/-- With `%rsp ≡ 8 (mod 16)` at entry (`E`), the slot area base `E - frameBytes` is 16-byte
aligned. -/
theorem base_aligned (h : cfg.leaf = false ∨ cfg.slots ≠ []) {E : Nat} (hE : E % 16 = 8)
    (hle : cfg.frameBytes ≤ E) : (E - cfg.frameBytes) % 16 = 0 := by
  have := cfg.frame_aligned h
  omega

/-- **Red zone.** It is used only by leaf functions, and the frame then fits in the 128 bytes
below `%rsp`. -/
theorem redZone_fits (h : cfg.useRedZone = true) : cfg.leaf = true ∧ cfg.frameSize ≤ 128 := by
  simp only [useRedZone, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1.1.2, h.2⟩

/-- **Outgoing arguments at the bottom.** The first outgoing-argument slot is at offset 0. -/
theorem outgoing_first {i : Nat}
    (h : (List.range cfg.slots.length).find? (fun i => (slotAt cfg.slots i).purpose ==
      .outgoingArgs) = some i) : cfg.offset i = 0 := by
  have hl : cfg.order.head? = some i := by
    rw [order, List.head?_append, List.head?_filter, h]; rfl
  obtain ⟨rest, hrest⟩ : ∃ rest, cfg.order = i :: rest := by
    cases ho : cfg.order with
    | nil => rw [ho] at hl; cases hl
    | cons j rest => rw [ho] at hl; cases hl; exact ⟨rest, rfl⟩
  have : cfg.placement.lookup i = some 0 := by
    have ha := (slotAt cfg.slots i).align_pos
    have h0 : alignUp 0 (slotAt cfg.slots i).align = 0 := by
      rw [alignUp, Nat.zero_add, Nat.div_eq_of_lt (by omega), Nat.zero_mul]
    rw [placement, hrest]
    simp [place, h0]
  rw [offset, this]; rfl

end FrameConfig

/-- The layout of a frame, for consumers: where each slot is, and how big the frame is. -/
structure FrameLayout where
  /-- A frame pointer is kept in `%rbp`. -/
  fp : Bool
  /-- `%rsp` is realigned to `2 ^ maxLog2Align` after the allocation. -/
  realign : Bool
  /-- The frame lives in the red zone. -/
  redZone : Bool
  /-- The callee-saved registers pushed after the frame pointer, in order. -/
  pushes : List CalleeSaved
  /-- Bytes below the save area. -/
  frameSize : Nat
  /-- Each slot's offset from `%rsp` in the body. -/
  spOffsets : List Int

/-- Lay out a frame. The properties are the `FrameConfig` theorems above. -/
def layout (cfg : FrameConfig) : FrameLayout where
  fp := cfg.fp
  realign := cfg.realign
  redZone := cfg.useRedZone
  pushes := cfg.pushes
  frameSize := cfg.frameSize
  spOffsets := (List.range cfg.slots.length).map cfg.spOffset

end LeanX86Asm.Frame
