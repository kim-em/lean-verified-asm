/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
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
slots are below it) and after realignment (over-aligned slots: `%rsp` is rounded down to the
largest slot alignment after the pushes, then `frameSize`, a multiple of that alignment, is
allocated; `B` is the resulting `%rsp`, and the slots are addressed from it).

Proved here (all for every configuration):
* `slots_disjoint`: distinct slots don't overlap;
* `slot_aligned`: each slot offset is a multiple of the slot's alignment, so with a base aligned to
  the largest slot alignment, each slot is aligned (`slot_addr_aligned`);
* `slot_within`: each slot lies within the slot area, which lies within the `frameSize` bytes;
* `frame_aligned`: outside the red zone and without realignment, `8k + N ≡ 8 (mod 16)` unless
  the function is a slot-less leaf, so with `%rsp ≡ 8 (mod 16)` on entry, `B` is 16-byte
  aligned (`base_aligned`) — in particular at every call site, since outgoing arguments are at
  the bottom (`outgoing_first`);
* `redZone_fits`: in the red zone the frame takes at most 128 bytes below `%rsp`, and only leaf
  functions use it; the frame there is the exact aligned extent of the slots (`rzSize`), and its
  base is aligned to the largest slot alignment (`rz_base_aligned`);
* `static_small`: a static frame's `frameSize` (the allocation below the saves, not
  `frameBytes`) is below one page (`probeInterval`), so it needs no probes;
* `realignGap_le`, `realignGap_max`: the realignment skips at most `realignMax` bytes
  (`A - 8` with an even number of saves, `A - 16` with an odd one), and that is reached.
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

/-- The page size assumed for stack probing (stack-clash protection): no instruction sequence
the frame code emits moves `%rsp` more than this far below the last stack word it touched, so a guard page
below the stack is never skipped. -/
def probeInterval : Nat := 4096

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

/-- `%rsp` is realigned (rounded down to the largest slot alignment) before the allocation. -/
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

/-- The red-zone frame: the smallest extent `X ≥ slotArea` that puts the slot area base
(`CFA - 8 - 8 * saves - X`) on the largest slot alignment (at most 16 here). -/
def rzSize : Nat :=
  let A := 2 ^ cfg.maxLog2Align
  let c := (8 + 8 * cfg.saves) % A
  alignUp (cfg.slotArea + c) A - c

/-- The frame is kept in the red zone: a leaf, with a frame of at most 128 bytes, no dynamic area,
no over-aligned slots and no stack protector. `%rsp` is not adjusted for the slots. -/
def useRedZone : Bool :=
  cfg.redZone && cfg.leaf && !cfg.dynamic && !cfg.overAligned && !cfg.stackProtector &&
    decide (cfg.rzSize ≤ 128)

/-- The offset of the stack-protector canary from the slot area base: the first 8-byte aligned
offset above every slot. -/
def canaryOffset : Nat := alignUp cfg.slotArea 8

/-- The bytes the frame's own data spans from the slot area base: the slots, and with a stack
protector the canary above them. -/
def extent : Nat := if cfg.stackProtector then cfg.canaryOffset + 8 else cfg.slotArea

/-- The bytes below the save area:
* in the red zone, `rzSize`, the exact aligned extent of the slots;
* nothing for an unprotected leaf without slots;
* with realignment, the `extent` rounded up to the largest alignment (the prologue rounds
  `%rsp` down to that alignment before allocating);
* otherwise the `extent` padded so that the base is 16-byte aligned
  (`8 * saves + frameSize ≡ 8 mod 16`). -/
def frameSize : Nat :=
  if cfg.useRedZone then cfg.rzSize
  else if cfg.leaf && cfg.slots.isEmpty && !cfg.stackProtector then 0
  else if cfg.realign then alignUp cfg.extent (2 ^ cfg.maxLog2Align)
  else alignUp cfg.extent 16 + (if cfg.saves % 2 = 0 then 8 else 0)

/-- `%rsp` is moved down by `frameSize` in the prologue. -/
def allocates : Bool := !cfg.useRedZone && cfg.frameSize != 0

/-- The stack the frame needs below the return address (its part of `SysV.Call`'s
reservation; a non-leaf function also needs its callees'). Over-aligned frames need up to
`realignMax` more for the realignment, and dynamic areas their allocations. -/
def frameBytes : Nat := 8 * cfg.saves + cfg.frameSize

/-- The most stack the realignment can skip (`andq $-A, %rsp` after the saves, with
`A = 2 ^ maxLog2Align`). At entry `%rsp ≡ 8 (mod 16)`, so after `saves` pushes `%rsp` is
`8 (mod 16)` when `saves` is even and `0 (mod 16)` when it is odd: the gap is at most `A - 8`
or `A - 16` (`realignGap_le`), and the bound is reached (`realignGap_max`). Zero without
realignment. -/
def realignMax : Nat :=
  if cfg.realign then 2 ^ cfg.maxLog2Align - (if cfg.saves % 2 = 0 then 8 else 16) else 0

/-- No dynamic area, no realignment, and a frame below one page (so the prologue needs no
probes): `%rsp` in the body is a fixed offset from the CFA, and the prologue and epilogue are
straight-line code proved in `LeanX86Asm.Frame.Spec`. -/
def static : Bool := !cfg.dynamic && !cfg.realign && decide (cfg.frameSize < probeInterval)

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

theorem rzSize_ge : cfg.slotArea ≤ cfg.rzSize := by
  have hA : 0 < 2 ^ cfg.maxLog2Align := Nat.two_pow_pos _
  have := le_alignUp (cfg.slotArea + (8 + 8 * cfg.saves) % 2 ^ cfg.maxLog2Align) hA
  simp only [rzSize]
  omega

theorem rzSize_mod : (8 + 8 * cfg.saves + cfg.rzSize) % 2 ^ cfg.maxLog2Align = 0 := by
  have hA : 0 < 2 ^ cfg.maxLog2Align := Nat.two_pow_pos _
  have h1 := le_alignUp (cfg.slotArea + (8 + 8 * cfg.saves) % 2 ^ cfg.maxLog2Align) hA
  have h2 := alignUp_mod (cfg.slotArea + (8 + 8 * cfg.saves) % 2 ^ cfg.maxLog2Align)
    (2 ^ cfg.maxLog2Align)
  have h3 := Nat.mod_add_div (8 + 8 * cfg.saves) (2 ^ cfg.maxLog2Align)
  simp only [rzSize]
  generalize alignUp (cfg.slotArea + (8 + 8 * cfg.saves) % 2 ^ cfg.maxLog2Align)
    (2 ^ cfg.maxLog2Align) = X at h1 h2 ⊢
  generalize (8 + 8 * cfg.saves) % 2 ^ cfg.maxLog2Align = c at h1 h3 ⊢
  generalize 2 ^ cfg.maxLog2Align = A at hA h2 h3 ⊢
  obtain ⟨q, rfl⟩ : ∃ q, X = A * q := ⟨X / A, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)).symm⟩
  rw [show 8 + 8 * cfg.saves + (A * q - c) = A * (q + (8 + 8 * cfg.saves) / A) by
    rw [Nat.mul_add]; omega]
  exact Nat.mul_mod_right _ _

/-- **The slot area lies within the frame.** -/
theorem slotArea_le_extent : cfg.slotArea ≤ cfg.extent := by
  unfold extent canaryOffset
  split
  · exact Nat.le_trans (le_alignUp _ (by decide)) (Nat.le_add_right _ _)
  · exact Nat.le_refl _

theorem extent_le : cfg.extent ≤ cfg.frameSize ∨ cfg.useRedZone = true := by
  unfold frameSize
  split
  · exact .inr ‹_›
  refine .inl ?_
  split
  · rename_i h
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at h
    simp [extent, slotArea, order, h.1.2, h.2, placeEnd]
  split
  · exact le_alignUp _ (Nat.two_pow_pos _)
  · exact Nat.le_trans (le_alignUp _ (by decide)) (Nat.le_add_right _ _)

theorem slotArea_le : cfg.slotArea ≤ cfg.frameSize := by
  rcases cfg.extent_le with h | h
  · exact Nat.le_trans cfg.slotArea_le_extent h
  · simp only [frameSize, h, ↓reduceIte]; exact cfg.rzSize_ge

theorem slot_within_frame {i : Nat} (hi : i < cfg.slots.length) :
    cfg.offset i + (slotAt cfg.slots i).size ≤ cfg.frameSize :=
  Nat.le_trans (cfg.slot_within hi) cfg.slotArea_le

/-! ### The stack-protector canary -/

/-- **The canary is above every slot.** -/
theorem slot_below_canary {i : Nat} (hi : i < cfg.slots.length) :
    cfg.offset i + (slotAt cfg.slots i).size ≤ cfg.canaryOffset :=
  Nat.le_trans (cfg.slot_within hi) (le_alignUp _ (by decide))

/-- The canary slot is 8-byte aligned (from an 8-byte aligned base). -/
theorem canary_aligned : cfg.canaryOffset % 8 = 0 := alignUp_mod _ _

/-- **The canary is inside the frame**, below the saved registers: its 8 bytes end at or below
`frameSize`, the end of the slot area (where the save area starts). -/
theorem canary_within (hsp : cfg.stackProtector = true) :
    cfg.canaryOffset + 8 ≤ cfg.frameSize := by
  have hrz : cfg.useRedZone = false := by simp [useRedZone, hsp]
  rcases cfg.extent_le with h | h
  · simpa [extent, hsp] using h
  · rw [hrz] at h; cases h

/-- **The canary lies between the locals and the return address.** For a frame entered with the
return address at `E` (so the slot area base is `B = E - frameBytes`, without realignment), every
slot ends at or below the canary, and the canary ends at or below the saved registers, which end
at the return address: `B + offset i + size ≤ B + canaryOffset < B + canaryOffset + 8 ≤
E - 8 * saves ≤ E`. A contiguous overflow of a local towards higher addresses therefore
overwrites the canary before any saved register or the return address. -/
theorem canary_between (hsp : cfg.stackProtector = true) {E : Nat} (hle : cfg.frameBytes ≤ E)
    {i : Nat} (hi : i < cfg.slots.length) :
    (E - cfg.frameBytes) + cfg.offset i + (slotAt cfg.slots i).size ≤
        (E - cfg.frameBytes) + cfg.canaryOffset ∧
      (E - cfg.frameBytes) + cfg.canaryOffset + 8 ≤ E - 8 * cfg.saves ∧
      E - 8 * cfg.saves ≤ E := by
  have h1 := cfg.slot_below_canary hi
  have h2 := cfg.canary_within hsp
  have h3 : cfg.frameBytes = 8 * cfg.saves + cfg.frameSize := rfl
  omega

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

/-- **The slot area base is 16-byte aligned** (outside the red zone and without realignment):
the saves and the frame take `8 mod 16` bytes, so with `%rsp ≡ 8 (mod 16)` on entry the base is
a multiple of 16. -/
theorem frame_aligned (hrz : cfg.useRedZone = false) (hre : cfg.realign = false)
    (h : cfg.leaf = false ∨ cfg.slots ≠ []) : cfg.frameBytes % 16 = 8 := by
  have hm := alignUp_mod cfg.extent 16
  have hfs : cfg.frameSize = alignUp cfg.extent 16 + (if cfg.saves % 2 = 0 then 8 else 0) := by
    have hc : (cfg.leaf && cfg.slots.isEmpty && !cfg.stackProtector) = false := by
      rcases h with h | h
      · simp [h]
      · simp [h]
    unfold frameSize
    simp only [hrz, hc, hre, Bool.false_eq_true, ↓reduceIte]
  rw [frameBytes, hfs]
  split <;> omega

/-- **A protected frame is aligned**, leaf or not: outside realignment, `8 * saves + frameSize ≡
8 (mod 16)`, so the body's `%rsp` (and the failure call) is 16-byte aligned. -/
theorem frame_aligned_sp (hsp : cfg.stackProtector = true) (hre : cfg.realign = false) :
    cfg.frameBytes % 16 = 8 := by
  have hrz : cfg.useRedZone = false := by simp [useRedZone, hsp]
  have hm := alignUp_mod cfg.extent 16
  have hfs : cfg.frameSize = alignUp cfg.extent 16 + (if cfg.saves % 2 = 0 then 8 else 0) := by
    have hc : (cfg.leaf && cfg.slots.isEmpty && !cfg.stackProtector) = false := by simp [hsp]
    unfold frameSize
    simp only [hrz, hc, hre, Bool.false_eq_true, ↓reduceIte]
  rw [frameBytes, hfs]
  split <;> omega

/-- With `%rsp ≡ 8 (mod 16)` at entry (`E`), the slot area base `E - frameBytes` is 16-byte
aligned (outside the red zone and without realignment). -/
theorem base_aligned (hrz : cfg.useRedZone = false) (hre : cfg.realign = false)
    (h : cfg.leaf = false ∨ cfg.slots ≠ []) {E : Nat} (hE : E % 16 = 8)
    (hle : cfg.frameBytes ≤ E) : (E - cfg.frameBytes) % 16 = 0 := by
  have := cfg.frame_aligned hrz hre h
  omega

/-- **Red zone.** It is used only by leaf functions, and the frame then fits in the 128 bytes
below `%rsp`. -/
theorem redZone_fits (h : cfg.useRedZone = true) : cfg.leaf = true ∧ cfg.frameSize ≤ 128 := by
  have h' := h
  simp only [useRedZone, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h'
  refine ⟨h'.1.1.1.1.2, ?_⟩
  simp only [frameSize, h, ↓reduceIte]
  exact h'.2

/-- **Red-zone slots are aligned.** In the red zone the slot area base `E - frameBytes` is
aligned to the largest slot alignment, so every slot is aligned (`slot_addr_aligned`). -/
theorem rz_base_aligned (h : cfg.useRedZone = true) {E : Nat} (hE : E % 16 = 8)
    (hle : cfg.frameBytes ≤ E) : (E - cfg.frameBytes) % 2 ^ cfg.maxLog2Align = 0 := by
  have h' := h
  simp only [useRedZone, overAligned, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at h'
  have hfs : cfg.frameBytes = 8 * cfg.saves + cfg.rzSize := by
    simp only [frameBytes, frameSize, h, ↓reduceIte]
  have hm := cfg.rzSize_mod
  have hk : cfg.maxLog2Align ≤ 4 := h'.1.1.2
  rw [hfs] at hle ⊢
  have hA : 2 ^ cfg.maxLog2Align ∣ 16 := by
    have := Nat.pow_dvd_pow 2 hk; simpa using this
  -- E - fb = (E + 8) - (8 + fb), and both are 0 mod A (E + 8 is 0 mod 16)
  have h16 : 2 ^ cfg.maxLog2Align ∣ E + 8 := Nat.dvd_trans hA (by omega)
  have h2 := Nat.dvd_of_mod_eq_zero hm
  have := Nat.dvd_sub h16 h2
  rw [show E + 8 - (8 + 8 * cfg.saves + cfg.rzSize) = E - (8 * cfg.saves + cfg.rzSize) by omega]
    at this
  exact Nat.mod_eq_zero_of_dvd this

/-- **Static frames need no probes**: their allocation (`frameSize`, which excludes the register
saves) is below one page. -/
theorem static_small (h : cfg.static = true) : cfg.frameSize < probeInterval := by
  simp only [static, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem realign_pow (h : cfg.realign = true) :
    32 ≤ 2 ^ cfg.maxLog2Align ∧ 2 ^ cfg.maxLog2Align % 16 = 0 := by
  simp only [realign, overAligned, decide_eq_true_eq] at h
  obtain ⟨k, hk⟩ : ∃ k, cfg.maxLog2Align = k + 5 := ⟨cfg.maxLog2Align - 5, by omega⟩
  rw [hk, Nat.pow_add]
  have := Nat.two_pow_pos k
  constructor <;> omega

/-- **The realignment gap is at most `realignMax`**: from any entry `%rsp` `E ≡ 8 (mod 16)`,
the `andq` after the saves skips at most `realignMax` bytes. -/
theorem realignGap_le (h : cfg.realign = true) (E : Nat) (hE : E % 16 = 8)
    (hs : 8 * cfg.saves ≤ E) : (E - 8 * cfg.saves) % 2 ^ cfg.maxLog2Align ≤ cfg.realignMax := by
  obtain ⟨h32, h16⟩ := cfg.realign_pow h
  have hlt := Nat.mod_lt (E - 8 * cfg.saves) (show 0 < 2 ^ cfg.maxLog2Align by omega)
  have hmod : (E - 8 * cfg.saves) % 2 ^ cfg.maxLog2Align % 16 = (E - 8 * cfg.saves) % 16 :=
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h16)
  simp only [realignMax, h, ite_true]
  split <;> omega

/-- **`realignMax` is reached**: some entry `%rsp` loses exactly `realignMax` bytes. -/
theorem realignGap_max (h : cfg.realign = true) :
    ∃ E, E % 16 = 8 ∧ 8 * cfg.saves ≤ E ∧
      (E - 8 * cfg.saves) % 2 ^ cfg.maxLog2Align = cfg.realignMax := by
  obtain ⟨h32, h16⟩ := cfg.realign_pow h
  refine ⟨8 * cfg.saves + 2 ^ cfg.maxLog2Align + cfg.realignMax, ?_, by omega, ?_⟩ <;>
    simp only [realignMax, h, ite_true]
  · split <;> omega
  · rw [show 8 * cfg.saves + 2 ^ cfg.maxLog2Align +
        (2 ^ cfg.maxLog2Align - if cfg.saves % 2 = 0 then 8 else 16) - 8 * cfg.saves =
        (2 ^ cfg.maxLog2Align - if cfg.saves % 2 = 0 then 8 else 16) + 2 ^ cfg.maxLog2Align * 1
        by split <;> omega, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by split <;> omega)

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
  /-- `%rsp` is realigned to `2 ^ maxLog2Align` before the allocation. -/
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
