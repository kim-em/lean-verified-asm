/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.DynSpec
public import AArch64Asm.Frame.Proof.Dynamic
public import AArch64Asm.Frame.Proof.Call
import Kraken.SeparationTactics
import all Kraken.Separation
import all Kraken.Mem

/-!
# A dynamic frame's body: the frame invariant

Milestone 21, step 21.5a: `FrameInvD` (`AArch64Asm.Frame.DynSpec`) at the body's start, across
each dynamic-area part, at a call and at an exit.

* **The start** (`FrameInv.toD`): the prologue's `FrameInv` is `FrameInvD` with no live block
  and no live mark, the locals owned and the outgoing area at `B`.
* **The parts** (each from the fragment its builder makes, `Frame.dynAlloc`, `Frame.alloca`,
  `Frame.mark`, `Frame.release`, as `FnPart.ok` checks it): `FrameInvD.dynAlloc` and
  `FrameInvD.alloca` (a new block below `C`, its extent holding the block and the previous
  outgoing area, and the outgoing area at the new `sp`), `FrameInvD.mark` (the mark slot, owned
  in the locals, holds `sp`, a live mark) and `FrameInvD.release` (to the `k`-th most recent
  live mark `v`: `sp := v`, the blocks below `v` freed into the callees' budget, that mark and
  the `k` younger ones retired, by position, into the locals). Each keeps `x29` and the callee-saved
  registers the frame does not save, and changes nothing but its clobbers. The mark slot is the
  same cell for the code, which addresses it from `x29` (`Geometry.markFromFp`), and for the
  invariant, which places it in the body area (`Geometry.markAddr`): `markFromFp_addr`.
* **A call** (`FrameInvD.callArgs`, `FrameInvD.of_retArgs`): the callee's `AAPCS64.Call`, with
  the stack arguments in its memory frame, at the call site's `C` with the remaining budget, and
  `FrameInvD` back from its `AAPCS64.Ret`, with the arguments' bytes owned.
* **The static frame from a dynamic body** (`FrameInvD.slotAddr_local`, `slotAddr_out`,
  `vaStart_operands`): a local slot, a `va_list` in one, and `va_start`'s save-area and CFA
  operands are addressed from `x29`, at their places in the static frame; an outgoing slot (by
  its purpose) from the current `sp`.
* **Scopes** (`FrameInvD.scope`, `FrameInvD.twoScopes`): `mark i`, an allocation and
  `release i` compose by `FragmentSpec.seq` (each part label-closed) and end in the ghost they
  began with, slot `i`'s bytes back in the locals, so scopes repeat.
* **An exit** (`atExit_dyn`): from `FrameInvD`, whatever `sp` the dynamic area left, the
  epilogue (`add sp, x29, #0`, the reloads, the pop) runs as from `FrameInv` at `B`
  (`FrameInvD.toFrameInv`: the dynamic area, its blocks and the outgoing area merge back into
  the callees' reservation and the body area).

The memory lemmas: the blocks' extents tile `[C + out, B + out)` (`blocks_prefix`,
`blocks_owned`); a reservation splits at any `T` in it (`reserve_split_at`) and regroups with the
outgoing area (`reserve_regroup`); an 8-byte cell of an extent's footprint can be taken out and
put back (`Extent.pick`, `Extent.place`).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm
open AArch64Asm.Link

@[expose] public section

namespace AArch64Asm.Frame

/-! ## Addresses -/

theorem toNat_add_ofNat {a : BitVec 64} {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + .ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

theorem add_ofNat_eq {a b : BitVec 64} {i : Nat} (h : a.toNat + i = b.toNat) :
    a + .ofNat 64 i = b :=
  BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by have := b.isLt; omega)]; exact h)

theorem add_ofNat_add (a : BitVec 64) (i j : Nat) :
    a + .ofNat 64 i + .ofNat 64 j = a + .ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem add_ofNat_sub {a c : BitVec 64} (h : a.toNat ≤ c.toNat) :
    a + .ofNat 64 (c.toNat - a.toNat) = c :=
  add_ofNat_eq (by omega)

/-! ## Owned bytes and extents -/

theorem owned_join {i j : Nat} {a b : BitVec 64} (hb : a + .ofNat 64 i = b) (h : i + j ≤ 2 ^ 64) :
    Owned i a ⋆ Owned j b = Owned (i + j) a := by
  rw [Owned.split i j a h, hb]

/-- **A reservation splits at every `T` in it**: `Reserve d C` is the reservation below `T` and
the bytes `[T, C)`. -/
theorem reserve_split_at {T C : BitVec 64} {d : Nat} (hTC : T.toNat ≤ C.toNat)
    (hk : C.toNat - T.toNat ≤ d) (hdC : d ≤ C.toNat) :
    Reserve d C = Reserve (d - (C.toNat - T.toNat)) T ⋆ Owned (C.toNat - T.toNat) T := by
  have hlo : T - .ofNat 64 (d - (C.toNat - T.toNat)) = C - .ofNat 64 d :=
    BitVec.eq_of_toNat_eq (by rw [reserve_lo (by omega), reserve_lo hdC]; omega)
  have hT : C - .ofNat 64 d + .ofNat 64 (d - (C.toNat - T.toNat)) = T :=
    add_ofNat_eq (by rw [reserve_lo hdC]; omega)
  show Owned d _ = Owned _ (T - _) ⋆ _
  rw [hlo, owned_join hT (by have := C.isLt; omega)]
  congr 1; omega

/-- **The reservation regroups with the outgoing area**: `Reserve d C`, the `out` bytes at `C`
and the `k` bytes above them are `Reserve (d + k) v` and the `out` bytes at `v = C + k`. -/
theorem reserve_regroup {C v : BitVec 64} {d out k : Nat} (hv : C.toNat + k = v.toNat)
    (hdC : d ≤ C.toNat) (hvo : v.toNat + out ≤ 2 ^ 64) :
    Reserve d C ⋆ Owned out C ⋆ Owned k (C + .ofNat 64 out) = Reserve (d + k) v ⋆ Owned out v := by
  have h1 : Owned out C ⋆ Owned k (C + .ofNat 64 out) = Owned k C ⋆ Owned out v := by
    rw [owned_join rfl (by omega), Nat.add_comm out k, owned_join (add_ofNat_eq hv) (by omega)]
  rw [sep_assoc, h1, ← sep_assoc,
    reserve_split_at (T := C) (C := v) (d := d + k) (by omega) (by omega) (by omega),
    show v.toNat - C.toNat = k by omega, show d + k - k = d by omega]

theorem Extent.owned {n : Nat} {lo : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (h : Extent n lo P m) : Owned n lo m := h.1

theorem Extent.prop {n : Nat} {lo : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (h : Extent n lo P m) : P m := h.2

theorem Extent.of_owned {n : Nat} {lo : BitVec 64} {m : Mem 64} (h : Owned n lo m) :
    Extent n lo (Owned n lo) m := ⟨h, h⟩

/-- **An extent grows down** by the owned bytes just below it. -/
theorem Extent.grow {j n : Nat} {a b : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hb : a + .ofNat 64 j = b) (h2 : j + n ≤ 2 ^ 64) (h : (Owned j a ⋆ Extent n b P) m) :
    Extent (j + n) a (Owned j a ⋆ P) m := by
  obtain ⟨x, y, hu, hd, hx, hy⟩ := h
  refine ⟨?_, x, y, hu, hd, hx, hy.2⟩
  rw [← owned_join hb h2]
  exact ⟨x, y, hu, hd, hx, hy.1⟩

/-- The `n` bytes at `lo` around the 8 at `A = lo + k`. -/
theorem owned_around {n k : Nat} {lo A : BitVec 64} (hA : lo + .ofNat 64 k = A) (hk : k + 8 ≤ n)
    (hn : n ≤ 2 ^ 64) :
    Owned n lo = Owned 8 A ⋆ (Owned k lo ⋆ Owned (n - k - 8) (A + .ofNat 64 8)) := by
  have h1 := Owned.split k (n - k) lo (by omega)
  rw [show k + (n - k) = n by omega, hA] at h1
  have h2 := Owned.split 8 (n - k - 8) A (by omega)
  rw [show 8 + (n - k - 8) = n - k by omega] at h2
  rw [h1, h2]
  ac_rfl

/-- An extent with its 8 bytes at `A = lo + k` taken out: contents `Q`, and the rest of the
footprint. -/
def Extent.Hole (n : Nat) (lo A : BitVec 64) (k : Nat) (Q : Mem 64 → Prop) : Mem 64 → Prop :=
  fun y => Q y ∧ (Owned k lo ⋆ Owned (n - k - 8) (A + .ofNat 64 8)) y

/-- **Take an owned cell out of an extent.** -/
theorem Extent.pick {n k : Nat} {lo A : BitVec 64} {Q : Mem 64 → Prop} {m : Mem 64}
    (hA : lo + .ofNat 64 k = A) (hk : k + 8 ≤ n) (hn : n ≤ 2 ^ 64)
    (h : Extent n lo (Owned 8 A ⋆ Q) m) : (Owned 8 A ⋆ Extent.Hole n lo A k Q) m := by
  obtain ⟨hown, x, y, hu, hd, hx, hQ⟩ := h
  rw [owned_around hA hk hn] at hown
  obtain ⟨x', y', hu', hd', hx', hy'⟩ := hown
  have hy : y = y' := sep_cancel_footprint hu hd hu' hd' fun a => by
    rw [Owned.mem hx, Owned.mem hx']
  subst hy
  exact ⟨x, y, hu, hd, hx, hQ, hy'⟩

/-- **Put a cell back into an extent.** -/
theorem Extent.place {n k : Nat} {lo A : BitVec 64} {Q : Mem 64 → Prop} {v : UInt64}
    {m : Mem 64} (hA : lo + .ofNat 64 k = A) (hk : k + 8 ≤ n) (hn : n ≤ 2 ^ 64)
    (h : (Cell v A ⋆ Extent.Hole n lo A k Q) m) : Extent n lo (Cell v A ⋆ Q) m := by
  obtain ⟨x, y, hu, hd, hx, hQ, hy⟩ := h
  refine ⟨?_, x, y, hu, hd, hx, hQ⟩
  rw [owned_around hA hk hn]
  exact ⟨x, y, hu, hd, Cell.owned hx, hy⟩

/-- `Extent.pick` in a frame. -/
theorem Extent.pick_frame {n k : Nat} {lo A : BitVec 64} {Q F : Mem 64 → Prop} {m : Mem 64}
    (hA : lo + .ofNat 64 k = A) (hk : k + 8 ≤ n) (hn : n ≤ 2 ^ 64)
    (h : (Extent n lo (Owned 8 A ⋆ Q) ⋆ F) m) : (Owned 8 A ⋆ (Extent.Hole n lo A k Q ⋆ F)) m := by
  rw [← sep_assoc]
  exact sep_mono (fun _ h => Extent.pick hA hk hn h) (fun _ h => h) h

/-- `Extent.place` in a frame. -/
theorem Extent.place_frame {n k : Nat} {lo A : BitVec 64} {Q F : Mem 64 → Prop} {v : UInt64}
    {m : Mem 64} (hA : lo + .ofNat 64 k = A) (hk : k + 8 ≤ n) (hn : n ≤ 2 ^ 64)
    (h : (Cell v A ⋆ (Extent.Hole n lo A k Q ⋆ F)) m) : (Extent n lo (Cell v A ⋆ Q) ⋆ F) m := by
  rw [← sep_assoc] at h
  exact sep_mono (fun _ h => Extent.place hA hk hn h) (fun _ h => h) h

/-! ## `sepAll` -/

/-- One of the predicates of a `sepAll`. -/
theorem sepAll_pick {α : Type} {f : α → Mem 64 → Prop} :
    ∀ {l : List α} {x : α} {m : Mem 64}, x ∈ l → sepAll (l.map f) m → (f x ⋆ fun _ => True) m
  | y :: ys, x, m, hx, h => by
    simp only [List.map_cons, sepAll_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact sep_mono (fun _ h => h) (fun _ _ => trivial) h
    · have h' := sep_mono (fun _ _ => trivial) (fun _ h => sepAll_pick hx h) h
      rw [sep_comm_l] at h'
      exact sep_mono (fun _ h => h) (fun _ _ => trivial) h'

/-- A `sepAll` is that of the elements after the first `k` and that of the first `k`. -/
theorem sepAll_drop_take {α : Type} (f : α → Mem 64 → Prop) :
    ∀ (k : Nat) (l : List α), sepAll (l.map f) =
      sepAll ((l.drop k).map f) ⋆ sepAll ((l.take k).map f)
  | 0, l => by simp [sep_emp]
  | _ + 1, [] => by simp [emp_sep]
  | k + 1, x :: xs => by
    simp only [List.drop_succ_cons, List.take_succ_cons, List.map_cons, sepAll_cons,
      sepAll_drop_take f k xs]
    ac_rfl


/-! ## The live blocks -/

@[simp] theorem dynSp_nil (B : BitVec 64) : dynSp B [] = B := rfl

@[simp] theorem dynSp_cons (B : BitVec 64) (b : DynBlock) (bs : List DynBlock) :
    dynSp B (b :: bs) = b.sp := rfl

theorem blocks_cons (out : Nat) (B : BitVec 64) (b : DynBlock) (bs : List DynBlock) :
    Blocks out B (b :: bs) =
      Extent ((dynSp B bs).toNat - b.sp.toNat) (b.sp + .ofNat 64 out) b.P ⋆ Blocks out B bs :=
  rfl

theorem dynSp_le_of_ok {B : BitVec 64} :
    ∀ {bs : List DynBlock}, BlocksOk B bs → (dynSp B bs).toNat ≤ B.toNat
  | [], _ => Nat.le_refl _
  | _ :: _, ⟨_, h, hok⟩ => Nat.le_trans h (dynSp_le_of_ok hok)

theorem BlocksOk.dynSp_aligned {B : BitVec 64} (hB : B.toNat % 16 = 0) :
    ∀ {bs : List DynBlock}, BlocksOk B bs → (dynSp B bs).toNat % 16 = 0
  | [], _ => hB
  | _ :: _, ⟨h, _⟩ => h

theorem dynSp_congr {B : BitVec 64} :
    ∀ {bs bs' : List DynBlock}, bs'.map (·.sp) = bs.map (·.sp) → dynSp B bs' = dynSp B bs
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [List.map_cons, List.cons.injEq] at h; exact h.1
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem BlocksOk.congr {B : BitVec 64} :
    ∀ {bs bs' : List DynBlock}, bs'.map (·.sp) = bs.map (·.sp) → BlocksOk B bs → BlocksOk B bs'
  | [], [], _, h => h
  | _ :: _, _ :: _, h, ⟨h1, h2, h3⟩ => by
    simp only [List.map_cons, List.cons.injEq] at h
    refine ⟨by rw [h.1]; exact h1, by rw [dynSp_congr h.2, h.1]; exact h2, BlocksOk.congr h.2 h3⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

theorem dynBounds_congr {B : BitVec 64} {bs bs' : List DynBlock}
    (h : bs'.map (·.sp) = bs.map (·.sp)) : dynBounds B bs' = dynBounds B bs := by
  simp only [dynBounds, h]

theorem dynSp_mem_bounds (B : BitVec 64) : ∀ bs : List DynBlock, dynSp B bs ∈ dynBounds B bs
  | [] => by simp [dynSp, dynBounds]
  | _ :: _ => by simp [dynSp, dynBounds]

/-- Every live mark is at or above the current `sp`. -/
theorem bounds_ge {B : BitVec 64} :
    ∀ {bs : List DynBlock} {w : BitVec 64}, BlocksOk B bs → w ∈ dynBounds B bs →
      (dynSp B bs).toNat ≤ w.toNat
  | [], w, _, hw => by
    simp only [dynBounds, List.map_nil, List.nil_append, List.mem_singleton] at hw
    subst hw; exact Nat.le_refl _
  | _ :: _, _, ⟨_, hle, hok⟩, hw => by
    simp only [dynBounds, List.map_cons, List.cons_append, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact Nat.le_refl _
    · exact Nat.le_trans hle (bounds_ge hok hw)

/-- Every live mark is at or below `B`. -/
theorem bounds_le {B : BitVec 64} :
    ∀ {bs : List DynBlock} {w : BitVec 64}, BlocksOk B bs → w ∈ dynBounds B bs →
      w.toNat ≤ B.toNat
  | [], w, _, hw => by
    simp only [dynBounds, List.map_nil, List.nil_append, List.mem_singleton] at hw
    subst hw; exact Nat.le_refl _
  | _ :: _, _, ⟨_, hle, hok⟩, hw => by
    simp only [dynBounds, List.map_cons, List.cons_append, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact Nat.le_trans hle (dynSp_le_of_ok hok)
    · exact bounds_le hok hw

/-- Every live mark is 16-byte aligned. -/
theorem bounds_aligned {B : BitVec 64} (hB : B.toNat % 16 = 0) :
    ∀ {bs : List DynBlock} {w : BitVec 64}, BlocksOk B bs → w ∈ dynBounds B bs →
      w.toNat % 16 = 0
  | [], w, _, hw => by
    simp only [dynBounds, List.map_nil, List.nil_append, List.mem_singleton] at hw
    subst hw; exact hB
  | _ :: _, _, ⟨h16, _, hok⟩, hw => by
    simp only [dynBounds, List.map_cons, List.cons_append, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact h16
    · exact bounds_aligned hB hok hw

theorem BlocksOk.dropWhile {B : BitVec 64} (p : DynBlock → Bool) :
    ∀ {bs : List DynBlock}, BlocksOk B bs → BlocksOk B (bs.dropWhile p)
  | [], h => h
  | b :: bs, h => by
    rw [List.dropWhile_cons]
    split
    · exact BlocksOk.dropWhile p h.2.2
    · exact h

/-- **A release to a live mark `v` leaves `sp` at `v`**: the first block at or above `v` is at
`v`. -/
theorem dynSp_dropWhile {B v : BitVec 64} :
    ∀ {bs : List DynBlock}, BlocksOk B bs → v ∈ dynBounds B bs →
      dynSp B (bs.dropWhile fun b => decide (b.sp.toNat < v.toNat)) = v
  | [], _, hv => by
    simp only [dynBounds, List.map_nil, List.nil_append, List.mem_singleton] at hv
    simp [dynSp, hv]
  | b :: bs, ⟨_, hle, hok⟩, hv => by
    simp only [dynBounds, List.map_cons, List.cons_append, List.mem_cons] at hv
    rw [List.dropWhile_cons]
    by_cases hlt : b.sp.toNat < v.toNat
    · simp only [hlt, decide_true, ↓reduceIte]
      rcases hv with rfl | hv
      · omega
      · exact dynSp_dropWhile hok hv
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, dynSp]
      rcases hv with rfl | hv
      · rfl
      · have := bounds_ge hok hv
        exact BitVec.eq_of_toNat_eq (by omega)

/-- **The marks at or above `v` stay live** after a release to `v`. -/
theorem mem_bounds_dropWhile {B v : BitVec 64} :
    ∀ {bs : List DynBlock} {w : BitVec 64}, w ∈ dynBounds B bs → v.toNat ≤ w.toNat →
      w ∈ dynBounds B (bs.dropWhile fun b => decide (b.sp.toNat < v.toNat))
  | [], _, hw, _ => hw
  | b :: bs, w, hw, hvw => by
    rw [List.dropWhile_cons]
    by_cases hlt : b.sp.toNat < v.toNat
    · simp only [hlt, decide_true, ↓reduceIte]
      simp only [dynBounds, List.map_cons, List.cons_append, List.mem_cons] at hw
      rcases hw with rfl | hw
      · omega
      · exact mem_bounds_dropWhile hw hvw
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hw

/-- The marks a release keeps are live with the blocks it keeps: those older than the `k`-th
mark `(i, v)`, which hold `v` or more, so none is below `v`. -/
theorem MarksOk.release {B : BitVec 64} {v : UInt64} {bs : List DynBlock}
    {ms : List (Nat × UInt64)} {k i : Nat} (h : MarksOk B bs ms) (hv : ms[k]? = some (i, v)) :
    MarksOk B (bs.dropWhile fun b => decide (b.sp.toNat < v.toBitVec.toNat))
      (ms.drop (k + 1)) := by
  have hk : k < ms.length := by
    rcases Nat.lt_or_ge k ms.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hv; cases hv
  have hd : ms.drop k = (i, v) :: ms.drop (k + 1) := by
    rw [List.drop_eq_getElem_cons hk]
    rw [List.getElem?_eq_getElem hk] at hv
    simp only [Option.some.injEq] at hv
    rw [hv]
  have hp := h.2.sublist (List.drop_sublist k ms)
  rw [hd] at hp
  refine ⟨fun mk hmk => ?_, (List.pairwise_cons.mp hp).2⟩
  have hle : v.toBitVec.toNat ≤ mk.2.toBitVec.toNat := (List.pairwise_cons.mp hp).1 mk hmk
  have hmem : mk ∈ ms := List.mem_of_mem_drop hmk
  exact mem_bounds_dropWhile (h.1 mk hmem) hle

theorem dynSp_append_le {B : BitVec 64} :
    ∀ {pre suf : List DynBlock}, BlocksOk B (pre ++ suf) →
      (dynSp B (pre ++ suf)).toNat ≤ (dynSp B suf).toNat
  | [], _, _ => Nat.le_refl _
  | _ :: _, _, ⟨_, hle, hok⟩ => Nat.le_trans hle (dynSp_append_le hok)

/-- **The extents of the most recent blocks tile** `[C + out, C' + out)`, `C` the current `sp`
and `C'` that of the older blocks `suf`. -/
theorem blocks_prefix {out : Nat} {B : BitVec 64} (pre suf : List DynBlock) {m : Mem 64}
    (hok : BlocksOk B (pre ++ suf)) (h : Blocks out B (pre ++ suf) m) :
    (Owned ((dynSp B suf).toNat - (dynSp B (pre ++ suf)).toNat)
      (dynSp B (pre ++ suf) + .ofNat 64 out) ⋆ Blocks out B suf) m := by
  induction pre generalizing m with
  | nil => simp only [List.nil_append, Nat.sub_self, Owned.zero, emp_sep]; exact h
  | cons b pre ih =>
    simp only [List.cons_append] at hok h ⊢
    rw [blocks_cons] at h
    obtain ⟨-, hle, hok⟩ := hok
    have hle2 := dynSp_append_le hok
    obtain ⟨x, y, hu, hd, hx, hy⟩ := h
    have ih := ih hok hy
    have hj : b.sp + .ofNat 64 out + .ofNat 64 ((dynSp B (pre ++ suf)).toNat - b.sp.toNat) =
        dynSp B (pre ++ suf) + .ofNat 64 out := by
      rw [BitVec.add_assoc, BitVec.add_comm (.ofNat 64 out), ← BitVec.add_assoc,
        add_ofNat_sub hle]
    have hsz : (dynSp B suf).toNat - b.sp.toNat =
        ((dynSp B (pre ++ suf)).toNat - b.sp.toNat) +
          ((dynSp B suf).toNat - (dynSp B (pre ++ suf)).toNat) := by omega
    rw [dynSp_cons, hsz, ← owned_join hj (by have := (dynSp B suf).isLt; omega), sep_assoc]
    exact ⟨x, y, hu, hd, hx.1, ih⟩

/-- **The live blocks' extents tile** `[C + out, B + out)`. -/
theorem blocks_owned {out : Nat} {B : BitVec 64} {bs : List DynBlock} {m : Mem 64}
    (hok : BlocksOk B bs) (h : Blocks out B bs m) :
    Owned (B.toNat - (dynSp B bs).toNat) (dynSp B bs + .ofNat 64 out) m := by
  have := blocks_prefix (out := out) bs [] (by simpa using hok)
    (by simpa using h)
  simp only [List.append_nil] at this
  rw [show Blocks out B [] = emp from rfl, sep_emp] at this
  exact this

/-! ## A dynamic frame's geometry -/

/-- **A dynamic frame's body**: `B = E − N` (no realignment), the body area at `B` (`twoStep`),
and the CFA's base `x29 = E − P`. -/
theorem dyn_geometry {c : CheckedFrameConfig} (hd : c.cfg.dynamic = true) {E : BitVec 64}
    (hN : c.cfg.N ≤ E.toNat) :
    ((geometry c.cfg).bodySp E).toNat = E.toNat - c.cfg.N ∧
      (geometry c.cfg).bodyAddr E = (geometry c.cfg).bodySp E ∧
      (geometry c.cfg).fpToCfa = some c.cfg.P := by
  have hsh := c.cfg.dynamic_shape hd (c.cfg.valid_layoutValid c.valid)
  obtain ⟨hB, hbase, -, -, hfp, -⟩ := (c.cfg.geometry_spec E.toNat).2.2.2.1 hsh
  refine ⟨?_, ?_, ?_⟩
  · rw [Geometry.bodySp, hB, BitVec.toNat_ofNat, geometry_N]
    exact Nat.mod_eq_of_lt (by have := E.isLt; omega)
  · rw [Geometry.bodyAddr, hbase]; simp
  · rw [hfp, c.cfg.dynamic_fp hd]; rfl

/-- **The mark slot is the same cell for the code and for the invariant**: the code addresses
slot `i` `markFromFp i` bytes below `x29 = E − P` (`Frame.mark`, `Frame.release`), the
invariant at its place in the body area (`Geometry.markAddr`). -/
theorem markFromFp_addr {c : CheckedFrameConfig} (hd : c.cfg.dynamic = true) {E : BitVec 64}
    (hN : c.cfg.N ≤ E.toNat) {i : Nat} (hi : c.cfg.slotOff i ≤ c.cfg.A_b) :
    dynFp c.cfg E - .ofNat 64 ((geometry c.cfg).markFromFp i) =
      (geometry c.cfg).markAddr E i := by
  obtain ⟨hB, hA, -⟩ := dyn_geometry hd hN
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hlt := E.isLt
  rw [Geometry.markAddr, hA, Geometry.markFromFp, dynFp, below]
  simp only [geometry_P, geometry_A_b, geometry_slotOff]
  apply BitVec.eq_of_toNat_eq
  have h1 : (E - .ofNat 64 c.cfg.P).toNat = E.toNat - c.cfg.P := reserve_lo (by omega)
  rw [toNat_add_ofNat (by rw [hB]; omega), hB, reserve_lo (by rw [h1]; omega), h1]
  omega

/-! ## The frame invariant's facts -/

section

variable {cfg : FrameConfig} {e : Nat} {L Out R : Mem 64 → Prop} {ra : Int64} {gh : DynGhost}
  {t s : MachineData}

theorem FrameInvD.bodySp_aligned (h : FrameInvD cfg e L Out R ra gh t s) :
    ((geometry cfg).bodySp t.regs.SP.toBitVec).toNat % 16 = 0 := by
  have hN : cfg.N ≤ t.regs.SP.toBitVec.toNat := by
    have := h.2.2.1; simp only [geometry_N] at this; omega
  have ⟨ha, hle⟩ := bodyFromE_aligned cfg h.2.1 hN
  have hlt := t.regs.SP.toBitVec.isLt
  have hm : cfg.bodyFromE t.regs.SP.toBitVec.toNat % 2 ^ 64 =
      cfg.bodyFromE t.regs.SP.toBitVec.toNat := Nat.mod_eq_of_lt (by omega)
  rw [Geometry.bodySp, geometry_bodyFromE, BitVec.toNat_ofNat, hm]
  exact ha

/-- **`sp` is aligned** everywhere in a dynamic frame's body: every live block's `sp` is. -/
theorem FrameInvD.sp_aligned (h : FrameInvD cfg e L Out R ra gh t s) : SpAligned s := by
  show s.regs.SP.toBitVec.toNat % 16 = 0
  rw [h.2.2.2.1]
  exact BlocksOk.dynSp_aligned h.bodySp_aligned h.2.2.2.2.1

/-- **A state of `FrameInvD` is within the reservation**: its `sp` is the dynamic area's bottom
`C`, with `B − e ≤ C ≤ B`. -/
theorem FrameInvD.inReserve (h : FrameInvD cfg e L Out R ra gh t s) :
    InReserve cfg e t s := by
  have hC := h.2.2.2.1
  have hCB := dynSp_le_of_ok h.2.2.2.2.1
  have hlo := h.2.2.2.2.2.1
  refine ⟨?_, ?_⟩ <;> rw [hC] <;> omega

/-- The unwind cells hold in every state of `FrameInvD`: they are part of the frame's own
parts. -/
theorem FrameInvD.unwindCells (h : FrameInvD cfg e L Out R ra gh t s) :
    UnwindCells cfg ra t s := by
  have hm := h.2.2.2.2.2.2.2.2.2
  have h1 := sep_true_left (sep_true_left (sep_true_left (sep_true_left (sep_true_left
    (sep_mono (fun _ h => h) (fun _ _ => trivial) hm)))))
  unfold FrameParts at h1
  have h2 := sep_true_left h1
  rw [sep_assoc ((geometry cfg).GpArea t)] at h2
  exact sep_true_right h2

/-- **From the frame to the callee's entry, at the call site's `C`**: `FrameInvD` with the
call's stack arguments at `C` and the rest of the active outgoing area `outRest` gives the
callee's `AAPCS64.Call` (the arguments in its memory frame) with the remaining budget `e − used`
below `C`, and the frame's own
parts, the locals (the live marks included), the live blocks, `outRest` and the rest of memory
as its untouched rest. -/
theorem FrameInvD.callArgs {args : List UInt8} {outRest : Mem 64 → Prop} {ret : Int64}
    {t' : MachineData}
    (hF : FrameInvD cfg e L
      (Args args (dynSp ((geometry cfg).bodySp t.regs.SP.toBitVec) gh.blocks) ⋆ outRest) R ra gh
      t s)
    (hk : Keeps [.X16, .X17, .X30] s t') (hx30 : t'.regs.getXReg .X30 = ret.toUInt64) :
    let g := geometry cfg
    let E := t.regs.SP.toBitVec
    let B := g.bodySp E
    let C := dynSp B gh.blocks
    AAPCS64.Call (e - (B.toNat - C.toNat)) (Eq (args.At t'.regs.SP.toBitVec) ⋆
        (FrameParts cfg ra t ⋆ g.LocalArea E (g.MarkCells E gh.marks ⋆ L) ⋆
          Blocks g.out B gh.blocks ⋆ outRest ⋆ R)) ret t' := by
  intro g E B C
  have hsa := hF.sp_aligned
  obtain ⟨-, -, -, hsp, -, -, -, -, -, hm⟩ := hF
  refine ⟨?_, ?_, ?_⟩
  · show t'.regs.SP.toBitVec.toNat % 16 = 0
    rw [hk.sp]; exact hsa
  · show t'.regs.X30.toBitVec = ret.toBitVec
    rw [show t'.regs.X30 = ret.toUInt64 from hx30]; rfl
  · rw [hk.dmem, hk.sp, hsp]
    have hm' : s.dmem =⋆ FrameParts cfg ra t ⋆ g.LocalArea E (g.MarkCells E gh.marks ⋆ L) ⋆
        Blocks g.out B gh.blocks ⋆ (Eq (args.At C) ⋆ outRest) ⋆
        Reserve (e - (B.toNat - C.toNat)) C ⋆ R :=
      sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => h)
        (fun _ h => Extent.prop h) h) (fun _ h => h) h) (fun _ h => h) hm
    exact sep_of_eq hm' (by ac_rfl)

/-- **From the callee's return to the frame**: a return `u` from the callee entered at `t'` (only
`x16`, `x17`, `x30` and the flags changed from the call site `s`), with `AAPCS64.Ret` (the
arguments' bytes owned) over
the callee's rest, the locals `L'` and the blocks `bs'` (the same `sp`s, `hbs`), is back in
`FrameInvD` with the active outgoing area owned (the arguments' bytes come back owned), the
blocks `bs'` and the rest `R'`: `sp` is `C`, the marks are as they were and still live, `x29`
and the callee-saved registers the frame does not save are kept (`Keeps`,
`AAPCS64.SavedRegs`). -/
theorem FrameInvD.of_retArgs {args : List UInt8} {L' R' : Mem 64 → Prop} {ret : Int64}
    {bs' : List DynBlock} {t' u : MachineData}
    (hlen : args.length ≤ (geometry cfg).out) (hbs : bs'.map (·.sp) = gh.blocks.map (·.sp))
    (hF : FrameInvD cfg e L Out R ra gh t s) (hk : Keeps [.X16, .X17, .X30] s t') :
    let g := geometry cfg
    let E := t.regs.SP.toBitVec
    let B := g.bodySp E
    let C := dynSp B gh.blocks
    AAPCS64.Ret (e - (B.toNat - C.toNat))
      (Owned args.length t'.regs.SP.toBitVec ⋆
        (FrameParts cfg ra t ⋆ g.LocalArea E (g.MarkCells E gh.marks ⋆ L') ⋆ Blocks g.out B bs' ⋆
          Owned (g.out - args.length) (C + .ofNat 64 args.length) ⋆ R')) ret t' u →
    FrameInvD cfg e L' (Owned g.out C) R' ra { gh with blocks := bs' } t u := by
  dsimp only
  intro hret
  obtain ⟨hdyn, hal, hroom, hsp, hok, hlo, hmk, hfp, hcs, -⟩ := hF
  obtain ⟨husp, hsaved, hm⟩ := hret
  have hkr : ∀ r, r ∉ [XReg.X16, .X17, .X30] → t'.regs.getXReg r = s.regs.getXReg r :=
    fun _ hr => hk.xreg hr
  have hout : (geometry cfg).out ≤ 2 ^ 64 := by
    have := t.regs.SP.toBitVec.isLt
    have := cfg.out_le_A_b
    have : cfg.N = cfg.P + cfg.A_b := rfl
    simp only [geometry_N, geometry_out] at hroom ⊢
    omega
  refine ⟨hdyn, hal, hroom, ?_, BlocksOk.congr hbs hok, ?_, ⟨fun mk hm' => ?_, hmk.2⟩, ?_, ?_,
    ?_⟩
  · show u.regs.SP.toBitVec = dynSp _ bs'
    rw [husp, hk.sp, hsp, dynSp_congr hbs]
  · show _ - e ≤ (dynSp _ bs').toNat
    rw [dynSp_congr hbs]; exact hlo
  · show _ ∈ dynBounds _ bs'
    rw [dynBounds_congr hbs]; exact hmk.1 mk hm'
  · intro f hf
    have h29 : t'.regs.getXReg .X29 = s.regs.getXReg .X29 := hkr .X29 (by simp)
    rw [← hfp f hf, hsaved.2.2.2.2.2.2.2.2.2.2]
    exact congrArg UInt64.toBitVec h29
  · intro r hr
    rw [← hcs r hr, ← hkr r.xreg (by cases r <;> simp [CalleeSaved.xreg])]
    obtain ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, -⟩ := hsaved
    cases r
    · exact h19
    · exact h20
    · exact h21
    · exact h22
    · exact h23
    · exact h24
    · exact h25
    · exact h26
    · exact h27
    · exact h28
  · show u.dmem =⋆ _ ⋆ _ ⋆ Blocks _ _ bs' ⋆ Extent _ (dynSp _ bs') _ ⋆
      Reserve (e - (_ - (dynSp _ bs').toNat)) (dynSp _ bs') ⋆ R'
    have ht' : t'.regs.SP.toBitVec = dynSp ((geometry cfg).bodySp t.regs.SP.toBitVec) gh.blocks :=
      by rw [hk.sp]; exact hsp
    rw [ht'] at hm
    rw [dynSp_congr hbs]
    generalize dynSp ((geometry cfg).bodySp t.regs.SP.toBitVec) gh.blocks = C at *
    generalize (geometry cfg).bodySp t.regs.SP.toBitVec = B at *
    generalize (geometry cfg).out = out at *
    have hm2 : u.dmem =⋆ (Owned args.length C ⋆
          Owned (out - args.length) (C + .ofNat 64 args.length)) ⋆
        (FrameParts cfg ra t ⋆
          (geometry cfg).LocalArea t.regs.SP.toBitVec
            ((geometry cfg).MarkCells t.regs.SP.toBitVec gh.marks ⋆ L') ⋆
          Blocks out B bs' ⋆ Reserve (e - (B.toNat - C.toNat)) C ⋆ R') := by
      ecancel
    rw [owned_join rfl (by omega), show args.length + (out - args.length) = out by omega]
      at hm2
    have hm3 : u.dmem =⋆ Extent out C (Owned out C) ⋆
        (FrameParts cfg ra t ⋆
          (geometry cfg).LocalArea t.regs.SP.toBitVec
            ((geometry cfg).MarkCells t.regs.SP.toBitVec gh.marks ⋆ L') ⋆
          Blocks out B bs' ⋆ Reserve (e - (B.toNat - C.toNat)) C ⋆ R') :=
      sep_mono (fun _ h => Extent.of_owned h) (fun _ h => h) hm2
    exact sep_of_eq hm3 (by ac_rfl)

end

/-! ## The body's start -/

/-- **At the body's start the dynamic area is empty**: the prologue's `FrameInv` is `FrameInvD`
with no live block and no live mark, the locals owned and the outgoing area at `B`. -/
theorem FrameInv.toD {c : CheckedFrameConfig} {e : Nat} {R : Mem 64 → Prop} {ra : Int64}
    {t s : MachineData} (hd : c.cfg.dynamic = true) (h : FrameInv c.cfg e R ra t s) :
    FrameInvD c.cfg e
      (Owned ((geometry c.cfg).A_b - (geometry c.cfg).out)
        ((geometry c.cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry c.cfg).out))
      (Owned (geometry c.cfg).out ((geometry c.cfg).bodySp t.regs.SP.toBitVec)) R ra {} t s := by
  obtain ⟨hal, hroom, hsp, hfp, -, hcs, hm⟩ := h
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  obtain ⟨-, hA, -⟩ := dyn_geometry hd hN
  have hAb : (geometry c.cfg).A_b ≤ 2 ^ 64 := by
    have := t.regs.SP.toBitVec.isLt
    have : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
    simp only [geometry_A_b]; omega
  have hout : (geometry c.cfg).out ≤ (geometry c.cfg).A_b := by
    simp only [geometry_out, geometry_A_b]; exact c.cfg.out_le_A_b
  refine ⟨hd, hal, hroom, hsp, trivial, Nat.sub_le _ _, ⟨fun _ h => by simp at h, .nil⟩, hfp, hcs,
    ?_⟩
  show s.dmem =⋆ _ ⋆ _ ⋆ Blocks _ _ [] ⋆ Extent _ (dynSp _ []) _ ⋆
    Reserve (e - (_ - (dynSp _ []).toNat)) (dynSp _ []) ⋆ R
  simp only [dynSp_nil, Nat.sub_self, Nat.sub_zero, show ∀ o B, Blocks o B [] = emp from
    fun _ _ => rfl, sep_emp, Geometry.MarkCells, List.map_nil, sepAll_nil, emp_sep]
  rw [hA] at hm
  generalize (geometry c.cfg).bodySp t.regs.SP.toBitVec = B at *
  have hsplit : ∀ m, (geometry c.cfg).BodyArea t.regs.SP.toBitVec
      (Owned (geometry c.cfg).A_b B) m →
      (Extent (geometry c.cfg).out B (Owned (geometry c.cfg).out B) ⋆
        (geometry c.cfg).LocalArea t.regs.SP.toBitVec
          (Owned ((geometry c.cfg).A_b - (geometry c.cfg).out)
            (B + .ofNat 64 (geometry c.cfg).out))) m := by
    intro m hb
    have ho := hb.1
    have hs := Owned.split (geometry c.cfg).out ((geometry c.cfg).A_b - (geometry c.cfg).out) B
      (by omega)
    rw [show (geometry c.cfg).out + ((geometry c.cfg).A_b - (geometry c.cfg).out) =
      (geometry c.cfg).A_b by omega] at hs
    rw [hA, hs] at ho
    obtain ⟨x, y, hu, hd, hx, hy⟩ := ho
    exact ⟨x, y, hu, hd, ⟨hx, hx⟩, by rw [hA]; exact hy, hy⟩
  have hm' : s.dmem =⋆ FrameParts c.cfg ra t ⋆
      (Extent (geometry c.cfg).out B (Owned (geometry c.cfg).out B) ⋆
        (geometry c.cfg).LocalArea t.regs.SP.toBitVec
          (Owned ((geometry c.cfg).A_b - (geometry c.cfg).out)
            (B + .ofNat 64 (geometry c.cfg).out))) ⋆ Reserve e B ⋆ R :=
    sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => h) hsplit h)
      (fun _ h => h) h) (fun _ h => h) hm
  exact sep_of_eq hm' (by ac_rfl)

/-! ## The exit -/

/-- **`FrameInvD` is `FrameInv` at `B`**: with `sp` set back to the body's `B`, the dynamic area
(the live blocks, the active outgoing area and the remaining budget) is the callees'
reservation and the outgoing area again, and with the locals (the live marks included) the body
area, its contents forgotten. -/
theorem FrameInvD.toFrameInv {c : CheckedFrameConfig} {e : Nat} {L Out R : Mem 64 → Prop}
    {ra : Int64} {gh : DynGhost} {t s : MachineData} (h : FrameInvD c.cfg e L Out R ra gh t s) :
    FrameInv c.cfg e R ra t
      { s with regs := { s.regs with
        SP := .ofBitVec ((geometry c.cfg).bodySp t.regs.SP.toBitVec) } } := by
  obtain ⟨hd, hal, hroom, hsp, hok, hlo, -, hfp, hcs, hm⟩ := h
  have hN : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  obtain ⟨hB, hA, -⟩ := dyn_geometry hd hN
  have hCB := dynSp_le_of_ok hok
  have hlt := t.regs.SP.toBitVec.isLt
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hout : (geometry c.cfg).out ≤ (geometry c.cfg).A_b := by
    simp only [geometry_out, geometry_A_b]; exact c.cfg.out_le_A_b
  have hAN : (geometry c.cfg).A_b ≤ c.cfg.N := by simp only [geometry_A_b]; omega
  have heB : e ≤ ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat := by
    rw [hB]; simp only [geometry_N] at hroom; omega
  refine ⟨hal, hroom, by simp, hfp, fun hr => ?_, fun r hr => by simpa using hcs r hr, ?_⟩
  · rw [geometry_record, c.cfg.dynamic_record hd] at hr; cases hr
  rw [hA]
  have hBo : ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat + (geometry c.cfg).out ≤
      2 ^ 64 := by rw [hB]; omega
  have hLA : ∀ m, (geometry c.cfg).LocalArea t.regs.SP.toBitVec
      ((geometry c.cfg).MarkCells t.regs.SP.toBitVec gh.marks ⋆ L) m →
      Owned ((geometry c.cfg).A_b - (geometry c.cfg).out)
        ((geometry c.cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 (geometry c.cfg).out) m :=
    fun _ h => by
      have := Extent.owned (n := (geometry c.cfg).A_b - (geometry c.cfg).out) h
      rwa [hA] at this
  have hBl : ∀ m, Blocks (geometry c.cfg).out ((geometry c.cfg).bodySp t.regs.SP.toBitVec)
      gh.blocks m → Owned (((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat -
        (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks).toNat)
        (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks +
          .ofNat 64 (geometry c.cfg).out) m :=
    fun _ h => blocks_owned hok h
  generalize dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks = C at *
  generalize (geometry c.cfg).bodySp t.regs.SP.toBitVec = B at *
  generalize hO : (geometry c.cfg).out = out at *
  have hm1 : s.dmem =⋆ FrameParts c.cfg ra t ⋆
      Owned ((geometry c.cfg).A_b - out) (B + .ofNat 64 out) ⋆
      Owned (B.toNat - C.toNat) (C + .ofNat 64 out) ⋆ Owned out C ⋆
      Reserve (e - (B.toNat - C.toNat)) C ⋆ R :=
    sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => sep_mono
      (fun _ h => sep_mono (fun _ h => h) (fun _ h => hLA _ h) h) (fun _ h => hBl _ h) h)
      (fun _ h => Extent.owned h) h) (fun _ h => h) h) (fun _ h => h) hm
  have hm2 : s.dmem =⋆ (Reserve (e - (B.toNat - C.toNat)) C ⋆ Owned out C ⋆
      Owned (B.toNat - C.toNat) (C + .ofNat 64 out)) ⋆
      (FrameParts c.cfg ra t ⋆ Owned ((geometry c.cfg).A_b - out) (B + .ofNat 64 out) ⋆ R) := by
    ecancel
  rw [reserve_regroup (v := B) (by omega) (by omega) (by omega),
    show e - (B.toNat - C.toNat) + (B.toNat - C.toNat) = e by omega] at hm2
  have hm3 : s.dmem =⋆ (Owned out B ⋆ Owned ((geometry c.cfg).A_b - out) (B + .ofNat 64 out)) ⋆
      (FrameParts c.cfg ra t ⋆ Reserve e B ⋆ R) := by
    ecancel
  rw [owned_join rfl (by omega), show out + ((geometry c.cfg).A_b - out) = (geometry c.cfg).A_b
    by omega] at hm3
  have hm4 : s.dmem =⋆ (geometry c.cfg).BodyArea t.regs.SP.toBitVec
      (Owned (geometry c.cfg).A_b B) ⋆ (FrameParts c.cfg ra t ⋆ Reserve e B ⋆ R) :=
    sep_mono (fun _ h => ⟨by rw [hA]; exact h, h⟩) (fun _ h => h) hm3
  exact sep_of_eq hm4 (by ac_rfl)

section

variable {R' : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {post : MachineState → Prop}

/-- **An exit of a dynamic frame** (`atExit_dyn`): from `FrameInvD`, whatever `sp` the dynamic
area left, the epilogue (`add sp, x29, #0`, then the reloads and the pop: `epilogue_dyn`) runs to
its end in `LeaveContract`'s postcondition, as from `FrameInv` at `B` (`leave_of_out`,
`FrameInvD.toFrameInv`): `sp` back at `E`, the callee-saved registers, `x29` and `x30 = ra` as
on entry, the caller's reservation handed back with the rest `R`, only the epilogue's clobbers
changed and memory unchanged. So an exit needs `x29` to be the frame pointer (`atExitD`), not
`sp` to be `B`. -/
theorem atExit_dyn [PACFunction] {c : CheckedFrameConfig} {e : Nat} {L Out R : Mem 64 → Prop}
    {ra : Int64} {gh : DynGhost} {t s : MachineData} (hinv : FrameInvD c.cfg e L Out R ra gh t s)
    (hc : CodeAt p 0 (leave c).prog)
    (h : ∀ s', AfterLeave c.cfg e R ra t s' → SpAligned s' → (leave c).clobbers.Agree s s' →
      memory s' = memory s →
      ARun R' p post ⟨s', p.toExecutable.addrOf (leave c).prog.length⟩) :
    ARun R' p post ⟨s, p.toExecutable.addrOf 0⟩ := by
  have hd := hinv.1
  have hsh := c.cfg.dynamic_shape hd (c.cfg.valid_layoutValid c.valid)
  obtain ⟨-, -, hrecE, hdepth, hfpE, -⟩ :=
    (c.cfg.geometry_spec t.regs.SP.toBitVec.toNat).2.2.2.1 hsh
  simp only [geometry_recordFromE, geometry_storeDepth, geometry_fpToCfa, geometry_P,
    c.cfg.dynamic_fp hd, ↓reduceIte] at hrecE hdepth hfpE
  have hprog : (leave c).prog = stepProg defaultProbeLabel .fromFp ++
      ((geometry c.cfg).reloadProg.prog ++ popProg c.cfg.P) := by
    show (geometry c.cfg).leaveProg = _
    rw [Geometry.leaveProg_eq_snoc _ (by rw [geometry_epilogue, c.cfg.epilogue_dyn hd hsh])]
    rfl
  have hinv₀ := hinv.toFrameInv
  have h29 : s.regs.X29.toBitVec = below t.regs.SP.toBitVec c.cfg.P :=
    hinv.2.2.2.2.2.2.2.1 _ (by rw [geometry_fpToCfa, hfpE])
  rw [hprog] at hc h
  refine fromFp_run (CodeAt.left hc) hinv.sp_aligned fun s₁ hs₁ => ?_
  have hmv : Moved { s with regs := { s.regs with
      SP := .ofBitVec ((geometry c.cfg).bodySp t.regs.SP.toBitVec) } } s.regs.X29.toBitVec s₁ :=
    ⟨hs₁.1, hs₁.2.1, hs₁.2.2.1, hs₁.2.2.2.1, hs₁.2.2.2.2.1, hs₁.2.2.2.2.2.1,
      fun r _ => by simpa using hs₁.2.2.2.2.2.2 r⟩
  refine reloads_pop_run hrecE hdepth hinv₀ hmv h29 (CodeAt.right hc) fun s' hs' => ?_
  obtain ⟨hA, hsa, hag, hmem⟩ := leave_of_out hinv₀ hs'
  have := h s' hA hsa ⟨fun r hr => by simpa using hag.1 r hr,
    fun h => absurd h (by simp [leave, Geometry.leave, Geometry.leaveClobbers]), hag.2.2⟩ hmem
  rw [List.length_append] at this
  exact this

end

/-! ## The registers a body keeps -/

theorem xreg_beq_false {a b : XReg} (h : a ≠ b) : (a == b) = false := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

theorem xregs_contains_false {l : List XReg} {r : XReg} (h : r ∉ l) : l.contains r = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [List.contains_cons, xreg_beq_false h.1, ih h.2, Bool.false_or]

theorem mem_keeps {g : Geometry} {r : XReg} {n : String} (hr : (r, n) ∈ FnPart.rowRegs)
    (hw : r ∉ FnPart.mayWrite g) : (r, n) ∈ FnPart.keeps g := by
  unfold FnPart.keeps
  exact List.mem_filter.mpr ⟨hr, by simp only [xregs_contains_false hw, Bool.not_false]⟩

/-- A dynamic frame's frame pointer is `x29`, `P` below `E`. -/
theorem dyn_fpToCfa {c : CheckedFrameConfig} (hd : c.cfg.dynamic = true) :
    (geometry c.cfg).fpToCfa = some c.cfg.P := by
  have hsh := c.cfg.dynamic_shape hd (c.cfg.valid_layoutValid c.valid)
  obtain ⟨-, -, -, -, hfp, -⟩ := (c.cfg.geometry_spec 0).2.2.2.1 hsh
  rw [hfp, c.cfg.dynamic_fp hd]; rfl

/-- **A dynamic frame's body keeps `x29`**, its frame pointer. -/
theorem x29_not_mayWrite {c : CheckedFrameConfig} (hd : c.cfg.dynamic = true) :
    XReg.X29 ∉ FnPart.mayWrite (geometry c.cfg) := by
  unfold FnPart.mayWrite
  rw [dyn_fpToCfa hd]
  simp only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.mem_append, List.mem_map, not_or]
  refine ⟨fun ⟨p, _, he⟩ => p.1.xreg_ne.2.1 he, ?_⟩
  split <;> simp

/-- **A body keeps every callee-saved register its frame does not save.** -/
theorem calleeSaved_not_mayWrite {g : Geometry} {r : CalleeSaved} (hr : r ∉ g.saved) :
    r.xreg ∉ FnPart.mayWrite g := by
  unfold FnPart.mayWrite
  simp only [List.mem_append, not_or]
  refine ⟨⟨fun h => hr ?_, ?_⟩, ?_⟩
  · have : g.saveSlots.map (·.1.xreg) = g.saved.map CalleeSaved.xreg := by
      simp [Geometry.saved, List.map_map, Function.comp_def]
    rw [this] at h
    exact CalleeSaved.mem_xreg.mp h
  · split <;> simp [r.xreg_ne.2.2]
  · split <;> simp [r.xreg_ne.2.1]

theorem calleeSaved_mem_rowRegs (r : CalleeSaved) : ∃ n, (r.xreg, n) ∈ FnPart.rowRegs := by
  cases r <;> simp [FnPart.rowRegs, CalleeSaved.xreg]

/-! ## The dynamic area's parts -/

/-- The block an allocation from `C` to the new `sp` `T` adds: its extent `[T + out, C + out)`
holds the bytes from the new outgoing area's top to `C` (the block, its padding to the alignment
and to `outPad`) and the previous outgoing area, with its contents `Out`. -/
def dynNewBlock (out : Nat) (C T : BitVec 64) (Out : Mem 64 → Prop) : DynBlock :=
  ⟨T, Owned (C.toNat - T.toNat - out) (T + .ofNat 64 out) ⋆ Out⟩

theorem localArea_eq (g : Geometry) (E : BitVec 64) (L : Mem 64 → Prop) :
    g.LocalArea E L = Extent (g.A_b - g.out) (g.bodyAddr E + .ofNat 64 g.out) L := rfl

section

variable {c : CheckedFrameConfig} {e : Nat} {L Out R : Mem 64 → Prop} {ra : Int64}
  {gh : DynGhost} {t : MachineData}

/-- **The end of an allocation, from its effect** (`FrameInvD.dynAlloc`'s conclusion): from
`FrameInvD` at `s`, a state `u` with only the fragment's clobbers changed, aligned, with `sp` the
target `T` is in `FrameInvD` at `T` with the new block. The part lemmas of
`AArch64Asm.Frame.Proof.DynBody` reach `u` piece by piece (checks, descent, result). -/
theorem FrameInvD.dynAlloc_end {size : DynSize} {dst : XReg} {lbl : String} {la : Nat}
    {f : Fragment} (hf : AArch64Asm.Frame.dynAlloc c.cfg size dst lbl la = .ok f)
    (N : BitVec 64) :
    let g := geometry c.cfg
    let B := g.bodySp t.regs.SP.toBitVec
    let C := dynSp B gh.blocks
    let T := dynTarget C N (max 4 la) c.cfg.outPad
    N.toNat ≤ C.toNat → c.cfg.outPad ≤ (dynBlock C N (max 4 la)).toNat → B.toNat - e ≤ T.toNat →
    ∀ s, FrameInvD c.cfg e L Out R ra gh t s → ∀ u, OnlyChanges f.clobbers s u → SpAligned u →
      u.regs.SP.toBitVec = T →
      FrameInvD c.cfg e L (Owned g.out T) R ra (gh.allocFrom C (dynNewBlock g.out C T Out))
        t u := by
  dsimp only
  intro hN hAO hTe s hF u hk ha' hsp'
  obtain ⟨-, hcl, hdyn, -, hla, h16, h17, -, -, hkeep⟩ := dynAlloc_ok hf
  have hsa := hF.sp_aligned
  obtain ⟨-, hal, hroom, hsp, hok, hlo, hmk, hfp, hcs, hm⟩ := hF
  have hN0 : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  obtain ⟨hB, -, -⟩ := dyn_geometry hdyn hN0
  have hCB := dynSp_le_of_ok hok
  have hlt := t.regs.SP.toBitVec.isLt
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have heB : e ≤ ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat := by
    rw [hB]; simp only [geometry_N] at hroom; omega
  have hOut : (geometry c.cfg).out ≤ c.cfg.outPad := by
    rw [geometry_out]; exact c.cfg.outPad_spec.2.1
  have hBo : ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat + (geometry c.cfg).out <
      2 ^ 64 := by
    have := c.cfg.out_le_A_b
    rw [hB, geometry_out]; omega
  have hT := dynTarget_toNat _ N (max 4 la) c.cfg.outPad hAO
  have hBl := dynBlock_le (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks) N
    (max 4 la) hN
  have hx : ∀ r, r ≠ .X16 → r ≠ .X17 → r ≠ dst → u.regs.getXReg r = s.regs.getXReg r :=
    fun r h1 h2 h3 => hk.xreg_eq (by rw [hcl]; simp [dynClobbers, h1, h2, h3])
  have hfp' : ∀ f, (geometry c.cfg).fpToCfa = some f →
      u.regs.X29.toBitVec = below t.regs.SP.toBitVec f := fun f hf => by
    rw [← hfp f hf]
    exact congrArg UInt64.toBitVec (hx .X29 (by decide) (by decide)
      (hkeep _ (mem_keeps (n := "x29") (by simp [FnPart.rowRegs]) (x29_not_mayWrite hdyn))))
  have hcs' : ∀ r : CalleeSaved, r ∉ (geometry c.cfg).saved →
      u.regs.getXReg r.xreg = t.regs.getXReg r.xreg := fun r hr => by
    obtain ⟨n, hn⟩ := calleeSaved_mem_rowRegs r
    rw [← hcs r hr]
    exact hx _ r.xreg_ne_x16 r.xreg_ne_x17
      (hkeep _ (mem_keeps hn (calleeSaved_not_mayWrite hr)))
  by_cases hTC : dynTarget (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks) N
      (max 4 la) c.cfg.outPad = dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks
  · -- no distance: the ghost is unchanged, the outgoing area at `C` now owned
    have hg : gh.allocFrom (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks)
        (dynNewBlock (geometry c.cfg).out
          (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks)
          (dynTarget (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks) N
            (max 4 la) c.cfg.outPad) Out) = gh := if_pos hTC
    rw [hg]
    refine ⟨hdyn, hal, hroom, hsp'.trans hTC, hok, hlo, hmk, hfp', hcs', ?_⟩
    rw [hk.dmem_eq, hTC]
    generalize FrameParts c.cfg ra t = FP at hm ⊢
    generalize (geometry c.cfg).LocalArea _ _ = LA at hm ⊢
    generalize Blocks _ _ _ = Bl at hm ⊢
    generalize Reserve _ _ = Rs at hm ⊢
    generalize dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks = C at hm ⊢
    have hm1 : s.dmem =⋆ Extent (geometry c.cfg).out C Out ⋆ (FP ⋆ LA ⋆ Bl ⋆ Rs ⋆ R) :=
      sep_of_eq hm (by ac_rfl)
    have hm2 : s.dmem =⋆ Extent (geometry c.cfg).out C (Owned (geometry c.cfg).out C) ⋆
        (FP ⋆ LA ⋆ Bl ⋆ Rs ⋆ R) :=
      sep_mono (fun _ h => Extent.of_owned (Extent.owned h)) (fun _ h => h) hm1
    exact sep_of_eq hm2 (by ac_rfl)
  have hg : gh.allocFrom (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks)
      (dynNewBlock (geometry c.cfg).out
        (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks)
        (dynTarget (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks) N
          (max 4 la) c.cfg.outPad) Out) =
      gh.alloc (dynNewBlock (geometry c.cfg).out
        (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks)
        (dynTarget (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks) N
          (max 4 la) c.cfg.outPad) Out) := if_neg hTC
  rw [hg]
  refine ⟨hdyn, hal, hroom, hsp', ⟨?_, ?_, hok⟩, ?_, ⟨fun mk hmk' => ?_, hmk.2⟩, hfp',
    hcs', ?_⟩
  · show (dynTarget _ N (max 4 la) c.cfg.outPad).toNat % 16 = 0
    rw [← hsp']; exact ha'
  · show (dynTarget _ N (max 4 la) c.cfg.outPad).toNat ≤ _; omega
  · exact hTe
  · exact List.mem_cons_of_mem _ (hmk.1 mk hmk')
  · rw [hk.dmem_eq]
    simp only [DynGhost.alloc, blocks_cons, dynSp_cons, dynNewBlock]
    generalize dynTarget (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks) N
      (max 4 la) c.cfg.outPad = T at *
    generalize dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks = C at *
    generalize ((geometry c.cfg).bodySp t.regs.SP.toBitVec) = B at *
    generalize (geometry c.cfg).out = out at *
    have hTC : T.toNat ≤ C.toNat := by omega
    rw [reserve_split_at hTC (by omega) (by omega)] at hm
    have hs := Owned.split out (C.toNat - T.toNat - out) T (by omega)
    rw [show out + (C.toNat - T.toNat - out) = C.toNat - T.toNat by omega] at hs
    rw [hs] at hm
    have hm1 : s.dmem =⋆ (Owned (C.toNat - T.toNat - out) (T + .ofNat 64 out) ⋆
        Extent out C Out) ⋆ (FrameParts c.cfg ra t ⋆
          (geometry c.cfg).LocalArea t.regs.SP.toBitVec
            ((geometry c.cfg).MarkCells t.regs.SP.toBitVec gh.marks ⋆ L) ⋆
          Blocks out B gh.blocks ⋆ Owned out T ⋆
          Reserve (e - (B.toNat - C.toNat) - (C.toNat - T.toNat)) T ⋆ R) := by
      exact sep_of_eq hm (by ac_rfl)
    have hTo : (T + .ofNat 64 out).toNat = T.toNat + out := toNat_add_ofNat (by omega)
    have hm2 : s.dmem =⋆ Extent (C.toNat - T.toNat) (T + .ofNat 64 out)
        (Owned (C.toNat - T.toNat - out) (T + .ofNat 64 out) ⋆ Out) ⋆ (FrameParts c.cfg ra t ⋆
          (geometry c.cfg).LocalArea t.regs.SP.toBitVec
            ((geometry c.cfg).MarkCells t.regs.SP.toBitVec gh.marks ⋆ L) ⋆
          Blocks out B gh.blocks ⋆ Extent out T (Owned out T) ⋆
          Reserve (e - (B.toNat - T.toNat)) T ⋆ R) := by
      refine sep_mono (fun _ h => ?_) (fun _ h => ?_) hm1
      · have := Extent.grow (add_ofNat_eq (by rw [hTo]; omega)) (by omega) h
        rwa [show C.toNat - T.toNat - out + out = C.toNat - T.toNat by omega] at this
      · rw [show e - (B.toNat - C.toNat) - (C.toNat - T.toNat) = e - (B.toNat - T.toNat) by
          omega] at h
        exact sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => h)
          (fun _ h => Extent.of_owned h) h) (fun _ h => h) h) (fun _ h => h) h
    exact sep_of_eq hm2 (by ac_rfl)


/-- **`Frame.dynAlloc` keeps the body's invariant** (`FrameInvD.dynAlloc`): from `FrameInvD`
with `sp` at `C` and the size `N` in the size register, provided the allocation does not trap
(`N ≤ C` and `O ≤ D`, `D = dynBlock C N k` the block and `O = outPad`: `dynAlloc_trap`) and its
new `sp` `T = D − O` is within the callees' reservation (`B − e ≤ T`), the fragment ends in
`FrameInvD` at `T`, with the new block `dynNewBlock out C T Out` the most recent, the outgoing
area at `T` owned, `dst` holding `D` (`T + O = D`, `D + N ≤ C`), and only the fragment's
clobbers changed: `x29` and the callee-saved registers the frame does not save are kept, since
`dst` is none of them (`dynAlloc_ok`). -/
theorem FrameInvD.dynAlloc [PACFunction] {size : DynSize} {dst : XReg} {lbl : String} {la : Nat}
    {f : Fragment} (hf : AArch64Asm.Frame.dynAlloc c.cfg size dst lbl la = .ok f)
    [WellFormedLayout f.prog] (N : BitVec 64) :
    let g := geometry c.cfg
    let B := g.bodySp t.regs.SP.toBitVec
    let C := dynSp B gh.blocks
    let T := dynTarget C N (max 4 la) c.cfg.outPad
    N.toNat ≤ C.toNat → c.cfg.outPad ≤ (dynBlock C N (max 4 la)).toNat → B.toNat - e ≤ T.toNat →
    Kraken.FragmentSpec (alignedStep SymbolResolver.empty) f.prog
      (fun s => FrameInvD c.cfg e L Out R ra gh t s ∧ size.value s.regs = N)
      (fun s s' => FrameInvD c.cfg e L (Owned g.out T) R ra
          (gh.allocFrom C (dynNewBlock g.out C T Out))
          t s' ∧ OnlyChanges f.clobbers s s' ∧
        (s'.regs.getXReg dst).toBitVec = dynBlock C N (max 4 la)) := by
  dsimp only
  intro hN hAO hTe s ⟨hF, hNv⟩
  have hF0 := hF
  obtain ⟨-, -, hdyn, -⟩ := dynAlloc_ok hf
  have hsa := hF.sp_aligned
  obtain ⟨-, -, hroom, hsp, hok, hlo, -, -, -, hm⟩ := hF
  have hN0 : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  obtain ⟨hB, -, -⟩ := dyn_geometry hdyn hN0
  have hCB := dynSp_le_of_ok hok
  have hlt := t.regs.SP.toBitVec.isLt
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have heB : e ≤ ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat := by
    rw [hB]; simp only [geometry_N] at hroom; omega
  have hT := dynTarget_toNat _ N (max 4 la) c.cfg.outPad hAO
  have hBl := dynBlock_le (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks) N
    (max 4 la) hN
  obtain ⟨F, hm'⟩ : ∃ F, s.dmem =⋆ Reserve (e - (((geometry c.cfg).bodySp
      t.regs.SP.toBitVec).toNat - (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec)
        gh.blocks).toNat)) (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks) ⋆ F :=
    ⟨_, by rw [sep_comm _ (Reserve _ _), sep_assoc] at hm; exact hm⟩
  refine eventually_weaken _ _ _ _ ?_ (dynAlloc_spec hf _ N _ _ hN hAO (by omega) (by omega) s
    ⟨hsa, hsp, hNv, hm'⟩)
  rintro st ⟨hpc, hk, ha', hsp', hdst⟩
  exact ⟨hpc, FrameInvD.dynAlloc_end hf N hN hAO hTe s hF0 st.data hk ha' hsp', hk, hdst⟩

/-- **`Frame.alloca` keeps the body's invariant**: it is `Frame.dynAlloc` (`alloca_ok`). -/
theorem FrameInvD.alloca [PACFunction] {size : DynSize} {dst : XReg} {lbl : String} {la : Nat}
    {f : Fragment} (hf : AArch64Asm.Frame.alloca c.cfg size dst lbl la = .ok f)
    [WellFormedLayout f.prog] (N : BitVec 64) :
    let g := geometry c.cfg
    let B := g.bodySp t.regs.SP.toBitVec
    let C := dynSp B gh.blocks
    let T := dynTarget C N (max 4 la) c.cfg.outPad
    N.toNat ≤ C.toNat → c.cfg.outPad ≤ (dynBlock C N (max 4 la)).toNat → B.toNat - e ≤ T.toNat →
    Kraken.FragmentSpec (alignedStep SymbolResolver.empty) f.prog
      (fun s => FrameInvD c.cfg e L Out R ra gh t s ∧ size.value s.regs = N)
      (fun s s' => FrameInvD c.cfg e L (Owned g.out T) R ra
          (gh.allocFrom C (dynNewBlock g.out C T Out))
          t s' ∧ OnlyChanges f.clobbers s s' ∧
        (s'.regs.getXReg dst).toBitVec = dynBlock C N (max 4 la)) :=
  FrameInvD.dynAlloc (alloca_ok hf).2 N

/-- **A mark slot is in the locals**: a dynamic frame's slot `i` that `checkMarkSlot` accepts is
8 bytes at least, above the outgoing area and within the body area. -/
theorem markSlot_geom {c : CheckedFrameConfig} {i : Nat} {u : Unit}
    (h : checkMarkSlot c.cfg i = .ok u) :
    c.cfg.dynamic = true ∧ (geometry c.cfg).out ≤ (geometry c.cfg).slotOff i ∧
      (geometry c.cfg).slotOff i + 8 ≤ (geometry c.cfg).A_b := by
  obtain ⟨hd, -, -, hi, h8, hp⟩ := checkMarkSlot_ok h
  have h1 := c.cfg.slot_ge_out hi hp
  have h2 := c.cfg.slot_within hi
  simp only [geometry_out, geometry_slotOff, geometry_A_b]
  exact ⟨hd, h1, by omega⟩

/-- The mark slot's address from the locals' start. -/
theorem markAddr_local (g : Geometry) (E : BitVec 64) {i : Nat} (h : g.out ≤ g.slotOff i) :
    g.bodyAddr E + .ofNat 64 g.out + .ofNat 64 (g.slotOff i - g.out) = g.markAddr E i := by
  rw [add_ofNat_add, show g.out + (g.slotOff i - g.out) = g.slotOff i by omega]; rfl

/-- **`Frame.mark` keeps the body's invariant** (`FrameInvD.mark`): from `FrameInvD` with mark
slot `i` owned in the locals, the fragment ends in `FrameInvD` with the slot holding the current
`sp` (`C`, a live mark: `DynGhost.mark`), `sp` unchanged, and only `x16`, `x17` and the slot
changed. -/
theorem FrameInvD.mark [PACFunction] {i : Nat} {f : Fragment}
    (hf : AArch64Asm.Frame.mark c.cfg i = .ok f) [WellFormedLayout f.prog] :
    Kraken.FragmentSpec (alignedStep SymbolResolver.empty) f.prog
      (fun s => FrameInvD c.cfg e (Owned 8 ((geometry c.cfg).markAddr t.regs.SP.toBitVec i) ⋆ L)
        Out R ra gh t s)
      (fun s s' => FrameInvD c.cfg e L Out R ra (gh.mark i s.regs.SP) t s' ∧
        markClobbers.Agree s s' ∧ s'.unknownMem = s.unknownMem) := by
  obtain ⟨hprog, -, hck⟩ := mark_ok hf
  obtain ⟨hdyn, hge, hwi⟩ := markSlot_geom hck
  have hc : CodeAt f.prog 0 (markProg ((geometry c.cfg).markFromFp i)) := hprog ▸ CodeAt.refl _
  refine fragmentSpec_of_run fun s hF => ?_
  have hsa := hF.sp_aligned
  obtain ⟨-, hal, hroom, hsp, hok, hlo, hmk, hfp, hcs, hm⟩ := hF
  have hN0 : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hlt := t.regs.SP.toBitVec.isLt
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hAb : (geometry c.cfg).A_b - (geometry c.cfg).out ≤ 2 ^ 64 := by
    simp only [geometry_A_b]; omega
  have hAx : (s.regs.getXReg .X29).toBitVec - .ofNat 64 ((geometry c.cfg).markFromFp i) =
      (geometry c.cfg).markAddr t.regs.SP.toBitVec i := by
    show s.regs.X29.toBitVec - _ = _
    rw [hfp _ (dyn_fpToCfa hdyn)]
    exact markFromFp_addr hdyn hN0 (by simp only [geometry_slotOff, geometry_A_b] at hwi; omega)
  rw [localArea_eq, sep_comm_l] at hm
  generalize hA : (geometry c.cfg).markAddr t.regs.SP.toBitVec i = A at *
  have hlA := markAddr_local (geometry c.cfg) t.regs.SP.toBitVec hge
  rw [hA] at hlA
  have hm1 : s.dmem =⋆ Extent ((geometry c.cfg).A_b - (geometry c.cfg).out)
      ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec + .ofNat 64 (geometry c.cfg).out)
      (Owned 8 A ⋆ ((geometry c.cfg).MarkCells t.regs.SP.toBitVec gh.marks ⋆ L)) ⋆
      (FrameParts c.cfg ra t ⋆
        Blocks (geometry c.cfg).out ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks ⋆
        Extent (geometry c.cfg).out
          (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks) Out ⋆
        Reserve (e - (((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat -
          (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks).toNat))
          (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks) ⋆ R) :=
    sep_of_eq hm (by ac_rfl)
  have hm2 := Extent.pick_frame hlA (by omega) hAb hm1
  refine mark_run hc hsa hAx hm2 fun s' hag hu ha' _ hm3 => .done _ ⟨?_, ?_, hag, hu⟩
  · show f.prog.toExecutable.addrOf _ = f.prog.toExecutable.addrOf f.prog.length
    have hl : f.prog.length = (markProg ((geometry c.cfg).markFromFp i)).length := by
      rw [hprog]
    rw [hl, Nat.zero_add]
  have hsp' : s'.regs.SP = s.regs.SP := hag.2.1 rfl
  have hx : ∀ r, r ≠ .X16 → r ≠ .X17 → s'.regs.getXReg r = s.regs.getXReg r :=
    fun r h1 h2 => hag.1 r (by simp [markClobbers, h1, h2])
  refine ⟨hdyn, hal, hroom, by rw [hsp']; exact hsp, hok, hlo, ⟨fun mk hmk' => ?_, ?_⟩,
    fun f hf => ?_, fun r hr => ?_, ?_⟩
  · rcases List.mem_cons.mp hmk' with rfl | hmk'
    · show s.regs.SP.toBitVec ∈ _
      rw [hsp]; exact dynSp_mem_bounds _ _
    · exact hmk.1 mk hmk'
  · -- the new mark, `sp`, is at or below every live one
    refine List.pairwise_cons.mpr ⟨fun mk hmk' => ?_, hmk.2⟩
    show s.regs.SP.toBitVec.toNat ≤ _
    rw [hsp]; exact bounds_ge hok (hmk.1 mk hmk')
  · rw [← hfp f hf]; exact congrArg UInt64.toBitVec (hx .X29 (by decide) (by decide))
  · rw [← hcs r hr]; exact hx _ r.xreg_ne_x16 r.xreg_ne_x17
  · have hm4 := Extent.place_frame hlA (by omega) hAb hm3
    simp only [DynGhost.mark, Geometry.MarkCells, List.map_cons, sepAll_cons, localArea_eq]
      at hm4 ⊢
    rw [hA, sep_assoc (Cell _ _)]
    exact sep_of_eq hm4 (by ac_rfl)

/-- **`Frame.release` keeps the body's invariant** (`FrameInvD.release`): from `FrameInvD`
with the `k`-th most recent live mark `(i, v)`, the release does not trap (a live mark is at or
above `sp`, `bounds_ge`) and ends in `FrameInvD` with `sp = v` (`dynSp_dropWhile`): the blocks
below `v` freed, their extents, the active outgoing area and the remaining budget merged into
the budget below `v` and the outgoing area at `v` (owned); the released mark and the `k`
younger ones no longer live, their cells back in the locals (`DynGhost.release`,
`DynGhost.freed`), even those that saved `v`; and only `x16`, `x17`, `sp` and NZCV changed,
memory unchanged. -/
theorem FrameInvD.release [PACFunction] {i k : Nat} {lbl : String} {f : Fragment}
    (hf : AArch64Asm.Frame.release c.cfg i lbl = .ok f) [WellFormedLayout f.prog] {v : UInt64}
    (hv : gh.marks[k]? = some (i, v)) :
    Kraken.FragmentSpec (alignedStep SymbolResolver.empty) f.prog
      (fun s => FrameInvD c.cfg e L Out R ra gh t s)
      (fun s s' => FrameInvD c.cfg e
          ((geometry c.cfg).MarkCells t.regs.SP.toBitVec (gh.freed k) ⋆ L)
          (Owned (geometry c.cfg).out v.toBitVec) R ra (gh.release k v.toBitVec) t s' ∧
        OnlyChanges releaseClobbers s s' ∧ s'.regs.SP = v) := by
  have hvm : (i, v) ∈ gh.marks := List.mem_of_getElem? hv
  obtain ⟨hprog, -, hck⟩ := release_ok hf
  obtain ⟨hdyn, hge, hwi⟩ := markSlot_geom hck
  have hc : CodeAt f.prog 0 (releaseProg ((geometry c.cfg).markFromFp i) lbl) :=
    hprog ▸ CodeAt.refl _
  refine fragmentSpec_of_run fun s hF => ?_
  have hsa := hF.sp_aligned
  have hBal := hF.bodySp_aligned
  obtain ⟨-, hal, hroom, hsp, hok, hlo, hmk, hfp, hcs, hm⟩ := hF
  have hN0 : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  obtain ⟨hB, -, -⟩ := dyn_geometry hdyn hN0
  have hlt := t.regs.SP.toBitVec.isLt
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hvb : v.toBitVec ∈ dynBounds ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks :=
    hmk.1 _ hvm
  have hCV := bounds_ge hok hvb
  have hVB := bounds_le hok hvb
  have hV16 := bounds_aligned hBal hok hvb
  have heB : e ≤ ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat := by
    rw [hB]; simp only [geometry_N] at hroom; omega
  have hBo : ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat + (geometry c.cfg).out <
      2 ^ 64 := by
    have := c.cfg.out_le_A_b
    rw [hB, geometry_out]; omega
  have hAx : (s.regs.getXReg .X29).toBitVec - .ofNat 64 ((geometry c.cfg).markFromFp i) =
      (geometry c.cfg).markAddr t.regs.SP.toBitVec i := by
    show s.regs.X29.toBitVec - _ = _
    rw [hfp _ (dyn_fpToCfa hdyn)]
    exact markFromFp_addr hdyn hN0 (by simp only [geometry_slotOff, geometry_A_b] at hwi; omega)
  -- the mark's cell, read by the release
  have hcell : s.dmem =⋆ Cell v ((geometry c.cfg).markAddr t.regs.SP.toBitVec i) ⋆
      fun _ => True := by
    have h1 : s.dmem =⋆ (geometry c.cfg).LocalArea t.regs.SP.toBitVec
        ((geometry c.cfg).MarkCells t.regs.SP.toBitVec gh.marks ⋆ L) ⋆
        (FrameParts c.cfg ra t ⋆
          Blocks (geometry c.cfg).out ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks ⋆
          Extent (geometry c.cfg).out
            (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks) Out ⋆
          Reserve (e - (((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat -
            (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks).toNat))
            (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks) ⋆ R) :=
      sep_of_eq hm (by ac_rfl)
    have h2 := sep_mono (fun _ h => sep_mono (fun _ h =>
      sepAll_pick (f := fun mk => Cell mk.2 ((geometry c.cfg).markAddr t.regs.SP.toBitVec mk.1))
        hvm h) (fun _ h => h) (Extent.prop h)) (fun _ _ => (trivial : True)) h1
    rw [sep_assoc, sep_assoc] at h2
    exact sep_mono (fun _ h => h) (fun _ _ => trivial) h2
  refine release_run hc hsa hAx hcell (fun _ => hV16) (fun _ s' hk ha' hsp' => .done _ ⟨?_, ?_,
    hk, hsp'⟩) (fun hlt => absurd hlt (by rw [hsp]; omega))
  · show f.prog.toExecutable.addrOf _ = f.prog.toExecutable.addrOf f.prog.length
    have hl : f.prog.length = (releaseProg ((geometry c.cfg).markFromFp i) lbl).length := by
      rw [hprog]
    rw [hl, Nat.zero_add]
  have hx : ∀ r, r ≠ .X16 → r ≠ .X17 → s'.regs.getXReg r = s.regs.getXReg r :=
    fun r h1 h2 => hk.xreg_eq (by simp [releaseClobbers, h1, h2])
  have hdrop := dynSp_dropWhile hok hvb
  refine ⟨hdyn, hal, hroom, ?_, BlocksOk.dropWhile _ hok, ?_, hmk.release hv, fun f hf => ?_,
    fun r hr => ?_, ?_⟩
  · show s'.regs.SP.toBitVec = dynSp _ (List.dropWhile _ gh.blocks)
    rw [hdrop, hsp']
  · show _ - e ≤ (dynSp _ (List.dropWhile _ gh.blocks)).toNat
    rw [hdrop]; omega
  · rw [← hfp f hf]; exact congrArg UInt64.toBitVec (hx .X29 (by decide) (by decide))
  · rw [← hcs r hr]; exact hx _ r.xreg_ne_x16 r.xreg_ne_x17
  · rw [hk.dmem_eq]
    have hpart : (geometry c.cfg).MarkCells t.regs.SP.toBitVec gh.marks =
        (geometry c.cfg).MarkCells t.regs.SP.toBitVec (gh.release k v.toBitVec).marks ⋆
          (geometry c.cfg).MarkCells t.regs.SP.toBitVec (gh.freed k) :=
      sepAll_drop_take _ _ _
    rw [hpart, sep_assoc ((geometry c.cfg).MarkCells _ _)] at hm
    have hBl : ∀ m, Blocks (geometry c.cfg).out ((geometry c.cfg).bodySp t.regs.SP.toBitVec)
        gh.blocks m → (Owned (v.toBitVec.toNat -
          (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks).toNat)
          (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks +
            .ofNat 64 (geometry c.cfg).out) ⋆
          Blocks (geometry c.cfg).out ((geometry c.cfg).bodySp t.regs.SP.toBitVec)
            (gh.release k v.toBitVec).blocks) m := by
      intro m h
      have hsplit := List.takeWhile_append_dropWhile
        (p := fun b : DynBlock => decide (b.sp.toNat < v.toBitVec.toNat)) (l := gh.blocks)
      have := blocks_prefix (out := (geometry c.cfg).out) _ _ (by rw [hsplit]; exact hok)
        (by rw [hsplit]; exact h)
      rw [hsplit, hdrop] at this
      exact this
    show s.dmem =⋆ _ ⋆ _ ⋆ _ ⋆ Extent _ (dynSp _ (gh.release k v.toBitVec).blocks) _ ⋆
      Reserve (e - (_ - (dynSp _ (gh.release k v.toBitVec).blocks).toNat))
        (dynSp _ (gh.release k v.toBitVec).blocks) ⋆ R
    rw [show dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) (gh.release k v.toBitVec).blocks =
      v.toBitVec from hdrop]
    generalize (geometry c.cfg).LocalArea t.regs.SP.toBitVec _ = LA at *
    generalize Blocks (geometry c.cfg).out ((geometry c.cfg).bodySp t.regs.SP.toBitVec)
      (gh.release k v.toBitVec).blocks = Bs at *
    generalize dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks = C at *
    generalize ((geometry c.cfg).bodySp t.regs.SP.toBitVec) = B at *
    generalize (geometry c.cfg).out = out at *
    have hm1 : s.dmem =⋆ (Reserve (e - (B.toNat - C.toNat)) C ⋆ Owned out C ⋆
        Owned (v.toBitVec.toNat - C.toNat) (C + .ofNat 64 out)) ⋆
        (FrameParts c.cfg ra t ⋆ LA ⋆ Bs ⋆ R) := by
      have : s.dmem =⋆ FrameParts c.cfg ra t ⋆ LA ⋆
          (Owned (v.toBitVec.toNat - C.toNat) (C + .ofNat 64 out) ⋆ Bs) ⋆ Owned out C ⋆
          Reserve (e - (B.toNat - C.toNat)) C ⋆ R :=
        sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => sep_mono
          (fun _ h => h) (fun _ h => hBl _ h) h) (fun _ h => Extent.owned h) h) (fun _ h => h) h)
          (fun _ h => h) hm
      exact sep_of_eq this (by ac_rfl)
    rw [reserve_regroup (v := v.toBitVec) (by omega) (by omega) (by omega),
      show e - (B.toNat - C.toNat) + (v.toBitVec.toNat - C.toNat) =
        e - (B.toNat - v.toBitVec.toNat) by omega] at hm1
    have hm2 : s.dmem =⋆ (Reserve (e - (B.toNat - v.toBitVec.toNat)) v.toBitVec ⋆
        Extent out v.toBitVec (Owned out v.toBitVec)) ⋆ (FrameParts c.cfg ra t ⋆ LA ⋆ Bs ⋆ R) :=
      sep_mono (fun _ h => sep_mono (fun _ h => h) (fun _ h => Extent.of_owned h) h)
        (fun _ h => h) hm1
    exact sep_of_eq hm2 (by ac_rfl)

end

/-! ## Addressing the static frame from a dynamic body

A dynamic body moves `sp`, so the static frame's cells are addressed from `x29`: the mark slots
(`markFromFp_addr`), the local slots (`Geometry.slotAddr`, so also a `va_list` in one), and
`va_start`'s save-area and CFA operands (`Geometry.gpAddr`, `cfaAddr`, from `x29` whenever there
is a frame pointer). The outgoing-argument slots stay relative to the current `sp`, the active
outgoing area's bottom. (The stack protector's canary is addressed from `sp`; `FrameConfig.check`
refuses a protector with a dynamic area.) -/

section

variable {c : CheckedFrameConfig} {e : Nat} {L Out R : Mem 64 → Prop} {ra : Int64}
  {gh : DynGhost} {t s : MachineData}

/-- `x29`, as `regsOf` reads it, in a dynamic body: `E − P`. -/
theorem FrameInvD.x29_value (h : FrameInvD c.cfg e L Out R ra gh t s) :
    ((s.regs.getXReg .X29).toNat : Int) = (t.regs.SP.toBitVec.toNat : Int) - c.cfg.P := by
  obtain ⟨hdyn, -, hroom, -, -, -, -, hfp, -⟩ := h
  have hN0 : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hx := hfp _ (dyn_fpToCfa hdyn)
  exact toNat_below (f := c.cfg.P) (by rw [← geometry_P]; exact hx) (by omega)

/-- **A local slot, from a dynamic body**: slot `i` that is not an outgoing-argument slot is
addressed from `x29` (`Geometry.slotAddr`), and the address is the slot's place in the body
area, where `FrameInvD` has it (`Geometry.markAddr`), whatever `sp` the dynamic area left. -/
theorem FrameInvD.slotAddr_local (h : FrameInvD c.cfg e L Out R ra gh t s) {i : Nat}
    (hi : i < c.cfg.slots.length)
    (hp : (VerifiedAsm.Frame.slotAt c.cfg.slots i).purpose ≠ .outgoingArgs) :
    ((geometry c.cfg).slotAddr i).value (regsOf s) =
      some (((geometry c.cfg).markAddr t.regs.SP.toBitVec i).toNat : Int) := by
  have hx := h.x29_value
  obtain ⟨hdyn, -, hroom, -⟩ := h
  have hN0 : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  obtain ⟨hB, hA, -⟩ := dyn_geometry hdyn hN0
  have hNd : c.cfg.N = c.cfg.P + c.cfg.A_b := rfl
  have hlt := t.regs.SP.toBitVec.isLt
  have hw := c.cfg.slot_within hi
  have hm : ((geometry c.cfg).markAddr t.regs.SP.toBitVec i).toNat =
      t.regs.SP.toBitVec.toNat - c.cfg.N + c.cfg.slotOff i := by
    rw [Geometry.markAddr, hA, toNat_add_ofNat (by rw [hB, geometry_slotOff]; omega), hB,
      geometry_slotOff]
  have hd : (geometry c.cfg).dynamic = true := by rw [geometry_dynamic]; exact hdyn
  have ho : (geometry c.cfg).slotOut i = false := by
    rw [geometry_slotOut]; exact beq_false_of_ne hp
  simp only [Geometry.slotAddr, hd, ho, Bool.not_false, Bool.and_self, ↓reduceIte,
    Varargs.Addr.value, regsOf, Option.map_some, hm, geometry_A_b, geometry_slotOff]
  congr 1
  omega

/-- **An outgoing-argument slot, from a dynamic body**: an outgoing-argument slot `i` (by its
purpose, even one of no bytes) is addressed from the current `sp` (`C`), in the active outgoing
area, where a call reads its stack arguments. -/
theorem FrameInvD.slotAddr_out (h : FrameInvD c.cfg e L Out R ra gh t s) {i : Nat}
    (hp : (VerifiedAsm.Frame.slotAt c.cfg.slots i).purpose = .outgoingArgs) :
    ((geometry c.cfg).slotAddr i).value (regsOf s) =
      some ((s.regs.SP.toNat + (geometry c.cfg).slotOff i : Nat) : Int) := by
  obtain ⟨hdyn, -⟩ := h
  have hsh := c.cfg.dynamic_shape hdyn (c.cfg.valid_layoutValid c.valid)
  have hbb : (geometry c.cfg).bodyBase = 0 := by
    simp [geometry_bodyBase, FrameConfig.bodyBase, hsh]
  have ho : (geometry c.cfg).slotOut i = true := by rw [geometry_slotOut, hp]; rfl
  simp only [Geometry.slotAddr, ho, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, Varargs.Addr.value, regsOf, Option.map_some, hbb, Nat.zero_add]
  rw [Int.natCast_add]

/-- **A dynamic frame's `va_start` operands, in the body**: for a frame's `VaStart`, in every
state of a dynamic body (`FrameInvD`, whatever `sp` the dynamic area left), the CFA operand
evaluates to `E` and the save-area operand to `E − G` (`FrameInvS.vaStart_operands`' dynamic
form): both are addressed from `x29`. -/
theorem FrameInvD.vaStart_operands (h : FrameInvD c.cfg e L Out R ra gh t s)
    (v : VaStart (geometry c.cfg)) :
    v.ops.cfa.value (regsOf s) = some (t.regs.SP.toBitVec.toNat : Int) ∧
      v.ops.save.value (regsOf s) =
        some ((t.regs.SP.toBitVec.toNat : Int) - v.start.gpSize) := by
  have hx := h.x29_value
  obtain ⟨hdyn, -, hroom, -⟩ := h
  have hN0 : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  obtain ⟨-, -, hf⟩ := dyn_geometry hdyn hN0
  have hcfa : (geometry c.cfg).cfaAddr.value (regsOf s) =
      some (t.regs.SP.toBitVec.toNat : Int) := by
    simp only [Geometry.cfaAddr, hf, Varargs.Addr.value, regsOf, Option.map_some, hx]
    congr 1; omega
  have hs := v.start_eq
  rw [geometry_start] at hs
  have hG : (geometry c.cfg).gpFromE = v.start.gpSize := by simp [FrameConfig.G, hs]
  refine ⟨by rw [v.cfa_eq]; exact hcfa, ?_⟩
  rw [v.save_eq, Geometry.gpAddr, Varargs.value_offset, hcfa, hG]
  simp only [Option.map_some]
  congr 1

end

/-! ## Composing the dynamic area's parts

The dynamic parts compose by `FragmentSpec.seq`: each is label-closed (`markProg_closed`,
`releaseProg_closed`, `dynAlloc_closed`), and `FrameInvD`'s locals weaken (`FrameInvD.mono_locals`).
A scope, `mark i`, an allocation and `release i` (`FrameInvD.scope`), ends in the ghost it began
with, slot `i`'s cell back in the locals as owned bytes: so scopes repeat (`FrameInvD.twoScopes`),
each marking afresh. -/

theorem flatMap_usedLabels_safe {p : Kraken.AArch64.Program} (h : p.all frameSafe = true) :
    p.flatMap Directive.usedLabels = [] :=
  List.flatMap_eq_nil_iff.mpr fun d hd => by
    have := List.all_eq_true.mp h d hd
    simp only [frameSafe, Bool.and_eq_true, List.isEmpty_iff] at this
    exact this.1.1

theorem fpBelowX17_safe (m : Nat) : (fpBelowX17 m).all frameSafe = true := by
  simp only [fpBelowX17, List.all_append, movInto_safe, Bool.true_and]; rfl

theorem markProg_safe (m : Nat) : (markProg m).all frameSafe = true := by
  simp only [markProg, storeMark, List.all_cons, frameSafe_addImm, Bool.true_and]
  split
  · rfl
  · simp only [List.all_append, fpBelowX17_safe, Bool.true_and]; rfl

theorem loadMark_safe (m : Nat) : (loadMark m).all frameSafe = true := by
  simp only [loadMark]
  split
  · rfl
  · simp only [List.all_append, fpBelowX17_safe, Bool.true_and]; rfl

theorem markProg_closed (m : Nat) : LabelClosed (markProg m) := closed_of_safe (markProg_safe m)

theorem mem_labels_append_left {p q : Kraken.AArch64.Program} {x : Kraken.Label}
    (h : x ∈ Kraken.Program.labels p) : x ∈ Kraken.Program.labels (p ++ q) := by
  rw [Kraken.Program.labels, List.filterMap_append]; exact List.mem_append_left _ h

theorem mem_labels_append_right {p q : Kraken.AArch64.Program} {x : Kraken.Label}
    (h : x ∈ Kraken.Program.labels q) : x ∈ Kraken.Program.labels (p ++ q) := by
  rw [Kraken.Program.labels, List.filterMap_append]; exact List.mem_append_right _ h

theorem releaseProg_closed (m : Nat) (lbl : String) : LabelClosed (releaseProg m lbl) := by
  intro l hl
  rw [releaseProg, List.flatMap_append, flatMap_usedLabels_safe (loadMark_safe m)] at hl
  have hl' : l ∈ [relOk lbl] := hl
  rw [List.mem_singleton] at hl'
  subst hl'
  exact mem_labels_append_right (List.mem_singleton_self _ : relOk lbl ∈ [relOk lbl])

theorem prep_safe (size : DynSize) : size.prep.all frameSafe = true := by
  cases size
  · rfl
  · exact movInto_safe _ _

theorem subsOut_safe (O : Nat) : (subsOut O).all frameSafe = true := by
  simp only [subsOut]
  split
  · rfl
  · simp only [List.all_append, movInto_safe, Bool.true_and]; rfl

theorem dynResult_safe (O : Nat) (dst : XReg) : (dynResult O dst).all frameSafe = true := by
  simp only [dynResult]
  split
  · rfl
  · simp only [List.all_append, movInto_safe, Bool.true_and]; rfl

theorem dynAlloc_closed {cfg : FrameConfig} {size : DynSize} {dst : XReg} {lbl : String}
    {la : Nat} {f : Fragment} (h : dynAlloc cfg size dst lbl la = .ok f) : LabelClosed f.prog := by
  rw [(dynAlloc_ok h).1]
  intro l hl
  simp only [dynAllocProg, dynCheck, List.flatMap_append, List.append_assoc,
    flatMap_usedLabels_safe (prep_safe size), flatMap_usedLabels_safe (subsOut_safe _),
    flatMap_usedLabels_safe (dynResult_safe _ _), List.nil_append, List.append_nil] at hl
  have hl' : l ∈ [dynTrap lbl, dynOk lbl, dynRest lbl, dynLoopLabel lbl, dynDone lbl] := hl
  have hc : ∀ x ∈ [dynTrap lbl, dynOk lbl],
      x ∈ Kraken.Program.labels (dynCheck size (max 4 la) cfg.outPad lbl) := fun x hx => by
    unfold dynCheck; exact mem_labels_append_right hx
  have hd : ∀ x ∈ [dynLoopLabel lbl, dynRest lbl, dynDone lbl],
      x ∈ Kraken.Program.labels (dynDescent lbl) := fun _ hx => hx
  unfold dynAllocProg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
  rcases hl' with rfl | rfl | rfl | rfl | rfl
  · exact mem_labels_append_left (mem_labels_append_left (hc _ (by simp)))
  · exact mem_labels_append_left (mem_labels_append_left (hc _ (by simp)))
  · exact mem_labels_append_left (mem_labels_append_right (hd _ (by simp)))
  · exact mem_labels_append_left (mem_labels_append_right (hd _ (by simp)))
  · exact mem_labels_append_left (mem_labels_append_right (hd _ (by simp)))

/-- **The locals weaken**: `FrameInvD` with locals `L` is `FrameInvD` with any weaker `L'` (the
locals' footprint is fixed by `LocalArea`, whatever their contents). -/
theorem FrameInvD.mono_locals {cfg : FrameConfig} {e : Nat} {L L' Out R : Mem 64 → Prop}
    {ra : Int64} {gh : DynGhost} {t s : MachineData} (h : FrameInvD cfg e L Out R ra gh t s)
    (hL : ∀ m, L m → L' m) : FrameInvD cfg e L' Out R ra gh t s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hm⟩ := h
  have hla : ∀ m, (geometry cfg).LocalArea t.regs.SP.toBitVec
      ((geometry cfg).MarkCells t.regs.SP.toBitVec gh.marks ⋆ L) m →
      (geometry cfg).LocalArea t.regs.SP.toBitVec
        ((geometry cfg).MarkCells t.regs.SP.toBitVec gh.marks ⋆ L') m :=
    fun _ h => ⟨h.1, sep_mono (fun _ h => h) hL h.2⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  generalize (geometry cfg).LocalArea t.regs.SP.toBitVec
    ((geometry cfg).MarkCells t.regs.SP.toBitVec gh.marks ⋆ L) = LA at hm hla
  generalize (geometry cfg).LocalArea t.regs.SP.toBitVec
    ((geometry cfg).MarkCells t.regs.SP.toBitVec gh.marks ⋆ L') = LA' at hla ⊢
  generalize FrameParts cfg ra t = FP at hm ⊢
  generalize Blocks (geometry cfg).out ((geometry cfg).bodySp t.regs.SP.toBitVec) gh.blocks =
    Bl at hm ⊢
  generalize Extent (geometry cfg).out (dynSp ((geometry cfg).bodySp t.regs.SP.toBitVec)
    gh.blocks) Out = Ex at hm ⊢
  generalize Reserve _ (dynSp ((geometry cfg).bodySp t.regs.SP.toBitVec) gh.blocks) = Rs
    at hm ⊢
  have hm1 : s.dmem =⋆ LA ⋆ (FP ⋆ Bl ⋆ Ex ⋆ Rs ⋆ R) := sep_of_eq hm (by ac_rfl)
  have hm2 : s.dmem =⋆ LA' ⋆ (FP ⋆ Bl ⋆ Ex ⋆ Rs ⋆ R) := sep_mono hla (fun _ h => h) hm1
  exact sep_of_eq hm2 (by ac_rfl)

/-- **A released mark's cell is the slot's bytes again**: the locals a release to the most
recent mark `(i, v)` returns (`DynGhost.freed`) are slot `i`'s 8 bytes, owned, and the rest, as
`FrameInvD.mark` asks. -/
theorem markCells_retake (g : Geometry) (E : BitVec 64) (i : Nat) (v : UInt64)
    (L : Mem 64 → Prop) (m : Mem 64) (h : (g.MarkCells E [(i, v)] ⋆ L) m) :
    (Owned 8 (g.markAddr E i) ⋆ L) m := by
  simp only [Geometry.MarkCells, List.map_cons, List.map_nil, sepAll_cons, sepAll_nil,
    sep_emp] at h
  exact sep_mono (fun _ h => Cell.owned h) (fun _ h => h) h

/-- An allocation leaves the marks as they are. -/
@[simp] theorem DynGhost.allocFrom_marks (gh : DynGhost) (C : BitVec 64) (b : DynBlock) :
    (gh.allocFrom C b).marks = gh.marks := by
  unfold DynGhost.allocFrom; split <;> rfl

/-- A release to the mark of the current `sp` `C`, after an allocation from `C` to `T ≤ C`,
frees the new block, if any (`DynGhost.allocFrom`: none when `T = C`), and keeps the older ones:
the ghost is back where the mark found it. -/
theorem DynGhost.release_scope {B : BitVec 64} (gh : DynGhost) (i : Nat) (b : DynBlock)
    (v : UInt64) (hv : v.toBitVec = dynSp B gh.blocks) (hb : b.sp.toNat ≤ v.toBitVec.toNat) :
    ((gh.mark i v).allocFrom (dynSp B gh.blocks) b).release 0 v.toBitVec = gh := by
  have hkeep : gh.blocks.dropWhile (fun b => decide (b.sp.toNat < v.toBitVec.toNat)) =
      gh.blocks := by
    cases hbs : gh.blocks with
    | nil => rfl
    | cons b' bs =>
      rw [hbs, dynSp_cons] at hv
      simp [hv]
  obtain ⟨bs, ms⟩ := gh
  unfold DynGhost.allocFrom
  split
  · simp only [DynGhost.release, DynGhost.mark, List.drop_succ_cons, List.drop_zero]
    exact congrArg (DynGhost.mk · ms) hkeep
  · next hne =>
    have hlt : b.sp.toNat < v.toBitVec.toNat := by
      rw [hv]
      exact Nat.lt_of_le_of_ne (hv ▸ hb) fun h => hne (BitVec.eq_of_toNat_eq h)
    simp only [DynGhost.release, DynGhost.alloc, DynGhost.mark, List.dropWhile_cons, hlt,
      decide_true, ↓reduceIte, List.drop_succ_cons, List.drop_zero, DynGhost.mk.injEq, and_true]
    exact hkeep

section

variable {c : CheckedFrameConfig} {e : Nat} {L Out R : Mem 64 → Prop} {ra : Int64}
  {gh : DynGhost} {t : MachineData}

/-- **A scope** (`FrameInvD.scope`): `mark i`, the allocation of a constant `n` bytes, and
`release i`. From `FrameInvD` with slot `i`'s bytes owned in the locals and `sp` at `C`, provided
the allocation does not trap and stays within the callees' reservation (`FrameInvD.dynAlloc`'s
conditions), the three fragments run to their end in `FrameInvD` with the same locals and the same
ghost, `sp` back at `C` and the outgoing area at `C` owned: the mark retired, its cell back in the
locals as slot `i`'s bytes (`markCells_retake`), and the block freed (none if the allocation
moved `sp` by nothing: `DynGhost.allocFrom`). -/
theorem FrameInvD.scope [PACFunction] {i n la : Nat} {dst : XReg} {al rl : String}
    {fm fa fr : Fragment} (hm : AArch64Asm.Frame.mark c.cfg i = .ok fm)
    (ha : AArch64Asm.Frame.dynAlloc c.cfg (.imm n) dst al la = .ok fa)
    (hr : AArch64Asm.Frame.release c.cfg i rl = .ok fr)
    [l : WellFormedLayout (fm.prog ++ fa.prog ++ fr.prog)] :
    let g := geometry c.cfg
    let A := g.markAddr t.regs.SP.toBitVec i
    let B := g.bodySp t.regs.SP.toBitVec
    let C := dynSp B gh.blocks
    let N : BitVec 64 := .ofNat 64 n
    let T := dynTarget C N (max 4 la) c.cfg.outPad
    N.toNat ≤ C.toNat → c.cfg.outPad ≤ (dynBlock C N (max 4 la)).toNat →
    B.toNat - e ≤ T.toNat →
    Kraken.FragmentSpec (alignedStep SymbolResolver.empty) (fm.prog ++ fa.prog ++ fr.prog)
      (fun s => FrameInvD c.cfg e (Owned 8 A ⋆ L) Out R ra gh t s)
      (fun _ s' => FrameInvD c.cfg e (Owned 8 A ⋆ L) (Owned g.out C) R ra gh t s') := by
  dsimp only
  intro hN hAO hTe
  have hc₁ : (alignedMachine SymbolResolver.empty).Closed fm.prog := by
    rw [(mark_ok hm).1]; exact markProg_closed _
  have hc₂ : (alignedMachine SymbolResolver.empty).Closed fa.prog := dynAlloc_closed ha
  have hc₃ : (alignedMachine SymbolResolver.empty).Closed fr.prog := by
    rw [(release_ok hr).1]; exact releaseProg_closed _ _
  have hc₁₂ : (alignedMachine SymbolResolver.empty).Closed
    (fm.prog ++ fa.prog) := LabelClosed.append hc₁ hc₂
  have hT := dynTarget_toNat _ _ (max 4 la) c.cfg.outPad hAO
  have hBl := dynBlock_le (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks)
    (.ofNat 64 n) (max 4 la) hN
  refine FragmentSpec.seq (alignedMachine SymbolResolver.empty) hc₁₂ hc₃ (Q := fun s s₂ =>
      FrameInvD c.cfg e L (Owned (geometry c.cfg).out
        (dynTarget (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks) (.ofNat 64 n)
          (max 4 la) c.cfg.outPad)) R ra
        ((gh.mark i s.regs.SP).allocFrom
          (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks)
          (dynNewBlock (geometry c.cfg).out
          (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks)
          (dynTarget (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks)
            (.ofNat 64 n) (max 4 la) c.cfg.outPad) Out)) t s₂ ∧
      s.regs.SP.toBitVec = dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks)
    ?_ ?_
  · letI := layoutLeft l
    have h₁ := (letI := layoutLeft (layoutLeft l)
      FrameInvD.mark (c := c) (e := e) (L := L) (Out := Out) (R := R) (ra := ra) (gh := gh)
        (t := t) hm)
    refine FragmentSpec.seq (alignedMachine SymbolResolver.empty) hc₁ hc₂ h₁ ?_
    · intro s hF
      letI := layoutRight (layoutLeft l)
      refine FragmentSpec.weaken (alignedMachine SymbolResolver.empty)
        (FrameInvD.dynAlloc (gh := gh.mark i s.regs.SP) ha (.ofNat 64 n) hN hAO hTe)
        (fun _ h => ⟨h.1, rfl⟩) fun _ _ _ h => ⟨h.1, hF.2.2.2.1⟩
  · intro s _
    letI := layoutRight l
    refine FragmentSpec.weaken (alignedMachine SymbolResolver.empty)
      (FrameInvD.release (c := c) (e := e) (L := L)
      (Out := Owned (geometry c.cfg).out (dynTarget (dynSp ((geometry c.cfg).bodySp
        t.regs.SP.toBitVec) gh.blocks) (.ofNat 64 n) (max 4 la) c.cfg.outPad)) (R := R) (ra := ra)
      (t := t) (gh := (gh.mark i s.regs.SP).allocFrom
          (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks)
          (dynNewBlock (geometry c.cfg).out
          (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks)
          (dynTarget (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks)
            (.ofNat 64 n) (max 4 la) c.cfg.outPad) Out)) hr (k := 0) (v := s.regs.SP)
        (by rw [DynGhost.allocFrom_marks]; rfl))
      (fun _ h => h.1) fun _ _ hq h => ?_
    have hv := hq.2
    have hF3 := h.1
    rw [DynGhost.release_scope gh i _ s.regs.SP hv (by
      show (dynTarget _ _ _ _).toNat ≤ _; rw [hv]; omega), hv] at hF3
    simp only [DynGhost.freed, DynGhost.allocFrom_marks, DynGhost.mark, List.take_succ_cons,
      List.take_zero] at hF3
    exact hF3.mono_locals (markCells_retake _ _ i s.regs.SP L)

/-- **Scopes repeat** (`FrameInvD.twoScopes`): two scopes of slot `i` in a row, each
`mark i; dynAlloc; release i` with its own labels, compose (the reviewer's round 2 sequence,
with `n = 16`; `twoScopes_zero` the round 3 one, with `n = 0`). The second marks afresh, taking
slot `i`'s bytes back from the locals, where the first scope's release left them. -/
theorem FrameInvD.twoScopes [PACFunction] {i n la : Nat} {dst : XReg} {al rl al' rl' : String}
    {fm fa fr fm' fa' fr' : Fragment}
    (hm : AArch64Asm.Frame.mark c.cfg i = .ok fm)
    (ha : AArch64Asm.Frame.dynAlloc c.cfg (.imm n) dst al la = .ok fa)
    (hr : AArch64Asm.Frame.release c.cfg i rl = .ok fr)
    (hm' : AArch64Asm.Frame.mark c.cfg i = .ok fm')
    (ha' : AArch64Asm.Frame.dynAlloc c.cfg (.imm n) dst al' la = .ok fa')
    (hr' : AArch64Asm.Frame.release c.cfg i rl' = .ok fr')
    [l : WellFormedLayout ((fm.prog ++ fa.prog ++ fr.prog) ++ (fm'.prog ++ fa'.prog ++ fr'.prog))] :
    let g := geometry c.cfg
    let A := g.markAddr t.regs.SP.toBitVec i
    let B := g.bodySp t.regs.SP.toBitVec
    let C := dynSp B gh.blocks
    let N : BitVec 64 := .ofNat 64 n
    let T := dynTarget C N (max 4 la) c.cfg.outPad
    N.toNat ≤ C.toNat → c.cfg.outPad ≤ (dynBlock C N (max 4 la)).toNat →
    B.toNat - e ≤ T.toNat →
    Kraken.FragmentSpec (alignedStep SymbolResolver.empty)
      ((fm.prog ++ fa.prog ++ fr.prog) ++ (fm'.prog ++ fa'.prog ++ fr'.prog))
      (fun s => FrameInvD c.cfg e (Owned 8 A ⋆ L) Out R ra gh t s)
      (fun _ s' => FrameInvD c.cfg e (Owned 8 A ⋆ L) (Owned g.out C) R ra gh t s') := by
  dsimp only
  intro hN hAO hTe
  have hcl : ∀ {fm fa fr : Fragment} {al rl : String},
      AArch64Asm.Frame.mark c.cfg i = .ok fm →
      AArch64Asm.Frame.dynAlloc c.cfg (.imm n) dst al la = .ok fa →
      AArch64Asm.Frame.release c.cfg i rl = .ok fr →
      (alignedMachine SymbolResolver.empty).Closed
        (fm.prog ++ fa.prog ++ fr.prog) := fun hm ha hr => by
    refine LabelClosed.append (LabelClosed.append ?_ (dynAlloc_closed ha)) ?_
    · rw [(mark_ok hm).1]; exact markProg_closed _
    · rw [(release_ok hr).1]; exact releaseProg_closed _ _
  have h₁ := (letI := layoutLeft l
    FrameInvD.scope (L := L) (Out := Out) (R := R) (ra := ra) hm ha hr hN hAO hTe)
  refine FragmentSpec.seq (alignedMachine SymbolResolver.empty) (hcl hm ha hr)
    (hcl hm' ha' hr') h₁ fun _ _ => ?_
  · letI := layoutRight l
    exact FrameInvD.scope hm' ha' hr' hN hAO hTe

/-- **Scopes of no bytes repeat** (`FrameInvD.twoScopes_zero`): `FrameInvD.twoScopes` with
`n = 0` (the reviewer's round 3 sequence), whose allocations move `sp` by nothing when `outPad`
is 0 and `C` is aligned. Its only premises are the allocations' (no trap, within the budget):
the two scopes restore the ghost, adding no empty block. -/
theorem FrameInvD.twoScopes_zero [PACFunction] {i la : Nat} {dst : XReg} {al rl al' rl' : String}
    {fm fa fr fm' fa' fr' : Fragment}
    (hm : AArch64Asm.Frame.mark c.cfg i = .ok fm)
    (ha : AArch64Asm.Frame.dynAlloc c.cfg (.imm 0) dst al la = .ok fa)
    (hr : AArch64Asm.Frame.release c.cfg i rl = .ok fr)
    (hm' : AArch64Asm.Frame.mark c.cfg i = .ok fm')
    (ha' : AArch64Asm.Frame.dynAlloc c.cfg (.imm 0) dst al' la = .ok fa')
    (hr' : AArch64Asm.Frame.release c.cfg i rl' = .ok fr')
    [WellFormedLayout ((fm.prog ++ fa.prog ++ fr.prog) ++ (fm'.prog ++ fa'.prog ++ fr'.prog))] :
    let g := geometry c.cfg
    let A := g.markAddr t.regs.SP.toBitVec i
    let B := g.bodySp t.regs.SP.toBitVec
    let C := dynSp B gh.blocks
    let T := dynTarget C 0 (max 4 la) c.cfg.outPad
    c.cfg.outPad ≤ (dynBlock C 0 (max 4 la)).toNat → B.toNat - e ≤ T.toNat →
    Kraken.FragmentSpec (alignedStep SymbolResolver.empty)
      ((fm.prog ++ fa.prog ++ fr.prog) ++ (fm'.prog ++ fa'.prog ++ fr'.prog))
      (fun s => FrameInvD c.cfg e (Owned 8 A ⋆ L) Out R ra gh t s)
      (fun _ s' => FrameInvD c.cfg e (Owned 8 A ⋆ L) (Owned g.out C) R ra gh t s') :=
  fun hAO hTe => FrameInvD.twoScopes hm ha hr hm' ha' hr' (Nat.zero_le _) hAO hTe

end

end AArch64Asm.Frame
