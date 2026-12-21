/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Step
import all Kraken.Mem
import all Kraken.Separation

/-!
# Atomics on AArch64: cells

The object an atomic block works on, as a separation assertion over the known bytes (`dmem`):
`Cell w A v`, the `w`-sized object at `A` holding `v`, little-endian, as x86-64's
`X86Asm.Atomic.Cell`. The `Step` lemmas of the atomic forms (`AArch64Asm.Interp.ldxr` and the
rest) take framed bytes; a cell is framed bytes `Int.toBytes w.bytes v.toInt` (`cell_len`), and
the value a load of them gives is `v` again (`cell_val`, and its instances at each width, which
`simp` uses: `ofBytes_toBytes_8` and the rest).

* **Stores**: `cell_store`, a store of `x` over a cell leaves the cell holding `x`;
  `cell_storeInt_self`, storing a cell's own value back leaves memory as it was (a failed
  `cas`'s write-back).
* **16-byte objects**: `Cell .W128 A v` is the two 8-byte cells of its halves (`cell128_split`,
  the low half `lo v` at `A`), which `ldp`/`stp` and the two loads of a 64-bit `ldxp` see; `casp`,
  `stxp` and `ldxp`'s statement see the one 16-byte cell. `pair hi lo`, `hi` and `lo` are x86-64's.
* **`Known`**: a cell's bytes are not UNKNOWN. A passing store-exclusive needs it for its state
  to be a plain store's (`AArch64Asm.Interp.write_of_known`). It holds along any run that keeps
  `unknownMem` (`Known.of_unknownMem`), which `Agree` gives when a fragment does not clobber the
  UNKNOWN bytes.
-/

open Kraken.AArch64
open Std.ExtHashMap

@[expose] public section

namespace AArch64Asm.Atomic

/-- The `w`-sized object at `A` holds `v` (little-endian). -/
def Cell (w : MemWidth) (A : BitVec 64) (v : BitVec w.bits) : DataMem → Prop :=
  Eq ((Int.toBytes w.bytes v.toInt).At A)

theorem cell_len (w : MemWidth) (v : BitVec w.bits) :
    (Int.toBytes w.bytes v.toInt).length = w.bytes := Int.toBytes_length _ _

theorem cell_val (w : MemWidth) (v : BitVec w.bits) :
    BitVec.ofInt w.bits (Int.ofBytes (Int.toBytes w.bytes v.toInt)) = v :=
  BitVec.ofInt_ofBytes_toBytes w.bits w.bytes (MemWidth.bits_eq w) v

/-! The value at each width, in the form the `Step` lemmas leave it. -/

@[simp] theorem ofBytes_toBytes_8 (v : BitVec 8) :
    BitVec.ofInt 8 (Int.ofBytes (Int.toBytes 1 v.toInt)) = v := cell_val .W8 v
@[simp] theorem ofBytes_toBytes_16 (v : BitVec 16) :
    BitVec.ofInt 16 (Int.ofBytes (Int.toBytes 2 v.toInt)) = v := cell_val .W16 v
@[simp] theorem ofBytes_toBytes_32 (v : BitVec 32) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 v.toInt)) = v := cell_val .W32 v
@[simp] theorem ofBytes_toBytes_64 (v : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v.toInt)) = v := cell_val .W64 v
@[simp] theorem ofBytes_toBytes_128 (v : BitVec 128) :
    BitVec.ofInt 128 (Int.ofBytes (Int.toBytes 16 v.toInt)) = v := cell_val .W128 v

/-- After a store of `x` over a cell, the cell holds `x`. -/
theorem cell_store {m : DataMem} {w : MemWidth} {A : BitVec 64} {v : BitVec w.bits}
    {F : DataMem → Prop} (hm : m =⋆ Cell w A v ⋆ F) (x : BitVec w.bits) :
    Mem.storeInt m A w.bytes x.toInt =⋆ Cell w A x ⋆ F :=
  Mem.storeInt_sep _ _ _ _ _ ⟨hm, cell_len w v⟩ x.toInt

/-- Storing a cell's own value back leaves memory as it was. -/
theorem cell_storeInt_self {m : DataMem} {w : MemWidth} {A : BitVec 64} {v : BitVec w.bits}
    {F : DataMem → Prop} (hm : m =⋆ Cell w A v ⋆ F) : Mem.storeInt m A w.bytes v.toInt = m := by
  have h := Interp.storeInt_self hm (cell_len w v) (MemWidth.bits_eq w)
  rwa [cell_val] at h

/-- A cell's bytes are mapped. -/
theorem cell_mapped {s : MachineData} {w : MemWidth} {A : BitVec 64} {v : BitVec w.bits}
    {F : DataMem → Prop} (hm : s.dmem =⋆ Cell w A v ⋆ F) : s.mapped A w.bytes = true := by
  have h := Interp.mapped_of_sep hm
  rwa [cell_len] at h

/-! ## 16-byte objects -/

/-- The 128-bit value with high half `hi` and low half `lo`. -/
abbrev pair (hi lo : BitVec 64) : BitVec 128 := hi ++ lo

/-- The high half. -/
abbrev hi (v : BitVec 128) : BitVec 64 := v.extractLsb' 64 64

/-- The low half. -/
abbrev lo (v : BitVec 128) : BitVec 64 := v.extractLsb' 0 64

theorem pair_hi_lo (v : BitVec 128) : pair (hi v) (lo v) = v := by
  apply BitVec.eq_of_getElem_eq; intro i h
  rw [BitVec.getElem_append]
  split
  · simp only [BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_eq_getElem h]
  · simp only [BitVec.getElem_extractLsb']
    rw [show 64 + (i - 64) = i by omega, BitVec.getLsbD_eq_getElem h]

theorem hi_pair (x y : BitVec 64) : hi (pair x y) = x := by
  apply BitVec.eq_of_getElem_eq; intro i h
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  simp only [show ¬ (64 + i < 64) by omega, ite_false, Nat.add_sub_cancel_left,
    BitVec.getLsbD_eq_getElem h]

theorem lo_pair (x y : BitVec 64) : lo (pair x y) = y := by
  apply BitVec.eq_of_getElem_eq; intro i h
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append, Nat.zero_add]
  simp only [h, ite_true, BitVec.getLsbD_eq_getElem h]

/-- **A 16-byte cell is its two halves'**, the low half at `A`. -/
theorem cell128_split (A : BitVec 64) (v : BitVec 128) :
    Cell .W128 A v = (Cell .W64 A (lo v) ⋆ Cell .W64 (A + BitVec.ofNat 64 8) (hi v)) := by
  have hl : (Int.toBytes 16 v.toInt).length = 16 := Int.toBytes_length _ _
  have hsplit := Mem.At_append_sep ((Int.toBytes 16 v.toInt).take 8)
    ((Int.toBytes 16 v.toInt).drop 8) A (by simp [hl])
  rw [List.take_append_drop, List.length_take, hl, show min 8 16 = 8 from rfl] at hsplit
  obtain ⟨h1, h2⟩ := Interp.ofBytes_split _ hl
  rw [ofBytes_toBytes_128] at h1 h2
  have ht : Int.toBytes 8 (lo v).toInt = (Int.toBytes 16 v.toInt).take 8 := by
    have := Interp.toBytes_ofBytes_self (bits := 64) ((Int.toBytes 16 v.toInt).take 8)
      (by simp [hl])
    rw [List.length_take, hl, show min 8 16 = 8 from rfl, h1] at this
    exact this
  have hd : Int.toBytes 8 (hi v).toInt = (Int.toBytes 16 v.toInt).drop 8 := by
    have := Interp.toBytes_ofBytes_self (bits := 64) ((Int.toBytes 16 v.toInt).drop 8)
      (by simp [hl])
    rw [List.length_drop, hl, show 16 - 8 = 8 from rfl, h2] at this
    exact this
  simp only [Cell, MemWidth.bytes]
  rw [hsplit, ht, hd]

/-! ## `Known` -/

theorem _root_.AArch64Asm.Known.of_unknownMem {s s' : MachineData} {A : BitVec 64} {n : Nat}
    (h : s'.unknownMem = s.unknownMem) (hk : Known s A n) : Known s' A n :=
  fun i hi => h ▸ hk i hi

theorem _root_.AArch64Asm.Known.mono {s : MachineData} {A : BitVec 64} {n m : Nat} (hmn : m ≤ n)
    (hk : Known s A n) : Known s A m :=
  fun i hi => hk i (Nat.lt_of_lt_of_le hi hmn)

end AArch64Asm.Atomic
