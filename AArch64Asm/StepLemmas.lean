/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.AArch64.Semantics

/-!
# Lemmas for stepping AArch64 code with Kraken

Shared by the feasibility proofs (`AArch64Asm.Feasibility.ConstPool`) and the lowering theorems
(`AArch64Asm.Link.Lowering`):

* the page-plus-offset arithmetic of `adrp` and a `:lo12:` operand (`page_add_lo12`): the page
  of an address (its bits 11:0 cleared) plus its bits 11:0 is the address, so
  `adrp Xd, s; add Xd, Xd, :lo12:s` (or a load at `[Xd, :lo12:s]`) reaches `s`, and likewise for
  the GOT forms `:got:s` and `:got_lo12:s` with the slot's address;
* reading a register after writing one (`getXReg_setXReg_self`, `getXReg_setXReg_ne`,
  `SP_setXReg`), which Kraken does not provide (gap A1 of `docs/KRAKEN.md`).
-/

open Kraken.AArch64

@[expose] public section

namespace AArch64Asm

theorem getXReg_setXReg_self (rs : Reg64s) (r : XReg) (v : BitVec 64) :
    (rs.setXReg r v).getXReg r = UInt64.ofBitVec v := by
  cases r <;> rfl

theorem getXReg_setXReg_ne (rs : Reg64s) {r r' : XReg} (v : BitVec 64) (h : r' ≠ r) :
    (rs.setXReg r v).getXReg r' = rs.getXReg r' := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

theorem SP_setXReg (rs : Reg64s) (r : XReg) (v : BitVec 64) : (rs.setXReg r v).SP = rs.SP := by
  cases r <;> rfl

theorem ofInt_int64_toInt (x : Int64) : BitVec.ofInt 64 x.toInt = x.toBitVec :=
  BitVec.ofInt_toInt

/-- A 64-bit pattern read back through `Int64.ofNat` and `BitVec.ofInt` (as Kraken evaluates
`pg_hi21` and `lo12`) is unchanged. -/
theorem ofInt_ofNat_toNat (x : BitVec 64) : BitVec.ofInt 64 (Int64.ofNat x.toNat).toInt = x := by
  rw [show (Int64.ofNat x.toNat).toInt = (Int64.ofNat x.toNat).toBitVec.toInt from rfl,
    BitVec.ofInt_toInt]
  simp

/-- The page of `a` plus its offset within the page is `a` (`adrp Xd, s` for a label `s`, then
`:lo12:s`). -/
theorem page_add_lo12 (a : Int64) :
    (BitVec.ofInt 64 a.toInt &&& 18446744073709547520#64) +
      BitVec.ofInt 64 (Int64.ofNat (BitVec.ofInt 64 a.toInt &&& 4095#64).toNat).toInt =
        a.toBitVec := by
  have h1 : BitVec.ofInt 64 a.toInt = a.toBitVec := BitVec.ofInt_toInt
  rw [h1]
  have h2 := ofInt_ofNat_toNat
  have hm : (18446744073709547520#64) = ~~~(4095#64) := by decide
  rw [h2, hm, BitVec.add_eq_or_of_and_eq_zero, ← BitVec.and_or_distrib_left, BitVec.not_or_self,
    BitVec.and_allOnes]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
  cases (4095#64)[i] <;> simp

/-- The same through a modifier (`adrp Xd, :got:s`, whose target Kraken evaluates as
`pg_hi21`, the page, before `adrp` clears bits 11:0 again; then `:got_lo12:s`). -/
theorem page_add_lo12' (a : Int64) :
    (BitVec.ofInt 64 (Int64.ofNat (BitVec.ofInt 64 a.toInt &&& 18446744073709547520#64).toNat).toInt
        &&& 18446744073709547520#64) +
      BitVec.ofInt 64 (Int64.ofNat (BitVec.ofInt 64 a.toInt &&& 4095#64).toNat).toInt =
        a.toBitVec := by
  rw [ofInt_ofNat_toNat, BitVec.and_assoc, BitVec.and_self, page_add_lo12]

/-- A 64-bit load of the 8 little-endian bytes of `a` gives `a`. -/
theorem load_bytes (a : Int64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 a.toInt)) = a.toBitVec :=
  BitVec.ofInt_ofBytes_toBytes 64 8 rfl a.toBitVec

/-- The same for a `UInt64` (`UInt64.At`'s bytes). -/
theorem load_bytes_u (x : UInt64) : BitVec.ofInt 64 (Int.ofBytes x.toBytes) = x.toBitVec :=
  BitVec.ofInt_ofBytes_toBytes 64 8 rfl x.toBitVec

/-- A zero unsigned offset (`ldr Xt, [Xn]`, as Kraken evaluates `[Xn, #0]`). -/
theorem add_ofInt_zero (x : BitVec 64) : x + BitVec.ofInt 64 (Int64.toInt 0) = x := by
  simp

end AArch64Asm
