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
  `SP_setXReg`), which Kraken does not provide (gap A1 of `docs/KRAKEN.md`);
* Kraken's operand accessors at a symbolic register (gap A1), for every width: a read of
  `x_r`/`w_r` is the low `w` bits of `x_r` (`getRegOrZr_low_reg`, `getRegOrSp_low_reg`), of
  `xzr` zero, of `sp` its low bits; a write to `x_r`/`w_r` is `setXReg` of the value
  zero-extended to 64 bits (`setRegOrZr_low_reg`, `setRegOrSp_low_reg`: **a W write clears bits
  63:32**), to `xzr` nothing, to `sp`/`wsp` `sp` (zero-extended too);
* writes in sequence (`setXReg_overwrite`, `setXReg_comm`), what a write leaves alone (`sp` after
  a write to a general-purpose register or `xzr`, `SP_setRegOrZr`; every other register, through
  `setXReg`), and the low bits of a zero extension (`setWidth_setWidth_low`,
  `toNat_setWidth_64`);
* `SpAligned`, the 16-byte alignment of `sp` that every access through `sp` checks
  (`checkSPAlignment`, gap A2 of `docs/KRAKEN.md`).

The `low` laws are `@[simp]`: with them, `simp` turns Kraken's operand reads and writes at
`.low (.reg r) w` into `getXReg`/`setXReg`, where `getXReg_setXReg_self`/`_ne` apply.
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

/-- A second write to a register overwrites the first. -/
theorem setXReg_overwrite (regs : Reg64s) (r : XReg) (v w : BitVec 64) :
    (regs.setXReg r v).setXReg r w = regs.setXReg r w := by
  cases r <;> rfl

/-- Writes to two different registers commute. -/
theorem setXReg_comm (regs : Reg64s) {r r' : XReg} (v v' : BitVec 64) (h : r ≠ r') :
    (regs.setXReg r v).setXReg r' v' = (regs.setXReg r' v').setXReg r v := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

/-- `sp` is 16-byte aligned. AArch64 requires it of every access through `sp` (Kraken's
`checkSPAlignment`), and AAPCS64 at public interfaces and whenever memory is accessed through
`sp`, not at every instruction. Requiring it at every instruction boundary of a run is
`alignedStep`'s restriction (`AArch64Asm.Frame.Spec`), stronger than the ABI's rule. -/
abbrev SpAligned (s : MachineData) : Prop := s.regs.SP.toBitVec.toNat % 16 = 0

/-! ## Operand reads and writes at a symbolic register

Kraken's `getRegOrZr`/`setRegOrZr` (and the `sp` forms) match on the register, so they do not
reduce at a variable `r` (gap A1). These laws do, once, for every width `w`. -/

@[simp] theorem getRegOrZr64_reg (regs : Reg64s) (r : XReg) :
    regs.getRegOrZr64 (.reg r) = (regs.getXReg r).toBitVec := rfl

@[simp] theorem getRegOrZr64_xzr (regs : Reg64s) : regs.getRegOrZr64 .XZR = 0 := rfl

@[simp] theorem getRegOrSp64_reg (regs : Reg64s) (r : XReg) :
    regs.getRegOrSp64 (.reg r) = (regs.getXReg r).toBitVec := rfl

@[simp] theorem getRegOrSp64_sp (regs : Reg64s) : regs.getRegOrSp64 .SP = regs.SP.toBitVec := rfl

@[simp] theorem setRegOrSp64_reg (regs : Reg64s) (r : XReg) (v : BitVec 64) :
    regs.setRegOrSp64 (.reg r) v = regs.setXReg r v := rfl

@[simp] theorem setRegOrZr64_reg (regs : Reg64s) (r : XReg) (v : BitVec 64) :
    regs.setRegOrZr64 (.reg r) v = regs.setXReg r v := rfl

@[simp] theorem setRegOrZr64_xzr (regs : Reg64s) (v : BitVec 64) :
    regs.setRegOrZr64 .XZR v = regs := rfl

/-- Kraken's `take` (`extractLsb' 0`) is `setWidth`. -/
theorem extractLsb'_zero_eq_setWidth {n : Nat} (x : BitVec n) (m : Nat) :
    x.extractLsb' 0 m = x.setWidth m := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getElem_setWidth]

/-- A read of `x_r` (`w_r`) is its low `w` bits. -/
@[simp] theorem getRegOrZr_low_reg (regs : Reg64s) (r : XReg) (w : RegWidth) :
    regs.getRegOrZr (.low (.reg r) w) = (regs.getXReg r).toBitVec.setWidth w.bits := by
  simp only [Reg64s.getRegOrZr, RegOrZr.base, BitVec.take, getRegOrZr64_reg,
    extractLsb'_zero_eq_setWidth]

/-- A read of `xzr` (`wzr`) is zero. -/
@[simp] theorem getRegOrZr_low_xzr (regs : Reg64s) (w : RegWidth) :
    regs.getRegOrZr (.low .XZR w) = 0 := by
  simp [Reg64s.getRegOrZr, RegOrZr.base, BitVec.take]

@[simp] theorem getRegOrSp_low_reg (regs : Reg64s) (r : XReg) (w : RegWidth) :
    regs.getRegOrSp (.low (.reg r) w) = (regs.getXReg r).toBitVec.setWidth w.bits := by
  simp only [Reg64s.getRegOrSp, RegOrSp.base, BitVec.take, getRegOrSp64_reg,
    extractLsb'_zero_eq_setWidth]

@[simp] theorem getRegOrSp_low_sp (regs : Reg64s) (w : RegWidth) :
    regs.getRegOrSp (.low .SP w) = regs.SP.toBitVec.setWidth w.bits := by
  simp only [Reg64s.getRegOrSp, RegOrSp.base, BitVec.take, getRegOrSp64_sp,
    extractLsb'_zero_eq_setWidth]

/-- **A write to `x_r` or `w_r`** is `setXReg` of the value zero-extended to 64 bits: a W write
clears bits 63:32 (at 64 bits, `setWidth 64` is the identity, `BitVec.setWidth_eq`). -/
@[simp] theorem setRegOrZr_low_reg (regs : Reg64s) (r : XReg) (w : RegWidth) (v : w.type) :
    regs.setRegOrZr (.low (.reg r) w) v = regs.setXReg r (v.setWidth 64) := by
  cases w
  · rfl
  · simp only [Reg64s.setRegOrZr, setRegOrZr64_reg]; rw [BitVec.setWidth_eq]

/-- A write to `xzr` (`wzr`) is dropped. -/
@[simp] theorem setRegOrZr_low_xzr (regs : Reg64s) (w : RegWidth) (v : w.type) :
    regs.setRegOrZr (.low .XZR w) v = regs := by
  cases w <;> rfl

@[simp] theorem setRegOrSp_low_reg (regs : Reg64s) (r : XReg) (w : RegWidth) (v : w.type) :
    regs.setRegOrSp (.low (.reg r) w) v = regs.setXReg r (v.setWidth 64) := by
  cases w
  · rfl
  · simp only [Reg64s.setRegOrSp, setRegOrSp64_reg]; rw [BitVec.setWidth_eq]

/-- A write to `sp` (`wsp`, zero-extended). -/
@[simp] theorem setRegOrSp_low_sp (regs : Reg64s) (w : RegWidth) (v : w.type) :
    regs.setRegOrSp (.low .SP w) v = { regs with SP := UInt64.ofBitVec (v.setWidth 64) } := by
  cases w
  · rfl
  · simp only [Reg64s.setRegOrSp, Reg64s.setRegOrSp64]; rw [BitVec.setWidth_eq]

/-- A write to a general-purpose register or `xzr` leaves `sp` alone. -/
@[simp] theorem SP_setRegOrZr (regs : Reg64s) {w : RegWidth} (r : RegOrZr w) (v : w.type) :
    (regs.setRegOrZr r v).SP = regs.SP := by
  rcases r with ⟨_ | _, _⟩ <;> simp [SP_setXReg]

/-- Zero-extending to 64 bits and reading the low `n ≤ 64` bits back gives the value. -/
@[simp] theorem setWidth_setWidth_low {n : Nat} (v : BitVec n) (h : n ≤ 64) :
    (v.setWidth 64).setWidth n = v := by
  rw [BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq]

/-- A zero extension has the value's `toNat`: its high bits are zero. -/
@[simp] theorem toNat_setWidth_64 {n : Nat} (v : BitVec n) (h : n ≤ 64) :
    (v.setWidth 64).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt
    (Nat.pow_le_pow_right (by decide) h))]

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
