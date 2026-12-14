/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

import Kraken.Tactics
public import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
public import Kraken.AArch64.Sep

open Kraken (WellFormedLayout Labels label! label?_eq_some_addrOf)
open Kraken.AArch64
open Kraken.AArch64.Parser

@[expose] public section

/-!
# Loading a constant-pool entry with `adrp`/`ldr :lo12:`

`adrp xN, .LC0; ldr xN, [xN, :lo12:.LC0]` loads the 64-bit pattern of the doubleword at `.LC0`.
`adrp` writes the 4 KiB page of `.LC0` (its address with bits 11:0 cleared) and the load adds back
bits 11:0 (`:lo12:`), so the address is that of `.LC0` under the resolved layout. This is the
AArch64 counterpart of `X86Asm.Feasibility.ConstPool` (`movsd .LC0(%rip), %xmmN`); Kraken's AArch64
model has no SIMD/FP registers yet (milestone 18), so the destination is a general-purpose
register, which `Const.loadFloat` will move with `fmov dN, xN` (or replace by `ldr dN`) once they
exist. The page-plus-offset arithmetic is the same for every access size.

The pool's bytes being in memory at the label's address is an explicit hypothesis. Kraken has no
sections, so the pool sits in the code, behind a `b`.

Two encodability conditions are not needed by the proof and are left to the encoder: `.LC0`
must be within ±4 GiB of the page of the `adrp` (`ADR_PREL_PG_HI21`), and its bits 11:0 must be a
multiple of 8 for the scaled unsigned offset of the 64-bit `ldr` (`LDST64_ABS_LO12_NC`; GNU `ld`
rejects a misaligned one), i.e. the pool entry is 8-byte aligned. Kraken's semantics computes both
addresses in 64 bits. Kraken has no alignment directive, so the fragment pads with a `nop` (never
executed) after the `b`: under the real layout (4-byte instructions) of a fragment starting at an
8-byte-aligned address, `.LC0` is at `start + 16` and aligned (`a64Layout`, `constLoad_LC0`,
`constLoad_LC0_aligned`). That instance assembles and links with GNU `as`/`ld` 2.46 for AArch64.
-/

namespace AArch64Asm.Feasibility.ConstPool

/-- The pool load into any general-purpose register `xN` (`x0`–`x30`). -/
def constLoad (r : XReg) (c : Int64) : Program := ⸨prog|
start:
  adrp ❰(r : RegOrZr .W64)❱, .LC0
  ldr ❰(r : RegOrZr .W64)❱, [❰(r : RegOrSp .W64)❱, :lo12:.LC0]
  b done
  nop
.LC0:
  ❰.word 8 (.int64 c)❱
done:
⸩

theorem getXReg_setXReg_self (rs : Reg64s) (r : XReg) (v : BitVec 64) :
    (rs.setXReg r v).getXReg r = UInt64.ofBitVec v := by
  cases r <;> rfl

theorem getXReg_setXReg_ne (rs : Reg64s) {r r' : XReg} (v : BitVec 64) (h : r' ≠ r) :
    (rs.setXReg r v).getXReg r' = rs.getXReg r' := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

theorem SP_setXReg (rs : Reg64s) (r : XReg) (v : BitVec 64) : (rs.setXReg r v).SP = rs.SP := by
  cases r <;> rfl

/-- The page of `a` plus its offset within the page is `a`. -/
theorem page_add_lo12 (a : Int64) :
    (BitVec.ofInt 64 a.toInt &&& 18446744073709547520#64) +
      BitVec.ofInt 64 (Int64.ofNat (BitVec.ofInt 64 a.toInt &&& 4095#64).toNat).toInt =
        a.toBitVec := by
  have h1 : BitVec.ofInt 64 a.toInt = a.toBitVec := BitVec.ofInt_toInt
  rw [h1]
  have h2 (x : BitVec 64) : BitVec.ofInt 64 (Int64.ofNat x.toNat).toInt = x := by
    rw [show (Int64.ofNat x.toNat).toInt = (Int64.ofNat x.toNat).toBitVec.toInt from rfl,
      BitVec.ofInt_toInt]
    simp
  have hm : (18446744073709547520#64) = ~~~(4095#64) := by decide
  rw [h2, hm, BitVec.add_eq_or_of_and_eq_zero, ← BitVec.and_or_distrib_left, BitVec.not_or_self,
    BitVec.and_allOnes]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
  cases (4095#64)[i] <;> simp

/-- `xN` holds the pool's 64 bits; every other general-purpose register, `sp`, the flags and
memory are unchanged. -/
theorem constLoad_correct (r : XReg) (c : Int64)
    [WellFormedLayout (constLoad r c)] (R : DataMem → Prop) :
    FragmentSpec (constLoad r c)
      (fun s => let := (constLoad r c).toExecutable.labels
        s.dmem =⋆ Eq ((Int.toBytes 8 c.toInt).At (label! ".LC0").toBitVec) ⋆ R)
      (fun s s' =>
        s'.regs.getXReg r = c.toUInt64 ∧
        (∀ r', r' ≠ r → s'.regs.getXReg r' = s.regs.getXReg r') ∧
        s'.regs.SP = s.regs.SP ∧ s'.status = s.status ∧ s'.dmem = s.dmem) := by
  intro s h_mem
  -- Run to the exact final state first (`kstep` would unfold `getXReg` in the postcondition).
  refine eventually_weaken _
    (fun st => st.pc = (constLoad r c).toExecutable.addrOf (constLoad r c).length ∧
      st.data = { s with regs := s.regs.setXReg r c.toBitVec }) _ _ ?_ ?_
  · rintro ⟨_, _⟩ ⟨hpc, rfl⟩
    exact ⟨hpc, getXReg_setXReg_self .., fun r' h => getXReg_setXReg_ne _ _ h, SP_setXReg .., rfl,
      rfl⟩
  change Eventually (step1 (constLoad r c).toExecutable) _
    ⟨s, (constLoad r c).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  have hL := Labels.label!_of_label?
    (label?_eq_some_addrOf (p := constLoad r c) (lbl := ".LC0") rfl)
  have hv : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 c.toInt)) = c.toBitVec :=
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl c.toBitVec
  -- `kstep` steps a register operand only once it is a constructor.
  cases r
  all_goals
    sym =>
    kstep
    case h_mem =>
      tactic =>
        simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self]
        rw [hL, page_add_lo12, ← hL]
        exact h_mem
    case h_len => exact Int.toBytes_length 8 _
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_⟩
    simp only [hv]

/-! ## An encodable instance -/

/-- The AArch64 layout of `constLoad r c`: every instruction is 4 bytes, starting at `start`. -/
@[instance_reducible]
def a64Layout₀ (r : XReg) (c : Int64) (start : Int64) : Kraken.Layout (constLoad r c) where
  start := start
  instrSize _ := 4
  instrSize_pos _ := by decide

@[instance_reducible]
def a64Layout (r : XReg) (c : Int64) (start : Int64) : WellFormedLayout (constLoad r c) :=
  { a64Layout₀ r c start with
    no_overflow := by
      have : @Kraken.Program.size _ _ (constLoad r c) (a64Layout₀ r c start) = 24 := by
        have h4 (i : Nat) : (a64Layout₀ r c start).instrSize i = 4 := rfl
        simp only [Kraken.Program.size, Kraken.Layout.size, h4]
        simp [constLoad]
      rw [this]; decide
    unique_labels := (by decide : ["start", ".LC0", "done"].Nodup) }

/-- Under the AArch64 layout, the pool entry is 16 bytes after the start. -/
theorem constLoad_LC0 (r : XReg) (c : Int64) (start : Int64) :
    letI := a64Layout r c start
    letI := (constLoad r c).toExecutable.labels
    label! ".LC0" = start + 16 := by
  letI := a64Layout r c start
  rw [Labels.label!_of_label? (label?_eq_some_addrOf (p := constLoad r c) (lbl := ".LC0") rfl)]
  cases r <;> rfl

/-- So a fragment starting at an 8-byte-aligned address has an 8-byte-aligned pool entry, as the
64-bit `ldr`'s `:lo12:` offset requires. -/
theorem constLoad_LC0_aligned (r : XReg) (c : Int64) (start : Int64)
    (hstart : start.toBitVec.toNat % 8 = 0) :
    letI := a64Layout r c start
    letI := (constLoad r c).toExecutable.labels
    (label! ".LC0").toBitVec.toNat % 8 = 0 := by
  simp only [constLoad_LC0, Int64.toBitVec_add]
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  simp only [show (16 : Int64).toBitVec.toNat = 16 from rfl]
  omega

end AArch64Asm.Feasibility.ConstPool
