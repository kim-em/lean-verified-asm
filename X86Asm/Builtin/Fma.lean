/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Builtin.Float

/-!
# `fma`

C's `fma(x, y, z)` (and `fmaf`): `x * y + z` with a single rounding, on the `float` (`f32`) or
`double` (`f64`) in the low lanes of three vector registers, by one FMA3 instruction:

    fma f32:  vfmadd231ss %xmm{y}, %xmm{x}, %xmm{acc}
    fma f64:  vfmadd231sd %xmm{y}, %xmm{x}, %xmm{acc}

The addend `z` is in `%xmm{acc}`, which gets the result. Any of the three registers may be the
same (each source is read before the write). The instruction needs the CPU feature `fma`, which
the checker asks for (`docs/ASM-x86_64.md`).

**Contract** (`fma_spec`), for both widths and all registers:

* bits 127:0 of `%xmm{acc}` keep bits 127:32 (`f32`) or 127:64 (`f64`), and the low lane is
  Kraken's `fmaNeg32/64 false false x y z`, which is `X86Float.F32.fma`/`F64.fma` of the lanes
  (`fmaValue_lane`), rounded to nearest-even, NaNs propagated as the SDM says;
* bits 511:128 of `%zmm{acc}` are cleared (a VEX encoding, `fmaValue_hi`);
* only `acc` changes (`{ vecs := [acc] }`); the flags, DF, the segment bases and memory do not.

As for every SSE operation in Kraken, the rounding mode is MXCSR's default and the exception
flags are not modelled.
-/

open Kraken (WellFormedLayout)
open X86Asm.Feasibility.ConstPool (LegacyXmm)

@[expose] public section

open VerifiedAsm
namespace X86Asm.Builtin

open Regs

/-- `vfmadd231ss`/`vfmadd231sd %xmm{y}, %xmm{x}, %xmm{acc}`. -/
def fmaProg (fw : FloatWidth) (acc x y : RegMm) : _root_.Program :=
  [match fw with
   | .f32 => sse (.vfmadd231ss (.xmm acc) (.xmm x) (xmmOp y))
   | .f64 => sse (.vfmadd231sd (.xmm acc) (.xmm x) (xmmOp y))]

/-- C's `fma` on the low lanes (Kraken's FMA with neither negation). -/
def FloatWidth.fmaLane : (fw : FloatWidth) → BitVec fw.bits → BitVec fw.bits →
    BitVec fw.bits → BitVec fw.bits
  | .f32 => fmaNeg32 false false
  | .f64 => fmaNeg64 false false

/-- The 512-bit value `fma` leaves in `%zmm{acc}`, from the old `acc`, `x` and `y`. -/
def fmaValue (fw : FloatWidth) (acc x y : BitVec 512) : BitVec 512 :=
  ((acc.take 128).replaceLow (fw.fmaLane ((x.take 128).take fw.bits)
    ((y.take 128).take fw.bits) ((acc.take 128).take fw.bits))).zeroExtend 512

theorem fma_spec (fw : FloatWidth) (acc x y : RegMm) [WellFormedLayout (fmaProg fw acc x y)] :
    FragmentSpec (fmaProg fw acc x y) (fun _ => True)
      (fun s s' => (s'.zmms.get512 acc =
          fmaValue fw (s.zmms.get512 acc) (s.zmms.get512 x) (s.zmms.get512 y) ∧
          s'.dmem = s.dmem) ∧ ({ vecs := [acc] } : Clobbers).Agree s s') := by
  intro s _
  change Eventually (step1 (fmaProg fw acc x y).toExecutable) _
    ⟨s, (fmaProg fw acc x y).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  cases fw <;>
  · refine step_at (k := 0) rfl ?_
    simp only [Directive.interp, Instr.interp, AvxOperation.interp, MachineData.vexFmaScalar,
      AvxRegOrMem.interpScalar, MachineData.setAvxReg]
    refine .done _ ⟨rfl, ⟨?_, rfl⟩, fun _ _ => rfl, fun v hv => ?_, fun _ => rfl,
      fun _ => rfl, rfl, rfl⟩
    · simp only [RegZmms.set, RegZmms.get, AvxReg.base, get512_set512_self, fmaValue,
        FloatWidth.fmaLane]
    · have hv : v ≠ acc := by simpa using hv
      simp only [RegZmms.set, get512_set512_ne _ _ hv]

/-! ## The low lane -/

/-- C's `fma` (`fmaf`) on the lanes is `X86Float`'s `fma`. -/
theorem fmaLane_eq_f32 (a b c : BitVec 32) : FloatWidth.fmaLane .f32 a b c =
    (X86Float.F32.fma (.ofBits a) (.ofBits b) (.ofBits c)).toBits := by
  simp [FloatWidth.fmaLane, fmaNeg32]

theorem fmaLane_eq_f64 (a b c : BitVec 64) : FloatWidth.fmaLane .f64 a b c =
    (X86Float.F64.fma (.ofBits a) (.ofBits b) (.ofBits c)).toBits := by
  simp [FloatWidth.fmaLane, fmaNeg64]

/-- **The low lane of the result is the fused multiply-add** of the lanes of `x`, `y` and
`acc`. -/
theorem fmaValue_lane (fw : FloatWidth) (acc x y : BitVec 512) :
    (fmaValue fw acc x y).extractLsb' 0 fw.bits =
      fw.fmaLane (x.extractLsb' 0 fw.bits) (y.extractLsb' 0 fw.bits)
        (acc.extractLsb' 0 fw.bits) := by
  have hl (n : Nat) (hn : n ≤ 128) (o : BitVec 512) : (o.take 128).take n = o.extractLsb' 0 n := by
    ext i hi
    simp [BitVec.take, show i < 128 by omega]
  have hr (n : Nat) (hn : n ≤ 128) (o : BitVec 128) (v : BitVec n) :
      ((o.replaceLow v).zeroExtend 512).extractLsb' 0 n = v := by
    ext i hi
    simp [BitVec.replaceLow, BitVec.drop, BitVec.getLsbD_append, hi, show i < 128 by omega,
      show i < 512 by omega]
  have hb : fw.bits ≤ 128 := by cases fw <;> decide
  simp only [fmaValue, hr _ hb, hl _ hb]

/-- Bits 511:128 of `%zmm{acc}` are cleared. -/
theorem fmaValue_hi (fw : FloatWidth) (acc x y : BitVec 512) :
    (fmaValue fw acc x y).extractLsb' 128 384 = 0 := by
  ext i hi
  simp [fmaValue, BitVec.getElem_extractLsb']

/-- **`fma`**: `%xmm{acc}` becomes `x * y + acc` on the `float` or `double` lanes, rounded
once. -/
def fmaVerified (fw : FloatWidth) (acc x y : LegacyXmm) : Verified Unit where
  prog := fmaProg fw acc.1 x.1 y.1
  clobbers := { vecs := [acc.1] }
  pre _ _ _ := True
  post _ _ s s' := s'.zmms.get512 acc.1 =
      fmaValue fw (s.zmms.get512 acc.1) (s.zmms.get512 x.1) (s.zmms.get512 y.1) ∧
    s'.dmem = s.dmem
  closed := closed_of_nil (by cases fw <;> rfl)
  spec l _ := @fma_spec fw acc.1 x.1 y.1 l

end X86Asm.Builtin
