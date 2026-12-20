/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Builtin.MinMax
public import X86Float.Consumer.UIntToFloat
public import X86Float.Consumer.FloatToUInt

/-!
# Conversions between unsigned integers and `float`/`double`

SSE2 converts only between *signed* integers and floating point (`cvtsi2ss`/`cvtsi2sd`,
`cvttss2si`/`cvttsd2si`), so the unsigned conversions are sequences. `s` stands for `ss`
(`float`) or `sd` (`double`); the integer is in a general-purpose register, the floating-point
value in the low lane of an `%xmm` register.

**`uint32_t` to floating point** (`u32ToFloat`): zero-extend, then convert the (nonnegative)
64-bit integer:

        movl      %src32, %tmp32
        cvtsi2sq  %tmp, %dst

**`uint64_t` to floating point** (`u64ToFloat`): below `2^63` the signed conversion is right.
Otherwise halve with the discarded bit ORed back in, `h = (n >> 1) | (n & 1)` (round to odd at
63 bits), convert `h` and double it: rounding `h` then doubling is rounding `n` once (lean-x86-
float's `Consumer.u64ToF64With_eq`, by the double-rounding theorem for round-to-odd).

        movl      %src32, %tmp32
        andl      $1, %tmp32        ; n & 1
        addq      %tmp, %tmp        ; (n & 1) << 1
        orq       %src, %tmp
        shrq      $1, %tmp          ; h = (n >> 1) | (n & 1)
        testq     %src, %src        ; SF = top bit of n
        cmovns    %src, %tmp        ; top bit clear: convert n itself
        cvtsi2sq  %tmp, %dst
        jns       done
        adds      %dst, %dst        ; top bit set: double
    done:

**Floating point to `uint32_t`** (`floatToU32`): `cvtts2si` into the 64-bit register: every
value in `[0, 2^32)` is in the signed 64-bit range.

        cvtts2si  %src, %dst64

**Floating point to `uint64_t`** (`floatToU64`), branch-free: the signed conversion of `x` for
`x < 2^63` (or a NaN), else that of `x - 2^63` (exact in that binade) with the top bit flipped.
`2^63` is built in `%tmp` (`movl` and `bswap` of an immediate, as in `fabs`) and moved to
`%t1`:

        movl      $imm, %tmp32      ; 0xE043 (double), 0x5F (float)
        bswap     %tmp              ; bswapq: 0x43E0000000000000; bswapl: 0x5F000000 (2^63)
        movq/movd %tmp, %t1
        movaps    %src, %t2
        subs      %t1, %t2          ; x - 2^63
        cvtts2si  %t2, %tmp
        movl      $0x80, %dst32
        bswapq    %dst              ; 0x8000000000000000
        xorq      %dst, %tmp        ; cvtt(x - 2^63) ^ 2^63
        cvtts2si  %src, %dst        ; cvtt(x)
        ucomis    %t1, %src         ; CF: x < 2^63 or unordered
        cmovae    %tmp, %dst

**Contracts** (default MXCSR: round to nearest even, no FTZ/DAZ, exceptions masked):

* `u32ToFloat_spec`/`u64ToFloat_spec`: the low lane of `%xmm{dst}` becomes `C.Double.ofUInt32 n`
  (`ofUInt64`, and the `C.Single` forms for `float`) of the low 32 bits (all 64) of `src`, the
  correctly rounded value; bits 511:32 or 511:64 of `%zmm{dst}` are unchanged.
* `floatToU32_spec`/`floatToU64_spec`: `dst` gets a value defined for *every* input
  (`FloatWidth.toU32Bits`, `FloatWidth.toU64Bits`); when the C conversion is defined
  (`C.Double.toUInt32? x = some u`, …) that value is `u` (zero-extended to 64 bits for
  `uint32_t`): `toU32Bits_of_toUInt32?`, `toU64Bits_of_toUInt64?`. Outside it (C: undefined)
  the value is what the sequence computes, documented in `docs/ASM-x86_64.md`.
-/

open Kraken (WellFormedLayout)
open X86Asm.Feasibility.ConstPool (LegacyXmm)
open X86Asm.Feasibility.Float (legacyLow getLsbD_legacyLow legacyLow_lo)

@[expose] public section

namespace X86Asm.Builtin

open Regs

namespace FloatWidth

/-! As in `X86Asm.Builtin.MinMax`, these are on the register contents: a float lane is read with
`F32.ofBits`/`F64.ofBits` and written back with `toBits`, an integer register with
`Int64.ofBitVec`/`UInt32.ofBitVec`/`UInt64.ofBitVec` and `toBitVec`. -/

/-- `cvtsi2ss`/`cvtsi2sd` of a 64-bit integer. -/
def ofInt64 : (fw : FloatWidth) → BitVec 64 → BitVec fw.bits
  | .f32 => fun n => (X86Float.F32.ofInt64 (.ofBitVec n)).toBits
  | .f64 => fun n => (X86Float.F64.ofInt64 (.ofBitVec n)).toBits

/-- `cvttss2si`/`cvttsd2si` into a 64-bit register. -/
def cvtt64 : (fw : FloatWidth) → BitVec fw.bits → BitVec 64
  | .f32 => fun a => (X86Float.F32.cvtt64 (.ofBits a)).toBitVec
  | .f64 => fun a => (X86Float.F64.cvtt64 (.ofBits a)).toBitVec

/-- `subss`/`subsd`. -/
def sub : (fw : FloatWidth) → BitVec fw.bits → BitVec fw.bits → BitVec fw.bits
  | .f32 => fun a b => (X86Float.F32.sub (.ofBits a) (.ofBits b)).toBits
  | .f64 => fun a b => (X86Float.F64.sub (.ofBits a) (.ofBits b)).toBits

/-- C's `(float) n`/`(double) n` of a `uint32_t`. -/
def ofUInt32 : (fw : FloatWidth) → BitVec 32 → BitVec fw.bits
  | .f32 => fun n => (X86Float.C.Single.ofUInt32 (.ofBitVec n)).toBits
  | .f64 => fun n => (X86Float.C.Double.ofUInt32 (.ofBitVec n)).toBits

/-- C's `(float) n`/`(double) n` of a `uint64_t`. -/
def ofUInt64 : (fw : FloatWidth) → BitVec 64 → BitVec fw.bits
  | .f32 => fun n => (X86Float.C.Single.ofUInt64 (.ofBitVec n)).toBits
  | .f64 => fun n => (X86Float.C.Double.ofUInt64 (.ofBitVec n)).toBits

/-- C's `(uint32_t) x`, `none` where it is undefined. -/
def toUInt32? : (fw : FloatWidth) → BitVec fw.bits → Option UInt32
  | .f32 => fun x => X86Float.C.Single.toUInt32? (.ofBits x)
  | .f64 => fun x => X86Float.C.Double.toUInt32? (.ofBits x)

/-- C's `(uint64_t) x`, `none` where it is undefined. -/
def toUInt64? : (fw : FloatWidth) → BitVec fw.bits → Option UInt64
  | .f32 => fun x => X86Float.C.Single.toUInt64? (.ofBits x)
  | .f64 => fun x => X86Float.C.Double.toUInt64? (.ofBits x)

/-- What `floatToU32` leaves in the 64-bit destination, for every input: `cvtts2si`'s 64-bit
result (`u` zero-extended when `(uint32_t) x` is `u`). -/
abbrev toU32Bits (fw : FloatWidth) (x : BitVec fw.bits) : BitVec 64 := fw.cvtt64 x

/-- What `floatToU64` leaves in the destination, for every input: lean-hardware-float's model of
the compare-and-subtract sequence (`Consumer.f64ToU64With`/`f32ToU64With`) in the default
environment. -/
def toU64Bits : (fw : FloatWidth) → BitVec fw.bits → BitVec 64
  | .f32 => fun x => (X86Float.Consumer.f32ToU64With .nearestEven (.ofBits x)).1.toBitVec
  | .f64 => fun x => (X86Float.Consumer.f64ToU64With .nearestEven (.ofBits x)).1.toBitVec

/-- `2^63` in the format. -/
def two63 : (fw : FloatWidth) → BitVec fw.bits
  | .f32 => X86Float.Consumer.F32two63
  | .f64 => X86Float.Consumer.F64two63

/-- The immediate whose `bswap` is `2^63`'s bits. -/
def two63Imm : FloatWidth → Int64
  | .f32 => 0x5F
  | .f64 => 0xE043

end FloatWidth

/-! ## The code -/

/-- `cvtsi2ssq`/`cvtsi2sdq %src, %d`. -/
def cvtsi2sI (fw : FloatWidth) (d : RegMm) (src : Reg64) : _root_.Directive :=
  match fw with
  | .f32 => sse (.cvtsi2ss .W64 (.xmm d) (.reg (.low src .W64)))
  | .f64 => sse (.cvtsi2sd .W64 (.xmm d) (.reg (.low src .W64)))

/-- `cvttss2si`/`cvttsd2si %x, %dst` (64-bit destination). -/
def cvttI (fw : FloatWidth) (dst : Reg64) (x : RegMm) : _root_.Directive :=
  match fw with
  | .f32 => sse (.cvttss2si .W64 (.low dst .W64) (.avx (.xmm x)))
  | .f64 => sse (.cvttsd2si .W64 (.low dst .W64) (.avx (.xmm x)))

/-- `subss`/`subsd %x, %d`. -/
def subsI (fw : FloatWidth) (d x : RegMm) : _root_.Directive :=
  match fw with
  | .f32 => sse (.subss (.xmm d) (.avx (.xmm x)))
  | .f64 => sse (.subsd (.xmm d) (.avx (.xmm x)))

/-- `bswapl %r32` (`float`) or `bswapq %r` (`double`). -/
def bswapI (fw : FloatWidth) (r : Reg64) : _root_.Directive :=
  match fw with
  | .f32 => op .W32 (.bswap (.low r .W32))
  | .f64 => op .W64 (.bswap (.low r .W64))

/-- `movd %r32, %t` (`float`) or `movq %r, %t` (`double`). -/
def movInI (fw : FloatWidth) (t : RegMm) (r : Reg64) : _root_.Directive :=
  sse (.movIn fw.width (.xmm t) (.reg (.low r fw.width)))

/-- `movl %src32, %dst32`. -/
def movl (dst src : Reg64) : _root_.Directive :=
  op .W32 (.mov (.reg (.low dst .W32)) (.regOrMem (.reg (.low src .W32))))

/-- `uint32_t` to `float`/`double`. -/
def u32ToFloatProg (fw : FloatWidth) (dst : RegMm) (src tmp : Reg64) : _root_.Program :=
  [movl tmp src, cvtsi2sI fw dst tmp]

/-- `uint64_t` to `float`/`double`. -/
def u64ToFloatProg (fw : FloatWidth) (dst : RegMm) (src tmp : Reg64) (done : Kraken.Label) :
    _root_.Program :=
  [movl tmp src,
   op .W32 (.and (.reg (.low tmp .W32)) (.imm (.int64 1))),
   op .W64 (.add (.reg (.low tmp .W64)) (.regOrMem (.reg (.low tmp .W64)))),
   op .W64 (.or (.reg (.low tmp .W64)) (.regOrMem (.reg (.low src .W64)))),
   op .W64 (.shr (.reg (.low tmp .W64)) (.imm8 (.int64 1))),
   op .W64 (.test (.reg (.low src .W64)) (.regOrMem (.reg (.low src .W64)))),
   op .W64 (.cmovcc .ns (.low tmp .W64) (.reg (.low src .W64))),
   cvtsi2sI fw dst tmp,
   jccI .ns done,
   addsI fw dst dst,
   .label done]

/-- `float`/`double` to `uint32_t`. -/
def floatToU32Prog (fw : FloatWidth) (dst : Reg64) (src : RegMm) : _root_.Program :=
  [cvttI fw dst src]

/-- `float`/`double` to `uint64_t`. -/
def floatToU64Prog (fw : FloatWidth) (dst tmp : Reg64) (src t1 t2 : RegMm) : _root_.Program :=
  [op .W32 (.mov (.reg (.low tmp .W32)) (.imm (.int64 fw.two63Imm))),
   bswapI fw tmp,
   movInI fw t1 tmp,
   sse (.movaps (.avx (.xmm t2)) (.avx (.xmm src))),
   subsI fw t2 t1,
   cvttI fw tmp t2,
   op .W32 (.mov (.reg (.low dst .W32)) (.imm (.int64 0x80))),
   op .W64 (.bswap (.low dst .W64)),
   op .W64 (.xor (.reg (.low tmp .W64)) (.regOrMem (.reg (.low dst .W64)))),
   cvttI fw dst src,
   ucomis fw src t1,
   op .W64 (.cmovcc .nc (.low dst .W64) (.reg (.low tmp .W64)))]

/-! ## Steps, for both widths -/

theorem set64_set64 (r : Reg64s) (x : Reg64) (v v' : BitVec 64) :
    (r.set64 x v).set64 x v' = r.set64 x v' := by
  cases x <;> rfl

/-- `2^63` as the general-purpose register `floatToU64` builds it in. -/
abbrev FloatWidth.two63Reg (fw : FloatWidth) : BitVec 64 := fw.two63.zeroExtend 64

namespace Step

variable {p : _root_.Program} [WellFormedLayout p] {k : Nat} {post : MachineState → Prop}
  {s : MachineData}

theorem cvtsi2s {fw : FloatWidth} {d : RegMm} {src : Reg64} (hk : p[k]? = some (cvtsi2sI fw d src))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d) (fw.ofInt64 (s.regs.get64 src))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases fw
  · exact X86Asm.Step.cvtsi2ssq hk h
  · exact X86Asm.Step.cvtsi2sdq hk h

theorem cvtt {fw : FloatWidth} {dst : Reg64} {x : RegMm} (hk : p[k]? = some (cvttI fw dst x))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with regs := s.regs.set64 dst (fw.cvtt64 (lane s.zmms x fw.bits)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases fw
  · exact X86Asm.Step.cvttss2siq hk h
  · exact X86Asm.Step.cvttsd2siq hk h

theorem subs {fw : FloatWidth} {d x : RegMm} (hk : p[k]? = some (subsI fw d x))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (fw.sub (lane s.zmms d fw.bits) (lane s.zmms x fw.bits))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases fw
  · exact X86Asm.Step.scalar (n := .W32) (d := d) (x := x)
      (fun a b => (X86Float.F32.sub (.ofBits a) (.ofBits b)).toBits) hk
      (fun _ _ _ => rfl) h
  · exact X86Asm.Step.scalar (n := .W64) (d := d) (x := x)
      (fun a b => (X86Float.F64.sub (.ofBits a) (.ofBits b)).toBits) hk
      (fun _ _ _ => rfl) h

/-- The first three instructions of `floatToU64`: `2^63` into `%tmp` and the low lane of
`%t1` (bits 127:fw of `%xmm{t1}` cleared, 511:128 kept). -/
theorem two63 {fw : FloatWidth} {tmp : Reg64} {t1 : RegMm}
    (hk0 : p[k]? = some (op .W32 (.mov (.reg (.low tmp .W32)) (.imm (.int64 fw.two63Imm)))))
    (hk1 : p[k + 1]? = some (bswapI fw tmp)) (hk2 : p[k + 2]? = some (movInI fw t1 tmp))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := s.regs.set64 tmp fw.two63Reg,
          zmms := s.zmms.set512 t1 ((s.zmms.get512 t1).replaceLow (fw.two63.zeroExtend 128)) },
        p.toExecutable.addrOf (k + 3)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases fw
  · refine X86Asm.Step.movImm32 hk0 (X86Asm.Step.bswap32 hk1 (X86Asm.Step.movIn hk2 ?_))
    simp only [get64_set64_self, set64_set64]
    exact h
  · refine X86Asm.Step.movImm32 hk0 (X86Asm.Step.bswap64 hk1 (X86Asm.Step.movIn hk2 ?_))
    simp only [get64_set64_self, set64_set64]
    exact h

end Step

/-! ## The floating-point facts -/

theorem ofInt64_zeroExtend (fw : FloatWidth) (n : BitVec 32) :
    fw.ofInt64 (n.zeroExtend 64) = fw.ofUInt32 n := by
  cases fw
  · exact congrArg (·.1.toBits) (X86Float.Consumer.u32ToF32With_eq .nearestEven (.ofBitVec n))
  · exact congrArg (·.1.toBits) (X86Float.Consumer.u32ToF64With_eq .nearestEven (.ofBitVec n))

theorem not_le_of_msb_false {n : BitVec 64} (h : n.msb = false) :
    ¬(0x8000000000000000 : UInt64) ≤ UInt64.ofBitVec n := by
  have := BitVec.msb_eq_decide n
  rw [h] at this
  simp only [Nat.add_one_sub_one, Nat.reducePow, false_eq_decide_iff, Nat.not_le] at this
  rw [UInt64.le_iff_toNat_le]
  simp only [UInt64.reduceToNat, UInt64.toNat_ofBitVec, Nat.not_le]
  lia

theorem le_of_msb_true {n : BitVec 64} (h : n.msb = true) :
    (0x8000000000000000 : UInt64) ≤ UInt64.ofBitVec n := by
  have := BitVec.msb_eq_decide n
  rw [h] at this
  simp only [Nat.add_one_sub_one, Nat.reducePow, true_eq_decide_iff] at this
  rw [UInt64.le_iff_toNat_le]
  simp only [UInt64.reduceToNat, UInt64.toNat_ofBitVec]
  lia

theorem ofInt64_of_msb_false (fw : FloatWidth) {n : BitVec 64} (h : n.msb = false) :
    fw.ofInt64 n = fw.ofUInt64 n := by
  cases fw
  · have := X86Float.Consumer.u64ToF32_eq (.ofBitVec n)
    simp only [X86Float.Consumer.u64ToF32With, not_le_of_msb_false h, ↓reduceIte] at this
    exact congrArg IEEEFloat.F32.toBits this
  · have := X86Float.Consumer.u64ToF64_eq (.ofBitVec n)
    simp only [X86Float.Consumer.u64ToF64With, not_le_of_msb_false h, ↓reduceIte] at this
    exact congrArg IEEEFloat.F64.toBits this

/-- The halving `(n >> 1) | (n & 1)`, on `UInt64` and on the register's bits. -/
theorem halve_ofBitVec (n : BitVec 64) :
    (UInt64.ofBitVec n >>> 1 ||| (UInt64.ofBitVec n &&& (1 : UInt64))) =
      UInt64.ofBitVec ((n >>> 1) ||| (n &&& 1#64)) := by
  apply UInt64.toBitVec_inj.1
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftRight, UInt64.toBitVec_and,
    UInt64.toBitVec_one]
  rfl

theorem add_halve_of_msb (fw : FloatWidth) {n : BitVec 64} (h : n.msb = true) :
    fw.add (fw.ofInt64 ((n >>> 1) ||| (n &&& 1#64))) (fw.ofInt64 ((n >>> 1) ||| (n &&& 1#64))) =
      fw.ofUInt64 n := by
  cases fw
  · have := X86Float.Consumer.u64ToF32_eq (.ofBitVec n)
    simp only [X86Float.Consumer.u64ToF32With, le_of_msb_true h, ↓reduceIte,
      halve_ofBitVec] at this
    exact congrArg IEEEFloat.F32.toBits this
  · have := X86Float.Consumer.u64ToF64_eq (.ofBitVec n)
    simp only [X86Float.Consumer.u64ToF64With, le_of_msb_true h, ↓reduceIte,
      halve_ofBitVec] at this
    exact congrArg IEEEFloat.F64.toBits this

/-- `ucomis`'s carry flag: set exactly for "less than" and "unordered". -/
theorem cf_cmp {f : IEEEFloat.Format} (a b : IEEEFloat.Bits f) :
    (StatusFlags.ofRflags (BitVec.ofNat 64 (X86Float.SSE.rflags (IEEEFloat.Spec.cmp f a b)))).cf =
      (IEEEFloat.Spec.cmp f a b == .lt || IEEEFloat.Spec.cmp f a b == .unordered) := by
  cases IEEEFloat.Spec.cmp f a b <;> decide

theorem sel_generic {f : IEEEFloat.Format} (c x : IEEEFloat.Bits f) (A B : BitVec 64) :
    (if (!(StatusFlags.ofRflags (BitVec.ofNat 64 (X86Float.SSE.rflags (IEEEFloat.Spec.cmp f x c)))).cf) = true
      then A else B) =
    (if (IEEEFloat.Spec.cmp f x c == .lt || IEEEFloat.Spec.cmp f x c == .unordered) = true
      then B else A) := by
  cases IEEEFloat.Spec.cmp f x c <;> rfl

theorem toU64_f32 (x : BitVec 32) :
    (if CondCode.nc.interp (StatusFlags.ofRflags
        (X86Float.F32.cmpRflags (.ofBits x) (.ofBits X86Float.Consumer.F32two63)).toBitVec) then
      (X86Float.F32.cvtt64 (X86Float.F32.sub (.ofBits x) (.ofBits X86Float.Consumer.F32two63))).toBitVec ^^^
        X86Float.Consumer.signBit64
    else (X86Float.F32.cvtt64 (.ofBits x)).toBitVec) =
      (X86Float.Consumer.f32ToU64With .nearestEven (.ofBits x)).1.toBitVec := by
  have e : CondCode.nc.interp (StatusFlags.ofRflags
      (X86Float.F32.cmpRflags (.ofBits x) (.ofBits X86Float.Consumer.F32two63)).toBitVec) =
      !(X86Float.F32.cmp (.ofBits x) (.ofBits X86Float.Consumer.F32two63) == .lt ||
        X86Float.F32.cmp (.ofBits x) (.ofBits X86Float.Consumer.F32two63) == .unordered) := by
    show (!(StatusFlags.ofRflags
      (BitVec.ofNat 64 (X86Float.SSE.rflags (X86Float.F32.cmp (.ofBits x) (.ofBits X86Float.Consumer.F32two63))))).cf) = _
    cases X86Float.F32.cmp (.ofBits x) (.ofBits X86Float.Consumer.F32two63) <;> rfl
  have hcomi : (X86Float.F32.comi (.ofBits x) (.ofBits X86Float.Consumer.F32two63)).1 =
      X86Float.F32.cmp (.ofBits x) (.ofBits X86Float.Consumer.F32two63) := rfl
  unfold X86Float.Consumer.f32ToU64With
  simp only [hcomi]
  rw [e]
  cases (X86Float.F32.cmp (.ofBits x) (.ofBits X86Float.Consumer.F32two63) == .lt ||
    X86Float.F32.cmp (.ofBits x) (.ofBits X86Float.Consumer.F32two63) == .unordered) <;> rfl

theorem toU64_f64 (x : BitVec 64) :
    (if CondCode.nc.interp (StatusFlags.ofRflags
        (X86Float.F64.cmpRflags (.ofBits x) (.ofBits X86Float.Consumer.F64two63)).toBitVec) then
      (X86Float.F64.cvtt64 (X86Float.F64.sub (.ofBits x) (.ofBits X86Float.Consumer.F64two63))).toBitVec ^^^
        X86Float.Consumer.signBit64
    else (X86Float.F64.cvtt64 (.ofBits x)).toBitVec) =
      (X86Float.Consumer.f64ToU64With .nearestEven (.ofBits x)).1.toBitVec := by
  have e : CondCode.nc.interp (StatusFlags.ofRflags
      (X86Float.F64.cmpRflags (.ofBits x) (.ofBits X86Float.Consumer.F64two63)).toBitVec) =
      !(X86Float.F64.cmp (.ofBits x) (.ofBits X86Float.Consumer.F64two63) == .lt ||
        X86Float.F64.cmp (.ofBits x) (.ofBits X86Float.Consumer.F64two63) == .unordered) := by
    show (!(StatusFlags.ofRflags
      (BitVec.ofNat 64 (X86Float.SSE.rflags (X86Float.F64.cmp (.ofBits x) (.ofBits X86Float.Consumer.F64two63))))).cf) = _
    cases X86Float.F64.cmp (.ofBits x) (.ofBits X86Float.Consumer.F64two63) <;> rfl
  have hcomi : (X86Float.F64.comi (.ofBits x) (.ofBits X86Float.Consumer.F64two63)).1 =
      X86Float.F64.cmp (.ofBits x) (.ofBits X86Float.Consumer.F64two63) := rfl
  unfold X86Float.Consumer.f64ToU64With
  simp only [hcomi]
  rw [e]
  cases (X86Float.F64.cmp (.ofBits x) (.ofBits X86Float.Consumer.F64two63) == .lt ||
    X86Float.F64.cmp (.ofBits x) (.ofBits X86Float.Consumer.F64two63) == .unordered) <;> rfl

/-- The final `cmovae` of `floatToU64` selects lean-hardware-float's model of the sequence. -/
theorem toU64Bits_eq (fw : FloatWidth) (x : BitVec fw.bits) :
    (if CondCode.nc.interp (StatusFlags.ofRflags (fw.cmpRflags x fw.two63)) then
        fw.cvtt64 (fw.sub x fw.two63) ^^^
          Builtin.byteSwap .w64 (((0x80 : Int64).toBitVec.setWidth 32).zeroExtend 64)
      else fw.cvtt64 x) = fw.toU64Bits x := by
  have hk : Builtin.byteSwap .w64 (((0x80 : Int64).toBitVec.setWidth 32).zeroExtend 64) =
      X86Float.Consumer.signBit64 := by decide
  rw [hk]
  cases fw
  · exact toU64_f32 x
  · exact toU64_f64 x

/-- `(uint64_t) x`, when defined, is what `floatToU64` computes. -/
theorem toU64Bits_of_toUInt64? (fw : FloatWidth) {x : BitVec fw.bits} {u : UInt64}
    (h : fw.toUInt64? x = some u) : fw.toU64Bits x = u.toBitVec := by
  cases fw
  · exact congrArg UInt64.toBitVec (X86Float.Consumer.f32ToU64With_of_toUInt64? .nearestEven h).1
  · exact congrArg UInt64.toBitVec (X86Float.Consumer.f64ToU64With_of_toUInt64? .nearestEven h).1

theorem cvtt64_of_u32 {f : IEEEFloat.Format} {a : IEEEFloat.Bits f} {u : UInt32}
    (h : (IEEEFloat.Spec.toInt? f 0 (2 ^ 32 - 1) a).map (fun t => UInt32.ofNat t.toNat) = some u) :
    (IEEEFloat.Spec.toInt X86Float.x86Policy f .towardZero true 64 a).1 = u.toBitVec.zeroExtend 64 := by
  cases ht : IEEEFloat.Spec.toInt? f 0 (2 ^ 32 - 1) a with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2, h3, h4⟩ := (X86Float.SSE.toInt?_eq_some_iff _ _ _ _).mp ht
    have hs : IEEEFloat.Spec.toInt? f (X86Float.SSE.cvttLo 64) (X86Float.SSE.cvttHi 64) a =
        some t :=
      (X86Float.SSE.toInt?_eq_some_iff _ _ _ _).mpr ⟨h1, h2, by unfold X86Float.SSE.cvttLo; omega,
        by unfold X86Float.SSE.cvttHi; omega⟩
    rw [X86Float.SSE.cvtt_of_toInt?_some 64 hs]
    obtain ⟨m, rfl⟩ : ∃ m : Nat, t = m := ⟨t.toNat, (Int.toNat_of_nonneg h3).symm⟩
    have hm : m < 2 ^ 32 := by omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.ofInt_natCast, Int.toNat_natCast, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
      UInt32.toNat_toBitVec, UInt32.toNat_ofNat_of_lt' (show m < UInt32.size from hm)]

/-- `(uint32_t) x`, when defined, is what `floatToU32` computes (zero-extended). -/
theorem toU32Bits_of_toUInt32? (fw : FloatWidth) {x : BitVec fw.bits} {u : UInt32}
    (h : fw.toUInt32? x = some u) : fw.toU32Bits x = u.toBitVec.zeroExtend 64 := by
  cases fw
  · exact cvtt64_of_u32 (f := IEEEFloat.Format.binary32) h
  · exact cvtt64_of_u32 (f := IEEEFloat.Format.binary64) h

/-- The halving step: `((n & 1) << 1 | n) >> 1` is `(n >> 1) | (n & 1)`. -/
theorem halve (n : BitVec 64) :
    ((((n.setWidth 32).zeroExtend 64).setWidth 32 &&& (1 : Int64).toBitVec.setWidth 32).zeroExtend 64 +
        (((n.setWidth 32).zeroExtend 64).setWidth 32 &&& (1 : Int64).toBitVec.setWidth 32).zeroExtend 64 |||
      n) >>> 1 = (n >>> 1) ||| (n &&& 1#64) := by
  generalize hz : (((n.setWidth 32).zeroExtend 64).setWidth 32 &&&
    (1 : Int64).toBitVec.setWidth 32).zeroExtend 64 = z
  have hz1 : z = n &&& 1#64 := by
    subst hz
    have e : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
    rw [e]
    ext i hi
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      BitVec.getElem_and, BitVec.getLsbD_one, BitVec.getElem_one]
    by_cases h0 : i = 0 <;> simp [h0]
  have hzz : z + z = z <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [hzz, hz1]
  ext i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getElem_or, BitVec.getElem_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_one,
    BitVec.getElem_one]
  by_cases h0 : i = 0 <;> simp [h0, Bool.or_comm]

/-! ## The contracts -/

/-- What `u32ToFloat` changes: `tmp` and `dst`. -/
def u32ToFloatClobbers (dst : RegMm) (tmp : Reg64) : Clobbers := { gprs := [tmp], vecs := [dst] }

/-- What `u64ToFloat` changes: `tmp`, `dst` and the status flags. -/
def u64ToFloatClobbers (dst : RegMm) (tmp : Reg64) : Clobbers :=
  { gprs := [tmp], vecs := [dst], flags := true }

/-- What `floatToU32` changes: `dst`. -/
def floatToU32Clobbers (dst : Reg64) : Clobbers := { gprs := [dst] }

/-- What `floatToU64` changes: `dst`, `tmp`, `t1`, `t2` and the status flags. -/
def floatToU64Clobbers (dst tmp : Reg64) (t1 t2 : RegMm) : Clobbers :=
  { gprs := [tmp, dst], vecs := [t1, t2], flags := true }

theorem u32ToFloat_spec (fw : FloatWidth) (dst : RegMm) (src tmp : Reg64)
    [WellFormedLayout (u32ToFloatProg fw dst src tmp)] :
    FragmentSpec (u32ToFloatProg fw dst src tmp) (fun _ => True)
      (fun s s' =>
        (s'.zmms.get512 dst = legacyLow (s.zmms.get512 dst)
            (fw.ofUInt32 ((s.regs.get64 src).setWidth 32)) ∧ s'.dmem = s.dmem) ∧
        (u32ToFloatClobbers dst tmp).Agree s s') := by
  intro s _
  change Eventually (step1 (u32ToFloatProg fw dst src tmp).toExecutable) _
    ⟨s, (u32ToFloatProg fw dst src tmp).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine X86Asm.Step.movRR32 rfl (Step.cvtsi2s rfl (.done _ ⟨rfl, ⟨?_, rfl⟩, fun r hr => ?_,
    fun v hv => ?_, fun _ => rfl, fun _ => rfl, rfl, rfl⟩))
  · simp only [get512_set512_self, get64_set64_self, ofInt64_zeroExtend]
  · exact get64_set64_ne _ _ (by simpa [u32ToFloatClobbers] using hr)
  · exact get512_set512_ne _ _ (by simpa [u32ToFloatClobbers] using hv)

theorem u64ToFloat_spec (fw : FloatWidth) (dst : RegMm) (src tmp : Reg64) (done : Kraken.Label)
    (hts : tmp ≠ src) [WellFormedLayout (u64ToFloatProg fw dst src tmp done)] :
    FragmentSpec (u64ToFloatProg fw dst src tmp done) (fun _ => True)
      (fun s s' =>
        (s'.zmms.get512 dst = legacyLow (s.zmms.get512 dst) (fw.ofUInt64 (s.regs.get64 src)) ∧
          s'.dmem = s.dmem) ∧
        (u64ToFloatClobbers dst tmp).Agree s s') := by
  intro s _
  change Eventually (step1 (u64ToFloatProg fw dst src tmp done).toExecutable) _
    ⟨s, (u64ToFloatProg fw dst src tmp done).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  have hdone : @Kraken.Labels.label! (u64ToFloatProg fw dst src tmp done).toExecutable.labels
      done = (u64ToFloatProg fw dst src tmp done).toExecutable.addrOf 10 :=
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf
      (by cases fw <;> simp [u64ToFloatProg, movl, cvtsi2sI, jccI, addsI, sse, op,
        List.findIdx?_cons, Kraken.Directive.isLabel]))
  have hst := hts.symm
  have hb := fw.bits_le
  refine X86Asm.Step.movRR32 rfl (X86Asm.Step.andImm32 rfl fun _ => X86Asm.Step.addRR64 rfl
    fun _ => X86Asm.Step.orRR64 rfl fun _ => X86Asm.Step.shr1 rfl fun _ =>
    X86Asm.Step.testRR64 rfl fun _ => X86Asm.Step.cmov rfl (Step.cvtsi2s rfl
    (X86Asm.Step.jcc rfl (fun hj => ?_) (fun hj => ?_))))
  all_goals
    simp only [get64_set64_self, get64_set64_ne _ _ hst, set64_set64, mergeLow,
      BitVec.setWidth_eq, halve] at hj ⊢
    simp only [CondCode.interp, X86Asm.Step.testFlags, StatusFlags.from_result, BitVec.and_self,
      Bool.not_eq_true', Bool.not_eq_false'] at hj ⊢
  · -- Top bit clear: the signed conversion of `n`.
    rw [hdone]
    refine X86Asm.Step.label rfl (.done _ ⟨rfl, ⟨?_, rfl⟩, fun r hr => ?_, fun v hv => ?_,
      fun h => Bool.noConfusion h, fun _ => rfl, rfl, rfl⟩)
    · simp only [hj, ↓reduceIte, get512_set512_self, ofInt64_of_msb_false fw hj]
    · simp only [get64_set64_ne _ _ (show r ≠ tmp by simpa [u64ToFloatClobbers] using hr)]
    · exact get512_set512_ne _ _ (by simpa [u64ToFloatClobbers] using hv)
  · -- Top bit set: the halved value, converted, then doubled.
    refine Step.adds rfl (X86Asm.Step.label rfl (.done _ ⟨rfl, ⟨?_, rfl⟩, fun r hr => ?_,
      fun v hv => ?_, fun h => Bool.noConfusion h, fun _ => rfl, rfl, rfl⟩))
    · simp only [hj, Bool.true_eq_false, ↓reduceIte,
        get512_set512_self, lane, lane_legacyLow _ _ hb, legacyLow_legacyLow _ _ _ hb]
      rw [add_halve_of_msb fw hj]
    · simp only [get64_set64_ne _ _ (show r ≠ tmp by simpa [u64ToFloatClobbers] using hr)]
    · simp only [get512_set512_ne _ _ (show v ≠ dst by simpa [u64ToFloatClobbers] using hv)]

theorem floatToU32_spec (fw : FloatWidth) (dst : Reg64) (src : RegMm)
    [WellFormedLayout (floatToU32Prog fw dst src)] :
    FragmentSpec (floatToU32Prog fw dst src) (fun _ => True)
      (fun s s' =>
        (s'.regs.get64 dst = fw.toU32Bits (lane s.zmms src fw.bits) ∧ s'.dmem = s.dmem) ∧
        (floatToU32Clobbers dst).Agree s s') := by
  intro s _
  change Eventually (step1 (floatToU32Prog fw dst src).toExecutable) _
    ⟨s, (floatToU32Prog fw dst src).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine Step.cvtt rfl (.done _ ⟨rfl, ⟨get64_set64_self .., rfl⟩, fun r hr => ?_,
    fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩)
  exact get64_set64_ne _ _ (by simpa [floatToU32Clobbers] using hr)

theorem floatToU64_spec (fw : FloatWidth) (dst tmp : Reg64) (src t1 t2 : RegMm)
    (hdt : dst ≠ tmp) (h12 : t1 ≠ t2) (h1s : t1 ≠ src) (h2s : t2 ≠ src)
    [WellFormedLayout (floatToU64Prog fw dst tmp src t1 t2)] :
    FragmentSpec (floatToU64Prog fw dst tmp src t1 t2) (fun _ => True)
      (fun s s' =>
        (s'.regs.get64 dst = fw.toU64Bits (lane s.zmms src fw.bits) ∧ s'.dmem = s.dmem) ∧
        (floatToU64Clobbers dst tmp t1 t2).Agree s s') := by
  intro s _
  change Eventually (step1 (floatToU64Prog fw dst tmp src t1 t2).toExecutable) _
    ⟨s, (floatToU64Prog fw dst tmp src t1 t2).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  have hb := fw.bits_le
  have h21 := h12.symm
  have hs1 := h1s.symm
  have hs2 := h2s.symm
  have htd := hdt.symm
  refine Step.two63 rfl rfl rfl (X86Asm.Step.movaps rfl (Step.subs rfl (Step.cvtt rfl
    (X86Asm.Step.movImm32 rfl (X86Asm.Step.bswap64 rfl (X86Asm.Step.xorRR64 rfl fun _ =>
    Step.cvtt rfl (Step.ucomis rfl (X86Asm.Step.cmov rfl (.done _ ⟨rfl, ⟨?_, rfl⟩,
    fun r hr => ?_, fun v hv => ?_, fun h => Bool.noConfusion h, fun _ => rfl, rfl, rfl⟩)))))))))
  · simp only [get64_set64_self, get64_set64_ne _ _ htd, mergeLow,
      BitVec.setWidth_eq, lane, get512_set512_self, get512_set512_ne _ _ h21,
      get512_set512_ne _ _ h12, get512_set512_ne _ _ hs1, get512_set512_ne _ _ hs2,
      lane_legacyLow _ _ hb, lane_movaps _ _ _ hb, extract_replaceLow _ _ _ hb]
    have h2 : (BitVec.zeroExtend 128 fw.two63).extractLsb' 0 fw.bits = fw.two63 := by
      cases fw <;> rfl
    rw [h2]
    exact toU64Bits_eq fw _
  · obtain ⟨h1, h2⟩ := not_mem_pair (by simpa [floatToU64Clobbers] using hr)
    simp only [get64_set64_ne _ _ h1, get64_set64_ne _ _ h2]
  · obtain ⟨h1, h2⟩ := not_mem_pairMm (by simpa [floatToU64Clobbers] using hv)
    simp only [get512_set512_ne _ _ h1, get512_set512_ne _ _ h2]

/-! ## The fragments -/

/-- **`(float)`/`(double)` of a `uint32_t`**: the low 32 bits of `src` converted into the low
lane of `%xmm{dst}`, with the scratch register `tmp`. -/
def u32ToFloatVerified (fw : FloatWidth) (dst : LegacyXmm) (src tmp : Reg64) :
    Verified Unit where
  prog := u32ToFloatProg fw dst.1 src tmp
  clobbers := u32ToFloatClobbers dst.1 tmp
  pre _ _ _ := True
  post _ _ s s' := s'.zmms.get512 dst.1 = legacyLow (s.zmms.get512 dst.1)
      (fw.ofUInt32 ((s.regs.get64 src).setWidth 32)) ∧ s'.dmem = s.dmem
  closed := closed_of_nil (by cases fw <;> rfl)
  spec l _ := @u32ToFloat_spec fw dst.1 src tmp l

/-- **`(float)`/`(double)` of a `uint64_t`** in `src`, into the low lane of `%xmm{dst}`, with
the scratch register `tmp ≠ src` and the fresh local label `done`. -/
def u64ToFloatVerified (fw : FloatWidth) (dst : LegacyXmm) (src tmp : Reg64)
    (done : Kraken.Label) (h : tmp ≠ src) : Verified Unit where
  prog := u64ToFloatProg fw dst.1 src tmp done
  clobbers := u64ToFloatClobbers dst.1 tmp
  pre _ _ _ := True
  post _ _ s s' := s'.zmms.get512 dst.1 = legacyLow (s.zmms.get512 dst.1)
      (fw.ofUInt64 (s.regs.get64 src)) ∧ s'.dmem = s.dmem
  closed := by
    show _root_.Program.usedLabels _ ⊆ _
    have hu : (u64ToFloatProg fw dst.1 src tmp done).usedLabels = [done] := by
      cases fw <;> rfl
    have hl : Kraken.Program.labels (u64ToFloatProg fw dst.1 src tmp done) = [done] := by
      cases fw <;> rfl
    rw [hu, hl]
    exact List.Subset.refl _
  spec l _ := @u64ToFloat_spec fw dst.1 src tmp done h l

/-- **`(uint32_t)` of a `float`/`double`** in the low lane of `%xmm{src}`, into `dst` (all 64
bits: see `FloatWidth.toU32Bits`). -/
def floatToU32Verified (fw : FloatWidth) (dst : Reg64) (src : LegacyXmm) : Verified Unit where
  prog := floatToU32Prog fw dst src.1
  clobbers := floatToU32Clobbers dst
  pre _ _ _ := True
  post _ _ s s' := s'.regs.get64 dst = fw.toU32Bits (lane s.zmms src.1 fw.bits) ∧
    s'.dmem = s.dmem
  closed := closed_of_nil (by cases fw <;> rfl)
  spec l _ := @floatToU32_spec fw dst src.1 l

/-- **`(uint64_t)` of a `float`/`double`** in the low lane of `%xmm{src}`, into `dst` (see
`FloatWidth.toU64Bits`), with the scratch registers `tmp ≠ dst` and `t1`, `t2` (distinct from
each other and from `src`). -/
def floatToU64Verified (fw : FloatWidth) (dst tmp : Reg64) (src t1 t2 : LegacyXmm)
    (hdt : dst ≠ tmp) (h12 : t1.1 ≠ t2.1) (h1s : t1.1 ≠ src.1) (h2s : t2.1 ≠ src.1) :
    Verified Unit where
  prog := floatToU64Prog fw dst tmp src.1 t1.1 t2.1
  clobbers := floatToU64Clobbers dst tmp t1.1 t2.1
  pre _ _ _ := True
  post _ _ s s' := s'.regs.get64 dst = fw.toU64Bits (lane s.zmms src.1 fw.bits) ∧
    s'.dmem = s.dmem
  closed := closed_of_nil (by cases fw <;> rfl)
  spec l _ := @floatToU64_spec fw dst tmp src.1 t1.1 t2.1 hdt h12 h1s h2s l

/-- `u32ToFloatVerified`, checking that `tmp` is not `%rsp`. -/
def u32ToFloat (fw : FloatWidth) (dst : LegacyXmm) (src tmp : Reg64) :
    Except String (Verified Unit) :=
  if tmp = .rsp then .error "u32ToFloat: the scratch register is %rsp"
  else .ok (u32ToFloatVerified fw dst src tmp)

/-- `u64ToFloatVerified`, checking that `tmp` is not `%rsp` and differs from `src`. -/
def u64ToFloat (fw : FloatWidth) (dst : LegacyXmm) (src tmp : Reg64) (done : Kraken.Label) :
    Except String (Verified Unit) :=
  if tmp = .rsp then .error "u64ToFloat: the scratch register is %rsp"
  else if h : tmp ≠ src then .ok (u64ToFloatVerified fw dst src tmp done h)
  else .error "u64ToFloat: the scratch register is the source"

/-- `floatToU32Verified`, checking that `dst` is not `%rsp`. -/
def floatToU32 (fw : FloatWidth) (dst : Reg64) (src : LegacyXmm) :
    Except String (Verified Unit) :=
  if dst = .rsp then .error "floatToU32: the destination is %rsp"
  else .ok (floatToU32Verified fw dst src)

/-- `floatToU64Verified`, checking its side conditions (and that neither `dst` nor `tmp` is
`%rsp`). -/
def floatToU64 (fw : FloatWidth) (dst tmp : Reg64) (src t1 t2 : LegacyXmm) :
    Except String (Verified Unit) :=
  if dst = .rsp then .error "floatToU64: the destination is %rsp"
  else if tmp = .rsp then .error "floatToU64: the scratch register is %rsp"
  else if hdt : dst ≠ tmp then
    if h12 : t1.1 ≠ t2.1 then
      if h1s : t1.1 ≠ src.1 then
        if h2s : t2.1 ≠ src.1 then .ok (floatToU64Verified fw dst tmp src t1 t2 hdt h12 h1s h2s)
        else .error "floatToU64: the second vector scratch register is the source"
      else .error "floatToU64: the first vector scratch register is the source"
    else .error "floatToU64: the two vector scratch registers are the same"
  else .error "floatToU64: the scratch register is the destination"

end X86Asm.Builtin
