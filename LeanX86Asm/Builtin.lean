/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Verified
import Kraken.X64.Parser

/-!
# Builtins: the code

The instruction sequences of the integer builtins and `trap`. Their contracts are in
`LeanX86Asm.Builtin.Spec` (`bswapVerified`, `clzVerified`, …) and `docs/ASM.md`
("Builtins").

* `bswap w r`: byte swap of the low `w` bits of `r` in place. 16 bits: `rolw $8, %r16` (Kraken
  leaves a 16-bit `bswap` undefined, as the SDM does); 32 and 64 bits: `bswap`.
* `clzLzcnt`/`ctzTzcnt`: one `lzcnt`/`tzcnt` (CPU features `lzcnt` and `bmi1`).
* `clzBsr`/`ctzBsf`: the baseline forms, with a scratch register `tmp`:

      clz:  bsr %src, %dst; movl $(2w-1), %tmp32; cmovz %tmp, %dst; xor $(w-1), %dst
      ctz:  bsf %src, %dst; movl $w, %tmp32; cmovz %tmp, %dst

  `bsr`/`bsf` set ZF exactly when the source is zero; `mov` leaves the flags alone, so the
  `cmovz` sees them. The source is read first, so it may be `dst` or `tmp`; `tmp` must differ
  from `dst`.
* `trap`: `ud2`.

The operand width of `cmov`, the bit scans and the counts is 16, 32 or 64 bits (`OpWidth`):
none of them has an 8-bit form.
-/

open Kraken.X64.Parser

@[expose] public section

namespace LeanX86Asm

/-- The operand widths of `cmov`, `bsf`/`bsr`, `lzcnt`/`tzcnt` (and of the byte swaps here):
16, 32 or 64 bits. -/
inductive OpWidth where
  | w16 | w32 | w64
  deriving DecidableEq, Repr, Inhabited

namespace OpWidth

/-- Kraken's width. -/
@[reducible] def toWidth : OpWidth → Width
  | .w16 => .W16 | .w32 => .W32 | .w64 => .W64

/-- The number of bits. -/
@[reducible] def bits (w : OpWidth) : Nat := w.toWidth.bits

def all : List OpWidth := [.w16, .w32, .w64]

end OpWidth

/-- The 64-bit value of a register after an instruction with a `w`-bit destination writes `v`
to it, `old` being its value before (as Kraken's `Reg64s.set` does it): a 64-bit write replaces
the register, a 32-bit write zero-extends, and 16- and 8-bit writes keep bits 63:w. -/
def mergeLow : (w : Width) → BitVec 64 → BitVec w.bits → BitVec 64
  | .W64, _, v => v
  | .W32, _, v => v.zeroExtend 64
  | .W16, old, v => old.replaceLow v
  | .W8, old, v => old.replaceLow v

/-- The low `w` bits of a 64-bit register value. -/
abbrev lowBits (w : OpWidth) (x : BitVec 64) : BitVec w.bits := x.setWidth w.bits

namespace Builtin

/-- The bytes of `x` in reverse order (`__builtin_bswap16/32/64`). In `++`, the left operand is
the most significant part: the result's top byte is `x`'s lowest. -/
def byteSwap : (w : OpWidth) → BitVec w.bits → BitVec w.bits
  | .w16, x => x.extractLsb' 0 8 ++ x.extractLsb' 8 8
  | .w32, x => x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8
  | .w64, x => x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++
      x.extractLsb' 24 8 ++ x.extractLsb' 32 8 ++ x.extractLsb' 40 8 ++ x.extractLsb' 48 8 ++
      x.extractLsb' 56 8

/-- A register-to-register instruction at 64-bit address size, without `lock`. -/
def op (w : Width) (o : Operation w) : Directive := .instr (.regular .W64 w o false)

/-- `%r` at width `w`. -/
abbrev reg (w : OpWidth) (r : Reg64) : Reg w.toWidth := .low r w.toWidth

/-- Byte swap of the low `w` bits of `r`, in place. -/
def bswapProg (w : OpWidth) (r : Reg64) : _root_.Program :=
  match w with
  | .w16 => [op .W16 (.rol (.reg (.low r .W16)) (.imm8 (.int64 8)))]
  | .w32 => [op .W32 (.bswap (.low r .W32))]
  | .w64 => [op .W64 (.bswap (.low r .W64))]

/-- `lzcnt %src, %dst` at width `w`. -/
def clzLzcntProg (w : OpWidth) (dst src : Reg64) : _root_.Program :=
  [op w.toWidth (.lzcnt (reg w dst) (.reg (reg w src)))]

/-- `tzcnt %src, %dst` at width `w`. -/
def ctzTzcntProg (w : OpWidth) (dst src : Reg64) : _root_.Program :=
  [op w.toWidth (.tzcnt (reg w dst) (.reg (reg w src)))]

/-- `bsr %src, %dst; movl $(2w-1), %tmp32; cmovz %tmp, %dst; xor $(w-1), %dst`. -/
def clzBsrProg (w : OpWidth) (dst src tmp : Reg64) : _root_.Program :=
  [op w.toWidth (.bsr (reg w dst) (.reg (reg w src))),
   op .W32 (.mov (.reg (.low tmp .W32)) (.imm (.int64 (.ofNat (2 * w.bits - 1))))),
   op w.toWidth (.cmovcc .z (reg w dst) (.reg (reg w tmp))),
   op w.toWidth (.xor (.reg (reg w dst)) (.imm (.int64 (.ofNat (w.bits - 1)))))]

/-- `bsf %src, %dst; movl $w, %tmp32; cmovz %tmp, %dst`. -/
def ctzBsfProg (w : OpWidth) (dst src tmp : Reg64) : _root_.Program :=
  [op w.toWidth (.bsf (reg w dst) (.reg (reg w src))),
   op .W32 (.mov (.reg (.low tmp .W32)) (.imm (.int64 (.ofNat w.bits)))),
   op w.toWidth (.cmovcc .z (reg w dst) (.reg (reg w tmp)))]

/-- `ud2`. -/
def trapProg : _root_.Program := ⸨prog| ud2 ⸩

end Builtin

end LeanX86Asm
