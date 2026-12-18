/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Program.CodeModel

/-!
# Builtins: the code (AArch64)

The instruction sequences of the integer builtins and `trap`, x86-64's `X86Asm.Builtin` on
AArch64. Their contracts are in `AArch64Asm.Builtin.Spec` (the `Verified` fragments `bswap`,
`clz` and `ctz`, and the terminal `trapTerminal`).

| Block | Code |
|---|---|
| `bswap .w16 dst src` | `rev16 wd, wn; and wd, wd, #0xffff` |
| `bswap .w32` / `.w64` | `rev wd, wn` / `rev xd, xn` |
| `clz .w32` / `.w64` | `clz wd, wn` / `clz xd, xn` |
| `clz .w16` | `lsl wd, wn, #16; orr wd, wd, #0x8000; clz wd, wd` |
| `ctz .w32` / `.w64` | `rbit; clz` |
| `ctz .w16` | `orr wd, wn, #0x10000; rbit wd, wd; clz wd, wd` |
| `trap` | `brk #0x3e8` |

`clz` and `ctz` are defined at zero, as the operand width (PLAN, *Builtins*). AArch64's `clz` is
itself defined at zero (the register width), so the 32- and 64-bit forms are one instruction and
`ctz` is `clz` of the bit reversal. At 16 bits there is no 16-bit register: `clz` shifts the
halfword to the top of a W register and sets bit 15 below it, so a zero halfword counts 16;
`ctz` sets bit 16 above the halfword, so a zero halfword counts 16 as well. The `lsl` is Kraken's
`ubfm` alias (`ubfm wd, wn, #16, #15`), and prints in that form.

Every result is **zero-extended** to 64 bits: the code writes `dst` as a W or X register, and the
16-bit `bswap` clears bits 31:16 with its `and` (bits 63:32 by the W write). x86-64's `bswap`
keeps the register's bits 63:16 at 16 bits (`rolw`, `X86Asm.mergeLow`); that difference is a
`differs:` row of `tests/parity.txt`. The sources are read before `dst` is written, so `src` may be
`dst`. None of the sequences reads or writes NZCV, memory or `sp`.

`brk #0x3e8` is GCC's `__builtin_trap()`; Linux delivers `SIGTRAP` for it. In Kraken's semantics its
effect is the breakpoint exception, for which no step exists (`AArch64Asm.Step.brk_stuck`).
-/

@[expose] public section

open Kraken.AArch64

namespace AArch64Asm

open Emit (ins)

/-- The operand widths of the builtins: 16, 32 or 64 bits. -/
inductive OpWidth where
  | w16 | w32 | w64
  deriving DecidableEq, Repr, Inhabited

namespace OpWidth

/-- The number of bits. -/
@[reducible] def bits : OpWidth → Nat
  | .w16 => 16 | .w32 => 32 | .w64 => 64

/-- The register width the code uses: W for 16 and 32 bits, X for 64. -/
@[reducible] def reg : OpWidth → RegWidth
  | .w16 => .W32 | .w32 => .W32 | .w64 => .W64

def all : List OpWidth := [.w16, .w32, .w64]

theorem bits_le (w : OpWidth) : w.bits ≤ 64 := by cases w <;> decide

end OpWidth

/-- `x_r` (`w_r`) as a register-or-zero operand at width `w`. -/
@[reducible] def rz (w : RegWidth) (r : XReg) : RegOrZr w := .low (.reg r) w

/-- `x_r` (`w_r`) as a register-or-`sp` operand at width `w`. -/
@[reducible] def rsp (w : RegWidth) (r : XReg) : RegOrSp w := .low (.reg r) w

/-- The low `n` bits of a register. -/
abbrev lowBits (n : Nat) (x : UInt64) : BitVec n := x.toBitVec.setWidth n

namespace Builtin

/-- The bytes of `x` in reverse order (`__builtin_bswap16/32/64`). In `++`, the left operand is
the most significant part: the result's top byte is `x`'s lowest. -/
def byteSwap : (w : OpWidth) → BitVec w.bits → BitVec w.bits
  | .w16, x => x.extractLsb' 0 8 ++ x.extractLsb' 8 8
  | .w32, x => x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8
  | .w64, x => x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++
      x.extractLsb' 24 8 ++ x.extractLsb' 32 8 ++ x.extractLsb' 40 8 ++ x.extractLsb' 48 8 ++
      x.extractLsb' 56 8

/-- Byte swap of the low `w` bits of `src` into `dst`, zero-extended. -/
def bswapProg (w : OpWidth) (dst src : XReg) : Code :=
  match w with
  | .w16 => [ins (.REV16 (rz .W32 dst) (rz .W32 src)),
      ins (.AND_i (rsp .W32 dst) (rz .W32 dst) (.int64 0xffff))]
  | .w32 => [ins (.REV (rz .W32 dst) (rz .W32 src))]
  | .w64 => [ins (.REV (rz .W64 dst) (rz .W64 src))]

/-- The count of leading zeros of the low `w` bits of `src` into `dst` (`w` at zero). -/
def clzProg (w : OpWidth) (dst src : XReg) : Code :=
  match w with
  | .w16 => [ins (.UBFM (rz .W32 dst) (rz .W32 src) 16 15),
      ins (.ORR_i (rsp .W32 dst) (rz .W32 dst) (.int64 0x8000)),
      ins (.CLZ (rz .W32 dst) (rz .W32 dst))]
  | .w32 => [ins (.CLZ (rz .W32 dst) (rz .W32 src))]
  | .w64 => [ins (.CLZ (rz .W64 dst) (rz .W64 src))]

/-- The count of trailing zeros of the low `w` bits of `src` into `dst` (`w` at zero). -/
def ctzProg (w : OpWidth) (dst src : XReg) : Code :=
  match w with
  | .w16 => [ins (.ORR_i (rsp .W32 dst) (rz .W32 src) (.int64 0x10000)),
      ins (.RBIT (rz .W32 dst) (rz .W32 dst)),
      ins (.CLZ (rz .W32 dst) (rz .W32 dst))]
  | .w32 => [ins (.RBIT (rz .W32 dst) (rz .W32 src)), ins (.CLZ (rz .W32 dst) (rz .W32 dst))]
  | .w64 => [ins (.RBIT (rz .W64 dst) (rz .W64 src)), ins (.CLZ (rz .W64 dst) (rz .W64 dst))]

/-- The immediate of `trap`'s `brk`: GCC's `__builtin_trap()`. -/
def trapImm : Nat := 0x3e8

/-- `brk #0x3e8`. -/
def trapProg : Code := [ins (.BRK trapImm)]

end Builtin

end AArch64Asm
