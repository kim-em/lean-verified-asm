/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Encode.Encode

/-!
# AArch64 decoder basics

Bit fields of an instruction word, sign extension, and the Kraken operands of field values:
registers (31 is `sp` or the zero register, as the position says), condition codes, shift and
extend types. Each is the inverse of the encoder's numbering (`AArch64Asm.Encode.xregNum`,
`condNum`, `shiftNum`, `extendNum`, …) on its range.

Every constant a decoded instruction holds is a literal, `ConstExpr.int64` (`imm`).
-/

@[expose] public section

namespace AArch64Asm.Decode

open Kraken.AArch64

/-- The `n` bits of `x` from bit `lo`. -/
def field (x lo n : Nat) : Nat := (x >>> lo) % 2 ^ n

/-- The `n`-bit field `x`, read as a two's-complement signed number. -/
def sext (x n : Nat) : Int := if x < 2 ^ (n - 1) then x else (x : Int) - 2 ^ n

/-- A literal constant (in Kraken's 64-bit arithmetic). -/
def imm (v : Int) : ConstExpr := .int64 (Int64.ofInt v)

/-- `x0`–`x30` by number (`xregNum`'s inverse below 31). -/
def xreg : Nat → XReg
  | 0 => .X0 | 1 => .X1 | 2 => .X2 | 3 => .X3 | 4 => .X4 | 5 => .X5 | 6 => .X6 | 7 => .X7
  | 8 => .X8 | 9 => .X9 | 10 => .X10 | 11 => .X11 | 12 => .X12 | 13 => .X13 | 14 => .X14
  | 15 => .X15 | 16 => .X16 | 17 => .X17 | 18 => .X18 | 19 => .X19 | 20 => .X20 | 21 => .X21
  | 22 => .X22 | 23 => .X23 | 24 => .X24 | 25 => .X25 | 26 => .X26 | 27 => .X27 | 28 => .X28
  | 29 => .X29 | _ => .X30

/-- The register numbered `n` in a position where 31 is the zero register. -/
def zr (w : RegWidth) (n : Nat) : RegOrZr w := .low (if n < 31 then .reg (xreg n) else .XZR) w

/-- The register numbered `n` in a position where 31 is the stack pointer. -/
def sp (w : RegWidth) (n : Nat) : RegOrSp w := .low (if n < 31 then .reg (xreg n) else .SP) w

/-- The width of an operation from its `sf` bit. -/
def width (sf : Nat) : RegWidth := if sf = 1 then .W64 else .W32

/-- The instruction of width `sf` built by `f`. -/
def byWidth (sf : Nat) (f : (w : RegWidth) → Operation w) : Instr := ⟨width sf, f (width sf)⟩

/-- The condition field (`condNum`'s inverse). -/
def cond : Nat → CondCode
  | 0 => .EQ | 1 => .NE | 2 => .CS | 3 => .CC | 4 => .MI | 5 => .PL | 6 => .VS | 7 => .VC
  | 8 => .HI | 9 => .LS | 10 => .GE | 11 => .LT | 12 => .GT | 13 => .LE | 14 => .AL | _ => .NV

/-- The `shift` field of a shifted register (`shiftNum`'s inverse). -/
def shiftType : Nat → ShiftType
  | 0 => .LSL | 1 => .LSR | 2 => .ASR | _ => .ROR

/-- The `option` field of an extended register (`extendNum`'s inverse). -/
def extendType : Nat → ExtendType
  | 0 => .UXTB | 1 => .UXTH | 2 => .UXTW | 3 => .UXTX
  | 4 => .SXTB | 5 => .SXTH | 6 => .SXTW | _ => .SXTX

/-- The shift of an extended register, `imm3` in `[0, 4]` (`extendAmountNum`'s inverse). -/
def extendAmount : Nat → ExtendAmount
  | 0 => .E0 | 1 => .E1 | 2 => .E2 | 3 => .E3 | _ => .E4

end AArch64Asm.Decode
