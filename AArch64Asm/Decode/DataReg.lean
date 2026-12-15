/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Basic

/-!
# Decoding the data-processing (register) classes

"Logical (shifted register)", "Add/subtract (shifted register)", "Add/subtract (extended
register)", "Add/subtract (with carry)", "Conditional compare (register)" and "(immediate)",
"Conditional select", "Data-processing (2 source)", "(1 source)" and "(3 source)" of the Arm
ARM's A64 encoding index, one function per class (two for the classes sharing one selector),
each the inverse of its encoder in `AArch64Asm.Encode.DataProc`. The dispatch has checked the
bits that select the class; each function checks the rest and gives `none` for any word its
encoder never produces.
-/

@[expose] public section

namespace AArch64Asm.Decode

open Kraken.AArch64
open AArch64Asm.Encode (widthBits)

/-- The shifted register operand `Rm, shift #imm6` of a word. -/
def shiftedReg (w : RegWidth) (x : Nat) : ShiftRegExpr w :=
  ⟨zr w (field x 16 5), Int64.ofNat (field x 10 6), shiftType (field x 22 2)⟩

/-- `AND`, `BIC`, `ORR`, `ORN`, `EOR`, `EON`, `ANDS`, `BICS` (shifted register):
`sf opc 01010 shift N Rm imm6 Rn Rd`; the amount below the width. -/
def logicalShift (x : Nat) : Option Instr := do
  let sf := field x 31 1
  guard (field x 10 6 < widthBits (width sf))
  let rn := field x 5 5
  let rd := field x 0 5
  let opc := field x 29 2
  let n := field x 21 1
  return byWidth sf fun w =>
    let s2 := shiftedReg w x
    if opc = 0 then
      if n = 0 then .AND_s (zr w rd) (zr w rn) s2 else .BIC_s (zr w rd) (zr w rn) s2
    else if opc = 1 then
      if n = 0 then .ORR_s (zr w rd) (zr w rn) s2 else .ORN_s (zr w rd) (zr w rn) s2
    else if opc = 2 then
      if n = 0 then .EOR_s (zr w rd) (zr w rn) s2 else .EON_s (zr w rd) (zr w rn) s2
    else
      if n = 0 then .ANDS_s (zr w rd) (zr w rn) s2 else .BICS_s (zr w rd) (zr w rn) s2

/-- `ADD`/`ADDS`/`SUB`/`SUBS` (shifted register): `sf op S 01011 shift 0 Rm imm6 Rn Rd`; no
`ror` (shift 3), the amount below the width. -/
def addSubShift (x : Nat) : Option Instr := do
  let sf := field x 31 1
  guard (field x 22 2 ≠ 3 ∧ field x 10 6 < widthBits (width sf))
  let rn := field x 5 5
  let rd := field x 0 5
  let op := field x 30 1
  let s := field x 29 1
  return byWidth sf fun w =>
    let s2 := shiftedReg w x
    if op = 0 then
      if s = 0 then .ADD_s (zr w rd) (zr w rn) s2 else .ADDS_s (zr w rd) (zr w rn) s2
    else
      if s = 0 then .SUB_s (zr w rd) (zr w rn) s2 else .SUBS_s (zr w rd) (zr w rn) s2

/-- `ADD`/`ADDS`/`SUB`/`SUBS` (extended register): `sf op S 01011 opt 1 Rm option imm3 Rn Rd`;
`opt = 0`, `imm3` in `[0, 4]`. `Rm` is an X register at 64 bits with `uxtx`/`sxtx` (`option` 3
or 7), and a W register otherwise. -/
def addSubExt (x : Nat) : Option Instr := do
  let sf := field x 31 1
  let option := field x 13 3
  let amount := field x 10 3
  guard (field x 22 2 = 0 ∧ amount ≤ 4)
  let rm := field x 16 5
  let reg : RegOrZrW :=
    if sf = 1 ∧ option % 4 = 3 then ⟨.W64, zr .W64 rm⟩ else ⟨.W32, zr .W32 rm⟩
  let e : ExtOrImmReg := .ext ⟨reg, ⟨extendType option, extendAmount amount⟩⟩
  let rn := field x 5 5
  let rd := field x 0 5
  let op := field x 30 1
  let s := field x 29 1
  return byWidth sf fun w =>
    if op = 0 then
      if s = 0 then .ADD_e (sp w rd) (sp w rn) e else .ADDS_e (zr w rd) (sp w rn) e
    else
      if s = 0 then .SUB_e (sp w rd) (sp w rn) e else .SUBS_e (zr w rd) (sp w rn) e

/-- `ADC`/`ADCS`/`SBC`/`SBCS`: `sf op S 11010000 Rm 000000 Rn Rd`. -/
def addSubCarry (x : Nat) : Option Instr := do
  guard (field x 10 6 = 0)
  let rm := field x 16 5
  let rn := field x 5 5
  let rd := field x 0 5
  let op := field x 30 1
  let s := field x 29 1
  return byWidth (field x 31 1) fun w =>
    if op = 0 then
      if s = 0 then .ADC (zr w rd) (zr w rn) (zr w rm) else .ADCS (zr w rd) (zr w rn) (zr w rm)
    else
      if s = 0 then .SBC (zr w rd) (zr w rn) (zr w rm) else .SBCS (zr w rd) (zr w rn) (zr w rm)

/-- `CCMN`/`CCMP` (register or immediate): `sf op 1 11010010 Rm|imm5 cond i 0 Rn 0 nzcv`
(`S = 0` and the two zero bits are unallocated). -/
def condCompare (x : Nat) : Option Instr := do
  guard (field x 29 1 = 1 ∧ field x 10 1 = 0 ∧ field x 4 1 = 0)
  let m := field x 16 5
  let c := cond (field x 12 4)
  let nzcv := field x 0 4
  let rn := field x 5 5
  let cmp := field x 30 1 = 1
  return byWidth (field x 31 1) fun w =>
    if field x 11 1 = 1 then
      if cmp then .CCMP_imm (zr w rn) m nzcv c else .CCMN_imm (zr w rn) m nzcv c
    else
      if cmp then .CCMP_reg (zr w rn) (zr w m) nzcv c else .CCMN_reg (zr w rn) (zr w m) nzcv c

/-- `CSEL`/`CSINC`/`CSINV`/`CSNEG`: `sf op 0 11010100 Rm cond op2 Rn Rd`, `op2` in `[0, 1]`. -/
def condSelect (x : Nat) : Option Instr := do
  guard (field x 29 1 = 0 ∧ field x 11 1 = 0)
  let rm := field x 16 5
  let c := cond (field x 12 4)
  let rn := field x 5 5
  let rd := field x 0 5
  let op := field x 30 1
  let op2 := field x 10 1
  return byWidth (field x 31 1) fun w =>
    if op = 0 then
      if op2 = 0 then .CSEL (zr w rd) (zr w rn) (zr w rm) c else .CSINC (zr w rd) (zr w rn) (zr w rm) c
    else
      if op2 = 0 then .CSINV (zr w rd) (zr w rn) (zr w rm) c else .CSNEG (zr w rd) (zr w rn) (zr w rm) c

/-- "Data-processing (2 source)": `sf 0 0 11010110 Rm opcode Rn Rd`, with `opcode` `udiv` 2,
`sdiv` 3, `lslv` 8, `lsrv` 9, `asrv` 10, `rorv` 11. -/
def dp2 (x : Nat) : Option Instr := do
  guard (field x 29 1 = 0)
  let opcode := field x 10 6
  let rm := field x 16 5
  let rn := field x 5 5
  let rd := field x 0 5
  let mk (f : {w : RegWidth} → RegOrZr w → RegOrZr w → RegOrZr w → Operation w) :=
    byWidth (field x 31 1) fun w => f (zr w rd) (zr w rn) (zr w rm)
  if opcode = 2 then return mk .UDIV
  else if opcode = 3 then return mk .SDIV
  else if opcode = 8 then return mk .LSLV
  else if opcode = 9 then return mk .LSRV
  else if opcode = 10 then return mk .ASRV
  else if opcode = 11 then return mk .RORV
  else none

/-- "Data-processing (1 source)": `sf 1 0 11010110 00000 opcode Rn Rd`, with `opcode` `rbit`
0, `rev16` 1, `rev` 2 at 32 bits and 3 at 64, `rev32` 2 at 64, `clz` 4, `cls` 5. -/
def dp1 (x : Nat) : Option Instr := do
  guard (field x 29 1 = 0 ∧ field x 16 5 = 0)
  let sf := field x 31 1
  let opcode := field x 10 6
  let rn := field x 5 5
  let rd := field x 0 5
  let mk (f : {w : RegWidth} → RegOrZr w → RegOrZr w → Operation w) :=
    byWidth sf fun w => f (zr w rd) (zr w rn)
  if opcode = 0 then return mk .RBIT
  else if opcode = 1 then return mk .REV16
  else if opcode = 2 then
    return if sf = 1 then ⟨.W64, .REV32 (zr .W64 rd) (zr .W64 rn)⟩ else ⟨.W32, .REV (zr .W32 rd) (zr .W32 rn)⟩
  else if opcode = 3 then do
    guard (sf = 1)
    return ⟨.W64, .REV (zr .W64 rd) (zr .W64 rn)⟩
  else if opcode = 4 then return mk .CLZ
  else if opcode = 5 then return mk .CLS
  else none

/-- "Data-processing (3 source)": `sf 00 11011 op31 Rm o0 Ra Rn Rd`. `madd`/`msub` (`op31 =
0`) at either width; the rest only at 64 bits: `smaddl`/`smsubl` (1), `umaddl`/`umsubl` (5),
`smulh` (2) and `umulh` (6) with `o0 = 0` and `Ra = 31`. -/
def dp3 (x : Nat) : Option Instr := do
  guard (field x 29 2 = 0)
  let sf := field x 31 1
  let op31 := field x 21 3
  let o0 := field x 15 1
  let rm := field x 16 5
  let ra := field x 10 5
  let rn := field x 5 5
  let rd := field x 0 5
  if op31 = 0 then
    return byWidth sf fun w =>
      if o0 = 0 then .MADD (zr w rd) (zr w rn) (zr w rm) (zr w ra)
      else .MSUB (zr w rd) (zr w rn) (zr w rm) (zr w ra)
  guard (sf = 1)
  let long (f : RegOrZr .W64 → RegOrZr .W32 → RegOrZr .W32 → RegOrZr .W64 → Operation .W64) :
      Instr := ⟨.W64, f (zr .W64 rd) (zr .W32 rn) (zr .W32 rm) (zr .W64 ra)⟩
  if op31 = 1 then return long (if o0 = 0 then .SMADDL else .SMSUBL)
  else if op31 = 5 then return long (if o0 = 0 then .UMADDL else .UMSUBL)
  else if op31 = 2 ∨ op31 = 6 then do
    guard (o0 = 0 ∧ ra = 31)
    return ⟨.W64, (if op31 = 2 then Operation.SMULH else Operation.UMULH) (zr .W64 rd) (zr .W64 rn) (zr .W64 rm)⟩
  else none

end AArch64Asm.Decode
