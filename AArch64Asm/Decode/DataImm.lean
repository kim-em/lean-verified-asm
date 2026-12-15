/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Basic

/-!
# Decoding the data-processing (immediate) classes

"PC-rel. addressing", "Add/subtract (immediate)", "Logical (immediate)", "Move wide
(immediate)", "Bitfield" and "Extract" of the Arm ARM's A64 encoding index, one function per
class, each the inverse of its encoder in `AArch64Asm.Encode.DataProc` (or `Branch`, for `adr`
and `adrp`). The dispatch (`AArch64Asm.Decode.decode`) has checked the bits that select the
class; each function checks the rest, and gives `none` for any word its encoder never
produces: the unallocated encodings, and the encodings the encoder never chooses (a logical
immediate with `immr` bits above its element size).
-/

@[expose] public section

namespace AArch64Asm.Decode

open Kraken.AArch64
open AArch64Asm.Encode (BitMaskImm decodeBitMask encodeBitMask widthBits)

/-- `ADR`/`ADRP`, "PC-rel. addressing": `op immlo 10000 immhi Rd`. The target is the
displacement (`adr`) or the page displacement times 4096 (`adrp`), as Kraken's semantics reads
a literal target (`ConstExpr.evalBranchTarget`). -/
def pcRel (x : Nat) : Option Instr :=
  let d := sext (field x 5 19 * 4 + field x 29 2) 21
  let rd := zr .W64 (field x 0 5)
  if field x 31 1 = 0 then some ⟨.W64, .ADR rd (imm d)⟩
  else some ⟨.W64, .ADRP rd (imm (d * 4096))⟩

/-- `ADD`/`ADDS`/`SUB`/`SUBS` (immediate): `sf op S 100010 sh imm12 Rn Rd`; every word of the
class. -/
def addSubImm (x : Nat) : Option Instr :=
  let i : ExtOrImmReg := .imm ⟨imm (field x 10 12), if field x 22 1 = 1 then .S12 else .S0⟩
  let rn := field x 5 5
  let rd := field x 0 5
  let op := field x 30 1
  let s := field x 29 1
  some <| byWidth (field x 31 1) fun w =>
    if op = 0 then
      if s = 0 then .ADD_e (sp w rd) (sp w rn) i else .ADDS_e (zr w rd) (sp w rn) i
    else
      if s = 0 then .SUB_e (sp w rd) (sp w rn) i else .SUBS_e (zr w rd) (sp w rn) i

/-- `AND`/`ORR`/`EOR`/`ANDS` (immediate): `sf opc 100100 N immr imms Rn Rd`. The fields must
be a bitmask's, and the very fields `encodeBitMask` gives for it (`immr` below the element
size); the immediate is the `w`-bit value, as a non-negative number below `2 ^ w` (so at 64 bits
the `Int64` holds its two's-complement pattern). -/
def logicalImm (x : Nat) : Option Instr := do
  let w := width (field x 31 1)
  let b : BitMaskImm := ⟨field x 22 1, field x 16 6, field x 10 6⟩
  let v ← decodeBitMask w b
  guard (encodeBitMask w v = some b)
  let c := imm v
  let rn := field x 5 5
  let rd := field x 0 5
  let opc := field x 29 2
  return ⟨w, if opc = 0 then .AND_i (sp w rd) (zr w rn) c
    else if opc = 1 then .ORR_i (sp w rd) (zr w rn) c
    else if opc = 2 then .EOR_i (sp w rd) (zr w rn) c
    else .ANDS_i (zr w rd) (zr w rn) c⟩

/-- The move-wide operation `opc` (`movn` 0, `movz` 2, `movk` 3). -/
def moveOp (opc rd : Nat) (i : ConstExpr) {w : RegWidth} (sh : MovShift w) : Operation w :=
  if opc = 0 then .MOVN (zr w rd) i sh
  else if opc = 2 then .MOVZ (zr w rd) i sh
  else .MOVK (zr w rd) i sh

/-- `MOVN`/`MOVZ`/`MOVK`: `sf opc 100101 hw imm16 Rd`; `opc = 1` is unallocated, and so is
`hw ≥ 2` at 32 bits. -/
def moveWide (x : Nat) : Option Instr := do
  let opc := field x 29 2
  guard (opc ≠ 1)
  let hw := field x 21 2
  let i := imm (field x 5 16)
  let rd := field x 0 5
  if field x 31 1 = 1 then
    let sh : MovShift .W64 :=
      if hw = 0 then .LSL0 else if hw = 1 then .LSL16 else if hw = 2 then .LSL32 else .LSL48
    return ⟨.W64, moveOp opc rd i sh⟩
  else
    guard (hw < 2)
    return ⟨.W32, moveOp opc rd i (if hw = 0 then .LSL0 else .LSL16)⟩

/-- `SBFM`/`BFM`/`UBFM`: `sf opc 100110 N immr imms Rn Rd`; `N = sf`, both fields below the
width, `opc = 3` unallocated. -/
def bitfield (x : Nat) : Option Instr := do
  let sf := field x 31 1
  let opc := field x 29 2
  guard (opc ≠ 3 ∧ field x 22 1 = sf)
  let immr := field x 16 6
  let imms := field x 10 6
  let m := widthBits (width sf)
  guard (immr < m ∧ imms < m)
  let rn := field x 5 5
  let rd := field x 0 5
  return byWidth sf fun w =>
    if opc = 0 then .SBFM (zr w rd) (zr w rn) immr imms
    else if opc = 1 then .BFM (zr w rd) (zr w rn) immr imms
    else .UBFM (zr w rd) (zr w rn) immr imms

/-- `EXTR`: `sf op21 100111 N o0 Rm imms Rn Rd`; `op21 = 0`, `o0 = 0`, `N = sf` and `imms`
below the width (the rest is unallocated). -/
def extract (x : Nat) : Option Instr := do
  let sf := field x 31 1
  guard (field x 29 2 = 0 ∧ field x 21 1 = 0 ∧ field x 22 1 = sf)
  let lsb := field x 10 6
  guard (lsb < widthBits (width sf))
  return byWidth sf fun w => .EXTR (zr w (field x 0 5)) (zr w (field x 5 5)) (zr w (field x 16 5)) lsb

end AArch64Asm.Decode
