/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Atomic

/-!
# Decoding the branch, system and exception classes

"Unconditional branch (immediate)", "Conditional branch (immediate)", "Compare and branch
(immediate)", "Test and branch (immediate)", "Unconditional branch (register)", "Hints",
"System register move", "Exception generation", "Barriers" (`dmb`, `clrex`) and the reserved
`udf` of the Arm ARM's A64 encoding index, the inverses of `AArch64Asm.Encode.Branch` and of the
fixed words in `AArch64Asm.Encode.Encode`.

A branch target is decoded as its displacement from the instruction, `.int64 d`, which is how
Kraken (`ConstExpr.evalBranchTarget`) and GNU `as` read a literal target. `tbz`/`tbnz` with
`b5 = 0` are the 32-bit forms (the normal form of a test of an X register below bit 32).
-/

@[expose] public section

namespace AArch64Asm.Decode

open Kraken.AArch64

/-- `B`/`BL`: `op 00101 imm26`. -/
def branchImm (x : Nat) : Option Instr :=
  let t := imm (sext (field x 0 26) 26 * 4)
  some ⟨.W64, if field x 31 1 = 0 then .B t else .BL t⟩

/-- `B.cond`: `0101010 0 imm19 0 cond` (bit 4 set is `bc.cond`, not in the set). -/
def condBranch (x : Nat) : Option Instr :=
  some ⟨.W64, .B_cond (cond (field x 0 4)) (imm (sext (field x 5 19) 19 * 4))⟩

/-- `CBZ`/`CBNZ`: `sf 011010 op imm19 Rt`. -/
def compareBranch (x : Nat) : Option Instr :=
  let t := imm (sext (field x 5 19) 19 * 4)
  let rt := field x 0 5
  some <| byWidth (field x 31 1) fun w =>
    if field x 24 1 = 0 then .CBZ (zr w rt) t else .CBNZ (zr w rt) t

/-- `TBZ`/`TBNZ`: `b5 011011 op b40 imm14 Rt`; the bit is `b5:b40`, the width 64 exactly when
`b5 = 1`. -/
def testBranch (x : Nat) : Option Instr :=
  let b5 := field x 31 1
  let bit := b5 * 32 + field x 19 5
  let t := imm (sext (field x 5 14) 14 * 4)
  let rt := field x 0 5
  some <| byWidth b5 fun w =>
    if field x 24 1 = 0 then .TBZ (zr w rt) bit t else .TBNZ (zr w rt) bit t

/-- The fixed words and register forms of "Unconditional branch (register)", "Hints",
"System register move" and "Exception generation" that the encoder produces: `br`, `blr`,
`ret` (any register), `retaa`, `retab`, `nop`, `bti` and `bti c`/`j`/`jc`, `paciasp`, `pacibsp`,
`autiasp`, `autibsp`, `mrs xN, tpidr_el0`, `brk #imm16`, `clrex` (`CRm = 1111` only) and
`dmb` of a named option (`barrierOp`). -/
def system (x : Nat) : Option Instr :=
  let rn := zr .W64 (field x 5 5)
  if x &&& 0xFFFFFC1F = 0xD61F0000 then some ⟨.W64, .BR rn⟩
  else if x &&& 0xFFFFFC1F = 0xD63F0000 then some ⟨.W64, .BLR rn⟩
  else if x &&& 0xFFFFFC1F = 0xD65F0000 then some ⟨.W64, .RET rn⟩
  else if x = 0xD65F0BFF then some ⟨.W64, .RETA .A⟩
  else if x = 0xD65F0FFF then some ⟨.W64, .RETA .B⟩
  else if x = 0xD503201F then some ⟨.W64, .NOP⟩
  else if x = 0xD503241F then some ⟨.W64, .BTI none⟩
  else if x = 0xD503245F then some ⟨.W64, .BTI (some .C)⟩
  else if x = 0xD503249F then some ⟨.W64, .BTI (some .J)⟩
  else if x = 0xD50324DF then some ⟨.W64, .BTI (some .JC)⟩
  else if x = 0xD503233F then some ⟨.W64, .PACISP .A⟩
  else if x = 0xD503237F then some ⟨.W64, .PACISP .B⟩
  else if x = 0xD50323BF then some ⟨.W64, .AUTISP .A⟩
  else if x = 0xD50323FF then some ⟨.W64, .AUTISP .B⟩
  else if x &&& 0xFFFFFFE0 = 0xD53BD040 then some ⟨.W64, .MRS (zr .W64 (field x 0 5)) .TPIDR_EL0⟩
  else if x &&& 0xFFE0001F = 0xD4200000 then some ⟨.W64, .BRK (.ofNat 16 (field x 5 16))⟩
  else if x = 0xD5033F5F then some ⟨.W64, .CLREX⟩
  else if x &&& 0xFFFFF0FF = 0xD50330BF then (barrierOp (field x 8 4)).map fun o => ⟨.W64, .DMB o⟩
  else none

/-- `UDF #imm16`: the word `imm16` (bits 31 to 16 zero). -/
def udf (x : Nat) : Option Instr := some ⟨.W64, .UDF (.ofNat 16 (field x 0 16))⟩

end AArch64Asm.Decode
