/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.DataImm
public import AArch64Asm.Decode.DataReg
public import AArch64Asm.Decode.LoadStore
public import AArch64Asm.Decode.Branch

/-!
# The AArch64 decoder

`decode : UInt32 → Option Kraken.AArch64.Instr` reads one instruction word. It covers exactly
the words the encoder (`AArch64Asm.Encode.encode`) produces, after `Fragment.resolve` has
applied any fixup; every other word, unallocated or merely outside the encoder's choices, is
`none`. Its result's constants are all literals (`ConstExpr.int64`):

* branch and `adr` targets are displacements from the instruction;
* an `adrp` target is the page displacement times 4096 (`pagedelta <<< 12`);
* a `:lo12:` field is its number (the byte offset, for a load or store).

The dispatch selects the encoding class by the bits the Arm ARM's A64 encoding index uses
(each test a mask and a value, the classes disjoint); one function per class, in
`DataImm`, `DataReg`, `LoadStore`, `Branch` and `Atomic`, decodes the rest. `normalise`
(`AArch64Asm.Decode.Normalise`) gives, for an encoder input, the instruction the decoder gives
back.
-/

@[expose] public section

namespace AArch64Asm.Decode

open Kraken.AArch64

/-- Decode the instruction word `x` (as a number below `2 ^ 32`). -/
def decodeNat (x : Nat) : Option Instr :=
  -- Data processing (immediate): bits 28:26 = 100.
  if x &&& 0x1F000000 = 0x10000000 then pcRel x
  else if x &&& 0x1F800000 = 0x11000000 then addSubImm x
  else if x &&& 0x1F800000 = 0x12000000 then logicalImm x
  else if x &&& 0x1F800000 = 0x12800000 then moveWide x
  else if x &&& 0x1F800000 = 0x13000000 then bitfield x
  else if x &&& 0x1F800000 = 0x13800000 then extract x
  -- Branches, exception generation and system: bits 28:26 = 101.
  else if x &&& 0x7C000000 = 0x14000000 then branchImm x
  else if x &&& 0xFF000010 = 0x54000000 then condBranch x
  else if x &&& 0x7E000000 = 0x34000000 then compareBranch x
  else if x &&& 0x7E000000 = 0x36000000 then testBranch x
  else if x &&& 0xFC000000 = 0xD4000000 then system x
  -- Data processing (register): bits 27:25 = 101.
  else if x &&& 0x1F000000 = 0x0A000000 then logicalShift x
  else if x &&& 0x1F200000 = 0x0B000000 then addSubShift x
  else if x &&& 0x1F200000 = 0x0B200000 then addSubExt x
  else if x &&& 0x1FE00000 = 0x1A000000 then addSubCarry x
  else if x &&& 0x1FE00000 = 0x1A400000 then condCompare x
  else if x &&& 0x1FE00000 = 0x1A800000 then condSelect x
  else if x &&& 0x5FE00000 = 0x1AC00000 then dp2 x
  else if x &&& 0x5FE00000 = 0x5AC00000 then dp1 x
  else if x &&& 0x1F000000 = 0x1B000000 then dp3 x
  -- Loads and stores of general registers: bits 29:27 = 111 or 101, bit 26 (V) = 0.
  else if x &&& 0x3F000000 = 0x39000000 then singleUnsigned x
  else if x &&& 0x3F000000 = 0x38000000 then singleOther x
  else if x &&& 0x3E000000 = 0x28000000 then pair x
  -- The exclusive, ordered and compare-and-swap class: bits 29:24 = 001000.
  else if x &&& 0x3F000000 = 0x08000000 then exclusive x
  -- Reserved: `udf`.
  else if x < 0x10000 then udf x
  else none

/-- Decode one instruction word (see the module docstring). -/
def decode (w : UInt32) : Option Instr := decodeNat w.toNat

/-- Decode a little-endian 4-byte word, as `Fragment.resolve` gives it. -/
def decodeBytes (bs : List UInt8) : Option Instr :=
  if bs.length = 4 then decode (VerifiedAsm.Encode.readLe bs).toUInt32 else none

end AArch64Asm.Decode
