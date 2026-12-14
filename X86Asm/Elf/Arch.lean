/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Elf.Object

/-!
# x86-64 in ELF

What the generic object writer (`VerifiedAsm.Elf`) needs of x86-64, from the x86-64 supplement
of the System V ABI (the System V AMD64 psABI): `e_machine` `EM_X86_64`, the relocation types
(*Relocation Types*, and the TLS supplement's), and the call frame information convention
(*DWARF Register Number Mapping* and *Unwind Table*): code alignment 1, data alignment `-8`,
return address column 16 (`%rip`), and on entry to a procedure `DW_CFA_def_cfa %rsp, 8` and
`DW_CFA_offset %rip, cfa-8`, the state just after a `call`.
-/

@[expose] public section
open VerifiedAsm VerifiedAsm.Elf

namespace X86Asm.Elf

/-- `EM_X86_64`. -/
def emX86_64 : Nat := 62

/-- The x86-64 relocation types (psABI, *Relocation Types*, and its TLS supplement). -/
def rX86_64 : Nat := 1
def rPc32 : Nat := 2
def rPlt32 : Nat := 4
def rGotpcrel : Nat := 9
def r32 : Nat := 10
def r32s : Nat := 11
def r16 : Nat := 12
def rPc16 : Nat := 13
def r8 : Nat := 14
def rPc8 : Nat := 15
def rDtpoff64 : Nat := 17
def rTpoff64 : Nat := 18
def rTlsgd : Nat := 19
def rTlsld : Nat := 20
def rDtpoff32 : Nat := 21
def rGottpoff : Nat := 22
def rTpoff32 : Nat := 23
def rPc64 : Nat := 24
def rGotpcrelx : Nat := 41
def rRexGotpcrelx : Nat := 42

/-- The debug sections' relocations: `R_X86_64_32` and `R_X86_64_64`. -/
def debugRelocs : DebugRelocs := { abs32 := r32, abs64 := rX86_64 }

/-- The x86-64 CFI convention (see the module documentation); a FDE's initial location is an
`R_X86_64_PC32` relocation. -/
def cfi : CfiConvention where
  codeAlign := 1
  dataAlign := -8
  raColumn := 16
  initial := [.defCfa 7 8, .offset 16 (-8)]
  pcrel32 := rPc32

/-- The width in bytes of the field each x86-64 relocation type the assembler writes patches
(`RelocKind.bytes` of the kind whose type it is: `relocWidth_elfType`). -/
def relocWidth : Nat → Option Nat
  | 1 | 17 | 18 | 24 => some 8          -- 64, DTPOFF64, TPOFF64, PC64
  | 2 | 4 | 9 | 10 | 11 | 19 | 20 | 21 | 22 | 23 | 41 | 42 => some 4
      -- PC32, PLT32, GOTPCREL, 32, 32S, TLSGD, TLSLD, DTPOFF32, GOTTPOFF, TPOFF32,
      -- GOTPCRELX, REX_GOTPCRELX
  | 12 | 13 => some 2                    -- 16, PC16
  | 14 | 15 => some 1                    -- 8, PC8
  | _ => none

/-- x86-64 for the generic object writer. -/
def elfArch : ElfArch := { machine := emX86_64, debugRelocs, cfi, relocWidth }

end X86Asm.Elf
