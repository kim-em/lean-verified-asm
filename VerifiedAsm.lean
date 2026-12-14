/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Program.Basic
public import VerifiedAsm.Program.Names
public import VerifiedAsm.Program.Print
public import VerifiedAsm.Program.Check
public import VerifiedAsm.Diagnostics
public import VerifiedAsm.Elf.Bytes
public import VerifiedAsm.Json.Basic
public import VerifiedAsm.Call.Types

/-!
# The architecture-neutral core

What every target architecture shares: assembly programs over an `Arch` (sections, items,
symbols), their printer and structural checker, and the checker's diagnostics; the byte and
LEB128 encoders of the object writer; the JSON helpers of the program format; and the C types
the calling conventions classify. Nothing here depends on an instruction set: the layering
check (`scripts/check-layering.sh`) refuses an import of `X86Asm` or of Kraken's x86-64 or
AArch64 instances. The x86-64 instance is the library `X86Asm`.
-/
