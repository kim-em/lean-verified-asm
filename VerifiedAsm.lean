/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Program.Basic
public import VerifiedAsm.Program.Names
public import VerifiedAsm.Program.Cfi
public import VerifiedAsm.Program.Print
public import VerifiedAsm.Program.Check
public import VerifiedAsm.Program.WellFormed
public import VerifiedAsm.Program.CodeModel
public import VerifiedAsm.Program.LandingPads
public import VerifiedAsm.Diagnostics
public import VerifiedAsm.Elf.Bytes
public import VerifiedAsm.Elf.Format
public import VerifiedAsm.Elf.Dwarf
public import VerifiedAsm.Elf.Object
public import VerifiedAsm.Encode
public import VerifiedAsm.Json.Basic
public import VerifiedAsm.Json.Program
public import VerifiedAsm.Json.RoundTrip
public import VerifiedAsm.Cli
public import VerifiedAsm.Driver
public import VerifiedAsm.Call.Types
public import VerifiedAsm.Layout
public import VerifiedAsm.Frame.Slots
public import VerifiedAsm.Frame.Config
public import VerifiedAsm.Link.Core
public import VerifiedAsm.Link.Tls
public import VerifiedAsm.Fragment
public import VerifiedAsm.Verified
public import VerifiedAsm.Guarded
public import VerifiedAsm.Linked
public import VerifiedAsm.Effect
public import VerifiedAsm.Writes
public import VerifiedAsm.Budget
public import VerifiedAsm.Progressing
public import VerifiedAsm.Segments
public import VerifiedAsm.Atomic

/-!
# The architecture-neutral core

What every target architecture shares: assembly programs over an `Arch` (sections, items,
symbols), their printer and structural checker, and the checker's diagnostics; what the
code-model rules know of a symbol (`SymInfo`) and the landing-pad check, over an
architecture's landing-pad instruction; the addresses of a fragment's layout inside a larger
program; stack slots and their placement, and the shared frame description (`FrameDesc`);
fragments and verified fragments over a `Machine` (an architecture's semantics
and clobber sets: `Fragment`, `Verified`, `FragmentSpec.seq`), guarded runs over a machine's
calls (`GuardedMachine`, `GSpec`, `GRun`), and linked fragments over its symbol resolvers
(`ResolverMachine`, `ResolverFree`, `Linked`); the C11 memory orders and read-modify-write
operations the atomic blocks take (`Atomic.Order`, `Atomic.RmwOp`); the object writer's
machine-independent half (bytes and LEB128, the ELF64 format, the line information and
`.eh_frame` under a machine's CFI convention, and the symbol, string and section tables around
an architecture's assembled sections); machine-code fragments over an architecture's
relocation kinds (`Encode.Fragment`, `Encode.RelocInfo`); the link model's shared half (`Link.LinkCore`:
bindings, preemption, interposition, the GOT and PLT slots); the JSON program format over an architecture's
instruction codec, and its round trip; and the C types
the calling conventions classify, with their x86-64 and AAPCS64 layouts and function
signatures. Nothing here depends on an instruction set: the layering
check (`scripts/check-layering.sh`) refuses an import of `X86Asm` or of Kraken's x86-64 or
AArch64 instances. The x86-64 instance is the library `X86Asm`.
-/
