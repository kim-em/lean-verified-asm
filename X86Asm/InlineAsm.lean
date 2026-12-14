/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.InlineAsm.Clobbers
public import X86Asm.InlineAsm.Template

/-!
# Inline assembly

`X86Asm.InlineAsm.parseTemplate` (GNU extended inline-asm templates after operand substitution,
into checked instructions) and `X86Asm.InlineAsm.checkClobbers` (their writes against the
declared outputs and clobbers). See `docs/ASM-x86_64.md`, "Inline assembly".
-/
