/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

/-!
# The frame code's reserved label prefixes

The frame code (`AArch64Asm.Frame.Code`) defines labels with two prefixes of its own: the
prologue's probe loop (`probePrefix`, `.Lprobe`) and the stack protector's skip labels
(`okPrefix`, `.Lssp_ok`). `Frame.function` refuses a function name, a body label or a
dynamic-area label prefix with either, and `check` refuses an indirect branch target or a
declared jump-table case with either (`Interface.branchTargetErrors`), so no branch of the
program's own reaches the frame code's labels. This module is below both, so both read the same
prefixes.
-/

@[expose] public section

namespace AArch64Asm.Frame

/-- The prefix of the prologue's probe loop labels, reserved: `Frame.function` refuses a body
that defines a label with it or calls one. -/
def probePrefix : String := ".Lprobe"

/-- `s` starts with the reserved prefix `probePrefix` (by characters, so `decide` evaluates it). -/
def isProbeName (s : String) : Bool := probePrefix.toList.isPrefixOf s.toList

/-- The prefix of the stack protector's skip labels, reserved like `probePrefix`. -/
def okPrefix : String := ".Lssp_ok"

/-- `s` starts with the reserved prefix `okPrefix`. -/
def isOkName (s : String) : Bool := okPrefix.toList.isPrefixOf s.toList

end AArch64Asm.Frame
