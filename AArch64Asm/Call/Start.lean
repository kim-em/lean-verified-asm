/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

/-!
# The initial `va_list` state of an AArch64 variadic function

AAPCS64, appendix "Variable argument lists". A variadic function's `va_start` needs two facts
about its named parameters: how many general-purpose argument registers they took (the next
general-purpose register number, NGRN, after the last named parameter), and how many bytes of
stack arguments they took (the next stacked argument address, NSAA, minus the entry `sp`). The
named parameters' classification gives both, and both halves of a variadic function read them
from one `Start`:
* the prologue's general-purpose save area (`AArch64Asm.Frame`) stores `x_NGRN`–`x7`, the
  registers that may hold unnamed arguments, in `8 × (8 − NGRN)` bytes just below the CFA;
* `va_start` sets `__gr_offs` to `grOffs = −8 × (8 − NGRN)` and `__stack` to the CFA plus
  `stackOffset`.

This module holds only the record. It is built from a signature by the AAPCS64 classifier
(milestone 17, step 17.7, `Varargs.Start.ofSignature`); `FrameConfig.start` stores it.
Milestone 17 passes no floating-point arguments, so there is no vector-register count: `va_start`
sets `__vr_offs` to 0.
-/

@[expose] public section

namespace AArch64Asm.Varargs

/-- The initial `va_list` state, from the named parameters. -/
structure Start where
  /-- The general-purpose argument registers the named parameters take (NGRN after the last
  named parameter, an indirect result's `x8` not included). At most 8 in a valid start
  (`FrameConfig.check`). -/
  ngrn : Nat
  /-- The named parameters' stack arguments, in bytes (`__stack` is the CFA plus this). A
  multiple of 8 in a valid start (`FrameConfig.check`). -/
  stackOffset : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Start

/-- The size of the general-purpose save area: `x_NGRN`–`x7`, 8 bytes each. -/
def gpSize (s : Start) : Nat := 8 * (8 - s.ngrn)

/-- `__gr_offs`: minus the general-purpose save area's size. -/
def grOffs (s : Start) : Int := -(s.gpSize : Int)

theorem gpSize_le (s : Start) : s.gpSize ≤ 64 := by
  unfold gpSize; omega

theorem gpSize_mod8 (s : Start) : s.gpSize % 8 = 0 := by
  unfold gpSize; omega

end Start

end AArch64Asm.Varargs
