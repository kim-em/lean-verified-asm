/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.Analysis

/-!
# The analyzer meets the write matrix on every roster row

Kernel reduction of `rosterOk` and `roster16Ok` (`AArch64Asm.Atomic.Analysis`): for every narrow
and every 16-byte roster key, the shape analyzer's explored set is a certificate (`Closed`), and
its exits are exactly the matrix's, both ways (`Meets`). The check is one Boolean per key, run by
the kernel (about 35 seconds for the narrow roster, 6 for the 16-byte one). `rosterRegsOk` and
`roster16RegsOk` check every row's register side conditions (`rowOk`) the same way, and
`rosterLseCasOk`, `roster16LseCasOk`, `rosterWeakOk` and `roster16LoadOk` the suffix checks of the
branch-conditioned corollaries (`AArch64Asm.Atomic.Branches`).
-/

@[expose] public section

namespace AArch64Asm.Atomic.Mapping

set_option maxRecDepth 100000 in
/-- **The 16-byte roster meets its matrix.** -/
theorem roster16Ok_eq : roster16Ok = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The narrow roster meets its matrix.** -/
theorem rosterOk_eq : rosterOk = true := by decide +kernel

/-- **Every narrow roster row meets its register side conditions.** -/
theorem rosterRegsOk_eq : rosterRegsOk = true := by decide +kernel

/-- **Every 16-byte roster row meets its register side conditions.** -/
theorem roster16RegsOk_eq : roster16RegsOk = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Every narrow `lse` compare-exchange row passes its suffix check.** -/
theorem rosterLseCasOk_eq : rosterLseCasOk = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Every 16-byte `lse` compare-exchange row passes its suffix check.** -/
theorem roster16LseCasOk_eq : roster16LseCasOk = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Every weak baseline compare-exchange row passes its suffix check.** -/
theorem rosterWeakOk_eq : rosterWeakOk = true := by decide +kernel

/-- **Every 16-byte `lse` load row is the single `casp`.** -/
theorem roster16LoadOk_eq : roster16LoadOk = true := by decide +kernel

end AArch64Asm.Atomic.Mapping
