/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Builtin

/-!
# Select: the code (AArch64)

A conditional move between general-purpose registers on the current NZCV, which the caller's
comparison established (PLAN, *Select*). The contracts are in `AArch64Asm.Select.Spec`.

* `gprProg cc w dst src`: `csel dst, src, dst, cc` at width `w` (`W32` or `W64`): `dst := cc ?
  src : dst`, x86-64's two-operand `cmov<cc>` shape (`X86Asm.Select.gpr`), for parity.
* `cselProg cc w dst a b`: `csel dst, a, b, cc`, the three-operand form, AArch64-only.

The condition is Kraken's AArch64 `CondCode`, all sixteen of them (x86-64's `Select` takes its
own `CondCode`). `al` and `nv` both select the first source: the Arm ARM's
`ConditionHolds` is true for both (`nv` only exists for the encoding's sake), and Kraken's
`CondCode.interp` follows it. A W `csel` writes `dst` as a W register, so bits 63:32 are cleared
whichever source is chosen, even when it is `dst` itself. NZCV is read, not written.
-/

@[expose] public section

open Kraken.AArch64

namespace AArch64Asm.Select

open Emit (ins)

/-- All sixteen condition codes. -/
def allCondCodes : List CondCode :=
  [.EQ, .NE, .CS, .CC, .MI, .PL, .VS, .VC, .HI, .LS, .GE, .LT, .GT, .LE, .AL, .NV]

/-- `csel dst, a, b, cc` at width `w`. -/
def cselProg (cc : CondCode) (w : RegWidth) (dst a b : XReg) : Code :=
  [ins (.CSEL (rz w dst) (rz w a) (rz w b) cc)]

/-- `csel dst, src, dst, cc` at width `w`: `dst := cc ? src : dst`. -/
def gprProg (cc : CondCode) (w : RegWidth) (dst src : XReg) : Code := cselProg cc w dst src dst

end AArch64Asm.Select
