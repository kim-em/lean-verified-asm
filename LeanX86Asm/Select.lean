/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Builtin
public import LeanX86Asm.Feasibility.ConstPool

/-!
# Select: the code

A conditional move on the current flags. The contracts are in `LeanX86Asm.Select.Spec` and
`docs/ASM.md` ("Select").

* `gprProg cc w dst src`: `cmov<cc> %src, %dst` at width `w` (16, 32 or 64 bits; there is no
  8-bit `cmov`: select bytes with the 32-bit form).
* `xmmProg cc dst src skip`: Kraken has no SSE blend, so a branch around a move:

      j<!cc> skip; movaps %src, %dst; skip:

  `skip` must be a fresh local label (the fragment defines it, so it is label-closed). Only
  `%xmm0`–`%xmm15` (legacy SSE encodings).
-/

@[expose] public section

/-- The opposite condition: `cc.negate` holds exactly when `cc` does not (`negate_interp`). -/
def CondCode.negate : CondCode → CondCode
  | .o => .no | .no => .o | .c => .nc | .nc => .c | .z => .nz | .nz => .z
  | .be => .a | .a => .be | .s => .ns | .ns => .s | .p => .np | .np => .p
  | .l => .ge | .ge => .l | .le => .g | .g => .le

namespace LeanX86Asm.Select

open Feasibility.ConstPool (LegacyXmm)

/-- All sixteen condition codes. -/
def allCondCodes : List CondCode :=
  [.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]

/-- `cmov<cc> %src, %dst` at width `w`. -/
def gprProg (cc : CondCode) (w : OpWidth) (dst src : Reg64) : _root_.Program :=
  [Builtin.op w.toWidth (.cmovcc cc (Builtin.reg w dst) (.reg (Builtin.reg w src)))]

/-- `j<!cc> skip; movaps %src, %dst; skip:`. -/
def xmmProg (cc : CondCode) (dst src : RegMm) (skip : Kraken.Label) : _root_.Program :=
  [Builtin.op .W64 (.jcc cc.negate skip),
   .instr (.avx .W64 .W128 (.movaps (.avx (.xmm dst)) (.avx (.xmm src)))),
   .label skip]

end LeanX86Asm.Select
