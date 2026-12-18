/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Link.Lowering
public import AArch64Asm.Frame.Code
public import AArch64Asm.Linked

/-!
# The jump table's code (AArch64)

The code `Jump.table` and `Jump.tableChecked` emit (`AArch64Asm.Jump.Table`, which proves it), and
a table's declaration for the checker (`JumpTableDecl`, `Target.jumpTables`): its base, cases,
registers and default, from which `JumpTableDecl.dispatch` regenerates the dispatch the checker
looks for in the program (`Interface.tableErrors`). Here, apart from the proofs, so that the
checker can use it.
-/

@[expose] public section

open Kraken.AArch64
open VerifiedAsm

namespace AArch64Asm.Jump

open Emit (ins)
open Frame (xs xz)

/-! ## Registers -/

/-- The dispatch's registers: the index `idx` and the scratch `tmp`, which differ (`ldrsw`
overwrites the index while the base is still needed). Both are general-purpose registers, so
neither is `xzr` nor `sp`. -/
structure Regs where
  idx : XReg
  tmp : XReg
  tmp_ne_idx : tmp ≠ idx := by decide
  deriving Repr

/-- `Regs`, checked at run time. -/
def Regs.mk? (idx tmp : XReg) : Option Regs :=
  if h : tmp ≠ idx then some ⟨idx, tmp, h⟩ else none

/-! ## The code -/

/-- `ldrsw xI, [xT, xI, lsl #2]`. -/
def loadEntry (idx tmp : XReg) : Directive :=
  ins (.LDRSW (xz idx) (.addr ⟨.low (.reg tmp) .W64, .reg ⟨⟨.W64, xz idx⟩, ⟨.UXTX, .E2⟩⟩⟩))

/-- `add xT, xT, xI`. -/
def addBase (idx tmp : XReg) : Directive :=
  ins (.ADD_s (xz tmp) (xz tmp) ⟨xz idx, 0, .LSL⟩)

/-- `br xT`. -/
def brDir (tmp : XReg) : Directive := ins (.BR (xz tmp))

/-- The dispatch: `adrp xT, .LJT; add xT, xT, :lo12:.LJT` (`Link.Seq.pageAddr`), the entry's
load, the add and the `br`. -/
def code (jt : Kraken.Label) (r : Regs) : Code :=
  Link.Seq.pageAddr jt r.tmp ++ [loadEntry r.idx r.tmp, addBase r.idx r.tmp, brDir r.tmp]

/-- The table's entries: entry `k` is the word `cases[k] + 4k - .` (`relTable`). -/
def entries (cases : List Kraken.Label) : Code := (relTable cases).map (.word 4 ·)

/-- The table, in `.rodata` at the label `jt`, aligned to 4. -/
def tableBlock (jt : Kraken.Label) (cases : List Kraken.Label) : DataBlock where
  sec := .rodata
  log2Align := 2
  label := jt
  body := entries cases

/-- `cmp xI, #n` (`subs xzr, xI, #n`). -/
def cmpImm (idx : XReg) (n : Nat) : Directive :=
  ins (.SUBS_e (.low .XZR .W64) (xs idx) (.imm ⟨.int64 (.ofNat n), .S0⟩))

/-- `cmp xI, xT` (`subs xzr, xI, xT`). -/
def cmpReg (idx tmp : XReg) : Directive :=
  ins (.SUBS_s (.low .XZR .W64) (xz idx) ⟨xz tmp, 0, .LSL⟩)

/-- `b.hs dflt` (printed `b.cs`): taken when `idx ≥ n` unsigned. -/
def bhs (dflt : Kraken.Label) : Directive := ins (.B_cond .CS (.label dflt))

/-- The comparison with the table's length `n`: `cmp xI, #n` when `n` is a 12-bit immediate,
otherwise `n` into `tmp` (`Frame.movInto`, a `movz` and at most one `movk` for `n < 2^32`) and
`cmp xI, xT`. -/
def bound (r : Regs) (n : Nat) : Code :=
  if n < 4096 then [cmpImm r.idx n] else Frame.movInto r.tmp n ++ [cmpReg r.idx r.tmp]

/-- The bounds check: the comparison, then `b.hs dflt`. -/
def checkCode (r : Regs) (n : Nat) (dflt : Kraken.Label) : Code := bound r n ++ [bhs dflt]

end AArch64Asm.Jump

namespace AArch64Asm

/-- **A declared jump table** (`Target.jumpTables`; `Jump.decl`, `Jump.checkedDecl`): the label of
its base, its cases in order (slot `k` the word `cases[k] + 4k - .` at base `+ 4k`), the
dispatch's registers and, for `Jump.tableChecked`, its default. The checker finds the dispatch it
describes in the program (`dispatch`) and checks the table, the cases and the default against it
(`Interface.tableErrors`). -/
structure JumpTableDecl where
  base : Kraken.Label
  cases : List Kraken.Label
  regs : Jump.Regs
  dflt : Option Kraken.Label := none
  deriving Repr

instance : Inhabited JumpTableDecl := ⟨⟨"", [], ⟨.X0, .X1, by decide⟩, none⟩⟩

/-- The dispatch the declaration describes: `Jump.checkCode` for its cases and default (for a
bounds-checked table), then `Jump.code`. -/
def JumpTableDecl.dispatch (d : JumpTableDecl) : Code :=
  (match d.dflt with
   | some dflt => Jump.checkCode d.regs d.cases.length dflt
   | none => []) ++ Jump.code d.base d.regs

end AArch64Asm
