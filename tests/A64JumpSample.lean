/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Jump.Table
import AArch64Asm.Interface

/-!
# AArch64 jump-table sample programs

`switchProgram bti sws` is a program of dense switches (`Jump.tableChecked`), one leaf function
`lx_sw{k}(long x)` per switch, built by `Frame.function` with the dispatch as a
`FnPart.dispatch` part (`Jump.tableCheckedPart`): it copies the argument to the index register,
dispatches, and each case (a hole goes to the default) puts its value in `x0` and returns through
an early epilogue. Under `Bti.on` each case label starts with `bti j` (`caseEntry`) unless `pads`
is false (a negative test of the landing-pad check). The tables are in `.rodata`
(`Linked.dataSections`).

Used by `tests/A64JumpTests.lean` (printing, the checkers and runs in Kraken's semantics) and by
`tests/A64JumpHarness.lean`, the harness against C `switch` statements
(`tests/aarch64/jump-harness.sh`).
-/

open Kraken.AArch64 VerifiedAsm AArch64Asm AArch64Asm.Jump

namespace A64JumpSample

/-- A dense switch: the index and scratch registers, the cases (`none`: a hole, which goes to the
default) and the default's value. -/
structure Switch where
  idx : XReg
  tmp : XReg
  cases : List (Option Nat)
  dflt : Nat
  deriving Repr

def caseLabel (k j : Nat) : String := s!".Lc{k}_{j}"
def dfltLabel (k : Nat) : String := s!".Ld{k}"
def tableLabel (k : Nat) : String := s!".LJT{k}"
def fnName (k : Nat) : String := s!"lx_sw{k}"

/-- The label each index reaches: its case's, or the default's for a hole. -/
def Switch.targets (sw : Switch) (k : Nat) : List Kraken.Label :=
  sw.cases.zipIdx.map fun (c, j) => if c.isSome then caseLabel k j else dfltLabel k

def Switch.regs (sw : Switch) : Regs :=
  (Regs.mk? sw.idx sw.tmp).getD ⟨.X1, .X2, by decide⟩

/-- `mov xI, x0` (`add xI, x0, #0`), unless the index is `x0`. -/
def movIdx (idx : XReg) : Code :=
  if idx = .X0 then [] else [Frame.addImm (Frame.xs idx) (Frame.xs .X0) 0]

/-- A case's code: its label, `bti j` under `Bti.on` (when `pads`), its value into `x0`. -/
def caseCode (l : Kraken.Label) (bti : Bti) (pads : Bool) (v : Nat) : Frame.FnPart :=
  .code { prog := .label l :: (if pads then caseEntry bti else []) ++ Frame.movInto .X0 v }

def fnSym (n : String) : Symbol :=
  { name := n, type := .function, definition := some (.atLabel (.untilLabel s!".Lend_{n}")) }

/-- The switches' tables, declared for the checker (`Target.jumpTables`, `Jump.checkedDecl`). -/
def switchDecls (sws : List Switch) : List JumpTableDecl :=
  sws.zipIdx.map fun (sw, k) => checkedDecl (tableLabel k) (dfltLabel k) (sw.targets k) sw.regs

section

variable [PACFunction]

/-- The dispatch of switch `k`. -/
def Switch.block (sw : Switch) (bti : Bti) (k : Nat) : Linked (Mem 64 → Prop) :=
  tableChecked bti (tableLabel k) (dfltLabel k) (sw.targets k) sw.regs

/-- The body of switch `k`'s function. -/
def Switch.parts (sw : Switch) (bti : Bti) (k : Nat) (pads : Bool := true) :
    Except String (List Frame.FnPart) := do
  let d ← tableCheckedPart bti (tableLabel k) (dfltLabel k) (sw.targets k) sw.regs
  return [.code { prog := movIdx sw.idx }, d] ++
  (sw.cases.zipIdx.flatMap fun (c, j) => match c with
    | some v => [caseCode (caseLabel k j) bti pads v, .earlyReturn]
    | none => []) ++
  [caseCode (dfltLabel k) bti pads sw.dflt]

/-- `lx_far(long x)`, which returns `x`: a `tbz x0, #63` over `2 ^ 15` zero bytes, out of its
range, so relaxation rewrites it to `tbnz x0, #63, #8; b .Lfar` and grows `.text` before the
switches, moving their case labels but not their tables. -/
def farFn : List Item :=
  [Item.label "lx_far",
   Item.kraken (Emit.ins (.TBZ (.low (.reg .X0) .W64) 63 (.label ".Lfar"))), .zero (2 ^ 15),
   Item.label ".Lfar", Item.kraken (Emit.ins (.RET (.low (.reg .X30) .W64))),
   Item.label ".Lend_lx_far"]

/-- The program of the switches, or the reason `Frame.function` refused one; with `far`,
`farFn` first. -/
def switchProgram (bti : Bti) (sws : List Switch) (pads : Bool := true) (far : Bool := false) :
    Except String AArch64Asm.Program := do
  let fns ← sws.zipIdx.mapM fun (sw, k) => do
    let items ← Frame.function { leaf := true } (fnName k) (← sw.parts bti k pads)
    return items ++ [Item.label s!".Lend_{fnName k}"]
  return { sections := [{ name := .text, items := (if far then farFn else []) ++ fns.flatten }] ++
             sws.zipIdx.flatMap (fun (sw, k) => (sw.block bti k).dataSections)
           symbols := (if far then [fnSym "lx_far"] else []) ++
             sws.zipIdx.map fun (_, k) => fnSym (fnName k) }

/-- The landing pads the dispatches require (`Linked.landingPads`): the case labels under
`Bti.on`. -/
def switchPads (bti : Bti) (sws : List Switch) : List Kraken.Label :=
  sws.zipIdx.flatMap fun (sw, k) => (sw.block bti k).landingPads

end

end A64JumpSample
