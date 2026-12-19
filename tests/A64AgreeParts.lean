/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Clobbers

/-!
# `Clobbers.Agree`, part by part, for the AArch64 test harnesses

`parts cl s s'` lists the parts of the state that `AArch64Asm.Clobbers.Agree` compares, one per
conjunct and in its order: each general-purpose register, `sp`, NZCV, the exclusive monitor,
the UNKNOWN bytes, the pointer-authentication state and `tpidr_el0`. For each it gives whether
`cl` declares it clobbered (always `false` for the last two, which no clobber set covers) and
whether it is the same in `s'` as in `s`. `problems` is `Agree`'s check, one message per part
that changed without being declared.

Every AArch64 harness that checks clobbers goes through `parts`, so none of them can miss a part
when `Clobbers` gains one (Codex's round 3 of step 20.4: the block copy/set check had missed the
UNKNOWN bytes). Users: `tests/A64BlockInvariantsTests.lean` (`regProblems`,
`Blocks.blockRegProblems`), `tests/A64BlockTests.lean`, `tests/A64BuiltinTests.lean` and
`tests/A64JumpTests.lean`.
-/

namespace A64AgreeParts

open Kraken.AArch64 AArch64Asm

/-- The general-purpose registers `x0`-`x30`, every `XReg`. -/
def xregs : List XReg := [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12,
  .X13, .X14, .X15, .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28,
  .X29, .X30]

/-- One part of the state `Clobbers.Agree` compares. -/
structure Part where
  /-- The check's tag: `regs` for a register, then `sp`, `nzcv`, `excl`, `unknown`, `state`. -/
  tag : String
  /-- The part, as a message names it (`the exclusive monitor`). -/
  name : String
  /-- Whether the name is plural (`the UNKNOWN bytes`). -/
  plural : Bool := false
  /-- Whether `Clobbers` has a flag for it (not the pointer-authentication state or `tpidr_el0`,
  which every fragment keeps). -/
  flag : Bool := true
  /-- Whether the clobber set declares it. -/
  declared : Bool
  /-- Whether it is the same after as before. -/
  same : Bool

/-- `"changed but is not clobbered"`, in the part's number; just `"changed"` without a flag. -/
def Part.undeclared (p : Part) : String :=
  if !p.flag then s!"{p.name} changed"
  else if p.plural then s!"{p.name} changed but are not clobbered"
  else s!"{p.name} changed but is not clobbered"

/-- The registers' parts, one per register. -/
def regParts (cl : Clobbers) (s s' : MachineData) : List Part :=
  xregs.map fun r =>
    { tag := "regs", name := reprStr r, declared := cl.xregs.contains r,
      same := s.regs.getXReg r == s'.regs.getXReg r }

/-- The other parts, in `Agree`'s order: `sp`, NZCV, the exclusive monitor, the UNKNOWN bytes
(each with its `Clobbers` flag), and the pointer-authentication state and `tpidr_el0` (none). -/
def stateParts (cl : Clobbers) (s s' : MachineData) : List Part :=
  [{ tag := "sp", name := "sp", declared := cl.sp, same := s.regs.SP == s'.regs.SP },
   { tag := "nzcv", name := "NZCV", declared := cl.nzcv, same := s.status == s'.status },
   { tag := "excl", name := "the exclusive monitor", declared := cl.excl,
     same := s.excl == s'.excl },
   { tag := "unknown", name := "the UNKNOWN bytes", plural := true, declared := cl.unknown,
     same := s.unknownMem == s'.unknownMem },
   { tag := "state", name := "the pointer-authentication state", flag := false,
     declared := false, same := s.pauth == s'.pauth },
   { tag := "state", name := "tpidr_el0", flag := false, declared := false,
     same := s.tpidrEL0 == s'.tpidrEL0 }]

/-- Every part `Clobbers.Agree` compares. -/
def parts (cl : Clobbers) (s s' : MachineData) : List Part :=
  regParts cl s s' ++ stateParts cl s s'

/-- The part's problem, tagged, if it changed without being declared. -/
def Part.problem? (p : Part) : Option (String × String) :=
  if p.declared || p.same then none else some (p.tag, p.undeclared)

/-- `Clobbers.Agree cl s s'`, checked: each part that changed without being declared, tagged. -/
def problems (cl : Clobbers) (s s' : MachineData) : List (String × String) :=
  (parts cl s s').filterMap Part.problem?

/-- Whether `Clobbers.Agree cl s s'` holds. -/
def agrees (cl : Clobbers) (s s' : MachineData) : Bool := (problems cl s s').isEmpty

end A64AgreeParts
