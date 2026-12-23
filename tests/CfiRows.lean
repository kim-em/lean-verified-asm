/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import VerifiedAsm.Program.Basic

/-!
# A CFI row interpreter, for the tests of both architectures

`interp cie init cfi n` gives the unwind row (DWARF 5, "Call Frame Information": the CFA rule
and the registers saved at `CFA + off`) before each directive `0..n` of a fragment whose
`.cfi_*` directives are `cfi` (attached to directive indices, as in `VerifiedAsm.Fragment`),
`.cfi_remember_state` saving the whole row, the signing state included,
starting from the row `init`. `cie` is the architecture's CIE row, which `.cfi_restore` returns
a register to: on x86-64 CFA = `%rsp + 8`, on AArch64 CFA = `sp + 0`, with no register saved in
either. The x86-64 block-invariants test (`tests/BlockInvariantsTests.lean`) and the AArch64
frame tests (`tests/A64FrameTests.lean`) use it.
-/

namespace CfiRows

open VerifiedAsm

/-- An unwind row: the CFA rule, the registers saved at `CFA + off`, and whether the return
address is signed (AArch64's `RA_SIGN_STATE`, toggled by `.cfi_negate_ra_state`). -/
structure Row where
  cfaReg : Nat
  cfaOff : Int
  saved : List (Nat × Int) := []
  raSigned : Bool := false
  deriving Repr, Inhabited, BEq

def Row.same (a b : Row) : Bool :=
  a.cfaReg == b.cfaReg && a.cfaOff == b.cfaOff && a.saved.length == b.saved.length &&
    a.saved.all (b.saved.contains ·) && a.raSigned == b.raSigned

def Row.setSaved (r : Row) (reg : Nat) (o : Option Int) : Row :=
  { r with saved := r.saved.filter (·.1 != reg) ++ (match o with | some o => [(reg, o)] | none => []) }

/-- The row before each directive `0..n` (the row at directive `j`'s address, if it is an
instruction): the CFI attached to indices `≤ j`, in emission order, from `init`; `.cfi_restore`
returns a register to its rule in `cie`. -/
def interp (cie init : Row) (cfi : List (Nat × CfiDirective)) (n : Nat) :
    Except String (Array Row) := do
  if cfi.any (·.1 > n) then throw "CFI attached beyond the fragment"
  let mut row := init
  let mut stk : List Row := []
  let mut rows : Array Row := #[]
  for j in [0:n+1] do
    for (k, d) in cfi do
      if k == j then
        match d with
        | .defCfa r o => row := { row with cfaReg := r, cfaOff := o }
        | .defCfaRegister r => row := { row with cfaReg := r }
        | .defCfaOffset o => row := { row with cfaOff := o }
        | .offset r o => row := row.setSaved r (some o)
        | .adjustCfaOffset d => row := { row with cfaOff := row.cfaOff + d }
        | .relOffset r o => row := row.setSaved r (some (o - row.cfaOff))
        | .restore r => row := row.setSaved r (cie.saved.lookup r)
        | .rememberState => stk := row :: stk
        | .restoreState => match stk with
          | r :: rs => row := r; stk := rs
          | [] => throw ".cfi_restore_state without .cfi_remember_state"
        | .negateRaState => row := { row with raSigned := !row.raSigned }
        | .startproc | .endproc => throw ".cfi_startproc/.cfi_endproc inside a fragment"
    rows := rows.push row
  return rows

end CfiRows
