/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Select
public import AArch64Asm.Builtin.Spec

/-!
# Select: the contracts (AArch64)

For every condition code (`al` and `nv` included), both widths and any registers (no case
analysis on any of them) and at every layout, as fragment specifications of the unlinked machine
(`machine.step`; `csel_run` is the run against any resolver):

* `csel_spec`: `csel dst, a, b, cc` leaves in `dst` the low `w` bits of `a` if `cc` holds on NZCV
  before, else those of `b`, zero-extended (`Result`): a W `csel` clears bits 63:32 whichever is
  chosen. Any of `dst`, `a` and `b` may be equal.
* `gpr_spec`: its two-operand instance `csel dst, src, dst, cc`, x86-64's `cmov` shape: `src` if
  `cc` holds, else `dst`'s own low `w` bits (at 32 bits, bits 63:32 are cleared even when the
  condition fails; x86-64's 32-bit `cmov` does the same).

Only `dst` changes (`dstClobbers`); NZCV is read and kept. The `Verified` fragments are
`Select.gpr` and `Select.csel`, label-closed, resolver-free and keeping `sp`.
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64

@[expose] public section

namespace AArch64Asm.Select

open VerifiedAsm

/-- The value `csel dst, a, b, cc` leaves in `dst`'s low `w` bits. -/
def cselValue (cc : CondCode) (w : RegWidth) (a b : XReg) (s : MachineData) : BitVec w.bits :=
  if cc.interp s.status then lowBits w.bits (s.regs.getXReg a)
  else lowBits w.bits (s.regs.getXReg b)

/-- The value `gpr` (`csel dst, src, dst, cc`) leaves in `dst`'s low `w` bits. -/
abbrev gprValue (cc : CondCode) (w : RegWidth) (dst src : XReg) (s : MachineData) :
    BitVec w.bits :=
  cselValue cc w src dst s

section

variable [PACFunction]

theorem csel_run (R : SymbolResolver) (cc : CondCode) (w : RegWidth) (dst a b : XReg)
    [WellFormedLayout (cselProg cc w dst a b)] (s : MachineData) :
    Step.Run R (cselProg cc w dst a b)
      (fun st => st.pc = (cselProg cc w dst a b).toExecutable.addrOf
          (cselProg cc w dst a b).length ∧
        Result dst (cselValue cc w a b s) s st.data ∧ (dstClobbers dst).Agree s st.data)
      ⟨s, (cselProg cc w dst a b).toExecutable.addrOf 0⟩ := by
  refine Step.csel (k := 0) rfl ?_
  simp only [getRegOrZr_low_reg, setRegOrZr_low_reg]
  refine Step.done_result rfl dst _ (regWidth_bits_le w) s ?_
  simp only [cselValue, lowBits]

theorem csel_spec (cc : CondCode) (w : RegWidth) (dst a b : XReg)
    [WellFormedLayout (cselProg cc w dst a b)] :
    Kraken.FragmentSpec machine.step (cselProg cc w dst a b) (fun _ => True)
      (fun s s' => Result dst (cselValue cc w a b s) s s' ∧ (dstClobbers dst).Agree s s') :=
  spec_of_run fun s _ => csel_run _ cc w dst a b s

theorem gpr_spec (cc : CondCode) (w : RegWidth) (dst src : XReg)
    [l : WellFormedLayout (gprProg cc w dst src)] :
    Kraken.FragmentSpec machine.step (gprProg cc w dst src) (fun _ => True)
      (fun s s' => Result dst (gprValue cc w dst src s) s s' ∧ (dstClobbers dst).Agree s s') :=
  @csel_spec _ cc w dst src dst l

end

theorem csel_resolverFree (cc : CondCode) (w : RegWidth) (dst a b : XReg) :
    resolverFreeB (cselProg cc w dst a b) = true := rfl

theorem gpr_resolverFree (cc : CondCode) (w : RegWidth) (dst src : XReg) :
    resolverFreeB (gprProg cc w dst src) = true := rfl

theorem csel_keepsSp (cc : CondCode) (w : RegWidth) (dst a b : XReg) :
    keepsSpB (cselProg cc w dst a b) = true := rfl

/-! ## As `Verified` fragments -/

section

variable [PACFunction]

/-- `dst := cc ? a : b` between general-purpose registers, at width `w`. -/
def csel (cc : CondCode) (w : RegWidth) (dst a b : XReg) : Verified Unit where
  prog := cselProg cc w dst a b
  clobbers := dstClobbers dst
  pre _ _ _ := True
  post _ _ s s' := Result dst (cselValue cc w a b s) s s'
  closed := closed_of_nil rfl
  spec l _ := @csel_spec _ cc w dst a b l

/-- `dst := cc ? src : dst` between general-purpose registers, at width `w`. -/
def gpr (cc : CondCode) (w : RegWidth) (dst src : XReg) : Verified Unit where
  prog := gprProg cc w dst src
  clobbers := dstClobbers dst
  pre _ _ _ := True
  post _ _ s s' := Result dst (gprValue cc w dst src s) s s'
  closed := closed_of_nil rfl
  spec l _ := @gpr_spec _ cc w dst src l

end

end AArch64Asm.Select
