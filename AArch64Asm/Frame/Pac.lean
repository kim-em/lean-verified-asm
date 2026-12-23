/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Code

/-!
# Return-address signing: the values and the environment

Milestone 21, step 21.8a. A frame with `FrameConfig.pacRet` signs its return address at entry
(`paciasp`, `sign`) and authenticates it in every epilogue (`autiasp; ret` or `retaa`,
`retProg`). The frame contracts (`AArch64Asm.Frame.Spec`, `Frame.Trace`, `Frame.DynFunction`)
keep the logical return address `ra` apart from the value the function keeps in `x30` and in its
record, the **link-register value** `lr` (`FrameConfig.lr`): `ra` signed with key A and the entry
`sp`, or `ra` itself without signing. Their PAC premise is `PacReady`, and the PAuth state the
epilogue authenticates with must be the entry's (`KeysKept`).

Kraken's model (`Kraken.AArch64.PAuth`) has the PAC algorithm as an instance argument
(`PACFunction`), which every contract takes, so a contract holds for every algorithm. "No
PAuth" is `MachineData.pauth = none`, a processor without FEAT_PAuth, on which `paciasp` and
`autiasp` are `nop`s and `retaa` is UNDEFINED; a disabled key (`PAuth.enableA = false`) signs and
authenticates nothing. `Pac.lr` covers both: it is `ra` without FEAT_PAuth, and
`PAuth.sign` (the identity for a disabled key) with it. `PACFunction.unimplemented` is only the
algorithm Kraken runs programs with when there is no PAuth; a contract does not single it out.

* `Pac.lr`: the value `paciasp` leaves in `x30`.
* `Pac.Signable`: the return address is an untagged address of the lower range, outside the
  PAC field (`PAuth.field` of the lower range, and bits 55 to 63). Authentication then gives it
  back (`Pac.auth_lr`, in `AArch64Asm.Frame.Proof.Pac`), and it is canonical, so it is never a
  failed authentication's target (`Pac.failedTarget_ne`).
* `Pac.ValidRanges`: `bottomPACBit` at most 52 in both address ranges, the values the
  architecture allows without FEAT_PAuth2, and every Linux VA size.
-/

open Kraken.AArch64

@[expose] public section

namespace AArch64Asm.Frame

namespace Pac

/-- **The signed return address**, as `paciasp` leaves it in `x30` when `x30 = ra` and
`sp = E`: `ra` without FEAT_PAuth (`paciasp` is a `nop`), `PAuth.sign` with it (which is `ra`
itself when the key is disabled). -/
def lr [PACFunction] (pauth : Option PAuth) (key : PACKey) (ra : Int64) (E : BitVec 64) : Int64 :=
  match pauth with
  | none => ra
  | some pa => Int64.ofBitVec (pa.sign key ra.toBitVec E)

/-- **The return address is signable**: with FEAT_PAuth, an address of the lower range (bit 55
clear), untagged (bits 56 to 63 clear) and outside the lower range's PAC field
(`PAuth.field`, bits 54 down to `bottomPACBit`): `ra & (field | bits 63..55) = 0`. Without
FEAT_PAuth nothing is asked. A `bl`-formed return address of a Linux process is one (decision 44:
code addresses are untagged). -/
def Signable : Option PAuth → Int64 → Prop
  | none, _ => True
  | some pa, ra => ra.toBitVec &&&
      (PAuth.field pa.lower.tbi pa.lower.bottomPACBit ||| PAuth.bitRange 63 55) = 0

/-- **Valid translation parameters**: `bottomPACBit` at most 52 in both address ranges (Kraken
does not check it; the pseudocode asserts it without FEAT_PAuth2). Then a failed
authentication's error code, and a failed XOR's corruption, lie in the extension bits
(`Pac.failedTarget_not_canonical`). -/
def ValidRanges : Option PAuth → Prop
  | none => True
  | some pa => pa.lower.bottomPACBit ≤ 52 ∧ pa.upper.bottomPACBit ≤ 52

end Pac

/-- **The link-register value** of a function with frame `cfg` entered with return address `ra`
at `sp = E` in PAuth state `pauth`: what its record holds and, without a record, its `x30`
between the signing and the authentication. With `pacRet`, `ra` signed with key A (`Pac.lr`);
without, `ra`. -/
def FrameConfig.lr [PACFunction] (cfg : FrameConfig) (pauth : Option PAuth) (ra : Int64)
    (E : BitVec 64) : Int64 :=
  if cfg.pacRet.isSome then Pac.lr pauth .A ra E else ra

/-- **The PAC premise of a frame contract**, for a function with frame `cfg` entered in `t` with
return address `ra`. With `pacRet`: valid translation parameters, a signable `ra`, and FEAT_PAuth
when the epilogues use `retaa`. Without `pacRet`, nothing.

**Platform assumption A8: PSTATE.PACM is clear** at the signing (`paciasp`) and at the
authentication (`autiasp`, `retaa`). With PACM set (FEAT_PAuth_LR), `paciasp` adds the PC as a
second modifier and `autiasp`/`retaa` use `x16`, so the pair would not match. Kraken has no PACM
state: its PAuth semantics are those with PACM clear, so this premise cannot be a hypothesis over
`MachineData`, and a `Prop` standing for it would be either `True` (claiming nothing) or an
uninterpreted constant no caller could discharge. It is therefore part of every contract that
asks `PacReady`, as an assumption of the model about the platform (`docs/ASM-aarch64.md`, "Model
assumption: PSTATE.PACM is clear (A8)"). The code `Frame.function` emits relies on it and does
not establish it: no `PACM` hint is emitted, but on a FEAT_PAuth_LR platform that permits PACM an
exception return can set it from SPSR bit 35 (`IsPACMEnabled`). Necessary conditions for that
at EL0, not the full platform test: `SCTLR2_EL1.EnPACM0` set when `SCTLR2_EL1` is enabled (and
`HCRX_EL2.PACMEn` when EL2 is enabled), or, at the EL0 of a VHE host, `SCTLR2_EL2.EnPACM0` set
when `SCTLR2_EL2` is enabled, with no `HCRX_EL2` gate; a disabled register reads as zero (for
example with `SCR_EL3.SCTLR2En = 0`). Linux never sets `SCTLR2_EL1.EnPACM0` and strips SPSR bit
35 on `rt_sigreturn` and ptrace; on a VHE host `SCTLR2_EL2.EnPACM0` must be checked as well. -/
def PacReady (cfg : FrameConfig) (t : MachineData) (ra : Int64) : Prop :=
  cfg.pacRet.isSome → Pac.ValidRanges t.pauth ∧ Pac.Signable t.pauth ra ∧
    (cfg.pacRet = some .combined → t.pauth.isSome)

/-- **The PAuth state is the entry's** (the keys, their enables and the address ranges), for a
function with frame `cfg` entered in `t`, as its epilogue needs it to authenticate the signature
its entry made. Without `pacRet`, nothing. Assumption A3 of milestone 21: no callee resets or
disables the keys, or changes the address regime. The body premise of the unprotected
contracts asks it at each callee's return too (`ReturnsFrom`); the protected ones
(`function_correct_sp`, `function_correct_sp_intact`) ask it at body entry, and at the body's
exit only with the canary intact. -/
def KeysKept (cfg : FrameConfig) (t s : MachineData) : Prop :=
  cfg.pacRet.isSome → s.pauth = t.pauth

instance (cfg : FrameConfig) (t s : MachineData) : Decidable (KeysKept cfg t s) :=
  inferInstanceAs (Decidable (_ → _))

/-- **What an epilogue may change**, with its return: the epilogue's (`leaveClobbers`) and the
return's (`retFrag`: `x30`, by `autiasp`). -/
def exitClobbers (c : CheckedFrameConfig) : Clobbers :=
  (geometry c.cfg).leaveClobbers ∪ (retFrag c.cfg.pacRet).clobbers

end AArch64Asm.Frame
