/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.FunctionP

/-!
# Return-address signing: integrity of the signed epilogue

Milestone 21, step 21.8b. What a signed epilogue (`leave c`, then `autiasp; ret` or `retaa`) does
with an **arbitrary** value `v` in its frame record (or in `x30`), the slot an attacker may have
overwritten, over Kraken's PAuth model and for every PAC algorithm (`PACFunction`):

* **a failed authentication leaves** (`Pac.autisp_fail_step`, `Pac.reta_fail_step`): when
  Kraken's `PAuth.auth` gives `none` (a PAC Fail exception: FEAT_FPAC for `autiasp`,
  FEAT_FPACCOMBINE for `retaa` too), the instruction's effect is the fetch access around a
  `pac_fail` leaf, so no step leads anywhere (`Pac.autiasp_fail_stuck`, `Pac.retaa_fail_stuck`);
* **the epilogue's integrity** (`pacEpilogue_integrity`): from `FrameInv` with `v`, every raw run
  reaches the authenticating instruction in `AfterLeave` with `v`, and from there either the
  authentication faults (`pac_fail`, nothing runs after it) or it gives a value `a` and the
  return branches to `a` (`autiasp; ret`) or to `PAuth.branchAddr a` (`retaa`), `Pac.AuthRet`;
* **its corollaries**: a failed authentication that gives a value (`Pac.AuthFails`: `.PAuth`'s
  error code, `.PAuth2`'s and `.FPAC`'s XORed address) branches to a non-canonical address
  (`pacEpilogue_failed`), so never into the unit when its code is at canonical addresses
  (`pacEpilogue_failed_outside`); the genuine signature returns to `ra` (`pacEpilogue_genuine`);
* **the canonical-code premise** (`Pac.CodeCanonical`), kept as a contract premise: canonicity
  depends on the runtime translation regime (`PAuthRange.bottomPACBit`, from TCR_ELx.TxSZ),
  which the layout cannot know. A unit laid out below `2 ^ bottomPACBit` of the lower range
  meets it (`Pac.codeCanonical_of_lt`, from `Pac.canonical_of_lt`).

**Hardware correspondence (A6).** Kraken faults at the authenticating instruction itself only with
FEAT_FPAC (`autiasp`) or FEAT_FPACCOMBINE (`retaa`); otherwise the authentication returns a
corrupted value and hardware without FPAC faults at the branch through it (an instruction abort on a
non-canonical address), where Kraken branches to it. For `autiasp; ret` and for `retaa` the outcomes
agree: the run never reaches a canonical address, in particular no address of a unit whose code is
canonical. Kraken's `ret` branches to the authentication's raw result `a`, and hardware's through
`AArch64_BranchAddr` (`branchAddr a`, which differs from `a` under instruction TBI when `a`'s top
byte is tagged): the theorems state Kraken's target (`Pac.authTarget`), and the hardware's
(`Pac.hwTarget`) where they claim it, both non-canonical after a failed authentication, and both
`ra` for the genuine signature. All of this is scoped to `Pac.Signable` return addresses signed with
key A and the modifier `sp = E`, the entry `sp`.

**The platforms it holds on.** The correspondence is claimed only for platforms where the
return's checks Kraken does not model are off or met:
* **A8, PSTATE.PACM clear** (`PacReady`'s docstring) at `paciasp`, `autiasp` and `retaa`: with
  PACM set, FEAT_PAuth_LR's `autiasp` and `retaa` authenticate with a second modifier (`x16`, and
  `paciasp` signs with the PC), which Kraken's PAuth model, with PACM clear, does not have. With
  PACM clear the second modifier is unused, and the instructions are the ones modelled here;
* **PAuth instructions not trapped to EL2 or EL3**: with key A enabled, `HCR_EL2.API = 0` (EL2
  enabled, in a non-host EL0 guest) or `SCR_EL3.API = 0` traps `paciasp`, `autiasp` and `retaa`
  before they sign or authenticate. Kraken's PAuth model assumes both bits set (no such trap), so
  the theorems say nothing of a trapped instruction; on a platform that traps them and emulates
  or refuses them, the hardware reading does not apply;
* **BTI-compatible entry to the authenticating instruction**: on a guarded page (FEAT_BTI,
  `GP` set) with `PSTATE.BTYPE` nonzero, `autiasp` or `retaa` takes a Branch Target exception
  before it authenticates. Kraken's PAuth model leaves the BTYPE checks out, so the theorems say
  nothing of that exception. The epilogue's own control flow reaches the instruction in sequence,
  with `BTYPE = 0`; a run that branches to it indirectly on a guarded page is outside these
  theorems' hardware reading;
* **FEAT_GCS disabled, or its check met**: with the Guarded Control Stack enabled, `ret` and
  `retaa` also compare their target with the GCS's top entry and fault on a mismatch, so a
  tampered target faults there even when the authentication succeeds. Kraken models no GCS, so
  the theorems say nothing of that check: on such a platform the run faults at least as often as
  they say. The emitted objects never mark GCS (the property note's GCS bit is clear,
  `AArch64Asm.Program.AArch64`), so a loader that enables GCS only for marked objects leaves it
  off; a program that enables it otherwise is outside these theorems' hardware reading.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

namespace Pac

variable [PACFunction]

/-! ## A failed authentication leaves -/

section Fail

variable {L : Kraken.Labels} {R : SymbolResolver} {s : MachineData}
  {q : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- **A failed `autiasp` faults**: with FEAT_PAuth, when the authentication of `x30` with key A
and `sp` is a PAC Fail exception (`PAuth.auth` gives `none`: FEAT_FPAC, or FEAT_FPACCOMBINE), the
instruction's effect is the fetch access around a `pac_fail` leaf, whatever the continuations. -/
theorem autisp_fail_step {pa : PAuth} (hp : s.pauth = some pa)
    (ha : pa.auth .A false s.regs.X30.toBitVec s.regs.SP.toBitVec = none) :
    @Directive.interp L _ R autiaspInstr s q next jmp =
      .require_exec_access q (fun _ => .pac_fail) := by
  simp only [autiaspInstr, Emit.ins, Directive.interp, Instr.interp, Operation.interp, hp,
    x30_bits', sp_bits, ha]

/-- **A failed `retaa` faults**: with FEAT_PAuth, when the combined authentication of `x30` with
key A and `sp` is a PAC Fail exception (`PAuth.auth` gives `none`: FEAT_FPACCOMBINE), the
instruction's effect is the fetch access around a `pac_fail` leaf, whatever the continuations. -/
theorem reta_fail_step {pa : PAuth} (hp : s.pauth = some pa)
    (ha : pa.auth .A true s.regs.X30.toBitVec s.regs.SP.toBitVec = none) :
    @Directive.interp L _ R retaaInstr s q next jmp =
      .require_exec_access q (fun _ => .pac_fail) := by
  simp only [retaaInstr, Emit.ins, Directive.interp, Instr.interp, Operation.interp, hp,
    x30_bits', sp_bits, ha]

end Fail

omit [PACFunction] in
/-- An instruction takes space. -/
theorem size_pos_at {W : Code} [l : WellFormedLayout W] {k : Nat} {i : Instr}
    (hk : W[k]? = some (.instr i)) : 0 < l.size k := by
  simp only [Kraken.Layout.size, hk]
  exact l.instrSize_pos k

/-- **The step at a failed `autiasp`** (index `k` of a unit linked against any resolver) is the
fetch access around a `pac_fail` leaf. -/
theorem autiasp_fail_eff (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    (hk : W[k]? = some autiaspInstr) {u : MachineData} {pa : PAuth} (hp : u.pauth = some pa)
    (ha : pa.auth .A false u.regs.X30.toBitVec u.regs.SP.toBitVec = none) :
    effOf R W.toExecutable ⟨u, W.toExecutable.addrOf k⟩ =
      .require_exec_access ⟨W.toExecutable.addrOf k, W.toExecutable.addrOf (k + 1)⟩
        fun _ => .pac_fail := by
  rw [effOf_at R hk (size_pos_at hk) u]
  exact autisp_fail_step hp ha

/-- **The step at a failed `retaa`** (index `k`) is the fetch access around a `pac_fail`
leaf. -/
theorem retaa_fail_eff (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    (hk : W[k]? = some retaaInstr) {u : MachineData} {pa : PAuth} (hp : u.pauth = some pa)
    (ha : pa.auth .A true u.regs.X30.toBitVec u.regs.SP.toBitVec = none) :
    effOf R W.toExecutable ⟨u, W.toExecutable.addrOf k⟩ =
      .require_exec_access ⟨W.toExecutable.addrOf k, W.toExecutable.addrOf (k + 1)⟩
        fun _ => .pac_fail := by
  rw [effOf_at R hk (size_pos_at hk) u]
  exact reta_fail_step hp ha

/-- **No step leaves a `pac_fail`**: a state whose step is the fetch access around a `pac_fail`
leaf has no successor. -/
theorem stuck_of_pacFail {R : SymbolResolver} {X : Executable} {st : MachineState}
    {q : Std.Rco Int64} (h : effOf R X st = .require_exec_access q fun _ => .pac_fail)
    (mid : MachineState → Prop) : ¬@step1 _ R X st mid := by
  show ¬(effOf R X st).All mid
  rw [h]
  exact id

/-- **A failed `autiasp` stops the run**: at index `k`, no step from the state. -/
theorem autiasp_fail_stuck (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    (hk : W[k]? = some autiaspInstr) {u : MachineData} {pa : PAuth} (hp : u.pauth = some pa)
    (ha : pa.auth .A false u.regs.X30.toBitVec u.regs.SP.toBitVec = none)
    (mid : MachineState → Prop) :
    ¬@step1 _ R W.toExecutable ⟨u, W.toExecutable.addrOf k⟩ mid :=
  stuck_of_pacFail (autiasp_fail_eff R hk hp ha) mid

/-- **A failed `retaa` stops the run**: at index `k`, no step from the state. -/
theorem retaa_fail_stuck (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    (hk : W[k]? = some retaaInstr) {u : MachineData} {pa : PAuth} (hp : u.pauth = some pa)
    (ha : pa.auth .A true u.regs.X30.toBitVec u.regs.SP.toBitVec = none)
    (mid : MachineState → Prop) :
    ¬@step1 _ R W.toExecutable ⟨u, W.toExecutable.addrOf k⟩ mid :=
  stuck_of_pacFail (retaa_fail_eff R hk hp ha) mid

/-! ## The authenticated return, from any value -/

/-- The data after the authenticating instruction, which gave `a`: `x30 = a` after `autiasp`,
unchanged after `retaa` (which branches without writing `x30`). -/
def authData (m : PacRet) (a : BitVec 64) (u : MachineData) : MachineData :=
  match m with
  | .adjacent => { u with regs := u.regs.setXReg .X30 a }
  | .combined => u

/-- The return's target after an authentication that gave `a`, as Kraken models it: `a` itself
for `autiasp; ret` (`ret` branches to `x30`), `PAuth.branchAddr a` for `retaa`. On hardware,
plain `ret` too branches through `AArch64_BranchAddr` (`BranchTo`), which under instruction TBI
clears or sets the top byte: its architectural target is `branchAddr a`, which is `a` when
`branchAddr a = a` (for a signable `a`, `Pac.branchAddr_signable`). `Pac.hwTarget` is that
target for both forms. -/
def authTarget (pa : PAuth) (m : PacRet) (a : BitVec 64) : Int64 :=
  match m with
  | .adjacent => Int64.ofBitVec a
  | .combined => Int64.ofBitVec (pa.branchAddr a)

/-- **The hardware's return target** after an authentication that gave `a`, for both forms:
`PAuth.branchAddr a` (`BranchTo` applies `AArch64_BranchAddr` to `ret`'s and `retaa`'s target
alike). It is `authTarget` for `retaa` (`hwTarget_combined`), and for `autiasp; ret` when
`branchAddr a = a`. -/
def hwTarget (pa : PAuth) (a : BitVec 64) : Int64 := Int64.ofBitVec (pa.branchAddr a)

theorem hwTarget_combined (pa : PAuth) (a : BitVec 64) :
    hwTarget pa a = authTarget pa .combined a :=
  rfl

/-- **The return after an authentication that gave `a`**, from `u` at index `k` (the
authenticating instruction): `autiasp` steps to `k + 1` with `x30 = a` and `ret` to `a`; `retaa`
steps to `branchAddr a`. Each step is aligned and determined. -/
def AuthRet (R : SymbolResolver) (W : Code) [WellFormedLayout W] (k : Nat) (pa : PAuth)
    (m : PacRet) (a : BitVec 64) (u : MachineData) : Prop :=
  match m with
  | .adjacent =>
    alignedStep R W.toExecutable ⟨u, W.toExecutable.addrOf k⟩
        (· = ⟨authData .adjacent a u, W.toExecutable.addrOf (k + 1)⟩) ∧
      alignedStep R W.toExecutable ⟨authData .adjacent a u, W.toExecutable.addrOf (k + 1)⟩
        (· = ⟨authData .adjacent a u, authTarget pa .adjacent a⟩)
  | .combined =>
    alignedStep R W.toExecutable ⟨u, W.toExecutable.addrOf k⟩
      (· = ⟨u, authTarget pa .combined a⟩)

/-- **What the authenticating instruction does with `v`** (`x30 = v`, `sp = E`), at index `k`:
exactly one of a PAC Fail exception (`PAuth.auth` gives `none`; the step is the fetch access
around a `pac_fail` leaf, so nothing runs after it) and a value `a`, with the return to
`authTarget` (`AuthRet`). `combined` is `retaa`'s. -/
def AuthOutcome (R : SymbolResolver) (W : Code) [WellFormedLayout W] (k : Nat) (pa : PAuth)
    (m : PacRet) (E : BitVec 64) (v : Int64) (u : MachineData) : Prop :=
  (pa.auth .A (decide (m = .combined)) v.toBitVec E = none ∧
    effOf R W.toExecutable ⟨u, W.toExecutable.addrOf k⟩ =
      .require_exec_access ⟨W.toExecutable.addrOf k, W.toExecutable.addrOf (k + 1)⟩
        fun _ => .pac_fail) ∨
  ∃ a, pa.auth .A (decide (m = .combined)) v.toBitVec E = some a ∧ AuthRet R W k pa m a u

/-- In the fault case of `AuthOutcome`, no step leaves the authenticating instruction. -/
theorem AuthOutcome.stuck {R : SymbolResolver} {W : Code} [WellFormedLayout W] {k : Nat}
    {pa : PAuth} {m : PacRet} {E : BitVec 64} {v : Int64} {u : MachineData}
    (h : pa.auth .A (decide (m = .combined)) v.toBitVec E = none)
    (ho : AuthOutcome R W k pa m E v u) (mid : MachineState → Prop) :
    ¬@step1 _ R W.toExecutable ⟨u, W.toExecutable.addrOf k⟩ mid := by
  rcases ho with ⟨-, he⟩ | ⟨a, ha, -⟩
  · exact stuck_of_pacFail he mid
  · rw [h] at ha; cases ha

/-- **The authenticating instruction's outcome**, at index `k` where the return (`retProg`) of a
signed frame starts, from an aligned `u` with FEAT_PAuth, `x30 = v` and `sp = E`. -/
theorem authOutcome_of (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    {m : PacRet} (hc : CodeAt W k (retProg (some m))) {u : MachineData} {pa : PAuth}
    {E : BitVec 64} {v : Int64} (ha : SpAligned u) (hp : u.pauth = some pa)
    (h30 : u.regs.X30.toBitVec = v.toBitVec) (hsp : u.regs.SP.toBitVec = E) :
    AuthOutcome R W k pa m E v u := by
  cases m with
  | adjacent =>
    have hk₁ : W[k]? = some autiaspInstr := (CodeAt.cons.1 hc).1
    have hk₂ : W[k + 1]? = some retInstr := (CodeAt.cons.1 (CodeAt.cons.1 hc).2).1
    cases hauth : pa.auth .A false v.toBitVec E with
    | none =>
      refine .inl ⟨hauth, autiasp_fail_eff R hk₁ hp ?_⟩
      rw [h30, hsp]; exact hauth
    | some a =>
      refine .inr ⟨a, hauth, ⟨ha, ?_⟩, ⟨ha, ?_⟩⟩
      · rw [Step.step1_at R hk₁]
        refine Eq.mpr (interp_autiasp (L := W.toExecutable.labels) (R := R)
          (q := Step.range W k) (next := fun s' => .done ⟨s', W.toExecutable.addrOf (k + 1)⟩)
          (jmp := fun a s' => .done ⟨s', a⟩) (P := _) hp (by rw [h30, hsp]; exact hauth)) ?_
        rfl
      · have he : Int64.ofBitVec ((authData .adjacent a u).regs.getRegOrZr (xz .X30)) =
            authTarget pa .adjacent a := by
          rw [x30_bits]; simp only [authData, authTarget, Reg64s.setXReg, UInt64.toBitVec_ofBitVec]
        have := ret_step1 R hk₂ (authData .adjacent a u)
        rw [he] at this
        exact this
  | combined =>
    have hk : W[k]? = some retaaInstr := (CodeAt.cons.1 hc).1
    cases hauth : pa.auth .A true v.toBitVec E with
    | none =>
      refine .inl ⟨hauth, retaa_fail_eff R hk hp ?_⟩
      rw [h30, hsp]; exact hauth
    | some a =>
      refine .inr ⟨a, hauth, ha, ?_⟩
      rw [Step.step1_at R hk]
      refine Eq.mpr (interp_retaa (L := W.toExecutable.labels) (R := R) (q := Step.range W k)
        (next := fun s' => .done ⟨s', W.toExecutable.addrOf (k + 1)⟩)
        (jmp := fun a s' => .done ⟨s', a⟩) (P := _) hp (by rw [h30, hsp]; exact hauth)) ?_
      rfl

/-- **A failed authentication's target is not canonical**, with valid translation parameters,
whenever it gives a value (`AuthFails`: `.PAuth`'s error code, `.PAuth2`'s and `.FPAC`'s XORed
address): neither `a` (`autiasp; ret`) nor `branchAddr a` (`retaa`). -/
theorem authTarget_not_canonical {pa : PAuth} {m : PacRet} {E a : BitVec 64} {v : Int64}
    (hv : ValidRanges (some pa)) (hf : AuthFails pa .A v.toBitVec E)
    (ha : pa.auth .A (decide (m = .combined)) v.toBitVec E = some a) :
    ¬pa.Canonical (authTarget pa m a).toBitVec := by
  cases m with
  | adjacent => simpa [authTarget] using failedAuth_not_canonical hv hf ha
  | combined => simpa [authTarget] using failedTarget_not_canonical hv hf ha

/-- **A failed authentication's hardware target is not canonical either**, for both forms:
`branchAddr a` (`hwTarget`), where plain `ret` under instruction TBI branches on hardware
(`Pac.failedTarget_not_canonical`). -/
theorem hwTarget_not_canonical {pa : PAuth} {m : PacRet} {E a : BitVec 64} {v : Int64}
    (hv : ValidRanges (some pa)) (hf : AuthFails pa .A v.toBitVec E)
    (ha : pa.auth .A (decide (m = .combined)) v.toBitVec E = some a) :
    ¬pa.Canonical (hwTarget pa a).toBitVec := by
  simpa [hwTarget] using failedTarget_not_canonical hv hf ha

/-- **The genuine signature's target is the return address**: for a signable `ra` signed with
key A and `E`, with valid translation parameters, the authentication gives `ra` and the return
branches to `ra`. -/
theorem authTarget_lr {pa : PAuth} {m : PacRet} {E : BitVec 64} {ra : Int64}
    (hv : ValidRanges (some pa)) (hs : Signable (some pa) ra) :
    pa.auth .A (decide (m = .combined)) (lr (some pa) .A ra E).toBitVec E = some ra.toBitVec ∧
      authTarget pa m ra.toBitVec = ra := by
  refine ⟨auth_lr hv hs .A _ E, ?_⟩
  cases m with
  | adjacent => rfl
  | combined => simp only [authTarget, branchAddr_signable hs]; rfl

/-! ## The canonical-code premise -/

/-- **The unit's code is at canonical addresses** for `pa`: every directive address of `W`, and
its end. A contract premise (decision of step 21.8a, kept in 21.8b): canonicity depends on the
runtime translation regime (`PAuthRange.bottomPACBit`, from TCR_ELx.TxSZ), which the layout cannot
know; `codeCanonical_of_lt` discharges it for a unit laid out below `2 ^ bottomPACBit`. -/
def CodeCanonical (pa : PAuth) (W : Code) [Layout W] : Prop :=
  ∀ k ≤ W.length, pa.Canonical (W.toExecutable.addrOf k).toBitVec

omit [PACFunction] in
/-- **An address below `2 ^ bottomPACBit`** of the lower range is canonical, with valid
translation parameters: its bit 55 and every extension bit are clear. -/
theorem canonical_of_lt {pa : PAuth} (hv : ValidRanges (some pa)) {x : BitVec 64}
    (hx : x.toNat < 2 ^ pa.lower.bottomPACBit) : pa.Canonical x := by
  have hb : pa.lower.bottomPACBit ≤ 52 := hv.1
  have hz : ∀ i, pa.lower.bottomPACBit ≤ i → x.getLsbD i = false := fun i hi =>
    Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))
  have h55 : x.getLsbD 55 = false := hz 55 (by omega)
  rw [canonical_iff, h55]
  simp only [PAuth.range, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by omega, fun i h1 _ => hz i h1⟩

omit [PACFunction] in
/-- **A unit laid out below `2 ^ bottomPACBit`** of the lower range meets the canonical-code
premise. -/
theorem codeCanonical_of_lt {pa : PAuth} (hv : ValidRanges (some pa)) {W : Code} [Layout W]
    (h : ∀ k ≤ W.length, (W.toExecutable.addrOf k).toBitVec.toNat < 2 ^ pa.lower.bottomPACBit) :
    CodeCanonical pa W :=
  fun k hk => canonical_of_lt hv (h k hk)

/-- **A failed authentication never branches into a canonical unit**: its target is no address
of `W` (`CodeCanonical`). -/
theorem authTarget_ne_addrOf {pa : PAuth} {m : PacRet} {E a : BitVec 64} {v : Int64}
    (hv : ValidRanges (some pa)) (hf : AuthFails pa .A v.toBitVec E)
    (ha : pa.auth .A (decide (m = .combined)) v.toBitVec E = some a) {W : Code} [Layout W]
    (hW : CodeCanonical pa W) {k : Nat} (hk : k ≤ W.length) :
    authTarget pa m a ≠ W.toExecutable.addrOf k := fun h =>
  authTarget_not_canonical hv hf ha (h ▸ hW k hk)

/-- **Nor does its hardware target** (`hwTarget`, `branchAddr a`, for both forms). -/
theorem hwTarget_ne_addrOf {pa : PAuth} {m : PacRet} {E a : BitVec 64} {v : Int64}
    (hv : ValidRanges (some pa)) (hf : AuthFails pa .A v.toBitVec E)
    (ha : pa.auth .A (decide (m = .combined)) v.toBitVec E = some a) {W : Code} [Layout W]
    (hW : CodeCanonical pa W) {k : Nat} (hk : k ≤ W.length) :
    hwTarget pa a ≠ W.toExecutable.addrOf k := fun h =>
  hwTarget_not_canonical (m := m) hv hf ha (h ▸ hW k hk)

end Pac

/-! ## The signed epilogue's integrity -/

/-- **The signed epilogue's integrity**, from the state before the epilogue. For a checked
configuration `c` with `pacRet = some m`, the epilogue `leave c` at index `i` of `W` with its
return (`retProg`) right after, linked against any resolver, from `s` in `FrameInv` with an
**arbitrary** link-register value `v` (what the record holds when the epilogue reloads it, or
`x30` without a record: a value an attacker may have written) and FEAT_PAuth (`s.pauth = some
pa`): every raw run is aligned at every state and stops first at the authenticating instruction
(`autiasp` or `retaa`, at `i + (leave c).prog.length`) in `AfterLeave` with `v` (`x30 = v`,
`sp = E`, the entry's `sp`), memory unchanged, only the epilogue's clobbers changed and the PAuth
state `pa`; and there, with `combined` `retaa`'s (`Pac.AuthOutcome`), exactly one of
* `pa.auth .A combined v E = none`: the instruction's step is the fetch access around a
  `pac_fail` leaf (`Pac.autisp_fail_step`, `Pac.reta_fail_step`), so no step follows
  (`Pac.AuthOutcome.stuck`). This is FEAT_FPAC's fault at `autiasp` and FEAT_FPACCOMBINE's at
  `retaa` (Kraken's `PAuth.authenticate` gives `none` under `.FPAC` for `autiasp` and under
  `.FPACCombine` for both);
* `pa.auth .A combined v E = some a`: the return branches to `Pac.authTarget` (`a`, after
  `autiasp` writes it to `x30`, for `autiasp; ret`; `branchAddr a` for `retaa`) by determined
  aligned steps (`Pac.AuthRet`), with `sp = E` and memory as at `s`. That is Kraken's target;
  on hardware plain `ret` under instruction TBI branches to `branchAddr a` (`Pac.hwTarget`),
  the same exactly when `branchAddr a = a`.

The run notion is `exitRetAt`'s (`Guarantee` over raw runs) up to the authenticating instruction,
and explicit determined steps after it: a `Guarantee` cannot reach a `pac_fail` (it is a rejection),
and the target `v` chooses may be any address, inside the epilogue too, so a stop at it would not be
a first stop. As hardware behaviour, this is claimed with PSTATE.PACM clear (A8: FEAT_PAuth_LR's
second modifier unused), no EL2 or EL3 trap of the PAuth instructions (`HCR_EL2.API`,
`SCR_EL3.API`), BTI-compatible entry to `autiasp`/`retaa` (`PSTATE.BTYPE`) and FEAT_GCS off or its
return check met (Kraken models no GCS; see the module docstring), and with the epilogue laid out as
AArch64 instructions (`A64Layout`, in `AArch64Asm.Link.Lowering`: 4 bytes each, at multiples of 4).
`WellFormedLayout` and `CodeAt` alone do not give that: `Pac.AuthRet` steps from `autiasp` to
`addrOf (k + 1)`, where hardware falls through to `pc + 4`.

**Two entry points.** This theorem starts before `leave c` and needs `FrameInv`, which the
frame's own run supplies. A caller holding only a restored state at the authenticating
instruction, with `sp = E`, an arbitrary `x30 = v` and no frame invariant, uses
`Pac.authOutcome_of` instead: from `retProg` in place, `sp` aligned, FEAT_PAuth and those two
registers, it gives the same `Pac.AuthOutcome`, which is this theorem's conclusion at its stop. -/
theorem pacEpilogue_integrity [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver)
    {W : Code} [WellFormedLayout W] {i : Nat} {lv : WellFormedLayout (leave c).prog}
    (hsub : @Sub _ _ (leave c).prog lv.toLayout W _ i)
    (hk : CodeAt W (i + (leave c).prog.length) (retProg c.cfg.pacRet)) {m : PacRet}
    (hm : c.cfg.pacRet = some m) {e : Nat} {R' : Mem 64 → Prop} {v : Int64}
    {t s : MachineData} {pa : PAuth} (hs : FrameInv c.cfg e R' v t s) (hpa : s.pauth = some pa) :
    Guarantee machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      (fun st => SpAligned st.data)
      (fun st => AfterLeave c.cfg e R' v t st.data ∧ SpAligned st.data ∧
        memory st.data = memory s ∧ (leave c).clobbers.Agree s st.data ∧
        st.data.pauth = some pa ∧
        Pac.AuthOutcome Rs W (i + (leave c).prog.length) pa m t.regs.SP.toBitVec v st.data)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  rw [hm] at hk
  exact ((Progressing.«at» (leaveProgressing c) (by exact leave_closed c)
    (R := Rs) trivial hsub ⟨e, R', v, t⟩ s hs).congrStop (atEnd_sub hsub)).weaken
      (fun _ h => h) fun st _ ⟨⟨_, hal, hsa, hmem⟩, hag⟩ =>
        ⟨hal, hsa, hmem, hag, hag.2.2.2.2.2.1.trans hpa,
          Pac.authOutcome_of Rs hk hsa (hag.2.2.2.2.2.1.trans hpa) hal.2.2.1 hal.1⟩

/-- **A failed authentication does not return into canonical code** (`pacEpilogue_integrity`): with
valid translation parameters and a failed authentication of `v` (`Pac.AuthFails`), the run stops
first at the authenticating instruction, and there either it faults (`pac_fail`; FEAT_FPAC at
`autiasp`, FEAT_FPACCOMBINE at `retaa`: no step follows) or the return branches (`Pac.AuthRet`) to a
target that is not canonical (`Pac.failedAuth_not_canonical`, `Pac.failedTarget_not_canonical`), and
so is the hardware's target `branchAddr a` (`Pac.hwTarget`, what plain `ret` branches to under
instruction TBI; `Pac.hwTarget_not_canonical`), so each differs from every canonical address: from
the return address of every `Pac.Signable` caller and every address of a unit whose code is
canonical (`pacEpilogue_failed_outside`). Non-FPAC hardware faults at that branch. The hardware
reading assumes PSTATE.PACM clear (A8), no EL2 or EL3 trap of the PAuth instructions, BTI-compatible
entry to `autiasp`/`retaa`, FEAT_GCS off or its check met and an `A64Layout` epilogue (the module
docstring). -/
theorem pacEpilogue_failed [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver)
    {W : Code} [WellFormedLayout W] {i : Nat} {lv : WellFormedLayout (leave c).prog}
    (hsub : @Sub _ _ (leave c).prog lv.toLayout W _ i)
    (hk : CodeAt W (i + (leave c).prog.length) (retProg c.cfg.pacRet)) {m : PacRet}
    (hm : c.cfg.pacRet = some m) {e : Nat} {R' : Mem 64 → Prop} {v : Int64}
    {t s : MachineData} {pa : PAuth} (hs : FrameInv c.cfg e R' v t s) (hpa : s.pauth = some pa)
    (hv : Pac.ValidRanges (some pa)) (hf : Pac.AuthFails pa .A v.toBitVec t.regs.SP.toBitVec) :
    Guarantee machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      (fun st => SpAligned st.data)
      (fun st => AfterLeave c.cfg e R' v t st.data ∧
        ((∀ mid, ¬@step1 _ Rs W.toExecutable
          ⟨st.data, W.toExecutable.addrOf (i + (leave c).prog.length)⟩ mid) ∨
          ∃ a, Pac.AuthRet Rs W (i + (leave c).prog.length) pa m a st.data ∧
            ¬pa.Canonical (Pac.authTarget pa m a).toBitVec ∧
            ¬pa.Canonical (Pac.hwTarget pa a).toBitVec))
      ⟨s, W.toExecutable.addrOf i⟩ :=
  (pacEpilogue_integrity c Rs hsub hk hm hs hpa).weaken (fun _ h => h)
    fun _ _ ⟨hal, _, _, _, _, ho⟩ => by
      refine ⟨hal, ?_⟩
      rcases ho with ⟨-, he⟩ | ⟨a, ha, hr⟩
      · exact .inl (Pac.stuck_of_pacFail he)
      · exact .inr ⟨a, hr, Pac.authTarget_not_canonical hv hf ha,
          Pac.hwTarget_not_canonical (m := m) hv hf ha⟩

/-- **A failed authentication never returns into the unit** when its code is at canonical addresses
(`Pac.CodeCanonical`, the contract premise; `Pac.codeCanonical_of_lt` discharges it for a unit below
`2 ^ bottomPACBit`): `pacEpilogue_failed`, with the target differing from every address of `W`, and
so does the hardware's target (`Pac.hwTarget`): no directive's address (`addrOf k`) and not the
unit's end, which rules out a modelled instruction at the target. It does not exclude every byte of
the unit's span (`Program.ContainsAddr`): a data directive can span a non-canonical gap. This
theorem, not `pacEpilogue_integrity`, takes the canonical-code premise. The hardware reading assumes
PSTATE.PACM clear (A8), no EL2 or EL3 trap of the PAuth instructions, BTI-compatible entry to
`autiasp`/`retaa`, FEAT_GCS off or its check met and an `A64Layout` epilogue. -/
theorem pacEpilogue_failed_outside [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver)
    {W : Code} [WellFormedLayout W] {i : Nat} {lv : WellFormedLayout (leave c).prog}
    (hsub : @Sub _ _ (leave c).prog lv.toLayout W _ i)
    (hk : CodeAt W (i + (leave c).prog.length) (retProg c.cfg.pacRet)) {m : PacRet}
    (hm : c.cfg.pacRet = some m) {e : Nat} {R' : Mem 64 → Prop} {v : Int64}
    {t s : MachineData} {pa : PAuth} (hs : FrameInv c.cfg e R' v t s) (hpa : s.pauth = some pa)
    (hv : Pac.ValidRanges (some pa)) (hf : Pac.AuthFails pa .A v.toBitVec t.regs.SP.toBitVec)
    (hW : Pac.CodeCanonical pa W) :
    Guarantee machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      (fun st => SpAligned st.data)
      (fun st => (∀ mid, ¬@step1 _ Rs W.toExecutable
          ⟨st.data, W.toExecutable.addrOf (i + (leave c).prog.length)⟩ mid) ∨
        ∃ a, Pac.AuthRet Rs W (i + (leave c).prog.length) pa m a st.data ∧
          ∀ k ≤ W.length, Pac.authTarget pa m a ≠ W.toExecutable.addrOf k ∧
            Pac.hwTarget pa a ≠ W.toExecutable.addrOf k)
      ⟨s, W.toExecutable.addrOf i⟩ :=
  (pacEpilogue_integrity c Rs hsub hk hm hs hpa).weaken (fun _ h => h)
    fun _ _ ⟨_, _, _, _, _, ho⟩ => by
      rcases ho with ⟨-, he⟩ | ⟨a, ha, hr⟩
      · exact .inl (Pac.stuck_of_pacFail he)
      · exact .inr ⟨a, hr, fun k hk => ⟨Pac.authTarget_ne_addrOf hv hf ha hW hk,
          Pac.hwTarget_ne_addrOf (m := m) hv hf ha hW hk⟩⟩

/-- **The genuine signature returns to `ra`** (`pacEpilogue_integrity`): with `v` the link-register
value of a `Pac.Signable` `ra` for the entry `t` with FEAT_PAuth (`t.pauth = some pa`) and valid
translation parameters, the authentication gives `ra` (`Pac.auth_lr`) and the return branches to
`ra` (`Pac.AuthRet`, `Pac.authTarget pa m ra = ra`). On hardware, with PSTATE.PACM clear (A8), no
EL2 or EL3 trap of the PAuth instructions (`HCR_EL2.API`, `SCR_EL3.API` set: a trap would stop
`autiasp` or `retaa` before it authenticates), BTI-compatible entry to `autiasp`/`retaa` (a Branch
Target exception would too) and FEAT_GCS off or its check met (a GCS whose top entry is not `ra`
would fault the return), with an `A64Layout` epilogue; the hardware's target `branchAddr ra` is `ra`
too, `ra` being signable (`Pac.branchAddr_signable`). -/
theorem pacEpilogue_genuine [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver)
    {W : Code} [WellFormedLayout W] {i : Nat} {lv : WellFormedLayout (leave c).prog}
    (hsub : @Sub _ _ (leave c).prog lv.toLayout W _ i)
    (hk : CodeAt W (i + (leave c).prog.length) (retProg c.cfg.pacRet)) {m : PacRet}
    (hm : c.cfg.pacRet = some m) {e : Nat} {R' : Mem 64 → Prop} {ra : Int64}
    {t s : MachineData} {pa : PAuth}
    (hs : FrameInv c.cfg e R' (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) t s)
    (hpa : s.pauth = some pa) (hpt : t.pauth = some pa) (hv : Pac.ValidRanges (some pa))
    (hra : Pac.Signable (some pa) ra) :
    Guarantee machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      (fun st => SpAligned st.data)
      (fun st => AfterLeave c.cfg e R' (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) t st.data ∧
        Pac.AuthRet Rs W (i + (leave c).prog.length) pa m ra.toBitVec st.data ∧
        Pac.authTarget pa m ra.toBitVec = ra)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  have hlr : c.cfg.lr t.pauth ra t.regs.SP.toBitVec =
      Pac.lr (some pa) .A ra t.regs.SP.toBitVec := by
    simp [FrameConfig.lr, hm, hpt]
  obtain ⟨hauth, htgt⟩ := Pac.authTarget_lr (m := m) (E := t.regs.SP.toBitVec) hv hra
  rw [← hlr] at hauth
  refine (pacEpilogue_integrity c Rs hsub hk hm hs hpa).weaken (fun _ h => h)
    fun st _ ⟨hal, _, _, _, _, ho⟩ => ⟨hal, ?_, htgt⟩
  rcases ho with ⟨hn, -⟩ | ⟨a, ha, hr⟩
  · rw [hauth] at hn; cases hn
  · rw [hauth] at ha; cases ha; exact hr

end AArch64Asm.Frame
