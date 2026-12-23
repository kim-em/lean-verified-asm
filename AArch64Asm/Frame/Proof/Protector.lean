/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Function
public import AArch64Asm.Frame.Proof.Dynamic
public import AArch64Asm.Link.Aligned
import Kraken.SeparationTactics
import all Kraken.Separation

/-!
# The stack protector

Milestone 21, step 21.7: the proofs of the stack protector's code (`AArch64Asm.Frame.Code`, "The
stack protector"), in any frame, and the two-outcome contract of a protected static function.
The dynamic form is `AArch64Asm.Frame.Proof.ProtectorDyn`.

**The code.** `fnProgSP c name parts` is the code `Frame.function` emits with a stack protector
(its label and CFI aside): the signing (`sign`: `paciasp` with `pacRet`, nothing without), the
prologue, the canary store (`canaryStore`), the body (`bodyProgSP`, a protected exit `protExit`
for each `earlyReturn`: the canary check `canaryCheck`, with its inline failure call
`b.eq ok; bl __stack_chk_fail; ok:`, then the epilogue and its return `retProg`: `ret`, or with
`pacRet` `autiasp; ret` or `retaa`) and the final protected exit, the `k`-th check's `ok` being
`okLabel name k`. `fnFragSP` is it with the CFI (`fnFragSP_prog`), which the tests compare with
`Frame.function`'s output and read the unwind rows from. The `b.eq` reaches its label 8 bytes on
in every layout, so branch relaxation never rewrites it; the `bl` may be linked to any
displacement (`LinkedAs`), and the run stops at it.

**The guard.** glibc's `__stack_chk_guard` is reached through its GOT slot: under a resolver with
`@symbol? R (.gotEntry .got) __stack_chk_guard = some slot`, `GuardCells slot g G` says the slot
holds the
guard's address `g` (`LinkModel.GotFilled`) and the guard holds `G` (a `Cell`). In a frame entered
with `sp = E`, the canary is the top 8 bytes of the body area (`canaryAddr`, `canary_top`), and
`CanaryBody cfg E v` is the body area with the canary holding `v`.

**The blocks**, as runs at any index of any unit (`CodeAt`), in continuation style:
* `gotLoad_run`: `adrp` and `ldr` through a GOT slot; `ldrReg_run`, `movZero_run`;
  `canaryAddr_run`, `canaryStr_run`, `canaryLdr_run`: the canary's address within `ldr`/`str`'s
  scaled range or, beyond it, in `x16`; `slotAddr_run`, `slotStr_run`, `slotLdr_run`: the same
  for a slot (`CanarySlot`: `sp + co`, or `x29 − 8` through `stur`/`ldur`, at `slotLoc`);
* **`canaryStore_spec`**: the store leaves the canary holding `G`, `x17 = 0`, and changes only
  `x16` and `x17` (`storeClobbers`);
* **`canaryCheck_spec`**: the comparison leaves `CheckOut v G`: only `x16`, `x17` and the flags
  changed (`checkClobbers`), `x16 = x17 = 0`, `Z` set exactly when the canary `v` is `G`, and
  memory unchanged;
* **`canaryCheck_contract`**: with `b.eq ok`, the (linked) failure call and `ok:`, the run goes
  past `ok` when the canary is intact and to the call when it is not, in `CheckOut` either
  way, at any layout of the unit (`ok` is defined once in it: `WellFormedLayout`).

**The frame.** `frameInv_canary_mem` and `frameInvS_canary_mem` take the canary's cell out of the
frame invariant's memory, `bodyArea_canary` puts it back, and `FrameInvS.of_regs` carries the
invariant over code that changes only `x16`, `x17` and the flags. `CanaryExit` is what the check
reads: `sp` aligned, the register it addresses the canary from where the frame put it
(`CanaryBase`: `sp` at the body's, or in a dynamic frame `x29` at the record), and the guard's
cells and the canary's in memory; `FrameInvS.canaryExit` gives it from the frame invariant, and
`slotLoc_canary` that the configuration's slot is then the canary's address.

**The function.** `function_correct_sp`: from `AAPCS64.Call` with the guard in the rest of
memory, and a body that runs from `FrameInvS` with the canary holding `G` to a protected exit in
`CanaryExit` with the canary holding some `v` (`K v`), and in `FrameInvS` with `Q` and the keys
kept (`KeysKept`) if `v = G`: either `v = G` and the function returns to `ra` with
`AAPCS64.Ret`, `Q` and the keys kept, or `v ≠ G` and the run reaches that exit's failure call,
with `sp` at the body's and the cells as the check read them. Nothing of the frame but the canary
need be intact for the second outcome: a body that also overwrites a saved register's slot still
reaches the call. With `pacRet` the frame saves the signed return address (`lr`, as in
`function_correct`), the entry's `PacReady` lets the return authenticate it (`Pac.ret_run`), and
`exitClobbers` is what the epilogue and its return change. `function_correct_sp_intact`: a body
that keeps the canary and the frame returns. The linked code (`fnProgSP_linked`): the frame
code and the protector's hold no call but the failure calls, so linking changes only those
(`LinkedAs.eq_of_noCall`, `protExit_linked`).

The head (`protHead_run`: the signing, the prologue and the store, to the body's start) is shared
with the dynamic form.

**Not here.** The dynamic form, `function_correct_dyn_sp` (`AArch64Asm.Frame.Proof.ProtectorDyn`).
`function_correct_sp`'s body premise is an aligned run, not `FunctionContract`'s `Always` run
with its body invariant (a run of that kind is one, `Always.toAligned`); the trace-level
contracts (`FunctionContractP`) are for unprotected frames. That the failure call unwinds under
the body's row is checked on the emitted CFI (`tests/A64FrameTests.lean`). The link's
obligations (assumption A7 of milestone 21: a guard that keeps its value, a handler that does not
return) are not proved: the contract stops at the failure call.
-/


open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open VerifiedAsm
open AArch64Asm.Link
open Std.ExtHashMap

@[expose] public section

namespace AArch64Asm.Frame


/-! ## The code -/

/-- The canary store, for a checked configuration (`Geometry.canaryStore`). -/
def canaryStore (c : CheckedFrameConfig) : Fragment := (geometry c.cfg).canaryStore

/-- The canary check with its failure call, skipping to `ok`, for a checked configuration. -/
def canaryCheck (c : CheckedFrameConfig) (ok : Kraken.Label) : Fragment :=
  (geometry c.cfg).canaryCheck ok

/-- **A protected exit**: the canary check skipping to `ok`, then the epilogue and its return
(`retProg`). -/
def protExit (c : CheckedFrameConfig) (ok : Kraken.Label) : Code :=
  (canaryCheck c ok).prog ++ (epilogue c false).prog

/-- The number of early returns. -/
def earlyCount (parts : List FnPart) : Nat := parts.countP (· matches .earlyReturn)

/-- A protected function's body as code, its early exits numbered from `n`: as `bodyProg`, with
a protected exit (`protExit`, skipping to `okLabel name n`) for the `n`-th `earlyReturn`. -/
def bodyProgSP (c : CheckedFrameConfig) (name : String) : Nat → List FnPart → Code
  | _, [] => []
  | n, .code f :: ps | n, .dispatch f _ :: ps | n, .dynAlloc _ _ _ _ f :: ps
  | n, .alloca _ _ _ _ f :: ps | n, .mark _ f :: ps | n, .release _ _ f :: ps =>
    f.prog ++ bodyProgSP c name n ps
  | n, .earlyReturn :: ps => protExit c (okLabel name n) ++ bodyProgSP c name (n + 1) ps

/-- The indices in `bodyProgSP c name n parts`, from `k`, where a protected exit starts: each
`earlyReturn`'s, then the final one's, at the end. -/
def exitsFromSP (c : CheckedFrameConfig) (name : String) : Nat → Nat → List FnPart → List Nat
  | _, k, [] => [k]
  | n, k, .code f :: ps | n, k, .dispatch f _ :: ps | n, k, .dynAlloc _ _ _ _ f :: ps
  | n, k, .alloca _ _ _ _ f :: ps | n, k, .mark _ f :: ps | n, k, .release _ _ f :: ps =>
    exitsFromSP c name n (k + f.prog.length) ps
  | n, k, .earlyReturn :: ps =>
    k :: exitsFromSP c name (n + 1) (k + (protExit c (okLabel name n)).length) ps

/-- The indices in `bodyProgSP c name 0 parts` where a protected exit starts. -/
def exitsSP (c : CheckedFrameConfig) (name : String) (parts : List FnPart) : List Nat :=
  exitsFromSP c name 0 0 parts

/-- **The code of the protected function `name`**, as `Frame.function` emits it (its label and
CFI aside) with a stack protector: the signing (`sign`, nothing without `pacRet`), the prologue,
the canary store, the body (`bodyProgSP`) and the final protected exit, the `k`-th exit's check
skipping to `okLabel name k`. -/
def fnProgSP (c : CheckedFrameConfig) (name : String) (parts : List FnPart) : Code :=
  (sign c).prog ++ ((enter c (probeLabel name)).prog ++ ((canaryStore c).prog ++
    (bodyProgSP c name 0 parts ++ protExit c (okLabel name (earlyCount parts)))))

/-- A protected body's fragments, with their CFI, its early exits numbered from `n`: each
part's, and for the `n`-th `earlyReturn` the early protected exit
`Geometry.exitFrag (okLabel name n) (last := false)`. -/
def bodyFragsSP (c : CheckedFrameConfig) (name : String) : Nat → List FnPart → List Fragment
  | _, [] => []
  | n, .code f :: ps | n, .dispatch f _ :: ps | n, .dynAlloc _ _ _ _ f :: ps
  | n, .alloca _ _ _ _ f :: ps | n, .mark _ f :: ps | n, .release _ _ f :: ps =>
    f :: bodyFragsSP c name n ps
  | n, .earlyReturn :: ps =>
    (geometry c.cfg).exitFrag (okLabel name n) false :: bodyFragsSP c name (n + 1) ps

/-- **The protected function as a fragment**, with the CFI `Frame.function` emits between its
directives (`.cfi_startproc` and `.cfi_endproc` aside): the signing, the prologue, the canary
store, the body and the final exit. Its code is `fnProgSP` (`fnFragSP_prog`). -/
def fnFragSP (c : CheckedFrameConfig) (name : String) (parts : List FnPart) : Fragment :=
  concat (sign c :: enter c (probeLabel name) :: canaryStore c ::
    (bodyFragsSP c name 0 parts ++ [(geometry c.cfg).exitFrag (okLabel name (earlyCount parts))]))

/-- A protected frame's geometry addresses the canary at its configuration's slot. -/
theorem geometry_canarySlot {cfg : FrameConfig} (h : cfg.stackProtector = true) :
    (geometry cfg).canarySlot cfg.canaryOff = cfg.canarySlot := by
  simp [Geometry.canarySlot, FrameConfig.canarySlot, geometry_dynamic,
    cfg.noOnePush_bodyBase (by simp [FrameConfig.noOnePush, h])]

theorem canaryStore_prog {c : CheckedFrameConfig} (h : c.cfg.stackProtector = true) :
    (canaryStore c).prog = canaryStoreProg c.cfg.canarySlot := by
  simp [canaryStore, Geometry.canaryStore, h, geometry_canarySlot h]

theorem canaryCheck_prog {c : CheckedFrameConfig} (h : c.cfg.stackProtector = true)
    (ok : Kraken.Label) : (canaryCheck c ok).prog = canaryCheckProg c.cfg.canarySlot ok := by
  simp [canaryCheck, Geometry.canaryCheck, h, geometry_canarySlot h]

theorem exitFrag_prog (c : CheckedFrameConfig) (ok : Kraken.Label) (last : Bool) :
    ((geometry c.cfg).exitFrag ok last).prog = protExit c ok := by
  show (canaryCheck c ok).prog ++ ((geometry c.cfg).epilogueFrag last).prog =
    (canaryCheck c ok).prog ++ ((geometry c.cfg).epilogueFrag false).prog
  rw [(geometry c.cfg).epilogueFrag_prog, (geometry c.cfg).epilogueFrag_prog]

theorem bodyFragsSP_prog (c : CheckedFrameConfig) (name : String) :
    ∀ n parts, (bodyFragsSP c name n parts).flatMap (·.prog) = bodyProgSP c name n parts
  | _, [] => rfl
  | n, .code f :: ps | n, .dispatch f _ :: ps | n, .dynAlloc _ _ _ _ f :: ps
  | n, .alloca _ _ _ _ f :: ps | n, .mark _ f :: ps | n, .release _ _ f :: ps => by
    simp only [bodyFragsSP, List.flatMap_cons, bodyFragsSP_prog c name n ps, bodyProgSP]
  | n, .earlyReturn :: ps => by
    simp only [bodyFragsSP, List.flatMap_cons, bodyFragsSP_prog c name (n + 1) ps, bodyProgSP,
      exitFrag_prog]

theorem fnFragSP_prog (c : CheckedFrameConfig) (name : String) (parts : List FnPart) :
    (fnFragSP c name parts).prog = fnProgSP c name parts := by
  rw [fnFragSP, concat_prog, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
    List.flatMap_append, bodyFragsSP_prog]
  simp [fnProgSP, exitFrag_prog]

/-! ## The memory -/

/-- The canary's address, in a frame entered with `sp = E`: the top 8 bytes of the body area. -/
def canaryAddr (cfg : FrameConfig) (E : BitVec 64) : BitVec 64 :=
  (geometry cfg).bodyAddr E + .ofNat 64 cfg.canaryOff

/-- **The body area of a protected frame** with the canary holding `v`: the bytes below the
canary owned, the canary a cell. -/
def CanaryBody (cfg : FrameConfig) (E : BitVec 64) (v : UInt64) : Mem 64 → Prop :=
  Owned cfg.canaryOff ((geometry cfg).bodyAddr E) ⋆ Cell v (canaryAddr cfg E)

/-- **The guard, through its GOT slot**: the slot at `slot` holds the guard's address `g`, and
the guard at `g` holds `G`. -/
def GuardCells (slot g : Int64) (G : UInt64) : Mem 64 → Prop :=
  LinkModel.GotFilled slot g ⋆ Cell G g.toBitVec

/-! ## One instruction -/

section Steps

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {k : Nat}
  {post : MachineState → Prop} {s : MachineData} {Rest : Mem 64 → Prop}

/-- **`adrp` and `ldr` through `sym`'s GOT slot** (`Emit.gotLoad`) leave the slot's contents `a`
in `r`, and change nothing else. -/
theorem gotLoad_run (sym : Kraken.Label) (r : XReg) {slot a : Int64}
    (hslot : @symbol? R (.gotEntry .got) sym = some slot) (hc : CodeAt p k (Emit.gotLoad sym r))
    (ha : SpAligned s) (hm : s.dmem =⋆ LinkModel.GotFilled slot a ⋆ Rest)
    (h : ARun R p post ⟨{ s with regs := s.regs.setXReg r a.toBitVec },
      p.toExecutable.addrOf (k + 2)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hk := CodeAt.head hc
  have hk1 := CodeAt.head (CodeAt.tail hc)
  refine alignedStep_at (s' := { s with regs := s.regs.setXReg r (Frame.gotPage slot) }) hk ha
    (fun _ _ _ => ?_) ?_
  · simp only [Directive.interp, Instr.interp, Operation.interp,
      MachineData.setRegOrZr, setRegOrZr_low_reg, Kraken.Effects.All, Step.range,
      ConstExpr.interp!, SymbolResolver.symbol!_of_symbol? hslot]
    rw [adrp_got_page]
  · refine alignedStep_at (s' := { s with regs := s.regs.setXReg r a.toBitVec }) hk1
      (by simpa [SpAligned, SP_setXReg] using ha) (fun _ _ _ => ?_) h
    simp only [Directive.interp, Instr.interp, Operation.interp,
      Kraken.Effects.All, AddrOrLit.interpLoad, AddrExpr.interpLoad, AddrExpr.checkSPAlignment,
      AddrExpr.eval, getRegOrSp_low_reg, getXReg_setXReg_self, ConstExpr.interp!,
      SymbolResolver.symbol!_of_symbol? hslot, RegWidth.bits, BitVec.setWidth_eq]
    have hpg := page_add_lo12 slot
    have h1 : BitVec.ofInt 64 slot.toInt = slot.toBitVec := BitVec.ofInt_toInt
    rw [h1] at hpg
    rw [h1, show gotPage slot = slot.toBitVec &&& 18446744073709547520#64 from by
      simp only [gotPage]; congr 1, ofInt_signed_add, hpg]
    simp only [LinkModel.GotFilled] at hm
    rw [load_sep { s with regs := s.regs.setXReg r _ } _ _ _ a.toUInt64.toBytes Rest hm
      (UInt64.toBytes_length _)]
    simp only [Kraken.Effects.All_require_read_access, MachineData.setRegOrZr, setRegOrZr_low_reg,
      setXReg_overwrite, load_bytes_u, BitVec.setWidth_eq]
    rfl

/-- `ldr a, [b]` of a cell. -/
theorem ldrReg_run {a b : XReg} {va : UInt64}
    (hk : p[k]? = some (Emit.ldr a b (.int64 0))) (ha : SpAligned s)
    (hm : s.dmem =⋆ Cell va (s.regs.getXReg b).toBitVec ⋆ Rest)
    (h : ARun R p post ⟨{ s with regs := s.regs.setXReg a va.toBitVec },
      p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  have he : immAddr s.regs (.reg b) 0 none = (s.regs.getXReg b).toBitVec := by
    simp [getRegOrSp64_reg]
  rw [← he] at hm
  refine alignedStep_at hk ha
    (fun _ _ _ => Interp.ldr (b := .reg b) (w := .W64) (c := 0) (xz a) none
      (fun h => nomatch h) hm (Int.toBytes_length _ _)) ?_
  simpa [xz, load_cell] using h

/-- `mov r, #0`. -/
theorem movZero_run {r : XReg} (hk : p[k]? = some (movZero r)) (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with regs := s.regs.setXReg r 0 }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  alignedStep_at hk ha (fun _ _ _ => Interp.movz ..) (by simpa [xz, movShift] using h)

end Steps

/-! ## The canary's address -/

/-- The registers after `canaryAddrProg co`: `x16 = sp + co` beyond the scaled range. -/
def canaryRegs (co : Nat) (regs : Reg64s) : Reg64s :=
  if co ≤ scaledMax then regs else regs.setXReg .X16 (regs.SP.toBitVec + .ofNat 64 co)

/-- The address the operand `canaryMem co` names. -/
def canaryLoc (co : Nat) (regs : Reg64s) : BitVec 64 :=
  if co ≤ scaledMax then regs.SP.toBitVec + .ofNat 64 co else (regs.getXReg .X16).toBitVec

theorem canaryLoc_canaryRegs (co : Nat) (regs : Reg64s) :
    canaryLoc co (canaryRegs co regs) = regs.SP.toBitVec + .ofNat 64 co := by
  unfold canaryLoc canaryRegs
  split <;> simp

@[simp] theorem canaryRegs_SP (co : Nat) (regs : Reg64s) : (canaryRegs co regs).SP = regs.SP := by
  unfold canaryRegs
  split <;> simp

theorem canaryRegs_getXReg (co : Nat) (regs : Reg64s) {r : XReg} (hr : r ≠ .X16) :
    (canaryRegs co regs).getXReg r = regs.getXReg r := by
  unfold canaryRegs
  split <;> simp [hr]

/-- The registers after `slotAddrProg sl`: `canaryRegs`, or unchanged for `x29 − 8`. -/
def slotRegs : CanarySlot → Reg64s → Reg64s
  | .sp co, regs => canaryRegs co regs
  | .fp, regs => regs

/-- The address the canary's access in the slot `sl` names (`canaryStr`, `canaryLdr`). -/
def slotAt : CanarySlot → Reg64s → BitVec 64
  | .sp co, regs => canaryLoc co regs
  | .fp, regs => (regs.getXReg .X29).toBitVec - .ofNat 64 8

/-- **The canary's address in the slot `sl`**, from the registers before its code: `sp + co`, or
`x29 − 8`. -/
def slotLoc : CanarySlot → Reg64s → BitVec 64
  | .sp co, regs => regs.SP.toBitVec + .ofNat 64 co
  | .fp, regs => (regs.getXReg .X29).toBitVec - .ofNat 64 8

theorem slotAt_slotRegs (sl : CanarySlot) (regs : Reg64s) :
    slotAt sl (slotRegs sl regs) = slotLoc sl regs := by
  cases sl
  · exact canaryLoc_canaryRegs _ _
  · rfl

@[simp] theorem slotRegs_SP (sl : CanarySlot) (regs : Reg64s) :
    (slotRegs sl regs).SP = regs.SP := by
  cases sl <;> simp [slotRegs]

theorem slotRegs_getXReg (sl : CanarySlot) (regs : Reg64s) {r : XReg} (hr : r ≠ .X16) :
    (slotRegs sl regs).getXReg r = regs.getXReg r := by
  cases sl
  · exact canaryRegs_getXReg _ _ hr
  · rfl

theorem slotLoc_setXReg (sl : CanarySlot) (regs : Reg64s) {r : XReg} (hr : r ≠ .X29)
    (v : BitVec 64) : slotLoc sl (regs.setXReg r v) = slotLoc sl regs := by
  cases sl
  · simp [slotLoc]
  · simp [slotLoc, getXReg_setXReg_ne _ _ (Ne.symm hr)]

section Runs

variable [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p]
  {k : Nat}
  {post : MachineState → Prop} {s : MachineData} {Rest : Mem 64 → Prop} {co : Nat}

/-- `canaryAddrProg co`: nothing within the scaled range, `x16 := sp + co` beyond it. -/
theorem canaryAddr_run (hc : CodeAt p k (canaryAddrProg co)) (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with regs := canaryRegs co s.regs },
      p.toExecutable.addrOf (k + (canaryAddrProg co).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  unfold canaryAddrProg at hc h
  unfold canaryRegs at h
  by_cases hco : co ≤ scaledMax
  · simp only [hco, ↓reduceIte, List.length_nil, Nat.add_zero] at h
    exact h
  · simp only [hco, ↓reduceIte, List.length_append, List.length_singleton] at hc h
    refine movInto_run (CodeAt.left hc) ha ?_
    refine addX16_run (CodeAt.head (CodeAt.right hc)) (by simpa [SpAligned] using ha) ?_
    simpa [xs, spReg, setXReg_overwrite, Nat.add_assoc] using h

omit [PACFunction] in
theorem immAddr_sp_nat (regs : Reg64s) (co : Nat) :
    immAddr regs .SP (.ofInt co) none = regs.SP.toBitVec + .ofNat 64 co := by
  rw [immAddr_none, getRegOrSp64_sp, toBitVec_ofInt_nat]

omit [PACFunction] in
theorem immAddr_reg_zero (regs : Reg64s) (r : XReg) :
    immAddr regs (.reg r) 0 none = (regs.getXReg r).toBitVec := by
  simp [getRegOrSp64_reg]

/-- `str a, <canary>` over 8 owned bytes. -/
theorem canaryStr_run {a : XReg}
    (hk : p[k]? = some (Emit.ins (.STR (xz a) (canaryMem co)))) (ha : SpAligned s)
    (hm : s.dmem =⋆ Owned 8 (canaryLoc co s.regs) ⋆ Rest)
    (h : ∀ m, (m =⋆ Cell (s.regs.getXReg a) (canaryLoc co s.regs) ⋆ Rest) →
      ARun R p post ⟨{ s with dmem := m }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  unfold canaryMem at hk
  unfold canaryLoc at hm h
  by_cases hco : co ≤ scaledMax
  · simp only [hco, ↓reduceIte] at hk hm h
    rw [← immAddr_sp_nat] at hm h
    exact str_run (w := .W64) (b := .SP) (c := .ofInt co) (i := none) hk ha hm
      fun m hm' => h m (by simpa [Cell, xz, BitVec.setWidth_eq] using hm')
  · simp only [hco, ↓reduceIte] at hk hm h
    rw [← immAddr_reg_zero] at hm h
    exact str_run (w := .W64) (b := .reg .X16) (c := 0) (i := none) hk ha hm
      fun m hm' => h m (by simpa [Cell, xz, BitVec.setWidth_eq] using hm')

/-- `ldr a, <canary>` of a cell. -/
theorem canaryLdr_run {a : XReg} {v : UInt64}
    (hk : p[k]? = some (Emit.ins (.LDR (xz a) (.addr (canaryMem co))))) (ha : SpAligned s)
    (hm : s.dmem =⋆ Cell v (canaryLoc co s.regs) ⋆ Rest)
    (h : ARun R p post ⟨{ s with regs := s.regs.setXReg a v.toBitVec },
      p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  unfold canaryMem at hk
  unfold canaryLoc at hm
  by_cases hco : co ≤ scaledMax
  · simp only [hco, ↓reduceIte] at hk hm
    rw [← immAddr_sp_nat] at hm
    exact ldr_sp_run (c := .ofInt co) (i := none) hk ha hm h
  · simp only [hco, ↓reduceIte] at hk hm
    exact ldrReg_run (b := .X16) hk ha hm h

/-- `slotAddrProg sl`: `canaryAddrProg co` above `sp`, nothing for `x29 − 8`. -/
theorem slotAddr_run {sl : CanarySlot} (hc : CodeAt p k (slotAddrProg sl)) (ha : SpAligned s)
    (h : ARun R p post ⟨{ s with regs := slotRegs sl s.regs },
      p.toExecutable.addrOf (k + (slotAddrProg sl).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases sl with
  | sp co => exact canaryAddr_run hc ha h
  | fp => simpa [slotAddrProg, slotRegs] using h

/-- `canaryStr sl` (`str x17` or `stur x17` at the slot) over 8 owned bytes. -/
theorem slotStr_run {sl : CanarySlot} (hk : p[k]? = some (canaryStr sl)) (ha : SpAligned s)
    (hm : s.dmem =⋆ Owned 8 (slotAt sl s.regs) ⋆ Rest)
    (h : ∀ m, (m =⋆ Cell (s.regs.getXReg .X17) (slotAt sl s.regs) ⋆ Rest) →
      ARun R p post ⟨{ s with dmem := m }, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases sl with
  | sp co => exact canaryStr_run hk ha hm h
  | fp => exact sturFp_run (m := 8) hk ha hm fun mem _ hm' => h mem hm'

/-- `canaryLdr sl` (`ldr x17` or `ldur x17` at the slot) of a cell. -/
theorem slotLdr_run {sl : CanarySlot} {v : UInt64} (hk : p[k]? = some (canaryLdr sl))
    (ha : SpAligned s) (hm : s.dmem =⋆ Cell v (slotAt sl s.regs) ⋆ Rest)
    (h : ARun R p post ⟨{ s with regs := s.regs.setXReg .X17 v.toBitVec },
      p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases sl with
  | sp co => exact canaryLdr_run hk ha hm h
  | fp => exact ldurFp_run (m := 8) hk ha hm h

/-! ## The store and the check -/

omit [PACFunction] in
theorem canaryStoreProg_length (sl : CanarySlot) :
    (canaryStoreProg sl).length = (slotAddrProg sl).length + 5 := by
  simp [canaryStoreProg, guardAddrProg, Emit.gotLoad]

omit [PACFunction] in
theorem canaryCmpProg_length (sl : CanarySlot) :
    (canaryCmpProg sl).length = (slotAddrProg sl).length + 7 := by
  simp [canaryCmpProg, guardAddrProg, Emit.gotLoad]

/-- **The canary store** (`canaryStoreProg sl`), from a state with `sp` aligned, the guard's GOT
slot holding its address `g` and the guard `G`, and 8 owned bytes at the slot (`slotLoc`: `co`
above `sp`, or `x29 − 8`): the canary then holds `G`, `x17` is cleared, and nothing but `x16` and
`x17` changes. -/
theorem canaryStore_spec {sl : CanarySlot} {slot g : Int64} {G : UInt64}
    (hslot : @symbol? R (.gotEntry .got) stackChkGuard = some slot)
    (hc : CodeAt p k (canaryStoreProg sl)) (ha : SpAligned s)
    (hm : s.dmem =⋆ GuardCells slot g G ⋆ Owned 8 (slotLoc sl s.regs) ⋆ Rest)
    (h : ∀ s', storeClobbers.Agree s s' → s'.regs.X17 = 0 →
      (s'.dmem =⋆ GuardCells slot g G ⋆ Cell G (slotLoc sl s.regs) ⋆ Rest) →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (canaryStoreProg sl).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  rw [canaryStoreProg_length] at h
  unfold canaryStoreProg at hc
  have hc1 := CodeAt.left (CodeAt.left (CodeAt.left hc))
  have hc2 := CodeAt.head (CodeAt.right (CodeAt.left (CodeAt.left hc)))
  have hc3 := CodeAt.right (CodeAt.left hc)
  have hc4 := CodeAt.right hc
  simp only [List.length_append, List.length_singleton,
    show guardAddrProg.length = 2 from rfl, ← Nat.add_assoc] at hc2 hc3 hc4
  unfold GuardCells at hm h
  refine gotLoad_run (a := g)
    (Rest := Cell G g.toBitVec ⋆ Owned 8 (slotLoc sl s.regs) ⋆ Rest)
    stackChkGuard .X16 hslot hc1 ha (by refine cast (congrFun ?_ _) hm; ac_rfl) ?_
  refine ldrReg_run (va := G) hc2 (by simpa [SpAligned] using ha)
    (Rest := LinkModel.GotFilled slot g ⋆ Owned 8 (slotLoc sl s.regs) ⋆ Rest)
    (by
      simp only [getXReg_setXReg_self, UInt64.toBitVec_ofBitVec]
      refine cast (congrFun ?_ _) hm; ac_rfl) ?_
  refine slotAddr_run (sl := sl) hc3 (by simpa [SpAligned] using ha) ?_
  have hloc : slotAt sl (slotRegs sl ((s.regs.setXReg .X16 g.toBitVec).setXReg .X17 G.toBitVec)) =
      slotLoc sl s.regs := by
    rw [slotAt_slotRegs, slotLoc_setXReg _ _ (by decide), slotLoc_setXReg _ _ (by decide)]
  refine slotStr_run (sl := sl) (CodeAt.head hc4) (by simpa [SpAligned] using ha)
    (Rest := LinkModel.GotFilled slot g ⋆ Cell G g.toBitVec ⋆ Rest)
    (by
      simp only [hloc]
      refine cast (congrFun ?_ _) hm; ac_rfl) fun m hm' => ?_
  refine movZero_run (CodeAt.head (CodeAt.tail hc4)) (by simpa [SpAligned] using ha) ?_
  have hx : ∀ r, r ∉ storeClobbers.xregs →
      ((slotRegs sl ((s.regs.setXReg .X16 g.toBitVec).setXReg .X17 G.toBitVec)).setXReg
        .X17 0).getXReg r = s.regs.getXReg r := by
    intro r hr
    simp only [storeClobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [getXReg_setXReg_ne _ _ hr.2, slotRegs_getXReg _ _ hr.1, getXReg_setXReg_ne _ _ hr.2,
      getXReg_setXReg_ne _ _ hr.1]
  rw [show k + 2 + 1 + (slotAddrProg sl).length + 1 + 1 =
    k + ((slotAddrProg sl).length + 5) by omega]
  refine h _ ⟨hx, fun _ => by simp, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩ rfl ?_
  simp only [hloc, slotRegs_getXReg _ _ (by decide : XReg.X17 ≠ .X16), getXReg_setXReg_self,
    UInt64.ofBitVec_toBitVec] at hm'
  refine cast (congrFun ?_ _) hm'; ac_rfl

/-- What the canary comparison leaves, for the canary `v` and the guard `G`: only `x16`, `x17`
and the flags changed, both registers cleared, `Z` set exactly when the canary is intact, and
memory unchanged. -/
def CheckOut (v G : UInt64) (s s' : MachineData) : Prop :=
  checkClobbers.Agree s s' ∧ s'.regs.X16 = 0 ∧ s'.regs.X17 = 0 ∧
    s'.status.z = decide (v = G) ∧ s'.dmem = s.dmem

/-- **The canary comparison** (`canaryCmpProg sl`), with the canary at the slot holding `v` and
the guard `G` reached through its GOT slot: `CheckOut v G`. -/
theorem canaryCheck_spec {sl : CanarySlot} {slot g : Int64} {G v : UInt64}
    (hslot : @symbol? R (.gotEntry .got) stackChkGuard = some slot)
    (hc : CodeAt p k (canaryCmpProg sl)) (ha : SpAligned s)
    (hm : s.dmem =⋆ GuardCells slot g G ⋆ Cell v (slotLoc sl s.regs) ⋆ Rest)
    (h : ∀ s', CheckOut v G s s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (canaryCmpProg sl).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  rw [canaryCmpProg_length] at h
  unfold canaryCmpProg at hc
  have hc1 := CodeAt.left (CodeAt.left (CodeAt.left hc))
  have hc2 := CodeAt.head (CodeAt.right (CodeAt.left (CodeAt.left hc)))
  have hc3 := CodeAt.right (CodeAt.left hc)
  have hc4 := CodeAt.right hc
  simp only [List.length_append, List.length_singleton, show guardAddrProg.length = 2 from rfl,
    ← Nat.add_assoc] at hc2 hc3 hc4
  unfold GuardCells at hm
  refine slotAddr_run (sl := sl) hc1 ha ?_
  refine slotLdr_run (sl := sl) (v := v) hc2 (by simpa [SpAligned] using ha)
    (Rest := LinkModel.GotFilled slot g ⋆ Cell G g.toBitVec ⋆ Rest)
    (by
      simp only [slotAt_slotRegs]
      refine cast (congrFun ?_ _) hm; ac_rfl) ?_
  refine gotLoad_run (a := g)
    (Rest := Cell G g.toBitVec ⋆ Cell v (slotLoc sl s.regs) ⋆ Rest)
    stackChkGuard .X16 hslot hc3 (by simpa [SpAligned] using ha)
    (by refine cast (congrFun ?_ _) hm; ac_rfl) ?_
  refine ldrReg_run (va := G) (CodeAt.head hc4) (by simpa [SpAligned] using ha)
    (Rest := LinkModel.GotFilled slot g ⋆ Cell v (slotLoc sl s.regs) ⋆ Rest)
    (by
      simp only [getXReg_setXReg_self, UInt64.toBitVec_ofBitVec]
      refine cast (congrFun ?_ _) hm; ac_rfl) ?_
  have hc5 := CodeAt.tail hc4
  refine alignedStep_at (CodeAt.head hc5) (by simpa [SpAligned] using ha)
    (fun _ _ _ => Interp.cmp_reg ..) ?_
  refine movZero_run (CodeAt.head (CodeAt.tail hc5)) (by simpa [SpAligned] using ha) ?_
  refine movZero_run (CodeAt.head (CodeAt.tail (CodeAt.tail hc5)))
    (by simpa [SpAligned] using ha) ?_
  rw [show k + (slotAddrProg sl).length + 1 + 2 + 1 + 1 + 1 + 1 =
    k + ((slotAddrProg sl).length + 7) by omega]
  refine h _ ⟨⟨fun r hr => ?_, fun _ => by simp, fun h => absurd h (by decide),
    fun _ => rfl, fun _ => rfl, rfl, rfl⟩, rfl, rfl, ?_, rfl⟩
  · simp only [checkClobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hr.1, hr.2, slotRegs_getXReg _ _ hr.1]
  · simp only [subs_z]
    simp [ShiftRegExpr.interp, xz]
    exact UInt64.toBitVec_inj

/-- **The canary check** (`canaryCheckProg sl ok`: the comparison, `b.eq ok`, the failure call,
here any instruction `i`, the call as linked, and `ok:`): past `ok` with `CheckOut` when the
canary is intact, at the call with `CheckOut` when it is not. -/
theorem canaryCheck_contract {sl : CanarySlot} {ok : Kraken.Label} {i : Instr} {slot g : Int64}
    {G v : UInt64}
    (hslot : @symbol? R (.gotEntry .got) stackChkGuard = some slot)
    (hc : CodeAt p k (canaryCmpProg sl ++ [beqOk ok, .instr i, .label ok]))
    (ha : SpAligned s)
    (hm : s.dmem =⋆ GuardCells slot g G ⋆ Cell v (slotLoc sl s.regs) ⋆ Rest)
    (hok : ∀ s', CheckOut v G s s' → v = G →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (canaryCmpProg sl).length + 3)⟩)
    (hbad : ∀ s', CheckOut v G s s' → v ≠ G →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (canaryCmpProg sl).length + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine canaryCheck_spec hslot (CodeAt.left hc) ha hm fun s' hout => ?_
  have hk := CodeAt.head (CodeAt.right hc)
  have hl : p[k + (canaryCmpProg sl).length + 2]? = some (.label ok) :=
    CodeAt.head (CodeAt.tail (CodeAt.tail (CodeAt.right hc)))
  have ha' : SpAligned s' := by
    unfold SpAligned
    rw [hout.1.2.1 rfl]
    exact ha
  have hz := hout.2.2.2.1
  by_cases hv : v = G
  · refine .step _ (· = ⟨s', p.toExecutable.addrOf (k + (canaryCmpProg sl).length + 2 + 1)⟩)
      ⟨ha', ?_⟩ (fun _ h' => h' ▸ hok s' hout hv)
    rw [Step.step1_at R hk, Interp.b_cond, label_target hl, ← addrOf_label_succ hl]
    simp [CondCode.interp, hz, hv]
    rfl
  · refine alignedStep_at (s' := s') hk ha' (fun _ _ _ => ?_) (hbad s' hout hv)
    rw [Interp.b_cond]
    simp [CondCode.interp, hz, hv]

end Runs

/-! ## The frame with a canary -/

section Frame

variable {cfg : FrameConfig} {e : Nat} {R : Mem 64 → Prop} {ra : Int64} {t s : MachineData}

theorem canaryAddr_eq (h : cfg.stackProtector = true) (E : BitVec 64) :
    canaryAddr cfg E = (geometry cfg).bodySp E + .ofNat 64 cfg.canaryOff := by
  simp [canaryAddr, Geometry.bodyAddr,
    cfg.noOnePush_bodyBase (by simp [FrameConfig.noOnePush, h])]

/-- The body area is at most `2^64` bytes, in every frame invariant. -/
theorem FrameInvS.A_b_le {S : Mem 64 → Prop} (hF : FrameInvS cfg e S R ra t s) :
    cfg.A_b ≤ 2 ^ 64 := by
  obtain ⟨-, hroom, -⟩ := hF
  have := t.regs.SP.toBitVec.isLt
  simp only [geometry_N, FrameConfig.N] at hroom
  omega

/-- The canary's cell and the bytes below it are the body area, with the canary holding `v`. -/
theorem bodyArea_canary (h : cfg.stackProtector = true) (hA : cfg.A_b ≤ 2 ^ 64)
    {E : BitVec 64} {v : UInt64} {m : Mem 64} (hm : CanaryBody cfg E v m) :
    (geometry cfg).BodyArea E (CanaryBody cfg E v) m := by
  refine ⟨?_, hm⟩
  have hs := Owned.split cfg.canaryOff 8 ((geometry cfg).bodyAddr E)
    (by rw [cfg.canary_top h]; exact hA)
  rw [cfg.canary_top h] at hs
  rw [geometry_A_b, hs]
  exact sep_mono (fun _ h => h) (fun _ h => Cell.owned h) hm

/-- **The frame invariant after code changing only `x16`, `x17` and the flags**, with new memory
of the invariant's shape: the registers' conditions carry over. -/
theorem FrameInvS.of_regs {S R' S' : Mem 64 → Prop} {s' : MachineData}
    (hF : FrameInvS cfg e S R ra t s)
    (hx : ∀ r, r ≠ .X16 → r ≠ .X17 → s'.regs.getXReg r = s.regs.getXReg r)
    (hsp : s'.regs.SP = s.regs.SP)
    (hm : s'.dmem =⋆ FrameParts cfg ra t ⋆ (geometry cfg).BodyArea t.regs.SP.toBitVec S' ⋆
      Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ R') :
    FrameInvS cfg e S' R' ra t s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hF
  have e29 : s'.regs.X29 = s.regs.X29 := hx .X29 (by decide) (by decide)
  have e30 : s'.regs.X30 = s.regs.X30 := hx .X30 (by decide) (by decide)
  refine ⟨h1, h2, by rw [hsp]; exact h3, fun f hf => by rw [e29]; exact h4 f hf,
    fun hr => by rw [e29, e30]; exact h5 hr, fun r hr => ?_, hm⟩
  rw [hx _ (by cases r <;> decide) (by cases r <;> decide)]
  exact h6 r hr

/-- The frame invariant's memory with the canary's 8 bytes taken out of the body area. -/
theorem frameInv_canary_mem (h : cfg.stackProtector = true) (hF : FrameInv cfg e R ra t s) :
    s.dmem =⋆ Owned 8 (canaryAddr cfg t.regs.SP.toBitVec) ⋆
      (FrameParts cfg ra t ⋆ Owned cfg.canaryOff ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆
        Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ R) := by
  have hA := hF.A_b_le
  obtain ⟨-, -, -, -, -, -, hm⟩ := hF
  have hs := Owned.split cfg.canaryOff 8 ((geometry cfg).bodyAddr t.regs.SP.toBitVec)
    (by rw [cfg.canary_top h]; exact hA)
  rw [cfg.canary_top h] at hs
  have hm' : (FrameParts cfg ra t ⋆
      Owned (geometry cfg).A_b ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆
      Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ R) s.dmem :=
    sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => h)
      (fun _ (h : (geometry cfg).BodyArea _ _ _) => h.1) h) (fun _ h => h) h) (fun _ h => h) hm
  rw [geometry_A_b, hs] at hm'
  unfold canaryAddr
  refine cast (congrFun ?_ _) hm'; ac_rfl

/-- The frame invariant's memory, with the canary holding `v`: the canary's cell, and the
rest. -/
theorem frameInvS_canary_mem {v : UInt64} (hF : FrameInvS cfg e
    (CanaryBody cfg t.regs.SP.toBitVec v) R ra t s) :
    s.dmem =⋆ Cell v (canaryAddr cfg t.regs.SP.toBitVec) ⋆
      (FrameParts cfg ra t ⋆ Owned cfg.canaryOff ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆
        Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ R) := by
  obtain ⟨-, -, -, -, -, -, hm⟩ := hF
  have hm' : (FrameParts cfg ra t ⋆
      (Owned cfg.canaryOff ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆
        Cell v (canaryAddr cfg t.regs.SP.toBitVec)) ⋆
      Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ R) s.dmem :=
    sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => h)
      (fun _ (h : (geometry cfg).BodyArea _ _ _) => h.2) h) (fun _ h => h) h) (fun _ h => h) hm
  refine cast (congrFun ?_ _) hm'; ac_rfl

end Frame

/-- **Where the check finds the canary**, in a frame entered with `sp = E`: `sp` at the body's in
a static frame, `x29` at the frame record `E − P` (`dynFp`) in a dynamic one, whose body moves
`sp`. -/
def CanaryBase (cfg : FrameConfig) (E : BitVec 64) (s : MachineData) : Prop :=
  if cfg.dynamic then s.regs.X29.toBitVec = below E (geometry cfg).P
  else s.regs.SP.toBitVec = (geometry cfg).bodySp E

/-- **What the canary check reads**, at an exit of a frame entered with `sp = E`: `sp` aligned,
the register it addresses the canary from where the frame put it (`CanaryBase`), the guard
through its GOT slot and the canary holding `v`, in any memory. -/
def CanaryExit (cfg : FrameConfig) (E : BitVec 64) (slot g : Int64) (G v : UInt64)
    (s : MachineData) : Prop :=
  SpAligned s ∧ CanaryBase cfg E s ∧
    ∃ F : Mem 64 → Prop, s.dmem =⋆ GuardCells slot g G ⋆ Cell v (canaryAddr cfg E) ⋆ F

/-- **The canary's slot names the canary**: from `CanaryBase`, `slotLoc` of the configuration's
slot is the canary's address, `co` above `B` (`canaryAddr_eq`) or `x29 − 8` (`canary_dyn`). -/
theorem slotLoc_canary {cfg : FrameConfig} (h : cfg.stackProtector = true) (hv : cfg.valid = true)
    {E : BitVec 64} (hN : cfg.N ≤ E.toNat) {s : MachineData} (hb : CanaryBase cfg E s) :
    slotLoc cfg.canarySlot s.regs = canaryAddr cfg E := by
  unfold CanaryBase at hb
  unfold FrameConfig.canarySlot
  cases hd : cfg.dynamic
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    rw [canaryAddr_eq h, slotLoc, hb]
  · simp only [hd, ↓reduceIte] at hb ⊢
    obtain ⟨-, hc⟩ := cfg.canary_dyn h hd hv hN
    have htop := cfg.canary_top h
    have hNP : cfg.N = cfg.P + cfg.A_b := rfl
    have hE := E.isLt
    rw [canaryAddr_eq h, slotLoc, show (s.regs.getXReg .X29) = s.regs.X29 from rfl, hb]
    apply BitVec.eq_of_toNat_eq
    simp only [below, Geometry.bodySp, geometry_bodyFromE, geometry_P, BitVec.toNat_sub,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod (cfg.bodyFromE E.toNat), hc]
    omega

/-- `CanaryBase` holds in the frame invariant: `sp` is the body's, and `x29` the record's when
there is a frame pointer, as every dynamic frame has. -/
theorem FrameInvS.canaryBase {cfg : FrameConfig} {e : Nat} {S R : Mem 64 → Prop} {ra : Int64}
    {t s : MachineData} (hv : cfg.valid = true) (hF : FrameInvS cfg e S R ra t s) :
    CanaryBase cfg t.regs.SP.toBitVec s := by
  unfold CanaryBase
  cases hd : cfg.dynamic
  · exact hF.2.2.1
  · have hsh := cfg.dynamic_shape hd hv
    have hP : (geometry cfg).fpToCfa = some (geometry cfg).P := by
      simp [geometry_fpToCfa, FrameConfig.fpToCfa, cfg.dynamic_fp hd, FrameConfig.recordFromE,
        cfg.dynamic_record hd, hsh, FrameConfig.P]
    exact hF.2.2.2.1 _ hP

/-- `CanaryBase` after code changing only `x16`, `x17` and the flags. -/
theorem CanaryBase.of_regs {cfg : FrameConfig} {E : BitVec 64} {s s' : MachineData}
    (h : CanaryBase cfg E s)
    (hx : ∀ r, r ≠ .X16 → r ≠ .X17 → s'.regs.getXReg r = s.regs.getXReg r)
    (hsp : s'.regs.SP = s.regs.SP) : CanaryBase cfg E s' := by
  unfold CanaryBase at h ⊢
  have e29 : s'.regs.X29 = s.regs.X29 := hx .X29 (by decide) (by decide)
  rw [e29, hsp]; exact h

/-- The frame invariant, with the guard in the rest of memory, gives what the check reads. -/
theorem FrameInvS.canaryExit {cfg : FrameConfig} {e : Nat} {R : Mem 64 → Prop} {ra : Int64}
    {t s : MachineData} {slot g : Int64} {G v : UInt64} (hv : cfg.valid = true)
    (hF : FrameInvS cfg e (CanaryBody cfg t.regs.SP.toBitVec v) (GuardCells slot g G ⋆ R)
      ra t s) :
    CanaryExit cfg t.regs.SP.toBitVec slot g G v s := by
  refine ⟨FrameInvS.sp_aligned hF, hF.canaryBase hv, FrameParts cfg ra t ⋆
    Owned cfg.canaryOff ((geometry cfg).bodyAddr t.regs.SP.toBitVec) ⋆
    Reserve e ((geometry cfg).bodySp t.regs.SP.toBitVec) ⋆ R, ?_⟩
  have hm := frameInvS_canary_mem hF
  refine cast (congrFun ?_ _) hm; ac_rfl

/-! ## The linked function -/

/-- **Code without calls is unchanged by linking.** -/
theorem LinkedAs.eq_of_noCall :
    ∀ {p q : Code}, LinkedAs p q → p.all (fun d => !isCall d) = true → q = p
  | [], [], _, _ => rfl
  | d :: _, d' :: _, ⟨hd, h⟩, hs => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    rw [LinkedAs.eq_of_noCall h hs.2]
    rcases hd with hd | ⟨sym, off, hbl, -⟩
    · rw [hd]
    · simp only [Link.Seq.bl, List.cons.injEq, and_true] at hbl
      subst hbl
      simp [isCall] at hs

theorem noCall_of_safe {p : Code} (h : p.all frameSafe = true) :
    p.all (fun d => !isCall d) = true := by
  rw [List.all_eq_true] at h ⊢
  intro d hd
  have := h d hd
  simp only [frameSafe, Bool.and_eq_true] at this
  exact this.2

theorem canaryAddrProg_noCall (co : Nat) : (canaryAddrProg co).all (fun d => !isCall d) = true := by
  unfold canaryAddrProg
  split
  · rfl
  · rw [List.all_append, noCall_of_safe (movInto_safe _ _)]
    rfl

theorem slotAddrProg_noCall (sl : CanarySlot) :
    (slotAddrProg sl).all (fun d => !isCall d) = true := by
  cases sl
  · exact canaryAddrProg_noCall _
  · rfl

theorem canaryStoreProg_noCall (sl : CanarySlot) :
    (canaryStoreProg sl).all (fun d => !isCall d) = true := by
  simp only [canaryStoreProg, List.all_append, slotAddrProg_noCall, Bool.and_true]
  cases sl <;> rfl

theorem canaryCmpProg_noCall (sl : CanarySlot) :
    (canaryCmpProg sl).all (fun d => !isCall d) = true := by
  simp only [canaryCmpProg, List.all_append, slotAddrProg_noCall, Bool.true_and]
  cases sl <;> rfl

theorem leaveRet_noCall (c : CheckedFrameConfig) :
    ((leave c).prog ++ retProg c.cfg.pacRet).all (fun d => !isCall d) = true := by
  rw [← epilogue_prog c false]
  exact noCall_of_safe ((geometry c.cfg).epilogueFrag_safe (geometry_epilogue_noLoop c) false)

/-- **A protected exit as linked**, skipping to `ok`, its failure call the instruction `i`. -/
def protExitL (c : CheckedFrameConfig) (ok : Kraken.Label) (i : Instr) : Code :=
  (canaryCmpProg c.cfg.canarySlot ++ [beqOk ok, .instr i, .label ok]) ++
    ((leave c).prog ++ retProg c.cfg.pacRet)

theorem protExit_eq {c : CheckedFrameConfig} (h : c.cfg.stackProtector = true)
    (ok : Kraken.Label) : protExit c ok = protExitL c ok ⟨.W64, .BL (.label stackChkFail)⟩ := by
  rw [protExit, canaryCheck_prog h, epilogue_prog]
  rfl

/-- A one-directive code, linked. -/
theorem LinkedAs.single {d : Directive} {q : Code} (h : LinkedAs [d] q) :
    ∃ d', q = [d'] ∧ (d' = d ∨ ∃ sym off, Seq.bl sym = [d] ∧ Seq.blRel off = [d']) := by
  rcases q with _ | ⟨d', _ | ⟨_, _⟩⟩
  · exact (h : False).elim
  · exact ⟨d', rfl, h.1⟩
  · exact (h.2 : False).elim

/-- **A protected exit, linked**: only its failure call may change, to another instruction. -/
theorem protExit_linked {c : CheckedFrameConfig} (h : c.cfg.stackProtector = true)
    {ok : Kraken.Label} {q : Code} (hl : LinkedAs (protExit c ok) q) :
    ∃ i, q = protExitL c ok i := by
  rw [protExit_eq h, protExitL,
    show canaryCmpProg c.cfg.canarySlot ++ [beqOk ok, .instr ⟨.W64, .BL (.label stackChkFail)⟩,
      .label ok] = canaryCmpProg c.cfg.canarySlot ++ ([beqOk ok] ++
        ([.instr ⟨.W64, .BL (.label stackChkFail)⟩] ++ [.label ok])) from rfl] at hl
  obtain ⟨r₁, r₂, rfl, h₁, h₂⟩ := LinkedAs.split hl
  obtain ⟨r₃, r₄, rfl, h₃, h₄⟩ := LinkedAs.split h₁
  obtain ⟨r₅, r₆, rfl, h₅, h₆⟩ := LinkedAs.split h₄
  obtain ⟨r₇, r₈, rfl, h₇, h₈⟩ := LinkedAs.split h₆
  rw [LinkedAs.eq_of_noCall h₃ (canaryCmpProg_noCall _), LinkedAs.eq_of_noCall h₂
    (leaveRet_noCall c), LinkedAs.eq_of_noCall h₅ rfl, LinkedAs.eq_of_noCall h₈ rfl]
  obtain ⟨d, rfl, hd | ⟨_, off, -, hbl⟩⟩ := LinkedAs.single h₇
  · subst hd
    exact ⟨_, rfl⟩
  · simp only [Link.Seq.blRel, List.cons.injEq, and_true] at hbl
    subst hbl
    exact ⟨_, rfl⟩

/-- **The linked code of a protected function**: the signing, the prologue, the canary store, a
linked body `bfl` and the final protected exit, its failure call linked to `i`. -/
theorem fnProgSP_linked {c : CheckedFrameConfig} (h : c.cfg.stackProtector = true)
    {name : String} {parts : List FnPart} {fl : Code} (hl : LinkedAs (fnProgSP c name parts) fl) :
    ∃ bfl i, fl = (sign c).prog ++ ((enter c (probeLabel name)).prog ++ ((canaryStore c).prog ++
        (bfl ++ protExitL c (okLabel name (earlyCount parts)) i))) ∧
      LinkedAs (bodyProgSP c name 0 parts) bfl := by
  obtain ⟨r₀, r₀', rfl, h₀, hl⟩ := LinkedAs.split hl
  rw [LinkedAs.eq_of_safe h₀ (sign_safe c)]
  obtain ⟨r₁, r₂, rfl, h₁, h₂⟩ := LinkedAs.split hl
  obtain ⟨r₃, r₄, rfl, h₃, h₄⟩ := LinkedAs.split h₂
  obtain ⟨b, r₅, rfl, hb, h₅⟩ := LinkedAs.split h₄
  obtain ⟨i, rfl⟩ := protExit_linked h h₅
  rw [LinkedAs.eq_of_safeIn h₁ ((geometry c.cfg).enterProg_safeIn (probeLabel name)),
    LinkedAs.eq_of_noCall h₃ (by rw [canaryStore_prog h]; exact canaryStoreProg_noCall _)]
  exact ⟨b, i, rfl, hb⟩

/-- **Where the protected exits are**: an index of `exitsFromSP c name n k parts` is the end of
the body, or the start of an early protected exit in it. -/
theorem exitsFromSP_mem (c : CheckedFrameConfig) (name : String) (parts : List FnPart) :
    ∀ {n k j : Nat}, j ∈ exitsFromSP c name n k parts →
      j = k + (bodyProgSP c name n parts).length ∨
        ∃ pre post ok, bodyProgSP c name n parts = pre ++ (protExit c ok ++ post) ∧
          j = k + pre.length := by
  induction parts with
  | nil =>
    intro n k j h
    simp only [exitsFromSP, List.mem_singleton] at h
    exact .inl (by simp [bodyProgSP, h])
  | cons p ps ih =>
    intro n k j h
    have step : ∀ (f : Code) (m : Nat),
        bodyProgSP c name n (p :: ps) = f ++ bodyProgSP c name m ps →
        j ∈ exitsFromSP c name m (k + f.length) ps →
        j = k + (bodyProgSP c name n (p :: ps)).length ∨
          ∃ pre post ok, bodyProgSP c name n (p :: ps) = pre ++ (protExit c ok ++ post) ∧
            j = k + pre.length := fun f m hf h => by
      rw [hf]
      rcases ih h with h | ⟨pre, post, ok, he, hj⟩
      · exact .inl (by simp [h, Nat.add_assoc])
      · exact .inr ⟨f ++ pre, post, ok, by simp [he], by simp [hj, Nat.add_assoc]⟩
    cases p with
    | code f | dispatch f _ | dynAlloc _ _ _ _ f | alloca _ _ _ _ f | mark _ f | release _ _ f =>
      exact step f.prog n rfl h
    | earlyReturn =>
      simp only [exitsFromSP, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr ⟨[], bodyProgSP c name (n + 1) ps, _, rfl, by simp⟩
      · exact step _ (n + 1) rfl h

/-- **A protected exit in the linked body**: at each exit `j`, the linked body followed by the
final protected exit holds a linked protected exit from index `j`. -/
theorem exitSP_split {c : CheckedFrameConfig} (h : c.cfg.stackProtector = true)
    {name : String} {parts : List FnPart} {bfl : Code}
    (hb : LinkedAs (bodyProgSP c name 0 parts) bfl) (ok₀ : Kraken.Label) (i₀ : Instr)
    (F : Code) {j : Nat} (hj : j ∈ exitsSP c name parts) :
    ∃ A C ok i, bfl ++ (protExitL c ok₀ i₀ ++ F) = A ++ (protExitL c ok i ++ C) ∧
      A.length = j := by
  rcases exitsFromSP_mem c name parts hj with hj | ⟨pre, post, ok, he, hj⟩
  · exact ⟨bfl, F, ok₀, i₀, rfl, by simp [hj, ← LinkedAs.length_eq hb]⟩
  · rw [he] at hb
    obtain ⟨b₁, b₂, rfl, h₁, h₂⟩ := LinkedAs.split hb
    obtain ⟨b₃, b₄, rfl, h₃, -⟩ := LinkedAs.split h₂
    obtain ⟨i, rfl⟩ := protExit_linked h h₃
    exact ⟨b₁, b₄ ++ (protExitL c ok₀ i₀ ++ F), ok, i, by simp,
      by simp [hj, ← LinkedAs.length_eq h₁]⟩

/-! ## The protected function -/

theorem CodeAt.of_eq {W A c C : Code} {k : Nat} (h : W = A ++ (c ++ C)) (hk : A.length = k) :
    CodeAt W k c := by
  subst h hk
  exact CodeAt.mid A c C

theorem SameArgs.of_regs {t s s' : MachineData} (h : SameArgs t s)
    (hx : ∀ r, r ≠ .X16 → r ≠ .X17 → s'.regs.getXReg r = s.regs.getXReg r) : SameArgs t s' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨(hx .X0 (by decide) (by decide)).trans h0, (hx .X1 (by decide) (by decide)).trans h1,
    (hx .X2 (by decide) (by decide)).trans h2, (hx .X3 (by decide) (by decide)).trans h3,
    (hx .X4 (by decide) (by decide)).trans h4, (hx .X5 (by decide) (by decide)).trans h5,
    (hx .X6 (by decide) (by decide)).trans h6, (hx .X7 (by decide) (by decide)).trans h7,
    (hx .X8 (by decide) (by decide)).trans h8⟩

/-- **The head of a protected function**: the signing, the prologue (`enter_correct`) and the
canary store (`canaryStore_spec`), from `AAPCS64.Call` with the guard in the rest of memory to
the body's start in `FrameInvS` with the canary holding `G`, the arguments and the keys as at the
entry. Static and dynamic frames alike: the store addresses the canary from where the prologue
put `sp` or `x29` (`slotLoc_canary`). -/
theorem protHead_run [PACFunction] (c : CheckedFrameConfig) (hsp : c.cfg.stackProtector = true)
    {name : String} {before fl after rest : Code} [WellFormedLayout (before ++ (fl ++ after))]
    (hfl : fl = (sign c).prog ++ ((enter c (probeLabel name)).prog ++
      ((canaryStore c).prog ++ rest)))
    (Rs : SymbolResolver) {slot g : Int64} {G : UInt64} {e : Nat} {R : Mem 64 → Prop}
    {ra : Int64} {t : MachineData}
    (hslot : @symbol? Rs (.gotEntry .got) stackChkGuard = some slot)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R) ra t)
    {P : MachineState → Prop}
    (hbody : ∀ s, FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec G)
        (GuardCells slot g G ⋆ R) (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) t s →
      SameArgs t s → KeysKept c.cfg t s →
      Eventually (alignedStep Rs (before ++ (fl ++ after)).toExecutable) P
        ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
          (before.length + headLen c + (canaryStore c).prog.length)⟩) :
    Eventually (alignedStep Rs (before ++ (fl ++ after)).toExecutable) P
      ⟨t, (before ++ (fl ++ after)).toExecutable.addrOf before.length⟩ := by
  let W := before ++ (fl ++ after)
  let lr := c.cfg.lr t.pauth ra t.regs.SP.toBitVec
  subst hfl
  have hel : (enter c (probeLabel name)).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length _ _
  have hsl : (sign c).prog.length = (signProg c.cfg.pacRet).length := rfl
  have hA : c.cfg.A_b ≤ 2 ^ 64 := by
    have := t.regs.SP.toBitVec.isLt
    simp only [geometry_N, FrameConfig.N] at hroom
    omega
  -- The signing, at `before.length`.
  have hsc : CodeAt W before.length (sign c).prog :=
    CodeAt.of_eq (A := before) (C := ((enter c (probeLabel name)).prog ++ ((canaryStore c).prog ++
      rest)) ++ after) (by simp [W]) rfl
  refine Pac.sign_run (cfg := c.cfg) hsc hcall.1 hcall.2.1 ?_
  -- The prologue, after it, entered in the signed state.
  obtain ⟨le, hle⟩ := sub_of_eq (W := W) (A := before ++ (sign c).prog)
    (p := (enter c (probeLabel name)).prog)
    (C := ((canaryStore c).prog ++ rest) ++
      after) (by simp [W])
  have hpro := run_of_fragmentSpec hle (enter_closed c _) (enter_resolverFree c _) Rs
    (enter_correct c (probeLabel name) e (GuardCells slot g G ⋆ R) lr (Pac.signState c.cfg ra t)
      (by rw [Pac.signState_sp]; exact hroom)
      (by rw [Pac.stackNeed_signState]; exact Pac.call_signState hcall))
    (rfl : Pac.signState c.cfg ra t = _)
  rw [hel, List.length_append, hsl] at hpro
  refine eventually_trans _ _ _ _ hpro ?_
  rintro ⟨s, pc⟩ ⟨hpc, hinv, hargs, -, hag⟩
  dsimp only at hpc hinv hargs hag
  subst hpc
  have hkeys : KeysKept c.cfg t s := fun _ => hag.2.2.2.2.2.1
  replace hinv := Pac.frameInv_signState.1 hinv
  -- The canary store.
  have hcs : CodeAt W (before.length + (signProg c.cfg.pacRet).length + (enter c).prog.length)
      (canaryStoreProg c.cfg.canarySlot) := by
    rw [← canaryStore_prog hsp]
    exact CodeAt.of_eq (A := before ++ (sign c).prog ++ (enter c (probeLabel name)).prog)
      (C := rest ++ after) (by simp [W])
      (by simp only [List.length_append, hel, hsl])
  have ha := FrameInvS.sp_aligned hinv
  have hNE : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by
    have := (geometry_N c.cfg) ▸ hroom; omega
  have hca : canaryAddr c.cfg t.regs.SP.toBitVec = slotLoc c.cfg.canarySlot s.regs :=
    (slotLoc_canary hsp c.valid hNE (hinv.canaryBase c.valid)).symm
  have hm := frameInv_canary_mem hsp hinv
  rw [hca] at hm
  refine canaryStore_spec (R := Rs) (p := W)
    (Rest := FrameParts c.cfg lr t ⋆
      Owned c.cfg.canaryOff ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec) ⋆
      Reserve e ((geometry c.cfg).bodySp t.regs.SP.toBitVec) ⋆ R) hslot hcs ha
    (by refine cast (congrFun ?_ _) hm; ac_rfl) fun s' hag _ hm' => ?_
  have hx : ∀ r, r ≠ .X16 → r ≠ .X17 → s'.regs.getXReg r = s.regs.getXReg r :=
    fun r h16 h17 => hag.1 r (by simp [storeClobbers, h16, h17])
  have hF : FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec G) (GuardCells slot g G ⋆ R)
      lr t s' := by
    refine FrameInvS.of_regs hinv hx (hag.2.1 rfl) ?_
    have h2 : (FrameParts c.cfg lr t ⋆
        (Owned c.cfg.canaryOff ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec) ⋆
          Cell G (canaryAddr c.cfg t.regs.SP.toBitVec)) ⋆
        Reserve e ((geometry c.cfg).bodySp t.regs.SP.toBitVec) ⋆ (GuardCells slot g G ⋆ R))
        s'.dmem := by
      rw [hca]
      refine cast (congrFun ?_ _) hm'; ac_rfl
    exact sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => bodyArea_canary hsp hA h) h) (fun _ h => h) h) (fun _ h => h) h2
  have hkeys' : KeysKept c.cfg t s' := fun h => hag.2.2.2.2.2.1.trans (hkeys h)
  have hbase : before.length + (signProg c.cfg.pacRet).length + (enter c).prog.length +
      (canaryStoreProg c.cfg.canarySlot).length =
        before.length + headLen c + (canaryStore c).prog.length := by
    rw [← canaryStore_prog hsp, ← hsl]
    simp only [headLen, Nat.add_assoc]
  rw [hbase]
  exact hbody s' hF (SameArgs.of_regs hargs hx) hkeys'


/-- **A protected static function: the two outcomes.** As `function_correct`, for a checked
configuration with a stack protector, the code `fnProgSP` linked as `fl` in a unit run under a
resolver `Rs` that gives `__stack_chk_guard` a GOT slot `slot`; the slot holds the guard's
address `g` and the guard holds `G`
(`GuardCells slot g G`, part of the rest of memory). With `pacRet` the entry signs the return
address (`lr`, the link-register value the frame saves) and every return authenticates it, under
`PacReady` at the entry and with the keys kept (`KeysKept`) through the body. The body starts
with the canary holding `G` (`CanaryBody … G`) and runs to a protected exit with the canary
holding some `v` it establishes `K v` of, in `CanaryExit` (`sp` at the body's, the guard's cells
and the canary's in memory), and, if `v = G`, in `FrameInvS` with `Q` and the keys kept. Then for
some such `v`:
* **intact** (`v = G`): the run returns to `ra`, aligned, with `AAPCS64.Ret`, `Q` and the keys
  kept;
* **overwritten** (`v ≠ G`): the run reaches the exit's failure call `bl __stack_chk_fail` (`fl`'s
  `bl` there, as linked), with `sp` at the body's and the memory the check read
  (`CanaryExit`). Nothing else of the frame need be intact.

The body premise is a plain aligned run (a `FunctionContract`-shaped `Always` run is one,
`Always.toAligned`). The body premise asks for `GuardCells` with the same `G` only at body entry
and at the chosen exit, not at the states between (an `Eventually` run). That the guard stays
fixed for the whole run, and that `__stack_chk_fail` does not return, is the link's
responsibility (assumption A7 of milestone 21), not established here: the run stops at the
call. For the same reason, with `pacRet` the keys are checked only at body entry and, with the
canary intact (`v = G`), at the chosen exit (`KeysKept` there), not at each callee return as the
unprotected contracts' call clause (`ReturnsFrom`) asks: a body premise with a callee that
changed the keys and a later one that restored them is not ruled out. With the canary
overwritten (`v ≠ G`) the exit asks no keys: that run stops at the failure call, before any
authentication. The per-return obligation comes with the trace-level
protected contract (a recorded 21.6 deferral). -/
theorem function_correct_sp [PACFunction] (c : CheckedFrameConfig)
    (hsp : c.cfg.stackProtector = true)
    (parts : List FnPart) (before fl after : Code) [WellFormedLayout (before ++ (fl ++ after))]
    (Rs : SymbolResolver) (slot g : Int64) (G : UInt64) (e : Nat) (R R' : Mem 64 → Prop)
    (ra : Int64) (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (name : String) (K : UInt64 → Prop) :
    let W := before ++ (fl ++ after)
    let X := W.toExecutable
    let lr := c.cfg.lr t.pauth ra t.regs.SP.toBitVec
    let base := before.length + headLen c + (canaryStore c).prog.length
    let atExit : MachineState → Prop := fun st =>
      ∃ j ∈ exitsSP c name parts, st.pc = W.toExecutable.addrOf (base + j)
    let atFail : MachineState → Prop := fun st =>
      ∃ j ∈ exitsSP c name parts,
        st.pc = W.toExecutable.addrOf (base + j + (canaryCmpProg c.cfg.canarySlot).length + 1)
    @symbol? Rs (.gotEntry .got) stackChkGuard = some slot →
    LinkedAs (fnProgSP c name parts) fl →
    d.disjoint (exitClobbers c) = true →
    d.disjoint checkClobbers = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat →
    PacReady c.cfg t ra →
    (∀ s, FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec G) (GuardCells slot g G ⋆ R)
        lr t s → SameArgs t s → KeysKept c.cfg t s →
      Eventually (alignedStep Rs X)
        (fun st => atExit st ∧ ∃ v, K v ∧
          CanaryExit c.cfg t.regs.SP.toBitVec slot g G v st.data ∧
          (v = G → FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec G)
            (GuardCells slot g G ⋆ R') lr t st.data ∧ Q t st.data ∧ KeysKept c.cfg t st.data))
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R) ra t →
    Eventually (alignedStep Rs X)
      (fun st => ∃ v, K v ∧
        ((v = G ∧ st.pc = ra ∧ SpAligned st.data ∧
            AAPCS64.Ret (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R') ra t st.data ∧
            Q t st.data ∧ KeysKept c.cfg t st.data) ∨
          (v ≠ G ∧ atFail st ∧ CanaryExit c.cfg t.regs.SP.toBitVec slot g G v st.data)))
      ⟨t, W.toExecutable.addrOf before.length⟩ := by
  intro W X lr base atExit atFail hslot hlink hdl hdc hQ hroom hready hbody hcall
  obtain ⟨bfl, i₀, rfl, hb⟩ := fnProgSP_linked hsp hlink
  have hel : (enter c (probeLabel name)).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length _ _
  have hNE : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by
    have := (geometry_N c.cfg) ▸ hroom; omega
  refine protHead_run c hsp rfl Rs hslot hroom hcall fun s' hF hargs hkeys' => ?_
  -- The body, to a protected exit.
  refine eventually_trans _ _ _ _ (hbody s' hF hargs hkeys') ?_
  rintro ⟨s3, pc⟩ ⟨⟨j, hj, hpc⟩, v, hK, ⟨ha3, hb3, F, hm3⟩, hint⟩
  dsimp only at hpc ha3 hb3 hm3 hint
  subst hpc
  obtain ⟨A, C, ok, i, hAC, hAl⟩ := exitSP_split hsp hb _ i₀ [] hj
  have hW : W = (before ++ (sign c).prog ++ (enter c (probeLabel name)).prog ++
      (canaryStore c).prog ++ A) ++
      ((canaryCmpProg c.cfg.canarySlot ++ [beqOk ok, .instr i, .label ok]) ++
        ((leave c).prog ++ (retProg c.cfg.pacRet ++ (C ++ after)))) := by
    show before ++ (((sign c).prog ++ ((enter c (probeLabel name)).prog ++ ((canaryStore c).prog ++
      (bfl ++ protExitL c (okLabel name (earlyCount parts)) i₀)))) ++ after) = _
    have hAC' := hAC
    rw [List.append_nil] at hAC'
    rw [hAC', protExitL]
    simp
  have hPl : (before ++ (sign c).prog ++ (enter c (probeLabel name)).prog ++
      (canaryStore c).prog ++ A).length = base + j := by
    simp only [List.length_append, hel, hAl, base, headLen]
    omega
  have hcc := CodeAt.of_eq hW hPl
  -- The canary check.
  have hca3 : canaryAddr c.cfg t.regs.SP.toBitVec = slotLoc c.cfg.canarySlot s3.regs :=
    (slotLoc_canary hsp c.valid hNE hb3).symm
  rw [hca3] at hm3
  refine canaryCheck_contract (R := Rs) (p := W) (G := G) (g := g) (v := v) (Rest := F) hslot
    hcc ha3 hm3 (fun s4 hout hv => ?_) (fun s4 hout hv => ?_)
  -- Intact: the epilogue and its return.
  · obtain ⟨hF3, hq3, hk3⟩ := hint hv
    have hx4 : ∀ r, r ≠ .X16 → r ≠ .X17 → s4.regs.getXReg r = s3.regs.getXReg r :=
      fun r h16 h17 => hout.1.1 r (by simp [checkClobbers, h16, h17])
    have hF4 : FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec G)
        (GuardCells slot g G ⋆ R') lr t s4 :=
      FrameInvS.of_regs hF3 hx4 (hout.1.2.1 rfl) (by rw [hout.2.2.2.2]; exact hF3.2.2.2.2.2.2)
    have hmem4 : memory s4 = memory s3 :=
      memory_eq_iff.2 ⟨hout.2.2.2.2, hout.1.2.2.2.2.1 rfl⟩
    have hq4 : Q t s4 := hQ _ _ (Clobbers.agreeOn_of_agree hdc hout.1) hmem4 hq3
    have hk4 : KeysKept c.cfg t s4 := fun h => hout.1.2.2.2.2.2.1.trans (hk3 h)
    have hW' : W = (before ++ (sign c).prog ++ (enter c (probeLabel name)).prog ++
        (canaryStore c).prog ++ A ++
        (canaryCmpProg c.cfg.canarySlot ++ [beqOk ok, .instr i, .label ok])) ++
        ((leave c).prog ++ (retProg c.cfg.pacRet ++ (C ++ after))) := by
      rw [hW]
      simp
    have hPl' : (before ++ (sign c).prog ++ (enter c (probeLabel name)).prog ++
        (canaryStore c).prog ++ A ++
        (canaryCmpProg c.cfg.canarySlot ++ [beqOk ok, .instr i, .label ok])).length =
        base + j + (canaryCmpProg c.cfg.canarySlot).length + 3 := by
      rw [List.length_append, hPl]
      simp
      omega
    obtain ⟨ll, hll⟩ := sub_of_eq hW'
    have hepi := run_of_fragmentSpec hll (leave_closed c) (leave_resolverFree c) Rs
      (leave_correct c e (GuardCells slot g G ⋆ R') lr t) hF4.toFrameInv
    rw [hPl'] at hepi
    refine eventually_trans _ _ _ _ hepi ?_
    rintro ⟨u, pc⟩ ⟨hpc, ⟨hsp', hsaved, h30, hmu⟩, hal, hag, hdm⟩
    dsimp only at hpc hsp' hsaved h30 hmu hal hag hdm
    subst hpc
    have hku : KeysKept c.cfg t u := fun h => hag.2.2.2.2.2.1.trans (hk4 h)
    have hspu : u.regs.SP = t.regs.SP := UInt64.toBitVec_inj.1 hsp'
    have hcr : CodeAt W (base + j + (canaryCmpProg c.cfg.canarySlot).length + 3 +
        (leave c).prog.length) (retProg c.cfg.pacRet) :=
      CodeAt.of_eq (A := before ++ (sign c).prog ++ (enter c (probeLabel name)).prog ++
        (canaryStore c).prog ++ A ++
        (canaryCmpProg c.cfg.canarySlot ++ [beqOk ok, .instr i, .label ok]) ++ (leave c).prog)
        (C := C ++ after) (by rw [hW']; simp) (by rw [List.length_append, hPl'])
    refine Pac.ret_run Rs hcr hal (by rw [Pac.lr_congr hku hspu]; exact h30)
      (Pac.PacReady.congr hready hku)
      ⟨v, hK, .inl ⟨hv, rfl, ?_, ⟨?_, Pac.savedRegs_retState hsaved, ?_⟩, ?_, ?_⟩⟩
    · show (Pac.retState c.cfg ra u).regs.SP.toBitVec.toNat % 16 = 0
      rw [Pac.retState_sp]; exact hal
    · rw [Pac.retState_sp]; exact hsp'
    · rw [Pac.retState_dmem]; exact hmu
    · refine hQ _ _ (Clobbers.agreeOn_of_agree hdl (hag.trans Pac.retState_agree)) ?_ hq4
      rw [Pac.retState_memory]; exact hdm
    · intro h; rw [Pac.retState_pauth]; exact hku h
  -- Overwritten: at the exit's failure call, in what the check read.
  · have hx4 : ∀ r, r ≠ .X16 → r ≠ .X17 → s4.regs.getXReg r = s3.regs.getXReg r :=
      fun r h16 h17 => hout.1.1 r (by simp [checkClobbers, h16, h17])
    refine .done _ ⟨v, hK, .inr ⟨hv, ⟨j, hj, rfl⟩, ?_, hb3.of_regs hx4 (hout.1.2.1 rfl), F, ?_⟩⟩
    · unfold SpAligned; rw [hout.1.2.1 rfl]; exact ha3
    · rw [← hca3] at hm3
      exact hout.2.2.2.2 ▸ hm3

/-- **A body that keeps the canary and the frame returns.** `function_correct_sp` with the body
leaving the canary holding the guard `G` in `FrameInvS`, with the keys kept: the function goes
from `AAPCS64.Call` to `ra` with `AAPCS64.Ret`, `Q` and the keys kept. As for
`function_correct_sp`, with `pacRet` the keys are checked at body entry and at the (intact)
exit only. -/
theorem function_correct_sp_intact [PACFunction] (c : CheckedFrameConfig)
    (hsp : c.cfg.stackProtector = true)
    (parts : List FnPart) (before fl after : Code) [WellFormedLayout (before ++ (fl ++ after))]
    (Rs : SymbolResolver) (slot g : Int64) (G : UInt64) (e : Nat) (R R' : Mem 64 → Prop)
    (ra : Int64) (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (name : String) :
    let W := before ++ (fl ++ after)
    let X := W.toExecutable
    let lr := c.cfg.lr t.pauth ra t.regs.SP.toBitVec
    let base := before.length + headLen c + (canaryStore c).prog.length
    let atExit : MachineState → Prop := fun st =>
      ∃ j ∈ exitsSP c name parts, st.pc = W.toExecutable.addrOf (base + j)
    @symbol? Rs (.gotEntry .got) stackChkGuard = some slot →
    LinkedAs (fnProgSP c name parts) fl →
    d.disjoint (exitClobbers c) = true →
    d.disjoint checkClobbers = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat →
    PacReady c.cfg t ra →
    (∀ s, FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec G) (GuardCells slot g G ⋆ R)
        lr t s → SameArgs t s → KeysKept c.cfg t s →
      Eventually (alignedStep Rs X)
        (fun st => atExit st ∧ FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec G)
          (GuardCells slot g G ⋆ R') lr t st.data ∧ Q t st.data ∧ KeysKept c.cfg t st.data)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R) ra t →
    Eventually (alignedStep Rs X)
      (fun st => st.pc = ra ∧ SpAligned st.data ∧
        AAPCS64.Ret (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R') ra t st.data ∧
        Q t st.data ∧ KeysKept c.cfg t st.data)
      ⟨t, W.toExecutable.addrOf before.length⟩ := by
  intro W X lr base atExit hslot hlink hdl hdc hQ hroom hready hbody hcall
  refine eventually_weaken _ _ _ _ ?_ (function_correct_sp c hsp parts before fl after Rs slot g G
    e R R' ra Q d t name (· = G) hslot hlink hdl hdc hQ hroom hready
    (fun s hs ha hk => eventually_weaken _ _ _ _
      (fun _ ⟨hx, hF, hq, hk'⟩ => ⟨hx, G, rfl, hF.canaryExit c.valid, fun _ => ⟨hF, hq, hk'⟩⟩)
      (hbody s hs ha hk)) hcall)
  rintro st ⟨v, rfl, ⟨-, h⟩ | ⟨hne, -⟩⟩
  · exact h
  · exact absurd rfl hne

end AArch64Asm.Frame
