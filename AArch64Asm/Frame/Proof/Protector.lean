/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Function
public import AArch64Asm.Link.Aligned
import Kraken.SeparationTactics
import all Kraken.Separation

/-!
# The stack protector, static frames

Milestone 21, step 21.7: the proofs of the stack protector's code (`AArch64Asm.Frame.Code`, "The
stack protector") in a static frame, and the two-outcome contract of a protected function.

**The code.** `fnProgSP c name parts` is the code `Frame.function` emits with a stack protector
(its label and CFI aside): the prologue, the canary store (`canaryStore`), the body
(`bodyProgSP`, a protected exit `protExit` for each `earlyReturn`: the canary check `canaryCheck`,
then the epilogue and `ret`), the final protected exit, and the failure call
`failLabel name: bl __stack_chk_fail`. `fnFragSP` is it with the CFI (`fnFragSP_prog`), which
the tests compare with `Frame.function`'s output and read the unwind rows from.

**The guard.** glibc's `__stack_chk_guard` is reached through its GOT slot: under a resolver with
`R.symbol? .got __stack_chk_guard = some slot`, `GuardCells slot g G` says the slot holds the
guard's address `g` (`LinkModel.GotFilled`) and the guard holds `G` (a `Cell`). In a frame entered
with `sp = E`, the canary is the top 8 bytes of the body area (`canaryAddr`, `canary_top`), and
`CanaryBody cfg E v` is the body area with the canary holding `v`.

**The blocks**, as runs at any index of any unit (`CodeAt`), in continuation style:
* `gotLoad_run`: `adrp` and `ldr` through a GOT slot; `ldrReg_run`, `movZero_run`;
  `canaryAddr_run`, `canaryStr_run`, `canaryLdr_run`: the canary's address within `ldr`/`str`'s
  scaled range or, beyond it, in `x16`;
* **`canaryStore_spec`**: the store leaves the canary holding `G`, `x17 = 0`, and changes only
  `x16` and `x17` (`storeClobbers`);
* **`canaryCheck_spec`**: the comparison leaves `CheckOut v G`: only `x16`, `x17` and the flags
  changed (`checkClobbers`), `x16 = x17 = 0`, `Z` set exactly when the canary `v` is `G`, and
  memory unchanged;
* **`canaryCheck_contract`**: with `b.ne fail`, the run goes on when the canary is intact and
  to `fail` when it is not, in `CheckOut` either way.

**The frame.** `frameInv_canary_mem` and `frameInvS_canary_mem` take the canary's cell out of the
frame invariant's memory, `bodyArea_canary` puts it back, and `FrameInvS.of_regs` carries the
invariant over code that changes only `x16`, `x17` and the flags.

**The function.** `function_correct_sp`: from `AAPCS64.Call` with the guard in the rest of
memory, and a body that runs from `FrameInvS` with the canary holding `G` to a protected exit
with it holding some `v` (`K v`), either `v = G` and the function returns to `ra` with
`AAPCS64.Ret` and `Q`, or `v ≠ G` and the run reaches the failure call, the function's last
directive, in the body's state (`FrameInvS`, whose unwind state is intact: `FrameInvS.unwindOk`).
`function_correct_sp_intact`: a body that keeps the canary returns. The linked code
(`fnProgSP_linked`): the frame code and the protector's hold no call, so linking leaves them
unchanged (`LinkedAs.eq_of_noCall`); the failure call's `bl` may be linked to a displacement.

**Not here.** The dynamic form (`function_correct_dyn_sp`) needs the dynamic area (step 21.5b).
`function_correct_sp`'s body premise is an aligned run, not `FunctionContract`'s `Always` run
with its body invariant (a run of that kind is one, `Always.toAligned`); the trace-level
contracts (`FunctionContractP`) are for unprotected frames. That the failure call unwinds under
the body's row is checked on the emitted CFI (`tests/A64FrameTests.lean`).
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

/-- The canary check, branching to `fail`, for a checked configuration. -/
def canaryCheck (c : CheckedFrameConfig) (fail : Kraken.Label) : Fragment :=
  (geometry c.cfg).canaryCheck fail

/-- **A protected exit**: the canary check, then the epilogue and its `ret`. -/
def protExit (c : CheckedFrameConfig) (fail : Kraken.Label) : Code :=
  (canaryCheck c fail).prog ++ (epilogue c false).prog

/-- A protected function's body as code: as `bodyProg`, with a protected exit (`protExit`) for
each `earlyReturn`. -/
def bodyProgSP (c : CheckedFrameConfig) (fail : Kraken.Label) : List FnPart → Code
  | [] => []
  | .code f :: ps | .dispatch f _ :: ps => f.prog ++ bodyProgSP c fail ps
  | .earlyReturn :: ps => protExit c fail ++ bodyProgSP c fail ps

/-- The indices in `bodyProgSP c fail parts`, from `k`, where a protected exit starts: each
`earlyReturn`'s, then the final one's, at the end. -/
def exitsFromSP (c : CheckedFrameConfig) (fail : Kraken.Label) : Nat → List FnPart → List Nat
  | k, [] => [k]
  | k, .code f :: ps | k, .dispatch f _ :: ps => exitsFromSP c fail (k + f.prog.length) ps
  | k, .earlyReturn :: ps => k :: exitsFromSP c fail (k + (protExit c fail).length) ps

/-- The indices in `bodyProgSP c fail parts` where a protected exit starts. -/
def exitsSP (c : CheckedFrameConfig) (fail : Kraken.Label) (parts : List FnPart) : List Nat :=
  exitsFromSP c fail 0 parts

/-- **The code of the protected function `name`**, as `Frame.function` emits it (its label and
CFI aside) with a stack protector: the prologue, the canary store, the body (`bodyProgSP`), the
final protected exit and the failure call `failLabel name: bl __stack_chk_fail`. -/
def fnProgSP (c : CheckedFrameConfig) (name : String) (parts : List FnPart) : Code :=
  (enter c (probeLabel name)).prog ++ ((canaryStore c).prog ++
    (bodyProgSP c (failLabel name) parts ++
      (protExit c (failLabel name) ++ failProg (failLabel name))))

/-- A protected body's fragments, with their CFI: each part's, and for an `earlyReturn` the early
protected exit `Geometry.exitFrag fail (last := false)`. -/
def bodyFragsSP (c : CheckedFrameConfig) (fail : Kraken.Label) (parts : List FnPart) :
    List Fragment :=
  parts.map (FnPart.frag ((geometry c.cfg).exitFrag fail (last := false)))

/-- **The protected function as a fragment**, with the CFI `Frame.function` emits between its
directives (`.cfi_startproc` and `.cfi_endproc` aside): the prologue, the canary store, the body
and the final exit with the failure call. Its code is `fnProgSP` (`fnFragSP_prog`). -/
def fnFragSP (c : CheckedFrameConfig) (name : String) (parts : List FnPart) : Fragment :=
  concat (enter c (probeLabel name) :: canaryStore c ::
    (bodyFragsSP c (failLabel name) parts ++ [(geometry c.cfg).exitFrag (failLabel name)]))

theorem canaryStore_prog {c : CheckedFrameConfig} (h : c.cfg.stackProtector = true) :
    (canaryStore c).prog = canaryStoreProg c.cfg.canaryOff := by
  simp [canaryStore, Geometry.canaryStore, h,
    c.cfg.noOnePush_bodyBase (by simp [FrameConfig.noOnePush, h])]

theorem canaryCheck_prog {c : CheckedFrameConfig} (h : c.cfg.stackProtector = true)
    (fail : Kraken.Label) : (canaryCheck c fail).prog = canaryCheckProg c.cfg.canaryOff fail := by
  simp [canaryCheck, Geometry.canaryCheck, h,
    c.cfg.noOnePush_bodyBase (by simp [FrameConfig.noOnePush, h])]

theorem exitFrag_early_prog {c : CheckedFrameConfig} (h : c.cfg.stackProtector = true)
    (fail : Kraken.Label) : ((geometry c.cfg).exitFrag fail false).prog = protExit c fail := by
  simp only [Geometry.exitFrag, geometry_canaryOff, h, ↓reduceIte, Bool.false_eq_true]
  rfl

theorem exitFrag_prog {c : CheckedFrameConfig} (h : c.cfg.stackProtector = true)
    (fail : Kraken.Label) :
    ((geometry c.cfg).exitFrag fail).prog = protExit c fail ++ failProg fail := by
  simp only [Geometry.exitFrag, geometry_canaryOff, h, ↓reduceIte]
  simp only [protExit, canaryCheck, epilogue, failFrag]
  show (_ ++ _) ++ _ = _
  rw [List.append_assoc]

theorem bodyFragsSP_prog {c : CheckedFrameConfig} (h : c.cfg.stackProtector = true)
    (fail : Kraken.Label) :
    ∀ parts, (bodyFragsSP c fail parts).flatMap (·.prog) = bodyProgSP c fail parts
  | [] => rfl
  | .code f :: ps | .dispatch f _ :: ps => by
    have ih := bodyFragsSP_prog h fail ps
    simp only [bodyFragsSP, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih]; rfl
  | .earlyReturn :: ps => by
    have ih := bodyFragsSP_prog h fail ps
    simp only [bodyFragsSP, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih, FnPart.frag, exitFrag_early_prog h]; rfl

theorem fnFragSP_prog {c : CheckedFrameConfig} (h : c.cfg.stackProtector = true) (name : String)
    (parts : List FnPart) : (fnFragSP c name parts).prog = fnProgSP c name parts := by
  rw [fnFragSP, concat_prog, List.flatMap_cons, List.flatMap_cons, List.flatMap_append,
    bodyFragsSP_prog h]
  simp [fnProgSP, exitFrag_prog h]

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

variable {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p] {k : Nat}
  {post : MachineState → Prop} {s : MachineData} {Rest : Mem 64 → Prop}

/-- **`adrp` and `ldr` through `sym`'s GOT slot** (`Emit.gotLoad`) leave the slot's contents `a`
in `r`, and change nothing else. -/
theorem gotLoad_run (sym : Kraken.Label) (r : XReg) {slot a : Int64}
    (hslot : R.symbol? .got sym = some slot) (hc : CodeAt p k (Emit.gotLoad sym r))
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

section Runs

variable {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p] {k : Nat}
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

theorem immAddr_sp_nat (regs : Reg64s) (co : Nat) :
    immAddr regs .SP (.ofInt co) none = regs.SP.toBitVec + .ofNat 64 co := by
  rw [immAddr_none, getRegOrSp64_sp, toBitVec_ofInt_nat]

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

/-! ## The store and the check -/

theorem canaryStoreProg_length (co : Nat) :
    (canaryStoreProg co).length = (canaryAddrProg co).length + 5 := by
  simp [canaryStoreProg, guardAddrProg, Emit.gotLoad]

theorem canaryCmpProg_length (co : Nat) :
    (canaryCmpProg co).length = (canaryAddrProg co).length + 7 := by
  simp [canaryCmpProg, guardAddrProg, Emit.gotLoad]

/-- **The canary store** (`canaryStoreProg co`), from a state with `sp` aligned, the guard's GOT
slot holding its address `g` and the guard `G`, and 8 owned bytes `co` above `sp`: the canary
then holds `G`, `x17` is cleared, and nothing but `x16` and `x17` changes. -/
theorem canaryStore_spec {slot g : Int64} {G : UInt64}
    (hslot : R.symbol? .got stackChkGuard = some slot) (hc : CodeAt p k (canaryStoreProg co))
    (ha : SpAligned s)
    (hm : s.dmem =⋆ GuardCells slot g G ⋆ Owned 8 (s.regs.SP.toBitVec + .ofNat 64 co) ⋆ Rest)
    (h : ∀ s', storeClobbers.Agree s s' → s'.regs.X17 = 0 →
      (s'.dmem =⋆ GuardCells slot g G ⋆ Cell G (s.regs.SP.toBitVec + .ofNat 64 co) ⋆ Rest) →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (canaryStoreProg co).length)⟩) :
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
    (Rest := Cell G g.toBitVec ⋆ Owned 8 (s.regs.SP.toBitVec + BitVec.ofNat 64 co) ⋆ Rest)
    stackChkGuard .X16 hslot hc1 ha (by refine cast (congrFun ?_ _) hm; ac_rfl) ?_
  refine ldrReg_run (va := G) hc2 (by simpa [SpAligned] using ha)
    (Rest := LinkModel.GotFilled slot g ⋆ Owned 8 (s.regs.SP.toBitVec + BitVec.ofNat 64 co) ⋆ Rest)
    (by
      simp only [getXReg_setXReg_self, UInt64.toBitVec_ofBitVec]
      refine cast (congrFun ?_ _) hm; ac_rfl) ?_
  refine canaryAddr_run (co := co) hc3 (by simpa [SpAligned] using ha) ?_
  refine canaryStr_run (co := co) (a := .X17) (CodeAt.head hc4) (by simpa [SpAligned] using ha)
    (Rest := LinkModel.GotFilled slot g ⋆ Cell G g.toBitVec ⋆ Rest)
    (by
      simp only [canaryLoc_canaryRegs, SP_setXReg']
      refine cast (congrFun ?_ _) hm; ac_rfl) fun m hm' => ?_
  refine movZero_run (CodeAt.head (CodeAt.tail hc4)) (by simpa [SpAligned] using ha) ?_
  have hx : ∀ r, r ∉ storeClobbers.xregs →
      ((canaryRegs co ((s.regs.setXReg .X16 g.toBitVec).setXReg .X17 G.toBitVec)).setXReg
        .X17 0).getXReg r = s.regs.getXReg r := by
    intro r hr
    simp only [storeClobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [getXReg_setXReg_ne _ _ hr.2, canaryRegs_getXReg _ _ hr.1, getXReg_setXReg_ne _ _ hr.2,
      getXReg_setXReg_ne _ _ hr.1]
  rw [show k + 2 + 1 + (canaryAddrProg co).length + 1 + 1 =
    k + ((canaryAddrProg co).length + 5) by omega]
  refine h _ ⟨hx, fun _ => by simp, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩ rfl ?_
  simp only [canaryLoc_canaryRegs, SP_setXReg',
    canaryRegs_getXReg _ _ (by decide : XReg.X17 ≠ .X16), getXReg_setXReg_self,
    UInt64.ofBitVec_toBitVec] at hm'
  refine cast (congrFun ?_ _) hm'; ac_rfl

/-- What the canary comparison leaves, for the canary `v` and the guard `G`: only `x16`, `x17`
and the flags changed, both registers cleared, `Z` set exactly when the canary is intact, and
memory unchanged. -/
def CheckOut (v G : UInt64) (s s' : MachineData) : Prop :=
  checkClobbers.Agree s s' ∧ s'.regs.X16 = 0 ∧ s'.regs.X17 = 0 ∧
    s'.status.z = decide (v = G) ∧ s'.dmem = s.dmem

/-- **The canary comparison** (`canaryCmpProg co`), with the canary `co` above `sp` holding `v`
and the guard `G` reached through its GOT slot: `CheckOut v G`. -/
theorem canaryCheck_spec {slot g : Int64} {G v : UInt64}
    (hslot : R.symbol? .got stackChkGuard = some slot) (hc : CodeAt p k (canaryCmpProg co))
    (ha : SpAligned s)
    (hm : s.dmem =⋆ GuardCells slot g G ⋆ Cell v (s.regs.SP.toBitVec + .ofNat 64 co) ⋆ Rest)
    (h : ∀ s', CheckOut v G s s' →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (canaryCmpProg co).length)⟩) :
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
  refine canaryAddr_run (co := co) hc1 ha ?_
  refine canaryLdr_run (co := co) (a := .X17) (v := v) hc2 (by simpa [SpAligned] using ha)
    (Rest := LinkModel.GotFilled slot g ⋆ Cell G g.toBitVec ⋆ Rest)
    (by
      simp only [canaryLoc_canaryRegs]
      refine cast (congrFun ?_ _) hm; ac_rfl) ?_
  refine gotLoad_run (a := g)
    (Rest := Cell G g.toBitVec ⋆ Cell v (s.regs.SP.toBitVec + BitVec.ofNat 64 co) ⋆ Rest)
    stackChkGuard .X16 hslot hc3 (by simpa [SpAligned] using ha)
    (by refine cast (congrFun ?_ _) hm; ac_rfl) ?_
  refine ldrReg_run (va := G) (CodeAt.head hc4) (by simpa [SpAligned] using ha)
    (Rest := LinkModel.GotFilled slot g ⋆ Cell v (s.regs.SP.toBitVec + BitVec.ofNat 64 co) ⋆
      Rest)
    (by
      simp only [getXReg_setXReg_self, UInt64.toBitVec_ofBitVec]
      refine cast (congrFun ?_ _) hm; ac_rfl) ?_
  have hc5 := CodeAt.tail hc4
  refine alignedStep_at (CodeAt.head hc5) (by simpa [SpAligned] using ha)
    (fun _ _ _ => Interp.cmp_reg ..) ?_
  refine movZero_run (CodeAt.head (CodeAt.tail hc5)) (by simpa [SpAligned] using ha) ?_
  refine movZero_run (CodeAt.head (CodeAt.tail (CodeAt.tail hc5)))
    (by simpa [SpAligned] using ha) ?_
  rw [show k + (canaryAddrProg co).length + 1 + 2 + 1 + 1 + 1 + 1 =
    k + ((canaryAddrProg co).length + 7) by omega]
  refine h _ ⟨⟨fun r hr => ?_, fun _ => by simp, fun h => absurd h (by decide),
    fun _ => rfl, fun _ => rfl, rfl, rfl⟩, rfl, rfl, ?_, rfl⟩
  · simp only [checkClobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hr.1, hr.2, canaryRegs_getXReg _ _ hr.1]
  · simp only [subs_z]
    simp [ShiftRegExpr.interp, xz]
    exact UInt64.toBitVec_inj

/-- **The canary check** (`canaryCheckProg co fail`, the comparison and `b.ne fail`), with `fail`
defined at `j`: on with `CheckOut` when the canary is intact, to `fail` with `CheckOut` when it
is not. -/
theorem canaryCheck_contract {fail : Kraken.Label} {j : Nat} {slot g : Int64} {G v : UInt64}
    (hslot : R.symbol? .got stackChkGuard = some slot)
    (hc : CodeAt p k (canaryCheckProg co fail)) (hj : p[j]? = some (.label fail))
    (ha : SpAligned s)
    (hm : s.dmem =⋆ GuardCells slot g G ⋆ Cell v (s.regs.SP.toBitVec + .ofNat 64 co) ⋆ Rest)
    (hok : ∀ s', CheckOut v G s s' → v = G →
      ARun R p post ⟨s', p.toExecutable.addrOf (k + (canaryCheckProg co fail).length)⟩)
    (hbad : ∀ s', CheckOut v G s s' → v ≠ G → ARun R p post ⟨s', p.toExecutable.addrOf j⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  unfold canaryCheckProg at hc hok
  refine canaryCheck_spec hslot (CodeAt.left hc) ha hm fun s' hout => ?_
  have hk := CodeAt.head (CodeAt.right hc)
  have ha' : SpAligned s' := by
    unfold SpAligned
    rw [hout.1.2.1 rfl]
    exact ha
  have hz := hout.2.2.2.1
  by_cases hv : v = G
  · refine alignedStep_at (s' := s') hk ha' (fun _ _ _ => ?_) ?_
    · rw [Interp.b_cond]
      simp [CondCode.interp, hz, hv]
    · simpa [Nat.add_assoc] using hok s' hout hv
  · refine .step _ (· = ⟨s', p.toExecutable.addrOf j⟩) ⟨ha', ?_⟩
      (fun _ h' => h' ▸ hbad s' hout hv)
    rw [Step.step1_at R hk, Interp.b_cond, label_target hj]
    simp [CondCode.interp, hz, hv]
    rfl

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

theorem canaryStoreProg_noCall (co : Nat) :
    (canaryStoreProg co).all (fun d => !isCall d) = true := by
  simp only [canaryStoreProg, List.all_append, canaryAddrProg_noCall, Bool.and_true]
  rfl

theorem protExit_noCall {c : CheckedFrameConfig} (h : c.cfg.stackProtector = true)
    (fail : Kraken.Label) : (protExit c fail).all (fun d => !isCall d) = true := by
  simp only [protExit, canaryCheck_prog h, List.all_append, canaryCheckProg, canaryCmpProg,
    canaryAddrProg_noCall, noCall_of_safe ((geometry c.cfg).epilogueFrag_safe
      (geometry_epilogue_noLoop c) false), epilogue, Bool.true_and, Bool.and_true]
  rfl

/-- The failure call as linked: its label, then the `bl` as linked. -/
theorem failProg_linked {fail : Kraken.Label} {r : Code} (h : LinkedAs (failProg fail) r) :
    ∃ d, r = [.label fail, d] := by
  rcases r with _ | ⟨d₁, _ | ⟨d₂, _ | ⟨d₃, r⟩⟩⟩
  · exact (h : False).elim
  · exact (h.2 : False).elim
  · obtain ⟨hd | ⟨sym, off, hbl, -⟩, -⟩ := h
    · exact ⟨d₂, by rw [hd]⟩
    · simp [Link.Seq.bl] at hbl
  · exact (h.2.2 : False).elim

/-- **The linked code of a protected function**: the prologue, the canary store, a linked body
`bfl`, the final protected exit, the failure label and the linked failure call `bl`. -/
theorem fnProgSP_linked {c : CheckedFrameConfig} (h : c.cfg.stackProtector = true)
    {name : String} {parts : List FnPart} {fl : Code} (hl : LinkedAs (fnProgSP c name parts) fl) :
    ∃ bfl d, fl = (enter c (probeLabel name)).prog ++ ((canaryStore c).prog ++
        (bfl ++ (protExit c (failLabel name) ++ [.label (failLabel name), d]))) ∧
      LinkedAs (bodyProgSP c (failLabel name) parts) bfl := by
  obtain ⟨r₁, r₂, rfl, h₁, h₂⟩ := LinkedAs.split hl
  obtain ⟨r₃, r₄, rfl, h₃, h₄⟩ := LinkedAs.split h₂
  obtain ⟨b, r₅, rfl, hb, h₅⟩ := LinkedAs.split h₄
  obtain ⟨r₆, r₇, rfl, h₆, h₇⟩ := LinkedAs.split h₅
  obtain ⟨d, rfl⟩ := failProg_linked h₇
  rw [LinkedAs.eq_of_safeIn h₁ ((geometry c.cfg).enterProg_safeIn (probeLabel name)),
    LinkedAs.eq_of_noCall h₃ (by rw [canaryStore_prog h]; exact canaryStoreProg_noCall _),
    LinkedAs.eq_of_noCall h₆ (protExit_noCall h _)]
  exact ⟨b, d, rfl, hb⟩

/-- **Where the protected exits are**: an index of `exitsFromSP c fail k parts` is the end of the
body, or the start of an early protected exit in it. -/
theorem exitsFromSP_mem (c : CheckedFrameConfig) (fail : Kraken.Label) (parts : List FnPart) :
    ∀ {k j : Nat}, j ∈ exitsFromSP c fail k parts →
      j = k + (bodyProgSP c fail parts).length ∨
        ∃ pre post, bodyProgSP c fail parts = pre ++ (protExit c fail ++ post) ∧
          j = k + pre.length := by
  induction parts with
  | nil =>
    intro k j h
    simp only [exitsFromSP, List.mem_singleton] at h
    exact .inl (by simp [bodyProgSP, h])
  | cons p ps ih =>
    intro k j h
    have step : ∀ (f : Code), bodyProgSP c fail (p :: ps) = f ++ bodyProgSP c fail ps →
        j ∈ exitsFromSP c fail (k + f.length) ps →
        j = k + (bodyProgSP c fail (p :: ps)).length ∨
          ∃ pre post, bodyProgSP c fail (p :: ps) = pre ++ (protExit c fail ++ post) ∧
            j = k + pre.length := fun f hf h => by
      rw [hf]
      rcases ih h with h | ⟨pre, post, he, hj⟩
      · exact .inl (by simp [h, Nat.add_assoc])
      · exact .inr ⟨f ++ pre, post, by simp [he], by simp [hj, Nat.add_assoc]⟩
    cases p with
    | code f => exact step f.prog rfl h
    | dispatch f _ => exact step f.prog rfl h
    | earlyReturn =>
      simp only [exitsFromSP, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr ⟨[], bodyProgSP c fail ps, rfl, by simp⟩
      · exact step _ rfl h

/-- **A protected exit in the linked body**: at each exit `j`, the linked body followed by the
final protected exit holds a protected exit from index `j`. -/
theorem exitSP_split {c : CheckedFrameConfig} (h : c.cfg.stackProtector = true)
    {fail : Kraken.Label} {parts : List FnPart} {bfl : Code}
    (hb : LinkedAs (bodyProgSP c fail parts) bfl) (F : Code) {j : Nat}
    (hj : j ∈ exitsSP c fail parts) :
    ∃ A C, bfl ++ (protExit c fail ++ F) = A ++ (protExit c fail ++ C) ∧ A.length = j := by
  rcases exitsFromSP_mem c fail parts hj with hj | ⟨pre, post, he, hj⟩
  · exact ⟨bfl, F, rfl, by simp [hj, ← LinkedAs.length_eq hb]⟩
  · rw [he] at hb
    obtain ⟨b₁, b₂, rfl, h₁, h₂⟩ := LinkedAs.split hb
    obtain ⟨b₃, b₄, rfl, h₃, -⟩ := LinkedAs.split h₂
    rw [LinkedAs.eq_of_noCall h₃ (protExit_noCall h fail)]
    exact ⟨b₁, b₄ ++ (protExit c fail ++ F), by simp, by simp [hj, ← LinkedAs.length_eq h₁]⟩

/-! ## The protected function -/

/-- The frame's unwind state is intact in every state of `FrameInvS`: at the failure call too. -/
theorem FrameInvS.unwindOk {cfg : FrameConfig} {e : Nat} {S R : Mem 64 → Prop} {ra : Int64}
    {t s : MachineData} (h : FrameInvS cfg e S R ra t s) : UnwindOk cfg ra t s :=
  ⟨h.unwindCells, h.2.2.2.2.1, h.2.2.2.1⟩

/-- The protected function's last directive is the failure call. -/
theorem fnProgSP_getLast? (c : CheckedFrameConfig) (name : String) (parts : List FnPart) :
    (fnProgSP c name parts).getLast? = some (Emit.bl (.label stackChkFail)) := by
  simp [fnProgSP, failProg]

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

/-- **A protected static function: the two outcomes.** As `function_correct`, for a checked
configuration with a stack protector, the code `fnProgSP` linked as `fl` in a unit run under a
resolver `Rs` that gives `__stack_chk_guard` a GOT slot `slot`; the slot holds the guard's
address `g` and the guard holds `G` (`GuardCells slot g G`, part of the rest of memory, kept by
the body). The body starts with the canary holding `G` (`CanaryBody … G`) and runs to a protected
exit with the canary holding some `v` it establishes `K v` of. Then for some such `v`:
* **intact** (`v = G`): the run returns to `ra`, aligned, with `AAPCS64.Ret` and `Q`;
* **overwritten** (`v ≠ G`): the run reaches the failure call `bl __stack_chk_fail`, the
  function's last directive (`fl`'s, a `bl` as linked), with the body's state: `FrameInvS` (so
  `sp` at the body's `B`, aligned, and the unwind state intact, `FrameInvS.unwindOk`) and `Q`.

The body premise is a plain aligned run (a `FunctionContract`-shaped `Always` run is one,
`Always.toAligned`). -/
theorem function_correct_sp (c : CheckedFrameConfig) (hsp : c.cfg.stackProtector = true)
    (parts : List FnPart) (before fl after : Code) [WellFormedLayout (before ++ (fl ++ after))]
    (Rs : SymbolResolver) (slot g : Int64) (G : UInt64) (e : Nat) (R R' : Mem 64 → Prop)
    (ra : Int64) (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (name : String) (K : UInt64 → Prop) :
    let W := before ++ (fl ++ after)
    let X := Executable.withResolver W.toExecutable Rs
    let base := before.length + (enter c).prog.length + (canaryStore c).prog.length
    let atExit : MachineState → Prop := fun st =>
      ∃ j ∈ exitsSP c (failLabel name) parts, st.pc = W.toExecutable.addrOf (base + j)
    Rs.symbol? .got stackChkGuard = some slot →
    LinkedAs (fnProgSP c name parts) fl →
    d.disjoint (geometry c.cfg).leaveClobbers = true →
    d.disjoint checkClobbers = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat →
    (∀ s, FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec G) (GuardCells slot g G ⋆ R)
        ra t s → SameArgs t s →
      Eventually (alignedStep X)
        (fun st => atExit st ∧ ∃ v, K v ∧
          FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec v) (GuardCells slot g G ⋆ R')
            ra t st.data ∧ Q t st.data)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R) ra t →
    Eventually (alignedStep X)
      (fun st => ∃ v, K v ∧
        ((v = G ∧ st.pc = ra ∧ SpAligned st.data ∧
            AAPCS64.Ret (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R') ra t st.data ∧
            Q t st.data) ∨
          (v ≠ G ∧ st.pc = W.toExecutable.addrOf (before.length + fl.length - 1) ∧
            FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec v) (GuardCells slot g G ⋆ R')
              ra t st.data ∧ Q t st.data)))
      ⟨t, W.toExecutable.addrOf before.length⟩ := by
  intro W X base atExit hslot hlink hdl hdc hQ hroom hbody hcall
  obtain ⟨bfl, dl, rfl, hb⟩ := fnProgSP_linked hsp hlink
  have hel : (enter c (probeLabel name)).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length _ _
  have hA : c.cfg.A_b ≤ 2 ^ 64 := by
    have := t.regs.SP.toBitVec.isLt
    simp only [geometry_N, FrameConfig.N] at hroom
    omega
  -- The prologue, at `before.length`.
  obtain ⟨le, hle⟩ := sub_of_eq (W := W) (A := before) (p := (enter c (probeLabel name)).prog)
    (C := ((canaryStore c).prog ++ (bfl ++ (protExit c (failLabel name) ++
      [.label (failLabel name), dl]))) ++ after) (by simp [W])
  have hpro := run_of_fragmentSpec hle (enter_closed c _) (enter_resolverFree c _) Rs
    (enter_correct c (probeLabel name) e (GuardCells slot g G ⋆ R) ra t hroom hcall) (rfl : t = t)
  rw [hel] at hpro
  refine eventually_trans _ _ _ _ hpro ?_
  rintro ⟨s, pc⟩ ⟨hpc, hinv, hargs, -, -⟩
  dsimp only at hpc hinv hargs
  subst hpc
  -- The canary store.
  have hcs : CodeAt W (before.length + (enter c).prog.length)
      (canaryStoreProg c.cfg.canaryOff) := by
    rw [← canaryStore_prog hsp]
    exact CodeAt.of_eq (A := before ++ (enter c (probeLabel name)).prog)
      (C := (bfl ++ (protExit c (failLabel name) ++ [.label (failLabel name), dl])) ++ after)
      (by simp [W]) (by simp [hel])
  have ha := FrameInvS.sp_aligned hinv
  have hca : canaryAddr c.cfg t.regs.SP.toBitVec =
      s.regs.SP.toBitVec + .ofNat 64 c.cfg.canaryOff := by
    rw [canaryAddr_eq hsp, hinv.2.2.1]
  have hm := frameInv_canary_mem hsp hinv
  rw [hca] at hm
  refine canaryStore_spec (R := Rs) (p := W)
    (Rest := FrameParts c.cfg ra t ⋆
      Owned c.cfg.canaryOff ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec) ⋆
      Reserve e ((geometry c.cfg).bodySp t.regs.SP.toBitVec) ⋆ R) hslot hcs ha
    (by refine cast (congrFun ?_ _) hm; ac_rfl) fun s' hag _ hm' => ?_
  have hx : ∀ r, r ≠ .X16 → r ≠ .X17 → s'.regs.getXReg r = s.regs.getXReg r :=
    fun r h16 h17 => hag.1 r (by simp [storeClobbers, h16, h17])
  have hF : FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec G) (GuardCells slot g G ⋆ R)
      ra t s' := by
    refine FrameInvS.of_regs hinv hx (hag.2.1 rfl) ?_
    have h2 : (FrameParts c.cfg ra t ⋆
        (Owned c.cfg.canaryOff ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec) ⋆
          Cell G (canaryAddr c.cfg t.regs.SP.toBitVec)) ⋆
        Reserve e ((geometry c.cfg).bodySp t.regs.SP.toBitVec) ⋆ (GuardCells slot g G ⋆ R))
        s'.dmem := by
      rw [hca]
      refine cast (congrFun ?_ _) hm'; ac_rfl
    exact sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => bodyArea_canary hsp hA h) h) (fun _ h => h) h) (fun _ h => h) h2
  have hbase : before.length + (enter c).prog.length +
      (canaryStoreProg c.cfg.canaryOff).length = base := by
    rw [← canaryStore_prog hsp]
  rw [hbase]
  -- The body, to a protected exit.
  refine eventually_trans _ _ _ _ (hbody s' hF (SameArgs.of_regs hargs hx)) ?_
  rintro ⟨s3, pc⟩ ⟨⟨j, hj, hpc⟩, v, hK, hF3, hq3⟩
  dsimp only at hpc hF3 hq3
  subst hpc
  obtain ⟨A, C, hAC, hAl⟩ := exitSP_split hsp hb [.label (failLabel name), dl] hj
  have hW : W = (before ++ (enter c (probeLabel name)).prog ++ (canaryStore c).prog ++ A) ++
      ((canaryCheckProg c.cfg.canaryOff (failLabel name)) ++
        ((leave c).prog ++ ([retInstr] ++ (C ++ after)))) := by
    show before ++ (((enter c (probeLabel name)).prog ++ ((canaryStore c).prog ++
      (bfl ++ (protExit c (failLabel name) ++ [.label (failLabel name), dl])))) ++ after) = _
    rw [hAC, protExit, canaryCheck_prog hsp, epilogue_prog]
    simp
  have hPl : (before ++ (enter c (probeLabel name)).prog ++ (canaryStore c).prog ++ A).length =
      base + j := by
    simp [base, hel, hAl]
    omega
  have hcc := CodeAt.of_eq hW hPl
  -- The failure label.
  have hjf : W[(before ++ (enter c (probeLabel name)).prog ++ (canaryStore c).prog ++ bfl ++
      protExit c (failLabel name)).length]? = some (.label (failLabel name)) := by
    refine CodeAt.head (d := .label (failLabel name)) (c := [dl])
      (CodeAt.of_eq (C := after) ?_ rfl)
    simp [W]
  have hfl : (before ++ (enter c (probeLabel name)).prog ++ (canaryStore c).prog ++ bfl ++
      protExit c (failLabel name)).length + 1 = before.length +
      ((enter c (probeLabel name)).prog ++ ((canaryStore c).prog ++ (bfl ++
        (protExit c (failLabel name) ++ [.label (failLabel name), dl])))).length - 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  -- The canary check.
  have ha3 := FrameInvS.sp_aligned hF3
  have hm3 := frameInvS_canary_mem hF3
  have hca3 : canaryAddr c.cfg t.regs.SP.toBitVec =
      s3.regs.SP.toBitVec + .ofNat 64 c.cfg.canaryOff := by
    rw [canaryAddr_eq hsp, hF3.2.2.1]
  rw [hca3] at hm3
  refine canaryCheck_contract (R := Rs) (p := W) (G := G) (g := g) (v := v)
    (Rest := FrameParts c.cfg ra t ⋆
      Owned c.cfg.canaryOff ((geometry c.cfg).bodyAddr t.regs.SP.toBitVec) ⋆
      Reserve e ((geometry c.cfg).bodySp t.regs.SP.toBitVec) ⋆ R') hslot hcc hjf ha3
    (by refine cast (congrFun ?_ _) hm3; ac_rfl) (fun s4 hout hv => ?_) (fun s4 hout hv => ?_)
  all_goals
    have hx4 : ∀ r, r ≠ .X16 → r ≠ .X17 → s4.regs.getXReg r = s3.regs.getXReg r :=
      fun r h16 h17 => hout.1.1 r (by simp [checkClobbers, h16, h17])
    have hF4 : FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec v)
        (GuardCells slot g G ⋆ R') ra t s4 :=
      FrameInvS.of_regs hF3 hx4 (hout.1.2.1 rfl) (by rw [hout.2.2.2.2]; exact hF3.2.2.2.2.2.2)
    have hmem4 : memory s4 = memory s3 :=
      memory_eq_iff.2 ⟨hout.2.2.2.2, hout.1.2.2.2.2.1 rfl⟩
    have hq4 : Q t s4 := hQ _ _ (Clobbers.agreeOn_of_agree hdc hout.1) hmem4 hq3
  -- Intact: the epilogue and its `ret`.
  · have hW' : W = (before ++ (enter c (probeLabel name)).prog ++ (canaryStore c).prog ++ A ++
        canaryCheckProg c.cfg.canaryOff (failLabel name)) ++
        ((leave c).prog ++ ([retInstr] ++ (C ++ after))) := by
      rw [hW]
      simp
    obtain ⟨ll, hll⟩ := sub_of_eq hW'
    have hepi := run_of_fragmentSpec hll (leave_closed c) (leave_resolverFree c) Rs
      (leave_correct c e (GuardCells slot g G ⋆ R') ra t) hF4.toFrameInv
    rw [List.length_append, hPl] at hepi
    refine eventually_trans _ _ _ _ hepi ?_
    rintro ⟨u, pc⟩ ⟨hpc, ⟨hsp', hsaved, h30, hmu⟩, hal, hag, hdm⟩
    dsimp only at hpc hsp' hsaved h30 hmu hal hag hdm
    subst hpc
    have hk : W[base + j + (canaryCheckProg c.cfg.canaryOff (failLabel name)).length +
        (leave c).prog.length]? = some retInstr := by
      refine CodeAt.head (c := C ++ after) (CodeAt.of_eq (A := before ++
        (enter c (probeLabel name)).prog ++ (canaryStore c).prog ++ A ++
        canaryCheckProg c.cfg.canaryOff (failLabel name) ++ (leave c).prog) (C := []) ?_ ?_)
      · rw [hW']
        simp
      · rw [List.length_append, List.length_append, hPl]
    refine ret_step Rs hk hal ⟨v, hK, .inl ⟨hv, ?_, hal, ⟨hsp', hsaved, hmu⟩,
      hQ _ _ (Clobbers.agreeOn_of_agree hdl hag) hdm hq4⟩⟩
    show Int64.ofBitVec (u.regs.getRegOrZr (xz .X30)) = ra
    have : u.regs.getRegOrZr (xz .X30) = ra.toBitVec := by
      simp only [xz, getRegOrZr_low_reg, RegWidth.bits, BitVec.setWidth_eq]
      exact h30
    rw [this]
    rfl
  -- Overwritten: at the failure call.
  · refine .done _ ⟨v, hK, .inr ⟨hv, ?_, hF4, hq4⟩⟩
    show W.toExecutable.addrOf _ = W.toExecutable.addrOf _
    rw [← hfl, addrOf_label_succ hjf]

/-- **A body that keeps the canary returns.** `function_correct_sp` with the body leaving the
canary holding the guard `G`: the function goes from `AAPCS64.Call` to `ra` with `AAPCS64.Ret`
and `Q`. -/
theorem function_correct_sp_intact (c : CheckedFrameConfig) (hsp : c.cfg.stackProtector = true)
    (parts : List FnPart) (before fl after : Code) [WellFormedLayout (before ++ (fl ++ after))]
    (Rs : SymbolResolver) (slot g : Int64) (G : UInt64) (e : Nat) (R R' : Mem 64 → Prop)
    (ra : Int64) (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (name : String) :
    let W := before ++ (fl ++ after)
    let X := Executable.withResolver W.toExecutable Rs
    let base := before.length + (enter c).prog.length + (canaryStore c).prog.length
    let atExit : MachineState → Prop := fun st =>
      ∃ j ∈ exitsSP c (failLabel name) parts, st.pc = W.toExecutable.addrOf (base + j)
    Rs.symbol? .got stackChkGuard = some slot →
    LinkedAs (fnProgSP c name parts) fl →
    d.disjoint (geometry c.cfg).leaveClobbers = true →
    d.disjoint checkClobbers = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat →
    (∀ s, FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec G) (GuardCells slot g G ⋆ R)
        ra t s → SameArgs t s →
      Eventually (alignedStep X)
        (fun st => atExit st ∧ FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec G)
          (GuardCells slot g G ⋆ R') ra t st.data ∧ Q t st.data)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R) ra t →
    Eventually (alignedStep X)
      (fun st => st.pc = ra ∧ SpAligned st.data ∧
        AAPCS64.Ret (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R') ra t st.data ∧ Q t st.data)
      ⟨t, W.toExecutable.addrOf before.length⟩ := by
  intro W X base atExit hslot hlink hdl hdc hQ hroom hbody hcall
  refine eventually_weaken _ _ _ _ ?_ (function_correct_sp c hsp parts before fl after Rs slot g G
    e R R' ra Q d t name (· = G) hslot hlink hdl hdc hQ hroom
    (fun s hs ha => eventually_weaken _ _ _ _ (fun _ ⟨hx, hF, hq⟩ => ⟨hx, G, rfl, hF, hq⟩)
      (hbody s hs ha)) hcall)
  rintro st ⟨v, rfl, ⟨-, h⟩ | ⟨hne, -⟩⟩
  · exact h
  · exact absurd rfl hne

end AArch64Asm.Frame
