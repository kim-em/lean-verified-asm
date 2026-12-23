/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.DynSpec
public import AArch64Asm.Frame.States

/-!
# The contracts of a function with a dynamic frame

Milestone 21, step 21.5b: the whole function's contracts for a dynamic frame, the counterparts
of `FunctionContract` (`AArch64Asm.Frame.Spec`) and `FunctionContractPK`
(`AArch64Asm.Frame.Trace`). The proofs are `function_correct_dyn` and `functionP_correct_dyn`, in
`AArch64Asm.Frame.Proof.DynFunction`.

**Why separate contracts.** A dynamic frame's body leaves `sp` wherever its live blocks put it,
so the static contracts' exit (`sp = B`, in `FrameInv`) is not where a dynamic body stops. Its
exit is told by the activation's frame pointer (`atExitD`: an epilogue's entry with `x29 = F`),
its frame invariant there is `FrameInvD` with whatever ghost the body left, its body invariant is
`BodyInvD` (asked at the states with `x29 = F`), and its allocations and releases have a terminal
outcome, the `brk` of a failed check. Folding these into `FunctionContract` would need a
disjunctive exit and stop that change the meaning of every static body's premise; the static
contracts stay as they are, and the two share their proof skeleton (the prologue, the epilogue
and its `ret`).

* **The terminal outcome** (`DynTrapAt`): the run may stop at the `brk` of a dynamic-area part
  (`dynAlloc_trap`: an allocation whose size or descent would wrap; `release_trap`: a release
  to a mark below `sp`). There no step exists (`Step.brk_stuck`), so the run ends; the body
  premise says what holds there (`Tr t i`, for the trap at body index `i`: so a body prover
  can say which `brk` it stopped at and with what state), and the conclusion passes it on.
* **The no-wrap premise** is the body premise's: a body that reaches its exit has met every
  allocation's `FrameInvD.dynAlloc` conditions, among them that the new `sp` stays within the
  reservation the caller grants (`B − e ≤ T`). An allocation that would exceed it is not
  covered: the contracts say nothing of a body that cannot meet its premise.
* **The own states are the body-row code's** (`bodyCode`, as `AArch64Asm.Frame.DynSpec`
  says): a callee must not be there with `x29 = F` before it returns. A recursive activation's
  prologue (before `add x29, sp, #0`) and epilogue (after `ldp x29, x30`) have `x29 = F` too,
  but they are not body-row code, so a call of the function itself can meet the callee
  contract; its body has its own, lower, `x29`.
* **Protected dynamic frames** (`stackProtector = true`) are refused here, as by the static
  contracts; their contract is the two-outcome `function_correct_dyn_sp`
  (`AArch64Asm.Frame.Proof.ProtectorDyn`), with these exits and traps.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open VerifiedAsm
open AArch64Asm.Link

@[expose] public section

namespace AArch64Asm.Frame

/-! ## The traps -/

/-- **The traps of the body, from index `k`**: `i` is the index in `bodyProg c parts` (counted
from `k`) of a `brk` of a dynamic-area part, an allocation's or a release's. A mark has none. -/
def DynTrapFrom (c : CheckedFrameConfig) : Nat → List FnPart → Nat → Prop
  | _, [], _ => False
  | k, .dynAlloc _ _ _ _ f :: ps, i | k, .alloca _ _ _ _ f :: ps, i
  | k, .release _ _ f :: ps, i =>
    (k ≤ i ∧ f.prog[i - k]? = some trapInstr) ∨ DynTrapFrom c (k + f.prog.length) ps i
  | k, .code f :: ps, i | k, .dispatch f _ :: ps, i | k, .mark _ f :: ps, i =>
    DynTrapFrom c (k + f.prog.length) ps i
  | k, .earlyReturn :: ps, i => DynTrapFrom c (k + (epilogue c (last := false)).prog.length) ps i

/-- **The traps of the body**: the indices in `bodyProg c parts` of the dynamic-area parts'
`brk`s. -/
def DynTrapAt (c : CheckedFrameConfig) (parts : List FnPart) (i : Nat) : Prop :=
  DynTrapFrom c 0 parts i

/-! ## The contract -/

/-- **The contract of a function with a dynamic frame** (proved for every dynamic frame and body:
`function_correct_dyn`, in `AArch64Asm.Frame.Proof.DynFunction`). `FunctionContract`, with
* **a dynamic frame** (`c.cfg.dynamic = true`), unprotected;
* **the body premise**: from every body start in `FrameInv` with the arguments, as the prologue
  leaves it (`FrameInv.toD` gives `FrameInvD` with no live block), every guarded aligned run
  stops at the first state that is an exit of this activation (`atExitD`: an epilogue's entry
  with `x29 = F`, whatever `sp` the dynamic area left) or a trap of the body (`DynTrapAt`); an
  exit in `FrameInvD` with the rest of memory `R'`, whatever locals, outgoing area and ghost, with
  `Q t` and aligned; a trap at body index `i` with the body prover's `Tr t i`. At every state of
  the run, `BodyInvD` (among it, `sp` within the reservation `e`: `InReserve`);
* **the conclusion**: from `AAPCS64.Call`, an aligned run of the whole unit from the function's
  first instruction reaches `pc = ra` with `sp` aligned, `AAPCS64.Ret`, `Q` and the entry's PAuth
  state, or stops at a trap of the body at index `i` with `Tr t i`.

The other premises are `FunctionContract`'s, return-address signing's among them: the frame
predicates are over the link-register value `lr`, the body starts after the signing and the
prologue (`headLen c`), `PacReady`, and the body keeps the entry's PAuth state (`KeysKept`). -/
def FunctionContractD [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) : Prop :=
  ∀ (before fl after : Code) [WellFormedLayout (before ++ (fl ++ after))]
    (Rs : SymbolResolver) (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (Tr : MachineData → Nat → MachineData → Prop)
    (d : Clobbers) (t : MachineData) (name : String)
    (ValidEntry : Int64 → Prop),
    let W := before ++ (fl ++ after)
    let X := W.toExecutable
    let lr := c.cfg.lr t.pauth ra t.regs.SP.toBitVec
    let base := before.length + headLen c
    let isExit : Int64 → Prop := fun pc =>
      ∃ j ∈ exits c parts, pc = W.toExecutable.addrOf (base + j)
    let atExit : MachineState → Prop := atExitD c.cfg t isExit
    let trapped : MachineState → Prop := fun st =>
      ∃ i, DynTrapAt c parts i ∧ st.pc = W.toExecutable.addrOf (base + i)
    let trappedTr : MachineState → Prop := fun st =>
      ∃ i, DynTrapAt c parts i ∧ st.pc = W.toExecutable.addrOf (base + i) ∧ Tr t i st.data
    let inBody : Int64 → Prop := bodyCode c parts W before.length
    let own : MachineData → Int64 → MachineState → Prop := fun _ _ st => inBody st.pc
    let targets : Int64 → Int64 → Prop := fun brPc pc =>
      ∃ b ∈ dispatchBrs c parts, brPc = W.toExecutable.addrOf (base + b.1) ∧
        ∃ l ∈ b.2, W.toExecutable.labels.label? l = some pc
    let I := BodyInvD c.cfg e lr t Rs X inBody own ValidEntry targets
    c.cfg.dynamic = true →
    c.cfg.stackProtector = false →
    (∃ items, Frame.function c.cfg name parts = .ok items) →
    LinkedAs (fnProg c name parts) fl →
    (∀ pc, ValidEntry pc → ∀ j, 0 < j → j < fl.length →
      pc ≠ W.toExecutable.addrOf (before.length + j)) →
    d.disjoint (exitClobbers c) = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat →
    PacReady c.cfg t ra →
    (∀ s, FrameInv c.cfg e R lr t s → SameArgs t s → KeysKept c.cfg t s →
      Always I (gstepUntil (alignedMachine Rs) SpAligned X (fun st => atExit st ∨ trapped st))
        (fun st => (atExit st ∧ (∃ L Out gh, FrameInvD c.cfg e L Out R' lr gh t st.data) ∧
            Q t st.data ∧ SpAligned st.data ∧ KeysKept c.cfg t st.data) ∨
          trappedTr st)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) R ra t →
    Eventually (alignedStep Rs X)
      (fun st => (st.pc = ra ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed c.cfg e t) R' ra t st.data ∧ Q t st.data ∧
          KeysKept c.cfg t st.data) ∨
        trappedTr st)
      ⟨t, W.toExecutable.addrOf before.length⟩

/-! ## The trace-level contract -/

/-- **The activation returns once, for a dynamic frame**: `ReturnsOnce`, with the epilogue's
runs from every exit state in `FrameInvD`, whatever its locals, outgoing area and ghost.
`ReturnsOnceD.of_frame` discharges it from the code's addresses. -/
def ReturnsOnceD [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) (W : Code)
    [Layout W] (start : Nat) (Rs : SymbolResolver) (X : Executable) (e : Nat) (R' : Mem 64 → Prop)
    (ra : Int64) (t : MachineData) : Prop :=
  let base := start + headLen c
  let E := t.regs.SP.toBitVec
  let lr := c.cfg.lr t.pauth ra E
  (∀ tr u, VerifiedAsm.Reach machine Rs X (fun st => st.pc = W.toExecutable.addrOf base)
      ⟨t, W.toExecutable.addrOf start⟩ tr u →
    u.pc ≠ W.toExecutable.addrOf base → ¬Returned ra E u) ∧
  (∀ j ∈ exits c parts, ∀ s, (∃ L Out gh, FrameInvD c.cfg e L Out R' lr gh t s) →
    ∀ tr u, VerifiedAsm.Reach machine Rs X
        (fun st => st.pc = W.toExecutable.addrOf (base + j + epiRet c))
        ⟨s, W.toExecutable.addrOf (base + j)⟩ tr u → ¬Returned ra E u)

/-- **A state of a dynamic frame's epilogue at exit `j`, from the exit state `s`**, up to the
return: `EpiState`, with memory as at `s` (the epilogue's instructions load), and the exit's own
address only at `s` itself. -/
def EpiStateD (c : CheckedFrameConfig) (W : Code) [Layout W] (start j : Nat) (ra : Int64)
    (E : BitVec 64) (s : MachineData) (u : MachineState) : Prop :=
  SpAligned u.data ∧ u.data.dmem = s.dmem ∧
    ((∃ n ≤ epiRet c, u.pc = W.toExecutable.addrOf (start + headLen c + j + n) ∧
        (n = 0 → u.data = s)) ∨
      Returned ra E u)

/-- **The activation's invariant, by phase, for a dynamic frame**: `FnSegInv`, with each
prologue state's description (`ProStateAt`: its registers, among them `x29`, and memory) and an
epilogue entered from a first exit in `FrameInvD` (`EpiStateD`: memory as at the exit). A
recursive caller reads them: they say that the callee's frame code keeps the caller's frame,
and where it has the caller's `x29`. -/
def FnSegInvD [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Layout W]
    (start e : Nat) (R R' : Mem 64 → Prop) (ra : Int64) (Q : MachineData → MachineData → Prop)
    (t : MachineData) (I : MachineState → Prop) (Jb : MachineData → MachineState → Prop)
    (u : MachineState) : Prop :=
  let lr := c.cfg.lr t.pauth ra t.regs.SP.toBitVec
  (ProState c W start u ∧ ProStateAt c W start e R ra t u) ∨
    (∃ s, FrameInv c.cfg e R lr t s ∧ SameArgs t s ∧ KeysKept c.cfg t s ∧ SpAligned u.data ∧
      I u ∧ Jb s u) ∨
    (∃ j ∈ exits c parts, ∃ s, (∃ L Out gh, FrameInvD c.cfg e L Out R' lr gh t s) ∧ Q t s ∧
      KeysKept c.cfg t s ∧ EpiStateD c W start j ra t.regs.SP.toBitVec s u)

/-- **The trace-level contract of a function with a dynamic frame** (proved for every dynamic
frame and body: `functionP_correct_dyn`, in `AArch64Asm.Frame.Proof.DynFunction`):
`FunctionContractPK` with `FunctionContractD`'s frame. The body premise is a raw-run guarantee
from every body start in `FrameInv` with the arguments and what the prologue keeps
(`EnterKeeps`), to its first exit (`atExitD`), **the activation's return** or a trap of the body:
an exit in `FrameInvD … R'` with `Q`, a trap at index `i` with `Tr t i`, and aligned,
`BodyInvPD` and the prover's own `Jb s` at every state. The conclusion: from `AAPCS64.Call`, a
raw-run guarantee to the activation's first return or a trap of the body, with `AAPCS64.Ret` and
`Q` at the return, `Tr t i` at the trap at index `i`, and the activation's invariant by phase
(`FnSegInvD`) at every state.

The other premises are `FunctionContractPK`'s, with `ReturnsOnceD` for `ReturnsOnce`. Unlike
`FunctionContractPK`, the conclusion has no trace decomposition (`FnSegments`): its consumer,
the frame states of `AArch64Asm.Frame.States`, is not yet stated for dynamic frames. -/
def FunctionContractPD [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) : Prop :=
  ∀ (before fl after : Code) [WellFormedLayout (before ++ (fl ++ after))]
    (Rs : SymbolResolver) (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (Tr : MachineData → Nat → MachineData → Prop)
    (d : Clobbers) (t : MachineData) (name : String)
    (ValidEntry : Int64 → Prop) (Jb : MachineData → MachineState → Prop),
    let W := before ++ (fl ++ after)
    let X := W.toExecutable
    let E := t.regs.SP.toBitVec
    let lr := c.cfg.lr t.pauth ra E
    let base := before.length + headLen c
    let isExit : Int64 → Prop := fun pc =>
      ∃ j ∈ exits c parts, pc = W.toExecutable.addrOf (base + j)
    let atExit : MachineState → Prop := atExitD c.cfg t isExit
    let trapped : MachineState → Prop := fun st =>
      ∃ i, DynTrapAt c parts i ∧ st.pc = W.toExecutable.addrOf (base + i)
    let trappedTr : MachineState → Prop := fun st =>
      ∃ i, DynTrapAt c parts i ∧ st.pc = W.toExecutable.addrOf (base + i) ∧ Tr t i st.data
    let inBody : Int64 → Prop := bodyCode c parts W before.length
    let own : MachineData → Int64 → MachineState → Prop := fun _ _ st => inBody st.pc
    let targets : Int64 → Int64 → Prop := fun brPc pc =>
      ∃ b ∈ dispatchBrs c parts, brPc = W.toExecutable.addrOf (base + b.1) ∧
        ∃ l ∈ b.2, W.toExecutable.labels.label? l = some pc
    let I := BodyInvPD c.cfg e lr t Rs X inBody own ValidEntry targets
    let bodyStop : MachineState → Prop := fun st => atExit st ∨ Returned ra E st ∨ trapped st
    c.cfg.dynamic = true →
    c.cfg.stackProtector = false →
    (∃ items, Frame.function c.cfg name parts = .ok items) →
    LinkedAs (fnProg c name parts) fl →
    (∀ pc, ValidEntry pc → ∀ j, 0 < j → j < fl.length →
      pc ≠ W.toExecutable.addrOf (before.length + j)) →
    d.disjoint (exitClobbers c) = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ E.toNat →
    PacReady c.cfg t ra →
    ReturnsOnceD c parts W before.length Rs X e R' ra t →
    (∀ s, FrameInv c.cfg e R lr t s → SameArgs t s → EnterKeeps t s → KeysKept c.cfg t s →
      Guarantee machine Rs X bodyStop (fun u => SpAligned u.data ∧ I u ∧ Jb s u)
        (fun st => (atExit st ∧ (∃ L Out gh, FrameInvD c.cfg e L Out R' lr gh t st.data) ∧
            Q t st.data ∧ KeysKept c.cfg t st.data) ∨
          trappedTr st)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) R ra t →
    Guarantee machine Rs X (fun st => Returned ra E st ∨ trapped st)
      (FnSegInvD c parts W before.length e R R' ra Q t I Jb)
      (fun st => (Returned ra E st ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed c.cfg e t) R' ra t st.data ∧ Q t st.data ∧
          KeysKept c.cfg t st.data) ∨
        trappedTr st)
      ⟨t, W.toExecutable.addrOf before.length⟩

end AArch64Asm.Frame
