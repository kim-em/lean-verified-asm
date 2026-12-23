/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Bti
public import AArch64Asm.Frame.Proof.DynFunction
public import AArch64Asm.Frame.Proof.Protector
public import AArch64Asm.Frame.Proof.ProtectorDyn

/-!
# The frame contracts for the BTI-padded function

Milestone 21, step 21.9. `Frame.functionWith cfg name parts { bti := true }` without `pacRet`
emits `Frame.function`'s items with `bti c` before the function's first instruction
(`functionWith_bti`), so its code, linked at index `pre.length` of a unit, is `bti c` followed by
the code the frame contracts are about (`fnProg c name parts`, or `fnProgSP` with a stack
protector). With `pacRet` it emits `Frame.function`'s items exactly (`functionWith_signed`), the
signing `paciasp` being the pad, and every frame contract applies to it as stated.

**The head step** (`btiC_run`): from an aligned state, `bti c` is one step to the next index in
the same state. Kraken executes it as `next s`: it has no `PSTATE.BTYPE` (`docs/KRAKEN.md`, gap
L4), and the landing rule is checked statically instead (`AArch64Asm.Bti`). On hardware a
compatible `bti c` is likewise a `nop`. So the step changes no register, memory, flag or PAuth
state, and nothing the frame predicates read.

**The lifted contracts** state each frame contract for the padded code: the unit is
`pre ++ [bti c] ++ fl ++ after`, the run starts at the pad (`pre.length`), and every other
quantity is the unpadded contract's with `before := pre ++ [bti c]`, so the function's own code
(`fnCode`, `bodyCode`, `cieCode`), its body start (`base`), its exits and its dispatches are counted
from the instruction after the pad. Each is proved by the head step and the unpadded contract at
`before`:
* `FunctionContractB` (`functionWith_correct`), from `FunctionContract`;
* `FunctionContractDB` (`functionWith_correct_dyn`), from `FunctionContractD`;
* `functionWith_correct_sp` and `functionWith_correct_sp_intact`, from `function_correct_sp`
  and `function_correct_sp_intact`;
* `functionWith_correct_dyn_sp` and `functionWith_correct_dyn_sp_intact`, from
  `function_correct_dyn_sp` and `function_correct_dyn_sp_intact`.

The pad's own address is not in the function's code as `OwnState` reads it (`fnCode` counts
from `before`), so `StaysOut` asks nothing of a state there. Such a state is an activation at its
caller's `sp`, as at the unpadded entry, which the CIE row exempts (`cieCode`): the pad comes
before the prologue, and its row would be the CIE's. `ValidEntry` is constrained as in the
unpadded contract, at the indices of `fl` after its first.

**The trace-level contracts** lift the same way, with one premise added, that the pad is not
the return address (`ReturnsOnce` covers the prologue from the instruction after the pad). The
invariant has the pad's state besides the phases of `FnSegInv` (`FnSegInvD`). All three
decompose the trace as the pad's step followed by a run from the instruction after it
(`PadSegments`, by `pad_guarantee`). P and PK add the unpadded `FnSegments` of that run; PD, like
`FunctionContractPD`, has none:
* `FunctionContractPB` (`functionWith_correctP`), from `FunctionContractP`;
* `FunctionContractPKB` (`functionWith_correctPK`), from `FunctionContractPK`;
* `FunctionContractPDB` (`functionWith_correctP_dyn`), from `FunctionContractPD`: the dynamic
  invariant and `PadSegments` only.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

/-- The BTI entry pad as a directive: `bti c`. -/
abbrev btiDir : Directive := .instr Bti.btiC

/-! ## What `functionWith` emits -/

/-- **`functionWith` is `Frame.function` with the entry pad**: its items are `function`'s, with
`entryPad` after the label and `.cfi_startproc`, and it accepts exactly what `function` does. -/
theorem functionWith_eq_map (cfg : FrameConfig) (name : String) (parts : List FnPart)
    (opts : FnOptions) :
    functionWith cfg name parts opts = (function cfg name parts).map
      (fun items => items.take 2 ++ entryPad opts cfg.pacRet ++ items.drop 2) := by
  unfold function functionWith
  cases hc : cfg.checked with
  | error e => rfl
  | ok c =>
    simp only [bind, Except.bind]
    generalize (forIn parts PUnit.unit _ : Except String PUnit) = L
    rcases L with e | u
    · rfl
    cases isProbeName name <;> cases isOkName name <;> cases guardCheck c name parts <;>
      cases ((geometry c.cfg).N == 0 || c.cfg.stackProtector || boundaryRows c parts) <;>
      simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, Except.map]

/-- **Without `pacRet`, the padded function is `function`'s with `bti c` first**: right after
the label and `.cfi_startproc`, before the code the frame contracts are about. -/
theorem functionWith_bti {cfg : FrameConfig} {name : String} {parts : List FnPart}
    {items : List Item} (hp : cfg.pacRet = none)
    (hf : functionWith cfg name parts { bti := true } = .ok items) :
    ∃ items₀, function cfg name parts = .ok items₀ ∧
      items = items₀.take 2 ++ [.kraken btiDir] ++ items₀.drop 2 := by
  rw [functionWith_eq_map] at hf
  cases h : function cfg name parts with
  | error e => rw [h] at hf; cases hf
  | ok i₀ =>
    rw [h] at hf
    refine ⟨i₀, rfl, ?_⟩
    simp only [Except.map, Except.ok.injEq] at hf
    rw [← hf]
    simp [entryPad, hp]

/-- **With `pacRet`, `functionWith` is `Frame.function`**: the signing `paciasp` is the pad. -/
theorem functionWith_signed {cfg : FrameConfig} (hp : cfg.pacRet.isSome = true) (name : String)
    (parts : List FnPart) (opts : FnOptions) :
    functionWith cfg name parts opts = function cfg name parts := by
  rw [functionWith_eq_map]
  cases function cfg name parts with
  | error e => rfl
  | ok i₀ =>
    have : entryPad opts cfg.pacRet = [] := by
      simp [entryPad, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.mp hp]
    simp [Except.map, this]

theorem function_ok_of_functionWith {cfg : FrameConfig} {name : String} {parts : List FnPart}
    {opts : FnOptions} (h : ∃ items, functionWith cfg name parts opts = .ok items) :
    ∃ items, function cfg name parts = .ok items := by
  obtain ⟨items, h⟩ := h
  rw [functionWith_eq_map] at h
  cases hf : function cfg name parts with
  | error e => rw [hf] at h; cases h
  | ok i₀ => exact ⟨i₀, rfl⟩

/-! ## The head step -/

/-- **The entry pad's step**: `bti c` at index `k`, from an aligned state, is an aligned step to
`k + 1` in the same state. -/
theorem btiC_run [PACFunction] {R : SymbolResolver} {p : Kraken.AArch64.Program}
    [WellFormedLayout p] {k : Nat} {s : MachineData} {post : MachineState → Prop}
    (hk : p[k]? = some btiDir) (ha : SpAligned s)
    (h : ARun R p post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  alignedStep_at hk ha (fun _ _ _ => rfl) h

theorem btiDir_at (pre rest : Code) :
    ((pre ++ [btiDir]) ++ rest)[pre.length]? = some btiDir := by
  simp

theorem length_pad (pre : Code) : (pre ++ [btiDir]).length = pre.length + 1 := by simp

/-! ## The lifted contracts -/

/-- **The padded function's contract** (`FunctionContract` for
`Frame.functionWith … { bti := true }` without `pacRet`; proved for every frame and body:
`functionWith_correct`): the unit is `pre ++ [bti c] ++ fl ++ after`, with `fl` linking
`fnProg c name parts` after the pad, and the run starts at the pad. Every other quantity is
`FunctionContract`'s at `before := pre ++ [bti c]` (see the module documentation). -/
def FunctionContractB [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) : Prop :=
  ∀ (pre fl after : Code) [WellFormedLayout ((pre ++ [btiDir]) ++ (fl ++ after))]
    (Rs : SymbolResolver) (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData) (name : String)
    (ValidEntry : Int64 → Prop),
    let before := pre ++ [btiDir]
    let W := before ++ (fl ++ after)
    let X := W.toExecutable
    let lr := c.cfg.lr t.pauth ra t.regs.SP.toBitVec
    let base := before.length + headLen c
    let B := (geometry c.cfg).bodySp t.regs.SP.toBitVec
    let atExit : MachineState → Prop := fun st =>
      (∃ j ∈ exits c parts, st.pc = W.toExecutable.addrOf (base + j)) ∧
        st.data.regs.SP.toBitVec = B
    let inBody : Int64 → Prop := bodyCode c parts W before.length
    let own : MachineData → Int64 → MachineState → Prop :=
      OwnState (fnCode c parts W before.length) (cieCode c parts W before.length)
        (signedCode c parts W before.length)
    let targets : Int64 → Int64 → Prop := fun brPc pc =>
      ∃ b ∈ dispatchBrs c parts, brPc = W.toExecutable.addrOf (base + b.1) ∧
        ∃ l ∈ b.2, W.toExecutable.labels.label? l = some pc
    let I := BodyInv c.cfg lr t Rs X inBody own ValidEntry targets
    c.cfg.pacRet = none →
    c.cfg.stackProtector = false →
    (∃ items, Frame.functionWith c.cfg name parts { bti := true } = .ok items) →
    LinkedAs (fnProg c name parts) fl →
    (∀ pc, ValidEntry pc → ∀ j, 0 < j → j < fl.length →
      pc ≠ W.toExecutable.addrOf (before.length + j)) →
    d.disjoint (exitClobbers c) = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat →
    PacReady c.cfg t ra →
    (∀ s, FrameInv c.cfg e R lr t s → SameArgs t s → KeysKept c.cfg t s →
      Always I (gstepUntil (alignedMachine Rs) SpAligned X atExit)
        (fun st => atExit st ∧ FrameInv c.cfg e R' lr t st.data ∧ Q t st.data ∧
          SpAligned st.data ∧ KeysKept c.cfg t st.data)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) R ra t →
    Eventually (alignedStep Rs X)
      (fun st => st.pc = ra ∧ SpAligned st.data ∧
        AAPCS64.Ret (stackNeed c.cfg e t) R' ra t st.data ∧ Q t st.data ∧
        KeysKept c.cfg t st.data)
      ⟨t, W.toExecutable.addrOf pre.length⟩

/-- **The padded function's contract, with a dynamic frame** (`FunctionContractD` for
`Frame.functionWith … { bti := true }` without `pacRet`; proved for every dynamic frame and body:
`functionWith_correct_dyn`), lifted as `FunctionContractB` lifts `FunctionContract`. -/
def FunctionContractDB [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) : Prop :=
  ∀ (pre fl after : Code) [WellFormedLayout ((pre ++ [btiDir]) ++ (fl ++ after))]
    (Rs : SymbolResolver) (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (Tr : MachineData → Nat → MachineData → Prop)
    (d : Clobbers) (t : MachineData) (name : String)
    (ValidEntry : Int64 → Prop),
    let before := pre ++ [btiDir]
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
    c.cfg.pacRet = none →
    c.cfg.stackProtector = false →
    (∃ items, Frame.functionWith c.cfg name parts { bti := true } = .ok items) →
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
      ⟨t, W.toExecutable.addrOf pre.length⟩

/-- **The padded function meets its contract** (`FunctionContractB`): the pad's step
(`btiC_run`), then `function_correct` after it. -/
theorem functionWith_correct [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) :
    FunctionContractB c parts := by
  intro pre fl after _ Rs e R R' ra Q d t name ValidEntry before W X lr base B atExit inBody own
    targets I _hp hsp hok hlink hvalid hd hQ hroom hready hbody hcall
  refine btiC_run (btiDir_at pre (fl ++ after)) hcall.1 ?_
  have h := function_correct c parts before fl after Rs e R R' ra Q d t name ValidEntry hsp
    (function_ok_of_functionWith hok) hlink hvalid hd hQ hroom hready hbody hcall
  rwa [show W.toExecutable.addrOf before.length = W.toExecutable.addrOf (pre.length + 1) by
    rw [length_pad]] at h

/-- **The padded function with a dynamic frame meets its contract** (`FunctionContractDB`): the
pad's step (`btiC_run`), then `function_correct_dyn` after it. -/
theorem functionWith_correct_dyn [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) :
    FunctionContractDB c parts := by
  intro pre fl after _ Rs e R R' ra Q Tr d t name ValidEntry before W X lr base isExit atExit
    trapped trappedTr inBody own targets I hdyn _hp hsp hok hlink hvalid hd hQ hroom hready hbody
    hcall
  refine btiC_run (btiDir_at pre (fl ++ after)) hcall.1 ?_
  have h := function_correct_dyn c parts before fl after Rs e R R' ra Q Tr d t name ValidEntry
    hdyn hsp (function_ok_of_functionWith hok) hlink hvalid hd hQ hroom hready hbody hcall
  rwa [show W.toExecutable.addrOf before.length = W.toExecutable.addrOf (pre.length + 1) by
    rw [length_pad]] at h

/-- **The padded protected function** (`function_correct_sp` for the code of
`Frame.functionWith … { bti := true }` without `pacRet`: `bti c`, then `fnProgSP c name parts`),
lifted as `FunctionContractB` lifts `FunctionContract`: the pad's step (`btiC_run`), then
`function_correct_sp` after it. -/
theorem functionWith_correct_sp [PACFunction] (c : CheckedFrameConfig)
    (hsp : c.cfg.stackProtector = true)
    (_hp : c.cfg.pacRet = none)
    (parts : List FnPart) (pre fl after : Code)
    [WellFormedLayout ((pre ++ [btiDir]) ++ (fl ++ after))]
    (Rs : SymbolResolver) (slot g : Int64) (G : UInt64) (e : Nat) (R R' : Mem 64 → Prop)
    (ra : Int64) (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (name : String) (K : UInt64 → Prop) :
    let before := pre ++ [btiDir]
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
      ⟨t, W.toExecutable.addrOf pre.length⟩ := by
  intro before W X lr base atExit atFail hslot hlink hdl hdc hQ hroom hready hbody hcall
  refine btiC_run (btiDir_at pre (fl ++ after)) hcall.1 ?_
  have h := function_correct_sp c hsp parts before fl after Rs slot g G e R R' ra Q d t name K
    hslot hlink hdl hdc hQ hroom hready hbody hcall
  rwa [show W.toExecutable.addrOf before.length = W.toExecutable.addrOf (pre.length + 1) by
    rw [length_pad]] at h

/-- **The padded protected function whose body keeps the canary** (`function_correct_sp_intact`
for the code of `Frame.functionWith … { bti := true }` without `pacRet`), lifted as
`functionWith_correct_sp`. -/
theorem functionWith_correct_sp_intact [PACFunction] (c : CheckedFrameConfig)
    (hsp : c.cfg.stackProtector = true)
    (_hp : c.cfg.pacRet = none)
    (parts : List FnPart) (pre fl after : Code)
    [WellFormedLayout ((pre ++ [btiDir]) ++ (fl ++ after))]
    (Rs : SymbolResolver) (slot g : Int64) (G : UInt64) (e : Nat) (R R' : Mem 64 → Prop)
    (ra : Int64) (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (name : String) :
    let before := pre ++ [btiDir]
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
      ⟨t, W.toExecutable.addrOf pre.length⟩ := by
  intro before W X lr base atExit hslot hlink hdl hdc hQ hroom hready hbody hcall
  refine btiC_run (btiDir_at pre (fl ++ after)) hcall.1 ?_
  have h := function_correct_sp_intact c hsp parts before fl after Rs slot g G e R R' ra Q d t
    name hslot hlink hdl hdc hQ hroom hready hbody hcall
  rwa [show W.toExecutable.addrOf before.length = W.toExecutable.addrOf (pre.length + 1) by
    rw [length_pad]] at h

/-- **The padded protected function with a dynamic frame** (`function_correct_dyn_sp` for the
code of `Frame.functionWith … { bti := true }` without `pacRet`), lifted as
`functionWith_correct_sp`. -/
theorem functionWith_correct_dyn_sp [PACFunction] (c : CheckedFrameConfig)
    (hsp : c.cfg.stackProtector = true)
    (_hp : c.cfg.pacRet = none)
    (parts : List FnPart) (pre fl after : Code)
    [WellFormedLayout ((pre ++ [btiDir]) ++ (fl ++ after))]
    (Rs : SymbolResolver) (slot g : Int64) (G : UInt64) (e : Nat) (R R' : Mem 64 → Prop)
    (ra : Int64) (Q : MachineData → MachineData → Prop)
    (Tr : MachineData → Nat → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (name : String) (K : UInt64 → Prop) (Sk : MachineData → Prop) :
    let before := pre ++ [btiDir]
    let W := before ++ (fl ++ after)
    let X := W.toExecutable
    let lr := c.cfg.lr t.pauth ra t.regs.SP.toBitVec
    let base := before.length + headLen c + (canaryStore c).prog.length
    let atExit : MachineState → Prop := fun st =>
      ∃ j ∈ exitsSP c name parts, st.pc = W.toExecutable.addrOf (base + j)
    let atFail : MachineState → Prop := fun st =>
      ∃ j ∈ exitsSP c name parts,
        st.pc = W.toExecutable.addrOf (base + j + (canaryCmpProg c.cfg.canarySlot).length + 1)
    let trappedTr : MachineState → Prop := fun st =>
      ∃ i, DynTrapAtSP c name parts i ∧ st.pc = W.toExecutable.addrOf (base + i) ∧
        Tr t i st.data
    @symbol? Rs (.gotEntry .got) stackChkGuard = some slot →
    LinkedAs (fnProgSP c name parts) fl →
    d.disjoint (exitClobbers c) = true →
    d.disjoint checkClobbers = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (∀ s s', checkClobbers.Agree s s' → memory s' = memory s → Sk s → Sk s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat →
    PacReady c.cfg t ra →
    (∀ s, FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec G) (GuardCells slot g G ⋆ R)
        lr t s → SameArgs t s → KeysKept c.cfg t s →
      Eventually (alignedStep Rs X)
        (fun st => (atExit st ∧ ∃ v, K v ∧
            CanaryExit c.cfg t.regs.SP.toBitVec slot g G v st.data ∧
            (v = G → (∃ L Out gh, FrameInvD c.cfg e L Out (GuardCells slot g G ⋆ R') lr gh t
                st.data) ∧ Q t st.data ∧ KeysKept c.cfg t st.data) ∧
            (v ≠ G → Sk st.data)) ∨
          trappedTr st)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R) ra t →
    Eventually (alignedStep Rs X)
      (fun st => (∃ v, K v ∧
          ((v = G ∧ st.pc = ra ∧ SpAligned st.data ∧
              AAPCS64.Ret (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R') ra t st.data ∧
              Q t st.data ∧ KeysKept c.cfg t st.data) ∨
            (v ≠ G ∧ atFail st ∧ CanaryExit c.cfg t.regs.SP.toBitVec slot g G v st.data ∧
              Sk st.data))) ∨
        trappedTr st)
      ⟨t, W.toExecutable.addrOf pre.length⟩ := by
  intro before W X lr base atExit atFail trappedTr hslot hlink hdl hdc hQ hSk hroom hready hbody
    hcall
  refine btiC_run (btiDir_at pre (fl ++ after)) hcall.1 ?_
  have h := function_correct_dyn_sp c hsp parts before fl after Rs slot g G e R R' ra Q Tr d t
    name K Sk hslot hlink hdl hdc hQ hSk hroom hready hbody hcall
  rwa [show W.toExecutable.addrOf before.length = W.toExecutable.addrOf (pre.length + 1) by
    rw [length_pad]] at h

/-- **The padded protected dynamic function whose body keeps the canary**
(`function_correct_dyn_sp_intact` for the code of `Frame.functionWith … { bti := true }` without
`pacRet`), lifted as `functionWith_correct_sp`. -/
theorem functionWith_correct_dyn_sp_intact [PACFunction] (c : CheckedFrameConfig)
    (hsp : c.cfg.stackProtector = true) (hdyn : c.cfg.dynamic = true)
    (_hp : c.cfg.pacRet = none)
    (parts : List FnPart) (pre fl after : Code)
    [WellFormedLayout ((pre ++ [btiDir]) ++ (fl ++ after))]
    (Rs : SymbolResolver) (slot g : Int64) (G : UInt64) (e : Nat) (R R' : Mem 64 → Prop)
    (ra : Int64) (Q : MachineData → MachineData → Prop)
    (Tr : MachineData → Nat → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (name : String) :
    let before := pre ++ [btiDir]
    let W := before ++ (fl ++ after)
    let X := W.toExecutable
    let lr := c.cfg.lr t.pauth ra t.regs.SP.toBitVec
    let base := before.length + headLen c + (canaryStore c).prog.length
    let atExit : MachineState → Prop := fun st =>
      ∃ j ∈ exitsSP c name parts, st.pc = W.toExecutable.addrOf (base + j)
    let trappedTr : MachineState → Prop := fun st =>
      ∃ i, DynTrapAtSP c name parts i ∧ st.pc = W.toExecutable.addrOf (base + i) ∧
        Tr t i st.data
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
        (fun st => (atExit st ∧ SpAligned st.data ∧
            (∃ L Out gh, FrameInvD c.cfg e (Cell G (canaryAddr c.cfg t.regs.SP.toBitVec) ⋆ L)
              Out (GuardCells slot g G ⋆ R') lr gh t st.data) ∧
            Q t st.data ∧ KeysKept c.cfg t st.data) ∨
          trappedTr st)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R) ra t →
    Eventually (alignedStep Rs X)
      (fun st => (st.pc = ra ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R') ra t st.data ∧
          Q t st.data ∧ KeysKept c.cfg t st.data) ∨
        trappedTr st)
      ⟨t, W.toExecutable.addrOf pre.length⟩ := by
  intro before W X lr base atExit trappedTr hslot hlink hdl hdc hQ hroom hready hbody hcall
  refine btiC_run (btiDir_at pre (fl ++ after)) hcall.1 ?_
  have h := function_correct_dyn_sp_intact c hsp hdyn parts before fl after Rs slot g G e R R'
    ra Q Tr d t name hslot hlink hdl hdc hQ hroom hready hbody hcall
  rwa [show W.toExecutable.addrOf before.length = W.toExecutable.addrOf (pre.length + 1) by
    rw [length_pad]] at h

/-! ## The trace-level contracts -/

/-- **The pad's trace**: every raw prefix from the pad `start` (entered in `t`) is the empty one,
or the pad's step, with its labels `ls`, followed by a prefix from the next instruction in the
same state. With `FnSegments` from there, it is the padded function's trace decomposition. -/
def PadSegments [PACFunction] (W : Code) [Layout W] (start : Nat) (Rs : SymbolResolver)
    (X : Executable) (stop : MachineState → Prop) (t : MachineData) : Prop :=
  ∀ tr u, VerifiedAsm.Reach machine Rs X stop ⟨t, W.toExecutable.addrOf start⟩ tr u →
    (tr = [] ∧ u = ⟨t, W.toExecutable.addrOf start⟩) ∨
    ∃ ls tr', tr = (⟨t, W.toExecutable.addrOf start⟩, ls) :: tr' ∧
      VerifiedAsm.Reach machine Rs X stop ⟨t, W.toExecutable.addrOf (start + 1)⟩ tr' u

theorem size_pos_at {W : Code} [l : WellFormedLayout W] {k : Nat} {i : Instr}
    (hk : W[k]? = some (.instr i)) : 0 < l.size k := by
  simp only [Kraken.Layout.size, hk]
  exact l.instrSize_pos k

/-- **The pad's step, over raw runs**: a guarantee from the next instruction is one from the pad,
with the pad's state (aligned) in the invariant, and every prefix from the pad is the pad's step
then one from the next instruction (`PadSegments`). -/
theorem pad_guarantee [PACFunction] {W : Code} [WellFormedLayout W] {k : Nat}
    (hk : W[k]? = some btiDir) {Rs : SymbolResolver} {stop I Q : MachineState → Prop}
    {t : MachineData} (hns : ¬stop ⟨t, W.toExecutable.addrOf k⟩) (ha : SpAligned t)
    (h : Guarantee machine Rs W.toExecutable stop I Q ⟨t, W.toExecutable.addrOf (k + 1)⟩) :
    Guarantee machine Rs W.toExecutable stop
        (fun u => (u = ⟨t, W.toExecutable.addrOf k⟩ ∧ SpAligned t) ∨ I u) Q
        ⟨t, W.toExecutable.addrOf k⟩ ∧
      PadSegments W k Rs W.toExecutable stop t := by
  let ch : Nat → MachineState := fun n =>
    if n = 0 then ⟨t, W.toExecutable.addrOf k⟩ else ⟨t, W.toExecutable.addrOf (k + 1)⟩
  have hc : ∀ i < 1, ¬stop (ch i) ∧ @step1 _ Rs W.toExecutable (ch i) (· = ch (i + 1)) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨hns, step1_next Rs hk fun _ _ _ => rfl⟩
  refine ⟨(Guarantee.chain_then (M := machine) (c := ch) (n := 1) hc h).weaken ?_
    fun _ _ h => h, ?_⟩
  · rintro st (⟨i, hi, rfl⟩ | h)
    · obtain rfl : i = 0 := by omega
      exact .inl ⟨rfl, ha⟩
    · exact .inr h
  · have e0 : ch 0 = ⟨t, W.toExecutable.addrOf k⟩ := by simp [ch]
    have e1 : ch 1 = ⟨t, W.toExecutable.addrOf (k + 1)⟩ := by simp [ch]
    intro tr u hr
    rw [← e0] at hr
    rcases Reach.chain (M := machine) (c := ch) (n := 1) hc hr with
      ⟨hlt, hu, -⟩ | ⟨trS, trV, htr, hlen, -, hsrc, hV⟩
    · obtain rfl : tr = [] := List.length_eq_zero_iff.mp (by omega)
      exact .inl ⟨rfl, hu.trans e0⟩
    · obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hlen
      obtain ⟨i, hi, he⟩ := hsrc p (by simp)
      obtain rfl : i = 0 := by omega
      rw [e1] at hV
      refine .inr ⟨p.2, trV, ?_, hV⟩
      rw [htr, ← e0, ← he]
      rfl

/-- **The padded function's trace-level contract** (`FunctionContractP` for
`Frame.functionWith … { bti := true }` without `pacRet`; proved for every frame and body:
`functionWith_correctP`), lifted as `FunctionContractB` lifts `FunctionContract`. One premise is
added: the pad is not the return address. The conclusion's invariant has the pad's state besides
`FnSegInv`'s phases, and the trace decomposition is the pad's step (`PadSegments`) then
`FnSegments` from the instruction after it. -/
def FunctionContractPB [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) : Prop :=
  ∀ (pre fl after : Code) [WellFormedLayout ((pre ++ [btiDir]) ++ (fl ++ after))]
    (Rs : SymbolResolver) (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData) (name : String)
    (ValidEntry : Int64 → Prop) (Jb : MachineData → MachineState → Prop),
    let before := pre ++ [btiDir]
    let W := before ++ (fl ++ after)
    let X := W.toExecutable
    let E := t.regs.SP.toBitVec
    let lr := c.cfg.lr t.pauth ra E
    let base := before.length + headLen c
    let B := (geometry c.cfg).bodySp E
    let atExit : MachineState → Prop := fun st =>
      (∃ j ∈ exits c parts, st.pc = W.toExecutable.addrOf (base + j)) ∧
        st.data.regs.SP.toBitVec = B
    let inBody : Int64 → Prop := bodyCode c parts W before.length
    let own : MachineData → Int64 → MachineState → Prop :=
      OwnState (fnCode c parts W before.length) (cieCode c parts W before.length)
        (signedCode c parts W before.length)
    let targets : Int64 → Int64 → Prop := fun brPc pc =>
      ∃ b ∈ dispatchBrs c parts, brPc = W.toExecutable.addrOf (base + b.1) ∧
        ∃ l ∈ b.2, W.toExecutable.labels.label? l = some pc
    let I := BodyInvP c.cfg lr t Rs X inBody own ValidEntry targets
    let bodyStop : MachineState → Prop := fun st => atExit st ∨ Returned ra E st
    c.cfg.pacRet = none →
    c.cfg.stackProtector = false →
    (∃ items, Frame.functionWith c.cfg name parts { bti := true } = .ok items) →
    LinkedAs (fnProg c name parts) fl →
    (∀ pc, ValidEntry pc → ∀ j, 0 < j → j < fl.length →
      pc ≠ W.toExecutable.addrOf (before.length + j)) →
    d.disjoint (exitClobbers c) = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ E.toNat →
    PacReady c.cfg t ra →
    ReturnsOnce c parts W before.length Rs X e R' ra t →
    ra ≠ W.toExecutable.addrOf pre.length →
    (∀ s, FrameInv c.cfg e R lr t s → SameArgs t s → KeysKept c.cfg t s →
      Guarantee machine Rs X bodyStop (fun u => SpAligned u.data ∧ I u ∧ Jb s u)
        (fun st => atExit st ∧ FrameInv c.cfg e R' lr t st.data ∧ Q t st.data ∧
          KeysKept c.cfg t st.data)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) R ra t →
    Guarantee machine Rs X (Returned ra E)
        (fun u => (u = ⟨t, W.toExecutable.addrOf pre.length⟩ ∧ SpAligned t) ∨
          FnSegInv c parts W before.length e R R' ra Q t I Jb u)
        (fun st => Returned ra E st ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed c.cfg e t) R' ra t st.data ∧ Q t st.data ∧
          KeysKept c.cfg t st.data)
        ⟨t, W.toExecutable.addrOf pre.length⟩ ∧
      PadSegments W pre.length Rs X (Returned ra E) t ∧
      FnSegments c parts W before.length Rs X e R R' ra Q t I Jb

/-- **The padded function's trace-level contract, with what the prologue keeps**
(`FunctionContractPK` for `Frame.functionWith … { bti := true }` without `pacRet`; proved for every
frame and body: `functionWith_correctPK`), lifted as `FunctionContractPB` lifts
`FunctionContractP`. -/
def FunctionContractPKB [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) : Prop :=
  ∀ (pre fl after : Code) [WellFormedLayout ((pre ++ [btiDir]) ++ (fl ++ after))]
    (Rs : SymbolResolver) (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData) (name : String)
    (ValidEntry : Int64 → Prop) (Jb : MachineData → MachineState → Prop),
    let before := pre ++ [btiDir]
    let W := before ++ (fl ++ after)
    let X := W.toExecutable
    let E := t.regs.SP.toBitVec
    let lr := c.cfg.lr t.pauth ra E
    let base := before.length + headLen c
    let B := (geometry c.cfg).bodySp E
    let atExit : MachineState → Prop := fun st =>
      (∃ j ∈ exits c parts, st.pc = W.toExecutable.addrOf (base + j)) ∧
        st.data.regs.SP.toBitVec = B
    let inBody : Int64 → Prop := bodyCode c parts W before.length
    let own : MachineData → Int64 → MachineState → Prop :=
      OwnState (fnCode c parts W before.length) (cieCode c parts W before.length)
        (signedCode c parts W before.length)
    let targets : Int64 → Int64 → Prop := fun brPc pc =>
      ∃ b ∈ dispatchBrs c parts, brPc = W.toExecutable.addrOf (base + b.1) ∧
        ∃ l ∈ b.2, W.toExecutable.labels.label? l = some pc
    let I := BodyInvP c.cfg lr t Rs X inBody own ValidEntry targets
    let bodyStop : MachineState → Prop := fun st => atExit st ∨ Returned ra E st
    c.cfg.pacRet = none →
    c.cfg.stackProtector = false →
    (∃ items, Frame.functionWith c.cfg name parts { bti := true } = .ok items) →
    LinkedAs (fnProg c name parts) fl →
    (∀ pc, ValidEntry pc → ∀ j, 0 < j → j < fl.length →
      pc ≠ W.toExecutable.addrOf (before.length + j)) →
    d.disjoint (exitClobbers c) = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ E.toNat →
    PacReady c.cfg t ra →
    ReturnsOnce c parts W before.length Rs X e R' ra t →
    ra ≠ W.toExecutable.addrOf pre.length →
    (∀ s, FrameInv c.cfg e R lr t s → SameArgs t s → EnterKeeps t s → KeysKept c.cfg t s →
      Guarantee machine Rs X bodyStop (fun u => SpAligned u.data ∧ I u ∧ Jb s u)
        (fun st => atExit st ∧ FrameInv c.cfg e R' lr t st.data ∧ Q t st.data ∧
          KeysKept c.cfg t st.data)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) R ra t →
    Guarantee machine Rs X (Returned ra E)
        (fun u => (u = ⟨t, W.toExecutable.addrOf pre.length⟩ ∧ SpAligned t) ∨
          FnSegInv c parts W before.length e R R' ra Q t I Jb u)
        (fun st => Returned ra E st ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed c.cfg e t) R' ra t st.data ∧ Q t st.data ∧
          KeysKept c.cfg t st.data)
        ⟨t, W.toExecutable.addrOf pre.length⟩ ∧
      PadSegments W pre.length Rs X (Returned ra E) t ∧
      FnSegments c parts W before.length Rs X e R R' ra Q t I Jb

/-- **The padded function's trace-level contract, with a dynamic frame** (`FunctionContractPD`
for `Frame.functionWith … { bti := true }` without `pacRet`; proved for every dynamic frame and
body: `functionWith_correctP_dyn`), lifted as `FunctionContractPB` lifts `FunctionContractP`,
the pad's trace (`PadSegments`) to the return or a trap. -/
def FunctionContractPDB [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) : Prop :=
  ∀ (pre fl after : Code) [WellFormedLayout ((pre ++ [btiDir]) ++ (fl ++ after))]
    (Rs : SymbolResolver) (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (Tr : MachineData → Nat → MachineData → Prop)
    (d : Clobbers) (t : MachineData) (name : String)
    (ValidEntry : Int64 → Prop) (Jb : MachineData → MachineState → Prop),
    let before := pre ++ [btiDir]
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
    c.cfg.pacRet = none →
    c.cfg.stackProtector = false →
    (∃ items, Frame.functionWith c.cfg name parts { bti := true } = .ok items) →
    LinkedAs (fnProg c name parts) fl →
    (∀ pc, ValidEntry pc → ∀ j, 0 < j → j < fl.length →
      pc ≠ W.toExecutable.addrOf (before.length + j)) →
    d.disjoint (exitClobbers c) = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ E.toNat →
    PacReady c.cfg t ra →
    ReturnsOnceD c parts W before.length Rs X e R' ra t →
    ra ≠ W.toExecutable.addrOf pre.length →
    (∀ s, FrameInv c.cfg e R lr t s → SameArgs t s → EnterKeeps t s → KeysKept c.cfg t s →
      Guarantee machine Rs X bodyStop (fun u => SpAligned u.data ∧ I u ∧ Jb s u)
        (fun st => (atExit st ∧ (∃ L Out gh, FrameInvD c.cfg e L Out R' lr gh t st.data) ∧
            Q t st.data ∧ KeysKept c.cfg t st.data) ∨
          trappedTr st)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) R ra t →
    Guarantee machine Rs X (fun st => Returned ra E st ∨ trapped st)
      (fun u => (u = ⟨t, W.toExecutable.addrOf pre.length⟩ ∧ SpAligned t) ∨
        FnSegInvD c parts W before.length e R R' ra Q t I Jb u)
      (fun st => (Returned ra E st ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed c.cfg e t) R' ra t st.data ∧ Q t st.data ∧
          KeysKept c.cfg t st.data) ∨
        trappedTr st)
      ⟨t, W.toExecutable.addrOf pre.length⟩ ∧
      PadSegments W pre.length Rs X (fun st => Returned ra E st ∨ trapped st) t

theorem addr_pad [PACFunction] {pre rest : Code} [WellFormedLayout ((pre ++ [btiDir]) ++ rest)] :
    ((pre ++ [btiDir]) ++ rest).toExecutable.addrOf (pre ++ [btiDir]).length =
      ((pre ++ [btiDir]) ++ rest).toExecutable.addrOf (pre.length + 1) := by
  rw [length_pad]

/-- **The padded function meets its trace-level contract, with what the prologue keeps**
(`FunctionContractPKB`): `functionPK_correct` after the pad, and the pad's step
(`pad_guarantee`). -/
theorem functionWith_correctPK [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) :
    FunctionContractPKB c parts := by
  intro pre fl after _ Rs e R R' ra Q d t name ValidEntry Jb before W X E lr base B atExit inBody
    own targets I bodyStop _hp hsp hok hlink hvalid hd hQ hroom hready hro hpad hbody hcall
  obtain ⟨hG, hS⟩ := functionPK_correct c parts before fl after Rs e R R' ra Q d t name
    ValidEntry Jb hsp (function_ok_of_functionWith hok) hlink hvalid hd hQ hroom hready hro
    hbody hcall
  rw [addr_pad] at hG
  obtain ⟨hG', hP⟩ := pad_guarantee (btiDir_at pre (fl ++ after)) (fun h => hpad h.1.symm)
    hcall.1 hG
  exact ⟨hG', hP, hS⟩

/-- **The padded function meets its trace-level contract** (`FunctionContractPB`):
`functionWith_correctPK` with a body premise that does not use what the prologue keeps. -/
theorem functionWith_correctP [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) :
    FunctionContractPB c parts := by
  intro pre fl after _ Rs e R R' ra Q d t name ValidEntry Jb before W X E lr base B atExit inBody
    own targets I bodyStop hp hsp hok hlink hvalid hd hQ hroom hready hro hpad hbody hcall
  exact functionWith_correctPK c parts pre fl after Rs e R R' ra Q d t name ValidEntry Jb hp hsp
    hok hlink hvalid hd hQ hroom hready hro hpad (fun s hs ha _ hk => hbody s hs ha hk) hcall

/-- **The padded function with a dynamic frame meets its trace-level contract**
(`FunctionContractPDB`): `functionP_correct_dyn` after the pad, and the pad's step
(`pad_guarantee`), which is neither the return nor a trap of the body (both are past it). -/
theorem functionWith_correctP_dyn [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) :
    FunctionContractPDB c parts := by
  intro pre fl after _ Rs e R R' ra Q Tr d t name ValidEntry Jb before W X E lr base isExit
    atExit trapped trappedTr inBody own targets I bodyStop hdyn _hp hsp hok hlink hvalid hd hQ
    hroom hready hro hpad hbody hcall
  have hG := functionP_correct_dyn c parts before fl after Rs e R R' ra Q Tr d t name
    ValidEntry Jb hdyn hsp (function_ok_of_functionWith hok) hlink hvalid hd hQ hroom hready hro
    hbody hcall
  rw [addr_pad] at hG
  have hk := btiDir_at pre (fl ++ after)
  have hns : ¬(Returned ra E ⟨t, W.toExecutable.addrOf pre.length⟩ ∨
      trapped ⟨t, W.toExecutable.addrOf pre.length⟩) := by
    rintro (h | ⟨i, -, hpc⟩)
    · exact hpad h.1.symm
    · have hb : base + i = pre.length + (1 + headLen c + i) := by
        simp only [base, before, length_pad]; omega
      rw [hb] at hpc
      exact addrOf_ne_of_pos hk (size_pos_at hk) (by omega) hpc.symm
  exact pad_guarantee hk hns hcall.1 hG

end AArch64Asm.Frame
