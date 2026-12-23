/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Frame.Proof.DynGuard
import AArch64Asm.Frame.Proof.DynScopeExample

/-!
# A recursive function with a live dynamic block across its call (milestone 21, step 21.5b)

A recursive function with a dynamic frame, `rd_fn`, proved at every depth `n` over raw runs, with
a dynamic block live across its recursive call. Its frame is `DynScopeExample`'s (`exsCfg`: a
record, `x29 = E − 16`, one 8-byte mark slot, `N = 32`). Its body is the four parts
`Frame.function` accepts (`rd_function`):
* `mark 0`;
* `dynAlloc 16` into `x9` (its block, 16 bytes below the body's `B = E − 32`);
* the guard and the call: `cbz x0, .Lrel; sub x0, x0, #1; bl rd_fn; .Lrel:`;
* `release 0`.

The unit is linked at a fixed AArch64 layout (`0x4000`, the `bl` at `0x406C` resolved to the
entry), so every address is a literal.

**The statement** (`rd_correct`): `RdContract n` at every `n`, which is `functionP_correct_dyn`'s
conclusion for this function with every premise discharged: from `AAPCS64.Call` with `x0 = n`,
a reservation `e ≥ 48 n + 16` for the frame's blocks and its callees, any rest `Rt` and a return
address out of the frame code (`FrameCode`: the prologue and the epilogue past its first
instruction), the raw-run guarantee to the first return (`AAPCS64.Ret` there), never at a trap,
with `FnSegInvD` and the activation invariant `ActInvD` at every state. Its premise is the link
model's binding of `rd_fn` to the entry.

**The proof**, by induction on `n` (`rd_of_body`, from `functionP_correct_dyn`):
* `ReturnsOnceD` from the code's addresses (`ReturnsOnceD.of_frame`), no trap from the
  postcondition (`Guarantee.narrowStop`), `ActInvD` from `FnSegInvD` (`rd_actInv`);
* the body up to the guard (`rd_pre`): `body_mark`, then `body_dynAlloc`, with the body's
  invariant from `BodyFrame` (`rd_frame`);
* the body at depth 0 (`rd_body0`): `cbz` taken, then the release and the exit (`rd_cont`:
  `body_release`, `body_exit`);
* the body at depth `n + 1` (`rd_bodyStep`): `cbz` and `sub`, then the call rule at the `bl`
  (`body_callP`, from `callRuleP_dyn_correct`), whose callee is the function at depth `n`
  (`rd_calleeAt`; and `rd_callee` for the `bl`'s valid entry, `EntersValidCalleePD.of_bl`), and
  whose continuation is `rd_cont`.

**Activation identity by `x29`.** The callee runs below the caller's block (`C = E − 48`), so the
callee's frame pointer `C − 16` is below the caller's `E − 16`. `StaysOutD` asks that no callee
state at the caller's own code (its body-row code) has the caller's `x29` before the return:
`ActInvD` says that a state of an activation with `x29` above the activation's own frame pointer
at the body-row code is the activation's return. The body's parts never write `x29` (`FpShape`),
the prologue has the caller's `x29` only at indices 0 and 1 (not body-row code), and the
epilogue reloads it at its `ldp` (index 41, not body-row code). The same invariant keeps the
callee from being the caller's stop: the caller's exit has the caller's `x29`; the caller's
return has `sp = E`, above the callee's entry `sp`, which a callee state has only in the frame
code (`ActInvD`'s `sp` clause), and the caller's return address is not frame code; and the
callee never reaches a trap.

**The caller's guard at the call** (milestone 21, step 21.6; `rd_callerGuard`,
`rd_callerGuard_entry`): at every call state of the activation reached from the body's start or
the function's entry, `sp` is less than 1 KiB below the lowest address the activation itself
touched (`ReachO`: the recursive callee's touches excluded). Each is an instance of the
generic `body_callerGuard` or `fn_callerGuard`, from the body premise (`RdBodyOK`,
`FunctionContractPD`'s, unchanged) and the function's emission (`rd_function`):
`Frame.function` checks the guard's code shape (`GuardCode`) and the own positions' body rows
(`BodyRows`) of every body (`guardCheck`, `function_guard`). No step of the body is proved
for the guard.

**A checked body with `nop` and an indirect call** (step 21.6; `cx_callerGuard`): `mark 0;
dynAlloc 16; release 0; nop; blr x10` and an early return, on the same frame, has the guard at
every call from any guarantee of `FunctionContractPD`'s body-premise form, by the emission's
check alone (`cx_guard`, `guardCheck_sound`).

**The check's cost** (step 21.6): `guardCheck` builds its tables once and is linear in the
function; a body of 256, then 65536, `cbz x0, .Lcall` before `.Lcall: blr x10` is accepted by
the compiled check (`cbzBody`), and so is a `dispatch` part of 2048 `br`s declaring 2048
targets, whose list the check reads once (`brsBody`).

**Static frames** (step 21.6; `cxs_callerGuard`, `cxp_failGuard`): every state of a static
body's run is the activation's own, at the body's `sp` `B` (derived from the run: the body does
not move `sp`, a callee returns at `B`), or a callee's, so every own call is at `B`, where a
touch of the prologue is at most 1 KiB above `sp` (`fn_callerGuard_static`), whatever the body
writes to `x29`: `add x29, x0, #0; blr x10` in a frame with a record and no frame pointer
(`cxs_guard`: a static frame's shape allows it). With a stack protector, the same holds at the
canary check's failure call `bl __stack_chk_fail`, at `B` by `function_correct_sp`'s
`CanaryExit` (`fnSP_failGuard`).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm
open AArch64Asm AArch64Asm.Link AArch64Asm.Frame
open AArch64Asm.Frame.DynScopeExample (exsCfg exsMark exsA1 exsR1 exs_mark exs_a1 exs_r1
  exs_dynamic foldl_parts_count)
open AArch64Asm.Frame.CallExample (castLayout toExecutable_cast args_nil)

namespace A64DynRecursionTests

/-! ## The function -/

/-- The function's name, the `bl`'s target. -/
def rdName : String := "rd_fn"
/-- The guard: `cbz x0, .Lrel; sub x0, x0, #1`. -/
def guardCode : Code := [Emit.cbz .X0 (.label ".Lrel"), subImm (xs .X0) (xs .X0) 1]
/-- The recursive call, `bl rd_fn`. -/
def callCode : Code := CodeModel.call .nonPic false rdName ".Lskip"
/-- The code part: the guard, the call, and the label the guard branches to. -/
def rdCall : Fragment :=
  { prog := guardCode ++ callCode ++ [.label ".Lrel"], clobbers := { xregs := [.X0, .X30] } }
/-- The body: `mark 0; dynAlloc 16 into x9; cbz x0, .Lrel; sub x0, x0, #1; bl rd_fn;
.Lrel: release 0`. The block is live across the call. -/
def rdParts : List FnPart :=
  [.mark 0 exsMark, .dynAlloc (.imm 16) .X9 ".La" 4 exsA1, .code rdCall, .release 0 ".Lr" exsR1]

theorem rd_labels : FnPart.bodyLabels rdParts = (∅ : Std.HashSet Kraken.Label).insert ".Lrel" :=
  rfl

theorem rd_contains (l : Kraken.Label) :
    (FnPart.bodyLabels rdParts).contains l = (".Lrel" == l) := by
  rw [rd_labels, Std.HashSet.contains_insert, Std.HashSet.contains_empty, Bool.or_false]

theorem rd_dynCount (a : Kraken.Label) :
    (FnPart.bodyDynCount rdParts).getD a 0 = (rdParts.flatMap FnPart.dynLabels).count a := by
  rw [FnPart.bodyDynCount, foldl_parts_count, Std.HashMap.getD_empty, Nat.zero_add]

theorem rd_once : ∀ p ∈ rdParts, ∀ l ∈ FnPart.dynLabels p,
    (rdParts.flatMap FnPart.dynLabels).count l = 1 := by
  decide +kernel

theorem rd_problem : ∀ p ∈ rdParts,
    p.problem? (FnPart.Ctx.of exsCfg.cfg rdName rdParts) = none := by
  intro p hp
  have hone := rd_once p hp
  have hLa : VerifiedAsm.Names.isLocalLabel ".La" = true := by simp [VerifiedAsm.Names.isLocalLabel]
  have hLr : VerifiedAsm.Names.isLocalLabel ".Lr" = true := by simp [VerifiedAsm.Names.isLocalLabel]
  have hnone : ∀ ls : List Kraken.Label,
      (∀ l ∈ ls, (rdParts.flatMap FnPart.dynLabels).count l = 1) →
      ls.find? (fun l => decide ¬(rdParts.flatMap FnPart.dynLabels).count l = 1) = none :=
    fun _ h => List.find?_eq_none.mpr fun l hl => by simp [h l hl]
  have hcf : (FnPart.bodyLabels rdParts).contains = fun l => ".Lrel" == l := funext rd_contains
  simp only [rdParts, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  rotate_left 2
  · unfold FnPart.Ctx.of
    simp (config := { decide := true }) only [rdCall, FnPart.problem?, List.findSome?_cons,
      guardCode, callCode, CodeModel.call, Emit.callSeq, CodeModel.callAccess,
      Emit.bl, Emit.ins, Emit.cbz, List.cons_append, List.nil_append, FnPart.directiveProblem,
      FnPart.callProblem, FnPart.targetProblem, FnPart.branchTarget?, rd_contains]
    decide +kernel
  all_goals
    simp only [FnPart.problem?, FnPart.dynProblem, FnPart.Ctx.of,
      show markIn (DynCtx.of exsCfg.cfg) 0 = .ok exsMark from rfl,
      show dynAllocIn (DynCtx.of exsCfg.cfg) (.imm 16) .X9 ".La" 4 = .ok exsA1 from rfl,
      show releaseIn (DynCtx.of exsCfg.cfg) 0 ".Lr" = .ok exsR1 from rfl,
      rd_dynCount, ne_eq, not_true_eq_false, ↓reduceIte, hcf]
    rw [hnone (FnPart.fragLabels _) hone]
    simp only [Option.filter_some, hLa, hLr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    decide +kernel

/-- The emission's guard check accepts the body (`guardCheck`, evaluated). -/
theorem rd_guard : guardCheck exsCfg rdName rdParts = true := by decide +kernel

/-- The emission's boundary-rows check accepts the function (`boundaryRows`, evaluated). -/
theorem rd_rows : boundaryRows exsCfg rdParts = true := by decide +kernel

theorem rd_function : ∃ items, Frame.function exsCfg.cfg rdName rdParts = .ok items := by
  have h := rd_problem
  simp only [Frame.function, Frame.functionWith, FrameConfig.checked_cfg, bind, Except.bind,
    rd_guard, rd_rows, Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  generalize FnPart.Ctx.of exsCfg.cfg rdName rdParts = cx at h ⊢
  simp only [rdParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [rdParts, List.forIn_cons, List.forIn_nil, h0, h1, h2, h3]
  exact ⟨_, rfl⟩


/-! ## The unit: four-byte instructions from `0x4000`, the call at `0x406C` -/

/-- The body after the call, and the epilogue. -/
def rdRest : Code := [.label ".Lrel"] ++ (exsR1.prog ++ (epilogue exsCfg).prog)
/-- The unit before the call. -/
abbrev rdBefore : Code := (enter exsCfg).prog ++ (exsMark.prog ++ (exsA1.prog ++ guardCode))
/-- The unit, as `CallRulePD` splits it at the call. -/
abbrev rdUnit (off : Int64) : Code := callUnit rdBefore .nonPic false rdName ".Lskip" off rdRest
/-- The function, linked: the `bl` resolved to `off`. -/
def rdFl (off : Int64) : Code :=
  (enter exsCfg).prog ++ ((exsMark.prog ++ (exsA1.prog ++ ((guardCode ++ (Seq.blRel off ++
    [.label ".Lrel"])) ++ (exsR1.prog ++ [])))) ++ (epilogue exsCfg).prog)

theorem rdUnit_eq (off : Int64) : rdUnit off = [] ++ (rdFl off ++ []) := by
  simp [rdFl, rdRest, linkedCall, CodeModel.callAccess]

theorem rd_linked (off : Int64) : LinkedAs (fnProg exsCfg rdName rdParts) (rdFl off) := by
  rw [fnProg, enter_label exsCfg (by decide) (probeLabel rdName) defaultProbeLabel,
    show (sign exsCfg).prog = [] from rfl, List.nil_append]
  have h := linkedAs_call CodeModel.nonPic false rdName ".Lskip" off
  simp only [linkedCall, CodeModel.callAccess] at h
  refine LinkedAs.append (LinkedAs.refl _) (LinkedAs.append ?_ (LinkedAs.refl _))
  simp only [bodyProg, rdParts, rdCall, List.append_assoc, List.append_nil]
  exact LinkedAs.append (LinkedAs.refl _) (LinkedAs.append (LinkedAs.refl _)
    (LinkedAs.append (LinkedAs.refl _) (LinkedAs.append h (LinkedAs.refl _))))

/-- The call's displacement: from the `bl` at `0x406C` to the entry at `0x4000`. -/
abbrev rdOff : Int64 := -108

@[instance_reducible]
def rdLayout : WellFormedLayout (rdUnit rdOff) where
  start := 0x4000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] rdLayout

/-- The unit's addresses. -/
abbrev addr (k : Nat) : Int64 := (rdUnit rdOff).toExecutable.addrOf k

theorem rd_len : (rdUnit rdOff).length = 43 := rfl
theorem rd_addr32 : addr 32 = 0x406C := by decide +kernel
theorem rd_off : addr 32 + rdOff = addr 0 := by decide +kernel

theorem rd_a64 : A64Layout (rdUnit rdOff) := by
  have h : ∀ j < 43, (addr j).toBitVec.toNat % 4 = 0 := by decide +kernel
  refine ⟨fun _ _ _ => rfl, fun j ins hj => h j ?_⟩
  refine Classical.byContradiction fun hn => ?_
  rw [List.getElem?_eq_none (by rw [rd_len]; omega)] at hj
  cases hj

/-- The unit, as `FunctionContractPD` splits it. -/
abbrev rdW : Code := [] ++ (rdFl rdOff ++ [])

instance rdWLayout : WellFormedLayout rdW := castLayout (rdUnit_eq rdOff) rdLayout

theorem rdW_exe : rdW.toExecutable = (rdUnit rdOff).toExecutable :=
  toExecutable_cast (rdUnit_eq rdOff) rdLayout

theorem addrW (k : Nat) : rdW.toExecutable.addrOf k = addr k := by rw [rdW_exe]

theorem rd_exits : exits exsCfg rdParts = [36] := rfl
theorem rd_bodyIdx : bodyIdx exsCfg rdParts = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18,
    20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 37, 39, 40] := by
  decide +kernel
theorem rd_enterLen : (enter exsCfg).prog.length = 4 := rfl
theorem rd_signLen : (sign exsCfg).prog.length = 0 := rfl
theorem rd_headLen : headLen exsCfg = 4 := rfl
theorem rd_epiRet : epiRet exsCfg = 2 := rfl
theorem rd_flLen : (rdFl rdOff).length = 43 := rfl

/-- The body's traps: the allocation's `brk` (body index 9) and the release's (33). -/
theorem rd_traps {i : Nat} (h : DynTrapAt exsCfg rdParts i) : i = 9 ∨ i = 33 := by
  have ha : ∀ j : Fin 24, exsA1.prog[j.1]? = some trapInstr → j.1 = 7 := by decide
  have hr : ∀ j : Fin 6, exsR1.prog[j.1]? = some trapInstr → j.1 = 3 := by decide
  have hm : exsMark.prog.length = 2 := rfl
  have hA : exsA1.prog.length = 24 := rfl
  have hc : rdCall.prog.length = 4 := rfl
  simp only [DynTrapAt, DynTrapFrom, rdParts] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · have hj := ha ⟨_, (List.getElem?_eq_some_iff.mp h2).1⟩ h2
    simp only [hm] at h1 hj
    omega
  · have hj := hr ⟨_, (List.getElem?_eq_some_iff.mp h2).1⟩ h2
    simp only [hm, hA, hc] at h1 hj
    omega
  · exact h.elim

/-! ## Addresses -/

/-- The body-row indices. -/
abbrev rdBodyL : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 20, 21, 22, 23,
  25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 37, 39, 40]

/-- The body-row code (`bodyCode`), the caller's own code for its callees (`StaysOutD`). -/
abbrev rdIn (pc : Int64) : Prop := bodyCode exsCfg rdParts rdW 0 pc

theorem rdIn_iff {pc : Int64} : rdIn pc ↔ ∃ j ∈ rdBodyL, pc = addr j := by
  simp only [rdIn, bodyCode, atIdx, rd_bodyIdx, addrW, Nat.zero_add]

theorem rd_notIn_of : ∀ k ∈ [0, 1, 41, 42], ∀ j ∈ rdBodyL, addr k ≠ addr j := by decide +kernel

theorem rd_notIn {k : Nat} (hk : k ∈ [0, 1, 41, 42]) : ¬rdIn (addr k) := by
  rw [rdIn_iff]
  rintro ⟨j, hj, h⟩
  exact rd_notIn_of k hk j hj h

/-- **The frame code**: the prologue (indices 0–3) and the epilogue past its first instruction
(41, 42). The activation's `sp` is above its body's only there, and at its return. -/
def FrameCode (pc : Int64) : Prop := ∃ n < 43, (n < 4 ∨ 41 ≤ n) ∧ pc = addr n

/-! ## The contract at depth `n` -/

/-- Memory satisfies `F` beside the rest. -/
def KeepsF (F : Mem 64 → Prop) (u : MachineState) : Prop :=
  u.data.dmem =⋆ (fun _ => True) ⋆ F

/-- **The body's own invariant** (`Jb`), for an activation entered in `t` with the rest `Rt`:
`Rt` kept, `sp` not above the entry's but in the frame code, and no body-row state with `x29`
above the activation's frame pointer. The callee's states have it too, as the body's call's
obligation `K`: a recursive callee runs below the caller's frame. -/
def rdJb (Rt : Mem 64 → Prop) (t : MachineData) (_s : MachineData) (u : MachineState) : Prop :=
  KeepsF Rt u ∧ (u.data.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat ∨ FrameCode u.pc) ∧
    ((dynFp exsCfg.cfg t.regs.SP.toBitVec).toNat < u.data.regs.X29.toBitVec.toNat → ¬rdIn u.pc)

/-- **The activation's invariant beyond `FnSegInvD`**: `Rt` kept, `sp` not above the entry's but
in the frame code, and a body-row state with `x29` above the activation's frame pointer is the
return. A caller's frame pointer is above its callee's, so this says that the callee's run is
out of the caller's own states (`StaysOutD`). -/
def ActInvD (Rt : Mem 64 → Prop) (ra : Int64) (t : MachineData) (u : MachineState) : Prop :=
  KeepsF Rt u ∧ (u.data.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat ∨ FrameCode u.pc) ∧
    ((dynFp exsCfg.cfg t.regs.SP.toBitVec).toNat < u.data.regs.X29.toBitVec.toNat → rdIn u.pc →
      Returned ra t.regs.SP.toBitVec u)

section Contract

variable (M : LinkModel)

/-- The unit's executable (run under the model's resolver, `M.resolver`). -/
abbrev rdX : Executable := (rdUnit rdOff).toExecutable

/-- The `br` targets (none: the body has no `dispatch`). -/
abbrev rdTargets : Int64 → Int64 → Prop := fun brPc pc =>
  ∃ b ∈ dispatchBrs exsCfg rdParts,
    brPc = addr (([] : Code).length + (enter exsCfg).prog.length + b.1) ∧
      ∃ l ∈ b.2, (rdUnit rdOff).toExecutable.labels.label? l = some pc

/-- The function's body invariant (`FunctionContractPD`'s `I`) for this unit. -/
abbrev rdI [PACFunction] (e : Nat) (ra : Int64) (t : MachineData) : MachineState → Prop :=
  BodyInvPD exsCfg.cfg e ra t M.resolver rdX rdIn (fun _ _ st => rdIn st.pc) (· = addr 0) rdTargets

/-- The traps of the body. -/
abbrev rdTrapped (st : MachineState) : Prop :=
  ∃ i, DynTrapAt exsCfg rdParts i ∧
    st.pc = addr (([] : Code).length + (enter exsCfg).prog.length + i)

/-- The body's exit. -/
abbrev rdAtExit (t : MachineData) : MachineState → Prop :=
  atExitD exsCfg.cfg t fun pc => ∃ j ∈ exits exsCfg rdParts,
    pc = addr (([] : Code).length + (enter exsCfg).prog.length + j)

/-- The body's stop: its exit, the activation's return or a trap. -/
abbrev rdBodyStop (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  rdAtExit t st ∨ Returned ra t.regs.SP.toBitVec st ∨ rdTrapped st

/-- The activation's invariant by phase (`FnSegInvD`) for this unit. -/
abbrev rdSeg [PACFunction] (e : Nat) (Rt : Mem 64 → Prop) (ra : Int64) (t : MachineData) :
    MachineState → Prop :=
  FnSegInvD exsCfg rdParts rdW ([] : Code).length e Rt Rt ra (fun _ _ => True) t (rdI M e ra t)
    (rdJb Rt t)

/-- **The contract at depth `n`**: from every entry with `x0 = n`, a reservation of at least
`48 n + 16` bytes, any rest `Rt` and any return address out of the frame code, the function's
raw-run guarantee to its first return (`functionP_correct_dyn`'s conclusion), never at a trap,
with `FnSegInvD` and `ActInvD` at every state. -/
def RdContract [PACFunction] (n : Nat) : Prop :=
  ∀ e, 48 * n + 16 ≤ e → ∀ (Rt : Mem 64 → Prop) (ra : Int64) (t : MachineData),
    t.regs.X0 = n.toUInt64 → 32 + e ≤ t.regs.SP.toBitVec.toNat →
    AAPCS64.Call (stackNeed exsCfg.cfg e t) Rt ra t → ¬FrameCode ra →
    Guarantee machine M.resolver rdX (Returned ra t.regs.SP.toBitVec)
      (fun u => (rdSeg M e Rt ra t u ∧ ¬(rdTrapped u ∧ ¬Returned ra t.regs.SP.toBitVec u)) ∧
        ActInvD Rt ra t u)
      (fun st => Returned ra t.regs.SP.toBitVec st ∧ SpAligned st.data ∧
        AAPCS64.Ret (stackNeed exsCfg.cfg e t) Rt ra t st.data)
      ⟨t, addr 0⟩

/-- **The body premise at depth `n`** (`FunctionContractPD`'s), under `RdContract`'s premises. -/
def RdBodyOK [PACFunction] (n : Nat) : Prop :=
  ∀ e, 48 * n + 16 ≤ e → ∀ (Rt : Mem 64 → Prop) (ra : Int64) (t : MachineData),
    t.regs.X0 = n.toUInt64 → 32 + e ≤ t.regs.SP.toBitVec.toNat →
    AAPCS64.Call (stackNeed exsCfg.cfg e t) Rt ra t → ¬FrameCode ra →
    ∀ s, FrameInv exsCfg.cfg e Rt ra t s → SameArgs t s → EnterKeeps t s →
      Guarantee machine M.resolver rdX (rdBodyStop ra t)
        (fun u => SpAligned u.data ∧ rdI M e ra t u ∧ rdJb Rt t s u)
        (fun st => (rdAtExit t st ∧ (∃ L Out gh, FrameInvD exsCfg.cfg e L Out Rt ra gh t st.data) ∧
            True) ∨
          ∃ i, DynTrapAt exsCfg rdParts i ∧
            st.pc = addr (([] : Code).length + (enter exsCfg).prog.length + i) ∧ False)
        ⟨s, addr (([] : Code).length + (enter exsCfg).prog.length)⟩

end Contract

/-! ## The activation's invariant -/

theorem rd_stackNeed (e : Nat) (t : MachineData) : stackNeed exsCfg.cfg e t = 32 + e := rfl
theorem rd_enterSteps : enterSteps exsCfg = 4 := by decide
theorem rd_proPc : ∀ k < 4, proPc exsCfg k = k := by decide
theorem rd_proFp : ∀ k < 4, 2 ≤ k →
    ((geometry exsCfg.cfg).proGhost k).fp = some (.depth 16) := by decide
theorem rd_dynFp (E : BitVec 64) : dynFp exsCfg.cfg E = below E 16 := rfl

/-- `F` kept in memory that holds `F` beside the rest. -/
theorem keepsF_of {X Y F : Mem 64 → Prop} {u : MachineState} (h : u.data.dmem =⋆ X ⋆ (Y ⋆ F)) :
    KeepsF F u := by
  rw [← sep_assoc] at h
  exact sep_mono (fun _ _ => trivial) (fun _ h => h) h

/-- **The activation's invariant at every state**, from `FnSegInvD`: the prologue's states are
in the frame code, keep the rest, and have the caller's `x29` only at indices 0 and 1, outside
the body-row code; the body's states have `Jb`; the epilogue's keep the exit's memory, are at
the exit (in `FrameInvD`) or in the frame code, or are the return. -/
theorem rd_actInv [PACFunction] (M : LinkModel) {e : Nat} {Rt : Mem 64 → Prop} {ra : Int64}
    {t : MachineData} (hroom : 32 + e ≤ t.regs.SP.toBitVec.toNat)
    {u : MachineState} (h : rdSeg M e Rt ra t u) : ActInvD Rt ra t u := by
  have hneed : stackNeed exsCfg.cfg e t ≤ t.regs.SP.toBitVec.toNat := by
    rw [rd_stackNeed]; exact hroom
  rcases h with ⟨-, ⟨hs0, -⟩ | ⟨k, hk, hpc, hat⟩⟩ | ⟨s, -, -, -, -, -, hJ⟩ |
    ⟨j, hj, s, ⟨L, Out, gh, hs⟩, -, -, -, hm, hepi⟩
  · exact absurd hs0 (by decide)
  · -- The prologue.
    change ProAt exsCfg e Rt ra t k u.data at hat
    rw [rd_enterSteps] at hk
    have hpc' : u.pc = addr k := by
      rw [hpc, rd_proPc k hk, addrW, List.length_nil, rd_signLen, Nat.zero_add]
    refine ⟨sep_mono (fun _ _ => trivial) (fun _ h => h) (hat.reserve hneed),
      .inr ⟨k, by omega, .inl hk, hpc'⟩, fun hlt hin => ?_⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | h2
    · exact absurd (hpc' ▸ hin) (rd_notIn (by simp))
    · exact absurd (hpc' ▸ hin) (rd_notIn (by simp))
    · have h29 := hat.2.2.2.2.2.2.1
      rw [rd_proFp k hk h2] at h29
      simp only [Option.elim, SpAt.value] at h29
      rw [h29, rd_dynFp] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
  · -- The body.
    obtain ⟨hk, hsp, hx⟩ := hJ
    exact ⟨hk, hsp, fun hlt hin => absurd hin (hx hlt)⟩
  · -- The epilogue.
    rw [rd_exits, List.mem_singleton] at hj
    subst hj
    have hkeep : KeepsF Rt u := by
      show u.data.dmem =⋆ _ ⋆ _
      rw [hm]; exact hs.frameMem.2
    rcases hepi with ⟨n, hn, hpc, h0⟩ | hr
    · have hpc' : u.pc = addr (40 + n) := by
        rw [hpc, addrW, List.length_nil, rd_headLen]
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · obtain rfl := h0 rfl
        have hB := bodySp_lt (cfg := exsCfg.cfg) (E := t.regs.SP.toBitVec) (by decide)
          (by simp only [geometry_N]; have : exsCfg.cfg.N = 32 := rfl; omega)
        refine ⟨hkeep, .inl ?_, fun hlt _ => ?_⟩
        · have := hs.inReserve.2
          omega
        · rw [hs.x29_dynFp] at hlt
          exact absurd hlt (Nat.lt_irrefl _)
      · have hk : 40 + n ∈ [0, 1, 41, 42] := by
          rw [rd_epiRet] at hn
          rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl <;> simp
        exact ⟨hkeep, .inr ⟨40 + n, by rw [rd_epiRet] at hn; omega, .inr (by omega), hpc'⟩,
          fun _ hin => absurd (hpc' ▸ hin) (rd_notIn hk)⟩
    · exact ⟨hkeep, .inl (by rw [hr.2]; exact Nat.le_refl _), fun _ _ => hr⟩

/-! ## The function's contract from its body's -/

theorem rd_valid : ∀ j < 43, 0 < j → addr 0 ≠ addr j := by decide +kernel

/-- **The contract at depth `n` from the body premise** (`functionP_correct_dyn`): the return
address is out of the frame code, so the activation returns once (`ReturnsOnceD.of_frame`); its
postcondition is the return, so it never stops at a trap (`Guarantee.narrowStop`); and
`ActInvD` at every state, from `FnSegInvD` (`rd_actInv`). -/
theorem rd_of_body [PACFunction] (M : LinkModel) (n : Nat)
    (hbody : RdBodyOK M n) : RdContract M n := by
  intro e he Rt ra t hx0 hroom hcall hra
  have hroom' : (geometry exsCfg.cfg).N + exsCfg.cfg.realignMax + e ≤
      t.regs.SP.toBitVec.toNat := hroom
  have hro := ReturnsOnceD.of_frame exsCfg rdParts (before := []) (after := []) M.resolver e Rt
    ra t hroom' hcall (rd_linked rdOff) (by decide)
    (fun k hk he => by
      rw [rd_headLen] at hk
      exact hra ⟨k, by omega, .inl hk, by rw [he, addrW, List.length_nil, Nat.zero_add]⟩)
    (fun j hj k hk0 hk => by
      rw [rd_exits, List.mem_singleton] at hj
      subst hj
      rw [rd_epiRet] at hk
      intro he
      refine hra ⟨40 + k, by omega, .inr (by omega), ?_⟩
      rw [he, addrW, List.length_nil, rd_headLen])
  have hlr : exsCfg.cfg.lr t.pauth ra t.regs.SP.toBitVec = ra := Pac.lr_noPac rfl _ _ _
  have hhl : headLen exsCfg = (enter exsCfg).prog.length := rfl
  have hfn := functionP_correct_dyn exsCfg rdParts [] (rdFl rdOff) [] M.resolver e Rt Rt ra
    (fun _ _ => True) (fun _ _ _ => False) {} t rdName (· = addr 0) (rdJb Rt t)
  simp only [hlr, hhl] at hfn
  have h := hfn exs_dynamic rfl rd_function (rd_linked rdOff)
    (fun pc hpc j hj0 hj => by
      subst hpc
      rw [addrW, List.length_nil, Nat.zero_add]
      exact rd_valid j hj hj0)
    (by decide) (fun _ _ _ _ h => h) hroom' (fun h => absurd h (by decide)) hro
    (fun s hs ha hk _ => by
      rw [rdW_exe]
      exact (hbody e he Rt ra t hx0 hroom hcall hra s hs ha hk).weaken (fun _ h => h)
        fun _ _ h => h.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, fun h => absurd h (by decide)⟩) id)
    hcall
  rw [rdW_exe] at h
  have h' := Guarantee.narrowStop (M := machine) (S := Returned ra t.regs.SP.toBitVec)
    (S' := rdTrapped) h ?_
  rotate_left
  · rintro st - (h | ⟨_, _, _, h⟩)
    · exact h.1
    · exact h.elim
  refine h'.weaken (fun u hu => ⟨hu, rd_actInv M hroom hu.1⟩) ?_
  rintro st - (h | ⟨_, _, _, h⟩)
  · exact ⟨h.1, h.2.1, h.2.2.1⟩
  · exact h.elim

/-! ## The recursive callee -/

theorem rdSeg_aligned [PACFunction] {M : LinkModel} {e : Nat} {Rt : Mem 64 → Prop} {ra : Int64}
    {t : MachineData} {u : MachineState} (h : rdSeg M e Rt ra t u) : SpAligned u.data := by
  rcases h with ⟨⟨h, -⟩, -⟩ | ⟨_, -, -, -, h, -⟩ | ⟨_, -, _, -, -, -, h, -⟩ <;> exact h

/-- The return address `addr 34` is out of the frame code. -/
theorem rd_notFrame34 : ¬FrameCode (addr 34) := by
  rintro ⟨k, hk, hk', he⟩
  have : ∀ k < 43, (k < 4 ∨ 41 ≤ k) → addr 34 ≠ addr k := by decide +kernel
  exact this k hk hk' he

/-- **The caller's unwind cells and rest**, from memory with the caller's frame's parts, its
locals, blocks and outgoing area, and its rest beside the rest. -/
theorem rd_cells {ra : Int64} {t : MachineData} {A B C Rt : Mem 64 → Prop} {u : MachineState}
    (h : KeepsF (FrameParts exsCfg.cfg ra t ⋆ A ⋆ B ⋆ C ⋆ Rt) u) :
    UnwindCells exsCfg.cfg ra t u.data ∧ KeepsF Rt u := by
  refine ⟨?_, keepsF_of h⟩
  unfold KeepsF at h
  rw [sep_comm (fun _ => True)] at h
  have h1 := sep_true_left (sep_true_left (sep_true_left (sep_true_left h)))
  unfold FrameParts at h1
  have h2 := sep_true_left h1
  rw [sep_assoc ((geometry exsCfg.cfg).GpArea t)] at h2
  exact sep_true_right (sep_true_left h2)

theorem rd_dynFp_toNat {E : BitVec 64} (h : 16 ≤ E.toNat) :
    (dynFp exsCfg.cfg E).toNat = E.toNat - 16 := by
  rw [rd_dynFp, below_toNat h]

/-- **The recursive call's callee**, from the contract at depth `n`: from the entry the call
reaches (`Called`: every register but `x16`, `x17` and `x30` kept, memory too), with the
callee's `AAPCS64.Call` (no stack arguments), the run to the return to `addr 34` at the call site's
`C` keeps the
caller's unwind cells and `Jb`, stays out of the caller's own states by `x29`, and before it
returns is not the caller's stop. The callee's `x29` is above its own frame pointer only at the
caller's, and there it is the return, so it is out of the body-row code (`ActInvD`); its `sp` is
above `C` only in the frame code, so it is not the caller's return; and it never traps. -/
theorem rd_callee [PACFunction] (M : LinkModel) {n : Nat} (hIH : RdContract M n) {e : Nat}
    (he : 48 * (n + 1) + 16 ≤ e) {Rt : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : 32 + e ≤ t.regs.SP.toBitVec.toNat) (hra : ¬FrameCode ra) {s0 s : MachineData}
    {C : BitVec 64} (hsC : s.regs.SP.toBitVec = C) (hC : C.toNat + 48 = t.regs.SP.toBitVec.toNat)
    (hx0 : s.regs.X0 = n.toUInt64)
    (hx29 : s.regs.X29.toBitVec = dynFp exsCfg.cfg t.regs.SP.toBitVec)
    {Rc : Mem 64 → Prop}
    (hRc : ∀ u, KeepsF Rc u → UnwindCells exsCfg.cfg ra t u.data ∧ KeepsF Rt u)
    {en : MachineState} (hc : Called (addr 0) (addr 34) s en)
    (hargs : AAPCS64.Call (e - 16)
      (Eq (([] : List UInt8).At en.data.regs.SP.toBitVec) ⋆ Rc) (addr 34) en.data) :
    Guarantee machine M.resolver rdX (Returned (addr 34) C)
      (fun u => ((UnwindCells exsCfg.cfg ra t u.data ∧ rdJb Rt t s0 u) ∧
          StaysOutD (dynFp exsCfg.cfg t.regs.SP.toBitVec) (fun u => rdIn u.pc) (addr 34) C u ∧
          SpAligned u.data) ∧
        (¬Returned (addr 34) C u → ¬rdBodyStop ra t u))
      (fun st => Returned (addr 34) C st ∧ SpAligned st.data ∧
        AAPCS64.Ret (e - 16) (Owned ([] : List UInt8).length en.data.regs.SP.toBitVec ⋆ Rc)
          (addr 34) en.data st.data ∧ True) en := by
  obtain ⟨md, pc⟩ := en
  obtain ⟨hpc, -, -, hkp⟩ := hc
  simp only at hpc hargs
  subst hpc
  have hmdC : md.regs.SP.toBitVec = C := by rw [hkp.sp]; exact hsC
  have hx0' : md.regs.X0 = n.toUInt64 := (hkp.xreg (r := .X0) (by simp)).trans hx0
  have h29' : md.regs.X29 = s.regs.X29 := hkp.xreg (r := .X29) (by simp)
  have hFC := rd_dynFp_toNat (E := C) (by omega)
  have hFE := rd_dynFp_toNat (E := t.regs.SP.toBitVec) (by omega)
  have hcallE : AAPCS64.Call (stackNeed exsCfg.cfg (e - 48) md) Rc (addr 34) md := by
    rw [rd_stackNeed, show 32 + (e - 48) = e - 16 by omega]
    have h := hargs
    rw [show (Eq (([] : List UInt8).At md.regs.SP.toBitVec) : Mem 64 → Prop) = emp from
      args_nil _, emp_sep] at h
    exact h
  have hG := hIH (e - 48) (by omega) Rc (addr 34) md hx0' (by rw [hmdC]; omega) hcallE
    rd_notFrame34
  rw [hmdC] at hG
  have hG' := hG.withPost
  refine hG'.weaken ?_ ?_
  · rintro u ⟨⟨⟨hseg, hnt⟩, hk, hsp, hfp⟩, hpost⟩
    rw [hmdC] at hsp hfp
    obtain ⟨hcells, hkR⟩ := hRc u hk
    refine ⟨⟨⟨hcells, hkR, ?_, fun hlt hin => ?_⟩, fun h29 hin => ?_, rdSeg_aligned hseg⟩,
      fun hnr hst => ?_⟩
    · rcases hsp with h | h
      · exact .inl (by omega)
      · exact .inr h
    · obtain ⟨-, -, -, hsv, -⟩ := hpost (hfp (by omega) hin)
      have : u.data.regs.X29.toBitVec = dynFp exsCfg.cfg t.regs.SP.toBitVec := by
        rw [hsv.2.2.2.2.2.2.2.2.2.2, h29']; exact hx29
      rw [this] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
    · exact hfp (by rw [h29]; omega) hin
    · -- Before its return, the callee is not the caller's stop.
      rcases hst with ⟨⟨j, hj, hpc⟩, h29⟩ | ⟨hpc, hspE⟩ | ⟨i, hi, hpc⟩
      · rw [rd_exits, List.mem_singleton] at hj
        subst hj
        refine hnr (hfp (by rw [h29, hFC, hFE]; omega) ?_)
        rw [rdIn_iff, hpc]
        exact ⟨40, by simp, rfl⟩
      · rcases hsp with h | h
        · rw [hspE] at h; omega
        · exact hra (hpc ▸ h)
      · exact hnt ⟨⟨i, hi, hpc⟩, hnr⟩
  · rintro u - ⟨hr, hsa, hRet⟩
    refine ⟨hr, hsa, ?_, trivial⟩
    rw [rd_stackNeed, show 32 + (e - 48) = e - 16 by omega] at hRet
    simp only [List.length_nil, Owned.zero, emp_sep]
    exact hRet

/-- **The recursive call's callee, as the call rule asks** (`CalleeAtD`): `rd_callee`, its stop
widened to the caller's. -/
theorem rd_calleeAt [PACFunction] (M : LinkModel) {n : Nat} (hIH : RdContract M n) {e : Nat}
    (he : 48 * (n + 1) + 16 ≤ e) {Rt : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : 32 + e ≤ t.regs.SP.toBitVec.toNat) (hra : ¬FrameCode ra) {s0 s : MachineData}
    {C : BitVec 64} (hsC : s.regs.SP.toBitVec = C) (hC : C.toNat + 48 = t.regs.SP.toBitVec.toNat)
    (hx0 : s.regs.X0 = n.toUInt64)
    (hx29 : s.regs.X29.toBitVec = dynFp exsCfg.cfg t.regs.SP.toBitVec)
    {Rc : Mem 64 → Prop}
    (hRc : ∀ u, KeepsF Rc u → UnwindCells exsCfg.cfg ra t u.data ∧ KeepsF Rt u)
    {en : MachineState} (hc : Called (addr 0) (addr 34) s en) :
    CalleeAtD M.resolver rdX (addr 34) C (dynFp exsCfg.cfg t.regs.SP.toBitVec) (e - 16) [] Rc Rc
      (rdBodyStop ra t) (fun u => UnwindCells exsCfg.cfg ra t u.data ∧ rdJb Rt t s0 u)
      (fun u => rdIn u.pc) (fun _ _ => True) en := fun hargs => by
  have h := rd_callee M hIH he hroom hra (s0 := s0) hsC hC hx0 hx29 hRc hc hargs
  exact (h.stopOr fun tr u hr hnr => (h.safe.inv tr u hr).2 hnr).weaken (fun _ h => h.1)
    fun _ _ h => h

/-! ## The guard and the call site -/

theorem rd_get30 : (rdUnit rdOff)[30]? = some (.instr ⟨.W64, .CBZ (.low (.reg .X0) .W64)
    (.label ".Lrel")⟩) := rfl

/-- `cbz x0` taken: to the label `.Lrel`, `addr 34`. -/
theorem rd_cbz_taken [PACFunction] (Rs : SymbolResolver) (s : MachineData) (h : s.regs.X0 = 0) :
    @step1 _ Rs (rdUnit rdOff).toExecutable ⟨s, addr 30⟩
      (· = ⟨s, addr 34⟩) := by
  rw [Step.step1_at Rs rd_get30, Interp.cbz]
  have h0 : s.regs.getRegOrZr (.low (.reg .X0) .W64) = 0 := by
    simp only [getRegOrZr_low_reg, RegWidth.bits, BitVec.setWidth_eq]
    show s.regs.X0.toBitVec = 0
    rw [h]; rfl
  simp only [h0, ite_true, Kraken.Effects.All]
  congr 1
  simp only [ConstExpr.evalBranchTarget, ConstExpr.interp!]
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (p := rdUnit rdOff) (k := 33)
    (by decide +kernel))]
  decide +kernel

/-- `cbz x0` not taken. -/
theorem rd_cbz_not [PACFunction] (Rs : SymbolResolver) (s : MachineData) (h : s.regs.X0 ≠ 0) :
    StepTo Rs (rdUnit rdOff) 30 s s := by
  show step1 _ _ _
  rw [Step.step1_at Rs rd_get30, Interp.cbz]
  have h0 : s.regs.getRegOrZr (.low (.reg .X0) .W64) ≠ 0 := by
    simp only [getRegOrZr_low_reg, RegWidth.bits, BitVec.setWidth_eq]
    intro h'
    exact h (UInt64.toBitVec_inj.mp h')
  simp only [h0, ite_false, Kraken.Effects.All]

/-- `sub x0, x0, #1`. -/
theorem rd_sub [PACFunction] (Rs : SymbolResolver) (s : MachineData) {n : Nat}
    (h : s.regs.X0 = (n + 1).toUInt64) :
    StepTo Rs (rdUnit rdOff) 31 s { s with regs := s.regs.setXReg .X0 n.toUInt64.toBitVec } := by
  have := subImm_step (R := Rs) (p := rdUnit rdOff) (k := 31) (s := s) (d := xs .X0)
    (src := xs .X0) (n := 1) (hi := false) (by decide) rfl
  simp only [xs, setRegOrSp_low_reg, getRegOrSp_low_reg, RegWidth.bits, BitVec.setWidth_eq,
    Bool.false_eq_true, ite_false] at this
  have hv : (s.regs.getXReg .X0).toBitVec - BitVec.ofNat 64 1 = n.toUInt64.toBitVec := by
    show s.regs.X0.toBitVec - _ = _
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.toUInt64]
    omega
  rw [hv] at this
  exact this

/-- The call site's link: the `CALL26` at `0x406C` against `rd_fn`, with `ld`'s target the
entry `0x4000` (no veneer), for every model. -/
abbrev rdNull : Kraken.Label → Bool := fun _ => false
abbrev rdT : Kraken.Label → Int → Int → Option Int := fun _ _ _ => some 0x4000

theorem rd_site (M : LinkModel) : M.Call26At rdNull rdT (addr 32) rdName rdOff := by
  rw [rd_addr32]
  refine ⟨0x4000, ?_, by decide, by decide⟩
  simp [LinkModel.relocSym, Encode.RelocKind.veneered, Encode.RelocKind.targetClass]

/-- `FrameInvD` survives a write of `x0`. -/
theorem FrameInvD.setX0 {cfg : FrameConfig} {e : Nat} {L Out R : Mem 64 → Prop} {ra : Int64}
    {gh : DynGhost} {t s : MachineData} (h : FrameInvD cfg e L Out R ra gh t s) (v : BitVec 64) :
    FrameInvD cfg e L Out R ra gh t { s with regs := s.regs.setXReg .X0 v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hm⟩ := h
  refine ⟨h1, h2, h3, by rw [SP_setXReg' _ _ _]; exact h4, h5, h6, h7, fun f hf => ?_,
    fun r hr => ?_, hm⟩
  · show ((s.regs.setXReg .X0 v).getXReg .X29).toBitVec = _
    rw [getXReg_setXReg_ne _ _ (by intro h; cases h)]
    exact h8 f hf
  · rw [getXReg_setXReg_ne _ _ (by cases r <;> intro h <;> cases h)]
    exact h9 r hr

/-! ## The body's frame -/

/-- The body's invariant, from the body start `s`: aligned, `BodyInvPD` and `Jb`. -/
abbrev rdBI [PACFunction] (M : LinkModel) (e : Nat) (Rt : Mem 64 → Prop) (ra : Int64)
    (t s : MachineData) (u : MachineState) : Prop :=
  SpAligned u.data ∧ rdI M e ra t u ∧ rdJb Rt t s u

theorem rd_bodySp_lt {t : MachineData} (h : 32 ≤ t.regs.SP.toBitVec.toNat) :
    ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec).toNat < t.regs.SP.toBitVec.toNat :=
  bodySp_lt (by decide) (by simp only [geometry_N]; exact h)

/-- **The body's invariant and stop meet `BodyFrame`**: at a state of a part, `BodyInvPD` from the
unwind cells (`bodyInvPD_of_cells`), and `Jb` from the rest kept, `sp` within the reservation
and `x29` the frame pointer; a stop within the reservation is the exit or a trap (the return has
`sp` above it). -/
theorem rd_frame [PACFunction] (M : LinkModel) {e : Nat} {Rt : Mem 64 → Prop} {ra : Int64}
    {t : MachineData} (s : MachineData) (hroom : 32 + e ≤ t.regs.SP.toBitVec.toNat) :
    BodyFrame exsCfg rdParts [] (rdFl rdOff) [] M.resolver e Rt ra t (rdBI M e Rt ra t s)
      (rdBodyStop ra t) where
  inv u hu hx29 ha hr hc hb := by
    have hB := rd_bodySp_lt (t := t) (by omega)
    refine ⟨ha, bodyInvPD_of_cells exs_dynamic hu.1 hr ?_ ?_, hu.2, .inl (by have := hr.2; omega),
      fun hlt => absurd (hx29 ▸ hlt) (Nat.lt_irrefl _)⟩
    · show ¬CallAt (rdUnit rdOff).toExecutable u
      rw [← rdW_exe]; exact hc
    · show ¬BrAt (rdUnit rdOff).toExecutable u
      rw [← rdW_exe]; exact hb
  stop u hr h := by
    rcases h with ⟨⟨j, hj, hpc⟩, -⟩ | ⟨-, hsp⟩ | ⟨i, hi, hpc⟩
    · exact ⟨j, .inl hj, by rw [hpc, addrW]; rfl⟩
    · have hB := rd_bodySp_lt (t := t) (by omega)
      have := hr.2
      rw [hsp] at this
      omega
    · exact ⟨i, .inr hi, by rw [hpc, addrW]; rfl⟩

/-- **Not the body's stop**: below the entry's `sp`, away from the exit and the traps. -/
theorem rd_notStop {ra : Int64} {t : MachineData} {u : MachineState}
    (hsp : u.data.regs.SP.toBitVec.toNat < t.regs.SP.toBitVec.toNat)
    (hpc : u.pc ≠ addr 13 ∧ u.pc ≠ addr 37 ∧ u.pc ≠ addr 40) : ¬rdBodyStop ra t u := by
  rintro (⟨⟨j, hj, hpc'⟩, -⟩ | ⟨-, hsp'⟩ | ⟨i, hi, hpc'⟩)
  · rw [rd_exits, List.mem_singleton] at hj
    subst hj
    exact hpc.2.2 hpc'
  · rw [hsp'] at hsp; omega
  · rcases rd_traps hi with rfl | rfl
    · exact hpc.1 hpc'
    · exact hpc.2.1 hpc'

/-! ## The body up to the guard -/

/-- The allocation's ghost: its block is the most recent, so `sp` is its target. -/
theorem dynSp_allocFrom {B C T : BitVec 64} {o : Nat} {Out : Mem 64 → Prop} {gh : DynGhost}
    (h : dynSp B gh.blocks = C) : dynSp B (gh.allocFrom C (dynNewBlock o C T Out)).blocks = T := by
  unfold DynGhost.allocFrom
  split
  · rename_i he
    exact h.trans he.symm
  · rfl

/-- **The guard's state** (`addr 30`), after `mark 0` and the allocation of 16 bytes, from the
body start `s`: in `FrameInvD` with the outgoing area at `C` owned, `s`'s `sp` the live mark in
slot 0, `C = E − 48` (the block's 16 bytes below the body's `B = E − 32`), and `x0` as at `s`. -/
abbrev RdF (e : Nat) (Rt : Mem 64 → Prop) (ra : Int64) (t s : MachineData) (st : MachineState) :
    Prop :=
  let B := (geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec
  st.pc = addr 30 ∧ ∃ (gh : DynGhost) (L : Mem 64 → Prop),
    FrameInvD exsCfg.cfg e L (Owned (geometry exsCfg.cfg).out (dynSp B gh.blocks)) Rt ra gh t
      st.data ∧ gh.marks[0]? = some (0, s.regs.SP) ∧ (dynSp B gh.blocks).toNat + 48 =
        t.regs.SP.toBitVec.toNat ∧ st.data.regs.X0 = s.regs.X0

/-- **The body up to the guard**: `mark 0` (`body_mark`), then the allocation of 16 bytes
(`body_dynAlloc`), which does not trap, with `I` at each state, to the guard's state (`RdF`). -/
theorem rd_pre [PACFunction] (M : LinkModel) {e : Nat} {Rt : Mem 64 → Prop} {ra : Int64}
    {t : MachineData} {I stop : MachineState → Prop}
    (hB : BodyFrame exsCfg rdParts [] (rdFl rdOff) [] M.resolver e Rt ra t I stop) (he : 16 ≤ e)
    {s : MachineData} (hinv : FrameInv exsCfg.cfg e Rt ra t s) :
    Always I (gstepUntil (alignedMachine M.resolver) SpAligned rdX stop)
      (RdF e Rt ra t s) ⟨s, addr 4⟩ := by
  have hD0 := FrameInv.toD exs_dynamic hinv
  have hroom := hD0.2.2.1
  have hN0 : exsCfg.cfg.N ≤ t.regs.SP.toBitVec.toNat := by
    simp only [geometry_N] at hroom; omega
  obtain ⟨hBv, -, -⟩ := dyn_geometry exs_dynamic hN0
  have hNv : exsCfg.cfg.N = 32 := rfl
  have hBa := hD0.bodySp_aligned
  have hpad : exsCfg.cfg.outPad = 0 := rfl
  have hreal : exsCfg.cfg.realignMax = 0 := rfl
  simp only [geometry_N, hNv, hreal] at hroom
  rw [hNv] at hBv
  -- The locals: the mark slot's 8 bytes and the other 8.
  have hA : (geometry exsCfg.cfg).markAddr t.regs.SP.toBitVec 0 =
      (geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec + .ofNat 64 0 := by
    simp only [Geometry.markAddr, Geometry.bodyAddr]
    rw [show (geometry exsCfg.cfg).bodyBase = 0 from rfl,
      show (geometry exsCfg.cfg).slotOff 0 = 0 from rfl]
    simp
  have hD := hD0.mono_locals (L' := Owned 8 ((geometry exsCfg.cfg).markAddr
      t.regs.SP.toBitVec 0) ⋆ Owned 8 ((geometry exsCfg.cfg).markAddr t.regs.SP.toBitVec 0 +
        .ofNat 64 8)) fun m hm => by
    rw [hA, ← Owned.split 8 8 _ (by decide)]
    exact hm
  have hW : Always I (gstepUntil (alignedMachine M.resolver) SpAligned
      rdW.toExecutable stop) (RdF e Rt ra t s)
      ⟨s, rdW.toExecutable.addrOf (([] : Code).length + headLen exsCfg +
        (bodyProg exsCfg []).length)⟩ := by
    refine body_mark (pre := []) hB (rd_linked rdOff) rfl exs_mark hD fun s1 hF1 hag1 _ => ?_
    rw [show ([] : Code).length + headLen exsCfg + (bodyProg exsCfg []).length +
      exsMark.prog.length = ([] : Code).length + headLen exsCfg +
        (bodyProg exsCfg [.mark 0 exsMark]).length from rfl]
    refine body_dynAlloc (pre := [.mark 0 exsMark]) hB (rd_linked rdOff) rfl exs_a1
      (.ofNat 64 16) hF1 rfl ?_ (by rw [hpad]; exact Nat.zero_le _) ?_ fun s2 hF2 hoc2 _ => ?_
    · show 16 ≤ ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec).toNat
      omega
    · show _ ≤ (dynTarget ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec) _ _ _).toNat
      rw [dynTarget_toNat _ _ _ _ (by rw [hpad]; exact Nat.zero_le _),
        dynBlock_toNat _ _ (by decide), hpad, BitVec.toNat_sub]
      simp only [alignDown, BitVec.toNat_ofNat, show (2 : Nat) ^ max 4 4 = 16 from rfl]
      generalize ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec).toNat = b at *
      omega
    rw [show ([] : Code).length + headLen exsCfg +
      (bodyProg exsCfg [.mark 0 exsMark]).length + exsA1.prog.length = 30 from rfl]
    have hT := dynSp_allocFrom (B := (geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec)
      (gh := ({} : DynGhost).mark 0 s.regs.SP)
      (T := dynTarget ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec) (.ofNat 64 16) (max 4 4)
        exsCfg.cfg.outPad)
      (o := (geometry exsCfg.cfg).out)
      (Out := Owned (geometry exsCfg.cfg).out ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec))
      rfl
    have hi : rdW[30]? = some (.instr ⟨.W64, .CBZ (.low (.reg .X0) .W64) (.label ".Lrel")⟩) := rfl
    refine .done _ ⟨hB.inv _ hF2.frameMem hF2.x29_dynFp hF2.sp_aligned hF2.inReserve
      (not_callAt_of_instr hi rfl s2) (not_brAt_of_instr hi rfl s2), by rw [addrW], _, _,
      by rw [hT]; exact hF2, by simp [DynGhost.mark], ?_, ?_⟩
    · rw [hT, dynTarget_toNat _ _ _ _ (by rw [hpad]; exact Nat.zero_le _),
        dynBlock_toNat _ _ (by decide), hpad, BitVec.toNat_sub]
      simp only [alignDown, BitVec.toNat_ofNat, show (2 : Nat) ^ max 4 4 = 16 from rfl]
      generalize ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec).toNat = b at *
      omega
    · show s2.regs.getXReg .X0 = s.regs.getXReg .X0
      rw [hoc2.2.1 .X0 (by simp [(dynAlloc_ok exs_a1).2.1, dynClobbers]),
        hag1.1 .X0 (by simp [markClobbers])]
  rw [rdW_exe] at hW
  exact hW

/-! ## The release and the exit -/

/-- The body's final states (`FunctionContractPD`'s body postcondition, for this unit). -/
abbrev RdPost (e : Nat) (Rt : Mem 64 → Prop) (ra : Int64) (t : MachineData) (st : MachineState) :
    Prop :=
  (rdAtExit t st ∧ (∃ L Out gh, FrameInvD exsCfg.cfg e L Out Rt ra gh t st.data) ∧ True) ∨
    ∃ i, DynTrapAt exsCfg rdParts i ∧
      st.pc = addr (([] : Code).length + (enter exsCfg).prog.length + i) ∧ False

/-- **From `.Lrel` (`addr 34`) to the exit**: `release 0` to the live mark in slot 0
(`body_release`), then the exit (`body_exit`), with `I` at each state. -/
theorem rd_cont [PACFunction] (M : LinkModel) {e : Nat} {Rt : Mem 64 → Prop} {ra : Int64}
    {t : MachineData} {I stop : MachineState → Prop}
    (hB : BodyFrame exsCfg rdParts [] (rdFl rdOff) [] M.resolver e Rt ra t I stop)
    (hstop : ∀ st, rdAtExit t st → stop st) {u : MachineData} {L Out : Mem 64 → Prop}
    {gh : DynGhost} {v : UInt64} (hF : FrameInvD exsCfg.cfg e L Out Rt ra gh t u)
    (hm : gh.marks[0]? = some (0, v)) :
    Guarantee machine M.resolver rdX stop (fun st => SpAligned st.data ∧ I st) (RdPost e Rt ra t)
      ⟨u, addr 34⟩ := by
  have h36 : 36 ∈ exits exsCfg rdParts := by rw [rd_exits]; simp
  have hW : Always I (gstepUntil (alignedMachine M.resolver) SpAligned
      rdW.toExecutable stop)
      (fun st => rdAtExit t st ∧ (∃ L Out gh, FrameInvD exsCfg.cfg e L Out Rt ra gh t st.data) ∧
        SpAligned st.data)
      ⟨u, rdW.toExecutable.addrOf (([] : Code).length + headLen exsCfg +
        (bodyProg exsCfg [.mark 0 exsMark, .dynAlloc (.imm 16) .X9 ".La" 4 exsA1,
          .code rdCall]).length)⟩ := by
    refine body_release (post := []) hB (rd_linked rdOff) rfl exs_r1 hm hF fun u3 hF3 _ _ => ?_
    rw [show ([] : Code).length + headLen exsCfg + (bodyProg exsCfg
      [.mark 0 exsMark, .dynAlloc (.imm 16) .X9 ".La" 4 exsA1, .code rdCall]).length +
        exsR1.prog.length = ([] : Code).length + headLen exsCfg + 36 from rfl]
    exact body_exit hB exs_dynamic (rd_linked rdOff) h36 hF3.frameMem hF3.x29_dynFp
      hF3.sp_aligned hF3.inReserve
      ⟨⟨⟨36, h36, by rw [addrW]; rfl⟩, hF3.x29_dynFp⟩, ⟨_, _, _, hF3⟩, hF3.sp_aligned⟩
  rw [rdW_exe] at hW
  exact Always.toRaw hW fun st _ hq => ⟨hstop st hq.1, hq.2.2, .inl ⟨hq.1, hq.2.1, trivial⟩⟩

/-! ## The body at depth 0 -/

/-- The guard's state is not a stop. -/
theorem rd_notStop_guard {e : Nat} {Rt : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    {st : MachineState} (h : RdF e Rt ra t s st) {k : Nat} (hk : k = 30 ∨ k = 31 ∨ k = 32)
    (u : MachineData) (hu : u.regs.SP = st.data.regs.SP) :
    ¬rdBodyStop ra t ⟨u, addr k⟩ := by
  obtain ⟨-, gh, L, hF, -, hC, -⟩ := h
  refine rd_notStop ?_ ?_
  · show u.regs.SP.toBitVec.toNat < _
    rw [hu, hF.2.2.2.1]; omega
  · have : ∀ k ∈ [30, 31, 32], addr k ≠ addr 13 ∧ addr k ≠ addr 37 ∧ addr k ≠ addr 40 := by
      decide +kernel
    exact this k (by rcases hk with rfl | rfl | rfl <;> simp)

/-- **The body at depth 0**: to the guard, where `cbz` is taken, then the release and the exit. -/
theorem rd_body0 [PACFunction] (M : LinkModel) : RdBodyOK M 0 := by
  intro e he Rt ra t hx0 hroom _ _ s hs hsa _
  have hB := rd_frame M (Rt := Rt) (ra := ra) s hroom
  have hpre := rd_pre M hB (by omega) hs
  refine (Guarantee.always_then (M := machine) (J := fun _ st => rdBI M e Rt ra t s st)
    (Q := fun _ st => RdPost e Rt ra t st) gstepUntil_raw hpre fun m hI hFm => ?_).weaken
    (fun st h => h.elim id fun ⟨_, _, _, h⟩ => h) fun st _ ⟨_, _, _, h⟩ => h
  obtain ⟨md, pc⟩ := m
  have hF' := hFm
  obtain ⟨hpc, gh, L, hF, hmk, -, hx⟩ := hF'
  simp only at hpc hx
  subst hpc
  have hx0' : md.regs.X0 = 0 := hx.trans (hsa.1.trans hx0)
  have hc := rd_cont M hB (fun st h => .inl h) hF hmk
  have hch := Guarantee.chain_then (M := machine) (R := M.resolver) (e := rdX)
    (stop := rdBodyStop ra t) (n := 1)
    (c := fun i : Nat => if i = 0 then (⟨md, addr 30⟩ : MachineState) else ⟨md, addr 34⟩)
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact ⟨rd_notStop_guard hFm (.inl rfl) md rfl, rd_cbz_taken M.resolver md hx0'⟩) hc
  refine hch.weaken ?_ fun _ _ h => h
  rintro u (⟨i, hi, rfl⟩ | h)
  · obtain rfl : i = 0 := by omega
    exact hI
  · exact h.2

/-! ## The body at depth `n + 1`: the recursive call -/

theorem rd_bodySp_toNat {t : MachineData} (h : 32 ≤ t.regs.SP.toBitVec.toNat) :
    ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec).toNat = t.regs.SP.toBitVec.toNat - 32 :=
  (dyn_geometry exs_dynamic h).1

/-- The body's invariant at a state in `FrameInvD` with no call and no `br`. -/
theorem rd_BI_of [PACFunction] (M : LinkModel) {e : Nat} {Rt : Mem 64 → Prop} {ra : Int64}
    {t s : MachineData} {u : MachineState} {L Out : Mem 64 → Prop} {gh : DynGhost}
    (hF : FrameInvD exsCfg.cfg e L Out Rt ra gh t u.data)
    (hroom : 32 + e ≤ t.regs.SP.toBitVec.toNat) (hc : ¬CallAt rdX u)
    (hb : ¬BrAt rdX u) : rdBI M e Rt ra t s u := by
  have hB := rd_bodySp_lt (t := t) (by omega)
  have := hF.inReserve.2
  refine ⟨hF.sp_aligned, bodyInvPD_of_cells exs_dynamic hF.unwindCells hF.inReserve hc hb,
    hF.frameMem.2, .inl (by omega), fun hlt => ?_⟩
  rw [hF.x29_dynFp] at hlt
  exact absurd hlt (Nat.lt_irrefl _)

/-- **The body at depth `n + 1`**, from the contract at depth `n`: to the guard, where `cbz` falls
through and `sub` makes `x0 = n`; then the call rule at the `bl` (`body_callP`), whose callee is
the function at depth `n` (`rd_calleeAt`, and `rd_callee` for the `bl`'s valid entry), with the
block live across the call; then, from the return, the release and the exit (`rd_cont`). -/
theorem rd_bodyStep [PACFunction] (M : LinkModel)
    (hval : M.addrValue rdNull rdName = some (addr 0)) {n : Nat}
    (hIH : RdContract M n) : RdBodyOK M (n + 1) := by
  intro e he Rt ra t hx0 hroom _ hra s hs hsa _
  have hB := rd_frame M (Rt := Rt) (ra := ra) s hroom
  have hpre := rd_pre M hB (by omega) hs
  refine (Guarantee.always_then (M := machine) (J := fun _ st => rdBI M e Rt ra t s st)
    (Q := fun _ st => RdPost e Rt ra t st) gstepUntil_raw hpre fun m hI hFm => ?_).weaken
    (fun st h => h.elim id fun ⟨_, _, _, h⟩ => h) fun st _ ⟨_, _, _, h⟩ => h
  obtain ⟨md, pc⟩ := m
  have hF' := hFm
  obtain ⟨hpc, gh, L, hF, hmk, hC, hx⟩ := hF'
  simp only at hpc hx
  subst hpc
  have hF : FrameInvD exsCfg.cfg e L (Owned (geometry exsCfg.cfg).out
      (dynSp ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec) gh.blocks)) Rt ra gh t md := hF
  have hn : n + 1 < 2 ^ 64 := by have := t.regs.SP.toBitVec.isLt; omega
  have hsx : md.regs.X0 = (n + 1).toUInt64 := hx.trans (hsa.1.trans hx0)
  have hne : md.regs.X0 ≠ 0 := by
    rw [hsx]
    intro h
    have := congrArg UInt64.toNat h
    simp [Nat.toUInt64] at this
    omega
  let md' : MachineData := { md with regs := md.regs.setXReg .X0 n.toUInt64.toBitVec }
  have hF₁ : FrameInvD exsCfg.cfg e L (Owned (geometry exsCfg.cfg).out
      (dynSp ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec) gh.blocks)) Rt ra gh t md' :=
    FrameInvD.setX0 hF n.toUInt64.toBitVec
  have hx0₁ : md'.regs.X0 = n.toUInt64 := by
    show (md.regs.setXReg .X0 _).getXReg .X0 = _
    rw [getXReg_setXReg_self]
  have hCsp : md'.regs.SP.toBitVec =
      dynSp ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec) gh.blocks := hF₁.2.2.2.1
  have hBv := rd_bodySp_toNat (t := t) (by omega)
  have hBC : ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec).toNat -
      (dynSp ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec) gh.blocks).toNat = 16 := by
    omega
  have hx29 := hF₁.x29_dynFp
  have hBlt := rd_bodySp_lt (t := t) (by omega)
  -- The callee's rest: the caller's frame parts, locals, blocks, outgoing area and rest.
  have hout : (Args [] (dynSp ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec) gh.blocks) ⋆
      Owned (geometry exsCfg.cfg).out
        (dynSp ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec) gh.blocks) : Mem 64 → Prop) =
      Owned (geometry exsCfg.cfg).out
        (dynSp ((geometry exsCfg.cfg).bodySp t.regs.SP.toBitVec) gh.blocks) := by
    rw [args_nil, emp_sep]
  have hFa := hout ▸ hF₁
  -- The `bl` enters a valid callee: the function at depth `n`.
  have hEV : EntersValidCalleePD M.resolver rdX exsCfg.cfg (dynFp exsCfg.cfg t.regs.SP.toBitVec)
      (· = addr 0) (UnwindCells exsCfg.cfg ra t) (fun _ st => rdIn st.pc) ⟨md', addr 32⟩ := by
    refine EntersValidCalleePD.of_bl M.resolver (W := rdUnit rdOff) (k := 32) (off := rdOff) rfl
      hF₁.sp_aligned rd_off (by decide +kernel) ?_
    rw [show (rdUnit rdOff).toExecutable.addrOf (32 + 1) = addr 34 by decide +kernel, rd_off,
      hCsp]
    let en : MachineData := { md' with regs := md'.regs.setXReg .X30 (addr 34).toBitVec }
    have hkp : Keeps [.X16, .X17, .X30] md' en :=
      Keeps.setXReg [.X16, .X17, .X30] md' (r := .X30) (by simp) _
    have h30 : en.regs.getXReg .X30 = (addr 34).toUInt64 := by
      show (md'.regs.setXReg .X30 _).getXReg .X30 = _
      rw [getXReg_setXReg_self]; rfl
    have hc : Called (addr 0) (addr 34) md' ⟨en, addr 0⟩ := ⟨rfl, by decide +kernel, h30, hkp⟩
    have hargs := FrameInvD.callArgs hFa hkp h30
    dsimp only at hargs
    rw [hBC] at hargs
    refine (rd_callee M hIH he hroom hra (s0 := s) hCsp hC hx0₁ hx29 (fun u h => rd_cells h) hc
      hargs).weaken (fun _ h => ⟨h.1.1.1, h.1.2.1, h.1.2.2⟩) fun _ _ h =>
        ⟨h.1, h.2.1, h.2.2.1.2.1, fun h => absurd h (by decide)⟩
  -- The body's invariant at the `bl`.
  have hI32 : rdI M e ra t ⟨md', addr 32⟩ := by
    intro _ hfp
    refine ⟨⟨hF₁.unwindCells, fun hr => ?_, fun f hf => ?_⟩, hF₁.inReserve, fun _ => hEV,
      fun h => absurd h (not_brAt_of_instr (W := rdUnit rdOff) (k := 32) rfl rfl md')⟩
    · rw [geometry_record, exsCfg.cfg.dynamic_record exs_dynamic] at hr; cases hr
    · rw [dyn_fpToCfa exs_dynamic] at hf; cases hf; exact hfp
  have hK32 : rdJb Rt t s ⟨md', addr 32⟩ :=
    ⟨hF₁.frameMem.2, .inl (by
      show md'.regs.SP.toBitVec.toNat ≤ _
      have := hF₁.inReserve.2; omega), fun hlt => by
      rw [hx29] at hlt; exact absurd hlt (Nat.lt_irrefl _)⟩
  -- The call rule at the `bl`, then the release and the exit from the return.
  have hcp := body_callP (cfg := exsCfg.cfg) (sym := rdName) (skip := ".Lskip") (off := rdOff)
    (before := rdBefore) (rest := rdRest) (M := M) (null := rdNull) (a := addr 0) (T := rdT)
    (e := e) (L := L) (L' := L) (R := Rt) (R' := Rt) (ra := ra) (gh := gh) (bs' := gh.blocks)
    (t := t) (s := md') (Stop := rdBodyStop ra t) (Own := fun u => rdIn u.pc)
    (K := fun u => rdJb Rt t s u) (Mres := fun _ _ => True) (InBody := rdIn)
    (ValidEntry := (· = addr 0)) (OwnF := fun _ _ st => rdIn st.pc) (Targets := rdTargets)
    (Jk := fun _ u => SpAligned u.data ∧ rdBI M e Rt ra t s u)
    (Qk := fun _ st => RdPost e Rt ra t st)
  dsimp only at hcp
  rw [show (callUnit rdBefore .nonPic false rdName ".Lskip" rdOff rdRest).toExecutable.addrOf
      rdBefore.length + callBytes .nonPic false = addr 34 by decide +kernel,
    show (callUnit rdBefore .nonPic false rdName ".Lskip" rdOff rdRest).toExecutable.addrOf
      rdBefore.length = addr 32 from rfl, hBC] at hcp
  have hcall := hcp hF₁ rfl rd_a64 rfl hval (by decide +kernel) (by decide +kernel) (rd_site M)
    rd_off (fun _ h => h) hI32 hK32
    (rd_notStop_guard hFm (.inr (.inr rfl)) md' (SP_setXReg' _ _ _))
    (fun en hc => rd_calleeAt M hIH he hroom hra (s0 := s) hCsp hC hx0₁ hx29
      (fun u h => rd_cells h) hc)
    (fun en m _ hr _ hFm' _ _ => by
      obtain ⟨mdm, pcm⟩ := m
      obtain ⟨hpcm, -⟩ := hr
      simp only at hpcm
      subst hpcm
      exact rd_cont M hB (fun st h => .inl h) hFm' hmk)
  -- `cbz` falls through and `sub` makes `x0 = n`, to the `bl`.
  have hch := Guarantee.chain_then (M := machine) (R := M.resolver) (e := rdX)
    (stop := rdBodyStop ra t) (n := 2)
    (c := fun i : Nat => if i = 0 then (⟨md, addr 30⟩ : MachineState) else if i = 1 then
      ⟨md, addr 31⟩ else ⟨md', addr 32⟩)
    (fun i hi => by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨rd_notStop_guard hFm (.inl rfl) md rfl, rd_cbz_not M.resolver md hne⟩
      · exact ⟨rd_notStop_guard hFm (.inr (.inl rfl)) md rfl, rd_sub M.resolver md hsx⟩) hcall
  refine hch.weaken ?_ fun _ _ ⟨_, _, h⟩ => h
  rintro u (⟨i, hi, rfl⟩ | h | ⟨_, _, h⟩)
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hI
    · exact rd_BI_of M hF hroom (not_callAt_of_instr (W := rdUnit rdOff) (k := 31) rfl rfl md)
        (not_brAt_of_instr (W := rdUnit rdOff) (k := 31) rfl rfl md)
  · exact h
  · exact h.2

/-! ## The function, at every depth -/

/-- **The recursive function with a live block across its call is correct at every depth** `n`,
by induction on the call depth: under the link model's binding of `rd_fn` to its entry,
`RdContract n` holds. From every entry with `x0 = n`, a reservation of `48 n + 16` bytes at
least and a return address out of the frame code, every run returns to `ra` with `AAPCS64.Ret`,
never trapping, with `FnSegInvD` (so `BodyInvPD`: the unwind cells and the reservation in every
body-row state with the activation's `x29`, and each `bl` entering a valid callee) and
`ActInvD` at every state. The callee at depth `n` is the function itself, entered with its
caller's block live below the caller's body. -/
theorem rd_correct [PACFunction] (M : LinkModel)
    (hval : M.addrValue rdNull rdName = some (addr 0)) :
    ∀ n, RdContract M n
  | 0 => rd_of_body M 0 (rd_body0 M)
  | n + 1 => rd_of_body M (n + 1) (rd_bodyStep M hval (rd_correct M hval n))

/-! ## The caller's guard at the call (milestone 21, step 21.6) -/

section Guard

variable (M : LinkModel)

/-- The `bl` is the unit's only call: a call state is at `addr 32`. -/
theorem rd_callAt_pc {st : MachineState} (h : CallAt rdX st) : st.pc = addr 32 := by
  obtain ⟨c, hc, hcall⟩ := h
  obtain ⟨i, rfl, hi⟩ := Kraken.Program.mem_directivesAtAddress (rdUnit rdOff) hc
  have h32 : ∀ i : Fin (rdUnit rdOff).length, isCall (rdUnit rdOff)[i] = true → i.1 = 32 := by
    decide +kernel
  rw [← hi, h32 i hcall]

/-- **The body has the guard's code shape and its own positions are body-row code**, from its
emission (`function_guard`). -/
theorem rd_guardCode : GuardCode exsCfg rdName rdParts ∧ BodyRows exsCfg rdName rdParts :=
  have ⟨_, h⟩ := rd_function
  function_guard h (FrameConfig.checked_cfg _)

/-- The body premise at every depth. -/
theorem rd_bodyOK [PACFunction]
    (hval : M.addrValue rdNull rdName = some (addr 0)) : ∀ n, RdBodyOK M n
  | 0 => rd_body0 M
  | n + 1 => rd_bodyStep M hval (rd_correct M hval n)

/-- The call state is an own state. -/
theorem rd_ownCall {t : MachineData} {st : MachineState} (hc : CallAt rdX st)
    (hfp : st.data.regs.X29.toBitVec = dynFp exsCfg.cfg t.regs.SP.toBitVec) :
    OwnSt exsCfg rdParts rdW 0 (dynFp exsCfg.cfg t.regs.SP.toBitVec) st :=
  ⟨⟨28, by decide, by rw [rd_callAt_pc hc, rd_headLen, addrW]⟩, hfp⟩

/-- **The caller's guard at the body's call** (milestone 21, step 21.6), as an instance of the
generic `body_callerGuard`: along every raw prefix of the body's run at depth `n` (from its start
`s`, under `RdBodyOK`'s premises, to its exit, the activation's return or a trap), at every call
state of the activation (`CallAt`, with `x29` its frame pointer), `sp` is less than 1 KiB below
the lowest of the activation's own touches (`ReachO`: the recursive callee's excluded; from any
`lo` within the guard at the body's start). From the body premise (`rd_bodyOK`) and the
emission's check (`rd_guardCode`). -/
theorem rd_callerGuard [PACFunction] (hval : M.addrValue rdNull rdName = some (addr 0)) {n e : Nat}
    (he : 48 * n + 16 ≤ e) {Rt : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hx0 : t.regs.X0 = n.toUInt64) (hroom : 32 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed exsCfg.cfg e t) Rt ra t) (hra : ¬FrameCode ra)
    {s : MachineData} (hs : FrameInv exsCfg.cfg e Rt ra t s) (hsa : SameArgs t s)
    (hek : EnterKeeps t s) {lo : Nat} (hlo : CallerGuard lo (spN s)) {log olog : List Nat}
    {st : MachineState}
    (hr : ReachO machine M.resolver rdX (rdBodyStop ra t)
      (OwnSt exsCfg rdParts rdW 0 (dynFp exsCfg.cfg t.regs.SP.toBitVec)) ⟨s, addr 4⟩ log olog st)
    (hc : CallAt rdX st) (hfp : st.data.regs.X29.toBitVec = dynFp exsCfg.cfg t.regs.SP.toBitVec) :
    CallerGuard (lowest lo olog) (spN st.data) := by
  have hG := rd_bodyOK M hval n e he Rt ra t hx0 hroom hcall hra s hs hsa hek
  refine (body_callerGuard (before := []) (fl := rdFl rdOff) (after := []) (log := log) rfl
    rd_guardCode.2 rd_guardCode.1 (rd_linked rdOff) (Rs := M.resolver) (e := e) (ra := ra)
    (VE := (· = addr 0))
    (stop := rdBodyStop ra t) (inv := fun u => SpAligned u.data ∧ rdI M e ra t u ∧ rdJb Rt t s u)
    (post := RdPost e Rt ra t) ?_ (fun u h => ?_)
    (fun u h => .inl ?_) (hs.2.2.2.1 16 rfl) hlo ?_).2 (rd_ownCall hc hfp) ?_
  · rw [rdW_exe]; exact hG
  · delta dynTargets; rw [rdW_exe]; exact h.2.1
  · rw [rdW_exe] at h; exact h
  · rw [rdW_exe]; exact hr
  · rw [rdW_exe]; exact hc

/-- **The guard at the call, from the function's entry**, as an instance of the generic
`fn_callerGuard`, from the function's emission (`rd_function`): the prologue's touches (from
`E`) bound `sp` at the body's start (`callerGuard_static`), then `body_callerGuard`. At every
call state of the activation, an address the activation itself touched (in the prologue, or at
one of its own states: not the recursive callee's) is at most 1 KiB above `sp`. -/
theorem rd_callerGuard_entry [PACFunction] (hval : M.addrValue rdNull rdName = some (addr 0))
    {n e : Nat} (he : 48 * n + 16 ≤ e) {Rt : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hx0 : t.regs.X0 = n.toUInt64) (hroom : 32 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed exsCfg.cfg e t) Rt ra t) (hra : ¬FrameCode ra)
    {s : MachineData} (hs : FrameInv exsCfg.cfg e Rt ra t s) (hsa : SameArgs t s)
    (hek : EnterKeeps t s) {logP : List Nat}
    (hpro : ReachT machine M.resolver rdX (fun st => st.pc = addr (0 + (enter exsCfg).prog.length))
      ⟨t, addr 0⟩ logP ⟨s, addr 4⟩)
    {log olog : List Nat} {st : MachineState}
    (hr : ReachO machine M.resolver rdX (rdBodyStop ra t)
      (OwnSt exsCfg rdParts rdW 0 (dynFp exsCfg.cfg t.regs.SP.toBitVec)) ⟨s, addr 4⟩ log olog st)
    (hc : CallAt rdX st) (hfp : st.data.regs.X29.toBitVec = dynFp exsCfg.cfg t.regs.SP.toBitVec) :
    ∃ a ∈ logP ++ olog, a ≤ spN st.data + probeMin := by
  have hG := rd_bodyOK M hval n e he Rt ra t hx0 hroom hcall hra s hs hsa hek
  have hN : (geometry exsCfg.cfg).N + exsCfg.cfg.realignMax = 32 := by decide
  obtain ⟨_, hf⟩ := rd_function
  refine (fn_callerGuard (before := []) (fl := rdFl rdOff) (after := []) (log := log) hf rfl
    (rd_linked rdOff) (Rs := M.resolver) hcall.1 (by omega) (e := e) (ra := ra)
    (VE := (· = addr 0)) (stop := rdBodyStop ra t)
    (inv := fun u => SpAligned u.data ∧ rdI M e ra t u ∧ rdJb Rt t s u)
    (post := RdPost e Rt ra t) ?_ ?_
    (fun u h => ?_) (fun u h => .inl ?_) (hs.2.2.2.1 16 rfl) ?_).2 (rd_ownCall hc hfp) ?_
  · rw [rdW_exe]; exact hpro
  · rw [rdW_exe]; exact hG
  · delta dynTargets; rw [rdW_exe]; exact h.2.1
  · rw [rdW_exe] at h; exact h
  · rw [rdW_exe]; exact hr
  · rw [rdW_exe]; exact hc

end Guard

/-! ## A checked body with `nop` and an indirect call (step 21.6) -/

/-- The function's name. -/
def cxName : String := "cx_fn"

/-- A code part: `nop; blr x10`. -/
def cxCode : Fragment :=
  { prog := [Emit.ins (w := .W64) .NOP, Emit.ins (w := .W64) (.BLR .X10)],
    clobbers := { xregs := [.X30] } }

/-- The body: `mark 0; dynAlloc 16 into x9; release 0; nop; blr x10`, then an early return. -/
def cxParts : List FnPart :=
  [.mark 0 exsMark, .dynAlloc (.imm 16) .X9 ".La" 4 exsA1, .release 0 ".Lr" exsR1, .code cxCode,
    .earlyReturn]

#guard (Frame.function exsCfg.cfg cxName cxParts).isOk

/-- The emission's guard check accepts the body (`guardCheck`, evaluated). -/
theorem cx_check : guardCheck exsCfg cxName cxParts = true := by decide +kernel

/-- The body has the guard's code shape and its own positions are body-row code, by the check
(`guardCheck_sound`): the `nop` keeps `sp`, the `blr` is a call returning to an own position,
the release's `mov sp, x16` follows its check. -/
theorem cx_guard : GuardCode exsCfg cxName cxParts ∧ BodyRows exsCfg cxName cxParts :=
  guardCheck_sound cx_check

/-- **The caller's guard at every call of the body**, from any guarantee of
`FunctionContractPD`'s body-premise form (stop: the exits, or `Other`; invariant: aligned,
`BodyInvPD` and the prover's `Jb`): `body_callerGuard` with the emission's check (`cx_guard`),
and no step proof of the body's. -/
theorem cx_callerGuard [PACFunction] {before fl after : Code}
    [WellFormedLayout (before ++ (fl ++ after))]
    (hlink : LinkedAs (fnProg exsCfg cxName cxParts) fl) {Rs : SymbolResolver} {e : Nat}
    {ra : Int64} {t s : MachineData} {VE : Int64 → Prop}
    {Other Jb post : MachineState → Prop}
    (hG : Guarantee machine Rs (before ++ (fl ++ after)).toExecutable
      (fun st => atExitD exsCfg.cfg t (fun pc => ∃ j ∈ exits exsCfg cxParts,
          pc = (before ++ (fl ++ after)).toExecutable.addrOf
            (before.length + (enter exsCfg).prog.length + j)) st ∨ Other st)
      (fun u => SpAligned u.data ∧ BodyInvPD exsCfg.cfg e ra t
        Rs (before ++ (fl ++ after)).toExecutable
        (bodyCode exsCfg cxParts (before ++ (fl ++ after)) before.length)
        (fun _ _ st => bodyCode exsCfg cxParts (before ++ (fl ++ after)) before.length st.pc) VE
        (dynTargets exsCfg cxParts (before ++ (fl ++ after)) before.length) u ∧ Jb u)
      post ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter exsCfg).prog.length)⟩)
    (hx29 : s.regs.X29.toBitVec = dynFp exsCfg.cfg t.regs.SP.toBitVec) {lo : Nat}
    (hlo : CallerGuard lo (spN s)) {log olog : List Nat} {st : MachineState}
    (hr : ReachO machine Rs (before ++ (fl ++ after)).toExecutable
      (fun st => atExitD exsCfg.cfg t (fun pc => ∃ j ∈ exits exsCfg cxParts,
          pc = (before ++ (fl ++ after)).toExecutable.addrOf
            (before.length + (enter exsCfg).prog.length + j)) st ∨ Other st)
      (OwnSt exsCfg cxParts (before ++ (fl ++ after)) before.length
        (dynFp exsCfg.cfg t.regs.SP.toBitVec))
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter exsCfg).prog.length)⟩ log olog st)
    (hown : OwnSt exsCfg cxParts (before ++ (fl ++ after)) before.length
      (dynFp exsCfg.cfg t.regs.SP.toBitVec) st)
    (hc : CallAt (before ++ (fl ++ after)).toExecutable st) :
    CallerGuard (lowest lo olog) (spN st.data) :=
  (body_callerGuard rfl cx_guard.2 cx_guard.1 hlink hG (fun _ h => h.2.1) (fun _ h => .inl h) hx29
    hlo hr).2 hown hc

/-- A code part `str x0, [x29, #16]`, with writeback `ix`. -/
def cxStore (ix : Option Index) : List FnPart :=
  [.code { prog := [Emit.ins (.STR (xz .X0)
    { base := xs .X29, off := .imm { imm := .int64 16, index := ix } })], clobbers := {} }]

#guard (Frame.function exsCfg.cfg cxName (cxStore none)).isOk

/-- **A store through `x29` without writeback has the guard's code shape**: `x29` is only its
base (`Writes.ofAddr`). -/
theorem cxStore_code : GuardCode exsCfg cxName (cxStore none) := by decide +kernel

/-- A store through `x29` with writeback writes `x29`: not the guard's code shape (nor
`Frame.function`'s). -/
theorem cxStore_pre : ¬GuardCode exsCfg cxName (cxStore (some .Pre)) := by decide +kernel

#guard !(Frame.function exsCfg.cfg cxName (cxStore (some .Pre))).isOk

/-! ## The check's cost (step 21.6) -/

/-- `n` copies of `cbz x0, .Lcall`, then `.Lcall: blr x10`: `n` branches to one label. -/
def cbzBody (n : Nat) : List FnPart :=
  let p : Code := List.replicate n (Emit.cbz .X0 (.label ".Lcall")) ++
    [.label ".Lcall", Emit.ins (w := .W64) (.BLR .X10)]
  [.code { prog := p, clobbers := { xregs := [.X30] } }]

-- The compiled check, linear in the function: its tables are built once.
#guard guardCheck exsCfg "cbz_fn" (cbzBody 256)
#guard (Frame.function exsCfg.cfg "cbz_fn" (cbzBody 256)).isOk
#guard (Frame.function exsCfg.cfg "cbz_fn" (cbzBody 65536)).isOk

/-! ## Static frames (step 21.6) -/

/-- A static frame with a record and no frame pointer. -/
def cxsCfg : CheckedFrameConfig := ⟨{}, by decide⟩

/-- The protected frame. -/
def cxpCfg : CheckedFrameConfig := ⟨{ stackProtector := true }, by decide⟩

/-- `add x29, x0, #0; blr x10`: the body writes `x29`, then calls. -/
def cxsParts : List FnPart :=
  let p : Code := [addImm (xs .X29) (xs .X0) 0, Emit.ins (w := .W64) (.BLR .X10)]
  [.code { prog := p, clobbers := { xregs := [.X29, .X30] } }]

#guard cxsCfg.cfg.record && !cxsCfg.cfg.fp
#guard (Frame.function cxpCfg.cfg cxName cxsParts).isOk

/-- The emission's guard check accepts the static body: in a static frame the body may write
`x29` (its activation is told by `sp = B`), and it does not move `sp`. -/
theorem cxs_guard : guardCheck cxsCfg cxName cxsParts = true := by decide +kernel

/-- The emission's boundary-rows check accepts the function (`boundaryRows`, evaluated). -/
theorem cxs_rows : boundaryRows cxsCfg cxsParts = true := by decide +kernel

theorem cxs_function : ∃ items, Frame.function cxsCfg.cfg cxName cxsParts = .ok items := by
  have hl : FnPart.bodyLabels cxsParts = ∅ := rfl
  have hd : FnPart.bodyDynCount cxsParts = ∅ := rfl
  have h : (Frame.function cxsCfg.cfg cxName cxsParts).isOk = true := by
    simp only [Frame.function, Frame.functionWith, FrameConfig.checked_cfg, bind, Except.bind,
      FnPart.Ctx.of, hl, hd, cxs_guard, cxs_rows, Bool.or_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    simp [cxsParts, FnPart.problem?, Emit.ins, addImm]
    decide
  revert h
  cases Frame.function cxsCfg.cfg cxName cxsParts <;> simp [Except.isOk, Except.toBool]

/-- **The guard at every call of the static body, from the function's entry**
(`fn_callerGuard_static`), from any guarantee of `FunctionContractP`'s body-premise form (stop:
the exits at `B`, or `Other`; invariant: aligned, `BodyInvP` and the prover's `Jb`): every state
of the body's run is the activation's own, at `B`, or a callee's, and at the `blr` (an own call
state, at `B` by the run) an address the prologue touched is at most 1 KiB above `sp`, whatever
the body wrote to `x29`. -/
theorem cxs_callerGuard [PACFunction] {before fl after : Code}
    [WellFormedLayout (before ++ (fl ++ after))]
    (hlink : LinkedAs (fnProg cxsCfg cxName cxsParts) fl) {Rs : SymbolResolver}
    {t : MachineData} (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry cxsCfg.cfg).N + cxsCfg.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {ra : Int64} {VE : Int64 → Prop} {Other Jb post : MachineState → Prop}
    {s : MachineData} {logP : List Nat}
    (hpro : ReachT machine Rs (before ++ (fl ++ after)).toExecutable
      (fun st => st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter cxsCfg).prog.length))
      ⟨t, (before ++ (fl ++ after)).toExecutable.addrOf before.length⟩ logP
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter cxsCfg).prog.length)⟩)
    (hG : Guarantee machine Rs (before ++ (fl ++ after)).toExecutable
      (fun st => ((∃ j ∈ exits cxsCfg cxsParts,
          st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
            (before.length + (enter cxsCfg).prog.length + j)) ∧
        st.data.regs.SP.toBitVec = (geometry cxsCfg.cfg).bodySp t.regs.SP.toBitVec) ∨ Other st)
      (fun u => SpAligned u.data ∧ BodyInvP cxsCfg.cfg ra t
        Rs (before ++ (fl ++ after)).toExecutable
        (bodyCode cxsCfg cxsParts (before ++ (fl ++ after)) before.length)
        (OwnState (fnCode cxsCfg cxsParts (before ++ (fl ++ after)) before.length)
          (cieCode cxsCfg cxsParts (before ++ (fl ++ after)) before.length)
          (signedCode cxsCfg cxsParts (before ++ (fl ++ after)) before.length)) VE
        (dynTargets cxsCfg cxsParts (before ++ (fl ++ after)) before.length) u ∧ Jb u)
      post ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter cxsCfg).prog.length)⟩)
    {log olog : List Nat} {st : MachineState}
    (hr : ReachO machine Rs (before ++ (fl ++ after)).toExecutable
      (fun st => ((∃ j ∈ exits cxsCfg cxsParts,
          st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
            (before.length + (enter cxsCfg).prog.length + j)) ∧
        st.data.regs.SP.toBitVec = (geometry cxsCfg.cfg).bodySp t.regs.SP.toBitVec) ∨ Other st)
      (OwnStS cxsCfg cxsParts (before ++ (fl ++ after)) before.length
        ((geometry cxsCfg.cfg).bodySp t.regs.SP.toBitVec))
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter cxsCfg).prog.length)⟩ log olog st) :
    (OwnStS cxsCfg cxsParts (before ++ (fl ++ after)) before.length
          ((geometry cxsCfg.cfg).bodySp t.regs.SP.toBitVec) st ∨
        CalleeRun Rs (before ++ (fl ++ after)).toExecutable st) ∧
      (OwnStS cxsCfg cxsParts (before ++ (fl ++ after)) before.length
          ((geometry cxsCfg.cfg).bodySp t.regs.SP.toBitVec) st →
        CallAt (before ++ (fl ++ after)).toExecutable st →
        ∃ a ∈ logP, a ≤ spN st.data + probeMin) :=
  have ⟨_, hf⟩ := cxs_function
  fn_callerGuard_static hf rfl hlink hal hroom hpro hG (fun _ h => h.2.1) (fun _ h => .inl h) hr

/-- **The canary check's failure call of the same body with a stack protector**
(`fnSP_failGuard`): at the state `function_correct_sp`'s overwritten outcome reaches, the
`bl __stack_chk_fail` (`CanaryExit`: `sp` the body's `B`), an address the prologue touched is
at most 1 KiB above `sp`. -/
theorem cxp_failGuard [PACFunction] {before fl after : Code}
    [WellFormedLayout (before ++ (fl ++ after))]
    (hlink : LinkedAs (fnProgSP cxpCfg cxName cxsParts) fl) {Rs : SymbolResolver}
    {t : MachineData} (hal : t.regs.SP.toBitVec.toNat % 16 = 0)
    (hroom : (geometry cxpCfg.cfg).N + cxpCfg.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat)
    {s : MachineData} {logP : List Nat}
    (hpro : ReachT machine Rs (before ++ (fl ++ after)).toExecutable
      (fun st => st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter cxpCfg).prog.length))
      ⟨t, (before ++ (fl ++ after)).toExecutable.addrOf before.length⟩ logP
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter cxpCfg).prog.length)⟩)
    {slot g : Int64} {G v : UInt64} {st : MachineData}
    (hst : CanaryExit cxpCfg.cfg t.regs.SP.toBitVec slot g G v st) :
    ∃ a ∈ logP, a ≤ spN st + probeMin :=
  fnSP_failGuard rfl rfl hlink hal hroom hpro hst

/-! ## Dispatch targets, read once per part (step 21.6) -/

/-- A `dispatch` part of `n` cases, each `.Lc_k: br x0`, declaring all `n` labels: `n` `br`s,
each with the part's `n` targets. The check reads the list once (`FnPart.brTargets`). -/
def brsBody (n : Nat) : List FnPart :=
  let ls := (List.range n).map fun k => s!".Lc_{k}"
  let p : Code := ls.flatMap fun l => [.label l, Emit.ins (w := .W64) (.BR .X0)]
  [.dispatch { prog := p, clobbers := {} } ls]

#guard (Frame.function exsCfg.cfg "brs_fn" (brsBody 2048)).isOk
#guard (Frame.function cxsCfg.cfg "brs_fn" (brsBody 2048)).isOk

end A64DynRecursionTests
