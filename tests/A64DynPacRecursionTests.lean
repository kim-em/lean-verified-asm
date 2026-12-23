/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import A64DynRecursionTests

/-!
# The signed dynamic self-call with a live block (milestone 21, step 21.8b)

`tests/A64DynRecursionTests.lean`'s recursive function `rd_fn`, with a dynamic block live across
its recursive call, proved at every depth `n` over raw runs with return-address signing, for both
return forms: `pacRet = some pr`, `pr = .adjacent` (`autiasp; ret`) or `.combined` (`retaa`)
(`sdCfg pr`). The frame is otherwise `DynScopeExample`'s (a record, `x29 = E − 16`, one 8-byte
mark slot, `N = 32`) and the body the same four parts (`mark 0`; `dynAlloc 16` into `x9`;
`cbz x0, .Lrel; sub x0, x0, #1; bl rd_fn; .Lrel:`; `release 0`). The signing adds `paciasp` at
index 0, so every index is `rd_fn`'s plus one, and the epilogue ends `ldp; autiasp; ret` (indices
42–44) or `ldp; retaa` (42–43). The unit is linked at `0x4000`, the `bl` at `0x4070`.

**The statement** (`sd_correct`): `SdContract pr n` at every `n`, `functionP_correct_dyn`'s
conclusion with every premise discharged: from `AAPCS64.Call` with `x0 = n`, a reservation
`e ≥ 48 n + 16`, any rest `Rt`, a PAuth state in which the frame can sign (`PacReady`: with
`retaa`, FEAT_PAuth present) and the continuation is signable, and a return address out of the
frame code, the raw-run guarantee to the first return (`AAPCS64.Ret` and the keys kept there),
never at a trap, with `FnSegInvD` and `ActInvD` at every state. `sd_correct_none` (FEAT_PAuth
absent, `autiasp; ret`) and `sd_correct_some` (FEAT_PAuth present, both forms) are its PAuth
regimes. With FEAT_PAuth present key A may still be disabled (`pa.enableA = false`), in which
case `retaa` returns without authenticating: `retaa`'s presence is no evidence that
authentication was enabled.

**The callee at the caller's `sp`.** The dynamic contracts tell the activation by `x29`
(`StaysOutD`), and own states are the body-row code only, so the signed boundary needs no new
library theorem here: a signed callee is at its caller's `sp` at its entry and after `paciasp`
(indices 0 and 1, the caller's `x29`, not body-row code) and, once its epilogue has restored `sp`,
at `autiasp`, `ret` or `retaa` (indices 43 and 44, `x29` reloaded, not body-row code). `ActInvD`
reads this from `FnSegInvD` (`sd_actInv`): the signing state, the prologue's states (described
from the signed entry, `x30 = lr`), and the epilogue's past its first instruction are all frame
code (`FrameCode`), which keeps a callee off the caller's own states and off its return.

**The keys** are carried through the body: the blocks keep the PAuth state (`OnlyChanges`), and
the callee's contract gives it back at its return (`SdMres`, from its `KeysKept`), so the body's
exit has the entry's keys, as the signed epilogue's authentication needs.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm
open AArch64Asm AArch64Asm.Link AArch64Asm.Frame
open AArch64Asm.Frame.DynScopeExample (exsCfg exsMark exsA1 exsR1 foldl_parts_count)
open AArch64Asm.Frame.CallExample (castLayout toExecutable_cast args_nil)
open A64DynRecursionTests (rdName guardCode callCode rdCall rdParts rd_contains rd_dynCount
  rd_once KeepsF keepsF_of dynSp_allocFrom rdNull rdT)

namespace A64DynPacRecursionTests

/-! ## The function -/

/-- `DynScopeExample`'s frame with the return address signed, returning by `pr`. -/
def sdCfg (pr : PacRet) : CheckedFrameConfig :=
  ⟨{ exsCfg.cfg with pacRet := some pr }, by cases pr <;> decide⟩

theorem sd_dynamic (pr : PacRet) : (sdCfg pr).cfg.dynamic = true := rfl
theorem sd_mark (pr : PacRet) : mark (sdCfg pr).cfg 0 = .ok exsMark := by cases pr <;> rfl
theorem sd_a1 (pr : PacRet) : dynAlloc (sdCfg pr).cfg (.imm 16) .X9 ".La" 4 = .ok exsA1 := by
  cases pr <;> rfl
theorem sd_r1 (pr : PacRet) : release (sdCfg pr).cfg 0 ".Lr" = .ok exsR1 := by cases pr <;> rfl

theorem sd_problem (pr : PacRet) : ∀ p ∈ rdParts,
    p.problem? (FnPart.Ctx.of (sdCfg pr).cfg rdName rdParts) = none := by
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
    cases pr <;> decide +kernel
  all_goals
    simp only [FnPart.problem?, FnPart.dynProblem, FnPart.Ctx.of,
      show markIn (DynCtx.of (sdCfg pr).cfg) 0 = .ok exsMark by cases pr <;> rfl,
      show dynAllocIn (DynCtx.of (sdCfg pr).cfg) (.imm 16) .X9 ".La" 4 = .ok exsA1 by
        cases pr <;> rfl,
      show releaseIn (DynCtx.of (sdCfg pr).cfg) 0 ".Lr" = .ok exsR1 by cases pr <;> rfl,
      rd_dynCount, ne_eq, not_true_eq_false, ↓reduceIte, hcf]
    rw [hnone (FnPart.fragLabels _) hone]
    simp only [Option.filter_some, hLa, hLr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases pr <;> decide +kernel

theorem sd_guard (pr : PacRet) : guardCheck (sdCfg pr) rdName rdParts = true := by
  cases pr <;> decide +kernel

/-- The emission's boundary-rows check accepts the function, in both return forms. -/
theorem sd_rows (pr : PacRet) : boundaryRows (sdCfg pr) rdParts = true := by
  cases pr <;> decide +kernel

theorem sd_function (pr : PacRet) :
    ∃ items, Frame.function (sdCfg pr).cfg rdName rdParts = .ok items := by
  have h := sd_problem pr
  simp only [Frame.function, Frame.functionWith, FrameConfig.checked_cfg, bind, Except.bind,
    sd_guard, sd_rows, Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  generalize FnPart.Ctx.of (sdCfg pr).cfg rdName rdParts = cx at h ⊢
  simp only [rdParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [rdParts, List.forIn_cons, List.forIn_nil, h0, h1, h2, h3]
  exact ⟨_, rfl⟩

/-! ## The unit: four-byte instructions from `0x4000`, the call at `0x4070` -/

/-- The body after the call, and the epilogue. -/
def sdRest (pr : PacRet) : Code := [.label ".Lrel"] ++ (exsR1.prog ++ (epilogue (sdCfg pr)).prog)
/-- The unit before the call. -/
abbrev sdBefore (pr : PacRet) : Code :=
  (sign (sdCfg pr)).prog ++ (enter (sdCfg pr)).prog ++ (exsMark.prog ++ (exsA1.prog ++ guardCode))
/-- The unit, as `CallRulePD` splits it at the call. -/
abbrev sdUnit (pr : PacRet) (off : Int64) : Code :=
  callUnit (sdBefore pr) .nonPic false rdName ".Lskip" off (sdRest pr)
/-- The function, linked: the `bl` resolved to `off`. -/
def sdFl (pr : PacRet) (off : Int64) : Code :=
  (sign (sdCfg pr)).prog ++ ((enter (sdCfg pr)).prog ++ ((exsMark.prog ++ (exsA1.prog ++
    ((guardCode ++ (Seq.blRel off ++ [.label ".Lrel"])) ++ (exsR1.prog ++ [])))) ++
      (epilogue (sdCfg pr)).prog))

theorem sdUnit_eq (pr : PacRet) (off : Int64) : sdUnit pr off = [] ++ (sdFl pr off ++ []) := by
  simp [sdFl, sdRest, linkedCall, CodeModel.callAccess]

theorem sd_linked (pr : PacRet) (off : Int64) :
    LinkedAs (fnProg (sdCfg pr) rdName rdParts) (sdFl pr off) := by
  rw [fnProg, enter_label (sdCfg pr) (by cases pr <;> decide) (probeLabel rdName)
    defaultProbeLabel]
  have h := linkedAs_call CodeModel.nonPic false rdName ".Lskip" off
  simp only [linkedCall, CodeModel.callAccess] at h
  refine LinkedAs.append (LinkedAs.refl _) (LinkedAs.append (LinkedAs.refl _)
    (LinkedAs.append ?_ (LinkedAs.refl _)))
  simp only [bodyProg, rdParts, rdCall, List.append_assoc, List.append_nil]
  exact LinkedAs.append (LinkedAs.refl _) (LinkedAs.append (LinkedAs.refl _)
    (LinkedAs.append (LinkedAs.refl _) (LinkedAs.append h (LinkedAs.refl _))))

/-- The call's displacement: from the `bl` at `0x4070` to the entry at `0x4000`. -/
abbrev sdOff : Int64 := -112

@[instance_reducible]
def sdLayout (pr : PacRet) : WellFormedLayout (sdUnit pr sdOff) where
  start := 0x4000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by cases pr <;> decide
  unique_labels := by cases pr <;> decide

attribute [local instance] sdLayout

/-- The unit's addresses. -/
abbrev addr (pr : PacRet) (k : Nat) : Int64 := (sdUnit pr sdOff).toExecutable.addrOf k

/-- The unit's length: 45 with `autiasp; ret`, 44 with `retaa`. -/
abbrev sdLen : PacRet → Nat
  | .adjacent => 45
  | .combined => 44

theorem sd_len (pr : PacRet) : (sdUnit pr sdOff).length = sdLen pr := by cases pr <;> rfl

theorem sdLen_ge (pr : PacRet) : 44 ≤ sdLen pr := by cases pr <;> decide
theorem sd_off (pr : PacRet) : addr pr 33 + sdOff = addr pr 0 := by cases pr <;> decide +kernel
theorem sd_addr33 (pr : PacRet) : addr pr 33 = 0x4070 := by cases pr <;> decide +kernel

theorem sd_a64 (pr : PacRet) : A64Layout (sdUnit pr sdOff) := by
  have h : ∀ j < 45, (addr pr j).toBitVec.toNat % 4 = 0 := by cases pr <;> decide +kernel
  refine ⟨fun _ _ _ => rfl, fun j ins hj => h j ?_⟩
  refine Classical.byContradiction fun hn => ?_
  rw [List.getElem?_eq_none (by rw [sd_len]; cases pr <;> (simp only [sdLen]; omega))] at hj
  cases hj

/-- The unit, as `FunctionContractPD` splits it. -/
abbrev sdW (pr : PacRet) : Code := [] ++ (sdFl pr sdOff ++ [])

instance sdWLayout (pr : PacRet) : WellFormedLayout (sdW pr) :=
  castLayout (sdUnit_eq pr sdOff) (sdLayout pr)

theorem sdW_exe (pr : PacRet) : (sdW pr).toExecutable = (sdUnit pr sdOff).toExecutable :=
  toExecutable_cast (sdUnit_eq pr sdOff) (sdLayout pr)

theorem addrW (pr : PacRet) (k : Nat) : (sdW pr).toExecutable.addrOf k = addr pr k := by
  rw [sdW_exe]

theorem sd_exits (pr : PacRet) : exits (sdCfg pr) rdParts = [36] := by cases pr <;> rfl
theorem sd_bodyIdx (pr : PacRet) : bodyIdx (sdCfg pr) rdParts = [3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 38, 40, 41] := by
  cases pr <;> decide +kernel
theorem sd_signLen (pr : PacRet) : (sign (sdCfg pr)).prog.length = 1 := by cases pr <;> rfl
theorem sd_headLen (pr : PacRet) : headLen (sdCfg pr) = 5 := by cases pr <;> rfl
theorem sd_epiRet (pr : PacRet) : epiRet (sdCfg pr) = sdLen pr - 42 := by cases pr <;> rfl
theorem sd_flLen (pr : PacRet) : (sdFl pr sdOff).length = sdLen pr := by cases pr <;> rfl

/-- The body's traps: the allocation's `brk` (body index 9) and the release's (33). -/
theorem sd_traps (pr : PacRet) {i : Nat} (h : DynTrapAt (sdCfg pr) rdParts i) :
    i = 9 ∨ i = 33 := by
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
abbrev sdBodyL : List Nat := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 21, 22, 23,
  24, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 38, 40, 41]

/-- The body-row code (`bodyCode`), the caller's own code for its callees (`StaysOutD`). -/
abbrev sdIn (pr : PacRet) (pc : Int64) : Prop := bodyCode (sdCfg pr) rdParts (sdW pr) 0 pc

theorem sdIn_iff (pr : PacRet) {pc : Int64} : sdIn pr pc ↔ ∃ j ∈ sdBodyL, pc = addr pr j := by
  simp only [sdIn, bodyCode, atIdx, sd_bodyIdx, addrW, Nat.zero_add]

theorem sd_notIn_of (pr : PacRet) :
    ∀ k ∈ [0, 1, 2, 42, 43, 44], ∀ j ∈ sdBodyL, addr pr k ≠ addr pr j := by
  cases pr <;> decide +kernel

theorem sd_notIn (pr : PacRet) {k : Nat} (hk : k ∈ [0, 1, 2, 42, 43, 44]) :
    ¬sdIn pr (addr pr k) := by
  rw [sdIn_iff]
  rintro ⟨j, hj, h⟩
  exact sd_notIn_of pr k hk j hj h

/-- **The frame code**: the signing and the prologue (indices 0–4) and the epilogue past its first
instruction (42 on, below the function's end `sdLen pr`). The activation's `sp` is above its
body's only there, and at its return. -/
def FrameCode (pr : PacRet) (pc : Int64) : Prop :=
  ∃ n < sdLen pr, (n < 5 ∨ 42 ≤ n) ∧ pc = addr pr n

/-! ## The contract at depth `n` -/

/-- **The body's own invariant** (`Jb`), as `rd_fn`'s: `Rt` kept, `sp` not above the entry's but
in the frame code, and no body-row state with `x29` above the activation's frame pointer. -/
def sdJb (pr : PacRet) (Rt : Mem 64 → Prop) (t : MachineData) (_s : MachineData)
    (u : MachineState) : Prop :=
  KeepsF Rt u ∧ (u.data.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat ∨ FrameCode pr u.pc) ∧
    ((dynFp exsCfg.cfg t.regs.SP.toBitVec).toNat < u.data.regs.X29.toBitVec.toNat → ¬sdIn pr u.pc)

/-- **The activation's invariant beyond `FnSegInvD`**, as `rd_fn`'s. -/
def ActInvD (pr : PacRet) (Rt : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (u : MachineState) : Prop :=
  KeepsF Rt u ∧ (u.data.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat ∨ FrameCode pr u.pc) ∧
    ((dynFp exsCfg.cfg t.regs.SP.toBitVec).toNat < u.data.regs.X29.toBitVec.toNat →
      sdIn pr u.pc → Returned ra t.regs.SP.toBitVec u)

section Contract

variable (M : LinkModel) (pr : PacRet)

/-- The unit's executable (run under the model's resolver, `M.resolver`). -/
abbrev sdX : Executable := (sdUnit pr sdOff).toExecutable

/-- The `br` targets (none: the body has no `dispatch`). -/
abbrev sdTargets : Int64 → Int64 → Prop := fun brPc pc =>
  ∃ b ∈ dispatchBrs (sdCfg pr) rdParts,
    brPc = addr pr (([] : Code).length + headLen (sdCfg pr) + b.1) ∧
      ∃ l ∈ b.2, (sdUnit pr sdOff).toExecutable.labels.label? l = some pc

/-- The link-register value: `ra` signed with key A and the entry's `sp` (or `ra` with the keys
off). -/
abbrev sdLr [PACFunction] (ra : Int64) (t : MachineData) : Int64 :=
  (sdCfg pr).cfg.lr t.pauth ra t.regs.SP.toBitVec

/-- The function's body invariant (`FunctionContractPD`'s `I`) for this unit. -/
abbrev sdI [PACFunction] (e : Nat) (lr : Int64) (t : MachineData) : MachineState → Prop :=
  BodyInvPD (sdCfg pr).cfg e lr t M.resolver (sdX pr) (sdIn pr) (fun _ _ st => sdIn pr st.pc)
    (· = addr pr 0) (sdTargets pr)

/-- The traps of the body. -/
abbrev sdTrapped (st : MachineState) : Prop :=
  ∃ i, DynTrapAt (sdCfg pr) rdParts i ∧
    st.pc = addr pr (([] : Code).length + headLen (sdCfg pr) + i)

/-- The body's exit. -/
abbrev sdAtExit (t : MachineData) : MachineState → Prop :=
  atExitD (sdCfg pr).cfg t fun pc => ∃ j ∈ exits (sdCfg pr) rdParts,
    pc = addr pr (([] : Code).length + headLen (sdCfg pr) + j)

/-- The body's stop: its exit, the activation's return or a trap. -/
abbrev sdBodyStop (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  sdAtExit pr t st ∨ Returned ra t.regs.SP.toBitVec st ∨ sdTrapped pr st

/-- The activation's invariant by phase (`FnSegInvD`) for this unit. -/
abbrev sdSeg [PACFunction] (e : Nat) (Rt : Mem 64 → Prop) (ra : Int64) (t : MachineData) :
    MachineState → Prop :=
  FnSegInvD (sdCfg pr) rdParts (sdW pr) ([] : Code).length e Rt Rt ra (fun _ _ => True) t
    (sdI M pr e (sdLr pr ra t) t) (sdJb pr Rt t)

/-- **The contract at depth `n`**: from every entry with `x0 = n`, a reservation of at least
`48 n + 16` bytes, any rest `Rt`, a PAuth state in which the frame can sign and the continuation
`addr pr 35` is signable, and any return address out of the frame code, the function's raw-run
guarantee to its first return (`functionP_correct_dyn`'s conclusion), never at a trap, with the
keys kept at the return, and `FnSegInvD` and `ActInvD` at every state. -/
def SdContract [PACFunction] (n : Nat) : Prop :=
  ∀ e, 48 * n + 16 ≤ e → ∀ (Rt : Mem 64 → Prop) (ra : Int64) (t : MachineData),
    t.regs.X0 = n.toUInt64 → 32 + e ≤ t.regs.SP.toBitVec.toNat →
    AAPCS64.Call (stackNeed (sdCfg pr).cfg e t) Rt ra t →
    PacReady (sdCfg pr).cfg t ra → Pac.Signable t.pauth (addr pr 35) → ¬FrameCode pr ra →
    Guarantee machine M.resolver (sdX pr) (Returned ra t.regs.SP.toBitVec)
      (fun u => (sdSeg M pr e Rt ra t u ∧ ¬(sdTrapped pr u ∧ ¬Returned ra t.regs.SP.toBitVec u)) ∧
        ActInvD pr Rt ra t u)
      (fun st => Returned ra t.regs.SP.toBitVec st ∧ SpAligned st.data ∧
        AAPCS64.Ret (stackNeed (sdCfg pr).cfg e t) Rt ra t st.data ∧
        KeysKept (sdCfg pr).cfg t st.data)
      ⟨t, addr pr 0⟩

/-- The body's final states (`FunctionContractPD`'s body postcondition, for this unit). -/
abbrev SdPost [PACFunction] (e : Nat) (Rt : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (st : MachineState) : Prop :=
  (sdAtExit pr t st ∧ (∃ L Out gh, FrameInvD (sdCfg pr).cfg e L Out Rt (sdLr pr ra t) gh t
      st.data) ∧ True ∧ KeysKept (sdCfg pr).cfg t st.data) ∨
    ∃ i, DynTrapAt (sdCfg pr) rdParts i ∧
      st.pc = addr pr (([] : Code).length + headLen (sdCfg pr) + i) ∧ False

/-- **The body premise at depth `n`** (`FunctionContractPD`'s), under `SdContract`'s premises. -/
def SdBodyOK [PACFunction] (n : Nat) : Prop :=
  ∀ e, 48 * n + 16 ≤ e → ∀ (Rt : Mem 64 → Prop) (ra : Int64) (t : MachineData),
    t.regs.X0 = n.toUInt64 → 32 + e ≤ t.regs.SP.toBitVec.toNat →
    AAPCS64.Call (stackNeed (sdCfg pr).cfg e t) Rt ra t →
    PacReady (sdCfg pr).cfg t ra → Pac.Signable t.pauth (addr pr 35) → ¬FrameCode pr ra →
    ∀ s, FrameInv (sdCfg pr).cfg e Rt (sdLr pr ra t) t s → SameArgs t s → EnterKeeps t s →
      KeysKept (sdCfg pr).cfg t s →
      Guarantee machine M.resolver (sdX pr) (sdBodyStop pr ra t)
        (fun u => SpAligned u.data ∧ sdI M pr e (sdLr pr ra t) t u ∧ sdJb pr Rt t s u)
        (SdPost pr e Rt ra t)
        ⟨s, addr pr (([] : Code).length + headLen (sdCfg pr))⟩

end Contract

/-! ## The activation's invariant -/

theorem sd_stackNeed (pr : PacRet) (e : Nat) (t : MachineData) :
    stackNeed (sdCfg pr).cfg e t = 32 + e := by cases pr <;> rfl
theorem sd_N (pr : PacRet) : (geometry (sdCfg pr).cfg).N = 32 := by cases pr <;> rfl
theorem sd_cfgN (pr : PacRet) : (sdCfg pr).cfg.N = 32 := by cases pr <;> rfl
theorem sd_realign (pr : PacRet) : (sdCfg pr).cfg.realignMax = 0 := by cases pr <;> rfl
theorem sd_enterSteps (pr : PacRet) : enterSteps (sdCfg pr) = 4 := by cases pr <;> decide
theorem sd_proPc (pr : PacRet) : ∀ k < 4, proPc (sdCfg pr) k = k := by cases pr <;> decide
theorem sd_proFp (pr : PacRet) : ∀ k < 4, 2 ≤ k →
    ((geometry (sdCfg pr).cfg).proGhost k).fp = some (.depth 16) := by cases pr <;> decide
theorem sd_dynFp (pr : PacRet) (E : BitVec 64) : dynFp (sdCfg pr).cfg E = below E 16 := by
  cases pr <;> rfl
theorem sd_dynFp' (pr : PacRet) (E : BitVec 64) :
    dynFp (sdCfg pr).cfg E = dynFp exsCfg.cfg E := by cases pr <;> rfl

/-- **The activation's invariant at every state**, from `FnSegInvD`: the signing state (the entry,
`t` itself) and the prologue's states are in the frame code, keep the rest, and have the caller's
`x29` only at indices 0–2, outside the body-row code; the body's states have `Jb`; the
epilogue's keep the exit's memory, are at the exit (in `FrameInvD`) or in the frame code
(`ldp`, `autiasp`, `ret` or `retaa`), or are the return. -/
theorem sd_actInv [PACFunction] (M : LinkModel) (pr : PacRet) {e : Nat} {Rt : Mem 64 → Prop}
    {ra : Int64} {t : MachineData} (hroom : 32 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed (sdCfg pr).cfg e t) Rt ra t)
    {u : MachineState} (h : sdSeg M pr e Rt ra t u) : ActInvD pr Rt ra t u := by
  have hneed : stackNeed (sdCfg pr).cfg e t ≤ t.regs.SP.toBitVec.toNat := by
    rw [sd_stackNeed]; exact hroom
  rcases h with ⟨-, ⟨-, hpc0, hdat⟩ | ⟨k, hk, hpc, hat⟩⟩ | ⟨s, -, -, -, -, -, hJ⟩ |
    ⟨j, hj, s, ⟨L, Out, gh, hs⟩, -, -, -, hm, hepi⟩
  · -- The entry, before the signing.
    have hpc' : u.pc = addr pr 0 := by rw [hpc0, addrW]; rfl
    have hm : u.data.dmem =⋆ Reserve (stackNeed (sdCfg pr).cfg e t) t.regs.SP.toBitVec ⋆ Rt := by
      rw [hdat]; exact hcall.2.2
    refine ⟨sep_mono (fun _ _ => trivial) (fun _ h => h) hm,
      .inr ⟨0, by have := sdLen_ge pr; omega, .inl (by omega), hpc'⟩, fun _ hin => ?_⟩
    exact absurd (hpc' ▸ hin) (sd_notIn pr (by simp))
  · -- The prologue, described from the signed entry.
    change ProAt (sdCfg pr) e Rt (sdLr pr ra t)
      { t with regs := t.regs.setXReg .X30 (sdLr pr ra t).toBitVec } k u.data at hat
    rw [sd_enterSteps] at hk
    have hpc' : u.pc = addr pr (1 + k) := by
      rw [hpc, sd_proPc pr k hk, addrW, List.length_nil, sd_signLen, Nat.zero_add]
    have hneed' : stackNeed (sdCfg pr).cfg e
        { t with regs := t.regs.setXReg .X30 (sdLr pr ra t).toBitVec } ≤
        (t.regs.setXReg .X30 (sdLr pr ra t).toBitVec).SP.toBitVec.toNat := by
      rw [sd_stackNeed, SP_setXReg]; exact hroom
    refine ⟨sep_mono (fun _ _ => trivial) (fun _ h => h) (hat.reserve hneed'),
      .inr ⟨1 + k, by have := sdLen_ge pr; omega, .inl (by omega), hpc'⟩, fun hlt hin => ?_⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | h2
    · exact absurd (hpc' ▸ hin) (sd_notIn pr (by simp))
    · exact absurd (hpc' ▸ hin) (sd_notIn pr (by simp))
    · have h29 := hat.2.2.2.2.2.2.1
      rw [sd_proFp pr k hk h2] at h29
      simp only [Option.elim, SpAt.value, SP_setXReg] at h29
      rw [h29, ← sd_dynFp' pr, sd_dynFp] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
  · -- The body.
    obtain ⟨hk, hsp, hx⟩ := hJ
    exact ⟨hk, hsp, fun hlt hin => absurd hin (hx hlt)⟩
  · -- The epilogue.
    rw [sd_exits, List.mem_singleton] at hj
    subst hj
    have hkeep : KeepsF Rt u := by
      show u.data.dmem =⋆ _ ⋆ _
      rw [hm]; exact hs.frameMem.2
    rcases hepi with ⟨n, hn, hpc, h0⟩ | hr
    · have hpc' : u.pc = addr pr (41 + n) := by
        rw [hpc, addrW, List.length_nil, sd_headLen]
      have hn' : n ≤ 3 := by rw [sd_epiRet] at hn; cases pr <;> simp only [sdLen] at hn <;> omega
      have hlen : 41 + n < sdLen pr := by
        rw [sd_epiRet] at hn; cases pr <;> simp only [sdLen] at hn ⊢ <;> omega
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · obtain rfl := h0 rfl
        have hB := bodySp_lt (cfg := (sdCfg pr).cfg) (E := t.regs.SP.toBitVec)
          (by rw [sd_N]; decide) (by rw [sd_N]; omega)
        refine ⟨hkeep, .inl ?_, fun hlt _ => ?_⟩
        · have := hs.inReserve.2
          omega
        · rw [hs.x29_dynFp, sd_dynFp'] at hlt
          exact absurd hlt (Nat.lt_irrefl _)
      · have hk : 41 + n ∈ [0, 1, 2, 42, 43, 44] := by
          rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl <;> simp
        exact ⟨hkeep, .inr ⟨41 + n, hlen, .inr (by omega), hpc'⟩,
          fun _ hin => absurd (hpc' ▸ hin) (sd_notIn pr hk)⟩
    · exact ⟨hkeep, .inl (by rw [hr.2]; exact Nat.le_refl _), fun _ _ => hr⟩

/-! ## The function's contract from its body's -/

theorem sd_valid (pr : PacRet) : ∀ j < sdLen pr, 0 < j → addr pr 0 ≠ addr pr j := by
  cases pr <;> decide +kernel

/-- **The contract at depth `n` from the body premise** (`functionP_correct_dyn`), as `rd_fn`'s:
`ReturnsOnceD.of_frame` from the return address out of the frame code, no trap from the
postcondition, and `ActInvD` from `FnSegInvD` (`sd_actInv`). -/
theorem sd_of_body [PACFunction] (M : LinkModel) (pr : PacRet) (n : Nat)
    (hbody : SdBodyOK M pr n) : SdContract M pr n := by
  intro e he Rt ra t hx0 hroom hcall hready hsig hra
  have hroom' : (geometry (sdCfg pr).cfg).N + (sdCfg pr).cfg.realignMax + e ≤
      t.regs.SP.toBitVec.toNat := by rw [sd_N, sd_realign]; exact hroom
  have hro := ReturnsOnceD.of_frame (sdCfg pr) rdParts (before := []) (after := []) M.resolver e
    Rt ra t hroom' hcall (sd_linked pr sdOff) (by rw [sd_N]; decide)
    (fun k hk he => by
      rw [sd_headLen] at hk
      exact hra ⟨k, by have := sdLen_ge pr; omega, .inl hk,
        by rw [he, addrW, List.length_nil, Nat.zero_add]⟩)
    (fun j hj k hk0 hk => by
      rw [sd_exits, List.mem_singleton] at hj
      subst hj
      rw [sd_epiRet] at hk
      have hk3 : k ≤ 3 := by cases pr <;> simp only [sdLen] at hk <;> omega
      intro he
      refine hra ⟨41 + k, by omega, .inr (by omega), ?_⟩
      rw [he, addrW, List.length_nil, sd_headLen])
  have hfn := functionP_correct_dyn (sdCfg pr) rdParts [] (sdFl pr sdOff) [] M.resolver e Rt Rt ra
    (fun _ _ => True) (fun _ _ _ => False) {} t rdName (· = addr pr 0) (sdJb pr Rt t)
  have h := hfn (sd_dynamic pr) rfl (sd_function pr) (sd_linked pr sdOff)
    (fun pc hpc j hj0 hj => by
      subst hpc
      rw [addrW, List.length_nil, Nat.zero_add]
      exact sd_valid pr j (by rw [← sd_flLen pr]; exact hj) hj0)
    (by cases pr <;> decide) (fun _ _ _ _ h => h) hroom' hready hro
    (fun s hs ha hk hkk => by
      rw [sdW_exe]
      exact (hbody e he Rt ra t hx0 hroom hcall hready hsig hra s hs ha hk hkk).weaken
        (fun _ h => h) fun _ _ h => h)
    hcall
  rw [sdW_exe] at h
  have h' := Guarantee.narrowStop (M := machine) (S := Returned ra t.regs.SP.toBitVec)
    (S' := sdTrapped pr) h ?_
  rotate_left
  · rintro st - (h | ⟨_, _, _, h⟩)
    · exact h.1
    · exact h.elim
  refine h'.weaken (fun u hu => ⟨hu, sd_actInv M pr hroom hcall hu.1⟩) ?_
  rintro st - (h | ⟨_, _, _, h⟩)
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  · exact h.elim

/-! ## The recursive callee -/

theorem sd_isSome (pr : PacRet) : (sdCfg pr).cfg.pacRet.isSome = true := by cases pr <;> rfl

/-- The callee's result facts at the recursive call: the keys kept. -/
def SdMres (en u : MachineData) : Prop := u.pauth = en.pauth

theorem sdSeg_aligned [PACFunction] {M : LinkModel} {pr : PacRet} {e : Nat} {Rt : Mem 64 → Prop}
    {ra : Int64} {t : MachineData} {u : MachineState} (h : sdSeg M pr e Rt ra t u) :
    SpAligned u.data := by
  rcases h with ⟨⟨h, -⟩, -⟩ | ⟨_, -, -, -, h, -⟩ | ⟨_, -, _, -, -, -, h, -⟩ <;> exact h

/-- The return address `addr pr 35` is out of the frame code. -/
theorem sd_notFrame35 (pr : PacRet) : ¬FrameCode pr (addr pr 35) := by
  rintro ⟨k, hk, hk', he⟩
  have : ∀ k < sdLen pr, (k < 5 ∨ 42 ≤ k) → addr pr 35 ≠ addr pr k := by
    cases pr <;> decide +kernel
  exact this k hk hk' he

/-- **The caller's unwind cells and rest**, from memory with the caller's frame's parts, its
locals, blocks and outgoing area, and its rest beside the rest. -/
theorem sd_cells {pr : PacRet} {lr : Int64} {t : MachineData} {A B C Rt : Mem 64 → Prop}
    {u : MachineState} (h : KeepsF (FrameParts (sdCfg pr).cfg lr t ⋆ A ⋆ B ⋆ C ⋆ Rt) u) :
    UnwindCells (sdCfg pr).cfg lr t u.data ∧ KeepsF Rt u := by
  refine ⟨?_, keepsF_of h⟩
  unfold KeepsF at h
  rw [sep_comm (fun _ => True)] at h
  have h1 := sep_true_left (sep_true_left (sep_true_left (sep_true_left h)))
  unfold FrameParts at h1
  have h2 := sep_true_left h1
  rw [sep_assoc ((geometry (sdCfg pr).cfg).GpArea t)] at h2
  exact sep_true_right (sep_true_left h2)

theorem sd_dynFp_toNat (pr : PacRet) {E : BitVec 64} (h : 16 ≤ E.toNat) :
    (dynFp (sdCfg pr).cfg E).toNat = E.toNat - 16 := by
  rw [sd_dynFp, below_toNat h]

/-- **The recursive call's callee**, from the contract at depth `n`, as `rd_fn`'s: from the entry
the call reaches (`Called`: every register but `x16`, `x17` and `x30` kept, memory and the PAuth
state too), the run to the return to `addr pr 35` at the call site's `C` keeps the caller's unwind
cells and `Jb`, stays out of the caller's own states by `x29`, before it returns is not the
caller's stop, and at the return has the keys (`SdMres`). The callee can sign (`PacReady`) as
its caller could: the keys are the caller's entry's. -/
theorem sd_callee [PACFunction] (M : LinkModel) (pr : PacRet) {n : Nat} (hIH : SdContract M pr n)
    {e : Nat} (he : 48 * (n + 1) + 16 ≤ e) {Rt : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : 32 + e ≤ t.regs.SP.toBitVec.toNat) (hready : PacReady (sdCfg pr).cfg t ra)
    (hsig : Pac.Signable t.pauth (addr pr 35)) (hra : ¬FrameCode pr ra) {s0 s : MachineData}
    {C : BitVec 64} (hsC : s.regs.SP.toBitVec = C) (hC : C.toNat + 48 = t.regs.SP.toBitVec.toNat)
    (hx0 : s.regs.X0 = n.toUInt64) (hkk : s.pauth = t.pauth)
    (hx29 : s.regs.X29.toBitVec = dynFp (sdCfg pr).cfg t.regs.SP.toBitVec)
    {Rc : Mem 64 → Prop}
    (hRc : ∀ u, KeepsF Rc u → UnwindCells (sdCfg pr).cfg (sdLr pr ra t) t u.data ∧ KeepsF Rt u)
    {en : MachineState} (hc : Called (addr pr 0) (addr pr 35) s en)
    (hargs : AAPCS64.Call (e - 16)
      (Eq (([] : List UInt8).At en.data.regs.SP.toBitVec) ⋆ Rc) (addr pr 35) en.data) :
    Guarantee machine M.resolver (sdX pr) (Returned (addr pr 35) C)
      (fun u => ((UnwindCells (sdCfg pr).cfg (sdLr pr ra t) t u.data ∧ sdJb pr Rt t s0 u) ∧
          StaysOutD (dynFp (sdCfg pr).cfg t.regs.SP.toBitVec) (fun u => sdIn pr u.pc)
            (addr pr 35) C u ∧ SpAligned u.data) ∧
        (¬Returned (addr pr 35) C u → ¬sdBodyStop pr ra t u))
      (fun st => Returned (addr pr 35) C st ∧ SpAligned st.data ∧
        AAPCS64.Ret (e - 16) (Owned ([] : List UInt8).length en.data.regs.SP.toBitVec ⋆ Rc)
          (addr pr 35) en.data st.data ∧ SdMres en.data st.data) en := by
  obtain ⟨md, pc⟩ := en
  obtain ⟨hpc, -, -, hkp⟩ := hc
  simp only at hpc hargs
  subst hpc
  have hmdC : md.regs.SP.toBitVec = C := by rw [hkp.sp]; exact hsC
  have hx0' : md.regs.X0 = n.toUInt64 := (hkp.xreg (r := .X0) (by simp)).trans hx0
  have h29' : md.regs.X29 = s.regs.X29 := hkp.xreg (r := .X29) (by simp)
  have hpa : md.pauth = t.pauth := hkp.pauth.trans hkk
  have hFC := sd_dynFp_toNat pr (E := C) (by omega)
  have hFE := sd_dynFp_toNat pr (E := t.regs.SP.toBitVec) (by omega)
  have hFC' : (dynFp exsCfg.cfg C).toNat = C.toNat - 16 := by rw [← sd_dynFp' pr]; exact hFC
  have hFE' : (dynFp exsCfg.cfg t.regs.SP.toBitVec).toNat = t.regs.SP.toBitVec.toNat - 16 := by
    rw [← sd_dynFp' pr]; exact hFE
  have hcallE : AAPCS64.Call (stackNeed (sdCfg pr).cfg (e - 48) md) Rc (addr pr 35) md := by
    rw [sd_stackNeed, show 32 + (e - 48) = e - 16 by omega]
    have h := hargs
    rw [show (Eq (([] : List UInt8).At md.regs.SP.toBitVec) : Mem 64 → Prop) = emp from
      args_nil _, emp_sep] at h
    exact h
  have hready' : PacReady (sdCfg pr).cfg md (addr pr 35) := fun hp => by
    obtain ⟨h1, -, h3⟩ := hready hp
    rw [hpa]
    exact ⟨h1, hsig, h3⟩
  have hG := hIH (e - 48) (by omega) Rc (addr pr 35) md hx0' (by rw [hmdC]; omega) hcallE
    hready' (hpa ▸ hsig) (sd_notFrame35 pr)
  rw [hmdC] at hG
  have hG' := hG.withPost
  refine hG'.weaken ?_ ?_
  · rintro u ⟨⟨⟨hseg, hnt⟩, hk, hsp, hfp⟩, hpost⟩
    rw [hmdC] at hsp hfp
    obtain ⟨hcells, hkR⟩ := hRc u hk
    refine ⟨⟨⟨hcells, hkR, ?_, fun hlt hin => ?_⟩, fun h29 hin => ?_, sdSeg_aligned hseg⟩,
      fun hnr hst => ?_⟩
    · rcases hsp with h | h
      · exact .inl (by omega)
      · exact .inr h
    · obtain ⟨-, -, ⟨-, hsv, -⟩, -⟩ := hpost (hfp (by omega) hin)
      have : u.data.regs.X29.toBitVec = dynFp (sdCfg pr).cfg t.regs.SP.toBitVec := by
        rw [hsv.2.2.2.2.2.2.2.2.2.2, h29']; exact hx29
      rw [this, sd_dynFp'] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
    · exact hfp (by rw [h29, ← sd_dynFp', hFC, hFE]; omega) hin
    · -- Before its return, the callee is not the caller's stop.
      rcases hst with ⟨⟨j, hj, hpc⟩, h29⟩ | ⟨hpc, hspE⟩ | ⟨i, hi, hpc⟩
      · rw [sd_exits, List.mem_singleton] at hj
        subst hj
        refine hnr (hfp (by rw [h29, ← sd_dynFp', hFC, hFE]; omega) ?_)
        rw [sdIn_iff, hpc, sd_headLen]
        exact ⟨41, by simp, rfl⟩
      · rcases hsp with h | h
        · rw [hspE] at h; omega
        · exact hra (hpc ▸ h)
      · exact hnt ⟨⟨i, hi, hpc⟩, hnr⟩
  · rintro u - ⟨hr, hsa, hRet, hkk'⟩
    refine ⟨hr, hsa, ?_, hkk' (sd_isSome pr)⟩
    rw [sd_stackNeed, show 32 + (e - 48) = e - 16 by omega] at hRet
    simp only [List.length_nil, Owned.zero, emp_sep]
    exact hRet

/-- **The recursive call's callee, as the call rule asks** (`CalleeAtD`): `sd_callee`, its stop
widened to the caller's. -/
theorem sd_calleeAt [PACFunction] (M : LinkModel) (pr : PacRet) {n : Nat}
    (hIH : SdContract M pr n) {e : Nat} (he : 48 * (n + 1) + 16 ≤ e) {Rt : Mem 64 → Prop}
    {ra : Int64} {t : MachineData} (hroom : 32 + e ≤ t.regs.SP.toBitVec.toNat)
    (hready : PacReady (sdCfg pr).cfg t ra) (hsig : Pac.Signable t.pauth (addr pr 35))
    (hra : ¬FrameCode pr ra) {s0 s : MachineData}
    {C : BitVec 64} (hsC : s.regs.SP.toBitVec = C) (hC : C.toNat + 48 = t.regs.SP.toBitVec.toNat)
    (hx0 : s.regs.X0 = n.toUInt64) (hkk : s.pauth = t.pauth)
    (hx29 : s.regs.X29.toBitVec = dynFp (sdCfg pr).cfg t.regs.SP.toBitVec)
    {Rc : Mem 64 → Prop}
    (hRc : ∀ u, KeepsF Rc u → UnwindCells (sdCfg pr).cfg (sdLr pr ra t) t u.data ∧ KeepsF Rt u)
    {en : MachineState} (hc : Called (addr pr 0) (addr pr 35) s en) :
    CalleeAtD M.resolver (sdX pr) (addr pr 35) C (dynFp (sdCfg pr).cfg t.regs.SP.toBitVec)
      (e - 16) [] Rc Rc (sdBodyStop pr ra t)
      (fun u => UnwindCells (sdCfg pr).cfg (sdLr pr ra t) t u.data ∧ sdJb pr Rt t s0 u)
      (fun u => sdIn pr u.pc) SdMres en := fun hargs => by
  have h := sd_callee M pr hIH he hroom hready hsig hra (s0 := s0) hsC hC hx0 hkk hx29 hRc hc
    hargs
  exact (h.stopOr fun tr u hr hnr => (h.safe.inv tr u hr).2 hnr).weaken (fun _ h => h.1)
    fun _ _ h => h

/-! ## The guard and the call site -/

theorem sd_get31 (pr : PacRet) : (sdUnit pr sdOff)[31]? = some (.instr ⟨.W64,
    .CBZ (.low (.reg .X0) .W64) (.label ".Lrel")⟩) := by
  cases pr <;> rfl

/-- `cbz x0` taken: to the label `.Lrel`, `addr pr 35`. -/
theorem sd_cbz_taken [PACFunction] (pr : PacRet) (Rs : SymbolResolver) (s : MachineData)
    (h : s.regs.X0 = 0) :
    @step1 _ Rs (sdUnit pr sdOff).toExecutable ⟨s, addr pr 31⟩ (· = ⟨s, addr pr 35⟩) := by
  rw [Step.step1_at Rs (sd_get31 pr), Interp.cbz]
  have h0 : s.regs.getRegOrZr (.low (.reg .X0) .W64) = 0 := by
    simp only [getRegOrZr_low_reg, RegWidth.bits, BitVec.setWidth_eq]
    show s.regs.X0.toBitVec = 0
    rw [h]; rfl
  simp only [h0, ite_true, Kraken.Effects.All]
  congr 1
  simp only [ConstExpr.evalBranchTarget, ConstExpr.interp!]
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (p := sdUnit pr sdOff)
    (k := 34) (by cases pr <;> decide +kernel))]
  cases pr <;> decide +kernel

/-- `cbz x0` not taken. -/
theorem sd_cbz_not [PACFunction] (pr : PacRet) (Rs : SymbolResolver) (s : MachineData)
    (h : s.regs.X0 ≠ 0) : StepTo Rs (sdUnit pr sdOff) 31 s s := by
  show step1 _ _ _
  rw [Step.step1_at Rs (sd_get31 pr), Interp.cbz]
  have h0 : s.regs.getRegOrZr (.low (.reg .X0) .W64) ≠ 0 := by
    simp only [getRegOrZr_low_reg, RegWidth.bits, BitVec.setWidth_eq]
    intro h'
    exact h (UInt64.toBitVec_inj.mp h')
  simp only [h0, ite_false, Kraken.Effects.All]

/-- `sub x0, x0, #1`. -/
theorem sd_sub [PACFunction] (pr : PacRet) (Rs : SymbolResolver) (s : MachineData) {n : Nat}
    (h : s.regs.X0 = (n + 1).toUInt64) :
    StepTo Rs (sdUnit pr sdOff) 32 s
      { s with regs := s.regs.setXReg .X0 n.toUInt64.toBitVec } := by
  have := subImm_step (R := Rs) (p := sdUnit pr sdOff) (k := 32) (s := s) (d := xs .X0)
    (src := xs .X0) (n := 1) (hi := false) (by decide) (by cases pr <;> rfl)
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

theorem sd_site (M : LinkModel) (pr : PacRet) :
    M.Call26At rdNull rdT (addr pr 33) rdName sdOff := by
  rw [sd_addr33]
  refine ⟨0x4000, ?_, by decide, by decide⟩
  simp [LinkModel.relocSym, Encode.RelocKind.veneered, Encode.RelocKind.targetClass]

/-! ## The body's frame -/

/-- The body's invariant, from the body start `s`: aligned, `BodyInvPD` and `Jb`. -/
abbrev sdBI [PACFunction] (M : LinkModel) (pr : PacRet) (e : Nat) (Rt : Mem 64 → Prop)
    (ra : Int64) (t s : MachineData) (u : MachineState) : Prop :=
  SpAligned u.data ∧ sdI M pr e (sdLr pr ra t) t u ∧ sdJb pr Rt t s u

theorem sd_bodySp_lt (pr : PacRet) {t : MachineData} (h : 32 ≤ t.regs.SP.toBitVec.toNat) :
    ((geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec).toNat < t.regs.SP.toBitVec.toNat :=
  bodySp_lt (by rw [sd_N]; decide) (by rw [sd_N]; exact h)

theorem sd_bodySp_toNat (pr : PacRet) {t : MachineData} (h : 32 ≤ t.regs.SP.toBitVec.toNat) :
    ((geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec).toNat =
      t.regs.SP.toBitVec.toNat - 32 := by
  have := (dyn_geometry (sd_dynamic pr) (by rw [sd_cfgN]; exact h)).1
  rw [sd_cfgN] at this
  exact this

/-- **The body's invariant and stop meet `BodyFrame`**, as `rd_fn`'s. -/
theorem sd_frame [PACFunction] (M : LinkModel) (pr : PacRet) {e : Nat} {Rt : Mem 64 → Prop}
    {ra : Int64} {t : MachineData} (s : MachineData) (hroom : 32 + e ≤ t.regs.SP.toBitVec.toNat) :
    BodyFrame (sdCfg pr) rdParts [] (sdFl pr sdOff) [] M.resolver e Rt (sdLr pr ra t) t
      (sdBI M pr e Rt ra t s) (sdBodyStop pr ra t) where
  inv u hu hx29 ha hr hc hb := by
    have hB := sd_bodySp_lt pr (t := t) (by omega)
    refine ⟨ha, bodyInvPD_of_cells (sd_dynamic pr) hu.1 hr ?_ ?_, hu.2,
      .inl (by have := hr.2; omega), fun hlt => ?_⟩
    · show ¬CallAt (sdUnit pr sdOff).toExecutable u
      rw [← sdW_exe]; exact hc
    · show ¬BrAt (sdUnit pr sdOff).toExecutable u
      rw [← sdW_exe]; exact hb
    · rw [hx29, sd_dynFp'] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
  stop u hr h := by
    rcases h with ⟨⟨j, hj, hpc⟩, -⟩ | ⟨-, hsp⟩ | ⟨i, hi, hpc⟩
    · exact ⟨j, .inl hj, by rw [hpc, addrW]⟩
    · have hB := sd_bodySp_lt pr (t := t) (by omega)
      have := hr.2
      rw [hsp] at this
      omega
    · exact ⟨i, .inr hi, by rw [hpc, addrW]⟩

/-- **Not the body's stop**: below the entry's `sp`, away from the exit and the traps. -/
theorem sd_notStop {pr : PacRet} {ra : Int64} {t : MachineData} {u : MachineState}
    (hsp : u.data.regs.SP.toBitVec.toNat < t.regs.SP.toBitVec.toNat)
    (hpc : u.pc ≠ addr pr 14 ∧ u.pc ≠ addr pr 38 ∧ u.pc ≠ addr pr 41) :
    ¬sdBodyStop pr ra t u := by
  rintro (⟨⟨j, hj, hpc'⟩, -⟩ | ⟨-, hsp'⟩ | ⟨i, hi, hpc'⟩)
  · rw [sd_exits, List.mem_singleton] at hj
    subst hj
    rw [sd_headLen] at hpc'
    exact hpc.2.2 hpc'
  · rw [hsp'] at hsp; omega
  · rw [sd_headLen] at hpc'
    rcases sd_traps pr hi with rfl | rfl
    · exact hpc.1 hpc'
    · exact hpc.2.1 hpc'

/-! ## The body up to the guard -/

/-- **The guard's state** (`addr pr 31`), after `mark 0` and the allocation of 16 bytes, from the
body start `s`, as `rd_fn`'s, with the keys as at `s`. -/
abbrev SdF [PACFunction] (pr : PacRet) (e : Nat) (Rt : Mem 64 → Prop) (ra : Int64)
    (t s : MachineData) (st : MachineState) : Prop :=
  let B := (geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec
  st.pc = addr pr 31 ∧ ∃ (gh : DynGhost) (L : Mem 64 → Prop),
    FrameInvD (sdCfg pr).cfg e L (Owned (geometry (sdCfg pr).cfg).out (dynSp B gh.blocks)) Rt
      (sdLr pr ra t) gh t st.data ∧ gh.marks[0]? = some (0, s.regs.SP) ∧
      (dynSp B gh.blocks).toNat + 48 = t.regs.SP.toBitVec.toNat ∧
      st.data.regs.X0 = s.regs.X0 ∧ st.data.pauth = s.pauth

/-- The body's locals: the mark slot's 8 bytes and the other 8. -/
theorem sd_locals (pr : PacRet) (E : BitVec 64) (m : Mem 64)
    (hm : Owned ((geometry (sdCfg pr).cfg).A_b - (geometry (sdCfg pr).cfg).out)
      ((geometry (sdCfg pr).cfg).bodySp E + .ofNat 64 (geometry (sdCfg pr).cfg).out) m) :
    (Owned 8 ((geometry (sdCfg pr).cfg).markAddr E 0) ⋆
      Owned 8 ((geometry (sdCfg pr).cfg).markAddr E 0 + .ofNat 64 8)) m := by
  have hA : (geometry (sdCfg pr).cfg).markAddr E 0 =
      (geometry (sdCfg pr).cfg).bodySp E + .ofNat 64 0 := by
    simp only [Geometry.markAddr, Geometry.bodyAddr]
    rw [show (geometry (sdCfg pr).cfg).bodyBase = 0 by cases pr <;> rfl,
      show (geometry (sdCfg pr).cfg).slotOff 0 = 0 by cases pr <;> rfl]
    simp
  have hAb : (geometry (sdCfg pr).cfg).A_b - (geometry (sdCfg pr).cfg).out = 8 + 8 := by
    cases pr <;> rfl
  have hout : (geometry (sdCfg pr).cfg).bodySp E + .ofNat 64 (geometry (sdCfg pr).cfg).out =
      (geometry (sdCfg pr).cfg).bodySp E + .ofNat 64 0 := by
    cases pr <;> rfl
  rw [hA, ← Owned.split 8 8 _ (by decide)]
  rw [hAb, hout] at hm
  exact hm

/-- The body's first index: 5 (the signing instruction and the 4-instruction frame entry). -/
theorem sd_bodyStart (pr : PacRet) :
    ([] : Code).length + headLen (sdCfg pr) + (bodyProg (sdCfg pr) []).length = 5 := by
  cases pr <;> rfl

/-- **The body up to the guard**: `mark 0` (`body_mark`), then the allocation of 16 bytes
(`body_dynAlloc`), which does not trap, with `I` at each state, to the guard's state (`SdF`). -/
theorem sd_pre [PACFunction] (M : LinkModel) (pr : PacRet) {e : Nat} {Rt : Mem 64 → Prop}
    {ra : Int64} {t : MachineData} {I stop : MachineState → Prop}
    (hB : BodyFrame (sdCfg pr) rdParts [] (sdFl pr sdOff) [] M.resolver e Rt (sdLr pr ra t) t I
      stop) (he : 16 ≤ e)
    {s : MachineData} (hinv : FrameInv (sdCfg pr).cfg e Rt (sdLr pr ra t) t s) :
    Always I (gstepUntil (alignedMachine M.resolver) SpAligned (sdX pr) stop)
      (SdF pr e Rt ra t s) ⟨s, addr pr 5⟩ := by
  have hD0 := FrameInv.toD (sd_dynamic pr) hinv
  have hroom := hD0.2.2.1
  have hN0 : (sdCfg pr).cfg.N ≤ t.regs.SP.toBitVec.toNat := by
    simp only [geometry_N] at hroom; omega
  obtain ⟨hBv, -, -⟩ := dyn_geometry (sd_dynamic pr) hN0
  have hNv : (sdCfg pr).cfg.N = 32 := sd_cfgN pr
  have hBa := hD0.bodySp_aligned
  have hpad : (sdCfg pr).cfg.outPad = 0 := by cases pr <;> rfl
  have hreal : (sdCfg pr).cfg.realignMax = 0 := sd_realign pr
  simp only [geometry_N, hNv, hreal] at hroom
  rw [hNv] at hBv
  -- The locals: the mark slot's 8 bytes and the other 8.
  have hD := FrameInvD.mono_locals hD0 (sd_locals pr t.regs.SP.toBitVec)
  have hW : Always I (gstepUntil (alignedMachine M.resolver) SpAligned
      (sdW pr).toExecutable stop) (SdF pr e Rt ra t s)
      ⟨s, (sdW pr).toExecutable.addrOf (([] : Code).length + headLen (sdCfg pr) +
        (bodyProg (sdCfg pr) []).length)⟩ := by
    refine body_mark (lW := sdWLayout pr) (pre := []) hB (sd_linked pr sdOff) rfl (sd_mark pr)
      hD fun s1 hF1 hag1 _ => ?_
    rw [show ([] : Code).length + headLen (sdCfg pr) + (bodyProg (sdCfg pr) []).length +
      exsMark.prog.length = ([] : Code).length + headLen (sdCfg pr) +
        (bodyProg (sdCfg pr) [.mark 0 exsMark]).length by cases pr <;> rfl]
    refine body_dynAlloc (lW := sdWLayout pr) (pre := [.mark 0 exsMark]) hB (sd_linked pr sdOff)
      rfl (sd_a1 pr) (.ofNat 64 16) hF1 rfl ?_ (by rw [hpad]; exact Nat.zero_le _) ?_
      fun s2 hF2 hoc2 _ => ?_
    · show 16 ≤ ((geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec).toNat
      omega
    · show _ ≤ (dynTarget ((geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec) _ _ _).toNat
      rw [dynTarget_toNat _ _ _ _ (by rw [hpad]; exact Nat.zero_le _),
        dynBlock_toNat _ _ (by decide), hpad, BitVec.toNat_sub]
      simp only [alignDown, BitVec.toNat_ofNat, show (2 : Nat) ^ max 4 4 = 16 from rfl]
      generalize ((geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec).toNat = b at *
      omega
    rw [show ([] : Code).length + headLen (sdCfg pr) +
      (bodyProg (sdCfg pr) [.mark 0 exsMark]).length + exsA1.prog.length = 31 by
        cases pr <;> rfl]
    have hT := dynSp_allocFrom (B := (geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec)
      (gh := ({} : DynGhost).mark 0 s.regs.SP)
      (T := dynTarget ((geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec) (.ofNat 64 16)
        (max 4 4) (sdCfg pr).cfg.outPad)
      (o := (geometry (sdCfg pr).cfg).out)
      (Out := Owned (geometry (sdCfg pr).cfg).out
        ((geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec))
      rfl
    have hi : (sdW pr)[31]? = some (.instr ⟨.W64, .CBZ (.low (.reg .X0) .W64)
        (.label ".Lrel")⟩) := by cases pr <;> rfl
    refine .done _ ⟨hB.inv _ hF2.frameMem hF2.x29_dynFp hF2.sp_aligned hF2.inReserve
      (not_callAt_of_instr hi rfl s2) (not_brAt_of_instr hi rfl s2), by rw [addrW], _, _,
      by rw [hT]; exact hF2, by simp [DynGhost.mark], ?_, ?_, ?_⟩
    · rw [hT, dynTarget_toNat _ _ _ _ (by rw [hpad]; exact Nat.zero_le _),
        dynBlock_toNat _ _ (by decide), hpad, BitVec.toNat_sub]
      simp only [alignDown, BitVec.toNat_ofNat, show (2 : Nat) ^ max 4 4 = 16 from rfl]
      generalize ((geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec).toNat = b at *
      omega
    · show s2.regs.getXReg .X0 = s.regs.getXReg .X0
      rw [hoc2.2.1 .X0 (by simp [(dynAlloc_ok (sd_a1 pr)).2.1, dynClobbers]),
        hag1.1 .X0 (by simp [markClobbers])]
    · exact hoc2.2.2.2.2.2.2.1.trans hag1.2.2.2.2.2.1
  rw [sd_bodyStart pr, sdW_exe] at hW
  exact hW

/-! ## From `.Lrel` to the exit -/

/-- The release's first index: 35 (`.Lrel`). -/
theorem sd_contStart (pr : PacRet) :
    ([] : Code).length + headLen (sdCfg pr) + (bodyProg (sdCfg pr)
      [.mark 0 exsMark, .dynAlloc (.imm 16) .X9 ".La" 4 exsA1, .code rdCall]).length = 35 := by
  cases pr <;> rfl

/-- **From `.Lrel` (`addr pr 35`) to the exit**: `release 0` to the live mark in slot 0
(`body_release`), then the exit (`body_exit`), with `I` at each state and the keys kept. -/
theorem sd_cont [PACFunction] (M : LinkModel) (pr : PacRet) {e : Nat} {Rt : Mem 64 → Prop}
    {ra : Int64} {t : MachineData} {I stop : MachineState → Prop}
    (hB : BodyFrame (sdCfg pr) rdParts [] (sdFl pr sdOff) [] M.resolver e Rt (sdLr pr ra t) t I
      stop)
    (hstop : ∀ st, sdAtExit pr t st → stop st) {u : MachineData} {L Out : Mem 64 → Prop}
    {gh : DynGhost} {v : UInt64}
    (hF : FrameInvD (sdCfg pr).cfg e L Out Rt (sdLr pr ra t) gh t u)
    (hm : gh.marks[0]? = some (0, v)) (hpa : u.pauth = t.pauth) :
    Guarantee machine M.resolver (sdX pr) stop (fun st => SpAligned st.data ∧ I st)
      (SdPost pr e Rt ra t) ⟨u, addr pr 35⟩ := by
  have h36 : 36 ∈ exits (sdCfg pr) rdParts := by rw [sd_exits]; simp
  have hW : Always I (gstepUntil (alignedMachine M.resolver) SpAligned
      (sdW pr).toExecutable stop)
      (fun st => sdAtExit pr t st ∧
        (∃ L Out gh, FrameInvD (sdCfg pr).cfg e L Out Rt (sdLr pr ra t) gh t st.data) ∧
        SpAligned st.data ∧ st.data.pauth = t.pauth)
      ⟨u, (sdW pr).toExecutable.addrOf (([] : Code).length + headLen (sdCfg pr) +
        (bodyProg (sdCfg pr) [.mark 0 exsMark, .dynAlloc (.imm 16) .X9 ".La" 4 exsA1,
          .code rdCall]).length)⟩ := by
    refine body_release (lW := sdWLayout pr) (post := []) hB (sd_linked pr sdOff) rfl (sd_r1 pr)
      hm hF fun u3 hF3 hoc _ => ?_
    rw [show ([] : Code).length + headLen (sdCfg pr) + (bodyProg (sdCfg pr)
      [.mark 0 exsMark, .dynAlloc (.imm 16) .X9 ".La" 4 exsA1, .code rdCall]).length +
        exsR1.prog.length = ([] : Code).length + headLen (sdCfg pr) + 36 by cases pr <;> rfl]
    exact body_exit (lW := sdWLayout pr) hB (sd_dynamic pr) (sd_linked pr sdOff) h36
      hF3.frameMem hF3.x29_dynFp hF3.sp_aligned hF3.inReserve
      ⟨⟨⟨36, h36, by rw [addrW]⟩, hF3.x29_dynFp⟩, ⟨_, _, _, hF3⟩, hF3.sp_aligned,
        hoc.2.2.2.2.2.2.1.trans hpa⟩
  rw [sd_contStart pr, sdW_exe] at hW
  exact Always.toRaw hW fun st _ hq =>
    ⟨hstop st hq.1, hq.2.2.1, .inl ⟨hq.1, hq.2.1, trivial, fun _ => hq.2.2.2⟩⟩

/-! ## The body at depth 0 -/

/-- The guard's states are not a stop. -/
theorem sd_notStop_guard [PACFunction] {pr : PacRet} {e : Nat} {Rt : Mem 64 → Prop}
    {ra : Int64} {t s : MachineData} {st : MachineState} (h : SdF pr e Rt ra t s st) {k : Nat}
    (hk : k = 31 ∨ k = 32 ∨ k = 33) (u : MachineData) (hu : u.regs.SP = st.data.regs.SP) :
    ¬sdBodyStop pr ra t ⟨u, addr pr k⟩ := by
  obtain ⟨-, gh, L, hF, -, hC, -⟩ := h
  refine sd_notStop ?_ ?_
  · show u.regs.SP.toBitVec.toNat < _
    rw [hu, hF.2.2.2.1]; omega
  · have : ∀ k ∈ [31, 32, 33],
        addr pr k ≠ addr pr 14 ∧ addr pr k ≠ addr pr 38 ∧ addr pr k ≠ addr pr 41 := by
      cases pr <;> decide +kernel
    exact this k (by rcases hk with rfl | rfl | rfl <;> simp)

/-- **The body at depth 0**: to the guard, where `cbz` is taken, then the release and the exit,
with the keys of the body start (`KeysKept`) to the exit. -/
theorem sd_body0 [PACFunction] (M : LinkModel) (pr : PacRet) : SdBodyOK M pr 0 := by
  intro e he Rt ra t hx0 hroom _ _ _ _ s hs hsa _ hkk
  rw [List.length_nil, sd_headLen, Nat.zero_add]
  have hB := sd_frame M pr (Rt := Rt) (ra := ra) s hroom
  have hpre := sd_pre M pr hB (by omega) hs
  refine (Guarantee.always_then (M := machine) (J := fun _ st => sdBI M pr e Rt ra t s st)
    (Q := fun _ st => SdPost pr e Rt ra t st) gstepUntil_raw hpre fun m hI hFm => ?_).weaken
    (fun st h => h.elim id fun ⟨_, _, _, h⟩ => h) fun st _ ⟨_, _, _, h⟩ => h
  obtain ⟨md, pc⟩ := m
  have hF' := hFm
  obtain ⟨hpc, gh, L, hF, hmk, -, hx, hpa⟩ := hF'
  simp only at hpc hx hpa
  subst hpc
  have hx0' : md.regs.X0 = 0 := hx.trans (hsa.1.trans hx0)
  have hc := sd_cont M pr hB (fun st h => .inl h) hF hmk (hpa.trans (hkk (sd_isSome pr)))
  have hch := Guarantee.chain_then (M := machine) (R := M.resolver) (e := sdX pr)
    (stop := sdBodyStop pr ra t) (n := 1)
    (c := fun i : Nat => if i = 0 then (⟨md, addr pr 31⟩ : MachineState) else ⟨md, addr pr 35⟩)
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact ⟨sd_notStop_guard hFm (.inl rfl) md rfl, sd_cbz_taken pr M.resolver md hx0'⟩) hc
  refine hch.weaken ?_ fun _ _ h => h
  rintro u (⟨i, hi, rfl⟩ | h)
  · obtain rfl : i = 0 := by omega
    exact hI
  · exact h.2

/-! ## The body at depth `n + 1`: the recursive call -/

/-- The body's invariant at a state in `FrameInvD` with no call and no `br`. -/
theorem sd_BI_of [PACFunction] (M : LinkModel) (pr : PacRet) {e : Nat} {Rt : Mem 64 → Prop}
    {ra : Int64} {t s : MachineData} {u : MachineState} {L Out : Mem 64 → Prop} {gh : DynGhost}
    (hF : FrameInvD (sdCfg pr).cfg e L Out Rt (sdLr pr ra t) gh t u.data)
    (hroom : 32 + e ≤ t.regs.SP.toBitVec.toNat) (hc : ¬CallAt (sdX pr) u)
    (hb : ¬BrAt (sdX pr) u) : sdBI M pr e Rt ra t s u := by
  have hB := sd_bodySp_lt pr (t := t) (by omega)
  have := hF.inReserve.2
  refine ⟨hF.sp_aligned, bodyInvPD_of_cells (sd_dynamic pr) hF.unwindCells hF.inReserve hc hb,
    hF.frameMem.2, .inl (by omega), fun hlt => ?_⟩
  rw [hF.x29_dynFp, sd_dynFp'] at hlt
  exact absurd hlt (Nat.lt_irrefl _)

/-- The `sub` at index 32 and the `bl` at 33. -/
theorem sd_get32 (pr : PacRet) :
    (sdUnit pr sdOff)[32]? = some (subImm (xs .X0) (xs .X0) 1 false) := by
  cases pr <;> rfl

theorem sd_get33 (pr : PacRet) :
    (sdUnit pr sdOff)[33]? = some (.instr ⟨.W64, .BL (.int64 sdOff)⟩) := by
  cases pr <;> rfl

/-- **The body at depth `n + 1`**, from the contract at depth `n`, as `rd_fn`'s: to the guard,
where `cbz` falls through and `sub` makes `x0 = n`; then the call rule at the `bl`
(`body_callP`), whose callee is the function at depth `n` (`sd_calleeAt`, and `sd_callee` for
the `bl`'s valid entry), with the block live across the call and the keys kept by the callee
(`SdMres`); then, from the return, the release and the exit (`sd_cont`). -/
theorem sd_bodyStep [PACFunction] (M : LinkModel) (pr : PacRet)
    (hval : M.addrValue rdNull rdName = some (addr pr 0)) {n : Nat}
    (hIH : SdContract M pr n) : SdBodyOK M pr (n + 1) := by
  intro e he Rt ra t hx0 hroom _ hready hsig hra s hs hsa _ hkk
  rw [List.length_nil, sd_headLen, Nat.zero_add]
  have hB := sd_frame M pr (Rt := Rt) (ra := ra) s hroom
  have hpre := sd_pre M pr hB (by omega) hs
  refine (Guarantee.always_then (M := machine) (J := fun _ st => sdBI M pr e Rt ra t s st)
    (Q := fun _ st => SdPost pr e Rt ra t st) gstepUntil_raw hpre fun m hI hFm => ?_).weaken
    (fun st h => h.elim id fun ⟨_, _, _, h⟩ => h) fun st _ ⟨_, _, _, h⟩ => h
  obtain ⟨md, pc⟩ := m
  have hF' := hFm
  obtain ⟨hpc, gh, L, hF, hmk, hC, hx, hpa⟩ := hF'
  simp only at hpc hx hpa
  subst hpc
  have hF : FrameInvD (sdCfg pr).cfg e L (Owned (geometry (sdCfg pr).cfg).out
      (dynSp ((geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec) gh.blocks)) Rt
      (sdLr pr ra t) gh t md := hF
  have hpaT : md.pauth = t.pauth := hpa.trans (hkk (sd_isSome pr))
  have hn : n + 1 < 2 ^ 64 := by have := t.regs.SP.toBitVec.isLt; omega
  have hsx : md.regs.X0 = (n + 1).toUInt64 := hx.trans (hsa.1.trans hx0)
  have hne : md.regs.X0 ≠ 0 := by
    rw [hsx]
    intro h
    have := congrArg UInt64.toNat h
    simp [Nat.toUInt64] at this
    omega
  let md' : MachineData := { md with regs := md.regs.setXReg .X0 n.toUInt64.toBitVec }
  have hF₁ : FrameInvD (sdCfg pr).cfg e L (Owned (geometry (sdCfg pr).cfg).out
      (dynSp ((geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec) gh.blocks)) Rt
      (sdLr pr ra t) gh t md' :=
    A64DynRecursionTests.FrameInvD.setX0 hF n.toUInt64.toBitVec
  have hpa' : md'.pauth = t.pauth := hpaT
  have hx0₁ : md'.regs.X0 = n.toUInt64 := by
    show (md.regs.setXReg .X0 _).getXReg .X0 = _
    rw [getXReg_setXReg_self]
  have hCsp : md'.regs.SP.toBitVec =
      dynSp ((geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec) gh.blocks := hF₁.2.2.2.1
  have hBv := sd_bodySp_toNat pr (t := t) (by omega)
  have hBC : ((geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec).toNat -
      (dynSp ((geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec) gh.blocks).toNat = 16 := by
    omega
  have hx29 := hF₁.x29_dynFp
  have hBlt := sd_bodySp_lt pr (t := t) (by omega)
  -- The callee's rest: the caller's frame parts, locals, blocks, outgoing area and rest.
  have hout : (Args [] (dynSp ((geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec) gh.blocks) ⋆
      Owned (geometry (sdCfg pr).cfg).out
        (dynSp ((geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec) gh.blocks) :
          Mem 64 → Prop) =
      Owned (geometry (sdCfg pr).cfg).out
        (dynSp ((geometry (sdCfg pr).cfg).bodySp t.regs.SP.toBitVec) gh.blocks) := by
    rw [args_nil, emp_sep]
  have hFa := hout ▸ hF₁
  -- The `bl` enters a valid callee: the function at depth `n`.
  have hEV : EntersValidCalleePD M.resolver (sdX pr) (sdCfg pr).cfg
      (dynFp (sdCfg pr).cfg t.regs.SP.toBitVec) (· = addr pr 0)
      (UnwindCells (sdCfg pr).cfg (sdLr pr ra t) t) (fun _ st => sdIn pr st.pc)
      ⟨md', addr pr 33⟩ := by
    refine EntersValidCalleePD.of_bl M.resolver (W := sdUnit pr sdOff) (k := 33) (off := sdOff)
      (sd_get33 pr) hF₁.sp_aligned (sd_off pr) (by cases pr <;> decide +kernel) ?_
    rw [show (sdUnit pr sdOff).toExecutable.addrOf (33 + 1) = addr pr 35 by
      cases pr <;> decide +kernel, sd_off, hCsp]
    let en : MachineData := { md' with regs := md'.regs.setXReg .X30 (addr pr 35).toBitVec }
    have hkp : Keeps [.X16, .X17, .X30] md' en :=
      Keeps.setXReg [.X16, .X17, .X30] md' (r := .X30) (by simp) _
    have h30 : en.regs.getXReg .X30 = (addr pr 35).toUInt64 := by
      show (md'.regs.setXReg .X30 _).getXReg .X30 = _
      rw [getXReg_setXReg_self]; rfl
    have hc : Called (addr pr 0) (addr pr 35) md' ⟨en, addr pr 0⟩ :=
      ⟨rfl, by cases pr <;> decide +kernel, h30, hkp⟩
    have hargs := FrameInvD.callArgs hFa hkp h30
    dsimp only at hargs
    rw [hBC] at hargs
    refine (sd_callee M pr hIH he hroom hready hsig hra (s0 := s) hCsp hC hx0₁ hpa' hx29
      (fun u h => sd_cells h) hc hargs).weaken (fun _ h => ⟨h.1.1.1, h.1.2.1, h.1.2.2⟩)
        fun _ _ h => ⟨h.1, h.2.1, h.2.2.1.2.1, fun _ => h.2.2.2⟩
  -- The body's invariant at the `bl`.
  have hI33 : sdI M pr e (sdLr pr ra t) t ⟨md', addr pr 33⟩ := by
    intro _ hfp
    refine ⟨⟨hF₁.unwindCells, fun hr => ?_, fun f hf => ?_⟩, hF₁.inReserve, fun _ => hEV,
      fun h => absurd h (not_brAt_of_instr (sd_get33 pr) rfl md')⟩
    · rw [geometry_record, (sdCfg pr).cfg.dynamic_record (sd_dynamic pr)] at hr; cases hr
    · rw [dyn_fpToCfa (sd_dynamic pr)] at hf; cases hf; exact hfp
  have hK33 : sdJb pr Rt t s ⟨md', addr pr 33⟩ :=
    ⟨hF₁.frameMem.2, .inl (by
      show md'.regs.SP.toBitVec.toNat ≤ _
      have := hF₁.inReserve.2; omega), fun hlt => by
      rw [hx29, sd_dynFp'] at hlt; exact absurd hlt (Nat.lt_irrefl _)⟩
  -- The call rule at the `bl`, then the release and the exit from the return.
  have hcp := body_callP (cfg := (sdCfg pr).cfg) (sym := rdName) (skip := ".Lskip")
    (off := sdOff) (before := sdBefore pr) (rest := sdRest pr) (M := M) (null := rdNull)
    (a := addr pr 0) (T := rdT) (e := e) (L := L) (L' := L) (R := Rt) (R' := Rt)
    (ra := sdLr pr ra t) (gh := gh) (bs' := gh.blocks) (t := t) (s := md')
    (Stop := sdBodyStop pr ra t) (Own := fun u => sdIn pr u.pc) (K := fun u => sdJb pr Rt t s u)
    (Mres := SdMres) (InBody := sdIn pr) (ValidEntry := (· = addr pr 0))
    (OwnF := fun _ _ st => sdIn pr st.pc) (Targets := sdTargets pr)
    (Jk := fun _ u => SpAligned u.data ∧ sdBI M pr e Rt ra t s u)
    (Qk := fun _ st => SdPost pr e Rt ra t st)
  dsimp only at hcp
  rw [show (callUnit (sdBefore pr) .nonPic false rdName ".Lskip" sdOff
      (sdRest pr)).toExecutable.addrOf (sdBefore pr).length + callBytes .nonPic false =
        addr pr 35 by cases pr <;> decide +kernel,
    show (callUnit (sdBefore pr) .nonPic false rdName ".Lskip" sdOff
      (sdRest pr)).toExecutable.addrOf (sdBefore pr).length = addr pr 33 by
        cases pr <;> rfl, hBC] at hcp
  have hcall := hcp hF₁ rfl (sd_a64 pr) rfl hval (by cases pr <;> decide +kernel)
    (by cases pr <;> decide +kernel) (sd_site M pr) (sd_off pr) (fun _ h => h) hI33 hK33
    (sd_notStop_guard hFm (.inr (.inr rfl)) md' (SP_setXReg' _ _ _))
    (fun en hc => sd_calleeAt M pr hIH he hroom hready hsig hra (s0 := s) hCsp hC hx0₁ hpa'
      hx29 (fun u h => sd_cells h) hc)
    (fun en m hc hr _ hFm' _ hmr => by
      obtain ⟨mdm, pcm⟩ := m
      obtain ⟨hpcm, -⟩ := hr
      simp only at hpcm
      subst hpcm
      exact sd_cont M pr hB (fun st h => .inl h) hFm' hmk
        (hmr.trans (hc.2.2.2.pauth.trans hpa')))
  -- `cbz` falls through and `sub` makes `x0 = n`, to the `bl`.
  have hch := Guarantee.chain_then (M := machine) (R := M.resolver) (e := sdX pr)
    (stop := sdBodyStop pr ra t) (n := 2)
    (c := fun i : Nat => if i = 0 then (⟨md, addr pr 31⟩ : MachineState) else if i = 1 then
      ⟨md, addr pr 32⟩ else ⟨md', addr pr 33⟩)
    (fun i hi => by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨sd_notStop_guard hFm (.inl rfl) md rfl, sd_cbz_not pr M.resolver md hne⟩
      · exact ⟨sd_notStop_guard hFm (.inr (.inl rfl)) md rfl, sd_sub pr M.resolver md hsx⟩)
    hcall
  refine hch.weaken ?_ fun _ _ ⟨_, _, h⟩ => h
  rintro u (⟨i, hi, rfl⟩ | h | ⟨_, _, h⟩)
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hI
    · exact sd_BI_of M pr hF hroom (not_callAt_of_instr (sd_get32 pr) rfl md)
        (not_brAt_of_instr (sd_get32 pr) rfl md)
  · exact h
  · exact h.2

/-! ## The function, at every depth and under every PAuth state -/

/-- **The signed recursive function with a live block across its call is correct at every
depth** `n`, with either return form, by induction on the call depth: under the link model's
binding of `rd_fn` to its entry, `SdContract n` holds. From every entry with `x0 = n`, a
reservation of `48 n + 16` bytes at least, a PAuth state the frame can sign in, with the
continuation signable, and a return address out of the frame code, every run returns to `ra`
with `AAPCS64.Ret` and the keys kept, never trapping, with `FnSegInvD` (whose prologue is
described from the signed entry, `sdLr`) and `ActInvD` at every state. -/
theorem sd_correct [PACFunction] (M : LinkModel) (pr : PacRet)
    (hval : M.addrValue rdNull rdName = some (addr pr 0)) :
    ∀ n, SdContract M pr n
  | 0 => sd_of_body M pr 0 (sd_body0 M pr)
  | n + 1 => sd_of_body M pr (n + 1) (sd_bodyStep M pr hval (sd_correct M pr hval n))

/-- With FEAT_PAuth absent, the link register is `ra` itself. -/
theorem sd_lr_none [PACFunction] (pr : PacRet) {ra : Int64} {t : MachineData}
    (hpa : t.pauth = none) : sdLr pr ra t = ra := by
  cases pr <;> simp [sdLr, FrameConfig.lr, hpa, Pac.lr]

/-- **With FEAT_PAuth absent** (`pauth = none`: `paciasp` and `autiasp` do nothing), `PacReady`
and the continuation's signability hold for `autiasp; ret`, so the contract asks only the
unsigned premises. (`retaa` needs FEAT_PAuth present: `PacReady` excludes `pauth = none` there;
it does not need key A enabled.) -/
theorem sd_correct_none [PACFunction] (M : LinkModel)
    (hval : M.addrValue rdNull rdName = some (addr .adjacent 0)) (n e : Nat)
    (he : 48 * n + 16 ≤ e) (Rt : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hpa : t.pauth = none) (hx0 : t.regs.X0 = n.toUInt64)
    (hroom : 32 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed (sdCfg .adjacent).cfg e t) Rt ra t)
    (hra : ¬FrameCode .adjacent ra) :
    Guarantee machine M.resolver (sdX .adjacent) (Returned ra t.regs.SP.toBitVec)
      (fun u => (sdSeg M .adjacent e Rt ra t u ∧
          ¬(sdTrapped .adjacent u ∧ ¬Returned ra t.regs.SP.toBitVec u)) ∧
        ActInvD .adjacent Rt ra t u)
      (fun st => Returned ra t.regs.SP.toBitVec st ∧ SpAligned st.data ∧
        AAPCS64.Ret (stackNeed (sdCfg .adjacent).cfg e t) Rt ra t st.data ∧
        st.data.pauth = none)
      ⟨t, addr .adjacent 0⟩ := by
  have h := sd_correct M .adjacent hval n e he Rt ra t hx0 hroom hcall
    (fun _ => by rw [hpa]; exact ⟨trivial, trivial, fun h => absurd h (by decide)⟩)
    (by rw [hpa]; trivial) hra
  exact h.weaken (fun _ h => h) fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, (h.2.2.2 rfl).trans hpa⟩

/-- **With FEAT_PAuth present** (`pauth = some pa`: the record holds `ra` signed with key A and the
entry's `sp`, or `ra` itself when key A is disabled, authenticated by `autiasp` or `retaa`), given
valid address ranges and a signable `ra` and continuation: the contract, with the keys kept at the
return, for both return forms. -/
theorem sd_correct_some [PACFunction] (M : LinkModel) (pr : PacRet)
    (hval : M.addrValue rdNull rdName = some (addr pr 0)) (n e : Nat)
    (he : 48 * n + 16 ≤ e) (Rt : Mem 64 → Prop) (ra : Int64) (t : MachineData) (pa : PAuth)
    (hpa : t.pauth = some pa) (hvr : Pac.ValidRanges (some pa)) (hsra : Pac.Signable (some pa) ra)
    (hcont : Pac.Signable (some pa) (addr pr 35)) (hx0 : t.regs.X0 = n.toUInt64)
    (hroom : 32 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed (sdCfg pr).cfg e t) Rt ra t) (hra : ¬FrameCode pr ra) :
    Guarantee machine M.resolver (sdX pr) (Returned ra t.regs.SP.toBitVec)
      (fun u => (sdSeg M pr e Rt ra t u ∧
          ¬(sdTrapped pr u ∧ ¬Returned ra t.regs.SP.toBitVec u)) ∧ ActInvD pr Rt ra t u)
      (fun st => Returned ra t.regs.SP.toBitVec st ∧ SpAligned st.data ∧
        AAPCS64.Ret (stackNeed (sdCfg pr).cfg e t) Rt ra t st.data ∧
        st.data.pauth = some pa)
      ⟨t, addr pr 0⟩ := by
  have h := sd_correct M pr hval n e he Rt ra t hx0 hroom hcall
    (fun _ => by rw [hpa]; exact ⟨hvr, hsra, fun _ => rfl⟩) (by rw [hpa]; exact hcont) hra
  exact h.weaken (fun _ h => h) fun _ _ h =>
    ⟨h.1, h.2.1, h.2.2.1, (h.2.2.2 (sd_isSome pr)).trans hpa⟩

end A64DynPacRecursionTests
