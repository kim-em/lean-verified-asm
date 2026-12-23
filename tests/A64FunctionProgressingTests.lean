/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Frame.Proof.FunctionP
import AArch64Asm.Frame.Proof.FnStates
import AArch64Asm.Frame.Proof.CallExample
import AArch64Asm.Atomic.Loop
import AArch64Asm.Link.Tls

/-!
# The framed acceptance proof (milestone 20, step 20.14c)

A recursive framed function, `rec_fn`, proved at every depth `n` over raw runs. Its frame has a
record and a frame pointer (`N = 16`). Its body is the three parts `Frame.function` accepts
(`recParts_function`):
* the guard and the call: `cbz x0, .Lrec_base; sub x0, x0, #1; bl rec_fn`;
* `.Lrec_base:` and a local-exec TLS access to `rec_tls`: `mrs x9, tpidr_el0;
  add x9, x9, :tprel_hi12:rec_tls, lsl #12; add x9, x9, :tprel_lo12_nc:rec_tls`;
* an 8-byte sequentially consistent `fetch_add` of `x0` to the object at `[x9]`, a retry block
  (`ldaxr`, `add`, `stlxr`, `cbnz`).

The unit is linked at a fixed AArch64 layout (`0x4000`, the `bl` resolved to the entry), so
every address is a literal.

**The statement** (`rec_correct`): `RecContract n` at every `n`, which is `FunctionContractP`'s
conclusion for this function with every premise discharged: from `AAPCS64.Call` with `x0 = n`,
an allowance `e ≥ 16 n` for the callees and the object beside any `F`, the raw-run guarantee
to the first return (`AAPCS64.Ret` there, with the object's bytes known and `tpidr_el0` kept,
`RecQ`), `FnSegInv` and the activation invariant `ActInv` at every state, and the trace
decomposition `FnStates`. Its premises are the link model's binding of `rec_fn` to the entry,
a well-formed thread, `rec_tls`'s offset in local-exec range, and an untagged, 8-aligned
object.

**The proof**, by induction on `n` (`rec_of_body`, from `functionPK_correct`):
* `ReturnsOnce` from the frame states (`rec_returnsOnce`), `ActInv` from `FnStates`
  (`rec_actInv`);
* the body at depth 0: `cbz` taken, then the continuation (`rec_body0`);
* the body at depth `n + 1` (`rec_bodyStep`): `cbz` and `sub`, then the call rule
  (`callRuleP_correct`) at the `bl`, whose callee is the function at depth `n` (`rec_calleeAt`:
  `RecContract n`, its stop widened to the caller's, its states kept out of the caller's own by
  `ActInv`), and whose continuation is `rec_cont`;
* the continuation (`rec_cont`): the TLS block (`localExec`'s `Linked` contract, with its
  interior from its three determined steps, `rec_tls`), then the retry block (`fetchOpP`,
  `rec_retry`), to the final epilogue's entry, in `FrameInv` at every state.

The retry block's liveness is under the whole invocation's `FinFail`: all `n + 1` activations'
store-exclusives together fail finitely often.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm
open AArch64Asm AArch64Asm.Link AArch64Asm.Frame
open AArch64Asm.Frame.CallExample (castLayout toExecutable_cast args_nil instr_of_mem_dirs)

namespace A64FunctionProgressingTests

/-! ## The function -/

/-- The frame: a record and a frame pointer (`N = 16`, `x29 = E − 16`), no saved registers and
no body area. -/
def recCfg : CheckedFrameConfig := ⟨{ framePointer := true }, by decide⟩

def recName : String := "rec_fn"
def recSym : Kraken.Label := "rec_tls"

/-- The retry block: a baseline 8-byte `fetch_add`, sequentially consistent, on `[x9]`, adding
`x0`. -/
def recPath : Atomic.Path := {}
def recSpec : Atomic.InlineSpec :=
  .fetchOp .b8 .add .seqCst .X9 .X0 .X10 .X11 .X12 ".Lrec_retry"

def guardCode : Code := [Emit.cbz .X0 (.label ".Lrec_base"), subImm (xs .X0) (xs .X0) 1]
def callCode : Code := CodeModel.call .nonPic false recName ".Lrec_skip"
def tlsCode : Code := Emit.localExecSeq recSym .X9 0
def retryCode : Code := recSpec.prog recPath

/-- The body, as the program builder takes it. -/
def recPart₀ : FnPart :=
  .code { prog := guardCode ++ callCode ++ [.label ".Lrec_base"],
          clobbers := { xregs := [.X0, .X30] } }
def recPart₁ : FnPart := .code { prog := tlsCode, clobbers := { xregs := [.X9] } }
def recPart₂ : FnPart := .code { prog := retryCode, clobbers := recSpec.clobbers recPath }
def recParts : List FnPart := [recPart₀, recPart₁, recPart₂]

theorem recParts_labels : FnPart.bodyLabels recParts =
    ((∅ : Std.HashSet Kraken.Label).insert ".Lrec_base").insert ".Lrec_retry" := rfl

theorem recParts_contains (l : Kraken.Label) : (FnPart.bodyLabels recParts).contains l =
    (".Lrec_retry" == l || ".Lrec_base" == l) := by
  rw [recParts_labels, Std.HashSet.contains_insert, Std.HashSet.contains_insert,
    Std.HashSet.contains_empty, Bool.or_false]

theorem recParts_dynCount : FnPart.bodyDynCount recParts = ∅ := rfl

theorem recParts_problem : ∀ p ∈ recParts,
    p.problem? (FnPart.Ctx.of recCfg.cfg recName recParts) = none := by
  intro p hp
  have hp' : p = recPart₀ ∨ p = recPart₁ ∨ p = recPart₂ := by
    simpa [recParts] using hp
  unfold FnPart.Ctx.of
  rcases hp' with rfl | rfl | rfl
  · simp (config := { decide := true }) only [recPart₀, FnPart.problem?, List.findSome?_cons,
      guardCode, callCode, CodeModel.call, Emit.callSeq, CodeModel.callAccess, Emit.bl, Emit.ins,
      Emit.cbz, List.cons_append, List.nil_append, FnPart.directiveProblem, FnPart.callProblem,
      FnPart.targetProblem, FnPart.branchTarget?, recParts_contains, recParts_dynCount,
      Std.HashMap.contains_empty, Bool.or_false]
    decide +kernel
  · decide
  · simp (config := { decide := true }) only [recPart₂, FnPart.problem?, List.findSome?_cons,
      List.findSome?_nil, retryCode, recSpec, recPath, Emit.ins, Atomic.InlineSpec.prog,
      Atomic.rmwLoop, Atomic.ldxW, Atomic.stxW, Atomic.opIns, Atomic.cbnzW, Atomic.acq, Atomic.rel,
      List.cons_append, List.nil_append, FnPart.directiveProblem, FnPart.targetProblem,
      FnPart.branchTarget?, recParts_contains]
    decide +kernel

/-- The emission's boundary-rows check accepts the function (`boundaryRows`, evaluated). -/
theorem rec_rows : boundaryRows recCfg recParts = true := by decide +kernel

theorem recParts_function : ∃ items, Frame.function recCfg.cfg recName recParts = .ok items := by
  have h0 := recParts_problem recPart₀ (by simp [recParts])
  have h1 := recParts_problem recPart₁ (by simp [recParts])
  have h2 := recParts_problem recPart₂ (by simp [recParts])
  have hg : guardCheck recCfg recName recParts = true := by decide +kernel
  simp only [Frame.function, Frame.functionWith, FrameConfig.checked_cfg, bind, Except.bind, hg,
    rec_rows, Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  generalize FnPart.Ctx.of recCfg.cfg recName recParts = cx at h0 h1 h2 ⊢
  simp only [recParts, List.forIn_cons, List.forIn_nil, h0, h1, h2]
  exact ⟨_, rfl⟩

/-- The function, linked: the `bl` resolved to `off`. -/
def recFl (off : Int64) : Code :=
  (enter recCfg).prog ++ ((guardCode ++ (Seq.blRel off ++ ([.label ".Lrec_base"] ++
    (tlsCode ++ (retryCode ++ []))))) ++ (epilogue recCfg).prog)

/-- The body after the call, and the epilogue. -/
def recRest : Code := [.label ".Lrec_base"] ++ tlsCode ++ retryCode ++ (epilogue recCfg).prog

/-- The unit, as `CallRuleP` splits it at the call: nothing before the function, nothing after. -/
abbrev recUnit (off : Int64) : Code :=
  callUnit ((enter recCfg).prog ++ guardCode) .nonPic false recName ".Lrec_skip" off recRest

theorem recUnit_eq (off : Int64) : recUnit off = [] ++ (recFl off ++ []) := by
  simp [recFl, recRest, linkedCall, CodeModel.callAccess]

theorem recParts_linked (off : Int64) :
    LinkedAs (fnProg recCfg recName recParts) (recFl off) := by
  rw [fnProg, show (sign recCfg).prog = [] from rfl, List.nil_append,
    enter_label recCfg (by decide) (probeLabel recName) defaultProbeLabel]
  have h := linkedAs_call CodeModel.nonPic false recName ".Lrec_skip" off
  simp only [linkedCall, CodeModel.callAccess] at h
  refine LinkedAs.append (LinkedAs.refl _) (LinkedAs.append ?_ (LinkedAs.refl _))
  simp only [bodyProg, recParts, recPart₀, recPart₁, recPart₂, List.append_assoc, List.append_nil]
  exact LinkedAs.append (LinkedAs.refl _) (LinkedAs.append h (LinkedAs.refl _))

/-! ## The unit's layout: four-byte instructions from `0x4000`, the call at `-16` -/

/-- The call's displacement: from the `bl` at `0x4010` to the entry at `0x4000`. -/
abbrev recOff : Int64 := -16

@[instance_reducible]
def recLayout : WellFormedLayout (recUnit recOff) where
  start := 0x4000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] recLayout

/-- The unit's addresses. -/
abbrev addr (k : Nat) : Int64 := (recUnit recOff).toExecutable.addrOf k

theorem rec_addr : addr 0 = 0x4000 ∧ addr 1 = 0x4004 ∧ addr 2 = 0x4008 ∧ addr 3 = 0x400C ∧
    addr 4 = 0x4010 ∧ addr 5 = 0x4014 ∧ addr 6 = 0x4014 ∧ addr 7 = 0x4018 ∧ addr 8 = 0x401C ∧
    addr 9 = 0x4020 ∧ addr 10 = 0x4020 ∧ addr 11 = 0x4024 ∧ addr 12 = 0x4028 ∧
    addr 13 = 0x402C ∧ addr 14 = 0x4030 ∧ addr 15 = 0x4034 ∧ addr 16 = 0x4038 := by
  decide +kernel

theorem rec_len : (recUnit recOff).length = 16 := rfl

theorem rec_a64 : A64Layout (recUnit recOff) := by
  have h : ∀ j < 16, (addr j).toBitVec.toNat % 4 = 0 := by decide +kernel
  refine ⟨fun _ _ _ => rfl, fun j ins hj => h j ?_⟩
  refine Classical.byContradiction fun hn => ?_
  rw [List.getElem?_eq_none (by rw [rec_len]; omega)] at hj
  cases hj

/-- The unit, as `FunctionContractPK` splits it. -/
abbrev recW : Code := [] ++ (recFl recOff ++ [])

instance recWLayout : WellFormedLayout recW := castLayout (recUnit_eq recOff) recLayout

theorem recW_exe : recW.toExecutable = (recUnit recOff).toExecutable :=
  toExecutable_cast (recUnit_eq recOff) recLayout

theorem rec_exits : exits recCfg recParts = [12] := rfl
theorem rec_cieIdx : cieIdx recCfg recParts = [0, 15] := by decide +kernel
theorem rec_bodyIdx : bodyIdx recCfg recParts = [2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14] := by
  decide +kernel
theorem rec_valid : recSpec.Valid recPath := by decide +kernel

/-- The entry's address is no other instruction's. -/
theorem rec_addr_ne0 : ∀ j, 0 < j → j < (recFl recOff).length → addr 0 ≠ addr (([] : Code).length + j) := by
  have h : ∀ j < 16, 0 < j → addr 0 ≠ addr j := by decide +kernel
  intro j hj0 hj
  rw [List.length_nil, Nat.zero_add]
  exact h j hj hj0

/-! ## The frame's geometry -/

/-- The frame's geometry: a 16-byte record at `E − 16`, nothing else. -/
abbrev recG : Geometry := geometry recCfg.cfg

theorem rec_N : recG.N = 16 := rfl
theorem rec_A_b : recG.A_b = 0 := rfl
theorem rec_out : recG.out = 0 := rfl
theorem rec_record : recG.record = true := rfl
theorem rec_saveSlots : recG.saveSlots = [] := rfl
theorem rec_gpRegs : recG.gpRegs = [] := rfl
theorem rec_padSize : recG.padSize = 0 := rfl
theorem rec_realignMax : recCfg.cfg.realignMax = 0 := rfl
theorem rec_gap (E : Nat) : recG.gap E = 0 := rfl
theorem rec_bodySp (E : BitVec 64) : recG.bodySp E = .ofNat 64 (E.toNat - 16) := rfl
theorem rec_stackNeed (e : Nat) (t : MachineData) : stackNeed recCfg.cfg e t = 16 + e := by
  show recG.N + recG.gap _ + e = 16 + e
  rw [rec_N, rec_gap]

/-- The body's `sp`, `E − 16`, below `E`. -/
theorem rec_bodySp_toNat {E : BitVec 64} (h : 16 ≤ E.toNat) :
    (recG.bodySp E).toNat = E.toNat - 16 := by
  rw [rec_bodySp, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := E.isLt; omega)

theorem rec_bodySp_ne {E : BitVec 64} (h : 16 ≤ E.toNat) : recG.bodySp E ≠ E := by
  intro he
  have := congrArg BitVec.toNat he
  rw [rec_bodySp_toNat h] at this
  omega

/-! ## Memory -/

/-- `Known` reads only the UNKNOWN bytes. -/
theorem known_of_unknown {s s' : MachineData} {A : BitVec 64} {n : Nat}
    (h : s'.unknownMem = s.unknownMem) (hk : Known s A n) : Known s' A n := by
  intro i hi
  rw [h]
  exact hk i hi

/-- No bytes. -/
theorem owned_zero (a : BitVec 64) : Owned 0 a = emp := Owned.zero a

/-- The frame's own parts: the record, and nothing owned besides. -/
theorem rec_frameParts (ra : Int64) (t : MachineData) :
    FrameParts recCfg.cfg ra t = recG.RecordCell t.regs.X29 ra t.regs.SP.toBitVec := by
  simp only [FrameParts, Geometry.GpArea, Geometry.SaveArea, rec_gpRegs, rec_saveSlots,
    List.map_nil, sepAll, rec_padSize, rec_gap, owned_zero, emp_sep, sep_emp]

/-- The body area, with any contents in no bytes, is the contents with no bytes. -/
theorem rec_bodyArea (E : BitVec 64) (S : Mem 64 → Prop) :
    recG.BodyArea E S = fun m => m = ∅ ∧ S m := by
  funext m
  simp only [Geometry.BodyArea, rec_A_b, owned_zero, emp]

theorem rec_bodyArea_owned (E : BitVec 64) (a : BitVec 64) :
    recG.BodyArea E (Owned recG.A_b a) = emp := by
  rw [rec_bodyArea, rec_A_b, owned_zero]
  funext m
  simp only [emp, and_self]

theorem rec_localArea (E : BitVec 64) (L : Mem 64 → Prop) :
    recG.LocalArea E L = fun m => m = ∅ ∧ L m := by
  funext m
  simp only [Geometry.LocalArea, rec_A_b, rec_out, Nat.sub_self, owned_zero, emp]

/-! ## The contract at depth `n` -/

/-- Memory still satisfies `F` beside the rest: continued satisfaction of a heap predicate (an
unchanged concrete sub-heap `f` is the instance `F := Eq f`). -/
def KeepsF (F : Mem 64 → Prop) (u : MachineState) : Prop :=
  u.data.dmem =⋆ (fun _ => True) ⋆ F

/-- The thread-local object, holding some value. -/
def ObjAny (A : BitVec 64) : Mem 64 → Prop := fun m => ∃ v, Atomic.Cell .W64 A v m

/-- **The activation's invariant beyond `FnSegInv`**, for an activation entered in `t` with
return address `ra`: `sp` is never above the entry's, and is the entry's only at the entry, at
the `ret` after the epilogue, or at the return, each with `x30 = ra` and the callee-saved
registers of `t`; and `F` is kept. -/
def ActInv (F : Mem 64 → Prop) (ra : Int64) (t : MachineData) (u : MachineState) : Prop :=
  u.data.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat ∧
  (u.data.regs.SP.toBitVec = t.regs.SP.toBitVec →
    (u.pc = addr 0 ∨ u.pc = addr 15 ∨ u.pc = ra) ∧
    u.data.regs.X30.toInt64 = ra ∧ AAPCS64.SavedRegs t u.data) ∧
  KeepsF F u

/-- The function's own postcondition: the object's bytes are known, and `tpidr_el0` is kept.
Both are needed after the recursive call, and `AAPCS64.Ret` says neither. -/
def RecQ (A : BitVec 64) (t s : MachineData) : Prop :=
  Known s A 8 ∧ s.tpidrEL0 = t.tpidrEL0

/-- The body's own invariant (`Jb`): not above the body's `sp`, and `F` kept. -/
def RecJb (F : Mem 64 → Prop) (t : MachineData) (_s : MachineData) (u : MachineState) : Prop :=
  u.data.regs.SP.toBitVec.toNat ≤ (recG.bodySp t.regs.SP.toBitVec).toNat ∧ KeepsF F u

/-- The recursive call's inherited obligation `K`: the body's invariant. -/
def RecK (F : Mem 64 → Prop) (t : MachineData) (u : MachineState) : Prop := RecJb F t t u

section Contract

variable [PACFunction] (M : LinkModel) (th : VerifiedAsm.Link.ThreadTls) (o : Int64)

/-- The unit's executable, run linked against the model's resolver (`M.resolver`). -/
abbrev recX : Executable := (recUnit recOff).toExecutable

/-- The object's address, `tp + o` (`LinkModel.tlsAddr_of_tprel`). -/
abbrev recA : BitVec 64 := (th.tp + o).toBitVec

/-- The function's body invariant (`FunctionContractPK`'s `I`) for this unit. -/
abbrev recI (ra : Int64) (t : MachineData) : MachineState → Prop :=
  BodyInvP recCfg.cfg ra t M.resolver recX (bodyCode recCfg recParts recW 0)
    (OwnState (fnCode recCfg recParts recW 0) (cieCode recCfg recParts recW 0)
      (signedCode recCfg recParts recW 0))
    (· = addr 0)
    (fun brPc pc => ∃ b ∈ dispatchBrs recCfg recParts,
      brPc = (recUnit recOff).toExecutable.addrOf (0 + headLen recCfg + b.1) ∧
        ∃ l ∈ b.2, (recUnit recOff).toExecutable.labels.label? l = some pc)

/-- **The contract at depth `n`**: from every entry with `x0 = n`, an allowance of at least
`16 n` bytes for the callees, any heap predicate `F` beside the object and any return address
but the entry and the final `ret`, the function's raw-run guarantee to its first return
(`FunctionContractP`'s conclusion), with `ActInv` at every state, and its trace decomposition
with each frame state's description (`FnStates`). -/
def RecContract (n : Nat) : Prop :=
  ∀ e, 16 * n ≤ e → ∀ (F : Mem 64 → Prop) (ra : Int64) (t : MachineData),
    let E := t.regs.SP.toBitVec
    let R := ObjAny (recA th o) ⋆ F
    t.regs.X0 = n.toUInt64 →
    16 + e ≤ E.toNat →
    AAPCS64.Call (stackNeed recCfg.cfg e t) R ra t →
    t.tpidrEL0 = th.tp.toUInt64 → Known t (recA th o) 8 →
    ra ≠ addr 0 → ra ≠ addr 15 →
    Guarantee machine M.resolver recX (Returned ra E)
        (fun u => FnSegInv recCfg recParts recW 0 e R R ra (RecQ (recA th o)) t
            (recI M ra t) (RecJb F t) u ∧ ActInv F ra t u)
        (fun st => Returned ra E st ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed recCfg.cfg e t) R ra t st.data ∧ RecQ (recA th o) t st.data)
        ⟨t, addr 0⟩ ∧
      FnStates recCfg recParts recW 0 M.resolver recX e R R ra (RecQ (recA th o)) t
        (recI M ra t) (RecJb F t)

/-- The body's exit: the final epilogue's entry at the body's `sp`. -/
abbrev recAtExit (t : MachineData) (st : MachineState) : Prop :=
  (∃ j ∈ exits recCfg recParts, st.pc = addr (([] : Code).length + headLen recCfg + j)) ∧
    st.data.regs.SP.toBitVec = recG.bodySp t.regs.SP.toBitVec

/-- The body's stop: its exit or the activation's return. -/
abbrev recStop (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  recAtExit t st ∨ Returned ra t.regs.SP.toBitVec st

/-- **The body premise at depth `n`** (`FunctionContractPK`'s), under `RecContract`'s premises. -/
def BodyOK (n : Nat) : Prop :=
  ∀ e, 16 * n ≤ e → ∀ (F : Mem 64 → Prop) (ra : Int64) (t : MachineData),
    let E := t.regs.SP.toBitVec
    let R := ObjAny (recA th o) ⋆ F
    t.regs.X0 = n.toUInt64 →
    16 + e ≤ E.toNat →
    AAPCS64.Call (stackNeed recCfg.cfg e t) R ra t →
    t.tpidrEL0 = th.tp.toUInt64 → Known t (recA th o) 8 →
    ra ≠ addr 0 → ra ≠ addr 15 →
    ∀ s, FrameInv recCfg.cfg e R ra t s → SameArgs t s → EnterKeeps t s →
      Guarantee machine M.resolver recX (recStop ra t)
        (fun u => SpAligned u.data ∧ recI M ra t u ∧ RecJb F t s u)
        (fun st => recAtExit t st ∧ FrameInv recCfg.cfg e R ra t st.data ∧
          RecQ (recA th o) t st.data)
        ⟨s, addr (([] : Code).length + headLen recCfg)⟩

end Contract

/-! ## Returning once -/

/-- The prologue's and the epilogue's ghosts. -/
theorem rec_proGhost_0 : recG.proGhost 0 = {} := by decide
theorem rec_proGhost_1 : recG.proGhost 1 = { sp := .depth 16, record := true } := by decide
theorem rec_epiGhost_0 : recG.epiGhost 0 = { sp := .depth 16 } := by decide

theorem rec_enterLen : (enter recCfg).prog.length = 2 := rfl
theorem rec_enterSteps : enterSteps recCfg = 2 := by decide
theorem rec_proPc_0 : proPc recCfg 0 = 0 := by decide
theorem rec_leaveLen : (leave recCfg).prog.length = 1 := rfl

/-- The prologue at the unit's start. -/
theorem rec_enterAt : CodeAt recW 0 (enter recCfg).prog := by
  have := CodeAt.mid [] (enter recCfg).prog
    (((guardCode ++ (Seq.blRel recOff ++ ([.label ".Lrec_base"] ++ (tlsCode ++ (retryCode ++
      []))))) ++ (epilogue recCfg).prog) ++ [])
  simpa [recW, recFl] using this

/-- `E − 16` is not `E`. -/
theorem below16_ne (E : BitVec 64) : below E 16 ≠ E := by
  intro he
  have := congrArg BitVec.toNat he
  simp only [below, BitVec.toNat_sub, BitVec.toNat_ofNat] at this
  omega

/-- **The activation returns once**, with `ra` off only the entry and the final `ret`: after
the prologue's push `sp` is `E − 16`, so no state at its second instruction is the return; the
epilogue's `ldp` is at the body's `sp`. -/
theorem rec_returnsOnce [PACFunction] (M : LinkModel) {e : Nat} {R : Mem 64 → Prop} {ra : Int64}
    {t : MachineData} (hroom : 16 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed recCfg.cfg e t) R ra t)
    (h0 : ra ≠ addr 0) (h15 : ra ≠ addr 15) :
    ReturnsOnce recCfg recParts recW 0 M.resolver recW.toExecutable e R
      ra t := by
  have hroom' : (geometry recCfg.cfg).N + recCfg.cfg.realignMax + e ≤
      t.regs.SP.toBitVec.toNat := by
    rw [rec_N, rec_realignMax]; omega
  refine ⟨fun tr u hr hne hret => ?_, fun j hj s hs tr u hr hret => ?_⟩
  · obtain ⟨hle, hpc, -, hat⟩ := enter_states recCfg M.resolver rec_enterAt hroom' hcall
      (fun _ h => h) hr
    rw [rec_enterSteps] at hle
    rcases (by omega : tr.length = 0 ∨ tr.length = 1 ∨ tr.length = 2) with h | h | h
    · rw [h, rec_proPc_0, recW_exe] at hpc
      exact h0 (hret.1.symm.trans hpc)
    · have hsp := hat.2.2.2.2.2.1
      rw [h, rec_proGhost_1] at hsp
      exact below16_ne _ (hsp.symm.trans hret.2)
    · exact hne (by rw [hpc, h]; rfl)
  · rw [rec_exits, List.mem_singleton] at hj
    subst hj
    have hW : ∀ k < (leave recCfg).prog.length, recW[14 + k]? = (leave recCfg).prog[k]? := by
      decide +kernel
    have hr' : Reach machine M.resolver recW.toExecutable
        (fun st => st.pc = recW.toExecutable.addrOf (14 + (leave recCfg).prog.length))
        ⟨s, recW.toExecutable.addrOf 14⟩ tr u := hr
    obtain ⟨hlen, hpc⟩ := Reach.falls (p := (leave recCfg).prog) (i := 14) M.resolver
      (leave_falls recCfg) hW (fun _ h => h) (x := ⟨s, recW.toExecutable.addrOf 14⟩) rfl hr'
    rw [rec_leaveLen] at hlen
    rcases (by omega : tr.length = 0 ∨ tr.length = 1) with h | h
    · obtain rfl := List.length_eq_zero_iff.mp h
      obtain rfl := hr.nil_eq
      exact rec_bodySp_ne (by omega) (hs.2.2.1.symm.trans hret.2)
    · rw [h, recW_exe] at hpc
      exact h15 (hret.1.symm.trans hpc)

/-! ## The activation's invariant -/

/-- A register holding `ra`'s bits is `ra`. -/
theorem toInt64_of_toBitVec {x : UInt64} {ra : Int64} (h : x.toBitVec = ra.toBitVec) :
    x.toInt64 = ra :=
  Int64.toBitVec_inj.mp (by simpa using h)

/-- `F` is kept in memory that holds `F` beside the rest. -/
theorem keepsF_of {X Y F : Mem 64 → Prop} {u : MachineState} (h : u.data.dmem =⋆ X ⋆ (Y ⋆ F)) :
    KeepsF F u := by
  rw [← sep_assoc] at h
  exact sep_mono (fun _ _ => trivial) (fun _ h => h) h

/-- **The activation's invariant at every state**, from its trace decomposition with each frame
state's description (`FnStates`) and the body's own invariant: `sp` at most `E`, and `E` only
at the entry (in `ProAt 0`), at the final `ret` and at the return (`EpiAt.atRet`), with `x30 = ra`
and the callee-saved registers of `t` there; `F` kept throughout. -/
theorem rec_actInv [PACFunction] (M : LinkModel) {e : Nat} {F : Mem 64 → Prop} {A : BitVec 64}
    {ra : Int64} {t : MachineData} {I : MachineState → Prop}
    (hroom : 16 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed recCfg.cfg e t) (ObjAny A ⋆ F) ra t)
    (h : FnStates recCfg recParts recW 0 M.resolver recX e (ObjAny A ⋆ F) (ObjAny A ⋆ F) ra
      (RecQ A) t I (RecJb F t)) :
    ∀ tr u, Reach machine M.resolver recX (Returned ra t.regs.SP.toBitVec) ⟨t, addr 0⟩ tr u →
      ActInv F ra t u := by
  intro tr u hr
  have hN : recCfg.cfg.N ≤ t.regs.SP.toBitVec.toNat := by
    have : recCfg.cfg.N = 16 := rfl
    omega
  have hneed : stackNeed recCfg.cfg e t ≤ t.regs.SP.toBitVec.toNat := by
    rw [rec_stackNeed]; exact hroom
  have hB := rec_bodySp_toNat (E := t.regs.SP.toBitVec) (by omega)
  -- A state strictly below the entry's `sp`.
  have hbelow : ∀ u : MachineState, u.data.regs.SP.toBitVec.toNat < t.regs.SP.toBitVec.toNat →
      KeepsF F u → ActInv F ra t u := fun u hlt hk =>
    ⟨Nat.le_of_lt hlt, fun he => absurd (congrArg BitVec.toNat he) (Nat.ne_of_lt hlt), hk⟩
  -- A state after the epilogue, at the entry's `sp`.
  have hafter : ∀ (s : MachineData) (u : MachineState), FrameInv recCfg.cfg e (ObjAny A ⋆ F) ra t s →
      EpiAt recCfg ra t s (leave recCfg).prog.length u.data →
      (u.pc = addr 0 ∨ u.pc = addr 15 ∨ u.pc = ra) → ActInv F ra t u := by
    intro s u hs hat hpc
    obtain ⟨⟨hsp, hsr, h30, hm⟩, -⟩ := hat.atRet hs
    exact ⟨by rw [hsp]; exact Nat.le_refl _, fun _ => ⟨hpc, toInt64_of_toBitVec h30, hsr⟩,
      keepsF_of hm⟩
  have hlr : recCfg.cfg.lr t.pauth ra t.regs.SP.toBitVec = ra := Pac.lr_noPac rfl _ _ _
  unfold FnStates FnSegmentsBy at h
  simp only [hlr] at h
  rcases h tr u (by rw [recW_exe]; exact hr) with
    ⟨-, -, ⟨-, hpa⟩, -⟩ | ⟨tr₁, m, tr₂, rfl, -, -, -, -, -, -, -, hrest⟩
  · -- The prologue.
    rcases hpa with ⟨h0, -⟩ | ⟨k, hk, hpc, hat⟩
    · exact absurd h0 (by decide)
    simp only [hlr, show recCfg.cfg.pacRet.isSome = false from rfl, Bool.false_eq_true,
      ↓reduceIte] at hat
    rw [show (sign recCfg).prog.length = 0 from rfl, Nat.add_zero] at hpc
    rw [rec_enterSteps] at hk
    have hkeep : KeepsF F u := keepsF_of (hat.reserve hneed)
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · have hsp := hat.2.2.2.2.2.1
      have h29 := hat.2.2.2.2.2.2.1
      have hregs := hat.2.2.2.2.2.2.2.1
      rw [rec_proGhost_0] at hsp h29
      simp only [SpAt.value, below, BitVec.sub_zero, Option.elim] at hsp h29
      refine ⟨by rw [hsp]; exact Nat.le_refl _,
        fun _ => ⟨.inl (by rw [hpc, rec_proPc_0, recW_exe]), ?_, ?_⟩, hkeep⟩
      · rw [show u.data.regs.X30 = t.regs.X30 from hregs .X30 (by decide) (by decide)]
        exact toInt64_of_toBitVec hcall.2.1
      · exact ⟨hregs .X19 (by decide) (by decide), hregs .X20 (by decide) (by decide),
          hregs .X21 (by decide) (by decide), hregs .X22 (by decide) (by decide),
          hregs .X23 (by decide) (by decide), hregs .X24 (by decide) (by decide),
          hregs .X25 (by decide) (by decide), hregs .X26 (by decide) (by decide),
          hregs .X27 (by decide) (by decide), hregs .X28 (by decide) (by decide),
          UInt64.toBitVec_inj.mp h29⟩
    · have hsp := hat.2.2.2.2.2.1
      rw [rec_proGhost_1] at hsp
      refine hbelow u ?_ hkeep
      rw [hsp]
      simp only [SpAt.value, below, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
  rcases hrest with ⟨-, -, ⟨-, -, hJ⟩, -⟩ | ⟨tr₂', m', tr₃, rfl, -, -, -, hs', -, -, j, hj, -, -,
      -, -, hepi⟩
  · -- The body.
    have := hJ.1
    exact hbelow u (by omega) hJ.2
  · -- The epilogue.
    rw [rec_exits, List.mem_singleton] at hj
    subst hj
    obtain ⟨-, hepi⟩ := hepi
    rcases hepi with ⟨k, hk, hpc, hat⟩ | ⟨hadj, -⟩ | ⟨hret, v, hat, hv⟩
    · rw [hlr] at hat
      rw [rec_leaveLen] at hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · have hsp := hat.2.2.2.2.2.1
        rw [rec_epiGhost_0] at hsp
        refine hbelow u ?_ (keepsF_of (hat.frameMem hs'))
        rw [hsp]
        simp only [SpAt.value, below, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      · exact hafter m'.data u hs' hat (.inr (.inl (by rw [hpc, recW_exe]; rfl)))
    · exact absurd hadj (by decide)
    · have hv' : u.data = v := by rw [hv]; rfl
      rw [hlr, ← hv'] at hat
      exact hafter m'.data u hs' hat (.inr (.inr hret.1))

/-! ## The function's contract from its body's -/

theorem rec_of_body [PACFunction] (M : LinkModel) (th : VerifiedAsm.Link.ThreadTls) (o : Int64)
    (n : Nat) (hbody : BodyOK M th o n) : RecContract M th o n := by
  intro e he F ra t E R hx0 hroom hcall htp hk h0 h15
  have hroom' : (geometry recCfg.cfg).N + recCfg.cfg.realignMax + e ≤ E.toNat := by
    rw [rec_N, rec_realignMax]; omega
  have hlr : recCfg.cfg.lr t.pauth ra t.regs.SP.toBitVec = ra := Pac.lr_noPac rfl _ _ _
  have hfn := functionPK_correct recCfg recParts [] (recFl recOff) [] M.resolver e R R ra
    (RecQ (recA th o)) {} t recName (· = addr 0) (RecJb F t)
  simp only [hlr] at hfn
  have hfn := hfn rfl recParts_function (recParts_linked recOff) ?_ rfl ?_ hroom'
    (fun h => absurd h (by decide)) (rec_returnsOnce M hroom hcall h0 h15) ?_ hcall
  rotate_left
  · rintro pc rfl j hj0 hj
    rw [recW_exe]
    exact rec_addr_ne0 j hj0 hj
  · rintro s s' ⟨-, -, -, -, -, -, htp'⟩ hm ⟨hk', htp''⟩
    exact ⟨known_of_unknown (memory_eq_iff.mp hm).2 hk', htp'.trans htp''⟩
  · intro s hs ha hk' _
    have := (hbody : BodyOK M th o n) e he F ra t hx0 hroom hcall htp hk h0 h15 s hs ha hk'
    simp only [recW_exe]
    exact this.weaken (fun _ h => h) fun _ _ h => ⟨h.1, h.2.1, h.2.2, fun h => absurd h (by decide)⟩
  obtain ⟨hG, hseg⟩ := hfn
  have hst := FnSegments.states recCfg recParts (recParts_linked recOff) hroom' hcall
    (fun h => absurd h (by decide)) hseg
  simp only [recW_exe] at hG hst
  exact ⟨(hG.strengthen (rec_actInv M hroom hcall hst)).weaken (fun _ h => h)
    fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, hst⟩



/-! ## The continuation: the TLS block -/

/-- The TLS block's `InRange`, for the offset at any place: `0 ≤ o < 2 ^ 24`. -/
theorem tprel_inRange_of {o : Int64} (h : 0 ≤ o.toInt ∧ o.toInt < 2 ^ 24) (P : Int) :
    Encode.RelocKind.tlsleAddTprelHi12.InRange (o.toInt + (0 : Int64).toInt) P := by
  simp only [Encode.RelocKind.InRange, Encode.RelocKind.Fits, Encode.RelocKind.value_eq_bmod,
    Encode.RelocKind.exact]
  have hp : Encode.RelocKind.tlsleAddTprelHi12.pcrel = false := rfl
  simp only [hp, Bool.false_eq_true, ↓reduceIte, Int64.toInt_zero, Int.add_zero]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  exact h

/-- Each of the TLS block's three steps writes only `x9`. -/
theorem tls_step [PACFunction] (Rs : SymbolResolver) (k : Nat) (hk : k < 3) (s : MachineData) :
    ∃ v, StepTo Rs (recUnit recOff) (6 + k) s { s with regs := s.regs.setXReg .X9 v } := by
  match k, hk with
  | 0, _ =>
    exact ⟨_, step_at (show (recUnit recOff)[6 + 0]? = some (Emit.mrsTp .X9) from rfl)
      fun _ _ _ => by
        simp only [Directive.interp, Instr.interp, Operation.interp,
          MachineData.setRegOrZr, setRegOrZr_low_reg]
        rfl⟩
  | 1, _ =>
    exact ⟨_, step_at (show (recUnit recOff)[6 + 1]? =
        some (Emit.addImmHi .X9 .X9 (.tprel_hi12 recSym 0)) from rfl)
      fun _ _ _ => by
        simp only [Directive.interp, Instr.interp, Operation.interp,
          ExtOrImmReg.interp, MachineData.setRegOrSp, setRegOrSp_low_reg]
        rfl⟩
  | 2, _ =>
    exact ⟨_, step_at (show (recUnit recOff)[6 + 2]? =
        some (Emit.addImm .X9 .X9 (.tprel_lo12_nc recSym 0)) from rfl)
      fun _ _ _ => by
        simp only [Directive.interp, Instr.interp, Operation.interp,
          ExtOrImmReg.interp, MachineData.setRegOrSp, setRegOrSp_low_reg]
        rfl⟩

/-- The TLS block in the unit, at index 6. -/
theorem rec_tlsSub : ∃ lv : WellFormedLayout tlsCode, @Sub _ _ tlsCode lv.toLayout (recUnit recOff) _ 6 :=
  sub_of_eq (A := (recUnit recOff).take 6) (C := (recUnit recOff).drop 9) rfl

/-- **The TLS block**: from `addr 6`, to its end `addr 9`, every state before it at one of its
instructions and agreeing with the start but for `x9`, memory unchanged; at the end, `x9` holds
the object's address. -/
theorem rec_tls [PACFunction] (M : LinkModel) (th : VerifiedAsm.Link.ThreadTls) (o : Int64)
    (hwf : th.Wf M.toLinkCore) (ho : M.tprel recSym = some o)
    (hrange : 0 ≤ o.toInt ∧ o.toInt < 2 ^ 24) (m : MachineData)
    (htp : m.tpidrEL0 = th.tp.toUInt64) :
    Guarantee machine M.resolver recX (fun st => st.pc = addr 9)
      (fun u => ∃ k ≤ 3, u.pc = addr (6 + k) ∧
        ({ xregs := [.X9] } : Clobbers).Agree m u.data ∧ memory u.data = memory m)
      (fun st => st.data.regs.X9 = (th.tp + o).toUInt64 ∧
        ({ xregs := [.X9] } : Clobbers).Agree m st.data ∧ memory st.data = memory m)
      ⟨m, addr 6⟩ := by
  obtain ⟨lv, hsub⟩ := rec_tlsSub
  have hG := Linked.toProgressing (localExec M recSym .X9 0)
    (fun lv _ _ st => st.pc = addrIn (localExec M recSym .X9 0).prog lv 3)
    (fun _ _ _ _ _ h => h.1)
    (Linked.firstStop_of_closed _ (show machine.Closed tlsCode from
      (by decide : tlsCode.flatMap Directive.usedLabels ⊆ Kraken.Program.labels tlsCode)) rfl
      (localExec_fallsThrough M recSym .X9 0))
    M.resolver (localExec_req (by simp [ho]) _ _) (recUnit recOff) 6 lv hsub (fun _ => 0) th
    (fun _ h => by cases h) m ⟨hwf, htp, o, ho, tprel_inRange_of hrange _⟩
  have hend := hsub.addr 3 (by decide)
  have hG' := hG.congrStop (S' := fun st => st.pc = addr 9) (fun st => by
    show st.pc = addrIn tlsCode lv 3 ↔ _
    exact Iff.of_eq (congrArg (st.pc = ·) hend))
  let P : Nat → MachineData → Prop := fun _ d =>
    ({ xregs := [.X9] } : Clobbers).Agree m d ∧ memory d = memory m
  have hsteps : Steps M.resolver (recUnit recOff) 6 3 P := by
    rintro k hk d ⟨hag, hmem⟩
    obtain ⟨v, hst⟩ := tls_step M.resolver k hk d
    exact ⟨_, hst, hag.setXReg (by simp) v, hmem⟩
  have hreach : ∀ tr u, Reach machine M.resolver recX (fun st => st.pc = addr 9) ⟨m, addr 6⟩ tr u →
      ∃ k ≤ 3, u.pc = addr (6 + k) ∧ P k u.data := fun tr u hr =>
    ⟨_, hsteps.reach (S := fun st => st.pc = addr 9) ⟨Clobbers.Agree.refl _ m, rfl⟩
      (fun _ h => h) hr⟩
  refine (hG'.strengthen hreach).weaken (fun u h => h.2) ?_
  rintro u ⟨-, _, -, -, hP⟩ ⟨⟨-, ⟨a, ha, hx⟩, -⟩, -⟩
  rw [LinkModel.tlsAddr_of_tprel hwf ho] at ha
  cases ha
  refine ⟨?_, hP⟩
  rw [Int64.add_zero] at hx
  exact hx

/-! ## Code facts: the unit's one call, and no `br` -/

/-- The unit's only call is the `bl` at index 4. -/
theorem rec_callAt {st : MachineState} (h : CallAt recX st) :
    st.pc = addr 4 := by
  obtain ⟨c, hc, hcall⟩ := h
  obtain ⟨k, rfl, hk⟩ := Kraken.Program.mem_directivesAtAddress _ hc
  have h4 : ∀ k : Fin 16, isCall (recUnit recOff)[k.val] = true → k.val = 4 := by decide
  rw [← hk, h4 k hcall]

/-- The unit has no `br`. -/
theorem rec_noBr (st : MachineState) : ¬BrAt recX st := by
  rintro ⟨c, hc, hbr⟩
  obtain ⟨k, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress _ hc
  have h : ∀ k : Fin 16, isBrDir (recUnit recOff)[k.val] = false := by decide
  have := h ⟨k.1, k.2⟩
  simp only [Fin.getElem_fin] at hbr
  rw [this] at hbr
  cases hbr

/-- No call at an address of a part with none. -/
theorem noCall_of_sub [PACFunction] {p : Code} [Layout p] {i : Nat}
    (hsub : Sub p (recUnit recOff) i) (hp : ∀ d ∈ p, isCall d = false) {st : MachineState}
    (hpc : Kraken.Program.ContainsAddr p st.pc) : ¬CallAt recX st := by
  rintro ⟨c, hc, hcall⟩
  obtain ⟨pre, he, hz⟩ := hsub.dirs _ hpc
  have hc' := hc
  rw [he] at hc'
  rcases List.mem_append.mp hc' with h | h
  · have h0 : isCall c.directive = false :=
      isCall_eq_false_of_size_zero (M := machine) (recUnit recOff) hc (hz c h)
    rw [h0] at hcall
    cases hcall
  · obtain ⟨k, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p h
    simp only [Fin.getElem_fin] at hcall
    rw [hp _ (List.getElem_mem _)] at hcall
    cases hcall

/-- **The body invariant at a state of the continuation**: the unwind cells and the frame
pointer, and no call there. -/
theorem rec_bodyInv_of [PACFunction] (M : LinkModel) {ra : Int64} {t : MachineData}
    {u : MachineState} (hc : UnwindCells recCfg.cfg ra t u.data)
    (hfp : ∀ f, recG.fpToCfa = some f → u.data.regs.X29.toBitVec = below t.regs.SP.toBitVec f)
    (hnc : ¬CallAt recX u) : recI M ra t u :=
  fun _ _ => ⟨⟨hc, fun h => absurd h (by decide), hfp⟩, fun h => absurd h hnc,
    fun h => absurd h (rec_noBr u)⟩

/-! ## Memory: the object out of the frame, and back -/

theorem sep_ex {α : Type} {C : α → Mem 64 → Prop} {G : Mem 64 → Prop} {d : Mem 64} :
    ((fun m => ∃ v, C v m) ⋆ G) d ↔ ∃ v, (C v ⋆ G) d :=
  ⟨fun ⟨a, b, h1, h2, ⟨v, hv⟩, hg⟩ => ⟨v, a, b, h1, h2, hv, hg⟩,
    fun ⟨v, a, b, h1, h2, hv, hg⟩ => ⟨a, b, h1, h2, ⟨v, hv⟩, hg⟩⟩

/-- `FrameInv`'s memory, the body area empty: the object, then the rest. -/
theorem rec_obj {FP Res F : Mem 64 → Prop} {A : BitVec 64} {d : Mem 64} :
    (FP ⋆ emp ⋆ Res ⋆ (ObjAny A ⋆ F)) d ↔
      ∃ v, (Atomic.Cell .W64 A v ⋆ (FP ⋆ (Res ⋆ F))) d := by
  rw [sep_emp, sep_comm_l, sep_assoc FP Res F]
  exact sep_ex

theorem rec_saveArea (t : MachineData) : recG.SaveArea t = emp := by
  simp only [Geometry.SaveArea, rec_saveSlots, List.map_nil, sepAll]

/-- The unwind cells, from memory with the frame's parts beside the rest. -/
theorem rec_cells {X Y : Mem 64 → Prop} {ra : Int64} {t d : MachineData}
    (h : d.dmem =⋆ X ⋆ (FrameParts recCfg.cfg ra t ⋆ Y)) : UnwindCells recCfg.cfg ra t d := by
  show (recG.SaveArea t ⋆ _ ⋆ _) d.dmem
  rw [rec_saveArea, emp_sep]
  rw [rec_frameParts, sep_comm_l] at h
  exact sep_mono (fun _ h => h) (fun _ _ => trivial) h

/-! ## The continuation: the retry block -/

/-- The retry block's contract (`fetchOpP`). -/
abbrev recRetryP [PACFunction] : Progressing machine (Atomic.CellG .W64) :=
  Atomic.fetchOpP recPath .b8 .add (.inl rfl) .seqCst .X9 .X0 .X10 .X11 .X12 ".Lrec_retry" rec_valid

theorem recRetryP_prog [PACFunction] : recRetryP.prog = retryCode := rfl

theorem rec_retrySub [PACFunction] : ∃ lv : WellFormedLayout recRetryP.prog,
    @Sub _ _ recRetryP.prog lv.toLayout (recUnit recOff) _ 9 :=
  sub_of_eq (A := (recUnit recOff).take 9) (C := (recUnit recOff).drop 14) rfl

theorem retry_noCall : ∀ d ∈ retryCode, isCall d = false := by decide

theorem retry_xregs : (recSpec.clobbers recPath).xregs = [.X10, .X11, .X12] := rfl

theorem retry_len [PACFunction] : recRetryP.prog.length = 5 := by rw [recRetryP_prog]; rfl

/-- **The retry block**: from `addr 9` with `x9` the object's address, to its end `addr 14`;
every state keeps the object beside `G` and agrees with the start outside the clobbers, and
before the end is at none of the unit's calls. -/
theorem rec_retry [PACFunction] (M : LinkModel) {A : BitVec 64} (htag : tagged A = false)
    (hal : Aligned A 8) (m : MachineData) (hx9 : Atomic.xval m .X9 = A) (hk : Known m A 8)
    {v : BitVec 64} {G : Mem 64 → Prop} (hm : m.dmem =⋆ Atomic.Cell .W64 A v ⋆ G) :
    Guarantee machine M.resolver recX (fun st => st.pc = addr 14)
      (fun u => (∃ v, u.data.dmem =⋆ Atomic.Cell .W64 A v ⋆ G) ∧
        (recSpec.clobbers recPath).Agree m u.data ∧ (u.pc ≠ addr 14 → ¬CallAt recX u))
      (fun st => (∃ v, st.data.dmem =⋆ Atomic.Cell .W64 A v ⋆ G) ∧
        (recSpec.clobbers recPath).Agree m st.data)
      ⟨m, addr 9⟩ := by
  obtain ⟨lv, hsub⟩ := rec_retrySub
  have hG := Progressing.atConfined recRetryP
    (by rw [recRetryP_prog]; exact Atomic.InlineSpec.closed recPath recSpec) (R := M.resolver)
    trivial hsub
    (⟨v, G⟩ : Atomic.CellG .W64) m ⟨⟨by rw [hx9]; exact htag, by rw [hx9]; exact hal,
      by rw [hx9]; exact hk⟩, by rw [hx9]; exact hm⟩
  have hend : ∀ st, atEnd (M := machine) recRetryP.prog lv st ↔ st.pc = addr 14 := fun st => by
    rw [atEnd_sub hsub, retry_len]
  refine (hG.congrStop (S' := fun st => st.pc = addr 14) fun st => hend st).weaken ?_ ?_
  · rintro u ⟨⟨⟨v', hv'⟩, hag⟩, hin⟩
    refine ⟨⟨v', by rw [← hx9]; exact hv'⟩, hag, fun hne => ?_⟩
    exact noCall_of_sub hsub retry_noCall (hin fun h => hne ((hend u).mp h))
  · rintro u - ⟨⟨hpost, -⟩, hag⟩
    exact ⟨⟨_, by rw [← hx9]; exact hpost⟩, hag⟩

/-! ## The continuation -/

/-- **The body's invariant at a state in `FrameInv`** with no call there. -/
theorem rec_contInv [PACFunction] (M : LinkModel) {e : Nat} {A : BitVec 64} {F : Mem 64 → Prop}
    {ra : Int64} {t : MachineData} (Jx : MachineData) {u : MachineState}
    (hu : FrameInv recCfg.cfg e (ObjAny A ⋆ F) ra t u.data) (hnc : ¬CallAt recX u) :
    SpAligned u.data ∧ recI M ra t u ∧ RecJb F t Jx u :=
  ⟨hu.sp_aligned, rec_bodyInv_of M hu.unwindCells hu.2.2.2.1 hnc,
    by rw [hu.2.2.1]; exact Nat.le_refl _, keepsF_of hu.2.2.2.2.2.2⟩

/-- **`FrameInv` survives a change of the object's value** and of registers the frame does not
read. -/
theorem rec_frameInv_of {e : Nat} {A : BitVec 64} {F : Mem 64 → Prop} {ra : Int64}
    {t m u : MachineData} (hm : FrameInv recCfg.cfg e (ObjAny A ⋆ F) ra t m)
    (hsp : u.regs.SP = m.regs.SP) (h29 : u.regs.X29 = m.regs.X29)
    (hregs : ∀ r : CalleeSaved, u.regs.getXReg r.xreg = m.regs.getXReg r.xreg)
    (hmem : ∃ v, u.dmem =⋆ Atomic.Cell .W64 A v ⋆
      (FrameParts recCfg.cfg ra t ⋆ (Reserve e (recG.bodySp t.regs.SP.toBitVec) ⋆ F))) :
    FrameInv recCfg.cfg e (ObjAny A ⋆ F) ra t u := by
  obtain ⟨hta, hroom, hsp', hfp, -, hsv, -⟩ := hm
  refine ⟨hta, hroom, by rw [hsp]; exact hsp', fun f hf => by rw [h29]; exact hfp f hf,
    fun h => absurd h (by decide), fun r hr => (hregs r).trans (hsv r hr), ?_⟩
  show (_ ⋆ recG.BodyArea _ (Owned recG.A_b _) ⋆ _ ⋆ _) u.dmem
  rw [rec_bodyArea_owned]
  exact rec_obj.mpr hmem

/-- `FrameInv`'s memory, the object out. -/
theorem rec_frameInv_obj {e : Nat} {A : BitVec 64} {F : Mem 64 → Prop} {ra : Int64}
    {t m : MachineData} (hm : FrameInv recCfg.cfg e (ObjAny A ⋆ F) ra t m) :
    ∃ v, m.dmem =⋆ Atomic.Cell .W64 A v ⋆
      (FrameParts recCfg.cfg ra t ⋆ (Reserve e (recG.bodySp t.regs.SP.toBitVec) ⋆ F)) := by
  have h := hm.2.2.2.2.2.2
  change (_ ⋆ recG.BodyArea _ (Owned recG.A_b _) ⋆ _ ⋆ _) m.dmem at h
  rw [rec_bodyArea_owned] at h
  exact rec_obj.mp h

theorem rec_notStop {ra : Int64} {t : MachineData} {u : MachineState}
    (hE : 16 ≤ t.regs.SP.toBitVec.toNat)
    (hsp : u.data.regs.SP.toBitVec = recG.bodySp t.regs.SP.toBitVec) (hpc : u.pc ≠ addr 14) :
    ¬recStop ra t u := by
  rintro (⟨⟨j, hj, hpc'⟩, -⟩ | ⟨-, hsp'⟩)
  · rw [rec_exits, List.mem_singleton] at hj
    subst hj
    exact hpc hpc'
  · exact rec_bodySp_ne hE (hsp.symm.trans hsp')

/-- **The continuation** from the `bl`'s return (or the guard's branch) at `addr 6`: the TLS
block, then the retry block, to the final epilogue's entry, with the body's invariant at every
state and `FrameInv` and `RecQ` at the end. -/
theorem rec_cont [PACFunction] (M : LinkModel) (th : VerifiedAsm.Link.ThreadTls) (o : Int64)
    (hwf : th.Wf M.toLinkCore) (ho : M.tprel recSym = some o)
    (hrange : 0 ≤ o.toInt ∧ o.toInt < 2 ^ 24)
    (htag : tagged (recA th o) = false) (hal : Aligned (recA th o) 8)
    {e : Nat} {F : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (htt : t.tpidrEL0 = th.tp.toUInt64) (Jx : MachineData) (m : MachineData)
    (hm : FrameInv recCfg.cfg e (ObjAny (recA th o) ⋆ F) ra t m)
    (htp : m.tpidrEL0 = t.tpidrEL0) (hk : Known m (recA th o) 8) :
    Guarantee machine M.resolver recX (recStop ra t)
      (fun u => SpAligned u.data ∧ recI M ra t u ∧ RecJb F t Jx u)
      (fun st => recAtExit t st ∧ FrameInv recCfg.cfg e (ObjAny (recA th o) ⋆ F) ra t st.data ∧
        RecQ (recA th o) t st.data)
      ⟨m, addr 6⟩ := by
  have hE : 16 ≤ t.regs.SP.toBitVec.toNat := by
    have := hm.2.1
    rw [rec_N, rec_realignMax] at this
    omega
  have hsB := hm.2.2.1
  -- The TLS block's states, and the retry block's, are in `FrameInv`.
  have htls := rec_tls M th o hwf ho hrange m (htp.trans htt)
  have hseq := htls.seq (S₂ := recStop ra t)
    (J := fun (m' u : MachineState) => (∃ v, u.data.dmem =⋆ Atomic.Cell .W64 (recA th o) v ⋆
        (FrameParts recCfg.cfg ra t ⋆ (Reserve e (recG.bodySp t.regs.SP.toBitVec) ⋆ F))) ∧
        (recSpec.clobbers recPath).Agree m'.data u.data ∧ (u.pc ≠ addr 14 → ¬CallAt recX u) ∨
      ∃ m'', m''.pc = addr 14 ∧ ((∃ v, m''.data.dmem =⋆ Atomic.Cell .W64 (recA th o) v ⋆
        (FrameParts recCfg.cfg ra t ⋆ (Reserve e (recG.bodySp t.regs.SP.toBitVec) ⋆ F))) ∧
        (recSpec.clobbers recPath).Agree m'.data m''.data) ∧ u = m'')
    (Q₂ := fun (m' st : MachineState) => ∃ m'', m''.pc = addr 14 ∧ ((∃ v, m''.data.dmem =⋆
        Atomic.Cell .W64 (recA th o) v ⋆
        (FrameParts recCfg.cfg ra t ⋆ (Reserve e (recG.bodySp t.regs.SP.toBitVec) ⋆ F))) ∧
        (recSpec.clobbers recPath).Agree m'.data m''.data) ∧ st = m'') ?_ ?_
  rotate_left
  · -- The retry block, from the TLS block's end, then its end, a stop.
    rintro ⟨md, pc⟩ hpc - ⟨hx9, hag, hmem⟩
    simp only at hpc
    subst hpc
    obtain ⟨v, hv⟩ := rec_frameInv_obj hm
    have hr := rec_retry M htag hal md (by
        show (md.regs.getXReg .X9).toBitVec = _
        rw [show md.regs.getXReg .X9 = md.regs.X9 from rfl, hx9]
        rfl)
      (known_of_unknown (memory_eq_iff.mp hmem).2 hk)
      (by rw [(memory_eq_iff.mp hmem).1]; exact hv)
    refine hr.seq (fun m'' h14 hinv hq => Guarantee.at_stop (inv := (· = m'')) (post := (· = m''))
      ?_ rfl rfl) ?_
    · refine .inl ⟨⟨12, by rw [rec_exits]; simp, h14⟩, ?_⟩
      rw [hinv.2.1.2.1 rfl, hag.2.1 rfl]
      exact hsB
    · rintro u ⟨-, hag', -⟩ hne
      refine rec_notStop hE ?_ hne
      rw [hag'.2.1 rfl, hag.2.1 rfl]
      exact hsB
  · -- The TLS block's states are not stops.
    rintro u ⟨k, hk3, hpc, hag, -⟩ hne
    refine rec_notStop hE (by rw [hag.2.1 rfl]; exact hsB) ?_
    rw [hpc]
    have h : ∀ k ≤ 3, addr (6 + k) ≠ addr 9 → addr (6 + k) ≠ addr 14 := by decide +kernel
    exact h k hk3 (hpc ▸ hne)
  -- `FrameInv` at a state after both blocks' changes.
  have hfi : ∀ m' u : MachineData, ({ xregs := [.X9] } : Clobbers).Agree m m' →
      (recSpec.clobbers recPath).Agree m' u →
      (∃ v, u.dmem =⋆ Atomic.Cell .W64 (recA th o) v ⋆
        (FrameParts recCfg.cfg ra t ⋆ (Reserve e (recG.bodySp t.regs.SP.toBitVec) ⋆ F))) →
      FrameInv recCfg.cfg e (ObjAny (recA th o) ⋆ F) ra t u := fun m' u h₁ h₂ hmem =>
    rec_frameInv_of hm ((h₂.2.1 rfl).trans (h₁.2.1 rfl))
      ((h₂.1 .X29 (by simp [retry_xregs])).trans (h₁.1 .X29 (by simp)))
      (fun r => (h₂.1 _ (by cases r <;> simp [retry_xregs, CalleeSaved.xreg])).trans
        (h₁.1 _ (by cases r <;> simp [CalleeSaved.xreg]))) hmem
  have h14 : addr 14 ≠ addr 4 := by decide +kernel
  refine hseq.weaken ?_ ?_
  · rintro u (⟨k, hk3, hpc, hag, hmem⟩ | ⟨m', -, ⟨-, hag, -⟩, hJ⟩)
    · refine rec_contInv M Jx (hfi u.data u.data hag (Clobbers.Agree.refl _ _)
        (by rw [(memory_eq_iff.mp hmem).1]; exact rec_frameInv_obj hm)) fun h => ?_
      have h' := rec_callAt h
      rw [hpc] at h'
      have h6 : ∀ k ≤ 3, addr (6 + k) ≠ addr 4 := by decide +kernel
      exact h6 k hk3 h'
    · rcases hJ with ⟨hmem, hag', hnc⟩ | ⟨m'', hpc, ⟨hmem, hag'⟩, rfl⟩
      · refine rec_contInv M Jx (hfi m'.data u.data hag hag' hmem) fun h => ?_
        by_cases hpc : u.pc = addr 14
        · exact h14 (hpc.symm.trans (rec_callAt h))
        · exact hnc hpc h
      · exact rec_contInv M Jx (hfi m'.data u.data hag hag' hmem)
          fun h => h14 (hpc.symm.trans (rec_callAt h))
  · rintro u - ⟨m', -, ⟨-, hag, hmem'⟩, m'', hpc, ⟨hmem, hag'⟩, rfl⟩
    refine ⟨⟨⟨12, by rw [rec_exits]; simp, hpc⟩, ?_⟩, hfi m'.data u.data hag hag' hmem, ?_, ?_⟩
    · rw [hag'.2.1 rfl, hag.2.1 rfl]
      exact hsB
    · exact known_of_unknown ((hag'.2.2.2.2.1 rfl).trans (memory_eq_iff.mp hmem').2) hk
    · exact hag'.2.2.2.2.2.2.trans (hag.2.2.2.2.2.2.trans htp)

/-! ## The recursive callee -/

/-- The entry and the final `ret` are CIE-row addresses. -/
theorem rec_cie : cieCode recCfg recParts recW 0 (addr 0) ∧ cieCode recCfg recParts recW 0 (addr 15) := by
  have hb : ∀ j ∈ [2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14], addr 0 ≠ addr (0 + j) ∧
      addr 15 ≠ addr (0 + j) := by decide +kernel
  refine ⟨⟨⟨0, by rw [rec_cieIdx]; simp, by rw [recW_exe]⟩, ?_⟩,
    ⟨⟨15, by rw [rec_cieIdx]; simp, by rw [recW_exe]⟩, ?_⟩⟩
  · rintro ⟨j, hj, hpc⟩
    rw [rec_bodyIdx] at hj
    rw [recW_exe] at hpc
    exact (hb j hj).1 hpc
  · rintro ⟨j, hj, hpc⟩
    rw [rec_bodyIdx] at hj
    rw [recW_exe] at hpc
    exact (hb j hj).2 hpc

/-- Both are unsigned-row addresses: the frame does not sign. -/
theorem rec_unsigned : signedCode recCfg recParts recW 0 (addr 0) = false ∧
    signedCode recCfg recParts recW 0 (addr 15) = false := by
  decide +kernel

/-- **At an unsigned row, the boundary is the unsigned one**: `x30` the continuation. -/
theorem nestedAt_unsigned [PACFunction] {Signed : Int64 → Bool} {pc : Int64}
    (h : Signed pc = false) {s : MachineData} {ret : Int64} {u : MachineState}
    (h30 : u.data.regs.X30.toInt64 = ret) (hsr : AAPCS64.SavedRegs s u.data) :
    NestedAt (Signed pc) s ret u := by
  rw [h]
  exact ⟨h30, hsr⟩

/-- The caller's unwind cells, from its frame's parts kept. -/
theorem keepsF_rec {F : Mem 64 → Prop} {ra : Int64} {t : MachineData} {u : MachineState}
    (h : KeepsF (FrameParts recCfg.cfg ra t ⋆ F) u) : UnwindCells recCfg.cfg ra t u.data :=
  rec_cells h

/-- `F` kept beside the frame's parts is `F` kept. -/
theorem keepsF_right {X F : Mem 64 → Prop} {u : MachineState} (h : KeepsF (X ⋆ F) u) : KeepsF F u :=
  keepsF_of h

/-- **The recursive call's callee**, from the contract at depth `n`: at the entry the call
reaches (`Called`, which keeps every register but `x16`, `x17` and `x30`, and memory), the run
to the return to `ret` at the body's `sp` keeps the caller's cells and `RecK`, stays out of the
caller's own states and is not the caller's stop before it returns. -/
theorem rec_calleeAt [PACFunction] (M : LinkModel) (th : VerifiedAsm.Link.ThreadTls) (o : Int64)
    {n : Nat} (hIH : RecContract M th o n) {e : Nat} (he : 16 * (n + 1) ≤ e) {F : Mem 64 → Prop}
    {ra : Int64} {t s : MachineData} (hs : FrameInv recCfg.cfg e (ObjAny (recA th o) ⋆ F) ra t s)
    (hx0 : s.regs.X0 = n.toUInt64) (htp : s.tpidrEL0 = th.tp.toUInt64)
    (hk : Known s (recA th o) 8) {ret : Int64} (hret : ret = addr 6) {Rc : Mem 64 → Prop}
    (hRc : Rc = ObjAny (recA th o) ⋆ (FrameParts recCfg.cfg ra t ⋆ F))
    {InFn InCie : Int64 → Prop} {Signed : Int64 → Bool} (hcie : InCie (addr 0) ∧ InCie (addr 15))
    (hsg : Signed (addr 0) = false ∧ Signed (addr 15) = false)
    {en : MachineState} (hc : Called (addr 0) ret s en) :
    CalleeAt M.resolver recX ret (recG.bodySp t.regs.SP.toBitVec) e [] Rc Rc (recStop ra t)
      (fun u => UnwindCells recCfg.cfg ra t u.data ∧ RecK F t u)
      (OwnState InFn InCie Signed s ret)
      (fun en u => Known u (recA th o) 8 ∧ u.tpidrEL0 = en.tpidrEL0) en := by
  intro hargs
  subst hRc hret
  obtain ⟨md, pc⟩ := en
  obtain ⟨hpc, -, h30, hkp⟩ := hc
  simp only at hpc
  subst hpc
  have hE : 16 + e ≤ t.regs.SP.toBitVec.toNat := by
    have := hs.2.1
    rw [rec_N, rec_realignMax] at this
    omega
  have hB : md.regs.SP.toBitVec = recG.bodySp t.regs.SP.toBitVec := by
    rw [hkp.sp]; exact hs.2.2.1
  have hBn := rec_bodySp_toNat (E := t.regs.SP.toBitVec) (by omega)
  have hcallE : AAPCS64.Call (stackNeed recCfg.cfg (e - 16) md)
      (ObjAny (recA th o) ⋆ (FrameParts recCfg.cfg ra t ⋆ F)) (addr 6) md := by
    rw [rec_stackNeed, show 16 + (e - 16) = e by omega]
    have h := hargs
    rw [show (Eq (([] : List UInt8).At md.regs.SP.toBitVec) : Mem 64 → Prop) = emp from
      args_nil _, emp_sep] at h
    exact h
  have hx0' : md.regs.X0 = n.toUInt64 := by
    have := hkp.xreg (r := .X0) (by simp)
    exact this.trans hx0
  obtain ⟨hG, -⟩ := hIH (e - 16) (by omega) (FrameParts recCfg.cfg ra t ⋆ F) (addr 6) md hx0'
    (by rw [hB, hBn]; omega) hcallE (hkp.1.2.2.2.2.2.2.trans htp)
    (known_of_unknown (memory_eq_iff.mp hkp.2).2 hk) (by decide +kernel) (by decide +kernel)
  have hG' := hG.congrStop (S' := Returned (addr 6) (recG.bodySp t.regs.SP.toBitVec))
    (fun st => by rw [hB])
  have hE' : recG.bodySp t.regs.SP.toBitVec ≠ t.regs.SP.toBitVec := rec_bodySp_ne (by omega)
  refine (hG'.stopOr (S' := recStop ra t) fun tr u hr hnr hst => ?_).weaken ?_ ?_
  · -- No state of the callee before its return is the caller's stop.
    obtain ⟨hle, hat, -⟩ := (hG'.safe.inv tr u hr).2
    rw [hB, hBn] at hle
    rcases hst with ⟨⟨j, hj, hpc⟩, hsp⟩ | ⟨-, hsp⟩
    · rw [rec_exits, List.mem_singleton] at hj
      subst hj
      obtain ⟨hpc' | hpc' | hpc', -⟩ := hat (by rw [hsp, hB])
      · exact absurd (hpc.symm.trans hpc') (by decide +kernel)
      · exact absurd (hpc.symm.trans hpc') (by decide +kernel)
      · exact hnr ⟨hpc', hsp⟩
    · rw [hsp] at hle
      omega
  · rintro u ⟨hseg, hle, hat, hkF⟩
    rw [hB] at hle hat
    refine ⟨⟨keepsF_rec hkF, hle, keepsF_right hkF⟩, fun hsp hown => ?_, hseg.spAligned⟩
    obtain ⟨hpc | hpc | hpc, h30', hsr⟩ := hat hsp
    · exact absurd ⟨by rw [hpc]; exact hcie.1,
        nestedAt_unsigned (by rw [hpc]; exact hsg.1) h30'
          (savedRegs_trans (savedRegs_of_keeps hkp) hsr)⟩ hown.2
    · exact absurd ⟨by rw [hpc]; exact hcie.2,
        nestedAt_unsigned (by rw [hpc]; exact hsg.2) h30'
          (savedRegs_trans (savedRegs_of_keeps hkp) hsr)⟩ hown.2
    · exact ⟨hpc, hsp⟩
  · rintro u - ⟨hret, hsa, hRet, hQ⟩
    refine ⟨by rw [← hB]; exact hret, hsa, ?_, hQ⟩
    rw [rec_stackNeed, show 16 + (e - 16) = e by omega] at hRet
    simp only [List.length_nil, owned_zero, emp_sep]
    exact hRet

/-! ## The guard -/

theorem rec_get2 : (recUnit recOff)[2]? = some (.instr ⟨.W64, .CBZ (.low (.reg .X0) .W64)
    (.label ".Lrec_base")⟩) := rfl

/-- `cbz x0` taken: to the base case's label, `addr 6`. -/
theorem rec_cbz_taken [PACFunction] (Rs : SymbolResolver) (s : MachineData) (h : s.regs.X0 = 0) :
    @step1 _ Rs (recUnit recOff).toExecutable ⟨s, addr 2⟩
      (· = ⟨s, addr 6⟩) := by
  rw [Step.step1_at Rs rec_get2, Interp.cbz]
  have h0 : s.regs.getRegOrZr (.low (.reg .X0) .W64) = 0 := by
    simp only [getRegOrZr_low_reg, RegWidth.bits, BitVec.setWidth_eq]
    show s.regs.X0.toBitVec = 0
    rw [h]; rfl
  simp only [h0, ite_true, Kraken.Effects.All]
  congr 1
  simp only [ConstExpr.evalBranchTarget, ConstExpr.interp!]
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (p := recUnit recOff) (k := 5)
    (by decide +kernel))]
  decide +kernel

/-- `cbz x0` not taken. -/
theorem rec_cbz_not [PACFunction] (Rs : SymbolResolver) (s : MachineData) (h : s.regs.X0 ≠ 0) :
    StepTo Rs (recUnit recOff) 2 s s := by
  show step1 _ _ _
  rw [Step.step1_at Rs rec_get2, Interp.cbz]
  have h0 : s.regs.getRegOrZr (.low (.reg .X0) .W64) ≠ 0 := by
    simp only [getRegOrZr_low_reg, RegWidth.bits, BitVec.setWidth_eq]
    intro h'
    exact h (UInt64.toBitVec_inj.mp h')
  simp only [h0, ite_false, Kraken.Effects.All]

/-- `sub x0, x0, #1`. -/
theorem rec_sub [PACFunction] (Rs : SymbolResolver) (s : MachineData) {n : Nat}
    (h : s.regs.X0 = (n + 1).toUInt64) :
    StepTo Rs (recUnit recOff) 3 s { s with regs := s.regs.setXReg .X0 n.toUInt64.toBitVec } := by
  have := subImm_step (R := Rs) (p := recUnit recOff) (k := 3) (s := s) (d := xs .X0)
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

/-! ## The body at depth 0 -/

/-- **The body at depth 0**: `cbz` is taken, to the continuation. -/
theorem rec_body0 [PACFunction] (M : LinkModel) (th : VerifiedAsm.Link.ThreadTls) (o : Int64)
    (hwf : th.Wf M.toLinkCore) (ho : M.tprel recSym = some o)
    (hrange : 0 ≤ o.toInt ∧ o.toInt < 2 ^ 24)
    (htag : tagged (recA th o) = false) (hal : Aligned (recA th o) 8) : BodyOK M th o 0 := by
  intro e _ F ra t _ _ hx0 hroom _ htp hk _ _ s hs hsa hek
  have hs0 : s.regs.X0 = 0 := hsa.1.trans hx0
  have hc := rec_cont M th o hwf ho hrange htag hal htp s s hs hek.1 (known_of_unknown hek.2 hk)
  have hE : 16 ≤ t.regs.SP.toBitVec.toNat := by
    have h' : 16 + e ≤ t.regs.SP.toBitVec.toNat := hroom
    omega
  have hch := Guarantee.chain_then (M := machine) (R := M.resolver) (e := recX)
    (stop := recStop ra t) (n := 1)
    (c := fun i : Nat => if i = 0 then (⟨s, addr 2⟩ : MachineState) else ⟨s, addr 6⟩)
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact ⟨rec_notStop hE hs.2.2.1 (show addr 2 ≠ addr 14 by decide +kernel),
        rec_cbz_taken M.resolver s hs0⟩) hc
  refine hch.weaken ?_ (fun _ _ h => h)
  rintro u (⟨i, hi, rfl⟩ | h)
  · obtain rfl : i = 0 := by omega
    exact rec_contInv M s hs fun h =>
      absurd (rec_callAt h) (show addr 2 ≠ addr 4 by decide +kernel)
  · exact h

/-! ## The body at depth `n + 1`: the recursive call -/

/-- The call site's link: the `CALL26` at `0x4010` against `rec_fn`, with `ld`'s target the
entry `0x4000` (no veneer), for every model. -/
abbrev recNull : Kraken.Label → Bool := fun _ => false
abbrev recT : Kraken.Label → Int → Int → Option Int := fun _ _ _ => some 0x4000

theorem rec_site (M : LinkModel) : M.Call26At recNull recT (addr 4) recName recOff := by
  rw [rec_addr.2.2.2.2.1]
  refine ⟨0x4000, ?_, by decide, by decide⟩
  simp [LinkModel.relocSym, Encode.RelocKind.veneered, Encode.RelocKind.targetClass]

/-- The rest beside the callee's frame: the caller's frame parts, and `F`. -/
theorem rec_Rc (ra : Int64) (t : MachineData) (A : BitVec 64) (F : Mem 64 → Prop) :
    FrameParts recCfg.cfg ra t ⋆
        recG.LocalArea t.regs.SP.toBitVec (Owned recG.A_b (recG.bodyAddr t.regs.SP.toBitVec)) ⋆
        Owned (recG.out - ([] : List UInt8).length)
          (recG.bodyAddr t.regs.SP.toBitVec + .ofNat 64 ([] : List UInt8).length) ⋆
        LinkModel.CallReady .branch 0 (addr 0) (ObjAny A ⋆ F) =
      ObjAny A ⋆ (FrameParts recCfg.cfg ra t ⋆ F) := by
  have hL : recG.LocalArea t.regs.SP.toBitVec (Owned recG.A_b (recG.bodyAddr t.regs.SP.toBitVec))
      = emp := by
    rw [rec_localArea, rec_A_b, owned_zero]
    funext m
    simp only [emp, and_self]
  rw [hL, show recG.out - ([] : List UInt8).length = 0 from rfl, owned_zero, sep_emp, sep_emp]
  show FrameParts recCfg.cfg ra t ⋆ (ObjAny A ⋆ F) = _
  rw [sep_comm_l]

/-- The call site's frame, with no stack arguments. -/
theorem rec_callFrame {e : Nat} {R : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (hs : FrameInv recCfg.cfg e R ra t s) :
    FrameInvS recCfg.cfg e (Args [] (recG.bodyAddr t.regs.SP.toBitVec) ⋆
      Owned (recG.out - ([] : List UInt8).length)
        (recG.bodyAddr t.regs.SP.toBitVec + .ofNat 64 ([] : List UInt8).length) ⋆
      Owned recG.A_b (recG.bodyAddr t.regs.SP.toBitVec)) R ra t s := by
  rw [args_nil, show recG.out - ([] : List UInt8).length = 0 from rfl, owned_zero, emp_sep,
    emp_sep]
  exact hs

/-- **The body at depth `n + 1`**, from the contract at depth `n`: `cbz` falls through, `sub`
makes `x0 = n`, then the call rule at the `bl`, whose callee is the function at depth `n`
(`rec_calleeAt`) and whose continuation is `rec_cont`. -/
theorem rec_bodyStep [PACFunction] (M : LinkModel) (th : VerifiedAsm.Link.ThreadTls) (o : Int64)
    (hval : M.addrValue recNull recName = some (addr 0))
    (hwf : th.Wf M.toLinkCore) (ho : M.tprel recSym = some o)
    (hrange : 0 ≤ o.toInt ∧ o.toInt < 2 ^ 24)
    (htag : tagged (recA th o) = false) (hal : Aligned (recA th o) 8) {n : Nat}
    (hIH : RecContract M th o n) : BodyOK M th o (n + 1) := by
  intro e he F ra t _ _ hx0 hroom _ htp hk _ _ s hs hsa hek
  have hroom' : 16 + e ≤ t.regs.SP.toBitVec.toNat := hroom
  have hE : 16 ≤ t.regs.SP.toBitVec.toNat := by omega
  have hn : n + 1 < 2 ^ 64 := by have := t.regs.SP.toBitVec.isLt; omega
  have hsx : s.regs.X0 = (n + 1).toUInt64 := hsa.1.trans hx0
  have hne : s.regs.X0 ≠ 0 := by
    rw [hsx]
    intro h
    have := congrArg UInt64.toNat h
    simp [Nat.toUInt64] at this
    omega
  let s₁ : MachineData := { s with regs := s.regs.setXReg .X0 n.toUInt64.toBitVec }
  have hs' : FrameInv recCfg.cfg e (ObjAny (recA th o) ⋆ F) ra t s := hs
  have hs₁ : FrameInv recCfg.cfg e (ObjAny (recA th o) ⋆ F) ra t s₁ :=
    rec_frameInv_of hs' (SP_setXReg' _ _ _)
      (by
        show (s.regs.setXReg .X0 _).getXReg .X29 = s.regs.getXReg .X29
        exact getXReg_setXReg_ne _ _ (by intro h; cases h))
      (fun r => getXReg_setXReg_ne _ _ (by cases r <;> intro h <;> cases h))
      (rec_frameInv_obj (m := s) hs')
  have hx0₁ : s₁.regs.X0 = n.toUInt64 := by
    show (s.regs.setXReg .X0 _).getXReg .X0 = _
    rw [getXReg_setXReg_self]
  have hk₁ : Known s₁ (recA th o) 8 := known_of_unknown hek.2 hk
  have htp₁ : s₁.tpidrEL0 = th.tp.toUInt64 := hek.1.trans htp
  have hnsk : ¬(false = true ∧ addr 0 = 0) := fun h => absurd h.1 (by decide)
  have hB₁ : s₁.regs.SP.toBitVec = recG.bodySp t.regs.SP.toBitVec := hs₁.2.2.1
  let P : Int64 := (recUnit recOff).toExecutable.addrOf ((enter recCfg).prog ++ guardCode).length
  let ret : Int64 := P + callBytes .nonPic false
  have hret : ret = addr 6 := by decide +kernel
  have hrule := callRuleP_correct recCfg.cfg rfl .nonPic false recName ".Lrec_skip" recOff
    ((enter recCfg).prog ++ guardCode) recRest M recNull (addr 0) 0 recT e []
    (Owned recG.A_b (recG.bodyAddr t.regs.SP.toBitVec))
    (Owned recG.A_b (recG.bodyAddr t.regs.SP.toBitVec))
    (ObjAny (recA th o) ⋆ F) (ObjAny (recA th o) ⋆ F) ra t (recStop ra t)
    (OwnState (fnCode recCfg recParts recW 0) (cieCode recCfg recParts recW 0)
      (signedCode recCfg recParts recW 0) s₁ ret)
    (RecK F t) (· = s₁) (fun en u => Known u (recA th o) 8 ∧ u.tpidrEL0 = en.tpidrEL0)
    (fun _ _ _ u => SpAligned u.data ∧ recI M ra t u ∧ RecJb F t s u)
    (fun _ _ _ st => recAtExit t st ∧
      FrameInv recCfg.cfg e (ObjAny (recA th o) ⋆ F) ra t st.data ∧ RecQ (recA th o) t st.data)
    rfl (Nat.zero_le _) ?_ ?_ (fun h => absurd h hnsk) rec_a64 rfl hval
    (fun _ => by decide +kernel) (fun _ => by decide +kernel) ?_ ?_
    (fun h => by simp [CodeModel.callAccess] at h) ?_ ?_ s₁ rfl
  rotate_left
  · rintro _ rfl
    exact rec_callFrame hs₁
  · rintro _ rfl u rfl
    exact ⟨by rw [hB₁]; exact Nat.le_refl _, keepsF_of hs₁.2.2.2.2.2.2⟩
  · rintro _ rfl u rfl
    exact rec_notStop hE hB₁ (show P ≠ addr 14 by decide +kernel)
  · intro _
    refine ⟨rec_site M, ?_⟩
    rw [show P + recOff = addr 0 by decide +kernel]
    exact AlignedVeneerAvoiding.refl _ _ _ _ _
  · rintro - _ rfl en ⟨_, _, _, _, _, _, _, hE'⟩
    exact rec_calleeAt M th o hIH he hs₁ hx0₁ htp₁ hk₁ hret (rec_Rc ra t _ F) rec_cie rec_unsigned
      (hE'.2 hnsk).1
  · rintro _ rfl en ⟨_, _, _, _, _, _, _, hE'⟩ ⟨md, pc⟩ ⟨-, -, hb⟩
    obtain ⟨⟨hpc, -⟩, -, hfi, hk', htp'⟩ := hb hnsk
    have hc := (hE'.2 hnsk).1
    simp only at hpc
    rw [show pc = addr 6 by rw [hpc]; exact hret]
    exact rec_cont M th o hwf ho hrange htag hal htp s md hfi.toFrameInv
      (htp'.trans (hc.2.2.2.1.2.2.2.2.2.2.trans hek.1)) hk'
  -- The `bl` enters a valid callee: the function at depth `n`.
  have hEV : EntersValidCalleeP M.resolver recX recCfg.cfg (recG.bodySp t.regs.SP.toBitVec)
      (· = addr 0)
      (UnwindCells recCfg.cfg ra t)
      (OwnState (fnCode recCfg recParts recW 0) (cieCode recCfg recParts recW 0)
      (signedCode recCfg recParts recW 0) s₁) ⟨s₁, P⟩ := by
    refine EntersValidCalleeP.of_bl M.resolver (W := recUnit recOff) (k := 4) (off := recOff) rfl
      hs₁.sp_aligned hB₁ (Stop := recStop ra t)
      (Keep := fun u => UnwindCells recCfg.cfg ra t u.data ∧ RecK F t u)
      (Own := OwnState (fnCode recCfg recParts recW 0) (cieCode recCfg recParts recW 0)
        (signedCode recCfg recParts recW 0) s₁ ((recUnit recOff).toExecutable.addrOf (4 + 1)))
      (a := addr 0) (Pv := fun _ => True) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_ trivial ?_ (fun _ h => h.1) (fun _ h => h)
    · rw [show (recUnit recOff).toExecutable.addrOf 4 + recOff = addr 0 by decide +kernel]
      exact AlignedVeneerAvoiding.refl _ _ _ _ _
    · rintro t' ⟨_, -, -, hc⟩
      refine (rec_calleeAt M th o hIH he hs₁ hx0₁ htp₁ hk₁ (by decide +kernel)
        (rec_Rc ra t _ F) rec_cie rec_unsigned hc
        (FrameInvS.callArgs (Nat.zero_le _) (rec_callFrame hs₁) hc.2.2.2 hc.2.2.1)).weaken
        (fun _ h => h) (fun _ _ h => ⟨h.1, h.2.2.1.2.1, fun h => absurd h (by decide)⟩)
  have hbl : BodyInvP recCfg.cfg ra t M.resolver recX (bodyCode recCfg recParts recW 0)
      (OwnState (fnCode recCfg recParts recW 0) (cieCode recCfg recParts recW 0)
      (signedCode recCfg recParts recW 0)) (· = addr 0)
      (fun brPc pc => ∃ b ∈ dispatchBrs recCfg recParts,
        brPc = (recUnit recOff).toExecutable.addrOf (0 + headLen recCfg + b.1) ∧
          ∃ l ∈ b.2, (recUnit recOff).toExecutable.labels.label? l = some pc) ⟨s₁, P⟩ :=
    fun _ _ => ⟨⟨hs₁.unwindCells, fun h => absurd h (by decide), hs₁.2.2.2.1⟩, fun _ => hEV,
      fun h => absurd h (rec_noBr _)⟩
  have hIn : ∀ u : MachineState, bodyCode recCfg recParts recW 0 u.pc →
      OwnState (fnCode recCfg recParts recW 0) (cieCode recCfg recParts recW 0)
      (signedCode recCfg recParts recW 0) s₁ ret u :=
    fun _ h => ownState_of_bodyCode h
  have hcall : Guarantee machine M.resolver recX (recStop ra t)
      (fun u => SpAligned u.data ∧ recI M ra t u ∧ RecJb F t s u)
      (fun st => recAtExit t st ∧ FrameInv recCfg.cfg e (ObjAny (recA th o) ⋆ F) ra t st.data ∧
        RecQ (recA th o) t st.data) ⟨s₁, addr 4⟩ := by
    refine hrule.1.weaken ?_ ?_
    · rintro u (⟨hseg, hnh⟩ | ⟨-, hcs, hnh⟩ | ⟨_, _, -, -, hJ⟩)
      · refine ⟨hseg.1, bodyInvP_of_callSeg
          (Halt := fun st => Returned ret (recG.bodySp t.regs.SP.toBitVec) st ∨ recStop ra t st)
          (h := ⟨hseg, hnh⟩) hIn (fun _ h => Or.inl h) ?_,
          hseg.2.2.1⟩
        rintro u' rfl
        exact hbl
      · exact ⟨hcs.1, bodyInvP_of_calleeSeg
          (Halt := fun st => Returned ret (recG.bodySp t.regs.SP.toBitVec) st ∨ recStop ra t st)
          (h := ⟨hcs, hnh⟩) hIn (fun _ h => Or.inl h),
          hcs.2.2.1⟩
      · exact hJ
    · rintro u - ⟨_, _, -, -, hQ⟩
      exact hQ
  have hch := Guarantee.chain_then (M := machine) (R := M.resolver) (e := recX)
    (stop := recStop ra t) (n := 2)
    (c := fun i : Nat => if i = 0 then (⟨s, addr 2⟩ : MachineState) else if i = 1 then ⟨s, addr 3⟩
      else ⟨s₁, addr 4⟩)
    (fun i hi => by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨rec_notStop hE hs.2.2.1 (show addr 2 ≠ addr 14 by decide +kernel),
          rec_cbz_not M.resolver s hne⟩
      · exact ⟨rec_notStop hE hs.2.2.1 (show addr 3 ≠ addr 14 by decide +kernel),
          rec_sub M.resolver s hsx⟩) hcall
  refine hch.weaken ?_ (fun _ _ h => h)
  rintro u (⟨i, hi, rfl⟩ | h)
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact rec_contInv M s hs fun h =>
        absurd (rec_callAt h) (show addr 2 ≠ addr 4 by decide +kernel)
    · exact rec_contInv M s hs fun h =>
        absurd (rec_callAt h) (show addr 3 ≠ addr 4 by decide +kernel)
  · exact h

/-! ## The function, at every depth -/

/-- **The recursive function is correct at every depth** `n`, by induction: under the link
model's binding of `rec_fn` to its entry, a well-formed thread whose `rec_tls` is at the
local-exec offset `o` in range, and an untagged, 8-aligned object, `RecContract` holds: the
function's raw-run guarantee to its first return, with `AAPCS64.Ret` there and `RecQ`,
`FnSegInv` and `ActInv` at every state, and its trace decomposition (`FnStates`). -/
theorem rec_correct [PACFunction] (M : LinkModel) (th : VerifiedAsm.Link.ThreadTls) (o : Int64)
    (hval : M.addrValue recNull recName = some (addr 0))
    (hwf : th.Wf M.toLinkCore) (ho : M.tprel recSym = some o)
    (hrange : 0 ≤ o.toInt ∧ o.toInt < 2 ^ 24)
    (htag : tagged (recA th o) = false) (hal : Aligned (recA th o) 8) :
    ∀ n, RecContract M th o n
  | 0 => rec_of_body M th o 0 (rec_body0 M th o hwf ho hrange htag hal)
  | n + 1 => rec_of_body M th o (n + 1) (rec_bodyStep M th o hval hwf ho hrange htag hal
      (rec_correct M th o hval hwf ho hrange htag hal n))

end A64FunctionProgressingTests
