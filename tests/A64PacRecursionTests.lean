/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Frame.Proof.FunctionP
import AArch64Asm.Frame.Proof.FnStates
import AArch64Asm.Frame.Proof.Boundary
import AArch64Asm.Frame.Proof.CallExample

/-!
# The signed recursive acceptance proof (milestone 21, step 21.8b)

A recursive framed function with return-address signing, `pr_fn`, proved at every depth `n` over raw
runs, under every PAuth state: with FEAT_PAuth absent (`pauth = none`, `paciasp` and `autiasp` do
nothing) and present (`pauth = some pa`, the record holds the link-register value: the return
address signed with key A, or itself when key A is disabled). Its frame has a record and a frame
pointer (`N = 16`) and `pacRet = some .adjacent` (`paciasp` first, `autiasp; ret` last). Its body is
one part, `Frame.function`'s (`prParts_function`): `cbz x0, .Lpr_base; sub x0, x0, #1; bl pr_fn;
.Lpr_base:`, so the call's continuation is the epilogue's entry.

The unit is linked at a fixed AArch64 layout (`0x4000`, the `bl` resolved to the entry), so
every address is a literal:

| index | address           | code                                    | row                |
|-------|-------------------|-----------------------------------------|--------------------|
| 0     | `0x4000`          | `paciasp`                               | CIE, unsigned      |
| 1     | `0x4004`          | `stp x29, x30, [sp, #-16]!`             | CIE, signed        |
| 2     | `0x4008`          | `add x29, sp, #0`                       | signed             |
| 3–5   | `0x400c`–`0x4014` | `cbz`, `sub`, `bl`                      | the body's, signed |
| 6, 7  | `0x4018`          | `.Lpr_base:`, `ldp x29, x30, [sp], #16` | the body's, signed |
| 8     | `0x401c`          | `autiasp`                               | CIE, signed        |
| 9     | `0x4020`          | `ret`                                   | CIE, unsigned      |

**The statement** (`pr_correct`): `PrContract n` at every `n`, which is `FunctionContractPK`'s
conclusion for this function with every premise discharged: from `AAPCS64.Call` with `x0 = n`,
an allowance `e ≥ 16 n` for the callees, any frame `F`, a PAuth state in which the frame can sign
(`PacReady`) and the continuation `0x4018` is signable, and any return address but the frame
code's, the raw-run guarantee to the first return (`AAPCS64.Ret` there, the keys kept) with
`FnSegInv` at every state, and the trace decomposition `FnStates`. `pr_correct_none` and
`pr_correct_some` are its two PAuth regimes.

**The proof**, by induction on `n` (`pr_of_body`, from `functionPK_correct`):
* `ReturnsOnce` from the frame's addresses (`ReturnsOnce.of_frame`);
* the body at depth 0: `cbz` taken, to the exit (`pr_body0`);
* the body at depth `n + 1` (`pr_bodyStep`): `cbz` and `sub`, then the call rule
  (`callRuleP_correct`) at the `bl`, whose callee is the function at depth `n` (`pr_calleeAt`),
  and whose continuation is the exit.

The callee's states are kept out of the caller's own by the library's boundary theorems, with
no hand-written activation invariant: `FnStates.staysOut` (at the caller's `sp` the callee is at
its entry, after `paciasp` with `x30` signed with the caller's `sp`, at `autiasp` with `x30`
signed, at the `ret` with `x30` the continuation, or returned, each at a CIE row whose signing
state `NestedAt` reads), and `FnStates.within` (`sp` never above the callee's entry, the caller's
frame kept). Their rows premise comes from the function's emission (`prParts_function`, with
`Frame.function`'s check `boundaryRows`, by `function_boundaryRows`).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm
open AArch64Asm AArch64Asm.Link AArch64Asm.Frame
open AArch64Asm.Frame.CallExample (castLayout toExecutable_cast args_nil)

namespace A64PacRecursionTests

/-! ## The function -/

/-- The frame: a record and a frame pointer (`N = 16`, `x29 = E − 16`), no saved registers and
no body area, the return address signed (`paciasp`; `autiasp; ret`). -/
def prCfg : CheckedFrameConfig := ⟨{ framePointer := true, pacRet := some .adjacent }, by decide⟩

def prName : String := "pr_fn"

def guardCode : Code := [Emit.cbz .X0 (.label ".Lpr_base"), subImm (xs .X0) (xs .X0) 1]
def callCode : Code := CodeModel.call .nonPic false prName ".Lpr_skip"

/-- The body, as the program builder takes it. -/
def prPart : FnPart :=
  .code { prog := guardCode ++ callCode ++ [.label ".Lpr_base"],
          clobbers := { xregs := [.X0, .X30] } }
def prParts : List FnPart := [prPart]

theorem prParts_labels : FnPart.bodyLabels prParts =
    (∅ : Std.HashSet Kraken.Label).insert ".Lpr_base" := rfl

theorem prParts_contains (l : Kraken.Label) : (FnPart.bodyLabels prParts).contains l =
    (".Lpr_base" == l) := by
  rw [prParts_labels, Std.HashSet.contains_insert, Std.HashSet.contains_empty, Bool.or_false]

theorem prParts_dynCount : FnPart.bodyDynCount prParts = ∅ := rfl

theorem prPart_problem : prPart.problem? (FnPart.Ctx.of prCfg.cfg prName prParts) = none := by
  unfold FnPart.Ctx.of
  simp (config := { decide := true }) only [prPart, FnPart.problem?, List.findSome?_cons,
    guardCode, callCode, CodeModel.call, Emit.callSeq, CodeModel.callAccess, Emit.bl, Emit.ins,
    Emit.cbz, List.cons_append, List.nil_append, FnPart.directiveProblem, FnPart.callProblem,
    FnPart.targetProblem, FnPart.branchTarget?, prParts_contains, prParts_dynCount,
    Std.HashMap.contains_empty, Bool.or_false]
  decide +kernel

/-- The emission's boundary-rows check accepts the function (`boundaryRows`, evaluated). -/
theorem pr_rows : boundaryRows prCfg prParts = true := by decide +kernel

theorem prParts_function : ∃ items, Frame.function prCfg.cfg prName prParts = .ok items := by
  have hg : guardCheck prCfg prName prParts = true := by decide +kernel
  simp only [Frame.function, Frame.functionWith, FrameConfig.checked_cfg, bind, Except.bind, hg,
    pr_rows, Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have h0 := prPart_problem
  generalize FnPart.Ctx.of prCfg.cfg prName prParts = cx at h0 ⊢
  simp only [prParts, List.forIn_cons, List.forIn_nil, h0]
  exact ⟨_, rfl⟩

/-- The function, linked: the `bl` resolved to `off`. -/
def prFl (off : Int64) : Code :=
  (sign prCfg).prog ++ ((enter prCfg).prog ++ ((guardCode ++ (Seq.blRel off ++
    ([.label ".Lpr_base"] ++ []))) ++ (epilogue prCfg).prog))

/-- The body after the call, and the epilogue. -/
def prRest : Code := [.label ".Lpr_base"] ++ (epilogue prCfg).prog

/-- The unit, as `CallRuleP` splits it at the call: nothing before the function, nothing after. -/
abbrev prUnit (off : Int64) : Code :=
  callUnit ((sign prCfg).prog ++ (enter prCfg).prog ++ guardCode) .nonPic false prName
    ".Lpr_skip" off prRest

theorem prUnit_eq (off : Int64) : prUnit off = [] ++ (prFl off ++ []) := by
  simp [prFl, prRest, linkedCall, CodeModel.callAccess]

theorem prParts_linked (off : Int64) :
    LinkedAs (fnProg prCfg prName prParts) (prFl off) := by
  rw [fnProg, enter_label prCfg (by decide) (probeLabel prName) defaultProbeLabel]
  have h := linkedAs_call CodeModel.nonPic false prName ".Lpr_skip" off
  simp only [linkedCall, CodeModel.callAccess] at h
  refine LinkedAs.append (LinkedAs.refl _) (LinkedAs.append (LinkedAs.refl _)
    (LinkedAs.append ?_ (LinkedAs.refl _)))
  simp only [bodyProg, prParts, prPart, List.append_assoc, List.append_nil]
  exact LinkedAs.append (LinkedAs.refl _) (LinkedAs.append h (LinkedAs.refl _))

/-! ## The unit's layout: four-byte instructions from `0x4000`, the call at `-20` -/

/-- The call's displacement: from the `bl` at `0x4014` to the entry at `0x4000`. -/
abbrev prOff : Int64 := -20

@[instance_reducible]
def prLayout : WellFormedLayout (prUnit prOff) where
  start := 0x4000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] prLayout

/-- The unit's addresses. -/
abbrev addr (k : Nat) : Int64 := (prUnit prOff).toExecutable.addrOf k

theorem pr_addr : addr 0 = 0x4000 ∧ addr 1 = 0x4004 ∧ addr 2 = 0x4008 ∧ addr 3 = 0x400C ∧
    addr 4 = 0x4010 ∧ addr 5 = 0x4014 ∧ addr 6 = 0x4018 ∧ addr 7 = 0x4018 ∧ addr 8 = 0x401C ∧
    addr 9 = 0x4020 ∧ addr 10 = 0x4024 := by
  decide +kernel

theorem pr_len : (prUnit prOff).length = 10 := rfl

theorem pr_a64 : A64Layout (prUnit prOff) := by
  have h : ∀ j < 10, (addr j).toBitVec.toNat % 4 = 0 := by decide +kernel
  refine ⟨fun _ _ _ => rfl, fun j ins hj => h j ?_⟩
  refine Classical.byContradiction fun hn => ?_
  rw [List.getElem?_eq_none (by rw [pr_len]; omega)] at hj
  cases hj

/-- The unit, as `FunctionContractPK` splits it. -/
abbrev prW : Code := [] ++ (prFl prOff ++ [])

instance prWLayout : WellFormedLayout prW := castLayout (prUnit_eq prOff) prLayout

theorem prW_exe : prW.toExecutable = (prUnit prOff).toExecutable :=
  toExecutable_cast (prUnit_eq prOff) prLayout

theorem pr_exits : exits prCfg prParts = [4] := rfl
theorem pr_headLen : headLen prCfg = 3 := rfl
theorem pr_epiRet : epiRet prCfg = 2 := by decide
theorem pr_cieIdx : cieIdx prCfg prParts = [0, 1, 8, 9] := by decide +kernel
theorem pr_signedIdx : signedIdx prCfg prParts = [1, 2, 3, 4, 5, 7, 8] := by decide +kernel
theorem pr_bodyIdx : bodyIdx prCfg prParts = [3, 4, 5, 7] := by decide +kernel

/-- The entry's address is no other instruction's. -/
theorem pr_addr_ne0 : ∀ j, 0 < j → j < (prFl prOff).length →
    addr 0 ≠ addr (([] : Code).length + j) := by
  have h : ∀ j < 10, 0 < j → addr 0 ≠ addr j := by decide +kernel
  intro j hj0 hj
  rw [List.length_nil, Nat.zero_add]
  exact h j hj hj0

/-! ## The frame's geometry -/

/-- The frame's geometry: a 16-byte record at `E − 16`, nothing else. -/
abbrev prG : Geometry := geometry prCfg.cfg

theorem pr_N : prG.N = 16 := rfl
theorem pr_A_b : prG.A_b = 0 := rfl
theorem pr_out : prG.out = 0 := rfl
theorem pr_saveSlots : prG.saveSlots = [] := rfl
theorem pr_gpRegs : prG.gpRegs = [] := rfl
theorem pr_padSize : prG.padSize = 0 := rfl
theorem pr_realignMax : prCfg.cfg.realignMax = 0 := rfl
theorem pr_gap (E : Nat) : prG.gap E = 0 := rfl
theorem pr_bodySp (E : BitVec 64) : prG.bodySp E = .ofNat 64 (E.toNat - 16) := rfl
theorem pr_stackNeed (e : Nat) (t : MachineData) : stackNeed prCfg.cfg e t = 16 + e := by
  show prG.N + prG.gap _ + e = 16 + e
  rw [pr_N, pr_gap]

/-- The body's `sp`, `E − 16`, below `E`. -/
theorem pr_bodySp_toNat {E : BitVec 64} (h : 16 ≤ E.toNat) :
    (prG.bodySp E).toNat = E.toNat - 16 := by
  rw [pr_bodySp, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := E.isLt; omega)

theorem pr_bodySp_ne {E : BitVec 64} (h : 16 ≤ E.toNat) : prG.bodySp E ≠ E := by
  intro he
  have := congrArg BitVec.toNat he
  rw [pr_bodySp_toNat h] at this
  omega

/-! ## Memory -/

/-- No bytes. -/
theorem owned_zero (a : BitVec 64) : Owned 0 a = emp := Owned.zero a

/-- The frame's own parts: the record, and nothing owned besides. -/
theorem pr_frameParts (lr : Int64) (t : MachineData) :
    FrameParts prCfg.cfg lr t = prG.RecordCell t.regs.X29 lr t.regs.SP.toBitVec := by
  simp only [FrameParts, Geometry.GpArea, Geometry.SaveArea, pr_gpRegs, pr_saveSlots,
    List.map_nil, sepAll, pr_padSize, pr_gap, owned_zero, emp_sep, sep_emp]

theorem pr_bodyArea_owned (E : BitVec 64) (a : BitVec 64) :
    prG.BodyArea E (Owned prG.A_b a) = emp := by
  funext m
  simp only [Geometry.BodyArea, pr_A_b, owned_zero, emp, and_self]

theorem pr_localArea (E : BitVec 64) (L : Mem 64 → Prop) :
    prG.LocalArea E L = fun m => m = ∅ ∧ L m := by
  funext m
  simp only [Geometry.LocalArea, pr_A_b, pr_out, Nat.sub_self, owned_zero, emp]

theorem pr_saveArea (t : MachineData) : prG.SaveArea t = emp := by
  simp only [Geometry.SaveArea, pr_saveSlots, List.map_nil, sepAll]

/-- Memory still satisfies `F` beside the rest. -/
def KeepsF (F : Mem 64 → Prop) (u : MachineState) : Prop :=
  u.data.dmem =⋆ (fun _ => True) ⋆ F

/-- `F` is kept in memory that holds `F` beside the rest. -/
theorem keepsF_of {X Y F : Mem 64 → Prop} {u : MachineState} (h : u.data.dmem =⋆ X ⋆ (Y ⋆ F)) :
    KeepsF F u := by
  rw [← sep_assoc] at h
  exact sep_mono (fun _ _ => trivial) (fun _ h => h) h

/-- The unwind cells, from memory with the frame's parts beside the rest. -/
theorem pr_cells {X Y : Mem 64 → Prop} {lr : Int64} {t d : MachineData}
    (h : d.dmem =⋆ X ⋆ (FrameParts prCfg.cfg lr t ⋆ Y)) : UnwindCells prCfg.cfg lr t d := by
  show (prG.SaveArea t ⋆ _ ⋆ _) d.dmem
  rw [pr_saveArea, emp_sep]
  rw [pr_frameParts, sep_comm_l] at h
  exact sep_mono (fun _ h => h) (fun _ _ => trivial) h

/-- `FrameInv`'s memory keeps `F`. -/
theorem keepsF_frameInv {e : Nat} {F : Mem 64 → Prop} {lr : Int64} {t : MachineData}
    {u : MachineState} (h : FrameInv prCfg.cfg e F lr t u.data) : KeepsF F u :=
  sep_mono (fun _ _ => trivial) (fun _ h => h) h.2.2.2.2.2.2

/-! ## The contract at depth `n` -/

/-- The body's own invariant (`Jb`): not above the body's `sp`, and `F` kept. -/
def PrJb (F : Mem 64 → Prop) (t : MachineData) (_s : MachineData) (u : MachineState) : Prop :=
  u.data.regs.SP.toBitVec.toNat ≤ (prG.bodySp t.regs.SP.toBitVec).toNat ∧ KeepsF F u

/-- The recursive call's inherited obligation `K`: the body's invariant. -/
def PrK (F : Mem 64 → Prop) (t : MachineData) (u : MachineState) : Prop := PrJb F t t u

/-- The function's own postcondition: nothing beyond `AAPCS64.Ret` and the keys. -/
def PrQ (_t _s : MachineData) : Prop := True

/-- The callee's result facts at the recursive call: the keys kept. -/
def PrMres (en u : MachineData) : Prop := u.pauth = en.pauth

section Contract

variable [PACFunction] (M : LinkModel)

/-- The unit's executable, run linked against the model's resolver (`M.resolver`). -/
abbrev prX : Executable := (prUnit prOff).toExecutable

/-- The function's body invariant (`FunctionContractPK`'s `I`) for this unit, with the
link-register value `lr`. -/
abbrev prI (lr : Int64) (t : MachineData) : MachineState → Prop :=
  BodyInvP prCfg.cfg lr t M.resolver prX (bodyCode prCfg prParts prW 0)
    (OwnState (fnCode prCfg prParts prW 0) (cieCode prCfg prParts prW 0)
      (signedCode prCfg prParts prW 0))
    (· = addr 0)
    (fun brPc pc => ∃ b ∈ dispatchBrs prCfg prParts,
      brPc = (prUnit prOff).toExecutable.addrOf (0 + headLen prCfg + b.1) ∧
        ∃ l ∈ b.2, (prUnit prOff).toExecutable.labels.label? l = some pc)

/-- The link-register value: `ra` signed with key A and the entry's `sp`, or `ra` with the keys
off. -/
abbrev prLr (ra : Int64) (t : MachineData) : Int64 := prCfg.cfg.lr t.pauth ra t.regs.SP.toBitVec

/-- **The contract at depth `n`**: from every entry with `x0 = n`, an allowance of at least
`16 n` bytes for the callees, any frame `F`, a PAuth state in which the frame can sign and the
continuation `addr 6` is signable, and any return address but the frame code's, the function's
raw-run guarantee to its first return (`FunctionContractPK`'s conclusion) and its trace
decomposition with each frame state's description (`FnStates`). -/
def PrContract (n : Nat) : Prop :=
  ∀ e, 16 * n ≤ e → ∀ (F : Mem 64 → Prop) (ra : Int64) (t : MachineData),
    let E := t.regs.SP.toBitVec
    t.regs.X0 = n.toUInt64 →
    16 + e ≤ E.toNat →
    AAPCS64.Call (stackNeed prCfg.cfg e t) F ra t →
    PacReady prCfg.cfg t ra → Pac.Signable t.pauth (addr 6) →
    ra ≠ addr 0 → ra ≠ addr 1 → ra ≠ addr 2 → ra ≠ addr 8 → ra ≠ addr 9 →
    Guarantee machine M.resolver prX (Returned ra E)
        (FnSegInv prCfg prParts prW 0 e F F ra PrQ t (prI M (prLr ra t) t) (PrJb F t))
        (fun st => Returned ra E st ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed prCfg.cfg e t) F ra t st.data ∧ PrQ t st.data ∧
          KeysKept prCfg.cfg t st.data)
        ⟨t, addr 0⟩ ∧
      FnStates prCfg prParts prW 0 M.resolver prX e F F ra PrQ t (prI M (prLr ra t) t)
        (PrJb F t)

/-- The body's exit: the epilogue's entry at the body's `sp`. -/
abbrev prAtExit (t : MachineData) (st : MachineState) : Prop :=
  (∃ j ∈ exits prCfg prParts, st.pc = addr (([] : Code).length + headLen prCfg + j)) ∧
    st.data.regs.SP.toBitVec = prG.bodySp t.regs.SP.toBitVec

/-- The body's stop: its exit or the activation's return. -/
abbrev prStop (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  prAtExit t st ∨ Returned ra t.regs.SP.toBitVec st

/-- **The body premise at depth `n`** (`FunctionContractPK`'s), under `PrContract`'s
premises. -/
def BodyOK (n : Nat) : Prop :=
  ∀ e, 16 * n ≤ e → ∀ (F : Mem 64 → Prop) (ra : Int64) (t : MachineData),
    let E := t.regs.SP.toBitVec
    t.regs.X0 = n.toUInt64 →
    16 + e ≤ E.toNat →
    AAPCS64.Call (stackNeed prCfg.cfg e t) F ra t →
    PacReady prCfg.cfg t ra → Pac.Signable t.pauth (addr 6) →
    ∀ s, FrameInv prCfg.cfg e F (prLr ra t) t s → SameArgs t s → EnterKeeps t s →
      KeysKept prCfg.cfg t s →
      Guarantee machine M.resolver prX (prStop ra t)
        (fun u => SpAligned u.data ∧ prI M (prLr ra t) t u ∧ PrJb F t s u)
        (fun st => prAtExit t st ∧ FrameInv prCfg.cfg e F (prLr ra t) t st.data ∧
          PrQ t st.data ∧ KeysKept prCfg.cfg t st.data)
        ⟨s, addr (([] : Code).length + headLen prCfg)⟩

end Contract

/-! ## The function's contract from its body's -/

/-- **`FunctionContractPK` for this function**, with `ReturnsOnce` from the frame's addresses
(`ReturnsOnce.of_frame`: `ra` is none of the prologue's and none of the epilogue's after its
`ldp`). -/
theorem pr_of_body [PACFunction] (M : LinkModel) (n : Nat) (hbody : BodyOK M n) :
    PrContract M n := by
  intro e he F ra t E hx0 hroom hcall hready hsig h0 h1 h2 h8 h9
  have hroom' : (geometry prCfg.cfg).N + prCfg.cfg.realignMax + e ≤ E.toNat := by
    rw [pr_N, pr_realignMax]; omega
  have hro := ReturnsOnce.of_frame (before := []) (after := []) prCfg prParts M.resolver e F ra t
    (name := prName) hroom' hcall (prParts_linked prOff) (by decide)
    (fun k hk => by
      rw [pr_headLen] at hk
      simp only [prW_exe, List.length_nil, Nat.zero_add]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2)
    (fun j hj k hk0 hk => by
      rw [pr_exits, List.mem_singleton] at hj
      subst hj
      rw [pr_epiRet] at hk
      simp only [prW_exe, List.length_nil, pr_headLen]
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · exact h8
      · exact h9)
  have hfn := functionPK_correct prCfg prParts [] (prFl prOff) [] M.resolver e F F ra PrQ {} t
    prName (· = addr 0) (PrJb F t)
  have hfn := hfn rfl prParts_function (prParts_linked prOff) ?_ rfl (fun _ _ _ _ h => h) hroom'
    hready hro ?_ hcall
  rotate_left
  · rintro pc rfl j hj0 hj
    rw [prW_exe]
    exact pr_addr_ne0 j hj0 hj
  · intro s hs ha hk hkk
    simp only [prW_exe]
    exact hbody e he F ra t hx0 hroom hcall hready hsig s hs ha hk hkk
  obtain ⟨hG, hseg⟩ := hfn
  have hst := FnSegments.states prCfg prParts (prParts_linked prOff) hroom' hcall hready hseg
  simp only [prW_exe] at hG hst
  exact ⟨hG, hst⟩

/-! ## Code facts: the unit's one call, and no `br` -/

/-- The unit's only call is the `bl` at index 5. -/
theorem pr_callAt {st : MachineState} (h : CallAt prX st) : st.pc = addr 5 := by
  obtain ⟨c, hc, hcall⟩ := h
  obtain ⟨k, rfl, hk⟩ := Kraken.Program.mem_directivesAtAddress _ hc
  have h5 : ∀ k : Fin 10, isCall (prUnit prOff)[k.val] = true → k.val = 5 := by decide
  rw [← hk, h5 k hcall]

/-- The unit has no `br`. -/
theorem pr_noBr (st : MachineState) : ¬BrAt prX st := by
  rintro ⟨c, hc, hbr⟩
  obtain ⟨k, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress _ hc
  have h : ∀ k : Fin 10, isBrDir (prUnit prOff)[k.val] = false := by decide
  have := h ⟨k.1, k.2⟩
  simp only [Fin.getElem_fin] at hbr
  rw [this] at hbr
  cases hbr

/-- **The body invariant at a state of the body** in `FrameInv` with no call there: the unwind
cells and the frame pointer. -/
theorem pr_bodyInv_of [PACFunction] (M : LinkModel) {lr : Int64} {t : MachineData}
    {u : MachineState} (hc : UnwindCells prCfg.cfg lr t u.data)
    (hfp : ∀ f, prG.fpToCfa = some f → u.data.regs.X29.toBitVec = below t.regs.SP.toBitVec f)
    (hnc : ¬CallAt prX u) : prI M lr t u :=
  fun _ _ => ⟨⟨hc, fun h => absurd h (by decide), hfp⟩, fun h => absurd h hnc,
    fun h => absurd h (pr_noBr u)⟩

/-- **The body's invariant at a state in `FrameInv`** with no call there. -/
theorem pr_contInv [PACFunction] (M : LinkModel) {e : Nat} {F : Mem 64 → Prop} {lr : Int64}
    {t : MachineData} (s : MachineData) {u : MachineState}
    (hu : FrameInv prCfg.cfg e F lr t u.data) (hnc : ¬CallAt prX u) :
    SpAligned u.data ∧ prI M lr t u ∧ PrJb F t s u :=
  ⟨hu.sp_aligned, pr_bodyInv_of M hu.unwindCells hu.2.2.2.1 hnc,
    by rw [hu.2.2.1]; exact Nat.le_refl _, keepsF_frameInv hu⟩

theorem pr_notStop {ra : Int64} {t : MachineData} {u : MachineState}
    (hE : 16 ≤ t.regs.SP.toBitVec.toNat)
    (hsp : u.data.regs.SP.toBitVec = prG.bodySp t.regs.SP.toBitVec) (hpc : u.pc ≠ addr 7) :
    ¬prStop ra t u := by
  rintro (⟨⟨j, hj, hpc'⟩, -⟩ | ⟨-, hsp'⟩)
  · rw [pr_exits, List.mem_singleton] at hj
    subst hj
    exact hpc hpc'
  · exact pr_bodySp_ne hE (hsp.symm.trans hsp')

/-- **The continuation is the exit**: from the call's return at `addr 6`, the epilogue's entry
`addr 7` at the same address, in `FrameInv` with the entry's keys. -/
theorem pr_cont [PACFunction] (M : LinkModel) {e : Nat} {F : Mem 64 → Prop} {ra : Int64}
    {t md : MachineData} (s : MachineData) (hm : FrameInv prCfg.cfg e F (prLr ra t) t md)
    (hpa : md.pauth = t.pauth) :
    Guarantee machine M.resolver prX (prStop ra t)
      (fun u => SpAligned u.data ∧ prI M (prLr ra t) t u ∧ PrJb F t s u)
      (fun st => prAtExit t st ∧ FrameInv prCfg.cfg e F (prLr ra t) t st.data ∧
        PrQ t st.data ∧ KeysKept prCfg.cfg t st.data)
      ⟨md, addr 6⟩ := by
  have hat : prAtExit t ⟨md, addr 6⟩ :=
    ⟨⟨4, by rw [pr_exits]; simp,
      show addr 6 = addr (([] : Code).length + headLen prCfg + 4) by decide +kernel⟩, hm.2.2.1⟩
  exact Guarantee.at_stop (.inl hat)
    (pr_contInv M s hm fun h => absurd (pr_callAt h) (show addr 6 ≠ addr 5 by decide +kernel))
    ⟨hat, hm, trivial, fun _ => hpa⟩

/-- **`FrameInv` survives a write of `x0`.** -/
theorem pr_frameInv_x0 {e : Nat} {F : Mem 64 → Prop} {lr : Int64} {t s : MachineData}
    (hm : FrameInv prCfg.cfg e F lr t s) (v : BitVec 64) :
    FrameInv prCfg.cfg e F lr t { s with regs := s.regs.setXReg .X0 v } := by
  obtain ⟨hta, hroom, hsp', hfp, h5, hsv, hmem⟩ := hm
  refine ⟨hta, hroom, by rw [SP_setXReg']; exact hsp', fun f hf => ?_, h5,
    fun r hr => (getXReg_setXReg_ne _ _ (by cases r <;> intro h <;> cases h)).trans (hsv r hr),
    hmem⟩
  show ((s.regs.setXReg .X0 v).getXReg .X29).toBitVec = _
  rw [getXReg_setXReg_ne _ _ (by intro h; cases h)]
  exact hfp f hf

/-! ## The recursive callee -/

/-- `F` kept beside the frame's parts is `F` kept. -/
theorem keepsF_right {X F : Mem 64 → Prop} {u : MachineState} (h : KeepsF (X ⋆ F) u) :
    KeepsF F u :=
  keepsF_of h

/-- **The recursive call's callee**, from the contract at depth `n`: at the entry the call
reaches (`Called`, which keeps every register but `x16`, `x17` and `x30`, memory and the PAuth
state), the run to the return to `ret` at the body's `sp` keeps the caller's cells and `PrK`,
stays out of the caller's own states (`FnStates.staysOut`), and is not the caller's stop before
it returns (`FnStates.within`: `sp` never above the body's). -/
theorem pr_calleeAt [PACFunction] (M : LinkModel) {n : Nat} (hIH : PrContract M n) {e : Nat}
    (he : 16 * (n + 1) ≤ e) {F : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (hs : FrameInv prCfg.cfg e F (prLr ra t) t s) (hx0 : s.regs.X0 = n.toUInt64)
    (hready : PacReady prCfg.cfg t ra) (hsig : Pac.Signable t.pauth (addr 6))
    (hkk : s.pauth = t.pauth) {ret : Int64} (hret : ret = addr 6) {Rc : Mem 64 → Prop}
    (hRc : Rc = FrameParts prCfg.cfg (prLr ra t) t ⋆ F) {en : MachineState}
    (hc : Called (addr 0) ret s en) :
    CalleeAt M.resolver prX ret (prG.bodySp t.regs.SP.toBitVec) e [] Rc Rc (prStop ra t)
      (fun u => UnwindCells prCfg.cfg (prLr ra t) t u.data ∧ PrK F t u)
      (OwnState (fnCode prCfg prParts prW 0) (cieCode prCfg prParts prW 0)
        (signedCode prCfg prParts prW 0) s ret)
      PrMres en := by
  intro hargs
  subst hRc hret
  obtain ⟨md, pc⟩ := en
  obtain ⟨hpc, -, -, hkp⟩ := hc
  simp only at hpc
  subst hpc
  have hE : 16 + e ≤ t.regs.SP.toBitVec.toNat := by
    have := hs.2.1
    rw [pr_N, pr_realignMax] at this
    omega
  have hB : md.regs.SP.toBitVec = prG.bodySp t.regs.SP.toBitVec := by
    rw [hkp.sp]; exact hs.2.2.1
  have hBn := pr_bodySp_toNat (E := t.regs.SP.toBitVec) (by omega)
  have hpa : md.pauth = t.pauth := hkp.pauth.trans hkk
  let Fc : Mem 64 → Prop := FrameParts prCfg.cfg (prLr ra t) t ⋆ F
  have hcallE : AAPCS64.Call (stackNeed prCfg.cfg (e - 16) md) Fc (addr 6) md := by
    rw [pr_stackNeed, show 16 + (e - 16) = e by omega]
    have h := hargs
    rw [show (Eq (([] : List UInt8).At md.regs.SP.toBitVec) : Mem 64 → Prop) = emp from
      args_nil _, emp_sep] at h
    exact h
  have hx0' : md.regs.X0 = n.toUInt64 := (hkp.xreg (r := .X0) (by simp)).trans hx0
  have hready' : PacReady prCfg.cfg md (addr 6) := fun hp => by
    rw [hpa]
    exact ⟨(hready hp).1, hsig, fun h => absurd h (by decide)⟩
  have hroomI : 16 + (e - 16) ≤ md.regs.SP.toBitVec.toNat := by rw [hB, hBn]; omega
  obtain ⟨hG, hst⟩ := hIH (e - 16) (by omega) Fc (addr 6) md hx0' hroomI hcallE hready'
    (hpa ▸ hsig) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  -- The callee's activation, by the library's boundary theorems.
  have hroom' : (geometry prCfg.cfg).N + prCfg.cfg.realignMax + (e - 16) ≤
      md.regs.SP.toBitVec.toNat := by
    rw [pr_N, pr_realignMax]; omega
  have hBm := pr_bodySp_toNat (E := md.regs.SP.toBitVec) (by omega)
  have hJb : ∀ s' u, PrJb Fc md s' u →
      u.data.regs.SP.toBitVec.toNat < md.regs.SP.toBitVec.toNat ∧ KeepsF Fc u :=
    fun _ _ h => ⟨by have := h.1; omega, h.2⟩
  have hst' : FnStates prCfg prParts prW 0 M.resolver prW.toExecutable (e - 16) Fc Fc (addr 6)
      PrQ md (prI M (prLr (addr 6) md) md) (PrJb Fc md) := by
    rw [prW_exe]; exact hst
  have hP : ∀ tr u, Reach machine M.resolver prX (Returned (addr 6) md.regs.SP.toBitVec)
      ⟨md, addr 0⟩ tr u →
      (u.data.regs.SP.toBitVec.toNat ≤ md.regs.SP.toBitVec.toNat ∧ KeepsF Fc u) ∧
        StaysOut (OwnState (fnCode prCfg prParts prW 0) (cieCode prCfg prParts prW 0)
          (signedCode prCfg prParts prW 0) s (addr 6)) (addr 6) md.regs.SP.toBitVec u := by
    intro tr u hr
    have hr' : Reach machine M.resolver prW.toExecutable (Returned (addr 6) md.regs.SP.toBitVec)
        ⟨md, prW.toExecutable.addrOf ([] : Code).length⟩ tr u := by
      rw [prW_exe]; exact hr
    obtain ⟨items, hf⟩ := prParts_function
    have hN : 0 < (geometry prCfg.cfg).N := by rw [pr_N]; decide
    obtain ⟨hle, hk⟩ := FnStates.within prCfg prParts hf hN rfl hroom' hcallE
      (fun s' u h => ⟨Nat.le_of_lt (hJb s' u h).1, .inl (hJb s' u h).2⟩) hst' tr u hr'
    refine ⟨⟨hle, hk.elim id id⟩, ?_⟩
    exact FnStates.staysOut prCfg prParts hf hN rfl (prParts_linked prOff) hroom' hcallE
      (fun s' u h he => absurd (congrArg BitVec.toNat he) (Nat.ne_of_lt (hJb s' u h).1)) hst'
      (savedRegs_of_keeps hkp) tr u hr'
  have hG' := (hG.strengthen hP).congrStop
    (S' := Returned (addr 6) (prG.bodySp t.regs.SP.toBitVec)) (fun st => by rw [hB])
  refine (hG'.stopOr (S' := prStop ra t) fun tr u hr hnr hst => ?_).weaken ?_ ?_
  · -- No state of the callee before its return is the caller's stop.
    obtain ⟨⟨hle, -⟩, -⟩ := (hG'.safe.inv tr u hr).2
    rw [hB, hBn] at hle
    rcases hst with ⟨⟨j, hj, hpc⟩, hsp⟩ | ⟨-, hsp⟩
    · rw [pr_exits, List.mem_singleton] at hj
      subst hj
      exact hnr ⟨hpc.trans (by decide +kernel), hsp⟩
    · rw [hsp] at hle
      omega
  · rintro u ⟨hseg, ⟨hle, hkF⟩, hso⟩
    rw [hB] at hle hso
    exact ⟨⟨pr_cells hkF, hle, keepsF_right hkF⟩, hso, hseg.spAligned⟩
  · rintro u - ⟨hret, hsa, hRet, -, hkk'⟩
    refine ⟨by rw [← hB]; exact hret, hsa, ?_, hkk' rfl⟩
    rw [pr_stackNeed, show 16 + (e - 16) = e by omega] at hRet
    simp only [List.length_nil, owned_zero, emp_sep]
    exact hRet

/-! ## The guard -/

theorem pr_get3 : (prUnit prOff)[3]? = some (.instr ⟨.W64, .CBZ (.low (.reg .X0) .W64)
    (.label ".Lpr_base")⟩) := rfl

/-- `cbz x0` taken: to the base case's label, `addr 6`. -/
theorem pr_cbz_taken [PACFunction] (Rs : SymbolResolver) (s : MachineData) (h : s.regs.X0 = 0) :
    @step1 _ Rs (prUnit prOff).toExecutable ⟨s, addr 3⟩ (· = ⟨s, addr 6⟩) := by
  rw [Step.step1_at Rs pr_get3, Interp.cbz]
  have h0 : s.regs.getRegOrZr (.low (.reg .X0) .W64) = 0 := by
    simp only [getRegOrZr_low_reg, RegWidth.bits, BitVec.setWidth_eq]
    show s.regs.X0.toBitVec = 0
    rw [h]; rfl
  simp only [h0, ite_true, Kraken.Effects.All]
  congr 1
  simp only [ConstExpr.evalBranchTarget, ConstExpr.interp!]
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (p := prUnit prOff) (k := 6)
    (by decide +kernel))]

/-- `cbz x0` not taken. -/
theorem pr_cbz_not [PACFunction] (Rs : SymbolResolver) (s : MachineData) (h : s.regs.X0 ≠ 0) :
    StepTo Rs (prUnit prOff) 3 s s := by
  show step1 _ _ _
  rw [Step.step1_at Rs pr_get3, Interp.cbz]
  have h0 : s.regs.getRegOrZr (.low (.reg .X0) .W64) ≠ 0 := by
    simp only [getRegOrZr_low_reg, RegWidth.bits, BitVec.setWidth_eq]
    intro h'
    exact h (UInt64.toBitVec_inj.mp h')
  simp only [h0, ite_false, Kraken.Effects.All]

/-- `sub x0, x0, #1`. -/
theorem pr_sub [PACFunction] (Rs : SymbolResolver) (s : MachineData) {n : Nat}
    (h : s.regs.X0 = (n + 1).toUInt64) :
    StepTo Rs (prUnit prOff) 4 s { s with regs := s.regs.setXReg .X0 n.toUInt64.toBitVec } := by
  have := subImm_step (R := Rs) (p := prUnit prOff) (k := 4) (s := s) (d := xs .X0)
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

/-- **The body at depth 0**: `cbz` is taken, to the exit. -/
theorem pr_body0 [PACFunction] (M : LinkModel) : BodyOK M 0 := by
  intro e _ F ra t _ hx0 hroom _ _ _ s hs hsa _ hkk
  have hs0 : s.regs.X0 = 0 := hsa.1.trans hx0
  have hc := pr_cont M s hs (hkk rfl)
  have hE : 16 ≤ t.regs.SP.toBitVec.toNat := by
    have h' : 16 + e ≤ t.regs.SP.toBitVec.toNat := hroom
    omega
  have hch := Guarantee.chain_then (M := machine) (R := M.resolver) (e := prX)
    (stop := prStop ra t) (n := 1)
    (c := fun i : Nat => if i = 0 then (⟨s, addr 3⟩ : MachineState) else ⟨s, addr 6⟩)
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact ⟨pr_notStop hE hs.2.2.1 (show addr 3 ≠ addr 7 by decide +kernel),
        pr_cbz_taken M.resolver s hs0⟩) hc
  refine hch.weaken ?_ (fun _ _ h => h)
  rintro u (⟨i, hi, rfl⟩ | h)
  · obtain rfl : i = 0 := by omega
    exact pr_contInv M s hs fun h =>
      absurd (pr_callAt h) (show addr 3 ≠ addr 5 by decide +kernel)
  · exact h

/-! ## The body at depth `n + 1`: the recursive call -/

/-- The call site's link: the `CALL26` at `0x4014` against `pr_fn`, with `ld`'s target the
entry `0x4000` (no veneer), for every model. -/
abbrev prNull : Kraken.Label → Bool := fun _ => false
abbrev prT : Kraken.Label → Int → Int → Option Int := fun _ _ _ => some 0x4000

theorem pr_site (M : LinkModel) : M.Call26At prNull prT (addr 5) prName prOff := by
  rw [pr_addr.2.2.2.2.2.1]
  refine ⟨0x4000, ?_, by decide, by decide⟩
  simp [LinkModel.relocSym, Encode.RelocKind.veneered, Encode.RelocKind.targetClass]

/-- The rest beside the callee's frame: the caller's frame parts, and `F`. -/
theorem pr_Rc (lr : Int64) (t : MachineData) (F : Mem 64 → Prop) :
    FrameParts prCfg.cfg lr t ⋆
        prG.LocalArea t.regs.SP.toBitVec (Owned prG.A_b (prG.bodyAddr t.regs.SP.toBitVec)) ⋆
        Owned (prG.out - ([] : List UInt8).length)
          (prG.bodyAddr t.regs.SP.toBitVec + .ofNat 64 ([] : List UInt8).length) ⋆
        LinkModel.CallReady .branch 0 (addr 0) F =
      FrameParts prCfg.cfg lr t ⋆ F := by
  have hL : prG.LocalArea t.regs.SP.toBitVec (Owned prG.A_b (prG.bodyAddr t.regs.SP.toBitVec))
      = emp := by
    rw [pr_localArea, pr_A_b, owned_zero]
    funext m
    simp only [emp, and_self]
  rw [hL, show prG.out - ([] : List UInt8).length = 0 from rfl, owned_zero, sep_emp, sep_emp]
  rfl

/-- The call site's frame, with no stack arguments. -/
theorem pr_callFrame {e : Nat} {R : Mem 64 → Prop} {lr : Int64} {t s : MachineData}
    (hs : FrameInv prCfg.cfg e R lr t s) :
    FrameInvS prCfg.cfg e (Args [] (prG.bodyAddr t.regs.SP.toBitVec) ⋆
      Owned (prG.out - ([] : List UInt8).length)
        (prG.bodyAddr t.regs.SP.toBitVec + .ofNat 64 ([] : List UInt8).length) ⋆
      Owned prG.A_b (prG.bodyAddr t.regs.SP.toBitVec)) R lr t s := by
  rw [args_nil, show prG.out - ([] : List UInt8).length = 0 from rfl, owned_zero, emp_sep,
    emp_sep]
  exact hs

/-- **The body at depth `n + 1`**, from the contract at depth `n`: `cbz` falls through, `sub`
makes `x0 = n`, then the call rule at the `bl`, whose callee is the function at depth `n`
(`pr_calleeAt`) and whose continuation is the exit (`pr_cont`). -/
theorem pr_bodyStep [PACFunction] (M : LinkModel)
    (hval : M.addrValue prNull prName = some (addr 0)) {n : Nat}
    (hIH : PrContract M n) : BodyOK M (n + 1) := by
  intro e he F ra t _ hx0 hroom _ hready hsig s hs hsa _ hkk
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
  have hs₁ : FrameInv prCfg.cfg e F (prLr ra t) t s₁ := pr_frameInv_x0 hs _
  have hx0₁ : s₁.regs.X0 = n.toUInt64 := by
    show (s.regs.setXReg .X0 _).getXReg .X0 = _
    rw [getXReg_setXReg_self]
  have hkk₁ : s₁.pauth = t.pauth := hkk rfl
  have hnsk : ¬(false = true ∧ addr 0 = 0) := fun h => absurd h.1 (by decide)
  have hB₁ : s₁.regs.SP.toBitVec = prG.bodySp t.regs.SP.toBitVec := hs₁.2.2.1
  let P : Int64 := (prUnit prOff).toExecutable.addrOf
    ((sign prCfg).prog ++ (enter prCfg).prog ++ guardCode).length
  let ret : Int64 := P + callBytes .nonPic false
  have hret : ret = addr 6 := by decide +kernel
  have hrule := callRuleP_correct prCfg.cfg rfl .nonPic false prName ".Lpr_skip" prOff
    ((sign prCfg).prog ++ (enter prCfg).prog ++ guardCode) prRest M prNull (addr 0) 0 prT e []
    (Owned prG.A_b (prG.bodyAddr t.regs.SP.toBitVec))
    (Owned prG.A_b (prG.bodyAddr t.regs.SP.toBitVec))
    F F (prLr ra t) t (prStop ra t)
    (OwnState (fnCode prCfg prParts prW 0) (cieCode prCfg prParts prW 0)
      (signedCode prCfg prParts prW 0) s₁ ret)
    (PrK F t) (· = s₁) PrMres
    (fun _ _ _ u => SpAligned u.data ∧ prI M (prLr ra t) t u ∧ PrJb F t s u)
    (fun _ _ _ st => prAtExit t st ∧ FrameInv prCfg.cfg e F (prLr ra t) t st.data ∧
      PrQ t st.data ∧ KeysKept prCfg.cfg t st.data)
    rfl (Nat.zero_le _) ?_ ?_ (fun h => absurd h hnsk) pr_a64 rfl hval
    (fun _ => by decide +kernel) (fun _ => by decide +kernel) ?_ ?_
    (fun h => by simp [CodeModel.callAccess] at h) ?_ ?_ s₁ rfl
  rotate_left
  · rintro _ rfl
    exact pr_callFrame hs₁
  · rintro _ rfl u rfl
    exact ⟨by rw [hB₁]; exact Nat.le_refl _, keepsF_frameInv (u := ⟨s₁, P⟩) hs₁⟩
  · rintro _ rfl u rfl
    exact pr_notStop hE hB₁ (show P ≠ addr 7 by decide +kernel)
  · intro _
    refine ⟨pr_site M, ?_⟩
    rw [show P + prOff = addr 0 by decide +kernel]
    exact AlignedVeneerAvoiding.refl _ _ _ _ _
  · rintro - _ rfl en ⟨_, _, _, _, _, _, _, hE'⟩
    exact pr_calleeAt M hIH he hs₁ hx0₁ hready hsig hkk₁ hret (pr_Rc _ t F) (hE'.2 hnsk).1
  · rintro _ rfl en ⟨_, _, _, _, _, _, _, hE'⟩ ⟨md, pc⟩ ⟨-, -, hb⟩
    obtain ⟨⟨hpc, -⟩, -, hfi, hpa⟩ := hb hnsk
    have hc := (hE'.2 hnsk).1
    simp only at hpc
    rw [show pc = addr 6 by rw [hpc]; exact hret]
    exact pr_cont M s hfi.toFrameInv (hpa.trans (hc.2.2.2.pauth.trans hkk₁))
  -- The `bl` enters a valid callee: the function at depth `n`.
  have hEV : EntersValidCalleeP M.resolver prX prCfg.cfg (prG.bodySp t.regs.SP.toBitVec)
      (· = addr 0)
      (UnwindCells prCfg.cfg (prLr ra t) t)
      (OwnState (fnCode prCfg prParts prW 0) (cieCode prCfg prParts prW 0)
      (signedCode prCfg prParts prW 0) s₁) ⟨s₁, P⟩ := by
    refine EntersValidCalleeP.of_bl M.resolver (W := prUnit prOff) (k := 5) (off := prOff) rfl
      hs₁.sp_aligned hB₁ (Stop := prStop ra t)
      (Keep := fun u => UnwindCells prCfg.cfg (prLr ra t) t u.data ∧ PrK F t u)
      (Own := OwnState (fnCode prCfg prParts prW 0) (cieCode prCfg prParts prW 0)
        (signedCode prCfg prParts prW 0) s₁ ((prUnit prOff).toExecutable.addrOf (5 + 1)))
      (a := addr 0) (Pv := fun _ => True) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_ trivial ?_ (fun _ h => h.1) (fun _ h => h)
    · rw [show (prUnit prOff).toExecutable.addrOf 5 + prOff = addr 0 by decide +kernel]
      exact AlignedVeneerAvoiding.refl _ _ _ _ _
    · rintro t' ⟨_, -, -, hc⟩
      refine (pr_calleeAt M hIH he hs₁ hx0₁ hready hsig hkk₁ (by decide +kernel)
        (pr_Rc _ t F) hc
        (FrameInvS.callArgs (Nat.zero_le _) (pr_callFrame hs₁) hc.2.2.2 hc.2.2.1)).weaken
        (fun _ h => h) (fun _ _ h => ⟨h.1, h.2.2.1.2.1, fun _ => h.2.2.2⟩)
  have hbl : BodyInvP prCfg.cfg (prLr ra t) t M.resolver prX (bodyCode prCfg prParts prW 0)
      (OwnState (fnCode prCfg prParts prW 0) (cieCode prCfg prParts prW 0)
      (signedCode prCfg prParts prW 0)) (· = addr 0)
      (fun brPc pc => ∃ b ∈ dispatchBrs prCfg prParts,
        brPc = (prUnit prOff).toExecutable.addrOf (0 + headLen prCfg + b.1) ∧
          ∃ l ∈ b.2, (prUnit prOff).toExecutable.labels.label? l = some pc) ⟨s₁, P⟩ :=
    fun _ _ => ⟨⟨hs₁.unwindCells, fun h => absurd h (by decide), hs₁.2.2.2.1⟩, fun _ => hEV,
      fun h => absurd h (pr_noBr _)⟩
  have hIn : ∀ u : MachineState, bodyCode prCfg prParts prW 0 u.pc →
      OwnState (fnCode prCfg prParts prW 0) (cieCode prCfg prParts prW 0)
      (signedCode prCfg prParts prW 0) s₁ ret u :=
    fun _ h => ownState_of_bodyCode h
  have hcall : Guarantee machine M.resolver prX (prStop ra t)
      (fun u => SpAligned u.data ∧ prI M (prLr ra t) t u ∧ PrJb F t s u)
      (fun st => prAtExit t st ∧ FrameInv prCfg.cfg e F (prLr ra t) t st.data ∧
        PrQ t st.data ∧ KeysKept prCfg.cfg t st.data) ⟨s₁, addr 5⟩ := by
    refine hrule.1.weaken ?_ ?_
    · rintro u (⟨hseg, hnh⟩ | ⟨-, hcs, hnh⟩ | ⟨_, _, -, -, hJ⟩)
      · refine ⟨hseg.1, bodyInvP_of_callSeg
          (Halt := fun st => Returned ret (prG.bodySp t.regs.SP.toBitVec) st ∨ prStop ra t st)
          (h := ⟨hseg, hnh⟩) hIn (fun _ h => Or.inl h) ?_,
          hseg.2.2.1⟩
        rintro u' rfl
        exact hbl
      · exact ⟨hcs.1, bodyInvP_of_calleeSeg
          (Halt := fun st => Returned ret (prG.bodySp t.regs.SP.toBitVec) st ∨ prStop ra t st)
          (h := ⟨hcs, hnh⟩) hIn (fun _ h => Or.inl h),
          hcs.2.2.1⟩
      · exact hJ
    · rintro u - ⟨_, _, -, -, hQ⟩
      exact hQ
  have hch := Guarantee.chain_then (M := machine) (R := M.resolver) (e := prX)
    (stop := prStop ra t) (n := 2)
    (c := fun i : Nat => if i = 0 then (⟨s, addr 3⟩ : MachineState) else if i = 1 then ⟨s, addr 4⟩
      else ⟨s₁, addr 5⟩)
    (fun i hi => by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨pr_notStop hE hs.2.2.1 (show addr 3 ≠ addr 7 by decide +kernel),
          pr_cbz_not M.resolver s hne⟩
      · exact ⟨pr_notStop hE hs.2.2.1 (show addr 4 ≠ addr 7 by decide +kernel),
          pr_sub M.resolver s hsx⟩) hcall
  refine hch.weaken ?_ (fun _ _ h => h)
  rintro u (⟨i, hi, rfl⟩ | h)
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact pr_contInv M s hs fun h =>
        absurd (pr_callAt h) (show addr 3 ≠ addr 5 by decide +kernel)
    · exact pr_contInv M s hs fun h =>
        absurd (pr_callAt h) (show addr 4 ≠ addr 5 by decide +kernel)
  · exact h

/-! ## The function, at every depth and under every PAuth state -/

/-- **The signed recursive function is correct at every depth** `n`, by induction: under the
link model's binding of `pr_fn` to its entry, `PrContract` holds: the function's raw-run
guarantee to its first return, with `AAPCS64.Ret` there and the keys kept, `FnSegInv` at every
state, and its trace decomposition (`FnStates`), whatever the PAuth state the frame can sign
in. -/
theorem pr_correct [PACFunction] (M : LinkModel)
    (hval : M.addrValue prNull prName = some (addr 0)) : ∀ n, PrContract M n
  | 0 => pr_of_body M 0 (pr_body0 M)
  | n + 1 => pr_of_body M (n + 1) (pr_bodyStep M hval (pr_correct M hval n))

/-- **With FEAT_PAuth absent** (`pauth = none`: `paciasp` and `autiasp` do nothing, `x30` is
never signed), `PacReady` and the continuation's signability hold, so the contract asks only the
unsigned premises. -/
theorem pr_correct_none [PACFunction] (M : LinkModel)
    (hval : M.addrValue prNull prName = some (addr 0)) (n e : Nat) (he : 16 * n ≤ e)
    (F : Mem 64 → Prop) (ra : Int64) (t : MachineData) (hpa : t.pauth = none)
    (hx0 : t.regs.X0 = n.toUInt64) (hroom : 16 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed prCfg.cfg e t) F ra t)
    (h0 : ra ≠ addr 0) (h1 : ra ≠ addr 1) (h2 : ra ≠ addr 2) (h8 : ra ≠ addr 8)
    (h9 : ra ≠ addr 9) :
    Guarantee machine M.resolver prX (Returned ra t.regs.SP.toBitVec)
        (FnSegInv prCfg prParts prW 0 e F F ra PrQ t (prI M ra t) (PrJb F t))
        (fun st => Returned ra t.regs.SP.toBitVec st ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed prCfg.cfg e t) F ra t st.data ∧ st.data.pauth = none)
        ⟨t, addr 0⟩ := by
  have hlr : prLr ra t = ra := by simp [prLr, FrameConfig.lr, hpa, Pac.lr]
  have h := (pr_correct M hval n e he F ra t hx0 hroom hcall
    (fun _ => by rw [hpa]; exact ⟨trivial, trivial, fun h => absurd h (by decide)⟩)
    (by rw [hpa]; trivial) h0 h1 h2 h8 h9).1
  rw [hlr] at h
  exact h.weaken (fun _ h => h) fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, (h.2.2.2.2 rfl).trans hpa⟩

/-- **With FEAT_PAuth present** (`pauth = some pa`: the record holds `ra` signed with key A and the
entry's `sp`, or `ra` itself when key A is disabled, and `autiasp` authenticates it), given valid
address ranges and a signable `ra` and continuation: the contract, with the keys kept at the return.
-/
theorem pr_correct_some [PACFunction] (M : LinkModel)
    (hval : M.addrValue prNull prName = some (addr 0)) (n e : Nat) (he : 16 * n ≤ e)
    (F : Mem 64 → Prop) (ra : Int64) (t : MachineData) (pa : PAuth) (hpa : t.pauth = some pa)
    (hvr : Pac.ValidRanges (some pa)) (hra : Pac.Signable (some pa) ra)
    (hcont : Pac.Signable (some pa) (addr 6))
    (hx0 : t.regs.X0 = n.toUInt64) (hroom : 16 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed prCfg.cfg e t) F ra t)
    (h0 : ra ≠ addr 0) (h1 : ra ≠ addr 1) (h2 : ra ≠ addr 2) (h8 : ra ≠ addr 8)
    (h9 : ra ≠ addr 9) :
    Guarantee machine M.resolver prX (Returned ra t.regs.SP.toBitVec)
        (FnSegInv prCfg prParts prW 0 e F F ra PrQ t
          (prI M (Int64.ofBitVec (pa.sign .A ra.toBitVec t.regs.SP.toBitVec)) t) (PrJb F t))
        (fun st => Returned ra t.regs.SP.toBitVec st ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed prCfg.cfg e t) F ra t st.data ∧ st.data.pauth = some pa)
        ⟨t, addr 0⟩ := by
  have hlr : prLr ra t = Int64.ofBitVec (pa.sign .A ra.toBitVec t.regs.SP.toBitVec) := by
    simp [prLr, FrameConfig.lr, hpa, Pac.lr, show prCfg.cfg.pacRet = some .adjacent from rfl]
  have h := (pr_correct M hval n e he F ra t hx0 hroom hcall
    (fun _ => by rw [hpa]; exact ⟨hvr, hra, fun h => absurd h (by decide)⟩)
    (by rw [hpa]; exact hcont) h0 h1 h2 h8 h9).1
  rw [hlr] at h
  exact h.weaken (fun _ h => h) fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, (h.2.2.2.2 rfl).trans hpa⟩


end A64PacRecursionTests
