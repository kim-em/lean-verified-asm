/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Function
public import AArch64Asm.Frame.Proof.Call
import all Kraken.Separation
import all Kraken.Mem

/-!
# Example: a function that calls a helper, through `FunctionContract` and `CallRule`

Milestone 19, step 19.16: a whole function with a call, proved by `function_correct` with its
body premise discharged by `callRule_correct` (19.15). It shows that `FunctionContract`'s body
premise, with its `Always BodyInv`, can be met by a call. The x86-64 counterpart is
`X86Asm.Frame.CallExample`.

The function `ex_fn` has the frame `{}` (a record and nothing else: `onePush`, `N = 16`, no
frame pointer, no body area) and the body `CodeModel.call .nonPic false "ex_helper" _`, the
`bl ex_helper` the emitter makes. Linked, with the `bl` resolved to the displacement `off`, it is

    stp x29, x30, [sp, #-16]!     (the prologue)
    bl  <off>                     (the call)
    ldp x29, x30, [sp], #16       (the epilogue)
    ret

in a unit followed by the helper, `ex_helper: ret`. The unit is written as `CallRule`'s
`callUnit` (`exUnit`); `FunctionContract` sees it as `[] ++ (fl ++ helper)` (`exUnit_eq`), and
`toExecutable_cast` moves between the two.

`ex_correct`: for every layout of the unit that is AArch64's (`A64Layout`), every link model in
which `ex_helper` binds to the helper's address `a` (`addrValue`), with the call site resolved
to it directly (`Call26At`, with the site's target `a`), from `AAPCS64.Call` the function returns
to `ra` with `AAPCS64.Ret`.

**The body premise** is `callRule_correct`'s conclusion, with `Stop` the return to the
epilogue: the call rule's run keeps the unwind cells at every state (`Always UnwindCells`), and
`BodyInv` follows from them at every state (`bodyInv_of_cells`): the body's only address is the
`bl`'s, where `BrAt` cannot hold (`instr_of_mem_dirs`: the only instruction at an instruction's
address is that instruction) and a call enters the helper (`EntersValidCallee`, from the `bl`'s
step and `helper_run`) whatever the state's registers; there is no frame pointer, and with a
record nothing is live in `x29` or `x30`. The callee's contract that `CallRule` takes is
`helper_run` too.

**The composition obligation.** `BodyInv` is asked at every state of the flat run, callee
and veneer states included, whenever the state's `pc` is a body address and its `sp` is this
activation's `B`. `ValidEntry` keeps a callee's entry out of the body, but nothing keeps a later
callee or veneer step from reaching a body address with `sp = B`. `CallRule`'s conclusion gives
only `UnwindCells` at such a state. So composing `CallRule` into the body premise in general
takes one of two things: excluding those overlapping states, or proving the rest of `BodyInv`
at them. The rest of `BodyInv` is `x29 = E − f` with a frame pointer, a valid callee at a call,
and a declared target at a dispatch `br`, and a frame pointer is not needed for the problem to
arise. This example proves the rest at them. Its body has one address, the `bl`'s; no `br` is
there; the call there enters a helper that returns from any state; and the frame has no frame
pointer. Neither a body with a second call or a jump table (`FnPart.dispatch`), nor a callee
with a precondition, nor a frame pointer meets that, and none is in this example.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm
open AArch64Asm.Link

@[expose] public section

namespace AArch64Asm.Frame.CallExample

/-! ## Generic pieces -/

/-- A layout of `W`, as one of `U = W`. -/
abbrev castLayout {W U : Code} (h : W = U) (l : WellFormedLayout W) : WellFormedLayout U := h ▸ l

theorem toExecutable_cast {W U : Code} (h : W = U) (l : WellFormedLayout W) :
    @List.toExecutable _ _ U (castLayout h l).toLayout = @List.toExecutable _ _ W l.toLayout := by
  subst h
  rfl

/-- `Always`, monotone in the invariant, the step and the postcondition. -/
theorem Always.mono {State : Type} {I I' : State → Prop} {T T' : State → @Post State → Prop}
    {post post' : State → Prop} {init : State} (hI : ∀ s, I s → I' s)
    (hT : ∀ s P, I s → T s P → T' s P) (hpost : ∀ s, I s → post s → post' s)
    (h : Always I T post init) : Always I' T' post' init :=
  eventually_weaken _ _ _ _ (fun s ⟨hi, hp⟩ => ⟨hI s hi, hpost s hi hp⟩)
    (Eventually.mono_trans (fun s P ⟨hi, ht⟩ => ⟨hI s hi, hT s P hi ht⟩) h)

/-- `Always` runs compose. -/
theorem Always.trans {State : Type} {I : State → Prop} {T : State → @Post State → Prop}
    {mid post : State → Prop} {init : State} (h : Always I T mid init)
    (h' : ∀ s, I s → mid s → Always I T post s) : Always I T post init :=
  eventually_trans _ _ _ _ h fun s ⟨hi, hm⟩ => h' s hi hm

/-- No stack arguments: nothing. -/
theorem args_nil (a : BitVec 64) : Args [] a = emp := by
  funext m
  simp [Args, List.At, emp, eq_comm]

/-- **The only instruction at an instruction's address is that instruction**: the other
directives there have no size, and every instruction has a positive one. -/
theorem instr_of_mem_dirs {p : Code} [l : WellFormedLayout p] {k : Nat} {i : Instr}
    (hk : p[k]? = some (.instr i)) {c : Kraken.Sized Directive}
    (hc : c ∈ p.toExecutable.directivesAtAddress (p.toExecutable.addrOf k)) {i' : Instr}
    (hi' : c.directive = .instr i') : i' = i := by
  have hz : 0 < l.size k := by
    simp only [Kraken.Layout.size, hk]
    exact l.instrSize_pos k
  obtain ⟨pre, hpre, hz0⟩ := Kraken.Program.directivesAtAddress_addrOf p hk hz
  have hmem := hc
  rw [hpre] at hc
  rcases List.mem_append.mp hc with hc' | hc'
  · exfalso
    have h0 := hz0 c hc'
    obtain ⟨j, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hmem
    simp only at hi' h0
    have hs : l.size j = l.instrSize j := by
      simp only [Kraken.Layout.size, List.getElem?_eq_getElem j.isLt]
      split <;> simp_all
    have := l.instrSize_pos j
    omega
  · simp only [List.mem_singleton] at hc'
    subst hc'
    simp only [Kraken.Directive.instr.injEq] at hi'
    exact hi'.symm

/-- `ret`'s target, `x30`. -/
theorem ret_target (s : MachineData) :
    Int64.ofBitVec (s.regs.getRegOrZr (xz .X30)) = Int64.ofBitVec s.regs.X30.toBitVec := by
  simp only [xz, getRegOrZr_low_reg, RegWidth.bits, BitVec.setWidth_eq]
  rfl

/-! ## The function and its unit -/

/-- The frame: a record and nothing else (`onePush`, `N = 16`), not a leaf, no frame pointer. -/
def exCfg : CheckedFrameConfig := ⟨{}, by decide⟩

/-- The body: the call `CodeModel.call` emits for `ex_helper`, which is not nullable (a `bl`). -/
def exParts : List FnPart :=
  [.code { prog := CodeModel.call .nonPic false "ex_helper" ".Lex_skip" }]

/-- The helper: its label, then `ret`. -/
def helper : Code := [.label "ex_helper", retInstr]

/-- The function as linked: its `bl` resolved to the displacement `off`. -/
def exFl (off : Int64) : Code := (enter exCfg).prog ++ (Seq.blRel off ++ (epilogue exCfg).prog)

/-- The unit, as the call rule splits it at the call: the prologue, the linked call, then the
epilogue and the helper. -/
abbrev exUnit (off : Int64) : Code :=
  callUnit (enter exCfg).prog .nonPic false "ex_helper" ".Lex_skip" off
    ((epilogue exCfg).prog ++ helper)

/-- The unit, as `FunctionContract` splits it: nothing before the function, the helper after. -/
theorem exUnit_eq (off : Int64) : exUnit off = [] ++ (exFl off ++ helper) := by
  simp [exFl, linkedCall, CodeModel.callAccess]

theorem exParts_function : ∃ items, Frame.function exCfg.cfg "ex_fn" exParts = .ok items := by
  have hl : FnPart.bodyLabels exParts = ∅ := rfl
  have h : (Frame.function exCfg.cfg "ex_fn" exParts).isOk = true := by
    simp only [Frame.function, hl]
    simp [exParts, FnPart.problem?, FnPart.directiveProblem, FnPart.callProblem, CodeModel.call,
      Emit.callSeq, CodeModel.callAccess, Std.HashSet.contains_empty, Emit.bl, Emit.ins]
    decide
  revert h
  cases Frame.function exCfg.cfg "ex_fn" exParts <;> simp [Except.isOk, Except.toBool]

theorem exParts_linked (off : Int64) : LinkedAs (fnProg exCfg exParts) (exFl off) := by
  have h := linkedAs_call CodeModel.nonPic false "ex_helper" ".Lex_skip" off
  refine LinkedAs.append (LinkedAs.refl _) (LinkedAs.append ?_ (LinkedAs.refl _))
  simp only [linkedCall, CodeModel.callAccess] at h
  simpa [bodyProg, exParts] using h

section Unit

variable {off : Int64}

/-- The addresses of the unit. -/
abbrev addr [WellFormedLayout (exUnit off)] (k : Nat) : Int64 := (exUnit off).toExecutable.addrOf k

theorem get1 : (exUnit off)[1]? = some (.instr ⟨.W64, .BL (.int64 off)⟩) := rfl
theorem get4 : (exUnit off)[4]? = some (.label "ex_helper") := rfl
theorem get5 : (exUnit off)[5]? = some (.instr ⟨.W64, .RET (xz .X30)⟩) := rfl

/-- Under the AArch64 layout, the function's four instructions take four bytes each from the
start of the unit, and the helper's label and `ret` follow them. -/
theorem addr_eq [WellFormedLayout (exUnit off)] (h4 : A64Layout (exUnit off)) {k : Nat} (hk : k ≤ 4) :
    addr (off := off) k = addr (off := off) 0 + Int64.ofNat (4 * k) := by
  have := addrOf_instrs h4.1 0 (k := k) fun i hi => by
    have : i < 4 := by omega
    match i, this with
    | 0, _ => exact ⟨_, rfl⟩
    | 1, _ => exact ⟨_, rfl⟩
    | 2, _ => exact ⟨_, rfl⟩
    | 3, _ => exact ⟨_, rfl⟩
  simpa using this

theorem addr5 [WellFormedLayout (exUnit off)] : addr (off := off) 5 = addr (off := off) 4 := addrOf_label_succ get4

/-- Distinct small offsets from one address are distinct addresses. -/
theorem add_ne {x : Int64} {a b : Nat} (ha : a ≤ 4) (hb : b ≤ 4) (hab : a ≠ b) :
    x + Int64.ofNat (4 * a) ≠ x + Int64.ofNat (4 * b) := by
  intro h
  have h' := congrArg Int64.toBitVec h
  simp only [Int64.toBitVec_add, BitVec.add_right_inj] at h'
  have h'' := congrArg BitVec.toNat h'
  simp at h''
  omega

theorem addr_ne [WellFormedLayout (exUnit off)] (h4 : A64Layout (exUnit off)) {a b : Nat} (ha : a ≤ 4) (hb : b ≤ 4)
    (hab : a ≠ b) : addr (off := off) a ≠ addr (off := off) b := by
  rw [addr_eq h4 ha, addr_eq h4 hb]
  exact add_ne ha hb hab

/-- **The helper returns**: from any state at its address, in `I`, not stopped and aligned, its
`ret` goes to `x30`, changing nothing else. -/
theorem helper_run [WellFormedLayout (exUnit off)] (R : SymbolResolver) {I : MachineData → Prop} {stop : MachineState → Prop}
    {u : MachineData} (hI : I u) (hstop : ¬stop ⟨u, addr (off := off) 4⟩) (ha : SpAligned u) :
    AlwaysRun R (exUnit off) I stop
      (fun st => st = ⟨u, Int64.ofBitVec u.regs.X30.toBitVec⟩) ⟨u, addr (off := off) 4⟩ := by
  rw [← addr5] at hstop ⊢
  refine AlwaysRun.step_at R get5 hI hstop ha ?_
  rw [interp_ret, ret_target]
  exact .done _ ⟨hI, rfl⟩

end Unit

/-! ## The body's invariant -/

/-- **`BodyInv` from the unwind cells**, at every state: the body's only address is the `bl`'s;
no `br` is there; and the call there enters the helper (a valid entry, not the continuation)
from any state, through `helper_run`, keeping the cells. -/
theorem bodyInv_of_cells {off : Int64} [l : WellFormedLayout (exUnit off)]
    (h4 : A64Layout (exUnit off)) {ra : Int64} {t : MachineData} {R : SymbolResolver}
    (hoff : addr (off := off) 1 + off = addr (off := off) 4)
    (hB : ((geometry exCfg.cfg).bodySp t.regs.SP.toBitVec).toNat % 16 = 0)
    {inBody : Int64 → Prop} (hin : ∀ pc, inBody pc → pc = addr (off := off) 1)
    {Targets : Int64 → Int64 → Prop} {st : MachineState}
    (hc : UnwindCells exCfg.cfg ra t st.data) :
    BodyInv exCfg.cfg ra t (Executable.withResolver (exUnit off).toExecutable R) inBody
      (· = addr (off := off) 4) Targets st := by
  obtain ⟨d, pc⟩ := st
  intro hpc hsp
  have hpc := hin pc hpc
  subst hpc
  have ha : SpAligned d := by show d.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp]; exact hB
  refine ⟨hc, fun h => absurd h (by decide), fun f hf => absurd hf (by rw [show (geometry exCfg.cfg).fpToCfa = none from rfl]; simp),
    fun _ => ?_,
    fun ⟨c, hc', hbr⟩ => ?_⟩
  · -- The `bl`: to the helper, which returns.
    refine ⟨ha, ?_⟩
    rw [Step.step1_at R get1]
    simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setRegOrZr,
      RegOrZr.X30, setRegOrZr_low_reg, Kraken.Effects.All, ConstExpr.evalBranchTarget, Step.range,
      ofInt_int64_toInt]
    rw [hoff]
    refine ⟨rfl, ?_, ?_⟩
    · show addr 4 ≠ Int64.ofBitVec (addr (off := off) 2).toBitVec
      exact addr_ne h4 (by omega) (by omega) (by omega)
    · refine Always.mono (fun _ h => h) (fun _ _ _ h => h) ?_
        (helper_run R (I := fun u => UnwindCells exCfg.cfg ra t u) hc ?_ ?_)
      · rintro _ - rfl
        refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
        · show (d.regs.setXReg .X30 _).SP.toBitVec = _
          rw [SP_setXReg]; exact hsp
        · show (d.regs.setXReg .X30 _).SP.toBitVec.toNat % 16 = 0
          rw [SP_setXReg]; exact ha
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rintro ⟨h, -⟩
        exact addr_ne h4 (by omega) (by omega) (by omega : 4 ≠ 2) h
      · show (d.regs.setXReg .X30 _).SP.toBitVec.toNat % 16 = 0
        rw [SP_setXReg]; exact ha
  · -- No `br` at the `bl`.
    rw [Executable.directivesAtAddress_withResolver] at hc'
    cases hd : c.directive with
    | instr i' =>
      have := instr_of_mem_dirs get1 hc' hd
      subst this
      rw [hd] at hbr
      cases hbr
    | _ => rw [hd] at hbr; cases hbr

/-! ## The function -/

/-- **The example function is correct**: for every AArch64 layout of the unit (`A64Layout`) and
every link model binding `ex_helper` to the helper's address (`addr 4`, its label's), with the
call site resolved to it directly (`Call26At`, the site's target the helper), the function runs
from `AAPCS64.Call` to its return address with `AAPCS64.Ret`, `sp` aligned at every instruction
boundary. It is `function_correct`, with the body premise met by `callRule_correct`. -/
theorem ex_correct (off : Int64) [l : WellFormedLayout (exUnit off)] (M : LinkModel)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (e : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (h4 : A64Layout (exUnit off))
    (hnull : null "ex_helper" = false)
    (hval : M.addrValue null "ex_helper" = some (addr (off := off) 4))
    (hsite : M.Call26At null T (addr (off := off) 1) "ex_helper" off)
    (hT : T "ex_helper" 0 (addr (off := off) 1).toInt = some (addr (off := off) 4).toInt)
    (hroom : 16 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed exCfg.cfg e t) R ra t) :
    Eventually (alignedStep (Executable.withResolver (exUnit off).toExecutable M.resolver))
      (fun st => st.pc = ra ∧ SpAligned st.data ∧
        AAPCS64.Ret (stackNeed exCfg.cfg e t) R ra t st.data)
      ⟨t, addr (off := off) 0⟩ := by
  have hU := exUnit_eq off
  -- The site's target is the helper.
  have hoff : addr (off := off) 1 + off = addr (off := off) 4 := by
    obtain ⟨S, hS, he⟩ := hsite.target
    rw [hT] at hS
    cases hS
    rw [he]
    exact Int64.ofInt_toInt _
  have h2 : addr (off := off) 2 = addr (off := off) 1 + 4 := addrOf_instr_succ h4.1 get1
  have hfn := @function_correct exCfg exParts [] (exFl off) helper (castLayout hU l) M.resolver e
    R R ra (fun _ _ => True) {} t "ex_fn" (· = addr (off := off) 4)
  simp only [toExecutable_cast hU l] at hfn
  refine eventually_weaken _ _ _ _ (fun _ ⟨h1, h1a, h3, _⟩ => ⟨h1, h1a, h3⟩)
    (hfn exParts_function (exParts_linked off) ?_ rfl (fun _ _ _ _ _ => trivial) ?_ ?_ hcall)
  · -- The helper is not inside the function.
    rintro pc rfl j hj0 hj
    have : (exFl off).length = 4 := rfl
    rw [List.length_nil, Nat.zero_add]
    exact addr_ne h4 (Nat.le_refl 4) (by omega) (by omega)
  · have : (geometry exCfg.cfg).N + exCfg.cfg.realignMax = 16 := rfl
    omega
  -- The body premise, by the call rule.
  intro s hinv _
  have hsB := hinv.2.2.1
  have hB : ((geometry exCfg.cfg).bodySp t.regs.SP.toBitVec).toNat % 16 = 0 := by
    rw [← hsB]; exact hinv.sp_aligned
  let Stop : MachineState → Prop := fun st => st.pc = addr (off := off) 2 ∧
    st.data.regs.SP.toBitVec = (geometry exCfg.cfg).bodySp t.regs.SP.toBitVec
  have hrule := callRule_correct exCfg.cfg rfl .nonPic false "ex_helper" ".Lex_skip" off
    (enter exCfg).prog ((epilogue exCfg).prog ++ helper) M null (addr (off := off) 4) 0 T e []
    (Owned (geometry exCfg.cfg).A_b ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec))
    (Owned (geometry exCfg.cfg).A_b ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec))
    R R ra t Stop (· = s) (fun _ _ => True) rfl (Nat.zero_le _) ?_ h4 hnull hval ?_ ?_ ?_ ?_ ?_
    ?_ s rfl
  rotate_left
  · -- The call site's state is in the frame, with no arguments.
    rintro _ rfl
    have hS : (Args [] ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec) ⋆
        Owned ((geometry exCfg.cfg).out - ([] : List UInt8).length)
          ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec + .ofNat 64 ([] : List UInt8).length) ⋆
        Owned (geometry exCfg.cfg).A_b ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec)) =
        Owned (geometry exCfg.cfg).A_b ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec) := by
      rw [args_nil, show (geometry exCfg.cfg).out - ([] : List UInt8).length = 0 from rfl,
        Owned.zero, emp_sep, emp_sep]
    rw [hS]
    exact hinv
  · intro _
    rw [← addr5]
    exact h4.2 5 _ get5
  · intro _
    show addr 4 ≠ addr 1 + 4
    rw [← h2]
    exact addr_ne h4 (by omega) (by omega) (by omega)
  · rintro st ⟨hpc, -⟩ hmem
    simp only [Frame.callAddrs, CodeModel.callAccess, Bool.false_eq_true, ↓reduceIte,
      List.mem_singleton] at hmem
    rw [hpc] at hmem
    exact addr_ne h4 (by omega) (by omega) (by omega : 2 ≠ 1) hmem
  · intro _
    refine ⟨hsite, ?_⟩
    show AlignedVeneerAvoiding _ (addr 1 + off) (addr 4) _ _
    rw [hoff]
    exact AlignedVeneerAvoiding.refl _ _ _ _
  · intro h
    simp [CodeModel.callAccess] at h
  · -- The callee: the helper returns, keeping the cells.
    rintro - s' hs' t' ⟨hpc, -, h30, hk⟩ - hargs
    rw [hs'] at hk
    have hsp' : t'.regs.SP = s.regs.SP := hk.2.1
    have hcells : UnwindCells exCfg.cfg ra t t' :=
      unwindCells_of_dmem hinv.unwindCells hk.2.2.2.2
    have ha' : SpAligned t' := by
      show t'.regs.SP.toBitVec.toNat % 16 = 0
      rw [hsp', hsB]; exact hB
    refine Always.mono (fun _ h => h) (fun _ _ _ h => h) ?_ (helper_run M.resolver hcells ?_ ha')
    · rintro _ - rfl
      have hret : Int64.ofBitVec t'.regs.X30.toBitVec = addr (off := off) 1 + 4 := by
        have : t'.regs.X30 = (addr (off := off) 1 + 4).toUInt64 := h30
        rw [this]
        rfl
      refine ⟨⟨hret, by show t'.regs.SP.toBitVec = _; rw [hsp', hsB]⟩, ha',
        ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, trivial⟩
      have hm := hargs.2.2
      rw [show (Eq (([] : List UInt8).At t'.regs.SP.toBitVec) : Mem 64 → Prop) = emp from
        args_nil _] at hm
      rw [List.length_nil, Owned.zero]
      exact hm
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact addr_ne h4 (by omega) (by omega) (by omega : 4 ≠ 2) (h.trans h2.symm)
      · exact addr_ne h4 (by omega) (by omega) (by omega : 4 ≠ 2) h
  -- The call rule's run is the body's: the unwind cells give `BodyInv`, and its stop is the
  -- return to the epilogue.
  have hexits : exits exCfg exParts = [1] := rfl
  have hCI := fun (st : MachineState) (h : UnwindCells exCfg.cfg ra t st.data) =>
    bodyInv_of_cells (R := M.resolver) (Targets := fun brPc pc =>
      ∃ b ∈ dispatchBrs exCfg exParts, brPc = (exUnit off).toExecutable.addrOf (0 + 1 + b.1) ∧
        ∃ l ∈ b.2, (exUnit off).toExecutable.labels.label? l = some pc)
      h4 hoff hB (inBody := fun pc => ∃ j < (bodyProg exCfg exParts).length,
        pc = (exUnit off).toExecutable.addrOf (0 + 1 + j))
      (fun pc ⟨j, hj, hpc⟩ => by
        have : j = 0 := by simpa [bodyProg, exParts, CodeModel.call, Emit.callSeq,
          CodeModel.callAccess] using hj
        subst this
        exact hpc) h
  have hT' : ∀ (st : MachineState) P, UnwindCells exCfg.cfg ra t st.data →
      gstepUntil alignedMachine SpAligned
        (Executable.withResolver (exUnit off).toExecutable M.resolver)
        (fun st => Returned (addr (off := off) 1 + 4)
          ((geometry exCfg.cfg).bodySp t.regs.SP.toBitVec) st ∨ Stop st) st P →
      gstepUntil alignedMachine SpAligned
        (Executable.withResolver (exUnit off).toExecutable M.resolver)
        (fun st => (∃ j ∈ exits exCfg exParts,
          st.pc = (exUnit off).toExecutable.addrOf (0 + 1 + j)) ∧
          st.data.regs.SP.toBitVec = (geometry exCfg.cfg).bodySp t.regs.SP.toBitVec) st P := by
    rintro st P - ⟨hn, hg⟩
    refine ⟨fun ⟨⟨j, hj, hpc⟩, hsp⟩ => hn (.inr ⟨?_, hsp⟩), hg⟩
    rw [hexits, List.mem_singleton] at hj
    subst hj
    exact hpc
  refine Always.trans (Always.mono hCI hT' (fun _ _ h => h) hrule) ?_
  rintro st - hst
  rw [ite_eq_right (fun h => absurd h.1 (by decide))] at hst
  obtain ⟨-, -, -, hrun⟩ := hst
  refine Always.mono hCI hT' ?_ hrun
  rintro st' - ⟨⟨hret, hsp⟩, hal, hinv', -⟩
  refine ⟨⟨⟨1, by rw [hexits]; simp, ?_⟩, hsp⟩, hinv'.toFrameInv, trivial, hal⟩
  rw [hret]
  exact h2.symm

end AArch64Asm.Frame.CallExample
