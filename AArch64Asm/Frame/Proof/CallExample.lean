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

Milestone 19, steps 19.16 and the `CallRule` strengthening of decision 29: a whole function with
a call, proved by `function_correct` with its body premise discharged by `callRule_correct`
(19.15) through the generic `bodyInv_of_staysOut`. It shows that `FunctionContract`'s body
premise, with its `Always BodyInv`, can be met by a call in a frame with a frame pointer. The
x86-64 counterpart is `X86Asm.Frame.CallExample`.

The function `ex_fn` has the frame `{ framePointer := true }` (a record and a frame pointer:
`onePush`, `N = 16`, `fpToCfa = some 16`, so `x29 = E − 16` in the body, no body area) and the
body `CodeModel.call .nonPic false "ex_helper" _`, the `bl ex_helper` the emitter makes. It does
not sign its return address (`pacRet = none`: the signing is empty, the link-register value
`lr` is `ra`, `Pac.lr_noPac`, and `PacReady` and `KeysKept` hold trivially). Linked,
with the `bl` resolved to the displacement `off`, it is

    stp x29, x30, [sp, #-16]!     (the prologue)
    add x29, sp, #0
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
epilogue and `Own` the function's own states for the call (`OwnState` over its code `fnCode`,
all five instructions, exempting at the CIE-row ones, the entry and the `ret`, only a state
unwinding there to the call site). The body-row code (`bodyCode`: the `bl` and the `ldp`, by
the emitted CFI) is all own (`ownState_of_bodyCode`). The call rule's run keeps the unwind cells
at every state and is in no own state at the body's `sp` except the call sequence's own (the
`bl`'s, the call site's state itself) and the return (`CallStaysOut`, then `StaysOut`). So
`bodyInv_of_staysOut` gives `BodyInv` at every state of both phases from `BodyInv` at the call
site (`bodyInv_site`) and from the return on, whatever the helper does elsewhere: at the call
site the
unwind cells and `x29 = E − 16` come from the call site's `FrameInv`; the `bl` enters the helper
(`EntersValidCallee`, from the `bl`'s step and `helper_run`), which stays out of the body; and
no `br` is there (`instr_of_mem_dirs`). At the run's end, the return to the final epilogue's
`ldp`, which is body-row code too, `BodyInv` is a separate obligation, met from the
returned `FrameInv` (`bodyInv_exit`). The callee's contract that `CallRule` takes
is `helper_run` too: the helper's code is not the function's.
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

/-- The frame: a record and a frame pointer, nothing else (`onePush`, `N = 16`, `x29 = E − 16`),
not a leaf. -/
def exCfg : CheckedFrameConfig := ⟨{ framePointer := true }, by decide⟩

/-- The body: the call `CodeModel.call` emits for `ex_helper`, which is not nullable (a `bl`). -/
def exParts : List FnPart :=
  [.code { prog := CodeModel.call .nonPic false "ex_helper" ".Lex_skip" }]

/-- The helper: its label, then `ret`. -/
def helper : Code := [.label "ex_helper", retInstr]

/-- The frame does not sign: its signing is empty. -/
theorem exSign : (sign exCfg).prog = [] := rfl

/-- The function as linked: its `bl` resolved to the displacement `off` (the empty signing
omitted, `exSign`). -/
def exFl (off : Int64) : Code := (enter exCfg).prog ++ (Seq.blRel off ++ (epilogue exCfg).prog)

/-- The unit, as the call rule splits it at the call: the prologue, the linked call, then the
epilogue and the helper. -/
abbrev exUnit (off : Int64) : Code :=
  callUnit (enter exCfg).prog .nonPic false "ex_helper" ".Lex_skip" off
    ((epilogue exCfg).prog ++ helper)

/-- The unit, as `FunctionContract` splits it: nothing before the function, the helper after. -/
theorem exUnit_eq (off : Int64) : exUnit off = [] ++ (exFl off ++ helper) := by
  simp [exFl, linkedCall, CodeModel.callAccess]

/-- The emission's boundary-rows check accepts the function (`boundaryRows`, evaluated). -/
theorem ex_rows : boundaryRows exCfg exParts = true := by decide +kernel

theorem exParts_function : ∃ items, Frame.function exCfg.cfg "ex_fn" exParts = .ok items := by
  have hl : FnPart.bodyLabels exParts = ∅ := rfl
  have hd : FnPart.bodyDynCount exParts = ∅ := rfl
  have hg : guardCheck exCfg "ex_fn" exParts = true := by decide +kernel
  have h : (Frame.function exCfg.cfg "ex_fn" exParts).isOk = true := by
    simp only [Frame.function, Frame.functionWith, FrameConfig.checked_cfg, bind, Except.bind,
      FnPart.Ctx.of, hl, hd, hg, ex_rows, Bool.or_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    simp [exParts, FnPart.problem?, FnPart.directiveProblem, FnPart.callProblem, CodeModel.call,
      Emit.callSeq, CodeModel.callAccess, Std.HashSet.contains_empty,
      Std.HashMap.contains_empty, Emit.bl, Emit.ins]
    decide
  revert h
  cases Frame.function exCfg.cfg "ex_fn" exParts <;> simp [Except.isOk, Except.toBool]

theorem exParts_linked (off : Int64) : LinkedAs (fnProg exCfg "ex_fn" exParts) (exFl off) := by
  have h := linkedAs_call CodeModel.nonPic false "ex_helper" ".Lex_skip" off
  rw [fnProg, exSign, List.nil_append]
  refine LinkedAs.append (LinkedAs.refl _) (LinkedAs.append ?_ (LinkedAs.refl _))
  simp only [linkedCall, CodeModel.callAccess] at h
  simpa [bodyProg, exParts] using h

section Unit

variable {off : Int64}

/-- The addresses of the unit. -/
abbrev addr [WellFormedLayout (exUnit off)] (k : Nat) : Int64 := (exUnit off).toExecutable.addrOf k

theorem get2 : (exUnit off)[2]? = some (.instr ⟨.W64, .BL (.int64 off)⟩) := rfl
theorem get3 : ∃ i, (exUnit off)[3]? = some (.instr i) ∧ isCall (.instr i) = false ∧
    isBrDir (.instr i) = false := ⟨_, rfl, rfl, rfl⟩
theorem get5 : (exUnit off)[5]? = some (.label "ex_helper") := rfl
theorem get6 : (exUnit off)[6]? = some (.instr ⟨.W64, .RET (xz .X30)⟩) := rfl

/-- Under the AArch64 layout, the function's five instructions take four bytes each from the
start of the unit, and the helper's label and `ret` follow them. -/
theorem addr_eq [WellFormedLayout (exUnit off)] (h4 : A64Layout (exUnit off)) {k : Nat}
    (hk : k ≤ 5) : addr (off := off) k = addr (off := off) 0 + Int64.ofNat (4 * k) := by
  have := addrOf_instrs h4.1 0 (k := k) fun i hi => by
    have : i < 5 := by omega
    match i, this with
    | 0, _ => exact ⟨_, rfl⟩
    | 1, _ => exact ⟨_, rfl⟩
    | 2, _ => exact ⟨_, rfl⟩
    | 3, _ => exact ⟨_, rfl⟩
    | 4, _ => exact ⟨_, rfl⟩
  simpa using this

theorem addr6 [WellFormedLayout (exUnit off)] : addr (off := off) 6 = addr (off := off) 5 :=
  addrOf_label_succ get5

/-- Distinct small offsets from one address are distinct addresses. -/
theorem add_ne {x : Int64} {a b : Nat} (ha : a ≤ 5) (hb : b ≤ 5) (hab : a ≠ b) :
    x + Int64.ofNat (4 * a) ≠ x + Int64.ofNat (4 * b) := by
  intro h
  have h' := congrArg Int64.toBitVec h
  simp only [Int64.toBitVec_add, BitVec.add_right_inj] at h'
  have h'' := congrArg BitVec.toNat h'
  simp at h''
  omega

theorem addr_ne [WellFormedLayout (exUnit off)] (h4 : A64Layout (exUnit off)) {a b : Nat}
    (ha : a ≤ 5) (hb : b ≤ 5) (hab : a ≠ b) : addr (off := off) a ≠ addr (off := off) b := by
  rw [addr_eq h4 ha, addr_eq h4 hb]
  exact add_ne ha hb hab

/-- **The helper returns**: from any state at its address, in `I` there and at the return, not
stopped and aligned, its `ret` goes to `x30`, changing nothing else. -/
theorem helper_run [PACFunction] [WellFormedLayout (exUnit off)] (R : SymbolResolver)
    {I : MachineState → Prop} {stop : MachineState → Prop} {u : MachineData}
    (hI : I ⟨u, addr (off := off) 5⟩) (hI' : I ⟨u, Int64.ofBitVec u.regs.X30.toBitVec⟩)
    (hstop : ¬stop ⟨u, addr (off := off) 5⟩) (ha : SpAligned u) :
    AlwaysRun R (exUnit off) I stop
      (fun st => st = ⟨u, Int64.ofBitVec u.regs.X30.toBitVec⟩) ⟨u, addr (off := off) 5⟩ := by
  rw [← addr6] at hstop hI ⊢
  refine AlwaysRun.step_at R get6 hI hstop ha ?_
  rw [interp_ret, ret_target]
  exact .done _ ⟨hI', rfl⟩

end Unit

/-! ## The body's invariant at the call site -/

/-- **`BodyInv` at the call site**: at the `bl`, from a state with the unwind cells and the frame
pointer as `FrameInv` has them, at the body's `sp`. The call there enters the helper (a valid
entry, not the continuation), which returns from any state, keeping the cells and staying out
of the body (its code is not the body's); no `br` is there. -/
theorem bodyInv_site [PACFunction] {off : Int64} [l : WellFormedLayout (exUnit off)]
    (h4 : A64Layout (exUnit off)) {ra : Int64} {t : MachineData} {R : SymbolResolver}
    (hoff : addr (off := off) 2 + off = addr (off := off) 5)
    (hB : ((geometry exCfg.cfg).bodySp t.regs.SP.toBitVec).toNat % 16 = 0)
    {InBody : Int64 → Prop} {OwnF : MachineData → Int64 → MachineState → Prop}
    (hout : ∀ d' ret u, ¬OwnF d' ret ⟨u, addr (off := off) 5⟩)
    {Targets : Int64 → Int64 → Prop} {d : MachineData}
    (hc : UnwindCells exCfg.cfg ra t d)
    (hfp : ∀ f, (geometry exCfg.cfg).fpToCfa = some f →
      d.regs.X29.toBitVec = below t.regs.SP.toBitVec f) :
    BodyInv exCfg.cfg ra t R (exUnit off).toExecutable InBody OwnF
      (· = addr (off := off) 5) Targets ⟨d, addr (off := off) 2⟩ := by
  intro _ hsp
  have ha : SpAligned d := by show d.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp]; exact hB
  refine ⟨⟨hc, fun h => absurd h (by decide), hfp⟩, fun _ => ?_, fun ⟨c, hc', hbr⟩ => ?_⟩
  · -- The `bl`: to the helper, which returns.
    refine ⟨ha, ?_⟩
    rw [Step.step1_at R get2]
    simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setRegOrZr,
      RegOrZr.X30, setRegOrZr_low_reg, Kraken.Effects.All, ConstExpr.evalBranchTarget, Step.range,
      ofInt_int64_toInt]
    rw [hoff]
    have hsp' : (d.regs.setXReg .X30 (addr (off := off) 3).toBitVec).SP.toBitVec =
        (geometry exCfg.cfg).bodySp t.regs.SP.toBitVec := by
      rw [SP_setXReg]; exact hsp
    have ha' : SpAligned { d with regs := d.regs.setXReg .X30 (addr (off := off) 3).toBitVec } := by
      show (d.regs.setXReg .X30 _).SP.toBitVec.toNat % 16 = 0
      rw [SP_setXReg]; exact ha
    refine ⟨rfl, ?_, ?_⟩
    · show addr 5 ≠ Int64.ofBitVec (addr (off := off) 3).toBitVec
      exact addr_ne h4 (by omega) (by omega) (by omega)
    · refine Always.mono (fun _ h => h) (fun _ _ _ h => h) ?_ (helper_run R ⟨hc, ?_⟩ ⟨hc, ?_⟩ ?_ ha')
      · rintro _ - rfl
        exact ⟨⟨rfl, hsp'⟩, ha', ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          fun _ => rfl⟩
      · -- The helper's code is not the function's.
        intro _ hown
        exact absurd hown (hout _ _ _)
      · intro _ _
        exact ⟨rfl, hsp'⟩
      · rintro ⟨h, -⟩
        exact addr_ne h4 (by omega) (by omega) (by omega : 5 ≠ 3) h
  · -- No `br` at the `bl`.
    cases hd : c.directive with
    | instr i' =>
      have := instr_of_mem_dirs get2 hc' hd
      subst this
      rw [hd] at hbr
      cases hbr
    | _ => rw [hd] at hbr; cases hbr

/-- **`BodyInv` at the final epilogue's entry**, the body run's stop: its `ldp` is neither a call
nor a `br`, and the unwind cells and the frame pointer are `FrameInv`'s. -/
theorem bodyInv_exit [PACFunction] {off : Int64} [l : WellFormedLayout (exUnit off)] {ra : Int64}
    {t : MachineData} {R : SymbolResolver} {InBody : Int64 → Prop}
    {OwnF : MachineData → Int64 → MachineState → Prop} {ValidEntry : Int64 → Prop}
    {Targets : Int64 → Int64 → Prop} {d : MachineData}
    (hc : UnwindCells exCfg.cfg ra t d)
    (hfp : ∀ f, (geometry exCfg.cfg).fpToCfa = some f →
      d.regs.X29.toBitVec = below t.regs.SP.toBitVec f) :
    BodyInv exCfg.cfg ra t R (exUnit off).toExecutable InBody OwnF
      ValidEntry Targets ⟨d, addr (off := off) 3⟩ := by
  intro _ _
  obtain ⟨i, hk, hcall, hbr⟩ := get3 (off := off)
  -- The only instruction at the `ldp`'s address is the `ldp`; the other directives there are
  -- neither calls nor `br`s.
  have hnot : ∀ (f : Kraken.Directive Instr ConstExpr → Bool), f (.instr i) = false →
      (∀ c : Kraken.Directive Instr ConstExpr, (∀ i', c ≠ .instr i') → f c = false) →
      ¬∃ c ∈ (exUnit off).toExecutable.directivesAtAddress (addr (off := off) 3),
        f c.directive = true := by
    rintro f hfi hfo ⟨c, hc', hf⟩
    cases hd : c.directive with
    | instr i' =>
      have := instr_of_mem_dirs hk hc' hd
      subst this
      rw [hd, hfi] at hf
      cases hf
    | _ => rw [hd, hfo _ (fun _ h => by cases h)] at hf; cases hf
  refine ⟨⟨hc, fun h => absurd h (by decide), hfp⟩, fun h => ?_, fun h => ?_⟩
  · exact absurd h (hnot isCall hcall (fun c hc => by
      cases c with
      | instr i' => exact absurd rfl (hc i')
      | _ => rfl))
  · exact absurd h (hnot isBrDir hbr (fun c hc => by
      cases c with
      | instr i' => exact absurd rfl (hc i')
      | _ => rfl))

/-! ## The function -/

/-- **The example function is correct**: for every AArch64 layout of the unit (`A64Layout`) and
every link model binding `ex_helper` to the helper's address (`addr 5`, its label's), with the
call site resolved to it directly (`Call26At`, the site's target the helper), the function runs
from `AAPCS64.Call` to its return address with `AAPCS64.Ret`, `sp` aligned at every instruction
boundary. It is `function_correct`, with the body premise met by `callRule_correct` and
`bodyInv_of_staysOut`. -/
theorem ex_correct [PACFunction] (off : Int64) [l : WellFormedLayout (exUnit off)] (M : LinkModel)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (e : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (h4 : A64Layout (exUnit off))
    (hnull : null "ex_helper" = false)
    (hval : M.addrValue null "ex_helper" = some (addr (off := off) 5))
    (hsite : M.Call26At null T (addr (off := off) 2) "ex_helper" off)
    (hT : T "ex_helper" 0 (addr (off := off) 2).toInt = some (addr (off := off) 5).toInt)
    (hroom : 16 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed exCfg.cfg e t) R ra t) :
    Eventually (alignedStep M.resolver (exUnit off).toExecutable)
      (fun st => st.pc = ra ∧ SpAligned st.data ∧
        AAPCS64.Ret (stackNeed exCfg.cfg e t) R ra t st.data)
      ⟨t, addr (off := off) 0⟩ := by
  have hU := exUnit_eq off
  -- The site's target is the helper.
  have hoff : addr (off := off) 2 + off = addr (off := off) 5 := by
    obtain ⟨S, hS, he⟩ := hsite.target
    rw [hT] at hS
    cases hS
    rw [he]
    exact Int64.ofInt_toInt _
  have h3 : addr (off := off) 3 = addr (off := off) 2 + 4 := addrOf_instr_succ h4.1 get2
  have hfn := @function_correct _ exCfg exParts [] (exFl off) helper (castLayout hU l) M.resolver e
    R R ra (fun _ _ => True) {} t "ex_fn" (· = addr (off := off) 5)
  have hlr : exCfg.cfg.lr t.pauth ra t.regs.SP.toBitVec = ra := Pac.lr_noPac rfl _ _ _
  simp only [toExecutable_cast hU l, hlr] at hfn
  refine eventually_weaken _ _ _ _ (fun _ ⟨h1, h1a, h3, _⟩ => ⟨h1, h1a, h3⟩)
    (hfn rfl exParts_function (exParts_linked off) ?_ rfl (fun _ _ _ _ _ => trivial) ?_
      (fun h => absurd h (by decide)) ?_ hcall)
  · -- The helper is not inside the function.
    rintro pc rfl j hj0 hj
    have : (exFl off).length = 5 := rfl
    rw [List.length_nil, Nat.zero_add]
    exact addr_ne h4 (Nat.le_refl 5) (by omega) (by omega)
  · have : (geometry exCfg.cfg).N + exCfg.cfg.realignMax = 16 := rfl
    omega
  -- The body premise, by the call rule.
  intro s hinv _ _
  have hsB := hinv.2.2.1
  have hB : ((geometry exCfg.cfg).bodySp t.regs.SP.toBitVec).toNat % 16 = 0 := by
    rw [← hsB]; exact hinv.sp_aligned
  -- The function's code, its body-row code, and its own states for the call.
  let inFn : Int64 → Prop :=
    @fnCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout ([] : Code).length
  let inCie : Int64 → Prop :=
    @cieCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout ([] : Code).length
  let inSg : Int64 → Bool :=
    @signedCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout
      ([] : Code).length
  have hin : ∀ pc, inFn pc → ∃ k, k ≤ 4 ∧ pc = addr (off := off) k := by
    rintro pc ⟨j, hj, hpc⟩
    rw [toExecutable_cast hU l] at hpc
    have hlen : (fnFrag exCfg exParts).prog.length = 5 := by decide
    rw [hlen, List.mem_range] at hj
    rw [hpc, List.length_nil, Nat.zero_add]
    exact ⟨j, by omega, rfl⟩
  have hout : ∀ d' ret u, ¬OwnState inFn inCie inSg d' ret ⟨u, addr (off := off) 5⟩ := by
    intro _ _ _ hown
    obtain ⟨k, hk, h⟩ := hin _ hown.1
    exact addr_ne h4 (by omega) (by omega) (by omega) h
  let own : MachineState → Prop := OwnState inFn inCie inSg s (addr (off := off) 2 + 4)
  let Stop : MachineState → Prop := fun st => st.pc = addr (off := off) 3 ∧
    st.data.regs.SP.toBitVec = (geometry exCfg.cfg).bodySp t.regs.SP.toBitVec
  have hrule := callRule_correct exCfg.cfg rfl .nonPic false "ex_helper" ".Lex_skip" off
    (enter exCfg).prog ((epilogue exCfg).prog ++ helper) M null (addr (off := off) 5) 0 T e []
    (Owned (geometry exCfg.cfg).A_b ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec))
    (Owned (geometry exCfg.cfg).A_b ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec))
    R R ra t Stop own (· = s) (fun _ _ => True) rfl (Nat.zero_le _) ?_ h4 hnull hval ?_ ?_ ?_
    ?_ ?_ ?_ s rfl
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
    rw [← addr6]
    exact h4.2 6 _ get6
  · intro _
    show addr 5 ≠ addr 2 + 4
    rw [← h3]
    exact addr_ne h4 (by omega) (by omega) (by omega)
  · rintro st ⟨hpc, -⟩ hmem
    simp only [Frame.callAddrs, CodeModel.callAccess, Bool.false_eq_true, ↓reduceIte,
      List.mem_singleton] at hmem
    rw [hpc] at hmem
    exact addr_ne h4 (by omega) (by omega) (by omega : 3 ≠ 2) hmem
  · intro _
    refine ⟨hsite, ?_⟩
    show AlignedVeneerAvoiding _ _ (addr 2 + off) (addr 5) _ _
    rw [hoff]
    exact AlignedVeneerAvoiding.refl _ _ _ _ _
  · intro h
    simp [CodeModel.callAccess] at h
  · -- The callee: the helper returns, keeping the cells, and its code is not the body.
    rintro - s' hs' t' ⟨hpc, -, h30, hk⟩ - hargs
    rw [hs'] at hk
    have hsp' : t'.regs.SP = s.regs.SP := hk.sp
    have hcells : UnwindCells exCfg.cfg ra t t' :=
      unwindCells_of_dmem hinv.unwindCells hk.dmem
    have ha' : SpAligned t' := by
      show t'.regs.SP.toBitVec.toNat % 16 = 0
      rw [hsp', hsB]; exact hB
    have hret : Int64.ofBitVec t'.regs.X30.toBitVec = addr (off := off) 2 + 4 := by
      have : t'.regs.X30 = (addr (off := off) 2 + 4).toUInt64 := h30
      rw [this]
      rfl
    have hspB : t'.regs.SP.toBitVec = (geometry exCfg.cfg).bodySp t.regs.SP.toBitVec := by
      rw [hsp', hsB]
    refine Always.mono (fun _ h => h) (fun _ _ _ h => h) ?_
      (helper_run M.resolver ⟨hcells, ?_⟩ ⟨hcells, ?_⟩ ?_ ha')
    · rintro _ - rfl
      refine ⟨⟨hret, hspB⟩, ha',
        ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, trivial⟩
      have hm := hargs.2.2
      rw [show (Eq (([] : List UInt8).At t'.regs.SP.toBitVec) : Mem 64 → Prop) = emp from
        args_nil _] at hm
      rw [List.length_nil, Owned.zero]
      exact hm
    · intro _ hown
      exact absurd hown (hout _ _ _)
    · intro _ _
      exact ⟨hret, hspB⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact addr_ne h4 (by omega) (by omega) (by omega : 5 ≠ 3) (h.trans h3.symm)
      · exact addr_ne h4 (by omega) (by omega) (by omega : 5 ≠ 3) h
  -- The call rule's run is the body's: `BodyInv` at the call site gives it at every state of
  -- the call (`bodyInv_of_staysOut`), and its stop is the return to the epilogue.
  have hexits : exits exCfg exParts = [1] := rfl
  have hStop : ∀ st : MachineState,
      ((∃ j ∈ exits exCfg exParts, st.pc = (exUnit off).toExecutable.addrOf (0 + 2 + j)) ∧
        st.data.regs.SP.toBitVec = (geometry exCfg.cfg).bodySp t.regs.SP.toBitVec) →
      Returned (addr (off := off) 2 + 4) ((geometry exCfg.cfg).bodySp t.regs.SP.toBitVec) st ∨
        Stop st := by
    rintro st ⟨⟨j, hj, hpc⟩, hsp⟩
    rw [hexits, List.mem_singleton] at hj
    subst hj
    exact .inr ⟨hpc, hsp⟩
  have hIn : ∀ u : MachineState,
      @bodyCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout
        ([] : Code).length u.pc → own u :=
    fun _ h => @ownState_of_bodyCode _ exCfg exParts _ (castLayout hU l).toLayout _ _ _ _ h
  refine bodyInv_of_staysOut hrule hIn (fun _ h => h) (fun _ h => .inl h) hStop
    (fun u _ hu => by
      subst hu
      exact bodyInv_site h4 hoff hB hout hinv.unwindCells hinv.2.2.2.1) ?_
  rintro st - hst
  rw [ite_eq_right (fun h => absurd h.1 (by decide))] at hst
  obtain ⟨-, -, -, hrun⟩ := hst
  refine bodyInv_of_staysOut (Q := fun _ => False) hrun hIn (fun _ h => staysOut_cells h)
    (fun _ h => .inl h) hStop (fun _ _ h => h.elim) ?_
  rintro ⟨d', pc'⟩ - ⟨⟨hret, hsp⟩, hal, hinv', -⟩
  have hpc' : pc' = addr (off := off) 3 := hret.trans h3.symm
  subst hpc'
  refine .done _ ⟨bodyInv_exit hinv'.unwindCells hinv'.2.2.2.1,
    ⟨⟨1, by rw [hexits]; simp, rfl⟩, hsp⟩, hinv'.toFrameInv, trivial, hal,
    fun h => absurd h (by decide)⟩

end AArch64Asm.Frame.CallExample
