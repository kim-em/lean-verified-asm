/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Frame.Proof.FunctionP
import AArch64Asm.Frame.Proof.CallExample

/-!
# The trace-level frame contracts on AArch64 (milestone 20, step 20.14b)

`CallExample`'s function (a frame with a record and a frame pointer, whose body is one `bl` to a
leaf helper) at trace level, with every premise discharged, so that the contracts fit together
and a premise no function can meet does not build:

* **`ex_contractP`**: `functionP_correct`, with `ReturnsOnce` from `ReturnsOnce.of_frame` and the
  body premise from the call rule at the body's `bl` (`ex_rule`: `callRuleP_correct`, whose
  callee premise is the helper's total contract through `CalleeContract.toP` and whose
  continuation is the final epilogue's entry, a stop of the body at once), with `BodyInvP` at
  every state of the body (`bodyInvP_of_callSeg`, `bodyInvP_of_calleeSeg`, and `BodyInv.toP` of
  `CallExample`'s `bodyInv_site` and `bodyInv_exit`);
* **`ex_total`**: the total case, `Guarantee.total`: a run of the function that passes no `false`
  label before its first return reaches it, with no rely;
* **the parts of a trace are fixed by boundary events**:
  * `ex_callSplit`: the body is `bl f; <epilogue>`, so the call's return is also the body's stop;
    a prefix of the call to that stop splits after the `bl`'s step, at the first state after it
    at the callee's entry, and at the callee's first `Halt`, a `CallBack` state of that entry;
  * `selfCall_bl_in_routing`: a direct call to its own address with `x30 = ret` already meets
    `CallEntry` at the call site, yet every prefix of it starts with the `bl`'s step, the call
    sequence's;
  * `direct_x16_to_x0`: the continuation premise is indexed by the entry the routing reached, so
    the continuation of a callee returning its entry's `x16` in `x0` sees the call site's `x16`;
  * `bl_to_continuation`: a direct `bl` to its own continuation (`off = 4`) lands on the return,
    so `CallRuleP`'s `a ≠ ret` rejects it, and a taken call's callee part is never empty;
  * `routed_of_bl_arrival`: the routed callee premise meets `EntersValidCalleeP.of_bl`'s;
  * `ex_rule_x16`: the callee premise is asked only at routed entries, so an enclosing stop at the
    callee's address for an `x16` the routing cannot produce does not block the rule;
  * `bodyInv_at_bodyStart`: for every function meeting `FnSegments`, whatever its body (one that
    loops back to its first address included), every state at the body's first address keeps
    the body's invariant; `ex_bodyStart` is `CallExample`'s.

The return address `ra` is outside the unit's code (`hra`): `ReturnsOnce.of_frame` needs it off
the prologue and off the epilogue past its first instruction, and the callee's boundary needs
it off the helper.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm
open AArch64Asm AArch64Asm.Link AArch64Asm.Frame AArch64Asm.Frame.CallExample

namespace A64FrameTraceTests

variable {off : Int64}

/-- The body's `sp`. -/
abbrev exB (t : MachineData) : BitVec 64 := (geometry exCfg.cfg).bodySp t.regs.SP.toBitVec

/-- The call's return address, the final epilogue's first instruction. -/
abbrev exRet [WellFormedLayout (exUnit off)] : Int64 := addr (off := off) 2 + 4

/-- The body's stop: the final epilogue's entry at the body's `sp`, or the activation's return. -/
abbrev exStop [WellFormedLayout (exUnit off)] (ra : Int64) (t : MachineData) (st : MachineState) :
    Prop :=
  ((∃ j ∈ exits exCfg exParts, st.pc = (exUnit off).toExecutable.addrOf (0 + 2 + j)) ∧
    st.data.regs.SP.toBitVec = exB t) ∨ Returned ra t.regs.SP.toBitVec st

/-- The callee's boundary: the call's return, or the body's stop. -/
abbrev exHalt [WellFormedLayout (exUnit off)] (ra : Int64) (t : MachineData) (st : MachineState) :
    Prop :=
  Returned (exRet (off := off)) (exB t) st ∨ exStop (off := off) ra t st

/-- The direct call's routing facts: none. -/
abbrev exReach [WellFormedLayout (exUnit off)] : MachineData → MachineData → Prop := fun s t' =>
  CodeModel.callAccess .nonPic false = .gotCall →
    t'.regs.X16 = (addr (off := off) 5).toUInt64 ∧ t'.regs.X17 = s.regs.X17 ∧ t'.status = s.status

/-- The states the call returns to. -/
abbrev exBack [WellFormedLayout (exUnit off)] (e : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) : MachineState → MachineState → Prop :=
  CallBack (false = true ∧ addr (off := off) 5 = 0) (fun _ => True)
    (exRet (off := off)) (exB t) (fun _ _ => True)
    (FrameInvS exCfg.cfg e
      (Owned (geometry exCfg.cfg).out ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec) ⋆
        Owned (geometry exCfg.cfg).A_b ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec))
      (LinkModel.CallReady (CodeModel.callAccess .nonPic false) 0 (addr (off := off) 5) R) ra t)

/-- The body's own states for the call from `s`. -/
abbrev exOwn [PACFunction] [l : WellFormedLayout (exUnit off)] (s : MachineData) :
    MachineState → Prop :=
  OwnState
    (@fnCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout (exUnit_eq off) l).toLayout 0)
    (@cieCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout (exUnit_eq off) l).toLayout 0)
    (@signedCode exCfg exParts ([] ++ (exFl off ++ helper))
      (castLayout (exUnit_eq off) l).toLayout 0)
    s (exRet (off := off))

/-- A prefix from an `F` state none of whose sources is an `F` state is empty. -/
theorem reach_nil_of_src {M : Machine} [ResolverMachine M] [EffectMachine M]
    {Rr : ResolverMachine.Resolver M} {X : Kraken.Executable M.A.Instr M.A.Const}
    {Stop F : Kraken.MachineState M.Data → Prop}
    {x y : Kraken.MachineState M.Data} {tr : List (Kraken.MachineState M.Data × List Bool)}
    (h : Reach M Rr X Stop x tr y) (hx : F x)
    (hsrc : ∀ p ∈ tr, ¬F p.1) : tr = [] := by
  revert hsrc
  induction h with
  | refl => exact fun _ => rfl
  | @step tr st st' ls hr _ _ ih =>
    intro hsrc
    obtain rfl := ih fun p hp => hsrc p (List.mem_append_left _ hp)
    exact absurd (show F st by rw [hr.nil_eq]; exact hx) (hsrc (st, ls) (by simp))

variable [PACFunction]

/-- **A direct call with no veneer enters the callee at the state after the `bl`**: when the
`bl` lands on the callee (`P + off = a`), the state after it is already an entry, so the routing's
first entry after the call sequence is that state. -/
theorem direct_routed_eq {Rs : SymbolResolver} {X : Executable} {cm : CodeModel}
    {Stop : MachineState → Prop} {P a slot ret off : Int64} {skipped : Prop}
    {Rch : MachineData → MachineData → Prop}
    {s : MachineData} {en : MachineState}
    (hoff : P + off = a) (hal : a.toBitVec.toNat % 4 = 0) (hR : ∀ d, Rch s d) (hsk : ¬skipped)
    (hro : CallRouted Rs X Stop (CallSeqState cm false P a slot s) (callSeqLen false a)
      (callChain false P a slot ret off s (callSeqLen false a)) (CallEntry skipped a ret Rch s)
      ⟨s, P⟩ en) :
    en = ⟨{ s with regs := s.regs.setXReg .X30 ret.toBitVec }, a⟩ := by
  obtain ⟨trS, trV, -, -, -, hV, hsrc, -⟩ := hro
  have hV' : Reach machine Rs X Stop
      ⟨{ s with regs := s.regs.setXReg .X30 ret.toBitVec }, P + off⟩ trV en := hV
  have hend : CallEntry skipped a ret Rch s
      ⟨{ s with regs := s.regs.setXReg .X30 ret.toBitVec }, P + off⟩ :=
    ⟨fun h => absurd h hsk, fun _ => ⟨⟨hoff, hal, by simp only [getXReg_setXReg_self]; rfl,
      Keeps.setXReg _ s (by simp) _⟩, hR _⟩⟩
  obtain rfl := reach_nil_of_src hV' hend hsrc
  rw [hV'.nil_eq, hoff]

omit [PACFunction] in
/-- `CallExample`'s body stop: at the final epilogue's entry with the body's `sp`, and at no
state at the `bl` or the helper. -/
theorem exStop_facts (off : Int64) [WellFormedLayout (exUnit off)] (h4 : A64Layout (exUnit off))
    (ra : Int64) (t : MachineData) (hra : ∀ k ≤ 5, ra ≠ addr (off := off) k) :
    (∀ st : MachineState, st.pc = addr (off := off) 3 → st.data.regs.SP.toBitVec = exB t →
      exStop (off := off) ra t st) ∧
    (∀ u, ¬exStop (off := off) ra t ⟨u, addr (off := off) 2⟩) ∧
    (∀ u, ¬exStop (off := off) ra t ⟨u, addr (off := off) 5⟩) := by
  have hexits : exits exCfg exParts = [1] := rfl
  have hn : ∀ k ≤ 5, k ≠ 3 → ∀ u, ¬exStop (off := off) ra t ⟨u, addr (off := off) k⟩ := by
    rintro k hk h3 u (⟨⟨j, hj, hpc⟩, -⟩ | ⟨hpc, -⟩)
    · rw [hexits, List.mem_singleton] at hj
      subst hj
      exact addr_ne h4 hk (by omega) h3 hpc
    · exact hra k hk hpc.symm
  exact ⟨fun st hpc hsp => .inl ⟨⟨1, by rw [hexits]; simp, hpc⟩, hsp⟩,
    hn 2 (by omega) (by omega), hn 5 (by omega) (by omega)⟩

/-- **The call rule at the body's `bl`**: `callRuleP_correct` with every premise discharged, from a
body start `s` in `FrameInv`, with any enclosing stop `Stop` that holds at the final epilogue's
entry at the body's `sp` (so the call's return is the continuation, a stop at once), not at the
call site, and not at the callee's actual entry, the state after the `bl` (whatever it does at
other states at the helper's address). -/
theorem ex_rule (off : Int64) [l : WellFormedLayout (exUnit off)] (M : LinkModel)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (e : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (h4 : A64Layout (exUnit off))
    (hnull : null "ex_helper" = false)
    (hval : M.addrValue null "ex_helper" = some (addr (off := off) 5))
    (hsite : M.Call26At null T (addr (off := off) 2) "ex_helper" off)
    (hT : T "ex_helper" 0 (addr (off := off) 2).toInt = some (addr (off := off) 5).toInt)
    {s : MachineData} (hinv : FrameInv exCfg.cfg e R ra t s) (Stop : MachineState → Prop)
    (hStop3 : ∀ st : MachineState, st.pc = addr (off := off) 3 →
      st.data.regs.SP.toBitVec = exB t → Stop st)
    (hnStop2 : ¬Stop ⟨s, addr (off := off) 2⟩)
    (hnStop5 : ¬Stop ⟨{ s with regs := s.regs.setXReg .X30 (exRet (off := off)).toBitVec },
      addr (off := off) 5⟩) :
    let X := (exUnit off).toExecutable
    let skipped := false = true ∧ addr (off := off) 5 = 0
    let Seg := CallSegInv exCfg.cfg ra t (fun _ => True) (exOwn (off := off) s) .nonPic false
      (addr (off := off) 2) (addr (off := off) 5) 0 (exRet (off := off)) (exB t) s
    let Callee := CalleeSegInv exCfg.cfg ra t (fun _ => True) (exOwn (off := off) s)
      (exRet (off := off)) (exB t)
    let Halt := fun st => Returned (exRet (off := off)) (exB t) st ∨ Stop st
    let Back := exBack (off := off) e R ra t
    let Seq := CallSeqState .nonPic false (addr (off := off) 2) (addr (off := off) 5) 0 s
    let seqEnd := callChain false (addr (off := off) 2) (addr (off := off) 5) 0
      (exRet (off := off)) off s 1
    let Entry := CallEntry skipped (addr (off := off) 5) (exRet (off := off)) (exReach (off := off)) s
    let Routed := CallRouted M.resolver X Stop Seq 1 seqEnd Entry ⟨s, addr (off := off) 2⟩
    Guarantee machine M.resolver X Stop
        (fun u => (Seg u ∧ ¬Halt u) ∨ (¬skipped ∧ Callee u ∧ ¬Halt u) ∨
          ∃ en m, Routed en ∧ Back en m ∧ u = m)
        (fun st => ∃ en m, Routed en ∧ Back en m ∧ st = m) ⟨s, addr (off := off) 2⟩ ∧
      CallTrace M.resolver X Stop skipped Seq 1 seqEnd Seg Callee Entry Back
        (fun _ m u => u = m) Halt ⟨s, addr (off := off) 2⟩ := by
  intro X skipped Seg Callee Halt Back Seq seqEnd Entry Routed
  have hU := exUnit_eq off
  have hoff : addr (off := off) 2 + off = addr (off := off) 5 := by
    obtain ⟨S, hS, he⟩ := hsite.target
    rw [hT] at hS
    cases hS
    rw [he]
    exact Int64.ofInt_toInt _
  have h3 : addr (off := off) 3 = addr (off := off) 2 + 4 := addrOf_instr_succ h4.1 get2
  have hexits : exits exCfg exParts = [1] := rfl
  let E := t.regs.SP.toBitVec
  have hsB := hinv.2.2.1
  have hB : ((geometry exCfg.cfg).bodySp t.regs.SP.toBitVec).toNat % 16 = 0 := by
    rw [← hsB]; exact hinv.sp_aligned
  let B := (geometry exCfg.cfg).bodySp t.regs.SP.toBitVec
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
  have hal5 : (addr (off := off) 5).toBitVec.toNat % 4 = 0 := by
    rw [← addr6]
    exact h4.2 6 _ get6
  have hrule := callRuleP_correct exCfg.cfg rfl .nonPic false "ex_helper" ".Lex_skip" off
    (enter exCfg).prog ((epilogue exCfg).prog ++ helper) M null (addr (off := off) 5) 0 T e []
    (Owned (geometry exCfg.cfg).A_b ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec))
    (Owned (geometry exCfg.cfg).A_b ((geometry exCfg.cfg).bodyAddr t.regs.SP.toBitVec))
    R R ra t Stop own (fun _ => True) (· = s) (fun _ _ => True)
    (fun _ _ m u => u = m) (fun _ _ m u => u = m)
    rfl (Nat.zero_le _) ?_ (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) h4 hnull hval ?_
    ?_ ?_ ?_ ?_ ?_ ?_ s rfl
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
  · exact fun _ => hal5
  · intro _
    show addr 5 ≠ addr 2 + 4
    rw [← h3]
    exact addr_ne h4 (by omega) (by omega) (by omega)
  · -- The routing (the `bl`'s state) is not at the body's stop.
    rintro s' hs' u hu
    have hu' : u = ⟨s, addr (off := off) 2⟩ := by rw [← show s' = s from hs']; exact hu
    rw [hu']
    exact hnStop2
  · intro _
    refine ⟨hsite, ?_⟩
    show AlignedVeneerAvoiding _ _ (addr 2 + off) (addr 5) _ _
    rw [hoff]
    exact AlignedVeneerAvoiding.refl _ _ _ _ _
  · intro h
    simp [CodeModel.callAccess] at h
  · -- The callee: the helper's total contract, lifted, at the entry the `bl` reaches.
    rintro hsk s' hs' en hro
    rw [show s' = s from hs'] at hro
    obtain rfl := direct_routed_eq hoff hal5 (fun _ h => by simp [CodeModel.callAccess] at h)
      hsk hro
    have hcalled : Called (addr (off := off) 5) (exRet (off := off)) s
        ⟨{ s with regs := s.regs.setXReg .X30 (exRet (off := off)).toBitVec }, addr (off := off) 5⟩ :=
      ⟨rfl, hal5, by simp only [getXReg_setXReg_self]; rfl, Keeps.setXReg _ s (by simp) _⟩
    refine (CalleeContract.toP (Keep := fun d => UnwindCells exCfg.cfg ra t d ∧ True)
      (Reach := fun s0 t' =>
        t' = { s0 with regs := s0.regs.setXReg .X30 (exRet (off := off)).toBitVec })
      ?_) s rfl _ hcalled rfl
    rintro s' hs' t' ⟨hpc, -, h30, hk⟩ ht' hargs
    rw [show s' = s from hs'.symm] at hk ht'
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
      (helper_run M.resolver ⟨⟨hcells, trivial⟩, ?_⟩ ⟨⟨hcells, trivial⟩, ?_⟩ ?_ ha')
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
    · rintro (⟨h, -⟩ | h)
      · exact addr_ne h4 (by omega) (by omega) (by omega : 5 ≠ 3) (h.trans h3.symm)
      · rw [ht'] at h
        exact hnStop5 h
  · -- The continuation: the call's return is the final epilogue's entry, a stop.
    rintro _ - _ - m ⟨-, -, hb⟩
    obtain ⟨⟨hpc, hsp⟩, -, -, -⟩ := hb fun h => absurd h.1 (by decide)
    exact Guarantee.at_stop (hStop3 m (hpc.trans h3.symm) hsp) rfl rfl
  exact hrule


/-- The function at trace level: `functionP_correct` and `functionP_correct`'s trace
decomposition, from `AAPCS64.Call`, to the first return to `ra` with `sp` back at `E`. -/
theorem ex_contractP (off : Int64) [l : WellFormedLayout (exUnit off)] (M : LinkModel)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (e : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (h4 : A64Layout (exUnit off))
    (hnull : null "ex_helper" = false)
    (hval : M.addrValue null "ex_helper" = some (addr (off := off) 5))
    (hsite : M.Call26At null T (addr (off := off) 2) "ex_helper" off)
    (hT : T "ex_helper" 0 (addr (off := off) 2).toInt = some (addr (off := off) 5).toInt)
    (hroom : 16 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed exCfg.cfg e t) R ra t)
    (hra : ∀ k ≤ 5, ra ≠ addr (off := off) k) :
    let hU := exUnit_eq off
    let X := (exUnit off).toExecutable
    let E := t.regs.SP.toBitVec
    let I := BodyInvP exCfg.cfg ra t M.resolver X
      (@bodyCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0)
      (OwnState
        (@fnCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0)
        (@cieCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0)
        (@signedCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0))
      (· = addr (off := off) 5)
      (fun brPc pc => ∃ b ∈ dispatchBrs exCfg exParts,
        brPc = (exUnit off).toExecutable.addrOf (0 + headLen exCfg + b.1) ∧
          ∃ l ∈ b.2, (exUnit off).toExecutable.labels.label? l = some pc)
    Guarantee machine M.resolver X (Returned ra E)
        (@FnSegInv _ exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0 e R R
          ra (fun _ _ => True) t I (fun _ _ => True))
        (fun st => Returned ra E st ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed exCfg.cfg e t) R ra t st.data ∧ True)
        ⟨t, addr (off := off) 0⟩ ∧
      @FnSegments _ exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0
        M.resolver X e R R ra (fun _ _ => True) t I (fun _ _ => True) := by
  intro hU X E I
  -- The site's target is the helper.
  have hoff : addr (off := off) 2 + off = addr (off := off) 5 := by
    obtain ⟨S, hS, he⟩ := hsite.target
    rw [hT] at hS
    cases hS
    rw [he]
    exact Int64.ofInt_toInt _
  have h3 : addr (off := off) 3 = addr (off := off) 2 + 4 := addrOf_instr_succ h4.1 get2
  have hexits : exits exCfg exParts = [1] := rfl
  have hfn := @functionP_correct _ exCfg exParts [] (exFl off) helper (castLayout hU l) M.resolver
    e R R ra (fun _ _ => True) {} t "ex_fn" (· = addr (off := off) 5) (fun _ _ => True)
  have hlr : exCfg.cfg.lr t.pauth ra t.regs.SP.toBitVec = ra := Pac.lr_noPac rfl _ _ _
  simp only [toExecutable_cast hU l, hlr] at hfn
  -- `ReturnsOnce`, from the addresses: `ra` is none of the function's.
  have hroom' :
      (geometry exCfg.cfg).N + exCfg.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat := by
    have : (geometry exCfg.cfg).N + exCfg.cfg.realignMax = 16 := rfl
    omega
  have hro := @ReturnsOnce.of_frame _ exCfg exParts [] (exFl off) helper (castLayout hU l)
    M.resolver e R ra t "ex_fn" R hroom' hcall (exParts_linked off) (by decide)
    (fun n hn => by
      rw [toExecutable_cast hU l, List.length_nil, Nat.zero_add]
      exact hra n (by have : headLen exCfg = 2 := rfl; omega))
    (fun j hj n hn hn' => by
      rw [toExecutable_cast hU l]
      rw [hexits, List.mem_singleton] at hj
      subst hj
      have : epiRet exCfg = 1 := rfl
      have : n = 1 := by omega
      subst this
      exact hra 4 (by omega))
  simp only [toExecutable_cast hU l] at hro
  refine (fun h => ⟨h.1.weaken (fun _ h => h) fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
    h.2⟩) (hfn rfl exParts_function (exParts_linked off) ?_ rfl (fun _ _ _ _ _ => trivial) ?_
      (fun h => absurd h (by decide)) hro ?_ hcall)
  · -- The helper is not inside the function.
    rintro pc rfl j hj0 hj
    have : (exFl off).length = 5 := rfl
    rw [List.length_nil, Nat.zero_add]
    exact addr_ne h4 (Nat.le_refl 5) (by omega) (by omega)
  · exact hroom'
  -- The body premise, by the call rule at trace level.
  intro s hinv _ _
  have hst := exStop_facts off h4 ra t hra
  have hrule := ex_rule off M null T e R ra t h4 hnull hval hsite hT hinv _ hst.1 (hst.2.1 _)
    (hst.2.2 _)
  have hsB := hinv.2.2.1
  have hB : ((geometry exCfg.cfg).bodySp t.regs.SP.toBitVec).toNat % 16 = 0 := by
    rw [← hsB]; exact hinv.sp_aligned
  have hin : ∀ pc, @fnCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0
      pc → ∃ k, k ≤ 4 ∧ pc = addr (off := off) k := by
    rintro pc ⟨j, hj, hpc⟩
    rw [toExecutable_cast hU l] at hpc
    have hlen : (fnFrag exCfg exParts).prog.length = 5 := by decide
    rw [hlen, List.mem_range] at hj
    rw [hpc, Nat.zero_add]
    exact ⟨j, by omega, rfl⟩
  have hout : ∀ d' ret u, ¬OwnState
      (@fnCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0)
      (@cieCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0)
      (@signedCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0)
      d' ret ⟨u, addr (off := off) 5⟩ := by
    intro _ _ _ hown
    obtain ⟨k, hk, h⟩ := hin _ hown.1
    exact addr_ne h4 (by omega) (by omega) (by omega) h
  -- The call rule's guarantee is the body's: `BodyInvP` at every state.
  have hIn : ∀ u : MachineState,
      @bodyCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout
        ([] : Code).length u.pc → exOwn (off := off) s u :=
    fun _ h => @ownState_of_bodyCode _ exCfg exParts _ (castLayout hU l).toLayout _ _ _ _ h
  have hnsk : ¬(false = true ∧ addr (off := off) 5 = 0) := fun h => absurd h.1 (by decide)
  refine hrule.1.weaken ?_ ?_
  · intro u h
    rcases h with h | ⟨-, h⟩ | ⟨_, m, -, ⟨-, -, hb⟩, hum⟩
    · refine ⟨h.1.1, bodyInvP_of_callSeg (h := h) hIn (fun _ h => Or.inl h) fun u hu => ?_,
        trivial⟩
      have hu' : u = ⟨s, addr (off := off) 2⟩ := hu
      subst hu'
      exact (bodyInv_site h4 hoff hB hout hinv.unwindCells hinv.2.2.2.1).toP
    · exact ⟨h.1.1, bodyInvP_of_calleeSeg (h := h) hIn (fun _ h => Or.inl h), trivial⟩
    · rw [hum]
      obtain ⟨⟨hpc, -⟩, hsa, hinv', -⟩ := hb hnsk
      obtain ⟨md, pc⟩ := m
      have hpc3 : pc = addr (off := off) 3 := hpc.trans h3.symm
      subst hpc3
      exact ⟨hsa, (bodyInv_exit hinv'.unwindCells hinv'.2.2.2.1).toP, trivial⟩
  · intro u _ h
    obtain ⟨_, m, -, ⟨-, -, hb⟩, hum⟩ := h
    rw [hum]
    obtain ⟨⟨hpc, hsp⟩, -, hinv', -⟩ := hb hnsk
    exact ⟨⟨⟨1, by rw [hexits]; simp, hpc.trans h3.symm⟩, hsp⟩, hinv'.toFrameInv, trivial,
      fun h => absurd h (by decide)⟩

/-- **The total case**: under `ex_contractP`'s premises, every run of the function that passes no
`false` label before its first return reaches it (`Guarantee.total`), with no rely. -/
theorem ex_total (off : Int64) [l : WellFormedLayout (exUnit off)] (M : LinkModel)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (e : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (h4 : A64Layout (exUnit off))
    (hnull : null "ex_helper" = false)
    (hval : M.addrValue null "ex_helper" = some (addr (off := off) 5))
    (hsite : M.Call26At null T (addr (off := off) 2) "ex_helper" off)
    (hT : T "ex_helper" 0 (addr (off := off) 2).toInt = some (addr (off := off) 5).toInt)
    (hroom : 16 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed exCfg.cfg e t) R ra t)
    (hra : ∀ k ≤ 5, ra ≠ addr (off := off) k)
    (r : Run machine M.resolver (exUnit off).toExecutable
      (Returned ra t.regs.SP.toBitVec) ⟨t, addr (off := off) 0⟩)
    (hr : ∀ n, (∀ m ≤ n, ¬Returned ra t.regs.SP.toBitVec (r.st m)) → false ∉ r.lab n) :
    ∃ n, Returned ra t.regs.SP.toBitVec (r.st n) :=
  (ex_contractP off M null T e R ra t h4 hnull hval hsite hT hroom hcall hra).1.total r hr

/-- **Every state is aligned and the return is `AAPCS64.Ret`**, from the guarantee. -/
theorem ex_safe (off : Int64) [l : WellFormedLayout (exUnit off)] (M : LinkModel)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (e : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (h4 : A64Layout (exUnit off))
    (hnull : null "ex_helper" = false)
    (hval : M.addrValue null "ex_helper" = some (addr (off := off) 5))
    (hsite : M.Call26At null T (addr (off := off) 2) "ex_helper" off)
    (hT : T "ex_helper" 0 (addr (off := off) 2).toInt = some (addr (off := off) 5).toInt)
    (hroom : 16 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed exCfg.cfg e t) R ra t)
    (hra : ∀ k ≤ 5, ra ≠ addr (off := off) k) :
    Guarantee machine M.resolver (exUnit off).toExecutable
      (Returned ra t.regs.SP.toBitVec) (fun st => SpAligned st.data)
      (fun st => AAPCS64.Ret (stackNeed exCfg.cfg e t) R ra t st.data) ⟨t, addr (off := off) 0⟩ :=
  (ex_contractP off M null T e R ra t h4 hnull hval hsite hT hroom hcall hra).1.weaken
    (fun _ h => h.spAligned) fun _ _ h => h.2.2.1

/-! ## The trace's parts are fixed by first boundary events -/

/-- **`bl f; <epilogue>`: the call's split recovers the callee's entry and the return.** The call's
return is the final epilogue's first instruction, so it is also the body's stop. A prefix of the
call from the `bl` to the body's stop is not a routing prefix nor an unfinished call: it splits
after the `bl`'s step (one, `callSeqLen`), at the first state after it at the callee's entry,
and at the callee's first `Halt`, a state the call returns to from that entry (`CallBack`), then
the continuation. -/
theorem ex_callSplit (off : Int64) [l : WellFormedLayout (exUnit off)] (M : LinkModel)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (e : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (h4 : A64Layout (exUnit off))
    (hnull : null "ex_helper" = false)
    (hval : M.addrValue null "ex_helper" = some (addr (off := off) 5))
    (hsite : M.Call26At null T (addr (off := off) 2) "ex_helper" off)
    (hT : T "ex_helper" 0 (addr (off := off) 2).toInt = some (addr (off := off) 5).toInt)
    (hra : ∀ k ≤ 5, ra ≠ addr (off := off) k) {s : MachineData}
    (hinv : FrameInv exCfg.cfg e R ra t s) :
    let X := (exUnit off).toExecutable
    ∀ tr u, Reach machine M.resolver X (exStop (off := off) ra t) ⟨s, addr (off := off) 2⟩ tr u →
      exStop (off := off) ra t u →
      ∃ trS trV m tr₂ m' tr₃, tr = trS ++ trV ++ (tr₂ ++ tr₃) ∧ trS.length = 1 ∧
        (∀ p ∈ trV, ¬Called (addr (off := off) 5) (exRet (off := off)) s p.1) ∧
        Called (addr (off := off) 5) (exRet (off := off)) s m ∧
        Reach machine M.resolver X (exHalt (off := off) ra t) m tr₂ m' ∧
        exHalt (off := off) ra t m' ∧
        exBack (off := off) e R ra t m m' ∧
        Reach machine M.resolver X (exStop (off := off) ra t) m' tr₃ u := by
  intro X tr u hr hu
  have hst := exStop_facts off h4 ra t hra
  have hct := (ex_rule off M null T e R ra t h4 hnull hval hsite hT hinv _ hst.1 (hst.2.1 _)
    (hst.2.2 _)).2 tr u hr
  have hnsk : ¬(false = true ∧ addr (off := off) 5 = 0) := fun h => absurd h.1 (by decide)
  have hent : ∀ p : MachineState, Called (addr (off := off) 5) (exRet (off := off)) s p →
      CallEntry (false = true ∧ addr (off := off) 5 = 0) (addr (off := off) 5) (exRet (off := off))
        (exReach (off := off)) s p :=
    fun p hc => ⟨fun h => absurd h hnsk, fun _ => ⟨hc, fun h => by
      simp [CodeModel.callAccess] at h⟩⟩
  rcases hct with ⟨-, -, -, -, hnh⟩ | ⟨-, -, -, -, -, -, -, -, -, -, hnh, -⟩ |
      ⟨trS, trV, m, tr₂, rfl, ⟨hlen, -, -, -, hV, hm⟩, -, -, -, h⟩
  · exact absurd (.inr hu) hnh
  · exact absurd (.inr hu) hnh
  · rcases h with ⟨hsk, -⟩ | ⟨-, -, -, -, hnh⟩ | ⟨-, tr₂', m', tr₃, rfl, h₂, -, -, hh, hb, h₃, -⟩
    · exact absurd hsk hnsk
    · exact absurd (.inr hu) hnh
    · exact ⟨trS, trV, m, tr₂', m', tr₃, rfl, hlen, fun p hp hc => hV p hp (hent p.1 hc),
        (hm.2 hnsk).1, h₂, hh, hb, h₃⟩

/-- **A direct call to its own address with `x30 = ret` keeps its `bl` in the routing.** At such
a call site the callee's entry (`CallEntry`) already holds, so a cut at the first entry state
would leave the routing empty and count the `bl` as the callee's first step. `CallTrace` counts
the call sequence's steps instead (`callSeqLen`): every prefix of the call is empty or starts
with the `bl`'s step, from the call site to the state after it, `seqEnd`. -/
theorem selfCall_bl_in_routing {Rs : SymbolResolver} {X : Executable} {cm : CodeModel}
    {Stop Seg Callee Halt : MachineState → Prop} {Back : MachineState → MachineState → Prop}
    {Cont : MachineState → MachineState → MachineState → Prop} {P ret slot : Int64}
    {seqEnd : MachineState} {Rch : MachineData → MachineData → Prop} {s : MachineData}
    (hal : P.toBitVec.toNat % 4 = 0) (hx30 : s.regs.getXReg .X30 = ret.toUInt64) (hR : Rch s s)
    (h : CallTrace Rs X Stop (false = true ∧ P = 0) (CallSeqState cm false P P slot s)
      (callSeqLen false P) seqEnd Seg Callee (CallEntry (false = true ∧ P = 0) P ret Rch s) Back
      Cont Halt ⟨s, P⟩) :
    CallEntry (false = true ∧ P = 0) P ret Rch s ⟨s, P⟩ ∧
      ∀ tr u, Reach machine Rs X Stop ⟨s, P⟩ tr u → tr = [] ∨
        ∃ l trR, tr = (⟨s, P⟩, l) :: trR ∧ Reach machine Rs X Stop ⟨s, P⟩ [(⟨s, P⟩, l)] seqEnd := by
  have hnsk : ¬(false = true ∧ P = 0) := fun h => absurd h.1 (by decide)
  refine ⟨⟨fun h => absurd h hnsk, fun _ => ⟨⟨rfl, hal, hx30, Keeps.refl _ _⟩, hR⟩⟩, ?_⟩
  -- The call sequence's trace is its one step, from the call site.
  have hone : ∀ trS : List (MachineState × List Bool), trS.length = callSeqLen false P →
      (∀ p ∈ trS, CallSeqState cm false P P slot s p.1) → ∃ l, trS = [(⟨s, P⟩, l)] := by
    intro trS hlen hsrc
    have hlen' : trS.length = 1 := hlen
    rcases trS with _ | ⟨⟨q, l⟩, _ | ⟨_, _⟩⟩
    · simp at hlen'
    · have hq : q = ⟨s, P⟩ := by
        have := hsrc (q, l) (by simp)
        simpa [CallSeqState, CodeModel.callAccess] using this
      exact ⟨l, by rw [hq]⟩
    · simp at hlen'
  intro tr u hr
  rcases h tr u hr with ⟨hlt, -⟩ | ⟨trS, trV, rfl, hlen, hS, hsrc, -⟩ |
      ⟨trS, trV, en, tr₂, rfl, ⟨hlen, hS, hsrc, -⟩, -⟩
  · have hlt' : tr.length < 1 := hlt
    exact .inl (List.eq_nil_of_length_eq_zero (by omega))
  · obtain ⟨l, rfl⟩ := hone trS hlen hsrc
    exact .inr ⟨l, trV, rfl, hS⟩
  · obtain ⟨l, rfl⟩ := hone trS hlen hsrc
    exact .inr ⟨l, trV ++ tr₂, rfl, hS⟩

/-- **An `x16`-to-`x0` callee: the continuation sees the actual `x16`.** A callee's result facts
`Mres en m` relate its return `m` to the entry `en` the routing reached, and the continuation
premise is indexed by that entry (`CallRouted`). For a direct call whose `bl` lands on the callee
(`P + off = a`, no veneer), that entry is the state after the `bl`, so the continuation of a
callee returning its entry's `x16` in `x0` sees the call site's `x16`. -/
theorem direct_x16_to_x0 {Rs : SymbolResolver} {X : Executable} {cm : CodeModel}
    {Stop K : MachineState → Prop} {P a slot ret off : Int64} {B : BitVec 64} {skipped : Prop}
    {F : MachineData → Prop}
    {Rch : MachineData → MachineData → Prop} {s : MachineData} {en m : MachineState}
    (hoff : P + off = a) (hal : a.toBitVec.toNat % 4 = 0) (hR : ∀ d, Rch s d) (hsk : ¬skipped)
    (hro : CallRouted Rs X Stop (CallSeqState cm false P a slot s) (callSeqLen false a)
      (callChain false P a slot ret off s (callSeqLen false a)) (CallEntry skipped a ret Rch s)
      ⟨s, P⟩ en)
    (hb : CallBack skipped K ret B (fun en m => m.regs.X0 = en.regs.X16) F en m) :
    m.data.regs.X0 = s.regs.X16 := by
  obtain rfl := direct_routed_eq hoff hal hR hsk hro
  rw [(hb.2.2 hsk).2.2.2]
  rfl

/-- **An enclosing stop at the callee's address, for an `x16` the routing cannot produce.** With
`Stop` the body's stop or "at the helper with `x16` not the call site's", a `Called` state with
another `x16` is a `Stop` state at the helper's entry, where no callee can meet a contract (its
first stop would have to be a return, and `a ≠ ret`). The direct `bl` with no veneer keeps `x16`,
so the routing never reaches such a state, and the rule, whose callee premise is asked only at
routed entries, still applies: every run from the `bl` returns to it. -/
theorem ex_rule_x16 (off : Int64) [l : WellFormedLayout (exUnit off)] (M : LinkModel)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (e : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (h4 : A64Layout (exUnit off))
    (hnull : null "ex_helper" = false)
    (hval : M.addrValue null "ex_helper" = some (addr (off := off) 5))
    (hsite : M.Call26At null T (addr (off := off) 2) "ex_helper" off)
    (hT : T "ex_helper" 0 (addr (off := off) 2).toInt = some (addr (off := off) 5).toInt)
    (hra : ∀ k ≤ 5, ra ≠ addr (off := off) k) {s : MachineData}
    (hinv : FrameInv exCfg.cfg e R ra t s) :
    let X := (exUnit off).toExecutable
    let Stop := fun st : MachineState => exStop (off := off) ra t st ∨
      (st.pc = addr (off := off) 5 ∧ st.data.regs.X16 ≠ s.regs.X16)
    Guarantee machine M.resolver X Stop (fun _ => True)
      (fun st => Returned (exRet (off := off)) (exB t) st) ⟨s, addr (off := off) 2⟩ := by
  intro X Stop
  have hst := exStop_facts off h4 ra t hra
  have hnsk : ¬(false = true ∧ addr (off := off) 5 = 0) := fun h => absurd h.1 (by decide)
  refine (ex_rule off M null T e R ra t h4 hnull hval hsite hT hinv Stop
    (fun st h1 h2 => .inl (hst.1 st h1 h2)) ?_ ?_).1.weaken (fun _ _ => trivial) ?_
  · rintro (h | ⟨h, -⟩)
    · exact hst.2.1 _ h
    · exact addr_ne h4 (by omega) (by omega) (by omega : 2 ≠ 5) h
  · rintro (h | ⟨-, h⟩)
    · exact hst.2.2 _ h
    · exact h rfl
  · rintro st - ⟨_, m, -, ⟨-, -, hb⟩, rfl⟩
    exact (hb hnsk).1

omit [PACFunction] in
/-- **A direct `bl` to its own continuation is not a taken call.** With `off = 4` the `bl`'s target
is the continuation `ret = P + 4`, and the state after it, `sp` unchanged, is already the return
(`Returned ret B`): a callee contract could hold there with no instruction run. `CallRuleP` asks
`a ≠ ret` of a taken call, which this call cannot meet, and `CallTrace` records that a taken
call's entry is not a `Halt` state, so its callee runs at least one step before its first
`Halt` (`callee_part_nonempty`). -/
theorem bl_to_continuation {cm : CodeModel} {P a : Int64} {B : BitVec 64} {s : MachineData}
    (ha : a = P + 4) (hsp : s.regs.SP.toBitVec = B) :
    Returned (P + callBytes cm false) B
        ⟨{ s with regs := s.regs.setXReg .X30 (P + callBytes cm false).toBitVec }, P + 4⟩ ∧
      ¬(¬(false = true ∧ a = 0) → a ≠ P + callBytes cm false) := by
  have h4 : callBytes cm false = 4 := by simp [callBytes, CodeModel.callAccess]
  refine ⟨⟨by rw [h4], by rw [SP_setXReg]; exact hsp⟩, fun h => ?_⟩
  exact h (fun h => absurd h.1 (by decide)) (by rw [ha, h4])

/-- A callee part from an entry that is not a `Halt` state, to a `Halt` state, is not empty. -/
theorem callee_part_nonempty {Rs : SymbolResolver} {X : Executable} {Halt : MachineState → Prop}
    {en m : MachineState} {tr : List (MachineState × List Bool)} (hen : ¬Halt en)
    (h : Reach machine Rs X Halt en tr m)
    (hm : Halt m) : tr ≠ [] := by
  rintro rfl
  exact hen (by rw [← h.nil_eq]; exact hm)

/-- **The call rule's routed premise suffices for `EntersValidCalleeP.of_bl`**: for a direct call,
an arrival the veneer produces after the `bl` (`EntryFrom`, from the state the `bl` leaves) is an
entry the routing reaches (`CallRouted`), so a callee guarantee asked only at routed entries
meets `of_bl`'s premise. -/
theorem routed_of_bl_arrival {Rs : SymbolResolver} {X : Executable} {cm : CodeModel}
    {Stop : MachineState → Prop} {P a slot ret : Int64} {skipped : Prop}
    {Rch : MachineData → MachineData → Prop}
    {s : MachineData} {seqEnd en : MachineState} (hsk : ¬skipped) (hR : ∀ d, Rch s d)
    (hx : ¬Stop ⟨s, P⟩) (hstep : @step1 _ Rs X ⟨s, P⟩ (· = seqEnd))
    (h : EntryFrom Rs X Stop (Called a ret s) seqEnd en) :
    CallRouted Rs X Stop (CallSeqState cm false P a slot s) (callSeqLen false a) seqEnd
      (CallEntry skipped a ret Rch s) ⟨s, P⟩ en := by
  refine CallRouted.of_step hx (by simp [CallSeqState, CodeModel.callAccess]) hstep
    (h.congr fun st => ⟨fun hc => ⟨fun h => absurd h hsk, fun _ => ⟨hc, hR _⟩⟩,
      fun he => (he.2 hsk).1⟩)

/-- **A body state at the body's first address keeps the body's invariant**, for every function
meeting its trace-level contract (`FnSegments`), whatever its body: a body whose loop returns to
its first address, a retry loop say, keeps `I` and `Jb` there. That address is the prologue's end,
which no prologue state reaches before its end, and, when it is no epilogue address and not `ra`,
no epilogue state is at. -/
theorem bodyInv_at_bodyStart {c : CheckedFrameConfig} {parts : List FnPart} {W : Code} [Layout W]
    {start : Nat} {Rs : SymbolResolver} {X : Executable} {e : Nat} {R R' : Mem 64 → Prop}
    {ra : Int64} {Q : MachineData → MachineData → Prop} {t : MachineData} {I : MachineState → Prop}
    {Jb : MachineData → MachineState → Prop}
    (h : FnSegments c parts W start Rs X e R R' ra Q t I Jb)
    (hepi : ∀ j ∈ exits c parts, ∀ n ≤ epiRet c,
      W.toExecutable.addrOf (start + headLen c + j + n) ≠
        W.toExecutable.addrOf (start + headLen c))
    (hra : ra ≠ W.toExecutable.addrOf (start + headLen c))
    {tr : List (MachineState × List Bool)} {u : MachineState}
    (hr : Reach machine Rs X (Returned ra t.regs.SP.toBitVec) ⟨t, W.toExecutable.addrOf start⟩ tr u)
    (hu : u.pc = W.toExecutable.addrOf (start + headLen c)) :
    ∃ s, I u ∧ Jb s u := by
  rcases h tr u hr with ⟨-, -, -, hne⟩ | ⟨tr₁, m, tr₂, rfl, -, -, -, -, -, -, -, hb⟩
  · exact absurd hu hne
  · rcases hb with ⟨-, -, hB, -⟩ | ⟨tr₂', m', tr₃, rfl, -, -, -, -, -, -, j, hj, -, -, -, -, hE⟩
    · exact ⟨m.data, hB.2.1, hB.2.2⟩
    · rcases hE.2 with ⟨n, hn, hpc⟩ | hret
      · exact absurd (hpc.symm.trans hu) (hepi j hj n hn)
      · exact absurd (hret.1.symm.trans hu) hra

/-- **`CallExample` at its body's first address**: every state of the function's run at the `bl`
has `BodyInvP`, from the trace alone. -/
theorem ex_bodyStart (off : Int64) [l : WellFormedLayout (exUnit off)] (M : LinkModel)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (e : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (h4 : A64Layout (exUnit off))
    (hnull : null "ex_helper" = false)
    (hval : M.addrValue null "ex_helper" = some (addr (off := off) 5))
    (hsite : M.Call26At null T (addr (off := off) 2) "ex_helper" off)
    (hT : T "ex_helper" 0 (addr (off := off) 2).toInt = some (addr (off := off) 5).toInt)
    (hroom : 16 + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed exCfg.cfg e t) R ra t)
    (hra : ∀ k ≤ 5, ra ≠ addr (off := off) k) :
    let hU := exUnit_eq off
    let X := (exUnit off).toExecutable
    ∀ tr u,
      Reach machine M.resolver X (Returned ra t.regs.SP.toBitVec) ⟨t, addr (off := off) 0⟩ tr u →
      u.pc = addr (off := off) 2 →
      BodyInvP exCfg.cfg ra t M.resolver X
        (@bodyCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0)
        (OwnState
          (@fnCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0)
          (@cieCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0)
          (@signedCode exCfg exParts ([] ++ (exFl off ++ helper)) (castLayout hU l).toLayout 0))
        (· = addr (off := off) 5)
        (fun brPc pc => ∃ b ∈ dispatchBrs exCfg exParts,
          brPc = (exUnit off).toExecutable.addrOf (0 + headLen exCfg + b.1) ∧
            ∃ l ∈ b.2, (exUnit off).toExecutable.labels.label? l = some pc) u := by
  intro hU X tr u hr hu
  have hexits : exits exCfg exParts = [1] := rfl
  have hseg := (ex_contractP off M null T e R ra t h4 hnull hval hsite hT hroom hcall hra).2
  refine (@bodyInv_at_bodyStart _ exCfg exParts _ (castLayout hU l).toLayout 0 M.resolver X e R R ra
    (fun _ _ => True) t _ (fun _ _ => True) hseg ?_ ?_ tr u ?_ ?_).elim fun _ h => h.1
  · intro j hj n hn
    rw [hexits, List.mem_singleton] at hj
    subst hj
    have : epiRet exCfg = 1 := rfl
    have : headLen exCfg = 2 := rfl
    rw [toExecutable_cast hU l]
    exact addr_ne h4 (by omega) (by omega) (by omega)
  · rw [toExecutable_cast hU l]
    exact hra 2 (by omega)
  · simpa only [toExecutable_cast hU l] using hr
  · rw [toExecutable_cast hU l]
    exact hu

/-! ## The glue on its own -/

/-- `Guarantee.narrowStop` keeps the stop's other half out of the invariant. -/
example {M : Machine} [ResolverMachine M] [EffectMachine M]
    {Rr : ResolverMachine.Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {S S' I Q : Kraken.MachineState M.Data → Prop}
    {x : Kraken.MachineState M.Data} (h : Guarantee M Rr e (fun st => S st ∨ S' st) I Q x)
    (hQ : ∀ st, I st → Q st → S st) :
    Guarantee M Rr e S (fun st => I st ∧ ¬(S' st ∧ ¬S st)) Q x :=
  h.narrowStop hQ

/-- `Run.failsOn` counts only transitions before the first stop: a run stopped at once passes no
failure, whatever its labels after. -/
example {M : Machine} [ResolverMachine M] [EffectMachine M]
    {Rr : ResolverMachine.Resolver M} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop}
    {x : Kraken.MachineState M.Data} (r : Run M Rr e stop x) (h0 : stop x) (n : Nat) :
    r.failsOn (fun _ => True) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Run.failsOn, ih]
    rw [ite_eq_right fun h => h.2 0 (Nat.zero_le _) (by rw [r.zero]; exact h0)]

end A64FrameTraceTests
