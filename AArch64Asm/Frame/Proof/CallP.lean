/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Trace
public import AArch64Asm.Frame.Proof.Call

/-!
# The call rule, at trace level

Milestone 20, step 20.14b: `callRuleP_correct : ∀ cfg, cfg.record → CallRuleP cfg`, and the
adapters from #148's total contracts to their trace-level forms.

* **The lift** (`Always.withAligned`, `Always.toRaw`): a guarded aligned `Always` run whose final
  states are its stops is a raw-run guarantee with `sp` aligned at every state. Its steps are
  `step1`'s, whose `Effects.All` covers every labelled choice, so the lift holds whatever choices
  the code makes. `CalleeContract.toP`, `EntersValidCallee.toP` and `BodyInv.toP` are this lift,
  pointwise.
* **The call sequence** (`callSeq_chain`): its `callSeqLen` steps, each determined, through
  `callChain`'s states, each a `CallSeqState`.
* **The rule** (`callRuleP_correct`): the call sequence's chain (`Guarantee.chain_then`), then
  from its end the routing's guarded derivation (the veneer's, on the direct path), cut at its
  first end (`Always.cutFin`), then (`Guarantee.always_then_reach`) from the entry it actually
  reached the continuation (skipped) or the callee's guarantee sequenced at its first `Halt` with
  the continuation (`Guarantee.seq`); and the call's trace decomposition (`CallTrace`), by the
  same cuts on traces (`Reach.chain`, `Reach.split_always_src`, `Reach.split`). Only the states
  the routing reaches meet its boundary premises, so a recursive continuation, whose `Stop` may
  hold at the call's own addresses in other activations, can use the rule.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open VerifiedAsm
open AArch64Asm.Link

@[expose] public section

namespace AArch64Asm.Frame

/-! ## The lift -/

/-- **`sp` aligned at every state of a guarded aligned run** whose final states are aligned: every
step's source is, by `alignedStep`. -/
theorem Always.withAligned [PACFunction] {Rs : SymbolResolver} {X : Executable}
    {A : MachineData → Prop} {I H F : MachineState → Prop}
    {x : MachineState} (h : Always I (gstepUntil (alignedMachine Rs) A X H) F x)
    (hF : ∀ st, I st → F st → SpAligned st.data) :
    Always (fun u => SpAligned u.data ∧ I u) (gstepUntil (alignedMachine Rs) A X H) F x := by
  induction h with
  | done s hp => exact .done s ⟨⟨hF s hp.1 hp.2, hp.1⟩, hp.2⟩
  | step s mid hs _ ih => exact .step s mid ⟨⟨hs.2.2.2.1, hs.1⟩, hs.2⟩ ih

/-- **A guarded aligned run is a raw one**: its steps are `step1`'s, from states that are not its
stops. -/
theorem gstepUntil_raw [PACFunction] {Rs : SymbolResolver} {X : Executable} {A : MachineData → Prop}
    {H : MachineState → Prop}
    (st : MachineState) (P : @Post MachineState) (h : gstepUntil (alignedMachine Rs) A X H st P) :
    ¬H st ∧ @step1 _ Rs X st P :=
  ⟨h.1, h.2.2.2⟩

/-- **The lift**: a guarded aligned `Always` whose final states are its stops, aligned, with
`Q`, is a raw-run guarantee to the same stops, with `sp` aligned at every state. -/
theorem Always.toRaw [PACFunction] {Rs : SymbolResolver} {X : Executable}
    {I H F Q : MachineState → Prop} {x : MachineState}
    (h : Always I (gstepUntil (alignedMachine Rs) SpAligned X H) F x)
    (hF : ∀ st, I st → F st → H st ∧ SpAligned st.data ∧ Q st) :
    Guarantee machine Rs X H (fun u => SpAligned u.data ∧ I u) Q x :=
  Guarantee.ofAlways gstepUntil_raw (Always.mono (fun _ h => h) (fun _ _ _ h => h)
    (fun st hI hF' => ⟨(hF st hI.2 hF').1, (hF st hI.2 hF').2.2⟩)
    (Always.withAligned h fun st hI hF' => (hF st hI hF').2.1))

theorem step1_imp [PACFunction] {Rs : SymbolResolver} {X : Executable} {st : MachineState}
    {P P' : MachineState → Prop}
    (h : @step1 _ Rs X st P) (hp : ∀ st, P st → P' st) : @step1 _ Rs X st P' :=
  all_imp h hp

/-- **The callee's contract, at trace level**: `CalleeContract` lifted, with `Keep` on the
state's data. -/
theorem CalleeContract.toP [PACFunction] {Rs : SymbolResolver} {X : Executable} {a ret : Int64}
    {B : BitVec 64} {e : Nat}
    {args : List UInt8} {Rc Rc' : Mem 64 → Prop} {Stop Own : MachineState → Prop}
    {Keep : MachineData → Prop} {Reach : MachineData → MachineData → Prop}
    {Pre : MachineData → Prop} {Mres : MachineData → MachineData → Prop}
    (h : CalleeContract Rs X a ret B e args Rc Rc' Stop Keep Own Reach Pre Mres) :
    CalleeContractP Rs X a ret B e args Rc Rc' Stop (fun u => Keep u.data) Own Reach Pre Mres :=
  fun s hs t' hc hr ha =>
    (Always.toRaw (h s hs t' hc hr ha) fun _ _ hp => ⟨.inl hp.1, hp.2.1, hp⟩).weaken
      (fun _ h => ⟨h.2.1, h.2.2, h.1⟩) (fun _ _ h => h)

/-- **Entering a valid callee, at trace level**: `EntersValidCallee` lifted. -/
theorem EntersValidCallee.toP [PACFunction] {Rs : SymbolResolver} {X : Executable}
    {cfg : FrameConfig} {B : BitVec 64} {ValidEntry : Int64 → Prop}
    {Cells : MachineData → Prop} {Own : Int64 → MachineState → Prop} {st : MachineState}
    (h : EntersValidCallee Rs X cfg B ValidEntry Cells Own st) :
    EntersValidCalleeP Rs X cfg B ValidEntry Cells Own st :=
  ⟨h.1, step1_imp h.2 fun _ ⟨hv, hne, hA⟩ => ⟨hv, hne,
    (Always.toRaw hA fun _ _ hp => ⟨hp.1, hp.2.1, hp⟩).weaken
      (fun _ h => ⟨h.2.1, h.2.2, h.1⟩) (fun _ _ h => h)⟩⟩

/-- **The body's invariant, at trace level**: `BodyInv` lifted. -/
theorem BodyInv.toP [PACFunction] {Rs : SymbolResolver} {cfg : FrameConfig} {ra : Int64}
    {t : MachineData} {X : Executable}
    {InBody : Int64 → Prop} {Own : MachineData → Int64 → MachineState → Prop}
    {ValidEntry : Int64 → Prop} {Targets : Int64 → Int64 → Prop} {st : MachineState}
    (h : BodyInv cfg ra t Rs X InBody Own ValidEntry Targets st) :
    BodyInvP cfg ra t Rs X InBody Own ValidEntry Targets st := fun hin hsp =>
  ⟨(h hin hsp).1, fun hc => ((h hin hsp).2.1 hc).toP, (h hin hsp).2.2⟩

/-! ## The call sequence, step by step -/

/-- **The call sequence is a chain of determined steps** (`callChain`), from the call-site state
`s` at `P`, each of its states a call-sequence state (`CallSeqState`): the `bl`; or `adrp`,
`ldr`, `cbz` and, unless the slot holds 0, `blr`. Each step goes to exactly the next state, so a
trace's first `callSeqLen` transitions are the call sequence's, whatever predicate its states
meet. -/
theorem callSeq_chain [PACFunction] (M : LinkModel) (cm : CodeModel) (nullable : Bool)
    (sym skip : Kraken.Label) (off : Int64) (before rest : Code)
    [WellFormedLayout (callUnit before cm nullable sym skip off rest)]
    (a slot : Int64) (Rest : DataMem → Prop) (s : MachineData) :
    let U := callUnit before cm nullable sym skip off rest
    let X := U.toExecutable
    let P := U.toExecutable.addrOf before.length
    let ret := P + callBytes cm nullable
    let acc := CodeModel.callAccess cm nullable
    A64Layout U → (acc = .gotCall → M.got sym = some slot) →
    (s.dmem =⋆ LinkModel.CallReady acc slot a Rest) →
    ∀ i < callSeqLen nullable a,
      @step1 _ M.resolver X (callChain nullable P a slot ret off s i)
          (· = callChain nullable P a slot ret off s (i + 1)) ∧
        CallSeqState cm nullable P a slot s (callChain nullable P a slot ret off s i) := by
  intro U X P ret acc h4 hslot h_mem i hi
  have hinstrs : ∀ j, (∀ i < j, ∃ ins, U[before.length + i]? = some (.instr ins)) →
      U.toExecutable.addrOf (before.length + j) = P + Int64.ofNat (4 * j) :=
    fun j hj => addrOf_instrs h4.1 before.length hj
  cases nullable
  · -- The `bl`.
    have hk : U[before.length]? = some (.instr ⟨.W64, .BL (.int64 off)⟩) := by
      have := getElem?_mid before (linkedCall cm false sym skip off ++ rest) 0
      rw [Nat.add_zero] at this
      rw [this]; rfl
    have hret : U.toExecutable.addrOf (before.length + 1) = ret :=
      (hinstrs 1 fun | 0, _ => ⟨_, hk⟩).trans rfl
    obtain rfl : i = 0 := by simp [callSeqLen] at hi; omega
    refine ⟨?_, rfl⟩
    show @step1 _ M.resolver X ⟨s, U.toExecutable.addrOf before.length⟩ _
    rw [Step.step1_at M.resolver hk]
    simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setRegOrZr,
      RegOrZr.X30, setRegOrZr_low_reg, Kraken.Effects.All, ConstExpr.evalBranchTarget,
      Step.range, ofInt_int64_toInt]
    rw [hret]
    rfl
  · -- The GOT call.
    have hmid (j : Nat) : U[before.length + j]? = (Seq.gotCall sym skip ++ rest)[j]? :=
      getElem?_mid before (linkedCall cm true sym skip off ++ rest) j
    have hk := hmid 0
    rw [Nat.add_zero] at hk
    have hk1 := hmid 1
    have hk2 := hmid 2
    have hk3 := hmid 3
    simp only [Seq.gotCall, List.cons_append, List.getElem?_cons_zero,
      List.getElem?_cons_succ] at hk hk1 hk2 hk3
    have hall : ∀ i < 4, ∃ ins, U[before.length + i]? = some (.instr ins) := fun
      | 0, _ => ⟨_, hk⟩ | 1, _ => ⟨_, hk1⟩ | 2, _ => ⟨_, hk2⟩ | 3, _ => ⟨_, hk3⟩
    have hret : U.toExecutable.addrOf (before.length + 4) = ret :=
      (hinstrs 4 hall).trans rfl
    have hA1 : U.toExecutable.addrOf (before.length + 1) = P + 4 :=
      (hinstrs 1 fun i hi => hall i (by omega)).trans rfl
    have hA2 : U.toExecutable.addrOf (before.length + 2) = P + 8 :=
      (hinstrs 2 fun i hi => hall i (by omega)).trans rfl
    have hA3 : U.toExecutable.addrOf (before.length + 3) = P + 12 :=
      (hinstrs 3 fun i hi => hall i (by omega)).trans rfl
    have hskip : U.toExecutable.labels.label? skip =
        some (U.toExecutable.addrOf (before.length + 4)) := by
      letI l₂ : WellFormedLayout (linkedCall cm true sym skip off ++ rest) :=
        WellFormedLayout.drop before
      have h1 : (linkedCall cm true sym skip off ++ rest).toExecutable.labels.label? skip =
          some ((linkedCall cm true sym skip off ++ rest).toExecutable.addrOf 4) :=
        Kraken.label?_eq_some_addrOf (by
          change (Seq.gotCall sym skip ++ rest).findIdx? _ = some 4
          simp [Seq.gotCall, List.findIdx?_cons])
      have h2 := Kraken.labels_append_right_subset before
        (linkedCall cm true sym skip off ++ rest) skip _ h1
      exact h2.trans (congrArg some
        (VerifiedAsm.Layout.addrOf_drop before (linkedCall cm true sym skip off ++ rest) 4))
    have hsl : @symbol? M.resolver (.gotEntry .got) sym = some slot := hslot rfl
    have hi4 : i < 4 := by by_cases h : a = 0 <;> simp [callSeqLen, h] at hi <;> omega
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · -- `adrp :got:`.
      refine ⟨?_, Or.inl rfl⟩
      show @step1 _ M.resolver X ⟨s, U.toExecutable.addrOf before.length⟩ _
      rw [Step.step1_at M.resolver hk]
      simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setRegOrZr,
        setRegOrZr_low_reg, Kraken.Effects.All, Step.range, ConstExpr.interp!,
        SymbolResolver.symbol!_of_symbol? hsl]
      rw [adrp_got_page, hA1]
      rfl
    · -- `ldr :got_lo12:`.
      refine ⟨?_, Or.inr (Or.inl rfl)⟩
      have h_mem' : s.dmem =⋆ LinkModel.GotFilled slot a ⋆ Rest := h_mem
      show @step1 _ M.resolver X ⟨{ s with regs := s.regs.setXReg .X16 (gotPage slot) }, P + 4⟩ _
      rw [← hA1, ← adrp_got_page, Step.step1_at M.resolver hk1]
      simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
        AddrOrLit.interpLoad, AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval,
        getRegOrSp_low_reg, getXReg_setXReg_self, ConstExpr.interp!,
        SymbolResolver.symbol!_of_symbol? hsl, RegWidth.bits, BitVec.setWidth_eq]
      rw [ofInt_signed_add, show (~~~4095#64 : BitVec 64) = 18446744073709547520#64 from by decide,
        page_add_lo12]
      simp only [LinkModel.GotFilled] at h_mem'
      rw [load_sep { s with
          regs := s.regs.setXReg .X16 (BitVec.ofInt 64 slot.toInt &&& 18446744073709547520#64) }
        _ .W64 _ a.toUInt64.toBytes Rest h_mem' (UInt64.toBytes_length _)]
      simp only [Kraken.Effects.All_require_read_access, MachineData.setRegOrZr,
        setRegOrZr_low_reg, setXReg_overwrite, load_bytes_u, BitVec.setWidth_eq,
        Kraken.Effects.All]
      rw [show before.length + 1 + 1 = before.length + 2 from rfl, hA2]
      rfl
    · -- `cbz`.
      refine ⟨?_, Or.inr (Or.inr (Or.inl rfl))⟩
      show @step1 _ M.resolver X ⟨{ s with regs := s.regs.setXReg .X16 a.toBitVec }, P + 8⟩ _
      rw [← hA2, Step.step1_at M.resolver hk2, Interp.cbz]
      simp only [getRegOrZr_low_reg, getXReg_setXReg_self, RegWidth.bits, BitVec.setWidth_eq,
        ConstExpr.evalBranchTarget, ConstExpr.interp!, Kraken.Labels.label!_of_label? hskip]
      by_cases ha0 : a = 0
      · rw [ite_eq_left (by rw [ha0]; rfl), hret]
        show _ = if a = 0 then _ else _
        rw [ite_eq_left ha0]
      · rw [ite_eq_right (by simpa [← Int64.toBitVec_inj] using ha0),
          show before.length + 2 + 1 = before.length + 3 from rfl, hA3]
        show _ = if a = 0 then _ else _
        rw [ite_eq_right ha0]
    · -- `blr`, unless the slot holds 0.
      have ha0 : a ≠ 0 := fun h => by simp [callSeqLen, h] at hi
      have hc3 : callChain true P a slot ret off s 3 =
          ⟨{ s with regs := s.regs.setXReg .X16 a.toBitVec }, P + 12⟩ := by
        show (if a = 0 then _ else _) = _
        rw [ite_eq_right ha0]
      refine ⟨?_, Or.inr (Or.inr (Or.inr ⟨ha0, hc3⟩))⟩
      show @step1 _ M.resolver X (callChain true P a slot ret off s 3) _
      rw [hc3]
      show @step1 _ M.resolver X ⟨{ s with regs := s.regs.setXReg .X16 a.toBitVec }, P + 12⟩ _
      rw [← hA3, Step.step1_at M.resolver hk3]
      simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
        MachineData.setRegOrZr, RegOrZr.X30, setRegOrZr_low_reg, getRegOrZr_low_reg,
        getXReg_setXReg_self, Step.range, RegWidth.bits, BitVec.setWidth_eq, ofInt_signed,
        ofInt_int64_toInt]
      rw [show before.length + 3 + 1 = before.length + 4 from rfl, hret]
      rfl

/-! ## The call rule -/

/-- **The call rule's run, at trace level**, for any frame: `callRuleP_correct`'s proof with the
frame abstracted. From the call-site state `s` (aligned, at the call site's `C`, its memory
`CallReady` over some rest), with the routing's invariant `Ir` (at the call sequence's own
states, the skipped call's continuation and, from the callee's invariant `CI`, its entry; the
veneer avoiding `Halt` and the states without it), the callee's guarantee from each entry the
routing reaches (invariant `CI`, postcondition `Q`), its segments' invariant `Kc` (from `CI`),
and the return's facts from `CI` and `Q` (`K`, the frame `F` back and `Mres`): the
continuation premise's guarantee and the call's trace, with the routing's segments in `Ir` and
the callee's in `Kc`. `callRuleP_correct` (`CallRuleP`) and `callRuleP_dyn_correct`
(`CallRulePD`) are this with their frames' invariants.

The run is the call sequence's chain of determined steps (`callSeq_chain`, `Guarantee.chain_then`),
then from its end the routing's guarded derivation (the veneer's on the direct path; none on the
GOT path, whose `blr` or `cbz` ends at the routing's end), cut at its first final state
(`Always.cutFin`), then (`Guarantee.always_then_reach`) from the entry it actually reaches the
continuation (skipped) or the callee's guarantee sequenced at its first `Halt` with the
continuation (`Guarantee.seq`). The call's trace decomposition (`CallTrace`) is the same cuts on
traces: `Reach.chain`, `Reach.split_always_src`, `Reach.split`. -/
theorem callRuleP_run [PACFunction] (M : LinkModel) (cm : CodeModel) (nullable : Bool)
    (sym skip : Kraken.Label) (off : Int64) (before rest : Code)
    [WellFormedLayout (callUnit before cm nullable sym skip off rest)] (a slot : Int64)
    (C : BitVec 64) (Stop K Ir Kc CI : MachineState → Prop) (Pv F : MachineData → Prop)
    (Mres : MachineData → MachineData → Prop) (Q : MachineState → MachineState → Prop)
    (Jk Qk : MachineData → MachineState → MachineState → MachineState → Prop) (s : MachineData) :
    let U := callUnit before cm nullable sym skip off rest
    let X := U.toExecutable
    let P := U.toExecutable.addrOf before.length
    let ret := P + callBytes cm nullable
    let acc := CodeModel.callAccess cm nullable
    let skipped := nullable = true ∧ a = 0
    let Halt : MachineState → Prop := fun st => Returned ret C st ∨ Stop st
    let Reach : MachineData → MachineData → Prop := fun s t' =>
      acc = .gotCall → t'.regs.X16 = a.toUInt64 ∧ t'.regs.X17 = s.regs.X17 ∧ t'.status = s.status
    let Back := CallBack skipped K ret C Mres F
    let Seq := CallSeqState cm nullable P a slot
    let n := callSeqLen nullable a
    let seqEnd := fun s => callChain nullable P a slot ret off s n
    let Routed := fun s => CallRouted M.resolver X Stop (Seq s) n (seqEnd s)
      (CallEntry skipped a ret Reach s)
      ⟨s, P⟩
    A64Layout U → (¬skipped → a.toBitVec.toNat % 4 = 0) → (¬skipped → a ≠ ret) →
    (acc = .gotCall → M.got sym = some slot) →
    (∀ u, CallSeqState cm nullable P a slot s u → ¬Stop u) →
    (acc = .branch →
      AlignedVeneerAvoiding M.resolver X (P + off) a (fun st => Halt st ∨ ¬Ir st) Pv) →
    (acc = .branch → Pv { s with regs := s.regs.setXReg .X30 ret.toUInt64 }) →
    SpAligned s → (∃ Rest, s.dmem =⋆ LinkModel.CallReady acc slot a Rest) →
    (∀ u, CallSeqState cm nullable P a slot s u → Ir u) →
    (skipped → Ir (skipState s ret)) → (skipped → K (skipState s ret)) →
    (¬skipped → ∀ en, Routed s en →
      Guarantee machine M.resolver X Halt (fun u => CI u ∧ SpAligned u.data)
        (fun st => Returned ret C st ∧ SpAligned st.data ∧ Q en st) en) →
    (∀ u, CI u → Ir u) → (∀ u, CI u → Kc u) →
    (¬skipped → ∀ en st, Routed s en → CI st → Returned ret C st → SpAligned st.data →
      Q en st → K st ∧ F st.data ∧ Mres en.data st.data) →
    (∀ en, Routed s en → ∀ m, Back en m →
      Guarantee machine M.resolver X Stop (Jk s en m) (Qk s en m) m) →
    Guarantee machine M.resolver X Stop
        (fun u => ((SpAligned u.data ∧ Ir u) ∧ ¬Halt u) ∨
          (¬skipped ∧ (SpAligned u.data ∧ Kc u) ∧ ¬Halt u) ∨
          ∃ en m, Routed s en ∧ Back en m ∧ Jk s en m u)
        (fun st => ∃ en m, Routed s en ∧ Back en m ∧ Qk s en m st)
        ⟨s, P⟩ ∧
      CallTrace M.resolver X Stop skipped (Seq s) n (seqEnd s) (fun u => SpAligned u.data ∧ Ir u)
        (fun u => SpAligned u.data ∧ Kc u) (CallEntry skipped a ret Reach s) Back (Jk s) Halt
        ⟨s, P⟩ := by
  intro U X P ret acc skipped Halt Reach Back Seq n seqEnd Routed h4 halign hne hgot hStop hbr hPv
    hsa hmem hIrSeq hIrSkip hKskip hG hCIr hCKc hBack hcont
  obtain ⟨Rest, hmem⟩ := hmem
  -- A routed entry of a taken call is a `Called` one, with `Reach`.
  have hcalled_of : ¬skipped → ∀ m, Routed s m → Called a ret s m ∧ Reach s m.data :=
    fun hsk _ ⟨_, _, _, _, _, _, _, hE⟩ => hE.2 hsk
  -- The callee's routed entry is in the routing's invariant, and not a `Halt` state: not the
  -- return (`a ≠ ret`), so not a stop of the callee's guarantee either.
  have hentry : ¬skipped → ∀ m : MachineState, Routed s m → Ir m ∧ ¬Halt m := by
    intro hsk m hro
    have h0 := (hG hsk m hro).safe.inv [] m .refl
    refine ⟨hCIr m h0.1, fun hh => ?_⟩
    have hr : Returned ret C m := by
      rcases hh with hh | hh
      · exact hh
      · exact ((hG hsk m hro).safe.post [] m .refl (.inr hh)).1
    exact Called.not_returned (hne hsk) (hcalled_of hsk m hro).1 hr
  -- A return of the callee entered at `m` is a state the call returns to from `m` (a fact about
  -- `Back`, used only at routed entries).
  have hback : ¬skipped → ∀ m : MachineState, Routed s m →
      ∀ st, CI st → Returned ret C st → SpAligned st.data → Q m st → Back m st := by
    intro hsk m hro st hk hr hsa' hq
    obtain ⟨hK, hF, hmres⟩ := hBack hsk m st hro hk hr hsa' hq
    exact ⟨hK, fun h => absurd h hsk, fun _ => ⟨hr, hsa', hF, hmres⟩⟩
  -- The call sequence's own states are the routing's, not `Halt` states.
  have hseq : ∀ u, Seq s u → (SpAligned u.data ∧ Ir u) ∧ ¬Halt u := by
    intro u hu
    have hk := hu.keeps
    refine ⟨⟨?_, hIrSeq u hu⟩, fun hh => ?_⟩
    · show u.data.regs.SP.toBitVec.toNat % 16 = 0
      rw [hk.1.sp]
      exact hsa
    · rcases hh with hh | hh
      · have hm := hk.2.2
        rw [hh.1] at hm
        exact Frame.ret_not_mem_callAddrs cm nullable P hm
      · exact hStop u hu hh
  -- The call sequence, a chain of determined steps.
  let c := callChain nullable P a slot ret off s
  have hch := callSeq_chain M cm nullable sym skip off before rest a slot Rest s h4 hgot hmem
  have hc : ∀ i < n, ¬Stop (c i) ∧ @step1 _ M.resolver X (c i) (· = c (i + 1)) :=
    fun i hi => ⟨hStop _ (hch i hi).2, (hch i hi).1⟩
  have hcseq : ∀ p : MachineState × List Bool, (∃ i < n, p.1 = c i) → Seq s p.1 :=
    fun _ ⟨i, hi, he⟩ => he ▸ (hch i hi).2
  -- The routing's end.
  let Fin : MachineState → Prop := fun st => SpAligned st.data ∧ if nullable = true ∧ a = 0 then
      st.pc = ret ∧ st.data = { s with regs := s.regs.setXReg .X16 0 }
    else Called a ret s st ∧ Reach s st.data
  have hend : ∀ m, Fin m → CallEntry skipped a ret Reach s m := by
    intro m ⟨_, hm⟩
    by_cases hsk : nullable = true ∧ a = 0
    · rw [ite_eq_left hsk] at hm
      refine ⟨fun _ => ?_, fun h => absurd hsk h⟩
      obtain ⟨md, pc⟩ := m
      obtain ⟨h1, h2⟩ := hm
      simp only at h1 h2
      subst h1 h2
      rfl
    · rw [ite_eq_right hsk] at hm
      exact ⟨fun h => absurd h hsk, fun _ => hm⟩
  have hfin : ∀ m : MachineState, SpAligned m.data → CallEntry skipped a ret Reach s m →
      Fin m := by
    intro m hsa hce
    refine ⟨hsa, ?_⟩
    by_cases hsk : nullable = true ∧ a = 0
    · rw [ite_eq_left hsk, hce.1 hsk]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hsk]
      exact hce.2 hsk
  -- The routing after the call sequence: a guarded derivation from its end to `Fin`.
  -- The routing's end needs no invariant of its own: the callee's guarantee gives it there, at
  -- the entry the trace recovers.
  let Iv : MachineState → Prop := fun u =>
    (SpAligned u.data ∧ (Ir u ∨ Fin u)) ∧ (Halt u → Fin u)
  have hD0 : Always (fun u => Ir u ∨ Fin u)
      (gstepUntil (alignedMachine M.resolver) SpAligned X Halt) Fin (c n) := by
    cases nullable
    · -- The veneer, from the state the `bl` leaves, to `a`.
      show Always (fun u => Ir u ∨ Fin u)
        (gstepUntil (alignedMachine M.resolver) SpAligned X Halt) Fin
        ⟨{ s with regs := s.regs.setXReg .X30 ret.toBitVec }, P + off⟩
      have hs1 : SpAligned { s with regs := s.regs.setXReg .X30 ret.toBitVec } := by
        simpa [SpAligned, SP_setXReg] using hsa
      have hsk : ¬skipped := fun h => absurd h.1 (by decide)
      have hcalled : ∀ st : MachineState, st.pc = a →
          Keeps [.X16, .X17] { s with regs := s.regs.setXReg .X30 ret.toBitVec } st.data →
          Called a ret s st := fun st hpc hk' => by
        refine ⟨hpc, halign hsk, ?_, (Keeps.setXReg [.X16, .X17, .X30] s (r := .X30)
          (by simp) _).trans (hk'.mono (by simp))⟩
        rw [hk'.xreg (r := .X30) (by simp)]
        simp only [getXReg_setXReg_self]; rfl
      have hreach : ∀ st : MachineState, Reach s st.data := fun _ h => by
        simp [acc, CodeModel.callAccess] at h
      have hV := ((hbr rfl).mono fun st h => by
        rcases h with h | h
        · exact .inl h
        · exact .inr fun hi => h (.inl hi)).always (I := fun u => Ir u ∨ Fin u) (Halt := Halt)
            (hPv rfl) hs1
        fun st hpc hk' hsa' => .inr ⟨hsa', by
          rw [ite_eq_right hsk]
          exact ⟨hcalled st hpc hk', hreach st⟩⟩
      refine Always.mono (fun _ h => h) (fun _ _ _ h => h) ?_ hV
      rintro st - ⟨hpc, hk', hsa'⟩
      refine ⟨hsa', ?_⟩
      rw [ite_eq_right hsk]
      exact ⟨hcalled st hpc hk', hreach st⟩
    · by_cases ha0 : a = 0
      · -- The `cbz` skipped the call: the continuation.
        have hsk : skipped := ⟨rfl, ha0⟩
        have hc3 : c n = ⟨{ s with regs := s.regs.setXReg .X16 0 }, ret⟩ := by
          show c (if a = 0 then 3 else 4) = _
          rw [ite_eq_left ha0]
          show (if a = 0 then (⟨_, ret⟩ : MachineState) else _) = _
          rw [ite_eq_left ha0, ha0]
          rfl
        rw [hc3]
        have hsa' : SpAligned { s with regs := s.regs.setXReg .X16 0 } := by
          simpa [SpAligned, SP_setXReg] using hsa
        refine .done _ ⟨.inl (hIrSkip hsk), hsa', ?_⟩
        rw [ite_eq_left hsk]
        exact ⟨rfl, rfl⟩
      · -- The `blr`: the callee's entry.
        have hsk : ¬skipped := fun h => ha0 h.2
        have hc4 : c n = ⟨{ s with regs :=
            (s.regs.setXReg .X16 a.toBitVec).setXReg .X30 ret.toBitVec }, a⟩ := by
          show c (if a = 0 then 3 else 4) = _
          rw [ite_eq_right ha0]
          rfl
        rw [hc4]
        have hcalled : Called a ret s
            ⟨{ s with regs := (s.regs.setXReg .X16 a.toBitVec).setXReg .X30 ret.toBitVec }, a⟩ :=
          ⟨rfl, halign hsk, by simp only [getXReg_setXReg_self]; rfl,
            (Keeps.setXReg [.X16, .X17, .X30] s (r := .X16) (by simp) _).trans
              (Keeps.setXReg [.X16, .X17, .X30] _ (r := .X30) (by simp) _)⟩
        have hreach : Reach s
            { s with regs := (s.regs.setXReg .X16 a.toBitVec).setXReg .X30 ret.toBitVec } :=
          fun _ => ⟨rfl, rfl, rfl⟩
        have hfin1 : Fin ⟨{ s with regs :=
            (s.regs.setXReg .X16 a.toBitVec).setXReg .X30 ret.toBitVec }, a⟩ := by
          refine ⟨by simpa [SpAligned, SP_setXReg] using hsa, ?_⟩
          rw [ite_eq_right hsk]
          exact ⟨hcalled, hreach⟩
        exact .done _ ⟨.inr hfin1, hfin1⟩
  have hD : Always Iv
      (fun st P => ¬Fin st ∧ gstepUntil (alignedMachine M.resolver) SpAligned X Halt st P)
      Fin (c n) :=
    Always.cutFin (Always.guardStop (H := Halt) (fun _ _ h => h.1)
      (Always.withAligned hD0 fun _ _ h => h.1))
  have hT' : ∀ st P, (¬Fin st ∧ gstepUntil (alignedMachine M.resolver) SpAligned X Halt st P) →
      ¬Stop st ∧ @step1 _ M.resolver X st P := fun _ _ h => ⟨fun hs => h.2.1 (.inr hs), h.2.2.2.2⟩
  have hG' : ∀ st P, (¬Fin st ∧ gstepUntil (alignedMachine M.resolver) SpAligned X Halt st P) →
      ¬Halt st ∧ ¬Fin st := fun _ _ h => ⟨h.2.1, h.1⟩
  -- A routing state before its end is in the routing's invariant.
  have hseg : ∀ p, Iv p → ¬Fin p → SpAligned p.data ∧ Ir p :=
    fun _ h hn => ⟨h.1.1, h.1.2.resolve_right hn⟩
  -- An entry the routing reaches, after the call sequence, is a routed one.
  have hnent : ∀ p : MachineState, SpAligned p.data → ¬Fin p →
      ¬CallEntry skipped a ret Reach s p := fun p ha hn he => hn (hfin p ha he)
  have hrouted : ∀ trV m, VerifiedAsm.Reach machine M.resolver X Stop (c n) trV m →
      (∀ p ∈ trV, Iv p.1 ∧ ¬Halt p.1 ∧ ¬Fin p.1) → Fin m → Routed s m := by
    intro trV m h hsrc hFm
    obtain ⟨trS, hlen', hS, hsrcS⟩ := VerifiedAsm.Reach.chain_exists (M := machine) (e := X) (stop := Stop) (c := c) (n := n) hc
    exact ⟨trS, trV, hlen', hS, fun p hp => hcseq p (hsrcS p hp), h,
      fun p hp => hnent p.1 (hsrc p hp).1.1.1 (hsrc p hp).2.2, hend m hFm⟩
  -- The continuation from the routing's end.
  have hk : ∀ tr m, VerifiedAsm.Reach machine M.resolver X Stop (c n) tr m →
      (∀ p ∈ tr, Iv p.1 ∧ ¬Halt p.1 ∧ ¬Fin p.1) → Iv m → Fin m →
      Guarantee machine M.resolver X Stop
        (fun u => Routed s m ∧ ((¬skipped ∧ (SpAligned u.data ∧ Kc u) ∧ ¬Halt u) ∨
          ∃ m', Back m m' ∧ Jk s m m' u))
        (fun u => Routed s m ∧ ∃ m', Back m m' ∧ Qk s m m' u) m := by
    intro tr m hr hsrc hIm hFm
    have hro := hrouted tr m hr hsrc hFm
    have hce := hend m hFm
    by_cases hsk : skipped
    · have hb : Back m m := ⟨by rw [hce.1 hsk]; exact hKskip hsk, fun _ => rfl,
        fun h => absurd hsk h⟩
      exact (hcont m hro m hb).weaken (fun _ h => ⟨hro, .inr ⟨m, hb, h⟩⟩)
        (fun _ _ h => ⟨hro, m, hb, h⟩)
    · have h2 := Guarantee.seq (S₂ := Stop) (hG hsk m hro).withPost
        (J := fun m' u => Back m m' ∧ Jk s m m' u) (Q₂ := fun m' u => Back m m' ∧ Qk s m m' u)
        (fun m' _ hI hQ => by
          have hb := hback hsk m hro m' hI.1.1 hQ.1 hQ.2.1 hQ.2.2
          exact (hcont m hro m' hb).weaken (fun _ h => ⟨hb, h⟩) (fun _ _ h => ⟨hb, h⟩))
        (fun _ _ hh hs => hh (.inr hs))
      refine h2.weaken (fun u h => ⟨hro, ?_⟩) (fun _ _ ⟨m', _, _, h⟩ => ⟨hro, m', h⟩)
      rcases h with ⟨hI, hQ⟩ | ⟨m', _, _, h⟩
      · by_cases hh : Halt u
        · have hQ := hQ hh
          have hb := hback hsk m hro u hI.1 hQ.1 hQ.2.1 hQ.2.2
          exact .inr ⟨u, hb, (hcont m hro u hb).safe.inv [] u .refl⟩
        · exact .inl ⟨hsk, ⟨hI.2, hCKc u hI.1⟩, hh⟩
      · exact .inr ⟨m', h⟩
  have hmain := Guarantee.chain_then hc
    (Guarantee.always_then_reach (M := machine) (e := X) (stop := Stop) hT' hG' hD hk)
  refine ⟨?_, ?_⟩
  · refine hmain.weaken ?_ fun _ _ h => by
      obtain ⟨m, -, -, hro, m', h⟩ := h
      exact ⟨m, m', hro, h⟩
    intro u h
    rcases h with ⟨i, hi, rfl⟩ | ⟨hI, hnF⟩ | ⟨m, -, -, hro, h⟩
    · have := hseq _ (hch i hi).2
      exact .inl ⟨this.1, this.2⟩
    · exact .inl ⟨hseg u hI hnF, fun hh => hnF (hI.2 hh)⟩
    · rcases h with h | ⟨m', hb, h⟩
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨m, m', hro, hb, h⟩)
  · -- The call's trace.
    intro tr u hr
    rcases (show VerifiedAsm.Reach machine M.resolver X Stop (c 0) tr u from hr).chain hc with
      ⟨hlt, rfl, hsrc⟩ | ⟨trS, trR, rfl, hlen', hS, hsrcS, hR⟩
    · -- Inside the call sequence.
      have hu := hseq _ (hch _ hlt).2
      exact .inl ⟨hlt, fun p hp => ⟨hcseq p (hsrc p hp), hseq _ (hcseq p (hsrc p hp))⟩,
        (hch _ hlt).2, hu.1, hu.2⟩
    have hsrcS' : ∀ p ∈ trS, Seq s p.1 ∧ (SpAligned p.1.data ∧ Ir p.1) ∧
        ¬Halt p.1 := fun p hp => ⟨hcseq p (hsrcS p hp), hseq _ (hcseq p (hsrcS p hp))⟩
    -- After the call sequence: the routing strictly before its end, or to its first end.
    have hsplit : ((∀ p ∈ trR, Iv p.1 ∧ ¬Halt p.1 ∧ ¬Fin p.1) ∧ Iv u ∧ ¬Fin u) ∨
        ∃ trV m tr₂, trR = trV ++ tr₂ ∧ VerifiedAsm.Reach machine M.resolver X Stop (c n) trV m ∧
          (∀ p ∈ trV, Iv p.1 ∧ ¬Halt p.1 ∧ ¬Fin p.1) ∧ Iv m ∧ Fin m ∧
          VerifiedAsm.Reach machine M.resolver X Stop m tr₂ u := by
      rcases hR.split_always_src hT' hG' hD with ⟨hA, hsrc⟩ |
          ⟨trV, m, tr₂, rfl, h₁, hsrc, hIm, hFm, h₂⟩
      · have hu := Always.init hA
        by_cases hfu : Fin u
        · exact .inr ⟨trR, u, [], (List.append_nil _).symm, hR, hsrc, hu, hfu, .refl⟩
        · exact .inl ⟨hsrc, hu, hfu⟩
      · exact .inr ⟨trV, m, tr₂, rfl, h₁, hsrc, hIm, hFm, h₂⟩
    rcases hsplit with ⟨hsrc, hu, hfu⟩ | ⟨trV, m, tr₂, rfl, h₁, hsrc, hIm, hFm, h₂⟩
    · refine .inr (.inl ⟨trS, trR, rfl, hlen', hS, fun p hp => (hsrcS' p hp).1, hR,
        fun p hp => ?_, fun p hp => hnent p.1 (hsrc p hp).1.1.1 (hsrc p hp).2.2, hseg u hu hfu,
        fun hh => hfu (hu.2 hh), hnent u hu.1.1 hfu⟩)
      rcases List.mem_append.mp hp with hp | hp
      · exact (hsrcS' p hp).2
      · exact ⟨hseg _ (hsrc p hp).1 (hsrc p hp).2.2, (hsrc p hp).2.1⟩
    -- The routing to the entry `m` it reaches.
    have hroute : CallRoute M.resolver X Stop (Seq s) n (seqEnd s)
        (CallEntry skipped a ret Reach s) ⟨s, P⟩ trS trV m :=
      ⟨hlen', hS, fun p hp => (hsrcS' p hp).1, h₁,
        fun p hp => hnent p.1 (hsrc p hp).1.1.1 (hsrc p hp).2.2, hend m hFm⟩
    have hro : Routed s m := ⟨trS, trV, hroute⟩
    have hce := hend m hFm
    have hIrm : Ir m := by
      by_cases hsk : skipped
      · rw [hce.1 hsk]
        exact hIrSkip hsk
      · exact (hentry hsk m hro).1
    refine .inr (.inr ⟨trS, trV, m, tr₂, (List.append_assoc _ _ _).symm, hroute, fun p hp => ?_,
      ⟨hIm.1.1, hIrm⟩, fun hsk => (hentry hsk m hro).2, ?_⟩)
    · rcases List.mem_append.mp hp with hp | hp
      · exact (hsrcS' p hp).2
      · exact ⟨hseg _ (hsrc p hp).1 (hsrc p hp).2.2, (hsrc p hp).2.1⟩
    -- The continuation's states, from a state the call returns to.
    have hcont' : ∀ m', Back m m' → ∀ tr' u',
        VerifiedAsm.Reach machine M.resolver X Stop m' tr' u' →
        (∀ p ∈ tr', Jk s m m' p.1) ∧ Jk s m m' u' := fun m' hb tr' u' h => by
      refine ⟨fun p hp => ?_, (hcont m hro m' hb).safe.inv _ _ h⟩
      obtain ⟨_, hr', -⟩ := h.mem_src p hp
      exact (hcont m hro m' hb).safe.inv _ _ hr'
    by_cases hsk : skipped
    · have hb : Back m m := ⟨by rw [hce.1 hsk]; exact hKskip hsk, fun _ => rfl,
        fun h => absurd hsk h⟩
      exact .inl ⟨hsk, hb, h₂, hcont' m hb _ _ h₂⟩
    · have hGm := hG hsk m hro
      have hcal : ∀ tr' u', VerifiedAsm.Reach machine M.resolver X Halt m tr' u' →
          SpAligned u'.data ∧ Kc u' := fun tr' u' h => by
        have hI := hGm.safe.inv tr' u' h
        exact ⟨hI.2, hCKc u' hI.1⟩
      have hcsrc : ∀ tr' u', VerifiedAsm.Reach machine M.resolver X Halt m tr' u' →
          ∀ p ∈ tr', (SpAligned p.1.data ∧ Kc p.1) ∧ ¬Halt p.1 := fun tr' u' h p hp => by
        obtain ⟨tr'', hr'', hn⟩ := h.mem_src p hp
        exact ⟨hcal _ _ hr'', hn⟩
      rcases h₂.split (S₁ := Halt) with h | ⟨tr₂', m', tr₃, rfl, h₂', hm', h₃⟩
      · by_cases hhu : Halt u
        · -- The prefix ends at the callee's first `Halt`.
          have hI := hGm.safe.inv _ _ h
          have hQ := hGm.safe.post _ _ h hhu
          have hb := hback hsk m hro u hI.1 hQ.1 hQ.2.1 hQ.2.2
          exact .inr (.inr ⟨hsk, tr₂, u, [], (List.append_nil _).symm, h, hcsrc _ _ h,
            hcal _ _ h, hhu, hb, .refl, hcont' u hb [] u .refl⟩)
        · exact .inr (.inl ⟨hsk, h, hcsrc _ _ h, hcal _ _ h, hhu⟩)
      · have hI := hGm.safe.inv _ _ h₂'
        have hQ := hGm.safe.post _ _ h₂' hm'
        have hb := hback hsk m hro m' hI.1 hQ.1 hQ.2.1 hQ.2.2
        exact .inr (.inr ⟨hsk, tr₂', m', tr₃, rfl, h₂', hcsrc _ _ h₂', hcal _ _ h₂', hm', hb, h₃,
          hcont' m' hb _ _ h₃⟩)


/-- **The call rule, at trace level** (`CallRuleP`, stated in `AArch64Asm.Frame.Trace`), for every
frame with a record: `callRuleP_run` at the body's `B`, with the unwind cells, `K` and
`CallStaysOut` as the routing's invariant (`CallSegInv`), and the callee's `CalleeAt` from the
frame (`FrameInvS.callArgs`) and back (`FrameInvS.of_retArgs`). As in `callRule_correct`,
`null sym = nullable`, `M.addrValue null sym` and the `M.Call26At` half of the direct-path
premise are requirements of the contract that running the linked sequence does not need. -/
theorem callRuleP_correct [PACFunction] (cfg : FrameConfig)
    (hrec : cfg.record = true) : CallRuleP cfg := by
  intro cm nullable sym skip off before rest _ M null a slot T e args L L' R₀ R₀' ra t Stop Own K
    Pre Mres Jk Qk U X P ret acc g E B base outRest R R' Fr S skipped Halt Reach Keep Back Seq n
    seqEnd Routed _ hlen hPre hK hKskip h4 _hnull _hval halign hne hStop hbr hgot hcallee hcont
    s hs
  have hF := hPre s hs
  have hcells : ∀ u : MachineData, u.dmem = s.dmem → UnwindCells cfg ra t u :=
    fun u hu => unwindCells_of_dmem hF.unwindCells hu
  have hcalled_of : ¬skipped → ∀ m, Routed s m → Called a ret s m ∧ Reach s m.data :=
    fun hsk _ ⟨_, _, _, _, _, _, _, hE⟩ => hE.2 hsk
  refine callRuleP_run M cm nullable sym skip off before rest a slot B Stop K
    (fun u => UnwindCells cfg ra t u.data ∧ K u ∧ CallStaysOut Own cm nullable P a slot ret B s u)
    (fun u => UnwindCells cfg ra t u.data ∧ K u ∧ StaysOut Own ret B u)
    (fun u => Keep u ∧ StaysOut Own ret B u)
    (fun s' => ∃ s, Pre s ∧ s' = { s with regs := s.regs.setXReg .X30 ret.toUInt64 })
    (FrameInvS cfg e (Owned g.out base ⋆ L') R' ra t) Mres
    (fun en st => AAPCS64.Ret e (Owned args.length en.data.regs.SP.toBitVec ⋆
        (Fr ⋆ g.LocalArea E L' ⋆ outRest ⋆ R')) ret en.data st.data ∧ Mres en.data st.data)
    Jk Qk s h4 halign hne hgot (hStop s hs)
    (fun hb => (hbr hb).2.mono fun st h => by
      rcases h with h | h
      · exact .inl h
      · by_cases hc : UnwindCells cfg ra t st.data
        · by_cases hk : K st
          · refine .inr (.inr (Classical.byContradiction fun hn => h ⟨hc, hk, fun hsp hown => ?_⟩))
            exact absurd ⟨hsp, hown⟩ hn
          · exact .inr (.inl fun h => hk h.2)
        · exact .inr (.inl fun h => hc h.1))
    (fun _ => ⟨s, hs, rfl⟩) hF.sp_aligned ⟨_, callReady_frame hF.2.2.2.2.2.2⟩
    (fun u hu => ⟨hcells _ hu.keeps.1.dmem, hK s hs u hu, fun _ _ => .inr hu⟩)
    (fun hsk => ⟨hcells _ rfl, hKskip hsk s hs, fun _ _ => .inl ⟨rfl, by
      show (s.regs.setXReg .X16 0).SP.toBitVec = B
      rw [SP_setXReg]
      exact hF.2.2.1⟩⟩)
    (fun hsk => hKskip hsk s hs)
    (fun hsk m hro => by
      have hcall := (hcalled_of hsk m hro).1
      refine (hcallee hsk s hs m hro (FrameInvS.callArgs hlen hF hcall.2.2.2 hcall.2.2.1)).weaken
        (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) fun _ _ h => h)
    (fun _ h => ⟨h.1.1, h.1.2, fun hsp hown => .inl (h.2 hsp hown)⟩)
    (fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
    (fun hsk en st hro hk _ _ hq => ⟨hk.1.2, FrameInvS.of_retArgs hrec hlen hF
      (hcalled_of hsk en hro).1.2.2.2 hq.1, hq.2⟩)
    (fun en hro m hb => hcont s hs en hro m hb)

/-! ## The callee's registers and the caller's own states -/

/-- A state that keeps `x19`–`x29` (it changes at most `x16`, `x17` and `x30`) has `s`'s saved
registers. -/
theorem savedRegs_of_keeps {s s' : MachineData} (hk : Keeps [.X16, .X17, .X30] s s') :
    AAPCS64.SavedRegs s s' :=
  ⟨hk.xreg (r := .X19) (by simp), hk.xreg (r := .X20) (by simp), hk.xreg (r := .X21) (by simp),
    hk.xreg (r := .X22) (by simp), hk.xreg (r := .X23) (by simp), hk.xreg (r := .X24) (by simp),
    hk.xreg (r := .X25) (by simp), hk.xreg (r := .X26) (by simp), hk.xreg (r := .X27) (by simp),
    hk.xreg (r := .X28) (by simp), hk.xreg (r := .X29) (by simp)⟩

theorem savedRegs_trans {a b c : MachineData} (h₁ : AAPCS64.SavedRegs a b)
    (h₂ : AAPCS64.SavedRegs b c) : AAPCS64.SavedRegs a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h₁
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := h₂
  exact ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6,
    g7.trans h7, g8.trans h8, g9.trans h9, g10.trans h10, g11.trans h11⟩

theorem savedRegs_symm {a b : MachineData} (h : AAPCS64.SavedRegs a b) : AAPCS64.SavedRegs b a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm,
    h10.symm, h11.symm⟩

/-- **`OwnState` does not see the call sequence's scratch registers**: a nested activation's
boundary (`NestedAt`) reads only `x19`–`x29` of the call-site state (its `x30` and its signing
are the nested state's), so the own states for a call from a state `d` that differs from `s`
only in `x16`, `x17` and `x30` (the `blr`'s, where `x16 = a`) are own states for the call
from `s`. -/
theorem OwnState.of_keeps [PACFunction] {InFn InCie : Int64 → Prop} {Signed : Int64 → Bool}
    {s d : MachineData} {ret : Int64} {u : MachineState} (hk : Keeps [.X16, .X17, .X30] s d)
    (h : OwnState InFn InCie Signed d ret u) : OwnState InFn InCie Signed s ret u :=
  ⟨h.1, fun ⟨hc, h30, hsr⟩ =>
    h.2 ⟨hc, h30, savedRegs_trans (savedRegs_symm (savedRegs_of_keeps hk)) hsr⟩⟩

/-! ## Entering the callee at the call instruction -/

/-- **A callee's contract gives its run at every routed entry** (`CallRuleP`'s callee premise): a
taken call's routed entry is a `Called` one, with `Reach`. -/
theorem CalleeContractP.routed [PACFunction] {Rs : SymbolResolver} {X : Executable} {a ret : Int64}
    {B : BitVec 64} {e : Nat}
    {args : List UInt8} {Rc Rc' : Mem 64 → Prop} {Stop Keep Own : MachineState → Prop}
    {Reach : MachineData → MachineData → Prop} {Pre : MachineData → Prop}
    {Mres : MachineData → MachineData → Prop}
    (h : CalleeContractP Rs X a ret B e args Rc Rc' Stop Keep Own Reach Pre Mres) {s : MachineData}
    (hs : Pre s) {skipped : Prop} (hsk : ¬skipped) {Stop' Seq : MachineState → Prop} {n : Nat}
    {seqEnd x en : MachineState}
    (hro : CallRouted Rs X Stop' Seq n seqEnd (CallEntry skipped a ret Reach s) x en) :
    CalleeAt Rs X ret B e args Rc Rc' Stop Keep Own Mres en := by
  obtain ⟨_, _, _, _, _, _, _, hE⟩ := hro
  obtain ⟨hc, hr⟩ := hE.2 hsk
  obtain ⟨md, pc⟩ := en
  obtain rfl : pc = a := hc.1
  exact h s hs md hc hr

/-- **The callee's guarantee at a call**, from its `CalleeContractP` at a call-site state `s` in
`Pre` whose entries are in `AAPCS64.Call` with the arguments at `sp` (`FrameInvS.callArgs`, for
a frame): the callee's
run, to its first return or `Stop`, with the entry's saved registers at the return. -/
theorem CalleeContractP.atCall [PACFunction] {Rs : SymbolResolver} {X : Executable} {a ret : Int64}
    {B : BitVec 64} {e : Nat}
    {args : List UInt8} {Rc Rc' : Mem 64 → Prop} {Stop Keep Own : MachineState → Prop}
    {Reach : MachineData → MachineData → Prop} {Pre : MachineData → Prop}
    {Mres : MachineData → MachineData → Prop}
    (h : CalleeContractP Rs X a ret B e args Rc Rc' Stop Keep Own Reach Pre Mres) {s : MachineData}
    (hs : Pre s)
    (hargs : ∀ t', Called a ret s ⟨t', a⟩ → Reach s t' →
      AAPCS64.Call e (Eq (args.At t'.regs.SP.toBitVec) ⋆ Rc) ret t') :
    ∀ t', Called a ret s ⟨t', a⟩ → Reach s t' →
      Guarantee machine Rs X (fun st => Returned ret B st ∨ Stop st)
        (fun u => Keep u ∧ StaysOut Own ret B u ∧ SpAligned u.data)
        (fun u => Returned ret B u ∧ AAPCS64.SavedRegs t' u.data) ⟨t', a⟩ :=
  fun t' hc hr => (h s hs t' hc hr (hargs t' hc hr)).weaken (fun _ h => h)
    (fun _ _ h => ⟨h.1, h.2.2.1.2.1⟩)

/-- **A routed entry is the routing's first entry after the call sequence** (`EntryFrom`). -/
theorem CallRouted.entryFrom [PACFunction] {Rs : SymbolResolver} {X : Executable}
    {Stop Seq Entry : MachineState → Prop} {n : Nat}
    {seqEnd x en : MachineState} (h : CallRouted Rs X Stop Seq n seqEnd Entry x en) :
    EntryFrom Rs X Stop Entry seqEnd en :=
  let ⟨_, trV, _, _, _, hV, hs, he⟩ := h
  ⟨trV, hV, hs, he⟩

/-- **A one-step call sequence's first entry after it is a routed entry**: from a `Seq` state
`x`, not a stop, whose step is exactly to `seqEnd` (a direct call's `bl`: `callSeq_chain`). -/
theorem CallRouted.of_step [PACFunction] {Rs : SymbolResolver} {X : Executable}
    {Stop Seq Entry : MachineState → Prop}
    {seqEnd x en : MachineState} (hx : ¬Stop x) (hseq : Seq x)
    (hstep : @step1 _ Rs X x (· = seqEnd)) (h : EntryFrom Rs X Stop Entry seqEnd en) :
    CallRouted Rs X Stop Seq 1 seqEnd Entry x en := by
  obtain ⟨tr, hr, hsrc, he⟩ := h
  obtain ⟨ls, st, hres, hst⟩ :=
    ResolvesTo.exists_of_all ((EffectMachine.step_eq (M := machine) Rs X x _).mp hstep)
  rw [hst] at hres
  exact ⟨[(x, ls)], tr, rfl, VerifiedAsm.Reach.refl.step hx hres, by simp [hseq], hr, hsrc, he⟩

/-- `EntryFrom` depends only on the entry predicate's extension. -/
theorem EntryFrom.congr [PACFunction] {Rs : SymbolResolver} {X : Executable}
    {Stop E E' : MachineState → Prop} {x en : MachineState}
    (hE : ∀ st, E st ↔ E' st) (h : EntryFrom Rs X Stop E x en) : EntryFrom Rs X Stop E' x en :=
  let ⟨tr, hr, hs, he⟩ := h
  ⟨tr, hr, fun p hp h' => hs p hp ((hE _).2 h'), (hE _).1 he⟩

/-- **A veneer, then the callee, to the first return**: from the state `d₀` a call leaves (its
`x30` the continuation `ret`, otherwise `s`'s but for `x16` and `x17`), the veneer from `T` to
`a`, avoiding the callee's boundary `Halt` and the states outside `Keep` or at `B` in `Own`, then
from its first arrival at a callee entry (`EntryFrom`, the arrivals the veneer actually
produces; every arrival at `a` is one, `hcalled`) the callee's guarantee (`hG`) narrowed to the
return (`Guarantee.narrowStop`): every raw run keeps `Cells`, stays out of `Own'` and is aligned,
and stops first at the return with the saved registers of `d₀`. -/
theorem guarantee_of_veneer [PACFunction] {Rs : SymbolResolver} {X : Executable} {T a ret : Int64}
    {B : BitVec 64} {cfg : FrameConfig}
    {s d₀ : MachineData} {Stop Keep Own Own' : MachineState → Prop} {Cells : MachineData → Prop}
    {Pv : MachineData → Prop}
    (hV : AlignedVeneerAvoiding Rs X T a (fun st => (Returned ret B st ∨ Stop st) ∨ ¬Keep st ∨
      (st.data.regs.SP.toBitVec = B ∧ Own st)) Pv)
    (hP : Pv d₀) (ha : SpAligned d₀) (hd₀ : Keeps [.X16, .X17, .X30] s d₀)
    (hcalled : ∀ st : MachineState, st.pc = a → Keeps [.X16, .X17] d₀ st.data → Called a ret s st)
    (hG : ∀ t', EntryFrom Rs X Stop (Called a ret s) ⟨d₀, T⟩ ⟨t', a⟩ →
      Guarantee machine Rs X (fun st => Returned ret B st ∨ Stop st)
        (fun u => Keep u ∧ StaysOut Own ret B u ∧ SpAligned u.data)
        (fun u => Returned ret B u ∧ AAPCS64.SavedRegs t' u.data ∧ KeysKept cfg t' u.data)
        ⟨t', a⟩)
    (hKeep : ∀ u, Keep u → Cells u.data) (hOwn : ∀ u, Own' u → Own u) :
    Guarantee machine Rs X (Returned ret B)
      (fun u => Cells u.data ∧ StaysOut Own' ret B u ∧ SpAligned u.data)
      (fun u => Returned ret B u ∧ SpAligned u.data ∧ AAPCS64.SavedRegs d₀ u.data ∧
        KeysKept cfg d₀ u.data) ⟨d₀, T⟩ := by
  let Halt : MachineState → Prop := fun st => Returned ret B st ∨ Stop st
  let Fin : MachineState → Prop := fun st => Called a ret s st ∧ SpAligned st.data
  -- The veneer's derivation, cut at its first arrival at a callee entry; the arrival's invariant
  -- is the callee's, from the arrival the trace recovers.
  have hA0 := AlignedVeneerAvoiding.always
    (I := fun st => (Keep st ∧ StaysOut Own ret B st) ∨ Fin st) (Halt := Halt)
    (hV.mono fun st h => h.elim (fun h => .inl h) fun h => .inr (by
      by_cases hk : Keep st
      · refine .inr (Classical.byContradiction fun hn => h (.inl ⟨hk, fun hsp hown => ?_⟩))
        exact absurd ⟨hsp, hown⟩ hn
      · exact .inl hk)) hP ha
    fun st hpc hk hsa => .inr ⟨hcalled st hpc hk, hsa⟩
  have hA := Always.cutFin (Always.withAligned (Always.mono (fun _ h => h) (fun _ _ _ h => h)
    (post' := Fin) (fun st _ hF => ⟨hcalled st hF.1 hF.2.1, hF.2.2⟩) hA0) fun _ _ h => h.2)
  have hmain := Guarantee.always_then_reach (M := machine) (e := X) (stop := Returned ret B)
    (G := fun st => ¬Halt st ∧ ¬Fin st)
    (fun _ _ h => ⟨fun hr => h.2.1 (.inl hr), h.2.2.2.2⟩) (fun _ _ h => ⟨h.2.1, h.1⟩) hA
    (J := fun _ u => Keep u ∧ StaysOut Own ret B u ∧ SpAligned u.data)
    (Q := fun m u => Returned ret B u ∧ AAPCS64.SavedRegs m.data u.data ∧
      KeysKept cfg m.data u.data)
    fun tr m hr hsrc _ hFm => by
      obtain ⟨md, pc⟩ := m
      have hpc : pc = a := hFm.1.1
      subst pc
      have he : EntryFrom Rs X Stop (Called a ret s) ⟨d₀, T⟩ ⟨md, a⟩ :=
        ⟨tr, hr.restop fun p hp hs => (hsrc p hp).2.1 (.inr hs),
          fun p hp hc => (hsrc p hp).2.2 ⟨hc, (hsrc p hp).1.1⟩, hFm.1⟩
      exact ((hG md he).narrowStop fun _ _ h => h.1).weaken (fun _ h => h.1) fun _ _ h => h
  refine hmain.weaken (fun u h => ?_) fun u hu h => ?_
  · rcases h with ⟨⟨hsa, hI⟩, hnF⟩ | ⟨_, -, -, hk, hso, hsa⟩
    · rcases hI with ⟨hk, hso⟩ | hF
      · exact ⟨hKeep u hk, fun hsp ho => hso hsp (hOwn u ho), hsa⟩
      · exact absurd hF hnF
    · exact ⟨hKeep u hk, fun hsp ho => hso hsp (hOwn u ho), hsa⟩
  · obtain ⟨m, -, ⟨hcm, -⟩, hr, hsr, hkk⟩ := h
    have hsa : SpAligned u.data := by
      rcases hu with ⟨⟨hsa, -⟩, -⟩ | ⟨_, -, -, -, -, hsa⟩ <;> exact hsa
    exact ⟨hr, hsa, savedRegs_trans (savedRegs_trans (savedRegs_symm (savedRegs_of_keeps hd₀))
      (savedRegs_of_keeps hcm.2.2.2)) hsr, fun hp =>
      (hkk hp).trans (hcm.2.2.2.pauth.trans hd₀.pauth.symm)⟩

/-- **`EntersValidCalleeP` at a direct call's `bl`**, at index `k` of `W`, by `off`, from a
call-site state `s` at the caller's `sp` `B`: the `bl` goes to the veneer at `P + off`, a valid
entry (`hVE`), with `x30` the continuation `ret`, the next address; from there
`guarantee_of_veneer`, with the callee's guarantee (`hG`) asked only at the veneer's first
arrival at a callee entry (`EntryFrom`; a routed premise meets it: `CallRouted.of_step`). The veneer's start is not `ret`: a veneer that started there would be at
the return before reaching `a`, which it avoids. `hOwn` relates the body's own states for the
call to the rule's (for a function, both are `OwnState` from `s`). -/
theorem EntersValidCalleeP.of_bl [PACFunction] (R : SymbolResolver) {W : Code} [WellFormedLayout W]
    {k : Nat}
    {off : Int64} (hk : W[k]? = some (.instr ⟨.W64, .BL (.int64 off)⟩)) {s : MachineData}
    {cfg : FrameConfig} {B : BitVec 64} (ha : SpAligned s) (hsp : s.regs.SP.toBitVec = B)
    {ValidEntry : Int64 → Prop} {Cells : MachineData → Prop}
    {OwnF : Int64 → MachineState → Prop} {Stop Keep Own : MachineState → Prop} {a : Int64}
    {Pv : MachineData → Prop}
    (hVE : ValidEntry (W.toExecutable.addrOf k + off))
    (halign : a.toBitVec.toNat % 4 = 0) (hne : a ≠ W.toExecutable.addrOf (k + 1))
    (hV : AlignedVeneerAvoiding R W.toExecutable
      (W.toExecutable.addrOf k + off) a
      (fun st => (Returned (W.toExecutable.addrOf (k + 1)) B st ∨ Stop st) ∨ ¬Keep st ∨
        (st.data.regs.SP.toBitVec = B ∧ Own st)) Pv)
    (hP : Pv { s with regs := s.regs.setXReg .X30 (W.toExecutable.addrOf (k + 1)).toUInt64 })
    (hG : ∀ t', EntryFrom R W.toExecutable Stop
        (Called a (W.toExecutable.addrOf (k + 1)) s)
        ⟨{ s with regs := s.regs.setXReg .X30 (W.toExecutable.addrOf (k + 1)).toUInt64 },
          W.toExecutable.addrOf k + off⟩ ⟨t', a⟩ →
      Guarantee machine R W.toExecutable
        (fun st => Returned (W.toExecutable.addrOf (k + 1)) B st ∨ Stop st)
        (fun u => Keep u ∧ StaysOut Own (W.toExecutable.addrOf (k + 1)) B u ∧ SpAligned u.data)
        (fun u => Returned (W.toExecutable.addrOf (k + 1)) B u ∧ AAPCS64.SavedRegs t' u.data ∧
          KeysKept cfg t' u.data)
        ⟨t', a⟩)
    (hKeep : ∀ u, Keep u → Cells u.data)
    (hOwn : ∀ u, OwnF (W.toExecutable.addrOf (k + 1)) u → Own u) :
    EntersValidCalleeP R W.toExecutable cfg B ValidEntry Cells OwnF
      ⟨s, W.toExecutable.addrOf k⟩ := by
  refine ⟨ha, ?_⟩
  rw [Step.step1_at R hk]
  simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setRegOrZr,
    RegOrZr.X30, setRegOrZr_low_reg, Kraken.Effects.All, ConstExpr.evalBranchTarget, Step.range,
    ofInt_int64_toInt]
  have ha' : SpAligned
      { s with regs := s.regs.setXReg .X30 (W.toExecutable.addrOf (k + 1)).toBitVec } := by
    simpa [SpAligned, SP_setXReg] using ha
  refine ⟨hVE, fun heq => ?_, ?_⟩
  · -- A veneer from the continuation would be at the return first.
    have hV' := hV _ hP ha'
    have heq' : W.toExecutable.addrOf k + off = W.toExecutable.addrOf (k + 1) := by
      rw [heq, BitVec.setWidth_eq]
      rfl
    rw [heq'] at hV'
    cases hV' with
    | done _ h => exact hne h.1.symm
    | step _ _ h _ =>
      refine h.1 (.inl (.inl ⟨rfl, ?_⟩))
      show (s.regs.setXReg .X30 _).SP.toBitVec = B
      rw [SP_setXReg]
      exact hsp
  · refine guarantee_of_veneer hV hP ha' (Keeps.setXReg [.X16, .X17, .X30] s (r := .X30) (by simp) _)
      (fun st hpc hk' => ⟨hpc, halign, ?_, (Keeps.setXReg [.X16, .X17, .X30] s (r := .X30)
        (by simp) _).trans (hk'.mono (by simp))⟩) hG hKeep hOwn
    rw [hk'.xreg (r := .X30) (by simp)]
    simp only [getXReg_setXReg_self]
    rfl

/-- **`EntersValidCalleeP` at a GOT call's `blr x16`**, at index `k` of `W`, from the call
sequence's state there (`x16 = a`, the slot's contents, nothing else changed from the call-site
state `s`): the `blr` goes to `a`, a valid entry (`hVE`), with `x30` the continuation `ret`,
the next address; from there the callee's guarantee (`hG`, at the one entry the `blr` reaches:
`x16 = a`, `x30 = ret`, the rest as at `s`) narrowed to the return (`Guarantee.narrowStop`). The
body's own states for the call are taken from the `blr`'s state, not `s`: `hOwn` relates them to
the rule's, and `OwnState.of_keeps` discharges it for `OwnState`, which does not read `x16`. -/
theorem EntersValidCalleeP.of_blr [PACFunction] (R : SymbolResolver) {W : Code} [WellFormedLayout W]
    {k : Nat}
    (hk : W[k]? = some (.instr ⟨.W64, .BLR (.low (.reg .X16) .W64)⟩)) {s : MachineData}
    {cfg : FrameConfig} {B : BitVec 64} {a : Int64} (ha : SpAligned s)
    {ValidEntry : Int64 → Prop} {Cells : MachineData → Prop}
    {OwnF : Int64 → MachineState → Prop} {Stop Keep Own : MachineState → Prop}
    (hVE : ValidEntry a) (hne : a ≠ W.toExecutable.addrOf (k + 1))
    (hG : Guarantee machine R W.toExecutable
        (fun st => Returned (W.toExecutable.addrOf (k + 1)) B st ∨ Stop st)
        (fun u => Keep u ∧ StaysOut Own (W.toExecutable.addrOf (k + 1)) B u ∧ SpAligned u.data)
        (fun u => Returned (W.toExecutable.addrOf (k + 1)) B u ∧ AAPCS64.SavedRegs
          { s with regs := ((s.regs.setXReg .X16 a.toBitVec).setXReg .X30
            (W.toExecutable.addrOf (k + 1)).toBitVec) } u.data ∧ KeysKept cfg s u.data)
        ⟨{ s with regs := ((s.regs.setXReg .X16 a.toBitVec).setXReg .X30
          (W.toExecutable.addrOf (k + 1)).toBitVec) }, a⟩)
    (hKeep : ∀ u, Keep u → Cells u.data)
    (hOwn : ∀ u, OwnF (W.toExecutable.addrOf (k + 1)) u → Own u) :
    EntersValidCalleeP R W.toExecutable cfg B ValidEntry Cells OwnF
      ⟨{ s with regs := s.regs.setXReg .X16 a.toBitVec }, W.toExecutable.addrOf k⟩ := by
  have ha1 : SpAligned { s with regs := s.regs.setXReg .X16 a.toBitVec } := by
    simpa [SpAligned, SP_setXReg] using ha
  refine ⟨ha1, ?_⟩
  rw [Step.step1_at R hk]
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    MachineData.setRegOrZr, RegOrZr.X30, setRegOrZr_low_reg, getRegOrZr_low_reg,
    getXReg_setXReg_self, Step.range, RegWidth.bits, BitVec.setWidth_eq, ofInt_signed,
    ofInt_int64_toInt]
  simp only [Int64.ofBitVec_toBitVec]
  refine ⟨hVE, fun h => hne (h.trans rfl), ?_⟩
  refine (hG.narrowStop fun _ _ h => h.1).weaken
    (fun u h => ⟨hKeep u h.1.1, fun hsp ho => h.1.2.1 hsp (hOwn u ho), h.1.2.2⟩)
    fun _ h hp => ⟨hp.1, h.1.2.2, hp.2⟩

/-! ## The body's invariant over a call -/

/-- **`BodyInvP` at the routing's states**, the trace-level `bodyInv_of_staysOut` for the call's
first phase: at a state of `CallSegInv` that is not a `Halt` state (`CallRuleP`'s conclusion),
every own state at `B` is one of the call sequence's own, where the body's prover knows
`BodyInvP` (`hQ`), given that every state at the body-row code is own (`hIn`:
`ownState_of_bodyCode`, for a function). -/
theorem bodyInvP_of_callSeg [PACFunction] {Rs : SymbolResolver} {cfg : FrameConfig} {ra : Int64}
    {t : MachineData} {X : Executable}
    {InBody ValidEntry : Int64 → Prop} {OwnF : MachineData → Int64 → MachineState → Prop}
    {Targets : Int64 → Int64 → Prop} {K Own Halt : MachineState → Prop} {cm : CodeModel}
    {nullable : Bool} {P a slot ret : Int64} {s : MachineData} {u : MachineState}
    (hIn : ∀ u, InBody u.pc → Own u)
    (hRet : ∀ u, Returned ret ((geometry cfg).bodySp t.regs.SP.toBitVec) u → Halt u)
    (hQ : ∀ u, CallSeqState cm nullable P a slot s u →
      BodyInvP cfg ra t Rs X InBody OwnF ValidEntry Targets u)
    (h : CallSegInv cfg ra t K Own cm nullable P a slot ret
      ((geometry cfg).bodySp t.regs.SP.toBitVec) s u ∧ ¬Halt u) :
    BodyInvP cfg ra t Rs X InBody OwnF ValidEntry Targets u := fun hin hsp => by
  rcases h.1.2.2.2 hsp (hIn u hin) with hr | hcs
  · exact absurd (hRet u hr) h.2
  · exact hQ u hcs hin hsp

/-- **`BodyInvP` at the callee's states**: none is at the body-row code at `B` before the
return, so `BodyInvP` holds there vacuously. -/
theorem bodyInvP_of_calleeSeg [PACFunction] {Rs : SymbolResolver} {cfg : FrameConfig} {ra : Int64}
    {t : MachineData} {X : Executable}
    {InBody ValidEntry : Int64 → Prop} {OwnF : MachineData → Int64 → MachineState → Prop}
    {Targets : Int64 → Int64 → Prop} {K Own Halt : MachineState → Prop} {ret : Int64}
    {u : MachineState} (hIn : ∀ u, InBody u.pc → Own u)
    (hRet : ∀ u, Returned ret ((geometry cfg).bodySp t.regs.SP.toBitVec) u → Halt u)
    (h : CalleeSegInv cfg ra t K Own ret ((geometry cfg).bodySp t.regs.SP.toBitVec) u ∧ ¬Halt u) :
    BodyInvP cfg ra t Rs X InBody OwnF ValidEntry Targets u := fun hin hsp =>
  absurd (hRet u (h.1.2.2.2 hsp (hIn u hin))) h.2

end AArch64Asm.Frame
