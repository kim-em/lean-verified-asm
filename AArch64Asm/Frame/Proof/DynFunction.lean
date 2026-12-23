/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.DynFunction
public import AArch64Asm.Frame.Proof.DynCall
public import AArch64Asm.Frame.Proof.FunctionP
public import AArch64Asm.Frame.Proof.DynStates

/-!
# The contracts of a function with a dynamic frame, proved

Milestone 21, step 21.5b: `function_correct_dyn : ∀ c parts, FunctionContractD c parts` and
`functionP_correct_dyn : ∀ c parts, FunctionContractPD c parts` (`AArch64Asm.Frame.DynFunction`),
for every checked dynamic configuration and every body, with the epilogue's contract from
`FrameInvD` (`leave_dyn_spec`) and the traps of the body as terminal outcomes.

The run is the static one's (`function_correct`, `functionPK_correct`), with the same prologue:
* **the prologue** (`enter_correct`, `enterAt`), to the body's start in `FrameInv`;
* **the body**, the body premise, to its first exit (`atExitD`: an epilogue's entry with
  `x29 = F`) in `FrameInvD`, or to a trap of the body, where the run ends;
* **the epilogue** at that exit, from `FrameInvD` (`leave_dyn_spec`, from `atExit_dyn`: every
  epilogue of a dynamic frame begins `add sp, x29, #0`), and its `ret`.

**The traps are terminal.** At a trap the instruction is a `brk` (`DynTrapAt.brk`): its effect is
a rejection (`trapped_rejects`), so no step follows (`Step.brk_stuck`). In the raw-run
guarantee, a phase's state before its stop is never a rejection (`Safe.no_reject`), so the
prologue's and the epilogue's states are not traps, whatever their addresses.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open VerifiedAsm
open AArch64Asm.Link

@[expose] public section

namespace AArch64Asm.Frame

/-! ## The epilogue from `FrameInvD` -/

/-- **The epilogue of a dynamic frame** (`leave_dyn_spec`): `LeaveContract` from `FrameInvD`,
whatever its locals, outgoing area and ghost: the epilogue runs to its end in `AfterLeave` with
the rest `R`, aligned, only its clobbers changed and memory unchanged (`atExit_dyn`). -/
theorem leave_dyn_spec [PACFunction] (c : CheckedFrameConfig) [WellFormedLayout (leave c).prog]
    (e : Nat) (L Out R : Mem 64 → Prop) (ra : Int64) (gh : DynGhost) (t : MachineData) :
    Kraken.FragmentSpec (alignedStep SymbolResolver.empty) (leave c).prog
      (FrameInvD c.cfg e L Out R ra gh t)
      (fun s s' => AfterLeave c.cfg e R ra t s' ∧ SpAligned s' ∧
        (leave c).clobbers.Agree s s' ∧ memory s' = memory s) :=
  fragmentSpec_of_run fun _ hs =>
    atExit_dyn hs (CodeAt.refl _) fun _ hA hal hag hm => .done _ ⟨rfl, hA, hal, hag, hm⟩

/-- `Frame.leave` from `FrameInvD` (`leave_dyn_spec`), over the aligned machine, for every
locals, outgoing area and ghost: `leaveVerified` with a dynamic frame's precondition. -/
def leaveDynVerified [PACFunction] (c : CheckedFrameConfig) :
    VerifiedAsm.Verified (alignedMachine SymbolResolver.empty) FrameGhost where
  toFragment := leave c
  pre _ g s := ∃ L Out gh, FrameInvD c.cfg g.e L Out g.R g.ra gh g.entry s
  post _ g s s' := AfterLeave c.cfg g.e g.R g.ra g.entry s' ∧ SpAligned s' ∧ memory s' = memory s
  closed := leave_closed c
  spec l g := fun s ⟨L, Out, gh, hs⟩ => by
    letI := l
    exact eventually_weaken _ _ _ _ (fun _ ⟨hpc, ha, hsp, hag, hm⟩ => ⟨hpc, ⟨ha, hsp, hm⟩, hag⟩)
      (leave_dyn_spec c g.e L Out g.R g.ra gh g.entry s hs)

/-- **The epilogue of a dynamic frame over the raw machine** (without `ret`): `leaveDynVerified`,
with `sp` aligned in every state. -/
def leaveDynProgressing [PACFunction] (c : CheckedFrameConfig) : Progressing machine FrameGhost :=
  ofAligned (leaveDynVerified c) (resolverFree_of_resolverFreeB (leave_resolverFree c))
    fun _ _ _ _ h => h.2.1

/-! ## The traps -/

/-- **A trap is a `brk` of the body**: `DynTrapFrom c k parts i` is a `brk` at index `i − k` of
`bodyProg c parts`. -/
theorem DynTrapFrom.brk (c : CheckedFrameConfig) :
    ∀ {k : Nat} {parts : List FnPart} {i : Nat}, DynTrapFrom c k parts i →
      k ≤ i ∧ (bodyProg c parts)[i - k]? = some trapInstr
  | _, [], _, h => h.elim
  | k, p :: ps, i, h => by
    have step : ∀ f : Code, bodyProg c (p :: ps) = f ++ bodyProg c ps →
        DynTrapFrom c (k + f.length) ps i →
        k ≤ i ∧ (bodyProg c (p :: ps))[i - k]? = some trapInstr := fun f hf h => by
      obtain ⟨hle, hb⟩ := DynTrapFrom.brk c h
      refine ⟨by omega, ?_⟩
      rw [hf, List.getElem?_append_right (by omega)]
      rw [show i - k - f.length = i - (k + f.length) by omega]
      exact hb
    have here : ∀ f : Code, bodyProg c (p :: ps) = f ++ bodyProg c ps → k ≤ i →
        f[i - k]? = some trapInstr →
        k ≤ i ∧ (bodyProg c (p :: ps))[i - k]? = some trapInstr := fun f hf hle hb => by
      refine ⟨hle, ?_⟩
      have hlt : i - k < f.length := (List.getElem?_eq_some_iff.mp hb).1
      rw [hf, List.getElem?_append_left hlt]
      exact hb
    cases p with
    | code f | dispatch f _ | mark _ f => exact step f.prog rfl h
    | earlyReturn => exact step _ rfl h
    | dynAlloc _ _ _ _ f | alloca _ _ _ _ f | release _ _ f =>
      rcases h with ⟨hle, hb⟩ | h
      · exact here f.prog rfl hle hb
      · exact step f.prog rfl h

/-- **The traps after a prefix of the body**: a trap of the parts after `pre` is one of the
whole body's, shifted by `pre`'s code. -/
theorem DynTrapFrom.append (c : CheckedFrameConfig) : ∀ {k : Nat} (pre : List FnPart)
    {ps : List FnPart} {i : Nat}, DynTrapFrom c (k + (bodyProg c pre).length) ps i →
      DynTrapFrom c k (pre ++ ps) i
  | k, [], _, _, h => by simpa [bodyProg] using h
  | k, p :: pre, ps, i, h => by
    have ih : ∀ f : Code, bodyProg c (p :: pre) = f ++ bodyProg c pre →
        DynTrapFrom c (k + f.length) (pre ++ ps) i := fun f hf =>
      DynTrapFrom.append c pre (by rw [hf, List.length_append, ← Nat.add_assoc] at h; exact h)
    cases p with
    | code f | dispatch f _ | mark _ f => exact ih f.prog rfl
    | earlyReturn => exact ih _ rfl
    | dynAlloc _ _ _ _ f | alloca _ _ _ _ f | release _ _ f => exact .inr (ih f.prog rfl)

/-- **An allocation's trap is a trap of the body** (`dynAlloc_trap`, lifted): the `brk` of a
`dynAlloc` part after the parts `pre` is at `|bodyProg pre| + dynTrapIdx size outPad`. So the run
`dynAlloc_trap` gives, from the part's start in the function's unit, ends at a trap of the body,
the terminal outcome of `FunctionContractD` and `FunctionContractPD`. -/
theorem DynTrapAt.of_dynAlloc {c : CheckedFrameConfig} {pre post : List FnPart} {size : DynSize}
    {dst : XReg} {lbl : String} {la : Nat} {f : Fragment}
    (hf : AArch64Asm.Frame.dynAlloc c.cfg size dst lbl la = .ok f) :
    DynTrapAt c (pre ++ .dynAlloc size dst lbl la f :: post)
      ((bodyProg c pre).length + dynTrapIdx size c.cfg.outPad) := by
  refine DynTrapFrom.append c pre (.inl ⟨by omega, ?_⟩)
  rw [Nat.zero_add, Nat.add_sub_cancel_left, (dynAlloc_ok hf).1]
  have := dynTrap_brk (p := dynAllocProg size (max 4 la) c.cfg.outPad lbl ++
    dynResult c.cfg.outPad dst) (k := 0) (CodeAt.left (CodeAt.refl _))
  rwa [Nat.zero_add] at this

/-- **An `alloca`'s trap is a trap of the body**: `DynTrapAt.of_dynAlloc`. -/
theorem DynTrapAt.of_alloca {c : CheckedFrameConfig} {pre post : List FnPart} {size : DynSize}
    {dst : XReg} {lbl : String} {la : Nat} {f : Fragment}
    (hf : AArch64Asm.Frame.alloca c.cfg size dst lbl la = .ok f) :
    DynTrapAt c (pre ++ .alloca size dst lbl la f :: post)
      ((bodyProg c pre).length + dynTrapIdx size c.cfg.outPad) := by
  refine DynTrapFrom.append c pre (.inl ⟨by omega, ?_⟩)
  rw [Nat.zero_add, Nat.add_sub_cancel_left, (dynAlloc_ok (alloca_ok hf).2).1]
  have := dynTrap_brk (p := dynAllocProg size (max 4 la) c.cfg.outPad lbl ++
    dynResult c.cfg.outPad dst) (k := 0) (CodeAt.left (CodeAt.refl _))
  rwa [Nat.zero_add] at this

/-- **A release's trap is a trap of the body** (`release_trap`, lifted): the `brk` of a
`release` part after the parts `pre` is at `|bodyProg pre| + relTrapIdx (markFromFp i)`. -/
theorem DynTrapAt.of_release {c : CheckedFrameConfig} {pre post : List FnPart} {i : Nat}
    {lbl : String} {f : Fragment} (hf : AArch64Asm.Frame.release c.cfg i lbl = .ok f) :
    DynTrapAt c (pre ++ .release i lbl f :: post)
      ((bodyProg c pre).length + relTrapIdx ((geometry c.cfg).markFromFp i)) := by
  refine DynTrapFrom.append c pre (.inl ⟨by omega, ?_⟩)
  rw [Nat.zero_add, Nat.add_sub_cancel_left, (release_ok hf).1]
  have := relTrap_brk (p := releaseProg ((geometry c.cfg).markFromFp i) lbl) (k := 0)
    (CodeAt.refl _)
  rwa [Nat.zero_add] at this

/-- **A `brk` is unchanged by linking**: only a `bl sym` may be linked to another directive. -/
theorem LinkedAs.trap : ∀ {p q : Code} {i : Nat}, LinkedAs p q → p[i]? = some trapInstr →
    q[i]? = some trapInstr
  | [], [], _, _, h => by simp at h
  | d :: _, d' :: _, 0, ⟨hd, _⟩, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢
    subst h
    rcases hd with hd | ⟨sym, off, hbl, -⟩
    · exact hd
    · simp [trapInstr, Emit.ins, Link.Seq.bl] at hbl
  | _ :: _, _ :: _, i + 1, ⟨_, h⟩, hi => by
    simp only [List.getElem?_cons_succ] at hi ⊢
    exact LinkedAs.trap h hi

/-- **A trap of the function, linked**: at a trap `i` of the body, the linked function holds the
`brk` at index `before.length + headLen c + i` of its unit (linking changes only calls). -/
theorem DynTrapAt.brk_at {c : CheckedFrameConfig} {parts : List FnPart} {name : String}
    {before fl after : Code} (hlink : LinkedAs (fnProg c name parts) fl) {i : Nat}
    (hi : DynTrapAt c parts i) :
    (before ++ (fl ++ after))[before.length + headLen c + i]? = some trapInstr := by
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  obtain ⟨-, hbi⟩ := DynTrapFrom.brk c hi
  rw [Nat.sub_zero] at hbi
  have hlt : i < (bodyProg c parts).length := (List.getElem?_eq_some_iff.mp hbi).1
  have hlen : (enter c (probeLabel name)).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length _ _
  have hbfl : bfl[i]? = some trapInstr := LinkedAs.trap hb hbi
  have hW : before ++ ((sign c).prog ++ ((enter c (probeLabel name)).prog ++
        (bfl ++ (epilogue c).prog)) ++ after) =
      (before ++ (sign c).prog ++ (enter c (probeLabel name)).prog) ++
        (bfl ++ ((epilogue c).prog ++ after)) := by
    simp
  have hbl : i < bfl.length := by rw [← LinkedAs.length_eq hb]; exact hlt
  rw [hW, show before.length + headLen c + i =
      (before ++ (sign c).prog ++ (enter c (probeLabel name)).prog).length + i by
        simp [hlen, headLen, Nat.add_assoc],
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hbl]
  exact hbfl

/-! ## `FunctionContractD` -/

/-- **A function with a dynamic frame meets its contract** (`FunctionContractD`, stated in
`AArch64Asm.Frame.DynFunction`), for every checked configuration and every body: the signing
(`Pac.sign_run`), the prologue (`enter_correct`) for the link-register value, the body premise to
an exit in `FrameInvD` or a trap, and at an exit the epilogue from `FrameInvD` (`leave_dyn_spec`)
and its return (`Pac.ret_run`). As in `function_correct`, the
premises on `Frame.function`, `ValidEntry` and the body invariant are not read. -/
theorem function_correct_dyn [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) :
    FunctionContractD c parts := by
  intro before fl after _ Rs e R R' ra Q Tr d t name ValidEntry W X lr base isExit atExit trapped
    trappedTr inBody own targets I _hdyn _hsp _hok hlink _hvalid hd hQ hroom hready hbody hcall
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  -- The signing, at `before.length`.
  have hsc : CodeAt W before.length (signProg c.cfg.pacRet) := by
    show CodeAt (before ++ (((sign c).prog ++ _) ++ after)) _ _
    rw [List.append_assoc]
    exact CodeAt.mid before (sign c).prog _
  refine Pac.sign_run hsc hcall.1 hcall.2.1 ?_
  -- The prologue, from the signed state.
  obtain ⟨le, hle⟩ := sub_of_eq (W := W) (A := before ++ (sign c).prog)
    (p := (enter c (probeLabel name)).prog) (C := bfl ++ (epilogue c).prog ++ after) (by simp [W])
  have hpro := run_of_fragmentSpec hle (enter_closed c _) (enter_resolverFree c _) Rs
    (enter_correct c (probeLabel name) e R lr (Pac.signState c.cfg ra t)
      (by rw [Pac.signState_sp]; exact hroom)
      (by rw [Pac.stackNeed_signState]; exact Pac.call_signState hcall))
    (rfl : Pac.signState c.cfg ra t = _)
  rw [show (enter c (probeLabel name)).prog.length = (enter c).prog.length from
    (geometry c.cfg).enterProg_length _ _,
    show (before ++ (sign c).prog).length = before.length + (signProg c.cfg.pacRet).length by
      simp [sign, signFrag]] at hpro
  refine eventually_trans _ _ _ _ hpro ?_
  rintro ⟨s, pc⟩ ⟨hpc, hinv, hargs, -, hag⟩
  dsimp only at hpc hinv hargs hag
  subst hpc
  have hkeys : KeysKept c.cfg t s := fun _ => hag.2.2.2.2.2.1
  have hbase : before.length + (signProg c.cfg.pacRet).length + (enter c).prog.length = base := by
    simp [base, headLen, sign, signFrag, Nat.add_assoc]
  rw [hbase]
  -- The body, to an exit or a trap.
  refine eventually_trans _ _ _ _
    (Always.toAligned (hbody s (Pac.frameInv_signState.1 hinv) hargs hkeys)) ?_
  rintro ⟨s', pc⟩ (⟨⟨⟨j, hj, hpc⟩, -⟩, ⟨L, Out, gh, hinv'⟩, hq, -, hkeys'⟩ | htr)
  · dsimp only at hpc hinv' hq hkeys'
    subst hpc
    -- The epilogue there, final or early, from `FrameInvD`.
    obtain ⟨A, C, hW, hA⟩ := exit_split (before := before) (after := after) hb hj
    obtain ⟨ll, hll⟩ :=
      sub_of_eq (W := W) (A := A) (p := (leave c).prog) (C := retProg c.cfg.pacRet ++ C) hW
    have hepi := run_of_fragmentSpec hll (leave_closed c) (leave_resolverFree c) Rs
      (leave_dyn_spec c e L Out R' lr gh t) hinv'
    rw [hA] at hepi
    refine eventually_trans _ _ _ _ hepi ?_
    rintro ⟨u, pc⟩ ⟨hpc, hal, hsa, hag', hdm⟩
    dsimp only at hpc hal hsa hag' hdm
    subst hpc
    -- The return, to `pc = ra`.
    have hku : KeysKept c.cfg t u := fun h => hag'.2.2.2.2.2.1.trans (hkeys' h)
    have hspu : u.regs.SP = t.regs.SP := UInt64.toBitVec_inj.1 hal.1
    have hcr : CodeAt W (before.length + headLen c + j + (leave c).prog.length)
        (retProg c.cfg.pacRet) := by
      show CodeAt (before ++ (((sign c).prog ++ ((enter c (probeLabel name)).prog ++
        (bfl ++ (epilogue c).prog))) ++ after)) _ _
      rw [hW, ← hA, ← List.length_append, ← List.append_assoc]
      exact CodeAt.mid _ _ _
    refine Pac.ret_run Rs hcr hsa (by rw [Pac.lr_congr hku hspu]; exact hal.2.2.1)
      (Pac.PacReady.congr hready hku) (.inl ⟨rfl, ?_, ⟨?_, Pac.savedRegs_retState hal.2.1, ?_⟩,
        ?_, ?_⟩)
    · show (Pac.retState c.cfg ra u).regs.SP.toBitVec.toNat % 16 = 0
      rw [Pac.retState_sp]; exact hsa
    · rw [Pac.retState_sp]; exact hal.1
    · rw [Pac.retState_dmem]; exact hal.2.2.2
    · refine hQ _ _ (Clobbers.agreeOn_of_agree hd (hag'.trans Pac.retState_agree)) ?_ hq
      rw [Pac.retState_memory]; exact hdm
    · intro h; rw [Pac.retState_pauth]; exact hku h
  · exact .done _ (.inr htr)

/-! ## `FunctionContractPD` -/

/-- **A `brk` rejects**: the effect of the step at a `brk`, linked against any resolver, is the
breakpoint exception, a rejection. -/
theorem rejects_at_brk [PACFunction] (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    (hk : W[k]? = some trapInstr) (s : MachineData) :
    ResolvesTo (EffectMachine.eff (M := machine) R W.toExecutable
      ⟨s, W.toExecutable.addrOf k⟩) [] .reject := by
  show ResolvesTo (effOf _ _ _) _ _
  rw [effOf_at R hk (size_pos_of_instr hk) s]
  exact .exec (.reject trivial)

/-- **An epilogue of a dynamic frame and its return in a unit**: `exitRetAt_of`, from
`FrameInvD` with the link-register value `lr`, with memory as at the exit state `s` at every state
(the epilogue loads: `leave_keepsMem_dyn`; the return writes no memory), and the exit's own
address only at `s`. -/
theorem exitRetAtD [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {i : Nat} {lv : WellFormedLayout (leave c).prog}
    (hsub : @Sub _ _ (leave c).prog lv.toLayout W _ i)
    (hk : CodeAt W (i + (leave c).prog.length) (retProg c.cfg.pacRet)) {e : Nat}
    {R' : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (hs : ∃ L Out gh,
      FrameInvD c.cfg e L Out R' (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) gh t s)
    (hkeys : KeysKept c.cfg t s) (hready : PacReady c.cfg t ra)
    (hno : ∀ tr u, VerifiedAsm.Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + epiRet c))
      ⟨s, W.toExecutable.addrOf i⟩ tr u → ¬Returned ra t.regs.SP.toBitVec u) :
    Guarantee machine Rs W.toExecutable (Returned ra t.regs.SP.toBitVec)
      (fun st => SpAligned st.data ∧ st.data.dmem = s.dmem ∧
        ((∃ n ≤ epiRet c, st.pc = W.toExecutable.addrOf (i + n) ∧ (n = 0 → st.data = s)) ∨
          Returned ra t.regs.SP.toBitVec st))
      (fun st => Returned ra t.regs.SP.toBitVec st ∧ SpAligned st.data ∧
        ∃ v, AfterLeave c.cfg e R' (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) t v ∧
          memory v = memory s ∧ (leave c).clobbers.Agree s v ∧ st.data = Pac.retState c.cfg ra v)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  have hd : c.cfg.dynamic = true := by obtain ⟨_, _, _, h⟩ := hs; exact h.1
  have hL : Guarantee machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      (fun st => SpAligned st.data)
      (fun st => AfterLeave c.cfg e R' (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) t st.data ∧
        SpAligned st.data ∧ memory st.data = memory s ∧ (leave c).clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ := ((Progressing.«at» (leaveDynProgressing c)
    (by exact leave_closed c)
    (R := Rs) trivial hsub ⟨e, R', _, t⟩ s hs).congrStop (atEnd_sub hsub)).weaken
      (fun _ h => h) fun _ _ ⟨⟨_, hal, hsa, hm⟩, hag⟩ => ⟨hal, hsa, hm, hag⟩
  have hmem : ∀ v : MachineData, memory v = memory s → v.dmem = s.dmem := fun _ h =>
    congrArg Prod.fst h
  refine (exitRetAt_of c Rs hsub hk hL
    (P := fun n st => st.data.dmem = s.dmem ∧ (n = 0 → st.data = s))
    (fun tr st hr => ⟨Reach.falls_keepsMem Rs (leave_falls c) (leave_keepsMem_dyn hd) hsub.get
      (fun _ h => h) rfl hr, fun h0 => by
        obtain rfl := List.length_eq_zero_iff.mp h0
        obtain rfl := hr.nil_eq
        rfl⟩)
    (Pd := fun _ => True) (fun _ _ => trivial) hkeys hready hno).weaken ?_ fun _ _ h => h
  rintro st ⟨hsa, ⟨n, hn, hpc, hP, hM⟩ | ⟨hr, hm, -⟩⟩
  · by_cases hnl : n ≤ (leave c).prog.length
    · exact ⟨hsa, (hP hnl).1, .inl ⟨n, hn, hpc, (hP hnl).2⟩⟩
    · exact ⟨hsa, hmem _ (hM (by omega)), .inl ⟨n, hn, hpc, fun h => absurd h (by omega)⟩⟩
  · exact ⟨hsa, hmem _ hm, .inr hr⟩

/-- **A function with a dynamic frame meets its trace-level contract** (`FunctionContractPD`,
stated in `AArch64Asm.Frame.DynFunction`), for every checked configuration and every body:
`functionPK_correct`'s three phases, sequenced at their first stops, with the epilogue from
`FrameInvD` (`exitRetAtD`) and the traps of the body as a second stop. The signing's, the
prologue's and the epilogue's states before their stops are not traps: there no step is rejected
(`Safe.no_reject`), and at a trap the step is (`rejects_at_brk`). -/
theorem functionP_correct_dyn [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) :
    FunctionContractPD c parts := by
  intro before fl after _ Rs e R R' ra Q Tr d t name ValidEntry Jb W X E lr base isExit atExit
    trapped trappedTr inBody own targets I bodyStop _hdyn _hsp _hok hlink _hvalid hd hQ hroom
    hready hro hbody hcall
  have hrej : ∀ st, trapped st → ResolvesTo (EffectMachine.eff (M := machine) Rs X st)
    [] .reject := by
    rintro ⟨md, pc⟩ ⟨i, hi, hpc⟩
    simp only at hpc
    subst hpc
    exact rejects_at_brk Rs (DynTrapAt.brk_at hlink hi) md
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  obtain ⟨hpro, hepi⟩ := hro
  have hhead : CodeAt W before.length ((sign c).prog ++ (enter c (probeLabel name)).prog) := by
    have := CodeAt.mid before ((sign c).prog ++ (enter c (probeLabel name)).prog)
      ((bfl ++ (epilogue c).prog) ++ after)
    simpa [W] using this
  obtain ⟨le, hle⟩ := sub_of_eq (W := W) (A := before ++ (sign c).prog)
    (p := (enter c (probeLabel name)).prog) (C := bfl ++ (epilogue c).prog ++ after)
    (by simp [W])
  rw [List.length_append] at hle
  let S : MachineState → Prop := fun st => Returned ra E st ∨ trapped st
  let Inv := FnSegInvD c parts W before.length e R R' ra Q t I Jb
  let Post : MachineState → Prop := fun st => (Returned ra E st ∧ SpAligned st.data ∧
      AAPCS64.Ret (stackNeed c.cfg e t) R' ra t st.data ∧ Q t st.data ∧
      KeysKept c.cfg t st.data) ∨
    trappedTr st
  -- The signing and the prologue: before their end, at their addresses, neither the return nor
  -- a trap, and keeping the entry's thread pointer, UNKNOWN bytes and PAuth state.
  have hP0 := headAt c Rs hhead.left hle hroom hcall
  have hP := (hP0.strengthen
    (P := fun st => (st.pc ≠ W.toExecutable.addrOf base → ¬Returned ra E st) ∧
      (st.pc ≠ W.toExecutable.addrOf base → ¬trapped st) ∧
      (st.pc ≠ W.toExecutable.addrOf base →
        ∃ n < headLen c, st.pc = W.toExecutable.addrOf (before.length + n)) ∧
      (st.pc ≠ W.toExecutable.addrOf base → ProStateAt c W before.length e R ra t st) ∧
      EnterKeeps t st.data ∧ KeysKept c.cfg t st.data)
    fun tr st hr => by
      obtain ⟨h1, -, h3, h4⟩ := head_at c Rs hhead.left hhead.right hroom hcall hr
      exact ⟨hpro tr st hr, fun hne htr => hP0.safe.no_reject tr st [] hr hne (hrej st htr), h1,
        fun hne => head_stateAt c Rs hhead.left hhead.right hroom hcall hr hne, h3,
        fun _ => h4⟩).withPost
  -- The epilogue and its return at each exit, from `FrameInvD`: before the return, not a trap.
  have hX : ∀ j ∈ exits c parts, ∀ s, (∃ L Out gh, FrameInvD c.cfg e L Out R' lr gh t s) →
      Q t s → KeysKept c.cfg t s →
      Guarantee machine Rs X S (EpiStateD c W before.length j ra E s) Post
        ⟨s, W.toExecutable.addrOf (base + j)⟩ := by
    intro j hj s hs hq hkk
    obtain ⟨A, C, hW, hA⟩ := exit_split (before := before) (after := after)
      (lbl := probeLabel name) hb hj
    obtain ⟨ll, hll⟩ := sub_of_eq (W := W) (A := A) (p := (leave c).prog)
      (C := retProg c.cfg.pacRet ++ C) hW
    have hk : CodeAt W (A.length + (leave c).prog.length) (retProg c.cfg.pacRet) := by
      have := CodeAt.mid (A ++ (leave c).prog) (retProg c.cfg.pacRet) C
      rw [List.length_append] at this
      show CodeAt (before ++ (((sign c).prog ++ ((enter c (probeLabel name)).prog ++
        (bfl ++ (epilogue c).prog))) ++ after)) _ _
      rw [hW]
      simpa using this
    rw [hA] at hll hk
    have hE := exitRetAtD c Rs hll hk hs hkk hready (hepi j hj s hs)
    refine (hE.stopOr (S' := trapped) fun tr st hr hn htr =>
      hE.safe.no_reject tr st [] hr hn (hrej st htr)).weaken (fun st h => h) ?_
    rintro st _ ⟨hr, hsa, v, ⟨hsp, hsaved, -, hm⟩, hmem, hag, hdat⟩
    refine .inl ⟨hr, hsa, ⟨?_, ?_, ?_⟩, ?_, fun h => ?_⟩
    · rw [hdat, Pac.retState_sp]; exact hsp
    · rw [hdat]; exact Pac.savedRegs_retState hsaved
    · rw [hdat, Pac.retState_dmem]; exact hm
    · rw [hdat]
      refine hQ _ _ (Clobbers.agreeOn_of_agree hd (hag.trans Pac.retState_agree)) ?_ hq
      rw [Pac.retState_memory]; exact hmem
    · rw [hdat, Pac.retState_pauth]; exact hag.2.2.2.2.2.1.trans (hkk h)
  -- The body, then the epilogue at its first exit; a trap ends the run.
  have hBE : ∀ s, FrameInv c.cfg e R lr t s → SameArgs t s → EnterKeeps t s →
      KeysKept c.cfg t s →
      Guarantee machine Rs X S Inv Post ⟨s, W.toExecutable.addrOf base⟩ := by
    intro s hs ha hk hkk
    refine (Guarantee.seq (hbody s hs ha hk hkk) (S₂ := S) (J := fun _ u => Inv u)
      (Q₂ := fun _ u => Post u) ?_ fun _ _ h hS => h (hS.elim (fun h => .inr (.inl h))
        fun h => .inr (.inr h))).weaken ?_ ?_
    · rintro ⟨md, pc⟩ - hI (⟨⟨⟨j, hj, hpc⟩, -⟩, hs', hq, hkk'⟩ | ⟨i, hi, hpc, hT⟩)
      · simp only at hpc
        subst hpc
        exact (hX j hj md hs' hq hkk').weaken
          (fun _ h => .inr (.inr ⟨j, hj, md, hs', hq, hkk', h⟩)) fun _ _ h => h
      · obtain ⟨hsa, hI, hJ⟩ := hI
        exact Guarantee.at_stop (.inr ⟨i, hi, hpc⟩) (.inr (.inl ⟨s, hs, ha, hkk, hsa, hI, hJ⟩))
          (.inr ⟨i, hi, hpc, hT⟩)
    · intro u h
      rcases h with ⟨hsa, hI, hJ⟩ | ⟨_, -, -, h⟩
      · exact .inr (.inl ⟨s, hs, ha, hkk, hsa, hI, hJ⟩)
      · exact h
    · intro _ _ h
      obtain ⟨_, -, -, h⟩ := h
      exact h
  refine (Guarantee.seq hP (S₂ := S) (J := fun _ u => Inv u) (Q₂ := fun _ u => Post u) ?_
    fun _ h hn hS => hS.elim (h.1.2.1 hn) (h.1.2.2.1 hn)).weaken ?_ ?_
  · rintro ⟨md, pc⟩ hpc ⟨⟨-, -, -, -, -, hk, hkk⟩, -⟩ ⟨hs, ha⟩
    simp only at hpc
    subst hpc
    exact hBE md hs ha hk hkk
  · intro u h
    rcases h with ⟨⟨hsa, -, -, hn, hpa, hk, hkk⟩, hpost⟩ | ⟨_, -, -, h⟩
    · -- A state at the prologue's end is the body's first.
      by_cases hpc : u.pc = W.toExecutable.addrOf base
      · obtain ⟨hs, ha⟩ := hpost hpc
        obtain ⟨md, pc⟩ := u
        simp only at hpc
        subst hpc
        exact (hBE md hs ha hk hkk).safe.inv [] _ .refl
      · exact .inl ⟨⟨hsa, hn hpc⟩, hpa hpc⟩
    · exact h
  · intro _ _ h
    obtain ⟨_, -, -, h⟩ := h
    exact h

/-! ## Returning once -/

/-- **The body's `sp` is below the entry's**, for a frame with a positive size. -/
theorem bodySp_lt {cfg : FrameConfig} {E : BitVec 64} (hN : 0 < (geometry cfg).N)
    (hroom : (geometry cfg).N ≤ E.toNat) : ((geometry cfg).bodySp E).toNat < E.toNat := by
  have h2 := cfg.bodyFromE_add (E := E.toNat) (by simpa using hroom)
  have h3 : (geometry cfg).bodySp E = .ofNat 64 (cfg.bodyFromE E.toNat) := rfl
  rw [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := E.isLt; omega)]
  simp only [geometry_N] at hN
  omega

/-- **The activation returns once, from the code's addresses, for a dynamic frame**
(`ReturnsOnceD`, a premise of `FunctionContractPD`): `ReturnsOnce.of_frame`'s conditions. An
exit state's `sp` is the dynamic area's bottom `C`, at or below the body's `B`, below the
entry's `E`, so it is not the return whatever its address. -/
theorem ReturnsOnceD.of_frame [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart)
    {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))] (Rs : SymbolResolver)
    (e : Nat) (R' : Mem 64 → Prop) (ra : Int64) (t : MachineData) {name : String}
    {R : Mem 64 → Prop}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t)
    (hlink : LinkedAs (fnProg c name parts) fl) (hN : 0 < (geometry c.cfg).N)
    (hpro : ∀ n < headLen c,
      ra ≠ (before ++ (fl ++ after)).toExecutable.addrOf (before.length + n))
    (hepi : ∀ j ∈ exits c parts, ∀ n, 0 < n → n ≤ epiRet c →
      ra ≠ (before ++ (fl ++ after)).toExecutable.addrOf (before.length + headLen c + j + n)) :
    ReturnsOnceD c parts (before ++ (fl ++ after)) before.length
      Rs (before ++ (fl ++ after)).toExecutable e R' ra t := by
  obtain ⟨hpro', -⟩ := ReturnsOnce.of_frame c parts Rs e R' ra t hroom hcall hlink hN hpro hepi
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  refine ⟨hpro', fun j hj s hs tr u hr hret => ?_⟩
  obtain ⟨hlen, hpc⟩ := Reach.epi c Rs hb hj hr
  rcases Nat.eq_zero_or_pos tr.length with h0 | hpos
  · -- The epilogue's first state is at the dynamic area's bottom, below the entry's `sp`.
    obtain rfl := List.length_eq_zero_iff.mp h0
    obtain rfl := hr.nil_eq
    obtain ⟨L, Out, gh, hs⟩ := hs
    have hCB := dynSp_le_of_ok hs.2.2.2.2.1
    have hBE := bodySp_lt (cfg := c.cfg) hN (Nat.le_trans (by omega) hroom)
    have := congrArg BitVec.toNat (hs.2.2.2.1.symm.trans hret.2)
    omega
  · exact hepi j hj _ hpos hlen (hret.1.symm.trans hpc)

/-! ## Calls in the body -/

/-- **`BodyInvD` through a call, from its activation identity** (`bodyInv_of_staysOut` for a
dynamic frame): a run with `J` at every state (`callRule_dyn_correct`'s: the unwind cells, and
out of the own states with `x29 = F` but for the call sequence's own, `Q`, or the return, by
`CallStaysOutD` and `StaysOutD`), stopping at `Halt` (which covers the return and the enclosing
`Stop`), has `BodyInvD` at every state, given `BodyInvD` at the own states in `Q` and from the
run's end on (`hk`). A state of the body-row code with `x29 = F` is an own state (`hIn`), so
it is the return, excluded before `Halt`, or in `Q`. -/
theorem bodyInvD_of_staysOut [PACFunction] {cfg : FrameConfig} {e : Nat} {ra : Int64}
    {t : MachineData} {R : SymbolResolver} {X : Executable} {InBody ValidEntry : Int64 → Prop}
    {OwnF : MachineData → Int64 → MachineState → Prop} {Targets : Int64 → Int64 → Prop}
    {Own J Q Halt Stop : MachineState → Prop} {ret : Int64} {C : BitVec 64}
    {post post' : MachineState → Prop} {init : MachineState}
    (h : Always J (gstepUntil (alignedMachine R) SpAligned X Halt) post init)
    (hIn : ∀ u, InBody u.pc → Own u)
    (hJ : ∀ u, J u → UnwindCells cfg ra t u.data ∧
      (u.data.regs.X29.toBitVec = dynFp cfg t.regs.SP.toBitVec → Own u →
        Returned ret C u ∨ Q u))
    (hRet : ∀ u, Returned ret C u → Halt u)
    (hStop : ∀ u, Stop u → Halt u)
    (hQ : ∀ u, UnwindCells cfg ra t u.data → Q u →
      BodyInvD cfg e ra t R X InBody OwnF ValidEntry Targets u)
    (hk : ∀ u, J u → post u →
      Always (BodyInvD cfg e ra t R X InBody OwnF ValidEntry Targets)
        (gstepUntil (alignedMachine R) SpAligned X Stop) post' u) :
    Always (BodyInvD cfg e ra t R X InBody OwnF ValidEntry Targets)
      (gstepUntil (alignedMachine R) SpAligned X Stop) post' init := by
  induction h with
  | done u hp => exact hk u hp.1 hp.2
  | step u mid hs _ ih =>
    obtain ⟨hj, hnH, hg⟩ := hs
    refine .step u mid ⟨?_, fun hs => hnH (hStop u hs), hg⟩ ih
    intro hin hfp
    rcases (hJ u hj).2 hfp (hIn u hin) with hr | hq
    · exact absurd (hRet u hr) hnH
    · exact hQ u (hJ u hj).1 hq hin hfp

end AArch64Asm.Frame
