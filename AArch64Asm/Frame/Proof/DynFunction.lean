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
`brk` at index `before.length + |enter| + i` of its unit (linking changes only calls). -/
theorem DynTrapAt.brk_at {c : CheckedFrameConfig} {parts : List FnPart} {name : String}
    {before fl after : Code} (hlink : LinkedAs (fnProg c name parts) fl) {i : Nat}
    (hi : DynTrapAt c parts i) :
    (before ++ (fl ++ after))[before.length + (enter c).prog.length + i]? = some trapInstr := by
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  obtain ⟨-, hbi⟩ := DynTrapFrom.brk c hi
  rw [Nat.sub_zero] at hbi
  have hlt : i < (bodyProg c parts).length := (List.getElem?_eq_some_iff.mp hbi).1
  have hlen : (enter c (probeLabel name)).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length _ _
  have hbfl : bfl[i]? = some trapInstr := LinkedAs.trap hb hbi
  have hW : before ++ ((enter c (probeLabel name)).prog ++ (bfl ++ (epilogue c).prog) ++ after) =
      (before ++ (enter c (probeLabel name)).prog) ++ (bfl ++ ((epilogue c).prog ++ after)) := by
    simp
  have hbl : i < bfl.length := by rw [← LinkedAs.length_eq hb]; exact hlt
  rw [hW, show before.length + (enter c).prog.length + i =
      (before ++ (enter c (probeLabel name)).prog).length + i by simp [hlen],
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hbl]
  exact hbfl

/-! ## `FunctionContractD` -/

/-- **A function with a dynamic frame meets its contract** (`FunctionContractD`, stated in
`AArch64Asm.Frame.DynFunction`), for every checked configuration and every body: the prologue
(`enter_correct`), the body premise to an exit in `FrameInvD` or a trap, and at an exit the
epilogue from `FrameInvD` (`leave_dyn_spec`) and its `ret`. As in `function_correct`, the
premises on `Frame.function`, `ValidEntry` and the body invariant are not read. -/
theorem function_correct_dyn [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) :
    FunctionContractD c parts := by
  intro before fl after _ Rs e R R' ra Q Tr d t name ValidEntry W X base isExit atExit trapped
    trappedTr inBody own targets I _hdyn _hsp _hok hlink _hvalid hd hQ hroom hbody hcall
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  -- The prologue, at `before.length`.
  obtain ⟨le, hle⟩ := sub_of_eq (W := W) (A := before) (p := (enter c (probeLabel name)).prog)
    (C := bfl ++ (epilogue c).prog ++ after) (by simp [W])
  have hpro := run_of_fragmentSpec hle (enter_closed c _) (enter_resolverFree c _) Rs
    (enter_correct c (probeLabel name) e R ra t hroom hcall) (rfl : t = t)
  rw [show (enter c (probeLabel name)).prog.length = (enter c).prog.length from
    (geometry c.cfg).enterProg_length _ _] at hpro
  refine eventually_trans _ _ _ _ hpro ?_
  rintro ⟨s, pc⟩ ⟨hpc, hinv, hargs, -, -⟩
  dsimp only at hpc hinv hargs
  subst hpc
  -- The body, to an exit or a trap.
  refine eventually_trans _ _ _ _ (Always.toAligned (hbody s hinv hargs)) ?_
  rintro ⟨s', pc⟩ (⟨⟨⟨j, hj, hpc⟩, -⟩, ⟨L, Out, gh, hinv'⟩, hq, -⟩ | htr)
  · dsimp only at hpc hinv' hq
    subst hpc
    -- The epilogue there, final or early, from `FrameInvD`.
    obtain ⟨A, C, hW, hA⟩ := exit_split (before := before) (after := after) hb hj
    obtain ⟨ll, hll⟩ :=
      sub_of_eq (W := W) (A := A) (p := (leave c).prog) (C := [retInstr] ++ C) hW
    have hepi := run_of_fragmentSpec hll (leave_closed c) (leave_resolverFree c) Rs
      (leave_dyn_spec c e L Out R' ra gh t) hinv'
    rw [hA] at hepi
    refine eventually_trans _ _ _ _ hepi ?_
    rintro ⟨u, pc⟩ ⟨hpc, hal, hsa, hag, hdm⟩
    dsimp only at hpc hal hsa hag hdm
    subst hpc
    -- Its `ret`, to `x30 = ra`.
    have hk : W[before.length + (enter c).prog.length + j + (leave c).prog.length]? =
        some retInstr := by
      show (before ++ (((enter c (probeLabel name)).prog ++ (bfl ++ (epilogue c).prog)) ++
        after))[_]? = _
      rw [hW, ← hA, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      simp
    refine ret_step Rs hk hsa (.inl ⟨?_, hsa, ⟨hal.1, hal.2.1, hal.2.2.2⟩,
      hQ _ _ (Clobbers.agreeOn_of_agree hd hag) hdm hq⟩)
    exact ret_target hal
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

/-- **An epilogue and its `ret` in a unit, with an invariant of the epilogue's states**:
`exitAt_of`, with `P` at every state of the epilogue's run (`hL`) and `Pd` of the return's data
(`hPd`: the `ret` changes only `pc`). -/
theorem exitAt_of_inv [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {i : Nat} {lv : WellFormedLayout (leave c).prog}
    (hsub : @Sub _ _ (leave c).prog lv.toLayout W _ i)
    (hk : W[i + (leave c).prog.length]? = some retInstr) {e : Nat} {R' : Mem 64 → Prop}
    {ra : Int64} {t s : MachineData} {P : MachineState → Prop} {Pd : MachineData → Prop}
    (hL : Guarantee machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      (fun st => SpAligned st.data ∧ P st)
      (fun st => AfterLeave c.cfg e R' ra t st.data ∧ SpAligned st.data ∧
        memory st.data = memory s ∧ (leave c).clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩)
    (hno : ∀ tr u, VerifiedAsm.Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      ⟨s, W.toExecutable.addrOf i⟩ tr u → ¬Returned ra t.regs.SP.toBitVec u)
    (hPd : ∀ m, P m → Pd m.data) :
    Guarantee machine Rs W.toExecutable (Returned ra t.regs.SP.toBitVec)
      (fun st => SpAligned st.data ∧
        ((P st ∧ ∃ n ≤ (leave c).prog.length, st.pc = W.toExecutable.addrOf (i + n)) ∨
          (Returned ra t.regs.SP.toBitVec st ∧ Pd st.data)))
      (fun st => Returned ra t.regs.SP.toBitVec st ∧ SpAligned st.data ∧
        AfterLeave c.cfg e R' ra t st.data ∧ memory st.data = memory s ∧
        (leave c).clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  have hL := hL.strengthen
    (P := fun st => ¬Returned ra t.regs.SP.toBitVec st ∧
      ∃ n ≤ (leave c).prog.length, st.pc = W.toExecutable.addrOf (i + n))
    fun tr st hr => ⟨hno tr st hr, tr.length,
      Reach.falls Rs (leave_falls c) hsub.get (fun _ h => h) rfl hr⟩
  refine (Guarantee.seq hL (S₂ := Returned ra t.regs.SP.toBitVec)
    (J := fun m st => SpAligned st.data ∧ P m ∧
      (st = m ∨ (Returned ra t.regs.SP.toBitVec st ∧ st.data = m.data)))
    (Q₂ := fun m st => st = ⟨m.data, ra⟩) ?_ fun _ h _ => h.2.1).weaken ?_ ?_
  · rintro ⟨md, pc⟩ hm ⟨⟨hsa, hP⟩, hnr, -⟩ ⟨hal, -, -, -⟩
    simp only at hm
    subst hm
    refine Guarantee.ofAlways (T := fun st P => ¬Returned ra t.regs.SP.toBitVec st ∧
      @step1 _ Rs W.toExecutable st P) (fun _ _ h => h) ?_
    refine .step _ (· = ⟨md, Int64.ofBitVec (md.regs.getRegOrZr (xz .X30))⟩)
      ⟨⟨hsa, hP, .inl rfl⟩, hnr, ret_step1 Rs hk md⟩ fun _ h => ?_
    subst h
    rw [ret_target hal]
    exact .done _ ⟨⟨hsa, hP, .inr ⟨⟨rfl, hal.1⟩, rfl⟩⟩, ⟨rfl, hal.1⟩, rfl⟩
  · intro st h
    rcases h with ⟨⟨hsa, hP⟩, -, hpc⟩ | ⟨m, hm, -, hsa, hP, rfl | ⟨hr, hd⟩⟩
    · exact ⟨hsa, .inl ⟨hP, hpc⟩⟩
    · exact ⟨hsa, .inl ⟨hP, _, Nat.le_refl _, hm⟩⟩
    · exact ⟨hsa, .inr ⟨hr, hd ▸ hPd m hP⟩⟩
  · intro st _ h
    obtain ⟨m, -, ⟨hal, hsa, hmem, hag⟩, rfl⟩ := h
    exact ⟨⟨rfl, hal.1⟩, hsa, hal, hmem, hag⟩

/-- **An epilogue of a dynamic frame and its `ret` in a unit**: `exitAt`, from `FrameInvD`, with
memory as at the exit state `s` at every state (the epilogue loads: `leave_keepsMem_dyn`), and
the exit's own address only at `s`. -/
theorem exitAtD [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {i : Nat} {lv : WellFormedLayout (leave c).prog}
    (hsub : @Sub _ _ (leave c).prog lv.toLayout W _ i)
    (hk : W[i + (leave c).prog.length]? = some retInstr) {e : Nat} {R' : Mem 64 → Prop}
    {ra : Int64} {t s : MachineData} (hs : ∃ L Out gh, FrameInvD c.cfg e L Out R' ra gh t s)
    (hno : ∀ tr u, VerifiedAsm.Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      ⟨s, W.toExecutable.addrOf i⟩ tr u → ¬Returned ra t.regs.SP.toBitVec u) :
    Guarantee machine Rs W.toExecutable (Returned ra t.regs.SP.toBitVec)
      (fun st => SpAligned st.data ∧ st.data.dmem = s.dmem ∧
        ((∃ n ≤ (leave c).prog.length, st.pc = W.toExecutable.addrOf (i + n) ∧
            (n = 0 → st.data = s)) ∨
          Returned ra t.regs.SP.toBitVec st))
      (fun st => Returned ra t.regs.SP.toBitVec st ∧ SpAligned st.data ∧
        AfterLeave c.cfg e R' ra t st.data ∧ memory st.data = memory s ∧
        (leave c).clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  have hd : c.cfg.dynamic = true := by obtain ⟨_, _, _, h⟩ := hs; exact h.1
  have hL : Guarantee machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      (fun st => SpAligned st.data)
      (fun st => AfterLeave c.cfg e R' ra t st.data ∧ SpAligned st.data ∧
        memory st.data = memory s ∧ (leave c).clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ := ((Progressing.«at» (leaveDynProgressing c)
    (by exact leave_closed (R := Rs) c)
    (R := Rs) trivial hsub ⟨e, R', ra, t⟩ s hs).congrStop (atEnd_sub hsub)).weaken
      (fun _ h => h) fun _ _ ⟨⟨_, hal, hsa, hm⟩, hag⟩ => ⟨hal, hsa, hm, hag⟩
  have hL' := hL.strengthen (P := fun (st : MachineState) => st.data.dmem = s.dmem ∧
      ∃ n ≤ (leave c).prog.length, st.pc = W.toExecutable.addrOf (i + n) ∧
        (n = 0 → st.data = s))
    fun tr st hr => by
      refine ⟨Reach.falls_keepsMem Rs (leave_falls c) (leave_keepsMem_dyn hd) hsub.get
        (fun _ h => h) rfl hr, tr.length,
        (Reach.falls Rs (leave_falls c) hsub.get (fun _ h => h) rfl hr).1,
        (Reach.falls Rs (leave_falls c) hsub.get (fun _ h => h) rfl hr).2, fun h0 => ?_⟩
      obtain rfl := List.length_eq_zero_iff.mp h0
      obtain rfl := hr.nil_eq
      rfl
  refine (exitAt_of_inv c Rs hsub hk (Pd := fun d => d.dmem = s.dmem) hL' hno
    fun _ h => h.1).weaken ?_ fun _ _ h => h
  rintro st ⟨hsa, ⟨⟨hm, n, hn, hpc, h0⟩, -⟩ | ⟨hr, hm⟩⟩
  · exact ⟨hsa, hm, .inl ⟨n, hn, hpc, h0⟩⟩
  · exact ⟨hsa, hm, .inr hr⟩

/-- **A function with a dynamic frame meets its trace-level contract** (`FunctionContractPD`,
stated in `AArch64Asm.Frame.DynFunction`), for every checked configuration and every body:
`functionPK_correct`'s three phases, sequenced at their first stops, with the epilogue from
`FrameInvD` (`exitAtD`) and the traps of the body as a second stop. The prologue's and the
epilogue's states before their stops are not traps: there no step is rejected
(`Safe.no_reject`), and at a trap the step is (`rejects_at_brk`). -/
theorem functionP_correct_dyn [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) :
    FunctionContractPD c parts := by
  intro before fl after _ Rs e R R' ra Q Tr d t name ValidEntry Jb W X base E isExit atExit
    trapped trappedTr inBody own targets I bodyStop _hdyn _hsp _hok hlink _hvalid hd hQ hroom hro
    hbody hcall
  have hrej : ∀ st, trapped st → ResolvesTo (EffectMachine.eff (M := machine) Rs X st)
    [] .reject := by
    rintro ⟨md, pc⟩ ⟨i, hi, hpc⟩
    simp only at hpc
    subst hpc
    exact rejects_at_brk Rs (DynTrapAt.brk_at hlink hi) md
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  obtain ⟨hpro, hepi⟩ := hro
  obtain ⟨le, hle⟩ := sub_of_eq (W := W) (A := before) (p := (enter c (probeLabel name)).prog)
    (C := bfl ++ (epilogue c).prog ++ after) (by simp [W])
  have hWp : CodeAt W before.length (enter c (probeLabel name)).prog := fun k hk => by
    rw [hle.get k hk]; simp
  let S : MachineState → Prop := fun st => Returned ra E st ∨ trapped st
  let Inv := FnSegInvD c parts W before.length e R R' ra Q t I Jb
  let Post : MachineState → Prop := fun st => (Returned ra E st ∧ SpAligned st.data ∧
      AAPCS64.Ret (stackNeed c.cfg e t) R' ra t st.data ∧ Q t st.data) ∨
    trappedTr st
  -- The prologue: before its end, at its addresses, neither the return nor a trap, and keeping
  -- the entry's thread pointer and UNKNOWN bytes.
  have hP0 := enterAt c Rs hle hroom hcall
  have hP := (hP0.strengthen
    (P := fun st => (st.pc ≠ W.toExecutable.addrOf base → ¬Returned ra E st) ∧
      (st.pc ≠ W.toExecutable.addrOf base → ¬trapped st) ∧
      (st.pc ≠ W.toExecutable.addrOf base →
        ∃ n < (enter c).prog.length, st.pc = W.toExecutable.addrOf (before.length + n)) ∧
      (st.pc ≠ W.toExecutable.addrOf base → ProStateAt c W before.length e R ra t st) ∧
      EnterKeeps t st.data)
    fun tr st hr => by
      refine ⟨hpro tr st hr, fun hne htr => hP0.safe.no_reject tr st [] hr hne (hrej st htr),
        fun hne => enter_at c Rs hWp hroom hcall hr hne,
        fun hne => pro_stateAt c Rs hWp hroom hcall hr hne, ?_⟩
      obtain ⟨-, -, -, h⟩ := enter_states c Rs hWp hroom hcall
        (fun _ h => by rw [enter_length] at h; exact h) hr
      exact ⟨h.2.2.1, h.2.2.2.2.1⟩).withPost
  -- The epilogue at each exit, from `FrameInvD`: before the return, not a trap.
  have hX : ∀ j ∈ exits c parts, ∀ s, (∃ L Out gh, FrameInvD c.cfg e L Out R' ra gh t s) →
      Q t s → Guarantee machine Rs X S (EpiStateD c W before.length j ra E s) Post
        ⟨s, W.toExecutable.addrOf (base + j)⟩ := by
    intro j hj s hs hq
    obtain ⟨A, C, hW, hA⟩ := exit_split (before := before) (after := after)
      (lbl := probeLabel name) hb hj
    obtain ⟨ll, hll⟩ := sub_of_eq (W := W) (A := A) (p := (leave c).prog) (C := [retInstr] ++ C)
      hW
    have hk : W[A.length + (leave c).prog.length]? = some retInstr := by
      show (before ++ (((enter c (probeLabel name)).prog ++ (bfl ++ (epilogue c).prog)) ++
        after))[_]? = _
      rw [hW, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      simp
    rw [hA] at hll hk
    have hE := exitAtD c Rs hll hk hs (hepi j hj s hs)
    refine (hE.stopOr (S' := trapped) fun tr st hr hn htr =>
      hE.safe.no_reject tr st [] hr hn (hrej st htr)).weaken (fun st h => h) ?_
    rintro st _ ⟨hr, hsa, ⟨hsp, hsaved, -, hm⟩, hmem, hag⟩
    exact .inl ⟨hr, hsa, ⟨hsp, hsaved, hm⟩, hQ _ _ (Clobbers.agreeOn_of_agree hd hag) hmem hq⟩
  -- The body, then the epilogue at its first exit; a trap ends the run.
  have hBE : ∀ s, FrameInv c.cfg e R ra t s → SameArgs t s → EnterKeeps t s →
      Guarantee machine Rs X S Inv Post ⟨s, W.toExecutable.addrOf base⟩ := by
    intro s hs ha hk
    refine (Guarantee.seq (hbody s hs ha hk) (S₂ := S) (J := fun _ u => Inv u)
      (Q₂ := fun _ u => Post u) ?_ fun _ _ h hS => h (hS.elim (fun h => .inr (.inl h))
        fun h => .inr (.inr h))).weaken ?_ ?_
    · rintro ⟨md, pc⟩ - hI (⟨⟨⟨j, hj, hpc⟩, -⟩, hs', hq⟩ | ⟨i, hi, hpc, hT⟩)
      · simp only at hpc
        subst hpc
        exact (hX j hj md hs' hq).weaken (fun _ h => .inr (.inr ⟨j, hj, md, hs', hq, h⟩))
          fun _ _ h => h
      · obtain ⟨hsa, hI, hJ⟩ := hI
        exact Guarantee.at_stop (.inr ⟨i, hi, hpc⟩) (.inr (.inl ⟨s, hs, ha, hsa, hI, hJ⟩))
          (.inr ⟨i, hi, hpc, hT⟩)
    · intro u h
      rcases h with ⟨hsa, hI, hJ⟩ | ⟨_, -, -, h⟩
      · exact .inr (.inl ⟨s, hs, ha, hsa, hI, hJ⟩)
      · exact h
    · intro _ _ h
      obtain ⟨_, -, -, h⟩ := h
      exact h
  refine (Guarantee.seq hP (S₂ := S) (J := fun _ u => Inv u) (Q₂ := fun _ u => Post u) ?_
    fun _ h hn hS => hS.elim (h.1.2.1 hn) (h.1.2.2.1 hn)).weaken ?_ ?_
  · rintro ⟨md, pc⟩ hpc ⟨⟨-, -, -, -, -, hk⟩, -⟩ ⟨hs, ha⟩
    simp only at hpc
    subst hpc
    exact hBE md hs ha hk
  · intro u h
    rcases h with ⟨⟨hsa, -, -, hn, hpa, hk⟩, hpost⟩ | ⟨_, -, -, h⟩
    · -- A state at the prologue's end is the body's first.
      by_cases hpc : u.pc = W.toExecutable.addrOf base
      · obtain ⟨hs, ha⟩ := hpost hpc
        obtain ⟨md, pc⟩ := u
        simp only at hpc
        subst hpc
        exact (hBE md hs ha hk).safe.inv [] _ .refl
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
    (hpro : ∀ n < (enter c).prog.length,
      ra ≠ (before ++ (fl ++ after)).toExecutable.addrOf (before.length + n))
    (hepi : ∀ j ∈ exits c parts, ∀ n, 0 < n → n ≤ (leave c).prog.length →
      ra ≠ (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + j + n)) :
    ReturnsOnceD c parts (before ++ (fl ++ after)) before.length
      Rs (before ++ (fl ++ after)).toExecutable e R' ra t := by
  obtain ⟨hpro', -⟩ := ReturnsOnce.of_frame c parts Rs e R' ra t hroom hcall hlink hN hpro hepi
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  refine ⟨hpro', fun j hj s hs tr u hr hret => ?_⟩
  obtain ⟨A, C, hW, hA⟩ := exit_split (before := before) (after := after)
    (lbl := probeLabel name) hb hj
  obtain ⟨ll, hll⟩ := sub_of_eq (A := A) (p := (leave c).prog) (C := [retInstr] ++ C) hW
  rw [hA] at hll
  obtain ⟨hlen, hpc⟩ := Reach.falls Rs (leave_falls c) hll.get (fun _ h => h) rfl hr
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
