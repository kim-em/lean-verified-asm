/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.CallP
public import AArch64Asm.Frame.Proof.Progressing
public import AArch64Asm.Frame.Proof.Falls
public import AArch64Asm.Frame.Proof.FnStates

/-!
# The function's contract, at trace level

Milestone 20, step 20.14b: `functionP_correct : ∀ c parts, FunctionContractP c parts`, the
function's contract over raw runs, for every checked configuration and every body whose run is
a guarantee (so a body may retry), and `ReturnsOnce.of_frame`, which discharges its premise
`ReturnsOnce` from the code's addresses. Step 20.14c proves it as the case of
`functionPK_correct : ∀ c parts, FunctionContractPK c parts`, whose body premise is asked only
from body starts that keep the entry's thread pointer and UNKNOWN bytes (`EnterKeeps`, at every
prologue state by `enter_states`).

The run, from the entry, in three phases sequenced at their first stops (`Guarantee.seq`):
* **the prologue** (`enterAt`): `enterProgressing` lifted into the unit, to its end, in
  `FrameInv` with the arguments; every state of it is at one of its addresses (`enter_at`, from
  its run's states, `enter_states`: a looping prologue does not fall through) and, by
  `ReturnsOnce`, not the return;
* **the body**, the body premise, to its first exit;
* **the epilogue** at that exit and its `ret` (`exitAt`): `leaveProgressing` lifted, to its end,
  at its addresses and, by `ReturnsOnce`, not the return, then the `ret`, to `Returned ra E`.

The trace decomposition (`FnSegments`) is the same two splits on traces, at first stops
(`Reach.splitFirst`), with each phase's guarantee giving the invariant on its part, and the
prologue's step count, `enterSteps`, from its run's states (`enter_count`: before them, the run
is at an instruction of the prologue). A state at the
prologue's end is a prologue stop, so its invariant is the body's first (`withPost` and the body's
guarantee at its empty prefix).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open VerifiedAsm
open AArch64Asm.Link

@[expose] public section

namespace AArch64Asm.Frame

/-- A fragment lifted into a unit ends at its end's address in the unit. -/
theorem atEnd_sub [PACFunction] {p W : Code} {lv : WellFormedLayout p} [WellFormedLayout W]
    {i : Nat} (hsub : @Sub _ _ p lv.toLayout W _ i) (st : MachineState) :
    atEnd (M := machine) p lv st ↔ st.pc = W.toExecutable.addrOf (i + p.length) := by
  letI := lv.toLayout
  exact Iff.of_eq (congrArg (st.pc = ·) (hsub.addr _ (Nat.le_refl _)))

/-- **The prologue in a unit** (`lbl` its probe loop's label), over the raw machine: from the
entry `t`, with room and `AAPCS64.Call`, every raw run is aligned at every state and stops first
at the prologue's end, in `FrameInv` with the arguments. -/
theorem enterAt (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code} [WellFormedLayout W]
    {lbl : Kraken.Label} {i : Nat} {lv : WellFormedLayout (enter c lbl).prog}
    (hsub : @Sub _ _ (enter c lbl).prog lv.toLayout W _ i) {e : Nat} {R : Mem 64 → Prop}
    {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) :
    Guarantee machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c).prog.length))
      (fun st => SpAligned st.data)
      (fun st => FrameInv c.cfg e R ra t st.data ∧ SameArgs t st.data)
      ⟨t, W.toExecutable.addrOf i⟩ :=
  ((Progressing.«at» (enterProgressing c lbl) (by exact enter_closed c lbl) (R := Rs) trivial
    hsub ⟨e, R, ra, t⟩ t ⟨rfl, hroom, hcall⟩).congrStop fun st =>
      (atEnd_sub hsub st).trans (by rw [enter_length])).weaken (fun _ h => h)
    (fun _ _ h => ⟨h.1.2.1, h.1.2.2.1⟩)

/-- **An epilogue and its `ret` in a unit, from its run**: the epilogue at index `i` of `W`, its
`ret` right after, from `s`, given the epilogue's raw-run guarantee to its end (`hL`: aligned,
in `AfterLeave`, memory unchanged, only its clobbers changed), when no state of the epilogue's
run up to and including its `ret` is the return (`hno`): every raw run is aligned, at one of
the epilogue's addresses or its `ret`'s until the return, and stops first at the return.
`exitAt` (from `FrameInv`) and `exitAtD` (from `FrameInvD`) are its instances. -/
theorem exitAt_of (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code} [WellFormedLayout W]
    {i : Nat} {lv : WellFormedLayout (leave c).prog}
    (hsub : @Sub _ _ (leave c).prog lv.toLayout W _ i)
    (hk : W[i + (leave c).prog.length]? = some retInstr) {e : Nat} {R' : Mem 64 → Prop}
    {ra : Int64} {t s : MachineData}
    (hL : Guarantee machine (Executable.withResolver W.toExecutable Rs)
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      (fun st => SpAligned st.data)
      (fun st => AfterLeave c.cfg e R' ra t st.data ∧ SpAligned st.data ∧
        memory st.data = memory s ∧ (leave c).clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩)
    (hno : ∀ tr u, VerifiedAsm.Reach machine (Executable.withResolver W.toExecutable Rs)
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      ⟨s, W.toExecutable.addrOf i⟩ tr u → ¬Returned ra t.regs.SP.toBitVec u) :
    Guarantee machine (Executable.withResolver W.toExecutable Rs) (Returned ra t.regs.SP.toBitVec)
      (fun st => SpAligned st.data ∧
        ((∃ n ≤ (leave c).prog.length, st.pc = W.toExecutable.addrOf (i + n)) ∨
          Returned ra t.regs.SP.toBitVec st))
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
    (J := fun _ st => SpAligned st.data ∧
      (st.pc = W.toExecutable.addrOf (i + (leave c).prog.length) ∨
        Returned ra t.regs.SP.toBitVec st))
    (Q₂ := fun m st => st = ⟨m.data, ra⟩) ?_ fun _ h _ => h.2.1).weaken ?_ ?_
  · rintro ⟨md, pc⟩ hm ⟨hsa, hnr, -⟩ ⟨hal, -, -, -⟩
    simp only at hm
    subst hm
    refine Guarantee.ofAlways (T := fun st P => ¬Returned ra t.regs.SP.toBitVec st ∧
      machine.step (Executable.withResolver W.toExecutable Rs) st P) (fun _ _ h => h) ?_
    refine .step _ (· = ⟨md, Int64.ofBitVec (md.regs.getRegOrZr (xz .X30))⟩)
      ⟨⟨hsa, .inl rfl⟩, hnr, ret_step1 Rs hk md⟩ fun _ h => ?_
    subst h
    rw [ret_target hal]
    exact .done _ ⟨⟨hsa, .inr ⟨rfl, hal.1⟩⟩, ⟨rfl, hal.1⟩, rfl⟩
  · intro st h
    rcases h with ⟨hsa, -, hpc⟩ | ⟨m, -, -, hsa, h⟩
    · exact ⟨hsa, .inl hpc⟩
    · exact ⟨hsa, h.imp_left fun h => ⟨_, Nat.le_refl _, h⟩⟩
  · intro st _ h
    obtain ⟨m, -, ⟨hal, hsa, hmem, hag⟩, rfl⟩ := h
    exact ⟨⟨rfl, hal.1⟩, hsa, hal, hmem, hag⟩

/-- **An epilogue and its `ret` in a unit**, over the raw machine: the epilogue at index `i` of
`W`, its `ret` right after, from `s` in `FrameInv`, when no state of the epilogue's run up to and
including its `ret` is the return (`hno`, `ReturnsOnce`'s epilogue clause): every raw run is
aligned, at one of the epilogue's addresses or its `ret`'s until the return, and stops first at
the return, in `AfterLeave`, with memory unchanged and only the epilogue's clobbers changed. -/
theorem exitAt [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {i : Nat} {lv : WellFormedLayout (leave c).prog}
    (hsub : @Sub _ _ (leave c).prog lv.toLayout W _ i)
    (hk : W[i + (leave c).prog.length]? = some retInstr) {e : Nat} {R' : Mem 64 → Prop}
    {ra : Int64} {t s : MachineData} (hs : FrameInv c.cfg e R' ra t s)
    (hno : ∀ tr u, VerifiedAsm.Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      ⟨s, W.toExecutable.addrOf i⟩ tr u → ¬Returned ra t.regs.SP.toBitVec u) :
    Guarantee machine Rs W.toExecutable (Returned ra t.regs.SP.toBitVec)
      (fun st => SpAligned st.data ∧
        ((∃ n ≤ (leave c).prog.length, st.pc = W.toExecutable.addrOf (i + n)) ∨
          Returned ra t.regs.SP.toBitVec st))
      (fun st => Returned ra t.regs.SP.toBitVec st ∧ SpAligned st.data ∧
        AfterLeave c.cfg e R' ra t st.data ∧ memory st.data = memory s ∧
        (leave c).clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ :=
  exitAt_of c Rs hsub hk (((Progressing.«at» (leaveProgressing c) (by exact leave_closed c)
    (R := Rs) trivial hsub ⟨e, R', ra, t⟩ s hs).congrStop (atEnd_sub hsub)).weaken
      (fun _ h => h) fun _ _ ⟨⟨_, hal, hsa, hm⟩, hag⟩ => ⟨hal, hsa, hm, hag⟩) hno

/-- **Every state of the activation is aligned**, whatever its phase. -/
theorem FnSegInv.spAligned {c : CheckedFrameConfig} {parts : List FnPart} {W : Code} {_ : Layout W}
    {start e : Nat} {R R' : Mem 64 → Prop} {ra : Int64} {Q : MachineData → MachineData → Prop}
    {t : MachineData} {I : MachineState → Prop} {Jb : MachineData → MachineState → Prop}
    {u : MachineState} (h : FnSegInv c parts W start e R R' ra Q t I Jb u) : SpAligned u.data := by
  rcases h with h | ⟨_, -, -, h, -⟩ | ⟨_, -, _, -, -, h⟩
  · exact h.1
  · exact h
  · exact h.1

/-- **A raw run of fall-through code at its end has run all of it**: with code `p` at index `i`
of `W`, whose every instruction falls through, a prefix from `i`'s address that ends at the
address past `p` took `p.length` steps (each instruction's address differs from the end's). -/
theorem Reach.falls_count [PACFunction] {W : Code} [WellFormedLayout W] (R : SymbolResolver)
    {p : Code}
    (hp : p.all fallsB = true) {i : Nat} (hW : ∀ k < p.length, W[i + k]? = p[k]?)
    {stop : MachineState → Prop}
    (hstop : ∀ st : MachineState, st.pc = W.toExecutable.addrOf (i + p.length) → stop st)
    {x : MachineState} (hx : x.pc = W.toExecutable.addrOf i) {tr u}
    (h : Reach machine R W.toExecutable stop x tr u)
    (hu : u.pc = W.toExecutable.addrOf (i + p.length)) : tr.length = p.length := by
  obtain ⟨hle, hpc⟩ := Reach.falls R hp hW hstop hx h
  refine Classical.byContradiction fun hne => ?_
  have hlt : tr.length < p.length := Nat.lt_of_le_of_ne hle hne
  have hd : p[tr.length]? = some p[tr.length] := List.getElem?_eq_getElem hlt
  have hWd : W[i + tr.length]? = some p[tr.length] := (hW _ hlt).trans hd
  have hf : fallsB p[tr.length] = true := List.all_eq_true.mp hp _ (List.getElem_mem hlt)
  refine addrOf_ne_of_pos hWd (size_pos_of_fallsB hWd hf) (n := p.length - tr.length)
    (by omega) ?_
  rw [show i + tr.length + (p.length - tr.length) = i + p.length by omega, ← hu, hpc]

/-- **A prologue state at the prologue's end has run all of it**: with the prologue at index `i`
of `W` (`lbl` its loop's label), a raw prefix from the entry, with room and `AAPCS64.Call`, that
ends at the address past the prologue took its run's steps (`enterSteps`): before them, the run
is at an instruction of the prologue (`enter_states`, `proPc_instr`), whose address is not the
end's. -/
theorem enter_count (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code} [WellFormedLayout W]
    {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog) {e : Nat}
    {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) {tr : List (MachineState × List Bool)}
    {u : MachineState}
    (hr : Reach machine (Executable.withResolver W.toExecutable Rs)
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ tr u)
    (hu : u.pc = W.toExecutable.addrOf (i + (enter c).prog.length)) : tr.length = enterSteps c := by
  obtain ⟨hle, hpc, -⟩ := enter_states c Rs hW hroom hcall
    (fun _ h => by rw [enter_length] at h; exact h) hr
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨hk, ins, hins⟩ := (geometry c.cfg).proPc_instr lbl (Nat.lt_of_le_of_ne hle hne)
  change proPc c tr.length < (enter c lbl).prog.length at hk
  change (enter c lbl).prog[proPc c tr.length]? = _ at hins
  have hWd : W[i + proPc c tr.length]? = some (.instr ins) :=
    (hW _ hk).trans (by rw [← List.getElem?_eq_getElem hk]; exact hins)
  have hlen : (enter c lbl).prog.length = (enter c).prog.length := enter_length c lbl
  refine addrOf_ne_of_pos hWd (size_pos_of_instr hWd)
    (n := (enter c).prog.length - proPc c tr.length) (by omega) ?_
  rw [show i + proPc c tr.length + ((enter c).prog.length - proPc c tr.length) =
    i + (enter c).prog.length by omega, ← hu, hpc]

/-- **A prologue state before the prologue's end is at one of its instructions**. -/
theorem enter_at (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code} [WellFormedLayout W]
    {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog) {e : Nat}
    {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) {tr : List (MachineState × List Bool)}
    {u : MachineState}
    (hr : Reach machine (Executable.withResolver W.toExecutable Rs)
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ tr u)
    (hne : ¬u.pc = W.toExecutable.addrOf (i + (enter c).prog.length)) :
    ∃ n < (enter c).prog.length, u.pc = W.toExecutable.addrOf (i + n) := by
  obtain ⟨n, hn, hpc, -⟩ := pro_stateAt c Rs hW hroom hcall hr hne
  exact ⟨_, ((geometry c.cfg).proPc_instr defaultProbeLabel hn).1, hpc⟩

/-- **The function meets its trace-level contract, with what the prologue keeps**
(`FunctionContractPK`, stated in `AArch64Asm.Frame.Trace`), for every checked configuration and
every body. The prologue's states keep the entry's thread pointer and UNKNOWN bytes
(`enter_states`), so the body premise is asked only from body starts in `EnterKeeps`. As in
`function_correct`, `Frame.function` accepting `parts` and `ValidEntry` are separate premises,
unused here, and the body premise's `BodyInvP` and `Jb` pass to the conclusion's invariant. -/
theorem functionPK_correct [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) :
    FunctionContractPK c parts := by
  intro before fl after _ Rs e R R' ra Q d t name ValidEntry Jb W X base E B atExit inBody own
    targets I bodyStop _hsp _hok hlink _hvalid hd hQ hroom hro hbody hcall
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  obtain ⟨hpro, hepi⟩ := hro
  obtain ⟨le, hle⟩ := sub_of_eq (W := W) (A := before) (p := (enter c (probeLabel name)).prog)
    (C := bfl ++ (epilogue c).prog ++ after) (by simp [W])
  have hWp : CodeAt W before.length (enter c (probeLabel name)).prog := fun k hk => by
    rw [hle.get k hk]; simp
  let Inv := FnSegInv c parts W before.length e R R' ra Q t I Jb
  let Post : MachineState → Prop := fun st => Returned ra E st ∧ SpAligned st.data ∧
    AAPCS64.Ret (stackNeed c.cfg e t) R' ra t st.data ∧ Q t st.data
  -- The prologue, with its states before its end at its addresses and not the return, and every
  -- state keeping the entry's thread pointer and UNKNOWN bytes (`ProDesc`, by `enter_states`).
  have hP := ((enterAt c Rs hle hroom hcall).strengthen
    (P := fun st => (st.pc ≠ W.toExecutable.addrOf base → ¬Returned ra E st) ∧
      (st.pc ≠ W.toExecutable.addrOf base →
        ∃ n < (enter c).prog.length, st.pc = W.toExecutable.addrOf (before.length + n)) ∧
      EnterKeeps t st.data)
    fun tr st hr => by
      refine ⟨hpro tr st hr, fun hne => enter_at c Rs hWp hroom hcall hr hne, ?_⟩
      obtain ⟨-, -, -, h⟩ := enter_states c Rs hWp hroom hcall
        (fun _ h => by rw [enter_length] at h; exact h) hr
      exact ⟨h.2.2.1, h.2.2.2.2.1⟩).withPost
  -- The epilogue at each exit.
  have hX : ∀ j ∈ exits c parts, ∀ s, FrameInv c.cfg e R' ra t s → Q t s →
      Guarantee machine Rs X (Returned ra E) (EpiState c W before.length j ra E) Post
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
    refine (exitAt c Rs hll hk hs (hepi j hj s hs)).weaken (fun st h => h) ?_
    rintro st _ ⟨hr, hsa, ⟨hsp, hsaved, -, hm⟩, hmem, hag⟩
    exact ⟨hr, hsa, ⟨hsp, hsaved, hm⟩, hQ _ _ (Clobbers.agreeOn_of_agree hd hag) hmem hq⟩
  -- The body, then the epilogue at its first exit.
  have hBE : ∀ s, FrameInv c.cfg e R ra t s → SameArgs t s → EnterKeeps t s →
      Guarantee machine Rs X (Returned ra E) Inv Post ⟨s, W.toExecutable.addrOf base⟩ := by
    intro s hs ha hk
    refine (Guarantee.seq (hbody s hs ha hk) (S₂ := Returned ra E) (J := fun _ u => Inv u)
      (Q₂ := fun _ u => Post u) ?_ fun _ _ h hr => h (.inr hr)).weaken ?_ ?_
    · rintro ⟨md, pc⟩ - - ⟨⟨⟨j, hj, hpc⟩, -⟩, hs', hq⟩
      simp only at hpc
      subst hpc
      exact (hX j hj md hs' hq).weaken (fun _ h => .inr (.inr ⟨j, hj, md, hs', hq, h⟩))
        fun _ _ h => h
    · intro u h
      rcases h with ⟨hsa, hI, hJ⟩ | ⟨_, -, -, h⟩
      · exact .inr (.inl ⟨s, hs, ha, hsa, hI, hJ⟩)
      · exact h
    · intro _ _ h
      obtain ⟨_, -, -, h⟩ := h
      exact h
  refine ⟨?_, ?_⟩
  · refine (Guarantee.seq hP (S₂ := Returned ra E) (J := fun _ u => Inv u)
      (Q₂ := fun _ u => Post u) ?_ fun _ h hn => h.1.2.1 hn).weaken ?_ ?_
    · rintro ⟨md, pc⟩ hpc ⟨⟨-, -, -, hk⟩, -⟩ ⟨hs, ha⟩
      simp only at hpc
      subst hpc
      exact hBE md hs ha hk
    · intro u h
      rcases h with ⟨⟨hsa, -, hn, hk⟩, hpost⟩ | ⟨_, -, -, h⟩
      · -- A state at the prologue's end is the body's first.
        by_cases hpc : u.pc = W.toExecutable.addrOf base
        · obtain ⟨hs, ha⟩ := hpost hpc
          obtain ⟨md, pc⟩ := u
          simp only at hpc
          subst hpc
          exact (hBE md hs ha hk).safe.inv [] _ .refl
        · exact .inl ⟨hsa, hn hpc⟩
      · exact h
    · intro _ _ h
      obtain ⟨_, -, -, h⟩ := h
      exact h
  · -- The trace decomposition, with each phase's invariant on its part.
    intro tr u hr
    have hpro : ∀ tr' u',
        VerifiedAsm.Reach machine Rs X (fun st => st.pc = W.toExecutable.addrOf base)
        ⟨t, W.toExecutable.addrOf before.length⟩ tr' u' →
        u'.pc ≠ W.toExecutable.addrOf base → ProState c W before.length u' :=
      fun tr' u' h hne => by
        obtain ⟨⟨hsa, -, hn, -⟩, -⟩ := hP.safe.inv _ _ h
        exact ⟨hsa, hn hne⟩
    have hprosrc : ∀ tr' u', VerifiedAsm.Reach machine Rs X
        (fun st => st.pc = W.toExecutable.addrOf base)
        ⟨t, W.toExecutable.addrOf before.length⟩ tr' u' →
        ∀ p ∈ tr', ProState c W before.length p.1 := fun tr' u' h p hp => by
      obtain ⟨_, hr', hn⟩ := h.mem_src p hp
      exact hpro _ _ hr' hn
    rcases hr.splitFirst (S₁ := fun st => st.pc = W.toExecutable.addrOf base) with
      ⟨h, hne⟩ | ⟨tr₁, ⟨md, pc⟩, tr₂, rfl, h₁, hm, h₂⟩
    · exact .inl ⟨h, hprosrc _ _ h, hpro _ _ h hne, hne⟩
    · simp only at hm
      subst hm
      obtain ⟨hs, ha⟩ := hP.safe.post _ _ h₁ rfl
      obtain ⟨⟨-, -, -, hk⟩, -⟩ := hP.safe.inv _ _ h₁
      have hB := hbody md hs ha hk
      have hbsrc : ∀ tr' u',
          VerifiedAsm.Reach machine Rs X bodyStop ⟨md, W.toExecutable.addrOf base⟩
          tr' u' → ∀ p ∈ tr', SpAligned p.1.data ∧ I p.1 ∧ Jb md p.1 := fun tr' u' h p hp => by
        obtain ⟨_, hr', -⟩ := h.mem_src p hp
        exact hB.safe.inv _ _ hr'
      refine .inr ⟨tr₁, _, tr₂, rfl, h₁,
        enter_count c Rs hWp hroom hcall h₁ rfl,
        hprosrc _ _ h₁, rfl, hs, ha, ?_⟩
      rcases h₂.splitFirst (S₁ := bodyStop) with ⟨h, hne⟩ | ⟨tr₂', m', tr₃, rfl, h₂', hm', h₃⟩
      · exact .inl ⟨h, hbsrc _ _ h, hB.safe.inv _ _ h, hne⟩
      · obtain ⟨⟨⟨j, hj, hpc⟩, hsp⟩, hs', hq⟩ := hB.safe.post _ _ h₂' hm'
        obtain ⟨md', pc'⟩ := m'
        simp only at hpc
        subst hpc
        have hE := hX j hj md' hs' hq
        refine .inr ⟨tr₂', _, tr₃, rfl, h₂', hbsrc _ _ h₂', hB.safe.inv _ _ h₂', hs', hq, j, hj,
          rfl, hsp, h₃, fun p hp => ?_, hE.safe.inv _ _ h₃⟩
        obtain ⟨_, hr', -⟩ := h₃.mem_src p hp
        exact hE.safe.inv _ _ hr'

/-- **The function's trace-level contract** (`FunctionContractP`): `functionPK_correct` with a
body premise that does not use what the prologue keeps. -/
theorem functionP_correct [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) :
    FunctionContractP c parts := by
  intro before fl after _ Rs e R R' ra Q d t name ValidEntry Jb W X base E B atExit inBody own
    targets I bodyStop hsp hok hlink hvalid hd hQ hroom hro hbody hcall
  exact functionPK_correct c parts before fl after Rs e R R' ra Q d t name ValidEntry Jb
    hsp hok hlink hvalid hd hQ hroom hro (fun s hs ha _ => hbody s hs ha) hcall

/-! ## Returning once -/

/-- **A frame with a positive size moves `sp`**: the body's `sp` is not the entry's. -/
theorem bodySp_ne {cfg : FrameConfig} {E : BitVec 64} (hN : 0 < (geometry cfg).N)
    (hroom : (geometry cfg).N ≤ E.toNat) : (geometry cfg).bodySp E ≠ E := fun h => by
  have h1 := congrArg BitVec.toNat h
  have h2 := cfg.bodyFromE_add (E := E.toNat) (by simpa using hroom)
  have h3 : (geometry cfg).bodySp E = .ofNat 64 (cfg.bodyFromE E.toNat) := rfl
  rw [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := E.isLt; omega)] at h1
  simp only [geometry_N] at hN
  omega

/-- **The activation returns once, from the code's addresses** (`ReturnsOnce`, a premise of
`FunctionContractP`), for a frame with a positive size (`N`, so the body's `sp` is not the
entry's) when the return address `ra` is none of the prologue's addresses and none of an
epilogue's past its first. The two phases are covered separately. The prologue's states come
from its run (`enter_at`, from the entry `t` with room and `AAPCS64.Call`): each is at one of
the prologue's instructions, the probe loop's repeatedly, one per iteration (a prologue whose
body area `A_b` is 64 KiB or more loops, so it does not fall through; the cutoff is on `A_b`,
not on the whole descent). The epilogue falls through (`Reach.falls`),
so each of its states is at one of its addresses, the next after each transition; its first
state, at an exit with `sp` at the body's, is not the return whatever its address. So `ra` may
be an exit's address: a recursive call `bl f` right before an epilogue. -/
theorem ReturnsOnce.of_frame (c : CheckedFrameConfig) (parts : List FnPart)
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
    ReturnsOnce c parts (before ++ (fl ++ after)) before.length Rs
      (before ++ (fl ++ after)).toExecutable e R' ra t := by
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  have hW : CodeAt (before ++ (((enter c (probeLabel name)).prog ++
      (bfl ++ (epilogue c).prog)) ++ after)) before.length (enter c (probeLabel name)).prog := by
    have := CodeAt.mid before (enter c (probeLabel name)).prog ((bfl ++ (epilogue c).prog) ++ after)
    simpa using this
  refine ⟨fun tr u hr hne hret => ?_, fun j hj s hs tr u hr hret => ?_⟩
  · obtain ⟨n, hn, hpc⟩ := enter_at c Rs hW hroom hcall hr hne
    exact hpro _ hn (hret.1.symm.trans hpc)
  · obtain ⟨A, C, hW, hA⟩ := exit_split (before := before) (after := after)
      (lbl := probeLabel name) hb hj
    obtain ⟨ll, hll⟩ := sub_of_eq (A := A) (p := (leave c).prog) (C := [retInstr] ++ C) hW
    rw [hA] at hll
    obtain ⟨hlen, hpc⟩ := Reach.falls Rs (leave_falls c) hll.get (fun _ h => h) rfl hr
    rcases Nat.eq_zero_or_pos tr.length with h0 | hpos
    · -- The epilogue's first state is at the body's `sp`.
      obtain rfl := List.length_eq_zero_iff.mp h0
      obtain rfl := hr.nil_eq
      exact bodySp_ne hN (Nat.le_trans (by omega) hs.2.1) (hs.2.2.1.symm.trans hret.2)
    · exact hepi j hj _ hpos hlen (hret.1.symm.trans hpc)

/-! ## Callees -/

/-- **A callee's contract from a guarantee to its return**: a raw-run guarantee from each entry
to the first `Returned ret B` state, under which no state before it is an enclosing `Stop` state
(`hStop`), is the callee's `CalleeContractP` for that `Stop` (`Guarantee.stopOr`). A function's
`FunctionContractP` is such a guarantee, with `ra := ret`, `E := B`. Like `CalleeContractP`, it is
total over `Called` entries: a function's guarantee holds from every entry in `AAPCS64.Call`. -/
theorem CalleeContractP.of_guarantee [PACFunction] {Rs : SymbolResolver} {X : Executable}
    {a ret : Int64} {B : BitVec 64} {e : Nat}
    {args : List UInt8} {Rc Rc' : Mem 64 → Prop} {Stop Keep Own : MachineState → Prop}
    {Reach : MachineData → MachineData → Prop} {Pre : MachineData → Prop}
    {Mres : MachineData → MachineData → Prop}
    (h : ∀ s, Pre s → ∀ t', Called a ret s ⟨t', a⟩ → Reach s t' →
      AAPCS64.Call e (Eq (args.At t'.regs.SP.toBitVec) ⋆ Rc) ret t' →
      Guarantee machine Rs X (Returned ret B)
        (fun u => Keep u ∧ StaysOut Own ret B u ∧ SpAligned u.data)
        (fun st => Returned ret B st ∧ SpAligned st.data ∧
          AAPCS64.Ret e (Owned args.length t'.regs.SP.toBitVec ⋆ Rc') ret t' st.data ∧
          Mres t' st.data)
        ⟨t', a⟩)
    (hStop : ∀ s, Pre s → ∀ t', Called a ret s ⟨t', a⟩ → Reach s t' →
      AAPCS64.Call e (Eq (args.At t'.regs.SP.toBitVec) ⋆ Rc) ret t' →
      ∀ tr u, VerifiedAsm.Reach machine Rs X (Returned ret B) ⟨t', a⟩ tr u →
        ¬Returned ret B u → ¬Stop u) :
    CalleeContractP Rs X a ret B e args Rc Rc' Stop Keep Own Reach Pre Mres :=
  fun s hs t' hc hr ha => (h s hs t' hc hr ha).stopOr (hStop s hs t' hc hr ha)

end AArch64Asm.Frame
