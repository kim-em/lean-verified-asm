/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Falls
public import AArch64Asm.Frame.Proof.DynFrame
public import AArch64Asm.Frame.Proof.Function

/-!
# The states of a dynamic-area part

Milestone 21, step 21.5b: an invariant at every state of a part's run, from the run in the
part's own executable and one fact per opcode.

`FunctionContractD` asks the body for `BodyInvD` at every state of its run, inside the
dynamic-area parts too: an allocation's probe-and-descend loop, its trap path, a release. At such
a state `BodyInvD` reduces to the unwind cells (`UnwindCells`, in memory only): `x29` is the frame
pointer throughout, a dynamic frame has a record, and the parts hold no call and no `br`
(`bodyInvD_of_cells`, in `AArch64Asm.Frame.Proof.DynBody`), and `sp` within the reservation
(`InReserve`). So what is needed at each state is that memory is as at the part's start, and a
bound on `sp`.

**The design.** That is a fact about the opcodes, not about the run's shape: `keepsMemOp` lists
the operations the parts use that leave memory alone, `interp_of_keepsMem` proves it once for
each, and `interp_of_store` covers the one store a part may end with (`mark`'s `stur`;
`MemShape`). `always_of_part_inv` then lifts a run of the part in its own executable, as its
`FragmentSpec` or trap theorem already gives it, to a run of the unit with an invariant `I` at
every state: in the part's own executable a step from outside the part changes nothing, so the
lifted run's states are the part's, each at a directive whose step keeps memory, and no
description of the states is needed. The descent loop and the trap path are covered with the
rest, with no induction over the run.

The alternative, per-state lemmas like `enter_states` (`AArch64Asm.Frame.Proof.EnterStates`) for
each part, would restate every run lemma's case analysis (the loop's iterations, the fits and
traps paths) with the invariant threaded through (the prologue's alone take about 2000
lines) for each of `dynAlloc`, `alloca` and `release`, and again for any part added later; the
per-opcode facts serve every part whose code keeps memory, register-only code parts included.
What they do not give is a state's registers mid-run: `sp` within the loop, which `BodyInvD`
asks to be within the reservation. `always_of_part_inv` carries a step invariant `J` of the
part's own executable for that, kept step by step: `sp` as at the start for the parts that keep
it, a table by index for an allocation's descent (`AArch64Asm.Frame.Proof.DynSteps`).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

/-! ## Instructions that keep memory -/

/-- **The operations of the dynamic-area parts that leave memory alone**: the arithmetic
(`add`, `sub`, `subs`, `and`, `ubfm`), the moves (`movz`, `movk`), the branches (`b.cond`,
`cbz`, `cbnz`), the trap (`brk`) and the loads (`ldr` from an address, `ldur`). -/
def keepsMemOp {w : RegWidth} : Operation w → Bool
  | .ADD_e .. | .SUB_e .. | .SUBS_e .. | .AND_i .. | .UBFM .. | .MOVZ .. | .MOVK .. => true
  | .B_cond .. | .CBZ .. | .CBNZ .. | .BRK .. => true
  | .LDR _ (.addr _) | .LDUR .. => true
  | _ => false

/-- A directive that keeps memory: a label, or an instruction whose operation is `keepsMemOp`. -/
def keepsMemB : Directive → Bool
  | .instr i => keepsMemOp i.operation
  | .label _ => true
  | _ => false

namespace Nexts

variable {P : MachineState → Prop}

/-- A load hands its continuation the state it started from (a device load never completes). -/
theorem load_self {s : MachineData} {addr : BitVec 64} {w : MemWidth}
    {ret : w.type → MachineData → Effects} (h : ∀ v, Nexts P (ret v s)) :
    Nexts P (s.load addr w ret) := by
  unfold MachineData.load
  refine access (fun _ _ h => read h) ?_
  split
  · exact h _
  · split
    · exact readBytes (fun _ => h _) _ _
    · exact deviceView fun _ => reject (by simp [IsReject])

theorem eval_dmem [Kraken.Labels] [SymbolResolver] (mem : AddrExpr) (s : MachineData)
    (q : Std.Rco Int64) : (mem.eval s q).2.dmem = s.dmem := by
  rcases mem with ⟨_, ⟨⟨_, _ | _⟩⟩ | _⟩ <;> simp [AddrExpr.eval]

/-- **A load from an address keeps memory**: its continuation's state has the memory it started
with (a writeback changes a register only). -/
theorem interpLoad_mem [Kraken.Labels] [SymbolResolver] {w : MemWidth} {mem : AddrExpr}
    {s : MachineData} {q : Std.Rco Int64} {ret : w.type → MachineData → Effects}
    (h : ∀ v s', s'.dmem = s.dmem → Nexts P (ret v s')) : Nexts P (mem.interpLoad s q ret) := by
  unfold AddrExpr.interpLoad
  refine checkSPAlignment ?_
  have he := eval_dmem mem s q
  generalize mem.eval s q = e at he
  obtain ⟨addr, s'⟩ := e
  exact load_self fun v => h v s' he

theorem unscaledCheckSPAlignment {mem : UnscaledAddrExpr} {s : MachineData}
    {ok : Unit → Effects} (h : Nexts P (ok ())) : Nexts P (mem.checkSPAlignment s ok) := by
  unfold UnscaledAddrExpr.checkSPAlignment
  split
  · split
    · exact reject (by simp [IsReject])
    · exact h
  · exact h

/-- An unscaled load keeps memory. -/
theorem unscaledLoad_mem [Kraken.Labels] [SymbolResolver] {w : MemWidth} {mem : UnscaledAddrExpr}
    {s : MachineData} {q : Std.Rco Int64} {ret : w.type → MachineData → Effects}
    (h : ∀ v, Nexts P (ret v s)) : Nexts P (mem.interpLoad s q ret) :=
  unscaledCheckSPAlignment (load_self h)

/-- An unscaled store continues only through its continuation. -/
theorem unscaledStore [Kraken.Labels] [SymbolResolver] {w : MemWidth} {mem : UnscaledAddrExpr}
    {s : MachineData} {q : Std.Rco Int64} {v : w.type} {ret : MachineData → Effects}
    (h : ∀ s', Nexts P (ret s')) : Nexts P (mem.interpStore s q v ret) :=
  unscaledCheckSPAlignment (store h)

/-- **A directive that keeps memory** continues, through `next` or a branch, only to states
with the memory it started with. -/
theorem interp_of_keepsMem [Kraken.Labels] [SymbolResolver] {d : Directive}
    (hd : keepsMemB d = true) {s : MachineData} {q : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (hn : ∀ s', s'.dmem = s.dmem → Nexts P (next s'))
    (hj : ∀ a s', s'.dmem = s.dmem → Nexts P (jmp a s')) :
    Nexts P (Directive.interp d s q next jmp) := by
  cases d with
  | instr i =>
    obtain ⟨w, op⟩ := i
    simp only [Directive.interp, Instr.interp]
    refine Nexts.exec ?_
    cases op <;> simp only [keepsMemB, keepsMemOp, Bool.false_eq_true] at hd <;>
      simp only [Operation.interp, MachineData.setRegOrSp, MachineData.setRegOrZr]
    case LDR =>
      rename_i src _
      cases src with
      | addr a => exact interpLoad_mem fun _ s' hs => hn _ hs
      | lit l => simp at hd
    case LDUR => exact unscaledLoad_mem fun _ => hn _ rfl
    case BRK => exact reject (by simp [IsReject])
    all_goals first
      | exact hn _ rfl
      | (split <;> first | exact hj _ _ rfl | exact hn _ rfl)
  | label => exact hn _ rfl
  | _ => simp [keepsMemB] at hd

/-- A store, from an address or unscaled, continues only through `next`. -/
theorem interp_of_store [Kraken.Labels] [SymbolResolver] {d : Directive}
    (hd : (∃ r m, d = .instr ⟨.W64, .STR r (m : AddrExpr)⟩) ∨
      ∃ r m, d = .instr ⟨.W64, .STUR r (m : UnscaledAddrExpr)⟩)
    {s : MachineData} {q : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (hn : ∀ s', Nexts P (next s')) : Nexts P (Directive.interp d s q next jmp) := by
  rcases hd with ⟨r, m, rfl⟩ | ⟨r, m, rfl⟩
  · simp only [Directive.interp, Instr.interp]
    exact Nexts.exec (by simp only [Operation.interp]; exact interpStore hn)
  · simp only [Directive.interp, Instr.interp]
    exact Nexts.exec (by simp only [Operation.interp]; exact unscaledStore hn)

end Nexts

/-! ## Parts that keep memory -/

/-- The directive is a store of a register, from an address or unscaled. -/
def IsStore (d : Directive) : Prop :=
  (∃ r m, d = .instr ⟨.W64, .STR r (m : AddrExpr)⟩) ∨
    ∃ r m, d = .instr ⟨.W64, .STUR r (m : UnscaledAddrExpr)⟩

/-- **The memory shape of a part**: each of its directives keeps memory (`keepsMemB`), but the
last, which may be a store (a mark's). -/
def MemShape (p : Code) : Prop :=
  ∀ j d, p[j]? = some d → keepsMemB d = true ∨ (j + 1 = p.length ∧ IsStore d)

theorem MemShape.of_all {p : Code} (h : p.all keepsMemB = true) : MemShape p :=
  fun _ _ hd => .inl (List.all_eq_true.mp h _ (List.mem_of_getElem? hd))

/-- **A store after code that keeps memory.** -/
theorem MemShape.snoc_store {p : Code} {d : Directive} (h : p.all keepsMemB = true)
    (hd : IsStore d) : MemShape (p ++ [d]) := by
  intro j d' hj
  by_cases hlt : j < p.length
  · rw [List.getElem?_append_left hlt] at hj
    exact .inl (List.all_eq_true.mp h _ (List.mem_of_getElem? hj))
  · rw [List.getElem?_append_right (by omega)] at hj
    have hj' : j - p.length = 0 := by
      rcases Nat.lt_or_ge (j - p.length) 1 with h1 | h1
      · omega
      · simp [List.getElem?_eq_none (show [d].length ≤ j - p.length by simpa using h1)] at hj
    rw [hj'] at hj
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    exact .inr ⟨by simp; omega, hd⟩

/-- **A step is inert, or at a directive of positive size.** -/
theorem effOf_cases {p : Code} [l : WellFormedLayout p] (R : SymbolResolver)
    (st : MachineState) :
    effOf (Executable.withResolver p.toExecutable R) st = .done st ∨
      ∃ j d, p[j]? = some d ∧ 0 < l.size j ∧ st.pc = p.toExecutable.addrOf j := by
  by_cases h : ∃ c ∈ p.toExecutable.directivesAtAddress st.pc, 0 < c.size
  · obtain ⟨c, hc, hpos⟩ := h
    obtain ⟨i, rfl, hi⟩ := Kraken.Program.mem_directivesAtAddress p hc
    exact .inr ⟨i, _, List.getElem?_eq_getElem i.isLt, hpos, hi.symm⟩
  · refine .inl (effOf_inert R st ⟨_, (List.append_nil _).symm, fun c hc => ?_⟩)
    exact Nat.eq_zero_of_not_pos fun hp => h ⟨c, hc, hp⟩

/-- The end of a program is not one of its addresses. -/
theorem not_containsAddr_end (p : Code) [l : WellFormedLayout p] :
    ¬ Kraken.Program.ContainsAddr p (p.toExecutable.addrOf p.length) := by
  rintro ⟨off, hoff, he⟩
  have hsz : p.toExecutable.sizeBefore p.length = Kraken.Program.size p := by
    rw [← Kraken.Program.map_size_toExecutable_eq]
    simp [Kraken.Executable.sizeBefore, List.take_of_length_le, Kraken.Layout.apply]
  have hno := l.no_overflow
  have he' : (Int64.ofNat (p.toExecutable.sizeBefore p.length) : Int64) = Int64.ofNat off := by
    have : p.toExecutable.startAddr = l.start := rfl
    rw [Kraken.Executable.addrOf, this] at he
    exact (Int64.add_right_inj _).mp he
  rw [hsz] at he'
  have := congrArg (fun x : Int64 => x.toBitVec.toNat) he'
  simp at this
  omega

/-- **A step of a part with its memory shape**: every next state has the memory the step started
with, or is at the part's end. -/
theorem nexts_memShape {p : Code} [l : WellFormedLayout p] (R : SymbolResolver)
    (hp : MemShape p) (st : MachineState) :
    Nexts (fun st' => st'.data.dmem = st.data.dmem ∨ st'.pc = p.toExecutable.addrOf p.length)
      (effOf (Executable.withResolver p.toExecutable R) st) := by
  rcases effOf_cases (p := p) R st with h | ⟨j, d, hd, hpos, hpc⟩
  · rw [h]; exact Nexts.done (.inl rfl)
  · obtain ⟨s, pc⟩ := st
    dsimp only at hpc
    subst hpc
    rw [effOf_at_withResolver R hd hpos s]
    rcases hp j d hd with hk | ⟨hj, hs⟩
    · exact @Nexts.interp_of_keepsMem _ p.toExecutable.labels R d hk _ _ _ _
        (fun _ h => Nexts.done (.inl h)) (fun _ _ h => Nexts.done (.inl h))
    · exact @Nexts.interp_of_store _ p.toExecutable.labels R d hs _ _ _ _
        fun _ => Nexts.done (.inr (by rw [hj]))

/-- **The part's step invariant**: memory as at the part's start `m`, or the part's end. -/
abbrev PartInv (p : Code) [Layout p] (m : DataMem) (st : MachineState) : Prop :=
  st.data.dmem = m ∨ st.pc = p.toExecutable.addrOf p.length

/-- **The invariant is kept by every step** of the part's own executable. -/
theorem step1_partInv {p : Code} [l : WellFormedLayout p] (R : SymbolResolver)
    (hp : MemShape p) {m : DataMem} {st : MachineState} (hJ : PartInv p m st)
    {P : MachineState → Prop} (h : step1 (Executable.withResolver p.toExecutable R) st P) :
    step1 (Executable.withResolver p.toExecutable R) st (fun st' => P st' ∧ PartInv p m st') := by
  change (effOf _ st).All _ at h ⊢
  rcases hJ with hJ | hJ
  · rw [all_iff_resolvesTo] at h ⊢
    intro ls o hr
    obtain ⟨st', rfl, hP⟩ := h ls o hr
    refine ⟨st', rfl, hP, ?_⟩
    rcases nexts_memShape R hp st ls st' hr with h' | h'
    · exact .inl (h'.trans hJ)
    · exact .inr h'
  · have hin : effOf (Executable.withResolver p.toExecutable R) st = .done st :=
      effOf_inert R st (zeroSizePrefix_nil_of_not_containsAddr
        (by rw [hJ]; exact not_containsAddr_end p))
    rw [hin] at h ⊢
    exact ⟨h, .inr hJ⟩

/-- A directive of positive size, before the end, is not at the end's address. -/
theorem addrOf_ne_end {p : Code} [l : WellFormedLayout p] {j : Nat} {d : Directive}
    (hd : p[j]? = some d) (hpos : 0 < l.size j) :
    p.toExecutable.addrOf j ≠ p.toExecutable.addrOf p.length := by
  have hlt : j < p.length := (List.getElem?_eq_some_iff.mp hd).1
  have := addrOf_ne_of_pos (n := p.length - j) hd hpos (by omega)
  rw [show j + (p.length - j) = p.length by omega] at this
  exact fun h => this h.symm

/-- Two step facts at once. -/
theorem step1_and {X : Executable} {st : MachineState} {P P' : MachineState → Prop}
    (h : step1 X st P) (h' : step1 X st P') : step1 X st (fun st' => P st' ∧ P' st') := by
  change (effOf X st).All _ at h h' ⊢
  rw [all_iff_resolvesTo] at h h' ⊢
  intro ls o hr
  obtain ⟨st', rfl, hP⟩ := h ls o hr
  obtain ⟨st'', he, hP'⟩ := h' ls _ hr
  cases he
  exact ⟨st', rfl, hP, hP'⟩

/-- **A part's run in the unit, with an invariant at every state, and a step invariant of the
part's own** (the design of step 21.5b's part lemmas). A run of the label-closed, resolver-free
part `p` (in its own executable, as a `FragmentSpec` or a trap theorem gives it), placed in `W`
at index `k` and linked against any resolver, is a run of `W` with `I` at every state and no
stop before it ends, given `I` and no stop at each state where it takes a step (`hI`: at a
directive `d` of `p` of positive size, from which a step exists, with memory as at the start: by
`MemShape p`, every step but a final store keeps memory; and in `J`), and the continuation from
its end (`hk`). `J` is a property of the part's own states that its steps keep (`hJ`), such as
`sp`'s value at each index: a register fact the memory shape does not give. In the part's own
executable a step outside it changes nothing, so the invariant needs no description of the
run's states beyond `J`: the descent loop and the trap path are covered with the rest. -/
theorem always_of_part_inv {p W : Code} {lp : WellFormedLayout p} {lW : Layout W} {k : Nat}
    (hsub : Sub p W k) (hcl : alignedMachine.Closed p) (hfree : resolverFreeB p = true)
    (R : SymbolResolver) (hp : MemShape p) {I stop Q post J : MachineState → Prop}
    {s : MachineData}
    (h : Eventually (alignedStep p.toExecutable) post ⟨s, p.toExecutable.addrOf 0⟩)
    (hJ0 : J ⟨s, p.toExecutable.addrOf 0⟩)
    (hJ : ∀ j d (u : MachineData), p[j]? = some d → 0 < lp.size j → u.dmem = s.dmem →
      SpAligned u → J ⟨u, p.toExecutable.addrOf j⟩ → ∀ P,
      step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
        ⟨u, p.toExecutable.addrOf j⟩ P →
      step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
        ⟨u, p.toExecutable.addrOf j⟩ J)
    (hI : ∀ j d (u : MachineData), p[j]? = some d → 0 < lp.size j → u.dmem = s.dmem →
      J ⟨u, p.toExecutable.addrOf j⟩ →
      (∃ P, alignedStep p.toExecutable ⟨u, p.toExecutable.addrOf j⟩ P) →
      I ⟨u, W.toExecutable.addrOf (k + j)⟩ ∧ ¬ stop ⟨u, W.toExecutable.addrOf (k + j)⟩)
    (hk : ∀ st, post st → J st →
      (st.data.dmem = s.dmem ∨ st.pc = W.toExecutable.addrOf (k + p.length)) →
      Always I (gstepUntil alignedMachine SpAligned (Executable.withResolver W.toExecutable R)
        stop) Q st) :
    Always I (gstepUntil alignedMachine SpAligned (Executable.withResolver W.toExecutable R) stop)
      Q ⟨s, W.toExecutable.addrOf k⟩ := by
  have h0 : p.toExecutable.addrOf 0 = W.toExecutable.addrOf k := by
    simpa using hsub.addr 0 (Nat.zero_le _)
  have hend : p.toExecutable.addrOf p.length = W.toExecutable.addrOf (k + p.length) :=
    hsub.addr _ (Nat.le_refl _)
  rw [← h0]
  suffices H : ∀ st, Eventually (alignedStep p.toExecutable) post st → PartInv p s.dmem st →
      J st → Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver W.toExecutable R) stop) Q st from H _ h (.inl rfl) hJ0
  intro st hst
  induction hst with
  | done st hp' => exact fun hP hJs => hk st hp' hJs (hP.imp id fun h => h.trans hend)
  | step st mid hstep _ ih =>
    intro hP hJs
    obtain ⟨ha, hs1⟩ := hstep
    have hs1' : step1 (Executable.withResolver p.toExecutable
        (Executable.resolver p.toExecutable)) st mid := by
      rw [step1_withResolver_resolver]; exact hs1
    rcases effOf_cases (p := p) (Executable.resolver p.toExecutable) st with
      hin | ⟨j, d, hd, hpos, hpc⟩
    · have hm : mid st := by
        change (effOf _ st).All mid at hs1'
        rw [hin] at hs1'
        exact hs1'
      exact ih st hm hP hJs
    · have hdm : st.data.dmem = s.dmem := hP.resolve_right fun h =>
        addrOf_ne_end hd hpos (hpc.symm.trans h)
      have hJst : J ⟨st.data, p.toExecutable.addrOf j⟩ := by rw [← hpc]; exact hJs
      have hJn := hJ j d st.data hd hpos hdm ha hJst mid (by rw [← hpc]; exact hs1')
      rw [show (⟨st.data, p.toExecutable.addrOf j⟩ : MachineState) = st by rw [← hpc]] at hJn
      have hs2 := step1_and (step1_partInv _ hp hP hs1') hJn
      rw [step1_withResolver_resolver] at hs2
      have hin : Kraken.Program.ContainsAddr p st.pc := by
        rw [hpc]
        obtain ⟨pre, hpre, -⟩ := Kraken.Program.directivesAtAddress_addrOf p hd hpos
        exact Kraken.Program.containsAddr_of_mem_directivesAtAddress p
          (c := { directive := d, size := lp.size j }) (by rw [hpre]; simp) hpos
      have haW := alignedStep_of_sub hsub hcl hfree R hin ⟨ha, hs2⟩
      have hW : W.toExecutable.addrOf (k + j) = st.pc := by
        rw [hpc]
        exact (hsub.addr j (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hd).1)).symm
      obtain ⟨hIst, hns⟩ := hI j d st.data hd hpos hdm hJst
        ⟨mid, by rw [← hpc]; exact ⟨ha, hs1⟩⟩
      rw [hW] at hIst hns
      exact .step st _ ⟨hIst, hns, fun _ _ _ => ha, haW⟩ fun st' h' => ih st' h'.1.1 h'.1.2 h'.2

/-- **A part's run in the unit, with an invariant at every state**: `always_of_part_inv` with
no step invariant of the part's own. -/
theorem always_of_part {p W : Code} {lp : WellFormedLayout p} {lW : Layout W} {k : Nat}
    (hsub : Sub p W k) (hcl : alignedMachine.Closed p) (hfree : resolverFreeB p = true)
    (R : SymbolResolver) (hp : MemShape p) {I stop Q post : MachineState → Prop}
    {s : MachineData}
    (h : Eventually (alignedStep p.toExecutable) post ⟨s, p.toExecutable.addrOf 0⟩)
    (hI : ∀ j d (u : MachineData), p[j]? = some d → 0 < lp.size j → u.dmem = s.dmem →
      (∃ P, alignedStep p.toExecutable ⟨u, p.toExecutable.addrOf j⟩ P) →
      I ⟨u, W.toExecutable.addrOf (k + j)⟩ ∧ ¬ stop ⟨u, W.toExecutable.addrOf (k + j)⟩)
    (hk : ∀ st, post st →
      (st.data.dmem = s.dmem ∨ st.pc = W.toExecutable.addrOf (k + p.length)) →
      Always I (gstepUntil alignedMachine SpAligned (Executable.withResolver W.toExecutable R)
        stop) Q st) :
    Always I (gstepUntil alignedMachine SpAligned (Executable.withResolver W.toExecutable R) stop)
      Q ⟨s, W.toExecutable.addrOf k⟩ :=
  always_of_part_inv (J := fun _ => True) hsub hcl hfree R hp h trivial
    (fun _ _ _ _ _ _ _ _ _ h => all_imp h fun _ _ => trivial)
    (fun j d u hd hpos hm _ hs => hI j d u hd hpos hm hs) fun st hp' _ hm => hk st hp' hm

/-! ## The memory shapes of the dynamic parts -/

theorem keepsMem_movInto (r : XReg) (n : Nat) : (movInto r n).all keepsMemB = true := by
  unfold movInto
  split
  · rfl
  · simp only [List.all_cons, List.all_map, Bool.and_eq_true]
    exact ⟨rfl, List.all_eq_true.mpr fun _ _ => rfl⟩

theorem symFree_movInto (r : XReg) (n : Nat) : resolverFreeB (movInto r n) = true :=
  resolverFreeB_of_safe (movInto_safe r n)

/-- **An allocation keeps memory**: its checks, descent (whose probes are loads) and result. -/
theorem dynAlloc_keepsMem (size : DynSize) (k O : Nat) (lbl : String) (dst : XReg) :
    (dynAllocProg size k O lbl ++ dynResult O dst).all keepsMemB = true := by
  have hp : size.prep.all keepsMemB = true := by
    cases size
    · rfl
    · exact keepsMem_movInto _ _
  have hs : (subsOut O).all keepsMemB = true := by
    unfold subsOut; split
    · rfl
    · simp only [List.all_append, keepsMem_movInto, Bool.true_and]; rfl
  have hr : (dynResult O dst).all keepsMemB = true := by
    unfold dynResult; split
    · rfl
    · simp only [List.all_append, keepsMem_movInto, Bool.true_and]; rfl
  simp only [dynAllocProg, dynCheck, List.all_append, hp, hs, hr, Bool.true_and, Bool.and_true]
  rfl

theorem dynAlloc_symFree (size : DynSize) (k O : Nat) (lbl : String) (dst : XReg) :
    resolverFreeB (dynAllocProg size k O lbl ++ dynResult O dst) = true := by
  have hp : resolverFreeB size.prep = true := by
    cases size
    · rfl
    · exact symFree_movInto _ _
  have hs : resolverFreeB (subsOut O) = true := resolverFreeB_of_safe (subsOut_safe O)
  have hr : resolverFreeB (dynResult O dst) = true :=
    resolverFreeB_of_safe (dynResult_safe O dst)
  simp only [resolverFreeB] at hp hs hr ⊢
  simp only [dynAllocProg, dynCheck, List.all_append, hp, hs, hr, Bool.true_and, Bool.and_true]
  rfl

theorem loadMark_keepsMem (m : Nat) : (loadMark m).all keepsMemB = true := by
  unfold loadMark; split
  · rfl
  · simp only [fpBelowX17, List.all_append, keepsMem_movInto, Bool.true_and]; rfl

/-- **A release keeps memory**: it loads the mark, compares, branches, traps or moves `sp`. -/
theorem releaseProg_keepsMem (m : Nat) (lbl : String) :
    (releaseProg m lbl).all keepsMemB = true := by
  simp only [releaseProg, List.all_append, loadMark_keepsMem, Bool.true_and]; rfl

theorem releaseProg_symFree (m : Nat) (lbl : String) :
    resolverFreeB (releaseProg m lbl) = true := by
  have h := resolverFreeB_of_safe (loadMark_safe m)
  simp only [resolverFreeB] at h ⊢
  simp only [releaseProg, List.all_append, h, Bool.true_and]; rfl

/-- **A mark keeps memory but for its last instruction**, the store of the mark. -/
theorem markProg_memShape (m : Nat) : MemShape (markProg m) := by
  unfold markProg storeMark; split
  · exact MemShape.snoc_store (p := [addImm (xs .X16) spReg 0]) rfl (.inr ⟨_, _, rfl⟩)
  · rw [← List.cons_append]
    refine MemShape.snoc_store ?_ (.inl ⟨_, _, rfl⟩)
    simp only [fpBelowX17, List.all_cons, List.all_append, keepsMem_movInto]; rfl

theorem markProg_symFree (m : Nat) : resolverFreeB (markProg m) = true :=
  resolverFreeB_of_safe (markProg_safe m)

/-- **No aligned step at a trap**: `brk` stops the machine. -/
theorem not_alignedStep_trap {p : Code} [l : WellFormedLayout p] {j : Nat}
    (hd : p[j]? = some trapInstr) (u : MachineData) {P : MachineState → Prop} :
    ¬ alignedStep p.toExecutable ⟨u, p.toExecutable.addrOf j⟩ P := by
  rintro ⟨-, h⟩
  rw [← step1_withResolver_resolver] at h
  exact AArch64Asm.Step.brk_stuck _ (imm := Builtin.trapImm) hd u P h


end AArch64Asm.Frame
