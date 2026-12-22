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
it, a table by index for an allocation's descent (`AArch64Asm.Frame.Proof.DynSteps`). It also
lifts each state's step, so a per-opcode step fact of the part's own executable (the caller's
guard's step shape, step 21.6) holds of the unit's step there.

**`x29`** (`FpShape`): every directive of the parts keeps `x29` (`keepsFpOp`, the stores
included: a `str` whose base is not `x29`, an `stur`), so `x29` is the frame pointer at every
state of a part (`step1_fpInv`).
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
  | .LDR _ (.addr _) | .LDUR .. | .LDP .. => true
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
    case LDP =>
      exact checkSPAlignment (load_self fun _ => load_self fun _ => hn _ (eval_dmem _ s q))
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

/-- **A state of a part's own run is at one of its indices**: in the part's own executable a
state outside the part does not move, so a run that ends (`Eventually`) at an index of the part
(`hpost`) is at one at every state. -/
theorem eventually_pc {p : Code} [lp : WellFormedLayout p] {post : MachineState → Prop}
    (hpost : ∀ st, post st → ∃ j ≤ p.length, st.pc = p.toExecutable.addrOf j)
    {st : MachineState} (h : Eventually (alignedStep p.toExecutable) post st) :
    ∃ j ≤ p.length, st.pc = p.toExecutable.addrOf j := by
  induction h with
  | done st hp => exact hpost st hp
  | step st mid hstep _ ih =>
    rcases effOf_cases (p := p) (Executable.resolver p.toExecutable) st with
      hin | ⟨j, d, hd, -, hpc⟩
    · have hs1' : step1 (Executable.withResolver p.toExecutable
          (Executable.resolver p.toExecutable)) st mid := by
        rw [step1_withResolver_resolver]; exact hstep.2
      have hm : mid st := by
        change (effOf _ st).All mid at hs1'
        rw [hin] at hs1'
        exact hs1'
      exact ih st hm
    · exact ⟨j, Nat.le_of_lt (List.getElem?_eq_some_iff.mp hd).1, hpc⟩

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
run's states beyond `J`: the descent loop and the trap path are covered with the rest. Where
the run ends at an index of the part (`hpost`), `hI` is also given the lifting of the state's
step: every property of its next states in the part's own executable (such as the caller's
guard's `SpOrProbe`, `AArch64Asm.Frame.Proof.GuardStep`) holds of the unit's, each also at an
index of the part, or its end (`eventually_pc`), in `J`. -/
theorem always_of_part_inv {p W : Code} {lp : WellFormedLayout p} {lW : Layout W} {k : Nat}
    (hsub : Sub p W k) (hcl : alignedMachine.Closed p) (hfree : resolverFreeB p = true)
    (R : SymbolResolver) (hp : MemShape p) {I stop Q post J : MachineState → Prop}
    {s : MachineData}
    (h : Eventually (alignedStep p.toExecutable) post ⟨s, p.toExecutable.addrOf 0⟩)
    (hpost : ∀ st, post st → ∃ j ≤ p.length, st.pc = p.toExecutable.addrOf j)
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
      (∀ P, step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
          ⟨u, p.toExecutable.addrOf j⟩ P →
        step1 (Executable.withResolver W.toExecutable R) ⟨u, W.toExecutable.addrOf (k + j)⟩
          (fun st' => ((∃ j' ≤ p.length, st'.pc = W.toExecutable.addrOf (k + j')) ∧ J st') ∧
            P st')) →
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
  | step st mid hstep hst' ih =>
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
      have hs2w := step1_and (step1_partInv _ hp hP hs1') hJn
      have hs2 := hs2w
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
      have hctl : ∀ P', step1 (Executable.withResolver p.toExecutable
            (Executable.resolver p.toExecutable)) ⟨st.data, p.toExecutable.addrOf j⟩ P' →
          step1 (Executable.withResolver W.toExecutable R)
            ⟨st.data, W.toExecutable.addrOf (k + j)⟩
            (fun st' => ((∃ j' ≤ p.length, st'.pc = W.toExecutable.addrOf (k + j')) ∧ J st') ∧
              P' st') := by
        intro P' hP'
        rw [show (⟨st.data, p.toExecutable.addrOf j⟩ : MachineState) = st by rw [← hpc]] at hP'
        have hs3 := step1_and hs2w hP'
        rw [step1_withResolver_resolver] at hs3
        have haW' := alignedStep_of_sub hsub hcl hfree R hin ⟨ha, hs3⟩
        rw [show (⟨st.data, W.toExecutable.addrOf (k + j)⟩ : MachineState) = st by rw [hW]]
        refine all_imp haW'.2 fun st' h' => ⟨⟨?_, h'.1.2⟩, h'.2⟩
        obtain ⟨j', hj', hpc'⟩ := eventually_pc hpost (hst' st' h'.1.1.1)
        exact ⟨j', hj', hpc'.trans (hsub.addr j' hj')⟩
      obtain ⟨hIst, hns⟩ := hI j d st.data hd hpos hdm hJst
        ⟨mid, by rw [← hpc]; exact ⟨ha, hs1⟩⟩ hctl
      rw [hW] at hIst hns
      exact .step st _ ⟨hIst, hns, fun _ _ _ => ha, haW⟩ fun st' h' => ih st' h'.1.1 h'.1.2 h'.2

/-- **A part's run in the unit, with an invariant at every state**: `always_of_part_inv` with
no step invariant of the part's own. -/
theorem always_of_part {p W : Code} {lp : WellFormedLayout p} {lW : Layout W} {k : Nat}
    (hsub : Sub p W k) (hcl : alignedMachine.Closed p) (hfree : resolverFreeB p = true)
    (R : SymbolResolver) (hp : MemShape p) {I stop Q post : MachineState → Prop}
    {s : MachineData}
    (h : Eventually (alignedStep p.toExecutable) post ⟨s, p.toExecutable.addrOf 0⟩)
    (hpost : ∀ st, post st → ∃ j ≤ p.length, st.pc = p.toExecutable.addrOf j)
    (hI : ∀ j d (u : MachineData), p[j]? = some d → 0 < lp.size j → u.dmem = s.dmem →
      (∃ P, alignedStep p.toExecutable ⟨u, p.toExecutable.addrOf j⟩ P) →
      I ⟨u, W.toExecutable.addrOf (k + j)⟩ ∧ ¬ stop ⟨u, W.toExecutable.addrOf (k + j)⟩)
    (hk : ∀ st, post st →
      (st.data.dmem = s.dmem ∨ st.pc = W.toExecutable.addrOf (k + p.length)) →
      Always I (gstepUntil alignedMachine SpAligned (Executable.withResolver W.toExecutable R)
        stop) Q st) :
    Always I (gstepUntil alignedMachine SpAligned (Executable.withResolver W.toExecutable R) stop)
      Q ⟨s, W.toExecutable.addrOf k⟩ :=
  always_of_part_inv (J := fun _ => True) hsub hcl hfree R hp h hpost trivial
    (fun _ _ _ _ _ _ _ _ _ h => all_imp h fun _ _ => trivial)
    (fun j d u hd hpos hm _ hs _ => hI j d u hd hpos hm hs) fun st hp' _ hm => hk st hp' hm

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

/-! ## The epilogue keeps memory -/

theorem reloadsProg_keepsMem (depth : Nat) :
    ∀ (regs : List (XReg × Nat × List CfiDirective)), (reloadsProg depth regs).prog.all keepsMemB
  | [] => rfl
  | [y] => by simp [reloadsProg_one]; rfl
  | y :: z :: rest => by
    rw [reloadsProg_cons₂, List.all_append, reloadsProg_keepsMem depth rest]
    rfl

/-- **A dynamic frame's epilogue keeps memory**: `add sp, x29, #0`, the reloads and the pop are
an addition and loads. -/
theorem leave_keepsMem_dyn {c : CheckedFrameConfig} (hd : c.cfg.dynamic = true) :
    (leave c).prog.all keepsMemB = true := by
  have hsh := c.cfg.dynamic_shape hd (c.cfg.valid_layoutValid c.valid)
  have hprog : (leave c).prog = stepProg defaultProbeLabel .fromFp ++
      ((geometry c.cfg).reloadProg.prog ++ popProg c.cfg.P) := by
    show (geometry c.cfg).leaveProg = _
    rw [Geometry.leaveProg_eq_snoc _ (by rw [geometry_epilogue, c.cfg.epilogue_dyn hd hsh])]
    rfl
  rw [hprog, List.all_append, List.all_append, Geometry.reloadProg, reloadsProg_keepsMem]
  rfl

/-- **A raw run of code that falls through and keeps memory**: `Reach.falls`, with the memory as
at the start. -/
theorem Reach.falls_keepsMem {W : Code} [WellFormedLayout W] (R : SymbolResolver) {p : Code}
    (hp : p.all fallsB = true) (hm : p.all keepsMemB = true) {i : Nat}
    (hW : ∀ k < p.length, W[i + k]? = p[k]?) {stop : MachineState → Prop}
    (hstop : ∀ st : MachineState, st.pc = W.toExecutable.addrOf (i + p.length) → stop st)
    {x : MachineState} (hx : x.pc = W.toExecutable.addrOf i) {tr u}
    (h : VerifiedAsm.Reach machine (Executable.withResolver W.toExecutable R) stop x tr u) :
    u.data.dmem = x.data.dmem := by
  induction h with
  | refl => rfl
  | @step tr st st' ls hr hns hres ih =>
    obtain ⟨hle, hpc⟩ := Reach.falls R hp hW hstop hx hr
    have hlt : tr.length < p.length := by
      rcases Nat.lt_or_eq_of_le hle with h | h
      · exact h
      · exact absurd (hstop st (h ▸ hpc)) hns
    obtain ⟨d, hd⟩ : ∃ d, p[tr.length]? = some d := ⟨_, List.getElem?_eq_getElem hlt⟩
    have hf : fallsB d = true := List.all_eq_true.mp hp d (List.mem_of_getElem? hd)
    have hk : keepsMemB d = true := List.all_eq_true.mp hm d (List.mem_of_getElem? hd)
    have hWd : W[i + tr.length]? = some d := (hW _ hlt).trans hd
    have hst : st = ⟨st.data, W.toExecutable.addrOf (i + tr.length)⟩ := by rw [← hpc]
    rw [hst] at hres
    have he := effOf_at_withResolver R hWd (size_pos_of_fallsB hWd hf) st.data
    change ResolvesTo (effOf _ _) ls _ at hres
    rw [he] at hres
    have := @Nexts.interp_of_keepsMem (fun u => u.data.dmem = st.data.dmem)
      W.toExecutable.labels R d hk st.data _ _ _ (fun _ h => Nexts.done h)
      (fun _ _ h => Nexts.done h) ls st' hres
    exact this.trans ih

/-! ## Instructions that keep `x29` -/

/-- The register is `x29`. -/
def RegOrSp.isFp {w : RegWidth} : RegOrSp w → Bool
  | .low (.reg .X29) _ => true
  | _ => false

/-- The register is `x29`. -/
def RegOrZr.isFp {w : RegWidth} : RegOrZr w → Bool
  | .low (.reg .X29) _ => true
  | _ => false

/-- **The operations of the dynamic-area parts that leave `x29` alone**: `keepsMemOp`'s, but the
pair load, with a destination other than `x29` (and a load's base other than `x29`, against a
writeback), and the stores (a mark's), with a base other than `x29` when it may write back. -/
def keepsFpOp {w : RegWidth} : Operation w → Bool
  | .ADD_e d _ _ | .SUB_e d _ _ | .AND_i d _ _ => !RegOrSp.isFp d
  | .SUBS_e d _ _ | .UBFM d _ _ _ | .MOVZ d _ _ | .MOVK d _ _ => !RegOrZr.isFp d
  | .B_cond .. | .CBZ .. | .CBNZ .. | .BRK .. => true
  | .LDR d (.addr m) => !RegOrZr.isFp d && !RegOrSp.isFp m.base
  | .LDUR d _ => !RegOrZr.isFp d
  | .STR _ m => !RegOrSp.isFp m.base
  | .STUR .. => true
  | _ => false

/-- A directive that keeps `x29`: a label, or an instruction whose operation is `keepsFpOp`. -/
def keepsFpB : Directive → Bool
  | .instr i => keepsFpOp i.operation
  | .label _ => true
  | _ => false

/-- A write to a register other than `x29` keeps `x29`. -/
theorem X29_setRegOrSp {w : RegWidth} (rs : Reg64s) (r : RegOrSp w)
    (h : RegOrSp.isFp r = false) (v : w.type) : (rs.setRegOrSp r v).X29 = rs.X29 := by
  rcases r with ⟨r | _, _⟩
  · rw [setRegOrSp_low_reg]
    show (rs.setXReg r _).getXReg .X29 = rs.getXReg .X29
    exact getXReg_setXReg_ne rs _ fun he => by subst he; simp [RegOrSp.isFp] at h
  · cases w <;> rfl

/-- A write to a register other than `x29` keeps `x29`. -/
theorem X29_setRegOrZr {w : RegWidth} (rs : Reg64s) (r : RegOrZr w)
    (h : RegOrZr.isFp r = false) (v : w.type) : (rs.setRegOrZr r v).X29 = rs.X29 := by
  rcases r with ⟨r | _, _⟩
  · rw [setRegOrZr_low_reg]
    show (rs.setXReg r _).getXReg .X29 = rs.getXReg .X29
    exact getXReg_setXReg_ne rs _ fun he => by subst he; simp [RegOrZr.isFp] at h
  · cases w <;> rfl

/-- An address whose base is not `x29` keeps `x29` (a writeback changes the base only). -/
theorem eval_X29 [Kraken.Labels] [SymbolResolver] (mem : AddrExpr)
    (h : RegOrSp.isFp mem.base = false) (s : MachineData) (q : Std.Rco Int64) :
    (mem.eval s q).2.regs.X29 = s.regs.X29 := by
  rcases mem with ⟨b, ⟨⟨_, _ | _⟩⟩ | _⟩ <;> simp [AddrExpr.eval] <;> exact X29_setRegOrSp _ _ h _

namespace Nexts
variable {P : MachineState → Prop}

/-- A store continues only to states with the registers it started with. -/
theorem store_regs {s : MachineData} {a : BitVec 64} {w : MemWidth} {v : w.type}
    {ret : MachineData → Effects} (h : ∀ s', s'.regs = s.regs → Nexts P (ret s')) :
    Nexts P (s.store a v ret) := by
  unfold MachineData.store
  refine Nexts.access (fun _ _ h => Nexts.write h) ?_
  split
  · exact h _ rfl
  · split
    · exact h _ rfl
    · exact Nexts.deviceView fun _ => Nexts.reject (by simp [IsReject])

/-- A store whose base is not `x29` keeps `x29` (a writeback changes the base only). -/
theorem interpStore_fp [Kraken.Labels] [SymbolResolver] {w : MemWidth} {mem : AddrExpr}
    (hb : RegOrSp.isFp mem.base = false) {s : MachineData} {q : Std.Rco Int64} {v : w.type}
    {ret : MachineData → Effects} (h : ∀ s', s'.regs.X29 = s.regs.X29 → Nexts P (ret s')) :
    Nexts P (mem.interpStore s q v ret) := by
  unfold AddrExpr.interpStore
  refine checkSPAlignment ?_
  have he := eval_X29 mem hb s q
  generalize mem.eval s q = e at he
  obtain ⟨addr, s'⟩ := e
  exact store_regs fun s'' hs => h s'' (by rw [hs]; exact he)

/-- A load whose base is not `x29` keeps `x29` (a writeback changes the base only). -/
theorem interpLoad_fp [Kraken.Labels] [SymbolResolver] {w : MemWidth} {mem : AddrExpr}
    (hb : RegOrSp.isFp mem.base = false) {s : MachineData} {q : Std.Rco Int64}
    {ret : w.type → MachineData → Effects}
    (h : ∀ v s', s'.regs.X29 = s.regs.X29 → Nexts P (ret v s')) :
    Nexts P (mem.interpLoad s q ret) := by
  unfold AddrExpr.interpLoad
  refine checkSPAlignment ?_
  have he := eval_X29 mem hb s q
  generalize mem.eval s q = e at he
  obtain ⟨addr, s'⟩ := e
  exact load_self fun v => h v s' he

/-- **A directive that keeps `x29`** continues, through `next` or a branch, only to states with
the `x29` it started with. -/
theorem interp_of_keepsFp [Kraken.Labels] [SymbolResolver] {d : Directive}
    (hd : keepsFpB d = true) {s : MachineData} {q : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (hn : ∀ s', s'.regs.X29 = s.regs.X29 → Nexts P (next s'))
    (hj : ∀ a s', s'.regs.X29 = s.regs.X29 → Nexts P (jmp a s')) :
    Nexts P (Directive.interp d s q next jmp) := by
  cases d with
  | instr i =>
    obtain ⟨w, op⟩ := i
    simp only [Directive.interp, Instr.interp]
    refine Nexts.exec ?_
    cases op <;> simp only [keepsFpB, keepsFpOp, Bool.false_eq_true] at hd <;>
      simp only [Operation.interp, MachineData.setRegOrSp, MachineData.setRegOrZr]
    case LDR =>
      rename_i src _
      cases src with
      | addr a =>
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hd
        exact interpLoad_fp hd.2 fun _ s' hs => hn _ ((X29_setRegOrZr _ _ hd.1 _).trans hs)
      | lit l => simp at hd
    case LDUR =>
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hd
      exact unscaledLoad_mem fun _ => hn _ (X29_setRegOrZr _ _ hd _)
    case BRK => exact reject (by simp [IsReject])
    case STR =>
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hd
      exact interpStore_fp hd hn
    case STUR => exact unscaledCheckSPAlignment (store_regs fun _ hs => hn _ (by rw [hs]))
    all_goals try simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hd
    all_goals first
      | exact hn _ (X29_setRegOrSp _ _ hd _)
      | exact hn _ (X29_setRegOrZr _ _ hd _)
      | exact hn _ rfl
      | (split <;> first | exact hj _ _ rfl | exact hn _ rfl)
  | label => exact hn _ rfl
  | _ => simp [keepsFpB] at hd

end Nexts

/-- **The `x29` shape of a part**: each of its directives keeps `x29` (`keepsFpB`). -/
def FpShape (p : Code) : Prop :=
  ∀ (j : Nat) (d : Directive), p[j]? = some d → keepsFpB d = true

theorem FpShape.of_all {p : Code} (h : p.all keepsFpB = true) : FpShape p :=
  fun _ _ hd => List.all_eq_true.mp h _ (List.mem_of_getElem? hd)

/-- **A step of a part with its `x29` shape**: every next state has the `x29` the step started
with. -/
theorem nexts_fpShape {p : Code} [l : WellFormedLayout p] (R : SymbolResolver)
    (hp : FpShape p) (st : MachineState) :
    Nexts (fun st' => st'.data.regs.X29 = st.data.regs.X29)
      (effOf (Executable.withResolver p.toExecutable R) st) := by
  rcases effOf_cases (p := p) R st with h | ⟨j, d, hd, hpos, hpc⟩
  · rw [h]; exact Nexts.done rfl
  · obtain ⟨s, pc⟩ := st
    dsimp only at hpc
    subst hpc
    rw [effOf_at_withResolver R hd hpos s]
    exact @Nexts.interp_of_keepsFp _ p.toExecutable.labels R d (hp j d hd) _ _ _ _
      (fun _ h => Nexts.done h) (fun _ _ h => Nexts.done h)

/-- **The part's `x29` invariant**: `x29` as at the part's start. -/
abbrev FpInv (v : UInt64) (st : MachineState) : Prop := st.data.regs.X29 = v

/-- **`FpInv` is kept by every step** of the part's own executable. -/
theorem step1_fpInv {p : Code} [l : WellFormedLayout p] (R : SymbolResolver)
    (hp : FpShape p) {v : UInt64} {st : MachineState} (hJ : FpInv v st)
    {P : MachineState → Prop} (h : step1 (Executable.withResolver p.toExecutable R) st P) :
    step1 (Executable.withResolver p.toExecutable R) st (FpInv v) := by
  change (effOf _ st).All _ at h ⊢
  rw [all_iff_resolvesTo] at h ⊢
  intro ls o hr
  obtain ⟨st', rfl, -⟩ := h ls o hr
  exact ⟨st', rfl, (nexts_fpShape R hp st ls st' hr).trans hJ⟩

/-! ## The `x29` shapes of the dynamic parts -/

/-- A move into a register other than `x29` keeps `x29`. -/
theorem keepsFp_movInto {r : XReg} (h : r ≠ .X29) (n : Nat) :
    (movInto r n).all keepsFpB = true := by
  have hr : RegOrZr.isFp (xz r) = false := by
    cases r <;> first | rfl | exact absurd rfl h
  unfold movInto
  split
  · rfl
  · simp only [List.all_cons, List.all_map, Bool.and_eq_true]
    exact ⟨by simp [keepsFpB, keepsFpOp, Emit.ins, hr],
      List.all_eq_true.mpr fun _ _ => by simp [keepsFpB, keepsFpOp, Emit.ins, hr]⟩

/-- **An allocation's checks keep `x29`.** -/
theorem dynCheck_fpShape (size : DynSize) (k O : Nat) (lbl : String) :
    FpShape (dynCheck size k O lbl) := by
  refine FpShape.of_all ?_
  have hp : size.prep.all keepsFpB = true := by
    cases size
    · rfl
    · exact keepsFp_movInto (by decide) _
  have hs : (subsOut O).all keepsFpB = true := by
    unfold subsOut; split
    · rfl
    · simp only [List.all_append, keepsFp_movInto (show XReg.X17 ≠ .X29 by decide),
        Bool.true_and]; rfl
  simp only [dynCheck, List.all_append, hp, hs, Bool.true_and, Bool.and_true]
  rfl

/-- **An allocation's descent keeps `x29`.** -/
theorem dynDescent_fpShape (lbl : String) : FpShape (dynDescent lbl) := FpShape.of_all rfl

/-- **An allocation's result keeps `x29`**, its destination being another register. -/
theorem dynResult_fpShape (O : Nat) {dst : XReg} (h : dst ≠ .X29) :
    FpShape (dynResult O dst) := by
  refine FpShape.of_all ?_
  have hr : RegOrSp.isFp (xs dst) = false := by
    cases dst <;> first | rfl | exact absurd rfl h
  unfold dynResult; split
  · simp [keepsFpB, keepsFpOp, addImm, Emit.ins, hr]
  · simp only [List.all_append, keepsFp_movInto h, Bool.true_and]
    simp [keepsFpB, keepsFpOp, Emit.ins, hr]

/-- Loading a mark keeps `x29`. -/
theorem loadMark_keepsFp (m : Nat) : (loadMark m).all keepsFpB = true := by
  unfold loadMark; split
  · rfl
  · simp only [fpBelowX17, List.all_append, keepsFp_movInto (show XReg.X17 ≠ .X29 by decide),
      Bool.true_and]; rfl

/-- **A release keeps `x29`.** -/
theorem releaseProg_fpShape (m : Nat) (lbl : String) : FpShape (releaseProg m lbl) := by
  refine FpShape.of_all ?_
  simp only [releaseProg, List.all_append, loadMark_keepsFp, Bool.true_and]; rfl

/-- **A mark keeps `x29`**: its store's base is `x29` with no writeback (`stur`), or `x17`. -/
theorem markProg_fpShape (m : Nat) : FpShape (markProg m) := by
  refine FpShape.of_all ?_
  unfold markProg storeMark; split
  · rfl
  · simp only [fpBelowX17, List.all_cons, List.all_append,
      keepsFp_movInto (show XReg.X17 ≠ .X29 by decide)]; rfl

end AArch64Asm.Frame
