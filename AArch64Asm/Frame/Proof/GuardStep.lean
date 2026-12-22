/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.DynTouches
public import AArch64Asm.Frame.DynSpec

/-!
# The step shapes of the caller's guard

Milestone 21, step 21.6: what a dynamic body's states must say about their steps for the
caller's guard (`CallerGuard`, `AArch64Asm.Frame.Proof.EnterTouches`) to hold at every call of
the body (`AArch64Asm.Frame.Proof.DynGuard`). The body's own states are its body-row code's with
the activation's frame pointer (`OwnAt`, as `BodyInvPD` asks); at each of them that is not a
stop:

* **a step that is not a call** (`SpStep`) goes to an own state, with `sp` no lower or at a
  probe (`ProbeAt`: a state whose step touches `sp`). Only a descent's `sub` lowers `sp`, and a
  probe of the new `sp` follows it; a release raises `sp`; everything else keeps it;
* **a call** (`CallStep`) enters a callee whose guarantee runs to the return at the call site's
  `sp`, out of the own states before it, back in an own state there.

`GuardInv` is both, at the own states: an invariant of the body's run, which the part lemmas
of `AArch64Asm.Frame.Proof.DynBody` establish, each from its part's own step facts
(`BodyFrame`), and the call rule from the callee's guarantee
(`AArch64Asm.Frame.Proof.DynBodyCall`).

The per-opcode facts, in a part's own executable (`SpOrProbe`: `sp` no lower than at the step's
start, or at a probe of the part), which `always_of_part_inv` lifts into the linked unit:
* code that keeps `sp` (`step1_spOrProbe_keeps`, `step1_spOrProbe_all`);
* the descent (`descent_spOrProbe`): its two `sub`s of `sp` fall through onto probes;
* the release (`step1_relSp`, under `RelJ`): its `mov sp, x16` moves `sp` up to the mark, as the
  flags of its `b.ls` say.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Writes

@[expose] public section

namespace AArch64Asm.Frame

/-- **A probe's state**: not a call, and every step from it to a next state touches exactly
`sp`. -/
def ProbeAt (X : Executable) (st : MachineState) : Prop :=
  ¬CallAt X st ∧ ∀ ns st', Path (effA X st) ns (.next st') → touched ns = [spN st.data]

/-- **An own state of the activation**: at its body-row code (`InBody`) with its frame pointer
`F` in `x29`, the states `BodyInvPD` asks about. -/
def OwnAt (InBody : Int64 → Prop) (F : BitVec 64) (st : MachineState) : Prop :=
  InBody st.pc ∧ st.data.regs.X29.toBitVec = F

/-- **The guard's shape of a step that is not a call**: every next state is an own state, with
`sp` no lower, or a probe's. -/
def SpStep (X : Executable) (InBody : Int64 → Prop) (F : BitVec 64) (st : MachineState) : Prop :=
  ∀ ns st', Path (effA X st) ns (.next st') →
    OwnAt InBody F st' ∧ (spN st.data ≤ spN st'.data ∨ ProbeAt X st')

/-- **The guard's shape of a call**: the step enters a callee, not at its return address, whose
guarantee runs to the return at the call site's `sp`, out of the own states before it
(`StaysOutD`), and back at an own state there. -/
def CallStep (X : Executable) (InBody : Int64 → Prop) (F : BitVec 64) (st : MachineState) :
    Prop :=
  alignedStep X st fun t' =>
    t'.pc ≠ t'.data.regs.X30.toInt64 ∧
    ∃ K Q : MachineState → Prop,
      Guarantee machine X (Returned t'.data.regs.X30.toInt64 st.data.regs.SP.toBitVec) K Q t' ∧
      (∀ u, K u → OwnAt InBody F u →
        Returned t'.data.regs.X30.toInt64 st.data.regs.SP.toBitVec u) ∧
      ∀ u, Returned t'.data.regs.X30.toInt64 st.data.regs.SP.toBitVec u → K u → Q u →
        OwnAt InBody F u

/-- **The guard's invariant at a state**: at an own state, a call has the guard's call shape,
and any other step, unless at a stop, its step shape. Vacuous off the own states, so a callee's
states have it (`StaysOutD`). -/
def GuardInv (X : Executable) (InBody : Int64 → Prop) (F : BitVec 64)
    (stop : MachineState → Prop) (st : MachineState) : Prop :=
  OwnAt InBody F st →
    (CallAt X st → CallStep X InBody F st) ∧ (¬CallAt X st → ¬stop st → SpStep X InBody F st)

theorem OwnAt.mono {InBody InBody' : Int64 → Prop} (h : ∀ pc, InBody pc → InBody' pc)
    {F : BitVec 64} {st : MachineState} (ho : OwnAt InBody F st) : OwnAt InBody' F st :=
  ⟨h _ ho.1, ho.2⟩

/-- `SpStep` for a larger own code. -/
theorem SpStep.mono {X : Executable} {InBody InBody' : Int64 → Prop}
    (h : ∀ pc, InBody pc → InBody' pc) {F : BitVec 64} {st : MachineState}
    (hs : SpStep X InBody F st) : SpStep X InBody' F st :=
  fun ns st' hp => (hs ns st' hp).imp_left (OwnAt.mono h)

/-- **A step to own states with `sp` no lower** has the step shape. -/
theorem SpStep.of_step1 {X : Executable} {InBody : Int64 → Prop} {F : BitVec 64}
    {st : MachineState}
    (h : step1 X st fun st' => OwnAt InBody F st' ∧ spN st.data ≤ spN st'.data) :
    SpStep X InBody F st := fun _ _ hp => by
  obtain ⟨ho, hle⟩ := VerifiedAsm.step_next (M := machine) h hp.resolvesTo
  exact ⟨ho, .inl hle⟩

/-- **`GuardInv` off the own states**: a callee's states, by `StaysOutD`. -/
theorem GuardInv.of_not_own {X : Executable} {InBody : Int64 → Prop} {F : BitVec 64}
    {stop : MachineState → Prop} {st : MachineState} (h : ¬OwnAt InBody F st) :
    GuardInv X InBody F stop st :=
  fun ho => absurd ho h

/-- **`GuardInv` at a state that is no call**, from its step shape. -/
theorem GuardInv.of_spStep {X : Executable} {InBody : Int64 → Prop} {F : BitVec 64}
    {stop : MachineState → Prop} {st : MachineState} (hc : ¬CallAt X st)
    (h : ¬stop st → SpStep X InBody F st) : GuardInv X InBody F stop st :=
  fun _ => ⟨fun h' => absurd h' hc, fun _ => h⟩

/-- **`GuardInv` at a call**, from its call shape. -/
theorem GuardInv.of_callStep {X : Executable} {InBody : Int64 → Prop} {F : BitVec 64}
    {stop : MachineState → Prop} {st : MachineState} (hc : CallAt X st)
    (h : CallStep X InBody F st) : GuardInv X InBody F stop st :=
  fun _ => ⟨fun _ => h, fun h' => absurd hc h'⟩

/-! ## The per-opcode step facts, in a part's own executable -/

/-- **A step's `sp` shape in a part's own executable**: `sp` no lower than at the step's start
state `u`, or at a probe of the part. -/
def SpOrProbe (p : Code) [Layout p] (u : MachineData) (st' : MachineState) : Prop :=
  spN u ≤ spN st'.data ∨ ∃ j, p[j]? = some probeInstr ∧ st'.pc = p.toExecutable.addrOf j

section Own

variable {p : Code} [l : WellFormedLayout p] {j : Nat} {d : Directive} {u : MachineData}
  {P : MachineState → Prop}

/-- **A directive that keeps `sp`** has the step shape. -/
theorem step1_spOrProbe_keeps (hd : p[j]? = some d) (hpos : 0 < l.size j)
    (hk : Directive.keepsSp d = true)
    (h : step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
      ⟨u, p.toExecutable.addrOf j⟩ P) :
    step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
      ⟨u, p.toExecutable.addrOf j⟩ (SpOrProbe p u) := by
  change (effOf _ _).All _ at h ⊢
  rw [effOf_at_withResolver _ hd hpos u] at h ⊢
  exact all_imp (@Directive.interp_keepsSp p.toExecutable.labels _ d hk u _ _ _ _ _ u.regs.SP
    (fun _ h => KeepsSp.done h) (fun _ _ h => KeepsSp.done h) P h)
    fun _ h => .inl (by unfold spN; rw [h.2]; exact Nat.le_refl _)

/-- **A directive that falls through onto a probe** has the step shape (a descent's `sub`). -/
theorem step1_spOrProbe_falls (hd : p[j]? = some d) (hpos : 0 < l.size j)
    (hf : fallsB d = true) (hpr : p[j + 1]? = some probeInstr)
    (h : step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
      ⟨u, p.toExecutable.addrOf j⟩ P) :
    step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
      ⟨u, p.toExecutable.addrOf j⟩ (SpOrProbe p u) := by
  refine step1_of_nexts h ?_
  rw [effOf_at_withResolver _ hd hpos u]
  exact @Nexts.interp_of_fallsB p.toExecutable.labels _ _ d hf _ _ _ _
    fun _ => Nexts.done (.inr ⟨_, hpr, rfl⟩)

/-- **A part all of whose directives keep `sp`** has the step shape at each. -/
theorem step1_spOrProbe_all (hp : keepsSpB p = true) (hd : p[j]? = some d)
    (hpos : 0 < l.size j)
    (h : step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
      ⟨u, p.toExecutable.addrOf j⟩ P) :
    step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
      ⟨u, p.toExecutable.addrOf j⟩ (SpOrProbe p u) :=
  step1_spOrProbe_keeps hd hpos (List.all_eq_true.mp hp _ (List.mem_of_getElem? hd)) h

/-- **No step from a trap goes on**: `brk` has no next state. -/
theorem no_next_of_trap {R : SymbolResolver} (hd : p[j]? = some trapInstr) {ns : List Node}
    {st' : MachineState}
    (hp : Path (effA (Executable.withResolver p.toExecutable R) ⟨u, p.toExecutable.addrOf j⟩) ns
      (.next st')) : False := by
  have h : Nexts (fun _ => False)
      (effOf (Executable.withResolver p.toExecutable R) ⟨u, p.toExecutable.addrOf j⟩) := by
    rw [effOf_at_withResolver R hd (size_pos_of_instr hd) u]
    simp only [trapInstr, Emit.ins, Directive.interp, Instr.interp]
    refine Nexts.exec ?_
    simp only [Operation.interp]
    exact Nexts.reject (by simp [IsReject])
  exact h _ _ hp.resolvesTo

end Own

/-! ## The descent's steps -/

/-- **The descent's steps have the step shape**: each keeps `sp`, but its two `sub`s of `sp`
(indices 5 and 11), each of which falls through onto a probe. -/
theorem descent_spOrProbe {lbl : String} [l : WellFormedLayout (dynDescent lbl)] {j : Nat}
    {d : Directive} {u : MachineData} {P : MachineState → Prop}
    (hd : (dynDescent lbl)[j]? = some d) (hpos : 0 < l.size j)
    (h : step1 (Executable.withResolver (dynDescent lbl).toExecutable
      (Executable.resolver (dynDescent lbl).toExecutable))
      ⟨u, (dynDescent lbl).toExecutable.addrOf j⟩ P) :
    step1 (Executable.withResolver (dynDescent lbl).toExecutable
      (Executable.resolver (dynDescent lbl).toExecutable))
      ⟨u, (dynDescent lbl).toExecutable.addrOf j⟩ (SpOrProbe (dynDescent lbl) u) := by
  have h' := hd
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    simp only [dynDescent, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      List.getElem?_nil, reduceCtorEq] at h' <;>
    subst h' <;>
    first
      | exact step1_spOrProbe_falls hd hpos rfl rfl h
      | exact step1_spOrProbe_keeps hd hpos rfl h
      | exact step1_spOrProbe_keeps hd hpos (by
          simp [Directive.keepsSp, Operation.writesSp, Emit.ins, subImm, probeInstr, RegOrSp.isSp,
            xs, xz, spReg, AddrExpr.writesSp, AddrOrLit.writesSp]) h

/-! ## The release's steps -/

/-- The loads of a mark continue to the next directive: they fall through, or are an `ldur`. -/
theorem loadMark_steps (m : Nat) : ∀ d ∈ loadMark m,
    fallsB d = true ∨ ∃ r a, d = .instr ⟨.W64, .LDUR r a⟩ := by
  have hmov : ∀ (r : XReg) (n : Nat), (movInto r n).all fallsB = true := fun r n => by
    unfold movInto
    split
    · rfl
    · simp only [List.all_cons, List.all_map, Bool.and_eq_true]
      exact ⟨rfl, List.all_eq_true.mpr fun _ _ => rfl⟩
  unfold loadMark
  split
  · intro d hd
    simp only [List.mem_singleton] at hd
    exact .inr ⟨_, _, hd⟩
  · intro d hd
    refine .inl ?_
    have h : (fpBelowX17 m ++ [Emit.ins (.LDR (xz .X16) (.addr x17Addr))]).all fallsB = true := by
      simp only [fpBelowX17, List.all_append, hmov]; rfl
    exact List.all_eq_true.mp h d hd

/-- A load of a mark continues only through `next`. -/
theorem Nexts.interp_of_loadMark [Kraken.Labels] [SymbolResolver] {P : MachineState → Prop}
    {d : Directive} (hd : fallsB d = true ∨ ∃ r a, d = .instr ⟨.W64, .LDUR r a⟩)
    {s : MachineData} {q : Std.Rco Int64} {next : MachineData → Effects}
    {jmp : Int64 → MachineData → Effects} (h : ∀ s', Nexts P (next s')) :
    Nexts P (Directive.interp d s q next jmp) := by
  rcases hd with hd | ⟨r, a, rfl⟩
  · exact Nexts.interp_of_fallsB hd h
  · simp only [Directive.interp, Instr.interp]
    refine Nexts.exec ?_
    simp only [Operation.interp]
    exact Nexts.unscaledLoad_mem fun _ => h _

/-- **The release's step invariant**, at the release `p` (`releaseProg m lbl`, with `n` its
mark load's length): at its `b.ls` (index `n + 1`), the flags of `cmp sp, x16`; at its
`mov sp, x16` (index `n + 4`), `sp ≤ x16`, so the move raises `sp`. -/
def RelJ (p : Code) [Layout p] (n : Nat) (st : MachineState) : Prop :=
  (st.pc = p.toExecutable.addrOf (n + 1) →
    st.data.status = StatusFlags.subs
      (st.data.regs.SP.toBitVec - (st.data.regs.getXReg .X16).toBitVec)
      st.data.regs.SP.toBitVec (st.data.regs.getXReg .X16).toBitVec) ∧
  (st.pc = p.toExecutable.addrOf (n + 4) →
    st.data.regs.SP.toBitVec.toNat ≤ (st.data.regs.getXReg .X16).toBitVec.toNat)

section Release

variable {p : Code} [l : WellFormedLayout p] {m : Nat} {lbl : String}

omit l in
theorem release_get_lt (hp : p = releaseProg m lbl) {j : Nat} (hj : j < (loadMark m).length) :
    p[j]? = (loadMark m)[j]? := by
  rw [hp, releaseProg, List.getElem?_append_left hj]

omit l in
theorem release_get_tail (hp : p = releaseProg m lbl) (i : Nat) :
    p[(loadMark m).length + i]? = [Emit.ins (.SUBS_e (.low .XZR .W64) spReg (extX .X16)),
      Emit.ins (.B_cond .LS (.label (relOk lbl))), trapInstr, .label (relOk lbl),
      addImm spReg (xs .X16) 0][i]? := by
  rw [hp, releaseProg, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- A state at a release's directive other than its `b.ls` and its move has `RelJ`. -/
theorem relJ_of_ne {n : Nat} {st : MachineState} (h1 : st.pc ≠ p.toExecutable.addrOf (n + 1))
    (h4 : st.pc ≠ p.toExecutable.addrOf (n + 4)) : RelJ p n st :=
  ⟨fun h => absurd h h1, fun h => absurd h h4⟩

/-- **`RelJ` is kept by every step** of the release's own executable. -/
theorem step1_relJ (hp : p = releaseProg m lbl) {j : Nat} {d : Directive} {u : MachineData}
    (hd : p[j]? = some d) (hpos : 0 < l.size j)
    (hJ : RelJ p (loadMark m).length ⟨u, p.toExecutable.addrOf j⟩) {P : MachineState → Prop}
    (h : step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
      ⟨u, p.toExecutable.addrOf j⟩ P) :
    step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
      ⟨u, p.toExecutable.addrOf j⟩ (RelJ p (loadMark m).length) := by
  have ht := release_get_tail hp
  have hi : ∀ i, (hi : i < 5) → i ≠ 3 → ∃ ins, p[(loadMark m).length + i]? = some (.instr ins) :=
    fun i hi h3 => by
      rw [ht]
      rcases i with _ | _ | _ | _ | _ | i
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact absurd rfl h3
      · exact ⟨_, rfl⟩
      · omega
  -- the next address differs from a later one, past an instruction
  have ne : ∀ {a b : Nat} (ins : Instr), p[a]? = some (.instr ins) → a < b →
      p.toExecutable.addrOf b ≠ p.toExecutable.addrOf a := fun ins ha hab =>
    addrOf_ne_of_lt ha (size_pos_of_instr ha) hab
  rcases Nat.lt_or_ge j (loadMark m).length with hj | hj
  · -- the mark's load: on to `j + 1 ≤ n`
    rw [release_get_lt hp hj] at hd
    refine step1_of_nexts h ?_
    rw [effOf_at_withResolver _ (by rw [release_get_lt hp hj]; exact hd) hpos u]
    refine @Nexts.interp_of_loadMark p.toExecutable.labels _ _ d
      (loadMark_steps m d (List.mem_of_getElem? hd)) _ _ _ _ fun s' => Nexts.done ?_
    obtain ⟨ins, hins⟩ : ∃ ins, p[j + 1]? = some (.instr ins) := by
      rcases Nat.lt_or_ge (j + 1) (loadMark m).length with h' | h'
      · rw [release_get_lt hp h']
        obtain ⟨d', hd'⟩ : ∃ d', (loadMark m)[j + 1]? = some d' :=
          ⟨_, List.getElem?_eq_getElem h'⟩
        rcases loadMark_steps m d' (List.mem_of_getElem? hd') with hf | ⟨r, a, rfl⟩
        · cases d' with
          | instr i => exact ⟨i, hd'⟩
          | _ => simp [fallsB] at hf
        · exact ⟨_, hd'⟩
      · have hj1 : j + 1 = (loadMark m).length := by omega
        obtain ⟨ins, h0⟩ := hi 0 (by decide) (by decide)
        exact ⟨ins, by rw [hj1]; simpa using h0⟩
    exact relJ_of_ne (fun h => ne ins hins (by omega) h.symm)
      (fun h => ne ins hins (by omega) h.symm)
  obtain ⟨i, rfl⟩ : ∃ i, j = (loadMark m).length + i := ⟨j - (loadMark m).length, by omega⟩
  rw [ht] at hd
  rcases i with _ | _ | _ | _ | _ | i
  · -- `cmp sp, x16`: the flags, on to the `b.ls`
    show step1 _ ⟨u, p.toExecutable.addrOf ((loadMark m).length + 0)⟩ _
    obtain ⟨i1, h1⟩ := hi 1 (by decide) (by decide)
    have hs : StepTo (Executable.resolver p.toExecutable) p ((loadMark m).length + 0) u
        { u with status := (StatusFlags.subs
          (u.regs.SP.toBitVec - (u.regs.getXReg .X16).toBitVec) u.regs.SP.toBitVec
          (u.regs.getXReg .X16).toBitVec) } := by
      refine step_at (by rw [ht]; rfl) fun _ _ _ => ?_
      rw [extX, Interp.cmp_ext]
      simp only [apply_extend_uxtx, getRegOrZr64_xz]
      simp [spReg]
    refine all_imp hs fun st' he => ?_
    subst he
    exact ⟨fun _ => rfl, fun h => absurd h.symm (ne i1 h1 (by omega))⟩
  · -- `b.ls`: taken (to the move) exactly when `sp ≤ x16`
    show step1 _ ⟨u, p.toExecutable.addrOf ((loadMark m).length + 1)⟩ _
    obtain ⟨i1, h1⟩ := hi 1 (by decide) (by decide)
    obtain ⟨i2, h2⟩ := hi 2 (by decide) (by decide)
    have hf := hJ.1 rfl
    have hk : p[(loadMark m).length + 1]? = some (Emit.ins (.B_cond .LS (.label (relOk lbl)))) :=
      by rw [ht]; rfl
    have hl : p[(loadMark m).length + 3]? = some (.label (relOk lbl)) := by rw [ht]; rfl
    have hl4 := addrOf_label_succ hl
    cases hc : CondCode.LS.interp u.status
    · have hs : StepTo (Executable.resolver p.toExecutable) p ((loadMark m).length + 1) u u :=
        step_at hk fun _ _ _ => by rw [Interp.b_cond, hc]; rfl
      refine all_imp hs fun st' he => ?_
      subst he
      exact relJ_of_ne (fun h => ne i1 h1 (by omega) h) (fun h => ne i2 h2 (by omega) h.symm)
    · have hs : step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
          ⟨u, p.toExecutable.addrOf ((loadMark m).length + 1)⟩
          (· = ⟨u, p.toExecutable.addrOf ((loadMark m).length + 3)⟩) := by
        rw [Step.step1_at _ hk, Interp.b_cond, hc, label_target hl]
        rfl
      refine all_imp hs fun st' he => ?_
      subst he
      rw [hf, ls_subs, decide_eq_true_eq] at hc
      refine ⟨fun h => absurd h ?_, fun _ => hc⟩
      rw [← hl4]
      exact ne i1 h1 (by omega)
  · -- the trap: no step
    exact absurd h (AArch64Asm.Step.brk_stuck _ (imm := Builtin.trapImm) (by rw [ht]; rfl) u P)
  · -- the label
    simp [Kraken.Layout.size, ht] at hpos
  · -- `mov sp, x16`: on to the end
    show step1 _ ⟨u, p.toExecutable.addrOf ((loadMark m).length + 4)⟩ _
    obtain ⟨i4, h4⟩ := hi 4 (by decide) (by decide)
    obtain ⟨i1, h1⟩ := hi 1 (by decide) (by decide)
    have hs := addImm_step (R := Executable.resolver p.toExecutable) (p := p)
      (k := (loadMark m).length + 4) (s := u) (d := spReg) (src := xs .X16) (n := 0)
      (hi := false) (by decide) (by rw [ht]; rfl)
    refine all_imp hs fun st' he => ?_
    subst he
    exact relJ_of_ne (fun h => ne i1 h1 (by omega) h) (fun h => ne i4 h4 (by omega) h)
  · simp at hd

/-- **The release's steps have the step shape**: each keeps `sp`, but its last, the move
`mov sp, x16`, which raises it (`RelJ`: `sp ≤ x16` there). -/
theorem step1_relSp (hp : p = releaseProg m lbl) {j : Nat} {d : Directive} {u : MachineData}
    (hd : p[j]? = some d) (hpos : 0 < l.size j)
    (hJ : RelJ p (loadMark m).length ⟨u, p.toExecutable.addrOf j⟩) {P : MachineState → Prop}
    (h : step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
      ⟨u, p.toExecutable.addrOf j⟩ P) :
    step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
      ⟨u, p.toExecutable.addrOf j⟩ (SpOrProbe p u) := by
  have hlen : p.length = (loadMark m).length + 5 := by rw [hp]; simp [releaseProg]
  have hjlt := (List.getElem?_eq_some_iff.mp hd).1
  rcases (releaseProg_spShape m lbl) j d (by rw [← hp]; exact hd) with hk | ⟨hj, -⟩
  · exact step1_spOrProbe_keeps hd hpos hk h
  · obtain rfl : j = (loadMark m).length + 4 := by
      have : j + 1 = p.length := by rw [hp]; exact hj
      omega
    have hs := addImm_step (R := Executable.resolver p.toExecutable) (p := p)
      (k := (loadMark m).length + 4) (s := u) (d := spReg) (src := xs .X16) (n := 0)
      (hi := false) (by decide) (by rw [release_get_tail hp]; rfl)
    refine all_imp hs fun st' he => ?_
    subst he
    have := hJ.2 rfl
    refine .inl ?_
    simp only [spN, spReg, xs, setRegOrSp_low_sp, getRegOrSp_low_reg, Bool.false_eq_true,
      ↓reduceIte, BitVec.setWidth_eq, BitVec.add_zero, UInt64.toBitVec_ofBitVec]
    exact this

end Release

end AArch64Asm.Frame
