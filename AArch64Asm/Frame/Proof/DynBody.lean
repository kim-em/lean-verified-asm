/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.DynStates
public import AArch64Asm.Frame.Proof.DynFunction
public import AArch64Asm.Frame.Proof.CallExample

/-!
# The body of a dynamic frame, part by part

Milestone 21, step 21.5b: the body premise of `function_correct_dyn` and
`functionP_correct_dyn`, part by part.

`BodyFrame` is what a part lemma asks of the body's invariant and stop: the invariant at every
state with the unwind cells, an aligned `sp`, and no call or `br`; a stop only at an exit, at a
trap of the body, or out of the function's code. `BodyFrame.D` (for `BodyInvD` and
`FunctionContractD`'s stop) and `BodyFrame.PD` (for `BodyInvPD` and `FunctionContractPD`'s, given
a return address out of the function's code) meet it.

Each lemma runs one part from its place in the body to its end and continues with `hk`, so a
whole body composes by nesting them, in program order:

* `body_part`: any part, not an early return, whose code keeps memory but for a final store,
  label-closed and resolver-free, from its run in its own executable (`always_of_part`);
* `body_dynAlloc`, `body_alloca`, `body_mark`, `body_release`: the dynamic-area parts, from
  `FrameInvD` to `FrameInvD` with the block pushed, the mark set or the scope released;
  `body_dynAlloc_trap`, `body_alloca_trap`, `body_release_trap` stop at the part's `brk`;
* `body_fragment` and `body_trapRun`: a code part from its `FragmentSpec`, or a run to a trap;
* `body_scope` and `body_scope_trap`: `mark i; dynAlloc; release i`, back in the scope's
  starting frame, or stopped at the allocation's `brk`;
* `body_exit`: the run's end, at an exit of the body (the function's end or an early return).

Calls in the body go through `bodyInvD_of_staysOut` (`AArch64Asm.Frame.Proof.DynFunction`).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm
open Kraken.AArch64.Stack
open Kraken.Stack
open AArch64Asm.Link
open AArch64Asm.Frame.CallExample (instr_of_mem_dirs)

@[expose] public section

namespace AArch64Asm.Frame

/-! ## Where a part's code is -/

/-- A part's code in `bodyProg` (an `earlyReturn`'s, the early epilogue). -/
def partCode (c : CheckedFrameConfig) (pt : FnPart) : Code := (pt.frag (epilogue c false)).prog

theorem bodyProg_cons (c : CheckedFrameConfig) (pt : FnPart) (ps : List FnPart) :
    bodyProg c (pt :: ps) = partCode c pt ++ bodyProg c ps := by
  cases pt <;> rfl

theorem bodyProg_append (c : CheckedFrameConfig) :
    ∀ pre ps : List FnPart, bodyProg c (pre ++ ps) = bodyProg c pre ++ bodyProg c ps
  | [], _ => rfl
  | pt :: pre, ps => by
    rw [List.cons_append, bodyProg_cons, bodyProg_cons, bodyProg_append c pre ps,
      List.append_assoc]

theorem exitsFrom_cons_mem (c : CheckedFrameConfig) {k x : Nat} {pt : FnPart}
    {ps : List FnPart} (h : x ∈ exitsFrom c k (pt :: ps)) :
    (pt = .earlyReturn ∧ x = k) ∨ x ∈ exitsFrom c (k + (partCode c pt).length) ps := by
  cases pt with
  | earlyReturn =>
    simp only [exitsFrom, List.mem_cons] at h
    exact h.imp (fun h => ⟨rfl, h⟩) id
  | _ => exact .inr h

theorem exitsFrom_ge (c : CheckedFrameConfig) :
    ∀ {k : Nat} {ps : List FnPart} {x : Nat}, x ∈ exitsFrom c k ps → k ≤ x
  | k, [], x, h => by simp only [exitsFrom, List.mem_singleton] at h; omega
  | k, _ :: _, x, h => by
    rcases exitsFrom_cons_mem c h with ⟨-, rfl⟩ | h
    · exact Nat.le_refl _
    · have := exitsFrom_ge c h; omega

/-- **The exits are outside a part that is not an early return**: before it, with the `ret` of
the exit's epilogue before it too, or after it. -/
theorem exitsFrom_outside (c : CheckedFrameConfig) {pt : FnPart} (hne : pt ≠ .earlyReturn)
    (post : List FnPart) :
    ∀ (pre : List FnPart) (k x : Nat), x ∈ exitsFrom c k (pre ++ pt :: post) →
      (k ≤ x ∧ x - k + (leave c).prog.length < (bodyProg c pre).length ∧
        (bodyProg c pre)[x - k + (leave c).prog.length]? = some retInstr) ∨
      k + (bodyProg c pre).length + (partCode c pt).length ≤ x
  | [], k, x, h => by
    rcases exitsFrom_cons_mem c h with ⟨h', -⟩ | h
    · exact absurd h' hne
    · have := exitsFrom_ge c h
      exact .inr (by simp only [bodyProg, List.length_nil, Nat.add_zero]; omega)
  | q :: pre, k, x, h => by
    rw [List.cons_append] at h
    rw [bodyProg_cons]
    rcases exitsFrom_cons_mem c h with ⟨rfl, rfl⟩ | h
    · refine .inl ⟨Nat.le_refl _, ?_, ?_⟩
      · simp [partCode, FnPart.frag, epilogue_prog]
      · rw [Nat.sub_self, Nat.zero_add, List.getElem?_append_left
          (by simp [partCode, FnPart.frag, epilogue_prog])]
        simp [partCode, FnPart.frag, epilogue_prog]
    · rcases exitsFrom_outside c hne post pre _ x h with ⟨h1, h2, h3⟩ | h
      · refine .inl ⟨by omega, by simp only [List.length_append]; omega, ?_⟩
        rw [List.getElem?_append_right (by omega)]
        rw [show x - k + (leave c).prog.length - (partCode c q).length =
          x - (k + (partCode c q).length) + (leave c).prog.length by omega]
        exact h3
      · exact .inr (by simp only [List.length_append]; omega)

/-- **A linked directive that is not a `bl sym`** is the directive. -/
theorem LinkedAs.get : ∀ {p q : Code} {i : Nat} {d : Directive}, LinkedAs p q →
    p[i]? = some d → (∀ sym, Seq.bl sym ≠ [d]) → q[i]? = some d
  | [], [], _, _, _, h, _ => by simp at h
  | d :: _, d' :: _, 0, _, ⟨hd, _⟩, h, hbl => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢
    subst h
    rcases hd with hd | ⟨sym, off, h', -⟩
    · exact hd
    · exact absurd h' (hbl sym)
  | _ :: _, _ :: _, i + 1, _, ⟨_, h⟩, hi, hbl => by
    simp only [List.getElem?_cons_succ] at hi ⊢
    exact LinkedAs.get h hi hbl

theorem MemShape.tail {d : Directive} {p : Code} (h : MemShape (d :: p)) : MemShape p :=
  fun j d' hj => (h (j + 1) d' (by simpa using hj)).imp id fun ⟨h1, h2⟩ => ⟨by simpa using h1, h2⟩

theorem not_bl_of_memShape {d : Directive} (h : keepsMemB d = true ∨ IsStore d) (sym : Label) :
    Seq.bl sym ≠ [d] := by
  intro he
  simp only [Seq.bl, List.cons.injEq, and_true] at he
  subst he
  rcases h with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · simp [keepsMemB, keepsMemOp] at h
  · cases h
  · cases h

/-- **Code with its memory shape is unchanged by linking**: it holds no `bl sym`. -/
theorem LinkedAs.eq_of_memShape : ∀ {p q : Code}, LinkedAs p q → MemShape p → q = p
  | [], [], _, _ => rfl
  | d :: _, d' :: _, ⟨hd, h⟩, hs => by
    rw [LinkedAs.eq_of_memShape h hs.tail]
    rcases hd with hd | ⟨sym, off, hbl, -⟩
    · rw [hd]
    · have h0 := hs 0 d rfl
      exact absurd hbl (not_bl_of_memShape (h0.imp id (·.2)) sym)

/-- **The directives of a part with its memory shape are instructions, but its labels**, none a
call or a `br`. -/
theorem MemShape.instr {p : Code} (h : MemShape p) {j : Nat} {d : Directive}
    (hd : p[j]? = some d) : (∃ l, d = .label l) ∨
      ∃ i, d = .instr i ∧ isCall d = false ∧ isBrDir d = false := by
  have h' := (h j d hd).imp id (·.2)
  cases d with
  | instr i =>
    obtain ⟨w, op⟩ := i
    refine .inr ⟨_, rfl, ?_, ?_⟩ <;> cases op <;> first
      | rfl
      | (exfalso; rcases h' with h' | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;>
          simp_all [keepsMemB, keepsMemOp])
  | label l => exact .inl ⟨_, rfl⟩
  | _ => rcases h' with h' | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> simp_all [keepsMemB]

/-! ## Addresses -/

/-- **Two addresses with a directive of positive size between them differ.** -/
theorem addrOf_ne_of_between {W : Code} [l : WellFormedLayout W] {i m i' : Nat} {d : Directive}
    (hd : W[m]? = some d) (hpos : 0 < l.size m) (h1 : i ≤ m) (h2 : m < i') :
    W.toExecutable.addrOf i' ≠ W.toExecutable.addrOf i := fun h => by
  have hs : W.toExecutable.sizeBefore i' = W.toExecutable.sizeBefore i :=
    Kraken.Program.sizeBefore_eq_of_addrOf_eq W h
  have hc : W.toExecutable.program[m]? = some {directive := d, size := l.size m} := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have h3 := W.toExecutable.sizeBefore_succ hc
  have h4 : W.toExecutable.sizeBefore i ≤ W.toExecutable.sizeBefore m :=
    W.toExecutable.sizeBefore_mono h1
  have h5 : W.toExecutable.sizeBefore (m + 1) ≤ W.toExecutable.sizeBefore i' :=
    W.toExecutable.sizeBefore_mono (show m + 1 ≤ i' by omega)
  simp only at h3
  omega

/-- **Two directives of positive size have different addresses.** -/
theorem addrOf_ne_of_pos₂ {W : Code} [l : WellFormedLayout W] {a b : Nat} {d d' : Directive}
    (ha : W[a]? = some d) (hpa : 0 < l.size a) (hb : W[b]? = some d') (hpb : 0 < l.size b)
    (hne : a ≠ b) : W.toExecutable.addrOf a ≠ W.toExecutable.addrOf b := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact fun he => addrOf_ne_of_between ha hpa (Nat.le_refl _) h he.symm
  · exact addrOf_ne_of_between hb hpb (Nat.le_refl _) h

/-- **At an instruction, the directives at its address hold no other instruction**: a test `f`
false at the instruction and at every non-instruction is false at every directive there. -/
theorem not_at_instr {W : Code} [WellFormedLayout W] {R : SymbolResolver} {k : Nat} {i : Instr}
    (hk : W[k]? = some (.instr i)) (f : Directive → Bool) (hfi : f (.instr i) = false)
    (hfo : ∀ d : Directive, (∀ i', d ≠ .instr i') → f d = false) :
    ¬∃ c ∈ (Executable.withResolver W.toExecutable R).directivesAtAddress
      (W.toExecutable.addrOf k), f c.directive = true := by
  rintro ⟨c, hc', hf⟩
  rw [Executable.directivesAtAddress_withResolver] at hc'
  cases hd : c.directive with
  | instr i' =>
    have := instr_of_mem_dirs hk hc' hd
    subst this
    rw [hd, hfi] at hf
    cases hf
  | _ => rw [hd, hfo _ (fun _ h => by cases h)] at hf; cases hf

theorem not_callAt_of_instr {W : Code} [WellFormedLayout W] {R : SymbolResolver} {k : Nat}
    {i : Instr} (hk : W[k]? = some (.instr i)) (h : isCall (.instr i) = false) (u : MachineData) :
    ¬CallAt (Executable.withResolver W.toExecutable R) ⟨u, W.toExecutable.addrOf k⟩ :=
  not_at_instr hk isCall h fun d hd => by
    cases d with
    | instr i' => exact absurd rfl (hd i')
    | _ => rfl

theorem not_brAt_of_instr {W : Code} [WellFormedLayout W] {R : SymbolResolver} {k : Nat}
    {i : Instr} (hk : W[k]? = some (.instr i)) (h : isBrDir (.instr i) = false) (u : MachineData) :
    ¬BrAt (Executable.withResolver W.toExecutable R) ⟨u, W.toExecutable.addrOf k⟩ :=
  not_at_instr hk isBrDir h fun d hd => by
    cases d with
    | instr i' => exact absurd rfl (hd i')
    | _ => rfl

/-! ## The body's invariant from the unwind cells -/

/-- The unwind cells are in memory: they hold in every state with the same memory. -/
theorem UnwindCells.of_dmem {cfg : FrameConfig} {ra : Int64} {t s u : MachineData}
    (h : UnwindCells cfg ra t s) (he : s.dmem = u.dmem) : UnwindCells cfg ra t u := by
  unfold UnwindCells at h ⊢
  rw [← he]
  exact h

/-- **`BodyInvD` from the unwind cells**, at a state of a dynamic frame where no call and no `br`
is: with `x29 = F` (`BodyInvD`'s premise), the frame pointer's unwind register is right
(`dyn_fpToCfa`), and a dynamic frame has a record. -/
theorem bodyInvD_of_cells {c : CheckedFrameConfig} (hdyn : c.cfg.dynamic = true) {ra : Int64}
    {t : MachineData} {X : Executable} {InBody ValidEntry : Int64 → Prop}
    {OwnF : MachineData → Int64 → MachineState → Prop} {Targets : Int64 → Int64 → Prop}
    {u : MachineState} (hu : UnwindCells c.cfg ra t u.data) (hc : ¬CallAt X u)
    (hb : ¬BrAt X u) : BodyInvD c.cfg ra t X InBody OwnF ValidEntry Targets u := by
  intro _ hfp
  refine ⟨⟨hu, fun hr => ?_, fun f hf => ?_⟩, fun h => absurd h hc, fun h => absurd h hb⟩
  · rw [geometry_record, c.cfg.dynamic_record hdyn] at hr; cases hr
  · rw [dyn_fpToCfa hdyn] at hf
    cases hf
    exact hfp

/-- `bodyInvD_of_cells` at trace level. -/
theorem bodyInvPD_of_cells {c : CheckedFrameConfig} (hdyn : c.cfg.dynamic = true) {ra : Int64}
    {t : MachineData} {X : Executable} {InBody ValidEntry : Int64 → Prop}
    {OwnF : MachineData → Int64 → MachineState → Prop} {Targets : Int64 → Int64 → Prop}
    {u : MachineState} (hu : UnwindCells c.cfg ra t u.data) (hc : ¬CallAt X u)
    (hb : ¬BrAt X u) : BodyInvPD c.cfg ra t X InBody OwnF ValidEntry Targets u := by
  intro hin hfp
  obtain ⟨h1, -, -⟩ := bodyInvD_of_cells (InBody := InBody) (OwnF := OwnF)
    (ValidEntry := ValidEntry) (Targets := Targets) hdyn hu hc hb hin hfp
  exact ⟨h1, fun h => absurd h hc, fun h => absurd h hb⟩

/-! ## A part of the body -/

/-- **What the part lemmas ask of the body's invariant `I` and stop**: `I` at every state with the
unwind cells, aligned, where no call and no `br` is (`BodyInvD`, `BodyInvPD`:
`bodyInvD_of_cells`); and a stop is at an exit, at a trap of the body, or out of the function's
code (`FunctionContractPD`'s return, for an `ra` out of it). -/
structure BodyFrame (c : CheckedFrameConfig) (parts : List FnPart) (before fl after : Code)
    [Layout (before ++ (fl ++ after))] (Rs : SymbolResolver) (ra : Int64) (t : MachineData)
    (I stop : MachineState → Prop) : Prop where
  inv : ∀ u : MachineState, UnwindCells c.cfg ra t u.data → SpAligned u.data →
    ¬CallAt (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) u →
    ¬BrAt (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) u → I u
  stop : ∀ u, stop u →
    (∃ x, (x ∈ exits c parts ∨ DynTrapAt c parts x) ∧
      u.pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + x)) ∨
    ∀ j < fl.length, u.pc ≠ (before ++ (fl ++ after)).toExecutable.addrOf (before.length + j)

section Part

variable {c : CheckedFrameConfig} {parts : List FnPart} {before fl after : Code}
  [lW : WellFormedLayout (before ++ (fl ++ after))] {Rs : SymbolResolver} {ra : Int64}
  {t : MachineData} {I stop : MachineState → Prop}

/-- **A part of the body, with `I` at each of its states** (step 21.5b's part lemma). A part
`pt` of the body (`parts = pre ++ pt :: post`), not an early return, whose code keeps memory but
for a final store (`MemShape`), label-closed and resolver-free, run in its own executable from
`s` (at every layout: a `FragmentSpec`, or a run to a trap) to some index `j` with `P j`, is a
run of the function's unit, at the part's place `|enter| + |bodyProg pre|` in the body, with
`I` at every state and no stop (`BodyFrame`), given the unwind cells at `s`, and the
continuation from its end (`hk`, with the memory as at `s` unless at the part's end). -/
theorem body_part (hB : BodyFrame c parts before fl after Rs ra t I stop) {name : String}
    (hlink : LinkedAs (fnProg c name parts) fl) {pre post : List FnPart} {pt : FnPart}
    (hparts : parts = pre ++ pt :: post) (hne : pt ≠ .earlyReturn)
    (hp : MemShape (partCode c pt)) (hcl : alignedMachine.Closed (partCode c pt))
    (hfree : resolverFreeB (partCode c pt) = true) {Q : MachineState → Prop} {s : MachineData}
    (hcells : UnwindCells c.cfg ra t s) {P : Nat → MachineData → Prop}
    (h : ∀ [WellFormedLayout (partCode c pt)],
      Eventually (alignedStep (partCode c pt).toExecutable)
        (fun st => ∃ j ≤ (partCode c pt).length,
          st.pc = (partCode c pt).toExecutable.addrOf j ∧ P j st.data)
        ⟨s, (partCode c pt).toExecutable.addrOf 0⟩)
    (hk : ∀ j u, j ≤ (partCode c pt).length → P j u →
      (u.dmem = s.dmem ∨ (before ++ (fl ++ after)).toExecutable.addrOf
          (before.length + (enter c).prog.length + (bodyProg c pre).length + j) =
        (before ++ (fl ++ after)).toExecutable.addrOf (before.length + (enter c).prog.length +
          (bodyProg c pre).length + (partCode c pt).length)) →
      Always I (gstepUntil alignedMachine SpAligned
          (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
        ⟨u, (before ++ (fl ++ after)).toExecutable.addrOf
          (before.length + (enter c).prog.length + (bodyProg c pre).length + j)⟩) :
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ := by
  have htrapW := fun x (hx : DynTrapAt c parts x) =>
    DynTrapAt.brk_at (before := before) (after := after) hlink hx
  have hexits : ∀ x ∈ exits c parts, _ := fun x hx => by
    rw [hparts] at hx; exact exitsFrom_outside c hne post pre 0 x hx
  have hflen := LinkedAs.length_eq hlink
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  rw [hparts, bodyProg_append, bodyProg_cons] at hb
  obtain ⟨b1, b23, rfl, h1, h23⟩ := LinkedAs.split hb
  obtain ⟨b2, b3, rfl, h2, -⟩ := LinkedAs.split h23
  have he2 := LinkedAs.eq_of_memShape h2 hp
  subst he2
  have hlen1 := LinkedAs.length_eq h1
  have hlenE : (enter c (probeLabel name)).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length _ _
  have hW : before ++ (((enter c (probeLabel name)).prog ++ ((b1 ++ (partCode c pt ++ b3)) ++
      (epilogue c).prog)) ++ after) = (before ++ (enter c (probeLabel name)).prog ++ b1) ++
      (partCode c pt ++ (b3 ++ (epilogue c).prog ++ after)) := by simp
  obtain ⟨lp, hsub⟩ := sub_of_eq hW
  have hidx : (before ++ (enter c (probeLabel name)).prog ++ b1).length =
      before.length + (enter c).prog.length + (bodyProg c pre).length := by
    simp only [List.length_append, hlenE, hlen1]
  rw [hidx] at hsub
  -- the unit's directives before the part are `b1`'s
  have hb1 : ∀ y < (bodyProg c pre).length,
      (before ++ (((enter c (probeLabel name)).prog ++ ((b1 ++ (partCode c pt ++ b3)) ++
        (epilogue c).prog)) ++ after))[before.length + (enter c).prog.length + y]? = b1[y]? := by
    intro y hy
    rw [hW, List.getElem?_append_left (by simp [← hlen1, hlenE]; omega),
      show before.length + (enter c).prog.length + y =
        (before ++ (enter c (probeLabel name)).prog).length + y by simp [hlenE],
      List.getElem?_append_right (by simp), Nat.add_sub_cancel_left]
  refine always_of_part hsub hcl hfree Rs hp (@h lp) ?_ ?_
  · intro j d u hd hpos hmem ⟨P', hstep⟩
    have hjlt : j < (partCode c pt).length := (List.getElem?_eq_some_iff.mp hd).1
    have hWd := (hsub.get j hjlt).trans hd
    rcases hp.instr hd with ⟨l, rfl⟩ | ⟨i, rfl, hcall, hbr⟩
    · simp [Kraken.Layout.size, hd] at hpos
    have hposW := size_pos_of_instr hWd
    refine ⟨BodyFrame.inv hB ⟨u, _⟩ (hcells.of_dmem hmem.symm) hstep.1
      (not_callAt_of_instr hWd hcall u) (not_brAt_of_instr hWd hbr u), fun hs => ?_⟩
    rcases hB.stop _ hs with ⟨x, hx | hx, hpc⟩ | hout
    · rcases hexits x hx with ⟨-, h2, h3⟩ | h2
      · rw [Nat.sub_zero] at h2 h3
        have hret := (hb1 _ h2).trans (LinkedAs.get h1 h3 (fun sym h => by
          simp [Seq.bl, retInstr, Emit.ins] at h))
        exact addrOf_ne_of_between (i := before.length + (enter c).prog.length + x)
          (i' := before.length + (enter c).prog.length + (bodyProg c pre).length + j)
          (by rw [← Nat.add_assoc] at hret; exact hret) (size_pos_of_instr (by
            rw [← Nat.add_assoc] at hret; exact hret)) (by omega) (by omega) hpc
      · exact addrOf_ne_of_between hWd hposW (Nat.le_refl _) (by omega) hpc.symm
    · have hWt := htrapW x hx
      by_cases hxe : x = (bodyProg c pre).length + j
      · subst hxe
        rw [← Nat.add_assoc, hWd] at hWt
        cases hWt
        exact @not_alignedStep_trap _ lp j hd u _ hstep
      · exact addrOf_ne_of_pos₂ hWd hposW hWt (size_pos_of_instr hWt) (by omega) hpc
    · refine hout ((enter c).prog.length + (bodyProg c pre).length + j) ?_ (by
        rw [← Nat.add_assoc, ← Nat.add_assoc])
      simp only [List.length_append] at hflen ⊢
      rw [hlenE]
      omega
  · rintro ⟨u, pc⟩ ⟨j, hj, hpc, hP⟩ hm
    dsimp only at hpc hP hm
    subst hpc
    rw [hsub.addr j hj] at hm ⊢
    exact hk j u hj hP hm

end Part

/-! ## Exits and traps -/

/-- **A dynamic frame's epilogue begins `add sp, x29, #0`** (`atExit_dyn`). -/
theorem leave_head_dyn {c : CheckedFrameConfig} (hd : c.cfg.dynamic = true) :
    ∃ rest, (leave c).prog = addImm spReg (xs .X29) 0 :: rest := by
  have hsh := c.cfg.dynamic_shape hd (c.cfg.valid_layoutValid c.valid)
  have hprog : (leave c).prog = stepProg defaultProbeLabel .fromFp ++
      ((geometry c.cfg).reloadProg.prog ++ popProg c.cfg.P) := by
    show (geometry c.cfg).leaveProg = _
    rw [Geometry.leaveProg_eq_snoc _ (by rw [geometry_epilogue, c.cfg.epilogue_dyn hd hsh])]
    rfl
  exact ⟨_, hprog⟩

/-- **At an exit, an instruction that is neither a call nor a `br`**: the epilogue's first. -/
theorem exit_instr {c : CheckedFrameConfig} (hd : c.cfg.dynamic = true) {parts : List FnPart}
    {name : String} {before fl after : Code} (hlink : LinkedAs (fnProg c name parts) fl)
    {x : Nat} (hx : x ∈ exits c parts) :
    ∃ i, (before ++ (fl ++ after))[before.length + (enter c).prog.length + x]? = some (.instr i) ∧
      isCall (.instr i) = false ∧ isBrDir (.instr i) = false := by
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  obtain ⟨A, C, hW, hA⟩ := exit_split (before := before) (after := after)
    (lbl := probeLabel name) hb hx
  obtain ⟨rest, hr⟩ := leave_head_dyn hd
  refine ⟨⟨.W64, .ADD_e spReg (xs .X29) (imm12 0 false)⟩, ?_, rfl, rfl⟩
  rw [show before ++ (((enter c (probeLabel name)).prog ++ (bfl ++ (epilogue c).prog)) ++ after) =
    before ++ ((enter c (probeLabel name)).prog ++ (bfl ++ (epilogue c).prog) ++ after) from rfl]
    at hW
  rw [hW, ← hA, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hr]
  rfl

/-- **`x29` is the frame pointer** in every state of `FrameInvD`: an exit's `atExitD`. -/
theorem FrameInvD.x29_dynFp {c : CheckedFrameConfig} {e : Nat} {L Out R : Mem 64 → Prop}
    {ra : Int64} {gh : DynGhost} {t s : MachineData} (h : FrameInvD c.cfg e L Out R ra gh t s) :
    s.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec := by
  rw [h.2.2.2.2.2.2.2.1 _ (dyn_fpToCfa h.1), dynFp, geometry_P]

section Ends

variable {c : CheckedFrameConfig} {parts : List FnPart} {before fl after : Code}
  [lW : WellFormedLayout (before ++ (fl ++ after))] {Rs : SymbolResolver} {ra : Int64}
  {t : MachineData} {I stop : MachineState → Prop}

/-- **The body's run at an exit**: it stops there (in a dynamic frame, with `I`, from the unwind
cells). -/
theorem body_exit (hB : BodyFrame c parts before fl after Rs ra t I stop)
    (hd : c.cfg.dynamic = true) {name : String} (hlink : LinkedAs (fnProg c name parts) fl)
    {x : Nat} (hx : x ∈ exits c parts) {Q : MachineState → Prop} {s : MachineData}
    (hcells : UnwindCells c.cfg ra t s) (ha : SpAligned s)
    (hQ : Q ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
      (before.length + (enter c).prog.length + x)⟩) :
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + x)⟩ := by
  obtain ⟨i, hi, hc, hb⟩ := exit_instr (before := before) (after := after) hd hlink hx
  exact .done _ ⟨hB.inv _ hcells ha (not_callAt_of_instr hi hc s) (not_brAt_of_instr hi hb s), hQ⟩

/-- **The body's run at a trap**: it stops there, with `I` from the unwind cells. -/
theorem body_trapped (hB : BodyFrame c parts before fl after Rs ra t I stop) {name : String}
    (hlink : LinkedAs (fnProg c name parts) fl) {x : Nat} (hx : DynTrapAt c parts x)
    {Q : MachineState → Prop} {s : MachineData} (hcells : UnwindCells c.cfg ra t s)
    (ha : SpAligned s)
    (hQ : Q ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
      (before.length + (enter c).prog.length + x)⟩) :
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + x)⟩ := by
  have hi := DynTrapAt.brk_at (before := before) (after := after) hlink hx
  exact .done _ ⟨hB.inv _ hcells ha (not_callAt_of_instr hi rfl s) (not_brAt_of_instr hi rfl s),
    hQ⟩

end Ends

/-! ## The parts -/

section Parts

variable {c : CheckedFrameConfig} {parts : List FnPart} {before fl after : Code}
  [lW : WellFormedLayout (before ++ (fl ++ after))] {Rs : SymbolResolver} {ra : Int64}
  {t : MachineData} {I stop Q : MachineState → Prop} {name : String}
  {pre post : List FnPart}

/-- **A part with a `FragmentSpec`** (a code part that keeps memory, or a dynamic-area part):
`body_part` to the part's end. -/
theorem body_fragment (hB : BodyFrame c parts before fl after Rs ra t I stop)
    (hlink : LinkedAs (fnProg c name parts) fl) {pt : FnPart}
    (hparts : parts = pre ++ pt :: post) (hne : pt ≠ .earlyReturn)
    (hp : MemShape (partCode c pt)) (hcl : alignedMachine.Closed (partCode c pt))
    (hfree : resolverFreeB (partCode c pt) = true) {A : MachineData → Prop}
    {B : MachineData → MachineData → Prop}
    (h : ∀ [WellFormedLayout (partCode c pt)], Kraken.FragmentSpec alignedStep (partCode c pt) A B)
    {s : MachineData} (hs : A s) (hcells : UnwindCells c.cfg ra t s)
    (hk : ∀ u, B s u →
      Always I (gstepUntil alignedMachine SpAligned
          (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
        ⟨u, (before ++ (fl ++ after)).toExecutable.addrOf (before.length +
          (enter c).prog.length + (bodyProg c pre).length + (partCode c pt).length)⟩) :
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ :=
  body_part hB hlink hparts hne hp hcl hfree hcells
    (P := fun j u => j = (partCode c pt).length ∧ B s u)
    (fun {l} => by
      have := h s hs
      rw [show l.start = (partCode c pt).toExecutable.addrOf 0 by
        rw [Kraken.Executable.addrOf_zero]; rfl] at this
      exact eventually_weaken _ _ _ _ (fun st hst => ⟨_, Nat.le_refl _, hst.1, rfl, hst.2⟩) this)
    (fun _ u _ hP _ => by rw [hP.1]; exact hk u hP.2)

/-- **A part run to a `brk` of its code** (an allocation's or a release's failed check): the run
stops there, a trap of the body (`ht`), with the memory as at the start. -/
theorem body_trapRun (hB : BodyFrame c parts before fl after Rs ra t I stop)
    (hlink : LinkedAs (fnProg c name parts) fl) {pt : FnPart}
    (hparts : parts = pre ++ pt :: post) (hne : pt ≠ .earlyReturn)
    (hp : MemShape (partCode c pt)) (hcl : alignedMachine.Closed (partCode c pt))
    (hfree : resolverFreeB (partCode c pt) = true) {jt : Nat}
    (hjt : (partCode c pt)[jt]? = some trapInstr)
    (ht : DynTrapAt c parts ((bodyProg c pre).length + jt)) {B : MachineData → Prop}
    {s : MachineData}
    (h : ∀ [WellFormedLayout (partCode c pt)],
      Eventually (alignedStep (partCode c pt).toExecutable)
        (fun st => st.pc = (partCode c pt).toExecutable.addrOf jt ∧ B st.data)
        ⟨s, (partCode c pt).toExecutable.addrOf 0⟩)
    (hcells : UnwindCells c.cfg ra t s)
    (hQ : ∀ u, B u → u.dmem = s.dmem → SpAligned u ∧
      Q ⟨u, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length + jt)⟩) :
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ := by
  have hjlt : jt < (partCode c pt).length := (List.getElem?_eq_some_iff.mp hjt).1
  have hWt := DynTrapAt.brk_at (before := before) (after := after) hlink ht
  refine body_part hB hlink hparts hne hp hcl hfree hcells (P := fun j u => j = jt ∧ B u)
    (fun {_} => eventually_weaken _ _ _ _ (fun st hst => ⟨jt, Nat.le_of_lt hjlt, hst.1, rfl,
      hst.2⟩) h) ?_
  rintro j u - ⟨rfl, hu⟩ hm
  have hm' : u.dmem = s.dmem := hm.resolve_right fun he => by
    have hWt' := hWt
    rw [← Nat.add_assoc] at hWt'
    exact addrOf_ne_of_pos (n := (partCode c pt).length - j) hWt' (size_pos_of_instr hWt')
      (by omega) (by rw [Nat.add_assoc _ j, Nat.add_sub_cancel' (Nat.le_of_lt hjlt)]; exact he.symm)
  obtain ⟨ha, hq⟩ := hQ u hu hm'
  rw [Nat.add_assoc (before.length + _)] at hq ⊢
  exact body_trapped hB hlink ht (hcells.of_dmem hm'.symm) ha hq

end Parts

/-! ## The dynamic-area parts -/

/-- The code of an allocation keeps memory, is label-closed and resolver-free. -/
theorem dynAlloc_part {cfg : FrameConfig} {size : DynSize} {dst : XReg} {lbl : String}
    {la : Nat} {f : Fragment} (hf : AArch64Asm.Frame.dynAlloc cfg size dst lbl la = .ok f) :
    MemShape f.prog ∧ alignedMachine.Closed f.prog ∧ resolverFreeB f.prog = true := by
  refine ⟨?_, dynAlloc_closed hf, ?_⟩ <;> rw [(dynAlloc_ok hf).1]
  · exact MemShape.of_all (dynAlloc_keepsMem _ _ _ _ _)
  · exact dynAlloc_symFree _ _ _ _ _

/-- The code of a mark keeps memory but for its final store. -/
theorem mark_part {cfg : FrameConfig} {i : Nat} {f : Fragment}
    (hf : AArch64Asm.Frame.mark cfg i = .ok f) :
    MemShape f.prog ∧ alignedMachine.Closed f.prog ∧ resolverFreeB f.prog = true := by
  rw [(mark_ok hf).1]
  exact ⟨markProg_memShape _, markProg_closed _, markProg_symFree _⟩

/-- The code of a release keeps memory. -/
theorem release_part {cfg : FrameConfig} {i : Nat} {lbl : String} {f : Fragment}
    (hf : AArch64Asm.Frame.release cfg i lbl = .ok f) :
    MemShape f.prog ∧ alignedMachine.Closed f.prog ∧ resolverFreeB f.prog = true := by
  rw [(release_ok hf).1]
  exact ⟨.of_all (releaseProg_keepsMem _ _), releaseProg_closed _ _, releaseProg_symFree _ _⟩

theorem FrameInvD.outPad_lt {cfg : FrameConfig} {e : Nat} {L Out R : Mem 64 → Prop}
    {ra : Int64} {gh : DynGhost} {t s : MachineData} (h : FrameInvD cfg e L Out R ra gh t s) :
    cfg.outPad < 2 ^ 64 := by
  have hroom := h.2.2.1
  have := cfg.outPad_le_A_b
  have : cfg.N = cfg.P + cfg.A_b := rfl
  have := t.regs.SP.toBitVec.isLt
  simp only [geometry_N] at hroom
  omega

theorem OnlyChanges.spAligned {d : Clobbers} (hd : d.sp = false) {s u : MachineData}
    (h : OnlyChanges d s u) (ha : SpAligned s) : SpAligned u := by
  show u.regs.SP.toBitVec.toNat % 16 = 0
  rw [h.2.2.1 hd]
  exact ha

theorem OnlyChanges.dmem {d : Clobbers} {s u : MachineData} (h : OnlyChanges d s u) :
    u.dmem = s.dmem :=
  (memory_eq_iff.mp h.1).1

section DynParts

variable {c : CheckedFrameConfig} {parts : List FnPart} {before fl after : Code}
  [lW : WellFormedLayout (before ++ (fl ++ after))] {Rs : SymbolResolver} {ra : Int64}
  {t : MachineData} {I stop Q : MachineState → Prop} {name : String}
  {pre post : List FnPart} {e : Nat} {L Out R : Mem 64 → Prop} {gh : DynGhost}

/-- **An allocation in the body** (`FrameInvD.dynAlloc`, with `I` at each state of its checks,
its descent loop and its result), when it does not trap. -/
theorem body_dynAlloc (hB : BodyFrame c parts before fl after Rs ra t I stop)
    (hlink : LinkedAs (fnProg c name parts) fl) {size : DynSize} {dst : XReg} {lbl : String}
    {la : Nat} {f : Fragment} (hparts : parts = pre ++ .dynAlloc size dst lbl la f :: post)
    (hf : AArch64Asm.Frame.dynAlloc c.cfg size dst lbl la = .ok f) {s : MachineData}
    (N : BitVec 64) :
    let g := geometry c.cfg
    let B := g.bodySp t.regs.SP.toBitVec
    let C := dynSp B gh.blocks
    let T := dynTarget C N (max 4 la) c.cfg.outPad
    FrameInvD c.cfg e L Out R ra gh t s → size.value s.regs = N →
    N.toNat ≤ C.toNat → c.cfg.outPad ≤ (dynBlock C N (max 4 la)).toNat → B.toNat - e ≤ T.toNat →
    (∀ u, FrameInvD c.cfg e L (Owned g.out T) R ra (gh.allocFrom C (dynNewBlock g.out C T Out))
        t u → OnlyChanges f.clobbers s u →
        (u.regs.getXReg dst).toBitVec = dynBlock C N (max 4 la) →
      Always I (gstepUntil alignedMachine SpAligned
          (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
        ⟨u, (before ++ (fl ++ after)).toExecutable.addrOf (before.length +
          (enter c).prog.length + (bodyProg c pre).length + f.prog.length)⟩) →
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ := by
  intro g B C T hF hN h1 h2 h3 hk
  obtain ⟨hp, hcl, hfree⟩ := dynAlloc_part hf
  have hspec := fun [_l : WellFormedLayout f.prog] =>
    FrameInvD.dynAlloc (e := e) (L := L) (Out := Out) (R := R) (ra := ra) (gh := gh) (t := t) hf N
      h1 h2 h3
  exact body_fragment hB hlink hparts (fun h => by cases h) hp hcl hfree (fun {l} => @hspec l)
    ⟨hF, hN⟩
    hF.unwindCells fun u ⟨hu1, hu2, hu3⟩ => hk u hu1 hu2 hu3

/-- **An allocation in the body that traps** (`dynAlloc_trap`: its size or block would wrap):
the run stops at its `brk`, a trap of the body, with `I` at each state before. -/
theorem body_dynAlloc_trap (hB : BodyFrame c parts before fl after Rs ra t I stop)
    (hlink : LinkedAs (fnProg c name parts) fl) {size : DynSize} {dst : XReg} {lbl : String}
    {la : Nat} {f : Fragment} (hparts : parts = pre ++ .dynAlloc size dst lbl la f :: post)
    (hf : AArch64Asm.Frame.dynAlloc c.cfg size dst lbl la = .ok f) {s : MachineData}
    (hF : FrameInvD c.cfg e L Out R ra gh t s)
    (hfail : ¬((size.value s.regs).toNat ≤ s.regs.SP.toBitVec.toNat ∧
      c.cfg.outPad ≤ (dynBlock s.regs.SP.toBitVec (size.value s.regs) (max 4 la)).toNat))
    (hQ : ∀ u, OnlyChanges dynCheckClobbers s u →
      Q ⟨u, (before ++ (fl ++ after)).toExecutable.addrOf (before.length +
        (enter c).prog.length + (bodyProg c pre).length + dynTrapIdx size c.cfg.outPad)⟩) :
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ := by
  obtain ⟨hp, hcl, hfree⟩ := dynAlloc_part hf
  have hprog := (dynAlloc_ok hf).1
  have hc : CodeAt f.prog 0 (dynAllocProg size (max 4 la) c.cfg.outPad lbl) :=
    hprog ▸ CodeAt.left (CodeAt.refl _)
  refine body_trapRun hB hlink hparts (fun h => by cases h) hp hcl hfree
    (B := OnlyChanges dynCheckClobbers s) (jt := dynTrapIdx size c.cfg.outPad)
    (by have := dynTrap_brk hc; rwa [Nat.zero_add] at this)
    (by rw [hparts]; exact DynTrapAt.of_dynAlloc hf) (fun {l} => ?_) hF.unwindCells
    fun u hu _ => ⟨hu.spAligned rfl hF.sp_aligned, hQ u hu⟩
  letI : WellFormedLayout f.prog := l
  have := dynAlloc_trap (R := Executable.resolver f.prog.toExecutable) hF.outPad_lt hc
    hF.sp_aligned hfail
  unfold ARun at this
  rw [alignedStep_withResolver_resolver, Nat.zero_add] at this
  exact this

/-- **An `alloca` in the body**: `body_dynAlloc`. -/
theorem body_alloca (hB : BodyFrame c parts before fl after Rs ra t I stop)
    (hlink : LinkedAs (fnProg c name parts) fl) {size : DynSize} {dst : XReg} {lbl : String}
    {la : Nat} {f : Fragment} (hparts : parts = pre ++ .alloca size dst lbl la f :: post)
    (hf : AArch64Asm.Frame.alloca c.cfg size dst lbl la = .ok f) {s : MachineData}
    (N : BitVec 64) :
    let g := geometry c.cfg
    let B := g.bodySp t.regs.SP.toBitVec
    let C := dynSp B gh.blocks
    let T := dynTarget C N (max 4 la) c.cfg.outPad
    FrameInvD c.cfg e L Out R ra gh t s → size.value s.regs = N →
    N.toNat ≤ C.toNat → c.cfg.outPad ≤ (dynBlock C N (max 4 la)).toNat → B.toNat - e ≤ T.toNat →
    (∀ u, FrameInvD c.cfg e L (Owned g.out T) R ra (gh.allocFrom C (dynNewBlock g.out C T Out))
        t u → OnlyChanges f.clobbers s u →
        (u.regs.getXReg dst).toBitVec = dynBlock C N (max 4 la) →
      Always I (gstepUntil alignedMachine SpAligned
          (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
        ⟨u, (before ++ (fl ++ after)).toExecutable.addrOf (before.length +
          (enter c).prog.length + (bodyProg c pre).length + f.prog.length)⟩) →
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ := by
  intro g B C T hF hN h1 h2 h3 hk
  obtain ⟨hp, hcl, hfree⟩ := dynAlloc_part (alloca_ok hf).2
  have hspec := fun [_l : WellFormedLayout f.prog] =>
    FrameInvD.alloca (e := e) (L := L) (Out := Out) (R := R) (ra := ra) (gh := gh) (t := t) hf N
      h1 h2 h3
  exact body_fragment hB hlink hparts (fun h => by cases h) hp hcl hfree (fun {l} => @hspec l)
    ⟨hF, hN⟩
    hF.unwindCells fun u ⟨hu1, hu2, hu3⟩ => hk u hu1 hu2 hu3

/-- **An `alloca` in the body that traps**: `body_dynAlloc_trap`. -/
theorem body_alloca_trap (hB : BodyFrame c parts before fl after Rs ra t I stop)
    (hlink : LinkedAs (fnProg c name parts) fl) {size : DynSize} {dst : XReg} {lbl : String}
    {la : Nat} {f : Fragment} (hparts : parts = pre ++ .alloca size dst lbl la f :: post)
    (hf : AArch64Asm.Frame.alloca c.cfg size dst lbl la = .ok f) {s : MachineData}
    (hF : FrameInvD c.cfg e L Out R ra gh t s)
    (hfail : ¬((size.value s.regs).toNat ≤ s.regs.SP.toBitVec.toNat ∧
      c.cfg.outPad ≤ (dynBlock s.regs.SP.toBitVec (size.value s.regs) (max 4 la)).toNat))
    (hQ : ∀ u, OnlyChanges dynCheckClobbers s u →
      Q ⟨u, (before ++ (fl ++ after)).toExecutable.addrOf (before.length +
        (enter c).prog.length + (bodyProg c pre).length + dynTrapIdx size c.cfg.outPad)⟩) :
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ := by
  have hf' := (alloca_ok hf).2
  obtain ⟨hp, hcl, hfree⟩ := dynAlloc_part hf'
  have hc : CodeAt f.prog 0 (dynAllocProg size (max 4 la) c.cfg.outPad lbl) :=
    (dynAlloc_ok hf').1 ▸ CodeAt.left (CodeAt.refl _)
  refine body_trapRun hB hlink hparts (fun h => by cases h) hp hcl hfree
    (B := OnlyChanges dynCheckClobbers s) (jt := dynTrapIdx size c.cfg.outPad)
    (by have := dynTrap_brk hc; rwa [Nat.zero_add] at this)
    (by rw [hparts]; exact DynTrapAt.of_alloca hf) (fun {l} => ?_) hF.unwindCells
    fun u hu _ => ⟨hu.spAligned rfl hF.sp_aligned, hQ u hu⟩
  letI : WellFormedLayout f.prog := l
  have := dynAlloc_trap (R := Executable.resolver f.prog.toExecutable) hF.outPad_lt hc
    hF.sp_aligned hfail
  unfold ARun at this
  rw [alignedStep_withResolver_resolver, Nat.zero_add] at this
  exact this

/-- **A mark in the body** (`FrameInvD.mark`). -/
theorem body_mark (hB : BodyFrame c parts before fl after Rs ra t I stop)
    (hlink : LinkedAs (fnProg c name parts) fl) {i : Nat} {f : Fragment}
    (hparts : parts = pre ++ .mark i f :: post) (hf : AArch64Asm.Frame.mark c.cfg i = .ok f)
    {s : MachineData}
    (hF : FrameInvD c.cfg e (Owned 8 ((geometry c.cfg).markAddr t.regs.SP.toBitVec i) ⋆ L) Out R
      ra gh t s)
    (hk : ∀ u, FrameInvD c.cfg e L Out R ra (gh.mark i s.regs.SP) t u → markClobbers.Agree s u →
      u.unknownMem = s.unknownMem →
      Always I (gstepUntil alignedMachine SpAligned
          (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
        ⟨u, (before ++ (fl ++ after)).toExecutable.addrOf (before.length +
          (enter c).prog.length + (bodyProg c pre).length + f.prog.length)⟩) :
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ := by
  obtain ⟨hp, hcl, hfree⟩ := mark_part hf
  have hspec := fun [_l : WellFormedLayout f.prog] =>
    FrameInvD.mark (e := e) (L := L) (Out := Out) (R := R) (ra := ra) (gh := gh) (t := t) hf
  exact body_fragment hB hlink hparts (fun h => by cases h) hp hcl hfree (fun {l} => @hspec l) hF
    hF.unwindCells fun u ⟨hu1, hu2, hu3⟩ => hk u hu1 hu2 hu3

/-- **A release in the body** (`FrameInvD.release`): to a live mark, it does not trap. -/
theorem body_release (hB : BodyFrame c parts before fl after Rs ra t I stop)
    (hlink : LinkedAs (fnProg c name parts) fl) {i k : Nat} {lbl : String} {f : Fragment}
    (hparts : parts = pre ++ .release i lbl f :: post)
    (hf : AArch64Asm.Frame.release c.cfg i lbl = .ok f) {v : UInt64}
    (hv : gh.marks[k]? = some (i, v)) {s : MachineData}
    (hF : FrameInvD c.cfg e L Out R ra gh t s)
    (hk : ∀ u, FrameInvD c.cfg e
        ((geometry c.cfg).MarkCells t.regs.SP.toBitVec (gh.freed k) ⋆ L)
        (Owned (geometry c.cfg).out v.toBitVec) R ra (gh.release k v.toBitVec) t u →
      OnlyChanges releaseClobbers s u → u.regs.SP = v →
      Always I (gstepUntil alignedMachine SpAligned
          (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
        ⟨u, (before ++ (fl ++ after)).toExecutable.addrOf (before.length +
          (enter c).prog.length + (bodyProg c pre).length + f.prog.length)⟩) :
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ := by
  obtain ⟨hp, hcl, hfree⟩ := release_part hf
  have hspec := fun [_l : WellFormedLayout f.prog] =>
    FrameInvD.release (e := e) (L := L) (Out := Out) (R := R) (ra := ra) (gh := gh) (t := t) hf hv
  exact body_fragment hB hlink hparts (fun h => by cases h) hp hcl hfree (fun {l} => @hspec l) hF
    hF.unwindCells fun u ⟨hu1, hu2, hu3⟩ => hk u hu1 hu2 hu3

/-- **A release in the body that traps** (`release_trap`: the value in the mark's slot is below
`sp`, so it is no live mark): the run stops at its `brk`, a trap of the body. -/
theorem body_release_trap (hB : BodyFrame c parts before fl after Rs ra t I stop)
    (hlink : LinkedAs (fnProg c name parts) fl) {i : Nat} {lbl : String} {f : Fragment}
    (hparts : parts = pre ++ .release i lbl f :: post)
    (hf : AArch64Asm.Frame.release c.cfg i lbl = .ok f) {s : MachineData} {A : BitVec 64}
    {v : UInt64} {F : Mem 64 → Prop} (ha : SpAligned s) (hcells : UnwindCells c.cfg ra t s)
    (hA : (s.regs.getXReg .X29).toBitVec - .ofNat 64 ((geometry c.cfg).markFromFp i) = A)
    (hm : s.dmem =⋆ Cell v A ⋆ F) (hlt : v.toBitVec.toNat < s.regs.SP.toBitVec.toNat)
    (hQ : ∀ u, OnlyChanges { xregs := [.X16, .X17], nzcv := true } s u →
      Q ⟨u, (before ++ (fl ++ after)).toExecutable.addrOf (before.length +
        (enter c).prog.length + (bodyProg c pre).length +
          relTrapIdx ((geometry c.cfg).markFromFp i))⟩) :
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ := by
  obtain ⟨hp, hcl, hfree⟩ := release_part hf
  have hc : CodeAt f.prog 0 (releaseProg ((geometry c.cfg).markFromFp i) lbl) :=
    (release_ok hf).1 ▸ CodeAt.refl _
  refine body_trapRun hB hlink hparts (fun h => by cases h) hp hcl hfree
    (B := OnlyChanges { xregs := [.X16, .X17], nzcv := true } s)
    (jt := relTrapIdx ((geometry c.cfg).markFromFp i))
    (by have := relTrap_brk hc; rwa [Nat.zero_add] at this)
    (by rw [hparts]; exact DynTrapAt.of_release hf) (fun {l} => ?_) hcells
    fun u hu _ => ⟨hu.spAligned rfl ha, hQ u hu⟩
  letI : WellFormedLayout f.prog := l
  have := release_trap (R := Executable.resolver f.prog.toExecutable) hc ha hA hm hlt
  unfold ARun at this
  rw [alignedStep_withResolver_resolver, Nat.zero_add] at this
  exact this

end DynParts

/-! ## The contracts' invariants and stops -/

section Contracts

variable {c : CheckedFrameConfig} {parts : List FnPart} {before fl after : Code}
  [lW : WellFormedLayout (before ++ (fl ++ after))] {Rs : SymbolResolver} {ra : Int64}
  {t : MachineData}

/-- **`FunctionContractD`'s body invariant and stop** meet `BodyFrame`: `BodyInvD` from the unwind
cells (`bodyInvD_of_cells`), and a stop is an exit or a trap. -/
theorem BodyFrame.D (hd : c.cfg.dynamic = true) {InBody ValidEntry : Int64 → Prop}
    {OwnF : MachineData → Int64 → MachineState → Prop} {Targets : Int64 → Int64 → Prop} :
    BodyFrame c parts before fl after Rs ra t
      (BodyInvD c.cfg ra t (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
        InBody OwnF ValidEntry Targets)
      (fun st => atExitD c.cfg t (fun pc => ∃ j ∈ exits c parts,
          pc = (before ++ (fl ++ after)).toExecutable.addrOf
            (before.length + (enter c).prog.length + j)) st ∨
        ∃ i, DynTrapAt c parts i ∧ st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
          (before.length + (enter c).prog.length + i)) where
  inv _ hu _ hc hb := bodyInvD_of_cells hd hu hc hb
  stop _ h := by
    rcases h with ⟨⟨j, hj, hpc⟩, -⟩ | ⟨i, hi, hpc⟩
    · exact .inl ⟨j, .inl hj, hpc⟩
    · exact .inl ⟨i, .inr hi, hpc⟩

/-- **`FunctionContractPD`'s body invariant and stop** meet `BodyFrame`, for a return address
out of the function's code (`hra`): a return is out of it. -/
theorem BodyFrame.PD (hd : c.cfg.dynamic = true) {InBody ValidEntry : Int64 → Prop}
    {OwnF : MachineData → Int64 → MachineState → Prop} {Targets : Int64 → Int64 → Prop}
    (hra : ∀ j < fl.length,
      ra ≠ (before ++ (fl ++ after)).toExecutable.addrOf (before.length + j)) :
    BodyFrame c parts before fl after Rs ra t
      (BodyInvPD c.cfg ra t (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
        InBody OwnF ValidEntry Targets)
      (fun st => atExitD c.cfg t (fun pc => ∃ j ∈ exits c parts,
          pc = (before ++ (fl ++ after)).toExecutable.addrOf
            (before.length + (enter c).prog.length + j)) st ∨
        Returned ra t.regs.SP.toBitVec st ∨
        ∃ i, DynTrapAt c parts i ∧ st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
          (before.length + (enter c).prog.length + i)) where
  inv _ hu _ hc hb := bodyInvPD_of_cells hd hu hc hb
  stop _ h := by
    rcases h with ⟨⟨j, hj, hpc⟩, -⟩ | ⟨hpc, -⟩ | ⟨i, hi, hpc⟩
    · exact .inl ⟨j, .inl hj, hpc⟩
    · exact .inr fun j hj he => hra j hj (hpc.symm.trans he)
    · exact .inl ⟨i, .inr hi, hpc⟩

end Contracts

/-! ## Scopes -/

theorem bodyProg_snoc_length (c : CheckedFrameConfig) (pre : List FnPart) (pt : FnPart) :
    (bodyProg c (pre ++ [pt])).length = (bodyProg c pre).length + (partCode c pt).length := by
  simp [bodyProg_append, bodyProg_cons, bodyProg]

section Scopes

variable {c : CheckedFrameConfig} {parts : List FnPart} {before fl after : Code}
  [lW : WellFormedLayout (before ++ (fl ++ after))] {Rs : SymbolResolver} {ra : Int64}
  {t : MachineData} {I stop Q : MachineState → Prop} {name : String}
  {pre post : List FnPart} {e : Nat} {L Out R : Mem 64 → Prop} {gh : DynGhost}

/-- **A scope in the body** (`FrameInvD.scope`, part by part): `mark i`, an allocation and
`release i`, with `I` at each state of the three. From `FrameInvD` with slot `i`'s bytes in the
locals and `sp` at `C`, when the allocation does not trap and stays within the reservation, the
run reaches the scope's end in `FrameInvD` with the same locals and ghost, `sp` back at `C` and
the outgoing area at `C` owned, and every register but `x16`, `x17` and the allocation's `dst`
as at the start. -/
theorem body_scope (hB : BodyFrame c parts before fl after Rs ra t I stop)
    (hlink : LinkedAs (fnProg c name parts) fl) {i : Nat} {size : DynSize} {dst : XReg}
    {al rl : String} {la : Nat} {fm fa fr : Fragment}
    (hparts : parts = pre ++ .mark i fm :: .dynAlloc size dst al la fa :: .release i rl fr :: post)
    (hm : AArch64Asm.Frame.mark c.cfg i = .ok fm)
    (ha : AArch64Asm.Frame.dynAlloc c.cfg size dst al la = .ok fa)
    (hr : AArch64Asm.Frame.release c.cfg i rl = .ok fr) {s : MachineData} (N : BitVec 64) :
    let g := geometry c.cfg
    let A := g.markAddr t.regs.SP.toBitVec i
    let B := g.bodySp t.regs.SP.toBitVec
    let C := dynSp B gh.blocks
    let T := dynTarget C N (max 4 la) c.cfg.outPad
    FrameInvD c.cfg e (Owned 8 A ⋆ L) Out R ra gh t s → size.value s.regs = N →
    N.toNat ≤ C.toNat → c.cfg.outPad ≤ (dynBlock C N (max 4 la)).toNat → B.toNat - e ≤ T.toNat →
    (∀ u, FrameInvD c.cfg e (Owned 8 A ⋆ L) (Owned g.out C) R ra gh t u →
      (∀ r, r ≠ .X16 → r ≠ .X17 → r ≠ dst → u.regs.getXReg r = s.regs.getXReg r) →
      Always I (gstepUntil alignedMachine SpAligned
          (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
        ⟨u, (before ++ (fl ++ after)).toExecutable.addrOf (before.length +
          (enter c).prog.length + (bodyProg c pre).length + fm.prog.length + fa.prog.length +
            fr.prog.length)⟩) →
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ := by
  dsimp only
  intro hF hN h1 h2 h3 hk
  have hsz := (dynAlloc_ok ha).2.2.2.1
  refine body_mark hB hlink hparts hm hF fun s1 hF1 hag1 _ => ?_
  have hN1 : size.value s1.regs = N := by
    rw [← hN]
    cases size with
    | imm _ => rfl
    | reg r =>
      show (s1.regs.getXReg r).toBitVec = (s.regs.getXReg r).toBitVec
      rw [hag1.1 r (by simp [markClobbers, hsz.1, hsz.2])]
  have l1 : (bodyProg c (pre ++ [.mark i fm])).length =
      (bodyProg c pre).length + fm.prog.length := bodyProg_snoc_length c pre (.mark i fm)
  have l2 : (bodyProg c ((pre ++ [.mark i fm]) ++ [.dynAlloc size dst al la fa])).length =
      (bodyProg c pre).length + fm.prog.length + fa.prog.length := by
    rw [bodyProg_snoc_length, l1]; rfl
  have hparts1 : parts = (pre ++ [.mark i fm]) ++
      .dynAlloc size dst al la fa :: .release i rl fr :: post := by simp [hparts]
  rw [show before.length + (enter c).prog.length + (bodyProg c pre).length + fm.prog.length =
    before.length + (enter c).prog.length + (bodyProg c (pre ++ [.mark i fm])).length by omega]
  refine body_dynAlloc (gh := gh.mark i s.regs.SP) hB hlink hparts1 ha N hF1 hN1 h1 h2 h3
    fun s2 hF2 hoc2 _ => ?_
  have hparts2 : parts = ((pre ++ [.mark i fm]) ++ [.dynAlloc size dst al la fa]) ++
      .release i rl fr :: post := by simp [hparts]
  rw [show before.length + (enter c).prog.length + (bodyProg c (pre ++ [.mark i fm])).length +
      fa.prog.length = before.length + (enter c).prog.length +
        (bodyProg c ((pre ++ [.mark i fm]) ++ [.dynAlloc size dst al la fa])).length by omega]
  refine body_release hB hlink hparts2 hr (k := 0) (v := s.regs.SP)
    (by rw [DynGhost.allocFrom_marks]; rfl) hF2 fun s3 hF3 hoc3 _ => ?_
  have hv : s.regs.SP.toBitVec =
      dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks := hF.2.2.2.1
  have hT := dynTarget_toNat _ N (max 4 la) c.cfg.outPad h2
  have hBl := dynBlock_le _ N (max 4 la) h1
  have hmb : (gh.mark i s.regs.SP).blocks = gh.blocks := rfl
  rw [hmb] at hF3
  rw [DynGhost.release_scope gh i _ s.regs.SP hv (by
    show (dynTarget _ _ _ _).toNat ≤ _; rw [hv]; omega), hv] at hF3
  simp only [DynGhost.freed, DynGhost.allocFrom_marks, DynGhost.mark, List.take_succ_cons,
    List.take_zero] at hF3
  have hF3' := hF3.mono_locals (markCells_retake _ _ i s.regs.SP L)
  rw [show before.length + (enter c).prog.length +
      (bodyProg c ((pre ++ [.mark i fm]) ++ [.dynAlloc size dst al la fa])).length +
        fr.prog.length = before.length + (enter c).prog.length + (bodyProg c pre).length +
          fm.prog.length + fa.prog.length + fr.prog.length by omega]
  refine hk s3 hF3' fun r h16 h17 hd => ?_
  rw [hoc3.2.1 r (by simp [releaseClobbers, h16, h17]),
    hoc2.2.1 r (by simp [(dynAlloc_ok ha).2.1, dynClobbers, h16, h17, hd]),
    hag1.1 r (by simp [markClobbers, h16, h17])]

/-- **A scope whose allocation traps**: `mark i`, then an allocation whose size or block would
wrap (`dynAlloc_trap`) from `sp = C`; the run stops at the allocation's `brk`, a trap of the
body, with every register but `x16` and `x17`, and `sp`, as at the scope's start. -/
theorem body_scope_trap (hB : BodyFrame c parts before fl after Rs ra t I stop)
    (hlink : LinkedAs (fnProg c name parts) fl) {i : Nat} {size : DynSize} {dst : XReg}
    {al : String} {la : Nat} {fm fa : Fragment}
    (hparts : parts = pre ++ .mark i fm :: .dynAlloc size dst al la fa :: post)
    (hm : AArch64Asm.Frame.mark c.cfg i = .ok fm)
    (ha : AArch64Asm.Frame.dynAlloc c.cfg size dst al la = .ok fa) {s : MachineData} :
    let g := geometry c.cfg
    let A := g.markAddr t.regs.SP.toBitVec i
    let C := dynSp (g.bodySp t.regs.SP.toBitVec) gh.blocks
    FrameInvD c.cfg e (Owned 8 A ⋆ L) Out R ra gh t s →
    ¬((size.value s.regs).toNat ≤ C.toNat ∧
      c.cfg.outPad ≤ (dynBlock C (size.value s.regs) (max 4 la)).toNat) →
    (∀ u, (∀ r, r ≠ .X16 → r ≠ .X17 → u.regs.getXReg r = s.regs.getXReg r) →
      u.regs.SP = s.regs.SP → Q ⟨u, (before ++ (fl ++ after)).toExecutable.addrOf (before.length +
        (enter c).prog.length + (bodyProg c pre).length + fm.prog.length +
          dynTrapIdx size c.cfg.outPad)⟩) →
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ := by
  dsimp only
  intro hF hfail hQ
  have hsz := (dynAlloc_ok ha).2.2.2.1
  refine body_mark hB hlink hparts hm hF fun s1 hF1 hag1 _ => ?_
  have hN1 : size.value s1.regs = size.value s.regs := by
    cases size with
    | imm _ => rfl
    | reg r =>
      show (s1.regs.getXReg r).toBitVec = (s.regs.getXReg r).toBitVec
      rw [hag1.1 r (by simp [markClobbers, hsz.1, hsz.2])]
  have hsp1 : s1.regs.SP.toBitVec =
      dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks := hF1.2.2.2.1
  have l1 : (bodyProg c (pre ++ [.mark i fm])).length =
      (bodyProg c pre).length + fm.prog.length := bodyProg_snoc_length c pre (.mark i fm)
  have hparts1 : parts = (pre ++ [.mark i fm]) ++ .dynAlloc size dst al la fa :: post := by
    simp [hparts]
  rw [show before.length + (enter c).prog.length + (bodyProg c pre).length + fm.prog.length =
    before.length + (enter c).prog.length + (bodyProg c (pre ++ [.mark i fm])).length by omega]
  refine body_dynAlloc_trap hB hlink hparts1 ha hF1 (by rw [hN1, hsp1]; exact hfail)
    fun u hu => ?_
  rw [show before.length + (enter c).prog.length + (bodyProg c (pre ++ [.mark i fm])).length +
    dynTrapIdx size c.cfg.outPad = before.length + (enter c).prog.length +
      (bodyProg c pre).length + fm.prog.length + dynTrapIdx size c.cfg.outPad by omega]
  refine hQ u (fun r h16 h17 => ?_) ((hu.2.2.1 rfl).trans (hag1.2.1 rfl))
  rw [hu.2.1 r (by simp [dynCheckClobbers, h16, h17]),
    hag1.1 r (by simp [markClobbers, h16, h17])]

end Scopes

end AArch64Asm.Frame
