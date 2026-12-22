/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.DynSteps
public import AArch64Asm.Frame.Proof.DynFunction
public import AArch64Asm.Frame.Proof.CallExample
public import AArch64Asm.Frame.Proof.GuardStep

/-!
# The body of a dynamic frame, part by part

Milestone 21, step 21.5b: the body premise of `function_correct_dyn` and
`functionP_correct_dyn`, part by part.

`BodyFrame` is what a part lemma asks of the body's invariant and stop: the invariant at every
state with the unwind cells, an aligned `sp` within the reservation (`InReserve`), and no call or
`br`; a stop within the reservation only at an exit or at a trap of the body. `BodyFrame.D` (for
`BodyInvD` and `FunctionContractD`'s stop) and `BodyFrame.PD` (for `BodyInvPD` and
`FunctionContractPD`'s, whose return has `sp` above the reservation) meet it.

**The caller's guard** (milestone 21, step 21.6). `BodyFrame.inv` is also told each state's step
shape (`SpStep`, `AArch64Asm.Frame.Proof.GuardStep`): to the body's own positions
(`ownPosFrom`, `BodyPos`), with `sp` no lower or at a probe. `body_seg` lifts it from each
piece's per-opcode step facts (`PartSteps`: code that keeps `sp`, the descent, the release) by
`always_of_part_inv`. `BodyFrame.PDG` adds the guard's invariant (`GuardInv`) to
`BodyFrame.PD`'s, at the body-row code: the own positions are body-row code by `BodyRows`, a
static fact about the emitted CFI rows that `decide` settles for a given body.

Each lemma runs one part from its place in the body to its end and continues with `hk`, so a
whole body composes by nesting them, in program order:

* `body_seg`: a piece of a part, not an early return, whose code keeps memory but for a final
  store, label-closed and resolver-free, from its run in its own executable with a step
  invariant of its own that keeps `sp` within the reservation (`always_of_part_inv`);
  `body_part`: a whole part that keeps `sp` (`SpShape`, `SpInv`);
* `body_allocRun` and `body_allocTrap`: an allocation as three pieces, its checks (`sp` kept),
  its descent (`DescK`: `T ≤ sp ≤ C` at each step) and its result (`sp` kept), ending by
  `FrameInvD.dynAlloc_end`; or its checks to their `brk`;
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
open VerifiedAsm.Writes (Path Node)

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

/-! ## The body's own positions -/

/-- **A part's own positions**, at offset `k`: an early return's first (its epilogue's entry),
every index of any other part. -/
def partPos (c : CheckedFrameConfig) (k : Nat) : FnPart → List Nat
  | .earlyReturn => [k]
  | pt => List.range' k (partCode c pt).length

theorem partPos_of_ne (c : CheckedFrameConfig) (k : Nat) {pt : FnPart}
    (h : pt ≠ .earlyReturn) : partPos c k pt = List.range' k (partCode c pt).length := by
  cases pt <;> first | rfl | exact absurd rfl h

/-- **The body's own positions** from offset `k`: each part's (`partPos`), and the body's end.
A step of a part that is not an early return goes to one of them (`body_seg`). -/
def ownPosFrom (c : CheckedFrameConfig) : Nat → List FnPart → List Nat
  | k, [] => [k]
  | k, pt :: ps => partPos c k pt ++ ownPosFrom c (k + (partCode c pt).length) ps

theorem self_mem_ownPosFrom (c : CheckedFrameConfig) :
    ∀ (k : Nat) (ps : List FnPart), k ∈ ownPosFrom c k ps
  | k, [] => List.mem_singleton_self k
  | k, pt :: ps => by
    rw [ownPosFrom]
    by_cases hpt : pt = .earlyReturn
    · subst hpt
      exact List.mem_append_left _ (List.mem_singleton_self k)
    · rw [partPos_of_ne c k hpt]
      rcases Nat.eq_zero_or_pos (partCode c pt).length with h0 | hpos
      · refine List.mem_append_right _ ?_
        have := self_mem_ownPosFrom c (k + (partCode c pt).length) ps
        rw [h0, Nat.add_zero] at this ⊢
        exact this
      · exact List.mem_append_left _ (List.mem_range'_1.mpr ⟨Nat.le_refl _, by omega⟩)

/-- **Every position of a part that is not an early return, and its end, is own.** -/
theorem mem_ownPosFrom (c : CheckedFrameConfig) {pt : FnPart} (hne : pt ≠ .earlyReturn)
    (post : List FnPart) :
    ∀ (pre : List FnPart) (k y : Nat), y ≤ (partCode c pt).length →
      k + (bodyProg c pre).length + y ∈ ownPosFrom c k (pre ++ pt :: post)
  | [], k, y, hy => by
    simp only [bodyProg, List.length_nil, Nat.add_zero, List.nil_append, ownPosFrom,
      partPos_of_ne c k hne]
    rcases Nat.lt_or_eq_of_le hy with h | rfl
    · exact List.mem_append_left _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact List.mem_append_right _ (self_mem_ownPosFrom c _ _)
  | q :: pre, k, y, hy => by
    rw [List.cons_append, ownPosFrom, bodyProg_cons, List.length_append]
    refine List.mem_append_right _ ?_
    have := mem_ownPosFrom c hne post pre (k + (partCode c q).length) y hy
    rwa [show k + (partCode c q).length + (bodyProg c pre).length + y =
      k + ((partCode c q).length + (bodyProg c pre).length) + y by omega] at this

/-- **The body's own code, by position**: the addresses, linked in `W` from index `start`, of
the body's own positions (`ownPosFrom`). -/
def BodyPos (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Layout W] (start : Nat)
    (pc : Int64) : Prop :=
  ∃ x ∈ ownPosFrom c 0 parts, pc = W.toExecutable.addrOf (start + (enter c).prog.length + x)

/-- The directive at `y` is a label. -/
def isLabelAt (p : Code) (y : Nat) : Bool :=
  match p[y]? with
  | some (.label _) => true
  | _ => false

theorem exists_of_isLabelAt {p : Code} {y : Nat} (h : isLabelAt p y = true) :
    ∃ l, p[y]? = some (.label l) := by
  unfold isLabelAt at h
  split at h
  · rename_i l hl
    exact ⟨l, hl⟩
  · cases h

/-- **The body's own positions are its body-row code** (a static fact about the emitted CFI,
decided for a given body): each, past the prologue, is an index of `bodyIdx`, or labels up to
one (a label's address is its next directive's). -/
def BodyRows (c : CheckedFrameConfig) (name : String) (parts : List FnPart) : Prop :=
  ∀ x ∈ ownPosFrom c 0 parts, ∃ m ∈ bodyIdx c parts, (enter c).prog.length + x ≤ m ∧
    (List.range' ((enter c).prog.length + x) (m - ((enter c).prog.length + x))).all
      (isLabelAt (fnProg c name parts)) = true

instance (c : CheckedFrameConfig) (name : String) (parts : List FnPart) :
    Decidable (BodyRows c name parts) := by
  unfold BodyRows; infer_instance

/-- **A label run keeps the address**: from `i` up to `m`, over labels of `q` linked in `W` from
`b`. -/
theorem addrOf_labels {W : Code} [WellFormedLayout W] {q : Code} {b : Nat}
    (hq : ∀ y l, q[y]? = some (.label l) → W[b + y]? = some (.label l)) :
    ∀ (n i : Nat), (List.range' i n).all (isLabelAt q) = true →
      W.toExecutable.addrOf (b + i) = W.toExecutable.addrOf (b + (i + n))
  | 0, i, _ => rfl
  | n + 1, i, h => by
    rw [List.range'_succ, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨l, hl⟩ := exists_of_isLabelAt h.1
    have h1 := addrOf_label_succ (hq i l hl)
    rw [← h1, show b + i + 1 = b + (i + 1) by omega, addrOf_labels hq n (i + 1) h.2]
    congr 2
    omega

/-- **An own position is body-row code** (`BodyRows`): its address is a `bodyIdx` index's. -/
theorem BodyRows.bodyCode {c : CheckedFrameConfig} {name : String} {parts : List FnPart}
    (h : BodyRows c name parts) {before fl after : Code}
    [WellFormedLayout (before ++ (fl ++ after))] (hlink : LinkedAs (fnProg c name parts) fl)
    {pc : Int64} (hp : BodyPos c parts (before ++ (fl ++ after)) before.length pc) :
    bodyCode c parts (before ++ (fl ++ after)) before.length pc := by
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨m, hm, hle, hl⟩ := h x hx
  refine ⟨m, hm, ?_⟩
  have hq : ∀ y l, (fnProg c name parts)[y]? = some (.label l) →
      (before ++ (fl ++ after))[before.length + y]? = some (.label l) := fun y l hy => by
    have hf := LinkedAs.get hlink hy (fun sym h => by simp [Seq.bl] at h)
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf
  have := addrOf_labels hq _ _ hl
  rw [Nat.add_sub_cancel' hle, ← Nat.add_assoc] at this
  exact this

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

/-- **The memory a body's state keeps**, for a function entered in `t` with the rest `R`: the
unwind cells, and `R` beside the rest. Every state of a part has it, its memory being the part's
start's (`FrameInvD.frameMem`). -/
def FrameMem (cfg : FrameConfig) (R : Mem 64 → Prop) (ra : Int64) (t d : MachineData) : Prop :=
  UnwindCells cfg ra t d ∧ (d.dmem =⋆ (fun _ => True) ⋆ R)

/-- `FrameMem` is in memory: it holds in every state with the same memory. -/
theorem FrameMem.of_dmem {cfg : FrameConfig} {R : Mem 64 → Prop} {ra : Int64} {t s u : MachineData}
    (h : FrameMem cfg R ra t s) (he : s.dmem = u.dmem) : FrameMem cfg R ra t u :=
  ⟨h.1.of_dmem he, he ▸ h.2⟩

/-- `FrameMem` holds in every state of `FrameInvD`. -/
theorem FrameInvD.frameMem {cfg : FrameConfig} {e : Nat} {L Out R : Mem 64 → Prop} {ra : Int64}
    {gh : DynGhost} {t s : MachineData} (h : FrameInvD cfg e L Out R ra gh t s) :
    FrameMem cfg R ra t s :=
  ⟨h.unwindCells, Std.ExtHashMap.sep_mono (fun _ _ => trivial) (fun _ h => h)
    h.2.2.2.2.2.2.2.2.2⟩

/-- **`BodyInvD` from the unwind cells**, at a state of a dynamic frame within the reservation
where no call and no `br` is: with `x29 = F` (`BodyInvD`'s premise), the frame pointer's unwind
register is right (`dyn_fpToCfa`), and a dynamic frame has a record. -/
theorem bodyInvD_of_cells {c : CheckedFrameConfig} (hdyn : c.cfg.dynamic = true) {e : Nat}
    {ra : Int64} {t : MachineData} {X : Executable} {InBody ValidEntry : Int64 → Prop}
    {OwnF : MachineData → Int64 → MachineState → Prop} {Targets : Int64 → Int64 → Prop}
    {u : MachineState} (hu : UnwindCells c.cfg ra t u.data) (hr : InReserve c.cfg e t u.data)
    (hc : ¬CallAt X u) (hb : ¬BrAt X u) :
    BodyInvD c.cfg e ra t X InBody OwnF ValidEntry Targets u := by
  intro _ hfp
  refine ⟨⟨hu, fun hr => ?_, fun f hf => ?_⟩, hr, fun h => absurd h hc, fun h => absurd h hb⟩
  · rw [geometry_record, c.cfg.dynamic_record hdyn] at hr; cases hr
  · rw [dyn_fpToCfa hdyn] at hf
    cases hf
    exact hfp

/-- `bodyInvD_of_cells` at trace level. -/
theorem bodyInvPD_of_cells {c : CheckedFrameConfig} (hdyn : c.cfg.dynamic = true) {e : Nat}
    {ra : Int64} {t : MachineData} {X : Executable} {InBody ValidEntry : Int64 → Prop}
    {OwnF : MachineData → Int64 → MachineState → Prop} {Targets : Int64 → Int64 → Prop}
    {u : MachineState} (hu : UnwindCells c.cfg ra t u.data) (hr : InReserve c.cfg e t u.data)
    (hc : ¬CallAt X u) (hb : ¬BrAt X u) :
    BodyInvPD c.cfg e ra t X InBody OwnF ValidEntry Targets u := by
  intro hin hfp
  obtain ⟨h1, h2, -, -⟩ := bodyInvD_of_cells (InBody := InBody) (OwnF := OwnF)
    (ValidEntry := ValidEntry) (Targets := Targets) hdyn hu hr hc hb hin hfp
  exact ⟨h1, h2, fun h => absurd h hc, fun h => absurd h hb⟩

/-! ## A part of the body -/

/-- **What the part lemmas ask of the body's invariant `I` and stop**: `I` at every state with the
unwind cells and the rest `R` in memory (`FrameMem`), `x29` the frame pointer, aligned, within
the reservation `e` (`InReserve`), where no call and no `br` is (`BodyInvD`, `BodyInvPD`:
`bodyInvD_of_cells`); and a stop within the reservation is at an exit or a trap of the body. (A
return of the activation, `FunctionContractPD`'s third stop, has `sp` at the entry's `E`, above
the reservation: `BodyFrame.PD`. So a part lemma rules it out by `sp`, wherever the return
address is.) The part lemmas know `x29` at every state from the parts' `x29` shape (`FpShape`):
no instruction of a dynamic-area part writes it. `I` is also given the state's step shape
(`SpStep`, for the caller's guard) away from a stop; and the exits, with `x29` the frame pointer,
are stops (`exit`). -/
structure BodyFrame (c : CheckedFrameConfig) (parts : List FnPart) (before fl after : Code)
    [Layout (before ++ (fl ++ after))] (Rs : SymbolResolver) (e : Nat) (R : Mem 64 → Prop)
    (ra : Int64) (t : MachineData) (I stop : MachineState → Prop) : Prop where
  inv : ∀ u : MachineState, FrameMem c.cfg R ra t u.data →
    u.data.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec → SpAligned u.data →
    InReserve c.cfg e t u.data →
    ¬CallAt (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) u →
    ¬BrAt (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) u →
    (¬stop u → SpStep (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
      (BodyPos c parts (before ++ (fl ++ after)) before.length)
      (dynFp c.cfg t.regs.SP.toBitVec) u) → I u
  exit : ∀ (u : MachineState) x, x ∈ exits c parts →
    u.pc = (before ++ (fl ++ after)).toExecutable.addrOf
      (before.length + (enter c).prog.length + x) →
    u.data.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec → stop u
  stop : ∀ u, InReserve c.cfg e t u.data → stop u →
    ∃ x, (x ∈ exits c parts ∨ DynTrapAt c parts x) ∧
      u.pc = (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + x)

/-! ## The step shapes of a part's code -/

/-- **The step shape of a part's code**, at every layout: a step invariant `K` of its own
executable, at its start whatever the state, under which each of its steps has the step shape
(`SpOrProbe`: `sp` no lower, or on to a probe). -/
structure PartSteps (p : Code) : Prop where
  steps : ∀ [lp : WellFormedLayout p], ∃ K : MachineState → Prop,
    (∀ u, K ⟨u, p.toExecutable.addrOf 0⟩) ∧
    (∀ j d (u : MachineData), p[j]? = some d → 0 < lp.size j → K ⟨u, p.toExecutable.addrOf j⟩ →
      ∀ P', step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
        ⟨u, p.toExecutable.addrOf j⟩ P' →
      step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
        ⟨u, p.toExecutable.addrOf j⟩ K) ∧
    ∀ j d (u : MachineData), p[j]? = some d → 0 < lp.size j → K ⟨u, p.toExecutable.addrOf j⟩ →
      ∀ P', step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
        ⟨u, p.toExecutable.addrOf j⟩ P' →
      step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
        ⟨u, p.toExecutable.addrOf j⟩ (SpOrProbe p u)

/-- **Code that keeps `sp`** has the step shape, with no invariant. -/
theorem PartSteps.of_keepsSp {p : Code} (h : keepsSpB p = true) : PartSteps p :=
  ⟨⟨fun _ => True, fun _ => trivial, fun _ _ _ _ _ _ _ hs => all_imp hs fun _ _ => trivial,
    fun _ _ _ hd hpos _ _ hs => step1_spOrProbe_all h hd hpos hs⟩⟩

/-- **A release has the step shape** (`RelJ`): its move raises `sp`. -/
theorem releaseProg_steps (m : Nat) (lbl : String) : PartSteps (releaseProg m lbl) := by
  refine ⟨fun {lp} => ?_⟩
  have hcmp : (releaseProg m lbl)[(loadMark m).length]? =
      some (Emit.ins (.SUBS_e (.low .XZR .W64) spReg (extX .X16))) := by
    simpa using release_get_tail (p := releaseProg m lbl) rfl 0
  have hne : ∀ k, (loadMark m).length < k → (releaseProg m lbl).toExecutable.addrOf k ≠
      (releaseProg m lbl).toExecutable.addrOf 0 := fun k hk =>
    addrOf_ne_of_between hcmp (size_pos_of_instr hcmp) (Nat.zero_le _) hk
  exact ⟨RelJ (releaseProg m lbl) (loadMark m).length,
    fun _ => relJ_of_ne (fun h => hne _ (by omega) h.symm) (fun h => hne _ (by omega) h.symm),
    fun _ _ _ hd hpos hJ _ hs => step1_relJ rfl hd hpos hJ hs,
    fun _ _ _ hd hpos hJ _ hs => step1_relSp rfl hd hpos hJ hs⟩

section Part

variable {c : CheckedFrameConfig} {parts : List FnPart} {before fl after : Code}
  [lW : WellFormedLayout (before ++ (fl ++ after))] {Rs : SymbolResolver} {e : Nat}
  {R : Mem 64 → Prop} {ra : Int64} {t : MachineData} {I stop : MachineState → Prop}

/-- **A piece of a part of the body, with `I` at each of its states** (step 21.5b's part lemma).
A piece `p` of a part `pt` of the body (`parts = pre ++ pt :: post`, `partCode c pt = a ++ (p ++
b)`), not an early return, whose code keeps memory but for a final store (`MemShape`, of the
part and of the piece), the piece label-closed and resolver-free, run in its own executable from
`s` (at every layout) to some index `j` with `P j`, with a step invariant `J` of its own that
keeps `sp` within the reservation (`InReserve`) at its instructions, is a run of the function's
unit at the piece's place `|enter| + |bodyProg pre| + |a|` in the body, with `I` at every state
and no stop (`BodyFrame`), given the unwind cells at `s`, and the continuation from its end
(`hk`, with the memory as at `s` unless at the piece's end). -/
theorem body_seg (hB : BodyFrame c parts before fl after Rs e R ra t I stop) {name : String}
    (hlink : LinkedAs (fnProg c name parts) fl) {pre post : List FnPart} {pt : FnPart}
    (hparts : parts = pre ++ pt :: post) (hne : pt ≠ .earlyReturn)
    (hp : MemShape (partCode c pt)) {a p b : Code} (hab : partCode c pt = a ++ (p ++ b))
    (hpm : MemShape p) (hfp : FpShape p) (hcl : alignedMachine.Closed p)
    (hfree : resolverFreeB p = true) {Q : MachineState → Prop} {s : MachineData}
    (hcells : FrameMem c.cfg R ra t s)
    (hx29 : s.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec) {P : Nat → MachineData → Prop}
    (h : ∀ [lp : WellFormedLayout p], ∃ J : MachineState → Prop,
      Eventually (alignedStep p.toExecutable)
        (fun st => ∃ j ≤ p.length, st.pc = p.toExecutable.addrOf j ∧ P j st.data)
        ⟨s, p.toExecutable.addrOf 0⟩ ∧
      J ⟨s, p.toExecutable.addrOf 0⟩ ∧
      (∀ j d (u : MachineData), p[j]? = some d → 0 < lp.size j → u.dmem = s.dmem →
        SpAligned u → J ⟨u, p.toExecutable.addrOf j⟩ → ∀ P',
        step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
          ⟨u, p.toExecutable.addrOf j⟩ P' →
        step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
          ⟨u, p.toExecutable.addrOf j⟩ J) ∧
      (∀ j d (u : MachineData), p[j]? = some d → 0 < lp.size j →
        J ⟨u, p.toExecutable.addrOf j⟩ → ∀ P',
        step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
          ⟨u, p.toExecutable.addrOf j⟩ P' →
        step1 (Executable.withResolver p.toExecutable (Executable.resolver p.toExecutable))
          ⟨u, p.toExecutable.addrOf j⟩ (SpOrProbe p u)) ∧
      ∀ j d (u : MachineData), p[j]? = some d → 0 < lp.size j →
        J ⟨u, p.toExecutable.addrOf j⟩ → InReserve c.cfg e t u)
    (hk : ∀ j u, j ≤ p.length → P j u →
      (u.dmem = s.dmem ∨ (before ++ (fl ++ after)).toExecutable.addrOf
          (before.length + (enter c).prog.length + (bodyProg c pre).length + a.length + j) =
        (before ++ (fl ++ after)).toExecutable.addrOf (before.length + (enter c).prog.length +
          (bodyProg c pre).length + a.length + p.length)) →
      Always I (gstepUntil alignedMachine SpAligned
          (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
        ⟨u, (before ++ (fl ++ after)).toExecutable.addrOf
          (before.length + (enter c).prog.length + (bodyProg c pre).length + a.length + j)⟩) :
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length + a.length)⟩ := by
  have htrapW := fun x (hx : DynTrapAt c parts x) =>
    DynTrapAt.brk_at (before := before) (after := after) hlink hx
  have hexits : ∀ x ∈ exits c parts, _ := fun x hx => by
    rw [hparts] at hx; exact exitsFrom_outside c hne post pre 0 x hx
  have hplen : (partCode c pt).length = a.length + p.length + b.length := by
    rw [hab]; simp only [List.length_append]; omega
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
      (epilogue c).prog)) ++ after) = (before ++ (enter c (probeLabel name)).prog ++ b1 ++ a) ++
      (p ++ (b ++ b3 ++ (epilogue c).prog ++ after)) := by rw [hab]; simp
  obtain ⟨lp, hsub⟩ := sub_of_eq hW
  have hidx : (before ++ (enter c (probeLabel name)).prog ++ b1 ++ a).length =
      before.length + (enter c).prog.length + (bodyProg c pre).length + a.length := by
    simp only [List.length_append, hlenE, hlen1]
  rw [hidx] at hsub
  -- the unit's directives before the part are `b1`'s
  have hb1 : ∀ y < (bodyProg c pre).length,
      (before ++ (((enter c (probeLabel name)).prog ++ ((b1 ++ (partCode c pt ++ b3)) ++
        (epilogue c).prog)) ++ after))[before.length + (enter c).prog.length + y]? = b1[y]? := by
    intro y hy
    rw [show before ++ (((enter c (probeLabel name)).prog ++ ((b1 ++ (partCode c pt ++ b3)) ++
        (epilogue c).prog)) ++ after) = (before ++ (enter c (probeLabel name)).prog ++ b1) ++
        (partCode c pt ++ (b3 ++ (epilogue c).prog ++ after)) by simp,
      List.getElem?_append_left (by simp [← hlen1, hlenE]; omega),
      show before.length + (enter c).prog.length + y =
        (before ++ (enter c (probeLabel name)).prog).length + y by simp [hlenE],
      List.getElem?_append_right (by simp), Nat.add_sub_cancel_left]
  obtain ⟨J, hrun, hJ0, hJ, hsp, hJR⟩ := @h lp
  refine always_of_part_inv (J := fun st => J st ∧ FpInv s.regs.X29 st) hsub hcl hfree Rs hpm
    hrun (fun st ⟨j, hj, hpc, _⟩ => ⟨j, hj, hpc⟩) ⟨hJ0, rfl⟩
    (fun j d u hd hpos hm ha hJu P' hs => step1_and (hJ j d u hd hpos hm ha hJu.1 P' hs)
      (step1_fpInv _ hfp hJu.2 hs)) ?_ ?_
  · intro j d u hd hpos hmem ⟨hJu, hFu⟩ ⟨P', hstep⟩ hctl
    have hxu : u.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec := by
      rw [show u.regs.X29 = s.regs.X29 from hFu]
      exact hx29
    have hjlt : j < p.length := (List.getElem?_eq_some_iff.mp hd).1
    have hWd := (hsub.get j hjlt).trans hd
    have hpd : (partCode c pt)[a.length + j]? = some d := by
      rw [hab, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hjlt]
      exact hd
    rcases hp.instr hpd with ⟨l, rfl⟩ | ⟨i, rfl, hcall, hbr⟩
    · simp [Kraken.Layout.size, hd] at hpos
    have hposW := size_pos_of_instr hWd
    have hr := hJR j _ u hd hpos hJu
    refine ⟨BodyFrame.inv hB ⟨u, _⟩ (hcells.of_dmem hmem.symm) hxu hstep.1 hr
      (not_callAt_of_instr hWd hcall u) (not_brAt_of_instr hWd hbr u) (fun _ => ?_),
      fun hs => ?_⟩
    · -- the step's shape: on to an own position, `sp` no lower or at a probe
      have hst := hstep.2
      rw [← step1_withResolver_resolver] at hst
      have hsc := hctl _ (hsp j _ u hd hpos hJu _ hst)
      intro ns st' hpth
      obtain ⟨⟨⟨j', hj', hpc'⟩, -, hF'⟩, hsp'⟩ :=
        VerifiedAsm.step_next (M := machine) hsc hpth.resolvesTo
      refine ⟨⟨⟨(bodyProg c pre).length + a.length + j', ?_, ?_⟩, ?_⟩, ?_⟩
      · have hm := mem_ownPosFrom c hne post pre 0 (a.length + j') (by omega)
        rw [← hparts, Nat.zero_add, ← Nat.add_assoc] at hm
        exact hm
      · rw [hpc']
        congr 1
        omega
      · show st'.data.regs.X29.toBitVec = _
        rw [hF']
        exact hx29
      · rcases hsp' with hle | ⟨j'', hj'', hpc''⟩
        · exact .inl hle
        · have hjlt := (List.getElem?_eq_some_iff.mp hj'').1
          have hWp := (hsub.get j'' hjlt).trans hj''
          obtain ⟨d', pc'⟩ := st'
          simp only at hpc''
          rw [hsub.addr j'' (Nat.le_of_lt hjlt)] at hpc''
          subst hpc''
          exact .inr ⟨not_callAt_of_instr hWp rfl d',
            fun ns' st'' hp' => (touched_probe hWp hp').1⟩
    obtain ⟨x, hx | hx, hpc⟩ := hB.stop _ hr hs
    · rcases hexits x hx with ⟨-, h2, h3⟩ | h2
      · rw [Nat.sub_zero] at h2 h3
        have hret := (hb1 _ h2).trans (LinkedAs.get h1 h3 (fun sym h => by
          simp [Seq.bl, retInstr, Emit.ins] at h))
        exact addrOf_ne_of_between (i := before.length + (enter c).prog.length + x)
          (i' := before.length + (enter c).prog.length + (bodyProg c pre).length + a.length + j)
          (by rw [← Nat.add_assoc] at hret; exact hret) (size_pos_of_instr (by
            rw [← Nat.add_assoc] at hret; exact hret)) (by omega) (by omega) hpc
      · exact addrOf_ne_of_between hWd hposW (Nat.le_refl _) (by omega) hpc.symm
    · have hWt := htrapW x hx
      by_cases hxe : x = (bodyProg c pre).length + a.length + j
      · subst hxe
        rw [← Nat.add_assoc, ← Nat.add_assoc, hWd] at hWt
        cases hWt
        exact @not_alignedStep_trap _ lp j hd u _ hstep
      · exact addrOf_ne_of_pos₂ hWd hposW hWt (size_pos_of_instr hWt) (by omega) hpc
  · rintro ⟨u, pc⟩ ⟨j, hj, hpc, hP⟩ - hm
    dsimp only at hpc hP hm
    subst hpc
    rw [hsub.addr j hj] at hm ⊢
    exact hk j u hj hP hm

/-- **A part of the body that keeps `sp`, with `I` at each of its states**: `body_seg` for the
whole part, with `sp` as at its start (`SpInv`, its `sp` shape `SpShape`), from a start within
the reservation. -/
theorem body_part (hB : BodyFrame c parts before fl after Rs e R ra t I stop) {name : String}
    (hlink : LinkedAs (fnProg c name parts) fl) {pre post : List FnPart} {pt : FnPart}
    (hparts : parts = pre ++ pt :: post) (hne : pt ≠ .earlyReturn)
    (hp : MemShape (partCode c pt)) (hfp : FpShape (partCode c pt))
    (hsp : SpShape (partCode c pt)) (hst : PartSteps (partCode c pt))
    (hcl : alignedMachine.Closed (partCode c pt))
    (hfree : resolverFreeB (partCode c pt) = true) {Q : MachineState → Prop} {s : MachineData}
    (hcells : FrameMem c.cfg R ra t s)
    (hx29 : s.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec) (hr : InReserve c.cfg e t s)
    {P : Nat → MachineData → Prop}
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
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ :=
  body_seg hB hlink hparts hne hp (a := []) (b := []) (by simp) hp hfp hcl hfree hcells hx29
    (fun {_} => by
      obtain ⟨K, hK0, hK, hKsp⟩ := hst.steps
      exact ⟨fun st => SpInv (partCode c pt) s.regs.SP st ∧ K st, h, ⟨.inl rfl, hK0 s⟩,
        fun _ _ _ hd hpos _ _ hJ _ hs => step1_and (step1_spInv hsp hd hpos hJ.1 hs)
          (hK _ _ _ hd hpos hJ.2 _ hs),
        fun _ _ _ hd hpos hJ _ hs => hKsp _ _ _ hd hpos hJ.2 _ hs,
        fun _ _ u hd hpos hJ => by
          have hv : u.regs.SP = s.regs.SP := hJ.1.resolve_right fun h => addrOf_ne_end hd hpos h
          unfold InReserve; rw [hv]; exact hr⟩) hk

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
  [lW : WellFormedLayout (before ++ (fl ++ after))] {Rs : SymbolResolver} {e : Nat}
  {R : Mem 64 → Prop} {ra : Int64} {t : MachineData} {I stop : MachineState → Prop}

/-- **The body's run at an exit**: it stops there (in a dynamic frame, with `I`, from the unwind
cells, within the reservation). -/
theorem body_exit (hB : BodyFrame c parts before fl after Rs e R ra t I stop)
    (hd : c.cfg.dynamic = true) {name : String} (hlink : LinkedAs (fnProg c name parts) fl)
    {x : Nat} (hx : x ∈ exits c parts) {Q : MachineState → Prop} {s : MachineData}
    (hcells : FrameMem c.cfg R ra t s)
    (hx29 : s.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec) (ha : SpAligned s)
    (hr : InReserve c.cfg e t s)
    (hQ : Q ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
      (before.length + (enter c).prog.length + x)⟩) :
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + x)⟩ := by
  obtain ⟨i, hi, hc, hb⟩ := exit_instr (before := before) (after := after) hd hlink hx
  exact .done _ ⟨hB.inv _ hcells hx29 ha hr (not_callAt_of_instr hi hc s)
    (not_brAt_of_instr hi hb s) (fun hns => absurd (hB.exit _ x hx rfl hx29) hns), hQ⟩

/-- **The body's run at a trap**: it stops there, with `I` from the unwind cells, within the
reservation. -/
theorem body_trapped (hB : BodyFrame c parts before fl after Rs e R ra t I stop) {name : String}
    (hlink : LinkedAs (fnProg c name parts) fl) {x : Nat} (hx : DynTrapAt c parts x)
    {Q : MachineState → Prop} {s : MachineData} (hcells : FrameMem c.cfg R ra t s)
    (hx29 : s.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec) (ha : SpAligned s)
    (hr : InReserve c.cfg e t s)
    (hQ : Q ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
      (before.length + (enter c).prog.length + x)⟩) :
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + x)⟩ := by
  have hi := DynTrapAt.brk_at (before := before) (after := after) hlink hx
  exact .done _ ⟨hB.inv _ hcells hx29 ha hr (not_callAt_of_instr hi rfl s)
    (not_brAt_of_instr hi rfl s) (fun _ _ _ hp => (no_next_of_trap hi hp).elim), hQ⟩

end Ends

/-! ## The parts -/

section Parts

variable {c : CheckedFrameConfig} {parts : List FnPart} {before fl after : Code}
  [lW : WellFormedLayout (before ++ (fl ++ after))] {Rs : SymbolResolver} {e : Nat}
  {R : Mem 64 → Prop} {ra : Int64} {t : MachineData} {I stop Q : MachineState → Prop}
  {name : String} {pre post : List FnPart}

/-- **A part with a `FragmentSpec`** (a code part that keeps memory and `sp`, a mark or a
release): `body_part` to the part's end. -/
theorem body_fragment (hB : BodyFrame c parts before fl after Rs e R ra t I stop)
    (hlink : LinkedAs (fnProg c name parts) fl) {pt : FnPart}
    (hparts : parts = pre ++ pt :: post) (hne : pt ≠ .earlyReturn)
    (hp : MemShape (partCode c pt)) (hfp : FpShape (partCode c pt))
    (hsp : SpShape (partCode c pt)) (hst : PartSteps (partCode c pt))
    (hcl : alignedMachine.Closed (partCode c pt))
    (hfree : resolverFreeB (partCode c pt) = true) {A : MachineData → Prop}
    {B : MachineData → MachineData → Prop}
    (h : ∀ [WellFormedLayout (partCode c pt)], Kraken.FragmentSpec alignedStep (partCode c pt) A B)
    {s : MachineData} (hs : A s) (hcells : FrameMem c.cfg R ra t s)
    (hx29 : s.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec) (hr : InReserve c.cfg e t s)
    (hk : ∀ u, B s u →
      Always I (gstepUntil alignedMachine SpAligned
          (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
        ⟨u, (before ++ (fl ++ after)).toExecutable.addrOf (before.length +
          (enter c).prog.length + (bodyProg c pre).length + (partCode c pt).length)⟩) :
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ :=
  body_part hB hlink hparts hne hp hfp hsp hst hcl hfree hcells hx29 hr
    (P := fun j u => j = (partCode c pt).length ∧ B s u)
    (fun {l} => by
      have := h s hs
      rw [show l.start = (partCode c pt).toExecutable.addrOf 0 by
        rw [Kraken.Executable.addrOf_zero]; rfl] at this
      exact eventually_weaken _ _ _ _ (fun st hst => ⟨_, Nat.le_refl _, hst.1, rfl, hst.2⟩) this)
    (fun _ u _ hP _ => by rw [hP.1]; exact hk u hP.2)

/-- **A part run to a `brk` of its code** (an allocation's or a release's failed check): the run
stops there, a trap of the body (`ht`), with the memory and `sp` as at the start. -/
theorem body_trapRun (hB : BodyFrame c parts before fl after Rs e R ra t I stop)
    (hlink : LinkedAs (fnProg c name parts) fl) {pt : FnPart}
    (hparts : parts = pre ++ pt :: post) (hne : pt ≠ .earlyReturn)
    (hp : MemShape (partCode c pt)) (hfp : FpShape (partCode c pt))
    (hsp : SpShape (partCode c pt)) (hst : PartSteps (partCode c pt))
    (hcl : alignedMachine.Closed (partCode c pt))
    (hfree : resolverFreeB (partCode c pt) = true) {jt : Nat}
    (hjt : (partCode c pt)[jt]? = some trapInstr)
    (ht : DynTrapAt c parts ((bodyProg c pre).length + jt)) {B : MachineData → Prop}
    {s : MachineData}
    (h : ∀ [WellFormedLayout (partCode c pt)],
      Eventually (alignedStep (partCode c pt).toExecutable)
        (fun st => st.pc = (partCode c pt).toExecutable.addrOf jt ∧ B st.data)
        ⟨s, (partCode c pt).toExecutable.addrOf 0⟩)
    (hcells : FrameMem c.cfg R ra t s)
    (hx29 : s.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec) (hr : InReserve c.cfg e t s)
    (hBsp : ∀ u, B u → u.regs.SP = s.regs.SP) (hBfp : ∀ u, B u → u.regs.X29 = s.regs.X29)
    (hQ : ∀ u, B u → u.dmem = s.dmem → SpAligned u ∧
      Q ⟨u, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length + jt)⟩) :
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ := by
  have hjlt : jt < (partCode c pt).length := (List.getElem?_eq_some_iff.mp hjt).1
  have hWt := DynTrapAt.brk_at (before := before) (after := after) hlink ht
  refine body_seg hB hlink hparts hne hp (a := []) (b := []) (by simp) hp hfp hcl hfree hcells hx29
    (P := fun j u => j = jt ∧ B u)
    (fun {_} => by
      obtain ⟨K, hK0, hK, hKsp⟩ := hst.steps
      exact ⟨fun st => SpInv (partCode c pt) s.regs.SP st ∧ K st, eventually_weaken _ _ _ _
        (fun st hst => ⟨jt, Nat.le_of_lt hjlt, hst.1, rfl, hst.2⟩) h, ⟨.inl rfl, hK0 s⟩,
        fun _ _ _ hd hpos _ _ hJ _ hs => step1_and (step1_spInv hsp hd hpos hJ.1 hs)
          (hK _ _ _ hd hpos hJ.2 _ hs),
        fun _ _ _ hd hpos hJ _ hs => hKsp _ _ _ hd hpos hJ.2 _ hs,
        fun _ _ u hd hpos hJ => by
          have hv : u.regs.SP = s.regs.SP := hJ.1.resolve_right fun h => addrOf_ne_end hd hpos h
          unfold InReserve; rw [hv]; exact hr⟩) ?_
  rintro j u - ⟨rfl, hu⟩ hm
  dsimp only [List.length_nil, Nat.add_zero] at hm ⊢
  have hm' : u.dmem = s.dmem := hm.resolve_right fun he => by
    have hWt' := hWt
    rw [← Nat.add_assoc] at hWt'
    exact addrOf_ne_of_pos (n := (partCode c pt).length - j) hWt' (size_pos_of_instr hWt')
      (by omega) (by rw [Nat.add_assoc _ j, Nat.add_sub_cancel' (Nat.le_of_lt hjlt)]; exact he.symm)
  obtain ⟨ha, hq⟩ := hQ u hu hm'
  have hv := hBsp u hu
  rw [Nat.add_assoc (before.length + _)] at hq ⊢
  have hr' : InReserve c.cfg e t u := by unfold InReserve; rw [hv]; exact hr
  exact body_trapped hB hlink ht (hcells.of_dmem hm'.symm) (by rw [hBfp u hu]; exact hx29) ha
    hr' hq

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

/-- **The probes of an allocation from `FrameInvD` are readable**: they are in the reservation
below `C`, which the target `T` (aligned, `B − e ≤ T ≤ C`) is within. -/
theorem FrameInvD.probes_readable {c : CheckedFrameConfig} {e : Nat} {L Out R : Mem 64 → Prop}
    {ra : Int64} {gh : DynGhost} {t s : MachineData} (hF : FrameInvD c.cfg e L Out R ra gh t s)
    {T : BitVec 64}
    (hTC : T.toNat ≤ (dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks).toNat)
    (hTe : ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat - e ≤ T.toNat)
    (hT16 : T.toNat % 16 = 0) :
    let C := dynSp ((geometry c.cfg).bodySp t.regs.SP.toBitVec) gh.blocks
    ∀ a ∈ dynProbeAddrs C.toNat (C.toNat - T.toNat), Readable s.dmem (.ofNat 64 a) := by
  intro C
  have hsa := hF.sp_aligned
  obtain ⟨hdyn, -, hroom, hsp, hok, -, -, -, -, hm⟩ := hF
  have hN0 : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  obtain ⟨hB, -, -⟩ := dyn_geometry hdyn hN0
  have hCB : C.toNat ≤ ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat := dynSp_le_of_ok hok
  have heB : e ≤ ((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat := by
    rw [hB]; simp only [geometry_N] at hroom; omega
  have hC16 : C.toNat % 16 = 0 := by
    have : s.regs.SP.toBitVec = C := hsp
    rw [← this]; exact hsa
  have hdC : e - (((geometry c.cfg).bodySp t.regs.SP.toBitVec).toNat - C.toNat) ≤ C.toNat := by
    omega
  have hCl := C.isLt
  obtain ⟨F, hm'⟩ : ∃ F, s.dmem =⋆ Reserve (e - (((geometry c.cfg).bodySp
      t.regs.SP.toBitVec).toNat - C.toNat)) C ⋆ F :=
    ⟨_, by rw [Std.ExtHashMap.sep_comm _ (Reserve _ _), Std.ExtHashMap.sep_assoc] at hm; exact hm⟩
  exact readable_probes hm' (by rw [reserve_lo hdC]; omega) hTC (by rw [reserve_lo hdC]; omega)
    (by rw [reserve_lo hdC]; omega) (by omega)

section DynParts

variable {c : CheckedFrameConfig} {parts : List FnPart} {before fl after : Code}
  [lW : WellFormedLayout (before ++ (fl ++ after))] {Rs : SymbolResolver} {ra : Int64}
  {t : MachineData} {I stop Q : MachineState → Prop} {name : String}
  {pre post : List FnPart} {e : Nat} {L Out R : Mem 64 → Prop} {gh : DynGhost}

/-- **An allocation's code in the body, piece by piece** (`FrameInvD.dynAlloc_end`), when it does
not trap: its checks (keeping `sp` at `C`), its descent (from `C` down to `T`, with `T ≤ sp ≤ C`
at each step: `DescK`) and its result (keeping `sp` at `T`), each by `body_seg`, so every state
is within the reservation. For `body_dynAlloc` and `body_alloca`. -/
theorem body_allocRun (hB : BodyFrame c parts before fl after Rs e R ra t I stop)
    (hlink : LinkedAs (fnProg c name parts) fl) {pt : FnPart}
    (hparts : parts = pre ++ pt :: post) (hne : pt ≠ .earlyReturn) {size : DynSize}
    {dst : XReg} {lbl : String} {la : Nat} {f : Fragment}
    (hf : AArch64Asm.Frame.dynAlloc c.cfg size dst lbl la = .ok f) (hpt : partCode c pt = f.prog)
    {s : MachineData} (N : BitVec 64) :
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
  intro g B C T hF hNv h1 h2 h3 hk
  obtain ⟨hprog, hcl0, -, -, hla, -⟩ := dynAlloc_ok hf
  have hkk : max 4 la < 64 := by simp only [maxDynLog2Align] at hla; omega
  have hO16 := c.cfg.outPad_spec.1
  have hO := hF.outPad_lt
  obtain ⟨hk1m, hk2m, hk3m, hf1, hf2, hf3⟩ := dynAlloc_pieces size (max 4 la) c.cfg.outPad lbl dst
  have hp : MemShape (partCode c pt) := hpt ▸ (dynAlloc_part hf).1
  have hsp : s.regs.SP.toBitVec = C := hF.2.2.2.1
  have ha := hF.sp_aligned
  have hrs := hF.inReserve
  have hCB : C.toNat ≤ B.toNat := dynSp_le_of_ok hF.2.2.2.2.1
  have hT : T.toNat = (dynBlock C N (max 4 la)).toNat - c.cfg.outPad := dynTarget_toNat _ _ _ _ h2
  have hBl := dynBlock_le C N (max 4 la) h1
  have hT16 : T.toNat % 16 = 0 := dynTarget_aligned C N (Nat.le_max_left 4 la) hkk hO16
  have hTC : T.toNat ≤ C.toNat := by omega
  have hread := hF.probes_readable hTC h3 hT16
  have hcells := hF.frameMem
  have hx29 := hF.x29_dynFp
  have hdst : dst ≠ .X29 := fun h => (dynAlloc_ok hf).2.2.2.2.2.2.2.2.2 _
    (mem_keeps (n := "x29") (by simp [FnPart.rowRegs])
      (x29_not_mayWrite (c := c) (dynAlloc_ok hf).2.2.1)) h.symm
  -- the checks
  refine body_seg hB hlink hparts hne hp (a := [])
    (b := dynDescent lbl ++ dynResult c.cfg.outPad dst) (by rw [hpt, hprog]; simp [dynAllocProg])
    (.of_all hk1m) (dynCheck_fpShape _ _ _ _) (dynCheck_closed _ _ _ _) hf1 hcells hx29
    (P := fun j u => j = (dynCheck size (max 4 la) c.cfg.outPad lbl).length ∧
      OnlyChanges dynCheckClobbers s u ∧ (u.regs.getXReg .X16).toBitVec = T)
    (fun {_} => ⟨SpInv _ s.regs.SP, ?_, .inl rfl,
      fun _ _ _ hd hpos _ _ hJ _ hs => step1_spInv (dynCheck_spShape _ _ _ _) hd hpos hJ hs,
      fun _ _ _ hd hpos _ _ hs => step1_spOrProbe_all (dynCheck_noSp _ _ _ _) hd hpos hs,
      fun _ _ u hd hpos hJ => by
        have hv : u.regs.SP = s.regs.SP := hJ.resolve_right fun h => addrOf_ne_end hd hpos h
        unfold InReserve; rw [hv]; exact hrs⟩) ?_
  · have := dynCheck_run (R := Executable.resolver
      (dynCheck size (max 4 la) c.cfg.outPad lbl).toExecutable) hO (CodeAt.refl _) ha
      (post := fun st => ∃ j ≤ (dynCheck size (max 4 la) c.cfg.outPad lbl).length,
        st.pc = (dynCheck size (max 4 la) c.cfg.outPad lbl).toExecutable.addrOf j ∧
        j = (dynCheck size (max 4 la) c.cfg.outPad lbl).length ∧
        OnlyChanges dynCheckClobbers s st.data ∧ (st.data.regs.getXReg .X16).toBitVec = T)
      (fun s' hk' _ _ hx => .done _ ⟨_, Nat.le_refl _, by rw [Nat.zero_add], rfl, hk',
        by rw [hx, hsp, hNv]⟩)
      (fun _ _ hfail => absurd ⟨by rw [hsp, hNv]; exact h1, by rw [hsp, hNv]; exact h2⟩ hfail)
    unfold ARun at this
    rw [alignedStep_withResolver_resolver] at this
    exact this
  rintro j u1 - ⟨rfl, hk1, hx1⟩ -
  have hsp1 : u1.regs.SP.toBitVec = C := by rw [hk1.sp_eq rfl, hsp]
  have ha1 : SpAligned u1 := hk1.spAligned rfl ha
  have hfp1 : u1.regs.X29 = s.regs.X29 := hk1.xreg_eq (r := .X29) (by simp [dynCheckClobbers])
  -- the descent
  refine body_seg hB hlink hparts hne hp (a := dynCheck size (max 4 la) c.cfg.outPad lbl)
    (b := dynResult c.cfg.outPad dst) (by rw [hpt, hprog]; simp [dynAllocProg])
    (.of_all hk2m) (dynDescent_fpShape lbl) (dynDescent_closed lbl) hf2
    (hcells.of_dmem hk1.dmem_eq.symm) (by rw [hfp1]; exact hx29)
    (P := fun j u => j = (dynDescent lbl).length ∧ OnlyChanges dynDescentClobbers u1 u ∧
      SpAligned u ∧ u.regs.SP.toBitVec = T)
    (fun {_} => ⟨AtIdx (dynDescent lbl) (DescK C.toNat T.toNat), ?_,
      AtIdx.of_instr (m := 0) rfl ⟨by rw [hsp1], by rw [hx1]⟩,
      fun _ _ _ hd hpos _ _ hJ _ hs => step1_descK hTC C.isLt hd hpos hJ hs,
      fun _ _ _ hd hpos _ _ hs => descent_spOrProbe hd hpos hs,
      fun j d u hd hpos hJ => by
        have := DescK.sp hTC (hJ j d hd hpos rfl) (descent_idx hd hpos)
        dsimp only at this
        exact (show B.toNat - e ≤ u.regs.SP.toBitVec.toNat ∧
          u.regs.SP.toBitVec.toNat ≤ B.toNat from ⟨by omega, by omega⟩)⟩) ?_
  · have := dynDescent_run (R := Executable.resolver (dynDescent lbl).toExecutable)
      (post := fun st => ∃ j ≤ (dynDescent lbl).length,
        st.pc = (dynDescent lbl).toExecutable.addrOf j ∧ j = (dynDescent lbl).length ∧
        OnlyChanges dynDescentClobbers u1 st.data ∧ SpAligned st.data ∧
        st.data.regs.SP.toBitVec = T)
      (CodeAt.refl _) ha1 hx1 (by rw [hsp1]; exact hTC) hT16
      (fun a ha' => by rw [hk1.dmem_eq]; rw [hsp1] at ha'; exact hread a ha')
      (fun s' hk' ha' hsp' => .done _ ⟨_, Nat.le_refl _, by rw [Nat.zero_add], rfl, hk', ha',
        hsp'⟩)
    unfold ARun at this
    rw [alignedStep_withResolver_resolver] at this
    exact this
  rintro j u2 - ⟨rfl, hk2, ha2, hsp2⟩ -
  have hfp2 : u2.regs.X29 = s.regs.X29 :=
    (hk2.xreg_eq (r := .X29) (by simp [dynDescentClobbers])).trans hfp1
  rw [show ∀ x, x + (dynCheck size (max 4 la) c.cfg.outPad lbl).length + (dynDescent lbl).length
    = x + (dynCheck size (max 4 la) c.cfg.outPad lbl ++ dynDescent lbl).length from fun x => by
      simp [Nat.add_assoc]]
  -- the result
  refine body_seg hB hlink hparts hne hp
    (a := dynCheck size (max 4 la) c.cfg.outPad lbl ++ dynDescent lbl) (b := [])
    (by rw [hpt, hprog]; simp [dynAllocProg]) (.of_all hk3m) (dynResult_fpShape _ hdst)
    (dynResult_closed _ _) hf3 (hcells.of_dmem (hk1.dmem_eq.symm.trans hk2.dmem_eq.symm))
    (by rw [hfp2]; exact hx29)
    (P := fun j u => j = (dynResult c.cfg.outPad dst).length ∧
      OnlyChanges { xregs := [dst] } u2 u ∧ SpAligned u ∧
      (u.regs.getXReg dst).toBitVec = u2.regs.SP.toBitVec + .ofNat 64 c.cfg.outPad)
    (fun {_} => ⟨SpInv _ u2.regs.SP, ?_, .inl rfl,
      fun _ _ _ hd hpos _ _ hJ _ hs => step1_spInv (dynResult_spShape _ _) hd hpos hJ hs,
      fun _ _ _ hd hpos _ _ hs => step1_spOrProbe_all (dynResult_keepsSp _ _) hd hpos hs,
      fun _ _ u hd hpos hJ => by
        have hv : u.regs.SP = u2.regs.SP := hJ.resolve_right fun h => addrOf_ne_end hd hpos h
        exact (show B.toNat - e ≤ u.regs.SP.toBitVec.toNat ∧
          u.regs.SP.toBitVec.toNat ≤ B.toNat by rw [hv, hsp2]; exact ⟨h3, by omega⟩)⟩) ?_
  · have := dynResult_run (R := Executable.resolver (dynResult c.cfg.outPad dst).toExecutable)
      (post := fun st => ∃ j ≤ (dynResult c.cfg.outPad dst).length,
        st.pc = (dynResult c.cfg.outPad dst).toExecutable.addrOf j ∧
        j = (dynResult c.cfg.outPad dst).length ∧ OnlyChanges { xregs := [dst] } u2 st.data ∧
        SpAligned st.data ∧
        (st.data.regs.getXReg dst).toBitVec = u2.regs.SP.toBitVec + .ofNat 64 c.cfg.outPad)
      (CodeAt.refl _) ha2
      (fun s' hk' ha' hd' => .done _ ⟨_, Nat.le_refl _, by rw [Nat.zero_add], rfl, hk', ha', hd'⟩)
    unfold ARun at this
    rw [alignedStep_withResolver_resolver] at this
    exact this
  rintro j u3 - ⟨rfl, hk3, ha3, hd3⟩ -
  have hOC : OnlyChanges f.clobbers s u3 := by
    rw [(dynAlloc_ok hf).2.1]
    exact ((hk1.mono (by simp [Clobbers.Sub, dynCheckClobbers, dynClobbers])).trans
      (hk2.mono (by simp [Clobbers.Sub, dynDescentClobbers, dynClobbers]))).trans
      (hk3.mono (by simp [Clobbers.Sub, dynClobbers]))
  have hsp3 : u3.regs.SP.toBitVec = T := by rw [hk3.sp_eq rfl, hsp2]
  have hdst : (u3.regs.getXReg dst).toBitVec = dynBlock C N (max 4 la) := by
    rw [hd3, hsp2]; exact BitVec.sub_add_cancel _ _
  rw [show ∀ x, x + (dynCheck size (max 4 la) c.cfg.outPad lbl ++ dynDescent lbl).length +
    (dynResult c.cfg.outPad dst).length = x + f.prog.length from fun x => by
      simp [hprog, dynAllocProg, Nat.add_assoc]]
  exact hk u3 (FrameInvD.dynAlloc_end hf N h1 h2 h3 s hF u3 hOC ha3 hsp3) hOC hdst

/-- **An allocation's code in the body that traps** (`dynAlloc_trap`): its checks keep `sp`
and stop at their `brk`. For `body_dynAlloc_trap` and `body_alloca_trap`. -/
theorem body_allocTrap (hB : BodyFrame c parts before fl after Rs e R ra t I stop)
    (hlink : LinkedAs (fnProg c name parts) fl) {pt : FnPart}
    (hparts : parts = pre ++ pt :: post) (hne : pt ≠ .earlyReturn) {size : DynSize}
    {dst : XReg} {lbl : String} {la : Nat} {f : Fragment}
    (hf : AArch64Asm.Frame.dynAlloc c.cfg size dst lbl la = .ok f) (hpt : partCode c pt = f.prog)
    (ht : DynTrapAt c parts ((bodyProg c pre).length + dynTrapIdx size c.cfg.outPad))
    {s : MachineData} (hF : FrameInvD c.cfg e L Out R ra gh t s)
    (hfail : ¬((size.value s.regs).toNat ≤ s.regs.SP.toBitVec.toNat ∧
      c.cfg.outPad ≤ (dynBlock s.regs.SP.toBitVec (size.value s.regs) (max 4 la)).toNat))
    (hQ : ∀ u, OnlyChanges dynCheckClobbers s u →
      Q ⟨u, (before ++ (fl ++ after)).toExecutable.addrOf (before.length +
        (enter c).prog.length + (bodyProg c pre).length + dynTrapIdx size c.cfg.outPad)⟩) :
    Always I (gstepUntil alignedMachine SpAligned
        (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs) stop) Q
      ⟨s, (before ++ (fl ++ after)).toExecutable.addrOf
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ := by
  obtain ⟨hprog, -⟩ := dynAlloc_ok hf
  obtain ⟨hk1m, -, -, hf1, -⟩ := dynAlloc_pieces size (max 4 la) c.cfg.outPad lbl dst
  have hp : MemShape (partCode c pt) := hpt ▸ (dynAlloc_part hf).1
  have ha := hF.sp_aligned
  have hrs := hF.inReserve
  have hcells := hF.frameMem
  refine body_seg hB hlink hparts hne hp (a := [])
    (b := dynDescent lbl ++ dynResult c.cfg.outPad dst) (by rw [hpt, hprog]; simp [dynAllocProg])
    (.of_all hk1m) (dynCheck_fpShape _ _ _ _) (dynCheck_closed _ _ _ _) hf1 hcells
    hF.x29_dynFp
    (P := fun j u => j = dynTrapIdx size c.cfg.outPad ∧ OnlyChanges dynCheckClobbers s u)
    (fun {_} => ⟨SpInv _ s.regs.SP, ?_, .inl rfl,
      fun _ _ _ hd hpos _ _ hJ _ hs => step1_spInv (dynCheck_spShape _ _ _ _) hd hpos hJ hs,
      fun _ _ _ hd hpos _ _ hs => step1_spOrProbe_all (dynCheck_noSp _ _ _ _) hd hpos hs,
      fun _ _ u hd hpos hJ => by
        have hv : u.regs.SP = s.regs.SP := hJ.resolve_right fun h => addrOf_ne_end hd hpos h
        unfold InReserve; rw [hv]; exact hrs⟩) ?_
  · have hc : CodeAt (dynCheck size (max 4 la) c.cfg.outPad lbl ++ dynDescent lbl) 0
        (dynAllocProg size (max 4 la) c.cfg.outPad lbl) := CodeAt.refl _
    have := dynCheck_run (R := Executable.resolver
      (dynCheck size (max 4 la) c.cfg.outPad lbl).toExecutable) hF.outPad_lt (CodeAt.refl _) ha
      (post := fun st => ∃ j ≤ (dynCheck size (max 4 la) c.cfg.outPad lbl).length,
        st.pc = (dynCheck size (max 4 la) c.cfg.outPad lbl).toExecutable.addrOf j ∧
        j = dynTrapIdx size c.cfg.outPad ∧ OnlyChanges dynCheckClobbers s st.data)
      (fun _ _ hN hA _ => absurd ⟨hN, hA⟩ hfail)
      (fun _ hk' _ => .done _ ⟨_, by simp [dynCheck_length, dynTrapIdx],
        by rw [Nat.zero_add], rfl, hk'⟩)
    unfold ARun at this
    rw [alignedStep_withResolver_resolver] at this
    exact this
  rintro j u - ⟨rfl, hk'⟩ -
  have hv : u.regs.SP = s.regs.SP := hk'.sp_eq rfl
  have hr' : InReserve c.cfg e t u := by unfold InReserve; rw [hv]; exact hrs
  have hq := hQ u hk'
  rw [Nat.add_assoc (before.length + _)] at hq
  have := body_trapped (Q := Q) hB hlink ht (hcells.of_dmem hk'.dmem_eq.symm)
    (by rw [show u.regs.X29 = s.regs.X29 from hk'.xreg_eq (r := .X29)
      (by simp [dynCheckClobbers])]; exact hF.x29_dynFp) (hk'.spAligned rfl ha) hr' hq
  rw [← Nat.add_assoc] at this
  exact this

/-- **An allocation in the body** (`FrameInvD.dynAlloc`, piece by piece: `body_allocRun`, with
`I` at each state of its checks, its descent loop and its result), when it does not trap. -/
theorem body_dynAlloc (hB : BodyFrame c parts before fl after Rs e R ra t I stop)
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
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ :=
  body_allocRun hB hlink hparts (fun h => by cases h) hf rfl N

/-- **An allocation in the body that traps** (`dynAlloc_trap`: its size or block would wrap):
the run stops at its `brk`, a trap of the body, with `I` at each state before. -/
theorem body_dynAlloc_trap (hB : BodyFrame c parts before fl after Rs e R ra t I stop)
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
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ :=
  body_allocTrap hB hlink hparts (fun h => by cases h) hf rfl
    (by rw [hparts]; exact DynTrapAt.of_dynAlloc hf) hF hfail hQ

/-- **An `alloca` in the body**: `body_allocRun`. -/
theorem body_alloca (hB : BodyFrame c parts before fl after Rs e R ra t I stop)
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
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ :=
  body_allocRun hB hlink hparts (fun h => by cases h) (alloca_ok hf).2 rfl N

/-- **An `alloca` in the body that traps**: `body_allocTrap`. -/
theorem body_alloca_trap (hB : BodyFrame c parts before fl after Rs e R ra t I stop)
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
        (before.length + (enter c).prog.length + (bodyProg c pre).length)⟩ :=
  body_allocTrap hB hlink hparts (fun h => by cases h) (alloca_ok hf).2 rfl
    (by rw [hparts]; exact DynTrapAt.of_alloca hf) hF hfail hQ

/-- **A mark in the body** (`FrameInvD.mark`; a mark keeps `sp`). -/
theorem body_mark (hB : BodyFrame c parts before fl after Rs e R ra t I stop)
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
  have hsp : SpShape f.prog := by rw [(mark_ok hf).1]; exact markProg_spShape _
  have hst : PartSteps f.prog := by
    rw [(mark_ok hf).1]; exact PartSteps.of_keepsSp (markProg_keepsSp _)
  have hfp : FpShape f.prog := by rw [(mark_ok hf).1]; exact markProg_fpShape _
  have hspec := fun [_l : WellFormedLayout f.prog] =>
    FrameInvD.mark (e := e) (L := L) (Out := Out) (R := R) (ra := ra) (gh := gh) (t := t) hf
  exact body_fragment hB hlink hparts (fun h => by cases h) hp hfp hsp hst hcl hfree
    (fun {l} => @hspec l) hF hF.frameMem hF.x29_dynFp hF.inReserve
    fun u ⟨hu1, hu2, hu3⟩ => hk u hu1 hu2 hu3

/-- **A release in the body** (`FrameInvD.release`): to a live mark, it does not trap. Its
states keep `sp` but for its end, after `mov sp, x16`. -/
theorem body_release (hB : BodyFrame c parts before fl after Rs e R ra t I stop)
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
  have hsp : SpShape f.prog := by rw [(release_ok hf).1]; exact releaseProg_spShape _ _
  have hst : PartSteps f.prog := by rw [(release_ok hf).1]; exact releaseProg_steps _ _
  have hfp : FpShape f.prog := by rw [(release_ok hf).1]; exact releaseProg_fpShape _ _
  have hspec := fun [_l : WellFormedLayout f.prog] =>
    FrameInvD.release (e := e) (L := L) (Out := Out) (R := R) (ra := ra) (gh := gh) (t := t) hf hv
  exact body_fragment hB hlink hparts (fun h => by cases h) hp hfp hsp hst hcl hfree
    (fun {l} => @hspec l) hF hF.frameMem hF.x29_dynFp hF.inReserve
    fun u ⟨hu1, hu2, hu3⟩ => hk u hu1 hu2 hu3

/-- **A release in the body that traps** (`release_trap`: the value in the mark's slot is below
`sp`, so it is no live mark): the run stops at its `brk`, a trap of the body, with `sp` as at
the start. -/
theorem body_release_trap (hB : BodyFrame c parts before fl after Rs e R ra t I stop)
    (hlink : LinkedAs (fnProg c name parts) fl) {i : Nat} {lbl : String} {f : Fragment}
    (hparts : parts = pre ++ .release i lbl f :: post)
    (hf : AArch64Asm.Frame.release c.cfg i lbl = .ok f) {s : MachineData} {A : BitVec 64}
    {v : UInt64} {F : Mem 64 → Prop} (ha : SpAligned s) (hcells : FrameMem c.cfg R ra t s)
    (hx29 : s.regs.X29.toBitVec = dynFp c.cfg t.regs.SP.toBitVec) (hr : InReserve c.cfg e t s)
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
  have hsp : SpShape f.prog := by rw [(release_ok hf).1]; exact releaseProg_spShape _ _
  have hst : PartSteps f.prog := by rw [(release_ok hf).1]; exact releaseProg_steps _ _
  have hfp : FpShape f.prog := by rw [(release_ok hf).1]; exact releaseProg_fpShape _ _
  have hc : CodeAt f.prog 0 (releaseProg ((geometry c.cfg).markFromFp i) lbl) :=
    (release_ok hf).1 ▸ CodeAt.refl _
  refine body_trapRun hB hlink hparts (fun h => by cases h) hp hfp hsp hst hcl hfree
    (B := OnlyChanges { xregs := [.X16, .X17], nzcv := true } s)
    (jt := relTrapIdx ((geometry c.cfg).markFromFp i))
    (by have := relTrap_brk hc; rwa [Nat.zero_add] at this)
    (by rw [hparts]; exact DynTrapAt.of_release hf) (fun {l} => ?_) hcells hx29 hr
    (fun _ hu => hu.sp_eq rfl) (fun _ hu => hu.xreg_eq (r := .X29) (by simp))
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
cells and the reservation (`bodyInvD_of_cells`), and a stop is an exit or a trap. -/
theorem BodyFrame.D (hd : c.cfg.dynamic = true) {e : Nat} {R : Mem 64 → Prop}
    {InBody ValidEntry : Int64 → Prop}
    {OwnF : MachineData → Int64 → MachineState → Prop} {Targets : Int64 → Int64 → Prop} :
    BodyFrame c parts before fl after Rs e R ra t
      (BodyInvD c.cfg e ra t (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
        InBody OwnF ValidEntry Targets)
      (fun st => atExitD c.cfg t (fun pc => ∃ j ∈ exits c parts,
          pc = (before ++ (fl ++ after)).toExecutable.addrOf
            (before.length + (enter c).prog.length + j)) st ∨
        ∃ i, DynTrapAt c parts i ∧ st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
          (before.length + (enter c).prog.length + i)) where
  inv _ hu _ _ hr hc hb _ := bodyInvD_of_cells hd hu.1 hr hc hb
  exit _ x hx hpc hfp := .inl ⟨⟨x, hx, hpc⟩, hfp⟩
  stop _ _ h := by
    rcases h with ⟨⟨j, hj, hpc⟩, -⟩ | ⟨i, hi, hpc⟩
    · exact ⟨j, .inl hj, hpc⟩
    · exact ⟨i, .inr hi, hpc⟩

/-- **`FunctionContractPD`'s body invariant and stop** meet `BodyFrame`: a return of the
activation has `sp` at the entry's `E`, above the body's `B` (`bodySp_lt`), so it is not within
the reservation, whatever the return address (a recursive call's return into the body
included). -/
theorem BodyFrame.PD (hd : c.cfg.dynamic = true) {e : Nat} {R : Mem 64 → Prop}
    {InBody ValidEntry : Int64 → Prop}
    {OwnF : MachineData → Int64 → MachineState → Prop} {Targets : Int64 → Int64 → Prop}
    (hN : 0 < (geometry c.cfg).N) (hroom : (geometry c.cfg).N ≤ t.regs.SP.toBitVec.toNat) :
    BodyFrame c parts before fl after Rs e R ra t
      (BodyInvPD c.cfg e ra t (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
        InBody OwnF ValidEntry Targets)
      (fun st => atExitD c.cfg t (fun pc => ∃ j ∈ exits c parts,
          pc = (before ++ (fl ++ after)).toExecutable.addrOf
            (before.length + (enter c).prog.length + j)) st ∨
        Returned ra t.regs.SP.toBitVec st ∨
        ∃ i, DynTrapAt c parts i ∧ st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
          (before.length + (enter c).prog.length + i)) where
  inv _ hu _ _ hr hc hb _ := bodyInvPD_of_cells hd hu.1 hr hc hb
  exit _ x hx hpc hfp := .inl ⟨⟨x, hx, hpc⟩, hfp⟩
  stop _ hr h := by
    rcases h with ⟨⟨j, hj, hpc⟩, -⟩ | ⟨-, hsp⟩ | ⟨i, hi, hpc⟩
    · exact ⟨j, .inl hj, hpc⟩
    · have := bodySp_lt hN hroom
      have := hr.2
      rw [hsp] at this
      omega
    · exact ⟨i, .inr hi, hpc⟩

/-- **`FunctionContractPD`'s body invariant with the caller's guard**: `BodyFrame.PD`, and the
guard's invariant (`GuardInv`) at the body-row code with `x29` the frame pointer, from each
step's shape (`BodyFrame.inv`'s, at the body's own positions: body-row code by `BodyRows`). A
call's `GuardInv` is `body_callP`'s premise (`CallStep.of_bl`); a callee's states have it as
they are not own (`StaysOutD`). -/
theorem BodyFrame.PDG (hd : c.cfg.dynamic = true) {e : Nat} {R : Mem 64 → Prop}
    {ValidEntry : Int64 → Prop}
    {OwnF : MachineData → Int64 → MachineState → Prop} {Targets : Int64 → Int64 → Prop}
    (hN : 0 < (geometry c.cfg).N) (hroom : (geometry c.cfg).N ≤ t.regs.SP.toBitVec.toNat)
    {name : String} (hrows : BodyRows c name parts) (hlink : LinkedAs (fnProg c name parts) fl) :
    BodyFrame c parts before fl after Rs e R ra t
      (fun u => BodyInvPD c.cfg e ra t
          (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
          (bodyCode c parts (before ++ (fl ++ after)) before.length) OwnF ValidEntry Targets u ∧
        GuardInv (Executable.withResolver (before ++ (fl ++ after)).toExecutable Rs)
          (bodyCode c parts (before ++ (fl ++ after)) before.length)
          (dynFp c.cfg t.regs.SP.toBitVec)
          (fun st => atExitD c.cfg t (fun pc => ∃ j ∈ exits c parts,
              pc = (before ++ (fl ++ after)).toExecutable.addrOf
                (before.length + (enter c).prog.length + j)) st ∨
            Returned ra t.regs.SP.toBitVec st ∨
            ∃ i, DynTrapAt c parts i ∧ st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
              (before.length + (enter c).prog.length + i)) u)
      (fun st => atExitD c.cfg t (fun pc => ∃ j ∈ exits c parts,
          pc = (before ++ (fl ++ after)).toExecutable.addrOf
            (before.length + (enter c).prog.length + j)) st ∨
        Returned ra t.regs.SP.toBitVec st ∨
        ∃ i, DynTrapAt c parts i ∧ st.pc = (before ++ (fl ++ after)).toExecutable.addrOf
          (before.length + (enter c).prog.length + i)) where
  inv u hu hx ha hr hc hb hsp :=
    ⟨(BodyFrame.PD hd hN hroom (OwnF := OwnF) (ValidEntry := ValidEntry)
        (Targets := Targets)).inv u hu hx ha hr hc hb hsp,
      GuardInv.of_spStep hc fun hns => (hsp hns).mono fun _ h => hrows.bodyCode hlink h⟩
  exit _ x hx hpc hfp := .inl ⟨⟨x, hx, hpc⟩, hfp⟩
  stop _ hr h := by
    rcases h with ⟨⟨j, hj, hpc⟩, -⟩ | ⟨-, hsp⟩ | ⟨i, hi, hpc⟩
    · exact ⟨j, .inl hj, hpc⟩
    · have := bodySp_lt hN hroom
      have := hr.2
      rw [hsp] at this
      omega
    · exact ⟨i, .inr hi, hpc⟩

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
theorem body_scope (hB : BodyFrame c parts before fl after Rs e R ra t I stop)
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
theorem body_scope_trap (hB : BodyFrame c parts before fl after Rs e R ra t I stop)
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
