/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.OmniSemantics
public import VerifiedAsm.Verified

/-!
# Guarded runs: a condition at every executed call, over a machine

Kraken's `Eventually (M.step e) post init` says every run from `init` reaches `post`; it says
nothing about the states on the way. A *guarded run* `Eventually (gstep M A e) post init` is the
same, except that every step it takes from a state whose instruction is a call (the machine's
`GuardedMachine.isCall`) also requires `A` of that state (`CallGuard`). So a guarded run proves
`A` (for frames: the stack pointer's alignment) at every call that executes before `post`, **for
executables whose sizes advance the address** (`SizesAdvance`: every directive's size is below
`2 ^ 64`, so `Int64.ofNat size` is its real advance, and every instruction's is positive;
`toExecutable_sizesAdvance` gives it for `Program.toExecutable` at a `WellFormedLayout`). The
guard is checked on the state at the start of the step, and one step runs every directive at
`st.pc`. When sizes advance the address, those are zero-size labels and empty data, which leave
the state unchanged, and then the one instruction; so the call runs in the guarded state.
Otherwise the guarantee does not hold: in a raw `Executable` (or at a `Layout` that is not well
formed) an instruction recorded with size 0, or with size `2 ^ 64` (an advance of 0 modulo
`2 ^ 64`), shares its address with the following call and changes the state within the step,
after the guard. All the frame theorems use `Program.toExecutable` at a `WellFormedLayout`.

`GuardedMachine M` is what the framework needs of the machine `M` beyond `Machine`: which
directives are calls, and two laws about one step of a laid-out program, which are the step case
of Kraken's `Eventually.mono_of_zeroSizePrefix` (`step_mono`: a step at an address of a
label-closed `p` is a step of a program `q` whose directives there are `p`'s after zero-size ones;
`step_inert`: a step at an address where every directive has size zero ends where it started).
The instances are `X86Asm.guardedMachine` (`call`) and `AArch64Asm.guardedMachine` (`BL`, `BLR`
and `BLR_tlsdesc`).

* `GEventually.of_noCalls`: a plain run of a program without calls is guarded, for any `A` (the
  condition is vacuous).
* `GEventually.mono_of_zeroSizePrefix`, `append_left`/`append_right`, `lift_left`/`lift_right`:
  Kraken's lemmas that run a part inside a larger program, for guarded runs.
* `GSpec` is `FragmentSpec` with guarded runs; `GSpec.seq`/`seq_exit` sequence them, and
  `GSpec.of_noCalls` turns a `FragmentSpec` of a call-free program into a `GSpec`.
* `Sub p W i`: `p`, at its layout, is the part of `W` from index `i`; `GEventually.of_sub` runs a
  label-closed part inside the whole, and `GRun` is a guarded run between two addresses of a
  whole program.
* `gstepUntil`: runs that stop at the first state satisfying a predicate (a callee's return).
* `Eventually.of_gstep`: a guarded run is a run.
* `Always I T post init`: every state of every run satisfies `I`, the last included
  (`Always.mono`, `Always.trans`, `Always.init`).
-/

open Kraken (Layout WellFormedLayout label?_isSome_of_mem labels_append_left_subset
  labels_append_right_subset)

@[expose] public section

namespace VerifiedAsm

/-- What guarded runs need of a machine: which directives are calls, and the step case of
Kraken's `Eventually.mono_of_zeroSizePrefix` (see the module docstring). -/
class GuardedMachine (M : Machine) where
  /-- The directive is a call instruction (one that writes a return address and transfers
  control to a procedure). -/
  isCall : Kraken.Directive M.A.Instr M.A.Const → Bool
  /-- Only instructions are calls. -/
  isCall_instr : ∀ d, isCall d = true → ∃ i, d = .instr i
  /-- A step at an address of a label-closed `p` (whose labels `q` resolves the same), where
  `q`'s directives are `p`'s after zero-size ones, is a step of `q`. -/
  step_mono : ∀ {p q : M.Prog} [Layout p] [Layout q],
    p.toExecutable.labels ⊆ q.toExecutable.labels → M.Closed p →
    ∀ (st : Kraken.MachineState M.Data) (P : Kraken.MachineState M.Data → Prop),
      Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress st.pc)
        (p.toExecutable.directivesAtAddress st.pc) →
      M.step p.toExecutable st P → M.step q.toExecutable st P
  /-- A step at an address where every directive has size zero (labels, empty data) ends in
  the state it started from. -/
  step_inert : ∀ {p : M.Prog} [Layout p] (st : Kraken.MachineState M.Data)
    (P : Kraken.MachineState M.Data → Prop),
    Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress st.pc) [] →
    M.step p.toExecutable st P → P st

variable {M : Machine} [GuardedMachine M]

/-- The program has no call instruction. -/
def noCalls (M : Machine) [GuardedMachine M] (p : M.Prog) : Bool :=
  p.all fun d => !GuardedMachine.isCall (M := M) d

theorem noCalls_append (p q : M.Prog) :
    noCalls M (p ++ q) = (noCalls M p && noCalls M q) := by
  simp [noCalls, List.all_append]

/-- If a directive executed at `st` (in `e`) is a call, then `A` holds of `st`. Every directive
at `st.pc` counts, whatever its recorded size. `A` is about the state at the start of the step,
which is the state the call runs in only under `SizesAdvance e` (see the module docstring). -/
def CallGuard (M : Machine) [GuardedMachine M] (A : M.Data → Prop)
    (e : Kraken.Executable M.A.Instr M.A.Const) (st : Kraken.MachineState M.Data) : Prop :=
  ∀ c ∈ e.directivesAtAddress st.pc, GuardedMachine.isCall (M := M) c.directive = true →
    A st.data

/-- The sizes of `e` advance the address: every directive's size is below `2 ^ 64` (so the
next address, `addr + Int64.ofNat size`, is `size` bytes on) and every instruction's is
positive. Then the directives a step runs before the instruction at its address are zero-size
labels and data, which do not change the state. The hypothesis under which a guarded run's `A`
holds in the state each call runs in. -/
def SizesAdvance {Instr Const : Type} (e : Kraken.Executable Instr Const) : Prop :=
  ∀ a, ∀ c ∈ e.directivesAtAddress a,
    c.size < 2 ^ 64 ∧ ∀ i, c.directive = .instr i → 0 < c.size

theorem le_sum_of_mem_nat {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

/-- A directive's size is at most the program's. -/
theorem Layout.size_le_size {Instr Const : Type} (p : Kraken.Program Instr Const) [l : Layout p]
    (k : Fin p.length) : l.size k ≤ Kraken.Program.size p := by
  unfold Kraken.Program.size
  apply le_sum_of_mem_nat
  exact List.mem_iff_getElem.mpr ⟨k, by simp, by simp⟩

/-- Programs at a well-formed layout have sizes that advance the address. -/
theorem toExecutable_sizesAdvance {Instr Const : Type} (p : Kraken.Program Instr Const)
    [l : WellFormedLayout p] : SizesAdvance p.toExecutable := by
  intro a c hc
  obtain ⟨k, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
  refine ⟨Nat.lt_of_le_of_lt (Layout.size_le_size p k) l.no_overflow, fun i hi => ?_⟩
  simp only at hi ⊢
  simp only [Kraken.Layout.size, List.getElem?_eq_getElem k.isLt]
  have hi' : p[(k : Nat)] = .instr i := hi
  rw [hi']
  exact l.instrSize_pos k

/-- In a laid-out program, a zero-size directive is not a call (instructions have positive
size). -/
theorem isCall_eq_false_of_size_zero (p : M.Prog) [l : Layout p] {a : Int64}
    {c : Kraken.Sized (Kraken.Directive M.A.Instr M.A.Const)}
    (hc : c ∈ p.toExecutable.directivesAtAddress a) (hz : c.size = 0) :
    GuardedMachine.isCall (M := M) c.directive = false := by
  obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
  simp only [Kraken.Layout.size, List.getElem?_eq_getElem i.isLt] at hz ⊢
  cases h : GuardedMachine.isCall (M := M) p[i]
  · rfl
  · obtain ⟨x, hx⟩ := GuardedMachine.isCall_instr _ h
    have hx' : p[(i : Nat)] = .instr x := hx
    rw [hx'] at hz
    exact absurd hz (Nat.ne_of_gt (l.instrSize_pos i))

/-- A step of `e` from `st`, which must satisfy the call guard. -/
def gstep (M : Machine) [GuardedMachine M] (A : M.Data → Prop)
    (e : Kraken.Executable M.A.Instr M.A.Const) (st : Kraken.MachineState M.Data)
    (post : @Post (Kraken.MachineState M.Data)) : Prop :=
  CallGuard M A e st ∧ M.step e st post

theorem Eventually.mono_trans {State : Type} {T T' : State → @Post State → Prop}
    (hT : ∀ s P, T s P → T' s P) {post : @Post State} {init : State}
    (h : Eventually T post init) : Eventually T' post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hs _ ih => exact .step s mid_p (hT _ _ hs) ih

/-- A guarded run is a run. -/
theorem Eventually.of_gstep {A : M.Data → Prop} {e : Kraken.Executable M.A.Instr M.A.Const}
    {post : Kraken.MachineState M.Data → Prop} {init : Kraken.MachineState M.Data}
    (h : Eventually (gstep M A e) post init) : Eventually (M.step e) post init :=
  Eventually.mono_trans (fun _ _ h => h.2) h

/-- A run of a program without calls is guarded. -/
theorem GEventually.of_noCalls {p : M.Prog} [Layout p] (hn : noCalls M p = true)
    (A : M.Data → Prop) {post : Kraken.MachineState M.Data → Prop}
    {init : Kraken.MachineState M.Data}
    (h : Eventually (M.step p.toExecutable) post init) :
    Eventually (gstep M A p.toExecutable) post init := by
  refine Eventually.mono_trans (fun st P hs => ⟨fun c hc hcall => ?_, hs⟩) h
  obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
  have := List.all_eq_true.mp hn _ (List.getElem_mem i.isLt)
  simp_all

/-- No directive at an address outside `p` has positive size. -/
theorem zeroSizePrefix_nil_of_not_containsAddr {Instr Const : Type} {p : Kraken.Program Instr Const}
    [Layout p] {pc : Int64} (hpc : ¬ Kraken.Program.ContainsAddr p pc) :
    Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress pc) [] :=
  ⟨p.toExecutable.directivesAtAddress pc, by simp,
    fun c hc => Classical.byContradiction fun hz =>
      hpc (Kraken.Program.containsAddr_of_mem_directivesAtAddress p hc
        (Nat.pos_of_ne_zero hz))⟩

/-- The call guard of `p` at an address of `p` is that of `q`, when `q`'s directives there are
`p`'s after zero-size ones. -/
theorem CallGuard.of_zeroSizePrefix {p q : M.Prog} [Layout p] [Layout q] {A : M.Data → Prop}
    {st : Kraken.MachineState M.Data}
    (hz : Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress st.pc)
      (p.toExecutable.directivesAtAddress st.pc))
    (hg : CallGuard M A p.toExecutable st) : CallGuard M A q.toExecutable st := by
  intro c hc hcall
  have hc0 := hc
  obtain ⟨pre, hpre, hz⟩ := hz
  rw [hpre] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact absurd hcall (by rw [isCall_eq_false_of_size_zero q hc0 (hz c hc)]; decide)
  · exact hg c hc hcall

/-- Kraken's `Eventually.mono_of_zeroSizePrefix`, for guarded runs. -/
theorem GEventually.mono_of_zeroSizePrefix {p q : M.Prog} [Layout p] [Layout q]
    (hlabels : p.toExecutable.labels ⊆ q.toExecutable.labels) (hbound : M.Closed p)
    (hdirs : ∀ pc, Kraken.Program.ContainsAddr p pc →
      Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress pc)
        (p.toExecutable.directivesAtAddress pc))
    {A : M.Data → Prop} {post : Kraken.MachineState M.Data → Prop}
    {init : Kraken.MachineState M.Data}
    (h : Eventually (gstep M A p.toExecutable) post init) :
    Eventually (gstep M A q.toExecutable) post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    obtain ⟨hg, hstep⟩ := hstep
    by_cases hpc : Kraken.Program.ContainsAddr p s.pc
    · exact .step s mid_p ⟨CallGuard.of_zeroSizePrefix (hdirs s.pc hpc) hg,
        GuardedMachine.step_mono hlabels hbound s mid_p (hdirs s.pc hpc) hstep⟩ ih
    · exact ih s (GuardedMachine.step_inert s mid_p
        (zeroSizePrefix_nil_of_not_containsAddr hpc) hstep)

theorem GEventually.append_left (p₁ p₂ : M.Prog) [layout : WellFormedLayout (p₁ ++ p₂)]
    (hbound : M.Closed p₁) {A : M.Data → Prop}
    (post : Kraken.MachineState M.Data → Prop) (init : Kraken.MachineState M.Data)
    (h : letI := layout.take p₁
         Eventually (gstep M A p₁.toExecutable) post init) :
    Eventually (gstep M A (p₁ ++ p₂).toExecutable) post init :=
  letI := layout.take p₁
  GEventually.mono_of_zeroSizePrefix (labels_append_left_subset p₁ p₂) hbound
    (fun pc hpc => ⟨[], by rw [Kraken.Program.directivesAtAddress_append_left p₁ p₂ pc hpc]; rfl,
      by simp⟩) h

theorem GEventually.append_right (p₁ p₂ : M.Prog) [layout : WellFormedLayout (p₁ ++ p₂)]
    (hbound : M.Closed p₂) {A : M.Data → Prop}
    (post : Kraken.MachineState M.Data → Prop) (init : Kraken.MachineState M.Data)
    (h : letI := layout.drop p₁
         Eventually (gstep M A p₂.toExecutable) post init) :
    Eventually (gstep M A (p₁ ++ p₂).toExecutable) post init :=
  letI := layout.drop p₁
  GEventually.mono_of_zeroSizePrefix (labels_append_right_subset p₁ p₂) hbound
    (Kraken.Program.directivesAtAddress_append_right p₁ p₂) h

theorem GEventually.lift_left {p₁ p₂ : M.Prog} [l : WellFormedLayout (p₁ ++ p₂)]
    (hbound : M.Closed p₁) {A : M.Data → Prop} {Q : M.Data → Prop} {s : M.Data}
    (h : letI := l.take p₁
      Eventually (gstep M A p₁.toExecutable)
        (fun st => st.pc = p₁.toExecutable.addrOf p₁.length ∧ Q st.data)
        ⟨s, p₁.toExecutable.startAddr⟩) :
    Eventually (gstep M A (p₁ ++ p₂).toExecutable)
      (fun st => st.pc = (p₁ ++ p₂).toExecutable.addrOf p₁.length ∧ Q st.data)
      ⟨s, (p₁ ++ p₂).toExecutable.startAddr⟩ := by
  refine GEventually.append_left p₁ p₂ hbound _ _ (eventually_weaken _ _ _ _ ?_ h)
  rintro st ⟨hpc, hq⟩
  exact ⟨hpc.trans (Layout.addrOf_take p₁ p₂ (Nat.le_refl _)), hq⟩

theorem GEventually.lift_right {p₁ p₂ : M.Prog} [l : WellFormedLayout (p₁ ++ p₂)]
    (hbound : M.Closed p₂) {A : M.Data → Prop} {post : Kraken.MachineState M.Data → Prop}
    {s : M.Data}
    (h : letI := l.drop p₁
      Eventually (gstep M A p₂.toExecutable) post ⟨s, p₂.toExecutable.startAddr⟩) :
    Eventually (gstep M A (p₁ ++ p₂).toExecutable) post
      ⟨s, (p₁ ++ p₂).toExecutable.addrOf p₁.length⟩ := by
  have := GEventually.append_right p₁ p₂ hbound _ _ h
  have h0 := Layout.addrOf_drop p₁ p₂ (l := l.toLayout) 0
  rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at h0
  rw [← h0]
  exact this

/-- `FragmentSpec` with guarded runs: from every state satisfying `P`, every run reaches the
end of `p` in a state related by `Q`, and every call it executes on the way satisfies `A`. -/
def GSpec (M : Machine) [GuardedMachine M] (A : M.Data → Prop) (p : M.Prog)
    [layout : WellFormedLayout p] (P : M.Data → Prop) (Q : M.Data → M.Data → Prop) : Prop :=
  ∀ s, P s → Eventually (gstep M A p.toExecutable)
    (fun st => st.pc = p.toExecutable.addrOf p.length ∧ Q s st.data) ⟨s, layout.start⟩

theorem GSpec.toFragmentSpec {A : M.Data → Prop} {p : M.Prog} [WellFormedLayout p]
    {P : M.Data → Prop} {Q : M.Data → M.Data → Prop} (h : GSpec M A p P Q) :
    Kraken.FragmentSpec M.step p P Q := fun s hs => Eventually.of_gstep (h s hs)

/-- A specification of a call-free program is a guarded one. -/
theorem GSpec.of_noCalls {p : M.Prog} [WellFormedLayout p] (hn : noCalls M p = true)
    (A : M.Data → Prop) {P : M.Data → Prop} {Q : M.Data → M.Data → Prop}
    (h : Kraken.FragmentSpec M.step p P Q) : GSpec M A p P Q := fun s hs =>
  GEventually.of_noCalls hn A (h s hs)

theorem GSpec.weaken {A : M.Data → Prop} {p : M.Prog} {_ : WellFormedLayout p}
    {P P' : M.Data → Prop} {Q Q' : M.Data → M.Data → Prop}
    (h : GSpec M A p P Q) (hP : ∀ s, P' s → P s) (hQ : ∀ s s', P' s → Q s s' → Q' s s') :
    GSpec M A p P' Q' := fun s hs =>
  eventually_weaken _ _ _ _ (fun _ ⟨hpc, hq⟩ => ⟨hpc, hQ _ _ hs hq⟩) (h s (hP s hs))

/-- **Sequencing** guarded specifications (`FragmentSpec.seq`, for guarded runs). -/
theorem GSpec.seq {A : M.Data → Prop} {p₁ p₂ : M.Prog} [l : WellFormedLayout (p₁ ++ p₂)]
    (hc₁ : M.Closed p₁) (hc₂ : M.Closed p₂)
    {P : M.Data → Prop} {Q R : M.Data → M.Data → Prop}
    (h₁ : @GSpec M _ A p₁ (layoutLeft l) P Q)
    (h₂ : ∀ s, P s → @GSpec M _ A p₂ (layoutRight l) (Q s) (fun _ s'' => R s s'')) :
    GSpec M A (p₁ ++ p₂) P R := by
  intro s hP
  have hl := GEventually.lift_left (p₁ := p₁) (p₂ := p₂) (l := l) hc₁ (Q := Q s) (s := s)
    (h₁ s hP)
  refine eventually_trans _ _ _ _ hl ?_
  rintro ⟨s', pc⟩ ⟨hpc, hq⟩
  dsimp only at hpc hq
  subst hpc
  have hr := GEventually.lift_right (p₁ := p₁) (p₂ := p₂) (l := l) hc₂ (h₂ s hP s' hq)
  refine eventually_weaken _ _ _ _ ?_ hr
  rintro st ⟨hpc, hR⟩
  refine ⟨?_, hR⟩
  rw [hpc]
  exact (Layout.addrOf_drop p₁ p₂ (l := l.toLayout) p₂.length).trans
    (by rw [List.length_append])

/-- Sequencing into a part that does not fall through (`FragmentSpec.seq_exit`, for guarded
runs). -/
theorem GSpec.seq_exit {A : M.Data → Prop} {p₁ p₂ : M.Prog} [l : WellFormedLayout (p₁ ++ p₂)]
    (hc₁ : M.Closed p₁) (hc₂ : M.Closed p₂)
    {P : M.Data → Prop} {Q : M.Data → M.Data → Prop}
    {post : Kraken.MachineState M.Data → Prop}
    (h₁ : @GSpec M _ A p₁ (layoutLeft l) P Q) {s : M.Data} (hs : P s)
    (h₂ : ∀ s', Q s s' →
      Eventually (gstep M A (@Kraken.Program.toExecutable _ _ p₂ (layoutRight l).toLayout)) post
        ⟨s', (@Kraken.Program.toExecutable _ _ p₂ (layoutRight l).toLayout).startAddr⟩) :
    Eventually (gstep M A (p₁ ++ p₂).toExecutable) post
      ⟨s, (p₁ ++ p₂).toExecutable.startAddr⟩ := by
  have hl := GEventually.lift_left (p₁ := p₁) (p₂ := p₂) (l := l) hc₁ (Q := Q s) (s := s)
    (h₁ s hs)
  refine eventually_trans _ _ _ _ hl ?_
  rintro ⟨s', pc⟩ ⟨hpc, hq⟩
  dsimp only at hpc hq
  subst hpc
  exact GEventually.lift_right (p₁ := p₁) (p₂ := p₂) (l := l) hc₂ (h₂ s' hq)

/-! ## A program inside a larger one

`Sub p W i`: `p`, at its layout, is the part of `W` (at its layout) from index `i`. Runs of a
label-closed `p` are then runs of `W` (`GEventually.of_sub`). The layouts `layoutLeft` and
`layoutRight` induce on the parts of an append are such sub-programs (`Sub.left`,
`Sub.right`), and `Sub.trans` composes them, so every part of a nested append is a `Sub` of the
whole program at the layout the whole program induces on it. -/

section Sub

variable {Instr Const : Type}

/-- `p` (at its layout) is the part of `W` (at its layout) from index `i`. -/
structure Sub (p : Kraken.Program Instr Const) [Layout p] (W : Kraken.Program Instr Const)
    [Layout W] (i : Nat) : Prop where
  bound : i + p.length ≤ W.length
  get : ∀ k < p.length, W[i + k]? = p[k]?
  labels : p.toExecutable.labels ⊆ W.toExecutable.labels
  contains : ∀ pc, Kraken.Program.ContainsAddr p pc → Kraken.Program.ContainsAddr W pc
  dirs : ∀ pc, Kraken.Program.ContainsAddr p pc →
    Kraken.ZeroSizePrefix (W.toExecutable.directivesAtAddress pc)
      (p.toExecutable.directivesAtAddress pc)
  addr : ∀ k ≤ p.length, p.toExecutable.addrOf k = W.toExecutable.addrOf (i + k)

theorem Sub.refl (p : Kraken.Program Instr Const) [Layout p] : Sub p p 0 where
  bound := by omega
  get k _ := by rw [Nat.zero_add]
  labels _ _ h := h
  contains _ h := h
  dirs _ _ := ⟨[], rfl, by simp⟩
  addr k _ := by rw [Nat.zero_add]

private theorem sum_mapIdx_take (p₁ p₂ : Kraken.Program Instr Const) [l : Layout (p₁ ++ p₂)] :
    (p₁.mapIdx fun i _ => (l.take p₁).size i) = p₁.mapIdx fun i _ => l.size i :=
  List.ext_getElem? fun i => by
    by_cases hi : i < p₁.length
    · simp [List.getElem?_mapIdx, List.getElem?_eq_getElem hi, Kraken.Layout.size_take p₁ hi]
    · simp [List.getElem?_mapIdx, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

theorem Sub.left (p₁ p₂ : Kraken.Program Instr Const) [l : WellFormedLayout (p₁ ++ p₂)] :
    @Sub _ _ p₁ (layoutLeft l).toLayout (p₁ ++ p₂) l.toLayout 0 := by
  letI := (layoutLeft l).toLayout
  refine ⟨by simp, fun k hk => ?_, labels_append_left_subset p₁ p₂, fun pc ⟨off, hoff, hpc⟩ => ?_,
    fun pc hpc => ⟨[], by rw [Kraken.Program.directivesAtAddress_append_left p₁ p₂ pc hpc]; rfl,
      by simp⟩,
    fun k hk => by rw [Nat.zero_add]; exact Layout.addrOf_take p₁ p₂ hk⟩
  · rw [Nat.zero_add, List.getElem?_append_left hk]
  · refine ⟨off, ?_, hpc⟩
    have := Kraken.Program.size_append p₁ p₂ (layout := l.toLayout)
    omega

theorem Sub.right (p₁ p₂ : Kraken.Program Instr Const) [l : WellFormedLayout (p₁ ++ p₂)] :
    @Sub _ _ p₂ (layoutRight l).toLayout (p₁ ++ p₂) l.toLayout p₁.length := by
  letI := (layoutRight l).toLayout
  refine ⟨by simp, fun k hk => ?_, labels_append_right_subset p₁ p₂, fun pc ⟨off, hoff, hpc⟩ => ?_,
    Kraken.Program.directivesAtAddress_append_right p₁ p₂,
    fun k _ => Layout.addrOf_drop p₁ p₂ k⟩
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  · have hsz := Kraken.Program.size_append p₁ p₂ (layout := l.toLayout)
    have h1 : (Kraken.Program.size p₁ (layout := l.toLayout.take p₁)) =
        (p₁.mapIdx fun i _ => l.size i).sum := by
      simp only [Kraken.Program.size, sum_mapIdx_take]
    refine ⟨(p₁.mapIdx fun i _ => l.size i).sum + off, by omega, ?_⟩
    rw [hpc]
    change l.start + Int64.ofNat _ + Int64.ofNat off = _
    rw [Int64.add_assoc, ← Int64.ofNat_add]

theorem Sub.trans {p q W : Kraken.Program Instr Const} {_ : Layout p} {_ : Layout q}
    {_ : Layout W} {i j : Nat} (h₁ : Sub p q i) (h₂ : Sub q W j) : Sub p W (j + i) where
  bound := by have := h₁.bound; have := h₂.bound; omega
  get k hk := by
    rw [Nat.add_assoc, h₂.get _ (by have := h₁.bound; omega), h₁.get k hk]
  labels l a h := h₂.labels l a (h₁.labels l a h)
  contains pc h := h₂.contains pc (h₁.contains pc h)
  dirs pc h := by
    obtain ⟨pre₁, h1, hz1⟩ := h₂.dirs pc (h₁.contains pc h)
    obtain ⟨pre₂, h2, hz2⟩ := h₁.dirs pc h
    refine ⟨pre₁ ++ pre₂, by rw [h1, h2, List.append_assoc], fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact hz1 c hc
    · exact hz2 c hc
  addr k hk := by
    rw [h₁.addr k hk, h₂.addr _ (by have := h₁.bound; omega), Nat.add_assoc]

theorem Sub.congr {p W : Kraken.Program Instr Const} {_ : Layout p} {_ : Layout W} {i j : Nat}
    (h : Sub p W i) (e : i = j) : Sub p W j := e ▸ h

end Sub

/-- A guarded run of a label-closed `p` is a guarded run of a program it is part of. -/
theorem GEventually.of_sub {p W : M.Prog} {_ : Layout p} {_ : Layout W} {i : Nat}
    (hsub : Sub p W i) (hcl : M.Closed p) {A : M.Data → Prop}
    {post : Kraken.MachineState M.Data → Prop} {init : Kraken.MachineState M.Data}
    (h : Eventually (gstep M A p.toExecutable) post init) :
    Eventually (gstep M A W.toExecutable) post init :=
  GEventually.mono_of_zeroSizePrefix hsub.labels hcl hsub.dirs h

/-! ## Runs between addresses of a whole program -/

/-- `GRun M A e a b P Q`: from address `a` of `e`, in every state satisfying `P`, every run
reaches address `b` in a state related by `Q`, and every call it executes on the way satisfies
`A`. Unlike `GSpec`, the code between `a` and `b` need not be label-closed, and the run may
leave it (to call a procedure elsewhere in `e`, say). -/
def GRun (M : Machine) [GuardedMachine M] (A : M.Data → Prop)
    (e : Kraken.Executable M.A.Instr M.A.Const) (a b : Int64) (P : M.Data → Prop)
    (Q : M.Data → M.Data → Prop) : Prop :=
  ∀ s, P s → Eventually (gstep M A e) (fun st => st.pc = b ∧ Q s st.data) ⟨s, a⟩

theorem GRun.trans {A : M.Data → Prop} {e : Kraken.Executable M.A.Instr M.A.Const}
    {a b c : Int64} {P : M.Data → Prop} {Q R : M.Data → M.Data → Prop}
    (h₁ : GRun M A e a b P Q) (h₂ : ∀ s, P s → GRun M A e b c (Q s) (fun _ s'' => R s s'')) :
    GRun M A e a c P R := by
  intro s hs
  refine eventually_trans _ _ _ _ (h₁ s hs) ?_
  rintro ⟨s', pc⟩ ⟨hpc, hq⟩
  dsimp only at hpc hq
  subst hpc
  exact h₂ s hs s' hq

theorem GRun.weaken {A : M.Data → Prop} {e : Kraken.Executable M.A.Instr M.A.Const}
    {a b : Int64} {P P' : M.Data → Prop} {Q Q' : M.Data → M.Data → Prop}
    (h : GRun M A e a b P Q) (hP : ∀ s, P' s → P s) (hQ : ∀ s s', P' s → Q s s' → Q' s s') :
    GRun M A e a b P' Q' := fun s hs =>
  eventually_weaken _ _ _ _ (fun _ ⟨hpc, hq⟩ => ⟨hpc, hQ _ _ hs hq⟩) (h s (hP s hs))

theorem GRun.refl (A : M.Data → Prop) (e : Kraken.Executable M.A.Instr M.A.Const) (a : Int64)
    (P : M.Data → Prop) (F : M.Data → Prop) (h : ∀ s, P s → F s) :
    GRun M A e a a P (fun _ s => F s) :=
  fun s hs => .done _ ⟨rfl, h s hs⟩

/-- A guarded specification of a label-closed part `p` of `W`, at the layout `W` induces on
it, is a guarded run of `W` between the part's addresses. -/
theorem GRun.of_gspec {p W : M.Prog} {lp : WellFormedLayout p} {_ : Layout W} {i : Nat}
    (hsub : Sub p W i) (hcl : M.Closed p) {A : M.Data → Prop} {P : M.Data → Prop}
    {Q : M.Data → M.Data → Prop} (h : GSpec M A p P Q) :
    GRun M A W.toExecutable (W.toExecutable.addrOf i) (W.toExecutable.addrOf (i + p.length))
      P Q := by
  intro s hs
  have h0 := hsub.addr 0 (Nat.zero_le _)
  rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at h0
  rw [← h0, ← hsub.addr _ (Nat.le_refl _)]
  exact GEventually.of_sub hsub hcl (h s hs)

/-- A specification of a label-closed, call-free part `p` of `W` (at the layout `W` induces on
it) is a guarded run of `W` between the part's addresses. -/
theorem GRun.of_fragmentSpec {p W : M.Prog} {lp : WellFormedLayout p} {_ : Layout W}
    {i : Nat} (hsub : Sub p W i) (hcl : M.Closed p) (hn : noCalls M p = true)
    (A : M.Data → Prop) {P : M.Data → Prop} {Q : M.Data → M.Data → Prop}
    (h : Kraken.FragmentSpec M.step p P Q) :
    GRun M A W.toExecutable (W.toExecutable.addrOf i) (W.toExecutable.addrOf (i + p.length))
      P Q :=
  GRun.of_gspec hsub hcl (GSpec.of_noCalls hn A h)

/-! ## Runs that stop at the first event

A callee's contract must describe the state right after it returns, not a later visit to the
return address (after the caller's code has run and jumped back, say). `gstepUntil M A e stop`
is `gstep M A e` restricted to states where `stop` does not hold, so in
`Eventually (gstepUntil M A e stop) post init` no step is taken from a `stop` state: when `post`
implies `stop`, `post` holds at the *first* `stop` state of every run. For a callee, `stop` is
"back at the return address, with the stack pointer where the call left it" (`Returned`), which
a nested activation running the same code, at a lower stack pointer, does not satisfy. Neither
does a jump to the return address with another stack pointer, so the first `Returned` state
need not be the first transfer back to the caller. -/

/-- A guarded step from a state where `stop` does not hold. -/
def gstepUntil (M : Machine) [GuardedMachine M] (A : M.Data → Prop)
    (e : Kraken.Executable M.A.Instr M.A.Const) (stop : Kraken.MachineState M.Data → Prop)
    (st : Kraken.MachineState M.Data) (post : @Post (Kraken.MachineState M.Data)) : Prop :=
  ¬ stop st ∧ gstep M A e st post

theorem Eventually.of_gstepUntil {A : M.Data → Prop} {e : Kraken.Executable M.A.Instr M.A.Const}
    {stop : Kraken.MachineState M.Data → Prop} {post : Kraken.MachineState M.Data → Prop}
    {init : Kraken.MachineState M.Data}
    (h : Eventually (gstepUntil M A e stop) post init) : Eventually (gstep M A e) post init :=
  Eventually.mono_trans (fun _ _ h => h.2) h

/-- A guarded run of a label-closed part `p` of `W` is a run of `W` until `stop`, if `stop`
cannot hold at an address of `p`. -/
theorem GEventually.until_of_sub {p W : M.Prog} {_ : Layout p} {_ : Layout W} {i : Nat}
    (hsub : Sub p W i) (hcl : M.Closed p) {A : M.Data → Prop}
    {stop : Kraken.MachineState M.Data → Prop}
    (hstop : ∀ st : Kraken.MachineState M.Data, Kraken.Program.ContainsAddr p st.pc → ¬ stop st)
    {post : Kraken.MachineState M.Data → Prop} {init : Kraken.MachineState M.Data}
    (h : Eventually (gstep M A p.toExecutable) post init) :
    Eventually (gstepUntil M A W.toExecutable stop) post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    obtain ⟨hg, hstep⟩ := hstep
    by_cases hpc : Kraken.Program.ContainsAddr p s.pc
    · exact .step s mid_p ⟨hstop s hpc, CallGuard.of_zeroSizePrefix (hsub.dirs s.pc hpc) hg,
        GuardedMachine.step_mono hsub.labels hcl s mid_p (hsub.dirs s.pc hpc) hstep⟩ ih
    · exact ih s (GuardedMachine.step_inert s mid_p
        (zeroSizePrefix_nil_of_not_containsAddr hpc) hstep)

/-! ## Invariants of runs -/

/-- Every state of every run (of `T`, ending in `post`) satisfies `I`, the last included. -/
def Always {State : Type} (I : State → Prop) (T : State → @Post State → Prop)
    (post : State → Prop) (init : State) : Prop :=
  Eventually (fun st P => I st ∧ T st P) (fun st => I st ∧ post st) init

/-- `Always`, monotone in the invariant, the step and the postcondition. -/
theorem Always.mono {State : Type} {I I' : State → Prop} {T T' : State → @Post State → Prop}
    {post post' : State → Prop} {init : State} (hI : ∀ s, I s → I' s)
    (hT : ∀ s P, I s → T s P → T' s P) (hpost : ∀ s, I s → post s → post' s)
    (h : Always I T post init) : Always I' T' post' init :=
  eventually_weaken _ _ _ _ (fun s ⟨hi, hp⟩ => ⟨hI s hi, hpost s hi hp⟩)
    (Eventually.mono_trans (fun s P ⟨hi, ht⟩ => ⟨hI s hi, hT s P hi ht⟩) h)

/-- `Always` runs compose. -/
theorem Always.trans {State : Type} {I : State → Prop} {T : State → @Post State → Prop}
    {mid post : State → Prop} {init : State} (h : Always I T mid init)
    (h' : ∀ s, I s → mid s → Always I T post s) : Always I T post init :=
  eventually_trans _ _ _ _ h fun s ⟨hi, hm⟩ => h' s hi hm

/-- The invariant holds at the run's first state. -/
theorem Always.init {State : Type} {I : State → Prop} {T : State → @Post State → Prop}
    {post : State → Prop} {init : State} (h : Always I T post init) : I init := by
  cases h with
  | done _ h => exact h.1
  | step _ _ h _ => exact h.1

end VerifiedAsm
