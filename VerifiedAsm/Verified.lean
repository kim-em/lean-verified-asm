/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.OmniSemantics
public import VerifiedAsm.Fragment
public import VerifiedAsm.Layout

/-!
# Verified fragments, over a machine

Every building block returns a `Verified M G` fragment, over a `Machine M` (an architecture's
semantics and its clobber sets):

* `prog`: the Kraken directives (instructions and labels; local data if any), and `cfi`, the CFI
  directives to emit between them (`(k, c)`: `c` goes just before directive `k`, or at the end
  when `k = prog.length`);
* `clobbers`: the parts of the machine state it may change (`M.Clob`). Everything else outside
  memory and the program counter is unchanged: this is part of the contract (`M.Agree`);
* the contract: a precondition and a two-state postcondition, and `spec`, a proof of Kraken's
  `FragmentSpec` for them under the machine's `step`, under *every* well-formed layout of
  `prog`. The assertions take the layout as an argument, so they may mention resolved label
  addresses. `G` is a type of ghost values (typically the procedure's entry state, the frame `R`
  of the rest of memory, the return address) that the assertions share; the contract holds for
  every `g : G`. `pre` and `post` are arbitrary predicates: the type adds nothing about memory
  (`M.Agree` leaves it out). By convention, a block that reads memory states what it needs as a
  separation-logic conjunct of its precondition (a constant pool's bytes or a jump table: the
  memory image), with the rest of memory as a ghost frame `R`; the block's author states these
  assumptions, and the framework neither supplies nor checks them.

Design choices:

* **Unlinked.** `FragmentSpec` runs `p.toExecutable`, whose symbol resolver resolves nothing,
  and neither instance's `step` installs another: a `.sym` operand (a symbol the linker
  resolves) gets no guarantee about the value a real linker supplies. `Linked`
  (`VerifiedAsm.Linked`) is the resolver-aware contract.
* **Fall-through contracts.** `FragmentSpec` runs the fragment from its first directive until
  the program counter reaches its end. Fragments that leave by a return or a jump are specified
  separately (`FragmentSpec.seq_exit` runs into one).
* **Label-closed.** Running a part inside a larger program (the machine's `lift_left` and
  `lift_right`) needs the part's used labels to be its own (`closed`); see gap 4 in
  `docs/KRAKEN.md`. These are the labels the program's *layout* resolves (`M.usedLabels`).
  Symbols the linker supplies through a resolver (Kraken's `.sym` constants, an
  `@GOTPCREL` reference) are not among them, so `closed` says nothing about independence from
  the symbol resolver: that is a separate premise (`ResolverFree`, in `VerifiedAsm.Linked`).
* **Clobbers are explicit and checked.** `M.Agree c s s'` says that the state outside memory,
  the program counter and what `c` names is as before. Memory is *not* covered by clobbers:
  by convention, memory effects are described by the separation-logic assertions the block's
  author writes, whose frame (`R`) is a ghost.
* **Sequencing** (`Verified.seq`) asks that the first fragment's postcondition (with its
  clobber agreement) establish the second's precondition. `Verified.seqFrame` is the version
  for a precondition that also needs facts about state the first fragment does not touch: such
  a fact `F` must read only a footprint `d` (`M.ReadsOnly d F`) disjoint from the first
  fragment's clobbers (`M.disjoint d a.clobbers`), and is then carried across by `M.frame`.
* **Layouts.** A sequence is laid out as a whole; its parts see the induced layouts
  (`layoutLeft`/`layoutRight`, Kraken's `WellFormedLayout.take`/`drop`), so a part's contract
  is used at the layout the whole program gives it.

`FragmentSpec.seq` is the underlying composition lemma for Kraken's `FragmentSpec`. The
instances are `X86Asm.machine` (`X86Asm.Verified`) and `AArch64Asm.machine`
(`AArch64Asm.Clobbers`).
-/

open Kraken (WellFormedLayout)

@[expose] public section

namespace VerifiedAsm

/-- An architecture's semantics, as the fragment framework sees it: the architecture, its
machine state (`Data`, everything but the program counter) and Kraken step relation, the labels
a directive uses, and a type of clobber sets with their laws. The two **lift laws** run a
label-closed part of `p₁ ++ p₂` inside the whole program, at the layout the whole induces on
it (Kraken's `Eventually.append_left`/`append_right`). -/
structure Machine where
  /-- The architecture: its instruction and constant types. -/
  A : Arch
  /-- The machine state other than the program counter. -/
  Data : Type
  /-- Kraken's one-step relation of an executable. -/
  step : Kraken.Executable A.Instr A.Const → Kraken.MachineState Data →
    @Post (Kraken.MachineState Data) → Prop
  /-- The labels a directive refers to that the program's layout resolves (Kraken's
  `Directive.usedLabels`). Symbols resolved through a `SymbolResolver` (`.sym` constants) are
  not included: closure under these labels is not resolver independence. -/
  usedLabels : Kraken.Directive A.Instr A.Const → List Kraken.Label
  /-- Clobber sets: the parts of `Data`, other than memory, a fragment may change. -/
  Clob : Type
  /-- The union of two clobber sets (what a sequence may change): the clobber type's `Union`
  instance itself, not a separate operation. Appending two fragments over `M.Clob` and
  sequencing them as verified fragments use the same `∪` (`Verified.seq_toFragment`); another
  union for the same type would be a second instance, a diamond. It must be the clobber type's
  registered instance (`inferInstance`, as both `X86Asm.machine` and `AArch64Asm.machine` set
  it): a machine given another lawful union explicitly would still prove its contracts, but
  `++` on its plain fragments, which carry no proof, would combine their clobbers by the
  registered instance instead. -/
  [instUnion : Union Clob]
  /-- `Agree c s s'`: `s'` is `s` except, perhaps, in memory and in what `c` names. -/
  Agree : Clob → Data → Data → Prop
  /-- `Sub a b`: `a` names no more than `b`. -/
  Sub : Clob → Clob → Prop
  /-- `disjoint d c`: nothing is named by both. Decidable, for concrete clobber sets. -/
  disjoint : Clob → Clob → Bool
  /-- `ReadsOnly d F`: `F` reads only what `d` names, and state that `Agree` keeps for every
  clobber set (on x86-64 the segment bases, on AArch64 `pauth` and `tpidrEL0`); it is not
  about memory. So `ReadsOnly {} F` may depend on that invariant state. -/
  ReadsOnly : Clob → (Data → Prop) → Prop
  agree_refl : ∀ (c : Clob) (s : Data), Agree c s s
  agree_trans : ∀ {a b : Clob} {s s' s'' : Data}, Agree a s s' → Agree b s' s'' →
    Agree (a ∪ b) s s''
  agree_mono : ∀ {a b : Clob}, Sub a b → ∀ {s s' : Data}, Agree a s s' → Agree b s s'
  /-- **The frame rule.** A fact reading only state disjoint from a fragment's clobbers
  survives the fragment. -/
  frame : ∀ {c d : Clob} {F : Data → Prop}, disjoint d c = true → ReadsOnly d F →
    ∀ {s s' : Data}, Agree c s s' → F s → F s'
  /-- A run of a label-closed `p₁` (at the induced layout) is a run of `p₁ ++ p₂`. -/
  lift_left : ∀ (p₁ p₂ : Kraken.Program A.Instr A.Const) [layout : WellFormedLayout (p₁ ++ p₂)],
    p₁.flatMap usedLabels ⊆ Kraken.Program.labels p₁ →
    ∀ (post : Kraken.MachineState Data → Prop) (init : Kraken.MachineState Data),
      (letI := layout.take p₁
       Eventually (step p₁.toExecutable) post init) →
      Eventually (step (p₁ ++ p₂).toExecutable) post init
  /-- A run of a label-closed `p₂` (at the induced layout) is a run of `p₁ ++ p₂`. -/
  lift_right : ∀ (p₁ p₂ : Kraken.Program A.Instr A.Const) [layout : WellFormedLayout (p₁ ++ p₂)],
    p₂.flatMap usedLabels ⊆ Kraken.Program.labels p₂ →
    ∀ (post : Kraken.MachineState Data → Prop) (init : Kraken.MachineState Data),
      (letI := layout.drop p₁
       Eventually (step p₂.toExecutable) post init) →
      Eventually (step (p₁ ++ p₂).toExecutable) post init

namespace Machine

variable (M : Machine)

attribute [instance] Machine.instUnion

/-- The program type of the machine's architecture. -/
abbrev Prog := Kraken.Program M.A.Instr M.A.Const

/-- `p`'s used labels (those its layout resolves, `M.usedLabels`) are its own: what lifting a
run of `p` into a larger program needs. Not resolver independence: `p` may still refer to
symbols the linker resolves. -/
abbrev Closed (p : M.Prog) : Prop := p.flatMap M.usedLabels ⊆ Kraken.Program.labels p

theorem agree_union {M : Machine} {a b : M.Clob} {s s' s'' : M.Data} (h₁ : M.Agree a s s')
    (h₂ : M.Agree b s' s'') : M.Agree (a ∪ b) s s'' :=
  M.agree_trans h₁ h₂

theorem closed_append {M : Machine} {p₁ p₂ : M.Prog} (h₁ : M.Closed p₁) (h₂ : M.Closed p₂) :
    M.Closed (p₁ ++ p₂) := by
  intro x hx
  simp only [List.flatMap_append, List.mem_append, Kraken.Program.labels,
    List.filterMap_append] at hx ⊢
  rcases hx with hx | hx
  · exact .inl (h₁ hx)
  · exact .inr (h₂ hx)

end Machine

/-! ## Sequencing `FragmentSpec`s -/

/-- The layout a layout of `p₁ ++ p₂` induces on `p₁`. -/
abbrev layoutLeft {Instr Const : Type} {p₁ p₂ : Kraken.Program Instr Const}
    (l : WellFormedLayout (p₁ ++ p₂)) : WellFormedLayout p₁ :=
  WellFormedLayout.take (p₂ := p₂) (l := l) p₁

/-- The layout a layout of `p₁ ++ p₂` induces on `p₂`. -/
abbrev layoutRight {Instr Const : Type} {p₁ p₂ : Kraken.Program Instr Const}
    (l : WellFormedLayout (p₁ ++ p₂)) : WellFormedLayout p₂ :=
  WellFormedLayout.drop (p₂ := p₂) (l := l) p₁

namespace Machine

variable (M : Machine)

/-- A run of `p₁` from its start to its end is a run of `p₁ ++ p₂` from its start to the start
of `p₂`. -/
theorem run_left {p₁ p₂ : M.Prog} [l : WellFormedLayout (p₁ ++ p₂)] (hc : M.Closed p₁)
    {Q : M.Data → Prop} {s : M.Data}
    (h : letI := l.take p₁
      Eventually (M.step p₁.toExecutable)
        (fun st => st.pc = p₁.toExecutable.addrOf p₁.length ∧ Q st.data)
        ⟨s, p₁.toExecutable.startAddr⟩) :
    Eventually (M.step (p₁ ++ p₂).toExecutable)
      (fun st => st.pc = (p₁ ++ p₂).toExecutable.addrOf p₁.length ∧ Q st.data)
      ⟨s, (p₁ ++ p₂).toExecutable.startAddr⟩ := by
  refine M.lift_left p₁ p₂ hc _ _ (eventually_weaken _ _ _ _ ?_ h)
  rintro st ⟨hpc, hq⟩
  exact ⟨hpc.trans (Layout.addrOf_take p₁ p₂ (Nat.le_refl _)), hq⟩

/-- A run of `p₂` from its start is a run of `p₁ ++ p₂` from the start of `p₂`. -/
theorem run_right {p₁ p₂ : M.Prog} [l : WellFormedLayout (p₁ ++ p₂)] (hc : M.Closed p₂)
    {post : Kraken.MachineState M.Data → Prop} {s : M.Data}
    (h : letI := l.drop p₁
      Eventually (M.step p₂.toExecutable) post ⟨s, p₂.toExecutable.startAddr⟩) :
    Eventually (M.step (p₁ ++ p₂).toExecutable) post
      ⟨s, (p₁ ++ p₂).toExecutable.addrOf p₁.length⟩ := by
  have := M.lift_right p₁ p₂ hc _ _ h
  have h0 := Layout.addrOf_drop p₁ p₂ (l := l.toLayout) 0
  rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at h0
  rw [← h0]
  exact this

end Machine

namespace FragmentSpec

variable (M : Machine)

/-- **Sequencing.** If `p₁` takes `P` to `Q`, and from every state `Q s` relates to (for an
initial `s` with `P s`) `p₂` reaches `R s`, then `p₁ ++ p₂` takes `P` to `R`. Each part is run at
the layout the whole induces on it, and both must be label-closed. -/
theorem seq {p₁ p₂ : M.Prog} [l : WellFormedLayout (p₁ ++ p₂)]
    (hc₁ : M.Closed p₁) (hc₂ : M.Closed p₂)
    {P : M.Data → Prop} {Q R : M.Data → M.Data → Prop}
    (h₁ : @Kraken.FragmentSpec _ _ _ M.step p₁ (layoutLeft l) P Q)
    (h₂ : ∀ s, P s → @Kraken.FragmentSpec _ _ _ M.step p₂ (layoutRight l) (Q s)
      (fun _ s'' => R s s'')) :
    Kraken.FragmentSpec M.step (p₁ ++ p₂) P R := by
  intro s hP
  have hl := M.run_left (p₁ := p₁) (p₂ := p₂) (l := l) hc₁ (Q := Q s) (s := s) (h₁ s hP)
  refine eventually_trans _ _ _ _ hl ?_
  rintro ⟨s', pc⟩ ⟨hpc, hq⟩
  dsimp only at hpc hq
  subst hpc
  have hr := M.run_right (p₁ := p₁) (p₂ := p₂) (l := l) hc₂ (h₂ s hP s' hq)
  refine eventually_weaken _ _ _ _ ?_ hr
  rintro st ⟨hpc, hR⟩
  refine ⟨?_, hR⟩
  rw [hpc]
  exact (Layout.addrOf_drop p₁ p₂ (l := l.toLayout) p₂.length).trans
    (by rw [List.length_append])

/-- Sequencing into a part that does not fall through (it returns or jumps away): a run of
`p₁` to its end followed by any run of `p₂` from its start. -/
theorem seq_exit {p₁ p₂ : M.Prog} [l : WellFormedLayout (p₁ ++ p₂)]
    (hc₁ : M.Closed p₁) (hc₂ : M.Closed p₂)
    {P : M.Data → Prop} {Q : M.Data → M.Data → Prop}
    {post : Kraken.MachineState M.Data → Prop}
    (h₁ : @Kraken.FragmentSpec _ _ _ M.step p₁ (layoutLeft l) P Q) {s : M.Data} (hs : P s)
    (h₂ : ∀ s', Q s s' →
      Eventually (M.step (@Kraken.Program.toExecutable _ _ p₂ (layoutRight l).toLayout)) post
        ⟨s', (@Kraken.Program.toExecutable _ _ p₂ (layoutRight l).toLayout).startAddr⟩) :
    Eventually (M.step (p₁ ++ p₂).toExecutable) post ⟨s, (p₁ ++ p₂).toExecutable.startAddr⟩ := by
  have hl := M.run_left (p₁ := p₁) (p₂ := p₂) (l := l) hc₁ (Q := Q s) (s := s) (h₁ s hs)
  refine eventually_trans _ _ _ _ hl ?_
  rintro ⟨s', pc⟩ ⟨hpc, hq⟩
  dsimp only at hpc hq
  subst hpc
  exact M.run_right (p₁ := p₁) (p₂ := p₂) (l := l) hc₂ (h₂ s' hq)

/-- Transport a specification along an equation of programs. -/
theorem of_eq {p q : M.Prog} (h : p = q) {P : M.Data → Prop} {Q : M.Data → M.Data → Prop}
    (hq : ∀ [WellFormedLayout q], Kraken.FragmentSpec M.step q P Q) :
    ∀ [WellFormedLayout p], Kraken.FragmentSpec M.step p P Q := by
  subst h; exact hq

/-- The empty program does nothing. -/
theorem nil [l : WellFormedLayout ([] : M.Prog)] (P : M.Data → Prop) :
    Kraken.FragmentSpec M.step ([] : M.Prog) P (fun s s' => s' = s) := fun _ _ =>
  .done _ ⟨(Kraken.Executable.addrOf_zero (e := ([] : M.Prog).toExecutable)).symm, rfl⟩

theorem weaken {p : M.Prog} {_ : WellFormedLayout p}
    {P P' : M.Data → Prop} {Q Q' : M.Data → M.Data → Prop}
    (h : Kraken.FragmentSpec M.step p P Q) (hP : ∀ s, P' s → P s)
    (hQ : ∀ s s', P' s → Q s s' → Q' s s') :
    Kraken.FragmentSpec M.step p P' Q' := fun s hs =>
  eventually_weaken _ _ _ _ (fun _ ⟨hpc, hq⟩ => ⟨hpc, hQ _ _ hs hq⟩) (h s (hP s hs))

end FragmentSpec

/-! ## Verified fragments -/

/-- A fragment with a proved contract (see the module docstring). -/
structure Verified (M : Machine) (G : Type) extends Fragment M.A M.Clob where
  pre : WellFormedLayout prog → G → M.Data → Prop
  post : WellFormedLayout prog → G → M.Data → M.Data → Prop
  closed : prog.flatMap M.usedLabels ⊆ Kraken.Program.labels prog
  spec : ∀ (l : WellFormedLayout prog) (g : G),
    @Kraken.FragmentSpec _ _ _ M.step prog l (pre l g)
      (fun s s' => post l g s s' ∧ M.Agree clobbers s s')

namespace Verified

variable {M : Machine} {G G' : Type}

/-- The second fragment's precondition follows from the first's postcondition (at the layouts
a layout of the sequence induces). -/
def Chains (a b : Verified M G) : Prop :=
  ∀ (l : WellFormedLayout (a.prog ++ b.prog)) (g : G) (s s' : M.Data),
    a.pre (layoutLeft l) g s → a.post (layoutLeft l) g s s' → M.Agree a.clobbers s s' →
      b.pre (layoutRight l) g s'

/-- **Sequential composition.** -/
def seq (a b : Verified M G) (h : a.Chains b) : Verified M G where
  prog := a.prog ++ b.prog
  cfi := (a.toFragment ++ b.toFragment).cfi
  cfi_le := (a.toFragment ++ b.toFragment).cfi_le
  tlsdescCalls := (a.toFragment ++ b.toFragment).tlsdescCalls
  tlsdescCalls_lt := (a.toFragment ++ b.toFragment).tlsdescCalls_lt
  clobbers := a.clobbers ∪ b.clobbers
  pre l g s := a.pre (layoutLeft l) g s
  post l g s s'' := ∃ s', a.post (layoutLeft l) g s s' ∧ M.Agree a.clobbers s s' ∧
    b.post (layoutRight l) g s' s''
  closed := Machine.closed_append a.closed b.closed
  spec l g := by
    letI := l
    refine FragmentSpec.seq M (p₁ := a.prog) (p₂ := b.prog) a.closed b.closed
      (a.spec (layoutLeft l) g) fun s hs => ?_
    refine @FragmentSpec.weaken M _ (layoutRight l) _
      (fun s' => a.post (layoutLeft l) g s s' ∧ M.Agree a.clobbers s s') _ _
      (b.spec (layoutRight l) g)
      (fun s' ⟨hp, ha⟩ => h l g s s' hs hp ha) ?_
    rintro s' s'' ⟨hp, ha⟩ ⟨hq, hb⟩
    exact ⟨⟨s', hp, ha, hq⟩, M.agree_trans ha hb⟩

/-- `seq` when `b`'s precondition needs, besides `a`'s postcondition, a fact `F` that holds
before `a` and reads only state (`d`) that `a` does not clobber. -/
def seqFrame (a b : Verified M G) (d : M.Clob) (F : G → M.Data → Prop)
    (hd : M.disjoint d a.clobbers = true) (hF : ∀ g, M.ReadsOnly d (F g))
    (hpre : ∀ l g s, a.pre l g s → F g s)
    (h : ∀ (l : WellFormedLayout (a.prog ++ b.prog)) g s s',
      a.pre (layoutLeft l) g s → a.post (layoutLeft l) g s s' → F g s' →
        b.pre (layoutRight l) g s') : Verified M G :=
  seq a b fun l g s s' hs hp ha => h l g s s' hs hp (M.frame hd (hF g) ha (hpre _ g s hs))

/-- Strengthen the precondition, weaken the postcondition, enlarge the clobbers. -/
def weaken (a : Verified M G) (pre : WellFormedLayout a.prog → G → M.Data → Prop)
    (post : WellFormedLayout a.prog → G → M.Data → M.Data → Prop) (c : M.Clob)
    (hpre : ∀ l g s, pre l g s → a.pre l g s)
    (hpost : ∀ l g s s', pre l g s → a.post l g s s' → post l g s s') (hc : M.Sub a.clobbers c) :
    Verified M G where
  prog := a.prog
  cfi := a.cfi
  cfi_le := a.cfi_le
  tlsdescCalls := a.tlsdescCalls
  tlsdescCalls_lt := a.tlsdescCalls_lt
  clobbers := c
  pre := pre
  post := post
  closed := a.closed
  spec l g := FragmentSpec.weaken M (a.spec l g) (hpre l g)
    fun s s' hs ⟨hp, ha⟩ => ⟨hpost l g s s' hs hp, M.agree_mono hc ha⟩

/-- Sequencing verified fragments is appending their fragments: both take the union of the
clobbers by the machine's `Union` instance. -/
theorem seq_toFragment (a b : Verified M G) (h : a.Chains b) :
    (a.seq b h).toFragment = a.toFragment ++ b.toFragment := rfl

/-- Change the ghost type along `f`. -/
def comap (a : Verified M G) (f : G' → G) : Verified M G' where
  toFragment := a.toFragment
  pre l g := a.pre l (f g)
  post l g := a.post l (f g)
  closed := a.closed
  spec l g := a.spec l (f g)

end Verified

end VerifiedAsm
