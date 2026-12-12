/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import Kraken.X64.OmniSemantics
public import LeanX86Asm.Feasibility.Seq
public import LeanX86Asm.Verified

/-!
# Guarded runs: a condition at every executed `call`

Kraken's `Eventually (step1 e) post init` says every run from `init` reaches `post`; it says
nothing about the states on the way. A *guarded run* `Eventually (gstep A e) post init` is the
same, except that every step it takes from a state whose instruction is a `call` also requires
`A` of that state (`CallGuard`). So a guarded run proves `A` (for frames: `%rsp ≡ 0 mod 16`)
at every call that executes before `post`.

* `GEventually.of_noCalls`: a plain run of a program without `call` instructions is guarded,
  for any `A` (the condition is vacuous).
* `GEventually.mono_of_zeroSizePrefix`, `append_left`/`append_right`, `lift_left`/`lift_right`:
  Kraken's lemmas that run a part inside a larger program, for guarded runs (the proofs follow
  Kraken's `Eventually.mono_of_zeroSizePrefix`, carrying the guard).
* `GSpec` is `FragmentSpec` with guarded runs; `GSpec.seq`/`seq_exit` sequence them, and
  `GSpec.of_noCalls` turns a `FragmentSpec` of a call-free program into a `GSpec`.
* `Eventually.of_gstep`: a guarded run is a run.
-/

open Kraken (Layout WellFormedLayout Labels label?_isSome_of_mem
  labels_append_left_subset labels_append_right_subset)

@[expose] public section

namespace LeanX86Asm

/-- The directive is a `call` instruction (direct or indirect). -/
def isCall : Kraken.Directive Instr ConstExpr → Bool
  | .instr (.regular _ _ (.call _) _) => true
  | _ => false

/-- The program has no `call` instruction. -/
def noCalls (p : _root_.Program) : Bool := p.all fun d => !isCall d

theorem noCalls_append (p q : _root_.Program) :
    noCalls (p ++ q) = (noCalls p && noCalls q) := by
  simp [noCalls, List.all_append]

/-- If the instruction executed at `st` (in `e`) is a `call`, then `A` holds. -/
def CallGuard (A : MachineData → Prop) (e : Executable) (st : MachineState) : Prop :=
  ∀ c ∈ e.directivesAtAddress st.pc, 0 < c.size → isCall c.directive = true → A st.data

/-- A step of `e` from `st`, which must satisfy the call guard. -/
def gstep (A : MachineData → Prop) (e : Executable) (st : MachineState)
    (post : @Post MachineState) : Prop :=
  CallGuard A e st ∧ step1 e st post

theorem Eventually.mono_trans {State : Type} {T T' : State → @Post State → Prop}
    (hT : ∀ s P, T s P → T' s P) {post : @Post State} {init : State}
    (h : Eventually T post init) : Eventually T' post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hs _ ih => exact .step s mid_p (hT _ _ hs) ih

/-- A guarded run is a run. -/
theorem Eventually.of_gstep {A : MachineData → Prop} {e : Executable} {post : MachineState → Prop}
    {init : MachineState} (h : Eventually (gstep A e) post init) :
    Eventually (step1 e) post init :=
  Eventually.mono_trans (fun _ _ h => h.2) h

/-- A run of a program without calls is guarded. -/
theorem GEventually.of_noCalls {p : _root_.Program} [Layout p] (hn : noCalls p = true)
    (A : MachineData → Prop) {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (step1 p.toExecutable) post init) :
    Eventually (gstep A p.toExecutable) post init := by
  refine Eventually.mono_trans (fun st P hs => ⟨fun c hc _ hcall => ?_, hs⟩) h
  obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
  have := List.all_eq_true.mp hn _ (List.getElem_mem i.isLt)
  simp_all

/-- Kraken's `Eventually.mono_of_zeroSizePrefix`, for guarded runs. -/
theorem GEventually.mono_of_zeroSizePrefix {p q : _root_.Program} [Layout p] [Layout q]
    (hlabels : p.toExecutable.labels ⊆ q.toExecutable.labels)
    (hbound : p.usedLabels ⊆ Kraken.Program.labels p)
    (hdirs : ∀ pc, Kraken.Program.ContainsAddr p pc →
      Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress pc)
        (p.toExecutable.directivesAtAddress pc))
    {A : MachineData → Prop} {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (gstep A p.toExecutable) post init) :
    Eventually (gstep A q.toExecutable) post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    obtain ⟨hg, hstep⟩ := hstep
    by_cases hpc : Kraken.Program.ContainsAddr p s.pc
    · refine .step s mid_p ⟨fun c hc hsz hcall => ?_, ?_⟩ ih
      · obtain ⟨pre, hpre, hz⟩ := hdirs s.pc hpc
        rw [hpre] at hc
        rcases List.mem_append.mp hc with hc | hc
        · exact absurd (hz c hc) (Nat.pos_iff_ne_zero.mp hsz)
        · exact hg c hc hsz hcall
      · dsimp only [step1, Executable.step] at hstep ⊢
        rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix (hdirs s.pc hpc),
          ← Directives.interp_mono hlabels _ fun c hc l hl => ?_]
        · exact hstep
        · obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
          exact label?_isSome_of_mem (hbound (List.mem_flatMap.mpr ⟨p[i], List.getElem_mem _, hl⟩))
    · have hall0 : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress s.pc) [] :=
        ⟨p.toExecutable.directivesAtAddress s.pc, by simp,
          fun c hc => Classical.byContradiction fun hz =>
            hpc (Kraken.Program.containsAddr_of_mem_directivesAtAddress p hc
              (Nat.pos_of_ne_zero hz))⟩
      dsimp only [step1, Executable.step] at hstep
      letI := p.toExecutable.labels
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hall0,
          Directives.interp, Kraken.Effects.All] at hstep
      exact ih ⟨s.data, s.pc⟩ hstep

theorem GEventually.append_left (p₁ p₂ : _root_.Program) [layout : WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₁.usedLabels ⊆ Kraken.Program.labels p₁) {A : MachineData → Prop}
    (post : MachineState → Prop) (init : MachineState)
    (h : letI := layout.take p₁
         Eventually (gstep A p₁.toExecutable) post init) :
    Eventually (gstep A (p₁ ++ p₂).toExecutable) post init :=
  letI := layout.take p₁
  GEventually.mono_of_zeroSizePrefix (labels_append_left_subset p₁ p₂) hbound
    (fun pc hpc => ⟨[], by rw [Kraken.Program.directivesAtAddress_append_left p₁ p₂ pc hpc]; rfl,
      by simp⟩) h

theorem GEventually.append_right (p₁ p₂ : _root_.Program) [layout : WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₂.usedLabels ⊆ Kraken.Program.labels p₂) {A : MachineData → Prop}
    (post : MachineState → Prop) (init : MachineState)
    (h : letI := layout.drop p₁
         Eventually (gstep A p₂.toExecutable) post init) :
    Eventually (gstep A (p₁ ++ p₂).toExecutable) post init :=
  letI := layout.drop p₁
  GEventually.mono_of_zeroSizePrefix (labels_append_right_subset p₁ p₂) hbound
    (Kraken.Program.directivesAtAddress_append_right p₁ p₂) h

theorem GEventually.lift_left {p₁ p₂ : _root_.Program} [l : WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₁.usedLabels ⊆ Kraken.Program.labels p₁) {A : MachineData → Prop}
    {Q : MachineData → Prop} {s : MachineData}
    (h : letI := l.take p₁
      Eventually (gstep A p₁.toExecutable)
        (fun st => st.pc = p₁.toExecutable.addrOf p₁.length ∧ Q st.data)
        ⟨s, p₁.toExecutable.startAddr⟩) :
    Eventually (gstep A (p₁ ++ p₂).toExecutable)
      (fun st => st.pc = (p₁ ++ p₂).toExecutable.addrOf p₁.length ∧ Q st.data)
      ⟨s, (p₁ ++ p₂).toExecutable.startAddr⟩ := by
  refine GEventually.append_left p₁ p₂ hbound _ _ (eventually_weaken _ _ _ _ ?_ h)
  rintro st ⟨hpc, hq⟩
  exact ⟨hpc.trans (Feasibility.addrOf_take p₁ p₂ (Nat.le_refl _)), hq⟩

theorem GEventually.lift_right {p₁ p₂ : _root_.Program} [l : WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₂.usedLabels ⊆ Kraken.Program.labels p₂) {A : MachineData → Prop}
    {post : MachineState → Prop} {s : MachineData}
    (h : letI := l.drop p₁
      Eventually (gstep A p₂.toExecutable) post ⟨s, p₂.toExecutable.startAddr⟩) :
    Eventually (gstep A (p₁ ++ p₂).toExecutable) post
      ⟨s, (p₁ ++ p₂).toExecutable.addrOf p₁.length⟩ := by
  have := GEventually.append_right p₁ p₂ hbound _ _ h
  have h0 := Feasibility.addrOf_drop p₁ p₂ (l := l.toLayout) 0
  rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at h0
  rw [← h0]
  exact this

/-- `FragmentSpec` with guarded runs: from every state satisfying `P`, every run reaches the
end of `p` in a state related by `Q`, and every `call` it executes on the way satisfies `A`. -/
def GSpec (A : MachineData → Prop) (p : _root_.Program) [layout : WellFormedLayout p]
    (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ s, P s → Eventually (gstep A p.toExecutable)
    (fun st => st.pc = p.toExecutable.addrOf p.length ∧ Q s st.data) ⟨s, layout.start⟩

theorem GSpec.toFragmentSpec {A : MachineData → Prop} {p : _root_.Program} [WellFormedLayout p]
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : GSpec A p P Q) :
    FragmentSpec p P Q := fun s hs => Eventually.of_gstep (h s hs)

/-- A specification of a call-free program is a guarded one. -/
theorem GSpec.of_noCalls {p : _root_.Program} [WellFormedLayout p] (hn : noCalls p = true)
    (A : MachineData → Prop) {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : FragmentSpec p P Q) : GSpec A p P Q := fun s hs =>
  GEventually.of_noCalls hn A (h s hs)

theorem GSpec.weaken {A : MachineData → Prop} {p : _root_.Program} {_ : WellFormedLayout p}
    {P P' : MachineData → Prop} {Q Q' : MachineData → MachineData → Prop}
    (h : GSpec A p P Q) (hP : ∀ s, P' s → P s) (hQ : ∀ s s', P' s → Q s s' → Q' s s') :
    GSpec A p P' Q' := fun s hs =>
  eventually_weaken _ _ _ _ (fun _ ⟨hpc, hq⟩ => ⟨hpc, hQ _ _ hs hq⟩) (h s (hP s hs))

/-- **Sequencing** guarded specifications (`FragmentSpec.seq`). -/
theorem GSpec.seq {A : MachineData → Prop} {p₁ p₂ : _root_.Program}
    [l : WellFormedLayout (p₁ ++ p₂)]
    (hc₁ : p₁.usedLabels ⊆ Kraken.Program.labels p₁)
    (hc₂ : p₂.usedLabels ⊆ Kraken.Program.labels p₂)
    {P : MachineData → Prop} {Q R : MachineData → MachineData → Prop}
    (h₁ : @GSpec A p₁ (layoutLeft l) P Q)
    (h₂ : ∀ s, P s → @GSpec A p₂ (layoutRight l) (Q s) (fun _ s'' => R s s'')) :
    GSpec A (p₁ ++ p₂) P R := by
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
  exact (Feasibility.addrOf_drop p₁ p₂ (l := l.toLayout) p₂.length).trans
    (by rw [List.length_append])

/-- Sequencing into a part that does not fall through (`FragmentSpec.seq_exit`). -/
theorem GSpec.seq_exit {A : MachineData → Prop} {p₁ p₂ : _root_.Program}
    [l : WellFormedLayout (p₁ ++ p₂)]
    (hc₁ : p₁.usedLabels ⊆ Kraken.Program.labels p₁)
    (hc₂ : p₂.usedLabels ⊆ Kraken.Program.labels p₂)
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {post : MachineState → Prop}
    (h₁ : @GSpec A p₁ (layoutLeft l) P Q) {s : MachineData} (hs : P s)
    (h₂ : ∀ s', Q s s' →
      Eventually (gstep A (@Kraken.Program.toExecutable _ _ p₂ (layoutRight l).toLayout)) post
        ⟨s', (@Kraken.Program.toExecutable _ _ p₂ (layoutRight l).toLayout).startAddr⟩) :
    Eventually (gstep A (p₁ ++ p₂).toExecutable) post
      ⟨s, (p₁ ++ p₂).toExecutable.startAddr⟩ := by
  have hl := GEventually.lift_left (p₁ := p₁) (p₂ := p₂) (l := l) hc₁ (Q := Q s) (s := s)
    (h₁ s hs)
  refine eventually_trans _ _ _ _ hl ?_
  rintro ⟨s', pc⟩ ⟨hpc, hq⟩
  dsimp only at hpc hq
  subst hpc
  exact GEventually.lift_right (p₁ := p₁) (p₂ := p₂) (l := l) hc₂ (h₂ s' hq)

end LeanX86Asm
