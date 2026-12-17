/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.X64.OmniSemantics
public import X86Asm.Verified

/-!
# Guarded runs: a condition at every executed `call`

Kraken's `Eventually (step1 e) post init` says every run from `init` reaches `post`; it says
nothing about the states on the way. A *guarded run* `Eventually (gstep A e) post init` is the
same, except that every step it takes from a state whose instruction is a `call` also requires
`A` of that state (`CallGuard`). So a guarded run proves `A` (for frames: `%rsp ≡ 0 mod 16`)
at every call that executes before `post`, **for executables whose sizes advance the
address** (`SizesAdvance`: every directive's size is below `2 ^ 64`, so `Int64.ofNat size` is
its real advance, and every instruction's is positive; `toExecutable_sizesAdvance` gives it for
`Program.toExecutable` at a `WellFormedLayout`). The guard is checked on the state at the start
of the step, and one step runs every directive at `st.pc`. When sizes advance the address,
those are zero-size labels and empty data, which leave the state unchanged (Kraken's
`inert_of_size_zero`), and then the one instruction; so the call runs in the guarded state.
Otherwise the guarantee does not hold: in a raw `Executable` (or at a `Layout` that is not
well formed) a `pushq` recorded with size 0, or with size `2 ^ 64` (an advance of 0 modulo
`2 ^ 64`), shares its address with the following `call` and changes `%rsp` within the step,
after the guard. All the frame theorems use `Program.toExecutable` at a `WellFormedLayout`.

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

open VerifiedAsm
namespace X86Asm

/-- `Program.toExecutable` resolves no symbols: its resolver is Kraken's default one, which the
lemmas stated without a resolver (`Directives.interp_mono`, …) use. -/
theorem toExecutable_resolver (p : _root_.Program) [Layout p] :
    p.toExecutable.resolver = (inferInstance : SymbolResolver) := rfl

/-- The directive is a `call` instruction (direct or indirect). -/
def isCall : Kraken.Directive Instr ConstExpr → Bool
  | .instr (.regular _ _ (.call _ _) _) => true
  | _ => false

/-- The program has no `call` instruction. -/
def noCalls (p : _root_.Program) : Bool := p.all fun d => !isCall d

theorem noCalls_append (p q : _root_.Program) :
    noCalls (p ++ q) = (noCalls p && noCalls q) := by
  simp [noCalls, List.all_append]

/-- If a directive executed at `st` (in `e`) is a `call`, then `A` holds of `st`. Every
directive at `st.pc` counts, whatever its recorded size: `Directives.interp` executes an
instruction even when a raw `Executable` records it with size zero. `A` is about the state at
the start of the step, which is the state the call runs in only under `SizesAdvance e` (see
the module docstring). -/
def CallGuard (A : MachineData → Prop) (e : Executable) (st : MachineState) : Prop :=
  ∀ c ∈ e.directivesAtAddress st.pc, isCall c.directive = true → A st.data

/-- The sizes of `e` advance the address: every directive's size is below `2 ^ 64` (so the
next address, `addr + Int64.ofNat size`, is `size` bytes on) and every instruction's is
positive. Then the directives a step runs before the instruction at its address are zero-size
labels and data, which do not change the state. The hypothesis under which a guarded run's `A`
holds in the state each `call` runs in. -/
def SizesAdvance (e : Executable) : Prop :=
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
theorem Layout.size_le_size (p : _root_.Program) [l : Layout p] (k : Fin p.length) :
    l.size k ≤ Kraken.Program.size p := by
  unfold Kraken.Program.size
  apply le_sum_of_mem_nat
  exact List.mem_iff_getElem.mpr ⟨k, by simp, by simp⟩

/-- Programs at a well-formed layout have sizes that advance the address. -/
theorem toExecutable_sizesAdvance (p : _root_.Program) [l : WellFormedLayout p] :
    SizesAdvance p.toExecutable := by
  intro a c hc
  obtain ⟨k, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
  refine ⟨Nat.lt_of_le_of_lt (Layout.size_le_size p k) l.no_overflow, fun i hi => ?_⟩
  simp only at hi ⊢
  simp only [Kraken.Layout.size, List.getElem?_eq_getElem k.isLt]
  have hi' : p[(k : Nat)] = .instr i := hi
  rw [hi']
  exact l.instrSize_pos k

/-- In a laid-out program, a zero-size directive is not a `call` (instructions have positive
size). -/
theorem isCall_eq_false_of_size_zero (p : _root_.Program) [l : Layout p] {a : Int64}
    {c : Kraken.Sized (Kraken.Directive Instr ConstExpr)}
    (hc : c ∈ p.toExecutable.directivesAtAddress a) (hz : c.size = 0) :
    isCall c.directive = false := by
  obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
  simp only [Kraken.Layout.size, List.getElem?_eq_getElem i.isLt] at hz ⊢
  generalize p[i] = d at hz ⊢
  cases d with
  | instr _ => exact absurd hz (Nat.ne_of_gt (l.instrSize_pos i))
  | _ => rfl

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
  refine Eventually.mono_trans (fun st P hs => ⟨fun c hc hcall => ?_, hs⟩) h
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
    · refine .step s mid_p ⟨fun c hc hcall => ?_, ?_⟩ ih
      · have hc0 := hc
        obtain ⟨pre, hpre, hz⟩ := hdirs s.pc hpc
        rw [hpre] at hc
        rcases List.mem_append.mp hc with hc | hc
        · exact absurd hcall (by rw [isCall_eq_false_of_size_zero q hc0 (hz c hc)]; decide)
        · exact hg c hc hcall
      · dsimp only [step1, Executable.step] at hstep ⊢
        rw [toExecutable_resolver] at hstep ⊢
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
      rw [toExecutable_resolver] at hstep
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
  exact ⟨hpc.trans (VerifiedAsm.Layout.addrOf_take p₁ p₂ (Nat.le_refl _)), hq⟩

theorem GEventually.lift_right {p₁ p₂ : _root_.Program} [l : WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₂.usedLabels ⊆ Kraken.Program.labels p₂) {A : MachineData → Prop}
    {post : MachineState → Prop} {s : MachineData}
    (h : letI := l.drop p₁
      Eventually (gstep A p₂.toExecutable) post ⟨s, p₂.toExecutable.startAddr⟩) :
    Eventually (gstep A (p₁ ++ p₂).toExecutable) post
      ⟨s, (p₁ ++ p₂).toExecutable.addrOf p₁.length⟩ := by
  have := GEventually.append_right p₁ p₂ hbound _ _ h
  have h0 := VerifiedAsm.Layout.addrOf_drop p₁ p₂ (l := l.toLayout) 0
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

/-- **Sequencing** guarded specifications (`FragmentSpec.seq (M := X86Asm.machine)`). -/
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
  exact (VerifiedAsm.Layout.addrOf_drop p₁ p₂ (l := l.toLayout) p₂.length).trans
    (by rw [List.length_append])

/-- Sequencing into a part that does not fall through (`FragmentSpec.seq_exit (M := X86Asm.machine)`). -/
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

/-! ## A program inside a larger one

`Sub p W i`: `p`, at its layout, is the part of `W` (at its layout) from index `i`. Runs of a
label-closed `p` are then runs of `W` (`GEventually.of_sub`). The layouts `layoutLeft` and
`layoutRight` induce on the parts of an append are such sub-programs (`Sub.left`,
`Sub.right`), and `Sub.trans` composes them, so every part of a nested append is a `Sub` of the
whole program at the layout the whole program induces on it. -/

/-- `p` (at its layout) is the part of `W` (at its layout) from index `i`. -/
structure Sub (p : _root_.Program) [Layout p] (W : _root_.Program) [Layout W] (i : Nat) :
    Prop where
  bound : i + p.length ≤ W.length
  get : ∀ k < p.length, W[i + k]? = p[k]?
  labels : p.toExecutable.labels ⊆ W.toExecutable.labels
  contains : ∀ pc, Kraken.Program.ContainsAddr p pc → Kraken.Program.ContainsAddr W pc
  dirs : ∀ pc, Kraken.Program.ContainsAddr p pc →
    Kraken.ZeroSizePrefix (W.toExecutable.directivesAtAddress pc)
      (p.toExecutable.directivesAtAddress pc)
  addr : ∀ k ≤ p.length, p.toExecutable.addrOf k = W.toExecutable.addrOf (i + k)

theorem Sub.refl (p : _root_.Program) [Layout p] : Sub p p 0 where
  bound := by omega
  get k _ := by rw [Nat.zero_add]
  labels _ _ h := h
  contains _ h := h
  dirs _ _ := ⟨[], rfl, by simp⟩
  addr k _ := by rw [Nat.zero_add]

private theorem sum_mapIdx_take (p₁ p₂ : _root_.Program) [l : Layout (p₁ ++ p₂)] :
    (p₁.mapIdx fun i _ => (l.take p₁).size i) = p₁.mapIdx fun i _ => l.size i :=
  List.ext_getElem? fun i => by
    by_cases hi : i < p₁.length
    · simp [List.getElem?_mapIdx, List.getElem?_eq_getElem hi, Kraken.Layout.size_take p₁ hi]
    · simp [List.getElem?_mapIdx, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

theorem Sub.left (p₁ p₂ : _root_.Program) [l : WellFormedLayout (p₁ ++ p₂)] :
    @Sub p₁ (layoutLeft l).toLayout (p₁ ++ p₂) l.toLayout 0 := by
  letI := (layoutLeft l).toLayout
  refine ⟨by simp, fun k hk => ?_, labels_append_left_subset p₁ p₂, fun pc ⟨off, hoff, hpc⟩ => ?_,
    fun pc hpc => ⟨[], by rw [Kraken.Program.directivesAtAddress_append_left p₁ p₂ pc hpc]; rfl,
      by simp⟩,
    fun k hk => by rw [Nat.zero_add]; exact VerifiedAsm.Layout.addrOf_take p₁ p₂ hk⟩
  · rw [Nat.zero_add, List.getElem?_append_left hk]
  · refine ⟨off, ?_, hpc⟩
    have := Kraken.Program.size_append p₁ p₂ (layout := l.toLayout)
    omega

theorem Sub.right (p₁ p₂ : _root_.Program) [l : WellFormedLayout (p₁ ++ p₂)] :
    @Sub p₂ (layoutRight l).toLayout (p₁ ++ p₂) l.toLayout p₁.length := by
  letI := (layoutRight l).toLayout
  refine ⟨by simp, fun k hk => ?_, labels_append_right_subset p₁ p₂, fun pc ⟨off, hoff, hpc⟩ => ?_,
    Kraken.Program.directivesAtAddress_append_right p₁ p₂,
    fun k _ => VerifiedAsm.Layout.addrOf_drop p₁ p₂ k⟩
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  · have hsz := Kraken.Program.size_append p₁ p₂ (layout := l.toLayout)
    have h1 : (Kraken.Program.size p₁ (layout := l.toLayout.take p₁)) =
        (p₁.mapIdx fun i _ => l.size i).sum := by
      simp only [Kraken.Program.size, sum_mapIdx_take]
    refine ⟨(p₁.mapIdx fun i _ => l.size i).sum + off, by omega, ?_⟩
    rw [hpc]
    change l.start + Int64.ofNat _ + Int64.ofNat off = _
    rw [Int64.add_assoc, ← Int64.ofNat_add]

theorem Sub.trans {p q W : _root_.Program} {_ : Layout p} {_ : Layout q} {_ : Layout W} {i j : Nat}
    (h₁ : Sub p q i) (h₂ : Sub q W j) : Sub p W (j + i) where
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

theorem Sub.congr {p W : _root_.Program} {_ : Layout p} {_ : Layout W} {i j : Nat}
    (h : Sub p W i) (e : i = j) : Sub p W j := e ▸ h

/-- A guarded run of a label-closed `p` is a guarded run of a program it is part of. -/
theorem GEventually.of_sub {p W : _root_.Program} {_ : Layout p} {_ : Layout W} {i : Nat}
    (hsub : Sub p W i) (hcl : p.usedLabels ⊆ Kraken.Program.labels p)
    {A : MachineData → Prop} {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (gstep A p.toExecutable) post init) :
    Eventually (gstep A W.toExecutable) post init :=
  GEventually.mono_of_zeroSizePrefix hsub.labels hcl hsub.dirs h

/-! ## Runs between addresses of a whole program -/

/-- `GRun A e a b P Q`: from address `a` of `e`, in every state satisfying `P`, every run
reaches address `b` in a state related by `Q`, and every `call` it executes on the way
satisfies `A`. Unlike `GSpec`, the code between `a` and `b` need not be label-closed, and the
run may leave it (to call a procedure elsewhere in `e`, say). -/
def GRun (A : MachineData → Prop) (e : Executable) (a b : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ s, P s → Eventually (gstep A e) (fun st => st.pc = b ∧ Q s st.data) ⟨s, a⟩

theorem GRun.trans {A : MachineData → Prop} {e : Executable} {a b c : Int64}
    {P : MachineData → Prop} {Q R : MachineData → MachineData → Prop}
    (h₁ : GRun A e a b P Q) (h₂ : ∀ s, P s → GRun A e b c (Q s) (fun _ s'' => R s s'')) :
    GRun A e a c P R := by
  intro s hs
  refine eventually_trans _ _ _ _ (h₁ s hs) ?_
  rintro ⟨s', pc⟩ ⟨hpc, hq⟩
  dsimp only at hpc hq
  subst hpc
  exact h₂ s hs s' hq

theorem GRun.weaken {A : MachineData → Prop} {e : Executable} {a b : Int64}
    {P P' : MachineData → Prop} {Q Q' : MachineData → MachineData → Prop}
    (h : GRun A e a b P Q) (hP : ∀ s, P' s → P s) (hQ : ∀ s s', P' s → Q s s' → Q' s s') :
    GRun A e a b P' Q' := fun s hs =>
  eventually_weaken _ _ _ _ (fun _ ⟨hpc, hq⟩ => ⟨hpc, hQ _ _ hs hq⟩) (h s (hP s hs))

theorem GRun.refl (A : MachineData → Prop) (e : Executable) (a : Int64) (P : MachineData → Prop)
    (M : MachineData → Prop) (h : ∀ s, P s → M s) : GRun A e a a P (fun _ s => M s) :=
  fun s hs => .done _ ⟨rfl, h s hs⟩

/-- A guarded specification of a label-closed part `p` of `W`, at the layout `W` induces on
it, is a guarded run of `W` between the part's addresses. -/
theorem GRun.of_gspec {p W : _root_.Program} {lp : WellFormedLayout p} {_ : Layout W} {i : Nat}
    (hsub : Sub p W i) (hcl : p.usedLabels ⊆ Kraken.Program.labels p)
    {A : MachineData → Prop} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : GSpec A p P Q) :
    GRun A W.toExecutable (W.toExecutable.addrOf i) (W.toExecutable.addrOf (i + p.length)) P Q := by
  intro s hs
  have h0 := hsub.addr 0 (Nat.zero_le _)
  rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at h0
  rw [← h0, ← hsub.addr _ (Nat.le_refl _)]
  exact GEventually.of_sub hsub hcl (h s hs)

/-- A specification of a label-closed, call-free part `p` of `W` (at the layout `W` induces on
it) is a guarded run of `W` between the part's addresses. -/
theorem GRun.of_fragmentSpec {p W : _root_.Program} {lp : WellFormedLayout p} {_ : Layout W}
    {i : Nat} (hsub : Sub p W i) (hcl : p.usedLabels ⊆ Kraken.Program.labels p)
    (hn : noCalls p = true) (A : MachineData → Prop) {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : FragmentSpec p P Q) :
    GRun A W.toExecutable (W.toExecutable.addrOf i) (W.toExecutable.addrOf (i + p.length)) P Q :=
  GRun.of_gspec hsub hcl (GSpec.of_noCalls hn A h)

/-- **A guarded step** at index `k` of `p`: Kraken's `eventually_of_interp`, plus the guard. -/
theorem geventually_of_interp {p : _root_.Program} [l : WellFormedLayout p]
    {k : Nat} {d : _root_.Directive} (hd : p[k]? = some d) {A : MachineData → Prop}
    {post : @Post MachineState} {s : MachineData} (hA : isCall d = true → A s)
    (h : letI := p.toExecutable.labels
      (d.interp s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All post) :
    Eventually (gstep A p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hc : p.toExecutable.program[k]? = some {directive := d, size := l.size k} := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  letI : Labels := p.toExecutable.labels
  match hsize : l.size k with
  | 0 =>
    apply Eventually.done
    simpa [hsucc, hsize, inert_of_size_zero hd hsize, Kraken.Effects.All] using h
  | n + 1 =>
    have hz := Kraken.Program.directivesAtAddress_addrOf p hd (by omega)
    refine .step _ post ⟨fun c hc' hcall => ?_, ?_⟩ fun _ => .done _
    · have hc0 := hc'
      obtain ⟨pre, hpre, hz0⟩ := hz
      rw [hpre] at hc'
      rcases List.mem_append.mp hc' with hc' | hc'
      · exact absurd hcall (by rw [isCall_eq_false_of_size_zero p hc0 (hz0 c hc')]; decide)
      · rw [List.mem_singleton] at hc'
        subst hc'
        exact hA hcall
    · unfold step1 Executable.step
      dsimp only
      rw [toExecutable_resolver]
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hz]
      simpa [Directives.interp, hsucc, hsize] using h

/-! ## Runs that stop at the first event

A callee's contract must describe the state right after it returns, not a later visit to the
return address (after the caller's code has run and jumped back, say). `gstepUntil A e stop`
is `gstep A e` restricted to states where `stop` does not hold, so in
`Eventually (gstepUntil A e stop) post init` no step is taken from a `stop` state: when `post`
implies `stop`, `post` holds at the *first* `stop` state of every run. For a callee, `stop` is
"back at the return address, with `%rsp` just above the return-address slot" (`Returned`), which
a nested activation running the same code, at a lower `%rsp`, does not satisfy. Neither does a
jump to the return address at some other `%rsp`, so the first `Returned` state need not be the
first transfer back to the caller. -/

/-- A guarded step from a state where `stop` does not hold. -/
def gstepUntil (A : MachineData → Prop) (e : Executable) (stop : MachineState → Prop)
    (st : MachineState) (post : @Post MachineState) : Prop :=
  ¬ stop st ∧ gstep A e st post

theorem Eventually.of_gstepUntil {A : MachineData → Prop} {e : Executable}
    {stop : MachineState → Prop} {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (gstepUntil A e stop) post init) : Eventually (gstep A e) post init :=
  Eventually.mono_trans (fun _ _ h => h.2) h

/-- A guarded run of a label-closed part `p` of `W` is a run of `W` until `stop`, if `stop`
cannot hold at an address of `p`. -/
theorem GEventually.until_of_sub {p W : _root_.Program} {_ : Layout p} {_ : Layout W} {i : Nat}
    (hsub : Sub p W i) (hcl : p.usedLabels ⊆ Kraken.Program.labels p)
    {A : MachineData → Prop} {stop : MachineState → Prop}
    (hstop : ∀ st : MachineState, Kraken.Program.ContainsAddr p st.pc → ¬ stop st)
    {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (gstep A p.toExecutable) post init) :
    Eventually (gstepUntil A W.toExecutable stop) post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    obtain ⟨hg, hstep⟩ := hstep
    by_cases hpc : Kraken.Program.ContainsAddr p s.pc
    · refine .step s mid_p ⟨hstop s hpc, fun c hc hcall => ?_, ?_⟩ ih
      · have hc0 := hc
        obtain ⟨pre, hpre, hz⟩ := hsub.dirs s.pc hpc
        rw [hpre] at hc
        rcases List.mem_append.mp hc with hc | hc
        · exact absurd hcall (by rw [isCall_eq_false_of_size_zero W hc0 (hz c hc)]; decide)
        · exact hg c hc hcall
      · dsimp only [step1, Executable.step] at hstep ⊢
        rw [toExecutable_resolver] at hstep ⊢
        rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix (hsub.dirs s.pc hpc),
          ← Directives.interp_mono hsub.labels _ fun c hc l hl => ?_]
        · exact hstep
        · obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
          exact label?_isSome_of_mem (hcl (List.mem_flatMap.mpr ⟨p[i], List.getElem_mem _, hl⟩))
    · have hall0 : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress s.pc) [] :=
        ⟨p.toExecutable.directivesAtAddress s.pc, by simp,
          fun c hc => Classical.byContradiction fun hz =>
            hpc (Kraken.Program.containsAddr_of_mem_directivesAtAddress p hc
              (Nat.pos_of_ne_zero hz))⟩
      dsimp only [step1, Executable.step] at hstep
      rw [toExecutable_resolver] at hstep
      letI := p.toExecutable.labels
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hall0,
          Directives.interp, Kraken.Effects.All] at hstep
      exact ih ⟨s.data, s.pc⟩ hstep

/-- A guarded step at index `k` of `p`, from a state where `stop` does not hold. -/
theorem geventuallyUntil_of_interp {p : _root_.Program} [l : WellFormedLayout p]
    {k : Nat} {d : _root_.Directive} (hd : p[k]? = some d) {A : MachineData → Prop}
    {stop : MachineState → Prop} {post : @Post MachineState} {s : MachineData}
    (hs : ¬ stop ⟨s, p.toExecutable.addrOf k⟩) (hA : isCall d = true → A s)
    (h : letI := p.toExecutable.labels
      (d.interp s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All post) :
    Eventually (gstepUntil A p.toExecutable stop) post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hc : p.toExecutable.program[k]? = some {directive := d, size := l.size k} := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  letI : Labels := p.toExecutable.labels
  match hsize : l.size k with
  | 0 =>
    apply Eventually.done
    simpa [hsucc, hsize, inert_of_size_zero hd hsize, Kraken.Effects.All] using h
  | n + 1 =>
    have hz := Kraken.Program.directivesAtAddress_addrOf p hd (by omega)
    refine .step _ post ⟨hs, fun c hc' hcall => ?_, ?_⟩ fun _ => .done _
    · have hc0 := hc'
      obtain ⟨pre, hpre, hz0⟩ := hz
      rw [hpre] at hc'
      rcases List.mem_append.mp hc' with hc' | hc'
      · exact absurd hcall (by rw [isCall_eq_false_of_size_zero p hc0 (hz0 c hc')]; decide)
      · rw [List.mem_singleton] at hc'
        subst hc'
        exact hA hcall
    · unfold step1 Executable.step
      dsimp only
      rw [toExecutable_resolver]
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hz]
      simpa [Directives.interp, hsucc, hsize] using h

end X86Asm
