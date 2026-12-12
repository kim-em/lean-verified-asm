/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import Kraken.X64.OmniSemantics
public import LeanX86Asm.Feasibility.Seq
public import LeanX86Asm.Program.Basic

/-!
# Verified fragments

Every building block returns a `Verified G` fragment:

* `prog`: the Kraken directives (instructions and labels; local data if any), and `cfi`, the CFI
  directives to emit between them (`(k, c)`: `c` goes just before directive `k`, or at the end
  when `k = prog.length`);
* `clobbers`: the registers and flags it may change (`Clobbers`). Everything else outside memory
  is unchanged: this is part of the contract (`Clobbers.Agree`);
* the contract: a precondition and a two-state postcondition, and `spec`, a proof of Kraken's
  `FragmentSpec` for them, under *every* well-formed layout of `prog`. The assertions take the
  layout as an argument, so they may mention resolved label addresses, and the memory image
  (a constant pool's bytes, a jump table) is an explicit separation-logic conjunct of the
  precondition. `G` is a type of ghost values (typically the procedure's entry state, the
  frame `R` of the rest of memory, the return address) that the assertions share; the contract
  holds for every `g : G`.

Design choices:

* **Fall-through contracts.** `FragmentSpec` runs the fragment from its first directive until
  `pc` reaches its end. Fragments that leave by `ret` or a jump (a procedure's final `ret`) are
  specified separately (see `Frame.epilogue_spec`).
* **Label-closed.** Kraken's lemmas that run a part inside a larger program
  (`Eventually.append_left`/`append_right`) need the part's used labels to be its own
  (`closed`); see gap 4 in `docs/KRAKEN.md`.
* **Clobbers are explicit and checked.** `Clobbers.Agree c s s'` says every general-purpose
  register, vector register, the status flags and DF not named in `c` (and the segment bases)
  are as before. Memory is *not* covered by clobbers: memory effects are described by the
  separation-logic assertions, whose frame (`R`) is a ghost.
* **Sequencing** (`Verified.seq`) asks that the first fragment's postcondition (with its
  clobber agreement) establish the second's precondition. `Verified.seqFrame` is the version
  for a precondition that also needs facts about registers the first fragment does not touch:
  such a fact `F` must read only a footprint `d` (`ReadsOnly d F`) disjoint from the first
  fragment's clobbers (`d.disjoint a.clobbers`), and is then carried across by `Clobbers.frame`.
* **Layouts.** A sequence is laid out as a whole; its parts see the induced layouts
  (`WellFormedLayout.take`/`drop`), so a part's contract is used at the layout the whole
  program gives it.

`FragmentSpec.seq` is the underlying composition lemma for Kraken's `FragmentSpec`.
-/

open Kraken (WellFormedLayout)
open Kraken.X64

@[expose] public section

namespace LeanX86Asm

/-! ## Clobbers -/

/-- The parts of the machine state (other than memory and `%rip`) a fragment may change. -/
structure Clobbers where
  /-- General-purpose registers (including `%rsp` if the fragment moves the stack pointer). -/
  gprs : List Reg64 := []
  /-- Vector registers (the whole `%zmmN`, so also `%xmmN` and `%ymmN`). -/
  vecs : List RegMm := []
  /-- The status flags CF, PF, AF, ZF, SF and OF. -/
  flags : Bool := false
  /-- The direction flag. -/
  df : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace Clobbers

instance : Union Clobbers where
  union a b := ⟨a.gprs ++ b.gprs, a.vecs ++ b.vecs, a.flags || b.flags, a.df || b.df⟩

@[simp] theorem union_gprs (a b : Clobbers) : (a ∪ b).gprs = a.gprs ++ b.gprs := rfl
@[simp] theorem union_vecs (a b : Clobbers) : (a ∪ b).vecs = a.vecs ++ b.vecs := rfl
@[simp] theorem union_flags (a b : Clobbers) : (a ∪ b).flags = (a.flags || b.flags) := rfl
@[simp] theorem union_df (a b : Clobbers) : (a ∪ b).df = (a.df || b.df) := rfl

/-- `s'` is `s` outside `c` (memory and `%rip` aside). -/
def Agree (c : Clobbers) (s s' : MachineData) : Prop :=
  (∀ r, r ∉ c.gprs → s'.regs.get64 r = s.regs.get64 r) ∧
  (∀ v, v ∉ c.vecs → s'.zmms.get512 v = s.zmms.get512 v) ∧
  (c.flags = false → s'.status = s.status) ∧
  (c.df = false → s'.df = s.df) ∧
  s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase

theorem Agree.refl (c : Clobbers) (s : MachineData) : c.Agree s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

theorem Agree.trans {a b : Clobbers} {s s' s'' : MachineData} (h₁ : a.Agree s s')
    (h₂ : b.Agree s' s'') : (a ∪ b).Agree s s'' := by
  obtain ⟨g₁, v₁, f₁, d₁, fs₁, gs₁⟩ := h₁
  obtain ⟨g₂, v₂, f₂, d₂, fs₂, gs₂⟩ := h₂
  refine ⟨fun r hr => ?_, fun v hv => ?_, fun hf => ?_, fun hd => ?_, fs₂.trans fs₁,
    gs₂.trans gs₁⟩
  · simp only [union_gprs, List.mem_append, not_or] at hr
    exact (g₂ r hr.2).trans (g₁ r hr.1)
  · simp only [union_vecs, List.mem_append, not_or] at hv
    exact (v₂ v hv.2).trans (v₁ v hv.1)
  · simp only [union_flags, Bool.or_eq_false_iff] at hf
    exact (f₂ hf.2).trans (f₁ hf.1)
  · simp only [union_df, Bool.or_eq_false_iff] at hd
    exact (d₂ hd.2).trans (d₁ hd.1)

/-- `a` names no more than `b`. -/
def Sub (a b : Clobbers) : Prop :=
  (∀ r ∈ a.gprs, r ∈ b.gprs) ∧ (∀ v ∈ a.vecs, v ∈ b.vecs) ∧
  (a.flags = true → b.flags = true) ∧ (a.df = true → b.df = true)

theorem Agree.mono {a b : Clobbers} (hab : a.Sub b) {s s' : MachineData} (h : a.Agree s s') :
    b.Agree s s' := by
  obtain ⟨g, v, f, d, fs, gs⟩ := h
  obtain ⟨hg, hv, hf, hd⟩ := hab
  refine ⟨fun r hr => g r fun h => hr (hg r h), fun x hx => v x fun h => hx (hv x h),
    fun h => f ?_, fun h => d ?_, fs, gs⟩
  · cases ha : a.flags
    · rfl
    · simp [hf ha] at h
  · cases ha : a.df
    · rfl
    · simp [hd ha] at h

/-- `s` and `s'` agree on the registers and flags `d` names, and on the segment bases. -/
def AgreeOn (d : Clobbers) (s s' : MachineData) : Prop :=
  (∀ r ∈ d.gprs, s'.regs.get64 r = s.regs.get64 r) ∧
  (∀ v ∈ d.vecs, s'.zmms.get512 v = s.zmms.get512 v) ∧
  (d.flags = true → s'.status = s.status) ∧
  (d.df = true → s'.df = s.df) ∧
  s'.fsBase = s.fsBase ∧ s'.gsBase = s.gsBase

/-- Nothing named by both. Decidable, for concrete clobber sets. -/
def disjoint (d c : Clobbers) : Bool :=
  d.gprs.all (fun r => decide (∀ x ∈ c.gprs, x ≠ r)) &&
    d.vecs.all (fun v => decide (∀ x ∈ c.vecs, x ≠ v)) &&
    !(d.flags && c.flags) && !(d.df && c.df)

theorem agreeOn_of_agree {d c : Clobbers} (h : d.disjoint c = true) {s s' : MachineData}
    (ha : c.Agree s s') : d.AgreeOn s s' := by
  simp only [disjoint, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, Bool.and_eq_false_iff] at h
  obtain ⟨⟨⟨hg, hv⟩, hf⟩, hd⟩ := h
  obtain ⟨g, v, f, d', fs, gs⟩ := ha
  refine ⟨fun r hr => g r fun hm => hg r hr r hm rfl, fun x hx => v x fun hm => hv x hx x hm rfl,
    fun h => f ?_, fun h => d' ?_,
    fs, gs⟩
  · rcases hf with hf | hf
    · simp [hf] at h
    · exact hf
  · rcases hd with hd | hd
    · simp [hd] at h
    · exact hd

end Clobbers

/-- `F` reads only the registers and flags `d` names (and the segment bases): it is not about
memory, and it is preserved whenever those agree. -/
def ReadsOnly (d : Clobbers) (F : MachineData → Prop) : Prop :=
  ∀ s s', d.AgreeOn s s' → F s → F s'

/-- **The frame rule for registers.** A fact reading only state disjoint from a fragment's
clobbers survives the fragment. -/
theorem Clobbers.frame {c d : Clobbers} {F : MachineData → Prop} (hd : d.disjoint c = true)
    (hF : ReadsOnly d F) {s s' : MachineData} (ha : c.Agree s s') (h : F s) : F s' :=
  hF s s' (agreeOn_of_agree hd ha) h

/-! ## Sequencing `FragmentSpec`s -/

/-- The layout a layout of `p₁ ++ p₂` induces on `p₁`. -/
abbrev layoutLeft {p₁ p₂ : _root_.Program} (l : WellFormedLayout (p₁ ++ p₂)) :
    WellFormedLayout p₁ :=
  WellFormedLayout.take (p₂ := p₂) (l := l) p₁

/-- The layout a layout of `p₁ ++ p₂` induces on `p₂`. -/
abbrev layoutRight {p₁ p₂ : _root_.Program} (l : WellFormedLayout (p₁ ++ p₂)) :
    WellFormedLayout p₂ :=
  WellFormedLayout.drop (p₂ := p₂) (l := l) p₁

/-- **Sequencing.** If `p₁` takes `P` to `Q`, and from every state `Q s` relates to (for an
initial `s` with `P s`) `p₂` reaches `R s`, then `p₁ ++ p₂` takes `P` to `R`. Each part is run at
the layout the whole induces on it, and both must be label-closed. -/
theorem FragmentSpec.seq {p₁ p₂ : _root_.Program} [l : WellFormedLayout (p₁ ++ p₂)]
    (hc₁ : p₁.usedLabels ⊆ Kraken.Program.labels p₁)
    (hc₂ : p₂.usedLabels ⊆ Kraken.Program.labels p₂)
    {P : MachineData → Prop} {Q R : MachineData → MachineData → Prop}
    (h₁ : @FragmentSpec p₁ (layoutLeft l) P Q)
    (h₂ : ∀ s, P s → @FragmentSpec p₂ (layoutRight l) (Q s) (fun _ s'' => R s s'')) :
    FragmentSpec (p₁ ++ p₂) P R := by
  intro s hP
  have hl := Feasibility.Eventually.lift_left (p₁ := p₁) (p₂ := p₂) (l := l) hc₁
    (Q := Q s) (s := s) (h₁ s hP)
  refine eventually_trans _ _ _ _ hl ?_
  rintro ⟨s', pc⟩ ⟨hpc, hq⟩
  dsimp only at hpc hq
  subst hpc
  have hr := Feasibility.Eventually.lift_right (p₁ := p₁) (p₂ := p₂) (l := l) hc₂ (h₂ s hP s' hq)
  refine eventually_weaken _ _ _ _ ?_ hr
  rintro st ⟨hpc, hR⟩
  refine ⟨?_, hR⟩
  rw [hpc]
  exact (Feasibility.addrOf_drop p₁ p₂ (l := l.toLayout) p₂.length).trans
    (by rw [List.length_append])

/-- Sequencing into a part that does not fall through (it returns or jumps away): a run of
`p₁` to its end followed by any run of `p₂` from its start. -/
theorem FragmentSpec.seq_exit {p₁ p₂ : _root_.Program} [l : WellFormedLayout (p₁ ++ p₂)]
    (hc₁ : p₁.usedLabels ⊆ Kraken.Program.labels p₁)
    (hc₂ : p₂.usedLabels ⊆ Kraken.Program.labels p₂)
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {post : MachineState → Prop}
    (h₁ : @FragmentSpec p₁ (layoutLeft l) P Q) {s : MachineData} (hs : P s)
    (h₂ : ∀ s', Q s s' →
      Eventually (step1 (@Kraken.Program.toExecutable _ _ p₂ (layoutRight l).toLayout)) post
        ⟨s', (@Kraken.Program.toExecutable _ _ p₂ (layoutRight l).toLayout).startAddr⟩) :
    Eventually (step1 (p₁ ++ p₂).toExecutable) post ⟨s, (p₁ ++ p₂).toExecutable.startAddr⟩ := by
  have hl := Feasibility.Eventually.lift_left (p₁ := p₁) (p₂ := p₂) (l := l) hc₁
    (Q := Q s) (s := s) (h₁ s hs)
  refine eventually_trans _ _ _ _ hl ?_
  rintro ⟨s', pc⟩ ⟨hpc, hq⟩
  dsimp only at hpc hq
  subst hpc
  exact Feasibility.Eventually.lift_right (p₁ := p₁) (p₂ := p₂) (l := l) hc₂ (h₂ s' hq)

/-- Transport a specification along an equation of programs. -/
theorem FragmentSpec.of_eq {p q : _root_.Program} (h : p = q) {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (hq : ∀ [WellFormedLayout q], FragmentSpec q P Q) :
    ∀ [WellFormedLayout p], FragmentSpec p P Q := by
  subst h; exact hq

/-- The empty program does nothing. -/
theorem FragmentSpec.nil [l : WellFormedLayout ([] : _root_.Program)] (P : MachineData → Prop) :
    FragmentSpec [] P (fun s s' => s' = s) := fun _ _ =>
  .done _ ⟨(Kraken.Executable.addrOf_zero (e := ([] : _root_.Program).toExecutable)).symm, rfl⟩

theorem FragmentSpec.weaken {p : _root_.Program} {_ : WellFormedLayout p}
    {P P' : MachineData → Prop} {Q Q' : MachineData → MachineData → Prop}
    (h : FragmentSpec p P Q) (hP : ∀ s, P' s → P s) (hQ : ∀ s s', P' s → Q s s' → Q' s s') :
    FragmentSpec p P' Q' := fun s hs =>
  eventually_weaken _ _ _ _ (fun _ ⟨hpc, hq⟩ => ⟨hpc, hQ _ _ hs hq⟩) (h s (hP s hs))

/-! ## Fragments -/

/-- The code part of a fragment: directives, CFI, clobbers. -/
structure Fragment where
  prog : _root_.Program
  /-- `(k, c)`: emit `c` just before directive `k` (after the last one if `k = prog.length`).
  Entries with the same `k` are emitted in list order. -/
  cfi : List (Nat × CfiDirective) := []
  clobbers : Clobbers := {}

namespace Fragment

/-- One fragment after another. -/
def append (a b : Fragment) : Fragment where
  prog := a.prog ++ b.prog
  cfi := a.cfi ++ b.cfi.map fun (k, c) => (k + a.prog.length, c)
  clobbers := a.clobbers ∪ b.clobbers

instance : Append Fragment := ⟨append⟩

/-- The CFI directives to emit before directive `k`. -/
def cfiAt (f : Fragment) (k : Nat) : List CfiDirective :=
  (f.cfi.filter (·.1 == k)).map (·.2)

/-- The CFI entries bucketed by position: entry `k` holds `cfiAt f k`, for `k ≤ prog.length`.
One pass over the CFI list. -/
def cfiBuckets (f : Fragment) : Array (List CfiDirective) :=
  let n := f.prog.length + 1
  let b := f.cfi.foldl (init := Array.replicate n ([] : List CfiDirective)) fun b (k, c) =>
    if k < n then b.modify k (c :: ·) else b
  b.map List.reverse

/-- The fragment as program items, CFI interleaved (each position's entries in list order).
CFI entries beyond the end are dropped. Linear in the sizes of the program and the CFI list. -/
def items (f : Fragment) : List (Item x86_64) :=
  let b := f.cfiBuckets
  let at_ (k : Nat) : List (Item x86_64) := (b[k]?.getD []).map .cfi
  (f.prog.zipIdx.flatMap fun (d, k) => at_ k ++ [Item.kraken (A := x86_64) d]) ++
    at_ f.prog.length

end Fragment

/-- A fragment with a proved contract (see the module docstring). -/
structure Verified (G : Type) extends Fragment where
  pre : WellFormedLayout prog → G → MachineData → Prop
  post : WellFormedLayout prog → G → MachineData → MachineData → Prop
  closed : prog.usedLabels ⊆ Kraken.Program.labels prog
  spec : ∀ (l : WellFormedLayout prog) (g : G),
    @FragmentSpec prog l (pre l g) (fun s s' => post l g s s' ∧ clobbers.Agree s s')

namespace Verified

variable {G G' : Type}

/-- The second fragment's precondition follows from the first's postcondition (at the layouts
a layout of the sequence induces). -/
def Chains (a b : Verified G) : Prop :=
  ∀ (l : WellFormedLayout (a.prog ++ b.prog)) (g : G) (s s' : MachineData),
    a.pre (layoutLeft l) g s → a.post (layoutLeft l) g s s' → a.clobbers.Agree s s' →
      b.pre (layoutRight l) g s'

/-- **Sequential composition.** -/
def seq (a b : Verified G) (h : a.Chains b) : Verified G where
  prog := a.prog ++ b.prog
  cfi := (a.toFragment ++ b.toFragment).cfi
  clobbers := a.clobbers ∪ b.clobbers
  pre l g s := a.pre (layoutLeft l) g s
  post l g s s'' := ∃ s', a.post (layoutLeft l) g s s' ∧ a.clobbers.Agree s s' ∧
    b.post (layoutRight l) g s' s''
  closed := by
    intro x hx
    change x ∈ (a.prog ++ b.prog).flatMap Directive.usedLabels at hx
    change x ∈ Kraken.Program.labels (a.prog ++ b.prog)
    simp only [List.flatMap_append, List.mem_append, Kraken.Program.labels,
      List.filterMap_append] at hx ⊢
    rcases hx with hx | hx
    · exact .inl (a.closed hx)
    · exact .inr (b.closed hx)
  spec l g := by
    letI := l
    refine FragmentSpec.seq (p₁ := a.prog) (p₂ := b.prog) a.closed b.closed
      (a.spec (layoutLeft l) g) fun s hs => ?_
    refine @FragmentSpec.weaken _ (layoutRight l) _
      (fun s' => a.post (layoutLeft l) g s s' ∧ a.clobbers.Agree s s') _ _
      (b.spec (layoutRight l) g)
      (fun s' ⟨hp, ha⟩ => h l g s s' hs hp ha) ?_
    rintro s' s'' ⟨hp, ha⟩ ⟨hq, hb⟩
    exact ⟨⟨s', hp, ha, hq⟩, ha.trans hb⟩

/-- `seq` when `b`'s precondition needs, besides `a`'s postcondition, a fact `F` that holds
before `a` and reads only state (`d`) that `a` does not clobber. -/
def seqFrame (a b : Verified G) (d : Clobbers) (F : G → MachineData → Prop)
    (hd : d.disjoint a.clobbers = true) (hF : ∀ g, ReadsOnly d (F g))
    (hpre : ∀ l g s, a.pre l g s → F g s)
    (h : ∀ (l : WellFormedLayout (a.prog ++ b.prog)) g s s',
      a.pre (layoutLeft l) g s → a.post (layoutLeft l) g s s' → F g s' →
        b.pre (layoutRight l) g s') : Verified G :=
  seq a b fun l g s s' hs hp ha => h l g s s' hs hp (Clobbers.frame hd (hF g) ha (hpre _ g s hs))

/-- Strengthen the precondition, weaken the postcondition, enlarge the clobbers. -/
def weaken (a : Verified G) (pre : WellFormedLayout a.prog → G → MachineData → Prop)
    (post : WellFormedLayout a.prog → G → MachineData → MachineData → Prop) (c : Clobbers)
    (hpre : ∀ l g s, pre l g s → a.pre l g s)
    (hpost : ∀ l g s s', pre l g s → a.post l g s s' → post l g s s') (hc : a.clobbers.Sub c) :
    Verified G where
  prog := a.prog
  cfi := a.cfi
  clobbers := c
  pre := pre
  post := post
  closed := a.closed
  spec l g := FragmentSpec.weaken (a.spec l g) (hpre l g)
    fun s s' hs ⟨hp, ha⟩ => ⟨hpost l g s s' hs hp, ha.mono hc⟩

/-- Change the ghost type along `f`. -/
def comap (a : Verified G) (f : G' → G) : Verified G' where
  toFragment := a.toFragment
  pre l g := a.pre l (f g)
  post l g := a.post l (f g)
  closed := a.closed
  spec l g := a.spec l (f g)

end Verified

end LeanX86Asm
