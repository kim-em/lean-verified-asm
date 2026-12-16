/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.X64.OmniSemantics
public import X86Asm.Feasibility.Seq
public import X86Asm.Program.X86
public import VerifiedAsm.Verified

/-!
# Verified fragments (x86-64)

The x86-64 instance of the core's fragment framework (`VerifiedAsm.Verified`, whose module
documentation describes the design): `Clobbers`, the parts of Kraken's x86-64 state a fragment
may change, with their laws; `machine`, the x86-64 `VerifiedAsm.Machine` over Kraken's
root-namespace `step1` and `FragmentSpec`; `Fragment` and `Verified G`, the core's types at
`machine`; and the core's `FragmentSpec` lemmas restated over Kraken's x86-64 `FragmentSpec`.

* **Clobbers are explicit and checked.** `Clobbers.Agree c s s'` says every general-purpose
  register, vector register, the status flags and DF not named in `c` (and the segment bases)
  are as before. Memory is *not* covered by clobbers.
* **Fall-through contracts.** Fragments that leave by `ret` or a jump (a procedure's final
  `ret`) are specified separately (see `Frame.epilogue_spec`).
* **Label-closed.** Kraken's `Eventually.append_left`/`append_right` are the machine's lift
  laws; they need the part's used labels to be its own (`closed`); see gap 4 in
  `docs/KRAKEN.md`.
-/

open Kraken (WellFormedLayout)
open Kraken.X64

@[expose] public section

open VerifiedAsm
namespace X86Asm

/-! ## Clobbers -/

/-- The parts of the machine state (other than memory and `%rip`) a fragment may change. Every
field defaults to nothing, so `{}` is the empty set (a fragment's default clobbers). -/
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

/-- `F` reads only the registers and flags `d` names, and the segment bases, which every
fragment keeps (so `ReadsOnly {} F` may depend on them): it is not about memory, and it is
preserved whenever those agree. -/
def ReadsOnly (d : Clobbers) (F : MachineData → Prop) : Prop :=
  ∀ s s', d.AgreeOn s s' → F s → F s'

/-- **The frame rule for registers.** A fact reading only state disjoint from a fragment's
clobbers survives the fragment. -/
theorem Clobbers.frame {c d : Clobbers} {F : MachineData → Prop} (hd : d.disjoint c = true)
    (hF : ReadsOnly d F) {s s' : MachineData} (ha : c.Agree s s') (h : F s) : F s' :=
  hF s s' (agreeOn_of_agree hd ha) h

/-! ## The x86-64 machine -/

/-- The x86-64 machine: Kraken's x86-64 semantics, with `Clobbers`. -/
abbrev machine : Machine where
  A := x86_64
  Data := MachineData
  step := step1
  usedLabels := Directive.usedLabels
  Clob := Clobbers
  union a b := a ∪ b
  Agree := Clobbers.Agree
  Sub := Clobbers.Sub
  disjoint := Clobbers.disjoint
  ReadsOnly := ReadsOnly
  agree_refl := Clobbers.Agree.refl
  agree_trans := Clobbers.Agree.trans
  agree_mono := Clobbers.Agree.mono
  frame := Clobbers.frame
  lift_left p₁ p₂ l hc post init h := @Eventually.append_left p₁ p₂ l hc post init h
  lift_right p₁ p₂ l hc post init h := @Eventually.append_right p₁ p₂ l hc post init h

/-- The machine's union is `Clobbers`' own, so appending x86-64 fragments and sequencing them
as verified fragments agree on the clobbers (`VerifiedAsm.Verified.seq_toFragment`). -/
theorem machine_union (a b : Clobbers) : machine.union a b = a ∪ b := rfl

/-! ## Sequencing `FragmentSpec`s

The core's lemmas (`VerifiedAsm.FragmentSpec`) at `machine`, over Kraken's x86-64
`FragmentSpec` and `step1`. -/

/-- **Sequencing.** If `p₁` takes `P` to `Q`, and from every state `Q s` relates to (for an
initial `s` with `P s`) `p₂` reaches `R s`, then `p₁ ++ p₂` takes `P` to `R`. Each part is run at
the layout the whole induces on it, and both must be label-closed. -/
theorem FragmentSpec.seq {p₁ p₂ : _root_.Program} [l : WellFormedLayout (p₁ ++ p₂)]
    (hc₁ : p₁.usedLabels ⊆ Kraken.Program.labels p₁)
    (hc₂ : p₂.usedLabels ⊆ Kraken.Program.labels p₂)
    {P : MachineData → Prop} {Q R : MachineData → MachineData → Prop}
    (h₁ : @FragmentSpec p₁ (layoutLeft l) P Q)
    (h₂ : ∀ s, P s → @FragmentSpec p₂ (layoutRight l) (Q s) (fun _ s'' => R s s'')) :
    FragmentSpec (p₁ ++ p₂) P R :=
  VerifiedAsm.FragmentSpec.seq machine (l := l) hc₁ hc₂ h₁ h₂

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
    Eventually (step1 (p₁ ++ p₂).toExecutable) post ⟨s, (p₁ ++ p₂).toExecutable.startAddr⟩ :=
  VerifiedAsm.FragmentSpec.seq_exit machine (l := l) hc₁ hc₂ h₁ hs h₂

/-- Transport a specification along an equation of programs. -/
theorem FragmentSpec.of_eq {p q : _root_.Program} (h : p = q) {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (hq : ∀ [WellFormedLayout q], FragmentSpec q P Q) :
    ∀ [WellFormedLayout p], FragmentSpec p P Q := fun {l} =>
  @VerifiedAsm.FragmentSpec.of_eq machine p q h P Q (fun {l'} => @hq l') l

/-- The empty program does nothing. -/
theorem FragmentSpec.nil [l : WellFormedLayout ([] : _root_.Program)] (P : MachineData → Prop) :
    FragmentSpec [] P (fun s s' => s' = s) :=
  @VerifiedAsm.FragmentSpec.nil machine l P

theorem FragmentSpec.weaken {p : _root_.Program} {_ : WellFormedLayout p}
    {P P' : MachineData → Prop} {Q Q' : MachineData → MachineData → Prop}
    (h : FragmentSpec p P Q) (hP : ∀ s, P' s → P s) (hQ : ∀ s s', P' s → Q s s' → Q' s s') :
    FragmentSpec p P' Q' :=
  VerifiedAsm.FragmentSpec.weaken machine h hP hQ

/-! ## Fragments -/

/-- The code part of an x86-64 fragment: directives, CFI, clobbers. -/
abbrev Fragment := VerifiedAsm.Fragment x86_64 Clobbers

/-- An x86-64 fragment with a proved contract (`VerifiedAsm.Verified`). Its operations
(`seq`, `seqFrame`, `weaken`, `comap`) are the core's. -/
abbrev Verified (G : Type) := VerifiedAsm.Verified machine G

end X86Asm
