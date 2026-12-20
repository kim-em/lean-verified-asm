/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.AArch64.OmniSemantics
public import AArch64Asm.Program.AArch64
public import VerifiedAsm.Verified

/-!
# AArch64 clobber sets, and the AArch64 machine

`Clobbers` names the parts of Kraken's AArch64 `MachineData`, other than memory, that a fragment
may change: general-purpose registers (`x0`–`x30`, Kraken's `XReg`), the stack pointer, which
is not an `XReg` and has a flag of its own (`sp`), and the condition flags NZCV. `Agree c s s'`
says that everything else outside memory and the program counter is as before: the other
registers, `sp` unless `c.sp`, NZCV unless `c.nzcv`, and the pointer-authentication state
(`pauth`) and `TPIDR_EL0`, which no fragment changes. Milestone 18 adds the vector registers.

`machine` is the AArch64 instance of `VerifiedAsm.Machine`: Kraken's AArch64 `step1`, the
directives' used labels, these clobber sets, and Kraken's `Eventually.append_left`/
`append_right` as the lift laws. `VerifiedAsm.Verified machine G` is an AArch64 verified
fragment.
-/

open Kraken.AArch64

@[expose] public section

namespace AArch64Asm

open VerifiedAsm

/-- The parts of the machine state (other than memory and the program counter) a fragment may
change. Every field defaults to nothing, so `{}` is the empty set (a fragment's default
clobbers). -/
structure Clobbers where
  /-- General-purpose registers. -/
  xregs : List XReg := []
  /-- The stack pointer. -/
  sp : Bool := false
  /-- The condition flags N, Z, C and V. -/
  nzcv : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace Clobbers

instance : Union Clobbers where
  union a b := ⟨a.xregs ++ b.xregs, a.sp || b.sp, a.nzcv || b.nzcv⟩

@[simp] theorem union_xregs (a b : Clobbers) : (a ∪ b).xregs = a.xregs ++ b.xregs := rfl
@[simp] theorem union_sp (a b : Clobbers) : (a ∪ b).sp = (a.sp || b.sp) := rfl
@[simp] theorem union_nzcv (a b : Clobbers) : (a ∪ b).nzcv = (a.nzcv || b.nzcv) := rfl

/-- `s'` is `s` outside `c` (memory and the program counter aside). -/
def Agree (c : Clobbers) (s s' : MachineData) : Prop :=
  (∀ r, r ∉ c.xregs → s'.regs.getXReg r = s.regs.getXReg r) ∧
  (c.sp = false → s'.regs.SP = s.regs.SP) ∧
  (c.nzcv = false → s'.status = s.status) ∧
  s'.pauth = s.pauth ∧ s'.tpidrEL0 = s.tpidrEL0

theorem Agree.refl (c : Clobbers) (s : MachineData) : c.Agree s s :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

theorem Agree.trans {a b : Clobbers} {s s' s'' : MachineData} (h₁ : a.Agree s s')
    (h₂ : b.Agree s' s'') : (a ∪ b).Agree s s'' := by
  obtain ⟨g₁, p₁, f₁, a₁, t₁⟩ := h₁
  obtain ⟨g₂, p₂, f₂, a₂, t₂⟩ := h₂
  refine ⟨fun r hr => ?_, fun hp => ?_, fun hf => ?_, a₂.trans a₁, t₂.trans t₁⟩
  · simp only [union_xregs, List.mem_append, not_or] at hr
    exact (g₂ r hr.2).trans (g₁ r hr.1)
  · simp only [union_sp, Bool.or_eq_false_iff] at hp
    exact (p₂ hp.2).trans (p₁ hp.1)
  · simp only [union_nzcv, Bool.or_eq_false_iff] at hf
    exact (f₂ hf.2).trans (f₁ hf.1)

/-- `a` names no more than `b`. -/
def Sub (a b : Clobbers) : Prop :=
  (∀ r ∈ a.xregs, r ∈ b.xregs) ∧ (a.sp = true → b.sp = true) ∧ (a.nzcv = true → b.nzcv = true)

/-- A union names everything its left operand does. Proved field-uniformly, so that it does not
depend on how many kinds of state `Clobbers` has. -/
theorem sub_union_left (a b : Clobbers) : a.Sub (a ∪ b) := by
  cases a; cases b
  simp +contextual [Sub, Union.union]

theorem Agree.mono {a b : Clobbers} (hab : a.Sub b) {s s' : MachineData} (h : a.Agree s s') :
    b.Agree s s' := by
  obtain ⟨g, p, f, au, t⟩ := h
  obtain ⟨hg, hp, hf⟩ := hab
  refine ⟨fun r hr => g r fun h => hr (hg r h), fun h => p ?_, fun h => f ?_, au, t⟩
  · cases ha : a.sp
    · rfl
    · simp [hp ha] at h
  · cases ha : a.nzcv
    · rfl
    · simp [hf ha] at h

/-- `s` and `s'` agree on what `d` names, and on the pointer-authentication state and
`TPIDR_EL0`. -/
def AgreeOn (d : Clobbers) (s s' : MachineData) : Prop :=
  (∀ r ∈ d.xregs, s'.regs.getXReg r = s.regs.getXReg r) ∧
  (d.sp = true → s'.regs.SP = s.regs.SP) ∧
  (d.nzcv = true → s'.status = s.status) ∧
  s'.pauth = s.pauth ∧ s'.tpidrEL0 = s.tpidrEL0

/-- Nothing named by both. Decidable, for concrete clobber sets. -/
def disjoint (d c : Clobbers) : Bool :=
  d.xregs.all (fun r => decide (∀ x ∈ c.xregs, x ≠ r)) && !(d.sp && c.sp) && !(d.nzcv && c.nzcv)

theorem agreeOn_of_agree {d c : Clobbers} (h : d.disjoint c = true) {s s' : MachineData}
    (ha : c.Agree s s') : d.AgreeOn s s' := by
  simp only [disjoint, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, Bool.and_eq_false_iff] at h
  obtain ⟨⟨hg, hp⟩, hf⟩ := h
  obtain ⟨g, p, f, au, t⟩ := ha
  refine ⟨fun r hr => g r fun hm => hg r hr r hm rfl, fun h => p ?_, fun h => f ?_, au, t⟩
  · rcases hp with hp | hp
    · simp [hp] at h
    · exact hp
  · rcases hf with hf | hf
    · simp [hf] at h
    · exact hf

/-- `F` reads only what `d` names, and the pointer-authentication state and `TPIDR_EL0`, which
every fragment keeps (so `ReadsOnly {} F` may depend on them): it is not about memory, and it
is preserved whenever those agree. -/
def ReadsOnly (d : Clobbers) (F : MachineData → Prop) : Prop :=
  ∀ s s', d.AgreeOn s s' → F s → F s'

/-- **The frame rule for registers.** A fact reading only state disjoint from a fragment's
clobbers survives the fragment. -/
theorem frame {c d : Clobbers} {F : MachineData → Prop} (hd : d.disjoint c = true)
    (hF : d.ReadsOnly F) {s s' : MachineData} (ha : c.Agree s s') (h : F s) : F s' :=
  hF s s' (agreeOn_of_agree hd ha) h

end Clobbers

/-- The AArch64 machine: Kraken's AArch64 semantics, with `Clobbers`. -/
abbrev machine : Machine where
  A := aarch64
  Data := MachineData
  step := step1
  usedLabels := Directive.usedLabels
  Clob := Clobbers
  instUnion := inferInstance
  Agree := Clobbers.Agree
  Sub := Clobbers.Sub
  disjoint := Clobbers.disjoint
  ReadsOnly := Clobbers.ReadsOnly
  agree_refl := Clobbers.Agree.refl
  agree_trans := Clobbers.Agree.trans
  agree_mono := Clobbers.Agree.mono
  frame := Clobbers.frame
  lift_left p₁ p₂ l hc post init h := @Eventually.append_left p₁ p₂ l hc post init h
  lift_right p₁ p₂ l hc post init h := @Eventually.append_right p₁ p₂ l hc post init h

/-- An AArch64 fragment with a proved contract (`VerifiedAsm.Verified`), as x86-64's
`X86Asm.Verified`. Its operations (`seq`, `seqFrame`, `weaken`, `comap`) are the core's. -/
abbrev Verified (G : Type) := VerifiedAsm.Verified machine G

end AArch64Asm
