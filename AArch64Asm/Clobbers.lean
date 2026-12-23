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

`Clobbers` names the parts of Kraken's AArch64 `MachineData`, other than the known bytes of
memory, that a fragment may change: general-purpose registers (`x0`–`x30`, Kraken's `XReg`), the
stack pointer, which is not an `XReg` and has a flag of its own (`sp`), the condition flags
NZCV, the local exclusive monitor (`excl`, milestone 20) and the UNKNOWN bytes (`unknown`).
`Agree c s s'` says that everything else outside the known bytes and the program counter is as
before: the other registers, `sp` unless `c.sp`, NZCV unless `c.nzcv`, the monitor unless
`c.excl`, the UNKNOWN bytes unless `c.unknown`, and the pointer-authentication state (`pauth`)
and `TPIDR_EL0`, which no fragment changes. Milestone 18 adds the vector registers.

**Memory is framed in two halves.** The known bytes (`dmem`) are framed by separation: a
contract's footprint is a separation assertion over `dmem`, and its frame `R` keeps every other
known byte. Separation over `dmem` cannot see the UNKNOWN bytes (`unknownMem`, the bytes a
mismatched store-exclusive left UNKNOWN), so the clobber set frames them: a fragment that does
not declare `unknown` leaves the whole UNKNOWN map as it was. A store writes its bytes to `dmem`
and erases them from `unknownMem` (Kraken's `MachineData.write`), so a fragment whose stores all
hit bytes of its footprint that are not UNKNOWN (`AArch64Asm.Known`, in `AArch64Asm.Step`) changes
no UNKNOWN byte.

`machine` is the AArch64 instance of `VerifiedAsm.Machine`, for every PAC algorithm (Kraken's
`PACFunction`, an instance argument): Kraken's AArch64 `step1` with the empty resolver, the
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
  /-- The local exclusive monitor (`MachineData.excl`), which a load-exclusive marks and a
  store-exclusive or `clrex` opens. -/
  excl : Bool := false
  /-- The UNKNOWN bytes (`MachineData.unknownMem`), which a mismatched store-exclusive adds and a
  store to them removes. -/
  unknown : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace Clobbers

instance : Union Clobbers where
  union a b :=
    ⟨a.xregs ++ b.xregs, a.sp || b.sp, a.nzcv || b.nzcv, a.excl || b.excl, a.unknown || b.unknown⟩

@[simp] theorem union_xregs (a b : Clobbers) : (a ∪ b).xregs = a.xregs ++ b.xregs := rfl
@[simp] theorem union_sp (a b : Clobbers) : (a ∪ b).sp = (a.sp || b.sp) := rfl
@[simp] theorem union_nzcv (a b : Clobbers) : (a ∪ b).nzcv = (a.nzcv || b.nzcv) := rfl
@[simp] theorem union_excl (a b : Clobbers) : (a ∪ b).excl = (a.excl || b.excl) := rfl
@[simp] theorem union_unknown (a b : Clobbers) : (a ∪ b).unknown = (a.unknown || b.unknown) := rfl

/-- `s'` is `s` outside `c` (the known bytes and the program counter aside). -/
def Agree (c : Clobbers) (s s' : MachineData) : Prop :=
  (∀ r, r ∉ c.xregs → s'.regs.getXReg r = s.regs.getXReg r) ∧
  (c.sp = false → s'.regs.SP = s.regs.SP) ∧
  (c.nzcv = false → s'.status = s.status) ∧
  (c.excl = false → s'.excl = s.excl) ∧
  (c.unknown = false → s'.unknownMem = s.unknownMem) ∧
  s'.pauth = s.pauth ∧ s'.tpidrEL0 = s.tpidrEL0

theorem Agree.refl (c : Clobbers) (s : MachineData) : c.Agree s s :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

theorem Agree.trans {a b : Clobbers} {s s' s'' : MachineData} (h₁ : a.Agree s s')
    (h₂ : b.Agree s' s'') : (a ∪ b).Agree s s'' := by
  obtain ⟨g₁, p₁, f₁, e₁, u₁, a₁, t₁⟩ := h₁
  obtain ⟨g₂, p₂, f₂, e₂, u₂, a₂, t₂⟩ := h₂
  refine ⟨fun r hr => ?_, fun hp => ?_, fun hf => ?_, fun he => ?_, fun hu => ?_, a₂.trans a₁,
    t₂.trans t₁⟩
  · simp only [union_xregs, List.mem_append, not_or] at hr
    exact (g₂ r hr.2).trans (g₁ r hr.1)
  · simp only [union_sp, Bool.or_eq_false_iff] at hp
    exact (p₂ hp.2).trans (p₁ hp.1)
  · simp only [union_nzcv, Bool.or_eq_false_iff] at hf
    exact (f₂ hf.2).trans (f₁ hf.1)
  · simp only [union_excl, Bool.or_eq_false_iff] at he
    exact (e₂ he.2).trans (e₁ he.1)
  · simp only [union_unknown, Bool.or_eq_false_iff] at hu
    exact (u₂ hu.2).trans (u₁ hu.1)

/-- `a` names no more than `b`. -/
def Sub (a b : Clobbers) : Prop :=
  (∀ r ∈ a.xregs, r ∈ b.xregs) ∧ (a.sp = true → b.sp = true) ∧ (a.nzcv = true → b.nzcv = true) ∧
    (a.excl = true → b.excl = true) ∧ (a.unknown = true → b.unknown = true)

/-- A union names everything its left operand does. Proved field-uniformly, so that it does not
depend on how many kinds of state `Clobbers` has. -/
theorem sub_union_left (a b : Clobbers) : a.Sub (a ∪ b) := by
  cases a; cases b
  simp +contextual [Sub, Union.union]

theorem Agree.mono {a b : Clobbers} (hab : a.Sub b) {s s' : MachineData} (h : a.Agree s s') :
    b.Agree s s' := by
  obtain ⟨g, p, f, e, u, au, t⟩ := h
  obtain ⟨hg, hp, hf, he, hu⟩ := hab
  refine ⟨fun r hr => g r fun h => hr (hg r h), fun h => p ?_, fun h => f ?_, fun h => e ?_,
    fun h => u ?_, au, t⟩
  · cases ha : a.sp
    · rfl
    · simp [hp ha] at h
  · cases ha : a.nzcv
    · rfl
    · simp [hf ha] at h
  · cases ha : a.excl
    · rfl
    · simp [he ha] at h
  · cases ha : a.unknown
    · rfl
    · simp [hu ha] at h

/-! ### Updates a clobber set allows -/

/-- A write to a clobbered register. -/
theorem Agree.setXReg {c : Clobbers} {s s' : MachineData} {r : XReg} (h : c.Agree s s')
    (hr : r ∈ c.xregs) (v : BitVec 64) : c.Agree s { s' with regs := s'.regs.setXReg r v } := by
  obtain ⟨g, p, f, e, u, a, t⟩ := h
  refine ⟨fun r' hr' => ?_, fun h => ?_, f, e, u, a, t⟩
  · have hne : r' ≠ r := fun h => hr' (h ▸ hr)
    show (s'.regs.setXReg r v).getXReg r' = _
    rw [← g r' hr']
    cases r <;> cases r' <;> first | exact absurd rfl hne | rfl
  · show (s'.regs.setXReg r v).SP = _
    rw [← p h]
    cases r <;> rfl

/-- A write to the flags, when clobbered. -/
theorem Agree.status {c : Clobbers} {s s' : MachineData} (h : c.Agree s s') (hc : c.nzcv = true)
    (f : StatusFlags) : c.Agree s { s' with status := f } := by
  obtain ⟨g, p, _, e, u, a, t⟩ := h
  exact ⟨g, p, fun h => absurd hc (by simp [h]), e, u, a, t⟩

/-- A change of the exclusive monitor, when clobbered. -/
theorem Agree.excl {c : Clobbers} {s s' : MachineData} (h : c.Agree s s') (hc : c.excl = true)
    (m : Monitor) : c.Agree s { s' with excl := m } := by
  obtain ⟨g, p, f, _, u, a, t⟩ := h
  exact ⟨g, p, f, fun h => absurd hc (by simp [h]), u, a, t⟩

/-- Known memory is the contracts', not `Agree`'s. -/
theorem Agree.dmem {c : Clobbers} {s s' : MachineData} (h : c.Agree s s') (m : DataMem) :
    c.Agree s { s' with dmem := m } := h

/-- `s` and `s'` agree on what `d` names, and on the pointer-authentication state and
`TPIDR_EL0`. -/
def AgreeOn (d : Clobbers) (s s' : MachineData) : Prop :=
  (∀ r ∈ d.xregs, s'.regs.getXReg r = s.regs.getXReg r) ∧
  (d.sp = true → s'.regs.SP = s.regs.SP) ∧
  (d.nzcv = true → s'.status = s.status) ∧
  (d.excl = true → s'.excl = s.excl) ∧
  (d.unknown = true → s'.unknownMem = s.unknownMem) ∧
  s'.pauth = s.pauth ∧ s'.tpidrEL0 = s.tpidrEL0

/-- Nothing named by both. Decidable, for concrete clobber sets. -/
def disjoint (d c : Clobbers) : Bool :=
  d.xregs.all (fun r => decide (∀ x ∈ c.xregs, x ≠ r)) && !(d.sp && c.sp) && !(d.nzcv && c.nzcv) &&
    !(d.excl && c.excl) && !(d.unknown && c.unknown)

theorem agreeOn_of_agree {d c : Clobbers} (h : d.disjoint c = true) {s s' : MachineData}
    (ha : c.Agree s s') : d.AgreeOn s s' := by
  simp only [disjoint, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, Bool.and_eq_false_iff] at h
  obtain ⟨⟨⟨⟨hg, hp⟩, hf⟩, he⟩, hu⟩ := h
  obtain ⟨g, p, f, e, u, au, t⟩ := ha
  refine ⟨fun r hr => g r fun hm => hg r hr r hm rfl, fun h => p ?_, fun h => f ?_, fun h => e ?_,
    fun h => u ?_, au, t⟩
  · rcases hp with hp | hp
    · simp [hp] at h
    · exact hp
  · rcases hf with hf | hf
    · simp [hf] at h
    · exact hf
  · rcases he with he | he
    · simp [he] at h
    · exact he
  · rcases hu with hu | hu
    · simp [hu] at h
    · exact hu

/-- `F` reads only what `d` names, and the pointer-authentication state and `TPIDR_EL0`, which
every fragment keeps (so `ReadsOnly {} F` may depend on them): it is not about the known bytes,
and it is preserved whenever those agree. -/
def ReadsOnly (d : Clobbers) (F : MachineData → Prop) : Prop :=
  ∀ s s', d.AgreeOn s s' → F s → F s'

/-- **The frame rule for registers.** A fact reading only state disjoint from a fragment's
clobbers survives the fragment. -/
theorem frame {c d : Clobbers} {F : MachineData → Prop} (hd : d.disjoint c = true)
    (hF : d.ReadsOnly F) {s s' : MachineData} (ha : c.Agree s s') (h : F s) : F s' :=
  hF s s' (agreeOn_of_agree hd ha) h

end Clobbers

/-! ## Memory -/

/-- **The memory of a state**: its known bytes (`dmem`) and the bytes whose values are UNKNOWN
(`unknownMem`, after a mismatched store-exclusive). A contract that memory is unchanged says
`memory s' = memory s`, so that it covers every part of Kraken's memory at once. -/
def memory (s : MachineData) : DataMem × DataMem := (s.dmem, s.unknownMem)

theorem memory_eq_iff {s s' : MachineData} :
    memory s' = memory s ↔ s'.dmem = s.dmem ∧ s'.unknownMem = s.unknownMem := by
  simp [memory]

/-- Unchanged memory has unchanged known bytes. -/
theorem dmem_of_memory {s s' : MachineData} (h : memory s' = memory s) : s'.dmem = s.dmem :=
  congrArg Prod.fst h

/-- Unchanged memory has unchanged UNKNOWN bytes. -/
theorem unknownMem_of_memory {s s' : MachineData} (h : memory s' = memory s) :
    s'.unknownMem = s.unknownMem :=
  congrArg Prod.snd h

/-- **Kraken's invariant on the two maps**: no byte is both known and UNKNOWN. Every step keeps
it (a store makes its bytes known and erases them from `unknownMem`; a mismatched store-exclusive
moves its bytes from `dmem` to `unknownMem`). -/
def MemApart (s : MachineData) : Prop := ∀ a, a ∈ s.unknownMem → a ∉ s.dmem

/-- The AArch64 machine at the PAC algorithm of the `PACFunction` instance: Kraken's AArch64
semantics with the empty resolver (`SymbolResolver.empty`: an unlinked run resolves no relocation
operator), with `Clobbers`. -/
abbrev machine [PACFunction] : Machine where
  A := aarch64
  Data := MachineData
  step := @step1 _ SymbolResolver.empty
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
  lift_left p₁ p₂ l hc post init h :=
    @Eventually.append_left _ SymbolResolver.empty p₁ p₂ l hc post init h
  lift_right p₁ p₂ l hc post init h :=
    @Eventually.append_right _ SymbolResolver.empty p₁ p₂ l hc post init h

/-- An AArch64 fragment with a proved contract (`VerifiedAsm.Verified`), as x86-64's
`X86Asm.Verified`. Its operations (`seq`, `seqFrame`, `weaken`, `comap`) are the core's. -/
abbrev Verified [PACFunction] (G : Type) := VerifiedAsm.Verified machine G

end AArch64Asm
