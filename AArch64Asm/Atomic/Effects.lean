/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.Macros
public import AArch64Asm.Atomic.CodeStep
public import AArch64Asm.Atomic.EffectsCheck
public import AArch64Asm.Atomic.Roster
import all Kraken.Mem

/-!
# The atomic blocks' writes, over raw effects (milestone 20, step 20.22)

Every inline atomic block, on every logged prefix of its run and at every exit, over Kraken's
raw effect trees (`VerifiedAsm.Writes`):

* **The traversal** (`analyze_sound`): by Floyd induction over `ReachW`, every state the
  block's run reaches from its entry is abstracted by a state of the analyzer's certificate
  (`Closed`), at its line (`Ctx.Gamma`) or inside the macro it starts (`InMacro`). Labels take
  no step (`skip`); a line steps by its soundness lemma (`ok_line`), a macro by its own
  (`macro_enter`, `macro_step`), and `Closed` keeps every successor in the certificate.
* **For any context** (`prefix_ok`, `exit_ok`): every performed write, and every write the next
  step's raw paths require, is allowed (`Allowed`: in the object or the slot); the state agrees
  with the entry outside the clobbers and outside the object and the slot (`MemFrame`); and at
  the end, an exit of the certificate refines one of the matrix's (`AExit.Holds`).
* **For a valid request** (`block_prefix`, `block_exits`): its code is its key's shape
  (`prog_eq`), its key is in the roster, so `EffectsCheck`'s kernel checks give the certificate,
  the matrix and the register side conditions (`spec_row`), and its validity and precondition
  (`RowPre`) give the premises (`hyp_of`).

The exact counts and orders are Kraken's sequential model's; docs/ASM-aarch64.md, "Note for step
20.22 (the write matrix, proved)", says what carries to hardware.
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Writes VerifiedAsm.Atomic
open Std.ExtHashMap

@[expose] public section

namespace AArch64Asm.Atomic.Effects

open Mapping RawStep AArch64Asm.Interp Ctx

/-! ## The rendered shape -/

theorem renderLine_instr {ρ : RoleRegs} {L' : Labels} {l : Line} (h : l.isLabel = false) :
    ∃ i, renderLine ρ L' l = .instr i := by
  cases l <;> (try cases h) <;> simp only [renderLine] <;> (try split) <;> exact ⟨_, rfl⟩

/-! ## The certificate -/

theorem closed_entry {cfg : Cfg} {sh : Shape} {S : List AState} (h : Closed cfg sh S = true) :
    entry ∈ S := by
  simp only [Closed, Bool.and_eq_true, List.contains_iff_mem] at h
  exact h.1

theorem closed_steps {cfg : Cfg} {sh : Shape} {S : List AState} (h : Closed cfg sh S = true) :
    StepClosed cfg sh S = true := by
  simp only [Closed, Bool.and_eq_true] at h
  exact h.2

theorem closed_step {cfg : Cfg} {sh : Shape} {S : List AState} (h : StepClosed cfg sh S = true)
    {a : AState} (ha : a ∈ S) (hne : a.pc ≠ sh.length) :
    ∃ succs, step cfg sh a = some succs ∧ ∀ b ∈ succs, b ∈ S := by
  simp only [StepClosed, List.all_eq_true] at h
  have := h a ha
  have hae : Mapping.atEnd sh a = false := by simp [Mapping.atEnd, hne]
  rw [hae, Bool.false_or] at this
  split at this
  · rename_i succs hs
    simp only [List.all_eq_true, List.contains_iff_mem] at this
    exact ⟨succs, hs, this⟩
  · cases this

/-- A macro starts at an instruction. -/
theorem macroAt_line {cfg : Cfg} {sh : Shape} {pc : Nat} {m : Macro}
    (h : macroAt cfg sh pc = some m) : ∃ l, sh[pc]? = some l ∧ l.isLabel = false := by
  cases m with
  | casHead => obtain ⟨_, _, _, _, _, _, h0, _⟩ := macroAt_casHead h; exact ⟨_, h0, rfl⟩
  | caspHead16 => obtain ⟨_, _, _, _, _, h0, _⟩ := macroAt_caspHead16 h; exact ⟨_, h0, rfl⟩
  | caspLoop =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h0, _⟩ := macroAt_caspLoop h; exact ⟨_, h0, rfl⟩

/-! ## The traversal -/

section Traversal

variable {X : Ctx} {L' : Mapping.Labels} [lay : WellFormedLayout (render X.sh X.ρ L')]
  {R : SymbolResolver} {S : List AState}

/-- The rendered block's line addresses. -/
abbrev Ctx.addr (X : Ctx) (L' : Mapping.Labels) [Kraken.Layout (render X.sh X.ρ L')] :
    Nat → Int64 :=
  (render X.sh X.ρ L').toExecutable.addrOf

/-- The rendered block's executable, under the resolver `R`. -/
abbrev Ctx.exe (X : Ctx) (L' : Mapping.Labels) [Kraken.Layout (render X.sh X.ρ L')]
    (R : SymbolResolver) : Kraken.AArch64.Executable :=
  Executable.withResolver (render X.sh X.ρ L').toExecutable R

/-- The end of the block. -/
abbrev Ctx.atEnd (X : Ctx) (L' : Mapping.Labels) [Kraken.Layout (render X.sh X.ρ L')]
    (st : MachineState) : Prop :=
  st.pc = X.addr L' X.sh.length

omit lay in
theorem render_getElem? {i : Nat} {l : Line} (h : X.sh[i]? = some l) :
    (render X.sh X.ρ L')[i]? = some (renderLine X.ρ L' l) := by
  simp [render, h]

theorem labels_ok :
    ∀ t i, labelAt X.sh t = some i →
      @Kraken.Labels.label! (render X.sh X.ρ L').toExecutable.labels (L' t) = X.addr L' i := by
  intro t i h
  unfold labelAt at h
  obtain ⟨hi, he, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  have hl : X.sh[i]? = some (.label t) := by
    rw [List.getElem?_eq_getElem hi]; simpa using he
  exact label!_eq_addrOf (render_getElem? hl)

theorem addr_label {i : Nat} {t : Lbl} (h : X.sh[i]? = some (.label t)) :
    X.addr L' (i + 1) = X.addr L' i := by
  have hr := render_getElem? (L' := L') h
  have hlt : i < (render X.sh X.ρ L').length := (List.getElem?_eq_some_iff.mp hr).1
  exact addrOf_succ_of_size_zero hlt (by simp only [Kraken.Layout.size, hr, renderLine])

theorem size_pos {i : Nat} {l : Line} (h : X.sh[i]? = some l) (hnl : l.isLabel = false) :
    0 < lay.size i := by
  obtain ⟨ins, hins⟩ := renderLine_instr (ρ := X.ρ) (L' := L') hnl
  have hr := render_getElem? (L' := L') h
  rw [hins] at hr
  exact size_pos_of_instr hr

theorem addr_ne_end {i : Nat} {l : Line} (h : X.sh[i]? = some l) (hnl : l.isLabel = false) :
    X.addr L' i ≠ X.addr L' X.sh.length := by
  have := addrOf_ne_end (render_getElem? (L' := L') h) (size_pos h hnl)
  have hlen : (render X.sh X.ρ L').length = X.sh.length := by simp [render]
  rw [hlen] at this
  exact this

/-- **A line's step** is its rendering's interpretation (L3). -/
theorem eff_line {i : Nat} {l : Line} (h : X.sh[i]? = some l) (hnl : l.isLabel = false)
    (d : MachineData) :
    EffectMachine.eff (M := machine) (X.exe L' R) ⟨d, X.addr L' i⟩ =
      Tl X (render X.sh X.ρ L').toExecutable.labels R L' (X.addr L') l d
        ⟨X.addr L' i, X.addr L' (i + 1)⟩ i :=
  effOf_at_withResolver R (render_getElem? h) (size_pos h hnl) d

/-- **The traversal's invariant**: every performed write so far is allowed, and the state is
abstracted by a certificate state, at its line or inside the macro it starts. -/
def Ctx.Inv (X : Ctx) (addr : Nat → Int64) (S : List AState) (log : List Span)
    (t : MachineState) : Prop :=
  (∀ sp ∈ log, X.Allowed sp) ∧ ∃ a ∈ S, X.Gamma addr a log t ∨
    ∃ m j, macroAt X.cfg X.sh a.pc = some m ∧ X.InMacro addr a m j log t

/-- **Labels take no step**: a certificate state at a label moves to the next line at the same
address, until an instruction or the end. -/
theorem skip (hS : StepClosed X.cfg X.sh S = true) :
    ∀ n (a : AState), X.sh.length - a.pc = n → a ∈ S → ∀ {log t}, X.Gamma (X.addr L') a log t →
      ∃ a' ∈ S, X.Gamma (X.addr L') a' log t ∧
        (a'.pc = X.sh.length ∨ ∃ l, X.sh[a'.pc]? = some l ∧ l.isLabel = false) := by
  intro n
  induction n with
  | zero =>
    intro a hn ha log t hγ
    exact ⟨a, ha, hγ, .inl (by have := hγ.pc_le; omega)⟩
  | succ n ih =>
    intro a hn ha log t hγ
    have hlt : a.pc < X.sh.length := by omega
    obtain ⟨l, hl⟩ : ∃ l, X.sh[a.pc]? = some l := ⟨_, List.getElem?_eq_getElem hlt⟩
    cases hlab : l.isLabel
    · exact ⟨a, ha, hγ, .inr ⟨l, hl, hlab⟩⟩
    obtain ⟨lb, rfl⟩ : ∃ lb, l = .label lb := by cases l <;> first | exact ⟨_, rfl⟩ | cases hlab
    obtain ⟨succs, hs, hsS⟩ := closed_step hS ha (by omega)
    have hm : macroAt X.cfg X.sh a.pc = none := by
      cases h : macroAt X.cfg X.sh a.pc with
      | none => rfl
      | some m =>
        obtain ⟨l', hl', hnl⟩ := macroAt_line h
        rw [hl] at hl'; cases hl'; cases hnl
    simp only [Mapping.step, hm, hl, lineStep] at hs
    cases hs
    have hγ' : X.Gamma (X.addr L') { a.clob (.label lb) with pc := a.pc + 1 } log t := by
      obtain ⟨d, pc⟩ := t
      obtain rfl : pc = X.addr L' a.pc := hγ.pc
      rw [← addr_label (L' := L') hl]
      exact hγ.goto (by omega) rfl rfl rfl (by simp [AState.clob, Line.writes])
        (by simp [AState.clob, Line.writes]) (by simpa [AState.clob, Line.setsFlags] using hγ.z)
    exact ih _ (by simp; omega) (hsS _ (by simp)) hγ'

theorem Inv.log {addr : Nat → Int64} {log : List Span} {t : MachineState}
    (h : X.Inv addr S log t) : ∀ sp ∈ log, X.Allowed sp := h.1

theorem allowed_append {log : List Span} {ns : List Node} (hl : ∀ sp ∈ log, X.Allowed sp)
    (hr : ∀ sp ∈ required ns, X.Allowed sp) : ∀ sp ∈ log ++ performed ns, X.Allowed sp := by
  intro sp h
  rcases List.mem_append.mp h with h | h
  · exact hl sp h
  · exact hr sp (performed_sub_required ns sp h)

/-- **One step keeps the invariant**, and every write its raw path requires is allowed. -/
theorem inv_step (H : X.Hyp) (hS : StepClosed X.cfg X.sh S = true) {log : List Span}
    {st : MachineState} (hI : X.Inv (X.addr L') S log st) (hns : ¬ X.atEnd L' st) {ns : List Node}
    {o : Outcome MachineData}
    (hp : Writes.Path (EffectMachine.eff (M := machine) (X.exe L' R) st) ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' → X.Inv (X.addr L') S (log ++ performed ns) t' := by
  obtain ⟨hlog, a, ha, hI⟩ := hI
  have hlab := labels_ok (X := X) (L' := L')
  rcases hI with hγ | ⟨m, j, hm, hI⟩
  · obtain ⟨a', ha', hγ', hend⟩ := skip hS _ a rfl ha hγ
    obtain ⟨d, pc⟩ := st
    obtain rfl : pc = X.addr L' a'.pc := hγ'.pc
    rcases hend with hend | ⟨l, hl, hnl⟩
    · exact absurd (by rw [hend]) hns
    rw [eff_line hl hnl] at hp
    have hne : a'.pc ≠ X.sh.length := fun h => by
      have := (List.getElem?_eq_some_iff.mp hl).1; omega
    obtain ⟨succs, hs, hsS⟩ := closed_step hS ha' hne
    cases hmc : macroAt X.cfg X.sh a'.pc with
    | some m =>
      have hR : X.sh[a'.pc + 1]? = some (.label .R) →
          X.addr L' (a'.pc + 1) = X.addr L' (a'.pc + 2) := fun h => (addr_label h).symm
      obtain ⟨hreq, hnext⟩ := macro_enter H hR hmc hγ' hl hp
      simp only [Mapping.step, hmc, Option.some.injEq] at hs
      subst hs
      refine ⟨hreq, fun t' ht' => ⟨allowed_append hlog hreq, ?_⟩⟩
      rcases hnext t' ht' with ⟨j, hj⟩ | ⟨b, hb, hγb⟩
      · exact ⟨a', ha', .inr ⟨m, j, hmc, hj⟩⟩
      · exact ⟨b, hsS b hb, .inl hγb⟩
    | none =>
      simp only [Mapping.step, hmc, hl] at hs
      obtain ⟨hreq, hnext⟩ := ok_line H hlab hγ' hl hnl hs hp
      refine ⟨hreq, fun t' ht' => ⟨allowed_append hlog hreq, ?_⟩⟩
      obtain ⟨b, hb, hγb⟩ := hnext t' ht'
      exact ⟨b, hsS b hb, .inl hγb⟩
  · obtain ⟨a', hpc, hγ'⟩ := InMacro.gamma hI
    obtain ⟨l, hl, hnl⟩ := InMacro.line hm hI
    obtain ⟨d, pc⟩ := st
    obtain rfl : pc = X.addr L' (a.pc + j) := hpc ▸ hγ'.pc
    rw [eff_line hl hnl] at hp
    have hne : a.pc ≠ X.sh.length := by
      obtain ⟨l₀, hl₀, -⟩ := macroAt_line hm
      have := (List.getElem?_eq_some_iff.mp hl₀).1; omega
    obtain ⟨succs, hs, hsS⟩ := closed_step hS ha hne
    simp only [Mapping.step, hm, Option.some.injEq] at hs
    subst hs
    obtain ⟨hreq, hnext⟩ := macro_step H hm hI hl hp
    refine ⟨hreq, fun t' ht' => ⟨allowed_append hlog hreq, ?_⟩⟩
    rcases hnext t' ht' with ⟨j, hj⟩ | ⟨b, hb, hγb⟩
    · exact ⟨a, ha, .inr ⟨m, j, hm, hj⟩⟩
    · exact ⟨b, hsS b hb, .inl hγb⟩

/-- The entry state is abstracted by the analyzer's entry. -/
theorem gamma_entry (hc : X.Cells X.s₀.dmem) :
    X.Gamma (X.addr L') entry [] ⟨X.s₀, X.addr L' 0⟩ :=
  ⟨Nat.zero_le _, rfl, rfl, Clobbers.Agree.refl _ _, hc, fun _ _ => rfl, rfl,
    fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- **The analyzer is sound** (`analyze_sound`): every logged prefix of the block's run from
its entry is abstracted by the certificate. -/
theorem analyze_sound (H : X.Hyp) (hS : Closed X.cfg X.sh S = true) (hc : X.Cells X.s₀.dmem)
    {log : List Span} {st : MachineState}
    (hr : ReachW machine (X.exe L' R) (X.atEnd L') ⟨X.s₀, X.addr L' 0⟩ log st) :
    X.Inv (X.addr L') S log st := by
  refine ReachW.induct (I := X.Inv (X.addr L') S) ?_ ?_ hr
  · exact ⟨fun _ h => (by cases h), entry, closed_entry hS, .inl (gamma_entry hc)⟩
  · intro log st ns st' hI hns hp
    exact (inv_step H (closed_steps hS) hI hns hp).2 st' rfl

/-- **The analyzer is sound from any abstracted state** (the suffix form of `analyze_sound`):
from a state the invariant holds of, for a step-closed set, every logged prefix of the run
keeps it, with the writes appended. -/
theorem analyze_from (H : X.Hyp) (hS : StepClosed X.cfg X.sh S = true) {log₁ : List Span}
    {st₁ : MachineState} (hI : X.Inv (X.addr L') S log₁ st₁) {log : List Span}
    {st : MachineState} (hr : ReachW machine (X.exe L' R) (X.atEnd L') st₁ log st) :
    X.Inv (X.addr L') S (log₁ ++ log) st := by
  refine ReachW.induct (I := fun log st => X.Inv (X.addr L') S (log₁ ++ log) st) ?_ ?_ hr
  · simpa using hI
  · intro log st ns st' hI hns hp
    simpa [List.append_assoc] using (inv_step H hS hI hns hp).2 st' rfl

/-- **At the end**, the state is abstracted by an end state of the certificate. -/
theorem Inv.exit (hS : StepClosed X.cfg X.sh S = true) {log : List Span} {st : MachineState}
    (hI : X.Inv (X.addr L') S log st) (hend : X.atEnd L' st) :
    ∃ a ∈ S, a.pc = X.sh.length ∧ X.Gamma (X.addr L') a log st := by
  obtain ⟨-, a, ha, hI⟩ := hI
  rcases hI with hγ | ⟨m, j, hm, hI⟩
  · obtain ⟨a', ha', hγ', hend'⟩ := skip hS _ a rfl ha hγ
    rcases hend' with h | ⟨l, hl, hnl⟩
    · exact ⟨a', ha', h, hγ'⟩
    · exact absurd (hγ'.pc.symm.trans hend) (addr_ne_end hl hnl)
  · obtain ⟨a', hpc, hγ'⟩ := InMacro.gamma hI
    obtain ⟨l, hl, hnl⟩ := InMacro.line hm hI
    exact absurd ((hpc ▸ hγ'.pc).symm.trans hend) (addr_ne_end hl hnl)

/-- Two instruction lines at one address are one line. -/
theorem addr_inj {i k : Nat} {l l' : Line} (hl : X.sh[i]? = some l) (hnl : l.isLabel = false)
    (hl' : X.sh[k]? = some l') (hnl' : l'.isLabel = false) (h : X.addr L' i = X.addr L' k) :
    i = k := by
  rcases Nat.lt_trichotomy i k with hik | rfl | hki
  · exact absurd h.symm (addrOf_ne_of_lt (render_getElem? hl) (size_pos hl hnl) hik)
  · rfl
  · exact absurd h (addrOf_ne_of_lt (render_getElem? hl') (size_pos hl' hnl') hki)

/-- **At an instruction line**, the invariant's abstract state is at that line, or a macro's
start `j` lines before it. -/
theorem Inv.locate (hS : StepClosed X.cfg X.sh S = true) {log : List Span} {st : MachineState}
    (hI : X.Inv (X.addr L') S log st) {i : Nat} {l : Line} (hl : X.sh[i]? = some l)
    (hnl : l.isLabel = false) (hpc : st.pc = X.addr L' i) :
    (∃ a ∈ S, a.pc = i ∧ X.Gamma (X.addr L') a log st) ∨
      ∃ a ∈ S, ∃ m j, macroAt X.cfg X.sh a.pc = some m ∧ a.pc + j = i ∧
        X.InMacro (X.addr L') a m j log st := by
  obtain ⟨-, a, ha, hI⟩ := hI
  rcases hI with hγ | ⟨m, j, hm, hI⟩
  · obtain ⟨a', ha', hγ', hend⟩ := skip hS _ a rfl ha hγ
    rcases hend with hend | ⟨l', hl', hnl'⟩
    · exact absurd (hpc.symm.trans (hγ'.pc.trans (by rw [hend]))) (addr_ne_end hl hnl)
    · exact .inl ⟨a', ha', addr_inj hl' hnl' hl hnl (hγ'.pc.symm.trans hpc), hγ'⟩
  · obtain ⟨a', hpc', hγ'⟩ := InMacro.gamma hI
    obtain ⟨l', hl', hnl'⟩ := InMacro.line hm hI
    exact .inr ⟨a, ha, m, j, hm,
      addr_inj hl' hnl' hl hnl ((hpc' ▸ hγ'.pc).symm.trans hpc), hI⟩

end Traversal

/-! ## The block's claims, for any context -/

/-- **The memory frame**: known bytes outside the object and the slot are as at entry, and the
UNKNOWN bytes are as at entry everywhere. -/
def Ctx.MemFrame (X : Ctx) (d : MachineData) : Prop :=
  X.Framed d.dmem ∧ d.unknownMem = X.s₀.unknownMem

/-- **An exit holds** of a state reached with the performed writes `log`: they are the exit's,
by role and in order; the monitor is as it says; and so are `Res` and Z where it states them. -/
def _root_.AArch64Asm.Atomic.Mapping.AExit.Holds (x : AExit) (X : Ctx) (log : List Span)
    (st : MachineState) : Prop :=
  log = x.log.map X.span ∧ X.MonOk x.mon st.data ∧ X.FlagOk (.x .Res) x.res st.data ∧
    ∀ b, x.z = some b → st.data.status.z = b

section Claims

variable {X : Ctx} {L' : Mapping.Labels} [lay : WellFormedLayout (render X.sh X.ρ L')]
  {R : SymbolResolver} {S : List AState}

theorem Ctx.Gamma.memFrame (H : X.Hyp) {addr : Nat → Int64} {a : AState} {log : List Span}
    {st : MachineState} (hγ : X.Gamma addr a log st) : X.MemFrame st.data :=
  ⟨hγ.framed, hγ.agree.2.2.2.2.1 H.unknown⟩

theorem Inv.gamma' {addr : Nat → Int64} {log : List Span} {st : MachineState}
    (hI : X.Inv addr S log st) : ∃ a, X.Gamma addr a log st := by
  obtain ⟨-, a, -, hI⟩ := hI
  rcases hI with hγ | ⟨m, j, -, hI⟩
  · exact ⟨a, hγ⟩
  · obtain ⟨a', -, hγ⟩ := InMacro.gamma hI
    exact ⟨a', hγ⟩

/-- **Every prefix**: its performed writes are allowed, the state agrees with the entry outside
the clobbers and outside the object and the slot, and every write the next step's raw paths
require is allowed. -/
theorem prefix_ok (H : X.Hyp) (hS : Closed X.cfg X.sh S = true) (hc : X.Cells X.s₀.dmem)
    {log : List Span} {st : MachineState}
    (hr : ReachW machine (X.exe L' R) (X.atEnd L') ⟨X.s₀, X.addr L' 0⟩ log st) :
    (∀ sp ∈ log, X.Allowed sp) ∧ X.c.Agree X.s₀ st.data ∧ X.MemFrame st.data ∧
      (¬ X.atEnd L' st → ∀ ns o,
        Writes.Path (EffectMachine.eff (M := machine) (X.exe L' R) st) ns o →
          ∀ sp ∈ required ns, X.Allowed sp) := by
  have hI := analyze_sound H hS hc hr
  obtain ⟨a, hγ⟩ := Inv.gamma' hI
  exact ⟨hI.1, hγ.agree, hγ.memFrame H,
    fun hns _ _ hp => (inv_step H (closed_steps hS) hI hns hp).1⟩

/-- **Every exit** holds of an exit of the certificate. -/
theorem exit_ok (H : X.Hyp) (hS : Closed X.cfg X.sh S = true) (hc : X.Cells X.s₀.dmem)
    {m : List AExit} (hm : ∀ a ∈ S, a.pc = X.sh.length → ∃ y ∈ m, (toExit a).refines y = true)
    {log : List Span} {st : MachineState}
    (hr : ReachW machine (X.exe L' R) (X.atEnd L') ⟨X.s₀, X.addr L' 0⟩ log st)
    (hend : X.atEnd L' st) : ∃ y ∈ m, y.Holds X log st := by
  obtain ⟨a, ha, hpc, hγ⟩ := Inv.exit (closed_steps hS) (analyze_sound H hS hc hr) hend
  obtain ⟨y, hy, href⟩ := hm a ha hpc
  simp only [AExit.refines, toExit, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Option.isNone_iff_eq_none] at href
  obtain ⟨⟨⟨hlog, hmon⟩, hres⟩, hz⟩ := href
  refine ⟨y, hy, hlog ▸ hγ.log, hmon ▸ hγ.mon, ?_, ?_⟩
  · rcases hres with h | h
    · rw [h]; intro _ h; cases h
    · rw [h]; exact hγ.res
  · rcases hz with h | h
    · rw [h]; intro _ h; cases h
    · rw [h]; exact hγ.z

end Claims

/-! ## Requests -/

/-- A request's configuration: its key's. -/
def cfgOfSpec (p : Path) (s : InlineSpec) : Cfg :=
  if s.narrow then cfgOf (keyOf p s) else cfg16Of (key16Of p s)

/-- A request's write matrix: its key's. -/
def rowMatrix (p : Path) (s : InlineSpec) : List AExit :=
  if s.narrow then matrix (keyOf p s) else matrix16 (key16Of p s)

/-- A request's role registers, by role: its key's. -/
def rolesListOf (p : Path) (s : InlineSpec) : List Reg :=
  if s.narrow then keyRoles (keyOf p s) else key16Roles (key16Of p s)

/-- **The context of a request's run** from `s₀`, with the caller's frame `F`. -/
abbrev ctxOf (p : Path) (s : InlineSpec) (F : DataMem → Prop) (s₀ : MachineData) : Ctx :=
  ⟨rolesOf s, cfgOfSpec p s, shapeOf p s, F, s₀, s.clobbers p⟩

/-- **A request's precondition**, for a request with an object (all but a fence): the object
untagged and aligned, and known when the code is exclusive; the slot's span untagged; memory
holding the object and the slot, framed off from `F` (`Ctx.Cells`). -/
def RowPre (p : Path) (s : InlineSpec) (F : DataMem → Prop) (s₀ : MachineData) : Prop :=
  (cfgOfSpec p s).obj = true →
    tagged (ctxOf p s F s₀).A = false ∧ Aligned (ctxOf p s F s₀).A (cfgOfSpec p s).sz.bytes ∧
    (s.exclusive p = true → Known s₀ (ctxOf p s F s₀).A (cfgOfSpec p s).sz.bytes) ∧
    ((cfgOfSpec p s).slot = true → SlotUntagged (ctxOf p s F s₀).E (cfgOfSpec p s).sz.bytes) ∧
    (ctxOf p s F s₀).Cells s₀.dmem

theorem roles_map (p : Path) (s : InlineSpec) :
    (rolesListOf p s).map (rolesOf s).get = s.roles p := by
  obtain ⟨lse, rcpc⟩ := p
  cases s
  case fetchOp _ op _ _ _ _ _ _ _ => cases lse <;> cases rcpc <;> cases op <;> rfl
  case compareExchange _ weak _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases lse <;> cases rcpc <;> cases weak <;> rfl
  case compareExchange16 weak _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases lse <;> cases rcpc <;> cases weak <;> rfl
  all_goals cases lse <;> cases rcpc <;> rfl

theorem check_sound {cfg : Cfg} {sh : Shape} {m : List AExit} (h : check cfg sh m = true) :
    ∃ S, Closed cfg sh S = true ∧
      ∀ a ∈ S, a.pc = sh.length → ∃ y ∈ m, (toExit a).refines y = true := by
  unfold check analyze certificate at h
  split at h
  · rename_i xs hxs
    split at hxs
    · rename_i S hS
      split at hxs
      · rename_i hc
        cases hxs
        refine ⟨S, hc, fun a ha hpc => ?_⟩
        simp only [Meets, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
        exact h.1 (toExit a) (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha,
          by simp [Mapping.atEnd, hpc]⟩, rfl⟩)
      · cases hxs
    · cases hxs
  · cases h

/-- **A valid request's row** is checked: its analysis meets its matrix, and its registers meet
the row's side conditions. -/
theorem spec_row {p : Path} {s : InlineSpec} (hv : s.Valid p) :
    check (cfgOfSpec p s) (shapeOf p s) (rowMatrix p s) = true ∧
      rowOk (cfgOfSpec p s) (shapeOf p s) (rolesListOf p s) = true := by
  unfold cfgOfSpec shapeOf rowMatrix rolesListOf
  cases hn : s.narrow
  · have hk := (mem_roster16 _).mpr ((legal16_key16Of p hn).trans hv.1)
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨List.all_eq_true.mp roster16Ok_eq _ hk, List.all_eq_true.mp roster16RegsOk_eq _ hk⟩
  · have hk := (mem_roster _).mpr ((legal_keyOf p hn).trans hv.1)
    simp only [ite_true]
    exact ⟨List.all_eq_true.mp rosterOk_eq _ hk, List.all_eq_true.mp rosterRegsOk_eq _ hk⟩

theorem rowOk_spec {cfg : Cfg} {sh : Shape} {rs : List Reg} (h : rowOk cfg sh rs = true) :
    (∀ r ∈ sh.roles, r ∈ rs) ∧ rs.Nodup ∧
      (cfg.obj = true → Reg.x .A ∈ sh.roles ∧ Reg.x .A ∉ sh.writes) ∧
      (cfg.slot = true → cfg.obj = true ∧ Reg.x .E ∈ sh.roles ∧ Reg.x .E ∉ sh.writes) := by
  simp only [rowOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, fun ho => ?_, fun hs => ?_⟩
  · rcases h3 with h | h
    · rw [ho] at h; cases h
    · simpa using h
  · rcases h4 with h | h
    · rw [hs] at h; cases h
    · exact ⟨h.1.1, h.1.2, by simpa using h.2⟩

theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, x, hx, _, _, _ => by cases hx
  | a :: l, h, x, hx, y, hy, hxy => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd hxy.symm (h.1 y hy)
    · exact absurd hxy (h.1 x hx)
    · exact nodup_map_inj h.2 x hx y hy hxy

theorem Shape.writes_sub_roles {sh : Shape} {r : Reg} (h : r ∈ sh.writes) : r ∈ sh.roles := by
  simp only [Shape.writes, Shape.roles, List.mem_flatMap] at *
  obtain ⟨l, hl, hr⟩ := h
  exact ⟨l, hl, Line.writes_sub_regs l r hr⟩

theorem lt_of_untagged {A : BitVec 64} (h : tagged A = false) : A.toNat < 2 ^ 56 := by
  simp only [tagged, bne_eq_false_iff_eq] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
  simp at this
  omega

theorem Size.bytes_le (z : Size) : z.bytes ≤ 16 := by
  cases z with
  | narrow w => cases w <;> decide
  | wide => decide

/-- **A valid request's premises**: from its validity and its precondition. -/
theorem hyp_of {p : Path} {s : InlineSpec} {F : DataMem → Prop} {s₀ : MachineData}
    (hv : s.Valid p) (hpre : RowPre p s F s₀) : (ctxOf p s F s₀).Hyp := by
  obtain ⟨-, hok⟩ := spec_row hv
  obtain ⟨hsub, -, hA, hE⟩ := rowOk_spec hok
  have hnd : ((rolesListOf p s).map (rolesOf s).get).Nodup := (roles_map p s) ▸ hv.2.1
  have inj : ∀ r ∈ (shapeOf p s).roles, ∀ r' ∈ (shapeOf p s).roles,
      (rolesOf s).get r = (rolesOf s).get r' → r = r' :=
    fun r hr r' hr' h => nodup_map_inj hnd r (hsub r hr) r' (hsub r' hr') h
  obtain ⟨hx, hf, he, hsp, hu⟩ := clobbers_eq p s
  have base : ∀ v, Reg.x v ∈ (shapeOf p s).roles → Reg.x v ∉ (shapeOf p s).writes →
      (rolesOf s).x v ∉ (s.clobbers p).xregs := by
    intro v hv hnw hin
    obtain ⟨r, hr, hre⟩ := List.mem_map.mp ((hx _).mp hin)
    obtain rfl := inj r (Shape.writes_sub_roles hr) (.x v) hv hre
    exact hnw hr
  refine ⟨inj, fun r hr => (hx _).mpr (List.mem_map_of_mem hr), fun h => hf.trans h,
    fun h => he.trans h, hsp, hu, fun ho => base _ (hA ho).1 (hA ho).2,
    fun hs => base _ (hE hs).2.1 (hE hs).2.2, regsOk_of_valid hv, fun ho => (hpre ho).1,
    fun ho => (hpre ho).2.1, fun ho => ?_, fun hs => ?_, fun ho hx' => (hpre ho).2.2.1 ?_,
    fun hs => (hE hs).1⟩
  · have := lt_of_untagged (hpre ho).1
    have := Size.bytes_le (ctxOf p s F s₀).z
    show _ + _ < _
    omega
  · have := (hpre (hE hs).1).2.2.2.1 hs
    have h2 : (ctxOf p s F s₀).E.toNat + (ctxOf p s F s₀).z.bytes ≤ 2 ^ 56 := this
    show _ + (ctxOf p s F s₀).z.bytes < _
    omega
  · exact he.trans hx'

/-! ## Every block -/

section Blocks

variable {R : SymbolResolver} {log : List Span} {st : MachineState}

theorem prefix_render {X : Ctx} {L' : Mapping.Labels} {S : List AState} {q : Code}
    [WellFormedLayout q] (hq : q = render X.sh X.ρ L') (H : X.Hyp)
    (hS : Closed X.cfg X.sh S = true) (hc : X.Cells X.s₀.dmem)
    (hr : ReachW machine (Executable.withResolver q.toExecutable R)
      (fun st => st.pc = q.toExecutable.addrOf q.length) ⟨X.s₀, q.toExecutable.addrOf 0⟩ log st) :
    (∀ sp ∈ log, X.Allowed sp) ∧ X.c.Agree X.s₀ st.data ∧ X.MemFrame st.data ∧
      (st.pc ≠ q.toExecutable.addrOf q.length → ∀ ns o,
        Writes.Path (EffectMachine.eff (M := machine) (Executable.withResolver q.toExecutable R) st)
          ns o → ∀ sp ∈ required ns, X.Allowed sp) := by
  subst hq
  have hlen : (render X.sh X.ρ L').length = X.sh.length := List.length_map _
  rw [hlen] at hr ⊢
  exact prefix_ok H hS hc hr

theorem exit_render {X : Ctx} {L' : Mapping.Labels} {S : List AState} {q : Code}
    [WellFormedLayout q] (hq : q = render X.sh X.ρ L') (H : X.Hyp)
    (hS : Closed X.cfg X.sh S = true) (hc : X.Cells X.s₀.dmem) {m : List AExit}
    (hm : ∀ a ∈ S, a.pc = X.sh.length → ∃ y ∈ m, (toExit a).refines y = true)
    (hr : ReachW machine (Executable.withResolver q.toExecutable R)
      (fun st => st.pc = q.toExecutable.addrOf q.length) ⟨X.s₀, q.toExecutable.addrOf 0⟩ log st)
    (hend : st.pc = q.toExecutable.addrOf q.length) : ∃ y ∈ m, y.Holds X log st := by
  subst hq
  have hlen : (render X.sh X.ρ L').length = X.sh.length := List.length_map _
  rw [hlen] at hr hend
  exact exit_ok H hS hc hm hr hend

variable {p : Path} {s : InlineSpec} {F : DataMem → Prop} {s₀ : MachineData}

/-- **Every block, on every prefix** (20.22, 3.2): for a valid request run from its entry under
its precondition, every write performed so far is in the object or the slot; the state agrees
with the entry outside the clobbers, and outside the object and the slot (`MemFrame`); and,
before the end, every write the next step's raw paths require is in the object or the slot. -/
theorem block_prefix (hv : s.Valid p) [WellFormedLayout (s.prog p)] (hpre : RowPre p s F s₀)
    (hr : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length)
      ⟨s₀, (s.prog p).toExecutable.addrOf 0⟩ log st) :
    (∀ sp ∈ log, (ctxOf p s F s₀).Allowed sp) ∧ (s.clobbers p).Agree s₀ st.data ∧
      (ctxOf p s F s₀).MemFrame st.data ∧
      (st.pc ≠ (s.prog p).toExecutable.addrOf (s.prog p).length → ∀ ns o,
        Writes.Path (EffectMachine.eff (M := machine)
          (Executable.withResolver (s.prog p).toExecutable R) st) ns o →
          ∀ sp ∈ required ns, (ctxOf p s F s₀).Allowed sp) := by
  obtain ⟨hck, -⟩ := spec_row hv
  obtain ⟨S, hS, -⟩ := check_sound hck
  exact prefix_render (X := ctxOf p s F s₀) (L' := Mapping.labelsOf s) (prog_eq hv.1)
    (hyp_of hv hpre) hS
    (fun ho => (hpre ho).2.2.2.2 ho) hr

/-- **Every block, at every exit** (20.22, 3.3): a valid request's run from its entry under its
precondition ends at an exit of its row's write matrix: its performed writes are the exit's, by
role and in order, and the monitor, and `Res` and Z where the exit states them, are as it
says. -/
theorem block_exits (hv : s.Valid p) [WellFormedLayout (s.prog p)] (hpre : RowPre p s F s₀)
    (hr : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length)
      ⟨s₀, (s.prog p).toExecutable.addrOf 0⟩ log st)
    (hend : st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length) :
    ∃ x ∈ rowMatrix p s, x.Holds (ctxOf p s F s₀) log st := by
  obtain ⟨hck, -⟩ := spec_row hv
  obtain ⟨S, hS, hm⟩ := check_sound hck
  exact exit_render (X := ctxOf p s F s₀) (L' := Mapping.labelsOf s) (prog_eq hv.1)
    (hyp_of hv hpre) hS
    (fun ho => (hpre ho).2.2.2.2 ho) hm hr hend

end Blocks

end AArch64Asm.Atomic.Effects
