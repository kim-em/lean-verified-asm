/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Link.Model
public import AArch64Asm.Program.CodeModel
public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.Sep
import Kraken.Tactics
import Kraken.SeparationTactics
import AArch64Asm.StepLemmas

/-!
# Lowering: every code model computes the binding

For each reference kind, the code `CodeModel` emits under `nonPic`, `pie` and `pic`
(`CodeModel.dataAddr`, `dataLoad`, `call`, `funcAddr`; `AArch64Asm.Program.CodeModel`) computes
what the reference binds to under the link model (`LinkCore.bind`), whichever access it uses:
`adrp` and `:lo12:`, or through the GOT. The AArch64 counterpart of `X86Asm.Link.Lowering`.

**Statements.** Code is run at the start of a link unit `code ++ rest`: `rest` is the rest of the
unit, arbitrary, which defines the symbols the direct accesses reach (Kraken resolves labels only
within the program). `Runs R code rest P Q` says that from every state satisfying `P`, the unit,
linked against the resolver `R` (`Kraken.AArch64.Executable.withResolver`), runs to the end of
`code` in a state satisfying `Q`. The address and load theorems give the final state exactly:
the state before, with the destination register set (so every other register, `sp`, the flags
and memory are unchanged). Like the range theorem (`AArch64Asm.Link.Relocs`) they are relative to
the model: they are about Kraken's run of the program under the model's values, and say nothing
of the linked image beyond the image assumption documented there. They assume:

* the image is mapped as laid out: the layout's labels are the unit's definitions
  (`hplace : ∀ l, label? l = M.defAddr l`), and the model is well formed (`LinkCore.Wf`);
* for GOT accesses, the loader (or `ld`, statically) filled the symbol's GOT slot with its
  binding (`LinkModel.GotReady`, `GotFilled`); for a call through the GOT, with 0 when nothing
  binds the name (`LinkModel.boundAddr`, `CallReady`);
* for a `bl`, the call-resolution assumption (`Veneer`): the target `ld` resolved the call to
  (the definition, its PLT entry or a veneer) reaches the binding, changing only `x16`, `x17`
  and the flags.

Kraken does not model alignment, so the theorems hold whatever `aligned` says (`dataLoad`): the
direct load's scaled `:lo12:` needs the target 8-aligned to be encodable, which the code-model
checker checks (`Interface.lo12AlignErrors`) and the range theorem uses; Kraken computes the
address `page + lo12` in 64 bits either way. Nor does it check that the page displacement is in
range: that is the range theorem's.

The theorems hold for every destination register. Kraken's `kstep` does not compute with a
symbolic register (`docs/KRAKEN.md`, gap A1), so each sequence lemma does `cases r` and runs the
same script for each of the 31 registers; the whole file takes about 15 s, with no raised
`maxHeartbeats`. `kstep` cannot step the nullable call's `cbz x16, skip` either: it resolves the
label `skip`, a variable, with a proof that the kernel rejects (gap L2), so `gotCall_runs` steps
it by hand.

An indirect name (`LinkCore.pre`: preemptible, or an undefined weak name that may be 0) is
reached through its GOT slot for an address or a load, so the theorems cover a binding to
another module and a null binding alike. A call is a `bl`, through a PLT entry for a preemptible
name, except to a nullable name, which goes through its GOT slot and is skipped when the slot
holds 0 (`call_correct`). A name bound to a definition in the unit although preemptible
(`LinkCore.inUnit`: a definition from another object of the executable, or a copy relocation or
a function's canonical PLT entry in a non-PIC executable) may also be reached directly:
`dataAddr_copy_correct`, `dataLoad_copy_correct` and `funcAddr_plt_correct` show that the direct
sequences then compute the same binding as the GOT access.

**What a `bl` is in the model.** Kraken's `bl sym` branches to the program's label `sym`;
`ld` resolves it to a target `T` per call site (`LinkModel.relocSym`). `call_correct` reads the
label as that target (`hT`), and `Veneer` says `T` reaches the binding. That covers a call to the
unit's definition (`call_direct_correct`, where `T` is the definition and `Veneer.refl` holds),
and a call to a name the unit does not define, through a PLT entry or a veneer that the program
models at a label `sym` in `rest`. It does not cover a `bl` to a preemptible name the unit
defines (a default-visibility global under `pic`) that binds elsewhere: Kraken's `bl` reaches the
local definition, while `ld` sends the call through the PLT entry to the interposing one, so the
premises `hT` and `Veneer` then cannot both hold.
-/

@[expose] public section

open VerifiedAsm VerifiedAsm.Link
open Kraken.AArch64
namespace AArch64Asm.Link

open Kraken (WellFormedLayout Labels label! label?)
open LinkModel

/-- `code`, at the start of the link unit `code ++ rest` linked against `R`, runs from every state
`s` satisfying `P` to its end, in a state `s'` with `Q s s'` (see the module documentation). -/
def Runs (R : SymbolResolver) (code rest : Code) [WellFormedLayout (code ++ rest)]
    (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ s, P s → Eventually (step1 (Executable.withResolver (code ++ rest).toExecutable R))
    (fun st => st.pc = (code ++ rest).toExecutable.addrOf code.length ∧ Q s st.data)
    ⟨s, (code ++ rest).toExecutable.startAddr⟩

/-! ## The instruction sequences, written out

Kraken's `kstep` needs the instructions literally; each is the corresponding `Emit` sequence
(`rfl`). -/

namespace Seq

/-- `adrp Xd, sym; add Xd, Xd, :lo12:sym`. -/
def pageAddr (sym : Kraken.Label) (r : XReg) : Code :=
  [.instr ⟨.W64, .ADRP (.low (.reg r) .W64) (.label sym)⟩,
   .instr ⟨.W64, .ADD_e (.low (.reg r) .W64) (.low (.reg r) .W64)
    (.imm { imm := .lo12 (.label sym), shift := .S0 })⟩]

/-- `adrp Xd, :got:sym; ldr Xd, [Xd, :got_lo12:sym]` (`Emit.gotLoad`). -/
def gotAddr (sym : Kraken.Label) (r : XReg) : Code :=
  [.instr ⟨.W64, .ADRP (.low (.reg r) .W64) (.pg_hi21 (.sym .got sym))⟩,
   .instr ⟨.W64, .LDR (.low (.reg r) .W64)
    (.addr { base := .low (.reg r) .W64,
             off := .imm { imm := .lo12 (.sym .got sym), index := none } })⟩]

/-- `adrp Xd, sym; ldr Xd, [Xd, :lo12:sym]`. -/
def pageLoad (sym : Kraken.Label) (r : XReg) : Code :=
  [.instr ⟨.W64, .ADRP (.low (.reg r) .W64) (.label sym)⟩,
   .instr ⟨.W64, .LDR (.low (.reg r) .W64)
    (.addr { base := .low (.reg r) .W64,
             off := .imm { imm := .lo12 (.label sym), index := none } })⟩]

/-- `adrp Xd, sym; add Xd, Xd, :lo12:sym; ldr Xd, [Xd]`. -/
def pageAddrLoad (sym : Kraken.Label) (r : XReg) : Code :=
  [.instr ⟨.W64, .ADRP (.low (.reg r) .W64) (.label sym)⟩,
   .instr ⟨.W64, .ADD_e (.low (.reg r) .W64) (.low (.reg r) .W64)
    (.imm { imm := .lo12 (.label sym), shift := .S0 })⟩,
   .instr ⟨.W64, .LDR (.low (.reg r) .W64)
    (.addr { base := .low (.reg r) .W64, off := .imm { imm := .int64 0, index := none } })⟩]

/-- `adrp Xd, :got:sym; ldr Xd, [Xd, :got_lo12:sym]; ldr Xd, [Xd]`. -/
def gotLoad (sym : Kraken.Label) (r : XReg) : Code :=
  [.instr ⟨.W64, .ADRP (.low (.reg r) .W64) (.pg_hi21 (.sym .got sym))⟩,
   .instr ⟨.W64, .LDR (.low (.reg r) .W64)
    (.addr { base := .low (.reg r) .W64,
             off := .imm { imm := .lo12 (.sym .got sym), index := none } })⟩,
   .instr ⟨.W64, .LDR (.low (.reg r) .W64)
    (.addr { base := .low (.reg r) .W64, off := .imm { imm := .int64 0, index := none } })⟩]

/-- `bl sym`. -/
def bl (sym : Kraken.Label) : Code :=
  [.instr ⟨.W64, .BL (.label sym)⟩]

/-- `adrp x16, :got:sym; ldr x16, [x16, :got_lo12:sym]; cbz x16, skip; blr x16; skip:`. -/
def gotCall (sym skip : Kraken.Label) : Code :=
  [.instr ⟨.W64, .ADRP (.low (.reg .X16) .W64) (.pg_hi21 (.sym .got sym))⟩,
   .instr ⟨.W64, .LDR (.low (.reg .X16) .W64)
    (.addr { base := .low (.reg .X16) .W64,
             off := .imm { imm := .lo12 (.sym .got sym), index := none } })⟩,
   .instr ⟨.W64, .CBZ (.low (.reg .X16) .W64) (.label skip)⟩,
   .instr ⟨.W64, .BLR (.low (.reg .X16) .W64)⟩,
   .label skip]

example (sym : Kraken.Label) (r : XReg) : Emit.addrSeq .pageLo12 sym r = pageAddr sym r := rfl
example (sym : Kraken.Label) (r : XReg) : Emit.addrSeq .got sym r = gotAddr sym r := rfl
example (sym : Kraken.Label) (r : XReg) : Emit.loadSeq .pageLo12 sym r true = pageLoad sym r := rfl
example (sym : Kraken.Label) (r : XReg) :
    Emit.loadSeq .pageLo12 sym r false = pageAddrLoad sym r := rfl
example (sym : Kraken.Label) (r : XReg) (al : Bool) : Emit.loadSeq .got sym r al = gotLoad sym r :=
  rfl
example (sym skip : Kraken.Label) : Emit.callSeq .branch sym skip = bl sym := rfl
example (sym skip : Kraken.Label) : Emit.callSeq .gotCall sym skip = gotCall sym skip := rfl

end Seq

/-- A label takes no space: the directive after it is at its address. -/
theorem addrOf_label_succ {p : Code} [l : Kraken.Layout p] {k : Nat} {lbl : Kraken.Label}
    (hk : p[k]? = some (.label lbl)) : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
  have hc : p.toExecutable.program[k]? = some { directive := .label lbl, size := l.size k } := by
    simp [Kraken.Layout.apply_getElem?, hk]
  rw [p.toExecutable.addrOf_succ hc]
  simp [Kraken.Layout.size, hk]

/-! ## Each sequence

Each theorem is for every destination register `r`: `cases r` and the same script for each. -/

section Sequences

variable (R : SymbolResolver) (sym : Kraken.Label) (rest : Code)

/-- `adrp` and `add :lo12:` leave the address of the label `sym` in `r`. -/
theorem pageAddr_runs (r : XReg) [l : WellFormedLayout (Seq.pageAddr sym r ++ rest)] (a : Int64)
    (hl : (Seq.pageAddr sym r ++ rest).toExecutable.labels.label? sym = some a) :
    Runs R (Seq.pageAddr sym r) rest (fun _ => True)
      (fun s s' => s' = { s with regs := s.regs.setXReg r a.toBitVec }) := by
  have hl' := Labels.label!_of_label? hl
  cases r
  all_goals
    intro s _
    rw [← Kraken.Executable.addrOf_zero]
    sym =>
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_⟩
    simp (config := { zetaDelta := true }) only [hl', BitVec.extractLsb'_eq_self, page_add_lo12]

/-- `adrp :got:` and `ldr :got_lo12:` leave the contents of `sym`'s GOT slot in `r`. -/
theorem gotAddr_runs (r : XReg) [l : WellFormedLayout (Seq.gotAddr sym r ++ rest)] (slot a : Int64)
    (hslot : R.symbol? .got sym = some slot) (Rest : DataMem → Prop) :
    Runs R (Seq.gotAddr sym r) rest (fun s => s.dmem =⋆ GotFilled slot a ⋆ Rest)
      (fun s s' => s' = { s with regs := s.regs.setXReg r a.toBitVec }) := by
  cases r
  all_goals
    intro s h_mem
    simp only [GotFilled] at h_mem
    rw [← Kraken.Executable.addrOf_zero]
    sym =>
    kstep
    case h_mem =>
      tactic =>
        simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self,
          SymbolResolver.symbol!_of_symbol? hslot, page_add_lo12']
        exact h_mem
    case h_len => exact UInt64.toBytes_length _
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_⟩
    simp only [load_bytes_u]
    rfl

/-- `adrp` and `ldr :lo12:` load the 64 bits at the label `sym` into `r`. -/
theorem pageLoad_runs (r : XReg) [l : WellFormedLayout (Seq.pageLoad sym r ++ rest)] (a : Int64)
    (hl : (Seq.pageLoad sym r ++ rest).toExecutable.labels.label? sym = some a) (v : UInt64)
    (Rest : DataMem → Prop) :
    Runs R (Seq.pageLoad sym r) rest (fun s => s.dmem =⋆ Eq (v.At a.toBitVec) ⋆ Rest)
      (fun s s' => s' = { s with regs := s.regs.setXReg r v.toBitVec }) := by
  have hl' := Labels.label!_of_label? hl
  cases r
  all_goals
    intro s h_mem
    rw [← Kraken.Executable.addrOf_zero]
    sym =>
    kstep
    case h_mem =>
      tactic =>
        simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hl',
          page_add_lo12]
        exact h_mem
    case h_len => exact UInt64.toBytes_length _
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_⟩
    simp only [load_bytes_u]

/-- The address of the label `sym`, then `ldr [r]`: the 64 bits at `sym`, in `r`. -/
theorem pageAddrLoad_runs (r : XReg) [l : WellFormedLayout (Seq.pageAddrLoad sym r ++ rest)]
    (a : Int64) (hl : (Seq.pageAddrLoad sym r ++ rest).toExecutable.labels.label? sym = some a)
    (v : UInt64) (Rest : DataMem → Prop) :
    Runs R (Seq.pageAddrLoad sym r) rest (fun s => s.dmem =⋆ Eq (v.At a.toBitVec) ⋆ Rest)
      (fun s s' => s' = { s with regs := s.regs.setXReg r v.toBitVec }) := by
  have hl' := Labels.label!_of_label? hl
  cases r
  all_goals
    intro s h_mem
    rw [← Kraken.Executable.addrOf_zero]
    sym =>
    kstep
    case h_mem =>
      tactic =>
        simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hl',
          page_add_lo12, add_ofInt_zero]
        exact h_mem
    case h_len => exact UInt64.toBytes_length _
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_⟩
    simp only [load_bytes_u]

/-- The address of `sym` from its GOT slot, then `ldr [r]`: the 64 bits at that address, in
`r`. -/
theorem gotLoad_runs (r : XReg) [l : WellFormedLayout (Seq.gotLoad sym r ++ rest)] (slot a : Int64)
    (hslot : R.symbol? .got sym = some slot) (v : UInt64) (Rest : DataMem → Prop) :
    Runs R (Seq.gotLoad sym r) rest
      (fun s => s.dmem =⋆ GotFilled slot a ⋆ Eq (v.At a.toBitVec) ⋆ Rest)
      (fun s s' => s' = { s with regs := s.regs.setXReg r v.toBitVec }) := by
  cases r
  all_goals
    intro s h_mem
    simp only [GotFilled] at h_mem
    rw [← Kraken.Executable.addrOf_zero]
    sym =>
    kstep
    case h_mem =>
      tactic =>
        simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self,
          SymbolResolver.symbol!_of_symbol? hslot, page_add_lo12']
        ecancel
    case h_len => exact UInt64.toBytes_length _
    kstep
    case h_mem =>
      tactic =>
        simp (config := { zetaDelta := true }) only [load_bytes_u, add_ofInt_zero,
          BitVec.extractLsb'_eq_self, show a.toUInt64.toBitVec = a.toBitVec from rfl]
        ecancel
    case h_len => exact UInt64.toBytes_length _
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_⟩
    simp only [load_bytes_u]

/-- `bl sym` branches to the label `sym`, with the return address, the next instruction's, in
`x30`. -/
theorem bl_runs [l : WellFormedLayout (Seq.bl sym ++ rest)] (T : Int64)
    (hl : (Seq.bl sym ++ rest).toExecutable.labels.label? sym = some T) (s : MachineData) :
    let ret := (Seq.bl sym ++ rest).toExecutable.addrOf (Seq.bl sym).length
    Eventually (step1 (Executable.withResolver (Seq.bl sym ++ rest).toExecutable R))
      (fun st => st.pc = T ∧ st.data = { s with regs := s.regs.setXReg .X30 ret.toBitVec })
      ⟨s, (Seq.bl sym ++ rest).toExecutable.startAddr⟩ := by
  have hl' := Labels.label!_of_label? hl
  intro ret
  rw [← Kraken.Executable.addrOf_zero]
  sym =>
  kstep
  tactic =>
  refine .done _ ⟨hl', ?_⟩
  simp (config := { zetaDelta := true }) only [ofInt_int64_toInt]
  rfl

/-- The call through the GOT: with `a`, the contents of `sym`'s slot, in `x16`, the sequence is
skipped when `a` is 0 (control at its end), and otherwise `blr x16` branches to `a`, with the
return address, the end of the sequence, in `x30`. -/
theorem gotCall_runs (skip : Kraken.Label) [l : WellFormedLayout (Seq.gotCall sym skip ++ rest)]
    (slot a : Int64) (hslot : R.symbol? .got sym = some slot) (Rest : DataMem → Prop)
    (s : MachineData) (h_mem : s.dmem =⋆ GotFilled slot a ⋆ Rest) :
    let ret := (Seq.gotCall sym skip ++ rest).toExecutable.addrOf (Seq.gotCall sym skip).length
    Eventually (step1 (Executable.withResolver (Seq.gotCall sym skip ++ rest).toExecutable R))
      (fun st => if a = 0 then
          st.pc = ret ∧ st.data = { s with regs := s.regs.setXReg .X16 a.toBitVec }
        else st.pc = a ∧
          st.data = { s with regs := (s.regs.setXReg .X16 a.toBitVec).setXReg .X30 ret.toBitVec })
      ⟨s, (Seq.gotCall sym skip ++ rest).toExecutable.startAddr⟩ := by
  intro ret
  have h4 : (Seq.gotCall sym skip ++ rest).toExecutable.addrOf 4 = ret :=
    (addrOf_label_succ (p := Seq.gotCall sym skip ++ rest) (k := 4) (lbl := skip) rfl).symm
  -- `kstep` cannot resolve the label `skip`, a variable (its proof of the label's index does
  -- not check in the kernel), so the `cbz` is stepped by hand.
  have hskip : (Seq.gotCall sym skip ++ rest).toExecutable.labels.label? skip =
      some ((Seq.gotCall sym skip ++ rest).toExecutable.addrOf 4) :=
    Kraken.label?_eq_some_addrOf (by simp [Seq.gotCall, List.findIdx?_cons])
  -- The GOT load (`gotAddr`), into `x16`.
  have h1 := gotAddr_runs R sym ((Seq.gotCall sym skip).drop 2 ++ rest) .X16 (l := l) slot a hslot
    Rest s h_mem
  refine eventually_trans _ _ _ _ h1 ?_
  rintro ⟨s1, pc⟩ ⟨hpc, hs1⟩
  dsimp only at hpc hs1
  subst hpc hs1
  refine step_at_withResolver R (p := Seq.gotCall sym skip ++ rest) (k := 2) rfl ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, getXReg_setXReg_self,
    ConstExpr.evalBranchTarget, ConstExpr.interp!, Labels.label!_of_label? hskip]
  by_cases ha : a = 0
  · have hc : (a.toBitVec.take RegWidth.W64.bits == 0) = true := by
      simp [ha, BitVec.take, RegWidth.bits]
    simp only [ite_eq_left ha, ite_eq_left hc]
    exact Eventually.done _ ⟨h4, rfl⟩
  · have hc : ¬(a.toBitVec.take RegWidth.W64.bits == 0) = true := by
      simpa [RegWidth.bits, BitVec.take, ← Int64.toBitVec_inj] using ha
    simp only [ite_eq_right ha, ite_eq_right hc]
    sym =>
    kstep
    tactic =>
    refine .done _ ⟨?_, ?_⟩
    · simp (config := { zetaDelta := true })
    · simp (config := { zetaDelta := true }) only [ofInt_int64_toInt, h4]

end Sequences

/-! ## Calls -/

/-- `s'` agrees with `s` except on the general-purpose registers `rs` and the flags: every other
general-purpose register, `sp`, `tpidr_el0`, the pointer-authentication state and memory are as
in `s`. -/
def Keeps (rs : List XReg) (s s' : MachineData) : Prop :=
  (∀ r, r ∉ rs → s'.regs.getXReg r = s.regs.getXReg r) ∧ s'.regs.SP = s.regs.SP ∧
    s'.tpidrEL0 = s.tpidrEL0 ∧ s'.pauth = s.pauth ∧ s'.dmem = s.dmem

theorem Keeps.refl (rs : List XReg) (s : MachineData) : Keeps rs s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Keeps.trans {rs : List XReg} {s₁ s₂ s₃ : MachineData} (h₁ : Keeps rs s₁ s₂)
    (h₂ : Keeps rs s₂ s₃) : Keeps rs s₁ s₃ :=
  ⟨fun r hr => (h₂.1 r hr).trans (h₁.1 r hr), h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1,
    h₂.2.2.2.1.trans h₁.2.2.2.1, h₂.2.2.2.2.trans h₁.2.2.2.2⟩

theorem Keeps.mono {rs rs' : List XReg} {s s' : MachineData} (h : Keeps rs s s')
    (hsub : ∀ r, r ∈ rs → r ∈ rs') : Keeps rs' s s' :=
  ⟨fun r hr => h.1 r (fun h' => hr (hsub r h')), h.2⟩

theorem Keeps.setXReg (rs : List XReg) (s : MachineData) {r : XReg} (hr : r ∈ rs)
    (v : BitVec 64) : Keeps rs s { s with regs := s.regs.setXReg r v } :=
  ⟨fun _ hr' => getXReg_setXReg_ne _ _ (fun h => hr' (h ▸ hr)), SP_setXReg .., rfl, rfl, rfl⟩

/-- **The call-resolution assumption**, the lowering side of the range theorem's branch targets
(`LinkModel.relocSym`'s `T`): in the executable `E`, from every state whose memory satisfies `P`,
control at `T`, the address a `bl sym` was resolved to, reaches `a` (in `call_correct`, the
address `sym` binds to), changing only `x16`, `x17` and the flags (AAPCS64 lets a
veneer or a PLT entry clobber `IP0`, `IP1` and the condition flags). `T` is `sym`'s definition
itself (`Veneer.refl`), its PLT entry, or a veneer `ld` placed near the call. That the PLT entry
and the veneer behave so is an assumption about the linker's code, which is not in the program;
`P` is what they need of memory (for a PLT entry, its GOT slot filled), and the statement is over
the whole executable, so that their code may be modelled in it. A PLT entry whose slot is not yet
resolved (lazy binding) first runs the dynamic linker's resolver, which uses the stack below `sp`
and so does not leave memory unchanged: the assumption describes a resolved entry (`-z now`, or
after the first call). -/
def Veneer (E : Kraken.AArch64.Executable) (T a : Int64) (P : DataMem → Prop) : Prop :=
  ∀ s, P s.dmem → Eventually (step1 E) (fun st => st.pc = a ∧ Keeps [.X16, .X17] s st.data) ⟨s, T⟩

/-- A call to a definition reached directly: no veneer. -/
theorem Veneer.refl (E : Kraken.AArch64.Executable) (a : Int64) (P : DataMem → Prop) :
    Veneer E a a P :=
  fun s _ => .done _ ⟨rfl, Keeps.refl _ s⟩

/-- Control has reached the callee at `a`, with the return address `ret` in `x30`, from the state
`s` before the call sequence: only `x16`, `x17`, `x30` and the flags differ. -/
def Called (a ret : Int64) (s : MachineData) (st : MachineState) : Prop :=
  st.pc = a ∧ st.data.regs.getXReg .X30 = ret.toUInt64 ∧ Keeps [.X16, .X17, .X30] s st.data

/-! ## Lowering: the binding under every code model -/

/-- The loader assumption of an address or a load through the GOT: `sym`'s slot (at `slot`)
holds its binding `a`. Direct accesses assume nothing of memory. -/
def LinkModel.GotReady (acc : Access) (slot a : Int64) (Rest : DataMem → Prop) :
    DataMem → Prop :=
  match acc with
  | .got => GotFilled slot a ⋆ Rest
  | .pageLo12 => Rest

/-- The address a name binds to, or 0 when nothing binds it: what a call to it reaches, and what
the loader fills its GOT slot with (AAELF64 resolves an absent undefined weak name to 0). -/
def LinkModel.boundAddr (M : LinkModel) (l : Kraken.Label) : Int64 := (M.bind l).getD 0

/-- The memory assumption of a call: through the GOT, `sym`'s slot (at `slot`) holds `a` (0 for
an absent undefined weak name); for a `bl`, what the PLT entry or veneer needs (`Veneer`). -/
def LinkModel.CallReady (acc : CallAccess) (slot a : Int64) (Rest : DataMem → Prop) :
    DataMem → Prop :=
  match acc with
  | .gotCall => GotFilled slot a ⋆ Rest
  | .branch => Rest

variable {M : LinkModel} (hwf : M.Wf) {sym : Kraken.Label} {pre : Bool}
  (hpre : M.pre sym = pre) {rest : Code}

include hwf hpre in
/-- **Data address.** Under every code model, the code `CodeModel.dataAddr` emits leaves the
address `sym` binds to in `dst`, and changes nothing else: the unit's own definition when `sym`
is direct (`adrp` and `:lo12:`), and the possibly interposed (or null) one through the GOT when it
is indirect. -/
theorem dataAddr_correct (cm : CodeModel) (dst : XReg)
    [l : WellFormedLayout (CodeModel.dataAddr cm pre sym dst ++ rest)]
    (hplace : ∀ x,
      (CodeModel.dataAddr cm pre sym dst ++ rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a)
    (slot : Int64) (hslot : CodeModel.access cm pre = .got → M.got sym = some slot)
    (Rest : DataMem → Prop) :
    Runs M.resolver (CodeModel.dataAddr cm pre sym dst) rest
      (fun s => s.dmem =⋆ GotReady (CodeModel.access cm pre) slot a Rest)
      (fun s s' => s' = { s with regs := s.regs.setXReg dst a.toBitVec }) := by
  have hdef : pre = false →
      (CodeModel.dataAddr cm pre sym dst ++ rest).toExecutable.labels.label? sym = some a := by
    intro h; rw [hplace, ← hwf.bind_local sym (hpre.trans h), hbind]
  cases pre
  · intro s _
    exact pageAddr_runs M.resolver sym rest dst (l := l) a (hdef rfl) s trivial
  · exact gotAddr_runs M.resolver sym rest dst (l := l) slot a (hslot rfl) Rest

/-- The function-address sequences are the data-address ones. -/
theorem funcAddr_eq (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst : XReg) :
    CodeModel.funcAddr cm pre sym dst = CodeModel.dataAddr cm pre sym dst := rfl

include hwf hpre in
/-- **Function address**, as for data. -/
theorem funcAddr_correct (cm : CodeModel) (dst : XReg)
    [l : WellFormedLayout (CodeModel.funcAddr cm pre sym dst ++ rest)]
    (hplace : ∀ x,
      (CodeModel.funcAddr cm pre sym dst ++ rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a)
    (slot : Int64) (hslot : CodeModel.access cm pre = .got → M.got sym = some slot)
    (Rest : DataMem → Prop) :
    Runs M.resolver (CodeModel.funcAddr cm pre sym dst) rest
      (fun s => s.dmem =⋆ GotReady (CodeModel.access cm pre) slot a Rest)
      (fun s s' => s' = { s with regs := s.regs.setXReg dst a.toBitVec }) :=
  dataAddr_correct hwf hpre cm dst (l := l) hplace a hbind slot hslot Rest

include hwf hpre in
/-- **Data load.** Under every code model, and whether or not the caller has established the
alignment the direct load's scaled `:lo12:` needs (`aligned`), `CodeModel.dataLoad` loads the 64
bits at the address `sym` binds to into `dst`, and changes nothing else. -/
theorem dataLoad_correct (cm : CodeModel) (dst : XReg) (aligned : Bool)
    [l : WellFormedLayout (CodeModel.dataLoad cm pre sym dst aligned ++ rest)]
    (hplace : ∀ x,
      (CodeModel.dataLoad cm pre sym dst aligned ++ rest).toExecutable.labels.label? x =
        M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a)
    (slot : Int64) (hslot : CodeModel.access cm pre = .got → M.got sym = some slot)
    (v : UInt64) (Rest : DataMem → Prop) :
    Runs M.resolver (CodeModel.dataLoad cm pre sym dst aligned) rest
      (fun s => s.dmem =⋆
        GotReady (CodeModel.access cm pre) slot a (Eq (v.At a.toBitVec) ⋆ Rest))
      (fun s s' => s' = { s with regs := s.regs.setXReg dst v.toBitVec }) := by
  have hdef : pre = false →
      (CodeModel.dataLoad cm pre sym dst aligned ++ rest).toExecutable.labels.label? sym =
        some a := by
    intro h; rw [hplace, ← hwf.bind_local sym (hpre.trans h), hbind]
  cases pre
  · cases aligned
    · exact pageAddrLoad_runs M.resolver sym rest dst (l := l) a (hdef rfl) v Rest
    · exact pageLoad_runs M.resolver sym rest dst (l := l) a (hdef rfl) v Rest
  · intro s hs
    refine gotLoad_runs M.resolver sym rest dst (l := l) slot a (hslot rfl) v Rest s ?_
    rw [Std.ExtHashMap.sep_assoc]; exact hs

/-- **Call.** Under every code model, `CodeModel.call` reaches the callee: control is at the
address the call binds to (`Called`, `LinkModel.boundAddr`), with the return address, the end of
the sequence, in `x30`, and only `x16`, `x17`, `x30` and the flags changed; except for a nullable
`sym` whose slot holds 0 (an absent undefined weak name), where the call is skipped: control is at
the end of the sequence, and only `x16`, which holds 0, changed.

* A call that is not to a nullable name is `bl sym` (`R_AARCH64_CALL26`), which `ld` resolves to
  a target `T`: `sym`'s definition when it is in reach, its PLT entry, or a veneer (see
  `LinkModel.relocSym`). In the program, the label `sym` stands for that target (`hT`), and the
  call-resolution assumption (`Veneer`, `hV`) says that `T` reaches the binding. For a direct `sym`
  defined in the unit, `T` is the definition (`call_direct_correct`).
* A call to a nullable name goes through its GOT slot, which the loader filled with the binding,
  or 0 when nothing binds it (`LinkModel.boundAddr`). -/
theorem call_correct (cm : CodeModel) (nullable : Bool) (skip : Kraken.Label)
    [l : WellFormedLayout (CodeModel.call cm nullable sym skip ++ rest)]
    (slot : Int64) (hslot : CodeModel.callAccess cm nullable = .gotCall → M.got sym = some slot)
    (T : Int64)
    (hT : CodeModel.callAccess cm nullable = .branch →
      (CodeModel.call cm nullable sym skip ++ rest).toExecutable.labels.label? sym = some T)
    (Rest : DataMem → Prop)
    (hV : CodeModel.callAccess cm nullable = .branch →
      Veneer (Executable.withResolver (CodeModel.call cm nullable sym skip ++ rest).toExecutable
        M.resolver) T (M.boundAddr sym) Rest)
    (s : MachineData)
    (h_mem : s.dmem =⋆ CallReady (CodeModel.callAccess cm nullable) slot (M.boundAddr sym) Rest) :
    let ret :=
      (CodeModel.call cm nullable sym skip ++ rest).toExecutable.addrOf
        (CodeModel.call cm nullable sym skip).length
    Eventually
      (step1 (Executable.withResolver (CodeModel.call cm nullable sym skip ++ rest).toExecutable
        M.resolver))
      (fun st => if nullable ∧ M.boundAddr sym = 0 then
          st.pc = ret ∧ st.data = { s with regs := s.regs.setXReg .X16 0 }
        else Called (M.boundAddr sym) ret s st)
      ⟨s, (CodeModel.call cm nullable sym skip ++ rest).toExecutable.startAddr⟩ := by
  intro ret
  generalize M.boundAddr sym = a at hV h_mem ⊢
  cases nullable
  · have h := bl_runs M.resolver sym rest (l := l) T (hT rfl) s
    refine eventually_trans _ _ _ _ h ?_
    rintro ⟨s1, pc⟩ ⟨hpc, hs1⟩
    dsimp only at hpc hs1
    subst hpc hs1
    refine eventually_weaken _ _ _ _ ?_ (hV rfl _ h_mem)
    rintro st ⟨hpc, hk⟩
    simp only [Bool.false_eq_true, false_and, ite_false]
    refine ⟨hpc, ?_, (Keeps.setXReg [.X16, .X17, .X30] s (r := .X30) (by simp) _).trans
      (hk.mono (by simp))⟩
    rw [hk.1 .X30 (by simp)]
    simp only [getXReg_setXReg_self]; rfl
  · have h := gotCall_runs M.resolver sym rest skip (l := l) slot a (hslot rfl) Rest s h_mem
    refine eventually_weaken _ _ _ _ ?_ h
    rintro st hst
    by_cases ha0 : a = 0
    · simp only [ha0, true_and, ite_true] at hst ⊢
      exact hst
    · simp only [ha0, and_false, ite_false] at hst ⊢
      obtain ⟨hpc, hd⟩ := hst
      refine ⟨hpc, ?_, ?_⟩
      · rw [hd]; simp only [getXReg_setXReg_self]; rfl
      · rw [hd]
        exact (Keeps.setXReg [.X16, .X17, .X30] s (r := .X16) (by simp) _).trans
          (Keeps.setXReg [.X16, .X17, .X30] _ (r := .X30) (by simp) _)

include hwf in
/-- **Call, to a direct name** (`M.pre sym = false`, so not nullable) defined in the unit: `bl
sym` reaches its binding, the unit's definition, with no veneer (Kraken's `bl` reaches its label,
which `hplace` places at the definition, whatever its distance: a veneer `ld` adds for a far
definition is `call_correct`'s `Veneer`). -/
theorem call_direct_correct (cm : CodeModel) (skip : Kraken.Label) (hdirect : M.pre sym = false)
    [l : WellFormedLayout (CodeModel.call cm false sym skip ++ rest)]
    (hplace : ∀ x,
      (CodeModel.call cm false sym skip ++ rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a) (s : MachineData) :
    let ret :=
      (CodeModel.call cm false sym skip ++ rest).toExecutable.addrOf
        (CodeModel.call cm false sym skip).length
    Eventually
      (step1 (Executable.withResolver (CodeModel.call cm false sym skip ++ rest).toExecutable
        M.resolver))
      (fun st => Called a ret s st)
      ⟨s, (CodeModel.call cm false sym skip ++ rest).toExecutable.startAddr⟩ := by
  intro ret
  have hdef : (CodeModel.call cm false sym skip ++ rest).toExecutable.labels.label? sym =
      some a := by
    rw [hplace, ← hwf.bind_local sym hdirect, hbind]
  have ha : M.boundAddr sym = a := by simp [boundAddr, hbind]
  have h := call_correct (M := M) cm false skip (l := l) 0 (fun h => nomatch h) a
    (fun _ => hdef) (fun _ => True) (fun _ => by rw [ha]; exact Veneer.refl _ a _) s trivial
  rw [ha] at h
  exact eventually_weaken _ _ _ _ (fun st hst => by simpa using hst) h

include hwf in
/-- **Copy relocations: data address.** For a preemptible name bound to a definition in the
unit, a non-PIC executable (`M.inUnit sym`: the executable's copy of a shared library's data
object, or a definition from another of its objects), the direct sequence
`adrp Xd, sym; add Xd, Xd, :lo12:sym` leaves the address it binds to in `dst`, as the GOT access
of `dataAddr_correct` does from this or any other module that looks the name up (`Wf.lookup`).
The loader assumption is `Wf.sel_inUnit`: every reference binds to that definition. -/
theorem dataAddr_copy_correct (cm : CodeModel) (dst : XReg) (hunit : M.inUnit sym = true)
    [l : WellFormedLayout (CodeModel.dataAddr cm false sym dst ++ rest)]
    (hplace : ∀ x,
      (CodeModel.dataAddr cm false sym dst ++ rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a) :
    Runs M.resolver (CodeModel.dataAddr cm false sym dst) rest (fun _ => True)
      (fun s s' => s' = { s with regs := s.regs.setXReg dst a.toBitVec }) := by
  have hdef : (CodeModel.dataAddr cm false sym dst ++ rest).toExecutable.labels.label? sym =
      some a := by
    rw [hplace, ← hwf.bind_inUnit sym hunit, hbind]
  exact pageAddr_runs M.resolver sym rest dst (l := l) a hdef

include hwf in
/-- **Copy relocations: data load.** Likewise, the direct loads of a copied name
(`adrp Xd, sym; ldr Xd, [Xd, :lo12:sym]`, or through the address when `aligned` is not
established) load the 64 bits at its binding, the copy. The scaled `:lo12:` of the aligned form
needs the copy 8-aligned, which the user's contract covers (`docs/ASM-aarch64.md`); Kraken does
not model alignment, so the theorem holds either way. -/
theorem dataLoad_copy_correct (cm : CodeModel) (dst : XReg) (aligned : Bool)
    (hunit : M.inUnit sym = true)
    [l : WellFormedLayout (CodeModel.dataLoad cm false sym dst aligned ++ rest)]
    (hplace : ∀ x,
      (CodeModel.dataLoad cm false sym dst aligned ++ rest).toExecutable.labels.label? x =
        M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a) (v : UInt64) (Rest : DataMem → Prop) :
    Runs M.resolver (CodeModel.dataLoad cm false sym dst aligned) rest
      (fun s => s.dmem =⋆ Eq (v.At a.toBitVec) ⋆ Rest)
      (fun s s' => s' = { s with regs := s.regs.setXReg dst v.toBitVec }) := by
  have hdef : (CodeModel.dataLoad cm false sym dst aligned ++ rest).toExecutable.labels.label? sym =
      some a := by
    rw [hplace, ← hwf.bind_inUnit sym hunit, hbind]
  cases aligned
  · exact pageAddrLoad_runs M.resolver sym rest dst (l := l) a hdef v Rest
  · exact pageLoad_runs M.resolver sym rest dst (l := l) a hdef v Rest

include hwf in
/-- **Canonical PLT entries: function address.** For a preemptible function bound to a
definition in the unit, a non-PIC executable (`M.inUnit sym`: the canonical PLT entry `ld`
makes the function's address in every module, or a definition from another of its objects), the
direct sequence leaves the address it binds to in `dst`, as the GOT access of `funcAddr_correct`
does. The sequences are the data-address ones (`funcAddr_eq`), so this is
`dataAddr_copy_correct`. -/
theorem funcAddr_plt_correct (cm : CodeModel) (dst : XReg) (hunit : M.inUnit sym = true)
    [l : WellFormedLayout (CodeModel.funcAddr cm false sym dst ++ rest)]
    (hplace : ∀ x,
      (CodeModel.funcAddr cm false sym dst ++ rest).toExecutable.labels.label? x = M.defAddr x)
    (a : Int64) (hbind : M.bind sym = some a) :
    Runs M.resolver (CodeModel.funcAddr cm false sym dst) rest (fun _ => True)
      (fun s s' => s' = { s with regs := s.regs.setXReg dst a.toBitVec }) :=
  dataAddr_copy_correct hwf cm dst hunit (l := l) hplace a hbind

end AArch64Asm.Link
