/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Spec
public import AArch64Asm.Step

/-!
# Aligned calls: `CallCorrectAligned`

The link-model step of the AArch64 call contracts (milestone 19, step 19.14): the call sequence
`CodeModel.call` emits, as linked (`linkedCall`, in its unit `callUnit`), run by the aligned
guarded machine of the frame contracts (`alignedMachine M.resolver`, `AArch64Asm.Frame.Spec`)
rather than by Kraken's plain `step1`, as `call_correct` (`AArch64Asm.Link.Lowering`) runs it. Like
`call_correct`, it covers the direct `bl` (through the linker's veneer or PLT entry, a premise)
and the GOT call (`adrp`, `ldr :got_lo12:`, `cbz`, `blr`), including the skipped null call. The
exclusions are `call_correct`'s: a name bound to an `STT_GNU_IFUNC` definition is not covered
(the model has one address per name, and an IFUNC's symbol value is its resolver), and the
veneer premise describes a resolved, non-authenticating PLT entry.

* `AlwaysRun R p I Halt`: the runs `CallRule` describes, `Always I` (`I` a state invariant) over
  `gstepUntil (alignedMachine R) SpAligned`: every state the run leaves has `sp` aligned,
  satisfies the call guard and is not a `Halt` state, and every state, the last included,
  satisfies `I`.
  `Halt` is a step boundary, not an endpoint: no step is taken from a `Halt` state, but the
  final state (`post`) need not satisfy `Halt`. `AlwaysRun.step_at` takes one such step at an instruction, from Kraken's semantics of it
  (`Step.step1_at`).
* The sequences, in continuation style at any index of any unit: `blRel_runs_aligned` (the
  linked `bl`), `pageAddr_runs_aligned` (`adrp` and `add :lo12:`, for a label of the unit),
  `gotAddr_runs_aligned` (`adrp` and `ldr` through a GOT slot) and `gotCall_runs_aligned` (the
  whole GOT call, to the callee or past the `cbz`).
* `AlignedVeneerAvoiding.always`: a veneer that avoids `Halt` and the states outside `I` is a run
  of the same kind; `AlignedVeneerAvoiding.mono`: one avoids less; `AlignedVeneer.toAvoiding`: a
  veneer avoids what never holds.
* **`callSeq_always`**, the call-sequence lemma `CallRule` (step 19.15) consumes: for every
  state invariant `I` that holds at the call sequence's own states (`Frame.CallSeqState`) and at
  the states it ends in (a skipped call's continuation, a callee entry), and every `Halt` that
  holds at none of the call's own addresses (`Frame.callAddrs`), from an aligned call-site
  state, every such run, which never steps from a `Halt` state, reaches either the continuation with only `x16` changed, to 0 (a null
  weak reference), or the callee's entry (`Called`) with, on the GOT path, `x16 = a` and `x17`
  and the flags as at the call (`CallRule`'s `Reach`). On the direct path the veneer must avoid
  `Halt` and the states outside `I`, from the state the `bl` leaves. `Frame.halt_not_mem_callAddrs`
  discharges the boundary premise for `CallRule`'s `Halt` (the return to the continuation, or the
  enclosing run's `Stop`).
* **`call_correct_aligned : CallCorrectAligned`**: the instance with no invariant and no stop,
  through an `AlignedVeneer`.

The run-local alignment lifts of `AArch64Asm.Aligned` (`gstepUntil_aligned`,
`eventually_aligned_guarded`) turn a run of `step1` into an aligned one given an invariant that
puts the pc at instructions that keep `sp`; here each step is taken directly in the aligned
guarded machine instead, since it must establish `I` and the avoidance of `Halt` at that state
anyway, and `sp` is unchanged by every instruction of the call (`SP_setXReg`).
-/

open Kraken (WellFormedLayout Layout Labels)
open Kraken.AArch64
open VerifiedAsm

@[expose] public section

namespace AArch64Asm

open AArch64Asm.Link

/-- The value `adrp :got:` computes for a slot at `slot` is its page. -/
theorem adrp_got_page (slot : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 slot.toInt &&& ~~~4095#64) = Frame.gotPage slot := by
  rw [BitVec.setWidth_eq, ofInt_int64_toInt]
  rfl

section Steps

variable [PACFunction] (R : SymbolResolver) {p : Code} [WellFormedLayout p] {k : Nat}
  {I : MachineState → Prop} {Halt : MachineState → Prop} {post : MachineState → Prop}
  {s : MachineData}

/-- The guarded aligned runs of `p` linked against `R` that never step from a `Halt` state,
keeping the state invariant `I` at every state. `Halt` is a boundary on the steps, not on the
end: the run's final state satisfies `post`, which need not imply `Halt`. -/
abbrev AlwaysRun (R : SymbolResolver) (p : Code) [Layout p] (I : MachineState → Prop)
    (Halt : MachineState → Prop) (post : MachineState → Prop) : MachineState → Prop :=
  Always I
    (gstepUntil (alignedMachine R) SpAligned p.toExecutable Halt) post

/-- **One guarded aligned step** at an instruction: from a state in `I`, not in `Halt`, with
`sp` aligned, a run from every state the instruction leads to is one from the instruction. -/
theorem AlwaysRun.step_at {i : Instr} (hk : p[k]? = some (.instr i))
    (hI : I ⟨s, p.toExecutable.addrOf k⟩)
    (hH : ¬Halt ⟨s, p.toExecutable.addrOf k⟩) (ha : SpAligned s)
    (h : (@Directive.interp p.toExecutable.labels _ R (.instr i) s (Step.range p k)
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All (AlwaysRun R p I Halt post)) :
    AlwaysRun R p I Halt post ⟨s, p.toExecutable.addrOf k⟩ :=
  .step _ _ ⟨hI, hH, fun _ _ _ => ha, ha, by rw [Step.step1_at R hk]; exact h⟩ fun _ h => h

/-- **The linked `bl`**, by `off`, at index `k`: it writes the next instruction's address into
`x30` and branches to its own address plus `off`. -/
theorem blRel_runs_aligned {off : Int64} (hk : p[k]? = some (.instr ⟨.W64, .BL (.int64 off)⟩))
    (hI : I ⟨s, p.toExecutable.addrOf k⟩) (hH : ¬Halt ⟨s, p.toExecutable.addrOf k⟩) (ha : SpAligned s)
    (h : AlwaysRun R p I Halt post
      ⟨{ s with regs := s.regs.setXReg .X30 (p.toExecutable.addrOf (k + 1)).toBitVec },
        p.toExecutable.addrOf k + off⟩) :
    AlwaysRun R p I Halt post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine AlwaysRun.step_at R hk hI hH ha ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setRegOrZr,
    RegOrZr.X30, setRegOrZr_low_reg, Kraken.Effects.All, ConstExpr.evalBranchTarget, Step.range,
    ofInt_int64_toInt]
  exact h

/-- **`adrp` and `add :lo12:`** at index `k` (any destination `r`) leave the address `a` of the
unit's label `sym` in `r`: `Lowering.pageAddr_at`, as an aligned guarded run. `I` holds at the
`adrp`'s state and at the `add`'s, with any value (the page) in `r`. -/
theorem pageAddr_runs_aligned (sym : Kraken.Label) (r : XReg) {a : Int64}
    (hk : p[k]? = some (.instr ⟨.W64, .ADRP (.low (.reg r) .W64) (.label sym)⟩))
    (hk1 : p[k + 1]? = some (.instr ⟨.W64, .ADD_e (.low (.reg r) .W64) (.low (.reg r) .W64)
      (.imm { imm := .lo12 (.label sym), shift := .S0 })⟩))
    (hl : p.toExecutable.labels.label? sym = some a)
    (hI0 : I ⟨s, p.toExecutable.addrOf k⟩)
    (hI1 : ∀ v, I ⟨{ s with regs := s.regs.setXReg r v }, p.toExecutable.addrOf (k + 1)⟩)
    (hH : ∀ st, Halt st → st.pc ≠ p.toExecutable.addrOf k ∧ st.pc ≠ p.toExecutable.addrOf (k + 1))
    (ha : SpAligned s)
    (h : AlwaysRun R p I Halt post
      ⟨{ s with regs := s.regs.setXReg r a.toBitVec }, p.toExecutable.addrOf (k + 2)⟩) :
    AlwaysRun R p I Halt post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hl' := Labels.label!_of_label? hl
  refine AlwaysRun.step_at R hk hI0 (fun h' => (hH _ h').1 rfl) ha ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setRegOrZr,
    setRegOrZr_low_reg, Kraken.Effects.All, ConstExpr.interp!, hl']
  refine AlwaysRun.step_at R hk1 (hI1 _) (fun h' => (hH _ h').2 rfl)
    (by simpa [SpAligned, SP_setXReg] using ha) ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    MachineData.setRegOrSp, setRegOrSp_low_reg, getRegOrSp_low_reg, getXReg_setXReg_self,
    setXReg_overwrite, ExtOrImmReg.interp, ConstExpr.interp!, hl', ofInt_int64_toInt,
    RegWidth.bits, BitVec.setWidth_eq]
  rw [page_add_lo12_bv]
  exact h

/-- **`adrp :got:` and `ldr :got_lo12:`** at index `k` leave the contents `a` of `sym`'s GOT slot
in `r`: `Lowering.gotAddr_runs`, as an aligned guarded run at any index of a unit. `I` holds at the
`adrp`'s state and at the `ldr`'s, with the slot's page (`Frame.gotPage`) in `r`. -/
theorem gotAddr_runs_aligned (sym : Kraken.Label) (r : XReg) {slot a : Int64}
    (hslot : @symbol? R (.gotEntry .got) sym = some slot) {Rest : DataMem → Prop}
    (hk : p[k]? = some (.instr ⟨.W64, .ADRP (.low (.reg r) .W64) (.got_entry .got sym)⟩))
    (hk1 : p[k + 1]? = some (.instr ⟨.W64, .LDR (.low (.reg r) .W64)
      (.addr { base := .low (.reg r) .W64,
               off := .imm { imm := .got_entry_lo12 .got sym, index := none } })⟩))
    (h_mem : s.dmem =⋆ LinkModel.GotFilled slot a ⋆ Rest)
    (hI0 : I ⟨s, p.toExecutable.addrOf k⟩)
    (hI1 : I ⟨{ s with regs := s.regs.setXReg r (Frame.gotPage slot) }, p.toExecutable.addrOf (k + 1)⟩)
    (hH : ∀ st, Halt st → st.pc ≠ p.toExecutable.addrOf k ∧ st.pc ≠ p.toExecutable.addrOf (k + 1))
    (ha : SpAligned s)
    (h : AlwaysRun R p I Halt post
      ⟨{ s with regs := s.regs.setXReg r a.toBitVec }, p.toExecutable.addrOf (k + 2)⟩) :
    AlwaysRun R p I Halt post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine AlwaysRun.step_at R hk hI0 (fun h' => (hH _ h').1 rfl) ha ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setRegOrZr,
    setRegOrZr_low_reg, Kraken.Effects.All, Step.range, ConstExpr.interp!,
    SymbolResolver.symbol!_of_symbol? hslot]
  refine AlwaysRun.step_at R hk1 (by rw [adrp_got_page]; exact hI1) (fun h' => (hH _ h').2 rfl)
    (by simpa [SpAligned, SP_setXReg] using ha) ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    AddrOrLit.interpLoad, AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval,
    getRegOrSp_low_reg, getXReg_setXReg_self, ConstExpr.interp!,
    SymbolResolver.symbol!_of_symbol? hslot, RegWidth.bits, BitVec.setWidth_eq]
  rw [ofInt_signed_add, show (~~~4095#64 : BitVec 64) = 18446744073709547520#64 from by decide,
    page_add_lo12]
  simp only [LinkModel.GotFilled] at h_mem
  rw [load_sep { s with regs := s.regs.setXReg r _ } _ _ _ a.toUInt64.toBytes Rest h_mem
    (UInt64.toBytes_length _)]
  simp only [Kraken.Effects.All_require_read_access, MachineData.setRegOrZr, setRegOrZr_low_reg,
    setXReg_overwrite, load_bytes_u, BitVec.setWidth_eq, Kraken.Effects.All]
  exact h

/-- **The GOT call** (`adrp`, `ldr`, `cbz`, `blr`, then the label `skip`) at index `k`:
`Lowering.gotCall_runs`, as an aligned guarded run. With `a`, the slot's contents, 0 the run
reaches the label (the continuation `ret`) with only `x16` changed; otherwise it reaches `a`
with `x16 = a` and `x30 = ret`. `I` holds at each state the run passes through: the four
instructions' (`x16` the slot's page at the `ldr`, `a` at the `cbz` and the `blr`, which a zero `a`
skips) and the end it reaches. -/
theorem gotCall_runs_aligned (sym skip : Kraken.Label) {slot a : Int64}
    (hslot : @symbol? R (.gotEntry .got) sym = some slot) {Rest : DataMem → Prop}
    (hk : p[k]? = some (.instr ⟨.W64, .ADRP (.low (.reg .X16) .W64) (.got_entry .got sym)⟩))
    (hk1 : p[k + 1]? = some (.instr ⟨.W64, .LDR (.low (.reg .X16) .W64)
      (.addr { base := .low (.reg .X16) .W64,
               off := .imm { imm := .got_entry_lo12 .got sym, index := none } })⟩))
    (hk2 : p[k + 2]? = some (.instr ⟨.W64, .CBZ (.low (.reg .X16) .W64) (.label skip)⟩))
    (hk3 : p[k + 3]? = some (.instr ⟨.W64, .BLR (.low (.reg .X16) .W64)⟩))
    (hskip : p.toExecutable.labels.label? skip = some (p.toExecutable.addrOf (k + 4)))
    (h_mem : s.dmem =⋆ LinkModel.GotFilled slot a ⋆ Rest)
    (hI0 : I ⟨s, p.toExecutable.addrOf k⟩)
    (hI1 : I ⟨{ s with regs := s.regs.setXReg .X16 (Frame.gotPage slot) },
      p.toExecutable.addrOf (k + 1)⟩)
    (hI2 : I ⟨{ s with regs := s.regs.setXReg .X16 a.toBitVec }, p.toExecutable.addrOf (k + 2)⟩)
    (hI3 : a ≠ 0 →
      I ⟨{ s with regs := s.regs.setXReg .X16 a.toBitVec }, p.toExecutable.addrOf (k + 3)⟩)
    (hIskip : a = 0 →
      I ⟨{ s with regs := s.regs.setXReg .X16 a.toBitVec }, p.toExecutable.addrOf (k + 4)⟩)
    (hIcall : a ≠ 0 →
      I ⟨{ s with
        regs := (s.regs.setXReg .X16 a.toBitVec).setXReg .X30 (p.toExecutable.addrOf (k + 4)).toBitVec },
        a⟩)
    (hH : ∀ st, Halt st → ∀ j < 4, st.pc ≠ p.toExecutable.addrOf (k + j))
    (ha : SpAligned s) :
    let ret := p.toExecutable.addrOf (k + 4)
    AlwaysRun R p I Halt
      (fun st => SpAligned st.data ∧ if a = 0 then
          st.pc = ret ∧ st.data = { s with regs := s.regs.setXReg .X16 a.toBitVec }
        else st.pc = a ∧
          st.data = { s with regs := (s.regs.setXReg .X16 a.toBitVec).setXReg .X30 ret.toBitVec })
      ⟨s, p.toExecutable.addrOf k⟩ := by
  intro ret
  have ha1 : SpAligned { s with regs := s.regs.setXReg .X16 a.toBitVec } := by
    simpa [SpAligned, SP_setXReg] using ha
  refine gotAddr_runs_aligned R sym .X16 hslot hk hk1 h_mem hI0 hI1
    (fun st h' => ⟨by simpa using hH st h' 0 (by omega), hH st h' 1 (by omega)⟩) ha ?_
  refine AlwaysRun.step_at R hk2 hI2 (fun h' => hH _ h' 2 (by omega) rfl) ha1 ?_
  rw [Interp.cbz]
  simp only [getRegOrZr_low_reg, getXReg_setXReg_self, RegWidth.bits, BitVec.setWidth_eq,
    ConstExpr.evalBranchTarget, ConstExpr.interp!, Labels.label!_of_label? hskip]
  by_cases ha0 : a = 0
  · rw [ite_eq_left (by rw [ha0]; rfl)]
    exact .done _ ⟨hIskip ha0, ha1, by rw [ite_eq_left ha0]; exact ⟨rfl, rfl⟩⟩
  · rw [ite_eq_right (by simpa [← Int64.toBitVec_inj] using ha0)]
    refine AlwaysRun.step_at R hk3 (hI3 ha0) (fun h' => hH _ h' 3 (by omega) rfl) ha1 ?_
    simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
      MachineData.setRegOrZr, RegOrZr.X30, setRegOrZr_low_reg, getRegOrZr_low_reg,
      getXReg_setXReg_self, Step.range, RegWidth.bits, BitVec.setWidth_eq, ofInt_signed,
      ofInt_int64_toInt]
    refine .done _ ⟨hIcall ha0, by simpa [SpAligned, SP_setXReg] using ha, ?_⟩
    rw [ite_eq_right ha0]
    exact ⟨by simp, rfl⟩

end Steps

/-- **An avoiding veneer's run is a guarded aligned run that keeps `I`**, never stepping from a
`Halt` state: the veneer avoids `Halt` and the states outside `I` at every state it steps from,
and `I` holds of its arrival at `a` (`hI`, for the arrival `Keeps` from the start allows). Between
the two the veneer may write memory and restore it; only `I` is kept at those states. -/
theorem AlignedVeneerAvoiding.always [PACFunction] {R : SymbolResolver} {E : Executable}
    {T a : Int64} {I : MachineState → Prop}
    {Halt : MachineState → Prop} {Pv : MachineData → Prop}
    (hV : AlignedVeneerAvoiding R E T a (fun st => Halt st ∨ ¬I st) Pv) {s : MachineData}
    (hP : Pv s) (ha : SpAligned s)
    (hI : ∀ st : MachineState, st.pc = a → Keeps [.X16, .X17] s st.data → SpAligned st.data →
      I st) :
    Always I (gstepUntil (alignedMachine R) SpAligned E Halt)
      (fun st => st.pc = a ∧ Keeps [.X16, .X17] s st.data ∧ SpAligned st.data) ⟨s, T⟩ :=
  eventually_weaken _ _ _ _ (fun st h => ⟨hI st h.1 h.2.1 h.2.2, h⟩)
    (Eventually.mono_trans (fun _ _ h => ⟨Classical.not_not.mp (not_or.mp h.1).2,
      (not_or.mp h.1).1, fun _ _ _ => h.2.2.1, h.2.2⟩) (hV s hP ha))

/-- An avoiding veneer avoids less: `AlignedVeneerAvoiding` is antitone in `Avoid`. -/
theorem AlignedVeneerAvoiding.mono [PACFunction] {R : SymbolResolver} {E : Executable} {T a : Int64}
    {Avoid Avoid' : MachineState → Prop} {Pv : MachineData → Prop}
    (hA : ∀ st, Avoid' st → Avoid st)
    (h : AlignedVeneerAvoiding R E T a Avoid Pv) : AlignedVeneerAvoiding R E T a Avoid' Pv :=
  fun s hP hs => Eventually.mono_trans (fun st _ h => ⟨fun h' => h.1 (hA st h'), h.2⟩) (h s hP hs)

/-- A veneer is an avoiding one for an `Avoid` that never holds. -/
theorem AlignedVeneer.toAvoiding [PACFunction] {R : SymbolResolver} {E : Executable}
    {T a : Int64} {P : DataMem → Prop}
    (h : AlignedVeneer R E T a P) {Avoid : MachineState → Prop} (hA : ∀ st, ¬Avoid st) :
    AlignedVeneerAvoiding R E T a Avoid fun s => P s.dmem := fun s hP hs =>
  Eventually.mono_trans (fun st _ h => ⟨hA st, h⟩) (h s hP hs)

/-- The continuation is not one of the call's own addresses. -/
theorem Frame.ret_not_mem_callAddrs (cm : CodeModel) (nullable : Bool) (P : Int64) :
    P + callBytes cm nullable ∉ Frame.callAddrs cm nullable P := by
  cases nullable <;> simp [Frame.callAddrs, callBytes, CodeModel.callAccess]

/-- **The call's boundaries**: `CallRule`'s `Halt`, the return to the continuation or the enclosing
run's `Stop`, holds at none of the call's own addresses when `Stop` does not. -/
theorem Frame.halt_not_mem_callAddrs {cm : CodeModel} {nullable : Bool} {P : Int64}
    {Stop : MachineState → Prop} (hStop : ∀ st, Stop st → st.pc ∉ Frame.callAddrs cm nullable P)
    (B : BitVec 64) :
    ∀ st, (Frame.Returned (P + callBytes cm nullable) B st ∨ Stop st) →
      st.pc ∉ Frame.callAddrs cm nullable P
  | _, .inl h => h.1 ▸ Frame.ret_not_mem_callAddrs cm nullable P
  | st, .inr h => hStop st h

/-- **The call sequence, as a guarded aligned run that keeps `I`**: the stronger form of
`call_correct` that `CallRule` needs (`Always I` under `gstepUntil … Halt`, not only a run).
From a call-site state `s` with `sp` aligned and the call's memory (`CallReady`), every guarded
aligned run of the unit that never steps from a `Halt` state keeps the state invariant `I` at
every state and ends aligned (`Halt` is a boundary on the steps: a taken call ends at the callee's
entry whether or not `Halt` holds there), either at the continuation `ret` with only `x16`
changed, to 0 (the call skipped: a nullable `sym` bound to 0), or at the callee's entry `a`
(`Called`) with, on the GOT path, `x16 = a` and `x17` and the flags as at the call. The premises:
* `call_correct`'s on the unit: the AArch64 layout, `a` 4-aligned unless skipped, and on the GOT
  path `sym`'s slot (`_hnull`, `_hval` and `_hsite`, which make `a` the binding and `off` the
  linked field, are not needed for the run and not taken);
* `Halt` holds at none of the call's own addresses (`Frame.callAddrs`), so no step of the call
  is from a `Halt` state (`Frame.halt_not_mem_callAddrs` for `CallRule`'s);
* `I` holds at the call sequence's own states (`Frame.CallSeqState`: `s`, but for `x16` on the
  GOT path, at the call's own addresses) and at the states it ends in: the skipped call's
  continuation, and every callee entry the call can reach (`Called`, with the GOT path's `x16`,
  `x17` and flags). An invariant of memory, such as the caller's unwind cells, holds at all of
  them (`Frame.CallSeqState.keeps`): the emitted call instructions write no memory. A veneer may
  (and restore it before reaching `a`); at its states `I` comes from the veneer premise;
* on the direct path, a veneer from `P + off` to `a` that avoids `Halt` and the states outside
  `I`, from every state satisfying `Pv`, which the state the `bl` leaves (`x30 = ret`) does. -/
theorem callSeq_always [PACFunction] (M : LinkModel) (cm : CodeModel) (nullable : Bool)
    (sym skip : Kraken.Label)
    (off : Int64) (before rest : Code)
    [WellFormedLayout (callUnit before cm nullable sym skip off rest)]
    (a slot : Int64) (Rest : DataMem → Prop) (I : MachineState → Prop) (Halt : MachineState → Prop)
    (Pv : MachineData → Prop) (s : MachineData) :
    let U := callUnit before cm nullable sym skip off rest
    let X := U.toExecutable
    let P := U.toExecutable.addrOf before.length
    let ret := P + callBytes cm nullable
    let acc := CodeModel.callAccess cm nullable
    let Reach : MachineData → Prop := fun t' =>
      acc = .gotCall → t'.regs.X16 = a.toUInt64 ∧ t'.regs.X17 = s.regs.X17 ∧ t'.status = s.status
    A64Layout U →
    (¬(nullable = true ∧ a = 0) → a.toBitVec.toNat % 4 = 0) →
    (acc = .gotCall → M.got sym = some slot) →
    (∀ st, Halt st → st.pc ∉ Frame.callAddrs cm nullable P) →
    (acc = .branch →
      AlignedVeneerAvoiding M.resolver X (P + off) a (fun st => Halt st ∨ ¬I st) Pv) →
    (acc = .branch → Pv { s with regs := s.regs.setXReg .X30 ret.toUInt64 }) →
    (s.dmem =⋆ LinkModel.CallReady acc slot a Rest) →
    (∀ u, Frame.CallSeqState cm nullable P a slot s u → I u) →
    (nullable = true ∧ a = 0 → I ⟨{ s with regs := s.regs.setXReg .X16 0 }, ret⟩) →
    (¬(nullable = true ∧ a = 0) → ∀ st, Called a ret s st → Reach st.data → I st) →
    SpAligned s →
    Always I (gstepUntil (alignedMachine M.resolver) SpAligned X Halt)
      (fun st => SpAligned st.data ∧ if nullable = true ∧ a = 0 then
          st.pc = ret ∧ st.data = { s with regs := s.regs.setXReg .X16 0 }
        else Called a ret s st ∧ Reach st.data)
      ⟨s, P⟩ := by
  intro U X P ret acc Reach h4 halign hslot hHalt hV hPv h_mem hI hIskip hIcall ha
  -- The call's instructions are at `P`, `P + 4`, …: the layout is A64's.
  have hinstrs : ∀ j, (∀ i < j, ∃ ins, U[before.length + i]? = some (.instr ins)) →
      U.toExecutable.addrOf (before.length + j) = P + Int64.ofNat (4 * j) :=
    fun j hj => addrOf_instrs h4.1 before.length hj
  cases nullable
  · -- `bl`, by `off`, then the veneer to `a`.
    have hk : U[before.length]? = some (.instr ⟨.W64, .BL (.int64 off)⟩) := by
      have := getElem?_mid before (linkedCall cm false sym skip off ++ rest) 0
      rw [Nat.add_zero] at this
      rw [this]; rfl
    have hret : U.toExecutable.addrOf (before.length + 1) = ret :=
      (hinstrs 1 fun | 0, _ => ⟨_, hk⟩).trans rfl
    refine blRel_runs_aligned M.resolver hk (hI _ rfl)
      (fun h' => hHalt _ h' (by simp only [Frame.callAddrs, CodeModel.callAccess,
        Bool.false_eq_true, ite_false, List.mem_singleton]; rfl)) ha ?_
    rw [hret]
    have hs1 : SpAligned { s with regs := s.regs.setXReg .X30 ret.toBitVec } := by
      simpa [SpAligned, SP_setXReg] using ha
    -- The veneer's arrival is a callee entry the call reaches.
    have hcalled : ∀ st : MachineState, st.pc = a →
        Keeps [.X16, .X17] { s with regs := s.regs.setXReg .X30 ret.toBitVec } st.data →
        Called a ret s st := fun st hpc hk' => by
      refine ⟨hpc, halign (by simp), ?_, (Keeps.setXReg [.X16, .X17, .X30] s (r := .X30)
        (by simp) _).trans (hk'.mono (by simp))⟩
      rw [hk'.xreg (r := .X30) (by simp)]
      simp only [getXReg_setXReg_self]; rfl
    have hreach : ∀ st : MachineState, Reach st.data := fun _ h => by
      simp [acc, CodeModel.callAccess] at h
    refine eventually_weaken _ _ _ _ ?_ ((hV rfl).always (hPv rfl) hs1
      fun st hpc hk' _ => hIcall (by simp) st (hcalled st hpc hk') (hreach st))
    rintro st ⟨hIst, hpc, hk', hsa⟩
    refine ⟨hIst, hsa, ?_⟩
    simp only [Bool.false_eq_true, false_and, ite_false]
    exact ⟨hcalled st hpc hk', hreach st⟩
  · -- The GOT call: `adrp`, `ldr`, `cbz` (skipping when the slot holds 0), `blr`.
    have hmid (j : Nat) : U[before.length + j]? = (Seq.gotCall sym skip ++ rest)[j]? :=
      getElem?_mid before (linkedCall cm true sym skip off ++ rest) j
    have hk := hmid 0
    rw [Nat.add_zero] at hk
    have hk1 := hmid 1
    have hk2 := hmid 2
    have hk3 := hmid 3
    simp only [Seq.gotCall, List.cons_append, List.getElem?_cons_zero,
      List.getElem?_cons_succ] at hk hk1 hk2 hk3
    have hall : ∀ i < 4, ∃ ins, U[before.length + i]? = some (.instr ins) := fun
      | 0, _ => ⟨_, hk⟩ | 1, _ => ⟨_, hk1⟩ | 2, _ => ⟨_, hk2⟩ | 3, _ => ⟨_, hk3⟩
    have hret : U.toExecutable.addrOf (before.length + 4) = ret :=
      (hinstrs 4 hall).trans rfl
    have hA1 : U.toExecutable.addrOf (before.length + 1) = P + 4 :=
      (hinstrs 1 fun i hi => hall i (by omega)).trans rfl
    have hA2 : U.toExecutable.addrOf (before.length + 2) = P + 8 :=
      (hinstrs 2 fun i hi => hall i (by omega)).trans rfl
    have hA3 : U.toExecutable.addrOf (before.length + 3) = P + 12 :=
      (hinstrs 3 fun i hi => hall i (by omega)).trans rfl
    have hskip : U.toExecutable.labels.label? skip =
        some (U.toExecutable.addrOf (before.length + 4)) := by
      letI l₂ : WellFormedLayout (linkedCall cm true sym skip off ++ rest) :=
        WellFormedLayout.drop before
      have h1 : (linkedCall cm true sym skip off ++ rest).toExecutable.labels.label? skip =
          some ((linkedCall cm true sym skip off ++ rest).toExecutable.addrOf 4) :=
        Kraken.label?_eq_some_addrOf (by
          change (Seq.gotCall sym skip ++ rest).findIdx? _ = some 4
          simp [Seq.gotCall, List.findIdx?_cons])
      have h2 := Kraken.labels_append_right_subset before
        (linkedCall cm true sym skip off ++ rest) skip _ h1
      exact h2.trans (congrArg some
        (VerifiedAsm.Layout.addrOf_drop before (linkedCall cm true sym skip off ++ rest) 4))
    have hH : ∀ st, Halt st → ∀ j < 4, st.pc ≠ U.toExecutable.addrOf (before.length + j) := by
      intro st h j hj heq
      apply hHalt st h
      rw [heq, hinstrs j fun i hi => hall i (by omega)]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        simp [Frame.callAddrs, CodeModel.callAccess] <;> rfl
    have hcalled : a ≠ 0 →
        Called a ret s
          ⟨{ s with regs := (s.regs.setXReg .X16 a.toBitVec).setXReg .X30 ret.toBitVec }, a⟩ :=
      fun ha0 =>
      ⟨rfl, halign fun h => ha0 h.2, by simp only [getXReg_setXReg_self]; rfl,
        (Keeps.setXReg [.X16, .X17, .X30] s (r := .X16) (by simp) _).trans
          (Keeps.setXReg [.X16, .X17, .X30] _ (r := .X30) (by simp) _)⟩
    have hreach :
        Reach { s with regs := (s.regs.setXReg .X16 a.toBitVec).setXReg .X30 ret.toBitVec } :=
      fun _ => ⟨rfl, rfl, rfl⟩
    have h := gotCall_runs_aligned M.resolver sym skip (hslot rfl) hk hk1 hk2 hk3 hskip h_mem
      (I := I) (Halt := Halt) (hI _ (Or.inl rfl))
      (by rw [hA1]; exact hI _ (Or.inr (Or.inl rfl)))
      (by rw [hA2]; exact hI _ (Or.inr (Or.inr (Or.inl rfl))))
      (fun ha0 => by rw [hA3]; exact hI _ (Or.inr (Or.inr (Or.inr ⟨ha0, rfl⟩))))
      (fun ha0 => by
        rw [hret]
        have := hIskip ⟨rfl, ha0⟩
        rw [ha0]
        exact this)
      (fun ha0 => by
        rw [hret]
        exact hIcall (fun h => ha0 h.2) _ (hcalled ha0) hreach)
      hH ha
    rw [hret] at h
    refine eventually_weaken _ _ _ _ ?_ h
    rintro st ⟨hIst, hsa, hst⟩
    refine ⟨hIst, hsa, ?_⟩
    by_cases ha0 : a = 0
    · rw [ite_eq_left ha0] at hst
      rw [ite_eq_left ⟨rfl, ha0⟩]
      obtain ⟨hpc, hd⟩ := hst
      exact ⟨hpc, by rw [hd, ha0]; rfl⟩
    · rw [ite_eq_right ha0] at hst
      rw [ite_eq_right fun h => ha0 h.2]
      obtain ⟨hpc, hd⟩ := hst
      obtain ⟨d, pc⟩ := st
      simp only at hpc hd
      subst hpc hd
      exact ⟨hcalled ha0, hreach⟩

/-- **`call_correct`, aligned** (`CallCorrectAligned`, stated in `AArch64Asm.Frame.Spec`):
`callSeq_always` with no invariant, nothing to stop at and the veneer `AlignedVeneer`. -/
theorem call_correct_aligned [PACFunction] : CallCorrectAligned := by
  intro M cm nullable sym skip off before rest _ null a T slot Rest s U X P ret h4 _hnull _hval
    halign _hsite hslot hV h_mem ha
  have h := callSeq_always M cm nullable sym skip off before rest a slot Rest (fun _ => True)
    (fun _ => False) (fun s' => Rest s'.dmem) s h4 halign hslot (fun _ h => h.elim)
    (fun hb => (hV hb).toAvoiding fun _ h => h.elim id fun h => h trivial)
    (fun hb => by rw [hb] at h_mem; exact h_mem) h_mem (fun _ _ => trivial) (fun _ => trivial)
    (fun _ _ _ _ => trivial) ha
  refine eventually_weaken _ _ _ _ ?_ (Eventually.mono_trans (fun _ _ h => h.2.2.2) h)
  rintro st ⟨-, hsa, hst⟩
  refine ⟨hsa, ?_⟩
  by_cases hc : nullable = true ∧ a = 0
  · rw [ite_eq_left hc] at hst ⊢; exact hst
  · rw [ite_eq_right hc] at hst ⊢; exact hst.1

end AArch64Asm
