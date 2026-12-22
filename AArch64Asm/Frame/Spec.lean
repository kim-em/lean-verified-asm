/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.AArch64.AAPCS64
public import Kraken.AArch64.Sep
public import AArch64Asm.Frame.Code
public import AArch64Asm.Call.Varargs
public import AArch64Asm.Link.Lowering
public import AArch64Asm.Guarded
public import AArch64Asm.StepLemmas
import all Kraken.Separation

/-!
# The AArch64 frame and call contracts

The contracts of the frame code (`AArch64Asm.Frame.Code`), of calls from a frame and of
`va_start` (`AArch64Asm.Call.Varargs`), stated in milestone 17, step 17.5. Milestone 19 proves
them: `enter_correct`, `leave_correct` and `leave_preservesMem` (`AArch64Asm.Frame.Proof.Enter`),
`function_correct` (`AArch64Asm.Frame.Proof.Function`), `callRule_correct` for every frame with
a record (`AArch64Asm.Frame.Proof.Call`), `call_correct_aligned` (`AArch64Asm.Link.Aligned`),
and `start_correct` and `frameStart_correct` (`AArch64Asm.Frame.Proof.Varargs`). The execution
test `tests/A64BlockInvariantsTests.lean` runs pieces of the frame code in Kraken's semantics:
`Frame.enter`, the two epilogues, `gpSaveProg` and `Frame.vaStart`, not whole function bodies or
linked calls. Every
address comes from the frame's `Geometry` (`AArch64Asm.Frame.Layout`); none is recomputed here.

**Aligned runs.** AAPCS64 ("The stack") requires `sp` to be 16-byte aligned at a public
interface and wherever memory is accessed through `sp`. The contracts require more, an aligned
`sp` at every instruction boundary: a restriction of these runs, not an ABI rule. `alignedStep R e`
is Kraken's AArch64 `step1 e`, linked against the resolver `R`, restricted to states with
`sp % 16 = 0` (`SpAligned`); it
constrains the state of every step a run *leaves*, but not the state it stops in, so every run
contract below also has `SpAligned` in its final state (`LeavePreservesMem`, a statement about
memory only, does not), and the two together are "`sp` is aligned at every instruction boundary"
(`aligned_run_all`, proved).
`alignedMachine R` is the `VerifiedAsm.Machine` over `alignedStep R` (the clobbers of
`AArch64Asm.machine`), with its lift laws proved from the guarded machine's step laws, so
`Verified`, `seq` and the guarded runs (`alignedGuardedMachine`) work over it unchanged.

**The frame invariant.** `FrameInvS cfg e S R ra t s` is the state in the body of a function
entered in `t` (entry `sp` `E`, the CFA) with `AAPCS64.Call (stackNeed cfg e t) R ra t`: `E` is
16-aligned and has room for the frame, its realignment gap and `e` bytes for callees; `sp` is the
body's `B`; `x29 = E − fpToCfa` with a frame pointer; without a record, `x30` is still `ra` and
`x29` the caller's; every callee-saved register the frame does not save is as on entry; and
memory is the frame's own parts (`FrameParts`: the general-purpose save area holding the entry
`x_NGRN`–`x7`, the saved registers' entry values, the record `(t.x29, ra)`, the padding and the
realignment gap), the body area `[B + bodyBase, B + bodyBase + A_b)` (exactly those bytes,
`BodyArea`) with contents described by `S`, the callees' reservation `Reserve e B` and the rest
`R`. `areas_disjoint` (step 17.3) makes these tile `[B − e, E)`, so the reservation
`Reserve (stackNeed cfg e t) E` splits exactly into them.
`FrameInv` is the instance `S = Owned A_b (B + bodyBase)` (`frameInv_eq`).

**The contracts** (all `Prop`s; `tests/ModuleUse.lean` unfolds them from a downstream module):
* `EnterContract c`: the prologue, from `AAPCS64.Call` to `FrameInv ∧ SameArgs ∧ SpAligned`;
* `LeaveContract c`: the epilogue (without `ret`), from `FrameInv` to `AfterLeave`, changing
  only `leaveClobbers`, with final memory equal to the initial memory (`LeavePreservesMem`, its
  memory half);
* `FunctionContract c parts`: prologue, body and epilogue (`fnProg`, the code
  `Frame.function` emits, for `parts` it accepted), linked (`LinkedAs`, a shape relation: a symbolic `bl` may be replaced by a `bl` with
  some displacement, which need not reach its symbol; `FunctionContract` has no binding
  premise, its body premise checking a call's actual target against `ValidEntry` and `BodyInv`,
  while `CallRule` has the binding premises a caller may use in proving it; the executable
  `CallRule` runs in), from `AAPCS64.Call` to `pc = ra ∧ AAPCS64.Ret ∧ Q`, for a body whose
  every guarded aligned run reaches an epilogue (the final one or an `earlyReturn`'s) in
  `FrameInv` with `Q`, keeping the unwind cells and the live unwind registers (`x30` and `x29`
  without a record, `x29` with a frame pointer) and entering only valid callees (`ValidEntry`, a
  parameter excluding the function's own code past its entry) at every state of the
  activation's body (`BodyInv`);
* `CallRule cfg`: a call `CodeModel.call` emits, as linked in its unit, from the caller's
  call-site states `Pre` (each in `FrameInvS` with the outgoing arguments at the body area's
  bottom), given the callee's contract unless the call is skipped (`CalleeContract`: from the
  entry `AAPCS64.Call` with the arguments at `sp`, every guarded aligned run stops at the first
  return to the continuation with `AAPCS64.Ret` and the argument area still owned, the
  caller's locals still in their place (`LocalArea`), and the result facts `Mres t'` of the callee's
  entry `t'`), reaches the callee's actual entry `t'` and from there the first return to the
  continuation in `FrameInvS` with `Mres t'`, or skips the call (a null weak reference) with only
  `x16` changed; the callee's contract is asked only of entries the call can reach (`Reach`), the
  veneer's only of the state the `bl` leaves; both phases stop at the return or the enclosing run's
  `Stop`, which the veneer (`AlignedVeneerAvoiding`) and the callee do not cross early, and a taken
  call's callee is not its continuation; the veneer and the callee are in none of the caller's own
  states `Own` at the caller's `sp` (`StaysOut`, decision 29; for a function, `OwnState`: at its
  code, `fnCode`, unless at a CIE-row address, `cieCode`, as the nested activation's boundary,
  `NestedAt`), so every own state of the call there is the return or one of the call sequence's own
  (`CallStaysOut`);
* `CallCorrectAligned`: `call_correct` (`AArch64Asm.Link.Lowering`) for aligned runs, through
  an `AlignedVeneer` (proved: `call_correct_aligned`, in `AArch64Asm.Link.Aligned`);
* `StartContract s o`: `Varargs.start s o` (so `Frame.vaStart`) stores the `va_list` of
  section 2 of the plan, at a destination disjoint from the live general-purpose save area,
  changing only `StartOps.clobbers o`.
* `FrameStartContract cfg v`: `Frame.vaStart v` in a frame's body, with the `va_list` in the
  body area or the rest, so disjoint from all the frame's own data, back in `FrameInvS`.

Proved here: `alignedMachine`'s lift laws, `alignedGuardedMachine`, `aligned_run_all`
(over the core's `VerifiedAsm.Always`), `StaysOut.of_false`,
`bodyFrags_prog` and `fnFrag_prog` (the function's fragment, whose CFI the unwind rows are read
from, has the function's code), `rowsScan_eq` and `rowsScan_getElem` (the one-pass rows
`fnRows` are `rowAt`'s), `CallSeqState.keeps` (a
call sequence's own state is the call site's but for `x16`),
`AlignedVeneer.refl`, `frameInv_eq`, `FrameInvS.toFrameInv`, `FrameInvS.body_nonempty` (the body
area's footprint is fixed), `LinkedAs.refl`, `LinkedAs.length_eq`, `LinkedAs.append` and
`linkedAs_call` (a function's calls, linked, give `CallRule`'s unit),
`AlignedVeneerAvoiding.toAlignedVeneer` and `.refl`, `not_returned_of_pc_ne` (a call's entry
is not a return), `FrameInvS.unwindCells` (the body
invariant's cells hold in the frame invariant), `StartContract.va_ne_save` (no `va_list` at the
save area), `Called.not_returned` (a callee entry is
not a return when `a ≠ ret`), `Geometry.bodyArea_of_parts` (the memory a callee returns is the body
area `FrameInvS` needs back), `CallRule.callee_of_skipped` and `CalleeContract.of_eq` (the call
rule's callee premise asks nothing of a skipped call, and only of the caller's call-site states),
`FrameInvS.sp_aligned` (`sp` is 16-byte aligned in the body of every frame, realigned or not),
`FrameInvS.vaStart_operands` (a frame's `VaStart` operands evaluate, in the body, to the
`save = E − G` and `cfa = E` that `StartContract` takes) and `LeaveContract.preservesMem`.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Std.ExtHashMap

@[expose] public section

namespace AArch64Asm

open VerifiedAsm
open AArch64Asm.Link

section Aligned

variable [PACFunction]

/-! ## Aligned runs -/

/-- **A step from an aligned state**: Kraken's AArch64 `step1` linked against `R`, from a state
whose `sp` is 16-byte aligned. A run of it is aligned in every state it leaves; its final state
is not constrained, so contracts state `SpAligned` there too (`aligned_run_all`). -/
def alignedStep (R : SymbolResolver) (e : Executable) (st : MachineState)
    (post : @Post MachineState) : Prop :=
  SpAligned st.data ∧ @step1 _ R e st post

/-- An aligned run of a label-closed `p` is one of a program `q` that resolves `p`'s labels the
same and has `p`'s directives, after zero-size ones, at `p`'s addresses: the guarded machine's
step laws at `R` (`step1_mono`, `step1_inert`), as `GEventually.mono_of_zeroSizePrefix` uses
them. The guard is on the state, not the program, so it carries over unchanged. -/
theorem alignedEventually_mono (R : SymbolResolver) {p q : Kraken.AArch64.Program}
    [Layout p] [Layout q]
    (hlabels : p.toExecutable.labels ⊆ q.toExecutable.labels) (hbound : machine.Closed p)
    (hdirs : ∀ pc, Kraken.Program.ContainsAddr p pc →
      Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress pc)
        (p.toExecutable.directivesAtAddress pc))
    {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (alignedStep R p.toExecutable) post init) :
    Eventually (alignedStep R q.toExecutable) post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    obtain ⟨ha, hstep⟩ := hstep
    by_cases hpc : Kraken.Program.ContainsAddr p s.pc
    · exact .step s mid_p ⟨ha, step1_mono R hlabels hbound s mid_p (hdirs s.pc hpc) hstep⟩ ih
    · exact ih s (step1_inert R s mid_p (zeroSizePrefix_nil_of_not_containsAddr hpc) hstep)

theorem alignedEventually_append_left (R : SymbolResolver) (p₁ p₂ : Kraken.AArch64.Program)
    [layout : WellFormedLayout (p₁ ++ p₂)] (hbound : machine.Closed p₁)
    (post : MachineState → Prop) (init : MachineState)
    (h : letI := layout.take p₁
      Eventually (alignedStep R p₁.toExecutable) post init) :
    Eventually (alignedStep R (p₁ ++ p₂).toExecutable) post init :=
  letI := layout.take p₁
  alignedEventually_mono R (Kraken.labels_append_left_subset p₁ p₂) hbound
    (fun pc hpc => ⟨[], by rw [Kraken.Program.directivesAtAddress_append_left p₁ p₂ pc hpc]; rfl,
      by simp⟩) h

theorem alignedEventually_append_right (R : SymbolResolver) (p₁ p₂ : Kraken.AArch64.Program)
    [layout : WellFormedLayout (p₁ ++ p₂)] (hbound : machine.Closed p₂)
    (post : MachineState → Prop) (init : MachineState)
    (h : letI := layout.drop p₁
      Eventually (alignedStep R p₂.toExecutable) post init) :
    Eventually (alignedStep R (p₁ ++ p₂).toExecutable) post init :=
  letI := layout.drop p₁
  alignedEventually_mono R (Kraken.labels_append_right_subset p₁ p₂) hbound
    (Kraken.Program.directivesAtAddress_append_right p₁ p₂) h

/-- **The aligned AArch64 machine, linked against `R`**: `AArch64Asm.machine` with `alignedStep R`
as its step (`alignedMachine SymbolResolver.empty` for unlinked code, as `machine`). Its lift laws
are derived from the guarded machine's step laws (`alignedEventually_append_left`, `_right`);
`FragmentSpec.of_eq` is the core's, for every machine. -/
abbrev alignedMachine (R : SymbolResolver) : Machine where
  A := aarch64
  Data := MachineData
  step := alignedStep R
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
  lift_left p₁ p₂ l hc post init h := @alignedEventually_append_left _ R p₁ p₂ l hc post init h
  lift_right p₁ p₂ l hc post init h := @alignedEventually_append_right _ R p₁ p₂ l hc post init h

/-- Guarded aligned runs: the calls are `guardedMachine`'s, and its step laws, at `R`, carry over
(the alignment guard is on the state). -/
instance alignedGuardedMachine {R : SymbolResolver} : GuardedMachine (alignedMachine R) where
  isCall := isCall
  isCall_instr := GuardedMachine.isCall_instr (M := machine)
  step_mono hlabels hbound st P hz h := ⟨h.1, step1_mono R hlabels hbound st P hz h.2⟩
  step_inert st P hz h := step1_inert R st P hz h.2

/-- **`sp` is aligned at every instruction boundary** of an aligned run whose final states are
aligned: every state of every run of `step1 e` (linked against `R`), the last included, has
`sp % 16 = 0`. -/
theorem aligned_run_all {R : SymbolResolver} {e : Executable} {post : MachineState → Prop}
    {init : MachineState} (h : Eventually (alignedStep R e) post init)
    (hpost : ∀ st, post st → SpAligned st.data) :
    Always (fun st => SpAligned st.data) (@step1 _ R e) post init := by
  induction h with
  | done s hp => exact .done s ⟨hpost s hp, hp⟩
  | step s mid hs _ ih => exact .step s mid ⟨hs.1, hs.2⟩ ih

/-- The converse: a run aligned in every state is an aligned run. -/
theorem Always.alignedStep {R : SymbolResolver} {e : Executable} {post : MachineState → Prop}
    {init : MachineState} (h : Always (fun st => SpAligned st.data) (@step1 _ R e) post init) :
    Eventually (alignedStep R e) post init := by
  induction h with
  | done s hp => exact .done s hp.2
  | step s mid hs _ ih => exact .step s mid hs ih

/-! ## Aligned calls -/

/-- An aligned step from a state whose PC is not `a`: runs of it stop at the first visit to `a`
(`Link.stepUntil`, aligned). -/
def alignedStepUntil (R : SymbolResolver) (E : Executable) (a : Int64) (st : MachineState)
    (next : MachineState → Prop) : Prop :=
  st.pc ≠ a ∧ alignedStep R E st next

/-- **The call-resolution assumption, aligned**: `Link.Veneer`, for aligned runs that start
aligned. From every state whose memory satisfies `P` and whose `sp` is 16-byte aligned, control
at `T` reaches `a` by an aligned run, at the first visit to `a`, changing only `x16`, `x17` and
the flags, with `sp` aligned there. `Veneer` checks its clobbers only on arrival, so it allows a
stub that moves `sp` and puts it back; this does not. That the linker's PLT entries and veneers
keep `sp` aligned is part of the assumption `Veneer` already makes. -/
def AlignedVeneer (R : SymbolResolver) (E : Executable) (T a : Int64) (P : DataMem → Prop) :
    Prop :=
  ∀ s, P s.dmem → SpAligned s →
    Eventually (alignedStepUntil R E a)
      (fun st => st.pc = a ∧ Keeps [.X16, .X17] s st.data ∧ SpAligned st.data) ⟨s, T⟩

/-- A call to a definition reached directly: no veneer. The aligned entry is what makes it
hold: the zero-step run's state is the entry state. -/
theorem AlignedVeneer.refl (R : SymbolResolver) (E : Executable) (a : Int64)
    (P : DataMem → Prop) : AlignedVeneer R E a a P :=
  fun s _ hs => .done _ ⟨rfl, Keeps.refl _ s, hs⟩

/-- An `alignedStepUntil` step from a state outside `Avoid`: runs of it stop at the first visit
to `a` and never step from an `Avoid` state. -/
def alignedStepAvoiding (R : SymbolResolver) (E : Executable) (a : Int64)
    (Avoid : MachineState → Prop) (st : MachineState) (next : MachineState → Prop) : Prop :=
  ¬Avoid st ∧ alignedStepUntil R E a st next

/-- **An aligned veneer that avoids `Avoid`**: `AlignedVeneer`, whose runs moreover never step
from a state in `Avoid` before reaching `a`. A call uses it with `Avoid` its stop condition (the
return to its continuation, and the enclosing run's): a stub that passed through the
continuation would otherwise be a return before the callee ran. `P` is on the whole state the
veneer starts from (a call states it from the state its `bl` actually produces). -/
def AlignedVeneerAvoiding (R : SymbolResolver) (E : Executable) (T a : Int64)
    (Avoid : MachineState → Prop) (P : MachineData → Prop) : Prop :=
  ∀ s, P s → SpAligned s →
    Eventually (alignedStepAvoiding R E a Avoid)
      (fun st => st.pc = a ∧ Keeps [.X16, .X17] s st.data ∧ SpAligned st.data) ⟨s, T⟩

/-- An avoiding veneer is a veneer. -/
theorem AlignedVeneerAvoiding.toAlignedVeneer {R : SymbolResolver} {E : Executable}
    {T a : Int64} {Avoid : MachineState → Prop} {P : DataMem → Prop}
    (h : AlignedVeneerAvoiding R E T a Avoid fun s => P s.dmem) :
    AlignedVeneer R E T a P := fun s hP hs => by
  generalize h0 : (⟨s, T⟩ : MachineState) = init
  have := h s hP hs
  rw [h0] at this
  clear h0
  induction this with
  | done st hp => exact .done st hp
  | step st mid hstep _ ih => exact .step st mid hstep.2 ih

/-- A direct call needs no veneer, whatever it avoids. -/
theorem AlignedVeneerAvoiding.refl (R : SymbolResolver) (E : Executable) (a : Int64)
    (Avoid : MachineState → Prop) (P : MachineData → Prop) :
    AlignedVeneerAvoiding R E a a Avoid P :=
  fun s _ hs => .done _ ⟨rfl, Keeps.refl _ s, hs⟩

/-- **`call_correct`, aligned (proved: `call_correct_aligned`, in `AArch64Asm.Link.Aligned`)**: the
same call, from a state whose `sp` is 16-byte aligned, through an `AlignedVeneer`, by an aligned
run, whose final state is aligned too (stated: so `aligned_run_all` applies directly). -/
def CallCorrectAligned : Prop :=
  ∀ (M : LinkModel) (cm : CodeModel) (nullable : Bool) (sym skip : Kraken.Label) (off : Int64)
    (before rest : Code) [WellFormedLayout (callUnit before cm nullable sym skip off rest)]
    (null : Kraken.Label → Bool) (a : Int64) (T : Kraken.Label → Int → Int → Option Int)
    (slot : Int64) (Rest : DataMem → Prop) (s : MachineData),
    let U := callUnit before cm nullable sym skip off rest
    let X := U.toExecutable
    let P := U.toExecutable.addrOf before.length
    let ret := P + callBytes cm nullable
    A64Layout U → null sym = nullable → M.addrValue null sym = some a →
    (¬(nullable = true ∧ a = 0) → a.toBitVec.toNat % 4 = 0) →
    (CodeModel.callAccess cm nullable = .branch → M.Call26At null T P sym off) →
    (CodeModel.callAccess cm nullable = .gotCall → M.got sym = some slot) →
    (CodeModel.callAccess cm nullable = .branch → AlignedVeneer M.resolver X (P + off) a Rest) →
    (s.dmem =⋆ LinkModel.CallReady (CodeModel.callAccess cm nullable) slot a Rest) →
    SpAligned s →
    Eventually (alignedStep M.resolver X)
      (fun st => SpAligned st.data ∧ if nullable = true ∧ a = 0 then
          st.pc = ret ∧ st.data = { s with regs := s.regs.setXReg .X16 0 }
        else Called a ret s st)
      ⟨s, P⟩

end Aligned

/-! ## The frame's memory -/

namespace Frame

/-- The 8 bytes at `a` hold `v` (little-endian, as `str` and `stp` store a register). -/
abbrev Cell (v : UInt64) (a : BitVec 64) : Mem 64 → Prop :=
  Eq ((Int.toBytes 8 v.toBitVec.toInt).At a)

/-- The 8 bytes at `a` hold the return address `ra`. -/
abbrev RaCell (ra : Int64) (a : BitVec 64) : Mem 64 → Prop :=
  Eq ((Int.toBytes 8 ra.toInt).At a)

/-- The separating conjunction of a list of predicates. -/
def sepAll : List (Mem 64 → Prop) → Mem 64 → Prop
  | [] => emp
  | p :: ps => p ⋆ sepAll ps

/-- Stack arguments `args` (in their memory layout) at `a`. -/
abbrev Args (args : List UInt8) (a : BitVec 64) : Mem 64 → Prop := Eq (args.At a)

/-- `E − k`, the address `k` bytes below `E`. -/
abbrev below (E : BitVec 64) (k : Nat) : BitVec 64 := E - BitVec.ofNat 64 k

namespace Geometry

variable (g : Geometry)

/-- `B`, the body's `sp`, for the entry `sp` `E`. -/
def bodySp (E : BitVec 64) : BitVec 64 := .ofNat 64 (g.bodyFromE E.toNat)

/-- The body area's start, `B + bodyBase`. -/
def bodyAddr (E : BitVec 64) : BitVec 64 := g.bodySp E + .ofNat 64 g.bodyBase

/-- The record's size: 16 bytes with a record, else 0. -/
def recordSize : Nat := if g.record then 16 else 0

/-- The saved registers' size. -/
def Sv : Nat := 8 * g.saveSlots.length

/-- The padding of the save-and-record area: `P` less the record, the saves and the
general-purpose save area. -/
def padSize : Nat := g.P - g.recordSize - g.Sv - g.gpFromE

/-- The callee-saved registers the frame saves. -/
def saved : List CalleeSaved := g.saveSlots.map (·.1)

/-- The general-purpose save area of a function entered in `t`: `x_NGRN`–`x7`, their entry
values, at `E − gpSlot i` (what `gpSaveProg` stores). -/
def GpArea (t : MachineData) : Mem 64 → Prop :=
  sepAll (g.gpRegs.map fun (r, k, _) => Cell (t.regs.getXReg r) (below t.regs.SP.toBitVec k))

/-- The saved registers of a function entered in `t`: each one's entry value at `E − k`
(`saveSlots`). -/
def SaveArea (t : MachineData) : Mem 64 → Prop :=
  sepAll (g.saveSlots.map fun (r, k) =>
    Cell (t.regs.getXReg r.xreg) (below t.regs.SP.toBitVec k))

/-- The frame record at `E − r` (`recordFromE`): the caller's `x29`, then the return address;
nothing without a record. -/
def RecordCell (x29 : UInt64) (ra : Int64) (E : BitVec 64) : Mem 64 → Prop :=
  match g.recordFromE with
  | some r => Cell x29 (below E r) ⋆ RaCell ra (below E r + 8)
  | none => emp

/-- The body area `[B + bodyBase, B + bodyBase + A_b)` with contents `S`: exactly those `A_b`
bytes, owned, and satisfying `S`. The footprint is fixed whatever `S` says, so `S` cannot leave
body bytes out of the frame (to be claimed by the rest, say a GOT slot) nor claim others. -/
def BodyArea (E : BitVec 64) (S : Mem 64 → Prop) : Mem 64 → Prop :=
  fun m => Owned g.A_b (g.bodyAddr E) m ∧ S m

/-- The locals' part of the body area, `[B + bodyBase + out, B + bodyBase + A_b)` (above the
outgoing area), with contents `L`: exactly those bytes, owned, and satisfying `L`. A callee
returns the caller's locals in it, so it cannot hand them over to the rest of memory. -/
def LocalArea (E : BitVec 64) (L : Mem 64 → Prop) : Mem 64 → Prop :=
  fun m => Owned (g.A_b - g.out) (g.bodyAddr E + .ofNat 64 g.out) m ∧ L m

/-- The outgoing area, owned, and the locals' part with contents `L` make up the body area with
contents `Owned out base ⋆ L`: the memory a callee returns (`CallRule`) is what `FrameInvS`
needs back. -/
theorem bodyArea_of_parts {E : BitVec 64} {L : Mem 64 → Prop} {m : Mem 64}
    (hout : g.out ≤ g.A_b) (hA : g.A_b ≤ 2 ^ 64)
    (h : (Owned g.out (g.bodyAddr E) ⋆ g.LocalArea E L) m) :
    g.BodyArea E (Owned g.out (g.bodyAddr E) ⋆ L) m := by
  obtain ⟨x, y, hu, hd, hx, hy, hL⟩ := h
  refine ⟨?_, x, y, hu, hd, hx, hL⟩
  have hs := Owned.split g.out (g.A_b - g.out) (g.bodyAddr E) (by omega)
  rw [show g.out + (g.A_b - g.out) = g.A_b by omega] at hs
  rw [hs]
  exact ⟨x, y, hu, hd, hx, hy⟩

end Geometry

/-- **The frame's own parts** for a function entered in `t` with return address `ra`: the
general-purpose save area, the saved registers, the record, the padding (owned) and the
realignment gap (owned): everything in `[B, E)` but the body area. -/
def FrameParts (cfg : FrameConfig) (ra : Int64) (t : MachineData) : Mem 64 → Prop :=
  let g := geometry cfg
  let E := t.regs.SP.toBitVec
  g.GpArea t ⋆ g.SaveArea t ⋆ g.RecordCell t.regs.X29 ra E ⋆
    Owned g.padSize (below E (g.P - g.recordSize)) ⋆
    Owned (g.gap E.toNat) (g.bodySp E + .ofNat 64 g.A_b)

/-- The stack a function entered in `t` needs below its entry `sp`: the frame, its realignment
gap for this `E`, and `e` bytes for its callees. The caller's reservation is exactly this. -/
def stackNeed (cfg : FrameConfig) (e : Nat) (t : MachineData) : Nat :=
  (geometry cfg).N + (geometry cfg).gap t.regs.SP.toBitVec.toNat + e

/-! ## The frame invariant -/

/-- **The frame invariant with live body contents** `S` (see the module docstring), between the
prologue and the epilogue of a function entered in `t` with `AAPCS64.Call (stackNeed cfg e t) R
ra t`. `S` describes the contents of the body area `[B + bodyBase, B + bodyBase + A_b)`, whose
footprint `BodyArea` fixes: `Owned` in `FrameInv`, or the outgoing arguments and live locals at a
call (`CallRule`). -/
def FrameInvS (cfg : FrameConfig) (e : Nat) (S R : Mem 64 → Prop) (ra : Int64)
    (t s : MachineData) : Prop :=
  let g := geometry cfg
  let E := t.regs.SP.toBitVec
  SpAligned t ∧
  g.N + cfg.realignMax + e ≤ E.toNat ∧
  s.regs.SP.toBitVec = g.bodySp E ∧
  (∀ f, g.fpToCfa = some f → s.regs.X29.toBitVec = below E f) ∧
  (g.record = false → s.regs.X30.toBitVec = ra.toBitVec ∧ s.regs.X29 = t.regs.X29) ∧
  (∀ r : CalleeSaved, r ∉ g.saved → s.regs.getXReg r.xreg = t.regs.getXReg r.xreg) ∧
  (s.dmem =⋆ FrameParts cfg ra t ⋆ g.BodyArea E S ⋆ Reserve e (g.bodySp E) ⋆ R)

/-- **The frame invariant**: `FrameInvS` with the body area owned. -/
def FrameInv (cfg : FrameConfig) (e : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (t s : MachineData) : Prop :=
  FrameInvS cfg e
    (Owned (geometry cfg).A_b ((geometry cfg).bodyAddr t.regs.SP.toBitVec)) R ra t s

theorem frameInv_eq (cfg : FrameConfig) (e : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (t s : MachineData) :
    FrameInv cfg e R ra t s = FrameInvS cfg e
      (Owned (geometry cfg).A_b ((geometry cfg).bodyAddr t.regs.SP.toBitVec)) R ra t s :=
  rfl

/-- Forget the body area's contents: every `FrameInvS` is a `FrameInv`, since `BodyArea` owns
exactly the body area whatever `S` is. -/
theorem FrameInvS.toFrameInv {cfg : FrameConfig} {e : Nat} {S R : Mem 64 → Prop} {ra : Int64}
    {t s : MachineData} (h : FrameInvS cfg e S R ra t s) : FrameInv cfg e R ra t s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hm⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  exact sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => h)
    (fun _ h => ⟨h.1, h.1⟩) h) (fun _ h => h) h) (fun _ h => h) hm

/-- The body area's footprint is fixed: with a nonempty body area, `FrameInvS` with no body
bytes (`S = emp`) is impossible. -/
theorem FrameInvS.body_nonempty {cfg : FrameConfig} {e : Nat} {R : Mem 64 → Prop} {ra : Int64}
    {t s : MachineData} (h : FrameInvS cfg e emp R ra t s) : (geometry cfg).A_b = 0 := by
  obtain ⟨-, -, -, -, -, -, hm⟩ := h
  simp only [sep, Geometry.BodyArea] at hm
  obtain ⟨_, _, -, -, ⟨_, _, -, -, ⟨_, _, -, -, -, ⟨⟨bs, hl, hbs⟩, hemp⟩⟩, -⟩, -⟩ := hm
  rw [← hl]
  cases bs with
  | nil => rfl
  | cons b bs =>
    exfalso
    have hin := (mem_At_iff (b :: bs) ((geometry cfg).bodyAddr t.regs.SP.toBitVec)
      ((geometry cfg).bodyAddr t.regs.SP.toBitVec)).2 ⟨0, by simp, by simp⟩
    rw [hbs, show _ = ∅ from hemp] at hin
    simp at hin

/-- The body's `B` is 16-byte aligned for every 16-aligned entry `sp` with room for the frame,
realigned or not, and at most `E`. -/
theorem bodyFromE_aligned (cfg : FrameConfig) {E : Nat} (hE : E % 16 = 0) (hN : cfg.N ≤ E) :
    cfg.bodyFromE E % 16 = 0 ∧ cfg.bodyFromE E ≤ E := by
  have h16 := cfg.N_mod16
  unfold FrameConfig.bodyFromE alignDown
  split
  · rename_i h
    obtain ⟨-, hk⟩ := cfg.realign_pow h
    have hm : (E - cfg.N) % 2 ^ cfg.maxLog2Align % 16 = (E - cfg.N) % 16 :=
      Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hk)
    have := Nat.mod_le (E - cfg.N) (2 ^ cfg.maxLog2Align)
    omega
  · omega

/-- **`sp` is aligned in the body** of every frame, realigned or not: so at every call. -/
theorem FrameInvS.sp_aligned {cfg : FrameConfig} {e : Nat} {S R : Mem 64 → Prop} {ra : Int64}
    {t s : MachineData} (h : FrameInvS cfg e S R ra t s) : SpAligned s := by
  obtain ⟨hE, hroom, hsp, -⟩ := h
  have hN : cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have ⟨ha, hle⟩ := bodyFromE_aligned cfg hE hN
  have hlt := t.regs.SP.toBitVec.isLt
  show s.regs.SP.toBitVec.toNat % 16 = 0
  have hm : cfg.bodyFromE t.regs.SP.toBitVec.toNat % 2 ^ 64 =
      cfg.bodyFromE t.regs.SP.toBitVec.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hsp, Geometry.bodySp, geometry_bodyFromE, BitVec.toNat_ofNat, hm]
  exact ha

/-- The same arguments: `x0`–`x7`, and `x8`, the indirect result location, as on entry. -/
def SameArgs (t s : MachineData) : Prop :=
  s.regs.X0 = t.regs.X0 ∧ s.regs.X1 = t.regs.X1 ∧ s.regs.X2 = t.regs.X2 ∧
  s.regs.X3 = t.regs.X3 ∧ s.regs.X4 = t.regs.X4 ∧ s.regs.X5 = t.regs.X5 ∧
  s.regs.X6 = t.regs.X6 ∧ s.regs.X7 = t.regs.X7 ∧ s.regs.X8 = t.regs.X8

/-- The state after the epilogue, just before `ret`: `sp` back at `E`, every callee-saved
register (`x19`–`x29`) as on entry, `x30 = ra`, and the caller's reservation handed back with the
rest `R`. -/
def AfterLeave (cfg : FrameConfig) (e : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (t s : MachineData) : Prop :=
  s.regs.SP.toBitVec = t.regs.SP.toBitVec ∧ AAPCS64.SavedRegs t s ∧
  s.regs.X30.toBitVec = ra.toBitVec ∧
  (s.dmem =⋆ Reserve (stackNeed cfg e t) t.regs.SP.toBitVec ⋆ R)

/-! ## The prologue and the epilogue -/

/-- **The prologue's contract** (proved: `enter_correct`, in `AArch64Asm.Frame.Proof.Enter`): from the entry state `t`, with
`AAPCS64.Call (stackNeed cfg e t) R ra t` and room for the frame, the prologue runs aligned to
its end in `FrameInv`, with the arguments unchanged (`enterClobbers` is disjoint from `x0`–`x8`),
`sp` aligned, and only `enterClobbers` changed. -/
def EnterContract [PACFunction] (c : CheckedFrameConfig) : Prop :=
  ∀ [WellFormedLayout (enter c).prog] (e : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData),
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat →
    AAPCS64.Call (stackNeed c.cfg e t) R ra t →
    Kraken.FragmentSpec (alignedStep SymbolResolver.empty) (enter c).prog (fun s => s = t)
      (fun _ s => FrameInv c.cfg e R ra t s ∧ SameArgs t s ∧ SpAligned s ∧
        (enter c).clobbers.Agree t s)

/-- **The epilogue leaves memory as it was** (proved: `leave_preservesMem`): its final memory equals its initial
memory, so the rest of memory, and a result predicate over it (an `x8` buffer), survive. This
does not exclude a store later undone; the block-invariants test rejects every epilogue store.
`Clobbers` covers the UNKNOWN bytes but not the known ones, hence this separate statement
(`memory`: the known and the UNKNOWN bytes). -/
def LeavePreservesMem [PACFunction] (c : CheckedFrameConfig) : Prop :=
  ∀ [WellFormedLayout (leave c).prog] (e : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData),
    Kraken.FragmentSpec (alignedStep SymbolResolver.empty) (leave c).prog (FrameInv c.cfg e R ra t)
      (fun s s' => memory s' = memory s)

/-- **The epilogue's contract** (without `ret`; proved: `leave_correct`): from `FrameInv`, an aligned run to its
end in `AfterLeave`, `sp` aligned, only `leaveClobbers` changed, and memory unchanged. -/
def LeaveContract [PACFunction] (c : CheckedFrameConfig) : Prop :=
  ∀ [WellFormedLayout (leave c).prog] (e : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData),
    Kraken.FragmentSpec (alignedStep SymbolResolver.empty) (leave c).prog (FrameInv c.cfg e R ra t)
      (fun s s' => AfterLeave c.cfg e R ra t s' ∧ SpAligned s' ∧
        (leave c).clobbers.Agree s s' ∧ memory s' = memory s)

/-- The memory half of `LeaveContract`. -/
theorem LeaveContract.preservesMem [PACFunction] {c : CheckedFrameConfig} (h : LeaveContract c) :
    LeavePreservesMem c := by
  intro _ e R ra t s hs
  exact eventually_weaken _ _ _ _ (fun _ ⟨hpc, _, _, _, hm⟩ => ⟨hpc, hm⟩) (h e R ra t s hs)

/-! ## The whole function -/

/-- A function body as code: each `code` part's directives, and for each `earlyReturn` the
early epilogue `Frame.function` puts there (`epilogue c (last := false)`, with its `ret`). -/
def bodyProg (c : CheckedFrameConfig) : List FnPart → Code
  | [] => []
  | .code f :: ps | .dispatch f _ :: ps => f.prog ++ bodyProg c ps
  | .earlyReturn :: ps => (epilogue c (last := false)).prog ++ bodyProg c ps

/-- The indices in `bodyProg c parts`, from `k`, where an epilogue starts: each
`earlyReturn`'s, then the final one's, at the end. -/
def exitsFrom (c : CheckedFrameConfig) : Nat → List FnPart → List Nat
  | k, [] => [k]
  | k, .code f :: ps | k, .dispatch f _ :: ps => exitsFrom c (k + f.prog.length) ps
  | k, .earlyReturn :: ps => k :: exitsFrom c (k + (epilogue c (last := false)).prog.length) ps

/-- The indices in `bodyProg c parts` where an epilogue starts. -/
def exits (c : CheckedFrameConfig) (parts : List FnPart) : List Nat := exitsFrom c 0 parts

/-- The directive is a register branch `br` (`FnPart.isBr`). -/
def isBrDir : Kraken.AArch64.Directive → Bool
  | .instr i => FnPart.isBr i
  | _ => false

/-- The `br` instructions of the `dispatch` parts of `bodyProg c parts`, from `k`: each one's
index in `bodyProg` and the targets its part declares. Only the `br`s themselves: a zero-size
label at the end of one part has the address of the next part's first instruction, so matching
any directive of a part would let an adjacent part's `br` use its targets. -/
def dispatchBrsFrom (c : CheckedFrameConfig) : Nat → List FnPart → List (Nat × List Kraken.Label)
  | _, [] => []
  | k, .code f :: ps => dispatchBrsFrom c (k + f.prog.length) ps
  | k, .dispatch f ts :: ps =>
    (f.prog.zipIdx.filterMap fun (d, j) => if isBrDir d then some (k + j, ts) else none) ++
      dispatchBrsFrom c (k + f.prog.length) ps
  | k, .earlyReturn :: ps => dispatchBrsFrom c (k + (epilogue c (last := false)).prog.length) ps

/-- The `br`s of the `dispatch` parts of `bodyProg c parts`: index and declared targets. -/
def dispatchBrs (c : CheckedFrameConfig) (parts : List FnPart) : List (Nat × List Kraken.Label) :=
  dispatchBrsFrom c 0 parts

/-- The code of a function, as `Frame.function` emits it (its label and CFI aside): the
prologue, the body (`bodyProg`) and the final epilogue with its `ret`. -/
def fnProg (c : CheckedFrameConfig) (parts : List FnPart) : Code :=
  (enter c).prog ++ (bodyProg c parts ++ (epilogue c).prog)

/-- A body part's fragment, with its CFI (a part `Frame.function` accepts has none), and for an
`earlyReturn` the early epilogue `early`. -/
def FnPart.frag (early : Fragment) : FnPart → Fragment
  | .code f | .dispatch f _ => f
  | .earlyReturn => early

/-- A function body's fragments, with their CFI: each part's (`FnPart.frag`), the early
epilogue built once for all the `earlyReturn`s, in one pass (`List.map`, tail-recursive). Their
code is `bodyProg c parts` (`bodyFrags_prog`). -/
def bodyFrags (c : CheckedFrameConfig) (parts : List FnPart) : List Fragment :=
  let early := epilogue c (last := false)
  parts.map (FnPart.frag early)

/-- **The function as a fragment**: the prologue, the body and the final epilogue, with the CFI
`Frame.function` emits between them (`.cfi_startproc` and `.cfi_endproc` aside), assembled in
one pass (`concat`: each fragment's CFI shifted once). Its code is `fnProg c parts`
(`fnFrag_prog`). -/
def fnFrag (c : CheckedFrameConfig) (parts : List FnPart) : Fragment :=
  concat (enter c :: (bodyFrags c parts ++ [epilogue c]))

theorem bodyFrags_prog (c : CheckedFrameConfig) :
    ∀ parts, (bodyFrags c parts).flatMap (·.prog) = bodyProg c parts
  | [] => rfl
  | .code f :: ps | .dispatch f _ :: ps | .earlyReturn :: ps => by
    have ih := bodyFrags_prog c ps
    simp only [bodyFrags, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih]; rfl

theorem fnFrag_prog (c : CheckedFrameConfig) (parts : List FnPart) :
    (fnFrag c parts).prog = fnProg c parts := by
  rw [fnFrag, concat_prog, List.flatMap_cons, List.flatMap_append, bodyFrags_prog]
  simp [fnProg]

/-! ### The unwind rows -/

/-- **An unwind row** (DWARF 5, "Call Frame Information"): the CFA rule, `cfaReg + cfaOff`
(DWARF register numbers: `dwarfSp`, `dwarfFp`), the registers saved at `CFA + off`, and whether
the return address is signed (AADWARF64's `RA_SIGN_STATE`, which `.cfi_negate_ra_state`
toggles; the checker refuses every other rule for its column, so this bit is its whole state).
A register with no entry has the same-value rule (AArch64's CIE gives every register that rule).
-/
structure UnwindRow where
  cfaReg : Nat
  cfaOff : Int
  saved : List (Nat × Int) := []
  raSigned : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- **AArch64's CIE row**: CFA = `sp + 0`, every register its own value (the return address
the live `x30`, unsigned). It is the row at a function's entry, and the row `.cfi_restore` returns a
register to. -/
def cieRow : UnwindRow := { cfaReg := dwarfSp, cfaOff := 0 }

/-- `reg` saved at `CFA + o`, or (`none`) back to the same-value rule. -/
def UnwindRow.setSaved (r : UnwindRow) (reg : Nat) (o : Option Int) : UnwindRow :=
  { r with saved := r.saved.filter (·.1 != reg) ++ (match o with | some o => [(reg, o)] | none => []) }

/-- The row after one CFI directive, with the `.cfi_remember_state` stack (a
`.cfi_restore_state` with nothing remembered, which the checker refuses, keeps the row). -/
def UnwindRow.step : UnwindRow × List UnwindRow → CfiDirective → UnwindRow × List UnwindRow
  | (r, stk), .defCfa reg o => ({ r with cfaReg := reg, cfaOff := o }, stk)
  | (r, stk), .defCfaRegister reg => ({ r with cfaReg := reg }, stk)
  | (r, stk), .defCfaOffset o => ({ r with cfaOff := o }, stk)
  | (r, stk), .adjustCfaOffset d => ({ r with cfaOff := r.cfaOff + d }, stk)
  | (r, stk), .offset reg o => (r.setSaved reg (some o), stk)
  | (r, stk), .relOffset reg o => (r.setSaved reg (some (o - r.cfaOff)), stk)
  | (r, stk), .restore reg => (r.setSaved reg (cieRow.saved.lookup reg), stk)
  | (r, stk), .rememberState => (r, r :: stk)
  | (_, r' :: stk), .restoreState => (r', stk)
  | (r, []), .restoreState => (r, [])
  | (r, stk), .negateRaState => ({ r with raSigned := !r.raSigned }, stk)
  | st, _ => st

/-- `.cfi_negate_ra_state` toggles the signing state and changes nothing else. -/
theorem UnwindRow.step_negate (r : UnwindRow) (stk : List UnwindRow) :
    UnwindRow.step (r, stk) .negateRaState = ({ r with raSigned := !r.raSigned }, stk) := rfl

/-- Two toggles are none. -/
theorem UnwindRow.step_negate_negate (r : UnwindRow) (stk : List UnwindRow) :
    UnwindRow.step (UnwindRow.step (r, stk) .negateRaState) .negateRaState = (r, stk) := by
  simp [UnwindRow.step]

/-- The signing state is part of the remembered row: toggle, remember, toggle, restore is
signed again (the states `true`, `true`, `false`, `true`), as AADWARF64 has
`DW_CFA_remember_state` save every register's rule, `RA_SIGN_STATE`'s included. -/
theorem UnwindRow.raSigned_remember (r : UnwindRow) (stk : List UnwindRow)
    (h : r.raSigned = false) :
    let st₁ := UnwindRow.step (r, stk) .negateRaState
    let st₂ := UnwindRow.step st₁ .rememberState
    let st₃ := UnwindRow.step st₂ .negateRaState
    let st₄ := UnwindRow.step st₃ .restoreState
    [st₁.1.raSigned, st₂.1.raSigned, st₃.1.raSigned, st₄.1.raSigned] = [true, true, false, true] ∧
      st₄.2 = stk := by
  simp [UnwindRow.step, h]

/-- The CFI directives at position `k` (emitted just before directive `k`), in list order. -/
def cfiAtPos (cfi : List (Nat × CfiDirective)) (k : Nat) : List CfiDirective :=
  (cfi.filter (·.1 == k)).map (·.2)

/-- One position's directives applied to a row and its remember stack. -/
def rowStepAt (bk : Nat → List CfiDirective) (st : UnwindRow × List UnwindRow) (k : Nat) :
    UnwindRow × List UnwindRow :=
  (bk k).foldl UnwindRow.step st

/-- **The row at directive `j`** of a fragment whose CFI is `cfi`: from the CIE row, every
directive emitted before directive `j` (those at positions `k ≤ j`, position by position, each
position's in list order, as `Fragment.items` emits them). This is the rows' definition;
`rowsScan` computes them all in one pass (`rowsScan_eq`). -/
def rowAt (cfi : List (Nat × CfiDirective)) (j : Nat) : UnwindRow :=
  ((List.range (j + 1)).foldl (rowStepAt (cfiAtPos cfi)) (cieRow, [])).1

/-- **The rows in one pass**: the states (row and remember stack) after positions `k`, …,
`k + m − 1`, from `st`, each from the one before, with the directives at each position given by
`bk` (`Fragment.cfiBuckets`, computed once, for `fnRows`). -/
def rowsScan (bk : Nat → List CfiDirective) (st : UnwindRow × List UnwindRow) (k : Nat) :
    Nat → List (UnwindRow × List UnwindRow)
  | 0 => []
  | m + 1 => let st' := rowStepAt bk st k; st' :: rowsScan bk st' (k + 1) m

/-- The one pass is the replay from the start at every position. -/
theorem rowsScan_eq (bk : Nat → List CfiDirective) :
    ∀ (m : Nat) (st : UnwindRow × List UnwindRow) (k : Nat),
      rowsScan bk st k m = (List.range m).map fun i => (List.range' k (i + 1)).foldl (rowStepAt bk) st
  | 0, _, _ => rfl
  | m + 1, st, k => by
    show rowStepAt bk st k :: rowsScan bk (rowStepAt bk st k) (k + 1) m = _
    rw [rowsScan_eq bk m, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1

/-- `rowsScan` with the states so far in `acc`, in a loop rather than one native stack frame
per directive. -/
def rowsScanTR (bk : Nat → List CfiDirective) (st : UnwindRow × List UnwindRow) (k m : Nat) :
    List (UnwindRow × List UnwindRow) := go st k m #[]
where
  go : UnwindRow × List UnwindRow → Nat → Nat → Array (UnwindRow × List UnwindRow) →
      List (UnwindRow × List UnwindRow)
    | _, _, 0, acc => acc.toList
    | st, k, m + 1, acc => let st' := rowStepAt bk st k; go st' (k + 1) m (acc.push st')

theorem rowsScanTR.go_eq (bk : Nat → List CfiDirective) :
    ∀ (m : Nat) (st : UnwindRow × List UnwindRow) (k : Nat) (acc : Array _),
      rowsScanTR.go bk st k m acc = acc.toList ++ rowsScan bk st k m
  | 0, _, _, _ => by simp [go, rowsScan]
  | m + 1, st, k, acc => by
    rw [go, rowsScanTR.go_eq bk m]
    simp [rowsScan]

@[csimp] theorem rowsScan_eq_rowsScanTR : @rowsScan = @rowsScanTR := by
  funext bk st k m; simp [rowsScanTR, rowsScanTR.go_eq]

/-- So the `j`-th state of the one pass from the CIE row at position 0 is `rowAt`'s, when the
buckets are the positions' directives. -/
theorem rowsScan_getElem (cfi : List (Nat × CfiDirective)) (m j : Nat) (h : j < m) :
    ((rowsScan (cfiAtPos cfi) (cieRow, []) 0 m).map (·.1))[j]? = some (rowAt cfi j) := by
  rw [rowsScan_eq, List.map_map, List.getElem?_map, List.getElem?_range h]
  simp [rowAt, List.range_eq_range']

/-- **The body's row**: the row after the prologue, the one at every instruction of the body
(the CFA `sp + N` or `x29 + fpToCfa`, the record and the saved registers at their slots).
`UnwindOk` is what it reads. -/
def bodyRow (c : CheckedFrameConfig) : UnwindRow := rowAt (enter c).cfi (enter c).prog.length

/-- **A fragment's rows**, before each of its directives, from its CFI, in one pass over its CFI
buckets (`Fragment.cfiBuckets`, computed once). Entry `j` is `rowAt f.cfi j`
(`rowsScan_getElem`, with the buckets' agreement with `cfiAtPos` checked for every shape:
`tests/A64FrameTests.lean`, `rowClasses`). -/
def fragRows (f : Fragment) : Array UnwindRow :=
  let b := f.cfiBuckets
  ((rowsScan (fun k => b[k]?.getD []) (cieRow, []) 0 f.prog.length).map (·.1)).toArray

/-- **The function's rows**, from its emitted CFI (`fnFrag`). -/
def fnRows (c : CheckedFrameConfig) (parts : List FnPart) : Array UnwindRow :=
  fragRows (fnFrag c parts)

/-- The instructions of `fnProg c parts` whose row is `ok`'s, in one pass over the assembled
function (`fnFrag`, built once: its code is `fnProg c parts`, `fnFrag_prog`) and its rows. -/
def idxWhere (c : CheckedFrameConfig) (parts : List FnPart) (ok : UnwindRow → Bool) : List Nat :=
  let f := fnFrag c parts
  let p := f.prog.toArray
  let rows := fragRows f
  (List.range p.size).filter fun j =>
    (match p[j]? with | some (.instr _) => true | _ => false) && ok (rows[j]?.getD cieRow)

/-- The instructions of `fnProg c parts` whose row is the body's (`bodyRow`): the body's, each
epilogue's first, and in a frame without a stack, all of them. -/
def bodyIdx (c : CheckedFrameConfig) (parts : List FnPart) : List Nat :=
  let br := bodyRow c
  idxWhere c parts (· == br)

/-- The instructions of `fnProg c parts` whose row is the CIE's but not the body's: in a frame
with a record, the entry and each epilogue's `ret`. -/
def cieIdx (c : CheckedFrameConfig) (parts : List FnPart) : List Nat :=
  let br := bodyRow c
  idxWhere c parts fun r => r == cieRow && r != br

/-- The addresses, linked in `W` from index `start`, of the directives at indices `js`. -/
def atIdx (W : Code) [Kraken.Layout W] (start : Nat) (js : List Nat) (pc : Int64) : Prop :=
  ∃ j ∈ js, pc = W.toExecutable.addrOf (start + j)

/-- **The addresses `atIdx` names**, from one link of `W` and one table of its addresses
(`VerifiedAsm.Layout.addrTable`), read at each index (an index past the end has the end's
address, `addrOf_min`). Linear in `W` and `js`: compute it once to share it across membership
checks (`mem_idxAddrs`). -/
def idxAddrs (W : Code) [Kraken.Layout W] (start : Nat) (js : List Nat) : List Int64 :=
  let e := W.toExecutable
  let t := VerifiedAsm.Layout.addrTable e
  let n := e.program.length
  js.map fun j => t[min (start + j) n]?.getD 0

theorem mem_idxAddrs {W : Code} [Kraken.Layout W] {start : Nat} {js : List Nat} {pc : Int64} :
    pc ∈ idxAddrs W start js ↔ atIdx W start js pc := by
  have h (j : Nat) : (VerifiedAsm.Layout.addrTable W.toExecutable)[min (start + j)
      W.toExecutable.program.length]?.getD 0 = W.toExecutable.addrOf (start + j) := by
    rw [VerifiedAsm.Layout.addrTable_getElem? _ (Nat.min_le_right _ _),
      ← VerifiedAsm.Layout.addrOf_min]
    rfl
  simp only [idxAddrs, List.mem_map, h, atIdx]
  exact ⟨fun ⟨j, hj, he⟩ => ⟨j, hj, he.symm⟩, fun ⟨j, hj, he⟩ => ⟨j, hj, he.symm⟩⟩

instance (W : Code) [Kraken.Layout W] (start : Nat) (js : List Nat) (pc : Int64) :
    Decidable (atIdx W start js pc) :=
  decidable_of_iff _ mem_idxAddrs

/-- **The function's code**, linked in `W` from index `start`: every address of `fnProg c parts`,
counted from the assembled function (`fnFrag`, whose code it is: `fnFrag_prog`), not by a
traversal of `bodyProg`. -/
def fnCode (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Kraken.Layout W]
    (start : Nat) : Int64 → Prop :=
  atIdx W start (List.range (fnFrag c parts).prog.length)

instance (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Kraken.Layout W] (start : Nat)
    (pc : Int64) : Decidable (fnCode c parts W start pc) :=
  inferInstanceAs (Decidable (atIdx _ _ _ _))

/-- **The function's body-row code**: the addresses of its instructions whose unwind row is the
body's (`bodyIdx`). There a state at the body's `sp` is the activation's own, and `BodyInv`
asks what the body row reads (`UnwindOk`). A frameless function's entry is its body's first
instruction, so it is included. -/
def bodyCode (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Kraken.Layout W]
    (start : Nat) : Int64 → Prop :=
  atIdx W start (bodyIdx c parts)

/-- **The function's CIE-row code**: the addresses of its instructions whose row is the CIE's
(`cieIdx`), and none of the body's. In a frame with a record, the entry and each epilogue's
`ret`, the only addresses where a recursive activation has its caller's `sp`. -/
def cieCode (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Kraken.Layout W]
    (start : Nat) (pc : Int64) : Prop :=
  atIdx W start (cieIdx c parts) pc ∧ ¬bodyCode c parts W start pc

instance (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Kraken.Layout W] (start : Nat)
    (pc : Int64) : Decidable (bodyCode c parts W start pc) :=
  inferInstanceAs (Decidable (atIdx _ _ _ _))

instance (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Kraken.Layout W] (start : Nat)
    (pc : Int64) : Decidable (cieCode c parts W start pc) :=
  inferInstanceAs (Decidable (atIdx _ _ _ _ ∧ ¬atIdx _ _ _ _))

/-- **`q` is `p` as linked**: the same directives, except that each call to a label, `bl sym`
(`Seq.bl`), may be its linked form, a `bl` by a resolved displacement (`Seq.blRel`, the
`R_AARCH64_CALL26` relocation applied, possibly to a veneer). Both are one instruction, so the
two have the same indices and, under the AArch64 layout, the same addresses. Each call site has
its own displacement, so two calls to one symbol may go through different veneers. -/
def LinkedAs : Code → Code → Prop
  | [], [] => True
  | d :: p, d' :: q =>
    (d' = d ∨ ∃ sym off, Seq.bl sym = [d] ∧ Seq.blRel off = [d']) ∧ LinkedAs p q
  | _, _ => False

theorem LinkedAs.refl : ∀ p : Code, LinkedAs p p
  | [] => trivial
  | _ :: p => ⟨.inl rfl, LinkedAs.refl p⟩

theorem LinkedAs.length_eq : ∀ {p q : Code}, LinkedAs p q → p.length = q.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [LinkedAs.length_eq h]

theorem LinkedAs.append : ∀ {p q p' q' : Code}, LinkedAs p q → LinkedAs p' q' →
    LinkedAs (p ++ p') (q ++ q')
  | [], [], _, _, _, h' => h'
  | _ :: _, _ :: _, _, _, ⟨hd, h⟩, h' => ⟨hd, LinkedAs.append h h'⟩

/-- **A call, as linked**: the call `CodeModel.call` emits is linked as `linkedCall` (the `bl` by
its displacement `off`, or the GOT call unchanged), so a function whose body holds the call is
linked as `before ++ (linkedCall … ++ rest)`, `CallRule`'s unit (`callUnit`). -/
theorem linkedAs_call (cm : CodeModel) (nullable : Bool) (sym skip : Kraken.Label) (off : Int64) :
    LinkedAs (CodeModel.call cm nullable sym skip) (linkedCall cm nullable sym skip off) := by
  cases hacc : CodeModel.callAccess cm nullable
  · obtain ⟨h1, h2⟩ := linkedCall_branch (cm := cm) sym skip off hacc
    rw [h1, h2]
    exact ⟨.inr ⟨sym, off, rfl, rfl⟩, trivial⟩
  · rw [linkedCall_gotCall sym skip off hacc]
    exact LinkedAs.refl _

/-- The callee has returned to `ra'`: `pc = ra'` with `sp` back at the caller's `B`. A nested
activation running the code at `ra'` (a recursive call) does so at a lower `sp`, so it is not a
return from this call; a callee contract that stops at `Returned` describes the first state
matching both. -/
def Returned (ra' : Int64) (B : BitVec 64) (st : MachineState) : Prop :=
  st.pc = ra' ∧ st.data.regs.SP.toBitVec = B

instance (ra' : Int64) (B : BitVec 64) (st : MachineState) : Decidable (Returned ra' B st) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **Out of the caller's code**: a state at the caller's `sp` `B` that is one of the caller's
own (`Own`, a set of states) is the return to `ra'`. A callee's run, and a veneer's, satisfy it at
every state (`CalleeContract`, `EntersValidCallee`): before it returns, a callee is never in a
state that the caller's activation would have to account for, where an unwinder would apply the
caller's unwind rules to it. For a function, `Own` is `OwnState`: a state at one of its code
addresses (`fnCode`), unless the address's unwind row is the CIE's (`cieCode`) and unwinding the
state with it gives the call site's frame (`NestedAt`: `x30` the continuation, `x19`–`x29` the
call site's). A callee's own code is not the caller's; a recursive activation of the caller is
at the caller's `B` only at its entry and, once its epilogue has restored `sp`, at an
epilogue's `ret`, both CIE-row addresses, and at both it is `NestedAt`. So honest callees
satisfy it. -/
def StaysOut (Own : MachineState → Prop) (ra' : Int64) (B : BitVec 64) (st : MachineState) :
    Prop :=
  st.data.regs.SP.toBitVec = B → Own st → Returned ra' B st

instance (Own : MachineState → Prop) [DecidablePred Own] (ra' : Int64) (B : BitVec 64)
    (st : MachineState) : Decidable (StaysOut Own ra' B st) :=
  inferInstanceAs (Decidable (_ → _ → _))

/-- With no own states, every state stays out. -/
theorem StaysOut.of_false (ra' : Int64) (B : BitVec 64) (st : MachineState) :
    StaysOut (fun _ => False) ra' B st :=
  fun _ h => h.elim

/-- **The unwind cells hold**: the frame record and the saved registers' slots of a function
entered in `t` with return address `ra` still hold their saved values (the caller's `x29`, `ra`,
and each saved register's entry value), whatever the rest of memory holds. The unwind row says
they do at every boundary of the body, and the epilogue reloads them. -/
def UnwindCells (cfg : FrameConfig) (ra : Int64) (t s : MachineData) : Prop :=
  let g := geometry cfg
  s.dmem =⋆ g.SaveArea t ⋆ g.RecordCell t.regs.X29 ra t.regs.SP.toBitVec ⋆ fun _ => True

theorem sep_true_left {P Q : Mem 64 → Prop} {m : Mem 64} (h : ((P ⋆ Q) ⋆ fun _ => True) m) :
    (P ⋆ fun _ => True) m := by
  rw [sep_assoc] at h
  exact sep_mono (fun _ h => h) (fun _ _ => trivial) h

theorem sep_true_right {P Q : Mem 64 → Prop} {m : Mem 64} (h : ((P ⋆ Q) ⋆ fun _ => True) m) :
    (Q ⋆ fun _ => True) m := by
  rw [sep_comm P Q] at h
  exact sep_true_left h

/-- The unwind cells hold in every state of `FrameInvS` (so at the body's start, from the
prologue's `FrameInv`): they are part of the frame's own parts. -/
theorem FrameInvS.unwindCells {cfg : FrameConfig} {e : Nat} {S R : Mem 64 → Prop} {ra : Int64}
    {t s : MachineData} (h : FrameInvS cfg e S R ra t s) : UnwindCells cfg ra t s := by
  obtain ⟨-, -, -, -, -, -, hm⟩ := h
  have h1 := sep_true_left (sep_true_left (sep_true_left
    (sep_mono (fun _ h => h) (fun _ _ => trivial) hm)))
  unfold FrameParts at h1
  have h2 := sep_true_left h1
  rw [sep_assoc ((geometry cfg).GpArea t)] at h2
  exact sep_true_right h2

/-- A directive at `st.pc` is a call (`bl`, `blr`, the TLS descriptor call). -/
def CallAt (X : Executable) (st : MachineState) : Prop :=
  ∃ c ∈ X.directivesAtAddress st.pc, isCall c.directive = true

/-- A directive at `st.pc` is a register branch `br`, which the body may hold only in a
`dispatch` part (`FnPart.ok`). -/
def BrAt (X : Executable) (st : MachineState) : Prop :=
  ∃ c ∈ X.directivesAtAddress st.pc, isBrDir c.directive = true

/-- **The frame's unwind state is intact** in `s`, for a function entered in `t` with return
address `ra`: the unwind cells hold (`UnwindCells`) and so do the live unwind registers (without
a record, `x30 = ra` and `x29` the caller's, as the CIE's same-value rule says; with a frame
pointer, `x29 = E − fpToCfa`, the CFA's base). This is what the unwind rows of the function's
body's row (`bodyRow`) reads, so an unwind from a state at the body's `sp` at a body-row
address with it finds the caller. -/
def UnwindOk (cfg : FrameConfig) (ra : Int64) (t s : MachineData) : Prop :=
  let g := geometry cfg
  UnwindCells cfg ra t s ∧
    (g.record = false → s.regs.X30.toBitVec = ra.toBitVec ∧ s.regs.X29 = t.regs.X29) ∧
    (∀ f, g.fpToCfa = some f → s.regs.X29.toBitVec = below t.regs.SP.toBitVec f)

/-- **The state is a nested activation's boundary for the call from `s`**, under the CIE row
(the one at a function's entry and at its epilogues' `ret`s): the CIE row recovers the return
address from `x30` and every other register from itself, so unwinding `st` there gives the
call site's frame, with the continuation `ret` and `x19`–`x29` as at `s`, exactly when `x30` is
`ret` and `x19`–`x29` are `s`'s (its CFA, `sp`, is the call site's `sp` `B` where `StaysOut`
asks). A recursive activation entered from that call is such a state at its entry, and at an
epilogue's `ret` once the epilogue has reloaded `x30`, `x29` and the saved registers. -/
def NestedAt (s : MachineData) (ret : Int64) (st : MachineState) : Prop :=
  st.data.regs.X30.toInt64 = ret ∧ AAPCS64.SavedRegs s st.data

instance (s : MachineData) (ret : Int64) (st : MachineState) : Decidable (NestedAt s ret st) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **The function's own states for the call from `s` to the continuation `ret`**: at its code
(`InFn`: `fnCode`), unless at a CIE-row address (`InCie`: `cieCode`) and unwinding there as the
nested activation's boundary (`NestedAt`). A callee of that call must be in none of them at the
caller's `sp` before it returns (`StaysOut`): at a body-row address, or any other row's but the
CIE's, it must not be there at all, and at a CIE-row address only as an unwinder applying that
row would recover the call site. -/
def OwnState (InFn InCie : Int64 → Prop) (s : MachineData) (ret : Int64) (st : MachineState) :
    Prop :=
  InFn st.pc ∧ ¬(InCie st.pc ∧ NestedAt s ret st)

instance (InFn InCie : Int64 → Prop) [DecidablePred InFn] [DecidablePred InCie] (s : MachineData)
    (ret : Int64) (st : MachineState) : Decidable (OwnState InFn InCie s ret st) :=
  inferInstanceAs (Decidable (_ ∧ ¬(_ ∧ _)))

/-- **A callee entered at `t'` has returned properly at `u`**: at the continuation `x30` of its
entry with `sp` back at the caller's `B` (`Returned`), aligned, and with `x19`–`x29` as at the
entry (`AAPCS64.SavedRegs`). `EntersValidCallee`'s postcondition, at the run's first return. -/
abbrev ReturnsFrom (t' : MachineState) (B : BitVec 64) (u : MachineState) : Prop :=
  Returned t'.data.regs.X30.toInt64 B u ∧ SpAligned u.data ∧ AAPCS64.SavedRegs t'.data u.data

/-- **The call at `st` enters a valid callee**: every state `t'` its step reaches (the callee's
entry, or a veneer's first instruction on the way to it) is at a valid entry (`ValidEntry`: a
procedure entry of the linked image, or a veneer or PLT entry to one; `FunctionContract` takes it
as a parameter, excluding the function's own code past its entry), is not the continuation (`t'.pc` is not
the return address `x30` the call wrote, so entering is not returning: `not_returned_of_pc_ne`),
and from it every guarded aligned run stops at the first return to that address with `sp` back at
`B` (`Returned`), aligned and with `x19`–`x29` as at `t'` (`AAPCS64.SavedRegs`), **at every state**
of the veneer's and the callee's run (`Always`) keeping the caller's `Cells` (its unwind cells),
so an unwind from inside the callee finds the caller's record and saves, and in none of the
caller's own states `Own ret` at `sp = B`, for the continuation `ret` (`StaysOut`; `BodyInv`
takes `OwnState`), so no state of the callee is taken for one of the caller's activation. That is the shape of `CalleeContract`'s invariant, which `CallRule` takes. A
target that is not a procedure, such as a label of the caller's own body or epilogue, does not
return so. -/
def EntersValidCallee [PACFunction] (R : SymbolResolver) (X : Executable) (B : BitVec 64)
    (ValidEntry : Int64 → Prop) (Cells : MachineData → Prop) (Own : Int64 → MachineState → Prop)
    (st : MachineState) : Prop :=
  alignedStep R X st fun t' =>
    ValidEntry t'.pc ∧ t'.pc ≠ t'.data.regs.X30.toInt64 ∧
      Always (fun u => Cells u.data ∧
          StaysOut (Own t'.data.regs.X30.toInt64) t'.data.regs.X30.toInt64 B u)
        (gstepUntil (alignedMachine R) SpAligned X (Returned t'.data.regs.X30.toInt64 B))
        (ReturnsFrom t' B)
        t'

/-- A state whose `pc` is not the continuation is not a return to it: the entry of a call that
`EntersValidCallee` (or `CallRule`, with `a ≠ ret`) accepts is not a zero-step return. -/
theorem not_returned_of_pc_ne {ret : Int64} {B : BitVec 64} {st : MachineState}
    (h : st.pc ≠ ret) : ¬Returned ret B st :=
  fun hr => h hr.1

/-- **The body's invariant at a state of this activation**: at every state of the body run whose
`pc` is the function's body-row code (`InBody`: `FunctionContract`'s `bodyCode`, the
instructions whose unwind row is the body's) and whose `sp` is this activation's `B` (so not a
callee's, nor a recursive activation's), the frame's unwind state is intact (`UnwindOk`: what
the body row reads, the unwind cells and the live unwind registers), a call there enters a valid
callee that is in none of the function's own states for that call (`Own st.data`, with the
continuation; `FunctionContract`'s `OwnState`) at `B` until it returns (`EntersValidCallee`),
and a register branch `br` there lands on one of `Targets st.pc`, the targets allowed to a `br`
at that address (`FunctionContract`: the addresses of the labels that the `dispatch` part
holding it declares), the semantic counterpart of `FnPart.ok`'s rule that a `br` is only in a
`dispatch` part, to labels of the body. -/
def BodyInv [PACFunction] (cfg : FrameConfig) (ra : Int64) (t : MachineData) (R : SymbolResolver)
    (X : Executable)
    (InBody : Int64 → Prop) (Own : MachineData → Int64 → MachineState → Prop)
    (ValidEntry : Int64 → Prop) (Targets : Int64 → Int64 → Prop) (st : MachineState) : Prop :=
  let B := (geometry cfg).bodySp t.regs.SP.toBitVec
  InBody st.pc → st.data.regs.SP.toBitVec = B →
    UnwindOk cfg ra t st.data ∧
      (CallAt X st →
        EntersValidCallee R X B ValidEntry (UnwindCells cfg ra t) (Own st.data) st) ∧
      (BrAt X st → alignedStep R X st fun t' => Targets st.pc t'.pc)

/-- **The function's contract**, the counterpart of the feasibility theorem's
`frame_correct` (`AArch64Asm.Feasibility.Frame`). The function is linked as `fl`, the code
`fnProg c parts` as linked (`LinkedAs`, a shape relation: each call site's `bl` either
unchanged or replaced by a `bl` with some displacement, which it does not require to reach the
symbol), in a unit
`before ++ (fl ++ after)` (which may hold its callees) run under `Rs`: the same executable in
which `CallRule` runs each call (its `callUnit` is this unit, split at the call;
`linkedAs_call`), so the call rule's run applies to the body's calls. With `CallRule`'s `Own`
the function's own states for that call (`own s ret`, `OwnState`), every state of the call at
the function's body-row code with `sp = B` is the call sequence's own or the return
(`CallStaysOut`: a body-row address is never exempt), so `BodyInv` at every state of the call
follows from `BodyInv` at the call sequence's own states and from the return on (for a GOT call,
the `blr`'s included, where its
`EntersValidCallee` is a separate obligation; `bodyInv_of_staysOut`, in
`AArch64Asm.Frame.Proof.Call`). For the chosen entry state
`t`:
* **the checked body**: `Frame.function` accepted `parts` (the syntactic rules of 17.4: no
  write to `sp` or to a register the unwind row keeps, branches inside the function, a `br` only
  in a `dispatch` part whose declared targets are labels of the body, calls to names defined
  elsewhere or the function's own entry);
* **the valid entries**: `ValidEntry`, the addresses a call may enter (the linked image's
  procedure entries, and veneers and PLT entries to them), which exclude the function's own code
  past its entry (recursion enters at the prologue);
* **the function's code, by unwind row**, read from the CFI the function emits (`fnFrag`,
  `rowAt`): `inBody` (`bodyCode`), its instructions whose row is the body's, where a state at
  `sp = B` is this activation's, so where `BodyInv` applies; and `own` (`OwnState` over
  `fnCode`, every address, and `cieCode`, the instructions whose row is the CIE's), the states
  its callees must not be in at `B`: any at its code, but at a CIE-row address one that unwinds
  under that row to the call site (`NestedAt`), as a recursive activation does at its entry and
  at a `ret` after its epilogue restored `sp`, `x30`, `x29` and the saved registers;
* **the body premise**: from every state in `FrameInv` with the arguments as on entry
  (`SameArgs`, which the prologue guarantees), at the body's start, every guarded aligned run
  (calls at aligned states: `gstepUntil (alignedMachine Rs) SpAligned`) stops at the first state at
  an epilogue's entry (the final one, or an `earlyReturn`'s) **with `sp` at this activation's
  `B`** (`atExit`; a recursive activation reaches the same addresses at a lower `sp`, as in
  `Returned`), in `FrameInv` with the rest of memory now `R'`, with `Q t`, and aligned; and
  **at every state of the run** (`Always`), the stopping one included, `BodyInv`: in this activation's body
  the record and the saved registers' slots hold their saved values (`UnwindCells`: the unwind
  row is right at every boundary, not only at the ends), every call taken there enters a
  valid callee (`EntersValidCallee`), and every `br` taken there lands on a label that the
  `dispatch` part holding it declares (`dispatchBrs`: the index of each `br` of a dispatch part,
  matched by its own address, with its part's targets; a label at its address in the unit; `Jump.br_lands` with `Jump.toBr_runs` for a jump table), the body's
  semantic obligations of
  `docs/ASM-aarch64.md`;
* **`Q`** reads only state disjoint from `leaveClobbers` (`d`: say `x0`–`x7`), and memory, which
  the epilogue does not write (`LeavePreservesMem`);
* **the conclusion**: from `AAPCS64.Call (stackNeed c.cfg e t) R ra t`, an aligned run of the
  whole unit from the prologue reaches `pc = ra` (stated explicitly: `AAPCS64.Ret` says nothing
  of `pc`) with `sp` aligned, `AAPCS64.Ret` and `Q`.

Proved for every frame and parts: `function_correct`, in `AArch64Asm.Frame.Proof.Function`. -/
def FunctionContract [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) : Prop :=
  ∀ (before fl after : Code) [WellFormedLayout (before ++ (fl ++ after))]
    (Rs : SymbolResolver) (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData) (name : String)
    (ValidEntry : Int64 → Prop),
    let W := before ++ (fl ++ after)
    let X := W.toExecutable
    let base := before.length + (enter c).prog.length
    let B := (geometry c.cfg).bodySp t.regs.SP.toBitVec
    let atExit : MachineState → Prop := fun st =>
      (∃ j ∈ exits c parts, st.pc = W.toExecutable.addrOf (base + j)) ∧
        st.data.regs.SP.toBitVec = B
    let inBody : Int64 → Prop := bodyCode c parts W before.length
    let own : MachineData → Int64 → MachineState → Prop :=
      OwnState (fnCode c parts W before.length) (cieCode c parts W before.length)
    let targets : Int64 → Int64 → Prop := fun brPc pc =>
      ∃ b ∈ dispatchBrs c parts, brPc = W.toExecutable.addrOf (base + b.1) ∧
        ∃ l ∈ b.2, W.toExecutable.labels.label? l = some pc
    let I := BodyInv c.cfg ra t Rs X inBody own ValidEntry targets
    (∃ items, Frame.function c.cfg name parts = .ok items) →
    LinkedAs (fnProg c parts) fl →
    (∀ pc, ValidEntry pc → ∀ j, 0 < j → j < fl.length →
      pc ≠ W.toExecutable.addrOf (before.length + j)) →
    d.disjoint (geometry c.cfg).leaveClobbers = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat →
    (∀ s, FrameInv c.cfg e R ra t s → SameArgs t s →
      Always I (gstepUntil (alignedMachine Rs) SpAligned X atExit)
        (fun st => atExit st ∧ FrameInv c.cfg e R' ra t st.data ∧ Q t st.data ∧
          SpAligned st.data)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) R ra t →
    Eventually (alignedStep Rs X)
      (fun st => st.pc = ra ∧ SpAligned st.data ∧
        AAPCS64.Ret (stackNeed c.cfg e t) R' ra t st.data ∧ Q t st.data)
      ⟨t, W.toExecutable.addrOf before.length⟩

/-! ## Calls from the body -/


/-- **The callee's contract at a call**, as `CallRule` takes it: from every call-site state `s`
satisfying `Pre` and every state `t'` the call reaches at `a` (`Called`: only `x16`, `x17` and
`x30 = ret` changed) satisfying `AAPCS64.Call` with the arguments `args` at `sp` beside `Rc`,
every guarded aligned run (linked against `R`) stops at the first state that is a return
(`Returned ret B`) or in the enclosing run's stop condition `Stop`, and that state is a return:
aligned, with `AAPCS64.Ret`, the argument area still owned beside `Rc'`, and the callee's
result facts `Mres t'`, indexed by the callee's entry state (so a callee returning its incoming
`x30` gives `Mres t'`, not a fact about the caller's `x30`). So the callee reaches no `Stop` state
before it returns, and at every state of its run (`Always`), not only on return, it keeps `Keep`
(`CallRule`: the caller's unwind cells) and stays out of the caller's code `Own` at the caller's
`sp` (`StaysOut`: such a state is the return). `Reach s t'` narrows the entries to those the call
can produce (`CallRule`: on the GOT path, `x16 = a` with `x17` and the flags as at the call), so a
stop condition is never asked of an impossible entry. -/
def CalleeContract [PACFunction] (R : SymbolResolver) (X : Executable) (a ret : Int64)
    (B : BitVec 64) (e : Nat) (args : List UInt8)
    (Rc Rc' : Mem 64 → Prop) (Stop : MachineState → Prop) (Keep : MachineData → Prop)
    (Own : MachineState → Prop) (Reach : MachineData → MachineData → Prop) (Pre : MachineData → Prop)
    (Mres : MachineData → MachineData → Prop) : Prop :=
  ∀ s, Pre s → ∀ t', Called a ret s ⟨t', a⟩ → Reach s t' →
    AAPCS64.Call e (Eq (args.At t'.regs.SP.toBitVec) ⋆ Rc) ret t' →
    Always (fun u => Keep u.data ∧ StaysOut Own ret B u)
      (gstepUntil (alignedMachine R) SpAligned X (fun st => Returned ret B st ∨ Stop st))
      (fun st => Returned ret B st ∧ SpAligned st.data ∧
        AAPCS64.Ret e (Owned args.length t'.regs.SP.toBitVec ⋆ Rc') ret t' st.data ∧
        Mres t' st.data)
      ⟨t', a⟩

/-- **The callee's entry is not a return** when the callee is not the continuation (`a ≠ ret`,
which `CallRule` requires of a taken call): so `CalleeContract` cannot be met by the zero-step
run at the entry, and the callee's code must run to its return. -/
theorem Called.not_returned {a ret : Int64} {B : BitVec 64} {s : MachineData} {st : MachineState}
    (hne : a ≠ ret) (h : Called a ret s st) : ¬Returned ret B st :=
  fun hr => hne (h.1.symm.trans hr.1)

/-- The addresses of the linked call's instructions, from `P`: the `bl`, or the GOT call's four.
-/
def callAddrs (cm : CodeModel) (nullable : Bool) (P : Int64) : List Int64 :=
  match CodeModel.callAccess cm nullable with
  | .branch => [P]
  | .gotCall => [P, P + 4, P + 8, P + 12]

/-- The 4 KiB page of a GOT slot at `slot`, which `adrp :got:` puts in its register. -/
def gotPage (slot : Int64) : BitVec 64 := slot.toBitVec &&& ~~~4095#64

/-- **The call sequence's own states** from the call-site state `s` at `P`, the states its run
passes through at its own addresses (`callAddrs`) before it reaches the callee's entry or the
continuation: on the direct path the `bl`'s, `s` itself; on the GOT path, with the slot at
`slot`, the `adrp`'s (`s`), the `ldr`'s (`x16` the slot's page, `gotPage slot`), the `cbz`'s
(`x16 = a`, the slot's contents) and, unless the slot holds 0 (the call skipped), the `blr`'s
(`x16 = a`). Nothing else changes. -/
def CallSeqState (cm : CodeModel) (nullable : Bool) (P a slot : Int64) (s : MachineData)
    (u : MachineState) : Prop :=
  match CodeModel.callAccess cm nullable with
  | .branch => u = ⟨s, P⟩
  | .gotCall => u = ⟨s, P⟩ ∨ u = ⟨{ s with regs := s.regs.setXReg .X16 (gotPage slot) }, P + 4⟩ ∨
      u = ⟨{ s with regs := s.regs.setXReg .X16 a.toBitVec }, P + 8⟩ ∨
      (a ≠ 0 ∧ u = ⟨{ s with regs := s.regs.setXReg .X16 a.toBitVec }, P + 12⟩)

/-- **A call sequence's own state is the call site's state but for `x16`**: every other
general-purpose register, `sp`, `tpidr_el0`, the pointer-authentication state, memory and the
flags are as at `s`, and the `pc` is one of the call's own addresses. -/
theorem CallSeqState.keeps {cm : CodeModel} {nullable : Bool} {P a slot : Int64}
    {s : MachineData} {u : MachineState} (h : CallSeqState cm nullable P a slot s u) :
    Keeps [.X16] s u.data ∧ u.data.status = s.status ∧ u.pc ∈ callAddrs cm nullable P := by
  unfold CallSeqState at h
  unfold callAddrs
  cases hacc : CodeModel.callAccess cm nullable <;> rw [hacc] at h <;> simp only
  · subst h; exact ⟨Keeps.refl _ _, rfl, List.mem_singleton_self _⟩
  · rcases h with rfl | rfl | rfl | ⟨-, rfl⟩
    · exact ⟨Keeps.refl _ _, rfl, by simp⟩
    · exact ⟨Keeps.setXReg _ _ (by simp) _, rfl, by simp⟩
    · exact ⟨Keeps.setXReg _ _ (by simp) _, rfl, by simp⟩
    · exact ⟨Keeps.setXReg _ _ (by simp) _, rfl, by simp⟩

/-- **A call stays out of the caller's code**, from the call-site state `s`: a state of the call
at the caller's `sp` `B` that is one of the caller's own (`Own`) is the return to the
continuation `ret`, or one of the call sequence's own states (`CallSeqState`). `CallRule`
concludes it at every state of the call's first phase, the veneer's and the callee's entry
included; from the callee's entry on, it concludes `StaysOut`. -/
def CallStaysOut (Own : MachineState → Prop) (cm : CodeModel) (nullable : Bool) (P a slot ret : Int64)
    (B : BitVec 64) (s : MachineData) (u : MachineState) : Prop :=
  u.data.regs.SP.toBitVec = B → Own u →
    Returned ret B u ∨ CallSeqState cm nullable P a slot s u

/-- **The call rule** (proved for every frame with a record: `callRule_correct`, in
`AArch64Asm.Frame.Proof.Call`), the counterpart of x86-64's `call_rule` (`X86Asm.Frame.Body`),
for the call `CodeModel.call cm nullable sym skip` emits, as linked (`linkedCall`) at `P` in its
unit `U = callUnit before cm nullable sym skip off rest`, from a frame of configuration `cfg`
entered in `t`. With `B` the body's `sp`, `base = B + bodyBase` the body area's start, and the
call's stack arguments `args` at `base`:

* **the frame**: `cfg` has a record (a recordless frame keeps `x30 = ra` live, which the call
  overwrites), and `|args| ≤ out`. The call-site states are those satisfying the caller's
  predicate `Pre` (as in x86-64's `call_rule`: it fixes the register arguments, say an `x8`
  result buffer in `L` or by-reference copies), each in `FrameInvS` with the body area's
  contents `S = Args args base ⋆ Owned (out − |args|) (base + |args|) ⋆ L`, where `L` holds the
  locals, any by-reference copies and an `x8` result buffer, and with the rest of memory
  `R = CallReady acc slot a R₀` (the GOT slot filled, on the GOT path; `call_correct`'s
  `h_mem`). `BodyArea` fixes the body area's footprint, so the slot, in `R`, is outside it. In
  `onePush`, `out = 0`, so `args = []`.
* **the linked image**, `call_correct`'s premises: `A64Layout U`; a link model `M`, the unit run
  under `M.resolver`, `null sym = nullable`, `M.addrValue null sym = some a`, and `a` 4-aligned
  unless the call is skipped; on the direct path the call site's resolution
  (`M.Call26At null T P sym off`) and an `AlignedVeneer` from `P + off` to `a` **over the call
  site's state as the `bl` leaves it** (a `Pre` state with `x30 = ret`), so the premise cannot
  hold vacuously nor ask anything of a state the `bl` cannot produce; on the GOT path,
  `M.got sym = some slot`.
* **the boundaries**: the run stops at the first return to the continuation (`Returned ret B`)
  or at the enclosing run's stop condition `Stop` (say `FunctionContract`'s epilogue entries;
  `fun _ => False` for none), together `Halt`. `Stop` does not hold in the call's own code
  (`callAddrs`); the veneer reaches `a` without stepping from a `Halt` state or one where the
  caller's unwind cells fail, or one of the caller's own states `Own` at `sp = B`
  (`AlignedVeneerAvoiding`); and a taken call's callee is not its
  continuation (`a ≠ ret`), so entering the callee is not returning from it
  (`Called.not_returned`).
* **the caller's unwind cells** (`UnwindCells`) hold at every state of the call, the veneer's
  and the callee's included (`CalleeContract`'s `Keep`, and `Always` in the conclusion), so an
  unwind from inside the callee finds the caller's record and saves, as `EntersValidCallee`
  requires of a body's calls.
* **the caller's own states** `Own` (for a function's call from `s` to `ret`, `OwnState … s
  ret`: a state at its code `fnCode`, but at a CIE-row address one unwinding there to the call
  site, `NestedAt`; `fun _ => False` for none, which gives back the
  rule without it, `CallRule.cells`): the veneer and the callee are in none of them at the
  caller's `sp` `B` until the return (`StaysOut`; the veneer avoids those states), so every own
  state of the call there is one of the call sequence's own or the return (`CallStaysOut`), at
  which the body's prover knows its own invariant (`bodyInv_of_staysOut`).
* **the callee**, unless the call is skipped (a null weak reference, where no callee runs):
  `CalleeContract` from `Pre`, for `Stop`, with the callee's rest `Fr ⋆ LocalArea L ⋆ outRest ⋆ R` (it gets
  the frame's reservation `e`, unchanged, at `sp = B`, the arguments at `B`, and the frame's own
  parts `Fr`, the locals, the rest of the outgoing area and the rest of memory as its untouched
  rest) returned as `Fr ⋆ LocalArea L' ⋆ outRest ⋆ R'` (`Fr` the same predicate; the locals'
  bytes still the locals' (`LocalArea` fixes their footprint, so a callee cannot move them into
  `R'`), their contents now `L'`, the callee's effects on the copies and the result buffer; the
  rest now `R' = CallReady acc slot a R₀'`; `x19`–`x29` and `sp` as at the call, `x0`–`x18`,
  `x30` and NZCV arbitrary) with the result facts `Mres t'` (about `x0`/`x1` and, through `L'`,
  memory). The returned memory is what `FrameInvS` needs back (`Geometry.bodyArea_of_parts`).
* **the conclusion**: from every call-site state `s` satisfying `Pre`, every guarded aligned run
  that stops at `Halt` either reaches the continuation `ret = P + callBytes` (`Returned ret B`)
  with `sp` aligned, the call skipped (a nullable `sym` with a zero slot: only `x16`, now 0,
  changed), or reaches the callee's entry `st` (`Called a ret s st`, the state the call
  **actually** reaches, with the `x16`, `x17` and NZCV the call left there, and `Reach s st.data`:
  on the GOT path `x16 = a`), aligned, from which
  every guarded aligned run that stops at `Halt` reaches the **first** return to the
  continuation, with `sp` aligned, the frame in `FrameInvS` with the body area's contents
  `Owned out base ⋆ L'` and the rest `R'`, and `Mres st.data`: the result facts about that
  entry. Neither phase crosses `Halt` early, so the summary is a run of the enclosing body's
  `gstepUntil … Stop`. At every state of the first phase the call stays out of `Own`
  (`CallStaysOut` from `s`), and at every state of the second, the callee's, it stays out
  outright (`StaysOut`). -/
def CallRule [PACFunction] (cfg : FrameConfig) : Prop :=
  ∀ (cm : CodeModel) (nullable : Bool) (sym skip : Kraken.Label) (off : Int64)
    (before rest : Code) [WellFormedLayout (callUnit before cm nullable sym skip off rest)]
    (M : LinkModel) (null : Kraken.Label → Bool) (a slot : Int64)
    (T : Kraken.Label → Int → Int → Option Int)
    (e : Nat) (args : List UInt8) (L L' R₀ R₀' : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (Stop : MachineState → Prop) (Own : MachineState → Prop) (Pre : MachineData → Prop)
    (Mres : MachineData → MachineData → Prop),
    let U := callUnit before cm nullable sym skip off rest
    let X := U.toExecutable
    let P := U.toExecutable.addrOf before.length
    let ret := P + callBytes cm nullable
    let acc := CodeModel.callAccess cm nullable
    let g := geometry cfg
    let E := t.regs.SP.toBitVec
    let B := g.bodySp E
    let base := g.bodyAddr E
    let outRest := Owned (g.out - args.length) (base + .ofNat 64 args.length)
    let R := LinkModel.CallReady acc slot a R₀
    let R' := LinkModel.CallReady acc slot a R₀'
    let Fr := FrameParts cfg ra t
    let S := Args args base ⋆ outRest ⋆ L
    let skipped := nullable = true ∧ a = 0
    let Halt : MachineState → Prop := fun st => Returned ret B st ∨ Stop st
    let Reach : MachineData → MachineData → Prop := fun s t' =>
      acc = .gotCall → t'.regs.X16 = a.toUInt64 ∧ t'.regs.X17 = s.regs.X17 ∧ t'.status = s.status
    cfg.record = true → args.length ≤ g.out →
    (∀ s, Pre s → FrameInvS cfg e S R ra t s) →
    A64Layout U → null sym = nullable → M.addrValue null sym = some a →
    (¬skipped → a.toBitVec.toNat % 4 = 0) →
    (¬skipped → a ≠ ret) →
    (∀ st, Stop st → st.pc ∉ callAddrs cm nullable P) →
    (acc = .branch → M.Call26At null T P sym off ∧
      AlignedVeneerAvoiding M.resolver X (P + off) a
          (fun st => Halt st ∨ ¬UnwindCells cfg ra t st.data ∨
            (st.data.regs.SP.toBitVec = B ∧ Own st))
        (fun s' => ∃ s, Pre s ∧ s' = { s with regs := s.regs.setXReg .X30 ret.toUInt64 })) →
    (acc = .gotCall → M.got sym = some slot) →
    (¬skipped →
      CalleeContract M.resolver X a ret B e args (Fr ⋆ g.LocalArea E L ⋆ outRest ⋆ R)
        (Fr ⋆ g.LocalArea E L' ⋆ outRest ⋆ R') Stop (UnwindCells cfg ra t) Own Reach Pre Mres) →
    ∀ s, Pre s →
      Always (fun u => UnwindCells cfg ra t u.data ∧ CallStaysOut Own cm nullable P a slot ret B s u)
        (gstepUntil (alignedMachine M.resolver) SpAligned X Halt)
        (fun st => if skipped then
            Returned ret B st ∧ SpAligned st.data ∧
              st.data = { s with regs := s.regs.setXReg .X16 0 }
          else Called a ret s st ∧ Reach s st.data ∧ SpAligned st.data ∧
            Always (fun u => UnwindCells cfg ra t u.data ∧ StaysOut Own ret B u)
              (gstepUntil (alignedMachine M.resolver) SpAligned X Halt)
              (fun st' => Returned ret B st' ∧ SpAligned st'.data ∧
                FrameInvS cfg e (Owned g.out base ⋆ L') R' ra t st'.data ∧ Mres st.data st'.data)
              st)
        ⟨s, P⟩

/-- `CallRule`'s callee premise holds outright for a skipped call (a null weak reference): the
rule asks nothing of a callee that never runs, so it applies to the nullable skip. -/
theorem CallRule.callee_of_skipped {nullable : Bool} {a : Int64} {C : Prop}
    (h : nullable = true ∧ a = 0) : ¬(nullable = true ∧ a = 0) → C :=
  fun hn => absurd h hn

/-- With `Pre` a single call-site state, `CalleeContract` asks for the callee's run from that
state only: the caller's register arguments (an `x8` buffer, by-reference pointers) are what
`Pre` fixes, not arbitrary. -/
theorem CalleeContract.of_eq [PACFunction] {R : SymbolResolver} {X : Executable} {a ret : Int64}
    {B : BitVec 64} {e : Nat}
    {args : List UInt8} {Rc Rc' : Mem 64 → Prop} {Stop : MachineState → Prop}
    {Keep : MachineData → Prop} {Own : MachineState → Prop} {Reach : MachineData → MachineData → Prop}
    {Mres : MachineData → MachineData → Prop} {s₀ : MachineData}
    (h : ∀ t', Called a ret s₀ ⟨t', a⟩ → Reach s₀ t' →
      AAPCS64.Call e (Eq (args.At t'.regs.SP.toBitVec) ⋆ Rc) ret t' →
      Always (fun u => Keep u.data ∧ StaysOut Own ret B u)
        (gstepUntil (alignedMachine R) SpAligned X (fun st => Returned ret B st ∨ Stop st))
        (fun st => Returned ret B st ∧ SpAligned st.data ∧
          AAPCS64.Ret e (Owned args.length t'.regs.SP.toBitVec ⋆ Rc') ret t' st.data ∧
          Mres t' st.data)
        ⟨t', a⟩) :
    CalleeContract R X a ret B e args Rc Rc' Stop Keep Own Reach (· = s₀) Mres := by
  rintro s rfl
  exact h

/-! ## `va_start` -/

open Varargs

/-- The values of the registers, as `Varargs.Addr.value` reads them: `sp` and every
general-purpose register, unsigned. -/
def regsOf (s : MachineData) : XRegOrSp → Option Int
  | .SP => some (s.regs.SP.toNat : Int)
  | .reg r => some ((s.regs.getXReg r).toNat : Int)

/-- A `va_list` at `a`: `__stack`, `__gr_top` and `__vr_top` (8 bytes each), then `__gr_offs` and
`__vr_offs` (4 bytes each), little-endian, each modulo its width. -/
def VaListCell (stack grTop vrTop grOffs vrOffs : Int) (a : BitVec 64) : Mem 64 → Prop :=
  Eq ((Int.toBytes 8 stack ++ Int.toBytes 8 grTop ++ Int.toBytes 8 vrTop ++
    Int.toBytes 4 grOffs ++ Int.toBytes 4 vrOffs).At a)

/-- **`va_start`'s contract** (proved: `start_correct`, in `AArch64Asm.Frame.Proof.Varargs`), for the named parameters `s` and the operands `o`. From a
state where the `va_list`'s address `va` is 8-byte aligned and its 32 bytes are owned, disjoint
from the live general-purpose save area `[E − G, E)` (its bytes `gs`, the saved `x_NGRN`–`x7`
that `va_arg` reads through the `va_list`) and from the rest `F`, the save-area operand is `E − G` and the CFA operand `E` (`G = s.gpSize`;
what `Frame.vaOps` gives in a frame's body, `FrameInvS.vaStart_operands`), and `sp` is aligned,
`Varargs.start s o` runs aligned to its end and leaves the `va_list` of the plan's section 2:
`__stack = E + stackOffset`, `__gr_top = E`, `__vr_top = E − alignUp G 16`, `__gr_offs = −G` and
`__vr_offs = 0`, with the save area unchanged; it changes only `StartOps.clobbers o` (`S`, and
`T` when used), not the flags, and no other memory: no other known byte (the frame `F`) and no
UNKNOWN byte (`Clobbers.Agree`, with no `unknown`). A `va_list` over the save area (say
`va = save`) is excluded (`StartContract.va_ne_save`): it would overwrite saved arguments while
still storing every field right. -/
def StartContract [PACFunction] (s : Start) (o : StartOps) : Prop :=
  ∀ [WellFormedLayout (Varargs.start s o)] (E va : Int) (gs : List UInt8) (F : Mem 64 → Prop),
    gs.length = s.gpSize →
    Kraken.FragmentSpec (alignedStep SymbolResolver.empty) (Varargs.start s o)
      (fun st => o.va.value (regsOf st) = some va ∧ va % 8 = 0 ∧
        o.save.value (regsOf st) = some (E - s.gpSize) ∧ o.cfa.value (regsOf st) = some E ∧
        SpAligned st ∧
        (st.dmem =⋆ Owned 32 (.ofInt 64 va) ⋆ Eq (gs.At (.ofInt 64 (E - s.gpSize))) ⋆ F))
      (fun st st' =>
        (st'.dmem =⋆ VaListCell (E + s.stackOffset) E
          (E - (VerifiedAsm.Frame.alignUp s.gpSize 16 : Nat)) (-(s.gpSize : Int)) 0
          (.ofInt 64 va) ⋆ Eq (gs.At (.ofInt 64 (E - s.gpSize))) ⋆ F) ∧
        (StartOps.clobbers o).Agree st st' ∧ SpAligned st')

/-- Owned bytes at `a` and bytes `gs` at `a`, separately, leave `gs` empty: both would hold `a`. -/
theorem owned_sep_at_eq_nil {n : Nat} {a : BitVec 64} {gs : List UInt8} {F : Mem 64 → Prop}
    {m : Mem 64} (hn : 0 < n) (h : (Owned n a ⋆ Eq (gs.At a) ⋆ F) m) : gs = [] := by
  obtain ⟨_, _, -, -, ⟨x1, x2, -, hd, ⟨bs, hl, hbs⟩, hx2⟩, -⟩ := h
  cases gs with
  | nil => rfl
  | cons g gs =>
    exfalso
    have h1 : a ∈ x1 := hbs ▸ (mem_At_iff bs a a).2 ⟨0, by omega, by simp⟩
    have h2 : a ∈ x2 := hx2 ▸ (mem_At_iff (g :: gs) a a).2 ⟨0, by simp, by simp⟩
    have := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd a
    simp only [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at this
    exact this ⟨h1, h2⟩

/-- **`StartContract` excludes a `va_list` at the save area**: with a nonempty save area, no
memory satisfies its precondition with `va = save = E − G`. -/
theorem StartContract.va_ne_save {G : Nat} {E va : Int} {gs : List UInt8} {F : Mem 64 → Prop}
    {m : Mem 64} (hG : 0 < G) (hl : gs.length = G)
    (h : m =⋆ Owned 32 (.ofInt 64 va) ⋆ Eq (gs.At (.ofInt 64 (E - G))) ⋆ F) : va ≠ E - G := by
  intro heq
  rw [heq] at h
  have := owned_sep_at_eq_nil (by decide) h
  subst this
  simp at hl
  omega

/-- **`va_start` in a frame** (proved: `frameStart_correct`), the frame-facing contract: `Frame.vaStart v`, for the
frame's `VaStart` (`Frame.vaOps`), in the body of a frame (`FrameInvS`), with the `va_list`'s
32 bytes in the body area's contents (`inBody`) or in the rest of memory (a buffer the caller
owns), so **disjoint from all the frame's own data** (`FrameParts`: the record, the saved
registers, the general-purpose save area, the padding), leaves the frame in `FrameInvS` with
those bytes the `va_list` of `StartContract`, changing only `StartOps.clobbers`. The raw store
contract `StartContract` is the general one; in a frame its operands are
`FrameInvS.vaStart_operands`'s. -/
def FrameStartContract [PACFunction] (cfg : FrameConfig) (v : VaStart (geometry cfg)) : Prop :=
  ∀ [WellFormedLayout (vaStart v)] (e : Nat) (S R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) (va : Int) (inBody : Bool),
    let E : Int := t.regs.SP.toBitVec.toNat
    let G := v.start.gpSize
    let place (P : Mem 64 → Prop) : (Mem 64 → Prop) × (Mem 64 → Prop) :=
      if inBody then (P ⋆ S, R) else (S, P ⋆ R)
    let pre := place (Owned 32 (.ofInt 64 va))
    let post := place (VaListCell (E + v.start.stackOffset) E
      (E - (VerifiedAsm.Frame.alignUp G 16 : Nat)) (-(G : Int)) 0 (.ofInt 64 va))
    Kraken.FragmentSpec (alignedStep SymbolResolver.empty) (vaStart v)
      (fun st => v.ops.va.value (regsOf st) = some va ∧ va % 8 = 0 ∧
        FrameInvS cfg e pre.1 pre.2 ra t st)
      (fun st st' => FrameInvS cfg e post.1 post.2 ra t st' ∧
        (StartOps.clobbers v.ops).Agree st st' ∧ SpAligned st')

/-- A register whose `toBitVec` is `E − f` (without wrapping) has value `E − f`. -/
theorem toNat_below {v : UInt64} {E : BitVec 64} {f : Nat} (hv : v.toBitVec = below E f)
    (hf : f ≤ E.toNat) : (v.toNat : Int) = (E.toNat : Int) - f := by
  have hlt := E.isLt
  have : v.toNat = E.toNat - f := by
    rw [← UInt64.toNat_toBitVec, hv, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : f < 2 ^ 64)]
    omega
  omega

/-- **A frame's `va_start` operands, in the body**: for a frame's `VaStart` (`Geometry.vaOps`,
`Frame.vaOps`), in every state of the body (`FrameInvS`), the CFA operand evaluates to `E` and the
save-area operand to `E − G`, `StartContract`'s preconditions on them. -/
theorem FrameInvS.vaStart_operands {cfg : FrameConfig} {e : Nat} {S R : Mem 64 → Prop}
    {ra : Int64} {t s : MachineData} (h : FrameInvS cfg e S R ra t s)
    (v : VaStart (geometry cfg)) :
    v.ops.cfa.value (regsOf s) = some (t.regs.SP.toBitVec.toNat : Int) ∧
      v.ops.save.value (regsOf s) =
        some ((t.regs.SP.toBitVec.toNat : Int) - v.start.gpSize) := by
  obtain ⟨-, hroom, hsp, hfp, -⟩ := h
  have hN : cfg.N ≤ t.regs.SP.toBitVec.toNat := by simp only [geometry_N] at hroom; omega
  have hcfa : (geometry cfg).cfaAddr.value (regsOf s) = some (t.regs.SP.toBitVec.toNat : Int) := by
    unfold Geometry.cfaAddr
    split
    · rename_i f hf
      have hfN : f ≤ cfg.N := by
        rw [geometry_fpToCfa] at hf
        have := cfg.P_le; have hNP : cfg.N = cfg.P + cfg.A_b := rfl
        unfold FrameConfig.fpToCfa FrameConfig.recordFromE at hf
        split at hf
        · split at hf
          · simp only [Option.some.injEq] at hf; split at hf <;> omega
          · simp at hf
        · simp at hf
      have hx := toNat_below (hfp f (by rw [geometry_fpToCfa] at hf ⊢; exact hf)) (by omega)
      simp only [Addr.value, regsOf, Option.map_some, Reg64s.getXReg] at hx ⊢
      rw [hx]; congr 1; omega
    · rename_i hf
      rw [geometry_fpToCfa] at hf
      have hlt := t.regs.SP.toBitVec.isLt
      have hspn : (s.regs.SP.toNat : Int) = (t.regs.SP.toBitVec.toNat : Int) - cfg.N := by
        have hm : (t.regs.SP.toBitVec.toNat - cfg.N) % 2 ^ 64 = t.regs.SP.toBitVec.toNat - cfg.N :=
          Nat.mod_eq_of_lt (by omega)
        have : s.regs.SP.toNat = t.regs.SP.toBitVec.toNat - cfg.N := by
          rw [← UInt64.toNat_toBitVec, hsp, Geometry.bodySp, geometry_bodyFromE,
            Varargs.bodyFromE_noFp hf, BitVec.toNat_ofNat, hm]
        omega
      simp only [Addr.value, regsOf, Option.map_some, geometry_N, hspn]
      congr 1; omega
  have hs := v.start_eq
  rw [geometry_start] at hs
  have hG : (geometry cfg).gpFromE = v.start.gpSize := by simp [FrameConfig.G, hs]
  refine ⟨by rw [v.cfa_eq]; exact hcfa, ?_⟩
  rw [v.save_eq, Geometry.gpAddr, Varargs.value_offset, hcfa, hG]
  simp only [Option.map_some]
  congr 1

end Frame

end AArch64Asm
