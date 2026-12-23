/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Link.Aligned
import AArch64Asm.Frame.States

/-!
# The aligned call sequence on concrete units (milestone 19, step 19.14)

`callSeq_always` and `call_correct_aligned` (`AArch64Asm.Link.Aligned`) are applied to concrete
link units, with every premise about the unit discharged here, so that a premise no unit can
meet, or a conclusion that says nothing about the call, does not build:

* `gotUnit`, the GOT call `CodeModel.call .pic true "f" ".Lskip"` alone at `0x1000`, under the
  AArch64 layout (`gotLayout`, `gotUnit_a64`): under `boundModel`, which binds `f` to `a`
  (`boundModel_f`), a taken call reaches the callee's entry `a` with the return address
  `0x1010` in `x30` (`gotCall_taken`, `gotCall_taken_correct`), keeping a memory invariant at
  every state and never stepping from `CallRule`'s boundary (the return to the continuation at
  the caller's `sp`, or a `Stop` at none of the call's addresses); under `model`, where `f` is
  unbound (`model_f`), the null slot skips to `0x1010` with only `x16` changed
  (`gotCall_skipped`);
* `blUnit`, a `bl` by 8 to `f`, two instructions on, with no veneer (`AlignedVeneer.refl`),
  under `directModel`, which binds `f` where the unit lays it out (`blUnit_f`, `blModel_f`):
  the call reaches it, by `call_correct_aligned`'s aligned run (`blCall_aligned`);
* `vnUnit`, a `bl` to a veneer, a `b` that takes one step to `f` (`vn_veneer`, avoiding
  `CallRule`'s `Halt` and the states outside `I`), with the veneer premise over the state the
  `bl` leaves (`vnPv` checks its `x30`): `callSeq_always`'s guarded run keeps `I` and reaches
  `f` with `x30 = 0x3004` (`vnCall_guarded`);
* `recUnit`, a recursive function with a frame pointer and both epilogues, run from `x0 = 2` in
  Kraken's executable semantics: aligned at every state, and at each call `Frame.StaysOut` with
  `Own := Frame.OwnState` (decided: the production predicate itself) holds along the trace, the
  recursive activations at the caller's `sp` only at CIE-row addresses (the entry and both
  `ret`s, by the emitted CFI's rows), unwinding there to the call site; with `x30` clobbered at
  the entry or at the early `ret`, or `x29` at the early `ret`, it fails;
* `recSUnit` and `recRUnit`, the same function signed (`pacRet`: `autiasp; ret`, `recSCfg`, and
  `retaa`, `recRCfg`), `recSUnit` run without FEAT_PAuth and both with key A under a hash PAC
  algorithm (`hashPac`; `PacReady` excludes `retaa` without FEAT_PAuth): `Frame.StaysOut` holds along the trace at every call, the recursive activations
  at the caller's `sp` only at their signed entry boundary (the entry, after `paciasp`, and the
  epilogue's return instructions, signed and unsigned CIE rows, by `Frame.boundaryRows`); with
  `x30` the unsigned continuation at a signed row, signed with another modifier, or signed at an
  unsigned row, it fails;
* `leafProg`, a frameless leaf whose first instruction is a dispatch `br`: its row is the
  body's, so its address is `Frame.bodyCode` and `BodyInv` there keeps the `br`'s target
  obligation.
-/

namespace A64CallAlignedTests

open Kraken.AArch64 AArch64Asm AArch64Asm.Link VerifiedAsm

/-- A link model with every name's GOT slot at `slot` and no binding (so a nullable name's
address is 0: the skipped call). -/
def model (slot : Int64) : LinkModel where
  pre _ := true
  localDef _ := none
  sel _ := none
  got _ := some slot
  plt _ := none

/-- A link model with every name's GOT slot at `slot`, bound (preemptibly) to a definition at
`a`: the taken call. -/
def boundModel (slot a : Int64) : LinkModel where
  pre _ := true
  localDef _ := none
  sel _ := some { addr := a }
  got _ := some slot
  plt _ := none

/-- `boundModel` binds the nullable `f` to `a`. -/
theorem boundModel_f (slot a : Int64) :
    (boundModel slot a).addrValue (fun _ => true) "f" = some a := rfl

/-- `model` leaves `f` unbound: as a nullable name, its address is 0. -/
theorem model_f (slot : Int64) : (model slot).addrValue (fun _ => true) "f" = some 0 := rfl

/-! ## The GOT call -/

/-- The GOT call alone in its unit. -/
abbrev gotUnit : Code := callUnit [] .pic true "f" ".Lskip" 0 []

/-- The AArch64 layout of `gotUnit`, at `0x1000`. -/
@[instance_reducible]
def gotLayout : Kraken.WellFormedLayout gotUnit where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] gotLayout

theorem gotUnit_a64 : A64Layout gotUnit :=
  ⟨fun _ _ _ => rfl, fun j ins hj => by
    rcases j with _ | _ | _ | _ | _ | j <;> first | rfl | simp [gotUnit, linkedCall, CodeModel.call,
      CodeModel.callAccess, Emit.callSeq, Emit.gotLoad, Emit.cbz, Emit.blr] at hj⟩

/-- **A taken GOT call**, under `boundModel`, which binds `f` to `a` (`boundModel_f`): from a
state whose GOT slot holds a nonzero 4-aligned `a`, every guarded aligned run that never steps
from a `Halt` state (the return to `0x1010` with `sp` at `B`, or a `Stop` at none of the call's
addresses) keeps the slot's contents at every state and reaches the callee's entry `a` with
`x30 = 0x1010`, `x16 = a` and the flags unchanged. The entry need not be a `Halt` state; the
callee's run to its return is a separate phase. -/
theorem gotCall_taken [PACFunction] (slot a : Int64) (ha0 : a ≠ 0) (ha4 : a.toBitVec.toNat % 4 = 0)
    (Rest : DataMem → Prop) (B : BitVec 64) (Stop : MachineState → Prop)
    (hStop : ∀ st, Stop st → st.pc ∉ Frame.callAddrs .pic true 0x1000) (s : MachineData)
    (h_mem : s.dmem =⋆ LinkModel.GotFilled slot a ⋆ Rest) (ha : SpAligned s) :
    Always (fun u => (LinkModel.GotFilled slot a ⋆ Rest) u.data.dmem)
      (gstepUntil (alignedMachine (boundModel slot a).resolver) SpAligned gotUnit.toExecutable
        (fun st => Frame.Returned 0x1010 B st ∨ Stop st))
      (fun st => st.pc = a ∧ st.data.regs.X30 = 0x1010 ∧ st.data.regs.X16 = a.toUInt64 ∧
        st.data.status = s.status)
      ⟨s, 0x1000⟩ := by
  have h := callSeq_always (boundModel slot a) .pic true "f" ".Lskip" 0 [] [] a slot Rest
    (fun u => (LinkModel.GotFilled slot a ⋆ Rest) u.data.dmem)
    (fun st => Frame.Returned 0x1010 B st ∨ Stop st) (fun _ => True) s gotUnit_a64
    (fun _ => ha4) (fun _ => rfl) (Frame.halt_not_mem_callAddrs hStop B) (fun h => nomatch h)
    (fun h => nomatch h) h_mem (fun _ hu => hu.keeps.1.dmem ▸ h_mem) (fun h => absurd h.2 ha0)
    (fun _ _ hc _ => hc.2.2.2.dmem ▸ h_mem) ha
  refine eventually_weaken _ _ _ _ ?_ h
  rintro st ⟨hI, -, hst⟩
  rw [ite_eq_right fun h => ha0 h.2] at hst
  obtain ⟨⟨hpc, -, hx30, -⟩, hreach⟩ := hst
  obtain ⟨hx16, -, hfl⟩ := hreach rfl
  exact ⟨hI, hpc, hx30, hx16, hfl⟩

/-- **The `ldr`'s state holds the slot's page**: `callSeq_always`'s invariant may pin `x16` at
the `ldr` (`0x1004`) to the page of the slot, `Frame.gotPage slot`, which the `adrp` put there.
`Frame.CallSeqState` lists that state exactly, so the premise at the call's own states is
provable; with any value of `x16` allowed there it would not be. -/
theorem gotCall_ldr_page [PACFunction] (slot a : Int64) (ha0 : a ≠ 0)
    (ha4 : a.toBitVec.toNat % 4 = 0)
    (hane : a ≠ 0x1004) (Rest : DataMem → Prop) (B : BitVec 64) (s : MachineData)
    (h_mem : s.dmem =⋆ LinkModel.GotFilled slot a ⋆ Rest) (ha : SpAligned s) :
    Always (fun u => u.pc = 0x1004 → u.data.regs.X16.toBitVec = Frame.gotPage slot)
      (gstepUntil (alignedMachine (boundModel slot a).resolver) SpAligned gotUnit.toExecutable
        (fun st => Frame.Returned 0x1010 B st))
      (fun st => st.pc = a)
      ⟨s, 0x1000⟩ := by
  have hStop : ∀ st : MachineState, False → st.pc ∉ Frame.callAddrs .pic true 0x1000 :=
    fun _ h => h.elim
  have h := callSeq_always (boundModel slot a) .pic true "f" ".Lskip" 0 [] [] a slot Rest
    (fun u => u.pc = 0x1004 → u.data.regs.X16.toBitVec = Frame.gotPage slot)
    (fun st => Frame.Returned 0x1010 B st) (fun _ => True) s gotUnit_a64
    (fun _ => ha4) (fun _ => rfl)
    (fun st hr => Frame.halt_not_mem_callAddrs (Stop := fun _ => False) hStop B st (.inl hr)) (fun h => nomatch h)
    (fun h => nomatch h) h_mem
    (fun u hu hpc => by
      rcases hu with rfl | rfl | rfl | ⟨-, rfl⟩
      · exact absurd (show (0x1000 : Int64) = 0x1004 from hpc) (by decide)
      · show (s.regs.setXReg .X16 (Frame.gotPage slot)).X16.toBitVec = _
        rw [show (s.regs.setXReg .X16 (Frame.gotPage slot)).X16 =
          (s.regs.setXReg .X16 (Frame.gotPage slot)).getXReg .X16 from rfl, getXReg_setXReg_self]
      · exact absurd (show (0x1000 + 8 : Int64) = 0x1004 from hpc) (by decide)
      · exact absurd (show (0x1000 + 12 : Int64) = 0x1004 from hpc) (by decide))
    (fun h => absurd h.2 ha0) (fun _ _ hc _ hpc => absurd (hc.1.symm.trans hpc) hane) ha
  refine eventually_weaken _ _ _ _ ?_ h
  rintro st ⟨hI, -, hst⟩
  rw [ite_eq_right fun h => ha0 h.2] at hst
  exact ⟨hI, hst.1.1⟩

/-- **The taken GOT call through `call_correct_aligned`**, whose binding premise is
discharged by `boundModel_f`: the run reaches `a` (`Called`). -/
theorem gotCall_taken_correct [PACFunction] (slot a : Int64) (ha0 : a ≠ 0)
    (ha4 : a.toBitVec.toNat % 4 = 0)
    (Rest : DataMem → Prop) (s : MachineData)
    (h_mem : s.dmem =⋆ LinkModel.GotFilled slot a ⋆ Rest) (ha : SpAligned s) :
    Eventually (alignedStep (boundModel slot a).resolver gotUnit.toExecutable)
      (fun st => st.pc = a ∧ st.data.regs.X30 = 0x1010)
      ⟨s, 0x1000⟩ := by
  have h := call_correct_aligned (boundModel slot a) .pic true "f" ".Lskip" 0 [] []
    (fun _ => true) a (fun _ _ _ => none) slot Rest s gotUnit_a64 rfl (boundModel_f slot a)
    (fun _ => ha4) (fun h => nomatch h) (fun _ => rfl) (fun h => nomatch h) h_mem ha
  exact eventually_weaken _ _ _ _ (fun st hst => by
    rw [ite_eq_right fun h => ha0 h.2] at hst
    exact ⟨hst.2.1, hst.2.2.2.1⟩) h

/-- **A skipped GOT call**: with 0 in the slot (an absent weak name), the run reaches the
continuation `0x1010` with only `x16` changed, to 0. -/
theorem gotCall_skipped [PACFunction] (slot : Int64) (Rest : DataMem → Prop) (s : MachineData)
    (h_mem : s.dmem =⋆ LinkModel.GotFilled slot 0 ⋆ Rest) (ha : SpAligned s) :
    Eventually (alignedStep (model slot).resolver gotUnit.toExecutable)
      (fun st => st.pc = 0x1010 ∧ st.data = { s with regs := s.regs.setXReg .X16 0 })
      ⟨s, 0x1000⟩ := by
  have h := call_correct_aligned (model slot) .pic true "f" ".Lskip" 0 [] [] (fun _ => true) 0
    (fun _ _ _ => none) slot Rest s gotUnit_a64 rfl (model_f slot) (fun h => absurd ⟨rfl, rfl⟩ h)
    (fun h => nomatch h) (fun _ => rfl) (fun h => nomatch h) h_mem ha
  exact eventually_weaken _ _ _ _ (fun st hst => by
    rw [ite_eq_left ⟨rfl, rfl⟩] at hst
    exact hst.2) h

/-! ## The direct call -/

/-- A direct call as linked: the `bl` by 8, a `movz`, then `f:` and another `movz`. -/
abbrev blUnit : Code :=
  callUnit [] .pic false "f" ".Lskip" 8
    [.instr ⟨.W64, .MOVZ (.low (.reg .X0) .W64) (.int64 1) .LSL0⟩, .label "f",
     .instr ⟨.W64, .MOVZ (.low (.reg .X0) .W64) (.int64 2) .LSL0⟩]

@[instance_reducible]
def blLayout : Kraken.WellFormedLayout blUnit where
  start := 0x2000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] blLayout

theorem blUnit_a64 : A64Layout blUnit :=
  ⟨fun _ _ _ => rfl, fun j ins hj => by
    rcases j with _ | _ | _ | _ | j <;> first | rfl | simp [blUnit, linkedCall,
      CodeModel.callAccess, Seq.blRel] at hj⟩

/-- A link model binding every name, directly, to the unit's definition at `addr`. -/
def directModel (addr : Int64) : LinkModel where
  pre _ := false
  localDef _ := some { addr := addr }
  sel _ := some { addr := addr }
  got _ := none
  plt _ := none

/-- `f` is laid out at `0x2008`. -/
theorem blUnit_f : blUnit.toExecutable.labels.label? "f" = some 0x2008 :=
  Kraken.label?_eq_some_addrOf (p := blUnit) (lbl := "f") (k := 2) rfl

/-- `directModel` binds `f` where the unit lays it out, and `f` is not nullable. -/
theorem blModel_f : (directModel 0x2008).addrValue (fun _ => false) "f" = some 0x2008 := rfl

/-- **A direct call**: the `bl` at `0x2000`, resolved to `0x2008`, the address of `f` and its
binding under `directModel` (with no veneer), reaches it with `x30 = 0x2004`, by an aligned
run. The call site's resolution is the premise `Call26At`, here for the site target `T` that
is `0x2008`. -/
theorem blCall_aligned [PACFunction] (s : MachineData) (ha : SpAligned s) :
    Eventually (alignedStep (directModel 0x2008).resolver blUnit.toExecutable)
      (fun st => st.pc = 0x2008 ∧ st.data.regs.X30 = 0x2004)
      ⟨s, 0x2000⟩ := by
  have hsite : (directModel 0x2008).Call26At (fun _ => false) (fun _ _ _ => some 0x2008)
      0x2000 "f" 8 := by
    refine ⟨0x2008, ?_, by decide, by decide⟩
    simp [LinkModel.relocSym, Encode.RelocKind.veneered, Encode.RelocKind.targetClass]
  have h := call_correct_aligned (directModel 0x2008) .pic false "f" ".Lskip" 8 [] _
    (fun _ => false) 0x2008 (fun _ _ _ => some 0x2008) 0 (fun _ => True) s blUnit_a64 rfl
    blModel_f (fun _ => by decide) (fun _ => hsite) (fun h => nomatch h)
    (fun _ => AlignedVeneer.refl _ _ _ _) trivial ha
  exact eventually_weaken _ _ _ _ (fun st hst => by
    rw [ite_eq_right fun h => nomatch h.1] at hst
    exact ⟨hst.2.1, hst.2.2.2.1⟩) h

/-! ## A direct call through a stepping veneer -/

/-- A direct call through a veneer: the `bl` at `0x3000` by 8 to the veneer `b .+8` at
`0x3008`, which branches to `f` at `0x3010`. -/
abbrev vnUnit : Code :=
  callUnit [] .pic false "f" ".Lskip" 8
    [.instr ⟨.W64, .MOVZ (.low (.reg .X0) .W64) (.int64 1) .LSL0⟩,
     .instr ⟨.W64, .B (.int64 8)⟩,
     .instr ⟨.W64, .MOVZ (.low (.reg .X0) .W64) (.int64 2) .LSL0⟩, .label "f",
     .instr ⟨.W64, .MOVZ (.low (.reg .X0) .W64) (.int64 3) .LSL0⟩]

@[instance_reducible]
def vnLayout : Kraken.WellFormedLayout vnUnit where
  start := 0x3000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] vnLayout

theorem vnUnit_a64 : A64Layout vnUnit :=
  ⟨fun _ _ _ => rfl, fun j ins hj => by
    rcases j with _ | _ | _ | _ | _ | _ | j <;> first | rfl | simp [vnUnit, linkedCall,
      CodeModel.callAccess, Seq.blRel] at hj⟩

/-- The veneer premise's state predicate: the return address the `bl` wrote, and the memory
invariant. -/
def vnPv (I : MachineData → Prop) (s : MachineData) : Prop := s.regs.X30 = 0x3004 ∧ I s

/-- **The veneer**: one step, the `b` at `0x3008`, from a state that is not a return to `0x3004`
and keeps `I`, to `f`. -/
theorem vn_veneer [PACFunction] (I : MachineData → Prop) (B : BitVec 64) :
    AlignedVeneerAvoiding (directModel 0x3010).resolver vnUnit.toExecutable
      0x3008 0x3010 (fun st => (Frame.Returned 0x3004 B st ∨ False) ∨ ¬I st.data) (vnPv I) := by
  intro s hP hs
  have hk : vnUnit[2]? = some (.instr ⟨.W64, .B (.int64 8)⟩) := rfl
  refine .step _ _ ⟨?_, show (0x3008 : Int64) ≠ 0x3010 by decide, hs, ?_⟩ fun st h => .done st h
  · rintro ((⟨hpc, -⟩ | h) | h)
    · exact (show ¬((0x3008 : Int64) = 0x3004) by decide) hpc
    · exact h
    · exact h hP.2
  · rw [show (0x3008 : Int64) = vnUnit.toExecutable.addrOf 2 from rfl,
      Step.step1_at _ hk, Interp.b]
    exact ⟨rfl, Keeps.refl _ _, hs⟩

/-- **A guarded direct call through the veneer**: with `CallRule`'s `Halt` (the return to
`0x3004` at `sp = B`, no `Stop`) and a memory invariant `I`, every guarded aligned run from the
`bl` keeps `I`, steps through the veneer and reaches `f` at `0x3010` with `x30 = 0x3004`. The
veneer premise is asked of the state the `bl` leaves (`vnPv` checks its `x30`). -/
theorem vnCall_guarded [PACFunction] (I : MachineData → Prop) (B : BitVec 64) (s : MachineData)
    (hI : ∀ u : MachineData, u.dmem = s.dmem → I u) (ha : SpAligned s) :
    Always (fun u => I u.data)
      (gstepUntil (alignedMachine (directModel 0x3010).resolver) SpAligned vnUnit.toExecutable
        (fun st => Frame.Returned 0x3004 B st ∨ False))
      (fun st => st.pc = 0x3010 ∧ st.data.regs.X30 = 0x3004)
      ⟨s, 0x3000⟩ := by
  have h := callSeq_always (directModel 0x3010) .pic false "f" ".Lskip" 8 [] _ 0x3010 0
    (fun _ => True) (fun u => I u.data) (fun st => Frame.Returned 0x3004 B st ∨ False) (vnPv I) s
    vnUnit_a64 (fun _ => by decide) (fun h => nomatch h)
    (Frame.halt_not_mem_callAddrs (cm := .pic) (nullable := false) (P := 0x3000)
      (Stop := fun _ => False) (fun _ h => h.elim) B) (fun _ => vn_veneer I B)
    (fun _ => ⟨rfl, hI _ rfl⟩) trivial (fun _ hu => hI _ hu.keeps.1.dmem)
    (fun h => nomatch h.1) (fun _ _ hc _ => hI _ hc.2.2.2.dmem) ha
  refine eventually_weaken _ _ _ _ ?_ h
  rintro st ⟨hIst, -, hst⟩
  rw [ite_eq_right fun h => nomatch h.1] at hst
  exact ⟨hIst, hst.1.1, hst.1.2.2.1⟩

/-! ## A recursive function at its caller's `sp`: only at CIE-row code, unwinding to the call -/

/-- A frame with a record, a frame pointer and a saved `x19`, so each epilogue reloads `x19`
before it pops the record (the pop's unwind row still reads `x29`). -/
def recCfg : Frame.CheckedFrameConfig :=
  ⟨{ framePointer := true, saved := [.x19] }, by decide⟩

/-- A terminating recursive function that takes both epilogues: with `x0 = 0` it branches to
`.Lrec_done` and leaves through the final epilogue; otherwise it decrements `x0`, calls
itself, and leaves through the early epilogue. From `x0 = 2`, both are taken by recursive
activations: the innermost (`x0 = 0`) leaves through the final epilogue, the middle one
(`x0 = 1`) through the early one, each with its `ret` run at its caller's `B`. -/
def recParts : List Frame.FnPart :=
  [.code { prog := [.instr ⟨.W64, .CBZ (.low (.reg .X0) .W64) (.label ".Lrec_done")⟩,
      .instr ⟨.W64, .SUB_e (.low (.reg .X0) .W64) (.low (.reg .X0) .W64)
        (.imm { imm := .int64 1, shift := .S0 })⟩] ++
      CodeModel.call .nonPic false "ex_rec" ".Lrec_skip" },
   .earlyReturn,
   .code { prog := [.label ".Lrec_done"] }]

-- `Frame.function` accepts it: the call is to the function's own name, the branch to a label
-- of the body.
#guard (Frame.function recCfg.cfg "ex_rec" recParts).isOk

/-- The function, its label then its code (`fnProg`: the prologue, the body (`cbz`, `sub`, `bl`,
the early epilogue, the label), the final epilogue), linked alone at `0x4000`. -/
abbrev recUnit : Code := .label "ex_rec" :: Frame.fnProg recCfg "ex_rec" recParts

@[instance_reducible]
def recLayout : Kraken.WellFormedLayout recUnit where
  start := 0x4000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] recLayout

abbrev recX : Executable := recUnit.toExecutable

/-- The function's unwind rows, read from its emitted CFI: the body row at the body's
instructions and each epilogue's first, the CIE row at the entry and at both `ret`s (indices
in `fnProg`), and the other rows (after the record's push, after `x19`'s reload) at none. -/
example : Frame.bodyIdx recCfg recParts = [3, 4, 5, 6, 10] ∧
    Frame.cieIdx recCfg recParts = [0, 8, 12] := by decide +kernel

/-- `FunctionContract`'s classes of the function's code, as linked here from index 1 (after the
label), and its own states for a call from `s` to `ret`. -/
abbrev recFn : Int64 → Prop := Frame.fnCode recCfg recParts recUnit 1
abbrev recCie : Int64 → Prop := Frame.cieCode recCfg recParts recUnit 1
abbrev recSg : Int64 → Bool := Frame.signedCode recCfg recParts recUnit 1
abbrev recOwn [PACFunction] (s : MachineData) (ret : Int64) : MachineState → Prop :=
  Frame.OwnState recFn recCie recSg s ret

-- The production predicates are decidable (`AArch64Asm.Frame`'s instances only unfold the
-- definitions, deciding `atIdx` by `mem_idxAddrs`), so `decide` on them is their Boolean
-- reflection, correct by construction: the checks below evaluate `Frame.StaysOut` with `recOwn`
-- itself.
instance (st : MachineState) : Decidable (Frame.CallAt recX st) :=
  inferInstanceAs (Decidable (∃ c ∈ _, _))

/-- The frame's size `N` and the frame pointer's offset below the CFA: the body's `sp` is
`E − 32`, and `x29 = E − 32` too. -/
example : (Frame.geometry recCfg.cfg).N = 32 ∧ (Frame.geometry recCfg.cfg).fpToCfa = some 32 ∧
    (Frame.geometry recCfg.cfg).bodySp 0x8000#64 = 0x8000#64 - 32 := by decide

/-- The outer caller's return address, `x29` and `x19`, and the entry `sp`. -/
def recRa : Int64 := 0x9000
def recE : UInt64 := 0x8000

/-- The outer activation's entry: `x0` as given, 1 KiB of stack below `E`. -/
def recInit (x0 : UInt64) : MachineState :=
  ⟨{ regs := { X0 := x0, X19 := 0x1919, X29 := 0x7f00, X30 := recRa.toUInt64, SP := recE },
     dmem := (List.replicate 0x400 (0 : UInt8)).At (recE - 0x400).toBitVec },
   recX.addrOf 0⟩

section Run

-- The unlinked run, on a processor without FEAT_PAuth: no symbol resolves and no PAC is computed.
attribute [local instance] PACFunction.unimplemented SymbolResolver.empty

/-- The run from `recInit x0` in Kraken's executable semantics, to the outer return. -/
def recTrace (x0 : UInt64) : Except String (Array MachineState) := do
  let mut st := recInit x0
  let mut acc := #[st]
  for _ in [0:500] do
    if st.pc == recRa then return acc
    st ← (recX.step st .done).run 0
    acc := acc.push st
  throw "out of fuel"

/-- **`StaysOut` along a trace, and the return**: for every call in `tr` (a state at which
`Frame.CallAt` holds), from the call site `s` with `sp = B` and continuation `ret`, every state
of the call up to its first return (`Frame.Returned ret B`) satisfies
`Frame.StaysOut (recOwn s ret) ret B`, and that return satisfies `Frame.ReturnsFrom cfg e B`, for
the callee's entry `e` (the state the call's step reaches): `EntersValidCallee`'s own
postcondition, aligned with `x19`–`x29` as at the entry. All decided. Returns each call's
site index, its return's index, and the addresses at which a state of the call was at the
function's code with `sp = B`, so exempt (a CIE-row address, `NestedAt`). -/
def stayOutCheck [PACFunction] (X : Executable) [∀ st, Decidable (Frame.CallAt X st)]
    (cfg : Frame.FrameConfig) (InFn : Int64 → Prop) [DecidablePred InFn]
    (own : MachineData → Int64 → MachineState → Prop) [∀ s ret, DecidablePred (own s ret)]
    (tr : Array MachineState) : Except String (List (Nat × Nat × List Int64)) := do
  let mut out := []
  for h : i in [0:tr.size] do
    let site := tr[i]
    unless decide (Frame.CallAt X site) do continue
    let some entry := tr[i + 1]? | throw s!"the call at {i} does not step"
    let B := site.data.regs.SP.toBitVec
    let ret := site.pc + 4
    let mut exempt := []
    let mut returned := none
    for h : k in [i + 1:tr.size] do
      let u := tr[k]
      if decide (Frame.Returned ret B u) then
        unless decide (Frame.ReturnsFrom cfg entry B u) do
          throw s!"the call at {i} returns at {k} without EntersValidCallee's postcondition"
        returned := some k
        break
      unless decide (Frame.StaysOut (own site.data ret) ret B u) do
        throw s!"state {k} of the call at {i} is the caller's own"
      if u.data.regs.SP.toBitVec == B && decide (InFn u.pc) then exempt := exempt ++ [u.pc]
    let some r := returned | throw s!"the call at {i} does not return"
    out := out ++ [(i, r, exempt)]
  return out

/-- `stayOutCheck` for the unsigned function. -/
def stayOutProblems (tr : Array MachineState) : Except String (List (Nat × Nat × List Int64)) :=
  stayOutCheck recX recCfg.cfg recFn recOwn tr

-- **The guarded run from `x0 = 2`**: aligned at every state (so every call is at an aligned
-- state, as `gstepUntil (alignedMachine R) SpAligned` needs), back at the outer return with `sp`,
-- `x29` and `x19` restored; each of its two calls stays out of its caller's own states. The
-- first's recursive activation (`x0 = 1`) is at its caller's `sp` in its caller's code only at
-- its entry and at the early epilogue's `ret`; the second's (`x0 = 0`) at its entry and at the
-- final epilogue's `ret` (indices 0, 8 and 12 of `fnProg`, 1, 9 and 13 of the unit).
#guard match recTrace 2 with
  | .ok tr =>
    tr.all (fun st => st.data.regs.SP % 16 == 0) &&
      (tr.back?.map fun st => st.pc == recRa && st.data.regs.SP == recE &&
        st.data.regs.X29 == 0x7f00 && st.data.regs.X19 == 0x1919) == some true &&
      (stayOutProblems tr |>.toOption) == some [(5, 22, [recX.addrOf 1, recX.addrOf 9]),
        (11, 19, [recX.addrOf 1, recX.addrOf 13])]
  | .error _ => false

/-- The trace with the state at index `k` changed by `f`. -/
def recTraceWith (k : Nat) (f : MachineData → MachineData) : Except String (Array MachineState) :=
  (recTrace 2).map fun tr => tr.modify k fun st => { st with data := f st.data }

/-- The index in the run of the first state at unit index `j` with `sp = E − 32`, the first
call's `B`: the middle activation's entry (`j = 1`) or its early `ret` (`j = 9`). -/
def atB0 (j : Nat) : Nat :=
  match recTrace 2 with
  | .ok tr => (tr.findIdx? fun (st : MachineState) =>
      st.pc == recX.addrOf j && st.data.regs.SP == recE - 32).getD 0
  | .error _ => 0

-- **The negatives**: a callee state at a CIE-row address that does not unwind there to the call
-- site is the caller's own, so `StaysOut` fails: `x30` clobbered at the entry, `x30` clobbered at
-- the early `ret`, `x29` clobbered at the early `ret`.
#guard atB0 1 == 6 && atB0 9 == 21
#guard match recTraceWith 6 fun d => { d with regs.X30 := 0x1234 } with
  | .ok tr => (stayOutProblems tr matches .error _)
  | .error _ => false
#guard match recTraceWith 21 fun d => { d with regs.X30 := 0x1234 } with
  | .ok tr => (stayOutProblems tr matches .error _)
  | .error _ => false
#guard match recTraceWith 21 fun d => { d with regs.X29 := 0 } with
  | .ok tr => (stayOutProblems tr matches .error _)
  | .error _ => false

-- **The return obligation**: at the first recursive continuation (state 19, the inner call's
-- return to the middle activation), `x19` changed breaks `Frame.ReturnsFrom` (its
-- `AAPCS64.SavedRegs` against the callee's entry), so the check fails there.
#guard match recTrace 2 with
  | .ok tr => match tr[11]?, tr[19]? with
    | some site, some st => decide (Frame.Returned (site.pc + 4) site.data.regs.SP.toBitVec st)
    | _, _ => false
  | .error _ => false
#guard match recTraceWith 19 fun d => { d with regs.X19 := 0x5555 } with
  | .ok tr => (stayOutProblems tr matches .error _)
  | .error _ => false
-- And the state itself: unchanged it is `Frame.ReturnsFrom` the inner callee's entry (state 12),
-- with `x19` changed it is not.
#guard match recTrace 2, recTraceWith 19 fun d => { d with regs.X19 := 0x5555 } with
  | .ok tr, .ok bad => match tr[12]?, tr[11]?, tr[19]?, bad[19]? with
    | some e, some site, some u, some u' =>
      decide (Frame.ReturnsFrom recCfg.cfg e site.data.regs.SP.toBitVec u) &&
        !decide (Frame.ReturnsFrom recCfg.cfg e site.data.regs.SP.toBitVec u')
    | _, _, _, _ => false
  | _, _ => false

/-- The PAuth state with key A `k`, enabled, top-byte-ignore and the bottom PAC bit 48 in both
address ranges. -/
def pauthKey (k : BitVec 128) : PAuth :=
  let r : PAuthRange := { tbi := true, bottomPACBit := 48 }
  { level := .FPAC, constPACField := false, keyA := k, keyB := 0, enableA := true,
    enableB := true, lower := r, upper := r }

-- **The keys at each callee return**: for a caller that signs its return address (`pacRet`),
-- `Frame.ReturnsFrom` also asks the PAuth state at the return to be the callee entry's
-- (`Frame.KeysKept`), so the return to the middle activation (state 19) with only key A changed
-- is not one; for the unsigned caller the same state is (the conjunct is vacuous). The run's
-- states carry key A 1 here, the changed state key A 2.
#guard match recTrace 2 with
  | .ok tr => match tr[12]?, tr[11]?, tr[19]? with
    | some e, some site, some u =>
      let signed := { recCfg.cfg with pacRet := some .adjacent }
      let B := site.data.regs.SP.toBitVec
      let e' := { e with data.pauth := some (pauthKey 1) }
      let u₁ := { u with data.pauth := some (pauthKey 1) }
      let u₂ := { u with data.pauth := some (pauthKey 2) }
      decide (Frame.ReturnsFrom signed e' B u₁) && !decide (Frame.ReturnsFrom signed e' B u₂) &&
        decide (Frame.ReturnsFrom recCfg.cfg e' B u₂)
    | _, _, _ => false
  | .error _ => false

-- **`NestedAt` checks `x19`–`x28` too**: at the middle activation's early `ret` (state 21, a
-- CIE-row address at the first call's `B`), `x19` changed with `x30` and `x29` intact makes the
-- state the caller's own, so `StaysOut` rejects it, there and in the trace check.
#guard match recTrace 2, recTraceWith 21 fun d => { d with regs.X19 := 0x5555 } with
  | .ok tr, .ok bad => match tr[5]?, bad[21]? with
    | some site, some u =>
      let ret := site.pc + 4
      let B := site.data.regs.SP.toBitVec
      u.data.regs.X30 == (tr[21]?.map (·.data.regs.X30)).getD 0 &&
        u.data.regs.X29 == (tr[21]?.map (·.data.regs.X29)).getD 0 &&
        !decide (Frame.StaysOut (recOwn site.data ret) ret B u) &&
        (stayOutProblems bad matches .error _)
    | _, _ => false
  | _, _ => false

end Run

/-! ## The signed recursive function: its signed entry boundary (step 21.8b) -/

/-- `recCfg` with return-address signing: `autiasp; ret` (`recSCfg`) and `retaa` (`recRCfg`). -/
def recSCfg : Frame.CheckedFrameConfig :=
  ⟨{ framePointer := true, saved := [.x19], pacRet := some .adjacent }, by decide⟩
def recRCfg : Frame.CheckedFrameConfig :=
  ⟨{ framePointer := true, saved := [.x19], pacRet := some .combined }, by decide⟩

#guard (Frame.function recSCfg.cfg "ex_rec" recParts).isOk
#guard (Frame.function recRCfg.cfg "ex_rec" recParts).isOk

abbrev recSUnit : Code := .label "ex_rec" :: Frame.fnProg recSCfg "ex_rec" recParts
abbrev recRUnit : Code := .label "ex_rec" :: Frame.fnProg recRCfg "ex_rec" recParts

@[instance_reducible]
def recSLayout : Kraken.WellFormedLayout recSUnit where
  start := 0x4000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

@[instance_reducible]
def recRLayout : Kraken.WellFormedLayout recRUnit where
  start := 0x4000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] recSLayout recRLayout

abbrev recSX : Executable := recSUnit.toExecutable
abbrev recRX : Executable := recRUnit.toExecutable

/-- The signed function's unwind rows (indices in `fnProg`): `paciasp` at 0, then the
prologue's push, `x29`'s set and `x19`'s store at 1 to 3, the body at 4 to 8, the early
epilogue at 9 to 12 (its `x19` reload, its record's pop, `autiasp` or `retaa`, and with
`autiasp` the `ret`), the label, the final epilogue. CIE rows (`cieIdx`) at the entry, after
`paciasp` and at each epilogue's return instructions; signed (`signedIdx`) from after `paciasp`
to each `autiasp` or `retaa`, and back after the early epilogue (`.cfi_restore_state`). -/
example : Frame.cieIdx recSCfg recParts = [0, 1, 9, 10, 14, 15] ∧
    Frame.signedIdx recSCfg recParts = [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14] ∧
    Frame.cieIdx recRCfg recParts = [0, 1, 9, 13] ∧
    Frame.signedIdx recRCfg recParts = [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13] := by
  decide +kernel

/-- **The boundary rows are as `FnStates.boundary` needs**, for both return forms, and for the
unsigned function. -/
example : Frame.boundaryRows recSCfg recParts = true ∧ Frame.boundaryRows recRCfg recParts = true ∧
    Frame.boundaryRows recCfg recParts = true := by
  decide +kernel

abbrev recSOwn [PACFunction] (s : MachineData) (ret : Int64) : MachineState → Prop :=
  Frame.OwnState (Frame.fnCode recSCfg recParts recSUnit 1)
    (Frame.cieCode recSCfg recParts recSUnit 1) (Frame.signedCode recSCfg recParts recSUnit 1) s
    ret
abbrev recROwn [PACFunction] (s : MachineData) (ret : Int64) : MachineState → Prop :=
  Frame.OwnState (Frame.fnCode recRCfg recParts recRUnit 1)
    (Frame.cieCode recRCfg recParts recRUnit 1) (Frame.signedCode recRCfg recParts recRUnit 1) s
    ret

instance (st : MachineState) : Decidable (Frame.CallAt recSX st) :=
  inferInstanceAs (Decidable (∃ c ∈ _, _))
instance (st : MachineState) : Decidable (Frame.CallAt recRX st) :=
  inferInstanceAs (Decidable (∃ c ∈ _, _))

/-- The PAC algorithm of the signed runs: a hash of its arguments, so that a signature depends
on the pointer, the modifier and the key, as with QARMA. -/
@[instance_reducible]
def hashPac : PACFunction :=
  ⟨fun d m k => BitVec.ofNat 64 (hash (d.toNat, m.toNat, k.toNat)).toNat⟩

section RunS

attribute [local instance] hashPac SymbolResolver.empty

/-- A run in `X` from `st`, to the outer return. -/
def runFrom (X : Executable) (st : MachineState) : Except String (Array MachineState) := do
  let mut st := st
  let mut acc := #[st]
  for _ in [0:500] do
    if st.pc == recRa then return acc
    st ← (X.step st .done).run 0
    acc := acc.push st
  throw "out of fuel"

/-- The signed functions' runs from `x0`, in the PAuth state `pa`: without FEAT_PAuth (`none`:
`paciasp` and `autiasp` are `nop`s) or with key A 1 enabled (`pauthKey 1`). `retaa` needs
FEAT_PAuth (`PacReady`), not an enabled key: with key A disabled it branches without
authenticating. `recRTrace` chooses an enabled key for the fixture. -/
def recSTrace (pa : Option PAuth) (x0 : UInt64) : Except String (Array MachineState) :=
  runFrom recSX ⟨{ (recInit x0).data with pauth := pa }, recSX.addrOf 0⟩
def recRTrace (x0 : UInt64) : Except String (Array MachineState) :=
  runFrom recRX ⟨{ (recInit x0).data with pauth := some (pauthKey 1) }, recRX.addrOf 0⟩

def stayOutS (tr : Array MachineState) : Except String (List (Nat × Nat × List Int64)) :=
  stayOutCheck recSX recSCfg.cfg (Frame.fnCode recSCfg recParts recSUnit 1) recSOwn tr
def stayOutR (tr : Array MachineState) : Except String (List (Nat × Nat × List Int64)) :=
  stayOutCheck recRX recRCfg.cfg (Frame.fnCode recRCfg recParts recRUnit 1) recROwn tr

/-- The index in `tr` of the first state at `pc` with `sp = B`. -/
def atPc (tr : Array MachineState) (pc : Int64) (B : UInt64) : Nat :=
  (tr.findIdx? fun st => st.pc == pc && st.data.regs.SP == B).getD 0

/-- A signed run with the state at index `k` changed by `f`. -/
def withState (tr : Except String (Array MachineState)) (k : Nat) (f : MachineData → MachineData) :
    Except String (Array MachineState) :=
  tr.map fun tr => tr.modify k fun st => { st with data := f st.data }

-- **Signed nested activations are admitted** (step 21.8b): from `x0 = 2`, the signed function
-- (`autiasp; ret`, without FEAT_PAuth and with key A 1; `retaa`, with key A 1) runs to its outer
-- return with `sp`, `x29` and `x19` restored, and at each of its two calls `Frame.StaysOut` with
-- `Own := Frame.OwnState` holds along the whole trace, as for the unsigned function. Each
-- recursive activation is at its caller's `sp` in its caller's code only at its boundary: its
-- entry (`0x4000`, unsigned row, `x30` the continuation), after `paciasp` (`0x4004`, signed row,
-- `x30` the continuation signed with the caller's `sp`), and at the epilogue's return
-- instructions once `sp` is restored: `autiasp` (`0x4024` early, `0x4034` final, signed) and
-- `ret` (`0x4028`, `0x4038`, unsigned, `x30` the continuation again), or `retaa` (`0x4024`,
-- `0x4030`, signed). Each is a CIE-row address with the call site's registers under its row
-- (`Frame.NestedAt`). Before 21.8b the states after `paciasp` and before `autiasp` were the
-- caller's own, and this check failed.
#guard [recSTrace none 2, recSTrace (some (pauthKey 1)) 2].all fun r => match r with
  | .ok tr =>
    (tr.back?.map fun st => st.pc == recRa && st.data.regs.SP == recE &&
        st.data.regs.X29 == 0x7f00 && st.data.regs.X19 == 0x1919) == some true &&
      (stayOutS tr |>.toOption) == some [(6, 27, [0x4000, 0x4004, 0x4024, 0x4028]),
        (13, 23, [0x4000, 0x4004, 0x4034, 0x4038])]
  | .error _ => false
#guard match recRTrace 2 with
  | .ok tr =>
    (tr.back?.map fun st => st.pc == recRa && st.data.regs.SP == recE &&
        st.data.regs.X29 == 0x7f00 && st.data.regs.X19 == 0x1919) == some true &&
      (stayOutR tr |>.toOption) == some [(6, 25, [0x4000, 0x4004, 0x4024]),
        (13, 22, [0x4000, 0x4004, 0x4030])]
  | .error _ => false

-- With key A 1 the signature is not the continuation (no check relies on it in general: a PAC of
-- 0 leaves `x30` unchanged), so the boundary's two forms differ here: after `paciasp` (state 8,
-- the first call's activation, at its caller's `sp` `0x7FE0`) `x30` is the signed value, and at
-- the `ret` (state 26) the continuation `0x401C`.
#guard match recSTrace (some (pauthKey 1)) 2 with
  | .ok tr => match tr[6]?, tr[8]?, tr[25]?, tr[26]? with
    | some site, some u, some v, some w =>
      let ret := site.pc + 4
      let B := site.data.regs.SP.toBitVec
      ret == 0x401C && u.pc == 0x4004 && u.data.regs.SP.toBitVec == B &&
        u.data.regs.X30.toInt64 == Frame.Pac.lr (some (pauthKey 1)) .A ret B &&
        u.data.regs.X30.toInt64 != ret && v.pc == 0x4024 && v.data.regs.X30 == u.data.regs.X30 &&
        w.pc == 0x4028 && w.data.regs.X30.toInt64 == ret &&
        decide (Frame.StaysOut (recSOwn site.data ret) ret B u) &&
        decide (Frame.StaysOut (recSOwn site.data ret) ret B v)
    | _, _, _, _ => false
  | .error _ => false

/-- The signed run with key A 1, and its continuation signed with the first call's `sp`. -/
def recSKey : Except String (Array MachineState) := recSTrace (some (pauthKey 1)) 2
def signedRet (B : BitVec 64) : UInt64 :=
  (Frame.Pac.lr (some (pauthKey 1)) .A (0x401C : Int64) B).toUInt64

-- **The negatives: the boundary is row-sensitive.** At a signed row, `x30` the continuation
-- itself (unsigned) is the caller's own, so `StaysOut` fails: after `paciasp` (state 8) and at
-- `autiasp` (state 25); as it fails with `x30` signed with another modifier (`sp − 16`, not the
-- CFA). At an unsigned row, the signed value is the caller's own: at the entry (state 7) and at
-- the `ret` (state 26). With `retaa`, the continuation itself at the `retaa` fails too.
#guard atPc ((recSKey.toOption).getD #[]) 0x4004 0x7FE0 == 8 &&
  atPc ((recSKey.toOption).getD #[]) 0x4024 0x7FE0 == 25
#guard [withState recSKey 8 fun d => { d with regs.X30 := 0x401C },
    withState recSKey 25 fun d => { d with regs.X30 := 0x401C },
    withState recSKey 8 fun d => { d with regs.X30 := signedRet (0x7FE0#64 - 16) },
    withState recSKey 7 fun d => { d with regs.X30 := signedRet 0x7FE0#64 },
    withState recSKey 26 fun d => { d with regs.X30 := signedRet 0x7FE0#64 }].all
  fun r => match r with
    | .ok tr => (stayOutS tr matches .error _)
    | .error _ => false
#guard match recRTrace 2 with
  | .ok tr =>
    atPc tr 0x4024 0x7FE0 == 24 &&
      match withState (.ok tr) 24 fun d => { d with regs.X30 := 0x401C } with
      | .ok bad => (stayOutR bad matches .error _)
      | .error _ => false
  | .error _ => false
-- The unchanged states pass, so each negative is the change's: the signed value at the entry's
-- `sp` is what `paciasp` left there.
#guard match recSKey with
  | .ok tr => (tr[8]?.map (·.data.regs.X30)) == some (signedRet 0x7FE0#64)
  | .error _ => false

end RunS

/-! ## A frameless function's first instruction is its body-row code -/

/-- A leaf without a stack (an empty prologue), whose body starts with a dispatch `br`. -/
def leafCfg : Frame.CheckedFrameConfig := ⟨{ leaf := true }, by decide⟩

def leafParts : List Frame.FnPart :=
  [.dispatch { prog := [.instr ⟨.W64, .BR (.low (.reg .X9) .W64)⟩] } [".La"],
   .code { prog := [.label ".La"] }]

#guard (Frame.function leafCfg.cfg "leaf" leafParts).isOk

abbrev leafProg : Code := Frame.fnProg leafCfg "leaf" leafParts

@[instance_reducible]
def leafLayout : Kraken.WellFormedLayout leafProg where
  start := 0x5000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] leafLayout

/-- **The dispatch obligation at the entry**: the prologue is empty, the `br` is the body's
first instruction (`dispatchBrs`, index 0) and the function's first, and its row is the body's
(here the CIE's, with no stack), so its address is the function's body-row code (`bodyCode`),
and `BodyInv` there at the body's `sp` asks that the `br` land on `.La`. -/
example : (Frame.enter leafCfg).prog = [] ∧ Frame.dispatchBrs leafCfg leafParts = [(0, [".La"])] ∧
    0 ∈ Frame.bodyIdx leafCfg leafParts := by decide +kernel

example [PACFunction] (R : SymbolResolver) (ra : Int64) (t d : MachineData)
    (OwnF : MachineData → Int64 → MachineState → Prop)
    (VE : Int64 → Prop) (Targets : Int64 → Int64 → Prop)
    (h : Frame.BodyInv leafCfg.cfg ra t R leafProg.toExecutable
      (Frame.bodyCode leafCfg leafParts leafProg 0) OwnF VE Targets
      ⟨d, leafProg.toExecutable.addrOf 0⟩)
    (hsp : d.regs.SP.toBitVec = (Frame.geometry leafCfg.cfg).bodySp t.regs.SP.toBitVec)
    (hbr : Frame.BrAt leafProg.toExecutable ⟨d, leafProg.toExecutable.addrOf 0⟩) :
    alignedStep R leafProg.toExecutable ⟨d, leafProg.toExecutable.addrOf 0⟩
      fun t' => Targets (leafProg.toExecutable.addrOf 0) t'.pc :=
  (h ⟨0, by decide +kernel, rfl⟩ hsp).2.2 hbr

end A64CallAlignedTests
