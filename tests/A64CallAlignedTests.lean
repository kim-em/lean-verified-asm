/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Link.Aligned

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
  Kraken's executable semantics: aligned at every state, and at each call, every state of the
  callee at the caller's code with `sp = B` passes through (`Frame.PassesThrough`, tested with
  `inFnB`, `callAtB` and `brAtB`, each shown equal to its `Prop`), so `StaysOut` holds along the
  trace with `Own := Frame.OwnState`; with `x29` clobbered at the early `ret` it fails;
* `leafProg`, a frameless leaf whose first instruction is a dispatch `br`: its address is
  `Frame.fnCode`, so `BodyInv` there keeps the `br`'s target obligation.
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
  sel _ := some ⟨a⟩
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
theorem gotCall_taken (slot a : Int64) (ha0 : a ≠ 0) (ha4 : a.toBitVec.toNat % 4 = 0)
    (Rest : DataMem → Prop) (B : BitVec 64) (Stop : MachineState → Prop)
    (hStop : ∀ st, Stop st → st.pc ∉ Frame.callAddrs .pic true 0x1000) (s : MachineData)
    (h_mem : s.dmem =⋆ LinkModel.GotFilled slot a ⋆ Rest) (ha : SpAligned s) :
    Always (fun u => (LinkModel.GotFilled slot a ⋆ Rest) u.data.dmem)
      (gstepUntil alignedMachine SpAligned
        (Executable.withResolver gotUnit.toExecutable (boundModel slot a).resolver)
        (fun st => Frame.Returned 0x1010 B st ∨ Stop st))
      (fun st => st.pc = a ∧ st.data.regs.X30 = 0x1010 ∧ st.data.regs.X16 = a.toUInt64 ∧
        st.data.status = s.status)
      ⟨s, 0x1000⟩ := by
  have h := callSeq_always (boundModel slot a) .pic true "f" ".Lskip" 0 [] [] a slot Rest
    (fun u => (LinkModel.GotFilled slot a ⋆ Rest) u.data.dmem)
    (fun st => Frame.Returned 0x1010 B st ∨ Stop st) (fun _ => True) s gotUnit_a64
    (fun _ => ha4) (fun _ => rfl) (Frame.halt_not_mem_callAddrs hStop B) (fun h => nomatch h)
    (fun h => nomatch h) h_mem (fun _ hu => hu.keeps.1.2.2.2.2 ▸ h_mem) (fun h => absurd h.2 ha0)
    (fun _ _ hc _ => hc.2.2.2.2.2.2.2 ▸ h_mem) ha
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
theorem gotCall_ldr_page (slot a : Int64) (ha0 : a ≠ 0) (ha4 : a.toBitVec.toNat % 4 = 0)
    (hane : a ≠ 0x1004) (Rest : DataMem → Prop) (B : BitVec 64) (s : MachineData)
    (h_mem : s.dmem =⋆ LinkModel.GotFilled slot a ⋆ Rest) (ha : SpAligned s) :
    Always (fun u => u.pc = 0x1004 → u.data.regs.X16.toBitVec = Frame.gotPage slot)
      (gstepUntil alignedMachine SpAligned
        (Executable.withResolver gotUnit.toExecutable (boundModel slot a).resolver)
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
theorem gotCall_taken_correct (slot a : Int64) (ha0 : a ≠ 0) (ha4 : a.toBitVec.toNat % 4 = 0)
    (Rest : DataMem → Prop) (s : MachineData)
    (h_mem : s.dmem =⋆ LinkModel.GotFilled slot a ⋆ Rest) (ha : SpAligned s) :
    Eventually (alignedStep (Executable.withResolver gotUnit.toExecutable
        (boundModel slot a).resolver))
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
theorem gotCall_skipped (slot : Int64) (Rest : DataMem → Prop) (s : MachineData)
    (h_mem : s.dmem =⋆ LinkModel.GotFilled slot 0 ⋆ Rest) (ha : SpAligned s) :
    Eventually (alignedStep (Executable.withResolver gotUnit.toExecutable (model slot).resolver))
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
  localDef _ := some ⟨addr⟩
  sel _ := some ⟨addr⟩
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
theorem blCall_aligned (s : MachineData) (ha : SpAligned s) :
    Eventually (alignedStep (Executable.withResolver blUnit.toExecutable
        (directModel 0x2008).resolver))
      (fun st => st.pc = 0x2008 ∧ st.data.regs.X30 = 0x2004)
      ⟨s, 0x2000⟩ := by
  have hsite : (directModel 0x2008).Call26At (fun _ => false) (fun _ _ _ => some 0x2008)
      0x2000 "f" 8 := by
    refine ⟨0x2008, ?_, by decide, by decide⟩
    simp [LinkModel.relocSym, Encode.RelocKind.veneered, Encode.RelocKind.viaGot]
  have h := call_correct_aligned (directModel 0x2008) .pic false "f" ".Lskip" 8 [] _
    (fun _ => false) 0x2008 (fun _ _ _ => some 0x2008) 0 (fun _ => True) s blUnit_a64 rfl
    blModel_f (fun _ => by decide) (fun _ => hsite) (fun h => nomatch h)
    (fun _ => AlignedVeneer.refl _ _ _) trivial ha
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
theorem vn_veneer (I : MachineData → Prop) (B : BitVec 64) :
    AlignedVeneerAvoiding (Executable.withResolver vnUnit.toExecutable
        (directModel 0x3010).resolver)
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
theorem vnCall_guarded (I : MachineData → Prop) (B : BitVec 64) (s : MachineData)
    (hI : ∀ u : MachineData, u.dmem = s.dmem → I u) (ha : SpAligned s) :
    Always (fun u => I u.data)
      (gstepUntil alignedMachine SpAligned
        (Executable.withResolver vnUnit.toExecutable (directModel 0x3010).resolver)
        (fun st => Frame.Returned 0x3004 B st ∨ False))
      (fun st => st.pc = 0x3010 ∧ st.data.regs.X30 = 0x3004)
      ⟨s, 0x3000⟩ := by
  have h := callSeq_always (directModel 0x3010) .pic false "f" ".Lskip" 8 [] _ 0x3010 0
    (fun _ => True) (fun u => I u.data) (fun st => Frame.Returned 0x3004 B st ∨ False) (vnPv I) s
    vnUnit_a64 (fun _ => by decide) (fun h => nomatch h)
    (Frame.halt_not_mem_callAddrs (cm := .pic) (nullable := false) (P := 0x3000)
      (Stop := fun _ => False) (fun _ h => h.elim) B) (fun _ => vn_veneer I B)
    (fun _ => ⟨rfl, hI _ rfl⟩) trivial (fun _ hu => hI _ hu.keeps.1.2.2.2.2)
    (fun h => nomatch h.1) (fun _ _ hc _ => hI _ hc.2.2.2.2.2.2.2) ha
  refine eventually_weaken _ _ _ _ ?_ h
  rintro st ⟨hIst, -, hst⟩
  rw [ite_eq_right fun h => nomatch h.1] at hst
  exact ⟨hIst, hst.1.1, hst.1.2.2.1⟩

/-! ## A recursive function passes through its caller's code -/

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
abbrev recUnit : Code := .label "ex_rec" :: Frame.fnProg recCfg recParts

@[instance_reducible]
def recLayout : Kraken.WellFormedLayout recUnit where
  start := 0x4000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] recLayout

abbrev recX : Executable := recUnit.toExecutable

/-- `FunctionContract`'s code of the function (`fnCode`), as a test: an address of one of its
directives, from index 1 (after the label). -/
def inFnB (pc : Int64) : Bool :=
  (List.range (Frame.fnProg recCfg recParts).length).any fun j => pc == recX.addrOf (1 + j)

theorem inFnB_iff (pc : Int64) : inFnB pc = true ↔ Frame.fnCode recCfg recParts recUnit 1 pc := by
  simp [inFnB, Frame.fnCode, List.any_eq_true, List.mem_range]

/-- `Frame.CallAt` and `Frame.BrAt`, as tests. -/
def callAtB (st : MachineState) : Bool :=
  (recX.directivesAtAddress st.pc).any fun c => isCall c.directive

def brAtB (st : MachineState) : Bool :=
  (recX.directivesAtAddress st.pc).any fun c => Frame.isBrDir c.directive

theorem callAtB_iff (st : MachineState) : callAtB st = true ↔ Frame.CallAt recX st := by
  simp [callAtB, Frame.CallAt, List.any_eq_true]

theorem brAtB_iff (st : MachineState) : brAtB st = true ↔ Frame.BrAt recX st := by
  simp [brAtB, Frame.BrAt, List.any_eq_true]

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

/-- The run from `recInit x0` in Kraken's executable semantics, to the outer return. -/
def recTrace (x0 : UInt64) : Except String (Array MachineState) := do
  let mut st := recInit x0
  let mut acc := #[st]
  for _ in [0:500] do
    if st.pc == recRa then return acc
    st ← (recX.step st .done).run 0
    acc := acc.push st
  throw "out of fuel"

def bytesAt (m : DataMem) (lo : UInt64) (n : Nat) : List (Option UInt8) :=
  (List.range n).map fun i => m[(lo + i.toUInt64).toBitVec]?

/-- **`PassesThrough`, as a test**, for the activation whose call site is `site` (its body's `sp`
`B`, its entry `sp` `E = B + 32`): its frame's bytes `[B, E)`, the record and `x19`'s slot, as at
the call site (so the unwind cells hold as they do there), `x29 = E − 32` (`UnwindOk`'s
frame-pointer clause; the frame has a record, so `x30` is free), and no call or `br` at `u.pc`. -/
def passesB (site u : MachineState) : Bool :=
  let B := site.data.regs.SP
  bytesAt u.data.dmem B 32 == bytesAt site.data.dmem B 32 && u.data.regs.X29 == B &&
    !callAtB u && !brAtB u

/-- **`StaysOut` along a trace**: for every call in `tr`, at a state with `x29` as the frame
needs (the call site's `UnwindOk`), every state of the call up to its first return (`pc` the
continuation, `sp` back at the site's `B`) that is at the function's code with `sp = B` passes
through, so it is not one of the caller's own states (`OwnState`). Returns each call's site
index and the addresses at which its states passed through. -/
def stayOutProblems (tr : Array MachineState) : Except String (List (Nat × List Int64)) := do
  let mut out := []
  for h : i in [0:tr.size] do
    let site := tr[i]
    unless callAtB site do continue
    let B := site.data.regs.SP
    unless site.data.regs.X29 == B do throw s!"x29 at the call site {i}"
    let ret := site.pc + 4
    let mut passes := []
    let mut returned := false
    for h : k in [i + 1:tr.size] do
      let u := tr[k]
      if u.pc == ret && u.data.regs.SP == B then
        returned := true
        break
      if u.data.regs.SP == B && inFnB u.pc then
        unless passesB site u do throw s!"state {k} of the call at {i} is the caller's own"
        passes := passes ++ [u.pc]
    unless returned do throw s!"the call at {i} does not return"
    out := out ++ [(i, passes)]
  return out

-- **The guarded run from `x0 = 2`**: aligned at every state (so every call is at an aligned
-- state, as `gstepUntil alignedMachine SpAligned` needs), back at the outer return with `sp`, `x29`
-- and `x19` restored; each of its two calls stays out of its caller's own states: the first's
-- recursive activation (`x0 = 1`) passes through its caller's code at its entry and at the early
-- epilogue's `ret`; the second's (`x0 = 0`) at its entry and at the final epilogue's `ret`.
#guard match recTrace 2 with
  | .ok tr =>
    tr.all (fun st => st.data.regs.SP % 16 == 0) &&
      (tr.back?.map fun st => st.pc == recRa && st.data.regs.SP == recE &&
        st.data.regs.X29 == 0x7f00 && st.data.regs.X19 == 0x1919) == some true &&
      (stayOutProblems tr |>.toOption) == some [(5, [recX.addrOf 1, recX.addrOf 9]),
        (11, [recX.addrOf 1, recX.addrOf 13])]
  | .error _ => false

-- The two `ret`s are the early epilogue's and the final one's: index 8 and 12 of `fnProg`.
#guard (Frame.fnProg recCfg recParts)[8]? == some (.instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩) &&
  (Frame.fnProg recCfg recParts)[12]? == some (.instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩)

-- **A callee at the early `ret` with `x29` clobbered is the caller's own**: the same trace,
-- with the middle activation's state at its early `ret` given `x29 = 0`, fails the check, where
-- the address-based exemption of the previous design passed it.
#guard match recTrace 2 with
  | .ok tr =>
    let k := (tr.findIdx? fun (st : MachineState) => st.pc == recX.addrOf 9 && st.data.regs.SP == recE - 32).getD 0
    let bad := tr.modify k fun st => { st with data.regs.X29 := 0 }
    k != 0 && (stayOutProblems bad matches .error _)
  | .error _ => false

/-! ## A frameless function's first instruction is its code -/

/-- A leaf without a stack (an empty prologue), whose body starts with a dispatch `br`. -/
def leafCfg : Frame.CheckedFrameConfig := ⟨{ leaf := true }, by decide⟩

def leafParts : List Frame.FnPart :=
  [.dispatch { prog := [.instr ⟨.W64, .BR (.low (.reg .X9) .W64)⟩] } [".La"],
   .code { prog := [.label ".La"] }]

#guard (Frame.function leafCfg.cfg "leaf" leafParts).isOk

abbrev leafProg : Code := Frame.fnProg leafCfg leafParts

@[instance_reducible]
def leafLayout : Kraken.WellFormedLayout leafProg where
  start := 0x5000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] leafLayout

/-- **The dispatch obligation at the entry**: the prologue is empty, the `br` is the body's
first instruction (`dispatchBrs`, index 0) and the function's first, and its address is the
function's code (`fnCode`), so `BodyInv` there at the body's `sp` asks that the `br` land on
`.La`. -/
example : (Frame.enter leafCfg).prog = [] ∧ Frame.dispatchBrs leafCfg leafParts = [(0, [".La"])] :=
  by decide

example : Frame.fnCode leafCfg leafParts leafProg 0 (leafProg.toExecutable.addrOf 0) :=
  ⟨0, by decide, rfl⟩

example (ra : Int64) (t d : MachineData) (VE : Int64 → Prop) (Targets : Int64 → Int64 → Prop)
    (h : Frame.BodyInv leafCfg.cfg ra t leafProg.toExecutable
      (Frame.fnCode leafCfg leafParts leafProg 0) VE Targets ⟨d, leafProg.toExecutable.addrOf 0⟩)
    (hsp : d.regs.SP.toBitVec = (Frame.geometry leafCfg.cfg).bodySp t.regs.SP.toBitVec)
    (hbr : Frame.BrAt leafProg.toExecutable ⟨d, leafProg.toExecutable.addrOf 0⟩) :
    alignedStep leafProg.toExecutable ⟨d, leafProg.toExecutable.addrOf 0⟩
      fun t' => Targets (leafProg.toExecutable.addrOf 0) t'.pc :=
  (h ⟨0, by decide, rfl⟩ hsp).2.2 hbr

end A64CallAlignedTests
