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
  `f` with `x30 = 0x3004` (`vnCall_guarded`).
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

/-! ## A recursive function's returns stay out of the caller's code -/

/-- A frame with a record, a frame pointer and a saved `x19`, so each epilogue reloads `x19`
before it pops the record (the pop's unwind row still reads `x29`). -/
def recCfg : Frame.CheckedFrameConfig :=
  ⟨{ framePointer := true, saved := [.x19] }, by decide⟩

/-- A terminating recursive function that takes both epilogues: with `x0 = 0` it branches to
`.Lrec_done` and leaves through the final epilogue; otherwise it decrements `x0`, calls
itself, and leaves through the early epilogue. From `x0 = 1` the outer activation leaves
early and the recursive one through the final epilogue, each with its `ret` run at the
other's `B`. -/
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

/-- The function's code: the prologue, then the body (`cbz`, `sub`, `bl`, the early epilogue,
the label), then the final epilogue. -/
abbrev recProg : Code := Frame.fnProg recCfg recParts

@[instance_reducible]
def recLayout : Kraken.WellFormedLayout recProg where
  start := 0x4000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] recLayout

/-- The shape of the code: the prologue's length, the two epilogues' `ret`s (`fnRets`), and each
epilogue's first two instructions (the `x19` reload and the record's pop) before its `ret`. -/
example : (Frame.enter recCfg).prog.length = 3 := by decide
example : (Frame.epilogue recCfg (last := false)).prog.length = 3 := by decide
example : (Frame.fnProg recCfg recParts).length = 13 := by decide
example : Frame.fnRets recCfg recParts = [8, 12] := by decide

/-- `FunctionContract`'s own code for this function, as linked alone at index 0. -/
abbrev recOwn : Int64 → Prop := Frame.ownCode recCfg recParts recProg 0

/-- **The regression**: a recursive activation, entered from the `bl` at the caller's `B`,
leaves through either epilogue, whose pop restores `sp` to its entry value, the caller's `B`,
before its `ret`. That state, at either `ret` and not at the caller's continuation, stays out of
the caller's own code (`StaysOut`), whatever its registers. -/
theorem recursive_rets_staysOut (ret : Int64) (B : BitVec 64) (u : MachineData) :
    Frame.StaysOut recOwn ret B ⟨u, recProg.toExecutable.addrOf 8⟩ ∧
      Frame.StaysOut recOwn ret B ⟨u, recProg.toExecutable.addrOf 12⟩ := by
  have h : ∀ k ∈ [8, 12], ∀ j < 13, j ∉ [8, 12] →
      recProg.toExecutable.addrOf k ≠ recProg.toExecutable.addrOf (0 + j) := by decide
  refine ⟨?_, ?_⟩ <;> rintro - ⟨j, -, hj, hr, hpc⟩ <;>
    exact absurd hpc (h _ (by simp) j hj (by rwa [show Frame.fnRets recCfg recParts = [8, 12]
      by decide] at hr))

/-- **And only the `ret`s are exempt**: every other address of the function past its entry is
its own, the epilogues' `x19` reloads and pops included, so a callee cannot run them at the
caller's `B` with a clobbered `x29`. The entry is not, as a recursive call enters there at `B`. -/
example : ∀ j, 0 < j → j < 13 → j ∉ [8, 12] → recOwn (recProg.toExecutable.addrOf j) :=
  fun j h0 h1 h2 => ⟨j, h0, h1, by rwa [show Frame.fnRets recCfg recParts = [8, 12] by decide],
    by rw [Nat.zero_add]⟩
example : ¬recOwn (recProg.toExecutable.addrOf 0) := by
  rintro ⟨j, hj0, hj, -, hpc⟩
  have h : ∀ j < 13, 0 < j → recProg.toExecutable.addrOf 0 ≠ recProg.toExecutable.addrOf (0 + j) := by
    decide
  exact h j hj hj0 hpc

end A64CallAlignedTests
