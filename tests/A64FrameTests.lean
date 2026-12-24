/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Frame.Function
import AArch64Asm.Frame.Spec
import AArch64Asm.Frame.Proof.Protector
import AArch64Asm.Encode.BitMask
import AArch64Asm.Marking
import CfiRows

/-!
# Unit tests of the AArch64 frame geometry

`#guard`s, run at build time (`lake build A64FrameTests`, and so by `lake test`), on
`AArch64Asm.Frame.Layout` (step 17.3 of milestone 17): every shape, with its sizes, addresses,
steps and CFA; the cases the plan lists (the `onePush` frame with a frame pointer and a
nonempty body, `noRecord` with a general-purpose save area and no saved registers, an 8-byte
outgoing area with no locals, a 32-aligned local above an 8-byte outgoing area), every
`Adjust` class at its boundaries, the NGRN parities, and `FrameConfig.check`. The theorems of
`AArch64Asm.Frame.Layout` cover every configuration; these pin the numbers down.

Then the frame code of `AArch64Asm.Frame.Code` (step 17.4): the text of each shape's prologue and
epilogue; `Frame.function`'s output passing `AArch64Asm.check` under every code model; its
refusals (`FnPart.ok`: calls in a leaf, branches out of the body or to a label that is not a
`.L` label of the body, branches with an addend or a literal displacement, returns and register
branches, data or CFI in a code part, writes to `sp` or to a register the row keeps, with
bodies that use their slots accepted); and, for a thousand configurations of every shape, the CFI
rows (`CfiRows.interp`) at every instruction of the prologue and the epilogue checked against a
symbolic execution of the code, which also checks that the prologue leaves the record, the
saved registers and the general-purpose save area where `Geometry` puts them, that `sp` is
16-byte aligned at every instruction boundary, that each fragment changes only its clobbers, and
that the epilogue restores every register and writes no memory.
-/

open VerifiedAsm.Frame AArch64Asm.Frame

namespace A64FrameTests

/-- The geometry's view of a slot: its address from the entry `sp` `E`. -/
def slotAddr (c : FrameConfig) (E i : Nat) : Nat := c.bodyFromE E + c.bodyBase + c.slotOff i

/-- The CFA after each prologue step, and after each epilogue step. -/
def cfas (c : FrameConfig) : List Cfa :=
  (List.range (c.prologue.length + 1)).map c.cfaAt

def leaveCfas (c : FrameConfig) : List Cfa :=
  (List.range (c.epilogue.length + 1)).map c.cfaLeaveAt

def sp (n : Nat) : Cfa := ⟨dwarfSp, n⟩
def fp (n : Nat) : Cfa := ⟨dwarfFp, n⟩

/-- The epilogue returns to the entry state (`epilogue_returns`), checked by evaluation. -/
def returns (c : FrameConfig) : Bool := Step.run c.epilogue c.bodyTrack == .entry

/-! ## `empty` -/

def empty : FrameConfig := { leaf := true }

#guard empty.shape == .empty
#guard empty.N == 0 && empty.P == 0 && empty.A_b == 0
#guard empty.prologue == [] && empty.epilogue == []
#guard empty.bodyFromE 4096 == 4096
#guard empty.recordFromE == none && empty.fpToCfa == none
#guard cfas empty == [sp 0]
#guard empty.valid

-- A leaf that saves nothing but has an unused (empty) outgoing area is still empty.
#guard ({ leaf := true, slots := [{ size := 0, purpose := .outgoingArgs }] } : FrameConfig).shape
  == .empty

/-! ## `noRecord` -/

/-- A leaf with one 8-byte local: no record, `P = 0`, `A_b = 16`. -/
def leafLocal : FrameConfig := { leaf := true, slots := [{ size := 8 }] }

#guard leafLocal.shape == .noRecord
#guard leafLocal.P == 0 && leafLocal.A_b == 16 && leafLocal.N == 16
#guard leafLocal.prologue == [.down 16] && leafLocal.epilogue == [.up 16]
#guard cfas leafLocal == [sp 0, sp 16] && leafLocal.cfaLeaveAt 1 == sp 0
#guard slotAddr leafLocal 4096 0 == 4080
#guard returns leafLocal

/-- A leaf saving `x19`–`x21` (an odd number: 8 bytes of padding) with one local. -/
def leafSaves : FrameConfig := { leaf := true, saved := [.x21, .x19, .x20, .x19], slots := [{ size := 8 }] }

#guard leafSaves.shape == .noRecord
#guard leafSaves.saves == [.x19, .x20, .x21]
#guard leafSaves.Sv == 24 && leafSaves.P == 32 && leafSaves.N == 48
#guard leafSaves.prologue == [.down 32, .down 16]
#guard leafSaves.epilogue == [.up 16, .up 32]
#guard cfas leafSaves == [sp 0, sp 32, sp 48]
#guard leaveCfas leafSaves == [sp 48, sp 32, sp 0]
-- The saves from the bottom of the save area up, ending at E: x19 at E − 24, x21 at E − 8.
#guard leafSaves.saveSlots == [(.x19, 24), (.x20, 16), (.x21, 8)]
#guard leafSaves.storeDepth == 32
-- Their `sp` offsets when stored: 8, 16, 24 (8 bytes of padding at sp + 0).
#guard leafSaves.saveSlots.map (leafSaves.storeDepth - ·.2) == [8, 16, 24]

/-- `noRecord` with a general-purpose save area and no saved registers: NGRN = 3, so `x3`–`x7`
(40 bytes) at `[E − 40, E)`, `P = 48`. One rule: `sub sp, sp, #48`, then the stores. -/
def leafVa : FrameConfig := { leaf := true, start := some ⟨3, 0⟩ }

#guard leafVa.shape == .noRecord
#guard leafVa.G == 40 && leafVa.Sv == 0 && leafVa.P == 48 && leafVa.A_b == 0 && leafVa.N == 48
#guard leafVa.prologue == [.down 48] && leafVa.epilogue == [.up 48]
#guard leafVa.storeDepth == 48
-- x3 at E − 40 (sp + 8), …, x7 at E − 8 (sp + 40): the area ends at the CFA.
#guard (List.range 5).map leafVa.gpSlot == [40, 32, 24, 16, 8]
#guard (List.range 5).map (leafVa.storeDepth - leafVa.gpSlot ·) == [8, 16, 24, 32, 40]
#guard returns leafVa

/-! ## `onePush` -/

/-- A non-leaf with one local and no frame pointer: the record at `B`, the body at `B + 16`. -/
def callerLocal : FrameConfig := { slots := [{ size := 8 }] }

#guard callerLocal.shape == .onePush
#guard callerLocal.P == 16 && callerLocal.A_b == 16 && callerLocal.N == 32
#guard callerLocal.prologue == [.pushRecord 32] && callerLocal.epilogue == [.popRecord 32]
#guard callerLocal.recordFromE == some 32 && callerLocal.fpToCfa == none
#guard callerLocal.bodyBase == 16 && slotAddr callerLocal 4096 0 == 4096 - 16
#guard cfas callerLocal == [sp 0, sp 32] && leaveCfas callerLocal == [sp 32, sp 0]

/-- A non-leaf with nothing else: just the record, `N = 16`. -/
def caller : FrameConfig := {}

#guard caller.shape == .onePush && caller.N == 16 && caller.A_b == 0
#guard caller.prologue == [.pushRecord 16] && caller.epilogue == [.popRecord 16]

/-- The `onePush` case with a frame pointer and a nonempty body (`P = 16`, `A_b = 32`): the
record at `E − 48`, the slots at `E − 32`, `x29 = E − 48` and the CFA `x29 + 48`. -/
def fpBody : FrameConfig := { framePointer := true, slots := [{ size := 32, log2Align := 4 }] }

#guard fpBody.shape == .onePush
#guard fpBody.P == 16 && fpBody.A_b == 32 && fpBody.N == 48
#guard fpBody.recordFromE == some 48 && fpBody.fpToCfa == some 48
#guard fpBody.bodyFromE 4096 == 4096 - 48 && slotAddr fpBody 4096 0 == 4096 - 32
#guard fpBody.prologue == [.pushRecord 48, .setFp]
#guard cfas fpBody == [sp 0, sp 48, fp 48]
-- The CFA stays `x29 + 48` until the record is reloaded.
#guard leaveCfas fpBody == [fp 48, sp 0]
#guard returns fpBody

/-- The largest `onePush` frame: `N = 504` is not a multiple of 16, so 496. -/
def onePushMax : FrameConfig := { slots := [{ size := 480 }] }
def onePushOver : FrameConfig := { slots := [{ size := 481 }] }

#guard onePushMax.shape == .onePush && onePushMax.N == 496
#guard onePushOver.shape == .twoStep && onePushOver.N == 512

/-! ## `twoStep` -/

/-- An 8-byte outgoing area and no locals: `A_b = 16`, and the outgoing area at `sp`, so
`twoStep`. -/
def outOnly : FrameConfig := { slots := [{ size := 8, purpose := .outgoingArgs }] }

#guard outOnly.out == 8 && outOnly.A_b == 16 && outOnly.N == 32
#guard outOnly.shape == .twoStep
#guard outOnly.recordFromE == some 16 && outOnly.bodyBase == 0
#guard outOnly.prologue == [.pushRecord 16, .down 16]
#guard outOnly.epilogue == [.up 16, .popRecord 16]
#guard slotAddr outOnly 4096 0 == 4096 - 32
#guard cfas outOnly == [sp 0, sp 16, sp 32] && leaveCfas outOnly == [sp 32, sp 16, sp 0]

/-- A 16-aligned local above an 8-byte outgoing area, with a frame pointer and saves. -/
def outLocal : FrameConfig :=
  { framePointer := true, saved := [.x19, .x20],
    slots := [{ size := 16, log2Align := 4 }, { size := 8, purpose := .outgoingArgs }] }

#guard outLocal.out == 8
#guard outLocal.slotOff 1 == 0 && outLocal.slotOff 0 == 16
#guard outLocal.A_b == 32 && outLocal.P == 32 && outLocal.N == 64
#guard outLocal.shape == .twoStep
#guard outLocal.prologue == [.pushRecord 32, .setFp, .down 32]
#guard outLocal.epilogue == [.up 32, .popRecord 32]
#guard outLocal.fpToCfa == some 32
#guard cfas outLocal == [sp 0, sp 32, fp 32, fp 32]
#guard leaveCfas outLocal == [fp 32, fp 32, sp 0]
-- The saves sit above the record: x19 at E − 16, x20 at E − 8 (sp + 16, sp + 24).
#guard outLocal.saveSlots == [(.x19, 16), (.x20, 8)]
#guard (List.range 4).all fun j => (slotAddr outLocal (4096 + 16 * j) 0) % 16 == 0
#guard returns outLocal

/-- A frame too large for one 12-bit immediate, with a body area of 64 KiB or more: a forced
frame pointer, the probe loop of 17 pages, then the rest and its probe. -/
def big : FrameConfig := { slots := [{ size := 70000 }] }

#guard big.A_b == 70000 && big.shape == .twoStep && big.fp
#guard big.prologue == [.pushRecord 16, .setFp, .probeLoop 17, .down 368, .probe]
#guard big.epilogue == [.up 368, .up 69632, .popRecord 16]
#guard cfas big == [sp 0, sp 16, fp 16, fp 16, fp 16, fp 16]
#guard returns big

/-! ## `realigned` -/

/-- A 32-aligned local above an 8-byte outgoing area: realigned, so a frame pointer and a
record. -/
def realigned32 : FrameConfig :=
  { slots := [{ size := 8, purpose := .outgoingArgs }, { size := 32, log2Align := 5 }] }

#guard realigned32.realign && realigned32.fp && realigned32.record
#guard realigned32.shape == .realigned
#guard realigned32.out == 8 && realigned32.slotOff 1 == 32 && realigned32.A_b == 64
#guard realigned32.P == 16 && realigned32.N == 80 && realigned32.realignMax == 16
#guard realigned32.prologue == [.pushRecord 16, .setFp, .realign (.imm 64) 5, .probe]
#guard realigned32.epilogue == [.fromFp, .popRecord 16]
#guard cfas realigned32 == [sp 0, sp 16, fp 16, fp 16, fp 16]
#guard leaveCfas realigned32 == [fp 16, sp 16, sp 0]
#guard returns realigned32
-- For every 16-aligned E, the 32-aligned slot is aligned, the gap is at most 16, and the body
-- area ends at or below the record.
#guard (List.range 8).all fun j =>
  let E := 4096 + 16 * j
  slotAddr realigned32 E 1 % 32 == 0 && realigned32.gap E ≤ 16 &&
    realigned32.bodyFromE E + realigned32.A_b + realigned32.gap E == E - realigned32.P
#guard realigned32.gap 4096 == 16 && realigned32.gap 4112 == 0

/-- A zero-sized 32-aligned slot: realigned with an empty body area, so `x16` is prepared by
`mov x16, sp` (`sub x16, sp, #0`). -/
def realignedEmpty : FrameConfig := { leaf := true, slots := [{ size := 0, log2Align := 5 }] }

#guard realignedEmpty.shape == .realigned && realignedEmpty.A_b == 0
#guard realignedEmpty.prologue == [.pushRecord 16, .setFp, .realign (.imm 0) 5, .probe]
#guard returns realignedEmpty

-- A big realigned body: probed by the loop to the realignment's lowest base, then realigned
-- from there.
#guard ({ slots := [{ size := 2 ^ 24, log2Align := 6 }] } : FrameConfig).prologue ==
  [.pushRecord 16, .setFp, .probeLoop 4096, .realign (.imm 0) 6, .probe]

/-- The page-aligned slot, the largest the check accepts. -/
def realignedPage : FrameConfig := { slots := [{ size := 8, log2Align := 12 }] }

#guard realignedPage.shape == .realigned && realignedPage.realignMax == 4080
#guard realignedPage.valid

-- `and sp, x16, #-2^k` is a logical immediate for every realignment `5 ≤ k ≤ 12`
-- (`FrameConfig.realignMask_encodable` proves it; this evaluates the encoder).
#guard (List.range' 5 8).all fun k =>
  (AArch64Asm.Encode.encodeBitMask .W64 (2 ^ 64 - 2 ^ k)).isSome

/-! ## The `Adjust` classes at their boundaries -/

#guard Adjust.of 0 == .none
#guard Adjust.of 16 == .imm 16
#guard Adjust.of 4095 == .imm 4095
#guard Adjust.of 4096 == .shifted 1 0 && (Adjust.of 4096).pieces == [4096]
#guard Adjust.of 4112 == .shifted 1 16 && (Adjust.of 4112).pieces == [4096, 16]
#guard Adjust.of (2 ^ 24 - 16) == .shifted 4095 4080
#guard Adjust.of (2 ^ 24 - 1) == .shifted 4095 4095
#guard Adjust.of (2 ^ 24) == .reg (2 ^ 24)
#guard Adjust.movParts (2 ^ 24) == [(0, 0), (256, 16)]
#guard Adjust.movParts (2 ^ 31 - 16) == [(65520, 0), (32767, 16)]
#guard Adjust.movParts (2 ^ 48 + 5) == [(5, 0), (1, 48)]
#guard Adjust.movValue (Adjust.movParts (2 ^ 31 - 16)) == 2 ^ 31 - 16
#guard [0, 16, 4095, 4096, 4112, 2 ^ 24 - 16, 2 ^ 24, 2 ^ 31 - 16].all fun n =>
  (Adjust.of n).pieces.sum == n

/-! ## NGRN parities -/

/-- A non-leaf variadic function with one saved register and the given NGRN. -/
def va (ngrn : Nat) : FrameConfig := { saved := [.x19], start := some ⟨ngrn, 0⟩ }

-- G = 8 × (8 − NGRN); P = alignUp (G + 8) 16 + 16.
#guard (List.range 9).map (fun n => (va n).G) == [64, 56, 48, 40, 32, 24, 16, 8, 0]
#guard (List.range 9).map (fun n => (va n).P) == [96, 80, 80, 64, 64, 48, 48, 32, 32]
#guard (List.range 9).all fun n => (va n).shape == .onePush && returns (va n)
-- The saved register sits just below the save area, at E − G − 8.
#guard (List.range 9).all fun n => (va n).saveSlots == [(.x19, (va n).G + 8)]
-- The padding (0 or 8 bytes) is between the record and the saved register.
#guard (List.range 9).all fun n =>
  (va n).P - 16 - (va n).Sv - (va n).G == if n % 2 == 0 then 8 else 0

-- Two variadic frames that differ only in the named stack arguments' size (NGRN 8, so no save
-- area): the same frame, but `va_start`'s `__stack` is `E` and `E + 8`, which `Geometry` carries.
def vaStack (off : Nat) : FrameConfig := { start := some ⟨8, off⟩ }

#guard (geometry (vaStack 0)).start == some ⟨8, 0⟩
#guard (geometry (vaStack 8)).start == some ⟨8, 8⟩
#guard (geometry (vaStack 0)).start != (geometry (vaStack 8)).start
#guard (geometry (vaStack 0)).N == (geometry (vaStack 8)).N

-- The shape and steps from the cached sizes are the configuration's.
#guard [empty, leafLocal, leafSaves, leafVa, callerLocal, fpBody, outOnly, outLocal, big,
  realigned32, realignedEmpty].all fun c =>
  let g := geometry c
  g.shape == c.shape && g.prologue == c.prologue && g.epilogue == c.epilogue &&
    g.recordFromE == c.recordFromE && g.fpToCfa == c.fpToCfa && g.storeDepth == c.storeDepth &&
    g.saveSlots == c.saveSlots && g.bodyBase == c.bodyBase

/-! ## `FrameConfig.check` -/

#guard ({ dynamic := true } : FrameConfig).valid
#guard ({ dynamic := true, alloca := true } : FrameConfig).valid
#guard !({ alloca := true } : FrameConfig).valid
#guard ({ stackProtector := true } : FrameConfig).valid
#guard ({ dynamic := true, stackProtector := true } : FrameConfig).valid
#guard !({ slots := [{ size := 8, log2Align := 13 }] } : FrameConfig).valid
#guard !({ start := some ⟨9, 0⟩ } : FrameConfig).valid
#guard ({ start := some ⟨8, 0⟩ } : FrameConfig).valid
-- The named stack arguments take a multiple of 8 bytes.
#guard !({ start := some ⟨8, 1⟩ } : FrameConfig).valid
#guard !({ start := some ⟨3, 12⟩ } : FrameConfig).valid
#guard ({ start := some ⟨8, 24⟩ } : FrameConfig).valid
#guard !({ slots := [{ size := 2 ^ 31 }] } : FrameConfig).valid
#guard ({ slots := [{ size := 2 ^ 31 - 64 }] } : FrameConfig).valid
-- The realignment gap counts: `N = 2^31 − 4080` fits, but not with a 4096-aligned slot,
-- whose gap may be 4080 bytes.
#guard ({ slots := [{ size := 2 ^ 31 - 4096 }] } : FrameConfig).valid
#guard !({ slots := [{ size := 2 ^ 31 - 4096, log2Align := 12 }] } : FrameConfig).valid
#guard (FrameConfig.checked { slots := [{ size := 8 }] }).toBool
#guard (FrameConfig.checked { dynamic := true }).toBool
#guard (FrameConfig.checked { dynamic := true, stackProtector := true }).toBool
-- `check` accepts a dynamic area, `alloca` with one and the stack protector, all three at once
-- (a protected dynamic frame); it refuses `alloca` without a dynamic area and a dynamic area
-- with over-aligned slots.
#guard ({ dynamic := true, alloca := true, stackProtector := true } : FrameConfig).valid
#guard !({ dynamic := true, slots := [{ size := 32, log2Align := 5 }] } : FrameConfig).valid
#guard !({ dynamic := true, stackProtector := true, slots := [{ size := 32, log2Align := 5 }] } :
  FrameConfig).valid
#guard ({ slots := [{ size := 32, log2Align := 5 }] } : FrameConfig).valid

/-! ## Protected and dynamic layouts (step 21.2)

Executable instances of the layout theorems (`canary_between`, `canary_fp`, `protected_shape`,
`dynamic_shape`, `slot_ge_outPad`), not evidence for them. -/

-- A protected leaf with one 8-byte local: a record is forced, so `twoStep`, never `onePush`;
-- the canary is the top 8 bytes of the body area, just below the record (`E − P − 8`).
def protLeaf : FrameConfig := { leaf := true, stackProtector := true, slots := [{ size := 8 }] }
#guard protLeaf.record && !protLeaf.fp && protLeaf.shape == .twoStep
#guard protLeaf.A_b == 16 && protLeaf.canaryOff == 8 && protLeaf.P == 16
#guard protLeaf.slotOff 0 + 8 ≤ protLeaf.canaryOff
#guard protLeaf.bodyFromE 4096 + protLeaf.canaryOff == 4096 - protLeaf.P - 8
#guard (geometry protLeaf).canaryOff == some 8
-- Without the protector the same frame is `noRecord`, and a small framed one `onePush`.
#guard ({ leaf := true, slots := [{ size := 8 }] } : FrameConfig).shape == .noRecord
#guard ({ framePointer := true, slots := [{ size := 8 }] } : FrameConfig).shape == .onePush
#guard ({ framePointer := true, stackProtector := true, slots := [{ size := 8 }] } :
  FrameConfig).shape == .twoStep
-- A protected local of 16 bytes: the canary needs a further 16-byte unit.
#guard ({ stackProtector := true, slots := [{ size := 16, log2Align := 4 }] } : FrameConfig).A_b
  == 32
-- Protected and realigned: the canary is below the gap, at `B + A_b − 8`.
def protRealigned : FrameConfig :=
  { stackProtector := true, slots := [{ size := 8, purpose := .outgoingArgs },
      { size := 32, log2Align := 5 }] }
#guard protRealigned.shape == .realigned && protRealigned.A_b == 80
#guard protRealigned.canaryOff == 72 && protRealigned.slotOff 1 == 32
#guard (List.range 4).all fun j =>
  let E := 4096 + 16 * j
  protRealigned.bodyFromE E + protRealigned.canaryOff + 8 + protRealigned.gap E ==
    E - protRealigned.P
-- A dynamic frame: a frame pointer and a record, `twoStep`, even with no outgoing area.
def dynSmall : FrameConfig := { leaf := true, dynamic := true, slots := [{ size := 8 }] }
#guard dynSmall.fp && dynSmall.record && dynSmall.shape == .twoStep
#guard dynSmall.fpToCfa == some dynSmall.P
-- A protected dynamic frame: the canary at `x29 − 8`.
def dynProt : FrameConfig := { dynamic := true, stackProtector := true }
#guard dynProt.shape == .twoStep && dynProt.fpToCfa == some 16 && dynProt.A_b == 16
#guard dynProt.bodyFromE 4096 + dynProt.canaryOff == 4096 - 16 - 8
-- The locals start at `outPad`: an 8-byte outgoing area, then an 8-byte local at 16, not 8.
def outPad8 : FrameConfig :=
  { slots := [{ size := 8, purpose := .outgoingArgs }, { size := 8 }] }
#guard outPad8.out == 8 && outPad8.outPad == 16 && outPad8.slotOff 1 == 16 && outPad8.A_b == 32

/-! ## Exact restoration -/

-- An overshoot does not fit: `popRecord 32` at depth 16 would leave `sp` above `E`.
example : ¬Step.RunFits [.popRecord 32] ⟨16, sp 16⟩ := by
  simp [Step.RunFits, Step.Fits]

example : Step.RunFits [.up 16, .popRecord 16] ⟨32, sp 32⟩ := by
  simp [Step.RunFits, Step.Fits, Step.apply]

/-! ## `layout` -/

#guard (layout outLocal).spOffsets == [16, 0]
#guard (layout callerLocal).spOffsets == [16]
#guard (layout realigned32).frameBytes == 80

-- Many slots: the offsets are computed once, in one pass.
def many : FrameConfig := { slots := (List.range 20000).map fun i =>
  if i % 3 == 0 then { size := 8, purpose := .outgoingArgs } else { size := 4, log2Align := 2 } }

#guard (layout many).spOffsets.length == 20000
#guard (geometry many).slotOff 0 == 0 && (geometry many).slotOff 3 == 8
#guard (geometry many).slotOff 1 == many.outPad && many.out == 8 * 6667 &&
  many.outPad == 8 * 6668

-- Every slot's address from the entry `sp`, through one `Geometry`: linear, as `bodyFromE`,
-- `bodyBase` and `slotOff` close over the precomputed sizes and offset table.
def manyAddrs (E : Nat) : List Nat :=
  let g := geometry many
  (List.range many.slots.length).map fun i => g.bodyFromE E + g.bodyBase + g.slotOff i

#guard (manyAddrs (2 ^ 40)).length == 20000
#guard (manyAddrs (2 ^ 40)).all fun a => 2 ^ 40 - many.N ≤ a && a < 2 ^ 40
#guard (manyAddrs (2 ^ 40))[3]! == 2 ^ 40 - many.N + 8

-- About 100000 zero-sized slots (which the check accepts, as they take no bytes): the
-- placement is tail-recursive, so `layout` needs no stack proportional to the slots.
def zeros : FrameConfig := { slots := List.replicate 100000 { size := 0 } }

#guard zeros.valid && zeros.N == 16
#guard (layout zeros).spOffsets.length == 100000 && (layout zeros).spOffsets.all (· == 16)

/-! ## The frame code (step 17.4) -/

section Code

open VerifiedAsm AArch64Asm Kraken.AArch64 CfiRows

def ck (cfg : FrameConfig) : CheckedFrameConfig := match cfg.checked with
  | .ok c => c
  | .error _ => default

/-- A fragment's lines, as `as` reads them. -/
def lines (f : AArch64Asm.Fragment) : List String :=
  f.items.flatMap fun
    | .kraken d => [Kraken.AArch64.Print.directive d]
    | .cfi c => [VerifiedAsm.Print.cfi c]
    | _ => []

def enterText (cfg : FrameConfig) : List String := lines (Frame.enter (ck cfg))
def leaveText (cfg : FrameConfig) : List String := lines (Frame.epilogue (ck cfg))

/-! ### The text of each shape -/

#guard enterText empty == [] && leaveText empty == ["ret"]

#guard enterText leafSaves == ["sub sp, sp, #32", "\t.cfi_def_cfa_offset 32",
  "stp x19, x20, [sp, #8]", "\t.cfi_offset 19, -24", "\t.cfi_offset 20, -16",
  "str x21, [sp, #24]", "\t.cfi_offset 21, -8",
  "sub sp, sp, #16", "\t.cfi_def_cfa_offset 48"]
#guard leaveText leafSaves == ["add sp, sp, #16", "\t.cfi_def_cfa_offset 32",
  "ldr x21, [sp, #24]", "\t.cfi_restore 21",
  "ldp x19, x20, [sp, #8]", "\t.cfi_restore 19", "\t.cfi_restore 20",
  "add sp, sp, #32", "\t.cfi_def_cfa_offset 0", "ret"]

-- `noRecord` with a general-purpose save area and no saved registers: `x3`–`x7`, no rules.
#guard enterText leafVa == ["sub sp, sp, #48", "\t.cfi_def_cfa_offset 48",
  "stp x3, x4, [sp, #8]", "stp x5, x6, [sp, #24]", "str x7, [sp, #40]"]
#guard leaveText leafVa == ["add sp, sp, #48", "\t.cfi_def_cfa_offset 0", "ret"]

-- `onePush` with a frame pointer and a nonempty body (Codex's case): `x29 + 48`.
#guard enterText fpBody == ["stp x29, x30, [sp, #-48]!", "\t.cfi_def_cfa_offset 48",
  "\t.cfi_offset 29, -48", "\t.cfi_offset 30, -40", "add x29, sp, #0", "\t.cfi_def_cfa 29, 48"]
#guard leaveText fpBody == ["ldp x29, x30, [sp], #48", "\t.cfi_restore 30", "\t.cfi_restore 29",
  "\t.cfi_def_cfa 31, 0", "ret"]

-- `onePush` without a frame pointer: no `add x29`, the CFA stays on `sp`.
#guard enterText callerLocal == ["stp x29, x30, [sp, #-32]!", "\t.cfi_def_cfa_offset 32",
  "\t.cfi_offset 29, -32", "\t.cfi_offset 30, -24"]
#guard leaveText callerLocal == ["ldp x29, x30, [sp], #32", "\t.cfi_restore 30",
  "\t.cfi_restore 29", "\t.cfi_def_cfa_offset 0", "ret"]

-- `twoStep` with a frame pointer, four saves and an allocation of 64 KiB or more: the probe loop
-- of 18 pages, then the rest and its probe; the allocation and the deallocation leave the
-- `x29`-based CFA alone.
def twoFp : FrameConfig :=
  { framePointer := true, saved := [.x19, .x20, .x21, .x22], slots := [{ size := 0x12340 }] }
#guard twoFp.shape == .twoStep
#guard enterText twoFp == ["stp x29, x30, [sp, #-48]!", "\t.cfi_def_cfa_offset 48",
  "\t.cfi_offset 29, -48", "\t.cfi_offset 30, -40",
  "stp x19, x20, [sp, #16]", "\t.cfi_offset 19, -32", "\t.cfi_offset 20, -24",
  "stp x21, x22, [sp, #32]", "\t.cfi_offset 21, -16", "\t.cfi_offset 22, -8",
  "add x29, sp, #0", "\t.cfi_def_cfa 29, 48",
  "movz x16, #18, lsl #0", ".Lprobe:", "sub sp, sp, #1, lsl #12", "ldr xzr, [sp]",
  "sub x16, x16, #1", "cbnz x16, .Lprobe", "sub sp, sp, #832", "ldr xzr, [sp]"]
#guard leaveText twoFp == ["add sp, sp, #832", "add sp, sp, #18, lsl #12",
  "ldp x21, x22, [sp, #32]", "\t.cfi_restore 21", "\t.cfi_restore 22",
  "ldp x19, x20, [sp, #16]", "\t.cfi_restore 19", "\t.cfi_restore 20",
  "ldp x29, x30, [sp], #48", "\t.cfi_restore 30", "\t.cfi_restore 29", "\t.cfi_def_cfa 31, 0",
  "ret"]

-- `twoStep` without a requested frame pointer, beyond 2^24: the body area forces one, the probe
-- loop allocates 4097 pages and the deallocation goes through `x16` (the class at and above
-- 2^24), under the `x29`-based CFA.
def twoBig : FrameConfig := { saved := [.x19], slots := [{ size := 0x1001230 }] }
#guard twoBig.shape == .twoStep && twoBig.fp
#guard enterText twoBig == ["stp x29, x30, [sp, #-32]!", "\t.cfi_def_cfa_offset 32",
  "\t.cfi_offset 29, -32", "\t.cfi_offset 30, -24", "str x19, [sp, #24]", "\t.cfi_offset 19, -8",
  "add x29, sp, #0", "\t.cfi_def_cfa 29, 32", "movz x16, #4097, lsl #0", ".Lprobe:",
  "sub sp, sp, #1, lsl #12", "ldr xzr, [sp]", "sub x16, x16, #1", "cbnz x16, .Lprobe",
  "sub sp, sp, #560", "ldr xzr, [sp]"]
#guard leaveText twoBig == ["movz x16, #4656, lsl #0", "movk x16, #256, lsl #16",
  "add sp, sp, x16, uxtx #0", "ldr x19, [sp, #24]", "\t.cfi_restore 19",
  "ldp x29, x30, [sp], #32", "\t.cfi_restore 30", "\t.cfi_restore 29", "\t.cfi_def_cfa 31, 0",
  "ret"]

-- An 8-byte outgoing area with no locals: `twoStep`, `A_b = 16`.
#guard enterText outOnly == ["stp x29, x30, [sp, #-16]!", "\t.cfi_def_cfa_offset 16",
  "\t.cfi_offset 29, -16", "\t.cfi_offset 30, -8", "sub sp, sp, #16", "\t.cfi_def_cfa_offset 32"]

-- `realigned`, with a saved register and a general-purpose save area (NGRN 2, no rule).
def realVa : FrameConfig :=
  { saved := [.x19], slots := [{ size := 64, log2Align := 6 }], start := some ⟨2, 0⟩ }
#guard realVa.shape == .realigned
#guard enterText realVa == ["stp x29, x30, [sp, #-80]!", "\t.cfi_def_cfa_offset 80",
  "\t.cfi_offset 29, -80", "\t.cfi_offset 30, -72", "str x19, [sp, #24]", "\t.cfi_offset 19, -56",
  "stp x2, x3, [sp, #32]", "stp x4, x5, [sp, #48]", "stp x6, x7, [sp, #64]",
  "add x29, sp, #0", "\t.cfi_def_cfa 29, 80", "sub x16, sp, #64", "and sp, x16, #-64",
  "ldr xzr, [sp]"]
#guard leaveText realVa == ["add sp, x29, #0", "\t.cfi_def_cfa 31, 80", "ldr x19, [sp, #24]",
  "\t.cfi_restore 19", "ldp x29, x30, [sp], #80", "\t.cfi_restore 30", "\t.cfi_restore 29",
  "\t.cfi_def_cfa_offset 0", "ret"]

-- `realigned` with an empty body area: `x16 := sp` (`sub x16, sp, #0`), then the probe at the
-- realigned `sp`.
#guard (enterText realignedEmpty).drop 6 == ["sub x16, sp, #0", "and sp, x16, #-32",
  "ldr xzr, [sp]"]

-- An early epilogue is bracketed by `.cfi_remember_state`/`.cfi_restore_state`.
#guard lines (Frame.epilogue (ck fpBody) (last := false)) == ["\t.cfi_remember_state",
  "ldp x29, x30, [sp], #48", "\t.cfi_restore 30", "\t.cfi_restore 29", "\t.cfi_def_cfa 31, 0",
  "ret", "\t.cfi_restore_state"]

-- The clobbers.
#guard (Frame.enter (ck leafSaves)).clobbers == { xregs := [.X16], sp := true } &&
  (Frame.epilogue (ck leafSaves)).clobbers ==
    { xregs := [.X16, .X19, .X20, .X21], sp := true }
#guard (Frame.enter (ck twoFp)).clobbers == { xregs := [.X16, .X29], sp := true } &&
  (Frame.leave (ck twoFp)).clobbers ==
    { xregs := [.X16, .X29, .X30, .X19, .X20, .X21, .X22], sp := true }

/-! ### `Frame.function` and `AArch64Asm.check` -/

def ins {w} (op : Operation w) : Kraken.AArch64.Directive := Emit.ins op
def xr (r : XReg) : RegOrZr .W64 := .low (.reg r) .W64
def lbl (l : String) : ConstExpr := .label l
def nop : Kraken.AArch64.Directive := ins (.NOP (w := .W64))
def code (ds : List Kraken.AArch64.Directive) : Frame.FnPart := .code { prog := ds }

def fSym : Symbol :=
  { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lf_end")) }
def extFn : Symbol := { name := "ext", type := .function }
def weakFn : Symbol := { name := "wk", binding := .weak, type := .function }

/-- A function `f` with `parts`, in a program with an extern function `ext` and an undefined weak
one `wk`, and `syms` more. -/
def fnProgram (cfg : FrameConfig) (parts : List Frame.FnPart) (syms : List Symbol := []) :
    Except String AArch64Asm.Program := do
  let items ← Frame.function cfg "f" parts
  return { sections := [{ name := .text, items := items ++ [Item.label ".Lf_end"] }],
           symbols := [fSym, extFn, weakFn] ++ syms }

def cms : List CodeModel := [.nonPic, .pie, .pic]

/-- `Frame.function` accepts `parts`, and `check` the program, under every code model. -/
def accepted (cfg : FrameConfig) (parts : CodeModel → List Frame.FnPart)
    (syms : List Symbol := []) : Bool :=
  cms.all fun cm => match fnProgram cfg (parts cm) syms with
    | .ok p => ((AArch64Asm.check { codeModel := cm } p) matches .ok _)
    | .error _ => false

/-- `Frame.function` refuses `parts`. -/
def refused (cfg : FrameConfig) (parts : List Frame.FnPart) : Bool :=
  match Frame.function cfg "f" parts with
  | .ok _ => false
  | .error _ => true

/-- A body that calls `ext` and the undefined weak `wk` (`CodeModel.call`), returns early when
`x0` is 0, and loops on a `.L` label. -/
def callerBody (cm : CodeModel) : List Frame.FnPart :=
  [code (CodeModel.call cm false "ext" ".Lc1" ++ CodeModel.call cm true "wk" ".Lc2"),
   code [ins (.CBNZ (xr .X0) (lbl ".Lgo"))], .earlyReturn,
   code [.label ".Lgo", ins (.SUB_e (.low (.reg .X0) .W64) (.low (.reg .X0) .W64)
     (.imm { imm := .int64 1, shift := .S0 })), ins (.CBNZ (xr .X0) (lbl ".Lgo")), nop]]

/-- A leaf body: an early return and a branch to a `.L` label. -/
def leafBody : List Frame.FnPart :=
  [code [ins (.CBZ (xr .X0) (lbl ".Ldone"))], .earlyReturn,
   code [ins (.B_cond .EQ (lbl ".Ldone")), ins (.TBZ (xr .X1) 3 (lbl ".Ldone")),
     ins (.B (lbl ".Ldone")), .label ".Ldone", nop]]

/-- Configurations of every shape, leaf and not. -/
def shapeCfgs : List FrameConfig :=
  [{ leaf := true }, leafLocal, leafSaves, leafVa, fpBody, callerLocal, caller, twoFp, twoBig,
   outOnly, outLocal, big, realVa, realigned32, realignedPage, va 1, va 8, vaStack 16]

#guard [Shape.empty, .noRecord, .onePush, .twoStep, .realigned].all fun sh =>
  shapeCfgs.any (·.shape == sh)

-- Every shape's function passes `check` under every code model: a non-leaf one with calls
-- through `CodeModel.call`, an early return and a loop; a leaf one (only those without a
-- record are leaves here) with an early return and branches.
#guard shapeCfgs.all fun cfg =>
  if cfg.leaf then accepted cfg fun _ => leafBody
  else accepted cfg callerBody
-- A leaf with a frame pointer (a record, but still a leaf: no calls).
#guard accepted { leaf := true, framePointer := true, slots := [{ size := 24 }] } fun _ => leafBody
-- An empty body.
#guard shapeCfgs.all fun cfg => accepted cfg fun _ => []

-- A configuration `FrameConfig.check` refuses is refused.
#guard refused { dynamic := true, slots := [{ size := 32, log2Align := 5 }] } []
#guard refused { leaf := true, alloca := true } []

/-! ### `FnPart.ok`: the refusals -/

-- Calls in a leaf: `bl`, `blr`, and `CodeModel.call`'s sequences, both kinds.
#guard refused { leaf := true } [code [ins (.BL (lbl "ext"))]]
#guard refused { leaf := true } [code [ins (.BLR (xr .X9))]]
#guard refused { leaf := true, framePointer := true } [code [ins (.BL (lbl "ext"))]]
#guard cms.all fun cm =>
  refused { leaf := true } [code (CodeModel.call cm false "ext" ".Lc")] &&
  refused { leaf := true } [code (CodeModel.call cm true "wk" ".Lc")]
-- … which a non-leaf accepts.
#guard !refused {} [code [ins (.BL (lbl "ext")), ins (.BLR (xr .X9))]]

/-- Every direct branch form, to `t`. -/
def branches (t : ConstExpr) : List Kraken.AArch64.Directive :=
  [ins (.B t), ins (.B_cond .NE t), ins (.CBZ (xr .X0) t), ins (.CBNZ (xr .X0) t),
   ins (.TBZ (xr .X0) 1 t), ins (.TBNZ (xr .X0) 63 t)]

-- To a label outside the body (for every branch form, leaf or not).
#guard [({ leaf := true } : FrameConfig), {}].all fun cfg => (branches (lbl ".Lout")).all fun b =>
  refused cfg [code [b, .label ".Lin"]]
-- With an addend, a literal displacement, or relative to `.`.
#guard (branches (.add (lbl ".Lin") (.int64 4))).all fun b => refused {} [code [b, .label ".Lin"]]
#guard (branches (.sub (lbl ".Lin") (.int64 4))).all fun b => refused {} [code [b, .label ".Lin"]]
#guard (branches (.int64 8)).all fun b => refused {} [code [b, .label ".Lin"]]
#guard (branches (.sub (lbl ".Lin") .after_current_instruction)).all fun b =>
  refused {} [code [b, .label ".Lin"]]
#guard (branches .after_current_instruction).all fun b => refused {} [code [b]]
-- To a label of the body that is not a `.L` label: a plain name, a `.globl` one, a `.weak` one
-- and a `.hidden` `.weak` one (the program's symbol table does not make any of them
-- acceptable); and the same branches to a `.L` label, accepted.
def bodyNames : List Symbol :=
  [{ name := "gl", type := .function, definition := some (.atLabel (.bytes 4)) },
   { name := "wd", binding := .weak, type := .function, definition := some (.atLabel (.bytes 4)) },
   { name := "hwd", binding := .weak, visibility := .hidden, type := .function,
     definition := some (.atLabel (.bytes 4)) }]
#guard ["plain", "gl", "wd", "hwd"].all fun l => (branches (lbl l)).all fun b =>
  refused {} [code [b, .label l, nop]] && refused { leaf := true } [code [b, .label l, nop]]
#guard (fnProgram {} [code [ins (.B (lbl "gl")), .label "gl", nop]] bodyNames) matches .error _
#guard (branches (lbl ".Lok")).all fun b =>
  accepted {} (fun _ => [code [b, .label ".Lok", nop]]) &&
  accepted { leaf := true } (fun _ => [code [b, .label ".Lok", nop]])
-- The target may be defined in another part of the body.
#guard accepted {} fun _ => [code [ins (.B (lbl ".Lnext"))], .earlyReturn, code [.label ".Lnext"]]
-- Returns and register branches.
#guard refused {} [code [ins (.RET (xr .X30))]]
#guard refused { leaf := true } [code [ins (.RET (xr .X0))]]
#guard refused {} [code [ins (.BR (xr .X16))]]
#guard refused {} [code [ins (.RETA .A)]] && refused {} [code [ins (.RETA .B)]]
-- Data in a code part: `.4byte 0xd65f03c0` (`ret` on hardware), raw bytes (as `.inst`,
-- `.ascii` or `.zero` would give), and every other word width. A code part is a `Fragment`, a
-- list of Kraken directives: it has no section switch and none of the core's `.zero`, `.fill`
-- or `.align` items to refuse.
#guard refused { leaf := true } [code [.word 4 (.int64 0xd65f03c0)]]
#guard refused { leaf := true } [code [.byteArray ⟨#[0xc0, 0x03, 0x5f, 0xd6]⟩]]
#guard refused {} [code [.byteArray ⟨#[0x61, 0x62, 0x00]⟩]]
#guard [1, 2, 4, 8].all fun n => refused {} [code [.word n (.int64 0)]] &&
  refused {} [code [.word n (lbl ".Lx"), .label ".Lx"]]
-- `earlyReturn` itself contains a `ret`, which is the generated one: accepted.
#guard !refused { leaf := true } [.earlyReturn, .earlyReturn]

/-! ### The CFI rows, against a symbolic execution -/

/-- A symbolic value: the entry value of register `r`, `E + o` (the entry `sp` `E`), `B + o`
(the realigned body base `B`, unknown), a number, or anything. -/
inductive V where
  | entry (r : Nat)
  | ptr (o : Int)
  | rel (o : Int)
  | num (n : Int)
  | junk
  deriving BEq, Repr, Inhabited

def V.add : V → Int → V
  | .ptr o, d => .ptr (o + d)
  | .rel o, d => .rel (o + d)
  | .num n, d => .num (n + d)
  | _, _ => .junk

/-- The registers `x0`–`x30`, in number order. -/
def xregs : List XReg := [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12,
  .X13, .X14, .X15, .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28,
  .X29, .X30]
def num (r : XReg) : Nat := xregs.idxOf r

/-- The state: `sp`, `x0`–`x30`, and the 8-byte words stored at `E + o`. -/
structure St where
  sp : V := .ptr 0
  regs : Array V := (Array.range 31).map (V.entry ·)
  mem : List (Int × V) := []
  /-- Each realignment `and sp, x16, #m` run, as `(o, m)` with `x16 = E + o`. -/
  realigns : List (Int × Int) := []
  /-- The address of each probe `ldr xzr, [sp, #o]` run, `E + o` or `B + o`. -/
  probes : List V := []
  deriving Inhabited

def St.get (s : St) (r : XReg) : V := s.regs.getD (num r) .junk
def St.set (s : St) (r : XReg) (v : V) : St := { s with regs := s.regs.set! (num r) v }
def St.load (s : St) (o : Int) : V := (s.mem.lookup o).getD .junk
def St.store (s : St) (o : Int) (v : V) : St := { s with mem := (o, v) :: s.mem.filter (·.1 != o) }

def readSp (s : St) : RegOrSp .W64 → V
  | .low .SP _ => s.sp
  | .low (.reg r) _ => s.get r
def writeSp (s : St) (v : V) : RegOrSp .W64 → St
  | .low .SP _ => { s with sp := v }
  | .low (.reg r) _ => s.set r v
def readZr (s : St) : RegOrZr .W64 → V
  | .low .XZR _ => .num 0
  | .low (.reg r) _ => s.get r

def immOf : ConstExpr → Option Int
  | .int64 i => some i.toInt
  | _ => none

/-- The second operand of `add`/`sub`: an immediate, or `x16, uxtx`. -/
def operand (s : St) : ExtOrImmReg → Except String Int
  | .imm { imm, shift } => match immOf imm with
    | some n => return if shift == .S12 then n * 4096 else n
    | none => throw "a symbolic immediate"
  | .ext { reg := ⟨.W64, r⟩, ext := { type := .UXTX, amount := .E0 } } =>
    match readZr s r with
    | .num n => return n
    | _ => throw "an extended-register operand that is not a known number"
  | _ => throw "an unexpected extended-register operand"

/-- The address `E + o` of `[sp, #off]` and the `sp` after the access. -/
def spAccess (s : St) (a : AddrExpr) : Except String (Int × V) := do
  let .ptr b := s.sp | throw "an sp-based access with sp not a known offset from E"
  match a with
  | { base := .low .SP _, off := .imm { imm, index } } =>
    let some o := immOf imm | throw "a symbolic offset"
    match index with
    | none => return (b + o, s.sp)
    | some .Pre => return (b + o, .ptr (b + o))
    | some .Post => return (b, .ptr (b + o))
  | _ => throw "a memory access not based on sp"

def movk (n : Int) (v s : Nat) : Int :=
  let m := n.toNat
  let cleared := m - (m / 2 ^ s % 2 ^ 16) * 2 ^ s
  (cleared + v * 2 ^ s : Nat)

def shiftOf : MovShift .W64 → Nat
  | .LSL0 => 0 | .LSL16 => 16 | .LSL32 => 32 | .LSL48 => 48

/-- Run one directive of the frame code. -/
def exec (s : St) : Kraken.AArch64.Directive → Except String St
  | .label _ => return s
  | .instr ⟨.W64, op⟩ => match op with
    | .SUB_e d a b => do return writeSp s ((readSp s a).add (-(← operand s b))) d
    | .ADD_e d a b => do return writeSp s ((readSp s a).add (← operand s b)) d
    | .MOVZ (.low (.reg r) _) (.int64 v) sh =>
      return s.set r (.num (v.toInt.toNat * 2 ^ shiftOf sh))
    | .MOVK (.low (.reg r) _) (.int64 v) sh => match s.get r with
      | .num n => return s.set r (.num (movk n v.toInt.toNat (shiftOf sh)))
      | _ => throw "movk of an unknown register"
    | .AND_i (.low .SP _) (.low (.reg r) _) (.int64 m) => match s.get r with
      | .ptr o => return { s with sp := .rel 0, realigns := s.realigns ++ [(o, m.toInt)] }
      | _ => throw "the realignment of a register that is not a known offset from E"
    | .STP a b addr => do
      let (o, sp) ← spAccess s addr
      return { (s.store o (readZr s a)).store (o + 8) (readZr s b) with sp }
    | .STR a addr => do
      let (o, sp) ← spAccess s addr
      return { s.store o (readZr s a) with sp }
    | .LDP (.low (.reg a) _) (.low (.reg b) _) addr => do
      let (o, sp) ← spAccess s addr
      return { (s.set a (s.load o)).set b (s.load (o + 8)) with sp }
    | .LDR (.low (.reg a) _) (.addr addr) => do
      let (o, sp) ← spAccess s addr
      return { s.set a (s.load o) with sp }
    | .LDR (.low .XZR _) (.addr { base := .low .SP _, off := .imm { imm, index := none } }) =>
      match immOf imm with
      | some o => return { s with probes := s.probes ++ [s.sp.add o] }
      | none => throw "a symbolic probe offset"
    | .RET _ => return s
    | _ => throw s!"an unexpected instruction: {Kraken.AArch64.Print.directive (.instr ⟨.W64, op⟩)}"
  | d => throw s!"an unexpected directive: {Kraken.AArch64.Print.directive d}"

def aligned16 : V → Bool
  | .ptr o | .rel o => o % 16 == 0
  | _ => false

/-- `E + off` is below `sp`. -/
def belowSp (s : St) (off : Int) : Bool :=
  match s.sp with
  | .ptr o => decide (off < o)
  | _ => false

/-- The row's rules hold in `s`: the CFA rule gives `E`, each register with a rule has its entry
value at `CFA + off`, at or above `sp` (memory below `sp` is not the frame's: a signal handler
may overwrite it), every other one of `x19`–`x30` holds its entry value; and `sp` is 16-byte
aligned. -/
def rowProblems (row : Row) (s : St) : List String :=
  let base := if row.cfaReg == dwarfSp then some s.sp
    else if row.cfaReg == dwarfFp then some (s.get .X29) else none
  (match base with
    | some (.ptr o) => if o + row.cfaOff == 0 then [] else [s!"the CFA is E + {o + row.cfaOff}"]
    | _ => [s!"the CFA rule {row.cfaReg} + {row.cfaOff} does not give E"]) ++
  (if aligned16 s.sp then [] else ["sp is not 16-byte aligned"]) ++
  (row.saved.filterMap fun (r, _) => if 19 ≤ r && r ≤ 30 then none else some s!"a rule for {r}") ++
  ((List.range 12).map (· + 19)).filterMap fun r =>
    match row.saved.lookup r with
    | some off =>
      if !(s.load off == .entry r) then some s!"x{r} is not at CFA{off}"
      else if belowSp s off then
        some s!"x{r}'s rule CFA{off} is below sp"
      else none
    | none => if s.get (xregs.getD r .X0) == .entry r then none
      else some s!"x{r} (no rule) does not hold its entry value"

/-- Run `prog` from `s`, calling `visit j u` before each directive `j` run (in state `u`): past
each directive but a taken `cbnz`, which goes to its label. The final state, at the end. -/
def runFrom (prog : List Kraken.AArch64.Directive) (s : St)
    (visit : Nat → St → Except String Unit) : Except String St := do
  let mut s := s
  let mut j := 0
  for _ in [0:fuel] do
    if h : j < prog.length then
      visit j s
      match prog[j] with
      | .instr ⟨.W64, .CBNZ r (.label l)⟩ => match readZr s r with
        | .num 0 => j := j + 1
        | .num _ => match prog.idxOf? (.label l) with
          | some k => j := k
          | none => throw s!"a branch to {l}, not in the code"
        | _ => throw "a cbnz of a register that is not a known number"
      | d => s ← exec s d; j := j + 1
    else return s
  throw "the code did not end"
where
  /-- At most this many directives are run: the largest probe loop runs `2 ^ 12` pages. -/
  fuel : Nat := 2 ^ 16

/-- Run a fragment from `s`, with the rows from `init`, checking the rows before every directive
run and, unless the fragment ends in a `ret` that leaves the function in the middle of it
(`atEnd := false`: the row there is for the code after the early epilogue), at the end. -/
def runChecked (init : Row) (f : AArch64Asm.Fragment) (s : St) (atEnd : Bool := true) :
    Except String (St × Row) := do
  let n := f.prog.length
  let rows ← CfiRows.interp aCie init f.cfi n
  let check (j : Nat) (u : St) : Except String Unit :=
    match rowProblems rows[j]! u with
    | [] => pure ()
    | p :: _ => throw s!"before directive {j}: {p}"
  let s ← runFrom f.prog s check
  if atEnd then check n s
  return (s, rows[n]!)
where
  /-- The AArch64 CIE: CFA = `sp + 0`, every register unchanged. -/
  aCie : Row := { cfaReg := dwarfSp, cfaOff := 0 }

def aCie : Row := runChecked.aCie

/-- The registers whose value differs between `a` and `b`. -/
def changed (a b : St) : List XReg := xregs.filter fun r => !(a.get r == b.get r)

/-- Representative 16-aligned entry `sp`s: one of each residue modulo a page (`2 ^ 12`, the
largest slot alignment), above any frame. -/
def entries : List Nat := (List.range 256).map fun j => 2 ^ 40 + 16 * j

/-- `and` of `x` with the 64-bit pattern of `m`. -/
def andMask (x : Nat) (m : Int) : Nat := x &&& (m % 2 ^ 64).toNat

/-- The prologue `en` of `cfg`, checked: its rows, and its effect as `Geometry` predicts (the
record, the saved registers and the general-purpose save area at their slots, `sp` at `B`,
`x29` at `E − fpToCfa`, the CFA `cfaAt`, memory written only in `[E − N, E)`, only its clobbers
changed). In a
realigned frame, its one `and sp, x16, #m`, evaluated at every representative entry `sp` `E`
(`entries`) with `x16 = E + o` as executed, gives `Geometry.bodyFromE E`. -/
def enterProblems (cfg : FrameConfig) (en : AArch64Asm.Fragment) :
    Except String (St × Row) := do
  let g := geometry cfg
  let (s, bodyRow) ← runChecked aCie en {}
  -- As `Geometry` predicts.
  unless s.sp == (if g.shape == .realigned then .rel 0 else .ptr (-(g.N : Int))) do
    throw "sp in the body"
  if g.shape == .realigned then
    let [(o, m)] := s.realigns | throw "not exactly one realignment"
    unless entries.all fun E => andMask (E + o).toNat m == g.bodyFromE E do
      throw "the realigned sp is not Geometry.bodyFromE"
  else unless s.realigns.isEmpty do throw "a realignment in a frame that is not realigned"
  let cfa := g.cfaAt g.prologue.length
  unless bodyRow.cfaReg == cfa.reg && bodyRow.cfaOff == cfa.offset do throw "the body's CFA"
  for (r, k) in g.saveSlots do
    unless s.load (-(k : Int)) == .entry r.dwarf do throw s!"{r.name} not at E - {k}"
  if let some r := g.recordFromE then
    unless s.load (-(r : Int)) == .entry 29 && s.load (-(r : Int) + 8) == .entry 30 do
      throw "the record"
  for i in List.range (g.gpFromE / 8) do
    unless s.load (-(g.gpSlot i : Int)) == .entry (8 - g.gpFromE / 8 + i) do
      throw s!"the general-purpose save area, {i}"
  if let some f := g.fpToCfa then
    unless s.get .X29 == .ptr (-(f : Int)) do throw "x29 in the body"
  unless s.mem.all fun (o, _) => -(g.N : Int) ≤ o && o < 0 do throw "a write outside the frame"
  unless s.probes.all fun | .ptr o => -(g.N : Int) ≤ o && o < 0 | .rel o => 0 ≤ o | _ => false do
    throw "a probe outside the frame"
  unless (changed {} s).all (en.clobbers.xregs.contains ·) do throw "the prologue's clobbers"
  return (s, bodyRow)

/-- **`sp` is at `E` only at the code's ends**: before each directive of `prog` run from `s`,
`sp` is the entry `sp` exactly when `atE j` says so. In a frame with a record, a recursive
activation, entered at the caller's `B`, is at that `sp` only at its entry and at its epilogues'
`ret`s, the instructions whose row is the CIE's (`Frame.cieIdx`, `rowClasses`), where
`Frame.OwnState` exempts a state that unwinds there to the call site (`Frame.NestedAt`). -/
def spAtE (prog : List Kraken.AArch64.Directive) (s : St) (atE : Nat → Bool) :
    Except String Unit := do
  let _ ← runFrom prog s fun j u => do
    unless (u.sp == .ptr 0) == atE j do throw s!"sp at E before directive {j}: {atE j}"
  pure ()

/-- An item as text, for comparing emitted items: instructions printed, labels and CFI named. -/
def itemKey : AArch64Asm.Item → String
  | .kraken (.instr i) => Kraken.AArch64.Print.instr i
  | .kraken (.label l) => s!"{l}:"
  | .cfi c => VerifiedAsm.Print.cfi c
  | _ => "other"

/-- The signing state (`.cfi_negate_ra_state`) in `Frame.rowAt` and `CfiRows.interp` agree,
through remember and restore: before directives 0–4, unsigned, signed, signed, unsigned (the
toggle after remembering), signed again (restored). No generated frame toggles it before
milestone 21's PAC step, so this hand-made list is the comparison's only toggle. -/
def raStateRows : Except String Unit := do
  let cfi : List (Nat × CfiDirective) :=
    [(1, .negateRaState), (2, .rememberState), (3, .negateRaState), (4, .restoreState)]
  let rows ← CfiRows.interp aCie aCie cfi 4
  unless (rows.toList.map (·.raSigned)) == [false, true, true, false, true] do
    throw "CfiRows.interp's signing states"
  unless ((List.range 5).map fun j => (Frame.rowAt cfi j).raSigned) ==
      [false, true, true, false, true] do
    throw "Frame.rowAt's signing states"

#guard raStateRows matches .ok ()

/-- A body with an early return, for `rowClasses`. -/
def rowParts : List Frame.FnPart :=
  [.code { prog := [nop] }, .earlyReturn, .code { prog := [.label ".Lrow", nop] }]

/-- **The contract's unwind rows are the emitted ones**: `Frame.fnFrag` is the function
`Frame.function` emits (its label and `.cfi_startproc`/`.cfi_endproc` aside), `Frame.rowAt` on
its CFI is `CfiRows.interp`'s row (the one `runChecked` checks the meaning of) before every
directive, and the classes `FunctionContract` reads from them are: the body row (`bodyIdx`) at
the body's instructions and each epilogue's first (and prologue and epilogue instructions the
row has not changed at yet, where `runChecked` checks it); and in a frame with a record, the CIE row and not the body's (`cieIdx`) exactly at
the entry and the two `ret`s, the instructions where `spAtE` finds `sp` at `E`. -/
def rowClasses (c : Frame.CheckedFrameConfig) : Except String Unit := do
  let g := geometry c.cfg
  let f := Frame.fnFrag c rowParts (probeLabel "f")
  let items ← Frame.function c.cfg "f" rowParts
  let expect : List AArch64Asm.Item :=
    [Item.kraken (A := aarch64) (.label "f"), .cfi .startproc] ++ f.items ++ [.cfi .endproc]
  unless items.map itemKey == expect.map itemKey do
    throw "fnFrag is not the emitted function"
  unless f.prog == Frame.fnProg c "f" rowParts do throw "fnFrag's code"
  let n := f.prog.length
  let rows ← CfiRows.interp aCie aCie f.cfi n
  let b := f.cfiBuckets
  let fr := Frame.fnRows c rowParts
  for j in [0:n+1] do
    let r := Frame.rowAt f.cfi j
    unless rows[j]!.cfaReg == r.cfaReg && rows[j]!.cfaOff == r.cfaOff &&
        rows[j]!.saved == r.saved && rows[j]!.raSigned == r.raSigned do
      throw s!"Frame.rowAt and CfiRows.interp differ before directive {j}"
    -- The one pass's buckets are the positions' directives, so its rows are `rowAt`'s
    -- (`rowsScan_getElem`).
    unless (b[j]?.getD []) == Frame.cfiAtPos f.cfi j do throw s!"the CFI bucket at {j}"
    if j < n then
      unless fr[j]? == some r do throw s!"Frame.fnRows differs from Frame.rowAt at {j}"
  let k := (Frame.enter c).prog.length
  let e := (Frame.epilogue c (last := false)).prog.length
  let body := [k, k + 1, k + e + 2, k + e + 3]
  let bi := Frame.bodyIdx c rowParts
  -- Prologue and epilogue instructions where the row has not changed yet (the general-purpose
  -- save area's stores, `sp` adjustments under an `x29`-based CFA) have the body's row too;
  -- `runChecked` checks what it means there.
  unless body.all bi.contains &&
      bi.all (fun j => body.contains j || j < k || (k + 1 < j && j < k + e) || k + e + 3 < j) do
    throw s!"the body-row instructions: {bi}, with {body}"
  if g.recordFromE.isSome then
    let cie := [0, k + e, n - 1]
    unless Frame.cieIdx c rowParts == cie do
      throw s!"the CIE-row instructions: {Frame.cieIdx c rowParts}, not {cie}"

/-- The frame code of `cfg`, checked: the prologue (`enterProblems`); then, after a body that
clobbers every saved register (and `x29` without a frame pointer, `x30` with a record), the
epilogue's rows, every register restored, `sp` back at `E`, no memory written, only its clobbers
changed; and an early epilogue's rows end as the body's. -/
def frameProblems (cfg : FrameConfig) : Except String Unit := do
  let c ← cfg.checked
  let g := geometry cfg
  let (s, bodyRow) ← enterProblems cfg (Frame.enter c)
  -- The body clobbers what it may.
  let clob := g.saveSlots.map (·.1.xreg) ++
    (if g.recordFromE.isSome then [.X30] else []) ++
    (if g.recordFromE.isSome && g.fpToCfa.isNone then [.X29] else []) ++ [.X16, .X0, .X9]
  let b := clob.foldl (fun s r => s.set r .junk) s
  let ep := Frame.epilogue c
  let (t, endRow) ← runChecked bodyRow ep b
  unless t.sp == .ptr 0 do throw "sp after the epilogue"
  unless endRow.cfaReg == dwarfSp && endRow.cfaOff == 0 && endRow.saved.isEmpty do
    throw "the row after the epilogue"
  unless ((List.range 12).map (· + 19)).all fun r => t.get (xregs.getD r .X0) == .entry r do
    throw "a register not restored"
  unless t.mem.length == b.mem.length && t.mem.all (b.mem.contains ·) do
    throw "the epilogue wrote memory"
  unless (changed b t).all (ep.clobbers.xregs.contains ·) do throw "the epilogue's clobbers"
  let early := Frame.epilogue c (last := false)
  let (_, afterRow) ← runChecked bodyRow early b (atEnd := false)
  unless afterRow.same bodyRow do throw "the rows after an early epilogue"
  -- With a record (every frame that may call, so may recurse), `sp` is at `E` at the
  -- prologue's entry only, and in each epilogue at its `ret` only. (A large `noRecord` leaf
  -- frame computes its adjustment in `x16` first.)
  let en := (Frame.enter c).prog
  if g.recordFromE.isSome then
    spAtE en {} (· == 0)
    spAtE ep.prog b (· + 1 == ep.prog.length)
    spAtE early.prog b (· + 1 == early.prog.length)
  rowClasses c

def frameOk (cfg : FrameConfig) : Bool := (frameProblems cfg) matches .ok _

-- The classification is linear in the function's size: the fragments are assembled in one pass
-- (`concat`), the CFI bucketed once and the rows carried forward (`fnRows`). A body with 8000
-- early returns (about 40000 directives) classifies in well under a second, the CIE row at the
-- entry and at every `ret`; assembling by `++`, or replaying the CFI per instruction, makes
-- this guard take minutes.
#guard match (FrameConfig.checked { framePointer := true, saved := [.x19] }) with
  | .ok c =>
    let parts := (List.range 8000).flatMap fun _ =>
      [Frame.FnPart.code { prog := [nop] }, .earlyReturn]
    (Frame.cieIdx c parts).length == 8002
  | .error _ => false

-- The early epilogue is built once for the function (`bodyFrags`). Its geometry is the
-- configuration's, so rebuilding it at every `earlyReturn` costs slots × early returns: with
-- 2000 slots and 2000 early returns the classification takes tens of milliseconds, against
-- over ten seconds rebuilding it.
def manySlots : FrameConfig :=
  { framePointer := true, saved := [.x19], slots := List.replicate 2000 ({ size := 8 } : SlotSpec) }

#guard match manySlots.checked with
  | .ok c =>
    let parts := (List.range 2000).flatMap fun _ =>
      [Frame.FnPart.code { prog := [nop] }, .earlyReturn]
    (Frame.cieIdx c parts).length == 2002
  | .error _ => false

/-- A layout of `W` at `0x10000`, four bytes per instruction. -/
@[instance_reducible]
def deepLayout (W : Code) : Kraken.Layout W where
  start := 0x10000
  instrSize _ := 4
  instrSize_pos _ := by decide

-- `OwnState`'s signed boundary takes a PAC algorithm; the frame below is unsigned, so none is
-- computed.
attribute [local instance] Kraken.AArch64.PACFunction.unimplemented

/-- **A deep body is classified, and its addresses decided, without exhausting the stack or
quadratic work**: a body of 300,000 one-instruction parts, which `Frame.function` emits, in a
frame with a frame pointer and in a leaf frame, and whose guard check (`guardCheck`, every pass a
fold) accepts it, and the same with every other part an early return; and `.Ldeep:` then
300,000 `dispatch` parts, each `br x0` declaring `.Ldeep` (`FnPart.brTargets`, a fold).
- Its rows and indices are computed in tail-recursive passes (`bodyFrags` is a `List.map`,
  `concat` and `rowsScan` loops, the indices read from the assembled fragment).
- Linked alone, `fnCode` membership is decided at the entry, at the final `ret` and past the end,
  and `OwnState` at the entry, at the `ret` and at a body instruction, for a nested state (`x30`
  the continuation, `x19`–`x29` the call site's) and for one whose `x30` differs. `fnCode` counts
  the assembled function, `atIdx` reads one table of the link's addresses (`idxAddrs`), and the
  link itself is one pass (`Kraken.Layout.apply` compiles to `VerifiedAsm.Layout.applyLinear`).

Run compiled by `lake exe tests`, on the main thread's stack, where a recursion per part
overflows. -/
def deepBodyFailures : List String :=
  let parts := List.replicate 300000 (Frame.FnPart.code { prog := [nop] })
  let mixed := (List.range 150000).flatMap fun _ =>
    [Frame.FnPart.code { prog := [nop] }, Frame.FnPart.earlyReturn]
  let dispatches := Frame.FnPart.code { prog := [.label ".Ldeep", nop] } ::
    List.replicate 300000
      (Frame.FnPart.dispatch { prog := [ins (.BR (xr .X0))] } [".Ldeep"])
  match (FrameConfig.checked { framePointer := true, saved := [.x19] }) with
  | .ok c =>
    let W := (Frame.fnFrag c parts).prog
    letI := deepLayout W
    let n := W.length
    let at_ (k : Nat) : Int64 := W.toExecutable.addrOf k
    let inFn := Frame.fnCode c parts W 0
    let inCie := Frame.cieCode c parts W 0
    let inSg := Frame.signedCode c parts W 0
    let ret' : Int64 := 0x9000
    let s : MachineData := { regs := { X19 := 0x1919, X29 := 0x7f00 } }
    let nested : MachineData := { s with regs := { s.regs with X30 := ret'.toUInt64 } }
    let other : MachineData := { s with regs := { s.regs with X30 := 0x9004 } }
    let own (d : MachineData) (k : Nat) : Bool :=
      decide (Frame.OwnState inFn inCie inSg s ret' ⟨d, at_ k⟩)
    let checks : List (Bool × String) :=
      [((Frame.function c.cfg "deep" parts) matches .ok _, "Frame.function refuses the deep body"),
       ((Frame.function { leaf := true } "deep" parts) matches .ok _,
        "Frame.function refuses the deep body in a leaf frame"),
       (Frame.guardCheck c "deep" mixed, "guardCheck refuses the deep body with early returns"),
       ((Frame.function c.cfg "deep" dispatches) matches .ok _,
        "Frame.function refuses the deep body of dispatch parts"),
       ((Frame.cieIdx c parts).length == 2, "cieIdx of the deep body"),
       ((Frame.bodyIdx c parts).length == 300001, "bodyIdx of the deep body"),
       (decide (inFn (at_ 0)), "fnCode at the entry"),
       (decide (inFn (at_ (n - 1))), "fnCode at the ret"),
       (!decide (inFn (at_ n)), "fnCode past the end"),
       (!own nested 0 && own other 0, "OwnState at the entry"),
       (!own nested (n - 1) && own other (n - 1), "OwnState at the ret"),
       (own nested 1000 && own other 1000, "OwnState in the body")]
    checks.filterMap fun (ok, msg) => if ok then none else some msg
  | .error e => [e]

#guard shapeCfgs.all frameOk
/-- A realigned frame with a body area over 2^24: its probe loop runs 4096 pages (the dedicated
long-loop fixture of the realigned shape, as `twoBig` is of `twoStep`; the generated
configurations below use shorter loops). -/
def realLong : FrameConfig :=
  { slots := [{ size := 16, purpose := .outgoingArgs }, { size := 0x1000010, log2Align := 7 }] }

#guard [twoFp, realLong, realVa, leafVa, fpBody, realignedEmpty].all frameOk

/-- Configurations of every shape: leaf or not, with or without a frame pointer, saving 0 to 10
registers (odd and even numbers), with slots of every `Adjust` class below 2^24, an outgoing
area, over-aligned slots up to a page, and NGRN 0, 1, 7 and 8 or no `Start`. The body areas of
64 KiB or more loop for 16 or 17 pages; the 4096-page loops (and the `movz`/`movk x16` class of
`Adjust` from 2^24) are the dedicated fixtures `twoBig` and `realLong`, run once each, not across
the 1000 configurations. -/
def generated : List FrameConfig := Id.run do
  let saves : List (List CalleeSaved) :=
    [[], [.x20], [.x19, .x28], [.x19, .x20, .x21], CalleeSaved.all]
  let slots : List (List SlotSpec) :=
    [[], [{ size := 8 }], [{ size := 8, purpose := .outgoingArgs }, { size := 24 }],
     [{ size := 40, log2Align := 5 }], [{ size := 4000 }], [{ size := 4096 * 3 + 16 }],
     [{ size := 70000, log2Align := 6 }], [{ size := 0x11230 }], [{ size := 8, log2Align := 12 }],
     [{ size := 16, purpose := .outgoingArgs }, { size := 0x10010, log2Align := 7 }]]
  let starts : List (Option Varargs.Start) :=
    [none, some ⟨0, 0⟩, some ⟨1, 8⟩, some ⟨7, 0⟩, some ⟨8, 0⟩]
  let mut out := #[]
  for leaf in [true, false] do
    for fp in [true, false] do
      for sv in saves do
        for sl in slots do
          for st in starts do
            out := out.push { leaf, framePointer := fp, saved := sv, slots := sl, start := st }
  return out.toList

#guard generated.length == 1000
#guard [Shape.empty, .noRecord, .onePush, .twoStep, .realigned].all fun sh =>
  generated.any (·.shape == sh)
#guard generated.all frameOk

/-! ### Every public frame fragment reports what its code writes

A syntactic scan of the destination operands, independent of the symbolic executor: the
registers each directive writes, and whether it writes `sp` (a destination `sp`, or the
writeback of a pre- or post-indexed access). -/

def spDest : RegOrSp .W64 → List XReg × Bool
  | .low .SP _ => ([], true)
  | .low (.reg r) _ => ([r], false)
def zrDest : RegOrZr .W64 → List XReg
  | .low .XZR _ => []
  | .low (.reg r) _ => [r]
def wb (a : AddrExpr) : Bool := match a.off with
  | .imm { index := some _, .. } => true
  | _ => false

/-- What a directive writes, or `none` for one the scan does not know. -/
def dests : Kraken.AArch64.Directive → Option (List XReg × Bool)
  | .label _ => some ([], false)
  | .instr ⟨.W64, op⟩ => match op with
    | .SUB_e d _ _ | .ADD_e d _ _ => some (spDest d)
    | .AND_i d _ _ => some (spDest d)
    | .MOVZ d _ _ | .MOVK d _ _ => some (zrDest d, false)
    | .STP _ _ a | .STR _ a => some ([], wb a)
    | .LDP a b addr => some (zrDest a ++ zrDest b, wb addr)
    | .LDR a (.addr addr) => some (zrDest a, wb addr)
    | .RET _ | .CBNZ _ _ => some ([], false)
    | _ => none
  | _ => none

/-- The fragment's clobbers include every register its code writes, and `sp` if it writes it. -/
def reportsWrites (f : AArch64Asm.Fragment) : Bool :=
  f.prog.all fun d => match dests d with
    | some (rs, sp) => rs.all (f.clobbers.xregs.contains ·) && (!sp || f.clobbers.sp)
    | none => false

/-- Every public fragment of `cfg`'s frame code: the saves, the general-purpose save area, the
reloads, each prologue and epilogue step, `enterFrag`, `leaveFrag`, `enter`, `leave`, both
epilogues, and the `Frame` wrappers. -/
def publicFrags (cfg : FrameConfig) : List AArch64Asm.Fragment :=
  let g := geometry cfg
  [g.saveProg, g.gpSaveProg, g.reloadProg, g.enterFrag, g.leaveFrag, g.enter, g.leave,
   g.epilogueFrag, g.epilogueFrag (last := false)] ++
  (g.prologue.zipIdx.map fun (s, k) => g.enterStep defaultProbeLabel k s) ++
  (g.epilogue.zipIdx.map fun (s, k) => g.leaveStep k s) ++
  match cfg.checked with
  | .ok c => [Frame.enter c, Frame.leave c, Frame.epilogue c, Frame.epilogue c (last := false)]
  | .error _ => []

#guard (shapeCfgs ++ generated).all fun cfg => (publicFrags cfg).all reportsWrites
-- The exact clobbers of the prologue and epilogue code are within the reported contracts.
#guard (shapeCfgs ++ generated).all fun cfg =>
  let g := geometry cfg
  g.enterFrag.clobbers.xregs.all (g.enterClobbers.xregs.contains ·) &&
  g.leaveFrag.clobbers.xregs.all (g.leaveClobbers.xregs.contains ·)
-- The scan catches empty clobbers (as the pieces had before): the prologue moves `sp`, and the
-- epilogue reloads the record.
#guard !reportsWrites { (geometry leafSaves).enterFrag with clobbers := {} } &&
  !reportsWrites { (geometry callerLocal).leaveFrag with clobbers := { sp := true } } &&
  !reportsWrites { (geometry realignedPage).enterFrag with clobbers := { sp := true } }

-- The checks catch a wrong row: a prologue whose `.cfi_offset` is off by 8, one without its
-- `.cfi_def_cfa`, and an epilogue without a `.cfi_restore`.
-- A mutation with an entry past the fragment's end cannot be built (`Fragment.cfi_le`), so it
-- is rejected, as the checker rejected such an entry before the bound existed.
def mutate (f : AArch64Asm.Fragment) (m : List (Nat × CfiDirective) → List (Nat × CfiDirective)) :
    Option AArch64Asm.Fragment :=
  if h : ∀ e ∈ m f.cfi, e.1 ≤ f.prog.length then some { f with cfi := m f.cfi, cfi_le := h }
  else none
def enterWith (cfg : FrameConfig) (m : List (Nat × CfiDirective) → List (Nat × CfiDirective)) :
    Bool := match mutate (Frame.enter (ck cfg)) m with
  | some f => ((runChecked aCie f {}) matches .ok _)
  | none => false
#guard enterWith twoFp id
#guard !enterWith twoFp (· ++ [(1000, .defCfaOffset 64)])
#guard !enterWith twoFp (·.map fun | (k, .offset 19 o) => (k, .offset 19 (o + 8)) | e => e)
#guard !enterWith twoFp (·.filter fun | (_, .defCfa ..) => false | _ => true)
#guard !enterWith realVa (·.filter fun | (_, .defCfa ..) => false | _ => true)
#guard !enterWith leafSaves
  (·.map fun | (k, .defCfaOffset o) => (k, .defCfaOffset (o + 16)) | e => e)
def leaveWith (cfg : FrameConfig) (m : List (Nat × CfiDirective) → List (Nat × CfiDirective)) :
    Bool := Id.run do
  let .ok (s, row) := runChecked aCie (Frame.enter (ck cfg)) {} | return false
  let b := (s.set .X19 .junk).set .X30 .junk
  let some f := mutate (Frame.epilogue (ck cfg)) m | return false
  return (runChecked row f b) matches .ok _
#guard leaveWith twoFp id
#guard !leaveWith twoFp (·.filter fun | (_, .restore 19) => false | _ => true)
#guard !leaveWith twoFp (·.filter fun | (_, .restore 30) => false | _ => true)

-- The realignment is evaluated: `realignedPage`'s mask `-4096` passes, and `-32` (which still
-- assembles) is caught, as is a wrong source offset.
def withAnd (f : AArch64Asm.Fragment) (g : Kraken.AArch64.Directive → Kraken.AArch64.Directive) :
    AArch64Asm.Fragment := f.mapProg g
def realignOk (cfg : FrameConfig) (g : Kraken.AArch64.Directive → Kraken.AArch64.Directive) :
    Bool := (enterProblems cfg (withAnd (Frame.enter (ck cfg)) g)) matches .ok _
#guard realignOk realignedPage id
#guard !realignOk realignedPage fun
  | .instr ⟨.W64, .AND_i d r _⟩ => ins (.AND_i d r (.int64 (-32)))
  | d => d
#guard !realignOk realignedPage fun
  | .instr ⟨.W64, .SUB_e (.low (.reg .X16) _) a (.imm _)⟩ =>
    ins (.SUB_e (.low (.reg .X16) .W64) a (.imm { imm := .int64 4096, shift := .S0 }))
  | d => d

/-! ### Many parts and early returns -/

-- 4000 parts, half of them early returns, in a frame of 20000 slots: the parts are flattened in
-- one pass, and the geometry and the early epilogue are built once.
def manyParts : List Frame.FnPart :=
  (List.range 2000).flatMap fun _ => [code [nop], .earlyReturn]
#guard match Frame.function many "f" manyParts with
  | .ok items =>
    let early := (Frame.epilogue (ck many) (last := false)).items.length
    items.length == 2 + (Frame.enter (ck many)).items.length + 2000 * (1 + early) +
      (Frame.epilogue (ck many)).items.length + 1
  | .error _ => false

-- A frame near the checker's limit (`N + realignMax < 2 ^ 31`): its prologue's loop probes
-- about `2 ^ 19` pages. `Frame.function` checks its boundary rows over the prologue's code, the
-- loop's pages from its ends (`Frame.proItems`), not once per page probed (2.5 s before, 3 ms).
def huge : FrameConfig := { slots := [{ size := 2 ^ 31 - 4096 }] }
#guard huge.N + huge.realignMax ≥ 2 ^ 31 - 8192 && huge.checked.isOk
#guard [none, some PacRet.adjacent, some PacRet.combined].all fun pr =>
  (Frame.function { huge with pacRet := pr } "huge_fn" [code [nop], .earlyReturn]).isOk

/-! ### Body CFI -/

-- Codex's example: a frame without a frame pointer whose body copies `sp` to `x29` and moves
-- the CFA to it. Its rows are right in the body, but the epilogue's reload of `x29` would then
-- move the CFA; `Frame.function` refuses any CFI directive in a code part.
def fpCopyFrag : AArch64Asm.Fragment :=
  { prog := [ins (.ADD_e (.low (.reg .X29) .W64) (.low .SP .W64)
      (.imm { imm := .int64 0, shift := .S0 }))],
    cfi := [(1, .defCfaRegister 29)] }
def fpCopy : Frame.FnPart := .code fpCopyFrag
#guard callerLocal.fp == false && refused callerLocal [fpCopy]
#guard refused callerLocal [code [nop], .earlyReturn, fpCopy]
-- Any CFI directive, even one that leaves the row as it is.
#guard [CfiDirective.defCfaOffset 32, .offset 19 (-8), .restore 19, .rememberState,
    .restoreState, .adjustCfaOffset 0].all fun d =>
  refused callerLocal [.code { prog := [nop], cfi := [(0, d)] }]
-- The same body without the CFI is accepted.
#guard !refused callerLocal [.code { fpCopyFrag with cfi := [], cfi_le := by simp }]

/-! ### CFI past a part's end -/

-- A CFI entry past the end of a part cannot be built (`Fragment.cfi_le`): `++` or `Frame.concat`
-- would put it before one of the next part's directives (issue #207: `[nop]` with
-- `.cfi_def_cfa_offset 64` at 2, then `[nop, nop]`, emitted it before the second part's second
-- `nop`). An entry at the end is meaningful: it is emitted after the last directive.
example : ¬∃ f : AArch64Asm.Fragment, f.prog = [nop] ∧ f.cfi = [(2, .defCfaOffset 64)] := by
  rintro ⟨f, hp, hc⟩
  have := f.cfi_le (2, .defCfaOffset 64) (by simp [hc])
  simp [hp] at this
-- `++` keeps each entry at its own position (`Fragment.cfiAt_append`), as `Frame.concat` does.
example (a b : AArch64Asm.Fragment) (k : Nat) : (a ++ b).cfiAt k =
    a.cfiAt k ++ if a.prog.length ≤ k then b.cfiAt (k - a.prog.length) else [] :=
  VerifiedAsm.Fragment.cfiAt_append a b k
def endCfiA : AArch64Asm.Fragment := { prog := [nop], cfi := [(1, .defCfaOffset 64)] }
def endCfiB : AArch64Asm.Fragment := { prog := [nop, nop] }
#guard (endCfiA ++ endCfiB).cfi == [(1, .defCfaOffset 64)] &&
  (Frame.concat [endCfiA, endCfiB]).cfi == [(1, .defCfaOffset 64)]

/-! ### TLS-descriptor call markers -/

-- A marker past the end of a part, or at its end, cannot be built (`Fragment.tlsdescCalls_lt`):
-- it would mark whatever directive comes next. Codex's examples (review round 4: past the end of
-- an empty part; review round 5: `[nop]` with a marker at 2, which `Frame.concat` or `++` with
-- `[nop, blr x1]` would have put on that part's `blr x1`).
example : ¬∃ f : AArch64Asm.Fragment, f.prog = [] ∧ f.tlsdescCalls = [(1, "t")] := by
  rintro ⟨f, hp, ht⟩
  have := f.tlsdescCalls_lt (1, "t") (by simp [ht])
  simp [hp] at this
example : ¬∃ f : AArch64Asm.Fragment, f.prog = [nop] ∧ f.tlsdescCalls = [(2, "tv")] := by
  rintro ⟨f, hp, ht⟩
  have := f.tlsdescCalls_lt (2, "tv") (by simp [ht])
  simp [hp] at this
example : ¬∃ f : AArch64Asm.Fragment, f.prog = [nop] ∧ f.tlsdescCalls = [(1, "t")] := by
  rintro ⟨f, hp, ht⟩
  have := f.tlsdescCalls_lt (1, "t") (by simp [ht])
  simp [hp] at this
-- `++` and `Frame.concat` keep each marker on its own directive (`Fragment.marks_append`), so a
-- marker on `a`'s `nop` still marks the `nop` after `b`'s `blr x1` is appended, and is refused.
example (a b : AArch64Asm.Fragment) : (a ++ b).marks = a.marks ++ b.marks :=
  VerifiedAsm.Fragment.marks_append a b
/-- Codex's `a` with its marker on its own `nop`, and `b`. -/
def staleA : AArch64Asm.Fragment := { prog := [nop], tlsdescCalls := [(0, "tv")] }
def staleB : AArch64Asm.Fragment := { prog := [nop, Emit.blr .X1] }
#guard (staleA ++ staleB).tlsdescCalls == [(0, "tv")] &&
  (Frame.concat [staleA, staleB]).tlsdescCalls == [(0, "tv")]
#guard refused callerLocal [.code (Frame.concat [staleA, staleB])] &&
  refused callerLocal [.code (staleA ++ staleB)] &&
  refused callerLocal [.code staleA, .code staleB]
-- A part of 16000 descriptor calls is checked in one pass over its directives (review round 5:
-- the lookup of each marker's directive walked the list).
#guard (Frame.FnPart.markProblem
  (Frame.concat (List.replicate 16000 ((Emit.descriptorSeq "tv" .X7).toFragment {})))).isNone
/-- A dispatch part (`br x9`) to `.La`, with a marker on its `br`, and the part defining `.La`. -/
def brMarked : List Frame.FnPart :=
  [.dispatch { prog := [ins (.BR (xr .X9))], tlsdescCalls := [(0, "t")] } [".La"],
   .code { prog := [.label ".La", nop] }]
#guard refused callerLocal brMarked
-- A marker must mark the descriptor call `blr x1`: not another instruction, not another `blr`,
-- and not a label, after which `as` would attach it to the next instruction, here the next part's
-- `blr x1` (Codex's example on #205, with a code part in place of the dynamic-area part).
#guard match Frame.function callerLocal "f" [.code { prog := [nop], tlsdescCalls := [(0, "t")] }]
    with
  | .error e => e == "Frame.function f: a TLS-descriptor call marker of t at position 0, " ++
      "which marks nop, not the descriptor call blr x1"
  | .ok _ => false
#guard refused callerLocal [.code { prog := [Emit.blr .X2], tlsdescCalls := [(0, "t")] }]
#guard refused callerLocal
  [.code { prog := [.label ".Ltail"], tlsdescCalls := [(0, "t")] }, .code { prog := [Emit.blr .X1] }]
-- A marker on the part's own `blr x1` is accepted and emitted just before it.
#guard match Frame.function callerLocal "f"
    [.code { prog := [Emit.blr .X1], tlsdescCalls := [(0, "t")] }] with
  | .ok its => (its.zip its.tail).any fun (a, b) =>
    (a matches .tlsdescCall "t") && VerifiedAsm.Print.item .text b == ["\tblr x1"]
  | .error _ => false

/-! ### Body writes that would break the row -/

def sp64 : RegOrSp .W64 := .low .SP .W64
def xs64 (r : XReg) : RegOrSp .W64 := .low (.reg r) .W64
def imm (n : Int) (hi : Bool := false) : ExtOrImmReg :=
  .imm { imm := .int64 (.ofInt n), shift := if hi then .S12 else .S0 }
/-- `[b, #o]`, `[b, #o]!` (`.Pre`) or `[b], #o` (`.Post`). -/
def at_ (b : RegOrSp .W64) (o : Int) (index : Option Index := none) : AddrExpr :=
  { base := b, off := .imm { imm := .int64 (.ofInt o), index } }
/-- `mov d, s` (`orr d, xzr, s`). -/
def movR (d s : XReg) : Kraken.AArch64.Directive :=
  ins (.ORR_s (xr d) (.low .XZR .W64) { reg := xr s, shift := .LSL, amount := 0 })

-- Codex's example: `sub sp, sp, #16` … `add sp, sp, #16` in a frame without a frame pointer.
-- The function would return normally, but an unwind in between computes the CFA 16 bytes low
-- (and, with a record, reads the return address from the wrong slot).
def spDip : List Frame.FnPart :=
  [code [ins (.SUB_e sp64 sp64 (imm 16)), nop, ins (.ADD_e sp64 sp64 (imm 16))]]
#guard callerLocal.fp == false && refused callerLocal spDip
#guard [leafSaves, callerLocal, fpBody, twoFp, twoBig, realVa, realignedPage].all
  (refused · spDip)
-- Every other way of writing `sp`: a pre- or post-indexed access (stores, loads, pairs), and
-- `sp` as the destination of `add`, `sub` (shifted), `and`, `orr` or `eor`.
#guard [ins (.STR (xr .X0) (at_ sp64 (-16) (some .Pre))),
    ins (.STR (xr .X0) (at_ sp64 16 (some .Post))),
    ins (.STP (xr .X0) (xr .X1) (at_ sp64 (-16) (some .Pre))),
    ins (.LDR (xr .X0) (.addr (at_ sp64 16 (some .Post)))),
    ins (.LDP (xr .X0) (xr .X1) (at_ sp64 16 (some .Post))),
    ins (.STRB (.low (.reg .X0) .W32) (at_ sp64 (-16) (some .Pre))),
    ins (.ADD_e sp64 (xs64 .X0) (imm 0)),
    ins (.SUB_e sp64 sp64 (imm 1 true)),
    ins (.AND_i sp64 (xr .X0) (.int64 (-16))),
    ins (.ORR_i sp64 (.low .XZR .W64) (.int64 16)),
    ins (.EOR_i sp64 (xr .X0) (.int64 16))].all fun d =>
  [leafSaves, callerLocal, fpBody].all (refused · [code [d]])
-- `x29` with a frame pointer (the CFA's base): `mov x29, x0`, `add x29, x29, #16`, a load into
-- it, and the writeback of an `x29`-based access.
def x29Writes : List Kraken.AArch64.Directive :=
  [movR .X29 .X0, ins (.ADD_e (xs64 .X29) (xs64 .X29) (imm 16)),
   ins (.LDR (xr .X29) (.addr (at_ sp64 8))),
   ins (.LDR (xr .X0) (.addr (at_ (xs64 .X29) 16 (some .Pre)))),
   ins (.STP (xr .X0) (xr .X1) (at_ (xs64 .X29) (-16) (some .Post)))]
#guard fpBody.fp && twoFp.fp && realignedPage.fp
#guard x29Writes.all fun d => [fpBody, twoFp, realignedPage].all (refused · [code [d]])
-- Without a record, `x29` and `x30` keep the caller's values (and `ret` uses `x30`).
#guard (geometry leafSaves).record == false &&
  [movR .X29 .X0, movR .X30 .X0, ins (.PACISP .A), ins (.AUTISP .B),
    ins (.LDP (xr .X29) (xr .X30) (.mk sp64 (.imm { imm := .int64 0, index := none })))].all
    fun d => refused leafSaves [code [d]]
-- A callee-saved register that is not saved has the same-value rule.
#guard refused callerLocal [code [movR .X19 .X0]] &&
  refused leafSaves [code [movR .X22 .X0]] && refused leafSaves [code [movR .X28 .X0]]

-- Accepted: the registers the row lets the body write (the saved ones; `x30` and, without a
-- frame pointer, `x29` with a record), `xzr` destinations, and accesses to the body's slots
-- relative to `sp` (or `x29`) without writeback.
#guard !refused leafSaves [code [movR .X19 .X0, movR .X20 .X0, movR .X21 .X0, movR .X9 .X0]]
#guard !refused callerLocal [code [movR .X29 .X0, movR .X30 .X0, ins (.PACISP .A)]]
#guard !refused twoFp [code [movR .X30 .X0, movR .X22 .X0]]
#guard !refused fpBody [code [ins (.SUBS_e (.low .XZR .W64) sp64 (imm 16))]]

/-- A body that stores to slot 0 relative to `sp`, and loads it back in several ways. -/
def slotBody (cfg : FrameConfig) : List Frame.FnPart :=
  let o : Int := cfg.bodyBase + cfg.slotOff 0
  [code [ins (.STR (xr .X0) (at_ sp64 o)), ins (.LDR (xr .X1) (.addr (at_ sp64 o))),
     ins (.LDUR (xr .X2) { base := sp64, imm := .int64 (.ofInt o) }),
     ins (.ADD_e (xs64 .X3) sp64 (imm o)), ins (.LDR (xr .X4) (.addr (at_ (xs64 .X3) 0)))],
   .earlyReturn,
   code [ins (.STP (xr .X0) (xr .X1) (at_ sp64 o)), ins (.STRB (.low (.reg .X0) .W32) (at_ sp64 o))]]
#guard [callerLocal, fpBody, twoFp, twoBig, realVa].all fun cfg =>
  accepted cfg fun _ => slotBody cfg
-- With a frame pointer, the body may also address its slots from `x29`.
#guard accepted fpBody fun _ => [code [ins (.LDR (xr .X0) (.addr (at_ (xs64 .X29) 16)))]]

/-! ### Direct calls into the function -/

def blTo (t : ConstExpr) : Kraken.AArch64.Directive := ins (.BL t)

-- Codex's example: in a non-leaf `twoStep` frame without a frame pointer, `bl .Lbody-4` calls
-- the prologue's last instruction with `sp` already lowered. Refused, as is any target that is
-- not exactly a label.
#guard outOnly.shape == .twoStep && outOnly.leaf == false && outOnly.fp == false
#guard [ConstExpr.sub (lbl ".Lbody") (.int64 4), .add (lbl ".Lbody") (.int64 4),
    .add (lbl "ext") (.int64 0), .int64 0, .before_current_instruction,
    .sub .after_current_instruction (.int64 8)].all fun t =>
  [outOnly, callerLocal, fpBody].all fun cfg => refused cfg [code [.label ".Lbody", blTo t, nop]]
-- A label of the body: `.L` ones (another part's too, and a `CodeModel.call` skip label), and
-- a non-`.L` one.
#guard [callerLocal, twoBig, twoFp].all fun cfg =>
  refused cfg [code [.label ".Lbody", nop, blTo (lbl ".Lbody")]] &&
  refused cfg [code [blTo (lbl ".Llater")], .earlyReturn, code [.label ".Llater", nop]] &&
  refused cfg [code (CodeModel.call .nonPic true "wk" ".Lc2"), code [blTo (lbl ".Lc2")]] &&
  refused cfg [code [.label "helper", nop], code [blTo (lbl "helper")]]
-- Accepted: a call to an external function, and a recursive call to the function's own entry
-- (`f`, the name `Frame.function` defines), under every code model.
#guard [callerLocal, twoBig, twoFp, fpBody, realVa].all fun cfg =>
  accepted cfg (fun _ => [code [blTo (lbl "ext")], .earlyReturn, code [blTo (lbl "f")]])

/-! ### The printed shapes (`tests/aarch64/printed.sh`) -/

/-- One function per shape configuration, each with its body (`callerBody` under `nonPic`, or
`leafBody`), as one program: `printed.sh` assembles it. -/
def framesProgram : AArch64Asm.Program :=
  let fns := (shapeCfgs ++ [twoFp, twoBig, realVa]).zipIdx.flatMap fun (cfg, i) =>
    let name := s!"frame{i}"
    let body := if cfg.leaf then leafBody else callerBody .nonPic
    -- Each function's labels made its own.
    let body := body.map fun
      | .code f => Frame.FnPart.code (f.mapProg (rename i))
      | .earlyReturn => .earlyReturn
      | .dispatch f ts => .dispatch (f.mapProg (rename i))
          (ts.map fun l => if Names.isLocalLabel l then s!"{l}_{i}" else l)
      | p => p
    match Frame.function cfg name body with
    | .ok items => items ++ [Item.label s!".L{name}_end"]
    | .error _ => []
  { sections := [{ name := .text, items := fns }],
    symbols := [extFn, weakFn] ++ ((shapeCfgs ++ [twoFp, twoBig, realVa]).zipIdx.map fun (_, i) =>
      { name := s!"frame{i}", type := .function,
        definition := some (.atLabel (.untilLabel s!".Lframe{i}_end")) }) }
where
  /-- `.L` labels suffixed with `i`. -/
  rename (i : Nat) : Kraken.AArch64.Directive → Kraken.AArch64.Directive
    | .label l => .label (if Names.isLocalLabel l then s!"{l}_{i}" else l)
    | .instr ⟨.W64, .B (.label l)⟩ => ins (.B (.label s!"{l}_{i}"))
    | .instr ⟨.W64, .B_cond c (.label l)⟩ => ins (.B_cond c (.label s!"{l}_{i}"))
    | .instr ⟨.W64, .CBZ r (.label l)⟩ => ins (.CBZ r (.label s!"{l}_{i}"))
    | .instr ⟨.W64, .CBNZ r (.label l)⟩ => ins (.CBNZ r (.label s!"{l}_{i}"))
    | .instr ⟨.W64, .TBZ r b (.label l)⟩ => ins (.TBZ r b (.label s!"{l}_{i}"))
    | d => d

#guard framesProgram.sections.all (·.items.length > 0)
#guard cms.all fun cm => (AArch64Asm.check { codeModel := cm } framesProgram) matches .ok _

/-! ### Stack probes (milestone 21, step 21.3) -/

-- The body area's descent at the boundaries: no probe below 1 KiB (the caller's guard), page
-- pieces each followed by a probe up to 64 KiB, the counted loop from 64 KiB on.
#guard descentSteps 1008 == [.down 1008]
#guard descentSteps 1024 == [.down 1024, .probe]
#guard descentSteps 4096 == [.down 4096, .probe]
#guard descentSteps 4112 == [.down 4096, .probe, .down 16, .probe]
#guard descentSteps 65520 ==
  ((List.replicate 15 [Step.down 4096, .probe]).flatten ++ [.down 4080, .probe])
#guard descentSteps 65536 == [.probeLoop 16]
#guard descentSteps 70000 == [.probeLoop 17, .down 368, .probe]
#guard descentSteps (2 ^ 31 - 16) == [.probeLoop (2 ^ 19 - 1), .down 4080, .probe]
-- A body area of 64 KiB or more forces a frame pointer, so a record, in a leaf too.
#guard ({ leaf := true, slots := [{ size := 0x10000 }] } : FrameConfig).fp &&
  !({ leaf := true, slots := [{ size := 0xfff0 }] } : FrameConfig).fp
-- So its body may not write `x29`.
#guard x29Writes.all fun d => [big, twoBig].all (refused · [code [d]])

-- The loop's label: `.Lprobe.` and the name when that is plain, else the name's UTF-8 bytes in
-- hex; always a plain name.
#guard probeLabel "f" == ".Lprobe.f" && probeLabel "a b" == ".Lprobe$612062"
#guard ["f", "a b", "g.h", "\"q\""].all fun n => Names.isPlain (probeLabel n)
-- The prefix is reserved: a function named with it, a body that defines a label with it, and a
-- call to one are refused.
#guard (Frame.function {} ".Lprobe.f" [code [nop]]) matches .error _
#guard refused {} [code [.label ".Lprobe.x", nop]] &&
  refused {} [.dispatch { prog := [ins (.BR (.low (.reg .X9) .W64))] } [".Lprobe"],
    code [.label ".Lprobe", nop]] &&
  refused {} [code [ins (.BL (lbl ".Lprobe.f"))]]
-- Two looping functions of one unit have different loop labels.
#guard match Frame.function big "f" [code [nop]], Frame.function big "g" [code [nop]] with
  | .ok a, .ok b =>
    let defs := fun (is : List AArch64Asm.Item) => is.filterMap fun
      | .kraken (.label l) => some l
      | _ => none
    defs a == ["f", ".Lprobe.f"] && defs b == ["g", ".Lprobe.g"]
  | _, _ => false

/-! ### The stack protector (step 21.7) -/

def chkGuard : Symbol := { name := "__stack_chk_guard", type := .object }
def chkFail : Symbol := { name := "__stack_chk_fail", type := .function }

/-- Protected configurations: each shape a protector allows (`twoStep` and `realigned`), a
leaf, a frame pointer, an outgoing area, a canary beyond `ldr`/`str`'s scaled range (32760),
and a body area of 64 KiB or more (the probe loop). -/
def protCfgs : List FrameConfig :=
  [{ stackProtector := true }, { leaf := true, stackProtector := true },
   { stackProtector := true, saved := [.x19, .x20], slots := [{ size := 24 }] },
   { framePointer := true, stackProtector := true, slots := [{ size := 8 }] },
   { stackProtector := true, slots := [{ size := 8, log2Align := 5 }] },
   { stackProtector := true, slots := [{ size := 8, purpose := .outgoingArgs }, { size := 8 }] },
   { stackProtector := true, slots := [{ size := 40000 }] },
   { leaf := true, stackProtector := true, slots := [{ size := 70000 }] }]

#guard [Shape.twoStep, .realigned].all fun sh => protCfgs.any (·.shape == sh)
#guard protCfgs.any (·.canaryOff ≤ scaledMax) && protCfgs.any (scaledMax < ·.canaryOff)

-- Every protected function passes `check` under every code model, with the guard and the
-- failure call extern.
#guard protCfgs.all fun cfg =>
  if cfg.leaf then accepted cfg (fun _ => leafBody) [chkGuard, chkFail]
  else accepted cfg callerBody [chkGuard, chkFail]
#guard protCfgs.all fun cfg => accepted cfg (fun _ => []) [chkGuard, chkFail]

/-- **The protected function is `fnFragSP`**: `Frame.function` emits its items (its label and
`.cfi_startproc`/`.cfi_endproc` aside), whose code is `fnProgSP`. The store follows the
prologue, each early exit and the final one starts with the canary check, whose every
directive, the inline failure call included, is under the body's unwind row. `Frame.rowAt`
agrees with `CfiRows.interp` before every directive. -/
def protProblems (cfg : FrameConfig) (parts : List Frame.FnPart) : Except String Unit := do
  let c ← cfg.checked
  let f := Frame.fnFragSP c "f" parts
  let items ← Frame.function cfg "f" parts
  let expect : List AArch64Asm.Item :=
    [Item.kraken (A := aarch64) (.label "f"), .cfi .startproc] ++ f.items ++ [.cfi .endproc]
  unless items.map itemKey == expect.map itemKey do throw "fnFragSP is not the emitted function"
  unless f.prog == Frame.fnProgSP c "f" parts do throw "fnFragSP's code"
  let k := (Frame.enter c).prog.length
  unless (f.prog.drop k).take (Frame.canaryStore c).prog.length ==
      canaryStoreProg cfg.canarySlot do
    throw "the store does not follow the prologue"
  let n := f.prog.length
  let rows ← CfiRows.interp aCie aCie f.cfi n
  for j in [0:n+1] do
    let r := Frame.rowAt f.cfi j
    unless rows[j]!.cfaReg == r.cfaReg && rows[j]!.cfaOff == r.cfaOff &&
        rows[j]!.saved == r.saved do
      throw s!"Frame.rowAt and CfiRows.interp differ before directive {j}"
  let br := Frame.bodyRow c
  let base := k + (Frame.canaryStore c).prog.length
  for (j, m) in (Frame.exitsSP c "f" parts).zipIdx do
    let check := canaryCheckProg cfg.canarySlot (okLabel "f" m)
    unless (f.prog.drop (base + j)).take check.length == check do
      throw s!"no canary check at exit {j}"
    unless (f.prog.drop (base + j + (canaryCmpProg cfg.canarySlot).length)).take 3 ==
        [beqOk (okLabel "f" m), failCall, .label (okLabel "f" m)] do
      throw s!"exit {j} does not skip its failure call"
    for i in [0:check.length] do
      unless Frame.rowAt f.cfi (base + j + i) == br do
        throw s!"the check of exit {j} is not under the body's row at {i}"
  unless (Frame.exitsSP c "f" parts).length ==
      parts.countP (· matches .earlyReturn) + 1 do
    throw "not one exit per early return and the end"

def protOk (cfg : FrameConfig) (parts : List Frame.FnPart) : Bool :=
  (protProblems cfg parts) matches .ok _

#guard protCfgs.all fun cfg => protOk cfg rowParts && protOk cfg [] &&
  protOk cfg [.earlyReturn, .earlyReturn, code [nop]]

/-- Protected dynamic configurations: one local, with a saved register and locals, with `alloca`, a
leaf, and one with a large outgoing area (marks beyond `stur`'s range). -/
def protDynCfgs : List FrameConfig :=
  [{ dynamic := true, stackProtector := true, slots := [{ size := 8 }] },
   { dynamic := true, stackProtector := true, saved := [.x19], slots := [{ size := 8 },
       { size := 24 }] },
   { dynamic := true, alloca := true, stackProtector := true, slots := [{ size := 16 }] },
   { dynamic := true, leaf := true, stackProtector := true, slots := [{ size := 8 }] },
   { dynamic := true, stackProtector := true,
     slots := [{ size := 5000, purpose := .outgoingArgs }, { size := 8 }] }]

#guard protDynCfgs.all (·.valid)

/-- A body with every dynamic-area part: a mark of the first local, two allocations, an early
return, a release; without the mark and the release with `alloca`, which refuses them. -/
def protDynParts (cfg : FrameConfig) : Except String (List Frame.FnPart) := do
  let a ← Frame.FnPart.dynAllocOf cfg (.reg .X0) .X1 ".La"
  let b ← Frame.FnPart.dynAllocOf cfg (.imm 5000) .X2 ".Lb"
  if cfg.alloca then return [a, .earlyReturn, b, code [nop]]
  let i := (cfg.slots.findIdx? (·.purpose != .outgoingArgs)).getD 0
  return [← Frame.FnPart.markOf cfg i, a, .earlyReturn, b, ← Frame.FnPart.releaseOf cfg i ".Lr",
    code [nop]]

/-- `protProblems` on the protected dynamic body. -/
def protDynOk (cfg : FrameConfig) : Bool :=
  match protDynParts cfg with
  | .ok ps => protOk cfg ps
  | .error _ => false

#guard protDynCfgs.all fun cfg => protOk cfg [] && protOk cfg rowParts &&
  protOk cfg [.earlyReturn, .earlyReturn, code [nop]] && protDynOk cfg
-- Every protected dynamic function passes `check` under every code model.
#guard protDynCfgs.all fun cfg =>
  if cfg.leaf then accepted cfg (fun _ => leafBody) [chkGuard, chkFail]
  else accepted cfg callerBody [chkGuard, chkFail]

-- The code, printed: in a dynamic frame the store and the check address the canary from
-- `x29`, `stur`/`ldur x17, [x29, #-8]`, and the check comes before the epilogue's
-- `add sp, x29, #0`.
#guard match Frame.function { dynamic := true, stackProtector := true } "f" [] with
  | .ok items => ["f:", "\t.cfi_startproc", "stp x29, x30, [sp, #-16]!",
    "\t.cfi_def_cfa_offset 16", "\t.cfi_offset 29, -16", "\t.cfi_offset 30, -8",
    "add x29, sp, #0", "\t.cfi_def_cfa 29, 16", "sub sp, sp, #16", "ldr xzr, [sp]",
    "adrp x16, :got:__stack_chk_guard", "ldr x16, [x16, :got_lo12:__stack_chk_guard]",
    "ldr x17, [x16]", "stur x17, [x29, #-8]", "movz x17, #0, lsl #0", "ldur x17, [x29, #-8]",
    "adrp x16, :got:__stack_chk_guard", "ldr x16, [x16, :got_lo12:__stack_chk_guard]",
    "ldr x16, [x16]", "subs xzr, x17, x16", "movz x16, #0, lsl #0", "movz x17, #0, lsl #0",
    "b.eq .Lssp_ok0.f", "bl __stack_chk_fail", ".Lssp_ok0.f:", "add sp, x29, #0",
    "\t.cfi_def_cfa 31, 16", "ldp x29, x30, [sp], #16", "\t.cfi_restore 30", "\t.cfi_restore 29",
    "\t.cfi_def_cfa_offset 0", "ret", "\t.cfi_endproc"] == items.map itemKey
  | .error _ => false
-- A dynamic part's label prefix whose labels are reserved: `.Lssp` makes `.Lssp_ok`.
#guard match Frame.FnPart.dynAllocOf { dynamic := true, stackProtector := true } (.reg .X0) .X1
    ".Lssp" with
  | .ok p => refused { dynamic := true, stackProtector := true } [p]
  | .error _ => false

-- The code, printed: the store, the check through `[sp, #co]` with its inline failure call, and
-- the final epilogue; beyond the scaled range, the canary's address in `x16`.
#guard match Frame.function { stackProtector := true, slots := [{ size := 8 }] } "f" [] with
  | .ok items => items.map itemKey == ["f:", "\t.cfi_startproc", "stp x29, x30, [sp, #-16]!",
    "\t.cfi_def_cfa_offset 16", "\t.cfi_offset 29, -16", "\t.cfi_offset 30, -8", "sub sp, sp, #16",
    "\t.cfi_def_cfa_offset 32", "adrp x16, :got:__stack_chk_guard",
    "ldr x16, [x16, :got_lo12:__stack_chk_guard]", "ldr x17, [x16]", "str x17, [sp, #8]",
    "movz x17, #0, lsl #0", "ldr x17, [sp, #8]", "adrp x16, :got:__stack_chk_guard",
    "ldr x16, [x16, :got_lo12:__stack_chk_guard]", "ldr x16, [x16]", "subs xzr, x17, x16",
    "movz x16, #0, lsl #0", "movz x17, #0, lsl #0", "b.eq .Lssp_ok0.f", "bl __stack_chk_fail",
    ".Lssp_ok0.f:",
    "add sp, sp, #16", "\t.cfi_def_cfa_offset 16", "ldp x29, x30, [sp], #16", "\t.cfi_restore 30",
    "\t.cfi_restore 29", "\t.cfi_def_cfa_offset 0", "ret", "\t.cfi_endproc"]
  | .error _ => false
#guard match Frame.function { stackProtector := true, slots := [{ size := 40000 }] } "f" [] with
  | .ok items =>
    let ks := items.map itemKey
    ks.contains "movz x16, #40008, lsl #0" && ks.contains "add x16, sp, x16, uxtx #0" &&
      ks.contains "str x17, [x16]" && ks.contains "ldr x17, [x16]"
  | .error _ => false

-- Branch relaxation never rewrites the protector's code: each check's `b.eq` reaches its label
-- 8 bytes on, even with an early return 1 MiB before the end (a `b.ne` to a shared failure
-- label there would be relaxed to `b.eq #8; b fail`).
#guard protCfgs.all fun cfg =>
  match fnProgram cfg [.earlyReturn, .earlyReturn, code [nop]] [chkGuard, chkFail] with
  | .ok p => (Layout.relaxFlags p).all (!·.2)
  | .error _ => false
#guard match fnProgram { stackProtector := true }
    [.earlyReturn, code (List.replicate 262144 nop)] [chkGuard, chkFail] with
  | .ok p => (Layout.relaxFlags p).all (!·.2)
  | .error _ => false
-- And when another branch of the section is relaxed, the checks still emit (a literal skip
-- `b.eq #8` would be refused there: `Error.relaxation`). The protector's code moves this body's
-- `tbz` from +32764 to beyond its 32 KiB reach; only the `tbz` is relaxed.
def relaxedBody : List Frame.FnPart :=
  [code [ins (.TBZ (xr .X0) 0 (lbl ".Ldone"))], .earlyReturn,
   code (List.replicate 8188 nop ++ [.label ".Ldone", nop])]
#guard match fnProgram { stackProtector := true } relaxedBody [chkGuard, chkFail] with
  | .ok p =>
    (Layout.relaxFlags p).all (fun (c, r) => r == (c.target == ".Ldone")) &&
      (Layout.relaxFlags p).any (·.2) &&
      cms.all (fun cm => (AArch64Asm.emit { codeModel := cm } p) matches .ok _)
  | .error _ => false
#guard match fnProgram {} relaxedBody with
  | .ok p => (Layout.relaxFlags p).all (!·.2)
  | .error _ => false
-- The skip labels' prefix is reserved like the probe loop's.
#guard okLabel "f" 0 == ".Lssp_ok0.f" && okLabel "f" 12 == ".Lssp_ok12.f" &&
  Names.isPlain (okLabel "a b" 3)
#guard (Frame.function { stackProtector := true } ".Lssp_ok0.f" [code [nop]]) matches .error _
#guard refused {} [code [.label ".Lssp_ok0.f", nop]] &&
  refused {} [code [ins (.BL (lbl ".Lssp_ok0.f"))]]
-- Without a protector, the code is unchanged: `fnProg`.
#guard [leafSaves, callerLocal, fpBody, big].all fun cfg =>
  match cfg.checked, Frame.function cfg "f" rowParts with
  | .ok c, .ok items =>
    items.map itemKey == (([Item.kraken (A := aarch64) (.label "f"), Item.cfi .startproc] :
      List AArch64Asm.Item) ++
      (Frame.fnFrag c rowParts (probeLabel "f")).items ++ [Item.cfi .endproc]).map itemKey
  | _, _ => false

end Code

end A64FrameTests

