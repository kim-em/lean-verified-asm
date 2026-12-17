/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Frame.Layout
import AArch64Asm.Encode.BitMask

/-!
# Unit tests of the AArch64 frame geometry

`#guard`s, run at build time (`lake build A64FrameTests`, and so by `lake test`), on
`AArch64Asm.Frame.Layout` (step 17.3 of milestone 17): every shape, with its sizes, addresses,
steps and CFA; the cases the plan lists (the `onePush` frame with a frame pointer and a
nonempty body, `noRecord` with a general-purpose save area and no saved registers, an 8-byte
outgoing area with no locals, a 32-aligned local above an 8-byte outgoing area), every
`Adjust` class at its boundaries, the NGRN parities, and `FrameConfig.check`. The theorems of
`AArch64Asm.Frame.Layout` cover every configuration; these pin the numbers down.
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

/-- A frame too large for one 12-bit immediate. -/
def big : FrameConfig := { slots := [{ size := 70000 }] }

#guard big.A_b == 70000 && big.shape == .twoStep
#guard big.prologue == [.pushRecord 16, .down 69632, .down 368]
#guard big.epilogue == [.up 368, .up 69632, .popRecord 16]
#guard cfas big == [sp 0, sp 16, sp 69648, sp 70016]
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
#guard realigned32.prologue == [.pushRecord 16, .setFp, .realign (.imm 64) 5]
#guard realigned32.epilogue == [.fromFp, .popRecord 16]
#guard cfas realigned32 == [sp 0, sp 16, fp 16, fp 16]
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
#guard realignedEmpty.prologue == [.pushRecord 16, .setFp, .realign (.imm 0) 5]
#guard returns realignedEmpty

-- A big realigned body: `x16` through `movz`/`movk`.
#guard ({ slots := [{ size := 2 ^ 24, log2Align := 6 }] } : FrameConfig).prologue ==
  [.pushRecord 16, .setFp, .realign (.reg (2 ^ 24)) 6]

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

#guard !({ dynamic := true } : FrameConfig).valid
#guard !({ alloca := true } : FrameConfig).valid
#guard !({ stackProtector := true } : FrameConfig).valid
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
#guard !(FrameConfig.checked { dynamic := true }).toBool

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
#guard (geometry many).slotOff 1 == many.out && many.out == 8 * 6667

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

end A64FrameTests
