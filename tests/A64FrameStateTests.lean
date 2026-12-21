/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Frame.Proof.States

/-!
# The frame code's states on AArch64 (milestone 20, step 20.14d)

**The ghosts**, for a configuration of each shape and of each adjustment class (a 12-bit
immediate, a shifted immediate and a second one, `movz`/`movk x16` and a register `sub`), with
saved registers in pairs and an odd last one, and a variadic function's general-purpose save
area:
* one op per instruction (`proOps_length`, `epiOps_length`, checked here on each);
* the ghost after each prologue and epilogue instruction, against the code (the instructions
  are listed beside each table);
* where `sp` is the entry's (`depth 0`): in the prologue, only before its first `sp` move (the
  entry, and the `movz`/`movk x16` of a register-class first adjustment); in the epilogue, only
  at its last index, the `ret`'s.
-/

open AArch64Asm AArch64Asm.Frame Kraken.AArch64

namespace A64FrameStateTests

/-! ## The configurations -/

/-- `empty`: no frame, no code. -/
def emptyCfg : FrameConfig := { leaf := true }
/-- `noRecord` with saves: `sub sp, sp, #32`; `stp x19, x20, [sp, #8]`; `str x21, [sp, #24]`;
`sub sp, sp, #16`. -/
def leafSaves : FrameConfig := { leaf := true, saved := [.x21, .x19, .x20], slots := [{ size := 8 }] }
/-- `noRecord` without saves (`P = 0`), a register-class body area: `movz x16`; `movk x16`;
`sub sp, sp, x16, uxtx`. -/
def leafReg : FrameConfig := { leaf := true, slots := [{ size := 0x1001230 }] }
/-- `onePush`, `CallExample`'s frame: `stp x29, x30, [sp, #-16]!`; `add x29, sp, #0`. -/
def callEx : FrameConfig := { framePointer := true }
/-- `onePush` with saves: `stp x29, x30, [sp, #-32]!`; `stp x19, x20, [sp, #16]`. -/
def pushSaves : FrameConfig := { saved := [.x19, .x20] }
/-- `twoStep`, variadic, with a frame pointer and a shifted body area: `stp x29, x30, [sp, #-64]!`;
`stp x19, x20`; `str x21`; `stp x6, x7`; `add x29, sp, #0`; `sub sp, sp, #1, lsl #12`;
`sub sp, sp, #912`. -/
def twoVa : FrameConfig :=
  { framePointer := true, saved := [.x19, .x20, .x21], slots := [{ size := 5000 }],
    start := some ⟨6, 0⟩ }
/-- `twoStep`, a register-class body area: `stp x29, x30, [sp, #-32]!`; `str x19`; `movz x16`;
`movk x16`; `sub sp, sp, x16, uxtx`. -/
def twoBig : FrameConfig := { saved := [.x19], slots := [{ size := 0x1001230 }] }
/-- `realigned`, variadic: `stp x29, x30, [sp, #-80]!`; `str x19`; three `stp`s of `x2`–`x7`;
`add x29, sp, #0`; `sub x16, sp, #64`; `and sp, x16, #-64`. -/
def realVa : FrameConfig :=
  { saved := [.x19], slots := [{ size := 64, log2Align := 6 }], start := some ⟨2, 0⟩ }
/-- `realigned`, a register-class body area: `stp x29, x30, [sp, #-16]!`; `add x29, sp, #0`;
`movz x16`; `movk x16`; `sub x16, sp, x16, uxtx`; `and sp, x16, #-4096`. -/
def realBig : FrameConfig := { slots := [{ size := 8, log2Align := 12 }, { size := 0x1001230 }] }

def cfgs : List FrameConfig :=
  [emptyCfg, leafSaves, leafReg, callEx, pushSaves, twoVa, twoBig, realVa, realBig]

#guard cfgs.all (·.valid)
#guard cfgs.map (·.shape) == [.empty, .noRecord, .noRecord, .onePush, .onePush, .twoStep, .twoStep,
  .realigned, .realigned]

/-! ## One op per instruction -/

#guard cfgs.all fun c =>
  (geometry c).proOps.length == (geometry c).enterProg.length &&
    (geometry c).epiOps.length == (geometry c).leaveProg.length

/-! ## The ghost after each instruction -/

/-- The prologue's ghosts, at indices `0` to `L`: `sp`, `x29`, the record, saves, gp slots. -/
def proTable (c : FrameConfig) : List (SpAt × Option SpAt × Bool × Nat × Nat) :=
  (List.range ((geometry c).proOps.length + 1)).map fun k =>
    let g := (geometry c).proGhost k
    (g.sp, g.fp, g.record, g.saves, g.gps)

/-- The epilogue's ghosts, at indices `0` to `Lℓ`: `sp`, the registers reloaded, the record. -/
def epiTable (c : FrameConfig) : List (SpAt × List CalleeSaved × Bool) :=
  (List.range ((geometry c).epiOps.length + 1)).map fun k =>
    let g := (geometry c).epiGhost k
    (g.sp, (geometry c).reloadedRegs g.reloads, g.popped)

open SpAt in
#guard proTable emptyCfg == [(depth 0, none, false, 0, 0)]
open SpAt in
#guard epiTable emptyCfg == [(depth 0, [], false)]

open SpAt in
#guard proTable leafSaves ==
  [(depth 0, none, false, 0, 0), (depth 32, none, false, 0, 0), (depth 32, none, false, 2, 0),
   (depth 32, none, false, 3, 0), (depth 48, none, false, 3, 0)]
-- `add sp, sp, #16`; `ldr x21`; `ldp x19, x20`; `add sp, sp, #32`.
open SpAt in
#guard epiTable leafSaves ==
  [(depth 48, [], false), (depth 32, [], false), (depth 32, [.x21], false),
   (depth 32, [.x21, .x19, .x20], false), (depth 0, [.x21, .x19, .x20], false)]

open SpAt in
#guard proTable leafReg ==
  [(depth 0, none, false, 0, 0), (depth 0, none, false, 0, 0), (depth 0, none, false, 0, 0),
   (depth 0x1001230, none, false, 0, 0)]
-- `movz x16`; `movk x16`; `add sp, sp, x16, uxtx`.
open SpAt in
#guard epiTable leafReg ==
  [(depth 0x1001230, [], false), (depth 0x1001230, [], false), (depth 0x1001230, [], false),
   (depth 0, [], false)]

open SpAt in
#guard proTable callEx ==
  [(depth 0, none, false, 0, 0), (depth 16, none, true, 0, 0), (depth 16, some (depth 16), true, 0, 0)]
-- `ldp x29, x30, [sp], #16`.
open SpAt in
#guard epiTable callEx == [(depth 16, [], false), (depth 0, [], true)]

open SpAt in
#guard proTable pushSaves ==
  [(depth 0, none, false, 0, 0), (depth 32, none, true, 0, 0), (depth 32, none, true, 2, 0)]
-- `ldp x19, x20, [sp, #16]`; `ldp x29, x30, [sp], #32`.
open SpAt in
#guard epiTable pushSaves ==
  [(depth 32, [], false), (depth 32, [.x19, .x20], false), (depth 0, [.x19, .x20], true)]

open SpAt in
#guard proTable twoVa ==
  [(depth 0, none, false, 0, 0), (depth 64, none, true, 0, 0), (depth 64, none, true, 2, 0),
   (depth 64, none, true, 3, 0), (depth 64, none, true, 3, 2),
   (depth 64, some (depth 64), true, 3, 2), (depth 4160, some (depth 64), true, 3, 2),
   (depth 5072, some (depth 64), true, 3, 2)]
-- `add sp, sp, #912`; `add sp, sp, #1, lsl #12`; `ldr x21`; `ldp x19, x20`;
-- `ldp x29, x30, [sp], #64`.
open SpAt in
#guard epiTable twoVa ==
  [(depth 5072, [], false), (depth 4160, [], false), (depth 64, [], false),
   (depth 64, [.x21], false), (depth 64, [.x21, .x19, .x20], false),
   (depth 0, [.x21, .x19, .x20], true)]

open SpAt in
#guard proTable twoBig ==
  [(depth 0, none, false, 0, 0), (depth 32, none, true, 0, 0), (depth 32, none, true, 1, 0),
   (depth 32, none, true, 1, 0), (depth 32, none, true, 1, 0),
   (depth 0x1001250, none, true, 1, 0)]
-- `movz x16`; `movk x16`; `add sp, sp, x16, uxtx`; `ldr x19`; `ldp x29, x30, [sp], #32`.
open SpAt in
#guard epiTable twoBig ==
  [(depth 0x1001250, [], false), (depth 0x1001250, [], false), (depth 0x1001250, [], false),
   (depth 32, [], false), (depth 32, [.x19], false), (depth 0, [.x19], true)]

open SpAt in
#guard proTable realVa ==
  [(depth 0, none, false, 0, 0), (depth 80, none, true, 0, 0), (depth 80, none, true, 1, 0),
   (depth 80, none, true, 1, 2), (depth 80, none, true, 1, 4), (depth 80, none, true, 1, 6),
   (depth 80, some (depth 80), true, 1, 6), (depth 80, some (depth 80), true, 1, 6),
   (body, some (depth 80), true, 1, 6)]
-- `add sp, x29, #0`; `ldr x19`; `ldp x29, x30, [sp], #80`.
open SpAt in
#guard epiTable realVa ==
  [(body, [], false), (depth 80, [], false), (depth 80, [.x19], false), (depth 0, [.x19], true)]

open SpAt in
#guard proTable realBig ==
  [(depth 0, none, false, 0, 0), (depth 16, none, true, 0, 0),
   (depth 16, some (depth 16), true, 0, 0), (depth 16, some (depth 16), true, 0, 0),
   (depth 16, some (depth 16), true, 0, 0), (depth 16, some (depth 16), true, 0, 0),
   (body, some (depth 16), true, 0, 0)]
-- `add sp, x29, #0`; `ldp x29, x30, [sp], #16`.
open SpAt in
#guard epiTable realBig == [(body, [], false), (depth 16, [], false), (depth 0, [], true)]

/-! ## Where `sp` is the entry's -/

/-- The prologue's indices before its first `sp` move. -/
def beforeFirstMove (c : FrameConfig) : List Nat :=
  (List.range ((geometry c).proOps.length + 1)).filter fun k =>
    ((geometry c).proOps.take k).all fun o => match o with
      | .push _ | .down _ | .realign => false
      | _ => true

-- In the prologue, `sp` is the entry's exactly before its first move (and throughout an empty
-- frame); in the epilogue, exactly at its last index (the `ret`'s).
#guard cfgs.all fun c =>
  ((List.range ((geometry c).proOps.length + 1)).filter fun k =>
      ((geometry c).proGhost k).sp == .depth 0) == beforeFirstMove c
#guard cfgs.all fun c =>
  ((List.range ((geometry c).epiOps.length + 1)).filter fun k =>
      ((geometry c).epiGhost k).sp == .depth 0) == [(geometry c).epiOps.length]
#guard beforeFirstMove leafReg == [0, 1, 2]
#guard beforeFirstMove twoBig == [0]

end A64FrameStateTests
