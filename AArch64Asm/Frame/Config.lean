/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.AArch64.Syntax
public import VerifiedAsm.Frame.Config
public import AArch64Asm.Call.Start

/-!
# AArch64 frame descriptions

A `FrameConfig` describes an AArch64 function's stack frame declaratively: the core's
`FrameDesc` (`VerifiedAsm.Frame.Config`: the slots, the callee-saved registers the body uses, and
the frame flags) over AAPCS64's callee-saved general-purpose registers `x19`–`x28`, and, for a
variadic function, the named parameters' `Start`, which sizes the general-purpose save area.
`AArch64Asm.Frame.Layout` turns it into a `Geometry`, from which the prologue, the epilogue,
the CFI and `va_start` are generated (milestone 17, steps 17.4 and 17.7).

`x29` and `x30` are not `CalleeSaved`: AAPCS64 ("The frame pointer") has them saved together as
the *frame record*, which every non-leaf function and every function with a frame pointer
stores. `x18` (the platform register) is never used, and neither are the vector registers'
callee-saved halves `d8`–`d15` (milestone 18).
-/

@[expose] public section
open VerifiedAsm.Frame
open Kraken.AArch64

namespace AArch64Asm.Frame

/-- The callee-saved general-purpose registers of AAPCS64 ("General-purpose registers"),
`x29` and `x30` (the frame record) aside. -/
inductive CalleeSaved where
  | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 | x28
  deriving DecidableEq, Repr, Inhabited

namespace CalleeSaved

/-- Every callee-saved register, in register order (the order the prologue saves them in). -/
def all : List CalleeSaved := [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28]

theorem mem_all (r : CalleeSaved) : r ∈ all := by cases r <;> decide

/-- The register, as Kraken's `XReg`. -/
def xreg : CalleeSaved → XReg
  | .x19 => .X19 | .x20 => .X20 | .x21 => .X21 | .x22 => .X22 | .x23 => .X23
  | .x24 => .X24 | .x25 => .X25 | .x26 => .X26 | .x27 => .X27 | .x28 => .X28

/-- The register's number, which is also its DWARF register number (AADWARF64, "DWARF register
names": `x0`–`x30` are 0–30). -/
def dwarf : CalleeSaved → Nat
  | .x19 => 19 | .x20 => 20 | .x21 => 21 | .x22 => 22 | .x23 => 23
  | .x24 => 24 | .x25 => 25 | .x26 => 26 | .x27 => 27 | .x28 => 28

def name : CalleeSaved → String
  | .x19 => "x19" | .x20 => "x20" | .x21 => "x21" | .x22 => "x22" | .x23 => "x23"
  | .x24 => "x24" | .x25 => "x25" | .x26 => "x26" | .x27 => "x27" | .x28 => "x28"

end CalleeSaved

/-- DWARF register numbers used in CFI (AADWARF64): `sp` is 31, the frame pointer `x29` is 29,
and the link register `x30`, the return-address column of the CIE, is 30. -/
def dwarfSp : Nat := 31
def dwarfFp : Nat := 29
def dwarfLr : Nat := 30

/-- **Return-address signing** (`--pac-ret`, milestone 21, step 21.8a). The function's first
instruction is `paciasp`, which signs `x30` with key A and the entry `sp` as the modifier, and
every epilogue authenticates the `x30` it reloads, with the same key and modifier, in one of two
ways. Only key A is emitted, so the CIE needs no `B` augmentation (AADWARF64). -/
inductive PacRet where
  /-- `autiasp; ret`, adjacent: both are in the hint space but `ret`, so a processor without
  FEAT_PAuth executes the pair as `nop; ret`. -/
  | adjacent
  /-- `retaa`, the combined authenticated return. It needs FEAT_PAuth (the program's `pauth`
  feature): without it, it is UNDEFINED. -/
  | combined
  deriving DecidableEq, Repr, Inhabited

/-- A declarative description of an AArch64 function's frame: the core's `FrameDesc` over
`x19`–`x28`, and the named parameters' `Start` of a variadic function. On AArch64:
* `leaf`: a function that makes no calls. Unless it has a frame pointer it stores no frame
  record, and its `x30` must hold the return address throughout;
* `framePointer`: keep a frame pointer (`x29`, pointing at the frame record). Over-aligned
  slots force one;
* `stackProtector`: a canary at the top of the body area, stored at the end of the prologue
  and checked first in every epilogue, which calls `__stack_chk_fail` on a mismatch (step 21.7;
  the layout, step 21.2, gives a protected frame a record and never `onePush`);
* `dynamic` and `alloca` are milestone 21's: a dynamic area below the static frame, whose blocks
  the body's `FnPart.dynAlloc`, `alloca`, `mark` and `release` parts place (step 21.5a). The
  layout (`AArch64Asm.Frame.Layout`, step 21.2) gives a dynamic area a frame pointer and never
  `onePush`; with a stack protector too, the canary is at `x29 - 8` (`FrameConfig.canarySlot`);
* the slots with purpose `outgoingArgs` hold the stack arguments of the calls the body makes,
  and are placed at the bottom of the body area, where `sp` points (AAPCS64, "Parameter passing
  rules": the callee's NSAA starts at its entry `sp`). Give one, of the largest `stackSize` of
  the calls.

There is no red zone. A body area of 1 KiB or more is probed (milestone 21, step 21.3).

`pacRet` signs the return address (milestone 21, step 21.8a): `paciasp` is the function's first
instruction, and every epilogue authenticates the reloaded `x30` before it returns (`PacRet`). -/
structure FrameConfig extends FrameDesc CalleeSaved where
  /-- A variadic function's named parameters (`none` for a function that is not variadic). Its
  prologue stores `x_NGRN`–`x7` in the general-purpose save area. -/
  start : Option Varargs.Start := none
  /-- Return-address signing, and how each epilogue authenticates (`none`: no signing). -/
  pacRet : Option PacRet := none
  deriving DecidableEq, Repr, Inhabited

end AArch64Asm.Frame
