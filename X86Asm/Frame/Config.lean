/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Kraken
public import VerifiedAsm.Frame.Config

/-!
# Frame descriptions

A `FrameConfig` describes a function's stack frame declaratively: its stack slots (size,
alignment, purpose), the callee-saved registers it uses, and whether it is a leaf, needs a frame
pointer, or has a dynamic area. All of that is the core's `FrameDesc` (`VerifiedAsm.Frame.Config`,
with the slots, `SlotSpec`, from `VerifiedAsm.Frame.Slots`); x86-64 adds the red zone. `Frame.layout` (in `X86Asm.Frame.Layout`) turns it into offsets; the
prologue, epilogue and CFI are all generated from the layout, so there is a single source of
truth. See `docs/FRAMES.md`.
-/

@[expose] public section
open VerifiedAsm.Frame

namespace X86Asm.Frame

/-- The callee-saved general-purpose registers of the System V ABI (`%rsp` aside). -/
inductive CalleeSaved where
  | rbx | rbp | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr, Inhabited

namespace CalleeSaved

def all : List CalleeSaved := [.rbx, .rbp, .r12, .r13, .r14, .r15]

def reg64 : CalleeSaved → Reg64
  | .rbx => .rbx | .rbp => .rbp | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

/-- The 64-bit register, as an operand. -/
def reg (r : CalleeSaved) : Reg .W64 := .low r.reg64 .W64

/-- DWARF register number (x86-64 psABI, "DWARF Register Number Mapping"). -/
def dwarf : CalleeSaved → Nat
  | .rbx => 3 | .rbp => 6 | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

def name : CalleeSaved → String
  | .rbx => "rbx" | .rbp => "rbp" | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

/-- The register's value. -/
def get (r : CalleeSaved) (regs : Reg64s) : UInt64 :=
  match r with
  | .rbx => regs.rbx | .rbp => regs.rbp | .r12 => regs.r12
  | .r13 => regs.r13 | .r14 => regs.r14 | .r15 => regs.r15

end CalleeSaved

/-- DWARF register numbers used in CFI (x86-64 psABI). -/
def dwarfRsp : Nat := 7
def dwarfRbp : Nat := 6

/-- A declarative description of a function's frame: the core's `FrameDesc` over x86-64's
callee-saved registers, and the red zone. On x86-64:
* `saved`: with a frame pointer, `%rbp` is saved as the frame pointer;
* `dynamic`: the function allocates stack with `Frame.dynAlloc`, which forces a frame pointer;
* `alloca`: the function uses `Frame.alloca` (which requires this flag and `dynamic`). Its blocks
  live until the function returns, so `Frame.mark` and `Frame.release` are refused in such a
  frame: a release to a mark taken before an `alloca` would free the block while it is live. A
  `Frame.dynAlloc` that is never released may still be mixed with `alloca`;
* `stackProtector`: the frame holds a canary slot above every other slot, just below the saved
  registers. The prologue copies the guard from `%fs:0x28` (the glibc x86-64 thread control
  block) into it, and every epilogue compares it with the guard and calls `__stack_chk_fail` on a
  mismatch. A protected frame never uses the red zone, and its `%rsp` is 16-byte aligned in the
  body even in a leaf, so the failure call is aligned. -/
structure FrameConfig extends FrameDesc CalleeSaved where
  /-- A leaf function whose frame fits in 128 bytes may keep it in the red zone. -/
  redZone : Bool := true
  deriving DecidableEq, Repr, Inhabited

end X86Asm.Frame
