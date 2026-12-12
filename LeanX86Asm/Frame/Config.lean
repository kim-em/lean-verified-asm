/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Kraken

/-!
# Frame descriptions

A `FrameConfig` describes a function's stack frame declaratively: its stack slots (size,
alignment, purpose), the callee-saved registers it uses, and whether it is a leaf, needs a frame
pointer, or has a dynamic area. `Frame.layout` (in `LeanX86Asm.Frame.Layout`) turns it into
offsets; the prologue, epilogue and CFI are all generated from the layout, so there is a single
source of truth. See `docs/FRAMES.md`.
-/

@[expose] public section

namespace LeanX86Asm.Frame

/-- What a stack slot is for. The layout places `outgoingArgs` slots at the bottom of the frame
(the first one at offset 0 from `%rsp`), where the System V ABI puts a call's stack arguments;
the other purposes are informational. -/
inductive SlotPurpose where
  | «local» | spill | outgoingArgs
  /-- The register save area of a variadic function. -/
  | regSaveArea
  deriving DecidableEq, Repr, Inhabited

/-- A stack slot: `size` bytes aligned to `2 ^ log2Align`. -/
structure SlotSpec where
  size : Nat
  log2Align : Nat := 3
  purpose : SlotPurpose := .local
  deriving DecidableEq, Repr, Inhabited

/-- The slot's alignment in bytes. -/
def SlotSpec.align (s : SlotSpec) : Nat := 2 ^ s.log2Align

theorem SlotSpec.align_pos (s : SlotSpec) : 0 < s.align := Nat.two_pow_pos _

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

/-- A declarative description of a function's frame. -/
structure FrameConfig where
  /-- The stack slots, addressed by their index in this list. -/
  slots : List SlotSpec := []
  /-- The callee-saved registers the body uses (so the prologue saves them). Order and
  duplicates don't matter. With a frame pointer, `%rbp` is saved as the frame pointer. -/
  saved : List CalleeSaved := []
  /-- The function makes no calls. -/
  leaf : Bool := false
  /-- Keep a frame pointer in `%rbp` even if nothing forces one. -/
  framePointer : Bool := false
  /-- The function allocates stack dynamically (`Frame.dynAlloc`); forces a frame pointer. -/
  dynamic : Bool := false
  /-- The function uses `Frame.alloca` (which requires this flag and `dynamic`). Its blocks live
  until the function returns, so `Frame.mark` and `Frame.release` are refused in such a frame:
  a release to a mark taken before an `alloca` would free the block while it is live. A
  `Frame.dynAlloc` that is never released may still be mixed with `alloca`. -/
  alloca : Bool := false
  /-- A leaf function whose frame fits in 128 bytes may keep it in the red zone. -/
  redZone : Bool := true
  /-- Stack protector: the frame holds a canary slot above every other slot, just below the
  saved registers. The prologue copies the guard from `%fs:0x28` (the glibc x86-64 thread
  control block) into it, and every epilogue compares it with the guard and calls
  `__stack_chk_fail` on a mismatch. A protected frame never uses the red zone, and its `%rsp`
  is 16-byte aligned in the body even in a leaf, so the failure call is aligned. -/
  stackProtector : Bool := false
  deriving DecidableEq, Repr, Inhabited

end LeanX86Asm.Frame
