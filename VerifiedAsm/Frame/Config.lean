/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Frame.Slots

/-!
# The architecture-neutral frame description

`FrameDesc Saved` is the part of a function's frame description that every architecture shares:
its stack slots (`SlotSpec`), the callee-saved registers its body uses (of the architecture's
type `Saved`), and the flags that shape the frame (a leaf, a frame pointer, a dynamic area,
`alloca`, a stack protector). An architecture's frame configuration extends it with its own
fields: x86-64's `X86Asm.Frame.FrameConfig` adds the red zone. The derived quantities every
layout needs (the largest slot alignment, whether a slot is over-aligned, the saved registers
without duplicates) are defined here once.
-/

@[expose] public section

namespace VerifiedAsm.Frame

/-- A declarative description of a function's frame, over the architecture's callee-saved
registers `Saved`. -/
structure FrameDesc (Saved : Type) where
  /-- The stack slots, addressed by their index in this list. -/
  slots : List SlotSpec := []
  /-- The callee-saved registers the body uses (so the prologue saves them). Order and
  duplicates don't matter. -/
  saved : List Saved := []
  /-- The function makes no calls. -/
  leaf : Bool := false
  /-- Keep a frame pointer even if nothing forces one. -/
  framePointer : Bool := false
  /-- The function allocates stack dynamically; forces a frame pointer. -/
  dynamic : Bool := false
  /-- The function allocates blocks that live until it returns (`alloca`); requires
  `dynamic`. -/
  alloca : Bool := false
  /-- Stack protector: the frame holds a canary slot, checked by every epilogue. -/
  stackProtector : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace FrameDesc

variable {Saved : Type} (d : FrameDesc Saved)

/-- The largest slot alignment (log 2). -/
def maxLog2Align : Nat := d.slots.foldl (fun m s => max m s.log2Align) 0

/-- Some slot needs more than the 16-byte alignment both ABIs give the stack. -/
def overAligned : Bool := d.maxLog2Align > 4

/-- The saved registers without duplicates, in first-occurrence order. -/
def savedDedup [BEq Saved] : List Saved := d.saved.eraseDups

end FrameDesc

end VerifiedAsm.Frame
