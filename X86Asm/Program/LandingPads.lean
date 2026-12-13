/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Program.X86
public import VerifiedAsm.Program.LandingPads

/-!
# CET landing pads

Under CET indirect branch tracking (`--cet`, `-fcf-protection=branch`), an indirect `jmp` or
`call` without `notrack` must land on an `endbr64`, or the processor raises a control-protection
fault. Code that emits such a branch to labels of its own (a `Jump.table` under `Cet.endbr`
reaches its case labels; the labels are its `Linked.landingPads`) must therefore start each of
those labels with `endbr64`. `Program.check` and `Program.checkLink` do not know which labels
are branch targets, so this is a separate check, which a backend runs with the landing pads of
the fragments it emitted:

`Program.checkLandingPads p pads` reports `missingLandingPad l` for each `l ∈ pads` that is not
defined in an allocated code section of `p` (input section flags `exec` and `alloc`: a
conservative policy, not a guarantee about the final mapping; a non-allocated section is
normally in no load segment, though a linker script could collect it into an executable
output section) with an `endbr64`
instruction as the next item that occupies bytes: only labels, CFI, `.loc`, empty data and `.p2align 0` may come between (any other
alignment could pad with no-ops before the `endbr64`). The `endbr64` must be in the same
`Section` entry as the label. The error's position is the label's, or section 0 for a label
that is not defined. A `lock endbr64` is not a landing pad (GNU `as` rejects it, and `lock` on
`endbr64` is `#UD`).

The check is the core's `VerifiedAsm.Program.checkLandingPads` (in
`VerifiedAsm.Program.LandingPads`), with `endbr64` without `lock` as the landing pad
(`X86.isEndbr64`). It is linear: one traversal of `p` records, for every label's first
definition, its position and whether it is a landing pad (`Program.padIndex`, walking each
section's items from the end so that "the next item that occupies bytes is `endbr64`" is known
at each label), and each requested pad is then looked up in that index.
-/

@[expose] public section
open VerifiedAsm

namespace X86Asm

/-- An `endbr64` instruction without `lock`: the x86-64 landing pad. -/
def X86.isEndbr64 : Instr → Bool
  | .regular _ _ .endbr64 lock => !lock
  | _ => false

/-- The item is an `endbr64` instruction without `lock`. -/
def Item.isEndbr64 : Item → Bool
  | .kraken (.instr (.regular _ _ .endbr64 lock)) => !lock
  | _ => false

/-- The first item of `items` that occupies bytes is an `endbr64`. -/
def startsWithEndbr64 (items : List Item) : Bool :=
  match items.dropWhile Item.zeroSize with
  | it :: _ => Item.isEndbr64 it
  | [] => false

/-- Every label's first definition in `p`: its section and item index, and whether it is a
landing pad (in an allocated code section, followed past zero-size items by `endbr64`). -/
def Program.padIndex (p : Program) : Std.HashMap Kraken.Label (Nat × Nat × Bool) :=
  VerifiedAsm.Program.padIndex p X86.isEndbr64

/-- Whether `l` is a landing pad of `p`. -/
def Program.isLandingPad (p : Program) (l : Kraken.Label) : Bool :=
  VerifiedAsm.Program.isLandingPad p X86.isEndbr64 l

/-- **The landing-pad check**: a `missingLandingPad` error for each of `pads` that is not a
landing pad of `p` (see the module documentation), once per distinct label, in order. -/
def Program.checkLandingPads (p : Program) (pads : List Kraken.Label) : List CheckError :=
  VerifiedAsm.Program.checkLandingPads p X86.isEndbr64 pads

end X86Asm
