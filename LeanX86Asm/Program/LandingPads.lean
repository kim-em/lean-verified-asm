/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import LeanX86Asm.Program.X86
public import LeanX86Asm.Program.Check
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic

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

The check is linear: one traversal of `p` records, for every label's first definition, its
position and whether it is a landing pad (`Program.padIndex`, walking each section's items from
the end so that "the next item that occupies bytes is `endbr64`" is known at each label), and
each requested pad is then looked up in that index.
-/

@[expose] public section

namespace LeanX86Asm

/-- The item occupies no bytes: a label, CFI, `.loc`, empty data or zero fill, `.p2align 0`. -/
def Item.zeroSize : Item x86_64 → Bool
  | .kraken (.label _) | .cfi _ | .loc .. => true
  | .kraken (.byteArray b) => b.size == 0
  | .kraken (.word n _) => n == 0
  | .kraken (.instr _) => false
  | .zero n => n == 0
  | .align k => k == 0

/-- The item is an `endbr64` instruction without `lock`. -/
def Item.isEndbr64 : Item x86_64 → Bool
  | .kraken (.instr (.regular _ _ .endbr64 lock)) => !lock
  | _ => false

/-- The first item of `items` that occupies bytes is an `endbr64`. -/
def startsWithEndbr64 (items : List (Item x86_64)) : Bool :=
  match items.dropWhile Item.zeroSize with
  | it :: _ => it.isEndbr64
  | [] => false

/-- The labels of one section, in order, with their item index and whether each starts (past
zero-size items) with `endbr64`. Walks the items from the end, carrying whether the next item
that occupies bytes is `endbr64`. -/
def sectionPads (items : List (Item x86_64)) : List (Kraken.Label × Nat × Bool) :=
  let (_, out) := items.zipIdx.foldr (init := (false, ([] : List (Kraken.Label × Nat × Bool))))
    fun (it, ii) (next, out) =>
      match it with
      | .kraken (.label l) => (next, (l, ii, next) :: out)
      | it => if it.zeroSize then (next, out) else (it.isEndbr64, out)
  out

/-- Every label's first definition in `p`: its section and item index, and whether it is a
landing pad (in an allocated code section, followed past zero-size items by `endbr64`). -/
def Program.padIndex (p : Program x86_64) : Std.HashMap Kraken.Label (Nat × Nat × Bool) :=
  p.sections.zipIdx.foldl (init := {}) fun m (sec, si) =>
    (sectionPads sec.items).foldl (init := m) fun m (l, ii, pad) =>
      if m.contains l then m else
        m.insert l (si, ii, sec.name.isCode && sec.name.flags.alloc && pad)

/-- Whether `l` is a landing pad of `p`. -/
def Program.isLandingPad (p : Program x86_64) (l : Kraken.Label) : Bool :=
  match p.padIndex[l]? with
  | some (_, _, pad) => pad
  | none => false

/-- `ls` without repetitions, first occurrences kept, in order (linear, unlike `eraseDups`). -/
def dedupLabels (ls : List Kraken.Label) : List Kraken.Label :=
  (ls.foldl (init := (({} : Std.HashSet Kraken.Label), ([] : List Kraken.Label)))
    fun (seen, out) l => if seen.contains l then (seen, out) else (seen.insert l, l :: out)
  ).2.reverse

/-- **The landing-pad check**: a `missingLandingPad` error for each of `pads` that is not a
landing pad of `p` (see the module documentation), once per distinct label, in order. -/
def Program.checkLandingPads (p : Program x86_64) (pads : List Kraken.Label) : List CheckError :=
  if pads.isEmpty then [] else
  let idx := p.padIndex
  (dedupLabels pads).filterMap fun l =>
    match idx[l]? with
    | some (_, _, true) => none
    | some (si, ii, false) => some ⟨.item si ii, .missingLandingPad l⟩
    | none => some ⟨.section 0, .missingLandingPad l⟩

end LeanX86Asm
