/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Program.X86
public import LeanX86Asm.Program.Check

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
defined in a code section of `p` with an `endbr64` instruction as the next item that occupies
bytes: only labels, CFI, `.loc`, empty data and `.p2align 0` may come between (any other
alignment could pad with no-ops before the `endbr64`). The `endbr64` must be in the same
`Section` entry as the label. The error's position is the label's, or section 0 for a label
that is not defined.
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

/-- The item is an `endbr64` instruction. -/
def Item.isEndbr64 : Item x86_64 → Bool
  | .kraken (.instr (.regular _ _ .endbr64 _)) => true
  | _ => false

/-- The first item of `items` that occupies bytes is an `endbr64`. -/
def startsWithEndbr64 (items : List (Item x86_64)) : Bool :=
  match items.dropWhile Item.zeroSize with
  | it :: _ => it.isEndbr64
  | [] => false

/-- Where the label `l` is defined: the section index, the item index and the section. -/
def Program.findLabel? (p : Program x86_64) (l : Kraken.Label) :
    Option (Nat × Nat × Section x86_64) :=
  p.sections.zipIdx.findSome? fun (sec, si) =>
    sec.items.zipIdx.findSome? fun (it, ii) => match it with
      | .kraken (.label l') => if l' == l then some (si, ii, sec) else none
      | _ => none

/-- Whether `l` is a landing pad of `p`: defined in a code section, followed (past zero-size
items) by `endbr64`. -/
def Program.isLandingPad (p : Program x86_64) (l : Kraken.Label) : Bool :=
  match p.findLabel? l with
  | some (_, ii, sec) => sec.name.isCode && startsWithEndbr64 (sec.items.drop (ii + 1))
  | none => false

/-- **The landing-pad check**: a `missingLandingPad` error for each of `pads` that is not a
landing pad of `p` (see the module documentation). -/
def Program.checkLandingPads (p : Program x86_64) (pads : List Kraken.Label) : List CheckError :=
  pads.eraseDups.filterMap fun l =>
    if p.isLandingPad l then none
    else some ⟨match p.findLabel? l with
      | some (si, ii, _) => .item si ii
      | none => .section 0, .missingLandingPad l⟩

end LeanX86Asm
