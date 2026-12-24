/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Program.Check
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic

/-!
# Landing pads

Under branch tracking (x86-64 CET's indirect branch tracking, AArch64's BTI), an indirect branch
must land on a landing-pad instruction (x86-64: `endbr64`), or the processor faults. Code that
emits such a branch to labels of its own must therefore start each of those labels with a
landing pad. `Program.check` does not know which labels are branch targets, so this is a
separate check, which a backend runs with the landing pads of the fragments it emitted and the
architecture's landing-pad test `isPad : A.Instr → Bool`.

`isPad` must accept exactly the instructions that are valid landing pads for the branches that
reach `pads`. Where the branch classes need different landing pads, the backend checks each
class separately, with its own targets and its own test: on AArch64 with BTI, the targets of
indirect calls (`blr`) need a `bti c` (or `bti jc`) and those of indirect jumps (`br`) a
`bti j` (or `bti jc`), so one check with "any `bti`" would accept a jump-only pad at a call
target. (x86-64 CET has one landing pad for both, `endbr64`.)

`Program.checkLandingPadsWith p isPad pads` reports `missingLandingPad l` for each `l ∈ pads` that
is not defined in an allocated code section of `p` (input section flags `exec` and `alloc`: a
conservative policy, not a guarantee about the final mapping; a non-allocated section is
normally in no load segment, though a linker script could collect it into an executable
output section) with an instruction satisfying `isPad` as the next item that occupies bytes:
only labels, CFI, `.loc`, comments, empty data and `.p2align 0` may come between (any other alignment
could pad with no-ops before the landing pad). The landing pad must be in the same `Section`
entry as the label. The error's position is the label's, or section 0 for a label that is not
defined.

The check is linear: one traversal of `p` records, for every label's first definition, its
position and whether it is a landing pad (`Program.padIndexWith`, walking each section's items from
the end so that "the next item that occupies bytes is a landing pad" is known at each label),
and each requested pad is then looked up in that index.
-/

@[expose] public section

namespace VerifiedAsm

variable {A : Arch}

/-- The item occupies no bytes: a label, CFI, `.loc`, a comment, a `.comm` item, a
TLS-descriptor call marker, empty data or zero fill, `.p2align 0`. -/
def Item.zeroSize : Item A → Bool
  | .kraken (.label _) | .cfi _ | .loc .. | .comment _ | .comm _ | .tlsdescCall _ => true
  | .kraken (.byteArray b) => b.size == 0
  | .kraken (.word n _) => n == 0
  | .kraken (.instr _) => false
  | .zero n => n == 0
  | .align k _ => k == 0

/-- A comment occupies no bytes, so it is transparent wherever zero-size items are (the
landing-pad check here, `Hardening`'s failure labels). -/
@[simp] theorem Item.zeroSize_comment (t : String) : (Item.comment t : Item A).zeroSize = true :=
  rfl

/-- A `.comm` item occupies no bytes. -/
@[simp] theorem Item.zeroSize_comm (l : Kraken.Label) : (Item.comm l : Item A).zeroSize = true :=
  rfl

/-- The item is an instruction satisfying `isPad`. -/
def Item.isPad (isPad : A.Instr → Bool) : Item A → Bool
  | .kraken (.instr i) => isPad i
  | _ => false

/-- The labels of one section, in order, with their item index and whether each starts (past
zero-size items) with a landing pad (`isPad`). Walks the items from the end, carrying whether
the next item that occupies bytes is a landing pad. -/
def sectionPads (isPad : A.Instr → Bool) (items : List (Item A)) :
    List (Kraken.Label × Nat × Bool) :=
  let (_, out) := items.zipIdx.foldr (init := (false, ([] : List (Kraken.Label × Nat × Bool))))
    fun (it, ii) (next, out) =>
      match it with
      | .kraken (.label l) => (next, (l, ii, next) :: out)
      | it => if it.zeroSize then (next, out) else (it.isPad isPad, out)
  out

/-- Every label's first definition in `p`: its section and item index, and whether it is a
landing pad (in an allocated code section, followed past zero-size items by an instruction
satisfying `isPad`). -/
def Program.padIndexWith (p : Program A) (isPad : A.Instr → Bool) :
    Std.HashMap Kraken.Label (Nat × Nat × Bool) :=
  p.sections.zipIdx.foldl (init := {}) fun m (sec, si) =>
    (sectionPads isPad sec.items).foldl (init := m) fun m (l, ii, pad) =>
      if m.contains l then m else
        m.insert l (si, ii, sec.name.isCode && sec.name.flags.alloc && pad)

/-- Whether `l` is a landing pad of `p`. -/
def Program.isLandingPadWith (p : Program A) (isPad : A.Instr → Bool) (l : Kraken.Label) : Bool :=
  match (p.padIndexWith isPad)[l]? with
  | some (_, _, pad) => pad
  | none => false

/-- `ls` without repetitions, first occurrences kept, in order (linear, unlike `eraseDups`). -/
def dedupLabels (ls : List Kraken.Label) : List Kraken.Label :=
  (ls.foldl (init := (({} : Std.HashSet Kraken.Label), ([] : List Kraken.Label)))
    fun (seen, out) l => if seen.contains l then (seen, out) else (seen.insert l, l :: out)
  ).2.reverse

/-- **The landing-pad check**: a `missingLandingPad` error for each of `pads` that is not a
landing pad of `p` (see the module documentation), once per distinct label, in order. -/
def Program.checkLandingPadsWith (p : Program A) (isPad : A.Instr → Bool) (pads : List Kraken.Label) :
    List CheckError :=
  if pads.isEmpty then [] else
  let idx := p.padIndexWith isPad
  (dedupLabels pads).filterMap fun l =>
    match idx[l]? with
    | some (_, _, true) => none
    | some (si, ii, false) => some ⟨.item si ii, .missingLandingPad l⟩
    | none => some ⟨.section 0, .missingLandingPad l⟩

end VerifiedAsm
