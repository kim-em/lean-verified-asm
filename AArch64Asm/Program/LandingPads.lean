/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Program.AArch64
public import AArch64Asm.Layout
public import VerifiedAsm.Program.LandingPads

/-!
# BTI landing pads for indirect jumps

Under BTI (`--bti`, milestone 21), an indirect branch into a guarded page must land on a `bti`
whose targets admit the branch, or the processor raises a Branch Target exception (Arm ARM,
"BTI"; `PSTATE.BTYPE`). An indirect *jump* `br Xn` sets `BTYPE` to `11`, or to `01` when `Xn` is
`x16` or `x17` (the veneer registers, AAPCS64 "Use of IP0 and IP1 and veneers"); `bti j` and
`bti jc` admit both, and `bti c` admits only `01`. So `bti j` (or `bti jc`) is the landing pad for
every `br`, and the one this check requires (`isBtiJ`); a `bti c` is not, though it would accept a
`br x16`. Code that branches with `br` to labels of its own (a `Jump.table` under `Bti.on` reaches
its case labels; the labels are its `Linked.landingPads`) starts each of those labels with
`bti j`. `AArch64Asm.check` does not know which labels are branch targets, so this is a separate
check, which a backend runs with the landing pads of the fragments it emitted:

`Program.checkLandingPads p pads` reports a `missingLandingPad l` for each `l ∈ pads` whose first
definition is not followed, as the next item that occupies bytes in its *assembled* section, by a
`bti j` or `bti jc` in an allocated code section. The assembled section (`Program.assembled`) is
the section name's entries in order, as GNU `as` concatenates them, with each item's size at the
final layout, so a label at the end of one entry names the first instruction of the next, and an
alignment that emits no bytes is skipped. `AArch64Asm.check`'s branch-target check uses the same
traversal (`Program.labelNext`). (The core's `checkLandingPadsWith`, which x86-64 uses, scans
each entry on its own.) The landing pads of indirect *calls*
(`blr`, which need `bti c` or `bti jc`) are a different class, checked separately when milestone
21 adds `--bti` and its check over the whole object; this file does not check them.

Kraken executes `bti` as a no-op and checks no landing pad (`docs/KRAKEN.md`, gap L4), so the
proofs do not see these instructions' purpose; enforced runs are milestone 21's.
-/

@[expose] public section

open VerifiedAsm

namespace AArch64Asm

/-- **An AArch64 landing pad for `br`**: `bti j` or `bti jc`. -/
def AArch64.isBtiJ : Kraken.AArch64.Instr → Bool
  | ⟨_, .BTI (some .J)⟩ | ⟨_, .BTI (some .JC)⟩ => true
  | _ => false

/-! ## The assembled sections -/

/-- An item of the assembled program: the item, its position in `p` (for diagnostics) and its
size at the layout. -/
abbrev Placed := Item × Layout.ItemPos × Nat

/-- **The assembled sections** of `p` at the layout `L` (with `R` the relaxed branches): for each
section name, its entries' items in order, as GNU `as` concatenates them, each with its position
and its size (`Layout.itemSize`, so an alignment that emits no bytes has size 0). Linear: each
entry becomes its own array, consed onto its name's list, and each name's list is flattened once
(no entry copies the items before it). -/
def Program.assembled (p : Program) (L : Layout.Layout) (R : Layout.ItemPos → Bool) :
    Std.HashMap String (Array Placed) :=
  let frags : Std.HashMap String (List (Array Placed)) :=
    p.sections.zipIdx.foldl (init := {}) fun m (s, si) =>
      let arr := s.items.zipIdx.foldl (init := #[]) fun a (it, ii) =>
        a.push (it, (si, ii), Layout.itemSize (R (si, ii)) (L.offset (si, ii)) it)
      m.insert s.name.name (arr :: m.getD s.name.name [])
  frags.fold (init := {}) fun m n fs =>
    m.insert n (fs.reverse.foldl (init := #[]) (· ++ ·))

/-- The items of an assembled section that occupy bytes, in order. -/
def occupying (a : Array Placed) : Array Placed := a.filter (·.2.2 != 0)

/-- Every label's first definition in `p`, at the final layout: its position, and the next item
that occupies bytes after it in its assembled section (`Program.assembled`: a label at the end of
one entry names the first item of the next entry of the same name), if the section entry that
defines it is allocated code (`none` otherwise, or when nothing follows). The entries of one name
have the same flags in a program `check` accepts (`inconsistentSectionFlags`). -/
def Program.labelNext (p : Program) : Std.HashMap Kraken.Label (Layout.ItemPos × Option Item) :=
  let F := Layout.relaxFlags p
  let L := Layout.layoutWith p F
  -- Labels in program order, with whether their entry is allocated code: the first definition
  -- wins.
  let labels := p.sections.zipIdx.flatMap fun (s, si) => s.items.zipIdx.filterMap fun (it, ii) =>
    match it with
    | .kraken (.label l) => some (l, s.name.isCode && s.name.flags.alloc, (si, ii))
    | _ => none
  -- For each section name, the next occupying item after each position.
  let nexts : Std.HashMap Layout.ItemPos (Option Item) :=
    (p.assembled L (Layout.relaxedAt F)).fold (init := {}) fun m _ arr =>
      (arr.foldr (init := ((none : Option Item), m)) fun (it, pos, n) (nx, m) =>
        (if n != 0 then some it else nx, m.insert pos nx)).2
  labels.foldl (init := {}) fun m (l, code, pos) =>
    if m.contains l then m else
      m.insert l (pos, if code then (nexts.getD pos none) else none)

/-- The next item after a label (`Program.labelNext`) is `bti j` or `bti jc`. -/
def nextIsBtiJ : Option AArch64Asm.Item → Bool
  | some (.kraken (.instr i)) => AArch64.isBtiJ i
  | _ => false

/-- Whether `l` is a landing pad for `br` in `p`: its first definition is followed, in its
assembled section, by `bti j` or `bti jc` in an allocated code section (`Program.labelNext`). -/
def Program.isLandingPad (p : Program) (l : Kraken.Label) : Bool :=
  (p.labelNext[l]?).any (nextIsBtiJ ·.2)

/-- **The landing-pad check for `br` targets**: a `missingLandingPad` error for each of `pads`
that is not a landing pad of `p` (`isLandingPad`: in its assembled section, entries of one name
in order and an alignment that emits no bytes skipped, as `AArch64Asm.check`'s branch-target check
sees it), once per distinct label, in order, at the label's first definition. -/
def Program.checkLandingPads (p : Program) (pads : List Kraken.Label) : List CheckError :=
  if pads.isEmpty then [] else
  let idx := p.labelNext
  (dedupLabels pads).filterMap fun l =>
    match idx[l]? with
    | some ((si, ii), nx) =>
      if nextIsBtiJ nx then none else some ⟨.item si ii, .missingLandingPad l⟩
    | none => some ⟨.section 0, .missingLandingPad l⟩

end AArch64Asm
