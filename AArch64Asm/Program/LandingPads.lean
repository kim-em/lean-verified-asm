/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Program.AArch64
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

`Program.checkLandingPads p pads` is the core's `VerifiedAsm.Program.checkLandingPadsWith` with
`isBtiJ` (`Program.checkLandingPads_eq`): a `missingLandingPad l` for each `l ∈ pads` that is not
defined in an allocated code section of `p` with a `bti j` or `bti jc` as the next item that
occupies bytes (see that module for what may come between). The landing pads of indirect *calls*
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
  | ⟨_, .BTI .J⟩ | ⟨_, .BTI .JC⟩ => true
  | _ => false

/-- Every label's first definition in `p`: its section and item index, and whether it is a
landing pad for `br` (in an allocated code section, followed past zero-size items by `bti j` or
`bti jc`). -/
def Program.padIndex (p : Program) : Std.HashMap Kraken.Label (Nat × Nat × Bool) :=
  p.padIndexWith AArch64.isBtiJ

/-- Whether `l` is a landing pad for `br` in `p`. -/
def Program.isLandingPad (p : Program) (l : Kraken.Label) : Bool :=
  p.isLandingPadWith AArch64.isBtiJ l

/-- **The landing-pad check for `br` targets**: a `missingLandingPad` error for each of `pads`
that is not a landing pad of `p` (see the module documentation), once per distinct label, in
order. -/
def Program.checkLandingPads (p : Program) (pads : List Kraken.Label) : List CheckError :=
  p.checkLandingPadsWith AArch64.isBtiJ pads

/-- **The branch-target check**, independent of BTI: an error for each of `ts` (the labels an
indirect branch of the program reaches, a jump table's cases) that is not defined in an allocated
code section of `p` with an instruction as the next item that occupies bytes (the core's
`Program.padIndexWith` with every instruction a pad), once per distinct label, in order. The
instruction is at a multiple of 4 when `AArch64Asm.check` accepts `p` (`instrOffset`), so the
branch lands on an aligned instruction, not on data (a label of the table itself, say). `check`
runs it on `Target.branchTargets`. -/
def Program.checkBranchTargets (p : Program) (ts : List Kraken.Label) : List CheckError :=
  if ts.isEmpty then [] else
  let idx := p.padIndexWith fun _ => true
  (dedupLabels ts).filterMap fun l =>
    match idx[l]? with
    | some (_, _, true) => none
    | some (si, ii, false) => some ⟨.item si ii, .arch s!"the branch target {repr l} is not \
        followed by an instruction in an allocated code section (an indirect branch to it would \
        not land on code)"⟩
    | none => some ⟨.section 0, .arch s!"the branch target {repr l} is not defined"⟩

theorem Program.checkLandingPads_eq (p : Program) (pads : List Kraken.Label) :
    p.checkLandingPads pads = p.checkLandingPadsWith AArch64.isBtiJ pads := rfl

end AArch64Asm
