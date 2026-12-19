/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Interface
import A64ProgramTests

/-!
# Unit tests of the AArch64 layout, branch relaxation and program checker

`#guard`s, run at build time (`lake build A64LayoutTests`), on `AArch64Asm.Layout` (offsets per
section name, alignment, the relaxation rounds) and `AArch64Asm.Interface` (`check`'s rules and
`print`): every branch class at the edge of its range and one word past it, alignment padding
that shrinks or grows as branches are relaxed, entries of the same section name, `b.al`/`b.nv`,
instructions and CFI after data, mapping-symbol names and the reference rule.

The programs of `printed` are also printed by `lake exe a64-layout` and assembled by
`tests/aarch64/layout.sh` (the CI step "AArch64: layout and relaxation agree with as"), which
checks that GNU `as` puts every label where `Layout.finalLayout` does, that every section has
the size the layout gives it, and that `as` rejects each program of `rejected` (the source,
unrelaxed, one word past a branch's range): so the ranges are `as`'s.
-/

open VerifiedAsm AArch64Asm AArch64Asm.AArch64 Kraken.AArch64 A64ProgramTests

namespace A64LayoutTests

/-! ## Helpers -/

/-- A `.text` program of the given items, with no symbols. -/
def text (items : List AArch64Asm.Item) : AArch64Asm.Program :=
  { sections := [{ name := .text, items }], symbols := [] }

/-- The constructor of each error, and the item it is at. -/
def tag : Error → String
  | .program e => s!"program {e.pos.describe}"
  | .instr p _ => s!"instr {p.describe}"
  | .instrOffset p o => s!"instrOffset {p.describe} {o}"
  | .cfiOffset p o => s!"cfiOffset {p.describe} {o}"
  | .branchTarget p _ _ => s!"branchTarget {p.describe}"
  | .branchRange p _ d lo hi => s!"branchRange {p.describe} {d} {lo} {hi}"
  | .misalignedTarget p _ _ o => s!"misalignedTarget {p.describe} {o}"
  | .relaxation p _ => s!"relaxation {p.describe}"
  | .reference p _ => s!"reference {p.describe}"
  | .relocKind p _ _ => s!"relocKind {p.describe}"
  | .unencoded p _ => s!"unencoded {p.describe}"
  | .sectionSize n s => s!"sectionSize {n} {s}"
  | .sectionOverflow n s => s!"sectionOverflow {n} {s}"
  | .internal _ => "internal"

def errs (p : AArch64Asm.Program) (t : Target := {}) : List String :=
  (checkErrors t p).toList.map tag

/-- The relaxed flag of each candidate. -/
def flags (p : AArch64Asm.Program) : List Bool := (Layout.relaxFlags p).map (·.2)

/-- The flags after `n` rounds. -/
def roundFlags (p : AArch64Asm.Program) (n : Nat) : List Bool :=
  (Layout.fixFlags p n ((Layout.candidates p).map (·, false))).map (·.2)

/-- A label's offset at the final layout. -/
def at? (p : AArch64Asm.Program) (l : String) : Option Nat :=
  ((Layout.finalLayout p).labels[l]?).map (·.2)

/-- The printed checked program, or the errors. -/
def printed (p : AArch64Asm.Program) (t : Target := {}) : String :=
  match check t p with
  | .ok c => print c
  | .error es => s!"error: {es.toList.map toString}"

/-- `check` accepts. -/
def ok (p : AArch64Asm.Program) (t : Target := {}) : Bool :=
  match check t p with
  | .ok _ => true
  | .error _ => false

/-- The lines of the printed checked program that are instructions or labels. -/
def body (p : AArch64Asm.Program) (t : Target := {}) : List String :=
  (printed p t).splitOn "\n" |>.filter fun l =>
    !l.startsWith "\t." && l != ""

def x0 : RegOrZr .W64 := .X0
def w1 : RegOrZr .W32 := .W1
def ret : AArch64Asm.Item := ins (.RET .X30)

/-! ## Layout: offsets per section name, alignment -/

/-- Two `.text` entries around a `.data` one: the second starts where the first ended. -/
def concat : AArch64Asm.Program where
  sections := [
    { name := .text, items := [Item.label ".La", ins (.NOP (w := .W64)), Item.int 2 7] },
    { name := .data, items := [Item.label ".Ld", Item.int 1 1] },
    { name := .text, items := [.align 3 .explicit, Item.label ".Lb", ret, Item.label ".Lc"] } ]
  symbols := []

#guard at? concat ".La" == some 0 && at? concat ".Ld" == some 0 && at? concat ".Lb" == some 8 &&
  at? concat ".Lc" == some 12
#guard (Layout.finalLayout concat).sizes.get? ".text" == some 12
#guard ok concat
-- `.comm` (`Item.comm`) takes no space, in code too.
def withComm : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [ret, .comm "c", Item.label ".Lx", ret] }],
    symbols := [{ name := "c", type := .object, definition := some (.common 8 8) }] }
#guard at? withComm ".Lx" == some 4 && ok withComm
-- Local common symbols are allocated at the end of `.bss`, in `Program.commOrder` (review P2;
-- black-box `as`: `.bss` 21 bytes for these).
def localComms : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [ret, .comm "c1"] },
      { name := .bss, items := [Item.label ".Lb", .zero 1] }, { name := .text, items := [.comm "c2"] }],
    symbols := [{ name := "c1", binding := .«local», type := .object, definition := some (.common 3 1) },
      { name := "c2", binding := .«local», type := .object, definition := some (.common 8 8) },
      { name := "c3", binding := .«local», type := .object, definition := some (.common 5 16) },
      { name := "g", type := .object, definition := some (.common 8 8) }] }
#guard (Layout.finalLayout localComms).sizes.get? ".bss" == some 21 && ok localComms

/-! ## Each branch class at the edges of its range -/

/-- A forward branch over `n` zero bytes: the target is `4 + n` bytes away. -/
def fwd (b : ConstExpr → AArch64Asm.Item) (n : Nat) : AArch64Asm.Program :=
  text [b (L ".Lt"), .zero n, Item.label ".Lt", ret]

/-- A backward branch over `n` zero bytes: the target is `-n` bytes away. -/
def bwd (b : ConstExpr → AArch64Asm.Item) (n : Nat) : AArch64Asm.Program :=
  text [Item.label ".Lt", .zero n, b (L ".Lt"), ret]

def bEq (t : ConstExpr) : AArch64Asm.Item := ins (.B_cond .EQ t)
def cbz (t : ConstExpr) : AArch64Asm.Item := ins (.CBZ x0 t)
def cbnzW (t : ConstExpr) : AArch64Asm.Item := ins (.CBNZ w1 t)
def tbz (t : ConstExpr) : AArch64Asm.Item := ins (.TBZ x0 63 t)
def tbnzW (t : ConstExpr) : AArch64Asm.Item := ins (.TBNZ w1 3 t)
def adr (t : ConstExpr) : AArch64Asm.Item := ins (.ADR .X0 t)
def bU (t : ConstExpr) : AArch64Asm.Item := ins (.B t)
def bl (t : ConstExpr) : AArch64Asm.Item := ins (.BL t)

/-- The conditional branches, with their reach. -/
def condClasses : List ((ConstExpr → AArch64Asm.Item) × Nat) :=
  [(bEq, 2 ^ 20), (cbz, 2 ^ 20), (cbnzW, 2 ^ 20), (tbz, 2 ^ 15), (tbnzW, 2 ^ 15)]

-- Forward: `2 ^ k - 4` reaches, `2 ^ k` is relaxed; backward: `-2 ^ k` reaches, `-2 ^ k - 4`
-- is relaxed. Each is accepted either way.
#guard condClasses.all fun (b, r) =>
  flags (fwd b (r - 8)) == [false] && flags (fwd b (r - 4)) == [true] &&
  flags (bwd b r) == [false] && flags (bwd b (r + 4)) == [true] &&
  ok (fwd b (r - 8)) && ok (fwd b (r - 4)) && ok (bwd b r) && ok (bwd b (r + 4))

-- Relaxed, the branch is 8 bytes: the target moves by 4.
#guard at? (fwd bEq (2 ^ 20 - 4)) ".Lt" == some (2 ^ 20 + 4)
#guard at? (fwd tbz (2 ^ 15 - 8)) ".Lt" == some (2 ^ 15 - 4)

-- The rewrites.
#guard (body (fwd bEq (2 ^ 20 - 4))).take 2 == ["\tb.ne #8", "\tb .Lt"]
#guard (body (fwd cbz (2 ^ 20 - 4))).take 2 == ["\tcbnz x0, #8", "\tb .Lt"]
#guard ((body (bwd cbnzW (2 ^ 20 + 4))).drop 1).take 2 == ["\tcbz w1, #8", "\tb .Lt"]
#guard (body (fwd tbz (2 ^ 15 - 4))).take 2 == ["\ttbnz x0, #63, #8", "\tb .Lt"]
#guard (body (fwd tbnzW (2 ^ 15 - 4))).take 2 == ["\ttbz w1, #3, #8", "\tb .Lt"]
#guard (body (fwd bEq (2 ^ 20 - 8))).take 1 == ["\tb.eq .Lt"]
-- An addend into a section where relaxation inserts code is refused (review P1); where it
-- inserts none (`b.al` relaxed is 4 bytes), it is kept.
#guard errs (text [bEq (plus ".Lt" 4), .zero (2 ^ 20), Item.label ".Lt", ret, ret]) ==
  ["relaxation sections[0].items[0]"]
#guard (body (text [ins (.B_cond .AL (plus ".Lt" 4)), .zero (2 ^ 20), Item.label ".Lt", ret, ret])).take 1 ==
  ["\tb (.Lt + 4)"]

-- `adr` is not relaxed: `[-2^20, 2^20 - 1]`, any byte.
#guard errs (text [adr (L ".Lt"), .zero (2 ^ 20 - 5), Item.label ".Lt", Item.int 1 0]) == []
#guard errs (text [adr (L ".Lt"), .zero (2 ^ 20 - 4), Item.label ".Lt", Item.int 1 0]) ==
  ["branchRange sections[0].items[0] 1048576 -1048576 1048575"]
#guard errs (bwd adr (2 ^ 20)) == []
#guard errs (bwd adr (2 ^ 20 + 4)) ==
  ["branchRange sections[0].items[2] -1048580 -1048576 1048575"]

-- `b`/`bl`: `[-2^27, 2^27 - 4]`; a section that large is beyond the 127 MiB limit anyway.
#guard [bU, bl].all fun b =>
  errs (fwd b (2 ^ 27 - 8)) == ["sectionSize .text 134217728"] &&
  errs (fwd b (2 ^ 27 - 4)) ==
    ["branchRange sections[0].items[0] 134217728 -134217728 134217724", "sectionSize .text 134217732"] &&
  errs (bwd b (2 ^ 27)) == ["sectionSize .text 134217736"] &&
  errs (bwd b (2 ^ 27 + 4)) ==
    ["branchRange sections[0].items[2] -134217732 -134217728 134217724", "sectionSize .text 134217740"]

-- The 127 MiB limit, exactly (an instruction and `127 MiB - 4` zero bytes), and one word past.
#guard errs (text [ret, .zero (127 * 2 ^ 20 - 4)]) == []
#guard errs (text [ret, .zero (127 * 2 ^ 20)]) == ["sectionSize .text 133169156"]
-- Not for data sections.
#guard errs { sections := [{ name := .data, items := [.zero (2 ^ 28)] }], symbols := [] } == []

-- A distance that is not a multiple of 4 (to a label after data).
-- A conditional branch whose distance is not a multiple of 4 does not reach
-- (`Candidate.reaches`), so it is relaxed, and refused.
#guard flags (text [bEq (L ".Lt"), Item.int 2 0, Item.label ".Lt", Item.int 2 0, ret]) == [true]
#guard errs (text [bEq (L ".Lt"), Item.int 2 0, Item.label ".Lt", Item.int 2 0, ret]) ==
  ["misalignedTarget sections[0].items[0] 10"]
#guard errs (text [bU (plus ".Lt" 2), Item.label ".Lt", ret]) ==
  ["misalignedTarget sections[0].items[0] 6"]
-- Also to a label of another section (relocated: the linker would drop the low bits), and a
-- branch into a code section that holds no instruction (its alignment may be below 4).
def crossAlign : AArch64Asm.Program where
  sections := [{ name := .text, items := [bU (plus ".Lc" 2), bl (L ".Ld")] },
    { name := .custom ".text.cold" { exec := true }, items := [Item.label ".Lc", ret] },
    { name := .custom ".text.data" { exec := true }, items := [Item.label ".Ld", Item.int 4 0] }]
  symbols := []

#guard errs crossAlign ==
  ["misalignedTarget sections[0].items[0] 2", "branchTarget sections[0].items[1]"]

-- A relaxed branch becomes a `b`, 4 bytes on (at the branch for `b.al`), which must reach
-- (review P2): reported at the conditional, not as an internal error.
#guard errs (text [bEq (L ".Lend"), .zero (2 ^ 27 - 4), Item.label ".Lend", ret]) ==
  ["branchRange sections[0].items[0] 134217728 -134217728 134217724", "sectionSize .text 134217736"]
#guard errs (text [bEq (L ".Lend"), .zero (2 ^ 27 - 8), Item.label ".Lend", ret]) ==
  ["sectionSize .text 134217732"]
#guard errs (text [ins (.B_cond .NV (L ".Lend")), .zero (2 ^ 27 - 4), Item.label ".Lend", ret]) ==
  ["branchRange sections[0].items[0] 134217728 -134217728 134217724", "sectionSize .text 134217732"]

/-! ## Addresses relaxation would move (review P1) -/

/-- `b #8` skips the `b.eq` to `ret`; if the `b.eq` is relaxed, `#8` would land on the `b` it
becomes. -/
def literalOver (n : Nat) : AArch64Asm.Program :=
  text [bU (.int64 8), bEq (L ".Lfar"), ret, .zero n, Item.label ".Lfar", ret]

#guard errs (literalOver 16) == [] && flags (literalOver 16) == [false]
#guard errs (literalOver (2 ^ 20)) == ["relaxation sections[0].items[0]"]

/-- A label plus an addend into a section where a branch grows: in an instruction and in a data
word; one into another section is kept. -/
def addendOver : AArch64Asm.Program where
  sections := [
    { name := .text, items := [Item.label ".La", bEq (L ".Lfar"), ret, adr (plus ".La" 8),
        ins (.ADR .X1 (plus ".Lr" 8)), .zero (2 ^ 20), Item.label ".Lfar", ret] },
    { name := .rodata, items := [Item.label ".Lr", .zero 16,
        .kraken (.word 8 (plus ".La" 8)), .kraken (.word 8 (L ".La"))] } ]
  symbols := []

#guard errs addendOver == ["branchTarget sections[0].items[4]", "relaxation sections[0].items[3]",
  "relaxation sections[1].items[2]"]

/-! ## Rounds: relaxing a branch moves another out of range -/

/-- `.LB` is exactly at the edge of `b.eq`'s reach until the far `cbz` between them is relaxed. -/
def cascade : AArch64Asm.Program :=
  text [bEq (L ".LB"), cbz (L ".LA"), .zero (2 ^ 20 - 12), Item.label ".LB", .zero (2 ^ 20),
    Item.label ".LA", ret]

#guard roundFlags cascade 1 == [false, true]
#guard flags cascade == [true, true]
#guard ok cascade
#guard at? cascade ".LB" == some (2 ^ 20 + 4)

/-- A chain: each `tbz` spans the next branch, and its target is at the edge of its reach until
that branch is relaxed, so it takes one round per branch, the far `cbz` first. -/
def chain : AArch64Asm.Program :=
  text [tbz (L ".L1"), tbz (L ".L2"), .zero (2 ^ 15 - 12), Item.label ".L1", tbz (L ".L3"),
    Item.label ".L2", cbz (L ".Lfar"), .zero (2 ^ 15 - 12), Item.label ".L3", .zero (2 ^ 20),
    Item.label ".Lfar", ret]

#guard ((Layout.layout chain fun _ => false).labels.toList.map (·.2.2)).mergeSort ==
  [2 ^ 15 - 4, 2 ^ 15, 2 ^ 16 - 8, 2 ^ 16 - 8 + 2 ^ 20]
#guard roundFlags chain 1 == [false, false, false, true]
#guard roundFlags chain 2 == [false, false, true, true]
#guard roundFlags chain 3 == [false, true, true, true]
#guard roundFlags chain 4 == [true, true, true, true]
#guard flags chain == [true, true, true, true] && ok chain

/-- Alignment padding that shrinks: relaxing the far `cbz` adds 4 bytes before `.p2align 3`,
whose padding goes from 4 to 0, so `.LB` stays at the edge of `b.eq`'s reach. -/
def shrink : AArch64Asm.Program :=
  text [bEq (L ".LB"), cbz (L ".LA"), ins (.NOP (w := .W64)), .align 3 .explicit,
    .zero (2 ^ 20 - 20), Item.label ".LB", .zero (2 ^ 20), Item.label ".LA", ret]

#guard (Layout.layout shrink fun _ => false).labels[".LB"]?.map (·.2) == some (2 ^ 20 - 4)
#guard flags shrink == [false, true]
#guard at? shrink ".LB" == some (2 ^ 20 - 4)
#guard ok shrink

/-- Alignment padding that grows: relaxing the far `cbz` moves `.p2align 4` from a boundary to
4 bytes past one, so `.LB` moves by 16 and `b.eq` must be relaxed in the second round. -/
def grow : AArch64Asm.Program :=
  text [bEq (L ".LB"), cbz (L ".LA"), ins (.NOP (w := .W64)), ins (.NOP (w := .W64)),
    .align 4 .explicit, .zero (2 ^ 20 - 28), Item.label ".LB", .zero (2 ^ 20), Item.label ".LA",
    ret]

#guard (Layout.layout grow fun _ => false).labels[".LB"]?.map (·.2) == some (2 ^ 20 - 12)
#guard roundFlags grow 1 == [false, true]
#guard flags grow == [true, true]
#guard at? grow ".LB" == some (2 ^ 20 + 4)
#guard ok grow

/-! ## Same-named sections -/

/-- A branch in the first `.text` entry to a label of the third: the distance is through the
second `.text` entry (`as` concatenates them), not the `.data` one. -/
def sameName (n : Nat) : AArch64Asm.Program where
  sections := [
    { name := .text, items := [bEq (L ".Lt"), .zero n] },
    { name := .data, items := [.zero (2 ^ 21)] },
    { name := .text, items := [.zero (2 ^ 20 - 8 - n), Item.label ".Lt", ret] } ]
  symbols := []

#guard flags (sameName 0) == [false] && flags (sameName 100) == [false]
#guard at? (sameName 0) ".Lt" == some (2 ^ 20 - 4)

/-- One word more in the second `.text` entry. -/
def sameNameFar : AArch64Asm.Program where
  sections := [
    { name := .text, items := [bEq (L ".Lt")] },
    { name := .data, items := [.zero 8] },
    { name := .text, items := [.align 2 .explicit, .zero (2 ^ 20 - 4), Item.label ".Lt", ret] } ]
  symbols := []

#guard flags sameNameFar == [true] && ok sameNameFar

/-- A conditional branch to a label of another code section is refused (`as` would emit a
relocation): `.text` and `.text.cold`. -/
def otherSection : AArch64Asm.Program where
  sections := [
    { name := .text, items := [cbz (L ".Lcold"), ret] },
    { name := .custom ".text.cold" { exec := true }, items := [Item.label ".Lcold", ret] } ]
  symbols := []

#guard errs otherSection == ["branchTarget sections[0].items[0]"]
#guard flags otherSection == []
-- `b` and `bl` may go to another section.
#guard errs { otherSection with sections := otherSection.sections.map fun s =>
  if s.name == .text then { s with items := [bU (L ".Lcold"), bl (L ".Lcold")] } else s } == []

/-! ## `b.al` and `b.nv` -/

#guard [CondCode.AL, .NV].all fun c =>
  let near := text [ins (.B_cond c (L ".Lt")), .zero (2 ^ 20 - 8), Item.label ".Lt", ret]
  let far := text [ins (.B_cond c (L ".Lt")), .zero (2 ^ 20 - 4), Item.label ".Lt", ret]
  flags near == [false] && flags far == [true] &&
  (body near).take 1 == [s!"\tb.{if c == .AL then "al" else "nv"} .Lt"] &&
  -- Out of range, a plain `b`, 4 bytes: the target does not move.
  (body far).take 2 == ["\tb .Lt", ".Lt:"] && at? far ".Lt" == some (2 ^ 20)

-- The semantics of the rewrite's condition.
example : CondCode.EQ.invert.interp ⟨false, true, false, false⟩ = false := by decide
#guard Layout.relaxInstr ⟨.W64, .B_cond .NV (L "x")⟩ == [⟨.W64, .B (L "x")⟩]
#guard Layout.relaxInstr ⟨.W64, .B_cond .GE (L "x")⟩ == [⟨.W64, .B_cond .LT (.int64 8)⟩, ⟨.W64, .B (L "x")⟩]

/-! ## Instructions and CFI at word offsets (the 15.2 review findings) -/

-- `as` would pad the `nop` to offset 8, moving `.Lend` to 12 (not 9).
#guard errs (text [adr (L ".Lend"), Item.int 1 1, ins (.NOP (w := .W64)), Item.label ".Lend", ret]) ==
  ["instrOffset sections[0].items[2] 5", "instrOffset sections[0].items[4] 9"]
-- Aligned with zero fill or an alignment item, it is accepted.
#guard errs (text [adr (L ".Lend"), Item.int 1 1, .zero 3, ins (.NOP (w := .W64)), Item.label ".Lend", ret]) == []
#guard errs (text [adr (L ".Lend"), Item.int 1 1, .align 2 .assembler, ins (.NOP (w := .W64)), Item.label ".Lend", ret]) == []

-- A CFI directive after data, at offset 5 (as would apply it from 4).
#guard errs (text [.cfi .startproc, ins (.NOP (w := .W64)), Item.int 1 1, .cfi (.defCfaOffset 16),
    .zero 3, ret, .cfi .endproc]) == ["cfiOffset sections[0].items[3] 5"]
#guard errs (text [.cfi .startproc, ins (.NOP (w := .W64)), Item.int 1 1, .zero 3,
    .cfi (.defCfaOffset 16), ret, .cfi .endproc]) == []
-- Also `.cfi_startproc`, since the advances are from it; not `.cfi_endproc`, which only ends
-- the FDE's range (exactly: black-box `as`).
#guard errs (text [Item.int 2 0, .cfi .startproc, .zero 2, ret, Item.int 1 0, .cfi .endproc]) ==
  ["cfiOffset sections[0].items[1] 2"]
-- Offsets are per section name: the second entry starts at 2.
def twoEntries : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [Item.int 2 0] }, { name := .text, items := [ret] }],
    symbols := [] }

#guard errs twoEntries == ["instrOffset sections[1].items[0] 2"]

/-! ## Mapping-symbol names -/

def fSym : Symbol := { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lf_end")) }
def fLocal : Symbol := { fSym with binding := .«local» }


def mapName : AArch64Asm.Program where
  sections := [{ name := .text, items := [Item.label "$x.1", ret] }]
  symbols := [{ fLocal with name := "$x.1", definition := some (.atLabel (.bytes 4)) }]

#guard errs mapName == ["program sections[0].items[0]", "program symbols[0]"]
#guard errs (text [Item.label ".L$d", ret]) == []

/-! ## The reference rule -/

def gSym : Symbol := { name := "g", type := .object, definition := some (.atLabel (.bytes 8)) }
def gHidden : Symbol := { gSym with visibility := .hidden }
def dataSec : AArch64Asm.Section :=
  { name := .data, items := [.align 3 .explicit, Item.label "g", Item.int 8 0, Item.label ".Ld",
      Item.int 8 0] }
def withRefs (items : List AArch64Asm.Item) (syms : List Symbol := [gSym]) : AArch64Asm.Program :=
  { sections := [{ name := .text, items }, dataSec], symbols := syms ++ [{ name := "ext" }] }

def adrpG : List AArch64Asm.Item :=
  [ins (.ADRP .X0 (L "g")), ins (.LDR (w := .W64) .X0 (.addr (offE .X0 (.lo12 (L "g"))))),
    ins (.ADD_e (w := .W64) .X1 .X0 (immE (.lo12 (L "g"))))]

#guard errs (withRefs adrpG) == [] && errs (withRefs adrpG) (t := { codeModel := .pie }) == []
#guard errs (withRefs adrpG) (t := { codeModel := .pic }) ==
  ["reference sections[0].items[0]", "reference sections[0].items[1]", "reference sections[0].items[2]"]
#guard errs (withRefs adrpG [gHidden]) (t := { codeModel := .pic }) == []
-- The GOT forms reach any global or weak symbol, under every code model (the code-model rules:
-- `tests/A64LinkTests.lean`).
def gotG (s : String) : List AArch64Asm.Item :=
  [ins (.ADRP .X0 (.pg_hi21 (.sym .got s))),
    ins (.LDR (w := .W64) .X0 (.addr (offE .X0 (.lo12 (.sym .got s)))))]
#guard [CodeModel.nonPic, .pie, .pic].all fun cm => ["g", "ext"].all fun s =>
  errs (withRefs (gotG s)) (t := { codeModel := cm }) == []
-- A GOT form's symbol is a symbol-table entry, not thread-local (the core's modifier rules), of
-- global or weak binding (the code-model rules).
#guard errs (withRefs (gotG ".Ld")) ==
  ["program sections[0].items[0]", "program sections[0].items[1]",
   "reference sections[0].items[0]", "reference sections[0].items[1]"]
-- Undefined and of default visibility (preemptible), directly.
#guard errs (withRefs [ins (.ADRP .X0 (.pg_hi21 (L "ext"))),
    ins (.LDR (w := .W64) .X0 (.addr (offE .X0 (.lo12 (L "ext")))))]) ==
  ["reference sections[0].items[0]", "reference sections[0].items[1]"]
-- Data words: to a name that is not preemptible, or as an 8-byte absolute word in a writable
-- section (a dynamic relocation); 4-byte absolute words only `nonPic`; under `--pie` and
-- `--pic`, absolute words only in writable sections (no text relocation).
#guard errs (withRefs [] |> fun p => { p with sections := p.sections ++
    [{ name := .rodata, items := [.kraken (.word 8 (L "g")), .kraken (.word 4 (L ".Ld")),
      .kraken (.word 4 (.sub (L "g") .before_current_instruction))] }] }) == []
#guard errs (t := { codeModel := .pie }) (withRefs [] |> fun p => { p with sections := p.sections ++
    [{ name := .data, items := [.kraken (.word 8 (L "g")), .kraken (.word 4 (L ".Ld")),
      .kraken (.word 4 (.sub (L "g") .before_current_instruction))] }] }) ==
  ["reference sections[2].items[1]"]
#guard errs (t := { codeModel := .pic }) (withRefs [] |> fun p => { p with sections := p.sections ++
    [{ name := .data, items := [.kraken (.word 8 (L "g")), .kraken (.word 8 (L ".Ld")),
      .kraken (.word 4 (.sub (L "g") .before_current_instruction))] }] }) ==
  ["reference sections[2].items[2]"]
#guard errs (t := { codeModel := .pie }) (withRefs [] |> fun p => { p with sections := p.sections ++
    [{ name := .rodata, items := [.kraken (.word 8 (L "g")),
      .kraken (.word 4 (.sub (L "g") .before_current_instruction))] }] }) ==
  ["reference sections[2].items[0]"]
#guard errs (t := { codeModel := .pie }) (withRefs [.kraken (.word 8 (L ".Ld"))]) ==
  ["reference sections[0].items[0]"]
#guard errs (withRefs [] |> fun p => { p with sections := p.sections ++
    [{ name := .rodata, items := [.kraken (.word 8 (L "ext"))] }] }) ==
  ["reference sections[2].items[0]"]
-- `b`/`bl` to any function or undefined symbol, not to data.
#guard errs (withRefs [bl (L "ext"), bU (L "ext")]) == []
#guard errs (withRefs [bl (L "g"), bU (L ".Ld")]) ==
  ["reference sections[0].items[0]", "reference sections[0].items[1]"]
-- Conditional branches and `adr` only to local labels of their own section name.
#guard errs (withRefs [Item.label "f", bEq (L "f"), cbz (L "ext"), adr (L ".Ld"), Item.label ".Lf_end"]
    [gSym, fSym]) ==
  ["branchTarget sections[0].items[1]", "branchTarget sections[0].items[2]",
    "branchTarget sections[0].items[3]"]
-- A local function symbol is a local label.
#guard errs (withRefs [Item.label "f", bEq (L "f"), adr (L "f"), Item.label ".Lf_end"]
    [gSym, fLocal]) == []

/-! ## `check` and `print` -/

-- The checked program is the relaxed one; checking it again changes nothing.
#guard match check {} cascade with
  | .ok c => c.program.sections.map (·.items.length) == [9] &&
      (match check {} c.program with
        | .ok c' => print c' == print c
        | .error _ => false)
  | .error _ => false
-- `.arch_extension pauth` first under `pauth`; `retaa` needs it.
#guard (printed (text [ins (.RETA .A)]) { features := [.pauth] }).startsWith "\t.arch_extension pauth\n"
#guard !ok (text [ins (.RETA .A)])
#guard ok (text [ret]) && !(printed (text [ret])).startsWith "\t.arch_extension"
-- The programs of `A64ProgramTests` pass.
#guard ok sample && ok aligned && ok forms && ok pauthForms { features := [.pauth] }
#guard [CodeModel.nonPic, .pie, .pic].all fun cm => ok gotForms { codeModel := cm }
-- `prfm` with `:lo12:` (`LDST64_ABS_LO12_NC`), under the reference rule like a load.
#guard match checkInstr [] ⟨.W64, .PRFM .pldl1keep (offE .X0 (.lo12 (L "g")))⟩ with
  | .ok f => f.fixups.map (·.kind) == [.ldst64AbsLo12Nc]
  | .error _ => false
#guard errs (withRefs [ins (.PRFM .pldl1keep (offE .X0 (.lo12 (L "g"))))]) == []
#guard errs (withRefs [ins (.PRFM .pldl1keep (offE .X0 (.lo12 (L "ext"))))]) ==
  ["reference sections[0].items[0]"]


/-! ## Review of #78, round 2 -/

def plus (l : String) (k : Int64) : ConstExpr := .add (L l) (.int64 k)

-- P1: no addend on a `b`/`bl` that may go through the PLT: undefined, or preemptible under
-- `--pic`; a definition that is not preemptible may have one.
def fGlobal : Symbol := { fSym with binding := .global }
def callF (sym : Symbol) : AArch64Asm.Program :=
  withRefs [Item.label "f", ret, Item.label ".Lf_end", bl (plus "f" 4)] [gSym, sym]
#guard errs (withRefs [bl (plus "ext" 4)]) == ["reference sections[0].items[0]"]
#guard errs (withRefs [bU (plus "ext" 4)]) (t := { codeModel := .pic }) ==
  ["reference sections[0].items[0]"]
#guard errs (callF fGlobal) == [] && errs (callF fGlobal) (t := { codeModel := .pie }) == []
#guard errs (callF fGlobal) (t := { codeModel := .pic }) == ["reference sections[0].items[3]"]
#guard errs (callF { fGlobal with visibility := .hidden }) (t := { codeModel := .pic }) == []
#guard errs (withRefs [bl (L "ext")]) (t := { codeModel := .pic }) == []

-- P2: a scaled `:lo12:` access at a multiple of its size, at the final layout, in a section
-- aligned to it. Relaxing the `b.eq` moves `.Lg` from offset 8 to 12.
def lo12Moved (far : Nat) : AArch64Asm.Program :=
  text [.align 3 .explicit, ins (.PRFM .pldl1keep (offE .X0 (.lo12 (L ".Lg")))), bEq (L ".Lfar"),
    Item.label ".Lg", Item.int 8 0, .zero far, Item.label ".Lfar", ret]
#guard errs (lo12Moved 16) == [] && errs (lo12Moved (2 ^ 20)) == ["reference sections[0].items[1]"]
def roData (n : Nat) (op : Operation .W64) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [ins op, ret] },
      { name := .rodata, items := (if n == 0 then [] else [.align n .explicit]) ++
        [Item.label ".Lr", Item.int 8 0] }], symbols := [] }
#guard errs (roData 0 (.LDR .X0 (.addr (offE .X1 (.lo12 (L ".Lr")))))) ==
  ["reference sections[0].items[0]"]
#guard errs (roData 2 (.LDR .X0 (.addr (offE .X1 (.lo12 (L ".Lr")))))) ==
  ["reference sections[0].items[0]"]
#guard errs (roData 3 (.LDR .X0 (.addr (offE .X1 (.lo12 (L ".Lr")))))) == []
#guard errs (roData 3 (.LDR .X0 (.addr (offE .X1 (.lo12 (plus ".Lr" 4)))))) ==
  ["reference sections[0].items[0]"]
#guard errs (roData 0 (.ADD_e .X0 .X1 (immE (.lo12 (L ".Lr"))))) == []

-- P2: a literal symbol size in a section that grows covers the same extent after relaxation,
-- or is refused when it ends inside an item.
def extent (n : Nat) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [Item.label "f", bEq (L ".Lfar"), .zero (2 ^ 20),
      Item.label ".Lfar", ret, Item.label "h", ret] }],
    symbols := [{ fLocal with definition := some (.atLabel (.bytes n)) },
      { fLocal with name := "h", definition := some (.atLabel (.bytes 4)) }] }
def extentSizes (p : AArch64Asm.Program) : List (Option Nat) :=
  match check {} p with
  | .ok c => c.program.symbols.map fun s => match s.definition with
    | some (.atLabel (.bytes n) _) => some n
    | _ => none
  | .error _ => []
#guard extentSizes (extent (2 ^ 20 + 8)) == [some (2 ^ 20 + 12), some 4]
#guard extentSizes (extent 4) == [some 8, some 4]
#guard extentSizes (extent 0) == [some 0, some 4]
#guard errs (extent 2) == ["relaxation symbols[0]"]
#guard errs (extent (2 ^ 20 + 16)) == ["relaxation symbols[0]"]

-- P2: no branch from allocated code into a section that is not loaded.
def unloaded (alloc : Bool) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [bl (L ".Lh")] },
      { name := .custom ".nlcode" { exec := true, alloc }, items := [Item.label ".Lh", ret] }],
    symbols := [] }
#guard errs (unloaded true) == [] && errs (unloaded false) == ["reference sections[0].items[0]"]

-- P3: no section of `2 ^ 64` bytes or more.
#guard errs { sections := [{ name := .bss, items := [.zero (2 ^ 63 - 1), .zero (2 ^ 63 - 1),
    .zero 4] }], symbols := [] } == [s!"sectionOverflow .bss {2 ^ 64 + 2}"]

-- P3: a relaxed conditional branch meets the rules of the `b` it becomes, at the conditional.
def oSym : Symbol := { gSym with name := "o", binding := .«local», definition := some (.atLabel (.bytes 4)) }
def toObject (far : Nat) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [bEq (L "o"), .zero far, ret, Item.label "o",
      Item.int 4 0] }],
    symbols := [oSym] }
#guard errs (toObject 16) == [] && errs (toObject (2 ^ 20)) == ["reference sections[0].items[0]"]

/-! ## Review of #78, round 3 -/

def wordAt (n : Nat) (e : ConstExpr) : AArch64Asm.Item := .kraken (.word n e)
def rel (e : ConstExpr) : ConstExpr := .sub e .before_current_instruction

-- P2: no folded word or difference against a weak symbol (GNU as folds them without a
-- relocation, black box); a local alias names the storage. Under `--pic`, differences get the
-- binding checks too.
def wWeak : Symbol := { fSym with name := "w", binding := .weak, definition := some (.atLabel (.bytes 4)) }
def wGlobal : Symbol := { wWeak with binding := .global }
def folded (sym : Symbol) (e : ConstExpr) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [Item.label "w", Item.label ".Lw", ret, wordAt 4 e,
      Item.label ".Lz"] }], symbols := [sym] }
#guard errs (folded wWeak (rel (L "w"))) == ["reference sections[0].items[3]"]
#guard errs (folded wWeak (.sub (L "w") (L ".Lz"))) == ["reference sections[0].items[3]"]
#guard errs (folded wWeak (rel (L ".Lw"))) == [] && errs (folded wWeak (.sub (L ".Lw") (L ".Lz"))) == []
#guard errs (folded wGlobal (.sub (L "w") (L ".Lz"))) == []
#guard errs (folded wGlobal (.sub (L "w") (L ".Lz"))) (t := { codeModel := .pie }) == []
#guard errs (folded wGlobal (.sub (L "w") (L ".Lz"))) (t := { codeModel := .pic }) ==
  ["reference sections[0].items[3]"]
#guard errs (folded { wGlobal with visibility := .hidden } (.sub (L "w") (L ".Lz")))
  (t := { codeModel := .pic }) == []

-- P2: no difference between labels of a mergeable section (`ld` may merge the entries after
-- GNU as folded it: black box, `"foobar"`, `"bar"` give 7).
def merged (name : SectionName) : AArch64Asm.Program :=
  { sections := [{ name, items := [Item.label ".La", Item.int 8 1, Item.label ".Lb", Item.int 8 2] },
      { name := .data, items := [wordAt 4 (.sub (L ".Lb") (L ".La"))] }], symbols := [] }
#guard errs (merged .rodataCst8) == ["reference sections[1].items[0]"]
#guard errs (merged .rodata) == []

-- P2: no address reference from an allocated section to a non-allocated one.
def nlSec : AArch64Asm.Section :=
  { name := .custom ".nl" { alloc := false }, items := [Item.label ".Ln", Item.int 8 0] }
def toUnloaded (s : AArch64Asm.Section) : AArch64Asm.Program := { sections := [s, nlSec], symbols := [] }
#guard errs (toUnloaded { name := .text, items := [ins (.ADRP .X0 (L ".Ln")),
    ins (.ADD_e (w := .W64) .X0 .X0 (immE (.lo12 (L ".Ln")))), ret] }) ==
  ["reference sections[0].items[0]", "reference sections[0].items[1]"]
#guard errs (toUnloaded { name := .data, items := [wordAt 8 (L ".Ln"), wordAt 4 (rel (L ".Ln"))] }) ==
  ["reference sections[0].items[0]", "reference sections[0].items[1]"]
#guard errs (toUnloaded { name := .custom ".nl2" { alloc := false }, items := [wordAt 8 (L ".Ln")] }) == []

-- P2: 4-byte data words with an addend in `[-2^31, 2^31)` (GNU as rejects `.Lx+2^32`, absolute
-- or relative, black box), within the label's section (step 16.4): `.Lx` 2 GiB and 8 bytes into
-- a 6 GiB `.bss`, so that `.Lx - 2^31 - 1` is still in the section and only the signed bound
-- refuses it.
def bigBss : AArch64Asm.Section :=
  { name := .bss, items := [.zero (2 ^ 31 + 8), Item.label ".Lx", .zero (2 ^ 32)] }
def words (items : List AArch64Asm.Item) : AArch64Asm.Program :=
  { sections := [{ name := .data, items }, bigBss], symbols := [] }
#guard errs (words [wordAt 4 (plus ".Lx" 4294967296), wordAt 4 (rel (plus ".Lx" 4294967296)),
    wordAt 4 (plus ".Lx" (-2147483649))]) ==
  ["reference sections[0].items[0]", "reference sections[0].items[1]", "reference sections[0].items[2]"]
#guard errs (words [wordAt 4 (plus ".Lx" 2147483639), wordAt 4 (rel (plus ".Lx" (-2147483648))),
    wordAt 8 (plus ".Lx" 4294967296), wordAt 8 (rel (plus ".Lx" 4294967296))]) == []
-- A 4-byte word to a local label: GNU as folds it into the section symbol with the addend
-- `.Lx`'s offset plus `A` and refuses it unless that is in `(-2^32, 2^32)`, absolute or relative
-- (black box, 2.42, 2.45.1, 2.46: "value of 0000000100000000 too large for field of 4 bytes").
-- `.Lx` is at `2^31 + 8`: `A = 2^31 - 9` gives `2^32 - 1`, accepted; `2^31 - 8` gives `2^32`,
-- refused, though the addend and the address are within their bounds. A global `.Lx`, which
-- `as` keeps in the relocation, is not folded.
#guard errs (words [wordAt 4 (plus ".Lx" 2147483640), wordAt 4 (rel (plus ".Lx" 2147483640))]) ==
  ["reference sections[0].items[0]", "reference sections[0].items[1]"]
#guard errs (words [wordAt 4 (plus ".Lx" 2147483639), wordAt 4 (rel (plus ".Lx" 2147483639))]) == []
#guard (checkErrors {} (words [wordAt 4 (plus ".Lx" 2147483640)])).toList.map toString ==
  ["sections[0].items[0]: .4byte .Lx+2147483640: the 4-byte word to \".Lx\"+2147483640: \
    GNU as folds it to section .bss plus 4294967296 (the offset of \".Lx\" plus the addend), which is \
    not in (-2^32, 2^32), and refuses it"]
-- A global label, which `as` keeps in the relocation, is not folded: only the addend is bounded.
def bigBssG : AArch64Asm.Section :=
  { name := .bss, items := [.zero (2 ^ 31 + 8), Item.label "gx", .zero (2 ^ 32)] }
def wordsGlobal (items : List AArch64Asm.Item) : AArch64Asm.Program :=
  { sections := [{ name := .data, items }, bigBssG],
    symbols := [{ name := "gx", type := .object, definition := some (.atLabel (.bytes 8)) }] }
#guard errs (wordsGlobal [wordAt 4 (plus "gx" 2147483647),
  wordAt 4 (rel (plus "gx" 2147483647))]) == []
-- A local label of a mergeable section with a nonzero addend: `as` keeps the label in the
-- relocation, so only the addend is checked (black box: `.2byte .Lx+1` with `.Lx` at `2^16` in
-- `.rodata.cst8` is a relocation against `.Lx`); with a zero addend it folds and refuses.
def mergeBig : AArch64Asm.Section :=
  { name := .rodataCst8, items := [.zero (2 ^ 32), Item.label ".Lm", .zero 8] }
def wordsMerge (items : List AArch64Asm.Item) : AArch64Asm.Program :=
  { sections := [{ name := .data, items }, mergeBig], symbols := [] }
#guard errs (wordsMerge [wordAt 4 (plus ".Lm" 1), wordAt 4 (plus ".Lm" 8)]) == []
#guard errs (wordsMerge [wordAt 4 (L ".Lm")]) == ["reference sections[0].items[0]"]
-- A PC-relative word keeps the label too, even with a zero addend (black box: `.2byte .Lm-.`
-- with `.Lm` at `2^16` in `.rodata.cst8` is a relocation against `.Lm`).
#guard errs (wordsMerge [wordAt 4 (rel (L ".Lm"))]) == []
-- A local common symbol is folded like a local label, at its offset in `.bss` (black box: a
-- local `x` at `2^16` of `.bss`, `.2byte x` is refused).
def commBss (loc : Bool) (items : List AArch64Asm.Item) : AArch64Asm.Program :=
  let c : Symbol := { name := "cx", type := .object, definition := some (.common 8 8) }
  { sections := [{ name := .data, items }, { name := .bss, items := [.zero (2 ^ 32)] }],
    symbols := [if loc then { c with binding := .«local» } else c] }
#guard errs (commBss true [wordAt 4 (L "cx")]) == ["reference sections[0].items[0]"]
#guard errs (commBss true [wordAt 8 (L "cx")]) == []
-- At the boundary: `.bss` holds `2^32 - 1` bytes, so a local common aligned to 1 is at
-- `2^32 - 1` (in range) and one aligned to 8 at `2^32` (out of range). Both the aligned start
-- (not the cursor, nor the symbol's end) and the addend count.
def commEdge (al : Nat) (items : List AArch64Asm.Item) : AArch64Asm.Program :=
  let c : Symbol :=
    { name := "cx", binding := .«local», type := .object, definition := some (.common 8 al) }
  { sections := [{ name := .data, items }, { name := .bss, items := [.zero (2 ^ 32 - 1)] }],
    symbols := [c] }
#guard errs (commEdge 1 [wordAt 4 (L "cx")]) == []
#guard errs (commEdge 1 [wordAt 4 (plus "cx" 1)]) == ["reference sections[0].items[0]"]
#guard errs (commEdge 8 [wordAt 4 (L "cx")]) == ["reference sections[0].items[0]"]
#guard errs (commEdge 8 [wordAt 8 (L "cx")]) == []
-- A word relative to itself to a label of its own section, which `as` resolves: `as` checks the
-- same value, global or not (black box), but the structural checker already refuses such a word
-- in a section of `2^31` bytes or more (`wordMayOverflow`), so the value is in range.
def selfRel (a : Int64) (glob : Bool) : AArch64Asm.Program :=
  let y : Symbol := { name := "ly", type := .object, definition := some (.atLabel (.bytes 8)) }
  { sections := [{ name := .data, items := [.zero (2 ^ 31 - 8), wordAt 4 (rel (plus "ly" a)),
      Item.label "ly", .zero 8] }],
    symbols := [if glob then y else { y with binding := .«local» }] }
#guard [false, true].all fun g =>
  (checkErrors {} (selfRel 4 g)).toList.map toString == ["sections[0].items[1]: wordMayOverflow 4"]
#guard errs (words [wordAt 8 (plus ".Lx" (-2147483649)), wordAt 8 (plus ".Lx" (-2147483656))]) == []

-- P2: an `adrp` addend in `[-2^31, 2^31)` (GNU ld rejects `adrp x0, .Lx+2^32` at `.Lx`, black box).
def adrpTo (k : Int64) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := [ins (.ADRP .X0 (plus ".Lx" k)), ret] }, bigBss],
    symbols := [] }
#guard errs (adrpTo 4294967296) == ["reference sections[0].items[0]"]
#guard errs (adrpTo 2147483647) == [] && errs (adrpTo (-2147483648)) == []
-- Step 16.4: the address stays within the label's section (here `.text`, of 8 bytes).
#guard errs (text [Item.label ".Lx", ins (.ADRP .X0 (plus ".Lx" 2147483647)), ret]) ==
  ["reference sections[0].items[1]"]
#guard errs (text [Item.label ".Lx", ins (.ADRP .X0 (plus ".Lx" 8)), ret]) == []
#guard errs (text [Item.label ".Lx", ins (.ADRP .X0 (plus ".Lx" 9)), ret]) ==
  ["reference sections[0].items[1]"]

/-! ## Programs for `tests/aarch64/layout.sh` -/

/-- Checked programs, printed and assembled by `tests/aarch64/layout.sh`. -/
def printed' : List (String × AArch64Asm.Program) :=
  [("concat", concat), ("cascade", cascade), ("chain", chain), ("shrink", shrink), ("grow", grow),
   ("samename", sameName 100), ("samenamefar", sameNameFar),
   ("bal", text [ins (.B_cond .AL (L ".Lt")), ins (.B_cond .NV (L ".Lt")), .zero (2 ^ 20 - 4),
     Item.label ".Lt", ret]),
   ("adr", text [adr (L ".Lt"), .zero (2 ^ 20 - 5), Item.label ".Lt", Item.int 1 0, .align 2 .explicit,
     Item.label ".Lb", .zero (2 ^ 20 - 4), adr (L ".Lb"), ret]),
   ("aligned", aligned), ("sample", sample), ("localcomms", localComms),
   ("extent", extent (2 ^ 20 + 8)), ("extentshort", extent 4), ("lo12", lo12Moved 16),
   ("alias", folded wWeak (.sub (L ".Lw") (L ".Lz"))),
   ("words", words [wordAt 4 (plus ".Lx" 2147483639), wordAt 4 (rel (plus ".Lx" 2147483639)),
     wordAt 4 (rel (plus ".Lx" (-2147483648)))]),
   ("wordsglobal", wordsGlobal [wordAt 4 (plus "gx" 2147483647),
     wordAt 4 (rel (plus "gx" 2147483647))]),
   ("commedge", commEdge 1 [wordAt 4 (L "cx")])] ++
  (condClasses.zipIdx.flatMap fun ((b, r), k) =>
    [(s!"fwd{k}", fwd b (r - 8)), (s!"fwd{k}r", fwd b (r - 4)), (s!"bwd{k}", bwd b r),
     (s!"bwd{k}r", bwd b (r + 4))])

/-- Programs `as` must reject as printed, unrelaxed: one word past each conditional branch's
range, and `adr`'s, and a 4-byte word whose folded value is `2^32` (`foldedWordIssue`). -/
def rejected : List (String × AArch64Asm.Program) :=
  (condClasses.zipIdx.flatMap fun ((b, r), k) =>
    [(s!"fwd{k}", fwd b (r - 4)), (s!"bwd{k}", bwd b (r + 4))]) ++
  [("adrfwd", text [adr (L ".Lt"), .zero (2 ^ 20 - 4), Item.label ".Lt", Item.int 1 0]),
   ("adrbwd", bwd adr (2 ^ 20 + 4)),
   ("wordsfold", words [wordAt 4 (plus ".Lx" 2147483640)]),
   ("wordsfoldrel", words [wordAt 4 (rel (plus ".Lx" 2147483640))]),
   ("wordsfoldcomm", commEdge 8 [wordAt 4 (L "cx")])]

#guard printed'.all fun (_, p) => ok p
#guard rejected.all fun (_, p) => p.check == []

/-! ## The text of the errors -/

/-- The errors of `check`, as the command-line tool prints them. -/
def errText (p : AArch64Asm.Program) (t : Target := {}) : List String :=
  match check t p with
  | .ok _ => []
  | .error es => es.toList.map toString

-- A form issue prints as its message, not as a Lean value, and an instruction the form check
-- refuses for the encoder's reason has no second line from the encoder.
#guard errText (text [ins (.LDR (w := .W64) .X0 (.lit (.addr { label := ".Lc" }))),
    Item.label ".Lc"]) ==
  ["sections[0].items[0]: a literal load (`ldr Rt, label` or `=value`), not supported"]
#guard (errText (text [ins (.ADRP .X0 (.sym .gottprel "t"))])).head? ==
  some "sections[0].items[0]: a TLS relocation modifier outside the operators `:gottprel:`, \
    `:gottprel_lo12:`, `:tlsdesc:`, `:tlsdesc_lo12:`, `:tprel_hi12:` and `:tprel_lo12_nc:` of a \
    symbol"
#guard errText (withRefs [ins (.ADRP .X0 (L "ext"))]) ==
  ["sections[0].items[0]: adrp x0, ext: a direct reference to \"ext\", which is not defined in \
    this program (it may be in a shared library): reach it through its GOT slot (adrp Xd, \
    :got:ext; ldr Xd, [Xd, :got_lo12:ext])"]
#guard errText (text [ins (.ADD_e (w := .W64) .X0 .X1 (.imm ⟨.lo12 (L ".Lm"), .S12⟩)),
    Item.label ".Lm"]) ==
  ["sections[0].items[0]: :lo12: outside `add #imm` and single load, store or `prfm` offsets"]
#guard errText (text [ins (.B (.add (.int64 4) (.int64 4)))]) ==
  ["sections[0].items[0]: a branch or adr target other than a label plus addend or a literal \
    displacement (Kraken reads any other integer expression as an absolute address)"]
def badWord : AArch64Asm.Program :=
  { sections := [{ name := .data, items := [.kraken (.word 2 (L "x"))] }], symbols := [{ name := "x" }] }
#guard errText badWord ==
  ["sections[0].items[0]: a data word outside the supported shapes (1, 2, 4 or 8 bytes: an \
    integer expression or a - b, of any of those widths; sym + k or sym + k - ., of 4 or 8 \
    bytes; no relocation operators)"]
-- An architecture rule prints as its message too (after the core's own error for the label).
#guard errText (text [Item.label "$d", ret]) == ["sections[0].items[0]: labelNotSymbol \"$d\"",
  "sections[0].items[0]: the name \"$d\" is reserved for AAELF64 mapping symbols ($x, $d, \
    $x.…, $d.…)"]

-- A literal load whose pool value has a relocation modifier: both restrictions are reported.
#guard (errText (text [ins (.LDR (w := .W64) .X0 (.lit (.pool { expr := .lo12 (.sym .got "g") })))]
    )).take 2 ==
  ["sections[0].items[0]: a literal load (`ldr Rt, label` or `=value`), not supported",
   "sections[0].items[0]: the GOT modifier outside `adrp Xd, :got:s` and the unsigned offset of a 64-bit `ldr Xt, [Xn, :got_lo12:s]`"]
-- The encoder's error is left out only when a form issue gives its reason. A relocation
-- modifier does not hide the other issue of its operand (`:lo12:` with `lsl #12`); a missing
-- addressing mode is reported once; an independent encoder error stays.
#guard (errText (text [ins (.ADD_e (w := .W64) .X0 .X1 (.imm ⟨.lo12 (.sym .got "g"), .S12⟩))])
    ).take 2 ==
  ["sections[0].items[0]: the GOT modifier outside `adrp Xd, :got:s` and the unsigned offset of a 64-bit `ldr Xt, [Xn, :got_lo12:s]`",
   "sections[0].items[0]: :lo12: outside `add #imm` and single load, store or `prfm` offsets"]
-- A modifier whose place is otherwise fine: the modifier alone, and no encoder line.
#guard (errText (text [ins (.ADD_e (w := .W64) .X0 .X1 (.imm ⟨.lo12 (.sym .got "g"), .S0⟩))])
    ).take 1 ==
  ["sections[0].items[0]: the GOT modifier outside `adrp Xd, :got:s` and the unsigned offset of a 64-bit `ldr Xt, [Xn, :got_lo12:s]`"]
#guard !(errText (text [ins (.ADD_e (w := .W64) .X0 .X1 (.imm ⟨.lo12 (.sym .got "g"), .S0⟩))])
    ).any (·.startsWith "sections[0].items[0]: unsupported")
-- Beside the current instruction's address only the outer operator's place is judged: the
-- `:lo12:` with `lsl #12` covers the encoder's error (it refuses the shift first); without the
-- shift the encoder's error is kept.
#guard errText (text [ins (.ADD_e (w := .W64) .X0 .X1
    (.imm ⟨.lo12 .before_current_instruction, .S12⟩))]) ==
  ["sections[0].items[0]: the current instruction's address, not supported (Kraken prints it as `.`)",
   "sections[0].items[0]: :lo12: outside `add #imm` and single load, store or `prfm` offsets"]
#guard errText (text [ins (.ADD_e (w := .W64) .X0 .X1
    (.imm ⟨.lo12 .before_current_instruction, .S0⟩))]) ==
  ["sections[0].items[0]: the current instruction's address, not supported (Kraken prints it as `.`)",
   "sections[0].items[0]: unsupported: :lo12:. in this field"]
#guard errText (text [ins (.PRFM .pldl1keep (pre .X0 8))]) ==
  ["sections[0].items[0]: a pre- or post-indexed `prfm` (no such addressing mode)"]
#guard errText (text [ins (.LDP (w := .W64) .X0 .X1 (roff .X2 RegOrZr.X3 .UXTX .E3))]) ==
  ["sections[0].items[0]: a register offset in a load or store pair (no such addressing mode)"]
#guard errText (text [ins (.LDP (w := .W64) .X0 .X0 (roff .X2 RegOrZr.X3 .UXTX .E3))]) ==
  ["sections[0].items[0]: a register offset in a load or store pair (no such addressing mode)",
   "sections[0].items[0]: unencodable: ldp: loading the same register twice is unpredictable"]
-- Every error is one line: the names and instructions an error quotes have their control
-- characters escaped (a mapping-symbol name, the code-model rule's instruction).
#guard (errText (text [Item.label "$d.bad\nname", ret])).getLast? == some
  "sections[0].items[0]: the name \"$d.bad\\x0aname\" is reserved for AAELF64 mapping symbols \
    ($x, $d, $x.…, $d.…)"
/-- `text` with the undefined symbol `l` declared. -/
def textExt (l : String) (items : List AArch64Asm.Item) : AArch64Asm.Program :=
  { text items with symbols := [{ name := l }] }
#guard (errText (textExt "a\nb" [ins (.ADRP .X0 (.label "a\nb"))])).all (!·.contains '\n')
-- The Unicode line separators too.
#guard (errText (textExt "a\u2028b\u0085c" [ins (.ADRP .X0 (.label "a\u2028b\u0085c"))])).getLast?.map
  (·.startsWith "sections[0].items[0]: adrp x0, \"a\\u2028b\\x85c\": ") == some true
-- Kraken prints a name that is not an identifier quoted, and one holding a newline as `\n` after a
-- backslash, which GNU `as` rejects (`Kraken.AArch64.Print.symbol`).
#guard (errText (textExt "a\nb" [ins (.ADRP .X0 (.label "a\nb"))])).getLast?.map (·.startsWith
  "sections[0].items[0]: adrp x0, \\\"a\\nb\": ") == some true
-- The encoder's messages escape control characters, so each stays on one line.
#guard (match checkInstr [] ⟨.W64, .MOVZ x0 (.label "a\nb") .LSL0⟩ with
  | .error e => toString e == "unsupported: \\\"a\\nb\" in this field"
  | .ok _ => false)

end A64LayoutTests
