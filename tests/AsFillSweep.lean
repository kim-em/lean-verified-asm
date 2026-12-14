/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import ElfOut

/-!
# The assembler-fill sweep

`Item.align k .assembler` prints `.p2align k` with no fill, and in code sections the object
writer must reproduce the fill GNU `as` 2.46 chooses (`Elf.asCodeFill`). This sweep writes one
program with a code section per case, each holding a prelude, the alignment and a `ret`:

* every padding `n` at every alignment `2 ^ k` for `1 ≤ k ≤ 9` (so every `n < 512`), and a
  sample of paddings at `2 ^ 10` to `2 ^ 16`, around the thresholds and up to `2 ^ k - 1`;
* each in two contexts: after an instruction (the prelude is `n'` zero bytes then a `ret`) and
  after data (the prelude is zero bytes only);
* contexts that must not change the state: a label, `.loc`, CFI, an explicit-fill alignment, an
  assembler-fill `.p2align 0` and empty data (`.zero 0`, no bytes) after an instruction or
  after data; a section entry left after an instruction or data and entered again after the
  other in another section;
* the same alignments in a data section and in `.bss` (zeros, and nothing).

It writes `OUTDIR/asfill.s` and `OUTDIR/asfill.lxa.o` (`ElfOut.writeProgram`);
`tests/elf/asfill.sh` assembles the source and checks that every section is byte-identical to
`as`'s (with `as` 2.46 or later; an older `as` chooses other no-ops, so only the sizes are
compared) and compares the objects (`tests/elf/compare.py`).

Usage: `asfill-sweep OUTDIR`.
-/

open X86Asm VerifiedAsm Kraken.X64

namespace AsFillSweep

def ret : Item := Item.instr (.regular .W64 .W64 .ret false)

/-- A code section of its own. -/
def codeSec (i : Nat) : SectionName := .custom s!".t{i}" { exec := true }

/-- The paddings sampled at alignment `2 ^ k`. -/
def paddings (k : Nat) : List Nat :=
  if k ≤ 9 then List.range (2 ^ k)
  else [0, 1, 11, 12, 87, 88, 89, 90, 129, 130, 131, 132, 133, 2 ^ (k - 1) + 7, 2 ^ k - 2,
    2 ^ k - 1]

/-- A prelude reaching an offset `n` bytes below a multiple of `2 ^ k` (`2 ^ k` itself for
`n = 0` after an instruction), ending with an instruction (`instr`: zero bytes then a `ret`)
or with data (zero bytes only). -/
def prelude (k n : Nat) (instr : Bool) : List Item :=
  let off := (2 ^ k - n) % 2 ^ k
  if instr then
    let off := if off == 0 then 2 ^ k else off
    [Item.zero (off - 1), ret]
  else if off == 0 then [] else [Item.zero off]

/-- Items that print no data and no instruction, in a code section: they must leave the
state as it is. -/
def neutral : List (List Item) :=
  [[Item.label ".Lneutral"], [.loc 1 7 0], [.cfi .startproc, .cfi (.defCfaOffset 16), .cfi .endproc],
   [Item.align 0 .explicit], [Item.align 0 .assembler], [Item.zero 0], [Item.bytes ⟨#[]⟩],
   [Item.comment "neutral"]]

/-- The cases: one code section each, and the program. -/
def program : X86Asm.Program × Nat := Id.run do
  let mut secs : Array Section := #[]
  let mut i := 0
  for k in [1:17] do
    for n in paddings k do
      for instr in [true, false] do
        secs := secs.push { name := codeSec i, items := prelude k n instr ++ [Item.align k .assembler, ret] }
        i := i + 1
  -- Neutral items between the context and the alignment, at 3, 12, 13 and 100 bytes of padding.
  for (ns, j) in neutral.zipIdx do
    for n in [3, 12, 13, 100] do
      for instr in [true, false] do
        let ns := ns.map fun it => match it with
          | .kraken (.label l) => Item.label s!"{l}{i}_{j}"
          | it => it
        secs := secs.push { name := codeSec i, items := prelude 8 n instr ++ ns ++ [Item.align 8 .assembler, ret] }
        i := i + 1
  -- An explicit-fill alignment in between: from offset 1 it pads 3 bytes (`90`, `66 90`), then
  -- the assembler's fill pads 12.
  for instr in [true, false] do
    let items := prelude 2 3 instr ++ [Item.align 2 .explicit, Item.align 4 .assembler, ret]
    secs := secs.push { name := codeSec i, items }
    i := i + 1
  -- The state is per section: `.t{i}` is left after an instruction (or data), data (or an
  -- instruction) is written to another section, and `.t{i}` is entered again.
  for instr in [true, false] do
    let a := codeSec i
    let b := codeSec (i + 1)
    secs := secs.push { name := a, items := prelude 5 20 instr }
    secs := secs.push { name := b, items := prelude 5 20 (!instr) }
    secs := secs.push { name := a, items := [Item.align 5 .assembler, ret] }
    secs := secs.push { name := b, items := [Item.align 5 .assembler, ret] }
    i := i + 2
  -- Data and `@nobits` sections: zeros, and nothing.
  for k in [1:9] do
    secs := secs.push { name := .data, items := [Item.zero 1, Item.align k .assembler] }
    secs := secs.push { name := .bss, items := [Item.zero 1, Item.align k .assembler] }
  return ({ sections := secs.toList, symbols := [], files := ["asfill.c"] }, i)

end AsFillSweep

open AsFillSweep in
def main (args : List String) : IO UInt32 := do
  let dir ← match args with
    | [d] => pure d
    | _ => IO.eprintln "usage: asfill-sweep OUTDIR"; return 2
  IO.FS.createDirAll dir
  let (p, n) := program
  let errs := p.check
  unless errs.isEmpty do
    IO.eprintln s!"asfill-sweep: check rejects the program: {errs.take 3}"
    return 1
  -- Guard against a sweep that lost its cases.
  unless n ≥ 2 * 1022 + 2 * 7 * 16 do
    IO.eprintln s!"asfill-sweep: only {n} code sections"
    return 1
  ElfOut.writeProgram s!"{dir}/asfill" p
  IO.println s!"asfill-sweep: {n} code sections written"
  return 0
