/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import A64ProgramTests

/-!
# The printed AArch64 test programs (`lake exe a64-printed DIR`)

Writes the programs of `A64ProgramTests` (`forms`, `pauthForms`, `sample`) as GNU `as` source
into `DIR`, one `NAME.s` each, and `DIR/sizes`: a line `NAME SIZE` per program, with the size
of its `.text` in bytes (4 per instruction, plus the alignment padding). `tests/aarch64/printed.sh`
assembles each with the AArch64 `as --fatal-warnings` and compares the size, which catches a
literal pool, zero padding or any other bytes `as` would add. `pauthForms` is printed after
`.arch_extension pauth`, which `as` needs for `retaa`/`retab`.
-/

open VerifiedAsm A64ProgramTests

/-- The size of the `.text` sections: every instruction is 4 bytes, and an alignment item pads
to its boundary (the programs' code is 4-aligned and holds no data). -/
def textSize (p : AArch64Asm.Program) : Nat :=
  p.sections.foldl (init := 0) fun off s =>
    if s.name != .text then off else
    s.items.foldl (init := off) fun off it => match it with
      | .kraken (.instr _) => off + 4
      | .align k _ => off + (2 ^ k - off % 2 ^ k) % 2 ^ k
      | _ => off

def programs : List (String × String × AArch64Asm.Program) :=
  [("forms", "", forms), ("pauth", "\t.arch_extension pauth\n", pauthForms), ("sample", "", sample)]

def main (args : List String) : IO UInt32 := do
  let [dir] := args | IO.eprintln "usage: a64-printed DIR"; return 2
  IO.FS.createDirAll dir
  let mut sizes := ""
  for (name, pre, p) in programs do
    IO.FS.writeFile (System.FilePath.mk dir / s!"{name}.s") (pre ++ p.print)
    sizes := sizes ++ s!"{name} {textSize p}\n"
  IO.FS.writeFile (System.FilePath.mk dir / "sizes") sizes
  return 0
