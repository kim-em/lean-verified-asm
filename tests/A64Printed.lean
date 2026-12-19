/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import A64ProgramTests
import A64FrameTests
import A64VarargsTests
import A64BlockTests
import A64JumpTests

/-!
# The printed AArch64 test programs (`lake exe a64-printed DIR`)

Writes the programs of `A64ProgramTests` (`forms`, `pauthForms`, `gotForms`, `tlsForms`, `aligned`,
`sample`) and `A64FrameTests.framesProgram` (`frames`: `Frame.function`'s output for
configurations of every frame shape, with their CFI) and
`A64VarargsTests.vaProgram` (`varargs`: every shape of `va_start`'s code) and
`A64BlockTests.blocksProgram` (`blocks`: `Block.copy` and `Block.set` in every form) and
`A64JumpTests.jumpsProgram` (`jumps`, and `jumps-bti` with `bti j` case entries: dense switches
through `Jump.tableChecked`, both bound forms, up to 4096 cases; `jumps-far` with an unrelated
branch relaxed before them, with `NAME.slots`, a line `OFFSET ADDEND` in hexadecimal per table slot:
the `R_AARCH64_PREL32` relocation against `.text` it must have, at its `.rodata` offset) as GNU
`as` source into `DIR`, one `NAME.s`
each, and their `.text` layouts (`textLayout`): `DIR/sizes`,
a line `NAME SIZE` per program with the size of its `.text` in bytes, and `DIR/NAME.labels`, a
line `LABEL OFFSET` per label of its `.text`, and `DIR/NAME.map`, a line `OFFSET LENGTH x|d` per
range of `.text` that is code or data (`textMapping`, for the mapping symbols `$x`/`$d`). `tests/aarch64/printed.sh` assembles each with the
AArch64 `as --fatal-warnings` and compares both, which catches a literal pool, padding or any
other bytes `as` would add or leave out. `pauthForms` is printed after `.arch_extension pauth`,
which `as` needs for `retaa`/`retab`.
-/

open VerifiedAsm A64ProgramTests

def programs : List (String × String × AArch64Asm.Program) :=
  [("forms", "", forms), ("pauth", "\t.arch_extension pauth\n", pauthForms),
   ("got", "", gotForms), ("tls", "", tlsForms), ("aligned", "", aligned), ("sample", "", sample),
   ("frames", "", A64FrameTests.framesProgram),
   ("varargs", "", A64VarargsTests.vaProgram), ("blocks", "", A64BlockTests.blocksProgram),
   ("jumps", "", A64JumpTests.jumpsProgram .off), ("jumps-bti", "", A64JumpTests.jumpsProgram .on),
   ("jumps-far", "", A64JumpTests.jumpsProgram .on (far := true))]

def main (args : List String) : IO UInt32 := do
  let [dir] := args | IO.eprintln "usage: a64-printed DIR"; return 2
  IO.FS.createDirAll dir
  let mut sizes := ""
  for (name, pre, p) in programs do
    IO.FS.writeFile (System.FilePath.mk dir / s!"{name}.s") (pre ++ p.print)
    let (size, labels) := textLayout p
    sizes := sizes ++ s!"{name} {size}\n"
    IO.FS.writeFile (System.FilePath.mk dir / s!"{name}.labels")
      (String.join (labels.map fun (l, o) => s!"{l} {o}\n"))
    IO.FS.writeFile (System.FilePath.mk dir / s!"{name}.map")
      (String.join ((textMapping p).map fun (o, n, c) => s!"{o} {n} {c}\n"))
  IO.FS.writeFile (System.FilePath.mk dir / "sizes") sizes
  -- The jump tables' slots: the `PREL32` relocation each must have (`.rodata` offset, `.text`
  -- addend, in hexadecimal as `readelf` prints them).
  for (name, _, p) in programs do
    if name.startsWith "jumps" then
      IO.FS.writeFile (System.FilePath.mk dir / s!"{name}.slots")
        (String.join ((A64JumpTests.jumpsSlots p).map fun (o, a) =>
          s!"{String.ofList (Nat.toDigits 16 o)} {String.ofList (Nat.toDigits 16 a)}\n"))
  return 0
