/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import A64LayoutTests

/-!
# The checked AArch64 layout programs (`lake exe a64-layout DIR`)

Writes, into `DIR`, each program of `A64LayoutTests.printed'` after `check` (so relaxed) as GNU
`as` source `NAME.s`, with `NAME.labels`, a line `SECTION LABEL OFFSET` per label at the layout
`check` relaxed the program as given with (`Layout.finalLayout p`, so that `as` checks the
predicted layout, not only the relaxed program's), and `NAME.sizes`, a line `SECTION SIZE` per
section name; the names are listed in `DIR/programs`. Each program of `A64LayoutTests.rejected` is written
unchecked (unrelaxed) as `NAME.reject.s`, listed in `DIR/rejected`. `tests/aarch64/layout.sh`
assembles them all.
-/

open VerifiedAsm AArch64Asm A64LayoutTests

def main (args : List String) : IO UInt32 := do
  let [dir] := args | IO.eprintln "usage: a64-layout DIR"; return 2
  IO.FS.createDirAll dir
  let d := System.FilePath.mk dir
  let mut names := ""
  for (name, p) in printed' do
    match check {} p with
    | .error es =>
      IO.eprintln s!"a64-layout: {name} does not pass check: {es.toList.map toString}"; return 1
    | .ok c =>
      IO.FS.writeFile (d / s!"{name}.s") (print c)
      -- The layout `check` chose the rewrites with (review P2), not the relaxed program's own.
      let L := Layout.finalLayout p
      let labels := L.labels.toList.map fun (l, (s, o)) => s!"{s} {l} {o}\n"
      IO.FS.writeFile (d / s!"{name}.labels") (String.join labels)
      IO.FS.writeFile (d / s!"{name}.sizes")
        (String.join (L.sizes.toList.map fun (s, n) => s!"{s} {n}\n"))
      names := names ++ s!"{name}\n"
  IO.FS.writeFile (d / "programs") names
  let mut rej := ""
  for (name, p) in rejected do
    IO.FS.writeFile (d / s!"{name}.reject.s") p.print
    rej := rej ++ s!"{name}\n"
  IO.FS.writeFile (d / "rejected") rej
  return 0
