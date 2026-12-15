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
section name; `NAME.branches`, a line `SECTION OFFSET DESTINATION` per branch or `adr` of the
checked program that `as` resolves (a literal displacement, or a local label of its own section
name), at the checked program's layout, for the disassembly to confirm both instructions of
each relaxed pair; and `NAME.symsizes`, a line `SYMBOL SIZE` per symbol of a literal size (after
relaxation). The names are listed in `DIR/programs`. Each program of `A64LayoutTests.rejected` is written
unchecked (unrelaxed) as `NAME.reject.s`, listed in `DIR/rejected`. `tests/aarch64/layout.sh`
assembles them all.
-/

open VerifiedAsm AArch64Asm A64LayoutTests

/-- The branches and `adr`s that `as` resolves in the checked program of `p` (a literal
displacement, or a local label of the branch's own section name), with their section offsets
and destinations (`SECTION OFFSET DESTINATION` lines), from `p` at the layout `check` chose
(`Layout.finalLayout p`), not from the rewritten program: a relaxed conditional at `o` must go
to `o + 8`, past the `b` at `o + 4`, which must go to the target (`b.al`/`b.nv`: the `b` at
`o`). -/
def branchLines (p : AArch64Asm.Program) : String :=
  let L := Layout.finalLayout p
  let N := Interface.names p
  let R := Layout.relaxedAt (Layout.relaxFlags p)
  String.join <| (Interface.placed p L).flatMap fun (s, pos, it, off) => match it with
    | .kraken (.instr i) =>
      let dest? : Option Int := do
        let c ← Interface.targetClass i
        match c.target with
        | .int64 k => some (off + k.toInt)
        | t => do
          let (l, a) ← AArch64.labelAddend t
          guard (Layout.localIn N.secs N.ex s.name.name l)
          let (_, o) ← L.labels[l]?
          some (o + a)
      let sec := s.name.name
      match dest? with
      | none => []
      | some d =>
        if R pos && (Layout.relaxInstr i).length == 2 then
          [s!"{sec} {off} {off + 8}\n", s!"{sec} {off + 4} {d}\n"]
        else [s!"{sec} {off} {d}\n"]
    | _ => []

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
      IO.FS.writeFile (d / s!"{name}.branches") (branchLines p)
      IO.FS.writeFile (d / s!"{name}.symsizes") (String.join (c.program.symbols.filterMap fun sym =>
        match sym.definition with
        | some (.atLabel (.bytes n) _) => some s!"{sym.name} {n}\n"
        | _ => none))
      names := names ++ s!"{name}\n"
  IO.FS.writeFile (d / "programs") names
  let mut rej := ""
  for (name, p) in rejected do
    IO.FS.writeFile (d / s!"{name}.reject.s") p.print
    rej := rej ++ s!"{name}\n"
  IO.FS.writeFile (d / "rejected") rej
  return 0
