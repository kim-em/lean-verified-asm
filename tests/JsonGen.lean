/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import JsonTests
import A64JsonTests

/-!
# `json-gen DIR [--probes]`

Writes every generated sample program of `JsonTests.samples` as `DIR/<name>.json`, and
`DIR/index.json` listing them with their CLI flags and whether they pass `check`, for
`tests/json/run.py` (schema validation, and the CLI on the checkable ones). It also writes the
AArch64 program `DIR/a64-all-instrs.json` (`A64JsonTests.allProgram`, every constructor of
Kraken's AArch64 `Operation`), which `run.py` validates against the schema. With `--probes`
(only `run.py`'s probe checks read them) it also writes the probes, whose schema verdicts
`run.py` compares with the decoder's: `DIR/a64-register-probes.json` and
`DIR/x86-register-probes.json` (`A64JsonTests.registerProbesJson`,
`JsonTests.registerProbesJson`: instructions), and `DIR/a64-document-probes.json` and
`DIR/x86-document-probes.json` (`documentProbesJson`: whole documents). None is in
`index.json`, whose programs the x86-64
harnesses run through the CLI (`scripts/golden.sh`, `tests/comment-probe.sh`): the CLI does not
run AArch64 programs yet.
-/

open X86Asm VerifiedAsm JsonTests Lean

def main (args : List String) : IO UInt32 := do
  let (dir, probes) ← match args with
    | [dir] => pure (dir, false)
    | [dir, "--probes"] => pure (dir, true)
    | _ => IO.eprintln "usage: json-gen DIR [--probes]"; return 1
  IO.FS.createDirAll dir
  let mut index := #[]
  for s in samples do
    let .ok text := s.program.toJsonString
      | IO.eprintln s!"json-gen: {s.name}: cannot print"; return 1
    IO.FS.writeFile (System.FilePath.mk dir / s!"{s.name}.json") text
    index := index.push <| Json.mkObj [("name", s.name), ("flags", toJson s.flags),
      ("checks", s.checks)]
  let .ok text := A64JsonTests.allProgram.encodeJsonString
    | IO.eprintln "json-gen: a64-all-instrs: cannot print"; return 1
  IO.FS.writeFile (System.FilePath.mk dir / "a64-all-instrs.json") text
  if probes then
    for (name, j) in [("a64-register-probes", A64JsonTests.registerProbesJson),
        ("x86-register-probes", JsonTests.registerProbesJson),
        ("a64-document-probes", A64JsonTests.documentProbesJson),
        ("x86-document-probes", JsonTests.documentProbesJson)] do
      IO.FS.writeFile (System.FilePath.mk dir / s!"{name}.json") (j.compress ++ "\n")
  IO.FS.writeFile (System.FilePath.mk dir / "index.json") ((Json.arr index).pretty ++ "\n")
  return 0
