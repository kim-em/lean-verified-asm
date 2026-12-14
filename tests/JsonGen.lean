/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import JsonTests

/-!
# `json-gen DIR`

Writes every generated sample program of `JsonTests.samples` as `DIR/<name>.json`, and
`DIR/index.json` listing them with their CLI flags and whether they pass `check`, for
`tests/json/run.py` (schema validation, and the CLI on the checkable ones).
-/

open X86Asm VerifiedAsm JsonTests Lean

def main (args : List String) : IO UInt32 := do
  let [dir] := args | IO.eprintln "usage: json-gen DIR"; return 1
  IO.FS.createDirAll dir
  let mut index := #[]
  for s in samples do
    let .ok text := s.program.toJsonString
      | IO.eprintln s!"json-gen: {s.name}: cannot print"; return 1
    IO.FS.writeFile (System.FilePath.mk dir / s!"{s.name}.json") text
    index := index.push <| Json.mkObj [("name", s.name), ("flags", toJson s.flags),
      ("checks", s.checks)]
  IO.FS.writeFile (System.FilePath.mk dir / "index.json") ((Json.arr index).pretty ++ "\n")
  return 0
