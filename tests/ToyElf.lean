/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import ToyArch

/-!
# The toy AArch64 object

`toy-elf OUT` writes `ToyArch.toyObject`, the object the core's generic writer makes for
AArch64, to `OUT`, for `tests/elf/toy.sh` to check with `readelf`.
-/

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: toy-elf OUT"; return 2
  match ToyArch.toyObject with
  | .ok b => IO.FS.writeBinFile out b; return 0
  | .error e => IO.eprintln s!"toy-elf: {e}"; return 1
