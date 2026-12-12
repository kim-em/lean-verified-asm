/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm

open LeanX86Asm.Cli

/-- Entry point of `lean-x86asm`. The pipeline is not implemented yet: the stub
validates the command line and the input file's presence, then stops. -/
def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.println usage
    return 0
  match parse args with
  | .error e =>
    IO.eprintln s!"lean-x86asm: {e}\n{usage}"
    return 1
  | .ok opts =>
    unless ← System.FilePath.pathExists opts.input do
      IO.eprintln s!"lean-x86asm: cannot read '{opts.input}'"
      return 1
    IO.eprintln "lean-x86asm: the assembly pipeline is not implemented yet"
    return 2
