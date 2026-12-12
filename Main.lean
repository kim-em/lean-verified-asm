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
    let isFile ← try
        let isRegular := (← System.FilePath.metadata opts.input).type == .file
        -- Opening the file checks that it is readable.
        if isRegular then discard <| IO.FS.Handle.mk opts.input .read
        pure isRegular
      catch _ => pure false
    unless isFile do
      IO.eprintln s!"lean-x86asm: '{opts.input}' is not a readable file"
      return 1
    IO.eprintln "lean-x86asm: the assembly pipeline is not implemented yet"
    return 2
