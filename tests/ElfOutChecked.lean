/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Interface

/-!
# Checked test programs, printed and as direct objects

`ElfOut.writeProgram` for a `CheckedProgram`: `print` and `encodeObject`.
-/

open LeanX86Asm

namespace ElfOut

/-- The same for a checked program: `print` and `encodeObject`. -/
def writeChecked (base : String) (c : CheckedProgram) (keepLocals : Bool := false) : IO Unit := do
  IO.FS.writeFile (base ++ ".s") (print c)
  match encodeObject c with
  | .ok b => IO.FS.writeBinFile (base ++ ".lxa.o") b
  | .error e => throw (IO.userError s!"{base}: {e}")
  if keepLocals then
    match c.program.encodeObject { objOptions c with keepLocals := true } with
    | .ok b => IO.FS.writeBinFile (base ++ "-L.lxa.o") b
    | .error e => throw (IO.userError s!"{base}: the object writer failed: {e}")

end ElfOut
