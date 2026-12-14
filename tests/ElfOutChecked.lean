/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Interface
import CommentProbe

/-!
# Checked test programs, printed and as direct objects

`ElfOut.writeProgram` for a `CheckedProgram`: `print` and `encodeObject`.
-/

open X86Asm VerifiedAsm

namespace ElfOut

/-- The same for a checked program: `print` and `encodeObject`. -/
def writeChecked (base : String) (c : CheckedProgram) (keepLocals : Bool := false) : IO Unit := do
  IO.FS.writeFile (base ++ ".s") (print c)
  CommentProbe.hookChecked base c
  match encodeObject c with
  | .ok b => IO.FS.writeBinFile (base ++ ".lxa.o") b
  | .error e => throw (IO.userError s!"{base}: {e}")
  if keepLocals then
    match c.program.encodeObject { objOptions c with keepLocals := true } with
    | .ok b => IO.FS.writeBinFile (base ++ "-L.lxa.o") b
    | .error e => throw (IO.userError s!"{base}: the object writer failed: {e}")

end ElfOut
