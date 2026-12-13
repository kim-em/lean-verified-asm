/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Elf.Object

/-!
# Test programs, printed and as direct objects

Every harness generator writes each test program through these helpers: `BASE.s` (the
printed source, which the harness assembles with `as`) and `BASE.lxa.o` (the object written
directly, `Program.encodeObject`), and with `keepLocals` also `BASE-L.lxa.o` (every label a
local symbol, as `as -L` keeps them). Under `LXA_EMIT=obj` the harnesses link the direct
objects instead of `as`'s, and `tests/elf/compare.py --pairs` compares every pair
(PLAN.md, Testing item 8). `ElfOutChecked` has the same for a `CheckedProgram`.
-/

open LeanX86Asm

namespace ElfOut

/-- Write `base.s` with `p.print opts` and the direct objects (see the module documentation). -/
def writeProgram (base : String) (p : Program x86_64) (opts : PrintOptions := {})
    (keepLocals : Bool := false) : IO Unit := do
  IO.FS.writeFile (base ++ ".s") (p.print opts)
  let o : Elf.ObjOptions := { cet := opts.cet, shstk := opts.shstk }
  match p.encodeObject o with
  | .ok b => IO.FS.writeBinFile (base ++ ".lxa.o") b
  | .error e => throw (IO.userError s!"{base}: the object writer failed: {e}")
  if keepLocals then
    match p.encodeObject { o with keepLocals := true } with
    | .ok b => IO.FS.writeBinFile (base ++ "-L.lxa.o") b
    | .error e => throw (IO.userError s!"{base}: the object writer failed: {e}")

end ElfOut
