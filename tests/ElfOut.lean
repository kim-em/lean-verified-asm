/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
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

/-- Write `base.s` with `p.print opts` and the direct objects (see the module documentation).
With `allowRefusal`, a refusal naming the `as` path is recorded in `base.lxa.refused` (which
`compare.py --pairs` lists and counts) instead of failing; harnesses use it only for fixtures
of forms the writer refuses by design. -/
def writeProgram (base : String) (p : Program x86_64) (opts : PrintOptions := {})
    (keepLocals : Bool := false) (allowRefusal : Bool := false) : IO Unit := do
  IO.FS.writeFile (base ++ ".s") (p.print opts)
  let o : Elf.ObjOptions := { cet := opts.cet, shstk := opts.shstk }
  match p.encodeObject o with
  | .ok b => IO.FS.writeBinFile (base ++ ".lxa.o") b
  | .error e =>
    if allowRefusal && (e.splitOn "use the `as` path").length > 1 then
      IO.FS.writeFile (base ++ ".lxa.refused") (e ++ "\n")
      return
    throw (IO.userError s!"{base}: the object writer failed: {e}")
  if keepLocals then
    match p.encodeObject { o with keepLocals := true } with
    | .ok b => IO.FS.writeBinFile (base ++ "-L.lxa.o") b
    | .error e => throw (IO.userError s!"{base}: the object writer failed: {e}")

end ElfOut
