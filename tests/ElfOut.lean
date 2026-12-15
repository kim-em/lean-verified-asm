/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Elf.Object
import CommentProbe

/-!
# Test programs, printed and as direct objects

Every harness generator writes each test program through these helpers: `BASE.s` (the
printed source, which the harness assembles with `as`) and `BASE.lxa.o` (the object written
directly, `Program.encodeObject`), and with `keepLocals` also `BASE-L.lxa.o` (every label a
local symbol, as `as -L` keeps them). Under `LXA_EMIT=obj` the harnesses link the direct
objects instead of `as`'s, and `tests/elf/compare.py --pairs` compares every pair
(PLAN.md, Testing item 8). `ElfOutChecked` has the same for a `CheckedProgram`. Under
`LXA_COMMENT_PROBE` both also check that comments change nothing (`CommentProbe`).
-/

open X86Asm VerifiedAsm

namespace ElfOut

/-- Write `base.s` with `p.print opts` and the direct objects (see the module documentation).
With `allowRefusal := some m`, a refusal whose message contains `m` and names the `as` path is
recorded in `base.lxa.refused` (which `compare.py --pairs` lists and counts) instead of failing;
harnesses use it only for fixtures of forms the writer refuses by design, with `m` naming the
expected cause. -/
def writeProgram (base : String) (p : X86Asm.Program) (opts : PrintOptions := {})
    (keepLocals : Bool := false) (allowRefusal : Option String := none) : IO Unit := do
  IO.FS.writeFile (base ++ ".s") (p.print opts)
  CommentProbe.hook base p opts
  let o : Elf.ObjOptions := { cet := opts.cet, shstk := opts.shstk,
                              typedImports := opts.typedImports }
  match p.encodeObject o with
  | .ok b => IO.FS.writeBinFile (base ++ ".lxa.o") b
  | .error e =>
    let has (m : String) : Bool := (e.splitOn m).length > 1
    if allowRefusal.any has && has "use the `as` path" then
      IO.FS.writeFile (base ++ ".lxa.refused") (e ++ "\n")
      return
    throw (IO.userError s!"{base}: the object writer failed: {e}")
  if keepLocals then
    match p.encodeObject { o with keepLocals := true } with
    | .ok b => IO.FS.writeBinFile (base ++ "-L.lxa.o") b
    | .error e => throw (IO.userError s!"{base}: the object writer failed: {e}")

end ElfOut
