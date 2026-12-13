/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Theorem statement dump

Prints `name : type` for every theorem declared in a module under the requested roots (default
`X86Asm.*`), with `pp.fullNames` and no width limit (so a statement's layout doesn't depend on
the length of its names), sorted by name; a private theorem is listed as `private` and its name
without the module prefix. Two dumps are compared to check that a refactor kept every
statement: milestone 13's renames, for example, must leave the dump unchanged apart from the
renamed names (compare after renaming and sorting).

Usage: `lake exe statements [Module ...]`, for example
`lake exe statements $(scripts/lean-modules.sh X86Asm) Main` (the umbrella module alone
does not import every module). Roots are matched as in `lake exe audit`: a
declaration is printed when its module shares a root with a requested module. Compiler- and
elaborator-generated theorems (`Name.isInternalDetail`, such as `_proof_1`, `match_1.eq_1` and
`_auxLemma`) are skipped, and so are the theorems Lean realizes on demand (`isRealized`): their
names and statements follow the elaborator, not the source.
-/

open Lean Meta

namespace Statements

/-- Theorems Lean realizes on demand (equation lemmas, `match` congruence lemmas, functional
induction principles): whether they exist depends on which proofs asked for them. -/
def isRealized (n : Name) : Bool :=
  n.components.any fun
    | .str _ s =>
      let num (p : String) := (s.dropPrefix? p).any fun r => !r.isEmpty && r.all Char.isDigit
      num "match_" || num "eq_" || num "congr_eq_" || s == "eq_def" || s == "eq_unfold" ||
        s == "induct" || s == "induct_unfolding" || s == "mutual_induct" || s == "fun_cases"
    | _ => false

def moduleOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map fun i => env.header.moduleNames[i.toNat]!

end Statements

open Statements in
unsafe def main (args : List String) : IO UInt32 := do
  let mods := if args.isEmpty then [`X86Asm] else args.map String.toName
  let roots := mods.map Name.getRoot
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.map fun m => { module := m }).toArray {} (trustLevel := 1024)
    (loadExts := true)
  let mut thms : Array (String × Expr) := #[]
  for (n, ci) in env.constants.toList do
    let some m := moduleOf env n | continue
    unless roots.contains m.getRoot do continue
    unless ci matches .thmInfo _ do continue
    -- A private theorem is listed under its user-facing name, marked `private`.
    let (shown, priv) := match privateToUserName? n with
      | some u => (u, true)
      | none => (n, false)
    if shown.isInternalDetail || isRealized shown then continue
    thms := thms.push ((if priv then "private " else "") ++ shown.toString, ci.type)
  thms := thms.qsort (fun a b => a.1 < b.1)
  let opts : Options := ({} : Options)
    |>.setBool `pp.fullNames true
  let ctx : Core.Context :=
    { fileName := "<statements>", fileMap := default, options := opts, maxHeartbeats := 0 }
  let out ← IO.getStdout
  for (n, ty) in thms do
    let (fmt, _) ← (MetaM.run' (ppExpr ty)).toIO ctx { env := env }
    -- No width limit, so that a statement's layout doesn't depend on the length of its names.
    out.putStrLn s!"{n} : {fmt.pretty 1000000}"
  IO.eprintln s!"statements: {thms.size} theorems"
  return 0
