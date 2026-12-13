/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Theorem statement dump

Prints every theorem declared in a module under the requested roots (default `X86Asm.*`),
sorted by name, as `name #hash : type`:

* `type` is printed with `pp.all` (every implicit and instance argument, universe levels,
  proofs, coercions and fully qualified names; no notation), with no depth, step or width
  limit, so that two statements that differ print differently;
* `hash` is the structural hash of the type (`Expr.hash`, which ignores binder names) after
  every constant's name is canonicalised: printed and read back, with the renames given by
  `--rename OLD=NEW` applied to the text, so that a dump taken before a rename can be compared
  with one taken after it, hash for hash.

A private theorem is listed as `private` and its name without the module prefix. Two dumps
are compared to check that a refactor kept every statement: milestone 13's renames, for
example, must leave the dump unchanged apart from the renamed names.

Usage: `lake exe statements [--rename OLD=NEW]... [Module ...]`, for example
`lake exe statements $(scripts/lean-modules.sh X86Asm) Main` (the umbrella module alone does
not import every module). Roots are matched as in `lake exe audit`: a declaration is printed
when its module shares a root with a requested module.

Skipped, by provenance: theorems with no declaration range (Lean generated them; a theorem
written in the source has one) that are reserved names (`isReservedName`: equation lemmas,
`eq_def`, functional induction principles, realized on demand, so whether they exist depends
on which proofs asked for them), auxiliary recursors and `noConfusion` declarations, or have
an internal name component (`_proof_1`, `_auxLemma`). Other generated theorems, such as a
structure's `injEq` and `sizeOf_spec`, are kept.
-/

open Lean Meta

namespace Statements

def moduleOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map fun i => env.header.moduleNames[i.toNat]!

/-- Whether the source declares `n` (it has a declaration range). -/
def hasRange (env : Environment) (n : Name) : Bool :=
  (declRangeExt.find? (level := .exported) env n).isSome ||
    (declRangeExt.find? (level := .server) env n).isSome

/-- A theorem Lean generated that the dump leaves out (see the module documentation). -/
def isGenerated (env : Environment) (n : Name) : Bool :=
  !hasRange env n &&
    (isReservedName env n || isAuxRecursor env n || isNoConfusion env n ||
      ((privateToUserName? n).getD n).isInternalDetail)

/-- A constant's name, printed, renamed and read back. -/
def canon (renames : List (String × String)) (n : Name) : Name :=
  (renames.foldl (fun t (a, b) => t.replace a b) n.toString).toName

def canonHash (renames : List (String × String)) (e : Expr) : UInt64 :=
  (e.replace fun
    | .const n us => some (.const (canon renames n) us)
    | _ => none).hash

end Statements

open Statements in
unsafe def main (args : List String) : IO UInt32 := do
  let rec split : List String → List (String × String) × List String
    | "--rename" :: r :: rest =>
      let (rs, ms) := split rest
      match r.splitOn "=" with
      | [a, b] => ((a, b) :: rs, ms)
      | _ => (rs, ms)
    | m :: rest => let (rs, ms) := split rest; (rs, m :: ms)
    | [] => ([], [])
  let (renames, args) := split args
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
    if isGenerated env n then continue
    -- A private theorem is listed under its user-facing name, marked `private`.
    let shown := match privateToUserName? n with
      | some u => "private " ++ u.toString
      | none => n.toString
    thms := thms.push (shown, ci.type)
  thms := thms.qsort (fun a b => a.1 < b.1)
  let opts : Options := ({} : Options)
    |>.setBool `pp.all true |>.setBool `pp.deepTerms true |>.set `pp.maxSteps (1000000000 : Nat)
    |>.setBool `pp.motives.all true |>.setBool `pp.instanceTypes true
  let ctx : Core.Context :=
    { fileName := "<statements>", fileMap := default, options := opts, maxHeartbeats := 0 }
  let out ← IO.getStdout
  for (n, ty) in thms do
    let (fmt, _) ← (MetaM.run' (ppExpr ty)).toIO ctx { env := env }
    -- No width limit, so that a statement's layout doesn't depend on the length of its names.
    out.putStrLn s!"{n} #{String.ofList (Nat.toDigits 16 (canonHash renames ty).toNat)} : {fmt.pretty 1000000}"
  IO.eprintln s!"statements: {thms.size} theorems"
  return 0
