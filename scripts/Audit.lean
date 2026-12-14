/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Audit of forbidden constructs in theorem dependencies

For every declaration in a module under the requested roots (default `X86Asm.*`) — every
theorem, and also every definition, since building blocks carry their proofs in definitions —
walk the transitive closure of constants its type and value mention, and report:

* any axiom other than Lean's built-in `propext`, `Classical.choice` and `Quot.sound`
  (this catches `sorryAx` and `Lean.ofReduceBool`, i.e. `sorry` and `native_decide`);
* any constant tagged `@[extern]` or `@[implemented_by]` that is not from Lean core
  (`Init`, `Std`, `Lean`). Core's `@[extern]` functions, such as `Nat.add`, are trusted
  like core's `IO` primitives: their kernel definitions are ordinary Lean terms.

It also reports any constant *declared* in this repository that is an axiom or carries
`@[extern]`/`@[implemented_by]`.

Usage: `lake exe audit [--theorems-only] [Module ...]` (defaults to `X86Asm`); a module is
given by name or by its source path (`X86Asm/Cli.lean`).
`--theorems-only` walks the dependencies of theorems only; it is for test code, which may
run Kraken's runtime parser. Exit code 1 on failure.
-/

open Lean

namespace Audit

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isCoreModule (m : Name) : Bool :=
  match m.getRoot with
  | `Init | `Std | `Lean => true
  | _ => false


def moduleOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map fun i => env.header.moduleNames[i.toNat]!

/-- Lean generates `T.ctorIdx` for each inductive `T`, implemented by `T.ctorIdx._impl`.
This is compiler-generated, not user code, so it is exempt. -/
def isGeneratedCtorIdx (env : Environment) (n : Name) (impl : Name) : Bool :=
  match n with
  | .str t "ctorIdx" => impl == n ++ `_impl && (env.find? t).any (·.isInductive)
  | _ => false

def hasRuntimeOverride (env : Environment) (n : Name) : Bool :=
  isExtern env n ||
    match Compiler.implementedByAttr.getParam? env n with
    | some impl => !isGeneratedCtorIdx env n impl
    | none => false

/-- Problems with a single constant reached from a theorem. -/
def problemsOf (env : Environment) (n : Name) (ci : ConstantInfo) : List String :=
  let axiomProblem :=
    match ci with
    | .axiomInfo _ => if allowedAxioms.contains n then [] else [s!"axiom {n}"]
    | _ => []
  let core := (moduleOf env n).map isCoreModule |>.getD false
  let overrideProblem :=
    if !core && hasRuntimeOverride env n then [s!"@[extern]/@[implemented_by] on {n}"] else []
  axiomProblem ++ overrideProblem

/-- Transitive dependency closure of `root`, returning the problems found. -/
partial def auditTheorem (env : Environment) (root : Name) : List String := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  let mut problems : Array String := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    problems := problems ++ (problemsOf env n ci).toArray
    let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
      -- As in `#print axioms`: an inductive type depends on its constructors.
      ++ (match ci with | .inductInfo v => v.ctors.toArray | _ => #[])
    for d in deps do
      unless seen.contains d do stack := stack.push d
  return problems.toList

end Audit

/-- A module argument: a source path (`X86Asm/Cli.lean`, relative to its source directory), named
from its components as Lake names modules (so `VerifiedAsm/α.lean` and names with spaces
survive), or a module name (`X86Asm.Cli`). -/
def moduleArg (a : String) : Name :=
  if a.endsWith ".lean" then
    ((a.dropSuffix ".lean").toString.splitOn "/").foldl Name.mkStr .anonymous
  else a.toName

open Audit in
unsafe def main (args : List String) : IO UInt32 := do
  let theoremsOnly := args.contains "--theorems-only"
  let args := args.filter (· != "--theorems-only")
  let mods := if args.isEmpty then [`X86Asm] else args.map moduleArg
  -- Declarations are audited when their module shares a root with a requested module.
  let roots := mods.map Name.getRoot
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.map fun m => { module := m }).toArray {} (trustLevel := 1024)
    (loadExts := true)
  let mut failures := 0
  let mut checked := 0
  for (n, ci) in env.constants.toList do
    let some m := moduleOf env n | continue
    unless roots.contains m.getRoot do continue
    -- Declarations of this repository: no axioms, no runtime overrides.
    if let .axiomInfo _ := ci then
      IO.eprintln s!"{m}: declares axiom {n}"; failures := failures + 1
    if hasRuntimeOverride env n then
      IO.eprintln s!"{m}: {n} has @[extern]/@[implemented_by]"; failures := failures + 1
    let isThm := ci matches .thmInfo _
    if isThm || !theoremsOnly then
      checked := checked + 1
      let kind := if isThm then "theorem" else "declaration"
      for p in auditTheorem env n do
        IO.eprintln s!"{m}: {kind} {n} depends on {p}"; failures := failures + 1
  IO.println s!"audit: {checked} declarations checked, {failures} problems"
  return if failures == 0 then 0 else 1
