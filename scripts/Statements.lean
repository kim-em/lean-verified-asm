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
  the definitions named by `--unfold NAME` are unfolded and every constant's name is
  canonicalised: printed and read back, with the renames given by `--rename OLD=NEW` applied
  to the text, so that a dump taken before a rename can be compared with one taken after it,
  hash for hash. `--unfold` is for abbreviations a refactor introduces (the applications the
  unfolding makes are contracted): after milestone 13 retyped the x86-64 code over
  `X86Asm.Program := VerifiedAsm.Program x86_64`, `--unfold X86Asm.Program
  --rename VerifiedAsm.=X86Asm.` hashes a statement as it was before.

A private theorem is listed as `private` and its name without the module prefix. Two dumps
are compared to check that a refactor kept every statement: milestone 13's renames, for
example, must leave the dump unchanged apart from the renamed names.

Usage: `lake exe statements [--rename OLD=NEW]... [--unfold NAME]... [--erase NAME]...
[--explicit PREFIX]... [Module ...]`. Give every module of the libraries (an umbrella module
alone does not import every module), and every root to dump: the default is `X86Asm` alone, which leaves out the core `VerifiedAsm`. Roots are
matched as in `lake exe audit`: a declaration is printed when its module shares a root with a
requested module. Milestone 13.2's comparison with `ccede04`, for example, dumped the libraries,
`Main` and each test module `T` (`git ls-files` under `tests/`, without `AuditFixture/`):

```
lake exe statements $(scripts/lean-modules.sh X86Asm)                # at ccede04
lake exe statements Main
lake exe statements T
lake exe statements --rename VerifiedAsm.=X86Asm. --unfold X86Asm.Program \
  --unfold X86Asm.Item --unfold X86Asm.Section $(scripts/lean-modules.sh VerifiedAsm X86Asm)
lake exe statements --rename VerifiedAsm.=X86Asm. --unfold X86Asm.Program \
  --unfold X86Asm.Item --unfold X86Asm.Section Main                  # and each T the same way
```

Two more options are for a refactor that moves definitions into a generic structure the old one
extends, as milestone 16.2 rebased `X86Asm.Link.LinkModel` on `VerifiedAsm.Link.LinkCore D`:
`M.bind l` was `X86Asm.Link.LinkModel.bind M l` and is now
`@VerifiedAsm.Link.LinkCore.bind X86Asm.Link.Def (X86Asm.Link.LinkModel.toLinkCore M) inst l`.

* `--erase NAME`: an application of `NAME` to as many arguments as its type has binders (a
  parent-structure projection such as `X86Asm.Link.LinkModel.toLinkCore`) hashes as its last
  argument: `toLinkCore M` as `M`;
* `--explicit PREFIX`: an application of a constant whose name starts with `PREFIX` hashes with
  its explicit arguments only (the implicit, strict-implicit and instance arguments, the
  generic structure's parameters, are dropped).

Both forget something (which parent a field came from, the dropped arguments), so give only the
names the refactor introduced. Milestone 16.2 compared the dumps at `6e40d0b` and after it with
`--unfold Label --unfold Kraken.Label` on both sides (a binder whose type was inferred from a
field became `Kraken.Label` instead of x86-64's `Label`, both `String`), and after it with

```
--erase X86Asm.Link.LinkModel.toLinkCore --explicit VerifiedAsm.Link.LinkCore.
--rename VerifiedAsm.Link.LinkCore.=X86Asm.Link.LinkModel.
```

which hashes an x86-64 statement as it was before.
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

/-- `f` (a definition's value) applied to `args`, contracted: its leading `fun`s consume the
arguments, and an application whose head becomes a lambda by the substitution is contracted too
(`Expr.instantiateBetaRevRange`): with `abbrev ApplyAtZero (p : Nat → Prop) := p 0`,
`ApplyAtZero (fun _ => True)` is `True`, not `(fun _ => True) 0`. A β-redex the definition's
value has itself is kept. -/
def betaSubst (f : Expr) (args : Array Expr) : Expr :=
  let rec go : Expr → Nat → Expr
    | .lam _ _ b _, i + 1 => go b i
    | b, i =>
      -- `k` arguments consumed; the innermost binder (`#0`) is `args[k - 1]`.
      let k := args.size - i
      -- Arguments left over are applied with `Expr.beta`: the instantiated body may be a lambda
      -- (an argument substituted for the head, `abbrev PredAlias (p : Nat → Prop) := p`), and
      -- `PredAlias (fun _ => True) 0` is then `True`. `go` stopped at a body that is not a
      -- lambda, so this contracts only what the substitution made.
      (b.instantiateBetaRevRange 0 k args).beta (args.extract k args.size)
  go f args.size

/-- Unfold every constant of `unfolds` (abbreviations, given with their definitions) and
contract the applications the unfolding makes (`betaSubst`): `Alias Nat` with `abbrev Alias
(α : Type) := List α` is `List Nat`, not `(fun α => List α) Nat`. Only those: a β-redex the
statement itself has is kept. The traversal (`Core.transform`, top-down) has no depth bound:
the unfolded term is visited again, so arguments (`Alias (Alias Nat)`, nested to any depth)
and definitions mentioning another unfolded name are unfolded and contracted too. -/
def unfold (unfolds : List (Name × ConstantInfo)) (e : Expr) : CoreM Expr :=
  Core.transform e (pre := fun e => pure <|
    match e.getAppFn with
    | .const n us => match unfolds.lookup n with
      | some ci => .visit (betaSubst (ci.instantiateValueLevelParams! us) e.getAppArgs)
      | none => .continue
    | _ => .continue)

/-- The binder infos of a constant's type, outermost first (its leading `∀`s, not unfolded). -/
def binderInfos : Expr → List BinderInfo
  | .forallE _ _ b bi => bi :: binderInfos b
  | _ => []

/-- `--erase` and `--explicit` (see the module documentation): `erases` maps a name to the
number of binders of its type, `explicit` maps a name to its binder infos (for the constants
under an `--explicit` prefix). Bottom-up (`Core.transform`'s `post`), so that an erased
application's arguments have been rewritten already. -/
def erase (erases : List (Name × Nat)) (explicit : Name → Option (List BinderInfo)) (e : Expr) :
    CoreM Expr :=
  Core.transform e (post := fun e => pure <|
    match e.getAppFn with
    | .const n _ =>
      let args := e.getAppArgs
      match erases.lookup n with
      | some k =>
        if k ≥ 1 && args.size ≥ k then .done (mkAppN args[k - 1]! (args.extract k args.size))
        else .done e
      | none =>
        match explicit n with
        | some bis =>
          let kept := (args.zipIdx.filter fun (_, i) =>
            (bis[i]?.getD .default) matches .default).map (·.1)
          .done (mkAppN e.getAppFn kept)
        | none => .done e
    | _ => .done e)

def canonHash (renames : List (String × String)) (unfolds : List (Name × ConstantInfo))
    (erases : List (Name × Nat)) (explicit : Name → Option (List BinderInfo)) (e : Expr) :
    CoreM UInt64 := do
  return ((← erase erases explicit (← unfold unfolds e)).replace fun
    | .const n us => some (.const (canon renames n) us)
    | _ => none).hash

end Statements

open Statements in
unsafe def main (args : List String) : IO UInt32 := do
  let rec split : List String → List (String × String) × List Name × List Name × List String ×
      List String
    | "--rename" :: r :: rest =>
      let (rs, us, es, xs, ms) := split rest
      match r.splitOn "=" with
      | [a, b] => ((a, b) :: rs, us, es, xs, ms)
      | _ => (rs, us, es, xs, ms)
    | "--unfold" :: u :: rest =>
      let (rs, us, es, xs, ms) := split rest; (rs, u.toName :: us, es, xs, ms)
    | "--erase" :: u :: rest =>
      let (rs, us, es, xs, ms) := split rest; (rs, us, u.toName :: es, xs, ms)
    | "--explicit" :: u :: rest =>
      let (rs, us, es, xs, ms) := split rest; (rs, us, es, u :: xs, ms)
    | m :: rest => let (rs, us, es, xs, ms) := split rest; (rs, us, es, xs, m :: ms)
    | [] => ([], [], [], [], [])
  let (renames, unfoldNames, eraseNames, explicitPrefixes, args) := split args
  let mods := if args.isEmpty then [`X86Asm] else args.map String.toName
  let roots := mods.map Name.getRoot
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.map fun m => { module := m }).toArray {} (trustLevel := 1024)
    (loadExts := true)
  let mut unfolds : List (Name × ConstantInfo) := []
  for u in unfoldNames do
    match env.find? u with
    | some ci@(.defnInfo _) => unfolds := (u, ci) :: unfolds
    -- Not imported: then no statement mentions it.
    | none => IO.eprintln s!"statements: --unfold {u}: not in the imported modules"
    | some _ => throw <| IO.userError s!"statements: --unfold {u}: not a definition"
  let mut erases : List (Name × Nat) := []
  for u in eraseNames do
    match env.find? u with
    | some ci => erases := (u, (binderInfos ci.type).length) :: erases
    | none => IO.eprintln s!"statements: --erase {u}: not in the imported modules"
  let explicit : Name → Option (List BinderInfo) := fun n =>
    if explicitPrefixes.any (n.toString.startsWith ·) then
      (env.find? n).map (binderInfos ·.type)
    else none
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
    |>.set `maxRecDepth (100000 : Nat)
  let ctx : Core.Context :=
    { fileName := "<statements>", fileMap := default, options := opts, maxHeartbeats := 0,
      -- Deeply nested statements (300 nested applications, say) print and unfold; past this
      -- depth the dump fails with an error rather than printing a truncated statement.
      maxRecDepth := 100000 }
  let out ← IO.getStdout
  for (n, ty) in thms do
    let (fmt, _) ← (MetaM.run' (ppExpr ty)).toIO ctx { env := env }
    let (h, _) ← (canonHash renames unfolds erases explicit ty).toIO ctx { env := env }
    -- No width limit, so that a statement's layout doesn't depend on the length of its names.
    out.putStrLn s!"{n} #{String.ofList (Nat.toDigits 16 h.toNat)} : {fmt.pretty 1000000}"
  IO.eprintln s!"statements: {thms.size} theorems"
  return 0
