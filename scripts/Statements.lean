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
alone does not import every module), and every root to dump: the default is `X86Asm` alone,
which leaves out the core `VerifiedAsm`. Roots are matched as in `lake exe audit`: a
declaration is printed when its module shares a root with a requested module. Milestone
13.2's comparison with `ccede04`, for example, dumped the libraries, `Main` and each test
module `T` (`git ls-files` under `tests/`, without `AuditFixture/`):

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
extends, as milestone 16.2 rebased `X86Asm.Link.LinkModel` on `VerifiedAsm.Link.LinkCore D addr`:
`M.bind l` was `X86Asm.Link.LinkModel.bind M l` and is now
`@VerifiedAsm.Link.LinkCore.bind X86Asm.Link.Def X86Asm.Link.Def.addr
(X86Asm.Link.LinkModel.toLinkCore M) l`.

* `--erase NAME`: an application of `NAME` to at least as many arguments as its type has
  binders (a parent-structure projection such as `X86Asm.Link.LinkModel.toLinkCore`) hashes as
  its last such argument applied to the rest: `toLinkCore M` as `M`. The application that
  exposes is normalised in turn;
* `--explicit PREFIX`: an application of a constant whose name starts with `PREFIX` hashes with
  its explicit arguments only (the implicit, strict-implicit and instance arguments, the
  generic structure's parameters, are dropped).

Both count binders on the reduced type (a binder behind a type abbreviation counts), and
filter each argument once, by its position in its own application (`erase`). Every option
needs a value, which must not start with `-`; the command fails before importing otherwise.
`scripts/statements-selftest.sh` checks these cases.

Both forget something (which parent a field came from, the dropped arguments), so give only the
names the refactor introduced. Milestone 16.2 compared the dumps at `6e40d0b` and after it with
`--unfold Label --unfold Kraken.Label` on both sides (a binder whose type was inferred from a
field became `Kraken.Label` instead of x86-64's `Label`, both `String`), and after it with

```
--erase X86Asm.Link.LinkModel.toLinkCore --explicit VerifiedAsm.Link.LinkCore.
--rename VerifiedAsm.Link.LinkCore.=X86Asm.Link.LinkModel.
```

which hashes an x86-64 statement as it was before. The differences that whole-dump comparison
still shows, all expected:

* `X86Asm.Link.LinkModel.mk.inj`, `mk.injEq` and `mk.sizeOf_spec` hash differently: the
  constructor now takes a `LinkCore` (`toLinkCore`) before the x86-64 fields;
* the `Wf` fields inherited from `LinkCore.Wf` are listed under their new names:
  `X86Asm.Link.LinkModel.Wf.{sel_local, sel_inUnit, lookup}` are gone, and
  `VerifiedAsm.Link.LinkCore.Wf.{sel_local, sel_inUnit, lookup}` and
  `X86Asm.Link.LinkModel.Wf.toWf` are new (`--rename` rewrites the constants inside a hashed
  statement, not the printed theorem name);
* the core's own theorems (`VerifiedAsm.Link.LinkCore.…`) are new.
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

/-- The binder infos of `fn`'s parameters for the arguments `args`: its type's telescope, each
binder reduced to weak head normal form first and instantiated with the argument, so that the
binders of a type abbreviation (`abbrev Fn := {n : Nat} → Nat → Prop`) count. An argument
past the telescope is explicit. -/
def argInfos (fn : Expr) (args : Array Expr) : MetaM (Array BinderInfo) := do
  let mut ty ← inferType fn
  let mut out := #[]
  for a in args do
    ty ← whnf ty
    match ty with
    | .forallE _ _ b bi => out := out.push bi; ty := b.instantiate1 a
    | _ => out := out.push .default
  return out

/-- `--erase` and `--explicit` (see the module documentation), top-down on the statement as
written. Every argument is classified in the statement's own local context (binder types and
`let` values as written, not as rewritten), and filtered once, by its position in its own
application:

* an application of an erased name to at least as many arguments as its type has binders (its
  reduced telescope, `forallTelescopeReducing`) becomes its last such argument applied to the
  rest, which is normalised in turn, so that the application it exposes (`unbox f 42` exposes
  `f 42`) is too;
* otherwise (with fewer arguments too), an application of a constant under an `--explicit`
  prefix keeps its explicit arguments, which are normalised.

Binders and `let`s are rebuilt as they were (the same names, binder infos and structure), over
the normalised types, values and bodies. -/
partial def erase (erases : List Name) (explicit : Name → Bool) (e : Expr) : MetaM Expr := do
  match e with
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if let .const n _ := fn then
      if erases.contains n then
        let k ← forallTelescopeReducing (← inferType fn) fun xs _ => pure xs.size
        if k ≥ 1 && args.size ≥ k then
          return ← erase erases explicit (mkAppN args[k - 1]! (args.extract k args.size))
      if explicit n then
        let bis ← argInfos fn args
        let kept := (args.zipIdx.filter fun (_, i) => bis[i]! matches .default).map (·.1)
        return mkAppN fn (← kept.mapM (erase erases explicit))
    return mkAppN (← erase erases explicit fn) (← args.mapM (erase erases explicit))
  | .lam n t b bi =>
    let t' ← erase erases explicit t
    withLocalDecl n bi t fun x => do
      return .lam n t' ((← erase erases explicit (b.instantiate1 x)).abstract #[x]) bi
  | .forallE n t b bi =>
    let t' ← erase erases explicit t
    withLocalDecl n bi t fun x => do
      return .forallE n t' ((← erase erases explicit (b.instantiate1 x)).abstract #[x]) bi
  | .letE n t v b nd =>
    let t' ← erase erases explicit t
    let v' ← erase erases explicit v
    withLetDecl n t v fun x => do
      return .letE n t' v' ((← erase erases explicit (b.instantiate1 x)).abstract #[x]) nd
  | .mdata d b => return .mdata d (← erase erases explicit b)
  | .proj s i b => return .proj s i (← erase erases explicit b)
  | _ => return e

def canonHash (renames : List (String × String)) (unfolds : List (Name × ConstantInfo))
    (erases : List Name) (explicitPrefixes : List String) (e : Expr) : MetaM UInt64 := do
  let e ← unfold unfolds e
  -- Without `--erase` or `--explicit` the statement is hashed exactly as before they existed.
  let e ← if erases.isEmpty && explicitPrefixes.isEmpty then pure e else
    erase erases (fun n => explicitPrefixes.any (n.toString.startsWith ·)) e
  return (e.replace fun
    | .const n us => some (.const (canon renames n) us)
    | _ => none).hash

end Statements

open Statements in
unsafe def main (args : List String) : IO UInt32 := do
  -- Every option takes a value, which must be there and must not look like an option (an unset
  -- shell variable would otherwise make the next option the value), checked before importing.
  let rec split : List String →
      Except String (List (String × String) × List Name × List Name × List String × List String)
    | o :: rest =>
      if ["--rename", "--unfold", "--erase", "--explicit"].contains o then
        match rest with
        | v :: rest =>
          if v.isEmpty || v.startsWith "-" then .error s!"{o}: missing value (got `{v}`)" else do
          let (rs, us, es, xs, ms) ← split rest
          match o with
          | "--rename" => match v.splitOn "=" with
            | [a, b] => if a.isEmpty then .error s!"--rename {v}: empty OLD" else
              pure ((a, b) :: rs, us, es, xs, ms)
            | _ => .error s!"--rename {v}: not OLD=NEW"
          | "--unfold" => pure (rs, v.toName :: us, es, xs, ms)
          | "--erase" => pure (rs, us, v.toName :: es, xs, ms)
          | _ => pure (rs, us, es, v :: xs, ms)
        | [] => .error s!"{o}: missing value"
      else if o.startsWith "-" then .error s!"unknown option {o}"
      else do let (rs, us, es, xs, ms) ← split rest; pure (rs, us, es, xs, o :: ms)
    | [] => pure ([], [], [], [], [])
  let (renames, unfoldNames, erases, explicitPrefixes, args) ← match split args with
    | .ok r => pure r
    | .error m => throw <| IO.userError s!"statements: {m}"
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
  for u in erases do
    if !env.contains u then IO.eprintln s!"statements: --erase {u}: not in the imported modules"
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
    let (h, _) ← (MetaM.run' (canonHash renames unfolds erases explicitPrefixes ty)).toIO ctx
      { env := env }
    -- No width limit, so that a statement's layout doesn't depend on the length of its names.
    out.putStrLn s!"{n} #{String.ofList (Nat.toDigits 16 h.toNat)} : {fmt.pretty 1000000}"
  IO.eprintln s!"statements: {thms.size} theorems"
  return 0
