/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Printed signatures for the parity table

`scripts/check-parity.py` runs this file with `lake env lean --run scripts/Parity.lean UMBRELLA...
-- NAME...`, once per architecture with its umbrella module (`X86Asm`, `AArch64Asm`). It imports
the modules as a downstream `module`'s `public import` does, at the exported level (only what
they export, transitively through their public imports), and prints, for each name, the module
that declares it and its signature, as the table `tests/parity.txt` records them:

```
##decl NAME
module MODULE
type SIGNATURE
ctor CONSTRUCTOR SIGNATURE     (an inductive type or structure: each constructor)
value VALUE                    (an `abbrev` of a type, or of a type former: its definition)
kraken NAME                    (a root-namespace constant of a Kraken module that they mention)
```

or `##missing NAME` for a name the imported modules do not export. Signatures are printed as
`#check` prints them (binder names, types and the result type), with full names, every implicit
and instance argument (`pp.explicit`: an alias over another `ResolverMachine` instance, say,
prints differently) and no width limit, the declaration's own name left out. Kraken's x86-64 names are in the root namespace, so
the `kraken` lines name those the signature mentions (`Program`, `MachineData`, ...), for
`check-parity.py` to tell them apart from the architecture library's (`X86Asm.Program`) when it
normalises the architecture namespaces away.
-/

open Lean Meta

namespace Parity

/-- A component of `n` contains a line break. -/
def hasBreak : Name → Bool
  | .str p s => s.contains '\n' || hasBreak p
  | .num p _ => hasBreak p
  | .anonymous => false

/-- The names that printing `e` can show: its constants' and its binders', and the fields of a
structure it names or projects from (structure instance notation prints them; a value of a
structure has its type in `e`, as an argument or a binder's type). Its universe parameters are
the declaration's own, which `noBreaks` is given. -/
partial def names (env : Environment) : Expr → List Name
  | .const c _ => c :: fields c
  | .forallE n t b _ | .lam n t b _ => n :: names env t ++ names env b
  | .letE n t v b _ => n :: names env t ++ names env v ++ names env b
  | .proj s _ e => s :: fields s ++ names env e
  | .app f a => names env f ++ names env a
  | .mdata _ e => names env e
  | _ => []
where
  fields (s : Name) : List Name :=
    if isStructure env s then (getStructureFields env s).toList else []

/-- Refuse `n` if a name its lines would print, in `es` or among `extra`, has a component with
a line break. The pretty printer breaks a statement's `have` and `let` bindings onto lines of
their own even within the width, and `oneLine` joins them; whitespace between tokens is
insignificant in the printed term, except inside a `«…»` name, the one token that prints a line
break raw (string and character literals print it escaped): `«a\n b»` would become `«a b»`,
another name. The check is on the `Name`s themselves, not the printed text: a component may
contain `»` (`Name.mkSimple "a»\n b"` prints as `«a»\n b»`), which defeats any scan for the
closing `»`. -/
def noBreaks (env : Environment) (n : Name) (extra : List Name) (es : List Expr) : MetaM Unit := do
  for m in extra ++ es.flatMap (names env) do
    if hasBreak m then
      throwError "{n}: the name {repr m} has a line break, which the one-line printing would lose"

/-- `s` on one line: each line break and the next line's indentation become one space. Only for
text whose names `noBreaks` has accepted. -/
def oneLine (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").map (·.trimAsciiStart.toString))

/-- `e`, printed on one line. -/
def pp (e : Expr) : MetaM String := do return oneLine ((← ppExpr e).pretty 1000000)

/-- The signature of `n` without its name, on one line: the binders and the result type. -/
def signature (n : Name) : MetaM String := do
  let s := oneLine ((← PrettyPrinter.ppSignature n).fmt.pretty 1000000)
  let name := n.toString
  return if s.startsWith name then (s.drop name.length).trimAscii.toString else s

/-- `ty`'s result, past its binders, is a sort: `ty` is the type of a type or a type former. -/
def isTypeFormer (ty : Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun _ r => return r.isSort

/-- The root-namespace constants declared in a Kraken module that `es` mention. -/
def krakenRoots (env : Environment) (es : List Expr) : List Name :=
  let cs := es.foldl (fun acc e => e.foldConsts acc fun c acc => if acc.contains c then acc else c :: acc) []
  cs.filter fun c =>
    c.getRoot != `Kraken && match env.getModuleIdxFor? c with
      | some i => env.header.moduleNames[i.toNat]!.getRoot == `Kraken
      | none => false

/-- The lines for `n`. -/
def describe (env : Environment) (n : Name) : MetaM (List String) := do
  let some ci := env.find? n | return [s!"##missing {n}"]
  let mod := match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!.toString
    | none => "?"
  -- The declaration, its universes and type, its constructors' and the value it prints, all
  -- checked before anything of it is printed.
  let ctors := match ci with | .inductInfo ii => ii.ctors | _ => []
  let ccs := ctors.filterMap env.find?
  let value? ← match ci with
    | .defnInfo di =>
      if ((← getReducibilityStatus n) == .reducible) && (← isTypeFormer di.type) then
        pure (some di.value) else pure none
    | _ => pure none
  noBreaks env n (n :: ci.levelParams ++ ctors ++ ccs.flatMap (·.levelParams) ++
      (if isStructure env n then (getStructureFields env n).toList else []))
    (ci.type :: ccs.map (·.type) ++ value?.toList)
  let mut out := [s!"##decl {n}", s!"module {mod}", s!"type {← signature n}"]
  let mut es := [ci.type]
  if let .inductInfo ii := ci then
    for c in ii.ctors do
      out := out ++ [s!"ctor {c.componentsRev.head!} {← signature c}"]
      if let some cc := env.find? c then es := cc.type :: es
  if let some v := value? then
    out := out ++ [s!"value {← lambdaTelescope v fun _ b => pp b}"]
    es := v :: es
  return out ++ (krakenRoots env es).map (s!"kraken {·}")

end Parity

unsafe def main (args : List String) : IO UInt32 := do
  let (mods, names) := match args.span (· != "--") with
    | (m, _ :: n) => (m, n)
    | (m, []) => (m, [])
  if mods.isEmpty then
    throw <| IO.userError "usage: lean --run scripts/Parity.lean MODULE... -- NAME..."
  initSearchPath (← findSysroot)
  enableInitializersExecution
  -- `public import M` from a `module`: exported, and at the exported level.
  let env ← importModules (mods.map fun m => { module := m.toName, isExported := true }).toArray {}
    (trustLevel := 1024) (loadExts := true) (level := .exported)
  let opts : Options := ({} : Options) |>.setBool `pp.fullNames true |>.setBool `pp.explicit true
  let ctx : Core.Context := { fileName := "<parity>", fileMap := default, options := opts }
  let out ← IO.getStdout
  for n in names do
    let (ls, _) ← (MetaM.run' (Parity.describe env n.toName)).toIO ctx { env := env }
    for l in ls do out.putStrLn l
  return 0
