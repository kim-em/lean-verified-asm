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

## What the one-line printing guarantees, and what it does not

Each line is the pretty printer's text with only its own whitespace changed: the breaks it
forces (`ppLine`) become spaces, and it is given a width it always fits. A declaration is refused
where that could make two different printed forms one line:

* a name it would print has a component with a line break (checked on the `Name`s before
  printing, `noBreaks`, and again on the printed text, `oneLine`);
* an auto-parameter's tactic does not print on one line by itself (its layout is part of its
  meaning, and it may force an alignment break); a tactic that does is printed as that line.

So two declarations that `#check` prints differently, with these options and no width limit,
other than in the whitespace between tokens, never get the same lines. It is not more than that.
The lines do not determine the declaration: they show what the printer shows, and it hides
universe levels (`pp.universes` is off), proofs past its threshold (`⋯`), definitions' bodies
(but for a type abbreviation's `value`), attributes, docstrings and reducibility, and it prints
through notation and unexpanders. The check does not say that the printed text parses back to
the declaration, and it refuses some declarations whose lines would be unambiguous (any name
with a line break, any multi-line tactic default).
-/

open Lean Meta

namespace Parity

/-- A component of `n` contains a line break. -/
def hasBreak : Name → Bool
  | .str p s => s.contains '\n' || hasBreak p
  | .num p _ => hasBreak p
  | .anonymous => false

/-- The names that printing `e` can show: its constants' (with their macro scopes, which print
as `x✝`) and its binders', and the fields of a structure it names, builds or projects from
(structure instance notation prints them, from a constructor application alone too). Its
universe parameters are the declaration's own, which `noBreaks` is given. -/
partial def names (env : Environment) : Expr → List Name
  | .const c _ => c :: fields c ++
      (match env.find? c with | some (.ctorInfo cv) => fields cv.induct | _ => [])
  | .forallE n t b _ | .lam n t b _ => n :: names env t ++ names env b
  | .letE n t v b _ => n :: names env t ++ names env v ++ names env b
  | .proj s _ e => s :: fields s ++ names env e
  | .app f a => names env f ++ names env a
  | .mdata _ e => names env e
  | _ => []
where
  fields (s : Name) : List Name :=
    if isStructure env s then (getStructureFields env s).toList else []

/-- The tactics of the auto-parameters in `e` (`(x : α := by tac)`, `autoParam α tac`): each the
constant holding the tactic's syntax, or `none` for an auto-parameter not in that form. -/
partial def autoParams : Expr → List (Option Name)
  | e@(.app f a) =>
    (match e.getAutoParamTactic? with
      | some (.const t _) => [some t] | some _ => [none] | none => []) ++
      autoParams f ++ autoParams a
  | .forallE _ t b _ | .lam _ t b _ => autoParams t ++ autoParams b
  | .letE _ t v b _ => autoParams t ++ autoParams v ++ autoParams b
  | .mdata _ e | .proj _ _ e => autoParams e
  | _ => []

/-- The identifiers of a tactic's syntax. -/
partial def idents : Syntax → List Name
  | .ident _ _ n _ => [n]
  | .node _ _ args => args.toList.flatMap idents
  | _ => []

/-- Refuse `n` before anything of it is printed (`describe`):

* if a name its lines would print, in `es` (with the identifiers of their tactics) or among
  `extra`, has a component with a line break. `«a\n b»` would print as `«a b»` on one line,
  another name; a component may contain `»` (`Name.mkSimple "a»\n b"`), and an inaccessible
  name prints without `«…»` (`«a✝\n»` as `a✝`, its trailing break lost), so this is checked on
  the `Name`s, not only on the printed text (`oneLine`);
* if an auto-parameter's tactic does not print on one line by itself, at a width it always fits
  and with no break made a space: a tactic's layout is part of its meaning (the scope of a
  `first | …` alternative is its column), which one line would lose, and a tactic may force an
  alignment break (`Format.align`), which no width removes. A tactic that does print on one
  line appears in the signature as that line exactly. -/
def noBreaks (env : Environment) (n : Name) (extra : List Name) (es : List Expr) :
    MetaM Unit := do
  let mut tacNames : List Name := []
  for t? in es.flatMap autoParams do
    let some t := t? |
      throwError "{n}: an auto-parameter whose tactic is not a syntax constant, which this \
        cannot print"
    let stx ← match Elab.evalSyntaxConstant env (← getOptions) t with
      | .ok stx => pure stx
      | .error e => throwError "{n}: the auto-parameter tactic {t}: {e}"
    let line := (Format.group (← PrettyPrinter.ppTactic ⟨stx⟩)).pretty 1000000000
    if line.contains '\n' then
      throwError "{n}: an auto-parameter's tactic does not print on one line, and its layout \
        would be lost: {repr line}"
    tacNames := tacNames ++ idents stx
  for m in extra ++ es.flatMap (names env) ++ tacNames do
    if hasBreak m then
      throwError "{n}: the name {repr m} has a line break, which the one-line printing would lose"

/-- `f` with each line break the formatter forces (`ppLine`, which formats as the text `"\n"`
alone, as in a statement's `have` and `let` bindings, even within the width) made a space. -/
partial def unbreak : Format → Format
  | .text s => .text (if s == "\n" then " " else s)
  | .append a b => .append (unbreak a) (unbreak b)
  | .nest n f => .nest n (unbreak f)
  | .group f b => .group (unbreak f) b
  | .tag t f => .tag t (unbreak f)
  | f => f

/-- `f` on one line: its forced line breaks made spaces (`unbreak`), and rendered as one group at
a width it always fits, so that the formatter breaks no line either. Whitespace between tokens
is insignificant in the printed term, so this keeps its tokens. Any line break left is then in a
token: a `«…»` name with one in a component (string and character literals print it escaped),
or a forced alignment (`Format.align`, which a tactic may contain). So `what` is refused if the
text has a line break, whatever kind of name it is in: the second of the two name checks, after
`noBreaks` (which also refuses the tactics), so that neither depends on the other being
complete. -/
def oneLine (what : Name) (f : Format) : MetaM String := do
  let s := (Format.group (unbreak f)).pretty 1000000000
  if s.contains '\n' then
    throwError "{what}: a name with a line break, which the one-line printing would lose"
  return s

/-- `e`, printed on one line. -/
def pp (what : Name) (e : Expr) : MetaM String := do oneLine what (← ppExpr e)

/-- The signature of `n` without its name, on one line: the binders and the result type. -/
def signature (n : Name) : MetaM String := do
  let s ← oneLine n (← PrettyPrinter.ppSignature n).fmt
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
  let value? ← match ci with
    | .defnInfo di =>
      if ((← getReducibilityStatus n) == .reducible) && (← isTypeFormer di.type) then
        pure (some di.value) else pure none
    | _ => pure none
  let ctors := match ci with | .inductInfo ii => ii.ctors | _ => []
  let ccs := ctors.filterMap env.find?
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
    out := out ++ [s!"value {← lambdaTelescope v fun _ b => pp n b}"]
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
