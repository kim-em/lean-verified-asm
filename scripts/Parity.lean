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

/-- `s` on one line: the pretty printer breaks a statement's `have` and `let` bindings onto lines
of their own even within the width, so each line break and the next line's indentation become
one space. Whitespace between tokens is insignificant in the printed term, so this keeps its
tokens, except inside a `«…»` name, the one token that prints a line break raw (string and
character literals print it escaped): `«a\n b»` would become `«a b»`, another name. So a line
break after a `«` with no `»` since is refused, whatever kind of name it is in (a constant, a
binder, a universe, a field). A `«…»` name cannot contain `»`, so every such break is caught; a
`«` in a string literal can only make the check refuse more. -/
def oneLine (what : Name) (s : String) : MetaM String := do
  let mut name := false
  for c in s.toList do
    if c == '«' then name := true
    else if c == '»' then name := false
    else if c == '\n' && name then
      throwError "{what}: a name with a line break, which the one-line printing would lose"
  return " ".intercalate ((s.splitOn "\n").map (·.trimAsciiStart.toString))

/-- `e`, printed on one line. -/
def pp (what : Name) (e : Expr) : MetaM String := do oneLine what ((← ppExpr e).pretty 1000000)

/-- The signature of `n` without its name, on one line: the binders and the result type. -/
def signature (n : Name) : MetaM String := do
  let s ← oneLine n ((← PrettyPrinter.ppSignature n).fmt.pretty 1000000)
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
  let mut out := [s!"##decl {n}", s!"module {mod}", s!"type {← signature n}"]
  let mut es := [ci.type]
  if let .inductInfo ii := ci then
    for c in ii.ctors do
      out := out ++ [s!"ctor {c.componentsRev.head!} {← signature c}"]
      if let some cc := env.find? c then es := cc.type :: es
  if let .defnInfo di := ci then
    if ((← getReducibilityStatus n) == .reducible) && (← isTypeFormer di.type) then
      out := out ++ [s!"value {← lambdaTelescope di.value fun _ b => pp n b}"]
      es := di.value :: es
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
