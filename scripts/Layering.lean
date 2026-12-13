/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Layering check, the Lean side (used by `scripts/check-layering.sh`)

Run with `lake env lean --run scripts/Layering.lean MODE ARGS...`:

* `imports FILE...`: for each file, one line `FILE<TAB>M1 M2 ...`, the modules its header
  imports as Lean's own header parser reads them (`Lean.Parser.parseHeader`): `module` with or
  without a comment after it, several imports on a line, `public`, `meta` and `all`
  modifiers, comments anywhere, `«»` quoting. A header with a parse error is a line
  `FILE<TAB>!MESSAGE`.
* `decls [--path DIR]... MODULE...`: imports the modules (built `.olean`s, so run `lake build`
  first; `--path` adds a search-path directory) and prints one line `MODULE<TAB>NAME` for every
  declaration of a module of one of the owners `VerifiedAsm`, `X86Asm`, `AArch64Asm` whose
  name (a private one's name without its module prefix) has another owner as its root:
  the elaborated name, wherever the source put it (`namespace «VerifiedAsm»`,
  `def _root_.VerifiedAsm.f` on any line), and nothing for text in comments. Declarations Lean
  realizes on demand for another module's declaration, in whichever module asks for them
  (equation lemmas, `eq_def`, match splitters and congruence lemmas, ...), are not the module's
  own and are skipped (`isRealized`); everything else is checked, generated or not.
-/

open Lean

namespace Layering

/-- The libraries that own their namespaces. -/
def owners : List Name := [`VerifiedAsm, `X86Asm, `AArch64Asm]

def hasRange (env : Environment) (n : Name) : Bool :=
  (declRangeExt.find? (level := .exported) env n).isSome ||
    (declRangeExt.find? (level := .server) env n).isSome

/-- A declaration Lean generated in module `m` for a declaration of another module: one with no
declaration range (the source does not declare it) and a name extending, after the private
prefix, the name of a constant of another module (`f.eq_1`, `f.eq_def`, `f.match_1.splitter`,
`f.match_1.congr_eq_1`, ..., realized on demand in whichever module asks for them). -/
def isRealized (env : Environment) (m : Name) (n : Name) : Bool :=
  !hasRange env n && go ((privateToUserName? n).getD n).getPrefix
where
  go : Name → Bool
    | .anonymous => false
    | p@(.str q _) | p@(.num q _) =>
      (match env.getModuleIdxFor? p with
       | some i => env.header.moduleNames[i.toNat]! != m
       | none => false) || go q

def importsLine (path : String) : IO String := do
  let input ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input path
  let (header, _, msgs) ← Parser.parseHeader inputCtx
  if msgs.hasErrors then
    let errs ← msgs.toList.filterMapM fun m => do
      if m.severity == .error then return some ((← m.toString).replace "\n" " ") else return none
    return s!"{path}\t!{"; ".intercalate errs}"
  let mods := (Elab.headerToImports header).toList.map (·.module.toString)
  return s!"{path}\t{" ".intercalate mods.eraseDups}"

def decls (paths : List System.FilePath) (mods : List Name) : IO UInt32 := do
  initSearchPath (← findSysroot) paths
  let env ← importModules (mods.map fun m => { module := m }).toArray {} (trustLevel := 1024)
  let out ← IO.getStdout
  let mut n := 0
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless owners.contains m.getRoot do continue
    for c in env.header.moduleData[i]!.constNames do
      let r := ((privateToUserName? c).getD c).getRoot
      if owners.contains r && r != m.getRoot && !isRealized env m c then
        out.putStrLn s!"{m}\t{c}"
        n := n + 1
  IO.eprintln s!"layering: {n} declaration(s) outside their owner's library"
  return 0

end Layering

open Layering in
def main (args : List String) : IO UInt32 := do
  match args with
  | "imports" :: files =>
    let out ← IO.getStdout
    for f in files do out.putStrLn (← importsLine f)
    return 0
  | "decls" :: rest =>
    let rec split : List String → List System.FilePath × List Name
      | "--path" :: d :: r => let (ps, ms) := split r; (d :: ps, ms)
      | m :: r => let (ps, ms) := split r; (ps, m.toName :: ms)
      | [] => ([], [])
    let (paths, mods) := split rest
    decls paths mods
  | _ =>
    IO.eprintln "usage: Layering.lean imports FILE... | decls [--path DIR]... MODULE..."
    return 2
