/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Layering check, the Lean side (used by `scripts/check-layering.sh`)

`lake env lean --run scripts/Layering.lean scan [--path DIR]... FILE...` imports the modules of
the given source files (paths relative to the package root, `X86Asm/Cli.lean` for
`X86Asm.Cli`, `Shared/has-dash.lean` for `Shared.«has-dash»`), from their built `.olean`s (so
run `lake build` first; `--path` puts a directory first on the search path), and prints:

* `import<TAB>M<TAB>I1 I2 ...` for every module `M` of the import closure outside Lean core
  (`Init`, `Std`, `Lean`, `Lake`): the modules `M` imports, as recorded in its `.olean` header
  by the build. This is the import graph Lean itself used, whatever the formatting of the
  source headers (comments, `module`, several imports on a line, `public`/`meta`/`all`, `«»`
  quoting), with no file paths or source roots to resolve.
* `decl<TAB>M<TAB>NAME` for every declaration of a module `M` of one of the owners
  `VerifiedAsm`, `X86Asm`, `AArch64Asm` whose name (a private one's name without its module
  prefix) has another owner as its root: the elaborated name, wherever the source put it
  (`namespace «VerifiedAsm»`, `def _root_.VerifiedAsm.f` on any line, `addDecl` in a
  `run_cmd`), and nothing for text in comments. The only exemption is a declaration Lean
  realized in `M` for another module's declaration (`isRealized`).
-/

open Lean

namespace Layering

/-- The libraries that own their namespaces. -/
def owners : List Name := [`VerifiedAsm, `X86Asm, `AArch64Asm]

def hasRange (env : Environment) (n : Name) : Bool :=
  (declRangeExt.find? (level := .exported) env n).isSome ||
    (declRangeExt.find? (level := .server) env n).isSome

/-- Whether a constant of another module than `m` is a prefix of `n`. -/
def extendsForeign (env : Environment) (m : Name) : Name → Bool
  | .anonymous => false
  | p@(.str q _) | p@(.num q _) =>
    (match env.getModuleIdxFor? p with
     | some i => env.header.moduleNames[i.toNat]! != m
     | none => false) || extendsForeign env m q

/-- A declaration Lean realized in module `m` for a declaration of another module. Either its
name is a reserved name (`isReservedName`: the names of the equation lemmas, `eq_def`, match
splitters and congruence equations, functional induction principles, ..., which only Lean's
realization of the base declaration may add), the base declaration it extends (after the
private prefix) is from another module, and the source declares it nowhere (no declaration
range); or it is an auxiliary definition with an internal last component (`_sparseCasesOn_4`)
of such a declaration (`f.match_1.splitter._sparseCasesOn_4`), made while realizing it. A
declaration added under any other name (by `addDecl`, say) is not exempt. -/
def isRealizedReserved (env : Environment) (m : Name) (n : Name) : Bool :=
  env.contains n && !hasRange env n && isReservedName env n &&
    extendsForeign env m ((privateToUserName? n).getD n).getPrefix

def isRealized (env : Environment) (m : Name) (n : Name) : Bool :=
  isRealizedReserved env m n ||
    match n with
    | .str p s =>
      -- The auxiliary's prefix may be private where the realized declaration is not.
      s.startsWith "_" && !hasRange env n &&
        (isRealizedReserved env m p || isRealizedReserved env m ((privateToUserName? p).getD p))
    | _ => false

/-- `X86Asm/Cli.lean` is `X86Asm.Cli`: the path's components, as Lean names modules. -/
def moduleOfPath (path : String) : Name :=
  ((path.dropSuffix ".lean").toString.splitOn "/").foldl Name.mkStr .anonymous

def isCore (m : Name) : Bool := [`Init, `Std, `Lean, `Lake].contains m.getRoot

unsafe def scan (paths : List System.FilePath) (files : List String) : IO UInt32 := do
  initSearchPath (← findSysroot) paths
  -- The imported modules' environment extensions (the matchers `isReservedName` looks up).
  enableInitializersExecution
  let mods := files.map moduleOfPath
  let env ← importModules (mods.map fun m => { module := m }).toArray {} (trustLevel := 1024)
    (loadExts := true)
  let out ← IO.getStdout
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if isCore m then continue
    let imps := env.header.moduleData[i]!.imports.toList.map (·.module.toString)
    out.putStrLn s!"import\t{m}\t{" ".intercalate imps.eraseDups}"
    unless owners.contains m.getRoot do continue
    for c in env.header.moduleData[i]!.constNames do
      let r := ((privateToUserName? c).getD c).getRoot
      if owners.contains r && r != m.getRoot && !isRealized env m c then
        out.putStrLn s!"decl\t{m}\t{c}"
  return 0

end Layering

open Layering in
unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "scan" :: rest =>
    let rec split : List String → List System.FilePath × List String
      | "--path" :: d :: r => let (ps, fs) := split r; (d :: ps, fs)
      | f :: r => let (ps, fs) := split r; (ps, f :: fs)
      | [] => ([], [])
    let (paths, files) := split rest
    scan paths files
  | _ =>
    IO.eprintln "usage: Layering.lean scan [--path DIR]... FILE..."
    return 2
