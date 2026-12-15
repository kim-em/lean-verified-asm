/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Layering check, the Lean side (used by `scripts/check-layering.sh`)

`lake env lean --run scripts/Layering.lean check [--path DIR]... FILE...` checks the modules of
the given source files: every module of the libraries `VerifiedAsm`, `X86Asm` and `AArch64Asm`
(paths relative to the package root: `X86Asm/Cli.lean` is `X86Asm.Cli`, `Shared/with
space.lean` is `Shared.«with space»`; the name is built from the path's components, never
parsed from text). It imports them from their built `.olean`s (run `lake build` first; `--path`
puts a directory first on the search path) and prints one JSON object per line:

* `{"file": F, "kind": "import", "message": M}`: `F`'s module imports a forbidden module,
  directly or not (`forbiddenIn`: for the core `forbiddenInCore`; an instance may not import
  the other instance or the other architecture's Kraken modules); `M` names it, with a
  shortest import chain (breadth-first) and how many more forbidden modules there are. The
  import graph is the one recorded in the `.olean` headers by the build, walked on `Name`s, so
  no formatting of a source header and no module name (`«with space»`, `«with-dash»`, `α`) can
  hide an edge.
* `{"file": F, "kind": "decl", "message": M}`: a declaration of `F`'s module whose name (a
  private one's without its module prefix) has another library as its root: the elaborated
  name, wherever the source put it (`namespace «VerifiedAsm»`, `_root_.VerifiedAsm.f` on any
  line, `addDecl` in a `run_cmd`); text in comments is not a declaration. Lean's realizations
  for another library's declarations are exempt (`isRealized`).
* `{"kind": "summary", "core": N}` at the end: `N` core modules were checked.
-/

open Lean

namespace Layering

/-- The libraries that own their namespaces. -/
def owners : List Name := [`VerifiedAsm, `X86Asm, `AArch64Asm]
def instances : List Name := [`X86Asm, `AArch64Asm]

/-- The modules of lean-hardware-float with no x86-64 semantics: the binary formats and the decoding
of encodings to values (no NaN rule, rounding or flag), and the grammar and parser of C floating
constants (to an unrounded value). Every other `X86Float` module is x86-64 SSE arithmetic. -/
def x86FloatNeutral : List Name :=
  [`X86Float.Format, `X86Float.Spec.Value, `X86Float.Spec.Bijection, `X86Float.Literal.Grammar,
   `X86Float.Literal.Digits, `X86Float.Literal.Parse, `X86Float.Literal.ParseCorrect]

/-- The second component of a module name (`X64Foo` in `Kraken.X64Foo.Bar`), or `""`. -/
def second (m : Name) : String :=
  match (m.components[1]? : Option Name) with
  | some (.str .anonymous s) => s
  | _ => ""

/-- Kraken's x86-64 modules: the root module `Kraken` (it re-exports X64), `Kraken.X64…`, and
the x86-64 runner and printer. -/
def krakenX64 (m : Name) : Bool :=
  m == `Kraken || [`KrakenRunnerX64, `Att2Intel].contains m.getRoot ||
    (m.getRoot == `Kraken && (second m).startsWith "X64")

/-- Kraken's AArch64 modules (`Kraken.AArch64…`, `KrakenAArch64…`, the AArch64 runner) and
lean-hardware-float's `AArch64Float` (Arm FPCR and NaN rules). -/
def krakenAArch64 (m : Name) : Bool :=
  [`KrakenAArch64, `KrakenRunnerAArch64, `AArch64Float].contains m.getRoot ||
    (m.getRoot == `Kraken && (second m).startsWith "AArch64")

/-- A module the core may not import: an instance, Kraken's root module (it re-exports X64),
Kraken's X64 and AArch64 modules and runners, x86-64 floating point, or any module of
lean-hardware-float's `AArch64Float` (Arm FPCR and NaN rules). The architecture-neutral
`IEEEFloat` modules stay available. -/
def forbiddenInCore (m : Name) : Bool :=
  instances.contains m.getRoot || krakenX64 m || krakenAArch64 m ||
    (m.getRoot == `X86Float && !x86FloatNeutral.contains m)

/-- A module the library `lib` may not import. The core: `forbiddenInCore`. An instance: the
other instance, and the other architecture's Kraken modules: `AArch64Asm` none of
`krakenX64` (Kraken's root module, `Kraken.X64…`), `X86Asm` none of `krakenAArch64`
(`Kraken.AArch64…`), so that each instance builds on its own architecture's AST alone. -/
def forbiddenIn (lib m : Name) : Bool :=
  if lib == `VerifiedAsm then forbiddenInCore m
  else (instances.contains m.getRoot && m.getRoot != lib) ||
    (lib == `AArch64Asm && krakenX64 m) || (lib == `X86Asm && krakenAArch64 m)

def hasRange (env : Environment) (n : Name) : Bool :=
  (declRangeExt.find? (level := .exported) env n).isSome ||
    (declRangeExt.find? (level := .server) env n).isSome

def moduleOf? (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map fun i => env.header.moduleNames[i.toNat]!

/-- `n`'s name without a private prefix. -/
def user (n : Name) : Name := (privateToUserName? n).getD n

/-- `s` is `pre` followed by a positive number of digits. -/
def numbered (pre s : String) : Bool :=
  match s.dropPrefix? pre with
  | some k => !k.isEmpty && k.all Char.isDigit
  | none => false

/-- The suffixes of the auxiliary definitions the compiler makes for a realized declaration. -/
def compilerSuffix (s : String) : Bool := numbered "_sparseCasesOn_" s

/-- The names of the lemmas Lean realizes for a matcher (`MatchEqs`: equations, splitter,
congruence equations). -/
def matcherLemmaSuffix (s : String) : Bool :=
  s == "splitter" || numbered "eq_" s || numbered "congr_eq_" s

/-- `p` is a declaration of another library than `lib`, written in its source (it has a
declaration range), or an auxiliary definition generated with one in its own module: a matcher
(`f.match_1`) or a compiler auxiliary (`f._sparseCasesOn_1`, `compilerSuffix`). -/
def foreignSourceDecl (env : Environment) (lib p : Name) : Bool :=
  let foreign (q : Name) := env.contains q && (moduleOf? env q).any (·.getRoot != lib)
  let isSource (q : Name) := foreign q && hasRange env q
  isSource p ||
    (foreign p && !hasRange env p &&
      (Meta.isMatcherCore env p || (match p with | .str _ s => compilerSuffix s | _ => false)) &&
      isSource p.getPrefix)

/-- A realization by Lean, in a module of library `lib`, for another library's declaration.
Lean marks the constants `realizeConst` makes only while elaborating (`AsyncConst.isRealized`,
private to `Lean.Environment`), and an `.olean` keeps no such record, so this is decided by the
name, strictly:

* a reserved name (`isReservedName`: equation lemmas `f.eq_1`, `f.eq_def`, match splitters and
  congruence equations `f.match_1.splitter`, `f.match_1.congr_eq_1`, `f._sparseCasesOn_1.else_eq`,
  functional induction principles, ...), without a declaration range, whose immediate parent
  is a declaration of another library written in its source, or a matcher or compiler
  auxiliary generated with one (`foreignSourceDecl`); the parent may be a private declaration
  of the other library, used under `import all` (found by its name without the prefix in
  `privs`), whose matcher's lemmas Lean's reserved-name test does not recognize under this
  module's private prefix (`matcherLemmaSuffix` then stands in for it);
* or a definition the compiler made for such a realization, named by it with a suffix of
  `compilerSuffix` (`f.match_1.splitter._sparseCasesOn_4`), without a declaration range.

Residual risk: a metaprogram (`run_cmd addDecl`) that adds a declaration under exactly a name of
these forms (`VerifiedAsm.f.eq_1` for a `VerifiedAsm.f` that has no such lemma yet, or
`…splitter._sparseCasesOn_1`) is taken for Lean's own. Any other name
(`VerifiedAsm.f.eq_1._helper`, `VerifiedAsm.fixture.x86Extension`) is reported. -/
def isRealizedReserved (env : Environment) (privs : NameMap Name) (lib n : Name) : Bool :=
  match n with
  | .str _ s =>
    env.contains n && !hasRange env n &&
      -- The parent as named, or without the private prefix (a lemma realized privately in this
      -- module, of a public `f`), or the private declaration of that name (`privs`: a lemma
      -- `_private.X.0.f.eq_1` of a private core `f` of `M`, realized in `X` under `import all`;
      -- the reserved name is then the one under `M`'s `f`, `_private.M.0.f.eq_1`).
      let u := (user n).getPrefix
      (n.getPrefix :: u :: (privs.find? u).toList).any fun q =>
        foreignSourceDecl env lib q &&
          (isReservedName env n || isReservedName env (q.str s) ||
            -- Lean's reserved-name test does not know a private matcher's lemmas realized under
            -- another module's private prefix: the suffixes Lean gives them, for a matcher.
            (Meta.isMatcherCore env q && matcherLemmaSuffix s))
  | _ => false

def isRealized (env : Environment) (privs : NameMap Name) (lib n : Name) : Bool :=
  isRealizedReserved env privs lib n ||
    match n with
    | .str p s =>
      -- The auxiliary's prefix may be private where the realized declaration is not.
      compilerSuffix s && !hasRange env n &&
        (isRealizedReserved env privs lib p || isRealizedReserved env privs lib (user p))
    | _ => false

/-- `X86Asm/Cli.lean` is `X86Asm.Cli`: the path's components, as Lean names modules. -/
def moduleOfPath (path : String) : Name :=
  ((path.dropSuffix ".lean").toString.splitOn "/").foldl Name.mkStr .anonymous

/-- Breadth-first: every module `start` imports, directly or not, each with a shortest chain. -/
def closure (imports : NameMap (Array Name)) (start : Name) : Array (Name × List Name) := Id.run do
  let mut seen : NameMap (List Name) := ({} : NameMap _).insert start [start]
  let mut order : Array (Name × List Name) := #[]
  let mut queue : Array Name := #[start]
  let mut i := 0
  -- Each module enters the queue once, so `imports.size + 1` rounds suffice.
  for _ in [0:imports.size + 1] do
    if h : i < queue.size then
      let m := queue[i]
      i := i + 1
      let chain := (seen.find? m).getD [m]
      for n in (imports.find? m).getD #[] do
        unless seen.contains n do
          seen := seen.insert n (chain ++ [n])
          order := order.push (n, chain ++ [n])
          queue := queue.push n
  return order

def emit (out : IO.FS.Stream) (file kind msg : String) : IO Unit :=
  out.putStrLn (Json.mkObj [("file", file), ("kind", kind), ("message", msg)]).compress

unsafe def check (paths : List System.FilePath) (files : List String) : IO UInt32 := do
  initSearchPath (← findSysroot) paths
  -- Load the imported modules' environment extensions (the matchers `isReservedName` consults).
  enableInitializersExecution
  let mods := files.map fun f => (f, moduleOfPath f)
  let env ← importModules (mods.map fun (_, m) => { module := m }).toArray {} (trustLevel := 1024)
    (loadExts := true)
  let out ← IO.getStdout
  let mut imports : NameMap (Array Name) := {}
  for i in [0:env.header.moduleNames.size] do
    imports := imports.insert env.header.moduleNames[i]!
      (env.header.moduleData[i]!.imports.map (·.module))
  -- The private declarations of the libraries, by their names without the private prefix.
  let mut privs : NameMap Name := {}
  for i in [0:env.header.moduleNames.size] do
    if owners.contains env.header.moduleNames[i]!.getRoot then
      for c in env.header.moduleData[i]!.constNames do
        if let some u := privateToUserName? c then privs := privs.insert u c
  let mut core := 0
  for (f, m) in mods do
    let lib := m.getRoot
    unless owners.contains lib do continue
    if lib == `VerifiedAsm then core := core + 1
    -- Imports.
    let bad := (closure imports m).filter fun (n, _) => forbiddenIn lib n
    if h : 0 < bad.size then
      let (n, chain) := bad[0]
      let more := if bad.size > 1 then s!", and {bad.size - 1} more forbidden modules" else ""
      emit out f "import" s!"imports {n} ({" -> ".intercalate (chain.map toString)}){more}"
    -- Declarations.
    let some idx := env.getModuleIdx? m | emit out f "decl" "not imported"; continue
    for c in env.header.moduleData[idx.toNat]!.constNames do
      let r := (user c).getRoot
      if owners.contains r && r != lib && !isRealized env privs lib c then
        emit out f "decl" s!"declares {c}, in the namespace of another library"
  out.putStrLn (Json.mkObj [("kind", "summary"), ("core", core)]).compress
  return 0

end Layering

open Layering in
unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "check" :: rest =>
    let rec split : List String → List System.FilePath × List String
      | "--path" :: d :: r => let (ps, fs) := split r; (d :: ps, fs)
      | f :: r => let (ps, fs) := split r; (ps, f :: fs)
      | [] => ([], [])
    let (paths, files) := split rest
    check paths files
  | _ =>
    IO.eprintln "usage: Layering.lean check [--path DIR]... FILE..."
    return 2
