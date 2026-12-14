/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Program.Basic

/-!
# Command-line options

Parsing of the `lean-verified-asm` command line, for every target:

```
lean-verified-asm input.json -o out.s --target=TARGET [--pic|--pie] [--features=...]
            [--stack-protector] [--assume-copy-relocs] [--peephole] [--emit=asm|obj]
            [--decls-at-use] [TARGET OPTIONS]
```

`--target=` is required, and names a target the tool has (a `TargetSpec`: its name, its own
options such as x86-64's `--cet`, and its CPU feature names) or one it reserves for later (its
name alone; `parse` returns `.reserved` for it, which the driver reports as not yet supported).
Every other option is common to all targets. A target's own option given with another target is
refused, naming the target it belongs to. `--features=` lists are checked against the target's
names (`TargetSpec.feature`, which also gives each feature's canonical name), so they are checked
only once the target is known, and not for a reserved target.

`--decls-at-use` prints each symbol's declarations where it is first mentioned
(`PrintOptions.declsAtUse`); it is a printing option, so it is refused with `--emit=obj`.

The parser is total and pure, so it is tested directly (see `tests/`). Each target turns the
options into its own (`X86Asm.Cli.parse` for x86-64); the driver (`VerifiedAsm.Driver`) runs the
target's backend on them.
-/

@[expose] public section

namespace VerifiedAsm.Cli

/-- What to write. -/
inductive Emit where
  | asm
  | obj
  deriving DecidableEq, Repr, Inhabited

/-- What the parser knows of a target the tool has. -/
structure TargetSpec where
  /-- The value of `--target=` and of the JSON program's `"target"` (`"x86_64"`). -/
  name : String
  /-- The target's own options, flags without arguments (`["--cet"]`). -/
  options : List String := []
  /-- A feature name of `--features=` (any case the target accepts, or an alias), as its
  canonical name; `none` for a name the target does not know. -/
  feature : String → Option String := fun _ => none
  /-- The feature names, for the usage text. -/
  featureHelp : String := ""

/-- Parsed command-line options. -/
structure Options where
  /-- `--target=`. -/
  target : String
  input : String
  output : String
  codeModel : CodeModel := .nonPic
  /-- `--features=`, as the target's canonical names, without repeats, in the order first given. -/
  features : List String := []
  /-- The target's own options given (`TargetSpec.options`), without repeats. -/
  targetOptions : List String := []
  stackProtector : Bool := false
  /-- `--assume-copy-relocs`. -/
  assumeCopyRelocs : Bool := false
  peephole : Bool := false
  emit : Emit := .asm
  /-- `--decls-at-use` (`PrintOptions.declsAtUse`). -/
  declsAtUse : Bool := false
  deriving Repr, Inhabited

/-- The result of `parse`: options for a target the tool has, or the name of a reserved one. -/
inductive Parsed where
  | run (o : Options)
  | reserved (target : String)
  deriving Repr, Inhabited

/-- The targets the tool has and the ones it reserves, for messages: `x86_64` and
`x86_64; not yet supported: aarch64`. -/
def targetList (targets : List TargetSpec) (reserved : List String) : String :=
  ", ".intercalate (targets.map (·.name)) ++
    (if reserved.isEmpty then "" else s!"; not yet supported: {", ".intercalate reserved}")

/-- Accumulator for `parse`. -/
structure Acc where
  target : Option String := none
  input : Option String := none
  output : Option String := none
  codeModel : Option CodeModel := none
  features : List String := []
  targetOptions : List String := []
  stackProtector : Bool := false
  assumeCopyRelocs : Bool := false
  peephole : Bool := false
  emit : Emit := .asm
  declsAtUse : Bool := false

def setCodeModel (acc : Acc) (m : CodeModel) : Except String Acc :=
  match acc.codeModel with
  | none => .ok { acc with codeModel := some m }
  | some m' => if m = m' then .ok acc else .error "--pic and --pie are mutually exclusive"

def setTarget (acc : Acc) (t : String) : Except String Acc :=
  match acc.target with
  | none => .ok { acc with target := some t }
  | some t' => if t = t' then .ok acc else .error s!"--target given twice ('{t'}' and '{t}')"

/-- `known`: every target's own options. -/
def go (known : List String) : List String → Acc → Except String Acc
  | [], acc => .ok acc
  | "-o" :: out :: rest, acc =>
    if acc.output.isSome then .error "-o given more than once"
    else if out.isEmpty then .error "-o needs a non-empty file name"
    else if out.startsWith "-" then .error s!"-o needs a file name, got option '{out}' (write ./{out} for such a file)"
    else go known rest { acc with output := some out }
  | ["-o"], _ => .error "-o needs an argument"
  | "--pic" :: rest, acc => do go known rest (← setCodeModel acc .pic)
  | "--pie" :: rest, acc => do go known rest (← setCodeModel acc .pie)
  | "--stack-protector" :: rest, acc => go known rest { acc with stackProtector := true }
  | "--assume-copy-relocs" :: rest, acc => go known rest { acc with assumeCopyRelocs := true }
  | "--peephole" :: rest, acc => go known rest { acc with peephole := true }
  | "--emit=asm" :: rest, acc => go known rest { acc with emit := .asm }
  | "--emit=obj" :: rest, acc => go known rest { acc with emit := .obj }
  | "--decls-at-use" :: rest, acc => go known rest { acc with declsAtUse := true }
  | arg :: rest, acc =>
    if arg.startsWith "--target=" then do
      go known rest (← setTarget acc (arg.drop "--target=".length).toString)
    else if arg == "--target" then
      .error "--target needs a value: --target=TARGET"
    else if arg.startsWith "--features=" then
      let fs := ((arg.drop "--features=".length).toString.splitOn ",").filter (· ≠ "")
      go known rest { acc with features := acc.features ++ fs }
    else if known.contains arg then
      go known rest { acc with targetOptions := (acc.targetOptions ++ [arg]).eraseDups }
    else if arg.startsWith "-" && arg ≠ "-" then
      .error s!"unknown option '{arg}'"
    else if arg.isEmpty then
      .error "empty input file name"
    else if acc.input.isSome then
      .error "more than one input file"
    else
      go known rest { acc with input := some arg }

/-- The canonical names of a `--features=` list, without repeats. -/
def parseFeatures (t : TargetSpec) (fs : List String) : Except String (List String) := do
  let names ← fs.mapM fun f =>
    match t.feature f with
    | some x => .ok x
    | none => .error s!"unknown feature '{f}'"
  return names.eraseDups

/-- Parse the command line (without the program name), for the targets `targets` and the
reserved targets `reserved`. -/
def parse (targets : List TargetSpec) (reserved : List String) (args : List String) :
    Except String Parsed := do
  let acc ← go (targets.flatMap (·.options)) args {}
  let some target := acc.target
    | .error s!"no target: give --target=TARGET (targets: {targetList targets reserved})"
  let spec? := targets.find? (·.name == target)
  unless spec?.isSome || reserved.contains target do
    .error s!"unknown target '{target}' (targets: {targetList targets reserved})"
  for o in acc.targetOptions do
    unless spec?.any (·.options.contains o) do
      let owners := targets.filter (·.options.contains o) |>.map (s!"--target={·.name}")
      .error s!"{o} applies only to {" and ".intercalate owners}, not --target={target}"
  let some input := acc.input | .error "no input file"
  let some output := acc.output | .error "no output file (-o)"
  if acc.declsAtUse && acc.emit == .obj then
    .error "--decls-at-use is a printing option; it does not apply to --emit=obj"
  let some spec := spec? | return .reserved target
  return .run { target, input, output, codeModel := acc.codeModel.getD .nonPic,
                features := ← parseFeatures spec acc.features, targetOptions := acc.targetOptions,
                stackProtector := acc.stackProtector, assumeCopyRelocs := acc.assumeCopyRelocs,
                peephole := acc.peephole, emit := acc.emit, declsAtUse := acc.declsAtUse }

/-- `--target=` taken out of a subcommand's arguments (`inline-asm`): the target, if given once
(or repeated with the same value), and the other arguments in order. -/
def takeTarget (args : List String) : Except String (Option String × List String) := do
  let mut t : Option String := none
  let mut rest : Array String := #[]
  for a in args do
    if a.startsWith "--target=" then
      let v := (a.drop "--target=".length).toString
      match t with
      | some t' => if t' != v then throw s!"--target given twice ('{t'}' and '{v}')"
      | none => t := some v
    else rest := rest.push a
  return (t, rest.toList)

end VerifiedAsm.Cli
