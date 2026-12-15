/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Feature
public import VerifiedAsm.Cli

/-!
# Command-line options

The x86-64 side of the `lean-verified-asm` command line (`VerifiedAsm.Cli`):

```
lean-verified-asm input.json -o out.s --target=x86_64 [--pic|--pie] [--features=...] [--cet]
            [--stack-protector] [--assume-copy-relocs] [--assume-canonical-plt] [--peephole]
            [--emit=asm|obj] [--decls-at-use]
lean-verified-asm inline-asm --target=x86_64 [--clobbers cc,memory,...] [--output REG]...
            [--implicit-cc] [--features=...] TEMPLATE
```

`targetSpec` is what the core's parser knows of x86-64: its one option of its own, `--cet`, and
its CPU features (`Feature.parse?`). `parse` is the core's parser over x86-64 alone, with the
options as x86-64's (`Options`: the features as `Feature`s, `--cet` as `Options.cet`);
`parseInline` parses the arguments of `inline-asm` (without `--target=`, which the driver takes
out). Both are total and pure, so they are tested directly (see `tests/`). The driver's x86-64
backend (`X86Asm.backend`) turns the options into a `Target`.
-/

@[expose] public section
open VerifiedAsm

namespace X86Asm.Cli

/-- What the core's option parser knows of x86-64 (`VerifiedAsm.Cli.TargetSpec`). -/
def targetSpec : VerifiedAsm.Cli.TargetSpec where
  name := "x86_64"
  options := ["--cet"]
  feature s := (Feature.parse? s).map Feature.name
  featureHelp := "popcnt, lzcnt (abm), bmi1, cx16, adx, bmi2, fma, rdtscp"

/-- Parsed command-line options, for x86-64. -/
structure Options where
  input : String
  output : String
  codeModel : CodeModel := .nonPic
  features : List Feature := []
  cet : Bool := false
  stackProtector : Bool := false
  /-- `--assume-copy-relocs`: `Target.assumeCopyRelocs`. -/
  assumeCopyRelocs : Bool := false
  /-- `--assume-canonical-plt`: `Target.assumeCanonicalPlt`. -/
  assumeCanonicalPlt : Bool := false
  peephole : Bool := false
  emit : VerifiedAsm.Cli.Emit := .asm
  /-- `--decls-at-use` (`PrintOptions.declsAtUse`). -/
  declsAtUse : Bool := false
  deriving Repr, Inhabited

/-- The core's options for `--target=x86_64` as x86-64's. -/
def Options.ofCore (o : VerifiedAsm.Cli.Options) : Options :=
  { input := o.input, output := o.output, codeModel := o.codeModel,
    features := o.features.filterMap Feature.parse?, cet := o.targetOptions.contains "--cet",
    stackProtector := o.stackProtector, assumeCopyRelocs := o.assumeCopyRelocs,
    assumeCanonicalPlt := o.assumeCanonicalPlt,
    peephole := o.peephole, emit := o.emit, declsAtUse := o.declsAtUse }

/-- Parse the command line (without the program name): the core's parser
(`VerifiedAsm.Cli.parse`) with x86-64 as the one target, so `--target=x86_64` is required. -/
def parse (args : List String) : Except String Options := do
  match ← VerifiedAsm.Cli.parse [targetSpec] [] args with
  | .run o => return .ofCore o
  | .reserved t => throw s!"not yet supported: --target={t}"

/-- The features of `--features=`, comma-separated. -/
def parseFeatures (s : String) : Except String (List Feature) :=
  (s.splitOn ",").filter (· ≠ "") |>.mapM fun f =>
    match Feature.parse? f with
    | some x => .ok x
    | none => .error s!"unknown feature '{f}'"

/-- The options of `lean-verified-asm inline-asm`: the template (after operand substitution),
the declared clobbers, the register outputs and the enabled features. -/
structure InlineOptions where
  template : String
  clobbers : List String := []
  outputs : List String := []
  features : List Feature := []
  /-- `--implicit-cc`: the flags count as clobbered, as GCC treats every asm statement on x86
  (`checkClobbers`'s `implicitCc`). -/
  implicitCc : Bool := false
  /-- Whether `--clobbers`, `--output` or `--implicit-cc` was given (even with an empty list):
  then the writes are checked. -/
  check : Bool := false
  deriving Repr, Inhabited

/-- `parseInline`'s loop over the arguments, with the template found so far. -/
def goInline : List String → Option String → InlineOptions →
    Except String InlineOptions
  | [], some t, o => .ok { o with template := t }
  | [], none, _ => .error "inline-asm: no template"
  | "--clobbers" :: cs :: rest, t, o =>
    goInline rest t
      { o with clobbers := o.clobbers ++ (cs.splitOn ",").filter (· ≠ ""), check := true }
  | ["--clobbers"], _, _ => .error "inline-asm: --clobbers needs an argument"
  | "--output" :: r :: rest, t, o => goInline rest t { o with outputs := o.outputs ++ [r], check := true }
  | ["--output"], _, _ => .error "inline-asm: --output needs an argument"
  | "--implicit-cc" :: rest, t, o => goInline rest t { o with implicitCc := true, check := true }
  | arg :: rest, t, o =>
    if arg.startsWith "--features=" then do
      let fs ← parseFeatures (arg.drop "--features=".length).toString
      goInline rest t { o with features := (o.features ++ fs).eraseDups }
    else if arg.startsWith "--" then .error s!"inline-asm: unknown option '{arg}'"
    else if t.isSome then .error "inline-asm: more than one template"
    else goInline rest (some arg) o

/-- Parse the arguments of `lean-verified-asm inline-asm` (after `inline-asm`). -/
def parseInline (args : List String) : Except String InlineOptions :=
  goInline args none { template := "" }

end X86Asm.Cli
