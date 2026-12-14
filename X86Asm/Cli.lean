/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Feature
import VerifiedAsm.Program.Basic

/-!
# Command-line options

Parsing of the `lean-verified-asm` command line:

```
lean-verified-asm input.json -o out.s [--pic|--pie] [--features=...] [--cet]
            [--stack-protector] [--assume-copy-relocs] [--peephole] [--emit=asm|obj]
            [--decls-at-use]
lean-verified-asm inline-asm [--clobbers cc,memory,...] [--output REG]... [--features=...]
            TEMPLATE
```

`--decls-at-use` prints each symbol's declarations where it is first mentioned
(`PrintOptions.declsAtUse`); it is a printing option, so it is refused with `--emit=obj`.

The options are parsed by `parse` and `parseInline`. The parser is total and pure, so it is
tested directly (see `tests/`). The code model is the program layer's `VerifiedAsm.CodeModel`;
`Main.lean` turns the options into a `Target`.
-/
open VerifiedAsm

namespace X86Asm.Cli


/-- What to write. -/
inductive Emit where
  | asm
  | obj
  deriving DecidableEq, Repr, Inhabited

/-- Parsed command-line options. -/
structure Options where
  input : String
  output : String
  codeModel : CodeModel := .nonPic
  features : List Feature := []
  cet : Bool := false
  stackProtector : Bool := false
  /-- `--assume-copy-relocs`: `Target.assumeCopyRelocs`. -/
  assumeCopyRelocs : Bool := false
  peephole : Bool := false
  emit : Emit := .asm
  /-- `--decls-at-use` (`PrintOptions.declsAtUse`). -/
  declsAtUse : Bool := false
  deriving Repr, Inhabited

/-- The usage text. -/
def usage : String :=
  "usage: lean-verified-asm input.json -o out.s [--pic|--pie] [--features=f1,f2,...]\n" ++
  "                   [--cet] [--stack-protector] [--assume-copy-relocs] [--peephole]\n" ++
  "                   [--emit=asm|obj] [--decls-at-use]\n" ++
  "       lean-verified-asm inline-asm [--clobbers c1,c2,...] [--output REG]... [--features=f1,...]\n" ++
  "                   TEMPLATE\n" ++
  "features: popcnt, lzcnt (abm), bmi1, cx16, adx, bmi2, fma"

/-- Accumulator for `parse`. -/
private structure Acc where
  input : Option String := none
  output : Option String := none
  codeModel : Option CodeModel := none
  features : List Feature := []
  cet : Bool := false
  stackProtector : Bool := false
  assumeCopyRelocs : Bool := false
  peephole : Bool := false
  emit : Emit := .asm
  declsAtUse : Bool := false

private def parseFeatures (s : String) : Except String (List Feature) :=
  (s.splitOn ",").filter (· ≠ "") |>.mapM fun f =>
    match Feature.parse? f with
    | some x => .ok x
    | none => .error s!"unknown feature '{f}'"

private def setCodeModel (acc : Acc) (m : CodeModel) : Except String Acc :=
  match acc.codeModel with
  | none => .ok { acc with codeModel := some m }
  | some m' => if m = m' then .ok acc else .error "--pic and --pie are mutually exclusive"

private def go : List String → Acc → Except String Acc
  | [], acc => .ok acc
  | "-o" :: out :: rest, acc =>
    if acc.output.isSome then .error "-o given more than once"
    else if out.isEmpty then .error "-o needs a non-empty file name"
    else if out.startsWith "-" then .error s!"-o needs a file name, got option '{out}' (write ./{out} for such a file)"
    else go rest { acc with output := some out }
  | ["-o"], _ => .error "-o needs an argument"
  | "--pic" :: rest, acc => do go rest (← setCodeModel acc .pic)
  | "--pie" :: rest, acc => do go rest (← setCodeModel acc .pie)
  | "--cet" :: rest, acc => go rest { acc with cet := true }
  | "--stack-protector" :: rest, acc => go rest { acc with stackProtector := true }
  | "--assume-copy-relocs" :: rest, acc => go rest { acc with assumeCopyRelocs := true }
  | "--peephole" :: rest, acc => go rest { acc with peephole := true }
  | "--emit=asm" :: rest, acc => go rest { acc with emit := .asm }
  | "--emit=obj" :: rest, acc => go rest { acc with emit := .obj }
  | "--decls-at-use" :: rest, acc => go rest { acc with declsAtUse := true }
  | arg :: rest, acc =>
    if arg.startsWith "--features=" then do
      let fs ← parseFeatures (arg.drop "--features=".length).toString
      go rest { acc with features := (acc.features ++ fs).eraseDups }
    else if arg.startsWith "-" && arg ≠ "-" then
      .error s!"unknown option '{arg}'"
    else if arg.isEmpty then
      .error "empty input file name"
    else if acc.input.isSome then
      .error "more than one input file"
    else
      go rest { acc with input := some arg }

/-- Parse the command line (without the program name). -/
def parse (args : List String) : Except String Options := do
  let acc ← go args {}
  let some input := acc.input | .error "no input file"
  let some output := acc.output | .error "no output file (-o)"
  if acc.declsAtUse && acc.emit == .obj then
    .error "--decls-at-use is a printing option; it does not apply to --emit=obj"
  return { input, output, codeModel := acc.codeModel.getD .nonPic, features := acc.features,
           cet := acc.cet, stackProtector := acc.stackProtector,
           assumeCopyRelocs := acc.assumeCopyRelocs, peephole := acc.peephole, emit := acc.emit,
           declsAtUse := acc.declsAtUse }

/-- The options of `lean-verified-asm inline-asm`: the template (after operand substitution),
the declared clobbers, the register outputs and the enabled features. -/
structure InlineOptions where
  template : String
  clobbers : List String := []
  outputs : List String := []
  features : List Feature := []
  /-- Whether `--clobbers` or `--output` was given (even with an empty list): then the writes
  are checked. -/
  check : Bool := false
  deriving Repr, Inhabited

private def goInline : List String → Option String → InlineOptions →
    Except String InlineOptions
  | [], some t, o => .ok { o with template := t }
  | [], none, _ => .error "inline-asm: no template"
  | "--clobbers" :: cs :: rest, t, o =>
    goInline rest t
      { o with clobbers := o.clobbers ++ (cs.splitOn ",").filter (· ≠ ""), check := true }
  | ["--clobbers"], _, _ => .error "inline-asm: --clobbers needs an argument"
  | "--output" :: r :: rest, t, o => goInline rest t { o with outputs := o.outputs ++ [r], check := true }
  | ["--output"], _, _ => .error "inline-asm: --output needs an argument"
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
