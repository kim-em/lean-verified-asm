/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/

/-!
# Command-line options

Parsing of the `lean-x86asm` command line:

```
lean-x86asm input.json -o out.s [--pic|--pie] [--features=...] [--cet]
            [--stack-protector] [--peephole] [--emit=asm|obj]
```

The parser is total and pure, so it is tested directly (see `tests/`).
-/

namespace LeanX86Asm.Cli

/-- The code model. All three use the small address-size model. -/
inductive CodeModel where
  /-- Position-dependent executable code (`-fno-pie`). -/
  | nonPic
  /-- Position-independent executable (`-fpie`). -/
  | pie
  /-- Position-independent shared-library code (`-fpic`). -/
  | pic
  deriving DecidableEq, Repr, Inhabited

/-- Optional CPU features that gate instruction forms. -/
inductive Feature where
  | popcnt
  /-- `lzcnt` (`LZCNT`, also known as `ABM`). -/
  | lzcnt
  /-- `tzcnt` and the other BMI1 instructions. -/
  | bmi1
  /-- `cmpxchg16b`. -/
  | cx16
  deriving DecidableEq, Repr, Inhabited

/-- The spelling accepted on the command line, matched case-insensitively. -/
def Feature.parse? (s : String) : Option Feature :=
  match s.toLower with
  | "popcnt" => some .popcnt
  | "lzcnt" | "abm" => some .lzcnt
  | "bmi1" | "bmi" => some .bmi1
  | "cx16" => some .cx16
  | _ => none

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
  peephole : Bool := false
  emit : Emit := .asm
  deriving Repr, Inhabited

/-- The usage text. -/
def usage : String :=
  "usage: lean-x86asm input.json -o out.s [--pic|--pie] [--features=f1,f2,...]\n" ++
  "                   [--cet] [--stack-protector] [--peephole] [--emit=asm|obj]\n" ++
  "features: popcnt, lzcnt (abm), bmi1, cx16"

/-- Accumulator for `parse`. -/
private structure Acc where
  input : Option String := none
  output : Option String := none
  codeModel : Option CodeModel := none
  features : List Feature := []
  cet : Bool := false
  stackProtector : Bool := false
  peephole : Bool := false
  emit : Emit := .asm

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
  | "--peephole" :: rest, acc => go rest { acc with peephole := true }
  | "--emit=asm" :: rest, acc => go rest { acc with emit := .asm }
  | "--emit=obj" :: rest, acc => go rest { acc with emit := .obj }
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
  return { input, output, codeModel := acc.codeModel.getD .nonPic, features := acc.features,
           cet := acc.cet, stackProtector := acc.stackProtector, peephole := acc.peephole,
           emit := acc.emit }

end LeanX86Asm.Cli
