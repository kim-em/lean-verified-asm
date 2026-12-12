/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm
import Encoding.Unit
import CallTests

/-!
# Test driver (`lake test`)

Unit tests of the pure library code. Harnesses that need external tools
(`as`, `gcc`, `objdump`) live in `tests/*.sh` and are run by CI separately.
-/

open LeanX86Asm.Cli

structure Failure where
  name : String
  msg : String

abbrev TestM := StateT (Array Failure) IO

def check (name : String) (ok : Bool) (msg : String := "") : TestM Unit := do
  unless ok do modify (·.push { name, msg })

def parses (args : List String) (p : Options → Bool) : Bool :=
  match parse args with
  | .ok o => p o
  | .error _ => false

def rejects (args : List String) : Bool :=
  match parse args with
  | .ok _ => false
  | .error _ => true

def cliTests : TestM Unit := do
  check "minimal" <| parses ["in.json", "-o", "out.s"] fun o =>
    o.input == "in.json" && o.output == "out.s" && o.codeModel == .nonPic &&
    o.emit == .asm && !o.cet && !o.stackProtector && !o.peephole && o.features.isEmpty
  check "output first" <| parses ["-o", "out.s", "in.json"] fun o => o.input == "in.json"
  check "pic" <| parses ["in.json", "-o", "o", "--pic"] (·.codeModel == .pic)
  check "pie" <| parses ["--pie", "in.json", "-o", "o"] (·.codeModel == .pie)
  check "pic and pie" <| rejects ["in.json", "-o", "o", "--pic", "--pie"]
  check "pic twice" <| parses ["in.json", "-o", "o", "--pic", "--pic"] (·.codeModel == .pic)
  check "flags" <| parses ["in.json", "-o", "o", "--cet", "--stack-protector", "--peephole"]
    fun o => o.cet && o.stackProtector && o.peephole
  check "emit obj" <| parses ["in.json", "-o", "o", "--emit=obj"] (·.emit == .obj)
  check "emit bad" <| rejects ["in.json", "-o", "o", "--emit=elf"]
  check "features" <| parses ["in.json", "-o", "o", "--features=popcnt,ABM,bmi1", "--features=cx16"]
    (·.features == [.popcnt, .lzcnt, .bmi1, .cx16])
  check "features dedup" <| parses ["in.json", "-o", "o", "--features=lzcnt,abm"]
    (·.features == [.lzcnt])
  check "feature unknown" <| rejects ["in.json", "-o", "o", "--features=avx"]
  check "no input" <| rejects ["-o", "o"]
  check "no output" <| rejects ["in.json"]
  check "dangling -o" <| rejects ["in.json", "-o"]
  check "two inputs" <| rejects ["a.json", "b.json", "-o", "o"]
  check "two outputs" <| rejects ["a.json", "-o", "o", "-o", "p"]
  check "unknown option" <| rejects ["a.json", "-o", "o", "--fast"]
  check "-o option" <| rejects ["a.json", "-o", "--cet"]
  check "-o empty" <| rejects ["a.json", "-o", ""]
  check "-o dash file" <| parses ["a.json", "-o", "./-x.s"] (·.output == "./-x.s")
  check "empty input" <| rejects ["", "-o", "o"]

def encodingTests : TestM Unit := do
  for f in Encoding.byteFailures do check "encoding bytes" false f
  for f in Encoding.edgeFailures do check "encoding edge cases" false f
  for f in Encoding.classificationFailures .quick 1 do check "encoding classification" false f
  for f in Encoding.roundTripFailures .quick 1 do check "encoding round trip" false f

def main : IO UInt32 := do
  let ((), failures) ← (cliTests *> encodingTests).run #[]
  let ((), callFailures) ← CallTests.run.run #[]
  let failures := failures ++ callFailures.map ({ name := ·, msg := "" })
  for f in failures do
    IO.eprintln s!"FAIL {f.name} {f.msg}"
  if failures.isEmpty then
    IO.println "tests: all passed"
    return 0
  else
    IO.eprintln s!"tests: {failures.size} failed"
    return 1
