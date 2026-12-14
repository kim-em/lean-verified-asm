/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm
import Encoding.Cases

/-!
# `att-roundtrip [quick|large] [SEED]` and `att-roundtrip lines FILE…`

The evidence for `X86Asm.Att.parseInstr (print i) = .ok i`.

* **Instances.** For every instance of the encoding oracle's generator
  (`Encoding.acceptedCases`) that the instruction checker accepts (all features enabled), print
  it with `x86_64.printInstr`, parse it back, and compare. The result must be the instance
  itself (*exact*), or differ only in a width index the instruction does not use (*same up to
  an unused index*: the same printing and the same encoding, e.g. `ret` at width `W32`, parsed
  at `W64`). Anything else (a refusal, or a different instruction) is a failure.
* **Lines.** For every instruction line of the given `.s` files (the golden corpus,
  `scripts/golden.sh`: a tab, then neither a directive, a comment nor a label), `print (parseInstr line)`
  must be the line.

Exit 0 when nothing fails, 1 otherwise.
-/

open X86Asm

def allFeatures : FeatureSet := [.popcnt, .lzcnt, .bmi1, .cx16, .adx, .bmi2, .fma]

def instances (m : Encoding.Mode) (seed : Nat) : IO UInt32 := do
  let cases := Encoding.acceptedCases m seed
  let mut checked := 0
  let mut exact := 0
  let mut modulo := 0
  let mut fails := 0
  for c in cases do
    let .ok frag := checkInstr allFeatures c.instr c.bs c.movabs | continue
    checked := checked + 1
    let printed := Att.print c.instr
    match Att.parseInstr printed with
    | .ok i =>
      if i == c.instr then exact := exact + 1
      else
        let same := Att.print i == printed &&
          (match checkInstr allFeatures i c.bs c.movabs with
            | .ok f => f.bytes == frag.bytes
            | .error _ => false)
        if same then modulo := modulo + 1
        else
          fails := fails + 1
          IO.eprintln s!"FAIL: `{printed}` parses to `{Att.print i}`: {repr i}"
    | .error e =>
      fails := fails + 1
      IO.eprintln s!"FAIL: `{printed}`: {e}"
  IO.println s!"att-roundtrip: {cases.length} instances, {checked} accepted by the checker: {exact} exact, {modulo} the same up to an unused index, {fails} failures"
  return if fails == 0 && checked > 0 then 0 else 1

def lines (files : List String) : IO UInt32 := do
  let mut n := 0
  let mut fails := 0
  for f in files do
    for line in (← IO.FS.readFile f).splitOn "\n" do
      unless line.startsWith "\t" do continue
      let text := (line.drop 1).copy
      if text.startsWith "." || text.startsWith "#" || text.endsWith ":" then continue
      n := n + 1
      match Att.parseInstr text with
      | .ok i =>
        unless Att.print i == text do
          fails := fails + 1
          IO.eprintln s!"FAIL: {f}: `{text}` reprints as `{Att.print i}`"
      | .error e =>
        fails := fails + 1
        IO.eprintln s!"FAIL: {f}: `{text}`: {e}"
  IO.println s!"att-roundtrip: {n} instruction lines in {files.length} files, {fails} failures"
  return if fails == 0 && n > 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | "lines" :: files => lines files
  | _ =>
    let m := if args.head? == some "large" then Encoding.Mode.large else .quick
    let seed := ((args.drop 1).head? >>= String.toNat?).getD 20261212
    instances m seed
