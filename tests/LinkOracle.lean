/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LinkSample

/-!
# The link oracle

Writes, for each code model, the sample program (`LinkSample.sample`, checked by
`Program.check` and `Program.checkCodeModel`) and its C harness, and the negative samples,
into a directory. `tests/link-oracle.sh` then assembles the samples, links them (`gcc -no-pie`;
`gcc -pie -Wl,-z,text`; a shared library with `gcc -shared -Wl,-z,text` and a PIE harness
linked against it, which interposes its global symbols), checks with `readelf -d` that no
output has `TEXTREL`, runs the harnesses (every access must agree with C), and checks that each
negative sample, which the checker rejects, also fails to link with `-z text`.

Usage: `link-oracle DIR`.
-/

open LeanX86Asm LinkSample

def cmName : CodeModel → String
  | .nonPic => "nonpic" | .pie => "pie" | .pic => "pic"

def main (args : List String) : IO UInt32 := do
  let some dir := args[0]? | IO.eprintln "usage: link-oracle DIR"; return 2
  let mut bad := false
  for cm in [CodeModel.nonPic, .pie, .pic] do
    let p := sample cm
    let errs := p.check ++ p.checkCodeModel cm
    unless errs.isEmpty do
      IO.eprintln s!"FAIL {cmName cm}: the sample has checker errors: {errs.take 5}"
      bad := true
    IO.FS.writeFile s!"{dir}/{cmName cm}.s" p.print
    IO.FS.writeFile s!"{dir}/{cmName cm}-harness.c" (harness cm)
    for (name, k, q) in negatives cm do
      unless (q.checkCodeModel cm).map (·.kind) == [k] && q.check.isEmpty do
        IO.eprintln s!"FAIL {cmName cm}/{name}: the checker does not report exactly {repr k}"
        bad := true
      IO.FS.writeFile s!"{dir}/neg-{cmName cm}-{name}.s" q.print
  return if bad then 1 else 0
