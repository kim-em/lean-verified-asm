/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm
import CommentProbe

/-!
# `comment-probe`: the JSON corpus with comments everywhere

```
comment-probe OUTDIR LIST
```

`LIST` has one program per line: a name, the JSON file and the CLI flags it is run with, separated
by tabs (as `scripts/golden.sh` reads `tests/json/cases.json` and `json-gen`'s `index.json`);
the printing options among the flags (`--decls-at-use`) are honoured. The flags are parsed as
x86-64's (`X86Asm.Cli.parse`, after `--target=x86_64`).
Each program the decoder accepts is probed (`CommentProbe.probe`) for its own target and for
every target of `CommentProbe.grid` with its features. When its own target accepts it,
`OUTDIR/NAME.s` and `OUTDIR/NAME.commented.s` get the source of the program and of the program
with comments everywhere (`CommentProbe.insertComments`), and `NAME-peephole.s` and
`NAME-peephole.commented.s` the same after `peephole`, for `tests/comment-probe.sh` to assemble.
Exits 1 if any program differs.
-/

open X86Asm VerifiedAsm CommentProbe

def main (args : List String) : IO UInt32 := do
  let [outDir, list] := args
    | IO.eprintln "usage: comment-probe OUTDIR LIST"; return 2
  IO.FS.createDirAll outDir
  let mut bad := 0
  let mut probed := 0
  let mut accepted := 0
  let mut undecoded := 0
  for line in (← IO.FS.readFile list).splitOn "\n" do
    if line.isEmpty then continue
    let (name, file, flags) ← match line.splitOn "\t" with
      | name :: file :: flags => pure (name, file, flags)
      | _ => throw (IO.userError s!"comment-probe: bad line {line.quote}")
    let opts ← match Cli.parse ([file, "-o", "unused.s", "--target=x86_64"] ++ flags) with
      | .ok o => pure o
      | .error e => throw (IO.userError s!"comment-probe: {name}: {e}")
    let t : Target := { codeModel := opts.codeModel, features := opts.features, cet := opts.cet,
                        stackProtector := opts.stackProtector }
    let some text := String.fromUTF8? (← IO.FS.readBinFile file) | undecoded := undecoded + 1; continue
    let .ok p := Program.fromJsonString text | undecoded := undecoded + 1; continue
    probed := probed + 1
    let popts : PrintOptions := { declsAtUse := opts.declsAtUse }
    let diffs := probe p popts (t :: grid opts.features)
    unless diffs.isEmpty do
      bad := bad + 1
      IO.eprintln s!"comment-probe: {name} ({file} {" ".intercalate flags}): comments change the result:"
      for d in diffs.toList.take 8 do IO.eprintln s!"  {d}"
    match check t p, check t (insertComments p) with
    | .ok c, .ok c' =>
      accepted := accepted + 1
      IO.FS.writeFile s!"{outDir}/{name}.s" (print c popts)
      IO.FS.writeFile s!"{outDir}/{name}.commented.s" (print c' popts)
      IO.FS.writeFile s!"{outDir}/{name}-peephole.s" (print (peephole c) popts)
      IO.FS.writeFile s!"{outDir}/{name}-peephole.commented.s" (print (peephole c') popts)
    | _, _ => pure ()
  IO.println s!"comment-probe: {probed} programs probed ({accepted} accepted by their own \
    target, {undecoded} not decoded), {bad} with differences"
  return if bad == 0 then 0 else 1
