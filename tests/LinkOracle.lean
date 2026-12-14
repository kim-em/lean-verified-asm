/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import LinkSample
import ElfOut
import X86Asm.Link.Relocs
import X86Asm.Interface

/-!
# The link oracle

Writes, for each code model, the sample program (`LinkSample.sample`, checked by
`Program.check` and `Program.checkLink`) and its C harness, the `pic` sample with initial-exec
TLS (`iePic`), and the negative samples, into a directory. `tests/link-oracle.sh` then assembles the samples, links them (`gcc -no-pie`;
`gcc -pie -Wl,-z,text`; a shared library with `gcc -shared -Wl,-z,text` and a PIE harness
linked against it, which interposes its global symbols; the same for the initial-exec library,
whose `R_X86_64_TPOFF64` GOT relocations must survive linking, so the harness reads
loader-filled offsets), checks with `readelf -d` that no output has `TEXTREL`, runs the
harnesses (every access must agree with C). Two assembler fixtures: folded `bt` immediates
(`btFixtures`, which `as` must accept or reject as listed), and the return address after a GOT
call that `ld` relaxes (`retAddr`: with `ld`'s default `-z call-nop=prefix-addr` it is the
call's successor; the script also checks that `suffix-nop` breaks this, so the fixture can
detect it). The executables are also linked against a provider
library defining their imports (`provider`; the common symbol is defined there protected), with
harnesses compiled `-fPIC` so that only the sample can create copy relocations: there must be
none, and the imports must stay dynamic (`R_X86_64_GLOB_DAT`, `R_X86_64_TPOFF64`). It checks that each
negative sample, which the checker rejects, also fails to link with `-z text`.

Usage: `link-oracle DIR`.
-/

open X86Asm VerifiedAsm LinkSample

def cmName : CodeModel → String
  | .nonPic => "nonpic" | .pie => "pie" | .pic => "pic"

def main (args : List String) : IO UInt32 := do
  let some dir := args[0]? | IO.eprintln "usage: link-oracle DIR"; return 2
  let mut bad := false
  for (cm, iePic, name) in [(CodeModel.nonPic, false, "nonpic"), (.pie, false, "pie"),
      (.pic, false, "pic"), (.pic, true, "pic-ie")] do
    let p := sample cm iePic
    let errs := p.check ++ p.checkLink cm iePic
    unless errs.isEmpty do
      IO.eprintln s!"FAIL {name}: the sample has checker errors: {errs.take 5}"
      bad := true
    ElfOut.writeProgram s!"{dir}/{name}" (← peepholeChecked { codeModel := cm, iePic } p)
    IO.FS.writeFile s!"{dir}/{name}-harness.c" (harness cm)
    if cm != .pic then IO.FS.writeFile s!"{dir}/{name}-dso-harness.c" (harness cm true)
  IO.FS.writeFile s!"{dir}/provider.c" provider
  -- Assembler fixtures: folded `bt` immediates (the checker's verdict here, `as`'s in the
  -- script), and the return address after a relaxed GOT call.
  for (name, q, ok, asOk) in btFixtures do
    unless q.check.isEmpty && (q.checkLink .pie).isEmpty == ok do
      IO.eprintln s!"FAIL {name}: the checker does not {if ok then "accept" else "reject"} it"
      bad := true
    -- A fixture `as` rejects is `NAME.rej.s` (tests/elf/compare.py does not pair those). The
    -- others get their direct objects, or the writer's refusal: it does not encode label
    -- differences in instructions (the `as` path).
    if asOk then
      ElfOut.writeProgram s!"{dir}/{name}" q
        (allowRefusal := some "unsupported expression (not a constant, sym+k or sym+k-.): (.L")
    else
      IO.FS.writeFile s!"{dir}/{name}.rej.s" q.print
      CommentProbe.hook s!"{dir}/{name}.rej" q
  unless retAddr.check.isEmpty && (retAddr.checkLink .pie).isEmpty do
    IO.eprintln "FAIL ret-addr: the checker rejects the fixture"; bad := true
  ElfOut.writeProgram s!"{dir}/ret-addr" retAddr
  IO.FS.writeFile s!"{dir}/ret-addr-harness.c" retAddrHarness
  -- Performance smoke test: 16000 short branches, each to the next item, with 16000 symbols,
  -- through the link checker (`checkCodeModel` and `relocErrors`) quickly.
  let n := 16000 + (args.length - args.length)
  let t0 ← IO.monoMsNow
  let pairs := branchPairs n
  let errs ← IO.lazyPure fun _ => pairs.checkLink .pie
  let t1 ← IO.monoMsNow
  let errs := errs ++ pairs.check
  unless errs.isEmpty do
    IO.eprintln s!"FAIL branch pairs: checker errors {errs.take 3}"
    bad := true
  if t1 - t0 > 2000 then
    IO.eprintln s!"FAIL branch pairs: checking {n} short branches took {t1 - t0} ms"
    bad := true
  IO.println s!"link-oracle: checked {n} short branches with {n} symbols in {t1 - t0} ms"
  for cm in [CodeModel.pie, .pic] do
    for (name, k, q) in negatives cm do
      unless (q.checkLink cm).map (·.kind) == [k] && wellFormedNegative name q do
        IO.eprintln s!"FAIL {cmName cm}/{name}: the checker does not report exactly {repr k}"
        bad := true
      -- The negative samples do not pass `check`, so the peephole pass does not see them.
      -- The encoder refuses `gottpoff-lea`'s `lea` (`as` 2.46 too), so it has no direct object.
      ElfOut.writeProgram s!"{dir}/neg-{cmName cm}-{name}" q
        (allowRefusal := if name == "gottpoff-lea" then some "no relocation for @gottpoff" else none)
  return if bad then 1 else 0
