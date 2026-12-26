/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import LinkSample
import ElfOut
import ElfOutChecked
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

Copy relocations (issue #39): `copySample`, which refers directly to shared-library data
objects and to a common symbol, passes the checkers under `nonPic` with `assumeCopy` (and
`X86Asm.check` with `assumeCopyRelocs`), and without the flag, or under `pie` and `pic`, is
rejected with `preemptibleDirect` only. The script links it with
`gcc -no-pie` against `libcopy.so`, checks that `ld` made an `R_X86_64_COPY` for each of the four
names, and runs `copyHarness`. (A PIE with only the PC-relative references would link too: GNU
`ld` makes copy relocations in PIEs as well. The checker refuses them under `pie` by design: the
`pie` model reaches every preemptible name through the GOT.) The `copyCases` record which
references force the copy: the checker's verdict on each, and the outcome of linking it against
`libcopy.so` (a copy, no copy, or a link failure), which the script checks exactly. The
`outsideContract` programs, accepted with the flag, are linked against the flag's whole-link
requirements, and the script reports what `ld` does with them.

Canonical PLT entries (issue #56): `pltSample`, which takes the addresses of shared-library
functions directly, passes the checkers under `nonPic` with `assumePlt` (and `X86Asm.check`
with `assumeCanonicalPlt`), and without the flag, with `assumeCopyRelocs` instead, or under
`pie` and `pic`, is rejected with `preemptibleDirect` only. The script links it with
`gcc -no-pie` against `libplt.so`, checks that the executable's dynamic symbols `puts` and
`lx_plt_fn` are undefined with a nonzero value (the canonical PLT entry, psABI), and runs
`pltHarness`, which checks function-pointer equality between the sample, C and the library.
The `pltCases` record which references give the canonical entry, checked like the `copyCases`
(the outcome of linking against `libplt.so`: canonical, plain, or a link failure), and
`pltAddr` is linked against two of the flag's whole-link requirements (reported).

References from a non-allocated section (issue #154): `X86Asm.check` accepts exactly the
`nonAllocCases` listed as accepted, each of which must link (with its TLS pair where it needs
one), and the script links each case alone under its code model and checks the listed outcome: a
link (with the local-dynamic pair where one is listed), a failure, or (`may-link`) either, where
upstream GNU `ld` 2.46 links what its Ubuntu 2.46-3ubuntu2.2 build refuses.

Addend bounds (issue #79): `addendSample`, whose references to a local object and a thread-local
one are at each end of their kinds' addend ranges (`RelocKind.addendRange`), passes the checkers
under `nonPic`; the script links it with `gcc -no-pie` and runs `addendHarness`, which checks
every linked value. The
`addendOver` cases, one past each end, are refused (`addendRange`), and the script links each,
checking what `ld` does: it links all but the issue's `movq $local+2147483648` and a module
offset below `-2^31`. The thread-local references (`R_X86_64_TPOFF32`, `R_X86_64_DTPOFF32`)
are among both. The `addendFar` TLS cases sit at the extreme layout the TLS premise allows (a
block of `2^31 - 2^22` bytes), and the `addendEdge` cases at the `pie`/`pic` limit (the object
exactly `0x7effffff` bytes from the anchor, the script resizing the padding): the checker
accepts those at the bounds and refuses one past them, and the script checks that `ld` links
the former and refuses the latter (for each refused `addendEdge` case, with a control at the same
distance that links). `addendFar` also has `pie`/`pic` regression probes for
Codex's round-2 counterexample, about `0x7ed02000` bytes away. `tpAlignSample` is outside the
static TLS contract: the checker accepts it, and the script shows `ld` refusing it when a
companion object's alignment (or, with a misaligned TLS start, the placement) makes the static
TLS size `ld` subtracts exceed `2^31 - 2^22`.

Usage: `link-oracle DIR`.
-/

open X86Asm VerifiedAsm LinkSample

def cmName : CodeModel → String
  | .nonPic => "nonpic" | .pie => "pie" | .pic => "pic"

/-- This thread's CPU time in nanoseconds, the first field of Linux's
`/proc/thread-self/schedstat`, or `none` where that file cannot be read. The counter advances in
scheduler updates, so it is only accurate over intervals much longer than a few milliseconds. -/
def schedNanos? : IO (Option Nat) := do
  try
    let s ← IO.FS.readFile "/proc/thread-self/schedstat"
    return (s.splitOn " ").head?.bind String.toNat?
  catch _ => return none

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
  -- Copy relocations: accepted under `nonPic` with `assumeCopy` only.
  let cp := copySample
  let cpErrs := cp.check ++ cp.checkLink .nonPic (assumeCopy := true)
  unless cpErrs.isEmpty do
    IO.eprintln s!"FAIL copy: the sample has checker errors: {cpErrs.take 5}"
    bad := true
  let cpTarget : Target := { codeModel := .nonPic, assumeCopyRelocs := true }
  if let .error es := X86Asm.check cpTarget cp then
    IO.eprintln s!"FAIL copy: check rejects the sample: {es.toList.take 3 |>.map toString}"
    bad := true
  if (X86Asm.check { codeModel := .nonPic } cp).toOption.isSome then
    IO.eprintln "FAIL copy: check accepts the sample without assumeCopyRelocs"
    bad := true
  for (cm, copy) in [(CodeModel.nonPic, false), (.pie, false), (.pic, false), (.pie, true),
      (.pic, true)] do
    let ks := (cp.checkLink cm (assumeCopy := copy)).map (·.kind)
    unless !ks.isEmpty && ks.all (fun k => copyNames.any (k == .preemptibleDirect ·)) &&
        copyNames.all (fun n => ks.contains (.preemptibleDirect n)) do
      IO.eprintln s!"FAIL copy/{cmName cm}/{copy}: expected only preemptibleDirect errors, for every name: {repr (ks.take 5)}"
      bad := true
  ElfOut.writeProgram s!"{dir}/copy" (← peepholeChecked cpTarget cp)
  IO.FS.writeFile s!"{dir}/copy-harness.c" copyHarness
  IO.FS.writeFile s!"{dir}/libcopy.c" copyLib
  -- What forces a copy: the checker's verdict here, `ld`'s in the script (`copy-cases.txt`).
  let mut manifest := ""
  for (name, q, ok, outcome, diag) in copyCases do
    unless (outcome == "fail") == (diag != "") && wordSpec q != "?" do
      IO.eprintln s!"FAIL copy-case {name}: a failure needs its ld diagnostic, and only a failure; the word must be sym+A or sym+A - ."
      bad := true
    unless q.check.isEmpty && (q.checkLink .nonPic (assumeCopy := true)).isEmpty == ok &&
        -- Without the flag, only what needs no copy (the dynamic `.quad`) is accepted.
        (q.checkLink .nonPic).isEmpty == (ok && outcome == "nocopy") do
      let es := (q.check ++ q.checkLink .nonPic (assumeCopy := true)).take 3
      IO.eprintln s!"FAIL copy-case {name}: the checker does not {if ok then "accept" else "reject"} it: {es}"
      bad := true
    ElfOut.writeProgram s!"{dir}/cc-{name}" q
    manifest := manifest ++ s!"{name}\t{outcome}\t{wordSpec q}\t{diag}\n"
  IO.FS.writeFile s!"{dir}/copy-cases.txt" manifest
  -- Outside the contract of `assumeCopyRelocs`: accepted with the flag, linked by the script
  -- against the requirements, to show what `ld` does.
  for (name, q) in outsideContract do
    unless q.check.isEmpty && (q.checkLink .nonPic (assumeCopy := true)).isEmpty do
      IO.eprintln s!"FAIL outside-contract {name}: the checker rejects it with the flag"
      bad := true
    ElfOut.writeProgram s!"{dir}/oc-{name}" q
  -- Canonical PLT entries: accepted under `nonPic` with `assumePlt` only.
  let pl := pltSample
  let plErrs := pl.check ++ pl.checkLink .nonPic (assumePlt := true)
  unless plErrs.isEmpty do
    IO.eprintln s!"FAIL plt: the sample has checker errors: {plErrs.take 5}"
    bad := true
  let plTarget : Target := { codeModel := .nonPic, assumeCanonicalPlt := true }
  if let .error es := X86Asm.check plTarget pl then
    IO.eprintln s!"FAIL plt: check rejects the sample: {es.toList.take 3 |>.map toString}"
    bad := true
  for t in [{ codeModel := .nonPic } , { codeModel := .nonPic, assumeCopyRelocs := true },
      { codeModel := .pie, assumeCanonicalPlt := true }, { codeModel := .pic, assumeCanonicalPlt := true }] do
    if (X86Asm.check t pl).toOption.isSome then
      IO.eprintln s!"FAIL plt: check accepts the sample under {cmName t.codeModel} without assumeCanonicalPlt in effect"
      bad := true
  for (cm, plt) in [(CodeModel.nonPic, false), (.pie, false), (.pic, false), (.pie, true),
      (.pic, true)] do
    let ks := (pl.checkLink cm (assumePlt := plt)).map (·.kind)
    unless !ks.isEmpty && ks.all (fun k => pltNames.any (k == .preemptibleDirect ·)) &&
        pltNames.all (fun n => ks.contains (.preemptibleDirect n)) do
      IO.eprintln s!"FAIL plt/{cmName cm}/{plt}: expected only preemptibleDirect errors, for every name: {repr (ks.take 5)}"
      bad := true
  -- Through the checked emitters (`X86Asm.print`, `encodeObject`), which write the undefined
  -- functions `STT_FUNC` under `Target.typedImports`: the script links the result against a
  -- provider exporting `lx_plt_fn` untyped too, where an untyped import would be a copy.
  match X86Asm.check plTarget (← peepholeChecked plTarget pl) with
  | .ok c => ElfOut.writeChecked s!"{dir}/plt" c
  | .error es =>
    IO.eprintln s!"FAIL plt: check rejects the sample: {es.toList.take 3 |>.map toString}"
    bad := true
  -- The isolated cases (some of which `check` refuses) with the same imports.
  let typed : PrintOptions := { typedImports := true }
  IO.FS.writeFile s!"{dir}/plt-harness.c" pltHarness
  IO.FS.writeFile s!"{dir}/libplt.c" pltLib
  -- What gives the canonical entry: the checker's verdict here, `ld`'s in the script
  -- (`plt-cases.txt`).
  let mut pmanifest := ""
  for (name, q, ok, outcome, diag) in pltCases do
    unless (outcome == "fail") == (diag != "") && wordSpec q != "?" do
      IO.eprintln s!"FAIL plt-case {name}: a failure needs its ld diagnostic, and only a failure; the word must be sym+A or sym+A - ."
      bad := true
    unless q.check.isEmpty && (q.checkLink .nonPic (assumePlt := true)).isEmpty == ok &&
        -- Without the flag, only what takes no direct address (the dynamic `.quad`, a `@PLT`
        -- call) is accepted.
        (q.checkLink .nonPic).isEmpty == (ok && outcome == "plain") do
      let es := (q.check ++ q.checkLink .nonPic (assumePlt := true)).take 3
      IO.eprintln s!"FAIL plt-case {name}: the checker does not {if ok then "accept" else "reject"} it: {es}"
      bad := true
    ElfOut.writeProgram s!"{dir}/pc-{name}" q typed
    pmanifest := pmanifest ++ s!"{name}\t{outcome}\t{wordSpec q}\t{diag}\n"
  IO.FS.writeFile s!"{dir}/plt-cases.txt" pmanifest
  unless pltAddr.check.isEmpty && (pltAddr.checkLink .nonPic (assumePlt := true)).isEmpty do
    IO.eprintln "FAIL outside-contract plt-addr: the checker rejects it with the flag"
    bad := true
  ElfOut.writeProgram s!"{dir}/oc-plt-addr" pltAddr typed
  -- References from a non-allocated section (issue #154): `X86Asm.check`'s verdict here, `ld`'s
  -- in the script (`nonalloc-cases.txt`). An accepted case must link with its entries.
  let mut namanifest := ""
  for (name, cm, iePic, q, accepted, outcome) in nonAllocCases do
    let r := X86Asm.check { codeModel := cm, iePic } q
    unless q.check.isEmpty && r.toOption.isSome == accepted &&
        (accepted == (outcome == "link" || outcome == "link-dtpmod")) do
      let es := match r with | .ok _ => [] | .error es => es.toList.take 3 |>.map toString
      IO.eprintln s!"FAIL nonalloc-case {name}: check does not {if accepted then "accept" else "refuse"} it, or its listed outcome does not match: {es}"
      bad := true
    ElfOut.writeProgram s!"{dir}/na-{name}" q
    namanifest := namanifest ++ s!"{name}\t{cmName cm}\t{outcome}\n"
  IO.FS.writeFile s!"{dir}/nonalloc-cases.txt" namanifest
  -- Addend bounds (issue #79): the sample at every end of the addend ranges is accepted (the
  -- script links it and checks every value); one past each end is refused (`addendRange`), and
  -- the script links those too, against what `addend-cases.txt` says `ld` does.
  let ab := addendSample
  let abTarget : Target := { codeModel := .nonPic }
  let abErrs := ab.check ++ ab.checkLink .nonPic
  unless abErrs.isEmpty do
    IO.eprintln s!"FAIL addend: the sample has checker errors: {abErrs.take 5}"
    bad := true
  match X86Asm.check abTarget (← peepholeChecked abTarget ab) with
  | .ok c => ElfOut.writeChecked s!"{dir}/addend" c
  | .error es =>
    IO.eprintln s!"FAIL addend: check rejects the sample: {es.toList.take 3 |>.map toString}"
    bad := true
  IO.FS.writeFile s!"{dir}/addend-harness.c" addendHarness
  let mut amanifest := ""
  for (name, q, sym, diag) in addendOver do
    unless q.check.isEmpty && (q.checkLink .nonPic).map (·.kind) == [.addendRange sym] &&
        (X86Asm.check abTarget q).toOption.isNone do
      IO.eprintln s!"FAIL addend-case {name}: the checker does not refuse it with exactly addendRange: {(q.check ++ q.checkLink .nonPic).take 3}"
      bad := true
    ElfOut.writeProgram s!"{dir}/ab-{name}" q
    amanifest := amanifest ++ s!"{name}\t{diag}\n"
  IO.FS.writeFile s!"{dir}/addend-cases.txt" amanifest
  -- At the extreme layouts the premises allow (`addendFar`): the checker accepts the cases at
  -- the bounds and refuses one past them, as `ld` does there (the script links each).
  let mut fmanifest := ""
  for (name, q, cm, sym, diag) in addendFar do
    let want : List ErrorKind := if sym.isEmpty then [] else [.addendRange sym]
    unless q.check.isEmpty && (q.checkLink cm).map (·.kind) == want do
      IO.eprintln s!"FAIL addend-far {name}: the checker does not {if sym.isEmpty then "accept it" else "refuse it with exactly addendRange"}: {(q.check ++ q.checkLink cm).take 3}"
      bad := true
    ElfOut.writeProgram s!"{dir}/af-{name}" q
    let mode := match cm with | .nonPic => "nonpic" | .pie => "pie" | .pic => "pic"
    fmanifest := fmanifest ++ s!"{name}\t{mode}\t{diag}\n"
  IO.FS.writeFile s!"{dir}/addend-far.txt" fmanifest
  -- At the `pie`/`pic` limit itself (`addendEdge`; the script resizes the padding).
  let mut emanifest := ""
  for (name, q, cm, anchor, off, sym, diag, k, ctl) in addendEdge do
    let want : List ErrorKind := if sym.isEmpty then [] else [.addendRange sym]
    unless q.check.isEmpty && (q.checkLink cm).map (·.kind) == want do
      IO.eprintln s!"FAIL addend-edge {name}: the checker does not {if sym.isEmpty then "accept it" else "refuse it with exactly addendRange"}: {(q.check ++ q.checkLink cm).take 3}"
      bad := true
    ElfOut.writeProgram s!"{dir}/ae-{name}" q
    let mode := if cm == .pie then "pie" else "pic"
    emanifest := emanifest ++ s!"{name}\t{mode}\t{anchor}\t{off}\t{k}\t{ctl}\t{diag}\n"
  IO.FS.writeFile s!"{dir}/addend-edge.txt" emanifest
  -- Outside the TLS contract (`tpAlignSample`): the checker accepts both, and the script shows
  -- `ld` refusing the one at the end of the range when the segment's alignment breaks it.
  for (name, k) in [("oc-tp-align-0", (0 : Int64)), ("oc-tp-align", -4194304)] do
    let q := tpAlignSample k
    unless q.check.isEmpty && (q.checkLink .pie).isEmpty do
      IO.eprintln s!"FAIL {name}: the checker rejects it: {(q.check ++ q.checkLink .pie).take 3}"
      bad := true
    ElfOut.writeProgram s!"{dir}/{name}" q
  unless addendJmp.check.isEmpty && (addendJmp.checkLink .nonPic).isEmpty do
    IO.eprintln s!"FAIL addend-jmp: the checker rejects the relaxed jmp: {(addendJmp.check ++ addendJmp.checkLink .nonPic).take 3}"
    bad := true
  ElfOut.writeProgram s!"{dir}/ab-jmp" addendJmp
    (allowRefusal := some "its value depends on bytes across a relaxable branch")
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
  -- Performance smoke test: the link checker (`checkCodeModel` and `relocErrors`) must scale
  -- linearly. It checks `n` and `4n` short branches, each to the next item, with as many
  -- symbols, three times each, and fails if the larger checks take more than 10 times as long in
  -- total as the smaller ones (linear work gives about 4, quadratic about 16). Times are this
  -- thread's CPU time where Linux provides it (`schedNanos?`), so time spent descheduled on a
  -- loaded machine does not count (#88); the clock is chosen once, and the sizes are large
  -- enough (tens of milliseconds per check) for the counter's update granularity not to matter.
  let n := 8000 + (args.length - args.length)
  let pairsSmall := branchPairs n
  let pairsLarge := branchPairs (4 * n)
  let cpu := (← schedNanos?).isSome
  let now : IO Nat := do
    if cpu then
      if let some t ← schedNanos? then return t
      throw (IO.userError "link-oracle: /proc/thread-self/schedstat became unreadable")
    IO.monoNanosNow
  let mut small := 0
  let mut large := 0
  for i in [0:3] do
    let t0 ← now
    let errsSmall ← IO.lazyPure fun _ => pairsSmall.checkLink .pie
    let t1 ← now
    let errsLarge ← IO.lazyPure fun _ => pairsLarge.checkLink .pie
    let t2 ← now
    small := small + (t1 - t0)
    large := large + (t2 - t1)
    if i == 0 then
      let errs := errsSmall ++ errsLarge ++ pairsSmall.check ++ pairsLarge.check
      unless errs.isEmpty do
        IO.eprintln s!"FAIL branch pairs: checker errors {errs.take 3}"
        bad := true
  let clock := if cpu then "CPU" else "wall-clock"
  if small < 10000000 then
    IO.eprintln s!"FAIL branch pairs: the {clock} timer measured only {small / 1000000} ms for \
      {3 * n} short branches, too little to compare"
    bad := true
  else if large > 10 * small then
    IO.eprintln s!"FAIL branch pairs: checking {4 * n} short branches took {large / 1000000} ms \
      ({clock}, three runs), against {small / 1000000} ms for {n}; the link checker is not linear"
    bad := true
  IO.println s!"link-oracle: checked {n} and {4 * n} short branches three times in \
    {small / 1000000} and {large / 1000000} ms ({clock})"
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
