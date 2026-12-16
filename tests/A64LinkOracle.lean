/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import A64LinkSample

/-!
# The AArch64 link oracle (`lake exe a64-link-oracle DIR`)

The AArch64 counterpart of `tests/LinkOracle.lean` (step 16.9 of milestone 16). Checks each
program of `A64LinkSample` with `check` and writes it, as GNU `as` source, with its C harness and
a manifest of what `ld` must do, into `DIR`, for `tests/aarch64/link-oracle.sh`, which assembles,
links and runs them:

* `sample cm` for each code model (`nonpic.s`, `pie.s`, `pic.s`), accepted by `check` under
  it, with `harness cm` (and `harness cm true`, against `provider`, for the executables, and
  `harness cm (strong := true)`), `extra` and `strong`;
* `negatives cm` for `pie` and `pic` (`neg-CM-NAME.s`, `negatives.txt`), each refused by `check`
  with the expected error, which `ld` must refuse too with the expected diagnostic;
* `facts` (`fact-NAME.s`, `fact-NAME.c`, `facts.txt`), each refused by `check` with the expected
  error, or accepted, and linked as listed;
* `copySample` (`copy.s`), accepted under `nonPic` with `assumeCopyRelocs` only, and
  `copyCases` (`cc-NAME.s`, `copy-cases.txt`), whose verdicts are the listed ones;
* `pltSample` (`plt.s`, printed with typed imports), accepted under `nonPic` with
  `assumeCanonicalPlt` only, and `pltCases` (`pc-NAME.s`, `plt-cases.txt`);
* `veneerSample` (`veneer.s`) and `farCases` (`far-NAME.s`, `far-cases.txt`), accepted.

Exits 1 when a verdict is not the expected one (the files are still written), 2 on bad usage.
-/

open VerifiedAsm AArch64Asm A64LinkSample

namespace A64LinkOracle

def cmName : CodeModel → String
  | .nonPic => "nonpic" | .pie => "pie" | .pic => "pic"

def tgt (cm : CodeModel) (copy plt : Bool := false) : Target :=
  { codeModel := cm, assumeCopyRelocs := copy, assumeCanonicalPlt := plt }

def errs (t : Target) (p : AArch64Asm.Program) : List String :=
  (checkErrors t p).toList.map toString

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- Whether `check` accepts `p` under `t`: the whole check (so the layout too), not only the
reference rules. -/
def accepted (t : Target) (p : AArch64Asm.Program) : Bool :=
  match check t p with
  | .ok _ => true
  | .error _ => false

/-- Whether the errors `es` are exactly one per position of `pos`, in order, each at its position
and containing `err`. -/
def refusedAt (es : List String) (err : String) (pos : List String) : Bool :=
  !pos.isEmpty && es.length == pos.length &&
    (es.zip pos).all fun (e, a) => e.startsWith s!"{a}: " && has e err

/-- `p` as `as` source: through `check` and `print` when `t` accepts it (so with the imports
typed under `Target.typedImports`), and otherwise `Program.print` with `typed`. -/
def source (t : Target) (p : AArch64Asm.Program) (typed : Bool := false) : String :=
  match check t p with
  | .ok c => print c
  | .error _ => p.print { typedImports := typed }

/-- The code model a fact's link mode stands for. -/
def modeModel : String → CodeModel
  | "pie" => .pie
  | "shared" => .pic
  | _ => .nonPic

end A64LinkOracle

open A64LinkOracle

def main (args : List String) : IO UInt32 := do
  let [dir] := args | IO.eprintln "usage: a64-link-oracle DIR"; return 2
  IO.FS.createDirAll dir
  let out (name text : String) : IO Unit := IO.FS.writeFile (System.FilePath.mk dir / name) text
  let mut bad := false
  -- The samples, under each code model.
  for cm in [CodeModel.nonPic, .pie, .pic] do
    let p := sample cm
    match check (tgt cm) p with
    | .ok c => out s!"{cmName cm}.s" (print c)
    | .error es =>
      IO.eprintln s!"FAIL {cmName cm}: check refuses the sample: {es.toList.take 5 |>.map toString}"
      bad := true
      out s!"{cmName cm}.s" p.print
    out s!"{cmName cm}-harness.c" (harness cm)
    out s!"{cmName cm}-strong-harness.c" (harness cm (strong := true))
    if cm != .pic then out s!"{cmName cm}-dso-harness.c" (harness cm true)
  out "provider.c" provider
  out "extra.c" extra
  out "strong.c" strong
  -- The negatives: refused by `check`, with the expected error at every reference.
  let mut negs := ""
  for cm in [CodeModel.pie, .pic] do
    for (name, err, pos, p, diag) in negatives cm do
      let es := errs (tgt cm) p
      unless refusedAt es err pos do
        IO.eprintln s!"FAIL neg-{cmName cm}-{name}: check does not report {repr err} at exactly {pos}: {es.take 3}"
        bad := true
      out s!"neg-{cmName cm}-{name}.s" p.print
      negs := negs ++ s!"{cmName cm}-{name}\t{cmName cm}\t{diag}\n"
  out "negatives.txt" negs
  -- The `ld` facts of step 16.0.
  let mut fs := ""
  for (name, mode, what, err, pos, p, cmain) in facts do
    let t := tgt (modeModel mode)
    let es := errs t p
    let ok := if err.isEmpty then accepted t p && pos.isEmpty else refusedAt es err pos
    unless ok do
      IO.eprintln s!"FAIL fact-{name}: check does not {if err.isEmpty then "accept it" else s!"report {repr err} at exactly {pos}"}: {es.take 3}"
      bad := true
    out s!"fact-{name}.s" (source t p)
    unless cmain.isEmpty do out s!"fact-{name}.c" cmain
    fs := fs ++ s!"{name}\t{mode}\t{what}\n"
  out "facts.txt" fs
  -- Copy relocations: accepted under `nonPic` with `assumeCopyRelocs` only.
  let cp := copySample
  let cpT := tgt .nonPic (copy := true)
  match check cpT cp with
  | .ok c => out "copy.s" (print c)
  | .error es =>
    IO.eprintln s!"FAIL copy: check refuses the sample: {es.toList.take 5 |>.map toString}"
    bad := true
    out "copy.s" cp.print
  for t in [tgt .nonPic, tgt .nonPic (plt := true), tgt .pie (copy := true), tgt .pic (copy := true)] do
    let es := errs t cp
    unless !es.isEmpty && copyNames.all (fun n => es.any (has · s!"\"{n}\"")) do
      IO.eprintln s!"FAIL copy/{cmName t.codeModel}: check does not refuse the direct references to every name without the opt-in in effect: {es.take 3}"
      bad := true
  out "copy-harness.c" copyHarness
  out "libcopy.c" copyLib
  let caseManifest (pre : String) (cases : List Case) (flag none : Target) (wrong : List Target)
      (free : String) (typed : Bool) : IO (String × Bool) := do
    let mut m := ""
    let mut b := false
    for (name, q, ok, outcome, diag) in cases do
      unless (outcome == "fail") == (diag != "") && wordSpec q != "?" &&
          (wordSpec q != "-") == wordCase name do
        IO.eprintln s!"FAIL {pre}-{name}: a failure needs its ld diagnostic, and only a failure; a word case needs its word at lx_w8 (sym+A or sym+A - .), and only a word case"
        b := true
      -- What relies on the opt-in is refused under every target without it in effect, and only
      -- at its references: at every one of them (except that a forced word may be fine on its
      -- own, but not its forcing adrp). Under `pie` and `pic` a word case may be accepted (a
      -- dynamic relocation in writable data).
      if ok && outcome != free then
        let refs := refPositions q
        let must := if name.endsWith "-forced" then refs.take 1 else refs
        for t in wrong do
          let ps := (errs t q).map fun e => (e.splitOn ": ").headD ""
          let strict := t.codeModel == .nonPic || !wordCase name
          unless ps.all refs.contains && (!strict || (!ps.isEmpty && must.all ps.contains)) do
            IO.eprintln s!"FAIL {pre}-{name}/{cmName t.codeModel}: check does not refuse it at its references {must} without the opt-in: {(errs t q).take 3}"
            b := true
      let withFlag := accepted flag q
      let without := accepted none q
      -- Without the flag, only what relies on neither a copy nor a canonical entry.
      unless withFlag == ok && without == (ok && outcome == free) do
        IO.eprintln s!"FAIL {pre}-{name}: check {if withFlag then "accepts" else "refuses"} it with the flag and {if without then "accepts" else "refuses"} it without: {(errs flag q).take 3}"
        b := true
      out s!"{pre}-{name}.s" (source flag q typed)
      m := m ++ s!"{name}\t{outcome}\t{wordSpec q}\t{diag}\n"
    return (m, b)
  let (cm, b1) ← caseManifest "cc" copyCases cpT (tgt .nonPic)
    [tgt .nonPic, tgt .nonPic (plt := true), tgt .pie (copy := true), tgt .pic (copy := true)] "nocopy" false
  out "copy-cases.txt" cm
  -- Canonical PLT entries: accepted under `nonPic` with `assumeCanonicalPlt` only.
  let pl := pltSample
  let plT := tgt .nonPic (plt := true)
  match check plT pl with
  | .ok c => out "plt.s" (print c)
  | .error es =>
    IO.eprintln s!"FAIL plt: check refuses the sample: {es.toList.take 5 |>.map toString}"
    bad := true
    out "plt.s" (pl.print { typedImports := true })
  for t in [tgt .nonPic, tgt .nonPic (copy := true), tgt .pie (plt := true), tgt .pic (plt := true)] do
    let es := errs t pl
    unless !es.isEmpty && pltNames.all (fun n => es.any (has · s!"\"{n}\"")) do
      IO.eprintln s!"FAIL plt/{cmName t.codeModel}: check does not refuse the direct references to every name without the opt-in in effect: {es.take 3}"
      bad := true
  out "plt-harness.c" pltHarness
  out "libplt.c" pltLib
  let (pm, b2) ← caseManifest "pc" pltCases plT (tgt .nonPic)
    [tgt .nonPic, tgt .nonPic (copy := true), tgt .pie (plt := true), tgt .pic (plt := true)] "plain" true
  out "plt-cases.txt" pm
  bad := bad || b1 || b2
  -- Veneers, and the far cases: accepted.
  for cm in [CodeModel.nonPic, .pie] do
    unless accepted (tgt cm) veneerSample do
      IO.eprintln s!"FAIL veneer/{cmName cm}: check refuses it: {(errs (tgt cm) veneerSample).take 3}"
      bad := true
  out "veneer.s" (source (tgt .nonPic) veneerSample)
  out "veneer-harness.c" veneerHarness
  let mut far := ""
  for (name, q, sec, addr, want) in farCases do
    unless accepted (tgt .nonPic) q do
      IO.eprintln s!"FAIL far-{name}: check refuses it: {(errs (tgt .nonPic) q).take 3}"
      bad := true
    out s!"far-{name}.s" (source (tgt .nonPic) q)
    far := far ++ s!"{name}\t{sec}\t{hex addr}\t{want}\n"
  out "far-cases.txt" far
  return if bad then 1 else 0
