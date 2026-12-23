/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Driver
public import X86Asm.Cli
public import X86Asm.Interface
public import X86Asm.InlineAsm
public import Lean.Data.Json.FromToJson.Basic

/-!
# The x86-64 backend of `lean-verified-asm`

`X86Asm.backend` is `--target=x86_64` for the core driver (`VerifiedAsm.Driver`): it decodes
the program (`Program.fromJson`), checks it for the target the options describe
(`X86Asm.check`, with `Cli.Options.target`), runs the peephole pass under `--peephole`
(`X86Asm.peephole`; `docs/ASM-x86_64.md`, "The peephole pass"), and writes GNU `as` source
(`X86Asm.print`, with each symbol's declarations where it is first mentioned under
`--decls-at-use`), or with `--emit=obj` an ELF relocatable object (`X86Asm.encodeObject`,
recording the working directory as the compilation directory of the line information, as `as`
does).

`--cet` is x86-64's own option. `--assume-copy-relocs` (`Target.assumeCopyRelocs`, non-PIC only)
accepts GCC-style direct references to extern data that rely on copy relocations, under a
whole-link contract the user guarantees (`docs/ASM-x86_64.md`, "Copy relocations").
`--assume-canonical-plt` (`Target.assumeCanonicalPlt`, non-PIC only) likewise accepts GCC-style
direct references to the addresses of extern functions that rely on canonical PLT entries
(`docs/ASM-x86_64.md`, "Canonical PLT entries").

`inline-asm` (`runInline`) parses an inline-asm template after operand substitution
(`X86Asm.InlineAsm.parseTemplate`, docs/ASM-x86_64.md, "Inline assembly") and checks its writes
against the clobbers and the register outputs (`checkClobbers`, when `--clobbers`, `--output` or
`--implicit-cc` is given, even as `--clobbers ''`; `--implicit-cc` counts the flags as clobbered,
as GCC does on x86), and prints one JSON object on standard output: `{"ok": true, "items":
[...], "printed": [...]}` (the items as in the JSON program format, and their printing,
`InlineAsm.itemText?`), or
`{"ok": false, "kind": ..., "message": ..., "line": ..., "column": ..., "statement": ...}` (a
refusal, with exit code 4; `line` and `column` from 1, absent for a clobber name), or for the
clobber check `{"ok": false, "kind": "clobbers", "message": ..., "issues": [{"index": ...,
"issue": ...}, ...]}` (exit code 4).

Under `--cet` the property note declares IBT, and SHSTK when the shadow-stack check passes on the
checked program (after `--peephole`, the optimised one). An omitted SHSTK bit does not refuse the
program: the output is written with exit 0, and the check's reasons follow on stderr as notes
(`CheckedProgram.markNotes`, in the format AArch64's omitted BTI and PAC bits use,
`VerifiedAsm.reasonLines`): `note: --cet: the SHSTK bit of the property note is not set; N
reason(s):`, then each issue's position and reason. The mask and the reasons come from one run
of the check (`CheckedProgram.marked`).

Exit codes are the driver's: 3 when the program does not decode, 4 when `check` rejects it
(every error is printed, then the count; under `--stack-protector` this includes every `ret`
without a canary check) or the object writer fails on a checked program (not expected).
-/

@[expose] public section

open VerifiedAsm VerifiedAsm.Driver X86Asm.Cli

namespace X86Asm

/-- The target the options describe. -/
def Cli.Options.target (o : Cli.Options) : Target :=
  { codeModel := o.codeModel, features := o.features, cet := o.cet,
    stackProtector := o.stackProtector, assumeCopyRelocs := o.assumeCopyRelocs,
    assumeCanonicalPlt := o.assumeCanonicalPlt }

/-- Decode and check a program, and return its writer, given the compilation directory (see the
module documentation and `VerifiedAsm.Driver.Backend.run`). -/
def runProgram (opts : Cli.Options) (j : Lean.Json) : Except Refusal Accepted := do
  let p ← match Program.fromJson j with
    | .ok p => pure p
    | .error e => throw { code := .badInput, messages := [s!"{opts.input}: {e}"] }
  let c ← match check opts.target p with
    | .ok c => pure c
    | .error errs =>
      throw { code := .rejected,
              messages := errs.toList.map (s!"{opts.input}: {·}") ++
                [s!"{errs.size} error(s); no output written"] }
  let c := if opts.peephole then peephole c else c
  let m := c.marked
  return { notes := m.notes.map (s!"{opts.input}: {·}"),
           write := fun compDir => match opts.emit with
    | .asm => .ok (.text (m.print { declsAtUse := opts.declsAtUse }))
    | .obj =>
      match m.encodeObject (some compDir) with
      | .ok b => .ok (.bytes b)
      | .error e => .error { code := .rejected, messages := [s!"{opts.input}: {e}"] } }

/-- `lean-verified-asm inline-asm --target=x86_64 …` (see the module documentation), given the
usage text and the arguments without `--target=`. -/
def runInline (usage : String) (args : List String) : IO ExitCode := do
  match parseInline args with
  | .error e =>
    IO.eprintln s!"lean-verified-asm: {e}\n{usage}"
    return .usage
  | .ok o =>
    let mut outputs : List InlineAsm.Output := []
    for r in o.outputs do
      match InlineAsm.Clobber.ofName? r with
      | some (.gpr g) => outputs := outputs ++ [.gpr g]
      | some (.vec k) => outputs := outputs ++ [.vec k]
      | _ =>
        IO.eprintln s!"lean-verified-asm: inline-asm: --output '{r}' is not a general-purpose or vector register"
        return .usage
    let obj (fs : List (String × Lean.Json)) : Lean.Json := Lean.Json.mkObj fs
    match InlineAsm.parseTemplate o.template o.clobbers o.features with
    | .error e =>
      let pos := match e.pos with
        | some p => [("line", Lean.toJson p.line), ("column", Lean.toJson p.column)]
        | none => []
      IO.println (obj ([("ok", Lean.toJson false), ("kind", Lean.toJson e.refusal.kind),
        ("message", Lean.toJson (toString e))] ++ pos ++
        [("statement", Lean.toJson e.statement)])).compress
      return .rejected
    | .ok items =>
      match (if o.check then InlineAsm.checkClobbers items outputs o.clobbers o.implicitCc
          else .ok ()) with
      | .error err =>
        let issues := match err with
          | .issues es => es.toList.map fun (e : InlineAsm.ClobberError) =>
              obj [("index", Lean.toJson e.index), ("issue", Lean.toJson e.issue.describe)]
          | .unknownClobber _ => []
        IO.println (obj [("ok", Lean.toJson false), ("kind", Lean.toJson "clobbers"),
          ("message", Lean.toJson (toString err)),
          ("issues", Lean.Json.arr issues.toArray)]).compress
        return .rejected
      | .ok () =>
        let printed := items.toList.filterMap fun it => (InlineAsm.itemText? it).map .str
        IO.println (obj [("ok", Lean.toJson true), ("items", Lean.Json.arr (items.map JsonFmt.encItem)),
          ("printed", Lean.Json.arr printed.toArray)]).compress
        return .ok

/-- `--target=x86_64` for the core driver. -/
def backend : Backend :=
  { Cli.targetSpec with
    run := fun o j => runProgram (.ofCore o) j
    inline? := some runInline
    inlineOperandOptions := ["--clobbers", "--output"] }

end X86Asm
