/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Driver
public import AArch64Asm.Interface
public import AArch64Asm.Json.Program

/-!
# The AArch64 backend of `lean-verified-asm`

```
lean-verified-asm input.json -o out.s --target=aarch64 [--pic|--pie] [--features=pauth]
            [--decls-at-use] [--assume-copy-relocs] [--assume-canonical-plt]
```

`AArch64Asm.backend` is `--target=aarch64` for the core driver (`VerifiedAsm.Driver`): it decodes
the program (`VerifiedAsm.Program.decodeJson` at `aarch64`, the codec of
`AArch64Asm.Json.Program`), checks it for the target the options describe (`AArch64Asm.check`,
with `Cli.target`: the code model, the features and the opt-ins `--assume-copy-relocs` and
`--assume-canonical-plt`, which let direct references under the non-PIC code model rely on copy
relocations and canonical PLT entries), and writes GNU `as` source
(`AArch64Asm.print`, with each symbol's declarations where it is first mentioned under
`--decls-at-use`). The features are `pauth`, `lse` and `rcpc` (`Feature.parse?`,
`--features=lse,rcpc`); AArch64 has no options of its own yet (`--bti` and `--pac-ret` come
in milestone 21).

Not yet supported, each refused with exit code 2 and the message
`not yet supported: OPTION for --target=aarch64` (every one given is reported, `--emit=obj`
even when a later `--emit=asm` overrides it, and `emit := .obj` from the Lean API even without
`emitObjGiven`), before the program is decoded. Usage errors (exit 1) come first, since the
shared parser reports them before the backend runs: in particular `--decls-at-use` with
`--emit=obj` as the last `--emit=` exits 1 ("--decls-at-use is a printing option; it does not
apply to --emit=obj"), not 2. The options:

* `--emit=obj` (the direct object writer, milestone 22);
* `--peephole` (milestone 22);
* `--stack-protector` (milestone 21).

`inline-asm --target=aarch64` is not yet supported either (exit 2): the backend has no
`inline-asm` subcommand (`VerifiedAsm.Driver.runInline`).

Exit codes are the driver's: 3 when the program does not decode, 4 when `check` rejects it
(every error is printed, then the count). A program `check` accepts may have notes
(`AArch64Asm.notes`: the local-exec note, which lists the unit's local-exec TLS references,
since their range depends on the whole link), which the driver prints on stderr after writing
the output; the exit code is still 0.
-/

@[expose] public section

open VerifiedAsm VerifiedAsm.Driver

namespace AArch64Asm

/-- What the core's option parser knows of AArch64 (`VerifiedAsm.Cli.TargetSpec`). -/
def Cli.targetSpec : VerifiedAsm.Cli.TargetSpec where
  name := JsonFmt.target
  feature s := (Feature.parse? s).map Feature.name
  featureHelp := "pauth, lse, rcpc"

/-- The target the options describe: the code model, the features and the opt-ins. -/
def Cli.target (o : VerifiedAsm.Cli.Options) : Target :=
  { codeModel := o.codeModel, features := o.features.filterMap Feature.parse?,
    assumeCopyRelocs := o.assumeCopyRelocs, assumeCanonicalPlt := o.assumeCanonicalPlt }

/-- The common options AArch64 does not support yet (see the module documentation). -/
def Cli.notYetSupported : List String :=
  ["--emit=obj", "--peephole", "--stack-protector"]

/-- Whether the options give the common option `opt` (one of `Cli.notYetSupported`). -/
def Cli.gives (o : VerifiedAsm.Cli.Options) : String → Bool
  -- given on the command line, even if a later `--emit=asm` overrides it, or asked for through
  -- the Lean API (`emit := .obj` without `emitObjGiven`)
  | "--emit=obj" => o.emitObjGiven || o.emit == .obj
  | "--peephole" => o.peephole
  | "--stack-protector" => o.stackProtector
  | _ => false

/-- The options given that AArch64 does not support yet, in the order of `Cli.notYetSupported`. -/
def Cli.unsupported (o : VerifiedAsm.Cli.Options) : List String :=
  Cli.notYetSupported.filter (Cli.gives o)

/-- Refuse the unsupported options, decode and check a program, and return its writer (see the
module documentation and `VerifiedAsm.Driver.Backend.run`). -/
def runProgram (o : VerifiedAsm.Cli.Options) (j : Lean.Json) : Except Refusal Accepted := do
  let un := Cli.unsupported o
  unless un.isEmpty do
    throw { code := .unsupported,
            messages := un.map (s!"not yet supported: {·} for --target={JsonFmt.target}") }
  let p ← match VerifiedAsm.Program.decodeJson aarch64 j with
    | .ok p => pure p
    | .error e =>
      throw { code := .badInput, messages := [Encode.escapeControl s!"{o.input}: {e}"] }
  let c ← match check (Cli.target o) p with
    | .ok c => pure c
    | .error errs =>
      throw { code := .rejected,
              messages := errs.toList.map (s!"{Encode.escapeControl o.input}: {·}") ++
                [s!"{errs.size} error(s); no output written"] }
  return { write := fun _ => .ok (.text (print c { declsAtUse := o.declsAtUse })),
           notes := (AArch64Asm.notes p).map (s!"{Encode.escapeControl o.input}: {·}") }

/-- `--target=aarch64` for the core driver. -/
def backend : Backend :=
  { Cli.targetSpec with run := runProgram, notYetSupported := Cli.notYetSupported ++ ["inline-asm"] }

end AArch64Asm
