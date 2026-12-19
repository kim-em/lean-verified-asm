/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Cli
public import VerifiedAsm.Json.Program

/-!
# The command-line driver

`run backends reserved args` is `lean-verified-asm` (`Main.lean` passes the x86-64 and AArch64
backends, `X86Asm.backend` and `AArch64Asm.backend`, and reserves no target):

```
lean-verified-asm input.json -o out.s --target=TARGET [--pic|--pie] [--features=...]
            [--stack-protector] [--assume-copy-relocs] [--assume-canonical-plt] [--peephole]
            [--emit=asm|obj] [--decls-at-use] [TARGET OPTIONS]
lean-verified-asm inline-asm --target=TARGET [SUBCOMMAND OPTIONS] TEMPLATE
```

It parses the command line (`VerifiedAsm.Cli.parse`), reads the input, parses it as JSON and
reads its format, version and target (`JsonFmt.header`), checks that the program's target is
`--target`'s, and hands the JSON value to the target's `Backend`, which decodes, checks and
writes the program (for x86-64, `X86Asm.backend`: `X86Asm.check`, `X86Asm.peephole` under
`--peephole`, `X86Asm.print` or `X86Asm.encodeObject`; for AArch64, `AArch64Asm.backend`:
`AArch64Asm.check` and `AArch64Asm.print`). The driver writes what the backend
returns, and then prints the backend's notes (`Accepted.notes`: informational messages on a
program it accepts, such as AArch64's local-exec note, `AArch64Asm.notes`) on stderr, each line
after the program name; they do not change the exit code. `inline-asm`, as the first word unless
`-o` follows (then it is a JSON input file of that name), runs the target's subcommand
(`Backend.inline?`) on the other arguments, after taking `--target=` out of them.

Exit codes (`ExitCode`):

* 0: success; the output file is written (and the backend's notes, if any, printed on stderr);
* 1: bad command line (including a missing `--target=`, an unknown target, and a target's own
  option, such as `--cet`, with another target), or the input cannot be read;
* 2: not yet supported: a reserved target (given in `--target=`, or as a program's
  `"target"`), an option or form the target's backend does not support yet
  (`Refusal.unsupported`), or `inline-asm` for a target without the subcommand;
* 3: the input is not UTF-8, not valid JSON, or not a valid program: the wrong format, an
  unsupported version, a missing or unknown `"target"`, a `"target"` other than `--target`'s,
  or anything the target's decoder refuses;
* 4: the program is rejected by the target's checker; every error is printed; also when the
  object writer fails on a checked program (not expected);
* 5: the output cannot be written (including a failed flush, e.g. to `/dev/full`).

The checks of a program's target come in this order: a reserved target (exit 2), a target the
tool does not have (exit 3), and a target other than `--target`'s (exit 3): an x86-64 program
with `--target=aarch64`, for instance. (The tests also run the driver with a toy backend, and
with `aarch64` reserved.)

The output file is opened only once the backend has returned the output: on exit codes 1–4 it
is not touched. It is then written like any ordinary writer does (following symbolic links,
truncating, keeping an existing file's permissions), flushed explicitly, and every write and the
flush are checked (`writeOutput`): any failure, e.g. `/dev/full` or a full disk, is exit 5.
**On exit 5 the output file may be truncated or partly written and must not be used.** Under a
file-size limit (`ulimit -f`) the write fails with exit 5 when `SIGXFSZ` is ignored; under the
default disposition the kernel terminates the process with `SIGXFSZ` instead, as for any Unix
program.
-/

@[expose] public section

open Lean

namespace VerifiedAsm.Driver

/-- The program name, at the start of every message. -/
def progName : String := "lean-verified-asm"

/-- The exit codes of `lean-verified-asm` (see the module documentation). -/
inductive ExitCode where
  | ok | usage | unsupported | badInput | rejected | writeFailed
  deriving DecidableEq, Repr, Inhabited

def ExitCode.toUInt32 : ExitCode → UInt32
  | .ok => 0 | .usage => 1 | .unsupported => 2 | .badInput => 3 | .rejected => 4
  | .writeFailed => 5

/-- What a backend writes: assembly source or an object file. -/
inductive Output where
  | text (s : String)
  | bytes (b : ByteArray)

/-- Why a backend writes nothing: the exit code (`unsupported`, `badInput` or `rejected`) and
the messages, each printed on its own line after the program name. -/
structure Refusal where
  code : ExitCode
  messages : List String

/-- What a backend returns for a program it accepts: the function that writes it (see
`Backend.run`), and its notes, informational lines the driver prints on stderr after the
program name once the output is written, with exit code 0 (for AArch64, the local-exec note,
`AArch64Asm.notes`). -/
structure Accepted where
  write : (compDir : String) → Except Refusal Output
  notes : List String := []

/-- A backend's refusal of something it does not support yet (an option, such as `--emit=obj`,
or a form of program), exit 2: the message `not yet supported: {what}`. -/
def Refusal.unsupported (what : String) : Refusal :=
  { code := .unsupported, messages := [s!"not yet supported: {what}"] }

/-- A target the tool has: what the option parser knows of it (`Cli.TargetSpec`), and how it
turns a program's JSON into the output. -/
structure Backend extends Cli.TargetSpec where
  /-- Decode and check the program whose JSON value is given (its format, version and target
  already checked by the driver), under the options, and return the function that writes it,
  given the working directory (the compilation directory of an object's line information), with
  the notes on the program (`Accepted`). The driver looks the directory up only for
  `--emit=obj`, and only once the program has passed (`""` for assembly source), so that a
  missing working directory never hides an invalid or rejected program, and source output never
  depends on it. Messages and notes name `Options.input`. -/
  run : Cli.Options → Json → Except Refusal Accepted
  /-- The `inline-asm` subcommand, if the target has one: given the usage text (to print with a
  command-line error) and its arguments without `--target=`. -/
  inline? : Option (String → List String → IO ExitCode) := none
  /-- The options of the `inline-asm` subcommand that take the next argument as their operand
  (`--clobbers`, `--output`), so that `--target=` is taken out only at option boundaries
  (`Cli.takeTarget`). -/
  inlineOperandOptions : List String := []
  /-- The common options and subcommands the backend does not support yet (`--emit=obj`,
  `inline-asm`), for the usage text. The backend refuses such an option itself
  (`Refusal.unsupported`); `runInline` refuses `inline-asm` when `inline?` is `none`. -/
  notYetSupported : List String := []

/-- The usage text: the common synopsis, then each target's options and features. -/
def usage (backends : List Backend) (reserved : List String) : String :=
  "usage: lean-verified-asm input.json -o out.s --target=TARGET [--pic|--pie]\n" ++
  "                   [--features=f1,f2,...] [--stack-protector] [--assume-copy-relocs]\n" ++
  "                   [--assume-canonical-plt] [--peephole] [--emit=asm|obj] [--decls-at-use]\n" ++
  "                   [TARGET OPTIONS]\n" ++
  "       lean-verified-asm inline-asm --target=TARGET [--clobbers c1,c2,...] [--output REG]...\n" ++
  "                   [--implicit-cc] [--features=f1,...] TEMPLATE\n" ++
  "targets:" ++ String.join (backends.map fun b =>
    let opts := if b.options.isEmpty then "" else s!"; options: {" ".intercalate b.options}"
    let ia := if b.inline?.isSome then "; inline-asm" else ""
    let ny := if b.notYetSupported.isEmpty then ""
      else s!"\n    not yet supported: {", ".intercalate b.notYetSupported}"
    s!"\n  --target={b.name}{opts}{ia}\n    features: {b.featureHelp}{ny}") ++
  String.join (reserved.map fun r => s!"\n  --target={r}: not yet supported")

/-- Write `text` to `path` and flush it (see the module documentation); any failure is an
exception. -/
def writeOutput (path : System.FilePath) (text : String) : IO Unit := do
  let h ← IO.FS.Handle.mk path .write
  h.putStr text
  h.flush

/-- Write `bytes` to `path` and flush it, like `writeOutput`. -/
def writeBinOutput (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let h ← IO.FS.Handle.mk path .write
  h.write bytes
  h.flush

/-- `lean-verified-asm inline-asm …`: the target's subcommand. -/
def runInline (backends : List Backend) (reserved : List String) (args : List String) :
    IO ExitCode := do
  let fail (e : String) : IO ExitCode := do
    IO.eprintln s!"{progName}: inline-asm: {e}\n{usage backends reserved}"
    return .usage
  match Cli.takeTarget (backends.flatMap (·.inlineOperandOptions)).eraseDups args with
  | .error e => fail e
  | .ok (none, _) =>
    fail s!"no target: give --target=TARGET (targets: {Cli.targetList (backends.map (·.toTargetSpec)) reserved})"
  | .ok (some t, rest) =>
    match backends.find? (·.name == t) with
    | some b =>
      match b.inline? with
      | some f => f (usage backends reserved) rest
      | none =>
        IO.eprintln s!"{progName}: not yet supported: inline-asm for --target={t}"
        return .unsupported
    | none =>
      if reserved.contains t then
        IO.eprintln s!"{progName}: not yet supported: --target={t}"
        return .unsupported
      else fail s!"unknown target '{t}' (targets: {Cli.targetList (backends.map (·.toTargetSpec)) reserved})"

/-- The checks of a program's `"target"` `t` against the backends, the reserved targets and
`--target=` (`cli`), in the order of the module documentation: `none` when it is `cli`'s, or the
exit code and message. -/
def targetError (backends : List Backend) (reserved : List String) (cli t : String) :
    Option (ExitCode × String) :=
  if reserved.contains t then
    some (.unsupported, s!"not yet supported: the program's target {JsonFmt.quoteUser t}")
  else if !backends.any (·.name == t) then
    some (.badInput, s!"target: unknown target {JsonFmt.quoteUser t} (targets: \
      {Cli.targetList (backends.map (·.toTargetSpec)) reserved})")
  else if t != cli then
    some (.badInput, s!"target: the program is for {JsonFmt.quoteUser t}, not --target={cli}")
  else none

/-- `lean-verified-asm` over the backends `backends`, with the targets `reserved` reserved (see
the module documentation). -/
def run (backends : List Backend) (reserved : List String) (args : List String) :
    IO ExitCode := do
  -- `inline-asm` as the first word, unless `-o` follows: then it is a JSON input file of that
  -- name (`lean-verified-asm inline-asm -o out.s --target=…`), as before the subcommand existed.
  if args.head? == some "inline-asm" && !args.contains "-o" then
    return ← runInline backends reserved args.tail
  if args == ["--help"] || args == ["-h"] then
    IO.println (usage backends reserved)
    return .ok
  match Cli.parse (backends.map (·.toTargetSpec)) reserved args with
  | .error e =>
    IO.eprintln s!"{progName}: {e}\n{usage backends reserved}"
    return .usage
  | .ok (.reserved t) =>
    IO.eprintln s!"{progName}: not yet supported: --target={t}"
    return .unsupported
  | .ok (.run opts) =>
    let some b := backends.find? (·.name == opts.target)
      | IO.eprintln s!"{progName}: unknown target '{opts.target}'"; return .usage
    let bytes ← try
        if (← System.FilePath.metadata opts.input).type != .file then
          throw (IO.userError "not a regular file")
        some <$> IO.FS.readBinFile opts.input
      catch _ => pure none
    let some bytes := bytes
      | IO.eprintln s!"{progName}: '{opts.input}' is not a readable file"; return .usage
    let some text := String.fromUTF8? bytes
      | IO.eprintln s!"{progName}: {opts.input}: invalid JSON: the input is not UTF-8"
        return .badInput
    let j ← match Json.parse text with
      | .ok j => pure j
      | .error e =>
        IO.eprintln s!"{progName}: {opts.input}: invalid JSON: {e}"
        return .badInput
    match JsonFmt.header j with
    | .error e =>
      IO.eprintln s!"{progName}: {opts.input}: {e}"
      return .badInput
    | .ok t =>
      if let some (code, msg) := targetError backends reserved opts.target t then
        IO.eprintln s!"{progName}: {opts.input}: {msg}"
        return code
      let fail (r : Refusal) : IO ExitCode := do
        for m in r.messages do IO.eprintln s!"{progName}: {m}"
        return r.code
      match b.run opts j with
      | .error r => fail r
      | .ok acc =>
      -- The working directory is the compilation directory of an object's line information;
      -- it is looked up only for an object, after the checks (see `Backend.run`).
      let compDir ← if opts.emit == .obj then (·.toString) <$> IO.currentDir else pure ""
      match acc.write compDir with
      | .error r =>
        for m in r.messages do IO.eprintln s!"{progName}: {m}"
        return r.code
      | .ok out =>
        try
          match out with
          | .bytes b => writeBinOutput opts.output b
          | .text s => writeOutput opts.output s
        catch e =>
          IO.eprintln s!"{progName}: cannot write '{opts.output}': {e}"
          return .writeFailed
        -- The notes are informational: a failure to print them (stderr closed or full) does
        -- not change the exit code of a written output.
        for n in acc.notes do
          try IO.eprintln s!"{progName}: {n}" catch _ => pure ()
        return .ok

/-- `run`, as a process's exit code. -/
def main (backends : List Backend) (reserved : List String) (args : List String) : IO UInt32 := do
  return (← run backends reserved args).toUInt32

end VerifiedAsm.Driver
