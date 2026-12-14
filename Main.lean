/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm

open X86Asm VerifiedAsm X86Asm.Cli

/-!
# `lean-verified-asm`

```
lean-verified-asm input.json -o out.s [--pic|--pie] [--features=...] [--cet]
            [--stack-protector] [--assume-copy-relocs] [--peephole] [--emit=asm|obj]
            [--decls-at-use]
lean-verified-asm inline-asm [--clobbers cc,memory,...] [--output REG]... [--features=...]
            TEMPLATE
```

Reads a program in the JSON format (`docs/ASM.md`, "JSON"), checks it for the target the
options describe (`X86Asm.check`), runs the peephole pass under `--peephole`
(`X86Asm.peephole`; `docs/ASM.md`, "The peephole pass"), and writes GNU `as` source
(`X86Asm.print`, with each symbol's declarations where it is first mentioned under
`--decls-at-use`), or with `--emit=obj` an ELF relocatable object (`X86Asm.encodeObject`,
recording the working directory as the compilation directory of the line information, as `as`
does).

`--assume-copy-relocs` (`Target.assumeCopyRelocs`, non-PIC only) accepts GCC-style direct
references to extern data that rely on copy relocations, under a whole-link contract the user
guarantees (`docs/ASM.md`, "Copy relocations").

`inline-asm` parses an inline-asm template after operand substitution
(`X86Asm.InlineAsm.parseTemplate`, docs/ASM.md, "Inline assembly") and checks its writes
against the clobbers and the register outputs (`checkClobbers`, when `--clobbers` or `--output` is
given, even as `--clobbers ''`), and prints one JSON object on standard output: `{"ok": true, "items":
[...], "printed": [...]}` (the items as in the JSON program format, and their printing), or
`{"ok": false, "kind": ..., "message": ..., "line": ..., "column": ..., "statement": ...}` (a
refusal, with exit code 4; `line` and `column` from 1, absent for a clobber name), or for the
clobber check `{"ok": false, "kind": "clobbers", "message": ..., "issues": [{"index": ...,
"issue": ...}, ...]}` (exit code 4). With `-o` among the arguments, `inline-asm` is the name of
a JSON input file instead (`lean-verified-asm inline-asm -o out.s`).

Exit codes (`ExitCode`):

* 0: success; the output file is written;
* 1: bad command line, or the input cannot be read;
* 2: an option that is not supported yet (none at present);
* 3: the input is not UTF-8, not valid JSON, or not a valid program (including an unknown
  format version);
* 4: the program is rejected by the checker; every error is printed (under `--stack-protector`
  this includes every `ret` without a canary check); also when the object writer fails on a
  checked program (not expected);
* 5: the output cannot be written (including a failed flush, e.g. to `/dev/full`).

The output file is opened only once the program has passed `check`: on exit codes 1–4 it is
not touched. It is then written like any ordinary writer does (following symbolic links,
truncating, keeping an existing file's permissions), flushed explicitly, and every write and the
flush are checked (`writeOutput`): any failure, e.g. `/dev/full` or a full disk, is exit 5.
**On exit 5 the output file may be truncated or partly written and must not be used.** Under a
file-size limit (`ulimit -f`) the write fails with exit 5 when `SIGXFSZ` is ignored; under the
default disposition the kernel terminates the process with `SIGXFSZ` instead, as for any Unix
program.
-/

/-- The exit codes of `lean-verified-asm`. -/
inductive ExitCode where
  | ok | usage | unsupported | badInput | rejected | writeFailed

def ExitCode.toUInt32 : ExitCode → UInt32
  | .ok => 0 | .usage => 1 | .unsupported => 2 | .badInput => 3 | .rejected => 4
  | .writeFailed => 5

/-- The options that are parsed but not supported yet, with why (none at present). -/
def unsupportedOptions (_ : Options) : List String :=
  []

/-- The target the options describe. -/
def X86Asm.Cli.Options.target (o : Options) : Target :=
  { codeModel := o.codeModel, features := o.features, cet := o.cet,
    stackProtector := o.stackProtector, assumeCopyRelocs := o.assumeCopyRelocs }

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

/-- `lean-verified-asm inline-asm …` (see the module documentation). -/
def runInline (args : List String) : IO ExitCode := do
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
      match (if o.check then InlineAsm.checkClobbers items outputs o.clobbers else .ok ()) with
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
        let printed := items.toList.filterMap fun
          | .kraken (.instr i) => some (Lean.Json.str (x86_64.printInstr i))
          | _ => none
        IO.println (obj [("ok", Lean.toJson true), ("items", Lean.Json.arr (items.map JsonFmt.encItem)),
          ("printed", Lean.Json.arr printed.toArray)]).compress
        return .ok

def run (args : List String) : IO ExitCode := do
  -- `inline-asm` as the first word, unless `-o` follows: then it is a JSON input file of that
  -- name (`lean-verified-asm inline-asm -o out.s`), as before the subcommand existed.
  if args.head? == some "inline-asm" && !args.contains "-o" then return ← runInline args.tail
  if args == ["--help"] || args == ["-h"] then
    IO.println usage
    return .ok
  match parse args with
  | .error e =>
    IO.eprintln s!"lean-verified-asm: {e}\n{usage}"
    return .usage
  | .ok opts =>
    let unsupported := unsupportedOptions opts
    unless unsupported.isEmpty do
      for u in unsupported do IO.eprintln s!"lean-verified-asm: not yet supported: {u}"
      return .unsupported
    let bytes ← try
        if (← System.FilePath.metadata opts.input).type != .file then
          throw (IO.userError "not a regular file")
        some <$> IO.FS.readBinFile opts.input
      catch _ => pure none
    let some bytes := bytes
      | IO.eprintln s!"lean-verified-asm: '{opts.input}' is not a readable file"; return .usage
    let some text := String.fromUTF8? bytes
      | IO.eprintln s!"lean-verified-asm: {opts.input}: invalid JSON: the input is not UTF-8"
        return .badInput
    match Program.fromJsonString text with
    | .error e =>
      IO.eprintln s!"lean-verified-asm: {opts.input}: {e}"
      return .badInput
    | .ok p =>
      match check opts.target p with
      | .error errs =>
        for e in errs do IO.eprintln s!"lean-verified-asm: {opts.input}: {e}"
        IO.eprintln s!"lean-verified-asm: {errs.size} error(s); no output written"
        return .rejected
      | .ok c =>
        let c := if opts.peephole then peephole c else c
        let obj ← match opts.emit with
          | .asm => pure none
          | .obj =>
            let cwd ← IO.currentDir
            match encodeObject c (some cwd.toString) with
            | .ok b => pure (some b)
            | .error e =>
              IO.eprintln s!"lean-verified-asm: {opts.input}: {e}"
              return .rejected
        try
          match obj with
          | some b => writeBinOutput opts.output b
          | none => writeOutput opts.output (print c { declsAtUse := opts.declsAtUse })
          return .ok
        catch e =>
          IO.eprintln s!"lean-verified-asm: cannot write '{opts.output}': {e}"
          return .writeFailed

def main (args : List String) : IO UInt32 := do
  return (← run args).toUInt32
