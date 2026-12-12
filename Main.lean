/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm

open LeanX86Asm LeanX86Asm.Cli

/-!
# `lean-x86asm`

```
lean-x86asm input.json -o out.s [--pic|--pie] [--features=...] [--cet]
            [--stack-protector] [--peephole] [--emit=asm|obj]
```

Reads a program in the JSON format (`docs/ASM.md`, "JSON"), checks it for the target the
options describe (`LeanX86Asm.check`), and writes GNU `as` source (`LeanX86Asm.print`).

Exit codes (`ExitCode`):

* 0: success; the output file is written;
* 1: bad command line, or the input cannot be read;
* 2: an option that is not supported yet (`--peephole`, `--emit=obj`, `--stack-protector`);
* 3: the input is not UTF-8, not valid JSON, or not a valid program (including an unknown
  format version);
* 4: the program is rejected by the checker; every error is printed;
* 5: the output cannot be written (including a failed flush, e.g. to `/dev/full`).

Nothing is written to the output file unless the exit code is 0. An output that is a regular
file (or does not exist yet) is replaced atomically: the text goes to a new temporary file in the
same directory, which is flushed and then renamed over the output, so a failed write leaves the
old file as it was (`writeOutput`). Other outputs (`/dev/stdout`, a pipe) are written directly
and flushed.
-/

/-- The exit codes of `lean-x86asm`. -/
inductive ExitCode where
  | ok | usage | unsupported | badInput | rejected | writeFailed

def ExitCode.toUInt32 : ExitCode → UInt32
  | .ok => 0 | .usage => 1 | .unsupported => 2 | .badInput => 3 | .rejected => 4
  | .writeFailed => 5

/-- The options that are parsed but not supported yet, with why. -/
def unsupportedOptions (o : Options) : List String :=
  (if o.peephole then ["--peephole: the peephole pass is milestone 9"] else []) ++
  (if o.emit == .obj then ["--emit=obj: direct ELF output is milestone 12"] else []) ++
  (if o.stackProtector then ["--stack-protector: the stack protector is milestone 11"] else [])

/-- The target the options describe. -/
def LeanX86Asm.Cli.Options.target (o : Options) : Target :=
  { codeModel := o.codeModel, features := o.features, cet := o.cet,
    stackProtector := o.stackProtector }

/-- Write `text` to `path` (see the module documentation); any failure is an exception. -/
def writeOutput (path : System.FilePath) (text : String) : IO Unit := do
  let regular ← try pure ((← path.metadata).type == .file)
    catch _ => pure !(← path.pathExists)  -- an output that does not exist yet
  if !regular then
    let h ← IO.FS.Handle.mk path .write
    h.putStr text
    h.flush
    return
  let dest ← if ← path.pathExists then IO.FS.realPath path else pure path
  let dir := dest.parent.getD "."
  let tmp := dir / s!".{dest.fileName.getD "out"}.{← IO.Process.getPID}.tmp"
  try
    do
      let h ← IO.FS.Handle.mk tmp .writeNew
      h.putStr text
      h.flush
    IO.FS.rename tmp dest
  catch e =>
    try IO.FS.removeFile tmp catch _ => pure ()
    throw e

def run (args : List String) : IO ExitCode := do
  if args == ["--help"] || args == ["-h"] then
    IO.println usage
    return .ok
  match parse args with
  | .error e =>
    IO.eprintln s!"lean-x86asm: {e}\n{usage}"
    return .usage
  | .ok opts =>
    let unsupported := unsupportedOptions opts
    unless unsupported.isEmpty do
      for u in unsupported do IO.eprintln s!"lean-x86asm: not yet supported: {u}"
      return .unsupported
    let bytes ← try
        if (← System.FilePath.metadata opts.input).type != .file then
          throw (IO.userError "not a regular file")
        some <$> IO.FS.readBinFile opts.input
      catch _ => pure none
    let some bytes := bytes
      | IO.eprintln s!"lean-x86asm: '{opts.input}' is not a readable file"; return .usage
    let some text := String.fromUTF8? bytes
      | IO.eprintln s!"lean-x86asm: {opts.input}: invalid JSON: the input is not UTF-8"
        return .badInput
    match Program.fromJsonString text with
    | .error e =>
      IO.eprintln s!"lean-x86asm: {opts.input}: {e}"
      return .badInput
    | .ok p =>
      match check opts.target p with
      | .error errs =>
        for e in errs do IO.eprintln s!"lean-x86asm: {opts.input}: {e}"
        IO.eprintln s!"lean-x86asm: {errs.size} error(s); no output written"
        return .rejected
      | .ok c =>
        try
          writeOutput opts.output (print c)
          return .ok
        catch e =>
          IO.eprintln s!"lean-x86asm: cannot write '{opts.output}': {e}"
          return .writeFailed

def main (args : List String) : IO UInt32 := do
  return (← run args).toUInt32
