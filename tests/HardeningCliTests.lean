/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import A64FrameTests
import AArch64Asm.Driver
import X86Asm.Driver

/-!
# The hardening options on the command line (milestone 21, step 21.12)

What the property note says is proved, on AArch64 (`AArch64Asm.Marking`:
`CheckedProgram.bti_bit_iff`, `pac_bit_iff`, `bti_bit_spec`, `pac_bit_spec`,
`featureAnd_eq_none`, `markNotes_eq_nil`; and `CheckedProgram.stackProtected`) and on x86-64
(`X86Asm.CheckedProgram.ibt_bit_iff`, `shstk_bit_iff`, `featureAnd_eq_none`,
`markNotes_eq_nil`). These fixtures keep the claims the proofs do not reach, the
command line's:

* **each option's exit code and diagnostic on each target** (`failures`, through the driver with
  the tool's own backends, `Main.lean`'s): `--bti` and `--pac-ret` on x86-64, a usage error
  (exit 1, naming the target they belong to); on AArch64, exit 0 whether or not the check
  passes; `--stack-protector` on both, exit 4 with each unguarded return's error when the check
  fails and exit 0 when it passes;
* **the note printed exactly per the bits**: the output has the note with the mask of the checks
  that pass among those asked for, and none when that is neither (x86-64: IBT under `--cet`,
  and SHSTK when the shadow-stack check passes);
* **the reasons**: an omitted bit's notes on stderr, exactly (the option, the count, each issue's
  position and reason), on both targets in the same format (`VerifiedAsm.reasonLines`), with
  `--emit=obj` too on x86-64, and nothing on stderr when every bit asked for is set.

The x86-64 programs are `tests/json/valid/`'s `hello.json`, `protected.json` (shadow-stack
compatible) and `cet.json` (an indirect call, so no SHSTK). The AArch64 ones are the fixtures of
`tests/json/aarch64/valid/`: `hello.json` (no pad, no signing,
no canary), `bti_pad.json` (`bti c; ret`: BTI only), `negate_ra_state.json` (`paciasp; autiasp;
ret`: BTI and PAC, no canary), `pac_unpadded.json` (the same after a `nop`: PAC only), and `hardened.json`, a function `Frame.functionWith` emits for a
target with all three (`Target.frame`, `Target.fnOptions`), which passes all three checks. Its
JSON is the encoding of `hardened` (`failures` compares them), so the Lean API's path and the
CLI's are the same program.
-/

namespace HardeningCliTests

open VerifiedAsm AArch64Asm Kraken.AArch64 A64FrameTests

/-- A target with every hardening option. -/
def hardenedTarget : Target := { bti := true, pacRet := some .adjacent, stackProtector := true }

/-- A function calling `ext`, emitted for `hardenedTarget` (`Target.frame`, `Target.fnOptions`):
protected, signed, and padded by its `paciasp`. -/
def hardened : Except String AArch64Asm.Program := do
  let t := hardenedTarget
  let items ← Frame.functionWith (t.frame {}) "f" [code (CodeModel.call .nonPic false "ext" ".Lc1")]
    t.fnOptions
  return { sections := [{ name := .text, items := items ++ [Item.label ".Lf_end"] }],
           symbols := [{ fSym with binding := .global }, extFn, chkGuard, chkFail] }

/-! The Lean API: the target's frame is protected and signed, its options pad, and the checked
program's note has both bits, with no reasons. -/

#guard match hardened with
  | .ok p => match check hardenedTarget p with
    | .ok c => c.featureAnd == some 3 && c.markNotes.isEmpty &&
        (print c).endsWith "\t.4byte 0x00000003\n\t.4byte 0x00000000\n"
    | .error _ => false
  | .error _ => false

/-- The driver on `args` over the tool's backends: its exit code and what it printed. -/
def runTool (args : List String) : IO (UInt32 × String) := do
  let (out, code) ← IO.FS.withIsolatedStreams
    (Driver.run [X86Asm.backend, AArch64Asm.backend] [] args)
  return (code.toUInt32, out)

/-- The end of AArch64's property note for the mask `m`, as `print` writes it. -/
def maskLine (m : Nat) : String := s!"\t.4byte 0x0000000{m}\n\t.4byte 0x00000000\n"

/-- The end of x86-64's CET note for the mask `m` (`X86.cetNote_text`). -/
def cetLine (m : Nat) : String := s!"\t.long {m}\n\t.long 0\n"

/-- One case: the arguments, the exit code, stderr exactly (after the program name), and the end
of the output's note (`none`: no note; not checked for an object, `source := false`). The output
is not written unless the exit code is 0. -/
structure Case where
  args : List String
  exit : UInt32
  stderr : List String
  mask : Option String := none
  source : Bool := true

def a64 (f : String) : String := s!"tests/json/aarch64/valid/{f}"
def x86 (f : String) : String := s!"tests/json/valid/{f}"

/-- The BTI reason of `hello.json`. -/
def helloBti : List String :=
  [s!"{a64 "hello.json"}: note: --bti: the BTI bit of the property note is not set; 1 reason(s):",
   s!"{a64 "hello.json"}: note:   sections[0].items[0]: the escaping code label main does not land \
     on bti c, bti jc, paciasp or pacibsp (its address is a value, which a blr or br x16/x17 may \
     reach)"]

/-- The SHSTK reasons of `cet.json` (an indirect call). -/
def cetReasons : List String :=
  [s!"{x86 "cet.json"}: note: --cet: the SHSTK bit of the property note is not set; 1 reason(s):",
   s!"{x86 "cet.json"}: note:   sections[0].items[8]: an indirect call (its target is not known \
     to be a function entry)"]

/-- The PAC reasons of `f` (`hello.json`, `bti_pad.json`): `file`'s, from its notes' first line. -/
def pacHead (file : String) (n : Nat) : String :=
  s!"{a64 file}: note: --pac-ret: the PAC bit of the property note is not set; {n} reason(s):"

def cases : List Case :=
  let aa := "--target=aarch64"
  [ -- x86-64: AArch64's options are a usage error; its stack protector refuses.
    { args := [x86 "hello.json", "--target=x86_64", "--bti"], exit := 1,
      stderr := ["--bti applies only to --target=aarch64, not --target=x86_64"] },
    { args := [x86 "hello.json", "--target=x86_64", "--pac-ret"], exit := 1,
      stderr := ["--pac-ret applies only to --target=aarch64, not --target=x86_64"] },
    { args := [x86 "hello.json", "--target=x86_64", "--stack-protector"], exit := 4,
      stderr := [s!"{x86 "hello.json"}: sections[1].items[10]: under --stack-protector, ret \
        without a stack-protector canary check (the canary saved in the frame, compared with \
        %fs:0x28, jne to __stack_chk_fail) before it", "1 error(s); no output written"] },
    { args := [x86 "protected.json", "--target=x86_64", "--stack-protector"], exit := 0,
      stderr := [] },
    -- x86-64's CET note: IBT always, SHSTK when its check passes, its reasons otherwise.
    { args := [x86 "cet.json", "--target=x86_64"], exit := 0, stderr := [] },
    { args := [x86 "protected.json", "--target=x86_64", "--cet"], exit := 0, stderr := [],
      mask := some (cetLine 3) },
    { args := [x86 "cet.json", "--target=x86_64", "--cet"], exit := 0, stderr := cetReasons,
      mask := some (cetLine 1) },
    { args := [x86 "cet.json", "--target=x86_64", "--cet", "--emit=obj"], exit := 0,
      stderr := cetReasons, source := false },
    -- AArch64: the stack protector refuses a return without the canary check, and accepts
    -- the generated frame.
    { args := [a64 "hello.json", aa, "--stack-protector"], exit := 4,
      stderr := [s!"{a64 "hello.json"}: sections[0].items[8]: under --stack-protector, a return \
        without the stack protector's canary check right before it (the canary compared with \
        __stack_chk_guard, b.eq to a .Lssp_ok label after bl __stack_chk_fail, then only the \
        epilogue)", "1 error(s); no output written"] },
    { args := [a64 "negate_ra_state.json", aa, "--bti", "--pac-ret", "--stack-protector"],
      exit := 4,
      stderr := [s!"{a64 "negate_ra_state.json"}: sections[0].items[7]: under --stack-protector, \
        a return without the stack protector's canary check right before it (the canary compared \
        with __stack_chk_guard, b.eq to a .Lssp_ok label after bl __stack_chk_fail, then only \
        the epilogue)", "1 error(s); no output written"] },
    { args := [a64 "hardened.json", aa, "--stack-protector"], exit := 0, stderr := [] },
    -- The bits: the checks that pass among those asked for.
    { args := [a64 "hardened.json", aa], exit := 0, stderr := [] },
    { args := [a64 "hardened.json", aa, "--bti"], exit := 0, stderr := [], mask := some (maskLine 1) },
    { args := [a64 "hardened.json", aa, "--pac-ret"], exit := 0, stderr := [], mask := some (maskLine 2) },
    { args := [a64 "hardened.json", aa, "--bti", "--pac-ret", "--stack-protector"], exit := 0,
      stderr := [], mask := some (maskLine 3) },
    { args := [a64 "negate_ra_state.json", aa, "--bti", "--pac-ret"], exit := 0, stderr := [],
      mask := some (maskLine 3) },
    -- An omitted bit: exit 0, its reasons on stderr, the other bit kept.
    { args := [a64 "bti_pad.json", aa, "--bti", "--pac-ret"], exit := 0,
      stderr := [pacHead "bti_pad.json" 1,
        s!"{a64 "bti_pad.json"}: note:   sections[0].items[3]: ret through a register not holding \
          the authenticated return address"], mask := some (maskLine 1) },
    { args := [a64 "pac_unpadded.json", aa, "--bti", "--pac-ret"], exit := 0,
      stderr := [s!"{a64 "pac_unpadded.json"}: note: --bti: the BTI bit of the property note is \
          not set; 1 reason(s):",
        s!"{a64 "pac_unpadded.json"}: note:   sections[0].items[1]: the escaping code label f \
          does not land on bti c, bti jc, paciasp or pacibsp (its address is a value, which a blr \
          or br x16/x17 may reach)"], mask := some (maskLine 2) },
    { args := [a64 "hello.json", aa, "--bti"], exit := 0, stderr := helloBti },
    { args := [a64 "hello.json", aa, "--pac-ret"], exit := 0,
      stderr := [pacHead "hello.json" 2,
        s!"{a64 "hello.json"}: note:   sections[0].items[5]: a call before the signing (a function \
          signs before it branches, calls, loops or reaches a label)",
        s!"{a64 "hello.json"}: note:   sections[0].items[8]: ret through a register not holding \
          the authenticated return address"] },
    { args := [a64 "hello.json", aa, "--bti", "--pac-ret"], exit := 0,
      stderr := helloBti ++ [pacHead "hello.json" 2,
        s!"{a64 "hello.json"}: note:   sections[0].items[5]: a call before the signing (a function \
          signs before it branches, calls, loops or reaches a label)",
        s!"{a64 "hello.json"}: note:   sections[0].items[8]: ret through a register not holding \
          the authenticated return address"] } ]

/-- Every case's mismatch, and the hardened fixture's against `hardened`. -/
def failures : IO (List String) := do
  let mut fails := []
  match hardened with
  | .error e => fails := fails ++ [s!"hardened: {e}"]
  | .ok p =>
    let file ← IO.FS.readFile (a64 "hardened.json")
    match Lean.Json.parse file with
    | .ok j =>
      -- Compared as decoded programs, so that the file may leave out defaults.
      match VerifiedAsm.Program.decodeJson (A := aarch64) j with
      | .ok q => unless q.encodeJson == p.encodeJson do
          fails := fails ++ [s!"{a64 "hardened.json"} is not `hardened`: {p.encodeJson.pretty}"]
      | .error e => fails := fails ++ [s!"{a64 "hardened.json"}: {e}"]
    | .error e => fails := fails ++ [s!"{a64 "hardened.json"}: {e}"]
  for c in cases do
    let r ← IO.FS.withTempFile fun h path => do
      h.truncate
      let (code, err) ← runTool (c.args ++ ["-o", path.toString])
      let bytes ← IO.FS.readBinFile path
      return (code, err, String.fromUTF8? bytes |>.getD "", bytes.size)
    let (code, err, out, size) := r
    let want := String.join (c.stderr.map (s!"lean-verified-asm: {·}\n"))
    let noteOk := !c.source || match c.mask with
      | some m => (out.splitOn ".note.gnu.property").length == 2 && out.endsWith m
      | none => !(out.splitOn ".note.gnu.property").length > 1
    let wantErr := if c.exit == 1 then (err.splitOn want).length > 1 else err == want
    unless code == c.exit && wantErr && (c.exit != 0 || noteOk) && (c.exit == 0 || size == 0) &&
        (c.exit != 0 || size > 0) do
      fails := fails ++ [s!"{c.args}: exit {code} (want {c.exit}), stderr {err.take 600}, \
        output's note ok: {noteOk}"]
  return fails

end HardeningCliTests
