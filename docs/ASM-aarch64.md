# The AArch64 target

This document is the AArch64 part of the guide for backend authors: what `--target=aarch64`
(the library `AArch64Asm`) adds to the architecture-neutral program model of
[`ASM.md`](ASM.md), which describes the sections, items, symbols, names, printer, structural
checker, code and link models, the JSON format and the CLI that every target shares. Read that
first. The x86-64 part is [`ASM-x86_64.md`](ASM-x86_64.md).

**Status: milestones 15–17 and 19 complete; milestones 20 and 21 built** (`STATUS.md` says what
each leaves open, and "What is not there yet" lists milestone 21's open items). A backend can
build an AArch64 program of integer instructions (in Lean, or as JSON for the CLI), have it
checked and its out-of-range conditional branches relaxed, and get GNU `as` source for it. The output assembles with
`as --fatal-warnings`. The end-to-end fixtures (`tests/aarch64/e2e/`) also link with C built by
GCC, non-PIC and PIE, and run with the results C expects (see "Testing on AArch64"). Milestone
16 added the program structure:
- the GOT forms `adrp Xd, :got:s` and `ldr Xt, [Xn, :got_lo12:s]`, encoded, decoded, printed
  and checked against `as` and `ld`;
- the code-model rules under `nonPic`, `pie` and `pic`, with the opt-in copy relocations and
  canonical PLT entries, and the link check of the emitted relocations;
- the code models' emitters, which produce the access sequences those rules accept;
- the AArch64 link model, with its range theorem and the lowering theorems of the emitted
  sequences;
- the data and link oracles, with the ELF hygiene checks.

Frames and calls, for integer code:
- AAPCS64 frames (`Frame.function`, with the frame record, the callee-saved registers,
  realignment, early returns and the CFI), with the body's control-flow obligations checked;
- the frame, call and `va_start` contracts, stated in milestone 17 and proved in milestone 19
  (see "Frame and call proofs"). There is also a block-invariants test that runs the prologue,
  the epilogues, the general-purpose save code and `va_start` in Kraken's semantics;
- the AAPCS64 classifier for integer, pointer and non-HFA composite arguments and results,
  and `va_start`, both checked against GCC's probe tables;
- the frames harness, and the calls and varargs harness with the milestone's acceptance test.

Milestone 19 added the integer building blocks and the proofs:
- `Block.copy` and `Block.set`, `Jump.table` and `Jump.tableChecked`, the builtins `bswap`,
  `clz`, `ctz` and `trap`, `Select.gpr` and `Select.csel`, and `Const.movImm`, each proved for
  every accepted request and every well-formed layout, the jump tables under the further
  premises in their theorems' statements (see "Building blocks on AArch64");
- the proofs of the frame, call and `va_start` contracts, over the stepping lemmas of
  `AArch64Asm.Step` and the aligned runs of `AArch64Asm.Aligned` (see "Frame and call proofs");
- the encoder's inverse theorem (see "The decoder");
- the blocks, builtins, jump-table and PIC and interposition harnesses (see "Testing on
  AArch64").

See "Code models on AArch64", "The AArch64 link model", "Frames on AArch64", "Calls and
varargs on AArch64", "Building blocks on AArch64" and "Frame and call proofs". Linking is not
guaranteed for every checked program. Some conditions are only the final link's: for example the ±4 GiB reach of an `adrp`, which only the final layout
fixes, and which GNU `ld` does not check for `ADR_GOT_PAGE`. The range theorem takes each one as
a stated hypothesis.

Milestone 20 added atomics and thread-local storage:
- the load-acquires and store-releases, the exclusives, `dmb`, `clrex` and FEAT_LSE's atomics,
  with the `lse` and `rcpc` features (see "Features");
- the inline atomic blocks and the libatomic calls, with their contracts, carried to the blocks'
  bytes and routed from every accepted request (see "Atomic proofs", "libatomic calls" and
  "Inline atomic blocks");
- thread-local access under every code model, with the TLS relocation kinds, their rules in the
  link check and the TLS lowering theorems (see "Thread-local access");
- the frame contracts over raw runs, for bodies and callees that retry, and every state of the
  prologue and the epilogue (see "Trace-level frame contracts");
- the TLS harness (see "Testing on AArch64").

Milestone 21 added the hardening:
- stack-clash probes in every frame shape, with their coverage proved over raw runs, except the
  caller's guard at a protected body's own calls and at a protected dynamic frame's failure call
  ("Stack probes" and "Probe coverage" under "The description and the geometry");
- the dynamic stack: `Frame.dynAlloc`, `alloca`, `mark` and `release` in a function body, with
  the frame invariant and the function's contracts of a dynamic frame (see "Dynamic frames");
- the stack protector of static and dynamic frames, its contracts and the stack-protector check
  (see "The frame code and the CFI");
- return-address signing (`paciasp`, `autiasp; ret` or `retaa`, with `.cfi_negate_ra_state`), the
  signed contracts, the signed entry boundary and the signed epilogue's outcomes from a tampered
  return address (see "Return-address signing"), and the PAC check, sound against its rules over
  the program's items (`PacSpec`, not proved against runs), and passed by generated code under
  `Pac.Gen.PacProgram` (see "The PAC check");
- BTI: the entry pad, the frame contracts for the padded code, and the BTI check, which
  programs of generated functions pass under `Frame.btiIssues_functionWith`'s premises (see
  "BTI");
- the property note's bits from the BTI and PAC checks, and the CLI's `--bti`, `--pac-ret` and
  `--stack-protector` (see "The property note's bits");
- the dynamic-stack and hardening harnesses, the frames harness's protected, dynamic, BTI-padded
  and signed frames, and the BTI link oracle (see "Testing on AArch64").

What AArch64 does not have yet: floating point (18), with HFAs, the FP/SIMD save area, the
floating-point builtins and the constant pool; and the direct object writer and the peephole pass
(22). See "What is not there yet".

| Module | Contents |
|---|---|
| `AArch64Asm.Program.AArch64` | `aarch64 : Arch`: Kraken's printer, the printer's form rules (`instrIssues`), data words, code alignment, mapping-symbol names; the abbreviations `AArch64Asm.Program`, `Item`, `Section` (see "The `Arch` instance") |
| `AArch64Asm.Encode.*` | the instruction encoder and the relocation kinds (see "The encoder") |
| `AArch64Asm.Decode.*` | the decoder and `normalise` (see "The decoder") |
| `AArch64Asm.Feature`, `AArch64Asm.Check` | the feature `pauth`; `checkInstr`, the instruction checker |
| `AArch64Asm.Layout` | section layout and branch relaxation (see "Branch relaxation") |
| `AArch64Asm.Program.CodeModel` | the references, the code-model rules, the forcing rules of copy relocations and canonical PLT entries, the access sequences and the emitters (see "Code models on AArch64") |
| `AArch64Asm.Link.Model`, `AArch64Asm.Link.Range`, `AArch64Asm.Link.Relocs` | the link model over the core's `LinkCore`; `CodeModel.kindOk`, `LinkModel.SmallModel` and the range theorem; the emitted relocations, the link check's relocation rules and the range theorem for a program (see "The AArch64 link model") |
| `AArch64Asm.Link.Lowering`, `AArch64Asm.StepLemmas` | the lowering theorems of the emitted sequences, and the stepping lemmas they share with the feasibility proofs (see "The lowering theorems") |
| `AArch64Asm.Link.Tls` | the TLS lowering theorems: the static accesses as linked fragments, the descriptor call at its call boundary, and both on the linked image (see "The TLS lowering theorems") |
| `AArch64Asm.Step`, `AArch64Asm.Aligned`, `AArch64Asm.Result` | the stepping lemmas with symbolic registers and offsets; runs that keep `sp`, lifted to the aligned machine; `Result`, `AtBrk` and `Terminal` (see "Building blocks on AArch64") |
| `AArch64Asm.Atomic.Cell`, `AArch64Asm.Atomic.Retry`, `AArch64Asm.Atomic.Loop`, `AArch64Asm.Atomic.WideStep`, `AArch64Asm.Atomic.Wide` | the atomic blocks' cells, the exclusive retry loops' proof technique, the narrow retry loops' `Progressing` contracts, and the 16-byte blocks' pair-level step equations and contracts (see "Atomic proofs") |
| `AArch64Asm.Atomic.Bytes`, `AArch64Asm.Atomic.Checked` | the atomic blocks' contracts on their bytes: on any link unit whose image matches, and on a checked program's section (see "The blocks' bytes") |
| `AArch64Asm.Atomic.Roster`, `AArch64Asm.Atomic.Mapping` | the roster of accepted atomic requests and the independent shape table of their code (see "Inline atomic blocks") |
| `AArch64Asm.Atomic.Route` | one route from every accepted inline block and libatomic call to its named contract (see "The route to the named contracts") |
| `AArch64Asm.Block.Code`, `Block.Spec`, `AArch64Asm.Builtin`, `Builtin.Spec`, `AArch64Asm.Select`, `Select.Spec`, `AArch64Asm.Const.MovImm` | the integer building blocks and their contracts (see "Building blocks on AArch64") |
| `AArch64Asm.Jump.Code`, `Jump.Table`, `AArch64Asm.Program.LandingPads` | the jump table, its declarations to the checker, its proofs, and the `bti j` landing-pad check (see "Jump tables on AArch64") |
| `AArch64Asm.Bti`, `AArch64Asm.Program.Bti`, `AArch64Asm.Jump.Bti` | BTI: the branch types and the landing rule (`Bti.compat`, `Bti.btypeOf`), the whole-object check (`Bti.BtiSpec`, `Bti.btiIssues`, `btiIssues_sound`), and the bounds-checked dispatch's landing (`Jump.dispatch_lands_compatible`) (see "BTI") |
| `AArch64Asm.Decode.Inverse.*` | the encoder's inverse theorem (see "The decoder") |
| `AArch64Asm.Interface` | `Target`, `check`, `CheckedProgram` (see "The phase-safe API on AArch64") |
| `AArch64Asm.Marking` | `print`, `emit`, the property note's bits from the BTI and PAC checks (`CheckedProgram.featureAnd`, `bti_bit_iff`, `pac_bit_iff`), an omitted bit's reasons (`markNotes`), `Target.frame`, `Target.fnOptions` (step 21.12; "The property note's bits") |
| `AArch64Asm.Json.*` | the instruction codec and its round trip (see "JSON on AArch64") |
| `AArch64Asm.Driver` | `AArch64Asm.backend`, the CLI's AArch64 backend (see "The AArch64 backend of the CLI") |
| `AArch64Asm.Feasibility.*` | the three feasibility theorems of milestone 14 (see "The feasibility theorems") |
| `AArch64Asm.Clobbers`, `AArch64Asm.Guarded`, `AArch64Asm.Linked` | the clobber sets and `AArch64Asm.machine`, its `GuardedMachine` and `ResolverMachine` instances, `Fragment`, `Verified` and `Linked` ([`ASM.md`](ASM.md), "Verified fragments") |
| `AArch64Asm.Frame.Config`, `Frame.Layout`, `Frame.Reserved`, `Frame.Code`, `Frame.Ghost`, `Frame.Function`, `Frame.Spec` | the AAPCS64 frame: the description, the geometry and its theorems, the reserved label prefixes, the frame code and CFI, the frame code's ghosts, `Frame.function` with its guard and boundary-row checks, and the contracts (see "Frames on AArch64") |
| `AArch64Asm.Frame.Trace`, `Frame.States` | the frame contracts over raw runs, and the frame code's states (see "Trace-level frame contracts") |
| `AArch64Asm.Frame.Proof.*` (the frame, call and state proofs: `Step`, `Mem`, `Enter`, `Varargs`, `Call`, `Function`, `CallExample`, `Falls`, `CallP`, `FunctionP`, `Progressing`, `StateSteps`, `States`, `EnterStates`, `LeaveStates`, `FnStates`), `AArch64Asm.Link.Aligned` | the proofs of the frame, call and `va_start` contracts, total and over raw runs (see "Frame and call proofs" and "Trace-level frame contracts") |
| `AArch64Asm.Frame.Dynamic`, `Frame.DynSpec`, `Frame.DynFunction`; `Frame.Proof.Dynamic`, `Proof.DynFrame`, `Proof.DynCall`, `Proof.DynFunction`, `Proof.DynExample`, `Proof.DynStates`, `Proof.DynSteps`, `Proof.DynBody`, `Proof.DynBodyCall`, `Proof.DynScopeExample` | the dynamic area's blocks, a dynamic frame's body invariant and call rules, the function's contracts of a dynamic frame, and their proofs (see "Dynamic frames") |
| `AArch64Asm.Frame.Proof.Touch`, `Proof.DynTouches`, `Proof.Spacing`, `Proof.EnterTouches`, `Proof.GuardStep`, `Proof.GuardCode`, `Proof.DynGuard` | probe coverage: the prologue's and a dynamic allocation's touches, the caller's guard at the activation's own call states under the unprotected body contracts (`fn_callerGuard`, `fn_callerGuard_static`), and at a protected static function's failure call (`fnSP_failGuard`); not at a protected body's own calls or a protected dynamic frame's failure call (see "Probe coverage" under "The description and the geometry", and "What is not there yet") |
| `AArch64Asm.Frame.Proof.Protector`, `Proof.ProtectorDyn`; `AArch64Asm.Program.Protector`, `Frame.Proof.ProtectorCheck` | the stack protector's contracts, static and dynamic; the stack-protector check and the theorem that programs of `ProtPiece`s with `__stack_chk_fail` imported (`FailImport`) pass it (see "The stack protector" and "The stack-protector check" under "The frame code and the CFI") |
| `AArch64Asm.Frame.Pac`; `Frame.Proof.Pac`, `Proof.PacIntegrity`, `Proof.Boundary`, `Proof.BoundaryBti` | return-address signing: its values and premises, the authentication lemmas, the signed epilogue's outcomes from a tampered return address, and the signed entry boundary (see "Return-address signing") |
| `AArch64Asm.Program.Pac`, `Program.PacFix`; `Frame.Proof.PacSection`, `Proof.PacGen`, `Proof.PacFn`, `Proof.PacBody`, `Proof.PacReach`, `Proof.PacSeg`, `Proof.PacChain`, `Proof.PacFrame`, `Proof.PacParts`, `Proof.PacDyn`, `Proof.PacForms`, `Proof.PacSteps` | the PAC check (`pacIssues`, `PacSpec`, `pacIssues_sound`), its fixpoint's convergence, coverage and typings, and the theorem that generated code passes it under `Pac.Gen.PacProgram` (`Pac.Gen.pacIssues_functionWith`) (see "The PAC check") |
| `AArch64Asm.Frame.Bti`; `Frame.Proof.Bti`, `Proof.BtiFunction` | the BTI entry pad of `Frame.functionWith`, programs of generated functions passing the BTI check under the premises of `btiIssues_functionWith`, and the frame contracts for the padded code (see "BTI") |
| `VerifiedAsm.Touches`, `VerifiedAsm.Program.Property` | the core's touched addresses over raw runs (`Touches`, `ReachT`, `Stride`, `Gaps`; "Probe coverage"), and the generic property note ([`ASM.md`](ASM.md), "Printing") |
| `AArch64Asm.Call.Classify`, `Call.Properties`, `Call.Start`, `Call.Varargs` | the AAPCS64 argument classifier for integer, pointer and non-HFA composite arguments and results (`classify`; FP and HFAs refused until milestone 18), its proved properties, and `va_start` (see "Calls and varargs on AArch64") |

Instructions, registers, operands and constant expressions are Kraken's AArch64 AST
(`Kraken.AArch64.Instr`, `Operation`, `AddrExpr`, `ConstExpr`, …), unchanged. `AArch64Asm`
imports Kraken's `Kraken.AArch64…` modules only, never `X86Asm`, `Kraken.X64…` or the root
module `Kraken` (the layering check, `scripts/check-layering.sh`, enforces it).

## A first program

`tests/json/aarch64/valid/hello.json` is `main` calling `puts`:

```json
{ "format": "lean-verified-asm", "version": 1, "target": "aarch64",
  "symbols": [
    {"name": "main", "binding": "global", "type": "function",
     "definition": {"atLabel": {"size": {"untilLabel": ".Lmain_end"}}}},
    {"name": "puts"} ],
  "sections": [
    {"name": ".text", "items": [
      {"label": "main"},
      {"instr": {"op": "STP", "size": 64, "src1": "x29", "src2": "x30",
                 "dst": {"base": "sp", "imm": -16, "index": "pre"}}},
      {"instr": {"op": "ADD_e", "size": 64, "dst": "x29", "src1": "sp", "src2": {"imm": 0}}},
      {"instr": {"op": "ADRP", "dst": "x0", "target": ["pg_hi21", {"label": ".Lmsg"}]}},
      {"instr": {"op": "ADD_e", "size": 64, "dst": "x0", "src1": "x0",
                 "src2": {"imm": ["lo12", {"label": ".Lmsg"}], "shift": 0}}},
      {"instr": {"op": "BL", "target": {"label": "puts"}}},
      {"instr": {"op": "MOVZ", "size": 32, "dst": "w0", "imm": 0, "shift": 0}},
      {"instr": {"op": "LDP", "size": 64, "dst1": "x29", "dst2": "x30",
                 "src": {"base": "sp", "imm": 16, "index": "post"}}},
      {"instr": {"op": "RET", "target": "x30"}},
      {"label": ".Lmain_end"} ]},
    {"name": ".rodata", "items": [{"label": ".Lmsg"}, {"cstring": "hello"}]} ] }
```

`lake exe lean-verified-asm tests/json/aarch64/valid/hello.json -o hello.s --target=aarch64 --pie`
checks it and writes:

```
	.globl main
	.type main, @function
	.globl puts
	.section .text,"ax",@progbits
main:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	adrp x0, :pg_hi21:.Lmsg
	add x0, x0, :lo12:.Lmsg
	bl puts
	movz w0, #0, lsl #0
	ldp x29, x30, [sp], #16
	ret
.Lmain_end:
	.section .rodata,"a",@progbits
.Lmsg:
	.ascii "hello\000"
	.size main, .Lmain_end-main
	.section .note.GNU-stack,"",@progbits
```

`as` and `gcc -pie` (or `-no-pie`, without `--pie`) turn that into a program that prints
`hello`; `tests/aarch64/cli.sh` does exactly that in CI. Kraken prints every instruction in its
base form (`add x29, sp, #0` rather than `mov x29, sp`; see "Aliases").

## The AArch64 backend of the CLI

```
lean-verified-asm input.json -o out.s --target=aarch64 [--pic|--pie] [--features=pauth,lse,rcpc]
            [--decls-at-use] [--assume-copy-relocs] [--assume-canonical-plt]
            [--stack-protector] [--bti] [--pac-ret]
```

`AArch64Asm.backend` (module `AArch64Asm.Driver`) is the CLI's AArch64 backend; `Main.lean` is
`VerifiedAsm.Driver.main [X86Asm.backend, AArch64Asm.backend] []`, so both targets are in one
executable. The driver checks the format, the version and the program's `"target"` against
`--target=` (see [`ASM.md`](ASM.md), "The CLI"); the backend then decodes the program (the codec
of "JSON on AArch64"), runs `AArch64Asm.check` for the target the options describe (the code
model of `--pic`/`--pie`, the features of `--features=`, the opt-ins, the hardening options) and
writes `AArch64Asm.print`'s source, with each symbol's declarations at its first use under
`--decls-at-use`.

* **Code models.** No option is a non-PIC executable; `--pie` a position-independent
  executable; `--pic` a shared library. They change what the code-model rules accept (see
  "Code models on AArch64").
* **Copy relocations and canonical PLT entries.** `--assume-copy-relocs`
  (`Target.assumeCopyRelocs`) and `--assume-canonical-plt` (`Target.assumeCanonicalPlt`) let a
  non-PIC program refer directly to an extern data object, or to the address of an extern
  function, relying on the copy relocation or the canonical PLT entry the program forces `ld`
  to make, under the whole-link contracts of "Code models on AArch64". Under `--pie` and
  `--pic` they change nothing.
* **Features.** `pauth`, `lse` and `rcpc` (any case, separated by commas): each admits its
  instructions, and the source starts with an `.arch_extension` for each, which `as` needs for
  them (see "Features"). Any other feature name
  is a usage error (exit 1). `--cet` is x86-64's and is refused (exit 1).
* **The stack protector** (step 21.12). `--stack-protector` (`Target.stackProtector`) works as on
  x86-64: `check` requires every return instruction item in code to be guarded by the canary
  check ("The stack-protector check"), and refuses the program otherwise, with exit 4 and an
  error at each unguarded return (`sections[0].items[8]: under --stack-protector, a return
  without the stack protector's canary check right before it (…)`). It adds no protection: a
  Lean backend builds protected frames with `Target.frame`.
* **BTI and PAC** (step 21.12, "The property note's bits"). `--bti` (`Target.bti`) and
  `--pac-ret` (`Target.pacRet`) are AArch64's own options; on x86-64 each is a usage error
  (exit 1, `--bti applies only to --target=aarch64, not --target=x86_64`). They **check and
  mark** the decoded program: the `.note.gnu.property` note's BTI bit is set when the BTI check
  passes, the PAC bit when the PAC check passes, and there is no note when neither bit is set.
  An omitted bit does not refuse the program, as x86-64's SHSTK does not: the source is written
  and the exit code is 0, and the check's reasons follow on stderr as notes, in the format
  x86-64's omitted SHSTK uses (`VerifiedAsm.reasonLines`), one line naming the
  option and the count (`note: --bti: the BTI bit of the property note is not set; 1
  reason(s):`) and then one per issue, with its position and reason (`note:
  sections[0].items[0]: the escaping code label main does not land on bti c, …`). The options
  add no pad and no signing to the code given.
  **`--pac-ret` assumes PSTATE.PACM is clear** at every signing and authentication (platform
  assumption A8, "Model assumption: PSTATE.PACM is clear (A8)" under "Features"). In the
  instruction stream only the `PACM` hint sets it, for the next instruction, and every branch,
  call and return clears it; the library never emits the hint, and the PAC check refuses its
  encoding in code. What remains is the execution regime's: an exception return the platform
  permits can set PACM from SPSR bit 35. That is part of the target environment, not something
  the PAC check establishes, and the PAC bit says nothing about FEAT_PAuth_LR's second
  modifier.
* **Not yet supported** (exit 2, `not yet supported: OPTION for --target=aarch64`): `--emit=obj`
  (the direct object writer, milestone 22) and `--peephole` (22).
  Every one given is reported,
  `--emit=obj` even when a later `--emit=asm` overrides it, and they are checked before the
  program is decoded, so nothing is decoded or written. A usage error comes first: so
  `--decls-at-use` with `--emit=obj` as the last `--emit=` exits 1 with `--decls-at-use is a
  printing option; it does not apply to --emit=obj`, not 2. `inline-asm --target=aarch64` exits 2
  too (`not yet supported: inline-asm for --target=aarch64`; no milestone yet).
* **Exit codes** are the driver's: 3 for a program the decoder refuses (or one for another
  target: an x86-64 program with `--target=aarch64`, or an AArch64 one with `--target=x86_64`),
  4 for one `check` rejects (every error, then the count), 0 with the source written. With 0,
  the backend's notes follow on stderr: the local-exec note (`AArch64Asm.notes`), when the
  program makes a local-exec TLS access ("Thread-local access"), then an omitted bit's reasons
  (`CheckedProgram.markNotes`), each line after `lean-verified-asm:` and the input path. An error
  line is `lean-verified-asm:`, the input path, and the error's position: a JSON path
  (`sections[0].items[3]`) for an item, or the section's name for a section's size. Each error
  is one line: the input path and the names and instructions an error quotes are written with
  their control characters and the Unicode line separators escaped (a newline as `\x0a`, U+2028
  as `\u2028`, or `\n` inside a quoted name).

## The phase-safe API on AArch64

```
AArch64Asm.check : Target → Program → Except (Array Error) CheckedProgram
AArch64Asm.print : CheckedProgram → (opts : PrintOptions := {}) → String
AArch64Asm.emit  : Target → Program → (opts : PrintOptions := {}) → Except (Array Error) String
```

`AArch64Asm.Interface` (`check`) and `AArch64Asm.Marking` (`print`, `emit`, the property note's
bits) are the counterpart of x86-64's `X86Asm.Interface`. A `Target` has the
code model (`codeModel`: `nonPic`, `pie`, `pic`), the enabled features (`features`:
`pauth`, `lse`, `rcpc`) and the hardening options (`bti`, `pacRet`, `stackProtector`; "The
property note's bits"). `check` runs every checker (see "The checks, in order"), relaxes the conditional
branches that do not reach (see "Branch relaxation"), and returns the *relaxed* program as a
`CheckedProgram`, which carries the proof that the checkers find nothing in it and that it needs
no further relaxation. `print` takes only a `CheckedProgram`, so what is printed is exactly what
was checked; it writes an `.arch_extension` for each enabled feature first, and the property
note the target's checks justify last. `emit` is `check` then `print`.

### The property note's bits

`AArch64Asm.Marking` (step 21.12) sets the `GNU_PROPERTY_AARCH64_FEATURE_1_AND` bits from the
checks, on the checked program, so they mark rather than refuse:

* **BTI** (`CheckedProgram.btiMarked`): `Target.bti` and the BTI check passes
  (`Bti.btiIssues = []`, "The BTI check");
* **PAC** (`CheckedProgram.pacMarked`): `Target.pacRet` and the PAC check passes
  (`Pac.pacIssues = []`, "The PAC check").

`print` writes the note for `CheckedProgram.featureAnd`, `AArch64.propertyMask` of the two bits,
whatever `opts.featureAnd` says, and no note when neither is set. What is proved:

* `bti_bit_iff`: the printed note declares BTI (bit 0 of its mask, `noteBit 0`) exactly when
  `Target.bti` and `btiIssues = []`; `pac_bit_iff`: it declares PAC (bit 1) exactly when
  `Target.pacRet` and `pacIssues = []`; `featureAnd_lt`: no other bit; `featureAnd_eq_none`: no
  note exactly when neither bit is set; `noteLines_print`: the printed lines are
  `AArch64.propertyNote` of that mask (whose words are the payload, `propertyNote_bytes`);
* `bti_bit_spec`: the BTI bit is printed exactly under `Target.bti` for a program meeting
  `BtiSpec` (the BTI check decides it, `btiIssues_eq_nil_iff`); `pac_bit_spec`: a printed PAC
  bit means `PacSpec` (`pacIssues_sound`; the PAC check is conservative, so it may omit the bit
  for a program meeting the policy);
* `markNotes_eq_nil`: an omitted bit's reasons (`CheckedProgram.markNotes`, the check's issues as
  note lines) are empty exactly when every bit the target asks for is set;
* `CheckedProgram.stackProtected` and `protectorSpec`: under `Target.stackProtector` a checked
  program has no stack-protector issue, so it meets `ProtectorSpec`;
* `CheckedProgram.marked`: the mask and the notes from one run of each check, as a
  `MarkedProgram` (what the CLI writes and prints), whose fields are `featureAnd` and
  `markNotes` (`MarkedProgram.featureAnd_eq`, `notes_eq`) and which prints as `print` does
  (`MarkedProgram.print_eq`).

Signing without the PAC bit is allowed: a frame may sign (`FrameConfig.pacRet`) under a target
without `pacRet`, and no PAC check runs. An omitted bit's issues are at the checked program's
positions, which are the input's unless `check` relaxed a conditional branch. What a set bit
gives at run time, and the assumptions it rests on, are the checks' ("The BTI check", "The PAC
check").

`Target.frame cfg` and `Target.fnOptions` give the frame configuration and function options for
the target, as on x86-64: `stackProtector` under `Target.stackProtector`, `pacRet` under
`Target.pacRet` unless the frame gives its own form, and the BTI entry pad under `Target.bti`
(`FnOptions.bti`: `bti c`, or the signing `paciasp`). `--pac-ret` gives the target the
`adjacent` form (`autiasp; ret`), which only `Target.frame` reads; the PAC check accepts both
forms. A program built from the functions `Frame.functionWith` emits with them passes the BTI and
stack-protector checks under those theorems' premises, not unconditionally:

* BTI (`Frame.btiIssues_functionWith`; `Frame.btiIssues_checked` for a checked program, where
  `check` discharges the jump-table premises): each code section is a sequence of functions
  `Frame.functionWith` emits with the entry pad, over bodies meeting `PartsOk`
  (`Frame.Generated`), and every escaping code label (`Bti.EscRef`) is the entry of such a
  function, with addend 0. The escaping-label premise is sufficient, not one the check
  diagnoses in full: the BTI specification asks only that an escaping label land on an entry
  pad;
* the stack protector (`Protector.protectorIssues_function`): each section is a sequence of
  pieces the check accepts (`Protector.ProtPiece`, among them protected functions
  `Frame.functionWith` emits, with or without the pad), and `__stack_chk_fail` is declared an
  imported global function (`Protector.FailImport`), which the check itself requires only when
  a section calls the handler.

Code outside these, hand-written or from another emitter, gets its bits from the checks alone.
`tests/HardeningCliTests.lean` checks one generated function that passes all three, and the
CLI's exit codes, diagnostics, notes and printed masks.

Every error names where it is: an item (`sections[0].items[4]: …`), a symbol (`symbols[1]`) or a
section. The positions are those of the program given to `check`, not of the relaxed one.

What is proved about it:

* `checkErrors_of_ok`: `check` accepts only programs on which the checkers find nothing.
* `CheckedProgram.wellFormed`: a checked program passes the structural checker.
* `CheckedProgram.instr_ok`: every instruction of a checked program encodes, with its features
  enabled.
* `CheckedProgram.condBranches_reach`: every conditional branch of a checked program to a local
  label of its own section name reaches its target, at the program's own layout (every
  instruction 4 bytes).
* `checkInstr_ok_iff`, `checkInstr_unsupported_iff`, `checkInstr_unencodable_iff`,
  `checkInstr_featureDisabled_iff`: the instruction checker accepts a form exactly when it
  encodes and its features are enabled, and each error says which of the three failed.

That an accepted program assembles to the object its value describes is tested (see "Testing on
AArch64"), not proved.

## Instruction forms

Every constructor of Kraken's `Operation` is a JSON instruction and has a Lean value. The
checker accepts all of them, with the operand ranges below, except the literal loads (see
"Refusals"). Kraken prints each as the base instruction, in GNU `as` syntax. The marker
`.tlsdesccall s` (the item `Item.tlsdescCall s`, no instruction) is accepted only before the
`blr` of the TLS descriptor sequence (milestone 20, step 20.9; "Thread-local access").

### Registers and widths

Kraken's types fix the register classes. Register 31 is `sp` (or `wsp`) where the position is a
`RegOrSp` and the zero register `xzr` (or `wzr`) where it is a `RegOrZr`, as in the Arm ARM.
Most operations take a width `w` (64 or 32: X or W registers); the others have a fixed width.
Two kinds of position leave the width open, and the encoder checks it:

* an extended register (`add x0, x1, w2, uxtw`) is W, except X with `uxtx`/`sxtx` in a 64-bit
  operation;
* a memory index register is W with `uxtw`/`sxtw`, and X with `lsl` (Kraken's `uxtx`) or
  `sxtx`.

### Accepted forms

`W` is the operation's width in bits, `S` a load or store's access size in bytes. An immediate
is a plain integer unless the operand says otherwise (see "Symbolic operands").

| Class | Instructions (as printed) | Operands the encoder accepts |
|---|---|---|
| Add and subtract, immediate | `add`, `adds`, `sub`, `subs` `Rd, Rn, #imm[, lsl #12]` | `imm` in `[0, 4095]`; `Rd` may be `sp` for `add`/`sub`, `Rn` may be `sp`; `add`'s immediate may be `:lo12:` (without `lsl #12`) |
| Add and subtract, extended register | `add`, `adds`, `sub`, `subs` `Rd, Rn, Rm, ext #k` | `ext` one of `uxtb uxth uxtw uxtx sxtb sxth sxtw sxtx`, `k` in `[0, 4]`; `Rm`'s width as in "Registers and widths" |
| Add and subtract, shifted register | `add`, `adds`, `sub`, `subs` `Rd, Rn, Rm, sh #k` | `sh` one of `lsl lsr asr`, `k` below `W` |
| With carry | `adc`, `adcs`, `sbc`, `sbcs` `Rd, Rn, Rm` | |
| Logical, immediate | `and`, `ands`, `orr`, `eor` `Rd, Rn, #imm` | `imm` a bitmask immediate of width `W` (a replicated, rotated run of ones; 5334 values at 64 bits, 1302 at 32); a 32-bit one in `[-2^31, 2^32)`; `Rd` may be `sp` except for `ands` |
| Logical, shifted register | `and`, `ands`, `orr`, `orn`, `eor`, `eon`, `bic`, `bics` `Rd, Rn, Rm, sh #k` | `sh` one of `lsl lsr asr ror`, `k` below `W` |
| Move wide | `movz`, `movk`, `movn` `Rd, #imm, lsl #sh` | `imm` in `[0, 65535]`; `sh` 0 or 16, and 32 or 48 at 64 bits |
| Bitfield | `bfm`, `sbfm`, `ubfm` `Rd, Rn, #immr, #imms` | `immr`, `imms` below `W` |
| Extract | `extr Rd, Rn, Rm, #lsb` | `lsb` below `W` |
| Variable shift | `lslv`, `lsrv`, `asrv`, `rorv` `Rd, Rn, Rm` | |
| Multiply and divide | `madd`, `msub` `Rd, Rn, Rm, Ra`; `smulh`, `umulh` `Xd, Xn, Xm`; `smaddl`, `umaddl`, `smsubl`, `umsubl` `Xd, Wn, Wm, Xa`; `sdiv`, `udiv` `Rd, Rn, Rm` | |
| One source | `clz`, `cls`, `rbit`, `rev`, `rev16` `Rd, Rn`; `rev32 Xd, Xn` | |
| Conditional select | `csel`, `csinc`, `csinv`, `csneg` `Rd, Rn, Rm, cond` | every condition, `al` and `nv` included |
| Conditional compare | `ccmp`, `ccmn` `Rn, Rm, #nzcv, cond`; `ccmp`, `ccmn` `Rn, #imm, #nzcv, cond` | `imm` in `[0, 31]`, `nzcv` in `[0, 15]` |
| PC-relative address | `adr Xd, target`; `adrp Xd, target`; `adrp Xd, :got:s` | `adr` within ±1 MiB; `adrp` to a page within ±4 GiB, of the target or of `s`'s GOT slot (see "Symbolic operands") |
| Branches | `b`, `bl target`; `b.cond target`; `cbz`, `cbnz` `Rt, target`; `tbz`, `tbnz` `Rt, #bit, target` | `b`/`bl` within ±128 MiB, `b.cond`/`cbz`/`cbnz` ±1 MiB, `tbz`/`tbnz` ±32 KiB, the target a multiple of 4; `bit` below `W`. A conditional branch to a local label that does not reach is relaxed (see "Branch relaxation") |
| Branch to register | `br Xn`, `blr Xn`, `ret [Xn]` | `ret` prints alone for `x30` |
| Single load and store, unsigned offset | `ldr`, `str` (W or X), `ldrb`, `strb`, `ldrh`, `strh`, `ldrsb`, `ldrsh` (to W or X), `ldrsw` `Rt, [Xn\|sp, #off]` | `off` a multiple of `S` in `[0, 4095 × S]`, or `:lo12:`; for a 64-bit `ldr` only, also `:got_lo12:s` |
| Single load and store, pre- and post-index | the same, `[Xn\|sp, #off]!` and `[Xn\|sp], #off` | `off` in `[-256, 255]`; no writeback to a transferred register |
| Single load and store, register offset | the same, `[Xn\|sp, Rm, ext #k]` | `ext` `uxtw`/`sxtw` (W index) or `lsl`/`sxtx` (X index); `k` 0 or `log2 S` |
| Unscaled load and store | `ldur`, `stur`, `ldurb`, `sturb`, `ldurh`, `sturh`, `ldursb`, `ldursh`, `ldursw` `Rt, [Xn\|sp, #off]` | `off` in `[-256, 255]` |
| Pair | `ldp`, `stp` (W or X), `ldpsw` `Rt1, Rt2, [Xn\|sp, #off]`, pre- and post-index | `off` a multiple of `S` in `[-64 × S, 63 × S]`; no register offset; a pair load into two distinct registers; no writeback to a transferred register |
| Prefetch | `prfm op, [Xn\|sp, #off]`, `prfm op, [Xn\|sp, Rm, ext #k]` | `op` one of Kraken's 18 names (`pldl1keep` … `pstl3strm`); the offset rules of an 8-byte load; no pre- or post-index |
| Hints | `nop`; `bti c\|j\|jc`; `paciasp`, `pacibsp`, `autiasp`, `autibsp` | no feature needed (hint space) |
| Authenticated return | `retaa`, `retab` | the feature `pauth` |
| System | `mrs Xt, tpidr_el0`; `brk #imm`, `udf #imm` | `imm` in `[0, 65535]` |
| Barriers | `dmb opt`; `clrex` | `opt` one of the twelve `oshld` … `sy`; `clrex` prints without its `#15` |
| Load-acquire, store-release | `ldar`, `stlr` (W or X), `ldarb`, `ldarh`, `stlrb`, `stlrh` `Rt, [Xn\|sp]` | no offset |
| Load-acquire RCpc | `ldapr` (W or X), `ldaprb`, `ldaprh` `Rt, [Xn\|sp]` | the feature `rcpc` |
| Exclusives | `ldxr`, `ldaxr`, `stxr`, `stlxr` (W or X, and `b`/`h` forms); `ldxp`, `ldaxp`, `stxp`, `stlxp` (W or X) | a store's status register `Ws` not a stored register and not the base (unless the base is `sp`); a pair load into two distinct registers (`xzr` may be the first) |
| Atomic memory operations | `ldadd`, `ldclr`, `ldeor`, `ldset`, `swp` with `a`, `l`, `al` and `b`/`h` forms, `Rs, Rt, [Xn\|sp]` (`ATOMIC`) | the feature `lse` |
| Compare and swap | `cas` with `a`, `l`, `al` and `b`/`h` forms `Rs, Rt, [Xn\|sp]`; `casp` `Rs, Rs+1, Rt, Rt+1, [Xn\|sp]` (W or X) | the feature `lse`; `casp`'s registers two even-numbered pairs |

A writeback to the base register of a transferred register and a pair load into one register
twice are CONSTRAINED UNPREDICTABLE; GNU `as` only warns about them, and the encoder refuses
them. So are a store-exclusive whose status register is a stored register or its base (other
than `sp`) and an exclusive pair load into one register (`as` accepts both silently), and the
encoder refuses them too. A `casp` with odd or non-consecutive registers is UNDEFINED, and
refused. The Arm ARM sets no such condition on the atomic memory operations and compare and
swaps (`Rs = Rt`, `Rt = Rn`, a `casp` base inside a pair): they are well defined, and accepted.

A register offset always has its amount, `k`: Kraken prints it, `lsl #0` included
(`ldrb w0, [x1, x2, lsl #0]`), and in JSON it defaults to 0. For a byte access the encoder gives
`S = 1` for that text, as `as` does. GNU `as` encodes the spelling without an amount
(`ldrb w0, [x1, x2]`) with `S = 0`, a second encoding of the same access, which the printer
never writes (see "The decoder").

### Aliases

The Arm ARM's aliases are written as their base instructions, as in Kraken's AST (and so in the
JSON format). `objdump` prints the alias for the same word. For a width-`W` register `R`:

| Alias | Base instruction | Kraken `Operation` |
|---|---|---|
| `mov Rd, Rm` | `orr Rd, Rzr, Rm` | `ORR_s` |
| `mov Rd, sp`, `mov sp, Rn` | `add Rd, sp, #0`, `add sp, Rn, #0` | `ADD_e` |
| `mov Rd, #imm` | `movz Rd, #imm16, lsl #sh`, `movn Rd, #imm16, lsl #sh`, or `orr Rd, Rzr, #bitmask` for a value neither `movz` nor `movn` makes | `MOVZ`, `MOVN`, `ORR_i` |
| `cmp Rn, #imm` / `cmp Rn, Rm` | `subs Rzr, Rn, …` | `SUBS_e` / `SUBS_s` |
| `cmn Rn, …` | `adds Rzr, Rn, …` | `ADDS_e` / `ADDS_s` |
| `tst Rn, #imm` / `tst Rn, Rm` | `ands Rzr, Rn, …` | `ANDS_i` / `ANDS_s` |
| `neg`, `negs Rd, Rm` | `sub`, `subs Rd, Rzr, Rm` | `SUB_s`, `SUBS_s` |
| `ngc Rd, Rm` | `sbc Rd, Rzr, Rm` | `SBC` |
| `mvn Rd, Rm` | `orn Rd, Rzr, Rm` | `ORN_s` |
| `mul`, `mneg Rd, Rn, Rm` | `madd`, `msub Rd, Rn, Rm, Rzr` | `MADD`, `MSUB` |
| `smull`, `umull`, `smnegl`, `umnegl Xd, Wn, Wm` | `smaddl`, `umaddl`, `smsubl`, `umsubl Xd, Wn, Wm, xzr` | `SMADDL`, … |
| `lsl Rd, Rn, #s` | `ubfm Rd, Rn, #((W - s) mod W), #(W - 1 - s)` | `UBFM` |
| `lsr`, `asr Rd, Rn, #s` | `ubfm`, `sbfm Rd, Rn, #s, #(W - 1)` | `UBFM`, `SBFM` |
| `ror Rd, Rn, #s` | `extr Rd, Rn, Rn, #s` | `EXTR` |
| `ubfx`, `sbfx`, `bfxil Rd, Rn, #lsb, #width` | `ubfm`, `sbfm`, `bfm Rd, Rn, #lsb, #(lsb + width - 1)` | `UBFM`, `SBFM`, `BFM` |
| `ubfiz`, `sbfiz`, `bfi Rd, Rn, #lsb, #width` | `ubfm`, `sbfm`, `bfm Rd, Rn, #((W - lsb) mod W), #(width - 1)` | `UBFM`, `SBFM`, `BFM` |
| `sxtb`, `sxth Wd, Wn`; `sxtw Xd, Wn` | `sbfm Rd, Rn, #0, #7` / `#15` / `#31` (`sxtw` at 64 bits, `Rn` as `Xn`) | `SBFM` |
| `uxtb`, `uxth Wd, Wn` | `ubfm Wd, Wn, #0, #7` / `#15` | `UBFM` |
| `lsl`, `lsr`, `asr`, `ror Rd, Rn, Rm` | `lslv`, `lsrv`, `asrv`, `rorv` | `LSLV`, … |
| `cset`, `csetm Rd, cc` | `csinc`, `csinv Rd, Rzr, Rzr, !cc` | `CSINC`, `CSINV` |
| `cinc`, `cinv`, `cneg Rd, Rn, cc` | `csinc`, `csinv`, `csneg Rd, Rn, Rn, !cc` | `CSINC`, `CSINV`, `CSNEG` |
| `ret` | `ret x30` | `RET` |

`!cc` is the inverse condition (`eq` and `ne`, `cs` and `cc`, …); the condition aliases are for
conditions other than `al` and `nv`. Each row was checked as a black box: GNU `as` 2.46
assembles the base form, and `objdump` shows the alias.

### Symbolic operands

The operands that may name a label:

* **Branch and `adr` targets** are `l`, `l + k` or `l - k`, or a literal displacement `.int64 k`
  (`b #8`), which Kraken and `as` both read as relative to the instruction. No other expression
  is accepted: Kraken reads any other integer expression as an absolute address, and `as` as a
  relative one. A destination `as` resolves (a local label of the instruction's own section
  name plus `k`, or a literal displacement) stays within that section, its end included
  (`Interface.windowErrors`): past it, the branch reaches whatever `ld` places next, which no
  check of the unit sees (black box, 2.42 and 2.46: `b .Lanchor+8` at the last word of `.text`
  lands on the second instruction of the `.text.tls` placed after it). A relocated destination
  obeys the same window (`addendIssue`).
* **`adrp` targets** are `l`, `l ± k`, or `:pg_hi21:` of one. Kraken prints each as written
  (`adrp x0, .Lmsg`, `adrp x0, :pg_hi21:.Lmsg`), and `as` assembles both to the same page
  relocation. An integer `adrp` target is refused: `as` rejects it.
* **The GOT forms** (milestone 16) are exactly `adrp Xd, :got:s` (`got_entry .got s`) and a
  64-bit `ldr Xt, [Xn, :got_lo12:s]` with an unsigned offset (`got_entry_lo12 .got s`):
  `R_AARCH64_ADR_GOT_PAGE`, `Page(G(GDAT(S))) - Page(P)`, and `R_AARCH64_LD64_GOT_LO12_NC`, the
  low 12 bits of the slot's address, scaled by 8 (the slot 8-aligned). AAELF64's `GDAT(S + A)`
  is the slot of `S + A`, so the operators take no addend. A relocation operator is the whole
  operand: one inside an expression, or in any other place, is refused
  (`AArch64.relocOpIssues`). They may name any global or weak symbol, but no label or
  symbol of local binding (see "Code models on AArch64").
* **The TLS operators** (milestone 20, step 20.9; `AArch64.relocOpIssues`) are exactly these:
  `adrp Xd, :gottprel:s` and `adrp Xd, :tlsdesc:s` (`got_entry .gottprel s`, `got_entry .tlsdesc
  s`); the unsigned offset, without writeback, of a 64-bit `ldr Xt, [Xn, :gottprel_lo12:s]` or
  `ldr Xt, [Xn, :tlsdesc_lo12:s]` (`got_entry_lo12`); the immediate of `add` without `lsl #12`
  as `:tlsdesc_lo12:s` (`got_entry_lo12 .tlsdesc s`) or `:tprel_lo12_nc:s+a`
  (`tprel_lo12_nc s a`), and with it as `:tprel_hi12:s+a` (`tprel_hi12 s a`, which Kraken
  always prints with `lsl #12`). Each names a TLS object (`tlsObject`, the core's `modifierSymbolType`),
  and so does `.tlsdesccall`. A 32-bit `add` takes the `add` operators as `as` does (the same
  relocations), but no TLS sequence has one. The structural rules say only that the operators
  print as written; which accesses a program may make, in which sequences, is the code-model
  checker's ("Thread-local access").
* **`:lo12:l`** and `:lo12:(l ± k)` appear only as the immediate of `add #imm` (without
  `lsl #12`) and as the unsigned offset, without writeback, of a single load or store (`ldr`,
  `str`, their byte, halfword and signed forms, `ldrsw`) or of `prfm`. Not in pairs, `ldur`/`stur`
  or any other instruction.
* **Every other constant** (arithmetic and logical immediates, `movz`/`movk`/`movn`, offsets)
  is a literal integer (`ConstExpr.int64`; in JSON a number). The program checker refuses a
  compound expression there (`operandShape`), even one the encoder could fold: write
  `{"imm": 3}`, not `{"imm": ["add", 1, 2]}`. (The bitfield, `extr`, test-bit, `ccmp`, `brk` and
  `udf` fields are natural numbers in Kraken's AST.)

The standalone encoder (`AArch64Asm.Encode.encode`, `checkInstr`) is more permissive than the
program checker: it folds a label-free expression in an immediate or offset field with 64-bit
arithmetic, and takes `sym + k` wherever a fixup is possible; it never cancels a label
(`8 + (l - l)` is refused, as is any expression naming a label other than once, added). Data
words have their own shapes (see "The `Arch` instance").

Kraken writes compound constants in parentheses (`b (l + 4)`, `adrp x0, :pg_hi21:(d - 4)`),
which GNU `as` reads as written. No addend may be `Int64.minValue`. Names that are not
identifiers are refused in instructions (`quotedNameInInstr`; see [`ASM.md`](ASM.md), "Names").
Since the pin of step 20.4, Kraken's printer quotes such a name (`Print.symbol`), which GNU `as`
reads, and prints one holding a newline or NUL in a form GNU `as` rejects; the refusal stays.

### Features

`AArch64Asm.Feature` has three features (`Feature.all`), each with its `--features=` name and
its `Target.features` value: `pauth` (`.pauth`) enables `retaa`/`retab` (FEAT_PAuth), `lse`
(`.lse`) the atomic memory operations and the compare and swaps (FEAT_LSE), and `rcpc` (`.rcpc`)
`ldapr`, `ldaprb` and `ldaprh` (FEAT_LRCPC). `AArch64Asm.print` writes `.arch_extension NAME`
first for each enabled feature, in that order, without which `as` rejects the instructions;
without the feature the checker refuses them (`needs feature lse`). The exclusives, the
load-acquires and store-releases, `dmb` and `clrex` are Armv8.0 and need none. The hint-space instructions (`bti`, `paciasp`, `pacibsp`,
`autiasp`, `autibsp`) need no feature and no directive: they are `nop`s on a CPU without the
extension.

**Model assumption: a failed authentication.** Kraken's `retaa`/`retab` authenticates `x30` and,
unless the result is a PAC Fail exception, branches to `PAuth.branchAddr` of the result. This target,
after `branchAddr`, is the failed target below. What a failed authentication produces depends on the
level (`PAuthLevel`; each level includes the ones before it):

* **`.PAuth`** writes an error code into the result: bits 54:53 with top-byte-ignore, 62:61 without.
  `branchAddr` rewrites only the top byte, and only with top-byte-ignore, so the error code
  survives. When the range's `PAuthRange.bottomPACBit` is at most 52, the error code lies in the
  address's extension bits, and the failed target is not `PAuth.Canonical`.
* **`.PAuth2` and `.FPAC`** XOR the PAC out of the PAC field and write no error code. `.FPAC` raises
  `pac_fail` for a failed `aut*` only, not for a combined return. A failed `retaa`/`retab` therefore
  branches to `branchAddr` of the XORed address. That address is non-canonical exactly when its
  extension bits are not copies of bit 55, which is what makes the authentication fail.
* **`.FPACCombine`** raises `pac_fail` for a failed combined return too, and there is no branch.
  Kraken checks this when top-byte-ignore is off or `bottomPACBit` is below 55.

`bottomPACBit` is not checked by Kraken. It must be a value the architecture allows, which without
FEAT_PAuth2 is at most 52.

**Model assumption: PSTATE.PACM is clear (A8).** With FEAT_PAuth_LR, PSTATE.PACM set makes
`paciasp` add the PC as a second modifier and `autiasp`/`retaa` use `x16`, so a signing and an
authentication would not match. Kraken has no PACM state: its PAuth semantics are those with
PACM clear. The signed contracts therefore hold under the platform assumption that PACM is clear
at `paciasp`, `autiasp` and `retaa`. It is named in `PacReady`'s docstring, the premise every
signed contract asks, and is not a Lean hypothesis: a hypothesis over `MachineData` cannot
mention a state the model lacks, and a stand-in `Prop` would be either `True` or an
uninterpreted constant no caller could discharge. The code `Frame.function` emits relies on A8
and does not establish it (decision 45, Q2 a; milestone 21's F2):

* in the instruction stream, only the `PACM` hint (`hint #39`) sets PACM, and only for the next
  instruction; every other instruction, so every branch, call and return, clears it;
* the hint is never emitted (`Frame.function` has none), and a program cannot hold it as an
  instruction: the pinned Kraken has no `hint` instruction (no `Operation`, no syntax), and
  `Decode.decode 0xd50324ff` is `none` (`tests/A64PacCheckTests.lean`). It can only be data,
  which 21.10a's `pacIssues` refuses in every executable section, the hint's word with its own
  reason ("The PAC check"), so the code itself never sets PACM;
* an exception return, though, sets PSTATE from SPSR (`SetPSTATEFromPSR`), PACM from bit 35,
  where the platform permits it (`IsPACMEnabled`) on a FEAT_PAuth_LR processor. Necessary
  conditions at EL0, when the registers are enabled (they are not the full platform test: a
  disabled `SCTLR2_ELx` reads as zero, for example with `SCR_EL3.SCTLR2En = 0`):
  `SCTLR2_EL1.EnPACM0`, with `HCRX_EL2.PACMEn` when EL2 is enabled; at the EL0 of a VHE host
  (`HCR_EL2.{E2H, TGE} = {1, 1}`), `SCTLR2_EL2.EnPACM0`, with no `HCRX_EL2` gate. That
  needs no hint in the function, and is what A8 assumes away. Linux never sets
  `SCTLR2_EL1.EnPACM0`, and strips SPSR bit 35 from user state on `rt_sigreturn` and ptrace;
  on a VHE host the bit that matters is `SCTLR2_EL2.EnPACM0`, which a platform review must
  check as well (clearing the EL1 bit is not enough there).

The hardware takes an instruction abort at a non-canonical target. Kraken has no fetch fault. At an
address where the unit has no directive, it stutters: the state does not change, and the effect
is `.done`. At a positive-size data directive (`.word`, `.byteArray`) it rejects
(`.unimplemented`). Either way the run cannot continue from the failed target.

The abstraction gives exactly this: **a failed authentication does not continue successfully**. It
gives it only under two premises.

* **No code at the failed target.** If an instruction lies at the failed target, the model executes
  it. Neither Kraken's `WellFormedLayout` nor `A64Layout` (`AArch64Asm.Link.Lowering`) requires the
  instructions to sit at canonical addresses. The premise is that every modeled instruction lies
  at a canonical address the hardware can fetch from.
* **Successful stops exclude the failed target.** Requiring a run to terminate is not enough,
  because a stop can hold on arrival at the failed target, before any stutter. `Frame.Returned`
  checks only `pc` and `sp`, and a contract may take a return address outside its unit (as the
  recursive contract `RecContract` in `tests/A64FunctionProgressingTests.lean` does). If the
  failed target equalled such a return address, the failed return would count as a successful
  one. A contract's successful stops and postconditions must therefore exclude the failed target.

The abstraction does not give a run free of faults. A stutter is `.done`, not a rejection, so
`Safe`'s `no_reject` holds at the failed target while the hardware takes an exception there. A
proof that claims execution without a fault must show separately that the failed authentication is
unreachable.

Step 21.8a meets these obligations as follows. It relies neither on `pac_fail` nor on
`.FPACCombine`:

* It covers every level, `.PAuth` (the error code) and `.FPAC` (the XORed address of a combined
  return) among them: `Pac.failedAuth_not_canonical` (the value `autiasp` leaves) and
  `Pac.failedTarget_not_canonical` (`retaa`'s target, after `PAuth.branchAddr`).
* Its contracts require valid translation parameters, `bottomPACBit` at most 52 in both address
  ranges (`Pac.ValidRanges`, in `PacReady`).
* The failed target is never a return address or a canonical stop `pc` (`Pac.failedTarget_ne`).
  The return address is canonical because the contracts require it to be signable
  (assumption A4, `Pac.Signable`, in `PacReady`; `Pac.Signable.canonical`).
* The code-placement choice is **a contract premise**, not a layout check, and 21.8a's contracts
  need none: their runs authenticate the signature their own prologue made, with the entry's
  PAuth state (`KeysKept`) and `sp`, so the authentication succeeds (`Pac.auth_lr`) and no run
  of theirs reaches a failed authentication at all; their one successful stop is `pc = ra` after
  it. The premise that the unit's instructions are at canonical addresses belongs to the theorem
  in which a failed authentication is reachable and its target must be excluded from the unit:
  step 21.8b's `pacEpilogue_failed_outside`. `pacEpilogue_integrity` (from an arbitrary record
  value) needs no such premise: its `Guarantee` stops first at the authenticating instruction,
  and explicit determined steps describe what follows.

Step 21.8b keeps the code placement a contract premise, `Pac.CodeCanonical pa W` (every address
of the unit canonical under `pa`), rather than a layout check. Canonicity depends on the runtime
translation regime, `bottomPACBit` (from `TCR_ELx.TxSZ`), which the layout cannot know: a layout
check would need an assumed minimum VA size, a premise again. A unit laid out below
`2 ^ bottomPACBit` meets it: with `Pac.ValidRanges`, every directive address `addrOf k` up to the
unit's end below `2 ^ bottomPACBit` of the lower range (`Pac.codeCanonical_of_lt`). Under it, with
`Pac.ValidRanges` and `Pac.AuthFails`, a failed authentication that returns a value branches to no
directive's address
of the unit (`addrOf k` for every `k` up to its end; not every byte of its span:
`pacEpilogue_failed_outside`), and one that
faults (`pac_fail`, FPAC or FPACCOMBINE) has no successor (`Pac.autiasp_fail_stuck`,
`Pac.retaa_fail_stuck`).

The hardware reading of these theorems holds on platforms where the return's checks Kraken does not
model are off or met: PSTATE.PACM clear (A8), so FEAT_PAuth_LR's second modifier is unused; the
PAuth instructions not trapped to EL2 or EL3 (`HCR_EL2.API` and `SCR_EL3.API` set, which Kraken
assumes: with key A enabled, `HCR_EL2.API = 0` in a non-host EL0 guest traps `autiasp` and `retaa`
before they authenticate); entry to `autiasp` and `retaa` that passes the BTI check (on a guarded
page with `PSTATE.BTYPE` nonzero they take a Branch Target exception before authenticating, and
Kraken's PAuth model leaves the BTYPE checks out; the epilogue reaches them in sequence, with `BTYPE
= 0`); and FEAT_GCS off, or its check met. With the Guarded Control Stack on, `ret` and `retaa` also
fault when their target is not the GCS's top entry, so a tampered target faults there even when the
authentication succeeds; Kraken models no GCS. The emitted objects never mark GCS (the property
note's GCS bit is clear).

## Refusals

The checker refuses what `as` would assemble as something other than the program's value says,
what it would reject, and what the supported milestones do not cover. Each refusal is a diagnostic at the
item. The encoding oracle checks the refusals of the instruction checker (`checkInstr`) against
`as`, on its generated samples: `as` must reject each refused sample, or accept it as one of the
documented refusals below (see "Testing on AArch64"). The program checker's own refusals
(`instrIssues`, such as a compound immediate `1 + 2` the encoder would fold and `as` accepts)
are not in that comparison; `tests/A64ProgramTests.lean` checks the reason each gives.

### Forms GNU `as` silently rewrites

GNU `as` accepts these and assembles a different instruction, or other operands, without a
warning. The checker refuses each, naming the form to write instead.

| Form | What `as` assembles | Write instead |
|---|---|---|
| An unsigned offset that is not a multiple of the access size in `[0, 4095 × S]` (`ldr x0, [x1, #3]`), in a single load or store | the unscaled form, `ldur`/`stur`, when the offset is in `[-256, 255]` | `LDUR`, `STUR`, … explicitly (decision D3) |
| The same for `prfm` (`prfm pldl1keep, [x1, #3]`) | `prfum` | nothing: `prfum` is not in Kraken's AST, so this prefetch form is not supported |
| `add`, `sub`, `adds`, `subs` (and `cmp`, `cmn`) of a negative immediate | the opposite operation, shifted if need be (`add x0, x1, #-4096` is `sub x0, x1, #1, lsl #12`), when its immediate is encodable (in `[0, 4095]`, or a multiple of 4096 below `2^24` shifted) | the opposite operation, when it is encodable; otherwise the immediate needs another instruction |
| An arithmetic immediate above 4095 without `lsl #12` | the immediate shifted, `lsl #12`, when it is a multiple of 4096 below `2^24` (GNU `as` 2.42 rejects `add x0, x1, #16777216`) | the shifted form, when it is encodable; otherwise the immediate needs another instruction |
| An extended register of the wrong width (`add x0, x1, x2, uxth`, `add x0, x1, w2, uxtx`) | the other width (`w2`, `x2`) | for an X register with a 32-bit or narrower extend, its W register (the extend reads the same low bits); for a W register with `uxtx`/`sxtx`, the operands the program means (`as` would read all 64 bits of `x2`) |
| A 32-bit logical immediate below `-2^31` | its low 32 bits (as Kraken's semantics does) | the value in `[-2^31, 2^32)` |
| `:got_lo12:s` in a single load or store of fewer than 8 bytes (`str w0`, `ldr w0`, `ldrsw`, `ldrb`, `ldrh`, …) | the same `R_AARCH64_LD64_GOT_LO12_NC`, whose value is scaled by 8, in a field scaled by the access size (black box, 2.42, 2.45.1 and 2.46): an access at another offset than the GOT slot's | nothing: an access to part of the GOT slot is not supported |
| An integer expression as a branch target (`b (4 + 4)`) | a branch relative to the instruction, which Kraken reads as absolute | a label at the intended target (a literal displacement means another address than the expression does in Kraken) |

A 64-bit `str` or `prfm` with `:got_lo12:s` is refused too, but is no silent rewrite: it
accesses the GOT slot itself (see "Forms outside the supported milestones").

`movz`/`movk`/`movn` of a negative immediate is refused too; GNU `as` 2.45.1 and 2.46 reject it.

### Forms outside the supported milestones

Valid JSON and Lean values, refused by the checker, most until the milestone that supports
them:

* **Literal loads**, `ldr Rt, label` and `ldr Rt, =value` (decision D6). `as` builds a hidden
  literal pool for `=value`, after the section or at `.ltorg`, which changes the layout and the
  mapping symbols, and is out of range beyond 1 MiB. A constant pool is explicit data reached
  through `adrp` and `ldr :lo12:`, as in the feasibility proof.
* **A TLS relocation operator out of its place** in "Symbolic operands" (a `:gottprel_lo12:`
  in a store, a `:tprel_lo12_nc:` in a `movz`, a `:tprel_hi12:` without `lsl #12`, which Kraken
  prints with it), or inside an expression (an operator under
  `+`, `-`, `:lo12:` or `:pg_hi21:`). Kraken prints each operator the same wherever it is, and
  `as` rejects these places or reads them otherwise.
* **An addend around an initial-exec or descriptor operator.** Kraken's GOT-entry operators
  (`got_entry`, `got_entry_lo12`) carry none: AAELF64's `G(GTPREL(S))` and `G(GTLSDESC(S))`
  take none, though `as` accepts one, and an addend added around the operator is an operator
  inside an expression, refused as above. The local-exec operators (`tprel_hi12`,
  `tprel_lo12_nc`) carry any addend but `Int64.minValue` (`TPREL(S + A)`), which Kraken's
  printer writes as `:tprel_hi12:s+a` or `:tprel_lo12_nc:s-a`, as GNU `as` reads them.
* **The GOT modifier outside its two forms** (see "Symbolic operands"): in `add`, a store, a
  narrower or signed load, `prfm`, a pair, with writeback, the operators swapped, or with an
  addend. `as` rejects some of these and silently mis-scales others (above). A 64-bit `str` or
  `prfm` of `[Xn, :got_lo12:s]` is not mis-scaled (its offset is scaled by 8, as the
  relocation's is), so `as` and `ld` make it an access to the GOT slot itself: a store into
  the slot or a prefetch of it, not an access to `s`. That is not supported either.
  (`ldr Xt, [Xn, :got_lo12:s]` loads the slot, `s`'s address, and an access through `Xt` is to
  `s`: a different thing, not a replacement.)
* **The current instruction's address** (`before_current_instruction`,
  `after_current_instruction`): Kraken prints both as `.`.
* **`:lo12:` with `lsl #12`** (`add x0, x1, :lo12:ext, lsl #12`). This is not a silent rewrite:
  `as` keeps the shift and puts `ADD_ABS_LO12_NC`'s low 12 bits in the shifted field (with
  `ext` at `0xab4`, it links as `add x0, x1, #0xab4, lsl #12`), and Kraken shifts them by 12
  too. The form is simply not supported (no milestone plans it), and no other form computes the
  same value in one instruction.

### Forms the printer cannot render faithfully

`AArch64Asm.AArch64.instrIssues` is the printer's side of the rules: it refuses the
instructions whose printed text `as` would read as another instruction or reject, whatever its
values. That is the operand shapes of "Symbolic operands" and the forms of "Forms outside the
supported milestones", plus the addressing modes an instruction does not have (a register offset in a
pair, a pre- or post-indexed `prfm`), and a label as an immediate (Kraken prints it `#l`, which
`as` reads as an immediate). Each is a message of its own (`FormIssue.arch`). A relocation
modifier is reported beside any other issue of its operand's place: an `add` immediate
`:got_lo12:s` with `lsl #12` gets both the GOT modifier out of place and the `:lo12:` with
`lsl #12`. One form the printer cannot
render faithfully passes `instrIssues`: a W index register with `uxtx` or `sxtx`, which Kraken
prints as `[x1, w2, uxtx #3]` and `as` rejects. A register offset has no constant to inspect;
the form has no encoding, and the encoder refuses it (`unencodable: no encoding for ldr: a
64-bit index register is needed with this extend`; [`KRAKEN.md`](KRAKEN.md), P2).

One accepted form is printed as its word instead of its text: a single store-exclusive (`stxr`,
`stlxr` and their byte and halfword forms) whose status register is `wzr` and whose base is
`sp`. The Arm ARM permits it (the status register may not be the base unless the base is
`sp`), but GNU `as` 2.42 to 2.46 compare the register numbers, both 31, and warn
"unpredictable: identical base and status registers", an error under `--fatal-warnings`.
`AArch64Asm.AArch64.printInstr` writes it as `.inst 0xc81f7fe1` with Kraken's text in a comment
(`// stxr wzr, x1, [sp]`), unless the stored register is a zero register too (`stxr wzr, xzr,
[sp]`): that is a status register equal to the stored one, CONSTRAINED UNPREDICTABLE, which
the encoder refuses, and it is printed as text, which `as` refuses as well; the pairs and the other milestone-20 forms with a zero register
beside `sp` assemble silently and are printed as text. `tests/aarch64/cli.sh` checks that each
such comment's text is refused by every `as` it runs, so no word is printed needlessly.

The encoder stops at its first error, so its message is left out only where the form issues
give the same reason: an instruction refused as a whole (a literal load), an
operand constant no field takes, where the form issues judged the constant's place, and the
missing addressing mode of a pair or of `prfm`. Beside a relocation operator inside an
expression and the current instruction's address only the outer operator's place is judged
(`:lo12:` in an immediate that takes none, `:pg_hi21:` outside `adrp`), and the encoder's error
is kept beside them unless that operator is out of place: `:lo12:` of `.` with `lsl #12` gets
the current address and the `:lo12:` with `lsl #12`; without the shift, the current address
and `unsupported: :lo12:. in this field`. Any other encoder error at the same instruction is
kept (`ldp x0, x0, [x1, x2]` gets the register offset and `unencodable: ldp: loading the same
register twice is unpredictable`). Whether the values fit their fields is the encoder's (next).

### Unencodable forms

The encoder (`AArch64Asm.checkInstr`) refuses, with a message naming the field, every value
outside the ranges of "Accepted forms": immediates, shift and extend amounts, bitfield, `extr`,
test-bit, `ccmp` and `brk`/`udf` fields, misaligned or out-of-range literal displacements,
logical immediates that are not bitmasks, `ror` in an arithmetic shift, register widths the
types leave open, index shifts other than 0 and `log2 S`, and the overlapping writebacks and
pair loads. `ldr x0, [x1, #4294967304]`, `add x0, x1, x2, ror #0`, `ldr x0, [x0, #8]!` and
`ldp x0, x0, [x1]` pass `instrIssues` and are refused here.

### References `ld` links wrongly

The code-model checker refuses the references that GNU `ld` links without a diagnostic but
wrongly (black box, 2.42, 2.45.1 and 2.46). Each one has a test in `tests/A64LinkTests.lean`.
See "Code models on AArch64" for the rules.

* A direct reference to an undefined weak symbol, hidden or not. When nothing in the link defines
  it, `ld` resolves `adrp` and `PREL32` to a hidden one to a nonzero address, even under `-pie`
  and `-shared`. Under `-pie`
  it links a `PREL32` word in `.data` to a default-visibility one (and refuses `adrp` and a
  `PREL32` word in `.rodata` to one).
* A `b`/`bl` to an undefined weak symbol. If nothing in the link defines it, `ld` turns a branch
  to a hidden one into a `nop` in every link type; one to a default-visibility one becomes a
  `nop` when linked statically, and otherwise a call through a PLT entry, to address 0 when
  nothing at run time defines the name either.
* `:lo12:` on its own, or a `PREL` word in `.data`, to a preemptible name under `--pic`. `ld`
  binds it to the local definition.
* A GOT form to a name of local binding. The slot would hold the section's start. (`as` 2.46
  keeps a local function's own symbol in the relocation, where 2.42 and 2.45.1 write the section
  symbol, black box; the checker refuses the form for every local name.)
* A GOT form, from an allocated section, to a symbol of a non-allocated one. The slot holds the
  symbol's offset in its section, which is not a loaded address.
* A GOT form from a non-allocated section (`Interface.entryIssue`). GNU `ld` creates GOT slots,
  initial-exec slots and TLS descriptors only for allocated sections' relocations
  (`_bfd_elf_link_check_relocs` skips the others), so the reference has a slot only if an
  allocated reference of the link creates it. Black box, 2.46: with none, `ld` fails an assertion
  under `-shared`, `-pie` and `-no-pie`. Code in a non-allocated section is never loaded, so it
  never runs, and the theorems cover allocated sections only (`Fixup.Loaded`); the refusal is
  conservative when another reference creates the slot. The same rule refuses initial-exec and
  descriptor accesses there ("Thread-local access").
* Non-PIC, an 8-byte word in a writable section to an undefined weak symbol of default
  visibility that is not declared an object. If a shared library defines it as a function, `ld`
  resolves the word to a PLT entry that is not canonical (the executable's dynamic symbol keeps
  `st_value` 0). The word is then not 0 when the function is absent at run time, and is not
  the function's address in other modules.
* Non-PIC, an 8-byte word in a writable section to an extern function or untyped name, without
  `--assume-canonical-plt`. If the reference is `STT_FUNC`, or the shared library exports the
  name as a function, `ld` resolves the word to a canonical PLT entry, which is the function's
  address only under the canonical-PLT contract: for a protected function, the library's own
  address differs. (For an untyped reference to a name the library exports untyped, `ld` keeps
  the word a dynamic `R_AARCH64_ABS64`, the function's own address: black box.)

## The `Arch` instance

`AArch64Asm.aarch64 : Arch` has `Instr := Kraken.AArch64.Instr` and
`Const := Kraken.AArch64.ConstExpr`; `AArch64Asm.Program`, `Item` and `Section` abbreviate the
core's types over it.

| Field | AArch64 |
|---|---|
| `printInstr` | Kraken's printer, `Kraken.AArch64.Print.instr` |
| `printWord n e` | `.byte`, `.2byte`, `.4byte`, `.8byte` and the word's shape: the value, `sym`, `sym+k`, `sym-k`, `sym+k-.`, `a-b` (names quoted when needed) |
| `wordShape` | `constant` (a label-free `+`/`-` expression of integers), any width; `diff` (`a - b`), any width; `abs` (`sym ± k`) and `pcRel` (`sym ± k - .`) in 4 or 8 bytes. No relocation modifiers |
| `printCodeAlign k` | nothing for `k = 0`; `.p2align k` for `k ≤ 2`; else `.p2align 2` then `.p2alignl k, 0xd503201f` (below) |
| `maxInstrSize`, `cfiOffsetAlign`, `cfiInitialCfaOffset` | 4; 8 (the CIE's data alignment factor is `-8`); 0 (the CFA is `sp + 0` on entry) |
| `commentPrefix`, `featureAndNote` | `//`; `GNU_PROPERTY_AARCH64_FEATURE_1_AND` printed as a header and eight `.4byte` words (`AArch64.propertyNote_bytes`); `print` writes the one the checks justify (`CheckedProgram.featureAnd`, step 21.12; "The property note's bits") |
| `cfiRaStateReg` | 34 (`RA_SIGN_STATE`, toggled by `.cfi_negate_ra_state`) |
| `instrModRefs` | the symbol of each relocation modifier, with whether it is a TLS one: the GOT forms' symbols (`false`; the core then requires a symbol-table entry that is not a `tlsObject`), and the TLS operators' and `.tlsdesccall`'s (`true`; the core then requires a `tlsObject`) |
| `instrPltRefs`, `instrDiffs` | none: no `@PLT`, and no label differences in operands |

**Code alignment.** The printer cannot see the offset, which in a code section holding data
need not be a multiple of 4, so an explicit alignment to `2^k` pads in two steps:
`.p2align min(k, 2)` pads to 2 or 4 bytes with zeros (at most 3, and only after data), then,
for `k ≥ 3`, `.p2alignl k, 0xd503201f` pads with whole `nop` words (`as` rejects a
`.p2alignl` padding that is not a multiple of 4). Each step pads to the next multiple of its
alignment, so the following label lands on the next multiple of `2^k`, as the core's layout
says, for both fill modes (checked with GNU `as` 2.45.1 and 2.46 after 1 to 5 bytes of data).
The padding an instruction can run into is all `nop`s, since after an instruction the offset
is a word. The first step has no fill operand: `as` then maps its zero bytes as data (`$d`)
and starts the code mapping symbol `$x` at the first `nop` word, while with an explicit fill
(`.p2align 2,0`) it maps the zero bytes as code, and `objdump` decodes across the word
boundary. Alignment items in code are accepted at every `k` up to the core's limit
(`maxLog2Align`, 16; `alignTooLarge` beyond it) and with either fill.

**Instructions after data, and CFI.** The core's `Program.check` alone accepts programs that
`as` assembles differently from their value: an instruction after data of a size that is not a
multiple of 4 (`as` pads before it, so `adr x0, .Lend; .byte 1; nop; .Lend: ret` puts `.Lend`
at 12, not 9), and a CFI directive at an offset that is not a word (`as` rounds each CFI
advance down to a multiple of the code alignment factor, 4). `AArch64Asm.check` refuses both
(`Error.instrOffset`, `Error.cfiOffset`).

**Mapping-symbol names.** AAELF64 reserves the local symbols `$x`, `$d`, `$x.<any>` and
`$d.<any>` to mark code and data: a label `$d` before an instruction makes `objdump` show that
instruction as `.word`. `AArch64Asm.AArch64.nameErrors` refuses every label and symbol of the
form `$` plus one ASCII letter, alone or before `.` (which also covers AArch32's `$a`/`$t` and
Morello's `$c`). The core checker has no architecture hook for names, so `AArch64Asm.check` runs
it after `Program.check`.

## Layout

`AArch64Asm.Layout` lays a program out, per section *name*: GNU `as` concatenates the entries of
a program with the same name, so an entry starts where the last one of its name ended. An
instruction is 4 bytes; bytes, data words and zero fill their size; an alignment to `2^k` pads
from the section offset to the next multiple of `2^k`, with either fill (`as` pads by the same
amount, after data too: black-box `as` 2.45.1 and 2.46); labels, `.loc`, CFI, comments and
`.comm` take nothing where they are, and the local common symbols are allocated at the end of
`.bss`, each at its alignment, in `Program.commOrder` (as `as` does, black box). `as` gives a
section that holds an instruction an alignment of at least 4 (black box), so with every
instruction at a word offset of its section, every instruction is at a word address.

## Branch relaxation

GNU `as` does not relax AArch64 branches: it rejects a conditional branch whose target is out of
range ("conditional branch out of range"). `check` therefore rewrites each conditional branch to
a local label of its own section name that does not reach (`b.cond`, `cbz` and `cbnz` reach
`[-2^20, 2^20 - 4]` bytes; `tbz` and `tbnz` `[-2^15, 2^15 - 4]`) as a branch over an
unconditional `b`, which reaches ±128 MiB:

| Instruction | Relaxed |
|---|---|
| `b.cc L` | `b.!cc #8; b L` |
| `b.al L`, `b.nv L` | `b L` (both always branch; never inverted, since `!al` is `nv`) |
| `cbz r, L` / `cbnz r, L` | `cbnz r, #8; b L` / `cbz r, #8; b L` |
| `tbz r, #n, L` / `tbnz r, #n, L` | `tbnz r, #n, #8; b L` / `tbz r, #n, #8; b L` |

The `#8` is relative to the instruction, in Kraken and in `as`. A branch *reaches*
(`Layout.Candidate.reaches`) when its distance is resolved, a multiple of 4 and in range. The
relaxation is a fixpoint: starting with nothing relaxed, each round lays the program out with the
relaxed branches at their new size (8 bytes; `b.al`/`b.nv` stay 4) and relaxes every unrelaxed
one that does not reach; it stops when a round relaxes nothing. A relaxed branch stays relaxed
(`Layout.step_keeps`), so there are at most as many rounds as branches plus one, the fuel of the
structural recursion `Layout.fixFlags`. Alignment padding can shrink when a branch before it
grows, so a branch relaxed early may be longer than needed; it is still correct.

`check` returns the relaxed program, so `print` (and a later object writer) sees exactly what
was checked. What is proved:

* `Layout.relaxFlags_fixpoint`: when the iteration stops, every unrelaxed branch reaches its
  target at the final layout;
* `CheckedProgram.condBranches_reach`: every conditional branch of a checked program to a local
  label of its section name reaches it (a checked program needs no further relaxation);
* `Layout.invert_interp`: the condition's part of the rewrite's meaning (Kraken's
  `CondCode.interp` of `c.invert` is the negation of `c`'s, for `c` other than `al` and `nv`).

Not proved yet: that the branch over a branch steps, in Kraken's semantics, to the same state as
the original branch, and no test steps the two to compare. What the tests check is narrower:
`tests/aarch64/layout.sh` that `as` assembles each relaxed program with the sections at the sizes
and the labels at the offsets of our layout, and each branch and `adr` with the destination our
layout gives it; `tests/aarch64/e2e.sh` that the relaxed fixture `relax.json` (`tbz`, `b.ne`
and `cbz` across 40 KiB or 1.1 MiB), linked with C, returns what C computes for every
combination of taken and not-taken branches it tries.

**What relaxation refuses.** Relaxation inserts code, so it would move an address the program
names by an offset rather than a label. Where it does (a section name holding a relaxed branch
that grows), `check` refuses (`Error.relaxation`) a literal branch or `adr` displacement in that
section name (`b #8` over a relaxed branch would land on the `b` it becomes), and a label plus a
nonzero addend into it, in a branch, `adr`, `adrp`, `:lo12:` or a data word. One addend is
kept: slot `k` of a declared jump table (`Target.jumpTables`), exactly the word
`.Lcase_k + 4k - .` at `.LJT + 4k` in a section that is not executable: `4k` is the word's offset
in the table, so `.Lcase_k` moving with its code is what the relocation tracks. The base is
taken from the declaration, bound to the dispatch that loads it, not inferred from a nearby label. Every label moves
with its code, and every other address the program writes is a label's, so each reference
follows the label it names. The distances between labels need not stay the same: a data word
`.4byte .Lafter - .Lbefore`, with a `.p2align 4` between the labels that needs no padding
before relaxation, is 0 as given and 12 once a branch before them grows by four bytes; a
difference across a relaxed branch grows by four. `check` does not refuse such a word. A
section where nothing grows keeps both. The rule covers only the addresses written in operands and data:
an address computed at run time from a label (`adr x0, .Lsite; add x0, x0, #8; br x0`) can
move onto a different instruction when a branch after `.Lsite` grows, and `check` does not
see it. Neither the proofs nor the layout and end-to-end tests establish that relaxation keeps
such computed addresses, or the final machine state, as they were. A symbol of a literal size (`.atLabel (.bytes n)`) at a label of such a section name keeps
its extent: `n` bytes from its label ended at the end of some item in the program as given, and
the relaxed program gives the symbol the size from its label to that item's new end
(`Layout.newExtent`, applied by `Layout.expand`), so a function's size still covers its last
instruction. A size that ends inside an item, or past the section, is refused (use
`untilLabel`).

**Branch targets.** A `b.cond`, `cbz`/`cbnz`, `tbz`/`tbnz` or `adr` to a label goes to a local
label (not a global or weak symbol, against which `as` keeps a relocation) defined in a section
of the same name (`Error.branchTarget`). A branch (not `adr`) to a label of this program,
resolved or relocated, goes to a multiple of 4 in a section that holds an instruction, since the
encoding, or the linker, would drop the low bits (`Error.misalignedTarget`). `adr` reaches
`[-2^20, 2^20 - 1]` and is not relaxed; a `b`/`bl` to a local label of its own section name
reaches `[-2^27, 2^27 - 4]`, and so does the `b` a relaxed conditional branch becomes
(`Error.branchRange`). An executable section is at most 127 MiB (`Error.sectionSize`), so that
every branch within it reaches. A literal target (`b.eq #8`) is relative and range-checked by
the encoder.

## Code models on AArch64

`AArch64Asm.Program.CodeModel` holds the rules and `AArch64Asm.Interface.checkCodeModel` applies
them to the whole program. The x86-64 counterpart is `X86Asm.Program.CodeModel`. The code models
are the core's `CodeModel`: `nonPic`, a non-PIC executable (no option); `pie`, a
position-independent executable (`--pie`); and `pic`, a shared library (`--pic`). Each uses the
small address-size model. The tiny and large models are out of scope. On AArch64 every direct
sequence is PC-relative under every code model: `adrp` plus `:lo12:` within ±4 GiB, and `b`/`bl`
within ±128 MiB or through a veneer. So the code model matters only through which names are
*indirect*:

* **Preemptible** (`Symbol.preemptible`): an undefined or common symbol of default visibility,
  and under `pic` also a defined global or weak symbol of default visibility.
* **Nullable** (`Symbol.nullable`): an undefined weak symbol, of any visibility. It may resolve
  to 0.

Labels that are not in the symbol table (`.L…`), symbols of local binding, and hidden symbols
that are not weak are neither. An undefined hidden symbol that is not weak is defined in another
object of the same link, so the program may reach it directly. That object must not define it
as an `STT_GNU_IFUNC` symbol if the program reaches it by a `PREL32`, `PREL64` or `ABS32` word,
or by `adrp` under `--pie`: this is a link requirement, the user's. Black box (2.42, 2.45.1,
2.46): `ld` refuses those ("dangerous relocation: unsupported relocation" against the
`STT_GNU_IFUNC` symbol), and links `bl`, non-PIE `adrp`/`:lo12:`, `ABS64` words (writable or
not) and GOT forms to the resolved function, so a provider of that type is refused, not
mislinked. An undefined hidden *weak* symbol
stays nullable: it may resolve to 0, and the program reaches it only through its GOT slot (or a
writable 8-byte word with no addend), under every code model.

### Access sequences and the emitters

**The reference forms.** A *GOT form* is `adrp Xd, :got:s` followed by
`ldr Xt, [Xn, :got_lo12:s]`. A *direct* reference is `adrp`, a `:lo12:` operand, or a data word
(`ABS32`, `ABS64`, `PREL32`, `PREL64`). A branch is `b`/`bl` (`CALL26`, `JUMP26`). The local-only
branches (`b.cond`, `cbz`/`cbnz`, `tbz`/`tbnz`, `adr`) go only to local labels of their own
section name (see "Branch relaxation").

**The emitters** produce, for each kind of reference (`RefKind`), the sequence the rules below
accept, into any `XReg`. `CodeModel.access cm pre` chooses an address or load's `Access`
(`pageLo12` or `got`) from whether the name is indirect (`pre`, `CodeModel.indirectName`), and
`CodeModel.callAccess cm nullable` a call's `CallAccess` (`branch` or `gotCall`) from whether it
is nullable (`nullable`, `nullableName`). The two are separate types because a `bl` may go to a
local definition or through a PLT entry, so a call's access says nothing of how to take the
callee's address. The sequences are `Emit.addrSeq`, `loadSeq` and `callSeq`, and the emitters
`CodeModel.dataAddr cm pre`, `dataLoad cm pre … aligned`, `funcAddr cm pre` and
`call cm nullable … skip`:

| reference | indirect | direct |
|---|---|---|
| data or function address | `adrp Xd, :got:s; ldr Xd, [Xd, :got_lo12:s]` | `adrp Xd, s; add Xd, Xd, :lo12:s` |
| 64-bit data load (`s` present) | the GOT address, then `ldr Xd, [Xd]` | `adrp Xd, s; ldr Xd, [Xd, :lo12:s]`; for an `s` not known to be 8-aligned, the address, then `ldr Xd, [Xd]` |
| call | `bl s` (through the PLT); to a nullable name `adrp x16, :got:s; ldr x16, [x16, :got_lo12:s]; cbz x16, skip; blr x16; skip:` | `bl s` |

The direct load's `:lo12:` is scaled (`LDST64_ABS_LO12_NC`), so `s` must be at a multiple of 8
in a section guaranteed that alignment (the scaled-`:lo12:` rule below). `dataLoad` does not
decide this: the caller says it with `aligned`, and without it the load forms the address first
(`adrp`, `add`) and loads through it, which the checker accepts at any alignment. A load through
the GOT is unconditional: a nullable `s` must be known to be present, since an absent one's slot
holds 0 and the load would read address 0. To handle absence, take the address with `dataAddr`
and test it for 0 before loading.

A call to a nullable name is skipped when the name is absent (its GOT slot holds 0): the callee
is not invoked, as `ld` makes of a static `bl` to it (a `nop`), under every code model. It is
not a no-op, though: `x16` is still clobbered (0 when the call is skipped), as AAPCS64 lets any
call do. `skip` is a label the caller passes to `CodeModel.call`, and must be fresh: not a
label, symbol or section name of the program (a label that is a section name is refused), a
`.L` label not in the symbol table, and plain (`Names.isPlain`, since AArch64 operands do not
quote names). `Names.LabelGen.fresh` gives plain `.L` labels unique among its own, but does not
know the section names, which the caller must still avoid.
`tests/json/aarch64/valid/weak_call_skip.json` is that sequence, run with the symbol absent and
with it supplied by a shared library (`tests/aarch64/lib/weak_fn.s`, whose `wk` returns 42,
which the program checks). `weak_got_call.json` loads the address with `funcAddr` and branches
on it to do something else when the name is absent. `weak_call_lib.json` makes the same call
from a shared library (`--pic`, linked `-shared -z text`), run from an executable that does not
define the symbol (`tests/aarch64/lib/weak_call_absent.s`: the call is skipped) and from one
that does (`weak_call_present.s`: the library's slot reaches it).

Under `nonPic` with an opt-in, a direct sequence to a copyable or canonical-PLT name (`pre :=
false`) relies on the copy relocation or canonical PLT entry. It forces it itself only from an
allocated section, a TLS one included (`Check.forcesCopy`, `Check.forcesCanonicalPlt`; see below).
From a non-allocated section another reference of the program must force it, or the checker refuses
the sequence. `tests/A64LinkTests.lean` checks the emitted text, and that every emitter's output for
every kind of name passes `check` under the code model it was emitted for. `--pic`'s output passes
under every code model, into every register. `AArch64Asm.Link.Lowering` proves that each sequence
computes the name's binding (see "The lowering theorems" below), but that coverage is narrower than
the checker's portability: the address and load theorems (`dataAddr_correct`, `funcAddr_correct`,
`dataLoad_correct`) need the emitter's `pre` to be the model's `M.pre sym`. A GOT sequence emitted
with `pre = true` for a default-visible definition under `pic` passes the `pie` checker, but a `pie`
model that `LinkCore.Agrees` with it has `M.pre sym = false`, so the high-level theorems and the
`pie` range theorem cannot use one model for it. That sequence is covered by the GOT sequence lemmas
(`gotAddr_runs`, `gotLoad_runs`), which compute whatever the slot holds.

### The rules

The rules come from black-box probes of GNU `ld` ("What GNU `ld` does", below). Binutils 2.42,
2.45.1 and 2.46 behave identically. In the table, ✓ means accepted, ✗ refused, and "opt-in" means accepted only with
the flag named, under `nonPic` only. *Defined* is a label or symbol of this program that is not
preemptible; *hidden extern* is an undefined symbol of hidden, protected or internal visibility.

| reference | defined (`nonPic`, `pie`, `pic`) | preemptible definition (`pic`) | extern data object | extern function | untyped extern | undefined weak (any visibility) |
|---|---|---|---|---|---|---|
| GOT form | ✓ (✗ for local binding) | ✓ | ✓ | ✓ | ✓ | ✓ |
| `b`/`bl` | ✓ (not to data) | ✓ (no addend) | ✗ (data) | ✓ (no addend) | ✓ (no addend) | ✗ |
| `adrp`, `:lo12:` | ✓ | ✗ | `nonPic` with `--assume-copy-relocs`, else ✗ | `nonPic` with `--assume-canonical-plt`, else ✗ | ✗ | ✗ |
| `ABS64` in an allocated, writable section | ✓ | ✓ (dynamic) | ✓ (dynamic) | `pie`, `pic` (dynamic); `nonPic` with `--assume-canonical-plt` | `pie`, `pic` (dynamic); `nonPic` with `--assume-canonical-plt` | `pie`, `pic` (dynamic; 0 if absent; no addend); `nonPic` only for a hidden one or one declared an object |
| `ABS64` in a read-only section | `nonPic` only | ✗ | `nonPic` opt-in | `nonPic` opt-in | ✗ | ✗ |
| `ABS32` | `nonPic` only | ✗ | `nonPic` opt-in, forced by another reference | `nonPic` opt-in, forced by another reference | ✗ | ✗ |
| `PREL32`, `PREL64` | ✓ | ✗ | `nonPic` opt-in | `nonPic` opt-in | ✗ | ✗ |

The dynamic entries need a section that is allocated and writable (`Check.dynRelocOk`). In a
writable section that is not allocated an `ABS64` word is not loaded, so it can't be a dynamic
relocation, and it forces nothing. To an extern, preemptible or undefined weak name it is
refused, except under `nonPic`, opted in, to an extern data object or function that another
(allocated) reference forces a copy or canonical PLT entry of: like a word in a read-only section, it then relies on it and resolves
at link time. To a defined label or a hidden extern it is resolved at link time.

These rules hold under every code model:

* **GOT forms** may name any global or weak symbol, defined or not. A GOT form may not name a
  label or symbol of local binding: `as` writes the relocation against the section symbol plus
  an offset, and `ld` drops the offset, so the slot would silently hold the section's start.
  `ld` never relaxes a GOT load. The linked words are the `adrp` and `ldr` as written. The slot
  is filled statically, or by an `R_AARCH64_GLOB_DAT` relocation for a symbol of a shared library,
  even in a non-PIE executable. In a PIE or shared object it is filled by an
  `R_AARCH64_RELATIVE` relocation for a symbol resolved locally. `ld` does not check
  `R_AARCH64_ADR_GOT_PAGE`'s range at all: past ±4 GiB the page silently wraps. So the ±4 GiB
  page displacement of each `ADR_GOT_PAGE` is a hypothesis the user must guarantee (the range
  theorem's `RelocKind.InRange`), as for the small code model's other bounds. The checker does
  not check it.
* **No `b`/`bl` to an undefined weak symbol**, hidden ones included (Q4 of the milestone-16 plan).
  If nothing in the link defines the name, `ld` turns such a branch into a `nop` (a hidden name's in
  every link type, a default-visibility name's in a static link), and otherwise into a call through
  a PLT entry, which goes to address 0 unless a library loaded at run time defines the name. The
  rule is on the input, so it also refuses a branch to a weak name
  another object of the link defines. Load the symbol's address from its GOT slot instead, and call
  it only if it is not 0: `adrp x16, :got:w`, `ldr x16, [x16, :got_lo12:w]`, `cbz x16, 1f`,
  `blr x16`, `1:`.
* **No direct reference to an undefined weak symbol**, except an 8-byte absolute word with no
  addend in an allocated, writable section, which holds 0 when the symbol is absent. With an
  addend it would hold the addend: `ld` resolves the word to `S + A` (black box, `.8byte w+8`
  gives 8), so the checker refuses it (`nullableAddend`). Under `nonPic`
  that word must name a hidden symbol, or one declared an object: if a shared library defines
  a default-visibility one as a function, `ld` resolves the word to a PLT entry that is not
  canonical, nonzero even when the function is absent (`nullableFunctionWord`). `ld` gets the
  other forms wrong without a diagnostic. To a hidden undefined weak symbol it resolves `adrp`
  (with `add`) and `PREL32` to a nonzero address, even under `-pie` and `-shared`. Under `-pie`
  it also links a `PREL32` word to a default-visibility one.
* **No direct reference to a preemptible name**, except an 8-byte absolute word in an
  allocated, writable section (a symbolic dynamic relocation), and the opt-in
  references below. Under `nonPic` that word, to a name not declared an object, needs
  `--assume-canonical-plt` (`functionWord`): if the name is a shared library's function, `ld`
  resolves the word to a canonical PLT entry, not to a dynamic relocation, when the reference is
  `STT_FUNC` or the library exports the name `STT_FUNC`, so it relies on the canonical-PLT
  contract. The word itself then forces the entry. Black box: only for an untyped reference to
  a name the library exports untyped does `ld` keep the word a dynamic `R_AARCH64_ABS64`, which
  holds the function's own address (a call through it reaches the function). The checker does
  not tell these apart, since the provider's type is not known here, and requires the opt-in
  for both. A `function` symbol is printed `STT_FUNC` under the opt-in (`Target.typedImports`),
  so for one the word always forces the entry.
  Under `-shared`, `ld` refuses only `adrp` and `PREL` in a read-only section
  to a preemptible definition. It links `:lo12:` on its own, and `PREL` in `.data`, to the
  local definition, silently: the checker refuses them.
* **`ABS32`** is accepted only under `nonPic`. To a name that may be in a shared library, it
  must rely on a copy relocation or a canonical PLT entry that another reference forces, opted
  in. `ld` refuses the word alone, and links it to the copy or the entry when another reference
  forces one (black box: an `adrp`, a read-only `ABS64`, a `PREL32`, or for a function a
  writable `ABS64`). `ABS32` itself forces neither, so it is not in the forcing rules.
* **Under `pie` and `pic`, `ABS64`** must be in a writable section. Otherwise its dynamic
  relocation would be a text relocation, which PIE and PIC output never needs (PLAN.md, *Code
  models*).
* **Words stored in TLS data.** A writable section includes `.tdata`: an `ABS64` word there to a
  name that is not a TLS symbol is a dynamic relocation of the TLS template, which the loader
  applies before any thread copies it (black box: `-pie -z text` and `-shared -z text` link it,
  and each thread's copy holds the address). The rules on writable words above apply to it
  unchanged, and so do the forcing rules below: `.tdata` is a writable section like any other. A plain reference to a TLS symbol is refused structurally (`plainTlsReference`),
  so the TLS rules here are about where a word is stored, never about what it names.

### Copy relocations

With `--assume-copy-relocs` (`Target.assumeCopyRelocs`), under `nonPic`, a
direct reference to a copyable name may rely on `ld` resolving the name into the executable:

* a copyable name (`Symbol.copyable`) is an undefined data object (`object`) or a common
  symbol, of default visibility and not weak;
* for a shared library's object, `ld` emits `R_AARCH64_COPY`, and every module's lookup of the
  name, the libraries' GOT slots included, then reaches the executable's copy;
* the program must force the copy (`Check.forcesCopy`). From any allocated section (`.tdata`
  included), `adrp`, `PREL32` and `PREL64` force it. `:lo12:` and `ABS64` force it only from a
  read-only section. From a writable section (`Check.copyExempt`), `ld` refuses `:lo12:` on its
  own and leaves `ABS64` as a dynamic relocation. GOT forms and `ABS32` never force it. This
  differs from x86-64, where only references from read-only sections force a copy;
* a reference that does not force the copy, from any section (`.tdata` and a non-allocated
  section included), relies on a forcing reference elsewhere; `ABS32` and a writable `:lo12:`
  among them.

The forcing rules are from a black-box probe of the whole matrix: read-only code, writable code,
read-only data, writable data, `.tdata` and a non-allocated section, times `adrp`, `:lo12:` (`add`
and `ldr`) and the four data words, times a shared library's object and function, each reference
alone and beside a forcing `adrp`. Binutils 2.42, 2.45.1 and 2.46 agree on every cell.

The whole-link contract is the user's, as on x86-64 (see *Copy relocations* in
[`ASM-x86_64.md`](ASM-x86_64.md)): `ld` makes the copy, nothing in another module binds the
name to its own definition, the provider's `st_size` is the object's size, and a forcing
reference survives the link (see *Forcing references must survive the link* below). The contract
also covers alignment. `ld` chooses the alignment of the copy itself (black box), so a scaled
`:lo12:` access to a copied object (an `ldr`/`str` of 2, 4 or 8 bytes) must be at a multiple of
its size, which the provider's definition must allow. If it is not, `ld` reports an error; it
does not mislink.

### Canonical PLT entries

With `--assume-canonical-plt` (`Target.assumeCanonicalPlt`), under
`nonPic`, a direct reference to the address of an extern function may rely on `ld` giving the
function a canonical PLT entry:

* the function (`Symbol.canonicalPlt`) is an undefined `function` symbol, of default visibility
  and not weak. It is printed `STT_FUNC` (`.type f, @function`, `Target.typedImports`, under
  `nonPic` with the opt-in). Black box: for an untyped reference to a provider that exports the
  function untyped, `ld` copies the function's bytes into the executable's data
  (`R_AARCH64_COPY`) instead of making a canonical PLT entry, and a call through the address
  faults. If either the reference or the provider's export is typed, it makes the entry; the
  checker, which cannot see the provider, asks for the reference to be typed;
* `ld` makes the executable's dynamic symbol record the entry's address (`st_value` nonzero,
  `SHN_UNDEF`), which every module's lookup then reaches;
* the program must force the entry (`Check.forcesCanonicalPlt`). Any reference from an
  allocated section (`.tdata` included), writable or read-only, forces it, except a GOT form, a
  branch and `ABS32`. Unlike x86-64, a PC-relative reference alone forces the entry, and so does
  a `:lo12:` operand in a writable section, which does not force a copy;
* the entry is at a multiple of 8, so a scaled `:lo12:` access to the function plus `a` needs
  `a` a multiple of the access size (black box: `ld` refuses `ldr x0, [x0, :lo12:f+4]` and
  links `f+8`). `.plt` is aligned to 16 and its entries are 16 bytes, but 24 bytes under
  `-z force-bti` or `-z pac-plt` (black box), so only 8 holds for every link.

The contract is that of *Canonical PLT entries* in [`ASM-x86_64.md`](ASM-x86_64.md), for the
references that rely on the entry: those to a `function` symbol (printed `STT_FUNC`, so `ld`
always makes the entry), and any that another reference's forcing admits (`ABS32`, and `ABS64`
words in non-allocated sections, which force nothing themselves). The flag also admits a writable `ABS64` word to an
untyped name not declared an object (`functionWord`), which relies on no entry: if the provider
exports the name untyped, `ld` keeps the word a dynamic `R_AARCH64_ABS64`, which holds the
function's own address (black box), and if it exports it `STT_FUNC`, `ld` makes the entry and
the word holds its address, under the contract. Either way the word holds an address of the
function that every module agrees on, given the contract; since an untyped name forces no entry
(`SymInfo.cplt` is false), no other reference relies on such a word. The
fixtures `tests/json/aarch64/valid/copyreloc.json` and `canonical_plt.json` link and run each
case non-PIC (`tests/aarch64/cli.sh`). They check that the direct address is the GOT slot's, and
that a call through the canonical entry reaches `puts`. `canonical_plt_untyped.json` is linked
against a library that exports its function untyped (`tests/aarch64/lib/untyped_fn.s`): the
executable's direct address is the one the library's own GOT slot holds, and a call through it
reaches the function. Printed untyped, the import would get the function's bytes copied instead,
and the call would fault (black box). Under `--pic`, `interpose.json` is linked as a shared
library with `-z text` and run with an executable that defines its preemptible `g` too
(`tests/aarch64/lib/interposer.s`): the library's GOT load and its writable 8-byte word both
see the executable's `g`. In `canonical_plt_word.json` a writable 8-byte word is the only
reference that forces `puts`'s entry, and an `ABS32` word relies on it: both hold the GOT slot's
address, and a call through the 8-byte word reaches `puts`. Without the opt-in, or under `--pie` or
`--pic`, the checker refuses them.

### Forcing references must survive the link

Both opt-ins count a forcing reference
(`Check.forcesCopy`, `Check.forcesCanonicalPlt`) wherever it is in the program, and accept some
other references on the strength of that evidence: a direct reference that relies on the copy or the
entry without forcing it (a writable `:lo12:`, an `ABS32`, through `kindOk`), and a writable 8-byte
word whose alignment check is skipped because the name is forced (`dynWord`). For those references
only, the link must keep a forcing reference whenever it keeps them; this is part of the whole-link
contract, the user's. A section discarded by `--gc-sections` or a linker script's `/DISCARD/` takes
its forcing references with it, and `ld` may then leave such a word as a dynamic `ABS64`, at a place
the checker did not require to be 8-aligned. References that are valid without the opt-in (a GOT
load, a branch to an imported function) need no forcing reference, so if only those survive, the
forcing section may go. Keep the forcing reference in a section the link retains (the one that
relies on it, say), or link without discarding it.

### Rules that need the layout

These also apply under every code model:

* **Addends.** A relocated reference to a label of this program stays within the label's
  section, at the final layout (from its start to its end, inclusive). For a 4-byte PC-relative
  data word (`.4byte l + A - .`, `R_AARCH64_PREL32`) to a label of a section that is not
  mergeable, only `l` itself does: the word's value is a difference, whose signed 32-bit range
  `ld` checks (black box, 2.42, 2.45.1, 2.46), and a jump table's entry `.Lcase_k + 4k - .` (the
  place is `.LJT + 4k`, so `4k` cancels) has `l + A` past the end of `l`'s section when
  `.Lcase_k` is near it. An 8-byte one (`PREL64`, which `ld` does not range-check) and one to a
  mergeable section keep the bound on `l + A`. For a weak definition,
  `|A| ≤ 2^22` as well: a strong definition in another object of the link replaces it, and `as`
  writes the relocation against the symbol, not the section, so the address follows that
  definition (black box: with a weak `w` and a strong `w` elsewhere, `adrp`/`ldr
  :lo12:` to `w+8` loads the strong definition's second word). A reference to a common
  symbol, which has no label, stays within the symbol (from 0 to its size, inclusive). A
  relocated reference to another name not defined here has `|A| ≤ 2^22` (`Check.addendBound`,
  x86-64's bound). The range
  theorem's bounds are on the target with its addend (`RelocKind.InRange`). An `adrp` and a
  4-byte data word have an addend in
  `[-2^31, 2^31)`. That bound is the checker's policy, tighter than the tools: black box, `as`
  keeps a global `.4byte gx+A` for `A` up to `2^32 - 8` and refuses `2^32`, and `ld` rejects
  `adrp x0, .Lx+2^32` at `.Lx`. A 4-byte word to a local label (not in the symbol
  table, or of local binding), or to a local common symbol at its offset in `.bss`, is folded by `as` into a relocation against the section symbol,
  with the label's offset plus `A` as its addend, and `as` refuses the word unless that value is
  in `(-2^32, 2^32)` (`foldedWordIssue`). Black box, 2.42, 2.45.1 and 2.46 alike: with `.Lx` at
  `2^31 + 8` in `.bss`, `.4byte .Lx+2147483639` and `.4byte .Lx+2147483639-.` assemble, and
  `.Lx+2147483640` gives "value of 0000000100000000 too large for field of 4 bytes", for `ABS32`
  and `PREL32` alike (2-byte words behave the same at `2^16`; 8-byte words and instructions are
  not checked). To a symbol `as` keeps in the relocation, it checks only the addend against the
  field: a global label, and a local label of a mergeable section when the addend is nonzero or
  the word is PC-relative (with `.Lx` at `2^16` in `.rodata.cst8`, `.2byte .Lx+1` and
  `.2byte .Lx-.` are relocations against `.Lx`, while `.2byte .Lx` is refused). `as` 2.46 also
  keeps a defined local function's symbol (see `localfn.json` below), so for one the checker's
  bound is stricter than `as`. Offsets past `2^63`, where `as`'s 64-bit arithmetic wraps, are
  refused as a matter of policy, and the message says so. A same-section word relative to itself
  is resolved by `as`, not folded. The structural checker refuses it unless the section's size
  bound plus `|A|` is below `2^31` (`wordMayOverflow`): a word with the addend `2^31 - 1` is
  refused even in a 16-byte section. So the folded value is in range.
* **Scaled `:lo12:` accesses** (`LDST16`, `LDST32`, `LDST64_ABS_LO12_NC`: a load, store or
  `prfm` of 2, 4 or 8 bytes) to `l + a`, for a label of this program, are at a multiple of the
  access size at the final layout. The label's section must also be guaranteed that alignment
  (its largest alignment item, and 4 if it holds an instruction), since the linker refuses the
  relocation otherwise. For a common symbol, local or not, the symbol's alignment must be a
  multiple of the access size and so must `a`. `as` places a local common at a multiple of its
  alignment, at the end of `.bss`. Black box: with `.local cmn` and `.comm cmn, 8, 8`, `ld`
  refuses `ldr x1, [x1, :lo12:cmn+1]`. `ld` places a global common the same way, unless a strong
  definition in another object of the link replaces it. That definition's alignment, and its
  size, must then be at least the common's: this is a link requirement, the user's. Black box:
  with a 4-aligned replacement of an 8-aligned common, `ld` warns ("alignment 4 of normal
  symbol … is smaller than 8 used by the common definition"), and refuses the 8-byte access it
  misaligns rather than mislinking. A weak definition is similar: the address of a strong
  definition that replaces it, plus `a`, must be a multiple of the access size, a link
  requirement. The replacement's alignment alone is not enough when `a` is not a multiple of the
  size. Black box: with `w` at offset 4 of an 8-aligned section, the checker accepts
  `ldr x0, [x0, :lo12:w+4]`; an 8-aligned replacement then makes `w+4` misaligned, and `ld`
  refuses the access ("relocation truncated to fit") rather than mislinking. For a function that relies on a canonical PLT entry, `a`
  must be a multiple of the access size, since the entry is at a multiple of 8. If another
  object of the link defines the function instead, `ld` resolves the reference to that
  definition and makes no entry: that its address plus `a` is a multiple of the access size is
  then a link requirement, the user's. Black box: with the definition at 4 modulo 8, `ld` refuses
  `ldr x0, [x0, :lo12:f]` and `f+8` ("relocation truncated to fit") and links `f+4`. The alignment of a copied object, which `ld` chooses, and of another object's
  label (an undefined hidden symbol) is not known here: a misaligned access to one is the
  user's, and `ld` refuses it rather than mislinking.
* **Dynamic words are 8-aligned.** An 8-byte absolute word that may be a dynamic relocation is at a
  multiple of 8 at the final layout, in a section guaranteed an alignment of 8 (`dynWord`,
  `dynWordAlignIssue`). "May be": in an allocated section, writable or not, under `pie` and `pic`
  always (`R_AARCH64_RELATIVE` or `R_AARCH64_ABS64`); under `nonPic`, to a preemptible name (of
  default visibility, undefined or common) unless it is not nullable and the program forces a copy
  relocation or a canonical PLT entry for it (`copyForced`, `cpltForced`). The AAELF64 dynamic
  relocations need an aligned place, and `ld` emits an unaligned one without a diagnostic. Black
  box, 2.42, 2.45.1 and 2.46: `.8byte` at offset 1, 2 or 4 of an 8-aligned `.data` gives an
  unaligned `R_AARCH64_RELATIVE` (`-pie`, `-shared`) or `R_AARCH64_ABS64` (a shared library's
  object; also non-PIE). glibc under QEMU applies them correctly, but the place does not meet the
  ABI's requirement. In a non-PIE executable, the same word at offset 1 or 4 of `.data` or `.rodata`
  to a shared library's object that an `adrp` copies, or to its function (a canonical PLT entry),
  gets no dynamic relocation, and holds the address the library sees; a direct name (a local label,
  a defined non-preemptible symbol, a hidden undefined one) is resolved statically too, and so is an
  undefined hidden weak name, nullable but not preemptible: `.8byte hw` at offset 1 of `.data` gets
  no dynamic relocation and holds 0 when `hw` is absent or only a shared library defines it, and its
  address when another object does. In a section not guaranteed 8-alignment the place's alignment is
  not known, and the checker says so; the fix for either is `.p2align 3` before the word and before
  any label that names it (after the label, the label would name the padding). Both this rule and
  the scaled `:lo12:` rule rely on the final link keeping each input section's alignment, which
  `ld`'s default scripts do: a linker script that lowers it (`SUBALIGN`, say `SUBALIGN(1)` in a PIE,
  which can place an 8-aligned input section after a one-byte contribution) is outside the contract,
  the user's, and `.p2align 3` cannot help there.
* **One addend per branch target.** No two `b`/`bl` of the program that `as` leaves to the linker
  name one global symbol with different addends (`sharedVeneers`), unless they are guaranteed in
  reach (`veneerShared`). Out of reach, `ld` routes every such branch through one veneer, which goes
  to the symbol plus one of the addends, so the other branch reaches the wrong address, silently.
  Black box, 2.42, 2.45.1 and 2.46 (`tests/aarch64/veneer.sh`): `bl f` and
  `bl f+4` to a global or hidden `f` 512 MiB away both reach `f`. To a local label, written against
  its section symbol, `ld` makes a veneer per addend (and so for a local function, whose symbol `as`
  2.46 keeps). A branch to a label of its own section that is neither preemptible nor weak is in
  reach: the addend rules keep its target, addend included, in the section, which is at most 127
  MiB. A weak definition is not: a strong one in another object may replace it (black box, the same
  versions: `bl w` and `bl w+4` to a weak `w` beside them in `.text`, replaced by a strong `w` 512
  MiB away, both reach `w` through one veneer). Whether any other branch is out of reach is not
  known here, so every such pair is refused. A branch whose addend the addend rules refuse is
  reported for that alone and implicates no other branch. The check sees only this program's
  branches, so it does not rule out a conflict at the final link: one checked object may define `f`
  and branch to `f+4` from another section while another checked object branches to its import `f`,
  and if both are out of reach they share a veneer. That no two branches to one symbol across all
  the inputs of the final link, pairs split between two checked objects included, carry different
  addends where either may need a veneer is a whole-link requirement, the caller's.
* **Non-allocated sections.** From an allocated section, no `adrp`, `:lo12:`, data word, branch
  or GOT form names a label of a non-allocated one, since that section is not loaded. Black box:
  `ld` fills the GOT slot of such a symbol with its offset in the section. The checker sees only
  this program's labels: for a symbol another object of the link defines (a hidden import, or
  one reached through its GOT slot), that the definition is in an allocated section is a
  whole-link requirement, the user's.
* **What `as` folds.** Some references `as` resolves itself, without a relocation (black box): a
  difference of labels, and a word relative to itself to a label of its own section name. These
  name no weak symbol: a strong definition elsewhere would replace it, but the folded value
  keeps this one, so use a local alias. They name no symbol the code model makes preemptible.
  They name no label of a mergeable section, because `ld` may merge and move its entries after
  `as` folded the distance: `"foobar"` and `"bar"` in `.rodata.str1.1` fold to 7, and `ld` puts
  them 3 apart.
* **`b` and `bl`** do not go to a data symbol (`object`, `tlsObject`) or to a label of a
  non-executable section. One that may go through the PLT (an undefined symbol, or one
  preemptible under the code model) has no addend, since the linker would apply it to the PLT
  stub. Nor does one to a weak definition (`bRuleErrors`): `as` keeps a relocation, and another
  object's strong definition may replace it, so `b w+4` lands 4 bytes into the replacement,
  which no rule of this unit sees (past the `mrs` of a local-exec sequence the replacement
  starts, or inside a jump-table dispatch: `tlsEntryErrors` and `tableErrors` compare the
  destination with this unit's definition).

### Thread-local access

The TLS checker rules (milestone 20, step 20.9) are part of `checkCodeModel`
(`AArch64Asm.Interface.tlsErrors`, over `AArch64Asm.Program.CodeModel`'s "Thread-local access").
A TLS operator or `.tlsdesccall` (the forms of "Symbolic operands") may appear only in one of
three sequences (`AArch64.tlsSeqs`), consecutive in an assembled section but for comments (a
label or anything else breaks one), and no direct branch or `adr` may go inside one past its
first instruction, to any byte from its second instruction's first to its end
(`Interface.tlsEntryErrors`, as for the jump-table dispatches; an `adr` addresses bytes, so
`.Lq+5` is inside), and no `.loc`
may be consumed by one past its first instruction (`Interface.tlsLocErrors`: GNU `as` attaches a
pending `.loc` to the next instruction in program order, so with a sequence split across two
entries, a `.loc` ending an intervening code entry would annotate its interior; black box, 2.46,
a row at the `ldr`). The assembled
section is the entries of one name concatenated in order (`Interface.streams`), as GNU `as`
continues a section where its previous entry ended, so a sequence may span two entries (black
box, 2.46: the initial-exec sequence split after its `adrp`, with a `.tdata` entry between,
assembles to the same object as the unsplit one); errors and the note keep each item's own
position:

Each sequence is a dataflow rule (Codex's rounds 14 and 16): every instruction reads the result
the computation needs, the operand forms are fixed (64-bit, `lsl #0` on the final `add`, the
relocations' symbol and addend), and a register is free unless the dataflow, GNU `ld`'s rewriting
or the ABI ties it. The sequences GCC 15 and Clang 15 emit to take a thread-local's address, under
every TLS model, `-O0` and `-O2`, with and without `-fPIC`/`-fPIE`, are all accepted (below).

| Model | Sequence | The register equalities, and why |
|---|---|---|
| local-exec | `mrs xT, tpidr_el0; add xH, xT, :tprel_hi12:s+a, lsl #12; add xD, xH, :tprel_lo12_nc:s+a` | the first `add` reads `xT`, the second `xH` (dataflow); `xH` and `xD` free (Clang: `x8`, then `x0`); `ld` rewrites nothing |
| initial-exec | `adrp xA, :gottprel:s; ldr xA, [xA, :gottprel_lo12:s]`, with `mrs xT, tpidr_el0` before, between or after them (GCC 15 at `-O0`: first), then `add xD, xA, xT` or `add xD, xT, xA` | the `ldr`'s base is `xA` (dataflow) and so is its destination (GNU `ld` rewrites the two in an executable, register by register, to `movz`/`movk xA`); the `add` reads `xA` and `xT`; `xT` not `xA`; `xD` free |
| descriptor | `adrp x0, :tlsdesc:s; ldr x1, [x0, :tlsdesc_lo12:s]; add x0, x0, :tlsdesc_lo12:s; .tlsdesccall s; blr x1; mrs xT, tpidr_el0; add xD, x0, xT` or `add xD, xT, x0` | `x0` and `x1` fixed (the resolver's convention, and `ld` rewrites the first four by position and register); the `add` reads `x0` and `xT`; `xT` not `x0` (GCC: `x1`, Clang: `x8`); `xD` free |

**Compiler forms outside the sequences.** At `-O2`, and Clang at `-O0`, both compilers fold a
thread-local read or write's final `add` into the access, `ldr w0, [xT, xA]` or `str w0, [xT,
x0]` (GCC 15 at `-O2` with the descriptor also puts `ldp x29, x30, [sp], 16` between the `mrs`
and the load). Those are not address sequences, and are refused (`not in an initial-exec
sequence`, or a descriptor one); the backends emit the address sequence and then the access.

Both local-exec relocations carry the same symbol and addend (the error names both). Each item of
a sequence the rules refuse gets the error, and every TLS item outside a sequence gets `not in
<the sequence its operator belongs to>`. Which sequence is allowed for which name
(`Check.tlsError?`):

* no TLS reference to an undefined weak symbol, under any code model: an absent symbol has no
  thread-local storage, and GNU `ld` keeps an unrelaxed TLS descriptor for it even in an
  executable;
* local-exec only under `nonPic` and `pie`, and only to a name that is not preemptible there (a
  definition in this program, or a hidden name defined in another object of the link): a shared
  library's thread-local storage is not at a link-time offset from the thread pointer, and
  `ld -shared` accepts the relocations silently;
* initial-exec under `nonPic` and `pie`; under `pic` only with the opt-in `Target.iePic` (an API
  field, which the CLI does not set): the library then needs static TLS space in every process
  that loads it. GNU `ld` never sets `DF_STATIC_TLS` for such a library, and glibc may serve a
  `dlopen` of it from the static TLS surplus, or refuse it, so the opt-in is the user's promise
  that the library is loaded at startup (or that the surplus suffices);
* the descriptor sequence only under `pic`, to any name but an undefined weak one: in an
  executable GNU `ld` relaxes it to initial-exec or local-exec, so the linked words are not the
  sequence's (`CodeModel.kindOk` allows the descriptor kinds only under `pic` too);
* no initial-exec or descriptor access from a non-allocated section (`Interface.entryIssue`, as
  for the GOT forms): GNU `ld` makes their slots and descriptors only for allocated sections'
  relocations, and with no allocated reference to create one, `ld -shared` fails with
  `relocation truncated to fit` (black box, 2.42 and 2.46: the descriptor fixture's `lib_tv`
  moved to a non-allocated section). Local-exec needs no entry and is accepted there;
* initial-exec not to a name whose offset from the thread pointer the unit already shows to be
  at least `2^32` (`Interface.ieOverflowIssue`, from the note's lower bound `tprelBound`): in an
  executable `ld` rewrites the sequence to `movz`/`movk` of the low 32 bits, even with
  `--no-relax`, without a diagnostic (black box, 2.45.1 and 2.46: `tv` after 4 GiB of `.tbss`
  reads at `TP + 0x10`). For other names the bound is the user's (below, "Platform assumption:
  initial-exec offsets");
* no descriptor sequence for a name the unit also reaches by initial-exec
  (`Interface.descWithIeIssue`; only possible under `pic` with `iePic`): `ld -shared` then
  relaxes the descriptor to initial-exec, even with `--no-relax` (black box, 2.45.1 and 2.46: the
  descriptor's `ldr` loads the initial-exec slot, its `add` and `blr` become `nop`s), so the
  linked words are not the sequence's. The checker sees one unit only: **the user must not
  link** a descriptor access to a name and another input's initial-exec access to the same name
  into one shared library. This is the plan's shared-library exception (milestone 20, finding 8,
  revision 9.2: `ld -shared` keeps descriptors for every symbol except alongside an initial-exec
  access).

**The TLS storage** (`Interface.tlsDefErrors`) is checked at each TLS section, and at each TLS
object this program defines, at its label, whether or not the unit references it, since another
unit may (an exported definition, which that unit's checker cannot see):

* every TLS section (`SHF_TLS`) is named `.tdata`, `.tdata.*`, `.tbss` or `.tbss.*`
  (`Interface.tlsSectionName`), at its first fragment, whether or not it has labels: those are
  the names GNU `ld`'s default scripts put in the TLS segment (`ld --verbose`, 2.42 and 2.46,
  `-no-pie`, `-pie` and `-shared`; their `.gnu.linkonce.td.*`, `.gnu.linkonce.tb.*` and
  `.tcommon` are names a custom section cannot take). Any other name is either matched by an
  earlier rule and mapped outside the segment (black box, 2.42 and 2.46: an allocated TLS
  `.stub` goes in the output `.text`, which becomes TLS, and with a `.rodata` between it and
  `.tdata` the link fails) or an orphan, placed after `.tdata` in link order (black box, 2.42,
  2.45.1 and 2.46: a `NOBITS` orphan before one with contents gets the same addresses when
  writable, so their objects share storage, and gives the `PT_TLS` `p_filesz > p_memsz` when
  read-only). The structural checker gives `.tdata.*` and `.tbss.*` exactly `.tdata`'s and
  `.tbss`'s flags (`familyFlagsOk`), so every TLS section is also allocated (`ld` links a
  non-allocated one into the `PT_TLS` with no memory size: black box, 2.42 and 2.46, `p_filesz >
  p_memsz`), writable, neither mergeable nor executable, and `NOBITS` exactly when in `.tbss`,
  the segment's tail. In probes of up to three TLS sections of every type, flags and kind of
  name, under `-shared` and `-no-pie`, every link with only these names has a well-formed
  `PT_TLS`, its sections disjoint and their contents first;
* conversely, no section, TLS or not, is named `.tcommon` (`Interface.tcommonIssue`). Every
  input-section pattern the scripts place in the TLS output sections must be TLS: `.tdata` and
  `.tbss` are standard names, `.tdata.*` and `.tbss.*` get exactly their flags, and
  `.gnu.linkonce.*` is reserved, which leaves the exact name `.tcommon`, folded into the output
  `.tbss` (black box, 2.42 and 2.46: an ordinary object in a writable `NOBITS` `.tcommon` beside
  a nonempty `.tbss` is outside every `PT_LOAD` under `-no-pie`, and a `PROGBITS` one turns the
  output `.tbss` into `PROGBITS`);
* each object lies within its section's contents (`tlsExtentIssue`): black box, 2.42 and 2.46,
  an 8-byte object at a lone label in an otherwise empty `.tbss` links to `TP + 16` with no
  `PT_TLS`, so nothing is allocated. A zero-size object claims no storage, and may be at the
  section's end, but one that is referenced or not local needs its own section to have TLS
  bytes: when the linked TLS sections are all empty, `ld` emits no `PT_TLS`, so there is no
  module block for its address (black box: a descriptor for a lone zero-size `tv` under `--pic`
  returned `0x1`). Only its own section is sure to survive `--gc-sections` with the reference:
  black box, a descriptor for a local zero-size `tz` whose unit's only TLS bytes are an
  unreferenced `.tdata.support` links with `--gc-sections` to no `PT_TLS`, and returned `0x1`.
  So TLS bytes in another section of the unit, or in another input, do not count: when another
  input would supply them, the refusal is conservative (give the object's section a byte);
* no global or weak definition of a name GNU `ld` defines itself (`Interface.linkerNames`,
  `Interface.binaryInputName`, `linkerNameErrors`), at the symbol, for every symbol, TLS or not, under every code model (a
  `pic` object may be linked into an executable): `_TLS_MODULE_BASE_`, at the TLS segment's
  start, `_DYNAMIC`, at `.dynamic` in a dynamically linked output, and `__GNU_EH_FRAME_HDR`, at
  `.eh_frame_hdr` under `--eh-frame-hdr` (GCC's driver passes it to every dynamic link), which
  replace a weak definition while a strong one is a multiple definition (a strong `_DYNAMIC` is
  replaced in a non-PIE executable; black box, 2.42 and 2.46, `-no-pie`, `-pie` and `-shared`,
  with and without `--eh-frame-hdr`). The other names `ld` synthesises outside the scripts,
  `__ehdr_start`, and `__start_X` and `__stop_X` for a section `X`, keep the program's
  definition, weak or strong, in each of those links, so they are not refused here (their
  imports are, below); AArch64's `ld` never defines `_PROCEDURE_LINKAGE_TABLE_` (a definition
  is kept, and an import is an undefined reference, even with a PLT); and the
  symbols the default executable scripts (`-no-pie` and `-pie`, 2.42 and 2.46) assign
  unconditionally, `_edata`, `__bss_start`, `__bss_start__`, `_bss_end__`, `__bss_end__`,
  `__end__` and `_end`, whose assignment replaces a definition, weak or strong, silently (black
  box: a local-exec access to a TLS `_end` reads `TP + 0x18`, the script's `_end`, not the
  object at `TP + 0x10`). The `-shared` scripts only `PROVIDE` them, and the `PROVIDE` and
  `PROVIDE_HIDDEN` names (`end`, `edata`, `etext`, `__data_start`, `__tdata_start`, ...) yield
  to a definition. A local definition is the unit's own.
* no TLS reference that binds to a definition by `ld` rather than a TLS object
  (`Interface.linkerTlsIssue`), at each TLS item:
  * to a name of `linkerNames` defined here, global or weak (`ld` replaces the definition); a
    local definition is the unit's own;
  * to an import, not defined here, of a name `ld` may define itself as a non-TLS address when no
    input defines it: a name starting with `__` (`Interface.reservedNamespace`), the names of
    `linkerNames`, and those the scripts define only by `PROVIDE` or `PROVIDE_HIDDEN`
    (`Interface.providedNames`: `end`, `edata`, `etext`, `_etext`, `__etext`, `__data_start`,
    `__executable_start`, `__tdata_start`, the init, fini and preinit array bounds and
    `__rela_iplt_start`/`_end`, from the same six scripts).

    The rule asks what an import risks, by probe, not by naming convention. A TLS reference
    whose link fails is harmless; one that links to `ld`'s own non-TLS address is a silently
    wrong binary. `__` is refused as a family: `ld` makes `__start_X` and `__stop_X` for every
    section `X` with a C identifier's name (the binaries' `__start_%s`), and an initial-exec
    access to an imported hidden `__ehdr_start`, or `__start_foo`/`__stop_foo` beside a section
    `foo`, links and reads outside the TLS block (2.42 and 2.46). `_` and an uppercase letter is
    not (Codex's rounds 13 and 14: C++'s `_Z…` and Rust v0's `_R…` mangled names are ordinary
    TLS objects). Every such string of the 2.42 and 2.46 `ld` binaries (295; BFD is linked in
    statically), as an initial-exec import no input defines, beside `.tdata` and unwind data,
    under `-no-pie`, `-pie` (both `--eh-frame-hdr`) and `-shared`, statically and against a
    shared library with a PLT call, gives an undefined-reference error in the executables and an
    undefined dynamic import in the shared object, except `_GLOBAL_OFFSET_TABLE_` (reserved by
    the core), `_DYNAMIC` (it links silently in a dynamically linked `-no-pie` executable) and
    `_TLS_MODULE_BASE_`, both in `linkerNames`. Another input's non-TLS definition is an `ld`
    error ("TLS reference … mismatches non-TLS definition"), and `ld`'s only name format with a
    single leading `_` is `_binary_%s_%s`, for `-b binary` inputs. So the tables hold every
    name outside `__` that `ld` defines (`_DYNAMIC`, `_TLS_MODULE_BASE_`, `end`, `edata`,
    `etext`, `_end`, `_edata`, `_etext`, `_bss_end__`). Black box: an initial-exec access to an imported hidden
    `__ehdr_start`, or `__start_foo`/`__stop_foo` beside a section `foo`, links and reads
    outside the TLS block (2.42 and 2.46); a local-exec access to an imported `end` beside 8
    bytes of `.tdata` reads `TP + 0x18`, past the block (2.42 and 2.46), and to an imported
    `_end` beside another input's TLS `_end`, `TP + 0x20`, the script's (2.46). A definition
    here takes precedence and stays accepted; when another input defines the name, the refusal
    is conservative.

  * to a name GNU `ld` gives a raw binary input (`-b binary f`; `Interface.binaryInputName`,
    Codex's round 15), `_binary_`, the file's name with every character but an ASCII letter or
    digit made `_`, and `_start`, `_end` or `_size`, imported or defined global or weak here, and
    such a definition at the symbol too: `ld` defines them as ordinary symbols, binding a TLS
    import silently (black box, 2.42 and 2.46: a hidden initial-exec import of
    `_binary_foo_start` beside a 4-byte `.tdata` and a raw `foo` links to `TP + 20`, outside the
    block), replacing a weak definition, TLS or not, and refusing a strong one as a multiple
    definition (`-no-pie`, `-pie` and `-shared`). Of `ld`'s other input formats, `srec` and
    `ihex` carry no symbols, `verilog` is output-only, and `symbolsrec`, `tekhex` and PE COFF
    carry their own (below); `--defsym` and linker-script assignments are the link's choices.

  Non-TLS references to all these names stay accepted (C code reads `_end` and `__bss_start`).

  **Platform assumption: the link's other inputs are ELF or raw binary.** GNU `ld` refuses a TLS
  reference to a non-TLS definition in an ELF input ("TLS reference … mismatches non-TLS
  definition", 2.42 and 2.46), but not to one in a PE COFF, `tekhex` or `symbolsrec` input
  (black box, 2.42 and 2.46: a TLS import of `named` links against a PE COFF input defining it,
  and against `tekhex` and `symbolsrec` ones with `--accept-unknown-input-arch`). The checker
  cannot see those inputs' names, so linking one that defines a name this unit reaches by TLS
  is the user's to avoid.

A rule's error at an item replaces the code model's relocation-kind error there. The rules agree
with `CodeModel.kindOk` ("The link check"), so the relocations of every sequence they accept are
of kinds the code model allows, and `CheckedProgram.relocs_ok` covers them.

**The local-exec note.** Whether `TPREL(S + A)` is in `[0, 2^24)` (`TLSLE_ADD_TPREL_HI12`'s
range, which `ld` checks) depends on the whole link: where the other inputs' TLS goes, which
definition of a weak symbol wins, what `--gc-sections` drops. So `check` accepts local-exec
references unchecked for range, and `Interface.tprelNote` (`AArch64Asm.notes`, which the CLI
prints with exit 0) lists each, at its `:tprel_hi12:`, with the lower bound the unit shows for a
strong or local definition here: `max(16, a) +` the symbol's offset in its own section `+ A`,
where `a` is the alignment the program guarantees that section (its largest `.align`), since
AArch64's TLS block starts 16 bytes after the thread pointer (the TCB of variant I), GNU `ld`
places the segment's first byte at `TPREL` `max(16, p_align)` with `p_align` at least `a`, and
the section is at or after its start. The bound is exact only when the section starts the TLS
segment and nothing else raises its alignment, and the note
flags a bound of `2^24` or more as out of range if linked as written. A definition in a
mergeable section gets only `16 + A`: `ld` may merge its entries, so the input offset is not
kept (black box, the second of two equal entries of a `SHF_MERGE` `.tdata.m` linked at `TPREL`
16), but the TLS block still starts 16 bytes past the thread pointer. A weak definition (a strong
one elsewhere may replace it, at any offset) and a name not defined here have no bound, so the
note never flags an access that may be in range. The
offset is within the symbol's own section: another TLS section of the unit may be placed before
it, so a 16 MiB `.tbss.pad` before a separate `.tbss` does not raise its symbols' bounds.

The CLI fixtures `tests/json/aarch64/valid/tls_local_exec.json` and `tls_initial_exec.json` hold
the executables' sequences, linked and run under `-no-pie` and `-pie` (`ld` relaxes the
initial-exec sequence to `movz`/`movk`, which the runs check in the linked `main`);
`tls_initial_exec_mrs.json` is `tls_initial_exec.json` with the `mrs` between the `adrp` and the
`ldr`, and its runs check that `ld` rewrites the two apart (`movz x2`, then the `mrs`, then `movk
x2`, consecutive in that order, `disasmSeq`) and that `tv` reads back; `tls_initial_exec_mrs0.json`
has the `mrs` first, GCC 15's `-O0` form, and its runs check `mrs; movz; movk; add` the same way; `tls_initial_exec_ext.json` reads a `_ZN3app7counterE` (a C++ mangled name, an ordinary TLS
import) that the shared library `tests/aarch64/lib/tls_tv.s` defines, and its runs check that `ld` keeps the GOT load and the slot's dynamic
`R_AARCH64_TLS_TPREL64`; `tls_descriptor.json` is a
shared library with the descriptor sequence, run under `--pic` with `-shared` and the executable
`tests/aarch64/lib/tls_descriptor_main.s`, and refused under `nonPic`. `tls_refused.json` holds the
refusals under `nonPic`, and `tests/json/cases.json` the `--pic` ones, among them
`tls_descriptor_addend.json`, the descriptor library with an addend under its `:tlsdesc:`
(exit 4 under `--pic`, where the code model allows the descriptor). The rules' unit tests are in
`tests/A64LinkTests.lean` ("Thread-local access").

**`Tls.address` and the emitters** (milestone 20, step 20.10). `AArch64Asm.Tls`:
`Tls.address cm syms sym dst tmp iePic : Except String Access`, the address of the
thread-local `sym` in the current thread, in `dst` (`Tls.access`, when accepted: `address_ok`).
It rejects an undefined weak `sym` (no sequence yields a null address, and GNU `ld` keeps an
unrelaxed descriptor for one), and a scratch register `tmp` equal to `dst`. Otherwise the model
(`Tls.model`) is `CodeModel.tlsModel cm (CodeModel.preemptibleName cm syms sym) iePic`, the one
the rules above allow:

| | `nonPic`, `pie` | `pic` | `pic`, `iePic` |
|---|---|---|---|
| preemptible | initial-exec | descriptor | initial-exec |
| not preemptible | local-exec | descriptor | initial-exec |

AArch64 has no local-dynamic sequence: under `pic` every name goes through its descriptor. The
code is `CodeModel.tlsAddr cm pre sym dst tmp iePic`, `Emit.tlsAddrSeq` of the model. Both
return an `Emit.Marked`: the directives (`prog`) with their TLS-descriptor call markers
(`tlsdescCalls`, as in `Fragment.tlsdescCalls`), emitted only together, by `Marked.items` or as a
fragment (`Marked.toFragment`; `Tls.Access.items` and `Access.fragment`). `Emit.items` takes bare
`Code`, so no emission path drops the descriptor's `.tlsdesccall`; `prog` alone is for the
semantics (the marker has none). `Emit.items_tlsAddrSeq` and `items_descriptorSeq` state the
items, the marker immediately before the `blr x1`:

* local-exec (`Emit.localExecSeq`): `mrs Xd, tpidr_el0; add Xd, Xd, :tprel_hi12:s, lsl #12;
  add Xd, Xd, :tprel_lo12_nc:s`, clobbering `dst`. The emitter takes an addend, which the
  checker accepts only once the pin includes Kraken's `a64-tls-addend` (step 20.3b);
  `Tls.address` emits none;
* initial-exec (`Emit.initialExecSeq`): `adrp Xd, :gottprel:s; ldr Xd, [Xd, :gottprel_lo12:s];
  mrs Xtmp, tpidr_el0; add Xd, Xd, Xtmp`, clobbering `dst` and `tmp`;
* descriptor (`Emit.descriptorSeq`): `adrp x0, :tlsdesc:s; ldr x1, [x0, :tlsdesc_lo12:s];
  add x0, x0, :tlsdesc_lo12:s; .tlsdesccall s; blr x1; mrs x1, tpidr_el0; add Xd, x0, x1`,
  clobbering what the resolver's call may change (`Link.LinkModel.tlsDescClobbers`, the summary
  `TlsDescRet` uses: `x0`, `x1`, `x30` and NZCV) and `dst`; `Tls.clobbersOf` takes that summary
  itself, so whatever it declares the access declares (`clobbersOf_descriptor`). It is a call
  (`Access.isCall`): the function must have saved `x30`, and the resolver needs a 16-byte
  aligned `sp` and the stack allowance below it (**Platform assumption: the resolver's stack**,
  above).

Wherever an emitted sequence is placed in a section body, the checker reads it as the sequence
of its model, symbol and addend, over exactly its items (`AArch64.tlsSeqAt_tlsAddrSeq`,
`Tls.access_tlsSeqAt`). `tests/A64TlsTests.lean` checks the text; the model for every kind of
name under the six targets (each code model, with and without `iePic`); the refusals; that every
access, into every register and with every scratch register, passes `check` under exactly the
targets its model claims (local-exec in executables, initial-exec in executables and under
`pic` with `iePic`, the descriptor under `pic`) and is refused under the others; and that its
clobbers name exactly the registers its instructions write. The initial-exec and descriptor
accesses need an allocated section (`Interface.entryIssue`, above). That each sequence computes
the address is `AArch64Asm.Link.Tls`'s (see "The TLS lowering theorems", under "The AArch64 link
model").

### The link check

`Interface.checkLink`, stage 7 of `check`, is the code-model checker (`checkCodeModel`, above)
followed by the check of the emitted relocations (`Program.relocErrors`, in
`AArch64Asm.Link.Relocs`), at every item the first does not report. Representability is a
property of the relocations actually emitted, so the link checker adds a second check to the
code-model checker. At every item the code-model checker does not report, every emitted
relocation must be of a kind the code model allows for its symbol. The emitted relocations are
the encoder's fixups and the data words' (`itemFixups`), and the allowed kinds are
`CodeModel.kindOk`:

* for a *remote* name (indirect, and not relying on a copy or canonical PLT entry the user opted
  into and the program forces: `Program.forced`, the code-model checker's own evidence), only
  the GOT kinds, `ABS64`, `CALL26` and `JUMP26`;
* `ABS32` only under `nonPic`;
* the local-exec kinds only in an executable (`nonPic`, `pie`) and for a name that is not
  remote; the initial-exec kinds in an executable, and under `pic` with the opt-in
  `Target.iePic` (an API field, off by default); the descriptor kinds only under `pic`. The TLS
  rules of the code-model checker agree ("Thread-local access").

Every instruction must also encode, and every data word must have a modelled shape
(`AArch64.wordUnmodelled`: the words the structural checker refuses, `.2byte g` and `.4byte .`
among them), so that `itemFixups` has the item's relocations (`Error.unencoded`, which `check`
reports only when the structural and instruction checkers find nothing).

`checkLink` is stage 7 of `check`, and it assumes that stages 1 to 6 passed. Its rules are
about the references and fixups that those stages make the program's. They are not a second
structural checker. Called on its own, on a program the structural checker refuses, it may find
nothing. Three examples, each refused by `check` (`tests/A64LinkTests.lean`):

* a label difference across sections (`.2byte .Lt-.Lb`, with `.Lt` in another section), for
  which `as` emits `R_AARCH64_PREL16`;
* an `adrp` to a name that is neither defined nor declared;
* a branch to an undefined weak symbol written `w + (1 - 1)`, which `instrRefList` does not
  read but the encoder reduces to `w`.

So the guarantee is stated on a checked program, and it is about the *modelled* relocations,
`itemFixups`: the encoder's fixups of each instruction and `AArch64.wordFixup` of each data
word. `CheckedProgram.fixups_allowed` says that every one is of a kind the code model allows
for its symbol, given the forcing evidence. `CheckedProgram.encode_ok` and
`CheckedProgram.word_modelled` say that every instruction encodes and every data word has a
modelled shape, so that no item's fixups are missing from `itemFixups`. They combine
`CheckedProgram.checkLink` with stages 1 to 6 through `Program.allowed_of_relocErrors`,
`Interface.encode_ok_of_checkLink` and `Interface.word_modelled_of_checkLink`.

That `itemFixups` are the relocations GNU `as` emits is a separate assumption, and no theorem
proves it. The tests check it. For instructions, the encoding oracle compares every accepted
instance's fragment with `as`'s bytes and relocations, kind, offset and addend. That includes
`as`'s folding: `as` writes a relocation against a local label as one against its section
symbol, with the label's offset added to the addend (`adrp x0, .Ldata` is `.data + o`). The
oracle normalizes our fixup the same way before comparing, so the folding is checked rather
than assumed. For data words, `tests/json/aarch64/valid/words.json` has `ABS64`, `PREL32` and
`PREL64` words with addends, across sections, to local and global labels, and two that `as`
resolves. Its relocations, type, offset, symbol and addend, are listed once (`a64fixups` in
`tests/json/aarch64/cases.json`): `lake test` checks that they are the model's, normalized the
same way (`A64LinkTests.wordFixupFailures`), and `tests/aarch64/cli.sh` that they are `as`'s.
`valid/localfn.json` names a local function (`.type lf, @function`). Black box: `as` 2.46
keeps the symbol `lf` in those relocations (and in an `adrp`'s), where 2.42 and 2.45.1 write the
section symbol plus `lf`'s offset, as for any local label. The link resolves the two to the same
address. The case lists both (`a64fixups`, `a64fixupsFolded`), `lake test` checks both against
the model, and `cli.sh` accepts either.
The relocation types of the other CLI cases (`a64relocs`) are checked too, and the AArch64 data
oracle (step 16.8b) compares them in bulk. The kinds `kindOk` judges are unchanged by the folding, and so are the symbols' facts,
since a local label is never indirect. The guarantee does not cover the relocations `as`
generates for metadata either: the CFI directives make `.eh_frame` refer to the code
(`R_AARCH64_PREL32`), and `itemFixups` has nothing for a CFI item. That gap is listed in
STATUS.md. The rules on references as written (no `b`/`bl` to a
nullable name, the writable words under `nonPic`, the addends, the alignments) are the
code-model checker's alone. The range theorem that uses them is in "The AArch64 link model".

### The CLI fixtures

The CLI case `tests/json/aarch64/valid/abs32.json` (a 4-byte absolute word) is accepted non-PIC
and refused under `--pie` and `--pic`. `got.json` reaches `stdout` through its GOT slot, and is
linked and run non-PIC and PIE. `weak_call.json` (a `bl` to an undefined weak symbol) is refused
under every code model. `weak_call_skip.json` calls the same symbol as `CodeModel.call` does,
through its GOT slot and only if the slot is not 0, and `weak_got_call.json` tests the address
itself; both are linked and run non-PIC and PIE with the symbol absent, and `weak_call_skip.json`
also with the symbol supplied by a shared library, which it checks the call reached. The opt-in
fixtures (`copyreloc.json`, `canonical_plt.json`, `canonical_plt_word.json`,
`canonical_plt_untyped.json`) and `interpose.json` are described under "Canonical PLT entries",
and `weak_call_lib.json` under "Access sequences and the emitters".

### What GNU `ld` does

The rules above rest on black-box probes of GNU `ld` 2.42, 2.45.1 and 2.46, run in step 16.0
and in the reviews of steps 16.4 and 16.6 (`lxa-scratch/m16-probe/v3/REPORT.md` and
`lxa-scratch/m164-probe/`, outside the repository). The three versions behave the same. The
facts the rules depend on:

* **No GOT relaxation.** `ld` links a GOT load as written, in every link type, even for a hidden
  symbol defined in the link. The slot is filled statically, or by `R_AARCH64_GLOB_DAT` or
  `R_AARCH64_RELATIVE` (see "The rules").
* **Ranges.** `ld` checks `ADR_PREL_PG_HI21` exactly (`Page(S + A) - Page(P)` in
  `[-2^32, 2^32)`) and `PREL32` as signed (`[-2^31, 2^31)`), but never checks `ADR_GOT_PAGE`:
  past ±4 GiB the page silently wraps.
* **Copy relocations and canonical PLT entries come from code too.** In a non-PIE link, a
  PC-relative reference that takes an address (`adrp`, and other forms by section; not a `b`/`bl`,
  which goes through an ordinary PLT entry) makes `ld` copy a shared library's object, as on
  x86-64, or give its function a canonical PLT entry, unlike x86-64, where `leaq f(%rip)` alone
  gets an ordinary PLT entry ([`ASM-x86_64.md`](ASM-x86_64.md), "Canonical PLT entries"). Either
  side can supply the function type: `ld` makes the entry if the reference or the provider's
  export is `STT_FUNC`, and only when both are untyped (`STT_NOTYPE`) does it copy the function's
  bytes into data instead (`R_AARCH64_COPY`), so that a call through the address faults (black
  box, 2.42, 2.45.1 and 2.46). The checker cannot see the provider, so it asks for a typed
  reference (see "Canonical PLT entries"). Under `-pie` and `-shared`, `ld`
  refuses `adrp` to such a name instead (see "What `ld` refuses"). The forcing rules are under
  "Copy relocations" and "Canonical PLT entries".
* **What `ld` refuses.** Under `-pie` and `-shared`, `ld` refuses `adrp` to a name that may bind
  externally ("recompile with -fPIC"), an `ABS32` word in loaded data (the link oracle's case is a
  `.4byte` in `.data`; an `ABS32` in a non-allocated section, such as a DWARF section offset to
  `.debug_line`, is a link-time offset, not a loaded address), and, under `-z text`, an `ABS64`
  word in an allocated read-only section that needs a dynamic relocation (a text relocation; a
  word in a non-allocated section is resolved at link time). Under `-pie` that includes `adrp` to
  a default-visibility undefined weak name, and `ld` also refuses a `PREL32` word in `.rodata` to
  one. A misaligned scaled `:lo12:` access is a link error, not a mislink. The checker's rule is
  broader than `ld`'s `ABS32` refusal: it accepts `ABS32` only under `nonPic`, in any section.
* **What `ld` links wrongly, without a diagnostic.** These are the references the checker
  refuses (see "References `ld` links wrongly"). To a weak symbol that stays undefined (nothing in
  the link defines it; the checker's rules are on the input's undefined weak names, whether or
  not another object defines them): if it is hidden, in every link type, `adrp` and
  `PREL32` resolve to a nonzero address, and a `b`/`bl` becomes a `nop`. If it has default
  visibility: `adrp` and `PREL32` resolve to a nonzero address in a non-PIE link,
  and under `-pie` a `PREL32` word in `.data` does too; a `b`/`bl` becomes a `nop` in a static
  link, and otherwise goes through a PLT entry, whose `JUMP_SLOT` the loader resolves to address
  0 when nothing defines the name. Further, `:lo12:` alone and `PREL` words in `.data` to a
  preemptible definition under `-shared` (bound to the local definition), and a GOT form to a
  local label (the slot holds the section's start). `ld` also emits an unaligned dynamic
  relocation without a diagnostic (see "Dynamic words are 8-aligned" under "Rules that need the
  layout").
* **Veneers.** In the probes, an out-of-reach `bl` went through a veneer that writes only `x16`
  (`adrp x16`, `add x16`, `br x16`). The branch targets the veneer's entry, and the veneer
  applies the addend. Two out-of-reach branches to one global or hidden symbol with different
  addends share one veneer (see "One addend per branch target" under "Rules that need the
  layout"). The rules and the lowering theorems allow a veneer to change `x16`, `x17` and the
  flags, as AAPCS64 does.

`tests/aarch64/link-oracle.sh` asserts cases of the GOT, range, forcing, refusal and
silent-mislink facts above on every run (see "Testing on AArch64": its `ld` facts, negatives,
copy and canonical-PLT cases and range edges), and `tests/aarch64/veneer.sh` and the link
oracle's veneer sample assert cases of the veneer facts. A change in `ld`'s behaviour in a case
they assert fails CI rather than silently invalidating a rule; one elsewhere does not. Not every
fact is asserted in every link type or form: for example, that a hidden definition's GOT load is
not relaxed is checked in non-PIE and PIE links only, and a dynamic `bl` to an undefined weak
name by its PLT destination and `JUMP_SLOT`, not by running it to address 0. The alignment facts
(a misaligned scaled `:lo12:` access, an unaligned dynamic word) were probed but are not
asserted in CI.

## The AArch64 link model

The link model states what linking and loading decide, so that the relocation ranges and the
code models' sequences can be proved against it rather than against a linker (PLAN.md, *Link
model*). It has four parts, each below:

* the model itself, the core's `LinkCore` over AArch64's definitions (`AArch64Asm.Link.Model`);
* the small model and the per-relocation bounds (`AArch64Asm.Link.Range`);
* the range theorem: under its premises, every modelled relocation (`itemFixups`) of a checked
  program that `as` does not resolve, in an allocated section (`Fixup.Loaded`), resolves and fits
  its field (`AArch64Asm.Link.Range`, `AArch64Asm.Link.Relocs`, `CheckedProgram.relocs_ok`); the
  relocations `as` generates for `.eh_frame` are outside it;
* the lowering theorems: every sequence the emitters produce computes the binding, under the
  call-resolution assumption `Veneer` for calls (`AArch64Asm.Link.Lowering`).

All of it is arithmetic and Kraken semantics relative to the model. That the model's addresses
are the linked image's is a separate, unformalised assumption (see "The range theorem").

### The model

**The link model** (`AArch64Asm.Link.Model`) is the core's `LinkCore` (bindings, preemption,
interposition, `inUnit`, the GOT and PLT slots; `docs/ASM.md`, "Link model") over AArch64's
definitions (`Link.Def`: an address and the core's thread-local data, `TlsDef`), with the
thread-local slots: `Link.LinkModel` extends `LinkCore Def Def.addr` with `gottprel`, each
symbol's initial-exec GOT slot (`G(GTPREL(S))`), and `tlsdesc`, its descriptor
(`G(GTLSDESC(S))`). `LinkModel.tprel l` is the selected definition's offset from the thread
pointer, present exactly for a definition in static TLS. A thread's TLS state is the core's
`ThreadTls` (its thread pointer, `tpidr_el0`, and each module's block), well formed
(`ThreadTls.Wf`) when `th.block (module l) + dtpoff l = th.tp + o` for every definition with
`tprel l = some o`; `LinkCore.tlsAddr M th l` is a symbol's address in the thread. The loader
assumptions for TLS are `GotTprelFilled` (the slot `gottprel l` holds the offset) and
`TlsDescFilled` (the descriptor `tlsdesc l` holds the resolver function and its argument), and
the descriptor call's entry premise is `TlsDescEntry`: at the resolver function's entry, `x0`
holds the descriptor's address, `x30` the return address, which is 4-aligned so that A64 can
resume there, and the state is ready for the call
(`TlsDescReady`, the state the sequence starts from): `sp` is 16-byte aligned, `tpidr_el0` is the
thread pointer, the thread's TLS state is well formed (`ThreadTls.Wf`: a current block at the
wrong base would make a static resolver's correct return contradict `TlsDescRet`), the thread's
blocks are those of the current module instances (`ThreadTls.Current`: each block
carries its instance's generation, `TlsDef.gen`, so a stale block for a reused module id does not
count), the symbol has a TLS binding (`TlsDescBinding`: a module and an offset in its block, and
one instance for every definition in that module, so that the resolver can always return its
address), the resolver function is 4-aligned, as every A64 fetch address must be, and the
descriptor, the reserved stack and the caller's frame lie outside the loader's
memory `Lp`, address by address (`Outside`). `Lp` is a parameter of the call: one opaque region,
whose internals are not modelled. The descriptor resolver's callee contract is `TlsDescRet`: it
returns to the return address with the symbol's offset from the thread pointer in `x0`. It may
allocate the accessed module's block in the thread and drop the blocks of unloaded modules
(`ThreadTls.Extends` on the model's modules, `LinkCore.Loaded`: no block of the model's modules
moves, changes instance or disappears). It preserves the descriptor, the stack beyond the
allowance and the caller's frame, and may change the loader's memory in any way within `Lp`
(`LoaderMem Lp`): outside `Lp`, every UNKNOWN byte and, outside the stack allowance too
(`InReserve`), every known byte is as at entry, address by address, whatever `R'` fixes; and no
byte is both (`MemApart`). Like every callee, it may change the flags and clear the exclusive
monitor (`tlsDescClobbers`). **It promises the address, not the memory there**: a continuation that
dereferences the address needs its own premise owning the variable's bytes, as for static TLS.
It can always be met: every entry state has a return it allows (`tlsDescRet_of_entry`), and
`tlsDescRet_exists` gives one with the block allocated and the loader's memory changed.

**The TLS lowering theorems** (`AArch64Asm.Link.Tls`). Local-exec and initial-exec are linked
fragments (`localExec`, `initialExec`: `Linked` over the thread, `ThreadTls`): from a well-formed
thread whose pointer is `tpidr_el0` and a symbol in static TLS, the block ends with the symbol's
address in that thread plus the addend in `dst` (the addend is 0 for initial-exec and for
`Tls.address`), memory unchanged and only the registers written changed, linked against any
resolver that agrees with the model on the block's references. Static eligibility is not enough
on its own: local-exec also needs the offset plus the addend, `TPREL(S) + A`, in `[0, 2^24)`, the
range of `TLSLE_ADD_TPREL_HI12`. That bound is a link-time requirement and a premise of the
theorem, not something checker acceptance guarantees: whether it holds depends on the whole link,
and `check` accepts every local-exec reference, at most noting it (`Interface.tprelNote`, which
leaves the final offset unchecked). Initial-exec needs the symbol's GOT
slot filled with its offset (`GotTprelFilled`). The descriptor call is stated at its call boundary
(`generalDynamic_runs`, for a unit whose instructions are 4-aligned, so the return address is):
from a state ready for the call, the run reaches the resolver with
`TlsDescEntry` holding, and from every return the resolver's contract allows, the rest reaches the
end with the symbol's address, in the thread the resolver returns in, in `dst`. The same runs hold
on the linked image (`localExec_linked`, `initialExec_linked`, `generalDynamic_linked_runs`,
`address_linked_correct`): where the image holds the sequence's words resolved under the link's
symbol map (`LinkModel.symMap`, the model's TLS tables) and decoded back (`Resolved`), the decoded
instructions run as the symbolic ones, in the AArch64 layout (`A64Layout`: 4 bytes per instruction, each at a multiple of 4, so the
descriptor call's return address is the sequence's start plus 16).
`address_linked_correct_of_relocs` and `generalDynamic_linked_runs_of_relocs` derive `Resolved`
(`resolved_of_relocs`) from the range theorem's premises at each fixup (the model's target, the
kind's range and its `:lo12:` alignment) and the premise that the image's words there are the
model-resolved words. That premise is stated on the image's bytes (`ImageMatch`): at each
instruction's place, the fragment resolves under the link's symbol map, to exactly the word the
image holds there, and `W` holds that word's decode. A lookup that fails fails the match, whatever
the image holds. The match gives `Resolved`, so the public forms, `address_linked_correct_of_image`
and `generalDynamic_linked_runs_of_image`, take it and nothing else about the image. The sequences GNU `ld` relaxes in an executable are
other words, so their images do not meet it, and they are not covered.

**Platform assumption: the loader's memory on glibc.** `Lp` is a set of bytes, not of blocks. It
must cover every byte that the TLS descriptor resolver and its callees may write, other than the
stack below `sp`. The callees include `_dl_tlsdesc_dynamic`, `__tls_get_addr`'s slow path,
`_dl_update_slotinfo`, `malloc` (with `tcache_init`) and `free`. The bytes covered are:
- the thread's TCB;
- its DTV (the DTV pointer in the TCB, `dtv[0].counter` and every entry) and any DTV it replaces;
- the bytes of the TLS blocks it allocates, initialises or frees (those of modules loaded since
  the thread last updated, and of unloaded modules);
- runtime-private TLS variables that it or its callees write, even in a block that is already
  current, such as libc's allocator state (glibc 2.39's `tcache`, which `tcache_init` sets on the
  thread's first `malloc`);
- the allocator's metadata and free memory;
- the loader's own data (the slot-info list, its lock and generation counter).

The bytes of current blocks that the caller owns, its own TLS variables, are not written. So they
may lie outside `Lp`, in the caller's frame, as `TlsDescEntry` requires of them.

**Platform assumption: initial-exec offsets.** An initial-exec access linked into an executable
(`nonPic`, `pie`, or `pic` code an executable includes) needs the selected definition's final
`TPREL(S)` to be in `[0, 2^32)`. GNU `ld` relaxes the sequence there to `movz xA, #hi, lsl #16;
movk xA, #lo`, which holds the offset's low 32 bits, even with `--no-relax`, and does not
diagnose a larger one (black box, 2.45.1 and 2.46: `TPREL` `0x100000010` becomes `0x10`). The
checker refuses an access whose offset it already shows to be at least `2^32` (a strong or local
definition in this unit, at `max(16, a) +` its offset in its section, where `a` is the section's
alignment: black box, 2.42 and 2.46, an object at `2^32 - 32` of a 64-aligned `.tbss` links to
`TP + 0x20`; `Interface.ieOverflowIssue`). That bound counts only the symbol's own section.
Everything else that raises the final `TPREL` is the user's, under this assumption: the
alignment of other TLS sections (`ld` places the segment's first byte at `TPREL`
`max(16, p_align)`, and a 64-aligned `.tbss.aligned` of this unit or another input raises
`p_align`), the TLS sections placed before the symbol's, from this unit or other inputs, and
which of them `--gc-sections` keeps; and for a name not defined here, or weak, the whole offset.
The checker cannot bound these from one unit, so it refuses only what it knows overflows. In a
shared library, where
`ld` keeps the GOT load, the slot holds the full 64-bit offset.

**Platform assumption: the resolver's stack.** The resolver's writes below the entry `sp` (its
register spills and frames) are not in `Lp`. `Kraken.Stack.Reserve n` covers them separately: the
`n` bytes below `sp`, which the contract owns with their contents unconstrained, and which
`TlsDescEntry` keeps outside `Lp`. `n` is a parameter of the contract. The allowance documented
for glibc is **4096 bytes**. It is an assumption, not a proved bound. It rests on 20.0's
measurement, a maximum of 1200 bytes changed below `sp` under glibc 2.39 on the hosted N2 (1192
under 2.43, 1184 under 2.42), for a module in dynamic TLS. Bytes changed are a lower bound on bytes
touched, so the allowance is about 3.4 times a lower bound. The TLS harness (step 20.12, "Testing
on AArch64") measures it on every configuration it runs, and fails above the allowance: 1200
bytes under glibc 2.42 and 1208 under 2.43 (QEMU) for a `dlopen`ed module, the accessor's
16-byte frame included, and only that frame for a module in static TLS.

`LinkModel.resolver` is Kraken's AArch64
`SymbolResolver` (`:got:` from `got`, `:gottprel:` from `gottprel`, `:tlsdesc:` from `tlsdesc`,
`:tprel_hi12:`/`:tprel_lo12_nc:` from `tprel`),
`symValue` and `gotValue` are the values a static linker uses for `S`, and `GotFilled` is the
loader assumption that a slot holds its binding (or `ld` filled it statically: GNU `ld` does not
relax GOT loads). The lowering theorems (`AArch64Asm.Link.Lowering`) use them.

From the core (`docs/ASM.md`, "Link model"): `pre` agrees with the program's symbol table
(`LinkCore.Agrees`: `pre l` is `CodeModel.indirectName`). A name is `remote` (`LinkCore.remote`)
when it is indirect and not `inUnit`, so it may bind outside the link unit. In a well-formed
model, a name that is not `remote` binds to the unit's own definition
(`LinkCore.Wf.bind_of_not_remote`), and an `inUnit` name binds to its definition in the link
unit, `M.bind l = M.defAddr l` (`Wf.bind_inUnit`): for example a definition in another object
or archive member, the executable's allocation of a common symbol, a copy relocation's copy or a
canonical PLT entry. Nothing is said of where a `remote` name binds. AArch64 adds:

* `LinkModel.absValue null l`, `S` for an `ABS64` word: the binding, or 0 for a nullable name
  nothing binds (AAELF64, *Weak references*), distinct from a lookup the model lacks;
* `LinkModel.addrValue null l`, the same as an address, what the lowering theorems compute
  (`absValue_eq_addrValue`, and `addrValue_of_not_null`: for a name that is not nullable, the
  binding);
* `Link.ImageFacts`, a fact about the linked image that the model, one address per name, does
  not carry: whether the definition that wins the link is in a mergeable section (`merged`),
  which `LinkModel.Faithful` uses (see "The range theorem").

### The small model and the per-relocation bounds

PLAN.md's *Code models* states each relocation's own bound separately, addend included, rather
than deriving them all from one span. So the model's part about the whole link,
`LinkModel.SmallModel M`, has a single field, and everything else is a bound per fixup,
`RelocKind.InRange`, which the range theorem takes as a premise:

| `SmallModel` field | Statement | Why |
|---|---|---|
| `gotAlign` | every GOT slot `M.got l` is a multiple of 8 | ELF64's GOT is an array of 8-byte words; `LD64_GOT_LO12_NC` scales its offset by 8 |

The GOT kinds' addend is 0 (`Encode.encode_addendZero`; AAELF64's `GDAT(S)` has none), so with
`gotAlign`, `LD64_GOT_LO12_NC`'s scaled offset fits. The bounds per fixup:

* **Per relocation** (`RelocKind.InRange` of the target `S + A`, addend included, and the place
  `P`): for the page kinds `-2^32 ≤ Page(S + A) - Page(P) < 2^32`, AAELF64's range, so (a page
  displacement being a multiple of 4096) from `-2^32` to `2^32 - 4096`; for `PREL32` `-2^31 ≤ S + A - P < 2^31`; for `ABS32` `-2^31 ≤ S + A < 2^32`; for the
  kinds with no overflow check (`ABS64`, `PREL64`, the `:lo12:` kinds) nothing; for the branches and
  `adr` the kind's reach and, for the branches, a multiple of 4, which depends only on the branch's
  target and place. No binding is padded by another fixup's addend, and no window is imposed. For
  the page kinds, a sufficient condition is a 4 GiB window `[lo, lo + 2^32)`, with `lo` a multiple
  of 4096, that holds both the place `P` and the target `S + A`, addend included
  (`RelocKind.inRange_page_of_window`); for `ADR_GOT_PAGE` the target is the GOT slot, not the
  binding. The text, data and GOT of the link unit fitting in 4 GiB is not enough on its own: an
  allowed addend to the end of a section can put `S + A` at the window's excluded upper end.
  No bound is imposed on bindings or addends as such.
* **`ADR_GOT_PAGE`'s range is an unchecked hypothesis.** GNU `ld` checks `ADR_PREL_PG_HI21`'s
  range but never `ADR_GOT_PAGE`'s (black box, 2.42, 2.45.1 and 2.46: past ±4 GiB the page
  silently wraps, as the link oracle's `got-fwd-over` case in `tests/A64LinkSample.lean` shows).
  The link unit's size does not guarantee it: two addresses less than 4 GiB apart can have pages
  4 GiB apart. It is an obligation on the final layout: the page displacement from the `adrp` to
  the GOT slot it names fits, in `[-2^32, 2^32)` (a displacement of exactly `-2^32` is valid). A
  4 GiB window at a page boundary that holds both is one sufficient way to establish it
  (`RelocKind.inRange_page_of_window`); no such window holds a pair `-2^32` apart.

`RelocKind.InRange k t p` is `RelocKind.Fits k (RelocKind.value k t p)`, a bound on the linker's
64-bit value, kind by kind:

| Kinds | `Fits` of the value |
|---|---|
| `ADR_PREL_PG_HI21`, `ADR_GOT_PAGE`, `TLSIE_ADR_GOTTPREL_PAGE21`, `TLSDESC_ADR_PAGE21` | `Page(S + A) - Page(P)` in `[-2^32, 2^32)` |
| `CALL26`, `JUMP26` | `T - P` in `[-2^27, 2^27)` and a multiple of 4, for the site's target `T` (see "Branches through a veneer" below) |
| `CONDBR19` | `S + A - P` in `[-2^20, 2^20)` and a multiple of 4 |
| `TSTBR14` | `S + A - P` in `[-2^15, 2^15)` and a multiple of 4 |
| `ADR_PREL_LO21` | `S + A - P` in `[-2^20, 2^20)` |
| `PREL32` | `S + A - P` in `[-2^31, 2^31)` |
| `ABS32` | `S + A` in `[-2^31, 2^32)` |
| `TLSLE_ADD_TPREL_HI12` | `TPREL(S) + A` in `[0, 2^24)` |
| `ABS64`, `PREL64`, the `:lo12:` kinds, `LD64_GOT_LO12_NC`, the TLS `:lo12:` kinds, `TLSDESC_CALL` | none (`RelocKind.checked` is false: the low bits are written, whatever the value; the call marker writes nothing) |

`Fits` is the range only. `RelocKind.apply` also needs the alignment the field's scale implies (a
scaled `:lo12:` target a multiple of the access size), which the range theorem takes separately.
The `#guard`s of `tests/A64LinkTests.lean` evaluate `InRange` at both ends of every bounded kind's
range and just past them, and `apply` at selected values: both ends for some kinds, only one for
`CONDBR19` (the upper) and `TSTBR14` (the lower), and 0 rather than the lower end for `ABS32`.

### The range theorem

**The range theorem** (`AArch64Asm.Link.Range`, `Fixup.value_ok`; for the program,
`Program.relocs_ok` and `CheckedProgram.relocs_ok`) says that every emitted relocation that `as`
does not resolve has a kind `CodeModel.kindOk` allows for its name and resolves to the linker's
value (`RelocKind.value`: the exact value `RelocKind.exact`, `Page(S + A) - Page(P)`, `S + A - P` or
`S + A`, modulo `2^64`), and that `RelocKind.apply` takes it (the range, the scale and the alignment
of the field hold) and writes it: every field of the kind (`RelocKind.fields`: a branch's immediate,
`adr`'s and `adrp`'s `immlo` and `immhi`, a `:lo12:` kind's scaled `imm12`, a data word's 64 or 32
bits) holds the low bits of its part of the value in the patched word (`RelocKind.Writes`), proved
from `packField` (`packField_ok`: the field holds the quotient's low bits, and the bits above it are
kept, so `adr`'s and `adrp`'s second field leaves the first). The range tests are on that 64-bit
value (`RelocKind.InRange` is `RelocKind.Fits` of `RelocKind.value`), so an address given unsigned
or signed is the same address. The kinds with no overflow check (`RelocKind.checked`: `ABS64`,
`PREL64` and the `:lo12:` kinds) write its low bits, whatever it is. It is pure arithmetic, under
every code model, with `S` from `LinkModel.relocSym`: the binding, the GOT slot for the GOT kinds,
for `CALL26`/`JUMP26` the branch's target less the addend, and for the TLS kinds the selected
definition's `TPREL`, its initial-exec slot or its descriptor, whose alignment
(`SmallModel.gottprelAlign`, `tlsdescAlign`) gives the scaled `ldr` forms theirs; the TLS
arithmetic is also proved against supplied tables:
`RelocKind.apply_ok`, `Fixup.valueWith_ok`, `Fixup.withLink_tprel_value_ok` (the local-exec
kinds: the value of `TPREL(S) + A`, `T l + A`, for every `T`) and
`Fixup.withLink_indirect_value_ok` (the initial-exec and descriptor kinds: the value of the
unadjusted entry `I l` or `D l`, for a fixup with addend 0, which these kinds require), each
for every table whose entry satisfies the kind's check. Its hypotheses are stated per
relocation where they can be (PLAN.md, *Code models*):

* **Arithmetic relative to the model, plus an unformalised image assumption.** The theorems
  are arithmetic on the link model, at the caller's place `pc` and branch targets `T`. They do
  not guarantee the linked image's values.
  - **The image assumption** (separate, not formalised, since the linked image is not in Lean):
    the model's values (`M.bind`, `M.got`, `M.defAddr`, for the definition that wins the link)
    and `pc` are the linked image's run-time addresses, and each PC-relative fixup's static
    displacement is its run-time one (place and target move by the same load bias). A necessary
    condition of the last under `--pie` or `--pic`: a PC-relative target other than a GOT slot is
    not an absolute `SHN_ABS` symbol, nor defined in a non-allocated section. For a fixup in
    `.tdata`, `pc` is the address of the mapped TLS template (its initialization image), not of a
    thread's copy: `ld` computes the displacement from the template, and each thread gets the same
    bytes at another address, so the theorem does not decode a thread-relative pointer. The
    binding of an untyped import under `--assume-canonical-plt` is part of the assumption too:
    `ld` gives an `ABS64` word to it the canonical PLT entry's address (bound in the executable)
    when the providing library exports the name as a function, and leaves a dynamic
    `R_AARCH64_ABS64` (remote) when it exports it untyped; the provider's type is not known here,
    and such a word is not forcing evidence (the reference is not `STT_FUNC`). The whole-link
    requirements of "Code models on AArch64" are part of it too, since a model of the link
    relies on them: forcing references survive the link wherever references accepted on their
    evidence do (else the opt-ins' binding, and the static resolution of a forced word, fail); no
    two branches to one symbol across the link's inputs carry different addends where either may
    need a veneer (else the branch target `T` is no one branch's); and the link keeps each input
    section's alignment (no lowering `SUBALIGN`; else `LinkModel.Placed` and the dynamic word's
    alignment fail). No premise of the
    theorems implies the assumption: a model can meet them all and give a name the wrong address.
    It is tested empirically against GNU `ld` as a black box: `tests/aarch64/veneer.sh` (where a
    branch lands, at a veneer or a PLT entry, and where the veneer goes, but not where the PLT
    entry goes), and the AArch64 link oracle
    (`tests/aarch64/link-oracle.sh`, 16.9), which runs linked code-model samples, compares each
    result with C's and inspects selected ELF fields. That is evidence for selected behaviours
    the assumption relies on, not a direct test of it: the oracle builds no `LinkModel` and does
    not compare the model's per-site addresses and displacements with the image.
  - **The decidable link facts at the fixup** (`LinkModel.Faithful`, `hfaith`, against the model
    and the image facts the caller supplies, `Link.ImageFacts`), each about the fixup being proved
    only:
    - the opt-ins' contracts (below); `kindOk` is derived from them;
    - a nonzero addend is only to a name whose winning definition is not in a mergeable section
      (`ImageFacts.merged`). The model adds the addend to the name's address, but `ld` may merge
      the entry the addend reaches (`.Lx+8`, the next entry of `.rodata.cst8`) independently of
      the name's (gABI, `SHF_MERGE`; with a nonzero addend `as` keeps the name in the
      relocation). It is about the definition that wins, which may be another object's: a weak
      label of the program in `.rodata` that a strong definition in `.rodata.cst8` replaces.

  The program-side facts are separate premises: what the checker guarantees, and where the
  run-time reading applies (`Fixup.Loaded`, below).
* **Load-time values, not static patches.** `S` is the binding at run time (`symValue`), so for
  an `ABS64` data word `ld` leaves to the loader (an `R_AARCH64_ABS64` against a preemptible
  name, or an `R_AARCH64_RELATIVE` for a local one, in a PIE or shared object) the theorem's
  `S + A` is the value the word holds after loading, not the bytes `ld` writes in the file (the
  addend, or 0). It is no guarantee about the static image of such a word. (A GOT slot is
  another matter: in a PIE or shared object the loader fills one that needs a symbol lookup by an
  `R_AARCH64_GLOB_DAT`, AAELF64's relocation of a GOT entry, and one whose symbol `ld` bound
  locally by an `R_AARCH64_RELATIVE`; in either case the GOT kinds' `S` is the slot's address,
  `gotValue`, not its contents.)
* **An unresolved weak reference is 0.** For an `ABS64` to a nullable name (an undefined weak
  symbol, `nullableName`) that nothing in the link binds, `S` is 0 (`LinkModel.absValue`;
  AAELF64, *Weak references*), a resolved zero that `ld` writes statically or the loader at run
  time, distinct from a lookup the model lacks. A checked program refers to such a name only by
  such a word or through its GOT slot (which holds the 0): the checker refuses a branch to one
  (`Check.refError?`) and every direct kind.
  `tests/A64LinkTests.lean` patches a weak `.8byte` with 0 under each code model.
* **Where the run-time reading applies** (`Fixup.Loaded`, a premise of `Program.relocs_ok`
  and `CheckedProgram.relocs_ok`, about the program and the place). The link model's values are
  run-time addresses, so:
  - **allocated sections only**: a relocation in a non-allocated section (one without
    `SHF_ALLOC`, such as a debugging section) is never seen by the loader; `ld` resolves it
    against link-time addresses, which differ from run-time ones by a PIE's or shared object's
    load bias;
  - **an `ABS64` the loader might relocate is at an 8-aligned place** (`Fixup.mayRelocate`,
    conservatively: under `--pie` and `--pic` every `ABS64`, and under `nonPic` one to a name that
    is preemptible (`Symbol.preemptible`: not local, default visibility, undefined or common) and
    that is nullable or has neither a copy relocation nor a canonical PLT entry forced for it
    (`Fixup.nonPicDynamic`, on `Program.relocInfo`), in any section; any other `ld` resolves
    statically under `nonPic`: a forced name to the copy or the entry in the executable, which is
    the binding `LinkModel.Faithful`'s `copy` and `cplt` ask of the model, and a hidden undefined
    weak name to 0 or its definition in the link (black box, 2.42, 2.45.1 and 2.46; the criterion
    of the checker's alignment check, `Interface.dynWord`), as AAELF64 requires of a dynamic relocation's
    place; a word `ld` surely resolves statically needs no alignment. A preemptible nullable name
    needs it in any section, since a shared library can define an undefined weak object of a
    `nonPic` link, and `ld` then leaves the word to the loader (black box, 2.45.1: `.8byte w` at an
    odd offset of `.data`, `w` undefined and weak, defined in a shared library on the plain `ld`
    command line, links to an `R_AARCH64_ABS64` against `w` there). GNU `ld` does not check it
    (black box, 2.45.1: `.byte 0; .8byte ext` links under `-pie` to an `R_AARCH64_ABS64` at an odd
    offset, and `.8byte loc` to an `R_AARCH64_RELATIVE` there, silently); the checker does
    ("Dynamic words are 8-aligned" in "Code models on AArch64", `Interface.dynWord`). The
    load-bias agreement of PC-relative fixups is part of the
    image assumption, above.
* **The lookup succeeds** (`hS`): the link model has the fixup's binding, GOT slot or site
  destination. Nothing derives it from the model, which may lack any of them; it is a premise.
* **The model and the per-relocation bounds** (`LinkModel.SmallModel`, `RelocKind.InRange`):
  the GOT slots 8-aligned, and each fixup's bound, addend included, including the unchecked range
  of `ADR_GOT_PAGE` (see "The small model and the per-relocation bounds" above).
* **Branches through a veneer.** For `CALL26`/`JUMP26` the target is the branch's actual target
  `T l A P`, keyed by the place `P` (two calls to `f` may have different targets, one in reach and
  one through a veneer): `l + A` when it is in reach; `PLT(l) + A` through a PLT entry (`ld`
  applies the addend to the stub: `bl ext+4` goes to `ext@plt+4`, black box, 2.42 and 2.45.1); or a
  veneer's entry, which already accounts for the addend. GNU `ld` branches to the veneer's entry,
  with no addend, and the veneer goes to `l + A` (black box, 2.42 and 2.45.1,
  `tests/aarch64/veneer.sh`): `relocSym` gives `T l A P - A`, so the field's `S + A` is the target.
  This is the target calculation only: that going through the veneer or the PLT entry reaches
  the binding is the lowering theorems' assumption (`Veneer`, see "The call-resolution assumption"), and
  only for the zero-addend calls the emitters make; for an addend, `PLT(l) + A` is an offset of
  `A` from the stub's entry (for `bl ext+4`, `ext@plt+4`, inside the stub; a negative or large
  addend lands outside it), and nothing claims it reaches the bound function plus `A`. **A hazard it does not cover**: with calls to
  one symbol at two addends out of reach (`bl f` and `bl f+4`), `ld` makes a veneer for each but
  sends every call through one of them, so one call reaches the wrong address, silently (black box,
  2.42 and 2.45.1). The checker refuses such a pair within a program (`Interface.sharedVeneers`,
  "One addend per branch target"); across objects it is a whole-link requirement. `CONDBR19`, `TSTBR14` and `ADR_PREL_LO21` have
  their reaches; a checked program never leaves one against another section (the branch-target
  checks), `as` resolves them.
* **Scaled `:lo12:` alignment**: `S + A` a multiple of the access size. For a label of the
  program or a common symbol, `CheckedProgram.relocs_ok` discharges it from the checker's layout
  facts (`Interface.lo12Align_of_checkLink`) and the fixup's placement (`LinkModel.PlacedFor`:
  the label linked at its layout offset modulo the access size, the common symbol, with no label,
  at a multiple of the access size), only for the fixup's own name and modulo the access size: a
  label in a mergeable section that `ld` deduplicates keeps it (with addend 0, the only one the
  theorem takes there), and so does a common symbol that
  another object's definition of a lower alignment replaces, if it is still aligned for the
  access. A whole-image placement (`LinkModel.Placed`: each section at a
  multiple of its guaranteed alignment, each label at its offset) gives it
  (`CheckedProgram.placedFor_of_placed`). For any other name (a copied object, whose alignment
  `ld` chooses, another object's hidden definition, or a canonical PLT entry, which is
  8-aligned) it is the hypothesis `hext`, part of the user's contract; `ld` refuses a misaligned
  access rather than mislinking it. `tests/A64LinkTests.lean` proves the model's premises
  (`Wf`, `SmallModel`) for a checked program and evaluates every premise about its fixups and
  the conclusion, a label and a common symbol included (the kernel cannot reduce the checker, so
  that is a computation, not a proof), and applies
  `CheckedProgram.relocs_ok`, as a proof, to the scaled load of a label of that checked program,
  given `check`'s success and two facts about its result that the guards evaluate (its symbol
  table and the label's place): a premise no checked program can meet would fail there.
* **The opt-ins' contracts** (`LinkModel.Faithful`'s `copy` and `cplt`): with
  `--assume-copy-relocs` or `--assume-canonical-plt`, a name the program forces a copy or a canonical PLT entry for (by
  any reference, a read-only `ABS64` word or a writable `.8byte` word to a function included) is
  bound to a definition in the executable (`LinkCore.inUnit`), for every relocation against it,
  as on x86-64.

Like `CheckedProgram.fixups_allowed`, the theorem is about the modelled relocations,
`itemFixups`; the relocations `as` generates for `.eh_frame` are outside it (STATUS.md). The tiny
and large code models have no theorem; their forms are refused.

### The call-resolution assumption

The range theorem's branch target `T` (`LinkModel.relocSym`) says where a `bl` goes: the
definition, its PLT entry or a veneer. `Veneer E T a P` (`AArch64Asm.Link.Lowering`) is the
lowering side, PLAN.md's "explicit assumption" about the linker's veneer and PLT routing (*Link
model*). It says that in the executable `E`, from every state whose memory satisfies `P`, control
at `T` reaches `a`. In `call_correct`, `a` is the address `sym` binds to. On arrival, only
`x16`, `x17` and the flags may differ from the start (`Keeps [.X16, .X17]`, stated with
`Clobbers.Agree`: every other general-purpose register, `sp`, the exclusive monitor, `tpidr_el0`,
the pointer-authentication state and memory, its known and UNKNOWN bytes, are as they were), as
AAPCS64 lets a veneer or a PLT entry clobber `IP0`, `IP1` and the condition flags.
It is a postcondition at the first visit to `a`, not a restriction on each step: a stub may
change other state on the way and restore it before it arrives.

* `T` is `sym`'s definition itself (`Veneer.refl`, no veneer), its PLT entry, or a veneer `ld`
  placed near the call. That the PLT entry and the veneer behave so is an assumption about the
  linker's code, which is not in the program. `P` is what they need of memory (for a PLT entry,
  its GOT slot filled).
* The statement is over the whole executable, the call's link unit before the call and after
  it, so that their code may be modelled in it.
* It is a run of that Kraken executable (`Eventually (stepUntil E a)`), not an opaque summary. A
  stub Kraken cannot express, such as an authenticating `-z pac-plt` entry, cannot be traversed,
  and a run that Kraken allows may still fault on a BTI-guarded page, since Kraken checks no
  landing pad.
* The postcondition holds at the **first** visit to `a` (`stepUntil`). A stub that reached `a`
  with a clobbered argument register, and only later came back to `a` with it restored, does not
  satisfy `Veneer`.
* A PLT entry whose slot is not yet resolved (lazy binding) first runs the dynamic linker's
  resolver, which writes the resolved address into the `.got.plt` slot and leaves it there, so
  memory at the first arrival at the callee differs from memory at the call. The assumption
  describes an entry whose slot is already resolved (`-z now`, or once the resolver has written
  it). That is not guaranteed after the first call: with glibc's `LD_BIND_NOT` set, the resolver
  does not write the slot, so every call takes the resolver path. Suppressing the write does not
  establish `Veneer` either.

Nothing proves `Veneer` of `ld`'s actual stubs. The tests give evidence for the part they can
observe: `tests/aarch64/veneer.sh` checks that a branch lands at a veneer's entry and decodes
where the veneer goes, and that `bl ext` and `bl ext+4` land at `ext@plt` and `ext@plt+4`; it does
not check where a PLT entry transfers control (the entry-to-binding part of `Veneer`). The link
oracle's veneer sample that its veneers write only `x16` and `x17` and that the
calls return the right value (see "Testing on AArch64").

### The lowering theorems

`AArch64Asm.Link.Lowering` proves, under the same model, that each sequence the emitters produce
computes the binding, under `nonPic`, `pie` and `pic` and into every destination register (the
AArch64 counterpart of x86-64's `X86Asm.Link.Lowering`). The address and load theorems run their
code anywhere in a link unit `before ++ (code ++ rest)` linked against `LinkModel.resolver`
(`RunsAt`), labels resolving in the whole unit, so the name may be defined before the sequence or
after it, with the layout's labels at the unit's definitions (`hplace`, for the unit's own labels
only) and a well-formed model (`LinkCore.Wf`); a GOT access assumes the slot filled (`GotReady`,
`GotFilled`). The call theorems have their own contract (below): `call_correct` runs the call after
`before`, anywhere in its unit, and takes neither `hplace` nor `M.Wf`, which only
`call_direct_correct` adds.

**What the theorems are, and what the linked image adds.** They are about Kraken's run of the code
under the model: Kraken evaluates `:got:`, `:got_lo12:`, `:lo12:` and the page of a label as exact
64-bit arithmetic, with no reach or encodability check. That the linked instructions compute the
same addresses is a separate claim, which needs the range theorem's premises too
(`CheckedProgram.relocs_ok`, "The range theorem" above): each fixup in reach and,
for a scaled `:lo12:`, aligned (the `hext` obligation for names the checker cannot place). In
particular GNU `ld` links an out-of-range `ADR_GOT_PAGE` without complaint, the page silently
wrapping, so a correctly filled GOT slot is then not what the hardware reads: the GOT page's reach
is an unchecked hypothesis of the link, the user's. Nor do the theorems fix where the code ends:
`RunsAt` ends at Kraken's `addrOf (before.length + code.length)`, which is the linked fall-through
only if Kraken's instruction layout matches the image's (4 bytes per instruction, `A64Layout`, which
the call theorems take; the address and load theorems are generic in the layout, so carrying them
over to linked code needs that matching layout as well, under which the end is `start + 4 k` for `k`
instructions from the sequence's own start `addrOf before.length`, whatever `before` holds,
`addrOf_instrs` at index `before.length`). And the model's addresses are the image's by the image
assumption ("The range theorem", above). `hplace` places only the unit's own
labels (`M.defAddr`); the run-time address of a binding outside the unit, another module's
definition or an interposing one (`M.bind`, `M.got`), is that image assumption's, not `hplace`'s.
Nor do the theorems cover the run-time conditions of the linked accesses. The final `ldr Xd, [Xd]`
of the GOT load and of the direct sequence for an `s` not known 8-aligned (`aligned := false`) reads
the 8 bytes at the binding whatever its alignment: the range theorem's alignment premise is about
the scaled relocation only, so for an unaligned binding the linked load also needs the run-time
environment to permit unaligned accesses to it (alignment checking off, `SCTLR_EL1.A` clear, and
normal memory), which neither Kraken nor the model checks. And BTI enforcement is outside the model:
Kraken executes `bti` as a no-op and never checks a landing pad, so on BTI-guarded pages an indirect
hop on the actual path (the GOT call's `blr x16`, a stub's `br`) also needs a compatible landing
instruction at its target, the property PLAN.md's `--bti` bit of
`GNU_PROPERTY_AARCH64_FEATURE_1_AND` stands for, for the program's own code, and the other objects'
and the linker's for theirs. For a call, applying `call_correct` to a linked image needs `T` to be
the target decoded from the linked `bl` (its `imm26`) and `Veneer` to model the stub that call
actually traverses (PLAN.md: the linker's veneer and PLT routing is an explicit assumption):
`Call26At` only relates `off` to the caller's `T`, so a `T` chosen as the binding itself satisfies
`Veneer.refl` and would skip a real PLT entry. And entering actual callee code at the binding is a
separate run-time premise: the image assumption is about addresses and displacements agreeing, not
about an instruction being there to fetch. Nor do the theorems check access permissions: Kraken's
`require_exec_access` and `require_read_access` always succeed (`Effects.All` follows their
continuation unconditionally), so applying the results to an image also requires execute permission
for the sequence and for any stub the call goes through, and read permission for the GOT slots and
the data the sequences load (a direct load from an execute-only page meets every premise and still
faults).

What a reference computes is `LinkModel.addrValue` (the address form
of `absValue`): the binding, or 0 for a nullable name nothing binds; a name that is not nullable
needs a binding, so a missing lookup is never read as 0.

* `dataAddr_correct`, `funcAddr_correct`: the final state is the initial one with `dst` holding
  that address; directly (`adrp`, `add :lo12:`) for a direct name, through the GOT for an
  indirect one (an absent weak name's address is 0). Nullable names are indirect (`hnull`,
  `LinkModel.pre_of_nullable`).
* `dataLoad_correct`: likewise with `dst` holding the 64 bits at the binding, for both values of
  `aligned`. Kraken does not model alignment. The scaled form's alignment is the range theorem's
  premise, and a successful check does not prove it alone. For the program's labels and common
  symbols, the checker's layout facts give it only with `CheckedProgram.relocs_ok`'s separate
  linked-placement premise `LinkModel.PlacedFor` (named `hplace` there; not the lowering
  theorems' `hplace`, which only equates Kraken's labels with `M.defAddr`): a common symbol that
  another object's definition replaces at 4 modulo 8 passes the check but fails `PlacedFor`, and
  `hext` does not cover it, since the program still declares it common. For a name whose final
  address the checker does not know (a copied object, another object's hidden definition) it is
  `relocs_ok`'s `hext`. Through the GOT, the slot and the loaded bytes are
  `⋆`-disjoint, no byte shared: a binding that overlaps its own slot at all is not covered.
* `call_correct`: the call is run as linked (`linkedCall`): `bl sym` is the branch by `off`, the
  decoded signed byte displacement its `CALL26` relocation was resolved to (not `imm26`, which is
  `off / 4`), to the call site's target `T` (`LinkModel.relocSym`'s `T sym 0 P`: the definition
  in reach, the PLT entry, or a veneer), which need not be the label `sym`.
  `LinkModel.Call26At` ties `off` to the site: the relocation's value for that target, within
  `CALL26`'s ±128 MiB and a multiple of 4 (`RelocKind.call26.Fits`), so `P + off` is `T`
  (`Call26At.target`). `Fits` is a premise the caller establishes, not a guarantee of the tools:
  GNU `ld` drops the low bits of a misaligned target ("Branch targets"), and a same-section
  local branch `as` resolves has no relocation for `ld` to veneer; the theorem covers the sites
  whose final displacement fits. The layout is AArch64's (`A64Layout`): every instruction 4
  bytes and at a multiple of 4 (Kraken guarantees neither, `docs/KRAKEN.md` gap A5), so the call
  is at an address A64 could fetch from, the return address is `P + 4` after a
  `bl` and `P + 16` after the GOT call (`callBytes`, `linkedCall_end`), and the target is
  4-aligned too (`Call26At.target_aligned`). The call sits anywhere in its link unit,
  `before ++ (linkedCall … ++ rest)` (`callUnit`), at `P = addrOf before.length`, and the
  **call-resolution assumption** `Veneer` is over that whole unit: from `T` control reaches the
  binding, and at its first visit there (`stepUntil`) only `x16`, `x17` and the flags have
  changed, so a PLT entry or a veneer may be modelled before the call (`.plt` usually precedes
  `.text`) or after it, as long as Kraken can express its code. Then
  control reaches the binding with the return address in `x30` and only `x16`, `x17`, `x30` and
  the flags changed (`Called`), at an address that is 4-aligned (the PC only: that callee code is
  there is a separate run-time premise, not the image assumption's; the label `sym` of
  `call_direct_correct` could even end the unit, with no instruction at it): a call that is not
  skipped takes
  the binding's alignment as a premise (`halign`; for `call_direct_correct` it follows from the
  call's own alignment and the displacement's, `Call26At.target_aligned`). The binding is the
  model's
  address `a`. For the unit's own definition, `call_direct_correct` takes `hplace` and the label
  `sym` at `a` (`hlabel`); for a binding outside the unit (another module's, or an interposing
  definition) that `a` is its run-time address is the image assumption's, not `hplace`'s.
  `call_direct_correct` takes the caller's nullability predicate with `null sym = false`, so it
  is the emitter's own non-nullable call. A nullable call goes
  through the GOT slot, which holds the binding or 0 (`addrValue`): the call is skipped, and only
  `x16` changes, exactly when the slot holds 0, that is when nothing binds the name (an absent
  weak symbol) or when the name is bound at address 0. `call_direct_correct` is the case of a
  direct name defined in the unit and in reach, with no veneer (`Veneer.refl`); a direct branch
  beyond ±128 MiB does not satisfy its `Call26At`. With the label at the definition (a faithful
  layout),
  a far call through a veneer to the unit's own definition, and a call through the PLT entry to a
  definition that interposes one of the unit's, are `call_correct` with the veneer or the PLT
  entry modelled at `T`. The binding is the callable address: for a function with a canonical
  PLT entry in a non-PIC executable, a call that reaches the entry (the executable's own) stops
  there, not at the function's body behind it; a shared object's call through its own PLT
  bypasses the entry and is not covered ("Not covered").
* `dataAddr_copy_correct`, `dataLoad_copy_correct`, `funcAddr_plt_correct`: for an `inUnit` name (a
  copy relocation, a canonical PLT entry, or another object's definition), the direct sequences
  compute the binding too: this model's binding. For the copy theorems, other modules' lookups agree
  only if they select the copy (`Wf.sel_inUnit`; `RTLD_DEEPBIND` is a counterexample). For
  `funcAddr_plt_correct`, that other modules' GOT references agree with it is the canonical-PLT
  lookup contract, not a consequence of `inUnit`: for a protected function a shared library's own
  reference sees the body while the executable sees its canonical PLT entry ("References `ld` links
  wrongly", above).

**Not covered.**

* Calls with an addend: the emitters make none, and the range theorem's addend-aware targets are
  not a guarantee of transfer to the binding plus the addend.
* The first call through a lazily bound PLT entry: its resolver writes `.got.plt` before reaching
  the function and leaves it written, while `Veneer` keeps memory at the arrival, so a transfer
  through a PLT entry assumes the slot already resolved (`-z now`, or once the resolver has
  written it, which it does not with glibc's `LD_BIND_NOT`).
* The body behind a canonical PLT entry: the call reaches the entry, the callable address.
* Calls that bypass a canonical PLT entry. A shared object may take a function's address and
  get the executable's canonical PLT entry, yet call it through its own PLT and reach the body
  directly: `R_AARCH64_JUMP_SLOT` does not use the canonical symbol value (AArch64 SysV ABI,
  "Function Addresses"). The model has one binding per name, here the canonical entry, so such a
  call does not reach `M.bind` and is outside it: the call theorems cover the calls that do reach
  the canonical entry (the executable's own, with `Veneer` from their target to the entry).
* Traversing a PAC-enabled PLT entry (`-z pac-plt`): the AArch64 SysV ABI signs the `.got.plt` slot
  and the entry authenticates it with `autia1716`, which Kraken's instruction type lacks. `Veneer`
  is not an opaque summary of the transfer but a run of the same Kraken executable, stopping at the
  first visit to the binding (`Eventually (stepUntil E a)`), so leaving the instruction out does not
  supply the steps: a call through such an entry to a different address is outside the faithful
  model. A call whose binding is the entry itself, stopping there (`Veneer.refl`), is a separate
  case, covered.
* A name bound to an `STT_GNU_IFUNC` definition (in another object; the program cannot define
  one): its symbol value, the resolver, is not its callable address, and the model has one
  address per name. That no name the sequences reach is an IFUNC is a whole-link requirement,
  the user's (as for the forms `ld` refuses against one, "Code models on AArch64").
* A load from an absent weak name (address 0), and a GOT load whose binding overlaps its own
  slot.
* BTI enforcement: Kraken treats `bti` as a no-op and checks no landing pad, so a `Veneer` or a
  `blr` whose real target lacks a compatible landing instruction on a BTI-guarded page can hold
  in the model and fault in the image (see "What the theorems are, and what the linked image
  adds"; PLAN.md, the BTI bit). For the program's own code the BTI check decides the landing
  rule over the program's items (`Bti.BtiSpec`, not proved against runs); what that gives at run
  time rests on the linked-entry premise and the assumptions BT1–BT4, of which BT2 is `ld`'s
  stubs ("BTI", "What it gives, and the assumptions").
* Unaligned run-time accesses: the `ldr [Xd]` of the GOT load and of the `aligned := false`
  direct load need the run-time environment to permit an unaligned access when the binding is
  not 8-aligned.
* TLS sequences, milestone 20's.

## The checks, in order

`AArch64Asm.checkErrors` reports every error, in this order; the layout ones are at the layout
after relaxation, and the positions are those of the program given to `check`:

1. the structural checker `Program.check` ([`ASM.md`](ASM.md), "Checking"), with
   `instrIssues` for the instruction forms;
2. `checkInstr` on every instruction (encodable, its features enabled), except that an
   error at an instruction step 1 already refuses for its form is left out when the form
   issues give its reason (see "Forms the printer cannot render faithfully");
3. mapping-symbol names;
4. layout: every instruction at a word offset of its section (`Error.instrOffset`), and every
   CFI directive but `.cfi_endproc` (`Error.cfiOffset`; `.cfi_startproc` included, since the
   advances are from it; `.cfi_endproc` only ends the FDE's address range, which is exact);
5. branch targets (see "Branch relaxation"), all reported at a relaxed conditional for the `b`
   it becomes too;
6. the relaxation rule (`Error.relaxation`);
7. the link checker `Interface.checkLink`: the code-model rules, the layout rules on
   references, and the emitted relocations (see "Code models on AArch64");
8. section size: an executable section is at most 127 MiB (`Error.sectionSize`), and every
   section, local commons in `.bss` included, is under `2^64` bytes (`Error.sectionOverflow`),
   so that every size and offset is representable in ELF64.
9. jump tables and indirect branch targets (`Interface.tableErrors`,
   `Interface.branchTargetErrors`): every dispatch of `Jump.code`'s shape in the assembled
   sections (comments, zero-size labels and alignment that emits no bytes skipped) has exactly
   one declaration (`Target.jumpTables`) for the base it loads, with its registers, and every
   declaration has such a dispatch; a declaration with a default (`Jump.checkedDecl`) is preceded
   by exactly `Jump.checkCode` for its case count and default, its `b.hs` unrelaxed, and one
   without (`Jump.decl`) may not follow a bounds check of its index; from the bounds check (or
   the `adrp`) to the `br`, one section entry holds those instructions and comments only (no
   label inside), and no direct branch or `adr` of the program goes past its first instruction;
   each declared base is a label that is not a
   global or weak symbol, at a multiple of 4 in an allocated section that is neither executable
   nor writable and
   is guaranteed that alignment, followed in its assembled section by its slots, exactly its
   entries; each label of
   `Target.branchTargets` and each table's case and default is followed, in the assembled section
   (entries of one name in order, items of no bytes skipped), by an instruction in an allocated
   code section, and is not weak, nor preemptible under `--pic` (use a local alias). Nor may it
   have a prefix the frame code reserves for its own labels, `.Lprobe` or `.Lssp_ok`
   (`AArch64Asm.Frame.Reserved`), as `Frame.function` already refuses such a function name, body
   label or dynamic-area label prefix (step 21.9), and any body directive that names such a label
   (`FnPart.reservedMention`, step 21.11). This is about the declared targets only: no
   declared target or case is a frame code's label, which is what `btiIssues_checked` uses. It
   does not scan direct branch operands in raw assembly, and the frame code itself branches to
   its reserved labels.
10. under `Target.stackProtector`, the stack-protector check `Protector.protectorIssues`
   (`Error.stackProtector`; `CheckedProgram.stackProtected`, `protectorSpec`): a property of the
   item lists, not of runs: in every code section each return instruction item (`ret`, `retaa`,
   `retab`) is preceded by a canary check and only the epilogue, inside a procedure
   (`ProtectorSpec.rets`, "The stack-protector check"); it does not see returns encoded as data,
   and does not prove that a run executes the check. The BTI and
   PAC checks refuse nothing: they set the property note's bits ("The property note's bits").

## The encoder

`AArch64Asm.Encode.encode : Kraken.AArch64.Instr → Except EncodeError (Fragment RelocKind)`
gives an instruction's one 32-bit little-endian word, with at most one fixup, over the core's
`VerifiedAsm.Encode.Fragment` (see [`ASM.md`](ASM.md), "Machine-code fragments"). The encodings
are those of the Arm ARM's A64 encoding index; the expected words of the unit tests
(`tests/A64EncodeTests.lean`) are what GNU `as` 2.45.1 and 2.46 both give for Kraken's printed
form of each instruction.

| Module | Contents |
|---|---|
| `AArch64Asm.Encode.Basic` | register numbers; `Value.ofConstExpr` (a constant or `sym + k`); `RelocKind` and its `RelocInfo`; `EncodeError` and `isUnsupported` |
| `AArch64Asm.Encode.BitMask` | logical immediates: `decodeBitMask` (the Arm ARM's `DecodeBitMasks`), `encodeBitMask`, and the theorem `decodeBitMask_encodeBitMask` |
| `AArch64Asm.Encode.DataProc`, `LoadStore`, `Branch` | one function per encoding class, with the range checks |
| `AArch64Asm.Encode.Atomic` | the ordered, exclusive and atomic accesses (the exclusive class and FEAT_LSE's), `dmb` and `clrex`, with the operand-overlap refusals |
| `AArch64Asm.Encode.Encode` | `encode`: the dispatch over Kraken's `Operation` |
| `AArch64Asm.Feature` | `Feature.pauth` |
| `AArch64Asm.Check` | `checkInstr fs i`, with `InstrCheckError` `unsupported`, `unencodable`, `featureDisabled`, and the theorems characterising each |

A branch or `adr` target is a literal `.int64 k`, a displacement relative to the instruction
(as Kraken and GNU `as` both read it), or `sym + k`, a fixup. An `adrp` target is `sym + k`, or,
in the encoder and decoder only, a literal page displacement `.int64 k`, a multiple of 4096
(Kraken's `(pc + k) & ~0xfff` is the hardware's `(pc & ~0xfff) + k` only then). GNU `as` does
not share that reading (it rejects Kraken's spelling `adrp x0, #4096`, and reads a bare
`adrp x0, 4096` as an absolute relocation target), so the encoder accepts the displacement only
as the normal form the decoder produces, and the printer's rules refuse it.

**Relocation kinds.** `AArch64Asm.Encode.RelocKind` has the 17 kinds of milestones 15 and 16
and the 8 TLS kinds of milestone 20,
named and numbered as in AAELF64 (`RelocKind.elfName`, `elfType`). `RelocInfo.apply` checks range,
scaling and alignment. As the linker does, the value (`S + A`, `S + A - P`, the page delta) is
computed in 64-bit arithmetic, read as a signed 64-bit number (`RelocKind.value`), before the
field's range is checked. `S` is the symbol's value, `A` the addend, `P` the place, and `Page(x)`
is `x` with its low 12 bits clear. The value is the whole target, not the bits written: for a GOT
slot at `0x2008`, `LD64_GOT_LO12_NC`'s value is `0x2008`, and `RelocKind.apply` writes its bits 11
to 3 (that is, `0x008 / 8`) into the instruction's field. The table gives both for the `:lo12:`
kinds.

| Kind | No. | Operand form | Value (`RelocKind.value`); for `:lo12:`, the field's bits | Field check |
|---|---|---|---|---|
| `CALL26` | 283 | `bl l` | `S + A - P` | `[-2^27, 2^27)`, a multiple of 4 (±128 MiB) |
| `JUMP26` | 282 | `b l` | `S + A - P` | as `CALL26` |
| `CONDBR19` | 280 | `b.cond`, `cbz`, `cbnz` | `S + A - P` | `[-2^20, 2^20)`, a multiple of 4 (±1 MiB) |
| `TSTBR14` | 279 | `tbz`, `tbnz` | `S + A - P` | `[-2^15, 2^15)`, a multiple of 4 (±32 KiB) |
| `ADR_PREL_LO21` | 274 | `adr Xd, l` | `S + A - P` | `[-2^20, 2^20)` (±1 MiB) |
| `ADR_PREL_PG_HI21` | 275 | `adrp Xd, l`, `adrp Xd, :pg_hi21:l` | `Page(S + A) - Page(P)` | `[-2^32, 2^32)` (±4 GiB) |
| `ADD_ABS_LO12_NC` | 277 | `add Xd, Xn, :lo12:l` | `S + A`; the field gets bits 11 to 0 | none |
| `LDST8_ABS_LO12_NC` | 278 | a byte load or store, `[Xn, :lo12:l]` | `S + A`; the field gets bits 11 to 0 | none |
| `LDST16_ABS_LO12_NC` | 284 | a 2-byte load or store | `S + A`; the field gets bits 11 to 1 | bit 0 zero |
| `LDST32_ABS_LO12_NC` | 285 | a 4-byte load or store | `S + A`; the field gets bits 11 to 2 | bits 1 and 0 zero |
| `LDST64_ABS_LO12_NC` | 286 | an 8-byte load or store, `prfm` | `S + A`; the field gets bits 11 to 3 | bits 2 to 0 zero |
| `ABS64` | 257 | `.8byte l+a` | `S + A` | none |
| `ABS32` | 258 | `.4byte l+a` | `S + A` | `[-2^31, 2^32)` |
| `PREL64` | 260 | `.8byte l+a-.` | `S + A - P` | none |
| `PREL32` | 261 | `.4byte l+a-.` | `S + A - P` | `[-2^31, 2^31)` |
| `ADR_GOT_PAGE` | 311 | `adrp Xd, :got:s` | `Page(G(GDAT(S))) - Page(P)` | `[-2^32, 2^32)` (±4 GiB) |
| `LD64_GOT_LO12_NC` | 312 | `ldr Xt, [Xn, :got_lo12:s]`, 64-bit, unsigned offset | `G(GDAT(S))`; the field gets bits 11 to 3 | bits 2 to 0 zero (the slot 8-aligned) |
| `TLSLE_ADD_TPREL_HI12` | 549 | `add Rd, Rn, :tprel_hi12:s+a, lsl #12` | `TPREL(S) + A`; the field gets bits 23 to 12 | `[0, 2^24)` |
| `TLSLE_ADD_TPREL_LO12_NC` | 551 | `add Rd, Rn, :tprel_lo12_nc:s+a` | `TPREL(S) + A`; the field gets bits 11 to 0 | none |
| `TLSIE_ADR_GOTTPREL_PAGE21` | 541 | `adrp Xd, :gottprel:s` | `Page(G(GTPREL(S))) - Page(P)` | `[-2^32, 2^32)` |
| `TLSIE_LD64_GOTTPREL_LO12_NC` | 542 | `ldr Xt, [Xn, :gottprel_lo12:s]`, 64-bit, unsigned offset | `G(GTPREL(S))`; the field gets bits 11 to 3 | bits 2 to 0 zero |
| `TLSDESC_ADR_PAGE21` | 562 | `adrp Xd, :tlsdesc:s` | `Page(G(GTLSDESC(S))) - Page(P)` | `[-2^32, 2^32)` |
| `TLSDESC_LD64_LO12` | 563 | `ldr Xt, [Xn, :tlsdesc_lo12:s]`, 64-bit, unsigned offset | `G(GTLSDESC(S))`; the field gets bits 11 to 3 | bits 2 to 0 zero |
| `TLSDESC_ADD_LO12` | 564 | `add Rd, Rn, :tlsdesc_lo12:s` | `G(GTLSDESC(S))`; the field gets bits 11 to 0 | none |
| `TLSDESC_CALL` | 569 | `.tlsdesccall s` before `blr Xn` (`Item.tlsdescCall`) | none: a marker | the descriptor present; the word unchanged |

Notes on the table:

* `prfm` uses `LDST64`, the same word as GNU `as`'s.
* `PREL32`'s range is signed, `[-2^31, 2^31)`, the link model's bound in PLAN.md: a positive
  displacement from `2^31` up would read back negative.
* The GOT kinds were added in milestone 16. Their `S` is the slot's address `G(GDAT(S))`
  (`RelocInfo.targetClass` is `got`), and their addend is 0 (`RelocInfo.addendZero`).
  `Fragment.check`, and so `resolve` and `relocs`, refuse a fixup of either with another addend,
  as only a hand-made `Fixup` can have.
* The TLS kinds were added in milestone 20 (step 20.7). Their `S` is the symbol's offset from
  the thread pointer (`tprel`, the local-exec kinds), the GOT slot holding it (`gottprel`, the
  initial-exec kinds) or its TLS descriptor (`tlsdesc`). The GOT-indirect and descriptor kinds
  take no addend (`GTPREL` and `GTLSDESC` have none; Kraken's GOT-entry operators carry none,
  and `Fragment.check` refuses another addend in a hand-made `Fixup`); the local-exec ones take
  `TPREL(S + A)`, which is `TPREL(S) + A`. A 32-bit `add` takes `:tprel_lo12_nc:` and
  `:tprel_hi12:` with the same relocation, as GNU `as` does. The forms GNU `as` also assembles
  but the encoder refuses: `:tprel_lo12_nc:` with `lsl #12` (it keeps the shift),
  `:tprel_hi12:` without it (it adds it), a GOT-indirect or descriptor `_lo12` operator in
  another load or store than a 64-bit `ldr` (with the 64-bit relocation), and
  `:tprel_lo12_nc:` in a load (`TLSLE_LDST*_TPREL_LO12_NC`, not among the kinds). Kraken's
  printer writes each operator in GNU's spelling wherever it is; the oracle spells by hand the
  two refused forms it cannot print as GNU `as` reads them, a `:tprel_hi12:` without `lsl #12`
  (Kraken prints the shift whatever it is) and a GOT-indirect or descriptor operator with an
  addend (Kraken prints the sum around the operator, `(:gottprel_lo12:s + 8)`), so that `as`
  still decides each.
* A fragment with a GOT or TLS kind is resolved with `Fragment.resolveWith (withLink L G T I D)
  pc`: the symbols at `L`, their GOT slots at `G`, their thread-pointer offsets at `T`, those
  offsets' GOT slots at `I` and their descriptors at `D` (`withGot L G` is the map with no TLS
  tables; see [`ASM.md`](ASM.md), "Machine-code fragments"). `Fragment.resolve L`, with one
  address per symbol, refuses them.
* What the code model allows of each kind is `CodeModel.kindOk` (see "The link check"). At the
  final link each needs its range, `RelocKind.InRange`, and, for the scaled `:lo12:` kinds, a
  target that is a multiple of the access size, which `InRange` does not say and
  `RelocKind.apply` also checks (see "The small model and the per-relocation bounds").

**Relocations the linker makes.** `R_AARCH64_COPY` (1024), `GLOB_DAT` (1025), `JUMP_SLOT` (1026)
and `RELATIVE` (1027) are never emitted. They are `ld`'s, and the link model gives their effect:
copies and canonical PLT entries as `inUnit` names, filled GOT slots (`GotFilled`), PLT entries
through `Veneer`, and load-time values (see "The range theorem"). The link oracle checks some of
them exactly: the copy relocations of its copy samples and cases. For a dynamic call to an
undefined weak name it checks the branch's destination (the PLT entry) and that some `JUMP_SLOT`
against the name is present, not its offset, addend or number. For the non-PIE and PIE executables
linked against a provider library (`libprov.so`), it checks only that there is at least one
dynamic relocation (any of `GLOB_DAT`, `ABS64` or `JUMP_SLOT`) per tested name the library
supplies, and no copy relocation; it does not match relocations to reference sites. `IRELATIVE`
(1032) is out of scope: the program cannot define an ifunc.

**Kinds not in scope**, each refused by the checker or not expressible in Kraken's AST:

* `ABS16` and `PREL16`: two-byte relocated words have no data-word shape.
* The `MOVW_*` kinds of the large model (a non-goal): Kraken has no `:abs_g*:` operators.
* `LD_PREL_LO19` and `GOT_LD_PREL19`, the tiny model's: literal loads are refused (decision D6).
* `ADR_PREL_PG_HI21_NC`: Kraken has no `:pg_hi21_nc:`.
* `LDST128_ABS_LO12_NC`: it needs `q` loads and stores (milestone 18).
* `GOTREL64`, `GOTREL32`, `LD64_GOTOFF_LO15` and `LD64_GOTPAGE_LO15` (GCC's `-fpic`), and
  `PLT32` and `GOTPCREL32`: Kraken's AArch64 printer has no operator for them.
* The other TLS kinds: the general- and local-dynamic ones (`TLSGD_*`, `TLSLD_*`), the
  `MOVW` ones and the TP-relative loads and stores (`TLSLE_LDST*_TPREL_LO12*`): milestone 20's
  sequences use the local-exec `add`s, the initial-exec `adrp` and `ldr`, and descriptors.

## The decoder

`AArch64Asm.Decode.decode : UInt32 → Option Kraken.AArch64.Instr` reads one instruction word
(`decodeBytes` reads the 4 little-endian bytes `Fragment.resolve` gives, `decodeNat` a number).
It accepts **exactly the words the encoder produces**, after `Fragment.resolve` has applied any
fixup: every other word is `none`, whether unallocated, another instruction (SIMD and floating
point, atomics, exclusives, literal loads, other hints and system registers), or an encoding the
encoder never chooses or refuses:

* a logical immediate with `immr` bits above its element size (a second encoding of the same
  value: the encoder gives `immr` below it, as GNU `as` does);
* a byte access's register offset with `S = 0` (`ldrb w0, [x1, x2]` as GNU `as` encodes it
  without the amount; the encoder writes the printed `lsl #0`, `S = 1`). The decoder's set is
  exactly the encoder's, rather than accepting both encodings of shift 0;
* `smulh`/`umulh` with `Ra ≠ 31`, and the reserved bits of every class (`opt`, `o0`, `S`, …);
* writeback to a transferred register, and a pair load into one register twice;
* `prfum`, `prfm` with writeback, and the prefetch operations Kraken has no name for.

Every constant of a decoded instruction is a literal (`ConstExpr.int64`): a branch or `adr`
target is its displacement from the instruction; an `adrp` target is the page displacement times
4096, `pagedelta <<< 12`; a `:lo12:` field is its number (the byte offset, for a load or store).
So a decoded instruction runs directly in Kraken's semantics.

| Module | Contents |
|---|---|
| `AArch64Asm.Decode.Basic` | bit fields, sign extension, registers and the other operands by number |
| `AArch64Asm.Decode.DataImm` | PC-relative addressing, add/subtract, logical and move-wide immediates, bitfield, extract |
| `AArch64Asm.Decode.DataReg` | shifted and extended registers, with carry, conditional compare and select, 1, 2 and 3 source |
| `AArch64Asm.Decode.LoadStore` | single loads and stores (unsigned, unscaled, pre- and post-indexed, register offset), pairs |
| `AArch64Asm.Decode.Branch` | branches, `cbz`/`tbz`, branch register, hints, `mrs`, `brk`, `udf`, `dmb`, `clrex` |
| `AArch64Asm.Decode.Atomic` | the exclusive class (exclusives, load-acquires, store-releases, compare and swaps) and FEAT_LSE's atomics and `ldapr` |
| `AArch64Asm.Decode.Decode` | `decode`: the dispatch on each class's selecting bits |
| `AArch64Asm.Decode.Normalise` | `normalise` |

There is one function per encoding class, each the inverse of its encoder, so that the inverse
theorem goes class by class, as x86-64's `X86Asm.Decode.Inverse` does.

**The normal form.** `normalise (S : SymMap) (pc : Int) (i : Instr) : Instr` is the instruction
the decoder gives back for `i` encoded and resolved at `pc` with the symbol map `S`
(`SymMap := RelocKind → Label → Option Int`, the address or value each kind uses for each
symbol: `withLink L G T I D`, or any other):

  `encode i = .ok f → f.resolveWith S pc = .ok bs → decodeBytes bs = some (normalise S pc i)`

This is the inverse theorem, `AArch64Asm.Decode.Inverse.encode_resolveWith_decode`
(milestone 19), proved below ("The inverse theorem"). `normalise`
resolves each symbolic field as its fixup does: a branch, `cbz`/`tbz` or `adr` target `sym + k`
becomes `S + A - P`, an `adrp` target (`sym + k` or `:pg_hi21:(sym + k)`)
`Page(S + A) - Page(P)`, both in 64-bit arithmetic (`RelocKind.value`), and `:lo12:(sym + k)`
the low 12 bits of `S + A`; the GOT and TLS forms the same with their kind's entry for `S`
(`:got:s` the page displacement `Page(G s) - Page(P)`, `:got_lo12:s` the low 12 bits of `G s`,
`:tprel_hi12:s+a` bits 23 to 12 of `T s + a`, and so on). The decoder needs nothing new for
them: the words are an ordinary `adrp`, `ldr` and `add`. It applies only to an instruction the encoder accepts and whose fixup
resolves at `pc` under `L`: any other instruction is returned unchanged, so normalising never
turns a refused form into a different, valid one. It makes canonical every choice the encoding
loses:

1. **Constant expressions** in a field that takes a constant are folded to the literal they
   evaluate to, in 64-bit arithmetic (`1 + 2` is `3`). A literal branch target is kept.
2. **`nop` is 64-bit.** `NOP` has a width in Kraken's AST and one word.
3. **`tbz`/`tbnz` of an X register below bit 32 is the 32-bit form** on the same register:
   `b5`, the word's width bit, is bit 5 of the bit number (GNU `as` encodes `tbz x0, #3` the
   same way).
4. **A logical immediate is its `w`-bit value**: a 32-bit one written negative (`-2`) becomes
   its value in `[0, 2^32)` (`0xfffffffe`).

Nothing else is lost: registers, shift and extend types and amounts, widths, conditions,
`nzcv`, bit numbers, immediates of `brk`/`udf`, prefetch operations, indexing, and `ret`'s
register are all distinct bit patterns.

**The inverse theorem.** `AArch64Asm.Decode.Inverse.encode_resolveWith_decode` proves the
statement above for every instruction `encode` accepts, at every symbol map `S` and `pc` under
which its fragment resolves, and `checkInstr_resolveWith_decode` for every instruction the checker
accepts. Kraken's `Operation` has no floating-point constructor yet, so this is every form the
encoder has, with no integer-only premise; milestone 18 extends it to its floating-point forms
and milestone 20 to the atomic and TLS ones (the TLS forms from step 20.7). The literal loads
(`ldr` and `ldrsw` of a label or `=constant`) are covered only vacuously: the encoder refuses
them.

`encodeOp_inverse` splits on the operation (one case per `Operation` constructor, and `add`,
`adds`, `sub` and `subs` on their operand) and calls one of four class proofs, each an
`inverse` theorem under the class's `Covers`:

| Module | Classes |
|---|---|
| `AArch64Asm.Decode.Inverse.Bits` | the bit-level lemmas: fields of a word, mask tests and the decoder's dispatch, immediates, the operand decoders' inverses |
| `AArch64Asm.Decode.Inverse.Resolve` | bytes, resolution of a word and its fixup, one lemma per instruction relocation kind (not the data relocations `ABS32`, `ABS64`, `PREL32`, `PREL64`), `normalise` under success, the shared PC-relative branch |
| `AArch64Asm.Decode.Inverse.DataImm` | PC-relative addressing, add/subtract (`:lo12:` only in an `add` immediate without `lsl #12`), logical and move-wide immediates, bitfield, extract |
| `AArch64Asm.Decode.Inverse.DataReg` | logical and add/subtract (shifted and extended register), with carry, conditional compare and select, 1, 2 and 3 source |
| `AArch64Asm.Decode.Inverse.LoadStore` | single loads and stores in every addressing form (unsigned offset, with `:lo12:` at every access size and `:got_lo12:` in a 64-bit `ldr`; pre- and post-index; register offset), unscaled, pairs, `ldpsw`, `prfm` |
| `AArch64Asm.Decode.Inverse.Branch` | branches, `cbz`/`tbz`, branch register, hints, BTI, PAC, `mrs`, `brk`, `udf` |
| `AArch64Asm.Decode.Inverse.Atomic` | `dmb`, `clrex`, the ordered, exclusive and atomic accesses and the compare and swaps |
| `AArch64Asm.Decode.Inverse.Main` | `encodeOp_inverse`, `encode_resolveWith_decode`, `checkInstr_resolveWith_decode` |

The proofs use `simp` and `omega`, with no `bv_decide` or `native_decide`, and depend only on
`propext`, `Classical.choice` and `Quot.sound`. `tests/A64DecodeTests.lean` and the encoding
oracle stay as regressions.

## JSON on AArch64

The format is [`ASM.md`](ASM.md), "JSON", with `"target": "aarch64"`. This section is AArch64's
instruction codec: the payloads of `{"instr": …}` items and of data words. It covers the whole
of Kraken's AArch64 AST (`Kraken.AArch64.Instr` and `ConstExpr`), including the forms the
checker refuses (literal loads, the GOT and TLS operators, the ordered,
exclusive and atomic accesses): those are valid JSON,
refused by the checker until the milestones that support them.

| Module | Contents |
|---|---|
| `AArch64Asm.Json.AArch64` | instructions, operands, constants: `A64.encInstr` / `A64.decInstr`, `A64.encConst` / `A64.decConst` |
| `AArch64Asm.Json.RoundTripAArch64` | `A64.decInstr_encInstr`, `A64.decConst_enc` |
| `AArch64Asm.Json.Program` | the codec for an architecture with Kraken's AArch64 instructions and constants (`JsonFmt.codecOf A hI hC`, `"target": "aarch64"`), its lawfulness (`JsonFmt.lawfulCodecOf`) and the program round trip (`JsonFmt.decodeJson_encodeJson`) |
| `schema/program.schema.json` | the `aarch64` branch: `"target": "aarch64"` selects `a64Section`, `a64Item`, `a64Instr` and `a64Const` |
| `scripts/gen-a64-schema.py` | generates that branch and x86-64's `const` (`--check`: exit 1 if the committed schema differs) |
| `tests/json/aarch64/` | fixtures (`valid/`, `invalid/`) and their expectations (`cases.json`) |

**The codec's architecture.** The codec is a function of any architecture `A` whose `Instr`
and `Const` are Kraken's (`codecOf A hI hC`, with `hI : A.Instr = Instr` and
`hC : A.Const = ConstExpr`, lawful by `lawfulCodecOf`). The AArch64 `Arch` instance's codec is
`AArch64Asm.JsonFmt.codec := codecOf aarch64 rfl rfl`, and its lawfulness `lawfulCodec :=
lawfulCodecOf aarch64 rfl rfl`, with the round trip `JsonFmt.fromJson_toJson` of
`AArch64Asm.Program`. The generic functions of [`ASM.md`](ASM.md), "JSON"
(`Program.encodeJson`, `Program.decodeJson A`, and the text functions), read and write AArch64
programs over `aarch64`; `tests/A64JsonTests.lean` uses a stand-in architecture with Kraken's
types.

### Constant expressions, registers, operands and addresses

* **Constant expressions** (`ConstExpr`):

  | `ConstExpr` | JSON |
  |---|---|
  | `int64 i` | `i` (a number in `[-2^63, 2^63)`) |
  | `label l` | `{"label": "l"}` |
  | `got_entry e l` | `{"got_entry": "l", "entry": "got"}`; entries `got`, `gottprel`, `tlsdesc` |
  | `got_entry_lo12 e l` | `{"got_entry_lo12": "l", "entry": "got"}` |
  | `tprel_hi12 l a`, `tprel_lo12_nc l a` | `{"tprel_hi12": "l", "addend": a}`, `{"tprel_lo12_nc": "l", "addend": a}` (`addend` defaults to 0) |
  | `before_current_instruction`, `after_current_instruction` | those strings |
  | `add a b`, `sub a b` | `["add", a, b]`, `["sub", a, b]` |
  | `pg_hi21 e`, `lo12 e` | `["pg_hi21", e]`, `["lo12", e]` |

  So `adrp x0, msg` has the target `["pg_hi21", {"label": "msg"}]`, `add x0, x0, :lo12:msg` the
  immediate `["lo12", {"label": "msg"}]`, `adrp x0, :got:g` the target
  `{"got_entry": "g", "entry": "got"}`, and `add x0, x0, :tprel_hi12:t+4, lsl #12` the immediate
  `{"tprel_hi12": "t", "addend": 4}`.
* **Registers** are strings: `x0`…`x30` and `w0`…`w30`, with `sp`/`wsp` where register 31 is the
  stack pointer (Kraken's `RegOrSp`) and `xzr`/`wzr` where it is the zero register (`RegOrZr`).
  The width is the operation's (`size`), or the one the constructor fixes (`SMADDL`'s `src1` and
  `src2` are 32-bit): the decoder rejects `"w1"` in a 64-bit position, and `"sp"` where register
  31 is the zero register. An extended register and a memory index register (`RegOrZrW`) may
  have either width, which the name gives; whether it suits the extend is the checker's.
* **Shifted registers** (`ShiftRegExpr`): `{"reg": "x2", "shift": "lsl" | "lsr" | "asr" | "ror",
  "amount": n}` (`shift` defaults to `lsl`, `amount` to 0), or the register name alone for
  `lsl #0`.
* **Extended registers and arithmetic immediates** (`ExtOrImmReg`): `{"reg": "w2", "extend":
  "uxtb" | "sxtb" | "uxth" | "sxth" | "uxtw" | "sxtw" | "uxtx" | "sxtx", "amount": 0 … 4}`
  (`amount` defaults to 0), or `{"imm": const, "shift": 0 | 12}` (`shift` defaults to 0). An
  object with `imm` is an immediate.
* **Addresses** (`AddrExpr`): an immediate offset, `{"base": "x1" | "sp", "imm": const,
  "index": null | "pre" | "post"}` (`imm` defaults to 0, `index` to `null`: no writeback), or a
  register offset, `{"base": …, "reg": "x2" | "w2", "extend": "uxtw" | "sxtw" | "uxtx" | "sxtx",
  "amount": 0 … 3}` (`extend` defaults to `uxtx`, which is `lsl` for an X index, and `amount`
  to 0). An object with `reg` has a register offset. An unscaled address (`UnscaledAddrExpr`,
  for `LDUR`, `STUR`, …) is `{"base": …, "imm": const}`.
* **Base addresses** (`BaseAddrExpr`, for the ordered, exclusive and atomic accesses):
  `{"base": "x1" | "sp"}`, the base register alone.
* **Literals** (`AddrOrLit`, for `LDR` and `LDRSW`): an address, `{"literal": "l"}` (a
  PC-relative load from the label), `{"pool": const}` (a literal-pool value, `ldr x0, =v`) or
  `{"got_entry": "l", "entry": e}` (`ldr x0, :got:l`).
* **Enumerations**: conditions `eq ne cs cc mi pl vs vc hi ls ge lt gt le al nv`; prefetch
  operations `pldl1keep` … `pstl3strm` (Kraken's names); BTI targets `c j jc`, or `null` (or no `targets`) for a bare `bti`; PAC keys `a b`;
  the system register `tpidr_el0`; move-wide shifts 0, 16, 32 and 48 (32 and 48 at size 64
  only); barrier options `oshld oshst osh nshld nshst nsh ishld ishst ish ld st sy`; atomic
  operations `add clr eor set swp`; orderings `plain acquire release acquire_release`.

### Instructions

An instruction is an object whose `op` is the name of the Kraken `Operation` constructor. A
constructor that takes the width (`{w}`) has `size`, 32 or 64, required; the others have a fixed
width and no `size` (it is an unknown field there). The operands are named fields, under
Kraken's parameter names, except the atomic operation (Kraken's `op` of `ATOMIC`, `ATOMICB` and
`ATOMICH`), which is `operation`, since `op` names the constructor:

| `op` | `size` | fields |
|---|---|---|
| `LDR` | yes | `dst`, `src` (address or literal) |
| `STR` | yes | `src`, `dst` (address) |
| `LDUR` / `STUR` | yes | `dst`, `src` / `src`, `dst` (unscaled address) |
| `LDP` / `STP` | yes | `dst1`, `dst2`, `src` / `src1`, `src2`, `dst` (address) |
| `LDRB LDRH` / `STRB STRH` | no (32) | `dst`, `src` / `src`, `dst` (address) |
| `LDURB LDURH` / `STURB STURH` | no (32) | `dst`, `src` / `src`, `dst` (unscaled address) |
| `LDRSB LDRSH` / `LDURSB LDURSH` | yes | `dst`, `src` (address / unscaled address) |
| `LDRSW` / `LDURSW` / `LDPSW` | no (64) | `dst`, `src` (address or literal) / `dst`, `src` (unscaled) / `dst1`, `dst2`, `src` |
| `ADD_e SUB_e` | yes | `dst`, `src1` (`sp` allowed), `src2` (extended register or immediate) |
| `ADDS_e SUBS_e` | yes | `dst` (`xzr` allowed), `src1` (`sp` allowed), `src2` (extended register or immediate) |
| `ADD_s ADDS_s SUB_s SUBS_s AND_s ANDS_s ORR_s ORN_s EOR_s EON_s BIC_s BICS_s` | yes | `dst`, `src1`, `src2` (shifted register) |
| `AND_i ORR_i EOR_i` / `ANDS_i` | yes | `dst` (`sp` allowed / `xzr` allowed), `src1`, `imm` (const) |
| `ADC ADCS SBC SBCS SDIV UDIV LSLV LSRV ASRV RORV` | yes | `dst`, `src1`, `src2` |
| `MADD MSUB` | yes | `dst`, `src1`, `src2`, `src3` |
| `SMULH UMULH` | no (64) | `dst`, `src1`, `src2` |
| `SMADDL UMADDL SMSUBL UMSUBL` | no (64) | `dst`, `src1`, `src2` (32-bit), `src3` |
| `BFM SBFM UBFM` | yes | `dst`, `src`, `immr`, `imms` (naturals) |
| `CLZ CLS RBIT REV REV16` / `REV32` | yes / no (64) | `dst`, `src` |
| `EXTR` | yes | `dst`, `src1`, `src2`, `lsb` |
| `MOVZ MOVK MOVN` | yes | `dst`, `imm` (const), `shift` (default 0) |
| `CSEL CSINC CSINV CSNEG` | yes | `dst`, `src1`, `src2`, `cond` |
| `CCMP_reg CCMN_reg` / `CCMP_imm CCMN_imm` | yes | `src1`, `src2` / `src1`, `imm` (natural); `nzcv`, `cond` |
| `ADR ADRP` | no (64) | `dst`, `target` (const) |
| `B BL` / `B_cond` | no (64) | `target` (const) / `cond`, `target` |
| `BLR BR RET` | no (64) | `target` (register) |
| `CBZ CBNZ` / `TBZ TBNZ` | yes | `reg`, `target` / `reg`, `bit`, `target` |
| `RETA PACISP AUTISP` / `BTI` | no (64) | `key` / `targets` |
| `NOP` | yes | none |
| `PRFM` | no (64) | `prfop`, `addr` (address) |
| `MRS` | no (64) | `dst`, `sysreg` |
| `BRK UDF` | no (64) | `imm` (a natural below 2^16) |
| `DMB` / `CLREX` | no (64) | `opt` (barrier option) / none |
| `LDAR LDAPR LDXR LDAXR` / `STLR` | yes | `dst`, `src` / `src`, `dst` (base address) |
| `LDARB LDARH LDAPRB LDAPRH LDXRB LDXRH LDAXRB LDAXRH` / `STLRB STLRH` | no (32) | `dst`, `src` / `src`, `dst` (base address) |
| `LDXP LDAXP` | yes | `dst1`, `dst2`, `src` (base address) |
| `STXR STLXR` / `STXRB STXRH STLXRB STLXRH` | yes / no (32) | `status` (32-bit), `src`, `dst` (base address) |
| `STXP STLXP` | yes | `status` (32-bit), `src1`, `src2`, `dst` (base address) |
| `ATOMIC` / `ATOMICB ATOMICH` | yes / no (32) | `operation` (atomic operation), `order`, `src`, `dst`, `addr` (base address) |
| `CAS` / `CASB CASH` | yes / no (32) | `order`, `cmp`, `new`, `addr` (base address) |
| `CASP` | yes | `order`, `cmp1`, `cmp2`, `new1`, `new2`, `addr` (base address) |

The aliases are their base forms (see "Aliases"): `mov x29, sp` is
`{"op": "ADD_e", "size": 64, "dst": "x29", "src1": "sp", "src2": {"imm": 0}}`, `cmp x0, #3` is
`SUBS_e` with `dst` `"xzr"`, `lsl x0, x1, #3` is `UBFM` with `immr` 61 and `imms` 60. Example:

```json
{"op": "STP", "size": 64, "src1": "x29", "src2": "x30",
 "dst": {"base": "sp", "imm": -16, "index": "pre"}}
```

is `stp x29, x30, [sp, #-16]!`.

**Decoding** checks only what the types need: names, widths, register classes, integers in
range (`int64` constants in `[-2^63, 2^63)`, the extend and shift amounts in their enumerations,
the natural-number fields non-negative), no unknown fields. Immediate ranges, logical-immediate
patterns, alignment, index widths and everything else are the checker's. Errors are paths, as on
x86-64: `sections[0].items[0].instr(ADD_s).dst: "sp" is not a 64-bit general-purpose register
or xzr`. An unknown mnemonic other than letters, digits and underscores appears in the path as a
JSON string literal (`instr("MO\nV")`), so control characters are escaped.

**Theorem** `AArch64Asm.JsonFmt.A64.decInstr_encInstr : decInstr (encInstr i) = .ok i`, for
every instruction (built from the round trip of each part: registers, enumerations,
`A64.decShiftReg_enc`, `A64.decExtOrImm_enc`, `A64.decAddr_enc`, `A64.decAddrOrLit_enc`, …), and
`A64.decConst_enc` for every constant expression (by induction on it). With them the codec is
lawful (`JsonFmt.lawfulCodecOf`), and the core's program round trip holds:
`JsonFmt.decodeJson_encodeJson A hI hC p : Program.decodeJson A p.encodeJson = .ok p` (over
`codecOf A hI hC`). As on x86-64, this is at the level of `Lean.Json` values; `lake test` checks
the text round trip on every instruction of `A64JsonTests.allInstrs`, which covers every
`Operation` constructor (checked against the inductive type when the test builds) and every
operand form, and on the fixtures.

**The schema's `aarch64` branch** is generated by `scripts/gen-a64-schema.py` from its table of
operations (one per `Operation` constructor, with each one's fields and register classes); edit
the table and rerun the script rather than the schema. `tests/json/run.py` runs it with
`--check`, in every mode, so a hand edit of the branch, or a change to x86-64's `item` or
`section` (which the AArch64 copies follow) without regenerating, fails the test. The branch
says what JSON Schema can of the same format: the op names and each one's fields, the register
classes per position (fixed-width positions included), the enumerations and integer ranges. It
checks a move-wide shift against `size` (32 and 48 only at 64), but not a register's width (the
decoder does). A constant expression's schema (`a64Const`, and x86-64's `const`, built the same
way) has no `oneOf`: one schema per JSON type, with each operator selecting its operands' schema
by `if`/`then`, so each operand is validated once and no failed alternative formats the rest of
the expression into an error message. Validation time is then linear in the nesting depth
(`tests/json/run.py` checks 2000 levels in under 5 s).

## Testing on AArch64

PLAN.md, *Testing*, runs every test natively on each architecture's runner. The arm job of
`.github/workflows/ci.yml` (`ubuntu-24.04-arm`) runs the architecture-neutral steps (the build,
the unit tests, the audits, the layering check, the toy AArch64 object of `tests/ToyArch.lean`
and `tests/elf/toy.sh`), the x86-64 tests that need no x86-64 machine (`tests/cli-smoke.sh
--no-native`, `tests/json/run.py --no-native`, and `--no-exec` with Ubuntu's x86-64 cross
binutils), and the AArch64 steps below. The steps named `AArch64: …` also run in the local merge
gate on x86-64, with the cross tools and QEMU user mode that `scripts/setup-aarch64-cross.sh`
installs; the executables they run are prefixed with `${LXA_EXEC:-}`. **The hosted arm job, on
real hardware with Ubuntu's tools, remains the authoritative check.**
[`AARCH64-TOOLCHAIN.md`](AARCH64-TOOLCHAIN.md) gives the conventions such steps follow, the
pinned toolchain and QEMU, and the local gate.

Decision D1: the checker refuses the union of what every available AArch64 binutils version
rejects. The AArch64 steps pass with 2.45.1 (the Arm GNU Toolchain) and 2.46 (Ubuntu 26.04's)
locally, and the hosted arm job runs them with Ubuntu 24.04's 2.42. Further versions run in the
same invocation, in two variables (separated by spaces). `LXA_A64_EXTRA_BIN` names whole
binutils directories (tools under native names): `encoding-oracle.sh` reruns the oracle with
each directory's six tools (`data-oracle.sh` with its `as`, `readelf` and `objdump`), its `as`, `ld` and `objdump` included, while `printed.sh`,
`layout.sh`, `cli.sh` and `e2e.sh` take each directory's `as`, to assemble again, and
`toolchain.sh` ignores it; `link-oracle.sh` and `blocks/run.sh` rerun with each directory first
on PATH and given to `gcc -B`, so that they assemble and link with that version. Otherwise linking stays with the
tools on PATH; so does disassembly, except in
`layout.sh`, which disassembles each `as`'s objects with the `objdump` beside it (the same path
with `objdump` for `as`, so the directory's own), falling back to the one on PATH.
`LXA_A64_EXTRA_AS` names further `as` executables, which the same four scripts use the same way
and the oracle does not.

**Unit tests** (`#guard`s at build time, and larger sweeps in `lake test`):

* `tests/A64ProgramTests.lean`: the printer and `instrIssues` on representative forms, one or
  more per constructor of Kraken's `Operation` (not every operand form or width), the refused
  shapes, data words, code alignment, mapping-symbol names and the structural checker;
* `tests/A64EncodeTests.lean`: known words, each the word GNU `as` 2.45.1 and 2.46 both give,
  and every refusal class;
* `tests/A64DecodeTests.lean`: every known word decodes (after resolving its fixup under several
  layouts) to `normalise` of its instruction; decode ∘ encode = normalise on 34533 generated
  instances of every class at both widths (15894 encode; the rest are refused), at and past
  every field's range, with symbolic targets and `:lo12:` fields; every word the decoder accepts,
  over random words in every class and uniformly random ones, encodes back to itself and is
  already normal; every logical immediate field decodes exactly once per value; and a sample of
  words outside the set, including each refused form, is `none`;
* `tests/A64LayoutTests.lean`: each branch class at the edges of its range and one word past,
  rounds where relaxing one branch moves another out of range, padding that shrinks and grows,
  same-named sections, `b.al`/`b.nv`, the layout rules, mapping-symbol names, the reference rules
  under each code model, and the text of the diagnostics;
* `tests/A64LinkTests.lean`: the code-model rules, for every reference form to every kind of
  name under each code model, with and without `assumeCopyRelocs` and `assumeCanonicalPlt`;
  the forcing rules; each case GNU `ld` links silently but wrongly (an undefined weak or hidden
  weak name referred to directly or by a branch, `:lo12:` or `PREL` in `.data` to a preemptible
  name under `--pic`, a GOT form to a name of local binding); the addend rules; `CodeModel.kindOk`;
  the link checker's own errors; the agreement of `Ref.kind?` with the encoder's fixups; the
  emitters' text, and every emitter's output passing `check` under the code model it was
  emitted for; the range arithmetic: `RelocKind.InRange` at both ends of every bounded kind's
  range, `apply` at selected ends (see "The small model and the per-relocation bounds"), and
  `Writes` on selected values (`ABS64`, `ADR_PREL_PG_HI21`,
  `LDST64_ABS_LO12_NC`); and, on a checked program, the model premises of
  `CheckedProgram.relocs_ok` (`Wf`, `SmallModel`) proved, its premises about each fixup and its
  conclusion evaluated, and one application of the theorem as a proof (see "The range
  theorem");
* `tests/A64JsonTests.lean`: the codec (see "JSON on AArch64");
* `tests/A64FrameTests.lean` and `tests/A64BlockInvariantsTests.lean`: the frames (see "Frames on
  AArch64", "Tests and the frames harness");
* `tests/A64CallTests.lean`, `tests/A64VarargsTests.lean` and `tests/A64AbiTsvTests.lean`: the
  classifier, `va_start` and the probe tables (see "Calls and varargs on AArch64");
* `tests/A64StepTests.lean`: sampled executions of the forms of `AArch64Asm.Step` in Kraken's
  executable semantics from random states, compared with the formulas the lemmas state (not
  every case of every lemma: its `ubfm` runs, for one, use only the `lsl` alias), `writesSp`
  against the semantics, and selected lemmas applied to small programs (see "Results, terminal fragments and the stepping lemmas");
* `tests/A64AtomicStepTests.lean` and `tests/A64Directed.lean`: an exclusive retry loop proved
  `Progressing`, the atomic `Interp` lemmas at 20.15's directives, and directed runs with the
  store-exclusives' outcomes given (see "Atomic proofs");
* `tests/A64AtomicSpecTests.lean`: the premise-free inline blocks' contracts, by directed runs
  and by each contract applied to a seed (see "The inline blocks' contracts");
* `tests/A64AtomicBytesTests.lean` and `tests/A64AtomicCheckedTests.lean`: the atomic blocks'
  byte bridges' premises on concrete units, and their checked forms applied to a checked
  program (see "The blocks' bytes");
* `tests/A64BlockTests.lean`, `tests/A64BuiltinTests.lean` and `tests/A64JumpTests.lean`: the
  building blocks' text, refusals, aliasing and clobbers, `check` under every code model, and
  runs in Kraken's executable semantics against independent models (every read and write
  inside its operand, for copy and set); the blocks' section of
  `tests/A64BlockInvariantsTests.lean` runs copy, set, the builtins, `Select` and
  `Const.movImm` from random states and requests, with broken variants each reported by the
  check it targets (see "Building blocks on AArch64");
* `tests/A64AgreeParts.lean`: `Clobbers.Agree` part by part (each register, `sp`, NZCV, the
  exclusive monitor, the UNKNOWN bytes, the pointer-authentication state, `tpidr_el0`), the one
  clobber check of the block-invariants, block, builtin and jump-table tests;
* `tests/A64CallAlignedTests.lean`: the aligned call lemmas of `AArch64Asm.Link.Aligned` applied
  to concrete units, with the layout and binding premises about the unit proved; the taken GOT
  example (`gotCall_taken`) still takes the caller's boundary premise `hStop` (`Stop` holds at
  none of the call's addresses), as `callSeq_always` does (see "Frame and call proofs").
* milestone 21's: `tests/A64DynamicTests.lean` and `tests/A64DynRecursionTests.lean` (see
  "Dynamic frames"), `tests/A64ProtectorTests.lean` (see "The stack-protector check" under "The
  frame code and the CFI"), `tests/A64PacRecursionTests.lean` and
  `tests/A64DynPacRecursionTests.lean` (see "Return-address signing"),
  `tests/A64PacCheckTests.lean` (see "The PAC check") and `tests/HardeningCliTests.lean` (see
  "The property note's bits").

**The printer** (`tests/aarch64/printed.sh`, step "AArch64: printed programs assemble"). `lake
exe a64-printed` prints the hand-built programs of `tests/A64ProgramTests.lean`: `forms`
(representative encodable forms, one or more per constructor of Kraken's `Operation` but the
refused ones; not every form `instrIssues` accepts, since a W index with `uxtx` passes it and is
the encoder's to refuse), `pauthForms` (`retaa`/`retab` after `.arch_extension pauth`),
`gotForms` (the GOT forms), `aligned` (data then explicit alignment in code) and `sample` (CFI,
line information, comments, code alignment and every data-word shape), and with them `frames`
(`Frame.function`'s output for configurations of every frame shape, from
`tests/A64FrameTests.lean`) and `varargs` (every shape of `va_start`'s code, from
`tests/A64VarargsTests.lean`); `as --fatal-warnings` must assemble each to an AArch64 object whose `.text`
has exactly the expected size, with each of its labels at the offset the core's layout gives it
and each of its bytes mapped as code or data (`$x`, `$d`) as the layout says.

**Layout and relaxation** (`tests/aarch64/layout.sh`, step "AArch64: layout and relaxation agree
with as"). `lake exe a64-layout` prints the checked, relaxed programs of
`tests/A64LayoutTests.lean`; `as --fatal-warnings` must assemble each (it rejects a conditional
branch out of range, so a missed relaxation fails), with every section of the size and every
label at the offset that `Layout.finalLayout` gives the program as given, every symbol of a
literal size at its size after relaxation, and every branch and `adr` that `as` resolves, as
`objdump` decodes it, going where the program as given means (a relaxed conditional at `o` to
`o + 8` and the `b` at `o + 4` to the target, computed from the program given to `check`, not
from the rewrite; the script states how many each fixture has, so a short list fails too). `as`
must also reject, as out of range, each conditional branch and `adr` one word past its range,
printed unrelaxed, so that the ranges are `as`'s.

**The encoding oracle** (`tests/A64EncodingOracle.lean`, `lake exe a64-encoding-oracle`, driven
by `tests/aarch64/encoding-oracle.sh [quick|large] [SEED]`, step "AArch64: encoding oracle", in
quick mode; the nightly run runs it in large mode, with Ubuntu's AArch64 cross binutils on the
x86-64 runner) compares the encoder with GNU `as`, `ld` and `objdump` used as black boxes. Its
generator is independent of the encoder: for every encoding class, it makes instructions at
every operand boundary and on both sides of it, systematically and at random from the seed.
That includes every bitmask pattern (5334 at 64 bits and 1302 at 32, defined from element size,
run and rotation, not from the encoder, in hexadecimal and both decimal spellings), every
`(immr, imms)` at 32 bits (and at 64 in large mode), every `tbz` bit, condition, prefetch
operation and register-branch register, and literal displacements at both ends of each branch
field. Each sample is printed with Kraken's printer and sorted by `checkInstr` (every feature
on):

* **Accepted** samples are assembled (`as --fatal-warnings`, after `.arch_extension pauth`):
  - the word and the relocations must equal the encoder's fragment exactly (there are no
    alternative encodings). Branch and `adr` targets at local labels are resolved at `as`'s
    addresses; `adrp` and `:lo12:` of a local label are a relocation against `.text`, as `as`
    leaves them;
  - `.text` must be exactly the accepted words, each label at four bytes per accepted sample
    before it;
  - `readelf -rW`'s relocations must all parse, as many as its section headers declare;
  - fully resolved, with the external symbols placed far, near, and at each field's ends (the
    last target in reach and the first out of it either way, and a misaligned branch target or
    `:lo12:` access), our fragment and `as`'s word with its relocations must give the same word.
    Whether a placement can resolve is computed independently, from AAELF64's field ranges and
    alignments: both sides must resolve where it says so, and both must fail where it does not;
  - the instances with a fixup against an external symbol are linked by `ld`, with the symbols
    defined in their middle, and each linked word must equal our fragment resolved at the linked
    addresses. So are 47 far samples, linked only: branches, `adr`, `adrp` and `:lo12:` naming
    absolute symbols (`ld --defsym`, with `-Ttext` above 4 GiB) at the last word in reach either
    way and well inside. This checks every instruction relocation kind's field, high bits
    included, against `ld`;
  - the GOT forms (`adrp Xd, :got:s`, `ldr Xt, [Xn, :got_lo12:s]`, of the global `ext` and
    `ext2` only: to a local label `ld` mislinks them) are accepted samples like the others, their
    fixups resolved with each symbol's GOT slot apart from it (and at the ends of `ADR_GOT_PAGE`'s
    reach, and misaligned for `LD64_GOT_LO12_NC`). In the link, `.got` is placed at 8 GiB
    (`--section-start`), and each GOT fixup is resolved at the one `.got` slot that `ld` filled
    with the symbol's address (`objcopy` of `.got`, its address from `readelf -SW`): the linked
    words must equal ours and decode to an `adrp` to that slot's page and an `ldr` of its low
    bits, and the link must have no dynamic relocation (`ext` and `ext2` are defined in the
    link, so `ld` resolves them itself and fills their slots statically; and it does not relax).
    Six far GOT samples, in sections placed at the last page in reach of `.got`
    forwards and exactly 4 GiB back, check the page arithmetic at those in-range ends (`ld` does
    not check `ADR_GOT_PAGE`'s range, so there is no out-of-range link sample). The misplaced
    GOT modifiers (in a store, a narrower or signed load, `prfm`, `add`, with writeback, in a
    pair, with an addend) are refused samples. In a store, a narrower or signed load or `prfm`
    (the unsigned offset, of a bare symbol) `as` must assemble them, with `LD64_GOT_LO12_NC` all
    the same (a documented refusal, so that a misprinted modifier `as` rejects is a failure, not
    an expected rejection); the others `as` rejects, or assembles likewise. The addend forms
    (`:got:ext+8`, `:got_lo12:ext+8` in GNU's own syntax, which Kraken cannot print: the
    AST's GOT operators take no addend, and a sum around one prints as `(:got:ext + 8)`, a
    refused sample) are a raw fixture
    of the script: `as` must accept them with an addend of 8 in both relocations, and `ld`
    must link them as without it, to `ext`'s own slot, with no slot holding `ext+8` (why the
    checker refuses an addend; the fixture ends with a flagless `.note.GNU-stack`, and its image
    must be a static executable in the loader's view);
  - the TLS forms (milestone 20, step 20.7: every kind of the encoder's table, of `ext` and
    `ext2`, at both widths of `add`, and the local-exec ones with addends of both signs and
    both shapes, `s+a` and `s-a`, as Kraken prints them) are
    accepted samples like the others: `as`'s words and relocations must be ours, and fully
    resolved with supplied tables (the thread-pointer offsets, their GOT slots and the
    descriptors, apart from the symbols, at the ends of each page kind's reach and of
    `TPREL_HI12`'s `[0, 2^24)`, and misaligned for the 64-bit loads) both must give the same word,
    decoding to `normalise`. The printer's rules accept them (step 20.9, and the local-exec
    addends since step 20.4). The misplaced TLS modifiers are refused samples, and the
    ones `as` assembles (a low-12 operator with `lsl #12`, `:tprel_hi12:` without it, a
    GOT-indirect or descriptor `_lo12` operator in another load or store, those with an addend,
    a `:tprel_lo12_nc:` `ldr`) are
    documented refusals, which `as` must assemble with the relocation named;
  - the accepted TLS instances (step 20.12, stage `tlslink`; 544 in quick mode) are linked by
    `ld`, by model, into seven images: a static executable, where every descriptor and
    initial-exec reference relaxes to local-exec; shared libraries, with the local-exec ones,
    keeping the descriptor or initial-exec references, against global and against local
    definitions of `ext` and `ext2`, and both together, where `ld` relaxes the descriptor to
    initial-exec; and a PIE against a shared library defining `ext` and `ext2`, where the
    descriptor relaxes to initial-exec of the library's symbols. Dynamic relocations
    are allowed there. The tables of `withLink` are read from each image: the thread-pointer
    offsets from the TLS segment's alignment and the symbols' offsets (AArch64's variant I, the
    first byte at `align_up(16, p_align)`), the GOT slots and descriptors from the one
    `R_AARCH64_TLS_TPREL64` or `R_AARCH64_TLSDESC` that names each symbol, or for a local
    definition has no symbol and the symbol's offset as its addend. A word `ld` keeps must be
    our fragment resolved with them, decoding to `normalise`; a relaxed word must be the
    relaxed instruction, encoded from the sample's resolved values and registers (`movz Xd`,
    `movk Xt` of the `adrp`'s and the `ldr`'s registers for initial-exec to local-exec; `movz x0`,
    `movk x0`, `nop`, `nop` for the descriptor to local-exec; the `adrp`'s register,
    `ldr x0, [Xn]` with the sample's base register, `nop`, `nop` to initial-exec: 2.42, 2.45.1
    and 2.46 alike); and each image's dynamic relocation rows, of every kind, must be exactly the
    rows its instances' slots and descriptors use, each matched whole (type, offset, symbol,
    addend), every relocation the dump's section headers declare must be such a row (none
    skipped, a packed relative one included), and no two rows' storage may overlap (16 bytes
    for a descriptor, 8 for any other slot). The shared and PIE links are `-z text`. Each image
    must be its kind in the loader's view (`tests/aarch64/elf_view.py`, which reads the ELF
    header, the program headers and the dynamic tags through `PT_DYNAMIC`, as the loader does),
    with no `TEXTREL` and one `PT_GNU_STACK` of exactly `RW` (each image's source ends with a
    flagless `.note.GNU-stack`, as the printer's programs do):
    - the static executable `ET_EXEC` with no `PT_INTERP` and no `PT_DYNAMIC`; the same object
      linked `-pie`, and linked against the library with `--no-dynamic-linker`, must each fail
      that check;
    - the shared libraries `ET_DYN` with `PT_DYNAMIC`, not `DF_1_PIE`;
    - the PIE `ET_DYN` with `DF_1_PIE`, `PT_INTERP` and `PT_DYNAMIC`, needing the library that
      defines `ext` and `ext2`. `ld` relaxes the descriptor alike in a shared object linked
      without the library, and in a PIE with no interpreter, which no loader would start to load
      the library, so the same object linked `-shared` without the library, and linked `-pie`
      against it with `--no-dynamic-linker`, must each fail that check.

    The relocations the loader sees (the tables `DT_RELA`/`DT_RELASZ` and `DT_JMPREL`/`DT_PLTRELSZ`
    point to, through `PT_DYNAMIC`) must be exactly the relocation sections whose dump the stage
    reads, with no `DT_REL` or `DT_RELR`. They are read from the ELF, since 2.46's `readelf -rD`
    prints no rows for a `DT_JMPREL` table without `DT_RELAENT`. The controls are the desc image
    with `DT_PLTRELSZ` set to 0, with its `PT_DYNAMIC` header removed but its sections intact,
    with `DT_SYMTAB` one symbol on, and with a second `DT_PLTREL`, and the IE image with
    `DT_RELAENT` 8, and with a second `DT_RELAENT` of the same 24; each must fail. Each second
    entry is appended in a spare dynamic slot of the image relinked with
    `--spare-dynamic-tags 1`, so no control depends on a tag ld may leave out, such as `DT_HASH`
    under Ubuntu's default `--hash-style=gnu`. The rule also
    requires `DT_RELAENT` 24 with `DT_RELA`; the table's first `DT_RELACOUNT` rows relative ones
    with no symbol (the loader applies that many rows as `R_AARCH64_RELATIVE` without reading
    their type; later rows, relative ones included, it applies by their type); each relocation
    section's linked symbol table, through which the dump names the rows' symbols, the one at
    `DT_SYMTAB`, and its strings those at `DT_STRTAB`; every tag but `DT_NEEDED`, `DT_AUXILIARY`
    and `DT_FILTER` at most once, whichever check reads it; and no tag the view does not model. Each control of the loader view must fail with exit 1 and exactly its own
    failures, the PIE without an interpreter for its missing `PT_INTERP` alone. Five more controls run with it: a shared library
    with a preemptible word in `.text`, linked `-z notext`, must fail the kind check with exit 1,
    exactly for its `TEXTREL`, and `-z text` must refuse it with "read-only segment has dynamic
    relocations"; an extra `R_AARCH64_TLS_DTPMOD64` row, or an extra `TLSDESC` row for another
    symbol at a fresh offset, in an image's dump must each be the stage's one failure, with
    exit 1; `ext2`'s descriptor row moved to `ext`'s must fail the storage check once, every
    other failure at an access to `ext2`; and a `.relr.dyn` section of one packed relative
    relocation, as `readelf` prints it, must fail only the declared count;
  - `objdump` of `as`'s object and of our words (written as `.inst 0x…`, with our relocations as
    `.reloc`) must be the same, line by line. `objdump` prints the preferred aliases, so the
    comparison is between two `objdump` outputs, not with the input; each word must disassemble
    to one known instruction.
* **Refused** samples (refused by `checkInstr`): `as` must reject each one, or accept it as a
  documented refusal (the tables of "Refusals"). Each refusal is checked against the sample's own operands, not the
  checker's error, so a checker that wrongly refuses a good form shows up. For each, `objdump`
  must show one of the expected mnemonics for `as`'s word, and for a modifier, a TLS descriptor
  call, a literal load or `:lo12:` with `lsl #12`, its relocation with its symbol and addend. A
  rejection is `as` exiting 1 with an `Error:` (or, being fatal, a `Warning:`) at the sample's
  line; anything else fails. Any other sample `as` accepts is a gap, and fails.
* **Feature-gated** forms (`retaa`, `retab`): `as` must reject them without
  `.arch_extension pauth`, and the checker without `pauth`.
* **The printer's rules**: `instrIssues` must accept every accepted sample.
* **The decoder**: every fully resolved word (ours, `as`'s at each placement, and `ld`'s) must
  decode to `normalise` of the sample.

Integer `adrp` targets are not generated: GNU `as` refuses them, and the printer's rules do too.
Each binutils directory must hold all six tools (`as`, `ld`, `objcopy`, `nm`, `readelf`,
`objdump`), each run checks that every tool it finds on `PATH` is from its directory, and the
tools run in the C locale, since their messages are parsed.

**The data oracle** (`tests/A64DataOracle.lean`, `lake exe a64-data-oracle`, driven by
`tests/aarch64/data-oracle.sh [quick|large] [SEED]`, step "AArch64: data oracle", in quick mode;
the nightly run runs it in large mode with Ubuntu's AArch64 cross binutils on the x86-64 runner)
is the AArch64 instance of the data oracle's core (`tests/DataOracleCore.lean`, shared with
x86-64's `tests/DataOracle.lean`). It generates programs of every data item, section kind,
symbol binding, visibility and type, checks each with `check` under a target (non-PIC, non-PIC
with `--assume-copy-relocs` and `--assume-canonical-plt`, PIE, PIC, in turn), prints the checked
program, assembles it with `as --fatal-warnings`, and compares the object (`readelf`, `objdump
-s`) with a layout model computed independently of the printer:

* the object's sections: exactly one of each name the model has, exactly one of each default
  `.text`, `.data` and `.bss` it leaves out (empty, of its type and flags), and
  metadata (relocations, symbol and string tables, notes, `.eh_frame`, `.debug_*`);
* every section's type, flags, entry size, alignment (a section holding an instruction is at
  least 4-byte aligned) and contents: instructions' bytes (the encoder's fragment, relocated
  fields zero, RELA), and code padding as zero bytes to the word, then `nop` words;
* every symbol; the mapping symbols `$x` and `$d` (and `$x.…`, `$d.…`) as the runs of code and
  data they mark, which must be the model's byte by byte over the whole section, the local
  commons `as` places in `.bss` included (a repeated mark, as `as` writes `$d` at the zero
  padding after data, changes nothing; marks of both kinds at one offset fail, the section's
  end included), each local, of size 0 and of type `TLS` in a thread-local section, a code
  mark at a multiple of 4; one symbol table entry per declared name, in the one symbol table;
* every relocation (`R_AARCH64_*`, offset, symbol or section offset, addend), the GOT ones
  against the symbol, each target found by its symbol index and each relocation's section by its
  relocation section's `sh_info` (the one nonempty header at the heading's offset; one in a
  section neither the model's nor metadata fails, and a program section's must be `RELA`; every
  relocation section links to the symbol table, and a nonempty one's heading declares as many
  entries as are parsed and as its size holds): both the draft's expectations and
  the checked program's own fixups
  (`itemFixups` at `Layout.finalLayout`'s offsets, less those `as` resolves), normalized as
  `as` folds them (a label of a mergeable section kept as the entry and the addend when the
  addend is nonzero or the word is PC-relative, as `tests/elf/compare.py` does), so that the data oracle also checks the
  assumption that `itemFixups` are `as`'s relocations;
* every instruction whose fixups `as` resolves all (none, or a branch or `adr` within its
  section), and every data word whose `PREL32` or `PREL64` `as` folds (its site and kind), from the very
  `itemFixups` entries the relocation comparison splits: the library's fragment resolved (`Fragment.resolve`) at its offset of `Layout.finalLayout` must be `as`'s bytes;
  and `Layout.finalLayout`'s offset of every item the model's (a relaxed instruction's parts 4
  bytes apart from the draft item's place), its size of every section the model expects (a `.bss` made for local
  commons alone included) the object's, its folded words the model's, and its place of every
  label (the local ones `as` leaves out of the symbol table included) the model's, and its
  offset of every local common the model's and the object's symbol's;
* exactly one `.note.GNU-stack`, with no flags, and no property note.

Only programs the checker accepts are assembled: a random program's data words the checker
refuses under its target (a direct reference to a preemptible name, `ABS32` under PIE, a fold to
a weak label, …) are replaced by constant words of the same width first, and the counts are
reported; a word every target must accept by construction (an absolute word in a writable
section, or a PC-relative one in any allocated section, thread-local ones included, to a local
or hidden label of a section that is not thread-local, within it, a PC-relative word or a
difference from a non-allocated section too, to a label of a non-allocated one as well; under non-PIC an absolute word in any section too, a non-allocated one included; a 4- or 8-byte
difference of two such labels of one section that is not mergeable, or a narrower one that
cannot overflow; under non-PIC an `ABS64` word in writable data to an extern object; an `ABS64`
word with no addend in writable data to an undefined weak name that is not thread-local, under
non-PIC an object or a hidden one) is never
replaced: its refusal fails. Fixtures cover every relocation kind in scope with symbols and addends under each code
model and with the opt-ins (`b` and `bl` with addends included, to a global and a local function of
another section, the GOT to an undefined weak name, words in `.tdata` to ordinary names, `ABS32`
ones forced by an `adrp`, words in custom thread-local sections, PC-relative words in
read-only sections under PIE and PIC, a `PREL32` or `PREL64` word as the only reference that
forces a copy relocation or a canonical PLT entry, `.tdata` `ABS64` words to preemptible names
under PIE and PIC, label differences under every code model, `ABS64` words to an extern
object under plain non-PIC, `ABS64` words to undefined weak names under each code model, relocations in reopened thread-local sections, PC-relative words before code in an executable
section, PC-relative words, and under non-PIC absolute ones, in a non-allocated section to allocated and non-allocated labels, relaxed
label differences stored in another section; the generator keeps
its absolute and PC-relative draws in thread-local data, where x86-64's replaces them), the branches and `adr` `as`
resolves, label differences of 1 to 8 bytes, a branch `check` relaxes (with a relocation, a
label difference and an alignment after it, against the relaxed layout), the mapping runs and
alignments, the thread-local sections, the binding combinations, strings, names and `.comm`
items. The checker's refusals are tested too: programs it must refuse, each with its reason, and
whether `as` accepts the unchecked program (it accepts most of them). There is no direct-object
comparison until the object writer (milestone 22). `LXA_A64_EXTRA_BIN` reruns it with each
directory's `as`, `readelf` and `objdump`, as for the encoding oracle.

**Branch veneers** (`tests/aarch64/veneer.sh`, step "AArch64: branch veneers") links an
out-of-reach `bl f+4` and `b f+8` with `ld` and checks, in the disassembly, that the branch
targets the veneer's entry and the veneer goes to `f` plus the addend, as `LinkModel.relocSym`
models it; that with `bl f` and `bl f+4` both calls go through one of the two veneers (one to
`f`, one to `f+4`), the hazard of "The range theorem", so that a change in
`ld` shows up; and that through a PLT entry `bl ext+4` goes to `ext@plt+4`.

**The CLI** (`tests/cli-smoke.sh`, `tests/json/run.py`, and `tests/aarch64/cli.sh`, step
"AArch64: CLI output assembles"). `tests/cli-smoke.sh` checks the exit codes. `tests/json/run.py`
runs the CLI on the AArch64 cases of `tests/json/cases.json` (each option of "The AArch64 backend
of the CLI", the features, the code models) and on every fixture of `tests/json/aarch64/` (decoded,
rejected or written, as `tests/json/aarch64/cases.json` says, with the expected diagnostics),
checking that a second run writes the same source, and validates every fixture against the
schema. `tests/aarch64/cli.sh` assembles, with `as --fatal-warnings`, every source the CLI writes
for those cases; a case's `a64source` must start the source, its `a64relocs` must be the
object's relocation types, its `a64fixups` the object's relocations (type, offset, symbol and
addend), and its `a64run` links the object with `gcc` and the given `-pie` or `-no-pie` (and
with a shared library built from its `dso`, an assembly file; or, with `main`, links it
`-shared` and runs `main`, an assembly file, linked against it) and runs it for its expected
output, after checking the linked `main`'s instructions (`disasm`, `disasmAbsent`: regular
expressions over `objdump -d`; `disasmSeq`, `disasmSeqAbsent`: consecutive instructions, in
order), the executable's dynamic relocation types (`dynRelocs`) and,
with `main`, the linked library's dynamic relocations by type and symbol (`libDynRelocs`) where
the case gives them: `valid/hello.json` prints `hello` as non-PIC and as
PIE.

**End to end** (`tests/aarch64/e2e.sh`, step "AArch64: end to end"). The programs of
`tests/aarch64/e2e/` are written by the CLI, non-PIC and with `--pie`, assembled with `as
--fatal-warnings`, linked with the C driver `e2e.c` by `gcc` with `-fno-PIE -no-pie` and `-fPIE
-pie` (always explicit: Ubuntu's GCC builds PIE by default, the cross GCC does not; the
executable must be a dynamic executable or a PIE in the loader's view, `elf_view.py check`) and run under `${LXA_EXEC:-}`, every assembler's objects in
both modes; the driver checks every result against C's and the run must exit 0. Each object must
have exactly its expected relocation types:

* `sum.json`: a framed function (`stp x29, x30, [sp, #-32]!`, `mov x29, sp`, the callee-saved
  pair `x19`, `x20`), a loop of post-index `ldr` and `subs`/`b.ne`, a `bl` to the driver's C
  function `scale`, and a global counter through `adrp` and `ldr`/`str :lo12:`
  (`ADR_PREL_PG_HI21`, `LDST64_ABS_LO12_NC`, `CALL26`);
* `bits.json`: logical immediates (64-bit, 32-bit, `0xfffffffe`), `ubfm`/`sbfm`/`bfm` (`ubfx`,
  `sbfx`, `bfi`, `lsl`, `asr`), `csel`/`csinc`, `madd`/`smulh`/`udiv`, `clz`/`rev`, on fixed and
  1000 pseudo-random operand pairs (no relocations);
* `relax.json`: a `tbz` across 40 KiB and a `b.ne` and a `cbz` across 1.1 MiB of `.zero`, in the
  function, each either taken or falling through to a `b` over the zeros, so that both outcomes
  of every relaxed branch run. The printed source must have exactly those three branches relaxed
  (`tbnz w0, #0, #8; b .Ltbz`, …), and a near `cbnz` not, and in the assembled object
  (`objdump -d`) each relaxed branch's target must be out of the original branch's reach, so the
  relaxation was needed.

Each run is bounded by `timeout` (`LXA_E2E_TIMEOUT` seconds, default 120). The operands are
chosen so that likely mistakes change a result: sums that need the high word, a `madd` addend and
a `csel` choice distinct from the other operands, and far-branch inputs whose low 32 bits are
zero. Not done: random straight-line programs run under Kraken's semantics and under QEMU,
comparing the final registers.

**The link oracle** (`tests/A64LinkSample.lean`, `tests/A64LinkOracle.lean`, `lake exe
a64-link-oracle`, driven by `tests/aarch64/link-oracle.sh`, step "AArch64: link oracle"; step
16.9 of milestone 16). The AArch64 counterpart of x86-64's link oracle. The Lean program checks
each sample with the full `check` (the verdicts listed with it; a refusal must report the
listed error at exactly the listed positions, so at both instructions of an `adrp` pair) and
writes its source; the script assembles, links and runs, every program bounded by `timeout`
(`LXA_LINK_TIMEOUT`, 120 seconds by default):

* `sample cm`, for each code model: every kind of name (undefined, global, hidden, local,
  common, undefined weak of default and hidden visibility, a weak definition, a hidden import
  defined in another object of the link, an untyped import; data and functions) by every emitter (`dataAddr`,
  `dataLoad` with and without `aligned`, `funcAddr`, `call`, into several registers; the
  unaligned load also of an object at 4 modulo 8; the loads of the weak object where it is
  present), and 8-byte words in `.data`. It is linked `gcc -no-pie`, `-pie -Wl,-z,text`, and
  `-shared -Wl,-z,text` with a PIE harness that interposes the library's globals and defines its
  weak function and weak object; each also with another object whose strong definitions replace
  the weak ones; the executables also against a provider library of their imports, where there
  must be no `R_AARCH64_COPY` and the imports must stay dynamic (`GLOB_DAT`, `ABS64` or
  `JUMP_SLOT`). Every access must agree with C, a skipped weak call included.
* ELF hygiene, on the output of every successful link: the link's kind of image in the
  loader's view (`tests/aarch64/elf_view.py`: a dynamic executable, `ET_EXEC` with `PT_INTERP`
  and `PT_DYNAMIC`, for `-no-pie`; a static one, with neither, for `-static`; a PIE, `ET_DYN`
  with `DF_1_PIE`, `PT_INTERP` and `PT_DYNAMIC`, for `-pie`; `ET_DYN` with `PT_DYNAMIC` and
  without `DF_1_PIE` for `-shared`), no `TEXTREL` (through `PT_DYNAMIC`) and one
  `PT_GNU_STACK` with flags exactly `RW` (both rules of `elf_view.py check`). Every AArch64
  harness checks every image it links this way, as its kind: the toolchain check, the CLI and
  end-to-end runs, the veneer probe, the frames, calls, builtins, blocks, jump-table, PIC and TLS
  harnesses, the link oracle and the encoding oracle (whose provider `libtlsext.so` is checked as
  soon as it is linked, with a control built with its stack note flagged executable, and whose
  `link.s` and GOT-addend images, from sources ending with a flagless note, are static
  executables). And on every object the script assembles or compiles on its own one
  `.note.GNU-stack` section, empty and with no flags (`elf_view.py stacknote`; the C harnesses
  compiled within a link are covered by their output's `PT_GNU_STACK`). That object rule is the
  printer's own promise (`VerifiedAsm/Program/Print.lean`: every program ends with the note), so
  every harness that assembles the printer's output applies it to each such object, whatever a
  link's other inputs would make up for: the CLI, end-to-end, printed, layout and data-oracle
  checks, and the frames, calls, builtins, blocks, jump-table, PIC and TLS harnesses (whose
  control is `gen_dyn.s` without its note, which must fail it exactly once).
* The negatives: references `check` refuses under `--pie` or `--pic` that `ld` refuses too, each
  with its diagnostic (`which may bind externally`, `R_AARCH64_ABS32 against a local symbol`,
  `read-only segment has dynamic relocations` under `-z text`).
* The `ld` facts of step 16.0 that the rules rest on, most of them references `check` refuses
  although `ld` links them silently: `adrp` to an absent hidden weak name gives a nonzero address
  under every link type, and so does `PREL32` in `.rodata` (`-no-pie`, `-pie` and `-shared`);
  to a default-visibility one under `-pie`, `ld` links `PREL32` in `.data` (a nonzero address)
  and refuses it in `.rodata`; under `-shared`, `:lo12:` alone and `PREL32` in `.data` to a preemptible
  definition bind to the library's own (compared with the address of a non-preemptible alias
  of it); a GOT form to a local label holds the section's start;
  `bl` to an undefined weak name of default visibility becomes a `nop` in a static link and goes
  through a PLT entry (with a `JUMP_SLOT`) in a non-PIE one; and a GOT load of a hidden
  definition is not relaxed (it still loads from `.got`).
* Copy relocations and canonical PLT entries (`--assume-copy-relocs`, `--assume-canonical-plt`,
  non-PIC): `copySample` and `pltSample`, linked against their libraries (and `pltSample` also
  against one whose function is untyped), give exactly the expected `R_AARCH64_COPY` relocations
  and canonical entries (`UND`, `STT_FUNC`, the value of the PLT entry), with pointer equality
  between the sample, C and the library; `copyCases` and `pltCases`, one reference each, give
  exactly the listed outcome (a copy or not, the canonical entry or not, or the listed `ld`
  failure; a `:lo12:` alone in writable code gives a function its canonical entry, but is refused
  for an object) and the expected linked value of their data word: a static word holding the copy's or
  the PLT entry's address when the case reaches one, and otherwise a dynamic relocation.
* Veneers: `veneerSample` calls between `.text` and a section placed 512 MiB away, non-PIE and
  PIE; both calls must go through `__*_veneer`s that write only `x16` and `x17` (a load only
  from a base of `x16` or `x17`, with no writeback), and it must
  return the right value.
* The edges of the ranges, linked with `ld` alone: `ADR_PREL_PG_HI21` at ±4 GiB, with and without
  an addend (`ld` checks it exactly; where it links, the `adrp` must reach the expected page),
  `ADR_GOT_PAGE` one page past the window (`ld` links it, and the page displacement of +4 GiB
  wraps to -4 GiB: the `adrp` reaches exactly the page 8 GiB below `.got`'s, so the window is a
  hypothesis), and `PREL32` at its exact endpoints, `S + A - P` from `-2^31` to `2^31 - 1`
  (where it links, the word must hold `S + A - P`).
* The TLS samples (`tests/A64TlsLinkSample.lean`, step 20.12), each accepted by `check` under
  `nonPic` with exactly the note line the case lists, at the access's `:tprel_hi12:` item, for
  its symbol, with its exact lower bound on `TPREL` (flagged when out of range), or none for a
  weak definition, linked `-no-pie`: local-exec at the last offset in range (`TPREL` `0xffffff`, run),
  one past it (`ld` refuses it with "relocation truncated to fit" naming the symbol and its
  section), a 64-aligned `.tdata` (`TPREL` `0x40`), a weak definition overridden by another
  object's strong one (in range, run; and placed out of range, refused), and 16 MiB of padding
  in a section of its own, refused, and the same object linked in range with `--gc-sections`
  (one object, two links: only the collection changes the verdict; that link's `PT_TLS` must
  be `.tbss.v`'s one byte alone, `p_filesz` 0 and `p_memsz` 1, so padding kept after it fails).
  Each linked `TPREL`
  is read from the disassembly and compared with the expected one, and a run prints its marker
  only when the address, the value and a write agree with C. The negatives are references
  `check` refuses that `ld` refuses too, each with its diagnostic: local-exec to a name a shared
  library defines (`-no-pie` and `-pie`), and to an undefined name. `check` must refuse each
  exactly once at each of the access's two relocated items, its `:tprel_hi12:` and
  `:tprel_lo12_nc:` adds, with the diagnostic for a name not defined in the program (the
  control, on the matcher: the same errors without the `:tprel_lo12_nc:` add's diagnostic,
  against both positions, must fail that check). A case that
  runs must read and write inside its symbol's object (`lx_v+1` of a two-byte `lx_v`), both as
  the program declares it and as assembled. Every case, linked or refused, is checked before its
  link against one declarative expectation per object, the script's own table: every TLS
  section (type, its whole flags mask, size and alignment, and its bytes, by each 8-byte chunk
  that is not zero), every TLS symbol, every symbol that is not local (each global, weak or
  undefined name the object defines or references: `lx_f`, global, default, a function of its
  words at `.text`'s start, and any import) and every symbol a recorded relocation names
  (binding, visibility, type, section or `UND`, value and size), every relocation of a TLS type, against a
  TLS symbol or into a TLS section, the words of each function such a relocation lies in, before
  relocation, and every relocation of any type whose written bytes (`r_offset` to `r_offset`
  plus its type's width) meet such a function (type, symbol and signed addend, and the function
  and offset it applies at), as the assembler wrote them: the records cover every byte and every
  relocation of each TLS section and of each such function. A relocation that crosses one's
  bounds, or whose width is not known, is a record of its own that no expectation holds. `elf_view.py tlscheck` compares the object's whole set of such records
  with it exactly, so no field of a record goes unchecked, and a symbol lying outside its
  section's bytes is a record of its own that no expectation holds. The table fixes, for
  instance, the access object's `lx_f` as `mrs x0, tpidr_el0`, the local-exec pair at
  `lx_f+0x4` and `lx_f+0x8` to `name+K`, and `ret`, each
  definition's binding (a global one, or for the weak cases a weak one and the other input's
  strong one) and declared size, losing weak definitions included, and `le-edge`'s `lx_v` at
  `0xffffef` in a `.tbss` of `0xfffff0` bytes, so its thread-pointer offset is `0xffffff`;
  `le-over-addend`'s layout must be exactly `le-edge`'s, and its pair the same but for the
  addend `+1`, so that addend is what overflows. For a case that runs, the definition the link
  takes must have `K < st_size` for the byte at `name+K` the C main reads and writes. The
  controls are copies of `le-edge-addend` with `.size lx_v, 1`, with `lx_v`'s storage one byte
  short, and with its low relocation to `lx_v+4097` (`LO12_NC` masks the extra `0x1000`); of
  `weak-over` with its weak `lx_w` declared nine bytes of its eight, and without its `.size`; of
  the refused `le-over` with `.size lx_v, 2`, one byte reserved, and without its `.size`; of
  `weak-over-far` without its weak definition; of `le-over-addend` with its low relocation to
  `lx_v-1`, with its padding one byte longer (so `lx_v` alone would overflow), and with its
  `mrs` writing `x1`; of `gc-pad` with its `.tbss.v` flagged `SHF_GNU_RETAIN` (`"awTR"`); of
  `weak-over` with its `lx_w` initialised with a local `.bss` address (an `R_AARCH64_ABS64` in
  `.rela.tdata`), and with it initialised 1 for 0; of `le-align64` with its last byte changed,
  outside the one byte C reads; of `le-edge` with an `R_AARCH64_ABS32` at `lx_f`'s `ret`, which
  the link would overwrite, and with its `lx_f` exported weak; of `le-over` with an
  `R_AARCH64_ABS64` starting four bytes before `lx_f`, whose eight bytes overwrite its `mrs`; and
  of the `le-undef` negative with its pair moved after the `ret`.
  The strong definitions or the
  refusal would mask each; each must fail its check, with exactly its own missing and extra
  records. That library must define
  the name, as global TLS, in its dynamic symbols, and an initial-exec access to it must link
  and read its value, so the first two are not the third; and since `ld`'s diagnostic for them
  is the same without the library, each negative links with `-y` of its name, whose trace must
  show the library's definition for the first two and none for the third (the control, the
  first without the library, must fail that check). A refused link has no output, and `ld`'s
  diagnostic does not depend on the mode, so every refused TLS link, case or negative, is paired
  with a twin: the same flags and inputs, byte for byte, with the access object's local-exec
  pair replaced by initial-exec (to `lx_d` for the undefined-name negative). The twin is read as
  `as` reads the source, not by its spelling: statements as mnemonics and comma-separated
  operands, each without its blanks or optional `#` (`lsl #12`, `lsl 12`, or no shift, which `as`
  infers and `lx_f`'s words check), each `label:` prefix a statement of its own, so it rewrites
  exactly the one pair (labels and symbol declarations, which emit nothing and which the
  printer's `declsAtUse` puts after a name's first use, and `.file`, `.loc` and `.cfi_*`
  directives, which write only their own sections, may come between its adds; any other
  statement there, `.p2align` included, is refused; labels are never moved or duplicated), and
  the source must have no other `tprel` operand outside a string literal. That reader is
  `tests/aarch64/asm_edit.py`, and it makes every control's copy of a fixture that changes a
  statement (the access, an initialiser, a label, an instruction found by its operands), in
  both harnesses; a respelling control picks a spelling that is not the source's. Its
  `--twin-of` check holds each twin to its source statement for statement (a `//` comment and
  a `;` between statements are recognised only outside string literals, as `as` reads them): every other
  statement (label, directive or instruction) in order and with the same text, and the pair's
  two replaced by the initial-exec three, nothing else. Both objects' TLS
  records, as assembled, must be exactly the case's expectation: with the local-exec pair in the
  refused object, and in the twin the initial-exec pair at the same offsets to the same `name+K`
  (or to `lx_d`), `lx_f`'s words those of the initial-exec sequence, and the name undefined
  there, global, default and TLS; and both must have a `.note.GNU-stack` without flags. The twin must
  link, to an output of the intended kind in the loader's view (a dynamic executable, or a PIE for
  the `-pie` negative) that passes the hygiene check of every other output (an `RW` `GNU_STACK`,
  and no `TEXTREL`), and the two links' `ld` argument vectors must be equal. They are captured as
  `ld` receives them, NUL-separated, by a wrapper first on `gcc`'s `-B` path (as `ld.bfd`, with `-fuse-ld=bfd`) that then runs the
  real `ld`, so nothing is parsed: the real `ld`, on the twin's real output, shows the mode.
  The pairs' controls: `-pie` followed by `--no-pie`, by `-G` (which `ld` takes as `--shared`),
  and by `--unique` (its argument optional) and `--no-pie`, must each be caught by the twin's
  kind; an rpath holding ` -pie ` must change nothing; and a flag given to the refused link
  alone must fail the argument vectors' comparison, and only it; the pair spelled with `#` before
  both operands and the shift, respelled (a tab, blanks around a comma or none, `lsl 12`, the
  mnemonic and operator in capitals), with the high add's shift left to `as`, with `lx_d`'s
  declarations between the adds, and with `.loc` and `.cfi_startproc` between them and a
  `.rodata` string spelling `:tprel_hi12:lx_d`, a `;` and a `//`, must each pass; that last
  pair, its twin with the `.loc` or the string dropped, or the string's text after its `//`
  changed, must fail at the twin's statements alone; the pair without its `.note.GNU-stack` must fail at both objects'
  stack notes; only the low relocation retargeted (`lx_d+8`, and `lx_d-8`, `ld`'s
  diagnostic unchanged) must fail at the refused object's relocations; and a word naming libc's
  `stderr` in the `-pie` negative's `.text`, after its function, must fail at the twin's hygiene
  alone, for its `TEXTREL`. The cases and negatives
  must be exactly the script's own table, by name, link, verdict, `TPREL` and diagnostic, and
  each must reach its verdict; every TLS link runs traced (`gcc -v -Wl,-v`), and the `ld` it runs
  must be `LXA_A64_LINK_DIR`'s, by path and version, or otherwise of the version on PATH. The two addend cases
  (local-exec at the edge and past it with addend 1) run too, as in the TLS harness.

With `LXA_A64_EXTRA_BIN`, the script runs again with each directory first on PATH and given to
`gcc -B`, so that its `as` and `ld` do the assembling and linking. The local gate runs 2.45.1 and
2.46, and every result is the same with 2.42. The nightly run also runs it on x86-64 with Ubuntu's
AArch64 cross toolchain and QEMU.

**The builtins and select harness** (`tests/aarch64/builtins/run.sh [quick|long] [SEED...]`, CI
step "AArch64: builtins and select harness", quick mode on the arm job and long mode nightly under
QEMU; milestone 19, step 19.3) runs the blocks of `AArch64Asm.Builtin`, `AArch64Asm.Select` and
`AArch64Asm.Const.MovImm` against GCC. `lake exe a64-builtins-gen SEED COUNT OUTDIR`
(`tests/A64BuiltinsGen.lean`) writes one function per case (an optional `cmp`, the block's code
from its verified fragment, then `ret`), each checked under `nonPic`, `pie` and `pic`: every
builtin at 16, 32 and 64 bits, `Select.gpr` and `Select.csel` at every condition and both widths,
`Const.movImm` in each of its forms, `trap`, and random cases with aliased registers. The C driver
(`driver.c`, through `bt_call` in `trampoline.S`) runs each from random registers and checks:
* `bswap` against `__builtin_bswap16/32/64`, and `clz` and `ctz` against `__builtin_clz`/`clzll`
  and `__builtin_ctz`/`ctzll` where the low bits are nonzero and against the width where they are
  zero (GCC's builtins are undefined there), on every single bit, edge values and random ones, with
  the bits above the width set;
* the selects against a C ternary, with NZCV from `msr nzcv` (all 16 values; the condition from
  the flag bits) or from the emitted `cmp` (edge pairs and random ones; the condition from C's
  comparisons of the values, and NZCV after the block against the subtraction's flags);
* `Const.movImm`'s constant;
* every result zero-extended in all 64 bits, every other register of `x0`–`x29`, `x30`, NZCV,
  `sp` and `d8`–`d15` (the callee-saved halves of `v8`–`v15`, entered with random values)
  unchanged, and `sp` 16-byte aligned at the call (QEMU does not fault on a misaligned `sp`);
* `trap`: `SIGTRAP` at its `brk #0x3e8`, the same word as GCC's `__builtin_trap()`, with the
  registers, NZCV, `sp` and `d8`–`d15` of the signal context as at the call, and, in a forked
  child with the default action and `RLIMIT_CORE` 0, death by `SIGTRAP` (the script also sets
  `ulimit -c 0`: QEMU writes a core file for a fatal guest signal otherwise).

`run.sh` computes the cases, runs and checks the driver must report, and its tallies of runs per
builtin and width and per select kind, condition, width and flag source (with the operands
differing both where the condition held and where it did not), from the generator's inventory,
which must hold exactly the directed families, each case of its kind and in its operand shape;
each table entry must call its own function (`bt_f<i>`, from a table `run.sh` writes from the
case count). The driver takes every tally from the values loaded for a run, and counts a run
only once it has reached its last check. The tallies must show every single-bit input, all 16
NZCV values, a whole-register zero in each narrow builtin case (not only a zero low half), at
least 20 random inputs in each builtin case that are no edge value and new in the case, and,
from the `cmp` cases with two comparison registers, every `cmp` edge pair (written out in
`run.sh`) as the operands the comparison saw at its width and at least 14 random operand pairs
in each case that are not two named values and new. With `LXA_A64_EXTRA_BIN`, every compile and
link that builds the harness runs traced (`gcc -v` with `-Wa,-v` or `-Wl,-v`, which print the
tool's version and go on): the assembler and linker it runs must be the directory's and print
that tool's own version. Before that, each of fifteen mutants (a block broken one way: a missing
`and` or `orr`, the wrong width, swapped operands, the inverse condition, a write to another
register, to NZCV or to `sp`, a wrong constant, `trap` as `nop` or `udf`) must fail with exactly
its listed classes of failure, after exactly its expected runs and checks, while its pristine twin
passes on the same inputs. A short run, a trampoline entering every block with `sp` off by 8 or
with `d9` changed, a function table with two entries swapped, and an inventory without a directed
case must each fail the check they target. `LXA_A64_EXTRA_BIN` reruns it with other binutils,
as above.

**The PIC and interposition harness** (`tests/A64PicHarness.lean`, `lake exe a64-pic-harness`,
driven by `tests/aarch64/pic-harness.sh [quick|long] [SEED]`, step "AArch64: PIC and
interposition harness"; milestone 19, step 19.9; PLAN.md, *Testing*, "PIC"). The AArch64 port of
x86-64's `tests/pic-harness.sh`, with thread-local data since step 20.12. Per variant the
generator writes a `pic` shared library `libgen.so`, accepted by the full `check`, whose own
data, functions and thread-local data (`.tdata`) have every binding (global, weak), visibility (default, protected, hidden) and interposer (none,
the executable, an earlier-loaded `libint.so`, or both). Every accessor is a `Frame.function`
(a leaf frame for an address or a load, a frame record for a call) whose body is
`CodeModel.dataAddr`, `dataLoad` (aligned and not), `funcAddr` or `call`, or for a thread-local
name `Tls.address`, the descriptor sequence (in a frame record, since it calls the resolver),
which returns the name's address in the calling thread. It also refers to the
executable's data, functions and thread-local data, to those of `liboth.so` (a `DT_NEEDED` of `libgen.so`), to
libc's `strlen` and `environ`, and to undefined weak names of default and hidden visibility,
absent or defined by the executable or `liboth.so`. Their calls use the nullable sequence, so an
absent one's call is skipped. Every name but a thread-local one also has an absolute 8-byte word
in `.data`. A C
`main.c` is linked against the libraries `-no-pie` and `-pie` (load order `libint.so`,
`libgen.so`, `liboth.so`), and as a PIE that `dlopen`s `libgen.so`, all three `-z lazy` (none is
bound at load time: no `DT_BIND_NOW`, `DF_BIND_NOW` or `DF_1_NOW`); each runs with lazy and with eager (`LD_BIND_NOW`) binding. The generator lists its
own symbols (`own.txt`: kind, visibility, binding, interposer, and the interposers' binding,
`global` or `weak`, or `-` without one) and weak references (`weak.txt`); the script checks the
lists against `gen.o` (every own symbol, undefined weak reference and weak name it has is
listed), pins variant 0's to every combination, and computes each executable's number of checks
from them by its own formula, which the run must report exactly.
The checks:

* every address, load and call agrees with C. A default-visibility name reaches its interposer
  (the executable before `libint.so`) from inside the library too, and a protected or hidden one
  reaches the library's own definition. At run time `dlsym` finds no hidden name that nothing
  interposes (C's lookup of it must give NULL); a hidden name with an interposer is instead
  checked to differ from the interposer C sees, with no `dlsym`. That no hidden name is
  visible to the loader at all is the `.dynsym` check below, which covers every hidden
  definition. The test values are 64-bit, with distinct nonzero halves and bit 31 set in the lower
  one, and each half alone determines the value (the index in bits 0-7 and 40-47, the source
  in bits 16-23 and 56-63), so a wrong-width, wrong-sign or wrong-offset access gives a
  different value. Every function address an accessor returns is also called, `strlen`'s
  included, and in the `-no-pie` executable the first function it defines for a weak
  reference (a strong definition, which `libgen.so` reaches through its weak reference) is placed
  at 4 GiB, so a nullable call must test all 64 bits of its pointer. The library's own
  definition of every default-visibility name with an interposer is also called (a function) or
  read (data) through `dlsym` on `libgen.so`'s handle, so code and data that no access reaches
  still run and are checked;
* no `TEXTREL` and one `PT_GNU_STACK` of exactly `RW` on any output; `libgen.so`'s loader
  relocation tables exactly the sections whose
  dump the checks read (`elf_view.py`'s relocation rule), and its TLS rows, counted, the loader
  tables' own;
* every requested variant is there, with all three executables passing both runs; every
  linked output is its kind in the loader's view (`tests/aarch64/elf_view.py`: a dynamic
  executable for `-no-pie`, a PIE with `PT_INTERP` for `-pie`, `ET_DYN` without `DF_1_PIE` for
  `-shared`);
* `gen.o` defines each own name with its binding, visibility and ELF type (`OBJECT` for data,
  `FUNC` for a function, `TLS` for thread-local data), and has each undefined weak reference undefined, weak and with its
  visibility;
* every fixture symbol's provider is pinned: the global definitions of each C fixture are
  exactly those the lists and the fixed externals put there. `main.c` has the own names the
  executable interposes on, the weak names defined there, `lx_exe_data`, `lx_exe_fn` and
  `main`. `libint.so` has the own names it interposes on and `lx_int_present`. `liboth.so` has
  the weak names defined there, `lx_oth_data` and `lx_oth_fn`. `liblate.so` has `lx_late`.
  `libgen.so`'s undefined `lx_` names are exactly the fixed externals and the default weak
  references. Each definition has its binding (an interposer's is the list's; variant 0's is
  its symbol's own, so there are weak and strong interposers; every other one global), default
  visibility and its ELF type (the list's kind: `OBJECT`, `FUNC` or `TLS`), in the objects;
  each import its binding, visibility and the type `ld` gives it (the definition's in
  `liboth.so`, which `libgen.so` is linked against, `TLS` for a thread-local external, and
  otherwise none); and each linked executable's `.dynsym` has the executable's definitions with
  their bindings. A control (variant 0): `libint.so` built with its first thread-local
  interposer of a `both` name not thread-local (the executable's definition wins, so no run sees
  it) must differ from its expected definitions at exactly that name's type. Each linked executable exports the executable's definitions (the `-no-pie` and
  `-pie` drivers with `--export-dynamic-symbol`), so the loader sees an interposer even of a
  protected or hidden name, which the library must not reach;
* `libgen.so` itself needs `liboth.so` (`DT_NEEDED`), and among its own definitions exactly
  the default and protected ones are dynamic symbols, each with that visibility and binding
  (besides those, it exports exactly `lx_ptrs`, the accessors by their names derived from the
  lists, the lazy-binding probe, each with its type, and the section symbols AArch64's `ld`
  adds);
* every lowering choice `CodeModel` makes is pinned in `gen.o`: its `.text` relocations are
  exactly the accessors' sequences, each inside its accessor and in order, as the script
  derives them from the lists. An indirect name (a preemptible own one, an import, a weak
  reference, `strlen`) is reached through its GOT slot (`ADR_GOT_PAGE`, `LD64_GOT_LO12_NC`).
  A protected or hidden own name is reached directly: `ADR_PREL_PG_HI21`, then
  `ADD_ABS_LO12_NC` for an address, and for a load `LDST64_ABS_LO12_NC` where the generator
  asks for the aligned form (exactly at an even index in `own.txt`), else `ADD_ABS_LO12_NC`.
  A call is a `bl` (`CALL26`), except to a weak reference, which uses the nullable sequence
  through its GOT slot. A thread-local name, whatever its visibility, is reached by the
  descriptor sequence's four relocations (`TLSDESC_ADR_PAGE21`, `TLSDESC_LD64_LO12`,
  `TLSDESC_ADD_LO12`, `TLSDESC_CALL`), against the name. Every addend is 0. A `JUMP_SLOT` or a
  `RELATIVE` alone does not show the lowering, since `ld` makes one for a GOT-loaded function
  and fills a GOT slot of a hidden name too. `gen.o`'s `.data` relocations are exactly
  `lx_ptrs`' `ABS64` words, in order, with addend 0;
* every instruction in `gen.o`'s `.text` is pinned (its `objdump` disassembly, with branch and
  page targets and the move-wide immediates abstracted): exactly the own functions and the
  accessors, each exactly its sequence, in the register the generator gives its target, with
  every operand 64-bit and the nullable call's `cbz x16` skipping just its `blr`;
* all of `gen.o` against the script's own model of it, rebuilt from the lists:
  * the exact set of sections, in order, with every header field but the file offsets: type,
    flags, entry size, link and info (a relocation section's by section name; `.symtab`'s is
    its count of local symbols), alignment (`.data` 8, so the scaled `:lo12:` loads stay valid
    whatever the link puts before it), address 0, and `.bss` and `.note.GNU-stack` empty;
  * every word of `.text` (`objcopy -O binary`; each function's words in generation order,
    tiling the section, with the move-wide immediates of every own function's value and the
    registers of every `adrp`, `add` and `ldr`, the relocated fields being 0 in the object);
    the bytes of `.data` (each own data symbol's initial value, then `lx_ptrs`' zero words) and
    of `.rodata` (the `strlen` test string), and of `.tdata` (each thread-local own name's
    initial value; the section is there exactly when the library has one);
  * every symbol's whole symbol-table entry (section, value, size, type, binding and
    visibility), the local mapping and section symbols included;
  * every relocation section, entry by entry: `.rela.text` at exactly the model's relocated
    words (each `adrp` and the word after it, each `bl`), `.rela.data` at exactly `lx_ptrs`'
    entries, and `.rela.eh_frame` exactly one `R_AARCH64_PREL32` per FDE, at its `pc_begin`,
    against `.text` plus its function's offset (`.text` and `.data` both have address 0 in
    the object, so the decoded ranges alone would not show the section);
  * the CIE and one FDE per function, covering exactly it (`readelf --debug-dump=frames`). A
    leaf function's FDE has no CFA instructions (padding aside); a frame-record function's has
    the rules for its `stp` and its `ldp`.

  The disassembly runs with `--disassemble-zeroes`, so a run of zero words is not elided;
* a hidden undefined weak reference is neither a dynamic symbol nor relocated
  against (`ld` resolves it to 0), and a default one is a dynamic undefined weak symbol with a
  `GLOB_DAT`;
* `libgen.so`'s dynamic relocations. Its GOT and PLT inventory is exact: for every symbol the
  number of `GLOB_DAT` and `JUMP_SLOT` relocations naming it (and no `COPY`) is one GOT slot per
  name with an address or load accessor and one PLT slot per name called with `bl`, and also a
  `JUMP_SLOT` for a default weak function exactly when `liboth.so` provides it (GNU `ld` adds one
  for a function another shared library defines, though it is called only through its GOT slot:
  2.42, 2.45.1 and 2.46 alike). The only latitude is at most one of each for the toolchain's crt
  names. So GOT and PLT
  relocations are exactly for the preemptible own names: each has a `GLOB_DAT` (its address
  accessors), each function also a `JUMP_SLOT` (the generated `bl`), and no other own name has
  either; every import with an address or load accessor has a `GLOB_DAT`, and the external
  functions the library calls a `JUMP_SLOT`. Each preemptible name also has a symbolic `ABS64`
  (its word), but that is not exclusive: a protected name's word stays a symbolic `ABS64` too,
  which the loader binds locally. No dynamic relocation names a hidden symbol: a defined hidden
  one's word becomes a symbol-less `R_AARCH64_RELATIVE`, and only an undefined hidden weak one's
  word is resolved to 0 by `ld`, with no relocation. These words are checked entry by entry, at
  their place in `lx_ptrs` (in the generator's order, which the script derives from the lists):
  a symbolic `ABS64` against that entry's name for a preemptible own name, an import and a
  default weak reference, a `RELATIVE` to the symbol's address for a hidden own one, either for
  a protected one, nothing for a hidden weak reference, and no other relocation in the table.
  The TLS dynamic relocations (of the `libgen.so` link, which runs traced, like the
  executables': its `ld` must have the version of the one on PATH, and with extra binutils be
  that directory's, by path) are exactly one `R_AARCH64_TLSDESC` per thread-local own name,
  against it when it is default or protected (the loader binds a protected one locally, which
  the runs check), and for a hidden one with no symbol and the name's offset in the TLS segment
  as the addend; one against each thread-local import; and no `TLS_TPREL64`, `DTPMOD64` or
  `DTPREL64`;
* lazy binding: in the `dlopen` build a probe sees a library `dlopen`ed `RTLD_GLOBAL` before
  its PLT slot's first call (2), and the eager run does not (1); `libgen.so` is not `BIND_NOW`;
* an executable that needs a copy relocation of a protected object, or a canonical PLT entry of
  a protected function (each probe present exactly when there is such a symbol, and checked to
  refer to it): linked `-no-pie`, `ld` refuses it with exactly "copy relocation against
  non-copyable protected symbol" and that symbol's name (not only its "copy reloc against
  protected ... is dangerous" warning; 2.42, 2.45.1 and 2.46 alike, step 19.0's probes, so a change
  fails loudly); linked `-pie`, GCC's code reaches both through the GOT, and the accesses agree
  (the program prints a marker naming the symbol only then).

Variant 0 has every combination; quick mode adds 5 random variants, long mode 60. Every program
runs under `${LXA_EXEC:-}`, bounded by `timeout` (`LXA_PIC_TIMEOUT`, 120 seconds by default).
`LXA_A64_EXTRA_BIN` reruns the harness with each directory first on PATH and given to
`gcc -B`, as for the link oracle. Nothing is skipped under QEMU. Tested only. The lowering
theorems cover the emitted sequences for names bound to ordinary definitions, but not
`strlen`, which glibc defines as an `STT_GNU_IFUNC`: `call_correct` excludes IFUNC
definitions (an IFUNC's symbol value is its resolver, not its callable address), so the
harness's `strlen` call and address are tested only.

**The TLS harness** (`tests/A64TlsGen.lean`, `lake exe a64-tls-gen`, driven by
`tests/aarch64/tls/run.sh [REPEAT]`, step "AArch64: TLS harness"; milestone 20, step 20.12; the
counterpart of x86-64's `tests/tls/run.sh`). The generator writes four programs of accessors,
one `Frame.function` per access, every access by `Tls.address` and accepted by `check`: under
`nonPic`, `pie`, `pic` with the initial-exec opt-in and `pic`, so local-exec, initial-exec and
the descriptor of thread-local names defined in the program (global, local, hidden, and a 1 MiB
`.tbss` one), in the driver and in a C library, into a dozen register pairs. Its inventory (each
accessor's name, the name it reaches, model, registers and declared clobbers, every field of
`Clobbers`: the registers, `sp`, NZCV, the exclusive monitor and the UNKNOWN bytes) must be
exactly the one the script writes out itself. The generator's rendering names every field of
`Clobbers` in one pattern, so a new field cannot go unrendered, and its `#guard`s check that
each field changes the rendering and that the descriptor's is `tlsDescClobbers`'s. The script
checks:

* each object's whole set of TLS records (`elf_view.py tls`) exactly against one expectation:
  each accessor's words, as its own encoder writes each model's sequence; the TLS sections
  (`.tdata` `SHT_PROGBITS` for the initialised names, `.tbss` `SHT_NOBITS` for `lx_big`'s zeros,
  which take no file space, each with flags exactly `SHF_WRITE | SHF_ALLOC | SHF_TLS`, and their
  sizes and alignments, and `.tdata`'s bytes, each name's initial value and every other byte
  zero), every TLS symbol (binding, visibility,
  type, section, value and size: `lx_big`'s 1 MiB, which its addend accesses stay inside, and 8
  bytes for each of the others; the imports `lx_counter` and `lx_libtls` undefined, global and
  default), each backed by its section (every byte of `st_value` to `st_value + st_size` inside
  it), and every TLS relocation and every relocation inside an accessor (each accessor's model
  relocations at their words, by type, symbol and signed addend, and no other), with no field
  unchecked; and every symbol that is not local (`elf_view.py tls` records each global, weak
  or undefined one, its `st_other` whole: the visibility and any other bit, such as
  `STO_AARCH64_VARIANT_PCS`): the TLS ones above, and the accessors, each a global, default
  function in `.text` at the sum of the sizes before it and the size of its words; and the
  unwind rows of `.eh_frame`: its one CIE in full (version 1, augmentation `"zR"`, so no `S`
  signal frame, code alignment 4, data alignment -8, return address `x30`, augmentation data
  `1b`, the initial `DW_CFA_def_cfa: r31 ofs 0`), the CIE each FDE names, and the rows
  from its raw CFA operations (`readelf --debug-dump=frames`, read
  by `tests/aarch64/frames/check_cfi.py`'s reader, which tells a restored rule from an explicit
  `DW_CFA_undefined`, as `frames-interp` does not) and each FDE's section (its `pc_begin`
  relocation): per accessor one FDE of `.text` over exactly its words, return address `x30`,
  with the CFA `sp+0` throughout and no register rule for a local-exec or initial-exec leaf,
  and for a descriptor's frame record `sp+0` at entry, `sp+16` with `x29` at CFA-16 and `x30` at
  CFA-8 from the instruction after its `stp` (across the resolver's call), and `sp+0` with both
  restored to the CIE's default from its `ret`; no `DW_CFA_undefined` anywhere; and each FDE's
  complete list of raw CFA operations (`check_cfi.py`'s `raw_ops`), so that an operation no row
  shows, such as `DW_CFA_AARCH64_negate_ra_state`, fails: none for a leaf, and for a descriptor
  exactly `def_cfa_offset 16` and the two `offset`s after its `stp`, then at its `ret` the two
  `restore`s (`x30` first) and `def_cfa_offset 0`;
* the links: the programs in a `-no-pie` executable and a PIE, the initial-exec one in a PIE and
  in a library linked by a PIE, and the descriptor one in a PIE, a `-no-pie` executable, a library
  linked by a PIE (static TLS) and a library `dlopen`ed by a PIE (dynamic TLS), each library
  linked `-z lazy` and `-z now`. Every library and executable is linked `-z text` and must have
  no `TEXTREL` and one `PT_GNU_STACK` of exactly `RW` (a control: the `-no-pie` driver built
  from its program with the `.note.GNU-stack` flagged executable fails at exactly its stack).
  Each linked accessor must hold the words `ld` is documented to leave: local-exec
  with the name's `TPREL`, computed in the script from `PT_TLS` and the symbol table;
  initial-exec and the descriptor relaxed to local-exec in an executable, but kept (the
  descriptor relaxed to initial-exec) for the library's name; in a library both kept, against
  the one GOT slot or descriptor whose dynamic relocation identifies the name (by dynamic
  symbol, or for a local or hidden name by symbol index 0 and its offset as the addend), and no
  other TLS dynamic relocation. Every output must be its kind in the loader's view
  (`tests/aarch64/elf_view.py`: the libraries shared, the `-no-pie` drivers dynamic executables,
  the others PIEs), and its relocation tables the loader's (the rule above, checked before the
  linked words, whose TLS rows are compared with the loader tables' too). The lazy libraries have `DT_TLSDESC_PLT` and `DT_TLSDESC_GOT` and are not
  bound at load time; the eager one has neither tag and is (`DT_BIND_NOW`, `DF_BIND_NOW` or
  `DF_1_NOW`, read through `PT_DYNAMIC`). Each library needs exactly `libtls.so`, which
  defines its import `lx_libtls`, then `libc.so.6` (`DT_NEEDED`, in order: every driver loads
  `libtls.so` itself, so no run would show it missing). glibc resolves descriptors at load
  time either way, so no lazy resolution path is reached and none is claimed tested.
  `DF_STATIC_TLS` is only reported (GNU `ld` on AArch64 never sets it);
* the checker's note (`AArch64Asm.notes`): each line must name exactly a local-exec accessor's
  `:tprel_hi12:` item, with that accessor's own symbol, and each such accessor have one line
  (the generator checks it); its lower bound on each local-exec `TPREL` must not exceed the
  linked one, and must equal it for the `.tdata` names; every bound must be the note's
  specification's, computed from the program's object itself: `max(16, a)` plus the symbol's
  offset in its section plus the addend, `a` the section's alignment (16 for `lx_big` and its
  addend rows here), and the note must flag it "out of range if linked as written" exactly when
  that bound is `2^24` or more;
* the runs, with lazy and eager binding, every accessor called through an assembly trampoline
  in the main thread and two more at once: the address against C's, every register outside the
  declared clobbers, `x30` at the return the call's return address unless declared clobbered
  (the accessor returned through it, not through another register), NZCV unless declared, `sp`, `TPIDR_EL0` and `q0`–`q31` preserved, the
  bytes written below `sp` (none for local-exec and initial-exec, at most the 16-byte frame
  record plus the documented 4096-byte allowance for the descriptor: each call runs on a test
  stack of its thread's whose writable part below the entry `sp` is exactly that, above a
  16 MiB `PROT_NONE` guard, so a deeper write faults whatever its stride, and a scan of the
  writable part measures the depth reached), each thread's own value,
  the threads' instances distinct (their addresses kept as integers while each thread is
  alive), the object that defines the accessors (`dladdr`) the very file the case means (by
  device and inode, not by name), and exactly
  the number of checks the script computes. A startup library must be a `DT_NEEDED` of its own
  executable (linked after `--no-as-needed`, against Ubuntu GCC's `--as-needed` default), and a
  `dlopen`ed one not. Every listed executable must be built
  and pass every run (each repeat, lazy and eager: exactly 20 runs by default). In each run of
  a `dlopen`ed library the deepest descriptor write must exceed the frame record, so the
  resolver's slow path ran there; the deepest write is reported.

Its negative controls each run after their pristine twin has passed on the same inputs, and
must exit 1 and fail only their own check (each of its checks, at the accessor named): the
allowance at 0; the eager library's case linked against the lazy one, and the eager library's
case with a lazy copy of the other library under the eager one's name first on its run path
(each failing every accessor's provider, naming the file loaded); an accessor's clobbers
without a register it writes (a descriptor's `x1`, an initial-exec `tmp`); an initial-exec
accessor returning through its `tmp` with `x30` cleared (the return check); the last descriptor
accessor claimed for another name (every failure at that accessor); a driver without its last
accessor, which must exit 0 and pass the run check with the shortened count, and fail it with
the full count; the
linked-word check with the thread-pointer offsets moved by 16 (every local-exec word, and only
those); the object check of the descriptor program with one same-size change in its last
accessor, a register of one word (its words' record only) or its relocations' target (its
four relocation records only, missing and extra), and with `lx_own_hid` local, `.size lx_big, 8`
(however the size is spelled), `lx_big`'s storage one byte short, its `.tbss` made a
file-backed `.tdata.lx_big`, the import `lx_libtls` made weak, or the accessor `lx_own_a`
exported weak, marked `.variant_pcs`, or with `x30` saved at CFA-16, marked undefined rather
than restored at its `ret`, its unwind rows moved to another code section at the same offset,
or its prologue with `.cfi_negate_ra_state` before a `.cfi_def_cfa` to the same row (its CFA
operations alone) (each exactly its own missing and extra records), and `lx_own_b` marked a signal frame (its FDE and
the `"zRS"` CIE `as` gives it); `gen_dyn.s` without its `.note.GNU-stack` (the object's stack
note, exactly once); `libie.so` linked without `libtls.so` (its
`DT_NEEDED` list alone); the note's exactness with the driver first in the link (every `.tdata`
accessor, and only those); the `lx_big` bounds all 16 lower in a copy of the note's bounds
(still consistent with one another: each of those rows fails the specification's bound), and
with the addend cases `lx_big+4096`'s set to 16, and flagged out of range (once each); the
`-z lazy` descriptor library with `DT_RELACOUNT` one more than its leading relative rows (the
relocation rule, once; one less, a shorter valid prefix, must pass);
the same library with `DT_PLTRELSZ` one row shorter (the linked-word check's comparison of its
TLS rows with the loader's, once); and a passing run's log with a worker's failure line inserted
before its summary, which the run check must refuse (a run passes only with no failure line
anywhere in its log). The build's flags are passed as separate arguments, so a `TMPDIR` with
a space works. The objects must define the local name `LOCAL DEFAULT` and the hidden one
`GLOBAL HIDDEN`; the control, the descriptor program with the hidden name's `.globl` and
`.hidden` removed, must fail exactly that check. A store just past the allowance, and one
80 KiB below `sp`, must each be the guard's one stack failure, after a store at the deepest
allowed bytes runs. The drivers are linked `-z lazy` (after Ubuntu GCC's `-z now` default),
and none may be bound at load time. The repeat count is read as decimal (`010` is ten).
Every run pins glibc's optional static TLS surplus (`GLIBC_TUNABLES`'s
`glibc.rtld.optional_static_tls=512`, glibc's default, overriding an inherited value), so the
`dlopen`ed library's 1 MiB block is always dynamic TLS.
Every build runs traced (`gcc -v -Wa,-v -Wl,-v`): the `as` and `ld` it runs must have the
version of the ones on PATH, which the run reports. `LXA_A64_EXTRA_BIN` reruns it with other
binutils, and then they must be that directory's, by path. The addend cases
(`lx_big` plus 8, 4096, `0xfff8` and `0xffff8`, by `Emit.localExecSeq`) run by default
(`LXA_TLS_ADDENDS=0` leaves them out).

**The jump-table harness** (`tests/aarch64/jump-harness.sh`, step "AArch64: jump-table
harness"; milestone 19, step 19.8) links the switches of `Jump.table` and `Jump.tableChecked`
with C and runs them against GCC's `switch` statements; it is described with the block, under
"Jump tables on AArch64".

**The blocks harness** (`tests/A64BlockGen.lean`, `lake exe a64-blocks-gen`, driven by
`tests/aarch64/blocks/run.sh`, step "AArch64: blocks harness"; milestone 19, step 19.6) runs
`Block.copy` and `Block.set` against GCC's `memcpy` and `memset`, as `tests/blocks/run.sh` does
on x86-64, and makes every check it relies on fail on purpose first.

* **The cases.** Every size 0 to 512 at every alignment 1 to 16, a copy and a set each (four of
  each in long mode), with a random form (the default threshold, forced unrolled, forced loop;
  `run.sh` requires loops below 256 bytes and unrolled blocks from 256 among the forced ones),
  misaligned accesses allowed or not, random scratch and base registers (`x0`–`x29` or `sp`),
  displacements of every class, fills and placements; then the directed families, each of
  which must be accepted whole: every size class at the ends of the pair, scaled and unscaled
  offset ranges and beyond (so the base is set up), at ±4096, ±2^31 and 64-bit displacements,
  unrolled and as loops; `sp` as the source, the destination and both; one base for both
  operands; a fill register that is the destination base (at a fixed address, fill 0 or `0xff`);
  equal data registers where no pair is moved; every kind of fill; aligned accesses only; large
  loops; the default threshold's two sides (255 bytes unrolled, 256 the loop); and the scaled
  halfword and word forms' last offsets and the first beyond them (8190 and 8192, 16380 and
  16384), where the access must be direct and the base set up respectively; and unused scratch
  registers equal to an operand base (`scratch-alias`, including a copy where only one operand
  is set up, in both directions), which the constructors allow. `run.sh`
  writes out every directed input tuple, the operands' placements included, and requires each
  exactly once, so no family can shrink, change, or move its operands off the guard pages
  silently.
* **The runs.** Each block is a function of its own: the fragment `Block.copy` or `Block.set`
  returns, and `ret`, checked, printed, assembled with `as --fatal-warnings` and linked `-pie`
  with `driver.c` and `trampoline.S`. The driver runs each case twice, in a 4096-byte arena
  against an inaccessible guard page at its low end and then at its high end (the generator puts
  operands against either end), with random contents in the whole mapping and random values in
  `x0`–`x29`, and NZCV random in one run and complemented in the other. The two arenas are mapped
  at fixed addresses that are multiples of 720720, the least common multiple of 1 to 16, so an
  operand placed at a multiple of its alignment meets the precondition at every alignment,
  powers of two or not; the driver checks that before each call. A `fill-is-base` case is the
  one exception to the two runs: its displacement holds its absolute address, so it runs once,
  in a third arena at a fixed address against its low guard, with one NZCV value. The driver
  checks the whole mapping against `memcpy`/`memset`, a fault (a read or write past an end),
  every register of `x0`–`x29` outside the fragment's declared clobbers (not `x30` or the SIMD
  registers), NZCV, `sp` after the call and `sp`
  at the call (16-byte aligned, which QEMU does not enforce). It must report exactly the number
  of cases, runs and checks `run.sh` computes from the inventory.
* **The model.** `check_blocks.py` executes every disassembled function (`objdump -M
  no-aliases`) on its own model of the instructions the blocks use, an execution of the same
  requests independent of the driver's: the inventory's operand offsets, registers and fills,
  but its own arena address for ordinary cases, fixed register values and a source-byte pattern
  derived from the address, where the driver uses seeded random bytes and registers. It checks:
  reads exactly inside the source and writes exactly the destination, each byte once, with the
  right values; every access naturally aligned when misaligned accesses are off (which neither
  hardware under Linux nor QEMU faults on), for every operand address the alignment allows: the
  access size must divide the requested alignment and the access's offset from its operand;
  declared clobbers exactly those the specification derives from the registers the request
  offers, written exactly, and neither `sp` nor NZCV declared (at every size, 0 included) or
  the form the threshold specifies, derived from the size and threshold alone, a loop's one
  backward `cbnz`, on the count register offered, taken once per further iteration, each
  iteration exactly one post-indexed move per operand; and each operand's accesses as Block's
  specification gives them, written out in the model: the move list's sizes and encodings
  (scaled whenever the offset allows it), through the operand's base at the displacement plus
  the offset when every move has an addressing form there and through the address scratch
  register offered for it otherwise, or the loop's post-indexed steps and its tail, so every displacement boundary checks the form chosen (and the `scaled` cases the one
  they want). It also checks that the driver's table lists the
  inventory's functions in order, once each, with their values and the right count, and that
  unaligned pair, 8-, 4- and 2-byte accesses all occurred.
* **The checks fail when they should.** Twenty-one mutants (a dropped, extra, widened or moved
  store, an over- or under-read against a guard page, a displacement of the wrong sign, a wrong
  fill, an unlisted clobber, a flag write, an `sp` write, a misaligned access, a missing
  `cbnz`, an extra iteration, a loop unrolled with a `cbnz` on another register, a pair past
  `stp`'s range split into two direct stores, a setup through a register the caller did not
  offer (declared clobbered, so the driver does not check it), a loop counting down with no
  move in it, an `stur` where `str` is specified, and two broken sets) must each fail the driver's check
  and the model's check `run.sh` names for it; the model is given the mutants' table too, so
  each row the driver ran is the intended mutant. The four that read or write past an end must
  fault in the block, at an address in the guard page beyond that end. Six are the exception:
  the misaligned access, the dead loop, the split pair, the wrong scratch register, the empty
  loop and the `stur` compute the right bytes, and neither Linux on hardware nor QEMU faults on
  a misaligned access, so only the model can catch them; the driver must record both of their
  runs as completed with no failure (`trace`), and every run of every other mutant must be
  accounted for by a failure or a completion. A run of all but the last case
  must pass with exactly its own counts and fail the full count; an `sp` off by 8 must fail the
  `sp` check; an inventory without a grid or a directed case, with every grid threshold the
  default, or with a directed operand moved off its arena end, must fail the coverage check; the
  model must refuse an inventory without a function, with a loop's threshold raised past its
  size, with a direct access marked as wanting a set-up base, with an alignment smaller than
  its accesses' (every sampled address aligned), with `sp` or NZCV declared
  clobbered (also by an empty block), or with a clobber list one register short or long; and it must refuse a table with
  a row repeated, a row dropped, a short count or a wrong alignment, and a mutants' table with a
  row running another mutant.

Natively, the driver first checks that a load through a misaligned `sp` raises SIGBUS, at that
load. Under QEMU, which never faults on one, the script builds that probe (on every run, so a
cross run catches a build failure) but skips running it, and says so. The misaligned accesses of
the blocks run on real hardware only in the hosted arm job (step 19.0's open question 2).

**The dynamic-stack harness** (`tests/aarch64/dynstack/run.sh`, step "AArch64: dynamic-stack
harness"; milestone 21, step 21.13) is described in "Dynamic frames", and the frames harness's
protected, dynamic, BTI-padded and signed frames (step 21.15) in "Tests and the frames harness".

**The hardening harness** (`tests/A64HardeningGen.lean`, `lake exe a64-hardening-gen`, driven by
`tests/aarch64/hardening/run.sh`, step "AArch64: hardening harness"; milestone 21, step 21.14) is
x86-64's `tests/hardening/run.sh` on AArch64. For each code model the generator builds functions
with `Frame.functionWith`, `Target.frame` and `Target.fnOptions` under `--bti`, `--pac-ret` (both
`autiasp; ret` and `retaa`) and `--stack-protector`, checks them and prints them with the
property note the checks justify (`MarkedProgram.print`); the C drivers link and run them. The
claims, each with the trust boundary it checks:

1. **GNU-stack** (`as`, `ld`): every generated object has a `.note.GNU-stack` that is not
   executable, and every executable and shared library the checked links below build from them a
   `GNU_STACK` segment RW (the controls' links are not checked);
2. **notes** (`as`, `readelf`, `ld`'s AND of the inputs' bits): each object shows exactly the
   bits `check` gave it, and an object with neither bit has no `.note.gnu.property`. Each checked
   link has its stated bits, which the AND of its relocatable inputs' bits must also give: one
   `PT_GNU_PROPERTY` segment for a nonempty set, and none with an unmarked C object among the
   inputs. The checked links are the `-nostdlib` ones (the start object, claim 3's static images
   and `-shared` libraries of the generated objects) and the links with the unmarked C object.
   The normal links of claims 4–6 are checked only when the startup objects declare BTI and PAC
   (the AND then over every input `ld --trace` lists), and under PIC that check is on the shared
   library holding the generated code, not the PIE that loads it. With Ubuntu 24.04's or the Arm
   GNU toolchain's startup objects, which declare neither, they are not;
3. **BTI** (BTYPE enforcement on `PROT_BTI` pages, where `HWCAP2_BTI` is set): in a `-nostdlib
   -static` image the generated functions are called through pointers (`blr`: `bti c` and
   `paciasp` entries), through their table dispatches (`br`, BTYPE `11`: the `bti j` cases) and
   by `br x16` tail calls, and run; the negative controls, the image with one pad taken out
   (`hb_leaf`'s `bti c`, case 2's `bti j`, `hp_leaf`'s `paciasp`), die of SIGILL exactly at the
   padless instruction;
4. **PAC** (the real PAuth, FPAC and the keys, where `HWCAP_PACA` is set): flipping bit 54 of
   the saved signed `x30` faults as the ID fields predict, at 8 stack depths: SIGILL at the
   `autiasp` under FPAC and at the `retaa` under FPACCOMBINE, SIGSEGV otherwise. Without PAuth
   the same `--pac-ret` program runs correctly on the hint-only path, and `retaa` is UNDEFINED;
5. **stack smashing** (glibc's guard and handler): an overflowing copy reaches glibc's
   `__stack_chk_fail` (SIGABRT) and a replacement that exits 42, in static frames with and
   without a frame pointer and in a dynamic frame with a block live (the canary at exactly
   `x29 − 8`). Each byte of every copy that does not overflow (the lengths 0 to the gap `G` to
   the canary) is checked to run with `sp` at the block; the overflowing copies are checked for
   the handler's signal or exit and its stderr only. The controls are that dynamic function
   without its failure call, with its canary moved to `x29 − 16`, with its block freed before the
   copy, and with `sp` moved for the copy's first byte only (`earlysp-d`: exactly its copies of 1
   to `G` bytes fail, by the per-byte `sp` check alone), each failing exactly its own checks;
6. **unwinding through signed frames** (libgcc, `as`'s CFI): the dynamic-stack harness's
   functions, signed with either return form, unwind in all 10 of its cases; on a PAuth CPU the
   control without `.cfi_negate_ra_state` fails all 10 at the unwinding probe, in one of up to
   three runs (a zero PAC, about 1 in 128, lets some pass). Without PAuth neither the `retaa`
   form nor the control runs.

Under QEMU each program runs once per CPU of `LXA_A64_QEMU_CPUS` (default `max cortex-a57`):
`max` has BTI and PAuth2 with FPAC and FPACCOMBINE, and must run every claim; `cortex-a57` has
neither, and must take the hint-only path. **Claim 3 runs only on the local QEMU gate**: the
hosted arm runner hides BTI, so the job reports it not run and sets `LXA_A64_NATIVE_HWCAP2_BTI=0`,
which fails the job if the runner starts reporting `HWCAP2_BTI`. It also pins the runner's PAC
outcome (`LXA_A64_NATIVE_PAC_FLIPS="FPAC, FPACCOMBINE"`), so that a runner losing PAuth or either
fault fails rather than skipping claim 4.

**The BTI link oracle** (`tests/A64BtiLinkGen.lean`, `lake exe a64-bti-link-gen`, driven by
`tests/aarch64/bti-link.sh`, step "AArch64: BTI link oracle"; milestone 21, step 21.16) checks
what `ld` does to BTI-marked links of the CLI's output: assumption BT2 ("BTI"), which no proof
reaches, since `ld` is a black box. Its objects are printed after `check`, so each note is the
one the checks justify, and every link is `ld` alone (`-nostdlib`). The expectations are per `ld`
version, each measured (2.42 on the hosted runner, 2.45.1 and 2.46 on the local gate); another
version fails. The claims:

1. **the far `bl`**: a `bl` to a padless local label in a section placed at `0x20000000`, which
   the script checks is beyond the linked `bl`'s reach, goes through `ld`'s
   veneer (`adrp x16; add x16; br x16`) to a stub in the same link unit, `bti c; b`, and the
   image exits 42. **With BTI enforced, on the local QEMU gate only** (`-cpu max`, every
   instruction traced), the run goes veneer, stub, target, and the control, the stub's `bti c`
   replaced by a `nop`, dies of SIGILL at the stub. On the hosted runner, which hides BTI, and on
   `cortex-a57` the control exits 42 and the claim is reported not run;
2. **BTI PLT shapes**: the PLT header starts with `bti c`; a PIE's per-symbol entry is padded in
   2.45.1 and 2.46 and not in 2.42, a `-shared` library's in no version; a non-PIC executable's
   canonical PLT entry is padded in every version; and the resolved destination, looked up as
   the loader does, lands on `bti c`;
3. `-z force-bti -z bti-report=error` refuses an unmarked input in 2.45.1 and 2.46 (2.42 ignores
   the option with a warning);
4. **the AND**: the PAC bit is the AND of the inputs' (PAC-only and disjoint inputs included),
   and `-z force-bti` sets BTI only, with an unmarked input alone too.

Every linked output's feature set is read twice, from `readelf -n` and as the loader reads it:
from the one `PT_GNU_PROPERTY` segment when the expected set is not empty, and as no such segment
and no `.note.gnu.property` section when it is empty.

## Frames on AArch64

AAPCS64 frames are built in the same three layers as x86-64's ([`FRAMES.md`](FRAMES.md)): a
declarative description, a layout from which everything else is generated, and the code, the
CFI and the contracts over it. The prologue, the epilogue, the CFI, `va_start` ("Calls and
varargs on AArch64") and the contracts all read the layout's `Geometry`, and none recomputes an
address. This section covers frames for integer code, with their stack-clash probes and probe
coverage (steps 21.3 and 21.6), the stack protector of static and dynamic frames and its check
(steps 21.7 and 21.11), the dynamic area's blocks in a function body with their frame invariant
and the function's contracts of a dynamic frame (steps 21.4, 21.5a and 21.5b, "Dynamic frames"),
return-address signing's code and contracts, the signed entry boundary and the signed epilogue's
outcomes from a tampered return address (steps 21.8a and 21.8b, "Return-address signing"), the
PAC check (steps 21.10a and 21.10b, "The PAC check"), and the BTI entry pad and check (step 21.9,
"BTI"). The saves of `d8`–`d15` are milestone 18's.

| Module | Contents |
|---|---|
| `AArch64Asm.Frame.Config` | `CalleeSaved` (`x19`–`x28`), the DWARF numbers `dwarfSp`, `dwarfFp`, `dwarfLr`, and `FrameConfig` |
| `AArch64Asm.Frame.Layout` | the derived flags, the sizes, the five shapes, `Geometry`/`geometry`, `FrameLayout`/`layout`, `FrameConfig.check` and `CheckedFrameConfig`, and the layout theorems |
| `AArch64Asm.Frame.Reserved` | the frame code's reserved label prefixes (`Frame.probePrefix`, `Frame.okPrefix`), which `Frame.function` and `check` both refuse (step 21.9) |
| `AArch64Asm.Frame.Code` | `Frame.enter`, `leave` and `epilogue`, with the CFI, and the body's directive checks (`FnPart.directiveProblem`) |
| `AArch64Asm.Frame.Dynamic` | the dynamic area's blocks: `Frame.dynAlloc`, `alloca`, `mark` and `release` (step 21.4) |
| `AArch64Asm.Frame.Ghost` | the frame code's ghosts, where `sp` and `x29` are at each executed instruction of the prologue and the epilogue (`SpAt`, `ProGhost`, `proGhost`, `proGhosts`, `EpiGhost`, `epiGhost`), syntactic, read by `boundaryRows` and by `AArch64Asm.Frame.States` |
| `AArch64Asm.Frame.Function` | `FnPart`, `FnPart.ok`, the function's code and unwind rows (`fnProg`, `fnFrag`, `fnRows`, `bodyIdx`, `cieIdx`, `signedIdx`), the guard's code check (`guardCheck`, step 21.6), the boundary rows' check (`boundaryRows`, step 21.8b) and `Frame.function` |
| `AArch64Asm.Frame.Pac` | return-address signing's values and premises: `Pac.lr`, `Pac.Signable`, `Pac.ValidRanges`, `FrameConfig.lr`, `PacReady` (with assumption A4, a signable return address, and platform assumption A8, PACM clear), `KeysKept`, `exitClobbers` (step 21.8a) |
| `AArch64Asm.Frame.Bti` | what `Frame.functionWith` emits (`functionWith_eq`, `function_eq`) and its BTI entry pad (`functionWith_entry_compat`) (step 21.9) |
| `AArch64Asm.Frame.Proof.BtiFunction` | the frame contracts for the BTI-padded function, total (`FunctionContractB`, `FunctionContractDB`, `functionWith_correct`, `functionWith_correct_dyn`, `functionWith_correct_sp`, `functionWith_correct_sp_intact`, `functionWith_correct_dyn_sp`, `functionWith_correct_dyn_sp_intact`) and trace-level (`FunctionContractPB`, `FunctionContractPKB`, `FunctionContractPDB`, with `PadSegments`), through the pad's step (`btiC_run`, `pad_guarantee`) (step 21.9) |
| `AArch64Asm.Frame.Proof.BoundaryBti` | the signed entry boundary of the BTI-padded function, along the pad's step (`FnStates.boundary_pad`, `FnStates.staysOut_pad`, `FnStates.within_pad`) (steps 21.8b, 21.9) |
| `AArch64Asm.Frame.Spec` | the aligned machine (`alignedMachine`), the frame invariants and the frame, call and `va_start` contracts |
| `AArch64Asm.Frame.Proof.Pac` | the authentication lemmas over Kraken's PAuth model (`Pac.auth_lr`, `Pac.failedTarget_ne`), the signing's and the return's runs and the split states (step 21.8a) |
| `AArch64Asm.Frame.Proof.PacIntegrity` | the signed epilogue entered in `FrameInv` with FEAT_PAuth, from an arbitrary saved return-address value (`pacEpilogue_integrity`: a `pac_fail` at the authenticating instruction, `Pac.autisp_fail_step`/`Pac.reta_fail_step`, or a branch to the form's target `Pac.authTarget`, the authenticated value for `autiasp; ret` and its `branchAddr` for `retaa`), a failed authentication's non-canonical target (`pacEpilogue_failed`, `pacEpilogue_failed_outside`), the genuine return (`pacEpilogue_genuine`) and the canonical-code premise (`Pac.CodeCanonical`, `Pac.codeCanonical_of_lt`) (step 21.8b) |
| `AArch64Asm.Frame.Proof.Boundary` | the signed entry boundary (`FnStates.boundary`, `FnStates.staysOut`, `FnStates.within`) and the boundary rows' check read back (`boundaryRows_spec`) (step 21.8b, "Return-address signing") |
| `AArch64Asm.Program.Pac`, `AArch64Asm.Program.PacFix` | the PAC check (`Pac.pacIssues`, `PacSpec`, `pacIssues_sound`) and its fixpoint's convergence, coverage and typings (`certOf_ok`, `certOf_covers`, `certOf_typed`, `entryIssues_nil`) (steps 21.10a and 21.10b, "The PAC check") |
| `AArch64Asm.Frame.Proof.PacSection`, `Proof.PacGen`, `Proof.PacFn`, `Proof.PacBody`, `Proof.PacReach`, `Proof.PacSeg`, `Proof.PacChain`, `Proof.PacFrame`, `Proof.PacParts`, `Proof.PacDyn`, `Proof.PacForms`, `Proof.PacSteps` | generated code passes the PAC check (`Pac.Gen.pacIssues_functionWith`, under `Pac.Gen.PacProgram` and the body predicate `Pac.Gen.PacBody`): a section entry typed by segments, the head's from the frame's exact states and the body's by its least typing (step 21.10b, "The PAC check") |
| `AArch64Asm.Frame.Proof.Step`, `Proof.Mem`, `Proof.Enter`, `Proof.Varargs`, `Proof.Call`, `Proof.Function`, `Proof.Protector`, `Proof.CallExample` | the contracts' proofs, and `Frame.enterVerified`/`leaveVerified` (see "Frame and call proofs") |
| `AArch64Asm.Frame.Proof.ProtectorDyn` | the protected dynamic frame's contract (`function_correct_dyn_sp`, `function_correct_dyn_sp_intact`), with the traps of the protected body's allocation, `alloca` and release parts (`DynTrapAtSP`) and the caller's `Sk` carried from an overwritten-canary exit to the failure call: `InReserve` when the caller chooses it as `Sk` and its body premise establishes it there, since the check keeps it (`inReserve_check`) (step 21.7) |
| `AArch64Asm.Program.Protector`, `AArch64Asm.Frame.Proof.ProtectorCheck` | the stack-protector check (`protectorIssues`, its specification `ProtectorSpec`, `protectorIssues_eq_nil_iff`) and the theorem that programs of `ProtPiece`s, generated protected functions among them, with `__stack_chk_fail` imported (`FailImport`), pass it (`protectorIssues_function`) (step 21.11, "The stack-protector check" under "The frame code and the CFI") |
| `AArch64Asm.Frame.Trace` | the contracts over raw runs (`CalleeContractP`, `CallRuleP`, `ReturnsOnce`, `FunctionContractP`, and `FunctionContractPK`, whose body premise also has what the prologue keeps, `EnterKeeps`), for bodies and callees that retry (see "Trace-level frame contracts") |
| `AArch64Asm.Frame.Proof.Falls`, `Proof.CallP`, `Proof.FunctionP` | their proofs (`callRuleP_correct`, `functionP_correct`) and adapters from the total contracts |
| `AArch64Asm.Frame.DynSpec` | a dynamic frame's body: `FrameInvD`, `CallRuleD`, `CallRulePD`, `BodyInvD`, `atExitD` (see "Dynamic frames") |
| `AArch64Asm.Frame.Proof.Dynamic`, `Proof.DynFrame`, `Proof.DynCall` | the blocks' contracts, and `FrameInvD` across the start, each dynamic-area part, a call and an exit |
| `AArch64Asm.Frame.DynFunction` | the function's contracts of a dynamic frame: `FunctionContractD`, `FunctionContractPD`, with the traps of the body's allocation, `alloca` and release parts (`DynTrapAt`) as a terminal outcome (see "Dynamic frames") |
| `AArch64Asm.Frame.Proof.DynFunction`, `Proof.DynExample` | their proofs (`function_correct_dyn`, `functionP_correct_dyn`), `leave_dyn_spec`, the traps lifted, `bodyInvD_of_staysOut`, and a function with a dynamic frame through `function_correct_dyn` |
| `AArch64Asm.Frame.Proof.DynStates`, `Proof.DynSteps`, `Proof.DynBody`, `Proof.DynScopeExample` | the body part by part: memory kept per opcode (`always_of_part_inv`), `sp` within the reservation at every state (`SpInv`, `DescK`), the part and scope lemmas (`BodyFrame`, `body_seg`, `body_scope`), and a function with two scopes through both contracts |
| `AArch64Asm.Frame.Proof.Touch`, `Proof.DynTouches`, `Proof.Spacing`, `Proof.EnterTouches`, `Proof.GuardStep`, `Proof.GuardCode`, `Proof.DynGuard` | probe coverage (step 21.6): what each instruction touches, a dynamic allocation's touches (`dynAlloc_touches`), the prologue's spacing model (`proOps_spaced`) and touches (`enter_touches`, `enter_gaps`), and the caller's guard (`CallerGuard`, `callerGuard_static`, `callerGuard_dynAlloc`; the guard's code shape of every function `Frame.function` emits, `function_guard`; dynamic, `body_callerGuard`, `fn_callerGuard`; static, `guard_body_s`, `fn_callerGuard_static`; a protected static function's failure call, `fnSP_failGuard`) |
| `AArch64Asm.Frame.Proof.Bti` | programs of generated functions pass the BTI check under these theorems' premises (`btiSpec_functionWith`, `btiIssues_functionWith`, `Frame.PartsOk`), and, for a body meeting `Frame.PartsOk` whose declared cases have neither reserved prefix, every case of the function's code is followed by `bti j` (`fnProg_caseEntries`, `fnProgSP_caseEntries`) (step 21.9) |

### The description and the geometry

**The description** (`AArch64Asm.Frame.Config`). `FrameConfig` extends the core's `FrameDesc`
([`ASM.md`](ASM.md), "Frames and calls in the core") over `CalleeSaved` with
`start : Option Varargs.Start`, the named parameters of a variadic function
(`AArch64Asm.Call.Start`: NGRN and the named stack arguments' size), which sizes the
general-purpose save area; `FrameConfig.ofSignature` sets it from a `Signature`. `x29` and `x30`
are not `CalleeSaved`: they are saved together as the frame record, in every function with a
frame pointer or that makes calls. There is no red zone. `FrameConfig.check` refuses slot
alignments above a page, an NGRN above 8, named stack arguments that are not a multiple of 8
bytes, a dynamic area with over-aligned slots, `alloca` without a dynamic area, and frames of
2 GiB or more with their realignment gap (`N + realignMax ≥ 2^31`); `check_spec` says exactly
what it accepts. A dynamic area and a stack protector go together (the canary at `x29 − 8`).
`FrameConfig.checked` gives a `CheckedFrameConfig`, which the emitters take.

**The geometry** (`AArch64Asm.Frame.Layout`). The derived flags are `fp := framePointer ||
overAligned || dynamic`, `record := fp || !leaf || stackProtector`, `realign := overAligned`
and `noOnePush := stackProtector || dynamic`. From the entry `sp` `E` (the
CFA) down: the general-purpose save area (`x_NGRN`–`x7`, `G = 8 × (8 − NGRN)` bytes ending at the
CFA), the saved registers (in register order from lower to higher addresses, so the highest
register is nearest the CFA) and padding to 16. In `twoStep` and `realigned` the frame record
comes next, then, in `realigned`, the realignment gap, then the body area, whose bottom is the
body's `sp` (`B`); `empty` and `noRecord` have no record (`areas` gives it size 0), so the body
area follows the padding. In `onePush` the record is at `B` and the body area starts at
`B + 16` (`bodyBase`); `areas` lists each shape's parts from `B` up. The body
area holds its outgoing-argument slots at its bottom and the locals above them, each at the
next multiple of its alignment, then, with a stack protector, the 8-byte canary, all rounded up
to 16 (`A_b`). The outgoing extent `out` is the end of the `outgoingArgs` slots; a consumer
gives one such slot, as large as the largest `CallLayout.stackSize` of the calls the body makes.
The locals start at `outPad`, `out` rounded up to 16 (as GCC rounds its outgoing-argument
size), so `[B, B + outPad)` holds only outgoing-argument slots and padding. The save area and
the record take `P` bytes (at most 160) and the frame `N = P + A_b`. Over-aligned slots force a frame pointer and realign
`sp` after the saves, leaving a gap of at most `2^k − 16` bytes (`realignMax`). Five shapes
cover every frame, and `shape_spec` gives their conditions:

| Shape | When | Prologue |
|---|---|---|
| `empty` | `N = 0` | nothing |
| `noRecord` | a leaf without a frame pointer | `sub sp, sp, #P`, the saves, then `A_b` more |
| `onePush` | a record, no realignment, no stack protector or dynamic area, no outgoing area and `N ≤ 504` | `stp x29, x30, [sp, #-N]!`, the saves; the record at `sp`, the body above it |
| `twoStep` | a record and no realignment, otherwise | `stp x29, x30, [sp, #-P]!`, the saves, then `A_b` more |
| `realigned` | an over-aligned slot | as `twoStep`, then `x16 = sp − A_b` (`mov x16, sp` when `A_b = 0`) and `and sp, x16, #-2^k` |

`add x29, sp, #0` follows the saves when there is a frame pointer, so `x29` points at the record.
The epilogue undoes the prologue: `realigned` starts with `add sp, x29, #0`, and `onePush` ends
with `ldp x29, x30, [sp], #N`.
An adjustment of `sp` by a constant (`Adjust`) is one 12-bit immediate, a shifted immediate and
a second one below `2^24`, or `movz`/`movk x16` and an extended-register `sub`/`add` above.
`Geometry.prologue` and `epilogue` list the instructions that move `sp` or set `x29` (`Step`),
each with its operands (the realignment's `Step.realign a k` holds the `x16` computation and
the mask), and `cfaAt`/`cfaLeaveAt` the CFA after each, so the frame code lowers `Geometry`
without going back to the configuration. The record, the saves and the general-purpose save
area are placed relative to `E` (`recordFromE`, `saveSlots`, `gpSlot`), because in a realigned
frame their distance from the body's `sp` depends on `E` through the gap; the slots are placed
relative to the body's base (`bodyBase`, `slotOff`). `geometry` is linear in the slots:
it makes a fixed number of passes over them (the largest alignment, the partition into
outgoing and other slots, their extents and the offset table), and its functions (`slotOff`,
`bodyFromE`, `gap`, `cfaAt`, …) close over the results and never walk the slots again. `Geometry.start`
carries a variadic function's NGRN and named stack size, which `va_start` needs. `Frame.layout`
gives a consumer the shape, the flags, the saves, the frame's size and each slot's offset from
`sp` in the body (`FrameLayout`).

The layout's theorems (the module docstring lists them) hold for every configuration, under
the hypotheses noted: the slots are disjoint, aligned (from the body's `sp`, for every 16-aligned `E`) and inside the body
area, the outgoing area at its bottom (`slots_disjoint`, `slot_aligned`, `slot_addr_aligned`,
`slot_within`, `outgoing_first`, `slot_ge_out`); `sp` is 16-byte aligned after every step of
the prologue and the epilogue (`prologue_aligned`, `epilogue_aligned`, `realign_aligned`), and
the epilogue undoes the prologue exactly, no upward move passing the entry `sp`
(`epilogue_returns`); the record push and pop and the save offsets are encodable
(`push_imm_ok`, `save_offsets_ok`), so is every adjustment below `2^64` (`alloc_encodable`; a
checked configuration's are below `2^31`), and so is the realignment mask for `5 ≤ k ≤ 12`
(`realignMask_encodable`), the range the check's page limit leaves an over-aligned slot; for
`N ≤ E`, the areas tile `[B, E)` (`areas_disjoint`); for a 16-aligned `E` with `N ≤ E`, the
realignment gap is at most `realignMax`, which is reached (`realignGap_le`,
`realignGap_max`); for a 16-aligned `E` with `N + realignMax + e ≤ E`, no address of
`[B − e, E)` wraps (`noWrap`), a condition on the entry `sp` that no check of the
configuration can give, and which the contracts take as a hypothesis; and `check_spec` says
exactly what the check accepts. `tests/A64FrameTests.lean` pins the numbers for each shape.

**Protected and dynamic layouts** (step 21.2). `onePush` puts the record at `B`, below the body
area, so a dynamic block (below `B`) overflowing upwards would reach the saved `x30` with no
canary in between, the shape of CVE-2023-4039; protected and dynamic frames are never `onePush`
(`noOnePush_shape`), so their record is above the body area. A protected frame always has a
record (`protector_record`) and is `twoStep` or `realigned` (`protected_shape`); a dynamic one
has a frame pointer (`dynamic_fp`) and, as `check` refuses it over-aligned slots, is
`twoStep` (`dynamic_shape`). The canary is the top 8 bytes of the body area, at
`B + canaryOff` with `canaryOff = A_b − 8` (`canary_top`, `geometry_canaryOff`): above every
slot and the outgoing area's room (`slot_below_canary`, `outPad_le_canary`), 8-byte aligned
(`canary_aligned`, `canary_addr_aligned`), and below the realignment gap, the record and the
saves (`canary_below_record`, `canary_between`), so a contiguous overflow of a local towards
higher addresses overwrites the canary before the record or a saved register. Without
realignment it is just below the record, at `E − P − 8`, which is `x29 − 8` with a frame pointer
(`canary_fp`), as in every protected dynamic frame (`canary_dyn`); GCC's place is the same, but
it is an example, not an ABI rule. `slot_ge_outPad`, `out_slot_within` and `bodyParts` give the
body area's parts: the outgoing area's room, the locals and the canary, in that order and
disjoint, with possible padding between them.

**Stack probes** (step 21.3). The bounds are over the touches that extend the touched stack downward
(each a new lowest address), and they differ. The caller convention bounds the incoming touch: the
lowest address the caller has touched, `lo₀`, satisfies `lo₀ ≤ E + 1024`. The *first gap*, from
`lo₀` to the prologue's first new lowest, is at most 1024 + 4096: a recordless leaf with no saves
and a 4096-byte body area first probes at `E − 4096`, which can be 5120 bytes below the caller's
touch. The *probe stride*: every later new lowest is at most 4096 (a page) below the previous one.
The *caller's guard* (1 KiB, Q5 a) is the convention at actual calls: at a `bl` or `blr`, `sp` is at
most 1 KiB below the lowest address the activation has touched. A function that calls stores a
record, whose `stp` touches its new `sp`, and a descent of the body area of 1 KiB or more ends with
a probe `ldr xzr, [sp]` at the new `sp` (`descentSteps`), so a body area below 1 KiB leaves `sp`
less than 1 KiB below a touch. The guard is not kept at every prologue exit: a recordless leaf with
a 1008-byte local emits only `sub sp, sp, #1008`, and its body starts up to 2032 bytes below the
caller's touch, within the first gap's bound, and the leaf makes no call. The first gap, from the
caller's touch, and the stride are proved for every prologue (`enter_gaps`); an allocation's
stride is proved from its starting `sp = C` (`dynAlloc_touches`), which chains with the
prologue's or an earlier allocation's when that run's lowest touch is at or below `C`
(`Stride.chain`). The guard at an endpoint is proved after a completed prologue of a frame with
a record (`callerGuard_static`) and after a completed allocation from a guarded start
(`callerGuard_dynAlloc`). The guard at the activation's own calls is proved over the trace under
the unprotected body contracts, static and dynamic, and at a protected static function's failure
call, but not at a protected body's own calls or a protected dynamic frame's failure call (step
21.6, "Probe coverage" below).
For a body area `A_b` below 64 KiB the descent is page pieces, each followed by
its probe; from 64 KiB it is a counted loop (the cutoff is on `A_b`, not the whole descent: a
16-byte record and a
65,520-byte body descend 64 KiB without a loop), `movz x16, #q; lbl: sub sp, sp, #1, lsl #12; ldr xzr, [sp]; sub x16, x16, #1; cbnz
x16, lbl`, then the remainder and its probe. Such a body area forces a frame pointer (`fp_spec`), so
the loop runs under the `x29`-based CFA (`probeLoop_fp`), changes no CFA (`probeLoop_cfa`) and
carries no CFI (`Geometry.enterStep_loop_cfi`), and the body may not write `x29`. A realigned
prologue probes its descent when the descent and the realignment's gap reach 1 KiB, and always ends
with a probe of the realigned `sp`; a recordless frame whose save area has padding, and whose body
area is 1 KiB or more, probes `E − P` after the saves. A dynamic frame probes its body area's
descent whatever its size (`bodyDescent`, `prologue_dyn`), so with a body area its prologue ends
with a probe of the body's `sp` `B` (`prologue_dyn_probe`, which takes `0 < A_b`), and without one
the record's push touches `B`: its first allocation, which probes at most a page below
its `sp`, then keeps the stride. A probe reads 8 bytes inside the frame and
writes nothing. The probes protect the stack under **assumption A5**, that the guard gap below
the stack is page-aligned and at least the first gap's bound (1024 + 4096 bytes, the first
argument of `enter_gaps`'s `Gaps`), and when the caller kept the caller convention above (`sp`
within 1 KiB of an address it touched, at the call; for this code's own calls see "Probe
coverage"). A5 is the platform's and the convention the caller's, not theorems; that the guard
gap takes the first fault is the dynamic-stack harness's guard-gap claim (step 21.13, "Dynamic
frames").
GCC probes at its 64 KiB guard size; 4 KiB is stricter.

**Probe coverage** (step 21.6, `AArch64Asm.Frame.Proof.EnterTouches`). The bounds above are
theorems over raw runs, any resolver, and any memory: the stack below the entry `sp` may be
unmapped, which is the case the probes exist for. A raw path's touches are the lower ends of the
read and write spans it passes (`VerifiedAsm.Writes.touched`, `Touches`), and
`VerifiedAsm.ReachT` is `Reach` with the touches so far; `ReachA` is a logged prefix followed by
one attempted step whose outcome may be a rejection, so a faulting access is counted.
`Stride n lo l` says each address of `l` is at most `n` below the lowest so far from `lo`;
`Gaps first n lo l` is the form above (the first new lowest at most `first` below `lo`, each
later one at most `n` below the one before), and `Stride.gaps` turns a stride from `E` into the
gaps from any `lo₀ ≤ E + m`.

* The instruction lemmas (`AArch64Asm.Frame.Proof.Touch`): a probe touches `sp`, a load or store
  at `[sp, #c]` its address, an `stp` its two cells, and register-only instructions nothing,
  along every path of the step, a rejected one included: a probe of an unreadable address
  touches `sp` and reaches no next state.
* `enter_states_free`: the prologue's states from an entry `sp = E` that is 16-aligned with room
  for the frame below it (`N + realignMax ≤ E`, no wrap) and any memory. No prologue op reads
  memory, so the run matches `enter_states`' up to memory (`enter_sim`, over `noMem`), and no
  ownership premise (`Reserve`) is needed. Alignment and no-wrap stay: a misaligned `sp` rejects
  at the first access, and a frame that wraps has no range `[B, E)`.
* `enter_touches`: under those two premises, every raw prefix of the prologue touches only
  `[B, E)`, with `Stride 4096 E`. At its end, in a frame with a record, the lowest touch is less
  than 1 KiB above `sp`; in a dynamic or realigned frame it is at or below `sp`.
  `enter_attempts` gives the stride and range over every attempted prefix (`ReachA`), and
  `enter_gaps` is the docs' form over it, from any incoming touch `lo₀ ≤ E + 1024`:
  `Gaps (1024 + 4096) 4096 lo₀`.
* The proof runs the prologue's ops (`proOps`) with their ghosts: `fits_enter` gives the
  instruction at each executed index (`ProOp.Runs`; a save stores its slot at `[sp, #off]`), and a
  pure model, `Spaced` (`AArch64Asm.Frame.Proof.Spacing`), bounds `sp`'s distance below the lowest
  touch, the gap: a probe or the record's push resets it, a store at `[sp, #off]` lowers it to
  `off`, a `sub sp` adds its amount and the realignment at most `realignMax` more.
  `probedAlloc_touches` (a probed descent leaves no gap), `realign_touches` (the alignment and its
  probe) and the stores' lemmas compose into `proOps_spaced`, shape by shape. A recordless frame
  whose save area has no padding needs no header probe: its lowest save is at `sp = E − P`
  (`storesAtSp_of_pad`).
* `dynAlloc_touches` (`AArch64Asm.Frame.Proof.DynTouches`): a dynamic allocation's descent,
  wherever it sits in a function's code (`Sub (dynDescent lbl) W i`), from `sp = C` to `T`
  touches only `[T, C)`, with `Stride 4096 C`, and ends with `sp = T` and the lowest touch,
  seeded from `C`, at most `T`, from any memory; a touch at or below `T` exists when `T < C`
  (an empty descent touches nothing). `dynAlloc_attempts` is its `ReachA` form. `Stride.chain` joins it to the
  prologue's touches, whose lowest is at most `sp`.
* The caller's guard, `CallerGuard lo sp` (`lo ≤ sp + 1024`), is kept by more touches and by a
  higher `sp`. `callerGuard_static`: after the prologue of a frame with a record, with any later
  touches. `callerGuard_dynAlloc`: after an embedded dynamic allocation that starts within the
  guard.
* The guard at every call of a body, over the function's trace: `guard_trace` carries an
  invariant of the body's own states along a `ReachO` (a `ReachT` that also logs the touches of
  the steps taken at the activation's own states, its callees' excluded; every `ReachT` run has
  one, `ReachT.reachO`), with each own step preserving it or entering a call, and a call bridged
  by the callee's `Guarantee` (`InCallee`): the callee's return puts `sp` back at the call site
  with the same own touches.
* **The claim** (plan F5): for every function `Frame.function` emits, static or dynamic, with a
  frame pointer or without, at every call state of its activation that the body's run reaches,
  there is an address this activation itself touched (in its prologue, or at one of its own
  states, never a callee's) at most 1 KiB above `sp`. The premises are the contracts' on the
  body (`FunctionContractPD`'s `BodyInvPD`, `FunctionContractP`'s `BodyInvP`: any guarantee whose
  invariant has it and whose stop holds at the exits), the prologue's run from the entry (an
  aligned `sp = E` with room for the frame, any memory) and emission success, and in a dynamic
  frame, separately, `x29` the frame pointer at the body's start; the activation's
  states are told from its callees' by the contracts' identity, `x29 = F` in a dynamic frame and
  `sp = B` in a static one. `fn_callerGuard` (dynamic) and `fn_callerGuard_static` (static, with
  `sp = B` at every own state derived from the run, not assumed) state it from the entry;
  `fnSP_failGuard` states it at a protected static function's failure call
  `bl __stack_chk_fail`, the state `function_correct_sp`'s overwritten outcome reaches
  (`CanaryExit`, at `B`). A protected dynamic function's failure call
  (`function_correct_dyn_sp`) is told by `x29`: `CanaryExit` gives `sp` aligned and no relation
  to the live blocks beyond the caller's `Sk`, so its guard is not stated. A protected body's own
  calls are not covered: no contract describes them at trace level (`function_correct_sp` is an
  `Eventually` over the body), so there is nothing to derive their `sp` from yet.
* The code shape the guard reads each step from (`AArch64Asm.Frame.Proof.GuardStep`,
  `Proof.GuardCode`, `Proof.DynGuard`), with no step proof of the body's. `Nexts.op_frame` holds
  for every operation: its fall-through and its branches keep `x29` unless its `Writes.ofOp`
  lists it, and `sp` unless it writes `sp`, and a direct branch goes only to its target
  (`path_frame`, at an instruction of a unit). `GuardCode` says at each own position (each index
  of a part but an early return's epilogue past its entry, and the body's end) that is not an
  exit: a label, or an instruction (`InstrOk`) that in a dynamic frame does not write `x29`; a
  call (`bl`, `blr`) is in a frame with a record and falls through to an own position; a `br`
  goes to a `dispatch` part's declared targets, own labels (`TargetOk`); anything else is not a
  return, falls through to an own position, branches only to own labels (`BrOk`), and keeps
  `sp`, or, in a dynamic frame only, lowers it onto a probe (a descent's `sub`s) or is a
  release's `mov sp, x16` after its check (`cmp sp, x16; b.ls l; brk; l:`, whose label no other
  branch targets). Each exit is an instruction other than a call (`ExitOk`, the epilogue's
  first). `str x0, [x29, #16]` keeps `x29` (only a writeback writes the base). `Frame.function`
  checks it, and `BodyRows`, for every function it emits (`guardCheck`, in one pass with its
  tables built once: the own positions, the exits and the body-row indices as bit arrays, the
  labels defined at own positions and the releases' labels as sets, and each `dispatch` part's
  target list read once, not once per `br`; `guardCheck_sound`), so every function it emits has
  both (`function_guard`). The other checks already give every body this shape (a dynamic frame
  keeps `x29`, only the builders' parts write `sp`, a leaf has no call, every branch target is a
  label of the body and a dynamic part's no branch's), so the check refuses none of the bodies
  tested; that it refuses none at all is not proved.
* Dynamic frames: `guard_body` is `guard_trace` under any guarantee whose invariant has
  `BodyInvPD`: at an own state (`OwnSt`, its `x29` the activation's), `own_row` finds the
  instruction; a call enters `BodyInvPD`'s valid callee, which returns to the next own position
  with `sp` and `x29` as at the call; a `br` goes to `BodyInvPD`'s targets; a release's `b.ls`
  is taken only when `sp ≤ x16` (`RelJ`), so its `mov` raises `sp`. The body's own positions
  are body-row code by `BodyRows`. `body_callerGuard` (from the body's start) and
  `fn_callerGuard` (from the entry, through the prologue's `callerGuard_static`) classify every
  state the run reaches as own or a callee's (`CalleeRun`), and at every own call state give
  `CallerGuard` of the lowest own touch, for any order of parts. The recursive `rd` function
  (`tests/A64DynRecursionTests.lean`, `rd_callerGuard`, `rd_callerGuard_entry`) is an instance
  at every depth from its body premise, unchanged, and its emission; `cx_callerGuard` is one for
  `mark 0; dynAlloc 16; release 0; nop; blr x10` and an early return, from any guarantee of the
  body premise's form. The compiled check accepts 65536 `cbz`s to one label before a `blr`
  (`cbzBody`), and a `dispatch` part of 2048 `br`s declaring 2048 targets (`brsBody`).
* Static frames: `guard_body_s` is `guard_trace` under any guarantee whose invariant has
  `BodyInvP`: every state is own (`OwnStS`: an own position at `sp = B`) or a callee's, since
  no own instruction moves `sp` and a callee returns at `B` and stays out of the caller's own
  states (`StaysOut`). So every own call is at `B`, whatever the body writes to `x29`, and a body
  that calls has a record (`own_callAt_record`), whose prologue's lowest touch is its own and
  within 1 KiB above `B` (`enter_touches`; the prologue ends at `B`, `enter_end_sp`).
  `cxs_callerGuard` is an instance for `add x29, x0, #0; blr x10` in a frame with a record and
  no frame pointer, and `cxp_failGuard` for the same body's failure call with a stack
  protector.

x86-64's probes have no such theorems yet; their counterpart is a recorded follow-up.

### The frame code and the CFI

`Frame.enter c` and `Frame.leave c` (for a `CheckedFrameConfig`) are fragments built from
`geometry c.cfg` alone (`AArch64Asm.Frame.Code`): each step of `Geometry.prologue` and
`epilogue` is lowered to its instructions (`stepProg`: `pushProg`, `allocProg`, `realignProg`,
`deallocProg`, `popProg`, `add x29, sp, #0`, `add sp, x29, #0`, `probeInstr` and `loopProg`), the
saved registers are
stored after the first step and reloaded before the last, in pairs (`stp`/`ldp`, an odd last
one with `str`/`ldr`) at their `saveSlots` from `sp = E − storeDepth`, and a variadic
function's `x_NGRN`–`x7` are stored likewise (`gpSaveProg`). For example, a `twoStep` frame
with a frame pointer, `x19`–`x22` and a body of `0x12340` bytes is

    stp x29, x30, [sp, #-48]!      .cfi_def_cfa_offset 48; .cfi_offset 29, -48; .cfi_offset 30, -40
    stp x19, x20, [sp, #16]        .cfi_offset 19, -32; .cfi_offset 20, -24
    stp x21, x22, [sp, #32]        .cfi_offset 21, -16; .cfi_offset 22, -8
    add x29, sp, #0                .cfi_def_cfa 29, 48
    sub sp, sp, #18, lsl #12
    sub sp, sp, #832
    ...
    add sp, sp, #832
    add sp, sp, #18, lsl #12
    ldp x21, x22, [sp, #32]        .cfi_restore 21; .cfi_restore 22
    ldp x19, x20, [sp, #16]        .cfi_restore 19; .cfi_restore 20
    ldp x29, x30, [sp], #48        .cfi_restore 30; .cfi_restore 29; .cfi_def_cfa 31, 0
    ret

The CIE is CFA = `sp + 0` with the return address in column 30. After each step comes the
change of the CFA between `cfaAt k` and `cfaAt (k + 1)` (`cfaLeaveAt` in the epilogue):
`.cfi_def_cfa` when its register changes, `.cfi_def_cfa_offset` when only its offset does, so
the allocation and deallocation of a frame with a frame pointer emit none. The record gets
`.cfi_offset 29`/`30` after its push and `.cfi_restore` after its reload, every saved register
`.cfi_offset` after its store and `.cfi_restore` after its reload; the general-purpose save area
gets no rule. `Frame.epilogue c (last := false)` brackets the epilogue and its `ret` with
`.cfi_remember_state`/`.cfi_restore_state`. CFI correctness is tested, not proved: by the CFI
rows of `tests/A64FrameTests.lean`, the block-invariants test and `check_cfi.py` (below).

**The stack protector** (step 21.7). With `stackProtector` the canary is the top 8 bytes of the body
area, `canaryOff` bytes above the body's `sp`, which in a dynamic frame is `x29 − 8`. The guard is
glibc's `__stack_chk_guard`, reached through its GOT slot in every code model. The prologue ends
with the canary store, and every epilogue starts with the check, before `sp` moves, with its own
failure call:

    adrp x16, :got:__stack_chk_guard            // the store, after the prologue
    ldr x16, [x16, :got_lo12:__stack_chk_guard]
    ldr x17, [x16]
    str x17, [sp, #co]
    mov x17, #0
    ...
    ldr x17, [sp, #co]                          // the check, before each epilogue
    adrp x16, :got:__stack_chk_guard
    ldr x16, [x16, :got_lo12:__stack_chk_guard]
    ldr x16, [x16]
    cmp x17, x16
    mov x16, #0
    mov x17, #0
    b.eq .Lssp_ok0.f                            // past the failure call
    bl __stack_chk_fail
    .Lssp_ok0.f:
    ...                                         // the epilogue and its ret

Neither `x16` nor `x17` is left holding the canary, the guard or their difference. Beyond the
scaled range of `ldr`/`str` (`co > 32760`) the canary's address is put in `x16` first
(`movz`/`movk x16`; `add x16, sp, x16, uxtx`) and accessed as `[x16]`. In a dynamic frame,
whose body moves `sp`, the store and every check address the canary from `x29` instead:
`stur x17, [x29, #-8]` and `ldur x17, [x29, #-8]` (`FrameConfig.canarySlot`, `CanarySlot.fp`),
the check coming before the epilogue's `add sp, x29, #0`. The failure call is
inline, before the epilogue, so it runs under the body's unwind row. The `b.eq` skips exactly
the `bl`, to a label of its own just after it: `okLabel name k` for the function's `k`-th exit
(`.Lssp_ok<k>.name`; the prefix `.Lssp_ok` is reserved, as `.Lprobe` is: `Frame.function`
refuses it as a function name or a body's label, and refuses a body directive that names it:
`FnPart.reservedMention`). The label is 8 bytes on in
every layout, so branch relaxation ("Branch relaxation") never rewrites the `b.eq`, and it stays
right when other branches of the section are relaxed (a literal `b.eq #8` would be refused
there). The `bl` reaches any distance through the linker's veneers. The code is `fnProgSP`
(`AArch64Asm.Frame.Proof.Protector`), and its contracts `function_correct_sp` and, with a
dynamic area, `function_correct_dyn_sp` ("Frame and call proofs").

**What a protected function needs from the program and the link.** `Frame.function` does not
declare the two symbols its code references; the program must, for glibc:
`__stack_chk_guard` as an imported global object (`{ name := "__stack_chk_guard",
type := .object }`: not weak, since its address is loaded from its GOT slot and used without a
null check) and `__stack_chk_fail` as an imported function that is not weak
(`{ name := "__stack_chk_fail", type := .function }`). Without them `check` refuses the
program, even with an empty body, and it refuses a weak `__stack_chk_fail`; it accepts a weak
guard import, so keeping the guard non-weak is the caller's job (a successful `check` does not
make the guard load safe). The link must then provide a guard whose value stays the same while
the function runs and a `__stack_chk_fail` that does not return (assumption A7 of milestone 21).
Neither is proved: `function_correct_sp` and `function_correct_dyn_sp` ask for the guard's cells
with value `G` only at body entry and at the chosen exit, and stop at the call.

**The stack-protector check** (step 21.11, `AArch64Asm.Program.Protector`).
`Protector.protectorIssues p` lists, with their positions, the places where a program's code
lacks the protector's shape. Its specification `ProtectorSpec` is declarative, over the item
lists of the program's sections and its symbol table, and has three clauses:

1. every return instruction item (`ret`, `retaa` or `retab`, through any register) in a code
   section is an exit of a protected procedure (`Guarded`):
   * before it, a canary check of some slot `sl`, `sp + co` or `x29 − 8` (`checkItems sl ok`:
     the comparison, then
     `b.eq ok; bl __stack_chk_fail; ok:` with `ok` a reserved `.Lssp_ok` label), for an early
     exit `.cfi_remember_state`, then only epilogue items (`epiItem`, the 64-bit forms the
     epilogue emits: `add sp, sp, #imm`, `add sp, sp, x16, uxtx`, `add sp, x29, #0`, the
     reloads of `x19`–`x28` (`ldr Xn, [sp, #imm]` and `ldp Xn, Xm, [sp, #imm]`, no writeback),
     the frame record's `ldp x29, x30, [sp], #imm` (post-index only), `movz`/`movk x16`, `autiasp`/`autibsp`, and notes: CFI other than the procedures' and the
     early exits' bounds, comments, `.loc` and TLS-descriptor call markers);
   * after it, notes and then `.cfi_restore_state` for an early exit, `.cfi_endproc` for the last.
     So an early exit restores, after its return, the unwind row it saved before its epilogue.
     The check does not show that this row is the body's, or that it is still in effect at a
     later check's failure call: CFI after the exit may change it. In `Frame.function`'s output
     the body's code parts carry no CFI and each early exit's own CFI is inside its bracket;
   * its procedure, from its `.cfi_startproc` with no procedure bound since, begins with prologue
     items (`proItem`: stores to `[sp, #imm]`, `sub` into `sp` or `x16`, `add x29, sp, …`,
     `and sp, x16, …`, the probe `ldr xzr, [sp]` (8 bytes at offset 0), `movz`/`movk x16`,
     `cbnz x16` to a probe loop label and the label, `paciasp`/`pacibsp`, the BTI entry pad
     `bti c` (`Frame.entryPad`, step 21.9), all 64-bit, and notes) and then the canary store of
     the same slot (`storeItems sl`), with `co < 2^64` (`sl.Fits`);
2. every item of any section that names a reserved skip label (an operand, a literal load's
   label, a data word's expression, a relocation operator's symbol, a TLS-descriptor call
   marker's symbol) is that label's `b.eq`,
   followed by `bl __stack_chk_fail` and the label;
3. if any section calls `__stack_chk_fail`, the symbol table declares it an imported global
   function (`FailImport`: no definition in this object, global, of type function). So it is not
   nullable and its `bl` is a branch in every code model. Which object supplies the definition
   (the C library, another linked object or an interposer) is not checked; the resolved handler
   is assumption A7's. A call counts with its target `__stack_chk_fail` or
   `__stack_chk_fail + 0` (a zero addend, which the encoder emits alike); the return windows
   match only the exact `bl __stack_chk_fail`.

`protectorIssues_eq_nil_iff` proves that the check passes exactly when the specification holds.
`protectorIssues_sound` is its forward direction. The returns' check is linear in the number of
items: one pass over each section's items, with the reversed items before each point in an
accumulator and the procedure's state (outside one, before its store, or after its store of
`sl`). A store or a check is recognised by decoding its slot (`[x29, #-8]` through
`stur`/`ldur`, or `sp + co`) and then comparing the items with `canaryStoreProg sl` or
`canaryCheckProg sl ok`. Soundness needs no proof about the decoding. Completeness reads back the
slots `Frame` emits (`slotCo_canary`, through `movRev_movInto` beyond the scaled range; the
decoder reads at most three `movk`s). The store is recognised only where it begins right after
the prologue's items, and no store is a proper prefix of another (`storeItems_prefix`), so each
procedure has at most one stored slot. The references' pass reads each item's labels through
Kraken's `usedLabels` and `usedSymbols`, which append at each node of an operand expression. It
is linear for expressions of bounded size, such as the frame code's and the relocation forms',
and quadratic in the size of a left-nested sum, which a raw `Program` may contain.

`protectorIssues_function` (`AArch64Asm.Frame.Proof.ProtectorCheck`) proves that the generated
code passes. A program whose `__stack_chk_fail` is an imported global function (`FailImport`;
`Frame.functionWith` declares no symbols) and each of whose sections is a sequence of pieces
(`ProtPiece`) has no issues. A piece is either a function `Frame.functionWith` emits with
`FrameConfig.stackProtector`, under any `FnOptions` (with or without the BTI entry pad), or
items with no return that name no skip label, such as data. There is no premise on the body:
`Frame.functionWith` refuses a body directive that names a label with a reserved prefix, as a
branch's or a call's target, an address (`adr x0, .Lssp_ok0.f`), a literal load's label or a
relocation operator's symbol (`FnPart.reservedMention`, `directiveProblem_okFree`), as well as
one that defines one, and a TLS-descriptor call marker of one (`FnPart.markProblem`,
`markProblem_tls`); a code part has no data words. A dynamic-area part's code is the frame's
own, with no return, and `FnPart.dynProblem` refuses its CFI, its markers and a mention of a
reserved label (a label prefix `.Lssp` would make `.Lssp_ok`; `dynPart_ok`). In a protected
dynamic frame the store and the checks address the canary as `[x29, #-8]` (`stur`/`ldur`,
`CanarySlot.fp`), and the check accepts that slot as it does `sp + co`.

What the check does not give:

* the semantics. The clauses are about return instruction items and about items that name the
  skip labels, not about runs: a return encoded as raw bytes or a data word in a code section is
  not seen, and no path is followed. That the check is reached only after the store, that it
  compares the canary the prologue stored, and that the failure path does not return, are 21.7's
  `function_correct_sp` and assumption A7;
* an unchanged `sp` between the store and the check. In `Frame.function`'s output the body
  cannot write `sp`;
* tail calls and `br`. Only return instructions are checked. A function that leaves by `b` or
  `br` has no return to guard; the frame code emits neither as an exit;
* the guard. That `__stack_chk_guard` is declared, and not weak, is the caller's, as for
  `Frame.function`;
* symbols. The skip labels are local labels. A reference that names one through a symbol table
  entry is outside the item lists the check reads.

`tests/A64ProtectorTests.lean` has a fixture for each accepted form: each protected configuration
of the frame tests, both shapes, a leaf, a frame pointer, an outgoing area, a canary beyond the
scaled range and a probe loop. Each is tested with every return form and with bodies that have
early returns, calls and branches, and each again with the BTI entry pad (`bti c` without
`pacRet`, `paciasp` first with it).
Each refusal has an example and its reason: no check; a check of a slot the prologue did not
store; a store after an instruction that is not the prologue's; a return outside a procedure;
an instruction that is not the epilogue's between the check and the return (a `nop`, an `add`
that does not adjust `sp`, an `add sp` by a register other than `x16`, an `ldr` not from
`[sp, #imm]`, a 32-bit reload, `ldr x0, [sp, #8]`, the frame record's `ldp` without its
post-index); an early exit without its `.cfi_restore_state` or its `.cfi_remember_state`; a
`__stack_chk_fail` that is weak, defined in the object or not declared, also when its only call
is `bl __stack_chk_fail + 0`;
a probe other than `ldr xzr, [sp]`, or a pad other than `bti c`, before the store; raw code's
`adr` of a skip label (in a body, `Frame.function` refuses it, and an `adr` of a `.Lprobe`
label); a TLS-descriptor call marker naming one (in a body, `Frame.function` refuses it); and a
data word naming one. `check` runs it under `Target.stackProtector` (`--stack-protector`, step
21.12; `Error.stackProtector`, `CheckedProgram.stackProtected`).

The public fragments' clobbers are what they *may* change, a conservative summary: the
prologue's are `sp`, `x16` and, with a record, `x29` (`enterClobbers`), and the epilogue's
`sp`, `x16`, `x29` and `x30` with a record, and every saved register (`leaveClobbers`), even
where the code writes fewer (an empty frame moves no register; the prologue of a frame with a
record and no frame pointer never sets `x29`, though the epilogue's pop of the record does). Neither writes `x0`–`x8`, uses `x17` or `x18`, or sets NZCV.
The pieces they are built from (each step's code, the saves and the reloads, and
`Geometry.enterFrag`/`leaveFrag`) are `Fragment`s too, each with the clobbers of exactly the
code it holds.

### Functions and the body's obligations

`Frame.function cfg name parts` takes the body as a list of `FnPart`s, `code f`,
`earlyReturn`, which becomes `Frame.epilogue c (last := false)`, `dispatch f targets`, a
register branch's code (a jump table's, `Jump.tablePart`) with the labels its `br` may reach,
and the dynamic-area parts `dynAlloc`, `alloca`, `mark` and `release` ("Dynamic frames"); the result is `name:`,
`.cfi_startproc`, the prologue, the body, the final epilogue and `ret`, and `.cfi_endproc`. It
computes the geometry and the early epilogue once, and flattens the parts in one pass.
`Frame.function` refuses a configuration `FrameConfig.check` refuses, and a body that breaks its
syntactic obligations (`FnPart.ok`):
* every direct branch (`b`, `b.cond`, `cbz`/`cbnz`, `tbz`/`tbnz`) targets exactly a `.L` local
  label defined in the body: no addend, no literal or `.`-relative displacement, and no other
  name, of any binding or visibility. A non-`.L` name can leave the frame: a default-visible
  global may be reached through the PLT and preempted, and a `.weak` one, `.hidden` or not, can
  be replaced at static link time by a strong definition elsewhere. GNU `as` keeps no `.L` name
  in the symbol table, and the program checker refuses one among a program's symbols, so the
  spelling alone settles it;
* no data (`Directive.byteArray`, `Directive.word`) in a code part: `.4byte 0xd65f03c0` executes
  as `ret`. A code part is a `Fragment`, so it cannot switch section or hold `.zero` or `.align`;
  read-only data goes in its own section, outside the function;
* no `br`, `ret`, `retaa` or `retab`: the body leaves only through the generated epilogues.
  A `dispatch f targets` part may hold `br`, and only it: its `targets` are non-empty, and each is
  a `.L` label defined in the body, as for a direct branch. That the `br` lands on one of them is
  semantic, a `BodyInv` premise below (for a jump table, `Jump.toBr_runs` and `Jump.br_lands`
  give it at a `br` reached through the dispatch, under their premises; see "The contract
  change");
* no CFI directive in a code part: the frame code's rows are the whole function's, so every
  generated epilogue starts from the body row `Geometry` predicts. (Body CFI that moved the CFA,
  such as `.cfi_def_cfa_register 29` after copying `sp` to `x29` in a frame without a frame
  pointer, would be right in the body but wrong after the epilogue reloads `x29`.)
* every TLS-descriptor call marker of a part (`Fragment.tlsdescCalls`, `(k, s)`) marks the
  descriptor call `blr x1` (`FnPart.markProblem`), as `Emit.descriptorSeq` places it: `as`
  attaches `R_AARCH64_TLSDESC_CALL` to the instruction after `.tlsdesccall`. A fragment's
  markers mark its own directives by construction (`Fragment.tlsdescCalls_lt`: `k` is below
  its length, as `Frame.concat`'s are too), and `++` keeps each on its directive
  (`Fragment.marks_append`), so a marker cannot come to mark another part's instruction. Its
  CFI entries are at its own positions in the same way (`Fragment.cfi_le`: `k` is at most its
  length), so `++` and `Frame.concat` do not move one past another part's first directive
  (`Fragment.cfiAt_append`). An entry at a part's end shares the boundary with the next part:
  it is emitted before that part's first directive, ahead of the next part's own entries at `0`;
* in a leaf configuration, no call (`isCall`: `bl`, `blr` and the TLS descriptor call), so no
  `CodeModel.call` sequence either;
* a direct call `bl` targets exactly a label (no addend, literal or `.`-relative displacement)
  not defined in the function, or the function's own entry `name` (recursion enters at the
  prologue, as any caller does). `bl .Lbody-4`, or `bl` to a label of the body, would run the
  prologue or the body again with the frame already set up: the CFA would be wrong, and an
  epilogue would reload from the wrong slots;
* no write to `sp`, including the writeback of a pre- or post-indexed access (`str x0, [sp,
  #-16]!`): `sp` is the CFA's base in a frame without a frame pointer, so `sub sp, sp, #16` …
  `add sp, sp, #16` would leave the row 16 bytes off in between, and in every frame the epilogue
  reloads from `sp`;
* no write to a register of `x19`–`x30` that the row keeps (`FnPart.keeps`): the body may write
  only the saved registers, `x30` when there is a record (calls write it), and `x29` when there
  is a record but no frame pointer (`FnPart.mayWrite`). With a frame pointer `x29` is the CFA's
  base, and without a record `x29` and `x30` keep the caller's values (and `ret` uses `x30`).
  What an instruction writes is `Writes.ofInstr`: its destination registers, the base of a pre-
  or post-indexed access, and `x30` for `bl`, `blr` (a TLS descriptor call's included), `pacisp`
  and `autisp`.

After these, `Frame.function` runs two whole-function checks, each read back as a theorem from the
function's emission: the body's code is in the shape the caller's guard is proved for (`guardCheck`,
`function_guard`; see "Probe coverage"), and a frame with a stack (`N > 0`) and no stack protector
is at the unwind rows the signed entry boundary is proved for (`boundaryRows`,
`function_boundaryRows`: unsigned CIE rows at the entry and, with `autiasp; ret`, the `ret`; CIE
rows signed as `pacRet` says where the prologue has `sp` at the entry's and has not set `x29`, and
at each epilogue's return instruction; `sp` strictly below the entry's, by at most `N + realignMax`,
at every other prologue and epilogue instruction). A frame with no stack (`N = 0`, a leaf) has no
such rows to check, and neither does a protected one here: `boundaryRows` reads the code without a
protector (`fnFrag`), a protected function's code (`fnProgSP`) has the canary store and checks at
other indices, and there is no protected trace-level contract to use the rows ("What is not there
yet"). Neither check refuses a function the checks above accept, in the tests (for `boundaryRows`,
every configuration of `tests/A64FrameTests.lean` with each `pacRet`, `dynamic` and
`stackProtector`, three bodies each); that they refuse none at all is not proved.

Two obligations are semantic, and are the body's premises in the frame contracts below rather
than checks: the body leaves the frame record and the saved registers' slots in memory alone
(the row says they hold the caller's values, and the epilogue reloads them), and every other
call (a `bl` to a name defined elsewhere, `blr`, the TLS descriptor call) enters a valid callee
at its entry. Slots relative to `sp` in the body area are the body's to use.

### The contracts

`AArch64Asm.Frame.Spec` states the contracts of the frame code, of calls from a frame and of
`va_start` as `Prop`s (milestone 17). Milestone 19 proves every one of them ("Frame and call
proofs"), `CallRule` for every frame with a record; the Kraken gaps the proofs work around are
[`KRAKEN.md`](KRAKEN.md), "Kraken gaps for the AArch64 frame and call proofs (milestone 17)"
and "Kraken gaps met by the milestone 19 proofs". Every address in them comes from `Geometry`.

**Aligned runs.** AAPCS64 ("The stack") requires `sp` to be 16-byte aligned at a public
interface and wherever memory is accessed through `sp`. The contracts require more, an aligned
`sp` in every state of the frame code, the body and the callees they assume: a restriction of
the contracts, not an ABI rule. The layout theorems `prologue_aligned` and `epilogue_aligned`
show that the distance from `E` to `sp` the steps describe is a multiple of 16 after each step;
that the emitted instructions run aligned is part of `enter_correct` and `leave_correct`, whose
runs are aligned runs, and the block-invariants test checks it on concrete runs too. The body's
ban on writing `sp` says nothing of its callees, whose alignment the contracts assume.
`alignedStep e` is Kraken's AArch64 `step1 e` restricted to states with `sp % 16 = 0`
(`SpAligned`). It constrains every state a run leaves, but not the state it stops in, so every
run contract also has `SpAligned` in its final state (`LeavePreservesMem`, which states only
memory, does not); `aligned_run_all` (proved)
says the two together give alignment at every instruction boundary. `alignedMachine` is the
core's `Machine` over `alignedStep`, with `AArch64Asm.machine`'s clobbers and its lift laws
proved, and `alignedGuardedMachine` its `GuardedMachine` instance, so `Verified`, `seq` and the
guarded runs work over it unchanged.

**The frame invariant.** `FrameInvS cfg e S R ra t s` is the state in the body of a function
entered in `t` (entry `sp` `E`) with `AAPCS64.Call (stackNeed cfg e t) R ra t`, the caller
reserving exactly `stackNeed cfg e t = N + gap E + e` bytes below `E` (the frame, this `E`'s
realignment gap, and `e` bytes for callees). Separately, `FrameInvS` requires, and `EnterContract` and
`FunctionContract` take as a premise, the no-wrap bound `N + realignMax + e ≤ E` (`noWrap`'s):
a precondition on the entry `sp`, which an aligned `E` too low for the frame and its callees'
reservation fails. It is independent of the actual gap, not of `E`. In `FrameInvS`, `E` is 16-aligned; `sp` is the body's `B`; `x29 = E − fpToCfa` with a frame pointer; without a record, `x30` is still `ra`
and `x29` the caller's; every callee-saved register the frame does not save is as on entry; and
memory is the frame's own parts (`FrameParts`: the general-purpose save area holding the entry
`x_NGRN`–`x7`, the saved registers' entry values, the record `(t.x29, ra)`, the padding and the
realignment gap), the body area (exactly its bytes, `BodyArea`) with contents described by `S`,
the callees' reservation `Reserve e B` and the rest `R`. `areas_disjoint` makes the frame's parts
and the body area tile `[B, E)`; with `Reserve e B` below `B`, they split the reservation
`[B − e, E)` exactly. `FrameInv` is the instance where the
body area is just owned (`frameInv_eq`).

**The contracts:**
* `EnterContract c`: the prologue, from `AAPCS64.Call` and the no-wrap bound
  `N + realignMax + e ≤ E` (above; `AAPCS64.Call` alone does not give it) to
  `FrameInv ∧ SameArgs ∧ SpAligned`, changing only `enterClobbers` (`SameArgs`: `x0`–`x8` as on entry). Proved (milestone 19):
  `enter_correct`, for every checked configuration;
* `LeaveContract c`: the epilogue without `ret`, from `FrameInv` to `AfterLeave`, changing only
  `leaveClobbers` and with final memory equal to the initial memory (`LeavePreservesMem`, its
  memory half, without `SpAligned`), so a result predicate over registers outside
  `leaveClobbers` and over memory survives it. Equal final memory does not exclude a store that
  is later undone; the block-invariants test rejects every epilogue store. Proved (milestone
  19): `leave_correct` and `leave_preservesMem`, for every checked configuration;
* `FunctionContract c parts`: for a frame without a stack protector, the prologue, body and
  epilogue (`fnProg`, the code `Frame.function` emits for `parts` it accepted), linked (`LinkedAs`, a shape relation: each
  directive is unchanged, or a symbolic `bl` replaced by a `bl` with some displacement; it does
  not require every call resolved, nor that a displacement reaches its symbol. Neither does the
  rest of `FunctionContract`: its body premise checks a call's actual target against the
  caller's `ValidEntry` and `BodyInv`, not against the original symbol. The binding premises
  are `CallRule`'s (`Call26At`, `addrValue`, the GOT slot), which a caller may use in proving
  the body premise), from `AAPCS64.Call` and the no-wrap bound `N + realignMax + e ≤ E`
  (above) to `pc = ra ∧ SpAligned ∧ AAPCS64.Ret ∧ Q`, under the other premises in its
  statement as well: `Frame.function` accepted `parts`, `ValidEntry` excludes the function's
  code past its entry, `d` is disjoint from `leaveClobbers`, and the two below.
  `pc = ra` is stated because Kraken's `AAPCS64.Ret` has no condition on `pc`. `Q` survives
  the epilogue only by a premise: it reads an observation set `d` of registers disjoint from
  `leaveClobbers`, and memory (agreement on `d` with equal memory preserves `Q`), so a fact
  about a saved register's value in the body does not carry past its reload. The body premise
  starts the body at its entry address, from every state in `FrameInv … R` with the arguments
  as on entry (`SameArgs t s`: `x0`–`x8` as at the function's entry, which the body may rely
  on), and requires every guarded aligned run to reach an epilogue (the final one or an
  `earlyReturn`'s) in `FrameInv … R'`, the rest of memory now `R'`, with `Q`, at this
  activation's `sp`, with `BodyInv` at every state of the run.
  `BodyInv` constrains only the states of this activation: those whose `pc` is the function's
  body-row code (`bodyCode`: the instructions whose unwind row, read from the CFI the function
  emits, is the body's; a frameless function's entry included) and whose `sp` is this
  activation's `B`. There the frame's unwind state is intact, as the body row reads it (`UnwindOk`: the unwind cells,
  `UnwindCells`, the record and the save slots; without a record, `x30 = ra` and `x29` is the
  caller's; with a frame pointer, `x29` is the CFA's base); a `br` lands on a label that the `dispatch` part holding it
  declares (`dispatchBrs`: each `br` matched by its own address); and a call enters a valid callee (`EntersValidCallee`): its
  step reaches a `ValidEntry` (a procedure entry, or a veneer or PLT entry to one; the parameter
  excludes the function's own code past its entry) that is not the continuation, from which
  every guarded aligned run returns, aligned, with `x19`–`x29` as at the entry (`ReturnsFrom`), the caller's
  unwind cells kept throughout, and none of the function's own states entered at `sp = B`
  before the return (`StaysOut`, with `Own` the function's `OwnState` for that call: a state at
  its code, but at a CIE-row address one with the call site's registers, `NestedAt`).
  Proved (milestone 19): `function_correct`, for every frame and parts, in
  `AArch64Asm.Frame.Proof.Function`; `AArch64Asm.Frame.Proof.CallExample` applies it to a
  function with a frame pointer whose body is a `bl`, with the body premise discharged from
  `callRule_correct`'s conclusion by the generic `bodyInv_of_staysOut` ("Composing calls into
  `FunctionContract`");
* `CallRule cfg`: a call that `CodeModel.call` emits, as linked in its unit, from call-site
  states `Pre` in `FrameInvS` with the outgoing arguments at the bottom of the body area, in a
  frame with a record. A return
  (`Returned ret B`) is the continuation's `pc` **and** this activation's `sp = B`, so a
  recursive activation reaching the same code is not one. A return or the enclosing run's stop
  condition `Stop` (say `FunctionContract`'s epilogue entries), together `Halt`, is a boundary
  that no run steps past; `Stop` must not hold in the call's own code. Given the callee's
  contract (`CalleeContract`: from `AAPCS64.Call` with the arguments at `sp`, every guarded
  aligned run stops at the first `Halt` state, and that state is a return, with `AAPCS64.Ret`
  and the argument area still owned, the caller's locals in place (`LocalArea`) and the result facts
  `Mres`), and a taken call's callee that is not its continuation (`a ≠ ret`), the rule has two
  phases. A taken call's first phase ends at the state the call actually reaches at the callee's
  entry; the second goes from there to the first return, in `FrameInvS` with `Mres` of that entry
  state. A skipped call (a null weak reference) ends directly at the continuation, with only `x16`
  changed. The link model's premises tie the emitted call to the callee: a well-formed AArch64
  layout of the call's unit (`A64Layout`), the model's binding of the symbol with matching
  nullability (`null sym = nullable`, `M.addrValue null sym = some a`), and a 4-aligned target for a
  taken call; on the direct path the call site's resolution (`M.Call26At`), and on the GOT path
  `M.got sym = some slot` as well as the filled slot. The direct path goes through
  `AlignedVeneerAvoiding`, an aligned form of the link model's `Veneer` (a PLT entry or a linker
  veneer must keep `sp` aligned, and reach the callee without stepping from a return, a `Stop`
  state, one where the caller's unwind cells fail, or one of the caller's own states `Own` at `sp =
  B`), and the GOT path needs the slot filled in the frame's rest. The caller's unwind cells hold
  throughout the call. The caller names its own states, `Own`, a set of machine states (for a
  function's call from `s` to `ret`, `OwnState … s ret`: at its code `fnCode`, but at a CIE-row
  address one unwinding there to the call site), and the callee's contract says it is in none of
  them at `sp = B` until it returns (`StaysOut`). In return, every own state of the call's first
  phase with `sp = B` is the return or one of the call sequence's own states (`CallStaysOut`;
  `CallSeqState`: the call site's state but for `x16`, at the call's own addresses), and every state
  of the callee's phase stays out (`StaysOut`). With `Own := fun _ => False` this is the rule as
  milestone 17 stated it (`CallRule.cells`). These summarise the premises; the full list is the
  statement's. Proved (milestone 19): `callRule_correct`, for every frame with a record, in
  `AArch64Asm.Frame.Proof.Call`. That is every frame that may call: a frame without a record is a
  leaf, where `Frame.function` refuses calls;
* `CallCorrectAligned`: `call_correct` (`AArch64Asm.Link.Lowering`) for aligned runs, through
  an `AlignedVeneer`. Proved (milestone 19): `call_correct_aligned`, from the stronger
  `callSeq_always` that `CallRule` uses, both in `AArch64Asm.Link.Aligned`;
* `StartContract s o`: from a state with `sp` aligned, the save operand evaluating to
  `E − G` and the CFA operand to `E` (`G = s.gpSize`; a frame's operands do,
  `FrameInvS.vaStart_operands`, raw ones must), and the `va_list`'s 32 bytes owned in the
  model's memory (their hardware write permission is the caller's), 8-aligned and disjoint
  from the live general-purpose save area and the rest, `Varargs.start s o`
  stores the `va_list` ("Calls and varargs on AArch64"), changing only
  `StartOps.clobbers o`; `FrameStartContract cfg v` is `Frame.vaStart v` in a
  frame's body, with the `va_list` in the body area or in the rest, back in `FrameInvS`.
  Proved (milestone 19): `start_correct` and `frameStart_correct`, for every start state,
  operand set and configuration.

Proved there, besides the aligned machine and `aligned_run_all`: `AlignedVeneer.refl`, the
bridges `FrameInvS.toFrameInv`, `FrameInvS.sp_aligned`, `FrameInvS.unwindCells` and
`FrameInvS.vaStart_operands` (a frame's `va_start` operands are the `save = E − G` and
`cfa = E` that `StartContract` takes), `LinkedAs.append` and `linkedAs_call` (a function's
linked call sites are `CallRule`'s units), and checks that the contracts are not vacuous:
`FrameInvS.body_nonempty`, `Geometry.bodyArea_of_parts` (the memory a callee returns is the body
area `FrameInvS` needs back), `CallRule.callee_of_skipped`, `CalleeContract.of_eq`,
`Called.not_returned` and `StartContract.va_ne_save`.

### Dynamic frames

A frame with `FrameConfig.dynamic` has a dynamic area below its static frame, and with
`FrameConfig.alloca` one whose blocks live until the function returns. Its shape is `twoStep`
with a frame pointer (`dynamic_shape`, `dynamic_fp`): `x29` holds the record's address `E − P`
from the end of the prologue. `FrameConfig.check` accepts it, with or without a stack protector
(whose canary is then at `x29 − 8`, "The stack protector").

**The blocks** (`AArch64Asm.Frame.Dynamic`, step 21.4). `Frame.dynAlloc cfg size dst lbl
log2Align` allocates `size` bytes (a register other than `x16`/`x17`, or a constant below
`2^31`) aligned to `2^(max 4 log2Align)` below `sp = C`: the block is
`D = alignDown(C − N, 2^k)`, returned in `dst`, and the new `sp` is `T = D − outPad`, so the
outgoing area stays at `sp`. It traps (`brk #0x3e8`) before any write of `sp` if `C − N` or
`D − outPad` would wrap, and probes each page of the descent. `Frame.alloca` is `dynAlloc` in a
frame with `alloca`. `Frame.mark cfg i` stores `sp` in the 8-byte slot `i`, addressed from
`x29`; `Frame.release cfg i lbl` loads it, traps unless `sp ≤ mark`, and moves `sp` up to it.

**In a body** (step 21.5a). The parts `dynAlloc size dst lbl log2Align f`,
`alloca size dst lbl log2Align f`, `mark i f` and `release i lbl f` carry the fragment `f` of
their builder (`FnPart.dynAllocOf`, `allocaOf`, `markOf`, `releaseOf` make them), and are the
body's only writes to `sp`. `FnPart.ok` rebuilds each part's fragment for the frame (with the
`…In` builders at one `DynCtx` per body: the geometry, the slots and the layout check computed
once) and refuses
a part whose code or clobbers are not exactly the builder's, that carries CFI, whose label prefix
is not a `.L` label or starts with `.Lprobe` or `.Lssp_ok`, or one of whose labels is the
function's entry, or is defined twice in the body or also by a code part (the labels are
counted once per body). A code part's
branch may target only code parts' labels, and its direct call no label of the body, so the body
enters a dynamic part only at its start. The static frame's cells are addressed from `x29` in a
dynamic body, whose `sp` moves: the mark slots, the local slots (`Geometry.slotAddr` gives a
dynamic frame's slot as `x29 − (A_b − slotOff i)`, and an outgoing-argument slot, by its purpose
(`Geometry.slotOut`) and so even one of no bytes, relative to the current `sp`, where a call reads
its stack arguments), `va_start`'s save-area and CFA operands, and the canary (`x29 − 8`). Every
epilogue of a dynamic frame
begins `add sp, x29, #0` (`mov sp, x29`), as a realigned one does, so it leaves from whatever
`sp` the body's blocks left (`epilogue_dyn`, `leave_fromFp_run`).

**The frame invariant** (`AArch64Asm.Frame.DynSpec`). `FrameInvD cfg e L Out R ra gh t s` is
the frame invariant at the current `sp` `C`, the `sp` of the most recent live block of the ghost
`gh` (`DynGhost`), or the body's `B` with none. Memory is the frame's parts, the locals' part of
the body area (holding the live marks, `MarkCells`, and the locals `L`), the live blocks
(`Blocks`: each owns the extent from its `sp` above the outgoing area to the previous one's, its
contents fixed in footprint), the active outgoing area `[C, C + out)` with contents `Out`, the
callees' remaining budget `Reserve (e − (B − C)) C`, and the rest `R`. Every live mark holds `B`
or a live block's `sp`, and no more than an older one (`MarksOk`); a release to the `k`-th most
recent mark retires it and the `k` younger ones by their position, also those that saved the
same `sp`, and their cells go back to the locals. The marks are a stack, as the scopes they come
from are: a release closes its mark's scope, and the next scope marks afresh. A dynamic frame's `sp` moves, so the activation is identified by `x29`:
a callee may not reach this function's body-row code with `x29 = E − P` before it returns
(`StaysOutD`), and an exit is an epilogue's entry with that `x29` (`atExitD`). The call rules
`CallRuleD` and `CallRulePD` are `CallRule` and `CallRuleP` at the call site's `C`: the
callee gets the remaining budget below `C`, its stack arguments at `C`, and the static frame,
the blocks and the rest as its untouched rest.

Proved (`AArch64Asm.Frame.Proof.DynFrame`, `Proof.DynCall`):
* `FrameInv.toD`: the prologue's `FrameInv` is `FrameInvD` with no block and no mark;
* `FrameInvD.dynAlloc`, `FrameInvD.alloca`, `FrameInvD.mark`, `FrameInvD.release`: from
  `FrameInvD`, each part's fragment, as `FnPart.ok` accepts it, runs to its end in `FrameInvD`
  with the ghost updated (a new block below `C`, its extent holding the block and the previous
  outgoing area, or none for an allocation that moves `sp` by nothing, `DynGhost.allocFrom`; a
  new live mark, its slot owned in the locals beforehand; a release to the `k`-th live mark `v`,
  `sp := v`, the blocks below `v` freed into the budget and that mark and the `k` younger ones
  retired into the locals), changing nothing but its clobbers and keeping `x29` and the
  callee-saved registers. An allocation's premises are that it does not trap and stays within
  the budget; a release's, that its mark is live;
* `callRule_dyn_correct` and `callRuleP_dyn_correct`: `CallRuleD` and `CallRulePD` hold for
  every configuration (the same cores as `callRule_correct` and `callRuleP_correct`, at `C`);
  `FrameInvD.callArgs` and `FrameInvD.of_retArgs` connect `FrameInvD` with the callee's
  arguments and results;
* `FrameInvD.slotAddr_local`, `FrameInvD.slotAddr_out`, `FrameInvD.vaStart_operands`: in every
  state of a dynamic body, a local slot's `slotAddr` evaluates to its place in the body area
  (`Geometry.markAddr`, where `FrameInvD` has it), an outgoing slot's to the current `sp` plus
  its offset, and `va_start`'s CFA and save-area operands to `E` and `E − G`;
* `atExit_dyn`: from `FrameInvD`, the epilogue runs as from `FrameInv` at `B`, whatever `sp` the
  dynamic area left (`FrameInvD.toFrameInv`);
* `FrameInvD.scope`, `FrameInvD.twoScopes` and `FrameInvD.twoScopes_zero`: `mark i`, an
  allocation of a constant (0 included) and `release i` compose by `FragmentSpec.seq` (the
  parts are label-closed: `markProg_closed`, `releaseProg_closed`, `dynAlloc_closed`) and end in
  the ghost they began with, slot `i`'s cell back in the locals as its bytes
  (`markCells_retake`, `FrameInvD.mono_locals`), so a second scope of the same slot follows.

**The function** (step 21.5b, `AArch64Asm.Frame.DynFunction`). `FunctionContractD c parts` and
`FunctionContractPD c parts` are `FunctionContract` and `FunctionContractPK` for a dynamic,
unprotected frame. They are separate contracts, not generalisations: a dynamic body's exit is
told by the activation's frame pointer (`atExitD`, an epilogue's entry with `x29 = F`), whatever
`sp` the live blocks left, its frame invariant there is `FrameInvD` with whatever locals,
outgoing area and ghost, and its allocations and releases have a terminal outcome; folding these
into the static contracts would change every static body's premise. The two share the prologue,
the epilogue and its `ret` (`exitAt_of`).

* **The body premise**, from every body start in `FrameInv` with the arguments (`FrameInv.toD`
  gives `FrameInvD` with no live block): every run stops at the first exit, in
  `FrameInvD … R'` with `Q`, or at a **trap of the body** (`DynTrapAt`: the `brk` of an
  allocation's check or of a release), with the prover's `Tr t i` for the trap at body index
  `i`; with `BodyInvD` (`BodyInvPD`) at every state, which asks, at the body-row code with
  `x29 = F`, for the unwind state, for `sp` within the reservation (`InReserve`:
  `B − e ≤ sp ≤ B`, at every step of a descent too), and for a call to enter a valid callee
  that stays out of the body-row code with `x29 = F` until it returns. A recursive
  activation's prologue and epilogue have `x29 = F` too, but they are not body-row code. The
  no-wrap premise is the body prover's: an exit is reached only through
  allocations whose `FrameInvD.dynAlloc` conditions hold, the new `sp` within the reservation
  the caller grants among them.
* **The conclusion**: from `AAPCS64.Call`, the run returns to `ra` with `AAPCS64.Ret` and `Q`,
  or stops at a trap with `Tr t i`. At trace level, the guarantee stops at the first return or
  trap, with `FnSegInvD` at every state: `FnSegInv`, with each prologue state's description
  (`ProStateAt`, its `x29` among its registers) and the epilogue entered from `FrameInvD` with
  memory as at the exit (`EpiStateD`; `exitRetAtD`, from `exitRetAt_of`), which a recursive caller
  reads; under `ReturnsOnceD` (`ReturnsOnce` with exits in `FrameInvD`; `ReturnsOnceD.of_frame`). It
  has no trace decomposition: its consumer, the frame states of `AArch64Asm.Frame.States`, is
  not stated for dynamic frames yet.

Proved (`AArch64Asm.Frame.Proof.DynFunction`):
* `leave_dyn_spec`: `LeaveContract` from `FrameInvD` (`atExit_dyn`); `leaveDynVerified`,
  `leaveDynProgressing`, `exitRetAtD`;
* `function_correct_dyn : ∀ c parts, FunctionContractD c parts` and
  `functionP_correct_dyn : ∀ c parts, FunctionContractPD c parts`;
* the traps as terminal outcomes: `DynTrapAt.of_dynAlloc`, `of_alloca`, `of_release` (the
  `brk` that `dynAlloc_trap` and `release_trap` reach, from a part's start in the function, is a
  trap of the body), `DynTrapAt.brk_at` (it is a `brk` in the linked unit) and `rejects_at_brk`
  (no step follows it, so the prologue's and the epilogue's states, which step, are not traps);
* `bodyInvD_of_staysOut`: `BodyInvD` at every state of a call's run, from `callRule_dyn_correct`'s
  activation identity (`CallStaysOutD`, `StaysOutD`);
* `DynExample.exd_correct` (`AArch64Asm.Frame.Proof.DynExample`): a function with the frame
  `{ dynamic := true }` and the empty body, in every unit and against every resolver, returns
  with `AAPCS64.Ret` and its argument, through `function_correct_dyn`.

**The body, part by part** (`AArch64Asm.Frame.Proof.DynStates`, `Proof.DynBody`). At a state
inside a dynamic-area part `BodyInvD` reduces to the unwind cells, which are in memory: `x29` is
the frame pointer throughout, a dynamic frame has a record, and the parts hold no call and no
`br` (`bodyInvD_of_cells`, `bodyInvPD_of_cells`). So the part lemmas need only that memory is as
at the part's start, and that is proved per opcode, not per state: `keepsMemOp` lists the
operations the parts use that leave memory alone (`interp_of_keepsMem`), and `MemShape` allows
one final store (`mark`'s; `interp_of_store`). `always_of_part` lifts a part's run in its own
executable, as its `FragmentSpec` or trap theorem gives it, to a run of the unit with an
invariant at every state: a step from outside the part changes nothing there, so the descent
loop and the trap path are covered with no description of their states. Per-state lemmas like
`enter_states` would restate each run lemma's case analysis for every part; the per-opcode facts
serve any part whose code keeps memory.

`sp` is the one register `BodyInvD` asks for mid-run (`InReserve`). `always_of_part_inv` carries
a step invariant `J` of the part's own executable alongside (`AArch64Asm.Frame.Proof.DynSteps`):
for a part that keeps `sp` (`SpShape`: all of a mark, the checks and result of an allocation, a
release but its final `mov sp, x16`) `sp` is as at the start (`SpInv`, `step1_spInv`); for an
allocation's descent, a table of facts by index (`DescK`, kept by `step1_descK`) gives
`T ≤ sp ≤ C` at each instruction. An allocation is run as three pieces (`body_seg`, a piece of a
part, at its offset): the checks to `x16 = T`, the descent to `sp = T`, the result; its end is
`FrameInvD.dynAlloc_end`, the conclusion `FrameInvD.dynAlloc` draws from the whole fragment's
run.

`x29` is the frame pointer at every state of a part, again per opcode: no instruction of a
dynamic-area part has `x29` as its destination, nor an `ldr` as its base, which a writeback
would change (`keepsFpOp`, `interp_of_keepsFp`; `FpShape` allows one final store, and `FpInv`
and `step1_fpInv` carry it as a step invariant). A recursive callee's `StaysOutD` needs it: a
state of the callee's own body has the callee's `x29`, not the caller's.

`BodyFrame` is what the part lemmas ask of the invariant and the stop, within the reservation,
at states with the unwind cells and the rest `R` in memory (`FrameMem`) and `x29` the frame
pointer; `BodyFrame.D` and `BodyFrame.PD` meet it for the two contracts (a return of the
activation has `sp = E`, above the reservation, so it is not a stop there, whatever the return
address).
Each lemma runs a part from its place in the body and continues from its end, so a body composes
by nesting them:
* `body_seg` (a memory-keeping, label-closed, resolver-free piece of a part, with a step
  invariant bounding `sp`), `body_part` (a whole part that keeps `sp`), `body_fragment` and
  `body_trapRun`; `body_allocRun` and `body_allocTrap` (an allocation, piece by piece);
* `body_dynAlloc`, `body_alloca`, `body_mark`, `body_release`, from `FrameInvD` to `FrameInvD`,
  and `body_dynAlloc_trap`, `body_alloca_trap`, `body_release_trap`, stopping at the `brk`;
* `body_scope` (`mark i; dynAlloc; release i`, back in the scope's starting frame) and
  `body_scope_trap` (stopped at the allocation's `brk`);
* `body_exit`: the run's end at an exit of the body;
* `body_callP` (`AArch64Asm.Frame.Proof.DynBodyCall`): a non-PIC `bl` with no stack arguments,
  by `callRuleP_dyn_correct`, its states in the body's invariant (at the `bl`, the callee's valid
  entry, `EntersValidCalleePD.of_bl`; the callee's states, out of the caller's own by `x29`),
  then the continuation from the return in `FrameInvD`.

`DynScopeExample` (`AArch64Asm.Frame.Proof.DynScopeExample`): the function `exs_fn`, frame
`{ dynamic := true, slots := [{ size := 8 }] }`, body `mark 0; dynAlloc 16; release 0; mark 0;
dynAlloc x0; release 0`. `exs_body` discharges the body premise of both contracts;
`exs_correct` (through `function_correct_dyn`): every run returns with `AAPCS64.Ret` and `x0` as
on entry, or stops at a trap of the body; `exs_returns` (when `x0` fits the reservation) and
`exs_traps` (when it is above the body's `sp`: at the second allocation's `brk`, body index 40,
`exs_trapAt`, with `sp = B` and `x0` as on entry) pick the outcome; `exs_correctP` (through
`functionP_correct_dyn`, for a return address out of the prologue and the epilogue's tail):
`FnSegInvD` at every state, with `BodyInvPD` throughout both scopes.

**A recursive function with a live block** (`tests/A64DynRecursionTests.lean`): `rd_fn`, frame
`exsCfg`, body `mark 0; dynAlloc 16; cbz x0, .Lrel; sub x0, x0, #1; bl rd_fn; .Lrel: release 0`,
linked at `0x4000`. `rd_correct` proves `RdContract n` at every depth `n` by induction, through
`functionP_correct_dyn`: from `AAPCS64.Call` with `x0 = n`, a reservation `e ≥ 48 n + 16` and a
return address out of the frame code (the prologue, and the epilogue past its first
instruction), every run returns with `AAPCS64.Ret`, never trapping, with `FnSegInvD` and
`ActInvD` at every state. The body at depth `n + 1` runs `body_mark`, `body_dynAlloc`, the guard,
`body_callP`, `body_release` and `body_exit`; the callee's `CalleeAtD` is the contract at depth
`n` (`rd_calleeAt`), entered at `C = E − 48` with the caller's block live above it. It stays out
of the caller's body-row code by `x29` (`ActInvD`: a state with `x29` above the activation's own
frame pointer, at the body-row code, is its return; the callee's prologue has the caller's
`x29` only at indices 0 and 1, and its epilogue reloads it at the `ldp`, neither body-row code),
and it is not the caller's stop: its `sp` is above its entry's only in the frame code, and it
never traps.

**The protected function** (step 21.7, `AArch64Asm.Frame.Proof.ProtectorDyn`).
`function_correct_dyn_sp` is `function_correct_sp` with this section's exits and traps: the head
(`protHead_run`: the signing, the prologue and the canary store) to `FrameInvS` with the canary
holding the guard `G`, and a body premise that ends at a protected exit in `CanaryExit` (`x29`
at the record, the guard's cells and the canary's value `v`), in `FrameInvD` with any locals,
outgoing area and ghost if `v = G`, in a caller's predicate `Sk` that the check keeps if
`v ≠ G`, or at a trap of the protected body (`DynTrapAtSP`, the dynamic-area parts' `brk`s in
`bodyProgSP`, `DynTrapAtSP.brk_at`) with `Tr t i`. The conclusion has three outcomes: `v = G` and
the return with `AAPCS64.Ret` (the check keeps `FrameInvD`, `FrameInvD.of_regs`, and the
epilogue runs from it, `leave_dyn_spec`); `v ≠ G` and the run at that exit's
`bl __stack_chk_fail`, with `Sk`; or the trap. `Sk` carries what the caller needs at the failure
call when the rest of the frame is lost, such as `sp` within the reservation (`InReserve`, which
the check keeps: `inReserve_check`). The no-wrap premise is the body premise's, as in
`FunctionContractD`. `function_correct_dyn_sp_intact` is its case, for a dynamic frame, of a
body that keeps the canary among the locals (`FrameInvD.canaryExit`), and
`functionWith_correct_dyn_sp` and its `_intact` lift both to the BTI-padded code. As for static
frames, there is no trace-level protected contract.

**The dynamic-stack harness** (`tests/A64DynStackGen.lean`, `lake exe a64-dynstack-gen`, driven
by `tests/aarch64/dynstack/run.sh`, step "AArch64: dynamic-stack harness"; milestone 21, step
21.13) is x86-64's `tests/dynstack/run.sh` on AArch64. It tests what the proofs cannot: the guard
gap (Kraken has no page faults), libgcc's unwinding through the generated CFI, and the C ABI. Its
trusted base is QEMU user mode (or the hardware, natively), the kernel, glibc's loader and
libgcc. For each code model (`nonPic` linked `-no-pie`, `pie` linked `-pie`, `pic` as a shared
library under a PIE, which must call each callback through the PLT: an `R_AARCH64_JUMP_SLOT`
and no `R_AARCH64_GLOB_DAT` for it), the generator's functions, built with `Frame.function` and
the dynamic-area parts and checked by `emit` for that model, are linked with the C driver and
run:

* **VLA loops.** 10,000 iterations of `mark`, `dynAlloc`, a write to the block's ends, a call
  and `release` (register and constant sizes, alignments 16 to 4096): every iteration sees the
  same block and the same `sp` at the call, the same as with one iteration; `sp` after the loop,
  before the epilogue resets it from `x29`, is `sp` before it (a call on each side); and `sp`
  and `x19`–`x28` are restored at the return.
* **`alloca`.** Blocks filled and kept across calls that fill 16 KiB of locals each: at each call,
  after its writes, every block so far holds its pattern and lies outside its locals; at the
  last call before the return, whose count, size and array must be the driver's own, every
  block is checked (pattern, alignment, bounds, disjointness).
* **Unwinding** through unsigned dynamic frames with blocks live: `_Unwind_Backtrace` finds the
  function, its caller (with `x19`–`x28` recovered through the CFI and the CFA equal to the
  function's entry `sp`) and `main`; `backtrace()` shows the function, its caller and then
  `main`. The callback fills the dynamic area with the address of read-only data that has no
  FDE, so an unwinder that reads its return address there stops instead of faulting. A second
  call, after the release, sees `sp` back where it was before the allocations. Unwinding through
  the same functions signed is the hardening harness's claim 6 ("Testing on AArch64").
* **The guard gap.** On an `mmap`'d region of a 64 KiB sentinel, a 64 KiB gap and a usable stack
  sized so that the block's lowest byte lands in the sentinel (the mapping is rounded to a page,
  the usable stack is not): with the gap mapped, the function returns with its block in the
  sentinel; with the gap `PROT_NONE`, the first fault is a `SIGSEGV` with `SEGV_ACCERR` in the
  gap, and the sentinel is unchanged. It runs with the system's pages and again with the
  mappings rounded to 64 KiB pages, a 64 KiB-page kernel's geometry, which QEMU user mode cannot
  give. Its random sizes come from a generator of their own, seeded by the seed alone, so every
  build and mode runs the same cases, which each run logs.

Each claim has a negative control that must fail it in every case, with an exact summary: the
source with every probe deleted reaches the sentinel without a fault (in both page geometries),
on the same cases as the positive run; the loops' releases without their write of `sp` move `sp`
at every call of the loops of more than one iteration and fail the exit check in every run; the
release skipped in the last iteration fails the exit check in every run, one-iteration runs
included, and no other check; `dyn_unwind` with a static frame's CFI (the CFA on `sp`) fails
unwind assertions with its blocks live, and no other check, in every case, without a fault; a
block released before the call lies in the call's locals and reads the call's writes; and the
trampoline sees a function that moves `sp` or changes `x19`.

### Return-address signing

`FrameConfig.pacRet` (step 21.8a; `--pac-ret`, decision 45) signs the return address with key A
and `sp` as the modifier. Every function signs, the empty frame included (Q6 a), and only key A
is emitted, so no B-key CIE augmentation is needed:

* `paciasp` is the function's first instruction, after `.cfi_startproc`, followed by
  `.cfi_negate_ra_state` (`sign c`, `signFrag`); the body starts after it and the prologue
  (`headLen c`);
* every epilogue restores `sp = E` and `x30 = lr`, then returns with `retProg`: `autiasp`,
  `.cfi_negate_ra_state`, `ret` (`PacRet.adjacent`), or `retaa` (`PacRet.combined`, which needs
  the `pauth` feature, and leaves the row signed). Early epilogues stay inside the
  remember/restore bracket, which also restores the row's signing state;
* no `PACM` hint is emitted. The code relies on platform assumption A8 (PSTATE.PACM clear at
  every signing and authentication) and does not establish it: on a FEAT_PAuth_LR platform that
  permits PACM, an exception return can set it from SPSR bit 35 with no hint in the function
  ("Model assumption: PSTATE.PACM is clear (A8)").

The contracts keep the logical return address `ra` apart from the **link-register value**
`lr = FrameConfig.lr cfg t.pauth ra E`: `Pac.lr`, `ra` itself when `pauth = none` (no FEAT_PAuth:
the hints are `nop`s) and `PAuth.sign` with key A and `E` otherwise (the identity for a disabled
key). The PAC algorithm is Kraken's `PACFunction` instance argument, so every contract holds for
every algorithm. Without `pacRet`, `lr = ra`, and every contract is the unsigned one:

* `RecordCell x29 lr E`, and a recordless frame keeps `x30 = lr` through the body: `FrameInv`,
  `BodyInv` and the unwind cells are over `lr`;
* `AfterLeave` splits into `BeforeAuth` (`x30 = lr`, `sp = E`, the entry's PAuth state),
  `AfterAuth` (`x30 = ra`, after `autiasp`) and, for `retaa`, the return to `ra` with `x30 = lr`
  (`Pac.autiasp_step`, `Pac.retaa_step`);
* the entry premise `PacReady`: valid translation parameters, a signable `ra` (`Pac.Signable`:
  bit 55, the top byte (untagged) and the lower range's PAC field clear; **assumption A4**, that
  return addresses are signable), and FEAT_PAuth when `retaa` is used;
* the body keeps the entry's PAuth state (`KeysKept`): it is given at the body's start, the body
  premise returns it at the exit, and the contract returns it at the return. No Kraken
  instruction writes the PAuth state, so only a call can change it. The body premise's call
  clause asks it at each callee's return: `ReturnsFrom cfg`, the return condition of
  `EntersValidCallee` (and of `EntersValidCalleeD`, `EntersValidCalleeP`, `EntersValidCalleePD`),
  includes `KeysKept cfg` against the callee's entry, so with `pacRet` every call in a signed
  unprotected body returns with the keys it was called with (for a protected body, see
  below), and a later callee cannot restore keys an
  earlier one changed. Without `pacRet` the conjunct is vacuous. **Assumption A3** is what
  justifies that return condition for a real callee: no `prctl` (`PR_PAC_RESET_KEYS`,
  `PR_PAC_SET_ENABLED_KEYS`) resets or disables the keys, and the address regime does not
  change, while a signed `lr` is live. A callee that changes the keys and restores them before
  it returns is not excluded by the contracts (they see the state at the return only), and
  needs none: the caller's signed `lr` is authenticated only after the return. With
  `stackProtector` (`function_correct_sp`, `function_correct_sp_intact`, and for dynamic frames
  `function_correct_dyn_sp`, `function_correct_dyn_sp_intact`) the body premise is a
  plain `Eventually` run with no call clause, so there the keys are checked only at body entry
  and, with the canary intact (`v = G`), at the body's exit: a callee that changes the keys and
  a later one that restores them are not ruled out. With the canary overwritten the exit asks
  no keys, as that run stops at the failure call before any authentication. The per-return
  obligation comes with the trace-level protected contract, which is not there yet ("What is
  not there yet");
* **signed nested activations** (step 21.8b, the signed entry boundary): in a signed recursive
  function the recursive activation is at its caller's `sp` at its entry, just after `paciasp`,
  and, once its epilogue has restored `sp`, at the epilogue's return instructions (`autiasp`
  and `ret`, or `retaa`). Each is at a CIE row: the CIE's CFA (`sp + 0`) and saved-register
  rules, with the return address signed after `paciasp` and before `autiasp` or at `retaa`
  (`UnwindRow.raSigned`, toggled by `.cfi_negate_ra_state`). `cieIdx` matches the CFA and
  saved-register rules and ignores the RA bit; `signedIdx` (`signedCode`, by address) is the
  bit. `NestedAt signed s ret st` is a register equality at that row: `x30` is
  `ret` under an unsigned row and `Pac.lr pauth .A ret C` under a signed one (`NestedLr`), with
  `pauth` the state's PAuth state and `C` its `sp`, the CFA, which is the call site's `sp` where
  `StaysOut` asks, and `x19`–`x29` are the call site's. A real unwinder (libgcc, with
  `RA_SIGN_STATE`) authenticates `x30` with key A and the CFA as modifier there; for a signable
  `ret` under valid translation parameters that authentication of `Pac.lr pauth .A ret C` is
  `ret` (`Pac.auth_lr`; from `NestedAt`, `NestedAt.auth_signed`), and it is what the
  activation's `paciasp` left. `FnStates.boundary` proves the rows' classification and
  `NestedAt`, not recovery: an unwinder's recovery of `ret` at a signed row needs FEAT_PAuth
  present, valid translation parameters in that state's PAuth configuration and a signable
  `ret` besides (`Pac.ValidRanges`, `Pac.Signable`), which neither `StaysOut` nor the caller's
  `PacReady` (about its own return address) gives. Without FEAT_PAuth
  `Pac.lr none` is `ret`, and without `pacRet` no row is signed, so the unsigned boundary is
  unchanged (proved: `signedIdx_nil`, for every function `Frame.function` emits, and
  `ownState_unsigned`). `OwnState InFn InCie Signed s ret` exempts a CIE-row state that is
  `NestedAt` under its row's signing state. For a signed frame that is more than before signed
  rows, when a signed CIE row was no CIE row and every state at it was own: `StaysOut` is a
  weaker premise, so signed recursion is admitted, and a weaker conclusion, so the trace
  contracts' invariant (`FunctionContractP`, `FunctionContractPK`, through `BodyInvP`) no longer
  excludes a callee state at the caller's `sp` at a signed CIE row with `x30` the signed
  continuation. At an address whose row is unsigned `OwnState` is the old one
  (`OwnState.iff_of_unsigned`). `boundaryRows` checks the rows at the states where an activation is
  at its entry `sp`; `Frame.function` runs it for every frame with a stack (`N > 0`) and no
  stack protector (its code without one, `fnFrag`), in one
  pass linear in the function's length, and `function_boundaryRows` reads it back from a
  function's emission. `FnStates.boundary`
  (`AArch64Asm.Frame.Proof.Boundary`) proves from the trace decomposition with its frame states that
  every such state of a function `Frame.function` emits with a stack and no stack protector is the
  return or a `NestedAt` boundary at a CIE-row address (with any `FnOptions`: the emission
  premises are `Frame.functionWith`'s, and the BTI entry pad comes before `fnProg`, so for the
  padded code the theorems hold at `before := pre ++ [bti c]`, and
  `AArch64Asm.Frame.Proof.BoundaryBti` lifts them along the pad's step, `PadSegments`, to the run
  from the pad: `FnStates.boundary_pad`, whose states at the entry `sp` add the pad's own,
  `FnStates.staysOut_pad` and `FnStates.within_pad`);
  `FnStates.staysOut` discharges the `StaysOut` part of a recursive call's `EntersValidCalleeP`,
  given a body invariant `Jb` that excludes states at the callee's entry `sp` (the acceptance
  proof's `pr_calleeAt` supplies it), and `FnStates.within` keeps the
  callee's `sp` at or below its entry's and its memory frame at every state
  (`tests/A64CallAlignedTests.lean`: `recSCfg`, `autiasp; ret`, with and without FEAT_PAuth;
  `recRCfg`, `retaa`, only with it, as `PacReady` excludes `retaa` without FEAT_PAuth; and the
  row-sensitive negatives). The acceptance proof is
  `tests/A64PacRecursionTests.lean`: a recursive function with `pacRet = some .adjacent` proved
  at every depth through `functionPK_correct`, for every PAuth state the frame can sign in with
  the continuation signable (`pr_correct`; `pr_correct_none` and `pr_correct_some` for FEAT_PAuth
  absent and present,
  present with key A enabled or not), its callee kept out of the caller's own states by these
  two theorems. The dynamic contracts use
  `StaysOutD`, by `x29`, so they need no further theorem: `tests/A64DynPacRecursionTests.lean`
  proves `tests/A64DynRecursionTests.lean`'s function, its block live across the call, signed
  at every depth (`sd_correct`), with either return form when FEAT_PAuth is present
  (`sd_correct_some`) and the adjacent form when it is absent (`sd_correct_none`),
  a signed callee at its caller's `sp` being in its frame code, not body-row code. The
  protected contracts use no `OwnState`;
* `Q` must be disjoint from `exitClobbers`, which adds `x30` (written by `autiasp`) to
  `leaveClobbers`.

The same holds for the other contracts: `FunctionContractP` and `FunctionContractPK` (trace
level), `FunctionContractD` and `FunctionContractPD` (dynamic frames) and `function_correct_sp`
(the protector) have the same `lr`, `PacReady`, `KeysKept` and `exitClobbers`. In the trace
contracts, the prologue is the signing and the prologue proper (`headLen`), and an epilogue runs
up to its final return instruction (`epiRet`: the `ret` after `autiasp`, or `retaa`).
`ReturnsOnce`, `ProState` and `EpiState` are over these. A prologue state's description
(`ProStateAt`) is the entry before the signing, or `ProAt` from the signed entry. An epilogue
state's (`EpiStateAt`) is `EpiAt` with `lr`, the state after `autiasp` with `x30 = ra`, or the
return. `exitRetAt_of` (`AArch64Asm.Frame.Proof.FunctionP`) runs an epilogue and its return from
the epilogue's guarantee; `exitRetAt` (static) and `exitRetAtD` (dynamic) are its instances.

The signed epilogue's outcomes from a tampered return address are `pacEpilogue_integrity`'s, with
`pacEpilogue_failed` and `pacEpilogue_failed_outside` for a failed authentication
(`AArch64Asm.Frame.Proof.PacIntegrity`, step 21.8b).

### The PAC check

`Pac.pacIssues t p` (`AArch64Asm.Program.Pac`, step 21.10a) checks, conservatively and over the
program's items (not runs: "What a certificate says about hardware"), the PAC bit's condition:
every callable entry the check finds (`entryLabels`) in every executable section signs its
return address (a path that first ends at
a trap, `brk` or `udf`, or at a `bl __stack_chk_fail` to that plain label when no item of the
program defines that label, need not; every other `bl` to a plain label, and every `blr`, is an ordinary
call, even to a handler that does not return, and a `bl` to anything but a plain label is
refused where reachable) and every exit the check models (returns and tail transfers, not
unwinding or other nonlocal exits) uses it only after authenticating it with the
signing key and the signing `sp` (PLAN.md, "ELF hygiene"). The guarantee is one way,
**`pacIssues_sound : pacIssues t p = [] → PacSpec t p`**; the check may refuse valid code (it
follows one copy of the authenticated value, for example). The PAC bit is set from it under
`Target.pacRet` (`--pac-ret`, step 21.12; "The property note's bits").

It is a syntactic trace, like x86-64's `shstkIssues`, of the incoming return address over each
code section entry's directives, which computes a **certificate**: an abstract state before
every directive and at every label (`St`: `E - sp` and `E - x29` when known, `E` the entry `sp`;
what `x30` holds of the incoming `ra`, as it came, signed with key A or B, authenticated, or
other; the save cell, with its key; `x16` when a known constant; a register other than `x30`
holding the authenticated value; the phase, before the signing, signed, or after an
authentication, which only the signing and authenticating instructions change, so no obligation
lapses when `x30` is overwritten). The save cell is a provenance, not a content: it is the cell
into which the function last stored a signed value, where a signed value is the signing's result
or one reloaded from a save cell. A store the trace cannot place leaves it, and the exit then
authenticates whatever the cell holds; storing a reloaded signed value into a second placed cell
makes that cell the save cell, on purpose. `PacSpec t p` is
the declarative rule system the certificate satisfies (`DirRule`, `KindRule`, `EntryRules`). The
rules:

* **no writable code**: no executable section is writable (`PacSpec.noWx`);
* **coverage**: a callable entry (`entryLabels`: a global, weak or function symbol's label, a
  `bl` target, a label any instruction but a direct branch refers to, a data word's label except
  at a verified slot of a declared bounds-checked table (`slotSet`: the BTI check's
  `Bti.IsTableSlot`), a
  declared branch target) starts at `St.entry`, and every successor of a reachable point is
  covered by its state (`le`); nothing reaches a section entry's first directive except through a
  label, and nothing falls off its end;
* **operand forms** (`PacSpec.refs`): no instruction but a direct branch forms a `.`-relative
  address or a code label plus an addend, no `adr`/`adrp` takes a literal displacement, and no
  data word a code label plus an addend, table slots aside; the labels operands name are
  collected as callable entries. `refs` checks these forms and collects these names; that every
  indirect target the trace does not resolve is an entry is P1;
* **`adrp` pairs**: an `adrp` must be completed by the next instruction in the same register
  (`add :lo12:`, or a load from `:lo12:` or `:got_lo12:` of the same label), so the page base it
  leaves, which is no label's address, is never read;
* **signing first**: in the phase before the signing only straight-line code (no label, call,
  branch or loop), so a function that only loops is refused; a trap or `bl __stack_chk_fail` may
  still end the path, unsigned;
* **the key**: `paciasp` or `pacibsp` needs `x30` as it came and `sp = E`, and the state records
  its key; `autiasp`/`autibsp` and `retaa`/`retab` need the value signed with their own key and
  `sp = E`, so mixed keys are refused. (`Frame.function` signs with key A only; a hand-written
  key-B function also needs its CIE's B-key augmentation for unwinding, which the check does not
  examine);
* **the transfer** (`next`): what an instruction writes is `Frame.Writes.ofInstr`'s; `sp` and
  `x29` are followed through constant `add`/`sub` (of an immediate, or of `x16, uxtx` with `x16`
  known), writebacks and `add x29, sp, #k`/`add sp, x29, #k`; a store at an address the trace
  places (`[sp, #k]`, `[x29, #k]` with the register known) of the signed `x30` makes its cell the
  save cell, any other placed store over it forgets it, and a reload from it carries the signed
  value's provenance (the bytes may differ after a store the trace cannot place);
  `mov xN, x30` (`orr xN, xzr, x30` or `add xN, x30, #0`) of the authenticated value makes `xN`
  hold it until `xN` is written or a call, and `mov x30, xN` moves it back; a call clobbers `x30`
  and `x16` and keeps `sp`, `x29` and the save cell;
* **the probe loop** (`l: sub sp, sp, #1, lsl #12; ldr xzr, [sp]; sub x16, x16, #1; cbnz x16, l`,
  `Frame.loopProg`'s and the dynamic descent's) is summarized: its `cbnz` leaves with `x16 = 0` and
  `sp` `q` pages lower when `x16 = q ≥ 1` was known at `l`, unknown otherwise. The states inside
  the loop describe its first iteration; the loop's instructions carry no obligation that a later
  iteration's `sp` or `x16` could break;
* **exits, by successors, not opcode** (`kind`, `dest`): `ret`, whatever register it names,
  through the authenticated value (`x30` holding it, or the register a move put it in);
  `retaa`/`retab`; a tail call with the authenticated value in `x30`: a `b` or taken conditional
  branch to a callable entry or an undefined name, a fallthrough into a callable entry, or a `br`
  to an address formed just before it (`adr`; `adrp` and `add :lo12:`; a GOT load). A `br` ending
  a declared bounds-checked table's whole dispatch (`JumpTableDecl.dispatch`) goes to the table's
  cases; `bl` to a plain label and `blr` are calls, followed. Any other transfer (a `br` the trace
  cannot resolve, a `bl` to no plain label, a branch or resolved `br` to a label of no executable
  section or to a name the symbol table declares undefined weak or common, a branch to another
  section entry's label that is no callable entry, or to no label) is refused where reachable;
* **after the authentication, an allowlist**: from an authentication to the exit, whatever `x30`
  then holds, only register moves, the exit, and the target setup of a recognized tail call (the
  `adr`, `adrp`/`add` or GOT `adrp`/`ldr` resolved for the `br` that follows); no label, call,
  conditional branch, branch inside the function, or alignment (its padding runs as no-ops);
* **terminal**: `brk`, `udf`, and `bl __stack_chk_fail` when no item defines that label (A7);
* **no data in code** (`execData`: bytes, data words, nonzero fill), the PACM hint's word or bytes
  with their own reason (A8, F2); **labels defined once** (the probe loop's back edge relies on
  it).

**What a certificate says about hardware.** `PacSpec` is about the program's items; it is not
proved against Kraken runs. Read against hardware, as an instruction sequence under the premises
below: on every path from a callable entry that does not first end at a trap or at
`bl __stack_chk_fail` (A7), `paciasp` or `pacibsp` runs on `x30` at the entry `sp` before any
branch, and every exit returns through, or tail-calls with, the result of an `autiasp`/`autibsp`
or `retaa`/`retab` with the signing key at the entry `sp`, applied to the signed value itself or
to what the function reloaded from its save cell. "Every exit" means the returns and tail
transfers the check models: unwinding out of a call (past its continuation and the function's
epilogue) and other nonlocal exits are not covered. That these instructions actually sign and
authenticate also needs FEAT_PAuth and the selected key's effective enable for the execution
regime (SCTLR_EL1.EnIA or EnIB at EL1 or a non-VHE EL0, SCTLR_EL2's at EL0 under a VHE host):
without FEAT_PAuth the separate forms are `nop`s and `retaa`/`retab` is UNDEFINED, and with the key
disabled they sign and authenticate nothing; A3 keeps the configuration but does not say the key
was enabled. The claim needs no premise about stores the trace cannot place, as long as they do
not change the code that runs (P0): such a store may change the save cell, and the
authentication is then applied to whatever it holds, which is what the PAC bit promises. What
authenticating a changed value does is A6's: Kraken faults at the authenticating instruction
(FEAT_FPAC, FEAT_FPACCOMBINE); other hardware returns a non-canonical value, which faults at the
branch through it (after a tail call, possibly once the callee has run); and a value validly signed
with the same key and modifier elsewhere (a replay) authenticates. The save cell's overlap test
compares integer addresses derived from `E`; an alias it misses (data top-byte-ignore) is such a
store too. The premises:

* **P0, code image**: the instructions that run are the checked items, as linked and loaded, at
  every fetch. The check refuses writable executable sections, but cannot see another link
  input, the loader or a later `mprotect` changing the code;
* **P1, entry**: control enters the program's code only at callable entries, at the
  instruction after a call (its return), and at a recognized dispatch's cases from that
  dispatch's `br`; a callee returns with `sp` and `x29` as they were (AAPCS64). This is a
  premise for every indirect target the trace does not resolve (a `blr`'s, a function
  pointer's, any address formed by register arithmetic or loaded from memory): `refs` only
  checks operand forms and collects the labels they name;
* **P3, checked dispatches**: `check`'s table check establishes the program's items
  (`CheckedProgram.tables_ok`); its remaining premises are this check's too: P0, control enters
  a dispatch only at its first instruction (no other link input
  branches into it past that, as BTI's BT4), and the table's loaded image is the assembled one,
  read-only at run time;
* **P4**: `sp` moves by the amounts the trace computes (the stack does not wrap);
* **P5, linked tail destinations**: the destination a recognized tail call actually reaches
  after linking and loading is a present, callable function that expects its return address in
  `x30`. That covers a name the program does not define, and also a replacement binding of a
  defined weak or preemptible symbol. The check refuses targets it can see are no function: a
  label of no executable section, or a name the symbol table declares undefined weak or common.
  It cannot see a binding made at link or load time. For a GOT tail call, the `adrp`/`ldr` pair
  must also be relocated to that symbol's slot (no silently wrapped `ADR_GOT_PAGE`: see
  "`ADR_GOT_PAGE`'s range is an unchecked hypothesis" above), and the slot must hold the
  binding's address when the `ldr` reads it (`LinkModel.GotFilled`, as `Frame`'s call proofs
  assume);
* **A7** (`__stack_chk_fail` does not return), and traps (`brk`, `udf`) do not resume;
* **A8**: PSTATE.PACM is clear at every signing and authentication: the code never sets it (the
  check refuses the hint, its only setter in the instruction stream), and the platform does not
  inject it on exception return (SPSR bit 35; Linux does not). The PAuth environment (A3, A6)
  and the hardware premises of step 21.8b (no EL2/EL3 trap of the PAuth instructions,
  BTI-compatible entry to the authenticating instruction, FEAT_GCS off or its return check met)
  are as there.

`tests/A64PacCheckTests.lean` runs it on `Frame.functionWith`'s output with `pacRet` in every
frame shape (no record, one push, two steps, realigned, probed, adjusted through `x16`), with
early returns, the stack protector, dynamic areas and a bounds-checked dispatch with its table
(which `check` accepts too), each with both return forms, with `bti` too (`paciasp` is then the
entry pad, and the cases start with `bti j`), and on hand-written forms (`bti c` before the
signing, tail calls, `ret xN` through a copy, key B); and on one example of each refusal, with
its reason. Step 21.10b proves that the check passes programs of code `Frame.functionWith` emits
with `pacRet`, under any options, that meet `Pac.Gen.PacProgram` (`Pac.Gen.pacIssues_functionWith`,
`AArch64Asm.Frame.Proof.PacSection`):
* each code section is a run of chunks (`Pac.Gen.PacChunk`): generated functions, and single
  labels `l` with `Ctx.entry l = false` anywhere among them (before, between or after the
  functions; a size label, the `.Lend` of `.size f, .Lend - f`, is one);
* each function's body meets the body predicate `Pac.Gen.PacBody`, which `Frame.function` does
  not enforce:
  * at every state of the body's typing before it (`Pac.Gen.Reach`, the states the check's
    solver may compute there), each instruction of a code or dispatch part meets
    `Pac.Gen.PacBodyAt`: no signing or authentication (`paciasp`/`pacibsp`,
    `autiasp`/`autibsp`, `retaa`/`retab`); no write of `x29` (reading it is free, but a
    frameless body may not use it as scratch); `x30` written only by a call (`bl`, `blr`); and
    every store the check places (from `sp` or `x29` at a depth it knows) misses the record's
    `x30` cell and does not store `x30` while it is still signed (`Pac.Gen.StoreOkAt`);
  * every `adrp` is completed by the next directive (`Pac.adrpPaired` in the function's
    directives), and every instruction has the check's operand forms (`Pac.itemRefsOk`);
  * a `br` of a dispatch part that the typing reaches ends a declared bounds-checked table's
    dispatch (`Pac.dispatchCases` nonempty), and every case it recognizes is among the part's
    declared targets;
  * no label the parts define is a callable entry (`Ctx.entry`, from `Pac.entryLabels`: a
    symbol defined at it that is global, weak or a function, not a local non-function one; an
    operand of an instruction other than a direct jump, in any section; a data word, outside a
    verified table slot; a target's branch target) or names a symbol without a callable binding
    (`Ctx.uncallable`: declared undefined weak, or common);
* each function's emitted frame labels are no callable entry: its probe loop's label if it has
  a probe loop, and its canary checks' labels if it has a stack protector, which also name no
  symbol without a callable binding;
* no code section is writable, and labels are defined once;
* the other sections' items, except at verified table slots (`Ctx.slot`), have the operand
  forms.

The proof types each section entry by segments (the head's from the frame's exact states, the
body's by its least typing from the prologue's end) and feeds the typing to the fixpoint's facts
(`Pac.entryIssues_nil`); the check itself is unchanged. `tests/A64PacCheckTests.lean`
instantiates the theorem on a function with a probe loop, the stack protector, an early return
and its size label.

### BTI

Step 21.9 (decision 45, Q1 a) models BTI in this repository: Kraken runs `bti` as a `nop` and
has no `PSTATE.BTYPE` and no guarded pages (`KRAKEN.md`, gap L4), so no Kraken run says whether
an indirect branch faults. `AArch64Asm.Bti` states the architecture's rule. An indirect branch
sets `BTYPE`: `blr` `10`; `br x16`/`br x17` `01`; any other `br` `11` from a guarded page and
`01` from an unguarded one; returns `00`. On a guarded page an instruction executed with a
nonzero `BTYPE` must be compatible with it (`Bti.hwCompat`, with `SCTLR_ELx.BT` as a
parameter):

| instruction | `01` | `10` | `11` |
|---|---|---|---|
| `bti c` | yes | yes | no |
| `bti j` | yes | no | yes |
| `bti jc` | yes | yes | yes |
| bare `bti` | no | no | no |
| `paciasp`, `pacibsp` | yes | yes | only if `BT` is 0 |
| `brk`, `hlt` | yes | yes | yes |

Linux sets `SCTLR_EL1.BT0`, and QEMU's user mode does too (the 21.0 probes measured `br x0` to
`paciasp` faulting), so `paciasp` is a pad for `01` and `10` only. The proofs use `Bti.compat`:
`hwCompat` with `BT = 1`, without `brk`. It is sufficient for either value of the bit
(`compat_hw`), and exact for Linux's but for `brk` (`compat_iff_hw`). `Bti.btypeOf` gives a
branch's `BTYPE` in the worst case, a guarded source. An unguarded caller sets `01`, which every
pad that accepts `11` also accepts (`compat_b01_of_b11`). An **entry pad** (`isEntryPad`:
`bti c`, `bti jc`, `paciasp`, `pacibsp`) is compatible with `01` and `10`. A **jump pad**
(`isJumpPad`: `bti j`, `bti jc`) is compatible with every `br`'s `BTYPE` (`isJumpPad_compat`),
and is the landing-pad check's `bti j` test (`isBtiJ_eq_isJumpPad`).

**The entry pad.** `Frame.functionWith cfg name parts opts` (`AArch64Asm.Frame.Function`) emits
a function with options (`Frame.FnOptions`), and `Frame.function` is `functionWith` with the
default ones, as on x86-64. With `bti`, the function's first instruction is an entry pad
(`functionWith_entry_compat`): with `pacRet` the signing `paciasp` already is one, and nothing is
added (`functionWith_signed`: the items are `Frame.function`'s); without it `bti c` follows
`.cfi_startproc` (`functionWith_bti`: `Frame.function`'s items with `bti c` inserted there).

**The frame contracts hold for the padded code** (`AArch64Asm.Frame.Proof.BtiFunction`). From an
aligned state `bti c` is one step to the next instruction in the same state (`btiC_run`): Kraken
runs it as `next s`, and on hardware a compatible `bti c` is a `nop` too. So each contract lifts
through it, stated for the unit `pre ++ [bti c] ++ fl ++ after` with the run from the pad and
every other quantity the unpadded contract's at `before := pre ++ [bti c]`:
`FunctionContractB` (`functionWith_correct`), `FunctionContractDB` (`functionWith_correct_dyn`),
`functionWith_correct_sp` and `functionWith_correct_sp_intact`. The trace-level contracts lift
too, given that the pad is not the return address: `FunctionContractPB`
(`functionWith_correctP`), `FunctionContractPKB` (`functionWith_correctPK`) and
`FunctionContractPDB` (`functionWith_correctP_dyn`). Their invariant has the pad's state besides
the phases, and all three decompose the trace as the pad's step (`PadSegments`) followed by a
run from the instruction after it. For P and PK that run is the unpadded `FnSegments`; PD, like
the unpadded `FunctionContractPD`, has no `FnSegments` decomposition. With `pacRet` the unpadded
contracts apply as stated.

**The check.** `Bti.btiIssues t p` decides `Bti.BtiSpec t p` (`btiIssues_eq_nil_iff`, so
`btiIssues_sound`). In every code section entry:

1. every label that **escapes** lands on an entry pad, with addend 0. A label escapes when it is a
   symbol that is global, weak or `@function`, or when anything references it other than a direct
   branch or call (`b`, `bl`, `b.cond`, `cbz`, `cbnz`, `tbz`, `tbnz`) or a verified table slot
   (`Bti.IsTableSlot`: slot `k` of a declared bounds-checked table as `check`'s table check
   verifies it, the word `.4byte c+4k-.` at base `+ 4k`, `c` the `k`-th case). The exemption is
   positional: a word of the same spelling anywhere else escapes. `adr`, `adrp`, `add :lo12:`,
   the GOT forms, literals and data words all make it escape (`Bti.EscRef`), and so does being a
   declared indirect branch target (`Target.branchTargets`). A reference with a nonzero addend
   into code is refused, and so is any other compound form, except a data word `a - b`: it names
   both labels with addend 0, so it passes when both are padded entries;
2. every case of a declared bounds-checked table (`Jump.checkedDecl`) is defined in code, and
   every definition lands on a jump pad;
3. every `br` ends an **exact checked dispatch**: the items up to it end with a declared
   bounds-checked table's whole dispatch (`JumpTableDecl.dispatch`), item for item. Otherwise it
   must go through `x16`/`x17` and be no jump-table dispatch's `br` as `check` recognizes one
   (`Bti.IsSiteBr`, `Interface.dispatchSites`, so a comment inside changes nothing): a table
   dispatch through `x16` needs its bounds check too. An unchecked `Jump.decl` dispatch gets no
   exemption, and nor does a computed `br` through another register;
4. code holds no data: no raw bytes, data word or nonzero zero fill.

A label *lands* on the first item after it that occupies bytes (`Bti.landsOn`), within its
section entry. A label at the entry's end, or one followed by an alignment, is refused. Given the
program's layout, the check is linear in the program but for the dispatch windows (each `br` is
compared with each declared dispatch): each entry's landings are computed in one pass
(`Bti.landings`), so labels that share a pad do not each scan to it, and the verified slots are
read once (`Bti.tableSlotList`, `mem_tableSlotList`) and looked up by position. The layout is
not counted. With a bounds-checked table declared, or a `br x16`/`br x17` in the program (whose
dispatch sites need it, `Bti.siteBrList`), the check computes the final layout once and shares
it between the two scans (`Bti.scanLists`). Its relaxation fixpoint may lay the program out
again in each round.

**Generated programs pass** (`btiIssues_functionWith`, in `AArch64Asm.Frame.Proof.Bti`). Take
a program whose code section entries are sequences of `functionWith … { bti := true }` functions
whose bodies meet `Frame.PartsOk`:

* the function's name is no case;
* a code part's case labels are followed by `bti j` (`Jump.caseEntry .on`);
* each `dispatch` part is a declared bounds-checked dispatch, exactly (`Jump.tableCheckedPart`,
  `Jump.tableCheckedPart_ok`);
* no dynamic-area label is a case.

Such a program passes the check when every escaping code label is a function's entry with
addend 0, every declared case is defined in code, and no case has a frame code's reserved prefix.
The last two are `check`'s: for a program `check` accepts, `btiIssues_checked` drops them
(`Interface.branchTargetErrors`, `Bti.cases_of_branchTargetErrors`). The proof reads the items as
blocks. The frame's own code (the signing, the prologue, the canary code, the epilogues and the
dynamic-area sequences) has no `br`, no data and only its reserved labels, by the generators'
definitions, and a code part has none by `FnPart.directiveProblem`.

**The user's condition** is the first, `hesc`: every code address the program lets escape is a
function's entry, taken with addend 0. It is about the program, not the emitter: taking the
address of a label inside a body (`adr x0, .Lcase`), or of an entry plus an offset, breaks it.
It is a sufficient premise of `btiIssues_checked`, not a condition the check diagnoses in full.
The BTI check asks less (clause 1): an escaping label must land on an entry pad with addend 0,
not start a generated function. So some breaks of `hesc` pass the check, such as taking the
address of an internal label that is followed by `bti c`, and those it refuses are reported as
"the escaping code label … does not land on bti c, bti jc, paciasp or pacibsp", or "the code
label … is referenced with a nonzero addend". A program that meets `hesc`, built from
`functionWith … { bti := true }` functions with `Frame.PartsOk` bodies and accepted by `check`,
passes the BTI check.

**The dispatch lands on its pad** (`Jump.dispatch_lands_compatible`, `AArch64Asm.Jump.Bti`).
Take an in-bounds index and `checked_runs`' premises. The bounds-checked dispatch then runs to
the instruction after the case label. When that instruction is `bti j`, it is compatible with
the `BTYPE` of the dispatch's `br`. `dispatch_lands_compatible_entries` gets the `bti j` from
`Frame.CaseEntries`, which a function's code meets (`fnProg_caseEntries`,
`fnProgSP_caseEntries`), for a table registered in the target.

**What it gives, and the assumptions.** When the object's BTI bit is set (`--bti`, step 21.12; "The property note's bits"), these
indirect branches into its code are compatible:

* a return, or a direct branch;
* a `blr`, or a `br x16`/`br x17`, to an escaping address (clause 1);
* the object's own exact checked dispatches, which reach a case or the default (clause 2,
  `Jump.checked_runs`, with the table facts `check` establishes). `check` requires the table in
  a read-only section, since `Jump.CheckedPre` reads the entries it verified at the dispatch.
  As in `CheckedProgram.tables_ok`, what `check` establishes is the program's items: the
  dispatch's layout, the slots, the read-only section, and no direct branch or `adr` of this
  program past the dispatch's first instruction. `checked_runs`' other premises stay the
  caller's: that the linked code is those items, resolution, and the runtime image (the table
  mapped read-only as loaded).

These are about the linked image of the checked items: that the code a `blr` or `br` reaches at
run time (the binding the link and the loader select) is a checked label's definition, with the
pad the check found after it, is a premise (the linked-entry premise; PLAN.md, *ELF hygiene*,
the BTI bit), and for a checked dispatch so are `Jump.dispatch_lands_compatible`'s.

Four assumptions carry the rest. They are premises, and nothing here discharges them.

* **BT1**: every other indirect transfer, this object's or another's, targets an escaping
  address, and other code reaches it only by `blr` or `br x16`/`br x17` (GCC's convention). A
  computed address such as `add x16, x0, #4; br x16` breaks BT1, not the spec.
* **BT2**: `ld`'s own stubs. The PLT header has a pad, and a far branch to a padless target in
  the same link unit goes through a `bti c` veneer. A target outside it, or an `SHN_ABS` symbol
  (the ABI's exception), is not covered: a BTI-marked link is no evidence that its veneer is
  padded. Per-symbol PLT entries are reached only by direct branches, except
  canonical PLT entries (*Canonical PLT entries*, `assumeCanonicalPlt`): there the entry's
  address is the function's, which other code calls indirectly, so each such entry needs a
  compatible pad. `ld` gives one in its BTI PLT (`-z force-bti`, or every input marked BTI).
  The BTI link oracle (step 21.16, `tests/aarch64/bti-link.sh`) observes these facts of `ld`
  2.42, 2.45.1 and 2.46 on the CLI's output: the far `bl`'s veneer to a `bti c; b` stub (run with
  BTI enforced on the local QEMU gate only), the header's `bti c`, the canonical entries' pad,
  and the destination's own. Per-symbol entries in PIEs are padded in 2.45.1 and 2.46, not in 2.42,
  and never in `-shared` links, so BT2 relies on no per-symbol pad but the canonical one
  ("Testing on AArch64").
* **BT3**, return-address integrity: every return goes to the instruction after a call (`bl`,
  `blr`). This is a premise for signed functions too. Step 21.8b covers only the failed case: a
  return whose authentication fails, under `Pac.ValidRanges`, either faults at once or reaches
  no directive's address of a unit whose code is canonical (`pacEpilogue_failed_outside`, under
  its platform conditions), so it enters no dispatch instruction. When
  authentication succeeds the theorem says nothing about the destination (a genuine signature
  replayed from another call at the same `sp` passes), so BT3 stays an explicit assumption for
  signed returns. `Jump.checked_runs` covers a dispatch entered at its first instruction only,
  and a checked dispatch holds no call (`Bti.dispatch_noCall`), so under BT3 no return enters it past
  that instruction. A return to a forged address inside a dispatch breaks BT3.
* **BT4**, no interior entry from the rest of the link: no other link input branches into a
  checked dispatch past its first instruction. `check` refuses this program's own direct
  branches and `adr`s there, and BT1 and BT3 cover indirect transfers and returns, but a direct
  branch from another object is not this program's to check.

Nothing here is a statement about Kraken runs (gap L4). Runs that enforce BTI are the hardening
harness's claim 3 (step 21.14) and the BTI link oracle's far `bl` (step 21.16), both on the
local QEMU gate only ("Testing on AArch64").

### Tests and the frames harness

**Unit tests.** `tests/A64FrameTests.lean` has the numbers and the text of each shape,
`Frame.function`'s output for every shape passing `check` under `nonPic`, `pie` and `pic`, the
refusals of `FnPart.ok`, and, for about a thousand configurations, the CFI rows
(`tests/CfiRows.lean`, the row interpreter shared with x86-64's block-invariants test) at every
instruction against a symbolic execution of the frame code; `tests/aarch64/printed.sh`
assembles the shapes' functions. `tests/A64BlockInvariantsTests.lean` runs `Frame.enter`,
`Frame.epilogue` (with `last` true and false), `Geometry.gpSaveProg` and `Frame.vaStart` in
Kraken's AArch64 semantics, from a fixed configuration of each shape and random ones (300 in
`lake test`, 3000 nightly through `LXA_BLOCK_STATES`), half of them with pointer
authentication enabled, and checks the clobbers, that every store is inside the region the
contracts allow, `FrameInv`'s registers and cells after the prologue, the `va_list` fields of
`StartContract`, `sp % 16 = 0` in every state, that the epilogue restores `x19`–`x30` after a
body that changed them, the live `x29` and `x30` in recordless frames, and that
`CfiRows.interp` recovers `E` and `x19`–`x30` at every instruction boundary. Its fifteen broken
fragments must each be reported.

**The frames harness** (`tests/aarch64/frames/run.sh [COUNT] [SEED...]`, CI step "AArch64:
frames harness", four seeds of 150 on the arm job and ten seeds of 2000 nightly under QEMU).
`lake exe a64-frames-gen SEED COUNT OUTDIR` (`tests/A64FramesGen.lean`) writes random
`Frame.function`s of every shape (slots up to 4096-aligned, outgoing areas, callee-saved sets
with duplicates, leaves, frame pointers, early epilogues, the general-purpose save area at NGRN
0–8) and directed ones (the fixed `onePush` and `noRecord` cases, an early return from every
shape, frames past 1 MiB and past 2^24 bytes), each checked by `AArch64Asm.emit`. Each body
checks that the prologue left `x0`–`x8` alone and the general-purpose save area where
`Geometry` puts it, clobbers what `FnPart.mayWrite` allows, writes every slot of nonzero size
(every byte up to 256 bytes, the first and last 8 bytes of a larger one) and checks its
alignment, traps and checks the slots again, and in a non-leaf calls
`frames_helper0`…`frames_helper4` (0 to 4 stack arguments) through `CodeModel.call`, directly
or through the GOT, then checks the slots other than the outgoing ones, traps with the other
instruction and checks them again. A normal run of a leaf traps once (`brk` or `udf`), of a
non-leaf once with each; an early return leaves before the first trap. The C driver (`driver.c`, through `frames_call` in `trampoline.S`) checks
that `x19`–`x29` and `sp` are preserved and `x30` at return is the call's return address, the
helpers' stack arguments and their entry `sp`'s alignment, the order of the traps, each inside
its function with `sp % 16 = 0` in the `ucontext`, the early returns, and that
`_Unwind_Backtrace` from the helpers and the traps recovers `x19`–`x29`. Large frames run on an
`mmap`'d, pre-touched stack of their own, entered by `makecontext`, with the signal handlers on
a `sigaltstack`.

`tests/aarch64/frames/check_cfi.py` then checks every unwind row of every generated function
against its instructions. It reads `objdump -drz` of the object, normalises `objdump`'s aliases
(an unknown mnemonic is an error), and runs an abstract interpreter that tracks `sp`, `x29` and
the address registers as `E` plus an interval with a known residue (the realigned `B` too), the
entry values of `x19`–`x30` and the stack words at known CFA offsets, following the target and, for a conditional
branch that can fall through, the next instruction (`b`, `b.al` and `b.nv` only branch, so the
next instruction has an abstract state only if another path reaches it). At every instruction of the FDE it compares the rows of
`readelf --debug-dump=frames` and `frames-interp` with each other (allowing for the two
`readelf` quirks: a duplicate row at each `remember_state` and no table for an FDE without CFA
instructions), and refuses any explicit `DW_CFA_undefined`. At every reachable instruction it
also compares the row's CFA and the rules of `x19`–`x30` with the abstract state, checks that
the return address is in `x30` or the record's `x30` word, and checks `sp ≡ 0 (mod 16)`. At every
`ret`, `sp` must be `E` and `x19`–`x29` their entry values. `--callee` declares a callee's
stack arguments and the ranges of the frame it may write, each bound to the register or
stack-argument word that points to it, realigned frames included, and `--self-test` runs its
fault cases (a wrong offset, a missing `.cfi_restore`, a wrong CFA register, an added `.cfi_undefined`, an
overwritten return address, a clobbered `x30` in a recordless leaf, a wrong row on one side of
an early return, and more), which pass with binutils 2.41, 2.42, 2.45.1 and 2.46.

**Milestone 21's frames** (step 21.15). Each random frame is also, independently, BTI-padded
(half, `FnOptions.bti`: `bti c`, or the signing `paciasp`), signed (half, `autiasp; ret` or
`retaa`), dynamic (a quarter of those without over-aligned slots: one block of 0 to 70000 bytes
aligned to 16 to 4096, by `Frame.mark`, `Frame.dynAlloc` and `Frame.release`, or by
`Frame.alloca`) and protected (a third, with glibc's guard and `__stack_chk_fail` imported; a
protected dynamic frame has its canary at `x29 − 8`). The directed cases add one of each kind and
an unsigned BTI-padded frame. A dynamic body checks the block's placement, `sp` against the block
at each trap, at the helper's entry and at the early epilogue's entry, and every fixed slot from
`x29`; a block of at least a page has its first probe observed (its page made inaccessible, the
probe must fault once). A protected case also runs with its canary smashed by the trap handler
(in a dynamic frame with the block live), and the exercised epilogue must call
`__stack_chk_fail`, which the driver defines. The driver checks `sp` at that call: with a block live
(the early return, or the last return of an `alloca` frame) it must be the block less the outgoing
area (`dynout`), and otherwise (a released block, or a static frame) the body's `sp`. `check_cfi.py`
checks the RA state (DWARF column 34) in every row and, with `--forms`, each function's forms
against what it was asked for: the
pads, the signing, the protector's checks, the canary at `x29 − 8`, the allocations, the helper
call's form and the number of returns. The controls (`tests/aarch64/frames/controls.py`, on the
first seed) each take a feature out, and must be caught in every function that has it, by its own
diagnostic, and in no other:

* without `.cfi_negate_ra_state`, libgcc's unwinder fails first at the first signed case whose
  signed return address differs from the unsigned one, and `check_cfi.py` reports every signed
  function's rows. This needs a CPU with PAuth, where the two differ;
* without the allocations' code, every dynamic case fails its block checks;
* without the failure calls, exactly the protected cases' smash runs fail;
* with the protected dynamic frames' canary moved to `x29 − 16`, every run of those cases fails
  at the protector trap, and `--forms` reports the slot at every return;
* with the protected dynamic frames' block released before each failure call (`relfail`: `sub
  sp, x29, #A_b` after the check's load), exactly the smash runs whose path has the block live at
  the failure call fail, by the handler's `sp` check alone, and `check_cfi.py` reports nothing;
* without the `bti c` pads, or without the adjacent signing pairs, `--forms` reports each such
  function. These are not run: the frames harness does not enforce BTI, which is the hardening
  harness's claim 3 ("Testing on AArch64").

The harness trusts QEMU user mode or the hardware, glibc, libgcc's unwinder, and `readelf` and
`objdump` as `check_cfi.py` reads them.

QEMU user mode never faults on a misaligned `sp`, so every alignment check above is explicit.
Natively, the driver also treats a SIGBUS as a failure, and `run.sh` first checks that a load
through a misaligned `sp` does fault; under QEMU that self-test is skipped, and `run.sh` says
so, so the hosted arm job is the one that runs it ([`AARCH64-TOOLCHAIN.md`](AARCH64-TOOLCHAIN.md),
"The steps").

## Calls and varargs on AArch64

AAPCS64's calling convention for integer, pointer and non-HFA composite arguments and results,
and `va_start` for unnamed arguments of those types. The types and the layout are the core's
(`VerifiedAsm.Call.Types`, with `LayoutRules.aapcs64`); the full rules, the GCC-compatibility
table, the proved properties and the probe tables are in [`CALLS.md`](CALLS.md), "AAPCS64
layout", "AAPCS64 calls" and "AAPCS64 variadic functions". Floating-point arguments and results,
HFAs, the FP/SIMD save area and a nonzero `__vr_offs` are milestone 18's.

| Module | Contents |
|---|---|
| `AArch64Asm.Call.Classify` | `classify`, `marshal`, `isHomogeneous`, `CallLayout`, `A64GccRule`, `valueBits`; imports only `VerifiedAsm.Call.Types`, so the compiler core can import it |
| `AArch64Asm.Call.Properties` | the classifier's proved properties |
| `AArch64Asm.Call.Start` | `Varargs.Start`: the named parameters' NGRN and stack size |
| `AArch64Asm.Call.Varargs` | `Start.ofSignature`, `FrameConfig.ofSignature`, `VaList`, `Addr`, `StartOps`, `Varargs.start`, and the frame-facing `Geometry.vaOps`, `Frame.vaOps`, `Frame.slotAddr` and `Frame.vaStart` |

**The probe tables are the specification.** The layout and passing rules are fixed by GCC's
observed behaviour, not by the prose of AAPCS64 or of this document: the black-box probe of
`tests/aarch64/abi/` ran GCC 13.3.0, 15.2.0 and 15.2.1 over every case, and its committed
`results.tsv` tables are test assertions. `tests/A64AbiTsvTests.lean` (`lake test`) checks
every `layout` row against `Layout … .aapcs64` (the `va_list` rows against `VaList`'s
constants), every `arg` and `ret` row against `classify`'s locations, every `callee` and
`retcaller` row for a passing replay into GCC's code, every `psabi` row against `gccRulesOf`,
every `asm` row (GCC's code for narrow values) against `narrowTable` (`asmFailures`), and every `va` row against `va_start`'s model, except `__vr_offs` in the rows
GCC produced without `-mgeneral-regs-only`, where it saves the FP/SIMD registers too and the
expectation is GCC's `−128`, and
An FP argument or result row is checked for its refusal, not for a location; in a case
mixing FP and other arguments the locations are compared with the FP arguments left out.
`scripts/check-abi-tsv.py` (CI step "AArch64: ABI probe tables") fails if a case has no Lean
entry or the compilers disagree on a row not listed in `differences.tsv`, outside the probes it
excludes as not ABI facts (`EXCLUDED`: the caller's copy offsets in `argcopy`, `x0` after an
indirect result, the callee's save-area addresses, the random values' signs, …), whose rows may
differ between compilers. Where a rule stated in
prose and a row disagree, the row wins and the prose is corrected. AAPCS64 is cited by section
name ("Data types and alignment", "Homogeneous aggregates", "Parameter passing rules" stages B
and C, "Result return", "Variable argument lists"), in the release Kraken's AAPCS64 contract
cites, 2026Q3.

**The classifier.** `AArch64Asm.Call.classify sig varArgs : Except Unsupported CallLayout`
follows AAPCS64's stages: stage B (`marshal`) classifies each type after layout and stage C
(`placeArg`) assigns registers and stack. In outline:
* **a type containing an x87 type comes first:** `.longDouble` or `.complexLongDouble`, which
  AAPCS64 does not have, anywhere in the type (in a zero-length or flexible array's element
  type too) is refused (`.error .x87`);
* **then the zero-size rule:** a type of size 0 (a GNU empty struct, a zero-length array,
  a struct of only zero-width bit-fields and a flexible member) is passed nowhere, and moves
  neither NGRN nor NSAA. Size-0 types are GNU extensions in C, and this is GCC's rule for
  them, `A64GccRule.emptyNoSlot`;
* floating-point scalars and HFAs are refused (`.error .fp`). `isHomogeneous` detects HFAs with GCC's treatment of
  size-0 members and of padding added by an `aligned` attribute;
* a composite over 16 bytes is passed by reference, through a copy the caller makes
  (`CallLayout.byRefCopies`); any other is rounded up to doublewords and marshalled at
  alignment 16 when its *natural* alignment (`CType.naturalAlign`) is above 8, else 8, so an
  `aligned` attribute on the aggregate as a whole does not move it to an even register;
* an argument at alignment 16 passed in registers starts at an even register (NGRN rounded
  up); an argument that does not fit in the remaining registers goes whole on the stack and
  sets NGRN to 8, so no later argument takes a register, though later ones can still take
  stack slots;
* a result (`RetLoc`) is `.void`, `.regs []` for a size-0 type, `x0` or `x0`–`x1`, or, over
  16 bytes, `.indirect`, through the buffer whose address the caller passes in `x8`;
* the bits of a register or stack slot above a narrow integer's value bits (`valueBits`;
  `_Bool` has 8) are unspecified: callers do not extend arguments, callees do, and callees do
  not extend results.

`CallLayout` has `args`, an `ArgInfo` per argument (its type, its marshalled form and its
`ArgLoc`: registers, `.regs []` for a size-0 argument, a stack offset from `sp` at the call, or
a by-reference pointer in a register or a stack slot), `ret`, `ngrn`, `nsrn` (0, until milestone 18), `stackSize`,
`byRefCopies` and `gccRules`, the `A64GccRule`s a signature may hit (`emptyNoSlot`, and the
GCC 9.1 and 13.1 `-Wpsabi` changes as `bitfieldAlign` and `packedBitfield`), for a consumer
that must interoperate with other compilers. The rule for GCC 12.1's change, `hfaZeroWidth`,
concerns HFAs, which `classify` refuses, so only `gccRulesOf` reports it. GCC 13, the oldest
supported, and GCC 15.2 pass every probed type both accept; `differences.tsv` lists the two
types GCC 13.3 rejects and GCC 15.2 accepts (a flexible member after only a zero-width
bit-field). `AArch64Asm.Call.Properties` proves,
for every accepted signature, that no register is assigned twice, alignment-16 arguments passed in registers start
at even registers, arguments are never split, the registers are exhausted once the stack is
used, size-0
arguments are passed nowhere, stack slots are aligned, ordered, disjoint and bounded,
by-reference passing and `x8` results are exactly the composites over 16 bytes, and unnamed
arguments are classified as named ones.

**Varargs.** The `va_list` is 32 bytes (`__stack`, `__gr_top`, `__vr_top`, `__gr_offs`,
`__vr_offs`). `Varargs.Start.ofSignature` classifies a variadic function's named parameters
once, and `FrameConfig.ofSignature` stores the result in the frame, whose prologue saves
`x_NGRN`–`x7` in the `G` bytes below the CFA ("Frames on AArch64"). `Frame.vaOps` builds
`va_start`'s operands from the frame's own `Geometry` (the CFA and the save area's start
`E − G`), so `va_start` cannot be given a `Start` other than the one the save area was sized
by. A `CheckedFrameConfig` need not be variadic: `vaOps` refuses a frame without `start`, and
then whatever `StartOps.check` refuses. `Varargs.start s o` stores `__stack = cfa + stackOffset`, `__gr_top = save + G`,
`__gr_offs = −G`, `__vr_top = __gr_top − alignUp(G, 16)` (GCC's value) and `__vr_offs = 0`;
with a frame's operands (`Frame.vaStart`) `save + G` is the CFA, and with raw operands that is
the caller's to ensure. `StartOps.check` checks only the scratch registers (two distinct
registers of `x9`–`x17`, neither a base of `va`, `save` or `cfa`); that the `va_list`'s 32
bytes are owned in the model's memory (`Owned 32`), 8-aligned and disjoint from the live save
area is `StartContract`'s precondition, not checked; that they are writable on hardware is the
caller's, since Kraken has no access permissions ([`KRAKEN.md`](KRAKEN.md), gap L3). `Frame.slotAddr` only computes a slot's address (from `sp`, or for a
dynamic frame's slot that is not an outgoing-argument one from `x29`), and does not check its index: an index that names no slot gives offset 0, the body area's
start. A consumer gives the index of a 32-byte, 8-aligned local slot for the `va_list`. milestone 17 saves no
FP/SIMD registers, as GCC does with `-mgeneral-regs-only`, so `va_arg` never reads the FP/SIMD
save area. The entry points have x86-64's shapes ([`ASM.md`](ASM.md), "Architecture parity");
the scratch is a pair of registers in `x9`–`x17`, the second needed only when the `va_list`'s
displacement is not a multiple of 8 in `[0, 16352]`. The `va_list` arithmetic is proved
(`grTop_eq_cfa`, `vrTop_eq`, `VaStart.cursor_eq_save`, …); that the code stores those values is
`StartContract`, proved by `start_correct` (and in a frame `frameStart_correct`), and run in
Kraken's semantics by the block-invariants test.

**Tests.** `tests/A64CallTests.lean` has the fixed cases with GCC's locations hard-coded (the
HFA cases among them, not derived from the detector), `tests/A64VarargsTests.lean` the `va_list`
values in every frame shape, both store paths and every refusal, and `tests/A64AbiTsvTests.lean`
the probe tables. The calls and varargs harness (`tests/aarch64/calls-harness.sh`, CI step
"AArch64: calls and varargs harness"; [`CALLS.md`](CALLS.md), "The AAPCS64 calls and varargs
harness") is the milestone's acceptance test: random `.aapcs64` signatures and the fixed
acceptance ones (a mixed integer and float composite, an `__int128` at an odd NGRN, a
by-reference composite, an `x8` result, a named stack argument, and two variadic versions)
run against GCC as a generated callee called by GCC (A), a generated caller calling GCC (B)
and, for a variadic signature, a generated variadic callee (C), with every layout asserted
against GCC, predictions from the public variadic `classify`, a GCC oracle that checks the HFA
refusals without trusting the detector, and every unwind row of every generated function
checked by `check_cfi.py`.

## Frame and call proofs

Milestone 19 proves every contract of "The contracts", as milestone 17 stated them, with one
correction, made to `FunctionContract` while it was unproved (below). On x86-64 the frame
contracts `enter_spec`, `leave_spec` and `function_correct` and the `Verified` wrappers
`enterVerified` and `leaveVerified` take `cfg.static = true`; dynamic frames have their own
theorems, under the premises in their statements (`enter_spec_gen` in `X86Asm.Frame.Spec`, and
`leave_dyn_spec` and `function_correct_dyn` in `X86Asm.Frame.Dynamic`). None covers
realignment, and it has no execution theorem for `va_start`. The AArch64
proofs cover every frame shape, realignment included, `va_start`, direct, GOT and veneer calls,
early returns, and the unwind cells at every state of a call.

| Module | Proves |
|---|---|
| `AArch64Asm.Frame.Proof.Step` | the frame code's instructions as aligned runs at a symbolic index, register and offset (`ARun`, `CodeAt`): the record's push and pop, loads and stores through `sp`, every `Adjust` class (`allocProg_run`, `deallocProg_run`), `movInto_run`, the realignment (`realignProg_run`, through the align-down lemma `and_neg_pow` for `and sp, x16, #-2^k`); `enter_closed`, `leave_closed`, `epilogue_closed` and their resolver-free and call-free forms |
| `AArch64Asm.Frame.Proof.Mem` | the frame's memory: the save areas as one block (`gpArea_eq`, `saveArea_eq`), the reservation split exactly into the frame, the body area and the callees' reservation (`reserve_split`) and merged back (`reserve_merge`), the body area at a call (`Geometry.bodyArea_split`), and the stores and reloads by induction (`storesProg_run`, `reloadsProg_run`) |
| `AArch64Asm.Frame.Proof.Enter` | `enter_correct`, `leave_correct` and `leave_preservesMem`, for every `CheckedFrameConfig`; `Frame.enterVerified` and `Frame.leaveVerified`, the prologue and the epilogue as `Verified alignedMachine FrameGhost` fragments |
| `AArch64Asm.Frame.Proof.Varargs` | `start_correct` (every named-parameter state and operand set) and `frameStart_correct` (every configuration and `VaStart` of it) |
| `AArch64Asm.Link.Aligned` | the call sequences as aligned guarded runs (`blRel_runs_aligned`, `pageAddr_runs_aligned`, `gotAddr_runs_aligned`, `gotCall_runs_aligned`), `callSeq_always` (a state invariant kept at every state of the call, given at the call sequence's own states and its ends, a boundary `Halt` never stepped from) and `call_correct_aligned` |
| `AArch64Asm.Frame.Proof.Call` | `callRule_correct : ∀ cfg, cfg.record = true → CallRule cfg`, from `callSeq_always`, `FrameInvS.callArgs` (the callee's `AAPCS64.Call`, with the outgoing arguments at its entry `sp`) and `FrameInvS.of_retArgs` (back in `FrameInvS` at the return); `bodyInv_of_staysOut` (`BodyInv` at every state of a call, for any body), `ownState_of_bodyCode` and `CallRule.cells` (`Own := fun _ => False`) |
| `AArch64Asm.Frame.Proof.Function` | `function_correct : ∀ c parts, FunctionContract c parts`: the prologue (`enter_correct`), the body premise, then the epilogue it reaches, final or early (`leave_correct`), and its `ret` |
| `AArch64Asm.Frame.Proof.Protector` | the stack protector: `canaryStore_spec` (the store leaves the guard's value in the canary, `x17` cleared), `canaryCheck_spec` (the comparison sets `Z` exactly when the canary equals the guard, `x16` and `x17` cleared, memory unchanged) and `canaryCheck_contract` (with its `b.eq ok`, the failure call and `ok:`: past `ok` when intact, at the call otherwise); `function_correct_sp`: a protected function (`fnProgSP`) from a body premise that ends at an exit in `CanaryExit` (`sp` aligned, the canary's base `CanaryBase`, the guard's cells and the canary's value `v` in memory), and in its frame invariant if `v = G`, either returns (`v = G`, `AAPCS64.Ret`) or reaches that exit's `bl __stack_chk_fail` (`v ≠ G`, with nothing else of the frame intact); `function_correct_sp_intact`, its case for a body that keeps the canary and the frame; the blocks are over the canary's slot (`CanarySlot`: `sp + co`, or `x29 − 8` in a dynamic frame), and `protHead_run` (the signing, the prologue and the store) is shared with `function_correct_dyn_sp` (`AArch64Asm.Frame.Proof.ProtectorDyn`) |
| `AArch64Asm.Frame.Proof.CallExample` | `CallExample.ex_correct`: a function with a frame pointer whose body is one `bl` to a helper, through `function_correct` with the body premise met by `callRule_correct` and `bodyInv_of_staysOut`, from `BodyInv` at the call site (`bodyInv_site`) and at the call's return (`bodyInv_exit`) |
| `AArch64Asm.Frame.Proof.Falls` | `Reach.falls`: a raw prefix through code that falls through (`fallsB`: the frame code's operations, which continue only to the next directive; `stepProg_falls` for every step but the probe loop, `leave_falls`) is at the address its length gives, up to the code's end |
| `AArch64Asm.Frame.Proof.CallP` | `callRuleP_correct : ∀ cfg, cfg.record = true → CallRuleP cfg`, from `callSeq_chain` (the call sequence's `callSeqLen` determined steps through `callChain`'s states), `Guarantee.chain_then`, the veneer's guarded derivation cut at its first end (`Always.cutFin`) and `Guarantee.always_then_reach`, with the trace cut by `Reach.chain` and `Reach.split_always_src`; the adapters `CalleeContract.toP`, `EntersValidCallee.toP`, `BodyInv.toP`, `CalleeContractP.routed` (the callee premise at routed entries); `EntersValidCalleeP.of_bl` and `of_blr` (the callee's guarantee at the arrivals the call actually produces, `EntryFrom` after the veneer or the `blr`'s one entry, gives the call's, with `OwnState.of_keeps` for the `blr`'s `x16`, `x17` and `x30`; `CallRouted.of_step` and `CallRouted.entryFrom` relate `EntryFrom` to `CallRouted`); `bodyInvP_of_callSeg` and `bodyInvP_of_calleeSeg` |
| `AArch64Asm.Frame.Proof.FunctionP` | `functionPK_correct : ∀ c parts, FunctionContractPK c parts`, and `functionP_correct : ∀ c parts, FunctionContractP c parts` as its case: the signing and the prologue, and each epilogue and its return, over the raw machine (`headAt`, `exitRetAt`, from `exitRetAt_of`; `Reach.epi`), composed with the body premise by `Guarantee.seq`, and `FnSegments` from `Reach.splitFirst` with each phase's invariant and the prologue's step count (`enter_count`, `enterSteps`) and states (`enter_at`), from its run's states (`enter_states`); `ReturnsOnce.of_frame`; `CalleeContractP.of_guarantee`; `FnSegInv.spAligned` |
| `AArch64Asm.Frame.Proof.StateSteps` | the frame code's instructions as determined steps (`StepTo`, `step_at`), and chains of them (`Steps`, `GSteps` through a ghost) with `Steps.reach`: every raw prefix through a chain is at the index of its length, in the chain's invariant there |
| `AArch64Asm.Frame.Proof.States` | the ghosts follow the code: one op per executed instruction (`proOps_length`, `epiOps_length`), the prologue's at its executed indices (`proPcs`, the probe loop's iterations unrolled) |
| `AArch64Asm.Frame.Proof.Progressing` | the frame code as `Progressing` fragments over the raw machine (`ofAligned`, `enterProgressing`, `leaveProgressing`, `leaveRet`), and a signed frame's signing and return as raw steps (`sign_step1`, `ret_chain`) |
| `AArch64Asm.Frame.Proof.EnterStates` | `enter_states`: every state of every raw prefix of a prologue, at any index of any unit, is at its index `k`, aligned, in `ProAt k` (the frame's cells stored so far hold their entry values, `sp` where the ghost `proGhost k` says, every register but `x16` and `x29` as on entry); `ProAt.saved`, `ProAt.reserve` (the caller's `Reserve ⋆ R` at every state), `ProAt.sp_bounds` (`B ≤ sp ≤ E`) |
| `AArch64Asm.Frame.Proof.LeaveStates` | `leave_states`: the same for an epilogue and its `ret`, from a body state in `FrameInv`, in `EpiAt k` (memory the exit's, the registers reloaded so far their entry values) or the return after the `ret`; `EpiAt.frameMem`, `EpiAt.unwindCells`, `EpiAt.sp_bounds`, `EpiAt.leaveOut`, `EpiAt.atRet` |
| `AArch64Asm.Frame.Proof.FnStates` | `FnSegments.states`: `FunctionContractP`'s trace decomposition with each prologue state in `ProAt` at its index and each epilogue state in `EpiAt` at its index or the return (`FnStates`) |

**How.** The frame code is stepped by `AArch64Asm.Step`'s lemmas, lifted to `alignedStep`
(`alignedStep_at`): every lemma is in continuation style at an index, so one lemma serves a
standalone prologue, the prologue inside a function and an epilogue in the middle of a linked
unit. Every prologue ends in one state description (`EnterOut`) and every epilogue in another
(`LeaveOut`), from which the contracts' postconditions follow whatever the shape; the shapes
differ only in their steps (`enter_run`, `leave_run`). Every address comes from `geometry_spec`.

**What the theorems take that the proofs do not use.** Each module docstring lists them:
* `callRule_correct` does not use `null sym = nullable`, `M.addrValue null sym = some a`,
  `M.Call26At` or `a ≠ ret`: the first three tie the call to the link model, not to the run, as
  in `call_correct_aligned`, and `a ≠ ret` keeps a callee's contract from being met by the run of
  zero steps at its entry (`Called.not_returned`).
* `function_correct` does not use `Frame.function` accepting `parts` or `ValidEntry`, which the
  user supplies directly, and drops `BodyInv` (`Always.toAligned`): `BodyInv` is an obligation of
  whoever proves the body premise, not something the proof reads.
* `start_correct` does not use `va % 8 = 0`: Kraken has no alignment faults on data accesses
  ([`KRAKEN.md`](KRAKEN.md), gap L6). The premise stays, as the ABI's requirement.

**The contract change.** One milestone-17 contract changed while it was unproved, in step 19.7:
`FunctionContract`'s `BodyInv` takes a `Targets` relation (from `Frame.dispatchBrs`, each `br`
of a `FnPart.dispatch` matched by its own address to that part's targets) and requires a `br`
of the activation to land on one of them. It is the semantic counterpart of the `dispatch`
part's syntactic rule, and vacuous for a body without `br`. For a jump table,
`Jump.toBr_runs` and `Jump.br_lands`, under the premises in their statements, give the target
at a `br` reached through the dispatch's prefix; the body's proof must rule out other ways of
reaching the `br`, or give the target there separately. `CallRule` changed after it was
proved, by decision 29: the callee stays out of the caller's code `Own` at the caller's `sp`
("Composing calls into `FunctionContract`"); `EntersValidCallee`, in `BodyInv`, gained the
same clause. The other contracts are proved as stated. Since their proofs
merged, changing any of them needs the human (PLAN.md, *Ground rules*).

### Composing calls into `FunctionContract`

The body premise asks `BodyInv` at every state of the flat run whose `pc` is a body address and
whose `sp` is the activation's `B`, callee and veneer states included. A callee or veneer that
ran the caller's body at `sp = B` would be taken for the caller's own activation: say it
branched back into the caller's `bl` with `x29` changed; an unwinder there applies the
caller's `x29`-based CFI and gets the CFA wrong, and `BodyInv`'s frame-pointer, call and
dispatch clauses fail. Milestone 17's `CallRule` allowed such a callee (it kept only the unwind
cells), so its summary could not give the body premise in general.

Decision 29 closes this in `CallRule` itself. The caller names its own states, `Own`, and the
callee's contract (`CalleeContract`) says that before its first return it is in none of them at
`sp = B` (`StaysOut`); the direct path's veneer avoids those states too. For a function, what
counts as its own is read from the unwind rows its emitted CFI gives each instruction (`fnFrag`,
the function as `Frame.function` emits it; `rowAt`, the row before each directive, computed for
the whole function in one pass by `fnRows`, which `rowsScan_getElem` proves equal):

* **body-row code** (`bodyCode`): the instructions whose row is the body's (`bodyRow`). `BodyInv`
  applies there, asking what that row reads (`UnwindOk`: the unwind cells, `x29 = E − fpToCfa`
  with a frame pointer, `x30 = ra` and the caller's `x29` without a record). A frameless
  function's entry is its body's first instruction, so a dispatch `br` there keeps its target
  obligation. A callee is never exempt there: a state of the call at body-row code with `sp = B`
  is the call sequence's own or the return.
* **CIE-row code** (`cieCode`): the instructions whose row is the CIE's (CFA = `sp`, the return
  address the live `x30`, every register its own value) and not the body's. In a frame with a
  record these are exactly the entry and each epilogue's `ret`, the instructions where `sp` is at
  the entry value (`tests/A64FrameTests.lean`, `rowClasses` and `spAtE`, for every shape). A
  state of the call from `s` to `ret` there is exempt only if unwinding it with that row gives
  the call site's frame (`NestedAt`: `x30 = ret` and `x19`–`x29` as at `s`). A recursive
  activation is such a state at its entry and, after its epilogue reloaded `x30`, `x29` and the
  saved registers, at its `ret`. One with `x30` or `x29` clobbered is not.
* **every other instruction** (after the record's push, between an epilogue's reloads): never
  exempt.

`OwnState (fnCode …) (cieCode …) s ret` is that set, for each call. `ValidEntry` already keeps a
call's entry out of the function's code past its entry. `CallRule` concludes that every own
state of the call with `sp = B` is the return or one of the call sequence's own states
(`CallStaysOut`, `CallSeqState`: on the GOT path with `x16` exactly the slot's page at the `ldr`
and `a` at the `cbz` and `blr`). `bodyInv_of_staysOut` (`AArch64Asm.Frame.Proof.Call`) then
gives `BodyInv` at every state of each phase of a call, for any body: every state at body-row
code is own (`ownState_of_bodyCode`), so it is the return or a call-sequence state, and the
prover supplies `BodyInv` at the call sequence's own states and for the rest of the body's run
from the return. At the own states, `CallSeqState.keeps` gives the registers, flags and memory
of the call site (so `UnwindOk`), not the clauses that depend on the instruction there: on the
direct path the `bl`'s `EntersValidCallee`; on the GOT path, where `CallAt` is vacuous at the
`adrp`, `ldr` and `cbz`, the `blr`'s (`P + 12`, with `x16 = a`). There the prover owes two
separate facts. The first is `ValidEntry a`, `FunctionContract`'s own premise, of which the
callee's contract says nothing: the slot may hold a veneer's or a PLT entry's address rather
than the procedure's, and `ValidEntry` must admit it. The second is `EntersValidCallee`'s run
from `a`, which the callee's contract gives, since `CalleeContract` covers the run from `a`,
whatever code is there, a veneer's included. `EntersValidCallee` asks the same of a body's
calls, so the body's own obligation at a call has the shape `CallRule` produces.

The rows' meaning is tested, not proved: `runChecked` (`tests/A64FrameTests.lean`) checks, at
every directive of the prologue and the epilogues of every shape, that the row the CFI gives
computes the CFA and finds every saved register where the symbolic run has it, and `rowClasses`
that `rowAt` agrees with the test interpreter and `fnFrag` with `Frame.function`'s output. The
contract reads the rows from the same CFI the function emits, so the two cannot drift apart.

`CallExample.ex_correct` uses it in a frame with a frame pointer. It proves `BodyInv` at two
states of the body itself: at the `bl`'s state (`bodyInv_site`, its `x29 = E − 16` from
`FrameInv`), and at the call's return, the final epilogue's `ldp` (`bodyInv_exit`, from the
returned `FrameInv`). The return is the end of `bodyInv_of_staysOut`'s run and the start of the
rest of the body's, which is the prover's (`hk`): the call-site proof alone does not give it.
`tests/A64CallAlignedTests.lean` runs a recursive function from `x0 = 2` in Kraken's executable
semantics, so that recursive activations take both its epilogues, and decides `StaysOut` with
`OwnState` itself along the trace, with `x30` clobbered at the entry or the early `ret`, and
`x29` at the early `ret`, as negatives.

### Trace-level frame contracts

Milestone 20 (step 20.14b) restates the contracts over raw runs (`VerifiedAsm.Guarantee`, from
step 20.14a; [`ASM.md`](ASM.md), "Verified fragments"), so that a body or a callee may retry: a
`Progressing` fragment has no total derivation, only safety at every finite prefix and liveness
under the rely that the invocation's whole run passes finitely many failures (`Run.FinFail`).
The veneer phase stays total (`AlignedVeneerAvoiding`, as in `CallRule`): veneers are
linker-generated stubs that never retry, so only the callee (and the code around the call) may
rely on `FinFail`, and a retrying veneer is not covered. The statements are in `AArch64Asm.Frame.Trace`; milestone 17's are unchanged,
and the `toP` adapters turn each total contract into its trace-level form. Every contract has
`SpAligned` in its invariant, in place of `alignedStep`'s guard.

* `CalleeContractP` is `CalleeContract` over raw runs, from every entry a call reaches to the
  first return or the enclosing run's stop (`Returned ret B ∨ Stop`). Its `Keep` is a state
  predicate, so a caller can pass on an obligation of its own caller (`K`), and it keeps the
  stronger `StaysOut`.
* `CallRuleP` is `CallRule` from the call site to the enclosing run's `Stop`, with the callee's
  run (`CalleeAt`) asked only at the entries the routing actually reaches (`CallRouted`;
  `CalleeContractP.routed` gives it from a callee's contract), so a `Stop` at the callee's
  address for a state the routing cannot produce does not block the rule (`ex_rule_x16`); with
  `a ≠ ret`, so a taken call's entry is not its return and `CallTrace` records it as no `Halt`
  state (a direct `bl` to its own continuation, `off = 4`, is rejected: `bl_to_continuation`);
  and a continuation premise from every entry the routing actually reaches (`CallRouted`) and every
  state the call returns to from it (`CallBack en m`: the skipped call's continuation, or a taken
  call's first return, with `K`, `FrameInvS` back and the callee's result facts `Mres` of that
  entry), so a callee's result about its entry (`x0` is the entry's `x16`, say) reaches the
  continuation (`direct_x16_to_x0`). `Stop` is asked
  to fail only at the call sequence's own states (`CallSeqState`): those are the states routing
  reaches. The veneer and the callee avoid the whole `Halt`. The conclusion is a guarantee whose
  invariant names the phase of each state (`CallSegInv`, `CalleeSegInv`, or the continuation's)
  and the call's trace decomposition (`CallTrace`): every prefix is inside the call sequence
  (fewer than its `callSeqLen` steps, through `callChain`'s states), or splits after them and at
  the routing's first end after that (`CallRoute`: the callee's entry or the skipped call's
  continuation) and, for a taken call, again at the callee's first `Halt`; an unfinished call is
  a prefix of the callee with no `Halt` state. The call sequence is cut by its step count, not by
  `CallEntry`, which may already hold at the call site (a direct call to its own address with
  `x30 = ret`): its `bl` stays in the routing (`selfCall_bl_in_routing`). A callee's states meet the routing's invariant
  too, so only these first-occurrence cuts tell them apart: in `bl f; <epilogue>`, where the
  call's return is also the body's stop, a prefix to that stop recovers the callee's entry and
  the return (`ex_callSplit`, `tests/A64FrameTraceTests.lean`).
* `FunctionContractP` is `FunctionContract`, with the body premise a guarantee to the body's
  first exit or the activation's return, and the conclusion a guarantee to the first
  `Returned ra E` with the activation's invariant by phase (`FnSegInv`: a prologue state is
  strictly before its end, so a state at the body's first address is the body's) and its trace
  decomposition at the prologue's end (after its instructions' steps) and the body's first exit, with each phase's
  invariant on its part (`FnSegments`: `ProState`, the body's `BodyInvP` and `Jb`, `EpiState`).
  A body that loops back to its first address keeps `BodyInvP` there (`bodyInv_at_bodyStart`). Its new
  premise `ReturnsOnce` says that no prologue state before its end and no epilogue state up to its
  `ret` is that return; `ReturnsOnce.of_frame` discharges it when the frame size is positive and
  `ra` is no prologue address and no epilogue address past the epilogue's first, so a `bl f`
  just before an epilogue is covered (the epilogue's first state has `sp = B ≠ E`).

Every split point is an event: a phase's step count (the call sequence, the prologue), or the
first boundary state after the steps that must precede it; the trace fixes it, not the `pc` or a
state predicate that may already hold before the event. Every fact carried across a boundary is
indexed by the actual boundary state (the entry `en` reached, the return `m` from it). A fact proved of one phase later (say,
of the callee's run alone) therefore applies to that phase's part of every trace with no change
to these statements. Liveness is the rely's, for the whole invocation:
`Live.of_cover` gives `FinFail` from bounds on each segment's failures, counted only before the
run's first stop (`VerifiedAsm.Segments`, `Run.failsOn`), and `Guarantee.total` gives a stop
with no rely to a run that passes no failure before its first stop.
`tests/A64FrameTraceTests.lean` proves `CallExample`'s function over raw runs through
`functionP_correct`, `ReturnsOnce.of_frame` and `callRuleP_correct`, from the helper's total
contract (`CalleeContract.toP`), and checks both cuts above.

Milestone 20 (step 20.14d) describes every state of the prologue and the epilogue. Each is
straight-line code of determined steps, so each is a chain: the instruction at index `k` steps
from a state in the description at `k` to exactly one state, in the description at `k + 1`. The
descriptions follow a ghost, one op per instruction (`proGhost k`, `epiGhost k`): where `sp` is,
which of the record, the saved registers and the general-purpose save area are stored, which
saved registers are reloaded and whether the record is. `ProAt k` and `EpiAt k` say what holds
there; the chains' invariants also track `x16` while the frame code's `movz`/`movk x16` or the
realignment's `sub x16, sp, …` feed a later instruction. `FnSegments.states` puts the
descriptions on `FnSegments`'s phases (`FnStates`). `tests/A64FrameStateTests.lean` checks the
ghosts for each shape and adjustment class, and reads the facts off at every state:
`CallExample`'s function through `FnSegments.states`, and a frame with saves and a realigned
frame through `enter_states` and `leave_states`.

Milestone 20 (step 20.14c) proves a recursive framed function at every depth over raw runs
(`tests/A64FunctionProgressingTests.lean`). Its body is a guard, `sub` and a `bl` to itself, a
local-exec TLS access, and a sequentially consistent `fetch_add` retry block, linked at a fixed
layout. `rec_correct` gives `FunctionContractP`'s conclusion at every depth `n`, with every
premise discharged, from the link model's binding of the entry, a well-formed thread, the TLS
offset in range and an untagged, aligned object, for every entry meeting `RecContract`'s caller
premises: `x0 = n`, an allowance `e ≥ 16 n` for the callees with `16 + e` bytes of stack below
`sp` (two frames at `n = 1` need 32), the AAPCS64 call state, the thread pointer, the object's
bytes known, and a return address other than the entry and the final `ret`. The proof is by induction on `n`, through
`functionPK_correct`: the body reads thread-local storage, so it needs the entry's thread
pointer and UNKNOWN bytes at its start (`EnterKeeps`, from `enter_states`), which `FrameInv`
and `SameArgs` do not say. The call is `callRuleP_correct`, with the callee the function at
depth `n - 1`; `ReturnsOnce` and the activation invariant come from the frame states
(`FnStates`, `Reach.falls`).

## Building blocks on AArch64

Milestone 19's integer building blocks, the AArch64 counterparts of x86-64's
([`ASM-x86_64.md`](ASM-x86_64.md), "Building blocks"). Every one is proved for every request it
accepts, every register choice the request allows, every width and condition, and every
well-formed layout. The jump-table theorems also take premises that `check` does not
establish (resolved labels, the table's bytes at run time, range facts and more), different for
each theorem: see their statements and "Jump tables on AArch64". The proofs step the code with the lemmas of `AArch64Asm.Step` (below). The
blocks are checked by `AArch64Asm.check` under every code model (`tests/A64BlockTests.lean`,
`tests/A64BuiltinTests.lean`, `tests/A64JumpTests.lean`) and run against GCC by the harnesses
of "Testing on AArch64". The floating-point blocks (the FP builtins, `Const.loadFloat` and the
constant pool, FP select) are milestone 18's.

| Block | Module | Fragment | Clobbers |
|---|---|---|---|
| `Block.copy a`, `Block.set a` | `AArch64Asm.Block.Code`, `Block.Spec` | `Except String Fragment`; `copyVerified a h`, `setVerified a h : Verified …` | the scratch registers the request uses (`usedScratch`) |
| `Builtin.bswap w dst src`, `clz`, `ctz` | `AArch64Asm.Builtin`, `Builtin.Spec` | `Verified Unit` | `dst` |
| `Builtin.trap`, `trapTerminal G` | `AArch64Asm.Builtin.Spec` | `Fragment`; `Terminal G` | none |
| `Select.gpr cc w dst src`, `Select.csel cc w dst a b` | `AArch64Asm.Select`, `Select.Spec` | `Verified Unit` | `dst` |
| `Const.movImm w dst v` | `AArch64Asm.Const.MovImm` | `Verified Unit` | `dst` |
| `Jump.table`, `Jump.tableChecked` | `AArch64Asm.Jump.Table` | `Linked` | the scratch register, the index register, and for `tableChecked` NZCV |

None of them writes `sp`, and none writes NZCV but `Jump.tableChecked`'s `cmp`. The
register-result blocks are also resolver-free (`bswap_resolverFree`, …) and keep `sp`
(`bswap_keepsSp`, …), so `Verified.thenLinked` can put them before a linked fragment of the
same ghost type (after `Verified.comap`, say, for a `Verified Unit` before `Jump.table`'s
`Linked (Mem 64 → Prop)`), given a proof that the block's postcondition gives the fragment's
precondition, and
`Verified.toAligned` lifts them to the aligned machine of a frame body.

### Results, terminal fragments and the stepping lemmas

**`AArch64Asm.Step`** (step 19.1) steps one instruction at index `k` of any program, linked
against any resolver, at symbolic registers, widths and offsets, so a block is proved once and
reused at every position. Each form has two lemmas: `Interp.*`, an equation for the directive's
semantics that serves every machine built on Kraken's `step1`, and `Step.*`, the same at an
index of a program, in continuation style. These are the shared lemmas, for the integer forms
most of the blocks and frame proofs use; a module that needs another form proves it where it is
used (the `ret` of `AArch64Asm.Frame.Proof.Function`, `interp_ret` and `ret_step`, the
aligned `bl` of `AArch64Asm.Link.Aligned`, and the jump dispatch's `adrp`/`add` pair through
`Link.pageAddr_at`). The shared forms are `add`/`sub`, `and`/`orr`, `subs`/`cmp` with their flags (`subs_c`, `subs_z`),
`ubfm` and its `lsl` alias, `movz`/`movk`/`movn`, `clz`, `rbit`, `rev`, `rev16`, `csel`; the
loads and stores at 1, 2, 4 and 8 bytes with every immediate indexing and unscaled, `ldrsw`
with a register offset, `ldp`/`stp`; `b`, `b.cond`, `cbz`, `cbnz` and `br`. `brk` has no
continuation lemma, since no state follows it: `Interp.brk` says no postcondition holds of its interpretation,
`Step.step_brk` gives Kraken's breakpoint effect at it, and `Step.brk_stuck` that it has no
successor. A load or
store takes its bytes as a separation premise and, through `sp`, `SpAligned` (Kraken gap A2).
`AArch64Asm.StepLemmas` has the `@[simp]` register laws at a symbolic register (gap A1).
`tests/A64StepTests.lean` runs sampled instances of each form in Kraken's executable semantics
from random states and compares them with the lemmas' formulas, and applies selected lemmas to
small programs. The samples do not cover every case a lemma states: the `ubfm` runs, for one,
all use the `lsl` alias's immediate pair, where `Step.ubfm` takes any `immr` and `imms`.

**`AArch64Asm.Aligned`** lifts runs that keep `sp` to the aligned machine of the frame
contracts: `Operation.writesSp` and `keepsSpB`, a syntactic check, and `KeepsSp`, proved for
every instruction that does not write `sp`; `eventually_aligned`, `gstepUntil_aligned` (for a
unit that writes `sp` elsewhere, such as a prologue), `Verified.toAligned` and
`Linked.toAligned`. The last is a theorem about aligned runs rather than a `Linked
alignedMachine`, which does not exist: the resolver machine's step law has no alignment premise.

**`AArch64Asm.Result`** has the vocabulary of the register-result and trapping blocks:
* `Result dst v s s'`: `dst` holds the `n`-bit `v` **zero-extended**, as every W write leaves
  it, with memory and `sp` unchanged; `n ≤ 64` is part of the contract. x86-64's
  `Builtin.Result` merges into the low bits instead (`mergeLow`), a `differs:` row of the parity
  table ([`ASM.md`](ASM.md), "Architecture parity").
* `AtBrk p st`: the state is at a `brk` of `p`, where the step is Kraken's breakpoint
  exception and no state follows: `AtBrk.faults` gives the step's effect for `p.toExecutable`
  linked against any resolver (an execute-access requirement, then the breakpoint), and
  `AtBrk.stuck` says no state follows under every resolver (`@step1 _ R`).
* `Terminal G`: a fragment that ends at a `brk` instead of falling through, with
  `Verified.seqTerminal` and `Terminal.run_in` (a terminal fragment inside a larger program,
  such as the failing arm of a bounds check, runs to a `brk` of the fragment there).
  `Terminal.run_in_linked` is the same for a program linked against any resolver, given
  that the terminal fragment itself is resolver-free (`ResolverFree machine t.prog`); the rest
  of the program may hold GOT and other resolver-dependent references. x86-64's `Builtin.Terminal` ends at `ud2`.

### Copy and set

`Block.copy (a : CopyArgs)` copies `n` bytes from `src` to `dst`; `Block.set (a : SetArgs)` fills
`n` bytes at `dst` with one byte (`Fill`: `zero`, `imm b`, or `reg r` holding the byte
replicated eight times, `rep8 b`). Each operand is an `Addr`, a base (a general-purpose register
or `sp`) and a displacement. The expansion is PLAN's, *Block operations*:
* **unrolled** below `loopThreshold` (256 by default): the move list `moves n align misaligned`
  (16-byte `ldp`/`stp` pairs, then 8, 4, 2 and 1 bytes) tiles the block (`moves_tiles`). Each move's offset is
  a multiple of its access size's natural alignment (`moves_dvd`), and with
  `misaligned := false` that natural alignment also divides `align` (`moves_aligned`). Neither
  makes an address aligned: that each access is aligned when `misaligned := false` follows only
  if the operands' addresses are multiples of `align`, which is the caller's obligation. A 5-byte
  copy at alignment 8, for instance, ends with a byte access at offset 4. A pair uses `ldp`/`stp`, a
  single access the scaled unsigned offset or `ldur`/`stur`. An operand some move cannot reach
  from its base is first put into its `addr` scratch register (`setup`). `n = 0` emits nothing;
* **a counted loop** from the threshold up: a copy's two addresses, or a set's destination,
  into `addr`, the count `n / w` into `count`, then per iteration a copy's load and store or a
  set's store alone, post-indexed by `w` (`ldp`/`stp` by 16, or for a narrow loop `ldr`/`str`,
  `ldrh`/`strh` or `ldrb`/`strb`), `sub` and a backward `cbnz`, and the unrolled tail of
  `n % w` bytes. With `misaligned := false` and an `align` that is not a multiple of 8,
  the loop moves `w` = 4, 2 or 1 bytes at a time (`loopSize`), whose alignment divides `align`
  (`loopSize_aligned`), so every access is aligned when the operands are. The loop defines
  `loopLabel` as well as branching to it, so the label must be a plain `.L` name unique in the
  program: give each emitted loop a fresh one (two loops with one label do not make a
  well-formed program). A set stores `xzr`, the fill register, or the `data` register loaded by an `orr` of a logical
  immediate or by `movz`/`movk`.

**Clobbers** are exactly the scratch registers the request uses (`usedScratch`): nothing for
`n = 0`, `data.2` only when a pair is moved, `addr` only when an operand is set up or for the
loop, `count` only for the loop, a set's `data` only for an immediate fill other than 0. Never
`sp` (only ever a base, with no writeback) or NZCV (the loop counts down with `sub`, not `subs`).

**Aliasing.** The two bases may be the same register, and so may `data.1` and `data.2` when no
pair is moved. A set's fill register may be the destination's base. A scratch register the form
does not use may alias anything.

**Refusals** (`CopyArgs.errors`, `SetArgs.errors`): an alignment of 0; a size of 2 GiB or more;
a displacement outside the signed 64-bit range; the loop form without `addr`, without `count`,
without a plain `.L` `loopLabel`, or for fewer bytes than one iteration; an unrolled form of
more than 512 bytes (`maxUnrolled`); a displacement no addressing form reaches, without `addr`;
a used scratch register used twice or equal to a base; and a set's fill register among the used
scratch registers.

**The contracts** (`AArch64Asm.Block.Spec`, step 19.5), for every accepted request (`a.ok`):
* `CopyArgs.spec`: from `CopyArgs.pre` (the `n` source bytes `bs` at `src`, the `n` owned bytes
  at `dst` and the rest of memory `R`, separated, so the two operands do not overlap; and
  `spPre`) to `CopyArgs.post` (the destination holds `bs`, the source is unchanged and `R`
  holds), changing only the clobbers;
* `SetArgs.spec`: from `SetArgs.pre` (for a nonempty set the fill available, `Fill.Holds`; the
  owned destination and `R`; `spPre`) to `n` copies of the byte;
* `spPre` asks `sp` to be 16-byte aligned only when a load or store has `sp` as its base
  (`srcDirect`, `dstDirect`). Kraken checks the alignment only there, not for the `add t, sp, …`
  of a set-up operand.

`copyVerified` and `setVerified` are the code as `Verified` fragments, and `copy_eq_ok` and
`set_eq_ok` show that what `Block.copy` and `Block.set` return is their fragment. Unlike x86-64,
whose `Block.copy` and `Block.set` return the `Verified` fragment itself, the checked
constructors return a plain `Fragment` (see "What is not there yet"). The loops are the first
backward branches proved on AArch64: `copyLoop_run` and `setLoop_run` are inductions on the
remaining count, each iteration moving `w` bytes into the frame, and `cbnz` taking the branch
back exactly while the count is not zero.

**Hardware obligations stay the caller's.** Kraken has no access permissions and no
data-alignment faults ([`KRAKEN.md`](KRAKEN.md), gaps L3 and L6), so the contracts do not say
that the source is readable and the destination writable, that with `misaligned := false` the
addresses are multiples of `align`, or that with `misaligned` the environment allows unaligned
accesses to normal memory (Linux user space does).

### The builtins, `Select` and `Const.movImm`

| Block | Code |
|---|---|
| `Builtin.bswap .w16 dst src` | `rev16 wd, wn; and wd, wd, #0xffff` |
| `bswap .w32` / `.w64` | `rev wd, wn` / `rev xd, xn` |
| `Builtin.clz .w32` / `.w64` | `clz` |
| `clz .w16` | `lsl wd, wn, #16` (printed `ubfm wd, wn, #16, #15`); `orr wd, wd, #0x8000`; `clz wd, wd` |
| `Builtin.ctz .w32` / `.w64` | `rbit; clz` |
| `ctz .w16` | `orr wd, wn, #0x10000; rbit wd, wd; clz wd, wd` |
| `Builtin.trap` | `brk #0x3e8` |
| `Select.gpr cc w dst src` | `csel dst, src, dst, cc` |
| `Select.csel cc w dst a b` | `csel dst, a, b, cc` |
| `Const.movImm w dst v` | `movz`/`movk`, `movn`/`movk`, or `orr xd, xzr, #v` (64 bits) / `orr wd, wzr, #v` (32 bits) |

* **Contracts.** `bswap_spec`, `clz_spec` and `ctz_spec` (`AArch64Asm.Builtin.Spec`): `dst`
  holds `byteSwap`, `BitVec.clz` or `BitVec.ctz` of the low `w` bits of `src` as a `Result`.
  `clz` and `ctz` are the width at zero, as PLAN's *Builtins* asks; AArch64's `clz` is defined
  there itself, so the blocks take no feature argument or scratch register and always succeed.
  x86-64's take a feature selector (`lzcnt`, `bmi1`) and a scratch register: with the selector
  false they emit `bsr` or `bsf` and a `cmovz` through the scratch, and fail if it is `%rsp`
  or `dst`; with it true the scratch is unused. `csel_spec` and `gpr_spec` (`AArch64Asm.Select.Spec`):
  the low `w` bits of the first source if `cc` holds on the current NZCV, else of the second.
  `movImm_spec`: `Result dst v`, for every width, register and value.
* **Widths and aliasing.** Every result is zero-extended to 64 bits; at 32 bits a `csel` clears
  bits 63:32 whichever source it picks, `dst` included. Every source is read before `dst` is
  written, so `src` may be `dst`. `Select` accepts all sixteen conditions, with `al` and `nv` both
  picking the first source, as the Arm ARM's `ConditionHolds` defines them. The condition is
  Kraken's AArch64 `CondCode`, and the select reads NZCV and never writes it: the comparison is
  the caller's.
* **`trap`** is `brk #0x3e8`, GCC's `__builtin_trap()`, for which Linux delivers `SIGTRAP`. It
  does not fall through (`trap_no_fallthrough`: no fall-through contract of it has a
  satisfiable precondition), so it is a plain `Fragment` with no clobbers, and `trapTerminal` is
  its `Terminal`. Kraken's breakpoint has no step (`brk_stuck`), so the contract says only that
  the run stops there: what the signal does is outside the model (Kraken gap B6, as on x86-64).
* **`Const.movImm`** is AArch64-only (x86-64 loads any constant with one `mov`). It follows the
  preference order of the Arm ARM's `MOV` aliases: `movz` or, when more halfwords are `0xffff`
  than `0`, `movn` for the first halfword that differs from that background, a `movk` for each
  other one, and a single `orr` from the zero register of the width (`orr xd, xzr, #v` or
  `orr wd, wzr, #v`) when that would take more than one instruction and
  `v` is a logical immediate.
* **Refusals.** None: every register choice, width and value is accepted. The registers are
  `XReg`s, so neither `sp` nor `xzr` can be one.

### Jump tables on AArch64

`AArch64Asm.Jump.Table` is x86-64's relative `Jump.table` with the AArch64 dispatch
(`adrp xT, .LJT; add xT, xT, :lo12:.LJT; ldrsw xI, [xT, xI, lsl #2]; add xT, xT, xI; br xT`)
over a 4-aligned `.rodata` table whose entry `k` is the PC-relative word `.Lcase_k + 4k - .`
(`relTable`), the value `.Lcase_k - .LJT` at its place `.LJT + 4k`. The checker refuses
`.Lcase - .LJT` as written (a difference of labels in two sections); GNU `as` assembles both
forms to the same `R_AARCH64_PREL32`, whose signed 32-bit range `ld` checks. `Jump.table` is the
`Linked` fragment, the same under every code model. The caller declares each table to the
checker (`Jump.decl` for `Jump.table`, `Jump.checkedDecl` for `Jump.tableChecked`, in
`Target.jumpTables`: base, cases, registers and default). `check` finds every dispatch the
program emits (the five instructions of `Jump.code`, consecutive in the assembled section once
comments, zero-size labels and alignment that emits no bytes are set aside) and binds it by the
base its `adrp` loads to its declaration, so the declaration is a fact about emitted code, not
free-floating metadata. It requires:
* every dispatch to have exactly one declaration, with its registers, and every declaration a
  dispatch (an undeclared `Jump.tableChecked`, or one declared with fewer cases, is refused);
* for `checkedDecl`, the items before the dispatch to be exactly `Jump.checkCode` for the
  declared case count and default (the count the bounds check uses is the slots'); for `decl`,
  no bounds check of the index (`cmp xI, #n` or `cmp xI, xT` with the dispatch's scratch, then
  `b.hs`) before it (an unrelated conditional branch is not one). A guard of another shape, such
  as `cmp xI, xLimit` with another register, is not recognized: with `Jump.decl` the index's
  bounds are the caller's;
* no label, or any directive but a comment, inside the dispatch, from its bounds check (or its
  `adrp`) to its `br`, all in one section entry: `checked_runs` starts at the first instruction
  of `Jump.checkCode`, and a branch to a label past it would skip the check (an out-of-range
  index would read past the table);
* no direct branch or `adr` of the program (a label plus an addend, or a literal displacement)
  to an address past the dispatch's first instruction. Every other entry there (a computed
  branch, a return, another module's code) is the caller's obligation;
* slot `k` to be exactly `.Lcase_k + 4k - .` at `.LJT + 4k`, so that its linked value is
  `case_k - .LJT`, what the dispatch adds to the base it loads (the base comes from the
  declaration: a label between the slots changes nothing);
* the base to be a label that is not a global or weak symbol (another definition could replace
  it: `adrp`/`add` would load the replacement's address, while the entries stay relative to this
  table; black box, `ld` 2.42) at a multiple of 4 (`ldrsw` of a misaligned entry faults under
  alignment checking) in an allocated section that is neither executable nor writable (the
  dispatch reads the entries `check` verified, which a writable section would let the program
  rewrite) and is guaranteed an
  alignment of 4 (a `.p2align 2`, as `Jump.tableBlock` emits), its slots read
  across entries of that section's name (a base ending one `.rodata` entry has its slots in the
  next);
* each case, and the default, to be followed by an instruction in an allocated code section (a table whose case is
  its own `.rodata` label would branch into the table), with or without BTI, and to be a
  definition nothing replaces: not weak (a strong definition elsewhere would take the `PREL32`
  word, black box, `ld` 2.42), and not preemptible under `--pic`; the message says to use a local
  alias;
* the bounds check not to be relaxed (below).

`Jump.table?`, `Jump.tableChecked?` and the frame parts refuse a base that is not a `.L` label.
In a frame body `FnPart.ok` already requires each case to be a `.L` label of the body.
`Jump.tableChecked` prepends `cmp xI, #n;
b.hs dflt` (or `movz`/`movk xT, #n; cmp xI, xT` for `n ≥ 4096`), and clobbers NZCV too. Under
`Bti.on` each case starts with `bti j` (`caseEntry`) and the fragment records the cases as
landing pads. `Bti.on` neither inserts the pads at the cases nor makes `AArch64Asm.check`
verify them: the backend emits them (`caseEntry`) and calls `Program.checkLandingPads`
separately, and a `Bti.on` switch without its pads passes `check` but fails that check
(`tests/A64JumpTests.lean`). `Program.checkLandingPads` accepts `bti j` or `bti jc` (a `br` through `x16`
or `x17` would also accept `bti c`, but the dispatch's scratch is any register), following the
assembled section as `check` does (a case ending one `.text` entry, `bti j` beginning the next). A default more
than 1 MiB from its `b.hs` would be relaxed to `b.lo #8; b dflt`; `checked_runs` is about the
sequence as written, so `check` refuses that relaxation for a declared table rather than accept
a form no theorem covers (a proof of the relaxed form, and a relaxed form in
`Frame.LinkedAs`, would be needed for nothing GCC emits: its default is beside the switch).

Proved: `table_runs`/`checked_runs` (the fragments' runs at any index, against any resolver),
`table_jumps` (the contract at `pfx ++ prog ++ rest`), `table_jumps_aligned` (under
`alignedStep`, for a frame body), `toBr_runs` and `br_lands` (the run up to the `br` and where
it lands, for `BodyInv`), `checked_traps` (an out-of-range index into a trapping arm), and
`table_jumps_placed` (with the case label first defined before an instruction, under the AArch64
layout: the destination is that label's address, a multiple of 4, as the checker establishes). The
precondition takes `Prel32Fits` for the selected entry (the fit `ld` checks) and the `adrp`'s
`AdrpFits`. In a frame body the dispatch is a `FnPart.dispatch` (`Jump.tablePart`,
`tableCheckedPart`) with the cases as its targets. `CheckedProgram.tables_ok` lists which of
these theorems' premises a passing check establishes (the program's items at the dispatch, the
unrelaxed bounds check, the slots, the cases' and default's placement) and which it does not:
`hget` itself, which indexes the linked unit's code (the bridge from a checked program to it is
not established), entry at the dispatch's first instruction other than by the program's direct
branches (computed branches, returns and other modules' code are the caller's), `Prel32Fits` and
`AdrpFits` (which `ld` checks), the run-time image, the index (for `Jump.decl`, its bounds,
whatever guard precedes it), and BTI enforcement.
`tests/A64JumpTests.lean` checks the text,
the checker and landing-pad results (a 4096-case switch in a frame body under every code model
among them), and runs the dispatch in Kraken's executable semantics: every index of tables of 1,
2 and 7 cases, and in- and out-of-bounds indices of checked tables of 1, 3, 4095, 4096 and 4097
cases, with no store and the registers outside the clobbers unchanged. `printed.sh` checks every
slot's `R_AARCH64_PREL32` relocation in the assembled `jumps` programs (`NAME.slots`, which
must exist and be nonempty for each), late slots past the end of `.text` among them, with every
given `as`.

**The jump-table harness** (`tests/aarch64/jump-harness.sh`, step 19.8; generator
`tests/A64JumpHarness.lean`) links the switches with C and runs them. Its directed switches (one
case; holes first and last; index or scratch `x0`, `x16`–`x18`; tables of 4095, 4096, 65535,
65536 and 65537 entries, so every form of the bounds check; unchecked tables) and random ones
are leaf `Frame.function`s around `Jump.tableCheckedPart` or `Jump.tablePart`, declared and
accepted by `check` under all three code models, with `Bti.off` and `Bti.on`. They are linked
`-no-pie`, `-pie -z text` and in a `-shared -z text` library called from a PIE, and every call
(every index in range; for a checked switch also negative indices, 64-bit indices whose low 32
bits are in range, and random ones) is compared with GCC's compilation of the same switch as a C
`switch` statement, with every register outside the declared clobbers (and `x0`, the result),
`x30`, `sp`, `d8`–`d15` and, for `Jump.table`, NZCV unchanged. The inputs are checked as the
callee is entered with them: the trampoline records `x0` from the one load that passes it, and
reads NZCV back after setting it. Each checked switch's indices in range must appear once each,
and its indices out of range must be exactly the fixed list followed by 16 distinct random
others, none of them fixed. Each unchecked switch must run all 16 n of its (index, NZCV) pairs.
The mutants' inputs are checked the same way before their failure lists are compared. Random
switches must meet diversity minimums: both kinds, every index register, long tables of both
kinds, and holes first and last. `jump_check.py` reads
every table entry of each linked output from the ELF itself. Each table's length comes from its
end label `.LJTE<k>`, and each entry's target must be the label of its own case, or of the
default for a hole, as given by the generator's case map (`cases.txt`). `objdump` must decode
an instruction at every target (a `.word` or `.inst` line is data, not an instruction), and under `Bti.on` that instruction must be `bti j` by both a
hand-written bit check and `objdump`. No output has `TEXTREL`. No relocation the loader applies
writes a table: `DT_RELA`, `DT_REL`, `DT_JMPREL` and `DT_RELR` (its bitmaps decoded) are all read
through `PT_DYNAMIC`, as are the relocation sections, and
formats the checker cannot read fail (`ld` resolves the `PREL32` words). A static link places
one table entry exactly at `2^31 - 4` and, in another, `-2^31`. Both link and run, and 4 bytes
further `ld` refuses each with exactly one diagnostic, `relocation truncated to fit:
R_AARCH64_PREL32`, at that entry. Only recognised trace lines are dropped before that comparison. Mutants show that each check fails when it should, each
failing at exactly its expected indices: an entry swapped, the bound one short, `b.hs` to a
case, a wrong value, a write outside the clobbers, NZCV written by `Jump.table`, `sp` moved and
`d9` written. Self-tests do the same for the harness's own checks: entries swapped or moved, a
short inventory, data at a target, a relocation moved onto a table (one reachable only through
a `DT_RELR` bitmap bit and `PT_DYNAMIC`), edited inputs, collapsed random switches, and an
indented diagnostic or three overflows where one overflow is expected. BTI is not enforced here
(no BTI property note): the hardening harness runs table dispatches with BTI enforced, on the
local QEMU gate only ("Testing on AArch64").

## The feasibility theorems

Milestone 14 proved three AArch64 feasibility theorems of PLAN.md, *Proofs*, against Kraken's
AArch64 model (`Kraken.AArch64`, at the fork's `integration`; see [`KRAKEN.md`](KRAKEN.md)). They
mirror `X86Asm/Feasibility/`. Their statements are about Kraken alone (Kraken's programs,
`step1`, `Eventually` and the AAPCS64 contract). `JumpTable` imports only Kraken, and
`ConstPool` Kraken and `AArch64Asm.StepLemmas`; `Frame`'s proof also imports `AArch64Asm.Clobbers`, and so the
core's `VerifiedAsm.Verified`, for `Machine.run_left`, which lifts the prologue and the body into
the whole procedure:

| Module | Theorems |
|---|---|
| `AArch64Asm.Feasibility.Frame` | `stp x29, x30, [sp, #-16]!; mov x29, sp; stp x19, x20, [sp, #-16]!; sub sp, sp, #N` / body / `add sp, sp, #N; ldp x19, x20, [sp], #16; ldp x29, x30, [sp], #16; ret`: `prologue_spec` (`AAPCS64.Call` to the frame invariant `FrameInv`, with the frame record at `x29`), `epilogue_spec` (to `AAPCS64.Ret`, returning to `x30`'s value on entry), `frame_correct` (any label-closed body preserving `FrameInv`), `incFn_correct` (a body through `x19` and a local slot) |
| `AArch64Asm.Feasibility.ConstPool` | `adrp xN, .LC0; ldr xN, [xN, :lo12:.LC0]` loads the pool entry's 64 bits under the resolved layout, for every `xN`, given that the entry's bytes are already in data memory (`s.dmem`) at its address (`constLoad_correct`; nothing here proves how the pool is populated); under the 4-byte layout from an 8-byte-aligned start the entry is 8-byte aligned (`constLoad_LC0_aligned`) |
| `AArch64Asm.Feasibility.JumpTable` | `adr x1, .LJT; ldrsw x0, [x1, x0, lsl #2]; add x0, x1, x0; br x0` over `.word .Lcase - .LJT` entries reaches the indexed case, at a 4-byte-aligned address, under an `InstrAligned` layout and when the selected entry fits a signed 32-bit word, given that the table's entries are already in data memory at `.LJT` (`TableImage`) and `x0` holds an in-bounds index (`dispatch_correct`, `switch3_dispatch`; nothing here proves how the table is populated) |

They are statements about the sequences, not building blocks yet. The frame theorems assume the
12-bit `sub`/`add` immediate (`N < 2^12`) and the constant-pool theorems leave the `adrp` range
and the `:lo12:` scaling out; the proofs need none of them. The checker enforces the immediate
and the `:lo12:` scaling (the access size's alignment of the target), but not the `adrp` range:
for a symbolic target it bounds only the addend (the target stays within its section), and the page displacement is the linker's to
check, so a pool placed more than ±4 GiB from the code passes `check` and fails to link (see
"Code models on AArch64").
`dispatch_correct` takes two range hypotheses, on unbounded (non-wrapping) offsets: that `.LJT`
is within the ±1 MiB of `adr`, which the proof does not use, and that the selected entry's
offset fits in a signed 32-bit word, which it does use, since `ldrsw` sign-extends the stored
word. GNU `as` does not refuse a `.word` label difference outside that range (it stores the low
32 bits), so the entries' signed range is the jump-table block's to state: `Jump.table` takes it
as `Prel32Fits` ("Jump tables on AArch64"), and its `PREL32` entries are range-checked by `ld`.
The stepping workarounds and layout gaps the proofs found are Kraken's AArch64 feasibility gaps
A1–A5 ([`KRAKEN.md`](KRAKEN.md), "Kraken gaps found by the AArch64 feasibility proofs
(milestone 14)"). The floating-point form of the pool load (`ldr dN`) waits on the SIMD and FP
registers of milestone 18.

## Atomic proofs

Milestone 20, step 20.14, gives the atomic blocks' proofs their instructions, cells and loop rule.

* **The instructions** (`AArch64Asm.Step`, its atomic section): an `Interp` equation and a
  `Step` lemma for each ordered, exclusive and FEAT_LSE access, `clrex`, `dmb`, and the data
  processing the blocks use. Each access takes its address untagged (`tagged A = false`),
  aligned (`Aligned A n`), and its bytes framed off. A store-exclusive whose reservation
  matches exactly (`Reserved`) takes its bytes not UNKNOWN as well (`Known`): it passes
  (`passSt`, status 0, its bytes stored and erased from `unknownMem`) or fails (`failSt`,
  status 1), Kraken's labelled choice taken after the address checks and before the write
  permission. With the monitor open it fails (`*_open`).
* **Cells** (`AArch64Asm.Atomic.Cell`): `Cell w A v`, the `w.bytes` little-endian bytes of `v` at
  `A`, with the value a load reads (`cell_val`), a store (`cell_store`), and a 16-byte cell as two
  8-byte ones (`cell128_split`).
* **Retry loops** (`AArch64Asm.Atomic.Retry`): a loop that retries a store-exclusive is
  `Progressing` under the rely that the store-exclusives fail only finitely often. Its proof is a
  guarded budgeted run (`Seg`), stepped by `SegStep.next`, `jump`, `label`, `cond` and the
  store-exclusives (`SegStep.stxr` and its seven siblings: the pass at the same budget, the
  failure at one less). `retry_eventually` closes the loop on the budget, and
  `ProgressingAt.ofBudget` gives the contract. The budget transport is generic
  (`VerifiedAsm.Always.budget_at`, `budget_anti`). `store_sees_reservation` carries `Reserved`
  from the load-exclusive (`ldxr_reserved`, `ldxp_reserved`) across a window that keeps the
  monitor and the base register.

A block that emits an exclusive pair needs its address untagged, on every path through it: Kraken
does not model an exclusive through a tagged pointer.

### The narrow retry loops' contracts

Step 20.17 (`AArch64Asm.Atomic.Loop`) proves the narrow blocks whose code is an exclusive retry
loop `Progressing`, with the rely `FinFail`: `exchangeP` (`swapLoop`, without `lse`),
`fetchOpP` (`rmwLoop`, without `lse`, and for nand, which has no LSE form, on every path) and
`compareExchangeP` (the strong `casLoop`, without `lse`). Each takes the request's
`InlineSpec.Valid` on its path, and its code and clobbers are the request's; `exchangeP_eq_ok`,
`fetchOpP_eq_ok` and `compareExchangeP_eq_ok` identify its fragment with the block `inlineBlock`
returns.

* **Pre** (`AArch64Asm.Atomic.CodeStep`'s `CellG.HoldsX`, `CasG.Holds`): the object at `a`
  untagged, naturally aligned, its bytes not UNKNOWN (`ObjOk`), and memory its cell framed off
  from the ghost's `F` (`Cell w.mem A v ⋆ F`); a compare-exchange also has the expected slot's
  cell at `e` (`Cell A cur ⋆ Cell E exp ⋆ F`), its span untagged, though not necessarily
  aligned (`SlotUntagged E w.bytes`: `E + width ≤ 2^56`). The model does not
  translate addresses, so it keeps cells at distinct 64-bit addresses apart; under Top Byte
  Ignore a tagged slot address names the bytes of the untagged address below it, which may be
  the object's, as for libatomic's buffers above.
* **Invariant**, at every state of every run: the object (and the slot) hold some values,
  framed off from `F`, and the state agrees with the entry outside the clobbers.
* **Post** (`ExchangePost`, `FetchOpPost`, `CasPost`, shared with the other paths' contracts):
  the exchange leaves `src`'s low bits in the object, fetch-op leaves `op v src`
  (`RmwOp.apply` at the width), and the compare-exchange leaves `CasResult` (equal: the object
  holds `des`; unequal: the slot holds `cur`). `res` holds the old value (the compare-exchange's
  flag, 0 or 1), and a compare-exchange's `obs` holds `cur`, both zero-extended to the full
  register.

Each proof steps one iteration from the loop head and closes the loop with `retry_eventually`.
The only back edge is a failed store-exclusive, which costs one unit of budget.
`tests/A64AtomicLoopTests.lean` runs every accepted request of these shapes, at every width and
order, through the directed-run helpers. It also proves each contract's precondition at a
concrete seed and applies the contract there.

### The 16-byte blocks' contracts

Step 20.18 proves the inline 16-byte blocks (`load16`, `store16`, `exchange16`, `fetchOp16`,
`compareExchange16`), one value per request and path, in `AArch64Asm.Atomic.Wide`:

* **without `lse`**, the code is an exclusive pair retry loop (`ld{a}xp`/`st{l}xp`) and the
  value is a `Progressing` fragment with the rely `FinFail`: `load16P`, `store16P`,
  `exchange16P`, `fetchOp16P`, `compareExchange16P`;
* **with `lse`**, the code is a `casp`, alone (the load) or after an `ldp` guess (the others),
  and the value is `Verified` under the plain `step1`: `load16V`, `store16V`, `exchange16V`,
  `fetchOp16V`, `compareExchange16V`. In the sequential model the `ldp` guess is the object's
  value, so the `casp` matches and its back edge is never taken.

Each value takes the request's `InlineSpec.Valid` on its path, and its code and clobbers are the
request's; the ten `*_eq_ok` theorems identify its fragment with the block `inlineBlock`
returns. A request's pre- and postcondition are the same on both paths.

* **Pre**: CodeStep's at `.W128`. `CellG.HoldsX` for the load, store, exchange and fetch-op (the
  object at `a` untagged, 16-byte aligned, its bytes not UNKNOWN, framed off from `F`);
  `CasG.Holds` for the compare-exchange, which adds the expected slot's cell at `e`, framed off
  from the object's and from `F`, its span untagged (`SlotUntagged`: below `2 ^ 56`, as the
  untagged-address assumption in "Linux EL0 platform" needs, since under Top Byte Ignore a
  tagged slot framed apart from the object could name the object's bytes). The slot needs no
  alignment premise: the `ldp` and `stp` that read and write it are plain 8-byte accesses, and
  their possibly unaligned accesses rely on the alignment assumption in "Linux EL0 platform".
* **Post**: CodeStep's, with register pairs (`pval`, the low register the low 64 bits) for
  zero-extended registers. `Load16Post`: `dst` holds the object's value and `memory` is
  unchanged. `Store16Post`: the object holds `src`. `Exchange16Post`, `FetchOp16Post`: the
  object holds `src` (`op v src`, `RmwOp.apply` at 128 bits) and `res` the old value.
  `Cas16Post`: the strong `CasResult` for weak and strong requests alike (the weak request emits
  the strong sequence), the flag (0 or 1) in the full 64-bit `res`, and the observed pair in
  `obs`.
* **Invariants** of the `Progressing` values: for the load, memory equal to the entry's and the
  state agreeing with the entry outside the clobbers (`Load16Inv`: the passing store-exclusive
  stores the value its load read); otherwise `LoopInv` and `CasInv` (`AArch64Asm.Atomic.Loop`) at
  `.W128`.

`AArch64Asm.Atomic.WideStep` holds the pair-level step equations the proofs share: `ldxp`,
`ldp`, `stp` (two 8-byte stores, against `cell128_split`), `casp`, the pair moves, the
`cmp`/`ccmp` compare (`cmpPFlags`), the `csel` pair, the 128-bit operations (`adds`/`adc`,
`subs`/`sbc`, the logical pairs), and the budgeted `stxp`, raw and against a cell.

**Storage.** Every row may write the object, the loads included: the baseline load's passing
store-exclusive writes back the value it read, and Kraken's `casp` asks for write permission
before it compares, even when a failed compare then skips the write-back. So the object's
storage must be readable and writable, on both paths; the contracts' cells are. The
compare-exchange's expected slot has its own framed cell and needs ordinary read and write
access.

**Note for step 20.22 (the write matrix, proved).** The memory writes of each row, counting an
`stp` as two 8-byte writes. They are proved over Kraken's raw effects, which carry the
store-exclusive's `exclusive_pass` outcome and both write-back choices of a failed compare and
swap (`AArch64Asm.Atomic.Effects`). Per instruction, `AArch64Asm.Atomic.RawStep` lists each
line's raw paths and, conversely, shows that each listed branch exists (`stxW_paths`,
`casW_paths` and the like). Over the block, `block_prefix` bounds every prefix's writes to the
object and the slot, and `block_exits` gives every exit as one of the row's exits in `matrix16`
(and `matrix` for the narrow rows):

| Row | Baseline (`ld{a}xp`/`st{l}xp`) | `lse` (`casp`) |
|---|---|---|
| a failed store-exclusive | no write, under both `Access` choices | none emitted |
| load | the passing store-exclusive writes the object back unchanged | one `casp`: writes the object on a match; on a mismatch, follows the write-back choice |
| store, exchange, fetch-op | the passing store-exclusive writes the object once | one iteration: one object write |
| compare-exchange, match | the passing store-exclusive writes `des` | the `casp` writes `des` |
| compare-exchange, mismatch | three writes: the passing store-exclusive writes the object back unchanged, then the `stp` writes the slot's low and high 8 bytes | the `stp` writes the slot's low and high 8 bytes under both write-back choices; before it, the `casp` writes the object only on the write-back choice |

Which choice leads to which exit is proved for the rows where it differs
(`AArch64Asm.Atomic.Branches`). Every exit and tail claim below is for a run that reaches the
end: the branch checks' end witnesses are abstract (the analyzer forgets comparison results), so
a checked suffix whose concrete runs all loop can pass, and nothing is said of such a run. The
checks `lseCasOk` and `weakSpuriousOk` also require that a certificate state reaches the
branching instruction (abstract reachability); `lseCas_unique` and `weakCas_unique` say it is
the shape's only one of its kind.

* **An `lse` compare-exchange**, narrow or 16-byte, writes nothing before its compare-and-swap
  (`lseCas_prefix`). For a run that reaches the end, the compare-and-swap's raw path decides the
  exit (`lseCas_outcome`, `lseCas_mismatch`): a match writes the object and nothing more, and a
  mismatch writes the object under write-back and nothing without, then the slot (16-byte: its
  two halves). The exit's monitor is the entry's in the model only: Arm permits a mismatching
  `cas` or `casp` read to clear a reservation held at entry, even without the write-back.
* **The narrow weak compare-exchange without `lse`** writes nothing before its store-exclusive
  (`weakCas_prefix`); a mismatch's `cmp; b.ne` bypasses it. When the store-exclusive fails, under
  both `Access` choices, it writes nothing, and a run that reaches the end does so at the
  spurious exit having written only the slot. In Kraken's sequential model the block's contract
  then puts the object's entry value in both the object and the slot, so when that is the
  expected value the slot's bytes are as at entry (`weakCas_spurious`). That two-cell result is
  not a guarantee under interference: another PE may store to the object between the `ldxr` and
  the failed `stxr`, leaving the object changed while the failure tail writes the old value to
  the slot.
* **The single-`casp` 16-byte load**: a run that reaches the end is its one step; it writes
  nothing exactly when its `casp` is the mismatch without write-back, and otherwise writes the
  object once (`load16Lse_nil_iff`).

The exclusive monitor at exit: every completed baseline row opens it (its last exclusive is a
passing store-exclusive); the `lse` rows leave it out of their clobbers, so in the model they
leave it as they found it, which on the hardware means what "Linux EL0 platform"'s monitor
relation says (the block creates no reservation).

**What carries to hardware.** The exact write counts and orders, the one-iteration `lse` loops
and every exit's log included, are results of Kraken's sequential model: on hardware another
thread may change the object between the `ldp` guess and the first `casp`, which then writes
back and retries. Every such write is still in the object's span, so the span claims
(`block_prefix`) carry under the platform assumptions of "Linux EL0 platform" (#178), and the
counts are sequential-model facts. The calls write nothing of their own
(`AArch64Asm.Link.Effects`: every step of the TLS sequences and of a libatomic call's setup and
`bl`); across the TLSDESC resolver, a linker stub (`VeneerW`, a premise) and libatomic, the claims
are their contracts'. For libatomic one projection is stated: a caller that frames by equality,
`F = Eq m ⋆ F'`, gets the bytes of `m` back at the block's end as before the setup
(`LibBack.eq_frame`, `LibBack.eq_frame_cas`); nothing is said of the callee's accesses before it
returns. The resolver's `blr` and a stub's `br` are indirect branches, so on a
BTI-guarded page their targets need landing pads, which Kraken does not check (#178's BTI
premise).

`tests/A64AtomicWideTests.lean`:

* checks that every accepted 16-byte request is the program its contract is about;
* runs every row on all four paths at every order (and fetch-op) through the directed-run
  helpers, the `lse` runs with the fuel of one pass. The runs are at two addresses, one above
  4 GiB, with a carry and a borrow across the halves, operand bits above bit 31 of each half,
  and compare-exchange mismatches in each half and in each half's top bit. They start from two
  NZCV values, checked at exit where the row does not set the flags, and each `lse` row also
  from a seeded reservation, which it must keep; every completed baseline run must leave the
  monitor open;
* rejects eight code mutants, each passing without the fixture that catches it;
* checks both compare-exchange preconditions against a tagged slot and the `2 ^ 56` boundary;
* proves each contract's precondition at a concrete seed with the empty frame and applies the
  contract there, and applies the ten ties.

### The blocks' bytes

The contracts are about Kraken's program `b.prog`, with label operands, at an arbitrary
layout. `AArch64Asm.Atomic.Bytes` (step 20.20a, A4) carries them to a link unit `W` holding the
block from index `i`, from three premises: the image's 4-byte words at the block's instructions
are their encodings, resolved there, and `W` holds their decodes (`ImageMatchL`); the symbol
map resolves the block's labels to their places under `.jump26` and `.condbr19` (`LabelsAt`);
and `W`'s layout is AArch64's (`Link.A64Layout`). A terminating specification or `Verified`
contract then holds of `W`'s decoded instructions linked against any resolver (`block_runs`,
`block_runs_verified`), and a `Progressing` contract (the retry loops of `Atomic.Loop`) holds of
`W`'s raw runs from the block's place, safe and live under the rely, for every resolver meeting
its requirement (`block_runs_progressing`), at the layout the place induces on the block.

`AArch64Asm.Atomic.Checked` (A4b) states the contracts by address instead, for a block among the
items of a section entry of a checked program. The contract runs at the block's own layout from
its address `A`, with 4-byte instructions (`blockPc A p j`), on the block's normal form there
(`normAt`), which is its decoded image (`normal_at`), and its steps lift into any unit holding
each of the block's instructions, decoded, at its address (`embeds_byAddr`): in any order, among
anything that emits no bytes, and with none of the block's labels, which enter only through the
symbol map. `runs_byAddr` and `progressing_byAddr` are the two bridges; an empty block (a
relaxed fence) runs from `A` to `A`, with no premise on the unit.

On a checked program the symbol map is `CheckedProgram.symMap` (`Encode.withLink`, each label
at its section's base `B` plus its final-layout offset, `CheckedProgram.labelAddr`), and the unit
is the entry's code (`Link.packUnit`, the directives that emit bytes) decoded under it. The block
is located by address (`BlockAt c si sec off blk`: directive `j` is an item at offset
`off + sizeTo blk j`, as `Link.AccessAt` locates a TLS access), so comments, `.loc`, `.cfi` and
`.comm` items (`isMeta`) may lie among the block's items; `BlockAt.of_items` locates a block
whose items, without them, are `InlineBlock.items`. The encoder's facts on block code are proved
for every block (`blockDir_prog`: every directive an instruction or a label, every non-branch
with no fixup and no label; `encode_branch`). The branch range is the block's own: a block has
at most 32 directives (`length_prog`), so a branch and its target are within 128 bytes, and
since the relocation's value is taken modulo `2 ^ 64`, as `ld` takes it, a block across the
signed boundary is covered (`bmod_sub_addr`). `block_runs_checked`,
`block_runs_verified_checked` and `block_runs_progressing_checked` keep only the location and
the base being a multiple of 4. Their ELF-facing forms, `block_runs_agree`,
`block_runs_verified_agree` and `block_runs_progressing_agree`, hold of any unit with AArch64's
layout that holds, at each of the block's instructions' addresses, the decode of a linked
image's word there, such as the stripped output's words decoded on their own, with no label;
the image's words at the block's instructions being the modelled image's (linked-word
agreement) is their premise. They are about the modelled link, not `ld`'s output. The agreement
is expected (a block's only references are its branches to its own labels, which `as` resolves
itself), but no theorem or test checks it directly.

All of these are Kraken runs over the image's words, not runs on the hardware. Using them for a
process still needs #178's platform assumptions, the image mapped with execute permission for
the code and the data permissions its accesses need among them: `ld` can place unchanged `.text`
words in a `PT_LOAD` segment without execute permission, which agrees word for word and runs
nothing. A `Progressing` contract's liveness keeps its rely, `Run.FinFail`, as a premise of each
invocation; nothing here discharges it.

`tests/A64AtomicBytesTests.lean` meets the first three premises on concrete units;
`tests/A64AtomicCheckedTests.lean` applies the checked theorems to a checked program holding a
baseline exchange retry loop and an LSE `swpal`, at every 4-aligned base, and to the same with a
comment between the loop's `ldxr` and `stxr`; it applies `block_runs_progressing_agree` at the
modelled link and to the five linked words decoded with no label, each concluding the guarantee,
and evaluates the modelled image's words (the bytes `as` assembles) at `0x400000` and across the
signed boundary.

## libatomic calls

`AArch64Asm.Atomic.Lib` (milestone 20, step 20.19a) emits calls to libatomic's generic entry
points for atomic objects of a size `n` the inline blocks do not cover (`0 < n < 2^64`, not 1, 2,
4, 8 or 16): `__atomic_load`, `__atomic_store`, `__atomic_exchange` and
`__atomic_compare_exchange`, with the AAPCS64 arguments in `x0`–`x5` and the orders as the
`__ATOMIC_*` constants. The argument setup is a `Verified` fragment (`setupV`, `setup_spec`),
followed by `bl sym`. The checked constructor `libCall` refuses what the module documentation
lists, characterised by `libCall_isOk_iff`.

* **The compare-exchange's flag is in the low byte of `w0`.** The entry point returns a C
  `bool`, and AAPCS64 guarantees only its low byte: bits 8 and up of `x0` are unspecified. A
  caller must test the low byte (`tst w0, #0xff`, or `uxtb` first), not all of `w0`.
* **The buffers' premise** (`LibSpec.BuffersOk sp s lim A R`, for a stack whose limit is `lim`), one premise of the call contracts
  about the flat, untagged region the call uses, evaluated in the state `s` **before** the
  argument setup. The setup may overwrite a base register (a load's object based on `x3`), so
  the premise reaches the callee through `setup_spec`'s argument-value equalities, not through
  the bases. It requires:
  * every buffer (the object and the operand buffers, `n` bytes each) and the inactive stack
    `[lim, sp)` below `2^56`, without wrapping. Disjointness is checked on flat
    addresses, and the model does not translate them; under Top Byte Ignore two tagged pointers
    far apart as 64-bit values may name overlapping memory, so the whole region must be
    untagged;
  * the buffers pairwise disjoint, and disjoint from the whole inactive stack `[lim, sp)`.
    There is no red zone, and AAPCS64 lets any code (the callee, or a signal handler on the
    thread's stack) overwrite the memory between the stack limit and `sp`, not only the `A`
    bytes the callee uses;
  * `sp` 16-byte aligned, the callee's `A` bytes inside the inactive stack (`A ≤ sp − lim`),
    and their reservation owned by the caller (writable stack memory), as `AAPCS64.Call` needs.
* **`sp`-based buffers are at or above `sp`.** This is an API rule: `libCall` refuses an
  `sp`-based buffer with a negative displacement, because below `sp` is the callee's stack
  space. A buffer below the stack (an allocation under a fixed-size stack's limit, say) goes
  through a general-purpose register base, and the premise above keeps it clear of the
  inactive stack.
* **Platform assumption: a generic load's object is writable.** GCC's libatomic may serve a
  9- to 15-byte `__atomic_load` whose object fits an aligned 16-byte word through its 16-byte
  path, which on baseline Armv8-A writes the word back with `stxp`. So the object of every
  generic load must be in writable memory; Kraken has no page permissions, and the load
  contract (`Link.LoadRet`) carries this as an assumption, with the object owned.
* **What `libCall` refuses statically**, beyond sizes and orders: buffers on the same base less
  than `n` apart, an `sp`-based buffer below `sp`, `k` buffers of `n` bytes with
  `k · n > 2^56`, which cannot all be disjoint in the untagged address space, and buffers on
  one base spanning more than `2^56` bytes (`LibSpec.spanOk`), which can never all be untagged.
  The per-base checks are sound (`LibCall.base_realisable`: some value of each base puts its
  buffers untagged and disjoint). Two limits: placing buffers on different bases together is
  left to the premise above, so an accepted call may have no state satisfying it; and
  displacements are compared as integers, so a layout that fits only because the 64-bit
  address addition wraps is refused.

**The call boundary** (`AArch64Asm.Link.LibAtomic`, step 20.19b, the counterpart of
`X86Asm.Link.LibAtomic`). The call runs into code outside the unit, so, like the TLS descriptor
call, it is proved at the call boundary:

* `Link.libCall_through`: from the state `s` before the setup, the setup and the linked `bl`
  (`Link.call_correct`, with the site's `Call26At` and `Veneer`) reach the entry point `a` in a
  state `LibEntry`: `AAPCS64.Call`, the argument registers holding the arguments, and everything
  else as in `s` but `x16`, `x17`, `x30` and NZCV. Every return the AAPCS64 part of a contract
  allows (`LibRet`) is back in the caller after the `bl` (`LibBack`).
* `load_through`, `store_through`, `exchange_through` and `cas_through`: every return meeting
  the entry point's contract (`LoadRet`, `StoreRet`, `ExchangeRet`, `CasRet`, stated with the
  entry's argument registers) leaves the caller's buffers as the operation specifies, in terms
  of `s`. The contracts are premises of the inner implication only: the theorems hold whatever
  libatomic does. That GCC's libatomic meets them is tested (20.20b), not proved. The
  `*_exists` theorems show each contract can be met from every entry the call reaches, so no
  implication is vacuous. Tests instantiate `cas_through` end to end, with both flag
  outcomes and two calls in a row, and `load_through` for a 3-byte load in which every part of
  the frame is non-empty and UNKNOWN memory lies right after the padding.
* **The clobbers** (`libClobbers`) are `x0`–`x18` (`x18` is caller-saved on Linux), `x30`,
  NZCV and the exclusive monitor, which is unconstrained at the return. The flag is
  `RetFlag`, the low byte of `w0`.
* **The UNKNOWN bytes are unchanged**, and no byte is both known and UNKNOWN before and after
  (`MemApart`, a premise beside `BuffersOk`, not part of it). Kraken makes bytes UNKNOWN only
  at a store-exclusive whose reservation is not its exact access (address, size, pair and
  TagChecked), and every store-exclusive libatomic executes follows its own load-exclusive; and
  it erases an UNKNOWN byte only by storing to it. So the contract is required only of a callee
  whose write footprint is known memory at the entry. Only the atomic object's access is ever
  widened; the expected, desired, value and result buffers are copied exactly. The object's
  footprint (`WideSpan`) follows GCC's libatomic (GCC 15.2.0 `libatomic/gload.c`, the macro
  `LARGER(N)` at lines 58–65 and the size switch of `libat_load` at lines 74–90, and the same
  switch in `gstore.c`, `gexch.c` and `gcas.c`). An aligned access of 1, 2, 4, 8 or 16 bytes is
  exact. Otherwise an object of fewer than 16 bytes is accessed as the first aligned word that
  holds all of it among the widths the entry point supports in the library's build, tried in
  order (`widenWidth`, with the widths `LibRuntime.widths op`): with 4, 8 and 16, a 3-byte object
  at a multiple of 4 is read and written as its 4-byte word, so the padding is the one byte up
  to `obj + 4`, and a 9-byte object inside an aligned 16-byte word is an `ldxp`/`stxp` of that
  word. Every other call, including every call of 17 bytes or more, takes libatomic's lock and
  copies exactly, so its footprint is the object alone and the padding may be empty
  (`PadOk.of_not_widens`, `PadOk.of_size`). The widths depend on the entry point and the build:
  in Ubuntu's AArch64 GCC 15.2.0 build an aligned 12-byte load uses the 16-byte helper, while a
  store, an exchange or a compare-exchange of it takes the lock. `gcc15Widths` (a load tries 4,
  8 and 16; the others 4 and 8) is our reading of that build, an assumption, not a fact. Step
  20.20b must measure the widths and confirm this case split against the real library. The
  tests hold for every build they can, under a stated condition on the widths
  (`CasWidths`, `LoadWidths`), which `gcc15Widths` meets.
* **The runtime** is a parameter, `LibRuntime`: its stack use; its whole footprint outside the
  stack, the buffers and the object's padding, everything it reads or writes there, held at the
  entry (the lock table,
  initialised and with no lock held, the C library state its locking reads and writes, including
  the thread's descriptor, which `pthread_mutex_lock` reads for the thread's `tid`, and the
  relocated GOTs, with libatomic's own PLT slots already bound); the thread pointer `tp`
  through which the C library finds that descriptor; and the widths each entry point tries
  (`widths`). `LibReady` is required where a contract is
  applied: the stack allowance `A` covers the runtime's, every byte of the object's `WideSpan`
  for the entry point's widths is in a buffer or in the padding `pd` (`PadOk`), and
  `TPIDR_EL0 = tp`, which every call
  preserves. Every contract's memory is the buffers, then
  `Eq pd ⋆ (rt.state ⋆ F)`: the padding exactly, framed apart from the buffers, the reservation,
  the runtime's private memory and the caller's frame `F`, and returned unchanged, so the
  caller meets `LibReady` for its next call from the last one's result (a test makes two calls
  in a row). **`rt.state` is an invariant**: it holds again at every return, of whatever bytes
  the runtime leaves there (its lock words, the C library's bookkeeping), and the contracts do
  not say those bytes come back as they were. The bytes kept exactly are those framed by
  equality: `pd`, `F` where the caller states it as an equality, the UNKNOWN bytes, and the
  buffers other than the outputs the operation writes. Where it widens, the caller owns the padding because libatomic really does touch
  it. The padding is not part of `rt.state`. Separation makes every contract's five parts, the
  reservation, the buffers, `pd`, `rt.state` and `F`, pairwise disjoint by definition, with the
  memory exactly their union (`frame_parts`, `LibRet.frame`), and the 3-byte load test meets a
  contract with each of them non-empty. `LibRuntime`'s fields are parameters; step 20.20b must
  measure them for GCC's libatomic (the stack an entry point uses, the memory it reads or
  writes outside the stack, the buffers and the padding, reads as well as writes, and the
  widths each entry point widens to).
* **Applying it to a linked image** needs what `Link.call_correct` documents. The site target
  `T` is the one decoded from the linked `bl`. `Veneer` must model the routing taken: a direct
  `bl`, a linker veneer, or a PLT entry whose slot is already resolved (`-z now`, or after the
  first call), not a lazy first call, which runs the dynamic linker's resolver, and not a PAC
  PLT. With a canonical PLT binding in a non-PIC executable, `a` is the stub (`Veneer.refl`),
  and the stub followed by the function is the callee that must meet the contract from `a`.

## Inline atomic blocks

`AArch64Asm.Atomic.Code` (milestone 20, step 20.15) emits the C11 atomic operations inline, at
1, 2, 4 and 8 bytes and at 16 bytes, on an object whose address is in a general-purpose
register: loads, stores, exchange, `fetch_op` (add, sub, and, or, xor, nand), strong and weak
compare-exchange, and fences. Its module documentation gives every sequence. The sequential
contracts are steps 20.16–20.18 (see "The inline blocks' contracts" below; step 20.17's
narrow retry loops are in "Atomic proofs", "The narrow retry loops' contracts", and step
20.18's 16-byte blocks in "Atomic proofs", "The 16-byte blocks' contracts").

* **The path.** `Path` is the set of optional features the code may use, `lse` and `rcpc`, and
  each operation reads only the one it can use: `rcpc` turns consume and acquire loads into
  `ldapr`, and `lse` turns exchange, `fetch_op` (all but nand), compare-exchange and every
  16-byte operation into LSE instructions or `casp` sequences. A block on a path passes `check`
  with that path's features (`--features=`, `Path.features`).
* **Orders.** The acquire half of an order (consume, acquire, acq_rel, seq_cst) and its release
  half (release, acq_rel, seq_cst) choose `ld{a}xr`/`st{l}xr` and the LSE suffixes `a`, `l` and
  `al`; a compare-exchange takes both from its success order. Loads, including 16-byte ones,
  have no release half.
* **16 bytes** follow atomicsabi64's 128-bit table, with the derived rows the module
  documentation lists. Every 16-byte row may write the object, the loads included, so a
  16-byte object must be 16-byte aligned and writable, and every access to it, in every unit
  and shared object, must be compatible with exclusive pairs and `casp`.
* **The role registers** of a block (`InlineSpec.roles`: the bases, the operands, the scratch
  registers and the result, both halves of every pair) must be pairwise distinct. The `casp`
  load's compare and replacement pair is the one alias. Registers a path's code does not use
  are neither checked nor touched. On the `lse` path every `casp` pair is an even register and
  the next one.
* **What `inlineBlock` refuses**: orders C11 does not allow for the operation, role registers
  that are not pairwise distinct, labels that are not distinct plain `.L` local labels, and odd
  or non-consecutive `casp` pairs on `lse` (characterised by `inlineBlock_isOk_iff`). The
  labels must also be fresh in the enclosing program, as every block's.
* **Conformance.** Every exclusive loop follows the stricter implementation rule of B2.12.5's
  forward-progress conditions: the same base register, unwritten in between, the same size and
  register count at both accesses; only register instructions and direct branches between them;
  and a failed store-exclusive branching straight back to its load-exclusive (or, in the narrow
  weak compare-exchange, out of the block). `tests/A64AtomicTests.lean` checks every emitted
  loop against it. Conformance is the evidence for assuming that a loop's store-exclusive does
  not fail forever; it does not prove it.
* **The roster and the shape table** (step 20.20a). `AArch64Asm.Atomic.Roster` lists the
  requests `inlineBlock` accepts as keys (operation, width, orders, path): 942 narrow and 154
  16-byte ones, with C11 legality written independently of `ordersOk`. A request on
  `lse+rcpc`, and every 16-byte one, is keyed at its projection, the path with the features
  its operation does not read dropped. `AArch64Asm.Atomic.Mapping` transcribes the mapping as
  a table of whole-instruction templates over role variables (`armShape`, `armShape16`),
  written without `Code.lean`'s selection, and proves for every register and label that each
  accepted block's code is its key's template (`shape_eq`, `shape16_eq`). From the table come
  the features a block needs (`checks_iff`, `accepted_checks`), the byte offset of its first
  feature instruction (`firstFeatureByte_eq`), its role registers and clobbers (`roles_eq`,
  `clobbers_eq`) and whether it has a back edge (`Shape.backEdge`). A seq_cst load on `rcpc`
  is `ldar`, and `fetch_nand` on `lse` is a loop, so neither needs a feature.

### The inline blocks' contracts

`AArch64Asm.Atomic.Spec` (milestone 20, step 20.16) proves the narrow blocks with no back edge
`Verified` under Kraken's `step1`: `loadV`, `storeV` and `fenceV` on every path;
`exchangeV`, `fetchOpV` (every operation but nand) and the strong `casV` on `lse`; and the weak
`casWeakV` on every path, the baseline's `casLoop` exiting through `fail` when its
store-exclusive fails. The retrying blocks are `Progressing`, by step 20.17 (the retrying
blocks).

* **One contract per request.** Each value takes the request's fields, its path and
  `InlineSpec.Valid` of the request, and its code and clobbers are the request's on the path
  (`InlineSpec.prog`, `InlineSpec.clobbers`). The `*_eq_ok` theorems give its fragment as the
  block `inlineBlock` returns. The precondition and postcondition depend only on the request,
  not on the path (`AArch64Asm.Atomic.CodeStep`'s predicates): a load or store takes the object
  untagged and aligned, in a cell framed off from the rest (`CellG.Holds`); an exchange,
  fetch-op or compare-exchange also takes its bytes not UNKNOWN (`ObjOk`), on `lse` as on the
  baseline. A compare-exchange's expected slot is a framed cell with no alignment premise (its
  plain, possibly unaligned accesses rely on the alignment assumption in "Linux EL0 platform"),
  its span untagged (`SlotUntagged E w.bytes`: below `2^56`, without wrapping). The contracts
  that leave the monitor out of their clobbers (every one on `lse`, and every load, store and
  fence) promise, under that section's monitor relation, that the block creates no reservation.
* **Why the addresses are untagged.** Under Top Byte Ignore a tagged address names the bytes
  of the untagged one below it. Kraken keeps cells at distinct 64-bit addresses apart: a plain
  load or store through a tagged address accesses that whole address, and an exclusive through
  one is not modelled. The untagged-address assumption in "Linux EL0 platform" (above) covers every
  byte the model's memory holds, the frame `F` included, so separation in the model is
  separation on the hardware. The contracts also state the footprint's own premises, which the
  exclusives' proofs need: the object untagged (`tagged A = false`, which with natural
  alignment keeps its span below `2^56`) and the expected slot's span untagged
  (`SlotUntagged`).
* **Results.** A register result is the full 64-bit value, the loaded value zero-extended. A
  stored value is the source's low `w` bits. A compare-exchange returns the flag in all of
  `res` (0 or 1) and the observed value, zero-extended, in `obs`. Its memory is `CasResult`
  (strong) or `CasResultWeak` (weak), which adds the spurious failure: the object unchanged,
  the expected slot rewritten with its own value. A load leaves `memory` unchanged.
* **Tests.** `tests/A64AtomicSpecTests.lean` runs the blocks `inlineBlock` returns against the
  contracts' readings (every width, both paths, both choices of each unlabelled choice, the
  expected slot with nothing mapped past it), each exit also against the request's declared
  clobbers. It also applies each contract shape to a state meeting its full precondition.

### The route to the named contracts

`AArch64Asm.Atomic.Route` (milestone 20, step 20.20a) ties every accepted request to one
contract, stated with named predicates.

* **Named specifications** (`InlineSpec.named`): each operation's ghost type, precondition and
  postcondition, written from `CodeStep`'s and `Wide`'s predicates and independent of the path
  and the layout: `CellG.Holds` with `LoadPost` or `StorePost`; `CellG.HoldsX` with
  `ExchangePost` or `FetchOpPost`; `CasG.Holds` with `CasPost` (strong) or `CasWeakPost`
  (weak); `True` and `s' = s` for a fence. At 16 bytes, `CellG.HoldsX` at `.W128` with
  `Load16Post`, `Store16Post`, `Exchange16Post` or `FetchOp16Post` (the loads and stores
  included, since every 16-byte code may write the object), and `CasG.Holds` at `.W128` with
  `Cas16Post`, strong and weak alike (the weak request emits the strong sequence).
* **The route** (`InlineBlock.contract`): every block has a `BlockContract`, `Verified` or
  `Progressing` with the rely `FinFail`, on the block's own fragment, whose precondition and
  postcondition are the named ones at every layout (a `Progressing` postcondition of the final
  state's data). A `Progressing` contract also has the default first stop (the end of its
  code) and no requirement on the resolver, so its guarantee is not conditional on either.
* **The kind** (`kindTable`, `kindTable16`, `kindOf`, `contract_kind`): `Progressing` exactly
  for the exclusive retry loops: narrow, exchange and the strong compare-exchange without
  `lse`, and fetch-op without `lse` or for nand; at 16 bytes, every operation without `lse`.
  On every narrow roster row the kind agrees with the shape table's back edge
  (`kind_backEdge`). On the 16-byte roster they differ exactly on the guess rows
  (`kind16_backEdge`, `Key16.guess`): an LSE store, exchange or fetch-op is a `casp` loop on an
  `ldp` guess, which branches back but is `Verified`, since in the sequential model the guess
  is the object's value. So a block's contract is `Progressing` exactly when its shape
  branches back, except on the guess rows (`contract_backEdge`). The code, role registers and
  clobbers are the table's (`contract_prog`, `contract_roles`, `contract_clobbers`).
* **Non-vacuity** (`pre_sat`): every block's named precondition holds of some state. At every
  width (16 bytes included) and for every value of the object (and of the expected slot), a
  canonical state meets it: the cells at `0x1000` (and `0x1010`) in an otherwise empty memory,
  held by the base registers (`holds_sat`, `holdsX_sat`, `casHolds_sat`, the last for distinct
  base registers, which every accepted request has).
* **libatomic** (`libRoute`): when the link premises (`Call26At`, `Veneer`) and the caller's
  (`BuffersOk`, readiness, `MemApart`, the operands' lengths) hold, a call runs its setup and its
  linked `bl` to the entry point, where its named callee contract (`LibSpec.Callee`) can be met,
  and every return meeting it is back in the caller with the named outcome (`LibSpec.After`).
  Acceptance does not imply those premises: `BuffersOk` can be unsatisfiable for an accepted
  call (an exchange of `2^54 + 1` bytes at `[x9]`, `[x9, #2^55]` and `[x10]` leaves no room for
  the third buffer), so the callee witness shows non-vacuity only once they hold. The callee
  contract is a premise of the inner implication only, as in `Link.load_through` and the
  others.
* **Not yet.** The byte bridge for a `Progressing` contract, to the decoded instructions of a
  link image: step 20.20a's bytes module carries the `Verified` contracts, and its
  directive-by-directive equality is not yet lifted to raw runs.
* **Tests.** `tests/A64AtomicRouteTests.lean` fixes the kinds of six blocks (two of 16 bytes)
  and meets the
  contracts' own preconditions at the canonical states; `tests/A64LibAtomicTests.lean` meets
  every premise of `libRoute` for a 24-byte compare-exchange (`route_nv`).

## What is not there yet

STATUS.md, "Gaps: what is x86-64-only", lists each item with the AArch64 milestone that covers
it. In outline:

* floating point in frames and calls (milestone 18): HFAs and floating-point arguments and
  results, which the classifier detects and refuses, the saves of `d8`–`d15`, the FP/SIMD save
  area of a variadic function and a nonzero `__vr_offs`, and an FP calls harness;
* the floating-point building blocks (milestone 18): the FP builtins, `Const.loadFloat` and the
  constant pool (the feasibility theorem's `ldr dN` waits on the SIMD and FP registers), FP
  select, and copies through `q` registers;
* **`Block.copy` and `Block.set` return a plain `Fragment`**, where x86-64's return the
  `Verified` fragment: `copy_eq_ok` and `set_eq_ok` tie the result to `copyVerified` and
  `setVerified`, but the types differ, a parity gap the table records (`tests/parity.txt`'s
  `Block.copy` and `Block.set` rows). Aligning them means moving the checked constructors into
  `AArch64Asm.Block.Spec` (not assigned);
* a proof of CFI correctness, which stays a tested property, with none planned: the rows of
  protected, dynamic and signed frames, the RA state included, are tested too ("Tests and the
  frames harness");
* a model of the relocations `as` generates for metadata (`.eh_frame` from the CFI directives),
  which the link check's guarantee does not cover (not assigned);
* milestone 21's open items:
  * the trace-level contract for protected frames, static or dynamic: `function_correct_sp` and
    `function_correct_dyn_sp` take the body as one `Eventually` run with no call clause. With it
    come the protected body's own calls (their caller's guard, and `KeysKept` at each callee's
    return), the caller's guard at a dynamic frame's failure call (`fnSP_failGuard` is the
    static frame's), and `boundaryRows` and `FnStates.boundary`, `staysOut` and `within` for
    protected code ("Probe coverage", "Return-address signing");
  * BTI over runs: `Bti.BtiSpec` is not proved against runs (Kraken checks no landing pad,
    [`KRAKEN.md`](KRAKEN.md) gap L4), and its hardware reading rests on the linked-code premises
    and the assumptions BT1–BT4 ("BTI", "What it gives, and the assumptions"); enforced
    runs are the hardening harness's and the BTI link oracle's, on the local QEMU gate only;
  * the checked dispatch's run (`Jump.checked_runs`) is not derived from `check`:
    `CheckedProgram.tables_ok` establishes the program's items, not that the linked code is those
    items, that the symbols resolve to their layout addresses, or that the loaded table image is
    the assembled one, which needs a bridge from a checked program to its linked `Code`;
  * `PacSpec` is not proved against runs ("What a certificate says about hardware" under "The
    PAC check");
  * the PAC check's completeness (`Pac.Gen.pacIssues_functionWith`) is scoped to the premises
    `Pac.Gen.PacProgram` and `Pac.Gen.PacBody`, to code generated with `pacRet`, and their label
    premises (no label the body defines is a callable entry or a name without a callable binding;
    an emitted probe-loop label is no callable entry; the canary skip labels are neither) are
    stated on the check's context (`Ctx.of`), not derived from the program's symbols, branch
    targets and other sections;
  * the trace decomposition of a dynamic frame: `FunctionContractPD` has no `FnSegments`, since
    its consumer, the frame states of `AArch64Asm.Frame.States`, is not stated for dynamic frames;
  * that `Frame.function`'s `guardCheck` and `boundaryRows` refuse no function its other checks
    accept is tested, not proved;
  * the `probeGap` bound of `tests/A64DynamicTests.lean` follows from `enter_touches`,
    `dynAlloc_touches` (with `dynCheck_touchFree` for the checks before the descent) and
    `Stride.chain`, which are not composed into one theorem; it stays a smoke test of the
    generated code;
  * x86-64's counterpart of the probe-coverage theorems, a recorded follow-up;
* the peephole pass and direct ELF output with the mapping symbols (22);
* inline assembly for AArch64 (not assigned).

The lowering theorems' exclusions (calls with an addend, a lazily bound PLT entry's first call,
PAC-enabled PLT entries, IFUNC bindings, BTI enforcement and the rest) are listed in "Not
covered" under "The lowering theorems"; the range theorem covers `CALL26` and `JUMP26` with an
addend. The tiny and large code models are out of scope, a
non-goal of PLAN.md, not a later milestone.
