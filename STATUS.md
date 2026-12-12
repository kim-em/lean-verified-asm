# STATUS

## Toolchain

`leanprover/lean4:v4.37.0-rc2`

## Milestones complete

- 1 (skeleton, CI, CLI stub, Kraken dependency, the indirect-branch `*` fix on the fork)

## Available

- `lean-x86asm` CLI stub (f30aa31): `lean-x86asm input.json -o out.s [--pic|--pie] [--features=...] [--cet] [--stack-protector] [--peephole] [--emit=asm|obj]`; validates options, pipeline not implemented.
- Kraken program types and printer via `import LeanX86Asm.Kraken` (this PR): Kraken's
  `Kraken.X64.Program`/`Directive`/`Instr` and `Kraken.X64.toATT`, from the pinned fork commit
  (`b20d11486`).
  The structured program type with sections and symbols is below.
- Program layer (branch `m4-program`, milestone 4 in progress), documented in `docs/ASM.md`:
  `LeanX86Asm.Program` (`Program x86_64`: sections of items over Kraken directives, a symbol
  table with binding/visibility/type/definition), `Names` (validity, quoting, `LabelGen` local
  labels), `x86_64 : Arch` (`LeanX86Asm.Program.X86`: rendering hooks, operand-form checks,
  `Item.symModified` for `@GOTPCREL`/TLS data words), `Program.print : Program A →
  PrintOptions → String` (GNU `as` source with `.note.GNU-stack` and the optional CET/IBT note),
  `Program.check : Program A → List CheckError` (structural checks).
- Code models and link model (branch `m4-link`, milestone 4), documented in `docs/ASM.md`:
  `CodeModel.access`/`tlsModel` and the emitters `CodeModel.dataAddr`, `dataLoad`, `call`,
  `funcAddr`, `tlsAddr` (`LeanX86Asm.Program.CodeModel`: direct, PC-relative, GOT, PLT;
  local-exec, initial-exec, general- and local-dynamic TLS), `Program.checkCodeModel` (the
  code-model rules: no direct references to preemptible or undefined weak symbols, no absolute
  references in PIE/PIC code or read-only data, TLS models and relaxable forms, the dynamic TLS
  sequences, `@PLT` only on branches) and `Program.checkLink` (also the emitted relocations);
  `LeanX86Asm.Link.LinkModel` (bindings and interposition including TLS, GOT, PLT entries, TLS
  blocks, the Kraken `SymbolResolver`), the lowering theorems for every destination register
  (`Link.dataAddr_correct`, `dataLoad_correct`, `call_correct`, `funcAddr_correct`,
  `tlsAddr_static_correct`) and the range theorem for emitted relocations
  (`LeanX86Asm.Program.relocs_ok`); the link oracle (`tests/link-oracle.sh`).

- Encoder, decoder and checker (milestone 3 except scalar SSE):
  `LeanX86Asm.Encode.encode : Kraken.X64.Instr → …` (bytes plus fixups),
  `LeanX86Asm.Decode.decode`, `LeanX86Asm.Check.checkInstr`; every integer family including
  `bt`/`bts`/`btr` and `notrack`, the legacy SSE moves and packed operations, and the GOT, PLT
  and TLS relocations (`@GOTPCREL` as `GOTPCREL`/`GOTPCRELX`/`REX_GOTPCRELX` like GNU `as`,
  `@PLT`, `@gottpoff`, `@tlsgd`, `@tlsld`, `@tpoff`, `@dtpoff`); forms and rejection rules in
  `docs/ENCODING.md`.

## Milestone 3: outstanding

- Scalar SSE arithmetic, comparisons, conversions and bitwise operations: their encodings and
  oracle coverage wait on the Kraken semantics (kim-em/lean-x86-float#1). Milestone 3 stays
  open until they land; it lacks nothing else.
- The full encode–resolve–decode inverse (`decodeList` of `f.resolve L pc` is
  `normalise L pc i` for every `i` that `encode` accepts) is not proved; it is tracked for
  milestone 8. `LeanX86Asm/Decode/Proofs.lean` proves `decodeList ∘ encodeNorm` inverse only for
  fixup-free encodings of `jcc`/`jmp`/`call` to constant displacements, the instructions without
  operands, and `push`/`pop` of a register; it doesn't cover `lower`, symbol resolution, or the
  other families, which the round-trip test and the oracle check on generated instances.

## Milestone 4: outstanding

- The general-dynamic and local-dynamic TLS sequences are not proved: Kraken does not execute
  the general-dynamic padding bytes, and local-dynamic needs reasoning across the call to
  `__tls_get_addr` (`Link.TlsGetAddrSpec` states the assumed contract). The link oracle runs
  both.
- The CLI's own `Cli.CodeModel` is not yet tied to the program layer's `CodeModel` (the
  pipeline is milestone 7).

- **The shared System V argument classifier** (branch `m5-calls`, milestone 5):
  `LeanX86Asm.Call.Types` (`CType` with explicit layout, `Layout.struct`/`Layout.union`; Lean
  core only), `LeanX86Asm.Call.Classify` (`Call.classifyType : CType → List ArgClass`,
  `Call.classify : Signature → List CType → CallLayout` with per-argument registers or stack
  slots, return locations, hidden return pointer, `%al`), `LeanX86Asm.Call.Properties`
  (no register twice, ≤ 6 INTEGER / ≤ 8 SSE, stack slots aligned and disjoint).
  `LeanX86Asm.Call.Varargs`: save-area and `va_list` layout, `Varargs.Start.ofSignature`,
  and the `Varargs.spill` and `Varargs.start` instruction sequences. See `docs/CALLS.md`.

- Frames (milestone 5, `import LeanX86Asm.Frame.Spec` and `LeanX86Asm.Frame.Body`; see `docs/FRAMES.md`):
  - `LeanX86Asm.Verified` provides `Clobbers`, `Fragment` (a program, CFI and clobbers) and
    `Verified G` (a fragment with a pre and post, label-closed, with a `FragmentSpec` at every
    layout). It also has the `seq`/`seqFrame` composition lemmas and
    `FragmentSpec.seq`/`seq_exit`.
  - `FrameConfig` and `Frame.layout` come with the layout theorems: slots are disjoint,
    aligned and inside the frame; calls are 16-aligned; the red zone fits; outgoing arguments
    are at the bottom.
  - `Frame.enter`/`leave`/`epilogue`/`function` emit the code with CFI and stack-clash
    probes (4096-byte pages). `Frame.function` validates the config (`FrameConfig.check`);
    the standalone emitters and `mark`/`release`/`dynAlloc` take a checked config
    (`CheckedFrameConfig`), and the latter validate their arguments; `dynAlloc` traps instead
    of wrapping `%rsp`.
  - `enter_spec`, `leave_spec` and `function_correct` (from `SysV.Call` to `SysV.Ret` for
    any body that keeps `FrameInv`), and the call rule `FrameInv.call_entry`/`of_ret`
    (a call from the body meets the callee's aligned `SysV.Call`), are proved for every
    static config: below a page, no realignment, no dynamic area, any callee-saved set, with
    or without a frame pointer, red zone or not.
  - `function_correct_grun` (`LeanX86Asm.Frame.Body`, with guarded runs from
    `LeanX86Asm.Guarded`): the procedure inside a whole program (with the procedures it
    calls), for any body with a guarded run (`GRun`) from the frame invariant to the frame
    invariant. Calls go through `call_rule`, against the callee's contract in the whole
    program up to its first return, with live slot contents `FrameInvS` carried across;
    direct, register and memory-indirect targets are covered. Every `call` executed has
    `%rsp ≡ 0 (mod 16)`. `function_correct_calls` is the form for bodies built from
    call-free segments and calls (`PartsSpec`). `LeanX86Asm.Frame.CallExample` proves a
    procedure that spills its argument across a call to a local helper, one that calls
    through `call *(%rax)`, and one that calls on one side of a `je` only.
  - Realignment, probed frames of a page or more, `Frame.dynAlloc`/`mark`/`release` and the
    CFI are unverified (TODO, milestone 8) and are tested by the `tests/frames/run.sh`
    harness.

- **Block copy and set** (milestone 6, `import LeanX86Asm.Block.Spec`; see `docs/ASM.md`,
  "Block.copy and Block.set"). `Block.copy : CopyArgs → Except String (Verified CopyGhost)`
  and `Block.set : SetArgs → Except String (Verified SetGhost)` take a known size and
  alignment between `disp(%base)` operands. Below `repThreshold` (default 128) they emit an
  unrolled list of 8/4/2/1-byte moves through a scratch register (`moves`, proved to tile
  `[0, n)` and, without misaligned accesses, to be naturally aligned). From the threshold up
  they emit `rep movsq/movsb` or `rep stosq/stosb`. A set's fill is an immediate byte or a
  register holding the byte replicated eight times. `CopyArgs.spec`/`SetArgs.spec` are proved
  for both forms at every size below 2 GiB: Kraken separation logic with source and
  destination disjoint, DF clear as a precondition, the rest of memory unchanged, and
  `Clobbers.Agree` (scratch only, or `%rsi %rdi %rcx` (+`%rax` for a set); no flags). The
  checked constructors reject register aliasing that breaks the code. Tests: `lake test`
  (`tests/BlockTests.lean`) and the GCC-linked harness `tests/blocks/run.sh` (every size 0 to
  512 at every alignment 1 to 16 against `memcpy`/`memset`, with canaries and register, flag
  and DF checks). 16-byte SSE moves are not used, and overlapping copies are outside the
  contract.

## Waiting on

- **`lean-verified-c-compiler` milestone 1** (compiler-core skeleton) for the milestone 2
  end-to-end check: kim-em/lean-verified-c-compiler#2.
- **`lean-x86-float` milestone 3** (bit-exact scalar SSE operations) for the SSE semantics
  in milestone 3: kim-em/lean-x86-float#1.

## Notes

- Kraken is pinned to the `integration` branch (`b20d11486`: `ConstExpr.sym` symbol modifiers,
  the AT&T printer encodability fixes, `leavew`, `bt`/`bts`/`btr`, `notrack`) of
  `kim-em/kraken`; see `docs/KRAKEN.md`. Program-layer printer gaps still open there: quoting
  (1), operand grouping (2), symbolic unanchored targets (3), modifier placement (5),
  `nopalign` (8); the checker rejects those forms.
- Milestone 2's three feasibility theorems are proved (`LeanX86Asm/Feasibility/`); the
  integration gate waits on kim-em/lean-verified-c-compiler#2.

## Notes for consumers

- `Call.classify` (`LeanX86Asm.Call.Classify`, types in `LeanX86Asm.Call.Types`) is the one
  argument classifier shared with the compiler core: build `CType`s with the front end's
  layout (or `Call.Layout`), call `Call.classify sig unnamedArgs`, and read registers and
  stack offsets (relative to `%rsp` at the `call`) from the `CallLayout`. It matches GCC 12
  and later on the harness's random signatures, including GCC's behaviour where the psABI is
  silent (`docs/CALLS.md`). Those GCC rules that the psABI doesn't determine (one, for
  misaligned later elements of packed arrays, contradicts it), and the constructs found to be
  passed differently by Clang 18, are listed per signature in `CallLayout.gccRules`
  (`gccOnly`), so a consumer can warn or reject.
  Argument promotions are the caller's job; for an unprototyped call set `variadic` so that
  `%al` is set. `Varargs.start` takes `StartOps`, whose checked constructor rejects a scratch
  register aliasing the `va_list` or save-area base.

- The milestone-5 acceptance test's unwind part (intermediate CFI rows of the variadic
  functions) is not covered yet: it is wired in when the shared frame emitter (`m5-frames`)
  lands.

- The CLI interface is `lean-x86asm input.json -o out.s [--pic|--pie] [--features=...]
  [--cet] [--stack-protector] [--peephole] [--emit=asm|obj]`; the JSON program format is
  not defined yet (milestone 7).
