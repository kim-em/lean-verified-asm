# STATUS

## Toolchain

`leanprover/lean4:v4.37.0-rc2`

## Milestones complete

- 1 (skeleton, CI, CLI stub, Kraken dependency, the indirect-branch `*` fix on the fork)

## Available

- `lean-x86asm` CLI stub (f30aa31): `lean-x86asm input.json -o out.s [--pic|--pie] [--features=...] [--cet] [--stack-protector] [--peephole] [--emit=asm|obj]`; validates options, pipeline not implemented.
- Kraken program types and printer via `import LeanX86Asm.Kraken` (this PR): Kraken's
  `Kraken.X64.Program`/`Directive`/`Instr` and `Kraken.X64.toATT`, from the pinned fork commit.
  The structured program type with sections and symbols comes in milestone 4.

- **The shared System V argument classifier** (branch `m5-calls`, milestone 5):
  `LeanX86Asm.Call.Types` (`CType` with explicit layout, `Layout.struct`/`Layout.union`; Lean
  core only), `LeanX86Asm.Call.Classify` (`Call.classifyType : CType → List ArgClass`,
  `Call.classify : Signature → List CType → CallLayout` with per-argument registers or stack
  slots, return locations, hidden return pointer, `%al`), `LeanX86Asm.Call.Properties`
  (no register twice, ≤ 6 INTEGER / ≤ 8 SSE, stack slots aligned and disjoint).
  `LeanX86Asm.Call.Varargs`: save-area and `va_list` layout, `Varargs.Start.ofSignature`,
  and the `Varargs.spill` and `Varargs.start` instruction sequences. See `docs/CALLS.md`.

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

## Waiting on

- **`lean-verified-c-compiler` milestone 1** (compiler-core skeleton) for the milestone 2
  end-to-end check: kim-em/lean-verified-c-compiler#2.
- **`lean-x86-float` milestone 3** (bit-exact scalar SSE operations) for the SSE semantics
  in milestone 3: kim-em/lean-x86-float#1.

## Notes

- Kraken is pinned to the `integration` branch (`b20d11486`) of `kim-em/kraken`; see `docs/KRAKEN.md`.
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
