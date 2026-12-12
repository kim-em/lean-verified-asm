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
  `Program.check : Program A → List CheckError` (structural checks). Code models and the link
  model are not done yet.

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

- Kraken is pinned to the `integration` branch (`b20d11486`: `ConstExpr.sym` symbol modifiers,
  the AT&T printer encodability fixes, `leavew`, `bt`/`bts`/`btr`, `notrack`) of
  `kim-em/kraken`; see `docs/KRAKEN.md`. Program-layer printer gaps still open there: quoting
  (1), operand grouping (2), symbolic unanchored targets (3), modifier placement (5),
  `nopalign` (8); the checker rejects those forms.
- Milestone 2's three feasibility theorems are proved (`LeanX86Asm/Feasibility/`); the
  integration gate waits on kim-em/lean-verified-c-compiler#2.

## Notes for consumers

- The CLI interface is `lean-x86asm input.json -o out.s [--pic|--pie] [--features=...]
  [--cet] [--stack-protector] [--peephole] [--emit=asm|obj]`; the JSON program format is
  not defined yet (milestone 7).
