# The AArch64 target

**Status: in progress (milestone 15).** The CLI writes AArch64 assembly source
(`--target=aarch64`, below, "The AArch64 backend of the CLI"); the direct object, the building blocks, frames, calls
and the other later milestones are not there yet. This is the AArch64 part of the guide for backend authors,
beside the shared [`ASM.md`](ASM.md) and the x86-64 part [`ASM-x86_64.md`](ASM-x86_64.md).
AArch64 is planned as a first-class target (PLAN.md, milestones 14–22); this document records
what exists today and will grow with those milestones into the full specification: every
type, instruction form, building block contract and link-model assumption for AArch64.

## What a backend can use today

The `Arch` instance `aarch64` (below, "The `Arch` instance"), the JSON codec (see "JSON on
AArch64" below), the instruction encoder and per-instruction checker (see "The encoder
(milestone 15, step 15.3)" below), the decoder with its normal form (see "The decoder
(milestone 15, step 15.4)" below), and the program checker with branch relaxation (see "The
program checker and branch relaxation (milestone 15, step 15.6)" below), at the library level:
an AArch64 program (`AArch64Asm.Program`) can be built in Lean over Kraken's AArch64 AST, read
and written as JSON (`Codec aarch64`), its instructions encoded and decoded, checked and
relaxed (`AArch64Asm.check`), and printed as GNU `as` source (`AArch64Asm.print`). The CLI
does the same from a JSON file (`AArch64Asm.backend`, step 15.8; see "The AArch64 backend of the CLI" below). There
is no building block yet.
* **The architecture-neutral core** (`VerifiedAsm`: programs, the printer, the structural
  checker, the JSON format, the ELF writer) is written over `Arch` and imports nothing of
  x86-64 (the layering check, `scripts/check-layering.sh`, enforces it; it also keeps each
  instance to its own architecture's Kraken modules: `AArch64Asm` imports `Kraken.AArch64…`
  and never `X86Asm`, `Kraken.X64…` or the root module `Kraken`). What the core needs beyond
  `aarch64` is exercised by a toy architecture,
  `tests/ToyArch.lean`: string instructions printed with AArch64's `//` comments, and an
  AArch64 ELF object (`EM_AARCH64`, `R_AARCH64_CALL26`/`ABS64`/`ABS32`/`PREL32`, the CIE with
  return address `x30` and `DW_CFA_def_cfa sp, 0`) written through `VerifiedAsm.Elf.writeObject`
  alone and read back by `readelf` in CI (`tests/elf/toy.sh`, step "Generic ELF writer on
  AArch64", in both jobs).
* **CI** builds and tests the architecture-neutral parts on `ubuntu-24.04-arm` too (the arm
  job of `.github/workflows/ci.yml`), and runs its `AArch64: …` steps; see "Testing on
  AArch64" below.

## The AArch64 backend of the CLI

```
lean-verified-asm input.json -o out.s --target=aarch64 [--pic|--pie] [--features=pauth]
            [--decls-at-use]
```

`AArch64Asm.backend` (module `AArch64Asm.Driver`, step 15.8) is the CLI's AArch64 backend:
`Main.lean` is `VerifiedAsm.Driver.main [X86Asm.backend, AArch64Asm.backend] []`, so both
targets are in one executable and no target is reserved. The driver checks the format, the
version and the program's `"target"` against `--target=` (see [`ASM.md`](ASM.md), "The
CLI"); the backend then decodes the program (the codec of "JSON on AArch64" below), runs
`AArch64Asm.check` for the target the options describe (the code model of `--pic`/`--pie`,
the features of `--features=`) and writes `AArch64Asm.print`'s source, with each symbol's
declarations at its first use under `--decls-at-use`.

* **Features.** `pauth` (any case): `retaa`/`retab` are accepted, and the source starts with
  `.arch_extension pauth`, which `as` needs for them. Any other feature name is a usage error
  (exit 1). `--cet` is x86-64's and is refused (exit 1). AArch64 has no options of its own yet:
  `--bti` and `--pac-ret` come in milestone 21 (decision D11).
* **Not yet supported** (exit 2, `not yet supported: OPTION for --target=aarch64`, every one
  given reported, `--emit=obj` even when a later `--emit=asm` overrides it; checked before the
  program is decoded, so nothing is decoded or written; a usage error comes first, so
  `--decls-at-use` with `--emit=obj` as the last `--emit=` exits 1 with
  `--decls-at-use is a printing option; it does not apply to --emit=obj`, not 2):
  `--emit=obj` (the direct object writer, milestone 22), `--peephole` (22),
  `--stack-protector` (21), `--assume-copy-relocs` (16) and `--assume-canonical-plt` (16). `inline-asm --target=aarch64`
  exits 2 too (`not yet supported: inline-asm for --target=aarch64`; no milestone yet).
* **Exit codes** are the driver's: 3 for a program the decoder refuses (or one for another
  target: an x86-64 program with `--target=aarch64`, or an AArch64 one with
  `--target=x86_64`), 4 for one `check` rejects (every error, then the count), 0 with the source
  written.

`tests/cli-smoke.sh` checks these exit codes; `tests/json/run.py` runs the CLI on the AArch64
cases of `tests/json/cases.json` (each option above, the features, the code models) and on
every fixture of `tests/json/aarch64/` (decoded, rejected or written, as
`tests/json/aarch64/cases.json` says), checking that a second run writes the same source; and
`tests/aarch64/cli.sh` (below) assembles every source the CLI writes and runs `hello.json`;
`tests/aarch64/e2e.sh` (below) links larger programs with C and runs them.

## The `Arch` instance

`AArch64Asm.aarch64 : Arch` (module `AArch64Asm.Program.AArch64`, milestone 15, step 15.2) has
`Instr := Kraken.AArch64.Instr` and `Const := Kraken.AArch64.ConstExpr`, Kraken's types
unchanged; `AArch64Asm.Program`, `Item` and `Section` abbreviate the core's types over it.

| Field | AArch64 |
|---|---|
| `printInstr` | Kraken's printer, `Kraken.AArch64.Print.instr` |
| `printWord n e` | `.byte`, `.2byte`, `.4byte`, `.8byte` and the word's shape: the value, `sym`, `sym+k`, `sym-k`, `sym+k-.`, `a-b` (names quoted when needed) |
| `wordShape` | `constant` (a label-free `+`/`-` expression of integers), any width; `diff` (`a - b`), any width; `abs` (`sym ± k`) and `pcRel` (`sym ± k - .`) in 4 or 8 bytes. No relocation modifiers |
| `printCodeAlign k` | nothing for `k = 0`; `.p2align k` for `k ≤ 2`; else `.p2align 2` then `.p2alignl k, 0xd503201f` (below) |
| `maxInstrSize`, `cfiOffsetAlign`, `cfiInitialCfaOffset` | 4; 8 (the CIE's data alignment factor is `-8`); 0 (the CFA is `sp + 0` on entry) |
| `commentPrefix`, `cetNote` | `//`; no note (`--cet` is x86-64's) |
| `instrPltRefs`, `instrModRefs`, `instrDiffs` | none: no `@PLT`, the relocation modifiers are refused until milestones 16 and 20, and no label differences in operands |

**What the instruction printer renders faithfully.** `instrIssues` refuses every instruction
outside these shapes, each with its reason (`FormIssue.arch` names it where no generic
constructor fits):

* A branch target (`b`, `bl`, `b.cond`, `cbz`/`cbnz`, `tbz`/`tbnz`) or `adr` target is a label
  `l`, `l + k` or `l - k`, or a plain integer `k`, which Kraken and `as` both read as relative
  to the instruction (`b #8` branches to `pc + 8`). Anything else is `unanchoredBranch`:
  Kraken reads any other integer expression as an absolute address.
* An `adrp` target is `l`, `l ± k`, or `:pg_hi21:` of one. `as` rejects an integer `adrp`
  target.
* `:lo12:l` or `:lo12:(l ± k)` appears only as the immediate of `add #imm` (without
  `lsl #12`) and as the unsigned offset, without writeback, of a single load or store (`ldr`,
  `str`, their byte, halfword and signed forms, `ldrsw`) or of `prfm` (`LDST64_ABS_LO12_NC`,
  the same word as GNU `as`'s); not in pairs, `ldur`/`stur` or any other instruction.
* Every other constant (arithmetic and logical immediates, `movz`/`movk`/`movn`, offsets) is a
  plain integer. Kraken prints a label immediate as `#l`, which `as` reads as an immediate.
* Nowhere a relocation modifier (Kraken's `ConstExpr.sym`: the GOT and TLS operators,
  milestones 16 and 20), `:hi12:`, or the current instruction's address (Kraken prints both
  `before_current_instruction` and `after_current_instruction` as `.`).
* No literal load (`ldr Rt, label`, `ldr Rt, =value`: decision D6 of the milestone-15 plan;
  `as` builds a hidden pool for `=`), and no `blr` marked by `.tlsdesccall` (milestone 20).
* No addressing mode the instruction lacks: no register offset in a pair (`ldp`, `stp`,
  `ldpsw`) and no pre- or post-indexed `prfm`, which `as` rejects whatever the registers and
  values. Every other pairing of a load, store or `prfm` with Kraken's `AddrExpr` modes
  exists: single loads and stores have the unsigned offset, pre- and post-index and the
  register offset; pairs the three immediate modes; `prfm` the unsigned and register offsets.
* No addend `k` is `Int64.minValue`.

**Code alignment.** The printer cannot see the offset, which in a code section holding data
need not be a multiple of 4, so an explicit alignment to `2^k` pads in two steps:
`.p2align min(k, 2)` pads to 2 or 4 bytes with zeros (at most 3, and only after data), then,
for `k ≥ 3`, `.p2alignl k, 0xd503201f` pads with whole `nop` words (`as` rejects a
`.p2alignl` padding that is not a multiple of 4). Each step pads to the next multiple of its
alignment, so the following label lands on the next multiple of `2^k`, as the core's layout
says, for both fill modes (checked with GNU `as` 2.45.1 and 2.46 after 1 to 5 bytes of data);
the padding an instruction can run into is all `nop`s, since after an instruction the offset
is a word. The first step has no fill operand: `as` then maps its zero bytes as data (`$d`)
and starts the code mapping symbol `$x` at the first `nop` word, while with an explicit fill
(`.p2align 2,0`) it maps the zero bytes as code, and `objdump` decodes across the word
boundary.

**Layout rules.** `Program.check` alone accepts programs that `as` assembles differently from
their AST: an instruction after data of a size that is not a multiple of 4 (`as` pads before
it, so `adr x0, .Lend; .byte 1; nop; .Lend: ret` puts `.Lend` at 12, not 9), and a CFI
directive at an offset that is not a word (`as` rounds each CFI advance down to a multiple of
the code alignment factor, 4). The program checker `AArch64Asm.check` refuses both (see "The
program checker and branch relaxation" below).

Kraken writes compound constants in parentheses (`b (l + 4)`, `adrp x0, :pg_hi21:(d - 4)`),
which GNU `as` reads as written. `instrIssues` covers only printer faithfulness (that `as`
reads the printed text as the AST); whether each value fits its field (immediate ranges and
scaling, bitmask immediates, register classes and overlaps, branch ranges) is encodability,
which the encoder's `AArch64Asm.checkInstr` covers. So `ldr x0, [x1, #4294967304]`,
`add x0, x1, x2, ror #0`, `ldr x0, [x0, #8]!` and `ldp x0, x0, [x1]` pass `instrIssues` and
are refused by `checkInstr` as unencodable (guarded in `tests/A64ProgramTests.lean`).
**Mapping-symbol names.** AAELF64 reserves the local symbols `$x`, `$d`, `$x.<any>` and
`$d.<any>` to mark code and data: a label `$d` before an instruction makes `objdump` show that
instruction as `.word`. `AArch64Asm.AArch64.nameErrors` refuses (`ErrorKind.arch`) every label
and symbol of the form `$` plus one ASCII letter, alone or before `.` (which also covers
AArch32's `$a`/`$t` and Morello's `$c`); the core checker has no architecture hook for names,
so the AArch64 program checker `AArch64Asm.check` runs it after `Program.check`.
`retaa`/`retab` need `.arch_extension pauth` in the source, which `AArch64Asm.print` writes
first when the `pauth` feature is on. Names Kraken's printer would have to quote
are refused by the core (`quotedNameInInstr`).
## The encoder (milestone 15, step 15.3)

`AArch64Asm.Encode.encode : Kraken.AArch64.Instr → Except EncodeError (Fragment RelocKind)`
gives an instruction's one 32-bit little-endian word, with at most one fixup, over the core's
`VerifiedAsm.Encode.Fragment` (see [`ASM.md`](ASM.md), "Machine-code fragments"). The
encodings are those of the Arm ARM's A64 encoding index; the expected words of the unit tests
(`tests/A64EncodeTests.lean`) are what GNU `as` 2.45.1 and 2.46 both give for Kraken's printed
form of each instruction.

| Module | Contents |
|---|---|
| `AArch64Asm.Encode.Basic` | register numbers; `Value.ofConstExpr` (a constant or `sym + k`); `RelocKind` and its `RelocInfo`; `EncodeError` and `isUnsupported` |
| `AArch64Asm.Encode.BitMask` | logical immediates: `decodeBitMask` (the Arm ARM's `DecodeBitMasks`), `encodeBitMask`, `decodeBitMask_encodeBitMask` |
| `AArch64Asm.Encode.DataProc`, `LoadStore`, `Branch` | one function per encoding class, with the range checks |
| `AArch64Asm.Encode.Encode` | `encode`: the dispatch over Kraken's `Operation` |
| `AArch64Asm.Feature` | `Feature.pauth` |
| `AArch64Asm.Check` | `checkInstr fs i`, with `InstrCheckError` `unsupported`, `unencodable`, `featureDisabled`, and the theorems characterising each class |

**Coverage.** Every constructor of Kraken's `Operation` encodes except the literal loads
(`LDR`/`LDRSW` of a label or of `=constant`: decision D6) and `BLR_tlsdesc` (TLS descriptors,
milestone 20), which are `unsupported`. `retaa`/`retab` need the feature `pauth`; the
hint-space instructions (`bti`, `paciasp`, `autiasp`, …) need none.

**Fields.**
* Registers: 31 is `sp` or the zero register as the position says; Kraken's `RegOrSp` and
  `RegOrZr` types already match the positions.
* Constants: an immediate field takes a constant expression (folded with Kraken's 64-bit
  arithmetic), never a symbol; labels are never cancelled (`8 + (l - l)` is refused, as is any
  expression naming a label other than once, added). A branch, `adr` or `adrp` target is a literal `.int64 k`, a
  displacement relative to the instruction (as Kraken and GNU `as` read it), or `sym + k`, a
  fixup; any other constant target is absolute in Kraken and refused. `:lo12:(sym + k)` is taken
  by `add` (immediate, without `lsl #12`) and by a single load or store's unsigned offset (and
  `prfm`'s); `:pg_hi21:(sym + k)` by `adrp`. The relocation modifiers (`ConstExpr.sym`) and
  `hi12` are refused (milestones 16 and 20).
* `adrp` to a literal is a page displacement, a multiple of 4096 (Kraken's `(pc + k) & ~0xfff`
  is the hardware's `(pc & ~0xfff) + k` only then). GNU `as` refuses integer `adrp` targets:
  the encoder accepts them, as the normal form the decoder (step 15.4) produces; the
  printer's rules refuse them.

**Relocation kinds** (AAELF64; `RelocInfo.apply` checks range, scaling and alignment):
`CALL26` (`bl`) and `JUMP26` (`b`), ±128 MiB; `CONDBR19` (`b.cond`, `cbz`, `cbnz`), ±1 MiB;
`TSTBR14` (`tbz`, `tbnz`), ±32 KiB; `ADR_PREL_LO21` (`adr`), ±1 MiB; `ADR_PREL_PG_HI21`
(`adrp`), `Page(S + A) - Page(P)` in ±4 GiB; `ADD_ABS_LO12_NC`; `LDST8`/`16`/`32`/`64_ABS_LO12_NC`
by the access size (`prfm` uses `LDST64`), the low bits of the address a multiple of the size;
and for data, `ABS64`, `ABS32` (`[-2^31, 2^32)`), `PREL32` (signed, `[-2^31, 2^31)`, the link
model's bound in PLAN.md) and `PREL64`. As the linker does, the value (`S + A`, `S + A - P`,
the page delta) is computed in 64-bit arithmetic, read as a signed 64-bit number, before the
field's range is checked.

**Refused as unencodable** (each with a diagnostic), beyond what the types exclude: every
immediate outside its field (arithmetic `[0, 4095]`, move wide `[0, 65535]`, shift amounts
below the width, bitfield and `extr` fields, test bits, `ccmp` `imm5` and `nzcv`, `brk`/`udf`
16 bits, literal displacements, misaligned ones); logical immediates that are not bitmasks (and
32-bit ones outside `[-2^31, 2^32)`); `ror` in arithmetic shifts; register widths the types
leave open (an extended register is W, except X with `uxtx`/`sxtx` at 64 bits; a memory index
is W with `uxtw`/`sxtw` and X with `lsl`/`sxtx`); index shifts other than 0 and log2 of the
size; register offsets in pairs; `prfm` with writeback; writeback to a transferred register,
and a pair load into one register twice (CONSTRAINED UNPREDICTABLE; GNU `as` warns).

**Refused because GNU `as` silently assembles another instruction** (also `unencodable`):
`ldr`/`str` (and every single load and store, and `prfm`) with an unsigned offset that is not a
multiple of the size in `[0, 4095 × size]` (GNU `as` assembles `ldur`/`stur`/`prfum`; write
`LDUR`/`STUR`: decision D3); `add`/`sub`/`cmp` of a negative immediate (it swaps `add` and
`sub`, and shifts it if it must: `add x0, x1, #-4096` is `sub x0, x1, #1, lsl #12`) or one
above 4095 (it adds `lsl #12`); an extended register of the wrong width (GNU `as`
silently encodes the other width: `add x0, x1, x2, uxth` as `w2`, `add x0, x1, w2, uxtx` as
`x2`); `:lo12:` with `lsl #12` (GNU `as` keeps the shift and puts `ADD_ABS_LO12_NC`'s low 12
bits in the shifted field: with `ext` at `0xab4`, `add x0, x1, :lo12:ext, lsl #12` links as
`add x0, x1, #0xab4, lsl #12`); a
32-bit logical immediate below `-2^31` (GNU `as` takes its low 32 bits, as Kraken's semantics
does; the encoder takes `[-2^31, 2^32)` only). `movz`/`movk`/`movn` of a negative immediate
is refused too; GNU `as` 2.45.1 and 2.46 reject it. The encoding oracle (below) checks each of
these against GNU `as`.

**The byte register-offset `S` bit.** Kraken prints the index shift (`ldrb w0, [x1, x2, lsl
#0]`), which GNU `as` encodes with `S = 1` for a byte access (and `S = 0` without the
amount); the encoder gives `S = 1`. For wider accesses `#0` is `S = 0`.

## The decoder (milestone 15, step 15.4)

`AArch64Asm.Decode.decode : UInt32 → Option Kraken.AArch64.Instr` reads one instruction word
(`decodeBytes` reads the 4 little-endian bytes `Fragment.resolve` gives, `decodeNat` a number).
It accepts **exactly the words the encoder produces**, after `Fragment.resolve` has applied any
fixup: every other word is `none`, whether unallocated, another instruction (SIMD and floating
point, atomics, exclusives, literal loads, other hints and system registers), or an encoding
the encoder never chooses or refuses:

* a logical immediate with `immr` bits above its element size (a second encoding of the same
  value: the encoder gives `immr` below it, as GNU `as` does);
* a byte access's register offset with `S = 0` (`ldrb w0, [x1, x2]` as GNU `as` encodes it
  without the amount; the encoder writes the printed `lsl #0`, `S = 1`). This follows the
  encoder rather than accepting both encodings of shift 0 (decided in review): the decoder's
  set is exactly the encoder's;
* `smulh`/`umulh` with `Ra ≠ 31`, and the reserved bits of every class (`opt`, `o0`, `S`, …);
* writeback to a transferred register, and a pair load into one register twice (CONSTRAINED
  UNPREDICTABLE; GNU `as` warns);
* `prfum`, `prfm` with writeback, and the prefetch operations Kraken has no name for.

Every constant of a decoded instruction is a literal (`ConstExpr.int64`): a branch or `adr`
target is its displacement from the instruction (as Kraken and GNU `as` read a literal target);
an `adrp` target is the page displacement times 4096, `pagedelta <<< 12`; a `:lo12:` field is
its number (the byte offset, for a load or store). So a decoded instruction runs directly in
Kraken's semantics.

| Module | Contents |
|---|---|
| `AArch64Asm.Decode.Basic` | bit fields, sign extension, registers and the other operands by number |
| `AArch64Asm.Decode.DataImm` | PC-relative addressing, add/subtract, logical and move-wide immediates, bitfield, extract |
| `AArch64Asm.Decode.DataReg` | shifted and extended registers, with carry, conditional compare and select, 1, 2 and 3 source |
| `AArch64Asm.Decode.LoadStore` | single loads and stores (unsigned, unscaled, pre- and post-indexed, register offset), pairs |
| `AArch64Asm.Decode.Branch` | branches, `cbz`/`tbz`, branch register, hints, `mrs`, `brk`, `udf` |
| `AArch64Asm.Decode.Decode` | `decode`: the dispatch on each class's selecting bits |
| `AArch64Asm.Decode.Normalise` | `normalise` |

One function per encoding class, each the inverse of its encoder, so that the inverse theorem
(milestone 19) can go class by class, as x86-64's `X86Asm.Decode.Inverse` does.

**The normal form.** `normalise (L : Label → Option Int) (pc : Int) (i : Instr) : Instr` is the
instruction the decoder gives back for `i` encoded and resolved at `pc` with symbols at `L`:

  `encode i = .ok f → f.resolve L pc = .ok bs → decodeBytes bs = some (normalise L pc i)`

(the inverse theorem, milestone 19; tested now). It resolves each symbolic field as its fixup
does: a branch, `cbz`/`tbz` or `adr` target `sym + k` becomes `S + A - P`, an `adrp` target
(`sym + k` or `:pg_hi21:(sym + k)`) `Page(S + A) - Page(P)`, both in 64-bit arithmetic
(`RelocKind.value`), and `:lo12:(sym + k)` the low 12 bits of `S + A`. It applies only to an
instruction the encoder accepts and whose fixup resolves at `pc` under `L`: any other
instruction is returned unchanged, so normalising never turns a refused form (`and w0, w1,
#0x100000001`, an out-of-range constant expression, `tbz x0, #64`, an undefined or
out-of-range symbol) into a different, valid one. It makes canonical every choice the
encoding loses:

1. **Constant expressions** in a field that takes a constant (immediates, offsets, logical and
   move-wide immediates) are folded to the literal they evaluate to, in 64-bit arithmetic
   (`1 + 2` is `3`); the word holds only the value. A literal branch target is kept.
2. **`nop` is 64-bit.** `NOP` has a width in Kraken's AST and one word.
3. **`tbz`/`tbnz` of an X register below bit 32 is the 32-bit form** on the same register:
   `b5`, the word's width bit, is bit 5 of the bit number (GNU `as` encodes `tbz x0, #3` the
   same way).
4. **A logical immediate is its `w`-bit value**: a 32-bit one written negative (`-2`) becomes
   its value in `[0, 2^32)` (`0xfffffffe`); a 64-bit one is its `Int64` already.

Nothing else is lost: registers (`sp` and the zero register in their positions), shift and
extend types and amounts, widths, conditions, `nzcv`, bit numbers, immediates of `brk`/`udf`,
prefetch operations, indexing, and `ret`'s register (Kraken's `ret` is `RET x30` already) are
all distinct bit patterns.

**Tests** (`tests/A64DecodeTests.lean`, built by `lake build` and rerun with larger sweeps by
`lake test`): every known word of the encoder's tests decodes (after resolving its fixup under
several layouts) to `normalise` of its instruction; decode ∘ encode = normalise on 34533
generated instances of every class at both widths (15894 encode; the rest are refused), at and past every field's range, with
symbolic targets and `:lo12:` fields; every word the decoder accepts, over random words in
every class and uniformly random ones, encodes back to itself and is already normal; every
logical immediate field decodes exactly once per value (5334 at 64 bits, 1302 at 32); and a
sample of words outside the set, including each refused form above, is `none`.

## The program checker and branch relaxation (milestone 15, step 15.6)

```
AArch64Asm.check : Target → Program → Except (Array Error) CheckedProgram
AArch64Asm.print : CheckedProgram → (opts : PrintOptions := {}) → String
AArch64Asm.emit  : Target → Program → (opts : PrintOptions := {}) → Except (Array Error) String
```

`AArch64Asm.Layout` (section layout and branch relaxation) and `AArch64Asm.Interface` (the
checker), the counterpart of x86-64's `X86Asm.Interface`. A `Target` has the code model
(`codeModel`: `nonPic`, `pie`, `pic`) and the enabled features (`features`: `pauth`).

**Layout.** Offsets are per section *name*: GNU `as` concatenates the entries of a program with
the same name, so an entry starts where the last one of its name ended. An instruction is 4
bytes; bytes, data words and zero fill their size; an alignment to `2^k` pads from the section
offset to the next multiple of `2^k`, with either fill (`as` pads by the same amount, after data
too: black-box `as` 2.45.1 and 2.46); labels, `.loc`, CFI, comments and `.comm` take nothing
where they are, and the local common symbols are allocated at the end of `.bss`, each at its
alignment, in `Program.commOrder` (as `as` does, black box). `as` gives a section that holds an
instruction an alignment of at least 4 (black box), so with every instruction at a word offset
of its section, every instruction is at a word address.

**Branch relaxation.** GNU `as` does not relax branches: it rejects a conditional branch whose
target is out of range ("conditional branch out of range"). `check` therefore rewrites each
conditional branch to a local label of its own section name that does not reach (`b.cond`,
`cbz` and `cbnz` reach `[-2^20, 2^20 - 4]` bytes; `tbz` and `tbnz` `[-2^15, 2^15 - 4]`) as a
branch over an unconditional `b`, which reaches ±128 MiB:

| Instruction | Relaxed |
|---|---|
| `b.cc L` | `b.!cc #8; b L` |
| `b.al L`, `b.nv L` | `b L` (both always branch; never inverted, since `!al` is `nv`) |
| `cbz r, L` / `cbnz r, L` | `cbnz r, #8; b L` / `cbz r, #8; b L` |
| `tbz r, #n, L` / `tbnz r, #n, L` | `tbnz r, #n, #8; b L` / `tbz r, #n, #8; b L` |

The `#8` is relative to the instruction, in Kraken and in `as`. A branch *reaches*
(`Layout.Candidate.reaches`) when its distance is resolved, a multiple of 4 and in range. The
relaxation is a fixpoint: starting with nothing relaxed, each round lays the program out with
the relaxed branches at their new size (8 bytes; `b.al`/`b.nv` stay 4) and relaxes every
unrelaxed one that does not reach; it stops when a round relaxes nothing. A relaxed branch stays
relaxed (`Layout.step_keeps`), so there are at most as many rounds as branches plus one, the fuel
of the structural recursion `Layout.fixFlags`, and `Layout.relaxFlags_fixpoint` proves that when
it stops every unrelaxed branch reaches its target at the final layout, whatever alignment
padding did meanwhile (it can shrink when a branch before it grows, so a branch relaxed early
may be longer than needed; it is still correct). `Layout.invert_interp` is the condition's part
of the rewrite's meaning (Kraken's `CondCode.interp` of `c.invert` is the negation of `c`'s, for
`c` other than `al` and `nv`). `check` returns the relaxed program, so `print` and a later object
writer see exactly what was checked; `CheckedProgram` requires that the program needs no further
relaxation, and `CheckedProgram.condBranches_reach` says every conditional branch of a checked
program to a local label of its section name reaches it, with every instruction 4 bytes.

Relaxation inserts code, so it would move an address the program names by an offset rather than
a label. Where it does (a section name holding a relaxed branch that grows), `check` refuses
(`Error.relaxation`) a literal branch or `adr` displacement in that section name (`b #8` over a
relaxed branch would land on the `b` it becomes), and a label plus a nonzero addend into it, in
a branch, `adr`, `adrp`, `:lo12:` or a data word. Every label moves with its code, so every
other address keeps its meaning. A section where nothing grows keeps both. A symbol of a
literal size (`.atLabel (.bytes n)`) at a label of such a section name keeps its extent: `n`
bytes from its label ended at the end of some item in the program as given, and the relaxed
program gives the symbol the size from its label to that item's new end (`Layout.newExtent`,
applied by `Layout.expand`), so a function's size still covers its last instruction; a size
that ends inside an item, or past the section, is refused (use `untilLabel`).

**The checks.** `checkErrors` reports every error, in this order, the layout ones at the layout
after relaxation; positions are those of the program given to `check`:

1. the structural checker `Program.check`;
2. `checkInstr` on every instruction (encodable, its features enabled);
3. mapping-symbol names (`AArch64.nameErrors`);
4. layout: every instruction at a word offset of its section (`Error.instrOffset`), and every
   CFI directive but `.cfi_endproc` (`Error.cfiOffset`; `.cfi_startproc` included, since the
   advances are from it; `.cfi_endproc` only ends the FDE's address range, which is exact);
5. branch targets (`Error.branchTarget`, `Error.branchRange`, `Error.misalignedTarget`): a
   `b.cond`, `cbz`/`cbnz`, `tbz`/`tbnz` or `adr` to a label goes to a local label (not a global
   or weak symbol, against which `as` keeps a relocation) defined in a section of the same name;
   a branch (not `adr`) to a label of this program, resolved or relocated, goes to a multiple of
   4 in a section that holds an instruction (the encoding, or the linker, would drop the low
   bits); `adr` reaches `[-2^20, 2^20 - 1]` (it is not relaxed); a `b`/`bl` to a local label of
   its own section name reaches `[-2^27, 2^27 - 4]`, and so does the `b` a relaxed conditional
   branch becomes; that `b` also meets the `b`/`bl` rules of rule 7 (all reported at the
   conditional). A literal target (`b.eq #8`) is relative and range-checked by the encoder;
6. the relaxation rule above (`Error.relaxation`);
7. the reference rule of milestone 15, conservative until milestone 16's code models
   (`Error.reference`): an `adrp` target or `:lo12:` operand, and the symbol of an absolute or
   PC-relative data word, is a label defined in this program (not an undefined or common symbol:
   there is no GOT yet) that is not preemptible under the code model (under `pic`, no global or
   weak symbol of default visibility); under `pie` and `pic` an absolute data word has 8 bytes
   (`R_AARCH64_ABS32` cannot be relocated at load time) and is in a writable section (its
   dynamic relocation would otherwise be a text relocation, which PIE and PIC output never
   needs: PLAN.md, *Code models*); a scaled `:lo12:` access (`LDST16`, `LDST32`,
   `LDST64_ABS_LO12_NC`: a load, store or `prfm` of 2, 4 or 8 bytes) to `l + a` is at a multiple
   of its size at the final layout, in a section guaranteed that alignment (its largest
   `.align`, and 4 if it holds an instruction), since the linker refuses the relocation
   otherwise; from an allocated section, no `adrp`, `:lo12:` or data word names a label of a
   non-allocated one (it is not loaded); an `adrp` and a 4-byte data word have an addend in
   `[-2^31, 2^31)` (so that the page displacement and the 32-bit value fit, with the section
   limit and the small code model; black box: `as` rejects `.4byte .Lx+2^32`, absolute or
   relative, and `ld` rejects `adrp x0, .Lx+2^32` at `.Lx`); what GNU `as` folds without a
   relocation, a difference of labels and a word relative to itself to a label of its own
   section name (black box), names no weak symbol (a strong definition elsewhere would replace
   it, but the folded value keeps this one: use a local alias), no symbol the code model makes
   preemptible, and no label of a mergeable section (`ld` may merge and move its entries after
   `as` folded the distance: `"foobar"` and `"bar"` in `.rodata.str1.1` fold to 7, and `ld`
   puts them 3 apart); a `b`/`bl` may go to any symbol (the linker makes a PLT entry or veneer for one
   elsewhere), but not to a data symbol (`object`, `tlsObject`), a label of a non-executable
   section, or, from allocated code, a label of a non-allocated section (it is not loaded), and
   one that may go through the PLT (an undefined symbol, or one preemptible under the code
   model) has no addend (the linker would apply it to the PLT stub, as x86-64's `pltAddend`);
8. section size: an executable section is at most 127 MiB (`Error.sectionSize`), so that every
   branch within it reaches (PLAN.md, *Code models*), and every section, local commons in
   `.bss` included, is under `2^64` bytes (`Error.sectionOverflow`), so that every size and
   offset is representable in ELF64.

Alignment items in code are accepted at every `k` and with either fill: the padding is exact
either way, and an instruction after a small alignment is caught by rule 4.

The rules are tested in `tests/A64LayoutTests.lean` (each branch class at the edges of its range
and one word past, rounds where relaxing one branch moves another out of range, padding that
shrinks and grows, same-named sections, `b.al`/`b.nv`, the layout rules, mapping-symbol names
and the reference rule), and against GNU `as` by `tests/aarch64/layout.sh` (below).

## Testing on AArch64

PLAN.md, *Testing*, runs every test natively on each architecture's runner. Until the other
AArch64 harnesses exist (milestones 15–22), the arm job runs:

* the architecture-neutral steps: the build, the unit tests, the audits, the layering check,
  and the toy AArch64 object;
* the x86-64 tests that need no x86-64 machine:
  * `tests/cli-smoke.sh --no-native`: the CLI's exit codes, without the two checks that
    disassemble x86-64 objects;
  * `tests/json/run.py --no-native`: the schema and the decoder only;
  * `tests/json/run.py --no-exec`: the `as` text path, with Ubuntu's x86-64 cross binutils,
    without linking or running;
* `tests/aarch64/toolchain.sh`: the AArch64 toolchain itself, on a hand-written program;
* `tests/aarch64/printed.sh`: the AArch64 printer's output assembles (step "AArch64: printed
  programs assemble"). `lake exe a64-printed` prints the programs of
  `tests/A64ProgramTests.lean` (every instruction form `instrIssues` accepts, `retaa`/`retab`
  after `.arch_extension pauth`, data then explicit alignment in code, and a program with CFI,
  line information, comments, code alignment and every data-word shape); `as
  --fatal-warnings` must assemble each to an AArch64 object whose `.text` has exactly the
  expected size, with each of its labels at the offset the core's layout gives it and each
  of its bytes mapped as code or data (`$x`, `$d`) as the layout says. Locally it also runs with
  binutils 2.46 (`LXA_A64_EXTRA_AS`), so that every available version accepts the forms;
* `tests/aarch64/layout.sh`: the layout and the branch relaxation agree with `as` (step
  "AArch64: layout and relaxation agree with as"). `lake exe a64-layout` prints the checked,
  relaxed programs of `tests/A64LayoutTests.lean`; `as --fatal-warnings` must assemble each
  (it rejects a conditional branch out of range, so a missed relaxation fails), with every
  section of the size and every label at the offset that `Layout.finalLayout` gives the
  program as given, the layout the relaxation was chosen at, every symbol of a literal size at
  its size after relaxation, and every branch and `adr` that `as` resolves, as `objdump`
  decodes it, going where the program as given means (a relaxed conditional at `o` to `o + 8`
  and the `b` at `o + 4` to the target, computed from the program given to `check`, not from
  the rewrite; a rewrite to `#4` fails; the script states how many each fixture has, so a
  short list fails too); and `as` must
  reject, as out of range, each conditional branch and `adr` one word past its range, printed
  unrelaxed, so that the ranges are `as`'s. Also with `LXA_A64_EXTRA_AS` and each directory of
  `LXA_A64_EXTRA_BIN` (with that directory's `objdump`);
* `tests/aarch64/encoding-oracle.sh quick`: the encoding oracle (below). The nightly run runs it
  in large mode, with Ubuntu's AArch64 cross binutils on the x86-64 runner;
* `tests/aarch64/cli.sh`: the CLI's output assembles (step "AArch64: CLI output assembles").
  Every successful `--target=aarch64` case of `tests/json/cases.json` and every fixture of
  `tests/json/aarch64/cases.json` that `check` accepts is written by the CLI (the host build)
  and assembled with `as --fatal-warnings` (and `LXA_A64_EXTRA_AS`) to an AArch64 object; a
  case's `a64source` must start the source, its `a64relocs` must be the object's relocation
  types, and its `a64run` links the object with `gcc` and the given `-pie` or `-no-pie` and runs
  it (under `${LXA_EXEC:-}`) for its expected output: `valid/hello.json` prints `hello` as
  non-PIC and as PIE.
* `tests/aarch64/e2e.sh`: end to end (step "AArch64: end to end", step 15.9). The programs of
  `tests/aarch64/e2e/` are written by the CLI, non-PIC and with `--pie`, assembled with `as
  --fatal-warnings` (and with `LXA_A64_EXTRA_AS` and each directory of `LXA_A64_EXTRA_BIN`),
  linked with the C driver `e2e.c` by `gcc` with `-fno-PIE -no-pie` and `-fPIE -pie` (always
  explicit: Ubuntu's GCC builds PIE by default, the cross GCC does not; the executable's ELF
  type is checked) and run under `${LXA_EXEC:-}`, every assembler's objects in both modes; the
  driver checks every result against C's and the run must exit 0. Each object must have exactly
  its expected relocation types:
  * `sum.json`: a framed function (`stp x29, x30, [sp, #-32]!`, `mov x29, sp`, the callee-saved
    pair `x19`, `x20`), a loop of post-index `ldr` and `subs`/`b.ne`, a `bl` to the driver's C
    function `scale`, and a global counter through `adrp` and `ldr`/`str :lo12:`
    (`ADR_PREL_PG_HI21`, `LDST64_ABS_LO12_NC`, `CALL26`);
  * `bits.json`: logical immediates (64-bit, 32-bit, `0xfffffffe`), `ubfm`/`sbfm`/`bfm` (`ubfx`,
    `sbfx`, `bfi`, `lsl`, `asr`), `csel`/`csinc`, `madd`/`smulh`/`udiv`, `clz`/`rev`, on fixed and
    pseudo-random operands (no relocations);
  * `relax.json`: a `tbz` across 40 KiB and a `b.ne` and a `cbz` across 1.1 MiB of `.zero`, in
    the function, each either taken or falling through to a `b` over the zeros, so that both
    outcomes of every relaxed branch run. The printed source must have exactly those three
    branches relaxed (`tbnz w0, #0, #8; b .Ltbz`, …), and a near `cbnz` not, and in the
    assembled object (`objdump -d`) each relaxed branch's target must be out of the original
    branch's reach, so the relaxation was needed.

  Each run is bounded by `timeout` (`LXA_E2E_TIMEOUT` seconds, default 120). The operands are
  chosen so that likely mistakes change a result: sums that need the high word, a `madd` addend
  and a `csel` choice distinct from the other operands, and far-branch inputs whose low 32 bits
  are zero.

**The encoding oracle** (`tests/A64EncodingOracle.lean`, `lake exe a64-encoding-oracle`, driven
by `tests/aarch64/encoding-oracle.sh [quick|large] [SEED]`) compares the encoder with GNU
`as`, `ld` and `objdump` used as black boxes. Its generator is independent of the encoder: for
every encoding class above, it makes instructions at every operand boundary and on both sides
of it, systematically and at random from the seed. That includes every bitmask pattern (5334 at
64 bits and 1302 at 32, defined from element size, run and rotation, not from the encoder, in
hexadecimal and both decimal spellings: unsigned and negative, which are one spelling below
`2^31` at 32 bits and below `2^63` at 64, and are then emitted once; quick mode takes one
spelling per mask, in turn), every `(immr, imms)` at 32 bits (and at 64 in large mode), every
`tbz` bit, condition, prefetch operation and register-branch register, and literal
displacements at both ends of each branch field (`b`/`bl`, `b.cond`/`cbz`/`cbnz`,
`tbz`/`tbnz`): the last word in range, the word before it, and the first word out, either
way. Each sample is printed with Kraken's
printer and sorted by `checkInstr` (every feature on):

* **Accepted** samples are assembled (`as --fatal-warnings`, after `.arch_extension pauth`):
  - the word and the relocations must equal the encoder's fragment. Branch and `adr` targets
    at local labels are resolved at `as`'s addresses; `adrp` and `:lo12:` of a local label are
    a relocation against `.text`, as `as` leaves them;
  - `.text` must be exactly the accepted words: each label (a refused sample's too) at four
    bytes per accepted sample before it, and nothing after the last;
  - `readelf -rW`'s relocations must all parse (rows without a symbol too), as many as its
    section headers declare, each at an instance;
  - fully resolved, with the external symbols placed far, near, and at each field's ends (the
    last target in reach and the first out of it either way, and a misaligned branch target
    or `:lo12:` access), our fragment and `as`'s word with its relocations must give the same
    word. Whether a placement can resolve is computed independently, from AAELF64's field
    ranges and alignments (`expectResolves`): both sides must resolve where it says so, and
    both must fail where it does not. Every PC-relative kind's overflow, and every branch
    kind's and scaled `:lo12:` kind's misalignment, must be among the failures;
  - the instances with a fixup against an external symbol (not the others: local `adrp` and
    `:lo12:` fixups are resolved only in Lean, above) are linked by `ld`, with the symbols defined in their
    middle, and each linked word must equal our fragment resolved at the linked addresses. So
    are 47 far samples, linked only: branches, `adr`, `adrp` and `:lo12:` naming absolute
    symbols (`ld --defsym`, with `-Ttext` above 4 GiB) at the last word in reach either way and well inside
    (`b`/`bl` at ±128 MiB, `b.cond`/`cbz`/`cbnz`/`adr` at ±1 MiB, `tbz`/`tbnz` at ±32 KiB, `adrp`
    at the last page in reach either way (4 GiB back) and 3 GiB forward; each sample must be at
    its address and its symbol at its intended one, and every PC-relative kind must reach
    both ends, `:lo12:` with nontrivial low bits). This checks
    every instruction relocation kind's field, high bits included, against `ld`;
  - `objdump` of `as`'s object and of our words (written as `.inst 0x…`, so that `as` maps them
    as code, with our relocations as `.reloc`) must be the same, line by line. `objdump` prints
    the preferred aliases, so the comparison is between two `objdump` outputs, each word must
    disassemble to one known instruction (not a directive: `.inst`, `.word`), and neither output
    may hold any other.
* **Refused** samples: `as` must reject each one, or accept it as a documented refusal
  (`expectedRefusal`): a form GNU `as` assembles as another instruction (the list above), or
  one outside milestone 15 (literal loads, the relocation modifiers, TLS descriptors, integer
  expressions as branch targets, which Kraken reads as absolute and `as` as relative). Each
  refusal is checked against the sample's own operands (the offset, the immediate, the
  register width, the modifier), not the checker's error, so a checker that wrongly refuses a
  good form shows up; and the same rules, applied to every sample, keep these intentional
  negative samples refused (an accepted one fails). For each, `objdump` must show one of the
  expected mnemonics for `as`'s word, and for a modifier, a TLS descriptor call, a literal
  load or `:lo12:` with `lsl #12`, its relocation with its symbol and addend
  (`R_AARCH64_ADR_GOT_PAGE ext`, …). `as` must accept the modifier, literal-load and
  TLS-descriptor samples (it supports them), so a broken one is not taken for a rejection. A
  rejection is `as` exiting 1 with an `Error:` (or, being fatal, a `Warning:`) at a sample's
  line; any other exit status, or a message on another line, fails. Any other sample `as` accepts is a gap, and fails.
* **Feature-gated** forms (`retaa`, `retab`, both required to be present): `as` must reject
  them without `.arch_extension pauth`, and the checker without `pauth`.

* **The printer's rules**: `instrIssues` must accept every accepted sample.

* **The decoder** (step 15.4): every fully resolved word (ours, `as`'s with its relocations at
  each placement of the external symbols, and `ld`'s) must decode (`decodeBytes`) to
  `normalise` of the sample.

Integer `adrp` targets are not generated: GNU
`as` refuses them, and the printer's rules (step 15.2) do too. Further binutils versions run
in the same invocation when `LXA_A64_EXTRA_BIN` names their directories (tools under native
names, separated by spaces). Each directory must hold all six tools (`as`, `ld`, `objcopy`,
`nm`, `readelf`, `objdump`), and each run checks that every tool it finds on `PATH` is from
its directory; relative directories are taken from the caller's working directory. The tools
run in the C locale (`LC_ALL=C`), since their messages are parsed, and any tool that exits
nonzero fails the run. Decision D1: the checker refuses
the union of what every AArch64 binutils version rejects. The oracle is green with 2.45.1 (the
Arm GNU Toolchain, `aarch64-cross`) and 2.46 (Ubuntu 26.04's), quick and large, and the hosted
arm job runs it with Ubuntu 24.04's 2.42.

The steps named `AArch64: …` also run in the local merge gate on x86-64, with the cross tools
and QEMU user mode that `scripts/setup-aarch64-cross.sh` installs. The executables they run are
prefixed with `${LXA_EXEC:-}`. **The hosted arm job, on real hardware with Ubuntu's tools,
remains the authoritative check.** [`AARCH64-TOOLCHAIN.md`](AARCH64-TOOLCHAIN.md) gives the
conventions such steps follow, the pinned toolchain and QEMU, and the local gate.

## JSON on AArch64

The format is [`ASM.md`](ASM.md), "JSON", with `"target": "aarch64"`. This section is AArch64's
instruction codec (step 15.7 of milestone 15): the payloads of `{"instr": …}` items and of data
words. It covers the whole of Kraken's AArch64 AST (`Kraken.AArch64.Instr` and `ConstExpr`),
including the forms milestone 15's checker will refuse (literal loads, `BLR_tlsdesc`, the GOT
and TLS operators): those are valid JSON, refused by the checker until the milestones that
support them.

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
  | `sym m l` | `{"sym": "l", "modifier": "got"}`; modifiers `got`, `gottprel`, `tlsdesc`, `tprel` |
  | `before_current_instruction`, `after_current_instruction` | those strings |
  | `add a b`, `sub a b` | `["add", a, b]`, `["sub", a, b]` |
  | `pg_hi21 e`, `lo12 e`, `hi12 e` | `["pg_hi21", e]`, `["lo12", e]`, `["hi12", e]` |

  So `adrp x0, msg` has the target `["pg_hi21", {"label": "msg"}]`, `add x0, x0, :lo12:msg` the
  immediate `["lo12", {"label": "msg"}]`, and `adrp x0, :got:g` the target
  `["pg_hi21", {"sym": "g", "modifier": "got"}]`.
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
* **Literals** (`AddrOrLit`, for `LDR` and `LDRSW`): an address, `{"literal": "l"}` (a
  PC-relative load from the label) or `{"pool": const}` (a literal-pool value, `ldr x0, =v`).
* **Enumerations**: conditions `eq ne cs cc mi pl vs vc hi ls ge lt gt le al nv`; prefetch
  operations `pldl1keep` … `pstl3strm` (Kraken's names); BTI targets `c j jc`; PAC keys `a b`;
  the system register `tpidr_el0`; move-wide shifts 0, 16, 32 and 48 (32 and 48 at size 64
  only).

### Instructions

An instruction is an object whose `op` is the name of the Kraken `Operation` constructor. A
constructor that takes the width (`{w}`) has `size`, 32 or 64, required; the others have a fixed
width and no `size` (it is an unknown field there). The operands are named fields, under
Kraken's parameter names:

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
| `BLR BR RET` / `BLR_tlsdesc` | no (64) | `target` (register) / `sym` (a name), `target` |
| `CBZ CBNZ` / `TBZ TBNZ` | yes | `reg`, `target` / `reg`, `bit`, `target` |
| `RETA PACISP AUTISP` / `BTI` | no (64) | `key` / `targets` |
| `NOP` | yes | none |
| `PRFM` | no (64) | `prfop`, `addr` (address) |
| `MRS` | no (64) | `dst`, `sysreg` |
| `BRK UDF` | no (64) | `imm` (natural) |

The aliases are their base forms with fixed fields, as in Kraken: `mov x29, sp` is
`{"op": "ADD_e", "size": 64, "dst": "x29", "src1": "sp", "src2": {"imm": 0}}`, `cmp x0, #3` is
`SUBS_e` with `dst` `"xzr"`, `lsl x0, x1, #3` is `UBFM` with `immr` 61 and `imms` 60. Example:

```json
{"op": "STP", "size": 64, "src1": "x29", "src2": "x30",
 "dst": {"base": "sp", "imm": -16, "index": "pre"}}
```

is `stp x29, x30, [sp, #-16]!`. `tests/json/aarch64/valid/hello.json` is a complete function.

**Decoding** checks only what the types need: names, widths, register classes, integers in
range (`int64` constants in `[-2^63, 2^63)`, the extend and shift amounts in their enumerations,
the natural-number fields non-negative), no unknown fields. Immediate ranges, logical-immediate
patterns, alignment, index widths and everything else are the checker's. Errors are paths, as on
x86-64: `sections[0].items[0].instr(ADD_s).dst: "sp" is not a 64-bit general-purpose register
or xzr`. An unknown mnemonic other than letters, digits and underscores appears in
the path as a JSON string literal (`instr("MO\nV")`), so control characters are escaped.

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
operations (one per `Operation` constructor, with each one's fields and register classes);
edit the table and rerun the script rather than the schema. `tests/json/run.py` runs it with
`--check`, in every mode, so a hand edit of the branch, or a change to x86-64's `item` or
`section` (which the AArch64 copies follow) without regenerating, fails the test. The branch
says what JSON Schema can of the same format: the op names
and each one's fields, the register classes per position (fixed-width positions included), the
enumerations and integer ranges. It checks a move-wide shift against `size` (32 and 48 only at 64), but not a
register's width (the decoder does). A constant expression's schema (`a64Const`, and x86-64's
`const`, built the same way) has no `oneOf`: one schema per JSON type, with each operator
selecting its operands' schema by `if`/`then`, so each operand is validated once and no failed
alternative formats the rest of the expression into an error message. Validation time is then
linear in the nesting depth (`tests/json/run.py` checks 2000 levels in under 5 s). `tests/json/run.py` validates every AArch64 fixture against it (also in
`--no-native` mode, in the arm job) and the generated program `a64-all-instrs` (every
constructor, from `json-gen`); it also runs the CLI on every AArch64 fixture
(`--target=aarch64`) for the exit code its case gives (0, 3 or 4; see "The AArch64 backend of the CLI"). `lake test` runs the Lean
decoder on every fixture: the valid ones must decode and round trip, and each invalid one must
fail with exactly its expected message (`tests/json/aarch64/cases.json`).

## The feasibility theorems (milestone 14)

The library `AArch64Asm` holds, so far, the three AArch64 feasibility theorems of PLAN.md,
*Proofs*, against Kraken's AArch64 model (`Kraken.AArch64`, at the fork's `integration`; see
[`KRAKEN.md`](KRAKEN.md)). They mirror `X86Asm/Feasibility/` and import Kraken only, not
`VerifiedAsm`:

| Module | Theorems |
|---|---|
| `AArch64Asm.Feasibility.Frame` | `stp x29, x30, [sp, #-16]!; mov x29, sp; stp x19, x20, [sp, #-16]!; sub sp, sp, #N` / body / `add sp, sp, #N; ldp x19, x20, [sp], #16; ldp x29, x30, [sp], #16; ret`: `prologue_spec` (`AAPCS64.Call` to the frame invariant `FrameInv`, with the frame record at `x29`), `epilogue_spec` (to `AAPCS64.Ret`, returning to `x30`'s value on entry), `frame_correct` (any label-closed body preserving `FrameInv`), `incFn_correct` (a body through `x19` and a local slot) |
| `AArch64Asm.Feasibility.ConstPool` | `adrp xN, .LC0; ldr xN, [xN, :lo12:.LC0]` loads the pool entry's 64 bits under the resolved layout, for every `xN`, given that the entry's bytes are already in data memory (`s.dmem`) at its address (`constLoad_correct`; nothing here proves how the pool is populated); under the 4-byte layout from an 8-byte-aligned start the entry is 8-byte aligned (`constLoad_LC0_aligned`) |
| `AArch64Asm.Feasibility.JumpTable` | `adr x1, .LJT; ldrsw x0, [x1, x0, lsl #2]; add x0, x1, x0; br x0` over `.word .Lcase - .LJT` entries reaches the indexed case, at a 4-byte-aligned address, under an `InstrAligned` layout and when the selected entry fits a signed 32-bit word, given that the table's entries are already in data memory at `.LJT` (`TableImage`) and `x0` holds an in-bounds index (`dispatch_correct`, `switch3_dispatch`; nothing here proves how the table is populated) |
| `AArch64Asm.Feasibility.Seq` | sequencing: `program_append`, `addrOf_take`, `addrOf_drop`, `Eventually.lift_left`/`_right` (the AArch64 copy of `X86Asm/Feasibility/Seq.lean`) |

Encodability conditions: the frame theorems assume the 12-bit `sub`/`add` immediate
(`N < 2^12`) and the constant-pool theorems leave the `adrp` range and the `:lo12:` scaling
out; the proofs need none of them, and the encoder will enforce them. `dispatch_correct`
takes two range hypotheses, on unbounded (non-wrapping) offsets: that `.LJT` is within the
±1 MiB of `adr`, which the proof does not use, and that the selected entry's offset fits in a
signed 32-bit word, which it does use, since `ldrsw` sign-extends the stored word. GNU `as`
does not refuse a `.word` label difference outside that range (it stores the low 32 bits), so
the entries' signed range is for the AArch64 checker or encoder to enforce. The stepping workarounds and layout gaps the proofs found are
Kraken's AArch64 feasibility gaps A1–A5 ([`KRAKEN.md`](KRAKEN.md), "Kraken gaps found by the
AArch64 feasibility proofs (milestone 14)"). The floating-point form of the pool load
(`ldr dN`) waits on the SIMD and FP registers of milestone 18.

## The gaps

Everything else is still x86-64-only. STATUS.md, "Gaps: what is x86-64-only", lists each item
with the AArch64 milestone that covers it. In outline:

* the encoder's inverse theorem (milestone 19);
* relocation kinds, code models with their lowering and range theorems, the link model's
  AArch64 instance, ELF hygiene and the data and link oracles (milestone 16; TLS in 20);
* AAPCS64 frames, CFI, the classifier and varargs (milestone 17, integer part; floating point
  and HFAs in milestone 18);
* the building blocks (milestones 18 and 19), atomics and TLS (20), the dynamic stack, BTI,
  PAC and the stack protector with the property note (21), and the peephole rules and direct
  ELF output with the mapping symbols (22).
