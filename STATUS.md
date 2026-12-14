# STATUS

## Toolchain

`leanprover/lean4:v4.37.0-rc2`

## Binutils

- **The runner's `as` is the authority.** CI runs each harness with the `ubuntu-latest`
  runner's binutils (PLAN.md), now GNU binutils 2.46. Its `as` decides which forms exist:
  the checker refuses the union of what 2.41 (the previous runner's, and the local system's)
  and 2.46 reject. No form is accepted by 2.46 alone, so this is 2.46's rule.
- **What changed from 2.41** (black-box probes of both versions, about 39k cases): 2.46 accepts
  the PC-relative TLS modifiers only in their psABI forms, `movq`/`addq sym@gottpoff(%rip), %r64`
  and `leaq sym@tlsgd(%rip), %rdi` (or `@tlsld`); the encoder (`Encode.tlsForm`, in
  `encodeChecks`) and `Program.check` (`modifierInstr`) refuse every other use, and the
  encoding oracle checks 2.46's rejections (`unencodable246`). 2.46 also gives
  `pushq sym@GOTPCREL(%rip)` `R_X86_64_GOTPCRELX` instead of `R_X86_64_GOTPCREL`: the encoder
  refuses that form (unsupported; no emitter produces it). Everything else assembles to the
  same bytes, relocations and DWARF (built with `--enable-compressed-debug-sections=none`, as
  Ubuntu's is).
- **The local gate** runs every CI step with a 2.46 build (`as --version` pinned), then the
  binutils-dependent steps again with the system 2.41 (data, encoding and link oracles, direct
  ELF output, displacement sweep); both passes must be green. When the runner's binutils moves,
  rerun the probes against the new version before trusting it.

## Milestones complete

- 1 (skeleton, CI, CLI stub, Kraken dependency, the indirect-branch `*` fix on the fork)
- 3 (encoder, decoder, checker and the GNU `as` encoding oracle; completed by scalar SSE, below)

## Available

- **Milestone 13 (in progress): the AArch64 harness and local gate** (branch `m13-arm`; step
  13.9 of the milestone-13 plan; `docs/AARCH64-TOOLCHAIN.md`):
  - **The arm job** (`ubuntu-24.04-arm`) now does more than build, test and audit. Four new
    steps whose names start with `AArch64: ` run there natively, and in the local gate on
    x86-64 with cross tools and QEMU user mode:
    - `AArch64: CLI exit codes` runs `tests/cli-smoke.sh --no-native`: everything except the
      two checks that disassemble x86-64 objects.
    - `AArch64: JSON schema and decoder` runs `tests/json/run.py --no-native`: the schema, the
      CLI's exit codes and stderr on every case, no output on failure, and deterministic source
      and objects. Nothing x86-64 is run.
    - `AArch64: JSON text path with x86-64 binutils` runs `tests/json/run.py --no-exec`:
      everything but linking and running, with Ubuntu's `binutils-x86-64-linux-gnu` linked
      under the native names into `$LXA_X86_BIN`.
    - `AArch64: toolchain` runs `tests/aarch64/toolchain.sh`, which preprocesses, assembles,
      links (default, `-pie` and `-static`) and runs `tests/aarch64/toolchain.S`, a
      hand-written program. It also checks the relocations, the AAELF64 mapping symbols, the
      disassembly and the unwind rows. Every program it runs is prefixed with `${LXA_EXEC:-}`.

    The layering check was already in the arm job (13.7). The job also gained steps that
    install jsonschema and the x86-64 binutils.
  - **`scripts/setup-aarch64-cross.sh DIR`** installs, for x86-64 Linux, without root:
    - the Arm GNU Toolchain 15.2.Rel1, x86_64-hosted, for `aarch64-none-linux-gnu` (GCC
      15.2.1, binutils 2.45.1, glibc 2.42 sysroot);
    - QEMU 11.1.4 `aarch64-linux-user`, built from source with `--disable-download`.

    Each download is pinned by sha256 and checked against what its site publishes: Arm's
    `.sha256asc`; QEMU's `.sig`, against the release key the QEMU download page names, since
    QEMU publishes no checksum file; the GitHub digest for ninja; PyPI's digests for
    setuptools and wheel, which QEMU's configure needs and Python 3.12 lacks. The script also
    writes wrappers under the native names (`DIR/wrap`), the `aarch64-linux-gnu-*` names
    (`DIR/bin`), and `DIR/env.sh` (`SYSROOT`, `LXA_EXEC`). A rerun reuses a component only when
    the pins recorded in it (`.lxa-pins`) are the script's; it refuses any other installation.
    It also refuses a DIR containing whitespace, and a Python older than 3.10 when QEMU is to be
    built. It was run on the development box
    into `lxa-scratch/aarch64-cross`; the box had glib 2.82 but no ninja, which the script's
    ninja step supplied.
  - **The local gate** has a separate `localci-arm.sh`, outside the repository. It runs only
    the arm job's `AArch64: …` steps, with the cross wrappers first on PATH and
    `LXA_EXEC="qemu-aarch64 -L $SYSROOT"`. It skips the Lean-neutral steps, which `localci.sh`
    ran natively on the same commit; it checks this against that script's log. Its log says that
    the hosted arm job remains authoritative.
  - **Not checked locally:** the arm runner's own tools. That runner has Ubuntu 24.04's GCC
    13, binutils 2.42 and glibc 2.39, and binutils 2.42 for the x86-64 text path; the local
    gate uses GCC 15.2 and binutils 2.45.1 cross, and x86-64 binutils 2.46. The first hosted
    run is the real check.

- **Milestone 13 (in progress): the ELF core** (branch `m13-elf`; step 13.5 of the
  milestone-13 plan, on top of 13.3):
  - **Moved to `VerifiedAsm`:** `VerifiedAsm.Elf.Format` (was `X86Asm.Elf.Format`: section,
    symbol, `RELA` and string-table serialisation, `header`/`serialize`, now taking
    `e_machine`); `VerifiedAsm.Elf.Dwarf` (was `X86Asm.Elf.Dwarf`: `.eh_frame`, the line
    program, the compilation unit), over a `CfiConvention` (code and data alignment factors,
    return-address column, the CIE's initial instructions, the FDE's PC-relative relocation
    type) and `DebugRelocs` (the 32- and 64-bit absolute types); new
    `VerifiedAsm.Elf.Object`: `ElfArch` (`machine`, `debugRelocs`, `cfi`), `symType`, `visOf`,
    `secFlags`, `allocCommons` and `writeObject`, the section table, symbol table, string
    tables and line and CFI sections around an architecture's assembled sections (`Assembly`),
    taken out of `Program.encodeObject`. The x86-64 parameters (`emX86_64`, the `R_X86_64_*`
    numbers, `cfi`, `debugRelocs`, `elfArch`) are in the new `X86Asm.Elf.Arch`. Staying
    x86-64 (`X86Asm.Elf.Object`): `encodeAs`, the layout fixpoint and branch relaxation, the
    `as`-compatibility refusals, `assemble`, the relocation kinds and targets
    (`RelocKind.elfType`, PLT32, section-symbol choice), `codePad` and the CET note.
  - **Another machine:** `tests/ToyArch.lean` writes an AArch64 object through `writeObject`
    alone (`EM_AARCH64`, `R_AARCH64_CALL26`/`ABS64`/`ABS32`/`PREL32`, return address `x30`,
    `DW_CFA_def_cfa sp, 0`, from the Arm ABI; code alignment 4 and data alignment -8, an
    assembler's convention, GNU `as`'s, which the toy adopts), laid out by hand; the CI step
    "Generic ELF writer on AArch64" (`tests/elf/toy.sh`, exe `toy-elf`) checks that `readelf -a`
    and `--debug-dump=frames,info,line,aranges` read it without warnings, with those
    relocations and that CIE (2.46 and 2.41), and with `--debug-dump=frames-interp` and `-s`
    its unwind rows through the epilogue (at `ret`, the CFA `sp + 0` and `x29`/`x30`
    restored, as AArch64 `as` makes them from the same directives) and the mapping symbol
    `$x` at `.text`'s start, supplied by hand through `keepLabels`.
  - **CFI the convention cannot encode is refused:** `VerifiedAsm.Elf.ehFrame`, and so
    `writeObject`, returns an error, through `VerifiedAsm.Elf.fdeIssue`, for a procedure
    whose size does not fit the FDE's address range, a signed 4-byte value under the CIE's
    `DW_EH_PE_sdata4` (from `2 ^ 31` bytes, which read as negative; `2 ^ 32` was written as
    0), or that ends before it starts, a directive whose distance from its
    procedure's start is not a multiple of the code alignment factor, one before the
    directive preceding it or after the procedure's end, or a factored offset (`.cfi_offset`,
    negative `def_cfa`/`def_cfa_offset`) that is not a multiple of the data alignment factor,
    instead of encoding it wrong (`tests/ToyArch.lean` checks each on AArch64);
    `ehFrameUnchecked` is the raw encoder, for CFI already validated. On x86-64 the checker
    already requires those offsets to be multiples of 8 and the code alignment factor is 1,
    so the output of every program in the golden corpus is unchanged (byte-identical to
    `7fc52d3`'s). A program the checker accepts can still be refused for its size: one with
    `2 ^ 31` bytes or more between a `.cfi_startproc` and its `.cfi_endproc` (a `.zero (2 ^
    32)` inside a procedure, say, which the checker allows, `.zero` counts being below
    `2 ^ 63`), for which the old writer wrote the range modulo `2 ^ 32` (0 for `2 ^ 32`), is
    now an error from `Program.encodeObject`. A program that does not pass the checker can be
    refused for its CFI too: a direct
    `Program.encodeObject` call on one with, say, `.cfi_def_cfa_offset -9`, which `main`
    encoded as `DW_CFA_def_cfa_offset_sf 2`, that is `-16` (Lean's `Int` division rounds
    `-9 / -8` to 2; GNU `as` writes `-8`), is now refused. The toy's `cfiOffsetAlign` is now
    8, the toy's data alignment factor, not 4.
  - **Relocation targets and notes:** the undefined symbols include names only the layout's
    relocations target, after the names items refer to, in relocation order, and a declared
    weak symbol that only a relocation targets is kept; the machine's note sections are
    indexed at their positions, as is `.note.GNU-stack`, so a relocation against one gets
    its section symbol. A relocation may target any section the writer lists but the `.rela`
    sections, `.symtab` and `.strtab` (and `.shstrtab`); against those, or a section not in
    the object, `writeObject` returns an error naming the section. The toy object checks the
    names and the note with `readelf` (`h`, undeclared; `w`, declared weak; `.note.toy`), and
    `tests/ToyArch.lean` the section targets. None of this changes the output of a program
    `main` wrote: such relocations used to fail.
  - **Section names are distinct:** `writeObject` refuses an object in which two sections,
    program, note or generated (a `.rela` section, `.note.GNU-stack`, the debug sections,
    `.symtab`, `.strtab`, `.shstrtab`), share a name, before it assigns indices (a note named
    `.text` used to take over `f`'s section, `.rela.text`'s `sh_info` and the FDE's
    relocation). `tests/ToyArch.lean` checks notes named `.text`, `.rela.data`, `.symtab`
    and `.note.GNU-stack`, and two notes of one name.
  - **A declared GOT symbol is reused:** when the program declares the machine's GOT symbol
    (`_GLOBAL_OFFSET_TABLE_` on x86-64), its declaration is the symbol (kept, if weak, as
    referenced), not followed by a second, undefined global entry. `tests/ToyArch.lean`
    reads the toy object's symbol table to check it, undeclared, declared global and declared
    weak; the golden corpus, x86-64's `_GLOBAL_OFFSET_TABLE_` uses included, is unchanged.
  - **Merged with `main` `3cf9089`** (relative CFI and comment items, #42; the Kraken pin and
    float-library rename, #54). #42's `.eh_frame` changes, made in `X86Asm.Elf.Dwarf`, are
    ported to `VerifiedAsm.Elf.Dwarf` over the generic `CfiConvention`: `cfaOp`, `cfaOps`,
    `cie`, `cieState` and `Fde.resolve` take the convention, and the CFA offset the relative
    directives are resolved from is derived from the CIE's initial instructions
    (`CfiConvention.initialState`/`initialCfaOffset`, by `Cfi.step` from offset 0), not a
    second constant: `writeObject` refuses a convention whose offset is not the
    architecture's `Arch.cfiInitialCfaOffset` (the checker's), and for x86-64
    `initialCfaOffset_eq` proves them equal (8). `fdeIssue` checks the resolved directives.
    The toy's `cfiInitialCfaOffset` is 0 (AArch64's `DW_CFA_def_cfa sp, 0`), and its
    relative-CFI guards are restated for it (offset 0, alignment 8); `tests/ToyArch.lean`
    also checks that relative directives give the same `.eh_frame` as their absolute forms,
    that `fdeIssue` sees the resolved offset, and the mismatch refusal. #42's comment
    handling is in x86-64's assembler (`shape`, `jumpTableEntries`, `assemble`), merged as
    is; the generic writer reads only labels and the items' references, so comments are
    nothing to it. After the merge the golden corpus (2468 hashed files and 368 CLI runs'
    stderr, same stage) is byte-identical to `3cf9089`'s, and `tests/comment-probe.sh quick`
    finds no differences (103 programs, 394 sources); the statement and audit counts below
    are against `7fc52d3`, before the merge.
  - **Merged with `main` `cf0ae28`** (printing options and the assembler's alignment fill,
    #51; scalar SSE stepping lemmas, #49). #51's fill (`asCodeFill`, the data-came-last state
    per section, `Item.align k fill`) is in x86-64's assembler (`assemble`, `shape`, in
    `X86Asm.Elf.Object`), which lays out the section bytes and stayed x86-64's in 13.5; the
    generic writer receives the bytes and fills nothing, so it needs no fill hook (an
    `ElfArch` code-fill function would be unused). The toy's one `.align` is
    `.align 3 .explicit`. After the merge the golden corpus (2942 hashed files, 408 CLI runs) is byte-identical to `cf0ae28`'s
    (same stage) and `tests/elf/asfill.sh` passes (2341 sections, 0 differences).
  - **Merged with `main` `92f433a`** (13.4, the JSON codec into `VerifiedAsm`, #47): both
    sides kept in `VerifiedAsm.lean`'s imports and documentation and in `tests/ToyArch.lean`
    (the toy's JSON codec, then its ELF object); no code of either touches the other's.
  - **Merged with `main` `3ae5057`** (inline-asm templates, #55): both sides' Lake targets,
    CI steps and audit targets kept (`toy-elf`/`ToyElf` and the inline-asm ones); only
    STATUS.md conflicted.
  - **Line rows in address order:** `writeObject` refuses a section whose line rows
    (`Assembly.rows`) are not in nondecreasing address order, or one past the section's end,
    instead of passing them on: the line program only advances (`advanceRow` clamped a step
    back to 0, shifting every later row and the end of the sequence). It refuses rather than
    sorts, since rows out of order mean the assembler is wrong; x86-64's assembler emits them
    in program order, so its output is unchanged (golden byte-identical to `5982692`'s).
    `tests/ToyArch.lean` checks both refusals.
  - **The layout is checked before it is used:** `writeObject` starts with
    `Assembly.issue`, which checks every index and range the backend's `Assembly` holds and
    refuses, with a message, any that is out of bounds: one `data`/`sizes`/`aligns`/`relocs`
    entry per section, contents matching sizes (none for `@nobits`), power-of-2 alignments;
    relocations of a type whose width the machine gives (new `ElfArch.relocWidth`; x86-64's
    agrees with `RelocKind.bytes`, `relocWidth_elfType`), in offset order, within their
    section's contents and not in a `@nobits` one; labels in a section and at most at its end,
    kept labels with a place; line rows in a section (and in order, within it); FDEs in a
    program section with `start ≤ stop ≤` its size; symbols defined at a label with a place,
    `untilLabel` sizes ending in the same section, not before the symbol; local common
    symbols within `bss`; notes without `link`/`info`. The generic writer (`VerifiedAsm/Elf`)
    has no `!` lookup left: what remains reads only checked indices, with total `?`/`getD`
    lookups. `tests/ToyArch.lean` checks each refusal (an FDE `0..24` in a 20-byte `.text`, a
    row in section 7 among them); golden is byte-identical to `3ae5057`'s.
  - **Every value in a fixed-width or enumerated field is checked:** besides indices and
    ranges, `Assembly.issue` requires line rows to name a file of the program
    (`1 ≤ file ≤ files.length`), relocation types to fit `r_info`'s 32 bits and addends
    `r_addend`'s signed 64, sizes and entry sizes to fit 64 bits, symbol sizes `st_size`,
    common alignments to be powers of 2 (a local common symbol at a multiple of its alignment,
    in a `bss` aligned at least as much), and notes a power-of-2 alignment, a 32-bit type and,
    for `SHT_NOTE`, contents that are well-formed note entries at that alignment (4 or 8,
    `noteIssue`). `ElfArch.issue` requires `e_machine` to fit 2 bytes and the debug and
    `.eh_frame` relocation types to have the fields' widths (`abs32`/`pcrel32` 4, `abs64` 8).
    `CfiConvention.issue` (in `fdeIssue`, so `ehFrame` too) requires nonzero code and data
    alignment factors, a return address column below 256 (a byte in a version 1 CIE), and
    initial instructions without `startproc`/`endproc` or an unmatched `restore_state`;
    `fdeIssue` tracks the remember/restore depth over the resolved directives and refuses a
    `restore_state` at depth 0, and a `startproc`/`endproc` among a procedure's directives.
    The CIE's augmentation (`"zR"`) and pointer encoding (`0x1b`) are constants of the
    writer, and register numbers and CFA offsets are LEB128, so neither needs a check. The
    generated sections must fit DWARF's 32-bit format (below 4 GiB), the symbol count and
    `.strtab` `r_info`'s and `st_name`'s 4 bytes, and the section names `sh_name`'s. Each
    refusal has a toy guard, except those three size limits (a 4 GiB test is not practical);
    golden is byte-identical to `3ae5057`'s.
  - **Both CI jobs** run `tests/elf/toy.sh` (step "Generic ELF writer on AArch64"), the arm
    job with its native `readelf`, as PLAN.md asks of architecture-neutral tests.
  - **Gaps:** the line program keeps x86-64's choices (minimum instruction length 1 and `as`'s
    opcode choice on x86-64), valid DWARF for AArch64 but not checked against AArch64 `as`;
    `e_flags` is 0 and relocations are the standard `Elf64_Rela` (so not, for instance,
    little-endian MIPS64, whose `r_info` is a 4-byte symbol index, a 1-byte `r_ssym` and three
    1-byte types); mapping symbols (`$x`/`$d`, milestone 22)
    are not generated; the machine's notes are given
    to `writeObject` as sections (the property-note spec waits for milestone 21).
  - **Checked unchanged in meaning** against the merged baseline `7fc52d3` (main, which this
    branch merges), with the review fixes: the statement dump (2828 library, 6 `Main`, 243
    test theorems at `7fc52d3`) is hash-for-hash the baseline's, with `--rename
    VerifiedAsm.Elf.S=X86Asm.Elf.S` for the ten moved types `S` (`DebugSection`, `Fde`,
    `Rela`, `Reloc`, `Row`, `Section`, `Sequence`, `StrTab`, `Sym`, `Target`; their 33
    generated theorems keep their hashes under the new names), plus 12 new generated theorems
    (`mk.inj`, `mk.injEq`, `mk.sizeOf_spec` of `Assembly`, `CfiConvention`, `DebugRelocs`,
    `ElfArch`): 2840 library theorems; the audit has 0 problems, with 127 more library
    declarations (20210, from 20083: 337 moved from `X86Asm.Elf` to `VerifiedAsm.Elf` under
    the same names; 147 new: the four structures and their generated declarations,
    `allocCommons`, `secFlags`, `writeObject`, `ehFrameUnchecked` (the old `ehFrame`'s body;
    `ehFrame`, moved, now returns `Except`), `factoredOffset`, `fdeIssue` and their compiler
    auxiliaries, the `Inhabited`/`Repr` instances, `X86Asm.Elf.{emX86_64, cfi, debugRelocs,
    elfArch}`, 3 renumbered `encodeObject` auxiliaries and `Target`'s private `Hashable`
    auxiliary under its new namespace; 20 gone: `X86Asm.Elf.dataAlign`, now a
    `CfiConvention` field, 14 `encodeObject` auxiliaries that moved into `writeObject`, the
    three of `ehFrame` now `ehFrameUnchecked`'s, one of `debugLine`, and the old `Hashable`
    auxiliary) and 27 more in `ToyArch` and the new `ToyElf` (36, from 9); the golden corpus
    (2456 hashed files and 350 CLI runs' stderr) is byte-identical; the unit tests', CLI smoke test's and JSON test's output is identical;
    `tests/link-mutations.py` caught all 17 mutations (checked against `383dcc4`; the review
    fixes do not touch the files it mutates).
- **Inline-asm templates** (branch `inline-asm-48`, issue #48; `docs/ASM.md`, "Inline
  assembly"). `X86Asm.InlineAsm.parseTemplate template clobbers features` (pure and total)
  reads a GNU extended inline-asm template after operand substitution into checked `Item.instr`
  items, or refuses it with a structured diagnostic (`InlineAsm.Error`: line, column, statement,
  `Refusal`): directives, label definitions, local-label references, prefixes and
  pseudo-prefixes the printer does not write, instructions Kraken lacks, strings, character
  constants, unsupported characters and numbers, missing size suffixes the operands do not
  determine, and instructions the checker refuses. `#` and `/* */` comments are stripped as GNU
  `as` does for x86-64; `;` and newlines separate statements; `lock;`/`rep;` apply to the next
  statement. Each statement is read by `X86Asm.Att.parseInstr`, a pure AT&T parser with its own
  lexer for exactly the printer's language (its mnemonic table is the printer's output on
  samples of every operation; a candidate is accepted only if it prints back to the statement)
  plus relaxations `as` assembles identically (case, prefix order and a redundant `addr32`,
  omitted size suffixes and extra ones where `as` 2.46 takes them, condition code and Intel
  aliases, `xchg` order, implicit shift count, `0(…)`, omitted scale, signed zero); a
  standalone `lock;`/`rep;` folds only when the bytes and relocations stay the same, and a
  standalone `data16` or `addr32` never (`foldedPrefix`). Evidence
  (not a theorem): every encoding-oracle instance (28,234 quick, 1,395,407 large) prints and
  parses back exactly; all 299,658 instruction lines of the golden corpus reparse and reprint
  identically; the corpus agrees with Kraken's parser where both accept (up to three listed
  gaps of Kraken's parser). `checkClobbers items outputs clobbers` checks the writes (GCC
  register names at every width, `cc`/`flags`, `memory` for every store, `redzone` for stores
  exactly in `[%rsp-128, %rsp)`, and for every store of a block that names `%rsp` or `%rbp`; `%rsp`
  never; DF restored after `std`) against a syntactic write set (`InlineAsm.effects`),
  validated under Kraken's semantics in `lake test`, not proved. `tests/inline-asm/run.py`
  (CI): 178 accepted corpus templates assemble with `as` 2.46 to the same bytes and relocations
  as their printed items, 82 refusals have their expected kinds. CLI hook:
  `lean-verified-asm inline-asm [--clobbers …] [--output REG]… TEMPLATE` (JSON; exit 4 on a
  refusal). Kraken gaps IA1 and IA9 in `docs/KRAKEN.md`.
- **Milestone 13 (in progress): the JSON codec** (branch `m13-json`; step 13.4 of the
  milestone-13 plan, on top of 13.3):
  - **Moved to `VerifiedAsm`:** `VerifiedAsm.Json.Program`, the program format over any `Arch`
    with an instruction codec: `JsonFmt.Codec A` (the `"arch"` value, `encInstr`/`decInstr`,
    `encConst`/`decConst`), the section, item, symbol and definition codecs, the version check,
    `maxNesting`/`textDepth`, and `Program.encodeJson`, `Program.decodeJsonRaw A`,
    `Program.decodeJson A`, `Program.encodeJsonString`, `Program.decodeJsonString A` (named
    apart from the x86-64 functions, so that `Program.toJson p` stays unambiguous with both
    namespaces open; `tests/JsonTests.lean` checks it); `VerifiedAsm.Json.RoundTrip`, the
    round trip `VerifiedAsm.Program.decodeJson_encodeJson` for
    every `JsonFmt.LawfulCodec A`. Staying x86-64: the instruction and operand codecs
    (`X86Asm.Json.X86`, `RoundTripX86`); `X86Asm.JsonFmt.codec`/`lawfulCodec`, the instances
    over them; `X86Asm.Program.toJson`/`fromJsonRaw`/`fromJson`/`toJsonString`/
    `fromJsonString`, the core's functions at `x86_64`; and `X86Asm.JsonFmt.fromJson_toJson`,
    with its statement unchanged. `tests/ToyArch.lean` writes and reads the toy's programs
    through a string codec and proves their round trip. The format name stays
    `lean-x86-64-asm` (version 1) until 13.8.
  - **Checked unchanged in meaning** against `7fc52d3` (main): the statement dump (2828
    library, 6 `Main`, 231 test theorems all matched) is hash-for-hash the baseline's under `--rename`
    of the 35 moved `JsonFmt` names, apart from `decItem_enc` and `decSection_enc`, now over
    any lawful codec; new are the core round trip, the two `LawfulCodec` fields and the x86-64
    instance (and, in `ToyArch`, its round trip and instance). The audit has 0 problems, with
    40 more library declarations (20123: `Codec`, `LawfulCodec` and their generated
    declarations, the core `Program.encodeJson`/`decodeJson`… functions, the two instances,
    private match lemmas of the generic proofs; less 3 equation lemmas of the x86-64
    wrappers) and 6 more in `ToyArch`; the golden corpus (2456 hashed files, the FMA
    fixture's among them, and the CLI's stderr) and `json-gen`'s JSON are byte-identical; the
    unit tests', CLI smoke test's and JSON test's output is identical. The x86-64 wrappers
    unfold as on main (`fromJson` to `fromJsonRaw`; the text functions to
    `toJson`/`fromJson`), which `tests/JsonTests.lean` checks.

- **Milestone 13 (in progress): `--target` and JSON format version 2** (branch `m13-target`;
  step 13.8 of the milestone-13 plan):
  - **Core driver:** `VerifiedAsm.Cli` (the option parser for every target: `TargetSpec`
    with a target's own options and feature names, `Options`, `parse targets reserved args`
    returning `.run` or `.reserved`) and `VerifiedAsm.Driver` (`Backend`, extending
    `TargetSpec` with `run : Options → compDir → Json → Except Refusal Output` and an optional
    `inline-asm` subcommand; `Driver.run backends reserved args`: the input, the JSON header,
    the target checks, the output and the exit codes). `X86Asm.backend` (`X86Asm.Driver`) is
    x86-64's: decode, `check`, `peephole`, `print`/`encodeObject`, and `inline-asm`.
    `Main.lean` is `Driver.main [X86Asm.backend] ["aarch64"]`.
  - **`--target=` is required** (exit 1 without it, also for `inline-asm`); `aarch64` is
    reserved (exit 2); an unknown target, or `--cet` with a target other than `x86_64`, is
    exit 1. A program's `"target"`: `"aarch64"` exit 2; unknown, missing, or another backend's
    than `--target`'s exit 3 (the last only with a second backend: `tests/JsonTests.lean` runs
    the driver with a toy one).
  - **JSON version 2:** `{"format": "lean-verified-asm", "version": 2, "target": "x86_64", …}`
    (`JsonFmt.Codec.target`, was `arch`; `JsonFmt.header` reads the three fields alone).
    Version 1 (`"format": "lean-x86-64-asm"`) is refused with its own message (exit 3),
    naming `scripts/json-v1-to-v2.py`, which converted the fixtures: it decides with Python's
    `json` (what Lean's parser reads: no duplicate keys, Lean's nesting and exponent limits; a
    root object, decoded `format`, an exact `version` of 1, an `arch` and no `target`),
    rewrites the three fields in the text when that decodes to exactly the expected object
    (else re-serialises), and replaces the file atomically; `--self-test` runs in
    `tests/json/run.py`. Six fixtures the version-1 decoder could not read either were
    converted by hand (listed in the script). Schema version 2. Fixtures: `version2.json` is
    now `version3.json`, `wrong_arch.json` is `target_aarch64.json`, and new are
    `version1.json`, `missing_target.json`, `target_unknown.json` and `target_mismatch.json`.
    `run.py`, `golden.sh` (both: `--target=x86_64` first unless the flags name a target),
    `cli-smoke.sh` and `comment-probe` pass the target.
  - **Checked unchanged in meaning** against `3ae5057` (main), with the fixtures converted:
    the golden corpus's 3104 `.s` and `.o` files are byte-identical (same stage directory);
    the statement dump (libraries, `Main`, every test module) matches hash for hash, apart from
    `Program.toJson_eq` and `Program.fromJsonRaw_eq` (they state the bodies, whose header
    fields changed), the generated structure lemmas of the CLI's option types (moved to
    `VerifiedAsm.Cli`, `X86Asm.Cli.Options.emit` now of the core's `Emit`) and `Main`'s six
    `ExitCode` lemmas (now `VerifiedAsm.Driver.ExitCode`'s); `fromJson_toJson` and
    `decodeJson_encodeJson` are unchanged. The audit has 0 problems (22422 library
    declarations, 193 more: the driver, the parser and their generated declarations). The
    CLI's stderr is identical for every case, apart from the intended messages: the usage
    text, the version and target messages of the renamed and new fixtures, and an offset in
    `not_json.json`'s parse error (the converted header is 4 bytes longer).

- **Printing options for byte-exact comparison with compiler output** (branch `printopts-40`,
  issue kim-em/lean-verified-asm#40; `docs/ASM.md`, "Printing" and "Alignment with the
  assembler's fill"):
  - **Declarations at first use:** `PrintOptions.declsAtUse` (`Interface.print c opts`,
    `emit`/`emitJson`'s `opts`, the CLI's `--decls-at-use`) prints each symbol's
    `.globl`/`.weak`/`.local`, visibility and `.type` immediately before the first item that
    mentions it, so `as` creates the symbols closer to where a compiler's output does (section
    symbols, untyped locals and `_GLOBAL_OFFSET_TABLE_` among the program's symbols, though
    the indices are not guaranteed to match; see below); the rest follow the
    sections; `.size`/`.comm` stay at the end. The default output is unchanged. Every symbol's
    attributes, the sections and the relocations are the same: `tests/json/run.py` compares
    (`compare.py`) the object of every fixture and generated program printed with and without
    it, and the data oracle checks its `u-…` programs (fixtures and a quarter of the random
    programs, with the option) and `a…` programs against the same model. The direct object
    has the object writer's own symbol order; `--decls-at-use --emit=obj` is refused (exit 1). Besides the symbol
    table, with `.loc` and sized functions it may reorder `.debug_info`'s subprogram records
    (which `compare.py` does not compare); it brings the order closer to a compiler's, without
    guaranteeing the same indices (GCC writes no `.globl` for an import used only through
    `@GOTPCREL`, so `_GLOBAL_OFFSET_TABLE_` comes first there).
  - **Alignment with the assembler's fill:** `Item.align k .assembler` (`AlignFill`;
    `Item.align k .explicit` is the old item, and the argument has no default, so that every
    old `.align k`, constructed or matched, is a compile error; see "Notes for consumers"), printed
    `.p2align k` with no fill in every section; JSON `{"alignAssemblerFill": k}` (codec,
    schema, round-trip theorem, fixtures `valid/align_fill.json`, `invalid/align_fill_negative.json`,
    json-gen's `align-fill`). Same size as the explicit form, so the layout, checker, landing
    pads and peephole pass treat it alike. The object writer emits GNU `as` 2.46's fill
    (`X86Asm.Elf.asCodeFill`), characterised as a black box: the 1- to 11-byte no-ops (the
    SDM's nine, then `66 2e 0f 1f 84 …` and `66 66 2e 0f 1f 84 …`), `m mod 11` bytes first and
    then 11-byte ones, a leading `90` when data rather than an instruction was emitted last in
    the section, and above 87 bytes a `jmp` over the rest (`eb` up to 129, else `e9`). 2.41
    differs above 11 bytes (11-byte no-ops first), so the binutils-dependent tests of these
    paddings check bytes only with 2.46: `tests/elf/asfill.sh` (new CI step; every padding
    below 512 at every alignment to `2^9`, a sample to `2^16 - 1`, after instructions, data
    and neutral items: 2338 code sections byte-identical to 2.46's; sizes only with 2.41), the
    data oracle's `a…` programs (skipped with an older `as`), and the CLI fixtures (paddings of
    at most 11 bytes, the same in both). No maximum skip.
- **Relative CFI directives and comment items** (branch `cfi-comment`, issue #33; on top of
  13.3):
  - **`CfiDirective.adjustCfaOffset delta` and `relOffset reg off`** (`.cfi_adjust_cfa_offset`,
    `.cfi_rel_offset`), measured from the CFA offset `as` tracks (GNU `as` manual, "CFI
    directives"; observed of 2.46 as a black box, through remember/restore and the CIE choice).
    `VerifiedAsm.Cfi` resolves them to `defCfaOffset`/`offset` (`Cfi.resolve`, from the new
    `Arch.cfiInitialCfaOffset`, 8 on x86-64); the checker checks the resolved forms too
    (`badCfiOffset` with the resolved offset), and `.eh_frame` resolves before choosing CIEs
    (`Elf.Fde.resolve`), byte-identical to `as` 2.46. Theorems: `Cfi.step_resolve`,
    `resolveAll_resolveAll`, `resolveAll_of_absolute` (no change without relative directives),
    `resolveFrom_absolute`, `resolveOps_eq`, `length_resolveOps`, `resolve_relative`,
    `step_relative`, `resolveFrom_relativeFrom`; `Elf.initialCfaOffset_eq`. `decItem_enc`,
    `decCfi_enc` and `fromJson_toJson` cover the new constructors unchanged.
  - **`Item.comment text`**, in the core, printed as a tab, the new `Arch.commentPrefix` (`#`
    on x86-64; `//` for the toy, as AArch64 GAS) and the text. Zero size
    (`Item.zeroSize_comment`), transparent to every check, size bound and the hardening scan,
    ignored by the object writer and by the peephole planner (a comment inside a rewritten
    window goes before the replacement). The checker
    refuses a text with an ASCII control character or DEL (`commentOk`, `badComment`), so it
    is one line (`Print.item_comment`). JSON `{"comment": "text"}` (the decoder takes any
    string), `{"cfi": {"op": "adjustCfaOffset" | "relOffset", …}}`; schema updated.
  - **Tests:** unit tests (printer, checker, resolution, `.eh_frame` of the relative forms
    equal to `as`'s bytes, toy architecture); fixtures `valid/cfi_comment.json` (two cases,
    linked and run under PIE) and five invalid ones (comment injections with `\n`, `\r`, NUL;
    unaligned resolved offsets); the frames harness gives every function a comment and the
    odd-numbered ones relative CFI (`relativeCfi`): unwinding, `check_cfi.py` and the direct
    object comparison pass (seeds 1 and 2, plain and `--peephole`).
  - **Golden corpus:** against `4cf4749` (same stage), the only changed files are the two
    `frames.s` (705 `.cfi_def_cfa_offset` and 492 `.cfi_offset` lines in relative form, and
    325 comment lines; their `as` and direct objects are byte-identical to before) and the new
    fixture cases' outputs; the CLI's stderr only gains the new cases' runs and one
    `badComment` line in json-gen's `all-instrs` (its coverage program has the new items).
  - **Comments change nothing** (review round 1): every pass that reads the next or previous
    item now skips comments: the dynamic TLS sequence (`X86.tlsSequenceAt`, through
    `nextNonComment`/`prevNonComment`) and the general-dynamic padding (`Hardening.tlsPadding`),
    the stack-protector's jump tables (`Hardening.tableIndex`; theorem
    `tableIndex.run_filter_not_isComment`), the object writer's relative jump tables
    (`jumpTableEntries`), and the peephole planner (`noJoin` ignores comments). Audited and
    already transparent: the structural checks, landing pads, `.loc` consumption, alignment
    before labels, mergeable sections, size bounds and spans, `jrcxz` ranges, CET named
    addresses, the hardening scan's `recent`/guard/compare state and failure labels, regions
    and fall-through, layout, CFI and `.eh_frame`. `tests/comment-probe.sh` (CI quick, nightly
    wide; `tests/CommentProbe.lean`) inserts a comment before every item and at the end of
    every section entry of the JSON corpus and the programs of every golden-corpus generator
    (not the calls harness) and checks the same
    errors (positions mapped back) for the 12 targets of each code model × `--cet` ×
    `--stack-protector`, the same source apart from comment lines, the same direct objects
    plain and after `peephole`, and the same `as` objects. A theorem for the whole checker is
    not feasible (imperative passes over hash maps); the probe states it as a test.
  - **Found, not fixed** (in `4cf4749` too): `frames-gen 3 300` gives 47 `check_cfi.py`
    errors (`gen_f165`, a dynamic frame-pointer frame: `r15 rule c-32 wrong`); CI runs seed 1.
- **The float library's rename** (issue #28, branch `kraken-pin-44`; `docs/KRAKEN.md`): Kraken
  is pinned to `integration` `e250fa0bb`, Kraken's `hwfloat-rename` (fast-forwarded), which
  requires the float library under its new names: Lake package `hardwarefloat` (was
  `x86float`) from `kim-em/lean-hardware-float` (was `kim-em/lean-x86-float`) at `c4fd9b38c`
  (was `6e4f0bc52`). This repository has no requirement of its own and gets the library through
  Kraken's manifest. The module names (`X86Float`, …) and every `X86Float.F32`/`F64` function
  Kraken uses are unchanged in name and value. The x86 `Spec` operations are now the generic
  `IEEEFloat.Spec` ones at `x86Policy`, so the one proof that unfolded `Spec.add` to its case
  split (`add_nan`, `X86Asm/Builtin/MinMax.lean`) first rewrites with `Spec.add_eq_legacy`, as
  the library's notes for consumers say. Nothing else changed (the library's name in comments
  and docs), and the golden corpus is byte-identical to `main`'s.

- **Kraken pin to `integration` `9d064c654`** (branch `kraken-pin-44`; `docs/KRAKEN.md`): from
  `46dc5a28c`, Kraken's `x64-packed-hwfloat` (`f122d7893`, `9d064c654`, fast-forwarded into
  `integration`). `addps`/`subps` now compute lane-wise with lean-hardware-float's
  `X86Float.F32.add`/`sub`, bit-exact against hardware, instead of Lean's native `Float32`
  (`sseBinOp`, `BitVec.toFloat32`, `Float32.toBitVec` removed); and the `SysV.Call` docstring
  states the floating-point environment assumption: the SSE semantics are exact only when the
  MXCSR control bits are `0x1F80`'s, and `Call`/`Ret` assume foreign code preserves them and the
  x87 control word (psABI §3.2.1). Recorded in `docs/KRAKEN.md`, "Floating-point environment",
  with a pointer from `docs/ASM.md`, "Floating point". This repository encodes, decodes, checks
  and serialises `addps`/`subps`, but no fixture, oracle or proof depends on their values
  (the encoding oracle checks bytes only), and none used the removed definitions: nothing else
  changed, and the golden corpus is byte-identical to `main`'s.

- **Milestone 13 (in progress): the neutral helpers** (branch `m13-helpers`; step 13.3 of the
  milestone-13 plan, on top of 13.2):
  - **Moved to `VerifiedAsm`:** `VerifiedAsm.Program.CodeModel` (`RefKind`, `TlsModel`,
    `Field`, `SymInfo` with `of`/`ofEntry`/`symIndex`, `Symbol.nullable`,
    `CodeModel.preemptibleName`/`indirectName`, `nullableName`, `globalName`, `weakName`,
    and `Program.symInfo`, now over any `Arch`); `VerifiedAsm.Program.LandingPads` (the
    landing-pad check `Program.checkLandingPadsWith`/`padIndexWith`/`isLandingPadWith`,
    generic in `isPad : A.Instr → Bool`, which must match the branch class; x86-64 keeps
    `Program.checkLandingPads`/`padIndex`/`isLandingPad` with their bodies, equal to the
    core's with `X86.isEndbr64` by `rfl`: `Program.checkLandingPads_eq` and so on);
    `VerifiedAsm.Layout` (`program_append`, `addrOf_take`, `addrOf_drop`, were
    `X86Asm.Feasibility.*`); `VerifiedAsm.Frame.Slots` (`SlotSpec`, `SlotPurpose`, `alignUp`,
    `slotAt`, `place`, `placeEnd` and their lemmas). Staying x86-64: the emitters, `Access`,
    `Ref` and the checker rules of `X86Asm.Program.CodeModel`; `Eventually.lift_left`/`_right`;
    `FrameConfig` and its layout. `tests/ToyArch.lean` runs the landing-pad check and
    `Program.symInfo` over the toy architecture.
  - **Checked unchanged in meaning** against `b183038`: the statement dump (2713 library,
    6 `Main`, 224 test theorems) is hash-for-hash the baseline's, with `--rename` of the moved
    names (`VerifiedAsm.X=X86Asm.X`, `VerifiedAsm.Layout.=X86Asm.Feasibility.`, their derived
    instances) and `--unfold` of `Program.symInfo` on both sides, plus three new library
    theorems (`Program.padIndex_eq`, `isLandingPad_eq`, `checkLandingPads_eq`); the audit has
    0 problems, with 19 more library declarations (19218: those three, `VerifiedAsm.Item.isPad`,
    the core `Program.padIndexWith`/`isLandingPadWith`/`checkLandingPadsWith`,
    `X86.isEndbr64`, and their compiler-generated `match_n`/`_sparseCasesOn_n`; private
    auxiliaries renumbered) and 2 more in `ToyArch`; the golden corpus (2430 hashed files and
    the CLI's stderr) is byte-identical (the kept `frames_cases.h` comments print
    `VerifiedAsm.Frame.SlotPurpose.…`); the unit tests', CLI smoke test's and JSON test's
    output is identical; `tests/link-mutations.py` catches all 17 mutations.

- **Milestone 14 (in progress): the AArch64 feasibility theorems** (branch `m14-feasibility`).
  A new library `AArch64Asm` (a default target, built and audited like `X86Asm`), against
  `Kraken.AArch64` at the fork's `integration` `46dc5a28c`; `AArch64Asm/Feasibility/`:
  - `Frame.lean`: `stp x29, x30, [sp, #-16]!; mov x29, sp; stp x19, x20, [sp, #-16]!;
    sub sp, sp, #N` / body / `add sp, sp, #N; ldp x19, x20, [sp], #16; ldp x29, x30, [sp], #16;
    ret`: `prologue_spec` (`AAPCS64.Call` to the frame invariant `FrameInv`, with the frame
    record at `x29`), `epilogue_spec` (to `AAPCS64.Ret`, `pc = ra`), `frame_correct` (any
    label-closed body preserving `FrameInv` for the caller's state; `Q` may describe results in
    memory, including through the exit `x8`), and `incFn_correct` for a body through `x19` and a local slot;
  - `ConstPool.lean`: `adrp xN, .LC0; ldr xN, [xN, :lo12:.LC0]` (the pool after `b done; nop`)
    loads the pool's 64 bits under the resolved layout, for every `xN` (`constLoad_correct`);
    under the 4-byte layout from an 8-byte-aligned start the entry is 8-byte aligned
    (`constLoad_LC0_aligned`), and that instance assembles, links and runs with the AArch64
    binutils 2.46 and QEMU (without the `nop`, `ld` rejects the `LDST64_ABS_LO12_NC`);
  - `JumpTable.lean`: `adr x1, .LJT; ldrsw x0, [x1, x0, lsl #2]; add x0, x1, x0; br x0` with
    `.word .Lcase - .LJT` entries reaches the indexed case, at a 4-byte-aligned address under an
    `InstrAligned` layout (`dispatch_correct`, `switch3_dispatch`), with the `adr` and entry
    ranges stated on unbounded (non-wrapping) address offsets; the signed range of the
    entries is the checker's or encoder's to enforce (GNU `as` does not);
  - `Seq.lean`: the AArch64 copy of `X86Asm/Feasibility/Seq.lean`.
  The statements mirror `X86Asm/Feasibility/`. Nothing needed was missing from Kraken; the
  stepping workarounds and layout gaps are AArch64 feasibility gaps A1–A5 in `docs/KRAKEN.md`. The FP form of
  the pool load (`ldr dN`) waits on milestone 18's SIMD/FP registers.

- **`fmin`/`fmax` and the unsigned conversions** (branch `fp-blocks`; issue #32, parts 1 and 2;
  `docs/ASM.md`, "`fmin` and `fmax`" and "Unsigned integer conversions"): milestone 6's
  deferred floating-point builtins, on Kraken's scalar SSE (milestone 3).
  - `Builtin.fmin`/`fmax` (`X86Asm/Builtin/MinMax.lean`) for `float` and `double`: C11
    F.10.9.2/3 with every input defined (`minmax_spec`: the result is lean-hardware-float's
    `C.Single`/`C.Double` `fmin`/`fmax`): one NaN (quiet or signalling) loses, two give the
    first quieted, `fmin(±0, ∓0) = −0`, `fmax(±0, ∓0) = +0`. `ucomis` and `jp` branch around
    the NaNs, so `mins`/`maxs` only see numbers; the two operand orders combined by
    `orps`/`andps` fix the sign of zero. Kraken has no `cmpss`/`cmpsd` and no blends (B4), so
    the NaN tests branch.
  - `Builtin.u32ToFloat`, `u64ToFloat`, `floatToU32`, `floatToU64` (`X86Asm/Builtin/Convert.lean`)
    for both widths: integer to float is C's conversion (correctly rounded; `u64ToFloat`
    halves to odd and doubles above `2^63`); float to integer is C's conversion where C defines
    it, and elsewhere (NaN, `x ≤ −1`, too large; undefined in ordinary C, invalid with an
    unspecified value in Annex F) a documented value of the blocks' own, without Annex F's
    invalid exception (MXCSR is not modelled). `floatToU64` is branch-free (`cmovae`).
  - `X86Asm/Builtin/SseStep.lean`: stepping lemmas for the scalar SSE forms (`ucomis`,
    `mins`/`maxs`/`adds`/`subs`, `movss`/`movsd`, `orps`, the conversions) and the
    general-purpose ones the sequences use (`testq`, `shrq $1`, `orq`, `addq`, `xorq`, `jmp`).
    The scalar SSE ones are `X86Asm/Sse/Step.lean`'s (issue #43), re-exported.
  - `X86Asm/Sse/Step.lean` (issue #43): importable without the builtins (it imports only Kraken
    and `X86Asm.Feasibility.Float`; `tests/SseStepUse.lean` imports it alone). Read-after-write
    lemmas for `RegZmms` (`get512_set512_self`/`_ne`), `RegZmms.setLegacy` and
    `MachineData.setAvxLegacyReg` (low 128 bits replaced, the rest kept) and `Reg64s`; and one
    `Eventually`-stepping lemma per form, with register and memory sources (`.mem a`, the read
    span `n.bytes` bytes at `ea p k s a`; `ea_baseDisp` for `disp(%rsp)`): `add`/`sub`/`mul`/
    `div`/`sqrt` `ss`/`sd`, `ucomiss`/`ucomisd`, `cvtss2sd`/`cvtsd2ss`, `cvtsi2ss`/`cvtsi2sd`
    from 32 and 64 bits, `cvttss2si`/`cvttsd2si` into 32 and 64 bits, `movss`/`movsd` loads and
    stores, `movd`/`movq` both ways at 32 and 64 bits, `xorps %xmm{r}, %xmm{r}`. Each has an
    effect equation (`…_interp`, on `Directive.interp` for any instances and continuations, with
    `step_instr`/`step_instr_withResolver` for `Executable.step`, unlinked or linked) that keeps
    Kraken's `require_read_access`/`require_write_access` checks, and each memory form a
    `…_interp_raw` that assumes nothing about memory (the lookup after the check); the
    `Eventually` lemmas are derived from them, and `…_linked R` steps the executable linked
    against `R` (`LRuns`), the operand at `eaL R p k s a`. 64-bit address size only; also
    `movqXmm` (`movq` between `%xmm` registers). See
    docs/ASM.md, *Stepping scalar SSE*.
  - Tests: `BuiltinTests` (printing, checker, constructors, Kraken runs on edge inputs from a
    state with every register set, comparing the whole destination and checking each
    fragment's declared `clobbers` against the full state: all 32 vector registers at 512
    bits, flags, DF, segment bases, memory) and `tests/builtins/run.sh` (GCC-linked: libm's
    `fmin`/`fmax`, GCC's casts in C's range and the documented values outside it, on NaNs, ±0,
    ±∞, the `2^63` and `2^64` boundaries, subnormals, ties and sticky-bit cases; preserved
    registers, flags, DF and, with AVX, bits 255:128 of every `%ymm`). No JSON form, encoder or checker change was needed (no builtin has
    a JSON form; every instruction was already encodable).
  - Not modelled: the MXCSR exception flags the sequences set (Kraken has no MXCSR); the
    contracts assume the default environment.
- **Milestone 13 (in progress): the core program layer** (branch `m13-core`; step 13.2 of the
  milestone-13 plan):
  - **New library `VerifiedAsm`** (the architecture-neutral core, in `defaultTargets`):
    `VerifiedAsm.Program.{Basic,Names,Print,Check}` (`Arch`, programs, the printer, the
    structural checker), `VerifiedAsm.Diagnostics` (`Pos.describe`, `ErrorKind.describe`,
    `mapOutsideStrings`, split out of `X86Asm.Interface`), `VerifiedAsm.Elf.Bytes`,
    `VerifiedAsm.Json.Basic` and `VerifiedAsm.Call.Types`, moved unchanged apart from the
    namespace (`X86Asm.Foo` is now `VerifiedAsm.Foo`). `Program.Basic` imports only
    `Kraken.Layout`. The x86-64 code is written over `abbrev X86Asm.Program :=
    VerifiedAsm.Program x86_64` (and `Item`, `Section`, in `X86Asm.Program.X86`); the x86-64
    functions on the other core types are called by name (`CodeModel.dataAddr cm …`, was
    `cm.dataAddr …`), since field notation on a `VerifiedAsm` type finds only `VerifiedAsm`
    names.
  - **`tests/ToyArch.lean`:** an `Arch` whose instructions are strings, printed and checked,
    importing only `VerifiedAsm`.
  - **Layering check on** (`scripts/check-layering.sh`, a CI step in both jobs): no
    `VerifiedAsm` module imports, directly or not, `X86Asm`, `AArch64Asm`, Kraken's X64 or
    AArch64 modules, the root module `Kraken`, or a lean-hardware-float module with x86-64 SSE
    semantics (every `X86Float` module but the binary formats, the decoding of encodings and
    the C literal grammar and parser); `X86Asm` and `AArch64Asm` don't import each other; no
    module of `VerifiedAsm`, `X86Asm` or `AArch64Asm` declares a name in another one's
    namespace. The check reads the built modules (`scripts/Layering.lean`): the import graph
    recorded in the `.olean` headers, walked on Lean names (breadth-first, so a reported chain
    is a shortest one), and the elaborated declaration names, of every module of each library
    (`git ls-files -z`, its root file included). So `module -- comment`, several imports on a
    line, module names such as `«with space»`, `«with-dash»` or `α`, `namespace «VerifiedAsm»`,
    `_root_.VerifiedAsm.f` on its own line or a `run_cmd addDecl` don't hide a violation, and
    comments and files nothing imports don't fake one. Only Lean's realizations for another
    library's declarations are exempt: reserved names (`f.eq_1`, `f.match_1.splitter`, …)
    without a source range whose parent is that library's source declaration (or a matcher or
    compiler auxiliary of one), and their `_sparseCasesOn_n` auxiliaries; a metaprogram adding
    a declaration under exactly such a name is the residual risk. Self-tests of each case, in a
    generated repository, run first.
  - **Diagnostics unchanged:** `describe` drops `VerifiedAsm.ErrorKind.` and `VerifiedAsm.`,
    after laying `repr` out with the former qualifiers (`X86Asm.`), so that the line breaks are
    `ccede04`'s for every input (`long_label.json`, a new case: a 78-character label stays on
    its constructor's line). This is the CLI's text (and `toString` on an `X86Asm.Error`);
    `toString` on a `CheckError` itself is plain `repr`, now with `VerifiedAsm.` qualifiers and
    the line breaks of those lengths; `qualified_name.json`'s label is now `VerifiedAsm.there`, and
    `qualified_name_x86.json` (label `X86Asm.there`) is a new case.
  - **Nightly audit:** runs `scripts/audit-all.sh` (CI's list, the core included), as does the
    README's audit command; the list now also has `EncodingOracle`.
  - **Checked unchanged in meaning** against `ccede04`: the statement dump (2713 library,
    6 `Main` and 224 test theorems) is hash-for-hash the baseline's. The baseline is
    `lake exe statements $(scripts/lean-modules.sh X86Asm)`, `lake exe statements Main` and
    `lake exe statements T` for each test module `T` (the `.lean` files under `tests/` but
    `AuditFixture/`), at `ccede04`; here each is run with the module lists
    `$(scripts/lean-modules.sh VerifiedAsm X86Asm)`, `Main` and each `T`, and the options
    `--rename VerifiedAsm.=X86Asm. --unfold X86Asm.Program --unfold X86Asm.Item --unfold
    X86Asm.Section` (`--unfold` is new; it contracts the applications it makes and the redexes
    their substitution creates, at any depth). The audit has 0 problems, with 17 more library
    declarations (19199: the three abbreviations, 8 more compiler-generated `match_n`
    functions in five x86-64 definitions over items, some `match_n`/`_sparseCasesOn_n`
    renumbered, and 6 from `VerifiedAsm.mapFormatText`, the
    layout fix in `VerifiedAsm.Diagnostics`), every other name the same after the rename; the
    golden corpus is byte-identical (2430 files, and the new case's run); the unit tests', CLI
    smoke test's and JSON test's output is identical apart from the new fixture cases;
    `tests/link-mutations.py` catches every mutation.

- **Milestone 13 (in progress): the rename and the early AArch64 CI job** (branch `m13-rename`;
  steps 13.0, 13.1 and 13.1b of the milestone-13 plan):
  - **Renamed:** module prefix `X86Asm` (was `LeanX86Asm`), Lake package and CLI
    `lean-verified-asm`, DWARF producer `lean-verified-asm`; see "Notes for consumers".
  - **Tooling for the refactor:** `lake exe statements` (every theorem's statement, sorted),
    `scripts/golden.sh` (hashes of every `.s` and `.o` the CLI and the generators produce from
    fixed seeds, and the CLI's stderr), a stub `scripts/check-layering.sh`, and
    `scripts/audit-all.sh` (the audit step, shared by both CI jobs).
  - **Checked unchanged in meaning** (baselines taken with the final tools at the old main,
    `5f42cf0`):
    - statements: the dump (`pp.all` text and canonicalised hash of every type) of 2713
      library, 6 `Main` and 35 test theorems equals the baseline's after
      `s/LeanX86Asm/X86Asm/` (the baseline hashed with `--rename LeanX86Asm=X86Asm`);
    - audit: the same 19168 declarations, 0 problems;
    - golden corpus (2432 files): byte-identical before the producer change; after it, only the
      142 direct objects with debug information differ, all equal under
      `tests/elf/compare.py`;
    - the CLI's stderr (`cli.txt`) differs from the baseline's, apart from the program name,
      in two expected ways: 58 encoder messages print Lean-qualified mnemonics
      (`X86Asm.Encode.Mnem.lea`, was `LeanX86Asm.Encode.Mnem.lea`), and the fixture changes of
      the qualified-name test: `qualified_name.json`'s label is now `X86Asm.there` (its two
      runs report that label), and `qualified_name_old.json` (label `LeanX86Asm.there`) adds
      a case and two runs. The producer change leaves `cli.txt` unchanged.
  - **CI:** a second job, `ubuntu-24.04-arm`: build, `lake test`, the audits, the source audit,
    the headers and the audit self-test (the harnesses need x86-64). Cache keys include
    `runner.arch`.
  - **Not done yet (later steps of milestone 13):** the `VerifiedAsm` core and `AArch64Asm`
    libraries, the layering rules, `--target` and JSON v2, the AArch64 harness steps, the docs
    split.

- **Milestone 3 complete: scalar SSE in the encoder** (branch `m3c-sse-port`;
  `docs/ENCODING.md`, `docs/ASM.md` "Floating point"; Kraken pin and branches:
  `docs/KRAKEN.md`). Kraken is repinned to the fork's `integration` at `3c7208bc7`, which adds
  the legacy SSE/SSE2 scalar instructions (`x64-sse-scalar`) with
  [lean-hardware-float](https://github.com/kim-em/lean-hardware-float) semantics (`6e4f0bc52`,
  through Kraken). The encoder, decoder, checker, JSON format and schema now cover
  `add`/`sub`/`mul`/`div`/`sqrt`/`min`/`max` `ss`/`sd`, `cvtss2sd`/`cvtsd2ss`,
  `ucomiss`/`ucomisd`/`comiss`/`comisd`, `cvtsi2ss`/`cvtsi2sd` and `cvttss2si`/`cvttsd2si`
  (32- and 64-bit integers), with register and memory operands, written by the direct ELF writer
  too. No CPU feature is needed (SSE2 is baseline).
  - **Proved:** `encode_resolve_decode` covers them: `sse_opP` and `inv_sseOp` with the
    `F3`/`F2` prefix, and `inv_cvtsi2s`, `inv_cvtts2si` (`Decode/Inverse/Sse.lean`);
    `encodeBody_inverse` splits on 69 arms. `X86Asm.Feasibility.Float`: `addsd` (register
    and constant-pool source) and `addss`, over `%xmm0`–`%xmm15` (`ConstPool.LegacyXmm`), put
    the lean-hardware-float sum in the low lane and keep the rest of the register; `cvttsd2si %xmm0, %eax` gives `n`, with bits 63:32 of `%rax`
    zero, when the C conversion `(int32_t) d` is defined with value `n`. These hold in the
    default floating-point environment only (MXCSR is not modelled).
  - **Tested:** the encoding oracle (about 5250 of ~24k quick instances; 1,285,075 instances
    in large mode at seed 4242, 0 failures) requires `as`'s exact bytes for every SSE operation and conversion, over every
    xmm register (`%xmm8`–`%xmm15` included), every memory form of `memSamples` at both address
    sizes and every 32/64-bit GPR; unit tests pin `as`'s bytes and the decoder's refusals; the
    displacement sweep, the data oracle's `relocinstr-sse` fixture (`@GOTPCREL`) and
    `ElfTests` compare direct objects with `as`'s; a JSON fixture (`sse_scalar.json`) is linked
    and run, with and without `--peephole`. The TLS modifiers in them are refused, as `as`
    refuses them (see *Binutils*).
  - **Fixed on the way:** `Hardening.writes` did not see the general-purpose destination of
    `cvttss2si`/`cvttsd2si` (any vector operation fell through to no writes), so a conversion
    into `%rsp` or `%rbp`, or into a bounded register, was missed by the shadow-stack and
    protector scans. It now lists every vector operation. The peephole pass, the CFI and frame
    layers, `features`, `asLengthDiffers` and the reference scans were audited: they treat the
    new forms correctly or conservatively (tests in `HardeningTests`, `PeepholeTests`).
  - **Since built on them:** `fmin`/`fmax` and the unsigned integer/float conversions
    (milestone 6's deferred builtins; see the `fp-blocks` entry above).

- **FMA3 scalar forms in the encoder, and `Builtin.fma`** (branch `fma-encode`, issue
  kim-em/lean-verified-asm#32 part 3; `docs/ASM.md`, "Fused multiply-add (FMA3)" and "`fma`";
  `docs/ENCODING.md`): the 24 forms `vfmadd`/`vfmsub`/`vfnmadd`/`vfnmsub` × `132`/`213`/`231`
  × `ss`/`sd` (Kraken integration `46dc5a28c`), with register and memory `src3` at both address
  sizes, in the JSON format (schema, codec, a linked and run fixture `fma.json`), through the
  checker (new CPU feature `fma`, `--features=fma`; refused without it) and both writers
  (three-byte VEX `C4`, `VEX.LIG.66.0F38.W0/W1`, `L = 0`, as GNU `as` writes them).
  `%xmm16`–`%xmm31` operands are unsupported (`as` writes EVEX); `@gottpoff`/`@tlsld`/`@tlsgd`
  are refused, as `as` 2.46 refuses them (2.41 accepts `@tlsgd`).
  - **Proved:** `encode_resolve_decode` covers them: `inv_fma`, `vex_dec_fma` and
    `fmaOfOpcode_fmaOpcode` (`Decode/Inverse/Fma.lean`); `encodeBody_inverse` splits on 70
    arms. `Builtin.fmaVerified` (`X86Asm/Builtin/Fma.lean`, `vfmadd231ss`/`sd`): for every
    choice of `%xmm0`–`%xmm15`, aliasing included, the accumulator's low lane becomes
    lean-hardware-float's `F32.fma`/`F64.fma` of the lanes (`fma_spec`, `fmaValue_lane`,
    `fmaLane_eq_f32`/`_f64`), bits 127:w are kept and 511:128 cleared (`fmaValue_hi`), and
    nothing else changes. Default floating-point environment only (MXCSR is not modelled).
  - **Tested:** the encoding oracle requires `as` 2.46's exact bytes for all 24 forms (4618
    of 28228 quick instances at the default seed, 192 per form: 744 register-only over
    low/high register classes, 1346 at 32-bit address size, 144 with `%fs`/`%gs`, 10 with
    `@` modifiers; 110,436 of 1,395,401 in large mode), objdump agrees on every instance;
    unit tests pin `as`'s bytes and the decoder's refusals (`VEX.L = 1`, other `pp`, maps and
    opcodes, legacy prefixes before VEX); the displacement sweep, the data oracle's
    `relocinstr-fma` fixture (`@GOTPCREL`) and `ElfTests` compare direct objects with `as`'s;
    `fma.json` is linked and run, with and without `--pie` and `--peephole`.
    `tests/builtins/run.sh` runs `Builtin.fma` against C's `fma`/`fmaf` on edge, random and
    cancelling inputs with aliased registers (with AVX, bits 255:128 of the accumulator's
    `%ymm` must be cleared and every other kept), and `BuiltinTests` checks its clobbers
    against Kraken's full final state.
  - **Not done:** the packed forms (`ps`/`pd`, 128 and 256 bits) and the EVEX forms.

- **ADX and BMI2 in the encoder** (branch `elf-adx`; `docs/ENCODING.md`): `adcx`/`adox`
  (legacy `66`/`F3 0F 38 F6 /r`) and the general-purpose BMI2 forms `mulx`, `rorx`, `shlx`,
  `sarx`, `shrx` (three-byte VEX `C4`, `L = 0`; the two-byte `C5` form can't express their
  opcode maps, and GNU `as` always writes `C4` for them), at 32 and 64 bits, with every
  register and memory operand. They need the new CPU features `adx` and `bmi2`
  (`--features=adx,bmi2`).
  - **Proved:** the decoder reads them back (`inv_adx`, `inv_mulx`, `inv_rorx`, `inv_shiftx`
    in `Decode/Inverse/Bmi2.lean`, through a VEX frame `inv_vex`), so `encode_resolve_decode`
    covers them.
  - **Tested:** the encoding oracle compares about 2700 instances (quick) with `as`, byte for
    byte; unit tests pin `as`'s bytes; the data oracle's `relocinstr-adcx`/`-rorx` fixtures and
    `ElfTests` require direct objects identical to `as`'s; the displacement sweep has `adcx`,
    `rorx`, `shlx` and `mulx` forms.
  - **Not covered:** label differences as immediates (`btq $.Lb-.La, %rax`) are still refused
    by the encoder and the object writer (the `as` path works): their value depends on the
    layout, which the encoder's single-relocation fields can't express.

- **Milestone 9: the verified peephole pass** (branch `m9-peephole`; `docs/ASM.md`, "The
  peephole pass"; Kraken gaps: `docs/KRAKEN.md`, "Kraken gaps found by milestone 9"):
  - **The pass:** `X86Asm.peephole : CheckedProgram → (cfg := {}) → CheckedProgram`
    (`--peephole`; `emit … (peephole := true)`): every code chunk (Kraken directives, `.loc`
    and `.cfi` between `.align` items), through `Peephole.optimise`, then `check` again; the
    input unchanged when the program is refused (`peepholeEscapes`) or the result fails `check`. `Config.abiFlags`
    (default on) and `Config.size` (default off: `add`/`sub $±1` to `inc`/`dec`).
  - **Refusals (fail closed):** a code label may be referred to only as a direct `jmp`/`jcc`/
    `call` target with no addend. Any other reference to a code label (`lea`, `$l`, a memory
    operand, so a read of code bytes, `@GOTPCREL`, any data word: absolute, PC-relative, a
    jump-table entry, a label difference; an addend or other arithmetic; aliases included), `.`
    outside a branch, a literal `%rip` displacement, a numeric branch, or opaque bytes in code
    (data, `.zero`) refuse the **whole program**. Programs with jump tables or address-taken code
    are left unchanged. So are, where cheap to tell, computed addresses that may be in code: an
    absolute memory operand with no label (unless `%fs:`/`%gs:`-relative with a number or
    `@tpoff` symbols, a heuristic resting on a nonzero segment base; `%gs:.Lanchor-256` is
    bounds-checked and any other modified symbol, `%gs:x@dtpoff`, refuses), and an offset from a
    data label (or `.` in data)
    that may leave its section fragment, and a distance whose ends are not both in one data
    section.
  - **Preconditions** (assumed, not checked; not decidable in general; the refusals are a best
    effort): the program never reads its own code bytes and never observes any address as a
    number except the difference of two addresses in the same data section (code addresses,
    return addresses read from the stack, cross-section distances and absolute values excluded,
    symbolic or computed; a code address may only be passed back to a branch or call); every
    `ret` returns to the instruction after the `call` that pushed its return address; other
    linked objects enter its code only through ABI edges (calls of its global functions,
    returns to its calls; no fall-through into its first section); every code
    address from outside the program is the address of one of its labels (all kept by the pass;
    not, say, a linker-defined `g+3`); and any alignment relied on for data is declared with
    `.align` in its section; and every call target classified as an ABI call (`abiCallee`: a
    global or weak function, the program's own included, or a name defined elsewhere) does not
    read the status flags on entry, nor its callers elsewhere observe the flags it returns, even
    when forwarded (the program's own calls are checked: `refineAbiRet`; the theorems take `Config.abiCallees` as given). Kraken's model keeps data memory apart from the program, so
    `simulation` says nothing about such reads. `simulation` follows only the direct `jmp`/`jcc`
    within a chunk (other branches and calls are stops) and requires equal registers, so it
    cannot relate states whose pointer values differ; that a code pointer used only as a branch
    target reaches the corresponding code is argued informally.
  - **Flags at calls and returns** (`abiFlags`): dead only at a `call` of a global function or
    of a symbol defined elsewhere, and at a `ret` of a global function (global or weak symbol of
    type `function`) that is entered only at its entry by a `call` and that nothing falls into
    (an exported label just before it counts as an entry);
    calls of local labels and returns of local helpers keep every flag live, and with any
    indirect `jmp` or `call` (a GOT `jmp`, or a direct `jmp` to a name that does not bind
    locally, `bindsLocallyIn`: not a code label here, weak, or preemptible under the target's
    code model; a region with a plain `jmp`/`jcc` to such a name is kept as is; and a `call` of
    such a name that is not an `abiCallee`, a weak `.notype` `h`; included; a GOT `call` is a call of its name, dead
    flags only if `abiCallee` holds for it), or a `ret`
    that may return to a pushed value, in the program every `ret` keeps them; if any code
    section can fall through its end, so does the first region of every code section. These
    instantiate one rule (`docs/ASM.md`, with a table of every edge kind): a `ret` ignores the
    flags only if every edge that can reach its region from outside the program's locally bound
    control flow is an ABI call whose caller does not observe the returned flags, even when
    forwarded (a call of the region's entry where the target is known: the entry label is
    checked only for calls resolved by name, and an unresolved ABI call bound to an interior
    label relies on the flags not being observed); for the program's own calls the analysis
    checks this with the planner's liveness, to a fixed point (`refineAbiRet`: `.Lh: call g;
    ret` clears `g`), in which the flags live after a `call` are live before it (`call g; call
    h; setb`) and which runs to its least fixed point (`liveRounds`), so the refinement is
    monotone.
  - **The rules**, all enabled and all proved (`rewrite_sound`): `mov $0` → `xorl` (every flag
    dead), `cmp $0` → `test` (AF dead), `add`/`sub $1` → `inc`/`dec` (size; CF dead),
    `add`/`sub $-1` → `dec`/`inc` (size; CF **and AF** dead: they differ on AF, so PLAN's "CF
    dead" is not enough), `mov; add` and `mov; add $k` and `shl $1..3; add` → `lea`, in 64 and
    in 32 bits (`leal` with 64-bit base and index; every flag dead), `movq %r, %r` deleted,
    `movl %r32, %r32` after a 32-bit write of `%r32` deleted, `jmp` to the next label deleted,
    `jcc l₁; jmp l₂; l₁:` → `j¬cc l₂`.
  - **Liveness:** per flag (AF and PF included), computed by an untrusted fixed point and
    *checked* (`Plan.ok`, `Plan.ok_valid`, which also refuses a label defined twice); every stop
    observes every flag, except the calls and returns above.
  - **Proved:** `Peephole.simulation`: for any layouts of a chunk and of its output, from the
    start of a block with states that agree on the registers and the live flags (memories
    arbitrary, so each layout's own return address on the stack), every run of the output
    reaches a block where the original has a matching run (Kraken steps), neither memory has
    changed, and either both are at the same exit with states agreeing on everything observed
    there, or the original took at least one step and the states are related again. No
    termination of the original is assumed; iterated, it matches every run of the output, up
    to the next exit, with one of the original. `Peephole.refines` (and `refines_label`) is the
    Eventually-to-Eventually form from the same state. `optimise_spec`, `optimiseChunk_spec`,
    `peephole_target`, `peephole_program` connect them to the program-level pass. **Not
    proved:** executing the stops (`call`, `ret`, memory accesses), so the composition of
    segments across stops into a whole-function statement (it needs a Kraken lemma that an
    instruction's semantics depends on its address only through `.`, labels and `%rip`, and a
    memory relation for return addresses: `docs/ASM.md`, "The observation relation"); code
    addresses in registers (registers must be equal); the refusal analysis is syntactic.
  - **Tests:** `tests/PeepholeTests.lean` (`lake test`): the rules and their refusals, the
    whole-program refusals (Codex's counterexamples among them) and the flags at calls and
    returns; the differential test under Kraken
    semantics, 6000 random functions in four configurations, states compared at every stop by
    stop site (the plan's block mapping). Every program harness and the JSON/CLI test again
    through the checked entry point `peephole` (CI step "Harnesses with --peephole";
    `LXA_PEEPHOLE=1`, `noabi` for the blocks harness, whose contract keeps the flags across a
    call of a global function), the linking harnesses on the object path
    (`tests/elf/run.sh quick`: the direct objects of the optimised programs linked, run and
    compared with `as`'s); the jump harness's CET helper sample must be changed by
    `peephole`, catching a silent no-op, and is linked (CET, every code model) and run.
  - **Not done:** rewriting `movl %r32, %r32` after anything but the previous instruction;
    windows across `.loc`/`.cfi` (refused by design); optimising any program with a jump table or
    address-taken code (the whole program is refused, by design).
- **Milestone 12: direct ELF object output** (branch `m12-elf`; `docs/ASM.md`, "Direct ELF
  output"; no Kraken gaps found):
  - **Writer:** `Program.encodeObject` (`X86Asm.Elf.Object`, with `Elf.Bytes`,
    `Elf.Format` and `Elf.Dwarf`), `X86Asm.encodeObject`/`emitObject` for checked
    programs, and `lean-verified-asm --emit=obj`. It writes an ELF64 x86-64 relocatable object:
    - sections, including custom, TLS and mergeable ones, `.note.GNU-stack` and the CET
      property note;
    - the symbol and string tables, with binding, visibility, type, size and local commons;
    - RELA relocations of every kind the encoder and the data words produce, with GOT, PLT
      and TLS;
    - branch relaxation, alignment, `.eh_frame` (several CIEs, as `as` folds them) and the
      DWARF 3 line table, compilation unit and address ranges.
  - **Tested (PLAN.md Testing item 8):** `tests/elf/compare.py` compares each direct object
    with `as`'s object for the printed source, through `readelf`/`objdump`:
    - every test program of every harness, and the quick and large data oracle (which also
      checks both objects against its model);
    - the JSON fixtures and generated programs (`--emit=obj`, deterministic; the line, IBT
      and SHSTK checks; the `run` links);
    - CI runs `tests/elf/run.sh quick`: every linking harness (atomics and TLS included) under
      `LXA_EMIT=obj`, linking and running the direct objects, unwinding included. The nightly
      job runs it in `long` mode.

    `tests/elf/selftest.py` checks that the comparator tells apart objects that link
    differently: RELA linkage, GOT targets (local and section symbols), DWARF relocations,
    the CET note flags, the CIE pointer encoding, section order, and line rows that no
    longer link to their code (a row moved before its `DW_LNE_set_address`, relocations
    dropped), exact section names, relocation sections whose names contain `'` or repeat
    (found by file offset, keyed by index: two COMDAT `.rela.text.foo`, compared per group
    signature), every relocation at the unit header's abbreviation-table
    offset (64-bit DWARF included), and the `--pairs` input checks. It also checks that
    equivalent line tables compare equal, DWARF 5 included. `tests/elf/dispsweep.sh` checks
    that on every memory operand form at the displacement-width and narrowing boundaries the
    writer matches `as` byte for byte or refuses, and refuses only where `as`'s length
    differs.

    With `as` 2.41 every compared section is byte-identical, `.eh_frame`, `.debug_line` and
    `.debug_aranges` included. Relocation lists match in order, and so do the section
    headers.
  - **Proved:** only the LEB128 round trips (`Elf.ulebDecode_uleb`, `Elf.slebDecode_sleb`).
    The writer has no correctness theorem; PLAN.md asks for none, since ELF loading is
    covered by the loader assumptions and by tests.
  - **Differences from `as`** (inside the normalisation):
    - the order of the local symbols in `.symtab`;
    - no `DW_TAG_subprogram` DIEs, which `as` 2.41 adds;
    - the producer string, and `DW_AT_comp_dir` only when given (the CLI gives its working
      directory);
    - no `x86 ISA used` property note;
    - branch sizes in rare layouts dense with relaxable branches and alignments (12 of 4100
      random programs differ in one branch, in either direction; both layouts are valid and
      mean the same, since every value that depends on bytes across a relaxable branch, or
      an alignment after one, is refused with a pointer to the `as` path. The exception is
      relative jump-table entries in `Jump.table`'s exact form, read as `case - .Ltab`. Their
      values may differ from `as`'s, which is sound only because code addresses are never
      observed as numbers, the peephole pass's precondition; docs/ASM.md, "Known
      differences").
  - **Not covered:** the encoding oracle's single-instruction cases are compared with `as` by
    that oracle, not through objects. `as` stays the default path (`--emit=asm`).

- **Milestone 11: dynamic stack, CET and the stack protector** (branch `m11-hardening`;
  `docs/FRAMES.md`, `docs/ASM.md` "Hardening", "The dynamic area", "The stack protector";
  Kraken gaps: `docs/KRAKEN.md`, "Kraken gaps found by milestone 11"):
  - **Dynamic area:** `Frame.dynAlloc` (register or constant size, alignment up to `2^30`,
    `%r11` scratch, the word below `%rsp` read first and every page probed, `ud2` on a size
    that would wrap), `Frame.alloca`, `Frame.mark`/`release`; a dynamic frame forces the frame
    pointer. **Proved:** `dynAllocProg_spec` (the probe loop by induction; memory in the
    reservation untouched), `dynBlock_le`/`dynBlock_aligned`/`dynTarget_aligned`,
    `mark_dynAlloc_release` (release restores the mark), `FrameInvD.dynAllocProg` (static
    slots from `%rbp` and their contents unaffected), `leave_dyn_spec` and
    `function_correct_dyn` (prologue, any `FrameInvD`-preserving body, epilogue from `%rbp`,
    `ret`: `SysV.Call` to `SysV.Ret`), for a slot area of any size (`probedAlloc_spec`).
    `enter_spec_gen` covers dynamic configurations of any size.
  - **Stack protector:** `FrameConfig.stackProtector` (canary above every slot, below the
    saves: `canary_between`), canary store and check from `%fs:0x28`,
    `Frame.protectedEpilogue`, `Frame.functionWith` with the `__stack_chk_fail` path
    (`CodeModel.call`: through its GOT slot). **Proved:** `canaryStore_spec`, `canaryCheckProg_rbp`/`_rsp` (`ZF` iff intact),
    `canaryCheck_contract` (intact: falls through; overwritten: reaches the failure call),
    and `function_correct_dyn_sp` (a protected dynamic frame with the store, check and
    failure path in the program: intact returns with `SysV.Ret`, overwritten reaches `fail`).
    `--stack-protector` / `Target.stackProtector`: `check` requires the canary check before
    every `ret` (`Hardening.protectorIssues`, `CheckedProgram.stackProtected`).
  - **CET:** `endbr64` at function entry (`FnOptions.endbr`, `Target.fnOptions`); the
    shadow-stack checker `Hardening.shstkIssues` (abstract interpretation of `%rsp` with a
    fixed point at labels), and the SHSTK note bit exactly when every function passes.
  - **Tests:** `tests/HardeningTests.lean` and `tests/BlockInvariantsTests.lean` (block
    clobbers, footprints and results from random states, CFI rows) in `lake test`; the frames
    harness with protected frames, `endbr64` and constant sizes; `tests/dynstack/run.sh`
    (VLA loops, `alloca`, unwinding, guard pages, three code models; nightly `long`);
    `tests/hardening/run.sh` (`GNU_STACK`, note bits and their AND at link, IBT targets,
    stack smashing through glibc's and a replacement `__stack_chk_fail`).
  - **Deferred:** the protector composition for static frames (`function_correct`; only the
    dynamic one is proved); the overflow (`ud2`) path of `dynAlloc` is excluded by the contract's
    side conditions rather than proved to trap; `Verified` wrappers for the dynamic blocks;
    the hardening checkers have no correctness theorems (tested only); realignment, the static
    theorems for frames of a page or more and the CFI remain unverified (harness only).
  - **Review fixes (after 24f87c2):** the SHSTK checker is conservative by design, and every
    rule is listed in `docs/ASM.md` "Hardening". The protector check needs the saved canary
    and the full load-and-compare. Indirect jumps are allowed only as a tail call at entry
    depth or as a validated table dispatch. Local non-entry calls and call/pop turn SHSTK
    off. A fall-through into an entry needs the entry state. The checker covers every store
    and treats a store at unknown depth as a possible hit. Unknown bytes or words in code
    turn SHSTK off. `dynAlloc` with a zero distance touches nothing. `Frame.alloca` needs
    `FrameConfig.alloca`, which refuses mark and release. The protected composition
    `function_correct_dyn_sp` is proved. Fixture failures now fail `HardeningTests`.
  - **Review fixes, round 2 (after c1aebe9):** the SHSTK checker is smaller and more
    conservative, and `docs/ASM.md` "Hardening" lists every form that turns SHSTK off.
    - Indirect calls and indirect jumps are refused, except `Jump.tableChecked`'s exact
      dispatch with its bounds check. The table must be defined once in `.rodata`. The
      taken-address analysis is gone, and the table index is built in one pass.
    - A call forgets every mark, so a `Frame.release` after a call turns SHSTK off; the
      frames harness expects that.
    - `pop` to memory, register-offset bit-string stores and stores at a narrow address
      size are refused.
    - A `lea` that may point into the return-address slot is refused, and so is a copy of
      `%rsp` while it may point at the slot.
    - Code sections are scanned as concatenated entries.
    - Opaque bytes forget the protector facts.
    - A local `__stack_chk_fail` is an ordinary function.
    - `movss` and `movsd` stores count as 4 and 8 bytes.
    - The protector scan keeps marks across calls, trusting callees with their own
      arguments.
    - `function_correct_dyn_sp` keeps the canary-dependent outcome (with
      `function_correct_dyn_sp_intact`).
    - A deterministic zero-distance `dynAlloc` test runs with nothing readable below
      `%rsp`.
    - The hardening harness's function-pointer call `h_frame` moved to the IBT-only objects.
  - **Review fixes, round 3 (after fb5e3a4):**
    - A taken address of a local code label, or into a function, turns SHSTK off. So does a
      reference to a jump table other than by its recognised dispatches.
    - Unmodelled stores forget the canary and marks.
    - Reached opaque bytes are a protector error and reset the stack state.
    - `codeGroups` is a single pass.
    - Tables split across `.rodata` entries are documented as unrecognised.
    - The local `__stack_chk_fail` fixtures have valid symbol tables and are checked through
      `emit`.
  - **Review fixes, round 4 (after f645959):**
    - Every indirect jump turns SHSTK off, `Jump.tableChecked`'s dispatch included, so code
      with switch tables gets no SHSTK. The table machinery is now used only by the protector
      scan, which follows the dispatch into its cases.
    - Code addresses: the only accepted non-branch references to a code label are
      `leaq f(%rip)`, `movq $f`/`movl $f` (non-PIC) and `.quad f`, with addend 0 and `f` a
      function entry. They are classified by the whole operand.
    - Reachability is tracked apart from the stack state. Lost stack facts on a reachable path
      are a protector error, and a lost fall-through is not joined away at a label.
    - Marks come only from 64-bit-address-size stores with base `%rsp` or the frame pointer
      and no index. A write of `%rsp` at a narrow address size is refused.
    - `codeGroups` gathers section indices and flattens each group once.
    - The hardening harness's switches moved to the IBT-only objects. Their IBT check runs on
      the linked incompatible outputs.
  - **Review fixes, round 5 (after 4b8f7e3):**
    - The protector accepts an unrecognised reachable indirect jump only as a tail call at
      the entry depth after the canary check; otherwise it reports an error at the jump.
    - The state-independent SHSTK refusals are a syntactic pass over every instruction of every
      code section, reached or not: indirect jumps and calls, unnamed or local-label call
      targets, and unmodelled stores.
    - The invalid-dispatch tests assert the diagnostic at the dispatch. Disabling the
      protector error for lost edges fails 17 tests.
  - **Review fixes, round 6 (after 6a75144):**
    - The tail-jump exception is gone. Every reachable indirect jump, or relative jump to an
      unnamed address, that is not a recognised dispatch is a protector error at the jump,
      also after lost stack facts.
    - `stos` and `movs` at a 32- or 16-bit address size, with `rep` or not, are syntactic
      SHSTK refusals.
    - An unnamed relative jump gives one SHSTK issue. The 32-bit dispatch test asserts the
      error at the jump. Disabling the lost-edge or the untracked-jump protector error fails
      7 and 13 tests.
  - **Review fixes, round 7 (after 02a5f7e):**
    - The documented replacement for an indirect tail call is an ordinary indirect call while
      the frame is live, then the canary check, epilogue and `ret`. A positive protector test
      covers that sequence.
    - A direct branch from a reachable point with lost stack facts makes its local target
      reachable with lost facts. So an indirect jump downstream gets its own jump-site error.
    - A relative jump or call to `label + offset` gives one SHSTK issue, the syntactic one.
  - **Review fixes, round 8 (after 31956f8):**
    - The relative-branch suppression in the code-reference check applies only in code
      sections. Outside them, a branch to `label + offset` is still a code reference.
    - The documented indirect-tail-call replacement lays out its own aligned outgoing
      argument area, clear of the canary.
    - New tests:
      - a lost jump joining an earlier known jump to the same target;
      - a `call label + offset` with its only call-site issue;
      - a branch outside code.

      Mutation-checked: ignoring targets already in `sc.jumps` fails the first; suppressing
      in every section fails the last.
  - **Ported to main (milestones 6-8):** `CodeModel.call` now calls a name defined elsewhere
    through its GOT slot (`call *f@GOTPCREL(%rip)`), so the failure path does too. The
    hardening checks treat such a call as a direct call to `f` (`gotCallTarget`), including
    the call to `__stack_chk_fail`. The frames harness's `check_cfi.py` (rewritten in
    milestone 6) knows that the `je` of `dynAlloc`'s zero-distance skip is not taken after a
    distance that is certainly nonzero, and that a GOT call to `__stack_chk_fail` does not
    return.
  - **Review fixes (PR #19, after 5023262):**
    - A GOT call is a named call only at the 64-bit address size (`call *f@GOTPCREL(%eip)` is
      an unknown indirect call).
    - That `__stack_chk_fail` binds to the C runtime's non-returning handler is an explicit
      trust assumption (`docs/ASM.md`, "Hardening"; Notes for consumers).
    - The protector check refuses the calls it recognises as entering local non-entry code
      (named, or through the GOT at the 64-bit address size) and relative calls to unnamed
      addresses; it follows no call, and assumes an accepted indirect call enters a
      function at its entry.
    - Marks are recorded only into, and dropped once their slot is not known to be at or
      above, `%rsp`.
    - `check_cfi.py` takes callees from the object file's relocations, accepts only the exact
      `__stack_chk_fail` as non-returning, and drops prefixes (`addr32 call`); two self-tests.
    - New tests: GOT calls at a 32-bit address size, the GOT noreturn call against a
      returning one at a join, a GOT call to a local function entry against a GOT load of it,
      the protector's local calls, stale and unbounded marks; a protected early-live directed
      frame; `c_twice`'s `endbr64` in the executable that defines it (with a negative
      control); the note-clearing check against a positive baseline (skipped otherwise).

- **Milestone 7: interface** (branch `m7-interface`; `docs/ASM.md`, "JSON", "The phase-safe
  API", "The CLI"):
  - **JSON format, version 1** (`X86Asm.Json.*`): `Program.toJson`/`fromJson` and
    `toJsonString`/`fromJsonString` for `Program x86_64`, every section, symbol, item, CFI
    directive and `.loc`, and every Kraken `Operation`/`AvxOperation` constructor with its
    operands and `ConstExpr` (sym modifiers included). Unknown versions, formats,
    architectures and fields are refused; errors carry the JSON path. JSON Schema
    `schema/program.schema.json` (draft 2020-12).
  - **Proved:** `JsonFmt.fromJson_toJson : Program.fromJson p.toJson = .ok p` for every program
    (and `X64.decInstr_encInstr` for every instruction), at the `Lean.Json` level. The text
    layer (Lean core's JSON printer/parser) is tested on generated programs covering every
    constructor (`tests/JsonTests.lean`, in `lake test`).
  - **Phase-safe API** (`X86Asm.Interface`): `Target` (code model, features, CET and its
    landing pads, initial-exec TLS in PIC, stack protector), `check : Target → Program x86_64 →
    Except (Array Error) CheckedProgram` (structural checker, instruction checker, `jrcxz`
    reach bounded at the largest layout, link checker, CET: code addresses must name their
    label, and landing pads are required at global and weak symbols in code and at every
    address-taken code label), `print`, `emit`, `emitJson`. `CheckedProgram` has a private
    constructor and carries the proof; lemmas `wellFormed`, `checkLink`, `instr_ok`,
    `branchRange`, `landingPads`, `namedCodeAddresses`, `check_ok_iff`.
  - **CLI** `lean-verified-asm input.json -o out.s [--pic|--pie] [--features=...] [--cet]
    [--stack-protector] [--peephole] [--emit=asm|obj]`: the whole pipeline; documented exit
    codes 0–5; no option gives "not yet supported" any more (exit 2 is kept for options to
    come; `--peephole` landed in milestone 9, `--stack-protector` in milestone 11 and
    `--emit=obj` in milestone 12). The output is written only after `check` passes, flushed explicitly, every
    write and the flush checked; a failure is exit 5, and the output may then be partial.
  - **Tests:** `tests/json/run.py` (CI): schema validation, with exact numbers, of 11 valid and
    43 invalid fixtures (each invalid one with its expected exit code and error, from the
    schema, the decoder or the checker) and of 30 generated programs; the CLI on 67 fixture
    cases and the checkable generated programs (jump tables and constant pools in every code
    model and CET mode), each run twice and compared byte for byte, assembled with
    `as --fatal-warnings`; `hello.json` linked and run (PIE and non-PIE); the DWARF line table
    of `debug_lines.json` (two `util.c` in different directories) gives every instruction the
    full path, line and column of its `.loc` (`readelf --debug-dump=rawline`); the IBT note
    under `--cet`; exit 5 on `/dev/full` and under a file-size limit (`SIGXFSZ` ignored; under the default disposition the process is killed by `SIGXFSZ`, untested).
    `lake test`: text round
    trip, the nesting limit, exact integers, version refusal, diagnostics, determinism and
    constant-pool label order. `tests/cli-smoke.sh`: exit codes, and the peephole rewrites in both the
    `--peephole` source and the `--emit=obj --peephole` object.
- Kraken program types and printer via `import X86Asm.Kraken` (this PR): Kraken's
  `Kraken.X64.Program`/`Directive`/`Instr` and `Kraken.X64.toATT`, from the pinned fork commit
  (`3c7208bc7`).
  The structured program type with sections and symbols is below.
- Program layer (milestone 4 part 1, PR #4), documented in `docs/ASM.md`:
  `X86Asm.Program` (`Program x86_64`: sections of items over Kraken directives, a symbol
  table with binding/visibility/type/definition), `Names` (validity, quoting, `LabelGen` local
  labels), `x86_64 : Arch` (`X86Asm.Program.X86`: rendering hooks, operand-form checks,
  `Item.symModified` for `@GOTPCREL`/TLS data words), `Program.print : Program A →
  PrintOptions → String` (GNU `as` source with `.note.GNU-stack` and the optional CET/IBT note),
  `Program.check : Program A → List CheckError` (structural checks).
- Code models and link model (milestone 4 part 2, branch `m4-link`), documented in `docs/ASM.md`:
  `CodeModel.access`/`tlsModel` and the emitters `CodeModel.dataAddr`, `dataLoad`, `call`,
  `funcAddr`, `tlsAddr` (`X86Asm.Program.CodeModel`: direct, PC-relative, or through the
  GOT, calls included; local-exec, initial-exec, general- and local-dynamic TLS),
  `Program.checkCodeModel` (the code-model rules: no direct references to preemptible, common or
  undefined weak symbols, no absolute references in PIE/PIC code or read-only data, dynamic
  relocations only in allocated writable data, no folded references to weak symbols or into
  mergeable sections, narrow branches bounded, TLS models and the flags-preserving
  initial-exec form, local-dynamic only in shared libraries, no dynamic TLS for undefined weak
  symbols, the dynamic TLS sequences, `@PLT` only on branches to present symbols) and
  `Program.checkLink` (also the emitted relocations);
  `X86Asm.Link.LinkModel` (bindings and interposition including TLS, GOT, PLT entries, TLS
  blocks, the Kraken `SymbolResolver`), the lowering theorems for every destination register
  (`Link.dataAddr_correct`, `dataLoad_correct`, `call_correct`, `funcAddr_correct`,
  `tlsAddr_static_correct`) and the range theorem for emitted relocations
  (`X86Asm.Program.relocs_ok`); the link oracle (`tests/link-oracle.sh`, including the
  executables against a provider library, with no copy relocations) and a mutation check of
  the rules (`tests/link-mutations.py`, nightly). Undefined weak thread-local symbols are
  rejected (no sound access sequence), and narrow branches whose range the checker cannot bound
  are over-rejected.

- **The shared System V argument classifier** (branch `m5-calls`, milestone 5):
  `X86Asm.Call.Types` (now `VerifiedAsm.Call.Types`; `CType` with explicit layout,
  `Layout.struct`/`Layout.union`; Lean core only), `X86Asm.Call.Classify`
  (`Call.classifyType : CType → List ArgClass`, `Call.classify : Signature → List CType → CallLayout` with per-argument registers or stack
  slots, return locations, hidden return pointer, `%al`), `X86Asm.Call.Properties`
  (no register twice, ≤ 6 INTEGER / ≤ 8 SSE, stack slots aligned and disjoint).
  `X86Asm.Call.Varargs`: save-area and `va_list` layout, `Varargs.Start.ofSignature`,
  and the `Varargs.spill` and `Varargs.start` instruction sequences. See `docs/CALLS.md`.

- Frames (milestone 5, `import X86Asm.Frame.Spec` and `X86Asm.Frame.Body`; see `docs/FRAMES.md`):
  - `X86Asm.Verified` provides `Clobbers`, `Fragment` (a program, CFI and clobbers) and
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
  - `function_correct_grun` (`X86Asm.Frame.Body`, with guarded runs from
    `X86Asm.Guarded`): the procedure inside a whole program (with the procedures it
    calls), for any body with a guarded run (`GRun`) from the frame invariant to the frame
    invariant. Calls go through `call_rule`, against the callee's contract in the whole
    program up to the first state at the return address with the post-return `%rsp`
    (`Returned`; not necessarily the first transfer back to the caller), with live slot
    contents `FrameInvS` carried across; direct, register and memory-indirect targets are
    covered; `BodyPart.ok` rejects targets with relocation modifiers (`f@PLT`,
    `*f@GOTPCREL(%rip)`: the frame rules use the default resolver) and relative forms other
    than `f - after_current_instruction` and integer displacements (`normTarget`). Every
    `call` executed has
    `%rsp ≡ 0 (mod 16)`. `function_correct_calls` is the form for bodies built from
    call-free segments and calls (`PartsSpec`). `X86Asm.Frame.CallExample` proves a
    procedure that spills its argument across a call to a local helper, one that calls
    through `call *(%rax)`, and one that calls on one side of a `je` only.
  - Realignment, probed frames of a page or more and the CFI are unverified (TODO,
    milestone 8) and are tested by the `tests/frames/run.sh` harness. The dynamic area is
    proved in milestone 11 (above).

- Encoder, decoder and checker (milestone 3; scalar SSE above):
  `X86Asm.Encode.encode : Kraken.X64.Instr → …` (bytes plus fixups),
  `X86Asm.Decode.decode`, `X86Asm.Check.checkInstr`; every integer family including
  `bt`/`bts`/`btr` and `notrack`, the legacy SSE moves and packed operations, and the GOT, PLT
  and TLS relocations (`@GOTPCREL` as `GOTPCREL`/`GOTPCRELX`/`REX_GOTPCRELX` like GNU `as`,
  `@PLT`, `@gottpoff`, `@tlsgd`, `@tlsld`, `@tpoff`, `@dtpoff`); forms and rejection rules in
  `docs/ENCODING.md`.

## Milestone 6: remaining building blocks (branch `m6-blocks`)

Every block is a Lean function returning a `Verified` fragment (label-closed) or a `Linked`
fragment (refers to outside labels: tables, pool entries, case labels), with explicit
clobbers and a Kraken `FragmentSpec`-style contract; each is specified in `docs/ASM.md`,
"Building blocks". Kraken gaps found: `docs/KRAKEN.md`, "Kraken gaps found by milestone 6" (a summary and three sections).

- **Block copy and set** (`import X86Asm.Block.Spec`; see `docs/ASM.md`,
  "Block.copy and Block.set"). `Block.copy : CopyArgs → Except String (Verified CopyGhost)`
  and `Block.set : SetArgs → Except String (Verified SetGhost)` take a known size and
  alignment between `disp(%base)` operands. Below `repThreshold` (default 128) they emit an
  unrolled list of 8/4/2/1-byte moves through a scratch register (`moves`, proved to tile
  `[0, n)` and, without misaligned accesses, to be naturally aligned). From the threshold up
  they emit `rep movsq/movsb` or `rep stosq/stosb`. A set's fill is an immediate byte or a
  register holding the byte replicated eight times. `CopyArgs.spec`/`SetArgs.spec` are proved
  for both forms at every size below 2 GiB (the checked constructors accept the unrolled form up
  to 4096 bytes, see below; larger sizes only with a threshold selecting rep): Kraken separation logic with source and
  destination disjoint, DF clear as a precondition, the frame predicate `R` on the rest of
  memory preserved (`R := Eq m` for byte-for-byte), and
  `Clobbers.Agree` (scratch only, or `%rsi %rdi %rcx` (+`%rax` for a set); no flags). The
  checked constructors reject register aliasing that breaks the code, and unrolled requests
  above `maxUnrolled` (4096 bytes; the move list is built by non-tail recursion; no automatic
  switch to rep: such a request is rejected unless its threshold already selects rep). Tests:
  `lake test`
  (`tests/BlockTests.lean`) and the GCC-linked harness `tests/blocks/run.sh` (every size 0 to
  512 at every alignment 1 to 16 against `memcpy`/`memset`, with canaries and register, flag
  and DF checks). 16-byte SSE moves are not used, and overlapping copies are outside the
  contract.
- **Jump tables, the constant pool and linked fragments** (`docs/ASM.md`, "Linked
  fragments", "Jump.table", "Const.loadFloat and the constant pool"):
  - **Proved.**
    - `X86Asm.Linked`: `Linked G`, building blocks that refer to labels outside themselves
      (externs, out-of-line `DataBlock`s, label addresses from a `Resolves` hypothesis, memory
      images as explicit `DataImage` conjuncts), with a contract at every position of every
      unit (`Sub prog W i`), whose assertions see the layout the unit induces on the fragment,
      linked against every symbol resolver; contracts require every encoded displacement to
      fit at the fragment's actual addresses (`RipFits`, `AbsFits`); composition with
      `Verified` fragments both ways at the induced layouts (`Verified.toLinked`,
      `Linked.seqWith`/`seq`, `thenVerified`, `thenLinked`; a `Verified` fragment must be
      `ResolverFree`, `rfl` per directive, and `step1_withResolver_of_free` lifts its runs to
      every resolver). `Link.Runs.thenLinked` chains `Link.Runs` code and a linked fragment in
      one execution (`Link.gotLoad_then_loadFloat`: a GOT load, then a pool load).
    - `Jump.table` (absolute `.quad` table and `jmp *jt(,%idx,8)` for `nonPic`; relative `.long`
      table and `lea`/`movslq`/`lea`/`jmp *%reg` for every code model; CET `off`/`notrack`/
      `endbr`): `Jump.table_jumps`, the run reaches the indexed case label's address, memory and everything
      outside the clobbers unchanged, for symbolic index and scratch registers and every table
      length, with the `jmp`'s/`lea`'s displacement fitting as a precondition. The
      bounds-checked `Jump.tableChecked` (`cmpq`/`jae` to a default): `Jump.checked_runs`.
      Under `Cet.endbr` the cases are the fragment's `landingPads`, checked by
      `Program.checkLandingPads` (`missingLandingPad`; linear, one index of the labels;
      `lock endbr64` and labels in non-allocated sections are not pads; tested positively and negatively in
      `tests/JumpTests.lean` and by the harness).
    - `Const.loadFloat` (`movss`/`movsd .LCPn(%rip)`): `Const.loadFloatAt_loads`, low 32/64 bits
      the pattern, the rest of 127:0 zero, 511:128 and every other register and memory unchanged,
      for every legacy `%xmm` register and every constant, with the pool entry within the
      `movss`/`movsd` displacement's range as a precondition. The pool (`Const.Pool`, mergeable
      `.rodata.cst4`/`.rodata.cst8`): `Pool.intern_intern`, `labelOf?_intern_self`,
      `labelOf?_intern`, `labelOf?_mem_sections`.
  - **Tested only.**
    - The CET properties: Kraken ignores `notrack` and treats `endbr64` as a no-op, so IBT
      cannot be stated. `tests/jump-harness.sh` checks the IBT property note (objects and linked
      outputs), `notrack` on every indirect `jmp`, and that every table entry of the linked
      outputs lands on `endbr64` under `Cet.endbr`.
    - The relative entries and the displacements fitting in 32 bits (`EntriesFit`, `CodeFits`,
      `RipFits` are hypotheses of the contracts; the assembler and linker check them).
    - Differential runs against GCC-compiled C switches (abs: `nonpic`; rel: `nonpic`, `pie`,
      shared library; all CET modes) and bit-exact loads of special and random constants
      against C (all three code models, with and without CET); deduplication by section sizes;
      no `TEXTREL`; the absolute form fails to link with `-z text`.
    - Bits 511:128 being preserved is proved, but not tested (the harness is SSE-only).
    - `Const.zero` (`xorps %xmm, %xmm`; `X86Asm/Const/Zero.lean`): `Const.zero_spec`, bits
      127:0 cleared, 511:128 and everything else (flags included) unchanged, which is
      `FloatConst.Loaded` for +0.0 at either width (`zero_loaded`); a closed, resolver-free
      `Verified` fragment, linked by `Const.zeroLinked` (`Verified.toLinked`).
      `Const.loadFloat` emits it for +0.0 and leaves the pool alone (`loadFloat_zero`;
      -0.0 and everything else are pool loads, `loadFloat_pool`), with one contract for both
      forms (`loadFloat_pre`, `loadFloat_post`, `loadFloat_clobbers`,
      `loadFloat_fallsThrough`). The harness's +0.0 loads run as `xorps` and match C.
  - **Deferred.**
    - Distinct pool indices give distinct labels: not proved (no `Nat.toString` injectivity in
      core); `Program.check` rejects duplicate labels.
    - Proofs of the linked blocks are by hand-stepping, not `kstep` (Kraken cannot step a
      symbolic register or position).
- **Builtins and Select** (`import X86Asm.Builtin.Spec`,
  `X86Asm.Select.Spec`; see `docs/ASM.md`, "Builtins" and "Select"):
  - `Builtin.bswap` (16 bits by `rolw $8`, 32/64 by `bswap`), `Builtin.clz`/`ctz` (by
    `lzcnt`/`tzcnt` under the `lzcnt`/`bmi1` features, else by `bsr`/`bsf` + `cmovz` with a
    scratch register), 16/32/64 bits, defined result `w` at zero; `Builtin.trap` (`ud2`);
    `Select.gpr` (`cmov<cc>`, 16/32/64 bits) and `Select.xmm` (a branch around `movaps`,
    `%xmm0`–`%xmm15`), every condition code.
  - Proved, for any registers, every width and condition code and every layout, as `Verified`
    fragments with explicit clobbers: each computes the specified function (`BitVec.clz`/`ctz`,
    the byte swap, the selected value, with the exact effect on the destination's upper bits)
    and changes nothing outside its clobbers (`bswap_spec`, `clzBsr_spec`, `ctzBsf_spec`,
    `clzLzcnt_spec`, `ctzTzcnt_spec`, `Select.gpr_spec`, `Select.xmm_spec`). `trap`: the step at
    a `ud2` is the `#UD` fault, it has no successor, and the fragment has no fall-through
    contract (`step_ud2`, `ud2_stuck`, `eventually_of_ud2`, `trap_no_fallthrough`); its
    composable contract is terminal (`Builtin.Terminal`, `trapTerminal`, `Verified.seqTerminal`,
    `Terminal.run_in`: the run reaches the `ud2`, where it faults). `clz`/`ctz` reject `%rsp` as
    the baseline scratch register.
  - `Builtin.fabs`/`fneg` (`X86Asm/Builtin/Float.lean`), `float` and `double`: the mask
    built in a scratch GPR (`movl`/`movq` of an immediate, `bswapq` for the 64-bit masks), moved
    to a scratch `%xmm` (`movd`/`movq`) and applied with `andps`/`andpd`/`xorps`/`xorpd`. No
    memory, labels or flags. Proved (`fabs_spec`, `fneg_spec`, for every register choice with
    the vector scratch `≠` the destination): bits 127:0 of the destination become
    `x &&& absMask` or `x ^^^ signMask`; the low lane loses or flips its sign bit
    (`absValue_lane`, `negValue_lane`); bits 511:128 kept; only `tmp`, the scratch and the
    destination change. The checked constructors reject `%rsp` and scratch = destination.
  - `Builtin.fmaVerified` (`X86Asm/Builtin/Fma.lean`, C's `fma`/`fmaf`): see "FMA3 scalar forms
    in the encoder" above.
  - `X86Asm.Step`: lemmas stepping register-to-register instructions with symbolic
    registers (including `movd`/`movq` into `%xmm` and the four SSE bitwise forms used), for
    later blocks.
  - Tested by `lake test` and `tests/builtins/run.sh` (GCC-linked: GCC's builtins, C ternaries
    for every condition code, C's `fabsf`/`fabs` and negation on bit patterns including NaNs,
    infinities, zeros and subnormals, `Const.zero`, preserved registers and flags, `SIGILL`).
  - **Deferred** (Kraken gaps; `docs/KRAKEN.md`, "Kraken gaps found by milestone 6 (builtins
    and select)"):
    - ~~`fmin`/`fmax` and the `uint32`/`uint64` ↔ `float`/`double` conversions~~: they
      needed scalar SSE (`minss`/`minsd`/`maxss`/`maxsd`, `ucomiss`/`ucomisd`,
      `cvtsi2ss`/`cvtsi2sd`, `cvttss2si`/`cvttsd2si`, `addss`/`addsd`/`subss`/`subsd`), now in
      Kraken and the encoder (milestone 3); built (the `fp-blocks` entry above).
- **PIC and interposition harness** (`tests/pic-harness.sh`,
  `docs/ASM.md`, "Code models"): generated `pic` shared libraries (random own data, functions
  and TLS of every binding, visibility and interposer; references to the executable, another
  library, libc's `strlen` and `environ`, and undefined weak symbols) loaded from GCC `-no-pie`
  and `-pie` executables and by `dlopen`, with lazy and eager binding. Every address, load,
  call and TLS access agrees with C; default-visibility symbols are interposed by the
  executable or an earlier library, protected and hidden ones are not; no `TEXTREL`; GOT
  relocations exactly for the preemptible symbols. Tested only (the lowering theorems cover
  the code itself). It found no code-model, checker or printer bug. Protected data cannot be
  copy-relocated into a GCC executable, nor a protected function's address taken by a
  `-no-pie` one: `ld` 2.41 rejects both, and the harness checks that it does.
- **Milestone 6: deferred, in summary.**
  - ~~`fmin`/`fmax` and the unsigned integer ↔ float conversions~~: built (the `fp-blocks`
    entry above).
  - The CET properties of `Jump.table` at run time (Kraken does not model IBT): tested only;
    the landing pads' presence is checked (`Program.checkLandingPads`) but not part of the
    contract. The 32-bit fit of relative entries and of the displacements is a hypothesis of
    the contracts (the linker checks it).
  - A syntactic criterion for `ResolverFree` (no `.sym` modifier implies resolver
    independence) is not proved: it needs a case analysis of all of Kraken's instruction
    semantics; `ResolverFree` is proved per directive by `rfl` instead.
  - 16-byte SSE moves in `Block.copy`/`Block.set`; overlapping copies (outside the contract).

## Milestone 8: proofs (branch `m8-encoder-proofs`), in progress

- **Encoder inverse, proved for every family:** `Decode.encode_resolve_decode`: if
  `encode i bs movabs = .ok f` and `f.resolve L pc R = .ok bytes`, then `normalise L pc i bs
  movabs R = .ok n'` and `decodeList bytes = .ok (n', bytes.length)`, for every instruction,
  layout, address and modifier resolution; `checkInstr_resolve_decode` for the checker. `encodeBody_inverse`
  covers all 69 `encodeBody` arms: 68 per-form theorems (`X86Asm/Decode/Inverse/`), and the
  final, always-failing arm closed by contradiction, over shared lemmas for
  prefixes, REX, ModRM/SIB/displacements, immediates and relocation fields. Only `propext`,
  `Classical.choice` and `Quot.sound`. See `docs/ENCODING.md`, "The inverse theorem".
- **Checker exactness:** `checkInstr_ok_iff`, and an iff for each rejection class
  (`checkInstr_unsupported_iff`, `checkInstr_unencodable_iff`,
  `checkInstr_featureDisabled_iff`).
- `encodeNorm` is split into `encodeChecks` and `encodeBody` (behaviour unchanged) for the proof.
- Not covered by the theorem: whether `lower`/`normalise` is the intended reading of a Kraken
  instruction (the round-trip test checks only consistency, since both sides use `lower`; the
  encoding oracle's GNU `as`/`objdump` comparison checks the reading on sampled inputs), and the
  agreement of the relocation formulas and overflow ranges with the linker's (not validated
  systematically: the oracle compares relocation metadata with `as`'s and resolves both with our
  own `Fragment.resolve`; there are spot checks from GNU `ld` probes and the PC16/PC8 boundary
  unit tests). The other milestone-8 proofs (CFI, the remaining contracts)
  are not started on this branch.

## Milestone 10: atomics and thread-local storage (branch `m10-atomics-tls`)

Specified in `docs/ASM.md`, "Atomics" and "Tls.address"; Kraken gaps in `docs/KRAKEN.md`,
"Kraken gaps found by milestone 10".

- **Atomics** (`import X86Asm.Atomic.Spec`, `.Wide`, `.Lib`; `X86Asm.Link.LibAtomic`).
  C11 load, store, exchange, read-modify-write (add, sub, and, or, xor, nand, result used or
  not), compare-exchange (strong and weak) at 1, 2, 4 and 8 bytes, with every memory order
  C11 allows (`Order`); `Atomic.fence`. Every 16-byte access goes through libatomic by default
  (`Atomic.libCall` with a 16-byte `LibSpec`:
  `__atomic_{load,store,exchange,compare_exchange,fetch_<op>}_16`), as GCC
  does; inline `cmpxchg16b` load, store/exchange, compare-exchange and fetch_op (`Feature.cx16`)
  are an explicit opt-in (`inline16 := true`), correct only when every access to the object
  uses a compatible atomic implementation (no software lock the inline code does not take). Other sizes use the generic entry points. Invalid C11 order
  combinations are rejected (libatomic calls and the inline store), and a CAS's expected slot is
  required and must not overlap the object. Contracts
  are sequential (Kraken has no memory model; `lock` has no effect in it): values, not atomicity
  or ordering; the `cmpxchg` loops are total correctness under that semantics. The libatomic
  calls are proved through the return at the call boundary (`libCall_through`, and per entry
  point `load16_through` … `cas_through`, each about calls whose `LibSpec` is its operation),
  each entry point's behaviour an explicit callee contract that appears only as the premise of
  an inner implication and starts with what the entry point requires (16-byte alignment; the
  generic operands as long as the size argument), which the call is shown to establish.
- **`Tls.address`** (`X86Asm.Tls`): local-exec, initial-exec (`iePic` opt-in under `pic`),
  general- and local-dynamic by code model and preemptibility; an undefined weak (possibly
  absent) thread-local symbol is rejected. Static models proved against the link model; dynamic
  ones at the call boundary (`X86Asm.Link.CallOut`): the code reaches `__tls_get_addr` in a
  System V entry state with `%rdi` at the GOT pair, and every return state satisfying its ABI
  contract (`TlsGetAddrRet`, a premise, not a hypothesis) gives the symbol's address;
  `tlsGetAddrRet_exists` and `sampleModel_hyps` show the hypotheses can hold. These are
  conditional results: the callee contract is a premise; the frame `R` must hold again after
  the call (predicate preservation), so it may assert only facts the runtime preserves (not,
  say, the exact contents of the DTV across a first access); and all TLS theorems are about
  resolved directives (the link model's values), not about ELF relocation fitting or `ld`'s
  relaxations. Local-dynamic is proved for the emitted sequence in this sense. The
  general-dynamic theorem is about the sequence without its padding prefixes (`gdCore`), which
  Kraken does not execute: the emitted padded code is not proved (bytes checked against gcc by
  `tests/tls/bytes.sh`; Kraken gap 1, a candidate fork change).
- Harnesses: `tests/atomics/run.sh` (pthreads races and the store-buffering test; per-thread
  generators and counters), `tests/atomics/compare.sh` (against `gcc -O2 -S`, including the
  libatomic calls and their order and size arguments, the full set of wrappers, with
  mutation self-tests; checks the
  seq_cst fence is `mfence` and that no wrapper is missing), `tests/tls/run.sh` (three code
  models, two threads, a GD/LD-only `dlopen`ed library without `STATIC_TLS`, GD/LD relaxation by
  ld, weak symbols rejected).

Notes for consumers:
- Objects must be naturally aligned; 16-byte objects 16-byte aligned. A 16-byte atomic load
  needs writable memory, inline (it is `cmpxchg16b`) or through libatomic (`__atomic_load_16`
  may use `cmpxchg16b`), unless the runtime is known not to write. `%rbx` is used by the inline
  16-byte blocks and is callee-saved.
- Where the results are, by block (`w` the operand width, 8 to 64 bits; only the bits named
  are results, the rest of each register is not):
  - inline fetch_add/fetch_sub (`lock xadd`, 1 to 8 bytes only) return the old value in the
    low `w` bits of their source register; the inline loop-based fetch_op returns it in the low
    `w` bits of `%rax`, and the inline 16-byte fetch_op (`inline16`) in all of `%rdx:%rax`;
  - inline compare-exchange, narrow and 16-byte, returns the flag in the **low byte** of `res`
    only (1 on success, 0 on failure; `sete`, bits 63:8 of `res` keep their old value, so test
    the byte, not the register); the observed value is in the low `w` bits of `%rax` (narrow)
    or all of `%rdx:%rax` (16-byte, `inline16`);
  - the libatomic calls: `__atomic_load_16`, `__atomic_exchange_16` and
    `__atomic_fetch_<op>_16` return the (old) value in `%rdx:%rax`; both compare-exchange entry
    points (`__atomic_compare_exchange_16`, the generic one) return **only** the flag, in `%al`,
    and on failure write the observed value to the expected slot: read it there, the other bits
    of `%rax` and `%rdx` are unspecified; the generic load and exchange return through the
    `ret` buffer.
- An object accessed through libatomic must always be (it may use a lock). Opt into the inline
  16-byte blocks only if every access to the object, in every unit and library, uses an atomic
  implementation compatible with the inline `lock cmpxchg16b` (16-byte atomic hardware
  accesses, not necessarily that opcode): racing them with a lock-based libatomic tears or loses
  updates. The CX16 feature is enforced by the target-aware `checkInstr`/`X86Asm.check`,
  not by the structural `Program.check`.
- The dynamic TLS models and the libatomic calls are calls: align `%rsp` to 16, expect every
  caller-saved register clobbered, declare `__tls_get_addr` (`Access.symbols`) or the libatomic
  entry point (`LibCall.symbol`).

## Milestone 4: outstanding

- The emitted general-dynamic TLS sequence, with its padding prefixes, is not proved: Kraken
  does not execute the prefix bytes (`docs/KRAKEN.md`, milestone 10 gap 1). Milestone 10 proves
  the unprefixed core (`gdCore`, `generalDynamic_correct`) and local-dynamic
  (`localDynamic_correct`) at the call boundary, conditionally on `__tls_get_addr`'s contract
  (`TlsGetAddrRet`, a premise) and about resolved directives; see milestone 10 above. The link
  oracle runs both.
## Waiting on

- **`lean-verified-c-compiler` milestone 1** (compiler-core skeleton) for the milestone 2
  end-to-end check: kim-em/lean-verified-c-compiler#2.

## Notes

- Kraken is pinned to the `integration` branch (`e250fa0bb`: `ConstExpr.sym` symbol modifiers, the
  AT&T printer encodability fixes, `leavew`, `bt`/`bts`/`btr`, `notrack`, the legacy SSE bitwise
  operations, the scalar SSE operations and packed `addps`/`subps` with lean-hardware-float
  semantics, the FMA3 scalar fused multiply-adds, the AArch64 model in namespace `Kraken.AArch64`
  with `brk`/`udf`, `mrs` of `TPIDR_EL0`, the BTI/PAC hints, `retaa`/`retab`, AAPCS64 stack
  arguments and the GOT and TLS relocation operators, the MXCSR/x87 control-word assumption stated
  on `SysV.Call`, and the float library as `hardwarefloat` from `kim-em/lean-hardware-float`
  `c4fd9b38c`) of `kim-em/kraken`; see `docs/KRAKEN.md`. Program-layer printer gaps still open
  there: quoting (1), operand grouping (2), symbolic unanchored targets (3), modifier placement
  (5), `nopalign` (8); the checker rejects those forms.
- Milestone 2's three feasibility theorems are proved (`X86Asm/Feasibility/`); the
  integration gate waits on kim-em/lean-verified-c-compiler#2.

## Notes for consumers

- **`Item.align` takes the fill (issue #40, breaking).** `VerifiedAsm.Item.align` is now
  `align (log2 : Nat) (fill : AlignFill)`, with no default for `fill`. Write `Item.align k
  .explicit` for the old item (the printer's no-op fill in code, zeros elsewhere) and
  `Item.align k .assembler` for `.p2align k` with the assembler's fill. In patterns, write
  `.align k _` (or `.align ..`) where both fills mean the same, as they do for layout. The
  argument deliberately has no default: Lean fills a default argument into a pattern, so with
  one, an old `| .align k => …` would still compile and match only the explicit form, and
  under a wildcard would silently send `.assembler` items elsewhere. Without it, every old
  construction and pattern is a compile error. A new constructor would have had the same
  silent wildcard problem. JSON is unaffected: `{"align": k}` is the explicit form,
  `{"alignAssemblerFill": k}` the new one.
- **Float library renamed.** This repository gets the float library through Kraken, now as Lake
  package `hardwarefloat` from `https://github.com/kim-em/lean-hardware-float` at `c4fd9b38c`
  (was `x86float` from `kim-em/lean-x86-float`). A consumer that also requires it directly
  must use the same name and a compatible rev, and switch from `x86float` in the same bump:
  requiring both names installs two copies, which fails on duplicate modules. The module
  names (`X86Float`, …) are unchanged.
- **Renamed (milestone 13.1, breaking).** The repository is `kim-em/lean-verified-asm`
  (formerly `kim-em/lean-x86-64-asm`; GitHub redirects the old URL). The Lake package is now
  `lean-verified-asm` (was `lean-x86-64-asm`): a consumer's `[[require]]` needs
  `name = "lean-verified-asm"`. The library and module prefix are `X86Asm` (was
  `LeanX86Asm`; every module and namespace renamed one for one, so `LeanX86Asm.Foo.bar` is
  now `X86Asm.Foo.bar`), and the CLI is `lean-verified-asm` (was `lean-x86asm`). Open branches
  apply the same rename in three parts:
  1. `git mv LeanX86Asm X86Asm && git mv LeanX86Asm.lean X86Asm.lean`;
  2. `scripts/m13-rename.sed` over the tracked files (usage in the file): module and namespace
     names, the library, the CLI and its messages;
  3. by hand, because `lean-x86-64-asm` is also the JSON format name, which must not change:
     the package name on the first line of `lakefile.toml` (`name = "lean-verified-asm"`) and
     the top-level `"name"` of `lake-manifest.json` (`"«lean-verified-asm»"`).
  Unchanged: the
  JSON format name `lean-x86-64-asm` and version 1 (a new version comes with `--target`,
  milestone 13.8), and the `LXA_*` environment variables of the harnesses. **Still planned**
  (later steps of milestone 13): more shared code moves to the core library `VerifiedAsm`
  (below), beside `X86Asm` and an empty `AArch64Asm`; the CLI and JSON gain a target. AArch64
  becomes a first-class target.
- **Core library (milestone 13.2, breaking).** These modules moved, with their namespace
  (`X86Asm.` becomes `VerifiedAsm.`): `X86Asm.Program.{Basic,Names,Print,Check}` →
  `VerifiedAsm.Program.*` (`Arch`, `Program`, `Item`, `Section`, `Symbol`, `SectionName`,
  `CodeModel`, `Program.print`, `Program.check`, `ErrorKind`, `Names.*`, …),
  `X86Asm.Elf.Bytes` → `VerifiedAsm.Elf.Bytes`, `X86Asm.Json.Basic` →
  `VerifiedAsm.Json.Basic` (`VerifiedAsm.JsonFmt.*`), `X86Asm.Call.Types` →
  `VerifiedAsm.Call.Types` (`VerifiedAsm.Call.CType`, …), and from `X86Asm.Interface`,
  `Pos.describe`, `ErrorKind.describe` and `mapOutsideStrings` → `VerifiedAsm.Diagnostics`.
  Consumers `open VerifiedAsm` beside `X86Asm` and import the new module names. `X86Asm.Program`
  (and `Item`, `Section`) is now an `abbrev` for the core type over `x86_64`, so write
  `X86Asm.Program` for `Program x86_64`. The x86-64 functions on non-parametric core types
  are no longer reachable by field notation: write `CodeModel.dataAddr cm …` (also
  `access`, `call`, `dataLoad`, `funcAddr`, `tlsAddr`, `tlsModel`, `kindOk`,
  `preemptibleName`, `indirectName`), `Symbol.nullable s`, `Call.CType.gccRules t`, and so on.
  The same holds for items and sections taken out of a program: even with `p : X86Asm.Program`,
  `p.sections` and `s.items` have the core types (`VerifiedAsm.Item x86_64`), so `it.maxSize`
  no longer resolves; write `X86Asm.Item.maxSize it` (likewise `X86Asm.Item.isInstr it`, …), or
  bind the item at the x86-64 type (`let it' : X86Asm.Item := it`) to use field notation
  (`it'.maxSize`).
- **Neutral helpers (milestone 13.3, breaking).** Now in `VerifiedAsm`, namespace
  `X86Asm.` becoming `VerifiedAsm.`: `RefKind`, `TlsModel`, `Field`, `SymInfo`, `symIndex`,
  `Symbol.nullable`, `CodeModel.preemptibleName`/`indirectName`, `nullableName`, `globalName`,
  `weakName`, `Program.symInfo` (import `VerifiedAsm.Program.CodeModel`); `Item.zeroSize`,
  `sectionPads` and `dedupLabels` (`VerifiedAsm.Program.LandingPads`; `sectionPads` takes the
  landing-pad test); `Frame.SlotSpec`, `Frame.SlotPurpose`, `Frame.alignUp`, `Frame.slotAt`,
  `Frame.place`, `Frame.placeEnd` and their lemmas (`VerifiedAsm.Frame.Slots`; `open
  VerifiedAsm.Frame`); `X86Asm.Feasibility.program_append`/`addrOf_take`/`addrOf_drop` are
  `VerifiedAsm.Layout.*`. `Program.checkLandingPads p pads` is unchanged for x86-64.
- **ELF core (milestone 13.5, breaking for direct users of the writer's internals).** The
  modules `X86Asm.Elf.Format` and `X86Asm.Elf.Dwarf` are `VerifiedAsm.Elf.Format` and
  `VerifiedAsm.Elf.Dwarf`, their names `X86Asm.Elf.X` now `VerifiedAsm.Elf.X`; `header` and
  `serialize` take `e_machine` first; `cfaOp`, `cfaOps`, `cie`, `cieState`, `Fde.resolve`
  and `ehFrame` take a `CfiConvention` (x86-64's is `X86Asm.Elf.cfi`) first (after it,
  `cfaOp` still takes the current CFA offset and `cfaOps` the start offset and CFA state, as
  on `main`); `X86Asm.Elf.initialCfaOffset` is gone, now derived from the convention's
  initial instructions (`CfiConvention.initialCfaOffset`; `initialCfaOffset_eq` states
  `cfi.initialCfaOffset = x86_64.cfiInitialCfaOffset`); and `ehFrame` now returns
  `Except String (Option DebugSection)`, not `Option DebugSection`: an error, from `fdeIssue`,
  where the convention cannot encode a procedure's CFI exactly or its size does not fit its
  FDE (callers whose CFI is already validated can call `ehFrameUnchecked`, the old
  behaviour, which rounds); and `debugLine`, `compileUnit` and
  `lineSections` a `DebugRelocs` (`X86Asm.Elf.debugRelocs`); `dataAlign` is gone
  (`cfi.dataAlign`); the `R_X86_64_*` numbers stay `X86Asm.Elf.*`, in `X86Asm.Elf.Arch`;
  `symType` and `visOf` are `VerifiedAsm.Elf.*`. `Program.encodeObject`, `ObjOptions` and
  `X86Asm.encodeObject` are unchanged.
- **JSON codec (milestone 13.4).** The program format's functions are the core's
  (`VerifiedAsm.Json.Program`, namespace `VerifiedAsm.JsonFmt`) over an `Arch` with a
  `JsonFmt.Codec`; `X86Asm.Program.toJson`, `fromJson`, `toJsonString` and `fromJsonString`
  are unchanged for x86-64. Over another architecture, use `VerifiedAsm.Program.encodeJson`,
  `decodeJson A`, `encodeJsonString` and `decodeJsonString A`, which (like the x86-64 ones)
  do not run the checker. `X86Asm.Program.toJson` and `fromJsonRaw` now unfold to the core's
  `encodeJson`/`decodeJsonRaw`: a proof that unfolded them to their bodies should
  `rw [Program.toJson_eq]` or `rw [Program.fromJsonRaw_eq]`, which state the bodies as they
  were (`fromJson`, `toJsonString` and `fromJsonString` unfold as before). Breaking for direct uses of the helpers: `X86Asm.JsonFmt.encItem`,
  `decItem`, `encSection`, `decSection` (now generic, taking the codec instance), the other
  table, encoder and decoder names, `formatName`, `formatVersion`, `checkVersion`,
  `maxNesting` and `textDepth` are `VerifiedAsm.JsonFmt.*`.
- **`--target` and JSON format version 2 (milestone 13.8, breaking).** The CLI requires
  `--target=x86_64` (also `inline-asm --target=x86_64 …`); without it, it exits 1.
  `--target=aarch64` exits 2 (not yet supported). JSON programs are format version 2:
  `"format": "lean-verified-asm"`, `"version": 2`, and `"target": "x86_64"` in place of
  `"arch"`; version-1 files are refused (exit 3) and `scripts/json-v1-to-v2.py FILE...` converts
  them in place (atomically; other files are left alone). `inline-asm` takes `--target=` only
  at option boundaries (not as the operand of `--clobbers` or `--output`). A program whose target is not `--target`'s is refused (exit 3; `"aarch64"`
  exit 2). In Lean: `JsonFmt.Codec`'s field `arch` is now `target`; `formatName` is
  `"lean-verified-asm"`, `formatVersion` 2 (new: `formatNameV1`, `v1Message`, `header`); the
  decoders' target-mismatch error reads `target: expected "x86_64", got "aarch64"` (was
  `arch: unsupported architecture …`); `Program.toJson_eq`/`fromJsonRaw_eq` state the new
  bodies; `X86Asm.JsonFmt.fromJson_toJson` is unchanged. `X86Asm.Cli.parse` requires
  `--target=x86_64` among the arguments, `X86Asm.Cli.usage` and `X86Asm.Cli.Emit` are gone
  (the core's `VerifiedAsm.Driver.usage`, `VerifiedAsm.Cli.Emit`), and the run loop, exit codes
  and output writers moved from `Main.lean` to `VerifiedAsm.Driver`
  (`X86Asm.Cli.Options.target`, `runInline` and the backend to `X86Asm.Driver`).
- **The peephole pass** keeps every observable state at stops, but under the default
  `Config.abiFlags` the status flags at a `call` of a global or external function, and at the
  `ret` of a global function, may change: code that reads flags across such a call (outside the
  System V ABI) must use `abiFlags := false`. Programs with jump tables or address-taken code
  (any reference to a code label other than as a direct branch target), or with data in code,
  are returned unchanged: the whole program, not just the function. **Preconditions:** the
  program must never read its own code bytes and never observe any address as a number, except
  the difference of two addresses in the same data section (code addresses, return addresses
  read from the stack, distances between sections and absolute values are excluded, whether
  symbolic or computed at run time; a code address may only be passed back, opaque, to a
  branch or call), and every `ret` must return to the instruction after the `call` that pushed
  its return address. The pass refuses only, as a best effort, the cases it can tell cheaply
  (an absolute memory operand with no label, an offset that may leave a data label's section
  fragment, a symbolic distance across sections; a `pushq; ret` keeps the flags). Kraken's
  model, which keeps data memory apart from the program, does not cover such reads. Also
  required: every code address passed in from outside names a label of the program (the pass
  keeps every label; a linker-defined `g+3` is not one), and any alignment the program relies
  on for data is declared with `.align` in its section (otherwise, e.g. for `movaps` from
  `.rodata`, it may depend on the code's size), and, under `abiFlags`, other linked objects must
  enter the program's code only through ABI edges (calls of its global functions, returns to its
  calls; not by falling through into its first section), which the analysis cannot see; the
  theorems take `Config.abiRet` as given; and, under `abiFlags`, every function the pass treats
  as an ABI callee (a global or weak function, the program's own helpers included, or a name
  defined elsewhere) must not read the status flags on entry, nor its callers outside the
  program observe the flags it returns, even when forwarded through a function that returns
  them (the program's own calls the pass checks); the theorems take
  `Config.abiCallees` as given. The proof follows only the direct jumps within
  a chunk, treats every other branch and call as a stop, and cannot relate states whose pointer
  values differ: a code pointer whose target moved is covered by an informal argument (used
  only as a branch or call target and naming a label, it reaches the corresponding code), not
  by the theorem.
- `Call.classify` (`X86Asm.Call.Classify`, types in `VerifiedAsm.Call.Types`) is the one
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
  functions) is not covered yet. Both the classifier and the frame emitter are now on this
  branch; wiring the frame emitter into the calls harness is still to do.

- **Objects without `as`:** `lean-verified-asm input.json -o out.o --emit=obj` (or
  `X86Asm.emitObject`/`encodeObject`) writes the relocatable object directly. It links like
  `as`'s object for the same source (`docs/ASM.md`, "Direct ELF output"). Pass `compDir` from
  Lean to record a compilation directory in the line information.
- **Targeting the library from another language**: write the JSON format (`docs/ASM.md`,
  "JSON"; `schema/program.schema.json`; `tests/json/valid/hello.json` is a complete example)
  and run `lean-verified-asm input.json -o out.s` with the target's flags; exit code 4 lists every
  checker error with its JSON path. From Lean, call `X86Asm.check`/`print` (or `emit`)
  with a `Target`. Integers in the JSON are exact: do not round 64-bit values through
  doubles.
- The SHSTK and stack-protector checks trust that `__stack_chk_fail` binds to the C runtime's
  non-returning handler (`docs/ASM.md`, "Hardening", "Trust assumption"): neither scans the code
  after a call to it. Do not link a returning replacement (or interposer) into a program that
  relies on the SHSTK bit or `--stack-protector`.
- Under `--cet` the checker requires `endbr64` at every global or weak symbol defined in code
  and at every code label whose address is taken (data words, `lea`, ...), since it cannot
  tell which of them tracked indirect branches reach: jump-table cases need `endbr64` even
  under a `notrack` dispatch, so use `Jump.Cet.endbr` tables with `--cet` (`Cet.notrack`
  tables pass without `--cet`). `Target.landingPads` adds labels; nothing removes them.
  Code addresses must name their label under `--cet`: no literal `%rip` displacements, no
  `label + k` into code, no tracked branch through a numeric address. A relative jump-table
  word `l - L` is **assumed** to be dispatched as `L + word` (unchecked for JSON input;
  `Jump.table` satisfies it, `Jump.table_jumps`), and `l - .` needs a label right before it
  too. Destinations loaded from run-time state (a `%fs:`/`%gs:` callback slot, a stored
  function pointer) are not covered: `namedCodeAddresses` is a syntactic property only.
- `jrcxz` reaches only -128..127 bytes; `check` refuses one whose target may be farther at the
  largest layout (15 bytes per instruction in between, 2/3 for a `jrcxz`/`jecxz`, full
  alignment padding) or is in another entry of the same section.
- Operand-size immediates must be signed or unsigned values of the operand width
  (`[-2^(w-1), 2^w)`); GNU `as`'s silently truncated negated forms (`addl $-4294967295`) are
  refused, since `as` encodes them longer than their value needs.
- On CLI exit 5 the output file may be truncated or partly written: do not use it.
- `--stack-protector` does not add protection: it makes `check` require the canary check
  before every `ret` (code built with `Frame.functionWith` and `Target.frame` has it).
