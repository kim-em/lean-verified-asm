# STATUS

## Toolchain

`leanprover/lean4:v4.38.0-rc2`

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
- 13 (the architecture-neutral core `VerifiedAsm`, the instances `X86Asm` and `AArch64Asm`,
  `--target` and the JSON target field, the per-architecture docs, the arm job's harness steps
  and the local gate's cross-toolchain and QEMU steps); its step 13.6 was done in milestone 17
  (17.1a; see "Milestone 13" and "Milestone 17" below)
- 14 (the three AArch64 feasibility theorems, #35, and the Kraken groundwork on the fork; see
  "Milestone 14" below)
- 15 (AArch64 integer instructions: the encoder, decoder, encoding oracle, layout and branch
  relaxation, checker, JSON codec, CLI backend and end-to-end tests; see "Milestone 15" below)
- 16 (AArch64 program structure: the GOT relocation kinds, the code-model checker and link
  check, the emitters, the link model with its range and lowering theorems, ELF hygiene, and the
  data and link oracles; see "Milestone 16" below)
- 17 (AArch64 frames and calls, integer part: the core's generic fragments and frame and call
  descriptions, the AAPCS64 frame, CFI, classifier and `va_start`, their stated contracts, the
  frames and calls harnesses and the acceptance test; see "Milestone 17" below)
- 19 (AArch64 remaining integer building blocks: `Block.copy`/`set`, `Jump.table`, the integer
  builtins, `Select` and `Const.movImm` with their proofs, the proofs of milestone 17's frame,
  call and `va_start` contracts, the encoder's inverse theorem, and the blocks, builtins,
  jump-table and PIC harnesses; see "Milestone 19" below)

## Available

- **Milestone 13: the architecture-neutral core** (PLAN.md, milestone 13): done; 13.6 was
  deferred to milestone 17 and done there (17.1a). Steps are those of the milestone-13 plan. The package is split into the core library `VerifiedAsm`, the x86-64
  instance `X86Asm` and the AArch64 instance `AArch64Asm`; the CLI and JSON format take a
  target; the docs are split per architecture. The x86-64 tests and proofs pass unchanged in
  meaning: every step was checked against the previous `main` by the statement dump
  (`lake exe statements`, hash for hash up to the listed renames), the axiom audit (0
  problems, declaration counts changed only by the listed deltas), the golden corpus
  (`scripts/golden.sh`: every `.s` and `.o` byte-identical, apart from the DWARF producer
  string in 13.1) and the test output (unit tests, CLI smoke test, JSON fixtures, and the
  CLI's stderr for every case, apart from the intended messages). Old and new names are under
  "Notes for consumers"; what stays x86-64-only is under "Gaps: what is x86-64-only".
  - **13.0, 13.1, 13.1b: tooling, the rename, the early arm job** (#25). Module prefix
    `X86Asm` (was `LeanX86Asm`), Lake package and CLI `lean-verified-asm` (were
    `lean-x86-64-asm`, `lean-x86asm`), DWARF producer `lean-verified-asm`
    (`scripts/m13-rename.sed` applies the rename to other branches). Refactoring tools:
    `lake exe statements` (every theorem's statement, sorted and hashed, with `--rename` and
    `--unfold`), `scripts/golden.sh` (hashes of every `.s` and `.o` the CLI and the
    generators produce from fixed seeds, and the CLI's stderr) and `scripts/audit-all.sh`. A
    second CI job on `ubuntu-24.04-arm` runs the build, `lake test`, the audits, the source
    audit, the headers and the audit self-test; cache keys include `runner.arch`.
  - **13.2: the core program layer** (#29). `VerifiedAsm.Program.{Basic,Names,Print,Check}`
    (`Arch`, programs, the printer, the structural checker), `VerifiedAsm.Diagnostics`
    (`Pos.describe`, `ErrorKind.describe`, `mapOutsideStrings`), `VerifiedAsm.Elf.Bytes`,
    `VerifiedAsm.Json.Basic` and `VerifiedAsm.Call.Types`. `Program.Basic` imports only
    `Kraken.Layout`. The x86-64 code is written over `abbrev X86Asm.Program :=
    VerifiedAsm.Program x86_64` (and `Item`, `Section`), and calls its functions on other core
    types by name (`CodeModel.dataAddr cm …`). The diagnostics are byte-identical: `describe`
    drops the `VerifiedAsm.` qualifiers after laying `repr` out with the old ones, so the line
    breaks are unchanged. `tests/ToyArch.lean` prints and checks an `Arch` whose instructions
    are strings, importing only `VerifiedAsm`. The layering check (`scripts/check-layering.sh`,
    a CI step in both jobs, with self-tests; it reads the built modules' import graph and
    declaration names) is on: no `VerifiedAsm` module imports, directly or not, `X86Asm`,
    `AArch64Asm`, Kraken's X64 or AArch64 instances, the root module `Kraken` or a
    lean-hardware-float module with x86-64 SSE semantics; `X86Asm` and `AArch64Asm` don't
    import each other; no library declares names in another's namespace.
  - **13.3: the neutral helpers** (#36). `VerifiedAsm.Program.CodeModel` (`RefKind`,
    `TlsModel`, `Field`, `SymInfo`, `Symbol.nullable`, `CodeModel.preemptibleName`/
    `indirectName`, `nullableName`, `globalName`, `weakName`, `Program.symInfo`, over any
    `Arch`); `VerifiedAsm.Program.LandingPads` (`Program.checkLandingPadsWith` and the rest,
    generic in the landing-pad instruction; x86-64's `checkLandingPads`, `padIndex` and
    `isLandingPad` equal them at `endbr64` by `rfl`); `VerifiedAsm.Layout` (`program_append`,
    `addrOf_take`, `addrOf_drop`); `VerifiedAsm.Frame.Slots` (`SlotSpec`, `SlotPurpose`,
    `alignUp`, `slotAt`, `place`, `placeEnd` and their lemmas). The emitters, `Access`, `Ref`,
    the checker rules, `Eventually.lift_left`/`_right` and `FrameConfig` stay x86-64's.
  - **13.4: the JSON codec** (#47). `VerifiedAsm.Json.Program`: the program format over any
    `Arch` with an instruction codec (`JsonFmt.Codec A`), with `Program.encodeJson`,
    `decodeJsonRaw`, `decodeJson`, `encodeJsonString` and `decodeJsonString`;
    `VerifiedAsm.Json.RoundTrip`: `Program.decodeJson_encodeJson` for every
    `JsonFmt.LawfulCodec`. x86-64 keeps its instruction and operand codecs
    (`X86Asm.Json.X86`, `RoundTripX86`), the instances `X86Asm.JsonFmt.codec`/`lawfulCodec`,
    the functions `X86Asm.Program.toJson`/`fromJsonRaw`/`fromJson`/`toJsonString`/
    `fromJsonString` (the core's at `x86_64`), and `X86Asm.JsonFmt.fromJson_toJson` with its
    statement unchanged. `tests/ToyArch.lean` writes and reads the toy's programs through a
    string codec and proves their round trip.
  - **13.5: the ELF core** (#46). `VerifiedAsm.Elf.Format` (section, symbol, `RELA` and
    string-table serialisation, `header`/`serialize` taking `e_machine`),
    `VerifiedAsm.Elf.Dwarf` (`.eh_frame`, the line program and the compilation unit, over a
    `CfiConvention` and `DebugRelocs`) and `VerifiedAsm.Elf.Object` (`ElfArch`: `machine`,
    `debugRelocs`, `cfi`, `relocWidth`; `writeObject`, which builds the section table, symbol
    table, string tables and the line and CFI sections around an architecture's laid-out
    sections, `Assembly`). x86-64's parameters are `X86Asm.Elf.Arch` (`emX86_64`, the
    `R_X86_64_*` numbers, `cfi`, `debugRelocs`, `elfArch`); the assembler (`encodeAs`, the
    layout fixpoint and branch relaxation, the `as`-compatibility refusals, `assemble`,
    relocation kinds and targets, `codePad`, the CET note) stays in `X86Asm.Elf.Object`.
    `writeObject` checks everything the architecture supplies before using it
    (`Assembly.issue`, `ElfArch.issue`, `CfiConvention.issue`: every index and range, and
    the values the layout and the CFI convention put in fixed-width or enumerated ELF or DWARF
    fields; of the debug and CFI relocation types, only that the machine gives them the
    expected width, not that they fit `r_info`'s 32 bits), and refuses CFI the
    convention cannot encode exactly (`fdeIssue`: offsets not multiples of the alignment
    factors, procedures of `2 ^ 31` bytes or more, an unmatched `restore_state`), line rows out
    of address order, and duplicate section names, where the old writer encoded them wrong.
    The golden corpus is byte-identical. One change reaches programs the checker accepts: a
    procedure with `2 ^ 31` bytes or more between its `.cfi_startproc` and `.cfi_endproc` (a
    `.zero (2 ^ 32)` inside it, say, which the checker allows) is now an error from
    `Program.encodeObject`, where the old writer wrote the FDE's range modulo `2 ^ 32` (0 for
    `2 ^ 32`, negative from `2 ^ 31`). A direct `Program.encodeObject` call on a program that
    does not pass the checker can now also be refused for its CFI (`.cfi_def_cfa_offset -9`,
    which the old writer encoded as `-16`). `tests/ToyArch.lean` and
    `tests/elf/toy.sh` (CI step "Generic ELF writer on AArch64", both jobs) write an AArch64
    object through `writeObject` alone (`EM_AARCH64`, `R_AARCH64_*`, return address `x30`) and
    check it with `readelf`. Gaps: the line program keeps x86-64's choices (valid DWARF on
    AArch64, not checked against AArch64 `as`); `e_flags` is 0; no mapping symbols
    (milestone 22); notes are passed in as sections (the property-note spec is milestone 21's).
  - **13.7: `AArch64Asm`** (landed with milestone 14's first part, #35, rather than as an
    empty library). The library `AArch64Asm` is a default target, built and audited
    (`scripts/audit-all.sh` audits `VerifiedAsm`, `X86Asm` and `AArch64Asm`), and under the
    layering rules above. Its root module holds the AArch64 feasibility theorems (milestone
    14, below). Not done: the `tests/Parity.lean` scaffolding the step plan suggested; the gap
    table below lists the same items.
  - **13.8: `--target` and the JSON target field** (#60). The core driver `VerifiedAsm.Cli`
    (the options of every target: `TargetSpec`, `Options`, `parse`) and `VerifiedAsm.Driver`
    (`Backend`; `Driver.run backends reserved args`: the input, the JSON header, the target
    checks, the output and the exit codes); `X86Asm.backend` (`X86Asm.Driver`) is x86-64's,
    and `Main.lean` is `Driver.main [X86Asm.backend] ["aarch64"]`. `--target=` is required
    (exit 1 without it, also for `inline-asm`); `aarch64` is reserved (exit 2); an unknown
    target, or `--cet` with a target other than `x86_64`, is exit 1. A program's `"target"`:
    `"aarch64"` exit 2; unknown, missing or another backend's exit 3 (until 15.8, which made
    `aarch64` a backend: see milestone 15). A program's header is
    `{"format": "lean-verified-asm", "version": 1, "target": "x86_64", …}`. `run.py`, `golden.sh`, `cli-smoke.sh` and `comment-probe`
    pass the target.
  - **13.9: the AArch64 harness and local gate** (`docs/AARCH64-TOOLCHAIN.md`):
    - **The arm job** (`ubuntu-24.04-arm`) gained four steps named `AArch64: …`. They run
      natively there, and in the local gate on x86-64 with cross tools and QEMU user mode:
      - `AArch64: CLI exit codes` runs `tests/cli-smoke.sh --no-native`: everything but the
        two checks that disassemble x86-64 objects.
      - `AArch64: JSON schema and decoder` runs `tests/json/run.py --no-native`: the schema,
        the CLI's exit codes and stderr on every case, no output on failure, and deterministic
        source and objects. Nothing x86-64 is run.
      - `AArch64: JSON text path with x86-64 binutils` runs `run.py --no-exec`: everything but
        linking and running, with Ubuntu's `binutils-x86-64-linux-gnu` linked under the native
        names into `$LXA_X86_BIN`.
      - `AArch64: toolchain` runs `tests/aarch64/toolchain.sh`. It preprocesses, assembles,
        links (default, `-pie`, `-static`) and runs the hand-written `tests/aarch64/toolchain.S`,
        and checks the relocations, the AAELF64 mapping symbols, the disassembly and
        `lxa_fact`'s unwind rows in the prologue and at its `ret`. Every program it runs is
        prefixed with `${LXA_EXEC:-}`.

      The job also gained steps that install jsonschema and the x86-64 binutils. Its layering
      check came with 13.7.
    - **`scripts/setup-aarch64-cross.sh DIR`** installs, for x86-64 Linux and without root:
      - the Arm GNU Toolchain 15.2.Rel1, x86_64-hosted, for `aarch64-none-linux-gnu` (GCC
        15.2.1, binutils 2.45.1, glibc 2.42 sysroot);
      - QEMU 11.1.4 `aarch64-linux-user`, built from source with `--disable-download`.

      Each download is pinned by sha256 and checked against what its site publishes: Arm's
      `.sha256asc`; QEMU's `.sig`, against the release key the QEMU download page names (QEMU
      publishes no checksum file); GitHub's digest for ninja; PyPI's digests for setuptools
      and wheel, which QEMU's configure needs. The script writes wrappers under the native
      names (`DIR/wrap`) and the `aarch64-linux-gnu-*` names (`DIR/bin`), and `DIR/env.sh`
      (`SYSROOT`, `LXA_EXEC`). A rerun reuses a component only when the pins recorded in it
      (`.lxa-pins`) are the script's and its executable is present; it refuses any other
      installation. It refuses a DIR containing whitespace, and a host Python older than 3.10
      when it has to make the configure Python. It was run on the development box into
      `lxa-scratch/aarch64-cross`; the box had glib 2.82 but no ninja, which the script's
      ninja step supplied.
    - **The local gate** has a separate `localci-arm.sh`, outside the repository. It runs only
      the arm job's `AArch64: …` steps, with the cross wrappers first on PATH and
      `LXA_EXEC="qemu-aarch64 -L $SYSROOT"`. It skips the Lean-neutral steps, which
      `localci.sh` ran natively on the same commit; it checks this against that script's log.
      `localci.sh` refuses `LXA_JOB=arm`. The hosted arm job remains authoritative.
    - **Not checked locally:** the runner's own tools. The arm runner has Ubuntu 24.04's GCC
      13, binutils 2.42 and glibc 2.39, and binutils 2.42 for the x86-64 text path; the local
      gate uses GCC 15.2 and binutils 2.45.1 cross, and x86-64 binutils 2.46.
  - **13.10: docs and status.** `docs/ASM.md` is split into the shared `docs/ASM.md` (the
    program model, code and link models, object output, the JSON format, the CLI and its exit
    codes), `docs/ASM-x86_64.md` (everything x86-64's) and a stub `docs/ASM-aarch64.md` (what
    exists for AArch64 today); `scripts/check-asm-split.py` shows that each of the old file's
    53 headings is in exactly one of them. `docs/CALLS.md`, `docs/FRAMES.md` and
    `docs/ENCODING.md` are titled as x86-64's. `scripts/check-doc-refs.py` (CI step
    "Documentation references") checks that every reference to a document's heading (a file
    name followed by quoted section names) and every Markdown link into a document resolves,
    in every tracked file but the human-owned PLAN.md, whose broken references it lists.
  - **13.6 (generic `Verified`, `seq` and `Clobbers` over a `Machine`): done in milestone 17**
    (step 17.1a, below): `VerifiedAsm.Fragment`, `VerifiedAsm.Machine`, `VerifiedAsm.Verified`
    and the `FragmentSpec` lemmas are the core's, with the instances `X86Asm.machine` and
    `AArch64Asm.machine`.

- **Inline-asm templates** (branch `inline-asm-48`, issue #48; `docs/ASM-x86_64.md`, "Inline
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
  validated under Kraken's semantics in `lake test`, not proved. The flags: `implicitCc`
  (issue #59; CLI `--implicit-cc`) counts them as clobbered by every block, as GCC does on x86;
  the default is the strict reading (a flag write needs `cc`), since a block accepted strictly
  is safe for any consumer. Either way a flag read that is not set on every path to it (set
  earlier and not made undefined since) is refused (`flagsInput`; `InlineAsm.flagUse`, the
  SDM's read, set and preserved flags, validated under Kraken's semantics too). A jump to a constant
  displacement that lands inside the block must land at the start of an item
  (`branchIntoInstruction`), and a block with an integer `%rip` displacement has no indirect
  branch (`indirectBranchWithRipOffset`, conservative). The flag analysis is conservative in three cases (`%cl` counts,
  zero-rotation `rcl`/`rcr` and OF, known jump targets; docs/ASM-x86_64.md, "Limitations of
  the flag analysis"). Issue #58: an unknown mnemonic is reported before the operands are read, and
  `pause`, `lfence`, `sfence`, `rdtsc`, `rdtscp` (feature `rdtscp`) and `cpuid`, which Kraken
  lacks, are accepted as their bytes (`InlineAsm.opaques`) with the SDM's implicit registers
  for the clobber check only. `tests/inline-asm/run.py`
  (CI): 205 accepted corpus templates assemble with `as` 2.46 to the same bytes and relocations
  as their printed items, 82 refusals have their expected kinds. CLI hook:
  `lean-verified-asm inline-asm [--clobbers …] [--output REG]… [--implicit-cc] TEMPLATE` (JSON;
  exit 4 on a refusal). Kraken gaps IA1 and IA9 in `docs/KRAKEN.md`.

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
- **Function addresses in non-PIC executables: canonical PLT entries** (branch `i56-cplt`,
  issue kim-em/lean-verified-asm#56, part 3; `docs/ASM-x86_64.md`, "Canonical PLT entries").
  Opt-in `Target.assumeCanonicalPlt` (CLI `--assume-canonical-plt`; `assumePlt` of
  `Program.checkCodeModel`, `relocErrors`, `checkLink`), effective under `nonPic` only, like
  `--assume-copy-relocs`: direct references to an extern function (`Symbol.canonicalPlt`:
  preemptible, type `function`, not weak), branches included, are accepted when the program also
  refers to it absolutely from code or read-only data (`Check.forcesCanonicalPlt`: `movq $f`,
  `movl $f`, `.quad f`/`.long f` in `.rodata`), which makes `ld` give it a canonical PLT entry,
  its address in every module (psABI, *Function Addresses*); under the flag the undefined
  functions are written `STT_FUNC` (`PrintOptions.typedImports`), which `ld` needs to make the
  entry against a provider exporting the function untyped, and branches with an addend are
  refused (`pltAddend`), and so are addends beyond the range theorem's bound `2 ^ 22`
  (`Check.addendBound`) in 32-bit fields of references that rely on a canonical entry or a copy
  (`addendRange`); the per-reference rule relies only on
  the evidence fields `SymInfo.copyForced`/`cpltForced`, which only `checkCodeModel` sets. A lone
  `leaq f(%rip)` stays
  refused: GNU `ld` 2.41 and 2.46 resolve it to a PLT entry the shared libraries do not see.
  `Program.relocs_ok`/`instr_relocs_ok` gain the hypothesis `hplt` (trivial without the flag);
  `Link.funcAddr_plt_correct` is new. Link oracle: `pltSample` linked against `libplt.so`,
  canonical dynamic symbols checked and function-pointer equality with the library run;
  also against an untyped (`STT_NOTYPE`) provider; 29 `pltCases` checked against `ld` (the
  dynamic symbol's type and PLT-stub value); three outside-the-contract links reported
  (`-Bsymbolic`, `--gc-sections`, an untyped import). Default behaviour unchanged.
- **Declaration and `.comm` placement** (branch `i56-decls`, issue #56 parts 1 and 2;
  `docs/ASM.md`, "Printing" and "Items"): under `declsAtUse` a symbol first mentioned by an
  instruction or data word gets its declarations after that item (before its label, as
  before), so `as` creates `_GLOBAL_OFFSET_TABLE_` before an import first used through
  `@GOTPCREL`, as for GCC's output. `Item.comm l` (JSON `{"comm": "l"}`) prints a common
  symbol's `.comm` where it stands (checker: `commNotCommon`, `duplicateComm`); local commons
  are allocated in `.comm` order (`Program.commOrder`), by `as` and the object writer alike.
  Default output unchanged. Tests: `tests/json` `decl_order`/`comm_order`, whose
  `--decls-at-use` objects have the symbol table, in order, of GCC 14's output for the same C
  (`symorder`, `tests/json/conventional/`); the data oracle's `comm`/`u-comm` fixtures.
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
- **Milestone 19: AArch64 remaining integer building blocks** (PLAN.md, milestone 19): done. The
  guide is `docs/ASM-aarch64.md`, "Building blocks on AArch64", "Frame and call proofs", "The
  decoder" and "Testing on AArch64"; the core's part is `docs/ASM.md`, "Verified fragments" and
  "Architecture parity"; the Kraken side is `docs/KRAKEN.md`, "Kraken gaps met by the milestone
  19 proofs". The steps are those of the milestone-19 plan.
  - What landed:
    - the proof infrastructure: stepping lemmas with symbolic registers and offsets
      (`AArch64Asm.Step`), `Result`, `AtBrk` and `Terminal` (`AArch64Asm.Result`), aligned runs
      for code that keeps `sp` (`AArch64Asm.Aligned`), and the linked-data and range facts of the
      jump table (`AArch64Asm.Linked`: `relTable`, `Prel32Fits`, `AdrpFits`);
    - the integer building blocks, each with its proof: `Block.copy` and `Block.set` (unrolled
      and as a counted loop), `Jump.table` and `Jump.tableChecked` (with jump-table declarations
      bound to the emitted dispatch by the checker, `br` in a frame body as `FnPart.dispatch`,
      and the `bti j` landing-pad check), the builtins `bswap`, `clz`, `ctz` and `trap`,
      `Select.gpr` and `Select.csel`, and `Const.movImm`;
    - the proofs of milestone 17's frame, call and `va_start` contracts, and the prologue and
      epilogue as `Verified` fragments (`Frame.enterVerified`, `leaveVerified`);
    - the encoder's inverse theorem;
    - the blocks, builtins and select, jump-table, and PIC and interposition harnesses, in the
      arm job (quick) and nightly under QEMU (long);
    - the parity table's rows for the blocks, and their downstream-use and shape tests.
  - First on `main` (each step's merge commit; `git log --oneline 1d76418..82cb97c`):
    - the stepping lemmas, `Result`, `Terminal`, the aligned runs and the jump table's linked
      data (19.1): `6099823`;
    - `Block.copy` and `Block.set` (19.4): `29b4945`, with their proofs (19.5): `61f8d34`;
    - the builtins, `Select` and `Const.movImm`, with their proofs (19.2): `3eb2f0e`;
    - `Jump.table`, `Jump.tableChecked`, `FnPart.dispatch` and the jump-table declarations, with
      their proofs (19.7): `89267b6`;
    - the frame stepping and memory lemmas (19.10): `f59d3f4`; `enter_correct`,
      `leave_correct`, `leave_preservesMem`, `Frame.enterVerified` and `leaveVerified` without
      realignment (19.11): `6c40d95`, and with it (19.12): `fc69c4a`;
    - `start_correct` and `frameStart_correct` (19.13): `495293f`;
    - `call_correct_aligned` and `AArch64Asm.Link.Aligned` (19.14): `fd37d63`;
    - `callRule_correct` (19.15): `aac4160`;
    - `function_correct` and `CallExample.ex_correct` (19.16): `82cb97c`;
    - the encoder's inverse theorem (19.22): `7b24859`, over the lemmas of 19.17–19.21
      (`c28909c`, `e541599`, `82da657`, `305be1a`, `246e22b`);
    - the harnesses: PIC and interposition (19.9) `a94d067`, blocks (19.6) `975add1`,
      builtins and select (19.3) `dc30487`, jump table (19.8) `0da356d`;
    - the parity rows and downstream-use tests for the blocks (19.23): `1b8fa11`.
  - Proved:
    - the blocks: `CopyArgs.spec` and `SetArgs.spec` for every accepted request
      (`copyVerified`, `setVerified`; `copy_eq_ok`, `set_eq_ok`), `bswap_spec`, `clz_spec`,
      `ctz_spec`, `trap_no_fallthrough` and `trapTerminal`, `csel_spec` and `gpr_spec`,
      `movImm_spec`; `Jump.table_runs`, `checked_runs`, `table_jumps`, `table_jumps_aligned`,
      `table_jumps_placed`, `toBr_runs`, `br_lands` and `checked_traps`, each under the
      premises in its statement, which differ from theorem to theorem and include link facts
      that `check` does not establish (resolved labels, the table's bytes at run time, range
      facts); the bounds-checked `checked_runs` also covers an out-of-range index, which reaches
      the default;
    - the contracts, each under the premises in its statement (among them, for
      `EnterContract` and `FunctionContract`, the no-wrap stack bound
      `N + realignMax + e ≤ E`, which `AAPCS64.Call` does not give; for `StartContract`, the
      `va_list` bytes owned in the model's memory, not their hardware permissions; for
      `CallRule`, a `Stop` that holds at none of the call's addresses): `enter_correct`,
      `leave_correct` and `leave_preservesMem` (every checked configuration, every shape), `start_correct` and `frameStart_correct`,
      `call_correct_aligned` (with the stronger `callSeq_always`), `callRule_correct` (every
      frame with a record, which is every frame that may call) and `function_correct` (every
      configuration and body, under the body premise its statement takes), with the example `CallExample.ex_correct`
      (a frame with a frame pointer, its body premise met by `callRule_correct` through the
      generic `bodyInv_of_staysOut`: with `CallRule`'s `Own` the function's own states for the
      call (`OwnState`), every state of a call at the function's body-row code with `sp = B` is
      the call sequence's own or the return, so `BodyInv` at the call sequence's own states (for
      a `bl`, the call site's: `bodyInv_site`) gives it at every state of the call; the call's
      return, the final epilogue's `ldp`, is body-row code too, and
      `BodyInv` there is a separate obligation of the rest of the body's run, which the example
      meets with `bodyInv_exit`);
    - the encoder's inverse, up to normalisation: `encode_resolveWith_decode`, for every
      instruction `encode` accepts whose fixups resolve, decodes the bytes to
      `normalise S pc i` (a symbolic branch, say, comes back with its displacement), and
      `checkInstr_resolveWith_decode` the same for every instruction `checkInstr fs` accepts
      (Kraken's `Operation` has no FP form yet).
  - Tested, not proved: CFI correctness (as in milestone 17); the PIC harness's `strlen`, an
    IFUNC, which the lowering theorems exclude; and the blocks' unaligned accesses on hardware,
    which Kraken does not model (the blocks harness, natively only in the hosted arm job). With
    `misaligned := false` the alignment is not left to hardware: the harness's driver checks the
    operands' alignment and `check_blocks.py` the disassembled access sizes and offsets, native
    and under QEMU alike, and Lean proves the relative facts (`moves_aligned`,
    `loopSize_aligned`); the operands' actual alignment is the caller's obligation, which the
    execution contracts leave to it.
  - **Known limits**:
    - **`Block.copy` and `Block.set` return a plain `Fragment`** on AArch64, the `Verified`
      fragment on x86-64; `copy_eq_ok`/`set_eq_ok` tie the two, and the parity table records
      the difference.
  - Not done here: floating point, with the FP builtins, `Const.loadFloat` and the constant
    pool, FP select and `q`-register copies (18); atomics and TLS, and TLS in the PIC harness
    (20); BTI enforcement, `--bti` and its property note (21).
  - Each step's entry is below. Step 19.24 is these documents.
  - **19.0, the probes** (no PR; `lxa-scratch/m19-probe/FINDINGS.md`). Black-box runs of GNU
    `as`/`ld` 2.42, 2.45.1 and 2.46 with GCC 15.2 under QEMU 10.2 and 11.1, all alike. A jump
    table's `.4byte .Lcase - .LJT` (table in `.rodata`, cases in `.text`) assembles to a
    `PREL32` against `.text` that `ld` checks exactly in `[-2^31, 2^31)`, but the checker
    refuses that word (`diffSections`); the same relocation written `.Lcase + 4k - .` is
    accepted. `brk #0x3e8` raises `SIGTRAP` and `udf` `SIGILL`; unaligned `ldp`/`ldr`/`stp`/`str`
    on normal memory succeed. `ld` refuses a copy relocation of protected data and a canonical
    PLT entry of a protected function in a `-no-pie` executable; lazy binding, `-z now`,
    `LD_BIND_NOW`, `dlsym` of hidden names and the `DT_NEEDED` interposition order behave as on
    x86-64. Open until the hosted arm job runs: hardware, and GCC 13.3.
  - **19.9, the PIC and interposition harness** (#124; `docs/ASM-aarch64.md`,
    "Testing on AArch64"). New `tests/A64PicHarness.lean` (`lake exe a64-pic-harness`) and
    `tests/aarch64/pic-harness.sh`, the AArch64 port of `tests/pic-harness.sh` without TLS:
    generated `pic` libraries (every binding, visibility and interposer; references to the
    executable, a second library, libc and undefined weak names, with the nullable call
    sequence; every accessor a `Frame.function` over the code-model emitters) loaded from GCC
    `-no-pie` and `-pie` executables and by `dlopen`, with lazy and eager binding. Every
    access agrees with C; default-visibility names are interposed (the executable before an
    earlier library) and protected and hidden ones are not; `dlsym` finds no uninterposed hidden
    name; 64-bit test values that a wrong-width, wrong-sign or wrong-offset access misses, every
    returned function address called, the library's own definition of every interposed name
    called through `dlsym` on its handle, and a function at 4 GiB (a strong definition in the
    executable that `libgen.so` reaches through a weak reference); no `TEXTREL` and the right
    ELF kind on every output; `gen.o`'s bindings, visibilities and ELF types; every fixture
    symbol's provider and binding pinned (the interposers, the weak definitions and the fixed
    externals), and the executable's definitions exported by every driver; `libgen.so` needs
    `liboth.so` and, among its own definitions, exports exactly the default and protected ones,
    with their visibility and binding (besides them exactly the accessors and helpers, by name),
    and no hidden weak reference; every lowering choice (GOT or direct, `bl` or the nullable
    call) pinned by `gen.o`'s relocations, accessor by accessor, and every instruction of
    `gen.o`'s `.text` pinned (64-bit operands, `cbz x16`); all of `gen.o` against the script's own
    model: every word of `.text` (move-wide immediates included), the bytes of `.data` and
    `.rodata`, every section header (alignment, flags, type, entry size, link, info), every
    symbol's whole symtab entry, every relocation section entry by entry (the FDEs' against
    `.text` at their functions) and every FDE; an
    exact GOT and PLT inventory, exactly for the preemptible names (`GLOB_DAT`, and `JUMP_SLOT`
    for the functions the library calls, and for a default weak function exactly when `liboth.so`
    provides it); a symbolic `ABS64` for every preemptible name (and also, bound locally, for
    protected ones), and no relocation naming a hidden one (a defined hidden name's word is a
    symbol-less `RELATIVE`), each `lx_ptrs` word checked at its own entry; each run's check
    count equal to one computed from the inventories, which are checked against `gen.o` and
    pinned for variant 0; the protected copy-relocation and canonical-PLT links refused by `ld`
    with its exact diagnostic (`-no-pie`) or agreeing (`-pie`). CI step "AArch64: PIC and
    interposition harness" (arm job, quick), and the nightly long run under QEMU with Ubuntu's
    cross toolchain. Nothing is skipped under QEMU. It found no code-model, checker or printer
    bug. Tested only (`strlen`, an IFUNC, is outside the lowering theorems).
  - **19.1, step lemmas, results, linked data and aligned runs** (#127). New
    `AArch64Asm/Step.lean` (the shared stepping lemmas: `Interp.*` equations and `Step.*` steps
    at an index, for the integer forms most blocks and frame proofs use, at symbolic registers,
    widths and offsets; other forms are proved where they are used, such as `ret` in
    `Frame/Proof/Function.lean`, the aligned `bl` in `Link/Aligned.lean` and the jump dispatch's
    `adrp`/`add` through `Link.pageAddr_at`),
    `AArch64Asm/Result.lean` (`Result`, `AtBrk`, `Terminal`, `Terminal.run_in`,
    `run_in_linked`, `Verified.seqTerminal`) and `AArch64Asm/Aligned.lean`
    (`Operation.writesSp`, `keepsSpB`, `KeepsSp`, `eventually_aligned`, `gstepUntil_aligned`,
    `Verified.toAligned`, `Linked.toAligned`). `AArch64Asm.Linked` gains `wordValue`,
    `DataImage`, the PC-relative table entry and `relTable`, `AdrpFits` and `Prel32Fits` with
    their bridges to the relocation range checks; `StepLemmas` gains the register laws, and
    `SpAligned` moves there from `Frame/Spec.lean`. `tests/A64StepTests.lean` runs sampled
    instances of the forms in Kraken's executable semantics from random states, compares them
    with the lemmas' formulas, and applies selected lemmas to small programs; it does not test
    every case of every lemma (its `ubfm` runs use only the `lsl` alias).
  - **19.2, the builtins, `Select` and `Const.movImm`** (#137). New `AArch64Asm/Builtin.lean`,
    `Builtin/Spec.lean`, `Select.lean`, `Select/Spec.lean` and `Const/MovImm.lean`: every block
    but `trap` a closed, resolver-free `Verified` fragment that keeps `sp`, proved for every
    register, width, condition and value; `trap` is a plain `Fragment` that does not fall
    through (`trap_no_fallthrough`), and `trapTerminal` its `Terminal`. New `tests/A64BuiltinTests.lean`, and
    random-state runs with negative controls in `tests/A64BlockInvariantsTests.lean`.
  - **19.3, the builtins and select harness** (#141; `tests/aarch64/builtins/run.sh`, CI step
    "AArch64: builtins and select harness").
  - **19.4, `Block.copy` and `Block.set`: the code** (#125). New `AArch64Asm/Block/Code.lean`:
    `Addr`, `Fill`, the move list and its addressing forms, the unrolled and loop forms (and the
    narrow loops without `misaligned`), the clobbers, the refusals and the checked constructors,
    with the pure theorems (`moves_tiles`, `moves_aligned`, `access_encodable`, `loop_count`,
    `CopyArgs.ok_spec`, …). New `tests/A64BlockTests.lean` (the text at every boundary, every
    refusal and aliasing, `check`, and runs in Kraken's semantics with read and write ranges);
    `printed.sh` assembles the sample (`blocks`).
  - **19.5, `Block.copy` and `Block.set`: the proofs** (#136). New `AArch64Asm/Block/Spec.lean`:
    `CopyArgs.spec`, `SetArgs.spec`, `copyVerified`, `setVerified`, `copy_eq_ok`, `set_eq_ok`,
    with the first backward-branch proofs on AArch64 (`copyLoop_run`, `setLoop_run`). The `sp`
    condition is asked only of a load or store through `sp` (`spPre`). Random requests from
    random states, with broken variants, in `tests/A64BlockInvariantsTests.lean`.
  - **19.6, the blocks harness** (#138; `tests/aarch64/blocks/run.sh`, CI step "AArch64: blocks
    harness").
  - **19.7, the jump table** (#133). New `AArch64Asm/Jump/Code.lean`, `Jump/Table.lean` and
    `Program/LandingPads.lean`: the dispatch and its bounds-checked form, `bti j` cases, the
    proofs, `FnPart.dispatch` and `Jump.tablePart`/`tableCheckedPart`, and declarations
    (`Target.jumpTables`, `Jump.decl`, `Jump.checkedDecl`) that `check` binds to each emitted
    dispatch, checking its bounds check, slots, base, cases and default
    (`CheckedProgram.tables_ok` lists which theorem premises that establishes). Two checker
    corrections: a 4-byte PC-relative word's addend rule bounds the label alone, and
    relaxation keeps a declared table's slots. The contract change is under "Notes for
    consumers". New `tests/A64JumpSample.lean` and `tests/A64JumpTests.lean`; `printed.sh`
    checks every slot's relocation in `jumps`, `jumps-bti` and `jumps-far` with 2.42, 2.45.1
    and 2.46.
  - **19.8, the jump-table harness** (#144; `tests/aarch64/jump-harness.sh`, CI step
    "AArch64: jump-table harness").
  - **19.10, frame stepping and memory lemmas** (#134). New `AArch64Asm/Frame/Proof/Step.lean`
    and `Proof/Mem.lean` (see `docs/ASM-aarch64.md`, "Frame and call proofs");
    `Frame/Layout.lean` gains `bodyFromE_add`, which `noWrap` and `areas_disjoint` now share.
  - **19.11 and 19.12, `EnterContract` and `LeaveContract`** (#140, #142). New
    `AArch64Asm/Frame/Proof/Enter.lean`: `enter_correct`, `leave_correct`, `leave_preservesMem`
    and `Frame.enterVerified`/`leaveVerified` over the aligned machine, first without
    realignment (19.11), then for every configuration (19.12, the `realigned` shape).
  - **19.13, `StartContract` and `FrameStartContract`** (#139). New
    `AArch64Asm/Frame/Proof/Varargs.lean`: `start_correct`, `frameStart_correct`.
  - **19.14, `CallCorrectAligned`** (#132). New `AArch64Asm/Link/Aligned.lean`: the call
    sequences as aligned guarded runs, `callSeq_always` and `call_correct_aligned`. New
    `tests/A64CallAlignedTests.lean` applies them to concrete units.
  - **19.15, `CallRule`** (#143). New `AArch64Asm/Frame/Proof/Call.lean`: `callRule_correct`.
  - **19.16, `FunctionContract`** (#145). New `AArch64Asm/Frame/Proof/Function.lean`
    (`function_correct`) and `Proof/CallExample.lean` (`CallExample.ex_correct`).
  - **Decision 29, `CallRule`: callees stay out of the caller's code.** `CallRule` and
    `CalleeContract` take the caller's own states `Own : MachineState → Prop`; the callee (and
    the direct path's veneer) is in no `Own` state with `sp = B` before it returns
    (`StaysOut`), and `CallRule` concludes that every own state of the call there is the return
    or one of the call sequence's own states (`CallStaysOut`, `CallSeqState`).
    `EntersValidCallee` has the same clause, with `Own` the function's `OwnState` for the call:
    a state at its code (`fnCode`), but at an instruction whose unwind row (read from the
    emitted CFI: `fnFrag`, `rowAt`) is the CIE's (`cieCode`: the entry and the `ret`s) one that
    has the call site's registers (`NestedAt`: `x30` the continuation, `x19`–`x29` the call
    site's), as a recursive activation does. `BodyInv` applies at the instructions whose row is
    the body's (`bodyCode`), where it asks what that row reads (`UnwindOk`). `callSeq_always`
    and the `AlwaysRun` lemmas keep state invariants. New: `bodyInv_of_staysOut` (`BodyInv` at
    every state of a call, for any body), `ownState_of_bodyCode`, `UnwindRow`, `rowAt`,
    `bodyRow`, `cieRow`, `bodyIdx`, `cieIdx`, `fnFrag`, `fnRows` (all rows in one pass over the
    CFI buckets, equal to `rowAt`'s: `rowsScan_getElem`; the fragments assembled by `concat`, the early
    epilogue built once, and every pass tail-recursive, so the classification is linear and
    stack-safe), the address predicates decidable in linear time (`idxAddrs`, from one table of the
    link's addresses, `VerifiedAsm.Layout.addrTable`; `Kraken.Layout.apply` and
    `toExecutable` compile to the one-pass `applyLinear`, by `@[csimp]` equations), `ReturnsFrom` (`EntersValidCallee`'s return postcondition,
    named), `CallRule.cells` (`Own := fun _ => False` gives the rule as
    17.5 stated it); the example moved to a frame with a frame pointer, and proves `BodyInv` at
    the call site (`bodyInv_site`) and at the call's return (`bodyInv_exit`).
  - **19.17 to 19.22, the encoder's inverse** (#126, #129, #130, #131, #128, #135). New
    `AArch64Asm/Decode/Inverse/`: `Bits` and `Resolve` (19.17), `DataImm` (19.18), `DataReg`
    (19.19), `LoadStore` (19.20, with the decoder's pair table split out as `Decode.pairOp`),
    `Branch` (19.21) and `Main` (19.22: `encodeOp_inverse`, `encode_resolveWith_decode`,
    `checkInstr_resolveWith_decode`). By `simp` and `omega`, without `bv_decide`.
    `tests/A64DecodeTests.lean` and the encoding oracle stay as regressions.
  - **19.23, architecture parity and downstream use** (#146). `tests/parity.txt` gains the
    blocks', jump tables', builtins' and `Select`'s rows, and the milestone-17 contract rows
    other than `FunctionContract`'s name their theorems (that row still said "not yet proved";
    it names `Frame.function_correct`, proved in 19.16, from step 19.24); `scripts/check-parity.py` gains `name@ARCH` for an entry point in
    another namespace on one architecture (x86-64's `Builtin.Terminal` and `Builtin.Result` are
    AArch64's top-level `Terminal` and `Result`). `tests/ModuleUse.lean` and
    `tests/ParityShape.lean` use the new entry points on both architectures.
- **Milestone 17: AArch64 frames and calls, integer part** (PLAN.md, milestone 17): done. The
  guide is `docs/ASM-aarch64.md`, "Frames on AArch64" and "Calls and varargs on AArch64", with
  the AAPCS64 sections of `docs/CALLS.md`; the core's part is `docs/ASM.md`, "Frames and calls in
  the core", "Verified fragments" and "Architecture parity".
  - What landed:
    - the core's generic fragments, `Verified`, linked and guarded fragments and the resolver
      lemmas, over a `Machine`, with x86-64 and AArch64 instances (this completes step 13.6);
    - the shared frame description `FrameDesc`, `Signature` in the core, and AAPCS64's type
      layout (`LayoutRules.aapcs64`, the natural alignment on `CType.agg`), checked against
      GCC 13.3, 15.2.0 and 15.2.1's probe tables;
    - the AAPCS64 frame for static configurations: five shapes, the frame record, `x19`–`x28`
      in pairs, `sp` 16-aligned at every instruction, no red zone, realignment, early returns
      and the CFI, with `Frame.function` checking the body's control-flow obligations;
    - the AAPCS64 classifier for integer, pointer and non-HFA composite arguments and results,
      with HFA detection (HFAs and floating point refused until milestone 18), and `va_start`
      with the general-purpose save area (`__vr_offs = 0`);
    - the frame, call and `va_start` contracts, stated, and the block-invariants test that runs
      the frame code and `va_start` in Kraken's semantics;
    - the frames harness, and the calls and varargs harness with the milestone's acceptance
      test;
    - the architecture parity table and its check, and the downstream-use and shape tests.
  - Proved: the layout theorems (`shape_spec`, `geometry_spec`, the slot, alignment and
    encodability theorems, `areas_disjoint`, `noWrap`, `check_static`), the classifier's
    properties (`classify_gpRegs` … `unnamed_eq`), the `va_list` arithmetic (`grTop_eq_cfa`,
    `vrTop_eq`, `VaStart.cursor_eq_save`, …), the generic fragment, linked and guarded laws and
    both instances' resolver independence, `alignedMachine`'s lift laws and `aligned_run_all`.
  - Stated here, proved in milestone 19 (see "Milestone 19" above): `EnterContract`,
    `LeaveContract`, `FunctionContract`, `CallRule`, `CallCorrectAligned`, `StartContract` and
    `FrameStartContract`. CFI correctness is tested only.
  - Not done here: floating point, HFAs, `d8`–`d15` and the FP/SIMD save area (18); the
    contracts' proofs (done in 19; `docs/KRAKEN.md`, "Kraken gaps for the AArch64 frame and call
    proofs (milestone 17)"); stack-clash probes, the dynamic area,
    `alloca`, the stack protector, BTI and PAC-ret (21). Static frames of 4 KiB or more are
    allocated without probes.
  - The AAPCS64 classifier, `AArch64Asm.Call.classify` (`AArch64Asm.Call.Classify`, which
    imports only `VerifiedAsm.Call.Types`), over the core's `CType` and `Signature`: lay types
    out with `Layout.struct .aapcs64` (or give their layout, the natural alignment of each
    aggregate included), call `classify sig unnamedArgs`, and read from the `CallLayout` each
    argument's `ArgInfo` (registers, a stack offset from `sp` at the call, or a by-reference
    copy's pointer) and the result's `RetLoc` (`.void`, registers, or the `x8` buffer). It
    returns `Except Unsupported`: `.fp` for a floating-point or HFA argument or result (until
    milestone 18) and `.x87` for a type containing an x87 type, which AAPCS64 does not have.
    `CallLayout.gccRules` lists the GCC-specific rules (`A64GccRule`) a signature may hit. `lake
    test` checks its locations against every passing `arg` and `ret` row of the committed GCC
    13.3, 15.2.0 and 15.2.1 probe tables (`docs/CALLS.md`, "AAPCS64 calls"). A typedef's `aligned` on a scalar argument
    is dropped: pass the base scalar. For a variadic callee, `FrameConfig.ofSignature` sizes the
    frame's general-purpose save area and `Frame.vaOps`/`Frame.vaStart` emit `va_start` from the
    frame's own geometry (`docs/ASM-aarch64.md`, "Calls and varargs on AArch64").
  - Each step's entry is below. Step 17.0 (the black-box probes of GCC, binutils and QEMU) has
    no entry of its own: its results are the committed probe tables (17.2) and the facts the
    frames harness relies on (17.8). Step 17.10 is these documents.
  - **17.1a, generic fragments and `Verified` (step 13.6)** (branch `m17-generic-fragments`).
    New `VerifiedAsm/Fragment.lean`: `Fragment A C` (directives over the architecture `A`,
    CFI, clobbers of type `C`, `{}` when omitted), with `append`/`++`, `cfiAt`, `cfiBuckets` and
    `items`. New `VerifiedAsm/Verified.lean`: `structure Machine` (the architecture, the state
    `Data`, Kraken's `step`, the directives' `usedLabels`; the clobber type `Clob` with its
    `Union` instance as a field, `Agree`, `Sub`, `disjoint`, `ReadsOnly` and the laws `agree_refl`, `agree_trans`,
    `agree_mono`, `frame`; the lift laws `lift_left`/`lift_right` for label-closed parts of
    `p₁ ++ p₂`), `Machine.run_left`/`run_right`, `layoutLeft`/`layoutRight`,
    `FragmentSpec.seq`/`seq_exit`/`of_eq`/`nil`/`weaken` over any machine, and
    `Verified M G` with `Chains`, `seq`, `seqFrame`, `weaken` and `comap` (`docs/ASM.md`,
    "Verified fragments"). It imports only Kraken's generic `Kraken.OmniSemantics` and
    `Kraken.Layout`. `X86Asm/Feasibility/Seq.lean` and `AArch64Asm/Feasibility/Seq.lean` are
    gone: both frame feasibility proofs and `Frame.Protector` lift runs with the core's
    `Machine.run_left`, and `Link.Lowering` uses `VerifiedAsm.Layout`'s address lemmas.
    `X86Asm/Verified.lean` keeps `Clobbers`, its laws and `ReadsOnly`, and
    has `X86Asm.machine` over Kraken's root-namespace `step1` and `FragmentSpec`, with
    `abbrev Fragment := VerifiedAsm.Fragment x86_64 Clobbers` and `abbrev Verified G :=
    VerifiedAsm.Verified machine G`; the x86-64 proofs call the core's `FragmentSpec` lemmas at
    `machine` (`FragmentSpec.seq (M := X86Asm.machine)`, …), with no x86-64 copies. `x86_64` and `aarch64` are now reducible, so that
    the core's `Kraken.Program x86_64.Instr x86_64.Const` is `_root_.Program` (and likewise
    on AArch64) to instance search and `simp`. New `AArch64Asm/Clobbers.lean`: `Clobbers` (`xregs`, `sp`, `nzcv`; `sp` is not a
    Kraken `XReg`), with `Agree` over everything outside memory and the program counter but
    the named parts (`pauth` and `tpidrEL0` always kept), `Sub`, `AgreeOn`, `disjoint`,
    `ReadsOnly`, their laws, and `AArch64Asm.machine`. `tests/A64ProgramTests.lean` builds a
    verified AArch64 fragment and sequences it. The x86-64 statement dump is unchanged up to
    the moved declarations (`lake exe statements`; the differences are listed in the PR).
  - **17.1b, generic linked and guarded fragments, and the resolver lemmas** (branch
    `m17-generic-linked`). New `VerifiedAsm/Guarded.lean`: `class GuardedMachine M` (`isCall`,
    and the step case of Kraken's `Eventually.mono_of_zeroSizePrefix` as the laws
    `step_mono`/`step_inert`), and over every such machine `noCalls`, `CallGuard`,
    `SizesAdvance`, `gstep`, `GEventually.of_noCalls`/`mono_of_zeroSizePrefix`/`append_left`/
    `append_right`/`lift_left`/`lift_right`/`of_sub`/`until_of_sub`, `GSpec` with `seq`/
    `seq_exit`/`of_noCalls`/`weaken`, `Sub` with `refl`/`left`/`right`/`trans`, `GRun` and
    `gstepUntil`. New `VerifiedAsm/Linked.lean`: `class ResolverMachine M` (`Resolver`,
    `resolver`, `withResolver`, the directives' `interp` under a resolver, and the laws
    `step_withResolver_resolver`, `step_at_withResolver`, `mono_withResolver` and the
    resolver-independence law `step_withResolver_of_free`, with `append_left_withResolver`/
    `append_right_withResolver` derived), `ResolverFree M` (stated through `interp`),
    `Resolves`, `LRuns`, `Sub.middle`, `addrIn`, `DataBlock A`, `Linked M G` with
    `FallsThrough`, `spec_mid`/`spec_start`/`spec_default`, `seqWith`/`seq`, `weaken`, `comap`,
    and `Verified.toLinked`, `Linked.thenVerified`, `Verified.thenLinked` (`docs/ASM.md`,
    "Verified fragments"). `X86Asm/Guarded.lean` and `X86Asm/Linked.lean` keep only the x86-64
    instances (`guardedMachine`, calls are `call`; `resolverMachine`, with
    `Directives.interp_resolver` and `step1_withResolver_of_free` as before), the stepping
    lemmas `geventually_of_interp`/`geventuallyUntil_of_interp`, `DataImage`, `RipFits` and
    `AbsFits`, and `abbrev Linked G := VerifiedAsm.Linked machine G`; the x86-64 proofs use the
    core's definitions at `machine` (`GSpec machine A p P Q`, `ResolverFree machine p`), with no
    x86-64 copies. New `AArch64Asm/Guarded.lean` (`isCall`: `BL`, `BLR` and `BLR_tlsdesc`;
    `guardedMachine`) and `AArch64Asm/Linked.lean` (`resolverMachine`, with its own
    resolver-independence proof, `Directives.interp_resolver` and `step1_withResolver_of_free`,
    through Kraken's AArch64 `withResolver` simp lemmas, no Kraken change; the syntactic check
    `resolverFreeB`, no relocation modifier in any operand, with `resolverFree_of_resolverFreeB`,
    a case analysis of `Operation.interp` after Kraken's `Operation.interp_mono`).
    `tests/A64LinkTests.lean` checks `resolverFreeB` (false with a `:got:` operand, true on
    `Seq.blRel`), proves `ResolverFree machine (Feasibility.Frame.prologue 16)` from it by
    `decide`, checks `isCall`/`noCalls`, and views a verified AArch64 fragment as a linked one.
  - **17.2: the shared frame description, `Signature` and the AAPCS64 layout.**
    - `VerifiedAsm.Frame.FrameDesc Saved` (`VerifiedAsm/Frame/Config.lean`) holds the fields both
      architectures share (`slots`, `saved`, `leaf`, `framePointer`, `dynamic`, `alloca`,
      `stackProtector`) and the derived `maxLog2Align`, `overAligned` and `savedDedup`. x86-64's
      `FrameConfig` extends `FrameDesc CalleeSaved` with `redZone`; its `pushes` still drops
      `%rbp` when it is the frame pointer.
    - `Signature` is the core's (`VerifiedAsm.Call.Signature`).
    - `VerifiedAsm.Call.Types` has AAPCS64's layout: `CType.agg` carries the natural alignment
      (`CType.naturalAlign`), the member declarations take an `alignAs` and a `typeAlign` (an
      `aligned` typedef's alignment, which a bit-field's container takes and a field keeps in
      `Member.field`), bit-fields have a `BitUnit` declared type (`__int128` included), and `Layout.struct`/`Layout.union` take the
      rules, `.amd64` or `.aapcs64` (`docs/CALLS.md`, "AAPCS64 layout").
    - The GCC 13.3.0, 15.2.0 and 15.2.1 probe results are committed under `tests/aarch64/abi/`, with
      the probe (`gen.py`, `run.sh` and its C and assembly helpers). `lake test` checks every
      `layout` row (218 types: sizes, alignments, every named member's offset or bit-field
      mask) against `Layout.struct`/`union … .aapcs64` (`tests/A64AbiTsvTests.lean`, whose
      table `c2lean.py` generates from the probe's declarations), and all of them match.
      GCC 13.3 (Ubuntu 24.04's native `gcc-13` on a hosted AArch64 runner) is measured, which
      completes 17.0b: it agrees with 15.2 on every `arg` and `ret` row and every layout; it
      rejects `z_bf0_flex` and `z_bf0_flex16`; and its `asm` rows for `c_stack` and `e_stack`
      differ only in instruction order and the registers of intermediate values (both listed in
      `differences.tsv`; `asm` rows are compared exactly).
      `scripts/check-abi-tsv.py` (arm job, `AArch64: ABI probe tables`) checks the compiler IDs,
      that the compilers agree, that each TSV has exactly the `layout`, `arg`, `callee`, `va`,
      `ret` and `retcaller` rows the generator expects, that every replay (`callee`,
      `retcaller`, each with both argument values) is `ok` or listed in `unresolved.tsv` (empty),
      that the table is the generated one, and that a type a compiler rejects (`unsupported`,
      left out with its cases) is listed in `differences.tsv`. The `va` rows are the `va_list` cursors and the
      save areas' 16-byte alignment; where GCC put the save areas is a diagnostic (`vaaddr`). The
      passing rows are asserted by 17.6, and the `va` rows by 17.7.
    - x86-64 is unchanged for the types it could express: the calls and frames harness
      generators write byte-identical output for the CI seeds, `CallTests`' assertions are
      kept, and every theorem statement is kept up to the renames (Notes for consumers). A
      nested aggregate aligned for its typedef no longer reports `misalignedAggregate`.
  - **17.3: the AArch64 frame description, geometry and check** (`docs/ASM-aarch64.md`,
    "Frames on AArch64").
    - New `AArch64Asm/Call/Start.lean`: `Varargs.Start` (NGRN and the named stack arguments'
      size), from which the general-purpose save area and, in 17.7, `va_start` are sized.
    - New `AArch64Asm/Frame/Config.lean`: `CalleeSaved` (`x19`–`x28`, with `xreg`, `dwarf` and
      `name`), `dwarfSp`/`dwarfFp`/`dwarfLr`, and `FrameConfig extends FrameDesc CalleeSaved`
      with `start`.
    - New `AArch64Asm/Frame/Layout.lean`: the derived flags (`fp`, `record`, `realign`), the
      sizes (`G`, `Sv`, `P`, `A_b`, `N`, `realignMax`), the five shapes (`Shape`, `shape`), the
      `Adjust` classes of a constant `sp` adjustment, the steps that move `sp` or set `x29` with
      the CFA after each (`Step`, `Track`, `cfaAt`, `cfaLeaveAt`), `Geometry`/`geometry`,
      `FrameLayout`/`layout`, `FrameConfig.check`, `CheckedFrameConfig` and
      `FrameConfig.checked`. Proved for every configuration: `shape_spec`, `geometry_spec`,
      the slot theorems (`slots_disjoint`, `slot_aligned`, `slot_within`, `slot_addr_aligned`,
      `outgoing_first`, `slot_ge_out`), the alignment of `sp` after every step
      (`prologue_aligned`, `epilogue_aligned`, `realign_aligned`), `epilogue_returns` (exact:
      no upward move passes the entry `sp`), `realign_step`,
      encodability (`push_imm_ok`, `save_offsets_ok`, `alloc_encodable`), `gpSave_end`,
      `areas_disjoint` (the areas tile `[B, E)`), `realignGap_le`/`realignGap_max`, `noWrap` and
      `check_static`. `tests/A64FrameTests.lean` (`lake test`) has `#guard`s for every shape
      and the plan's cases.
  - **17.4: the AArch64 frame code and CFI** (`docs/ASM-aarch64.md`, "Frames on AArch64").
    - New `AArch64Asm/Frame/Code.lean`, whose emitters read only `Geometry`: the instruction
      builders; `allocProg`, `deallocProg`, `realignProg`, `pushProg`, `popProg` and the step
      lowering `stepProg`; `Geometry.saveProg`, `reloadProg` and `gpSaveProg`;
      `Geometry.enterProg`/`leaveProg` with `enterCfi`/`leaveCfi`, `enterClobbers` and
      `leaveClobbers`; `Frame.enter`, `Frame.leave`, `Frame.epilogue (last := false)`; and
      `FnPart`, `FnPart.ok` and `Frame.function`, with the plan's control-flow obligations
      (branches only to `.L` labels of the body, no data or CFI in code, no returns, no calls
      in a leaf), and, for the unwind row, no write to `sp` or to a register of `x19`–`x30`
      the row keeps (`Writes.ofInstr`, `FnPart.keeps`), and no `bl` with an addend or to a label
      of the function other than its entry; not overwriting the record and the save slots,
      and calling only valid callee entries otherwise, are the body's obligations in 17.5's
      contracts. `AArch64Asm.Fragment` abbreviates the core's `Fragment aarch64 Clobbers`.
    - New `tests/CfiRows.lean`: the CFI row interpreter, moved out of
      `tests/BlockInvariantsTests.lean` and taking the CIE row; the x86-64 test uses it with
      its CIE, unchanged.
    - `tests/A64FrameTests.lean`: the text of each shape; `Frame.function`'s output passing
      `AArch64Asm.check` under every code model; the refusals; the CFI rows at every
      instruction of about a thousand configurations against a symbolic execution of the frame
      code. `tests/aarch64/printed.sh` assembles the shapes' functions (`frames`).
  - **17.5: the AArch64 frame and call contracts, stated; block invariants** (#119;
    `docs/ASM-aarch64.md`, "The contracts").
    - New `AArch64Asm/Frame/Spec.lean`: `SpAligned`, `alignedStep`, `alignedMachine` (the
      core's `Machine` over Kraken's `step1` restricted to aligned states, its lift laws
      proved) and `alignedGuardedMachine`; the frame's memory from `Geometry` (`GpArea`,
      `SaveArea`, `RecordCell`, `BodyArea`, `LocalArea`, `FrameParts`, `stackNeed`); the
      invariants `FrameInvS`, `FrameInv`, `SameArgs` and `AfterLeave`; and the contracts, as
      `Prop`s: `EnterContract`, `LeavePreservesMem`, `LeaveContract`, `FunctionContract` (over
      `fnProg` linked as `LinkedAs`, with the body's semantic obligations in `BodyInv`:
      `UnwindCells`, the live unwind registers, and calls only to valid entries,
      `EntersValidCallee`), `CalleeContract`, `CallRule`, `AlignedVeneer`,
      `AlignedVeneerAvoiding`, `CallCorrectAligned`, `StartContract` and `FrameStartContract`.
      Proved: the aligned machine's laws, `aligned_run_all`, `AlignedVeneer.refl`,
      `FrameInvS.sp_aligned`, `FrameInvS.vaStart_operands`, `FrameInvS.toFrameInv`,
      `FrameInvS.unwindCells`, `LinkedAs.append`, `linkedAs_call`, and the non-vacuity checks
      `FrameInvS.body_nonempty`, `Geometry.bodyArea_of_parts`, `CallRule.callee_of_skipped`,
      `CalleeContract.of_eq`, `Called.not_returned` and `StartContract.va_ne_save`. The
      contracts are proved in milestone 19.
    - New `tests/A64BlockInvariantsTests.lean` (`lake test`; 3000 random configurations
      nightly through `LXA_BLOCK_STATES`): `Frame.enter`, both epilogues, `gpSaveProg` and
      `Frame.vaStart` run in Kraken's AArch64 semantics from every shape, with the clobbers,
      every store's address, `FrameInv`'s registers and cells, the `va_list` fields, `sp`'s
      alignment in every state, the restored registers, the live `x29`/`x30` of recordless
      frames and the CFI rows at every boundary checked, half the runs with pointer
      authentication on; fifteen broken fragments are each reported.
  - **17.6: the AAPCS64 classifier** (branch `m17-a64-classify`; `docs/CALLS.md`, "AAPCS64
    calls").
    - New `AArch64Asm/Call/Classify.lean` (imports only `VerifiedAsm.Call.Types`):
      `classify : Signature → List CType → Except Unsupported CallLayout`, with stage B
      (`marshal`: a type containing an x87 type refused first as `.error .x87`, then the
      zero-size rule, then FP scalars and HFAs refused as `.error .fp`,
      by reference over 16 bytes, B.5 rounding and B.6's natural-alignment rule) and stage C
      (`placeArg`: C.10 even pairs, C.13 exhaustion, C.14 slot alignment), results in
      `x0`/`x0`–`x1` or through `x8`, `byRefCopies`, `ngrn`, `stackSize`, `nsrn = 0`, and the
      GCC-compatibility rules `A64GccRule` (`emptyNoSlot`, and the GCC 9.1, 13.1 and 12.1
      notes as `bitfieldAlign`, `packedBitfield` and `hfaZeroWidth`). HFA detection
      (`isHomogeneous`) follows GCC's classification of size-0 members and the padding rule.
      `valueBits` gives a narrow integer's value bits (`_Bool`: 8). `Member.bitfield` records
      the declared type's alignment for `packedBitfield` (Notes for consumers).
    - New `AArch64Asm/Call/Properties.lean`: `classify_gpRegs`, `gpRegs_nodup`,
      `even_of_align16`, `whole`, `exhausted`, `zeroSize_nowhere`, `stack_aligned`,
      `stackSlots_disjoint`, `stackSlots_bounded`, `stackSize_mod8`, `byRef_iff`,
      `ret_indirect_iff` and `unnamed_eq`.
    - `tests/A64AbiTsvTests.lean` checks every `arg`, `ret`, `callee`, `retcaller`, `psabi` and
      `asm` row of the three probe tables (19034, 598, 3006, 598, 324 and 60 rows), all
      passing: the `arg` and `ret` rows against `classify`'s locations, the `callee` and
      `retcaller` rows for a passing replay, the `psabi` rows against `gccRulesOf` and the `asm`
      rows against `narrowTable`; `scripts/check-abi-tsv.py` lists those probes as asserted and checks
      `narrowTable` against `narrowcall.c`.
      `tests/A64CallTests.lean` has the plan's fixed cases, with GCC's locations hard-coded.
  - **17.7: varargs** (branch `m17-a64-varargs`; `docs/CALLS.md`, "AAPCS64 variadic
    functions").
    - New `AArch64Asm/Call/Varargs.lean`: `Varargs.Start.ofSignature` (the named parameters'
      classification, refusing FP and x87 ones), `FrameConfig.ofSignature`, `VaList`, `Addr`,
      `Scratch`, `StartOps`, `StartOps.check`, `StartOps.clobbers` and `Varargs.start`, with
      x86-64's shapes and a scratch pair; and `Geometry.vaOps` (a `VaStart`: the frame's own
      `Start` and operands, proved to be the geometry's) with `Frame.vaStart`, and
      `Geometry.slotAddr`, from one computed `Geometry` (`Frame.vaOps` and `Frame.slotAddr`
      wrap them for a checked frame). The code stores through the `va_list`'s base when its displacement is a
      multiple of 8 in `[0, 16352]`, else through the address scratch. It shares the frame
      code's `Frame.movInto` and `movShift`.
      Proved: `grOffs_eq`,
      `stackOffset_eq`, `ofSignature_start`, `gpArea_end_aligned`, `vaList_offs`,
      `VaStart.start_unique`, `VaStart.cursor_eq_save`, `grTop_eq_cfa` and `vrTop_eq`
      (`__vr_top = E − alignUp G 16`, GCC's value) for a frame's `VaStart` in every shape, `direct_offsets` and `direct_iff`.
    - `tests/A64AbiTsvTests.lean` checks all 3025 `va` rows of the three probe tables against
      the model (`vaFailures`), in four frame shapes; `scripts/check-abi-tsv.py` lists `va` as
      asserted, and nothing is pending. `tests/A64VarargsTests.lean` has the plan's `#guard`s
      and every refusal; its `vaProgram` passes `AArch64Asm.check`, and `tests/aarch64/printed.sh`
      assembles it.
  - **17.8: the frames harness** (#117; `docs/ASM-aarch64.md`, "Tests and the frames
    harness").
    - `tests/A64FramesGen.lean` (`lake exe a64-frames-gen`): random `Frame.function`s of every
      shape and the directed cases (17.3's fixed `onePush` and `noRecord` cases, an early
      return from every shape, frames past 1 MiB and past 2^24 bytes), each checked as a
      program of its own; bodies that check the arguments and the general-purpose save area,
      clobber what they may, write and check every slot, trap with `brk`/`udf` and call
      helpers with 0 to 4 stack arguments through `CodeModel.call`.
    - `tests/aarch64/frames/{run.sh,driver.c,trampoline.S}`: the C driver checks `x19`–`x29`,
      `x30` and `sp`, the helpers' arguments and entry `sp` alignment, the traps (each with
      `sp % 16 = 0` in the `ucontext`), the early returns and `_Unwind_Backtrace`; large frames
      run on `mmap`'d stacks of their own; natively, a SIGBUS is a failure and a SIGBUS
      self-test runs first (skipped, with a message, under QEMU).
    - `tests/aarch64/frames/check_cfi.py`: every unwind row of every generated function
      against an abstract interpretation of its instructions, from both `readelf` views, with
      the two views compared at every instruction and, at every reachable one, the return
      address and `sp`'s alignment, and the state at every `ret`, checked; `--self-test` passes with binutils 2.41, 2.42, 2.45.1 and 2.46.
    - CI: "AArch64: frames harness" (`run.sh 150 1 2 3 4`) on the arm job, and ten seeds of
      2000 nightly with Ubuntu's AArch64 cross toolchain under QEMU.
  - **17.9: the calls and varargs harness and the acceptance test** (`docs/CALLS.md`, "The
    AAPCS64 calls and varargs harness").
    - `tests/A64CallsHarness.lean` (`lake exe a64-calls-harness`) and
      `tests/aarch64/calls-harness.sh [quick|long] [SEED...]`, with
      `tests/aarch64/calls/{stubs.S,harness.c,harness.h}`: random `.aapcs64` layouts (integers,
      pointers, `_Bool`, `__int128`, bit-fields of every unit, zero-length and flexible arrays,
      empty structures, `packed`, whole-aggregate and member alignment, `float` and `double`
      members), each asserted against GCC; the GCC oracle, which finds by replay where a GCC
      callee consumes each composite with a float member (size-0 ones included) and requires
      the classifier to refuse exactly those in FP lanes, and, for a composite of nonzero size
      with no value byte, checks the general-purpose cursor's advance rather than a location, with every accepted fixed
      candidate also run in its own signatures (`cand<j>`, `cand<j>v`); directions A (GCC calls a generated `Frame.function`), R (a
      recording stub), B (a generated caller calls GCC, with each by-reference pointer checked
      to be its copy slot, not the original) and C (a generated variadic function runs
      `Frame.vaStart` twice, checked against the captured entry registers, then read by GCC with
      `va_arg` and `va_copy`), all predicted by the public variadic `classify`; the acceptance
      signatures `acc`, `accV1` and `accV2`; poisoned unspecified bits; `sp`'s alignment at
      every stub and GCC-side entry; and the sixteen mutations (`resX7`, `saveX7`, `refusePadding`
      and `zwUnionSkew` among them), each caught in every direction it affects.
    - `check_cfi.py` checks every generated function, with each call's writable ranges
      (`--callee [FUNC:]SYM=BYTES[,OFF:LEN@LOC]...`, each range bound to the `x0`–`x8` register or
      stack word that points to it; `--result`; `--names`), realigned frames included, with
      `sp`-relative outgoing words, spills and reloads tracked and pre-indexed stores through
      `x8` modelled.
    - Two library rules the harness found: in a union, a zero-width bit-field breaks an HFA
      (`isHomogeneous`; GCC passes `union { int : 0; double d; }` in `x0`), and an unpacked
      bit-field whose width is an integer mode's and which starts at a multiple of it is laid
      out as an ordinary field of that mode (`Layout.bitfieldAsField`), on both architectures;
      this is GCC's rule, not AAPCS64's or the psABI's.
    - CI: "AArch64: calls and varargs harness" (`quick 1 2`) on the arm job, and five seeds of
      2000 nightly with Ubuntu's AArch64 cross toolchain under QEMU.
  - **17.11: architecture parity** (#118, the x86-64 API, and branch `m17-parity-table`;
    `docs/ASM.md`, "Architecture parity").
    - x86-64's `Frame.function` and `functionWith` take a `List FnPart` (`code f` or
      `earlyReturn`), `Varargs.Start.ofSignature` returns `Except String Start`, and
      `StartOps.clobbers` is new; their body check, `FnPart.ok`, came with issue #115 (see
      "Notes for consumers"). AArch64's raw `va_start` is `Varargs.start s o :
      Kraken.AArch64.Program`, x86-64's shape, and `AArch64Asm.Verified G` has x86-64's
      definition.
    - The parity table `tests/parity.txt` and `scripts/check-parity.py` (CI step "Architecture
      parity", both jobs, with self-tests): every frame, call, varargs and fragment entry point
      is exported by both umbrella modules with the same printed signature up to the architecture
      namespace, or its row says why not.
    - `tests/ModuleUse.lean` uses every entry point on both architectures from a downstream
      `module`, unfolding AArch64's `FrameInv`, `FrameInvS`, `CallRule` and `StartContract` and
      x86-64's `FrameInv`. `tests/ParityShape.lean`, importing only `X86Asm` and `AArch64Asm`,
      is the shape test `parity_consumer`, one consumer instantiated for both.

- **Milestone 16: AArch64 program structure** (PLAN.md, milestone 16): done. The steps are those
  of the milestone-16 plan, and the guide is `docs/ASM-aarch64.md`, "Code models on AArch64" and
  "The AArch64 link model".
  - What landed:
    - the 17 AArch64 relocation kinds of the encoder's table, none of them TLS, the GOT kinds
      included (`ABS16`, `PREL16`, the `MOVW_*` kinds and the others of `docs/ASM-aarch64.md`,
      "Kinds not in scope", are refused);
    - the three code models (`nonPic`, `pie`, `pic`, each with the small address-size model)
      with their checker rules, copy relocations and canonical PLT entries as opt-ins, and the
      link check;
    - the emitters;
    - the link model over the core's `LinkCore`, with its range theorem and the lowering
      theorems for every emitted sequence;
    - ELF hygiene without the property note (checked by the oracles);
    - the data and link oracles.
  - Proved: the range theorem (`Fixup.value_ok`, `Program.relocs_ok`,
    `CheckedProgram.relocs_ok`), the link check's guarantee (`CheckedProgram.fixups_allowed`,
    `encode_ok`, `word_modelled`), and the lowering theorems (`dataAddr_correct`,
    `funcAddr_correct`, `dataLoad_correct`, `call_correct`, `call_direct_correct` and the copy
    and canonical-PLT variants).
  - Both are stated relative to the model. That the model's addresses are the linked image's is
    an unformalised assumption; the call-resolution assumption `Veneer` and the per-fixup range
    premises (`ADR_GOT_PAGE`'s unchecked by `ld`) are hypotheses. The tests against GNU `ld` give
    evidence for selected behaviours these rely on, not a direct test of them: the link oracle
    runs linked samples, compares each result with C's and inspects selected ELF fields, but
    builds no `LinkModel`; `tests/aarch64/veneer.sh` checks that a branch lands at a veneer's
    entry and where the veneer goes, and that a branch lands at a PLT entry (the offset into it
    included), but not where the PLT entry goes. Nothing checks the whole `Veneer` contract.
  - Not done here: the PIC and interposition harnesses (the two-library test and its
    hidden-visibility counterpart; done in milestone 19, step 19.9), the TLS kinds (20), and
    the property note (21).
  - Each step's entry is below, newest first. Three steps have no entry of their own:
    - **16.0** (black-box probes of GNU `ld` 2.42, 2.45.1 and 2.46,
      `lxa-scratch/m16-probe/v3/REPORT.md`; no PR). Its results are in the 16.4 rules and in
      `docs/ASM-aarch64.md`, "What GNU `ld` does".
    - **16.2, the core link model** (#90, branch `m16-linkcore`). New `VerifiedAsm/Link/Core.lean`
      holds `VerifiedAsm.Link.LinkCore D addr`, the half of the link model every target shares
      (`docs/ASM.md`, "Link model"): `pre`, `localDef`, `sel`, `got`, `plt`, `inUnit`,
      `localBound`, `remote`, `LinkCore.Agrees`, `LinkCore.Wf` with `Wf.bind_local`,
      `Wf.bind_inUnit` and `Wf.bind_of_not_remote`, and `interpose` with `interpose_wf`,
      `interpose_bind` and `bind_eq_of_not_pre`. `X86Asm.Link.LinkModel` extends
      `LinkCore Def Def.addr` with its TLS fields, and `LinkModel.Wf` extends `LinkCore.Wf`
      with `tls_static`; the x86-64 theorems are restatements of the generic ones. `lake exe
      statements` gains `--erase` and `--explicit`, which compared the statement dumps across
      the rebase, and `scripts/statements-selftest.sh` runs in CI.
    - **16.3, the GOT relocation kinds** (#89, branch `m16-got`).
      `RelocKind.adrGotPage` (`R_AARCH64_ADR_GOT_PAGE`, `adrp Xd, :got:s`) and `ld64GotLo12Nc`
      (`R_AARCH64_LD64_GOT_LO12_NC`, a 64-bit `ldr Xt, [Xn, :got_lo12:s]`). The core's
      `Fixup.valueWith`, `Fragment.resolveWith` and `withGot`, and `RelocInfo.viaGot` and
      `addendZero`. `normalise L G pc i` (see "Notes for consumers"). The printer's rules
      accept exactly the two forms. In the encoding oracle, the GOT samples are linked against
      `ld`'s `.got`, and the far GOT samples sit at the ends of the ±4 GiB reach.
    - **16.9, the AArch64 link oracle** (#103, branch `m16-a64-linkoracle`). New
      `tests/A64LinkSample.lean`, `tests/A64LinkOracle.lean` (`lake exe a64-link-oracle`) and
      `tests/aarch64/link-oracle.sh`, run by the new arm-job step "AArch64: link oracle" and by
      the nightly run (Ubuntu's AArch64 cross toolchain under QEMU). It checks:
      - the code-model samples, linked `-no-pie`, `-pie -z text` and `-shared -z text` (with a
        PIE harness that interposes) and run, every access equal to C's;
      - ELF hygiene on every output: no `TEXTREL`, `GNU_STACK` `RW` without `E`, and
        `.note.GNU-stack` on every object the script assembles or compiles on its own (the C
        harnesses compiled within a link are covered by the output's `GNU_STACK` only);
      - the negatives `ld` refuses, and the `ld` facts of 16.0;
      - the copy-relocation and canonical-PLT samples and cases;
      - veneers;
      - the edges of the `ADR_PREL_PG_HI21`, `ADR_GOT_PAGE` and `PREL32` ranges.

      It passes with binutils 2.42, 2.45.1 and 2.46.
    - **16.11, the documentation pass**: this entry; `docs/ASM-aarch64.md` restructured into
      "Code models on AArch64" (with "What GNU `ld` does") and "The AArch64 link model" (the
      model, `SmallModel` and the per-relocation bounds, the range theorem, the call-resolution
      assumption `Veneer`, the lowering theorems), the encoder's relocation-kind table, and
      "Forms outside the supported milestones"; `docs/ASM.md`, `docs/KRAKEN.md` (gaps L3 to
      L6, and A5's lowering premise) and `docs/AARCH64-TOOLCHAIN.md` (the step "AArch64: branch
      veneers") brought in line.
- **The AArch64 code-model emitters, and the CLI fixtures for calls to undefined weak symbols**
  (milestone 16, steps 16.5 and 16.10; branch `m16-emitters`; `docs/ASM-aarch64.md`,
  "Code models on AArch64").
  - `AArch64Asm.Program.CodeModel`: `Access` (`pageLo12`, `got`) and `CallAccess` (`branch`,
    `gotCall`), `CodeModel.access` and `callAccess`, the sequences `Emit.addrSeq`, `loadSeq`,
    `callSeq` and `Emit.items`, and the emitters `CodeModel.dataAddr`, `dataLoad`, `call` and `funcAddr`, into any `XReg`. An
    indirect name's address comes from its GOT slot; a call is a `bl`, except to a nullable name,
    which goes through its GOT slot into `x16`, skipped to a fresh label the caller gives when
    the slot holds 0, then `blr x16` (Q4): an absent weak function is not invoked (`x16` is
    still clobbered). `dataLoad` takes `aligned`: without it, the direct load forms the address
    and loads through it, for a name not known to be 8-aligned. A load through the GOT needs the
    name present (`dataAddr` and a test for 0 handle absence).
  - `tests/A64LinkTests.lean`: the emitted text, and every emitter's output for every kind of
    name passing `check` under the code model it was emitted for (with the opt-ins for copyable
    and canonical-PLT names under `nonPic`). `--pic`'s output passes under every code model,
    into every register; a direct sequence to an indirect name, and a `bl` to a nullable one,
    are refused; two nullable calls need distinct skip labels, and a skip label may not be a
    section name; a scaled load to a label at offset 4, or in a section aligned to 4, is refused
    and the unscaled form accepted; from a non-allocated section the opt-in direct sequences
    force nothing.
  - The CLI: step 16.4 already enabled `--assume-copy-relocs` and `--assume-canonical-plt` and
    added `got.json`, `copyreloc.json` and `canonical_plt.json` (16.10's `extern_direct.json`
    and `extern_fnaddr.json`). New fixtures `tests/json/aarch64/valid/weak_call.json` (a `bl` to
    an undefined weak symbol, exit 4 under every code model), `weak_call_skip.json` (the
    sequence `CodeModel.call` emits for it; also run against `tests/aarch64/lib/weak_fn.s`,
    which supplies `wk`, checking the call reached it), `weak_call_lib.json` (that call in a
    shared library, run from executables without and with `wk`) and `weak_got_call.json` (its address from the GOT
    slot, tested for 0), each linked and run non-PIC and PIE with the symbol absent by
    `tests/aarch64/cli.sh`). The schema is unchanged.
  - x86-64 is unchanged.
- **Checker follow-ups** (after 16.4; branch `fix-a64-dynwords`, PR #102), from black-box `ld`
  probes (2.42, 2.45.1, 2.46): an 8-byte word that may be a dynamic relocation must be 8-aligned
  (`Interface.dynWord`, `Interface.dynWordAlignIssue`; `ld` emits an unaligned `R_AARCH64_RELATIVE`
  or `ABS64` silently). "May be": any allocated section; under `nonPic`, a preemptible name unless
  it is not nullable and a copy relocation or canonical PLT entry is forced for it (then `ld`
  resolves the word at link time, black box); an undefined hidden weak name is resolved at link time
  too. And two `b`/`bl` to one global symbol may not carry different addends
  (`Interface.sharedVeneers`; `ld` routes both through one veneer, so one reaches the wrong address,
  `tests/aarch64/veneer.sh` of step 16.6), unless guaranteed in reach (`Interface.veneerShared`: a
  label of the branch's own section that is not weak; targets that may go through the PLT are left
  to `bRuleErrors`). That no two branches to one symbol across the final link's inputs carry
  different addends, that forcing references survive the link where references accepted on their
  evidence do (no `--gc-sections` of them alone), and that the link keeps input-section alignment
  (no lowering `SUBALIGN`) are documented whole-link requirements. Tests in
  `tests/A64LinkTests.lean`.
- **Fix: folded 4-byte words** (after 16.4; branch `fix-a64-word-fold`). GNU `as` folds a
  4-byte data word to a local label into the section symbol plus the label's offset plus `A`,
  and refuses the word unless that value is in `(-2^32, 2^32)` (black box, 2.42, 2.45.1, 2.46;
  `lxa-scratch/m164-probe/p19.sh`). The checker now refuses such words
  (`Interface.foldedWordIssue`), and `tests/A64LayoutTests.lean`'s `words` program, which 16.4
  had moved past that bound (hosted arm64 CI red since `9fab047`), is back within it, with a
  boundary case on each side (`wordsfold` and `wordsfoldrel` in `rejected`, which
  `tests/aarch64/layout.sh` checks `as` refuses) and a global label that is not folded.
- **The AArch64 code-model checker and link check** (milestone 16, step 16.4; branch
  `m16-codemodel`; `docs/ASM-aarch64.md`, "Code models on AArch64"). They replace milestone
  15's conservative reference rule, and 16.3's temporary refusal of the GOT forms.
  - New `AArch64Asm.Program.CodeModel`:
    - the references (`Ref`, `RefField`, `instrRefList`, `wordRef`), with `Ref.kind?` and
      `Ref.resolvedByAs`;
    - the per-reference rules (`Check.refError?`, `RefIssue`);
    - the forcing rules: `Check.forcesCopy`, `Check.forcesCanonicalPlt`, `Check.copyExempt`.
  - New `AArch64Asm.Link.Relocs`:
    - the emitted relocations (`itemFixups`, `AArch64.wordFixup`) and `CodeModel.kindOk`;
    - `Program.relocErrors`, `Program.allowed_of_relocErrors` and
      `Program.encode_ok_of_relocErrors`.
  - In `AArch64Asm.Interface`:
    - stage 7 is `checkLink`, which is `checkCodeModel` plus the emitted relocations
      (`relocErrors_of_checkLink`, `encode_ok_of_checkLink`);
    - `CheckedProgram.checkLink`;
    - `Target.assumeCopyRelocs` and `Target.assumeCanonicalPlt`, which are the CLI's
      `--assume-copy-relocs` and `--assume-canonical-plt` for `--target=aarch64` (no longer
      "not yet supported").
  - The rules follow the 16.0 black-box probes of GNU `ld` 2.42, 2.45.1 and 2.46
    (`lxa-scratch/m16-probe/v3/REPORT.md`, and for the review of #97
    `lxa-scratch/m164-probe/p10.sh` to `p13.sh` and `py/p12.py`):
    - GOT forms reach any global or weak symbol, but no name of local binding;
    - no `b`/`bl`, and no direct reference other than a writable `ABS64` word, to an undefined
      weak symbol, hidden ones included;
    - no direct reference to a preemptible name other than a writable `ABS64` word, except under
      `nonPic` with an opt-in, relying on a copy or canonical PLT entry the program forces
      (from any section, `.tdata` and non-allocated ones included). From any allocated section,
      `.tdata` included, `adrp` and `PREL` force either; `:lo12:` and `ABS64` force a copy only
      from a read-only section and a canonical PLT entry from any (a black-box probe of section
      kind × form × target);
    - a scaled `:lo12:` access to a function relying on a canonical PLT entry has an addend
      that is a multiple of its size (the entry is 8-aligned: 16-byte entries, 24-byte ones
      under `-z force-bti` or `-z pac-plt`); a global common replaced by a strong definition
      elsewhere in the link needs that definition at least as aligned (a link requirement), and
      so does a weak definition (`ld` refuses a misaligned access, black box,
      `lxa-scratch/m164-probe/p16.sh`), and so does a canonical-PLT import that another object
      of the link defines (no entry is made; `ld` refuses the misaligned access, `p18.sh`);
    - a hidden import reached by a `PREL32`, `PREL64` or `ABS32` word, or by `adrp` under
      `pie`, must not be `STT_GNU_IFUNC` in the object that defines it, a link requirement
      (`ld` refuses those forms and links the others correctly, `p18.sh`);
    - `ABS32` only under `nonPic`, and to a shared library's name only by relying on a copy or
      canonical PLT entry another reference forces;
    - under `nonPic`, a writable `ABS64` word to an extern name not declared an object needs
      `--assume-canonical-plt` (`ld` resolves it to a canonical PLT entry when the reference or
      the provider's symbol is `STT_FUNC`; an untyped reference to an untyped export stays a
      dynamic `ABS64` with the function's address, black box,
      `lxa-scratch/m164-probe/p15.sh` and `p17.sh`), and to an undefined
      weak one of default visibility is refused (`ld` gives it a PLT entry that is not
      canonical);
    - an `ABS64` word in `.tdata` is a dynamic word like one in `.data`, and to an undefined
      weak symbol a dynamic word has no addend (`ld` resolves it to `S + A`);
    - the link check is stage 7 and assumes stages 1 to 6 passed; its guarantee is stated on a
      checked program (`CheckedProgram.fixups_allowed`, `encode_ok`, `word_modelled`). It
      still reports an instruction the encoder does not encode, and a data word outside the
      modelled shapes, as `unencoded`;
    - GOT forms and scaled `:lo12:` accesses obey the layout rules too: no GOT form to a symbol
      of a non-allocated section (for a definition in another object, such as a hidden import's,
      a whole-link requirement), and a common symbol's alignment and extent bound the
      accesses to it;
    - a relocated reference stays within its label's section, or has `|A| ≤ 2^22` to an
      external name; to a weak definition it obeys both, since a strong definition in another
      object replaces it and the relocation is against the symbol (black box, `p16.sh`).
  - Under `nonPic` with `--assume-canonical-plt`, undefined functions are printed `STT_FUNC`
    (`Target.typedImports`, as on x86-64): for an untyped reference to a provider exporting the
    function untyped, `ld` copies its bytes (`R_AARCH64_COPY`) instead of making a canonical PLT
    entry (black box, `lxa-scratch/m164-probe/p15.sh`).
  - The link check's guarantee is about the modelled relocations (`itemFixups`); that they are
    what GNU `as` emits is a separate assumption, checked by the encoding oracle for
    instructions (the section-symbol folding included) and, for data words, by
    `words.json`'s full relocations and the CLI cases' relocation types (in bulk by 16.8b's data
    oracle).
  - The ±4 GiB GOT window is a hypothesis: `ld` never checks `ADR_GOT_PAGE`.
  - Gap: the link check's guarantee (`CheckedProgram.fixups_allowed`) covers the relocations
    of instructions and data words only. Those GNU `as` generates for metadata, such as
    `.eh_frame`'s `R_AARCH64_PREL32` to the code from the CFI directives, are not modelled or
    checked (not assigned).
  - Tests:
    - `tests/A64LinkTests.lean` (new): every rule under each code model and opt-in, the cases
      `ld` mislinks silently, the forcing rules, `kindOk`, and `Ref.kind?` against the
      encoder's fixups;
    - `tests/A64LayoutTests.lean`: the reference cases are updated;
    - the fixtures `tests/json/aarch64/valid/{got,copyreloc,canonical_plt}.json`, linked and
      run by `tests/aarch64/cli.sh`: GOT loads non-PIC and PIE, and a copy and a canonical PLT
      entry non-PIC with the opt-ins, each checked against the GOT slot's view;
    - `tests/json/aarch64/valid/interpose.json`, written `--pic` and linked by `cli.sh` as a
      shared library (`-shared -z text`) with an executable that defines `g` too
      (`tests/aarch64/lib/interposer.s`, the new `a64run.main`): the library's GOT load and
      its writable 8-byte word both see the executable's `g`;
    - `tests/json/aarch64/valid/canonical_plt_word.json`, linked non-PIC by `cli.sh`: a
      writable 8-byte word is the only reference forcing `puts`'s canonical PLT entry, and an
      `ABS32` word relying on it holds the same address as the GOT slot;
    - `tests/json/aarch64/valid/canonical_plt_untyped.json`, linked by `cli.sh` against a
      library exporting the function untyped (`tests/aarch64/lib/untyped_fn.s`, the new
      `a64run.dso`): the direct address is the library's view, and a call through it works;
    - `tests/json/aarch64/valid/localfn.json`: words naming a local function, whose symbol
      GNU `as` 2.46 keeps in the relocation and 2.42 and 2.45.1 fold into the section symbol
      (black box, `p18.sh`): `a64fixups` and `a64fixupsFolded`, both checked against the model;
    - `tests/json/aarch64/valid/words.json` with `a64fixups`: the data words' relocations
      (`ABS64`, `PREL32` and `PREL64`, with addends, across sections, against section symbols,
      and those `as` resolves), the model's (`A64LinkTests.wordFixupFailures`, `lake test`)
      against GNU `as`'s (`cli.sh`, type, place, symbol and addend).
  - x86-64 is unchanged.
- **The AArch64 lowering theorems** (milestone 16, step 16.7; branch `m16-a64-lowering`;
  `docs/ASM-aarch64.md`, "The lowering theorems").
  - New `AArch64Asm.Link.Lowering`: `RunsAt` (code anywhere in a link unit `before ++ (code ++
    rest)`, labels resolved in the whole unit, run under a resolver; `Runs` at the start of a unit,
    `RunsAt.of_fragment`, `getElem?_mid`), the sequences written out (`Seq.*`, each equal to its
    emitter by `rfl`), the sequence lemmas (`pageAddr_at`, `pageLoad_at`, `pageAddrLoad_at`, stepped
    by hand at any index with a symbolic register; `gotAddr_runs`, `gotLoad_runs`, `blRel_runs`,
    `gotCall_runs`), the call as linked (`linkedCall`, its `bl`
    the branch by its resolved `CALL26` field, `Seq.blRel`; `linkedCall_branch`,
    `linkedCall_gotCall`, `linkedCall_length`, `relocSym_call26`), `Keeps`, the call-resolution
    assumption `Veneer` (with `Veneer.refl`), `Called`, `LinkModel.GotReady`, `CallReady`,
    `LinkModel.pre_of_nullable`, and the theorems `dataAddr_correct`, `funcAddr_correct`,
    `dataLoad_correct`, `call_correct`, `call_direct_correct`, `dataAddr_copy_correct`,
    `dataLoad_copy_correct` and `funcAddr_plt_correct`, for every code model and destination
    register. The address and load theorems give the final state exactly (only the destination
    register changes).
  - New `LinkModel.addrValue` (`AArch64Asm.Link.Model`, with `absValue_eq_addrValue` and
    `addrValue_of_not_null`): the address a reference computes, the binding or 0 for an absent
    nullable name, `none` for a missing lookup of any other; the address and call theorems take
    it, so an absent weak name's address is 0 and a name that is not nullable needs a binding.
  - The call's target is the call site's (`LinkModel.relocSym`'s `T`), not the label `sym`: a
    faithful layout is covered for a call in reach, through a veneer (a far call to the unit's own
    definition included) or through a PLT entry (to an interposing definition included). Only
    zero-addend calls (the emitters'); a GOT load whose binding overlaps its own slot is not
    covered (the slot and the data are `⋆`-disjoint).
  - The linked call's contract: `LinkModel.Call26At` (the `bl`'s displacement is the site's `CALL26`
    value for `relocSym`'s target and fits the field, `Call26At.target`, `Call26At.target_aligned`),
    and the AArch64 layout `A64Layout` (every instruction 4 bytes, `A64Sized`, and 4-aligned; Kraken
    gap A5), which gives the return address `P + 4` or `P + 16` (`callBytes`, `linkedCall_end`,
    `addrOf_instr_succ`); `addrOf_instrs` gives the end of `k` instructions from any index as `start
    + 4 k`, the linked fall-through of the address and load runs under a matching layout. The call
    sits anywhere in its link unit, `before ++ (linkedCall … ++ rest)` (`Eventually.lift_mid`), so a
    PLT entry or a veneer may be modelled before it; `call_direct_correct` takes `hplace` and the
    label `sym` (`hlabel`).
  - Not covered (documented exclusions): calls with an addend; the first call through a lazily
    bound PLT entry; the body behind a canonical PLT entry (the theorem reaches the entry, the
    callable address); traversing a PAC-enabled PLT entry (`-z pac-plt`, `autia1716`, not in
    Kraken);
    names bound to an `STT_GNU_IFUNC` definition (a whole-link requirement);
    a load from an absent weak name.
  - New `AArch64Asm.StepLemmas`: `page_add_lo12` (moved from `Feasibility/ConstPool.lean`, with
    the register lemmas `getXReg_setXReg_self`, `getXReg_setXReg_ne`, `SP_setXReg`), its GOT form
    `page_add_lo12'`, and the load lemmas.
  - Kraken gap L2 (`docs/KRAKEN.md`): `kstep` cannot branch to a label whose name is a variable
    (the kernel rejects its proof of the label's index); `gotCall_runs` steps the `cbz` by hand.
    No theorem needs a raised `maxHeartbeats`; the file builds in about 15 s.
  - x86-64 is unchanged.
- **The AArch64 link model and the range theorem** (milestone 16, step 16.6; branch
  `m16-linkmodel`; `docs/ASM-aarch64.md`, "The range theorem").
  - New `AArch64Asm.Link.Model`: `Link.LinkModel` (the core's `LinkCore` over `Link.Def`),
    `LinkModel.resolver`, `symValue`, `gotValue`, `GotFilled`.
  - New `AArch64Asm.Link.Range`: `CodeModel.kindOk` (moved from `Relocs`), `RelocKind.exact`,
    `RelocKind.InRange` (the per-relocation bounds), `LinkModel.SmallModel`,
    `LinkModel.relocSym`, `page_delta`, `fieldBits`, `RelocKind.fields` and `RelocKind.Writes` (the
    bits each kind writes), the byte and bit lemmas (`readLe_le`, `setBits_field`,
    `setBits_above`, `setBits_lt`), the `apply` lemmas (`packField_ok`, `apply_field_ok`,
    `apply_page_ok`, `apply_branch_ok`, `apply_adr_ok`) and `Fixup.value_ok`, which concludes
    that the patched word's fields hold the value's low bits (`RelocKind.Writes`).
  - In `AArch64Asm.Link.Relocs`: `Encode.encode_got_addend` (the encoder's GOT fixups have
    addend 0), `Program.kindOk_of_relocErrors`, `Program.relocs_ok`, `Program.instr_relocs_ok`.
  - In `AArch64Asm.Interface`: `LinkModel.PlacedFor` (one fixup's placement), `LinkModel.Placed`
    (a whole image's, which gives it: `Placed.placedFor`, `CheckedProgram.placedFor_of_placed`),
    `Interface.lo12Align_of_checkLink` and `CheckedProgram.relocs_ok`, which discharges the
    scaled `:lo12:` alignment for the program's labels and common symbols.
  - Hypotheses, each stated in the docstrings: **the lookup succeeds** (a premise; nothing derives
    it from the model); **where the run-time reading applies** (`Fixup.Loaded`: an allocated
    section, since a non-allocated section's relocations are resolved at link-time addresses, which
    a PIE's load bias moves; an 8-aligned place for an `ABS64` the loader might relocate,
    conservatively every one under `pie`/`pic` and, under `nonPic`, one to a preemptible name
    (`Symbol.preemptible`) that is nullable (a shared library can supply an undefined weak object)
    or has no copy or canonical PLT entry forced (`Fixup.nonPicDynamic`; a forced name `ld`
    resolves statically, to the copy or entry that `Faithful.copy`/`cplt` bind it to, and a hidden
    undefined weak name to 0 or its definition in the link); the same criterion as the checker's
    `ABS64` alignment check (`Interface.dynWord`, #102); `ld` does not check it); the GOT slots 8-aligned; per
    relocation (`RelocKind.InRange`), the page displacement in `[-2^32, 2^32)`, that is from
    `-2^32` to `2^32 - 4096` (**for `ADR_GOT_PAGE` unchecked by `ld`**, which never
    range-checks it; a 4 GiB window at a page boundary holding both the place and the target,
    addend included, is a sufficient condition, `inRange_page_of_window`),
    `-2^31 ≤ S + A - P < 2^31` for `PREL32`, `-2^31 ≤ S + A < 2^32` for `ABS32`, nothing for the
    kinds with no overflow check (`ABS64`, `PREL64`, the `:lo12:` kinds, whose value is the exact
    one modulo `2^64`), and each branch site's destination (keyed by the place) within reach, which
    depends on nothing else (no bound on bindings or addends); the alignment of a scaled `:lo12:`
    access to a name not defined in the program; the placement of the fixup's own label or common
    symbol, modulo the access size.
  - **The image assumption, not formalised**: the theorems are arithmetic relative to the model,
    not a guarantee about the linked image's values. That the model's values (`M.bind`, `M.got`,
    `M.defAddr`, for the definition that wins the link) and `pc` are the linked image's run-time
    addresses, with static and run-time PC-relative displacements agreeing (a necessary condition
    under `pie`/`pic`: no such target `SHN_ABS` or in a non-allocated section), is a separate
    assumption, since the image is not in Lean; so are `pc` for a fixup in `.tdata` being the
    mapped TLS template's address, and the binding of an untyped import under
    `--assume-canonical-plt` (the canonical PLT entry for a function provider, a remote dynamic
    `ABS64` for an untyped one), and #102's whole-link requirements, on which a model of the link
    relies (forcing references survive the link, no two branches to one symbol across the
    link's inputs with different addends where either may need a veneer, input-section alignment
    kept: no lowering `SUBALIGN`). It is tested empirically, not proved:
    `tests/aarch64/veneer.sh` and the AArch64 link oracle (16.9, landed in `7e33c43`, #103:
    `tests/aarch64/link-oracle.sh` runs the code-model samples of `tests/A64LinkSample.lean`,
    linked, and compares each result with C's, and inspects selected ELF fields). That is
    evidence for selected behaviours the assumption relies on, not a direct test of it: the
    oracle builds no `LinkModel` and does not compare the model's per-site addresses and
    displacements with the image.
  - **Decidable link facts at the fixup** (`LinkModel.Faithful`, with `Link.ImageFacts`): the
    opt-ins' contracts (a name the program forces a copy or canonical PLT entry for, forcing
    `ABS64` words included, is `inUnit`; `kindOk` is derived from them); a nonzero addend only to
    a name whose winning definition is not in a mergeable section. Each is
    about the fixup being proved only; `tests/A64LinkTests.lean` evaluates the same predicate.
  - Branches through veneers (black box, `ld` 2.42 and 2.45.1, `tests/aarch64/veneer.sh`, the new
    arm-job step "AArch64: branch veneers"): an out-of-reach `bl f+4` branches to the veneer's
    entry and the veneer goes to `f+4`, so the field is the destination minus the place, with no
    addend on top (`LinkModel.relocSym`); through a PLT entry `bl ext+4` goes to `ext@plt+4`, so
    there the target includes the addend. **Hazard**: with `bl f` and `bl f+4` both out of reach,
    `ld` makes two veneers but sends both calls through one, silently; the checker refuses such a
    pair within a program (`Interface.sharedVeneers`, #102), and across objects it is a whole-link
    requirement.
  - `S` is the run-time binding: for a word `ld` leaves to a dynamic relocation (an `ABS64` to a
    preemptible name in a PIE or shared object) the theorem is about the loaded value, not the
    bytes in the file. For an `ABS64` to an undefined weak name nothing binds, `S` is 0
    (`LinkModel.absValue`, AAELF64's unresolved weak reference), distinct from a missing lookup.
  - `LinkModel.Placed` and `PlacedFor` are consistency conditions on the addresses the model has,
    not lookup or binding guarantees.
  - `RelocKind.Fits` is the range only; `apply` also needs the scale's alignment, which the
    theorem takes separately.
  - Tests: `#guard`s in `tests/A64LinkTests.lean` at the boundaries of every field's range and of
    `InRange`, the veneer's arithmetic, and every premise and the conclusion of
    `CheckedProgram.relocs_ok` evaluated on a checked program (a label and a common symbol, a
    call and a GOT load; the kernel cannot reduce the checker, so a computation, not a proof),
    `RelocKind.Writes` on patched words, and a proof `example` that applies
    `CheckedProgram.relocs_ok` to the checked program's scaled load of `buf`, from `check`'s
    success and two guard-evaluated facts about its result.
  - The range theorem is **arithmetic relative to the model**: the caller supplies the place and
    the branch targets. The AArch64 link oracle (16.9, landed in `7e33c43`:
    `tests/aarch64/link-oracle.sh`) gives evidence for selected behaviours the image assumption
    relies on (linked samples agreeing with C, selected ELF fields), not a direct test of the
    model against the image, and no proof. The lowering theorems are stated against the same
    model (16.7).
  - The checker refuses an `ABS64` word the loader may relocate at a place that is not 8-aligned
    (`Interface.dynWord`, #102), by the criterion of `Fixup.mayRelocate`; the range theorem still
    takes the alignment as a premise (`Fixup.Loaded`).
  - x86-64 is unchanged.
- **Kraken pin to `integration` `f88280b3f`** (milestone 16, step 16.1; branch `m16-kraken-pin`;
  `docs/KRAKEN.md`): from `e250fa0bb`, Kraken's `a64-linked` (fast-forwarded). AArch64 code can
  now be run against a `SymbolResolver`: `Kraken.AArch64.Executable.withResolver`,
  `LinkedFragmentSpec`, `step_at_withResolver` and `Eventually.append_left_withResolver`/
  `append_right_withResolver`, and `kprologue`/`kstep` step the linked form. The milestone-16
  lowering proofs (step 16.7) need it. `kstep` does not rewrite AArch64 `symbol!` from a
  hypothesis (`docs/KRAKEN.md`, gap L1), so such proofs finish with a `zetaDelta` `simp`. x64's
  Kraken code is unchanged, and nothing in this repository changed.
- **The data oracle's generic core** (milestone 16, step 16.8a; branch `m16-dataoracle-core`):
  `tests/DataOracleCore.lean` (library `DataOracleCore`) holds what the data oracle shares
  with every architecture: SplitMix64, the names and strings, the section, symbol, data-item
  and common generators, `Draft.finalize`, the layout model, the `readelf`/`objdump` parsers
  and the comparison of sections, symbols and relocations. The comparison is over an
  `OracleArch`: a function body's instructions and the return with their expected bytes, the
  data words and their relocation types, the code padding (as runs of code and data bytes),
  the symbols `as` adds that are ignored, the expected mapping symbols (none on x86-64; for
  AArch64's `$x`/`$d` in 16.8b) and the note check. `tests/DataOracle.lean` is the x86-64
  instance (`x86Oracle`), its fixtures and its driver. Nothing changes on x86-64: for seeds
  20261212, 1 and 987654 (quick) and 20261212 (large), with `as` 2.46 and 2.41, the kept
  programs, objects and verdicts are byte-identical to `d2a75e1`'s.
- **The AArch64 data oracle** (milestone 16, step 16.8b; branch `m16-a64-dataoracle`):
  `tests/A64DataOracle.lean` (`lake exe a64-data-oracle`, `tests/aarch64/data-oracle.sh
  [quick|large] [SEED]`; arm-job step "AArch64: data oracle", quick; nightly, large, with
  Ubuntu's cross binutils) is the AArch64 instance of the core. Programs are checked by
  `AArch64Asm.check` under non-PIC, non-PIC with both opt-ins, PIE and PIC in turn, printed from
  the checked program and assembled; a random program's data words the checker refuses are
  replaced by constants of the same width first (counted). It compares sections (alignment,
  contents: the encoder's bytes with relocated fields zero, padding as zeros then `nop`s),
  symbols, the `$x`/`$d` mapping runs, `R_AARCH64_*` relocations (GOT ones against the symbol;
  both the draft's expectations and the checked program's `itemFixups`; a mergeable section's
  label kept as the entry and the addend for a nonzero addend or a PC-relative word), the bytes `as` resolves (each
  instruction with only such fixups, its symbolic fragment resolved at `Layout.finalLayout`)
  and folded `PREL` words (each site and kind the model expects folded must be one of the library's),
  the library's item offsets against the model's places (relaxed pairs included),
  the library's label places and local commons' offsets against the model's (and the object's), the object's section inventory (one section per name; the defaults the model leaves out
  unique, of their type and flags), relocations' sections by
  `sh_info` (the unique nonempty header; none outside the model's and metadata; `RELA` only; each
  linked to the one symbol table; declared counts against the rows parsed), the library's folded sites and bytes from
  the same `itemFixups` entries as its relocations, `$x` at
  instruction offsets, one entry per declared name, and sizes (`Layout.finalLayout`'s, for every section the model
  expects, local commons included), the object read once, relocation targets by symbol index,
  and the notes (exactly one `.note.GNU-stack`, no property note); fixtures cover every in-scope relocation
  kind with symbols and addends under each code model and with the opt-ins, and 13 refusal
  fixtures check the checker's reasons and what `as` does with the unchecked program (a rejection: exit 1 with a diagnostic on the source). A random
  word every target must accept by construction (under non-PIC an absolute word in a
  non-allocated section, and a zero-addend `ABS64` word to an undefined weak name, included) is never replaced; its refusal fails.
  `OracleArch` gained the five hooks Codex found on 16.8a, each tested by the oracle
  (`hookTests`: with the hook as on x86-64, a fixture fails or the checker refuses the draws):
  `absWordWidths` (4 and 8 on AArch64), `instrLog2Align` now also raising the alignment of a
  section with an instruction, `mappingKind` (mapping symbols compared as the runs they mark,
  replacing `mappingSymbols`), `ignoredSymbol` by section, and `mappingType` (`TLS` in
  thread-local sections). The model types an undefined function `FUNC` under `PrintOptions.typedImports`, which the
  AArch64 driver sets on its own (non-PIC with `--assume-canonical-plt`), printing with the
  draft's options. Marks of both kinds at one offset fail, the section's end included. `readObj`/`compareObj` split out of `checkObj`. x86-64 is unchanged:
  for seed 20261212 (quick) the kept programs and objects are byte-identical.

- **The float library's rename** (issue #28, branch `kraken-pin-44`; `docs/KRAKEN.md`): Kraken
  was pinned to `integration` `e250fa0bb`, Kraken's `hwfloat-rename` (fast-forwarded), which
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
  with a pointer from `docs/ASM-x86_64.md`, "Floating point". This repository encodes, decodes, checks
  and serialises `addps`/`subps`, but no fixture, oracle or proof depends on their values
  (the encoding oracle checks bytes only), and none used the removed definitions: nothing else
  changed, and the golden corpus is byte-identical to `main`'s.

- **Milestone 15: AArch64 integer instructions, encoding and interface** (PLAN.md, milestone
  15): done. The library checks a Lean program of Kraken's AArch64 integer instructions
  (`AArch64Asm.check`, `AArch64Asm.emit`), and the CLI, with `--target=aarch64`, one in the
  JSON format, and writes GNU `as` source that assembles with `as --fatal-warnings`. The
  end-to-end fixtures (`tests/aarch64/e2e/`) also link with C, non-PIC and PIE, and run with
  the results C expects; a checked program can still fail to link where only the final layout
  fixes a distance (`docs/ASM-aarch64.md`, "Code models on AArch64"). The pieces: the
  `Arch` instance and the printer's form rules (15.2), the encoder (15.3) and decoder with its
  normal form (15.4), the encoding oracle against GNU `as`, `ld` and `objdump` (15.5), layout,
  branch relaxation and the program checker with its conservative reference rule (15.6), the
  JSON codec with its round-trip theorem and schema branch (15.7), the CLI backend (15.8) and
  the end-to-end tests (15.9). Proved: the relaxation's reachability
  (`Layout.relaxFlags_fixpoint`, `CheckedProgram.condBranches_reach`), the instruction
  checker's characterisation (`checkInstr_ok_iff` and its siblings), the bitmask round trip
  and the JSON round trip. Tested here, and proved in milestone 19: the encoder's inverse. Neither
  proved nor tested directly: that relaxation keeps a program's meaning; the tests check that
  `as` places the relaxed programs' sections, labels and branch destinations where our layout
  does (`tests/aarch64/layout.sh`), and that the relaxed fixture `relax.json` returns C's
  results for the inputs `tests/aarch64/e2e/e2e.c` tries. Not done: the plan's stretch goal
  (random straight-line programs under Kraken and QEMU). The guide is `docs/ASM-aarch64.md`;
  the AArch64 checker's diagnostics are plain messages since the documentation pass (15.10),
  with no second line from the encoder where a form issue at the item gives the same reason.
  The steps:
  - **15.1: core preparation** (branch `m15-core`). Three additions to `VerifiedAsm`, with
    x86-64 unchanged in meaning: against `main` (`110bf0d`), with the same golden stage, the
    statement dump is identical apart from the additions, the audit reports 0 problems, and
    the golden corpus (every `.s` and `.o`, and the CLI's stderr) is byte-identical.
    - `FormIssue.arch (what : String)` and `ErrorKind.arch (what : String)`, so that an
      architecture reports its own instruction-form issues and checker rules without
      x86-named constructors; `ErrorKind.describe` prints them, like every error, as their
      constructor and string (the AArch64 checker's messages give the string alone since
      15.10).
    - `VerifiedAsm.Encode` (new module): `Fixup K`, `Fragment K` and the class `RelocInfo K`
      (`elfName`, `elfType`, `pcrel`, `bytes`, `value` with a default, `apply`, which patches
      a field checking range, scaling and alignment), with `packField`, `Fragment.check`,
      `Fragment.resolve` and `Fragment.relocs` (the ELF relocations for `writeObject`; both
      check that every fixup lies inside its fragment). Decision D2 (a): the
      AArch64 instance will use them; x86-64 keeps `X86Asm.Encode.Fragment`. `bytes` (the
      field's width) and `value` (for `ADR_PREL_PG_HI21`'s `Page(S + A) - Page(P)`, which
      `S + A - P` alone does not determine) are beyond the plan's list.
      `tests/ToyArch.lean` is the first client: its instructions are encoded as fragments
      over AArch64 kinds of its own (`CALL26`, `ADR_PREL_PG_HI21`, `ADD_ABS_LO12_NC`,
      `LDST64_ABS_LO12_NC`, `ABS64`), its object's code and relocations come from them (the
      object is unchanged), and `resolve` is tested on each kind at its range's ends, out of
      range and misaligned.
    - `Driver.Refusal.unsupported what` (exit 2, `not yet supported: what`), for a backend's
      option or form it does not support yet; `tests/JsonTests.lean`'s toy backend refuses
      `--emit=obj` so (exit 2, no output written).
    - Docs: `docs/ASM.md` (the core's module table, `FormIssue`/`ErrorKind.arch`,
      "Machine-code fragments", exit code 2).
  - **15.2: the `Arch` instance** (branch `m15-arch`). `AArch64Asm.Program.AArch64`:
    `aarch64 : Arch` with Kraken's `Kraken.AArch64.Instr` and `ConstExpr`, and
    `AArch64Asm.Program`/`Item`/`Section` over it; x86-64 unchanged (same golden stage as
    `main`, `2e2b936`, checked again after merging `3f0f7f3`: the golden corpus is byte-identical and the statement dumps of
    `VerifiedAsm`, `X86Asm` and `Main` are identical; `AArch64Asm`'s gains only the five lemmas
    Lean generates for the new enumeration `AArch64.Ctx`, and `JsonFmt.lawfulCodec` and
    `JsonFmt.fromJson_toJson`).
    - Printing: Kraken's instruction printer; data words `.byte`/`.2byte`/`.4byte`/`.8byte`
      with a shape printer of their own (the value, `sym±k`, `sym±k-.`, `a-b`; `abs` and
      `pcRel` in 4 or 8 bytes, no modifiers); code alignment `.p2align min(k, 2)` (zeros up to
      a word, only after data in code, mapped `$d`), then for `k ≥ 3` `.p2alignl k, 0xd503201f` (whole
      `nop` words), so that labels land where the core's layout puts them; `//` comments, CFI
      with data alignment 8 and initial CFA offset 0, no CET note, no `@PLT` or modifier
      references. `Codec aarch64` and `LawfulCodec aarch64` are 15.7's `codecOf aarch64 rfl
      rfl` and `lawfulCodecOf aarch64 rfl rfl` (`AArch64Asm.JsonFmt.codec`, `lawfulCodec`,
      with the round trip `fromJson_toJson`).
    - `instrIssues`, as planned (`docs/ASM-aarch64.md`, "The `Arch` instance"): branch and
      `adr` targets `l`, `l ± k` or a relative integer (else `unanchoredBranch`); `adrp`
      targets `l`, `l ± k` or `:pg_hi21:` of one; `:lo12:` only in `add #imm` and single
      unsigned-offset loads and stores; every other constant an integer; no relocation
      modifier, `:hi12:`, `.`, literal load or `.tlsdesccall`; no register offset in a pair
      and no pre- or post-indexed `prfm` (the addressing modes `as` lacks); each refusal names its reason
      (`FormIssue.arch`). GNU `as` 2.45.1 and 2.46, as black boxes, read Kraken's
      parenthesised operands (`b (l + 4)`, `adrp x0, :pg_hi21:(d - 4)`, `ldr x1, [x0,
      :lo12:(d + 8)]`) as written; encodability is the encoder's `checkInstr` (15.3), which
      refuses `ldr x0, [x1, #4294967304]`, `add x0, x1, x2, ror #0`, `ldr x0, [x0, #8]!` and
      `ldp x0, x0, [x1]` (all pass `instrIssues`; guarded), and accepts every printed form.
    - Mapping-symbol names: `AArch64.nameErrors` refuses (`ErrorKind.arch`) labels and symbols
      named like AAELF64 mapping symbols (`$` and one ASCII letter, alone or before `.`: `$x`,
      `$d`, `$x.<any>`, `$d.<any>`), which would change the object's code/data map (a `$d`
      label makes `objdump` show the next instruction as `.word`). The core has no
      architecture hook for names, so it is separate from `Program.check`; step 15.6's
      checker includes it.
    - Tests: `tests/A64ProgramTests.lean` (`#guard`s on the text of every accepted form, one or
      more per Kraken constructor, the refused forms and their issues, references, data words,
      code alignment, a whole program, and the structural checker over `aarch64`); `lake exe
      a64-printed` and `tests/aarch64/printed.sh`, the arm job's step "AArch64: printed
      programs assemble" (`as --fatal-warnings`; the `.text` size and each label's offset must
      be the core's layout's: no pool or padding added or left out); locally also run with binutils 2.46 (`LXA_A64_EXTRA_AS`).
    - Checked since step 15.6 (`docs/ASM-aarch64.md`, "Code alignment"): instructions at
      word offsets (`as` pads an instruction after data of a size that is not a multiple of 4,
      moving later labels), and CFI directives at word offsets (`as` rounds CFI advances down
      to a multiple of 4).
    - The layering check now keeps each instance to its own architecture's Kraken modules:
      `AArch64Asm` imports none of `Kraken`, `Kraken.X64…` and the x86-64 runner, `X86Asm`
      none of `Kraken.AArch64…`, `KrakenAArch64…`, the AArch64 runner and `AArch64Float…`
      (with self-tests).
  - **15.3: the instruction encoder** (branch `m15-encode`). `AArch64Asm.Encode.encode :
    Kraken.AArch64.Instr → Except EncodeError (Fragment RelocKind)`, from the Arm ARM's A64
    encoding index: one 32-bit word with at most one fixup, over the core's
    `VerifiedAsm.Encode.Fragment`. x86-64 is untouched: against `main` (`2e2b936`), with the
    same golden stage, the golden corpus is byte-identical and the statement dump differs only
    by the additions.
    - `Encode/Basic.lean`: register numbers, `Value.ofConstExpr` (a constant, folded with
      Kraken's 64-bit arithmetic, or `sym + k`), `RelocKind` (`CALL26`, `JUMP26`, `CONDBR19`,
      `TSTBR14`, `ADR_PREL_LO21`, `ADR_PREL_PG_HI21`, `ADD_ABS_LO12_NC`,
      `LDST8`/`16`/`32`/`64_ABS_LO12_NC`, `ABS64`, `ABS32`, `PREL32`, `PREL64`) with its
      `RelocInfo` (AAELF64's fields, ranges, scaling; `PREL32` signed, PLAN.md's link-model
      bound; values in 64-bit arithmetic, as at the linker), and `EncodeError` with
      `isUnsupported`.
    - `Encode/BitMask.lean`: logical immediates. `decodeBitMask` is the Arm ARM's
      `DecodeBitMasks`; `encodeBitMask` computes the fields and keeps them only if they decode
      back, so `decodeBitMask_encodeBitMask` (decision D8) holds by construction; the tests
      check every `N:immr:imms` at both widths (5334 and 1302 values, each found with its
      unique encoding).
    - `Encode/DataProc.lean`, `LoadStore.lean`, `Branch.lean`: one function per encoding
      class, checking every range Kraken's types leave open (shift amounts, `Nat` fields,
      `RegOrZrW` widths, displacements), and refusing writeback to a transferred register and
      pair loads into one register (CONSTRAINED UNPREDICTABLE). `Encode/Encode.lean` is the
      dispatch over `Operation` (it elaborates in under a second).
    - Coverage: every constructor of Kraken's `Operation` except the literal loads (decision
      D6) and `BLR_tlsdesc` (milestone 20), which are `unsupported`. Refused as
      `unencodable` too, because GNU `as` silently assembles another instruction: unsigned
      offsets that are not scaled (`ldur`/`stur`, decision D3), negative or too large
      arithmetic immediates (`sub`, `lsl #12`), negative move-wide immediates. Integer `adrp`
      targets (page displacements) encode, as the decoder's normal form, though GNU `as`
      refuses them (the printer's rules refuse them, 15.2).
    - `AArch64Asm.Feature` (`pauth`, for `retaa`/`retab`) and `AArch64Asm.Check`
      (`checkInstr`, `InstrCheckError` `unsupported`/`unencodable`/`featureDisabled`, with the
      x86-64 checker's four characterisation theorems).
    - `tests/A64EncodeTests.lean` (built by `lake build`, rerun by `lake test`): 284 known
      words, every one what GNU `as` 2.45.1 and 2.46 both give for Kraken's printed form; 16
      constructor-only forms (symbol addends, literal `adrp`); 120 refusals with their class;
      `Fragment.resolve` at each kind's range ends; the bitmask sweep; `checkInstr`.
    - Docs: `docs/ASM-aarch64.md`, "The encoder".
  - **15.4: the decoder and its normal form** (branch `m15-decode`). x86-64 is untouched:
    against `main` (`7df0e7d`), with the same golden stage, the golden corpus is
    byte-identical and the statement dump differs only by the additions.
    - `AArch64Asm.Decode.decode : UInt32 → Option Kraken.AArch64.Instr` (and `decodeBytes`,
      `decodeNat`): exactly the words the encoder produces after `Fragment.resolve`, every
      constant a literal (branch and `adr` targets as displacements, `adrp` as the page
      displacement `<<< 12`, `:lo12:` fields as numbers); every other word is `none`,
      including the encodings the encoder never chooses or refuses (a logical immediate's
      `immr` above its element size, a byte register offset with `S = 0`, `smulh` with
      `Ra ≠ 31`, writeback to a transferred register, a pair load into one register, `prfum`).
      One file per group of encoding classes (`Decode/DataImm`, `DataReg`, `LoadStore`,
      `Branch`, dispatched in `Decode/Decode`), one function per class, so that milestone 19's
      inverse proof (now done, `AArch64Asm.Decode.Inverse`) can follow x86-64's `Decode/Inverse/*`. Each file elaborates in under half
      a second.
    - `AArch64Asm.Decode.normalise S pc i : Instr` (`Decode/Normalise`; `G`, the GOT slots,
      since milestone 16, step 16.3, and a symbol map per kind, `S`, since milestone 20, step
      20.7): resolves `i`'s fixup as `Fragment.resolveWith S pc` does (`RelocKind.value`), and makes canonical what the encoding loses:
      constant expressions folded, `nop` at 64 bits, `tbz`/`tbnz` of an X register below bit 32
      as the W form, logical immediates as their `w`-bit value. The statement,
      proved in milestone 19 (`encode_resolveWith_decode`): `encode i = .ok f → f.resolveWith S pc = .ok bs →
      decodeBytes bs = some (normalise S pc i)`.
    - `tests/A64DecodeTests.lean` (built by `lake build`, rerun with larger sweeps by `lake
      test`): every known word of `A64EncodeTests` decodes to its normal form; decode ∘ encode
      = normalise on 34533 generated instances of every class (15894 encode, under four
      layouts); every accepted word, over random words in every class's space and uniformly
      random ones, encodes back to itself and is normal; the logical-immediate fields decode
      once per value (5334 and 1302); 95 words outside the set (each refused form among
      them) are `none`.
    - Docs: `docs/ASM-aarch64.md`, "The decoder".
  - **15.5: the encoding oracle** (branch `m15-oracle`). `tests/A64EncodingOracle.lean`
    (`lake exe a64-encoding-oracle`) and `tests/aarch64/encoding-oracle.sh [quick|large]
    [SEED]`, CI step `AArch64: encoding oracle` (arm job, quick; the nightly run, large, with
    Ubuntu's AArch64 cross binutils on x86-64). x86-64 is untouched (golden corpus and
    statement dump identical to `main`).
    - The generator is independent of the encoder: every encoding class of 15.3 at every
      operand boundary, on both sides, systematic and random (every bitmask pattern in three
      spellings, every 32-bit `(immr, imms)`, every `tbz` bit, condition, prefetch operation and
      branch register, literal displacements at each field's ends). Quick mode is about 12.8k
      samples (about 11.7k accepted), large about 49k (about 47k accepted).
    - Accepted samples: GNU `as`'s word and relocations equal the encoder's fragment; fully
      resolved, both give the same word; the instances with external fixups, linked by GNU
      `ld`, give our resolved words (an independent check of every instruction relocation
      field, which a deliberately broken `LDST16_ABS_LO12_NC` field fails), and so do 47 far
      samples naming `ld --defsym` symbols at the ends of each field's reach (which a
      `CALL26` value truncated to 18 bits fails); where the fields can hold a fixup is
      computed independently (`expectResolves`), and both sides must agree with it; `.text`
      holds exactly the accepted words, each at its offset; `objdump` of `as`'s object equals
      `objdump` of our words (`.inst`), with no other instruction. Refused samples: `as` rejects them, or
      they match a documented refusal (`expectedRefusal`, checked against the sample's
      operands, not the checker's error) with the expected mnemonic in `objdump`; any other is
      a gap. `retaa`/`retab` without `.arch_extension pauth`: `as`
      rejects them.
    - Results, quick and large (seeds 1 to 13 and the default): no disagreement between the
      encoder and GNU `as` 2.45.1 (Arm GNU Toolchain 15.2) or 2.46 (Ubuntu 26.04's); 2.42
      (the hosted arm runner's) only in CI. Refusals GNU `as` accepts, beyond 15.3's list,
      now documented: an extended register of the wrong width (`as` silently encodes the
      other width), `:lo12:` with `lsl #12`, 32-bit logical immediates below `-2^31` (`as`
      takes the low 32 bits). `movz`/`movk`/`movn` of a negative immediate, listed as an `as`
      rewrite in 15.3, is rejected by both versions.
    - 15.2's `instrIssues` accepts every accepted sample (`prfm` with a `:lo12:` offset since
      15.6, whose review of #78 made `instrIssues` take it).
    - `LXA_A64_EXTRA_BIN` runs further binutils versions in the same step; a directory
      missing any of the six tools, or a tool found elsewhere on `PATH`, fails the step.
    - Codex round 1: the fixes above (branch boundaries at the fields' true widths, `tbnz`
      included; operand-checked refusals; independent resolution ranges; far `ld` targets;
      the full `.text` layout; the `LXA_A64_EXTRA_BIN` checks; distinct pair registers;
      unsigned decimal spellings of 64-bit masks from `2^63`). Each was checked by a
      deliberate mutation (a truncated `CALL26`, a checker refusing `add #1`, a stray `nop`,
      a failing `LDST8` field), which the oracle fails.
    - Codex round 2: placements at each field's ends, in and out of reach, and misaligned,
      for every PC-relative kind (all must be exercised); every `readelf` relocation row
      parsed and counted; `2^32 + 1` (a bitmask in its low bits) at 32 bits; pair writeback
      to the first transfer register; `LC_ALL=C`; the script's own path for the reruns; both
      gated samples required; `:lo12:`
      with `lsl #12` documented (and checked) as keeping the shift. Mutations caught: a
      `CALL26` field without its overflow check, a stray symbol-less relocation, a pair
      writeback check of the second register only.
    - Codex round 3: the documented refusals (from the operands alone) must be refused by the
      checker; modifier, TLS-descriptor and literal-load refusals must show their relocation
      in `objdump`; a far `adrp` exactly 4 GiB back (`-Ttext` above 4 GiB); literal branch
      displacements one word inside each limit; `objcopy`, `nm` and `readelf` exit statuses
      checked; relative `LXA_A64_EXTRA_BIN` directories resolved before the `cd`. Mutations
      caught: an encoder taking 32-bit logical immediates down to `-2^32`, a printer dropping
      `:got:`, a `readelf` exiting 3 after full output.
    - Codex round 4: `as` must accept the modifier, literal-load and TLS-descriptor samples;
      documented refusals' relocations compared with symbol and addend; the negative `as`
      runs' exit statuses checked, and only `Error:`/`Warning:` at sample lines counted; data
      directives (`.word`) rejected in the disassembly check; far samples checked at their
      addresses and at both ends of every PC-relative kind; the signed endpoint `-2^31`
      (and `-2^63`) in quick mode. Mutations caught: `:gto:`, `:got:wrong`, far `b` targets
      moved near, `.word` for `.inst`, an encoder refusing `-2^31`, an `as` exiting 139.
    - The decoder (15.4): every resolved word, ours and `as`'s with its relocations (each
      external-symbol placement), and every word `ld` links, decodes (`decodeBytes`) to
      `normalise` of the sample: about 47k words in quick mode, 190k in large, no failure.
  - **15.6: layout, branch relaxation, `check` and `print`** (branch `m15-layout`;
    `docs/ASM-aarch64.md`, "Branch relaxation" and "The checks, in order"). x86-64 untouched:
    against `main` (`232d0ff`), with the same golden stage, the golden corpus is
    byte-identical and the statement dump differs only by the additions (70 `AArch64Asm`
    theorems); merged with `9702360` after, it changes no file of `VerifiedAsm`, `X86Asm` or
    `Main`.
    - `AArch64Asm/Layout.lean`: offsets per section name (entries of one name concatenate),
      alignment padding from the section offset, instructions 4 bytes; branch relaxation of
      `b.cond`/`cbz`/`cbnz` (±1 MiB) and `tbz`/`tbnz` (±32 KiB) to local labels of their own
      section name as `b.!cc #8; b L` (decision D5), `b.al`/`b.nv` as `b L` (D4). The fixpoint
      starts with nothing relaxed and relaxes, each round, every unrelaxed branch that does not
      reach; termination is structural (fuel: one round per branch plus one). Proved:
      `step_keeps` (a relaxed branch stays relaxed), `fixFlags_fixpoint`/`relaxFlags_fixpoint`
      (the fuel suffices, and at the fixpoint every unrelaxed branch reaches at the final layout),
      `reaches_of_unrelaxed`, and, for the rewrite's meaning, `invert_interp` (the inverted
      condition is the negation, but for `al`/`nv`, which always hold). The full Kraken-semantics
      lemma for each rewrite (the branch over a branch steps to the same state) is not done.
    - `AArch64Asm/Interface.lean`: `Target` (code model, features), `Error`, `checkErrors`
      (structural; `checkInstr`; `nameErrors`; instructions and CFI at word offsets, the 15.2
      review findings; branch targets: `b.cond`/`cbz`/`tbz`/`adr` only to local labels of the
      same section name, `adr` ±1 MiB, local `b`/`bl` ±128 MiB, resolved distances multiples of
      4; the conservative reference rule: `adrp`/`:lo12:`/data words to labels defined here,
      not preemptible under `--pic`, 8-byte absolute words under PIE/PIC, `b`/`bl` not to data;
      127 MiB per executable section), `CheckedProgram` (the relaxed program, with the proof
      that `checkErrors` finds nothing and that it needs no further relaxation; `check` checks
      the relaxed program again), `check`, `print` (`.arch_extension pauth` first under
      `pauth`), `emit`; `CheckedProgram.condBranches_reach`, `wellFormed`, `instr_ok`,
      `check_ok`.
    - Review of #78: where relaxation inserts code, literal branch and `adr` displacements and
      label-plus-addend addresses into that section name are refused (`Error.relaxation`), so no
      named address moves; a branch to a label of this program goes to a multiple of 4 in a
      section holding an instruction, relocated or not (`Error.misalignedTarget`); the `b` of a
      relaxed branch is range-checked and reported at the conditional; `Candidate.reaches`
      requires a resolved, word-aligned distance; local common symbols are counted at the end
      of `.bss` (black-box `as`); the `as` oracle compares with `Layout.finalLayout` of the
      program as given. `prfm …, [x, :lo12:sym]` is accepted (`LDST64_ABS_LO12_NC`, the encoder's
      and `as`'s word), assembled in `tests/aarch64/printed.sh`.
    - Review of #78, round 2: a `b`/`bl` with a nonzero addend to a target that may go through
      the PLT (undefined, or preemptible under the code model) is refused, as x86-64's
      `pltAddend`; a scaled `:lo12:` access (`LDST16`/`32`/`64`) must be at a multiple of its
      size at the final layout, in a section guaranteed that alignment; under PIE/PIC an
      absolute data word must be in a writable section; a symbol of a literal size in a section
      where relaxation inserts code gets the size of the same extent after relaxation, or is
      refused if its end is inside an item; a branch from allocated code may not go to a
      non-allocated section; every section is under `2^64` bytes (`Error.sectionOverflow`); a
      relaxed conditional's `b` meets the `b`/`bl` rules, reported at the conditional.
      `tests/aarch64/layout.sh` also checks, with `objdump`, the destination of every branch
      and `adr` `as` resolves (a relaxed pair's two from the program as given; a rewrite to
      `#4` is caught), and every literal symbol size; it and `tests/aarch64/printed.sh` take
      the directories of `LXA_A64_EXTRA_BIN`. Merged with `960a5d5` (the encoding oracle):
      its `printerOnly` allowance for `prfm` with `:lo12:` is gone.
    - Review of #78, round 3 (the conservative reference rule, which milestone 16 replaces):
      what GNU `as` folds (differences of labels, and words relative to themselves within a
      section name) names no weak symbol, no symbol preemptible under the code model, and no
      label of a mergeable section; no `adrp`, `:lo12:` or data word from an allocated section
      to a non-allocated one; `adrp` and 4-byte data word addends in `[-2^31, 2^31)`. Each was
      reproduced with black-box `as`/`ld` (folding without a relocation, `"foobar"`/`"bar"`
      folded to 7, `.4byte .Lx+2^32` rejected, `adrp x0, .Lx+2^32` not linked).
      `tests/aarch64/layout.sh` states the number of branch destinations of each fixture
      (emptying every `NAME.branches` fails 33 fixtures).
    - Alignment in code is accepted at every `k` with either fill (the padding is exact either
      way, black-box `as` 2.45.1 and 2.46); `as` gives every section holding an instruction an
      alignment of at least 4 (black box), so no rule is needed for it.
    - Tests: `tests/A64LayoutTests.lean` (every branch class at the edges of its range and one
      word past, `adr`, `b`/`bl` and the section limit; relaxation rounds, a chain of four,
      padding that shrinks and grows; same-named sections; `b.al`/`b.nv`; the three 15.2 review
      cases; mapping-symbol names; the reference rule under each code model); `lake exe
      a64-layout` and `tests/aarch64/layout.sh`, the arm job's new step "AArch64: layout and
      relaxation agree with as": the relaxed programs assemble with `as --fatal-warnings`, every
      section and label where our layout puts them, and `as` rejects each branch class one word
      past its range, unrelaxed (checked with 2.45.1 and 2.46).
  - **15.7: the JSON codec** (branch `m15-json`; `docs/ASM-aarch64.md`, "JSON on AArch64"). The
    codec of Kraken's whole AArch64 AST at the library level; the CLI reads it since 15.8.
    - `AArch64Asm/Json/AArch64.lean`: `A64.encInstr`/`decInstr`, `encConst`/`decConst`. An
      instruction is `{"op": <Operation constructor>, "size": 32 | 64, …}` (`size` only for the
      constructors that take the width), with Kraken's parameter names as fields; registers by name
      (`sp`/`wsp` and `xzr`/`wzr` where the position allows them, the width checked against `size`);
      shifted and extended registers, immediates, addresses (immediate offset with pre/post index,
      or register offset), literals, and the constants of x86-64's format plus `pg_hi21`, `lo12`,
      `hi12` and the modifiers `got`, `gottprel`, `tlsdesc`, `tprel`.
    - `AArch64Asm/Json/RoundTripAArch64.lean`: `A64.decInstr_encInstr` and `A64.decConst_enc`,
      over every constructor (axioms `propext`, `Classical.choice`, `Quot.sound`). The file builds
      in about 17 s; the instruction theorem is one `cases op <;> simp`, with no split by
      encoding class needed.
    - `AArch64Asm/Json/Program.lean`: until 15.2's `aarch64 : Arch`, the codec is a function of an
      architecture with Kraken's AArch64 types, `JsonFmt.codecOf A hI hC`, lawful by
      `JsonFmt.lawfulCodecOf`, with the program round trip `JsonFmt.decodeJson_encodeJson`; 15.2's
      instances are `codecOf aarch64 rfl rfl` and `lawfulCodecOf aarch64 rfl rfl`.
    - The schema has a branch per target (D7 (a)): `"target": "aarch64"` selects `a64Section`
      (`a64Item`, `a64Instr`, `a64Const`); x86-64's verdicts are unchanged on every fixture and
      generated program. `invalid/target_aarch64.json` (an empty AArch64 program) now passes the
      schema, and its two cases in `tests/json/cases.json` say so (since 15.8 the CLI exits 3 on it
      with `--target=x86_64`).
    - Tests: `tests/A64JsonTests.lean` (`lake test`): every constructor (checked against the
      inductive type at build time) and operand form, the text round trip, and the fixtures
      `tests/json/aarch64/{valid,invalid}` with their exact decoder messages
      (`tests/json/aarch64/cases.json`). `tests/json/run.py` (also `--no-native`) validates those
      fixtures and `json-gen`'s `a64-all-instrs` against the schema. Since 15.8 it also runs the
      CLI on each fixture, for the exit code and diagnostics of its case; `a64-all-instrs`, the
      generated program of every constructor, is only validated against the schema (it has no
      CLI case).
  - **15.8: the CLI backend** (branch `m15-cli`; `docs/ASM-aarch64.md`, "The AArch64 backend of the CLI").
    `AArch64Asm/Driver.lean`: `AArch64Asm.backend` (`name := "aarch64"`, the feature `pauth`,
    no options of its own: `--bti` and `--pac-ret` are milestone 21's, D11) decodes the program,
    runs `AArch64Asm.check` for the code model and features and writes `AArch64Asm.print`'s
    source (`--decls-at-use` too). `Main.lean` is `Driver.main [X86Asm.backend,
    AArch64Asm.backend] []`: no target is reserved any more.
    - User-visible changes: `--target=aarch64` succeeds (exit 0) instead of exit 2; a program
      whose `"target"` is `"aarch64"` with `--target=x86_64`, and an x86-64 program with
      `--target=aarch64`, are exit 3 (another backend's target) instead of exit 2; the usage
      text lists `--target=aarch64` with its features and what it does not support yet; an
      unknown target's message lists `x86_64, aarch64`.
    - Not yet supported for `aarch64` (exit 2, `not yet supported: OPTION for --target=aarch64`,
      checked before decoding): `--emit=obj` (milestone 22), `--peephole` (22),
      `--stack-protector` (21), `--assume-copy-relocs` (16), `--assume-canonical-plt` (16); and
      `inline-asm --target=aarch64`.
      The core now refuses `inline-asm` for any target without the subcommand with exit 2 (it
      was exit 1, "has no inline-asm subcommand"; only the toy backend of the tests saw that).
      `Driver.Backend.notYetSupported` lists them for the usage text.
    - Tests: `tests/cli-smoke.sh` (the new exit codes); `tests/json/cases.json` gains 27
      AArch64 cases (each option above, `--emit=obj` even when overridden by a later
      `--emit=asm`, the features, the code models with a program they change (`valid/abs32.json`,
      a 4-byte absolute word: accepted non-PIC, exit 4 under `--pie` and `--pic`),
      `--decls-at-use` moving `puts`'s declaration after the `bl`, decoder and checker
      refusals); `scripts/golden.sh` hashes the AArch64 sources without assembling them; `tests/json/run.py` runs the CLI on every fixture of
      `tests/json/aarch64/` (new: `valid/pauth.json`, `retaa`, exit 4 without the feature) for
      its case's exit code and stderr, and checks repeat runs give the same source;
      `tests/JsonTests.lean` runs the driver over the tool's own table. New script
      `tests/aarch64/cli.sh`, the arm job's step "AArch64: CLI output assembles": every
      AArch64 source the CLI writes for those cases assembles with `as --fatal-warnings`
      (2.45.1 and 2.46 locally), `hello.json`'s object has exactly the relocation types
      `ADR_PREL_PG_HI21`, `ADD_ABS_LO12_NC` and `CALL26`, and it links (`-no-pie` and `-pie`)
      and runs, printing `hello`.
  - **15.9: end to end** (branch `m15-e2e`; `docs/ASM-aarch64.md`, "Testing on AArch64"). New
    script `tests/aarch64/e2e.sh`, the arm job's step "AArch64: end to end": the programs of
    `tests/aarch64/e2e/` (`sum.json`: a framed function with a callee-saved pair, a post-index
    `ldr` loop with `subs`/`b.ne`, a `bl` to C and a global counter through `adrp` and
    `ldr`/`str :lo12:`; `bits.json`: logical immediates, bitfields, `csel`/`csinc`,
    `madd`/`smulh`/`udiv`, `clz`/`rev`; `relax.json`: `tbz` across 40 KiB, `b.ne` and `cbz`
    across 1.1 MiB of `.zero`) are written by the CLI non-PIC and with `--pie`, assembled with
    `as --fatal-warnings`, linked with the C driver `e2e.c` (`gcc -fno-PIE -no-pie` and
    `-fPIE -pie`, the ELF type checked) and run, every result checked against C's (fixed and
    1000 pseudo-random operand pairs for `bits`; both outcomes of every relaxed branch). The
    relocation types of each object are exactly the expected ones, and `relax.json`'s printed
    source has exactly the three far branches relaxed, each needed at the object's distances
    (`objdump -d`); each run is under `timeout`. `tests/json/run.py` validates the three
    programs against the schema. Passes locally with the Arm GNU toolchain (GCC 15.2,
    binutils 2.45.1, QEMU 11.1.4) and with Ubuntu 26.04's (GCC 15.2 with Ubuntu's PIE default,
    binutils 2.46, QEMU 10.2.1), each also assembling with the other's `as`. The stretch goal
    of the plan (random straight-line programs, Kraken's semantics against QEMU) is not done.

- **Milestone 14: the AArch64 feasibility theorems and the Kraken groundwork** (PLAN.md,
  milestone 14): done. The theorems landed in #35 (branch `m14-feasibility`); the Kraken
  groundwork is on the fork (`docs/KRAKEN.md`), merged into `integration`, which this
  repository pins at `f88280b3f`:
  - Kraken groundwork, branch `a64-groundwork` (merged at `99589b13f`): `brk`/`udf`
    (`45b187238`), `TPIDR_EL0` and `mrs` (`be54949d1`), the BTI and PAC hints (`01d1b3a2e`),
    the authenticated returns `retaa`/`retab` (`f7b6a5ab6`), stack arguments in the AAPCS64
    contract (`604047588`), and QEMU tests of the register-offset and general-base writeback
    addressing modes (`a6190360d`; the modes were already in Kraken's AST, parser, printer and
    semantics); branch `a64-relocmods` (merged at `46dc5a28c`): the GOT and TLS relocation
    operators (`efc0a13e7`). All on the fork; both are offered and on hold, and `aarch64-namespace` is
    opened upstream (AeneasVerif/kraken#367).
  - The theorems: a new library `AArch64Asm` (a default target, built and audited like
    `X86Asm`, by `scripts/audit-all.sh` in both CI jobs), against `Kraken.AArch64` at the
    fork's `integration` (`00992c82d` when #35 landed, `f88280b3f` now);
    `AArch64Asm/Feasibility/`:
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
    - `Seq.lean`: the AArch64 copy of `X86Asm/Feasibility/Seq.lean` (both removed in 17.1a:
      the frame proofs use the core's `Machine.run_left`).
    The statements mirror `X86Asm/Feasibility/`. Nothing needed was missing from Kraken; the
    stepping workarounds and layout gaps are AArch64 feasibility gaps A1–A5 in `docs/KRAKEN.md`. The FP form of
    the pool load (`ldr dN`) waits on milestone 18's SIMD/FP registers.

- **`fmin`/`fmax` and the unsigned conversions** (branch `fp-blocks`; issue #32, parts 1 and 2;
  `docs/ASM-x86_64.md`, "`fmin` and `fmax`" and "Unsigned integer conversions"): milestone 6's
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
    docs/ASM-x86_64.md, *Stepping scalar SSE*.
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

- **Milestone 3 complete: scalar SSE in the encoder** (branch `m3c-sse-port`;
  `docs/ENCODING.md`, `docs/ASM-x86_64.md` "Floating point"; Kraken pin and branches:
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
  kim-em/lean-verified-asm#32 part 3; `docs/ASM-x86_64.md`, "Fused multiply-add (FMA3)" and "`fma`";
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

- **Milestone 9: the verified peephole pass** (branch `m9-peephole`; `docs/ASM-x86_64.md`, "The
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
    instantiate one rule (`docs/ASM-x86_64.md`, with a table of every edge kind): a `ret` ignores the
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
    memory relation for return addresses: `docs/ASM-x86_64.md`, "The observation relation"); code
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
- **Milestone 12: direct ELF object output** (branch `m12-elf`; `docs/ASM-x86_64.md`, "Direct ELF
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
      observed as numbers, the peephole pass's precondition; docs/ASM-x86_64.md, "Known
      differences").
  - **Not covered:** the encoding oracle's single-instruction cases are compared with `as` by
    that oracle, not through objects. `as` stays the default path (`--emit=asm`).

- **Milestone 11: dynamic stack, CET and the stack protector** (branch `m11-hardening`;
  `docs/FRAMES.md`, `docs/ASM-x86_64.md` "Hardening", "The dynamic area", "The stack protector";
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
    rule is listed in `docs/ASM-x86_64.md` "Hardening". The protector check needs the saved canary
    and the full load-and-compare. Indirect jumps are allowed only as a tail call at entry
    depth or as a validated table dispatch. Local non-entry calls and call/pop turn SHSTK
    off. A fall-through into an entry needs the entry state. The checker covers every store
    and treats a store at unknown depth as a possible hit. Unknown bytes or words in code
    turn SHSTK off. `dynAlloc` with a zero distance touches nothing. `Frame.alloca` needs
    `FrameConfig.alloca`, which refuses mark and release. The protected composition
    `function_correct_dyn_sp` is proved. Fixture failures now fail `HardeningTests`.
  - **Review fixes, round 2 (after c1aebe9):** the SHSTK checker is smaller and more
    conservative, and `docs/ASM-x86_64.md` "Hardening" lists every form that turns SHSTK off.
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
      trust assumption (`docs/ASM-x86_64.md`, "Hardening"; Notes for consumers).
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

- **Milestone 7: interface** (branch `m7-interface`; `docs/ASM.md`, "JSON" and "The CLI";
  `docs/ASM-x86_64.md`, "The phase-safe API"):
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
- Code models and link model (milestone 4 part 2, branch `m4-link`), documented in
  `docs/ASM-x86_64.md`:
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
    layout), the core's `VerifiedAsm.Fragment` and `VerifiedAsm.Verified` at `X86Asm.machine`.
    The core has the `seq`/`seqFrame` composition and `FragmentSpec.seq`/`seq_exit`, which
    the x86-64 proofs use at `X86Asm.machine`.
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
    `VerifiedAsm.Guarded` at `X86Asm.machine`): the procedure inside a whole program (with the procedures it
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
clobbers and a Kraken `FragmentSpec`-style contract; each is specified in `docs/ASM-x86_64.md`,
"Building blocks". Kraken gaps found: `docs/KRAKEN.md`, "Kraken gaps found by milestone 6: summary" (a summary and three sections).

- **Block copy and set** (`import X86Asm.Block.Spec`; see `docs/ASM-x86_64.md`,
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
- **Jump tables, the constant pool and linked fragments** (`docs/ASM-x86_64.md`, "Linked
  fragments", "Jump.table", "Const.loadFloat and the constant pool"):
  - **Proved.**
    - `X86Asm.Linked` (the core's `VerifiedAsm.Linked` at `X86Asm.machine`, since 17.1b):
      `Linked G`, building blocks that refer to labels outside themselves
      (externs, out-of-line `DataBlock`s, label addresses from a `Resolves` hypothesis, memory
      images as explicit `DataImage` conjuncts), with a contract at every position of every
      unit (`Sub prog W i`), whose assertions see the layout the unit induces on the fragment,
      linked against every symbol resolver; contracts require every encoded displacement to
      fit at the fragment's actual addresses (`RipFits`, `AbsFits`); composition with
      `Verified` fragments both ways at the induced layouts (`Verified.toLinked`,
      `Linked.seqWith`/`seq`, `thenVerified`, `thenLinked`; a `Verified` fragment must be
      `ResolverFree machine`, `rfl` per directive, and `step1_withResolver_of_free` lifts its runs to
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
  `X86Asm.Select.Spec`; see `docs/ASM-x86_64.md`, "Builtins" and "Select"):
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
  - A syntactic criterion for `ResolverFree` on x86-64 (no `.sym` modifier implies resolver
    independence) is not proved: it needs a case analysis of all of Kraken's x86-64 instruction
    semantics; `ResolverFree` is proved per directive by `rfl` instead. (AArch64 has one,
    `AArch64Asm.resolverFree_of_resolverFreeB`, since 17.1b.)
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

Specified in `docs/ASM-x86_64.md`, "Atomics" and "Tls.address"; Kraken gaps in `docs/KRAKEN.md`,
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
  generators and counters), `tests/atomics/mp.sh` (native message passing, 27 pairs, with
  swapped-order negative controls and a mutant of the gate; step 20.21), `tests/atomics/compare.sh` (against `gcc -O2 -S`, including the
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
## Gaps: what is x86-64-only

What `X86Asm` has, beyond the shared core (`VerifiedAsm`), and the AArch64 milestone (PLAN.md,
*Milestones*) that covers it: "done" where AArch64 has it too, and otherwise x86-64 only today.
`docs/ASM-aarch64.md` is the AArch64 document.

| In `X86Asm` | Where | AArch64 |
|---|---|---|
| The `Arch` instance: instruction printing, operand-form checks (`FormIssue`), data-word shapes | `X86Asm.Program.X86` | done (15.2: `AArch64Asm.Program.AArch64`) |
| The instruction checker and features (`Feature`, `--features=`) | `X86Asm.Check`, `X86Asm.Feature` | done (15.3, 15.8: `AArch64Asm.Check`, `AArch64Asm.Feature`, `--features=pauth`) |
| The encoder and decoder, `Encode.Fragment`, `Fixup` and `RelocKind` (AArch64 uses the generic `VerifiedAsm.Encode.Fragment K`, 15.1; x86-64 keeps its own, since about 6000 lines of `Decode/Inverse` proofs unfold its `Fragment.resolve`) | `X86Asm.Encode`, `X86Asm.Decode` | done (15.3, 15.4: `AArch64Asm.Encode`, `AArch64Asm.Decode`, `normalise`) |
| The encoder's inverse theorem (`Decode.encode_resolve_decode`) | `X86Asm.Decode.Inverse` | done (19.17–19.22: `AArch64Asm.Decode.Inverse`, `encode_resolveWith_decode` and `checkInstr_resolveWith_decode`, for every form `encode` accepts; `tests/A64DecodeTests.lean` and the encoding oracle stay as regressions) |
| The encoding oracle | `tests/encoding-oracle.sh` | done (15.5: `tests/aarch64/encoding-oracle.sh`) |
| The instruction and operand JSON codec, and its schema definitions | `X86Asm.Json.X86`, `schema/program.schema.json` | done (15.7: `AArch64Asm.Json`, the schema's `aarch64` branch; the whole AST, relocation operators included) |
| Branch relaxation, the program checker and the phase-safe API (`Target`, `check`, `CheckedProgram`, `print`) | `X86Asm.Interface` | done (15.6: `AArch64Asm.Layout`, `AArch64Asm.Interface`; the code-model rules and link check 16.4; the hardening options, `print` and `emit` in `AArch64Asm.Marking`, `Target.frame` and `Target.fnOptions` 21.12) |
| A CLI backend | `X86Asm.Driver` | done (15.8: `AArch64Asm.Driver`, assembly source only; `--emit=obj` and `--peephole` are 22, `inline-asm` unassigned; `--assume-copy-relocs` and `--assume-canonical-plt` since 16.4; `--stack-protector`, and AArch64's own `--bti` and `--pac-ret`, since 21.12) |
| End-to-end tests linked with C and run | the harnesses | done for integer code (15.9: `tests/aarch64/e2e.sh`, non-PIC and PIE) and for the code models (16.9: the link oracle); the frames and the calls and varargs harnesses done (17.8, 17.9); the builtins and select (19.3), blocks (19.6), jump-table (19.8) and PIC and interposition (19.9) harnesses done; the other per-feature harnesses come with milestones 18, 20 and 21 |
| Generic fragments: `Verified`, `seq`, `FragmentSpec.seq`, `Clobbers` over a `Machine` (step 13.6) | `X86Asm.Verified` | done (17.1a: `VerifiedAsm.Fragment`, `VerifiedAsm.Verified`, `AArch64Asm.Clobbers`) |
| Relocation kinds; the code models' access sequences, emitters and checker rules; copy relocations; the x86-only `ErrorKind` constructors (`eipReference`, `gottpoffForm`, `relocKind`) and `FormIssue` constructors (other architectures use `ErrorKind.arch` and `FormIssue.arch`, 15.1) | `X86Asm.Program.CodeModel`, `X86Asm.Link.Relocs`, `VerifiedAsm.Program.Check` | done for the supported non-TLS kinds (the 17 of the encoder's table): the GOT kinds 16.3; the checker rules, copy relocations, canonical PLT entries and the link check 16.4 (`AArch64Asm.Program.CodeModel`, `AArch64Asm.Link.Relocs`, the errors as `Error.reference`, `relocKind`, `unencoded`); the emitters 16.5 (`CodeModel.access`, `callAccess`, `Emit`, `CodeModel.dataAddr`, `dataLoad`, `call`, `funcAddr`; TLS: 20); the relocations `as` generates for metadata (`.eh_frame` from the CFI directives) are not modelled or checked (not assigned) |
| The link model's x86-64 half (`LinkModel`'s `modValue` over `SymModifier`, its `gottpoff`/`tlsgd`/`tlsld` slots), the lowering and range theorems; the shared half is the core's `VerifiedAsm.Link.LinkCore` (16.2) | `X86Asm.Link` | done for the supported non-TLS kinds (the 17 of the encoder's table): the core's `LinkCore` 16.2; the link model and the range theorem 16.6 (`AArch64Asm.Link.Model`, `AArch64Asm.Link.Range`); the lowering theorems 16.7 (`AArch64Asm.Link.Lowering`); TLS: 20 |
| ELF hygiene; the data, link, PIC and interposition oracles | `tests/` | ELF hygiene (the property note since 21.1 and 21.12), the data oracle and the link oracle done (16.8b: `tests/aarch64/data-oracle.sh`; 16.9: `tests/aarch64/link-oracle.sh`, with basic interposition); the PIC and interposition harness done (19.9: `tests/aarch64/pic-harness.sh`; thread-local data since 20.12); the TLS harness (20.12: `tests/aarch64/tls/run.sh`); the BTI link oracle (21.16: `tests/aarch64/bti-link.sh`, `tests/A64BtiLinkGen.lean`, CI step "AArch64: BTI link oracle": `ld`'s `bti c` stub for a far `bl` to a padless target, run with BTI enforced on the local QEMU gate only, and the BTI PLT shapes, `-z force-bti -z bti-report=error` and the PAC bit's AND, per `ld` version) |
| Linked and guarded fragments, the resolver lemmas (`RipFits`, `AbsFits`) | `X86Asm.Linked`, `Guarded`, `Step` | done for the generic parts and the instances (17.1b: `VerifiedAsm.Guarded`, `VerifiedAsm.Linked`, `AArch64Asm.Guarded`, `AArch64Asm.Linked`, with `resolverFreeB`); AArch64's encodability conditions (`AdrpFits`, `Prel32Fits`, `relTable`) and stepping lemmas done (19.1: `AArch64Asm.Linked`, `AArch64Asm.Step`, `AArch64Asm.Aligned`, `AArch64Asm.Result`) |
| Frames: `FrameConfig`, the layout, the CFI emitter, the frame contracts and harness | `X86Asm.Frame` | done for static integer frames: the shared description (17.2: the core's `FrameDesc Saved`, which both `FrameConfig`s extend); the description, geometry and check (17.3: `AArch64Asm.Frame.Config`, `Frame.Layout`, with the layout theorems); the frame code, CFI and `Frame.function` (17.4: `AArch64Asm.Frame.Code`); the contracts, stated, and the block-invariants test (17.5: `AArch64Asm.Frame.Spec`), and their proofs (19.10–19.16: `AArch64Asm.Frame.Proof.*`, `AArch64Asm.Link.Aligned`), every shape, realignment included, which x86-64's proofs of static and dynamic frames do not cover; the frames harness (17.8: `tests/aarch64/frames/`); the layout of protected and dynamic frames (21.2: the canary, no `onePush`, the outgoing area's room); stack probes of static and realigned frames, the probe loop and the frame pointer forced at 64 KiB (21.3); the stack protector of static frames, its code and `function_correct_sp` (21.7: `AArch64Asm.Frame.Proof.Protector`); the dynamic-area blocks `Frame.dynAlloc`, `Frame.alloca`, `Frame.mark` and `Frame.release`, probed, with their contracts (21.4: `AArch64Asm.Frame.Dynamic`, `AArch64Asm.Frame.Proof.Dynamic`); dynamic frames' bodies: the dynamic-area parts, `FrameInvD` across each, the call rules at the call site's `sp`, and the exits from `x29` (21.5a: `AArch64Asm.Frame.Function`, `Frame.DynSpec`, `Frame.Proof.DynFrame`, `Frame.Proof.DynCall`); the function's contracts of a dynamic frame, total and trace-level, with the allocation, `alloca` and release parts' designated traps as a terminal outcome (21.5b: `AArch64Asm.Frame.DynFunction`, `Frame.Proof.DynFunction`), with bodies composed part by part, `BodyInvD` inside the dynamic-area parts, `sp` within the reservation at every state, and a call in the body, with a recursive function whose block is live across its call proved at every depth (21.5b: `Frame.Proof.DynStates`, `Frame.Proof.DynSteps`, `Frame.Proof.DynBody`, `Frame.Proof.DynBodyCall`, `Frame.Proof.DynScopeExample`, `tests/A64DynRecursionTests.lean`); the probe coverage of the prologue and of dynamic allocations, with the caller's guard at the own calls of every dynamic and every static body `Frame.function` emits (it checks the guard's code shape), under the premises of `fn_callerGuard` and `fn_callerGuard_static` (`docs/ASM-aarch64.md`, "Probe coverage"), the unprotected body contracts among them (21.6: `VerifiedAsm.Touches`, `Frame.Proof.Touch`, `Frame.Proof.DynTouches`, `Frame.Proof.Spacing`, `Frame.Proof.EnterTouches`, `Frame.Proof.GuardStep`, `Frame.Proof.GuardCode`, `Frame.Proof.DynGuard`), which x86-64 has no theorem for (a recorded follow-up); return-address signing, its code (`paciasp`, `autiasp; ret` or `retaa`) and the function contracts generalised to the link-register value `lr`, for `pauth = none` and `some pa` (the `retaa` form only with FEAT_PAuth, by `PacReady`) and every PAC algorithm (21.8a: `AArch64Asm.Frame.Pac`, `Frame.Proof.Pac`), the signed entry boundary, so signed nested activations, with a signed recursive function (the adjacent form) proved at every depth, FEAT_PAuth present and absent, under the premises of `pr_correct` (21.8b: `Frame.Proof.Boundary`, `tests/A64PacRecursionTests.lean`, `tests/A64DynPacRecursionTests.lean`, `Frame.Proof.PacIntegrity`); the BTI entry pad (`Frame.functionWith` with `bti`, of which `Frame.function` is the default options), the frame contracts, total and trace-level, lifted to the padded code, `check` refusing declared branch targets and cases with the frame code's reserved prefixes, and the BTI check, its table-slot exemption positional, decided and proved to pass for programs of BTI-padded generated functions under the premises of `Frame.btiIssues_functionWith`, with the bounds-checked dispatch's landing on a `bti j` right after the selected case under the premises of `Jump.dispatch_lands_compatible` (21.9: `AArch64Asm.Bti`, `Program.Bti`, `Frame.Bti`, `Frame.Proof.Bti`, `Frame.Proof.BtiFunction`, `Frame.Reserved`, `Jump.Bti`; the BTI bit itself: 21.12); the dynamic-stack harness (21.13: `tests/aarch64/dynstack/`, CI step "AArch64: dynamic-stack harness": VLA loops, `alloca`, unwinding through unsigned dynamic frames and the guard gap, per code model, each claim with a negative control; unwinding through signed frames is the hardening harness's, 21.14); the stack protector of dynamic frames, the canary at `x29 − 8`, and `function_correct_dyn_sp` (21.7: `Frame.Proof.ProtectorDyn`). The saves of `d8`–`d15`: 18 |
| The calling convention: classifier, varargs, the calls harness | `X86Asm.Call` | done for integer, pointer and non-HFA composite arguments and results: `Signature` and the AAPCS64 type layout (17.2: `VerifiedAsm.Call.Types`, `LayoutRules.aapcs64`, checked against GCC's probe tables); the classifier (17.6: `AArch64Asm.Call.Classify`, `Properties`, every passing row of the probe tables checked); `va_start` (17.7: `AArch64Asm.Call.Varargs`, the `va` rows checked; its contract stated in 17.5 and proved in 19.13, where x86-64 has no execution theorem for `va_start`); the calls and varargs harness with the acceptance test (17.9: `tests/aarch64/calls-harness.sh`). HFAs, floating-point arguments and results and the FP/SIMD save area: 18 |
| Scalar floating point: the SSE forms and their stepping lemmas, the FP builtins, `Const.loadFloat`, FP select | `X86Asm.Sse`, `Builtin`, `Const`, `Select` | 18 |
| Integer building blocks: `Block.copy`/`set`, `Jump.table`, the integer builtins, `Select` (`csel`) | `X86Asm.Block`, `Jump`, `Builtin`, `Select` | done, each with its proof: `Block.copy`/`set` (19.4, 19.5: `AArch64Asm.Block.Code` and `AArch64Asm.Block.Spec`, returning a plain `Fragment` where x86-64's return the `Verified` one, tied by `copy_eq_ok`/`set_eq_ok`); `Jump.table`/`tableChecked` (19.7: `AArch64Asm.Jump.Table`, a `br` dispatch in a frame body as `Frame.FnPart.dispatch`, `bti j` landing pads checked by `AArch64Asm.Program.LandingPads`); the builtins `bswap`, `clz`, `ctz`, `trap`, `Select.gpr`/`csel` and the AArch64-only `Const.movImm` (19.2: `AArch64Asm.Builtin`, `Select`, `Const.MovImm`) |
| Atomics and thread-local storage | `X86Asm.Atomic`, `X86Asm.Tls`, `X86Asm.Link.Tls` | 20 |
| The dynamic stack, the stack protector, the shadow-stack and landing-pad checks (BTI and PAC on AArch64); the property note | `X86Asm.Frame.Dynamic`, `Frame.Protector`, `Program.Hardening` | done (21; PLAN.md's milestone 21 lists the open follow-ups; the parity rows 21.17): the property note is generic (21.1: `VerifiedAsm.Program.Property`, `Arch.featureAndNote`, `AArch64.propertyNote_bytes`) and `.cfi_negate_ra_state` is in the core (21.1: `Arch.cfiRaStateReg`), and `AArch64Asm.print` writes the BTI and PAC bits the checks justify (21.12: `AArch64Asm.Marking`, `CheckedProgram.bti_bit_iff`, `pac_bit_iff`); the PAC check, conservative and proved sound against its rules (21.10a: `AArch64Asm.Program.Pac`; its completeness for generated code with `pacRet` that meets `Pac.Gen.PacProgram`, 21.10b: `Pac.Gen.pacIssues_functionWith`); the stack-protector check in `check` under `--stack-protector` (21.11, 21.12); the hardening harness (21.14: `tests/aarch64/hardening/`, `tests/A64HardeningGen.lean`, CI step "AArch64: hardening harness": the GNU-stack flags, the notes and their AND over links, BTI enforcement with padless controls (local QEMU gate only: the hosted runner hides BTI, and the job asserts `HWCAP2_BTI = 0`), bit-54 flips faulting at `autiasp` and `retaa` (the hosted job pins FPAC and FPACCOMBINE), the hint-only path on `cortex-a57`, stack smashing with glibc's handler and a replacement, in static frames and in a protected dynamic one (its canary at `x29 − 8` with a block live, every byte of each copy that does not overflow run with `sp` at the block, with controls without the failure call, with the canary moved, with the block freed before the copy and with `sp` moved for the copy's first byte only), and unwinding through signed dynamic frames); protected dynamic frames in the frames harness (21.15: `tests/A64FramesGen.lean`, the canary at `x29 − 8` checked at the protector trap and with the block live, the smash runs, with `sp` at the failure call below a live block, `check_cfi.py --forms` and the CFI, with the `nocheck`, `moveslot` and `relfail` controls) |
| The peephole pass (`Flags`, `RInstr`, the observation relation over x86-64's `step1`) | `X86Asm.Peephole` | 22 |
| The direct object's assembler (layout, relaxation, relocation targets, the `as` fill); mapping symbols; the line program checked against AArch64 `as` | `X86Asm.Elf.Object` | 22 |
| Inline assembly (the AT&T parser, templates, the clobber check) | `X86Asm.InlineAsm`, `X86Asm.Att` | not assigned in PLAN.md (needs Kraken's AArch64 parser; milestone 15's checker exists) |

Done for AArch64: the three feasibility theorems and the Kraken groundwork (milestone 14:
`AArch64Asm/Feasibility/`, `docs/KRAKEN.md`); the generic ELF writer, exercised on an AArch64
object (13.5); the arm CI job's architecture-neutral steps (13.1b), and its `AArch64: …` steps
with the cross-toolchain and QEMU local gate (13.9, `docs/AARCH64-TOOLCHAIN.md`); and
milestones 15, 16, 17 and 19, the rows marked done above.

## Waiting on

Nothing blocks this repository's current work. Open with the compiler core,
`lean-verified-c-compiler`, which has completed its milestones 1–3 (its `STATUS.md`) and pins
this library at `076f3f98` (the milestone-13 split):

- **This repository's milestone-2 integration gate** (one program through the compiler core and
  this library; kim-em/lean-verified-c-compiler#2, still open). The adapter is written on the
  compiler's side: its `STATUS.md` asks for a `cross-repo` issue there naming the module and
  commit of the program type and printer on this repository's `main`. That issue has not been
  opened yet.
- **A declarative specification of `Program.check`** (or sufficient conditions for
  `Program.check p = []`), which the compiler has asked for to prove that its emission never
  fails (issue #14, open).

## Notes

- Kraken is pinned to the `prep/a64-reviewed` branch (`5e3ca8735`: `prep/v4.38.0-rc2`
  `385120a3e` with the reviewed AArch64 groundwork and relocation operators of upstream #415
  and #416 (`491390fde`: the `GotEntry` operators, `SymbolResolver` and `PACFunction` as
  instance arguments of `step1`, no AArch64 `Executable.withResolver`, no `BLR_tlsdesc`) and
  `a64-mem-untagged` merged; `prep/v4.38.0-rc2` is `m20-integration` `ac6419f05` plus one commit, toolchain `v4.38.0-rc2` and lean-hardware-float at `780e83b78`, its toolchain-only rc2 bump; `m20-integration` is `ac6419f05`: `prep/hwfloat-value-types`
  `ced3a53db` with milestone 20's `a64-ordered`, `a64-fuzz-readback`, `a64-exclusive`, `a64-lse`
  and `a64-tls-addend` merged: `dmb`, the load-acquires and store-releases, the exclusive monitor
  `MachineData.excl` with the exclusives and `clrex`, FEAT_LSE's atomics and compare and swaps,
  alignment faults, the fuzzer's memory readback, and addends on the local-exec TLS operators;
  the encoder, decoder and checker take the new instructions since step 20.5;
  `prep/hwfloat-value-types` is
  `integration` `35c1bf141` plus the port to lean-hardware-float's value-type API; `integration` has `ConstExpr.sym` symbol modifiers, the
  AT&T printer encodability fixes, `leavew`, `bt`/`bts`/`btr`, `notrack`, the legacy SSE bitwise
  operations, the scalar SSE operations and packed `addps`/`subps` with lean-hardware-float
  semantics, the FMA3 scalar fused multiply-adds, the AArch64 model in namespace `Kraken.AArch64`
  with `brk`/`udf`, `mrs` of `TPIDR_EL0`, the BTI/PAC hints, `retaa`/`retab`, AAPCS64 stack
  arguments, the GOT and TLS relocation operators and linked AArch64 executables, the MXCSR/x87 control-word assumption stated
  on `SysV.Call`, and the float library as `hardwarefloat` from `kim-em/lean-hardware-float`
  at `cc7213acf`, the commit to be tagged `v4.38.0-rc1-patch1`) of `kim-em/kraken`; see `docs/KRAKEN.md`. Program-layer printer gaps still open
  there: quoting (1; worked around on x86-64 by `X86.printInstr`, issue #56), operand grouping (2), symbolic unanchored targets (3), modifier placement
  (5), `nopalign` (8); the checker rejects those forms.
- **Step 21.8a's obligations from the failed-return model** (`docs/ASM-aarch64.md`, "Features"),
  met. A failed `retaa`/`retab` under `.PAuth` (error code) or `.FPAC` (XORed address; `.FPAC`
  faults only on `aut*`) branches to a non-canonical target after `PAuth.branchAddr`
  (`Pac.failedTarget_not_canonical`), and a failed `autiasp` leaves a non-canonical `x30`
  (`Pac.failedAuth_not_canonical`), with `bottomPACBit` at most 52 in both ranges
  (`Pac.ValidRanges`), so neither equals a signable return address or a canonical stop `pc`
  (`Pac.failedTarget_ne`). Neither relies on `pac_fail` or `.FPACCombine`. The frame contracts
  require `PacReady` (valid ranges, `Pac.Signable ra`, FEAT_PAuth for `retaa`); their runs
  authenticate their own signature with the entry's PAuth state (`Pac.auth_lr`), so they never
  reach a failed authentication, and need no code-placement premise. That premise (the code at
  canonical addresses, `Pac.CodeCanonical`) stays a contract premise in 21.8b's
  `pacEpilogue_failed_outside`, where the failure is reachable: canonicity depends on the
  runtime `bottomPACBit`, which no layout check can know (`Pac.codeCanonical_of_lt` discharges
  it for a unit below `2 ^ bottomPACBit`). A claim of execution without a fault
  still needs a separate proof that the failure is unreachable: a stutter is `.done`, not a
  rejection.
  The signed contracts hold under platform assumption A8 (PSTATE.PACM clear, built into
  Kraken's model; named in `PacReady`'s docstring and in `docs/ASM-aarch64.md`), and the body
  premise's call clause asks, with `pacRet`, the PAuth state kept at each callee's return
  (`ReturnsFrom`'s `KeysKept`, assumption A3). With `stackProtector` the body premise has no
  call clause, so there the keys are checked at body entry and, with the canary intact, at the
  exit only, until the trace-level protected contract (a 21.6 deferral). Signed nested activations
  are admitted (21.8b, the signed entry boundary): `cieIdx` ignores the RA-state bit, `signedCode`
  reads it, and `NestedAt` at a signed CIE row asks `x30` the continuation signed with key A and the
  call site's `sp` (`Pac.lr`), whose authentication with the CFA, an unwinder's, gives the
  continuation under the premises of `NestedAt.auth_signed`;
  `FnStates.boundary` and `FnStates.staysOut` (`AArch64Asm.Frame.Proof.Boundary`, for every function
  `Frame.functionWith` emits, with any options, with a stack and no protector; for the BTI-padded
  code along the pad's step, `AArch64Asm.Frame.Proof.BoundaryBti`: `Frame.function` checks the rows, in one
  linear pass, `boundaryRows`, read back by `function_boundaryRows`; it refuses none of the
  functions the other checks accept in the tests, which is not proved) discharge a recursive call's
  `StaysOut` from the callee's trace contract, under their premises, and `FnStates.within` its
  `sp` bound and kept frame
  (they classify the rows and prove `NestedAt`'s register equality, not recovery); a signed
  recursive function (the adjacent form) is proved at every depth, FEAT_PAuth present and absent,
  under the premises of `pr_correct` (`tests/A64PacRecursionTests.lean`), and so is the dynamic
  self-call with a live block under those of `sd_correct` (`tests/A64DynPacRecursionTests.lean`):
  with either return form when FEAT_PAuth is present, and only the adjacent form when it is
  absent (`sd_correct_none`; `PacReady` excludes `retaa` without FEAT_PAuth). Under the premises of
  `pacEpilogue_integrity` (`AArch64Asm.Frame.Proof.PacIntegrity`; `docs/ASM-aarch64.md`, the
  module table's `PacIntegrity` row), in which only the saved return-address value is arbitrary,
  the signed epilogue in Kraken faults at the authenticating instruction (FEAT_FPAC for
  `autiasp`, FEAT_FPACCOMBINE for `retaa`) or branches to the form's target (`Pac.authTarget`:
  the authenticated value for `autiasp; ret`, `branchAddr` of it for `retaa`), and under those of
  `pacEpilogue_failed` that target is non-canonical; without FPAC/FPACCOMBINE hardware faults at
  that return branch instead, not at the authenticating instruction (A6), so the theorems give no
  fault location there. The hardware reading's assumptions (PSTATE.PACM clear, A8; no EL2 or EL3
  trap of the PAuth instructions; BTI-compatible entry to `autiasp`/`retaa`; FEAT_GCS off or its
  return check met; an `A64Layout` epilogue) are listed in those theorems' docstrings.
- **Step 21.10a's PAC check and its deferral** (`docs/ASM-aarch64.md`, "The PAC check").
  `Pac.pacIssues` (`AArch64Asm.Program.Pac`) traces the incoming return address over every
  code section entry and is proved sound, one way, against its declarative rules
  (`pacIssues_sound : pacIssues t p = [] → PacSpec t p`); it is conservative and may refuse valid
  code. `PacSpec` is not proved against runs. Its hardware reading (every exit the check models,
  returns and tail transfers, not unwinding or other nonlocal exits, authenticates,
  with the signing key at the entry `sp`, the signed value or what the function reloaded from
  its save cell, the cell it last stored a signed value in: provenance, not contents) is about
  the instruction sequence; that signing and authentication actually happen also needs
  FEAT_PAuth and the selected key's effective enable for the execution regime (`SCTLR_EL2`'s at
  EL0 under a VHE host). It needs no premise about stores the trace cannot place that
  leave the code unchanged: what authenticating a
  changed value does is A6's (a fault at `autiasp`/`autibsp` under FEAT_FPAC and at
  `retaa`/`retab` only under FEAT_FPACCOMBINE, at the branch otherwise,
  and a same-key, same-modifier replay authenticating). It rests on P0 (the code that runs is
  the checked items, at every fetch; the check refuses writable executable sections), P1 (control
  enters only at callable entries, call returns and recognized dispatch cases; callees keep `sp` and
  `x29`; a premise for every indirect target the trace does not resolve: `PacSpec.refs` only checks
  operand forms and collects the labels they name), P3
  (`check`'s table check, plus its remaining premises: P0, entry to a
  dispatch only at its start, the loaded table image read-only), P4 (no stack wrap), P5 (the linked
  destination of a recognized tail call is a present, callable function, whatever binding the
  link or the loader chose, including a replacement of a defined weak or preemptible symbol; a
  GOT tail call's pair is relocated to the symbol's slot, with no wrapped `ADR_GOT_PAGE`, and
  the slot is filled when loaded: `LinkModel.GotFilled`), A7, traps
  terminal, and A8 (PACM clear at each signing and authentication: finding F2, Kraken has no
  `hint` instruction and the decoder decodes `hint #39` as nothing, so the hint can only be data,
  which the check refuses in code; and no PACM injected on exception return). Key B is accepted
  with the key tracked (mixed keys refused), `ret xN` through a register a move put the
  authenticated value in, and `br` only to a checked table's cases or to an address formed just
  before it, to a code label or a name not declared undefined weak or common. The operand forms
  are restricted (no code label plus an addend or `.`-relative address outside a direct branch,
  no literal `adr`/`adrp` displacement, no `adrp` not completed by the next instruction in the
  same register), and the labels operands name are collected as entries; coverage of any other
  indirect target is P1.
  The signing and authentication phase is tracked apart from `x30`, so overwriting `x30` drops
  no obligation, and after an authentication only an allowlist runs (moves, the exit, a
  recognized tail call's target setup; no alignment padding). The signing claim excludes paths
  that first end at a trap or `bl __stack_chk_fail`.
  **Done in step 21.10b:** `Pac.Gen.pacIssues_functionWith`, that programs of code
  `Frame.functionWith` emits with `pacRet`, under any options (`bti` included), pass when they meet
  `Pac.Gen.PacProgram`; the check and its fixpoint are unchanged. `PacProgram` and the body
  predicate `Pac.Gen.PacBody`, which `Frame.function` does not enforce, are spelled out in
  `docs/ASM-aarch64.md`, "The PAC check". `Frame.function` already refuses data and branches
  out of the body. The label premises are stated on the check's context (`Ctx.of`); deriving them from the program's symbols, branch
  targets and other sections is not done. The proof types each section entry by segments: the
  head's by the frame's exact states (each prologue form, the probe loop, the canary store), the
  body's by its least typing from the prologue's end (dynamic areas, early returns and canary
  checks included), and gives the fixpoint's facts their premises (`Pac.entryIssues_nil`).
  `tests/A64PacCheckTests.lean` instantiates the theorem (a probe loop, the stack protector, an
  early return, a size label) and still runs the check on every shape.
  Step 21.12 sets the PAC bit from it (`AArch64Asm.Marking`).
- **Step 21.9's deferrals.** `Bti.BtiSpec`'s soundness over runs is not a theorem (Kraken checks
  no landing pad, gap L4); its hardware reading is qualified in full in PLAN.md (*ELF
  hygiene*, the BTI bit), by the assumptions BT1–BT4 (`docs/ASM-aarch64.md`, "BTI"; BT3,
  return-address integrity, stays a premise for signed functions: 21.8b's
  `pacEpilogue_failed_outside` excludes a failed authentication's return into canonical code,
  not a replayed signature) and the linked-code premises, and enforced runs are the hardening
  harness's (21.14, local QEMU gate). Separately, the checked dispatch's run
  (`Jump.checked_runs`) is not derived from `check`: `CheckedProgram.tables_ok` establishes the
  program's items (the dispatch's layout, the slots, the read-only section, no direct branch or
  `adr` of the program inside), not that the linked code is those items, that the symbols
  resolve to their layout addresses, or that the runtime table image is the assembled one. The
  plan's discharge of these linked-table premises from the checker's layout facts waits on a
  bridge from a checked program to its linked `Code`, which does not exist yet (`tables_ok`'s
  *not guaranteed* list).
- Milestone 2's three feasibility theorems are proved (`X86Asm/Feasibility/`); its integration
  gate is open (see "Waiting on").
- **The tour page** (`site/Tour.lean`, a Verso document in its own Lake package `site/`, so
  Verso is never a dependency of the libraries): what the library is for, x86-64 and AArch64
  programs built, checked and printed, refusals, `Block.copy` and its contract, and what is
  proved, tested and trusted, with live Lean blocks, `#guard`s and checked outputs. CI's `site`
  job builds it on every push and pull request; `.github/workflows/pages.yml` publishes it to
  <https://kim-em.github.io/lean-verified-asm/> from `main`, once Pages is enabled.
  On `v4.38.0-rc1` the site pins Verso's `bump/v4.38.0` branch (`9d8dce8ee`): Verso has no
  `v4.38.0-rc1` tag, and its `v4.37.0` tag does not build on rc1.

## Notes for consumers

- **x86-64's `Frame.function` checks the body (issue #115).** Breaking for bodies: `Frame.function`
  and `Frame.functionWith` now refuse, with the reason, a code part that would make the emitted
  CFI wrong, as AArch64's do (`docs/FRAMES.md`, "Code and CFI (`X86Asm.Frame.Code`)"): a write
  to `%rsp` outside a dynamic frame (`sub`/`add`, `push`/`pop`, `leave` and any other), a write
  to a callee-saved register the prologue does not push (`%rbp` with a frame pointer), a CFI
  directive, a `ret`, a call in a leaf, to a label of the body other than the entry or to the
  protector's failure label (`opts.fail name`, overrides included), a definition of that label,
  a named jump to anything but a `.L` label the body defines, an indirect jump outside a
  dispatch part, and a call or jump whose direct target is not exactly a label (`l+4`; explicit
  zero addends are folded away, `FnPart.Target`). A frame with nothing to tear down (no frame
  pointer, push, allocation or canary) may jump out (a tail call, which must reach an
  ABI-compatible entry) and jump indirectly in a code part, but a named jump to a `.L` label
  must be to the entry or to one the body defines. `Frame.dynAlloc`, `alloca`, `mark` and
  `release` stay code parts of a dynamic frame (whose CFA is `%rbp`-based).
  - Changed types: `FnPart` gains `dispatch f targets` (AArch64's constructor), for an indirect
    jump with its declared targets (whose jumps must reach only those targets, the caller's
    obligation: `FnPart.dispatch`, `docs/FRAMES.md`). `Jump.tablePart` and
    `Jump.tableCheckedPart` are conveniences that build one from a jump table (with no cases,
    `tableCheckedPart` is the code part `jmp dflt`); a caller may also build its own. A jump
    table in a `code` part is refused, except in a frame with nothing to tear down.
  - Changed code: `Frame.dynAlloc` and `alloca` name their internal labels from `localPrefix
    lbl = .L ++ lbl` (injective, `localPrefix_injective`), so any fresh prefix still passes and
    distinct prefixes keep distinct labels. Calls and jumps through a name's GOT slot are named
    by it (`FnPart.Target.ofOperand`).
  - New: `FnPart.okWith` (for `functionWith`'s options) and `ok` (the default options; now a
    shared row of `tests/parity.txt`), `FnPart.check`, `keeps`, `nothingToTearDown`,
    `Writes.ofInstr`, `Target` (with `jumpTarget?`, `callTarget?`), and the proved guarantees
    `FnPart.ok_of_functionWith`, `ok_of_function`, `ok_frag`, `ok_code`, `ok_instr` (each
    rule, direct calls included), `ok_dispatch` and `ok_cfi`.
  - No proved statement changes: the check does not discharge `function_correct`'s (or
    `function_correct_dyn`'s and `function_correct_dyn_sp`'s) body premises, which are about a
    body program, not `Frame.function`'s items, and are semantic (`FrameInv` kept) or cover
    every layout label the body names (plain call targets and data addresses included), while
    the check closes only named jumps and dispatch targets, and those only in a frame with
    teardown (with nothing to tear down a named jump may leave as a tail call).
  - One generated body was refused, wrongly: the frames generator's directed `movq %rbx, %rbx`
    (for the peephole pass) in a frame that does not save `%rbx`, which changes nothing, so a
    move or exchange of a register with itself at 8, 16 or 64 bits counts as no write
    (`Writes.selfMove`, `selfXchg`).
    The hardening generator's switch functions use `Jump.tableCheckedPart`; the frames
    generator's failure message now gives `Frame.function`'s reason.
  - Tests: `tests/Tests.lean` (each refused case and the accepted ones), `tests/ModuleUse.lean`.

- **Architecture parity for the hardening (milestone 21, step 21.17).** Additive: no proved
  statement changes.
  - `tests/parity.txt` gains 64 rows (584 in all), its section "Hardening (milestone 21)": the
    dynamic-area builders (`Frame.dynAlloc`, `alloca`, `mark`, `release`, `DynSize`), `FrameInvD`
    and the block contracts, `leave_dyn_spec` and `function_correct_dyn`; AArch64's
    `FunctionContractD`/`PD`, `functionP_correct_dyn`, the traps `dynAlloc_trap` and
    `release_trap`, and the probe coverage (`enter_gaps`, `dynAlloc_touches`, `dynAlloc_attempts`,
    `fn_callerGuard`, `fn_callerGuard_static`, `fnSP_failGuard`); the stack protector (`fnProgSP`,
    `canaryStore_spec`, `canaryCheck_contract`, `function_correct_dyn_sp` and `_intact`, and
    AArch64's `CanaryExit` and `function_correct_sp` and `_intact`); `Frame.PacRet` and
    `pacEpilogue_integrity`; the BTI, PAC and stack-protector checks with their specifications,
    soundness and completeness theorems (`Bti.btiIssues`, `BtiSpec`, `btiIssues_sound`,
    `Frame.btiIssues_functionWith`, `functionWith_entry_compat`, `Jump.dispatch_lands_compatible`;
    `Pac.pacIssues`, `PacSpec`, `pacIssues_sound`, `Pac.Gen.PacProgram`, `PacBody`,
    `pacIssues_functionWith`; `Protector.protectorIssues` against x86-64's
    `Hardening.protectorIssues`, `ProtectorSpec`, `protectorIssues_eq_nil_iff`,
    `protectorIssues_function`; x86-64's `Hardening.shstkIssues`); the note's bits
    (`ibt_bit_iff`/`bti_bit_iff`, `shstk_bit_iff`/`pac_bit_iff`, `bti_bit_spec`,
    `pac_bit_spec`, `featureAnd_eq_none`, `markNotes_eq_nil`, `stackProtected`,
    `protectorSpec`); and the property note (`VerifiedAsm.Property`, `Property.payload`,
    `FeatureAndNote`, each printer's `propertyNote_bytes`). Each row says how AArch64 differs, or
    why it has no x86-64 counterpart (x86-64's probe coverage and static protector composition
    are recorded follow-ups; its checks have no specification).
  - `scripts/check-parity.py`: a row that names an entry point by another name on one
    architecture (`name@ARCH`) may have agreeing signatures (`Hardening.protectorIssues`).

- **The stack protector of dynamic AArch64 frames (milestone 21, step 21.7, the dynamic form).**
  New module `AArch64Asm.Frame.Proof.ProtectorDyn` (`docs/ASM-aarch64.md`, "The stack
  protector", "The protected function"). Breaking for `FrameConfig.check` and the statements
  listed below.
  - `check` accepts a dynamic area with a stack protector. The canary of a protected dynamic
    frame is at `x29 − 8` (`canary_dyn`), stored with `stur x17, [x29, #-8]` and checked with
    `ldur x17, [x29, #-8]`, wherever the live blocks put `sp`; static frames' code is
    unchanged. The canary blocks are over a slot, `CanarySlot` (`.sp co` or `.fp`):
    `canaryStoreProg sl`, `canaryCmpProg sl`, `canaryCheckProg sl ok`, and
    `FrameConfig.canarySlot` picks a frame's.
  - `FrameConfig.checkLayout` is folded into `check`: `checkLayout`, `layoutValid`,
    `checkLayout_spec` and `valid_layoutValid` are gone, and `check_spec` states the layout's
    rules (no dynamic area with over-aligned slots, `alloca` only with a dynamic area) with no
    refusal of the stack protector. `dynamic_shape`, `canary_dyn`, `prologue_dyn`,
    `prologue_dyn_probe`, `dynAlloc_ok` and `checkMarkSlot_ok` take `cfg.valid = true` for
    `cfg.layoutValid = true`.
  - New: `function_correct_dyn_sp`, a protected dynamic function (`fnProgSP`): under the
    premises of `function_correct_dyn_sp`, either, for some `v` with `K v`, it returns (`v = G`,
    `AAPCS64.Ret`, `Q`, the keys kept) or reaches that exit's `bl __stack_chk_fail` in
    `CanaryExit` with `Sk` (`v ≠ G`), or it stops at a trap of an allocation, `alloca` or
    release part (`DynTrapAtSP`) with `Tr`, and no canary value. `Sk` is a caller's predicate
    the check keeps, such as `InReserve` (`inReserve_check`).
    `function_correct_dyn_sp_intact` is its case for a dynamic frame (`cfg.dynamic = true`)
    whose body keeps the canary and the frame; `functionWith_correct_dyn_sp` and `_intact`
    (`Frame.Proof.BtiFunction`) lift both to the BTI-padded code. The body premise is an
    `Eventually` with an exit postcondition, and its `FrameInvD` bounds the live blocks at the
    chosen intact exit only, not at every state of the body. Shared with
    `function_correct_sp`: `protHead_run` (the signing, the prologue and the store).
  - Changed statements: `CanaryExit` (`SpAligned` and `CanaryBase`, the canary told from `sp`
    in a static frame and from `x29` in a dynamic one, for `sp` at the body's);
    `FrameInvS.canaryExit` (takes `cfg.valid = true`); `function_correct_sp` (its failure index
    is `canaryCmpProg c.cfg.canarySlot`; it no longer needs a static frame);
    `canaryStore_spec`, `canaryCheck_spec` and `canaryCheck_contract` (over a slot);
    `fnSP_failGuard` (adds `c.cfg.dynamic = false`: a dynamic frame's failure call has `sp`
    wherever the blocks put it, so its guard is not stated); the protector check's
    `ProtectorSpec` and its lemmas (over slots: `strSlot`, `ldrSlot`, `sl.Fits`);
    `ProtectorCheck.body_ok` (drops `cfg.dynamic = false`); `PacFrame.storeOk_canary` (now
    `storeOk_canarySp`, with `cfg.dynamic = false`, and `storeOk_canaryFp` for `x29 − 8`);
    `PacFn.canaryStore_x30` (now `canaryStore_writes sl`: no write of `x30` or `sp`);
    `PacGen.check_cases` (some slot). `btiIssues_functionWith`, `protectorIssues_function` and
    `Pac.Gen.pacIssues_functionWith` keep their statements and now cover protected dynamic
    frames (`ProtectorCheck.dynPart_ok`).
  - Changed, intentionally, for frames: `FnPart.dynProblem` refuses a dynamic-area part whose
    code names a label with a reserved prefix (`FnPart.reservedMention`); a `dynAlloc` label
    `.Lssp` made the frame's `.Lssp_ok` labels.
  - Not here: trace-level contracts for protected frames, static or dynamic, and the failure
    call's caller guard in a dynamic frame.
  - Tests: `tests/A64FrameTests.lean` (five protected dynamic configurations with their
    bodies, every code model, the exact printed code of a small one, the reserved label),
    `tests/A64ProtectorTests.lean` (protected dynamic frames accepted with every PAC form, with
    and without BTI; a removed `stur` refused), `tests/A64PacCheckTests.lean`.
- **The hardening interface (milestone 21, step 21.12).** New module `AArch64Asm.Marking`
  (`docs/ASM-aarch64.md`, "The property note's bits"); the CLI's AArch64 backend gains three
  options.
  - Changed: `AArch64Asm.print` and `emit` move from `AArch64Asm.Interface` to
    `AArch64Asm.Marking` (the umbrella exports both; a consumer importing `AArch64Asm.Interface`
    alone imports `AArch64Asm.Marking` instead), and `print` writes the property note the checks
    justify instead of none (`print_no_note` is gone). `AArch64Asm.Target` gains `bti`, `pacRet`
    (`Option Frame.PacRet`) and `stackProtector`, all off by default, so a default target's
    output is unchanged. `AArch64Asm.Error` gains `stackProtector`, and `checkErrors` runs
    `Protector.protectorIssues` last, under `Target.stackProtector`. `CheckedProgram.parts` is
    unchanged.
  - The bits: `CheckedProgram.btiMarked` (`Target.bti` and `Bti.btiIssues = []`), `pacMarked`
    (`Target.pacRet` and `Pac.pacIssues = []`), `featureAnd` (`AArch64.propertyMask` of the
    two; no note when neither is set). Proved: `bti_bit_iff` and `pac_bit_iff` (the printed
    note's bit 0 is set exactly under `bti` with the BTI check passing, bit 1 exactly under
    `pacRet` with the PAC check passing), `featureAnd_lt` (no other bit), `featureAnd_eq_none`,
    `noteLines_print` (the printed lines are `AArch64.propertyNote` of the mask),
    `bti_bit_spec` (the BTI bit is printed exactly under `bti` for a program meeting `BtiSpec`),
    `pac_bit_spec` (a printed PAC bit means `PacSpec`), `markNotes_eq_nil` (no reasons exactly
    when every bit asked for is set), and `CheckedProgram.stackProtected`/`protectorSpec`
    (under `stackProtector`, no stack-protector issue, so `ProtectorSpec`). The CLI runs each
    check once for the mask and the notes: `CheckedProgram.marked` is a `MarkedProgram`
    carrying both, equal to `featureAnd` and `markNotes` by its fields (`featureAnd_eq`,
    `notes_eq`), and printing as `print` does (`MarkedProgram.print_eq`).
  - An omitted bit is not an error, as x86-64's SHSTK is not: `CheckedProgram.markNotes` gives
    the check's issues as note lines (`note: --bti: the BTI bit of the property note is not set;
    N reason(s):`, then each position and reason; the core's `VerifiedAsm.reasonLines`, with
    `reasonLines_eq_nil`), which the CLI prints on stderr with exit 0.
  - x86-64 likewise (PLAN.md, *ELF hygiene*: the checker reports why a bit is omitted):
    `X86Asm.CheckedProgram.markNotes` gives the shadow-stack check's issues when `--cet` omits
    SHSTK (`note: --cet: the SHSTK bit of the property note is not set; …`), printed on stderr
    with exit 0, for `--emit=asm` and `--emit=obj`, after `--peephole` from the optimised
    program. Before, the bit was omitted silently. The x86-64 outputs are unchanged. New, with
    `shstkMarked` and `noteBit`: `ibt_bit_iff` (the IBT bit exactly under `cet`),
    `shstk_bit_iff` (the SHSTK bit exactly under `cet` with `shstkIssues = []`),
    `shstk_bit_iff_marked`, `featureAnd_eq_none` and `markNotes_eq_nil`. The CLI runs the check
    once for the mask (source and object) and the notes: `CheckedProgram.marked`, with
    `MarkedProgram.print_eq` and `encodeObject_eq`. Parity rows: `CheckedProgram.featureAnd`,
    `noteBit`, `markNotes` and `marked`, `MarkedProgram` and `MarkedProgram.print`.
  - `Target.frame` (`stackProtector`, and `pacRet` unless the frame gives its own form) and
    `Target.fnOptions` (`bti`), as x86-64's; a parity row each.
  - CLI: `--stack-protector` on AArch64 is no longer exit 2: a return without the canary check
    is exit 4, as on x86-64. `--bti` and `--pac-ret` are AArch64's own options (exit 1 on
    x86-64); they check and mark the decoded program, exit 0 either way. `--pac-ret` gives the
    target `.adjacent`, which only `Target.frame` reads. The usage text lists them.
  - Tests: `tests/HardeningCliTests.lean` (each option's exit code and stderr on each target,
    the printed mask for every combination of the bits, the reasons of each omitted bit, exactly,
    and a function `Frame.functionWith` emits for a target with all three, through the Lean API
    and through the CLI as `tests/json/aarch64/valid/hardened.json`, which it checks is that
    program); `tests/json/cases.json` (the new fixtures, so `tests/aarch64/cli.sh` assembles
    marked outputs) and `tests/cli-smoke.sh`.
- **The stack-protector check (milestone 21, step 21.11).** New modules, and one stricter frame
  check (below):
  `AArch64Asm.Program.Protector` and `AArch64Asm.Frame.Proof.ProtectorCheck`
  (`docs/ASM-aarch64.md`, "The stack-protector check").
  - `Protector.protectorIssues p` checks the protector's shape: a scan of the returns, linear
    in the number of items, and a scan of the references, linear for bounded operand
    expressions (see below). Every return
    instruction item in code comes right after a canary check of a slot (`b.eq` to a reserved
    `.Lssp_ok` label past `bl __stack_chk_fail`), for an early exit `.cfi_remember_state`, and
    then only the epilogue's 64-bit forms (`add sp` by an immediate or `x16, uxtx`,
    `add sp, x29, #0`, reloads of `x19`–`x28` from `[sp, #imm]`, the frame record's
    post-indexed `ldp x29, x30`, `movz`/`movk x16`, `autiasp`) and notes. After it come notes
    and then `.cfi_restore_state` (an early exit) or `.cfi_endproc`
    (the last). Its procedure begins, after `.cfi_startproc`, with prologue items and then the
    canary store of that slot. Every item naming a skip label is that label's `b.eq`, before
    the failure call and the label. If any section calls `__stack_chk_fail`, it is declared an
    imported global function (not defined in the object, not weak; a call with target
    `__stack_chk_fail + 0` counts too). Which object supplies the handler is A7's, not
    checked. The specification is the
    declarative `ProtectorSpec`, and `protectorIssues_eq_nil_iff` proves that the check passes
    exactly when the specification holds (`protectorIssues_sound` is the forward direction).
  - `protectorIssues_function`: a program whose `__stack_chk_fail` is an imported global
    function and whose sections are sequences of protected functions `Frame.functionWith`
    emits, under any `FnOptions` (with or without 21.9's BTI entry pad), and of items with no
    return that name no skip label has no issues. There is no premise on the body.
  - Changed, intentionally, for frames: `Frame.functionWith` (so `Frame.function`) now refuses a
    body directive that names a label with a reserved prefix, `.Lprobe` or `.Lssp_ok`, in any
    operand or relocation operator (`FnPart.reservedMention`, in `FnPart.directiveProblem`), or
    in a TLS-descriptor call marker (`FnPart.markProblem`), not only a definition of one or a
    call to one. A body that took such a label's address was
    accepted before and is refused now. No other frame statement changes; their proofs are
    unchanged. The prologue's items (`proItem`) include the BTI entry pad `bti c`.
  - The specification is about item lists. It does not see a return encoded as bytes or data,
    and it follows no path. The semantic side is 21.7's `function_correct_sp` and
    `function_correct_dyn_sp` with assumption A7, for the code `fnProgSP` emits, not for every
    program meeting the specification: on the composed run, the head stores the canary before the
    body, and the body's premise reaches a designated exit's check (or a trap); that is not a
    trace-level guarantee that every visit to a check follows the store. An unchanged
    `sp` between the store and the check is not checked. The early-exit bracket restores the row
    the exit saved; that it is the body's row at a later failure call is not checked (a
    generated body's code parts carry no CFI). Tail calls and `br` are not returns. The returns'
    scan is linear; the references' scan reads labels through Kraken's `usedLabels`, quadratic
    in a left-nested operand expression.
  - Follows the code 21.7 emits, `b.eq ok; bl __stack_chk_fail; ok:` before each epilogue, not
    the plan's `b.ne fail` to a shared failure block.
  - Not here: the check in `check`, `CheckedProgram` and `--stack-protector` (21.12). The
    parity rows are 21.17's.
  - Tests: `tests/A64ProtectorTests.lean` (every protected configuration of the frame tests
    with every return form and four bodies, plus the call bodies under each code model, each
    with and without the BTI entry pad, accepted; one refusal each, with its reason: no check, a check of a slot the prologue did
    not store, a store after a non-prologue instruction, a return outside a procedure,
    non-epilogue instructions before the return (including a 32-bit reload, `ldr x0, [sp, #8]`,
    the record's `ldp` without its post-index, and `add sp` by `x0`), an early exit without its
    `.cfi_restore_state` or `.cfi_remember_state`, a `__stack_chk_fail` that is weak, defined
    in the object or undeclared (also with only `bl __stack_chk_fail + 0`), a non-`ldr xzr, [sp]`
    probe or a pad other than `bti c` before the store, raw code's `adr` of a skip label, a
    data word naming one, a TLS-descriptor call marker naming one; and `Frame.function`
    refusing a body's `adr` of a `.Lssp_ok` or `.Lprobe` label, and a body's marker of one).
- **The PAC check (milestone 21, step 21.10a).** New module, nothing breaking:
  `AArch64Asm.Program.Pac` (`Pac.pacIssues`, `Pac.PacSpec`, `Pac.pacIssues_sound`), exported
  by the umbrella; its fixtures are `tests/A64PacCheckTests.lean`.
- **The signed entry boundary (milestone 21, step 21.8b).** Earlier statements change only as
  listed here.
  - Changed, intentionally, for signed frames: `NestedAt` and `OwnState` take the row's signing
    state (`NestedAt signed`, `OwnState … Signed`), and `cieIdx`/`cieCode` ignore the RA-state
    bit, so a CIE row is one whether its return address is signed or not. `OwnState` exempts a
    state at a signed CIE row whose `x30` is the continuation signed with key A and the call
    site's `sp` (`NestedLr`), where before such an address was no CIE row's and every state at
    it was own. This relaxes `StaysOut` as a premise, so signed recursion is admitted, and
    weakens it as a conclusion: `FunctionContractP` and `FunctionContractPK` carry `BodyInvP`'s
    `StaysOut` into their trace invariant (`FnSegInv`, `FnSegments`), which for a signed frame
    no longer excludes a callee state at the caller's `sp` at a signed CIE row with that signed
    `x30`. At every address whose row is unsigned, `OwnState` is the old one
    (`OwnState.iff_of_unsigned`), so the conclusions there are as before; the return
    postcondition is unchanged. Without `pacRet` no row is signed (`signedIdx_nil`), and every
    changed statement is equivalent to the old one (`ownState_unsigned`): the changed
    statements are `OwnState.of_keeps`, `fn_callerGuard_static`, `guard_body_s` and
    `ownState_of_bodyCode`.
  - Changed: `Frame.function` checks, after `guardCheck`, that a frame with a stack (`N > 0`) and no
    stack protector is at the unwind rows the signed entry boundary is proved for (`boundaryRows`),
    and refuses a function that fails with "the frame's code is not at the unwind rows the signed
    entry boundary is proved for". None of the tests' functions fails it, nor any of a sweep of
    every configuration of `tests/A64FrameTests.lean` with each `pacRet`, `dynamic` and
    `stackProtector` and three bodies; that none fails it is not proved. `boundaryRows` runs in one
    pass linear in the function's code (`cieRowIn`, `cieRowIn_eq`), the prologue's probe loop
    checked from its first and last pages (`Geometry.proItems`, `proItemsOk`), not once per page
    probed. It reads the code without a protector (`fnFrag`); a protected function (`fnProgSP`) is
    not checked, and `function_boundaryRows` and `FnStates.*` take `stackProtector = false`: their
    transfer to protected code waits for the protected trace-level contract (a 21.6 deferral).
  - Moved: the frame code's ghosts (`SpAt`, `X16`, `ProOp`, `ProGhost`, `proGhost`,
    `proGhosts`, `EpiOp`, `EpiGhost`, `epiGhost` and their lemmas) from
    `AArch64Asm.Frame.States` to the new `AArch64Asm.Frame.Ghost`, and `cieRowAt`,
    `SpAt.strictlyBelow` and `boundaryRows` to `AArch64Asm.Frame.Function`; `Frame.States`
    imports `Frame.Ghost` and keeps `SpAt.value` and `X16.value`.
  - New: `FnStates.boundary`, `FnStates.staysOut` and `FnStates.within`, for a function's
    emission (`Frame.function c.cfg name parts = .ok items`) with `0 < N` and no stack
    protector (`function_boundaryRows`). They classify the rows and prove `NestedAt`'s register
    equality; an unwinder's recovery of the continuation at a signed row needs the premises of
    `NestedAt.auth_signed` besides.
- **Probe coverage of AArch64 frames (milestone 21, step 21.6).** No statement of 21.5b
  changes.
  - Changed: `Frame.function` checks every body's code, static or dynamic, against the shape
    the caller's guard is proved for (`guardCheck`), after the other checks, and refuses a body
    that fails with "the body is not in the shape the caller's guard is proved for". No body the
    other checks accept is known to fail it (they keep `x29` in a dynamic frame and `sp`, put no
    call in a leaf, and make every branch target a body label), and none of the tests' does. To run it, `bodyProg`, `exits`, `isBrDir`,
    `dispatchBrs`, `fnProg`, `FnPart.frag`, `bodyFrags`, `fnFrag`, the unwind rows
    (`UnwindRow`, `cieRow`, `rowAt`, `rowsScan`, `fragRows`, `fnRows`, `bodyRow`) and
    `idxWhere`, `bodyIdx` and `cieIdx` move from `AArch64Asm.Frame.Spec` to
    `AArch64Asm.Frame.Function`, and `partCode` from `Frame.Proof.DynBody`, unchanged, with
    their names; `Frame.Spec` imports `Frame.Function`, so a consumer sees them as before.
  - New, generic: `VerifiedAsm.Touches`. `touched` lists the lower ends of the read and write
    spans a raw path passes, and `Touches t as` says every path of `t` touches a prefix of
    `as`, and every path to a next state all of it (`Touches.next`, `Touches.prefix`).
    `ReachT` is `Reach` with the touches so far (`ReachT.induct`, `ReachT.induct_reach`,
    `ReachT.trans`); `ReachO` is `ReachT` with the touches of the steps taken at `own` states
    as well (`ReachO.reachT`, `ReachT.reachO`, `ReachO.induct_reach`; `lowest_mem_of_lt`);
    and `ReachA` a logged prefix plus one attempted step, which may be
    rejected (`ReachA.of_reachT`). `lowest lo l`, `Stride n lo l` (each touch at most `n` below
    the lowest so far) and `Gaps first n lo l` (the docs' form), with `Stride.gaps`,
    `Stride.chain` and `Stride.of_prefix`.
  - New: `AArch64Asm.Frame.Proof.Touch` (what each instruction touches, along every path, a
    rejected one included, with no premise on memory: `probe_touches`, `ldrSp_touches`,
    `strSp_touches`, `stpSp_touches`, `touchFree_touches`; and `noMem`, `touchFree_noMem`,
    `strSp_next`, `stpSp_next` for runs up to memory), `Frame.Proof.DynTouches`
    (`dynAlloc_touches`: a dynamic allocation's descent embedded in a function's code
    (`Sub`), from `sp = C` to `T`, touches only `[T, C)`, with `Stride 4096 C`, and ends with
    `sp = T` and its lowest touch from `C` at most `T`, with a touch at or below `T` when
    `T < C`; `dynAlloc_attempts`, its `ReachA` form),
    `Frame.Proof.Spacing` (the prologue's gap model: `Spaced`, `gapRun`, `probedAlloc_touches`,
    `realign_touches`, `proOps_spaced`) and `Frame.Proof.EnterTouches` (`fits_enter`, the
    instruction that runs each prologue op; `enter_sim` and `enter_states_free`, the
    prologue's states from an aligned `sp` with room, with no premise on memory;
    `enter_touches`: every raw prefix of the prologue touches only `[B, E)` with
    `Stride 4096 E`, and, once the prologue completes, ends with `sp` less than 1 KiB below the
    lowest touch in a frame with a record, that touch one of the prologue's own (`proOps_push`,
    `proGhost_one`), and at or above it in a dynamic or realigned frame; `enter_end_sp`, the
    prologue ends at the body's `sp` (`proGhost_end_value`); `enter_attempts`, its range and
    stride (not the endpoint relation) over `ReachA`; `enter_gaps`, over `ReachA`, from any
    incoming touch `lo₀ ≤ E + 1024`,
    `Gaps (1024 + 4096) 4096 lo₀`; `CallerGuard`, `callerGuard_static`,
    `callerGuard_dynAlloc`; `guard_trace` and `InCallee`, an invariant of a body's own states
    carried along its trace (`ReachO`, the own touches only), over calls by the callee's
    `Guarantee`; `CalleeRun`).
  - New: `Frame.Proof.GuardStep` (`RegsFrame`; `Nexts.op_frame`, for every operation, and the
    memory primitives' `Nexts` lemmas; `JmpOk`; `path_frame`, `path_call`, `callAt_of_instr`,
    `brAt_of_instr`; `ProbeAt`, `probeAt_of`), `Frame.Proof.GuardCode` (`BodyPos`,
    `BodyRows` and `BodyRows.bodyCode`; `LinkedAt`; the guard's code shape `GuardCode`, with
    `OwnIdx`, `BrOk`, `TargetOk`, `InstrOk`, `RowOk`, `ExitOk`, all decidable;
    `mem_brTargets`; `guardCheck_sound` and `function_guard`: every function `Frame.function`
    emits, static or dynamic, has `GuardCode` and `BodyRows`; `own_row`; the release check's addresses and steps, `path_cmp`, `path_bls`,
    `path_mov`, `path_trap`) and `Frame.Proof.DynGuard` (`OwnSt`, `RelJ`, `dynTargets`,
    `GuardOwn`; `guard_body`; `body_callerGuard` and `fn_callerGuard`: every state of a
    dynamic body's run is the activation's own or a callee's (`CalleeRun`). At every own call
    state, `fn_callerGuard` (from the entry of every dynamic function `Frame.function` emits)
    gives an address the activation itself touched (prologue or own states, `ReachO`) at most
    1 KiB above `sp`; `body_callerGuard` (from the body's start, given a `lo` within the guard
    there) bounds `sp` by the lowest of `lo` and the own touches, without showing that the
    activation touched `lo`. Both take `x29` the frame pointer at the body's start,
    `fn_callerGuard` too despite the prologue run it is given, and hold for any order of parts
    under their premises (`docs/ASM-aarch64.md`, "Probe coverage"); `own_callAt_record`,
    `OwnStS`, `guard_body_s` and `fn_callerGuard_static`: the same for every static function,
    with or without a frame pointer, under its premises, `sp = B` at every own state derived
    from the run; `fnSP_failGuard`: at a protected static function's
    failure call `bl __stack_chk_fail`,
    from `function_correct_sp`'s `CanaryExit`; `CheckOut.sp`). Not covered: a protected body's
    own calls, which no trace-level contract describes yet.
  - New in `AArch64Asm.Frame.Function`: `ownPosFrom`, `partPos`, `isLabelAt`, `relLabel`
    (moved from `Frame.Proof.GuardCode`, unchanged), `relLabelA`, `markAll`, `isSet`,
    `allNew`, `GuardTabs`, `relSites`, `ownLabels`, `guardTabs`, `guardCheckOf`, `bodyProgW`,
    `exitsW`, `ownPosW` (with the early epilogue built once, `bodyProgW_eq`, `exitsW_eq`,
    `ownPosW_eq`; each a fold in compiled code, `@[csimp]`, with `FnPart.brTargets`), `guardCheck`,
    `guardCheck_eq`, and `FrameConfig.checked_cfg`. `Frame.function` runs `guardCheck` for every function, static
    frames included, and reads each `dispatch` part's targets once (`FnPart.brTargets`). That
    it refuses no body the other checks accept is tested, not proved.
  - `tests/A64DynRecursionTests.lean`: `rd_callerGuard` and `rd_callerGuard_entry`, the
    caller's guard at every call state of the recursive `rd` function, at every depth, as
    instances of `body_callerGuard` and `fn_callerGuard` from its body premise and its
    emission (`rd_function`, `rd_guardCode`); `cx_callerGuard`, for `mark 0; dynAlloc 16;
    release 0; nop; blr x10` and an early return, from the check (`cx_guard`);
    `cxStore_code`, `cxStore_pre` (`str x0, [x29, #16]` has the shape, with writeback it does
    not); `cbzBody`, the compiled check on 256 and 65536 `cbz`s to one label;
    `brsBody`, a `dispatch` part of 2048 `br`s and 2048 declared targets, accepted in a
    dynamic and a static frame; `cxs_guard`, `cxs_function` and `cxs_callerGuard`,
    `add x29, x0, #0; blr x10` in a static frame with a record and no frame pointer, and
    `cxp_failGuard`, the same body's failure call with a stack protector.
  - New in `Frame.Proof.EnterStates`: `enter_next`.
  - Not here: x86-64's counterpart of these theorems, a recorded follow-up.
    `tests/A64DynamicTests.lean`'s `probeGap` stays as a smoke test of the generated code: its
    bound follows from `enter_touches`, `dynAlloc_touches` (with `dynCheck_touchFree` for the
    checks before the descent) and `Stride.chain`, which are not composed into one theorem
    here.
- **The function's contracts of a dynamic frame (milestone 21, step 21.5b).** New modules,
  nothing breaking: `AArch64Asm.Frame.DynFunction` (the contracts), `Frame.Proof.DynFunction`
  (their proofs), `Frame.Proof.DynExample`, `Frame.Proof.DynStates` and `Frame.Proof.DynBody`
  (the body part by part), `Frame.Proof.DynSteps` (`sp` at a part's states),
  `Frame.Proof.DynScopeExample` and `Frame.Proof.DynBodyCall` (a call in the body). Changed
  from 21.5a: `BodyInvD` and `BodyInvPD` (`AArch64Asm.Frame.DynSpec`) take the reservation `e`
  and ask for `sp` within it, `InReserve` (new: `B − e ≤ sp ≤ B`), at every body state with
  `x29 = F`; `bodyInvD_of_staysOut` takes the `e`. `FrameInvD.dynAlloc`'s statement is
  unchanged; its end is the new `FrameInvD.dynAlloc_end`, and `FrameInvD.inReserve` is new.
  - `FunctionContractD c parts` and `FunctionContractPD c parts`: `FunctionContract` and
    `FunctionContractPK` for a dynamic, unprotected frame, with the exit on `x29` (`atExitD`),
    `FrameInvD` there, `BodyInvD`/`BodyInvPD` at every state, and the body's traps
    (`DynTrapFrom`, `DynTrapAt`: the `brk`s of its allocations and releases) as a terminal
    outcome with the body prover's `Tr t i` at the trap's body index `i`. The own states a
    callee must stay out of with `x29 = F` are the body-row code's (`bodyCode`), so a
    recursive activation's prologue and epilogue, where `x29 = F` too, are not among them.
    The trace-level one has `ReturnsOnceD` for
    `ReturnsOnce` and `FnSegInvD` for `FnSegInv`, and no trace decomposition. `FnSegInvD` has
    each prologue state's description (`ProStateAt`) and each epilogue state's memory as at the
    exit (`EpiStateD`), which a recursive caller reads. Separate from
    the static contracts, which stay as they are; the two share the prologue and the epilogue.
  - Proved: `leave_dyn_spec`, `leaveDynVerified`, `leaveDynProgressing`, `exitRetAtD`,
    `function_correct_dyn`, `functionP_correct_dyn`, `ReturnsOnceD.of_frame`, `bodySp_lt`,
    `DynTrapFrom.brk`, `DynTrapFrom.append`, `DynTrapAt.brk_at`, `DynTrapAt.of_dynAlloc`,
    `DynTrapAt.of_alloca`, `DynTrapAt.of_release`, `LinkedAs.trap`, `rejects_at_brk`,
    `bodyInvD_of_staysOut`; `DynExample.bodyInvD_at_instr` and `DynExample.exd_correct` (a
    function with a dynamic frame and the empty body, through `function_correct_dyn`).
  - `exitAt` (`AArch64Asm.Frame.Proof.FunctionP`) is now `exitAt_of` (new: the epilogue and
    its `ret` from the epilogue's run) at the static epilogue; its statement is unchanged.
    `exitRetAtD` (step 21.8a; at 21.5b `exitAtD`, from `exitAt_of_inv`) is `exitRetAt_of` (with
    a property of the epilogue's states by step count) from `FrameInvD`, with memory as at the
    exit at every state (`leave_keepsMem_dyn`, `Reach.falls_keepsMem`; `keepsMemOp`
    includes `ldp`).
  - The body part by part: `BodyInvD` at every state inside a dynamic-area part, from memory
    kept per opcode (`keepsMemOp`, `interp_of_keepsMem`, `interp_of_store`, `MemShape`) and
    `always_of_part_inv` (`always_of_part` without a step invariant), which lifts a part's run
    in its own executable to the unit with an invariant at every state, the descent loop and
    the trap path included, and a step invariant `J` of the part's own; `sp` within the
    reservation from `J`: `SpShape`, `SpInv`, `step1_spInv` for the parts that keep `sp`, the
    descent's table `DescK` (`step1_descK`, `DescK.sp`, `descent_idx`, `probe_next`);
    `bodyInvD_of_cells`, `bodyInvPD_of_cells`; `x29` the frame pointer at every state of a
    part, from the parts' opcodes (`keepsFpOp`, `interp_of_keepsFp`, `FpShape`, `FpInv`,
    `step1_fpInv`); `BodyFrame` (asking `I` only within the reservation, at states with the
    unwind cells and the rest `R` in memory, `FrameMem`, and `x29` the frame pointer, and a
    stop there only at an exit or a trap), `BodyFrame.D`, `BodyFrame.PD` (a return has
    `sp = E`, out of the reservation, wherever its address); the part lemmas
    `body_seg` (a piece of a part), `body_part`, `body_fragment`, `body_trapRun`,
    `body_allocRun` and `body_allocTrap` (an allocation as its checks, descent and result),
    `body_dynAlloc`, `body_dynAlloc_trap`, `body_alloca`, `body_alloca_trap`, `body_mark`,
    `body_release`, `body_release_trap`, `body_scope`, `body_scope_trap` and `body_exit`,
    which compose by nesting.
  - `DynScopeExample`: a function with two sequential scopes (`mark 0; dynAlloc 16; release 0;
    mark 0; dynAlloc x0; release 0`), its body premise discharged (`exs_body`), through
    `function_correct_dyn` (`exs_correct`; `exs_returns` when `x0` fits, `exs_traps` when it is
    above `sp`: at the second allocation's `brk`, body index 40, with `sp = B` and `x0` kept)
    and `functionP_correct_dyn` (`exs_correctP`, with `BodyInvPD` throughout, for any return
    address out of the prologue and the epilogue's tail).
  - A call in the body (`DynBodyCall`): `body_callP`, `callRuleP_dyn_correct` at a non-PIC
    `bl` with no stack arguments, its states in the body's invariant and the callee's kept out
    of the caller's own by `x29`, then the continuation from the return;
    `EntersValidCalleePD.of_bl`, a `bl`'s valid entry from the callee's guarantee.
  - `tests/A64DynRecursionTests.lean`: a recursive function with a block live across its call
    (`mark 0; dynAlloc 16; cbz x0, .Lrel; sub x0, x0, #1; bl rd_fn; .Lrel: release 0`), proved
    at every depth `n` through `functionP_correct_dyn` (`rd_correct`): from `AAPCS64.Call` with
    `x0 = n` and a reservation of `48 n + 16` bytes, every run returns with `AAPCS64.Ret`, never
    trapping, with `FnSegInvD` and `ActInvD` at every state. The child's `CalleeAtD` comes from
    the contract at depth `n` (`rd_calleeAt`), its states told from the caller's by `x29`.
  - Tests: `tests/A64DynamicTests.lean` (whole functions in Kraken's semantics stopping at a
    trap of the body: an allocation whose size wraps `sp`, and marks released out of order,
    the second release trapping, with `sp` at `B`; the same marks in order return),
    `tests/A64DynRecursionTests.lean` (the recursive example above), `tests/ModuleUse.lean`
    (`function_correct_dyn`, `functionP_correct_dyn`, `body_scope`, `always_of_part`,
    `body_callP`, `exs_correct`, `exs_correctP`).
- **Dynamic frames in the AArch64 body (milestone 21, step 21.5a).** Breaking for
  `FrameConfig.check`, `FnPart` and its module, and the statements listed below.
  - `FrameConfig.check` accepts a dynamic area and `alloca`; it refuses a dynamic area with a
    stack protector (the protector's dynamic form is not there yet). `check_static` is now
    `check_spec`, which says exactly that. The epilogue of a dynamic (`twoStep`) frame begins
    `add sp, x29, #0`, as a realigned one does (`epilogueOf` takes `fromFp`, `epilogue_dyn`,
    `leave_fromFp_run`, which `leave_realigned_run` now instantiates).
  - `FnPart`, `FnPart.ok` and `Frame.function` move to the new `AArch64Asm.Frame.Function`
    (`Frame.Code` keeps the directive checks). New parts `dynAlloc size dst lbl log2Align f`,
    `alloca …`, `mark slot f` and `release slot lbl f` carry their builder's fragment
    (`FnPart.dynAllocOf`, `allocaOf`, `markOf`, `releaseOf`); `FnPart.ok` rebuilds each and
    refuses other code or clobbers, CFI, a label prefix that is not `.L` or is reserved, and a
    label defined twice, also by a code part, or that is the function's entry. Code parts may
    branch only to code parts' labels (`FnPart.labels`, `dynLabels`), may call no label of the
    body (`callProblem` also refuses the dynamic parts' labels), and still may not write `sp`.
    `FnPart.Ctx` gains `dyn` (below) and `dynCount`, the dynamic parts' label counts, built once
    per body (`bodyDynCount`). `Ctx.of` computes the geometry once, `dyn`'s, which `keeps` and
    `Frame.function`'s emission share.
  - The dynamic-area builders are their `…In` forms (`dynAllocIn`, `allocaIn`, `markIn`,
    `releaseIn`, `checkMarkSlotIn`) at a `DynCtx` (the frame, its geometry, its slots as an
    array and its layout check); `checkDynamic` takes a `DynCtx`. `FnPart.Ctx.dyn` is one,
    built once per body, so validating a body walks the slots once.
  - A dynamic frame's local slots are addressed from `x29`: `Geometry.slotAddr` gives a slot of
    a dynamic frame that is not an outgoing-argument slot as `x29 − (A_b − slotOff i)`, an
    outgoing-argument slot (by its purpose, even one of no bytes) relative to the current `sp`;
    `Geometry` gains `dynamic` and `slotOut` (the outgoing slots' table, `geometry_slotOut`).
    `slotAddr_eq` states the two cases, `slotAddr_static` the static one (unchanged).
  - A dynamic frame's prologue probes its body area's descent whatever its size, so the body
    starts on a touched `sp` and its first allocation keeps the 4 KiB stride: `prologueOf` takes
    `dyn`, the `twoStep` descent is `bodyDescent cfg.dynamic A_b` (`probedDescent` with a
    dynamic area, `descentSteps` without), and `prologue_dyn`, `prologue_dyn_probe` state the
    dynamic prologue and its final probe at `B`.
  - New `AArch64Asm.Frame.DynSpec`: `DynBlock`, `DynGhost` (the live blocks and marks),
    `Blocks`, `Extent`, `MarkCells`, `dynFp`, `FrameInvD` (the frame invariant at the current
    `sp`, with the ownership split of the live blocks, the active outgoing area and the
    callees' remaining budget), `StaysOutD`/`CallStaysOutD` (activation identity by `x29`),
    `CalleeContractD`, `CallRuleD`, `CallRulePD`, `BodyInvD`, `BodyInvPD`, `atExitD`. The live
    marks are `MarksOk` (each at a live block's `sp` or `B`, a younger one at no more than an
    older one), and a release to the `k`-th mark retires it and the `k` younger ones by
    position, their cells back in the locals (`DynGhost.release gh k v`, `freed gh k`), so the
    next scope marks afresh. An allocation that moves `sp` by nothing adds no block
    (`DynGhost.allocFrom`). The
    21.4 `FrameInvD` (any aligned `sp` below `B`), `FrameInvS.toD`, `FrameInvD.of_kept` and
    `FrameInvD.dynAllocProg` are removed; the new `FrameInvD` replaces them.
  - Proved (`AArch64Asm.Frame.Proof.DynFrame`, `Proof.DynCall`): `FrameInv.toD`,
    `FrameInvD.dynAlloc`, `FrameInvD.alloca`, `FrameInvD.mark`, `FrameInvD.release` (each part's
    fragment from `FrameInvD` to `FrameInvD` with the ghost updated, changing only its
    clobbers), `FrameInvD.callArgs`, `FrameInvD.of_retArgs`, `FrameInvD.toFrameInv`,
    `FrameInvD.slotAddr_local`, `FrameInvD.slotAddr_out`, `FrameInvD.vaStart_operands` (the
    static frame's addressing from a dynamic body),
    `FrameInvD.scope`, `FrameInvD.twoScopes` and `FrameInvD.twoScopes_zero` (`mark i; dynAlloc;
    release i`, once and twice, any constant size, composed by `FragmentSpec.seq`; with
    `markProg_closed`, `releaseProg_closed`, `dynAlloc_closed`, `FrameInvD.mono_locals`,
    `markCells_retake`, `DynGhost.release_scope`),
    `atExit_dyn`, `callRule_dyn_correct : CallRuleD cfg` and `callRuleP_dyn_correct :
    CallRulePD cfg`, the last two instances of `callRule_run` and `callRuleP_run`, the cores
    `callRule_correct` and `callRuleP_correct` now instantiate (their statements unchanged).
  - Changed statements: `check_static` (now `check_spec`), `epilogueOf` (adds `fromFp`),
    `epilogue_twoStep` (adds `cfg.dynamic = false`), `dynAlloc_ok` (adds
    `cfg.layoutValid = true` and that `dst` is no register the row keeps), `mark_ok` and
    `release_ok` (add `checkMarkSlot cfg i = .ok ()`), `slotAddr_eq` (the dynamic case, by
    purpose), `prologue_twoStep` (`bodyDescent cfg.dynamic cfg.A_b` for `descentSteps cfg.A_b`);
    new `checkMarkSlot_ok`, `alloca_ok`, `slotAddr_static`, `geometry_slotOut`, `bodyDescent`
    and its lemmas, `probedDescent_noLoop`, `probedDescent_last`.
  - Not here: the composition of a dynamic body (`Always` over the parts, the function
    contract of a dynamic frame: 21.5b).
  - Tests: `tests/A64DynamicTests.lean` (the parts accepted and refused by `Frame.function`,
    calls into a dynamic part refused, 1000 allocation sites in one body, two marks of one `sp`
    released by position, `va_start` into a local slot after an allocation landing in the slot,
    the prologue's probe before a first allocation, two scopes of one slot, two scopes of no
    bytes, a zero-sized outgoing slot addressed from `sp`, 512 slots with 512 allocation sites,
    the dynamic epilogue's `add sp, x29, #0`, `AArch64Asm.check` of a function with every
    part under every code model, and a run of prologue, body and epilogue in Kraken's
    semantics returning with the caller's `sp`, `x29` and `x30`), `tests/A64FrameTests.lean`
    (`check` of dynamic and `alloca` frames), `tests/parity.txt` (`FnPart` and
    `Frame.function` in `AArch64Asm.Frame.Function`, the new constructors).
- **The AArch64 dynamic-area blocks (milestone 21, step 21.4).** New modules, nothing breaking:
  `AArch64Asm.Frame.Dynamic` (the code and the builders) and `AArch64Asm.Frame.Proof.Dynamic`
  (the contracts); no existing statement changed.
  - `Frame.dynAlloc cfg size dst lbl (log2Align := 4)` allocates `size` bytes (a register other
    than `x16`/`x17`, or a constant below `2^31`) aligned to `2^(max 4 log2Align)`
    (`log2Align ≤ 12`) below `sp = C`: the block is `D = alignDown(C − N, 2^k)`, returned in
    `dst`, and the new `sp` is `T = D − outPad`. `subs x16, sp, xN, uxtx; b.lo trap` and
    `subs x16, x16, #O; b.hs ok` check that neither `C − N` nor `D − O` wraps, before any write of
    `sp` (`dynCheck_noSp`); a failing check reaches `brk #0x3e8` with `sp` unchanged
    (`dynAlloc_trap`). The descent splits `C − T` into pages (step 21.3's loop body) and the
    rest, probing each page and `T` (`dynProbeAddrs`: at most a page apart from `C` on,
    `dynProbeAddrs_chain`; none for a zero distance). Clobbers: `x16`, `x17`, `dst`, `sp`,
    NZCV. `dst` may not be `x16`, `x17`, `x18` or a register the frame row keeps.
    `Frame.alloca` is `dynAlloc` for a frame with `FrameConfig.alloca`.
  - `Frame.mark cfg i` stores `sp` in slot `i` (8 bytes or more, 8-aligned, not an
    outgoing-argument slot, no `alloca`), addressed `markFromFp i` below `x29` (`stur`, or
    through `x17` beyond 256 bytes). `Frame.release cfg i lbl` loads it and traps unless
    `sp ≤ mark` (`cmp sp, x16; b.ls ok; brk`), then `mov sp, x16`: a release never moves `sp`
    down (decision 45, Q8 a; `release_trap`). Only marks numerically below `sp` trap; a stale
    mark at or above `sp` is accepted (an inner mark after an empty allocation holds the outer
    one's address), so enforcing LIFO liveness is a contract matter, deferred to 21.5a.
  - The builders take a `FrameConfig` and check the dynamic area and the layout themselves:
    `FrameConfig.check` still refuses dynamic frames, and the `FnPart`s that place these blocks
    in a body, with the frame invariant's ownership split, are 21.5a's. `FrameInvD` here is
    the simple form (any aligned `sp` in the reservation below `B`).
  - Theorems: `dynAllocProg_spec`, `dynAlloc_spec`, `dynResult_spec`, `dynBlock_le`,
    `dynBlock_aligned`, `dynTarget_aligned`, `subsE_sp_carry`, `dynAlloc_trap`, `release_trap`,
    `mark_dynAlloc_release`, `FrameInvD.dynAllocProg`, `FrameInvS.toD`, `dynMask_encodable`,
    and the run lemmas they compose (`dynCheck_run`, `dynDescent_run`, `mark_run`,
    `release_run`).
  - Tests: `tests/A64DynamicTests.lean` (the text, the refusals, `AArch64Asm.check` under every
    code model, and runs in Kraken's executable semantics: sizes around the page boundaries,
    the traps, mark/allocate/release, releases above and below `sp`).
- **The stack protector of static AArch64 frames (milestone 21, step 21.7).** Breaking for
  `FrameConfig.check` and four statements: `check_static`, `FunctionContract`,
  `FunctionContractP` and `FunctionContractPK`.
  - `check` accepts `stackProtector` (it still refuses a dynamic area and `alloca`), and
    `check_static` loses its `stackProtector = false` conjunct. `Frame.function` emits, for a
    protected frame, the canary store at the end of the prologue (the guard through its GOT
    slot, `adrp`/`ldr x16`, `ldr x17, [x16]`, `str x17, [sp, #co]`, `mov x17, #0`) and, first
    in every epilogue, the check with its own failure call (`ldr x17, [sp, #co]`, the guard into
    `x16`, `cmp x17, x16`, `mov x16, #0`, `mov x17, #0`, `b.eq ok`, `bl __stack_chk_fail`,
    `ok:`). The failure call runs under the body's unwind row, and the `b.eq` reaches its label
    8 bytes on, so relaxation never rewrites it and keeps it right when other branches grow. The
    labels are `okLabel name k` (`.Lssp_ok<k>.name`); `Frame.function` refuses the reserved
    prefix `.Lssp_ok` as a function name, a body's label and a call target. Beyond the scaled range (`co > 32760`) the canary is addressed
    through `x16`. Unprotected frames are unchanged.
  - A protected function's program must declare `__stack_chk_guard` an imported global object
    and `__stack_chk_fail` an imported function, neither weak. `check` refuses a missing symbol
    and a weak `__stack_chk_fail`, but it accepts a weak guard import: callers must keep the
    guard non-weak themselves, since a successful `check` does not make the guard load safe.
    The link must give a guard that stays fixed and a handler that does not return
    (milestone 21's assumption A7, not proved: the contract stops at the call).
  - Changed statements: `FunctionContract`, `FunctionContractP` and `FunctionContractPK` gain
    the premise `c.cfg.stackProtector = false` (`fnProg` is the unprotected code). A protected
    function's contract is `function_correct_sp` (`AArch64Asm.Frame.Proof.Protector`, over
    `fnProgSP`): under the premises of `function_correct_sp`, for some `v` with `K v`, the
    function returns with `Q` and the keys kept (`v = G`, `AAPCS64.Ret`) or reaches that exit's
    `bl __stack_chk_fail` in `CanaryExit` (`v ≠ G`), whatever else of the frame the body
    overwrote (the theorem has no premise that the frame is static);
    `function_correct_sp_intact` is its case for
    a body that keeps the canary, the frame and the keys. The block specs are
    `canaryStore_spec`, `canaryCheck_spec` and
    `canaryCheck_contract`.
  - Not here: trace-level contracts for protected frames, and the Driver's `--stack-protector`
    (21.12). The CFI rows of the protected code are tested, not proved.
  - Tests: `tests/A64FrameTests.lean` (the emission against `fnFragSP` and `fnProgSP` for eight
    configurations and three bodies, every code model, the body's row at every directive of
    every check, the exact items of a small frame and beyond the scaled range, no relaxation of
    the protector's branches with an early return 1 MiB from the end or a relaxed `tbz` in the
    same section, the reserved prefix); a one-off QEMU run (nine protected functions; intact returns at early and final exits; canaries
    smashed, alone or with the record and saves, aborting with glibc's
    `*** stack smashing detected ***` at early and final exits chosen independently;
    `check_cfi.py`: no errors on the functions that do not overwrite their frame).
- **Stack probes for static and realigned AArch64 frames (milestone 21, step 21.3).** Breaking
  for AArch64 frame code of 1 KiB or more and every realigned frame, and for the statements
  below; no contract changes its pre- or postcondition.
  - Every descent of the body area of 1 KiB or more ends with a probe `ldr xzr, [sp]` at the new
    `sp`, and after the first gap every new lowest touch is at most 4 KiB below the previous one
    (`descentSteps`: page pieces, each probed,
    below 64 KiB; from 64 KiB the counted loop `movz x16, #q; lbl: sub sp, sp, #1, lsl #12;
    ldr xzr, [sp]; sub x16, x16, #1; cbnz x16, lbl`), and every realigned prologue ends with a
    probe of the realigned `sp`. A recordless frame whose save area has padding and whose body
    area is 1 KiB or more probes `E − P` after the saves. Non-realigned frames with a body area
    below 1 KiB, and all x86-64 frames, are unchanged. The caller convention bounds the incoming
    touch by `E + 1024`, so the first gap is at most 1024 + 4096 (a recordless leaf with a
    4096-byte body first probes 5120 bytes below a caller's touch at `E + 1024`). The 1 KiB
    caller's guard is a bound at calls (a function that calls stores a record, which touches its
    `sp`), not at every prologue exit: an unprobed recordless leaf's body can start up to 2032
    bytes below the caller's touch.
  - A body area of 64 KiB or more forces a frame pointer, so a record (`fp_spec` gains
    `2^16 ≤ A_b`): a leaf that was `noRecord` becomes `twoStep`, its `P` grows by 16 (so the
    largest accepted recordless body area drops by 16), its prologue writes `x29`, and **a body
    of 64 KiB or more that writes `x29` is refused**. The loop runs under the `x29`-based CFA
    (`probeLoop_fp`), changes no CFA (`probeLoop_cfa`) and carries no CFI
    (`Geometry.enterStep_loop_cfi`).
  - The loop's label is `probeLabel name` (`.Lprobe.` and the function's name, or the name's
    UTF-8 bytes in hex when that is not plain). `Frame.function` refuses a function named with
    the reserved prefix `.Lprobe`, a body that defines such a label and a call to one.
  - Changed statements: `fnProg c name parts` and `fnFrag c parts lbl` take the label's source,
    so `FunctionContract`, `FunctionContractP` and `FunctionContractPK` read
    `LinkedAs (fnProg c name parts) fl`, and `fnFrag_prog`, `fnProg_linked`, `exit_split`,
    `FnSegments.states` follow; `EnterContract c`, `enterVerified`, `enterProgressing` and
    `enterAt` quantify over (or take) the label; `enter_length`, `enter_cfi`, `fnFrag_length`
    and `fnFrag_cfi` say nothing else depends on it. The prologue's states are indexed by
    executed instruction: `FnSegmentsBy`'s prologue count is `enterSteps c`, `ProStateAt` is at
    `proPc c n` for `n < enterSteps c`, and `enter_states` gives `tr.length ≤ enterSteps c` and
    `u.pc = addrOf (i + proPc c tr.length)` (`enterSteps_of_noLoop`, `proPcs_of_noLoop`: the old
    indices without a loop). `ReturnsOnce.of_frame` takes the entry's room and
    `AAPCS64.Call` (a looping prologue does not fall through; its states come from its run,
    `enter_at`, `enter_count`). `bodyTrack_spec`'s realigned depth is `N` when the
    realignment is probed (`P` otherwise; the CFA is unchanged), `realign_step` takes
    `realignProbed … = false` (`realignProbed_step` is the probed case), `ProOp.ofStep_length`
    and `proOps_length` count executed instructions, and `stepProg_falls`,
    `Geometry.leaveProg_falls` and the `*_safe` lemmas over steps take a no-loop premise.
    Removed: `enter_falls` and `Geometry.enterProg_falls` (false for a looping prologue);
    `Geometry.enterProg_safe` became `Geometry.enterProg_safeIn` and `flatMap_ofStep_length`
    `stepsOps_length`. Renamed (moved to `AArch64Asm.Step`): `AArch64Asm.Atomic`'s
    `label!_eq_addrOf`, `addrOf_ne_of_lt`, `addrOf_ne_end` and `label_target`, and
    `AArch64Asm.Link.addrOf_label_succ`, now in `AArch64Asm`.
  - Tests: `tests/A64FrameTests.lean` (the changed code, the descent at its boundaries, the label,
    the refusals; the symbolic execution follows the loop), `tests/A64FrameStateTests.lean`
    (`twoLoop_pro`: the loop's states at every executed step), `tests/A64VarargsTests.lean`
    (`manySlots`, 3.2 MB, now `twoStep` with its CFA on `x29`), and `check_cfi.py`'s
    counted-loop summary (one entry, joined over the dataflow; no relocated instruction) with
    its self-tests.
- **The AArch64 frame layout of protected and dynamic frames (milestone 21, step 21.2).**
  Breaking for AArch64 frame layouts and for six layout statements (`shape_spec`, `shape_onePush`,
  `shape_twoStep`, `placement_def`, `placement_eq`, `bodyEnd_def`; `shapeOf` also takes
  `noOnePush`); no frame contract changes.
  - The locals now start at `outPad`, the outgoing extent `out` rounded up to 16 (as GCC rounds
    its outgoing-argument size), not at `out`. For example, a frame with an 8-byte outgoing area and
    an 8-aligned first local places that local 8 bytes higher from `sp` (a later local need not
    move: an earlier 16-aligned local can absorb the padding), and its body area may grow by
    16 (more under realignment, and the padding alone can push a frame over the 2 GiB limit).
    `placement_def`, `placement_eq` and `bodyEnd_def` state the two-segment placement (the
    outgoing slots from 0, the others from `outPad`); `placement_pairwise` replaces the one-list
    disjointness.
  - `shapeOf` takes `noOnePush` (`stackProtector || dynamic`), and `shape_spec`'s `onePush`
    condition (with `shape_onePush` and `shape_twoStep`) gains `noOnePush = false`: protected
    and dynamic frames keep the record above the body area (CVE-2023-4039's shape). `fp` is
    forced by a dynamic area and `record` by a stack protector.
  - The canary is the top 8 bytes of a protected frame's body area (`canaryOff = A_b − 8`,
    `Geometry.canaryOff`), above every slot and below the gap, the record and the saves
    (`canary_between`, `canary_below_record`), at `E − P − 8` without realignment (`x29 − 8`
    with a frame pointer: `canary_fp`, `canary_dyn`).
  - `FrameConfig.checkLayout` holds the layout's rules, adding the refusal of a dynamic area
    with over-aligned slots and of `alloca` without a dynamic area (`checkLayout_spec`);
    `check` is it behind the refusals of the dynamic area, `alloca` and the stack protector,
    whose code comes in 21.5a and 21.7 (`check_static` is unchanged, `valid_layoutValid`).
  - Not here: the frame pointer forced at a 64 KiB body area (21.3, above), the
    `FnOptions` fields (with the steps that emit them), mark slots (21.4).
  - Tests: `tests/A64FrameTests.lean` (instances of the protected, realigned, dynamic and
    `outPad` layouts; the `many` guard's first local at 53344) and `tests/A64VarargsTests.lean`
    (`twoFp`'s `va_list` at `sp + 16`).
- **The property note is generic, and `.cfi_negate_ra_state` (milestone 21, step 21.1).**
  Breaking, with no compatibility path; x86-64's output is byte-identical (every `tests/json`
  run's assembly and object compared with `main`'s).
  - New: `VerifiedAsm.Program.Property`. `Property` (`prType`, `mask`) and its 32-byte
    `NT_GNU_PROPERTY_TYPE_0` note, `payload`, with `words32`, `le32` and `payload_words`;
    `FeatureAndNote` (a property type and a printer). `Elf.propertyNote p` is the note section
    the object writer places; `Print.decimal` and `Print.hexWord` (from `AArch64Asm`) render
    numbers by kernel-reducible definitions.
  - Changed: `Arch.cetNote` is replaced by `Arch.featureAndNote : Option FeatureAndNote`;
    `PrintOptions.cet`/`shstk` and `X86Asm.Elf.ObjOptions.cet`/`shstk` by
    `featureAnd : Option UInt32` (the mask; `X86.cetFeatureAnd cet shstk` gives x86-64's, and
    `X86Asm.CheckedProgram.featureAnd` the target's). `X86Asm.Elf.cetNote` is replaced by
    `propertyNotes`. Proved: `X86.propertyNote_bytes` and `AArch64.propertyNote_bytes` (each
    printer's words are the payload's), `X86.cetNote_text` (the x86-64 lines are the old ones),
    `propertyNotes_cet` (the old section, field for field), `Print.noteLines_none`, and
    `AArch64Asm.print_no_note` (AArch64 prints no note yet).
  - New: `CfiDirective.negateRaState` (JSON `"negateRaState"`), `Arch.cfiRaStateReg` (AArch64:
    34) and `CfiConvention.raStateReg`, with the checker's `cfiNegateRaState` and
    `cfiRaStateRegister` and the DWARF writer's `DW_CFA_AARCH64_negate_ra_state` (0x2d, kept in
    the FDE); `AArch64Asm.Frame.UnwindRow.raSigned` with `step_negate`, `step_negate_negate`
    and `raSigned_remember`.
- **The float library's value-type API** (breaking for code that names the library's
  functions; `docs/KRAKEN.md`): Kraken is pinned to `prep/hwfloat-value-types` `ced3a53db`,
  which requires lean-hardware-float at `cc7213acf`. The library's x86 API now takes and returns
  `IEEEFloat.F32`/`F64` (core `Int32`/`Int64`/`UInt32`/`UInt64` for integers) instead of
  `BitVec`, and `X86Float.Spec` is gone (`IEEEFloat.Spec.* x86Policy` and `X86Float.SSE`).
  Kraken's semantics still holds registers as `BitVec` and converts at that boundary, so the
  statements that name a library function read each lane with `F32`/`F64.ofBits` and write the
  result back with `toBits` (`toBitVec` for an integer register): the `Feasibility.Float`
  theorems, the `X86Asm.Step` SSE stepping lemmas (`addsd`, `addsd_interp`, `addsdMem_linked`, …)
  and `fmaLane_eq_f32`/`f64`. For example `addsdReg_correct` now says the low lane is
  `(X86Float.F64.add (.ofBits a) (.ofBits b)).toBits`. Every changed statement differs from the
  old one only by these conversions (`ofBits`/`toBits` are inverse, by `rfl`) and by the
  library's renames (`X86Float.Spec.Cmp.rflags` to `X86Float.SSE.rflags`, `Spec.min`/`max` to
  `SSE.min`/`max`, `Spec.add f` to `IEEEFloat.Spec.add x86Policy f`, `Spec.cvtt f 64` to
  `IEEEFloat.Spec.toInt x86Policy f .towardZero true 64`); the values are the library's, as
  before. The builtins' `FloatWidth` lane functions are on `BitVec` as before, so
  `u32ToFloat_spec`, `u64ToFloat_spec`, `floatToU32_spec`, `floatToU64_spec`, `minmax_spec` and
  `fma_spec` keep their statements.

- **AArch64's frame and call contracts are proved (milestone 19).** One milestone-17 contract
  changed while it was unproved: in step 19.7, `FunctionContract`'s `BodyInv` gained a
  `Targets` parameter and the clause that every `br` of the activation lands on a target its own
  `FnPart.dispatch` part declares (`Frame.dispatchBrs`, matched by the `br`'s address). A body
  without `br` meets it vacuously. For a jump table, `Jump.toBr_runs` and `Jump.br_lands`,
  under the premises in their statements, give the target at a `br` reached through the
  dispatch's prefix; the body's proof must rule out other ways of reaching the `br`, or give
  the target there separately. `EnterContract`, `LeaveContract`, `LeavePreservesMem`, `StartContract`,
  `FrameStartContract` and `CallCorrectAligned` are proved exactly as milestone 17 stated
  them, and `FunctionContract` as revised in 19.7 and decision 29. Now that they are proved,
  any change to them goes to the human.
- **`CallRule` changed after it was proved (decision 29).** `CallRule` and `CalleeContract`
  take a new argument, the caller's own states `Own : MachineState → Prop` (after `Stop`, before
  `Pre`). A callee's contract now also says that before its first return it is in no `Own`
  state with `sp` at the caller's `B` (`StaysOut`); the direct path's veneer avoids those
  states too. In return, `CallRule`'s conclusion says every own state of the call with
  `sp = B` is the return or one of the call sequence's own states (`CallStaysOut`,
  `CallSeqState`: the call site's state but for `x16`, which is the GOT slot's page at the
  `ldr` and `a` at the `cbz` and `blr`), and every state of the callee's phase stays out
  (`StaysOut`). `EntersValidCallee` (in `BodyInv`) takes `Own` too, with the same clause.
  `FunctionContract`'s code is classified by the unwind row the function's emitted CFI gives
  each instruction (`fnFrag`, `rowAt`). `BodyInv` now applies at the instructions with the body's
  row (`bodyCode`, replacing the body's addresses `inBody`), its first conjunct `UnwindOk` (the
  unwind cells and the live `x29`/`x30` clauses, grouped: what the body row reads); it takes a
  second set, `Own : MachineData → Int64 → MachineState → Prop`, for its calls. A function's is
  `OwnState (fnCode …) (cieCode …) s ret`: a state at its code, but at an instruction with the
  CIE's row (`cieCode`; with a record, exactly the entry and the `ret`s) one unwinding there to
  the call site (`NestedAt`: `x30 = ret`, `x19`–`x29` as at `s`). A recursive activation,
  entered at the caller's `B`, is at that `sp` only at its entry and at a `ret` once its
  epilogue has reloaded `x30`, `x29` and the saved registers, and is `NestedAt` there; a callee
  at those addresses with `x30` or `x29` clobbered is not. `EntersValidCallee`'s `Own` is
  indexed by the continuation. `bodyInv_of_staysOut` turns `CallRule`'s
  conclusion into `BodyInv` at every state of a call, for any body, from `BodyInv` at the call
  sequence's own states; `BodyInv` at the call's return, and from there on, stays the body
  prover's obligation (the example's `bodyInv_exit`, at the final epilogue's `ldp`). With
  `Own := fun _ => False` the rule is the one milestone 17 stated (`CallRule.cells`).
  `callSeq_always`, `AlwaysRun` and `AlignedVeneerAvoiding.always` now take state invariants
  (`MachineState → Prop`) with premises at the call sequence's states, not memory invariants.
  x86-64 is unchanged.
- **AArch64 API changes in milestone 19** (breaking, with no compatibility path; downstream code
  must change):
  - `Frame.FnPart` has a third constructor, `dispatch f targets`, the only part that may hold
    `br`; `Jump.tablePart` and `tableCheckedPart` build one and return `Except`.
  - `check` requires a declaration in `Target.jumpTables` (`Jump.decl`, `Jump.checkedDecl`) for
    every dispatch of `Jump.code`'s shape the program emits, and checks it against the code.
  - The checker accepts a 4-byte PC-relative word to a label of a non-mergeable section whose
    label plus addend lies past the section's end (the jump table's `.Lcase_k + 4k - .`), and
    keeps a declared table's slots when a branch in `.text` is relaxed. `relaxationErrors`
    takes the declared slots as a new argument, so the relaxation conjunct of
    `CheckedProgram.parts` changed type: it is now `Interface.relaxationErrors c.program …
    (Interface.validSlots c.program (Layout.finalLayout c.program) (Layout.relaxedAt …)
    c.target.jumpTables) = []`. The conjuncts' number and order are unchanged, but a proof that
    used this one at its old type must change.
- **AArch64 additions in milestone 19** (new names, nothing to change downstream):
  - `Block.copy` and `Block.set` are new on AArch64 and return `Except String Fragment`; the
    contracts are `copyVerified`/`setVerified` (`copy_eq_ok`, `set_eq_ok`). This differs from
    x86-64's, which return the `Verified` fragment, an architecture difference the parity table
    records.
  - `Frame.enterVerified` and `Frame.leaveVerified`, for every checked configuration over
    `alignedMachine`, where x86-64's are for static frames over its machine.
- **`SpAligned` moved (milestone 19, not breaking).** It is declared in `AArch64Asm.StepLemmas`,
  no longer in `AArch64Asm.Frame.Spec`, with the same name and definition. `Frame.Spec` imports
  `StepLemmas` publicly, so a consumer importing `Frame.Spec` still sees it.
- **Bit-fields laid out as ordinary fields, and zero-width bit-fields in unions (milestone 17,
  step 17.9).** An unpacked bit-field whose
  width is 8, 16, 32, 64 or 128 bits and which starts at a multiple of its width is laid out as
  an ordinary field of that integer mode, as GCC does (`Layout.bitfieldAsField`; a GCC rule,
  which neither AAPCS64 nor the psABI states, since `aligned` typedefs are a GNU extension): it stays where
  it is whatever its declared type's alignment, under both `LayoutRules`, and it raises the
  aggregate's alignment to at least the mode's, except an unnamed one under `.amd64`, which adds
  no alignment there (`Layout.bitfieldAlign`). The rule matters only for a bit-field with a declared-type alignment (`typeAlign`)
  that differs from its width's; with `typeAlign = 0` the layout is the usual one.
  Bit-fields of a type aligned above 16 bytes are not modelled. And AArch64's `isHomogeneous`
  treats a zero-width bit-field in a union as breaking an HFA (in a structure it is skipped):
  such a union is not refused as an HFA, and is classified as any other composite, so
  `union { int : 0; double d; }` is passed in `x0`.
- **Common frame and varargs entry points (milestone 17, step 17.11).** On x86-64,
  `X86Asm.Frame.function cfg name parts` and the x86-64-only `functionWith cfg name parts opts`
  take the body as a `List FnPart`: `.code f` for a `Fragment`, and `.earlyReturn` where an early epilogue
  goes, which `Frame.function` expands to the right one (the protected epilogue in a protected
  frame). `Varargs.Start.ofSignature` returns `Except String Start` (it never fails on x86-64,
  `Start.ofSignature_ok`), and `Varargs.StartOps.clobbers` gives the registers
  `Varargs.start` writes. AArch64's `Frame.function`, `Start.ofSignature` and `StartOps.clobbers` have the same
  shapes (`docs/ASM.md`, "Architecture parity"), so a consumer of those can be written once
  against either namespace; `functionWith` has no AArch64 counterpart (`tests/parity.txt`).
- **`Member.bitfield` records its declared alignment (milestone 17, step 17.6).** Breaking, with
  no compatibility path. `Member.bitfield` has a sixth field, `align`, the bit-field's declared
  type's alignment (`unit`'s, or that of an `aligned` typedef, `Layout.bitfieldTypeAlign`), not
  reduced by packing; `Layout.struct` and `Layout.union` set it. A pattern
  `.bitfield u s bo w n` becomes `.bitfield u s bo w n _`, and a hand-built member gives it.
  Only `A64GccRule.packedBitfield` reads it; no layout or x86-64 classification changes.
- **The shared frame description, `Signature` and the AAPCS64 layout (milestone 17, step
  17.2).** Breaking, with no compatibility path (nothing has shipped).
  - `Layout.struct` and `Layout.union` take the layout rules first, with no default: write
    `Layout.struct .amd64 decls` for the old (x86-64) layout, and `.aapcs64` for AArch64's.
  - `CType.agg` has a fifth field, `natural`, the natural alignment (`CType.naturalAlign`); a
    pattern `.agg k sz al ms` becomes `.agg k sz al ms _`, and a hand-built aggregate gives it
    (its alignment before any `aligned` attribute on the aggregate as a whole). `CType.wf` requires
    the size to be a multiple of both alignments, not that one divides the other: an `aligned`
    typedef can lower the alignment below the natural one (`typedef S16 A8
    __attribute__((aligned(8)))` is 16/8, natural 16).
  - `Decl.field` and `Decl.flexible` take an optional `alignAs` (default 0), and all three
    declarations an optional `typeAlign`, the alignment an `aligned` typedef gives the
    member's declared type (lowering it too; for a bit-field, the container's alignment, its
    size being the unit's). `CType.naturalAlign` of an array is its element type's alignment.
  - `CType.array` has a third field, `elemAlign`, the alignment of an `aligned` typedef of a
    scalar element type (`0` otherwise): a pattern `.array e n` becomes `.array e n _`, and a
    construction gives it (`.array .int128 2 8` for `i128_a8 a[2]`, `.array .float 4 0`).
  - `Member.field` has two more fields: `align`, the field's declared (typedef) alignment, not
    reduced by packing, and `alignAs`, its own `_Alignas` or `aligned` attribute (`0` if none).
    A pattern `.field o t` becomes `.field o t _ _`, and a hand-built member gives both
    (`t.align` and `0` without modifiers). `GccRule.misalignedAggregate` judges a nested
    aggregate's offset by `align`; `GccRule.unionOverAlignedMember` also fires for a union
    member that has, at any depth, a member whose `align` or `alignAs` is above its scalars'
    alignment.
  - `Member.flexible` has the same two fields, `align` and `alignAs`: a pattern
    `.flexible o e` becomes `.flexible o e _ _` (or `.flexible o ..`).
  - x86-64: a union bit-field of more than 8 bytes (`BitUnit.b16`) is INTEGER when it starts
    an eightbyte, as GCC passes it (`unionBitfieldAligned`); no other classification changes.
  - `Decl.bitfield` and `Member.bitfield` take a `BitUnit` (`b1`, `b2`, `b4`, `b8`, `b16`) in
    place of an `IntSize`: `.b1`…`.b8` are written as before.
  - Renames: `X86Asm.Call.Signature` is `VerifiedAsm.Call.Signature`;
    `X86Asm.Frame.FrameConfig.maxLog2Align` and `overAligned` are
    `VerifiedAsm.Frame.FrameDesc.maxLog2Align` and `overAligned`. `FrameConfig` extends
    `FrameDesc CalleeSaved`, so its fields other than `redZone` are `FrameDesc`'s (`cfg.slots`
    and the structure-instance notation `{ slots := …, redZone := … }` work as before, the
    anonymous constructor does not). `FrameDesc.savedDedup` is new.

- **Generic linked and guarded fragments (milestone 17, step 17.1b).** Breaking, with no
  compatibility path (nothing has shipped). `X86Asm.Linked G` is an abbreviation of the core's
  `VerifiedAsm.Linked X86Asm.machine G`, and `X86Asm.DataBlock` of `VerifiedAsm.DataBlock
  x86_64`; their operations (`Linked.seqWith`, `seq`, `thenVerified`, `spec_mid`, …,
  `Verified.toLinked`, `Verified.thenLinked`) are the core's. The guarded-run and linked
  predicates are the core's with the machine as their first argument: `gstep machine A e`,
  `gstepUntil machine A e stop`, `GSpec machine A p P Q`, `GRun machine A e a b P Q`,
  `CallGuard machine A e st`, `noCalls machine p`, `ResolverFree machine p` and
  `LRuns machine R W i P Q`. `Sub`, `addrIn`, `midLayout`, `Resolves` and `SizesAdvance` are the
  core's over any instruction and constant types, so `@Sub p lp W lW i` is
  `@Sub _ _ p lp W lW i`. A lemma whose machine is not determined by its first arguments takes
  `(M := X86Asm.machine)` (`GRun.of_fragmentSpec (M := machine) hsub hcl …`). `X86Asm.isCall`
  stays (it is the instance's `GuardedMachine.isCall`, `guardedMachine_isCall`), and so do
  `step1_withResolver_of_free` (now with the directive-level hypothesis spelled out),
  `geventually_of_interp`, `DataImage`, `RipFits` and `AbsFits`.

- **Generic fragments (milestone 17, step 17.1a).** Breaking, with no compatibility path
  (nothing has shipped). `X86Asm.Fragment` and `X86Asm.Verified G` are abbreviations of the
  core's `VerifiedAsm.Fragment x86_64 Clobbers` and `VerifiedAsm.Verified X86Asm.machine G`; their
  fields, `Fragment.append`/`cfiAt`/`cfiBuckets`/`items` and `Verified.Chains`/`seq`/`seqFrame`/
  `weaken`/`comap` are the core's (`VerifiedAsm.Verified.seq`, …), and field notation finds
  them. `X86Asm.layoutLeft`/`layoutRight` are `VerifiedAsm.layoutLeft`/`layoutRight`, and
  `X86Asm.FragmentSpec.seq`/`seq_exit`/`of_eq`/`nil`/`weaken` are the core's
  `VerifiedAsm.FragmentSpec.…` with the machine as first argument (`(M := X86Asm.machine)`). A
  fragment's `prog` has type `Kraken.Program x86_64.Instr x86_64.Const`, so
  `f.prog.usedLabels` is written `Program.usedLabels f.prog`, and a `closed` proof by `rw` first
  states its goal over `Program.usedLabels` (`show _root_.Program.usedLabels _ ⊆ _`). The result
  of a core operation (`seq`, `comap`, …) has the core's type, so an x86-64 extension of it is
  called by name: `Verified.thenLinked (v.comap f) …`, not `(v.comap f).thenLinked …`.

- **AArch64 code-model rules (milestone 16, step 16.4).** Breaking, with no compatibility path
  (nothing has shipped).
  - `AArch64Asm.Interface.referenceErrors`, `pageRefs` and `gotRefs` are gone. Stage 7 is
    `Interface.checkLink t p N L` (it was `referenceErrors cm p N L`), and it takes the whole
    `Target`. `CheckedProgram.parts` states `checkLink … = []` in its place, and
    `CheckedProgram.checkLink` is new, with the link check's guarantee on a checked program
    (`CheckedProgram.fixups_allowed`, `encode_ok`, `word_modelled`): `checkLink` alone assumes
    stages 1 to 6 passed.
  - `Target` has `assumeCopyRelocs` and `assumeCanonicalPlt`, both off by default.
  - `Error` has `relocKind` and `unencoded`. A match on `Error` needs the two new cases.
  - The reference errors' texts are new. Each is `INSTR: REASON`, where `INSTR` is the
    instruction or data word as printed (`.4byte .Lx: …`).
  - The rules now accept the GOT forms, undefined hidden symbols referenced directly, and
    `ABS64` words in writable sections to preemptible names (under `nonPic`, to a name not
    declared an object, with `--assume-canonical-plt`).
  - The rules now refuse the following, which milestone 15 accepted:
    - `b`/`bl` to an undefined weak symbol;
    - a relocated reference whose target leaves its label's section;
    - a reference to an external name with an addend beyond `2^22`.

- **The Kraken pin with milestone 20's AArch64 instructions (milestone 20, step 20.4).**
  Breaking, with no compatibility path:
  - Kraken's `Operation` has 34 more constructors (136): `DMB`, `CLREX`, `LDAR`/`LDAPR`/`STLR`,
    the exclusives `LDXR` … `STLXP`, `ATOMIC`, `CAS`, `CASP`, and their byte and halfword
    forms, so an exhaustive match on it needs their arms. The JSON codec and schema take them
    (`docs/ASM-aarch64.md`, "JSON on AArch64"); the encoder refuses them ("not supported yet
    (milestone 20)"), so the checker does, until step 20.5.
  - `MachineData` has the fields `excl` (the exclusive monitor) and `unknownMem`: its anonymous
    constructor takes seven fields.
  - `Clobbers` has a field `excl` (default `false`): whether a fragment may change the
    exclusive monitor. `Clobbers.Agree c s s'` has the conjunct `c.excl = false → s'.excl =
    s.excl`, after the NZCV one, so its anonymous constructor takes six components;
    `Clobbers.Sub` and `AgreeOn` have the matching conjunct, and `∪` and `disjoint` take `excl`
    into account. No fragment of this repository declares `excl`, so every contract keeps the
    monitor unchanged: the frame's `Moved`, `RegsOut`, `EnterOut` and `LeaveOut` carry
    `s'.excl = s.excl`, and `Block.agree_xregs` takes the premise `s'.excl = s.excl`.
    `Frame.concat` accumulates `excl` (and every flag) with `∪`: `concat_clobbers` says
    `(concat l).clobbers = l.foldr (fun f c => f.clobbers ∪ c) {}`. The TLS descriptor
    resolver's `tlsDescClobbers` declares `excl`, since a callee may clear the monitor.
  - `Link.Keeps rs s s'` is `({ xregs := rs, nzcv := true } : Clobbers).Agree s s' ∧ memory s' =
    memory s`, so a veneer's arrival keeps the monitor too; read it with `Keeps.xreg`, `Keeps.sp`
    and `Keeps.dmem`, not by position.
  - Memory is two maps, the known bytes `dmem` and the UNKNOWN ones `unknownMem`. `memory s =
    (s.dmem, s.unknownMem)` (`AArch64Asm.Clobbers`) is the memory view, and every "memory
    unchanged" statement says `memory s' = memory s`: `Result`, `RegsOut`, `Moved`, `LeaveOut`,
    `LeavePreservesMem`, `LeaveContract`, `FunctionContract`'s preservation premise, the Block
    and `Jump.table` specs, and `Feasibility.Frame.SameResults`. `dmem_of_memory` gives the
    known bytes.
  - Memory is framed in two halves. The known bytes are framed by separation (a contract's
    frame `R`); the UNKNOWN bytes, which separation over `dmem` cannot see, by the clobber set:
    `Clobbers` has a field `unknown` (default `false`), and `Agree` the conjunct
    `c.unknown = false → s'.unknownMem = s.unknownMem` after the monitor's, so its anonymous
    constructor takes seven components (`Sub`, `AgreeOn`, `∪` and `disjoint` follow). No fragment
    declares `unknown`, so every fragment contract (the Block copies and sets, `EnterContract`,
    `LeaveContract`, `StartContract`, `FrameStartContract`, `Jump.table`, the builtins) keeps every
    UNKNOWN byte. `EnterOut` and `rest_run`'s continuation carry `unknownMem`, and
    `Block.agree_xregs` takes the premise `s'.unknownMem = s.unknownMem`.
  - `TlsDescEntry` and `TlsDescRet` have `MemApart` (no byte both known and UNKNOWN).
    `tlsDescClobbers` declares `unknown`, and `TlsDescRet` bounds it: outside `Lp` the UNKNOWN
    bytes, and outside `Lp` and the `n` bytes below the entry `sp` (`InReserve`) the known bytes,
    are as at entry.
  - `Aligned.KeepsSp` has a lemma for each new effect (`exclusivePass`, `storeExclusive`,
    `atomic`, `cas`, `casp`, …); the new instructions never write `sp`.
- **The atomic forms (milestone 20, step 20.5).** Breaking, with no compatibility path:
  - `AArch64Asm.Feature` has `lse` (FEAT_LSE) and `rcpc` (FEAT_LRCPC) besides `pauth`, so an
    exhaustive match on it needs their arms; `Feature.all` lists the three, in the order
    `print` writes their `.arch_extension` directives (`archExtensions`). `--features=` takes
    `pauth`, `lse` and `rcpc`.
  - The encoder encodes `dmb`, `clrex`, the load-acquires and store-releases, the exclusives,
    FEAT_LSE's atomics and compare and swaps and `ldapr` (`AArch64Asm.Encode.Atomic`), and the
    decoder decodes them (`AArch64Asm.Decode.Atomic`); `encodeOp_inverse` covers them
    (`AArch64Asm.Decode.Inverse.Atomic`). `checkInstr` refuses the FEAT_LSE forms without
    `lse` and `ldapr` without `rcpc` (`featureDisabled`).
  - `EncodeError` has `statusOverlap` (a store-exclusive's status register that is a stored
    register or a non-`sp` base, CONSTRAINED UNPREDICTABLE); an exclusive pair load into one
    register is `pairOverlap`, and a `casp` whose registers are not two even-numbered pairs is
    `invalidOperands`.
- **The AArch64 atomic blocks' writes, over raw effects (milestone 20, step 20.22).** Additive:
  no existing statement changes.
  - New, generic: `VerifiedAsm.Writes`. `Path` is a resolution of an effect tree with the nodes
    it passes; `required` lists its write requirements and `performed` the writes it performs
    (a write requirement with no later branch or overlapping write requirement, and no earlier
    `exclusive_pass false`; an empty span overlaps nothing). `ReachW` is `Reach` with the
    performed writes so far, with Floyd induction (`ReachW.induct`).
  - New: `AArch64Asm.Atomic.RawStep` (each atomic line's raw paths, and conversely that each
    listed branch exists: `stxW_paths`, `stxp_paths`, `casW_paths`, `caspIns_paths`, and the
    store, `stp` and LSE paths), `Analysis` (the write
    matrices `matrix`/`matrix16` and a shape analyzer), `EffectsCheck` (by `decide +kernel`, the
    analyzer meets the matrix on every roster row, both ways, and every row meets its register
    side conditions), `Lines` (the line invariant and each line's soundness), `Macros` (the three
    value-correlated sequences) and `Effects` (`analyze_sound`, and the block theorems).
  - `block_prefix`: on every logged prefix of a valid request's run from its entry under
    `RowPre`, every performed write and every write the next step's raw paths require is in the
    object or the slot (`Allowed`), the state agrees with the entry outside the clobbers, and
    outside the object and the slot (`MemFrame`). `block_exits`: at the end, the performed
    writes, by role and in order, the monitor, and `Res` and Z where stated, are one of the
    row's matrix exits (`AExit.Holds`).
  - New: `AArch64Asm.Link.Effects`. Every step of the TLS sequences and of a libatomic call's
    setup and `bl`, unlinked or linked, makes no write requirement and keeps memory and the
    monitor (`tlsAddrSeq_step`, `libCall_step`, `libCallLinked_step`); `tlsDesc_frame` projects
    `TlsDescRet`'s frame to the descriptor sequence's end; `VeneerW` is the write-free veneer
    premise, and `VeneerW.refl` proves it for a direct call. Across libatomic, when the caller
    frames by equality (`F = Eq m ⋆ F'`), the bytes of `m` are back at the block's end as before
    the setup (`LibBack.eq_frame`, `LibBack.eq_frame_cas`).
  - The exact write counts and orders are results of Kraken's sequential model; the span claims
    are what carries to hardware (`docs/ASM-aarch64.md`, "Note for step 20.22 (the write
    matrix, proved)").
  - Tests: `tests/A64AtomicEffectsTests.lean`, the analyzer's and the register check's mutants
    rejected, an empty span overlapping nothing, and the block theorems and the equality-frame
    projection applied.
  - Which choice leads to which exit: `AArch64Asm.Atomic.Branches`. Every exit and tail claim
    is for a run that reaches the end. From a mid-block state the analyzer's invariant holds
    along the rest of the run (`analyze_from`, for a step-closed set; `tail_exit`).
    `closed_step`, `skip`, `inv_step` and `Inv.exit` take `StepClosed` (`Closed` without the
    entry; `closed_steps` gives it from `Closed`). New kernel checks in `EffectsCheck`
    (`rosterLseCasOk_eq`, `roster16LseCasOk_eq`, `rosterWeakOk_eq`, `roster16LoadOk_eq`) give
    the sets. The Boolean checks `lseCasOk` and `weakSpuriousOk` require that a certificate
    state reaches the branching instruction (abstract reachability) and that it is the shape's
    only one of its kind, which `lseCas_unique` and `weakCas_unique` export. `EndsAt` also
    requires an abstract end among the explored states, so no outcome whose abstract
    continuations all loop passes. This is not concrete termination: the analyzer forgets
    comparison results, so a suffix whose concrete runs all loop can still pass, and nothing is
    said of such a run.
    - `lseCas_prefix`: every logged prefix of an `lse` compare-exchange's run, narrow or
      16-byte, that ends at its compare-and-swap has written nothing. `lseCas_outcome` and
      `lseCas_mismatch`: for a run that goes on to reach the end, that step's raw path decides
      the exit (a match writes the object only; a mismatch writes the object under write-back
      and nothing without, then exactly the slot). The exit's monitor, the entry's, is Kraken's
      model only: Arm permits a mismatching `cas` or `casp` read to clear a reservation held at
      entry, and the hardware claim is #178's over-approximation relation.
    - `weakCas_prefix`: a run of the narrow weak compare-exchange without `lse` writes nothing
      before its store-exclusive (a mismatch's `cmp; b.ne` bypasses it). `weakCas_spurious`:
      when that step fails, under either `Access` choice, it writes nothing, and for a run that
      goes on to reach the end the rest writes only the slot and the exit is the spurious one;
      by the contract, in Kraken's sequential model, the object and the slot both end holding
      the object's entry value, so when that is the expected value the slot's bytes are as at
      entry (on hardware another PE may store to the object between the `ldxr` and the `stxr`).
    - `load16Lse_nil_iff`: a run of the single-`casp` load that reaches the end is its one
      step, and it writes nothing exactly on the mismatch without write-back, and otherwise the
      object once.
    - The macro lemmas for the compare-exchange heads now also say which outcome a step reaches.
      Tests: the new checks' mutants rejected (a dead compare-and-swap or store-exclusive before
      the real one, the only one branched over, and an outcome with no abstract exit among
      them); suffixes that loop concretely but exit abstractly shown accepted, for the `lse`
      mismatches and the weak failure tail; and the corollaries applied.
- **The AArch64 atomic blocks' bytes (milestone 20, step 20.20a, A4).** Additive: no existing
  statement changes.
  - New: `AArch64Asm.Atomic.Bytes`, on the pattern of `Link/Tls.lean`'s image premise. The block
    sits at index `i` of an arbitrary link unit `W` whose bytes `img` match it
    (`ImageMatchL`: `ImageMatch` with label directives) and whose symbol map resolves the
    block's labels to their places under the branch relocation kinds (`LabelsAt`,
    `BranchResolves`). Then `W` holds the block decoded (`block_resolved`; `normDir_prog`:
    every non-branch directive of every block is its own normal form), the block's labels have
    their places as addresses (`block_labels`), and its branches carry the displacements to
    them (`block_branch`). In an AArch64 layout (`Link.A64Layout`), a terminating
    specification or `Verified` contract the block meets holds of the decoded image in its
    unit, linked against any resolver (`block_runs`, `block_runs_verified`), at the AArch64
    layout the image's place induces on the block (`Progressing` contracts: A4b part 2).
  - Tests: `tests/A64AtomicBytesTests.lean`, the premises met on a baseline exchange and a
    fence, and the 8-byte and misaligned layouts refused.
  - New, generic: `IsNormal`, `inducedWF`, `labels_induced`, `interp_normal`,
    `eventually_transfer`, `runs_normal` and `runs_unit` (a run of a resolver-free program is
    one of its decoded image).
- **The AArch64 atomics roster and shape table (milestone 20, step 20.20a, first part).**
  Additive: no existing statement changes.
  - New: `AArch64Asm.Atomic.Roster`, the legal requests as a finite roster of keys (942 narrow
    keys on `baseline`, `rcpc` and `lse`, 154 16-byte keys on `baseline` and `lse`), C11
    legality written independently (`C11.legal`, tied to `ordersOk` by `legal_keyOf`), path
    projection (`prog_project`, `rosterPath`, `keyOf`), and the bridge to `inlineBlock`:
    `roster_accepted` (a witness with each key is accepted) and `accepted_mem` (an accepted
    request's key is in the roster, with the same code).
  - New: `AArch64Asm.Atomic.Mapping`, the mapping as an independent table of whole-instruction
    templates (`armShape`, `armShape16`), printed by `render`. Proved for every register and
    label: selection (`shape_eq`, `shape16_eq`, `prog_eq`); `nand_loop`, `fence_domain`,
    `lse_dst_real`; every roster row equals an independent specification of its complete
    instruction sequence, written from the Arm mapping without the table's helpers, with each
    access's role (`spec_eq`, `spec`, `spec16`), from which `sc_load_ldar`, `acq_rel_bits`,
    `plain_pairs` and `guess_loops` follow; the checker accepts a valid block exactly when it allows its shape's features (`checks_iff`, `accepted_checks`) and the first feature
    instruction's byte offset is the shape's (`firstFeatureByte_eq`); `roles_eq` and
    `clobbers_eq` (as sets of registers).
  - Tests: `tests/A64AtomicRouteTests.lean`, the selection fixtures.
- **Architecture parity for the atomics and thread-local storage (milestone 20, step 20.24).**
  Additive: no proved statement changes.
  - `tests/parity.txt` gains 324 rows (425 in all; 51 new `differs:` rows, 170 AArch64-only
    and 79 x86-64-only): the cells, ghosts and named postconditions, the checked constructors,
    their acceptance characterisations and the accepted blocks' and calls' accessors, the
    `Verified` and `Progressing` values and the code contracts behind them, the libatomic
    requests, calls, call-boundary theorems, callee contracts and their link-boundary
    predicates (`PadOk`, `WideSpan`, `LibCall.unit`), and the rest of `Tls.*` with the dynamic
    models' contracts, the linked and aligned runs and the call predicates. Every public name
    of the atomic and TLS modules of either umbrella without a row is in a stated exclusion
    category: proof steps, code builders, equations, symbol and label facts, bit-vector
    lemmas, structure fields (recorded by their `ctor` line), refusal corollaries of a listed
    `_isOk_iff`, samples. The recorded differences
    include the success flag's width (x86-64's low byte, AArch64's whole register),
    zero-extension (`mergeLow` against `setWidth 64`), x86-64's opt-in inline 16-byte blocks
    (`inline16`) against AArch64's always-inline ones, the 16-byte store's result,
    `LibSpec.sizeOk` (AArch64 alone refuses `n = 0` and the inline sizes), the argument-alias
    rules (`SetupOk`), AArch64's scratch `tmp`, x86-64's dynamic result in `%rax` whatever
    `dst`, the initial-exec flags clobber (x86-64 only), and `Tls.model` under `pic`
    (`Tls.model_pic`). Rows whose signatures agree but whose values differ carry a comment:
    `LibSpec.shapeOk` (a buffer below `sp`, a displacement of `2^31`), `LibCall.call`,
    `Link.GenericPre` and `Tls.Access.clobbers`.
  - `scripts/Parity.lean` prints each signature on one line: the breaks the formatter forces
    in a statement's `have` and `let` bindings become spaces, and the rest is rendered at a
    width it always fits. It refuses a declaration if a name it would print has a component
    with a line break (checked on the names before printing and on the printed text), or if
    an auto-parameter's tactic does not print on one line by itself (a tactic's layout is
    part of its meaning). Its header states what this guarantees (two declarations printed
    differently never share lines) and what it does not (the lines do not determine the
    declaration). `scripts/check-parity.py --self-test` checks the refusals.
  - `tests/ModuleUse.lean` checks each recorded difference on both architectures, among them
    x86-64's default 16-byte libatomic call and the `pic` accesses (`__tls_get_addr`, the
    descriptor call); `tests/ParityShape.lean`'s consumer takes the libatomic constructor, the
    call it should emit and the TLS address function, and builds a libatomic compare-exchange
    (checking the emitted call) and a local-exec access with one source text for both
    (`docs/ASM.md`, "Architecture parity").
- **Architecture parity for the raw-effect writes (milestone 20, step 20.24, part 2).** Additive:
  no proved statement changes.
  - `tests/parity.txt` gains 87 rows (512 in all), every one AArch64-only: x86-64 exports none of
    step 20.22's names, and has no raw-effect write analysis (its atomic contracts are `Verified`
    values whose posts give the final memory by separation; its calls push the return address).
    The rows: the core's `VerifiedAsm.Writes` (33), the blocks' write claims `block_prefix` and
    `block_exits` with the context, precondition and write matrices they name (25), the
    branch corollaries (`lseCas_outcome`, `weakCas_spurious`, `load16Lse_nil_iff` …) with the
    per-instruction existence lemmas (16), and `Link.Effects`'s quiet steps, `tlsDesc_frame`,
    `VeneerW` and `LibBack.eq_frame` (13). Every other public name of `Atomic.Effects`,
    `EffectsCheck`, `Branches`, `RawStep`, `Analysis`, `Lines`, `Macros`, `Link.Effects` and
    `VerifiedAsm.Writes` is in a stated exclusion category: proof steps, AArch64's proof modules
    (now with `RawStep`, `Analysis`, `Lines`, `Macros` and `EffectsCheck`), byte lemmas,
    instances.
  - `scripts/check-parity.py` takes a `core` row marked `only ARCH`, for a core module only one
    umbrella imports (`VerifiedAsm.Writes`); a `core` row must name a `VerifiedAsm.*`
    declaration of a `VerifiedAsm.*` module. The parser refuses a repeated `only`, `differs:`,
    `type` or `value` line. `--self-test` injects each of these faults.
  - `tests/ModuleUse.lean` decides the recorded spurious-failure difference on the exits' flags
    alone: a failure after a match (`Res` 0, Z set) is an exit of a narrow compare-exchange's
    write matrix exactly when the request is weak and off `lse` (every path, width and pair of
    orders), and of no 16-byte one.
- **The framed acceptance proof (milestone 20, step 20.14c).** Additive: no proved statement
  changes; `functionP_correct`'s statement is unchanged.
  - New: `EnterKeeps` (the entry's thread pointer and UNKNOWN bytes, kept by the prologue) and
    `FunctionContractPK` (`AArch64Asm.Frame.Trace`), `FunctionContractP` with the body premise
    asked only from body starts in `EnterKeeps`; `functionPK_correct` (`Proof.FunctionP`), from
    which `functionP_correct` now follows.
  - Tests: `tests/A64FunctionProgressingTests.lean`, a recursive framed function with a `bl`
    to itself, a local-exec TLS access and a `fetch_add` retry block, proved at every depth
    over raw runs (`rec_correct`).
- **The AArch64 atomics route (milestone 20, step 20.20a, every inline block).** Additive: no
  existing statement changes.
  - New: `AArch64Asm.Atomic.Route`. The named specifications (`InlineSpec.named`, `NamedSpec`),
    narrow and 16-byte; `BlockContract`, with `InlineBlock.contract`, the one contract of every
    accepted block, `Verified` or `Progressing`, on the block's fragment with the named
    precondition and postcondition (and, if `Progressing`, the default stop and no resolver
    requirement); `kindTable`, `kindTable16` and `kindOf` with `contract_kind`,
    `kind_backEdge`, `kind16_backEdge` (the kind and the back edge differ exactly on the
    16-byte guess rows, `Key16.guess`) and `contract_backEdge`; `contract_prog`,
    `contract_roles` and `contract_clobbers` from the shape table; `pre_sat` with `holds_sat`,
    `holdsX_sat` and `casHolds_sat` at every width; and the libatomic route `libRoute`, with
    `LibSpec.Ghost`, `Lengths`, `Before`, `Ready`, `Callee` and `After`.
  - Tests: `tests/A64AtomicRouteTests.lean` (the kinds and the contracts' preconditions on
    concrete blocks, two of 16 bytes) and `tests/A64LibAtomicTests.lean` (`route_nv`).
- **The byte bridges' premises from a checked program (milestone 20, step 20.20a, A4b).**
  Additive: no existing statement changes. The structural checker's label scan is a fold
  (`Check.labelDefs`, `labelStep`), with the same errors at the same positions.
  - New: `AArch64Asm.Layout.Facts`, what the section layout computes (`offset_succ`,
    `offset_zero` with `entryStart`, `labels_of_fresh`, `end_le_size`); `labelDefs_nodup` and
    `Program.label_unique` (a checked program defines each label once).
  - New: `AArch64Asm.Link.Image`, the modelled image `image S P` (indexed by the address's
    offset modulo `2 ^ 64`, so a unit placed across the signed boundary is covered) and the
    decoded unit `decoded S P`, with `imageMatch_decoded`, `tls_imageMatch_decoded`,
    `ImageMatch.of_agree`, `address_linked_correct_decoded` and
    `generalDynamic_linked_runs_decoded`.
  - New: `AArch64Asm.Link.Checked`, the link unit of a checked section entry (`sectionUnit`,
    laid out from the entry's start `entryOffset`; `sectionWF`, `a64_unit`,
    `CheckedProgram.label_at`), the entry's code (`packUnit`: the directives that emit bytes;
    `packWF`, `a64_pack`, `pack_access`), and on it `address_linked_correct_checked`,
    `generalDynamic_linked_runs_checked` and `tls_imageMatch_checked` (every base), for an
    access located by address (`AccessAt`), so items that emit no bytes, such as a comment, may
    lie between its instructions.
  - **Scope.** These theorems are about the modelled link (`LinkModel`), unrelaxed, not GNU
    `ld`'s output, which can rewrite the TLS sequences (docs/ASM-aarch64.md, "Thread-local
    access"). The model's agreement with `ld`'s output is not proved, and no test checks it
    directly: the TLS harness (`tests/aarch64/tls/check_tls.py link`, which expects the sequences
    kept or relaxed as its fixture matrix's executables relax them) and the link oracle are
    independent oracles of `ld`'s output. The ELF-facing forms, `address_linked_correct_agree`
    and `generalDynamic_linked_runs_agree`, take it as a premise: the linked image's words at the
    access are the modelled image's. The linked unit has its own directives and access index,
    related to the source items by address.
- **The atomic blocks in a checked program (milestone 20, step 20.20a, A4b part 2).**
  Additive: no existing statement changes (`eventually_transfer` and `runs_unit` are reproved
  through the new `eff_transfer` and `unit_normal`).
  - New in `AArch64Asm.Atomic.Bytes`: the `Progressing` bridge. `eff_transfer` (equal effect
    trees at each address of a normal image), `eff_normal`, `guarantee_normal`,
    `progressing_unit`, and `block_runs_progressing`: a `Progressing` contract whose code is the
    block's (`exchangeP`, `fetchOpP`, `compareExchangeP`) holds of the decoded image's raw runs
    from the block's place, for every resolver meeting its requirement.
  - New: `AArch64Asm.Atomic.Checked`, the contracts by address. `runs_byAddr` and
    `progressing_byAddr` run block code at its own layout from its address `A` (`blockPc`), on
    its normal form there (`normAt`, `normal_at`), and lift it into any unit holding its
    instructions at their addresses (`embeds_byAddr`: in any order, among anything that emits no
    bytes, with none of the block's labels); an empty block runs from `A` to `A`. On a checked
    program: the location `BlockAt c si sec off blk` (each directive at offset
    `off + sizeTo blk j`, byte-free metadata (`isMeta`) allowed among the items,
    `BlockAt.of_items`), the checked program's symbol map (`CheckedProgram.labelAddr`,
    `CheckedProgram.symMap`, `CheckedProgram.linkModel_symMap`), the encoder on block code
    (`BlockDir`, `blockDir_prog`, `encode_branch`, `length_prog`, `labels_prog`, `BlockCode`),
    the branch range from the block's own size with the relocation's value modulo `2 ^ 64`
    (`bmod_sub_addr`, `resolve_block`), and the block's instructions in the entry's code
    (`word_block`, `decoded_words`, `checked_words`). Theorems: `block_runs_checked`,
    `block_runs_verified_checked`, `block_runs_progressing_checked` on the entry's decoded code
    (`Link.packUnit`; premises left: the location and a 4-aligned base), and the ELF-facing
    `block_runs_agree`, `block_runs_verified_agree`, `block_runs_progressing_agree` on any unit
    holding the decode of the linked words at the block's instructions' addresses, labels or not
    (from linked-word agreement, `agree_words`).
  - **Scope.** The modelled link, as for A4b's TLS theorems; the `_agree` forms take the
    agreement of `ld`'s output at the block's instructions as a premise, which no theorem or
    test checks directly. The conclusions are Kraken runs over the image's words, not hardware
    runs: using them for a process still needs #178's platform assumptions, execute and data
    permissions among them, and `Run.FinFail` stays a premise of each invocation of a
    `Progressing` contract.
  - Tests: `tests/A64AtomicCheckedTests.lean`, a checked program with a baseline exchange retry
    loop and an LSE `swpal`, and the same with a comment between the loop's `ldxr` and `stxr`:
    the `Progressing` and `Verified` theorems applied at every 4-aligned base, the
    `Progressing` `_agree` theorem concluding its guarantee at the modelled link and on the five
    linked words decoded with no label, and the modelled words (the bytes `as` assembles) at
    `0x400000` and across the signed boundary, the comment taking no bytes.
- **The frame code's states (milestone 20, step 20.14d).** Additive: no proved statement
  changes.
  - `FnSegments` is now `FnSegmentsBy` (`AArch64Asm.Frame.Trace`) at `ProState` and
    `EpiState`: the same proposition, by definition, with the per-state predicates of the
    prologue and the epilogue as parameters.
  - New: the prologue's and the epilogue's ghosts, one op per instruction (`ProOp`, `ProGhost`,
    `proGhost`, `EpiOp`, `EpiGhost`, `epiGhost`, `reloadedRegs`), and each state's description,
    `ProAt` and `EpiAt` (`AArch64Asm.Frame.States`), with `ProStateAt`, `EpiStateAt` and
    `FnStates`, the trace decomposition with each state's description.
  - New proofs: the frame code's instructions as determined steps (`Proof.StateSteps`);
    `enter_states` (`Proof.EnterStates`: every state of every raw prefix of a prologue is at its
    index `k`, aligned, in `ProAt k`) with `ProAt.saved`, `ProAt.reserve` and `ProAt.sp_bounds`;
    `leave_states` (`Proof.LeaveStates`: the same for an epilogue and its `ret`, in `EpiAt k` or
    the return) with `EpiAt.frameMem`, `EpiAt.unwindCells`, `EpiAt.sp_bounds`, `EpiAt.leaveOut`
    and `EpiAt.atRet`; and `FnSegments.states` (`Proof.FnStates`), from `FnSegments` to
    `FnStates`.
- **The trace-level frame contracts (milestone 20, step 20.14b).** Additive: no existing
  statement changes.
  - New: AArch64's frame contracts over raw runs, for bodies and callees that retry (the
    veneer phase stays total) (`AArch64Asm.Frame.Trace`): `CalleeContractP`, `EntersValidCalleeP`, `BodyInvP`, `CallRuleP`
    (with `CallSegInv`, `CalleeSegInv`, `CalleeAt`, `CallEntry`, `callSeqLen`, `callChain`, `CallRoute`,
    `CallRouted`, `EntryFrom`, `CallBack`, `CallTrace`), `ReturnsOnce`,
    `ProState`, `EpiState`, `FnSegInv`, `FnSegments` and `FunctionContractP`. They are proved by
    `callRuleP_correct` and `functionP_correct` (`AArch64Asm.Frame.Proof.CallP`,
    `Proof.FunctionP`, `Proof.Falls`), with `ReturnsOnce.of_frame`,
    `EntersValidCalleeP.of_bl`/`of_blr`, `callSeq_chain`, `CalleeContractP.routed`, `CallRouted.of_step`,
    `Reach.falls_count`, and the adapters `CalleeContract.toP`,
    `EntersValidCallee.toP` and `BodyInv.toP`.
  - New in the core: `VerifiedAsm.Segments` (splitting raw prefixes at first stops and chains
    of determined steps by count, continuing from the final state reached, changing a
    guarantee's stop, `Run.failsOn`, `Live.of_cover`, `Guarantee.total`).
- **Raw traces and `Progressing` fragments (milestone 20, step 20.14a).** Breaking, with no
  compatibility path:
  - `Always`, `Always.mono`, `Always.trans` and `Always.init` move from `AArch64Asm`
    (`Frame/Spec.lean`) to the core, `VerifiedAsm` (`Guarded.lean`), unchanged. Every statement
    that named `AArch64Asm.Always` now names `VerifiedAsm.Always`: `aligned_run_all`,
    `Always.alignedStep`, `Frame.CalleeContract`, `Frame.CalleeContract.of_eq`,
    `Frame.EntersValidCallee`, `Frame.CallRule`, `Frame.CallRule.cells`,
    `Frame.FunctionContract`, `Frame.bodyInv_of_staysOut`, `Frame.Always.toAligned`,
    `AlignedVeneerAvoiding.always`, `AlwaysRun` and `callSeq_always`.
  - New: the core's `EffectMachine`, raw runs, `Safe`/`Live`, failure budgets and `Progressing`
    (`VerifiedAsm.Effect`, `Budget`, `Progressing`; `docs/ASM.md`, "Verified fragments"). Both
    machines have an `effectMachine` instance. On AArch64 the frame code is available over the
    raw machine, with `SpAligned` as the invariant (`Frame.ofAligned`, `enterProgressing`,
    `leaveProgressing`, `leaveRet`; `AArch64Asm.Frame.Proof.Progressing`).
- **The atomic proof infrastructure (milestone 20, step 20.14).** New, with no breaking change:
  - `AArch64Asm.Step` steps the atomic instructions of step 20.5 and the data processing the
    atomic blocks use, with the premises `Aligned`, `Known` and `Reserved` and the
    store-exclusive's two results `passSt` and `failSt`.
  - `AArch64Asm.Atomic.Cell` (cells) and `AArch64Asm.Atomic.Retry` (the retry loops: `Seg`,
    `SegStep`, `retry_eventually`, `store_sees_reservation`); the core's budget transport
    (`VerifiedAsm.DownClosed`, `AllB_anti`, `Always.budget_anti`, `Always.budget_at`,
    `Always.budget_at_all`).
  - Tests: `tests/A64AtomicStepTests.lean` (an exclusive retry loop proved `Progressing`, with a
    seed meeting its precondition) and `tests/A64Directed.lean` (directed runs).
- **The narrow retry loops' contracts (milestone 20, step 20.17).** New, with no breaking change:
  - `AArch64Asm.Atomic.Loop`: `exchangeP`, `fetchOpP` (nand on every path) and
    `compareExchangeP` (strong), `Progressing` fragments with the rely `FinFail`. They take
    `InlineSpec.Valid` and are tied to `inlineBlock` by `exchangeP_eq_ok`, `fetchOpP_eq_ok` and
    `compareExchangeP_eq_ok` (`docs/ASM-aarch64.md`, "Atomic proofs").
  - Tests: `tests/A64AtomicLoopTests.lean` (directed runs of every accepted loop request, and
    each contract applied at a seed meeting its precondition).
- **The premise-free inline atomic contracts (milestone 20, step 20.16).** New, with no breaking
  change:
  - `AArch64Asm.Atomic.CodeStep`: the width-indexed step equations of 20.15's builders, the
    shared ghosts (`CellG`, `CasG`), the preconditions and postconditions, and `CasResult` and
    `CasResultWeak`. `InlineBlock.toFragment`. `Clobbers.Agree.setXReg`, `status`, `excl` and
    `dmem` are now in `AArch64Asm.Clobbers`. Formerly `setXReg` and `status` were in
    `Jump/Table.lean`, with the same statements.
  - `AArch64Asm.Atomic.Spec`: `loadV`, `storeV`, `fenceV`, `exchangeV`, `fetchOpV`, `casV` and
    `casWeakV`, `Verified`, each tied to `inlineBlock` (`*_eq_ok`). See `docs/ASM-aarch64.md`,
    "The inline blocks' contracts".
  - Tests: `tests/A64AtomicSpecTests.lean`.
- **The 16-byte atomic blocks' contracts (milestone 20, step 20.18).** New, with one change to
  step 20.17's vocabulary:
  - `AArch64Asm.Atomic.Loop`: `ObjFrame`, `LoopInv`, `CellHead` and `CasInv` take a `MemWidth`;
    `LoopExit` (over a head predicate and the success predicate) replaces `CasExit`; new
    `CellAt`. The narrow contracts are unchanged.
  - `AArch64Asm.Step`: `adds_c`, beside `subs_c`.
  - `AArch64Asm.Atomic.WideStep`: the pair-level step equations (`ldxp`, `ldp`, `stp`, `casp`,
    the pair moves, compare, `csel` and 128-bit operations, the budgeted `stxp`) and `pval`.
  - `AArch64Asm.Atomic.Wide`: `load16P`, `store16P`, `exchange16P`, `fetchOp16P` and
    `compareExchange16P` (without `lse`, `Progressing` with the rely `FinFail`) and `load16V`,
    `store16V`, `exchange16V`, `fetchOp16V` and `compareExchange16V` (with `lse`, `Verified`),
    each taking `InlineSpec.Valid` and tied to `inlineBlock` by its `*_eq_ok`
    (`docs/ASM-aarch64.md`, "The 16-byte blocks' contracts", with the write matrix for 20.22).
  - Tests: `tests/A64AtomicWideTests.lean` (directed runs of every accepted 16-byte request on
    every path, code mutants each rejected, each contract applied at a seed meeting its
    precondition, and the ties).
- **The AArch64 TLS lowering proofs (milestone 20, step 20.11).** Breaking, with no compatibility
  path:
  - `LinkModel.TlsDescEntry` takes the return address (`ret`, after `arg`) and is the state at
    the resolver function's entry: `pc` the function, `x0` the descriptor, `x30` `ret`, and
    `TlsDescReady`, the state before the call (the former `TlsDescEntry`'s conjuncts, with `sp`
    16-byte aligned and the thread's TLS state well formed, `ThreadTls.Wf`, beside `Current`).
    `tlsDescRet_exists` takes the new `TlsDescEntry`.
  - `TlsDescReady` also requires the symbol's TLS binding, `LinkModel.TlsDescBinding` (a module,
    an offset in its block, and one instance for every definition in that module), and the
    resolver function `fn` 4-aligned. New `tlsDescRet_of_entry`: every entry state has a return
    `TlsDescRet` allows.
  - `TlsDescEntry` also requires the return address `ret` 4-aligned (after `x30 = ret`), so every
    return `TlsDescRet` allows is aligned (`TlsDescRet.pc_aligned`). `generalDynamic_runs` and
    `generalDynamic_runs_aligned` take the unit's instructions 4-aligned (`hal`, after `hk`;
    `generalDynamic_runs_ret` takes the return address's alignment itself), and the linked
    theorems get it from `A64Layout`.
  - The linked image premise on the image's bytes: `ImageMatch S img W i c` (each instruction's
    fragment resolves at its place, to the image's word `imageWord img` there, and `W` holds its
    decode). It gives `Resolved` (`ImageMatch.resolved`) and `resolved_of_relocs`'s premise
    (`ImageMatch.decoded`). The public forms, `address_linked_correct_of_image` and
    `generalDynamic_linked_runs_of_image`, take it and no relocation facts.
  - New `AArch64Asm.Link.Tls`: `localExec`, `initialExec` (linked fragments),
    `generalDynamic_runs`, `address_static_correct`, `address_generalDynamic`, and on the linked
    image `Resolved`, `LinkModel.symMap`, `address_linked_correct`,
    `generalDynamic_linked_runs` (both in the AArch64 layout, `A64Layout`), and from the range
    theorem's per-fixup premises `resolved_of_relocs`, `address_linked_correct_of_relocs` and
    `generalDynamic_linked_runs_of_relocs`.

- **x86-64 static TLS as linked fragments (milestone 20, step 20.11b)** (new names, nothing to
  change downstream): `X86Asm.Link.Tls` has `localExec` and `initialExec`, the static sequences
  as `Linked ThreadTls` values whose requirement is agreement with the model's resolver on their
  references (`AgreesOn`; `localExec_req`, `initialExec_req`), with `StaticPost`,
  `staticAccess`, `address_static_linked`, the well-formed sample `sampleStaticModel`
  (`sampleStaticModel_wf`) and `sample_static_hyps`, as on AArch64. The
  `Runs M.resolver` theorems (`localExec_runs`, `initialExec_runs`, `tlsAddr_static_correct`,
  `address_static_correct`) are unchanged. `X86Asm.Link.Tls` now imports `X86Asm.Linked`
  publicly.

- **The AArch64 TLS checker rules and the driver's notes (milestone 20, step 20.9).** Breaking,
  with no compatibility path:
  - `VerifiedAsm.Driver.Backend.run` returns `Except Refusal Accepted`, where `Accepted` is the
    writer (`write : String → Except Refusal Output`, the old result) and the notes the driver
    prints on stderr with exit 0 (`notes`, default `[]`); `AArch64Asm.notes` is the local-exec
    note (`Interface.tprelNote`).
  - `AArch64Asm.AArch64.Ctx` splits `add`'s immediate from the load and store offsets
    (`addLo12`, `addHi12`), and `extOrImm`'s flag is `add`. `instrModRefs` includes
    `.tlsdesccall`'s symbol (as a TLS one).
  - The program checker accepts the TLS operators in their places (`AArch64.tlsIssues`) and
    `BLR_tlsdesc`, and the code-model checker refuses them outside the three sequences and the
    code models' rules (docs/ASM-aarch64.md, "Thread-local access"; each sequence a dataflow
    rule, its registers free unless the dataflow, `ld`'s rewriting or the ABI ties them, so that
    every address sequence GCC 15 and Clang 15 emit is accepted): local-exec and initial-exec
    in an executable, the descriptor sequence only under `pic` (`TlsIssue.descriptorExe`), and
    initial-exec under `pic` with `Target.iePic`, as `CodeModel.kindOk` allows.
    A descriptor for a name the unit also reaches by initial-exec is refused, and so is an
    initial-exec access whose offset the unit shows to be at least `2^32` (from `max(16, the
    section's alignment)` plus the offset, `Interface.tprelBound`). The TLS storage is checked
    referenced or not (`Interface.tlsDefErrors`): every TLS section is named `.tdata`,
    `.tdata.*`, `.tbss` or `.tbss.*` (`Interface.tlsSectionName`, the names GNU ld's default
    scripts put in the TLS segment; with the core's family flags, it is allocated, not
    mergeable, and `NOBITS` exactly when in `.tbss`), no section, TLS or not, is named
    `.tcommon` (`Interface.tcommonIssue`: the scripts fold it into `.tbss`), and every TLS
    object the program defines is within its section's contents; a referenced or exported zero-size one needs its own
    section to have TLS bytes. A global or weak definition of a name GNU ld defines itself
    (`Interface.linkerNames`: `_TLS_MODULE_BASE_`, `_DYNAMIC`, `__GNU_EH_FRAME_HDR`, and the symbols its default
    executable scripts assign unconditionally, such as `_end`, `_edata` and `__bss_start`; and
    `Interface.binaryInputName`, the `_binary_<file>_start`, `_end` and `_size` of a raw binary
    input, `-b binary`) is
    refused for every symbol, and so is a TLS reference to one, imported or not, unless the unit
    defines it locally (`Interface.linkerTlsIssue`), and a TLS reference to an import, not
    defined in the unit, of a name in the C implementation's reserved namespace
    (`Interface.reservedNamespace`: starting with `__`; the only other names ld defines, `_DYNAMIC`, `_TLS_MODULE_BASE_`, the script names and the binary-input ones, are in the tables or `binaryInputName`), in `linkerNames` or one the scripts only `PROVIDE`
    (`Interface.providedNames`). A local-exec operand takes an addend (`s+a`, `s+0`
    included), printed as Kraken prints it (step 20.4's pin has step 20.3b's printer). The sequences are found in each assembled section, its entries of
    one name concatenated (`Interface.streams`, `tlsSeqPos`), so one may span two entries (and
    no `.loc` ending an intervening entry may annotate its interior, `Interface.tlsLocErrors`);
    `Interface.tlsErrors` takes the assembled section and the item's index there. The
    local-exec note's bound for a definition in a mergeable section is `16 + A`. A GOT form, an
    initial-exec access or a descriptor access from a non-allocated section is refused
    (`Interface.entryIssue`: GNU ld creates those entries only for allocated sections).
  - `b`/`bl` to a weak definition with a nonzero addend is now refused, under every code model
    (another object's strong definition may replace it).
  - `Interface.tlsErrors` takes the unit's initial-exec names (`ieNames`).

- **AArch64 TLS relocation kinds (milestone 20, step 20.7).** Breaking, with no compatibility
  path:
  - `RelocInfo.viaGot` is replaced by `RelocInfo.targetClass : K → TargetClass` (`plain`,
    `got`, `tprel`, `gottprel`, `tlsdesc`; default `plain`), and `RelocKind.viaGot` by
    `RelocKind.targetClass`. `Fragment.hasGot` is `Fragment.hasTable`.
  - `withLink L G T I D` gives each class its table; `withGot L G` is `withLink` with empty TLS
    tables (`withGot_eq_withLink`). `Fixup.value L` and `Fragment.resolve L` refuse every class
    but `plain`, pointing to `valueWith`/`resolveWith (withLink L G T I D)`;
    `Fixup.value_eq_valueWith` and `Fragment.resolve_eq_resolveWith` take `targetClass = .plain`
    and `hasTable = false`.
  - `AArch64Asm.Decode.normalise S pc i` takes a symbol map per kind, `S : SymMap` (was
    `normalise L G pc i`: pass `withGot L G`), and `encode_resolveWith_decode` holds for every
    `S`.
  - The encoder and `checkInstr` accept the eight TLS forms (`TLSLE_ADD_TPREL_HI12` and
    `_LO12_NC`, `TLSIE_ADR_GOTTPREL_PAGE21` and `_LD64_GOTTPREL_LO12_NC`, `TLSDESC_ADR_PAGE21`,
    `_LD64_LO12`, `_ADD_LO12` and `BLR_tlsdesc`'s `TLSDESC_CALL`). The program checker still
    refuses them (`instrIssues`, and `CodeModel.kindOk`, false for every TLS kind until step
    20.8; `LinkModel.relocSym` is `none` for them).
  - Renamed and restated in `Link/Range` and `Link/Relocs`: `Fixup.value_ok`'s addend premise
    is `addendZero → addend = 0` and its alignment premise is for `plain` fixups;
    `Program.relocs_ok`'s and `instr_relocs_ok`'s alignment premise likewise;
    `CodeModel.kindOk_true` is `!direct && !targetClass.tls`, and `kindOk_of_not_direct` takes
    `targetClass.tls = false`; `encode_got_addend`, `itemFixups_got_addend` and
    `GotAddendZero` are `encode_addendZero`, `itemFixups_addendZero` and `AddendZero` (every
    kind with `addendZero`). `CheckedProgram.relocs_ok` is unchanged. x86-64 is unchanged.

- **AArch64 GOT relocation kinds (milestone 16, step 16.3).** Breaking, with no compatibility
  path (nothing has shipped): `AArch64Asm.Decode.normalise` takes the GOT slots too,
  `normalise L G pc i` (was `normalise L pc i`); for an instruction with no GOT operand `G` is
  unused. `VerifiedAsm.Encode.Fragment.resolve L` now refuses a fragment with a GOT fixup
  (`ADR_GOT_PAGE`, `LD64_GOT_LO12_NC`: `RelocInfo.viaGot`), pointing to
  `Fragment.resolveWith (withGot L G)`, and `Fixup.value L` such a fixup, pointing to
  `Fixup.valueWith (withGot L G)`; on others they are unchanged
  (`Fragment.resolve_eq_resolveWith` and `Fixup.value_eq_valueWith`, now under the hypothesis
  that there is no GOT kind). A GOT slot missing from `G` is "no GOT slot for l". `Fragment.check`, and so
  `resolve`, `resolveWith` and `relocs`, refuse a nonzero addend on a kind with
  `RelocInfo.addendZero` (the two GOT kinds). New `RelocInfo` fields `viaGot` and
  `addendZero` default to `false`. x86-64 is unchanged (its own fragments).

- **Quoted names in x86-64 instructions (issue #56, item 4).** Instructions may refer to names
  that need quotes (`"$1"(%rip)`, `$"$1"`, `call "a b"@PLT`, `je "9"`): `x86_64.printInstr`
  (`X86.printInstr`) quotes every label that is not plain before Kraken prints it (plain names
  print as before, so existing output is unchanged). Refused, with new or narrowed errors: a
  name ending in `\` in an instruction (`ErrorKind.backslashNameInInstr`, new; `as` misreads
  it), and under a modifier, in instructions and data words, a name with `,` or `;`
  (`quotedNameUnderModifier`, which no longer refuses other quoted names on x86-64). The core
  rule is per architecture: `Arch.quotesInstrNames` (default `false`, which keeps
  `quotedNameInInstr` and the old modifier rule, as for AArch64). The AT&T parser reads quoted
  names (`Att.Tok.quoted`). Checked with GNU `as` 2.41 and 2.46 (`docs/ASM-x86_64.md`), and by
  the data oracle's `quotedinstr`/`quotednames` fixtures and the `quoted_names.json` case.

- **Every library module is a `module` file (issue #31).** The public entry modules
  (`X86Asm.Interface`, `X86Asm.Check`, `X86Asm.Encode.*`, `X86Asm.Decode.*`, `X86Asm.Link.*`,
  `X86Asm.Elf.Object`, the rest of `X86Asm`, their `VerifiedAsm` counterparts) and the root
  modules `VerifiedAsm`, `X86Asm` and `AArch64Asm` are now `module` files, so a consumer using
  the module system can `public import` them; non-module consumers import them as before.
  Every definition's body is exposed (`@[expose] public section`), so `rfl`, `decide` and
  `simp [f]` unfold them downstream as before, `check` and `emit` included. To allow that,
  `CheckedProgram`'s constructor is now public: its proof field `valid` (the checkers found
  nothing) is what stops anyone forging one. `X86Asm.Encode.addSym` (a helper of `Lin.add`)
  and `X86Asm.Cli.parseFeatures` and `goInline` (`parseInline`'s helpers) are no longer
  private. Two limits come from Lean's module system at this toolchain, not from this
  library: the bodies of derived `Repr` and `Hashable` instances are not exposed (derived
  `DecidableEq` is: `decide` on instruction equality works downstream; the derived `BEq` of
  `Call.CType` does not reduce by `decide` with or without the module system), and
  neither are some core `String` functions (`String.startsWith`), so `parseInline` on real
  arguments does not reduce. The `ModuleUse` test library imports every entry module from a
  `module` and unfolds the encoder, the checker, `check` and `emit`, `parseInline`, and
  derived `DecidableEq` on Kraken's instructions and the encoder's types. Against `af3b757`: every theorem statement is
  unchanged (`lake exe statements`, hash for hash; five `X86Asm.Link` files raise two
  `Init` instances locally so that `⋆`'s `EquivBEq`/`LawfulBEq (BitVec 64)` arguments are
  elaborated as before), the axiom audit reports 0 problems with the same declarations apart
  from 36 more generated auxiliaries in the libraries (matchers and `_proof_n` lemmas, which
  the module system does not share between private and public bodies), and the golden
  corpus is byte-identical.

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
  package `hardwarefloat` from `https://github.com/kim-em/lean-hardware-float`, now at
  `cc7213acf` (the value-type API; `030807f8b`, its `v4.38.0-rc1` tag, before that;
  `1863eea3c`, its `v4.37.0` tag, before the rc1 bump;
  `c4fd9b38c` before the `v4.37.0` bump; was `x86float` from
  `kim-em/lean-x86-float`). A consumer that also requires it directly
  must use the same name and a compatible rev, and switch from `x86float` in the same bump:
  requiring both names installs two copies, which fails on duplicate modules. The module
  names (`X86Float`, …) are unchanged.
- **Milestone 13: the module layout is final (breaking; issue #31).** The split into
  `VerifiedAsm` (the architecture-neutral core), `X86Asm` (x86-64) and `AArch64Asm` (AArch64)
  has landed, and the module layout is final as of milestone 13: consumers can update their
  imports and pin once. Later milestones add modules (the AArch64 instance) without moving
  these. Every module and namespace rename of milestone 13, checked
  against the tree:

  | Before milestone 13 | Now |
  |---|---|
  | repository `kim-em/lean-x86-64-asm` | `kim-em/lean-verified-asm` (GitHub redirects) |
  | Lake package `lean-x86-64-asm` | `lean-verified-asm`: `[[require]] name = "lean-verified-asm"`, and the consumer's `.lake/packages` directory changes with it |
  | library and root module `LeanX86Asm` | `X86Asm`, beside the new libraries `VerifiedAsm` and `AArch64Asm` |
  | every other module `LeanX86Asm.M`, name `LeanX86Asm.n` | `X86Asm.M`, `X86Asm.n` (one for one), except the rows below |
  | `LeanX86Asm.Program.{Basic,Names,Print,Check}` | `VerifiedAsm.Program.{Basic,Names,Print,Check}`, namespace `VerifiedAsm` (`Arch`, `Program`, `Item`, `Section`, `Symbol`, `SectionName`, `CodeModel`, `Program.print`, `Program.check`, `CheckError`, `ErrorKind`, `Names.*`, …) |
  | `Program x86_64` | also `X86Asm.Program` (an `abbrev`; likewise `X86Asm.Item`, `X86Asm.Section`) |
  | `LeanX86Asm.Elf.Bytes`, `LeanX86Asm.Json.Basic`, `LeanX86Asm.Call.Types` | `VerifiedAsm.Elf.Bytes`, `VerifiedAsm.Json.Basic`, `VerifiedAsm.Call.Types` (`VerifiedAsm.Call.CType`, …) |
  | `LeanX86Asm.Interface`'s `Pos.describe`, `ErrorKind.describe`, `mapOutsideStrings` | module `VerifiedAsm.Diagnostics`, names `VerifiedAsm.*` |
  | from `LeanX86Asm.Program.CodeModel`: `RefKind`, `TlsModel`, `Field`, `SymInfo` (`of`, `ofEntry`), `symIndex`, `Symbol.nullable`, `CodeModel.preemptibleName`, `CodeModel.indirectName`, `nullableName`, `globalName`, `weakName`, `Program.symInfo` | module `VerifiedAsm.Program.CodeModel`, names `VerifiedAsm.*` (the emitters, `Access`, `Ref` and the checker rules stay `X86Asm.Program.CodeModel`) |
  | from `LeanX86Asm.Program.LandingPads`: `Item.zeroSize`, `sectionPads`, `dedupLabels` | module `VerifiedAsm.Program.LandingPads`, names `VerifiedAsm.*` (`sectionPads` takes the landing-pad test; `X86Asm.Program.checkLandingPads` is unchanged) |
  | `LeanX86Asm.Feasibility.program_append`, `addrOf_take`, `addrOf_drop` | module `VerifiedAsm.Layout`, names `VerifiedAsm.Layout.*` |
  | from `LeanX86Asm.Frame.Config` and `Frame.Layout`: `Frame.SlotSpec`, `SlotPurpose`, `alignUp`, `slotAt`, `place`, `placeEnd` and their lemmas | module `VerifiedAsm.Frame.Slots`, names `VerifiedAsm.Frame.*` |
  | from `LeanX86Asm.Json.Program`: `JsonFmt.encItem`, `decItem`, `encSection`, `decSection` and the other tables, encoders and decoders, `formatName`, `formatVersion`, `checkVersion`, `maxNesting`, `textDepth` | module `VerifiedAsm.Json.Program`, names `VerifiedAsm.JsonFmt.*` (generic over `JsonFmt.Codec A`); `X86Asm.Program.toJson`, `fromJson`, `toJsonString`, `fromJsonString` and `X86Asm.JsonFmt.fromJson_toJson` keep their names |
  | `JsonFmt.Codec.arch` | `JsonFmt.Codec.target` |
  | `LeanX86Asm.Elf.Format`, `LeanX86Asm.Elf.Dwarf` and their names `Elf.X` | `VerifiedAsm.Elf.Format`, `VerifiedAsm.Elf.Dwarf`, names `VerifiedAsm.Elf.X`; the `R_X86_64_*` numbers are `X86Asm.Elf.*` in the new `X86Asm.Elf.Arch`; `Elf.symType`, `Elf.visOf` are `VerifiedAsm.Elf.*` (module `VerifiedAsm.Elf.Object`) |
  | `LeanX86Asm.Cli.usage`, `LeanX86Asm.Cli.Emit` | `VerifiedAsm.Driver.usage`, `VerifiedAsm.Cli.Emit` |
  | `Main.lean`'s run loop, output writers and `ExitCode` | `VerifiedAsm.Driver` (`VerifiedAsm.Driver.ExitCode`); the x86-64 backend, `Cli.Options.target` and `runInline` are `X86Asm.Driver` (`X86Asm.backend`) |
  | CLI `lean-x86asm input.json -o out.s …` | `lean-verified-asm input.json -o out.s --target=x86_64 …` (`--target=` required) |
  | JSON `"format": "lean-x86-64-asm"`, `"arch": "x86_64"` | `"format": "lean-verified-asm"`, `"target": "x86_64"` |
  | DWARF `DW_AT_producer` `lean-x86-64-asm` | `lean-verified-asm` |

  **Public entry modules.** Import these; the others are their parts.
  - `VerifiedAsm` (umbrella), or its parts: `VerifiedAsm.Program.Print` (`Program.print`),
    `VerifiedAsm.Program.Check` (`Program.check`), `VerifiedAsm.Program.CodeModel`,
    `VerifiedAsm.Json.Program`, `VerifiedAsm.Elf.Object` (the generic writer), `VerifiedAsm.Call.Types`.
  - `X86Asm` (umbrella), or its parts: `X86Asm.Interface` (`Target`, `check`,
    `CheckedProgram`, `print`, `emit`, `encodeObject`, `emitObject`, `peephole`),
    `X86Asm.Program.X86` (`x86_64`, `X86Asm.X86.instrRefs`, `constRefs`, `wordShape`,
    `branchLabels`, `instrConsts`, `constLabels`), `X86Asm.Check` (`checkInstr`),
    `X86Asm.Encode.*` (`Encode.encode`, `leBytes`, `RelocKind`, `NormInstr`, `BranchSize`),
    `X86Asm.Decode.*` (`Decode.normalise`, `decodeList`), `X86Asm.Link.*` (`Link.LinkModel`,
    whose field set milestone 13 kept; `X86Asm.Link.Relocs`, with `X86.wordFixup`),
    `X86Asm.Elf.Object` (`Program.encodeObject`), `X86Asm.Json.Program`, `X86Asm.Call.Classify`.
  - `AArch64Asm`: the feasibility theorems and the JSON codec, so far (`docs/ASM-aarch64.md`);
    its part `AArch64Asm.Json.Program` (`JsonFmt.codecOf`, `lawfulCodecOf`, `decodeJson_encodeJson`).

  Field notation: the x86-64 functions on core types are not reachable by field notation on
  them (see "Core library" below): write `CodeModel.dataAddr cm …`, `X86Asm.Item.maxSize it`,
  or bind at the x86-64 type. The step-by-step notes follow.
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
  JSON format name `lean-x86-64-asm` (it changes with `--target`, milestone 13.8, below), and
  the `LXA_*` environment variables of the harnesses.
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
- **`--target` and the JSON `"target"` field (milestone 13.8, breaking).** The CLI requires
  `--target=x86_64` (also `inline-asm --target=x86_64 …`); without it, it exits 1.
  `--target=aarch64` exited 2 (not yet supported) until milestone 15, step 15.8, which added
  the AArch64 backend. JSON programs have
  `"format": "lean-verified-asm"`, `"version": 1`, and `"target": "x86_64"` in place of
  `"arch"`; files of another format or version are refused (exit 3). `inline-asm` takes `--target=` only
  at option boundaries (not as the operand of `--clobbers` or `--output`). A program whose target is not `--target`'s is refused (exit 3; `"aarch64"`
  exited 2 until step 15.8). In Lean: `JsonFmt.Codec`'s field `arch` is now `target`; `formatName` is
  `"lean-verified-asm"` (new: `header`); the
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

- The x86-64 milestone-5 acceptance test's unwind part (intermediate CFI rows of the variadic
  functions) is not covered: the x86-64 calls harness's variadic functions build their own
  frame without CFI. AArch64's calls harness checks every generated function's unwind rows.

- **Objects without `as`:** `lean-verified-asm input.json -o out.o --emit=obj` (or
  `X86Asm.emitObject`/`encodeObject`) writes the relocatable object directly. It links like
  `as`'s object for the same source (`docs/ASM-x86_64.md`, "Direct ELF output"). Pass `compDir` from
  Lean to record a compilation directory in the line information.
- **Targeting the library from another language**: write the JSON format (`docs/ASM.md`,
  "JSON"; `schema/program.schema.json`; `tests/json/valid/hello.json` is a complete example)
  and run `lean-verified-asm input.json -o out.s` with the target's flags; exit code 4 lists every
  checker error with its JSON path. From Lean, call `X86Asm.check`/`print` (or `emit`)
  with a `Target`. Integers in the JSON are exact: do not round 64-bit values through
  doubles.
- The SHSTK and stack-protector checks trust that `__stack_chk_fail` binds to the C runtime's
  non-returning handler (`docs/ASM-x86_64.md`, "Hardening", "Trust assumption: `__stack_chk_fail`"): neither scans the code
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
