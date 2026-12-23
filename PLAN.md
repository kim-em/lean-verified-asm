# lean-verified-asm: an x86-64 and AArch64 assembly layer in Lean 4

*Repository: `kim-em/lean-verified-asm`, formerly `kim-em/lean-x86-64-asm`
(GitHub redirects the old name).*

## Goal

This library is a thin, compiler-oriented layer on top of
[Kraken](https://github.com/AeneasVerif/kraken) (MIT). Kraken is a Lean
framework for x86-64 and AArch64 assembly. For each of the two
architectures it provides:
- an instruction AST, a parser and a printer (AT&T syntax for x86-64, the
  Arm syntax for AArch64);
- an executable semantics, fuzzed against the hardware or an emulator
  (Intel SDE for x86-64);
- a program representation with labels, raw data and symbolic data words
  (`Kraken.Directive`, `Kraken.Program`, `Kraken.Layout`);
- calling-convention predicates (`Kraken.X64.SysV`,
  `Kraken.AArch64.AAPCS64`) and a separation logic.

Reuse Kraken as much as possible. Everything Kraken already provides is
used, not re-implemented. Missing instructions and machine state are added
to Kraken itself, on a fork, rather than re-implemented here (see *Working
with Kraken*).

Build a Lean 4 library, and a small command-line tool, that sits at the
very end of a C compiler targeting Linux on two architectures:
- **x86-64**: the System V AMD64 ABI, ELF;
- **AArch64**: the AAPCS64 as used by Linux, ELF for the Arm 64-bit
  Architecture (little-endian, LP64).

**Both architectures are first-class.** Each gets every building block,
every proof, every harness and every output path in this plan, through the
same API, JSON format and CLI, except a result this plan names for one
architecture, such as AArch64's `Progressing` contracts and
`FunctionContractP`. Where the two differ, this plan says what each does.
Nothing is "x86-64 with an AArch64 port": after the architecture-neutral
core is split out (milestone 13), no change to shared code merges unless
both architectures build and pass their tests.

The compiler backend builds an *assembly program* value in Lean, for one
target. The library provides:

1. **Verified building blocks.** Lean functions that return real Kraken
   code together with a proved contract. They cover function frames,
   calls and varargs, block copies, jump tables, constant pools, builtins,
   atomics and thread-local access. There are no pseudo-instructions and no
   expansion pass (see *Verified building blocks*).
2. **An encoder** per architecture. It turns each instruction into bytes
   plus relocation fixups. A checker accepts an instruction form exactly
   when the encoder succeeds and the form's CPU features are enabled. The
   encoder is proved against a decoder, and its output is compared with
   GNU `as` in CI, so the assembler is checked rather than trusted.
3. **A verified peephole pass**, proved to preserve the program's
   observable behaviour under Kraken's semantics.
4. **Output.** It prints GNU assembler (GAS) source (AT&T syntax on
   x86-64), using Kraken's instruction printers and adding directives,
   sections and data.
   `as` assembles that source into an object file. Later, the library
   also writes ELF relocatable objects directly. `gcc`/`ld` link the result
   with C code compiled by GCC, interoperating exactly at the ABI level.

The library must cover, on both architectures, everything an optimising
C compiler needs for integer, pointer, `float` and `double` code: scalar
floating point (SSE2 on x86-64, the scalar FP instructions on AArch64),
with no vector code generation. It must also support, on both:
- position-dependent executables, PIE and `-fpic` shared libraries;
- thread-local storage and C11 atomics;
- dynamic stack allocation (VLAs, `alloca`);
- control-flow hardening and a stack protector: Intel CET (IBT, with
  shadow-stack compatibility where justified) on x86-64, and BTI and
  PAC return-address signing on AArch64.

**Repository layout.** One Lake package with three libraries:
- `VerifiedAsm`, the architecture-neutral core: the `Arch` interface, program
  structure (sections, symbols, data items), the checker framework, the
  `Verified` fragment framework and sequencing, the link model's
  architecture-independent part, the ELF writer core (headers, symbol and
  string tables, `.debug_line`, the CFI framework), the observation
  relation and peephole framework, JSON and the CLI driver;
- `X86Asm`, the x86-64 instance over `Kraken.X64`;
- `AArch64Asm`, the AArch64 instance over `Kraken.AArch64`.

The two instances never import each other. A consumer that targets one
architecture depends only on the core and that instance. Code that is
the same on both architectures lives in the core, not in two copies.

**History.** Milestones 1–12 were written for x86-64 first, with the
program layer intended to be architecture-neutral. Milestone 13 moves the
shared code into `VerifiedAsm`; milestones 14–22 bring AArch64 to parity.
Milestone numbers 1–12 are unchanged, because other repositories' plans
refer to them.

## Ground rules

- **Licence:** Apache-2.0. Add `LICENSE` (the full Apache License 2.0
  text) and a `NOTICE` file with copyright "Lean FRO, LLC" in the first commit. Every file is original work.
- **Provenance:** work only from these sources:
  - Kraken;
  - for x86-64: the Intel® 64 and IA-32 Architectures Software
    Developer's Manual and the System V AMD64 ABI document (including its
    TLS and CET supplements);
  - for AArch64: the Arm Architecture Reference Manual for A-profile (the
    Arm ARM, including its pseudocode), the Procedure Call Standard for
    the Arm 64-bit Architecture (AAPCS64), the System V ABI for the Arm
    64-bit Architecture (SYSVABI64), ELF for the Arm 64-bit Architecture
    (AAELF64, including its TLS and GNU property sections), the DWARF
    for the Arm 64-bit Architecture supplement (AADWARF64), and the
    Atomics ABI for the Arm 64-bit Architecture (`atomicsabi64`);
  - the GNU `as` manual (including its x86 and AArch64 dependent
    features), the ELF specification and the DWARF specification.

  Do not read, translate or adapt the source of any compiler backend, or
  of any other assembler, linker or ISA formalisation. For AArch64 this
  includes machine-readable Arm models other than the Arm ARM's own
  pseudocode (for example Sail-generated models), and every other
  AArch64 formalisation. GCC, Clang, binutils, gdb and QEMU may be run
  as black boxes, never read.
- **Language and dependencies:** Lean 4 and Lake, with Lean core, `Std`,
  `lean-x86-float` (which provides both the x86 SSE and the AArch64
  floating-point profiles) and Kraken. No Mathlib. Everything must be executable.
  - **Toolchain: the one in `lean-toolchain`.** All four repositories
    (`lean-c-frontend`, `lean-x86-64-asm`, `lean-x86-float`,
    `lean-verified-c-compiler`) and Kraken use this same toolchain, so
    everything builds in one process.
    - Upstream Kraken `main` reached `v4.37.0` (AeneasVerif/kraken#369).
      Until then Kraken came from the `bump/v4.37.0-rc2` branch of
      `kim-em/kraken`, an upstream toolchain-bump PR.
    - Bump the toolchain only for all four repositories and Kraken at
      once.
  - **Kraken pin.** Builds pin a commit on the project's Kraken fork
    (see *Working with Kraken*). The fork's integration branch started from
    `bump/v4.37.0-rc2`, and every topic branch is based on it. Once every
    change the pinned commit carries is merged upstream, switch the pin to
    the upstream commit.
- **Proofs:** `sorry`, `axiom`, `@[extern]` and `@[implemented_by]` are
  forbidden in this repository's code, except for `IO` primitives from
  core. The ban also covers the transitive dependencies of every theorem
  listed in *Proofs*; audit those dependencies in CI. Lean core (`Init`,
  `Std`, `Lean`) is trusted: its own `@[extern]` and `@[implemented_by]`
  definitions (such as `Nat.add`) may appear in a theorem's dependencies,
  since the kernel checks proofs against their Lean definitions. Only
  Lean's built-in axioms (`propext`, `Classical.choice`, `Quot.sound`) are
  allowed, which also excludes `native_decide`. Kraken's runtime
  parser uses `@[implemented_by]`. It is permitted in test-only parsing,
  never in a theorem's dependencies.
- **CI.** Set it up in milestone 1, before other work:
  - `.github/workflows/ci.yml` runs on every push and PR. It installs
    elan from `lean-toolchain`, caches `~/.elan` and `.lake` keyed on the
    toolchain and `lake-manifest.json`, runs `lake build` and the whole
    test suite, and runs the audit for forbidden constructs (`sorry`,
    `axiom`, `@[extern]`, `@[implemented_by]`).
    Kraken comes from the project's fork (`kim-em/kraken`) at the pinned
    commit.
  - It has one job per architecture, each running that architecture's
    harnesses natively with the runner's binutils, GCC and gdb:
    `ubuntu-latest` (x86-64) and, from milestone 13, `ubuntu-24.04-arm`
    (AArch64). The proofs and the architecture-neutral tests run in both.
    Every cache key and restore prefix includes `runner.arch` as well as
    `runner.os`, so one job never restores the other's native toolchain
    or build.
  - **Local merge gate.** While the hosted runners are saturated, a PR may
    merge on a fresh local run of every step of the workflow on the exact
    PR head (decision 5). The development machine is x86-64, so the local
    run executes the AArch64 harnesses with cross binutils and GCC
    (`aarch64-linux-gnu-*`) and QEMU user mode, built from release
    tarballs under the scratch directory if the system has no packages.
    QEMU is a black box like the others. Where *Testing* limits which
    local runs count for a test, as it does for the AArch64 litmus tests,
    the local gate follows it. The hosted AArch64 job, on real hardware,
    remains authoritative: a failure there is fixed forward on a topic
    branch like any red main. The one exception is BTI enforcement. The
    hosted runner hides BTI (measured: `HWCAP2_BTI = 0` on its Neoverse
    N2), so the local gate's QEMU 11.1.4 `-cpu max` is the only gate for
    the BTI run claims. The hosted job asserts that BTI is absent, so a
    runner that starts exposing it fails until the claims are switched
    on there.
  - Dependencies are fetched from their public GitHub repositories at the
    commits pinned in `lake-manifest.json`, never through local paths.
    Bumping a dependency is an ordinary commit that CI checks.
  - A scheduled nightly workflow runs the long jobs (large random test
    ranges, sweeps and benchmarks).
  - Third-party test inputs are fetched by the workflow at pinned versions
    with checksums, and cached.
  - Main is always green: a red CI run on main is fixed before any other
    work. `README.md` shows the CI status badge.
- **Working practice.**
  - Work on topic branches. Never push directly to `main`.
  - **Questions for the human go through the `decisions-ledger` skill.**
    This covers every decision or question that needs the human,
    including every Kraken PR offer and every `needs-human-review` PR. Use
    the skill's numbered decision files and its end-of-turn list, and
    don't ask questions inline. Never block on an answer: carry on with
    other work, and act on the answer when it comes.
  - **Use subagents freely.** Run independent pieces of work in
    parallel: separate proofs, test harnesses, instruction families,
    language features, and investigations.
    - Give each subagent its own git worktree and branch, and a precise
      brief.
    - Subagents follow every rule in this plan, including the provenance
      rules, and their briefs must say so.
    - Subagents don't open or merge PRs on `main`, and don't touch other
      repositories. You integrate their work, and it goes through the
      normal CI, Codex review and merge process.
  - Open a PR at each significant point: the end of a milestone, or a
    substantial coherent part of one. PR size is not a concern.
  - **Second opinion from Codex.** Once CI is green, get an independent
    review from Codex using the `gpt-6.2-sol` model, run from the
    repository root on the PR branch:

    ```bash
    git fetch origin main
    codex review \
      -c model=global.openai.gpt-6.2-sol \
      -c model_reasoning_effort=high \
      "Review the changes on this branch relative to origin/main \
       (git diff origin/main...HEAD). Look for correctness bugs, proofs \
       that are unsound or vacuous (for example, false or unused \
       hypotheses, or statements weaker than PLAN.md requires), tests \
       that cannot fail, and departures from PLAN.md. List each finding \
       with its severity and file:line." \
      > /tmp/codex-review-$(git rev-parse --short HEAD).md 2>/dev/null
    ```

    - `codex review` prints the final review on stdout. Stderr is its
      working transcript; discard it, or keep it when debugging.
    - Don't combine `--base` with a prompt; the CLI rejects that, which
      is why the prompt names the diff itself.
    - Large PRs take a while, so allow up to an hour.
  - Post the review verbatim as a PR comment, headed with the commit it
    reviewed: `gh pr comment <PR> --body-file <file>`.
  - Address every finding, with a fix or with a reasoned reply in the PR.
    If the fixes are substantial, run the review again on the new head.
  - Then squash-merge the PR yourself (`gh pr merge --squash`), and
    continue.
  - **Changes that wait for the human** instead of being merged by you:
    changes to this `PLAN.md`, and to any building block's contract once it has been proved.
    Kraken changes don't go through this process at all; they follow
    *Working with Kraken*. Label such a PR
    `needs-human-review`, and carry on with other work meanwhile.
  - **Interface changes across repositories** land in the producing
    repository first. Each consumer then updates its pinned commit in a
    separate PR.

## Provenance statement

The author of this plan is familiar with CompCert, including its x86-64
and AArch64 back ends. The implementers work only from this plan and the
sources it names (see *Ground rules*). They do not consult CompCert. We
believe the resulting library is clearly independent of CompCert.

It differs from CompCert's x86 and AArch64 back ends in substance:
- **Instruction language and semantics.** It has no assembly AST or
  semantics of its own. Instructions, programs, layouts, their semantics
  and the calling convention predicates all come from Kraken, an
  independent MIT-licensed project.
- **Structure.** Frames, calls, block operations, jump tables, constant
  pools, builtins, atomics and TLS accesses are Lean functions that return
  real instructions together with a proved contract. There are no
  pseudo-instructions and no expansion pass.
- **Verification approach.** Every building block's contract is proved,
  with its state predicates written in Kraken's separation logic. It takes
  one of three forms:
  - a Hoare triple;
  - for a block whose emitted code retries a store-exclusive, guarantees
    about the raw runs of Kraken's semantics: safety on every finite
    prefix, and termination of every maximal run under an explicit rely
    about that invocation;
  - for a block that calls out of the unit (libatomic, the TLS descriptor
    resolver), a call-boundary theorem: the block reaches the callee's
    entry, and for every return the callee's contract allows, the rest of
    the block is proved.

  The contract is carried by the block's verified value, or, where a
  public constructor returns a plain `Fragment`, by a theorem about that
  fragment. The instruction encoder is proved against a decoder, and
  code-model lowering is proved against an explicit link model that
  includes symbol preemption, so the non-PIC, PIE and `-fpic` lowerings
  are inside the proof. The peephole optimiser is proved to preserve
  observable behaviour. CompCert's corresponding expansion and printing
  stages are unverified OCaml outside its proofs, and it trusts the
  assembler.
- **Checking.** Encodability is *defined* by the encoder. Its output is
  compared with the assembler's bytes and relocations in CI.
- **Scope.** It covers several things CompCert's back ends do not
  support:
  - thread-local storage, C11 atomics and dynamic stack allocation;
  - Intel CET, Arm BTI and PAC return signing, and a stack protector;
  - use of the red zone in x86-64 leaf functions;
  - optional direct ELF object output.
- **Interface.** It is a standalone library and CLI with a versioned JSON
  program format, usable by any compiler backend. The program layer is
  architecture-neutral.

The similarities are limited to what the target platforms fix:
- each ABI's frame layout, stack alignment, callee-saved registers,
  argument classification and `va_list` layout (System V AMD64; AAPCS64);
- the ELF section, symbol and relocation model, including GOT and PLT, and
  each ABI's prescribed TLS access sequences;
- GAS syntax and directives;
- the operations each instruction set lacks and that every C compiler
  must therefore synthesise: block copies, unsigned floating-point
  conversions on x86-64, jump tables and floating-point constant loads.

Any Linux C compiler for these architectures has to provide these, and
their observable behaviour is set by those documents, not by any
compiler.

## The assembly program

Design the Lean types carefully. They are the product. Document them in
`docs/ASM.md`, so a backend author can target the library without reading
the Lean code.

**Kraken basis.**
- **Use Kraken's types directly.** Kraken's ASTs provide the registers,
  operands and real instructions: `Kraken.X64.Instr`, `Operand`, `AddrExpr`
  and the rest for x86-64, and `Kraken.AArch64`'s instruction type for
  AArch64. Its `Directive`, `Program` and `Layout` provide labels,
  byte arrays, symbolic data words and label resolution. Do not define a
  parallel AST or program type. Extend these with the structure Kraken
  lacks (sections, symbols, relocations), in the Kraken fork where the
  change belongs in Kraken.
- **What Kraken already has** (as of commit `7f5cad1`): labels, raw data,
  symbolic words and label differences; memory-operand `xchg`; VEX
  GPR/XMM moves; packed `addps`/`subps`. Use them.
- **What Kraken lacks on x86-64** (much of it since added on the fork;
  see `docs/KRAKEN.md`):
  - an x64 machine-code encoder (its executable layout uses synthetic
    instruction lengths);
  - the `lock` prefix and segment-override operands;
  - MXCSR state;
  - all scalar SSE/SSE2 floating-point arithmetic, comparisons and
    conversions, and the legacy (non-VEX) `movd`/`movq` between
    general-purpose and `xmm` registers;
  - `cltd`/`cqto`/`cltq`/`cwtl`, `leave`, `ud2`, `endbr64`, `xadd`,
    `cmpxchg` and `mfence`;
  - mutable data sections (`.data`/`.bss`, which are on Kraken's roadmap).
- **Printer bug.** Kraken's AT&T printer emits indirect branches without
  the `*` (`call %rax`, `jmp (%rsp)`), and GNU `as` warns about each one.
  Fixing this is the first change on the Kraken fork.
- **What Kraken has on AArch64** (as of the pinned commit):
  64- and 32-bit general-purpose registers with `xzr`/`sp`; loads and
  stores of every integer width, including pairs (`ldp`/`stp`, `ldpsw`)
  and unscaled forms; add, subtract and logical instructions in their
  immediate, shifted and extended forms, with and without flags; `adc`,
  `sbc`, `madd`, `msub`, the long multiplies, `smulh`/`umulh`, `sdiv`,
  `udiv`; bitfield moves, `clz`, `cls`, `rbit`, `rev*`, `extr`;
  `movz`/`movk`/`movn`; variable shifts; `csel`/`csinc`/`csinv`/`csneg`,
  `ccmp`/`ccmn`; `adr`/`adrp`; `b`, `b.cond`, `bl`, `blr`, `br`, `ret`,
  `cbz`/`cbnz`, `tbz`/`tbnz`; `nop`, `prfm`. Its `AAPCS64` contract covers
  the integer registers only.
- **What Kraken lacks on AArch64** (the fork has since added `brk`/`udf`,
  `TPIDR_EL0` and `mrs`, the BTI and PAC hints, stack arguments in the
  `AAPCS64` contract, the GOT and TLS relocation operators, linked
  executables and, in milestone 20, the acquire/release, exclusive and LSE
  instructions, `dmb` and the exclusive monitor; Kraken already had the
  pre-, post-indexed and register-offset addressing modes; see
  `docs/KRAKEN.md` for these and for the open gaps):
  - a machine-code encoder and decoder (as on x86-64); this repository
    has its own (milestone 15);
  - a printer that renders every form of its AST as text `as` reads as
    the same instruction (printer gaps P1–P3, P5 and P6 in
    `docs/KRAKEN.md`, whose forms this repository refuses);
  - a literal-load address with an offset: `LitAddrExpr` has a label
    only, so it cannot express a resolved literal load (gap P4 in
    `docs/KRAKEN.md`; literal loads are outside milestone 15);
  - the SIMD and floating-point register file (`v0`–`v31`, viewed as
    `b`/`h`/`s`/`d`/`q`), and FPCR/FPSR state;
  - all scalar floating-point instructions (see *AArch64: instructions*);
  - preservation of `d8`–`d15` in the `AAPCS64` contract;
  - mutable data sections, as on x86-64.
- **Unencodable forms.** Kraken intentionally accepts some forms that
  cannot be encoded (see its `GUIDELINES.md`). Rejecting them is the
  encoder's job (see *Encoder and checker*).

**x86-64: registers and operands**
- The 16 general-purpose registers, used at 8-, 16-, 32- and 64-bit widths
  (`al`, `ax`, `eax`, `rax`, and so on, including `sil`/`dil`/`spl`/`bpl`
  and `r8b`–`r15b`).
- `xmm0`–`xmm15`, and `rip`.
- Memory operands `disp(base, index, scale)`, with an optional `%fs:`
  segment override (added to Kraken, with `fs_base` modelled in its machine
  state).
- **Symbol references are structured data, not spellings.** A reference
  records the symbol, the addend and the relocation kind (absolute,
  PC-relative, `GOTPCREL`, `PLT`, `TPOFF`, `GOTTPOFF`, `TLSGD`, `TLSLD`,
  `DTPOFF`). Quoting and the `@` suffixes are produced only by the
  printer.
- Immediates are sized. The encoder enforces the encodable ranges,
  including `movabsq` for 64-bit immediates.

**x86-64: instructions** (real; each with the operand forms that the
Intel manual allows)
- Moves and extensions: `mov`, `movabs`, `movzx`/`movsx` (including
  `movslq`), `lea`, `xchg` and `cmov<cc>`.
- Integer arithmetic and logic:
  - `add`, `sub`, `adc`, `sbb`, `neg`, `not`, `and`, `or`, `xor`, `inc`
    and `dec`;
  - `imul` in its one-, two- and three-operand forms, `mul`, `div` and
    `idiv`;
  - `cltd`, `cqto`, `cltq` and `cwtl`.
- Shifts and rotates: `shl`, `shr`, `sar`, `rol`, `ror`, `shld` and
  `shrd`, by an immediate and by `%cl`.
- Comparisons and flags: `cmp`, `test` and `set<cc>`.
- Bit operations: `bsf`, `bsr`, `bswap`, `popcnt`, `lzcnt` and `tzcnt`.
  Each of the last three sits behind its own CPU feature flag (`POPCNT`,
  `LZCNT`/`ABM` and `BMI1`).
- Control flow:
  - `jmp`, to a label or indirect through a register or memory (with
    `notrack` where CET needs it);
  - `j<cc>`;
  - `call`, direct, via the PLT, or indirect;
  - `ret`.
- Stack: `push`, `pop`, `leave`.
- Scalar SSE/SSE2:
  - moves: `movss`, `movsd`, `movd`, `movq`, `movaps` and `movapd`;
  - arithmetic: `add`, `sub`, `mul`, `div`, `sqrt`, `min` and `max`, each
    for `ss`/`sd`;
  - comparisons: `ucomiss`, `ucomisd`, `comiss` and `comisd`;
  - conversions: `cvtsi2ss`/`sd` (32- and 64-bit sources), `cvttss2si`
    and `cvttsd2si` (both 32 and 64 bits), `cvtss2sd` and `cvtsd2ss`;
  - bitwise: `andps`/`andpd`, `orps`/`orpd`, `xorps`/`xorpd`,
    `andnps`/`andnpd`.

  The packed moves and bitwise instructions in this list are used only
  as scalar helpers, for masks and register clears. `docs/ASM-x86_64.md`
  documents their effect on the upper lanes. For example, `xorps` clears
  the whole register, while `movsd` from memory zeroes bits 64–127.
- **Atomics:**
  - the `lock` prefix, only on the forms the SDM permits: a memory
    destination of `add`, `sub`, `adc`, `sbb`, `and`, `or`, `xor`, `inc`,
    `dec`, `neg`, `not`, `xadd`, `cmpxchg` and `bt{s,r,c}`;
  - `xadd`, `cmpxchg` and `mfence`, plus `cmpxchg16b` behind the `CX16`
    feature flag.
- Miscellaneous: `nop` (including multi-byte forms), `ud2`, `hlt`,
  `endbr64`, `rep movsb`/`movsq` and `rep stosb`/`stosq`.

**AArch64: registers and operands**
- `x0`–`x30` and their 32-bit views `w0`–`w30`, `sp`/`wsp`, and
  `xzr`/`wzr`. Which of `sp` and the zero register an encoding means is
  fixed per operand position; the checker rejects the other.
- The SIMD and floating-point registers, used as `s0`–`s31` and
  `d0`–`d31` for scalar code, and as `v0`–`v31`/`q0`–`q31` only where a
  listed helper needs the whole register.
- Memory operands: base register or `sp`, with an unsigned scaled 12-bit
  offset, a signed 9-bit unscaled offset, pre- or post-index writeback,
  or a register offset (`lsl`, `uxtw`, `sxtw`, `sxtx`) scaled by the
  access size. Pairs take a signed 7-bit scaled offset.
- Immediates are checked against their encoding: 12-bit arithmetic
  immediates with an optional `lsl #12`, logical (bitmask) immediates,
  16-bit move-wide chunks, and the 8-bit `fmov` floating-point immediate.
- **Symbol references**, structured as on x86-64. The kinds are:
  absolute (data words only), `adrp` page (`sym`), `:lo12:`, `:got:` and
  `:got_lo12:`, the TLS operators (`:tprel_hi12:`, `:tprel_lo12_nc:`,
  `:gottprel:`, `:gottprel_lo12:`, `:tlsdesc:`, `:tlsdesc_lo12:`), and
  the branch kinds (`bl`/`b` to a symbol, `b.cond`/`cbz`/`tbz` to a
  local label). The `:lo12:` kinds of a load or store carry its access
  size, because the relocation is scaled by it.

**AArch64: instructions** (real; each with the forms the Arm ARM allows).
The Arm ARM's aliases (`mov`, `cmp`, `neg`, `lsl`, `sxtw`, `cset`, …)
are not forms of their own: they are written as their base
instructions, as in Kraken's AST, and `objdump` can show a preferred
alias for the word, not necessarily the one a caller had in mind
(`docs/ASM-aarch64.md`, "Aliases").
- Moves: `mov` (through its base instructions: `orr`, `add`, `movz`,
  `movn`), `movz`/`movk`/`movn`, `adr`, `adrp`.
- Integer arithmetic and logic: `add`, `sub`, `adds`, `subs`, `adc`,
  `sbc`, `neg`, `negs`, `and`, `ands`, `orr`, `orn`, `eor`, `eon`, `bic`,
  `bics`, `mvn`, in their immediate, shifted-register and
  extended-register forms; `mul`, `madd`, `msub`, `smull`, `umull`,
  `smulh`, `umulh`, `sdiv`, `udiv`.
- Shifts, extensions and bitfields: `lsl`, `lsr`, `asr`, `ror` (immediate
  and register), `sxtb`/`sxth`/`sxtw`, `uxtb`/`uxth`, `sbfx`, `ubfx`,
  `bfi`, `bfxil`, `extr`.
- Comparisons and conditionals: `cmp`, `cmn`, `tst`, `ccmp`, `ccmn`,
  `csel`, `csinc`, `csinv`, `csneg` (with their `cset`/`csetm`/`cinc`/
  `cneg` aliases written as these).
- Bit operations: `clz`, `cls`, `rbit`, `rev`, `rev16`, `rev32`.
- Loads and stores of every integer width, signed and unsigned, single
  and pair, in every addressing form listed above.
- Control flow: `b`, `b.cond`, `bl`, `br`, `blr`, `ret`, `cbz`/`cbnz`,
  `tbz`/`tbnz`.
- Scalar floating point, single and double precision:
  - moves: `fmov` (register, general-purpose to and from FP, immediate),
    `ldr`/`str`/`ldp`/`stp` of `s`/`d` registers, `str`/`stp` of `q`
    registers (for the varargs save area), and `movi d, #0`;
  - arithmetic: `fadd`, `fsub`, `fmul`, `fdiv`, `fsqrt`, `fabs`, `fneg`,
    `fmin`, `fmax`, `fminnm`, `fmaxnm`, and `fmadd`/`fmsub`/`fnmadd`/
    `fnmsub` (emitted only for the `fma` builtin, since C forbids
    contraction by default);
  - comparisons: `fcmp`, `fcmpe` (against a register or `#0.0`), `fccmp`,
    and `fcsel`;
  - conversions: `fcvt` between single and double, `scvtf`/`ucvtf` and
    `fcvtzs`/`fcvtzu` between 32- and 64-bit integers and both
    precisions.
- **Atomics:** `ldar`/`stlr` and `ldapr` (behind `RCPC`) at every
  integer width; `ldxr`/`stxr`, `ldaxr`/`stlxr` and the pair forms
  `ldxp`/`stxp` and `ldaxp`/`stlxp`; `clrex`; `dmb ish`, `dmb ishld`, `dmb ishst`; and,
  behind the `LSE` feature, `ldadd`, `ldclr`, `ldeor`, `ldset`, `swp`,
  `cas` and `casp` with their acquire/release variants.
- System: `mrs xN, tpidr_el0`.
- Hardening: `bti c`, `bti j`, `bti jc`, `paciasp`/`autiasp` and
  `pacibsp`/`autibsp`. All are in the hint space, so they execute as
  `nop` on processors without the feature. Behind the `PAUTH` feature
  only (they are undefined without FEAT_PAuth): `retaa` and `retab`.
- Miscellaneous: `nop`, `brk`, `udf`, `prfm`.

  Kraken's semantics must give each instruction its Arm ARM pseudocode
  meaning. `docs/ASM-aarch64.md` documents the scalar FP instructions' effect on
  the upper bits of the vector register: in the environment this library
  assumes, writing `s` or `d` zeroes the rest of the register. That
  depends on FPCR: under FEAT_AFP with `FPCR.NEP` set, many scalar
  instructions merge upper bits instead, with the merge source defined
  per instruction by its pseudocode (for example `fadd` from its first
  source, `fabs` from the old destination, while register `fmov` still
  zeroes). That mode is excluded by the default-FPCR assumption, and
  Kraken models it per instruction as the pseudocode says, or as an
  explicit precondition, never by silently zeroing.

**Program structure**
- **Architecture-neutral.** The program layer, in `VerifiedAsm`, is
  parametrised by an `Arch`, which supplies the instruction type, printer,
  encoder and decoder, feature set, relocation kinds and their link-model
  meaning, code-model lowerings, register numbering for CFI and DWARF, the
  CFI conventions, and the ELF machine and property-note constants.
  Sections, symbols, data items, directives, line information, the
  checker's structural rules and the phase-safe API are shared. There are
  two instances, `x86_64` and `aarch64`, and every shared definition is
  exercised by both.
- **Sections and symbols.** A program is a list of sections, each a Kraken
  program fragment of labelled items.
  - Sections: `.text`, `.data`, `.rodata` (and the mergeable
    `.rodata.str1.1`/`.rodata.cst8`/`.rodata.cst16` variants), `.bss`,
    `.tdata`, `.tbss` and custom named sections.
  - Each symbol has a binding (local, global or weak), a visibility
    (default, protected, hidden or internal), and a type (`@function`,
    `@object` or `@tls_object`). Each definition also has a size and an
    alignment. The program also records whether each symbol is *defined
    here*, and whether, under the code model, it is *preemptible*: it is
    if it has default visibility and is defined in a shared library.
  - `.type` and `.size` are emitted for every function and object
    definition, and never for local labels or imported symbols.
- **Data items:**
  - zero runs, and integers of 1, 2, 4 or 8 bytes;
  - float and double bit patterns;
  - symbol plus offset, in absolute or PC-relative form;
  - strings, with exact byte escaping;
  - `.comm`/`.lcomm` for common symbols.
- **Names.** Local labels are generated per function and cannot collide
  with user symbols. Symbol names are emitted quoted when needed.
- **Code models.** A code-model flag selects non-PIC, PIE or PIC, always
  with the small address-size model. It determines how references to
  external and preemptible data and functions are emitted (direct,
  PC-relative, GOT or PLT). The checker enforces it.
  - On x86-64 the small model puts everything within ±2 GiB of the code
    (`%rip`-relative and 32-bit absolute forms).
  - On AArch64 the small model is SYSVABI64's: the text segment spans at
    most 2 GiB and text, data and the GOT together at most 4 GiB.
    Addresses are formed by `adrp` plus a `:lo12:` addend or load, and
    GOT entries by `adrp :got:` plus `ldr :got_lo12:`. The link model
    states each relocation's own bound separately, addend included (an
    `adrp` page delta in [−2^32, 2^32); a `PREL32` data word in
    [−2^31, 2^31)), rather than deriving them all from one span. Calls
    are `bl sym`: the linker routes them through the PLT, or a veneer if
    out of the ±128 MiB range, and a veneer may clobber `x16`, `x17` and
    the flags, so every call contract allows that. A `bl` to a nullable
    name (an undefined weak symbol) is refused, since `ld` may turn it
    into a `nop` or a call to address 0; such a call loads the address
    from the GOT and calls it only if it is not 0 (`cbz x16`, then
    `blr x16`). Veneers are reachable
    only if SYSVABI64's limit of 127 MiB per executable input section
    holds, and the checker enforces it on every code section it emits.
    That limit leaves room for veneers but doesn't place them, so the
    link model keeps, as a separate explicit assumption, that each
    resolved branch to a veneer is within range. The tiny and large models are out of scope.
- **ELF hygiene:**
  - every output contains `.section .note.GNU-stack,"",@progbits`, on
    both architectures. Without it,
    whether the stack becomes executable depends on the linker and the
    target;
  - on x86-64 under `--cet`, `.note.gnu.property` declares IBT. It
    declares SHSTK only when the shadow-stack check (`shstkIssues`, a
    conservative syntactic check with no soundness theorem yet) passes
    for every function in the object;
  - on AArch64, `--bti` and `--pac-ret` select the BTI and PAC bits of
    `GNU_PROPERTY_AARCH64_FEATURE_1_AND`. Each bit is set only when its
    check, over the object's items, passes for the whole object,
    including raw and inline assembly. BTI's check (`BtiSpec`) is about
    the object's items: its escaping code labels, its declared table
    cases and the form of its `br`s. That every address reached
    indirectly at run time has a compatible landing instruction is its
    reading on the linked code, under BT1–BT4 below and, for a checked
    dispatch, the linked-code premises of `Jump.dispatch_lands_compatible`
    (the exact linked instruction sequence, the symbols resolved,
    `CheckedPre`: the loaded table image and the selected entry's range,
    an index in bounds, fewer than `2^32` cases, and in the linked unit
    a `bti j` right after the
    selected case's first definition: `BtiSpec` checks pads in the
    object's items, not at the resolved addresses). The items:
    - every escaping code label defined in the object lands on `bti c`,
      `bti jc` or `paciasp`/`pacibsp`, taken with addend 0. A label
      escapes when it is a global, weak or `@function` symbol, a declared
      indirect branch target (`Target.branchTargets`), or when anything
      other than a direct branch or call or a verified table slot refers
      to it. Such a
      reference with a nonzero addend is refused. A `paciasp` entry is a
      pad only for `blr` and `br x16`/`br x17` (BTYPE `01`/`10`), since
      Linux sets `SCTLR_EL1.BT0`;
    - every case of a declared bounds-checked table lands on `bti j` or
      `bti jc`;
    - every `br` either ends an exact bounds-checked dispatch of a
      registered table, item for item, or goes through `x16`/`x17` and
      is no jump-table dispatch `check` recognizes; an unchecked dispatch
      gets no exemption, through its register or otherwise;
    - code holds no data.

    The bit's promise for the transfers the check does not follow rests
    on four assumptions, BT1–BT4 (`docs/ASM-aarch64.md`, "BTI"):
    - BT1: every other indirect transfer, including this object's own
      `blr`s and non-dispatch `br x16`/`br x17`, whose targets the check
      does not prove, targets an escaping address, and reaches it only
      by `blr` or `br x16`/`br x17` (GCC's convention);
    - BT2: `ld`'s PLT header and its far-branch veneers to padless targets
      in the same link unit are padded, and so is each canonical PLT entry;
    - BT3: every return goes to the instruction after a call;
    - BT4: no other link input branches into a checked dispatch past its
      first instruction.

    PAC: over the object's items, every callable entry the check finds
    (`entryLabels`) in every executable section signs its return
    address (a path that first ends at a trap, `brk` or `udf`, or at a
    `bl __stack_chk_fail` to that plain label when the program does not
    define it, need not; every other `bl` to a plain label, and every
    `blr`, is an ordinary call, and a `bl` to anything but a plain label
    is refused where reachable), and every exit the check models (the
    returns and tail transfers, not unwinding or other nonlocal exits)
    uses it only after authenticating it with the signing key and the
    same modifier (the `sp` at signing). That control enters code only
    at those entries is a premise (P1). The check traces the incoming return address
    through its saves and restores, tracking `sp`, to each exit. What
    it traces is provenance, not memory contents: the signed value is
    the one the signing produced, or one reloaded from a cell the
    function saved such a value in (a write the check cannot place may
    change that cell; the exit then authenticates whatever it holds,
    which is the bit's promise). A `ret` (whatever register it names)
    must branch through the authenticated value; a `retaa`/`retab` must
    find the signed value in `x30` with `sp` equal to the signing `sp`,
    since the instruction itself authenticates; and a tail call must
    leave the authentication's result in `x30` (the incoming return
    address, unless a write changed the cell), as AAPCS64 requires a
    tail call to forward it, whatever register it branches through
    (`br x16` to the callee is fine). Transfers are classified by their successors, not
    by opcode. A `bl`/`blr` is an ordinary call: the check follows its
    continuation and doesn't treat it as an exit. Every other transfer
    that leaves the current invocation (a `b` or `br` to another
    function, a fallthrough or taken conditional branch into another
    function, or an indirect branch whose target it cannot resolve) must
    be shown to be either a return through the authenticated value or a
    tail call forwarding it in `x30`. Any exit the check cannot
    classify this way means the bit is omitted. Between an
    authentication and its exit only an allowlist runs: moves, the exit
    itself, and a recognised tail call's target setup. It is a syntactic
    check over the function's control flow, like the SHSTK check on
    x86-64. It is conservative, and it is proved sound against its
    declarative rules (`PacSpec`), which are about the instruction
    sequence and not proved against runs: their reading on hardware
    rests on premises P0–P5 and the platform assumptions
    (`docs/ASM-aarch64.md`, "The PAC check"). When a bit's condition fails,
    the bit is omitted (signing without the PAC bit is allowed) and the
    checker reports why;
  - FEAT_PAuth_LR's second modifier is outside what the PAC bit can
    guarantee: the bit doesn't encode it. `PSTATE.PACM` is set only by
    the `PACM` hint, for the next instruction (Arm ARM D8.10.4), or from
    SPSR bit 35 on an exception return where the platform enables it.
    The library never emits the hint, and the PAC check refuses its
    encoding in code, so PACM is clear at every signing and
    authentication unless the platform injects it, which Linux does not.
    That is a platform assumption of `--pac-ret` (A8 below), not
    something the checker establishes. Kraken's model has no PACM and
    assumes it clear, and the contracts hold under that assumption.
    `docs/ASM-aarch64.md` and the `--pac-ret` documentation state it;
  - PIC and PIE output never needs text relocations.
- **Debug information.** CFI is derived from the frame description (see
  *Frames*). `.file`/`.loc` line information is optional per instruction,
  so a debugger can map back to source lines.

## Verified building blocks

Each building block is a Lean function returning a verified fragment:
- a `Verified` one;
- a `Linked` one, where it refers to symbols the linker resolves;
- a `Progressing` one, where its emitted code retries a store-exclusive
  (see *Atomics*).

A public constructor may instead return a plain `Fragment`, with a theorem
tying it to such a value. A block that calls out of the unit, such as a
libatomic call or the TLS descriptor call, is proved by a call-boundary
theorem instead. From the block's entry, it reaches the callee's entry in
the state the callee's contract expects. For every return that contract
allows, the rest of the block reaches its end with the block's
postcondition. Each such theorem says how the block's own code is proved:
for example, a libatomic call's argument setup is a `Verified` fragment,
and the descriptor sequence is proved under each resolver that agrees with
the link model. Each fragment has:
- Kraken directives (instructions, labels, local constant-pool entries and
  CFI);
- the explicit set of state it clobbers: registers, flags and, on AArch64,
  the exclusive monitor;
- its contract over Kraken's machine state for that architecture, carried
  by the verified value or supplied by the theorem about the returned
  `Fragment`. Its state predicates are written in Kraken's separation
  logic, with the `Kraken.X64.SysV` or `Kraken.AArch64.AAPCS64`
  predicates. For a `Verified` or `Linked` fragment the contract is a
  Hoare triple. For a `Progressing` fragment it is the guarantee about raw
  runs described under *Atomics*.

Every block exists for both architectures. Its Lean signature shape and
contract shape are the same on both, except where the descriptions below
record a difference. The recorded differences include AArch64's path
selection and scratch-register arguments, weak compare-exchange reporting,
and the default 16-byte implementation. An AArch64 block that retries a
store-exclusive is `Progressing` where its inline x86-64 counterpart is
`Verified`. x86-64's default 16-byte path calls libatomic and has a
call-boundary theorem instead. The fragment kinds, their sequencing lemmas
and the clobber discipline are shared, in `VerifiedAsm`.

Contracts are stated under a resolved `Layout`, with explicit conditions
on the memory image: the constant pool and jump tables are present, and
offsets are in range. Fragments compose by sequencing lemmas.
- **Chaining.** The first fragment's postcondition and clobber guarantee
  must establish the second's precondition.
- **Framing.** A register or flag fact carries across the first fragment
  when it reads only state the first does not clobber (`ReadsOnly`). The
  clobber set does not name memory, so a memory fact carries across by
  separation-logic framing of the first fragment's footprint.
- **`Progressing` fragments** compose at their first-stop boundaries, over
  one executable and resolver, under the premises stated in the sequencing
  lemma: among them layout, chaining and phase premises. Sequencing
  conjoins their resolver requirements. In that lemma, embedding each
  fragment in the combined layout needs it to be label-closed, or evidence
  that the combined layout resolves its labels as its own layout does; a
  common executable and resolver do not supply that evidence. Lifting an
  isolated `Progressing` value into a linked unit is a separate theorem,
  which needs the value to be label-closed and the unit's resolver to
  satisfy its `req`.
- **Confinement**, that a fragment's run stays in its own code before its
  first stop, is part of each `Progressing` fragment's guarantee. It is
  separate from the postcondition, which holds at the first stop.

The backend calls the blocks and concatenates the fragments. The final
program contains only real instructions, labels, directives and data.
A linked fragment may require agreement of the resolver on its own
references (`Linked.req`, `AgreesOn` with present lookups); sequencing
conjoins the requirements.

A `Linked` fragment's contract holds for every resolver satisfying its
requirement `req`, which is `True` unless the fragment says otherwise. A
`Progressing` fragment's guarantees likewise hold under every resolver
satisfying its own `req`. A fragment whose values come from the link
model, such as a static thread-local access, requires the resolver to
agree with the model on its own references, with every lookup present
(`AgreesOn`). Sequencing conjoins the requirements. A requirement is
discharged at a given resolver by proving it there. For the link model's
resolver, `AgreesOn` holds once every lookup the unit's fragments use is
shown to be present. Equality of the resolvers alone does not give it.

Every block's precise specification is in the per-architecture
`docs/ASM-x86_64.md` and `docs/ASM-aarch64.md`. It covers inputs,
clobbers, preconditions (readable and writable ranges, aliasing), and the
exact effect on registers, flags, memory and the stack. Each block uses only
the scratch registers it is given, plus the ones its specification names.

**Frames** (on x86-64; *Frames on AArch64* below gives the differences)
- **Declarative frame description.** It is shared by both architectures. `FrameConfig` describes:
  - the stack slots: size, alignment and purpose (local, spill, outgoing
    arguments, register save area);
  - the callee-saved registers used;
  - whether the function is a leaf, whether it needs a frame pointer, and
    whether it has a dynamic area.
- **Layout.** `Frame.layout` assigns slot offsets. Prove:
  - slots don't overlap;
  - each slot is aligned;
  - every slot lies within the reserved area;
  - `%rsp` is 16-byte aligned at every call site. On entry `%rsp` is 8
    modulo 16.
- **The red zone.** A leaf function whose frame fits in 128 bytes keeps
  its slots in the red zone and doesn't adjust `%rsp`. Values in the red
  zone never survive a call, so only leaf functions use it. Kraken's
  `SysV.Call d` with `d ≥ 128` expresses the reservation.
- **Over-aligned slots** (alignment above 16) force a frame pointer and an
  explicit realignment of `%rsp`.
- **Entry and exit.** `Frame.enter` and `Frame.leave` establish and tear
  down the frame, and save and restore callee-saved registers.
  - `SysV.Call` describes the state just after `call`, and `SysV.Ret` the
    state just after `ret`. Define an intermediate *frame invariant* that
    holds between the prologue and the epilogue. State the
    prologue/body/epilogue composition theorem against it.
  - The `.cfi_*` directives are generated from the same frame description,
    so there is a single source of truth.
- **Dynamic area.**
  - `Frame.mark` saves `%rsp` to a slot. `Frame.dynAlloc size align`
    allocates. `Frame.release mark` restores the mark. This gives VLAs
    scoped lifetimes, and a loop that allocates a VLA doesn't grow the
    stack on each iteration.
  - `alloca` has function lifetime and is released by `Frame.leave`.
  - A frame pointer is mandatory when a dynamic area is used. The CFA is
    based on `%rbp`. Calls after an allocation stay 16-byte aligned.
  - Large allocations probe each page, for stack-clash protection.
- **Stack protector** (optional). A canary slot is loaded from
  `%fs:0x28`, the glibc x86-64 thread-control-block convention. The
  epilogue checks it and calls `__stack_chk_fail`.

**Frames on AArch64.** The same `FrameConfig` drives an AAPCS64 frame:
- `sp` is 16-byte aligned at all times, not only at calls: every
  adjustment is a multiple of 16, and `Frame.layout` proves it. On entry
  `sp` is 16-byte aligned.
- The frame record (`x29`, `x30`) is pushed with `stp x29, x30, [sp,
  #-N]!` only when `N` fits the pair's pre-index range (−512 to 504 in
  steps of 8); larger frames push the record and the callee-saved
  registers within that range and allocate the rest with a separate
  `sub sp` (a `mov`/`movk` into a scratch register and a register
  `sub` beyond 12-bit-immediate sizes), and the epilogue mirrors it. The
  CFI follows each step. `x29` points at the record whenever the
  function has a frame pointer. Non-leaf functions always save `x30`;
  leaf functions without a frame pointer need not.
- Callee-saved registers are `x19`–`x28`, `x29`, and the low 64 bits of
  `v8`–`v15` (`d8`–`d15`). Saves use `stp`/`ldp` pairs where possible.
- There is no red zone: Linux on AArch64 guarantees none, so every slot
  is inside the reserved area and leaf frames adjust `sp`.
- Over-aligned slots force a frame pointer and an explicit realignment
  of `sp` (an `and` with a bitmask immediate, which may write `sp`).
- The dynamic area is as on x86-64, with `x29` as the CFA base, except:
  - a release checks its mark and traps (`brk`) unless `sp` is at or
    below it, so a release never moves `sp` down (decision 45, Q8 a);
  - `Frame.dynAlloc` caps an allocation's alignment at 4 KiB, the page
    limit `FrameConfig.check` applies to slots (a builder policy: larger
    masks would also encode), and a dynamic frame with over-aligned
    slots is refused;
  - an allocation traps before `sp` moves when the size or the outgoing
    area would wrap below address 0, and the contracts prove it.
- Protected and dynamic frames keep the frame record above the body
  area: no single pre-indexed push of the whole frame. A stack
  protector forces the record, and a dynamic area the frame pointer.
- Stack probes. The proved rule is about touches, not a probe on every
  descent: from an incoming touch within 1 KiB above the entry `sp`,
  the prologue's first new lowest touch is at most 1024 + 4096 bytes
  below it, and every later new lowest touch at most 4096 (the smallest
  page size Linux supports) below the one before (`enter_gaps`,
  `dynAlloc_touches`). A small static descent may be a bare `sub`, and
  an allocation whose descent is zero (target equal to the current `sp`;
  a zero-size request can still descend, for alignment or the outgoing
  area) probes nothing. That a touch then hits the
  guard gap rests on the caller convention below and on A5 (a guard gap
  of at least the first gap's bound), for 4, 16 and 64 KiB pages:
  - a static body area of 1 KiB or more ends its descent with a probe at
    the new `sp`, and every realigned prologue probes its realigned
    `sp`. A dynamic frame's prologue always touches the body's `sp`: with
    a body area by a probe, without one by the record's push there; each
    allocation probes its pages;
  - from a 64 KiB body area the descent is a counted loop. That forces
    a frame pointer, so a body of 64 KiB or more that writes `x29` is
    refused (decision 45, Q7 a);
  - the calling convention is that at every call, `sp` is at most
    1 KiB below an address the caller has touched (GCC's convention,
    decision 45, Q5 a). The probes rely on it of their own callers, so
    the first new lowest touch of a prologue is at most 1024 + 4096
    bytes below the caller's, and every later one at most 4096 below the
    one before. That generated code keeps the convention is proved only
    at the call states `fn_callerGuard` and `fn_callerGuard_static`
    cover (the activation's own calls under the unprotected body
    contracts) and at a protected static function's failure call
    (`fnSP_failGuard`); a protected body's calls and a protected
    dynamic frame's failure call are open (*Milestones*, 21).
- The stack protector loads the canary from the global
  `__stack_chk_guard` (glibc's AArch64 convention). It is external data
  defined by the C library, so it is always reached through the GOT,
  in the non-PIC model too, which avoids a copy relocation. The canary
  is the top 8 bytes of the body area, below the record and the saves,
  at `x29 − 8` in a dynamic frame. Each epilogue checks it first, with
  its own failure call (`b.eq` over `bl __stack_chk_fail`), rather than
  branching to a shared failure block.
- The generated frames with return-address signing (`FrameConfig.pacRet`)
  sign in every function, leaves included (decision 45, Q6 a), and only
  key A is emitted. The CLI's `--pac-ret` does not add signing: it checks
  and marks the code given, and selects the `autiasp; ret` form for
  `Target.frame`; the `retaa` form is a frame-generation choice. The prologue begins with `paciasp`,
  which signs `x30` with the entry `sp` as modifier. The epilogue
  restores the entry `sp` and the signed `x30` before `autiasp`,
  immediately followed by `ret`, or `retaa` behind the `PAUTH` feature,
  so over-aligned and dynamic frames authenticate with the same
  modifier. `.cfi_negate_ra_state` follows the signing and the
  authentication, keeping the AADWARF64 return-address state exact at
  every instruction.
- `Frame.enter`/`Frame.leave` refine `AAPCS64` call and return
  predicates through a frame invariant, as on x86-64. The contracts are
  stated over the link-register value (`Pac.lr`), for every PAC
  algorithm: with `pacRet`, the return address signed when FEAT_PAuth is
  present and the key enabled, and `ra` itself without FEAT_PAuth or
  with the key disabled. With `pacRet` they ask `PacReady` at entry
  (valid translation ranges, a signable return address, A4, and, for
  the combined `retaa` form only, FEAT_PAuth present; the adjacent form
  is covered without it), and hold with `PSTATE.PACM` clear (A8,
  Kraken's model). The unprotected
  contracts ask each callee to return the PAuth state it was called with
  (A3); the protected compositions ask it only at body entry and at an
  intact exit.
- The hardening rests on these platform assumptions, which nothing here
  discharges (`docs/ASM-aarch64.md` states each where it is used):
  - A3, the PAuth environment: while a signed return address is live,
    the keys stay as they were and the instruction key stays enabled (no
    `PR_PAC_RESET_KEYS` or `PR_PAC_SET_ENABLED_KEYS`), and the address
    regime does not change;
  - A4: return addresses are signable: untagged, and outside the PAC
    field;
  - A5: the guard gap below the stack is page-aligned and at least
    1024 + 4096 bytes, the first gap's bound;
  - A6, authentication failure: what a failed authentication does
    depends on the PAuth level. Kraken raises `pac_fail` at once at
    `autiasp` under FEAT_FPAC or FEAT_FPACCOMBINE, and at `retaa` only
    under FEAT_FPACCOMBINE. Otherwise `pacEpilogue_failed` gives a
    non-canonical target (under `Pac.ValidRanges`). Kraken does not
    check canonicality at fetch, so that alone does not stop a run:
    ruling out a modelled instruction there also takes the unit's code
    at canonical addresses (`Pac.CodeCanonical`,
    `pacEpilogue_failed_outside`), and the run then stutters. Hardware
    without the immediate fault faults at the branch through that value
    instead. A6 is that this branch faults on the platform, which the
    theorems do not show;
  - A7: the resolved `__stack_chk_guard` is readable and constant after
    startup, and the resolved `__stack_chk_fail` does not return;
  - A8: `PSTATE.PACM` is clear at every signing and authentication;
  - BT1–BT4, the BTI bit's (*ELF hygiene*).

**Calls and varargs** (on x86-64; *Calls and varargs on AArch64* below)
- **Shared classifier.** `Call.classify` applies the System V argument
  classification to a whole signature, and it is the single classifier
  shared with the compiler core. It handles:
  - INTEGER, SSE and MEMORY classes, including aggregates whose parts
    fall in different classes;
  - register exhaustion with rollback, when an aggregate no longer fits;
  - stack alignment of arguments;
  - the hidden struct-return pointer, passed in `%rdi` and returned in
    `%rax`;
  - the caller's setting of `%al` (an upper bound on the vector registers
    used) for variadic calls.
- **Varargs.** For a variadic function, the classification of the named
  parameters determines:
  - the register save area;
  - the initial `gp_offset` and `fp_offset`;
  - the address of the first unnamed stack argument. Note that seven named
    `long`s and eight named `long`s both fill the six integer argument
    registers, yet the first unnamed stack argument is at a different
    address.

  `Frame.enter` saves the incoming argument registers into the save area
  before any body code runs. `Varargs.start` initialises a `va_list`, and
  each call to it initialises its own cursor independently. A C `va_arg`
  compiled by GCC must work on the result.

**Calls and varargs on AArch64.** `Call.classify` for AArch64 applies the
AAPCS64 rules as used on Linux, and is likewise shared with the compiler
core:
It follows the ABI's own order: classify each argument's type after
layout (stage B), then allocate registers and stack (stage C).
- **Stage B.** A homogeneous floating-point aggregate (HFA: one to four
  uniquely addressable members of the same floating-point type after
  layout, so a union's alternatives that occupy the same bytes count
  once: a union of two `float[3]` is an HFA of three `float`s), and whose
  size after layout equals the base type's size times that member count
  (so the same union aligned to 16 as a whole, 16 bytes long, is not an
  HFA). Each union alternative must itself be homogeneous, without
  internal padding, before the alternatives' members are combined: a
  union of `double[2]` and `struct { double a; _Alignas(16) double b;
  double c; }` is 32 bytes with four distinct `double` offsets, but its
  second alternative has a hole, so it is not an HFA. An HFA stays one
  whatever its size, so a `struct` of three
  `double`s goes in `d0`–`d2` and is returned there. Only then do the
  size rules apply to other composites: larger than 16 bytes, passed by
  reference to a copy the caller makes, and returned through memory
  whose address the caller passes in `x8` (which, unlike `%rdi`, is not
  an argument register and is not returned); otherwise rounded up to a
  multiple of 8 bytes. Stage B also fixes the marshalled type's
  alignment for stage C, following rules B.6, C.10 and C.14: a
  composite's *natural* alignment (the largest of its members') and an
  alignment modifier on the composite as a whole are different inputs.
  A 16-byte `struct` with one 8-byte member, aligned to 16 as a whole,
  can start in an odd register; with the alignment on its member it
  starts at an even one.
- **Stage C.** Integer and pointer arguments use `x0`–`x7`, and
  floating-point arguments and HFAs `v0`–`v7`, with independent counters
  (NGRN and NSRN). An HFA takes consecutive `v` registers or, when they
  don't all fit, goes on the stack and no later FP argument uses a `v`
  register. A GP argument whose marshalled type has 16-byte alignment
  first rounds NGRN up to even; that rounding is separate from how many
  registers it then takes and from its stack alignment. A composite that
  needs two GP registers when only one is left goes on the stack, and no
  later GP argument uses a register.
- Stack arguments start at 8-byte slots and are aligned to the
  marshalled type's alignment as stage B defined it, up to 16.

There is no `%al` equivalent. For a variadic function, the `va_list` is
the AAPCS64 structure (`__stack`, `__gr_top`, `__vr_top`, `__gr_offs`,
`__vr_offs`). `Frame.enter` saves the general-purpose registers from
NGRN to `x7` and the full 128-bit `q` registers from NSRN to `q7`, using
`stp` of `q` pairs and a single `str q` when the count is odd (both in
the baseline instruction list). The frame layout places each save area
so that its *end* is 16-byte aligned (with one named GP argument the GP
area is 56 bytes, so its start is not), independently of where `sp` is.
`Varargs.start` sets `__gr_top` and `__vr_top` to those ends, `__gr_offs` to
`−8 × (8 − NGRN)` and `__vr_offs` to `−16 × (8 − NSRN)` (NGRN and NSRN
after the named parameters, including GP registers skipped by even-pair
rounding), and `__stack` to the first stack byte after the named stack
arguments. A C `va_arg` compiled by GCC for AArch64 must
work on the result.

**Block operations**
- `Block.copy` and `Block.set` copy or fill a block of memory of known size
  and alignment, between address registers or memory operands, using the
  scratch registers given. Depending on the size, the expansion uses
  unrolled moves or `rep movs`/`stos`.
- The specification states:
  - the readable and writable ranges, and that overlapping ranges are not
    supported for copies;
  - that zero length is allowed;
  - that the direction flag is assumed clear;
  - the implicit `%rsi`/`%rdi`/`%rcx` clobbers;
  - which aliasing between scratch and address registers is allowed. Test
    the accepted aliasing cases explicitly.
- On AArch64 the expansion uses unrolled `ldp`/`stp` of general-purpose
  (or, behind a flag, `q`) registers and a counted loop for large sizes;
  there are no implicit register clobbers and no direction flag.

**Jump tables**
- `Jump.table` performs an indexed jump through a table of labels. The
  table goes in `.rodata`, or holds relative offsets in PIC mode.
- The contract requires the index to be in bounds and the table to be
  present in the memory image under the resolved layout.
- Under `--cet`, the dispatch uses `notrack jmp`, or every target starts
  with `endbr64`.
- On AArch64 the table is always position-independent and its entries
  are signed 32-bit `target − table` differences (`R_AARCH64_PREL32`),
  read with `ldrsw`, added to the table base and branched to with `br`.
  The table base is formed with `adrp` plus `add :lo12:`, since `adr`
  reaches only ±1 MiB. Narrower entries (`ldrb`/`ldrh`, scaled by 4) are
  an optimisation allowed only when the table and every target are in
  the same section and the checker has the layout facts that bound each
  difference as non-negative, in range and a multiple of 4 (the table
  base is 4-byte aligned); otherwise the 32-bit form is used. Under `--bti` every target starts with `bti j`.

**Constant pools**
- `Const.loadFloat` loads a `float`/`double` bit pattern into an `xmm`
  register. It uses `xorps` for +0.0, and otherwise a deduplicated constant
  in `.rodata.cst*`.
- On AArch64 it loads into an `s`/`d` register: `movi d, #0` for +0.0,
  `fmov` with the 8-bit immediate when the value is representable, and
  otherwise `adrp` plus `ldr :lo12:` from a deduplicated `.rodata.cst*`
  entry. Integer constants use `movz`/`movk`/`movn` sequences or a
  bitmask-immediate `mov`, chosen by the encoder's rules, so no literal
  pool in `.text` is needed.
- The contract assumes the loader placed the pool's bytes in memory, which
  is an explicit memory-image condition.

**Builtins.** `Builtin` covers these operations:
- `fabs` and `fneg` on `float`/`double`, via constant masks;
- `fmin` and `fmax` with C99 semantics. Specify the NaN, signalling-NaN
  and signed-zero behaviour, which differs from raw `minsd`;
- conversions between `uint64` and `double`/`float` in both directions,
  handling values ≥ 2^63 correctly;
- conversions between `uint32` and `double`/`float`;
- `bswap16`, and `clz`/`ctz` with a defined result at zero (the operand
  width);
- `trap`.

On AArch64 most of these are single instructions: `fabs`, `fneg`,
`ucvtf`/`fcvtzu` for the unsigned conversions (with the saturation that
`fcvtzu` defines, specified for out-of-range inputs), `rev16`, `clz`
(defined at zero), `rbit` plus `clz` for `ctz`, and `brk #0x3e8` for
`trap`. `fmin`/`fmax` use `fminnm`/`fmaxnm`, whose treatment of
signalling NaNs differs from C99's `fmin`; the specification states the
exact behaviour. The blocks and their proofs exist on both architectures
even where the code is one instruction, so the compiler core has one
interface.

**Select.** `Select` is a conditional move between general-purpose
registers, or between `xmm` registers. On AArch64 it is `csel` or `fcsel`
on a condition the caller's comparison established.

**Atomics.** Kraken's semantics is sequential, so a locked instruction has
the same meaning as its unlocked form. `docs/ASM-x86_64.md` states this
limitation; a concurrency model such as x86-TSO is out of scope. The
building blocks implement the C11 memory orders on x86-64:
- loads are plain `mov`;
- release stores are plain `mov`, and sequentially consistent stores use
  `xchg`;
- read-modify-write operations use `lock`-prefixed instructions, with a
  `cmpxchg` loop for operations x86 has no single instruction for;
- compare-exchange reports success and updates the expected value;
- sequentially consistent fences use `mfence`, and the other fences emit
  nothing;
- sizes above 8 bytes become calls to the `libatomic` entry points. At 16
  bytes that is the default even with `CX16`, as GCC does. The inline
  `cmpxchg16b` blocks need both `CX16` and an explicit opt-in
  (`inline16`), and are correct only when every access to the object uses
  an implementation compatible with them.

On AArch64 the mapping follows the Arm ARM's memory model:
- relaxed loads and stores are plain `ldr`/`str`;
- consume, acquire and sequentially consistent loads are `ldar` (or
  `ldapr` for consume and acquire, behind `RCPC`), and release and
  sequentially consistent stores are `stlr`;
- exchange and the fetch operations on 1-, 2-, 4- and 8-byte objects are a
  `ldaxr`/`stlxr` loop (with the acquire/release halves chosen by the
  order). Behind the `LSE` feature, they are a single LSE instruction,
  after at most one instruction preparing its operand (`neg` for
  `fetch_sub`, `mvn` for `fetch_and`). `fetch_nand`, which LSE lacks,
  stays an exclusive loop. An LSE instruction's destination is always a
  real scratch register, even when the C result is unused: with
  `xzr`/`wzr` as destination some forms lose their acquire semantics, and
  ordering against a later `dmb ishld`;
- compare-exchange on 1-, 2-, 4- and 8-byte objects is a `ldaxr`/`stlxr`
  sequence, with its acquire and release halves taken from the success
  order, or, behind `LSE`, a sequence that uses `cas` with the success
  order's suffix. Both load the expected value, compare, set a full-width
  result, and write the observed value to the expected slot on failure,
  which is x86-64's reporting convention. In the exclusive sequence, the
  strong form retries a failed store-exclusive, and the weak form reports
  it as a failure, so it may fail spuriously. At 16 bytes, weak requests
  use the strong sequence (below);
- relaxed fences emit nothing, consume and acquire fences are `dmb ishld`,
  and release, acquire-release and sequentially consistent fences are
  `dmb ish`;
- 16-byte operations follow the published baseline and FEAT_LSE rows of
  the 128-bit table of the Arm Atomics ABI (`atomicsabi64`). The rows it
  does not publish for those paths are derived, and recorded as derived:
  - consume;
  - the compare-exchange order pairs it omits, and weak compare-exchange,
    which uses the strong sequence;
  - `fetch_sub`, `fetch_xor` and `fetch_nand`;
  - `fetch_and` and `fetch_or`, whose only published rows are for
    FEAT_LSE128.

  A derived compare-exchange takes its acquire and release bits from its
  success order, and a derived fetch operation from its own order:
  - loads: on the baseline architecture, `ldxp`/`stxp` (relaxed) or
    `ldaxp`/`stxp` (acquire and sequentially consistent) loops that store
    the loaded pair back unchanged, because a pair load alone can be torn;
    with `LSE`, a single `casp` (or `caspa`) whose compare and replacement
    pairs are equal. The exclusive loop writes the observed pair back on
    success, and a `casp` whose comparison fails may or may not write it
    back, so a 16-byte load requires 16-byte-aligned, writable storage, as
    the specification states;
  - stores and read-modify-writes: exclusive-pair loops with the ordering
    the table gives, or `casp` loops under `LSE`. The sequentially
    consistent store is `ldaxp`/`stlxp` on the baseline and a `caspal`
    loop under `LSE`;
  - compare-exchange: an exclusive-pair loop that, when the comparison
    fails, still stores the observed pair back before returning it, or
    one `casp` under `LSE`.

- **Other sizes.** Objects whose size `n` is not 1, 2, 4, 8 or 16, with
  `0 < n < 2^64`, call libatomic's generic entry points (`__atomic_load`,
  `__atomic_store`, `__atomic_exchange` and `__atomic_compare_exchange`),
  with the object and the operand buffers pairwise separate. Other
  operations at those sizes are refused, and so are `n = 0` and
  `n ≥ 2^64`.
- **16-byte compatibility.** Every access to a 16-byte object, in every
  unit and shared object, must use an implementation atomic with respect
  to exclusive pairs and `casp`, such as these blocks or a compatible
  inline sequence, and never a lock-based one. This is the user's
  obligation, per object.

Kraken's semantics is sequential on AArch64 too. Its exclusive monitor is
a sequential abstraction of the Arm ARM's (DDI 0487 M.d), for arm64 Linux
at EL0 without FEAT_LSE2, and part of the observed state that clobber sets
name. The model admits every outcome the Arm ARM permits there. Where it
admits more, the extra outcomes are documented as a deliberate sound
over-approximation; where it does not model a case, the run stops with a
"not modelled" error, which every contract excludes.
- An exclusive load sets a reservation of its address, its access size,
  whether it is a pair, and its TagChecked property (whether its base is
  not `sp`). `ldxp` and `ldaxp` of two X registers are two 64-bit reads
  under one 16-byte reservation and one alignment check; `stxp` and
  `stlxp` are one access.
- An exclusive access with an `sp` base first checks `sp`'s 16-byte
  alignment, and faults if it is misaligned, because Linux sets
  `SCTLR_EL1.SA0`. Kraken's ordinary `sp`-based accesses do the same.
- An exclusive access through a pointer with a nonzero top byte, or whose
  span is not wholly in memory, is not modelled. Kraken models
  top-byte-ignore nowhere, and exclusives on device memory are
  IMPLEMENTATION DEFINED (B2.12.2).
- A store-exclusive whose reservation matches exactly (same address,
  size, pair and TagChecked) and whose access is aligned has an outcome
  the environment chooses. This is a labelled demonic choice, taken
  before its validity checks: it passes, checks the store's write
  permission and stores with status 0, or fails with status 1, with or
  without checking that permission. Only such an attempt has the label.
- A matching misaligned store-exclusive faults. An aligned store-exclusive
  with no reservation fails with status 1. A misaligned one without an
  exact match never stores; the order of its alignment and monitor checks
  is IMPLEMENTATION DEFINED, and QEMU and the hosted Neoverse N2 took
  different orders, so the model admits both, as an unlabelled choice:
  the alignment fault, or status 1.
- A store-exclusive whose reservation is of another address, size,
  register count or TagChecked property is CONSTRAINED UNPREDICTABLE
  (B2.12.5). Its status is UNKNOWN, and so are the bytes the Arm ARM
  names for each case, whether or not it stores. After another address the
  reservation is UNKNOWN too. A misaligned one never stores. A mismatch of
  register count may also abort. The model admits each of these outcomes
  as an unlabelled choice, with no granule limit. Generated code never
  produces such a pair.
- UNKNOWN memory holds a fresh value on each read until it is written.
  Bytes a device callback writes back with the value it saw stay UNKNOWN,
  a documented over-approximation.
- The register overlaps the Arm ARM makes CONSTRAINED UNPREDICTABLE, such
  as `ldxp` with equal destinations or a status register that is also a
  transfer or base register, have each permitted outcome as an unlabelled
  choice: UNDEFINED, a no-op, or an UNKNOWN value or address. Generated
  code never produces them.
- Every store-exclusive that does not fault clears the reservation, unless
  its outcome leaves it UNKNOWN. A path that never attempts the
  store-exclusive, such as a compare-exchange's mismatch exit, may leave
  the reservation set.
- `clrex` clears the reservation. A call may clear it too, so every call's
  summary clobbers it.
- A failed `cas` or `casp` may or may not write the observed value back,
  as the Arm ARM allows.

The model's restriction is documented in `docs/ASM-aarch64.md`, and no
proof about other exclusive sequences relies on it as an architectural
guarantee: ordinary stores and LSE operations leave the reservation in
place, where the Arm ARM lets an ordinary store, a `cas` or a `casp` clear
it.

Blocks whose emitted code retries a store-exclusive are `Progressing`:
each public constructor returns a `Progressing` fragment, or a plain
`Fragment` with a theorem tying it to one. These blocks are:
- the baseline exchange and fetch-op loops at 1–8 bytes;
- `fetch_nand` at 1–8 bytes, on both the baseline and the `LSE` path (LSE
  has no nand);
- the strong compare-exchange at 1–8 bytes on the exclusive path;
- every baseline 16-byte row.

Their contracts are stated on the modelled runs of Kraken's effect tree,
under every resolver satisfying the block's requirement. In those runs, a
fault or missing memory is a rejection, and permission requirements are
traversed as Kraken's `Effects.All` traverses them. Both guarantees are
about the runs from a state satisfying the block's precondition:
- **Safety, with no progress premise.** No finite prefix of a modelled run
  up to and including the block's first stop reaches a rejection, and the
  block's invariant holds at every state of the prefix, the stop included.
  Before the stop, the run stays in the block's code (confinement). At the
  first stop, the postcondition and the clobber guarantee also hold.
- **Termination, under a rely.** Every maximal modelled run in which this
  invocation's store-exclusives take the labelled failure outcome only
  finitely often reaches the first stop. That condition is an explicit
  platform and environment premise, not an architectural guarantee: the
  Arm ARM promises progress of conforming exclusive loops only without
  FEAT_LSE, and only for at least one contending PE. The generated loops
  follow a stricter rule than its conformance conditions, and are checked
  against it.

In the sequential model, every other block is total from its precondition,
which includes its alignment, register-distinctness and buffer-separation
premises: the narrow weak exclusive compare-exchange, the LSE operations,
the single-`casp` rows and the `ldp`–`casp` loops. The libatomic calls and
the TLS descriptor call keep their callee contracts as premises.

Each block's sequential contract is proved, on both architectures. The
correctness of the memory-order mapping across threads is tested, not
proved.

**Thread-local access.** `Tls.address` computes the address of a
thread-local symbol. The model is chosen from the code model and the
symbol's binding and preemptibility:
- **local-exec** (`%fs:sym@tpoff`), for non-preemptible definitions in
  executables, including PIE;
- **initial-exec**, for executables referencing external TLS. It loads the
  thread-pointer *offset* from the GOT (`sym@gottpoff(%rip)`) and adds the
  `%fs` base. Shared libraries may use it only with an explicit opt-in
  flag, because it needs static TLS space;
- **general-dynamic and local-dynamic**, in shared libraries. These call
  `__tls_get_addr`, with the instruction padding the ABI prescribes for
  linker relaxation.

On AArch64 the thread pointer is `TPIDR_EL0`, read with `mrs`, and the
models are:
- **local-exec**: `add` of `:tprel_hi12:` and then `:tprel_lo12_nc:` to
  the thread pointer. That form reaches thread-pointer offsets in
  [0, 2^24); the link model states the bound on each reference's resolved
  `TPREL(S + A)`, which includes the TCB and alignment padding SYSVABI64
  places before the executable's TLS block, and the block takes it as a
  precondition. No local-exec reference can be shown in range from one
  unit, so the checker accepts every otherwise valid one and reports them
  all in one informational note per unit. The note gives each reference's
  lower bound where the unit shows one, and flags a bound that already
  reaches `2^24`. The checker still exits 0. It refuses local-exec under
  `pic`, because `ld -shared` can accept it silently: GNU `ld` was
  observed to accept references to the unit's own definitions and to an
  undefined weak symbol, though it refuses others. The checker also
  refuses an undefined weak TLS symbol and a name that is not a TLS
  symbol, and requires both local-exec relocations to carry the same
  symbol and addend. The link oracle checks the resolved offsets;
- **initial-exec**: `adrp :gottprel:` and `ldr :gottprel_lo12:` of the
  offset, added to the thread pointer, with the same opt-in rule for
  shared libraries, which on AArch64 is the `Target.iePic` API field (with
  no CLI or JSON flag, as on x86-64);
- **general-dynamic**, in shared libraries, through TLS descriptors: the
  contiguous sequence `adrp x0, :tlsdesc:sym`,
  `ldr x1, [x0, :tlsdesc_lo12:sym]`, `add x0, x0, :tlsdesc_lo12:sym`,
  `.tlsdesccall sym`, `blr x1`, exactly as SYSVABI64 prescribes so the
  linker can relax it. The resolver returns the symbol's offset from the
  thread pointer, not its address, so the block then adds the thread
  pointer. The resolver may clobber `x0`, `x1`, `x30` and NZCV and
  preserves every other register; the block reads the thread pointer into
  `x1` after the call, so its clobber set is exactly those plus the
  destination register and the exclusive monitor, which the resolver, like
  any callee, may clear. Local-dynamic is emitted as general-dynamic.

  The resolver's contract is stated over an opaque, byte-level loader
  region `Lp`: the bytes the resolver and its callees may change, other
  than the stack below `sp`. At the call (`TlsDescEntry`), memory is the
  filled descriptor, `n` bytes of stack below `sp`, the caller's frame and
  the loader's memory, and the first three lie outside `Lp`. At the return
  (`TlsDescRet`), the thread's TLS state extends the old one on the
  model's modules and is current, `x0` is the symbol's offset from the
  thread pointer, the other registers are as `tlsDescClobbers` allows, and
  memory is the same descriptor, stack and frame, with the loader's memory
  changed in any way within `Lp`. The contract promises the address, not
  the memory there: a continuation that dereferences it needs its own
  premise owning the variable's bytes, as for static TLS. It can be met
  (`tlsDescRet_exists`). The stack allowance, 4096 bytes below a
  16-byte-aligned `sp`, is a stated platform assumption about glibc's
  resolver, in `docs/ASM-aarch64.md`.

**JSON macro requests.** For non-Lean backends, the JSON program format may
contain named requests such as `{"block": "copy", ...}`. The decoder
resolves each request by calling the building block, and the request
appears nowhere in the Lean program type.

## Inline assembly blocks

A C compiler's inline assembly reaches this library as an `InlineAsm`
item. It holds the template, with operands already substituted by the
compiler as registers, memory operands or immediates, together with the
declared clobbers:
- **Parsing and checking.** Parse the substituted text with Kraken's
  parser for the target architecture into real instructions. If the text is outside Kraken's syntax,
  reject the block with a diagnostic; never pass text through unchecked.
  The parsed instructions then go through the same checker and encoder as
  everything else.
- **Contract.** The block carries a *trusted* contract: which registers,
  flags and memory it may read and write, taken from its declared
  operands and clobbers. Provide a checked test that the parsed
  instructions' syntactic footprint lies within the declared clobbers.
  This is not a proof of the block's behaviour; the compiler core's
  theorem treats the block as an external event.
- **Excluded passes.** The peephole pass and CFI generation treat the
  block as opaque. The block must not change the stack pointer (`%rsp`,
  or `sp` on AArch64), and the check above enforces this.

## Encoder and checker

- **Encoder.** `Encode : Arch.Instr → Except EncodeError Fragment`, one
  per architecture.
  - A fragment is bytes with placeholder fields, plus fixup records
    (offset, width, relocation kind, symbol, addend). The fragment type is
    shared.
  - On x86-64 it is written from the SDM's opcode tables: legacy
    prefixes, REX, opcode, ModRM, SIB, displacement and immediate. Branch
    sizes (short or near) are chosen by a layout fixpoint.
  - On AArch64 it is written from the Arm ARM's encoding index: every
    instruction is one 32-bit little-endian word. The encoder owns the
    logical-immediate (bitmask) encoding, the scaled and unscaled offset
    choices, and the shifted 12-bit immediates. Conditional branches
    whose target is out of range (`tbz` ±32 KiB, `b.cond`/`cbz` ±1 MiB)
    are rewritten by the layout fixpoint into an inverted branch over a
    `b`. `b.al` and `b.nv` (both always taken) are normalised to `b` and
    never inverted. A local target beyond the `b` range (±128 MiB) is a
    checker error with a diagnostic: the linker may not insert a veneer
    for a branch to a label in the same input section.
- **Checker.** A form is accepted exactly when `Encode` succeeds and its CPU
  features are enabled. This replaces any hand-written list of encodable
  forms. Examples of forms that must be rejected: on x86-64, `%ah` with a
  REX prefix, `%rsp` as an index, and `%sil` without REX; on AArch64, an
  arithmetic immediate that isn't 12 bits (optionally shifted by 12), a
  logical immediate that isn't a bitmask pattern (including all-zeros and
  all-ones), `sp` where the encoding means `xzr`, a misaligned scaled
  offset, and a writeback whose base is also a transfer register.
- **Decoder.** `Decode` maps bytes at a given PC to a normalised, resolved
  instruction and its length (always 4 on AArch64). Prove that `Decode` inverts `Encode` on
  normalised, resolved instructions. Symbols, expressions and alias
  spellings can't be recovered from bytes, so the inverse is stated after
  normalisation.
- **Independent check.** An encoder and decoder that agree with each other
  can still share a wrong opcode. CI therefore also compares the encoder
  with GNU `as` for each architecture (see *Testing*).
- **Phase-safe API.**
  - `check : Target → Program → Except (Array Error) CheckedProgram`;
  - `print : CheckedProgram → String`;
  - `encodeObject : CheckedProgram → Except Error ByteArray`, once
    direct ELF output exists.

  Decoded JSON goes through the same `check` entry point.

## Peephole optimisation

`Peephole : CheckedProgram → CheckedProgram` is optional (`--peephole`) and
runs after the building blocks. It is proved to refine its input with
respect to an explicit *observation relation*:
- what the relation compares: the final register and memory state at each
  function exit and at each call, the sequence of external calls, and
  memory;
- what it ignores: registers and flags that a checked liveness analysis
  shows to be dead;
- how it treats code addresses: as abstract labels. The pass refuses to
  change any code whose numeric address escapes, for example through a
  jump-table entry or a data word that refers to an instruction address
  other than a label.

The flag liveness analysis is checked rather than trusted, and it tracks
every flag individually, AF and PF included. Initial rules, each with its
exact side condition:
- `mov $0, r` becomes `xor r, r`, when all flags are dead;
- `cmp $0, r` becomes `test r, r`, when AF is dead. The two differ only on
  AF;
- an `add` or `sub` by ±1 becomes `inc`/`dec`, when CF is dead (and only
  under a size-optimisation flag);
- three-operand and scaled adds become `lea`, when the flags the `add`
  would have written are dead (`lea` writes none);
- redundant `mov r, r` is deleted, and so is a `movl r32, r32`
  zero-extension of a register already known to be zero-extended;
- a `jmp` to the immediately following label is deleted;
- a `jcc` over a `jmp` becomes the inverted `jcc`.

On AArch64 the liveness analysis tracks N, Z, C and V individually, and
the initial rules are:
- redundant `mov x, x` is deleted, and so is a `mov w, w` of a register
  whose upper half is known to be zero;
- `cmp x, #0` followed by `b.eq`/`b.ne` becomes `cbz`/`cbnz`, when the
  flags are dead after the branch;
- `tst x, #(1 << n)` followed by `b.eq`/`b.ne` becomes `tbz`/`tbnz`,
  under the same condition;
- a `b` to the immediately following label is deleted, and a `b.cond`
  (other than `al`/`nv`) over a `b` becomes the inverted `b.cond`.

Every rule that shortens a branch's reach (to `cbz`, `tbz` or a
`b.cond`) is followed by the checked branch relaxation, so the result is
always encodable; the rule's proof covers the relaxed form.

The observation relation, the refinement theorem's statement and the
rule framework are shared; each architecture proves its own rules.

## Link model

Kraken already resolves labels and label differences, and models symbolic
data words. Extend this, in the Kraken fork or as a wrapper here, into a
*link model*:
- a symbol table recording each symbol's binding, visibility, whether it
  is defined here, whether it is preemptible, and its address;
- a GOT, as a memory region whose slots hold resolved symbol addresses;
- PLT calls, as calls to the resolved target. An interposed definition
  takes precedence over the local one, as the ELF preemption rules say;
- the meaning of every relocation kind used, as `S + A − P` arithmetic and
  its variants, with a range condition for each field. On AArch64 this
  includes page arithmetic (`Page(S + A) − Page(P)` for `adrp`, ±4 GiB),
  the `:lo12:` kinds with their alignment condition (a `:lo12:` load of
  8 bytes needs `S + A` to be 8-aligned), the 26-bit branch range with
  the linker's veneer and PLT routing as an explicit assumption, and the
  TLS-descriptor kinds;
- TLS blocks, the thread pointer, and the module and offset pairs used by
  `__tls_get_addr`;
- explicit loader assumptions: the image is mapped as laid out, and the
  GOT is filled before code runs. On AArch64 the hypotheses in Lean are
  these:
  - the second assumption, as `GotFilled`, and for thread-local storage
    `GotTprelFilled` and `TlsDescFilled`;
  - the thread's TLS state, `ThreadTls.Wf`, with the thread pointer in
    `tpidr_el0`, which every TLS access requires. Its static-offset
    equation applies to definitions with a static TLS offset
    (`M.tprel l = some o`), which local-exec and initial-exec both
    require, initial-exec independently of its GOT slot;
  - the placement of the unit's own labels (`hplace`).

  That the model's addresses are the linked image's is a documented,
  unformalised assumption, tested empirically by the link oracle and
  `tests/aarch64/veneer.sh`. The theorem about a TLS access's linked bytes
  transfers a model run to the image, under the premises in its statement.
  The key ones are:
  - the checked program's site-specific relocation fit;
  - that the image's words at the sequence are the model-resolved words,
    placed where the model places them;
  - the whole precondition of the model theorem it transfers, which
    includes the resolver's agreement with the model on the access's
    references (present lookups), `ThreadTls.Wf` and the thread pointer, a
    static offset for local-exec and initial-exec, `GotTprelFilled` for
    initial-exec, and for the descriptor call `TlsDescEntry` and the
    resolver's contract `TlsDescRet`, with their 16-byte-aligned `sp`
    and stack allowance.

  A linker-relaxed sequence is tested, not proved.

Prove these with it:
- **Lowering.** For every reference kind, the code emitted for non-PIC,
  PIE and PIC computes the same address under the link model. The same
  holds for the TLS access sequences. On AArch64 the theorems exclude
  calls with an addend, the first call through a lazily bound PLT
  entry, PAC-enabled PLT entries, IFUNC bindings, BTI enforcement,
  calls that bypass a canonical PLT entry, and access permissions
  (`docs/ASM-aarch64.md`, "The lowering theorems"). BTI enforcement stays
  excluded, because Kraken checks no landing pad (`docs/KRAKEN.md`, L4).
  Milestone 21 narrows the gap in this repository with the BTI check's
  soundness against its specification (`btiIssues_sound`), the entry
  pad of every function `Frame.functionWith` emits with `opts.bti`
  (`functionWith_entry_compat`; the default `Frame.function` adds no
  pad of its own: its entry is a pad with `pacRet`'s `paciasp`, or when
  the body itself starts with one)
  and the
  checked dispatch's landing on a `bti j` already after the selected
  case's label, in linked code with the table image resolved and an
  index in bounds (`Jump.dispatch_lands_compatible`), under BT1–BT4.
- **Range.** Every relocation is representable under the premises stated
  in the range theorem. The checker's code-model rules establish its
  structural premises: which relocation kinds may appear, and in which
  code models. The fit of each value is a premise, as the conditions below
  state, discharged by the code-model assumptions or, where stated, by the
  user. For local-exec TLS, the premise is the bound on the resolved
  `TPREL(S + A)`, which depends on the link. So the checker accepts every
  otherwise valid local-exec reference with a note (*Thread-local
  access*), and the link oracle checks the resolved offsets. For example,
  there are no `32S` absolute references in PIE or PIC. Each PC-relative
  `S + A − P` fits in 32 bits under the small-model assumption that all
  symbols lie within ±2 GiB. On AArch64, the theorem uses the
  per-relocation, addend-inclusive conditions of *Code models*, each
  measured to the relocation's actual target as AAELF64 defines it:
  `Page(S + A) − Page(P)` for a direct `adrp`, and the page of the GOT
  slot or TLS descriptor for `:got:`, `:gottprel:` and `:tlsdesc:` (so a
  preemptible symbol far away in another DSO is fine when its slot is in
  range). The GOT, initial-exec and descriptor kinds (and their `:lo12:`
  companions) require a zero addend, as AAELF64's `GDAT`, `GTPREL` and
  `GTLSDESC` operations do, and the checker rejects a nonzero one. Each
  fixup's bound, addend included (a delta in [−2^32, 2^32), a 32-bit
  PC-relative word in range, a branch's range or veneer condition), is a
  premise of the theorem (`RelocKind.InRange`). Neither `ld` nor the
  checker checks the reach of `ADR_GOT_PAGE`, so that bound is the user's
  to guarantee. A scaled `:lo12:` access meets its alignment condition:
  the theorem discharges it for the program's own labels and common
  symbols, and for any other name it is a premise the user must guarantee.
  The scaled `ldr` forms of `:gottprel_lo12:` and `:tlsdesc_lo12:` access
  the selected GOT slot or descriptor, whose 8-byte alignment the link
  model gives, whatever the placement of the thread-local object itself.
  The `add` form of `:tlsdesc_lo12:` is unscaled, and has no alignment
  condition.

The link model's structure (symbol table, GOT, preemption, TLS blocks,
loader assumptions) is shared; each architecture supplies its relocation
kinds, their arithmetic and its lowerings.

## Outputs and interface

- **Library API.** The building blocks, `check`, `print`, `Peephole` and
  `encodeObject`, plus a convenience function `emit` that runs the whole
  pipeline.
- **JSON.** A versioned JSON encoding of `Program`, with a JSON Schema
  checked into the repository.
  - Unknown versions are refused.
  - Fixtures are validated against the schema *and* decoded by the Lean
    decoder. The schema alone can't check symbol resolution or operand
    legality.
  - Encoding and decoding round-trip.
- **Determinism.** The same program produces byte-identical output,
  including constant-pool labels and their deduplication order.
- **CLI:** `lean-verified-asm input.json -o out.s --target=x86_64|aarch64
  [--pic|--pie] [--features=...] [--cet] [--bti] [--pac-ret]
  [--stack-protector] [--assume-copy-relocs] [--assume-canonical-plt]
  [--peephole] [--emit=asm|obj] [--decls-at-use]`. The JSON program
  records its target too; a mismatch is an error. `--cet` is x86-64
  only; `--bti` and `--pac-ret` are AArch64 only (exit 1 on x86-64).
  Each checks the program and sets its bit of the property note when its
  check passes. Otherwise the bit is omitted and the reasons are printed
  on stderr, with exit 0 either way, as `--cet` does for SHSTK.
  `--stack-protector` is supported on both targets: a return without the
  canary check is exit 4. `--decls-at-use` is a printing option:
  when object output is selected (`--emit=obj`) it is a usage error
  on either target (exit 1). On AArch64, once the usage checks pass,
  `--emit=obj` and `--peephole` are refused as not yet supported
  (exit 2; milestone 22).
- **Direct ELF output** (`--emit=obj`). It writes an ELF relocatable object
  directly:
  - the sections and the symbol table;
  - `.rela.*` from the encoder's fixups, with branch sizing;
  - `.eh_frame` from the CFI;
  - `.debug_line` from `.loc`;
  - on AArch64, the mapping symbols AAELF64 requires: in every section
    that contains instructions, one at offset 0 (`$x`, or `$d` if the
    section starts with data) and one at each switch between code and
    data, each a local `STT_NOTYPE` symbol of size 0; code sections and
    every instruction are 4-byte aligned.

  `as` stays the default until the object path passes every harness.

## Working with Kraken

- **Never act on the upstream repository.** Agents do not open PRs,
  issues or comments on `AeneasVerif/kraken`, and do not push to it. Only
  the human maintainer of this project does.
- **Work on a fork.** Every change to Kraken goes on a fork
  (`kim-em/kraken`, created if missing). Each change is a small topic
  branch rebased on upstream `main`, one instruction family or
  machine-state extension each. Each covers AST, parser, printer and
  semantics, with Kraken's fuzzing and tests, and follows its
  `GUIDELINES.md` and `CONTRIBUTING.md`, including double-checking
  semantics against the SDM or the Arm ARM. The extensions are:
  - on x86-64: missing instructions and the `lock` prefix; segment
    overrides and `fs_base`;
  - on AArch64: the SIMD and FP register file, FPCR/FPSR, the scalar FP
    instructions, the missing addressing modes, acquire/release,
    exclusive and LSE atomics with an exclusive monitor, `dmb`,
    `TPIDR_EL0`, the BTI and PAC hints, `brk`/`udf`, and the `AAPCS64`
    contract's FP-register preservation and stack arguments;
  - if Kraken wants them, the encoders and the link model.

  Merge the topic branches into the fork's integration branch, which this
  repository pins. Never carry a semantics change only in this
  repository.
- **Offer PRs to the human at the right moments.** When a topic branch is
  complete, the agent stops and offers it to the human as a proposed
  upstream PR. A branch is complete when it is self-contained and passes
  Kraken's CI on the fork, and its semantics has been double-checked
  against the SDM or the Arm ARM. The offer gives:
  - the branch;
  - a proposed title and description, including the disclosure of
    automatically generated content that Kraken's `CONTRIBUTING.md`
    requires;
  - what the change unblocks here.

  Batch offers where that is natural. Don't offer half-finished work.
  The agent then keeps working from the fork, whatever the human
  decides.
- **Track everything in `docs/KRAKEN.md`.** Record each fork change: its
  branch, its status (on the fork, offered, opened upstream by the human,
  or merged), and any upstream review feedback the human relays. Rebase
  the fork on upstream regularly. When upstream review changes a merged
  design, follow upstream.
- **Program structure.** Kraken does not model sections, symbol
  attributes, relocations or code models. Define these here, as a wrapper
  around Kraken's `Program` and `Layout`. If Kraken later gains an
  equivalent, switch over to it.

## Proofs

Required:
Every result below is required for both architectures, unless it names
one.

- **Building blocks.** Each one meets its contract (see *Verified building
  blocks*):
  - the frame layout properties, and the prologue/body/epilogue
    composition through the frame invariant, refining `SysV.Call` and
    `SysV.Ret` on x86-64 and the `AAPCS64` call and return predicates on
    AArch64. On AArch64, a trace-level function contract,
    `FunctionContractP`, also covers bodies that contain a block retrying
    a store-exclusive, or that call a callee proved only under such a
    rely. It holds under the premises in its statement. The key ones are
    the frame's, the body's proof, each callee's trace-level contract, the
    continuation after each call, whether the call is taken or skipped,
    and `ReturnsOnce`: no state before the activation's own epilogue `ret`
    is at `ra` with the entry stack pointer. That premise forbids an early
    return. That the return happens is the liveness conclusion below.
    Under them:
    - no finite prefix of the invocation's run, up to and including that
      return, reaches a rejection. Each state keeps the invariant of its
      trace segment: the frame invariant in the body, and the prologue's
      and epilogue's partial save-slot invariants. Step 20.14b supplies
      the frame traces and their segments (`FnSegments`). Step 20.14d,
      "Frame states", states the per-state save-slot and stack-pointer
      facts over them. In a call segment,
      which covers the routing, any veneer and the callee's activation,
      recursive ones included, the unwind cells are preserved and the
      applicable `StaysOut` condition holds. 16-byte stack alignment holds
      throughout;
    - the state that return reaches, at `ra` with the entry stack pointer,
      satisfies the `AAPCS64` return predicate;
    - every maximal modelled run in which the invocation's
      store-exclusives, including those in executed calls, take the
      labelled failure outcome only finitely often reaches that state. The
      rely covers the whole invocation;
  - the dynamic area: static slots addressed from the frame pointer are
    unaffected by allocation, and a release that does not trap restores
    the mark;
  - the protected and dynamic compositions, which have normal and
    terminal outcomes. On AArch64, from a body that reaches a protected
    exit with `CanaryExit` and `K v` (with the canary intact, also the
    frame invariant, `Q` and `KeysKept`; with it overwritten, in a
    dynamic frame, `Sk`), a protected function returns when the canary
    is intact and reaches the exit's `bl __stack_chk_fail` otherwise. On
    x86-64, for dynamic frames only, the body must end in `FrameInvD`
    with the guard and the `%fs` base kept and `Q`, on either path; the
    function then returns when the canary is intact and otherwise stops
    at the shared failure label, before its call. On AArch64 a dynamic body, protected or
    not, may also stop at an allocation's or a release's trap; x86-64's
    compositions have no trap outcome, and its release does not check
    the mark. Every outcome takes the entry premise that the frame and
    the reservation fit below the entry `sp`, without wrapping; the
    reservation holds the live blocks and the callees' needs. On
    AArch64 an intact exit's invariant (`FrameInvD`, with `BlocksOk`)
    keeps the live blocks within it; x86-64's `FrameInvD` bounds `%rsp`
    below the slot area and tracks no blocks or marks. On
    AArch64 the dynamic function contract has a trace-level form too.
    The trace-level form for protected frames is not proved yet
    (*Milestones*, 21);
  - on AArch64, the probe coverage of the prologue (the first gap from
    the caller's touch, and the 4 KiB stride) and of every dynamic
    allocation (the stride from its starting `sp`), and the caller's
    1 KiB guard at the own calls of every unprotected function
    `Frame.function` emits, under its body contract and, in a dynamic
    frame, `x29` the frame pointer at the body's start;
  - on AArch64, with FEAT_PAuth, that a signed epilogue reaches its
    authenticating instruction from whatever `x30` it restored, and that
    a failed authentication, under the translation-range premise
    (`Pac.ValidRanges`), faults at once or branches to no directive's
    address of a unit whose code is at canonical addresses
    (`Pac.CodeCanonical`, `pacEpilogue_failed_outside`). These are
    Kraken runs. Their hardware reading also needs A6, A8, no EL2 or EL3
    trap of the PAuth instructions, BTI-compatible entry to the
    authentication, GCS off or its check met, and the epilogue laid out
    as AArch64 instructions (`A64Layout`: 4 bytes each, at multiples of
    4, which `WellFormedLayout` and `CodeAt` do not give)
    (`docs/ASM-aarch64.md`);
  - `Varargs.start` produces a `va_list` that matches the classification
    of the named parameters;
  - `Block.copy` and `Block.set` are correct for every size and
    alignment;
  - `Select` and every `Builtin` compute the specified function;
  - `Const.loadFloat` loads the specified bits;
  - `Jump.table` jumps to the indexed label, in relative form on both
    architectures and also in absolute form on x86-64;
  - the sequential contract of every atomic block.
- **Encoder.** `Decode` inverts `Encode`. The checker accepts a form
  exactly when encoding succeeds and the form's features are enabled. On
  AArch64 this includes the round trip of the logical-immediate
  encoding.
- **Link model.** The lowering and range theorems (see *Link model*),
  including those for the TLS sequences.
- **Peephole.** Every rule refines its input under the observation
  relation.

**Proof feasibility first.** Before committing to the schedule, prove three
results against the pinned Kraken, using its `kstep` examples:
- a prologue, body and epilogue composition;
- a constant-pool load;
- a relative jump-table dispatch.

Do the same against `Kraken.AArch64` before the AArch64 building blocks
(milestone 14): an AAPCS64 prologue/body/epilogue with a frame record, an
`adrp`/`ldr :lo12:` load from a pool under a resolved layout, and an
`adr`/`ldrsw`/`add`/`br` table dispatch.

ELF loading and CFI correctness don't follow from a machine-state triple,
so they are covered by the link model's loader assumptions and by tests.
Where a proof needs Kraken features that don't exist yet, add them on the
Kraken fork first.

**Floating point.** Kraken's scalar SSE semantics, added on the fork,
must be defined using `github.com/kim-em/lean-x86-float`. That library
depends only on Lean core and `Std`, and gives bit-exact SSE results,
including NaN payloads. It also proves the theorems the builtin proofs
need, such as the unsigned-conversion sequences. When offering the first SSE
branch to the human as an upstream PR, propose this dependency in the PR
description. If the Kraken maintainers would rather not take it, write the semantics their way and prove it equal to `lean-x86-float`'s
definitions here. Kraken has no MXCSR state. Every floating-point theorem
assumes the default environment (round to nearest even, exceptions masked,
no DAZ or FTZ), and `docs/ASM-x86_64.md` says so.

On AArch64, Kraken's scalar FP semantics, also added on the fork, must
be equally bit-exact, defined using `lean-x86-float`'s AArch64 profile,
which shares the IEEE core with its x86 profile and adds Arm's rules.
When offering the first AArch64 FP branch upstream, propose the
dependency as for SSE, with the same fallback. The Arm
differences that matter are NaN selection across operands, the
default-NaN mode, saturating float-to-integer conversion, and
`fmin`/`fmax`/`fminnm`/`fmaxnm`. Every AArch64 floating-point theorem
assumes Linux's default FPCR (round to nearest even, no flush-to-zero,
default-NaN off, traps disabled), and `docs/ASM-aarch64.md` says so.

## Integration with the compiler core

- **Early end-to-end check.** As soon as the compiler core's skeleton
  exists, and as a gate on finishing milestone 2, put one program through
  the actual compiler core and this library: two translation
  units, an external call and initialised data. Settle who carries symbol
  names, fresh identifiers, definition and visibility facts, sections and
  target options across the interface. The adapter lives on the core's
  side, and this library's public types stay independent of the core.
- **Shared contracts.** The core and this library share one argument
  classifier and one frame-layout contract per architecture.
- **Both targets.** The interface is the same for both architectures: the
  core picks a target and gets that target's building blocks, which have
  the same shape except for the differences *Verified building blocks*
  records. Whether and when the compiler core targets AArch64 is its own
  plan's decision; this library provides it either way.
- **Acceptance test.** Generate a function signature with:
  - an aggregate whose parts fall in different classes;
  - a hidden struct-return pointer;
  - an argument spilled to the stack.

  Compile calls with it in both directions, on each architecture:
  generated code calling GCC, and GCC calling generated code. On
  AArch64 the signature also has an HFA, a composite over 16 bytes
  (passed by reference) and an even-register-pair argument. Cover a variadic version driven by the
  same classifier. Check:
  - the `%al` setting (x86-64);
  - the entry-time register saves;
  - every argument and return value;
  - the unwind rows at intermediate instruction addresses.

## Testing

Everything below runs in CI, for each architecture, natively on that
architecture's runner (and under QEMU user mode in the local gate; see
*Ground rules*). Test programs written for this repository go under
`tests/` (Apache-2.0). Where an item below names an x86-64 feature, the
AArch64 run tests its counterpart: BTI and PAC for CET, `bti j` for
`notrack`, TLS descriptors for `__tls_get_addr`, `ldaxr`/`stlxr` and LSE
for `lock`, and the AAPCS64 classifier for the System V one.

1. **Encoding oracle.**
   - **Instances.** For every instruction and every operand form it
     supports, generate instances: exhaustively for registers, and
     randomly for immediates and displacements, including boundary
     values.
   - **Text path.** Print the instances and assemble them with `as
     --fatal-warnings` for the architecture. Disassemble with `objdump -dr` and read the
     relocations with `readelf -r`. The decoded instructions, branch
     targets and relocations must equal the originals, after documented
     alias normalisation.
   - **Bytes.** The encoder's bytes and fixups must equal `as`'s output,
     modulo documented alternative encodings (for example `disp8` versus
     `disp32`, or `89 /r` versus `8b /r`). Where the encodings differ, the
     two must decode to the same instruction. AArch64 has almost no
     alternative encodings; each one accepted (for example a scaled
     versus unscaled offset that both fit) is listed.
   - **Rejection, three ways.** Test genuinely unencodable forms, forms
     that need a disabled feature, and unsupported forms separately.
     Assert that `as` rejects a sample of the first kind only, since it
     accepts the other two.
2. **Data oracle.** Assemble random data sections. Compare, per symbol:
   - its extent and defined bytes, using `objdump -s`;
   - its normalised relocation target and addend, using `objdump -r`;
   - its attributes, using `readelf -s`.

   Handle `.bss`, `.tbss`, common and undefined symbols explicitly.
3. **ABI harnesses.** These are executable tests linked with C code
   compiled by GCC.
   - **Frames.** Generate functions with random frame descriptions,
     callee-saved sets (including `d8`–`d15` on AArch64), red-zone leaves
     (x86-64), over-aligned slots and calls back into C. A C harness checks that:
     - callee-saved registers survive;
     - the stack is aligned at each call;
     - `_Unwind_Backtrace` unwinds through every frame.

     Separately, compare the unwind rows from `readelf
     --debug-dump=frames-interp` with the frame description, at every
     instruction address. gdb is optional in CI.
   - **Calls and varargs.** Run the acceptance test from *Integration with
     the compiler core* on random signatures, in both directions. A
     generated variadic function passes its `va_list` to a C function
     that reads a random mix of `int`, `long`, `double`, pointer and
     aggregate arguments, with repeated `va_start` and with `va_copy`.
     Every value must come through correctly.
   - **Block copy and set.** All sizes 0–512 and alignments 1–16, with
     canary bytes around non-overlapping buffers. Include the permitted
     aliasing between scratch and address registers.
   - **Builtins.** Compare each builtin with the C library or the GCC
     result on edge values and on random values:
     - edge values include NaNs (quiet and signalling), ±0 and
       infinities;
     - for the 2^63 boundary, use the floats adjacent to 2^63 rather than
       2^63 ± 1, which both round to 2^63;
     - test `clz`/`ctz` at zero against the defined result, since GCC's
       builtins are undefined there;
     - compare float-to-integer conversions only for in-range inputs.
   - **Jump tables:** dense switches executed in all three code models,
     with and without `--cet`.
   - **PIC.**
     - Build a shared library with exported functions and data, plus
       external references. Load it from both `-fPIE` and `-fno-pie`
       executables.
     - Interposition: in a two-library test, a second definition of a
       default-visibility symbol wins. Also run a hidden-visibility
       counterpart, in which it does not.
     - Check that `readelf -d` shows no `TEXTREL`.
   - **TLS.** A thread-local counter shared between C and generated code,
     tested:
     - in all three code models;
     - with distinct instances in two threads;
     - from a shared library loaded with `dlopen`;
     - on AArch64, with the descriptor resolver's stack use checked
       against the documented allowance in each configuration. The
       measurement is the deepest changed byte below `sp`, a lower bound
       on the stack depth the resolver touches.
   - **Atomics.** Multi-threaded counters and compare-exchange loops for
     every operation and memory order, as smoke tests. Atomicity alone
     doesn't show the ordering is right, so add order-sensitive tests on
     both architectures, for every baseline and feature-gated path:
     release/acquire message passing (a flag published with release, read
     with acquire, must see the data) and a store-buffering litmus test
     that sequentially consistent operations must forbid. These can detect
     dropped acquire or release bits on AArch64 hardware, which reorders
     far more than x86-64 does, wherever the hardware shows the reordering
     they look for. On AArch64:
     - **The hosted hardware job is the authoritative gate** for the
       order-sensitive tests. It checks from `/proc/cpuinfo` that each
       feature path ran natively. A path the CPU lacks is reported as not
       run, never as passed. A message-passing test gates only in a run
       that also observes the allowed relaxed message-passing reordering
       on that machine. Otherwise its result is informational, the job
       says so, and so do mutation results for that family, which are
       always reported, not gated.
     - **A local merge gate** (decision 5) counts the 1- to 8-byte
       sequentially consistent store-buffering tests only under a
       qualified QEMU. That is QEMU 11.1.4, or another version recorded in
       `docs/ASM-aarch64.md` after the same store-buffering litmus shows
       the allowed relaxed outcome and no forbidden one. QEMU 10.2.1 shows
       the forbidden outcome, and does not qualify. Local message-passing
       runs, and every local 16-byte litmus run, are functional coverage
       only.
     - **The narrow blocks** are also compared with GCC's code for every
       operation, order and path. The 16-byte blocks are compared with
       `atomicsabi64`'s applicable baseline and FEAT_LSE rows, and with
       the recorded derivations for the rest, because the sampled GCC
       versions call libatomic for every 16-byte operation. Their races
       run only against peers known to be compatible: these blocks and
       inline exclusive-pair or `casp` sequences.
   - **Dynamic stack.** VLAs allocated in a loop don't grow the stack.
     `alloca` memory survives until return. Unwinding works through
     dynamic frames, and large allocations probe every page. On AArch64,
     on an `mmap`'d stack with a `PROT_NONE` gap above a sentinel region,
     a large allocation's first fault is in the gap and the sentinel is
     unchanged, while a probe-less control reaches the sentinel. This runs
     in each code model: non-PIC, PIE, and a shared library under a PIE.
   - **Hardening.**
     - `readelf -lW` shows `GNU_STACK` without execute permission.
     - Under `--cet`, `readelf -n` shows the expected property bits, and
       every indirect branch target starts with `endbr64` or is reached
       via `notrack`.
     - Under `--bti`/`--pac-ret`, `readelf -n` shows the expected AArch64
       feature bits on the object, no note when neither bit is set, and on
       a linked image the AND over its relocatable inputs, with
       `PT_GNU_PROPERTY`. Any unmarked input clears them at link time,
       leaving no note and no `PT_GNU_PROPERTY`. That includes the
       distribution's startup objects. On Ubuntu 24.04 arm64, the hosted
       runner's, `crt1.o`, `Scrt1.o`, `crti.o` and `crtn.o` carry no
       note (measured), while the local gate's Ubuntu glibc 2.43 sysroot
       marks them. The harness chooses its set-up from the startup
       objects' own notes. Where they are unmarked, a marked link is
       `-nostdlib`. GCC 15's `-mbranch-protection=standard` also sets the
       GCS bit, which the library's objects never set, so the AND clears
       it.
     - Where the CPU or emulator has BTI (`HWCAP2_BTI`), generated
       functions called through pointers, table dispatches and `br x16`
       tail calls run on guarded pages. A negative control, the same image
       with one pad removed, must fault with SIGILL at the padless
       instruction. This runs on the local QEMU gate only (*Ground
       rules*).
     - Where the CPU has PAC (`HWCAP_PACA`), flipping bit 54 of the saved
       signed `x30` faults deterministically: SIGILL at `autiasp` under
       FEAT_FPAC and at `retaa` under FEAT_FPACCOMBINE, SIGSEGV
       otherwise, as the ID fields predict. Bit 54 is inside the PAC
       field for every VA size up to 52 bits, which the harness checks
       natively against `NT_ARM_PAC_MASK`. No check relies on signing
       changing `x30`, since the PAC is 0 for about 1 signature in 128.
       On a CPU without PAC (QEMU `cortex-a57`) the same `--pac-ret`
       program runs correctly, the hints being `nop`s.
     - A stack-smashing test triggers `__stack_chk_fail`, with glibc's
       handler and with a replacement, with and without a frame pointer,
       and, on AArch64, in a dynamic frame with a live block.
     - On AArch64, unwinding works through signed frames: both return
       forms on a PAC CPU, and the adjacent form on the hint-only path
       (`retaa` is UNDEFINED there). The control without
       `.cfi_negate_ra_state` runs on a PAC CPU only, and fails.
     - A claim skipped for a missing feature is reported as not run. The
       local gate runs QEMU 11.1.4 with two profiles: `-cpu max` (BTI
       enforced, FPAC and FPACCOMBINE), which must run every claim, and
       `-cpu cortex-a57` (the hint-only path).
4. **Building-block invariants.** A property test, checked by running each
   block under Kraken's semantics, of three things:
   - no block touches a register, a flag or, on AArch64, the exclusive
     monitor outside its declared clobbers;
   - for the atomic and TLS blocks, no memory is written outside the
     block's allowed spans. Performed writes are told apart from
     permission checks. Both outcomes of each choice that changes what is
     written are explored, and for a failed `cas` or `casp`, each
     outcome's performed span is checked exactly: the whole access when it
     writes back, nothing when it does not;
   - the CFI matches the frame description.

   On AArch64 the frame blocks' clobbers and footprints are proved (the
   contracts' `OnlyChanges` and separation footprints), so the random
   check is not added for them (decision 43).
5. **Peephole.** A differential test under Kraken's semantics, on random
   instruction sequences and their optimised versions, compared through the
   observation relation. All harnesses also run with `--peephole` and must
   give identical results.
6. **Printer robustness.** Symbol names with unusual characters, very long
   strings, and every byte value in string data.
7. **Determinism and JSON.** Byte-identical repeat runs, schema fixtures
   (through the Lean decoder too), version refusal, and the round trip.
8. **Direct ELF output.** For every test program, compare the normalised
   object with `as` output, using `readelf` and `objdump`. Link and run
   every harness from the direct object as well, including unwinding.
9. **Architecture parity.** A check that every building block, CLI option
   (other than the architecture-specific hardening flags), JSON request
   and listed theorem exists for both architectures, so that neither falls
   behind. Two kinds of entry are listed as such, not as missing
   counterparts: a difference of shape that *Verified building blocks*
   records, and a result that names one architecture, as *Proofs* allows,
   such as the `Progressing` contracts and `FunctionContractP`. A result
   that exists on AArch64 only, such as the hardening checks'
   specifications and soundness theorems, the probe coverage and the
   protected static frame's contract, is a recorded difference that says
   why. x86-64's counterpart, where one is wanted, is a recorded
   follow-up.
10. **AArch64 link oracle.** Check, link and run code-model samples
    non-PIC, as a PIE, and as a shared library with a PIE harness that
    interposes its globals; every result must equal C's. Also check ELF
    hygiene on every output, that each designated linker-negative sample
    fails to link with its expected `ld` diagnostic, so that an unexpected
    successful link fails the test (samples the checker refuses but `ld`
    accepts, such as local-exec under `pic`, are separate checker
    fixtures), the black-box `ld` facts the checker's rules rest on, the
    copy-relocation and canonical-PLT cases, veneers, the edges of the
    `adrp` and `PREL32` ranges, and the TLS accesses. For TLS, the link
    oracle checks the resolved local-exec offsets and the local-exec range
    at its `2^24` bound, overflow included. The encoding oracle's link
    stage compares linked bytes: the unrelaxed initial-exec and descriptor
    sequences against the model's slots, and the sampled initial-exec and
    descriptor relaxations word for word. This covers basic interposition
    only; the two-library and hidden-visibility harness (*ABI harnesses*,
    PIC) stays in milestone 19. The BTI cases, per `ld` version (2.42,
    2.45.1 and 2.46), are:
    - a far `bl` to a padless target in the same link unit goes through
      `ld`'s `bti c` stub, and runs with BTI enforced (local QEMU gate
      only);
    - the BTI PLT shapes: the header's `bti c` always; per-symbol entries
      padded in PIEs from 2.45.1 and unpadded in 2.42, unpadded in
      `-shared` links, and padded in `ET_EXEC` canonical entries; and the
      resolved destination's own pad;
    - `-z force-bti -z bti-report=error` fails for an unmarked input
      (2.45.1 and 2.46; 2.42 ignores the option);
    - the PAC bit's AND, and `-z force-bti` setting BTI only.

## Coordination between the four repositories

*This section is kept word for word as in the other three plans, so it
still names this repository `lean-x86-64-asm`, its former name. This
repository has asked the other three, through `cross-repo` issues, to
update their copies to `lean-verified-asm`, and updates its own to match
once they have.*

This project is four repositories, each built by its own agent running
`/goal PLAN.md`, all at the same time:
- `kim-em/lean-hardware-float` (formerly `kim-em/lean-x86-float`, which the other plans may still use; GitHub redirects it, and either name refers to this repository in `Waiting on` entries and `[from …]` issue titles);
- `kim-em/lean-c-frontend`;
- `kim-em/lean-x86-64-asm`;
- `kim-em/lean-verified-c-compiler`.

This section is identical in all four plans.

**Ownership.**
- Each agent owns only its own repository. Never push to, open PRs
  against, or edit another one. Communicate through `STATUS.md` and
  issues, as described below.
- The `kim-em/kraken` fork belongs to the `lean-x86-64-asm` agent. If
  another repository needs a Kraken change, it asks for it as a request to
  `lean-x86-64-asm`.

**`STATUS.md`.** Each repository keeps `STATUS.md` at its root on `main`,
and updates it in every merged PR. It has these headings:
- `Toolchain`;
- `Milestones complete`, as a list of milestone numbers from its
  `PLAN.md`;
- `Available`: each capability other repositories may depend on, with the
  commit where it first appeared on `main` and a one-line description of
  its interface;
- `Waiting on`: each thing this repository is blocked on, naming the
  repository and the request issue;
- `Notes for consumers`: interface changes and planned breaking changes.

Read another repository's status with
`gh api repos/kim-em/<repo>/contents/STATUS.md -H "Accept: application/vnd.github.raw"`.

**Requests.**
- **Asking.** If you need something from another repository that isn't
  listed under its `Available` heading, open an issue there:
  - title `[from <your-repo>] <what you need>`, with the label
    `cross-repo`;
  - the exact interface you need;
  - which of your milestones it blocks.

  Check first that there isn't already one, and don't open duplicates.
- **Answering.** Read your own open `cross-repo` issues at the start of
  each working session and before opening each PR. Reply to each one
  with the milestone in which you'll provide it, or with a question.
  Prioritise requests that block someone else's current milestone.
- **Closing.** When the capability lands on `main`, close the issue with
  a comment giving the commit, and add the capability to `Available`.

**When something you need isn't ready.**
1. Work on something else in your plan that isn't blocked: a later
   milestone's independent parts, proofs, tests, documentation or
   performance. Record the blocker under `Waiting on`.
2. Don't build a stand-in for another repository's deliverable, unless
   your plan explicitly allows one. Two stand-ins are allowed:
   `lean-c-frontend`'s temporary floating-point module, and
   `lean-verified-c-compiler`'s milestone-1 hand-built AST and
   assembly-text printer.
3. Only if *everything* left in your plan is blocked, wait. Poll the
   dependency's `STATUS.md` and issues every 30 minutes, using your
   harness's facility for waiting on a condition, or a background
   `until …; do sleep 1800; done` loop. Never busy-wait. Resume as soon as
   the dependency is available.
4. If you have been completely blocked for more than 24 hours, say so at
   the top of `STATUS.md`, and keep polling.

**Consuming another repository.**
- Depend on it through Lake, pinned by commit in `lake-manifest.json`,
  never through a local path.
- Move the pin forward in a separate PR, only to commits that are on the
  producer's `main` with green CI.
- When a producer announces a breaking change under `Notes for
  consumers`, adapt to it in that same kind of separate PR.

**Kraken.**
- `lean-x86-64-asm` and `lean-verified-c-compiler` build against the
  `bump/v4.37.0-rc2` branch of `kim-em/kraken`, which the human prepares
  outside this process. If that branch doesn't exist yet or doesn't build,
  treat Kraken as a dependency that isn't ready, as above.
- After that, Kraken is the `lean-x86-64-asm` agent's responsibility (see
  its *Working with Kraken*).

**Expected dependencies.** These are milestone numbers in each
repository's `PLAN.md`. They are approximate: the details go through
requests.

| Consumer milestone | Needs |
|---|---|
| `lean-hardware-float`, all | nothing |
| `lean-c-frontend` 1 | nothing |
| `lean-c-frontend` 4 | nothing: a stand-in for `lean-hardware-float` 6 and 7 (literals, C view) let it start; it has since been replaced, and the frontend pins `lean-hardware-float` |
| `lean-c-frontend` 15 (`long double`) on `x86_64-linux` | `lean-hardware-float`'s x87 extended model (kim-em/lean-hardware-float#57) |
| `lean-x86-64-asm` 1 | the Kraken branch |
| `lean-x86-64-asm` 2 (integration gate) | `lean-verified-c-compiler` 1 |
| `lean-x86-64-asm` 3 (SSE instructions) | `lean-hardware-float` 3, and 7 for the C view |
| `lean-verified-c-compiler` 1 | nothing (it uses its allowed stand-ins) |
| `lean-verified-c-compiler` 2 | the Kraken branch |
| `lean-verified-c-compiler` 3 | `lean-c-frontend` 5 and 6, and `lean-x86-64-asm` 3–5 |
| `lean-verified-c-compiler` floats slice | `lean-hardware-float` 7 |
| `lean-verified-c-compiler` 6 (PIE, PIC) | `lean-x86-64-asm` 4 and 6 |
| `lean-verified-c-compiler` 9 (VLAs, TLS, atomics, inline asm) | `lean-c-frontend` 9, 10 and 13, and `lean-x86-64-asm` 10 and 11 |

`lean-verified-c-compiler` milestone 1, which unblocks this repository's
integration gate, is done, as are its milestones 2 and 3. End-to-end
tests of `lean-c-frontend`'s features belong to
`lean-verified-c-compiler`'s milestones, so no `lean-c-frontend`
milestone waits for another repository's tests through the compiler. `lean-x86-float` milestones 3, 6 and 7,
which unblock the most work in other repositories, took priority within
its plan; they are done.

## Milestones

1. **Skeleton and integration.**
   - The Lake project with its Kraken dependency, `LICENSE`, CI with the
     toolchain matrix, and the CLI stub.
   - The indirect-branch `*` fix, on the Kraken fork.
   This milestone doesn't depend on any other repository.
2. **Proof feasibility.** The three Kraken theorems from *Proofs*.
   **Integration gate:** the early end-to-end check through the compiler
   core (see *Integration with the compiler core*).
3. **Instructions and encoding.**
   - The missing instruction families, on the Kraken fork.
   - The encoder, the checker and the encoding oracle.
4. **Program structure.**
   - Sections, symbols, relocations, the code models, the link model and
     ELF hygiene.
   - The data oracle.
5. **Frames and calls.**
   - Declarative frame layout, the red zone, CFI, the shared classifier
     and varargs.
   - The frames and varargs harnesses, and the acceptance test.
6. **Remaining building blocks.**
   - Block operations, jump tables, constant pools, builtins and select.
   - The PIC and interposition harnesses.
7. **Interface.** JSON with its schema, the phase-safe API, debug line
   information, and `docs/ASM.md`.
8. **Proofs** for every building block, the encoder and the link model.
9. **The verified peephole pass.**
10. **Atomics and thread-local storage.** The `lock`, segment override and
    `fs_base` support on the Kraken fork, the building blocks, and their
    harnesses.
11. **Dynamic stack, CET and the stack protector.**
12. **Direct ELF object output.**
13. **Architecture-neutral core.** Start once the x86-64 branches of
    milestones 5–12 have merged, so that the refactor doesn't conflict
    with them.
    - Split the package into `VerifiedAsm`, `X86Asm` and
      `AArch64Asm` (empty at first), moving every shared definition
      into the core and leaving the x86-64 instance with only what is
      x86-specific. The x86-64 tests and proofs pass unchanged in
      meaning.
    - Rename the module prefix (`LeanX86Asm` to `X86Asm`, with the shared
      code moving to `VerifiedAsm`) and
      the CLI (`lean-x86asm` to `lean-verified-asm`), and move every pin
      and link to the repository's new name; add `--target` and the
      target field of the JSON format, with
      `aarch64` refused until milestone 15 provided it (it is now
      accepted; see `docs/ASM.md`).
    - Add the `ubuntu-24.04-arm` CI job and the cross-toolchain and
      QEMU steps of the local gate, running the architecture-neutral
      tests on AArch64.
    - Split `docs/ASM.md` into a shared part and one part per
      architecture.
14. **AArch64 proof feasibility and Kraken groundwork.**
    - The three AArch64 feasibility theorems (see *Proofs*).
    - On the Kraken fork: the missing addressing modes, `brk`/`udf`, the
      BTI and PAC hints, the `PAUTH` authenticated returns `retaa` and
      `retab`, `TPIDR_EL0` and `mrs`, and the `AAPCS64` contract's stack
      arguments.
15. **AArch64 integer instructions, encoding and interface.**
    - The AArch64 encoder, decoder and checker over the integer
      instructions of *AArch64: instructions* other than the atomics
      (which come in milestone 20), with branch relaxation, and the
      encoding oracle for them.
    - The AArch64 JSON codecs for instructions and operands, and for
      the relocation kinds the smoke test needs (local branches, `bl`
      to a symbol, `adrp`/`:lo12:` data references); target dispatch in
      `check`, `print` and the CLI; and an end-to-end test from JSON to
      a linked, running AArch64 program. The codec already reads and
      writes the existing GOT and TLS operand forms and `BLR_tlsdesc`
      (`.tlsdesccall`), which the checker refuses; milestones 16 and 20
      add the checker, encoding and link-model support for those
      relocations, and the codec and schema coverage of any new forms
      they introduce.
16. **AArch64 program structure.** The AArch64 relocation kinds other
    than TLS, their link-model meaning, the three code models with their
    lowering and range theorems for those kinds, ELF hygiene without
    the property note (which comes with milestone 21), and the data and
    link oracles.
17. **AArch64 frames and calls, integer part.** The AAPCS64 frame, CFI,
    the classifier and varargs for integer, pointer and non-HFA
    composite arguments, and the frames, calls and varargs harnesses and
    acceptance test restricted to those.
18. **AArch64 floating point.** Waits for `lean-x86-float`'s AArch64
    profile on its `main` (recorded under `Waiting on`); milestones 15–17,
    19 and 20 go ahead meanwhile.
    - The SIMD and FP register file, FPCR/FPSR and the scalar FP
      instructions on the Kraken fork, with bit-exact semantics from
      that profile, and their encodings and oracle coverage.
    - The FP parts of frames and calls: `d8`–`d15` preservation in the
      `AAPCS64` contract on the fork, HFAs, FP arguments and the `q`
      save area, and the full acceptance test.
    - Constant pools, the floating-point builtins and `fcsel`.
    - The proofs of all of these, and of the FP encodings.
19. **AArch64 remaining integer building blocks.** Block operations, jump
    tables, the integer builtins and `csel`, with the PIC and
    interposition harnesses, and the proofs of the integer blocks of
    milestones 17 and 19 and the encoder for the integer forms of
    milestone 15. FP
    blocks, forms and proofs are never part of this gate, however much
    of milestone 18 has landed.
20. **AArch64 atomics and thread-local storage.** The acquire/release,
    exclusive and LSE instructions and the exclusive monitor on the Kraken
    fork, `dmb`, their encodings, the TLS relocation kinds and their
    link-model meaning, the shared raw-run contracts (`Progressing`), the
    trace-level frame composition (`FunctionContractP`) with its framed
    acceptance proof (a recursive function whose body contains a retry
    block and a linked TLS access), x86-64's static TLS accesses as
    resolver-indexed `Linked` values, x86-64's message-passing test, the
    atomic and TLS blocks with their proofs, and their harnesses.
21. **AArch64 dynamic stack, BTI, PAC and the stack protector**, with
    the property note, their proofs and the hardening harnesses. Built:
    - the property note, generic in the core, with
      `.cfi_negate_ra_state`;
    - stack probes for static and realigned frames, and the frame pointer
      forced at a 64 KiB body area;
    - the dynamic-area blocks and the dynamic frame's function
      contracts, total and trace-level;
    - the probe coverage and the caller's guard;
    - the stack protector for static and dynamic frames, and its check;
    - return-address signing, with signed nested activations and the
      epilogue's integrity, and the PAC check;
    - the BTI entry pad and the BTI check;
    - `--bti`, `--pac-ret` and `--stack-protector` in the CLI;
    - the parity rows;
    - the dynamic-stack, hardening and frames harnesses, and the BTI
      link oracle.

    Kraken needed no change (`docs/KRAKEN.md`, "Kraken gaps met by
    milestone 21"). The deviations, deferrals and narrowed claims, each
    with its reason:
    - **BTI is modelled in this repository** (decision 45, Q1 a), as a
      landing relation and a whole-object check. The check is proved
      sound against its specification, `BtiSpec`. Its completeness,
      `Frame.btiIssues_functionWith`, is for programs whose code sections
      are BTI-padded `Frame.functionWith` functions with `PartsOk`
      bodies, whose escaping labels are those functions' entries taken
      with addend 0, and whose declared cases are defined in code with no
      reserved prefix. `check` gives only the cases' conditions
      (`btiIssues_checked`), so neither generation nor `check` alone
      guarantees the bit. `BtiSpec` is not proved over runs, because
      Kraken checks no landing pad (gap L4). Its reading on hardware
      rests on BT1–BT4. Enforcement is tested on the local QEMU gate
      only, because the hosted runner hides BTI.
    - **The checked dispatch's run is not derived from `check`.**
      `check` establishes the program's items: the dispatch's layout, the
      slots, the read-only section, and no direct branch or `adr` of
      this program into the dispatch past its first instruction
      (`CheckedProgram.tables_ok`). That no transfer reaches the interior
      at run time is not shown: other link inputs are BT4's and returns
      BT3's (P3 of the PAC check).
      `Jump.checked_runs` needs the linked code, the symbols' addresses
      and the loaded table image. Deriving those needs a bridge from a
      checked program to its linked code, which does not exist yet.
    - **The PAC check is proved sound against its declarative rules
      (`PacSpec`), not against runs** (decision 45, Q3 a). Semantic
      soundness over Kraken runs was the costlier option b, about 2,000
      more lines, and was not chosen. The rules are about the
      instruction sequence, and cover the exits the check models (returns
      and tail transfers, not unwinding or other nonlocal exits). Their
      reading on hardware also needs premises P0–P5: the checked code
      image, entry only at permitted points, the linked dispatches and
      tail destinations, and a stack that does not wrap; and FEAT_PAuth
      with the key enabled. What authenticating a changed value does is
      A6's (`docs/ASM-aarch64.md`, "The PAC check", lists them all).
    - **PAC completeness is narrowed.** `Pac.Gen.pacIssues_functionWith`
      proves that code generated with `pacRet` passes the check (unsigned
      `functionWith` output is not covered), under two premises
      `Frame.function` does not enforce (the full list is
      `docs/ASM-aarch64.md`'s, "The PAC check"). `PacProgram` says that
      code sections are runs of generated functions and lone non-entry
      labels, that no code section is writable, that labels are defined
      once, and (`refs`) that the other sections' items outside verified
      table slots have the check's operand forms. `PacBody` restricts
      each body's code and dispatch parts. At the states the body's
      typing reaches: no signing, no authentication and no `x29` write,
      `x30` written only by a call, and no placed store into the
      record's `x30` cell nor of a still-signed `x30` anywhere. At every
      instruction of those parts, reached or not: every `adrp` paired,
      and the check's operand forms. Each reached dispatch `br` ends an
      exact declared dispatch, and every case it may go to is among the
      part's declared targets (`ts`). And label bindings: no label a body
      defines is a callable entry or names a symbol without a callable
      binding. Of the frame's reserved names, an emitted probe-loop label
      must be no callable entry, and the canary checks' skip labels no
      callable entry and no name without a callable binding.
      These label facts are premises: `Pac.Ctx.of` computes them from
      the whole `Target` and `Program` (their symbol declarations, the
      sections' items, the table slots and the declared branch targets),
      so `Frame.functionWith` cannot establish them for one function.
      Proving them from restrictions on the assembled program needs no
      link model, and is an open follow-up; where linked and loaded code
      transfers control is a separate one (P1, P5).
    - **Protected frames have no trace-level contract yet** (deferred
      from step 21.6, the probe coverage). The
      protected function's contracts are total-correctness contracts.
      `function_correct_sp` has two outcomes: a return with the canary
      intact, with `K v`, `Q` and the keys kept, or the failure call with
      `K v` and `CanaryExit` (`sp` at the body's in a static frame). Its
      body premise must reach a protected exit with `K v` and
      `CanaryExit`, and, with the canary intact, the static invariant
      `FrameInvS`, `Q` and `KeysKept`. `function_correct_dyn_sp`, whose
      intact exits are in `FrameInvD`, has three:
      the return; the failure call, which keeps `CanaryExit` (aligned
      `sp`, `x29` at the record, the guard's and the canary's cells), the
      caller's `K` of the canary's value and the caller's predicate `Sk`
      that the check keeps, but derives no particular `sp` of the live
      blocks and no probe guard there; and a trap of an allocation,
      `alloca` or release part
      (`DynTrapAtSP`, with `Tr`). Its body premise asks `FrameInvD`, `Q`
      and `KeysKept` at an intact exit and `Sk` at a mismatching one.
      Without a trace-level form, four things are missing for protected
      frames:
      - the caller's guard at a protected body's own calls;
      - the per-return check of the PAuth state at those calls (for a
        protected body the keys are checked at body entry and at an
        intact exit only);
      - the signed entry boundary's row facts (`boundaryRows`,
        `FnStates.*`);
      - the caller's guard at a dynamic frame's failure call:
        `fnSP_failGuard` covers static frames only, since at a dynamic
        frame's failure call `CanaryExit` gives `sp` aligned and `x29`
        at the record, and no relation of `sp` to the live blocks beyond
        what the caller's `Sk` states.
    - **The stack protector's code is per epilogue.** Each epilogue checks
      the canary first, with its own `b.eq` over `bl __stack_chk_fail`,
      not a `b.ne` to one shared failure block. This keeps the failure
      call under the body's unwind row and the branch unrelaxed. The
      check's specification (`ProtectorSpec`) is about item lists. Its
      completeness, `Protector.protectorIssues_function`, asks nothing
      of the bodies, but asks every section to be a sequence of
      `ProtPiece`s (protected generated functions, or items with no
      return and no skip label) and `__stack_chk_fail` to be an imported
      global function (`FailImport`; the check itself asks it only of a
      program that calls `__stack_chk_fail`, as generated protected
      functions do, so without that declaration they fail the check). That
      `sp` is unchanged between the store and the check is not checked,
      and that the guard import is not weak is the caller's to keep:
      `check` accepts a weak guard import.
    - **The dynamic frame's trace-level contract has no trace
      decomposition** (`FnSegments`), unlike the static one: its
      consumer, the frame states, is not stated for dynamic frames.
    - **Two frame checks are tested, not proved, to refuse nothing the
      other checks accept**: the caller's-guard shape (`guardCheck`) and
      the signed entry boundary's rows (`boundaryRows`). No function of
      the tests, nor of a sweep of the frame tests' configurations,
      fails either check.
    - **User-visible refusals.** A body area of 64 KiB or more forces a
      frame pointer, so such a body may not write `x29`. Bodies may not
      name labels with the frame code's reserved prefixes (`.Lprobe`,
      `.Lssp_ok`). The locals start at the outgoing area rounded up to
      16, as GCC rounds it, so a body area may grow by 16 bytes (more
      under realignment).
    - **x86-64 reports an omitted SHSTK bit** with its reasons on
      stderr and exit 0, as AArch64 does for its bits, so that both
      targets follow *ELF hygiene*'s rule that the checker reports why a
      bit is omitted. x86-64's output is unchanged.

    Open follow-ups, so the milestone is not complete:
    - the trace-level contract for protected frames, with the four items
      above;
    - x86-64's counterpart of the probe-coverage theorems;
    - x86-64's static protected-frame composition (its
      `function_correct_dyn_sp` covers dynamic frames only;
      `docs/ASM-x86_64.md` records the deferral);
    - x86-64's CET checker soundness: `Hardening.shstkIssues` has no
      specification or soundness theorem, as the parity table records;
    - the bridge from a checked program to its linked code, which the
      checked dispatch's run and the PAC check's P1 and P5 need;
    - proving PAC completeness's label premises from restrictions on the
      assembled program (object-level, no link model needed);
    - x86-64: refuse writable executable sections (parity with
      AArch64's `noWx`). AArch64's PAC check refuses them
      (`Pac.wxIssues`, `PacSpec.noWx`, premise P0 of the PAC check), and
      no x86-64 check does;
    - the frame states of dynamic frames, and with them the trace
      decomposition of `FunctionContractPD`;
    - one theorem composing the prologue's and the allocations' probe
      bounds for a whole dynamic function (`tests/A64DynamicTests.lean`'s
      `probeGap` is a smoke test meanwhile).
22. **AArch64 peephole rules and direct ELF output**, including the
    mapping symbols, with every harness run from the direct object and
    under `--peephole`.

Each milestone's completion gate covers only what it implements; a
proof or test of a later feature belongs to that feature's milestone.
Milestones 14–22 may overlap where they don't depend on each other.
From milestone 13 on, every change to the core keeps both architectures
building and passing, and every new feature lands for both or records
the gap in `STATUS.md`.

## Definition of done

- Every item in Testing passes in CI on main, on each architecture it
  applies to, by the gates *Testing* identifies (where *Testing* limits a
  test to particular runs, as for the AArch64 litmus tests and the BTI
  run claims, those runs are its gate: the local QEMU gate is BTI
  enforcement's, and its `-cpu max` profile must run every hardening
  claim). Every proof in Proofs is complete for each architecture it
  applies to: both, unless it names one, as *Proofs* allows.
- Every Kraken change is on the fork and listed in `docs/KRAKEN.md` with
  its status. Every complete change has been offered to the human. If
  everything has been merged upstream, the pin is an upstream commit.
- `docs/ASM.md`, with `docs/ASM-x86_64.md` and
  `docs/ASM-aarch64.md`, fully specifies, for each architecture, every type, every
  instruction form accepted, every building block's contract, the
  observation relation and the link model's assumptions. `README.md` explains how to build, run and
  test.
- No `sorry`, `axiom`, `@[extern]` or `@[implemented_by]` in this
  repository or in any theorem's dependencies, apart from the `IO`
  primitives from core.

## Non-goals

- A separate instruction semantics: Kraken's is the semantics.
- Vector (packed SIMD) code generation: AVX, Advanced SIMD (NEON) and
  SVE/SME. x87 and `long double` (which on AArch64 Linux is IEEE binary128
  in software). Packed instructions appear only as the scalar helpers
  listed above.
- Other AArch64 platforms and modes: Apple's and Windows' ABIs,
  big-endian, ILP32, and the tiny and large code models.
- The Guarded Control Stack, Memory Tagging, and PAC beyond return
  addresses (`pac-ret`).
- A concurrency model. Atomics are proved sequentially and tested across
  threads.
- Register allocation, which belongs in the compiler core.
