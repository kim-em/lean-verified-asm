# lean-verified-asm

[![CI](https://github.com/kim-em/lean-verified-asm/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/kim-em/lean-verified-asm/actions/workflows/ci.yml)

The last stage of a verified C compiler, in Lean 4: an assembly library for x86-64 and AArch64
Linux (ELF).

A C compiler ends by handing assembly to the GNU tools: `as` makes an object file, and `ld`
(usually run by `gcc`) links it with C code built by other compilers. Proofs of compiler
correctness usually stop at the assembly text, and trust whatever `as` and `ld` then do with it.
This library sits in that gap, between the compiler core
([lean-verified-c-compiler](https://github.com/kim-em/lean-verified-c-compiler)) and GNU
`as`/`ld`/`gcc`. That compiler emits x86-64 only for now; AArch64 is a target of this library,
tested with hand-built programs linked to C, not yet of the compiler. The compiler does not
write assembly text: it builds a program value of
sections, labels, instructions, data and symbols, in Lean or as JSON for the command-line tool.
The library then:

- **checks** the program for a code model (a position-dependent executable, a PIE or a shared
  library): structurally, per instruction (it encodes, and its CPU features are enabled), on
  ranges, and on references (each is of a kind that links correctly under the code model). It
  refuses the forms GNU `as` is known to rewrite silently into something else, and on AArch64
  it relaxes the conditional branches to a local label in the same section name that `as`
  would reject as out of range (a conditional branch to another section name, and an out-of-range
  literal displacement, are refused instead). A refused program gets
  a diagnostic naming the item. What only the final link decides, such as where an undefined
  symbol is defined, is left to the caller;
- **prints** GNU assembler source for a checked program, or on x86-64 writes the ELF object
  directly. The direct writer takes most checked programs, not all: it refuses the few
  instructions `as` encodes differently from the encoder (`xchgq %rax, %rax`, say), and
  layout-sensitive references such as a data word holding a label difference across a jump `as`
  may relax. The GNU `as` path remains for those;
- **supplies building blocks**: frames, calls and varargs, block copies, jump tables, constant
  pools, builtins, atomics, TLS and hardening on x86-64, and the integer frames, calls, varargs,
  block copies, jump tables, builtins and selects on AArch64, as Lean functions that
  return instructions, most with a theorem about what they do under the instruction semantics
  of [Kraken](https://github.com/AeneasVerif/kraken), whose instruction types the library uses
  unchanged.

What it assumes about the GNU tools it tests: oracles compare the encoder and printer with GNU
`as`, `ld` and `objdump` on generated instances in every CI run, and harnesses link generated
code with C built by GCC and run it. On x86-64 the encoder is also proved consistent with a
decoder, and on AArch64 too (milestone 19). What is proved, what is
tested and what is trusted is set out on the **tour page**, with live Lean: what the library
is for, a program built, checked and printed for each target, what the checker refuses, a
verified building block, and the trust base: <https://kim-em.github.io/lean-verified-asm/>.

**Targets.** Both are first-class and share one program type, one checker framework and one
JSON format. x86-64 (System V ABI) has the whole pipeline. AArch64 (AAPCS64) has, since
milestone 15, the integer instructions: the encoder, decoder, checker with branch relaxation,
printer, JSON and CLI, tested end to end on hand-built fixture programs linked with C. Since
milestone 16 it also has the program structure: the GOT, the three code models with copy
relocations and canonical PLT entries as opt-ins, their emitters, and the link model with its
range and lowering theorems, proved relative to the model. The data oracle checks the objects'
layout and the link oracle selected behaviours of linked programs; neither checks the model
against a linked image. Milestone 17 added the AAPCS64 frames, calls and varargs, and milestone
19 the integer building blocks (block copy and set, jump tables, the builtins, `Select`), the
proofs of the frame, call and `va_start` contracts, and the encoder's inverse theorem. Floating
point, atomics and TLS, hardening and direct object output are later milestones (`STATUS.md`).

**Documents.** [`docs/ASM.md`](docs/ASM.md) is the guide for backend authors (the program
types, the checker, JSON and the CLI), with the target parts
[`docs/ASM-x86_64.md`](docs/ASM-x86_64.md) and [`docs/ASM-aarch64.md`](docs/ASM-aarch64.md);
[`PLAN.md`](PLAN.md) is the design and [`STATUS.md`](STATUS.md) the progress.

## Lean toolchain

Pinned in `lean-toolchain`, currently `leanprover/lean4:v4.38.0-rc2`, tracking every Lean release
candidate and stable release. This repository, lean-hardware-float, lean-c-frontend,
lean-verified-c-compiler and Kraken share one toolchain and are bumped together (PLAN.md,
*Ground rules*). The bumps are kept current by an AI agent, see
kim-em/toolchain-bumps (a private repository).

## Building

Requires [elan](https://github.com/leanprover/elan); the toolchain is pinned in
`lean-toolchain`. Lake fetches the one dependency, Kraken (the fork
[`kim-em/kraken`](https://github.com/kim-em/kraken), `integration` branch; see
[`docs/KRAKEN.md`](docs/KRAKEN.md)), and through it
[lean-hardware-float](https://github.com/kim-em/lean-hardware-float), which gives the scalar SSE
instructions their bit-exact semantics. No Mathlib.

```bash
lake build            # library, the lean-verified-asm CLI and the #guard unit tests
lake test             # unit tests
tests/cli-smoke.sh    # CLI exit-code smoke test
tests/data-oracle.sh [quick|large] [SEED]   # data oracle against GNU as (binutils)
tests/calls-harness.sh [quick|long] [SEED]   # classifier and varargs against GCC
tests/encoding-oracle.sh [quick|large] [SEED] # encoder against GNU as and objdump
tests/link-oracle.sh                        # code-model samples linked and run
tests/pic-harness.sh [quick|long] [SEED]    # PIC shared libraries and interposition
tests/frames/run.sh [COUNT] [SEED...]       # frames, CFI and unwinding against GCC
tests/blocks/run.sh [quick|full] [SEED...]  # Block.copy/Block.set against memcpy/memset
tests/builtins/run.sh [COUNT] [ITERS] [SEED...]  # builtins and Select against GCC
tests/jump-harness.sh [quick|long] [SEED]   # jump tables and the constant pool against GCC
tests/aarch64/toolchain.sh                  # the AArch64 toolchain (arm64, or cross with LXA_EXEC)
tests/aarch64/printed.sh                    # AArch64: printed programs assemble
tests/aarch64/layout.sh                     # AArch64: layout and branch relaxation agree with as
tests/aarch64/encoding-oracle.sh [quick|large] [SEED]  # AArch64 encoder against GNU as, ld, objdump
tests/aarch64/data-oracle.sh [quick|large] [SEED]      # AArch64 data layer against GNU as, readelf, objdump
tests/aarch64/cli.sh                        # AArch64: the CLI's output assembles, links and runs
tests/aarch64/veneer.sh                     # AArch64: ld's veneers for a branch with an addend
tests/aarch64/e2e.sh                        # AArch64: programs linked with C and run, non-PIC and PIE
tests/aarch64/link-oracle.sh                # AArch64: the code models linked and run, ELF hygiene, ld's behaviour
tests/aarch64/jump-harness.sh [quick|long] [SEED]  # AArch64: jump tables against C switch statements
tests/aarch64/builtins/run.sh [quick|long] [SEED...]  # AArch64: builtins and Select against GCC
tests/aarch64/pic-harness.sh [quick|long] [SEED]  # AArch64: PIC shared libraries and interposition
tests/aarch64/blocks/run.sh [quick|long] [SEED...]  # AArch64: Block.copy and Block.set against memcpy and memset
```

On a machine that is not x86-64, `tests/cli-smoke.sh --no-native` and `tests/json/run.py
--no-native` (or `--no-exec`, with x86-64 binutils on PATH) leave out what needs x86-64 tools;
[`docs/AARCH64-TOOLCHAIN.md`](docs/AARCH64-TOOLCHAIN.md) describes the AArch64 steps of CI and
`scripts/setup-aarch64-cross.sh`, which installs cross tools and QEMU for running them on x86-64.

The calling convention (the shared classifier `Call.classify` and varargs) is described in
[`docs/CALLS.md`](docs/CALLS.md), frames in [`docs/FRAMES.md`](docs/FRAMES.md), and the
building blocks in [`docs/ASM-x86_64.md`](docs/ASM-x86_64.md).

As a Lake dependency:

```toml
[[require]]
name = "lean-verified-asm"
git = "https://github.com/kim-em/lean-verified-asm.git"
rev = "..."
```

and `import X86Asm` or `import AArch64Asm` (or individual modules, `X86Asm.Interface`,
`AArch64Asm.Interface` and so on; the public entry modules, and the names milestone 13 changed,
are in `STATUS.md`, "Notes for consumers").

### The tour page

The tour is a [Verso](https://github.com/leanprover/verso) document, `site/Tour.lean`, in its
own Lake package (`site/`), so Verso is never a dependency of the libraries. Its Lean blocks
are elaborated, their `#guard`s checked and their printed outputs compared with the page's text
when it builds. Build and render it from the repository root (so that elan picks the pinned
toolchain) with

```bash
lake build && scripts/site-packages.sh      # reuse the root's built Kraken in site/.lake
lake -d site exe tour-site --output _out    # the page: _out/html-single/index.html
lake build audit && lake -d site env "$PWD/.lake/build/bin/audit" --theorems-only Tour  # its theorems
```

`site/` requires this package by path, so its workspace needs Kraken too;
`scripts/site-packages.sh` checks that `site/lake-manifest.json` pins it as the root does and
copies the root's built copy, so that Kraken is not built twice. The first build fetches and
compiles Verso. The Pages workflow (`.github/workflows/pages.yml`) publishes the page from
`main`.

## Running

```bash
lake exe lean-verified-asm input.json -o out.s --target=x86_64 [--pic|--pie] \
    [--features=popcnt,lzcnt,bmi1,cx16,adx,bmi2,fma,rdtscp] [--cet] [--stack-protector] \
    [--assume-copy-relocs] [--assume-canonical-plt] [--peephole] [--emit=asm|obj] \
    [--decls-at-use]
lake exe lean-verified-asm input.json -o out.s --target=aarch64 [--pic|--pie] \
    [--features=pauth,lse,rcpc] [--stack-protector] [--bti] [--pac-ret] \
    [--assume-copy-relocs] [--assume-canonical-plt] [--decls-at-use]
lake exe lean-verified-asm inline-asm --target=x86_64 [--clobbers cc,memory,...] \
    [--output REG]... [--implicit-cc] [--features=...] TEMPLATE
```

The input is a program in the JSON format (`docs/ASM.md`, "JSON"), whose `"target"` must be
`--target`'s; `--target=` is required. For `aarch64` the CLI writes assembly source;
`--emit=obj`, `--peephole` and `inline-asm` are refused as not yet supported there (exit 2;
`docs/ASM-aarch64.md`, "The AArch64 backend of the CLI"). `--bti` and `--pac-ret` are AArch64's:
each sets its bit of the property note when its check passes, and otherwise prints the reasons
on stderr and still writes the output (exit 0).
`--assume-copy-relocs` and `--assume-canonical-plt` are supported for both targets: under the
default non-PIC code model they let direct references rely on copy relocations and canonical
PLT entries (`docs/ASM-aarch64.md`, "Code models on AArch64"). `inline-asm` parses and checks a GNU
inline-asm template into x86-64 items (`--implicit-cc` counts the flags as clobbered, as GCC
does on x86; `docs/ASM-x86_64.md`, "Inline assembly"). The exit codes are in `docs/ASM.md`,
"The CLI".

## Auditing

`sorry`, `axiom`, `@[extern]` and `@[implemented_by]` are forbidden in this
repository and in the dependencies of its theorems (core's `IO` primitives and
core `@[extern]` definitions excepted; Lean's `propext`, `Classical.choice` and
`Quot.sound` are allowed).

```bash
scripts/audit-all.sh                 # transitive theorem-dependency audit of every module (CI's)
scripts/audit_source.py              # text scan of the sources
scripts/audit-selftest.sh            # checks both audits reject a generated bad fixture
```

## Licence

Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). Copyright (c) 2026 Lean FRO, LLC.
