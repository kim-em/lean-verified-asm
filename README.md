# lean-verified-asm

[![CI](https://github.com/kim-em/lean-verified-asm/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/kim-em/lean-verified-asm/actions/workflows/ci.yml)

An x86-64 assembly layer in Lean 4, for the end of a C compiler targeting Linux
x86-64 (System V ABI, ELF). It is a thin layer over
[Kraken](https://github.com/AeneasVerif/kraken): verified building blocks, an
instruction encoder checked against a decoder and GNU `as`, a verified peephole
pass, and GAS/ELF output. See [`PLAN.md`](PLAN.md) for the design,
[`docs/ASM.md`](docs/ASM.md) for the program types a backend targets (with the x86-64
part in [`docs/ASM-x86_64.md`](docs/ASM-x86_64.md) and the AArch64 stub in
[`docs/ASM-aarch64.md`](docs/ASM-aarch64.md)), and
[`STATUS.md`](STATUS.md) for progress.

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

and `import X86Asm` (or individual modules, `X86Asm.Interface` and so on; the public entry
modules, and the names milestone 13 changed, are in `STATUS.md`, "Notes for consumers").

## Running

```bash
lake exe lean-verified-asm input.json -o out.s --target=x86_64 [--pic|--pie] \
    [--features=popcnt,lzcnt,bmi1,cx16,adx,bmi2,fma] [--cet] [--stack-protector] \
    [--assume-copy-relocs] [--assume-canonical-plt] [--peephole] [--emit=asm|obj] \
    [--decls-at-use]
lake exe lean-verified-asm input.json -o out.s --target=aarch64 [--pic|--pie] \
    [--features=pauth] [--decls-at-use]
```

The input is a program in the JSON format, version 2 (`docs/ASM.md`, "JSON"), whose `"target"`
must be `--target`'s; `--target=` is required. For `aarch64` the CLI writes assembly source only
so far: `--emit=obj`, `--peephole`, `--stack-protector`, `--assume-copy-relocs`,
`--assume-canonical-plt` and `inline-asm` are refused as not yet supported (exit 2; `docs/ASM-aarch64.md`, "The AArch64 backend of the CLI"). Files of format version 1 are refused; `scripts/json-v1-to-v2.py` converts
them. The exit codes are in `docs/ASM.md`, "The CLI".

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
