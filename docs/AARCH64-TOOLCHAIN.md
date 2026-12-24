# AArch64 tests: the toolchain, natively and cross

The `arm` job of `.github/workflows/ci.yml` runs on `ubuntu-24.04-arm`, real AArch64 hardware
with Ubuntu's native GCC, binutils and glibc. **That job is the authoritative AArch64 check.**
The steps of that job whose names start with `AArch64: ` can also run on an x86-64 machine,
with cross tools and QEMU user mode. The local merge gate does this (PLAN.md, *Ground rules*).
This file describes the conventions those steps follow and how to set up the cross tools.

## Conventions for `AArch64: …` steps

Every step named `AArch64: …` must pass in two settings: natively on the arm runner, and on
x86-64 with the cross tools. To make that work, a step and the scripts it runs follow four rules.

- **Use the tools' native names.** Call them as `gcc`, `as`, `ld`, `objdump`, `readelf`,
  `objcopy`, `nm` and so on. Cross runs put a directory of wrappers with these names first on
  PATH (`DIR/wrap` below). Don't call `aarch64-linux-gnu-gcc` directly. Don't rely on a
  particular version, or on Ubuntu's defaults such as PIE: the cross GCC builds non-PIE
  executables by default. If a test needs one of these behaviours, pass the flag for it
  (`-pie`, `-static`).
- **Prefix every AArch64 program a test runs with `${LXA_EXEC:-}`.** The variable is empty on
  the runner. In cross runs it is the emulator command, `qemu-aarch64 -L $SYSROOT`. It holds
  several words, so split it into an array rather than quoting it:
  `read -r -a ex <<< "${LXA_EXEC:-}"; "${ex[@]}" ./prog`. A script that finds itself on a
  machine other than aarch64 with `LXA_EXEC` unset must fail with a message.
- **Lean programs run natively.** The CLI and the generators are built by Lake for the host
  machine and never run under QEMU. In cross runs they are therefore the x86-64 build, which
  the native gate has already tested. The AArch64 steps check what depends on the machine:
  - the tools;
  - the programs those tools build;
  - whether the x86-64 tests can run without x86-64 tools.
- **Don't rely on x86-64 tools.** On the arm runner `as` and `objdump` are AArch64 tools. So:
  - `tests/json/run.py --no-native` and `tests/cli-smoke.sh --no-native` leave out everything
    that assembles, disassembles, links or runs x86-64 code. Each mode prints what it left out.
  - `tests/json/run.py --no-exec` keeps the `as` text path and leaves out only the linking and
    running. It needs x86-64 binutils first on PATH under their native names. The step puts
    `$LXA_X86_BIN` there: on the runner, links to Ubuntu's `binutils-x86-64-linux-gnu`; in the
    local gate, the pinned binutils 2.46.

## The steps

| Step | Script | What it checks |
|---|---|---|
| `AArch64: CLI exit codes` | `tests/cli-smoke.sh --no-native` | Every exit code of the CLI and of `inline-asm`, and that no output is written on failure. The two checks that disassemble the `--peephole` objects with x86-64 `objdump` are left out |
| `AArch64: JSON schema and decoder` | `tests/json/run.py --no-native` | The schema against every fixture and generated program, and the CLI's exit code and stderr on every case. That no output is written on failure. That the source and the direct object are the same on every run. The exit code with `--decls-at-use`, and the exit 5 on write failures |
| `AArch64: JSON text path with x86-64 binutils` | `tests/json/run.py --no-exec` | All of `run.py` except linking and running. Each source is assembled with x86-64 `as` and compared with the direct object, and the line-table, property-note and `.rodata` checks run |
| `AArch64: ABI probe tables` | `scripts/check-abi-tsv.py` | The GCC probe results of `tests/aarch64/abi/` (milestone 17): the compilers' TSVs agree outside `differences.tsv`, and every probed case has an entry, with the probe generator's C declaration, in the Lean tables of `tests/A64AbiTsvTests.lean`, which `lake test` checks every `layout` row against |
| `AArch64: toolchain` | `tests/aarch64/toolchain.sh` | The AArch64 tools preprocess, assemble (with `as --fatal-warnings` and with `gcc -c`, to the same bytes), link (default, `-pie`, `-static`) and run `tests/aarch64/toolchain.S`, a hand-written program. They must also give the expected relocations, mapping symbols, disassembly and unwind rows |
| `AArch64: branch veneers` | `tests/aarch64/veneer.sh` | How `ld` resolves an out-of-reach `bl`/`b` with an addend (milestone 16, step 16.6; `docs/ASM-aarch64.md`, "The range theorem"): `bl f+4` and `b f+8` to a definition 512 MiB away target the veneer's entry, and the veneer goes to `f` plus the addend, as `LinkModel.relocSym` models it; with `bl f` and `bl f+4`, both calls go through one of the two veneers, the hazard the checker refuses within a program (`Interface.sharedVeneers`); through a PLT entry, `bl ext+4` goes to `ext@plt+4`. It links with `as` and `ld` and disassembles with `objdump`, but runs nothing, so `LXA_EXEC` is unused |
| `AArch64: printed programs assemble` | `tests/aarch64/printed.sh` | `as --fatal-warnings` assembles what the AArch64 printer writes (`lake exe a64-printed`: a representative fixture of the instruction forms `aarch64` accepts, not every one, `retaa`/`retab`, data then alignment in code, CFI and data words) to objects whose `.text` has exactly the expected size, labels and mapping symbols (milestone 15); since milestone 19 also the block copy and set sample (`blocks`) and the switch programs (`jumps`, `jumps-bti`, `jumps-far`), each slot of whose tables must be exactly its expected `R_AARCH64_PREL32` relocation. Further assemblers given in `LXA_A64_EXTRA_AS` (other binutils versions) must accept them too |
| `AArch64: layout and relaxation agree with as` | `tests/aarch64/layout.sh` | `as --fatal-warnings` assembles the checked, relaxed programs of `tests/A64LayoutTests.lean` (`lake exe a64-layout`: each branch class at the edges of its range, relaxation rounds, alignment padding that shrinks and grows, same-named sections, `b.al`/`b.nv`, `adr`) with every section of the size, every label at the offset and every literal symbol size of our layout (step 15.6), and every branch and `adr` it resolves going, in `objdump`, where the program as given means (both instructions of each relaxed pair), and rejects, as out of range, each such program one word past a branch's range, unrelaxed. `LXA_A64_EXTRA_AS` and `LXA_A64_EXTRA_BIN` as above |
| `AArch64: encoding oracle` | `tests/aarch64/encoding-oracle.sh quick` | The AArch64 encoder against `as`, `ld` and `objdump` (milestone 15, step 15.5; `docs/ASM-aarch64.md`, "Testing on AArch64"): every accepted sample's word, relocations and disassembly, the linked word (`ld`) of the samples with a fixup against an external symbol and of the far samples, every refused sample rejected by `as` or a documented refusal. It uses `as`, `ld`, `objcopy`, `nm`, `readelf` and `objdump`, and links but runs nothing, so `LXA_EXEC` is unused. The nightly run runs it in large mode, with Ubuntu's `binutils-aarch64-linux-gnu` on the x86-64 runner. Further binutils directories given in `LXA_A64_EXTRA_BIN` (other versions) are run too |
| `AArch64: data oracle` | `tests/aarch64/data-oracle.sh quick` | The AArch64 data layer against `as`, `readelf` and `objdump` (milestone 16, step 16.8b; `docs/ASM-aarch64.md`, "Testing on AArch64"): programs the checker accepts under each code model, their sections, contents, symbols, `$x`/`$d` mapping runs, relocations and notes against the layout model, and the checker's refusals. It assembles but links and runs nothing, so `LXA_EXEC` is unused. The nightly run runs it in large mode, with Ubuntu's `binutils-aarch64-linux-gnu` on the x86-64 runner. Further binutils directories given in `LXA_A64_EXTRA_BIN` are run too |
| `AArch64: CLI output assembles` | `tests/aarch64/cli.sh` | The CLI (`--target=aarch64`, step 15.8) writes the source of every successful AArch64 case of `tests/json/cases.json` and of every fixture of `tests/json/aarch64/cases.json` that `check` accepts; `as --fatal-warnings` assembles each to an AArch64 object (also with `LXA_A64_EXTRA_AS`), with the expected relocation types (`a64relocs`) and relocations (`a64fixups`, or the alternative `a64fixupsFolded` where the case gives one: GNU `as` 2.42 and 2.45.1 fold a local function into its section symbol, as in `valid/localfn.json`, where 2.46 keeps the function's symbol) where the case gives them. Every case with `a64run` is linked with `gcc` and run under `${LXA_EXEC:-}` for its expected output: `valid/hello.json` (`-no-pie` and `-pie`, printing `hello`), and the milestone-16 fixtures `got.json`, `copyreloc.json`, the `canonical_plt*.json` cases, `interpose.json` and the `weak_*.json` calls, some against a shared library built from an assembly file (`dso`) or linked `-shared` with an executable (`main`), and the milestone-20 TLS fixtures; where a run gives them, the linked `main`'s instructions (`disasm`, `disasmAbsent`, by `objdump`; `disasmSeq` and `disasmSeqAbsent`, consecutive instructions, at successive addresses 4 bytes apart in `objdump -d -z` (no zero words elided), matching their expressions in order, present or absent: `tls_initial_exec_mrs.json` has `movz x2; mrs x3; movk x2; add x0, x2, x3`, `tls_initial_exec_mrs0.json`, GCC 15's `-O0` form, `mrs x3; movz x2; movk x2; add x0, x2, x3`, and `tls_initial_exec.json`, the negative control, `movz x2; movk x2; mrs x3; add` and not `movz; mrs; movk`; first, a self-test: two instructions at `0x100` and `0x108` of a synthetic listing are no run, their twin at `0x100` and `0x104` is), the executable's dynamic relocation types (`dynRelocs`, by `readelf`) and, with `main`, the linked library's dynamic relocations by type and symbol (`libDynRelocs`: `tls_descriptor.json` keeps `R_AARCH64_TLSDESC` against `tv`) are checked too. A run with `requires` (`lse.json`: `atomics`; `rcpc.json`: `lrcpc`, the Linux HWCAP names of FEAT_LSE and FEAT_LRCPC) is linked and disassembled whatever the CPU, but executed only when the CPU has them, read from `AT_HWCAP` by a probe run under `${LXA_EXEC:-}` (so under QEMU, its `-cpu`), and is reported as `skipped execution` otherwise; each feature in `LXA_A64_REQUIRE_CPU_FEATURES` must be present, and some case requiring it must have run and passed, which the CI step sets to `atomics,lrcpc` (the `ubuntu-24.04-arm` runner, and QEMU's default `max` CPU under `localci-arm`, have both). The mnemonic in the comment of each `.inst` word the CLI prints must be refused by every `as`, so no word is printed needlessly (step 20.5). Every program run, the probe's included, is bounded by `LXA_A64_RUN_TIMEOUT` seconds (60 by default), natively and under `LXA_EXEC` (a positive integer; `timeout --foreground`, so Ctrl-C still stops the program), and one that exits with 124 or 137 after the limit has passed fails as timed out, its output kept |
| `AArch64: end to end` | `tests/aarch64/e2e.sh` | The programs of `tests/aarch64/e2e/` (step 15.9: a framed function with a loop, a `bl` to C and a global counter; logical immediates, bitfields, `csel`/`csinc`, `madd`/`smulh`/`udiv`, `clz`/`rev`; branches relaxed across 40 KiB and 1.1 MiB), written by the CLI non-PIC and with `--pie`, assemble with `as --fatal-warnings` (also with `LXA_A64_EXTRA_AS`) to objects with exactly the expected relocation types, link with the C driver `e2e.c` (`gcc -fno-PIE -no-pie` and `-fPIE -pie`, to an EXEC and a DYN executable) and run, every result equal to C's; the printed source has exactly the far branches relaxed |
| `AArch64: link oracle` | `tests/aarch64/link-oracle.sh` | The code-model samples of `tests/A64LinkSample.lean` (step 16.9) linked with `gcc -no-pie`, `-pie -Wl,-z,text` and `-shared -Wl,-z,text` (with a PIE harness that interposes) and run under `${LXA_EXEC:-}`, every access equal to C's; every linked output its kind in the loader's view, with no `TEXTREL` and `PT_GNU_STACK` exactly `RW` (`tests/aarch64/elf_view.py check`, as in every AArch64 harness), and `.note.GNU-stack` on every object it assembles or compiles on its own; the negatives refused by `ld`; the `ld` facts of step 16.0; the copy-relocation and canonical-PLT samples and cases; veneers to a section 512 MiB away; the edges of the `ADR_PREL_PG_HI21`, `ADR_GOT_PAGE` and `PREL32` ranges, linked with `ld`. With `LXA_A64_EXTRA_BIN`, rerun with each directory first on PATH and given to `gcc -B`. The nightly run also runs it with Ubuntu's AArch64 cross toolchain and QEMU on the x86-64 runner |
| `AArch64: BTI link oracle` | `tests/aarch64/bti-link.sh` | What `ld` does to BTI-marked links of the CLI's output (milestone 21, step 21.16; `docs/ASM-aarch64.md`, "BTI", assumption BT2), with expectations per `ld` version (2.42, 2.45.1 and 2.46; another version fails until measured), every link `ld` alone: a far `bl` to a padless local label 512 MiB away (a direct `R_AARCH64_CALL26` in the object, beyond the linked `bl`'s reach) goes through a veneer to `ld`'s `bti c` stub in the same link unit, and the static image runs, under `${LXA_EXEC:-}` once per CPU of `LXA_A64_QEMU_CPUS` (default `max cortex-a57`), natively once; where BTI is enforced the trace shows veneer, stub, target, and a control with the stub's `bti c` replaced by a `nop` dies of SIGILL at the stub (a `max` profile must enforce, and on `cortex-a57` the control must run to completion; the hosted runner hides BTI, so the run is reported as not run there); the BTI PLT: the header's `bti c`, PIE entries padded in 2.45.1 and 2.46 and unpadded in 2.42, `-shared` entries unpadded, the non-PIC executable's canonical entry padded and reached by its `adrp`/`add`/`blr`, each entry's `br x17` through the slot of `ext`'s `R_AARCH64_JUMP_SLOT` among the rows the loader processes (`elf_view.py check rels` and `rows`), and the resolved destination's own `bti c`, `ext` looked up in the provider through its `DT_GNU_HASH`/`DT_HASH` as the loader does (`elf_view.py lookup`); `-z force-bti -z bti-report=error` refusing an unmarked input with status 1 (2.45.1, 2.46; 2.42 ignores the option with a warning); the PAC bit's AND, with a PAC-only input too (PAC, and BTI and PAC under `-z force-bti`) and disjoint masks (BTI with PAC: no note), and `-z force-bti` setting BTI only, also for an unmarked input alone, each mixed link in both orders. Every output's feature set is also read from its `PT_GNU_PROPERTY` segment, as the loader reads it (`elf_view.py property`, which requires `p_align` 8). It uses `as`, `ld`, `readelf` and `objdump`, and `tests/aarch64/hardening/bti_start.S`. Further binutils directories given in `LXA_A64_EXTRA_BIN` are run too |
| `AArch64: frames harness` | `tests/aarch64/frames/run.sh 150 1 2 3 4` | The frames harness (milestone 17; `docs/ASM-aarch64.md`, "Tests and the frames harness"): `check_cfi.py`'s self-tests, then four seeds of 150 random and the directed `Frame.function`s of every frame shape, assembled, linked `-pie` with the C driver and run under `${LXA_EXEC:-}`, with every unwind row checked against the instructions by `check_cfi.py`. Natively, it first checks that a load through a misaligned `sp` raises SIGBUS; under QEMU that self-test is skipped, and the script prints the skip. The nightly run runs ten seeds of 2000 with Ubuntu's AArch64 cross toolchain under QEMU |
| `AArch64: calls and varargs harness` | `tests/aarch64/calls-harness.sh quick 1 2` | The calls and varargs harness and the milestone-17 acceptance test (`docs/CALLS.md`, "The AAPCS64 calls and varargs harness"): `check_cfi.py`'s self-tests, every mutation of the prediction caught in each direction it affects, then two seeds of 150 random signatures with the boundary and acceptance ones, compiled with the `gcc` on PATH (GCC 13 or later), linked `-pie` and run under `${LXA_EXEC:-}`: the GCC oracle, directions A, R, B and C, every layout against GCC, and every generated function's unwind rows. Nothing is skipped under QEMU. The nightly run runs five seeds of 2000 with Ubuntu's AArch64 cross toolchain under QEMU |
| `AArch64: jump-table harness` | `tests/aarch64/jump-harness.sh quick 1` (the nightly run: `PATH=$d:$PATH LXA_EXEC="qemu-aarch64 -L /usr/aarch64-linux-gnu" tests/aarch64/jump-harness.sh long RUN`, with Ubuntu's AArch64 cross toolchain under QEMU, seed the run number) | The jump-table harness (milestone 19, step 19.8; `docs/ASM-aarch64.md`, "Jump tables on AArch64"): the directed and random dense switches of `tests/A64JumpHarness.lean` (`Jump.tableChecked` and `Jump.table`, each declared and accepted by `check` under every code model, with `Bti.off` and `Bti.on`), assembled with `as --fatal-warnings`, linked `-no-pie`, `-pie -z text` and as a `-shared -z text` library called from a PIE, and run under `${LXA_EXEC:-}` against GCC's C `switch` statements, in range and out of it (negative and 64-bit indices included), with every register outside the clobbers, `x30`, `sp`, `d8`–`d15` and (unchecked) NZCV kept, the counts exact and the inputs entered with (index and NZCV, read back by the trampoline) checked; every output its kind in the loader's view, with no `TEXTREL` and `PT_GNU_STACK` exactly `RW` (`elf_view.py check`); `jump_check.py` reading every linked table entry from the ELF (each table's length, each target its own case's or the default's label, decoded by `objdump`, and `bti j` under `Bti.on` by a bit check and by `objdump`; no loader relocation, `DT_RELR` included, on a table); the edge entries at `2^31 - 4` and `-2^31` linked static and run, and 4 bytes further refused by `ld` with exactly `relocation truncated to fit: R_AARCH64_PREL32`; the mutants and self-tests that make each check fail. It uses `gcc`, `as`, `ld`, `readelf`, `objdump` and `python3`. Nothing is skipped under QEMU (BTI is not enforced in either setting: milestone 21). Further binutils directories given in `LXA_A64_EXTRA_BIN` are run too, each verified through the actual assembly and link |
| `AArch64: builtins and select harness` | `tests/aarch64/builtins/run.sh quick 1 2` (the nightly run: `PATH=$d:$PATH LXA_EXEC="qemu-aarch64 -L /usr/aarch64-linux-gnu" tests/aarch64/builtins/run.sh long RUN`, with Ubuntu's AArch64 cross toolchain under QEMU, seed the run number) | The builtins and select harness (milestone 19, step 19.3; `docs/ASM-aarch64.md`, "Testing on AArch64"): `Builtin.bswap`, `clz` and `ctz` at every width, `Select.gpr` and `Select.csel` at every condition and width (NZCV from `msr nzcv` or an emitted `cmp`), `Const.movImm` and `trap` (`tests/A64BuiltinsGen.lean`), assembled with `as --fatal-warnings`, linked `-pie` with the C driver and run under `${LXA_EXEC:-}` against GCC's builtins and C's comparisons and ternaries: every result in all 64 bits, every other register, `x30`, NZCV, `sp` and `d8`–`d15` preserved, `sp` aligned at every call, `trap` raising SIGTRAP at a `brk #0x3e8` equal to GCC's `__builtin_trap()` (with `ulimit -c 0`), and exactly the checks and tallies the inventory gives; the mutants and self-tests that show each check fails. Natively, it first checks that a load through a misaligned `sp` raises SIGBUS; under QEMU that self-test is skipped, and the script prints the skip. It uses `gcc` and `as`. Further binutils directories given in `LXA_A64_EXTRA_BIN` are run too |
| `AArch64: PIC and interposition harness` | `tests/aarch64/pic-harness.sh quick` (the nightly run: `PATH=$d:$PATH LXA_EXEC="qemu-aarch64 -L /usr/aarch64-linux-gnu" tests/aarch64/pic-harness.sh long RUN`, with Ubuntu's AArch64 cross toolchain under QEMU, seed the run number) | The PIC and interposition harness (milestone 19, step 19.9; `docs/ASM-aarch64.md`, "Testing on AArch64"): generated `pic` shared libraries (every binding, visibility and interposer, references to the executable, a second library, libc and undefined weak names) loaded from GCC `-no-pie` and `-pie` executables and by `dlopen`, with lazy and eager binding, run under `${LXA_EXEC:-}`, every access equal to C's; no `TEXTREL`, the exact GOT and PLT inventory and dynamic symbols of `libgen.so`, and the whole of the generated object (sections and their headers, every byte, symbol, relocation and FDE) against the script's own model. It uses `gcc`, `as`, `ld`, `readelf`, `objdump` and `objcopy`. Quick mode is the exhaustive variant and 5 random ones, long mode 60. Further binutils directories given in `LXA_A64_EXTRA_BIN` are run too |
| `AArch64: blocks harness` | `tests/aarch64/blocks/run.sh quick 1` (the nightly run: `PATH=$d:$PATH LXA_EXEC="qemu-aarch64 -L /usr/aarch64-linux-gnu" tests/aarch64/blocks/run.sh long RUN`, with Ubuntu's AArch64 cross toolchain under QEMU, seed the run number) | The blocks harness (milestone 19, step 19.6; `docs/ASM-aarch64.md`, "Testing on AArch64"): `Block.copy` and `Block.set` (`tests/A64BlockGen.lean`) at every size 0 to 512 and alignment 1 to 16 (one random draw of each in quick mode, four in long mode) and the directed families, assembled with `as --fatal-warnings`, linked `-pie` with the C driver and run under `${LXA_EXEC:-}` against `memcpy` and `memset`, in an arena between guard pages with canaries: memory, every register of `x0`–`x29` outside the clobbers (not `x30` or the SIMD registers), NZCV, `sp` and its alignment, and exactly the number of checks the inventory gives; `check_blocks.py`'s model of every disassembled function (`objdump`); the mutants and the self-tests that make each check fail. Natively, it first checks that a load through a misaligned `sp` raises SIGBUS; under QEMU that self-test is skipped, and the script prints the skip. It uses `gcc`, `as` and `objdump`. Further binutils directories given in `LXA_A64_EXTRA_BIN` are run too |
| `AArch64: dynamic-stack harness` | `tests/aarch64/dynstack/run.sh 1` | The dynamic-stack harness (milestone 21, step 21.13; `docs/ASM-aarch64.md`, "Dynamic frames"): functions with dynamic frames (`tests/A64DynStackGen.lean`), checked by `emit` for each code model, linked `-no-pie`, `-pie` and as a shared library under a PIE with the C driver, and run under `${LXA_EXEC:-}`: VLA loops of 10,000 iterations return `sp` to its start (also at the loop's exit), `alloca` blocks survive calls until the return, `_Unwind_Backtrace` and `backtrace()` reach `main` through unsigned dynamic frames, and on an `mmap`'d stack a large allocation's first fault is a `SEGV_ACCERR` in a 64 KiB `PROT_NONE` gap above a sentinel, which is unchanged (with the system's pages and in a 64 KiB-page geometry). Each claim's negative control (no probes, no release, the last release skipped, a static frame's CFI, a block released before the call) must fail it in every case. It uses `gcc` and `as`. Further binutils directories given in `LXA_A64_EXTRA_BIN` are run too |
| `AArch64: hardening harness` | `LXA_A64_NATIVE_HWCAP2_BTI=0 LXA_A64_NATIVE_PAC_FLIPS="FPAC, FPACCOMBINE" tests/aarch64/hardening/run.sh` | The hardening harness (milestone 21, step 21.14): functions built with `--bti`, `--pac-ret` (`autiasp; ret` and `retaa`) and `--stack-protector` (`tests/A64HardeningGen.lean`), checked by `check` for each code model, assembled, linked and run, under an emulator once per CPU of `LXA_A64_QEMU_CPUS` (default `max cortex-a57`, as `$LXA_EXEC -cpu CPU`), natively once. Its six claims, each with its trust boundary: the `.note.GNU-stack` and `GNU_STACK` flags (`as`, `ld`); `readelf -n`'s bits equal `check`'s, and a link's are its stated set, which the AND of its relocatable inputs' must also give (no note and no `PT_GNU_PROPERTY` with the unmarked C object, which has no note, while the same link without it keeps its note), the marked links `-nostdlib` when the startup objects have no note (`as`, `readelf`, `ld`); BTI enforcement where `HWCAP2_BTI` is set, in a `-nostdlib -static` image: pointer calls (to leaves whose results differ), table dispatches by `br x2` (BTYPE 11, checked in each linked switch) onto the `bti j` cases (the default arm is reached by `b.hs`, a direct branch) and both sets' `br x16` tail calls run, and SIGILL exactly at a removed `bti c`, `bti j` or `paciasp` (BTYPE, `PROT_BTI`); where `HWCAP_PACA` is set, flipping bit 54 of the saved signed `x30` faults as the ID fields predict, SIGILL at `autiasp` and at `retaa` under FPAC and FPACCOMBINE, and without it the same program runs on the hint-only path (the PAC, FPAC, the keys); stack smashing reaches glibc's handler and a replacement exiting 42, without and with a frame pointer, told apart by `x29` at the probe, and in a dynamic frame with a live block, its canary at exactly `x29 − 8`, with controls without its failure call and with its canary moved (glibc's guard and handler); unwinding through signed dynamic frames, all 10 cases, with the linked `dyn_unwind`'s return form checked (`retaa`, or `autiasp; ret`), and a control without `.cfi_negate_ra_state` whose every case fails in the unwinding at the probe (libgcc, the CFI). The drivers' check counts must be the exact ones. A claim the CPU cannot run is reported as not run; a `max` profile must run every claim, with the FPAC and FPACCOMBINE faults, and `cortex-a57` must take the hint-only path. The hosted runner hides BTI: `LXA_A64_NATIVE_HWCAP2_BTI=0` fails the job if it starts exposing it, and the local gate is the only one that runs the BTI claim. `LXA_A64_NATIVE_PAC_FLIPS` pins the runner's PAC outcome (FPAC and FPACCOMBINE), so losing PAC or either fault fails the job; ad hoc native runs without it follow the CPU's ID fields. Further binutils directories given in `LXA_A64_EXTRA_BIN` are run too |

The arm job's other steps either don't depend on the machine (build, unit tests, audits,
headers, layering, the toy ELF writer) or only install tools.

## Cross tools for an x86-64 machine

Run `scripts/setup-aarch64-cross.sh DIR` on x86-64 Linux. It needs no root and no
distribution cross packages, and installs the following into DIR:

- **The Arm GNU Toolchain 15.2.Rel1**, x86_64-hosted, for `aarch64-none-linux-gnu`. It
  contains GCC 15.2.1, binutils 2.45.1 and glibc 2.42, and the glibc sysroot is
  `DIR/toolchain/aarch64-none-linux-gnu/libc`. The script downloads it from developer.arm.com,
  which serves it from armkeil.blob.core.windows.net.
  - `arm-gnu-toolchain-15.2.rel1-x86_64-aarch64-none-linux-gnu.tar.xz`
  - sha256 `9a685b335bd709d683a8c782253c37e8c36c10e6924e59e39d4769b02132eb43`
  - The script checks the tarball against this pin, and checks that the `.sha256asc` file Arm
    publishes beside the tarball gives the same value.
- **QEMU 11.1.4 user mode**, built from download.qemu.org's tarball with
  `--target-list=aarch64-linux-user --disable-docs --disable-werror --disable-tools
  --disable-download`, and
  installed in `DIR/qemu`.
  - `qemu-11.1.4.tar.xz`
  - sha256 `2ec793f6eb71425797906837e05f7539df2ba580810d5bcfcbb06f2dc9b07458`
  - QEMU publishes signatures but no checksum files. When `gpg` and `gpgv` are available, the
    script also verifies the `.sig` with the release key
    `CEACC9E15534EBABB82D3FA03353C9CEF108B584`. That is the key the QEMU download page names,
    fetched from keys.openpgp.org, where that page links. The pinned sha256 was taken from the
    tarball after its signature checked out.
  - The build needs a host C compiler, make, Python 3.10 or later with `venv` and
    `ensurepip` (the pinned setuptools needs 3.10), pkg-config, flex, bison and the glib-2.0
    development files (2.66 or later). The script checks these before downloading anything.
    It checks the host's `python3` only when it has to make `DIR/pyenv`; a recorded, working
    environment is reused.
  - With `--disable-download`, QEMU's configure fetches nothing. It installs the meson and
    `qemu.qmp` wheels bundled in the tarball into its build directory. Their installation
    needs setuptools and wheel, which a Python 3.12 install doesn't have. Without
    `--disable-download`, configure fetches them from PyPI unpinned. So the script makes a
    virtual environment, `DIR/pyenv`, from the host's `python3` and installs pinned PyPI
    wheels into it, each checked against the sha256 PyPI publishes:
    - `setuptools-84.2.1-py3-none-any.whl`, sha256
      `ca140b45d5325a9478f880e351484f62fef15f336462e449ca0c03c873d589c2`;
    - `wheel-0.48.0-py3-none-any.whl`, sha256
      `3217dcc807155e45db462d7ef2431f5ddda0d7273b700d05a67b271ceb1287ab`.

    No code from these wheels runs when they are installed. Configure is then run with
    `--python=DIR/pyenv/bin/python3`.
- **ninja 1.13.2**, only if PATH has no `ninja`. This is the official release binary
  `ninja-linux.zip`, sha256 `5749cbc4e668273514150a80e387a957f933c6ed3f5f11e03fb30955e2bbead6`,
  which is the digest GitHub publishes for that release asset.

DIR must not contain whitespace, since `LXA_EXEC` is split into words; the script refuses
such a DIR. Each component (`toolchain`, `qemu`, `ninja`, `pyenv`) records the pins it was
installed from in its own `.lxa-pins`. A rerun reuses a component only when that record
matches the script's pins and the component's executable is present. It refuses a component
whose record differs or is missing, or whose executable is gone, and asks for it to be deleted
(the Python environment is simply remade). QEMU also records which ninja built it
(`qemu/.lxa-build`), and `VERSIONS` reports that. `VERSIONS` is written
from these records, and the smoke test runs on every run.

The script unpacks each download into a new, empty directory. It runs nothing from an unpacked
tree except the toolchain's binaries and QEMU's own `configure` and build. Finally it builds a
static and a dynamic C program and runs each under QEMU.

The script leaves these files in DIR:

- `DIR/bin/aarch64-linux-gnu-*`: wrappers under the Debian names, and `DIR/bin/qemu-aarch64`.
- `DIR/wrap/{gcc,cc,g++,cpp,as,ld,objdump,objcopy,readelf,nm,ar,strip}`: the same tools under
  their native names.
- `DIR/env.sh`, which sets `LXA_AARCH64_CROSS`, `SYSROOT` and `LXA_EXEC`.
- `DIR/VERSIONS`.

To run one step by hand:

```sh
. DIR/env.sh
PATH=$LXA_AARCH64_CROSS/wrap:$LXA_AARCH64_CROSS/bin:$PATH tests/aarch64/toolchain.sh
```

**What only the hosted job checks.** Every `AArch64: …` step runs in both settings, but two
things run only on the arm runner:
- **a native fault on a misaligned `sp`.** QEMU user mode never faults on one, so the
  harnesses check `sp`'s alignment explicitly, in ways that work in both settings: the frames
  and calls harnesses at every helper and stub entry and statically at every reachable
  instruction with `check_cfi.py`, and the frames harness also in every trap's `ucontext`; the builtins and select
  harness at each call, at run time; the blocks harness in its driver, with `check_blocks.py`
  checking the disassembled accesses. The SIGBUS self-tests of the frames, builtins and select, and blocks
  harnesses need real hardware: each `run.sh` skips its self-test, with a message, when
  `LXA_EXEC` is set (the blocks harness still builds its probe, so a cross run catches a build
  failure);
- **unaligned data accesses on hardware.** The blocks harness's misaligned copies and sets run
  on real hardware only in the hosted job; under QEMU they run in emulation.

**The jobs' tools.** Apart from the two hardware-only checks above, the jobs differ in the
tools they are configured with, not in what they can check:
- the hosted arm job uses the runner's Ubuntu 24.04 tools: GCC 13.3, the oldest supported
  compiler, binutils 2.42 and glibc 2.39. The GCC 13.3 probe table under
  `tests/aarch64/abi/ubuntu-13.3.0/` was made on a hosted runner;
- the nightly QEMU job installs Ubuntu's AArch64 cross packages (`gcc-aarch64-linux-gnu`,
  `binutils-aarch64-linux-gnu`, `libc6-dev-arm64-cross`);
- the local gate uses the toolchain this document builds: `scripts/setup-aarch64-cross.sh`
  installs the Arm GNU 15.2.Rel1 bundle, whose GCC is 15.2.1, with binutils 2.45.1 or 2.46,
  and other binutils only where a step takes `LXA_A64_EXTRA_BIN`.

The committed probe tables come from GCC 13.3.0, 15.2.0 (Ubuntu's `aarch64-linux-gnu-gcc-15`)
and 15.2.1 (`docs/CALLS.md`, "The probe tables"); following this document gives only the
15.2.1 one. `calls-harness.sh` needs an AArch64-targeting GCC 13 or later as `gcc` on `PATH`:
its version check reads only the major version, so an x86-64 GCC passes it but cannot compile
and link the harness.

A step that skips a check under QEMU prints the skip. A PR that touches a step that skips a
check under QEMU, an existing skip such as the frames harness's SIGBUS self-test included,
needs a passing hosted arm job on its head before it merges.

**Differences from the runner.** The tools on `ubuntu-24.04-arm` are Ubuntu 24.04's: GCC 13,
binutils 2.42, glibc 2.39, with PIE by default. The cross GCC is newer and builds non-PIE by
default. The x86-64 binutils used for `--no-exec` are 2.42 on the runner and 2.46 in the local
gate. A failure in one setting only is fixed forward like any red main.

## The local gate

`localci.sh` runs the x86-64 job natively. A separate script, `localci-arm.sh`, then runs the
arm job's `AArch64: …` steps in ci.yml order, on the same commit, with:

- `PATH=DIR/wrap:DIR/bin:$PATH`;
- `LXA_EXEC="DIR/bin/qemu-aarch64 -L $SYSROOT"`;
- `LXA_X86_BIN` set to the pinned binutils 2.46.

`localci-arm.sh` skips the Lean-neutral steps: they already ran natively on that commit, which
it checks when given `localci.sh`'s log. Its log states that the hosted arm job remains
authoritative.
