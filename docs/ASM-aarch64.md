# The AArch64 target

**Status: not yet supported.** This is the AArch64 part of the guide for backend authors,
beside the shared [`ASM.md`](ASM.md) and the x86-64 part [`ASM-x86_64.md`](ASM-x86_64.md).
AArch64 is planned as a first-class target (PLAN.md, milestones 14–22); this document records
what exists today and will grow with those milestones into the full specification: every
type, instruction form, building block contract and link-model assumption for AArch64.

## What a backend can use today

The `Arch` instance `aarch64` (below, "The `Arch` instance"): an AArch64 program
(`AArch64Asm.Program`) can be built in Lean over Kraken's AArch64 AST, printed as GNU `as`
source and checked by the core's structural checker. There is no AArch64 encoder, instruction
checker (encodability, features), JSON codec, CLI backend or building block yet, so the
structural check does not establish that `as` accepts a program, and the CLI cannot read or
write one.

* **The CLI** reserves the target: `lean-verified-asm … --target=aarch64` exits 2 (`not yet
  supported: --target=aarch64`), as does `inline-asm --target=aarch64`, and a JSON program
  whose `"target"` is `"aarch64"` exits 2 under any `--target=` (see [`ASM.md`](ASM.md), "The
  CLI"). `--cet` with a target other than `x86_64` is a usage error (exit 1). Milestone 15
  adds the AArch64 backend, its JSON codec and target dispatch.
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

## The `Arch` instance

`AArch64Asm.aarch64 : Arch` (module `AArch64Asm.Program.AArch64`, milestone 15, step 15.2) has
`Instr := Kraken.AArch64.Instr` and `Const := Kraken.AArch64.ConstExpr`, Kraken's types
unchanged; `AArch64Asm.Program`, `Item` and `Section` abbreviate the core's types over it.

| Field | AArch64 |
|---|---|
| `printInstr` | Kraken's printer, `Kraken.AArch64.Print.instr` |
| `printWord n e` | `.byte`, `.2byte`, `.4byte`, `.8byte` and the word's shape: the value, `sym`, `sym+k`, `sym-k`, `sym+k-.`, `a-b` (names quoted when needed) |
| `wordShape` | `constant` (a label-free `+`/`-` expression of integers), any width; `diff` (`a - b`), any width; `abs` (`sym ± k`) and `pcRel` (`sym ± k - .`) in 4 or 8 bytes. No relocation modifiers |
| `printCodeAlign k` | nothing for `k ≤ 2` (instructions are 4 bytes), else `.p2alignl k, 0xd503201f` (`nop` fill) |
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
  `str`, their byte, halfword and signed forms, `ldrsw`); not in pairs, `ldur`/`stur`, `prfm`
  or any other instruction.
* Every other constant (arithmetic and logical immediates, `movz`/`movk`/`movn`, offsets) is a
  plain integer. Kraken prints a label immediate as `#l`, which `as` reads as an immediate.
* Nowhere a relocation modifier (Kraken's `ConstExpr.sym`: the GOT and TLS operators,
  milestones 16 and 20), `:hi12:`, or the current instruction's address (Kraken prints both
  `before_current_instruction` and `after_current_instruction` as `.`).
* No literal load (`ldr Rt, label`, `ldr Rt, =value`: decision D6 of the milestone-15 plan;
  `as` builds a hidden pool for `=`), and no `blr` marked by `.tlsdesccall` (milestone 20).
* No addend `k` is `Int64.minValue`.

Kraken writes compound constants in parentheses (`b (l + 4)`, `adrp x0, :pg_hi21:(d - 4)`),
which GNU `as` reads as written. Whether each value fits its field (immediate ranges and
scaling, bitmask immediates, register classes, branch ranges) is encodability, for the encoder
(step 15.3); until then a structurally valid program can still hold an instruction `as`
rejects. `retaa`/`retab` need `.arch_extension pauth` in the source, which the backend will
print when the `pauth` feature is on (step 15.8). Names Kraken's printer would have to quote
are refused by the core (`quotedNameInInstr`).

## Testing on AArch64

PLAN.md, *Testing*, runs every test natively on each architecture's runner. Until the AArch64
harnesses exist (milestones 15–22), the arm job runs:

* the architecture-neutral steps: the build, the unit tests, the audits, the layering check,
  and the toy AArch64 object;
* the x86-64 tests that need no x86-64 machine:
  * `tests/cli-smoke.sh --no-native`: the CLI's exit codes, without the two checks that
    disassemble x86-64 objects;
  * `tests/json/run.py --no-native`: the schema and the decoder only;
  * `tests/json/run.py --no-exec`: the `as` text path, with Ubuntu's x86-64 cross binutils,
    without linking or running;
* `tests/aarch64/toolchain.sh`: the AArch64 toolchain itself, on a hand-written program.
* `tests/aarch64/printed.sh`: the AArch64 printer's output assembles (step "AArch64: printed
  programs assemble"). `lake exe a64-printed` prints the programs of
  `tests/A64ProgramTests.lean` (every instruction form `instrIssues` accepts, `retaa`/`retab`
  after `.arch_extension pauth`, and a program with CFI, line information, comments, code
  alignment and every data-word shape); `as --fatal-warnings` must assemble each to an
  AArch64 object whose `.text` has exactly the expected size. Locally it also runs with
  binutils 2.46 (`LXA_A64_EXTRA_AS`), so that every available version accepts the forms.

The steps named `AArch64: …` also run in the local merge gate on x86-64, with the cross tools
and QEMU user mode that `scripts/setup-aarch64-cross.sh` installs. The executables they run are
prefixed with `${LXA_EXEC:-}`. **The hosted arm job, on real hardware with Ubuntu's tools,
remains the authoritative check.** [`AARCH64-TOOLCHAIN.md`](AARCH64-TOOLCHAIN.md) gives the
conventions such steps follow, the pinned toolchain and QEMU, and the local gate.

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

* the instruction and operand JSON codec, the instruction checker, the encoder and decoder
  with branch relaxation, and target dispatch in the CLI (the rest of milestone 15);
* relocation kinds, code models with their lowering and range theorems, the link model's
  AArch64 instance, ELF hygiene and the data and link oracles (milestone 16; TLS in 20);
* AAPCS64 frames, CFI, the classifier and varargs (milestone 17, integer part; floating point
  and HFAs in milestone 18);
* the building blocks (milestones 18 and 19), atomics and TLS (20), the dynamic stack, BTI,
  PAC and the stack protector with the property note (21), and the peephole rules and direct
  ELF output with the mapping symbols (22).
