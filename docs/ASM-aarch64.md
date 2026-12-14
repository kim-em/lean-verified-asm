# The AArch64 target

**Status: not yet supported.** This is the AArch64 part of the guide for backend authors,
beside the shared [`ASM.md`](ASM.md) and the x86-64 part [`ASM-x86_64.md`](ASM-x86_64.md).
AArch64 is planned as a first-class target (PLAN.md, milestones 14–22); this document records
what exists today and will grow with those milestones into the full specification: every
type, instruction form, building block contract and link-model assumption for AArch64.

## What a backend can use today

Nothing yet: there is no AArch64 instruction codec, printer instance or building block, so an
AArch64 program cannot be checked, printed or written. The instruction encoder and the
per-instruction checker exist as library code (see "The encoder (milestone 15, step 15.3)" below), not yet behind the
CLI.

* **The CLI** reserves the target: `lean-verified-asm … --target=aarch64` exits 2 (`not yet
  supported: --target=aarch64`), as does `inline-asm --target=aarch64`, and a JSON program
  whose `"target"` is `"aarch64"` exits 2 under any `--target=` (see [`ASM.md`](ASM.md), "The
  CLI"). `--cet` with a target other than `x86_64` is a usage error (exit 1). Milestone 15
  adds the AArch64 backend, its JSON codec and target dispatch.
* **The architecture-neutral core** (`VerifiedAsm`: programs, the printer, the structural
  checker, the JSON format, the ELF writer) is written over `Arch` and imports nothing of
  x86-64 (the layering check, `scripts/check-layering.sh`, enforces it). It has no AArch64
  `Arch` instance yet. What it will need is exercised by a toy architecture,
  `tests/ToyArch.lean`: string instructions printed with AArch64's `//` comments, and an
  AArch64 ELF object (`EM_AARCH64`, `R_AARCH64_CALL26`/`ABS64`/`ABS32`/`PREL32`, the CIE with
  return address `x30` and `DW_CFA_def_cfa sp, 0`) written through `VerifiedAsm.Elf.writeObject`
  alone and read back by `readelf` in CI (`tests/elf/toy.sh`, step "Generic ELF writer on
  AArch64", in both jobs).
* **CI** builds and tests the architecture-neutral parts on `ubuntu-24.04-arm` too (the arm
  job of `.github/workflows/ci.yml`), and runs its `AArch64: …` steps; see "Testing on
  AArch64" below.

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
  arithmetic), never a symbol. A branch, `adr` or `adrp` target is a literal `.int64 k`, a
  displacement relative to the instruction (as Kraken and GNU `as` read it), or `sym + k`, a
  fixup; any other constant target is absolute in Kraken and refused. `:lo12:(sym + k)` is taken
  by `add` (immediate, without `lsl #12`) and by a single load or store's unsigned offset (and
  `prfm`'s); `:pg_hi21:(sym + k)` by `adrp`. The relocation modifiers (`ConstExpr.sym`) and
  `hi12` are refused (milestones 16 and 20).
* `adrp` to a literal is a page displacement, a multiple of 4096 (Kraken's `(pc + k) & ~0xfff`
  is the hardware's `(pc & ~0xfff) + k` only then). GNU `as` refuses integer `adrp` targets:
  the encoder accepts them, as the normal form the decoder (step 15.4) will produce; the
  printer's rules refuse them.

**Relocation kinds** (AAELF64; `RelocInfo.apply` checks range, scaling and alignment):
`CALL26` (`bl`) and `JUMP26` (`b`), ±128 MiB; `CONDBR19` (`b.cond`, `cbz`, `cbnz`), ±1 MiB;
`TSTBR14` (`tbz`, `tbnz`), ±32 KiB; `ADR_PREL_LO21` (`adr`), ±1 MiB; `ADR_PREL_PG_HI21`
(`adrp`), `Page(S + A) - Page(P)` in ±4 GiB; `ADD_ABS_LO12_NC`; `LDST8`/`16`/`32`/`64_ABS_LO12_NC`
by the access size (`prfm` uses `LDST64`), the low bits of the address a multiple of the size;
and for data, `ABS64`, `ABS32` (`[-2^31, 2^32)`), `PREL32` (the same) and `PREL64`.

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
`sub`) or one above 4095 (it adds `lsl #12`); `movz`/`movk`/`movn` of a negative immediate.

**The byte register-offset `S` bit.** Kraken prints the index shift (`ldrb w0, [x1, x2, lsl
#0]`), which GNU `as` encodes with `S = 1` for a byte access (and `S = 0` without the
amount); the encoder gives `S = 1`. For wider accesses `#0` is `S = 0`.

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

* the `Arch` instance, the instruction and operand JSON codec, the program checker, the
  printer's instruction rendering, the decoder, branch relaxation, and target dispatch in the
  CLI (milestone 15; the encoder and the per-instruction checker exist, above);
* relocation kinds, code models with their lowering and range theorems, the link model's
  AArch64 instance, ELF hygiene and the data and link oracles (milestone 16; TLS in 20);
* AAPCS64 frames, CFI, the classifier and varargs (milestone 17, integer part; floating point
  and HFAs in milestone 18);
* the building blocks (milestones 18 and 19), atomics and TLS (20), the dynamic stack, BTI,
  PAC and the stack protector with the property note (21), and the peephole rules and direct
  ELF output with the mapping symbols (22).
