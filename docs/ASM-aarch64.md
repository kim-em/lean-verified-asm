# The AArch64 target

**Status: not yet supported.** This is the AArch64 part of the guide for backend authors,
beside the shared [`ASM.md`](ASM.md) and the x86-64 part [`ASM-x86_64.md`](ASM-x86_64.md).
AArch64 is planned as a first-class target (PLAN.md, milestones 14–22); this document records
what exists today and will grow with those milestones into the full specification: every
type, instruction form, building block contract and link-model assumption for AArch64.

## What a backend can use today

Nothing yet: there is no AArch64 instruction codec, checker, printer instance, encoder or
building block, so an AArch64 program cannot be checked, printed or written.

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

* the `Arch` instance, the instruction and operand JSON codec, the checker, the printer's
  instruction rendering, the encoder and decoder with branch relaxation, and target dispatch
  in the CLI (milestone 15);
* relocation kinds, code models with their lowering and range theorems, the link model's
  AArch64 instance, ELF hygiene and the data and link oracles (milestone 16; TLS in 20);
* AAPCS64 frames, CFI, the classifier and varargs (milestone 17, integer part; floating point
  and HFAs in milestone 18);
* the building blocks (milestones 18 and 19), atomics and TLS (20), the dynamic stack, BTI,
  PAC and the stack protector with the property note (21), and the peephole rules and direct
  ELF output with the mapping symbols (22).
