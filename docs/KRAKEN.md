# Changes on the Kraken fork

Every change this project makes to Kraken lives on the fork
[`kim-em/kraken`](https://github.com/kim-em/kraken), as a topic branch, and is offered
to the human maintainer of this project as a proposed upstream PR when complete.
Agents never act on `AeneasVerif/kraken`.

- **Base:** `bump/v4.37.0-rc2` (`75260379d`): upstream `main` `7f5cad1` plus the toolchain
  bumps to `v4.37.0-rc2`, prepared by the maintainer.
- **Integration branch:** `integration` (`b20d11486`): `bump/v4.37.0-rc2` with every topic
  branch below merged (`--no-ff`). This repository pins it.

Statuses: *in progress*, *on the fork*, *offered*, *opened upstream* (by the human),
*merged*.

| Change | Branch | Status | Notes |
|---|---|---|---|
| AT&T printer and parser: `*` on indirect `jmp`/`call` | `fix/att-indirect-branch-star` | on the fork | `jmp *sym` is memory-indirect; `*` optional as in GNU `as` |
| `cbtw`/`cwtl`/`cltq`, `cwtd`/`cltd`/`cqto` | `x64-sign-extend` | on the fork | Intel spellings also parsed; 8-bit forms print as the rejected `cbwb`/`cwdb` (`6aeb73f27`) |
| `leave` | `x64-leave` | on the fork | fuzzer setup may now point `%rbp` into the stack; 16-bit `leave` prints and parses as `leavew` (`41f8e108c`) |
| `ud2`, `hlt`, `endbr64`, `mfence` | `x64-misc` | on the fork | new `Effects.invalid_opcode`, `Effects.halt` |
| `xadd`, `cmpxchg`, `cmpxchg16b` | `x64-xadd-cmpxchg` | on the fork | failed 32-bit register `cmpxchg` keeps the upper half (hardware and SDE), TODO vs. SDM pseudo-code |
| `lock` prefix | `x64-lock-prefix` | on the fork | stacked on `x64-xadd-cmpxchg`; `lock : Bool` on `Instr.regular` |
| `%fs:`/`%gs:` segment overrides, `fsBase`/`gsBase` | `x64-fs-segment` | on the fork | `lea` ignores the base; asm runner sets bases with `arch_prctl` |
| legacy `movd`/`movq`/`movss`/`movsd`/`movapd` | `x64-sse-moves` | on the fork | upper lanes kept (legacy SSE) |
| symbol modifiers `ConstExpr.sym` (`@GOTPCREL`, `@PLT`, `@tpoff`, `@gottpoff`, `@tlsgd`, `@tlsld`, `@dtpoff`) and `SymbolResolver` | `x64-sym-modifiers`, `x64-resolver-step` | on the fork | merged into `integration` at `4f75e209d` and `02e34ac`; the parser admits PC-relative modifiers only in `(%rip)` displacements and branch targets |
| AT&T printing `as` assembles to the intended instruction: SDM `nop 2..9`, `%eip` and `addr32`, `.rel k` branches relative to `.` | `fix/att-printer-encodability` | on the fork | `6dc6cf042`, merged at `95c6f418d`; fixes encoder gaps 8, 9 and 11 |
| `bt`, `bts`, `btr` | `x64-bt-family` | on the fork | `bbad0b3d0`; shares `MachineData.bitTest` with `btc` |
| `notrack` prefix on `jmp`/`call` | `x64-notrack` | on the fork | `notrack : Bool` on `Operation.jmp`/`call`; the parser rejects it on direct branches (`245316d6e`), the AST does not (the encoder does) |

Commits made directly on `integration` (interactions between topic branches, carried by the
second of the two branches when that one is offered upstream):

| Change | Commit | Carried by | Status |
|---|---|---|---|
| `cmpxchg16b` uses `MachineData.linear` (segment base) for its alignment check, load and store | `5b766f986` | whichever of `x64-xadd-cmpxchg` / `x64-fs-segment` is offered second (its `lock` tests also need `x64-lock-prefix`) | on the fork |

All branches are based on `bump/v4.37.0-rc2` and run Kraken's CI on the fork. None has been offered upstream yet.

## Kraken gaps found by the feasibility proofs

Candidates for further fork changes (see `LeanX86Asm/Feasibility/`):

1. `kstep` does not step AVX instructions (`AvxOperation.interp` is not `@[kstep]`).
2. `kstep` leaves `AddressSize.address_size` terms unsimplified in memory addresses.
3. No sequencing lemma for program fragments (here: `LeanX86Asm/Feasibility/Seq.lean`) and no
   `FragmentSpec` composition lemma.
4. The `Eventually.append_*` lemmas need label-closed fragments; a version needing only the
   labels actually executed would allow bodies that call or reference outside symbols.
5. No memory-image predicate connecting `.word`/data directives to `dmem`.
6. Specs can only be stepped at literal instruction indices, so a fragment can't be proved once
   and reused at any position.
7. Kraken's `assert!`-in-`run_meta` tests only log a PANIC and never fail the build.

## Kraken gaps found by the encoder (milestone 3)

Status at the pinned `b20d11486`:

8. ~~Printer: `nop N` is read by GNU `as` as a memory operand.~~ Fixed for 1–9 bytes (the SDM's
   forms); 10 and 11 bytes (GNU `as`'s padding `nop`s) still print as `nop N`, and the oracle
   spells them itself.
9. ~~Printer: `%rip`-relative and absolute addresses at 32-bit address size are not
   expressible.~~ Fixed (`%eip`, `addr32`).
10. ~~Printer: 8-bit `cbw`/`cwd` print as `cltq`/`cqto`.~~ Fixed (`cbwb`/`cwdb`, which `as`
    rejects; likewise `leavel`).
11. ~~Printer: `jmp`/`call` to `.rel (.int64 k)` prints `jmp k`.~~ Fixed (`.`-relative). A
    `.rel` displacement that is an unanchored symbol prints as `jmp .+5+sym`, which `as`
    rejects; the oracle leaves those to the round-trip test.
12. Missing: scalar SSE arithmetic/compares/conversions, `andps`-family bitwise ops (waiting on
    kim-em/lean-x86-float#1). ~~`notrack`, `bt`/`bts`/`btr`~~ added.
