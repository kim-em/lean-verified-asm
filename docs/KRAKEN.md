# Changes on the Kraken fork

Every change this project makes to Kraken lives on the fork
[`kim-em/kraken`](https://github.com/kim-em/kraken), as a topic branch, and is offered
to the human maintainer of this project as a proposed upstream PR when complete.
Agents never act on `AeneasVerif/kraken`.

- **Base:** `bump/v4.37.0-rc2` (`75260379d`): upstream `main` `7f5cad1` plus the toolchain
  bumps to `v4.37.0-rc2`, prepared by the maintainer.
- **Integration branch:** `integration` (`4f75e209d`): `bump/v4.37.0-rc2` with every topic
  branch below merged (`--no-ff`). This repository pins it.

Statuses: *in progress*, *on the fork*, *offered*, *opened upstream* (by the human),
*merged*.

| Change | Branch | Status | Notes |
|---|---|---|---|
| AT&T printer and parser: `*` on indirect `jmp`/`call` | `fix/att-indirect-branch-star` | on the fork | `jmp *sym` is memory-indirect; `*` optional as in GNU `as` |
| `cbtw`/`cwtl`/`cltq`, `cwtd`/`cltd`/`cqto` | `x64-sign-extend` | on the fork | Intel spellings also parsed |
| `leave` | `x64-leave` | on the fork | fuzzer setup may now point `%rbp` into the stack |
| `ud2`, `hlt`, `endbr64`, `mfence` | `x64-misc` | on the fork | new `Effects.invalid_opcode`, `Effects.halt` |
| `xadd`, `cmpxchg`, `cmpxchg16b` | `x64-xadd-cmpxchg` | on the fork | failed 32-bit register `cmpxchg` keeps the upper half (hardware and SDE), TODO vs. SDM pseudo-code |
| `lock` prefix | `x64-lock-prefix` | on the fork | stacked on `x64-xadd-cmpxchg`; `lock : Bool` on `Instr.regular` |
| `%fs:`/`%gs:` segment overrides, `fsBase`/`gsBase` | `x64-fs-segment` | on the fork | `lea` ignores the base; asm runner sets bases with `arch_prctl` |
| legacy `movd`/`movq`/`movss`/`movsd`/`movapd` | `x64-sse-moves` | on the fork | upper lanes kept (legacy SSE) |
| symbol modifiers `ConstExpr.sym` (`@GOTPCREL`, `@PLT`, `@tpoff`, `@gottpoff`, `@tlsgd`, `@tlsld`, `@dtpoff`) | `x64-sym-modifiers` | on the fork | merged into `integration` at `4f75e209d`; `usedLabels` excludes modified symbols |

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

## Kraken gaps found by the program layer

Candidates for further fork changes (see `LeanX86Asm/Program/X86.lean`). Until each is fixed,
`X86.instrIssues` and the checker reject the forms the AT&T printer would print unfaithfully;
each restriction is lifted when its gap is fixed on the pinned fork commit. Gaps 3 and 4 are
being fixed on `fix/att-printer-encodability` (with `leavew`).

1. **Quoting.** The AT&T printer writes labels raw in instruction operands (`ATT.const`, `jcc`,
   `jrcxz`), so names that GNU `as` needs quoted (spaces, `$`, non-ASCII, leading digit, …)
   print as invalid source. Workaround: the checker rejects non-plain names in instruction
   operands (`quotedNameInInstr`); data words are printed here and quote names. Fix: quote names
   in `ATT.const` and the branch-target printers.
2. **Grouping.** `ATT.const` ignores precedence: `.sub a (.add b c)` prints as `a-b+c`, and
   `9-(4-1)` as `9-4-1`. It also prints `after_current_instruction` as `.` outside the
   RIP-relative and branch-target special cases. Workaround: instruction operands are limited to
   integers, `l`, `l@m`, `a ± i` and `l₁ - l₂` (`operandShape`); data words use
   `X86.const`, which parenthesises.
3. **Unanchored branch targets.** `jmp (.rel e)` prints as `jmp e`, which `as` reads as the
   absolute target `e`, while Kraken's semantics adds `e` to the end of the instruction; only
   `.rel (e - after_current_instruction)` prints faithfully. Similarly an unanchored `(%rip)`
   displacement naming a label. Workaround: `unanchoredBranch`, `unanchoredRipDisp`.
4. **`nop N`.** Printed as `nop N`, which `as` reads as a memory operand. Workaround: `nop N`
   (`2 ≤ N ≤ 9`) is printed here as the SDM's recommended `N`-byte sequence; other lengths are
   rejected (`nopLength`).
5. **Modifier placement.** Kraken accepts PC-relative modifiers only in PC-relative positions
   by convention, but nothing in the AST enforces it. Workaround: `misplacedModifier`.
