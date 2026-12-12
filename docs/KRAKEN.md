# Changes on the Kraken fork

Every change this project makes to Kraken lives on the fork
[`kim-em/kraken`](https://github.com/kim-em/kraken), as a topic branch, and is offered
to the human maintainer of this project as a proposed upstream PR when complete.
Agents never act on `AeneasVerif/kraken`.

- **Base:** `bump/v4.37.0-rc2` (`75260379d`): upstream `main` `7f5cad1` plus the toolchain
  bumps to `v4.37.0-rc2`, prepared by the maintainer.
- **Integration branch:** `integration` (`5b766f986`): `bump/v4.37.0-rc2` with every topic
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

## Kraken gaps found by the frames proofs (milestone 5)

The `FragmentSpec` composition lemma from gap 3 is now `FragmentSpec.seq`/`seq_exit` in
`LeanX86Asm/Verified.lean`.

8. `kstep` does not step an instruction whose register is a variable (e.g. `pushq %❰r.reg❱`
   for `r : CalleeSaved`) unless the function computing the register is marked `@[kstep]`
   locally (`attribute [local kstep] CalleeSaved.reg`).
9. `ecancel` does not reliably use hypotheses whose separating conjuncts mention `let`-bound
   names, or whose literals differ only up to evaluation (`8 * 2` vs `16`). The workaround is
   to unfold the names, or `refine cast (congrFun ?_ _) h; ecancel`, or explicit `sep_assoc`
   rewriting.
10. `bv_omega` is very slow, or never terminates, on goals with several `BitVec.ofNat` sums. The
    workaround is `simp only [BitVec.ofNat_add]` and then `grind`.
11. The stack separation logic (`Reserve`/`Owned`) has no form for a reservation of
    statically unknown size: realignment by `andq $-A, %rsp` consumes between 0 and `A - 16`
    bytes, and a dynamic allocation a run-time amount. `tailrec_loop` exists for the probe
    loop, but a frame invariant over such a reservation is still to be designed. So realigned
    and dynamic frames are not verified yet (milestone 8).
12. `kstep` logs a `BEGIN/END KSTEP` info message per use, which floods the build output.
13. Specifications are about end states only (`Eventually`), so a body contract cannot
    require that every `call` it executes happens at an aligned `%rsp`. Now addressed here:
    `LeanX86Asm/Guarded.lean` defines guarded runs (`gstep`, with a condition at every
    executed `call`) and redoes `mono_of_zeroSizePrefix`, `append_left` and `append_right`
    for them. `function_correct_calls` uses them. Still missing in Kraken: `kstep` drives only
    `step1`, so guarded runs are built from call-free pieces (`GSpec.of_noCalls`) and
    `call_rule`, and calls out of the program are still gap 4.
14. Kraken has no notion of a program inside a larger one beyond one level of `++`
    (`append_left`/`append_right` need the *other* part to be label-closed). A part that
    calls a procedure elsewhere in the program, or a deeply nested part, needs `Sub` (here, in
    `Guarded.lean`: a program at its induced layout inside a larger one, closed under
    composition). Kraken also has no lemma that steps a `call` in an abstract program.
    `call_step` here builds one from `eventually_of_interp` and `store_sep`.
15. `Eventually` only says some end state is reached, not the first one. A callee contract
    "eventually back at `ra'` with `SysV.Ret`" can be met by a later return to `ra'` after
    the caller's code has run again. `Guarded.lean` adds `gstepUntil` (a guarded run that
    must not pass a stop condition before it ends), and callee contracts here stop at the
    first return to `ra'` at the caller's `%rsp + 8` (`Returned`). Kraken has no lemma that
    steps a `ret` under such a run. `ret_stepUntil` here builds one.
