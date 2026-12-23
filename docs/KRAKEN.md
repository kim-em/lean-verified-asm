# Changes on the Kraken fork

Every change this project makes to Kraken lives on the fork
[`kim-em/kraken`](https://github.com/kim-em/kraken), as a topic branch, and is offered
to the human maintainer of this project as a proposed upstream PR when complete.
Agents never act on `AeneasVerif/kraken`.

- **Base:** `bump/v4.37.0-rc2` (`75260379d`): upstream `main` `7f5cad1` plus the toolchain
  bumps to `v4.37.0-rc2`, prepared by the maintainer.
- **Integration branch:** `integration` (`5e3ca8735`), fast-forwarded to the pinned branch:
  `bump/v4.37.0-rc2` with every topic branch below merged, each as its row says (a merge
  commit, or a fast-forward), then the toolchain bumped to `v4.37.0` (`f458ac488`, on top of
  `f88280b3f`; `lean-toolchain` only, the same change as upstream's
  [#369](https://github.com/AeneasVerif/kraken/pull/369)), then the float library required at
  its `v4.37.0` tag (`775e797c4`), then the toolchain bumped to `v4.38.0-rc1` (`70202c2b7`
  moves the `ToExpr` deriving import; `6819b3fa6` bumps `lean-toolchain`) and the float
  library required at its `v4.38.0-rc1` tag (`35c1bf141`), then the history of the pinned
  branch below.
- **Pinned branch:** `prep/a64-reviewed` (`5e3ca8735`): `prep/v4.38.0-rc2` `385120a3e` plus
  `491390fde`, which replaces the `a64-groundwork` and `a64-relocmods` content with the
  reviewed versions opened upstream as
  [#415](https://github.com/AeneasVerif/kraken/pull/415) and
  [#416](https://github.com/AeneasVerif/kraken/pull/416) (their rows below), then
  `a64-mem-untagged` merged (`5e3ca8735`). `491390fde` is the delta from the first port of the
  old content onto upstream `main` (`903307d64`) to `a64-relocmods-upstream` `25cbeb945`, applied
  as a three-way merge, so every other topic branch's change is kept; its message lists the
  interactions with them. This repository pins it, by its GitHub URL.
- **Previously pinned:** `prep/v4.38.0-rc2` (`385120a3e`): `m20-integration` `ac6419f05` plus
  one commit, the toolchain bumped to `v4.38.0-rc2` and the float library required at
  `780e83b78` (lean-hardware-float main, its toolchain-only rc2 bump, #100).
- **Previously pinned:** `m20-integration` (`ac6419f05`): `prep/hwfloat-value-types` `ced3a53db`
  with milestone 20's AArch64 topic branches merged, in this order, each by a merge commit:
  `a64-ordered` (`cd651414a`), `a64-fuzz-readback` (`1301366e0`), `a64-exclusive`
  (`ced8efe74`), `a64-lse` (`23f49ea29`) and `a64-tls-addend` (`da3c7fd31`); then two commits of
  its own (see the second table). The conflicts were
  between the topic branches' additions to the same lists, match arms and README sections, which
  the merges keep side by side; `a64-exclusive` and `a64-lse` share one `MemWidth.W128` and one
  `RegWidth.pair` (both branches carry the same `Syntax.lean` change), whose docstring names
  both uses, the store-exclusive pair and the compare and swap pair. `integration` does not move
  until the maintainer fast-forwards it.
- **Previously pinned:** `prep/hwfloat-value-types` (`ced3a53db`): `integration` `35c1bf141`
  plus one commit, the port to lean-hardware-float's value-type API (see the table). It is not
  merged into `integration`; the branch is kept (never deleted or force-pushed) because this
  repository's history pins its commits.
- **lean-hardware-float:** `x64-sse-scalar` makes Kraken require the float library (a
  module-system revision, which Kraken, built with the module system, can import); this
  repository gets it through Kraken's manifest. Since `hwfloat-rename` Kraken requires it as
  Lake package `hardwarefloat` from
  [`kim-em/lean-hardware-float`](https://github.com/kim-em/lean-hardware-float), at
  `780e83b78` (the value-type API on `v4.38.0-rc2`) since `385120a3e`, at `cc7213acf` (the value-type API, tagged `v4.38.0-rc1-patch1`) since `ced3a53db`, at its tag
  `v4.38.0-rc1` (`030807f8b`) from `35c1bf141`, at its tag `v4.37.0` (`1863eea3c`) from `775e797c4` and at `c4fd9b38c` before that; until then it was `x86float` from `kim-em/lean-x86-float` (the repository's former name) at
  `6e4f0bc52`.

Statuses: *in progress*, *on the fork*, *offered*, *opened upstream* (by the human),
*merged*.

| Change | Branch | Status | Notes |
|---|---|---|---|
| AT&T printer and parser: `*` on indirect `jmp`/`call` | `fix/att-indirect-branch-star` | on the fork | `jmp *sym` is memory-indirect; `*` optional as in GNU `as` |
| `cbtw`/`cwtl`/`cltq`, `cwtd`/`cltd`/`cqto` | `x64-sign-extend` | on the fork | Intel spellings also parsed; 8-bit forms print as the rejected `cbwb`/`cwdb` (`6aeb73f27`) |
| `leave` | `x64-leave` | on the fork | fuzzer setup may now point `%rbp` into the stack; 16-bit `leave` prints and parses as `leavew`, 8/32-bit as rejected spellings (`41f8e108c`, gap 7) |
| `ud2`, `hlt`, `endbr64`, `mfence` | `x64-misc` | on the fork | new `Effects.invalid_opcode`, `Effects.halt` |
| `xadd`, `cmpxchg`, `cmpxchg16b` | `x64-xadd-cmpxchg` | on the fork | failed 32-bit register `cmpxchg` keeps the upper half (hardware and SDE), TODO vs. SDM pseudo-code |
| `lock` prefix | `x64-lock-prefix` | on the fork | stacked on `x64-xadd-cmpxchg`; `lock : Bool` on `Instr.regular` |
| `%fs:`/`%gs:` segment overrides, `fsBase`/`gsBase` | `x64-fs-segment` | on the fork | `lea` ignores the base; asm runner sets bases with `arch_prctl` |
| legacy `movd`/`movq`/`movss`/`movsd`/`movapd` | `x64-sse-moves` | on the fork | upper lanes kept (legacy SSE) |
| symbol modifiers `ConstExpr.sym` (`@GOTPCREL`, `@PLT`, `@tpoff`, `@gottpoff`, `@tlsgd`, `@tlsld`, `@dtpoff`) and `SymbolResolver` | `x64-sym-modifiers`, `x64-resolver-step` | on the fork | merged into `integration` at `4f75e209d` and `02e34ac`; the parser admits PC-relative modifiers only in `(%rip)` displacements and branch targets; `ConstExpr.usedLabels` excludes modified symbols (still at `b20d11486`), so this project collects names itself (`X86.constRefs`) |
| AT&T printing `as` assembles to the intended instruction: SDM `nop 2..9`, `%eip` and `addr32`, `.rel k` branches relative to `.` | `fix/att-printer-encodability` | on the fork | `6dc6cf042`, merged at `95c6f418d`; fixes encoder gaps 8, 9 and 11, program-layer gaps 4 and 6, and integer branch targets (program-layer gap 3) |
| `bt`, `bts`, `btr` | `x64-bt-family` | on the fork | `bbad0b3d0`; shares `MachineData.bitTest` with `btc` |
| `notrack` prefix on `jmp`/`call` | `x64-notrack` | on the fork | `notrack : Bool` on `Operation.jmp`/`call`; the parser rejects it on direct branches (`245316d6e`), the AST does not (the encoder and the program checker do) |
| legacy SSE/SSE2 packed bitwise `andps`/`andpd`/`andnps`/`andnpd`/`orps`/`orpd`/`xorps`/`xorpd`/`pand`/`pandn`/`por`/`pxor` | `x64-sse-bitwise` | on the fork | `40388ac62`, merged into `integration` at `bc1dada04`; 128-bit AND, `(NOT dst) AND src`, OR, XOR; bits 128 and up of the destination kept (legacy SSE); a memory source must be 16-byte aligned (`#GP` otherwise); flags unchanged. Fixes milestone-6 gaps B2 and J1 (`fabs`/`fneg`, the `xorps` zero) and the bitwise part of encoder gap 12 |
| legacy scalar SSE/SSE2: `add`/`sub`/`mul`/`div`/`sqrt`/`min`/`max` `ss`/`sd`, `ucomiss`/`ucomisd`/`comiss`/`comisd`, `cvtsi2ss`/`cvtsi2sd`, `cvttss2si`/`cvttsd2si`, `cvtss2sd`/`cvtsd2ss` | `x64-sse-scalar` | on the fork; a variant opened upstream | `c47a25407`, stacked on `x64-sse-moves`, merged into `integration` at `3770723e5`. The upstream variant is branch `x64-sse-scalar-upstream` (`3f3f9b5db`), [AeneasVerif/kraken#363](https://github.com/AeneasVerif/kraken/pull/363), which is not in the pin; semantics are lean-hardware-float's default-environment functions (round to nearest even, no FTZ/DAZ, exceptions masked; MXCSR not modelled, an assumption Kraken states on `SysV.Call`: see "Floating-point environment" below), bits above the scalar kept (legacy SSE); the comparisons set ZF/PF/CF and clear OF/SF/AF; 8/16-bit integer forms exist in the AST (no encoding); requires lean-hardware-float. Fixes encoder gap 12 and milestone-6 gap B3 |
| the AArch64 syntax and semantics in namespace `Kraken.AArch64`; `Kraken/X64/BitVec.lean` moved to `Kraken/BitVec.lean`, shared by both architectures; `kstep` steps any architecture's `step1` (through the `step_at` of its namespace) | `aarch64-namespace` | on the fork; a larger variant opened upstream | the pinned version is `f54305fc3`, `e6d4b42dc`, merged into `integration` at `00992c82d`; x86-neutral (this repository builds unchanged). The upstream variant, [AeneasVerif/kraken#367](https://github.com/AeneasVerif/kraken/pull/367) (opened by the human on 2026-12-14), is the same branch later merged with upstream `main` and extended by `5c519e4a8`, which moves the x86-64 model into namespace `Kraken.X64`; that commit is not in the pin, where the x86-64 model is still in the root namespace; needed so that one Lean process can import both architectures (`AArch64Asm/Feasibility/`, milestone 14) |
| FMA3 scalar fused multiply-adds `vfmadd`/`vfmsub`/`vfnmadd`/`vfnmsub` in the `132`/`213`/`231` orders, `ss` and `sd`, with an xmm or `m32`/`m64` third source (24 forms) | `x64-fma` | on the fork | `9f1410a54`, based on `integration` `00992c82d` and fast-forwarded into it (it needs the scalar SSE helpers and lean-hardware-float); semantics lean-hardware-float's `F32`/`F64.fma` in the default environment (one rounding; a NaN operand is returned quieted with its own sign, not negated), bits 32/64–127 of `dst` kept and bits 128 and up cleared (VEX); no alignment requirement. This repository encodes, decodes and checks them (feature `fma`) |
| AArch64 groundwork: QEMU tests of the register-offset and general-base writeback addressing modes (already in the AST, parser, printer and semantics), `brk`/`udf` (`BitVec 16` immediates), `TPIDR_EL0` and `mrs`, the BTI and PAC hints (`BTI (Option BTITargets)`: `none` is bare `bti`), `retaa`/`retab` with `MachineData.pauth : Option PAuth` and the PAC algorithm a `PACFunction` instance argument (no global instance; `PACFunction.unimplemented` panics), stack arguments in the AAPCS64 contract (in the memory frame of `Call`/`Ret`; `CallArgs`/`RetArgs` removed) | `a64-groundwork` | opened upstream | the reviewed version is `a64-groundwork-upstream` (`23cf812ef`), [#415](https://github.com/AeneasVerif/kraken/pull/415) (draft), in the pin at `491390fde`; the first version (`a6190360d` … `604047588`, merged into `integration` at `99589b13f`) is replaced. QEMU runs on `cortex-a76` (FEAT_LRCPC and FEAT_LSE, no FEAT_PAuth) instead of `cortex-a57`; AArch64-only |
| AArch64 GOT and TLS relocation operators: `ConstExpr.got_entry e l` / `got_entry_lo12 e l` (`GotEntry`: `got`, `gottprel`, `tlsdesc`), `tprel_hi12 l a` / `tprel_lo12_nc l a` with an addend, `Literal.got_entry`; an AArch64 `SymbolResolver` class (`symbol? : SymModifier → Label → Option Int64`, `SymbolResolver.empty`) that `step1`, `Executable.step` and the lemmas over them take as an instance argument; `ConstExpr.sym`, `hi12` and `BLR_tlsdesc` removed (`.tlsdesccall` is a directive that `stripDirectives` drops); `Program.usedSymbols`; the runner reads `# Resolved:` lines | `a64-relocmods` | opened upstream | the reviewed version is `a64-relocmods-upstream` (`25cbeb945`), stacked on `a64-groundwork-upstream`, [#416](https://github.com/AeneasVerif/kraken/pull/416) (draft), in the pin at `491390fde`; the first version (`efc0a13e7`, merged into `integration` at `46dc5a28c`) is replaced, and so are `a64-linked`'s AArch64 API and `a64-tls-addend`'s representation (their rows); AArch64-only |
| legacy SSE packed `addps`/`subps` compute lane-wise with lean-hardware-float's `X86Float.F32.add`/`sub` (as `addss`/`subss` do), replacing Lean's native `Float32`; `sseBinOp`, `BitVec.toFloat32` and `Float32.toBitVec` removed (Kraken's only native float use) | `x64-packed-hwfloat` | on the fork | `f122d7893`, based on `integration` `46dc5a28c` and fast-forwarded into it (tip `9d064c654`); bit-exact against hardware in the default environment (new `.S` tests: NaN propagation, signed zeros, rounding, subnormals in every lane, register and memory sources). This repository encodes, decodes and checks `addps`/`subps` but has no fixture or proof that depends on their values, so nothing here changed |
| `SysV.Call` docstring states the floating-point environment assumption (see "Floating-point environment" below), replacing the MXCSR/x87 part of the `SysV.lean` TODO | `x64-packed-hwfloat` | on the fork | `9d064c654`, on top of `f122d7893`, the `integration` tip (fast-forwarded); documentation only |
| the float library's rename: Kraken requires `hardwarefloat` from `kim-em/lean-hardware-float` at `c4fd9b38c` (was `x86float` from `kim-em/lean-x86-float` at `6e4f0bc52`) | `hwfloat-rename` | on the fork | `e250fa0bb`, based on `integration` `9d064c654` and fast-forwarded into it; `lakefile.toml` and `lake-manifest.json` only: the `X86Float.F32`/`F64` functions Kraken uses keep their names and values (asm tests 172/172 native and SDE, fuzzer 1000 sequences clean) |
| AArch64 linked executables: `Kraken.AArch64.Executable.withResolver` (a separate constant from x64's `Kraken.Executable.withResolver`) and its simp lemmas, `LinkedFragmentSpec`, `step_at_withResolver`, `Eventually.append_left_withResolver`/`append_right_withResolver`; `kprologue` and `kstep` recognise the AArch64 form | `a64-linked` | on the fork | `f88280b3f`, based on `integration` `e250fa0bb` and fast-forwarded into it; AArch64-only apart from two lines in `Kraken/Tactics.lean` (the x64 code is unchanged); `resolver_toExecutable` is replaced by `step1_withResolver_resolver`; test `gotProgram` in `Kraken/AArch64/LabelSetTests.lean`. Needed by the milestone-16 lowering proofs; see gap L1 below. Removed in the pin (`491390fde`): the reviewed design has no AArch64 `Executable.withResolver`; a linked run is `step1` under a `SymbolResolver` instance (x64's `Executable.withResolver` and the shared `Executable.resolve?` field are kept) |
| AArch64 `dmb` (twelve barrier options), `ldar`/`ldapr` (FEAT_LRCPC) and `stlr` with byte and halfword forms, at a base register (`BaseAddrExpr`); a shared `checkAlignment` and `Effects.alignment_fault`: a misaligned ordered access faults (no FEAT_LSE2) | `a64-ordered` | on the fork | `cfc68692a`, four commits on `a64-groundwork` `604047588`, merged into `m20-integration` at `cd651414a`; sequential model: barriers are `next s`, orderings plain accesses. The encoder, decoder and checker take the forms since milestone 20, step 20.5 (`ldapr` under the feature `rcpc`) |
| AArch64 fuzzer and asm tests compare memory: `StateSummary.mem`, the 800 bytes of the stack mapping, read back on hardware (QEMU) and in Kraken | `a64-fuzz-readback` | on the fork | `36236c2d9`, seven commits on `a64-groundwork`, merged into `m20-integration` at `1301366e0`; test harness only |
| the local exclusive monitor `MachineData.excl : Monitor` (`openAccess`, `exclusiveAccess r`, `unknown r`) and `MachineData.unknownMem`; `ldxr`/`ldaxr`/`ldxp`/`ldaxp`, `stxr`/`stlxr`/`stxp`/`stlxp` and `clrex`; the labelled choice `Effects.exclusive_pass` (the store-exclusive's outcome, both branches under `Effects.All`), `Effects.data_abort`, `NondetSupportingType.enumerated`, `Effects.runWith` | `a64-exclusive` | on the fork | `ae0aed6bb`, sixty-six commits on `a613b7182` (the merge of `a64-ordered` and `a64-fuzz-readback`), merged into `m20-integration` at `ced8efe74`; a plain store never clears the monitor (IMPLEMENTATION DEFINED, B2.12.1), so a store-exclusive after one may still fail, which every case allows. `MachineData` gains two fields, so this repository's `MachineData` literals and the `Agree` of its contracts name `excl` (`Clobbers.excl`) |
| FEAT_LSE: `ldadd`/`ldclr`/`ldeor`/`ldset`/`swp` (`ATOMIC`, `AtomicOp`, `AtomicOrder`), `cas`, `casp` (`RegWidth.pair`, `MemWidth.W128`), with byte and halfword forms | `a64-lse` | on the fork | `cbf1b0e50`, ten commits on `a613b7182`, merged into `m20-integration` at `23f49ea29`; orderings have no effect in the sequential model; the atomics leave the exclusive monitor unchanged (a restriction to Arm's IMPLEMENTATION DEFINED choice, as for plain stores) |
| AArch64 addends on the local-exec TLS operators, `:tprel_hi12:sym+A` and `:tprel_lo12_nc:sym-A` (`ConstExpr.add`/`sub` inside the operator); the printer quotes symbol names that are not identifiers (`3b236d7ca`) | `a64-tls-addend` | on the fork | `dee2e0c71`, ten commits on `a64-relocmods` `efc0a13e7`, merged into `m20-integration` at `da3c7fd31`; no semantics change (`TPREL(S+A)`). In the pin (`491390fde`) the addend is #416's (`tprel_hi12 l a`, an `Int64`), with #416's parser restrictions; the printer's quoting and the boundary QEMU test (`test_tls_local_exec_addend_boundary.S`) are kept |
| the float library's value-type API: Kraken requires `hardwarefloat` at `cc7213acf`, whose x86 API takes and returns `IEEEFloat.F32`/`F64` (and core `Int32`/`Int64`/`UInt64` for integers) instead of `BitVec` | `prep/hwfloat-value-types` | on the fork | `ced3a53db`, based on `integration` `35c1bf141` (not merged into it); `Kraken/X64/Semantics.lean` converts at the register boundary: lanes go in with `F32`/`F64.ofBits` and come out with `toBits`, integers with `Int32`/`Int64.ofBitVec` and `toBitVec`; the values are unchanged. x64 only; the AArch64 model is unchanged |
| `MachineData.Within`/`MemUntagged`: no AArch64 step maps an address, so memory within a set of addresses (below `2^56`, untagged) stays so through a run (`step1_within`, `Eventually.within`, `Eventually.memUntagged`); example `Examples/MemUntagged.lean` | `a64-mem-untagged` | on the fork | `9a347b8bc`, two commits on `prep/v4.38.0-rc2` `385120a3e`, merged into the pin at `5e3ca8735`, whose merge adds the `[PACFunction]` and `[SymbolResolver]` binders the reviewed `step1` takes; AArch64-only |

Commits made directly on `integration` (interactions between topic branches, carried by the
second of the two branches when that one is offered upstream):

| Change | Commit | Carried by | Status |
|---|---|---|---|
| `cmpxchg16b` uses `MachineData.linear` (segment base) for its alignment check, load and store | `5b766f986` | whichever of `x64-xadd-cmpxchg` / `x64-fs-segment` is offered second (its `lock` tests also need `x64-lock-prefix`) | on the fork |
| the scalar SSE source/destination helpers take the `SymbolResolver`; parser tests spell `AddrExpr` with its segment field | `3c7208bc7` | `x64-sse-scalar` (offered after `x64-resolver-step` and `x64-fs-segment`) | on the fork |
| (on `m20-integration`) the all-ones register state's hash under `v4.38.0-rc1`'s derived `Hashable`, which starts a structure's hash from its first field's: the `#guard` in `Kraken/AArch64/SemanticsTests.lean` | `4ac046759` | `a64-exclusive` (it adds the test; on `v4.37` the old value held) | on the fork |
| (on `m20-integration`) the asm tests admit another section's data (`.pushsection` … `.popsection` with no instruction), which `a64-tls-addend`'s local-exec tests need under `a64-exclusive`'s directive refusal | `ac6419f05` | whichever of `a64-exclusive` / `a64-tls-addend` is offered second | on the fork |

All branches are based on `bump/v4.37.0-rc2`, except `x64-fma` and `a64-groundwork` (based on
`integration` `00992c82d`), `x64-packed-hwfloat` (based on `integration` `46dc5a28c`),
`hwfloat-rename` (based on `integration` `9d064c654`) and `a64-linked` (based on `integration`
`e250fa0bb`), and run Kraken's CI on the fork. The AArch64 branches of milestone 14
(`aarch64-namespace`, `a64-groundwork`, `a64-relocmods`) are complete, merged into `integration`
and pass Kraken's CI on the fork. They were offered to the maintainer on 2026-12-14 (the
coordinating session's decisions ledger); `a64-groundwork` and `a64-relocmods` were reworked in
review and opened upstream as #415 and #416, whose versions the pin carries.
`a64-linked` (milestone 16) needs `x64-resolver-step` and `a64-relocmods`, so it would be offered
after both.

Open upstream PRs, each from a variant branch of the fork that is not in the pin (the toolchain
bumps [#359](https://github.com/AeneasVerif/kraken/pull/359) and
[#369](https://github.com/AeneasVerif/kraken/pull/369) have merged):

| Upstream PR | Branch | Change | Pinned version |
|---|---|---|---|
| [#360](https://github.com/AeneasVerif/kraken/pull/360) | `x64-kstep-shift-count` (`a24d87702`) | `kstep` decides conditions on let-bound literals such as immediate shift counts | not in the pin |
| [#361](https://github.com/AeneasVerif/kraken/pull/361) | `x64-parser-tabs` (`995eb8ec7`) | the parser reads tabs in assembly sources as spaces | not in the pin |
| [#362](https://github.com/AeneasVerif/kraken/pull/362) | `parser-strict-directives` (`b3b94d32e`) | `stripDirectivesStrict`, which rejects unknown directives | not in the pin |
| [#363](https://github.com/AeneasVerif/kraken/pull/363) | `x64-sse-scalar-upstream` (`3f3f9b5db`) | legacy SSE/SSE2 scalar floating point | `x64-sse-scalar` (row above) |
| [#367](https://github.com/AeneasVerif/kraken/pull/367) | `aarch64-namespace` (`5c519e4a8`) | the x86-64 and AArch64 models in namespaces `Kraken.X64` and `Kraken.AArch64` | `aarch64-namespace` up to `e6d4b42dc` (row above), without the `Kraken.X64` move |
| [#415](https://github.com/AeneasVerif/kraken/pull/415) (draft) | `a64-groundwork-upstream` (`23cf812ef`) | AArch64 groundwork: `brk`/`udf`, `mrs`, BTI and PAC hints, `retaa`/`retab` with `PACFunction`, AAPCS64 stack arguments | `491390fde` (`a64-groundwork` row) |
| [#416](https://github.com/AeneasVerif/kraken/pull/416) (draft) | `a64-relocmods-upstream` (`25cbeb945`) | AArch64 GOT and TLS relocation operators and the AArch64 `SymbolResolver` | `491390fde` (`a64-relocmods` row) |

No other branch has been offered upstream.

## Floating-point environment

Kraken has no MXCSR and no x87 control word. Its scalar and packed SSE semantics
(lean-hardware-float's default-environment functions) round to nearest even with all exceptions
masked and no DAZ or FTZ, so they are exact only when the MXCSR control bits are those of
`0x1F80`, the value the System V ABI sets up at process start. `SysV.Call` and `SysV.Ret`
assume that foreign code preserves the MXCSR control bits and the x87 control word, which the
psABI makes callee-saved (§3.2.1). Kraken states this in the docstring of `Kraken.X64.SysV.Call`
(`Kraken/X64/SysV.lean`, since `9d064c654`); if Kraken models MXCSR, its control bits become a
field of `MachineData` that `Ret` preserves. Every theorem about an environment-sensitive SSE
operation (arithmetic, conversions, comparisons) inherits the assumption; the bitwise operations
(`fabs`, `fneg`) and constant-pool loads don't depend on MXCSR (`docs/ASM-x86_64.md`, "Floating point").

## Kraken gaps found by the feasibility proofs

Candidates for further fork changes (see `X86Asm/Feasibility/`):

1. `kstep` does not step AVX instructions (`AvxOperation.interp` is not `@[kstep]`; nor are
   the scalar SSE helpers `MachineData.sseScalar` and `AvxRegOrMem.interpScalar`, which
   `Feasibility/Float.lean` marks locally).
2. `kstep` leaves `AddressSize.address_size` terms unsimplified in memory addresses.
3. No sequencing lemma for program fragments (here: `VerifiedAsm/Layout.lean` for the addresses, `Machine.run_left`/`run_right` in `VerifiedAsm/Verified.lean` for runs) and no
   `FragmentSpec` composition lemma.
4. The `Eventually.append_*` lemmas need label-closed fragments; a version needing only the
   labels actually executed would allow bodies that call or reference outside symbols.
5. No memory-image predicate connecting `.word`/data directives to `dmem`.
6. Specs can only be stepped at literal instruction indices, so a fragment can't be proved once
   and reused at any position.
7. Kraken's `assert!`-in-`run_meta` tests only log a PANIC and never fail the build.

## Kraken gaps found by the AArch64 feasibility proofs (milestone 14)

Candidates for further fork changes (see `AArch64Asm/Feasibility/`), found at `00992c82d` and
unchanged at `46dc5a28c`, `9d064c654`, `e250fa0bb`, `f88280b3f`, `f458ac488` `775e797c4` and `35c1bf141`, and at the current pin `ced3a53db` (the feasibility proofs build unchanged there).
Every instruction, addressing mode and relocation modifier the three theorems use (`stp`/`ldp`
pre- and post-indexed, `mov` to and from `sp`, `adrp`, `:lo12:`, `adr`, `ldrsw` with a shifted
register offset, `br`, `ret`) is there.

A1. **`kstep` with a symbolic register.** On an instruction whose register is a variable,
    `kstep` unfolds `Reg64s.getXReg`/`setXReg` into 31-way `match`es (as on x86, gap B1), and
    there are no `getXReg_setXReg` lemmas (`AArch64Asm.StepLemmas` has them, for the
    postconditions). `ConstPool.lean` and, in `AArch64Asm.Link.Lowering`, `gotAddr_runs` and
    `gotLoad_runs` split on the register and step each of the 31 cases. The direct sequences
    there (`pageAddr_at`, `pageLoad_at`, `pageAddrLoad_at`) instead step by hand with a symbolic
    register (`step_at`, with `setRegOrZr_reg`, `setRegOrSp_reg`, `getRegOrSp_reg`,
    `setXReg_setXReg`), the pattern for a sequence at an unknown index of a program.
    `AArch64Asm.Step` (milestone 19) states that pattern once per instruction form the blocks
    use, with symbolic registers and offsets: an equation for the directive's semantics
    (`AArch64Asm.Interp.*`) and a step at an index of a program (`AArch64Asm.Step.*`).
A2. **`sp`-based accesses are not stepped by `kstep`.** `AddrExpr.checkSPAlignment`'s test is
    left as an `if`, so the `load_sep`/`store_sep` spec lemmas are not applied; `Frame.lean`
    steps each `stp`/`ldp`/`str`/`ldr` through `sp` with `kstep 1`, discharges the test and
    rewrites with `load_sep`/`store_sep` (as Kraken's `CallConv/AAPCS64Inc.lean` does).
    `AArch64Asm.Step`'s load and store lemmas take the test as a premise on the state
    (`b = .SP → SpAligned s`, `Interp.checkSPAlignment_ok`).
A3. **No data directives in the AArch64 parser** (`.word`, `.xword`, `.quad`): the pool and the
    table are antiquoted `Directive.word`s. (`ldr xN, =imm` exists, but as a value, not a pool.)
A4. **No sequencing lemmas** (gap 3, for AArch64): this repository's are shared by both
    architectures, the address lemmas in `VerifiedAsm/Layout.lean` and the lifted runs in
    `VerifiedAsm/Verified.lean` (`Machine.run_left`/`run_right`, over each machine's
    `Eventually.append_left`/`_right`); the address lemmas belong in `Kraken.Layout`.
A5. **No alignment in the layout model.** There is no `.balign`/`.p2align` directive, and
    `WellFormedLayout` neither fixes AArch64's 4-byte instruction size nor requires instructions
    at multiples of 4. `ConstPool.lean` pads with a `nop` and shows its 8-byte-aligned instance
    under an explicit 4-byte layout (`a64Layout`); `JumpTable.lean` assumes `InstrAligned`.
    The milestone-16 lowering theorems meet the same gap: their call theorems take the layout
    as a premise, `A64Layout` in `AArch64Asm.Link.Lowering` (every instruction 4 bytes,
    `A64Sized`, and at a multiple of 4), which gives a `bl`'s return address `P + 4` and a GOT
    call's `P + 16`.

## Kraken gaps found by the AArch64 program layer (milestone 15)

Forms of Kraken's AArch64 AST that its printer (`Kraken.AArch64.Print`, at `e250fa0bb` and unchanged at `f88280b3f`, `775e797c4` and `35c1bf141`, and at the current pin `ced3a53db`)
writes as text GNU `as` rejects or reads differently. None needs a fork change for milestone
15: the checker refuses each form, `AArch64.instrIssues` all but P2 (`docs/ASM-aarch64.md`,
"Forms the printer cannot render faithfully"), and the encoder P2 (`AArch64Asm.Encode.single`,
through `checkInstr`), since the form has no encoding. Each is a candidate topic branch, not
started.

P1. **Operators inside expressions.** A relocation operator under `+` or `-` prints inside
    parentheses (`(:got:l + 4)`), which `as` rejects. Only a whole-operand operator (`:got:`,
    `:got_lo12:`, …) is valid source. Before the pin `5e3ca8735`, `ConstExpr.sym m l` alone
    printed as `l@got` (and so on) and `hi12 e` other than `:tprel_hi12:` as `:hi12:`; the
    reviewed operators have neither form.
P2. **A W index register with `uxtx`/`sxtx`** prints as `[x1, w2, uxtx #3]`, which `as` rejects
    ("invalid shift for the register offset addressing mode"). The form is unencodable, so this
    only affects diagnostics.
P3. **A label as an immediate.** `immConst (.label l)` prints as `#l`, which `as` reads as the
    symbol's value as an immediate (or rejects, for an undefined symbol).
P4. **Literal loads take only a label.** `LitAddrExpr` has a label and no offset, so the
    decoder's normal form cannot express a resolved literal load. Literal loads are outside
    milestone 15 (decision D6), so this matters only if they are supported later.
P5. **`ADRP (.int64 k)`** means `(pc + k) & ~0xfff`, which is the hardware's
    `(pc & ~0xfff) + k` only when `k` is a multiple of 4096. The encoder accepts only such `k`;
    the docstring could say so.
P6. **The current instruction's address.** `before_current_instruction` and
    `after_current_instruction` both print as `.`.

## Kraken gaps found by the AArch64 linked executables (milestone 16)

Found by `a64-linked` (`f88280b3f`).

L1. **`kstep` leaves AArch64 `symbol!` unresolved.** On x64, `kstep` rewrites `symbol! m l` with
    a hypothesis `symbol? m l = some a`, but only in the goal. AArch64's `adrp`, `adr` and `add`
    compute their operand in a `let`, which `kstep` introduces into the local context, so the
    rewrite never applies. Proofs finish with `simp (config := { zetaDelta := true }) [h, …]`,
    as the feasibility proofs already do (`Kraken/AArch64/LabelSetTests.lean`'s `gotProgram`).
L2. **`kstep` cannot branch to a label whose name is a variable.** Stepping `cbz x16, skip` for a
    label `skip` that is a variable, `kstep` rewrites `label! skip` with
    `label?_eq_some_addrOf`, proving the label's index (`findIdx?`) by `Eq.refl`. The elaborator
    accepts it, but the kernel cannot evaluate `skip == skip` on a `String` variable, so the
    proof fails at the end ("(kernel) application type mismatch"). Found by the lowering
    theorems (`AArch64Asm.Link.Lowering`, the nullable call's `skip`), which prove the index
    with `simp` and step the `cbz` by hand (`step_at`).

The lowering theorems (milestone 16, step 16.7) also rest on what Kraken's AArch64 model leaves
out, at the pin `775e797c4`. None needs a fork change for milestone 16. Each is a documented
limit of the theorems (`docs/ASM-aarch64.md`, "The lowering theorems"). Milestone 21 narrows L4
in this repository ("Kraken gaps met by milestone 21", below).

L3. **No access permissions.** `Effects.All` follows the continuation of
    `require_read_access`, `require_write_access` and `require_exec_access` unconditionally
    (`Kraken/OmniSemantics.lean`), so a run in Kraken never faults on a page's permissions.
    Applying the lowering theorems to an image needs permission for every access the real path
    performs, as separate premises: execute permission for the sequences and any stub a call
    goes through, read permission for the GOT slots and the data loaded, and write permission
    for anything a stub writes, even temporarily (`Veneer` keeps memory only at the arrival, so
    a stub may write a slot and restore it, which faults on a read-only page).
L4. **BTI is not enforced.** `bti` executes as a no-op, and no indirect branch checks for a
    landing pad (Kraken has no `PSTATE.BTYPE` and no guarded pages). So a `Veneer` or a
    `blr x16` whose real target has no compatible landing instruction can hold in the model and
    fault on a BTI-guarded page.
L5. **No `autia1716`.** The instruction type has no `pacia1716`/`autia1716`, with which a
    PAC-enabled PLT entry (`-z pac-plt`) authenticates its `.got.plt` slot. `Veneer` is a run of
    the Kraken executable, so a call through such an entry cannot be modelled.
L6. **No alignment check on data accesses** other than the 16-byte check through `sp`
    (`checkSPAlignment`). An unaligned `ldr` through any other base does not fail because of its
    alignment (it still needs its bytes in modelled memory: `MachineData.load` gives
    `nonmem_load` otherwise, which `Effects.All` rejects), so the lowering theorems say nothing
    about alignment faults: for an unaligned binding the linked load also
    needs the run-time environment to permit unaligned accesses (`SCTLR_EL1.A` clear, normal
    memory).

## Kraken gaps for the AArch64 frame and call proofs (milestone 17)

Milestone 17 needed no fork change: every instruction form a frame, a call or `va_start` uses
is in Kraken's AArch64 AST, with no printer gap, and its contracts are stated over Kraken's
model as it is at the pin `ced3a53db` (`AArch64Asm.Frame.Spec`; `docs/ASM-aarch64.md`, "The
contracts"). Milestone 19 proves them; these are what that work started from, and "Kraken gaps
met by the milestone 19 proofs" says how each was met.

**What Kraken provides.** `Kraken/AArch64/AAPCS64.lean` (which cites AAPCS64 release 2026Q3) has
`SavedRegs` (`x19`–`x29`), `Call d R ra t` (the entry `sp` 16-aligned, `x30 = ra`, and exact
ownership of `d` reserved bytes below `sp`, `Reserve d sp ⋆ R`), `Ret` (`sp` restored,
`SavedRegs`, and the same memory shape) and `ArgU64`/`RetU64` for `x0`. Stack arguments at
the entry `sp` are stated inline, as `Call d (Eq (args.At sp) ⋆ R) ra t` on entry and
`Ret d (Owned args.length sp ⋆ R) ra t s` on return. A linked run is Kraken's `step1` under a
`SymbolResolver` instance (`Kraken/AArch64/Semantics.lean`), and `step_at` and
`Eventually.append_left`/`append_right` (`Kraken/AArch64/OmniSemantics.lean`) take that
instance, so they serve linked and unlinked runs alike.

**What this repository adds, so no fork change is needed for it:**
- `AAPCS64.Ret` says nothing about `pc`: the frame contracts state `pc = ra` explicitly.
- `AAPCS64.Call` requires an aligned `sp` only at entry. AAPCS64 ("The stack") requires it at
  a public interface and wherever memory is accessed through `sp`; the contracts require more,
  an aligned `sp` in every state, a restriction of the contracts rather than an ABI rule, so
  they run over `alignedStep` (`alignedMachine`), Kraken's `step1` restricted to aligned
  states.
- Resolver independence, that a program which refers to no symbol steps the same under every
  `SymbolResolver`, is not in Kraken. `AArch64Asm.Linked` proves it (`step1_of_free`).
- Lifting a run into a concatenation is a law of the core's `Machine`, proved for both
  architectures from Kraken's `Eventually.append_left`/`append_right`; Kraken's own
  `FragmentSpec` is generic over the step relation.
- Guarded runs (calls checked at every executed call) are the core's `VerifiedAsm.Guarded`,
  with an AArch64 instance (`AArch64Asm.Guarded`: `bl` and `blr`, the TLS descriptor call's
  plain `blr` included).

**Missing, for milestone 19:**

F1. **Argument and result helpers beyond `x0`.** Kraken has `ArgU64` and `RetU64` for `x0` only.
    The call proofs need `x1`–`x7` arguments, `x0`–`x1` pair results and the indirect result's
    `x8` buffer; the stated contracts leave them to the caller's predicates (`CallRule`'s `Pre`
    and the callee's result facts `Mres`).
F2. **A frame-record predicate.** Kraken has none; `AArch64Asm.Frame.Spec` defines the record
    cell (`Geometry.RecordCell`, with `RaCell`) and the cells an unwinder reads
    (`UnwindCells`) over Kraken's `Mem` predicates.
F3. **A return-side call rule.** Kraken has no counterpart of x86-64's `call_rule` (`Returned`,
    in `X86Asm/Frame/Body.lean`) for AArch64. Here `CallRule` and `CalleeContract` state the
    return side, and `CallCorrectAligned` the call sequence's lowering for aligned runs (the
    aligned `call_correct`: the call reaches the callee's entry, or skips a null call). Their
    proofs need stepping the call sequences (`blRel_runs`, `gotCall_runs` in
    `AArch64Asm/Link/Lowering.lean`) under `alignedStep`, and the veneer premise in its aligned
    form (`AlignedVeneer`).
F4. **No native CFI semantics.** Kraken's AArch64 directives have no CFI, so the unwind rows
    are not part of a Kraken run. Relating them to Kraken's states is an external property:
    the block-invariants test checks it with the separate row interpreter
    (`tests/CfiRows.lean`), and the CFI rows of `tests/A64FrameTests.lean` and `check_cfi.py`
    test it too. CFI correctness stays a tested property, with no proof planned.
F5. **No FP/SIMD callee-saved registers.** `SavedRegs` has no `d8`–`d15` (a TODO in
    `AAPCS64.lean`), which milestone 18's frames need.

The two `kstep` gaps of milestone 14 (A1, symbolic registers; A2, `checkSPAlignment` left as an
`if` on `sp`-based accesses) are **tactic gaps only**: they make the proofs step those
instructions by hand, as `AArch64Asm/Feasibility/Frame.lean` does, but Kraken's semantics
executes concrete `sp`-based accesses, so the block-invariants test
(`tests/A64BlockInvariantsTests.lean`), which runs the frame code and `va_start` in Kraken's
executable semantics, is unaffected. The pinned x86-64 model is in Kraken's root
namespace (its `FragmentSpec` and `step1` included), and `X86Asm.machine` is built over those
names.

## Kraken gaps met by the milestone 19 proofs

Milestone 19 needed no fork change either. Every integer instruction its blocks and proofs use is
in Kraken's AArch64 model at the pin `ced3a53db`: `brk` (its effect `.breakpoint`), `clz` (defined
at zero), `rbit`, `rev`, `rev16`, `csel`, `ldrsw` with a shifted register offset, `ldp`/`stp`
with writeback, `cbnz`, `br`, and the frame code's `movz`/`movk`, `sub … uxtx`, `and` into `sp`
and `str w`. No proof found a new gap. The known ones were worked around as before:

- **A1 and A2, symbolic registers and `sp`-based accesses.** `AArch64Asm.Step` states the shared
  forms once at symbolic registers and offsets, with Kraken's `sp` check as a premise
  (`b = .SP → SpAligned s`), and the block and frame proofs step through it rather than
  `kstep`. A few forms are stepped where they are used instead: the jump dispatch's
  `adrp`/`add` pair through `Link.pageAddr_at`, the function's `ret` by `interp_ret` in
  `AArch64Asm.Frame.Proof.Function`, and the aligned `bl` in `AArch64Asm.Link.Aligned`. `Block.copy`'s contract asks for an aligned `sp` only where a load or store has `sp`
  as its base (`CopyArgs.spPre`), the only place Kraken checks it.
- **L2, a branch to a label held in a variable: the loop proof.** The copy and set loops'
  backward `cbnz` (step 19.5), the first backward branch proved on AArch64, branches to the
  request's `loopLabel`, a variable. It is stepped by `Step.cbnz`, with the target's address
  from `loop_target` (`AArch64Asm.Block.Spec`): Kraken's `label?_eq_some_addrOf` and
  `Labels.label!_of_label?`, with the label's index proved by `simp`, so the kernel never
  evaluates `String` equality on a variable. The induction on the remaining count
  needed nothing more from Kraken.
- **`and` into `sp`.** The realigned prologue's `and sp, x16, #-2^k` steps by Kraken's `AND_i`
  semantics as a plain write of `sp` (`Interp.and_imm`, by `rfl`; no alignment check applies to
  it). The arithmetic, that the mask rounds down to a multiple of `2^k`, is this repository's
  (`and_neg_pow`, in `AArch64Asm.Frame.Proof.Step`).
- **A5, no 4-byte layout.** The call rule's units and the function example take `A64Layout` as a
  premise, and `Jump.table_jumps_placed` derives a case's alignment from it (`case_aligned`).
- **L3 and L6, no access permissions and no data-alignment faults.** The block contracts leave
  the operands' permissions and, with `misaligned := false`, their alignment to the caller
  (`AArch64Asm.Block.Spec`). `start_correct` does not use its `va % 8 = 0` premise.
- **L4, BTI not enforced.** The jump table's `bti j` landing pads are checked syntactically
  (`Program.checkLandingPads`) and run as no-ops.
- **B6 on AArch64, faults are not specifiable.** `brk`'s `.breakpoint` has no next state, so
  `Builtin.trap` is a plain `Fragment` with no satisfiable fall-through contract
  (`Builtin.trap_no_fallthrough`), and `Builtin.trapTerminal G` packages the same code as a
  `Terminal` (`AtBrk`), the value to pass to `Verified.seqTerminal`: its contract says only that
  the run stops at the `brk`, not what the signal does.

Of the milestone-17 list above, F3 is done here, in this repository (`AArch64Asm.Link.Aligned`,
`callRule_correct`), and F2 and F4 stand as stated. F1 remains: arguments beyond `x0` are still
the caller's predicates (`CallRule`'s `Pre` and the callee's `Mres`). F5 waits for milestone 18.
The one gap the proofs found in composing the contracts, that `CallRule`'s summary did not keep
a callee out of the caller's body, was in this repository's statements, not in Kraken; decision
29 closed it there ([`ASM-aarch64.md`](ASM-aarch64.md), "Composing calls into
`FunctionContract`").

## Kraken gaps met by milestone 21

Milestone 21 (the dynamic stack, stack probes, BTI, PAC return signing and the stack protector)
needed no new Kraken semantics. The pin moved once during the milestone, after step 21.1
(`5bca8ea7`, from `385120a3e` to `5e3ca8735`, the reviewed AArch64 API, above), and that move
added nothing the hardening uses: every instruction the frame code, the dynamic-area blocks and
the protector emit (`paciasp`, `autiasp`, `retaa`, `bti c`/`j`/`jc`, `brk`, `ldr xzr, [sp]`,
`subs`/`b.lo`, `stur`/`ldur`, `cbnz`) is in Kraken's AArch64 model. What the model leaves out is
met in this repository, as follows.

- **L4, BTI not enforced: narrowed, not closed.** The branch-type rule is an in-repo relation
  (decision 45, Q1 a): `AArch64Asm.Bti` gives each indirect branch's `BTYPE` in the worst case,
  a guarded source page (`Bti.btypeOf`: `some 01` for `br x16`/`br x17`, `some 10` for `blr`,
  `some 11` for any other `br`, which on hardware sets `01` from an unguarded page, `some 00`
  for returns, and `none` for an instruction that is no indirect branch) and the landing rule
  `Bti.compat` (`bti c` and `paciasp` for `01`/`10`, `bti j` for `01`/`11`, `bti jc` for all
  three; `paciasp` with Linux's `SCTLR_EL1.BT0 = 1`). The whole-object check `Bti.btiIssues`,
  behind the property note's BTI bit, is proved sound against its declarative specification
  `Bti.BtiSpec` (`btiIssues_sound`), and to pass for programs whose code sections are BTI-padded
  `Frame.functionWith` functions with `PartsOk` bodies, whose escaping labels are those
  functions' entries with addend 0, and whose declared cases are defined in code with no
  reserved prefix (`Frame.btiIssues_functionWith`; `check` gives the last two,
  `btiIssues_checked`); every padded function starts with a compatible pad
  (`Frame.functionWith_entry_compat`), and a bounds-checked dispatch, in linked code with its
  table image and symbols resolved and an index in bounds, reaches the instruction after the
  selected case's label, which is compatible when it is already `bti j`
  (`Jump.dispatch_lands_compatible`: the pad is a premise, not derived from `--bti`). What stays
  open is L4 itself: `BtiSpec` is not proved over Kraken runs, since a run checks no pad. Its
  reading on hardware rests on the assumptions BT1–BT4 (`docs/ASM-aarch64.md`, "BTI": indirect
  transfers target escaping entries, `ld`'s stubs, return-address integrity, no interior entry
  to a checked dispatch): `check` refuses this program's own direct branches and `adr`s into a
  dispatch past its first instruction (`CheckedProgram.tables_ok`), and BT1, BT3 and BT4 cover
  indirect transfers, returns and the direct branches of other link inputs. Enforcement is
  tested, on the local QEMU gate only (the hosted runner hides BTI): the hardening harness's BTI
  claims and the BTI link oracle, each with a padless negative control that must fault. Kraken's
  PAuth model has no `BTYPE` check at `autiasp` and `retaa` either, and `pacEpilogue_integrity`
  has no `BTYPE` state or premise on how its start is reached. On hardware, ordinary sequential
  entry through the epilogue reaches them with `BTYPE = 00`; compatible entry stays a hardware
  premise.
- **PACM.** Kraken has no `PSTATE.PACM`: its PAuth semantics are those with PACM clear, so
  FEAT_PAuth_LR's second modifier never applies. The signed contracts hold under platform
  assumption A8, that PACM is clear at every signing and authentication, which is not a Lean
  hypothesis (a hypothesis over `MachineData` cannot name a state the model lacks). Only the
  `PACM` hint (`hint #39`) sets it from the instruction stream, for the next instruction. The
  pinned Kraken has no `hint` instruction, and the decoder decodes `0xd50324ff` as nothing,
  so the hint can only be data, which the PAC check (under `--pac-ret`) reports in code,
  withholding the PAC bit. The rest of A8 is the platform's: no PACM set from SPSR bit 35 on an
  exception return, which Linux does not do.
- **Keys.** Kraken's `MachineData.pauth : Option PAuth` is FEAT_PAuth's state: `none` is a
  processor without it (the hints are `nop`s, `retaa` is UNDEFINED), and `some pa` carries the
  keys `keyA`/`keyB`, their enables `enableA`/`enableB` (`SCTLR_EL1.EnIA`/`EnIB`; a disabled key
  signs and authenticates nothing), the level and the two address ranges. No Kraken instruction
  writes it, so in a run only a callee can change it. The frame code signs with key A only. The
  unprotected contracts ask that every callee return the PAuth state it was called with
  (`KeysKept`, in `ReturnsFrom`); the protected compositions (`function_correct_sp`,
  `function_correct_dyn_sp`) ask `KeysKept` only at body entry and at an intact exit, not at
  each callee return or at a canary failure (the per-return clause waits for the trace-level
  protected contract). Both are justified for real callees by assumption A3: no
  `PR_PAC_RESET_KEYS` or `PR_PAC_SET_ENABLED_KEYS` while a signed return address is live, and
  the same address regime. Kraken assumes the PAuth instructions are not trapped to EL2 or EL3
  (`HCR_EL2.API`, `SCR_EL3.API`). The PAC algorithm is the instance argument `PACFunction`, so
  every signed contract holds for every algorithm; `computePAC` stays opaque, and what a real
  PAC does is the hardening harness's (bit-54 flips).
- **FPAC.** Kraken's `PAuthLevel` distinguishes `.PAuth` (a failed authentication writes an
  error code), `.PAuth2` (the PAC is XORed out), `.FPAC` (a failed `aut*`, so `autiasp`,
  raises `pac_fail`) and `.FPACCombine` (a failed `autiasp` and a failed `retaa`/`retab` both
  do; under `.FPAC` alone a failed `retaa` does not fault at once). The contracts cover every
  level, relying on neither fault. `pacEpilogue_integrity` reaches the authenticating
  instruction; after a failed authentication (`Pac.AuthFails`, under `Pac.ValidRanges`)
  `pacEpilogue_failed` gives an immediate fault or a target that is not canonical
  (`Pac.failedAuth_not_canonical`, `Pac.failedTarget_not_canonical`, with `bottomPACBit` at most
  52, which Kraken does not check). Kraken does not check canonicality at fetch, so a
  non-canonical target is not by itself a stop: `pacEpilogue_failed_outside` adds
  `Pac.CodeCanonical` (the unit's code at canonical addresses) to show the target is no
  directive's address, where a run stutters (`.done`), so a failed return does not continue in
  the unit, but is not a rejection either. On hardware without FPAC or FPACCOMBINE the fault
  comes at the return branch instead (assumption A6), so the theorems give no fault location
  there.
- **Also not modelled:** the Guarded Control Stack (the emitted objects never mark GCS),
  page faults (so the guard gap a probe touches is the dynamic-stack harness's, not a proof's:
  the probe coverage theorems bound the touched addresses' spacing), and the glibc guard and
  handler of the stack protector (assumption A7: the contract stops at `bl __stack_chk_fail`).

## Kraken gaps found by the encoder (milestone 3)

Status at `3c7208bc7` (unchanged at `9d064c654`, `e250fa0bb`, `f88280b3f`, `775e797c4` and `35c1bf141`, and at the current pin `ced3a53db`):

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
12. ~~Missing: scalar SSE arithmetic/compares/conversions, `notrack`, `bt`/`bts`/`btr`, the
    `andps`-family bitwise ops.~~ All added (the bitwise ops by `x64-sse-bitwise` at
    `bc1dada04`, the scalar operations by `x64-sse-scalar` at `3c7208bc7`).

## Kraken gaps found by the program layer

Numbered separately from the lists above ("program-layer gap N"). Candidates for further fork changes (see `X86Asm/Program/X86.lean`). Until each is fixed,
`X86.instrIssues` and the checker reject the forms the AT&T printer would print unfaithfully;
each restriction is lifted when its gap is fixed on the pinned fork commit. Status at the
pinned `b20d11486`: gaps 4, 6 and 7 fixed (restrictions lifted, checked with `as`/`objdump`),
gap 3 fixed for integer targets only, gaps 1, 2, 5 and 8 open.

1. **Quoting.** The AT&T printer writes labels raw in instruction operands (`ATT.const`, `jcc`,
   `jrcxz`), so names that GNU `as` needs quoted (spaces, a leading `$`, non-ASCII, leading
   digit, …) print as invalid source. Workaround (issue #56): `X86.printInstr` rewrites every
   label of an instruction to its quoted spelling (`Names.quote`, the identity on plain names)
   before Kraken prints it, so instructions may refer to any valid name `as` reads quoted in an
   operand: every one not ending in `\` (`backslashNameInInstr`), and under a modifier without
   `,` or `;` (`quotedNameUnderModifier`). Data words are printed here and quote names. Fix:
   quote names in `ATT.const` and the branch-target printers (`"$foo"` is accepted by `as` in
   every operand position, with modifiers too); the rewrite then becomes the identity. An
   architecture without such a rewrite keeps `Arch.quotesInstrNames` at its default `false`
   (plain names only, `quotedNameInInstr`), as the AArch64 instance does.
2. **Grouping.** `ATT.const` ignores precedence: `.sub a (.add b c)` prints as `a-b+c`, and
   `9-(4-1)` as `9-4-1`. It also prints `after_current_instruction` as `.` outside the
   RIP-relative and branch-target special cases. Workaround: instruction operands are limited to
   integers, `l`, `l@m`, `a ± i` and `l₁ - l₂` (`operandShape`); data words use
   `X86.const`, which parenthesises.
3. **Unanchored branch targets** (partly fixed). `jmp (.rel e)` printed as `jmp e`, which `as`
   reads as the absolute target `e`, while Kraken's semantics adds `e` to the end of the
   instruction. Fixed for integers on `fix/att-printer-encodability` (`jmp .+(2+k)`,
   `{disp32} jmp .+(5+k)`, `call .+(5+k)`); a symbolic `.rel e` still prints as `.+5+e`, which
   `as` rejects. A `(%rip)` displacement naming a label without `- after_current_instruction`,
   or anchored but not of the form atom ± integer (e.g. a label difference, which `as` reads as
   a plain displacement), is still unfaithful. Workaround: `unanchoredBranch` (except integer
   targets in the rel32 range), `unanchoredRipDisp`.
4. **`nop N`** (fixed). Printed as `nop N`, which `as` reads as a memory operand. Since
   `fix/att-printer-encodability`, `nop 2..9` print as the SDM's recommended single
   instructions (`data16 nop`, `{disp8} nopl 0(%rax)`, …); the hand-encoded `.byte` printing
   here is gone. Other lengths have no single instruction and are rejected (`nopLength`).
5. **Modifier placement.** Kraken accepts PC-relative modifiers only in PC-relative positions
   by convention, but nothing in the AST enforces it. Workaround: `misplacedModifier`.
6. **Address size** (fixed). A 32-bit address size printed as `%rip` for `%eip` and without
   `addr32` on absolute addresses, so `as` used 64-bit addressing. Fixed on
   `fix/att-printer-encodability`; the restriction is lifted. `addressSize` now only rejects
   16-bit addressing (none in 64-bit mode) and modifiers on 32-bit absolute addresses (which
   `as` rejects).
7. **16-bit `leave`** (fixed). Printed as `leave` (64-bit). Fixed on `x64-leave` (`leavew`);
   `leaveWidth` now only rejects the 8- and 32-bit forms, which print as rejected spellings.
8. **`nopalign`.** `Operation.nopalign a p` prints as `.align a, p`, whose fill (here `p`, or
   `as`'s choice) need not be a no-op, and whose alignment bypasses the checker's alignment
   rules. Workaround: `nopAlign` rejects it; programs use `Item.align`.

## Kraken gaps found by the link model (milestone 4)

At the pinned `b20d11486`:

1. **`kstep` and symbolic label names.** For a label whose name is a variable, `kstep` finds
   the label in a literal program and proves its address with `Eq.refl` of the
   `findIdx?` lookup, which the kernel rejects: deciding `sym == sym` for a free `String` does
   not reduce. The lowering theorems therefore put the definitions in an arbitrary rest of the
   program (`code ++ rest`), where `kstep` does not look, and take the labels' addresses as
   hypotheses.
2. **`kstep` and symbolic registers.** `kstep` does not compute with a register given as a
   variable (`get64 r`). The lowering theorems therefore do `cases r` first and run the same
   script for each of the 16 registers (`cases` must come before introducing the state:
   after it, `ecancel` times out).
3. **Prefix bytes.** Execution stops at a `.byteArray` directive, so the psABI's
   general-dynamic TLS sequence (`.byte 0x66; leaq …; .byte 0x66, 0x66, 0x48; call …`) cannot
   be run; Kraken has no `data16`/`rex64` prefixes on `Instr`.
4. **`ecancel` and separated loads.** `ecancel` times out matching a load against a
   non-leading conjunct when the addresses are distinct `Int64` variables; the proofs reorder
   with `sep_comm` first.

## Kraken gaps found by the frames proofs (milestone 5)

Numbered after the feasibility and encoder gaps (1–12).

The `FragmentSpec` composition lemma from gap 3 is now `FragmentSpec.seq`/`seq_exit`, proved
over any `Machine` in `VerifiedAsm/Verified.lean`, and used at `X86Asm.machine` by the x86-64
proofs.

13. `kstep` does not step an instruction whose register is a variable (e.g. `pushq %❰r.reg❱`
    for `r : CalleeSaved`) unless the function computing the register is marked `@[kstep]`
    locally (`attribute [local kstep] CalleeSaved.reg`).
14. `ecancel` does not reliably use hypotheses whose separating conjuncts mention `let`-bound
    names, or whose literals differ only up to evaluation (`8 * 2` vs `16`). The workaround is
    to unfold the names, or `refine cast (congrFun ?_ _) h; ecancel`, or explicit `sep_assoc`
    rewriting.
15. `bv_omega` is very slow, or never terminates, on goals with several `BitVec.ofNat` sums. The
    workaround is `simp only [BitVec.ofNat_add]` and then `grind`.
16. The stack separation logic (`Reserve`/`Owned`) has no form for a reservation of
    statically unknown size: realignment by `andq $-A, %rsp` consumes up to `A - 8` bytes
    (even number of saves) or `A - 16` (odd; `FrameConfig.realignMax`), and a dynamic allocation a run-time amount. `tailrec_loop` exists for the probe
    loop, but a frame invariant over such a reservation is still to be designed. So realigned
    and dynamic frames are not verified yet (milestone 8).
17. `kstep` logs a `BEGIN/END KSTEP` info message per use, which floods the build output.
18. Specifications are about end states only (`Eventually`), so a body contract cannot
    require that every `call` it executes happens at an aligned `%rsp`. Now addressed here:
    `VerifiedAsm/Guarded.lean` defines guarded runs over any machine (`gstep`, with a condition
    at every executed call; the instances are `X86Asm/Guarded.lean` and
    `AArch64Asm/Guarded.lean`) and redoes `mono_of_zeroSizePrefix`, `append_left` and `append_right`
    for them. `function_correct_calls` uses them. Still missing in Kraken: `kstep` drives only
    `step1`, so guarded runs are built from call-free pieces (`GSpec.of_noCalls`) and
    `call_rule`, and calls out of the program are still gap 4.
19. Kraken has no notion of a program inside a larger one beyond one level of `++`
    (`append_left`/`append_right` need the *other* part to be label-closed). A part that
    calls a procedure elsewhere in the program, or a deeply nested part, needs `Sub` (here, in
    `Guarded.lean`: a program at its induced layout inside a larger one, closed under
    composition). Kraken also has no lemma that steps a `call` in an abstract program.
    `call_step` here builds one from `eventually_of_interp` and `store_sep`.
20. `Eventually` only says some end state is reached, not the first one. A callee contract
    "eventually back at `ra'` with `SysV.Ret`" can be met by a later return to `ra'` after
    the caller's code has run again. `Guarded.lean` adds `gstepUntil` (a guarded run that
    must not pass a stop condition before it ends), and callee contracts here stop at the
    first state at `ra'` with the caller's `%rsp + 8` (`Returned`; a jump to `ra'` at another
    `%rsp` does not stop the run). Kraken has no lemma that
    steps a `ret` under such a run. `ret_stepUntil` here builds one.

## Kraken gaps found by milestone 6: summary

The three sections below are by area. The distinct gaps, as candidates for fork changes:

- **Symbolic registers** (B1, C1, J3; frames gap 13, link-model gap 2): `kstep` cannot step an
  instruction whose register is a variable, and Kraken has no `get64`/`set64` simp set for
  distinct symbolic registers. `X86Asm/Step.lean` and `X86Asm/Block/Spec.lean` step by
  hand.
- ~~**Legacy SSE bitwise operations** (B2, J1)~~: fixed by `x64-sse-bitwise` (pinned
  `bc1dada04`); `fabs`/`fneg` and the `xorps` zero are implemented. The VEX forms
  (`vxorps`/`vpxor`) are still missing, and not needed.
- ~~**Scalar SSE arithmetic, comparisons and conversions** (B3; encoder gap 12)~~: fixed by
  `x64-sse-scalar` (pinned `3c7208bc7`); `fmin`/`fmax` and the unsigned conversions are built
  on it (`X86Asm/Builtin/MinMax.lean`, `Convert.lean`). Kraken has no `cmpss`/`cmpsd` (so no
  `cmpunord` mask) and no `blendv`; `fmin`/`fmax` branch on `ucomis` instead.
- **Non-closed fragments at a symbolic position** (J2, feasibility gaps 4 and 6) and **data
  outside the program** (J4): `Linked` works around them by stepping each instruction.
- **Resolver independence** (J6): no lemma that code without `.sym` modifiers runs the same
  under every symbol resolver; the core states it semantically (`VerifiedAsm.ResolverFree`,
  the law `ResolverMachine.stepWith_of_free`), and both architectures prove it
  (`X86Asm.step1_withResolver_of_free`, `AArch64Asm.step1_of_free`; AArch64 also
  has the syntactic check `resolverFreeB`).
- **`rep` string instructions** (C2, C3): no lemma about `repeatString`; an unreduced width
  test after `simp`.
- **Unlawful `BEq` on `Reg64`/`Width`** (C4), **no register-write frame lemma** (C5).
- **Not modelled:** CET (J5), faults as contracts (B6), the flags register as data (B7: no
  `pushf`/`popf`), `bsr`/`bsf` at zero left as AMD documents (B5), vector blend on flags (B4).

## Kraken gaps found by milestone 6 (builtins and select)

Lettered B1–B7.

B1. **`kstep` with symbolic registers.** On an instruction whose register is a variable,
   `kstep` unfolds `Reg64s.get64`/`set64` into 16-way `match`es, nested once per write, so a
   four-instruction sequence with three register parameters gives a term too large to reason
   about (frames gap 13 is the related failure to step at all). Kraken also has no
   `get64_set64_self`/`get64_set64_ne` simp lemmas. `X86Asm/Step.lean` adds those and one
   stepping lemma per instruction form used (from `step_at` and `simp` on the
   interpretation), stating the next state with `set64` and `mergeLow`.
B2. ~~**No legacy SSE bitwise operations.**~~ Fixed by `x64-sse-bitwise` (pinned `bc1dada04`):
   `fabs`/`fneg` (`X86Asm/Builtin/Float.lean`) use `andps`/`andpd`/`xorps`/`xorpd`, with the
   mask built in a general-purpose register (no pool, so the fragments stay closed). Stepping
   them needed one lemma per form in `X86Asm/Step.lean` (B1).
B3. ~~**No scalar SSE arithmetic, comparisons or conversions**~~ (`minsd`/`maxsd`, `ucomisd`/
   `comisd`, `cvtsi2sd`/`cvttsd2si`, `addsd`, …, and their `ss` forms). Fixed by
   `x64-sse-scalar` (pinned `3c7208bc7`), with lean-hardware-float semantics; the encoder covers
   them (milestone 3). `fmin`/`fmax` and the unsigned conversions are built on them
   (`X86Asm/Builtin/MinMax.lean`, `X86Asm/Builtin/Convert.lean`); their stepping lemmas are in
   `X86Asm/Builtin/SseStep.lean`.
B4. **No SSE blend on flags and no `cmov` for vector registers.** `Select.xmm` branches around a
   `movaps`. (Kraken has the SSE4.1 `pblendw` with an immediate mask only, which cannot select
   on the flags; the encoder does not take SSE4.1.)
B5. **`bsr`/`bsf` at zero.** Kraken leaves the destination unchanged (what AMD documents; the
   SDM says undefined). The 32- and 64-bit `clz`/`ctz` sequences do not depend on it; the 16-bit
   ones use it for bits 63:16 of the destination.
B6. **Faults are not specifiable.** `Effects.All` is `False` on `.invalid_opcode` (and every
   other fault), so `Eventually`/`FragmentSpec` cannot state "this code raises `#UD`" as a
   postcondition, and `ud2` cannot be told apart from other stuck states (`unimplemented`,
   unmapped loads) through them. `step_ud2` here states the fault directly on
   `Executable.step`; `trap_no_fallthrough` states what the specification layer can.
B7. **No `pushf`/`popf`.** The harness's trampoline (outside Kraken's AST) loads and reads the
   flags with them; Kraken programs cannot save or restore the flags.

## Kraken gaps found by milestone 6 (block copy and set)

Lettered C1–C5.

C1. Frames gap 13 again, in a stronger form: a block's base, scratch and fill registers are
    arbitrary `Reg64` variables, so `@[kstep]` on a register function doesn't help. Every
    instruction of `Block.copy`/`Block.set` is stepped by hand (`step_at` with the directive
    given explicitly, then `load_sep`/`store_sep`), with local lemmas for reading a register
    after writing another (`get64_set_ne`, `get_set_self`, `get_low` in
    `X86Asm/Block/Spec.lean`). Kraken has no simp set for `Reg64s.get64`/`set` at distinct
    symbolic registers.
C2. `rep movs`/`rep stos` are a single step whose effect is `MachineData.repeatString`, a
    recursion on the count whose per-iteration step is an inline lambda. Kraken has no lemma
    about it. To induct on the count, the lambda has to be restated as a definitionally equal
    named function (`movsStep`/`stosStep`). The register updates of one iteration
    (`stringPtr`, `stepString` at 64-bit addresses) also need local lemmas.
C3. After `simp only [Operation.interp, MachineData.repString]`, the operand-size test of the
    count register is left as `Width.W64 == Width.W32`, which `simp` doesn't reduce. It has to be
    given as `show (Width.W64 == Width.W32) = false from rfl`.
C4. The derived `BEq` instances on `Reg64` and `Width` are not `LawfulBEq`, so a checker
    written with `==` on registers can't be connected to equality in proofs. The block
    checkers use `decide (r = r')` instead.
C5. There is no `Effects.All` monotonicity or `Clobbers`-style frame lemma for register writes,
    so each instruction's `Clobbers.Agree` is built from `agree_gprs`/`agree_trans_gprs` here.
    `ecancel` was not needed: rearranging separating conjunctions is `ac_rfl` under a
    `cast (congrFun ...)` (the local `sep_ac` macro).
## Kraken gaps found by milestone 6 (jump tables and constant pools)

Lettered to avoid clashing with other milestone-6 areas.

J1. ~~**No vector XOR.**~~ Fixed by `x64-sse-bitwise` (pinned `bc1dada04`): `Const.zero`
    (`X86Asm/Const/Zero.lean`) is `xorps %xmm, %xmm`, and `Const.loadFloat` emits it for
    +0.0 instead of a pool load.
J2. **No running a non-closed fragment at a symbolic position.** `kstep` steps only literal
    indices of a concrete program, and the lifting lemmas need label-closed parts (feasibility
    gaps 4 and 6), so there is no lemma to run a fragment with external labels in the middle
    of a program. `VerifiedAsm.Linked` and the jump-table and constant-load proofs step each
    instruction by hand (`step_at_withResolver` at index `i + k` of the unit), with
    per-instruction lemmas proved here (`Jump.ripLea_all`, `loadEntry_all`, `addBase_all`,
    `absJmp_all`, `regJmp_all`, `cmpDir_all`, `jaeDir_all`, `Const.loadDir_all`): the effect
    of one `Instr.interp` for symbolic registers.
J3. **`kstep` and symbolic registers.** As frames gap 13, `kstep` does not step instructions
    whose registers are variables (`idx tmp : Reg64`, `dst : LegacyXmm`); another reason the
    proofs above unfold the semantics by hand.
J4. **No data outside the program.** Kraken has no sections, so a table in `.rodata` or a
    pool entry in `.rodata.cst8` is reached only through a hypothesis on `dmem`; the memory
    image of data directives (`X86Asm.DataImage`, feasibility gap 5) is defined here.
J5. **CET is not modelled.** `notrack` is ignored and `endbr64` is a no-op, and there is no
    IBT state (the tracker's "wait for `endbr64`"), so "every indirect jump without `notrack`
    lands on `endbr64`" cannot be stated or proved; the harness checks it on the binaries.
J6. **No resolver-independence lemma.** Kraken has `step1_withResolver_resolver` (an executable
    under its own resolver) but nothing saying that code without `.sym` modifiers runs the same
    under every resolver, so a closed fragment proved with plain `step1` cannot be used in a
    unit linked against a resolver (`Link.Runs`). The core states the property semantically
    (`VerifiedAsm.ResolverFree M`: each directive's `interp` is the same under any two
    resolvers, which `rfl` proves for a concrete instruction shape), as a law of the machine
    (`ResolverMachine.stepWith_of_free`), and each instance proves the step-level
    consequence (`X86Asm.step1_withResolver_of_free`, `AArch64Asm.step1_of_free`, by induction
    over the sized directives, through Kraken's `withResolver` simp lemmas on x86-64). On AArch64
    the syntactic criterion is proved too (`AArch64Asm.resolverFree_of_resolverFreeB`, a case
    analysis of `Operation.interp` following Kraken's `Operation.interp_mono`); on x86-64 it
    would need one of every `Operation.interp`/`AvxOperation.interp` case.

## Kraken gaps found by milestone 7

The JSON program format (`X86Asm.Json`, `docs/ASM.md`, "JSON") encodes Kraken's AST
directly. None of these blocks it; they shape it.

I1. **No serialisation of the AST.** Kraken has a printer and a parser for AT&T text, but the
    parser uses `@[implemented_by]` (it may only be used in tests here), and the printer is not
    injective on the whole AST (printer gaps 1–3), so text cannot be the interchange format
    with a proved round trip. There are no `ToJson`/`FromJson` instances either. The JSON
    encoding of every `Operation`/`AvxOperation` constructor is defined here, with field names
    of our choosing where Kraken's constructor arguments are unnamed (`dst`, `src`, `count`,
    …), and `decInstr (encInstr i) = .ok i` is proved here.
I2. **Width indices the constructors do not use.** `AvxOperation.movss`, `movsd` and the
    `sha256*` operations take 128-bit operands but are constructors of `AvxOperation w` for
    every `w`, so `Instr.avx aw .W512 (.movss …)` is a valid term; similarly `setcc`,
    `cmpxchg16b` and `bswap` are not restricted to the widths they exist at. The JSON format
    must carry the index (`vsize`, `size`) to round-trip such terms; the checker rejects the
    meaningless ones.

## Kraken gaps found by milestone 10

1. **No instruction prefixes.** Kraken's `Instr` has `lock` as a flag and no other prefix, so
   the TLS ABI's general-dynamic padding (`data16` before the `lea`, `data16 data16 rex.W`
   before the `call`) can only be written as `.byteArray` data directives, which Kraken's
   semantics does not execute (a non-empty one is `unimplemented`). `Link.generalDynamic_correct`
   is therefore about the sequence without them (`gdCore`); `generalDynamic_padding` and
   `gdPrefix_not_executed` record the shape, and `tests/tls/bytes.sh` checks the bytes; the
   emitted padded sequence has no theorem. **Candidate fork change:** a prefix field on `Instr`
   (at least `0x66` and `REX.W` on `lea` and `call`, with the SDM's rule that `REX.W` overrides
   `0x66`, Vol. 2A 2.2.1.2, and the encoded length) would let `generalDynamic_correct` be stated
   about the emitted code.
2. **No concurrency.** The semantics runs one thread; `lock` has no effect and `mfence` is a
   no-op, and there is no memory model (x86-TSO), so the atomics' contracts are sequential: they
   cannot state atomicity, the absence of tearing, or the seq_cst ordering, which are tested only.
3. **No code outside the unit, no dynamic TLS.** Kraken has the thread pointer (`fsBase`) but
   no module TLS blocks or dynamic thread vector, and `step1` makes no progress at an address
   outside the executable, so a call to `__tls_get_addr` or a libatomic entry point cannot be
   run. The dynamic TLS models and the libatomic calls are proved at the call boundary
   (`Link.CallOut`: out to the callee's entry in a `SysV.Call` state, back from every return
   state satisfying the callee's contract, `TlsGetAddrRet` stated over the link model's
   `tlsBlock`, `Load16Ret` etc.), the contract a premise of the inner implication. Kraken's
   `CallSpec` would need the callee's code in the executable.
4. **`kstep` and symbolic widths.** As J3 (and frames gap 8), `kstep` does not step instructions
   whose width (`w : Width`) or registers are variables; every atomic block is stepped by hand
   (`step_at` and the `interp` simp set), with cell lemmas (`load_cell`, `store_cell`,
   `loadAvx_cell`, `storeAvx_cell`) for loads and stores at a symbolic width.
5. **No 16-byte separation lemmas.** `load_sep`/`store_sep` are for `Width`; the AVX-width
   accesses `cmpxchg16b` uses (`loadAvx`/`storeAvx` with `checkAlign`) have only the `Effects.All`
   lemmas, so `Atomic.Wide` proves `loadAvx_cell` and `storeAvx_cell`.

## Kraken gaps found by milestone 11

The dynamic-area and stack-protector proofs (`X86Asm.Frame.Dynamic`, `Frame.Protector`).
None blocked a theorem; each needed a workaround.

H1. **Jumps to computed label names.** For `jb ❰lbl ++ "_done"❱` (a label built from a prefix),
    `kstep` proves the label lookup by `rfl`, which elaborates but the kernel rejects. Such
    jumps are stepped by hand here (`step1_jcc`, `step1_jmp`: `step_at` with
    `label?_eq_some_addrOf` and a `findIdx?` computed by `simp`).
H2. **A read-modify-write at a negative literal displacement hangs `kstep`.** `orq $0,
    -8(%rsp)` never finishes; `orq $0, (%rsp)` and the load `movq -8(%rsp), %r11` are fine.
    `dynAlloc`'s first probe is the load (it faults on a guard page as a store does).
H3. **Leaving `sym` mode inside an instruction** (`tactic =>` between the memory side goals of
    one `kstep`) fails with "maximum recursion depth".
H4. **An uncounted `kstep` follows backward jumps forever** (around the probe loop). Loops need
    `kstep N` up to the back edge and an induction (`dynLoop_run`).
H5. **Hypotheses that mention the program stall `kstep`.** With a hypothesis about
    `findIdx?`/`[k]?` of the program in context it makes no progress; they are wrapped in an
    opaque structure (`Hide`) and cleared first.
H6. **`simp` with `zetaDelta` on a store's memory side goal can hang**; `simp only` with
    address lemmas (`addrOff`, `addrOffNat`, `fsAddr`) is used instead. `%fs:40` reaches the
    goals in two forms (`Int64.toInt 40` from the parser, `(Int64.ofNat 40).toInt` from a
    built `AddrExpr`), each needing its own lemma.
H7. **No TCB model.** `%fs`-relative accesses are plain memory at `fsBase + disp`; the guard is
    a separation-logic cell the contracts take as a hypothesis (`Slot g (fsBase + 0x28)`), and
    nothing says it is constant for the thread.

## Kraken gaps found by milestone 9

The peephole pass and its refinement theorem (`X86Asm.Peephole`). None blocked a theorem;
each is a candidate fork change.

P1. **No inversion of a step.** Kraken has `step_at`/`eventually_of_interp` (a step *from* the
    address of directive `k` is that directive's semantics) but nothing in the other direction:
    given `step1 e st P`, which directive ran. A simulation between two programs needs it.
    `Peephole.cstep_inv` derives it from `Program.mem_directivesAtAddress` and
    `Program.directivesAtAddress_addrOf`; a fork lemma `step1_inv` (a step from `pc` either
    executes the unique directive of positive size at `pc`, or, when there is none, stays
    where it is) would serve every such proof.
P2. **A step where no directive of positive size starts is a stutter.** `Directives.interp []`
    returns to the same state (at the end of a program, or between directives), so `step1`
    holds there with `P` the current state. `Eventually` cannot be proved through it (the
    relation is inductive), but a relation on runs cannot tell "stuck" from "stepped". The
    pass's runs (`cstep`) require a directive of positive size, not a stop. Candidate:
    `unimplemented` (or an explicit fault) when no directive starts at `pc`.
P3. **`BEq` instances that are not lawful.** `Reg64`, `Directive` and others derive `BEq`
    separately from `DecidableEq`, so `a == b = true` does not give `a = b` (`eq_of_beq` has no
    `LawfulBEq` instance); the pass's checks use `decide (a = b)`. Candidate: derive only
    `DecidableEq` (whose `BEq` is lawful), or add `LawfulBEq` instances.
P4. **Shift counts through a private matcher.** `ShiftCountExpr.interpMasked` matches on the
    width with its own matcher, so a definition with the same `match` does not unfold to it;
    `Peephole.shiftCount` is defined through Kraken's function (with an `rfl` lemma). The same
    holds for `AddrExpr.interp` (`Peephole.leaValue`). Candidate: equation lemmas for
    immediate shift counts and register-only addresses.
P5. **No evaluator with fuel.** `Executable.eval` is `partial` and stops only on a predicate,
    so a test cannot observe the states at intermediate stops or bound a run. The differential
    test steps with `Executable.step` and `Effects.run` itself. Candidate: `Executable.evalN`
    returning the trace, with fuel.
P6. **No position independence of an instruction's semantics.** Nothing says that
    `Directives.interp (.instr i) s ⟨a, b⟩` depends on the instruction's address range
    `⟨a, b⟩` and on the labels only through `.`, the labels `i` names and `%rip`-relative
    operands. Chaining the pass's segments across a stop (the stop runs at different addresses
    in the two layouts, from states whose memories hold each layout's return addresses) needs
    it for every instruction, together with a memory relation that tracks which stack slots
    hold corresponding code addresses. `Peephole.simulation` therefore stops at stops
    (`docs/ASM-x86_64.md`, "The observation relation"). Candidate: a congruence lemma for
    `Instr.interp` under a change of address and labels for instructions without `.` or
    labels, and a `call`/`ret` pair lemma (`ret` after `call` returns to `b`).
P7. **Parser tokens that capture identifiers.** `Kraken.X64.Parser` declares `.long` and
    `.align` as tokens, so in any file that imports it (transitively, e.g. through
    `X86Asm.Interface`) `.longDouble` and `.align k` (constructors in dot notation) stop
    parsing as identifiers. The calls harness and the data oracle spell those
    constructors with their type (`Scalar.longDouble`, `Exp.align`). Candidate: scoped syntax
    for the assembler parser.
P8. **Code is not in data memory.** Instructions are fetched from the program by address
    (`directivesAtAddress`), loads and stores use `dmem`, and nothing ties `dmem` at a code
    address to the code's encoding (a load there is `nonmem_load` unless `dmem` holds the
    address, with arbitrary contents). A rewrite that changes code bytes or code addresses is
    invisible to the model where the program reads them, so the pass's claim assumes the
    program never reads its own code bytes and never observes any address as a number except
    the difference of two addresses in one data section (code addresses, return addresses read
    from the stack, cross-section distances and absolute values excluded; a code address may
    only be passed back, opaque, to a branch or call), that every `ret` returns after its
    `call`, that every code address from outside names a label of the program, and that data
    alignment the program relies on is declared with `.align` (`docs/ASM-x86_64.md`, "Regions, chunks
    and refusals"). The simulation relates only equal registers, so it cannot relate states
    whose pointer values differ (a code pointer to code the pass moved); that case is argued
    informally. Candidate: an option to place a layout's encoding in `dmem`
    (read-only), with the encoder's bytes, and P6's memory relation for return addresses.

## Kraken gaps found by milestone 12

None. The object writer (`X86Asm.Elf`) uses Kraken's AST, through this repository's
encoder, and Kraken's AT&T printer for error messages only. It needs no Kraken semantics.

## Kraken gaps found by the inline-asm parser (issue #48)

`X86Asm.InlineAsm` reads substituted inline-asm templates with this repository's own pure AT&T
parser, `X86Asm.Att.parseInstr` (`docs/ASM-x86_64.md`, "Inline assembly"), for the language Kraken's
printer writes. `tests/inline-asm/corpus.json` records each case below and whether GNU `as`
2.46 accepts it. Candidates for fork changes:

IA1. **Missing instructions common in inline asm:** `pause`, `lfence`, `sfence` (only `mfence`
     exists), `rdtsc`, `rdtscp`, `cpuid` (issue #58: templates carry these six as their bytes,
     `InlineAsm.opaques`, with SDM write sets for the clobber check only; no Kraken semantics
     or encoder), `int3`, `int $n`, `syscall`, `pushf`/`popf`,
     `clflush`, `rdrand`, `xgetbv`, and the string instructions `lods`, `scas`, `cmps` with
     their `repe`/`repne` prefixes (refused as `unknownMnemonic`, `unsupportedPrefix`). `rep`
     exists only on `movs`/`stos` (`rep ret` is refused), and `nop` only in the SDM's
     recommended forms (`nopw 0(%rax,%rax,1)`, which compilers emit as `.p2align` padding, has
     no `Operation`).
IA9. **No footprint lemma:** nothing in Kraken states which registers, flags and memory an
     instruction's semantics may write, so `InlineAsm.effects` is syntactic and validated by
     running each instruction under `Executable.step` (`tests/InlineAsmTests.lean`).

IA2–IA8 described Kraken's run-time AT&T parser (`Kraken.X64.Parser.parse`), which the first
version of the inline-asm layer used and which is no longer used outside the differential test
`tests/InlineAsmKrakenDiff.lean`. Briefly, for the fork:

IA2. It runs on Lean's tokenizer: `--` and `/-` start comments (`pushq $5--5` reads as
     `pushq $5`), `1_0` and `0o10` are numbers, tabs are rejected, upper case is not accepted,
     and `❰ … ❱` antiquotations reach the elaborator.
IA3. It drops pseudo-prefixes (`{disp32} jmp foo` reads as `jmp foo`), and reads the printer's
     `jmp .+N` for `.rel (.int64 k)` as a target relative to the end of the instruction, so it
     does not invert its own printer there.
IA4. It does not record `movabs` (`movabsq $1, %rax` reads as the 7-byte `movq $1, %rax`).
IA5. It does not parse a prefix as its own statement (`lock; cmpxchgq …`, `rep; stosb`).
IA6. It does not parse segment overrides as prefix words, `data32`, `addr16`, `rex`,
     `xacquire`/`xrelease` or `bnd`.
IA7. (Folded into IA1: the multi-byte `nop` forms are an AST limitation.)
IA8. It is `@[implemented_by]` and elaborates at run time (`supportInterpreter`, Kraken's
     `.olean` files, about 3 GB, not reentrant), so no audited definition can call it.
