# lean-x86-64-asm: an x86-64 assembly layer in Lean 4

## Goal

This library is a thin, compiler-oriented layer on top of
[Kraken](https://github.com/AeneasVerif/kraken) (MIT). Kraken is a Lean
framework for x86-64 and AArch64 assembly. It provides:
- an instruction AST, an AT&T parser and printer;
- an executable semantics, fuzzed against Intel SDE;
- a program representation with labels, raw data and symbolic data words
  (`Kraken.Directive`, `Kraken.Program`, `Kraken.Layout`);
- System V calling-convention predicates and a separation logic.

Reuse Kraken as much as possible. Everything Kraken already provides is
used, not re-implemented. Missing instructions and machine state are added
to Kraken itself, on a fork, rather than re-implemented here (see *Working
with Kraken*).

Build a Lean 4 library, and a small command-line tool, that sits at the
very end of a C compiler targeting Linux x86-64 (System V ABI, ELF). The
compiler backend builds an *assembly program* value in Lean. The library
provides:

1. **Verified building blocks.** Lean functions that return real Kraken
   code together with a proved contract. They cover function frames,
   calls and varargs, block copies, jump tables, constant pools, builtins,
   atomics and thread-local access. There are no pseudo-instructions and no
   expansion pass (see *Verified building blocks*).
2. **An encoder.** It turns each instruction into bytes plus relocation
   fixups. A checker accepts an instruction form exactly when the encoder
   succeeds and the form's CPU features are enabled. The encoder is proved
   against a decoder, and its output is compared with GNU `as` in CI, so
   the assembler is checked rather than trusted.
3. **A verified peephole pass**, proved to preserve the program's
   observable behaviour under Kraken's semantics.
4. **Output.** It prints GNU assembler (GAS) source in AT&T syntax, using
   Kraken's instruction printer and adding directives, sections and data.
   `as` assembles that source into an object file. Later, the library
   also writes ELF relocatable objects directly. `gcc`/`ld` link the result
   with C code compiled by GCC, interoperating exactly at the ABI level.

The library must cover everything an optimising C compiler needs for
integer, pointer, `float` and `double` code: scalar SSE2, with no vector
code generation. It must also support:
- position-dependent executables, PIE and `-fpic` shared libraries;
- thread-local storage and C11 atomics;
- dynamic stack allocation (VLAs, `alloca`);
- Intel CET (IBT, with shadow-stack compatibility where justified) and a
  stack protector.

The program-structure layer is architecture-neutral. An AArch64 instance
over Kraken's AArch64 semantics is a late milestone.

## Ground rules

- **Licence:** Apache-2.0. Add `LICENSE` (the full Apache License 2.0
  text) and a `NOTICE` file with copyright "the lean-x86-64-asm
  contributors" in the first commit. Every file is original work.
- **Provenance:** work from Kraken, the Intel® 64 and IA-32 Architectures
  Software Developer's Manual, the System V AMD64 ABI document (including
  its TLS and CET supplements), the AAPCS64 for the AArch64 milestone, the
  GNU `as` manual, the ELF specification and the DWARF specification. Do not
  read, translate or adapt the source of any compiler backend, or of any
  other assembler, linker or ISA formalisation.
- **Language and dependencies:** Lean 4 and Lake, with Lean core, `Std`,
  `lean-x86-float` and Kraken. No Mathlib. Everything must be executable.
  - **Toolchain: `leanprover/lean4:v4.37.0-rc2`.** All four repositories
    (`lean-c-frontend`, `lean-x86-64-asm`, `lean-x86-float`,
    `lean-verified-c-compiler`) and Kraken use this same toolchain, so
    everything builds in one process.
    - Upstream Kraken `main` is on an older nightly. Until it moves, take
      Kraken from the `bump/v4.37.0-rc2` branch of `kim-em/kraken`. That
      branch is an upstream toolchain-bump PR, with one commit per release
      step. Once
      upstream Kraken `main` is on `v4.37.0-rc2` or later, switch back to
      upstream `main`.
    - Bump the toolchain only for all four repositories and Kraken at
      once.
  - **Kraken pin.** Builds pin a commit on the project's Kraken fork
    (see *Working with Kraken*). The fork's integration branch starts from
    `bump/v4.37.0-rc2`, and every topic branch is based on it. Once every
    change the pinned commit carries is merged upstream, and upstream is
    on `v4.37.0-rc2` or later, switch the pin to the upstream commit.
- **Proofs:** `sorry`, `axiom`, `@[extern]` and `@[implemented_by]` are
  forbidden in this repository's code, except for `IO` primitives from
  core. The ban also covers the transitive dependencies of every theorem
  listed in *Proofs*; audit those dependencies in CI. Lean core (`Init`,
  `Std`, `Lean`) is trusted: its own `@[extern]` and `@[implemented_by]`
  definitions (such as `Nat.add`) may appear in a theorem's dependencies,
  since the kernel checks proofs against their Lean definitions. Only
  Lean's built-in axioms (`propext`, `Classical.choice`, `Quot.sound`) are
  allowed, which also excludes `native_decide`. Kraken's runtime
  parser uses `@[implemented_by]`. It is permitted in test-only parsing,
  never in a theorem's dependencies.
- **CI.** Set it up in milestone 1, before other work:
  - `.github/workflows/ci.yml` runs on every push and PR, on
    `ubuntu-latest` (x86-64). It installs elan from `lean-toolchain`,
    caches `~/.elan` and `.lake` keyed on the toolchain and
    `lake-manifest.json`, runs `lake build` and the whole test suite, and
    runs the audit for forbidden constructs (`sorry`, `axiom`, `@[extern]`,
    `@[implemented_by]`).
    The harnesses use the runner's binutils, GCC and gdb. Kraken
    comes from the project's fork (`kim-em/kraken`) at the pinned commit.
  - Dependencies are fetched from their public GitHub repositories at the
    commits pinned in `lake-manifest.json`, never through local paths.
    Bumping a dependency is an ordinary commit that CI checks.
  - A scheduled nightly workflow runs the long jobs (large random test
    ranges, sweeps and benchmarks).
  - Third-party test inputs are fetched by the workflow at pinned versions
    with checksums, and cached.
  - Main is always green: a red CI run on main is fixed before any other
    work. `README.md` shows the CI status badge.
- **Working practice.**
  - Work on topic branches. Never push directly to `main`.
  - **Questions for the human go through the `decisions-ledger` skill.**
    This covers every decision or question that needs the human,
    including every Kraken PR offer and every `needs-human-review` PR. Use
    the skill's numbered decision files and its end-of-turn list, and
    don't ask questions inline. Never block on an answer: carry on with
    other work, and act on the answer when it comes.
  - **Use subagents freely.** Run independent pieces of work in
    parallel: separate proofs, test harnesses, instruction families,
    language features, and investigations.
    - Give each subagent its own git worktree and branch, and a precise
      brief.
    - Subagents follow every rule in this plan, including the provenance
      rules, and their briefs must say so.
    - Subagents don't open or merge PRs on `main`, and don't touch other
      repositories. You integrate their work, and it goes through the
      normal CI, Codex review and merge process.
  - Open a PR at each significant point: the end of a milestone, or a
    substantial coherent part of one. PR size is not a concern.
  - **Second opinion from Codex.** Once CI is green, get an independent
    review from Codex using the `gpt-6.2-sol` model, run from the
    repository root on the PR branch:

    ```bash
    git fetch origin main
    codex review \
      -c model=global.openai.gpt-6.2-sol \
      -c model_reasoning_effort=high \
      "Review the changes on this branch relative to origin/main \
       (git diff origin/main...HEAD). Look for correctness bugs, proofs \
       that are unsound or vacuous (for example, false or unused \
       hypotheses, or statements weaker than PLAN.md requires), tests \
       that cannot fail, and departures from PLAN.md. List each finding \
       with its severity and file:line." \
      > /tmp/codex-review-$(git rev-parse --short HEAD).md 2>/dev/null
    ```

    - `codex review` prints the final review on stdout. Stderr is its
      working transcript; discard it, or keep it when debugging.
    - Don't combine `--base` with a prompt; the CLI rejects that, which
      is why the prompt names the diff itself.
    - Large PRs take a while, so allow up to an hour.
  - Post the review verbatim as a PR comment, headed with the commit it
    reviewed: `gh pr comment <PR> --body-file <file>`.
  - Address every finding, with a fix or with a reasoned reply in the PR.
    If the fixes are substantial, run the review again on the new head.
  - Then squash-merge the PR yourself (`gh pr merge --squash`), and
    continue.
  - **Changes that wait for the human** instead of being merged by you:
    changes to this `PLAN.md`, and to any building block's contract once it has been proved.
    Kraken changes don't go through this process at all; they follow
    *Working with Kraken*. Label such a PR
    `needs-human-review`, and carry on with other work meanwhile.
  - **Interface changes across repositories** land in the producing
    repository first. Each consumer then updates its pinned commit in a
    separate PR.

## Provenance statement

The author of this plan is familiar with CompCert, including its x86-64
back end. The implementers work only from this plan and the sources it
names (Kraken, the Intel SDM, the System V AMD64 ABI, the GNU `as` manual,
and the ELF and DWARF specifications). They do not consult CompCert. We
believe the resulting library is clearly independent of CompCert.

It differs from CompCert's x86 back end in substance:
- **Instruction language and semantics.** It has no assembly AST or
  semantics of its own. Instructions, programs, layouts, their semantics
  and the calling convention predicates all come from Kraken, an
  independent MIT-licensed project.
- **Structure.** Frames, calls, block operations, jump tables, constant
  pools, builtins, atomics and TLS accesses are Lean functions that return
  real instructions together with a proved contract. There are no
  pseudo-instructions and no expansion pass.
- **Verification approach.** Every building block's contract is a
  Hoare triple in Kraken's separation logic. The instruction encoder is
  proved against a decoder, and code-model lowering is proved against an
  explicit link model that includes symbol preemption, so the non-PIC,
  PIE and `-fpic` lowerings are inside the proof. The peephole optimiser
  is proved to preserve observable behaviour. CompCert's corresponding expansion and printing
  stages are unverified OCaml outside its proofs, and it trusts the
  assembler.
- **Checking.** Encodability is *defined* by the encoder. Its output is
  compared with the assembler's bytes and relocations in CI.
- **Scope.** It covers several things CompCert's x86 back end does not
  support:
  - thread-local storage, C11 atomics and dynamic stack allocation;
  - Intel CET and a stack protector;
  - use of the red zone in leaf functions;
  - optional direct ELF object output.
- **Interface.** It is a standalone library and CLI with a versioned JSON
  program format, usable by any compiler backend. The program layer is
  architecture-neutral.

The similarities are limited to what the target platform fixes:
- the System V ABI's frame layout, stack alignment, callee-saved registers,
  argument classification and `va_list` layout;
- the ELF section, symbol and relocation model, including GOT and PLT, and
  the ABI's prescribed TLS access sequences;
- GAS syntax and directives;
- the operations the x86-64 instruction set lacks and that every C
  compiler must therefore synthesise: block copies, unsigned
  floating-point conversions, jump tables and floating-point constant
  loads.

Any x86-64 Linux C compiler has to provide these, and their observable
behaviour is set by those documents, not by any compiler.

## The assembly program

Design the Lean types carefully. They are the product. Document them in
`docs/ASM.md`, so a backend author can target the library without reading
the Lean code.

**Kraken basis.**
- **Use Kraken's types directly.** Kraken's AST provides the registers,
  operands and real instructions: `Kraken.X64.Instr`, `Operand`, `AddrExpr`
  and the rest. Its `Directive`, `Program` and `Layout` provide labels,
  byte arrays, symbolic data words and label resolution. Do not define a
  parallel AST or program type. Extend these with the structure Kraken
  lacks (sections, symbols, relocations), in the Kraken fork where the
  change belongs in Kraken.
- **What Kraken already has** (as of commit `7f5cad1`): labels, raw data,
  symbolic words and label differences; memory-operand `xchg`; VEX
  GPR/XMM moves; packed `addps`/`subps`. Use them.
- **What Kraken lacks:**
  - an x64 machine-code encoder (its executable layout uses synthetic
    instruction lengths);
  - the `lock` prefix and segment-override operands;
  - MXCSR state;
  - all scalar SSE/SSE2 floating-point arithmetic, comparisons and
    conversions, and the legacy (non-VEX) `movd`/`movq` between
    general-purpose and `xmm` registers;
  - `cltd`/`cqto`/`cltq`/`cwtl`, `leave`, `ud2`, `endbr64`, `xadd`,
    `cmpxchg` and `mfence`;
  - mutable data sections (`.data`/`.bss`, which are on Kraken's roadmap).
- **Printer bug.** Kraken's AT&T printer emits indirect branches without
  the `*` (`call %rax`, `jmp (%rsp)`), and GNU `as` warns about each one.
  Fixing this is the first change on the Kraken fork.
- **Unencodable forms.** Kraken intentionally accepts some forms that
  cannot be encoded (see its `GUIDELINES.md`). Rejecting them is the
  encoder's job (see *Encoder and checker*).

**Registers and operands**
- The 16 general-purpose registers, used at 8-, 16-, 32- and 64-bit widths
  (`al`, `ax`, `eax`, `rax`, and so on, including `sil`/`dil`/`spl`/`bpl`
  and `r8b`–`r15b`).
- `xmm0`–`xmm15`, and `rip`.
- Memory operands `disp(base, index, scale)`, with an optional `%fs:`
  segment override (added to Kraken, with `fs_base` modelled in its machine
  state).
- **Symbol references are structured data, not spellings.** A reference
  records the symbol, the addend and the relocation kind (absolute,
  PC-relative, `GOTPCREL`, `PLT`, `TPOFF`, `GOTTPOFF`, `TLSGD`, `TLSLD`,
  `DTPOFF`). Quoting and the `@` suffixes are produced only by the
  printer.
- Immediates are sized. The encoder enforces the encodable ranges,
  including `movabsq` for 64-bit immediates.

**Instructions** (real; each with the operand forms that the Intel manual
allows)
- Moves and extensions: `mov`, `movabs`, `movzx`/`movsx` (including
  `movslq`), `lea`, `xchg` and `cmov<cc>`.
- Integer arithmetic and logic:
  - `add`, `sub`, `adc`, `sbb`, `neg`, `not`, `and`, `or`, `xor`, `inc`
    and `dec`;
  - `imul` in its one-, two- and three-operand forms, `mul`, `div` and
    `idiv`;
  - `cltd`, `cqto`, `cltq` and `cwtl`.
- Shifts and rotates: `shl`, `shr`, `sar`, `rol`, `ror`, `shld` and
  `shrd`, by an immediate and by `%cl`.
- Comparisons and flags: `cmp`, `test` and `set<cc>`.
- Bit operations: `bsf`, `bsr`, `bswap`, `popcnt`, `lzcnt` and `tzcnt`.
  Each of the last three sits behind its own CPU feature flag (`POPCNT`,
  `LZCNT`/`ABM` and `BMI1`).
- Control flow:
  - `jmp`, to a label or indirect through a register or memory (with
    `notrack` where CET needs it);
  - `j<cc>`;
  - `call`, direct, via the PLT, or indirect;
  - `ret`.
- Stack: `push`, `pop`, `leave`.
- Scalar SSE/SSE2:
  - moves: `movss`, `movsd`, `movd`, `movq`, `movaps` and `movapd`;
  - arithmetic: `add`, `sub`, `mul`, `div`, `sqrt`, `min` and `max`, each
    for `ss`/`sd`;
  - comparisons: `ucomiss`, `ucomisd`, `comiss` and `comisd`;
  - conversions: `cvtsi2ss`/`sd` (32- and 64-bit sources), `cvttss2si`
    and `cvttsd2si` (both 32 and 64 bits), `cvtss2sd` and `cvtsd2ss`;
  - bitwise: `andps`/`andpd`, `orps`/`orpd`, `xorps`/`xorpd`,
    `andnps`/`andnpd`.

  The packed moves and bitwise instructions in this list are used only
  as scalar helpers, for masks and register clears. `docs/ASM.md`
  documents their effect on the upper lanes. For example, `xorps` clears
  the whole register, while `movsd` from memory zeroes bits 64–127.
- **Atomics:**
  - the `lock` prefix, only on the forms the SDM permits: a memory
    destination of `add`, `sub`, `adc`, `sbb`, `and`, `or`, `xor`, `inc`,
    `dec`, `neg`, `not`, `xadd`, `cmpxchg` and `bt{s,r,c}`;
  - `xadd`, `cmpxchg` and `mfence`, plus `cmpxchg16b` behind the `CX16`
    feature flag.
- Miscellaneous: `nop` (including multi-byte forms), `ud2`, `hlt`,
  `endbr64`, `rep movsb`/`movsq` and `rep stosb`/`stosq`.

**Program structure**
- **Architecture-neutral.** The program layer is parametrised by an
  `Arch`, which supplies the instruction type, printer, encoder, feature
  set, relocation kinds, code models, register numbering for CFI and DWARF,
  and the CFI conventions. Sections, symbols, data items, directives and
  line information are shared. Ship `x86_64` first.
- **Sections and symbols.** A program is a list of sections, each a Kraken
  program fragment of labelled items.
  - Sections: `.text`, `.data`, `.rodata` (and the mergeable
    `.rodata.str1.1`/`.rodata.cst8`/`.rodata.cst16` variants), `.bss`,
    `.tdata`, `.tbss` and custom named sections.
  - Each symbol has a binding (local, global or weak), a visibility
    (default, protected, hidden or internal), and a type (`@function`,
    `@object` or `@tls_object`). Each definition also has a size and an
    alignment. The program also records whether each symbol is *defined
    here*, and whether, under the code model, it is *preemptible*: it is
    if it has default visibility and is defined in a shared library.
  - `.type` and `.size` are emitted for every function and object
    definition, and never for local labels or imported symbols.
- **Data items:**
  - zero runs, and integers of 1, 2, 4 or 8 bytes;
  - float and double bit patterns;
  - symbol plus offset, in absolute or PC-relative form;
  - strings, with exact byte escaping;
  - `.comm`/`.lcomm` for common symbols.
- **Names.** Local labels are generated per function and cannot collide
  with user symbols. Symbol names are emitted quoted when needed.
- **Code models.** A code-model flag selects non-PIC, PIE or PIC, always
  with the small address-size model. It determines how references to
  external and preemptible data and functions are emitted (direct,
  PC-relative, GOT or PLT). The checker enforces it.
- **ELF hygiene:**
  - every output contains `.section .note.GNU-stack,"",@progbits`.
    Without it, whether the stack becomes executable depends on the linker
    and the target;
  - under `--cet`, `.note.gnu.property` declares IBT. It declares SHSTK
    only when every function in the object is shadow-stack compatible,
    which the checker establishes;
  - PIC and PIE output never needs text relocations.
- **Debug information.** CFI is derived from the frame description (see
  *Frames*). `.file`/`.loc` line information is optional per instruction,
  so a debugger can map back to source lines.

## Verified building blocks

Each building block is a Lean function returning a `Verified` fragment:
- Kraken directives (instructions, labels, local constant-pool entries and
  CFI);
- the explicit set of registers and flags it clobbers;
- its contract, a Hoare triple over Kraken's machine state stated with
  Kraken's separation logic and `Kraken.X64.SysV` predicates.

Contracts are stated under a resolved `Layout`, with explicit conditions on
the memory image: the constant pool and jump tables are present, and
offsets are in range. Fragments compose by a sequencing lemma, which
requires the clobbers of one to be disjoint from what the next relies on.
The backend calls the blocks and concatenates the fragments. The final
program contains only real instructions, labels, directives and data.

Every block's precise specification is in `docs/ASM.md`. It covers inputs,
clobbers, preconditions (readable and writable ranges, aliasing), and the
exact effect on registers, flags, memory and the stack. Each block uses only
the scratch registers it is given, plus the ones its specification names.

**Frames**
- **Declarative frame description.** `FrameConfig` describes:
  - the stack slots: size, alignment and purpose (local, spill, outgoing
    arguments, register save area);
  - the callee-saved registers used;
  - whether the function is a leaf, whether it needs a frame pointer, and
    whether it has a dynamic area.
- **Layout.** `Frame.layout` assigns slot offsets. Prove:
  - slots don't overlap;
  - each slot is aligned;
  - every slot lies within the reserved area;
  - `%rsp` is 16-byte aligned at every call site. On entry `%rsp` is 8
    modulo 16.
- **The red zone.** A leaf function whose frame fits in 128 bytes keeps
  its slots in the red zone and doesn't adjust `%rsp`. Values in the red
  zone never survive a call, so only leaf functions use it. Kraken's
  `SysV.Call d` with `d ≥ 128` expresses the reservation.
- **Over-aligned slots** (alignment above 16) force a frame pointer and an
  explicit realignment of `%rsp`.
- **Entry and exit.** `Frame.enter` and `Frame.leave` establish and tear
  down the frame, and save and restore callee-saved registers.
  - `SysV.Call` describes the state just after `call`, and `SysV.Ret` the
    state just after `ret`. Define an intermediate *frame invariant* that
    holds between the prologue and the epilogue. State the
    prologue/body/epilogue composition theorem against it.
  - The `.cfi_*` directives are generated from the same frame description,
    so there is a single source of truth.
- **Dynamic area.**
  - `Frame.mark` saves `%rsp` to a slot. `Frame.dynAlloc size align`
    allocates. `Frame.release mark` restores the mark. This gives VLAs
    scoped lifetimes, and a loop that allocates a VLA doesn't grow the
    stack on each iteration.
  - `alloca` has function lifetime and is released by `Frame.leave`.
  - A frame pointer is mandatory when a dynamic area is used. The CFA is
    based on `%rbp`. Calls after an allocation stay 16-byte aligned.
  - Large allocations probe each page, for stack-clash protection.
- **Stack protector** (optional). A canary slot is loaded from
  `%fs:0x28`, the glibc x86-64 thread-control-block convention. The
  epilogue checks it and calls `__stack_chk_fail`.

**Calls and varargs**
- **Shared classifier.** `Call.classify` applies the System V argument
  classification to a whole signature, and it is the single classifier
  shared with the compiler core. It handles:
  - INTEGER, SSE and MEMORY classes, including aggregates whose parts
    fall in different classes;
  - register exhaustion with rollback, when an aggregate no longer fits;
  - stack alignment of arguments;
  - the hidden struct-return pointer, passed in `%rdi` and returned in
    `%rax`;
  - the caller's setting of `%al` (an upper bound on the vector registers
    used) for variadic calls.
- **Varargs.** For a variadic function, the classification of the named
  parameters determines:
  - the register save area;
  - the initial `gp_offset` and `fp_offset`;
  - the address of the first unnamed stack argument. Note that seven named
    `long`s and eight named `long`s both fill the six integer argument
    registers, yet the first unnamed stack argument is at a different
    address.

  `Frame.enter` saves the incoming argument registers into the save area
  before any body code runs. `Varargs.start` initialises a `va_list`, and
  each call to it initialises its own cursor independently. A C `va_arg`
  compiled by GCC must work on the result.

**Block operations**
- `Block.copy` and `Block.set` copy or fill a block of memory of known size
  and alignment, between address registers or memory operands, using the
  scratch registers given. Depending on the size, the expansion uses
  unrolled moves or `rep movs`/`stos`.
- The specification states:
  - the readable and writable ranges, and that overlapping ranges are not
    supported for copies;
  - that zero length is allowed;
  - that the direction flag is assumed clear;
  - the implicit `%rsi`/`%rdi`/`%rcx` clobbers;
  - which aliasing between scratch and address registers is allowed. Test
    the accepted aliasing cases explicitly.

**Jump tables**
- `Jump.table` performs an indexed jump through a table of labels. The
  table goes in `.rodata`, or holds relative offsets in PIC mode.
- The contract requires the index to be in bounds and the table to be
  present in the memory image under the resolved layout.
- Under `--cet`, the dispatch uses `notrack jmp`, or every target starts
  with `endbr64`.

**Constant pools**
- `Const.loadFloat` loads a `float`/`double` bit pattern into an `xmm`
  register. It uses `xorps` for +0.0, and otherwise a deduplicated constant
  in `.rodata.cst*`.
- The contract assumes the loader placed the pool's bytes in memory, which
  is an explicit memory-image condition.

**Builtins.** `Builtin` covers these operations:
- `fabs` and `fneg` on `float`/`double`, via constant masks;
- `fmin` and `fmax` with C99 semantics. Specify the NaN, signalling-NaN
  and signed-zero behaviour, which differs from raw `minsd`;
- conversions between `uint64` and `double`/`float` in both directions,
  handling values ≥ 2^63 correctly;
- conversions between `uint32` and `double`/`float`;
- `bswap16`, and `clz`/`ctz` with a defined result at zero (the operand
  width);
- `trap`.

**Select.** `Select` is a conditional move between general-purpose
registers, or between `xmm` registers.

**Atomics.** Kraken's semantics is sequential, so a locked instruction has
the same meaning as its unlocked form. `docs/ASM.md` states this
limitation; a concurrency model such as x86-TSO is out of scope. The
building blocks implement the C11 memory orders on x86-64:
- loads are plain `mov`;
- release stores are plain `mov`, and sequentially consistent stores use
  `xchg`;
- read-modify-write operations use `lock`-prefixed instructions, with a
  `cmpxchg` loop for operations x86 has no single instruction for;
- compare-exchange reports success and updates the expected value;
- sequentially consistent fences use `mfence`, and the other fences emit
  nothing;
- sizes above 8 bytes, or 16 bytes without `CX16`, become calls to the
  `libatomic` entry points.

Each block's sequential contract is proved. The correctness of the
memory-order mapping across threads is tested, not proved.

**Thread-local access.** `Tls.address` computes the address of a
thread-local symbol. The model is chosen from the code model and the
symbol's binding and preemptibility:
- **local-exec** (`%fs:sym@tpoff`), for non-preemptible definitions in
  executables, including PIE;
- **initial-exec**, for executables referencing external TLS. It loads the
  thread-pointer *offset* from the GOT (`sym@gottpoff(%rip)`) and adds the
  `%fs` base. Shared libraries may use it only with an explicit opt-in
  flag, because it needs static TLS space;
- **general-dynamic and local-dynamic**, in shared libraries. These call
  `__tls_get_addr`, with the instruction padding the ABI prescribes for
  linker relaxation.

**JSON macro requests.** For non-Lean backends, the JSON program format may
contain named requests such as `{"block": "copy", ...}`. The decoder
resolves each request by calling the building block, and the request
appears nowhere in the Lean program type.

## Inline assembly blocks

A C compiler's inline assembly reaches this library as an `InlineAsm`
item. It holds the template, with operands already substituted by the
compiler as registers, memory operands or immediates, together with the
declared clobbers:
- **Parsing and checking.** Parse the substituted text with Kraken's
  parser into real instructions. If the text is outside Kraken's syntax,
  reject the block with a diagnostic; never pass text through unchecked.
  The parsed instructions then go through the same checker and encoder as
  everything else.
- **Contract.** The block carries a *trusted* contract: which registers,
  flags and memory it may read and write, taken from its declared
  operands and clobbers. Provide a checked test that the parsed
  instructions' syntactic footprint lies within the declared clobbers.
  This is not a proof of the block's behaviour; the compiler core's
  theorem treats the block as an external event.
- **Excluded passes.** The peephole pass and CFI generation treat the
  block as opaque. The block must not change `%rsp`, and the check above
  enforces this.

## Encoder and checker

- **Encoder.** `Encode : Arch.Instr → Except EncodeError Fragment` is
  written from the SDM's opcode tables: legacy prefixes, REX, opcode, ModRM,
  SIB, displacement and immediate.
  - A fragment is bytes with placeholder fields, plus fixup records
    (offset, width, relocation kind, symbol, addend).
  - Branch sizes (short or near) are chosen by a layout fixpoint.
- **Checker.** A form is accepted exactly when `Encode` succeeds and its CPU
  features are enabled. This replaces any hand-written list of encodable
  forms. Examples of forms that must be rejected: `%ah` with a REX prefix,
  `%rsp` as an index, and `%sil` without REX.
- **Decoder.** `Decode` maps bytes at a given PC to a normalised, resolved
  instruction and its length. Prove that `Decode` inverts `Encode` on
  normalised, resolved instructions. Symbols, expressions and alias
  spellings can't be recovered from bytes, so the inverse is stated after
  normalisation.
- **Independent check.** An encoder and decoder that agree with each other
  can still share a wrong opcode. CI therefore also compares the encoder
  with GNU `as` (see *Testing*).
- **Phase-safe API.**
  - `check : Target → Program → Except (Array Error) CheckedProgram`;
  - `print : CheckedProgram → String`;
  - `encodeObject : CheckedProgram → Except Error ByteArray`, once
    direct ELF output exists.

  Decoded JSON goes through the same `check` entry point.

## Peephole optimisation

`Peephole : CheckedProgram → CheckedProgram` is optional (`--peephole`) and
runs after the building blocks. It is proved to refine its input with
respect to an explicit *observation relation*:
- what the relation compares: the final register and memory state at each
  function exit and at each call, the sequence of external calls, and
  memory;
- what it ignores: registers and flags that a checked liveness analysis
  shows to be dead;
- how it treats code addresses: as abstract labels. The pass refuses to
  change any code whose numeric address escapes, for example through a
  jump-table entry or a data word that refers to an instruction address
  other than a label.

The flag liveness analysis is checked rather than trusted, and it tracks
every flag individually, AF and PF included. Initial rules, each with its
exact side condition:
- `mov $0, r` becomes `xor r, r`, when all flags are dead;
- `cmp $0, r` becomes `test r, r`, when AF is dead. The two differ only on
  AF;
- an `add` or `sub` by ±1 becomes `inc`/`dec`, when CF is dead (and only
  under a size-optimisation flag);
- three-operand and scaled adds become `lea`, when the flags the `add`
  would have written are dead (`lea` writes none);
- redundant `mov r, r` is deleted, and so is a `movl r32, r32`
  zero-extension of a register already known to be zero-extended;
- a `jmp` to the immediately following label is deleted;
- a `jcc` over a `jmp` becomes the inverted `jcc`.

## Link model

Kraken already resolves labels and label differences, and models symbolic
data words. Extend this, in the Kraken fork or as a wrapper here, into a
*link model*:
- a symbol table recording each symbol's binding, visibility, whether it
  is defined here, whether it is preemptible, and its address;
- a GOT, as a memory region whose slots hold resolved symbol addresses;
- PLT calls, as calls to the resolved target. An interposed definition
  takes precedence over the local one, as the ELF preemption rules say;
- the meaning of every relocation kind used, as `S + A − P` arithmetic and
  its variants, with a range condition for each 32-bit field;
- TLS blocks, the thread pointer, and the module and offset pairs used by
  `__tls_get_addr`;
- explicit loader assumptions: the image is mapped as laid out, and the
  GOT is filled before code runs.

Prove these with it:
- **Lowering.** For every reference kind, the code emitted for non-PIC,
  PIE and PIC computes the same address under the link model. The same
  holds for the TLS access sequences.
- **Range.** The checker's code-model rules imply that every relocation is
  representable. For example, there are no `32S` absolute references in
  PIE or PIC. Each PC-relative `S + A − P` fits in 32 bits under the
  small-model assumption that all symbols lie within ±2 GiB.

## Outputs and interface

- **Library API.** The building blocks, `check`, `print`, `Peephole` and
  `encodeObject`, plus a convenience function `emit` that runs the whole
  pipeline.
- **JSON.** A versioned JSON encoding of `Program`, with a JSON Schema
  checked into the repository.
  - Unknown versions are refused.
  - Fixtures are validated against the schema *and* decoded by the Lean
    decoder. The schema alone can't check symbol resolution or operand
    legality.
  - Encoding and decoding round-trip.
- **Determinism.** The same program produces byte-identical output,
  including constant-pool labels and their deduplication order.
- **CLI:** `lean-x86asm input.json -o out.s [--pic|--pie] [--features=...]
  [--cet] [--stack-protector] [--peephole] [--emit=asm|obj]`.
- **Direct ELF output** (`--emit=obj`). It writes an ELF relocatable object
  directly:
  - the sections and the symbol table;
  - `.rela.*` from the encoder's fixups, with branch sizing;
  - `.eh_frame` from the CFI;
  - `.debug_line` from `.loc`.

  `as` stays the default until the object path passes every harness.

## Working with Kraken

- **Never act on the upstream repository.** Agents do not open PRs,
  issues or comments on `AeneasVerif/kraken`, and do not push to it. Only
  the human maintainer of this project does.
- **Work on a fork.** Every change to Kraken goes on a fork
  (`kim-em/kraken`, created if missing). Each change is a small topic
  branch rebased on upstream `main`, one instruction family or
  machine-state extension each. Each covers AST, parser, printer and
  semantics, with Kraken's fuzzing and tests, and follows its
  `GUIDELINES.md` and `CONTRIBUTING.md`, including double-checking
  semantics against the SDM. The extensions are:
  - missing instructions and the `lock` prefix;
  - segment overrides and `fs_base`;
  - if Kraken wants them, the encoder and the link model.

  Merge the topic branches into the fork's integration branch, which this
  repository pins. Never carry a semantics change only in this
  repository.
- **Offer PRs to the human at the right moments.** When a topic branch is
  complete, the agent stops and offers it to the human as a proposed
  upstream PR. A branch is complete when it is self-contained and passes
  Kraken's CI on the fork, and its semantics has been double-checked
  against the SDM. The offer gives:
  - the branch;
  - a proposed title and description, including the disclosure of
    automatically generated content that Kraken's `CONTRIBUTING.md`
    requires;
  - what the change unblocks here.

  Batch offers where that is natural. Don't offer half-finished work.
  The agent then keeps working from the fork, whatever the human
  decides.
- **Track everything in `docs/KRAKEN.md`.** Record each fork change: its
  branch, its status (on the fork, offered, opened upstream by the human,
  or merged), and any upstream review feedback the human relays. Rebase
  the fork on upstream regularly. When upstream review changes a merged
  design, follow upstream.
- **Program structure.** Kraken does not model sections, symbol
  attributes, relocations or code models. Define these here, as a wrapper
  around Kraken's `Program` and `Layout`. If Kraken later gains an
  equivalent, switch over to it.

## Proofs

Required:
- **Building blocks.** Each one meets its contract (see *Verified building
  blocks*):
  - the frame layout properties, and the prologue/body/epilogue
    composition through the frame invariant, refining `SysV.Call` and
    `SysV.Ret`;
  - the dynamic area: static slots addressed from `%rbp` are unaffected
    by allocation, and a release restores the mark;
  - `Varargs.start` produces a `va_list` that matches the classification
    of the named parameters;
  - `Block.copy` and `Block.set` are correct for every size and
    alignment;
  - `Select` and every `Builtin` compute the specified function;
  - `Const.loadFloat` loads the specified bits;
  - `Jump.table` jumps to the indexed label, in both absolute and relative
    form;
  - the sequential contract of every atomic block.
- **Encoder.** `Decode` inverts `Encode`. The checker accepts a form
  exactly when encoding succeeds and the form's features are enabled.
- **Link model.** The lowering and range theorems (see *Link model*),
  including those for the TLS sequences.
- **Peephole.** Every rule refines its input under the observation
  relation.

**Proof feasibility first.** Before committing to the schedule, prove three
results against the pinned Kraken, using its `kstep` examples:
- a prologue, body and epilogue composition;
- a constant-pool load;
- a relative jump-table dispatch.

ELF loading and CFI correctness don't follow from a machine-state triple,
so they are covered by the link model's loader assumptions and by tests.
Where a proof needs Kraken features that don't exist yet, add them on the
Kraken fork first.

**Floating point.** Kraken's scalar SSE semantics, added on the fork,
must be defined using `github.com/kim-em/lean-x86-float`. That library
depends only on Lean core and `Std`, and gives bit-exact SSE results,
including NaN payloads. It also proves the theorems the builtin proofs
need, such as the unsigned-conversion sequences. When offering the first SSE
branch to the human as an upstream PR, propose this dependency in the PR
description. If the Kraken maintainers would rather not take it, write the semantics their way and prove it equal to `lean-x86-float`'s
definitions here. Kraken has no MXCSR state. Every floating-point theorem
assumes the default environment (round to nearest even, exceptions masked,
no DAZ or FTZ), and `docs/ASM.md` says so.

## Integration with the compiler core

- **Early end-to-end check.** As soon as the compiler core's skeleton
  exists, and as a gate on finishing milestone 2, put one program through
  the actual compiler core and this library: two translation
  units, an external call and initialised data. Settle who carries symbol
  names, fresh identifiers, definition and visibility facts, sections and
  target options across the interface. The adapter lives on the core's
  side, and this library's public types stay independent of the core.
- **Shared contracts.** The core and this library share one argument
  classifier and one frame-layout contract.
- **Acceptance test.** Generate a function signature with:
  - an aggregate whose parts fall in different classes;
  - a hidden struct-return pointer;
  - an argument spilled to the stack.

  Compile calls with it in both directions: generated code calling GCC,
  and GCC calling generated code. Cover a variadic version driven by the
  same classifier. Check:
  - the `%al` setting;
  - the entry-time register saves;
  - every argument and return value;
  - the unwind rows at intermediate instruction addresses.

## Testing

Everything below runs in CI. Test programs written for this repository go
under `tests/` (Apache-2.0).

1. **Encoding oracle.**
   - **Instances.** For every instruction and every operand form it
     supports, generate instances: exhaustively for registers, and
     randomly for immediates and displacements, including boundary
     values.
   - **Text path.** Print the instances and assemble them with `as
     --fatal-warnings`. Disassemble with `objdump -dr` and read the
     relocations with `readelf -r`. The decoded instructions, branch
     targets and relocations must equal the originals, after documented
     alias normalisation.
   - **Bytes.** The encoder's bytes and fixups must equal `as`'s output,
     modulo documented alternative encodings (for example `disp8` versus
     `disp32`, or `89 /r` versus `8b /r`). Where the encodings differ, the
     two must decode to the same instruction.
   - **Rejection, three ways.** Test genuinely unencodable forms, forms
     that need a disabled feature, and unsupported forms separately.
     Assert that `as` rejects a sample of the first kind only, since it
     accepts the other two.
2. **Data oracle.** Assemble random data sections. Compare, per symbol:
   - its extent and defined bytes, using `objdump -s`;
   - its normalised relocation target and addend, using `objdump -r`;
   - its attributes, using `readelf -s`.

   Handle `.bss`, `.tbss`, common and undefined symbols explicitly.
3. **ABI harnesses.** These are executable tests linked with C code
   compiled by GCC.
   - **Frames.** Generate functions with random frame descriptions,
     callee-saved sets, red-zone leaves, over-aligned slots and calls back
     into C. A C harness checks that:
     - callee-saved registers survive;
     - the stack is aligned at each call;
     - `_Unwind_Backtrace` unwinds through every frame.

     Separately, compare the unwind rows from `readelf
     --debug-dump=frames-interp` with the frame description, at every
     instruction address. gdb is optional in CI.
   - **Calls and varargs.** Run the acceptance test from *Integration with
     the compiler core* on random signatures, in both directions. A
     generated variadic function passes its `va_list` to a C function
     that reads a random mix of `int`, `long`, `double`, pointer and
     aggregate arguments, with repeated `va_start` and with `va_copy`.
     Every value must come through correctly.
   - **Block copy and set.** All sizes 0–512 and alignments 1–16, with
     canary bytes around non-overlapping buffers. Include the permitted
     aliasing between scratch and address registers.
   - **Builtins.** Compare each builtin with the C library or the GCC
     result on edge values and on random values:
     - edge values include NaNs (quiet and signalling), ±0 and
       infinities;
     - for the 2^63 boundary, use the floats adjacent to 2^63 rather than
       2^63 ± 1, which both round to 2^63;
     - test `clz`/`ctz` at zero against the defined result, since GCC's
       builtins are undefined there;
     - compare float-to-integer conversions only for in-range inputs.
   - **Jump tables:** dense switches executed in all three code models,
     with and without `--cet`.
   - **PIC.**
     - Build a shared library with exported functions and data, plus
       external references. Load it from both `-fPIE` and `-fno-pie`
       executables.
     - Interposition: in a two-library test, a second definition of a
       default-visibility symbol wins. Also run a hidden-visibility
       counterpart, in which it does not.
     - Check that `readelf -d` shows no `TEXTREL`.
   - **TLS.** A thread-local counter shared between C and generated code,
     tested:
     - in all three code models;
     - with distinct instances in two threads;
     - from a shared library loaded with `dlopen`.
   - **Atomics.** Multi-threaded counters and compare-exchange loops for
     every operation and memory order, as smoke tests.
   - **Dynamic stack.** VLAs allocated in a loop don't grow the stack.
     `alloca` memory survives until return. Unwinding works through
     dynamic frames, and large allocations probe every page.
   - **Hardening.**
     - `readelf -lW` shows `GNU_STACK` without execute permission.
     - Under `--cet`, `readelf -n` shows the expected property bits, and
       every indirect branch target starts with `endbr64` or is reached
       via `notrack`.
     - A stack-smashing test triggers `__stack_chk_fail`.
4. **Building-block invariants.** A property test that no block touches a
   register or flag outside its declared clobbers, checked by running it
   under Kraken's semantics, and that the CFI matches the frame
   description.
5. **Peephole.** A differential test under Kraken's semantics, on random
   instruction sequences and their optimised versions, compared through the
   observation relation. All harnesses also run with `--peephole` and must
   give identical results.
6. **Printer robustness.** Symbol names with unusual characters, very long
   strings, and every byte value in string data.
7. **Determinism and JSON.** Byte-identical repeat runs, schema fixtures
   (through the Lean decoder too), version refusal, and the round trip.
8. **Direct ELF output.** For every test program, compare the normalised
   object with `as` output, using `readelf` and `objdump`. Link and run
   every harness from the direct object as well, including unwinding.

## Coordination between the four repositories

This project is four repositories, each built by its own agent running
`/goal PLAN.md`, all at the same time:
- `kim-em/lean-x86-float`;
- `kim-em/lean-c-frontend`;
- `kim-em/lean-x86-64-asm`;
- `kim-em/lean-verified-c-compiler`.

This section is identical in all four plans.

**Ownership.**
- Each agent owns only its own repository. Never push to, open PRs
  against, or edit another one. Communicate through `STATUS.md` and
  issues, as described below.
- The `kim-em/kraken` fork belongs to the `lean-x86-64-asm` agent. If
  another repository needs a Kraken change, it asks for it as a request to
  `lean-x86-64-asm`.

**`STATUS.md`.** Each repository keeps `STATUS.md` at its root on `main`,
and updates it in every merged PR. It has these headings:
- `Toolchain`;
- `Milestones complete`, as a list of milestone numbers from its
  `PLAN.md`;
- `Available`: each capability other repositories may depend on, with the
  commit where it first appeared on `main` and a one-line description of
  its interface;
- `Waiting on`: each thing this repository is blocked on, naming the
  repository and the request issue;
- `Notes for consumers`: interface changes and planned breaking changes.

Read another repository's status with
`gh api repos/kim-em/<repo>/contents/STATUS.md -H "Accept: application/vnd.github.raw"`.

**Requests.**
- **Asking.** If you need something from another repository that isn't
  listed under its `Available` heading, open an issue there:
  - title `[from <your-repo>] <what you need>`, with the label
    `cross-repo`;
  - the exact interface you need;
  - which of your milestones it blocks.

  Check first that there isn't already one, and don't open duplicates.
- **Answering.** Read your own open `cross-repo` issues at the start of
  each working session and before opening each PR. Reply to each one
  with the milestone in which you'll provide it, or with a question.
  Prioritise requests that block someone else's current milestone.
- **Closing.** When the capability lands on `main`, close the issue with
  a comment giving the commit, and add the capability to `Available`.

**When something you need isn't ready.**
1. Work on something else in your plan that isn't blocked: a later
   milestone's independent parts, proofs, tests, documentation or
   performance. Record the blocker under `Waiting on`.
2. Don't build a stand-in for another repository's deliverable, unless
   your plan explicitly allows one. Two stand-ins are allowed:
   `lean-c-frontend`'s temporary floating-point module, and
   `lean-verified-c-compiler`'s milestone-1 hand-built AST and
   assembly-text printer.
3. Only if *everything* left in your plan is blocked, wait. Poll the
   dependency's `STATUS.md` and issues every 30 minutes, using your
   harness's facility for waiting on a condition, or a background
   `until …; do sleep 1800; done` loop. Never busy-wait. Resume as soon as
   the dependency is available.
4. If you have been completely blocked for more than 24 hours, say so at
   the top of `STATUS.md`, and keep polling.

**Consuming another repository.**
- Depend on it through Lake, pinned by commit in `lake-manifest.json`,
  never through a local path.
- Move the pin forward in a separate PR, only to commits that are on the
  producer's `main` with green CI.
- When a producer announces a breaking change under `Notes for
  consumers`, adapt to it in that same kind of separate PR.

**Kraken.**
- `lean-x86-64-asm` and `lean-verified-c-compiler` build against the
  `bump/v4.37.0-rc2` branch of `kim-em/kraken`, which the human prepares
  outside this process. If that branch doesn't exist yet or doesn't build,
  treat Kraken as a dependency that isn't ready, as above.
- After that, Kraken is the `lean-x86-64-asm` agent's responsibility (see
  its *Working with Kraken*).

**Expected dependencies.** These are milestone numbers in each
repository's `PLAN.md`. They are approximate: the details go through
requests.

| Consumer milestone | Needs |
|---|---|
| `lean-x86-float`, all | nothing |
| `lean-c-frontend` 1 | nothing |
| `lean-c-frontend` 2 (integration gate) | `lean-verified-c-compiler` 1 |
| `lean-c-frontend` 4 | `lean-x86-float` 6 and 7 (literals, C view). A temporary stand-in is allowed until then |
| `lean-c-frontend` 9, 10 (tests through the core) | `lean-x86-64-asm` 10, 11, and the matching `lean-verified-c-compiler` slices |
| `lean-x86-64-asm` 1 | the Kraken branch |
| `lean-x86-64-asm` 2 (integration gate) | `lean-verified-c-compiler` 1 |
| `lean-x86-64-asm` 3 (SSE instructions) | `lean-x86-float` 3, and 7 for the C view |
| `lean-verified-c-compiler` 1 | nothing (it uses its allowed stand-ins) |
| `lean-verified-c-compiler` 2 | the Kraken branch |
| `lean-verified-c-compiler` 3 | `lean-c-frontend` 5 and 6, and `lean-x86-64-asm` 3–5 |
| `lean-verified-c-compiler` floats slice | `lean-x86-float` 7 |
| `lean-verified-c-compiler` 6 (PIE, PIC) | `lean-x86-64-asm` 4 and 6 |
| `lean-verified-c-compiler` 9 (VLAs, TLS, atomics, inline asm) | `lean-c-frontend` 9, 10 and 13, and `lean-x86-64-asm` 10 and 11 |

`lean-verified-c-compiler` milestone 1 unblocks two integration gates, so
it goes first. `lean-x86-float` milestones 3, 6 and 7 unblock the most
work in other repositories, so they take priority within its plan.

## Milestones

1. **Skeleton and integration.**
   - The Lake project with its Kraken dependency, `LICENSE`, CI with the
     toolchain matrix, and the CLI stub.
   - The indirect-branch `*` fix, on the Kraken fork.
   This milestone doesn't depend on any other repository.
2. **Proof feasibility.** The three Kraken theorems from *Proofs*.
   **Integration gate:** the early end-to-end check through the compiler
   core (see *Integration with the compiler core*).
3. **Instructions and encoding.**
   - The missing instruction families, on the Kraken fork.
   - The encoder, the checker and the encoding oracle.
4. **Program structure.**
   - Sections, symbols, relocations, the code models, the link model and
     ELF hygiene.
   - The data oracle.
5. **Frames and calls.**
   - Declarative frame layout, the red zone, CFI, the shared classifier
     and varargs.
   - The frames and varargs harnesses, and the acceptance test.
6. **Remaining building blocks.**
   - Block operations, jump tables, constant pools, builtins and select.
   - The PIC and interposition harnesses.
7. **Interface.** JSON with its schema, the phase-safe API, debug line
   information, and `docs/ASM.md`.
8. **Proofs** for every building block, the encoder and the link model.
9. **The verified peephole pass.**
10. **Atomics and thread-local storage.** The `lock`, segment override and
    `fs_base` support on the Kraken fork, the building blocks, and their
    harnesses.
11. **Dynamic stack, CET and the stack protector.**
12. **Direct ELF object output.**
13. **AArch64.** An `Arch` instance over `Kraken.AArch64` covering:
    - the AAPCS64 frame, and the AArch64 `va_list` layout, which differs
      from System V;
    - block copies with `ldp`/`stp`, and jump tables built from `adr`
      plus an offset table.

    Kraken's AAPCS64 contract doesn't yet cover SIMD/FP register
    preservation or stack arguments, so add those on the Kraken fork first.

## Definition of done

- Every item in Testing passes in CI on main, and every proof in Proofs is
  complete.
- Every Kraken change is on the fork and listed in `docs/KRAKEN.md` with
  its status. Every complete change has been offered to the human. If
  everything has been merged upstream, the pin is an upstream commit.
- `docs/ASM.md` fully specifies every type, every instruction form
  accepted, every building block's contract, the observation relation and
  the link model's assumptions. `README.md` explains how to build, run and
  test.
- No `sorry`, `axiom`, `@[extern]` or `@[implemented_by]` in this
  repository or in any theorem's dependencies, apart from the `IO`
  primitives from core.

## Non-goals

- A separate instruction semantics: Kraken's is the semantics.
- Vector (packed SIMD) code generation, AVX, x87 and `long double`.
  Packed instructions appear only as the scalar helpers listed above.
- A concurrency model. Atomics are proved sequentially and tested across
  threads.
- Register allocation, which belongs in the compiler core.
