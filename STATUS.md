# STATUS

## Toolchain

`leanprover/lean4:v4.37.0-rc2`

## Milestones complete

- 1 (skeleton, CI, CLI stub, Kraken dependency, the indirect-branch `*` fix on the fork)

## Available

- **Milestone 9: the verified peephole pass** (branch `m9-peephole`; `docs/ASM.md`, "The
  peephole pass"; Kraken gaps: `docs/KRAKEN.md`, "Kraken gaps found by milestone 9"):
  - **The pass:** `LeanX86Asm.peephole : CheckedProgram → (cfg := {}) → CheckedProgram`
    (`--peephole`; `emit … (peephole := true)`): every code chunk (Kraken directives, `.loc`
    and `.cfi` between `.align` items), through `Peephole.optimise`, then `check` again; the
    input unchanged when the program is refused (`peepholeEscapes`) or the result fails `check`. `Config.abiFlags`
    (default on) and `Config.size` (default off: `add`/`sub $±1` to `inc`/`dec`).
  - **Refusals (fail closed):** a code label may be referred to only as a direct `jmp`/`jcc`/
    `call` target with no addend. Any other reference to a code label (`lea`, `$l`, a memory
    operand, so a read of code bytes, `@GOTPCREL`, any data word: absolute, PC-relative, a
    jump-table entry, a label difference; an addend or other arithmetic; aliases included), `.`
    outside a branch, a literal `%rip` displacement, a numeric branch, or opaque bytes in code
    (data, `.zero`) refuse the **whole program**. Programs with jump tables or address-taken code
    are left unchanged. So are, where cheap to tell, computed addresses that may be in code: an
    absolute memory operand with no label, and an offset from a data label (or `.` in data)
    that may leave its section fragment, and a distance whose ends are not both in one data
    section.
  - **Preconditions** (assumed, not checked; not decidable in general; the refusals are a best
    effort): the program never reads its own code bytes and never observes any address as a
    number except the difference of two addresses in the same data section (code addresses,
    return addresses read from the stack, cross-section distances and absolute values excluded,
    symbolic or computed; a code address may only be passed back to a branch or call); every
    `ret` returns to the instruction after the `call` that pushed its return address; every code
    address from outside the program is the address of one of its labels (all kept by the pass;
    not, say, a linker-defined `g+3`); and any alignment relied on for data is declared with
    `.align` in its section. Kraken's model keeps data memory apart from the program, so
    `simulation` says nothing about such reads. `simulation` follows only the direct `jmp`/`jcc`
    within a chunk (other branches and calls are stops) and requires equal registers, so it
    cannot relate states whose pointer values differ; that a code pointer used only as a branch
    target reaches the corresponding code is argued informally.
  - **Flags at calls and returns** (`abiFlags`): dead only at a `call` of a global function or
    of a symbol defined elsewhere, and at a `ret` of a global function (global or weak symbol of
    type `function`) that is entered only at its entry by a `call` and that nothing falls into
    (an exported label just before it counts as an entry);
    calls of local labels and returns of local helpers keep every flag live, and with any
    indirect `jmp` or `call`, or a `ret` that may return to a pushed value, in the program every
    `ret` keeps them.
  - **The rules**, all enabled and all proved (`rewrite_sound`): `mov $0` → `xorl` (every flag
    dead), `cmp $0` → `test` (AF dead), `add`/`sub $1` → `inc`/`dec` (size; CF dead),
    `add`/`sub $-1` → `dec`/`inc` (size; CF **and AF** dead: they differ on AF, so PLAN's "CF
    dead" is not enough), `mov; add` and `mov; add $k` and `shl $1..3; add` → `lea`, in 64 and
    in 32 bits (`leal` with 64-bit base and index; every flag dead), `movq %r, %r` deleted,
    `movl %r32, %r32` after a 32-bit write of `%r32` deleted, `jmp` to the next label deleted,
    `jcc l₁; jmp l₂; l₁:` → `j¬cc l₂`.
  - **Liveness:** per flag (AF and PF included), computed by an untrusted fixed point and
    *checked* (`Plan.ok`, `Plan.ok_valid`, which also refuses a label defined twice); every stop
    observes every flag, except the calls and returns above.
  - **Proved:** `Peephole.simulation`: for any layouts of a chunk and of its output, from the
    start of a block with states that agree on the registers and the live flags (memories
    arbitrary, so each layout's own return address on the stack), every run of the output
    reaches a block where the original has a matching run (Kraken steps), neither memory has
    changed, and either both are at the same exit with states agreeing on everything observed
    there, or the original took at least one step and the states are related again. No
    termination of the original is assumed; iterated, it matches every run of the output, up
    to the next exit, with one of the original. `Peephole.refines` (and `refines_label`) is the
    Eventually-to-Eventually form from the same state. `optimise_spec`, `optimiseChunk_spec`,
    `peephole_target`, `peephole_program` connect them to the program-level pass. **Not
    proved:** executing the stops (`call`, `ret`, memory accesses), so the composition of
    segments across stops into a whole-function statement (it needs a Kraken lemma that an
    instruction's semantics depends on its address only through `.`, labels and `%rip`, and a
    memory relation for return addresses: `docs/ASM.md`, "The observation relation"); code
    addresses in registers (registers must be equal); the refusal analysis is syntactic.
  - **Tests:** `tests/PeepholeTests.lean` (`lake test`): the rules and their refusals, the
    whole-program refusals (Codex's counterexamples among them) and the flags at calls and
    returns; the differential test under Kraken
    semantics, 6000 random functions in four configurations, states compared at every stop by
    stop site (the plan's block mapping). Every program harness and the JSON/CLI test again
    through the checked entry point `peephole` (CI step "Harnesses with --peephole";
    `LXA_PEEPHOLE=1`, `noabi` for the blocks harness, whose contract keeps the flags across a
    call of a global function); the jump harness's CET helper sample must be changed by
    `peephole`, catching a silent no-op, and is linked (CET, every code model) and run.
  - **Not done:** rewriting `movl %r32, %r32` after anything but the previous instruction;
    windows across `.loc`/`.cfi` (refused by design); optimising any program with a jump table or
    address-taken code (the whole program is refused, by design).
- **Milestone 11: dynamic stack, CET and the stack protector** (branch `m11-hardening`;
  `docs/FRAMES.md`, `docs/ASM.md` "Hardening", "The dynamic area", "The stack protector";
  Kraken gaps: `docs/KRAKEN.md`, "Kraken gaps found by milestone 11"):
  - **Dynamic area:** `Frame.dynAlloc` (register or constant size, alignment up to `2^30`,
    `%r11` scratch, the word below `%rsp` read first and every page probed, `ud2` on a size
    that would wrap), `Frame.alloca`, `Frame.mark`/`release`; a dynamic frame forces the frame
    pointer. **Proved:** `dynAllocProg_spec` (the probe loop by induction; memory in the
    reservation untouched), `dynBlock_le`/`dynBlock_aligned`/`dynTarget_aligned`,
    `mark_dynAlloc_release` (release restores the mark), `FrameInvD.dynAllocProg` (static
    slots from `%rbp` and their contents unaffected), `leave_dyn_spec` and
    `function_correct_dyn` (prologue, any `FrameInvD`-preserving body, epilogue from `%rbp`,
    `ret`: `SysV.Call` to `SysV.Ret`), for a slot area of any size (`probedAlloc_spec`).
    `enter_spec_gen` covers dynamic configurations of any size.
  - **Stack protector:** `FrameConfig.stackProtector` (canary above every slot, below the
    saves: `canary_between`), canary store and check from `%fs:0x28`,
    `Frame.protectedEpilogue`, `Frame.functionWith` with the `__stack_chk_fail` path (PLT in
    PIC). **Proved:** `canaryStore_spec`, `canaryCheckProg_rbp`/`_rsp` (`ZF` iff intact),
    `canaryCheck_contract` (intact: falls through; overwritten: reaches the failure call),
    and `function_correct_dyn_sp` (a protected dynamic frame with the store, check and
    failure path in the program: intact returns with `SysV.Ret`, overwritten reaches `fail`).
    `--stack-protector` / `Target.stackProtector`: `check` requires the canary check before
    every `ret` (`Hardening.protectorIssues`, `CheckedProgram.stackProtected`).
  - **CET:** `endbr64` at function entry (`FnOptions.endbr`, `Target.fnOptions`); the
    shadow-stack checker `Hardening.shstkIssues` (abstract interpretation of `%rsp` with a
    fixed point at labels), and the SHSTK note bit exactly when every function passes.
  - **Tests:** `tests/HardeningTests.lean` and `tests/BlockInvariantsTests.lean` (block
    clobbers, footprints and results from random states, CFI rows) in `lake test`; the frames
    harness with protected frames, `endbr64` and constant sizes; `tests/dynstack/run.sh`
    (VLA loops, `alloca`, unwinding, guard pages, three code models; nightly `long`);
    `tests/hardening/run.sh` (`GNU_STACK`, note bits and their AND at link, IBT targets,
    stack smashing through glibc's and a replacement `__stack_chk_fail`).
  - **Deferred:** the protector composition for static frames (`function_correct`; only the
    dynamic one is proved); the overflow (`ud2`) path of `dynAlloc` is excluded by the contract's
    side conditions rather than proved to trap; `Verified` wrappers for the dynamic blocks;
    the hardening checkers have no correctness theorems (tested only); realignment, the static
    theorems for frames of a page or more and the CFI remain unverified (harness only).
  - **Review fixes (after 24f87c2):** the SHSTK checker is conservative by design, and every
    rule is listed in `docs/ASM.md` "Hardening". The protector check needs the saved canary
    and the full load-and-compare. Indirect jumps are allowed only as a tail call at entry
    depth or as a validated table dispatch. Local non-entry calls and call/pop turn SHSTK
    off. A fall-through into an entry needs the entry state. The checker covers every store
    and treats a store at unknown depth as a possible hit. Unknown bytes or words in code
    turn SHSTK off. `dynAlloc` with a zero distance touches nothing. `Frame.alloca` needs
    `FrameConfig.alloca`, which refuses mark and release. The protected composition
    `function_correct_dyn_sp` is proved. Fixture failures now fail `HardeningTests`.
  - **Review fixes, round 2 (after c1aebe9):** the SHSTK checker is smaller and more
    conservative, and `docs/ASM.md` "Hardening" lists every form that turns SHSTK off.
    - Indirect calls and indirect jumps are refused, except `Jump.tableChecked`'s exact
      dispatch with its bounds check. The table must be defined once in `.rodata`. The
      taken-address analysis is gone, and the table index is built in one pass.
    - A call forgets every mark, so a `Frame.release` after a call turns SHSTK off; the
      frames harness expects that.
    - `pop` to memory, register-offset bit-string stores and stores at a narrow address
      size are refused.
    - A `lea` that may point into the return-address slot is refused, and so is a copy of
      `%rsp` while it may point at the slot.
    - Code sections are scanned as concatenated entries.
    - Opaque bytes forget the protector facts.
    - A local `__stack_chk_fail` is an ordinary function.
    - `movss` and `movsd` stores count as 4 and 8 bytes.
    - The protector scan keeps marks across calls, trusting callees with their own
      arguments.
    - `function_correct_dyn_sp` keeps the canary-dependent outcome (with
      `function_correct_dyn_sp_intact`).
    - A deterministic zero-distance `dynAlloc` test runs with nothing readable below
      `%rsp`.
    - The hardening harness's function-pointer call `h_frame` moved to the IBT-only objects.
  - **Review fixes, round 3 (after fb5e3a4):**
    - A taken address of a local code label, or into a function, turns SHSTK off. So does a
      reference to a jump table other than by its recognised dispatches.
    - Unmodelled stores forget the canary and marks.
    - Reached opaque bytes are a protector error and reset the stack state.
    - `codeGroups` is a single pass.
    - Tables split across `.rodata` entries are documented as unrecognised.
    - The local `__stack_chk_fail` fixtures have valid symbol tables and are checked through
      `emit`.
  - **Review fixes, round 4 (after f645959):**
    - Every indirect jump turns SHSTK off, `Jump.tableChecked`'s dispatch included, so code
      with switch tables gets no SHSTK. The table machinery is now used only by the protector
      scan, which follows the dispatch into its cases.
    - Code addresses: the only accepted non-branch references to a code label are
      `leaq f(%rip)`, `movq $f`/`movl $f` (non-PIC) and `.quad f`, with addend 0 and `f` a
      function entry. They are classified by the whole operand.
    - Reachability is tracked apart from the stack state. Lost stack facts on a reachable path
      are a protector error, and a lost fall-through is not joined away at a label.
    - Marks come only from 64-bit-address-size stores with base `%rsp` or the frame pointer
      and no index. A write of `%rsp` at a narrow address size is refused.
    - `codeGroups` gathers section indices and flattens each group once.
    - The hardening harness's switches moved to the IBT-only objects. Their IBT check runs on
      the linked incompatible outputs.
  - **Review fixes, round 5 (after 4b8f7e3):**
    - The protector accepts an unrecognised reachable indirect jump only as a tail call at
      the entry depth after the canary check; otherwise it reports an error at the jump.
    - The state-independent SHSTK refusals are a syntactic pass over every instruction of every
      code section, reached or not: indirect jumps and calls, unnamed or local-label call
      targets, and unmodelled stores.
    - The invalid-dispatch tests assert the diagnostic at the dispatch. Disabling the
      protector error for lost edges fails 17 tests.
  - **Review fixes, round 6 (after 6a75144):**
    - The tail-jump exception is gone. Every reachable indirect jump, or relative jump to an
      unnamed address, that is not a recognised dispatch is a protector error at the jump,
      also after lost stack facts.
    - `stos` and `movs` at a 32- or 16-bit address size, with `rep` or not, are syntactic
      SHSTK refusals.
    - An unnamed relative jump gives one SHSTK issue. The 32-bit dispatch test asserts the
      error at the jump. Disabling the lost-edge or the untracked-jump protector error fails
      7 and 13 tests.
  - **Review fixes, round 7 (after 02a5f7e):**
    - The documented replacement for an indirect tail call is an ordinary indirect call while
      the frame is live, then the canary check, epilogue and `ret`. A positive protector test
      covers that sequence.
    - A direct branch from a reachable point with lost stack facts makes its local target
      reachable with lost facts. So an indirect jump downstream gets its own jump-site error.
    - A relative jump or call to `label + offset` gives one SHSTK issue, the syntactic one.
  - **Review fixes, round 8 (after 31956f8):**
    - The relative-branch suppression in the code-reference check applies only in code
      sections. Outside them, a branch to `label + offset` is still a code reference.
    - The documented indirect-tail-call replacement lays out its own aligned outgoing
      argument area, clear of the canary.
    - New tests:
      - a lost jump joining an earlier known jump to the same target;
      - a `call label + offset` with its only call-site issue;
      - a branch outside code.

      Mutation-checked: ignoring targets already in `sc.jumps` fails the first; suppressing
      in every section fails the last.

- **Milestone 7: interface** (branch `m7-interface`; `docs/ASM.md`, "JSON", "The phase-safe
  API", "The CLI"):
  - **JSON format, version 1** (`LeanX86Asm.Json.*`): `Program.toJson`/`fromJson` and
    `toJsonString`/`fromJsonString` for `Program x86_64`, every section, symbol, item, CFI
    directive and `.loc`, and every Kraken `Operation`/`AvxOperation` constructor with its
    operands and `ConstExpr` (sym modifiers included). Unknown versions, formats,
    architectures and fields are refused; errors carry the JSON path. JSON Schema
    `schema/program.schema.json` (draft 2020-12).
  - **Proved:** `JsonFmt.fromJson_toJson : Program.fromJson p.toJson = .ok p` for every program
    (and `X64.decInstr_encInstr` for every instruction), at the `Lean.Json` level. The text
    layer (Lean core's JSON printer/parser) is tested on generated programs covering every
    constructor (`tests/JsonTests.lean`, in `lake test`).
  - **Phase-safe API** (`LeanX86Asm.Interface`): `Target` (code model, features, CET and its
    landing pads, initial-exec TLS in PIC, stack protector), `check : Target → Program x86_64 →
    Except (Array Error) CheckedProgram` (structural checker, instruction checker, `jrcxz`
    reach bounded at the largest layout, link checker, CET: code addresses must name their
    label, and landing pads are required at global and weak symbols in code and at every
    address-taken code label), `print`, `emit`, `emitJson`. `CheckedProgram` has a private
    constructor and carries the proof; lemmas `wellFormed`, `checkLink`, `instr_ok`,
    `branchRange`, `landingPads`, `namedCodeAddresses`, `check_ok_iff`.
  - **CLI** `lean-x86asm input.json -o out.s [--pic|--pie] [--features=...] [--cet]
    [--stack-protector] [--peephole] [--emit=asm|obj]`: the whole pipeline; documented exit
    codes 0–5; `--emit=obj` gives "not yet supported" (exit 2; `--peephole` runs the peephole
    pass since milestone 9, `--stack-protector` the protector check since milestone 11). The output is written only after `check` passes, flushed explicitly, every
    write and the flush checked; a failure is exit 5, and the output may then be partial.
  - **Tests:** `tests/json/run.py` (CI): schema validation, with exact numbers, of 11 valid and
    41 invalid fixtures (each invalid one with its expected exit code and error, from the
    schema, the decoder or the checker) and of 30 generated programs; the CLI on 65 fixture
    cases and the checkable generated programs (jump tables and constant pools in every code
    model and CET mode), each run twice and compared byte for byte, assembled with
    `as --fatal-warnings`; `hello.json` linked and run (PIE and non-PIE); the DWARF line table
    of `debug_lines.json` (two `util.c` in different directories) gives every instruction the
    full path, line and column of its `.loc` (`readelf --debug-dump=rawline`); the IBT note
    under `--cet`; exit 5 on `/dev/full` and under a file-size limit (`SIGXFSZ` ignored; under the default disposition the process is killed by `SIGXFSZ`, untested).
    `lake test`: text round
    trip, the nesting limit, exact integers, version refusal, diagnostics, determinism and
    constant-pool label order. `tests/cli-smoke.sh`: exit codes.
- Kraken program types and printer via `import LeanX86Asm.Kraken` (this PR): Kraken's
  `Kraken.X64.Program`/`Directive`/`Instr` and `Kraken.X64.toATT`, from the pinned fork commit
  (`bc1dada04`).
  The structured program type with sections and symbols is below.
- Program layer (branch `m4-program`, milestone 4 in progress), documented in `docs/ASM.md`:
  `LeanX86Asm.Program` (`Program x86_64`: sections of items over Kraken directives, a symbol
  table with binding/visibility/type/definition), `Names` (validity, quoting, `LabelGen` local
  labels), `x86_64 : Arch` (`LeanX86Asm.Program.X86`: rendering hooks, operand-form checks,
  `Item.symModified` for `@GOTPCREL`/TLS data words), `Program.print : Program A →
  PrintOptions → String` (GNU `as` source with `.note.GNU-stack` and the optional CET/IBT note),
  `Program.check : Program A → List CheckError` (structural checks).
- Code models and link model (branch `m4-link`, milestone 4), documented in `docs/ASM.md`:
  `CodeModel.access`/`tlsModel` and the emitters `CodeModel.dataAddr`, `dataLoad`, `call`,
  `funcAddr`, `tlsAddr` (`LeanX86Asm.Program.CodeModel`: direct, PC-relative, GOT, PLT;
  local-exec, initial-exec, general- and local-dynamic TLS), `Program.checkCodeModel` (the
  code-model rules: no direct references to preemptible or undefined weak symbols, no absolute
  references in PIE/PIC code or read-only data, TLS models and relaxable forms, the dynamic TLS
  sequences, `@PLT` only on branches) and `Program.checkLink` (also the emitted relocations);
  `LeanX86Asm.Link.LinkModel` (bindings and interposition including TLS, GOT, PLT entries, TLS
  blocks, the Kraken `SymbolResolver`), the lowering theorems for every destination register
  (`Link.dataAddr_correct`, `dataLoad_correct`, `call_correct`, `funcAddr_correct`,
  `tlsAddr_static_correct`) and the range theorem for emitted relocations
  (`LeanX86Asm.Program.relocs_ok`); the link oracle (`tests/link-oracle.sh`).

- Encoder, decoder and checker (milestone 3 except scalar SSE):
  `LeanX86Asm.Encode.encode : Kraken.X64.Instr → …` (bytes plus fixups),
  `LeanX86Asm.Decode.decode`, `LeanX86Asm.Check.checkInstr`; every integer family including
  `bt`/`bts`/`btr` and `notrack`, the legacy SSE moves and packed operations, and the GOT, PLT
  and TLS relocations (`@GOTPCREL` as `GOTPCREL`/`GOTPCRELX`/`REX_GOTPCRELX` like GNU `as`,
  `@PLT`, `@gottpoff`, `@tlsgd`, `@tlsld`, `@tpoff`, `@dtpoff`); forms and rejection rules in
  `docs/ENCODING.md`.

- **The shared System V argument classifier** (branch `m5-calls`, milestone 5):
  `LeanX86Asm.Call.Types` (`CType` with explicit layout, `Layout.struct`/`Layout.union`; Lean
  core only), `LeanX86Asm.Call.Classify` (`Call.classifyType : CType → List ArgClass`,
  `Call.classify : Signature → List CType → CallLayout` with per-argument registers or stack
  slots, return locations, hidden return pointer, `%al`), `LeanX86Asm.Call.Properties`
  (no register twice, ≤ 6 INTEGER / ≤ 8 SSE, stack slots aligned and disjoint).
  `LeanX86Asm.Call.Varargs`: save-area and `va_list` layout, `Varargs.Start.ofSignature`,
  and the `Varargs.spill` and `Varargs.start` instruction sequences. See `docs/CALLS.md`.

- Frames (milestone 5, `import LeanX86Asm.Frame.Spec` and `LeanX86Asm.Frame.Body`; see `docs/FRAMES.md`):
  - `LeanX86Asm.Verified` provides `Clobbers`, `Fragment` (a program, CFI and clobbers) and
    `Verified G` (a fragment with a pre and post, label-closed, with a `FragmentSpec` at every
    layout). It also has the `seq`/`seqFrame` composition lemmas and
    `FragmentSpec.seq`/`seq_exit`.
  - `FrameConfig` and `Frame.layout` come with the layout theorems: slots are disjoint,
    aligned and inside the frame; calls are 16-aligned; the red zone fits; outgoing arguments
    are at the bottom.
  - `Frame.enter`/`leave`/`epilogue`/`function` emit the code with CFI and stack-clash
    probes (4096-byte pages). `Frame.function` validates the config (`FrameConfig.check`);
    the standalone emitters and `mark`/`release`/`dynAlloc` take a checked config
    (`CheckedFrameConfig`), and the latter validate their arguments; `dynAlloc` traps instead
    of wrapping `%rsp`.
  - `enter_spec`, `leave_spec` and `function_correct` (from `SysV.Call` to `SysV.Ret` for
    any body that keeps `FrameInv`), and the call rule `FrameInv.call_entry`/`of_ret`
    (a call from the body meets the callee's aligned `SysV.Call`), are proved for every
    static config: below a page, no realignment, no dynamic area, any callee-saved set, with
    or without a frame pointer, red zone or not.
  - `function_correct_grun` (`LeanX86Asm.Frame.Body`, with guarded runs from
    `LeanX86Asm.Guarded`): the procedure inside a whole program (with the procedures it
    calls), for any body with a guarded run (`GRun`) from the frame invariant to the frame
    invariant. Calls go through `call_rule`, against the callee's contract in the whole
    program up to its first return, with live slot contents `FrameInvS` carried across;
    direct, register and memory-indirect targets are covered; `BodyPart.ok` rejects targets
    with relocation modifiers (`f@PLT`, `*f@GOTPCREL(%rip)`: the frame rules use the default
    resolver) and relative forms other than `f - after_current_instruction` and integer
    displacements (`normTarget`). Every `call` executed has
    `%rsp ≡ 0 (mod 16)`. `function_correct_calls` is the form for bodies built from
    call-free segments and calls (`PartsSpec`). `LeanX86Asm.Frame.CallExample` proves a
    procedure that spills its argument across a call to a local helper, one that calls
    through `call *(%rax)`, and one that calls on one side of a `je` only.
  - Realignment, probed frames of a page or more and the CFI are unverified (TODO,
    milestone 8) and are tested by the `tests/frames/run.sh` harness. The dynamic area is
    proved in milestone 11 (above).

## Milestone 6: remaining building blocks (branch `m6-blocks`)

Every block is a Lean function returning a `Verified` fragment (label-closed) or a `Linked`
fragment (refers to outside labels: tables, pool entries, case labels), with explicit
clobbers and a Kraken `FragmentSpec`-style contract; each is specified in `docs/ASM.md`,
"Building blocks". Kraken gaps found: `docs/KRAKEN.md`, "Kraken gaps found by milestone 6" (a summary and three sections).

- **Block copy and set** (`import LeanX86Asm.Block.Spec`; see `docs/ASM.md`,
  "Block.copy and Block.set"). `Block.copy : CopyArgs → Except String (Verified CopyGhost)`
  and `Block.set : SetArgs → Except String (Verified SetGhost)` take a known size and
  alignment between `disp(%base)` operands. Below `repThreshold` (default 128) they emit an
  unrolled list of 8/4/2/1-byte moves through a scratch register (`moves`, proved to tile
  `[0, n)` and, without misaligned accesses, to be naturally aligned). From the threshold up
  they emit `rep movsq/movsb` or `rep stosq/stosb`. A set's fill is an immediate byte or a
  register holding the byte replicated eight times. `CopyArgs.spec`/`SetArgs.spec` are proved
  for both forms at every size below 2 GiB: Kraken separation logic with source and
  destination disjoint, DF clear as a precondition, the rest of memory unchanged, and
  `Clobbers.Agree` (scratch only, or `%rsi %rdi %rcx` (+`%rax` for a set); no flags). The
  checked constructors reject register aliasing that breaks the code. Tests: `lake test`
  (`tests/BlockTests.lean`) and the GCC-linked harness `tests/blocks/run.sh` (every size 0 to
  512 at every alignment 1 to 16 against `memcpy`/`memset`, with canaries and register, flag
  and DF checks). 16-byte SSE moves are not used, and overlapping copies are outside the
  contract.
- **Jump tables, the constant pool and linked fragments** (`docs/ASM.md`, "Linked
  fragments", "Jump.table", "Const.loadFloat and the constant pool"):
  - **Proved.**
    - `LeanX86Asm.Linked`: `Linked G`, building blocks that refer to labels outside themselves
      (externs, out-of-line `DataBlock`s, label addresses from a `Resolves` hypothesis, memory
      images as explicit `DataImage` conjuncts), with a contract at every position of every
      unit (`Sub prog W i`), whose assertions see the layout the unit induces on the fragment,
      linked against every symbol resolver; contracts require every encoded displacement to
      fit at the fragment's actual addresses (`RipFits`, `AbsFits`); composition with
      `Verified` fragments both ways at the induced layouts (`Verified.toLinked`,
      `Linked.seqWith`/`seq`, `thenVerified`, `thenLinked`; a `Verified` fragment must be
      `ResolverFree`, `rfl` per directive, and `step1_withResolver_of_free` lifts its runs to
      every resolver). `Link.Runs.thenLinked` chains `Link.Runs` code and a linked fragment in
      one execution (`Link.gotLoad_then_loadFloat`: a GOT load, then a pool load).
    - `Jump.table` (absolute `.quad` table and `jmp *jt(,%idx,8)` for `nonPic`; relative `.long`
      table and `lea`/`movslq`/`lea`/`jmp *%reg` for every code model; CET `off`/`notrack`/
      `endbr`): `Jump.table_jumps`, the next pc is the indexed case label, memory and everything
      outside the clobbers unchanged, for symbolic index and scratch registers and every table
      length, with the `jmp`'s/`lea`'s displacement fitting as a precondition. The
      bounds-checked `Jump.tableChecked` (`cmpq`/`jae` to a default): `Jump.checked_runs`.
      Under `Cet.endbr` the cases are the fragment's `landingPads`, checked by
      `Program.checkLandingPads` (`missingLandingPad`; linear, one index of the labels;
      `lock endbr64` is not a pad; tested positively and negatively in
      `tests/JumpTests.lean` and by the harness).
    - `Const.loadFloat` (`movss`/`movsd .LCPn(%rip)`): `Const.loadFloatAt_loads`, low 32/64 bits
      the pattern, the rest of 127:0 zero, 511:128 and every other register and memory unchanged,
      for every legacy `%xmm` register and every constant, with the pool entry within the
      `movss`/`movsd` displacement's range as a precondition. The pool (`Const.Pool`, mergeable
      `.rodata.cst4`/`.rodata.cst8`): `Pool.intern_intern`, `labelOf?_intern_self`,
      `labelOf?_intern`, `labelOf?_mem_sections`.
  - **Tested only.**
    - The CET properties: Kraken ignores `notrack` and treats `endbr64` as a no-op, so IBT
      cannot be stated. `tests/jump-harness.sh` checks the IBT property note (objects and linked
      outputs), `notrack` on every indirect `jmp`, and that every table entry of the linked
      outputs lands on `endbr64` under `Cet.endbr`.
    - The relative entries and the displacements fitting in 32 bits (`EntriesFit`, `CodeFits`,
      `RipFits` are hypotheses of the contracts; the assembler and linker check them).
    - Differential runs against GCC-compiled C switches (abs: `nonpic`; rel: `nonpic`, `pie`,
      shared library; all CET modes) and bit-exact loads of special and random constants
      against C (all three code models, with and without CET); deduplication by section sizes;
      no `TEXTREL`; the absolute form fails to link with `-z text`.
    - Bits 511:128 being preserved is proved, but not tested (the harness is SSE-only).
    - `Const.zero` (`xorps %xmm, %xmm`; `LeanX86Asm/Const/Zero.lean`): `Const.zero_spec`, bits
      127:0 cleared, 511:128 and everything else (flags included) unchanged, which is
      `FloatConst.Loaded` for +0.0 at either width (`zero_loaded`); a closed, resolver-free
      `Verified` fragment, linked by `Const.zeroLinked` (`Verified.toLinked`).
      `Const.loadFloat` emits it for +0.0 and leaves the pool alone (`loadFloat_zero`;
      -0.0 and everything else are pool loads, `loadFloat_pool`), with one contract for both
      forms (`loadFloat_pre`, `loadFloat_post`, `loadFloat_clobbers`,
      `loadFloat_fallsThrough`). The harness's +0.0 loads run as `xorps` and match C.
  - **Deferred.**
    - Distinct pool indices give distinct labels: not proved (no `Nat.toString` injectivity in
      core); `Program.check` rejects duplicate labels.
    - Proofs of the linked blocks are by hand-stepping, not `kstep` (Kraken cannot step a
      symbolic register or position).
- **Builtins and Select** (`import LeanX86Asm.Builtin.Spec`,
  `LeanX86Asm.Select.Spec`; see `docs/ASM.md`, "Builtins" and "Select"):
  - `Builtin.bswap` (16 bits by `rolw $8`, 32/64 by `bswap`), `Builtin.clz`/`ctz` (by
    `lzcnt`/`tzcnt` under the `lzcnt`/`bmi1` features, else by `bsr`/`bsf` + `cmovz` with a
    scratch register), 16/32/64 bits, defined result `w` at zero; `Builtin.trap` (`ud2`);
    `Select.gpr` (`cmov<cc>`, 16/32/64 bits) and `Select.xmm` (a branch around `movaps`,
    `%xmm0`–`%xmm15`), every condition code.
  - Proved, for any registers, every width and condition code and every layout, as `Verified`
    fragments with explicit clobbers: each computes the specified function (`BitVec.clz`/`ctz`,
    the byte swap, the selected value, with the exact effect on the destination's upper bits)
    and changes nothing outside its clobbers (`bswap_spec`, `clzBsr_spec`, `ctzBsf_spec`,
    `clzLzcnt_spec`, `ctzTzcnt_spec`, `Select.gpr_spec`, `Select.xmm_spec`). `trap`: the step at
    a `ud2` is the `#UD` fault, it has no successor, and the fragment has no fall-through
    contract (`step_ud2`, `ud2_stuck`, `eventually_of_ud2`, `trap_no_fallthrough`); its
    composable contract is terminal (`Builtin.Terminal`, `trapTerminal`, `Verified.seqTerminal`,
    `Terminal.run_in`: the run reaches the `ud2`, where it faults). `clz`/`ctz` reject `%rsp` as
    the baseline scratch register.
  - `Builtin.fabs`/`fneg` (`LeanX86Asm/Builtin/Float.lean`), `float` and `double`: the mask
    built in a scratch GPR (`movl`/`movq` of an immediate, `bswapq` for the 64-bit masks), moved
    to a scratch `%xmm` (`movd`/`movq`) and applied with `andps`/`andpd`/`xorps`/`xorpd`. No
    memory, labels or flags. Proved (`fabs_spec`, `fneg_spec`, for every register choice with
    the vector scratch `≠` the destination): bits 127:0 of the destination become
    `x &&& absMask` or `x ^^^ signMask`; the low lane loses or flips its sign bit
    (`absValue_lane`, `negValue_lane`); bits 511:128 kept; only `tmp`, the scratch and the
    destination change. The checked constructors reject `%rsp` and scratch = destination.
  - `LeanX86Asm.Step`: lemmas stepping register-to-register instructions with symbolic
    registers (including `movd`/`movq` into `%xmm` and the four SSE bitwise forms used), for
    later blocks.
  - Tested by `lake test` and `tests/builtins/run.sh` (GCC-linked: GCC's builtins, C ternaries
    for every condition code, C's `fabsf`/`fabs` and negation on bit patterns including NaNs,
    infinities, zeros and subnormals, `Const.zero`, preserved registers and flags, `SIGILL`).
  - **Deferred** (Kraken gaps; `docs/KRAKEN.md`, "Kraken gaps found by milestone 6 (builtins
    and select)"):
    - `fmin`/`fmax` (C99 NaN and signed-zero handling) and the `uint32`/`uint64` ↔
      `float`/`double` conversions: they need `minss`/`minsd`/`maxss`/`maxsd`,
      `ucomiss`/`ucomisd`, `cvtsi2ss`/`cvtsi2sd`, `cvttss2si`/`cvttsd2si`, scalar
      `addss`/`addsd`/`subsd`/`mulsd`, which are neither in Kraken's AST nor in the encoder and
      printer (milestone 3's outstanding scalar SSE, waiting on kim-em/lean-x86-float#1). So
      not even an unverified sequence can be emitted; they are deferred whole.
- **PIC and interposition harness** (`tests/pic-harness.sh`,
  `docs/ASM.md`, "Code models"): generated `pic` shared libraries (random own data, functions
  and TLS of every binding, visibility and interposer; references to the executable, another
  library, libc's `strlen` and `environ`, and undefined weak symbols) loaded from GCC `-no-pie`
  and `-pie` executables and by `dlopen`, with lazy and eager binding. Every address, load,
  call and TLS access agrees with C; default-visibility symbols are interposed by the
  executable or an earlier library, protected and hidden ones are not; no `TEXTREL`; GOT
  relocations exactly for the preemptible symbols. Tested only (the lowering theorems cover
  the code itself). It found no code-model, checker or printer bug. Protected data cannot be
  copy-relocated into a GCC executable, nor a protected function's address taken by a
  `-no-pie` one: `ld` 2.41 rejects both, and the harness checks that it does.
- **Milestone 6: deferred, in summary.**
  - `fmin`/`fmax` and the unsigned integer ↔ float conversions (no scalar SSE arithmetic,
    compares or conversions in Kraken or the encoder; kim-em/lean-x86-float#1). Not emitted
    at all.
  - The CET properties of `Jump.table` at run time (Kraken does not model IBT): tested only;
    the landing pads' presence is checked (`Program.checkLandingPads`) but not part of the
    contract. The 32-bit fit of relative entries and of the displacements is a hypothesis of
    the contracts (the linker checks it).
  - A syntactic criterion for `ResolverFree` (no `.sym` modifier implies resolver
    independence) is not proved: it needs a case analysis of all of Kraken's instruction
    semantics; `ResolverFree` is proved per directive by `rfl` instead.
  - 16-byte SSE moves in `Block.copy`/`Block.set`; overlapping copies (outside the contract).

## Milestone 3: outstanding

- Scalar SSE arithmetic, comparisons and conversions: their encodings and
  oracle coverage wait on the Kraken semantics (kim-em/lean-x86-float#1). Milestone 3 stays
  open until they land; it lacks nothing else.
- The full encode–resolve–decode inverse (`decodeList` of `f.resolve L pc` is
  `normalise L pc i` for every `i` that `encode` accepts) is not proved; it is tracked for
  milestone 8. `LeanX86Asm/Decode/Proofs.lean` proves `decodeList ∘ encodeNorm` inverse only for
  fixup-free encodings of `jcc`/`jmp`/`call` to constant displacements, the instructions without
  operands, and `push`/`pop` of a register; it doesn't cover `lower`, symbol resolution, or the
  other families, which the round-trip test and the oracle check on generated instances.

## Milestone 4: outstanding

- The general-dynamic and local-dynamic TLS sequences are not proved: Kraken does not execute
  the general-dynamic padding bytes, and local-dynamic needs reasoning across the call to
  `__tls_get_addr` (`Link.TlsGetAddrSpec` states the assumed contract). The link oracle runs
  both.
## Waiting on

- **`lean-verified-c-compiler` milestone 1** (compiler-core skeleton) for the milestone 2
  end-to-end check: kim-em/lean-verified-c-compiler#2.
- **`lean-x86-float` milestone 3** (bit-exact scalar SSE operations) for the SSE semantics
  in milestone 3: kim-em/lean-x86-float#1.

## Notes

- Kraken is pinned to the `integration` branch (`bc1dada04`: `ConstExpr.sym` symbol modifiers,
  the AT&T printer encodability fixes, `leavew`, `bt`/`bts`/`btr`, `notrack`, the legacy SSE
  bitwise operations) of
  `kim-em/kraken`; see `docs/KRAKEN.md`. Program-layer printer gaps still open there: quoting
  (1), operand grouping (2), symbolic unanchored targets (3), modifier placement (5),
  `nopalign` (8); the checker rejects those forms.
- Milestone 2's three feasibility theorems are proved (`LeanX86Asm/Feasibility/`); the
  integration gate waits on kim-em/lean-verified-c-compiler#2.

## Notes for consumers

- **The peephole pass** keeps every observable state at stops, but under the default
  `Config.abiFlags` the status flags at a `call` of a global or external function, and at the
  `ret` of a global function, may change: code that reads flags across such a call (outside the
  System V ABI) must use `abiFlags := false`. Programs with jump tables or address-taken code
  (any reference to a code label other than as a direct branch target), or with data in code,
  are returned unchanged: the whole program, not just the function. **Preconditions:** the
  program must never read its own code bytes and never observe any address as a number, except
  the difference of two addresses in the same data section (code addresses, return addresses
  read from the stack, distances between sections and absolute values are excluded, whether
  symbolic or computed at run time; a code address may only be passed back, opaque, to a
  branch or call), and every `ret` must return to the instruction after the `call` that pushed
  its return address. The pass refuses only, as a best effort, the cases it can tell cheaply
  (an absolute memory operand with no label, an offset that may leave a data label's section
  fragment, a symbolic distance across sections; a `pushq; ret` keeps the flags). Kraken's
  model, which keeps data memory apart from the program, does not cover such reads. Also
  required: every code address passed in from outside names a label of the program (the pass
  keeps every label; a linker-defined `g+3` is not one), and any alignment the program relies
  on for data is declared with `.align` in its section (otherwise, e.g. for `movaps` from
  `.rodata`, it may depend on the code's size). The proof follows only the direct jumps within
  a chunk, treats every other branch and call as a stop, and cannot relate states whose pointer
  values differ: a code pointer whose target moved is covered by an informal argument (used
  only as a branch or call target and naming a label, it reaches the corresponding code), not
  by the theorem.
- `Call.classify` (`LeanX86Asm.Call.Classify`, types in `LeanX86Asm.Call.Types`) is the one
  argument classifier shared with the compiler core: build `CType`s with the front end's
  layout (or `Call.Layout`), call `Call.classify sig unnamedArgs`, and read registers and
  stack offsets (relative to `%rsp` at the `call`) from the `CallLayout`. It matches GCC 12
  and later on the harness's random signatures, including GCC's behaviour where the psABI is
  silent (`docs/CALLS.md`). Those GCC rules that the psABI doesn't determine (one, for
  misaligned later elements of packed arrays, contradicts it), and the constructs found to be
  passed differently by Clang 18, are listed per signature in `CallLayout.gccRules`
  (`gccOnly`), so a consumer can warn or reject.
  Argument promotions are the caller's job; for an unprototyped call set `variadic` so that
  `%al` is set. `Varargs.start` takes `StartOps`, whose checked constructor rejects a scratch
  register aliasing the `va_list` or save-area base.

- The milestone-5 acceptance test's unwind part (intermediate CFI rows of the variadic
  functions) is not covered yet. Both the classifier and the frame emitter are now on this
  branch; wiring the frame emitter into the calls harness is still to do.

- **Targeting the library from another language**: write the JSON format (`docs/ASM.md`,
  "JSON"; `schema/program.schema.json`; `tests/json/valid/hello.json` is a complete example)
  and run `lean-x86asm input.json -o out.s` with the target's flags; exit code 4 lists every
  checker error with its JSON path. From Lean, call `LeanX86Asm.check`/`print` (or `emit`)
  with a `Target`. Integers in the JSON are exact: do not round 64-bit values through
  doubles.
- Under `--cet` the checker requires `endbr64` at every global or weak symbol defined in code
  and at every code label whose address is taken (data words, `lea`, ...), since it cannot
  tell which of them tracked indirect branches reach: jump-table cases need `endbr64` even
  under a `notrack` dispatch, so use `Jump.Cet.endbr` tables with `--cet` (`Cet.notrack`
  tables pass without `--cet`). `Target.landingPads` adds labels; nothing removes them.
  Code addresses must name their label under `--cet`: no literal `%rip` displacements, no
  `label + k` into code, no tracked branch through a numeric address. A relative jump-table
  word `l - L` is **assumed** to be dispatched as `L + word` (unchecked for JSON input;
  `Jump.table` satisfies it, `Jump.table_jumps`), and `l - .` needs a label right before it
  too. Destinations loaded from run-time state (a `%fs:`/`%gs:` callback slot, a stored
  function pointer) are not covered: `namedCodeAddresses` is a syntactic property only.
- `jrcxz` reaches only -128..127 bytes; `check` refuses one whose target may be farther at the
  largest layout (15 bytes per instruction in between, full alignment padding) or is in another entry of
  the same section.
- Operand-size immediates must be signed or unsigned values of the operand width
  (`[-2^(w-1), 2^w)`); GNU `as`'s silently truncated negated forms (`addl $-4294967295`) are
  refused, since `as` encodes them longer than their value needs.
- On CLI exit 5 the output file may be truncated or partly written: do not use it.
- `--stack-protector` does not add protection: it makes `check` require the canary check
  before every `ret` (code built with `Frame.functionWith` and `Target.frame` has it).
