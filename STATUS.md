# STATUS

## Toolchain

`leanprover/lean4:v4.37.0-rc2`

## Milestones complete

- 1 (skeleton, CI, CLI stub, Kraken dependency, the indirect-branch `*` fix on the fork)

## Available

- `lean-x86asm` CLI stub (f30aa31): `lean-x86asm input.json -o out.s [--pic|--pie] [--features=...] [--cet] [--stack-protector] [--peephole] [--emit=asm|obj]`; validates options, pipeline not implemented.
- Kraken program types and printer via `import LeanX86Asm.Kraken` (this PR): Kraken's
  `Kraken.X64.Program`/`Directive`/`Instr` and `Kraken.X64.toATT`, from the pinned fork commit.
  The structured program type with sections and symbols comes in milestone 4.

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
    direct, register and memory-indirect targets are covered. Every `call` executed has
    `%rsp ≡ 0 (mod 16)`. `function_correct_calls` is the form for bodies built from
    call-free segments and calls (`PartsSpec`). `LeanX86Asm.Frame.CallExample` proves a
    procedure that spills its argument across a call to a local helper, one that calls
    through `call *(%rax)`, and one that calls on one side of a `je` only.
  - Realignment, probed frames of a page or more, `Frame.dynAlloc`/`mark`/`release` and the
    CFI are unverified (TODO, milestone 8) and are tested by the `tests/frames/run.sh`
    harness.

## Waiting on

- **`lean-verified-c-compiler` milestone 1** (compiler-core skeleton) for the milestone 2
  end-to-end check: kim-em/lean-verified-c-compiler#2.
- **`lean-x86-float` milestone 3** (bit-exact scalar SSE operations) for the SSE semantics
  in milestone 3: kim-em/lean-x86-float#1.

## Notes

- Kraken is pinned to the `integration` branch (`5b766f986`) of `kim-em/kraken`; see `docs/KRAKEN.md`.
- Milestone 2's three feasibility theorems are proved (`LeanX86Asm/Feasibility/`); the
  integration gate waits on kim-em/lean-verified-c-compiler#2.

## Notes for consumers

- The CLI interface is `lean-x86asm input.json -o out.s [--pic|--pie] [--features=...]
  [--cet] [--stack-protector] [--peephole] [--emit=asm|obj]`; the JSON program format is
  not defined yet (milestone 7).
