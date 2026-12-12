# Frames

Stack frames for SysV x86-64 procedures: a `FrameConfig` describes what a procedure needs, and
`Frame.layout`, `Frame.enter`, `Frame.leave` and the CFI all come from it. The code is in
`LeanX86Asm/Frame/` and the fragment type it uses is in `LeanX86Asm/Verified.lean`.

## `Verified` fragments (`LeanX86Asm.Verified`)

- `Clobbers` lists what a fragment may change: GPRs, vector registers, the status flags and DF.
  `Clobbers.Agree c s s'` means `s` and `s'` agree on everything else, including `fsBase` and
  `gsBase`. It is reflexive, composes (`Agree.trans`, giving the union) and is monotone. If a
  predicate reads only `d` and `d.disjoint c`, then `Clobbers.frame` preserves it across `c`.
- `Fragment` is a Kraken program plus CFI directives (each attached to an instruction index)
  and its declared clobbers. `++` appends and shifts the CFI indices; `items` gives the
  assembler items.
- `Verified G` is a `Fragment` with a precondition and a postcondition, both parameterised by
  the layout and a ghost value `g : G`. It also carries a label-closedness proof and a
  `FragmentSpec` proof at every well-formed layout. `Verified.seq` composes two fragments when
  the first one's post implies the second one's pre (`Chains`). `seqFrame` threads a frame
  predicate through. `weaken` and `comap` adapt the conditions and the ghost type.
- `FragmentSpec.seq` and `FragmentSpec.seq_exit` are the Kraken-level composition lemmas the
  others build on: a spec for `p₁` at the left part of a layout of `p₁ ++ p₂`, and one for `p₂`
  at the right part, give a spec for `p₁ ++ p₂`.

## `FrameConfig` (`LeanX86Asm.Frame.Config`)

| field | meaning |
|---|---|
| `slots : List SlotSpec` | size, `log2Align` (default 3) and purpose (`local`, `spill`, `outgoingArgs`, `regSaveArea`) |
| `saved : List CalleeSaved` | callee-saved registers the body uses (any order; duplicates are ignored) |
| `leaf` | the body makes no calls |
| `framePointer` | keep `%rbp` as a frame pointer |
| `dynamic` | the body allocates on the stack at run time (`Frame.dynAlloc`) |
| `redZone` (default `true`) | a leaf may keep its frame in the 128-byte red zone |

Derived: `fp = framePointer || dynamic || overAligned`, and `realign = overAligned`, where an
over-aligned frame has a slot with `log2Align > 4`. `pushes` is `saved` without duplicates and
without `%rbp` when it is the frame pointer. `saves` counts the 8-byte saves.

`FrameConfig.check`, called by `Frame.function`, rejects:

- slot alignments above a page (`2^12`);
- a dynamic area together with over-aligned slots, which would need a second stable base
  register for the realigned slots;
- frames too large for x86-64's sign-extended 32-bit immediates and displacements
  (`frameBytes + 2^maxLog2Align + 16 ≥ 2^31`).

Every static configuration passes.

## Layout (`LeanX86Asm.Frame.Layout`)

From the CFA down: the return address, `%rbp` (if `fp`), the `pushes` in order, then
`frameSize` bytes of slots. Outgoing-argument slots come first (at the bottom). The others
follow in declaration order, each placed at the next offset aligned for it. `frameSize` is:

- in the red zone, `rzSize`: the smallest extent of at least `slotArea` bytes that puts the slot
  base on the largest slot alignment. For example, one 120-byte, 16-aligned slot in a leaf with
  no saves takes exactly 120 bytes.
- 0 for a leaf with no slots.
- with realignment, `slotArea` rounded up to the largest alignment.
- otherwise `alignUp slotArea 16`, plus 8 when `saves` is even, which makes the frame
  16-aligned.

The red zone is used by a leaf with `redZone`, no dynamic area, no over-aligned slots, and
`rzSize ≤ 128`. `Frame.layout cfg` returns a `FrameLayout`: `fp`, `realign`,
`redZone`, `pushes`, `frameSize`, and each slot's offset from `%rsp` in the body. The offsets
from the CFA (`cfaOffset`) and from `%rbp` (`rbpOffset`) are there for unrealigned frames.

Proved layout theorems (all for any `cfg`):

- `slots_disjoint`: two distinct slots do not overlap.
- `slot_aligned`: each slot's offset is a multiple of its alignment.
- `slot_within` and `slot_within_frame`: slots lie within the slot area, which lies within
  `frameSize`.
- `slot_addr_aligned`: from a base aligned to the frame's largest alignment, every slot
  address is aligned.
- `frame_aligned`: outside the red zone and without realignment, if the procedure is not a
  leaf or has slots, `frameBytes % 16 = 8`. So `base_aligned` holds: an entry
  `%rsp ≡ 8 (mod 16)` gives a 16-aligned slot base.
- `redZone_fits`: the red zone is used only by leaves, and only when `frameSize ≤ 128`.
- `rz_base_aligned`: in the red zone, the slot base is aligned to the largest slot alignment.
- `static_small`: a static frame is less than a page.
- `outgoing_first`: the first outgoing-argument slot is at offset 0.

## Code and CFI (`LeanX86Asm.Frame.Code`)

    enter:  pushq %rbp; movq %rsp, %rbp            (fp)
            pushq %r  for each r in pushes
            andq $-2^k, %rsp; orq $0, (%rsp)       (realign, then probe)
            subq $frameSize, %rsp                  (unless 0 or in the red zone; for a page
                                                    or more: subq $4096, %rsp; orq $0, (%rsp)
                                                    per page, then the remainder)
    leave:  addq $frameSize, %rsp                  (or leaq -8|pushes|(%rbp), %rsp when
                                                    realigned or dynamic)
            popq %r  for each r, reversed
            popq %rbp                              (fp)
            ret

**Stack-clash protection.** `probeInterval` is 4096, the page size. The rule is that no code
moves `%rsp` a page or more below the lowest stack word it has touched, before touching the
new `%rsp`:

- The return address and each push touch the stack as they go.
- An allocation of a page or more is unrolled page by page, each page probed with
  `orq $0, (%rsp)`. The remainder (less than a page) is not probed. Unrolled code is
  straight-line and needs no scratch register.
- The realignment gap is less than a page (alignments are at most a page), and it is probed.
- `dynAlloc` probes the current `%rsp` first, then every page, then the final `%rsp`.

So the body's first access, a call's return address, or the next `dynAlloc` cannot skip a guard
page.

The CFI comes from the same numbers:

- Without a frame pointer, every push, `subq` (each page of a probed allocation included),
  `addq` and pop is followed by `.cfi_def_cfa_offset`.
- With one, `movq %rsp, %rbp` is followed by `.cfi_def_cfa_register 6`, and `popq %rbp` by
  `.cfi_def_cfa 7, 8` and `.cfi_restore 6`.
- Each push is followed by `.cfi_offset`, and each pop by `.cfi_restore`.
- `Frame.epilogue cfg (last := false)` is an epilogue in the middle of the body. It is
  bracketed by `.cfi_remember_state` and `.cfi_restore_state`.
- `Frame.function cfg name body` checks the configuration (`FrameConfig.check`) and gives the
  complete item list: label, `.cfi_startproc`, enter, body, epilogue and `.cfi_endproc`.

The dynamic area is unverified (TODO, milestone 8). Each operation checks its arguments and
returns `Except String Fragment`:

- `Frame.mark cfg i` saves `%rsp` into slot `i`, and `Frame.release cfg i` restores it. The
  frame must be dynamic. The slot must exist, have at least 8 bytes, be 8-byte aligned, and not
  be an outgoing-argument slot.
- `Frame.dynAlloc cfg size dst lbl (log2Align := 4)` allocates `%size` bytes aligned to
  `2^max 4 log2Align` (up to `2^30`). The block is `(%rsp - %size)` rounded down to the
  alignment. The new `%rsp` is the block minus the outgoing-argument area, so the block is
  below every slot, later calls find their stack arguments at `%rsp` below it, and `%rsp`
  stays 16-byte aligned. `%dst` must not be `%rsp`, `%rbp` (the frame pointer and CFA base) or
  `%size`, and `%size` must not be `%rsp`. Probing is described above.

## Contracts (`LeanX86Asm.Frame.Spec`)

These are proved for every **static** configuration (`cfg.static`: no dynamic area, no
realignment, and `frameSize` below a page). That covers any callee-saved set, with or without a
frame pointer, and in the red zone or not. Proofs for frames of a page or more, whose probes
are unrolled straight-line code, are left for milestone 8 along with realignment; the harness
covers them now. `e` is the stack the body reserves for callees. `hd` requires
`frameBytes + e < 2^64`.

- `FrameInv cfg e R ra t s` is the frame invariant in the body, for entry state `t`:
  - The entry `%rsp` `E` satisfies `E ≡ 8 (mod 16)`.
  - `%rsp = bodyRsp E`.
  - With a frame pointer, `%rbp = E - 8`.
  - The callee-saved registers that were not saved keep their entry values.
  - DF is clear.
  - Memory is `RetCell ra E ⋆ SaveArea saveList t.regs E ⋆ Owned frameSize B ⋆ Reserve e B ⋆
    R`, where `B = E - frameBytes`.
- `enter_spec`: `FragmentSpec enterProg (s = t ∧ SysV.Call (frameBytes + e) R ra s)
  (FrameInv cfg e R ra t s' ∧ enterClobbers.Agree s s')`.
- `leave_spec`: `FragmentSpec leaveProg (FrameInv cfg e R ra t) (AfterLeave cfg e R ra t s' ∧
  leaveClobbers.Agree s s')`. `AfterLeave` means `%rsp = E`, every callee-saved register and DF
  as on entry, and memory `RetCell ra E ⋆ Reserve (frameBytes + e) E ⋆ R`.
- `ret_spec` takes `AfterLeave`'s shape to the return address.
- `function_correct`: assume a label-closed `body` with
  `FragmentSpec body (FrameInv R ∧ enterClobbers.Agree t) (FrameInv R' ∧ Q t)`, where `Q`
  reads only state the epilogue does not clobber. Then `fnProg cfg body` (enter, body, leave,
  `ret`) eventually reaches `pc = ra ∧ SysV.Ret (frameBytes + e) R' ra t ∧ Q t`.
  `empty_function_correct` is the instance with an empty body.
- `FrameInv.rsp_aligned`: in a non-leaf, `%rsp % 16 = 0` in every frame-invariant state.
- The call rule:
  - `FrameInv.call_entry`: the state just after a `call` from a frame-invariant state satisfies
    the callee's `SysV.Call (e - 8) (FrameMem …) ra'`. This includes `EntryAligned`, and the
    frame itself is the callee's untouched rest of memory.
  - `FrameInv.of_ret`: the callee's `SysV.Ret` gives back the frame invariant, with the
    callee's update `R'` of the rest of memory.
- `enterVerified` and `leaveVerified` package these as `Verified FrameGhost` fragments.

**Alignment at call sites.** The body contract in `function_correct` constrains the body's end
states, not each of its instructions. What is guaranteed:

- Every call to a System V procedure must be justified by the callee's contract, whose
  precondition `SysV.Call` includes `EntryAligned`. Kraken's `CallSpec` composes this way, as
  in its `SysVInc` example. A call from a misaligned `%rsp` cannot satisfy it.
- The call rule above discharges that precondition from `FrameInv`, through `rsp_aligned`.
  So a body that keeps `FrameInv` at its call sites verifies its ABI calls with it.

A body can still lower `%rsp` and call code whose contract is not `SysV.Call`. That is a
private convention, not an ABI call site. The proofs do not forbid it, and the frames harness
checks alignment at its real ABI calls. A trace-level invariant ("every `call` executes in a
`FrameInv` state") would need an `Eventually` variant that constrains intermediate states.
Kraken has none, and `kstep` could not drive one.

The proofs step each instruction once with `kstep` for an arbitrary register (`push_spec`,
`pop_spec` and others). They compose these with `FragmentSpec.seq`, by induction over the
saved registers (`pushes_spec`, `pops_spec`). The only axioms are `propext`,
`Classical.choice` and `Quot.sound`.

Not proved yet (TODO, milestone 8): the realigned prologue and epilogue (`andq`, and
`leaq` from `%rbp`), probed allocations, `dynAlloc`, `mark` and `release`, and the CFI. The
harness checks them instead.

## Harness (`tests/frames/`)

`tests/frames/run.sh [COUNT] [SEED...]` runs four steps:

1. `frames-gen` (`tests/FramesGen.lean`) generates random `FrameConfig`s. They cover:
   - random slots, including over-aligned ones (up to 4096), outgoing arguments, and frames of
     more than a page;
   - random callee-saved sets with duplicates;
   - leaves, frame pointers and red zones;
   - early epilogues;
   - dynamic areas with one to three mark/allocate/release cycles, of up to three pages, at
     alignments up to 4096.

   Each body is built with `Frame.function`. It clobbers the saved registers, then writes and
   checks every slot (both ends of a big slot) and its alignment. It then executes a `ud2`
   trap and checks the slots again, so a signal frame written over the red zone would be
   caught. In a dynamic frame, `%rsp` is saved in a C global before the cycles, and must equal
   it after each release. Each block's alignment is checked, and its ends are checked across
   the cycle's helper call or trap. A non-leaf calls `frames_helper` with up to four
   stack-passed arguments, written at `%rsp` (in a dynamic frame, below a live block).
2. The functions are linked with `driver.c` and `trampoline.S` using gcc.
3. The driver checks:
   - Callee-saved preservation. The trampoline loads known values and compares them after
     the call.
   - The body's own checks: slot contents and alignment, block alignment and contents, and
     `%rsp` after each release.
   - The helper call count. At each call it checks 16-byte alignment (`__builtin_dwarf_cfa`)
     and the stack arguments' values.
   - The trap count.
   - Unwinding, from the helper and from the `SIGILL` handler of each trap, so leaves and
     red-zone frames are unwound at run time. `_Unwind_Backtrace` must pass through the
     generated function and the trampoline to `main`, recovering `%rbx`, `%rbp` and
     `%r12`–`%r15` in the trampoline's frame through the generated CFI.
4. `check_cfi.py` checks the unwind rows at every instruction against an independent abstract
   interpretation of the disassembly. It checks the CFA rule, each callee-saved register rule,
   and the return address.
   - The rows are computed from the raw CFA instructions (`readelf --debug-dump=frames`).
     This keeps a register with no rule (unchanged) distinct from an explicit
     `DW_CFA_undefined`, which is an error; `frames-interp` prints `u` for both.
   - It catches mutated CFI: a wrong offset, a missing `.cfi_restore`, a wrong CFA register,
     or an added `.cfi_undefined`.

CI runs 300 cases × 2 seeds. Nightly runs ten fresh seeds of 2000 cases.
