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

## Layout (`LeanX86Asm.Frame.Layout`)

From the CFA down: the return address, `%rbp` (if `fp`), the `pushes` in order, then
`frameSize` bytes of slots. Outgoing-argument slots come first (at the bottom). The others
follow in declaration order, each placed at the next offset aligned for it. `frameSize` is
`alignUp slotArea 16`, plus 8 when `saves` is even, which makes the frame 16-aligned. It is
0 for a leaf with no slots. `Frame.layout cfg` returns a `FrameLayout`: `fp`, `realign`,
`redZone`, `pushes`, `frameSize`, and each slot's offset from `%rsp` in the body. The offsets
from the CFA (`cfaOffset`) and from `%rbp` (`rbpOffset`) are there for unrealigned frames.

Proved layout theorems (all for any `cfg`):

- `slots_disjoint`: two distinct slots do not overlap.
- `slot_aligned`: each slot's offset is a multiple of its alignment.
- `slot_within` and `slot_within_frame`: slots lie within the slot area, which lies within
  `frameSize`.
- `slot_addr_aligned`: from a base aligned to the frame's largest alignment, every slot
  address is aligned.
- `frame_aligned`: if the procedure is not a leaf or has slots, `frameBytes % 16 = 8`. So
  `base_aligned` holds: an entry `%rsp ≡ 8 (mod 16)` gives a 16-aligned slot base, and calls are
  aligned.
- `redZone_fits`: the red zone is used only by leaves, and only when `frameSize ≤ 128`.
- `outgoing_first`: the first outgoing-argument slot is at offset 0.

## Code and CFI (`LeanX86Asm.Frame.Code`)

    enter:  pushq %rbp; movq %rsp, %rbp            (fp)
            pushq %r  for each r in pushes
            subq $frameSize, %rsp                  (unless 0 or in the red zone)
            andq $-2^k, %rsp                       (realign)
    leave:  addq $frameSize, %rsp                  (or leaq -8|pushes|(%rbp), %rsp when
                                                    realigned or dynamic)
            popq %r  for each r, reversed
            popq %rbp                              (fp)
            ret

The CFI comes from the same numbers:

- Without a frame pointer, every push, `subq`, `addq` and pop is followed by
  `.cfi_def_cfa_offset`.
- With one, `movq %rsp, %rbp` is followed by `.cfi_def_cfa_register 6`, and `popq %rbp` by
  `.cfi_def_cfa 7, 8` and `.cfi_restore 6`.
- Each push is followed by `.cfi_offset`, and each pop by `.cfi_restore`.
- `Frame.epilogue cfg (last := false)` is an epilogue in the middle of the body. It is
  bracketed by `.cfi_remember_state` and `.cfi_restore_state`.
- `Frame.function cfg name body` gives the complete item list: label, `.cfi_startproc`,
  enter, body, epilogue and `.cfi_endproc`.

The dynamic area is unverified (TODO, milestone 8):

- `Frame.mark` saves `%rsp` into a slot, and `Frame.release` restores it.
- `Frame.dynAlloc cfg size dst lbl` allocates `%size` bytes and touches every page from the
  top (stack-clash probing at 4096). It then aligns `%rsp` to 16 and leaves the block at
  `%rsp + outgoingArea`, above the outgoing arguments and below every slot.

## Contracts (`LeanX86Asm.Frame.Spec`)

These are proved for every **static** configuration (`cfg.static`: no dynamic area, no
realignment). That covers any callee-saved set, with or without a frame pointer, and in the red
zone or not. `e` is the stack the body reserves for callees. `hd` requires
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
- `FrameInv.rsp_aligned`: in a non-leaf, `%rsp % 16 = 0` throughout the body, so every call
  is aligned.
- `enterVerified` and `leaveVerified` package these as `Verified FrameGhost` fragments.

The proofs step each instruction once with `kstep` for an arbitrary register (`push_spec`,
`pop_spec` and others). They compose these with `FragmentSpec.seq`, by induction over the
saved registers (`pushes_spec`, `pops_spec`). The only axioms are `propext`,
`Classical.choice` and `Quot.sound`.

Not proved yet (TODO, milestone 8): the realigned prologue and epilogue (`andq`, and
`leaq` from `%rbp`), `dynAlloc`, `mark` and `release`, and the CFI. The harness checks the
CFI instead.

## Harness (`tests/frames/`)

`tests/frames/run.sh [COUNT] [SEED...]` runs four steps:

1. `frames-gen` (`tests/FramesGen.lean`) generates random `FrameConfig`s. They cover random
   slots (including over-aligned ones and outgoing arguments), random callee-saved sets with
   duplicates, leaves, frame pointers, dynamic areas (including multi-page ones), red zones
   and early epilogues. Each body is built with `Frame.function`. It clobbers the saved
   registers, writes and checks every slot and its alignment, and allocates and releases
   dynamically. A non-leaf also calls a C helper.
2. The functions are linked with `driver.c` and `trampoline.S` using gcc.
3. The driver checks four things:
   - Callee-saved preservation. The trampoline loads known values and compares them after
     the call.
   - Slot contents and alignment.
   - 16-byte alignment at the helper call (`__builtin_dwarf_cfa`).
   - Unwinding. `_Unwind_Backtrace` must pass from the helper through the generated
     function and the trampoline to `main`, recovering `%rbx`, `%rbp` and `%r12`–`%r15` from
     the generated CFI.
4. `check_cfi.py` checks every row of `readelf --debug-dump=frames-interp` against an
   independent abstract interpretation of the disassembly. It checks the CFA rule, each
   callee-saved register rule and the return address at every instruction. It is sensitive
   to mutated CFI: a wrong offset, a missing `.cfi_restore` or a wrong CFA register.

CI runs 300 cases × 2 seeds. Nightly runs ten fresh seeds of 2000 cases.
