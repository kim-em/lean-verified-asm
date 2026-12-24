# x86-64 frames

Stack frames for SysV x86-64 procedures: a `FrameConfig` describes what a procedure needs, and
`Frame.layout`, `Frame.enter`, `Frame.leave` and the CFI all come from it. The code is in
`X86Asm/Frame/`. AArch64's frames are in [`ASM-aarch64.md`](ASM-aarch64.md), "Frames on
AArch64".

What the two architectures share is in the core ([`ASM.md`](ASM.md), "Frames and calls in the
core" and "Verified fragments"): the frame description `FrameDesc` that `FrameConfig` extends,
the slots and their placement (`VerifiedAsm.Frame.Slots`), and the fragment types with their
composition, `Fragment`, `Verified`, `Linked` and the guarded runs (`VerifiedAsm/Fragment.lean`,
`Verified.lean`, `Linked.lean`, `Guarded.lean`), here at the x86-64 machine
(`X86Asm/Verified.lean`). The consumer-facing entry points (`FrameConfig.check`,
`Frame.layout`, `Frame.enter`/`leave`/`epilogue`, `Frame.function` over a list of `FnPart`s)
have the same shapes on both architectures (`docs/ASM.md`, "Architecture parity"). The CFI row
interpreter of the block-invariants tests is shared too (`tests/CfiRows.lean`).

## `Verified` fragments (`X86Asm.Verified`)

- `Clobbers` lists what a fragment may change: GPRs, vector registers, the status flags and DF.
  `Clobbers.Agree c s s'` means `s` and `s'` agree on everything else, including `fsBase` and
  `gsBase`. It is reflexive, composes (`Agree.trans`, giving the union) and is monotone. If a
  predicate reads only `d` and `d.disjoint c`, then `Clobbers.frame` preserves it across `c`.
- `Fragment` is a Kraken program plus CFI directives (each attached to an instruction index)
  and its declared clobbers: `X86Asm.Fragment` is the core's `VerifiedAsm.Fragment x86_64
  Clobbers`. `++` appends and shifts the CFI indices; `items` gives the assembler items. A CFI index is at
  most the fragment's length (`Fragment.cfi_le`), so `++` cannot move an entry past the next
  fragment's first directive, and `items` emits every entry. An entry at the end shares the
  boundary with the next fragment: it is emitted before that fragment's first directive, ahead
  of the next fragment's entries at `0` (`Fragment.cfiAt_append`). `items`
  buckets the CFI by instruction index in one pass (`cfiBuckets`), so it is linear in the
  fragment's size; a 64 MiB frame (16384 probe steps) takes milliseconds.
- `Verified G` is a `Fragment` with a precondition and a postcondition, both parameterised by
  the layout and a ghost value `g : G`. It also carries a label-closedness proof and a
  `FragmentSpec` proof at every well-formed layout. It is the core's `VerifiedAsm.Verified
  machine G` over `X86Asm.machine`, the x86-64 `VerifiedAsm.Machine` (Kraken's `step1`, the
  directives' used labels, `Clobbers` with the laws above, and Kraken's
  `Eventually.append_left`/`append_right` as its lift laws). The operations are the core's:
  `Verified.seq` composes two fragments when the first one's post implies the second one's pre
  (`Chains`). `seqFrame` threads a frame predicate through. `weaken` and `comap` adapt the
  conditions and the ghost type.
- `FragmentSpec.seq` and `FragmentSpec.seq_exit` are the Kraken-level composition lemmas the
  others build on: a spec for `p₁` at the left part of a layout of `p₁ ++ p₂`, and one for `p₂`
  at the right part, give a spec for `p₁ ++ p₂`. They are proved over any machine in the core
  (`VerifiedAsm.FragmentSpec`, with `nil`, `weaken` and `of_eq`); the x86-64 proofs use them
  at `X86Asm.machine` (`FragmentSpec.seq (M := X86Asm.machine) …`).

## `FrameConfig` (`X86Asm.Frame.Config`)

`FrameConfig` extends the core's architecture-neutral frame description,
`VerifiedAsm.Frame.FrameDesc CalleeSaved` (`VerifiedAsm/Frame/Config.lean`), which has every
field below except `redZone`, and the derived `maxLog2Align`, `overAligned` and `savedDedup`
(`saved` without duplicates). AArch64's `FrameConfig` extends the same description.

| field | meaning |
|---|---|
| `slots : List SlotSpec` | size, `log2Align` (default 3) and purpose (`local`, `spill`, `outgoingArgs`, `regSaveArea`); `SlotSpec` is the core's (`VerifiedAsm.Frame.Slots`) |
| `saved : List CalleeSaved` | callee-saved registers the body uses (any order; duplicates are ignored) |
| `leaf` | the body makes no calls |
| `framePointer` | keep `%rbp` as a frame pointer |
| `dynamic` | the body allocates on the stack at run time (`Frame.dynAlloc`) |
| `alloca` | the body uses `Frame.alloca` (with `dynamic`); `Frame.mark`/`Frame.release` are then refused |
| `redZone` (default `true`) | a leaf may keep its frame in the 128-byte red zone |
| `stackProtector` | a canary between the slots and the saved registers, checked in every epilogue (`--stack-protector`) |

Derived: `fp = framePointer || dynamic || overAligned`, and `realign = overAligned`, where an
over-aligned frame has a slot with `log2Align > 4` (`FrameDesc.overAligned`). `pushes` is `saved` without duplicates and
without `%rbp` when it is the frame pointer. `saves` counts the 8-byte saves.

`FrameConfig.check`, called by `Frame.function`, rejects:

- slot alignments above a page (`2^12`);
- a dynamic area together with over-aligned slots, which would need a second stable base
  register for the realigned slots;
- frames too large for x86-64's sign-extended 32-bit immediates and displacements
  (`frameBytes + 2^maxLog2Align + 16 ≥ 2^31`).

Every static configuration passes.

## Layout (`X86Asm.Frame.Layout`)

From the CFA down: the return address, `%rbp` (if `fp`), the `pushes` in order, then
`frameSize` bytes of slots. Outgoing-argument slots come first (at the bottom). The others
follow in declaration order, each placed at the next offset aligned for it (`place`, with
`alignUp`, in the core's `VerifiedAsm.Frame.Slots`). `frameSize` is:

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
- `static_small`: a static frame's `frameSize` is less than a page. That bounds the allocation
  below the saves only, not `frameBytes`: a non-leaf with a 4080-byte slot and six saves has
  `frameSize = 4088` and is static, but needs 4136 bytes below the return address.
- `realignGap_le`, `realignGap_max`: from an entry `%rsp ≡ 8 (mod 16)`, the realignment skips
  at most `realignMax` bytes, and some entry `%rsp` reaches it. With `A` the largest slot
  alignment, that is `A - 8` for an even number of saves (`%rsp ≡ 8 (mod 16)` after them; a
  4096-aligned frame saving `%rbp` and `%rbx` can lose 4088 bytes) and `A - 16` for an odd one.
  A realigned frame needs `frameBytes + realignMax` below the return address.
- `outgoing_first`: the first outgoing-argument slot is at offset 0.

**The canary.** With `stackProtector`, an 8-byte canary slot sits at `canaryOffset =
alignUp slotArea 8` from the slot area base, above every slot; `extent` (the slots and the
canary) replaces `slotArea` in the sizes above. A protected frame never uses the red zone, and
counts as having slots, so its body `%rsp` is 16-byte aligned even in a leaf (the failure call
is aligned). Proved: `slot_below_canary` (every slot ends at or below the canary),
`canary_aligned`, `canary_within` (the canary ends at or below `frameSize`, under the saved
registers) and `canary_between`: for a frame entered with the return address at `E`,
`B + offset i + size ≤ B + canaryOffset < B + canaryOffset + 8 ≤ E - 8·saves ≤ E`
(`B = E - frameBytes`), so a contiguous overflow of a local towards higher addresses overwrites
the canary before any saved register or the return address.

## Code and CFI (`X86Asm.Frame.Code`)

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
- `dynAlloc` first computes the distance it moves `%rsp`. A zero distance touches nothing.
  Otherwise it reads the byte just below the current `%rsp` (`cmpb $0, -1(%rsp)`: a load
  faults on a guard page as a store does), then probes every page it moves `%rsp` down by
  (`orq $0, (%rsp)`). The remainder (less than a page) is not probed: the next `dynAlloc` that
  moves reads below `%rsp` first, and a call pushes at `%rsp - 8`.

So the body's first access, a call's return address, or the next `dynAlloc` cannot skip a guard
page. The realignment probe is redundant, and kept so that the word at `%rsp` is touched after
the realignment: with `A ≤ 4096`, the realigned `%rsp` and the last push lie in one
`A`-aligned block, so in the same page or in adjacent pages. The harness confirms the others
are needed (see below). Every word a probe touches is below the `%rsp` it started from, inside
the callees' reservation, and `orq $0` rewrites it with its own value (`dynAllocProg_spec`).

The CFI comes from the same numbers:

- Without a frame pointer, every push, `subq` (each page of a probed allocation included),
  `addq` and pop is followed by `.cfi_def_cfa_offset`.
- With one, `movq %rsp, %rbp` is followed by `.cfi_def_cfa_register 6`, and `popq %rbp` by
  `.cfi_def_cfa 7, 8` and `.cfi_restore 6`.
- Each push is followed by `.cfi_offset`, and each pop by `.cfi_restore`.
- `Frame.epilogue c (last := false)` is an epilogue in the middle of the body. It is
  bracketed by `.cfi_remember_state` and `.cfi_restore_state`.
- `Frame.function cfg name parts` checks the configuration (`FrameConfig.checked`) and gives
  the complete item list: label, `.cfi_startproc`, enter, body, epilogue and `.cfi_endproc`.
  The body is a list of `FnPart`s: `code f` (a `Fragment`); `earlyReturn`, which becomes
  `Frame.epilogue c (last := false)`, or the protected epilogue below in a protected frame; and
  `dispatch f targets`, code with an indirect jump and its declared targets (a framed jump
  table, below). All three are shared with AArch64. A dynamic frame's `Frame.dynAlloc`,
  `alloca`, `mark` and `release` fragments go in code parts.
- `Frame.function` checks the body (`FnPart.okWith cfg name opts parts`, for
  `functionWith`'s options; `FnPart.ok cfg name parts` for the default ones; the rules of
  AArch64's `FnPart.ok` where x86-64 has the same reason for them) and refuses, with the reason,
  a body that would make its unwind rows wrong. By what each instruction writes
  (`Writes.ofInstr`: destination registers; `%rsp` for `push`, `pop`, `leave` and `ret`; none of
  the checked registers for a `call`, whose callee keeps them; nothing for a move or exchange
  of a register with itself at 8, 16 or 64 bits, such as `movq %r, %r`, `movb %bh, %bh` or
  `xchgq %rsp, %rsp`, but a write for `movl %ebx, %ebx` or `xchgl %ebx, %ebx`, which clear the
  upper half), a code part:
  - writes `%rsp` only in a dynamic frame. Without a frame pointer `%rsp` is the CFA's base, and
    in every static frame the epilogue's `addq` (or, realigned, the slots and the canary) needs
    `%rsp` where the prologue left it. A dynamic frame's CFA is `%rbp + 16`, its slots and
    canary are addressed from `%rbp`, and its epilogue restores `%rsp` from `%rbp`, so the
    dynamic-area fragments (and any other move of `%rsp`) are accepted there. In a protected
    dynamic frame (`stackProtector`) the body must still reach each early return and the final
    epilogue with `%rsp` 16-byte aligned (as the dynamic-area fragments leave it), leaf or not:
    a canary mismatch there goes to the failure call before `%rsp` is restored, so a misaligned
    `%rsp` misaligns the call to `__stack_chk_fail`. An unprotected epilogue restores `%rsp`
    from `%rbp` first and needs nothing there; alignment at the body's own call sites is the
    ABI's separate obligation. Neither is checked;
  - writes no callee-saved register the prologue does not push (`FnPart.keeps`), which the CIE
    says still holds the caller's value: with a frame pointer, `%rbp`, the CFA's base;
  - has no CFI directive, so the row at each early return and at the final epilogue is the
    prologue's;
  - has no `ret`, no call in a leaf frame, and no named call to a label of the body other than
    the function's own name. Each call and jump target is classified once
    (`FnPart.Target.ofOperand`, with explicit zero addends folded away, as `as` folds them):
    exactly a label (`l` or `l@PLT`) or a name's GOT slot (`*l@GOTPCREL(%rip)` at the 64-bit
    address size, `CodeModel.call`'s form, which reaches `l` as `l@PLT` does), both named `l`;
    indirect; or any other direct expression (`l+4`, a number), which is refused in every frame.
    Where an indirect call goes is the caller's contract;
  - in a protected frame, neither calls nor defines the failure label (`opts.fail name`,
    `FnOptions.failLabel` included), which the canary checks enter by a jump: a call would push
    a return address, leaving its unwind row wrong and its call to `__stack_chk_fail`
    misaligned;
  - jumps by name (`jmp`, `jcc`, `jrcxz`) only to a `.L` label a code or dispatch part
    defines, and indirectly (`jmp *%r`, `jmp *m`) only in a dispatch part,
    `FnPart.dispatch f targets`, whose declared targets must be `.L` labels of the body. A jump
    table is one: `Jump.tablePart`, `Jump.tableCheckedPart` (the cases as the targets). That a
    dispatch's jumps reach only its targets is the caller's obligation, which the jump tables'
    theorems discharge (`table_jumps`, `checked_runs`, for an in-bounds index).
    `Jump.tableCheckedPart` with no cases is a code part `jmp dflt` (every index takes the
    default edge);
  - except that in a frame with nothing to tear down (`FnPart.nothingToTearDown`: no epilogue
    code, so no frame pointer, push or allocation, and no canary) a jump out is allowed, a tail
    call, and an indirect jump is allowed in a code part: `%rsp` is the entry's. A named jump
    to a `.L` label must still be to the function's entry (tail recursion, whatever its name) or
    to one the body defines (another function's `.L` label would skip its prologue), and an
    outgoing tail jump must reach an ABI-compatible entry, the caller's obligation.

  `Frame.dynAlloc` and `Frame.alloca` make their internal labels from `localPrefix lbl`
  (`.L` ++ `lbl`), so their branches are to `.L` labels whatever fresh prefix the caller gives,
  and distinct prefixes give distinct labels (`localPrefix_injective`; `scratch` and
  `.Lscratch` give `.Lscratch_*` and `.L.Lscratch_*`). A scheme that kept `.L` prefixes as they
  are could not be injective.

  Data in a code part, stores over the save area or return address, where a dispatch's jumps go,
  and what callees do are not checked: they are the body's semantic obligations. The check's
  guarantees are proved: `FnPart.ok_of_functionWith` and `ok_of_function` (a body
  `Frame.functionWith` emits passes `okWith` for its options), `FnPart.ok_frag` and `ok_code`
  (no CFI in a code or dispatch part), `FnPart.ok_instr` (each rule, per instruction, direct
  calls included), `FnPart.ok_dispatch` (a dispatch's targets are `.L` labels of the body) and
  `FnPart.ok_cfi` (a body without early returns has no CFI). Tested in `tests/Tests.lean` (each
  refused case with its reason, and the accepted ones: `dynAlloc` with any prefix, both jump
  table parts, tail jumps) and by the frames, dynamic-stack and hardening generators, whose
  bodies all pass.
- The standalone emitters `Frame.enter`, `Frame.leave` and `Frame.epilogue` take a
  `CheckedFrameConfig` (below), so composing them by hand cannot bypass the check: they never
  emit an out-of-range immediate (`addq $2147483656, %rsp` for a 2 GiB slot) or a realignment
  above a page, which the single realignment probe would not cover.

**The stack protector.** A protected configuration's prologue ends with the canary store
(`canaryStore`, at the slot area base): `movq %fs:40, %r11; movq %r11, canaryOffset(%rsp);
xorl %r11d, %r11d`. The guard is the word at `%fs:0x28` (glibc's x86-64 thread control block
`stack_guard`), and is not left in a register. Every epilogue starts with the canary check
(`canaryCheck`): `movq canary, %r11; xorq %fs:40, %r11; jne fail`, with the canary addressed
from `%rbp` (`canaryRbpOffset`) in a dynamic frame and from `%rsp` otherwise. `fail` is
`.Lssp_fail.<name>` by default (`FnOptions.failLabel`), and `Frame.functionWith cfg name parts
opts` puts the failure path after the final epilogue: `fail: call __stack_chk_fail` in the
code model's form (`CodeModel.call`: `call *__stack_chk_fail@GOTPCREL(%rip)`), under the
body's unwind rows.
`__stack_chk_fail` does not return. Each `earlyReturn` of the body becomes
`Frame.protectedEpilogue c fail (last := false)`. `FnOptions.endbr` starts the function with
`endbr64` (`--cet`); `Target.frame` and `Target.fnOptions` (`X86Asm.Interface`) set both from
the target.

The dynamic area's contracts are in `X86Asm.Frame.Dynamic` (below). Its operations, like the emitters, take a
`CheckedFrameConfig`: a configuration with a proof that it passes `FrameConfig.check`, built by
`FrameConfig.checked cfg : Except String CheckedFrameConfig`. So they cannot be used with a
configuration that `Frame.function` would reject (for example a dynamic, over-aligned one, whose
`rbpOffset`s are wrong). Each also checks its own arguments and returns `Except String Fragment`:

- `Frame.mark c i` saves `%rsp` into slot `i`, and `Frame.release c i` restores it. The
  frame must be dynamic. The slot must exist, have at least 8 bytes, be 8-byte aligned, and not
  be an outgoing-argument slot.
- `Frame.dynAlloc c size dst lbl (log2Align := 4)` allocates `size` bytes (a register,
  unchanged, or a constant below `2^31`: `DynSize`) aligned to `2^max 4 log2Align` (up to
  `2^30`), and leaves the block's address in `%dst`. The block is `(%rsp - size)` rounded down
  to the alignment. The new `%rsp` is the block minus the outgoing-argument area, so the block
  is below every slot, later calls find their stack arguments at `%rsp` below it, and `%rsp`
  stays 16-byte aligned. The scratch register is `%r11` (`dynScratch`). `%dst` must not be
  `%rsp` or `%rbp` (the frame pointer and CFA base); it may be the size register or `%r11`, as
  it is written last. A size register must not be `%rsp` or `%r11`. Probing is described
  above. `Frame.alloca` is `dynAlloc` without a mark: `Frame.leave` frees the block. It needs
  `FrameConfig.alloca`, and in such a frame `Frame.mark` and `Frame.release` fail: a release to
  a mark taken before an `alloca` would free the block while it is live. Unreleased `dynAlloc`s
  may be mixed with `alloca` (the dynamic-stack harness checks that the `alloca` blocks
  survive them).

  The target is computed in `%r11` before `%rsp` moves:

      movq %rsp, %r11; subq size, %r11; jb ovf       (the block start, unless it wraps)
      andq $-2^k, %r11; subq $O, %r11; jb ovf        (the new %rsp, unless it wraps)
      negq %r11; addq %rsp, %r11; je done            (the distance %rsp - new %rsp)
      cmpb $0, -1(%rsp)                              (probe below %rsp)
    probe: cmpq $4096, %r11; jb last
      subq $4096, %rsp; orq $0, (%rsp); subq $4096, %r11; jmp probe
    ovf: ud2; jmp ovf
    last: subq %r11, %rsp
    done: leaq O(%rsp), %dst

  If either subtraction borrows (a size above `%rsp`, or a block too close to address 0 for the
  outgoing area), the code branches to the `ud2` before `%rsp` has moved, so the stack pointer
  never wraps around the address space.

## Contracts (`X86Asm.Frame.Spec`)

These are proved for every **static** configuration (`cfg.static`: no dynamic area, no
realignment, and `frameSize` below a page). That covers any callee-saved set, with or without a
frame pointer, and in the red zone or not. The probed allocation of a frame of a page or more
is proved (`probedAlloc_spec`) and used by the dynamic theorems below; the static theorems
still require a frame below a page, and realignment is unproved; the harness covers both. Dynamic frames are below ("Dynamic frames"). `e` is the stack the body
reserves for callees. `hd` requires `frameBytes + e < 2^64`.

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
  leaveClobbers.Agree s s')`. `AfterLeave` means `%rsp = E`, every callee-saved register as on
  entry, DF clear (not the entry DF: `FrameInv` does not constrain the entry state's DF, and
  the two agree when the run starts from `SysV.Call`), and memory `RetCell ra E ⋆ Reserve (frameBytes + e) E ⋆ R`.
- `ret_spec` takes `AfterLeave`'s shape to the return address.
- `function_correct`: fix the entry state `t`. Assume a label-closed `body` with
  `FragmentSpec body (FrameInv R ∧ enterClobbers.Agree t) (FrameInv R' ∧ Q t)` for that `t`,
  where `Q t` reads only state the epilogue does not clobber. The body's proof may use what
  the caller knows about `t`, such as argument registers, since it is proved for the chosen
  entry state rather than for all of them. Then `fnProg cfg body` (enter, body, leave,
  `ret`) eventually reaches `pc = ra ∧ SysV.Ret (frameBytes + e) R' ra t ∧ Q t`.
  `empty_function_correct` is the instance with an empty body. Its premises, and those of
  `function_correct_dyn` and `function_correct_dyn_sp` (below), which have the same two body
  premises, are not `Frame.function`'s body check (`FnPart.ok`), and the check does not
  discharge them:
  `function_correct` is about `fnProg cfg body`, one body program with no early return and no
  protector, not about `Frame.function`'s items; its body premise is semantic (the body takes
  `FrameInv` back to `FrameInv`, which a body passing the check can break by storing over the
  save area); and its label premise (`body.usedLabels ⊆ labels body`) covers every layout label
  the body names (Kraken's `usedLabels`, which leaves out the operands under a relocation
  modifier, such as `g@PLT` and `x@GOTPCREL`, that the symbol resolver supplies), including the
  plain call targets and data addresses (`call g`, `leaq x(%rip)`) that the check allows, while
  the check closes only the named jumps (direct branches and jumps through a name's GOT slot)
  and the dispatch targets, and those only in a frame with teardown (`FnPart.ok_instr`,
  `ok_dispatch`): in a frame with nothing to tear down a named jump may leave as a tail call, to
  an ABI-compatible entry (the caller's obligation), and only a named jump to a `.L` label is
  kept to the entry or the body.
  x86-64 has no theorem about the unwind rows themselves (no row model, unlike AArch64's
  `fnRows`): its CFI theorems are positional (`enterCfi_le`, `leaveCfi_le`, the core's
  `Fragment.cfi_le`), so the check's CFI guarantee is `FnPart.ok_cfi`.
- `FrameInv.rsp_aligned`: in a non-leaf, `%rsp % 16 = 0` in every frame-invariant state.
- The call rule:
  - `FrameInv.call_entry`: the state just after a `call` from a frame-invariant state satisfies
    the callee's `SysV.Call (e - 8) (FrameMem …) ra'`. This includes `EntryAligned`; the frame
    is part of the rest of memory `FrameMem …` in the callee's precondition.
  - `FrameInv.of_ret`: the callee's `SysV.Ret` gives back the frame invariant, with the
    callee's update `R'` of the rest of memory.
- Live slots across calls: `FrameInvS cfg e S R ra t s` is the frame invariant with a
  caller-chosen separation predicate `S` for the slot area in place of `Owned frameSize B`
  (`FrameInv` is the instance `S = Owned frameSize B`, by `rfl`: `frameInv_eq`). `S` is
  typically `Owned k B ⋆ L`: the first `k` bytes the writable outgoing-argument area, `L` the
  contents of the live spills and locals. `FrameInvS.call_entry` hands the frame, `S` included,
  to the callee as part of `FrameMemS cfg S R ra t` in its `SysV.Call`, and `FrameInvS.of_ret`
  takes the callee's `SysV.Ret … (FrameMemS cfg S' R' ra t)` back to `FrameInvS cfg e S' R'`.
  These carry predicates, not bytes: the rule does not require the callee to leave the slot
  bytes alone. Even with `S' = S`, `Owned k B` lets it write the first `k` bytes, and a precise
  `L` only says that the specified contents are there again at the return. So `L` holds after
  the call when the callee's postcondition guarantees it, through `S'`. Giving all of `S` back
  is sufficient, not necessary: a callee may change what holds of the outgoing-argument area
  (`Owned k B`) while its postcondition still guarantees `L`. `FrameInvS.toFrameInv` forgets the contents (given `S ⊢ Owned frameSize B`).
- `enterVerified` and `leaveVerified` package these as `Verified FrameGhost` fragments.

**Calls in the whole program, aligned (`X86Asm.Frame.Body`; the core's `VerifiedAsm.Guarded` at
`X86Asm.machine`, with its instance `X86Asm.guardedMachine`).**
`function_correct` constrains only the body's end states, and is about the procedure on its
own. `function_correct_calls` is about the procedure inside a whole program, with the procedures
it calls, and constrains every `call` executed:

- A *guarded run* (`VerifiedAsm/Guarded.lean`) is `Eventually (gstep machine A e) post init`.
  Here `gstep machine A e st P` is `step1 e st P` together with `CallGuard machine A e st`: if the directive at
  `st.pc` is a `call` instruction, `A st.data` holds. So every call executed on the way to
  `post` satisfies `A`, for executables whose sizes advance the address (`SizesAdvance`:
  sizes below `2 ^ 64`, instructions' positive; `toExecutable_sizesAdvance` gives it for
  `Program.toExecutable` at a `WellFormedLayout`): the guard is about the state at the start
  of the step, and only zero-size labels and data, which change nothing, can then run before
  the call in that step. In a raw `Executable`, or at a layout that is not well formed, an
  instruction of size 0 or `2 ^ 64` before the call shares its address, and the guarantee
  does not hold. `GSpec machine A p P Q` is `FragmentSpec` with guarded runs, with `seq`,
  `seq_exit`, `weaken` and guarded versions of Kraken's `mono_of_zeroSizePrefix`,
  `append_left` and `append_right`. `GSpec.of_noCalls` turns a `FragmentSpec` of a program
  with no `call` (`noCalls machine`, decidable) into a `GSpec`.
- `Sub p W i` says `p`, at its layout, is the part of the whole program `W` from index `i`
  (same labels, directives and addresses). `Sub.left`/`Sub.right` give the layouts an append
  induces on its parts (`layoutLeft`/`layoutRight`), and `Sub.trans` composes them, so every
  part of a nested append is a `Sub` of the whole program at its induced layout.
  `GEventually.of_sub` lifts a guarded run of a label-closed `p` into `W`.
- `GRun machine A e a b P Q` is a guarded run of the whole executable `e` from address `a` to address
  `b`. The code in between need not be label-closed, and the run may leave it (to call a
  procedure elsewhere in `e`). `GRun.trans` sequences runs. `GRun.of_fragmentSpec` turns the
  `FragmentSpec` of a label-closed, call-free part (at its induced layout) into a `GRun` of
  `W` between the part's addresses.
- The call rule in the whole program. `call_step` steps a `call` at index `j` of any `W`
  (`geventually_of_interp`): it pushes `ra' = addrOf (j + 1)` and jumps to the target. The
  target is `TargetIs W j tgt s a`: evaluating the operand in `s` succeeds and gives `a`, for
  every continuation (so the read of a memory operand, `require_read_access`, is covered).
  `targetIs_label` gives it for `call f`, `targetIs_reg` for `call *%r`, and `targetIs_mem` for
  `call *m` when the 8 bytes at `m`'s address are owned in memory. The post-call state is
  `AfterCall ra' s s'`. `call_rule`: from `FrameInvS cfg e S R ra t`, given the callee's
  contract as a guarded run of `W` from the target to `ra'` (from every `AfterCall` state
  satisfying its `SysV.Call (e - 8) (FrameMemS cfg S R ra t) ra'`, to its `SysV.Ret` with
  `FrameMemS cfg S' R' ra t`), the call is a `GRun` from `addrOf j` to `ra'`, ending in
  `FrameInvS cfg e S' R'`. The call itself is aligned (`FrameInvS.rsp_aligned`).
- The callee's contract holds at the first state matching `Returned ra' s'`. It is a
  `gstepUntil` run with that stop condition: `pc = ra'` with `%rsp` 8 above the call's `%rsp`.
  The run ends, with the contract's post, before it ever reaches such a state, so it cannot
  pass such a state and finish at a later one. A recursive activation returning to `ra'` at a
  lower `%rsp` does not stop it. This is not "the first transfer back to the caller": a callee
  that jumps to `ra'` with some other `%rsp` does not stop the run, which may go on through
  the caller's continuation and meet the contract at a later state matching `Returned`, after
  `%rsp` has been repaired. Ruling that out needs a contract that distinguishes activations.
  Requiring the outer call's `%rsp` at every transfer to `ra'` would be wrong: a recursive
  activation legitimately returns to `ra'` at a lower `%rsp`, as above. Address disjointness of
  the callee's code and the continuation would not do either, since a jump can still enter the
  continuation. A sound version would have to tie each transfer to `ra'` to the activation
  that makes it (for instance, the return-address slot it returns through), or be limited to
  calls whose continuation no nested activation can reach. That is left for milestone 8. `ret_stepUntil` steps a `ret` under such a run.
- A structured body is a `List BodyPart`. A `.seg p` part is label-closed code with no calls
  (`BodyPart.ok` checks both). A `.call target` part is a single `call`: `Frame.callLabel f`
  for `call f`, `Frame.call target` in general. The accepted targets are `normTarget`'s: a
  direct call to a label (plus or minus an integer), anchored as `.rel (f -
  after_current_instruction)` (`Frame.call` rewrites the old spelling `.rel f`), an integer
  displacement, a register, or memory. `ok` rejects every other relative form (an already
  relative displacement such as `f - before_current_instruction` is not re-anchored) and every
  target with a relocation modifier (`f@PLT`, `*f@GOTPCREL(%rip)`): `TargetIs` and `call_rule`
  evaluate the target under the default resolver, which resolves no modifier, so they could
  not describe the linked PLT or GOT target. Calls through the PLT are linked code
  (`Link.Runs`). `calls_in_call_parts`: if every part is `ok`,
  every `call` instruction of `bodyProg parts` is a call part.
- `PartsSpec cfg e ra t W parts i l P M` chains the parts' specifications, with the parts at
  index `i` of `W` and `l` the layout `W` induces on `bodyProg parts`, threaded through to each
  part (as `function_correct` does for an unstructured body). A segment needs a `FragmentSpec`
  at its induced layout. A call needs a non-leaf frame, a precondition implying `FrameInvS`
  with some `S` and `R`, its target, and its callee's contract in `W`.
- `function_correct_grun` is the general theorem. For `W = X ++ (fnProg cfg body ++ Y)` at
  any layout `l`, given a `GRun RspAligned` of `W` over the whole body (from its first
  address to its end, from `FrameInv R ∧ enterClobbers.Agree t` to `FrameInv R' ∧ Q t`), the
  procedure reaches `pc = ra ∧ SysV.Ret … ∧ Q t` by a guarded run of `W`,
  `Eventually (gstep RspAligned W.toExecutable)`. The body may branch and call on some paths
  only. `Sub.fnBody` places the body in `W` at its induced layout `bodyLayout l`.
- `function_correct_calls` is the convenience form for a structured body: the body contract
  is `PartsSpec … W parts (X.length + enterProg.length) (bodyLayout l) (FrameInv R ∧
  enterClobbers.Agree t) (FrameInv R' ∧ Q t)`, turned into the body's `GRun` by
  `PartsSpec.grun`. The prologue, epilogue, `ret` and segments make no calls
  (`noCalls_enterProg`, `noCalls_leaveProg`), and every call goes through `call_rule`, so
  `CallGuard.aligned` gives `%rsp ≡ 0 (mod 16)` at every `call` executed before the
  procedure returns, its callees' calls included.

`X86Asm/Frame/CallExample.lean` is a complete example. The whole program is a procedure
with one spill slot followed by a local helper (`frames_ex_helper: ret`). The body is

    movq %rdi, (%rsp); call frames_ex_helper; movq (%rsp), %rax

`ex_correct` proves the procedure returns its argument in `%rax`, with every call aligned. The
spill survives the call because the slot predicate `Slot rdi B ⋆ Owned 16 (B + 8)` goes to the
helper inside `FrameMemS` and comes back unchanged. The helper's run (`helper_spec`) is
`ret_stepUntil` in the whole program, placed through `Sub`. The same file has two more:

- `memCall_correct`: the body is `call *(%rax)`, with `%rax` pointing at a cell, in the
  caller's memory, that holds the helper's address (`targetIs_mem`).
- `condCall_correct`: the body is `testq %rdi, %rdi; je .Lskip; call frames_ex_helper;
  .Lskip:`, proved by `function_correct_grun` with the body's `GRun` built by hand
  (`jcc_step` for the branch, `call_rule` on the fall-through path, `GRun.label` for the
  label).

Limits: `kstep` drives `step1`, not `gstep`. Call-free code gets its guard from
`GSpec.of_noCalls` (or `geventually_of_interp` one directive at a time), and calls get theirs
from `call_rule`. Code in a callee that itself calls
needs the same structure. A call to code outside the program is Kraken gap 4.

The proofs step each instruction once with `kstep` for an arbitrary register (`push_spec`,
`pop_spec` and others). They compose these with `FragmentSpec.seq`, by induction over the
saved registers (`pushes_spec`, `pops_spec`). The only axioms are `propext`,
`Classical.choice` and `Quot.sound`.

**Dynamic frames (`X86Asm.Frame.Dynamic`).** `enter_spec_gen` is `enter_spec` for every
configuration without realignment, dynamic ones included, of any slot area size: a probed
allocation of a page or more is proved by induction on its pages (`probeStep_spec`,
`pages_spec`, `probedAlloc_spec` in `X86Asm.Frame.Spec`; each probe rewrites a word of the
slot area with its own value).

- `FrameInvD cfg e S R ra t s` is the frame invariant of a dynamic frame: as `FrameInvS`, but
  `%rsp` is anywhere in `[B - e, B]` (`B` the slot area base; the dynamic area is
  `[%rsp, B)`, taken from the callees' reservation `Reserve e B`), and `%rbp = E - 8` always.
  `FrameInvS.toD` gives it at the end of the prologue. Static slots are addressed from `%rbp`,
  which nothing in the dynamic area changes, so `S` (the slots' contents) is preserved by every
  allocation.
- `dynAllocProg_spec`: from `%rsp = C` and `Reserve d C ⋆ F`, the allocation sequence ends with
  `%rsp = dynTarget C N k O = ((C - N) & -2^k) - O`, only `%r11` and the flags changed, and
  memory still `Reserve d C ⋆ F` (the probes are inside it and change nothing). The probe loop
  is proved by strong induction on the remaining distance (`dynLoop_run12`, from the loop's
  `jb` with the flags of its `cmpq`; `dynLoop_run` from the loop label). Side conditions: no
  borrow (`N ≤ C` and `O ≤ (C - N) & -2^k`), and the target inside the reservation `d`. A
  zero distance (`T = C`) is covered: the `je` skips every probe.
- `dynBlock_le`, `dynBlock_aligned`, `dynTarget_aligned`: the block `[T + O, T + O + N)` lies
  below the old `%rsp`, is `2^k`-aligned, and `%rsp` stays 16-aligned (`k ≥ 4`, `O % 16 = 0`).
  `dynResult_spec`: `leaq O(%rsp), %dst` gives the block.
- `FrameInvD.dynAllocProg`: an allocation whose target stays in the reservation keeps
  `FrameInvD` (every register but `%rsp` and `%r11` unchanged).
- `mark_spec`, `release_spec`, `mark_dynAlloc_release`: `mark` (save `%rsp` in an
  `%rbp`-addressed slot), an allocation, its result and `release` leave `%rsp`, `%rbp` and
  every other register but `%r11` and `%dst` as before, and memory as before (the mark slot now
  holding the old `%rsp`): release restores the mark.
- `leave_dyn_spec`: the epilogue of a dynamic frame (`leaq -8p(%rbp), %rsp`, pops) takes
  `FrameInvD` (any slot contents `S` that imply ownership of the slot area) to `AfterLeave`, so
  `function_correct_dyn`: prologue, a body that takes `FrameInvD` to `FrameInvD` (allocating
  and releasing as it likes), epilogue and `ret` go from `SysV.Call` to `SysV.Ret`, whatever
  the body left allocated, for a slot area of any size.

**Stack protector (`X86Asm.Frame.Protector`).** The guard is a separation-logic cell
`Slot g G` at `G = fsBase + 0x28`.

- `canaryStore_spec`: the canary store copies `g` into the canary slot and leaves `%r11 = 0`.
- `canaryCheckProg_rbp`, `canaryCheckProg_rsp`: the comparison leaves `%r11 = c ^ g` and sets
  `ZF` exactly when the canary `c` equals `g` (`CheckPost`), changing nothing else but the flags.
- `canaryCheck_branch`, `canaryCheck_contract` (the epilogue contract): the check followed by
  `jne fail` and code defining `fail` reaches the instruction after the `jne` when `c = g`, and
  the label `fail` (the `__stack_chk_fail` call) when `c ≠ g`.
- `canaryStore_phase`, `spTail_spec`, `function_correct_dyn_sp`: the composition for a
  protected dynamic frame, `fnProgSP cfg body fail cm` = prologue, canary store, body, check
  and `jne fail`, epilogue, `ret`, `fail:` and the `__stack_chk_fail` call (the order
  `Frame.functionWith` emits). The guard `Slot g (guardLoc t)` is in the caller's memory `R`;
  the body starts with the canary slot holding `g` (and the rest of the slot area owned,
  `CanaryRest`), may change the canary to any `c`, and must keep the guard cell and the `%fs`
  base, establishing `K c` of the canary `c` it leaves. Then for some `c` with `K c`: if `c = g`
  the procedure returns with `SysV.Ret` and the body's `Q`; otherwise it reaches the address of
  `fail`. `function_correct_dyn_sp_intact` is the case `K c := c = g` (the body keeps the
  canary): the procedure returns. What happens after the failure label (`__stack_chk_fail`
  does not return) is outside the theorem.

Not proved yet: the realigned prologue and epilogue (`andq`, and `leaq` from `%rbp`), the
static theorems (`enter_spec`, `function_correct`) for frames of a page or more (the probed
allocation itself is proved and used by the dynamic theorems), the stack protector composed
with a static frame (only the dynamic composition `function_correct_dyn_sp` is proved), and
the CFI. The harness checks them instead.

## Harness (`tests/frames/`)

`tests/frames/run.sh [COUNT] [SEED...]` runs four steps (set `TMPDIR` to move its scratch
directory):

1. `frames-gen` (`tests/FramesGen.lean`) generates random `FrameConfig`s. They cover:
   - random slots, including over-aligned ones (up to 4096), outgoing arguments, and frames of
     more than a page;
   - random callee-saved sets with duplicates;
   - leaves, frame pointers and red zones;
   - early returns (`FnPart.earlyReturn`), taken when the driver sets `frames_zero`;
   - dynamic areas with one to three mark/allocate/release cycles, of up to three pages, at
     alignments up to 4096.

   Each body is built with `Frame.function`. It clobbers the saved registers, then writes and
   checks every slot (both ends of a big slot) and its alignment. It then executes a `ud2`
   trap and checks the slots again. In the driver's first run of each case the `SIGILL`
   handler runs on the interrupted stack, so the kernel writes its signal frame just below
   `%rsp - 128`, and a red-zone frame reaching into it would be caught. In a dynamic frame,
   `%rsp` is saved in a C global before the cycles, and must equal it after each release.
   Before each `Frame.mark` the declared slot is poisoned with `%rsp - 16`, and after it the
   slot must hold `%rsp`. The slot is located independently of `mark` and `release` (which
   address it from `%rbp`): at its layout offset from the body's `%rsp`, which is `%rsp` itself
   in the cycles (no allocation live) and the copy saved in `frames_sp` for a nested mark. So
   a mark that writes nothing, or a wrong address shared by `mark` and `release`, is caught; a
   release from a poisoned slot leaves `%rsp` 16 bytes low, which the release check catches
   without crashing. Each block's alignment is checked, and its ends are checked across
   the cycle's helper call or trap. A non-leaf calls `frames_helper` with up to four
   stack-passed arguments, written at `%rsp` (in a dynamic frame, below a live block). The
   helper it calls, `frames_helper{n}`, takes exactly `n` stack arguments, so the C caller and
   callee agree on the call's arity.

   Each body records in `frames_low` the deepest stack address it uses: on entry (with the
   red-zone frame, or the word below the return address in an empty frame) and after each
   dynamic allocation. After the random cases come directed
   ones, so these paths run whatever the count and seed: two live cases (below); two
   nested-mark cases, whose second mark is taken with the first block live, at a lower `%rsp`
   (each allocation must move `%rsp` down), and whose releases are checked innermost first;
   five early returns from nontrivial frames (saves and a frame pointer, a realigned frame, a
   probed frame of more than a page, and a dynamic frame that returns early with a block
   live, so the non-final epilogue must free it, unprotected and protected with `endbr64`); and quiet dynamic leaf frames of about a page, where a skipped probe would
   show. Then
   `gen_ovf0` and `gen_ovf1` request sizes that would wrap `%rsp`: all ones, and `%rsp - 8`
   with a 32-byte outgoing area.

   A third of the dynamic frames, and two directed cases, are `live`. They allocate two blocks
   with no mark or release, write both blocks' ends, and check that the second lies wholly
   below the first. Then they call the helper (or trap) with both blocks live, check both
   again, and return without releasing them, so the epilogue must free them.
   The functions are one `X86Asm.Program` (a `.text` section, the functions as global
   function symbols sized to an end label, the driver's globals and helpers as undefined
   symbols). It must pass `Program.check`, and is printed with `Program.print`.
2. The functions are linked with `driver.c` and `trampoline.S` using gcc.
3. The driver checks:
   - Callee-saved preservation. The trampoline loads known values and compares them after
     the call. It also checks that `%rsp` after the call equals `%rsp` before it, which
     includes the live cases that return with blocks still allocated.
   - The body's own checks: slot contents and alignment, block alignment and contents, and
     `%rsp` after each release.
   - The helper call count. At each call it checks 16-byte alignment (`__builtin_dwarf_cfa`)
     and the stack arguments' values.
   - The trap count.
   - The early return. A function with an early epilogue runs a second time with
     `frames_zero` set, so it returns there, before any helper call or trap (both counts
     must be 0), with the callee-saved registers and `%rsp` restored.
   - Unwinding, from the helper and from the `SIGILL` handler of each trap, so leaves and
     red-zone frames are unwound at run time. `_Unwind_Backtrace` must pass through the
     generated function and the trampoline to its caller, recovering `%rbx`, `%rbp` and
     `%r12`–`%r15` in the trampoline's frame through the generated CFI. In the first run of
     each case the `SIGILL` handler runs on the case's stack (see above); in the probe runs
     it runs on an alternate signal stack, so signal frames never touch the case's fresh
     stack. The handler checks which stack it runs on (the address of a local) against what
     the kind of run expects, so neither mode can silently run in the other.
   - Stack-clash probes, by running each case again on a fresh `mmap`'d 1 MiB stack
     (`makecontext`), at four entry offsets within a page:
     - Every page from the one above `frames_low`'s page up to the entry's page must be
       resident afterwards (`mincore`), so no page was skipped.
     - For each of those pages below the entry's, the case is run on a fresh stack with that
       page `PROT_NONE`. The run must fault in that page (or fail to write the signal
       frame there), and no page below it may be resident at the fault. So the stack is
       touched in order, as a guard page requires.
   - The oversized allocations (`gen_ovf0`, `gen_ovf1`) must trap (`SIGILL` from the `ud2`)
     with `%rsp` unchanged. In the other runs the handler resumes only after the harness's
     in-line traps (`xorl %eax, %eax; ud2`); any other `ud2`, such as `dynAlloc`'s overflow
     trap, stops the driver with a failure.

   Removing the static allocation's page probes, the `dynAlloc` loop probes, or `dynAlloc`'s
   first probe makes these checks fail. Removing the realignment probe does not, because it is
   redundant (see "Stack-clash protection").
4. `check_cfi.py` checks the unwind rows at every instruction of every generated function
   (`gen_f*`, `gen_ovf0` and `gen_ovf1`) against an independent abstract interpretation of the
   disassembly. It checks the CFA rule, each callee-saved register rule, and the return
   address: the CIE's return-address column must be 16, its rule CFA-8, and the abstract
   memory must still hold the entry return address there (overwriting it, even if restored
   before the next run-time unwind, fails).
   - Registers hold abstract values: CFA plus an interval, a plain integer interval, or a
     distance from `%rsp` (which keeps `dynAlloc`'s loop exact, so the block's address is
     bounded). Stores invalidate every tracked word they may overlap: an exact address only
     the words it covers, an interval address every word in reach, an unknown address (any
     base register whose value is unknown) every word, the return address included. Stores
     to `%rip`-relative C globals do not touch the stack; the 8-byte values stored there are
     tracked by effective address, and a store forgets every tracked global it may overlap
     (all of them at an unknown address, and at every call). Values relative to `%rsp` are
     frozen to plain numbers when stored. Only the stack words at or above `%rsp`'s upper
     bound are kept (a signal may write below `%rsp`); across a `call` only those at or above
     `%rsp`'s upper bound plus the callee's stack-argument area (8 bytes per argument of
     `frames_helper{n}`; everything for another callee). A `call` also forgets the
     caller-saved registers. `ud2` falls through only after `xorl %eax, %eax`, as in the
     driver; a `jb` after a subtraction that certainly borrows is always taken. A `je` after
     `dynAlloc`'s `addq %rsp` (its zero-distance skip; the sum is `%rsp - CFA + x`, so zero
     only with `%rsp` at `CFA - x`) is taken with `%rsp` narrowed to `CFA - x`, and never if
     that is disjoint from `%rsp`'s interval. At a join the narrowing interval is the hull of
     both paths' (dropped if either lacks one). Without the narrowing, the skip path keeps
     `%rsp`'s interval from before the allocation, and a store into a second block after an
     over-aligned first one "may" hit the save area (issue #34). A call's callee is the symbol of its call relocation in the object file
     (`frames.o`, matched by function and offset: `R_X86_64_PLT32`/`PC32`, or
     `GOTPCREL[X]` for a call through the GOT slot, addend -4), not objdump's address
     comment, and only when the call as assembled is direct or exactly
     `call *f@GOTPCREL(%rip)` (no `addr32`, no `%eip`, no segment); only a call to exactly
     `__stack_chk_fail` does not return. Prefixes objdump prints as tokens (`notrack`, `bnd`,
     `data16`, `cs`, `ds`, and `addr32` before a call or jump, as in ld's relaxation of a GOT
     call) are dropped before an instruction is classified. `run.sh` first runs six
     self-tests. The first three are each ending in a wrong row that is reported (`CFA rule rsp+16 wrong`) exactly
     when the call is taken to return, and each checking how ld linked the call: an unrelaxed
     GOT call to a returning `__stack_chk_failx` in a shared library (reported), a GOT call to
     a trapping `__stack_chk_fail` in the executable that ld relaxes to `addr32 call` (clean),
     and an unrelaxed `%eip` GOT call to glibc's `__stack_chk_fail` (reported). The fourth (D)
     is two `dynAlloc`-style allocations, 64-aligned then 16-aligned, and a byte store into the
     second block, with r15 saved at CFA-32. It must be clean, which needs the `je` narrowing.
     The fifth (E) allocates 24 or 40 bytes, chosen by a branch, then makes the same store. It
     must be clean, which needs the join to keep the hull. The sixth (F) makes a zero-size
     allocation from a 16-aligned `%rsp`, so the skip is really taken, to a row (rbp at CFA-24)
     that only the skip reaches. It must be reported, which fails if the checker drops
     zero-distance skips.
   - The rows are computed from the raw CFA instructions (`readelf --debug-dump=frames`).
     This keeps a register with no rule (unchanged) distinct from an explicit
     `DW_CFA_undefined`, which is an error; `frames-interp` prints `u` for both.
   - It catches mutated CFI: a wrong offset, a missing `.cfi_restore`, a wrong CFA register
     (also in `gen_ovf0`), an added `.cfi_undefined`, a return-address column other than 16,
     or an overwritten return address (also through a register the checker cannot resolve).

CI runs 150 cases × 4 seeds (1, 2, 22 and 44: the last two generate an empty leaf frame,
whose entry `frames_low` mark records `%rsp - 8`, since `leaq (%rsp)` would take the
return-address slot's address, which the shadow-stack check refuses). Nightly runs ten fresh seeds of 2000 cases.
The frames harness also generates protected frames (`stackProtector`, with early protected
epilogues), functions starting with `endbr64`, and constant `dynAlloc` sizes, and runs the
hardening checks (`Hardening.shstkIssues`, `Hardening.protectorIssues`) on every function.

**Dynamic stack (`tests/dynstack/run.sh [quick|long] [SEED...]`).** `dynstack-gen` emits, through
`emit`, dynamic-frame functions in each code model (`-no-pie`, PIE, a shared library loaded by
a PIE); the C driver runs VLA-style loops (mark, allocate, release, many times: `%rsp` must come
back), `alloca` lifetimes (blocks live until the return, then freed by the epilogue), unwinding
through dynamic frames, and the guard-page checks above. CI runs `quick`, nightly `long`.

**Hardening (`tests/hardening/run.sh`).** `GNU_STACK` is non-executable in every object and
linked output; the CET note is IBT+SHSTK on compatible objects, IBT alone with an incompatible
function, absent without `--cet`, and ANDed at link with C objects compiled with and without
`-fcf-protection`; every indirect-branch target in linked CET outputs starts with `endbr64`;
protected functions return normally with an intact canary and abort through `__stack_chk_fail`
(glibc's, and the driver's own) on an overflow, with and without a frame pointer and in a
dynamic frame.

**Block invariants (`tests/BlockInvariantsTests.lean`, in `lake test`).** Each frame block
(enter, the epilogues, mark, release, dynAlloc/alloca, the canary store and check) runs in
Kraken's executable semantics from random states, in dynamic and protected configurations:
registers outside the declared clobbers are unchanged, no byte outside the block's write region
changes, the result is as specified (the `dynTarget` formula, alignment, release restoring the
mark, `ZF` iff the canary is intact and the failure label reached exactly when it is not), and
the CFI rows match the frame at every instruction boundary. `LXA_BLOCK_STATES` and
`LXA_BLOCK_SEED` vary it; nightly runs 3000 states.
