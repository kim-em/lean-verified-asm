/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The hand-written stubs of the AArch64 calls and varargs harness (tests/aarch64/calls-harness.sh;
 * milestone 17, step 17.9). `struct a64_regs` (harness.h) is the layout of a capture: x0-x8 at 0,
 * the entry sp at 72, q0-q7 at 80, then A64_STK bytes copied from the entry sp upwards at 208.
 * Every stub uses only x16, x17, q16 and q17 before it has captured the registers, none of which
 * carries an argument.
 *
 * a64_bstub: records the registers and the incoming stack area in a64_cap, before any C code
 *   runs, and branches to *a64_btarget with every argument register, sp and x30 unchanged (the
 *   entry of each GCC callee of directions B and C, so the harness reads the pointers and the
 *   stack arguments actually passed).
 * a64_estub: the same into a64_ecap, branching to *a64_etarget (the entry of each generated
 *   variadic callee of direction C, so the harness compares its GP save area with the entry
 *   registers).
 * a64_rec: the recording callee of direction A's prediction-only variant: records like a64_bstub,
 *   calls *a64_rec_check (which checks the capture while the caller's by-reference copies are
 *   still live), copies a64_rec_retsize bytes of a64_rec_retmem to where the captured
 *   x<a64_rec_resreg> (the predicted result register) points, and returns with x0 and
 *   x1 from a64_rec_x.
 * a64_helper: the helper the non-leaf generated callees of direction A call: passes its entry sp
 *   to a64_helper_c (harness.c: the sp alignment check and the unwinding check), then returns with
 *   x0-x17 poisoned, x8 included, so a callee that kept its result pointer in x8 across the call
 *   writes through a wrong one.
 * a64_replay(fn, state): the oracle's call: loads x0-x8 and q0-q7 from *state, copies A64_RSTK
 *   bytes of its stack image to a fresh area at sp, and calls fn, recording its sp at the call
 *   in a64_replay_sp (lowered by a64_replay_skew, 0 but under `--mutate spSkew`).
 * a64_skew_helper, a64_skew_bstub, a64_skew_estub: for the harness's self-test only
 *   (`--mutate spSkew`), call a64_helper, a64_bstub or a64_estub with sp 8 bytes below a 16-byte
 *   boundary (x0-x8 unchanged), so that the entry sp checks of the callees must fail. A generated function cannot misalign sp itself
 *   (Frame.function refuses a body that writes sp).
 */
#define A64_STK 512
#define A64_RSTK 256
	.text

	.macro CAPTURE cap=a64_cap
	adrp x16, \cap
	add x16, x16, :lo12:\cap
	stp x0, x1, [x16, #0]
	stp x2, x3, [x16, #16]
	stp x4, x5, [x16, #32]
	stp x6, x7, [x16, #48]
	mov x17, sp
	stp x8, x17, [x16, #64]
	stp q0, q1, [x16, #80]
	stp q2, q3, [x16, #112]
	stp q4, q5, [x16, #144]
	stp q6, q7, [x16, #176]
	add x16, x16, #208
	.set off, 0
	.rept A64_STK / 32
	ldp q16, q17, [x17, #off]
	stp q16, q17, [x16, #off]
	.set off, off + 32
	.endr
	.endm

	.globl a64_bstub
	.hidden a64_bstub
	.type a64_bstub, %function
a64_bstub:
	CAPTURE
	adrp x16, a64_btarget
	ldr x16, [x16, :lo12:a64_btarget]
	br x16
	.size a64_bstub, .-a64_bstub

	.globl a64_estub
	.hidden a64_estub
	.type a64_estub, %function
a64_estub:
	CAPTURE a64_ecap
	adrp x16, a64_etarget
	ldr x16, [x16, :lo12:a64_etarget]
	br x16
	.size a64_estub, .-a64_estub

	.globl a64_rec
	.hidden a64_rec
	.type a64_rec, %function
a64_rec:
	.cfi_startproc
	CAPTURE
	stp x29, x30, [sp, #-32]!
	.cfi_def_cfa_offset 32
	.cfi_offset 29, -32
	.cfi_offset 30, -24
	mov x29, sp
	adrp x16, a64_rec_check
	ldr x16, [x16, :lo12:a64_rec_check]
	blr x16
	adrp x9, a64_rec_retsize
	ldr x10, [x9, :lo12:a64_rec_retsize]
	cbz x10, 2f
	adrp x11, a64_rec_retmem
	add x11, x11, :lo12:a64_rec_retmem
	/* The result pointer: the captured x<a64_rec_resreg> (0-8), the predicted register. */
	adrp x9, a64_rec_resreg
	ldr x12, [x9, :lo12:a64_rec_resreg]
	adrp x9, a64_cap
	add x9, x9, :lo12:a64_cap
	ldr x12, [x9, x12, lsl #3]
1:	ldrb w13, [x11], #1
	strb w13, [x12], #1
	subs x10, x10, #1
	b.ne 1b
2:	adrp x9, a64_rec_x
	add x9, x9, :lo12:a64_rec_x
	ldp x0, x1, [x9]
	ldp x29, x30, [sp], #32
	.cfi_restore 29
	.cfi_restore 30
	.cfi_def_cfa_offset 0
	ret
	.cfi_endproc
	.size a64_rec, .-a64_rec

	.globl a64_helper
	.hidden a64_helper
	.type a64_helper, %function
a64_helper:
	.cfi_startproc
	stp x29, x30, [sp, #-16]!
	.cfi_def_cfa_offset 16
	.cfi_offset 29, -16
	.cfi_offset 30, -8
	mov x29, sp
	add x0, sp, #16
	bl a64_helper_c
	ldp x29, x30, [sp], #16
	.cfi_restore 29
	.cfi_restore 30
	.cfi_def_cfa_offset 0
	.irp r, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17
	movz x\r, #0xdead, lsl #48
	movk x\r, #(0xb000 + \r)
	.endr
	ret
	.cfi_endproc
	.size a64_helper, .-a64_helper

	.globl a64_replay
	.hidden a64_replay
	.type a64_replay, %function
a64_replay:
	.cfi_startproc
	stp x29, x30, [sp, #-32]!
	.cfi_def_cfa_offset 32
	.cfi_offset 29, -32
	.cfi_offset 30, -24
	mov x29, sp
	.cfi_def_cfa_register 29
	stp x19, x20, [sp, #16]
	.cfi_offset 19, -16
	.cfi_offset 20, -8
	mov x19, x0
	mov x20, x1
	sub sp, sp, #A64_RSTK
	mov x10, sp
	add x11, x20, #208
	mov x12, #A64_RSTK
1:	ldp x13, x14, [x11], #16
	stp x13, x14, [x10], #16
	subs x12, x12, #16
	b.ne 1b
	ldp q0, q1, [x20, #80]
	ldp q2, q3, [x20, #112]
	ldp q4, q5, [x20, #144]
	ldp q6, q7, [x20, #176]
	ldp x0, x1, [x20, #0]
	ldp x2, x3, [x20, #16]
	ldp x4, x5, [x20, #32]
	ldp x6, x7, [x20, #48]
	ldr x8, [x20, #64]
	/* sp at the callee's entry, lowered by a64_replay_skew (the harness's self-test). */
	adrp x16, a64_replay_skew
	ldr x16, [x16, :lo12:a64_replay_skew]
	sub sp, sp, x16
	mov x17, sp
	adrp x16, a64_replay_sp
	str x17, [x16, :lo12:a64_replay_sp]
	blr x19
	mov sp, x29
	ldp x19, x20, [sp, #16]
	.cfi_restore 19
	.cfi_restore 20
	ldp x29, x30, [sp], #32
	.cfi_restore 29
	.cfi_restore 30
	.cfi_def_cfa 31, 0
	ret
	.cfi_endproc
	.size a64_replay, .-a64_replay
	.globl a64_skew_helper
	.hidden a64_skew_helper
	.type a64_skew_helper, %function
a64_skew_helper:
	.cfi_startproc
	stp x29, x30, [sp, #-16]!
	.cfi_def_cfa_offset 16
	.cfi_offset 29, -16
	.cfi_offset 30, -8
	mov x29, sp
	.cfi_def_cfa_register 29
	sub sp, sp, #8
	bl a64_helper
	mov sp, x29
	.cfi_def_cfa_register 31
	ldp x29, x30, [sp], #16
	.cfi_restore 29
	.cfi_restore 30
	.cfi_def_cfa_offset 0
	ret
	.cfi_endproc
	.size a64_skew_helper, .-a64_skew_helper

	.globl a64_skew_bstub
	.hidden a64_skew_bstub
	.type a64_skew_bstub, %function
a64_skew_bstub:
	.cfi_startproc
	stp x29, x30, [sp, #-16]!
	.cfi_def_cfa_offset 16
	.cfi_offset 29, -16
	.cfi_offset 30, -8
	mov x29, sp
	.cfi_def_cfa_register 29
	sub sp, sp, #8
	bl a64_bstub
	mov sp, x29
	.cfi_def_cfa_register 31
	ldp x29, x30, [sp], #16
	.cfi_restore 29
	.cfi_restore 30
	.cfi_def_cfa_offset 0
	ret
	.cfi_endproc
	.size a64_skew_bstub, .-a64_skew_bstub
	.globl a64_skew_estub
	.hidden a64_skew_estub
	.type a64_skew_estub, %function
a64_skew_estub:
	.cfi_startproc
	stp x29, x30, [sp, #-16]!
	.cfi_def_cfa_offset 16
	.cfi_offset 29, -16
	.cfi_offset 30, -8
	mov x29, sp
	.cfi_def_cfa_register 29
	sub sp, sp, #8
	bl a64_estub
	mov sp, x29
	.cfi_def_cfa_register 31
	ldp x29, x30, [sp], #16
	.cfi_restore 29
	.cfi_restore 30
	.cfi_def_cfa_offset 0
	ret
	.cfi_endproc
	.size a64_skew_estub, .-a64_skew_estub
	.section .note.GNU-stack,"",%progbits
