/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * void atomics_call(void (*fn)(void), const uint64_t in[31], uint64_t out[33])
 *
 * The atomics harness's reentrant call (tests/aarch64/atomics/driver.c): it keeps no state but
 * its own frame, so any number of threads may use it at once. It saves the callee-saved
 * registers and the frame record, stores the sp the block will be entered with in out[32], sets
 * NZCV from in[30], loads x0-x29 from in[0..29] (x30 holds `in`, then fn), and calls fn (blr x30:
 * x30 is the only register the block may not see a test value in, since `ret` needs it). After
 * the call it stores x0-x29 in out[0..29], NZCV in out[30] and the sp after the call in out[31]
 * (x30, free after the call, holds `out`), then restores and returns. Nothing between the msr and
 * the call, or between the call and the mrs, writes the flags (ldr, ldp, stp, blr).
 */
	.text
	.globl atomics_call
	.type atomics_call, %function
	.p2align 2
atomics_call:
	.cfi_startproc
	stp x29, x30, [sp, #-112]!
	.cfi_def_cfa_offset 112
	.cfi_offset 29, -112
	.cfi_offset 30, -104
	mov x29, sp
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	.cfi_offset 19, -96
	.cfi_offset 20, -88
	.cfi_offset 21, -80
	.cfi_offset 22, -72
	.cfi_offset 23, -64
	.cfi_offset 24, -56
	.cfi_offset 25, -48
	.cfi_offset 26, -40
	.cfi_offset 27, -32
	.cfi_offset 28, -24
	stp x2, x0, [sp, #96]          /* out, fn */
	mov x9, sp
	str x9, [x2, #256]             /* out[32]: the sp the block is entered with */
	mov x30, x1
	ldr x0, [x30, #240]
	msr nzcv, x0
	ldp x0, x1, [x30, #0]
	ldp x2, x3, [x30, #16]
	ldp x4, x5, [x30, #32]
	ldp x6, x7, [x30, #48]
	ldp x8, x9, [x30, #64]
	ldp x10, x11, [x30, #80]
	ldp x12, x13, [x30, #96]
	ldp x14, x15, [x30, #112]
	ldp x16, x17, [x30, #128]
	ldp x18, x19, [x30, #144]
	ldp x20, x21, [x30, #160]
	ldp x22, x23, [x30, #176]
	ldp x24, x25, [x30, #192]
	ldp x26, x27, [x30, #208]
	ldp x28, x29, [x30, #224]
	ldr x30, [sp, #104]
	blr x30
	ldr x30, [sp, #96]
	stp x0, x1, [x30, #0]
	stp x2, x3, [x30, #16]
	stp x4, x5, [x30, #32]
	stp x6, x7, [x30, #48]
	stp x8, x9, [x30, #64]
	stp x10, x11, [x30, #80]
	stp x12, x13, [x30, #96]
	stp x14, x15, [x30, #112]
	stp x16, x17, [x30, #128]
	stp x18, x19, [x30, #144]
	stp x20, x21, [x30, #160]
	stp x22, x23, [x30, #176]
	stp x24, x25, [x30, #192]
	stp x26, x27, [x30, #208]
	stp x28, x29, [x30, #224]
	mrs x0, nzcv
	str x0, [x30, #240]
	mov x0, sp
	str x0, [x30, #248]
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #112
	.cfi_def_cfa_offset 0
	.cfi_restore 29
	.cfi_restore 30
	ret
	.cfi_endproc
	.size atomics_call, .-atomics_call
	.section .note.GNU-stack,"",@progbits
