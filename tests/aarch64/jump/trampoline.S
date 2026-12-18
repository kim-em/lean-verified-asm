/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The jump-table harness's trampoline (tests/aarch64/jump-harness.sh, driver.c).
 *
 * void jh_call(void *fn): loads x0-x29 from jh_in[0..29] and NZCV from jh_in[30] (bits 31:28),
 * calls fn with blr x30, and stores x0-x29 into jh_out[0..29], NZCV into jh_out[30], the
 * callee's sp change (sp at its return minus sp at the call) into jh_out[31], x30 at the return
 * into jh_out[32], the call's return address into jh_out[33], and d8-d15 (the callee-saved
 * halves of v8-v15, entered with jh_in[34..41]) into jh_out[34..41]. Every register a switch may
 * not write is then compared by driver.c. x19-x30, d8-d15 and sp are saved in jh_save, not on the
 * stack, so that a callee returning with sp moved is reported rather than fatal; they are
 * restored from there. jh_entry[0] and jh_entry[1] receive the index and NZCV the callee is
 * entered with: x0 itself, stored from the one load that gives the call its argument, and the
 * flags read back after they are set, so that driver.c counts and checks the inputs actually run.
 */
	.text
	.p2align 2
	.globl jh_call
	.type jh_call, %function
jh_call:
	adrp x9, jh_save
	add x9, x9, :lo12:jh_save
	stp x19, x20, [x9, #0]
	stp x21, x22, [x9, #16]
	stp x23, x24, [x9, #32]
	stp x25, x26, [x9, #48]
	stp x27, x28, [x9, #64]
	stp x29, x30, [x9, #80]
	mov x10, sp
	stp x10, x0, [x9, #96]
	stp d8, d9, [x9, #112]
	stp d10, d11, [x9, #128]
	stp d12, d13, [x9, #144]
	stp d14, d15, [x9, #160]
	adrp x30, jh_in
	add x30, x30, :lo12:jh_in
	// The callee, kept in jh_in[33] (an output slot) so that it is loaded last, into x30.
	ldr x1, [x9, #104]
	str x1, [x30, #264]
	ldp d8, d9, [x30, #272]
	ldp d10, d11, [x30, #288]
	ldp d12, d13, [x30, #304]
	ldp d14, d15, [x30, #320]
	ldr x1, [x30, #240]
	msr nzcv, x1
	// What the callee is entered with: x0, loaded once here and not written again before the
	// call, and NZCV read back now (nothing below sets the flags).
	ldr x0, [x30]
	mrs x1, nzcv
	adrp x2, jh_entry
	add x2, x2, :lo12:jh_entry
	stp x0, x1, [x2]
	ldr x29, [x30, #232]
	ldp x27, x28, [x30, #216]
	ldp x25, x26, [x30, #200]
	ldp x23, x24, [x30, #184]
	ldp x21, x22, [x30, #168]
	ldp x19, x20, [x30, #152]
	ldp x17, x18, [x30, #136]
	ldp x15, x16, [x30, #120]
	ldp x13, x14, [x30, #104]
	ldp x11, x12, [x30, #88]
	ldp x9, x10, [x30, #72]
	ldp x7, x8, [x30, #56]
	ldp x5, x6, [x30, #40]
	ldp x3, x4, [x30, #24]
	ldp x1, x2, [x30, #8]
	ldr x30, [x30, #264]
	blr x30
	// Nothing below sets the flags before they are read, or writes x30.
1:	str x0, [sp, #-16]!
	adrp x0, jh_out
	add x0, x0, :lo12:jh_out
	stp x1, x2, [x0, #8]
	stp x3, x4, [x0, #24]
	stp x5, x6, [x0, #40]
	stp x7, x8, [x0, #56]
	stp x9, x10, [x0, #72]
	stp x11, x12, [x0, #88]
	stp x13, x14, [x0, #104]
	stp x15, x16, [x0, #120]
	stp x17, x18, [x0, #136]
	stp x19, x20, [x0, #152]
	stp x21, x22, [x0, #168]
	stp x23, x24, [x0, #184]
	stp x25, x26, [x0, #200]
	stp x27, x28, [x0, #216]
	str x29, [x0, #232]
	mrs x1, nzcv
	str x1, [x0, #240]
	str x30, [x0, #256]
	adr x1, 1b
	str x1, [x0, #264]
	stp d8, d9, [x0, #272]
	stp d10, d11, [x0, #288]
	stp d12, d13, [x0, #304]
	stp d14, d15, [x0, #320]
	ldr x1, [sp], #16
	str x1, [x0]
	mov x1, sp
	adrp x9, jh_save
	add x9, x9, :lo12:jh_save
	ldr x2, [x9, #96]
	sub x1, x1, x2
	str x1, [x0, #248]
	mov sp, x2
	ldp d8, d9, [x9, #112]
	ldp d10, d11, [x9, #128]
	ldp d12, d13, [x9, #144]
	ldp d14, d15, [x9, #160]
	ldp x19, x20, [x9, #0]
	ldp x21, x22, [x9, #16]
	ldp x23, x24, [x9, #32]
	ldp x25, x26, [x9, #48]
	ldp x27, x28, [x9, #64]
	ldp x29, x30, [x9, #80]
	ret
	.size jh_call, . - jh_call

	.bss
	.p2align 4
	.globl jh_in
	.hidden jh_in
	.type jh_in, %object
	.size jh_in, 336
jh_in:
	.zero 336
	.globl jh_out
	.hidden jh_out
	.type jh_out, %object
	.size jh_out, 336
jh_out:
	.zero 336
	.type jh_save, %object
	.size jh_save, 176
jh_save:
	.zero 176
	.globl jh_entry
	.hidden jh_entry
	.type jh_entry, %object
	.size jh_entry, 16
jh_entry:
	.zero 16

	.section .note.GNU-stack,"",@progbits
