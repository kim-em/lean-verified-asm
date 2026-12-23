/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * void frames_call(void (*fn)(void), const uint64_t vals[11], uint64_t out[15],
 *                  const uint64_t args[9])
 *
 * Saves the callee-saved registers and the frame record, loads x19-x29 from vals and x0-x8
 * from args, records the entry sp of fn in frames_top, calls fn, and stores in out x19-x29 and
 * x30 after the call, the call's return address, sp after the call, and the marker 0x5eed
 * (out[14]: the snapshot was written by this call); then puts sp back from
 * frames_top (so a function that returned with sp wrong is reported, not crashed on) and
 * restores. No frame pointer: x29 is one of the registers under test, so the CFA is sp-based.
 *
 * frames_helper0 .. frames_helper4: the helpers the generated functions call, taking 8 register
 * arguments (x0 = the case) and 0..4 stack arguments. Each passes its entry sp, its number of
 * stack arguments and the caller's x19 (a dynamic case's live block, against which the driver
 * checks that sp) to frames_helper_common (driver.c), by a tail branch, so x30 still holds the
 * return address into the generated function, and the unwinder goes from
 * frames_helper_common's frame straight to it.
 *
 * frames_noop: returns (the driver's RA-state control calls it to learn frames_top); frames_ret
 * is the call's return address from fn.
 *
 * frames_misalign: leaves sp misaligned by 8 and loads through it (the native SIGBUS self-test;
 * QEMU user mode never faults on it).
 */
	.text
	.globl frames_call
	.type frames_call, %function
frames_call:
	.cfi_startproc
	stp x29, x30, [sp, #-96]!
	.cfi_def_cfa_offset 96
	.cfi_offset 29, -96
	.cfi_offset 30, -88
	stp x19, x20, [sp, #16]
	.cfi_offset 19, -80
	.cfi_offset 20, -72
	stp x21, x22, [sp, #32]
	.cfi_offset 21, -64
	.cfi_offset 22, -56
	stp x23, x24, [sp, #48]
	.cfi_offset 23, -48
	.cfi_offset 24, -40
	stp x25, x26, [sp, #64]
	.cfi_offset 25, -32
	.cfi_offset 26, -24
	stp x27, x28, [sp, #80]
	.cfi_offset 27, -16
	.cfi_offset 28, -8
	adrp x11, frames_out
	str x2, [x11, :lo12:frames_out]
	mov x9, x0
	mov x10, x3
	ldp x19, x20, [x1]
	ldp x21, x22, [x1, #16]
	ldp x23, x24, [x1, #32]
	ldp x25, x26, [x1, #48]
	ldp x27, x28, [x1, #64]
	ldr x29, [x1, #80]
	ldp x0, x1, [x10]
	ldp x2, x3, [x10, #16]
	ldp x4, x5, [x10, #32]
	ldp x6, x7, [x10, #48]
	ldr x8, [x10, #64]
	adrp x11, frames_top
	mov x12, sp
	str x12, [x11, :lo12:frames_top]
	blr x9
	.globl frames_ret
	.hidden frames_ret
frames_ret:
1:	adr x10, 1b
	mov x12, sp
	adrp x11, frames_out
	ldr x11, [x11, :lo12:frames_out]
	stp x19, x20, [x11]
	stp x21, x22, [x11, #16]
	stp x23, x24, [x11, #32]
	stp x25, x26, [x11, #48]
	stp x27, x28, [x11, #64]
	stp x29, x30, [x11, #80]
	stp x10, x12, [x11, #96]
	mov x10, #0x5eed
	str x10, [x11, #112]
	adrp x11, frames_top
	ldr x12, [x11, :lo12:frames_top]
	mov sp, x12
	ldp x27, x28, [sp, #80]
	ldp x25, x26, [sp, #64]
	ldp x23, x24, [sp, #48]
	ldp x21, x22, [sp, #32]
	ldp x19, x20, [sp, #16]
	.cfi_restore 19
	.cfi_restore 20
	.cfi_restore 21
	.cfi_restore 22
	.cfi_restore 23
	.cfi_restore 24
	.cfi_restore 25
	.cfi_restore 26
	.cfi_restore 27
	.cfi_restore 28
	ldp x29, x30, [sp], #96
	.cfi_restore 29
	.cfi_restore 30
	.cfi_def_cfa_offset 0
	ret
	.cfi_endproc
	.size frames_call, .-frames_call

	.macro HELPER n
	.globl frames_helper\n
	.type frames_helper\n, %function
frames_helper\n:
	.cfi_startproc
	mov x1, #\n
	mov x2, sp
	mov x3, x19
	b frames_helper_common
	.cfi_endproc
	.size frames_helper\n, .-frames_helper\n
	.endm
	HELPER 0
	HELPER 1
	HELPER 2
	HELPER 3
	HELPER 4

	.globl frames_noop
	.type frames_noop, %function
frames_noop:
	ret
	.size frames_noop, .-frames_noop

	.globl frames_misalign
	.type frames_misalign, %function
frames_misalign:
	sub sp, sp, #8
	ldr x0, [sp]
	add sp, sp, #8
	ret
	.size frames_misalign, .-frames_misalign
	.section .note.GNU-stack,"",%progbits
