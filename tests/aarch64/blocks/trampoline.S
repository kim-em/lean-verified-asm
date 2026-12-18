/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * void blocks_call(void)
 *
 * Saves the callee-saved registers and the frame record and records its own sp in
 * blocks_saved_sp; sets NZCV from blocks_nzcv_in; when blocks_use_sp is nonzero, sets sp to
 * blocks_sp_in (an sp-based block's base); records the sp the block is entered with in
 * blocks_sp_call; loads x0-x29 from blocks_in; calls *blocks_fn (blr x30: x30 is the only
 * register the block may not see a test value in, since `ret` needs it). After the call it stores
 * x0-x29 in blocks_out[0..29], NZCV in blocks_out[30] and the sp after the call in
 * blocks_out[31], then puts sp back from blocks_saved_sp and restores. Nothing between the msr
 * and the mrs writes the flags (adrp, ldr, ldp, mov to and from sp, cbz, blr, stp).
 *
 * blocks_misalign: leaves sp misaligned by 8 and loads through it, at blocks_misalign_load (the
 * native SIGBUS self-test, which requires SIGBUS at that load; QEMU user mode never faults on it).
 */
	.text
	.globl blocks_call
	.type blocks_call, %function
blocks_call:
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
	adrp x9, blocks_saved_sp
	mov x10, sp
	str x10, [x9, :lo12:blocks_saved_sp]
	adrp x9, blocks_nzcv_in
	ldr x10, [x9, :lo12:blocks_nzcv_in]
	msr nzcv, x10
	adrp x9, blocks_use_sp
	ldr w10, [x9, :lo12:blocks_use_sp]
	cbz w10, 1f
	adrp x9, blocks_sp_in
	ldr x10, [x9, :lo12:blocks_sp_in]
	mov sp, x10
1:	mov x10, sp
	adrp x9, blocks_sp_call
	str x10, [x9, :lo12:blocks_sp_call]
	adrp x30, blocks_in
	add x30, x30, :lo12:blocks_in
	ldp x0, x1, [x30]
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
	adrp x30, blocks_fn
	ldr x30, [x30, :lo12:blocks_fn]
	blr x30
	adrp x30, blocks_out
	add x30, x30, :lo12:blocks_out
	stp x0, x1, [x30]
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
	mov x1, sp
	stp x0, x1, [x30, #240]
	adrp x9, blocks_saved_sp
	ldr x10, [x9, :lo12:blocks_saved_sp]
	mov sp, x10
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
	.size blocks_call, .-blocks_call

	.globl blocks_misalign
	.type blocks_misalign, %function
blocks_misalign:
	sub sp, sp, #8
	.globl blocks_misalign_load
blocks_misalign_load:
	ldr x0, [sp]
	add sp, sp, #8
	ret
	.size blocks_misalign, .-blocks_misalign
	.section .note.GNU-stack,"",%progbits
