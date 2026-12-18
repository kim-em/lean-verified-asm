/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * void bt_call(void)
 *
 * The AArch64 builtins and select harness's trampoline (milestone 19, step 19.3). Saves the
 * callee-saved registers (x19-x28, d8-d15) and the frame record, records its own sp in
 * bt_saved_sp, TPIDR_EL0 in bt_saved_tpidr and the address the call returns to in bt_ret; sets
 * NZCV from bt_nzcv_in (`msr nzcv`); moves sp down by bt_sp_off (0, or 8 for the driver's
 * self-test of its sp check) and records the sp the block is entered with in bt_sp_call; loads
 * d8-d15 from bt_vin (the callee-saved halves of v8-v15) and then, if bt_v_clobber is nonzero
 * (the driver's self-test of its d8-d15 check), puts it in d9; loads x0-x29 from bt_in; calls
 * *bt_fn (blr x30: x30 is the only register the block may not see a test value in, since `ret`
 * needs it).
 *
 * After the call, x30 is parked in TPIDR_EL0 (no memory access, so a misaligned sp cannot
 * fault), then x0-x29 go to bt_out[0..29], NZCV to bt_out[30], the sp after the call to
 * bt_out[31] and x30 to bt_out[32], and d8-d15 to bt_vout; TPIDR_EL0 and sp are put back and the
 * registers, d8-d15 included, restored to the caller's. Nothing between the msr and the mrs
 * writes the flags (adrp, add and sub without `s`, ldr, ldp, mov to and from sp, cbz, fmov, blr,
 * msr and mrs of TPIDR_EL0, stp). Nothing in between reads TPIDR_EL0 or thread-local storage
 * either.
 *
 * bt_misalign: leaves sp misaligned by 8 and loads through it (the native SIGBUS self-test;
 * QEMU user mode never faults on it).
 */
	.text
	.globl bt_call
	.type bt_call, %function
bt_call:
	.cfi_startproc
	stp x29, x30, [sp, #-160]!
	.cfi_def_cfa_offset 160
	.cfi_offset 29, -160
	.cfi_offset 30, -152
	stp x19, x20, [sp, #16]
	.cfi_offset 19, -144
	.cfi_offset 20, -136
	stp x21, x22, [sp, #32]
	.cfi_offset 21, -128
	.cfi_offset 22, -120
	stp x23, x24, [sp, #48]
	.cfi_offset 23, -112
	.cfi_offset 24, -104
	stp x25, x26, [sp, #64]
	.cfi_offset 25, -96
	.cfi_offset 26, -88
	stp x27, x28, [sp, #80]
	.cfi_offset 27, -80
	.cfi_offset 28, -72
	stp d8, d9, [sp, #96]
	.cfi_offset 72, -64
	.cfi_offset 73, -56
	stp d10, d11, [sp, #112]
	.cfi_offset 74, -48
	.cfi_offset 75, -40
	stp d12, d13, [sp, #128]
	.cfi_offset 76, -32
	.cfi_offset 77, -24
	stp d14, d15, [sp, #144]
	.cfi_offset 78, -16
	.cfi_offset 79, -8
	adrp x9, bt_saved_sp
	mov x10, sp
	str x10, [x9, :lo12:bt_saved_sp]
	mrs x10, tpidr_el0
	adrp x9, bt_saved_tpidr
	str x10, [x9, :lo12:bt_saved_tpidr]
	adr x10, 2f
	adrp x9, bt_ret
	str x10, [x9, :lo12:bt_ret]
	adrp x9, bt_nzcv_in
	ldr x10, [x9, :lo12:bt_nzcv_in]
	msr nzcv, x10
	adrp x9, bt_sp_off
	ldr x10, [x9, :lo12:bt_sp_off]
	mov x11, sp
	sub x11, x11, x10
	mov sp, x11
	adrp x9, bt_sp_call
	str x11, [x9, :lo12:bt_sp_call]
	adrp x30, bt_vin
	add x30, x30, :lo12:bt_vin
	ldp d8, d9, [x30]
	ldp d10, d11, [x30, #16]
	ldp d12, d13, [x30, #32]
	ldp d14, d15, [x30, #48]
	adrp x30, bt_v_clobber
	ldr x10, [x30, :lo12:bt_v_clobber]
	cbz x10, 1f
	fmov d9, x10
1:	adrp x30, bt_in
	add x30, x30, :lo12:bt_in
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
	adrp x30, bt_fn
	ldr x30, [x30, :lo12:bt_fn]
	blr x30
2:	msr tpidr_el0, x30
	adrp x30, bt_out
	add x30, x30, :lo12:bt_out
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
	mrs x0, tpidr_el0
	str x0, [x30, #256]
	adrp x30, bt_vout
	add x30, x30, :lo12:bt_vout
	stp d8, d9, [x30]
	stp d10, d11, [x30, #16]
	stp d12, d13, [x30, #32]
	stp d14, d15, [x30, #48]
	adrp x9, bt_saved_tpidr
	ldr x10, [x9, :lo12:bt_saved_tpidr]
	msr tpidr_el0, x10
	adrp x9, bt_saved_sp
	ldr x10, [x9, :lo12:bt_saved_sp]
	mov sp, x10
	ldp d14, d15, [sp, #144]
	ldp d12, d13, [sp, #128]
	ldp d10, d11, [sp, #112]
	ldp d8, d9, [sp, #96]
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
	.cfi_restore 72
	.cfi_restore 73
	.cfi_restore 74
	.cfi_restore 75
	.cfi_restore 76
	.cfi_restore 77
	.cfi_restore 78
	.cfi_restore 79
	ldp x29, x30, [sp], #160
	.cfi_restore 29
	.cfi_restore 30
	.cfi_def_cfa_offset 0
	ret
	.cfi_endproc
	.size bt_call, .-bt_call

	.globl bt_misalign
	.type bt_misalign, %function
bt_misalign:
	sub sp, sp, #8
	ldr x0, [sp]
	add sp, sp, #8
	ret
	.size bt_misalign, .-bt_misalign
	.section .note.GNU-stack,"",%progbits
