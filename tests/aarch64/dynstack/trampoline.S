/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * uint64_t dyn_call(void *fn, uint64_t a0, uint64_t a1, uint64_t a2,
 *                   const uint64_t vals[10], uint64_t out[10])
 *
 * Saves the callee-saved registers and the frame record, loads x19-x28 from vals, records the
 * entry sp of fn in dyn_top (the CFA of fn), calls fn(a0, a1, a2), sets dyn_bad to 1 if sp after
 * the return differs from dyn_top (else 0), stores x19-x28 after the call in out, then puts sp
 * back from dyn_top (so a function that returned with sp wrong is reported, not crashed on) and
 * restores. The CFA is sp-based: the unwinder finds dyn_call's frame from fn's CFA, and x19-x28
 * of dyn_call's frame are the values fn's CFI says it saved.
 *
 * dyn_bad_sp and dyn_bad_reg, the trampoline's own negative controls: one returns with sp 16
 * below its entry sp, the other with x19 changed.
 */
	.text
	.globl dyn_call
	.hidden dyn_call
	.type dyn_call, %function
	.p2align 2
dyn_call:
	.cfi_startproc
	stp x29, x30, [sp, #-112]!
	.cfi_def_cfa_offset 112
	.cfi_offset 29, -112
	.cfi_offset 30, -104
	stp x19, x20, [sp, #16]
	.cfi_offset 19, -96
	.cfi_offset 20, -88
	stp x21, x22, [sp, #32]
	.cfi_offset 21, -80
	.cfi_offset 22, -72
	stp x23, x24, [sp, #48]
	.cfi_offset 23, -64
	.cfi_offset 24, -56
	stp x25, x26, [sp, #64]
	.cfi_offset 25, -48
	.cfi_offset 26, -40
	stp x27, x28, [sp, #80]
	.cfi_offset 27, -32
	.cfi_offset 28, -24
	str x5, [sp, #96]
	mov x9, x0
	ldp x19, x20, [x4]
	ldp x21, x22, [x4, #16]
	ldp x23, x24, [x4, #32]
	ldp x25, x26, [x4, #48]
	ldp x27, x28, [x4, #64]
	mov x0, x1
	mov x1, x2
	mov x2, x3
	adrp x11, dyn_top
	mov x12, sp
	str x12, [x11, :lo12:dyn_top]
	blr x9
	mov x10, sp
	adrp x11, dyn_top
	ldr x12, [x11, :lo12:dyn_top]
	cmp x10, x12
	cset w13, ne
	adrp x11, dyn_bad
	strb w13, [x11, :lo12:dyn_bad]
	mov sp, x12
	ldr x5, [sp, #96]
	stp x19, x20, [x5]
	stp x21, x22, [x5, #16]
	stp x23, x24, [x5, #32]
	stp x25, x26, [x5, #48]
	stp x27, x28, [x5, #64]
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
	ldp x29, x30, [sp], #112
	.cfi_restore 29
	.cfi_restore 30
	.cfi_def_cfa_offset 0
	ret
	.cfi_endproc
	.size dyn_call, .-dyn_call

	.globl dyn_bad_sp
	.hidden dyn_bad_sp
	.type dyn_bad_sp, %function
dyn_bad_sp:
	sub sp, sp, #16
	ret
	.size dyn_bad_sp, .-dyn_bad_sp

	.globl dyn_bad_reg
	.hidden dyn_bad_reg
	.type dyn_bad_reg, %function
dyn_bad_reg:
	add x19, x19, #1
	ret
	.size dyn_bad_reg, .-dyn_bad_reg
	.section .note.GNU-stack,"",%progbits
