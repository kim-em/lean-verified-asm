/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * void tt_call(struct tt_ctx *c, void *fn)
 *
 * The AArch64 TLS harness's trampoline (milestone 20, step 20.12; tests/aarch64/tls/run.sh).
 * Saves the callee-saved registers (x19-x28, d8-d15) and the frame record; records, in the
 * context *c (layout in driver.c), the sp the accessor is entered with (TT_SPCALL), TPIDR_EL0
 * (TT_TPIN) and the accessor (TT_FN); keeps c at [sp, #160] (sp being the entry sp, which every
 * accessor must preserve); fills the TT_FILL bytes below that sp with 0xa5; sets NZCV from
 * TT_NZCVIN (`msr nzcv`); loads q0-q31 from TT_QIN and x0-x29 from TT_IN, and calls fn
 * (`blr x30`: x30 is the only register the accessor cannot see a test value in, since `ret`
 * needs it).
 *
 * After the call, x30 (back at the return address, so free) gets c from [sp, #160]; x0-x29 go
 * to TT_OUT, NZCV to TT_NZCVOUT, sp to TT_SPOUT, TPIDR_EL0 to TT_TPOUT, q0-q31 to TT_QOUT; then
 * the filled bytes are scanned upward from the deepest, and the distance from the entry sp of
 * the deepest byte that is no longer 0xa5 goes to TT_DEPTH (0 when none changed): the stack the
 * accessor, and the TLS descriptor resolver it calls, wrote below sp (a lower bound on what they
 * touched). Nothing between the msr and the mrs writes the flags (ldp, ldr, add without `s`,
 * blr, stp, mrs of TPIDR_EL0), and nothing reads or writes TPIDR_EL0 but the mrs's.
 */
#define TT_OUT 0
#define TT_NZCVOUT 240
#define TT_SPOUT 248
#define TT_TPOUT 256
#define TT_DEPTH 264
#define TT_FILL 272
#define TT_SPCALL 280
#define TT_TPIN 288
#define TT_FN 296
#define TT_NZCVIN 304
#define TT_IN 320
#define TT_QIN 560
#define TT_QOUT 1072
	.text
	.globl tt_call
	.type tt_call, %function
tt_call:
	.cfi_startproc
	stp x29, x30, [sp, #-176]!
	.cfi_def_cfa_offset 176
	.cfi_offset 29, -176
	.cfi_offset 30, -168
	mov x29, sp
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp d8, d9, [sp, #96]
	stp d10, d11, [sp, #112]
	stp d12, d13, [sp, #128]
	stp d14, d15, [sp, #144]
	.cfi_offset 19, -160
	.cfi_offset 20, -152
	.cfi_offset 21, -144
	.cfi_offset 22, -136
	.cfi_offset 23, -128
	.cfi_offset 24, -120
	.cfi_offset 25, -112
	.cfi_offset 26, -104
	.cfi_offset 27, -96
	.cfi_offset 28, -88
	.cfi_offset 72, -80
	.cfi_offset 73, -72
	.cfi_offset 74, -64
	.cfi_offset 75, -56
	.cfi_offset 76, -48
	.cfi_offset 77, -40
	.cfi_offset 78, -32
	.cfi_offset 79, -24
	str x0, [sp, #160]
	str x1, [x0, #TT_FN]
	mrs x2, tpidr_el0
	str x2, [x0, #TT_TPIN]
	mov x2, sp
	str x2, [x0, #TT_SPCALL]
	ldr x3, [x0, #TT_FILL]
	sub x3, x2, x3
	mov x4, #0xa5a5
	movk x4, #0xa5a5, lsl #16
	movk x4, #0xa5a5, lsl #32
	movk x4, #0xa5a5, lsl #48
1:	cmp x3, x2
	b.hs 2f
	str x4, [x3], #8
	b 1b
2:	add x30, x0, #TT_QIN
	ldp q0, q1, [x30]
	ldp q2, q3, [x30, #32]
	ldp q4, q5, [x30, #64]
	ldp q6, q7, [x30, #96]
	ldp q8, q9, [x30, #128]
	ldp q10, q11, [x30, #160]
	ldp q12, q13, [x30, #192]
	ldp q14, q15, [x30, #224]
	ldp q16, q17, [x30, #256]
	ldp q18, q19, [x30, #288]
	ldp q20, q21, [x30, #320]
	ldp q22, q23, [x30, #352]
	ldp q24, q25, [x30, #384]
	ldp q26, q27, [x30, #416]
	ldp q28, q29, [x30, #448]
	ldp q30, q31, [x30, #480]
	mov x30, x0
	ldr x2, [x30, #TT_NZCVIN]
	msr nzcv, x2
	add x30, x30, #TT_IN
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
	ldur x30, [x30, #TT_FN - TT_IN]
	blr x30
	ldr x30, [sp, #160]
	stp x0, x1, [x30, #TT_OUT]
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
	str x0, [x30, #TT_NZCVOUT]
	mov x0, sp
	str x0, [x30, #TT_SPOUT]
	mrs x0, tpidr_el0
	str x0, [x30, #TT_TPOUT]
	add x0, x30, #TT_QOUT
	stp q0, q1, [x0]
	stp q2, q3, [x0, #32]
	stp q4, q5, [x0, #64]
	stp q6, q7, [x0, #96]
	stp q8, q9, [x0, #128]
	stp q10, q11, [x0, #160]
	stp q12, q13, [x0, #192]
	stp q14, q15, [x0, #224]
	stp q16, q17, [x0, #256]
	stp q18, q19, [x0, #288]
	stp q20, q21, [x0, #320]
	stp q22, q23, [x0, #352]
	stp q24, q25, [x0, #384]
	stp q26, q27, [x0, #416]
	stp q28, q29, [x0, #448]
	stp q30, q31, [x0, #480]
	// The deepest changed byte: scan up from sp - fill to sp.
	mov x2, sp
	ldr x3, [x30, #TT_FILL]
	sub x3, x2, x3
3:	cmp x3, x2
	b.hs 4f
	ldrb w4, [x3]
	cmp w4, #0xa5
	b.ne 4f
	add x3, x3, #1
	b 3b
4:	sub x3, x2, x3
	str x3, [x30, #TT_DEPTH]
	ldp d14, d15, [sp, #144]
	ldp d12, d13, [sp, #128]
	ldp d10, d11, [sp, #112]
	ldp d8, d9, [sp, #96]
	ldp x27, x28, [sp, #80]
	ldp x25, x26, [sp, #64]
	ldp x23, x24, [sp, #48]
	ldp x21, x22, [sp, #32]
	ldp x19, x20, [sp, #16]
	ldp x29, x30, [sp], #176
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
	.cfi_restore 29
	.cfi_restore 30
	.cfi_def_cfa_offset 0
	ret
	.cfi_endproc
	.size tt_call, .-tt_call
	.section .note.GNU-stack,"",%progbits
