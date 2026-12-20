/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The sp check's control (tests/aarch64/atomics/driver.c, `driver sptest`; run.sh's control
 * sp-trampoline): a block that really moves sp, run through the real atomics_call (call.S), so
 * that call.S's capture of the sp after the call is what the check sees.
 *
 *   void atomics_call_sp(void (*fn)(void), const uint64_t in[31], uint64_t out[33])
 *     atomics_call through a frame that keeps the caller's sp in x19 and restores it after the
 *     call: atomics_call returns with its caller's sp moved by as much as the block moved it.
 *   void lxa_test_sp_drop(void)
 *     the block: it moves sp down 16 bytes and moves atomics_call's 112-byte frame with it (every
 *     slot 16 bytes lower), so that atomics_call finds its saved registers and `out` at its new
 *     sp. It keeps every register and NZCV (x9 and x10 are saved below the new frame and
 *     restored), so the sp check is the first to fail.
 */
	.text
	.globl atomics_call_sp
	.type atomics_call_sp, %function
	.p2align 2
atomics_call_sp:
	stp x29, x30, [sp, #-32]!
	mov x29, sp
	str x19, [sp, #16]
	mov x19, sp
	bl atomics_call
	mov sp, x19
	ldr x19, [sp, #16]
	ldp x29, x30, [sp], #32
	ret
	.size atomics_call_sp, .-atomics_call_sp

	.globl lxa_test_sp_drop
	.type lxa_test_sp_drop, %function
	.p2align 2
lxa_test_sp_drop:
	sub sp, sp, #32
	stp x9, x10, [sp]
	ldp x9, x10, [sp, #32]
	stp x9, x10, [sp, #16]
	ldp x9, x10, [sp, #48]
	stp x9, x10, [sp, #32]
	ldp x9, x10, [sp, #64]
	stp x9, x10, [sp, #48]
	ldp x9, x10, [sp, #80]
	stp x9, x10, [sp, #64]
	ldp x9, x10, [sp, #96]
	stp x9, x10, [sp, #80]
	ldp x9, x10, [sp, #112]
	stp x9, x10, [sp, #96]
	ldp x9, x10, [sp, #128]
	stp x9, x10, [sp, #112]
	ldp x9, x10, [sp]
	add sp, sp, #16
	ret
	.size lxa_test_sp_drop, .-lxa_test_sp_drop
	.section .note.GNU-stack,"",@progbits
