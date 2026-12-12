/*
 * Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
 * Released under the MIT licence, see the LICENSE file.
 *
 * void frames_call(void (*fn)(void), const uint64_t vals[6], uint64_t out[6])
 *
 * Saves the callee-saved registers, loads %rbx, %rbp, %r12-%r15 from vals, calls fn, stores
 * the six registers' values after the call in out, and restores. No frame pointer: %rbp is one
 * of the registers under test, so the CFA is %rsp-based.
 */
	.text
	.globl frames_call
	.type frames_call, @function
frames_call:
	.cfi_startproc
	pushq %rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	pushq %rbx
	.cfi_def_cfa_offset 24
	.cfi_offset 3, -24
	pushq %r12
	.cfi_def_cfa_offset 32
	.cfi_offset 12, -32
	pushq %r13
	.cfi_def_cfa_offset 40
	.cfi_offset 13, -40
	pushq %r14
	.cfi_def_cfa_offset 48
	.cfi_offset 14, -48
	pushq %r15
	.cfi_def_cfa_offset 56
	.cfi_offset 15, -56
	pushq %rdx
	.cfi_def_cfa_offset 64
	/* %rsp is now 16-byte aligned (8 on entry, 7 pushes). */
	movq %rdi, %rax
	movq 0(%rsi), %rbx
	movq 8(%rsi), %rbp
	movq 16(%rsi), %r12
	movq 24(%rsi), %r13
	movq 32(%rsi), %r14
	movq 40(%rsi), %r15
	movq %rsp, frames_top(%rip)	/* the generated function's entry %rsp is this - 8 */
	call *%rax
	/* The callee must return with %rsp as before the call (dynamic blocks freed). */
	cmpq frames_top(%rip), %rsp
	je 1f
	movb $1, frames_bad(%rip)
1:	movq (%rsp), %rdx
	movq %rbx, 0(%rdx)
	movq %rbp, 8(%rdx)
	movq %r12, 16(%rdx)
	movq %r13, 24(%rdx)
	movq %r14, 32(%rdx)
	movq %r15, 40(%rdx)
	popq %rdx
	.cfi_def_cfa_offset 56
	popq %r15
	.cfi_def_cfa_offset 48
	popq %r14
	.cfi_def_cfa_offset 40
	popq %r13
	.cfi_def_cfa_offset 32
	popq %r12
	.cfi_def_cfa_offset 24
	popq %rbx
	.cfi_def_cfa_offset 16
	popq %rbp
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.size frames_call, .-frames_call
	.section .note.GNU-stack,"",@progbits
