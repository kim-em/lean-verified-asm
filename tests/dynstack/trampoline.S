/*
 * Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
 * Released under the MIT licence, see the LICENSE file.
 *
 * uint64_t dyn_call(void *fn, uint64_t a0, uint64_t a1, uint64_t a2,
 *                   const uint64_t vals[6], uint64_t out[6])
 *
 * Saves the callee-saved registers, loads %rbx, %rbp, %r12-%r15 from vals, calls
 * fn(a0, a1, a2) with %rsp in dyn_top (so the callee's CFA is dyn_top), sets dyn_bad if %rsp
 * differs from dyn_top after the call, stores the six registers' values after the call in out,
 * restores, and returns fn's %rax. No frame pointer: %rbp is one of the registers under test,
 * so the CFA is %rsp-based.
 */
	.text
	.globl dyn_call
	.type dyn_call, @function
dyn_call:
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
	pushq %r9
	.cfi_def_cfa_offset 64
	/* %rsp is now 16-byte aligned (8 on entry, 7 pushes). */
	movq %rdi, %rax
	movq 0(%r8), %rbx
	movq 8(%r8), %rbp
	movq 16(%r8), %r12
	movq 24(%r8), %r13
	movq 32(%r8), %r14
	movq 40(%r8), %r15
	movq %rsi, %rdi
	movq %rdx, %rsi
	movq %rcx, %rdx
	movq %rsp, dyn_top(%rip)
	call *%rax
	cmpq dyn_top(%rip), %rsp
	je 1f
	movb $1, dyn_bad(%rip)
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
	.size dyn_call, .-dyn_call
	.section .note.GNU-stack,"",@progbits
