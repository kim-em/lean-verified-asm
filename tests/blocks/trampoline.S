/*
 * Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
 * Released under the MIT licence, see the LICENSE file.
 *
 * void blocks_call(void)
 *
 * Saves the callee-saved registers, loads the fifteen general-purpose registers other than
 * %rsp from blocks_in (order: %rax %rbx %rcx %rdx %rsi %rdi %rbp %r8-%r15) and RFLAGS from
 * blocks_flags_in, calls *blocks_fn, then stores RFLAGS in blocks_flags_out and the fifteen
 * registers in blocks_out, sets blocks_rsp_bad if %rsp moved, and restores. No register is
 * needed for the call or the stores: they address the globals %rip-relative.
 */
	.text
	.globl blocks_call
	.type blocks_call, @function
blocks_call:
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
	subq $8, %rsp
	.cfi_def_cfa_offset 64
	/* %rsp is now 16-byte aligned. */
	movq %rsp, blocks_top(%rip)
	movq blocks_in+0(%rip), %rax
	movq blocks_in+8(%rip), %rbx
	movq blocks_in+16(%rip), %rcx
	movq blocks_in+24(%rip), %rdx
	movq blocks_in+32(%rip), %rsi
	movq blocks_in+40(%rip), %rdi
	movq blocks_in+48(%rip), %rbp
	movq blocks_in+56(%rip), %r8
	movq blocks_in+64(%rip), %r9
	movq blocks_in+72(%rip), %r10
	movq blocks_in+80(%rip), %r11
	movq blocks_in+88(%rip), %r12
	movq blocks_in+96(%rip), %r13
	movq blocks_in+104(%rip), %r14
	movq blocks_in+112(%rip), %r15
	pushq blocks_flags_in(%rip)
	popfq
	call *blocks_fn(%rip)
	pushfq
	popq blocks_flags_out(%rip)
	movq %rax, blocks_out+0(%rip)
	movq %rbx, blocks_out+8(%rip)
	movq %rcx, blocks_out+16(%rip)
	movq %rdx, blocks_out+24(%rip)
	movq %rsi, blocks_out+32(%rip)
	movq %rdi, blocks_out+40(%rip)
	movq %rbp, blocks_out+48(%rip)
	movq %r8, blocks_out+56(%rip)
	movq %r9, blocks_out+64(%rip)
	movq %r10, blocks_out+72(%rip)
	movq %r11, blocks_out+80(%rip)
	movq %r12, blocks_out+88(%rip)
	movq %r13, blocks_out+96(%rip)
	movq %r14, blocks_out+104(%rip)
	movq %r15, blocks_out+112(%rip)
	cmpq blocks_top(%rip), %rsp
	setne blocks_rsp_bad(%rip)
	cld
	addq $8, %rsp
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
	.size blocks_call, .-blocks_call
	.section .note.GNU-stack,"",@progbits
