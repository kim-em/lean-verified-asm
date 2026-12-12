/*
 * Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
 * Released under the MIT licence, see the LICENSE file.
 *
 * void bt_call(void (*fn)(void))
 *
 * Saves the callee-saved registers, loads %xmm0-%xmm15 from bt_in_xmm, the flags from
 * bt_in_flags (popfq) and every general-purpose register but %rsp from bt_in_regs (in Kraken's
 * order: rax rbx rcx rdx rsi rdi rsp rbp r8-r15), calls fn, then stores the flags (pushfq) in
 * bt_out_flags, every general-purpose register (with %rsp) in bt_out_regs and the xmm registers
 * in bt_out_xmm, and restores. The `mov`s around the call do not change the flags.
 */
	.text
	.globl bt_call
	.type bt_call, @function
bt_call:
	pushq %rbp
	pushq %rbx
	pushq %r12
	pushq %r13
	pushq %r14
	pushq %r15
	subq $8, %rsp
	movq %rdi, bt_fn(%rip)
	movq %rsp, bt_saved_rsp(%rip)
	movdqu bt_in_xmm+0(%rip), %xmm0
	movdqu bt_in_xmm+16(%rip), %xmm1
	movdqu bt_in_xmm+32(%rip), %xmm2
	movdqu bt_in_xmm+48(%rip), %xmm3
	movdqu bt_in_xmm+64(%rip), %xmm4
	movdqu bt_in_xmm+80(%rip), %xmm5
	movdqu bt_in_xmm+96(%rip), %xmm6
	movdqu bt_in_xmm+112(%rip), %xmm7
	movdqu bt_in_xmm+128(%rip), %xmm8
	movdqu bt_in_xmm+144(%rip), %xmm9
	movdqu bt_in_xmm+160(%rip), %xmm10
	movdqu bt_in_xmm+176(%rip), %xmm11
	movdqu bt_in_xmm+192(%rip), %xmm12
	movdqu bt_in_xmm+208(%rip), %xmm13
	movdqu bt_in_xmm+224(%rip), %xmm14
	movdqu bt_in_xmm+240(%rip), %xmm15
	pushq bt_in_flags(%rip)
	popfq
	movq bt_in_regs+0(%rip), %rax
	movq bt_in_regs+8(%rip), %rbx
	movq bt_in_regs+16(%rip), %rcx
	movq bt_in_regs+24(%rip), %rdx
	movq bt_in_regs+32(%rip), %rsi
	movq bt_in_regs+40(%rip), %rdi
	movq bt_in_regs+56(%rip), %rbp
	movq bt_in_regs+64(%rip), %r8
	movq bt_in_regs+72(%rip), %r9
	movq bt_in_regs+80(%rip), %r10
	movq bt_in_regs+88(%rip), %r11
	movq bt_in_regs+96(%rip), %r12
	movq bt_in_regs+104(%rip), %r13
	movq bt_in_regs+112(%rip), %r14
	movq bt_in_regs+120(%rip), %r15
	call *bt_fn(%rip)
	pushfq
	popq bt_out_flags(%rip)
	movq %rax, bt_out_regs+0(%rip)
	movq %rbx, bt_out_regs+8(%rip)
	movq %rcx, bt_out_regs+16(%rip)
	movq %rdx, bt_out_regs+24(%rip)
	movq %rsi, bt_out_regs+32(%rip)
	movq %rdi, bt_out_regs+40(%rip)
	movq %rsp, bt_out_regs+48(%rip)
	movq %rbp, bt_out_regs+56(%rip)
	movq %r8, bt_out_regs+64(%rip)
	movq %r9, bt_out_regs+72(%rip)
	movq %r10, bt_out_regs+80(%rip)
	movq %r11, bt_out_regs+88(%rip)
	movq %r12, bt_out_regs+96(%rip)
	movq %r13, bt_out_regs+104(%rip)
	movq %r14, bt_out_regs+112(%rip)
	movq %r15, bt_out_regs+120(%rip)
	movdqu %xmm0, bt_out_xmm+0(%rip)
	movdqu %xmm1, bt_out_xmm+16(%rip)
	movdqu %xmm2, bt_out_xmm+32(%rip)
	movdqu %xmm3, bt_out_xmm+48(%rip)
	movdqu %xmm4, bt_out_xmm+64(%rip)
	movdqu %xmm5, bt_out_xmm+80(%rip)
	movdqu %xmm6, bt_out_xmm+96(%rip)
	movdqu %xmm7, bt_out_xmm+112(%rip)
	movdqu %xmm8, bt_out_xmm+128(%rip)
	movdqu %xmm9, bt_out_xmm+144(%rip)
	movdqu %xmm10, bt_out_xmm+160(%rip)
	movdqu %xmm11, bt_out_xmm+176(%rip)
	movdqu %xmm12, bt_out_xmm+192(%rip)
	movdqu %xmm13, bt_out_xmm+208(%rip)
	movdqu %xmm14, bt_out_xmm+224(%rip)
	movdqu %xmm15, bt_out_xmm+240(%rip)
	movq bt_saved_rsp(%rip), %rsp
	addq $8, %rsp
	popq %r15
	popq %r14
	popq %r13
	popq %r12
	popq %rbx
	popq %rbp
	ret
	.size bt_call, .-bt_call
	.section .note.GNU-stack,"",@progbits
