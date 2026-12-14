/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * void bt_call(void (*fn)(void))
 *
 * Saves the callee-saved registers, loads %xmm0-%xmm15 from bt_in_xmm, the flags from
 * bt_in_flags (popfq) and every general-purpose register but %rsp from bt_in_regs (in Kraken's
 * order: rax rbx rcx rdx rsi rdi rsp rbp r8-r15), calls fn, then stores the flags (pushfq) in
 * bt_out_flags, every general-purpose register (with %rsp) in bt_out_regs and the xmm registers
 * in bt_out_xmm, and restores. The `mov`s around the call do not change the flags; DF may be
 * set on entry to fn (bt_in_flags bit 10) and is cleared (`cld`) before returning to C.
 * With bt_use_avx nonzero (the CPU and OS support AVX), bits 255:128 of %ymm0-%ymm15 are
 * also loaded from bt_in_ymmhi (VEX loads, then vinsertf128) and stored in bt_out_ymmhi
 * (vextractf128, then vzeroupper); the fragments use legacy SSE, which keeps those bits.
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
	cmpl $0, bt_use_avx(%rip)
	je 1f
	vmovdqu bt_in_xmm+0(%rip), %xmm0
	vmovdqu bt_in_xmm+16(%rip), %xmm1
	vmovdqu bt_in_xmm+32(%rip), %xmm2
	vmovdqu bt_in_xmm+48(%rip), %xmm3
	vmovdqu bt_in_xmm+64(%rip), %xmm4
	vmovdqu bt_in_xmm+80(%rip), %xmm5
	vmovdqu bt_in_xmm+96(%rip), %xmm6
	vmovdqu bt_in_xmm+112(%rip), %xmm7
	vmovdqu bt_in_xmm+128(%rip), %xmm8
	vmovdqu bt_in_xmm+144(%rip), %xmm9
	vmovdqu bt_in_xmm+160(%rip), %xmm10
	vmovdqu bt_in_xmm+176(%rip), %xmm11
	vmovdqu bt_in_xmm+192(%rip), %xmm12
	vmovdqu bt_in_xmm+208(%rip), %xmm13
	vmovdqu bt_in_xmm+224(%rip), %xmm14
	vmovdqu bt_in_xmm+240(%rip), %xmm15
	vinsertf128 $1, bt_in_ymmhi+0(%rip), %ymm0, %ymm0
	vinsertf128 $1, bt_in_ymmhi+16(%rip), %ymm1, %ymm1
	vinsertf128 $1, bt_in_ymmhi+32(%rip), %ymm2, %ymm2
	vinsertf128 $1, bt_in_ymmhi+48(%rip), %ymm3, %ymm3
	vinsertf128 $1, bt_in_ymmhi+64(%rip), %ymm4, %ymm4
	vinsertf128 $1, bt_in_ymmhi+80(%rip), %ymm5, %ymm5
	vinsertf128 $1, bt_in_ymmhi+96(%rip), %ymm6, %ymm6
	vinsertf128 $1, bt_in_ymmhi+112(%rip), %ymm7, %ymm7
	vinsertf128 $1, bt_in_ymmhi+128(%rip), %ymm8, %ymm8
	vinsertf128 $1, bt_in_ymmhi+144(%rip), %ymm9, %ymm9
	vinsertf128 $1, bt_in_ymmhi+160(%rip), %ymm10, %ymm10
	vinsertf128 $1, bt_in_ymmhi+176(%rip), %ymm11, %ymm11
	vinsertf128 $1, bt_in_ymmhi+192(%rip), %ymm12, %ymm12
	vinsertf128 $1, bt_in_ymmhi+208(%rip), %ymm13, %ymm13
	vinsertf128 $1, bt_in_ymmhi+224(%rip), %ymm14, %ymm14
	vinsertf128 $1, bt_in_ymmhi+240(%rip), %ymm15, %ymm15
	jmp 2f
1:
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
2:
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
	cmpl $0, bt_use_avx(%rip)
	je 3f
	vextractf128 $1, %ymm0, bt_out_ymmhi+0(%rip)
	vextractf128 $1, %ymm1, bt_out_ymmhi+16(%rip)
	vextractf128 $1, %ymm2, bt_out_ymmhi+32(%rip)
	vextractf128 $1, %ymm3, bt_out_ymmhi+48(%rip)
	vextractf128 $1, %ymm4, bt_out_ymmhi+64(%rip)
	vextractf128 $1, %ymm5, bt_out_ymmhi+80(%rip)
	vextractf128 $1, %ymm6, bt_out_ymmhi+96(%rip)
	vextractf128 $1, %ymm7, bt_out_ymmhi+112(%rip)
	vextractf128 $1, %ymm8, bt_out_ymmhi+128(%rip)
	vextractf128 $1, %ymm9, bt_out_ymmhi+144(%rip)
	vextractf128 $1, %ymm10, bt_out_ymmhi+160(%rip)
	vextractf128 $1, %ymm11, bt_out_ymmhi+176(%rip)
	vextractf128 $1, %ymm12, bt_out_ymmhi+192(%rip)
	vextractf128 $1, %ymm13, bt_out_ymmhi+208(%rip)
	vextractf128 $1, %ymm14, bt_out_ymmhi+224(%rip)
	vextractf128 $1, %ymm15, bt_out_ymmhi+240(%rip)
	vzeroupper
3:
	cld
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
