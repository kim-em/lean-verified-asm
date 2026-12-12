/*
 * Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
 * Released under the MIT licence, see the LICENSE file.
 *
 * The recording stub and the trampoline of the calls harness; see harness.h.
 */
	.text
	.globl	rec_stub
	.type	rec_stub, @function
rec_stub:
	movq	%rdi, stub_in+0(%rip)
	movq	%rsi, stub_in+8(%rip)
	movq	%rdx, stub_in+16(%rip)
	movq	%rcx, stub_in+24(%rip)
	movq	%r8, stub_in+32(%rip)
	movq	%r9, stub_in+40(%rip)
	movq	%rax, stub_in+48(%rip)
	movups	%xmm0, stub_in+64(%rip)
	movups	%xmm1, stub_in+80(%rip)
	movups	%xmm2, stub_in+96(%rip)
	movups	%xmm3, stub_in+112(%rip)
	movups	%xmm4, stub_in+128(%rip)
	movups	%xmm5, stub_in+144(%rip)
	movups	%xmm6, stub_in+160(%rip)
	movups	%xmm7, stub_in+176(%rip)
	movq	%rsp, stub_in+224(%rip)
	leaq	8(%rsp), %rsi
	leaq	stub_in+240(%rip), %rdi
	movl	$4096, %ecx
	rep movsb
	movq	stub_sret_size(%rip), %rcx
	testq	%rcx, %rcx
	jz	1f
	movq	stub_in+0(%rip), %rdi
	leaq	stub_retmem(%rip), %rsi
	rep movsb
	movq	stub_in+0(%rip), %rax
	ret
1:	movq	stub_out+0(%rip), %rax
	movq	stub_out+8(%rip), %rdx
	movups	stub_out+64(%rip), %xmm0
	movups	stub_out+80(%rip), %xmm1
	movq	stub_out+56(%rip), %rcx
	cmpq	$2, %rcx
	jne	2f
	fldt	stub_out+208(%rip)
2:	cmpq	$1, %rcx
	jb	3f
	fldt	stub_out+192(%rip)
3:	ret
	.size	rec_stub, .-rec_stub

	.globl	tramp
	.type	tramp, @function
tramp:
	pushq	%rbp
	movq	%rsp, %rbp
	pushq	%rbx
	pushq	%r12
	movq	%rdi, %rbx
	movq	%rdx, %r12
	movq	%rsi, %r11
	/* %rsp = an odd multiple of the requested alignment (in->rsp), with room for the
	   stack arguments: aligned exactly as requested, no more. */
	movq	224(%rbx), %r10
	movq	%r10, %rax
	negq	%rax
	movq	232(%rbx), %rcx
	leaq	-1(%rcx,%r10), %rcx
	andq	%rax, %rcx
	subq	%rcx, %rsp
	andq	%rax, %rsp
	testq	%r10, %rsp
	jnz	4f
	subq	%r10, %rsp
4:	movq	%rsp, %rdi
	leaq	240(%rbx), %rsi
	movq	232(%rbx), %rcx
	rep movsb
	movups	64(%rbx), %xmm0
	movups	80(%rbx), %xmm1
	movups	96(%rbx), %xmm2
	movups	112(%rbx), %xmm3
	movups	128(%rbx), %xmm4
	movups	144(%rbx), %xmm5
	movups	160(%rbx), %xmm6
	movups	176(%rbx), %xmm7
	movq	0(%rbx), %rdi
	movq	8(%rbx), %rsi
	movq	16(%rbx), %rdx
	movq	24(%rbx), %rcx
	movq	32(%rbx), %r8
	movq	40(%rbx), %r9
	movq	48(%rbx), %rax
	call	*%r11
	movq	%rax, 0(%r12)
	movq	%rdx, 8(%r12)
	movups	%xmm0, 64(%r12)
	movups	%xmm1, 80(%r12)
	movq	56(%rbx), %rcx
	cmpq	$1, %rcx
	jb	1f
	fstpt	192(%r12)
	cmpq	$2, %rcx
	jb	1f
	fstpt	208(%r12)
1:	leaq	-16(%rbp), %rsp
	popq	%r12
	popq	%rbx
	popq	%rbp
	ret
	.size	tramp, .-tramp
	.globl	vcall
	.type	vcall, @function
vcall:
	movq	%rdi, vcall_rdi(%rip)
	popq	vcall_ret(%rip)
	call	*vcall_target(%rip)
	movq	%rax, vcall_rax(%rip)
	pushq	vcall_ret(%rip)
	ret
	.size	vcall, .-vcall

	.bss
	.align	8
	.globl	vcall_target, vcall_rdi, vcall_rax
vcall_target:	.zero	8
vcall_rdi:	.zero	8
vcall_rax:	.zero	8
vcall_ret:	.zero	8
	.section	.note.GNU-stack,"",@progbits
