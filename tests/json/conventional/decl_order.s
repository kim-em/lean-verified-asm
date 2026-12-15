/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * GCC 14's output for decl_order.c (see there), unchanged below this comment: the
 * conventional source whose symbol table valid/decl_order.json must reproduce with
 * --decls-at-use (tests/json/run.py, check `symorder`).
 */
	.file	"decl_order.c"
	.text
	.type	g, @function
g:
	movq	foo@GOTPCREL(%rip), %rax
	movl	(%rax), %eax
	leal	(%rax,%rdi,2), %eax
	ret
	.size	g, .-g
	.globl	f
	.type	f, @function
f:
	movq	foo@GOTPCREL(%rip), %rdx
	movl	bar(%rip), %eax
	addl	(%rdx), %eax
	movq	wk@GOTPCREL(%rip), %rdx
	addl	(%rdx), %eax
	ret
	.size	f, .-f
	.globl	h
	.type	h, @function
h:
	subq	$8, %rsp
	call	ext@PLT
	movl	$3, %edi
	call	g
	addq	$8, %rsp
	ret
	.size	h, .-h
	.globl	py
	.section	.data.rel,"aw"
	.align 8
	.type	py, @object
	.size	py, 8
py:
	.quad	foo
	.globl	y
	.data
	.align 4
	.type	y, @object
	.size	y, 4
y:
	.long	3
	.weak	wk
	.hidden	bar
	.section	.note.GNU-stack,"",@progbits
