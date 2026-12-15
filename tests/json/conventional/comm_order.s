/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * GCC 14's output for comm_order.c (see there), unchanged below this comment: the
 * conventional source whose symbol table valid/comm_order.json must reproduce with
 * --decls-at-use (tests/json/run.py, check `symorder`).
 */
	.file	"comm_order.c"
	.text
	.globl	g
	.type	g, @function
g:
	movl	sx(%rip), %eax
	leal	1(%rax), %edx
	movl	%edx, sx(%rip)
	movq	x@GOTPCREL(%rip), %rdx
	addl	(%rdx), %eax
	ret
	.size	g, .-g
	.globl	k
	.type	k, @function
k:
	movl	hx(%rip), %eax
	ret
	.size	k, .-k
	.globl	pb
	.section	.data.rel.local,"aw"
	.align 8
	.type	pb, @object
	.size	pb, 8
pb:
	.quad	big
	.local	big
	.comm	big,32,32
	.globl	y
	.data
	.align 4
	.type	y, @object
	.size	y, 4
y:
	.long	3
	.comm	z,4,4
	.hidden	hx
	.comm	hx,4,4
	.local	sx
	.comm	sx,4,4
	.comm	x,4,4
	.section	.note.GNU-stack,"",@progbits
