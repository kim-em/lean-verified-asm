/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The executable for tests/json/aarch64/valid/interpose.json (tests/aarch64/cli.sh, `a64run.main`):
 * it defines `g`, which interposes on the shared library's own definition, and checks that the
 * library's GOT load (`lib_got`) and its writable 8-byte word (`lib_word`) both give this `g`.
 */
	.text
	.globl main
	.type main, %function
main:
	stp x29, x30, [sp, #-32]!
	mov x29, sp
	str x19, [sp, #16]
	adrp x19, g
	add x19, x19, :lo12:g
	bl lib_got
	cmp x0, x19
	b.ne 1f
	bl lib_word
	cmp x0, x19
	b.ne 1f
	adrp x0, .Lsame
	add x0, x0, :lo12:.Lsame
	b 2f
1:	adrp x0, .Ldiff
	add x0, x0, :lo12:.Ldiff
2:	bl puts
	mov w0, #0
	ldr x19, [sp, #16]
	ldp x29, x30, [sp], #32
	ret
	.size main, .-main
	.data
	.balign 8
	.globl g
	.type g, %object
	.size g, 8
g:	.8byte 2
	.section .rodata
.Lsame:	.string "g: the library's GOT load and word see the executable's"
.Ldiff:	.string "g: the library binds to its own definition"
	.section .note.GNU-stack,"",@progbits
