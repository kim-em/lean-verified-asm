/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The executable for tests/json/aarch64/valid/tls_descriptor.json (tests/aarch64/cli.sh,
 * `a64run.main`): it calls the shared library's `lib_tv`, which reads the library's
 * thread-local `tv` (42) through a TLS descriptor and returns `tv - 42`; lib_tv must
 * return 0. Any other value exits 1.
 */
	.text
	.globl main
	.type main, %function
main:
	stp x29, x30, [sp, #-16]!
	mov x29, sp
	bl lib_tv
	cmp w0, #0
	b.ne 1f
	adrp x0, .Lok
	add x0, x0, :lo12:.Lok
	bl puts
	mov w0, #0
	b 2f
1:	mov w0, #1
2:	ldp x29, x30, [sp], #16
	ret
	.size main, .-main
	.section .rodata
.Lok:	.string "the library's TLS descriptor reached its tv"
	.section .note.GNU-stack,"",@progbits
