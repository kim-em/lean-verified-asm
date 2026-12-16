/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The executable for tests/json/aarch64/valid/weak_call_lib.json (tests/aarch64/cli.sh,
 * `a64run.main`): it calls the shared library's `lib_try`, which calls the undefined weak
 * `wk` through its GOT slot only if the slot is not 0. Nothing defines `wk`, so the
 * slot holds 0 and the call is skipped; lib_try must return 0.
 * Any other value exits 1.
 */
	.text
	.globl main
	.type main, %function
main:
	stp x29, x30, [sp, #-16]!
	mov x29, sp
	bl lib_try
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
.Lok:	.string "the library skipped the call to the absent wk"
	.section .note.GNU-stack,"",@progbits
