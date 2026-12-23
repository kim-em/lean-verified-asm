/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The entry point of the hardening harness's static images (tests/aarch64/hardening/run.sh,
 * claims 2 and 3), linked with -nostdlib -static: no C runtime, so the image's property note is
 * the AND of this object, the C driver and the generated objects alone. _start calls
 * bti_main(sp) (bti_driver.c) with the initial stack (argc, argv, envp, auxv) and exits with its
 * result. This object declares BTI and PAC (the note below): _start is entered by the kernel
 * with BTYPE 00, and is padded anyway.
 */
	.text
	.globl _start
	.type _start, %function
	.p2align 2
_start:
	bti c
	mov x29, #0
	mov x30, #0
	mov x0, sp
	bl bti_main
	mov x8, #93
	svc #0
	.size _start, .-_start

	.section .note.GNU-stack,"",%progbits
	.section .note.gnu.property,"a",@note
	.p2align 3
	.4byte 4, 16, 5
	.asciz "GNU"
	.4byte 0xc0000000, 4, 3, 0
