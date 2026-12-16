/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * A shared library for tests/json/aarch64/valid/weak_call_skip.json (tests/aarch64/cli.sh,
 * `a64run.dso`): it supplies the program's undefined weak function `wk`, which returns 42, so
 * the call through wk's GOT slot is taken and reaches it.
 */
	.text
	.globl wk
	.type wk, %function
wk:
	mov w0, #42
	ret
	.size wk, .-wk
	.section .note.GNU-stack,"",@progbits
