/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * A shared library for tests/json/aarch64/valid/tls_initial_exec_ext.json (tests/aarch64/cli.sh,
 * `a64run.dso`): it defines the thread-local `_ZN3app7counterE` (42), C++'s `app::counter`, that
 * the executable reads by initial-exec: a mangled name is an ordinary TLS import.
 * The definition is in another module, so GNU ld keeps the executable's GOT load of its offset
 * (with an R_AARCH64_TLS_TPREL64 for the loader) instead of relaxing it to movz/movk.
 */
	.section .tdata,"awT",@progbits
	.globl _ZN3app7counterE
	.type _ZN3app7counterE, %object
	.size _ZN3app7counterE, 4
	.p2align 2
_ZN3app7counterE:	.word 42
	.section .note.GNU-stack,"",@progbits
