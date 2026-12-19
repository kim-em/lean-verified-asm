/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * A shared library for tests/json/aarch64/valid/tls_initial_exec_ext.json (tests/aarch64/cli.sh,
 * `a64run.dso`): it defines the thread-local `tv` (42) that the executable reads by initial-exec.
 * The definition is in another module, so GNU ld keeps the executable's GOT load of tv's offset
 * (with an R_AARCH64_TLS_TPREL64 for the loader) instead of relaxing it to movz/movk.
 */
	.section .tdata,"awT",@progbits
	.globl tv
	.type tv, %object
	.size tv, 4
	.p2align 2
tv:	.word 42
	.section .note.GNU-stack,"",@progbits
