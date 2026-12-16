/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * A shared library for tests/json/aarch64/valid/canonical_plt_untyped.json (tests/aarch64/cli.sh,
 * `a64run.dso`): it exports the function `nfn` untyped (STT_NOTYPE), and `nfn_addr`, which
 * returns nfn's address as the library sees it (its GOT slot, which the dynamic linker fills
 * from the executable's dynamic symbol when the executable has a canonical PLT entry for nfn).
 */
	.text
	.globl nfn
nfn:
	mov w0, #42
	ret
	.size nfn, 8
	.globl nfn_addr
	.type nfn_addr, %function
nfn_addr:
	adrp x0, :got:nfn
	ldr x0, [x0, :got_lo12:nfn]
	ret
	.size nfn_addr, .-nfn_addr
	.section .note.GNU-stack,"",@progbits
