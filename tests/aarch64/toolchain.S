/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * A whole AArch64 program in assembly, for tests/aarch64/toolchain.sh: the toolchain the
 * AArch64 steps use must preprocess, assemble, link (dynamic and static) and run it. `main`
 * checks three functions, puts a line through the C library and exits 0; a failed check exits
 * with its own code (2 to 5). It uses what the AArch64 harnesses will need: page-relative data
 * addressing (`adrp` with `:lo12:`), a call into the C library, a frame record with CFI,
 * post-indexed loads, an exclusive-access loop with acquire and release, a constant built with
 * `movz`/`movk`, and data with an absolute 64-bit relocation.
 */
#define COUNT 5

        .text
        .p2align 2

/* lxa_sum(x0 = const int64_t *p, x1 = n): p[0] + ... + p[n - 1]; a leaf. */
        .globl  lxa_sum
        .type   lxa_sum, %function
lxa_sum:
        .cfi_startproc
        mov     x2, #0
        cbz     x1, 2f
1:      ldr     x3, [x0], #8
        add     x2, x2, x3
        subs    x1, x1, #1
        b.ne    1b
2:      mov     x0, x2
        ret
        .cfi_endproc
        .size   lxa_sum, . - lxa_sum

/* lxa_fact(x0 = n): n!, recursively, keeping n in the callee-saved x19. */
        .globl  lxa_fact
        .type   lxa_fact, %function
lxa_fact:
        .cfi_startproc
        cmp     x0, #1
        b.hi    1f
        mov     x0, #1
        ret
1:      stp     x29, x30, [sp, #-32]!
        .cfi_def_cfa_offset 32
        .cfi_offset 29, -32
        .cfi_offset 30, -24
        mov     x29, sp
        str     x19, [sp, #16]
        .cfi_offset 19, -16
        mov     x19, x0
        sub     x0, x0, #1
        bl      lxa_fact
        mul     x0, x0, x19
        ldr     x19, [sp, #16]
        ldp     x29, x30, [sp], #32
        .cfi_restore 19
        .cfi_restore 29
        .cfi_restore 30
        .cfi_def_cfa_offset 0
        ret
        .cfi_endproc
        .size   lxa_fact, . - lxa_fact

/* lxa_inc(x0 = int64_t *p): atomically ++*p, with acquire and release; the new value. */
        .globl  lxa_inc
        .type   lxa_inc, %function
lxa_inc:
        .cfi_startproc
1:      ldaxr   x1, [x0]
        add     x1, x1, #1
        stlxr   w2, x1, [x0]
        cbnz    w2, 1b
        mov     x0, x1
        ret
        .cfi_endproc
        .size   lxa_inc, . - lxa_inc

        .globl  main
        .type   main, %function
main:
        .cfi_startproc
        stp     x29, x30, [sp, #-16]!
        .cfi_def_cfa_offset 16
        .cfi_offset 29, -16
        .cfi_offset 30, -8
        mov     x29, sp
        /* The sum of `values`, against `expected`. */
        adrp    x0, values
        add     x0, x0, :lo12:values
        mov     x1, #COUNT
        bl      lxa_sum
        adrp    x2, expected
        ldr     x2, [x2, :lo12:expected]
        mov     w3, #2
        cmp     x0, x2
        b.ne    9f
        /* 10! = 3628800 = 0x375f00. */
        mov     x0, #10
        bl      lxa_fact
        movz    x2, #0x5f00
        movk    x2, #0x37, lsl #16
        mov     w3, #3
        cmp     x0, x2
        b.ne    9f
        /* Three increments of `counter` (from 39). */
        adrp    x0, counter
        add     x0, x0, :lo12:counter
        bl      lxa_inc
        adrp    x0, counter
        add     x0, x0, :lo12:counter
        bl      lxa_inc
        adrp    x0, counter
        add     x0, x0, :lo12:counter
        bl      lxa_inc
        mov     w3, #4
        cmp     x0, #42
        b.ne    9f
        /* `self` holds its own address (an absolute relocation, resolved at link or load). */
        adrp    x0, self
        add     x0, x0, :lo12:self
        ldr     x1, [x0]
        mov     w3, #5
        cmp     x0, x1
        b.ne    9f
        adrp    x0, message
        add     x0, x0, :lo12:message
        bl      puts
        mov     w3, #0
9:      mov     w0, w3
        ldp     x29, x30, [sp], #16
        .cfi_restore 29
        .cfi_restore 30
        .cfi_def_cfa_offset 0
        ret
        .cfi_endproc
        .size   main, . - main

        .section .rodata
        .p2align 3
values:
        .quad   1, -2, 0x100000000, 40, 3
expected:
        .quad   0x100000000 + 42
message:
        .asciz  "toolchain: ok"

        .data
        .p2align 3
counter:
        .quad   39
self:
        .quad   self

        .section .note.GNU-stack, "", %progbits
