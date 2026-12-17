/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 */
/* Probe 17.0a/2 helpers. Layout of a dump (struct pdump in lib.h):
   x0-x8 at 0, sp at 72, q0-q7 at 80, then STK bytes copied from sp upwards at 208 (argument
   dumps only: probe_dump runs under probe_reserve_call, which makes those bytes this probe's
   own). */
#define STK 2048
#define RSTK 1024
	.text
	.macro DUMP stack
	adrp x9, probe_dumpbuf
	add x9, x9, :lo12:probe_dumpbuf
	stp x0, x1, [x9, #0]
	stp x2, x3, [x9, #16]
	stp x4, x5, [x9, #32]
	stp x6, x7, [x9, #48]
	mov x10, sp
	stp x8, x10, [x9, #64]
	stp q0, q1, [x9, #80]
	stp q2, q3, [x9, #112]
	stp q4, q5, [x9, #144]
	stp q6, q7, [x9, #176]
	.if \stack
	add x11, x9, #208
	mov x12, #STK
1:	ldp x13, x14, [x10], #16
	stp x13, x14, [x11], #16
	subs x12, x12, #16
	b.ne 1b
	.endif
	.endm

/* probe_dump: any prototype; records the argument registers and the stack at entry. */
	.globl probe_dump
	.type probe_dump, %function
probe_dump:
	DUMP 1
	ret
	.size probe_dump, .-probe_dump

/* probe_reserve_call(fn, sel): reserves STK bytes of stack, fills them with a fixed pattern and
   calls fn(sel). fn is a caller whose callee is probe_dump: the STK bytes probe_dump copies from
   its sp upwards lie in fn's frame and in this reserved area, so they are mapped and hold
   nothing from older frames. */
	.globl probe_reserve_call
	.type probe_reserve_call, %function
probe_reserve_call:
	stp x29, x30, [sp, #-16]!
	mov x29, sp
	sub sp, sp, #STK
	mov x9, x0
	mov x0, x1
	mov x10, sp
	mov x12, #STK
	movz x13, #0xd2e1
	movk x13, #0xb4c3, lsl #16
	movk x13, #0x9687, lsl #32
	movk x13, #0x7869, lsl #48
1:	str x13, [x10], #8
	subs x12, x12, #8
	b.ne 1b
	blr x9
	mov sp, x29
	ldp x29, x30, [sp], #16
	ret
	.size probe_reserve_call, .-probe_reserve_call

/* probe_callret(fn, sel, x8buf): x8 := x8buf, calls fn(sel), dumps the registers (not the
   stack, which means nothing after a return) after return. */
	.globl probe_callret
	.type probe_callret, %function
probe_callret:
	stp x29, x30, [sp, #-16]!
	mov x29, sp
	mov x9, x0
	mov x0, x1
	mov x8, x2
	blr x9
	DUMP 0
	ldp x29, x30, [sp], #16
	ret
	.size probe_callret, .-probe_callret

/* probe_replay(fn, state): loads x0-x8 and q0-q7 from state, copies RSTK bytes of state's
   stack image to a fresh area at sp (recorded in probe_replay_sp), and calls fn. */
	.globl probe_replay
	.type probe_replay, %function
probe_replay:
	stp x29, x30, [sp, #-32]!
	mov x29, sp
	stp x19, x20, [sp, #16]
	mov x19, x0
	mov x20, x1
	sub sp, sp, #RSTK
	mov x10, sp
	adrp x9, probe_replay_sp
	str x10, [x9, :lo12:probe_replay_sp]
	add x11, x20, #208
	mov x12, #RSTK
1:	ldp x13, x14, [x11], #16
	stp x13, x14, [x10], #16
	subs x12, x12, #16
	b.ne 1b
	ldp q0, q1, [x20, #80]
	ldp q2, q3, [x20, #112]
	ldp q4, q5, [x20, #144]
	ldp q6, q7, [x20, #176]
	ldp x0, x1, [x20, #0]
	ldp x2, x3, [x20, #16]
	ldp x4, x5, [x20, #32]
	ldp x6, x7, [x20, #48]
	ldr x8, [x20, #64]
	blr x19
	mov sp, x29
	ldp x19, x20, [sp, #16]
	ldp x29, x30, [sp], #32
	ret
	.size probe_replay, .-probe_replay

/* probe_fakeret: returns with x0-x8 and q0-q7 from probe_retstate (x8 poisoned like the rest);
   if probe_retind != 0, first copies probe_retind bytes of probe_retmem to [x8]. */
	.globl probe_fakeret
	.type probe_fakeret, %function
probe_fakeret:
	adrp x9, probe_retind
	ldr x10, [x9, :lo12:probe_retind]
	cbz x10, 2f
	adrp x11, probe_retmem
	add x11, x11, :lo12:probe_retmem
	mov x12, x8
1:	ldrb w13, [x11], #1
	strb w13, [x12], #1
	subs x10, x10, #1
	b.ne 1b
2:	adrp x9, probe_retstate
	add x9, x9, :lo12:probe_retstate
	ldp q0, q1, [x9, #80]
	ldp q2, q3, [x9, #112]
	ldp q4, q5, [x9, #144]
	ldp q6, q7, [x9, #176]
	ldp x0, x1, [x9, #0]
	ldp x2, x3, [x9, #16]
	ldp x4, x5, [x9, #32]
	ldp x6, x7, [x9, #48]
	ldr x8, [x9, #64]	/* x8 too: the caller may not rely on its buffer address surviving */
	ret
	.size probe_fakeret, .-probe_fakeret
	.section .note.GNU-stack,"",%progbits
