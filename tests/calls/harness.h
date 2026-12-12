/*
 * Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
 * Released under the MIT licence, see the LICENSE file.
 *
 * Shared declarations of the calls and varargs harnesses (tests/calls-harness.sh).
 * The layout of `struct regs` is used by stubs.S; keep the two in sync.
 */
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct regs {
  uint64_t gp[6];            /*   0: rdi rsi rdx rcx r8 r9; for results gp[0] = rax, gp[1] = rdx */
  uint64_t rax;              /*  48: %rax on entry (%al for variadic calls) */
  uint64_t nx87;             /*  56: x87 registers holding the result (0, 1 or 2) */
  unsigned char xmm[8][16];  /*  64 */
  unsigned char st[2][16];   /* 192: %st0, %st1 as 10-byte values */
  uint64_t rsp;              /* 224: %rsp on entry to the stub; for tramp, the alignment */
  uint64_t nstack;           /* 232: bytes of stack arguments */
  unsigned char stack[4096]; /* 240: the stack arguments, from the CFA */
};

_Static_assert(offsetof(struct regs, xmm) == 64, "regs layout");
_Static_assert(offsetof(struct regs, st) == 192, "regs layout");
_Static_assert(offsetof(struct regs, rsp) == 224, "regs layout");
_Static_assert(offsetof(struct regs, stack) == 240, "regs layout");

/* The recording stub: stores its incoming registers and stack arguments in `stub_in`, then
 * returns `stub_out` (gp[0], gp[1], xmm[0], xmm[1], the first `stub_out.nx87` x87 values),
 * or, if `stub_sret_size` is nonzero, copies `stub_retmem` to the hidden pointer. */
extern struct regs stub_in, stub_out;
extern uint64_t stub_sret_size;
extern unsigned char stub_retmem[4096];
void rec_stub(void);

/* Calls `fn` with the registers and stack arguments of `in`, at a %rsp aligned to exactly
 * `in->rsp` (a power of two, at least 16: a multiple of it but not of twice it), and stores
 * its result registers in `out`. */
void tramp(struct regs *in, void *fn, struct regs *out);

/* Calls `vcall_target` with the caller's registers and stack arguments unchanged (it replaces
 * its own return address), recording %rdi on entry and %rax on return. */
void vcall(void);
extern void *vcall_target;
extern uint64_t vcall_rdi, vcall_rax;

void fillpat(void *p, size_t n, unsigned seed);
int cmpmask(const void *a, const void *b, size_t n, const unsigned char *mask);
extern int failures, checks, trace;
/* With CALLS_TRACE set, every test prints its name before it runs. */
#define TRACE(test) do { if (trace) { printf("%s\n", test); fflush(stdout); } } while (0)
#define AMAX(a, b) ((a) > (b) ? (a) : (b))
#define CHECK(cond, test, what) do { checks++; if (!(cond)) { failures++; \
  printf("FAIL %s: %s\n", test, what); } } while (0)
