/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * Shared declarations of the AArch64 calls and varargs harness (tests/aarch64/calls-harness.sh;
 * milestone 17, step 17.9). The layout of `struct a64_regs` is the one stubs.S writes and reads;
 * keep the two in sync.
 */
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define HIDDEN __attribute__((visibility("hidden")))
#define A64_STK 512

/* Over-aligned typedefs for bit-fields (AAPCS64 counts a bit-field's declared type's alignment). */
typedef long long_a16 __attribute__((aligned(16)));
typedef unsigned long ulong_a16 __attribute__((aligned(16)));

struct a64_regs {
  uint64_t x[9];                 /*   0: x0-x8 */
  uint64_t sp;                   /*  72: sp on entry */
  unsigned char q[8][16];        /*  80: q0-q7 */
  unsigned char stk[A64_STK];    /* 208: the bytes from the entry sp upwards */
};
_Static_assert(offsetof(struct a64_regs, sp) == 72, "a64_regs layout");
_Static_assert(offsetof(struct a64_regs, q) == 80, "a64_regs layout");
_Static_assert(offsetof(struct a64_regs, stk) == 208, "a64_regs layout");

/* The AAPCS64 `va_list` (AAPCS64, appendix "Variable argument lists"). */
struct a64_va { void *stack, *gr_top, *vr_top; int gr_offs, vr_offs; };
_Static_assert(sizeof(struct a64_va) == sizeof(va_list), "a64_va layout");

/* stubs.S */
extern struct a64_regs a64_cap HIDDEN;      /* written by a64_bstub and a64_rec */
extern void *a64_btarget HIDDEN;            /* where a64_bstub goes */
void a64_bstub(void) HIDDEN;
void a64_rec(void) HIDDEN;
extern void (*a64_rec_check)(void) HIDDEN;  /* called by a64_rec after its capture */
extern uint64_t a64_rec_x[2] HIDDEN;        /* a64_rec's x0 and x1 at return */
extern uint64_t a64_rec_retsize HIDDEN;     /* bytes of a64_rec_retmem a64_rec copies to */
extern uint64_t a64_rec_resreg HIDDEN;      /* ... [x<a64_rec_resreg>] (0-8, from a64_cap) */
extern unsigned char a64_rec_retmem[4096] HIDDEN;
extern struct a64_regs a64_ecap HIDDEN;     /* written by a64_estub */
extern void *a64_etarget HIDDEN;            /* where a64_estub goes */
void a64_estub(void) HIDDEN;
void a64_skew_estub(void) HIDDEN;            /* a64_estub with sp 8 lower (--mutate spSkew) */
extern uint64_t a64_replay_skew HIDDEN;     /* bytes a64_replay lowers sp by (8 under spSkew) */
extern uint64_t a64_replay_sp HIDDEN;       /* sp at the replayed callee's entry */
void a64_helper(void) HIDDEN;
void a64_replay(void *fn, struct a64_regs *st) HIDDEN;

/* harness.c */
void fillpat(void *p, size_t n, unsigned seed);
void poisonfill(void *p, size_t n, unsigned seed);
int cmpmask(const void *a, const void *b, size_t n, const unsigned char *mask);
void a64_fail(const char *test, const char *what);
extern int checks;
#define CHECK(cond, test, what) do { checks++; if (!(cond)) a64_fail(test, what); } while (0)
/* Runs a test, reporting a signal (a fault, a trap) as a failure of it and going on. */
void a64_run(const char *test, void (*fn)(void));
/* The generated function under test, for the unwinding check of a64_helper_c. */
extern void *a64_gen HIDDEN;
extern const char *a64_test HIDDEN;

/* The oracle (harness.c): which location a GCC callee of (T, long) consumes a T from. */
struct oc_case {
  const char *name;
  void (*fn)(void);                 /* the GCC callee */
  size_t size;
  const unsigned char *mask;        /* the meaningful bits */
  const void *v0, *v1;              /* two values, differing in every meaningful bit */
  int verdict, k;                   /* the classifier's: OC_FP (refused), OC_NONE, OC_GP (k
                                       registers) or OC_REF */
};
enum { OC_FP, OC_NONE, OC_GP, OC_REF };
/* The largest oracle candidate (each one's size is asserted against it). */
#define A64_OC_MAX 4096
extern unsigned char a64_oc_got[A64_OC_MAX] HIDDEN;
extern long a64_oc_s HIDDEN;
void a64_oracle(const struct oc_case *c);
