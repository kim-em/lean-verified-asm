/*
 * Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
 * Released under the MIT licence, see the LICENSE file.
 *
 * Hardening harness: runs the functions of cet-{cm}.s / nocet-{cm}.s / incompat-{cm}.s
 * (tests/HardeningGen.lean), including calls through function pointers to generated and C
 * functions and both jump tables. With -DSHSTK_SUBSET (for cet-{cm}.s, which has only the
 * shadow-stack compatible functions: no h_frame, whose indirect call the shadow-stack check
 * refuses, and no switches, whose table dispatch it refuses) neither h_frame nor the switches
 * are called. Built with -fcf-protection=full (or none); it must run on a
 * CPU without CET (endbr64 is a NOP there). Prints "cet: N checks, M failures".
 */
#include <stdio.h>

extern long h_leaf(long);
#ifndef SHSTK_SUBSET
extern long h_frame(long (*)(long), long);
extern long h_switch_n(long);
extern long h_switch_e(long);
#endif
extern long h_callc(long);
extern long h_dyn(long);
extern long h_prot(long);
extern long h_prot_dyn(long);

static long checks, failures;
#define CHECK(cond, ...)                                    \
  do {                                                      \
    checks++;                                               \
    if (!(cond)) {                                          \
      failures++;                                           \
      printf("FAIL: " __VA_ARGS__);                         \
      printf("\n");                                         \
    }                                                       \
  } while (0)

long c_twice(long x) { return 2 * x; }

#ifndef SHSTK_SUBSET
static long ref_switch(long x, long n) { return x >= 0 && x < n ? 100 + 7 * x : -1; }
#endif

int main(void) {
#ifndef SHSTK_SUBSET
  long (*volatile fp)(long);
#endif
  for (long x = -3; x < 12; x++) {
    CHECK(h_leaf(x) == 3 * x + 1, "h_leaf(%ld)", x);
#ifndef SHSTK_SUBSET
    fp = h_leaf;
    CHECK(h_frame(fp, x) == 3 * x + 2, "h_frame(h_leaf, %ld)", x);
    fp = c_twice;
    CHECK(h_frame(fp, x) == 2 * x + 1, "h_frame(c_twice, %ld)", x);
    CHECK(h_switch_n(x) == ref_switch(x, 9), "h_switch_n(%ld) = %ld", x, h_switch_n(x));
    CHECK(h_switch_e(x) == ref_switch(x, 6), "h_switch_e(%ld) = %ld", x, h_switch_e(x));
    fp = h_switch_e;
    CHECK(fp(x) == ref_switch(x, 6), "h_switch_e(%ld) through a pointer", x);
#endif
    CHECK(h_callc(x) == 2 * x + 2, "h_callc(%ld)", x);
    CHECK(h_prot(x) == x + 5, "h_prot(%ld)", x);
  }
#ifndef SHSTK_SUBSET
  CHECK(h_switch_n(1L << 32) == -1 && h_switch_e(-1L) == -1, "switch out of range");
#endif
  for (long n = 0; n < 20000; n += 997) {
    CHECK(h_dyn(n) == 14, "h_dyn(%ld)", n);
    CHECK(h_prot_dyn(n) == 14, "h_prot_dyn(%ld)", n);
  }
  printf("cet: %ld checks, %ld failures\n", checks, failures);
  return failures != 0;
}
