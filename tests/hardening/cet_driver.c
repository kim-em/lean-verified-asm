/*
 * Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
 * Released under the MIT licence, see the LICENSE file.
 *
 * Hardening harness: runs the functions of cet-{cm}.s / nocet-{cm}.s / incompat-{cm}.s
 * (tests/HardeningGen.lean), including calls through function pointers to generated and C
 * functions and both jump tables. With -DNO_FPTR (for cet-{cm}.s, which has no h_frame:
 * the shadow-stack check refuses its indirect call) h_frame is not called. Built with -fcf-protection=full (or none); it must run on a
 * CPU without CET (endbr64 is a NOP there). Prints "cet: N checks, M failures".
 */
#include <stdio.h>

extern long h_leaf(long);
#ifndef NO_FPTR
extern long h_frame(long (*)(long), long);
#endif
extern long h_callc(long);
extern long h_dyn(long);
extern long h_prot(long);
extern long h_prot_dyn(long);
extern long h_switch_n(long);
extern long h_switch_e(long);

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

static long ref_switch(long x, long n) { return x >= 0 && x < n ? 100 + 7 * x : -1; }

int main(void) {
  long (*volatile fp)(long);
  for (long x = -3; x < 12; x++) {
    CHECK(h_leaf(x) == 3 * x + 1, "h_leaf(%ld)", x);
#ifndef NO_FPTR
    fp = h_leaf;
    CHECK(h_frame(fp, x) == 3 * x + 2, "h_frame(h_leaf, %ld)", x);
    fp = c_twice;
    CHECK(h_frame(fp, x) == 2 * x + 1, "h_frame(c_twice, %ld)", x);
#endif
    CHECK(h_callc(x) == 2 * x + 2, "h_callc(%ld)", x);
    CHECK(h_prot(x) == x + 5, "h_prot(%ld)", x);
    CHECK(h_switch_n(x) == ref_switch(x, 9), "h_switch_n(%ld) = %ld", x, h_switch_n(x));
    CHECK(h_switch_e(x) == ref_switch(x, 6), "h_switch_e(%ld) = %ld", x, h_switch_e(x));
    fp = h_switch_e;
    CHECK(fp(x) == ref_switch(x, 6), "h_switch_e(%ld) through a pointer", x);
  }
  CHECK(h_switch_n(1L << 32) == -1 && h_switch_e(-1L) == -1, "switch out of range");
  for (long n = 0; n < 20000; n += 997) {
    CHECK(h_dyn(n) == 14, "h_dyn(%ld)", n);
    CHECK(h_prot_dyn(n) == 14, "h_prot_dyn(%ld)", n);
  }
  printf("cet: %ld checks, %ld failures\n", checks, failures);
  return failures != 0;
}
