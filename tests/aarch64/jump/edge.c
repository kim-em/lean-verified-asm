/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The jump-table harness's edge program (tests/aarch64/jump-harness.sh): a static executable
 * with no C library, linked with the generated edge switch lx_sw0 (edge/edge.s, a three-entry
 * Jump.tableChecked) and GCC's c_sw0 (edge/ref.c), with .text and .rodata placed so that one
 * table entry is exactly at an end of the signed 32-bit range. It calls lx_sw0 at the indices
 * -3 to 5, 2^32, 2^32 + 1, INT64_MIN and INT64_MAX, compares each with c_sw0, and writes
 * "edge: ok N checks" (N = 13) or "edge: FAIL at call I" with write(2), then exits with 0 or 1.
 * It uses no C library and no string literal. The script links edge.o first, so that its .text
 * and its .rodata (the table) start the output's sections, and checks the entry's linked value
 * from the output itself.
 */

long lx_sw0(long);
long c_sw0(long);

static long sys3(long nr, long a, long b, long c) {
  register long x8 __asm__("x8") = nr;
  register long x0 __asm__("x0") = a;
  register long x1 __asm__("x1") = b;
  register long x2 __asm__("x2") = c;
  __asm__ volatile("svc #0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2) : "memory");
  return x0;
}

/* Appends the decimal digits of v to b at *n. */
static void num(char *b, int *n, long v) {
  char d[24];
  int k = 0;
  do { d[k++] = (char)('0' + v % 10); v /= 10; } while (v);
  while (k) b[(*n)++] = d[--k];
}

/* Appends the word w (a little-endian packing of up to 8 characters) to b at *n. */
static void word(char *b, int *n, unsigned long w) {
  for (; w; w >>= 8) b[(*n)++] = (char)(w & 0xff);
}

__attribute__((noreturn)) void _start(void) {
  char b[64];
  int n = 0;
  long calls = 0, bad = -1;
  for (long i = 0; i < 13; i++) {
    long x = i < 9 ? i - 3 : i == 9 ? (1L << 32) : i == 10 ? (1L << 32) + 1
      : i == 11 ? (long)(1UL << 63) : (long)((1UL << 63) - 1);
    calls++;
    if (lx_sw0(x) != c_sw0(x) && bad < 0) bad = i;
  }
  word(b, &n, 0x203a65676465UL); /* "edge: " */
  if (bad < 0) {
    word(b, &n, 0x206b6fUL);     /* "ok " */
    num(b, &n, calls);
    word(b, &n, 0x736b63656863UL << 8 | 0x20); /* " checks" */
  } else {
    word(b, &n, 0x7461204c494146UL); /* "FAIL at" */
    word(b, &n, 0x6c6c616320UL);     /* " call" */
    b[n++] = ' ';
    num(b, &n, bad);
  }
  b[n++] = '\n';
  sys3(64, 1, (long)b, n);
  sys3(93, bad >= 0, 0, 0);
  __builtin_unreachable();
}
