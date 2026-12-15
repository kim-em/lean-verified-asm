/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The driver of tests/aarch64/e2e.sh: calls the functions of sum.json, bits.json and
 * relax.json (written by lean-verified-asm --target=aarch64, assembled by `as`) and checks
 * each result against C's. Prints one line per failure and exits 1 if any; prints
 * "e2e: ok" and exits 0 otherwise.
 */
#include <stdint.h>
#include <stdio.h>

long sum(const long *a, long n);
void bits(uint64_t x, uint64_t y, uint64_t out[21], uint64_t z);
long relax(long a, long b, long c);
extern long counter;

/* Called by sum.json with `bl`. */
long scale(long x) { return 3 * x + 1; }

static int fails;
static void check(const char *what, uint64_t x, uint64_t y, uint64_t got, uint64_t want) {
  if (got != want) {
    printf("FAIL: %s (x = %#llx, y = %#llx): got %#llx, expected %#llx\n", what,
           (unsigned long long)x, (unsigned long long)y, (unsigned long long)got,
           (unsigned long long)want);
    fails++;
  }
}

static uint64_t clz64(uint64_t x) { uint64_t n = 0; while (n < 64 && !(x >> (63 - n) & 1)) n++; return n; }
static uint64_t clz32(uint32_t x) { uint64_t n = 0; while (n < 32 && !(x >> (31 - n) & 1)) n++; return n; }
static uint64_t bswap64(uint64_t x) {
  uint64_t r = 0;
  for (int i = 0; i < 8; i++) r |= (x >> (8 * i) & 0xff) << (56 - 8 * i);
  return r;
}
static uint32_t bswap32(uint32_t x) {
  uint32_t r = 0;
  for (int i = 0; i < 4; i++) r |= (x >> (8 * i) & 0xff) << (24 - 8 * i);
  return r;
}
/* Sign-extends the low `bits` bits of x. */
static uint64_t sext(uint64_t x, int bits) {
  uint64_t m = (uint64_t)1 << (bits - 1);
  x &= (m << 1) - 1;
  return (x ^ m) - m;
}

/* z is the third operand: the madd addend and csel's second choice, distinct from x and y. */
static void check_bits(uint64_t x, uint64_t y, uint64_t z) {
  uint64_t out[21];
  uint32_t x32 = (uint32_t)x, y32 = (uint32_t)y;
  const char *names[21] = {
    "and x, #0xff00ff00ff00ff00", "orr w, #0x0f0f0f0f", "eor x, #0x5555555555555555",
    "and w, #0xfffffffe", "ubfx x, #8, #12", "sbfx x, #4, #16", "bfi x, #16, #8", "lsl x, #3",
    "asr x, #5", "lsl w, #4", "csel lo (x, z)", "cset lt", "csinc eq", "madd (x y + z)", "smulh", "udiv x",
    "udiv w", "clz x", "clz w", "rev x", "rev w"};
  uint64_t want[21] = {
    x & 0xff00ff00ff00ff00u,
    x32 | 0x0f0f0f0fu,
    x ^ 0x5555555555555555u,
    x32 & 0xfffffffeu,
    (x >> 8) & 0xfff,
    sext(x >> 4, 16),
    (y & ~((uint64_t)0xff << 16)) | ((x & 0xff) << 16),
    x << 3,
    sext(x >> 5, 59),
    (uint32_t)(x32 << 4),
    x < y ? x : z,
    (int64_t)x < (int64_t)y,
    x == y ? x : y + 1,
    x * y + z,
    (uint64_t)(((__int128)(int64_t)x * (__int128)(int64_t)y) >> 64),
    y == 0 ? 0 : x / y,
    y32 == 0 ? 0 : x32 / y32,
    clz64(x),
    clz32(x32),
    bswap64(x),
    bswap32(x32)};
  for (int k = 0; k < 21; k++) out[k] = 0xdeadbeefdeadbeefu;
  bits(x, y, out, z);
  for (int k = 0; k < 21; k++) check(names[k], x, y, out[k], want[k]);
}

int main(void) {
  /* sum: the loop, the call to scale and the counter; a[3] needs the high word of the sum. */
  long a[5] = {1, 2, 3, 0x500000004, -5};
  for (long n = 1; n <= 5; n++) {
    long s = 0;
    for (long i = 0; i < n; i++) s += a[i];
    check("sum", (uint64_t)n, 0, (uint64_t)sum(a, n), (uint64_t)scale(s));
  }
  check("counter", 0, 0, (uint64_t)counter, 5);

  /* bits: fixed operands, then pseudo-random ones. */
  uint64_t fixed[] = {0, 1, 2, 0x7fffffffffffffffu, 0x8000000000000000u, 0xffffffffffffffffu,
                      0x0123456789abcdefu, 0x00000000ffffffffu, 0xfedcba9876543210u, 0x80000000u};
  int nf = sizeof fixed / sizeof fixed[0];
  for (int i = 0; i < nf; i++)
    for (int j = 0; j < nf; j++) check_bits(fixed[i], fixed[j], fixed[(i + j + 3) % nf] ^ 0xa5a5a5a5a5a5a5a5u);
  uint64_t s = 0x9e3779b97f4a7c15u;
  for (int i = 0; i < 1000; i++) {
    uint64_t x, y, z;
    s = s * 6364136223846793005u + 1442695040888963407u; x = s ^ (s >> 29);
    s = s * 6364136223846793005u + 1442695040888963407u; y = s ^ (s >> 31);
    if (i % 4 == 1) y >>= (s >> 58);   /* small divisors and equal-ish operands too */
    if (i % 4 == 2) y = x;
    s = s * 6364136223846793005u + 1442695040888963407u; z = s ^ (s >> 30);
    if (z == x || z == y) z = ~x & ~y;
    check_bits(x, y, z);
  }

  /* relax: every combination of taken and not-taken far branches; b and c include values
     whose low 32 bits are zero, so the compare and cbz must see all 64 bits. */
  long as[2] = {2, 3}, bcs[3] = {0, 7, 0x100000000};
  for (int i = 0; i < 2; i++)
    for (int j = 0; j < 3; j++)
      for (int k = 0; k < 3; k++) {
        long ra = as[i], rb = bcs[j], rc = bcs[k];
        long want = (ra & 1) + 2 * (rb == 0) + 4 * (rc != 0);
        if (want == 0) want = 8;
        check("relax", (uint64_t)(i * 9 + j * 3 + k), 0, (uint64_t)relax(ra, rb, rc), (uint64_t)want);
      }

  if (fails) { printf("e2e: %d failures\n", fails); return 1; }
  printf("e2e: ok\n");
  return 0;
}
