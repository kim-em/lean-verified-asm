/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * Builtins and Select harness driver: runs every generated function (builtins_cases.h, from
 * builtins-gen) through bt_call (trampoline.S) on edge and random inputs, and checks
 *   - bswap against __builtin_bswap16/32/64;
 *   - clz/ctz against __builtin_clzll/__builtin_ctzll on nonzero inputs and against the
 *     defined result (the operand width) at zero, where GCC's builtins are undefined; the
 *     lzcnt/tzcnt forms only when the CPU has LZCNT/BMI1 (otherwise they would execute as
 *     bsr/bsf);
 *   - Select (GPR and xmm) for every condition code against a C ternary: with flags set by the
 *     trampoline, the condition is evaluated on the flag bits; with flags set by the generated
 *     `cmpq %rb, %ra`, it is the C comparison of the two values (signed, unsigned, equality,
 *     sign, overflow, parity), and the flags are checked against the expected flags of the cmp;
 *   - the destination's bits above the operand width (kept at 16 bits, cleared at 32);
 *   - every register outside the block's clobbers keeps its value (all 16 GPRs including
 *     %rsp, all 16 xmm registers), and so do the status flags unless clobbered;
 *   - fabs/fneg against C's fabsf/fabs and unary minus on the bit patterns (edge values: zeros,
 *     infinities, quiet and signalling NaNs of both signs, subnormals, extremes; then random
 *     ones), with the rest of bits 127:0 cleared (fabs, as andps/andpd with a zero-extended
 *     mask) or kept (fneg), and Const.zero (xorps) clearing bits 127:0; the flags are kept;
 *   - fma against C's fmaf/fma (one rounding) on edge values, on random bit patterns and on
 *     cancelling inputs (acc = -(x * y) rounded, so the result is the product's rounding
 *     error), with bits 127:w of the accumulator kept; a NaN result need only be a NaN (the
 *     payload C's fma picks may differ); only when the CPU has FMA;
 *   - trap raises SIGILL (in a forked child) and does not fall through.
 *
 * Usage: builtins_test [ITERS]   (random inputs per case besides the edge values; default 32)
 */
#define _GNU_SOURCE
#include <cpuid.h>
#include <math.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

struct bt_case {
  void (*fn)(void);
  int kind, w, feature, dst, src, tmp, cc, cmp, a, b;
};
#include "builtins_cases.h"

enum { K_BSWAP, K_CLZ, K_CTZ, K_SELGPR, K_SELXMM, K_TRAP, K_FABS, K_FNEG, K_ZERO, K_FMA };
static const char *kind_names[] = {"bswap", "clz", "ctz", "select.gpr", "select.xmm", "trap",
                                   "fabs", "fneg", "zero", "fma"};
static const char *cc_names[] = {"o", "no", "c", "nc", "z", "nz", "be", "a",
                                 "s", "ns", "p", "np", "l", "ge", "le", "g"};
static const char *reg_names[] = {"rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp",
                                  "r8",  "r9",  "r10", "r11", "r12", "r13", "r14", "r15"};

void (*bt_fn)(void);
uint64_t bt_saved_rsp;
uint64_t bt_in_regs[16], bt_out_regs[16];
uint64_t bt_in_xmm[32], bt_out_xmm[32];
uint64_t bt_in_flags, bt_out_flags;
extern void bt_call(void (*fn)(void));

#define F_CF (1u << 0)
#define F_PF (1u << 2)
#define F_AF (1u << 4)
#define F_ZF (1u << 6)
#define F_SF (1u << 7)
#define F_OF (1u << 11)
#define F_STATUS (F_CF | F_PF | F_AF | F_ZF | F_SF | F_OF)

static uint64_t rng;
static uint64_t next(void) {
  rng ^= rng << 13;
  rng ^= rng >> 7;
  rng ^= rng << 17;
  return rng;
}

static int failures, checks;

static uint64_t mask(int w) { return w == 64 ? ~0ULL : (1ULL << w) - 1; }

/* The condition code on flag bits. */
static int cond_flags(int cc, uint64_t f) {
  int cf = !!(f & F_CF), pf = !!(f & F_PF), zf = !!(f & F_ZF), sf = !!(f & F_SF),
      of = !!(f & F_OF);
  switch (cc) {
  case 0: return of;
  case 1: return !of;
  case 2: return cf;
  case 3: return !cf;
  case 4: return zf;
  case 5: return !zf;
  case 6: return cf || zf;
  case 7: return !cf && !zf;
  case 8: return sf;
  case 9: return !sf;
  case 10: return pf;
  case 11: return !pf;
  case 12: return sf != of;
  case 13: return sf == of;
  case 14: return zf || sf != of;
  default: return !zf && sf == of;
  }
}

/* The condition after `cmp b, a` (AT&T: a - b), as a C comparison of a and b. */
static int cond_cmp(int cc, uint64_t a, uint64_t b) {
  int64_t sa = (int64_t)a, sb = (int64_t)b, d;
  int ovf = __builtin_sub_overflow(sa, sb, &d);
  uint64_t r = a - b;
  int even = !(__builtin_popcountll(r & 0xff) & 1);
  switch (cc) {
  case 0: return ovf;
  case 1: return !ovf;
  case 2: return a < b;
  case 3: return a >= b;
  case 4: return a == b;
  case 5: return a != b;
  case 6: return a <= b;
  case 7: return a > b;
  case 8: return (int64_t)r < 0;
  case 9: return (int64_t)r >= 0;
  case 10: return even;
  case 11: return !even;
  case 12: return sa < sb;
  case 13: return sa >= sb;
  case 14: return sa <= sb;
  default: return sa > sb;
  }
}

/* The status flags of `cmp b, a`. */
static uint64_t cmp_flags(uint64_t a, uint64_t b) {
  uint64_t r = a - b, f = 0;
  if (a < b) f |= F_CF;
  if (!(__builtin_popcountll(r & 0xff) & 1)) f |= F_PF;
  if (((a ^ b ^ r) >> 4) & 1) f |= F_AF;
  if (r == 0) f |= F_ZF;
  if (r >> 63) f |= F_SF;
  if (((a ^ b) & (a ^ r)) >> 63) f |= F_OF;
  return f;
}

/* A w-bit write of v to a register holding old. */
static uint64_t merge(int w, uint64_t old, uint64_t v) {
  v &= mask(w);
  if (w == 16) return (old & ~0xffffULL) | v;
  return v; /* 32 bits zero-extend; 64 bits replace */
}

static uint64_t ref_bswap(int w, uint64_t x) {
  switch (w) {
  case 16: return __builtin_bswap16((uint16_t)x);
  case 32: return __builtin_bswap32((uint32_t)x);
  default: return __builtin_bswap64(x);
  }
}

/* clz/ctz with the defined result at zero: GCC's builtins only for nonzero inputs. */
static uint64_t ref_clz(int w, uint64_t x) {
  x &= mask(w);
  return x == 0 ? (uint64_t)w : (uint64_t)(__builtin_clzll(x) - (64 - w));
}
static uint64_t ref_ctz(int w, uint64_t x) {
  x &= mask(w);
  return x == 0 ? (uint64_t)w : (uint64_t)__builtin_ctzll(x);
}

/* C's fabs and negation on bit patterns (GCC compiles them to the same bit operations, so NaN
   payloads and signs are as the hardware leaves them). */
static uint32_t ref_fabs32(uint32_t b) {
  float x;
  memcpy(&x, &b, 4);
  x = fabsf(x);
  memcpy(&b, &x, 4);
  return b;
}
static uint32_t ref_fneg32(uint32_t b) {
  float x;
  memcpy(&x, &b, 4);
  x = -x;
  memcpy(&b, &x, 4);
  return b;
}
static uint64_t ref_fabs64(uint64_t b) {
  double x;
  memcpy(&x, &b, 8);
  x = fabs(x);
  memcpy(&b, &x, 8);
  return b;
}
static uint64_t ref_fneg64(uint64_t b) {
  double x;
  memcpy(&x, &b, 8);
  x = -x;
  memcpy(&b, &x, 8);
  return b;
}

/* Edge bit patterns: +-0, +-1, +-inf, quiet and signalling NaNs (both signs), the smallest and
   largest subnormals, the smallest normal and the largest finite value. */
static const uint32_t edges32[] = {0, 0x80000000u, 0x3f800000u, 0xbf800000u, 0x7f800000u,
                                   0xff800000u, 0x7fc00000u, 0xffc00001u, 0x7f800001u,
                                   0xffa00000u, 1, 0x807fffffu, 0x00800000u, 0xff7fffffu};
static const uint64_t edges64[] = {0, 0x8000000000000000ULL, 0x3ff0000000000000ULL,
                                   0xbff0000000000000ULL, 0x7ff0000000000000ULL,
                                   0xfff0000000000000ULL, 0x7ff8000000000000ULL,
                                   0xfff8000000000001ULL, 0x7ff0000000000001ULL,
                                   0xfff4000000000000ULL, 1, 0x800fffffffffffffULL,
                                   0x0010000000000000ULL, 0xffefffffffffffffULL};
#define NEDGES_F 14

/* C's fma on bit patterns, and NaN tests. */
static uint32_t ref_fma32(uint32_t a, uint32_t b, uint32_t c) {
  float x, y, z;
  memcpy(&x, &a, 4), memcpy(&y, &b, 4), memcpy(&z, &c, 4);
  x = fmaf(x, y, z);
  memcpy(&a, &x, 4);
  return a;
}
static uint64_t ref_fma64(uint64_t a, uint64_t b, uint64_t c) {
  double x, y, z;
  memcpy(&x, &a, 8), memcpy(&y, &b, 8), memcpy(&z, &c, 8);
  x = fma(x, y, z);
  memcpy(&a, &x, 8);
  return a;
}
static int isnan32(uint32_t b) { return (b & 0x7fffffffu) > 0x7f800000u; }
static int isnan64(uint64_t b) { return (b & 0x7fffffffffffffffULL) > 0x7ff0000000000000ULL; }

/* A random factor: random bits, or a value with an exponent near 0 and a random fraction. */
static uint64_t fma_factor(int w) {
  uint64_t r = next();
  if (next() % 2) return w == 32 ? (uint32_t)r : r;
  if (w == 32) return (r & 0x807fffffu) | ((uint32_t)(127 - 20 + next() % 41) << 23);
  return (r & 0x800fffffffffffffULL) | ((1023 - 40 + next() % 81) << 52);
}

static int have_lzcnt, have_bmi1, have_fma;

static void cpu_features(void) {
  unsigned a, b, c, d;
  if (__get_cpuid(1, &a, &b, &c, &d)) have_fma = (c >> 12) & 1;
  if (__get_cpuid(0x80000001, &a, &b, &c, &d)) have_lzcnt = (c >> 5) & 1;
  if (__get_cpuid_count(7, 0, &a, &b, &c, &d)) have_bmi1 = (b >> 3) & 1;
}

static void fail(int i, const struct bt_case *c, const char *what, uint64_t got, uint64_t want) {
  failures++;
  if (failures <= 30)
    printf("  FAIL case %d (%s w=%d feature=%d dst=%d src=%d tmp=%d cc=%s cmp=%d a=%s b=%s): "
           "%s: got %#llx, want %#llx\n",
           i, kind_names[c->kind], c->w, c->feature, c->dst, c->src, c->tmp, cc_names[c->cc],
           c->cmp, reg_names[c->a], reg_names[c->b], what, (unsigned long long)got,
           (unsigned long long)want);
}

static void expect(int i, const struct bt_case *c, const char *what, uint64_t got, uint64_t want) {
  checks++;
  if (got != want) fail(i, c, what, got, want);
}

/* An input value for a w-bit operand: edge value k (while k < nedges), else random; bits above
   w are random garbage half the time. */
static int nedges(int w) { return 4 + 2 * w; }
static uint64_t operand(int w, int k) {
  uint64_t v;
  if (k == 0) v = 0;
  else if (k == 1) v = 1;
  else if (k == 2) v = mask(w);
  else if (k == 3) v = 1ULL << (w - 1);
  else if (k < 4 + w) v = 1ULL << (k - 4);
  else if (k < 4 + 2 * w) v = (1ULL << (k - 4 - w)) - 1 + (1ULL << (k - 4 - w)); /* 2^(j+1)-1 */
  else {
    v = next();
    int sh = (int)(next() % 64);
    if (next() % 2) v >>= sh; /* vary the leading zeros */
    if (next() % 2) v <<= (next() % 64) & 63; /* and the trailing ones */
  }
  v &= mask(w);
  if (w < 64 && next() % 2) v |= next() & ~mask(w);
  return v;
}

/* A pair for `cmp`: equal, adjacent, sign boundaries, or random. */
static void cmp_pair(uint64_t *a, uint64_t *b) {
  static const uint64_t edges[] = {0, 1, 0x7fffffffffffffffULL, 0x8000000000000000ULL,
                                   0xffffffffffffffffULL, 0x80, 0x7f, 0x10};
  *a = next() % 3 == 0 ? edges[next() % 8] : next();
  switch (next() % 4) {
  case 0: *b = *a; break;
  case 1: *b = *a + 1; break;
  case 2: *b = *a - 1; break;
  default: *b = next() % 3 == 0 ? edges[next() % 8] : next(); break;
  }
}

static void run_trap(int i, const struct bt_case *c) {
  fflush(stdout);
  pid_t pid = fork();
  if (pid == 0) {
    signal(SIGILL, SIG_DFL);
    bt_call(c->fn);
    _exit(0); /* fell through */
  }
  int status = 0;
  waitpid(pid, &status, 0);
  checks++;
  if (!(WIFSIGNALED(status) && WTERMSIG(status) == SIGILL))
    fail(i, c, "trap: child status", (uint64_t)status, SIGILL);
}

static int skipped, skipped_fma;

static void run_case(int i, const struct bt_case *c, int iters) {
  if (c->kind == K_TRAP) {
    run_trap(i, c);
    return;
  }
  if (c->feature && ((c->kind == K_CLZ && !have_lzcnt) || (c->kind == K_CTZ && !have_bmi1))) {
    skipped++;
    return;
  }
  if (c->kind == K_FMA && !have_fma) {
    skipped_fma++;
    return;
  }
  int w = c->w;
  int isf = c->kind == K_FABS || c->kind == K_FNEG || c->kind == K_ZERO || c->kind == K_FMA;
  int n = (c->kind == K_SELGPR || c->kind == K_SELXMM ? 8 : isf ? NEDGES_F : nedges(w)) + iters;
  for (int k = 0; k < n; k++) {
    for (int r = 0; r < 16; r++) bt_in_regs[r] = next();
    for (int r = 0; r < 32; r++) bt_in_xmm[r] = next();
    bt_in_flags = (next() & F_STATUS) | 2;
    uint64_t flags_before = bt_in_flags & F_STATUS;
    if (c->cmp) {
      uint64_t a, b;
      cmp_pair(&a, &b);
      bt_in_regs[c->a] = a;
      if (c->b != c->a) bt_in_regs[c->b] = b;
      flags_before = cmp_flags(bt_in_regs[c->a], bt_in_regs[c->b]);
    }
    int clob_flags = 0, clob[16] = {0}, clob_x = -1, clob_x2 = -1;
    switch (c->kind) {
    case K_BSWAP: {
      uint64_t x = operand(w, k);
      bt_in_regs[c->dst] = x;
      bt_call(c->fn);
      expect(i, c, "bswap", bt_out_regs[c->dst], merge(w, x, ref_bswap(w, x)));
      clob[c->dst] = 1;
      clob_flags = w == 16;
      break;
    }
    case K_CLZ:
    case K_CTZ: {
      uint64_t x = operand(w, k);
      bt_in_regs[c->src] = x;
      uint64_t old = bt_in_regs[c->dst];
      bt_call(c->fn);
      uint64_t want = c->kind == K_CLZ ? ref_clz(w, x) : ref_ctz(w, x);
      expect(i, c, c->kind == K_CLZ ? "clz" : "ctz", bt_out_regs[c->dst], merge(w, old, want));
      clob[c->dst] = 1;
      if (!c->feature) clob[c->tmp] = 1;
      clob_flags = 1;
      break;
    }
    case K_SELGPR: {
      uint64_t d = bt_in_regs[c->dst], s = bt_in_regs[c->src];
      int cond = c->cmp ? cond_cmp(c->cc, bt_in_regs[c->a], bt_in_regs[c->b])
                        : cond_flags(c->cc, flags_before);
      bt_call(c->fn);
      expect(i, c, "select.gpr", bt_out_regs[c->dst], merge(w, d, cond ? s : d));
      if (c->cmp) /* the C comparison agrees with the condition on the cmp's flags */
        expect(i, c, "cmp condition", cond, cond_flags(c->cc, flags_before));
      clob[c->dst] = 1;
      break;
    }
    case K_SELXMM: {
      uint64_t d0 = bt_in_xmm[2 * c->dst], d1 = bt_in_xmm[2 * c->dst + 1];
      uint64_t s0 = bt_in_xmm[2 * c->src], s1 = bt_in_xmm[2 * c->src + 1];
      int cond = c->cmp ? cond_cmp(c->cc, bt_in_regs[c->a], bt_in_regs[c->b])
                        : cond_flags(c->cc, flags_before);
      bt_call(c->fn);
      expect(i, c, "select.xmm low", bt_out_xmm[2 * c->dst], cond ? s0 : d0);
      expect(i, c, "select.xmm high", bt_out_xmm[2 * c->dst + 1], cond ? s1 : d1);
      clob_x = c->dst;
      break;
    }
    case K_FABS:
    case K_FNEG: {
      uint64_t lo = bt_in_xmm[2 * c->dst], hi = bt_in_xmm[2 * c->dst + 1];
      if (k < NEDGES_F) { /* an edge pattern in the low lane, garbage above it */
        if (w == 32) lo = (lo & ~0xffffffffULL) | edges32[k];
        else lo = edges64[k];
        bt_in_xmm[2 * c->dst] = lo;
      }
      bt_call(c->fn);
      uint64_t want_lo, want_hi;
      if (w == 32) {
        uint32_t x = (uint32_t)lo;
        if (c->kind == K_FABS) want_lo = ref_fabs32(x), want_hi = 0;
        else want_lo = (lo & ~0xffffffffULL) | ref_fneg32(x), want_hi = hi;
      } else {
        if (c->kind == K_FABS) want_lo = ref_fabs64(lo), want_hi = 0;
        else want_lo = ref_fneg64(lo), want_hi = hi;
      }
      expect(i, c, c->kind == K_FABS ? "fabs low" : "fneg low", bt_out_xmm[2 * c->dst], want_lo);
      expect(i, c, c->kind == K_FABS ? "fabs high" : "fneg high", bt_out_xmm[2 * c->dst + 1],
             want_hi);
      clob_x = c->dst;
      clob_x2 = c->src;
      clob[c->tmp] = 1;
      break;
    }
    case K_FMA: {
      /* dst = acc, src = x, tmp = y (xmm indices, possibly equal); set in that order, then
         read back, so aliased registers hold one value. */
      uint64_t m = w == 32 ? 0xffffffffULL : ~0ULL;
      uint64_t xv, yv, av;
      if (k < NEDGES_F) {
        xv = w == 32 ? edges32[k] : edges64[k];
        yv = w == 32 ? edges32[(5 * k + 3) % NEDGES_F] : edges64[(5 * k + 3) % NEDGES_F];
        av = w == 32 ? edges32[(3 * k + 1) % NEDGES_F] : edges64[(3 * k + 1) % NEDGES_F];
      } else {
        xv = fma_factor(w), yv = fma_factor(w);
        if (next() % 2) { /* cancel the rounded product */
          if (w == 32) {
            float x, y;
            uint32_t a32, x32 = (uint32_t)xv, y32 = (uint32_t)yv;
            memcpy(&x, &x32, 4), memcpy(&y, &y32, 4);
            x = -(x * y);
            memcpy(&a32, &x, 4);
            av = a32;
          } else {
            double x, y;
            memcpy(&x, &xv, 8), memcpy(&y, &yv, 8);
            x = -(x * y);
            memcpy(&av, &x, 8);
          }
        } else av = fma_factor(w);
      }
      bt_in_xmm[2 * c->dst] = (bt_in_xmm[2 * c->dst] & ~m) | av;
      bt_in_xmm[2 * c->src] = (bt_in_xmm[2 * c->src] & ~m) | xv;
      bt_in_xmm[2 * c->tmp] = (bt_in_xmm[2 * c->tmp] & ~m) | yv;
      uint64_t lo = bt_in_xmm[2 * c->dst], hi = bt_in_xmm[2 * c->dst + 1];
      xv = bt_in_xmm[2 * c->src] & m, yv = bt_in_xmm[2 * c->tmp] & m, av = lo & m;
      bt_call(c->fn);
      uint64_t got = bt_out_xmm[2 * c->dst];
      uint64_t want = w == 32 ? ref_fma32((uint32_t)xv, (uint32_t)yv, (uint32_t)av)
                              : ref_fma64(xv, yv, av);
      int nan = w == 32 ? isnan32((uint32_t)want) : isnan64(want);
      if (nan) expect(i, c, "fma NaN", w == 32 ? isnan32((uint32_t)got) : isnan64(got), 1);
      else expect(i, c, "fma low lane", got & m, want);
      expect(i, c, "fma bits 63:w", got & ~m, lo & ~m);
      expect(i, c, "fma high", bt_out_xmm[2 * c->dst + 1], hi);
      clob_x = c->dst;
      break;
    }
    case K_ZERO: {
      bt_call(c->fn);
      expect(i, c, "zero low", bt_out_xmm[2 * c->dst], 0);
      expect(i, c, "zero high", bt_out_xmm[2 * c->dst + 1], 0);
      clob_x = c->dst;
      break;
    }
    }
    for (int r = 0; r < 16; r++) {
      if (r == 6) expect(i, c, "%rsp", bt_out_regs[6], bt_saved_rsp);
      else if (!clob[r]) expect(i, c, reg_names[r], bt_out_regs[r], bt_in_regs[r]);
    }
    for (int x = 0; x < 16; x++)
      if (x != clob_x && x != clob_x2) {
        expect(i, c, "xmm low (unclobbered)", bt_out_xmm[2 * x], bt_in_xmm[2 * x]);
        expect(i, c, "xmm high (unclobbered)", bt_out_xmm[2 * x + 1], bt_in_xmm[2 * x + 1]);
      }
    if (!clob_flags) expect(i, c, "flags", bt_out_flags & F_STATUS, flags_before);
  }
}

int main(int argc, char **argv) {
  int iters = argc > 1 ? atoi(argv[1]) : 32;
  rng = BT_SEED * 2654435761ULL + 88172645463325252ULL;
  cpu_features();
  for (int i = 0; i < BT_NCASES; i++) run_case(i, &bt_cases[i], iters);
  printf("%d cases, %d checks, %d failures", BT_NCASES, checks, failures);
  if (skipped) printf(" (%d lzcnt/tzcnt cases skipped: CPU lacks LZCNT or BMI1)", skipped);
  if (skipped_fma) printf(" (%d fma cases skipped: CPU lacks FMA)", skipped_fma);
  printf("\n");
  return failures != 0;
}
