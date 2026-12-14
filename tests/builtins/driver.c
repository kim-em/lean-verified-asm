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
 *     %rsp, all 16 xmm registers), and so do the status flags unless clobbered; DF (set at
 *     random on entry) is kept; with AVX, bits 255:128 of every %ymm register are kept (but
 *     cleared in fma's accumulator, a VEX write; the declared clobbers themselves are checked against Kraken's full state in BuiltinTests);
 *   - fabs/fneg against C's fabsf/fabs and unary minus on the bit patterns (edge values: zeros,
 *     infinities, quiet and signalling NaNs of both signs, subnormals, extremes; then random
 *     ones), with the rest of bits 127:0 cleared (fabs, as andps/andpd with a zero-extended
 *     mask) or kept (fneg), and Const.zero (xorps) clearing bits 127:0; the flags are kept;
 *   - fmin/fmax (float, double) on every pair of edge values and on random pairs: against the
 *     documented policy (C11 F.10.9.2/3: one NaN, quiet or signalling, loses; two NaNs give
 *     the first, quieted; fmin(+-0, -+0) = -0, fmax = +0), computed here from C comparisons,
 *     and against libm's fmin/fminf/fmax/fmaxf wherever that is determinate (no signalling
 *     NaN, not two zeros of opposite signs; two NaNs compared as NaNs only); bits 127:lane of
 *     the destination kept;
 *   - (float)/(double) of a uint32_t and of a uint64_t against GCC's conversions (edge values:
 *     0, 1, 2^24/2^53 neighbourhoods, ties both ways, the 2^63 boundary, 2^64 - 1, values that
 *     need the sticky bit; then random ones with varied leading zeros); bits 127:lane kept;
 *   - (uint32_t)/(uint64_t) of a float/double against GCC's conversions where C defines them
 *     (-1 < x < 2^32 or 2^64), and elsewhere against the documented results (uint32_t: the 64-bit
 *     cvtts2si, so NaN and |x| >= 2^63 give 0x8000000000000000; uint64_t: NaN and x < -2^63
 *     give 0x8000000000000000, x >= 2^64 gives 0, otherwise the two's complement of the
 *     truncation). GCC's casts are only called in range (outside it they are undefined in C,
 *     so they are no oracle there);
 *   - fma against C's fmaf/fma (one rounding) on edge values, on random bit patterns and on
 *     cancelling inputs (acc = -(x * y) rounded, so the result is the product's rounding
 *     error), with bits 127:w of the accumulator kept; a NaN result need only be a NaN (the
 *     payload C's fma picks may differ); only when the CPU has FMA and the OS has enabled AVX;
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

enum { K_BSWAP, K_CLZ, K_CTZ, K_SELGPR, K_SELXMM, K_TRAP, K_FABS, K_FNEG, K_ZERO, K_FMIN,
       K_FMAX, K_U32TOF, K_U64TOF, K_FTOU32, K_FTOU64, K_FMA };
static const char *kind_names[] = {"bswap", "clz", "ctz", "select.gpr", "select.xmm", "trap",
                                   "fabs", "fneg", "zero", "fmin", "fmax", "u32tof", "u64tof",
                                   "ftou32", "ftou64", "fma"};
static const char *cc_names[] = {"o", "no", "c", "nc", "z", "nz", "be", "a",
                                 "s", "ns", "p", "np", "l", "ge", "le", "g"};
static const char *reg_names[] = {"rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp",
                                  "r8",  "r9",  "r10", "r11", "r12", "r13", "r14", "r15"};

void (*bt_fn)(void);
uint64_t bt_saved_rsp;
uint64_t bt_in_regs[16], bt_out_regs[16];
uint64_t bt_in_xmm[32], bt_out_xmm[32];
uint64_t bt_in_ymmhi[32], bt_out_ymmhi[32];
uint64_t bt_in_flags, bt_out_flags;
int bt_use_avx;
extern void bt_call(void (*fn)(void));

#define F_CF (1u << 0)
#define F_PF (1u << 2)
#define F_AF (1u << 4)
#define F_ZF (1u << 6)
#define F_SF (1u << 7)
#define F_OF (1u << 11)
#define F_STATUS (F_CF | F_PF | F_AF | F_ZF | F_SF | F_OF)
#define F_DF (1u << 10)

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


/* ---- fmin/fmax and the unsigned conversions ---- */

static float f32of(uint32_t b) { float x; memcpy(&x, &b, 4); return x; }
static uint32_t bitsf32(float x) { uint32_t b; memcpy(&b, &x, 4); return b; }
static double f64of(uint64_t b) { double x; memcpy(&x, &b, 8); return x; }
static uint64_t bitsf64(double x) { uint64_t b; memcpy(&b, &x, 8); return b; }

/* NaN tests and quieting on bit patterns of width w. */
static int nan_w(int w, uint64_t b) {
  return w == 32 ? ((b & 0x7f800000u) == 0x7f800000u && (b & 0x007fffffu) != 0)
                 : ((b & 0x7ff0000000000000ULL) == 0x7ff0000000000000ULL &&
                    (b & 0x000fffffffffffffULL) != 0);
}
static int snan_w(int w, uint64_t b) {
  return nan_w(w, b) && !(b & (w == 32 ? 0x00400000ULL : 0x0008000000000000ULL));
}
static uint64_t quiet_w(int w, uint64_t b) {
  return b | (w == 32 ? 0x00400000ULL : 0x0008000000000000ULL);
}
static int zero_w(int w, uint64_t b) { return (b & (mask(w) >> 1)) == 0; }

/* The documented fmin/fmax policy, from C comparisons on the values. */
static uint64_t ref_minmax(int w, int is_max, uint64_t a, uint64_t b) {
  int na = nan_w(w, a), nb = nan_w(w, b);
  if (na && nb) return quiet_w(w, a);
  if (na) return b;
  if (nb) return a;
  if (zero_w(w, a) && zero_w(w, b)) /* fmax: +0 unless both -0; fmin: -0 unless both +0 */
    return is_max ? (a & b) : (a | b);
  int lt = w == 32 ? f32of((uint32_t)a) < f32of((uint32_t)b) : f64of(a) < f64of(b);
  return (lt != is_max) ? a : b;
}

/* libm's fmin/fmax on bit patterns (through volatile, so GCC cannot fold them). */
static uint64_t libm_minmax(int w, int is_max, uint64_t a, uint64_t b) {
  if (w == 32) {
    volatile float x = f32of((uint32_t)a), y = f32of((uint32_t)b);
    return bitsf32(is_max ? fmaxf(x, y) : fminf(x, y));
  }
  volatile double x = f64of(a), y = f64of(b);
  return bitsf64(is_max ? fmax(x, y) : fmin(x, y));
}

/* Edge values for fmin/fmax: the float edges and +-2, +-0.5, a subnormal pair. */
static const uint32_t mm_edges32[] = {0, 0x80000000u, 0x3f800000u, 0xbf800000u, 0x7f800000u,
                                      0xff800000u, 0x7fc00000u, 0xffc00001u, 0x7f800001u,
                                      0xffa00000u, 1, 0x807fffffu, 0x00800000u, 0xff7fffffu,
                                      0x40000000u, 0xc0000000u, 0x3f000000u, 2};
static const uint64_t mm_edges64[] = {0, 0x8000000000000000ULL, 0x3ff0000000000000ULL,
                                      0xbff0000000000000ULL, 0x7ff0000000000000ULL,
                                      0xfff0000000000000ULL, 0x7ff8000000000000ULL,
                                      0xfff8000000000001ULL, 0x7ff0000000000001ULL,
                                      0xfff4000000000000ULL, 1, 0x800fffffffffffffULL,
                                      0x0010000000000000ULL, 0xffefffffffffffffULL,
                                      0x4000000000000000ULL, 0xc000000000000000ULL,
                                      0x3fe0000000000000ULL, 2};
#define NMM 18

/* A random lane for fmin/fmax: an edge or random bits. */
static uint64_t mm_random(int w) {
  switch (next() % 4) {
  case 0: return w == 32 ? mm_edges32[next() % NMM] : mm_edges64[next() % NMM];
  default: return next() & mask(w);
  }
}

/* uint64_t inputs to the conversions: boundaries and rounding cases. */
static const uint64_t u64_edges[] = {
    0, 1, 2, 0x7fffffffULL, 0x80000000ULL, 0xffffffffULL, 0x100000000ULL,
    0xffffffULL, 0x1000000ULL, 0x1000001ULL, 0x1000003ULL, 0x1000002ULL, /* 2^24 ties */
    0x1fffffffffffffULL, 0x20000000000000ULL, 0x20000000000001ULL, 0x20000000000003ULL,
    0x7ffffffffffffc00ULL, 0x7ffffffffffffdffULL, 0x7ffffffffffffe00ULL, 0x7fffffffffffffffULL,
    0x8000000000000000ULL, 0x8000000000000001ULL, 0x8000000000000400ULL, 0x8000000000000401ULL,
    0x8000000000000c00ULL, 0x8000000000000bffULL, 0x8000008000000000ULL, 0x8000008000000001ULL,
    0x8000018000000000ULL, 0x800000ffffffffffULL, 0xfffffffffffff7ffULL, 0xfffffffffffffbffULL,
    0xfffffffffffffc00ULL, 0xffffff7fffffffffULL, 0xffffff8000000000ULL, 0xfffffffffffffffeULL,
    0xffffffffffffffffULL, 0x9000000000000001ULL, 0xc000000000000401ULL, 0xb2d05e00ULL};
#define NU64 40

static uint64_t u64_random(void) {
  uint64_t v = next();
  if (next() % 2) v >>= next() % 64;
  if (next() % 4 == 0) v |= 1ULL << 63;
  return v;
}

/* GCC's conversions, out of line so that they are the compiled conversion code. The
   float -> unsigned ones are called only on inputs where C defines the cast. */
__attribute__((noinline)) static uint64_t gcc_u64tof(int w, uint64_t n) {
  return w == 32 ? bitsf32((float)n) : bitsf64((double)n);
}
__attribute__((noinline)) static uint64_t gcc_u32tof(int w, uint32_t n) {
  return w == 32 ? bitsf32((float)n) : bitsf64((double)n);
}
__attribute__((noinline)) static uint64_t gcc_ftou64(int w, uint64_t b) {
  return w == 32 ? (uint64_t)f32of((uint32_t)b) : (uint64_t)f64of(b);
}
__attribute__((noinline)) static uint64_t gcc_ftou32(int w, uint64_t b) {
  return w == 32 ? (uint64_t)(uint32_t)f32of((uint32_t)b) : (uint64_t)(uint32_t)f64of(b);
}

/* Floating-point inputs to float -> unsigned: boundaries (as doubles; narrowed for float). */
static double ftou_edge(int w, int k) {
  double two63 = 9223372036854775808.0, two64 = 18446744073709551616.0, two32 = 4294967296.0;
  float two63f = 9223372036854775808.0f, two64f = 18446744073709551616.0f,
        two32f = 4294967296.0f;
  if (w == 32) {
    float v[] = {0.0f, -0.0f, 0.5f, -0.5f, nextafterf(-1.0f, 0.0f), -1.0f, 1.0f, 1.5f,
                 2147483648.0f, nextafterf(two32f, 0.0f), two32f, nextafterf(two63f, 0.0f),
                 two63f, nextafterf(two63f, INFINITY), nextafterf(two64f, 0.0f), two64f,
                 -two63f, nextafterf(-two63f, -INFINITY), nextafterf(-two63f, 0.0f), INFINITY,
                 -INFINITY, NAN, -NAN, 1e-45f, 3.4028235e38f, -3.4028235e38f, 3e9f, 1e19f};
    return v[k];
  }
  double v[] = {0.0, -0.0, 0.5, -0.5, nextafter(-1.0, 0.0), -1.0, 1.0, 1.5,
                2147483648.0, nextafter(two32, 0.0), two32, nextafter(two63, 0.0),
                two63, nextafter(two63, INFINITY), nextafter(two64, 0.0), two64,
                -two63, nextafter(-two63, -INFINITY), nextafter(-two63, 0.0), INFINITY,
                -INFINITY, NAN, -NAN, 5e-324, 1.7976931348623157e308, -1.7976931348623157e308,
                4294967295.5, 1e19};
  return v[k];
}
#define NFTOU 28

static uint64_t ftou_input(int w, int k) {
  if (k < NFTOU) {
    double x = ftou_edge(w, k);
    return w == 32 ? bitsf32((float)x) : bitsf64(x);
  }
  if (k < NFTOU + 2) { /* signalling NaNs */
    return w == 32 ? (k == NFTOU ? 0x7f800001u : 0xffa00000u)
                   : (k == NFTOU ? 0x7ff0000000000001ULL : 0xfff4000000000000ULL);
  }
  /* Random: a sign, an exponent around [2^-2, 2^66), random mantissa bits. */
  uint64_t r = next();
  if (w == 32) {
    uint32_t e = 125 + (uint32_t)(next() % 68);
    return (uint32_t)((r & 0x807fffffu) | (e << 23));
  }
  uint64_t e = 1021 + next() % 68;
  return (r & 0x800fffffffffffffULL) | (e << 52);
}

/* The value as a double (exact for float). */
static double ftou_val(int w, uint64_t b) { return w == 32 ? (double)f32of((uint32_t)b) : f64of(b); }

/* The documented 64-bit cvtts2si result: truncation, or 0x8000000000000000 for NaN and
   |x| >= 2^63. */
static uint64_t ref_cvtt64(double x) {
  if (x != x || x >= 9223372036854775808.0 || x < -9223372036854775808.0)
    return 0x8000000000000000ULL;
  return (uint64_t)(int64_t)x;
}
static uint64_t ref_ftou64(double x) {
  if (x != x) return 0x8000000000000000ULL;
  if (x >= 18446744073709551616.0) return 0;
  if (x >= 9223372036854775808.0) return (uint64_t)x;
  return ref_cvtt64(x);
}
static int ftou_defined(double x, int bits) {
  return x > -1.0 && x < (bits == 32 ? 4294967296.0 : 18446744073709551616.0);
}

static int ftou_in, ftou_out;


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
  if (c->kind == K_FMA && !(have_fma && bt_use_avx)) { /* VEX: needs OS-enabled AVX too */
    skipped_fma++;
    return;
  }
  int w = c->w;
  int isf = c->kind == K_FABS || c->kind == K_FNEG || c->kind == K_ZERO || c->kind == K_FMA;
  int n = (c->kind == K_SELGPR || c->kind == K_SELXMM ? 8 : isf ? NEDGES_F : nedges(w)) + iters;
  if (c->kind == K_FMIN || c->kind == K_FMAX) n = NMM * NMM + 4 * iters;
  if (c->kind == K_U32TOF || c->kind == K_U64TOF) n = NU64 + 4 * iters;
  if (c->kind == K_FTOU32 || c->kind == K_FTOU64) n = NFTOU + 2 + 4 * iters;
  for (int k = 0; k < n; k++) {
    for (int r = 0; r < 16; r++) bt_in_regs[r] = next();
    for (int r = 0; r < 32; r++) bt_in_xmm[r] = next();
    for (int r = 0; r < 32; r++) bt_in_ymmhi[r] = next();
    bt_in_flags = (next() & (F_STATUS | F_DF)) | 2;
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
    case K_FMIN:
    case K_FMAX: {
      int is_max = c->kind == K_FMAX;
      uint64_t a, b;
      if (k < NMM * NMM) {
        a = w == 32 ? mm_edges32[k / NMM] : mm_edges64[k / NMM];
        b = w == 32 ? mm_edges32[k % NMM] : mm_edges64[k % NMM];
      } else {
        a = mm_random(w);
        b = next() % 8 == 0 ? a ^ (1ULL << (w - 1)) : mm_random(w);
      }
      uint64_t lo = (bt_in_xmm[2 * c->dst] & ~mask(w)) | a, hi = bt_in_xmm[2 * c->dst + 1];
      bt_in_xmm[2 * c->dst] = lo;
      bt_in_xmm[2 * c->src] = (bt_in_xmm[2 * c->src] & ~mask(w)) | b;
      bt_call(c->fn);
      uint64_t want = ref_minmax(w, is_max, a, b);
      uint64_t got = bt_out_xmm[2 * c->dst];
      expect(i, c, is_max ? "fmax" : "fmin", got, (lo & ~mask(w)) | want);
      expect(i, c, "fmin/fmax high", bt_out_xmm[2 * c->dst + 1], hi);
      int na = nan_w(w, a), nb = nan_w(w, b);
      if (!snan_w(w, a) && !snan_w(w, b) && !(zero_w(w, a) && zero_w(w, b) && a != b)) {
        uint64_t lm = libm_minmax(w, is_max, a, b);
        if (na && nb) expect(i, c, "libm fmin/fmax NaN", nan_w(w, got & mask(w)), nan_w(w, lm));
        else expect(i, c, "libm fmin/fmax", got & mask(w), lm);
      }
      clob_x = c->dst;
      clob_x2 = c->tmp;
      clob_flags = 1;
      break;
    }
    case K_U32TOF:
    case K_U64TOF: {
      uint64_t v = k < NU64 ? u64_edges[k] : u64_random();
      if (c->kind == K_U32TOF && k >= NU64 && next() % 2) v = next(); /* garbage above 32 */
      bt_in_regs[c->src] = v;
      uint64_t lo = bt_in_xmm[2 * c->dst], hi = bt_in_xmm[2 * c->dst + 1];
      bt_call(c->fn);
      uint64_t want = c->kind == K_U32TOF ? gcc_u32tof(w, (uint32_t)v) : gcc_u64tof(w, v);
      expect(i, c, c->kind == K_U32TOF ? "u32tof" : "u64tof", bt_out_xmm[2 * c->dst],
             (lo & ~mask(w)) | want);
      expect(i, c, "u32tof/u64tof high", bt_out_xmm[2 * c->dst + 1], hi);
      clob_x = c->dst;
      clob[c->tmp] = 1;
      clob_flags = c->kind == K_U64TOF;
      break;
    }
    case K_FTOU32:
    case K_FTOU64: {
      uint64_t b = ftou_input(w, k);
      bt_in_xmm[2 * c->src] = (bt_in_xmm[2 * c->src] & ~mask(w)) | b;
      bt_call(c->fn);
      double x = ftou_val(w, b);
      int bits = c->kind == K_FTOU32 ? 32 : 64;
      uint64_t want = bits == 32 ? ref_cvtt64(x) : ref_ftou64(x);
      uint64_t got = bt_out_regs[c->dst];
      expect(i, c, bits == 32 ? "ftou32" : "ftou64", got, want);
      /* GCC's cast only where C defines it (no undefined behaviour in the oracle); outside,
         the documented bit-pattern rule above is the only reference. */
      if (ftou_defined(x, bits)) {
        uint64_t g = bits == 32 ? gcc_ftou32(w, b) : gcc_ftou64(w, b);
        expect(i, c, "ftou vs gcc", got, g);
        ftou_in++;
      } else
        ftou_out++;
      clob[c->dst] = 1;
      if (bits == 64) {
        clob[c->tmp] = 1;
        clob_x = c->a;
        clob_x2 = c->b;
        clob_flags = 1;
      }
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
    expect(i, c, "DF", bt_out_flags & F_DF, bt_in_flags & F_DF);
    if (bt_use_avx) /* legacy SSE keeps bits 255:128 of every register, clobbered or not; the
                       VEX fma clears them in its accumulator */
      for (int r = 0; r < 32; r++)
        expect(i, c, "ymm bits 255:128", bt_out_ymmhi[r],
               c->kind == K_FMA && r / 2 == c->dst ? 0 : bt_in_ymmhi[r]);
  }
}

int main(int argc, char **argv) {
  int iters = argc > 1 ? atoi(argv[1]) : 32;
  rng = BT_SEED * 2654435761ULL + 88172645463325252ULL;
  cpu_features();
  bt_use_avx = __builtin_cpu_supports("avx");
  for (int i = 0; i < BT_NCASES; i++) run_case(i, &bt_cases[i], iters);
  printf("%d cases, %d checks, %d failures", BT_NCASES, checks, failures);
  if (ftou_in + ftou_out)
    printf(" (float->unsigned: %d inputs in C's range checked against GCC's casts, %d outside "
           "it against the documented results only)",
           ftou_in, ftou_out);
  printf(bt_use_avx ? " (ymm bits 255:128 checked)" : " (no AVX: ymm bits 255:128 not checked)");
  if (skipped) printf(" (%d lzcnt/tzcnt cases skipped: CPU lacks LZCNT or BMI1)", skipped);
  if (skipped_fma) printf(" (%d fma cases skipped: CPU lacks FMA or OS-enabled AVX)", skipped_fma);
  printf("\n");
  return failures != 0;
}
