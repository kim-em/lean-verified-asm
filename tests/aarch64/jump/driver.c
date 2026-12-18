/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The jump-table harness's driver (tests/aarch64/jump-harness.sh). jump_cases.h (from
 * a64-jump-harness) gives each switch's kind, length and registers; fns.c (written by the
 * script from the number of switches alone) pairs each generated lx_sw<k> with GCC's c_sw<k>
 * (ref.c, the same switch as a C switch statement).
 *
 *   driver SEED [N]   run the first N switches (all by default)
 *   driver --table    print the table, one line per switch, in the inventory's format
 *
 * Every call goes through jh_call (trampoline.S) with fresh random values in x1-x29 and
 * d8-d15 and the index in x0, and is checked against GCC's switch:
 *   [value]  x0 is not c_sw<k>(index);
 *   [reg]    a register of x1-x29 other than the switch's index and scratch registers changed;
 *   [nzcv]   NZCV changed, for an unchecked dispatch (Jump.table keeps it; the checked one
 *            declares it);
 *   [sp]     sp moved;
 *   [x30]    x30 is not the call's return address;
 *   [simd]   d8-d15 (the callee-saved halves of v8-v15, entered with random values) changed.
 * A bounds-checked switch of n entries is called at every index in [0, n), at 18 fixed
 * indices out of range (n, n + 1, n + 2, 2n + 1, 2^31 - 1, 2^31, 2^32 - 1, 2^32,
 * 2^32 + n - 1, INT64_MAX, -1, -2, -n, -2^31, -2^32, -2^32 + n - 1, INT64_MIN and
 * INT64_MIN + n - 1) and at 16 random 64-bit values out of range, entering with NZCV = the
 * call's number modulo 16; an unchecked one at every index in range with each of the 16 NZCV
 * values. Per switch it prints
 *
 *   tally sw=K inrange=A oob=B neg=C alias32=D atn=E nzcvin=0xM changed=0xR
 *   done sw K calls=C checks=X failed=F
 *
 * counted from the calls actually made: indices in range, out of range, negative, out of range
 * with their low 32 bits in range (those a 32-bit bounds check would let through), equal to n,
 * the NZCV values entered with, and the registers of x0-x29 whose value changed in some call.
 * At most one failure of each class is printed per switch. The last line is
 *   jump: S switches, C calls, X checks, F failures
 * and the exit status is 0 exactly when F is 0 (2 for a bad table).
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct jh_sw { int k, checked; long n; int idx, tmp; };
#include "jump_cases.h"

struct jh_fn { long (*lx)(long); long (*c)(long); };
extern const struct jh_fn jh_fns[];
extern const int jh_nfns;
extern uint64_t jh_in[42], jh_out[42];
void jh_call(long (*fn)(long));

static uint64_t rs;
static uint64_t rnd(void) {
  rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17;
  return rs;
}

enum { C_VALUE, C_REG, C_NZCV, C_SP, C_X30, C_SIMD, NCLASS };
static const char *const cname[NCLASS] = {"value", "reg", "nzcv", "sp", "x30", "simd"};

struct st { long calls, checks, failed, inrange, oob, neg, alias32, atn; unsigned nzcvin;
  uint32_t changed; int seen[NCLASS]; };

static void fail(struct st *s, int k, long call, long x, int cls, const char *msg) {
  s->failed++;
  if (!s->seen[cls]++) printf("FAIL sw %d call %ld x=%#lx [%s] %s\n", k, call, (unsigned long)x, cname[cls], msg);
}

static void one(const struct jh_sw *w, const struct jh_fn *f, struct st *s, long x, unsigned nzcv) {
  char msg[160];
  long call = s->calls++;
  long want = f->c(x);
  jh_in[0] = (uint64_t)x;
  for (int r = 1; r < 30; r++) jh_in[r] = rnd();
  jh_in[30] = (uint64_t)nzcv << 28;
  for (int r = 34; r < 42; r++) jh_in[r] = rnd();
  jh_call(f->lx);
  s->nzcvin |= 1u << nzcv;
  if (x >= 0 && x < w->n) s->inrange++;
  else {
    s->oob++;
    if (x < 0) s->neg++;
    if (((uint64_t)x & 0xffffffffu) < (uint64_t)w->n) s->alias32++;
    if (x == w->n) s->atn++;
  }
  for (int r = 0; r < 30; r++) if (jh_out[r] != jh_in[r]) s->changed |= 1u << r;
  s->checks++;
  if ((long)jh_out[0] != want) {
    snprintf(msg, sizeof msg, "x0 = %#" PRIx64 ", GCC's switch gives %#lx", jh_out[0], (unsigned long)want);
    fail(s, w->k, call, x, C_VALUE, msg);
  }
  for (int r = 1; r < 30; r++) {
    if (r == w->idx || r == w->tmp) continue;
    s->checks++;
    if (jh_out[r] != jh_in[r]) {
      snprintf(msg, sizeof msg, "x%d changed from %#" PRIx64 " to %#" PRIx64, r, jh_in[r], jh_out[r]);
      fail(s, w->k, call, x, C_REG, msg);
    }
  }
  if (!w->checked) {
    s->checks++;
    if ((jh_out[30] >> 28) != nzcv) {
      snprintf(msg, sizeof msg, "NZCV changed from %#x to %#" PRIx64, nzcv, jh_out[30] >> 28);
      fail(s, w->k, call, x, C_NZCV, msg);
    }
  }
  s->checks++;
  if (jh_out[31] != 0) {
    snprintf(msg, sizeof msg, "sp moved by %" PRId64, (int64_t)jh_out[31]);
    fail(s, w->k, call, x, C_SP, msg);
  }
  s->checks++;
  if (jh_out[32] != jh_out[33]) {
    snprintf(msg, sizeof msg, "x30 = %#" PRIx64 ", not the return address %#" PRIx64, jh_out[32], jh_out[33]);
    fail(s, w->k, call, x, C_X30, msg);
  }
  for (int r = 34; r < 42; r++) {
    s->checks++;
    if (jh_out[r] != jh_in[r]) {
      snprintf(msg, sizeof msg, "d%d changed from %#" PRIx64 " to %#" PRIx64, r - 26, jh_in[r], jh_out[r]);
      fail(s, w->k, call, x, C_SIMD, msg);
    }
  }
}

int main(int argc, char **argv) {
  /* The table: one row per switch, in order, and fns.c's pairs for exactly those rows, all
     distinct. */
  int bad = jh_nfns != JH_NSW;
  for (int k = 0; k < JH_NSW && !bad; k++) {
    if (jh_sws[k].k != k || !jh_fns[k].lx || !jh_fns[k].c) bad = 1;
    for (int j = 0; j < k; j++)
      if (jh_fns[j].lx == jh_fns[k].lx || jh_fns[j].c == jh_fns[k].c) bad = 1;
  }
  if (bad || jh_fns[JH_NSW].lx || jh_fns[JH_NSW].c) {
    printf("jump: a bad table (%d rows, %d function pairs)\n", JH_NSW, jh_nfns);
    return 2;
  }
  if (argc == 2 && !strcmp(argv[1], "--table")) {
    for (int k = 0; k < JH_NSW; k++)
      printf("sw=%d kind=%s n=%ld idx=%d tmp=%d\n", k, jh_sws[k].checked ? "checked" : "plain",
             jh_sws[k].n, jh_sws[k].idx, jh_sws[k].tmp);
    return 0;
  }
  if (argc < 2 || argc > 3) { printf("usage: driver SEED [N] | driver --table\n"); return 2; }
  long seed = atol(argv[1]);
  int nsw = argc == 3 ? atoi(argv[2]) : JH_NSW;
  if (nsw < 0 || nsw > JH_NSW) { printf("jump: N = %d, not in [0, %d]\n", nsw, JH_NSW); return 2; }
  long calls = 0, checks = 0, failed = 0;
  for (int k = 0; k < nsw; k++) {
    const struct jh_sw *w = &jh_sws[k];
    const struct jh_fn *f = &jh_fns[k];
    struct st s;
    memset(&s, 0, sizeof s);
    rs = 0x9e3779b97f4a7c15ull ^ ((uint64_t)seed * 1000003u + (uint64_t)k);
    long n = w->n;
    if (w->checked) {
      for (long i = 0; i < n; i++) one(w, f, &s, i, (unsigned)(s.calls % 16));
      const int64_t fixed[18] = {n, n + 1, n + 2, 2 * n + 1, 0x7fffffffL, 0x80000000L,
        0xffffffffL, 1L << 32, (1L << 32) + n - 1, INT64_MAX, -1, -2, -n, -0x80000000L,
        -(1L << 32), -(1L << 32) + n - 1, INT64_MIN, INT64_MIN + n - 1};
      for (int i = 0; i < 18; i++) one(w, f, &s, fixed[i], (unsigned)(s.calls % 16));
      for (int i = 0; i < 16; i++) {
        long x;
        do x = (long)rnd(); while (x >= 0 && x < n);
        one(w, f, &s, x, (unsigned)(s.calls % 16));
      }
    } else {
      for (long i = 0; i < n; i++)
        for (unsigned v = 0; v < 16; v++) one(w, f, &s, i, v);
    }
    printf("tally sw=%d inrange=%ld oob=%ld neg=%ld alias32=%ld atn=%ld nzcvin=0x%x changed=0x%x\n",
           k, s.inrange, s.oob, s.neg, s.alias32, s.atn, s.nzcvin, (unsigned)s.changed);
    printf("done sw %d calls=%ld checks=%ld failed=%ld\n", k, s.calls, s.checks, s.failed);
    calls += s.calls; checks += s.checks; failed += s.failed;
  }
  printf("jump: %d switches, %ld calls, %ld checks, %ld failures\n", nsw, calls, checks, failed);
  return failed != 0;
}
