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
 * d8-d15 and the index in x0, and is checked against GCC's switch at the index the callee was
 * actually entered with (jh_entry, read back by the trampoline):
 *   [value]  x0 is not c_sw<k>(index);
 *   [reg]    a register of x1-x29 other than the switch's index and scratch registers changed;
 *   [nzcv]   NZCV is not the value entered with, for an unchecked dispatch (Jump.table keeps it;
 *            the checked one declares it);
 *   [sp]     sp moved;
 *   [x30]    x30 is not the call's return address;
 *   [simd]   d8-d15 (the callee-saved halves of v8-v15, entered with random values) changed.
 * A bounds-checked switch of n entries is called at every index in [0, n), at 18 fixed
 * indices out of range (n, n + 1, n + 2, 2n + 1, 2^31 - 1, 2^31, 2^32 - 1, 2^32,
 * 2^32 + n - 1, INT64_MAX, -1, -2, -n, -2^31, -2^32, -2^32 + n - 1, INT64_MIN and
 * INT64_MIN + n - 1) and at 16 random 64-bit values out of range (distinct, and none of the
 * fixed ones), entering with NZCV = the
 * call's number modulo 16; an unchecked one at every index in range with each of the 16 NZCV
 * values. Per switch it prints what the calls were entered with, from jh_entry, for
 * jump_check.py's `inputs` to check against the inventory:
 *
 *   inputs sw=K calls=C inrange=D pairs=P pairdup=Q nzcvin=0xM changed=0xR
 *   oob sw=K x=X1,X2,...
 *   fails sw=K class=CLASS x=X1,X2,...      (for each class that failed)
 *   done sw K calls=C checks=X failed=F
 *
 * D: the distinct indices in range; P and Q: the calls in range with an (index, NZCV) pair not
 * seen before in the switch, and with one seen before; M: the NZCV values entered with; R: the
 * registers of x0-x29 whose value changed in some call; the oob line: every index out of range,
 * in call order; a fails line: the index of every failing check of the class, in call order.
 * The first failure of each class is also printed (FAIL ...). The last line is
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
extern uint64_t jh_in[42], jh_out[42], jh_entry[2];
void jh_call(long (*fn)(long));

static uint64_t rs;
static uint64_t rnd(void) {
  rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17;
  return rs;
}

enum { C_VALUE, C_REG, C_NZCV, C_SP, C_X30, C_SIMD, NCLASS };
static const char *const cname[NCLASS] = {"value", "reg", "nzcv", "sp", "x30", "simd"};

/* A growing list of 64-bit values. */
struct vec { uint64_t *v; size_t n, cap; };
static void push(struct vec *a, uint64_t x) {
  if (a->n == a->cap) {
    a->cap = a->cap ? 2 * a->cap : 64;
    a->v = realloc(a->v, a->cap * sizeof *a->v);
    if (!a->v) { printf("jump: out of memory\n"); exit(2); }
  }
  a->v[a->n++] = x;
}
static void print_vec(const char *pre, const struct vec *a) {
  fputs(pre, stdout);
  for (size_t i = 0; i < a->n; i++) printf(i ? ",0x%" PRIx64 : "0x%" PRIx64, a->v[i]);
  putchar('\n');
}

struct st { long calls, checks, failed, pairs, pairdup; unsigned nzcvin; uint32_t changed;
  uint16_t *seen;      /* per index in range: the NZCV values it was entered with */
  struct vec oob;      /* the indices out of range, in call order */
  struct vec fails[NCLASS]; };

static void fail(struct st *s, int k, long call, uint64_t x, int cls, const char *msg) {
  s->failed++;
  if (!s->fails[cls].n) printf("FAIL sw %d call %ld x=%#" PRIx64 " [%s] %s\n", k, call, x, cname[cls], msg);
  push(&s->fails[cls], x);
}

static void one(const struct jh_sw *w, const struct jh_fn *f, struct st *s, long x, unsigned nzcv) {
  char msg[160];
  long call = s->calls++;
  jh_in[0] = (uint64_t)x;
  for (int r = 1; r < 30; r++) jh_in[r] = rnd();
  jh_in[30] = (uint64_t)nzcv << 28;
  for (int r = 34; r < 42; r++) jh_in[r] = rnd();
  jh_entry[0] = jh_entry[1] = ~0ull;
  jh_call(f->lx);
  /* Everything below is of the index and flags the callee was entered with. */
  uint64_t ix = jh_entry[0];
  unsigned fl = (unsigned)(jh_entry[1] >> 28) & 15;
  long want = f->c((long)ix);
  s->nzcvin |= 1u << fl;
  if ((int64_t)ix >= 0 && (int64_t)ix < w->n) {
    if (s->seen[ix] >> fl & 1) s->pairdup++; else s->pairs++;
    s->seen[ix] |= (uint16_t)(1u << fl);
  } else push(&s->oob, ix);
  if (jh_out[0] != ix) s->changed |= 1u;
  for (int r = 1; r < 30; r++) if (jh_out[r] != jh_in[r]) s->changed |= 1u << r;
  s->checks++;
  if ((long)jh_out[0] != want) {
    snprintf(msg, sizeof msg, "x0 = %#" PRIx64 ", GCC's switch gives %#lx", jh_out[0], (unsigned long)want);
    fail(s, w->k, call, ix, C_VALUE, msg);
  }
  for (int r = 1; r < 30; r++) {
    if (r == w->idx || r == w->tmp) continue;
    s->checks++;
    if (jh_out[r] != jh_in[r]) {
      snprintf(msg, sizeof msg, "x%d changed from %#" PRIx64 " to %#" PRIx64, r, jh_in[r], jh_out[r]);
      fail(s, w->k, call, ix, C_REG, msg);
    }
  }
  if (!w->checked) {
    s->checks++;
    if ((jh_out[30] >> 28) != fl) {
      snprintf(msg, sizeof msg, "NZCV changed from %#x to %#" PRIx64, fl, jh_out[30] >> 28);
      fail(s, w->k, call, ix, C_NZCV, msg);
    }
  }
  s->checks++;
  if (jh_out[31] != 0) {
    snprintf(msg, sizeof msg, "sp moved by %" PRId64, (int64_t)jh_out[31]);
    fail(s, w->k, call, ix, C_SP, msg);
  }
  s->checks++;
  if (jh_out[32] != jh_out[33]) {
    snprintf(msg, sizeof msg, "x30 = %#" PRIx64 ", not the return address %#" PRIx64, jh_out[32], jh_out[33]);
    fail(s, w->k, call, ix, C_X30, msg);
  }
  for (int r = 34; r < 42; r++) {
    s->checks++;
    if (jh_out[r] != jh_in[r]) {
      snprintf(msg, sizeof msg, "d%d changed from %#" PRIx64 " to %#" PRIx64, r - 26, jh_in[r], jh_out[r]);
      fail(s, w->k, call, ix, C_SIMD, msg);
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
  uint64_t seed = strtoull(argv[1], NULL, 10);
  int nsw = argc == 3 ? atoi(argv[2]) : JH_NSW;
  if (nsw < 0 || nsw > JH_NSW) { printf("jump: N = %d, not in [0, %d]\n", nsw, JH_NSW); return 2; }
  long calls = 0, checks = 0, failed = 0;
  for (int k = 0; k < nsw; k++) {
    const struct jh_sw *w = &jh_sws[k];
    const struct jh_fn *f = &jh_fns[k];
    struct st s;
    memset(&s, 0, sizeof s);
    long n = w->n;
    s.seen = calloc((size_t)n, sizeof *s.seen);
    if (!s.seen) { printf("jump: out of memory\n"); return 2; }
    rs = 0x9e3779b97f4a7c15ull ^ (seed * 1000003u + (uint64_t)k);
    if (!rs) rs = 0x9e3779b97f4a7c15ull;  /* xorshift's one fixed point */
    if (w->checked) {
      for (long i = 0; i < n; i++) one(w, f, &s, i, (unsigned)(s.calls % 16));
      const int64_t fixed[18] = {n, n + 1, n + 2, 2 * n + 1, 0x7fffffffL, 0x80000000L,
        0xffffffffL, 1L << 32, (1L << 32) + n - 1, INT64_MAX, -1, -2, -n, -0x80000000L,
        -(1L << 32), -(1L << 32) + n - 1, INT64_MIN, INT64_MIN + n - 1};
      for (int i = 0; i < 18; i++) one(w, f, &s, fixed[i], (unsigned)(s.calls % 16));
      /* Each random index out of range, and neither a fixed one nor an earlier draw. */
      int64_t drawn[16];
      for (int i = 0; i < 16; i++) {
        int64_t x;
        int again;
        do {
          x = (int64_t)rnd();
          again = x >= 0 && x < n;
          for (int j = 0; j < 18 && !again; j++) again = x == fixed[j];
          for (int j = 0; j < i && !again; j++) again = x == drawn[j];
        } while (again);
        drawn[i] = x;
        one(w, f, &s, x, (unsigned)(s.calls % 16));
      }
    } else {
      for (long i = 0; i < n; i++)
        for (unsigned v = 0; v < 16; v++) one(w, f, &s, i, v);
    }
    long inrange = 0;
    for (long i = 0; i < n; i++) inrange += s.seen[i] != 0;
    printf("inputs sw=%d calls=%ld inrange=%ld pairs=%ld pairdup=%ld nzcvin=0x%x changed=0x%x\n",
           k, s.calls, inrange, s.pairs, s.pairdup, s.nzcvin, (unsigned)s.changed);
    char pre[64];
    snprintf(pre, sizeof pre, "oob sw=%d x=", k);
    print_vec(pre, &s.oob);
    for (int c = 0; c < NCLASS; c++)
      if (s.fails[c].n) {
        snprintf(pre, sizeof pre, "fails sw=%d class=%s x=", k, cname[c]);
        print_vec(pre, &s.fails[c]);
      }
    printf("done sw %d calls=%ld checks=%ld failed=%ld\n", k, s.calls, s.checks, s.failed);
    calls += s.calls; checks += s.checks; failed += s.failed;
    free(s.seen); free(s.oob.v);
    for (int c = 0; c < NCLASS; c++) free(s.fails[c].v);
  }
  printf("jump: %d switches, %ld calls, %ld checks, %ld failures\n", nsw, calls, checks, failed);
  return failed != 0;
}
