/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The x86-64 message-passing test (PLAN.md, Testing, Atomics): a flag published with release,
 * read with acquire, must see the data. It drives the functions atomics-gen wrote
 * (atomics_table.h), each a checked `Atomic` block or libatomic call, in pairs: a writer that
 * stores the data (relaxed) and publishes the flag, and a reader that reads the flag and then the
 * data.
 *
 * A litmus7-style harness: each round, NI instances (a data cell and a flag cell, each on its
 * own cache line, all zero) are visited by both threads in one random order, and the reader
 * records (flag, data) for each. The written values have every byte nonzero; a read that is
 * neither 0 nor the written value is torn. The forbidden outcome is the flag published and the
 * data 0. For each pair:
 *   1. its negative controls, the same functions in swapped program order (the flag published
 *      before the data store; the data read before the flag), must each show the forbidden
 *      outcome at least MP_WANT times, the rounds quadrupled up to MP_MAX until they do, or the
 *      pair is inconclusive (a failure);
 *   2. its checked run, with the controls' rounds, must never show it or a torn value, and must
 *      show the reader inside the publication window of at least MP_WANT instances (the
 *      outcome flag 0, data written: the flag read came before the flag store and the data read
 *      after the data store), the rounds quadrupled up to MP_MAX until it does, or the pair is
 *      inconclusive.
 * The classifier is first checked on directed torn and whole values. Needs two CPUs; with fewer
 * it fails. Under --mutate only the checked runs run, one round each, in the writer-swapped
 * order with a rendezvous between the flag store and the data store (the reader reads both
 * cells in between), so every instance shows the forbidden outcome and every pair must fail
 * with its diagnostic (tests/atomics/mp.sh checks this).
 *
 * Usage: mp_test ROUNDS [--mutate]   (ROUNDS at least MP_MIN)
 */
#define _GNU_SOURCE
#include <pthread.h>
#include <sched.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct lxa_fn {
  const char *name;
  int kind, size, ord, op, lib;
  void (*fn)(void);
};
#include "atomics_table.h"

enum { K_LOAD, K_STORE, K_XCHG, K_RMW, K_FETCH, K_CAS, K_FENCE };
enum { O_RELAXED, O_CONSUME, O_ACQUIRE, O_RELEASE, O_ACQ_REL, O_SEQ_CST };
enum { NI = 256, MP_WANT = 10, MAXN = 24 };
static const long MP_MIN = 1000, MP_MAX = 256000;

typedef unsigned __int128 u128;
static int failures;
#define FAIL(...) do { failures++; printf("FAIL: message passing " __VA_ARGS__); printf("\n"); } while (0)

static const struct lxa_fn *find_op(int kind, int size, int ord, int lib, int op) {
  for (int i = 0; i < LXA_NFNS; i++)
    if (lxa_fns[i].kind == kind && lxa_fns[i].size == size && lxa_fns[i].ord == ord &&
        lxa_fns[i].lib == lib && lxa_fns[i].op == op)
      return &lxa_fns[i];
  fprintf(stderr, "no function: kind %d size %d order %d lib %d op %d\n", kind, size, ord, lib, op);
  exit(2);
}
static const struct lxa_fn *find(int kind, int size, int ord, int lib) {
  return find_op(kind, size, ord, lib, 0);
}

/* The written values, at up to MAXN bytes: every byte nonzero, the flag's and data's distinct. */
static const uint8_t FV[MAXN] = {0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11, 0xF1, 0xEE, 0xDD, 0xCC,
                                 0xBB, 0xAA, 0x99, 0x8A, 0x13, 0x57, 0x9B, 0xDF, 0x24, 0x68, 0xAC, 0xE0};
static const uint8_t DV[MAXN] = {0xF1, 0xE1, 0xD2, 0xC3, 0xB4, 0xA5, 0x96, 0x87, 0x78, 0x69, 0x5A, 0x4B,
                                 0x3C, 0x2D, 0x1E, 0x0F, 0x31, 0x75, 0xB9, 0xFD, 0x42, 0x86, 0xCA, 0x0E};

/* Write the `f->size` bytes `v` to the cell `p` with `f`: a store, an exchange (its result not
   used), a read-modify-write (add, on a zero cell), or the generic libatomic store (by
   buffer). */
static void put(const struct lxa_fn *f, void *p, const uint8_t *v) {
  if (f->lib == 1) { ((void (*)(void *, const void *))f->fn)(p, v); return; }
  uint64_t x = 0;
  u128 y = 0;
  if (f->size <= 8) memcpy(&x, v, f->size); else memcpy(&y, v, 16);
  switch (f->size) {
  case 1: ((void (*)(void *, uint8_t))f->fn)(p, (uint8_t)x); break;
  case 2: ((void (*)(void *, uint16_t))f->fn)(p, (uint16_t)x); break;
  case 4: ((void (*)(void *, uint32_t))f->fn)(p, (uint32_t)x); break;
  case 8: ((void (*)(void *, uint64_t))f->fn)(p, x); break;
  default: ((void (*)(void *, u128))f->fn)(p, y); break;
  }
}

/* Read the cell `p` with `f` into the `f->size` bytes `out`: a load; fetch_add of 0, its
   result; compare-exchange of 0 with 0, 0 when it succeeds, else the expected slot (the value it
   saw); the generic libatomic load (by buffer). */
static void get(const struct lxa_fn *f, void *p, uint8_t *out) {
  uint64_t x = 0;
  u128 y = 0;
  if (f->lib == 1) { ((void (*)(void *, void *))f->fn)(p, out); return; }
  if (f->kind == K_CAS) {
    bool ok;
    switch (f->size) {
    case 1: ok = ((bool (*)(void *, void *, uint8_t))f->fn)(p, &x, 0); break;
    case 2: ok = ((bool (*)(void *, void *, uint16_t))f->fn)(p, &x, 0); break;
    case 4: ok = ((bool (*)(void *, void *, uint32_t))f->fn)(p, &x, 0); break;
    default: ok = ((bool (*)(void *, void *, uint64_t))f->fn)(p, &x, 0); break;
    }
    if (ok) x = 0;
  } else if (f->kind == K_FETCH) {
    switch (f->size) {
    case 1: x = ((uint8_t (*)(void *, uint8_t))f->fn)(p, 0); break;
    case 2: x = ((uint16_t (*)(void *, uint16_t))f->fn)(p, 0); break;
    case 4: x = ((uint32_t (*)(void *, uint32_t))f->fn)(p, 0); break;
    default: x = ((uint64_t (*)(void *, uint64_t))f->fn)(p, 0); break;
    }
  } else {
    switch (f->size) {
    case 1: x = ((uint8_t (*)(void *))f->fn)(p); break;
    case 2: x = ((uint16_t (*)(void *))f->fn)(p); break;
    case 4: x = ((uint32_t (*)(void *))f->fn)(p); break;
    case 8: x = ((uint64_t (*)(void *))f->fn)(p); break;
    default: y = ((u128 (*)(void *))f->fn)(p); break;
    }
  }
  if (f->size <= 8) memcpy(out, &x, f->size); else memcpy(out, &y, 16);
}

/* The classifier: a cell read is 0, the written value, or torn. */
enum { ZERO, WRITTEN, TORN };
static int cls(const uint8_t *got, const uint8_t *want, int n) {
  bool z = true;
  for (int k = 0; k < n; k++) z = z && got[k] == 0;
  return z ? ZERO : !memcmp(got, want, n) ? WRITTEN : TORN;
}
/* The outcomes of one instance: flag 0 (data 0 or written), flag and data written, forbidden
   (flag written, data 0), torn. */
enum { O_00, O_0D, O_FD, O_FORBIDDEN, O_TORN, NOUT };
static int outcome(const uint8_t *f, int n, const uint8_t *d, int dn) {
  int cf = cls(f, FV, n), cd = cls(d, DV, dn);
  if (cf == TORN || cd == TORN) return O_TORN;
  if (cf == WRITTEN) return cd == WRITTEN ? O_FD : O_FORBIDDEN;
  return cd == WRITTEN ? O_0D : O_00;
}

/* Directed values through the classifier: each must give its outcome. */
static int selftest(void) {
  static const int ns[] = {1, 2, 4, 8, 16, 24};
  uint8_t z[MAXN] = {0}, t[MAXN];
  int cases = 0;
#define EXPECT(f, n, d, dn, want, what)                                                     \
  do { cases++; if (outcome(f, n, d, dn) != (want)) FAIL("classifier self-test: %s (%d-byte flag)", what, n); } while (0)
  for (unsigned k = 0; k < sizeof ns / sizeof ns[0]; k++) {
    int n = ns[k], dn = n > 8 ? 8 : n;
    EXPECT(z, n, z, dn, O_00, "both 0");
    EXPECT(z, n, DV, dn, O_0D, "flag 0, data written");
    EXPECT(FV, n, DV, dn, O_FD, "both written");
    EXPECT(FV, n, z, dn, O_FORBIDDEN, "flag written, data 0");
    /* a byte of the flag or the data changed, or (when it is not the only one) cleared */
    memcpy(t, FV, n); t[n - 1] ^= 1; EXPECT(t, n, DV, dn, O_TORN, "flag's last byte changed");
    memcpy(t, DV, dn); t[0] ^= 1; EXPECT(z, n, t, dn, O_TORN, "data's first byte changed");
    if (n > 1) { memcpy(t, FV, n); t[0] = 0; EXPECT(t, n, z, dn, O_TORN, "flag's first byte 0"); }
    if (dn > 1) { memcpy(t, DV, dn); t[dn - 1] = 0; EXPECT(FV, n, t, dn, O_TORN, "data's last byte 0"); }
    if (n >= 16) {
      /* the low or high 8 bytes of a wide flag only */
      memset(t, 0, sizeof t); memcpy(t, FV, 8); EXPECT(t, n, DV, dn, O_TORN, "flag's low 8 bytes only");
      memcpy(t, FV, n); memset(t, 0, 8); EXPECT(t, n, DV, dn, O_TORN, "flag's high bytes only");
    }
  }
  return cases;
}

/* A pair: the writer is `dst; wfence; pub`, the reader `acq; rfence; dld` (fences optional). */
struct pair {
  const struct lxa_fn *dst, *wfence, *pub, *acq, *rfence, *dld;
  char name[256];
};
enum { CLEAN, WSWAP, RSWAP, WSWAP_SYNC };

struct inst {
  _Alignas(64) unsigned char data[64];
  _Alignas(64) unsigned char flag[64];
};
static struct inst ins[NI];
static int perm[NI];
static uint8_t rf[NI][MAXN], rd[NI][8];
static _Alignas(64) long start;
static _Alignas(64) long done[2][8];
static _Alignas(64) long sync_pub, sync_read; /* WSWAP_SYNC's rendezvous */
static const struct pair *cur;
static int mode;
static long rounds;

static uint64_t xs(uint64_t *s) { uint64_t r = *s; r ^= r << 13; r ^= r >> 7; r ^= r << 17; return *s = r; }
static void fence(const struct lxa_fn *f) { if (f) ((void (*)(void))f->fn)(); }

static void *thread_main(void *arg) {
  int t = (int)(long)arg;
  uint64_t rng = 0x9E3779B97F4A7C15ull * (uint64_t)(t + 7);
  for (long r = 1; r <= rounds; r++) {
    while (__atomic_load_n(&start, __ATOMIC_ACQUIRE) != r) ;
    for (int k = xs(&rng) % 16; k > 0; k--) __builtin_ia32_pause();
    for (long j = 0; j < NI; j++) {
      int i = perm[j];
      struct inst *x = &ins[i];
      if (t == 0) {
        switch (mode) {
        case CLEAN: case RSWAP:
          put(cur->dst, x->data, DV); fence(cur->wfence); put(cur->pub, x->flag, FV); break;
        case WSWAP:
          put(cur->pub, x->flag, FV); fence(cur->wfence); put(cur->dst, x->data, DV); break;
        default:
          put(cur->pub, x->flag, FV); fence(cur->wfence);
          __atomic_store_n(&sync_pub, j + 1, __ATOMIC_SEQ_CST);
          while (__atomic_load_n(&sync_read, __ATOMIC_SEQ_CST) != j + 1) ;
          put(cur->dst, x->data, DV);
        }
      } else {
        if (mode == WSWAP_SYNC) while (__atomic_load_n(&sync_pub, __ATOMIC_SEQ_CST) != j + 1) ;
        if (mode == RSWAP) { get(cur->dld, x->data, rd[i]); fence(cur->rfence); get(cur->acq, x->flag, rf[i]); }
        else { get(cur->acq, x->flag, rf[i]); fence(cur->rfence); get(cur->dld, x->data, rd[i]); }
        if (mode == WSWAP_SYNC) __atomic_store_n(&sync_read, j + 1, __ATOMIC_SEQ_CST);
      }
    }
    __atomic_store_n(&done[t][0], r, __ATOMIC_RELEASE);
  }
  return NULL;
}

struct result { long out[NOUT]; };

/* Run `p` in order `m` for `nr` rounds. The permutation generator is seeded per run, so every
   run of a pair has the same inputs (the schedule is not reproducible). */
static struct result run(const struct pair *p, int m, long nr) {
  struct result res = {{0}};
  pthread_t th[2];
  uint64_t g = 0xD1B54A32D192ED03ull;
  int n = p->pub->size, dn = p->dst->size;
  cur = p; mode = m; rounds = nr;
  start = done[0][0] = done[1][0] = sync_pub = sync_read = 0;
  for (int i = 0; i < NI; i++) perm[i] = i;
  for (long t = 0; t < 2; t++) pthread_create(&th[t], NULL, thread_main, (void *)t);
  for (long r = 1; r <= nr; r++) {
    memset(ins, 0, sizeof ins);
    sync_pub = sync_read = 0;
    for (int i = NI - 1; i > 0; i--) {
      int k = xs(&g) % (i + 1), s = perm[i];
      perm[i] = perm[k]; perm[k] = s;
    }
    __atomic_store_n(&start, r, __ATOMIC_RELEASE);
    while (__atomic_load_n(&done[0][0], __ATOMIC_ACQUIRE) != r ||
           __atomic_load_n(&done[1][0], __ATOMIC_ACQUIRE) != r) ;
    for (int i = 0; i < NI; i++) res.out[outcome(rf[i], n, rd[i], dn)]++;
  }
  for (int t = 0; t < 2; t++) pthread_join(th[t], NULL);
  return res;
}

static const char *mode_name(int m) { return m == WSWAP ? "writer-swapped" : "reader-swapped"; }

/* The negative control in order `m`: its rounds quadrupled from `r0` until it shows the forbidden
   outcome MP_WANT times (or MP_MAX); returns the rounds of its last run, its count in `*c`. */
static long control(const struct pair *p, int m, long r0, long *c) {
  long r = r0;
  for (;;) {
    *c = run(p, m, r).out[O_FORBIDDEN];
    if (*c >= MP_WANT || r >= MP_MAX) break;
    r = r > MP_MAX / 4 ? MP_MAX : r * 4;
  }
  if (*c < MP_WANT)
    FAIL("%s: inconclusive: the %s control showed the forbidden outcome only %ld times in %ld rounds",
         p->name, mode_name(m), *c, r);
  return r;
}

static const char *nm(const struct lxa_fn *f) { return f ? f->name : ""; }

static struct pair mk(const struct lxa_fn *dst, const struct lxa_fn *wfence, const struct lxa_fn *pub,
                      const struct lxa_fn *acq, const struct lxa_fn *rfence, const struct lxa_fn *dld) {
  struct pair p = {dst, wfence, pub, acq, rfence, dld, ""};
  snprintf(p.name, sizeof p.name, "%s+%s%s%s/%s%s%s+%s", nm(dst), nm(wfence), wfence ? "+" : "", nm(pub),
           nm(acq), rfence ? "+" : "", nm(rfence), nm(dld));
  return p;
}

int main(int argc, char **argv) {
  char *end;
  long r0 = argc >= 2 ? strtol(argv[1], &end, 10) : 0;
  if (argc < 2 || argc > 3 || *end || r0 < MP_MIN || r0 > MP_MAX ||
      (argc == 3 && strcmp(argv[2], "--mutate"))) {
    fprintf(stderr, "usage: mp_test ROUNDS [--mutate]   (%ld <= ROUNDS <= %ld)\n", MP_MIN, MP_MAX);
    return 2;
  }
  bool mutate = argc == 3;
  int cases = selftest();
  printf("mp: classifier self-test: %d cases\n", cases);
  cpu_set_t cpus;
  int ncpu = sched_getaffinity(0, sizeof cpus, &cpus) == 0 ? CPU_COUNT(&cpus) : 0;
  if (ncpu < 2) { FAIL("needs 2 CPUs, has %d", ncpu); return 1; }

  struct pair ps[32];
  int np = 0;
  const struct lxa_fn *frel = find(K_FENCE, 0, O_RELEASE, 0), *facq = find(K_FENCE, 0, O_ACQUIRE, 0),
                      *fsc = find(K_FENCE, 0, O_SEQ_CST, 0);
  for (int n = 1; n <= 8; n *= 2) {
    const struct lxa_fn *st = find(K_STORE, n, O_RELAXED, 0), *ld = find(K_LOAD, n, O_RELAXED, 0);
    ps[np++] = mk(st, NULL, find(K_STORE, n, O_RELEASE, 0), find(K_LOAD, n, O_ACQUIRE, 0), NULL, ld);
    ps[np++] = mk(st, NULL, find(K_STORE, n, O_SEQ_CST, 0), find(K_LOAD, n, O_SEQ_CST, 0), NULL, ld);
    ps[np++] = mk(st, NULL, find(K_XCHG, n, O_RELEASE, 0), find(K_FETCH, n, O_ACQUIRE, 0), NULL, ld);
    ps[np++] = mk(st, NULL, find(K_RMW, n, O_RELEASE, 0), find(K_CAS, n, O_ACQUIRE, 0), NULL, ld);
    ps[np++] = mk(st, frel, st, ld, facq, ld);
    ps[np++] = mk(st, fsc, st, ld, fsc, ld);
  }
  const struct lxa_fn *st8 = find(K_STORE, 8, O_RELAXED, 0), *ld8 = find(K_LOAD, 8, O_RELAXED, 0);
  /* 16 bytes: inline (cmpxchg16b) and libatomic's 16-byte entry points; 24: the generic ones. */
  ps[np++] = mk(st8, NULL, find(K_STORE, 16, O_RELEASE, 0), find(K_LOAD, 16, O_ACQUIRE, 0), NULL, ld8);
  ps[np++] = mk(st8, NULL, find(K_STORE, 16, O_RELEASE, 2), find(K_LOAD, 16, O_ACQUIRE, 2), NULL, ld8);
  ps[np++] = mk(st8, NULL, find(K_STORE, 24, O_RELEASE, 1), find(K_LOAD, 24, O_ACQUIRE, 1), NULL, ld8);

  for (int k = 0; k < np; k++) {
    const struct pair *p = &ps[k];
    if (mutate) {
      struct result res = run(p, WSWAP_SYNC, 1);
      if (res.out[O_FORBIDDEN])
        FAIL("%s: forbidden outcome (flag published, data 0) %ld times in 1 rounds x %d instances",
             p->name, res.out[O_FORBIDDEN], NI);
      continue;
    }
    long cw, cr, rw = control(p, WSWAP, r0, &cw), rr = control(p, RSWAP, r0, &cr);
    long r = rw > rr ? rw : rr, forbidden = 0, torn = 0;
    struct result res;
    for (;;) {
      res = run(p, CLEAN, r);
      forbidden += res.out[O_FORBIDDEN];
      torn += res.out[O_TORN];
      if (res.out[O_0D] >= MP_WANT || r >= MP_MAX) break;
      r = r > MP_MAX / 4 ? MP_MAX : r * 4;
    }
    if (forbidden)
      FAIL("%s: forbidden outcome (flag published, data 0) %ld times in %ld rounds x %d instances",
           p->name, forbidden, r, NI);
    if (torn) FAIL("%s: %ld torn values", p->name, torn);
    if (res.out[O_0D] < MP_WANT)
      FAIL("%s: inconclusive: the reader was inside the publication window (flag 0, data written) "
           "of only %ld instances in %ld rounds", p->name, res.out[O_0D], r);
    printf("mp %s: rounds=%ld forbidden=%ld torn=%ld 00=%ld 0d=%ld fd=%ld "
           "wswap=%ld wrounds=%ld rswap=%ld rrounds=%ld\n",
           p->name, r, res.out[O_FORBIDDEN], res.out[O_TORN], res.out[O_00], res.out[O_0D],
           res.out[O_FD], cw, rw, cr, rr);
  }
  if (failures) { printf("%d failures in %d pairs\n", failures, np); return 1; }
  printf("mp: ok: %d pairs, %d instances per round, at least %ld rounds per run\n", np, NI, r0);
  return 0;
}
