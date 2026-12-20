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
 *      pair is inconclusive (a failure); a torn value in any attempt fails it;
 *   2. its checked run, with the controls' rounds, must never show it or a torn value, and must
 *      show, in at least MP_WANT instances each, the reader inside the publication window (the
 *      outcome flag 0, data written: the flag read came before the flag store and the data read
 *      after the data store) and the flag published (flag and data written), the rounds
 *      quadrupled up to MP_MAX until it does, or the pair is inconclusive.
 * The checked run's counts accumulate over its attempts, and the controls' torn values over
 * theirs. The classifier is first checked on directed torn and whole values. Needs two CPUs;
 * with fewer it fails; a worker thread that cannot start ends it (exit 2).
 * The verdict path's own negative controls (tests/atomics/mp.sh runs each):
 *   --mutate: no timing-sensitive step (no controls, no coverage quotas, no retry): per pair,
 *     ROUNDS rounds whose first instance is in the writer-swapped order with a rendezvous
 *     between the flag store and the data store (the reader reads both cells in between),
 *     through the shared verdict and report (`mode=mutate`): the rendezvous instance forbidden
 *     in every round and no other instance ever, so every pair must fail with its diagnostic;
 *   --inject-retry (the first pair only; no controls, no quotas): a forbidden outcome injected
 *     into the first of exactly two attempts of the clean run's own checked loop (`checked`),
 *     through the shared verdict (`mode=retry`, with each attempt's forbidden and torn counts):
 *     the run must fail with exactly that one;
 *   --inject-torn (the first pair only; no quotas): one flag read (in round 2) and one data read
 *     (in round 3) skipped by the reader, each buffer left as the round's poisoning made it, in
 *     the first of exactly two attempts of the control's accumulation, in the clean order
 *     (`mode=torn`, with each attempt's instances and forbidden and torn counts): it must fail with exactly
 *     those two torn values, and no forbidden outcome in either attempt;
 *   --fail-worker-start (the first pair only): the second worker thread's creation fails (the
 *     first worker already started): the driver must exit 2 at once with its diagnostic.
 * The coordinator sleeps (futex) while the workers run a round, and poisons the read buffers
 * before each round.
 *
 * Usage: mp_test ROUNDS [--mutate | --inject-retry | --inject-torn | --fail-worker-start]
 *   (MP_MIN <= ROUNDS <= MP_MAX)
 */
#define _GNU_SOURCE
#include <errno.h>
#include <linux/futex.h>
#include <pthread.h>
#include <sched.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <unistd.h>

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

/* The read buffers before each round: a byte the written values do not contain, so a read
   that writes nothing (or only part of its buffer) is torn. */
enum { POISON = 0x5C }; /* in neither FV nor DV (checked by the self-test) */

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
  /* The poison byte is in no written value, so a buffer with any byte left poisoned is torn. */
  cases++;
  for (int k = 0; k < MAXN; k++)
    if (FV[k] == POISON || DV[k] == POISON)
      FAIL("classifier self-test: the poison byte 0x%02x is byte %d of a written value", POISON, k);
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
    /* a read that wrote nothing: the poisoned buffer (its byte in no written value, below) */
    memset(t, POISON, sizeof t); EXPECT(t, n, DV, dn, O_TORN, "flag unwritten (poisoned)");
    memset(t, POISON, sizeof t); EXPECT(z, n, t, dn, O_TORN, "data unwritten (poisoned)");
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
enum { CLEAN, WSWAP, RSWAP };
/* Injections into the recorded results of a run's first round (the verdict path's own negative
   controls): none, one forbidden outcome, one torn flag. */
enum { INJ_NONE, INJ_FORBIDDEN, INJ_TORN };

struct inst {
  _Alignas(64) unsigned char data[64];
  _Alignas(64) unsigned char flag[64];
};
static struct inst ins[NI];
static int perm[NI];
static uint8_t rf[NI][MAXN], rd[NI][8];
static _Alignas(64) long start;
static _Alignas(64) int fin; /* workers finished with the round; the coordinator sleeps on it */
static _Alignas(64) long sync_pub, sync_read; /* the mutant's rendezvous, per round */
static const struct pair *cur;
static int mode;
static bool mut_sync;
static long rounds;
/* --inject-torn: in these rounds the reader skips its last flag read, and its last data read. */
static long skip_round, skip_dround;
static bool fail_second; /* --fail-worker-start: the second worker's creation fails */

static uint64_t xs(uint64_t *s) { uint64_t r = *s; r ^= r << 13; r ^= r >> 7; r ^= r << 17; return *s = r; }
static void fence(const struct lxa_fn *f) { if (f) ((void (*)(void))f->fn)(); }

/* The threads: 0 the writer, 1 the reader. Under `mut_sync` (--mutate), the first instance of
   every round is the writer-swapped order with a rendezvous after the flag store: the reader
   reads both cells, then the writer stores the data, so that instance is forbidden every round. */
static void *thread_main(void *arg) {
  int t = (int)(long)arg;
  uint64_t rng = 0x9E3779B97F4A7C15ull * (uint64_t)(t + 7);
  for (long r = 1; r <= rounds; r++) {
    while (__atomic_load_n(&start, __ATOMIC_ACQUIRE) != r) __builtin_ia32_pause();
    for (int k = xs(&rng) % 16; k > 0; k--) __builtin_ia32_pause();
    for (long j = 0; j < NI; j++) {
      int i = perm[j];
      struct inst *x = &ins[i];
      bool sync = mut_sync && j == 0;
      if (t == 0) {
        if (sync) {
          put(cur->pub, x->flag, FV); fence(cur->wfence);
          __atomic_store_n(&sync_pub, r, __ATOMIC_SEQ_CST);
          while (__atomic_load_n(&sync_read, __ATOMIC_SEQ_CST) != r) ;
          put(cur->dst, x->data, DV);
        } else if (mode == WSWAP) {
          put(cur->pub, x->flag, FV); fence(cur->wfence); put(cur->dst, x->data, DV);
        } else {
          put(cur->dst, x->data, DV); fence(cur->wfence); put(cur->pub, x->flag, FV);
        }
      } else {
        if (sync) while (__atomic_load_n(&sync_pub, __ATOMIC_SEQ_CST) != r) ;
        /* A skipped read leaves its buffer as the round began. */
        bool skip = r == skip_round && j == NI - 1, dskip = r == skip_dround && j == NI - 1;
        if (mode == RSWAP) {
          if (!dskip) get(cur->dld, x->data, rd[i]);
          fence(cur->rfence);
          if (!skip) get(cur->acq, x->flag, rf[i]);
        } else {
          if (!skip) get(cur->acq, x->flag, rf[i]);
          fence(cur->rfence);
          if (!dskip) get(cur->dld, x->data, rd[i]);
        }
        if (sync) __atomic_store_n(&sync_read, r, __ATOMIC_SEQ_CST);
      }
    }
    if (__atomic_add_fetch(&fin, 1, __ATOMIC_ACQ_REL) == 2)
      syscall(SYS_futex, &fin, FUTEX_WAKE_PRIVATE, 1, NULL, NULL, 0);
  }
  return NULL;
}

/* The outcomes; `sync` and `syncf`: rounds in which the mutant's rendezvous instance (the first
   in the round's order) was forbidden, and forbidden outcomes at the other instances. */
struct result { long out[NOUT], sync, syncf; };


/* Run `p` in order `m` for `nr` rounds, with injection `inj`: INJ_FORBIDDEN into the first
   round's results; INJ_TORN by the reader skipping its last flag read in round 2 and its last
   data read in round 3, so only the per-round poisoning of `rf` and `rd` makes those reads torn
   (not the previous round's values).
   The permutation generator is seeded per run, so every run of a pair has the same inputs (the
   schedule is not reproducible). A worker that cannot start ends the program (exit 2). */
static struct result run(const struct pair *p, int m, long nr, int inj) {
  struct result res = {{0}, 0, 0};
  pthread_t th[2];
  uint64_t g = 0xD1B54A32D192ED03ull;
  int n = p->pub->size, dn = p->dst->size;
  cur = p; mode = m; rounds = nr;
  skip_round = inj == INJ_TORN ? 2 : 0;
  skip_dround = inj == INJ_TORN ? 3 : 0;
  start = sync_pub = sync_read = 0;
  fin = 0;
  for (int i = 0; i < NI; i++) perm[i] = i;
  for (long t = 0; t < 2; t++) {
    int e = fail_second && t == 1 ? EAGAIN : pthread_create(&th[t], NULL, thread_main, (void *)t);
    if (e) {
      printf("mp: cannot start worker thread %ld: %s\n", t, strerror(e));
      fflush(stdout);
      _exit(2);
    }
  }
  for (long r = 1; r <= nr; r++) {
    memset(ins, 0, sizeof ins);
    memset(rf, POISON, sizeof rf);
    memset(rd, POISON, sizeof rd);
    fin = 0;
    for (int i = NI - 1; i > 0; i--) {
      int k = xs(&g) % (i + 1), s = perm[i];
      perm[i] = perm[k]; perm[k] = s;
    }
    __atomic_store_n(&start, r, __ATOMIC_RELEASE);
    /* Sleep (not spin) while the workers run the round, so as not to take a CPU from them. */
    for (int v; (v = __atomic_load_n(&fin, __ATOMIC_ACQUIRE)) != 2;)
      syscall(SYS_futex, &fin, FUTEX_WAIT_PRIVATE, v, NULL, NULL, 0);
    if (r == 1 && inj == INJ_FORBIDDEN) {
      int i = perm[NI - 1];
      memcpy(rf[i], FV, n); memset(rd[i], 0, dn);
    }
    for (int i = 0; i < NI; i++) {
      int o = outcome(rf[i], n, rd[i], dn);
      res.out[o]++;
      if (o == O_FORBIDDEN && mut_sync) { if (i == perm[0]) res.sync++; else res.syncf++; }
    }
  }
  for (int t = 0; t < 2; t++) pthread_join(th[t], NULL);
  return res;
}

static const char *mode_name(int m) { return m == WSWAP ? "writer-swapped" : m == RSWAP ? "reader-swapped" : "clean-order"; }

static long next_rounds(long r) { return r > MP_MAX / 4 ? MP_MAX : r * 4; }

/* A negative control in order `m`: its rounds quadrupled from `r0` until it shows the forbidden
   outcome MP_WANT times (or MP_MAX). Every attempt's torn values count. An injection goes into the
   first attempt, which then always retries (so the count must survive the retry); without
   `quota` (--inject-torn, in the clean order) that retry is the last attempt and the forbidden
   count is not judged. Returns the rounds of its last attempt; its forbidden count there in
   `*c` (the quota's) and over all attempts in `*ctotal`, its torn values over all attempts in
   `*torn`, its attempts in `*tries`; attempt a's outcomes in `att[a]` (the first MAXTRIES
   attempts), if `att` is not NULL. */
enum { MAXTRIES = 8 };
static long control(const struct pair *p, int m, long r0, int inj, bool quota, long *c, long *ctotal,
                    long *torn, long *tries, struct result *att) {
  long r = r0;
  *torn = *ctotal = 0;
  for (int a = 0;; a++) {
    struct result res = run(p, m, r, a == 0 ? inj : INJ_NONE);
    *c = res.out[O_FORBIDDEN];
    *ctotal += res.out[O_FORBIDDEN];
    *torn += res.out[O_TORN];
    *tries = a + 1;
    if (att && a < MAXTRIES) att[a] = res;
    /* An injection forces only the decision to retry; every retry advances the same way. */
    bool forced = a == 0 && inj != INJ_NONE;
    if (!forced && (!quota || *c >= MP_WANT || r >= MP_MAX)) break;
    r = next_rounds(r);
  }
  if (*torn) FAIL("%s: %ld torn values in the %s attempts", p->name, *torn, mode_name(m));
  if (quota && *c < MP_WANT)
    FAIL("%s: inconclusive: the %s control showed the forbidden outcome only %ld times in %ld rounds",
         p->name, mode_name(m), *c, r);
  return r;
}

/* The checked run of `p` from `r` rounds: its counts accumulate in `*acc` over its attempts,
   which are quadrupled until the reader was inside the publication window (flag 0, data written)
   and saw the flag published (flag and data written) MP_WANT times each, stopping at MP_MAX. An
   injection goes into the first attempt, which then always retries; without `quota`
   (--inject-retry) that retry is the last attempt. Returns the rounds of its last attempt; all
   its rounds in `*total`, its attempts in `*tries`; attempt a's outcomes in `att[a]` (the first
   MAXTRIES attempts), if `att` is not NULL. */
static long checked(const struct pair *p, long r, int inj, bool quota, struct result *acc, long *total,
                    long *tries, struct result *att) {
  *total = 0;
  for (int a = 0;; a++) {
    struct result res = run(p, CLEAN, r, a == 0 ? inj : INJ_NONE);
    for (int o = 0; o < NOUT; o++) acc->out[o] += res.out[o];
    *total += r;
    *tries = a + 1;
    if (att && a < MAXTRIES) att[a] = res;
    /* An injection forces only the decision to retry; every retry advances the same way. */
    bool forced = a == 0 && inj != INJ_NONE;
    if (!forced && (!quota || r >= MP_MAX || (acc->out[O_0D] >= MP_WANT && acc->out[O_FD] >= MP_WANT))) break;
    r = next_rounds(r);
  }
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

/* The verdict on a checked run's counts `acc` over `total` rounds: no forbidden outcome, no torn
   value, and, with `quotas`, the reader inside the publication window and seeing the flag
   published MP_WANT times each. */
static void verdict(const struct pair *p, const struct result *acc, long total, bool quotas) {
  if (acc->out[O_FORBIDDEN])
    FAIL("%s: forbidden outcome (flag published, data 0) %ld times in %ld rounds x %d instances",
         p->name, acc->out[O_FORBIDDEN], total, NI);
  if (acc->out[O_TORN]) FAIL("%s: %ld torn values", p->name, acc->out[O_TORN]);
  if (quotas && acc->out[O_0D] < MP_WANT)
    FAIL("%s: inconclusive: the reader was inside the publication window (flag 0, data written) "
         "in only %ld instances in %ld rounds", p->name, acc->out[O_0D], total);
  if (quotas && acc->out[O_FD] < MP_WANT)
    FAIL("%s: inconclusive: the reader saw the flag published (flag and data written) "
         "in only %ld instances in %ld rounds", p->name, acc->out[O_FD], total);
}

int main(int argc, char **argv) {
  char *end = "";
  long r0 = argc >= 2 ? strtol(argv[1], &end, 10) : 0;
  const char *opt = argc == 3 ? argv[2] : "";
  bool mutate = !strcmp(opt, "--mutate"), inj_retry = !strcmp(opt, "--inject-retry"),
       inj_torn = !strcmp(opt, "--inject-torn"), fail_start = !strcmp(opt, "--fail-worker-start");
  if (argc < 2 || argc > 3 || *end || r0 < MP_MIN || r0 > MP_MAX ||
      (argc == 3 && !mutate && !inj_retry && !inj_torn && !fail_start)) {
    fprintf(stderr, "usage: mp_test ROUNDS [--mutate | --inject-retry | --inject-torn | --fail-worker-start]"
            "   (%ld <= ROUNDS <= %ld)\n",
            MP_MIN, MP_MAX);
    return 2;
  }
  int cases = selftest();
  printf("mp: classifier self-test: %d cases\n", cases);
  /* The CPUs this process may run on, the mask sized for the kernel's (doubled while
     sched_getaffinity says it is too small). */
  int ncpu = -1;
  for (int ncpus = 1024; ncpu < 0; ncpus *= 2) {
    cpu_set_t *set = CPU_ALLOC(ncpus);
    size_t sz = CPU_ALLOC_SIZE(ncpus);
    if (!set) { FAIL("cannot allocate an affinity mask for %d CPUs", ncpus); return 1; }
    if (sched_getaffinity(0, sz, set) == 0) ncpu = CPU_COUNT_S(sz, set);
    else if (errno != EINVAL || ncpus >= (1 << 22)) {
      FAIL("cannot read the affinity mask (%d CPUs): %s", ncpus, strerror(errno));
      CPU_FREE(set);
      return 1;
    }
    CPU_FREE(set);
  }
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
  /* The verdict path's injections run the first pair only. */
  if (inj_retry || inj_torn || fail_start) np = 1;
  mut_sync = false;
  fail_second = fail_start;

  for (int k = 0; k < np; k++) {
    const struct pair *p = &ps[k];
    if (mutate) {
      /* The mutant: no timing-sensitive step (no swapped controls, no coverage quotas, no
         retry; the clean run has them). One attempt of ROUNDS rendezvous rounds through the
         shared verdict and report: exactly one forbidden outcome per round. */
      mut_sync = true;
      struct result res = run(p, CLEAN, r0, INJ_NONE);
      mut_sync = false;
      verdict(p, &res, r0, false);
      /* The rendezvous instance must be forbidden in every round, and no other instance ever. */
      if (res.sync != r0)
        FAIL("%s: the mutant's rendezvous instance was forbidden in %ld of %ld rounds", p->name, res.sync, r0);
      if (res.syncf)
        FAIL("%s: %ld forbidden outcomes outside the mutant's rendezvous instance", p->name, res.syncf);
      printf("mp %s: mode=mutate rounds=%ld forbidden=%ld sync=%ld other=%ld torn=%ld 00=%ld 0d=%ld fd=%ld\n",
             p->name, r0, res.out[O_FORBIDDEN], res.sync, res.syncf, res.out[O_TORN], res.out[O_00],
             res.out[O_0D], res.out[O_FD]);
      continue;
    }
    if (inj_retry) {
      /* Deterministic: no controls, no quotas. The clean run's own checked loop, over a forced
         retry: ROUNDS rounds with a forbidden outcome injected, then (always) one more attempt. */
      long total, tries;
      struct result acc = {{0}, 0, 0}, att[MAXTRIES] = {{{0}, 0, 0}};
      long r = checked(p, r0, INJ_FORBIDDEN, false, &acc, &total, &tries, att);
      verdict(p, &acc, total, false);
      printf("mp %s: mode=retry rounds=%ld tries=%ld trounds=%ld forbidden=%ld torn=%ld 00=%ld 0d=%ld fd=%ld "
             "forbidden1=%ld forbidden2=%ld torn1=%ld torn2=%ld\n",
             p->name, r, tries, total, acc.out[O_FORBIDDEN], acc.out[O_TORN], acc.out[O_00], acc.out[O_0D],
             acc.out[O_FD], att[0].out[O_FORBIDDEN], att[1].out[O_FORBIDDEN], att[0].out[O_TORN], att[1].out[O_TORN]);
      continue;
    }
    if (inj_torn) {
      /* Deterministic: the control's accumulation, in the clean order without its quota: ROUNDS
         rounds with one flag read and one data read skipped (left poisoned), then (always) one
         more attempt. */
      struct result att[MAXTRIES] = {{{0}, 0, 0}};
      long c, ct, t, a, r = control(p, CLEAN, r0, INJ_TORN, false, &c, &ct, &t, &a, att), inst[2] = {0, 0};
      for (int k = 0; k < 2; k++)
        for (int o = 0; o < NOUT; o++) inst[k] += att[k].out[o];
      if (ct) FAIL("%s: forbidden outcome (flag published, data 0) %ld times in the clean-order attempts", p->name, ct);
      printf("mp %s: mode=torn rounds=%ld tries=%ld torn=%ld forbidden=%ld inst1=%ld inst2=%ld "
             "forbidden1=%ld forbidden2=%ld torn1=%ld torn2=%ld\n", p->name, r, a, t, ct, inst[0], inst[1],
             att[0].out[O_FORBIDDEN], att[1].out[O_FORBIDDEN], att[0].out[O_TORN], att[1].out[O_TORN]);
      continue;
    }
    long cw, cr, xw, xr, tw, tr, aw, ar;
    long rw = control(p, WSWAP, r0, INJ_NONE, true, &cw, &xw, &tw, &aw, NULL);
    long rr = control(p, RSWAP, r0, INJ_NONE, true, &cr, &xr, &tr, &ar, NULL);
    /* The checked run, with as many rounds as the controls needed. */
    long total, tries;
    struct result acc = {{0}, 0, 0};
    long r = checked(p, rw > rr ? rw : rr, INJ_NONE, true, &acc, &total, &tries, NULL);
    verdict(p, &acc, total, true);
    printf("mp %s: mode=clean rounds=%ld tries=%ld trounds=%ld forbidden=%ld torn=%ld 00=%ld 0d=%ld fd=%ld "
           "wswap=%ld wtorn=%ld wrounds=%ld wtries=%ld rswap=%ld rtorn=%ld rrounds=%ld rtries=%ld\n",
           p->name, r, tries, total, acc.out[O_FORBIDDEN], acc.out[O_TORN], acc.out[O_00], acc.out[O_0D],
           acc.out[O_FD], cw, tw, rw, aw, cr, tr, rr, ar);
  }
  if (failures) { printf("%d failures in %d pairs\n", failures, np); return 1; }
  printf("mp: ok: %d pairs, %d instances per round, at least %ld rounds per run\n", np, NI, r0);
  return 0;
}
