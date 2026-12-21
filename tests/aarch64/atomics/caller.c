/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 */
/* The narrow atomics gate's C caller (milestone 20, step 20.20a; tests/aarch64/atomics/run.sh,
   which states the gate's roster, acceptance criterion, timeouts, trusted base and stopping
   rule). Compiled on its own and linked with the generator's atomics.s: atomics_table.h
   declares each function's C prototype and gives its kind, operation, width, the features its
   code needs and the byte offset of its first instruction that needs one, both from the proved
   shape table (tests/A64AtomicsGen.lean).

     caller funcs FEATS NAME...   the function checks of NAME... (FEATS: the features the CPU
                                  has, bit 0 LSE, bit 1 LRCPC; a function needing more is a
                                  harness error)
     caller counter NAME          a contended counter: 4 threads x 50001 calls of NAME
     caller trap NAME SIGILL      NAME once, expecting SIGILL at its first feature instruction
                                  (SIGILL 1, the CPU lacks the feature) or the function check
                                  (SIGILL 0, the positive control)

   Each case prints one line, `PASS CASE [INFO]` or `FAIL CASE: VERDICT: DETAIL`; run.sh judges
   them. The caller exits 0, or 2 on a usage or harness error. A name not in the table prints
   nothing (run.sh reports the missing case). The function objects lie between canaries: 8 bytes
   either side (0xC0 ^ i; the expected slot's 0xE0 ^ i), checked after every call. The values
   are two patterns with every byte nonzero and distinct (none a canary byte); an operand is
   passed as the whole 64-bit pattern, so its bits above the width are set. */
#define _GNU_SOURCE
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct fn { const char *name; void (*f)(void); int kind, op, weak, width, feats, ffb; };
enum { LOAD, STORE, EXCHANGE, FETCH, CAS, FENCE };
enum { ADD, SUB, AND, OR, XOR, NAND };
#include "atomics_table.h"
#define NFNS ((int)(sizeof FNS / sizeof FNS[0]))

/* The families' prototypes, with `void *` for the object type (the same AAPCS64 call). */
typedef uint64_t (*load_t)(void *, const void *);
typedef void (*store_t)(void *, uint64_t);
typedef uint64_t (*rmw_t)(void *, void *, uint64_t);
typedef uint64_t (*cas_t)(void *, void *, void *, uint64_t);
typedef void (*fence_t)(void);

static const uint64_t PAT[2] = {0x8877665544332211ull, 0x1f2e3d4c5b6a7998ull};

static uint64_t maskof(int n) { return n == 8 ? ~0ull : (1ull << (8 * n)) - 1; }
static uint64_t rd(const unsigned char *p, int n) { uint64_t v = 0; memcpy(&v, p, (size_t)n); return v; }
static void wr(unsigned char *p, int n, uint64_t v) { memcpy(p, &v, (size_t)n); }

/* The object's operation, in plain C. */
static uint64_t rmw(int op, uint64_t old, uint64_t v, int n) {
  uint64_t r = 0;
  switch (op) {
  case ADD: r = old + v; break;
  case SUB: r = old - v; break;
  case AND: r = old & v; break;
  case OR: r = old | v; break;
  case XOR: r = old ^ v; break;
  case NAND: r = ~(old & v); break;
  }
  return r & maskof(n);
}

/* A cell: 8 canary bytes, the object (n bytes), 8 canary bytes. */
struct cell { _Alignas(16) unsigned char b[32]; };
#define OBJ(c) ((c)->b + 8)
static void cell_init(struct cell *c, int n, uint64_t v, unsigned char base) {
  for (int i = 0; i < 32; i++) c->b[i] = (unsigned char)(base ^ i);
  wr(OBJ(c), n, v);
}
static int cell_intact(const struct cell *c, int n, unsigned char base) {
  for (int i = 0; i < 16 + n; i++)
    if ((i < 8 || i >= 8 + n) && c->b[i] != (unsigned char)(base ^ i)) return 0;
  return 1;
}

static char why[256];
#define FAILF(...) do { snprintf(why, sizeof why, __VA_ARGS__); return why; } while (0)
#define X(v) ((unsigned long long)(v))

/* One call's checks: the result, the object, the object's canaries, the slot and its canaries. */
static const char *expect(const char *what, uint64_t res, uint64_t wres, const struct cell *o,
                          uint64_t wobj, const struct cell *s, uint64_t wslot, int n) {
  if (res != wres) FAILF("wrong value: %s: result %#llx, not %#llx", what, X(res), X(wres));
  if (rd(OBJ(o), n) != wobj) FAILF("wrong value: %s: object %#llx, not %#llx", what, X(rd(OBJ(o), n)), X(wobj));
  if (!cell_intact(o, n, 0xC0)) FAILF("canary changed: %s: next to the object", what);
  if (s && rd(OBJ(s), n) != wslot) FAILF("expected slot: %s: %#llx, not %#llx", what, X(rd(OBJ(s), n)), X(wslot));
  if (s && !cell_intact(s, n, 0xE0)) FAILF("canary changed: %s: next to the expected slot", what);
  return NULL;
}

static int attempts[2];

/* A fence: it returns, and the caller's values live across the call (in callee-saved registers
   or its frame) are unchanged. */
static const char *fence1(fence_t f) {
  volatile uint64_t seed = 0x0123456789abcdefull;
  uint64_t v[10];
  for (int i = 0; i < 10; i++) v[i] = seed * (uint64_t)(2 * i + 3);
  __asm__ volatile("" : "+r"(v[0]), "+r"(v[1]), "+r"(v[2]), "+r"(v[3]), "+r"(v[4]), "+r"(v[5]),
                   "+r"(v[6]), "+r"(v[7]), "+r"(v[8]), "+r"(v[9]));
  f();
  __asm__ volatile("" : "+r"(v[0]), "+r"(v[1]), "+r"(v[2]), "+r"(v[3]), "+r"(v[4]), "+r"(v[5]),
                   "+r"(v[6]), "+r"(v[7]), "+r"(v[8]), "+r"(v[9]));
  for (int i = 0; i < 10; i++)
    if (v[i] != seed * (uint64_t)(2 * i + 3)) FAILF("callee-saved changed: value %d", i);
  return NULL;
}

/* The function check of F with object pattern I and operand pattern 1 - I. */
static const char *check1(const struct fn *F, int i) {
  const int n = F->width;
  const uint64_t m = maskof(n), p = PAT[i] & m, q = PAT[1 - i];
  struct cell o, s;
  uint64_t r;
  const char *e;
  cell_init(&o, n, p, 0xC0);
  switch (F->kind) {
  case LOAD:
    r = ((load_t)F->f)(NULL, OBJ(&o));
    return expect("load", r, p, &o, p, NULL, 0, n);
  case STORE:
    ((store_t)F->f)(OBJ(&o), q);
    return expect("store", 0, 0, &o, q & m, NULL, 0, n);
  case EXCHANGE:
    r = ((rmw_t)F->f)(NULL, OBJ(&o), q);
    return expect("exchange", r, p, &o, q & m, NULL, 0, n);
  case FETCH:
    r = ((rmw_t)F->f)(NULL, OBJ(&o), q);
    return expect("fetch", r, p, &o, rmw(F->op, p, q, n), NULL, 0, n);
  case CAS:
    /* The mismatch: the slot holds the other pattern; the object is unchanged and the slot gets
       the observed value. */
    cell_init(&s, n, q & m, 0xE0);
    r = ((cas_t)F->f)(NULL, OBJ(&o), OBJ(&s), ~q);
    if ((e = expect("mismatch", r, 0, &o, p, &s, p, n))) return e;
    /* The match, each weak attempt checked before the next: 1 with the object written and the
       slot unchanged, or (weak) 0 with the object unchanged and the slot the observed value. */
    for (attempts[i] = 1; attempts[i] <= 16; attempts[i]++) {
      cell_init(&o, n, p, 0xC0);
      cell_init(&s, n, p, 0xE0);
      r = ((cas_t)F->f)(NULL, OBJ(&o), OBJ(&s), q);
      if (r == 0 && F->weak) {
        if ((e = expect("match, failed weak attempt", r, 0, &o, p, &s, p, n))) return e;
        continue;
      }
      return expect("match", r, 1, &o, q & m, &s, p, n);
    }
    FAILF("weak attempts: 16 failed attempts on a match");
  case FENCE:
    return fence1((fence_t)F->f);
  }
  FAILF("harness: kind %d", F->kind);
}

static const struct fn *find(const char *name) {
  for (int k = 0; k < NFNS; k++) if (!strcmp(FNS[k].name, name)) return &FNS[k];
  return NULL;
}

static void report(const char *cse, const struct fn *F, const char *e) {
  if (e) printf("FAIL %s: %s\n", cse, e);
  else if (F->kind == CAS && F->weak) printf("PASS %s attempts=%d,%d\n", cse, attempts[0], attempts[1]);
  else printf("PASS %s\n", cse);
}

static const char *check(const struct fn *F) {
  const char *e = check1(F, 0);
  return e ? e : check1(F, 1);
}

/* ---- the contended counters ---- */

#define NT 4
#define NCALLS 50001
struct cth { const struct fn *F; unsigned char *obj; pthread_barrier_t *bar; int t; long done, tries; };

static void *counter_thread(void *arg) {
  struct cth *c = arg;
  long limit = NCALLS;
#ifdef LXA_FIXTURE_SKIP
  if (c->t == 0) limit = NCALLS / 2;   /* the `skipped` fixture */
#endif
  pthread_barrier_wait(c->bar);
  if (c->F->kind == FETCH) {
    for (; c->done < limit; c->done++) ((rmw_t)c->F->f)(NULL, c->obj, 1);
    c->tries = c->done;
  } else {
    /* The compare-exchange increment loop: a success is counted apart from its attempts. */
    uint64_t e = 0, slot;
    while (c->done < limit) {
      slot = e;
      c->tries++;
      if (((cas_t)c->F->f)(NULL, c->obj, &slot, e + 1) == 1) { c->done++; e++; }
      else e = slot;
    }
  }
  return NULL;
}

static const char *counter(const struct fn *F, char *info, size_t il) {
  const int n = F->width;
  if (!((F->kind == FETCH && F->op == ADD) || (F->kind == CAS && n == 8))) FAILF("harness: %s is no counter", F->name);
  static struct cell o;
  cell_init(&o, n, 0, 0xC0);
  pthread_barrier_t bar;
  pthread_barrier_init(&bar, NULL, NT);
  struct cth c[NT];
  pthread_t th[NT];
  for (int t = 0; t < NT; t++) {
    c[t] = (struct cth){F, OBJ(&o), &bar, t, 0, 0};
    pthread_create(&th[t], NULL, counter_thread, &c[t]);
  }
  for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
  pthread_barrier_destroy(&bar);
  snprintf(info, il, "done=%ld,%ld,%ld,%ld tries=%ld,%ld,%ld,%ld", c[0].done, c[1].done, c[2].done,
           c[3].done, c[0].tries, c[1].tries, c[2].tries, c[3].tries);
  const uint64_t want = (uint64_t)NT * NCALLS & maskof(n), got = rd(OBJ(&o), n);
  for (int t = 0; t < NT; t++)
    if (c[t].done != NCALLS) FAILF("thread completions: thread %d completed %ld, not %d (%s)", t, c[t].done, NCALLS, info);
  if (got != want) FAILF("counter total: %#llx, not %#llx (%s)", X(got), X(want), info);
  if (!cell_intact(&o, n, 0xC0)) FAILF("canary changed: next to the counter");
  return NULL;
}

/* ---- the feature trap ---- */

static sigjmp_buf jb;
static void *ill;
static void on_ill(int sig, siginfo_t *si, void *uc) {
  (void)sig; (void)uc;
  ill = si->si_addr;
  siglongjmp(jb, 1);
}

static const char *trap(const struct fn *F, int want) {
  if (F->ffb < 0) FAILF("harness: %s needs no feature", F->name);
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_ill;
  sa.sa_flags = SA_SIGINFO | SA_NODEFER;
  sigaction(SIGILL, &sa, NULL);
  const char *e = NULL;
  if (sigsetjmp(jb, 1) == 0) {
    e = check1(F, 0);
    if (want) FAILF("no SIGILL: %s returned", F->name);
    return e;
  }
  const long off = (long)((char *)ill - (char *)F->f);
  if (!want) FAILF("SIGILL at +%ld on a CPU with the feature", off);
  if (off != F->ffb) FAILF("SIGILL at +%ld, not +%d", off, F->ffb);
  return NULL;
}

int main(int argc, char **argv) {
  setvbuf(stdout, NULL, _IOLBF, 0);
  char info[160], cse[96];
  if (argc >= 3 && !strcmp(argv[1], "funcs")) {
    const int feats = atoi(argv[2]);
    for (int a = 3; a < argc; a++) {
      const struct fn *F = find(argv[a]);
      if (!F) continue;
      if (F->feats & ~feats) { fprintf(stderr, "caller: %s needs features %d, the CPU has %d\n", F->name, F->feats, feats); return 2; }
      report(F->name, F, check(F));
    }
    return 0;
  }
  if (argc == 3 && !strcmp(argv[1], "counter")) {
    const struct fn *F = find(argv[2]);
    if (!F) return 0;
    const char *e = counter(F, info, sizeof info);
    if (e) printf("FAIL counter:%s: %s\n", F->name, e);
    else printf("PASS counter:%s %s\n", F->name, info);
    return 0;
  }
  if (argc == 4 && !strcmp(argv[1], "trap")) {
    const struct fn *F = find(argv[2]);
    if (!F) return 0;
    const int want = atoi(argv[3]);
    snprintf(cse, sizeof cse, "%s:%s", want ? "trap" : "control", F->name);
    const char *e = trap(F, want);
    if (e) printf("FAIL %s: %s\n", cse, e);
    else printf("PASS %s\n", cse);
    return 0;
  }
  fprintf(stderr, "usage: caller funcs FEATS NAME... | counter NAME | trap NAME 0|1\n");
  return 2;
}
