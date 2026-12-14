/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The atomics harness driver: every function atomics-gen wrote (atomics_table.h) is checked
 * single-threaded against C (the value it returns, the object and the expected slot
 * afterwards), then with NT pthreads racing on one object, against each other and against C's
 * own atomics on the same object:
 *   add/sub: the final count; fetch_add's results increase in each thread;
 *   and/or/xor/nand: each thread owns bits, C toggles other bits concurrently (a lost update
 *     loses C's toggles); fetch results show the thread's own bits;
 *   exchange: every thread puts in unique IDs; the IDs taken out and the one left in the
 *     object must be the IDs put in and the initial one, each exactly once (occurrence counts,
 *     so an ID returned twice or lost is caught), at every size (at 1 byte with fewer
 *     exchanges, so the IDs fit) and for the generic calls, whose input buffer must also be
 *     left unchanged;
 *   compare-exchange: a CAS-loop counter (at 16 bytes in both halves, with C's fetch_add
 *     racing); load/store: writers store values whose halves are complements, readers never
 *     see a torn one (the object starts with such a value, so zero is torn too); a load must
 *     leave the object as it was (checked single-threaded);
 *   seq_cst: the store-buffering litmus test (x = 1; r0 = y || y = 1; r1 = x) never gives
 *     r0 = r1 = 0 with seq_cst stores, nor with relaxed stores and the seq_cst fence; the
 *     unfenced relaxed control must give it (or the run is inconclusive, a failure), and the
 *     checked runs use as many rounds as the control needed; skipped with fewer than 2 CPUs.
 * 16 bytes: the libatomic functions (lib = 2, the default) race with C's 16-byte atomics (which
 * also call libatomic); the opt-in inline cmpxchg16b functions (lib = 0) race only with each
 * other: they are atomic only against other cmpxchg16b accesses (docs/ASM-x86_64.md,
 * "Atomics"), and racing them with libatomic is a hazard that is not deterministic, so not tested.
 * Generic libatomic functions (lib = 1, 16 and 24 bytes) run a CAS-loop counter and load/store
 * checks; every load order C11 allows is run under contention.
 * Every thread has its own random-number generator and counters (thread-local), merged into the
 * main thread's after the join.
 *
 * Usage: atomics_test ITERS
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
enum { O_ADD, O_SUB, O_AND, O_OR, O_XOR, O_NAND };
#define NT 4

typedef unsigned __int128 u128;
static long iters;
/* Per-thread counters and generator, merged after the join (run_threads). */
static _Thread_local int failures;
static _Thread_local long checks;
static _Thread_local long torn;
static _Thread_local uint64_t rng = 0x9E3779B97F4A7C15ull;

#define FAIL(...) do { failures++; if (failures < 30) { printf("FAIL: " __VA_ARGS__); printf("\n"); } } while (0)
#define CHECK(c, ...) do { checks++; if (!(c)) FAIL(__VA_ARGS__); } while (0)

static uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

static uint64_t mask(int n) { return n == 8 ? ~0ull : (1ull << (8 * n)) - 1; }

/* ---- Typed calls of the 1-8 byte functions ---- */
#define CALLS(T, N)                                                                         \
  static uint64_t load##N(const struct lxa_fn *f, void *p) { return ((T(*)(void *))f->fn)(p); } \
  static void store##N(const struct lxa_fn *f, void *p, uint64_t v) {                     \
    ((void (*)(void *, T))f->fn)(p, (T)v); }                                              \
  static uint64_t ret##N(const struct lxa_fn *f, void *p, uint64_t v) {                   \
    return ((T(*)(void *, T))f->fn)(p, (T)v); }                                           \
  static bool cas##N(const struct lxa_fn *f, void *p, void *e, uint64_t d) {              \
    return ((bool (*)(void *, void *, T))f->fn)(p, e, (T)d); }
CALLS(uint8_t, 1)
CALLS(uint16_t, 2)
CALLS(uint32_t, 4)
CALLS(uint64_t, 8)

#define DISPATCH(fn, n, ...) \
  ((n) == 1 ? fn##1(__VA_ARGS__) : (n) == 2 ? fn##2(__VA_ARGS__) : (n) == 4 ? fn##4(__VA_ARGS__) : fn##8(__VA_ARGS__))

static uint64_t c_load(int n, void *p) {
  switch (n) {
  case 1: return __atomic_load_n((uint8_t *)p, __ATOMIC_SEQ_CST);
  case 2: return __atomic_load_n((uint16_t *)p, __ATOMIC_SEQ_CST);
  case 4: return __atomic_load_n((uint32_t *)p, __ATOMIC_SEQ_CST);
  default: return __atomic_load_n((uint64_t *)p, __ATOMIC_SEQ_CST);
  }
}
static void c_store(int n, void *p, uint64_t v) {
  switch (n) {
  case 1: __atomic_store_n((uint8_t *)p, (uint8_t)v, __ATOMIC_SEQ_CST); break;
  case 2: __atomic_store_n((uint16_t *)p, (uint16_t)v, __ATOMIC_SEQ_CST); break;
  case 4: __atomic_store_n((uint32_t *)p, (uint32_t)v, __ATOMIC_SEQ_CST); break;
  default: __atomic_store_n((uint64_t *)p, v, __ATOMIC_SEQ_CST); break;
  }
}
static void c_xor(int n, void *p, uint64_t v) {
  switch (n) {
  case 1: __atomic_fetch_xor((uint8_t *)p, (uint8_t)v, __ATOMIC_SEQ_CST); break;
  case 2: __atomic_fetch_xor((uint16_t *)p, (uint16_t)v, __ATOMIC_SEQ_CST); break;
  case 4: __atomic_fetch_xor((uint32_t *)p, (uint32_t)v, __ATOMIC_SEQ_CST); break;
  default: __atomic_fetch_xor((uint64_t *)p, v, __ATOMIC_SEQ_CST); break;
  }
}

static uint64_t apply(int op, uint64_t old, uint64_t v, int n) {
  uint64_t r;
  switch (op) {
  case O_ADD: r = old + v; break;
  case O_SUB: r = old - v; break;
  case O_AND: r = old & v; break;
  case O_OR: r = old | v; break;
  case O_XOR: r = old ^ v; break;
  default: r = ~(old & v); break;
  }
  return r & mask(n);
}

/* The object, with guard bytes after it. */
static _Alignas(64) unsigned char obj[64];

/* ---- Single-threaded checks ---- */
static void seq_narrow(const struct lxa_fn *f) {
  int n = f->size;
  if (n < 1 || n > 8) return;
  uint64_t m = mask(n);
  for (int i = 0; i < 64; i++) {
    uint64_t a = rnd() & m, v = rnd() & m;
    if (i == 1) v = a;
    memset(obj, 0xA5, sizeof obj);
    memcpy(obj, &a, n);
    uint64_t got = 0;
    switch (f->kind) {
    case K_LOAD:
      got = DISPATCH(load, n, f, obj) & m;
      CHECK(got == a, "%s: loaded %llx, expected %llx", f->name, (unsigned long long)got, (unsigned long long)a);
      got = 0;
      memcpy(&got, obj, n);
      CHECK(got == a, "%s: the load changed the object to %llx", f->name, (unsigned long long)got);
      break;
    case K_STORE:
      DISPATCH(store, n, f, obj, v);
      memcpy(&got, obj, n);
      CHECK(got == v, "%s: stored %llx, expected %llx", f->name, (unsigned long long)got, (unsigned long long)v);
      break;
    case K_XCHG: {
      uint64_t r = DISPATCH(ret, n, f, obj, v) & m;
      memcpy(&got, obj, n);
      CHECK(r == a && got == v, "%s: exchange returned %llx, object %llx", f->name, (unsigned long long)r, (unsigned long long)got);
      break;
    }
    case K_RMW:
      DISPATCH(store, n, f, obj, v);
      memcpy(&got, obj, n);
      CHECK(got == apply(f->op, a, v, n), "%s: object %llx", f->name, (unsigned long long)got);
      break;
    case K_FETCH: {
      uint64_t r = DISPATCH(ret, n, f, obj, v) & m;
      memcpy(&got, obj, n);
      CHECK(r == a && got == apply(f->op, a, v, n), "%s: returned %llx, object %llx", f->name, (unsigned long long)r, (unsigned long long)got);
      break;
    }
    case K_CAS: {
      uint64_t e = (i & 1) ? a : (rnd() & m), e0 = e, d = rnd() & m;
      bool ok = DISPATCH(cas, n, f, obj, &e, d);
      memcpy(&got, obj, n);
      if (e0 == a)
        CHECK(ok && got == d && e == e0, "%s: success case: ok %d object %llx", f->name, ok, (unsigned long long)got);
      else
        CHECK(!ok && got == a && e == a, "%s: failure case: ok %d object %llx expected %llx", f->name, ok, (unsigned long long)got, (unsigned long long)e);
      break;
    }
    }
    for (int j = n; j < 64; j++) CHECK(obj[j] == 0xA5, "%s: wrote past the object", f->name);
  }
}

static u128 r128(void) { return ((u128)rnd() << 64) | rnd(); }

static void seq_wide(const struct lxa_fn *f) {
  for (int i = 0; i < 32; i++) {
    u128 a = r128(), v = r128();
    memset(obj, 0xA5, sizeof obj);
    memcpy(obj, &a, 16);
    u128 got;
    switch (f->kind) {
    case K_LOAD:
      got = ((u128(*)(void *))f->fn)(obj);
      CHECK(got == a, "%s: load", f->name);
      memcpy(&got, obj, 16);
      CHECK(got == a, "%s: the load changed the object", f->name);
      break;
    case K_STORE:
      ((void (*)(void *, u128))f->fn)(obj, v);
      memcpy(&got, obj, 16);
      CHECK(got == v, "%s: store", f->name);
      break;
    case K_XCHG: {
      u128 r = ((u128(*)(void *, u128))f->fn)(obj, v);
      memcpy(&got, obj, 16);
      CHECK(r == a && got == v, "%s: exchange", f->name);
      break;
    }
    case K_CAS: {
      u128 e = (i & 1) ? a : r128(), e0 = e, d = r128();
      bool ok = ((bool (*)(void *, u128 *, u128))f->fn)(obj, &e, d);
      memcpy(&got, obj, 16);
      if (e0 == a) CHECK(ok && got == d && e == e0, "%s: cas success", f->name);
      else CHECK(!ok && got == a && e == a, "%s: cas failure", f->name);
      break;
    }
    case K_FETCH: {
      if (i == 2) { a = ((u128)rnd() << 64) | ~0ull; memcpy(obj, &a, 16); v = 1; } /* carry */
      if (i == 3) { a = (u128)rnd() << 64; memcpy(obj, &a, 16); v = 1; }        /* borrow */
      u128 r = ((u128(*)(void *, u128))f->fn)(obj, v), want;
      switch (f->op) {
      case O_ADD: want = a + v; break;
      case O_SUB: want = a - v; break;
      case O_AND: want = a & v; break;
      case O_OR: want = a | v; break;
      case O_XOR: want = a ^ v; break;
      default: want = ~(a & v); break;
      }
      memcpy(&got, obj, 16);
      CHECK(r == a && got == want, "%s: fetch", f->name);
      break;
    }
    }
    for (int j = 16; j < 64; j++) CHECK(obj[j] == 0xA5, "%s: wrote past the object", f->name);
  }
}

/* libatomic functions: objects of n bytes (16 or 24), passed by address. */
static void seq_lib(const struct lxa_fn *f) {
  int n = f->size;
  unsigned char a[24], v[24], v0[24], r[24], e[24], got[24];
  for (int i = 0; i < 16; i++) {
    for (int j = 0; j < n; j++) { a[j] = rnd(); v[j] = rnd(); }
    memcpy(v0, v, n); /* the reference: the input before the call */
    memcpy(obj, a, n);
    switch (f->kind) {
    case K_LOAD:
      ((void (*)(void *, void *))f->fn)(obj, r);
      CHECK(!memcmp(r, a, n), "%s: load", f->name);
      CHECK(!memcmp(obj, a, n), "%s: the load changed the object", f->name);
      break;
    case K_STORE:
      ((void (*)(void *, void *))f->fn)(obj, v);
      CHECK(!memcmp(obj, v0, n), "%s: store", f->name);
      CHECK(!memcmp(v, v0, n), "%s: the store changed its input buffer", f->name);
      break;
    case K_XCHG:
      ((void (*)(void *, void *, void *))f->fn)(obj, v, r);
      CHECK(!memcmp(r, a, n) && !memcmp(obj, v0, n), "%s: exchange", f->name);
      CHECK(!memcmp(v, v0, n), "%s: the exchange changed its input buffer", f->name);
      break;
    case K_CAS: {
      unsigned char e0[24];
      if (i & 1) memcpy(e, a, n); else for (int j = 0; j < n; j++) e[j] = rnd();
      memcpy(e0, e, n);
      bool match = !memcmp(e, a, n);
      bool ok = ((bool (*)(void *, void *, void *))f->fn)(obj, e, v);
      memcpy(got, obj, n);
      if (match) CHECK(ok && !memcmp(got, v0, n) && !memcmp(e, e0, n), "%s: cas success", f->name);
      else CHECK(!ok && !memcmp(got, a, n) && !memcmp(e, a, n), "%s: cas failure", f->name);
      CHECK(!memcmp(v, v0, n), "%s: the cas changed its desired-value buffer", f->name);
      break;
    }
    }
  }
}

/* ---- Concurrent checks ---- */
static const struct lxa_fn *cur;
static pthread_barrier_t bar;

/* Exchange races: thread t puts in the IDs xid(t, i) = t * xn + i + 1 (i < xn exchanges per
   thread), the object starts with ID 0, and every ID taken out is recorded (xtaken). After the
   join every ID 0 .. NT * xn must occur exactly once among the IDs taken out and the final
   object's: occurrence counts, not a checksum, so an ID returned twice and another lost are
   caught. */
static long xn;
static uint64_t *xtaken; /* NT * iters entries, thread t's from t * xn */
static uint64_t xid(int t, long i) { return (uint64_t)t * xn + i + 1; }
static void xcheck(const char *name, uint64_t final) {
  long total = NT * xn + 1, bad = 0;
  unsigned *cnt = calloc(total, sizeof *cnt);
  for (long k = 0; k < NT * xn; k++) {
    if (xtaken[k] < (uint64_t)total) cnt[xtaken[k]]++; else bad++;
  }
  if (final < (uint64_t)total) cnt[final]++; else bad++;
  for (long k = 0; k < total; k++) if (cnt[k] != 1) bad++;
  CHECK(bad == 0, "%s: exchange: %ld IDs not taken out exactly once (or out of range)", name, bad);
  free(cnt);
}

static void *race_narrow(void *arg) {
  int t = (int)(long)arg, n = cur->size;
  uint64_t m = mask(n), own = 1ull << t, oth = 1ull << (t + NT);
  uint64_t last = 0;
  pthread_barrier_wait(&bar);
  for (long i = 0; i < iters; i++) {
    if (cur->kind == K_XCHG && i >= xn) break;
    switch (cur->kind) {
    case K_RMW:
    case K_FETCH: {
      uint64_t v;
      switch (cur->op) {
      case O_ADD: case O_SUB: v = 1; break;
      case O_AND: v = ~own & m; break;
      case O_OR: case O_XOR: v = own; break;
      default: v = m; break;
      }
      if (cur->kind == K_RMW) DISPATCH(store, n, cur, obj, v);
      else {
        uint64_t old = DISPATCH(ret, n, cur, obj, v) & m;
        if (cur->op == O_ADD && n >= 4) {
          if (i > 0) CHECK(old > last, "%s: fetch_add results do not increase", cur->name);
          last = old;
        }
        if (cur->op == O_XOR) CHECK(((old >> t) & 1) == (uint64_t)(i & 1), "%s: own bit wrong", cur->name);
        if (cur->op == O_OR && i > 0) CHECK(old & own, "%s: own bit lost", cur->name);
        if (cur->op == O_AND && i > 0) CHECK(!(old & own), "%s: own bit back", cur->name);
      }
      if (cur->op != O_ADD && cur->op != O_SUB) c_xor(n, obj, oth);
      break;
    }
    case K_XCHG:
      xtaken[t * xn + i] = DISPATCH(ret, n, cur, obj, xid(t, i)) & m;
      break;
    case K_CAS: {
      uint64_t e = c_load(n, obj), d;
      do d = (e + 1) & m; while (!DISPATCH(cas, n, cur, obj, &e, d));
      break;
    }
    case K_STORE: {
      if (t & 1) {
        uint64_t x = rnd() & mask(n / 2 ? n / 2 : 1);
        uint64_t v = n == 1 ? ((x & 0xF) | ((~x & 0xF) << 4)) : (x | ((~x & mask(n / 2)) << (4 * n)));
        DISPATCH(store, n, cur, obj, v);
      } else {
        uint64_t v = c_load(n, obj);
        int h = n == 1 ? 4 : 4 * n;
        uint64_t lo = v & ((1ull << h) - 1), hi = (v >> h) & ((1ull << h) - 1);
        if ((lo ^ hi) != (1ull << h) - 1) torn++;
      }
      break;
    }
    case K_LOAD: {
      if (t & 1) {
        uint64_t x = rnd() & mask(n / 2 ? n / 2 : 1);
        uint64_t v = n == 1 ? ((x & 0xF) | ((~x & 0xF) << 4)) : (x | ((~x & mask(n / 2)) << (4 * n)));
        c_store(n, obj, v);
      } else {
        uint64_t v = DISPATCH(load, n, cur, obj) & m;
        int h = n == 1 ? 4 : 4 * n;
        uint64_t lo = v & ((1ull << h) - 1), hi = (v >> h) & ((1ull << h) - 1);
        if ((lo ^ hi) != (1ull << h) - 1) torn++;
      }
      break;
    }
    }
  }
  return NULL;
}

/* Each thread seeds its own generator, runs the test and hands its counters back. */
struct tres { int failures; long checks, torn; };
static void *(*thread_fn)(void *);
static void *thread_main(void *arg) {
  long t = (long)arg;
  rng = 0x9E3779B97F4A7C15ull * (uint64_t)(t + 2);
  failures = 0; checks = 0; torn = 0;
  thread_fn(arg);
  struct tres *r = malloc(sizeof *r);
  r->failures = failures; r->checks = checks; r->torn = torn;
  return r;
}

static void run_threads(void *(*fn)(void *)) {
  pthread_t th[NT];
  thread_fn = fn;
  pthread_barrier_init(&bar, NULL, NT);
  for (long t = 0; t < NT; t++) pthread_create(&th[t], NULL, thread_main, (void *)t);
  for (int t = 0; t < NT; t++) {
    void *r;
    pthread_join(th[t], &r);
    struct tres *tr = r;
    failures += tr->failures; checks += tr->checks; torn += tr->torn;
    free(tr);
  }
  pthread_barrier_destroy(&bar);
}

static void conc_narrow(const struct lxa_fn *f) {
  int n = f->size;
  uint64_t m = mask(n), total = ((uint64_t)NT * iters) & m;
  uint64_t lowbits = (1ull << NT) - 1, hibits = lowbits << NT, par = (iters & 1) ? hibits : 0;
  memset(obj, 0, sizeof obj);
  torn = 0;
  /* exchange: the NT * xn + 1 IDs must fit in n bytes (at 1 byte, 63 exchanges per thread) */
  xn = iters < (long)(m / NT) ? iters : (long)(m / NT);
  if (f->kind == K_FETCH || f->kind == K_RMW) {
    if (f->op == O_SUB) c_store(n, obj, total);
    if (f->op == O_AND) c_store(n, obj, lowbits);
  }
  /* load/store: a valid value (complementary halves, x = 0), so a zero is torn */
  if (f->kind == K_LOAD || f->kind == K_STORE) c_store(n, obj, n == 1 ? 0xF0 : mask(n / 2) << (4 * n));
  cur = f;
  run_threads(race_narrow);
  uint64_t got = c_load(n, obj), want = 0;
  switch (f->kind) {
  case K_RMW: case K_FETCH:
    switch (f->op) {
    case O_ADD: want = total; break;
    case O_SUB: want = 0; break;
    case O_AND: want = par; break;
    case O_OR: want = lowbits | par; break;
    case O_XOR: want = ((iters & 1) ? lowbits : 0) | par; break;
    /* NT * iters complements (even), and C's toggles. */
    default: want = ((NT * iters) & 1 ? m : 0) ^ par; break;
    }
    CHECK(got == want, "%s: concurrent final %llx, expected %llx", f->name, (unsigned long long)got, (unsigned long long)want);
    break;
  case K_XCHG:
    xcheck(f->name, got);
    break;
  case K_CAS:
    CHECK(got == total, "%s: CAS counter %llx, expected %llx", f->name, (unsigned long long)got, (unsigned long long)total);
    break;
  case K_LOAD: case K_STORE:
    CHECK(torn == 0, "%s: %ld torn values", f->name, torn);
    break;
  }
}

/* 16 bytes. The function under test races with partners of its own class: for the libatomic
   functions, C's 16-byte atomics (libatomic too); for the inline ones, the inline functions
   (seq_cst). The tests: a CAS-loop counter in both halves (with a fetch_add partner racing);
   fetch_op as for the narrow sizes, in both halves, the counter crossing a carry; load/store
   with complementary halves. */
typedef u128 (*load16_t)(void *);
typedef void (*store16_t)(void *, u128);
typedef u128 (*rmw16_t)(void *, u128);
static u128 c16_load(void *p) { return __atomic_load_n((u128 *)p, __ATOMIC_SEQ_CST); }
static void c16_store(void *p, u128 v) { __atomic_store_n((u128 *)p, v, __ATOMIC_SEQ_CST); }
static u128 c16_fetch_add(void *p, u128 v) { return __atomic_fetch_add((u128 *)p, v, __ATOMIC_SEQ_CST); }
static u128 c16_fetch_xor(void *p, u128 v) { return __atomic_fetch_xor((u128 *)p, v, __ATOMIC_SEQ_CST); }
static load16_t p_load;
static store16_t p_store;
static rmw16_t p_fetch_add, p_fetch_xor;
static const struct lxa_fn *find(int kind, int size, int ord, int lib);
static const struct lxa_fn *find_op(int kind, int size, int ord, int lib, int op);

static const u128 ONE = ((u128)1 << 64) | 1;
/* The counters start just below a carry out of the low half. */
static u128 w_init(void) { return ((u128)7 << 64) | (~0ull - 2 * NT); }

static void *race_wide(void *arg) {
  int t = (int)(long)arg;
  u128 *p = (u128 *)obj;
  u128 own = ((u128)1 << (64 + t)) | ((u128)1 << t), oth = own << NT;
  u128 last = 0;
  pthread_barrier_wait(&bar);
  for (long i = 0; i < iters; i++) {
    switch (cur->kind) {
    case K_CAS:
      if (t == 0) p_fetch_add(p, ONE);
      else {
        u128 e = p_load(p), d;
        do d = e + ONE; while (!((bool (*)(void *, u128 *, u128))cur->fn)(p, &e, d));
      }
      break;
    case K_FETCH: {
      u128 v;
      switch (cur->op) {
      case O_ADD: case O_SUB: v = ONE; break;
      case O_AND: v = ~own; break;
      case O_OR: case O_XOR: v = own; break;
      default: v = ~(u128)0; break;
      }
      u128 old = ((rmw16_t)cur->fn)(p, v);
      if (cur->op == O_ADD) {
        if (i > 0) CHECK((uint64_t)(old >> 64) > (uint64_t)(last >> 64), "%s: fetch_add results do not increase", cur->name);
        last = old;
      }
      if (cur->op == O_XOR) CHECK(((old >> t) & 1) == (u128)(i & 1) && ((old >> (64 + t)) & 1) == (u128)(i & 1), "%s: own bits wrong", cur->name);
      if (cur->op == O_OR && i > 0) CHECK((old & own) == own, "%s: own bits lost", cur->name);
      if (cur->op == O_AND && i > 0) CHECK(!(old & own), "%s: own bits back", cur->name);
      if (cur->op != O_ADD && cur->op != O_SUB) p_fetch_xor(p, oth);
      break;
    }
    case K_XCHG: {
      /* every thread exchanges unique IDs (xcheck), in the low half */
      uint64_t x = xid(t, i);
      u128 old = ((rmw16_t)cur->fn)(p, ((u128)~x << 64) | x);
      if ((uint64_t)(old >> 64) != ~(uint64_t)old) torn++;
      xtaken[t * xn + i] = (uint64_t)old;
      break;
    }
    case K_STORE:
      if (t & 1) {
        uint64_t x = rnd();
        ((store16_t)cur->fn)(p, ((u128)~x << 64) | x);
      } else {
        u128 v = p_load(p);
        if ((uint64_t)(v >> 64) != ~(uint64_t)v) torn++;
      }
      break;
    case K_LOAD:
      if (t & 1) {
        uint64_t x = rnd();
        p_store(p, ((u128)~x << 64) | x);
      } else {
        u128 v = ((load16_t)cur->fn)(p);
        if ((uint64_t)(v >> 64) != ~(uint64_t)v) torn++;
      }
      break;
    }
  }
  return NULL;
}

static void conc_wide(const struct lxa_fn *f) {
  if (f->lib == 2) {
    p_load = c16_load; p_store = c16_store; p_fetch_add = c16_fetch_add; p_fetch_xor = c16_fetch_xor;
  } else {
    p_load = (load16_t)find(K_LOAD, 16, 5, 0)->fn;
    p_store = (store16_t)find(K_STORE, 16, 5, 0)->fn;
    p_fetch_add = (rmw16_t)find_op(K_FETCH, 16, 5, 0, O_ADD)->fn;
    p_fetch_xor = (rmw16_t)find_op(K_FETCH, 16, 5, 0, O_XOR)->fn;
  }
  u128 init = 0, total = (u128)NT * (u128)iters * ONE;
  u128 lowbits = ((u128)1 << NT) - 1, ownbits = lowbits | (lowbits << 64);
  u128 par = (iters & 1) ? ownbits << NT : 0;
  if (f->kind == K_CAS || (f->kind == K_FETCH && (f->op == O_ADD || f->op == O_SUB))) init = w_init();
  if (f->kind == K_FETCH && f->op == O_AND) init = ownbits;
  /* load/store/exchange: a valid value (complementary halves, x = 0), so a zero is torn */
  if (f->kind == K_LOAD || f->kind == K_STORE || f->kind == K_XCHG) init = (u128)~0ull << 64;
  xn = iters;
  memset(obj, 0, sizeof obj);
  memcpy(obj, &init, 16);
  torn = 0;
  cur = f;
  run_threads(race_wide);
  u128 got;
  memcpy(&got, obj, 16);
  if (f->kind == K_CAS) {
    CHECK(got == init + total, "%s: 16-byte CAS counter", f->name);
  } else if (f->kind == K_FETCH) {
    u128 want;
    switch (f->op) {
    case O_ADD: want = init + total; break;
    case O_SUB: want = init - total; break;
    case O_AND: want = par; break;
    case O_OR: want = ownbits | par; break;
    case O_XOR: want = ((iters & 1) ? ownbits : 0) | par; break;
    default: want = (((NT * iters) & 1) ? ~(u128)0 : 0) ^ par; break;
    }
    CHECK(got == want, "%s: 16-byte concurrent final", f->name);
  } else {
    CHECK(torn == 0, "%s: %ld torn values", f->name, torn);
    if (f->kind == K_XCHG) {
      CHECK((uint64_t)(got >> 64) == ~(uint64_t)got, "%s: the final object is torn", f->name);
      xcheck(f->name, (uint64_t)got);
    }
  }
}

/* libatomic: a counter of n bytes (every 8-byte word counts), by CAS loops through the
   generated calls and C's generic __atomic_compare_exchange. */
static const struct lxa_fn *l_load, *l_store;
struct big { uint64_t w[3]; };
static void *race_lib(void *arg) {
  int t = (int)(long)arg, n = cur->size, nw = n / 8;
  pthread_barrier_wait(&bar);
  for (long i = 0; i < iters; i++) {
    struct big e, d;
    if (cur->kind == K_CAS) {
      ((void (*)(void *, void *))l_load->fn)(obj, &e);
      do { d = e; for (int k = 0; k < nw; k++) d.w[k]++; }
      while (t == 0 ? !(n == 24 ? __atomic_compare_exchange((struct big *)obj, &e, &d, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)
                                : __atomic_compare_exchange((u128 *)obj, (u128 *)&e, (u128 *)&d, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST))
                    : !((bool (*)(void *, void *, void *))cur->fn)(obj, &e, &d));
    } else if (cur->kind == K_XCHG) {
      /* every thread exchanges unique IDs (xcheck) in the first word, the others ID + k; the
         input buffer must come back unchanged */
      uint64_t x = xid(t, i);
      for (int k = 0; k < nw; k++) d.w[k] = x + k;
      ((void (*)(void *, void *, void *))cur->fn)(obj, &d, &e);
      for (int k = 0; k < nw; k++)
        if (d.w[k] != x + k) { FAIL("%s: the exchange changed its input buffer", cur->name); break; }
      for (int k = 1; k < nw; k++)
        if (e.w[k] != e.w[0] + k) { torn++; break; }
      xtaken[t * xn + i] = e.w[0];
    } else {
      if (t & 1) {
        uint64_t x = rnd();
        for (int k = 0; k < nw; k++) d.w[k] = x + k;
        if (cur->kind == K_STORE) ((void (*)(void *, void *))cur->fn)(obj, &d);
        else ((void (*)(void *, void *))l_store->fn)(obj, &d);
      } else {
        ((void (*)(void *, void *))(cur->kind == K_LOAD ? cur : l_load)->fn)(obj, &e);
        for (int k = 1; k < nw; k++)
          if (e.w[k] != e.w[0] + k) { torn++; break; }
      }
    }
  }
  return NULL;
}

static void conc_lib(const struct lxa_fn *f) {
  memset(obj, 0, sizeof obj);
  for (int k = 0; k < f->size / 8; k++) ((uint64_t *)obj)[k] = k;
  torn = 0;
  xn = iters;
  cur = f;
  l_load = find(K_LOAD, f->size, 5, 1);
  l_store = find(K_STORE, f->size, 5, 1);
  run_threads(race_lib);
  if (f->kind == K_CAS) {
    for (int k = 0; k < f->size / 8; k++)
      CHECK(((uint64_t *)obj)[k] == (uint64_t)NT * iters + k, "%s: libatomic counter word %d", f->name, k);
  } else {
    CHECK(torn == 0, "%s: %ld torn values", f->name, torn);
    if (f->kind != K_CAS) {
      const uint64_t *w = (const uint64_t *)obj;
      for (int k = 1; k < f->size / 8; k++)
        CHECK(w[k] == w[0] + k, "%s: the final object is torn (word %d)", f->name, k);
    }
    if (f->kind == K_XCHG) xcheck(f->name, ((uint64_t *)obj)[0]);
  }
}

/* Store buffering: x = 1; r0 = y  ||  y = 1; r1 = x, for `sb_rounds` rounds. */
static const struct lxa_fn *sb_store, *sb_load, *sb_fence;
/* Both threads start a round on one variable, so they start it close together, then each
   waits a random 0 to 15 `pause`s, so the rounds cover a range of small skews (without the
   jitter, the outcome r0 = r1 = 0 is rare); each reports on its own cache line. */
static _Alignas(64) long sb_start;
static _Alignas(64) long sb_done[2][8];
static uint64_t sb_r[2];
static long sb_rounds;
static _Alignas(64) unsigned char sbx[64], sby[64];
static void *sb_thread(void *arg) {
  int t = (int)(long)arg, n = sb_store->size;
  void *mine = t ? sby : sbx, *other = t ? sbx : sby;
  rng = 0x9E3779B97F4A7C15ull * (uint64_t)(t + 7);
  for (long i = 1; i <= sb_rounds; i++) {
    while (__atomic_load_n(&sb_start, __ATOMIC_ACQUIRE) != i) ;
    for (int k = rnd() % 16; k > 0; k--) __builtin_ia32_pause();
    DISPATCH(store, n, sb_store, mine, 1);
    if (sb_fence) ((void (*)(void))sb_fence->fn)();
    sb_r[t] = DISPATCH(load, n, sb_load, other) & mask(n);
    __atomic_store_n(&sb_done[t][0], i, __ATOMIC_RELEASE);
  }
  return NULL;
}

static long store_buffering(const struct lxa_fn *st, const struct lxa_fn *ld, const struct lxa_fn *fe,
                            long rounds) {
  pthread_t th[2];
  long both0 = 0;
  sb_store = st; sb_load = ld; sb_fence = fe; sb_rounds = rounds;
  sb_start = sb_done[0][0] = sb_done[1][0] = 0;
  for (long t = 0; t < 2; t++) pthread_create(&th[t], NULL, sb_thread, (void *)t);
  for (long i = 1; i <= rounds; i++) {
    memset(sbx, 0, 8); memset(sby, 0, 8);
    __atomic_store_n(&sb_start, i, __ATOMIC_RELEASE);
    while (__atomic_load_n(&sb_done[0][0], __ATOMIC_ACQUIRE) != i || __atomic_load_n(&sb_done[1][0], __ATOMIC_ACQUIRE) != i) ;
    if (sb_r[0] == 0 && sb_r[1] == 0) both0++;
  }
  for (int t = 0; t < 2; t++) pthread_join(th[t], NULL);
  return both0;
}

static const struct lxa_fn *find_op(int kind, int size, int ord, int lib, int op) {
  for (int i = 0; i < LXA_NFNS; i++)
    if (lxa_fns[i].kind == kind && lxa_fns[i].size == size && lxa_fns[i].ord == ord &&
        lxa_fns[i].lib == lib && lxa_fns[i].op == op)
      return &lxa_fns[i];
  fprintf(stderr, "no function: kind %d size %d order %d lib %d op %d\n", kind, size, ord, lib, op);
  exit(2);
}
static const struct lxa_fn *find(int kind, int size, int ord, int lib) {
  return find_op(kind, size, ord, lib, O_ADD);
}

int main(int argc, char **argv) {
  iters = argc > 1 ? atol(argv[1]) : 2000;
  if (iters % 2 == 0) iters++;
  xtaken = malloc(sizeof *xtaken * NT * iters);
  if (!xtaken) { fprintf(stderr, "out of memory\n"); return 2; }
  for (int i = 0; i < LXA_NFNS; i++) {
    const struct lxa_fn *f = &lxa_fns[i];
    if (f->kind == K_FENCE) { ((void (*)(void))f->fn)(); continue; }
    if (f->lib == 1) seq_lib(f);
    else if (f->size == 16) seq_wide(f);
    else seq_narrow(f);
  }
  for (int i = 0; i < LXA_NFNS; i++) {
    const struct lxa_fn *f = &lxa_fns[i];
    if (f->kind == K_FENCE) continue;
    if (f->lib == 1) conc_lib(f);
    else if (f->size == 16) conc_wide(f);
    else conc_narrow(f);
  }
  /* Store buffering. The control, relaxed stores and loads without a fence, must show the
     outcome r0 = r1 = 0 at least SB_WANT times: otherwise the run could not tell a missing
     fence from a working one. It is retried with 4 times the rounds, up to SB_MAX, and then
     reported as inconclusive (a failure). The seq_cst and fenced runs, which must never show
     it, then use the rounds the control needed. Every run, the first and each retry, is at
     most SB_MAX rounds. The outcome needs two CPUs: with fewer available (sched_getaffinity)
     the litmus test is skipped, not failed; compare.sh's check that the seq_cst fence is
     `mfence` remains. */
  enum { SB_WANT = 10 };
  const long SB_MIN = 20000, SB_MAX = 20480000;
  long relaxed0 = 0, sb_used = 0;
  cpu_set_t cpus;
  int ncpu = sched_getaffinity(0, sizeof cpus, &cpus) == 0 ? CPU_COUNT(&cpus) : 0;
  bool sb_run = ncpu >= 2;
  if (!sb_run) printf("store-buffering litmus: skipped (needs 2 CPUs)\n");
  for (int n = 1; sb_run && n <= 8; n *= 2) {
    long rounds = iters > SB_MIN ? iters : SB_MIN, c;
    if (rounds > SB_MAX) rounds = SB_MAX;
    for (;;) {
      c = store_buffering(find(K_STORE, n, 0, 0), find(K_LOAD, n, 0, 0), NULL, rounds);
      if (c >= SB_WANT || rounds >= SB_MAX) break;
      rounds = rounds > SB_MAX / 4 ? SB_MAX : rounds * 4;
    }
    relaxed0 += c;
    sb_used = rounds > sb_used ? rounds : sb_used;
    CHECK(c >= SB_WANT, "store buffering (%d bytes): inconclusive: the unfenced relaxed control showed r0 = r1 = 0 only %ld times in %ld rounds", n, c, rounds);
    long b = store_buffering(find(K_STORE, n, 5, 0), find(K_LOAD, n, 5, 0), NULL, rounds);
    CHECK(b == 0, "store buffering with seq_cst stores (%d bytes): r0 = r1 = 0 %ld times in %ld rounds", n, b, rounds);
    b = store_buffering(find(K_STORE, n, 0, 0), find(K_LOAD, n, 0, 0), find(K_FENCE, 0, 5, 0), rounds);
    CHECK(b == 0, "store buffering with relaxed stores and the seq_cst fence (%d bytes): %ld times in %ld rounds", n, b, rounds);
  }
  if (failures) { printf("%d failures in %ld checks\n", failures, checks); return 1; }
  printf("ok: %d functions, %ld checks, %ld iterations per thread (unfenced relaxed store buffering showed r0 = r1 = 0 %ld times, up to %ld rounds)\n",
         LXA_NFNS, checks, iters, relaxed0, sb_used);
  return 0;
}
