/* Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
 * Released under the MIT licence, see the LICENSE file.
 *
 * The atomics harness driver: every function atomics-gen wrote (atomics_table.h) is checked
 * single-threaded against C (the value it returns, the object and the expected slot
 * afterwards), then with NT pthreads racing on one object, against each other and against C's
 * own atomics on the same object:
 *   add/sub: the final count; fetch_add's results increase in each thread;
 *   and/or/xor/nand: each thread owns bits, C toggles other bits concurrently (a lost update
 *     loses C's toggles); fetch results show the thread's own bits;
 *   exchange: the values taken out are the values put in (sum modulo 2^bits);
 *   compare-exchange: a CAS-loop counter (at 16 bytes in both halves, with C's fetch_add
 *     racing); load/store: writers store values whose halves are complements, readers never
 *     see a torn one;
 *   seq_cst: the store-buffering litmus test (x = 1; r0 = y || y = 1; r1 = x) never gives
 *     r0 = r1 = 0 with seq_cst stores, nor with relaxed stores and the seq_cst fence.
 * libatomic functions (16 and 24 bytes) run the same CAS-loop counter and load/store checks.
 *
 * Usage: atomics_test ITERS
 */
#include <pthread.h>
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
static int failures;
static long checks;

#define FAIL(...) do { failures++; if (failures < 30) { printf("FAIL: " __VA_ARGS__); printf("\n"); } } while (0)
#define CHECK(c, ...) do { checks++; if (!(c)) FAIL(__VA_ARGS__); } while (0)

static uint64_t rng = 0x9E3779B97F4A7C15ull;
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
static _Alignas(64) unsigned char obj2[64];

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
    }
    for (int j = 16; j < 64; j++) CHECK(obj[j] == 0xA5, "%s: wrote past the object", f->name);
  }
}

/* libatomic functions: objects of n bytes (16 or 24), passed by address. */
static void seq_lib(const struct lxa_fn *f) {
  int n = f->size;
  unsigned char a[24], v[24], r[24], e[24], got[24];
  for (int i = 0; i < 16; i++) {
    for (int j = 0; j < n; j++) { a[j] = rnd(); v[j] = rnd(); }
    memcpy(obj, a, n);
    switch (f->kind) {
    case K_LOAD:
      ((void (*)(void *, void *))f->fn)(obj, r);
      CHECK(!memcmp(r, a, n), "%s: load", f->name);
      break;
    case K_STORE:
      ((void (*)(void *, void *))f->fn)(obj, v);
      CHECK(!memcmp(obj, v, n), "%s: store", f->name);
      break;
    case K_XCHG:
      ((void (*)(void *, void *, void *))f->fn)(obj, v, r);
      CHECK(!memcmp(r, a, n) && !memcmp(obj, v, n), "%s: exchange", f->name);
      break;
    case K_CAS: {
      if (i & 1) memcpy(e, a, n); else for (int j = 0; j < n; j++) e[j] = rnd();
      bool match = !memcmp(e, a, n);
      bool ok = ((bool (*)(void *, void *, void *))f->fn)(obj, e, v);
      memcpy(got, obj, n);
      if (match) CHECK(ok && !memcmp(got, v, n), "%s: cas success", f->name);
      else CHECK(!ok && !memcmp(got, a, n) && !memcmp(e, a, n), "%s: cas failure", f->name);
      break;
    }
    }
  }
}

/* ---- Concurrent checks ---- */
static const struct lxa_fn *cur;
static pthread_barrier_t bar;
static volatile int stop;
static long torn;

static void *race_narrow(void *arg) {
  int t = (int)(long)arg, n = cur->size;
  uint64_t m = mask(n), own = 1ull << t, oth = 1ull << (t + NT);
  uint64_t last = 0;
  pthread_barrier_wait(&bar);
  for (long i = 0; i < iters; i++) {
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
    case K_XCHG: {
      uint64_t v = ((uint64_t)t * iters + i + 1) & m;
      uint64_t old = DISPATCH(ret, n, cur, obj, v) & m;
      __atomic_fetch_add((uint64_t *)obj2 + t, v - old, __ATOMIC_RELAXED);
      break;
    }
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
        if (v != 0 && (lo ^ hi) != (1ull << h) - 1) __atomic_fetch_add(&torn, 1, __ATOMIC_RELAXED);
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
        if (v != 0 && (lo ^ hi) != (1ull << h) - 1) __atomic_fetch_add(&torn, 1, __ATOMIC_RELAXED);
      }
      break;
    }
    }
  }
  return NULL;
}

static void run_threads(void *(*fn)(void *)) {
  pthread_t th[NT];
  pthread_barrier_init(&bar, NULL, NT);
  for (long t = 0; t < NT; t++) pthread_create(&th[t], NULL, fn, (void *)t);
  for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
  pthread_barrier_destroy(&bar);
}

static void conc_narrow(const struct lxa_fn *f) {
  int n = f->size;
  uint64_t m = mask(n), total = ((uint64_t)NT * iters) & m;
  uint64_t lowbits = (1ull << NT) - 1, hibits = lowbits << NT, par = (iters & 1) ? hibits : 0;
  memset(obj, 0, sizeof obj);
  memset(obj2, 0, sizeof obj2);
  torn = 0;
  if (f->kind == K_FETCH || f->kind == K_RMW) {
    if (f->op == O_SUB) c_store(n, obj, total);
    if (f->op == O_AND) c_store(n, obj, lowbits);
  }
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
  case K_XCHG: {
    uint64_t sum = 0;
    for (int t = 0; t < NT; t++) sum += ((uint64_t *)obj2)[t];
    /* sum of (put in - taken out) = final - initial */
    CHECK((sum & m) == got, "%s: exchange lost values", f->name);
    break;
  }
  case K_CAS:
    CHECK(got == total, "%s: CAS counter %llx, expected %llx", f->name, (unsigned long long)got, (unsigned long long)total);
    break;
  case K_LOAD: case K_STORE:
    CHECK(torn == 0, "%s: %ld torn values", f->name, torn);
    break;
  }
}

/* 16 bytes: a CAS-loop counter in both halves, with C's 16-byte fetch_add racing; load/store
   with complementary halves. */
static const struct lxa_fn *w_load;
static void *race_wide(void *arg) {
  int t = (int)(long)arg;
  const u128 one = ((u128)1 << 64) | 1;
  u128 *p = (u128 *)obj;
  pthread_barrier_wait(&bar);
  for (long i = 0; i < iters; i++) {
    switch (cur->kind) {
    case K_CAS:
      if (t == 0) __atomic_fetch_add(p, one, __ATOMIC_SEQ_CST);
      else {
        u128 e = w_load ? ((u128(*)(void *))w_load->fn)(p) : 0, d;
        do d = e + one; while (!((bool (*)(void *, u128 *, u128))cur->fn)(p, &e, d));
      }
      break;
    case K_XCHG:
    case K_STORE:
      if (t & 1) {
        uint64_t x = rnd();
        u128 v = ((u128)~x << 64) | x;
        if (cur->kind == K_STORE) ((void (*)(void *, u128))cur->fn)(p, v);
        else {
          u128 old = ((u128(*)(void *, u128))cur->fn)(p, v);
          if (old != 0 && (uint64_t)(old >> 64) != ~(uint64_t)old) __atomic_fetch_add(&torn, 1, __ATOMIC_RELAXED);
        }
      } else {
        u128 v = __atomic_load_n(p, __ATOMIC_SEQ_CST);
        if (v != 0 && (uint64_t)(v >> 64) != ~(uint64_t)v) __atomic_fetch_add(&torn, 1, __ATOMIC_RELAXED);
      }
      break;
    case K_LOAD:
      if (t & 1) {
        uint64_t x = rnd();
        __atomic_store_n(p, ((u128)~x << 64) | x, __ATOMIC_SEQ_CST);
      } else {
        u128 v = ((u128(*)(void *))cur->fn)(p);
        if (v != 0 && (uint64_t)(v >> 64) != ~(uint64_t)v) __atomic_fetch_add(&torn, 1, __ATOMIC_RELAXED);
      }
      break;
    }
  }
  return NULL;
}

static void conc_wide(const struct lxa_fn *f) {
  memset(obj, 0, sizeof obj);
  torn = 0;
  cur = f;
  run_threads(race_wide);
  if (f->kind == K_CAS) {
    u128 got;
    memcpy(&got, obj, 16);
    uint64_t want = (uint64_t)NT * iters;
    CHECK((uint64_t)got == want && (uint64_t)(got >> 64) == want, "%s: 16-byte CAS counter", f->name);
  } else CHECK(torn == 0, "%s: %ld torn values", f->name, torn);
}

/* libatomic: a counter of n bytes (every 8-byte word counts), by CAS loops through the
   generated calls and C's generic __atomic_compare_exchange. */
static const struct lxa_fn *l_load;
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
    } else if (cur->kind == K_STORE || cur->kind == K_XCHG) {
      if (t & 1) {
        uint64_t x = rnd();
        for (int k = 0; k < nw; k++) d.w[k] = x + k;
        if (cur->kind == K_STORE) ((void (*)(void *, void *))cur->fn)(obj, &d);
        else ((void (*)(void *, void *, void *))cur->fn)(obj, &d, &e);
      } else {
        ((void (*)(void *, void *))l_load->fn)(obj, &e);
        for (int k = 1; k < nw; k++)
          if (e.w[k] != e.w[0] + k) { __atomic_fetch_add(&torn, 1, __ATOMIC_RELAXED); break; }
      }
    }
  }
  return NULL;
}

static void conc_lib(const struct lxa_fn *f) {
  if (f->kind == K_LOAD) return; /* exercised by the others */
  memset(obj, 0, sizeof obj);
  for (int k = 0; k < f->size / 8; k++) ((uint64_t *)obj)[k] = k;
  torn = 0;
  cur = f;
  for (int i = 0; i < LXA_NFNS; i++)
    if (lxa_fns[i].lib && lxa_fns[i].kind == K_LOAD && lxa_fns[i].size == f->size) l_load = &lxa_fns[i];
  run_threads(race_lib);
  if (f->kind == K_CAS) {
    for (int k = 0; k < f->size / 8; k++)
      CHECK(((uint64_t *)obj)[k] == (uint64_t)NT * iters + k, "%s: libatomic counter word %d", f->name, k);
  } else CHECK(torn == 0, "%s: %ld torn values", f->name, torn);
}

/* Store buffering: x = 1; r0 = y  ||  y = 1; r1 = x. */
static const struct lxa_fn *sb_store, *sb_load, *sb_fence;
static volatile long sb_go[2];
static uint64_t sb_r[2];
static _Alignas(64) unsigned char sbx[64], sby[64];
static void *sb_thread(void *arg) {
  int t = (int)(long)arg, n = sb_store->size;
  void *mine = t ? sby : sbx, *other = t ? sbx : sby;
  for (long i = 1; i <= iters; i++) {
    while (__atomic_load_n(&sb_go[t], __ATOMIC_ACQUIRE) != i) ;
    DISPATCH(store, n, sb_store, mine, 1);
    if (sb_fence) ((void (*)(void))sb_fence->fn)();
    sb_r[t] = DISPATCH(load, n, sb_load, other) & mask(n);
    __atomic_store_n(&sb_go[t], -i, __ATOMIC_RELEASE);
  }
  return NULL;
}

static long store_buffering(const struct lxa_fn *st, const struct lxa_fn *ld, const struct lxa_fn *fe) {
  pthread_t th[2];
  long both0 = 0;
  sb_store = st; sb_load = ld; sb_fence = fe;
  sb_go[0] = sb_go[1] = 0;
  for (long t = 0; t < 2; t++) pthread_create(&th[t], NULL, sb_thread, (void *)t);
  for (long i = 1; i <= iters; i++) {
    memset(sbx, 0, 8); memset(sby, 0, 8);
    __atomic_store_n(&sb_go[0], i, __ATOMIC_RELEASE);
    __atomic_store_n(&sb_go[1], i, __ATOMIC_RELEASE);
    while (__atomic_load_n(&sb_go[0], __ATOMIC_ACQUIRE) != -i || __atomic_load_n(&sb_go[1], __ATOMIC_ACQUIRE) != -i) ;
    if (sb_r[0] == 0 && sb_r[1] == 0) both0++;
  }
  for (int t = 0; t < 2; t++) pthread_join(th[t], NULL);
  return both0;
}

static const struct lxa_fn *find(int kind, int size, int ord, int lib) {
  for (int i = 0; i < LXA_NFNS; i++)
    if (lxa_fns[i].kind == kind && lxa_fns[i].size == size && lxa_fns[i].ord == ord && lxa_fns[i].lib == lib)
      return &lxa_fns[i];
  return NULL;
}

int main(int argc, char **argv) {
  iters = argc > 1 ? atol(argv[1]) : 2000;
  if (iters % 2 == 0) iters++;
  for (int i = 0; i < LXA_NFNS; i++) {
    const struct lxa_fn *f = &lxa_fns[i];
    if (f->kind == K_FENCE) { ((void (*)(void))f->fn)(); continue; }
    if (f->lib) seq_lib(f);
    else if (f->size == 16) seq_wide(f);
    else seq_narrow(f);
  }
  w_load = find(K_LOAD, 16, 5, 0);
  for (int i = 0; i < LXA_NFNS; i++) {
    const struct lxa_fn *f = &lxa_fns[i];
    if (f->kind == K_FENCE) continue;
    if (f->lib) conc_lib(f);
    else if (f->size == 16) conc_wide(f);
    else conc_narrow(f);
  }
  /* seq_cst: forbidden outcome never seen; relaxed stores without a fence: counted only. */
  long relaxed0 = 0;
  for (int n = 1; n <= 8; n *= 2) {
    long b = store_buffering(find(K_STORE, n, 5, 0), find(K_LOAD, n, 5, 0), NULL);
    CHECK(b == 0, "store buffering with seq_cst stores (%d bytes): r0 = r1 = 0 %ld times", n, b);
    b = store_buffering(find(K_STORE, n, 0, 0), find(K_LOAD, n, 0, 0), find(K_FENCE, 0, 5, 0));
    CHECK(b == 0, "store buffering with relaxed stores and the seq_cst fence (%d bytes): %ld times", n, b);
    relaxed0 += store_buffering(find(K_STORE, n, 0, 0), find(K_LOAD, n, 0, 0), NULL);
  }
  if (failures) { printf("%d failures in %ld checks\n", failures, checks); return 1; }
  printf("ok: %d functions, %ld checks, %ld iterations per thread (relaxed store buffering showed r0 = r1 = 0 %ld times)\n",
         LXA_NFNS, checks, iters, relaxed0);
  return 0;
}
