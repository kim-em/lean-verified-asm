/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 */
/* The AArch64 atomics litmus engine (milestone 20, step 20.20a; tests/aarch64/atomics/litmus.sh).

   A litmus7-style engine: each batch runs one test at one width and configuration on one pair
   of CPUs, as rounds of K independent instances. Every instance's two locations are on cache
   lines of their own, at random lines of an arena, so nothing but the test's own accesses
   relates them. Two worker threads, each pinned to its CPU of the pair, run their kernels over
   all K instances between barriers, with no synchronisation inside a round.

   The round protocol (B is a sense-reversing barrier of seq_cst atomics):
     1. reset: the thread that stores a location zeroes it (MP: thread 0 both; SB: each its own),
        each result-producing thread fills its result array with SENTINEL, and thread 0 draws the
        round's visiting order (a permutation, checked to be one, then the stride applied);
     2. B (reset complete); thread 0 checks that every location holds 0 (all 8 bytes): a harness
        failure (exit 3) if not, so that every 1 a kernel loads is its round's own store;
     3. warm-up (warm=rd): each thread loads the locations its kernel reads with plain loads;
     4. B (start);
     5. run: each thread runs its kernel once over the visiting order, writing exactly one result
        record per instance into its own result array;
     6. B (completion): no thread writes an instance or a result after this in the round;
     7. count: thread 0 reads every result array, whose records are whole 8-byte registers; a
        SENTINEL left or a value outside {0, 1} is a harness failure (exit 3), not an outcome, as
        is a location not holding 1 (publication: every store of the round took effect); then
        each instance's outcome is tallied;
     8. B (counting complete): only now may the next round's reset begin. The last thread to
        arrive takes the batch's stop-or-error decision before it releases the other, and both
        act on that one decision.
   Each worker checks sched_getcpu() against its CPU once per round (exit 3 if moved). Every
   diagnostic that fails a batch names its claim, `[claim ID]` (docs/ASM-aarch64.md, "The claims
   and their controls").

   Tests: the generated ones (litmus_table.h's GTESTS, from a64-atomics-gen: the gated tests
   `mp.sl@baseline` ... and their mutants `mp.sl@baseline~stlr-str` ..., whose kernels are the
   matrix rows' blocks; `-list` names them), and the hand-written controls and sanity tests
   (with -DLITMUS_STANDALONE the file builds alone, with these only):
     mp_plain    writer str data; str flag           reader ldr flag; ldr data    (allowed)
     mp_wfence   writer str data; dmb ish; str flag  reader ldr flag; ldr data    (allowed)
     mp_rfence   writer str data; str flag           reader ldr flag; dmb ishld; ldr data (allowed)
     mp_rel_acq  writer str data; stlr flag          reader ldar flag; ldr data   (forbidden)
     sb_plain    t0 str x; ldr y                     t1 str y; ldr x              (allowed)
     sb_sc       t0 stlr x; ldar y                   t1 stlr y; ldar x            (forbidden)
   The flag (MP) and both locations (SB) are accessed at the batch's width (1, 2, 4 or 8 bytes);
   MP data is 8 bytes. MP outcome r0 = flag, r1 = data, relaxed (or forbidden) 1,0; SB outcome
   r0 = t0's load, r1 = t1's, relaxed (or forbidden) 0,0.

   Usage: litmus -hwcap   (prints `# hwcap atomics A lrcpc R`, AT_HWCAP's FEAT_LSE and FEAT_LRCPC)
          litmus -list    (the generated tests)
          litmus [-check] [-K n] [-order seq|shuf] [-stride s] [-warm none|rd] [-line bytes]
                 [-cpus a,b] [-n instances] [-t seconds] [-w width] [-seed s] [-label text]
                 [-delay d0:d1] TEST...
   -delay paces each thread: thread t runs d_t nops before each instance (default 0:0).
   K, -stride, -line and -delay must keep the engine's rules (litmus_rules.h, which litmus.sh
   writes from matrix.py's ENGINE_RULES, the one source the verdicts check evidence against too;
   a usage error otherwise).
   -selftest breaks one check, which must then fail the batch (exit 3): drop and range break one
   result record per round after the run (the sentinel left, or the value 0x100), perm makes the
   visiting order visit one instance twice, cpu makes each worker expect the CPU after its own,
   reset leaves one location 1 after the reset, bins swaps the arguments of count()'s tally, and
   pair, visitpair and swap pair each instance's r0 with another instance's r1: the next one's,
   the one visited at its index (res1[visit[i]]) and its neighbour's (res1[i ^ 1]), and narrow
   with the r1 at its index narrowed to 8 bits (res1[(uint8_t)i], unseen below K 257), and hist
   increments the 01 and 11 counters in each other's place while recording the right bin, sched
   runs the probe's kernels in its fixed order whatever the visiting order, stride draws the
   visiting order without its stride, visit2 pairs r0 of instance i with the r1 of
   visit[visit[i]], hist2 counts a 00 as 11 once it has seen a 11, recording the right bin,
   seedless draws the visiting orders as if the seed were 1, and stuck draws them from a stream
   that never advances (with -check, the probe sees each).
   Every kernel records, at its step j, K - j in its thread's order array at the instance it
   visits (`seq`); after every round (and in the probe) each thread's must hold K - j at visit[j]
   for every j, so that a kernel walking the instances in another order than the visiting
   order's shows (engine.order).
   Each step j of a kernel stores vals[j] (1 in a round; the probe's values passes give every
   step its own value).
   -check runs, instead of the batches, the kernel probe (`probe` below): the visiting order
   checked against known answers, then each thread's kernel alone, single-threaded, in the
   batch's scheduled order and in a fixed one, on values that tell every access apart, its
   results and its step-valued stores checked exactly, then on 0s and 1s, the bin count()
   tallies each instance in checked against the instance's own outcome and its counters against
   the pass's histogram (exit 3 if not), printing `CHECK <test> w=<w>
   cfg=K=..,order=..,stride=..,warm=..,line=..,delay=d0:d1 cpus=a,b seed=s ok`, every knob as the
   engine took it. litmus.sh runs it at the batch's own configuration and seed, and matrix.py
   litmus-check matches each echoed knob against the batch's.
   Each batch stops after whole rounds, when it has at least n instances or has run t seconds,
   and prints
     LITMUS <test> w=<w> cfg=K=..,order=..,stride=..,warm=..,line=..,delay=d0:d1 cpus=a,b seed=s n=<instances>
       rounds=<r> 00:<c> 01:<c> 10:<c> 11:<c> relaxed=<c> kind=allowed|forbidden|mutant
       budget=n:<n>,t:<t> stop=n|t elapsed=<seconds> label=<text>
   (n is rounds times K; stop says which budget ended it, n or t, and elapsed when).
   Exit status: 0 on success (outcomes are reported, never judged here), 2 on a usage error,
   3 on a harness failure. */
#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define SENTINEL 0xEEEEEEEEEEEEEEEEull   /* a result record not written (memset 0xEE) */
#define ASMV __asm__ volatile

/* ---- configuration ---- */

struct cfg {
  size_t K, n, line;
  unsigned stride, width;
  unsigned delay[2];   /* each thread's pacing: delay[t] nops before each instance */
  int shuf, warm;
  int cpu[2];
  double secs;
  uint64_t seed;
  const char *label;
  int selftest;        /* the negative controls: 1 drops a result record, 2 writes 0x100, 3 breaks the
                          visiting order, 4 expects each worker on another CPU, 5 leaves a location
                          1 after the reset, 6 bins outcomes with r0 and r1 swapped, 7, 8 and 9 pair
                          an instance's r0 with the r1 of the next instance, of the one visited at
                          its index, and of its neighbour (i ^ 1), 10 with the r1 at its index
                          narrowed to 8 bits, 11 increments the 01 and 11 counters in each
                          other's place, 12 runs the probe's kernels in its fixed order
                          whatever the visiting order, 13 drops the stride, 14 pairs r0 of i
                          with the r1 of visit[visit[i]], 15 counts a 00 as 11 once a 11
                          was seen, 16 ignores the seed for the visiting orders, and 17
                          never advances their stream */
};

/* ---- the batch state, shared by the two workers ---- */

struct batch;
typedef void (*kern_fn)(struct batch *b, int t);

/* A generated kernel's arguments (a64-atomics-gen's litmus.s; the offsets are its): the
   locations the thread stores (MP: the writer's data, the reader's flag) and the other ones, the
   visiting order, K, the result arrays (MP reader: flag, data; SB: the thread's), the delay and
   the thread's order array, and the value each step stores (vals[j] at step j: 1 in a round,
   the probe's step-distinct values in its values passes). */
struct kargs {
  unsigned char **mine, **other;
  const size_t *visit;
  size_t K;
  uint64_t *r0, *r1;
  uint64_t delay;
  size_t *seq;
  const uint64_t *vals;
};
typedef void (*gkern_fn)(const struct kargs *);

enum { ALLOWED, FORBIDDEN, MUTANT };

struct test {
  const char *name;
  int mp;             /* 1: message passing (thread 0 writes, thread 1 reads); 0: store buffering */
  int kind;           /* the relaxed outcome is ALLOWED, FORBIDDEN, or (MUTANT) its test's forbidden one */
  kern_fn kern[4];    /* the hand-written kernels, by width index (1, 2, 4, 8 bytes) */
  gkern_fn gk[4][2];  /* the generated ones, by width index and thread */
};

#ifndef LITMUS_STANDALONE
#include "litmus_table.h" /* the generated kernels (a64-atomics-gen): GTESTS */
#else
static const struct test GTESTS[] = {{0}};
#endif

struct bar { _Alignas(128) unsigned count; _Alignas(128) unsigned sense; };

struct batch {
  const struct cfg *c;
  const struct test *t;
  kern_fn k;
  unsigned char **loc0, **loc1;   /* MP: data, flag; SB: x, y */
  uint64_t *res0, *res1;          /* MP: reader's flag, data; SB: t0's load, t1's load (whole) */
  size_t *perm, *visit;
  size_t *seq[2];                 /* each thread's order record: K - j at visit[j] */
  uint64_t *vals;                 /* the value each step stores: 1 (the probe's values passes:
                                     step-distinct) */
  struct bar bar;
  int stop;
  int error;
  int quit;                       /* the round barrier's decision: stop or error, at its release */
  unsigned char *outc;            /* the probe's pairing check: count() records each instance's outcome */
  uint64_t rng;                   /* the placement's draws */
  uint64_t srng;                  /* the visiting orders' draws: a stream of their own, from the seed */
  uint64_t counts[4];
  size_t rounds, instances;
  int stopped_t;                  /* the batch stopped on its time budget, not on n */
  double elapsed;                 /* at the stop */
  struct timespec t0;
};

static int widx(unsigned w) { return w == 1 ? 0 : w == 2 ? 1 : w == 4 ? 2 : w == 8 ? 3 : -1; }

static uint64_t rnd(uint64_t *s) {
  uint64_t x = *s;
  x ^= x << 13; x ^= x >> 7; x ^= x << 17;
  return *s = x;
}

static void barrier(struct bar *b, unsigned *sense) {
  *sense = !*sense;
  if (__atomic_add_fetch(&b->count, 1, __ATOMIC_SEQ_CST) == 2) {
    __atomic_store_n(&b->count, 0, __ATOMIC_SEQ_CST);
    __atomic_store_n(&b->sense, *sense, __ATOMIC_SEQ_CST);
  } else {
    while (__atomic_load_n(&b->sense, __ATOMIC_SEQ_CST) != *sense) {}
  }
}

/* ---- the hand-written kernels ---- */

/* Pacing: d nops before an instance's accesses, so that a thread whose accesses are cheaper (the
   MP reader against a fenced writer) does not run through all K instances before the other
   starts. It lies between instances, never between a test's two accesses. */
static inline void pace(unsigned d) {
  for (unsigned k = d; k; k--) ASMV("nop");
}

#define ST1 "strb %w[v], [%[f]]\n"
#define ST2 "strh %w[v], [%[f]]\n"
#define ST4 "str %w[v], [%[f]]\n"
#define ST8 "str %x[v], [%[f]]\n"
#define STL1 "stlrb %w[v], [%[f]]\n"
#define STL2 "stlrh %w[v], [%[f]]\n"
#define STL4 "stlr %w[v], [%[f]]\n"
#define STL8 "stlr %x[v], [%[f]]\n"
#define LD1 "ldrb %w[r], [%[g]]\n"
#define LD2 "ldrh %w[r], [%[g]]\n"
#define LD4 "ldr %w[r], [%[g]]\n"
#define LD8 "ldr %x[r], [%[g]]\n"
#define LDA1 "ldarb %w[r], [%[g]]\n"
#define LDA2 "ldarh %w[r], [%[g]]\n"
#define LDA4 "ldar %w[r], [%[g]]\n"
#define LDA8 "ldar %x[r], [%[g]]\n"

/* MP writer: str data (8 bytes); MID; the flag store FST at the width. */
#define MP_W(name, MID, FST)                                                                  \
  static void name(struct batch *b) {                                                         \
    const size_t K = b->c->K;                                                                 \
    for (size_t j = 0; j < K; j++) {                                                          \
      size_t i = b->visit[j]; b->seq[0][i] = K - j; pace(b->c->delay[0]);                   \
      ASMV("str %x[v], [%[d]]\n" MID FST                                                      \
           :: [v] "r"(b->vals[j]), [d] "r"(b->loc0[i]), [f] "r"(b->loc1[i]) : "memory");      \
    }                                                                                         \
  }
/* MP reader: the flag load FLD at the width; MID; ldr data (8 bytes). */
#define MP_R(name, FLD, MID)                                                                  \
  static void name(struct batch *b) {                                                         \
    const size_t K = b->c->K;                                                                 \
    for (size_t j = 0; j < K; j++) {                                                          \
      size_t i = b->visit[j]; uint64_t r0, r1; b->seq[1][i] = K - j; pace(b->c->delay[1]);  \
      ASMV(FLD MID "ldr %x[s], [%[d]]\n"                                                      \
           : [r] "=&r"(r0), [s] "=&r"(r1) : [g] "r"(b->loc1[i]), [d] "r"(b->loc0[i]) : "memory"); \
      b->res0[i] = r0; b->res1[i] = r1;                                                       \
    }                                                                                         \
  }
/* SB thread: ST to its own location, MID, LD of the other's, into its result array. */
#define SB_T(name, ST, MID, LD)                                                               \
  static void name(struct batch *b, int t) {                                                  \
    const size_t K = b->c->K;                                                                 \
    unsigned char **mine = t ? b->loc1 : b->loc0, **other = t ? b->loc0 : b->loc1;            \
    uint64_t *res = t ? b->res1 : b->res0;                                                    \
    for (size_t j = 0; j < K; j++) {                                                          \
      size_t i = b->visit[j]; uint64_t r; b->seq[t][i] = K - j; pace(b->c->delay[t]);       \
      ASMV(ST MID LD : [r] "=&r"(r) : [v] "r"(b->vals[j]), [f] "r"(mine[i]), [g] "r"(other[i]) \
           : "memory");                                                                       \
      res[i] = r;                                                                             \
    }                                                                                         \
  }

#define MP_TEST(tname, WMID, WST, RLD, RMID)                                                  \
  MP_W(tname##_w1, WMID, WST##1) MP_W(tname##_w2, WMID, WST##2)                               \
  MP_W(tname##_w4, WMID, WST##4) MP_W(tname##_w8, WMID, WST##8)                               \
  MP_R(tname##_r1, RLD##1, RMID) MP_R(tname##_r2, RLD##2, RMID)                               \
  MP_R(tname##_r4, RLD##4, RMID) MP_R(tname##_r8, RLD##8, RMID)                               \
  static void tname##_k1(struct batch *b, int t) { if (t) tname##_r1(b); else tname##_w1(b); } \
  static void tname##_k2(struct batch *b, int t) { if (t) tname##_r2(b); else tname##_w2(b); } \
  static void tname##_k4(struct batch *b, int t) { if (t) tname##_r4(b); else tname##_w4(b); } \
  static void tname##_k8(struct batch *b, int t) { if (t) tname##_r8(b); else tname##_w8(b); }

#define SB_TEST(tname, ST, MID, LD)                                                           \
  SB_T(tname##_k1, ST##1, MID, LD##1) SB_T(tname##_k2, ST##2, MID, LD##2)                     \
  SB_T(tname##_k4, ST##4, MID, LD##4) SB_T(tname##_k8, ST##8, MID, LD##8)

MP_TEST(mp_plain, "", ST, LD, "")
MP_TEST(mp_wfence, "dmb ish\n", ST, LD, "")
MP_TEST(mp_rfence, "", ST, LD, "dmb ishld\n")
MP_TEST(mp_rel_acq, "", STL, LDA, "")
SB_TEST(sb_plain, ST, "", LD)
SB_TEST(sb_sc, STL, "", LDA)

#define KERNS(tname) { tname##_k1, tname##_k2, tname##_k4, tname##_k8 }
static const struct test TESTS[] = {
  {"mp_plain", 1, ALLOWED, KERNS(mp_plain), {{0}}},
  {"mp_wfence", 1, ALLOWED, KERNS(mp_wfence), {{0}}},
  {"mp_rfence", 1, ALLOWED, KERNS(mp_rfence), {{0}}},
  {"mp_rel_acq", 1, FORBIDDEN, KERNS(mp_rel_acq), {{0}}},
  {"sb_plain", 0, ALLOWED, KERNS(sb_plain), {{0}}},
  {"sb_sc", 0, FORBIDDEN, KERNS(sb_sc), {{0}}},
};

/* A generated kernel: its arguments for thread t, built once per batch. */
static void gkern(struct batch *b, int t);

/* ---- the round ---- */

static void gkern(struct batch *b, int t) {
  /* MP: the writer stores data (loc0), the reader's flag (loc1) is "mine" for its accesses;
     SB: each thread stores its own location. */
  struct kargs a = {.mine = t ? b->loc1 : b->loc0, .other = t ? b->loc0 : b->loc1,
                    .visit = b->visit, .K = b->c->K, .delay = b->c->delay[t], .seq = b->seq[t],
                    .vals = b->vals};
  if (b->t->mp) { if (t) { a.r0 = b->res0; a.r1 = b->res1; } }
  else a.r0 = t ? b->res1 : b->res0;
  b->t->gk[widx(b->c->width)][t](&a);
}

/* The outcome bin of an instance's results (00, 01, 10, 11: r0 r1), and the test's relaxed one
   (MP 1,0; SB 0,0): the count's and the kernel probe's. */
static int outcome(uint64_t r0, uint64_t r1) { return (int)(r0 * 2 + r1); }
static int relaxed_bin(const struct test *t) { return t->mp ? 2 : 0; }
/* Every knob of the configuration as the engine took it, `cfg=K=..,order=..,stride=..,warm=..,
   line=..,delay=d0:d1 cpus=a,b seed=s`: the batch's and the probe's records both echo it. */
static void knobs(const struct cfg *c, char *s, size_t n) {
  snprintf(s, n, "cfg=K=%zu,order=%s,stride=%u,warm=%s,line=%zu,delay=%u:%u cpus=%d,%d seed=%llu", c->K, c->shuf ? "shuf" : "seq",
           c->stride, c->warm ? "rd" : "none", c->line, c->delay[0], c->delay[1], c->cpu[0], c->cpu[1], (unsigned long long)c->seed);
}

static void fail(struct batch *b, const char *what, size_t i) {  /* [relay] the definition: every caller's WHAT is tagged */
  fprintf(stderr, "litmus: %s: %s (instance %zu)\n", b->t->name, what, i);  /* [relay] WHAT is tagged */
  __atomic_store_n(&b->error, 1, __ATOMIC_SEQ_CST);
}

#define SCHED_MUL 0xD1B54A32D192ED03ull   /* the visiting orders' stream: seed * SCHED_MUL + 1 */
static void draw_visit(struct batch *b);
static void reset(struct batch *b, int t) {
  const size_t K = b->c->K;
  /* The thread that stores a location zeroes it (all 8 bytes). */
  if (b->t->mp) {
    if (t == 0)
      for (size_t i = 0; i < K; i++) {
        *(volatile uint64_t *)b->loc0[i] = 0; *(volatile uint64_t *)b->loc1[i] = 0;
      }
  } else {
    unsigned char **mine = t ? b->loc1 : b->loc0;
    for (size_t i = 0; i < K; i++) *(volatile uint64_t *)mine[i] = 0;
  }
  /* Each thread zeroes its order record (a kernel's steps record K - j >= 1). */
  memset(b->seq[t], 0, K * sizeof *b->seq[t]);
  /* Each result-producing thread fills its own result array with the sentinel. */
  if (b->t->mp) {
    if (t == 1) { memset(b->res0, 0xEE, K * 8); memset(b->res1, 0xEE, K * 8); }
  } else {
    memset(t ? b->res1 : b->res0, 0xEE, K * 8);
  }
  if (t == 0) {
    draw_visit(b);
    if (b->c->selftest == 5) *(volatile uint64_t *)b->loc0[b->visit[0]] = 1;   /* the control: not reset */
  }
}

/* The round's visiting order, drawn by thread 0 (and by the probe's scheduled pass, which draws
   the batch's first round's, from the same seed): a permutation (shuf) or the identity (seq),
   checked to be a bijection, then the stride applied (gcd(stride, K) = 1, checked by main). */
static void draw_visit(struct batch *b) {
  const size_t K = b->c->K;
  uint64_t stuck = b->srng, *r = b->c->selftest == 17 ? &stuck : &b->srng;   /* the stuck control: never advances */
  for (size_t i = 0; i < K; i++) b->perm[i] = i;
  if (b->c->shuf)
    for (size_t i = K; i > 1; i--) {
      size_t j = rnd(r) % i, x = b->perm[i - 1];
      b->perm[i - 1] = b->perm[j]; b->perm[j] = x;
    }
  const size_t stride = b->c->selftest == 13 ? 1 : b->c->stride;   /* the stride control: dropped */
  for (size_t j = 0; j < K; j++) b->visit[j] = b->perm[(j * stride) % K];
  if (b->c->selftest == 3 && K > 1) b->visit[1] = b->visit[0];   /* the control: not a permutation */
  /* The check: every instance visited exactly once (perm[] reused as the mark array). */
  for (size_t i = 0; i < K; i++) b->perm[i] = 0;
  for (size_t j = 0; j < K; j++) {
    if (b->visit[j] >= K || b->perm[b->visit[j]]) { fail(b, "[claim engine.permutation] visiting order is not a permutation", j); break; }
    b->perm[b->visit[j]] = 1;
  }
}

static void warm(struct batch *b, int t) {
  const size_t K = b->c->K;
  uint64_t acc = 0;
  /* Each thread loads the locations its kernel reads: the MP reader the data and the flag's
     line is left to the writer; an SB thread the other's location. */
  if (b->t->mp) {
    if (t == 1) for (size_t i = 0; i < K; i++) acc += *(volatile uint64_t *)b->loc0[i];
  } else {
    unsigned char **other = t ? b->loc0 : b->loc1;
    for (size_t i = 0; i < K; i++) acc += *(volatile uint64_t *)other[i];
  }
  ASMV("" :: "r"(acc));
}

static double elapsed(const struct timespec *s) {
  struct timespec n;
  clock_gettime(CLOCK_MONOTONIC, &n);
  return (double)(n.tv_sec - s->tv_sec) + (double)(n.tv_nsec - s->tv_nsec) / 1e9;
}

/* Each thread's kernel visited visit[j] at its step j: its order record holds K - j there. */
static int order_ok(const struct batch *b, int t) {
  const size_t K = b->c->K;
  for (size_t j = 0; j < K; j++) if (b->seq[t][b->visit[j]] != K - j) return 0;
  return 1;
}

static void count(struct batch *b) {
  const size_t K = b->c->K;
  int seen11 = 0;   /* (the hist2 control's state) */
  for (size_t i = 0; i < K; i++) {
    const int st = b->c->selftest;
    uint64_t r0 = b->res0[i],
             r1 = b->res1[st == 7 ? (i + 1) % K : st == 8 ? b->visit[i] : st == 9 && (i ^ 1) < K ? i ^ 1 :
                          st == 10 ? (uint8_t)i : st == 14 ? b->visit[b->visit[i]] : i];
    if (r0 == SENTINEL || r1 == SENTINEL) { fail(b, "[claim engine.records] an instance has no result record", i); return; }
    /* The whole register, before it is read as an outcome: a load returning 0x100 is no 0. */
    if (r0 > 1 || r1 > 1) { fail(b, "[claim engine.range] a result outside {0, 1}", i); return; }
    /* Publication: every location ends the round holding 1, the value its thread stored (MP:
       the data and the flag; SB: both locations), whether or not the reader saw it. */
    if (*(volatile uint64_t *)b->loc0[i] != 1 || *(volatile uint64_t *)b->loc1[i] != 1) {
      fail(b, "[claim engine.publication] a location was not published (it does not hold 1 after the round)", i); return;
    }
    /* The tally (the bins control, -selftest bins, swaps its arguments). */
    const int bin = b->c->selftest == 6 ? outcome(r1, r0) : outcome(r0, r1);
    /* The hist control: 01 and 11 crossed; hist2: a 00 counted as 11 once a 11 was seen. */
    b->counts[b->c->selftest == 11 && (bin & 1) ? bin ^ 2 : b->c->selftest == 15 && bin == 0 && seen11 ? 3 : bin]++;
    seen11 |= bin == 3;
    /* The probe's record: the very bin the tally incremented, for each instance. */
    if (b->outc) b->outc[i] = (unsigned char)bin;
  }
  b->rounds++;
  b->instances += K;
  const double e = elapsed(&b->t0);
  if (b->instances >= b->c->n || e >= b->c->secs) { b->stop = 1; b->stopped_t = b->instances < b->c->n; b->elapsed = e; }
}

/* barrier() whose last arriver stores the batch's stop-or-error into quit before the release. */
static int round_barrier(struct batch *b, unsigned *sense) {
  struct bar *r = &b->bar;
  *sense = !*sense;
  if (__atomic_add_fetch(&r->count, 1, __ATOMIC_SEQ_CST) == 2) {
    __atomic_store_n(&b->quit, __atomic_load_n(&b->stop, __ATOMIC_SEQ_CST) || __atomic_load_n(&b->error, __ATOMIC_SEQ_CST),
                     __ATOMIC_SEQ_CST);
    __atomic_store_n(&r->count, 0, __ATOMIC_SEQ_CST);
    __atomic_store_n(&r->sense, *sense, __ATOMIC_SEQ_CST);
  } else {
    while (__atomic_load_n(&r->sense, __ATOMIC_SEQ_CST) != *sense) {}
  }
  return __atomic_load_n(&b->quit, __ATOMIC_SEQ_CST);
}

struct worker { struct batch *b; int t; };

static void *work(void *arg) {
  struct worker *w = arg;
  struct batch *b = w->b;
  int t = w->t, cpu = b->c->cpu[t];
  unsigned sense = 0;
  cpu_set_t set;
  CPU_ZERO(&set);
  CPU_SET(cpu, &set);
  if (sched_setaffinity(0, sizeof set, &set)) {
    fprintf(stderr, "litmus: [claim engine.placement] sched_setaffinity(cpu %d): %s\n", cpu, strerror(errno));
    __atomic_store_n(&b->error, 1, __ATOMIC_SEQ_CST);
  }
  for (;;) {
    /* The previous round's counting is complete. The last worker to arrive decides, before it
       releases the other, whether the batch is over, and both read that one decision: a worker
       reading stop and error itself could see a failure its partner records after the barrier
       (the placement and permutation checks below) and leave alone, and the partner would wait
       at the next barrier forever. */
    if (round_barrier(b, &sense)) break;
    if (sched_getcpu() != cpu + (b->c->selftest == 4)) fail(b, "[claim engine.placement] a worker is not on its CPU", (size_t)cpu);
    reset(b, t);
    barrier(&b->bar, &sense);            /* reset complete */
    /* Before the workers are released: every location holds 0 (all 8 bytes), so that a 1 a
       kernel loads is its round's store. */
    if (t == 0)
      for (size_t i = 0; i < b->c->K; i++)
        if (*(volatile uint64_t *)b->loc0[i] || *(volatile uint64_t *)b->loc1[i]) {
          fail(b, "[claim engine.reset] a location does not hold 0 before the round's kernels run", i); break;
        }
    if (b->c->warm) warm(b, t);
    barrier(&b->bar, &sense);            /* start */
    if (b->k) b->k(b, t); else gkern(b, t);
    if ((b->c->selftest == 1 || b->c->selftest == 2) && t == 1) b->res1[b->visit[0]] = b->c->selftest == 1 ? SENTINEL : 0x100;
    barrier(&b->bar, &sense);            /* completion */
    if (t == 0) {
      if (!order_ok(b, 0) || !order_ok(b, 1))
        fail(b, "[claim engine.order] a kernel did not visit the instances in the visiting order (its order record)", 0);
      else count(b);
    }
  }
  return 0;
}

/* ---- the arena ---- */

/* 2K locations, each on a line of its own, at random distinct lines among 4K lines. */
static int place(struct batch *b) {
  const size_t K = b->c->K, line = b->c->line, nlines = 4 * K;
  size_t bytes = nlines * line;
  unsigned char *arena = mmap(0, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (arena == MAP_FAILED) return -1;
  size_t *ix = malloc(nlines * sizeof *ix);
  if (!ix) return -1;
  for (size_t i = 0; i < nlines; i++) ix[i] = i;
  for (size_t i = nlines; i > 1; i--) {
    size_t j = rnd(&b->rng) % i, x = ix[i - 1];
    ix[i - 1] = ix[j]; ix[j] = x;
  }
  for (size_t i = 0; i < K; i++) {
    b->loc0[i] = arena + ix[2 * i] * line;
    b->loc1[i] = arena + ix[2 * i + 1] * line;
  }
  free(ix);
  return 0;
}

static void *alloc_lines(size_t bytes) {
  void *p = 0;
  if (posix_memalign(&p, 4096, bytes ? bytes : 1)) return 0;
  return p;
}

static struct batch *new_batch(const struct cfg *c, const struct test *t) {
  struct batch *b = alloc_lines(sizeof *b);
  if (!b) return 0;
  memset(b, 0, sizeof *b);
  const int wi = widx(c->width);
  if (wi < 0) return 0;   /* main checks the width */
  b->c = c; b->t = t; b->k = t->kern[wi];
  if (!b->k && !t->gk[wi][0]) { fprintf(stderr, "litmus: [harness] %s has no kernel\n", t->name); return 0; }
  b->rng = c->seed * 0x9E3779B97F4A7C15ull + 1;
  b->srng = (c->selftest == 16 ? 1 : c->seed) * SCHED_MUL + 1;   /* the seedless control: the seed ignored */
  b->loc0 = malloc(c->K * sizeof *b->loc0); b->loc1 = malloc(c->K * sizeof *b->loc1);
  b->res0 = alloc_lines(8 * c->K + 4096); b->res1 = alloc_lines(8 * c->K + 4096);
  b->perm = malloc(c->K * sizeof *b->perm); b->visit = malloc(c->K * sizeof *b->visit);
  b->seq[0] = calloc(c->K, sizeof *b->seq[0]); b->seq[1] = calloc(c->K, sizeof *b->seq[1]);
  b->vals = malloc(c->K * sizeof *b->vals);
  if (!b->loc0 || !b->loc1 || !b->res0 || !b->res1 || !b->perm || !b->visit || !b->seq[0] || !b->seq[1] || !b->vals || place(b)) {
    fprintf(stderr, "litmus: [harness] out of memory\n");
    return 0;
  }
  for (size_t j = 0; j < c->K; j++) b->vals[j] = 1;
  return b;
}

static int run_batch(const struct cfg *c, const struct test *t) {
  struct batch *b = new_batch(c, t);
  if (!b) return 3;
  clock_gettime(CLOCK_MONOTONIC, &b->t0);
  pthread_t th[2];
  struct worker w[2] = {{b, 0}, {b, 1}};
  for (int i = 0; i < 2; i++)
    if (pthread_create(&th[i], 0, work, &w[i])) { fprintf(stderr, "litmus: [harness] pthread_create\n"); return 3; }
  for (int i = 0; i < 2; i++) pthread_join(th[i], 0);
  if (b->error) return 3;
  const uint64_t relaxed = b->counts[relaxed_bin(t)];
  char k[160];
  knobs(c, k, sizeof k);
  printf("LITMUS %s w=%u %s n=%zu rounds=%zu "
         "00:%llu 01:%llu 10:%llu 11:%llu relaxed=%llu kind=%s budget=n:%zu,t:%g stop=%s elapsed=%.3f label=%s\n",
         t->name, c->width, k, b->instances, b->rounds,
         (unsigned long long)b->counts[0], (unsigned long long)b->counts[1],
         (unsigned long long)b->counts[2], (unsigned long long)b->counts[3],
         (unsigned long long)relaxed, t->kind == FORBIDDEN ? "forbidden" : t->kind == MUTANT ? "mutant" : "allowed",
         c->n, c->secs, b->stopped_t ? "t" : "n", b->elapsed, c->label);
  fflush(stdout);
  return 0;
}

/* ---- the kernel probe (-check) ---- */

/* Each thread's kernel run alone, single-threaded, at the batch's configuration and seed (so
   its locations are the batch's, placed by the same draws), and every quantity the engine
   derives checked against a known answer computed apart from it.
   The schedule: draw_visit() on K 10, seq, stride 3 must give 0 3 6 9 2 5 8 1 4 7; and the
   batch's first two rounds' orders, drawn from the visiting orders' own stream as the rounds
   draw them, must be the ones computed here from the requested seed itself (the stream started
   from it, its two shuffles redone, then the stride applied by repeated addition, not
   multiplication), so that an engine ignoring the seed, or a stream that never advances, shows.
   Then, in each of two visiting orders, the batch's scheduled one and a fixed one that is
   neither the identity nor its reverse nor a rotation of either (0, then K - 1 down to 1), so
   that a kernel walking the instances in its own order, or a tally that composes the order with
   itself (the fixed order is its own inverse), shows:
   The values passes (vpass()): the locations hold values that tell every access apart: the
   bytes above the width JUNK (a store or load of the wrong width shows), and every loaded value
   nonzero in each byte of its width, its bytes distinct, and different for every instance and
   location (a narrowed or widened load, a byte moved, a result in the wrong slot or of the
   wrong location shows). Each step j stores vals[j], its own value: digit p of j in base
   2^(8w - 1), over as many passes p as K needs, so that every step's value differs from every
   other's and from JUNK's at the width. The results must be exactly the values loaded
   (zero-extended at the width; MP data 8 bytes), the loaded locations unchanged, the location
   of the instance visit[j] exactly vals[j] at the width after the run (so a store to another
   instance than the step's shows, whatever the order record says), and each thread's order
   record the visiting order's. The access pass (apass()): each reading thread's read locations
   aliased to its own order record, so that a load at the step's instance returns K - j and a
   load elsewhere does not, whatever index the kernel records at.
   The tally passes (bpass()): each instance loads 0 or 1 (MP flag and data; SB each thread's
   load) by an assignment of outcomes, the kernels run, their records are checked, and count(),
   the tally of the real rounds, tallies them (every location set to 1, as a round publishes it),
   recording for each instance the very bin index it incremented, which must be the instance's
   assigned outcome; and its four counters must be the assignment's histogram, counted here.
   The assignments: four uniform ones (every instance 00, 01, 10 or 11: each counter's
   signature over them is its own at every K), pairing pass p (for each p with 2^p < K: instance
   i's outcome 11 if bit p of i is set, else 00: over the passes each instance's outcomes spell
   its own index, so count() pairing r0 or r1 of instance i with any other instance's result
   fails some pass, whatever the pairing), and a mixed one (random outcomes, all four). The
   relaxed bin must be the test's relaxed outcome's. */
#define JUNK 0xA5C3A5C3A5C3A5C3ull
static uint64_t pval(uint64_t *s, unsigned w) {
  const uint64_t x = rnd(s);
  uint64_t v = 0;
  for (unsigned k = 0; k < w; k++) v |= (uint64_t)(1 + (x + 37 * k) % 255) << (8 * k);
  return v;
}
static const uint64_t BIT_R0[4] = {0, 0, 1, 1}, BIT_R1[4] = {0, 1, 0, 1};
#define LD(p) (*(volatile uint64_t *)(p))
/* One tally pass with assignment ASG (MP the reader alone; SB thread 0 and then thread
   1, each with its own location JUNK and the other's holding its assigned load): the records
   checked, then count() over them, each instance's tallied bin checked against ASG, and its four
   counters against ASG's histogram. Returns 0, or 1 with WHY set. */
static int bpass(struct batch *b, const struct test *t, const int *asg, uint64_t hi, unsigned char *outc,
                 const char *order, char *why, size_t n) {
  const size_t K = b->c->K;
  memset(b->res0, 0xEE, K * 8); memset(b->res1, 0xEE, K * 8);
  for (size_t j = 0; j < K; j++) b->vals[j] = 1;
  for (int th = t->mp; th < 2; th++) {
    for (size_t i = 0; i < K; i++) {
      const int o = asg[i];
      if (t->mp) { LD(b->loc0[i]) = BIT_R1[o]; LD(b->loc1[i]) = hi | BIT_R0[o]; }
      else if (th == 0) { LD(b->loc0[i]) = JUNK; LD(b->loc1[i]) = hi | BIT_R0[o]; }
      else { LD(b->loc1[i]) = JUNK; LD(b->loc0[i]) = hi | BIT_R1[o]; }
    }
    if (b->k) b->k(b, th); else gkern(b, th);
  }
  for (size_t i = 0; i < K; i++) {
    const int o = asg[i];
    if (b->res0[i] != BIT_R0[o] || b->res1[i] != BIT_R1[o]) {
      snprintf(why, n, "%s order: [claim engine.kernels] the bins pass recorded %#llx,%#llx (want %llu,%llu), instance %zu", order,
               (unsigned long long)b->res0[i], (unsigned long long)b->res1[i], (unsigned long long)BIT_R0[o],
               (unsigned long long)BIT_R1[o], i);
      return 1;
    }
  }
  for (size_t i = 0; i < K; i++) { LD(b->loc0[i]) = 1; LD(b->loc1[i]) = 1; }
  memset(b->counts, 0, sizeof b->counts);
  memset(outc, 0xFF, K);
  b->instances = b->rounds = 0;
  clock_gettime(CLOCK_MONOTONIC, &b->t0);
  b->outc = outc;
  count(b);
  b->outc = 0;
  if (b->error) { snprintf(why, n, "[relay] count() refused the bins pass's records (above)"); return 1; }
  uint64_t want[4] = {0, 0, 0, 0};
  for (size_t i = 0; i < K; i++) {
    want[asg[i]]++;
    if (outc[i] != asg[i]) {
      snprintf(why, n, "%s order: [claim engine.bins] count() tallied instance %zu in bin %d%d, but its own results are %d%d", order, i,
               outc[i] >> 1, outc[i] & 1, asg[i] >> 1, asg[i] & 1);
      return 1;
    }
  }
  for (int k = 0; k < 4; k++)
    if (b->counts[k] != want[k]) {
      snprintf(why, n, "%s order: [claim engine.histogram] the counter %d%d holds %llu, but the pass's outcomes give %llu", order,
               k >> 1, k & 1, (unsigned long long)b->counts[k], (unsigned long long)want[k]);
      return 1;
    }
  return 0;
}
/* One values pass in the visiting order b->visit (set by the caller), its stores' values digit P
   of their steps (D bits a digit); WHY set on a failure. The sched control (-selftest sched)
   gives the kernels FIXED, the fixed order, whatever b->visit is, as a kernel that walks the
   probe's fixed order would. */
static void vpass(struct batch *b, const struct test *t, const uint64_t *v0, const uint64_t *v1, uint64_t hi,
                  size_t *fixed, unsigned p, unsigned d, const char *order, char *why, size_t n) {
  const size_t K = b->c->K;
#define VFAIL(...) do { if (!why[0]) { int k_ = snprintf(why, n, "%s order: ", order); snprintf(why + k_, n - (size_t)k_, __VA_ARGS__); } } while (0)  /* [relay] each caller names its claim */
  for (size_t j = 0; j < K; j++) b->vals[j] = p * d < 64 ? (j >> (p * d)) & ((1ull << d) - 1) : 0;
  for (int th = 0; th < 2 && !why[0]; th++) {
    for (size_t i = 0; i < K; i++) {
      if (t->mp) {
        if (th == 0) { LD(b->loc0[i]) = JUNK; LD(b->loc1[i]) = JUNK; }   /* the writer stores both */
        else { LD(b->loc0[i]) = v0[i]; LD(b->loc1[i]) = hi | v1[i]; }    /* the reader loads both */
      } else {
        LD(th ? b->loc1[i] : b->loc0[i]) = JUNK;                         /* its own: stored */
        LD(th ? b->loc0[i] : b->loc1[i]) = hi | (th ? v0[i] : v1[i]);    /* the other: loaded */
      }
    }
    memset(b->res0, 0xEE, K * 8); memset(b->res1, 0xEE, K * 8);
    memset(b->seq[th], 0, K * sizeof *b->seq[th]);
    size_t *keep = b->visit;
    if (b->c->selftest == 12) b->visit = fixed;
    if (b->k) b->k(b, th); else gkern(b, th);
    b->visit = keep;
    if (!order_ok(b, th)) VFAIL("[claim engine.order] thread %d did not visit the instances in the visiting order", th);
    for (size_t j = 0; j < K && !why[0]; j++) {
      const size_t i = b->visit[j];
      const uint64_t s = b->vals[j];
      if (t->mp && th == 0) {
        if (LD(b->loc0[i]) != s || LD(b->loc1[i]) != (hi | s))
          VFAIL("[claim engine.kernels] at step %zu the writer left data %#llx and flag %#llx at instance %zu (want %#llx and %#llx)", j,
                (unsigned long long)LD(b->loc0[i]), (unsigned long long)LD(b->loc1[i]), i, (unsigned long long)s, (unsigned long long)(hi | s));
      } else if (t->mp) {
        if (b->res0[i] != v1[i] || b->res1[i] != v0[i] || LD(b->loc0[i]) != v0[i] || LD(b->loc1[i]) != (hi | v1[i]))
          VFAIL("[claim engine.kernels] the reader recorded flag %#llx and data %#llx (want %#llx and %#llx), instance %zu",
                (unsigned long long)b->res0[i], (unsigned long long)b->res1[i], (unsigned long long)v1[i], (unsigned long long)v0[i], i);
      } else {
        const uint64_t want = th ? v0[i] : v1[i];
        const uint64_t r = th ? b->res1[i] : b->res0[i], own = LD(th ? b->loc1[i] : b->loc0[i]), other = LD(th ? b->loc0[i] : b->loc1[i]);
        if (r != want || own != (hi | s) || other != (hi | want))
          VFAIL("[claim engine.kernels] at step %zu thread %d recorded %#llx (want %#llx) and left its location %#llx (want %#llx), instance %zu",
                j, th, (unsigned long long)r, (unsigned long long)want, (unsigned long long)own, (unsigned long long)(hi | s), i);
      }
    }
  }
#undef VFAIL
}
/* The access pass in the visiting order b->visit: each reading thread's read locations (the MP
   reader's flag and data, an SB thread's other location) aliased to its own order record, which
   its kernel writes, K - j at visit[j], at step j before the accesses: a kernel that loads at its
   step's instance reads K - j (at the width), and one that loads elsewhere, whatever index it
   records its result or order at, reads another step's value or 0. WHY set on a failure. */
static void apass(struct batch *b, const struct test *t, uint64_t m, const char *order, char *why, size_t n) {
  const size_t K = b->c->K;
  unsigned char **l0 = b->loc0, **l1 = b->loc1, **a0 = malloc(K * sizeof *a0), **a1 = malloc(K * sizeof *a1);
  if (!a0 || !a1) { fprintf(stderr, "litmus: [harness] out of memory\n"); exit(3); }
  for (size_t j = 0; j < K; j++) b->vals[j] = 1;
  for (int th = t->mp; th < 2 && !why[0]; th++) {
    for (size_t i = 0; i < K; i++) {
      a0[i] = l0[i]; a1[i] = l1[i];
      unsigned char *rec = (unsigned char *)&b->seq[th][i];
      if (t->mp) a0[i] = a1[i] = rec;
      else if (th) a0[i] = rec;
      else a1[i] = rec;
    }
    memset(b->res0, 0xEE, K * 8); memset(b->res1, 0xEE, K * 8);
    memset(b->seq[th], 0, K * sizeof *b->seq[th]);
    b->loc0 = a0; b->loc1 = a1;
    if (b->k) b->k(b, th); else gkern(b, th);
    b->loc0 = l0; b->loc1 = l1;
    for (size_t j = 0; j < K && !why[0]; j++) {
      const size_t i = b->visit[j];
      const uint64_t want = K - j, r0 = t->mp ? b->res0[i] : th ? b->res1[i] : b->res0[i];
      if (r0 != (want & m) || (t->mp && b->res1[i] != want))
        snprintf(why, n, "%s order: [claim engine.order] at step %zu thread %d loaded %#llx at instance %zu, not its step's %#llx: it read another instance's location",
                 order, j, th, (unsigned long long)r0, i, (unsigned long long)(want & m));
    }
  }
  free(a0); free(a1);
}
/* The schedule's known answers (above); WHY set on a failure. */
static void schedule_check(struct batch *b, const struct test *t, size_t *first, char *why, size_t n) {
  static const size_t kat[10] = {0, 3, 6, 9, 2, 5, 8, 1, 4, 7};
  struct cfg kc = *b->c;
  kc.K = 10; kc.shuf = 0; kc.stride = 3;
  size_t kp[10], kv[10];
  struct batch kb;
  memset(&kb, 0, sizeof kb);
  kb.c = &kc; kb.t = t; kb.perm = kp; kb.visit = kv;
  draw_visit(&kb);
  for (size_t j = 0; j < 10 && !why[0]; j++)
    if (kb.error || kv[j] != kat[j])
      snprintf(why, n, "[claim engine.schedule] K 10, seq, stride 3: step %zu visits %zu, not %zu", j, kv[j], kat[j]);
  const size_t K = b->c->K;
  size_t *e = malloc(K * sizeof *e);
  if (!e) { fprintf(stderr, "litmus: [harness] out of memory\n"); exit(3); }
  /* The reference's draws from the requested seed itself (not the engine's state). */
  uint64_t r = b->c->seed * SCHED_MUL + 1;
  for (size_t i = 0; i < K; i++) e[i] = i;
  for (int d = 0; d < 2 && !why[0]; d++) {
    draw_visit(b);
    if (d == 0) memcpy(first, b->visit, K * sizeof *first);
    if (b->c->shuf)
      for (size_t i = K; i > 1; i--) {
        const size_t j = rnd(&r) % i, x = e[i - 1];
        e[i - 1] = e[j]; e[j] = x;
      }
    for (size_t j = 0, pos = 0; j < K && !why[0]; j++, pos = (pos + b->c->stride) % K)
      if (b->visit[j] != e[pos])
        snprintf(why, n, "[claim engine.schedule] draw %d's step %zu visits %zu, not %zu (seed %llu's shuffle, then stride %u)", d + 1, j,
                 b->visit[j], e[pos], (unsigned long long)b->c->seed, b->c->stride);
    /* The next draw shuffles the order this one left (as perm is refilled from the identity,
       so is the reference). */
    for (size_t i = 0; i < K; i++) e[i] = i;
  }
  free(e);
}
static int probe(const struct cfg *c, const struct test *t) {
  struct batch *b = new_batch(c, t);
  if (!b) return 3;
  const size_t K = c->K;
  const uint64_t m = c->width == 8 ? ~0ull : (1ull << (8 * c->width)) - 1, hi = JUNK & ~m;
  char why[240] = "";
  uint64_t s = c->seed * 0x2545F4914F6CDD1Dull + 7;
  uint64_t *v0 = malloc(K * sizeof *v0), *v1 = malloc(K * sizeof *v1);
  int *asg = malloc(K * sizeof *asg);
  unsigned char *outc = malloc(K);
  size_t *fixed = malloc(K * sizeof *fixed), *sched = malloc(K * sizeof *sched), *visit = b->visit;
  if (!v0 || !v1 || !asg || !outc || !fixed || !sched) { fprintf(stderr, "litmus: [harness] out of memory\n"); return 3; }
#define PFAIL(...) do { if (!why[0]) snprintf(why, sizeof why, __VA_ARGS__); } while (0)  /* [relay] each caller names its claim */
  /* The values. MP: v1 the flag's (at the width), v0 the data's (8 bytes); SB: v0 thread 1's
     load (of x, loc0), v1 thread 0's (of y, loc1). */
  for (size_t i = 0; i < K; i++) {
    v0[i] = pval(&s, t->mp ? 8 : c->width);
    do v1[i] = pval(&s, c->width); while ((v1[i] & m) == (v0[i] & m));
  }
  /* The schedule, drawn from the batch's seed right after the placement, as the batch's first
     round draws it, checked; then each order's passes. */
  schedule_check(b, t, sched, why, sizeof why);
  if (b->error) PFAIL("[relay] the scheduled visiting order (above)");
  for (size_t j = 0; j < K; j++) fixed[j] = (K - j) % K;
  const unsigned d = 8 * c->width - 1 < 63 ? 8 * c->width - 1 : 63;   /* a step value's digit bits */
  unsigned bits = 0;
  while (((size_t)1 << bits) < K) bits++;
  const unsigned digits = bits ? (bits + d - 1) / d : 1;
  for (int o = 0; o < 2 && !why[0]; o++) {
    const char *name = o ? "the fixed" : "the scheduled";
    memcpy(visit, o ? fixed : sched, K * sizeof *visit);
    for (unsigned p = 0; p < digits; p++) vpass(b, t, v0, v1, hi, fixed, p, d, name, why, sizeof why);
    if (!why[0]) apass(b, t, m, name, why, sizeof why);
    for (int u = 0; u < 4 && !why[0]; u++) {
      for (size_t i = 0; i < K; i++) asg[i] = u;
      bpass(b, t, asg, hi, outc, name, why, sizeof why);
    }
    for (unsigned p = 0; !why[0] && ((size_t)1 << p) < K; p++) {
      for (size_t i = 0; i < K; i++) asg[i] = (i >> p) & 1 ? 3 : 0;
      bpass(b, t, asg, hi, outc, name, why, sizeof why);
    }
    for (size_t i = 0; i < K; i++) asg[i] = (int)(rnd(&s) % 4);
    if (!why[0]) bpass(b, t, asg, hi, outc, name, why, sizeof why);
  }
  for (size_t j = 0; j < K; j++) b->vals[j] = 1;
  free(asg); free(outc); free(fixed); free(sched);
  const int rx = t->mp ? 2 : 0;   /* the relaxed outcome, written out: MP 1,0; SB 0,0 */
  if (!why[0] && relaxed_bin(t) != rx) PFAIL("[claim engine.bins] the relaxed bin is %d, not %d", relaxed_bin(t), rx);
  free(v0); free(v1);
  if (why[0]) { fprintf(stderr, "litmus: %s w=%u: %s\n", t->name, c->width, why); return 3; }  /* [relay] tagged */
  char k[160];
  knobs(c, k, sizeof k);
  printf("CHECK %s w=%u %s ok\n", t->name, c->width, k);
  return 0;
}

static unsigned long long gcd(unsigned long long a, unsigned long long b) {
  while (b) { unsigned long long r = a % b; a = b; b = r; }
  return a;
}
/* The engine's rules for a configuration (K, stride, line, delay), from matrix.py's ENGINE_RULES
   (litmus.sh writes the header with `matrix.py litmus-rules-h`): the one source of them, which
   the verdicts check every plan and result against too. */
#include "litmus_rules.h"
/* A decimal number, all of V (digits only, at most 19 of them). */
static int num(const char *v, unsigned long long *x) {
  size_t n = strlen(v);
  if (n == 0 || n > 19 || strspn(v, "0123456789") != n) return 0;
  *x = strtoull(v, 0, 10);
  return 1;
}
/* Two decimal numbers, all of V, separated by SEP. */
static int pair(const char *v, char sep, unsigned long long *x, unsigned long long *y) {
  char a[24], b[24];
  const char *at = strchr(v, sep);
  if (!at || (size_t)(at - v) >= sizeof a || strlen(at + 1) >= sizeof b) return 0;
  memcpy(a, v, (size_t)(at - v)); a[at - v] = 0; strcpy(b, at + 1);
  return num(a, x) && num(b, y);
}

static int usage(void) {
  fprintf(stderr, "[harness] usage: litmus [-check] [-K n] [-order seq|shuf] [-stride s] [-warm none|rd] [-line bytes]\n"
                  "              [-cpus a,b] [-n instances] [-t seconds] [-w 1|2|4|8] [-seed s]\n"
                  "              [-label text] [-delay d0:d1] [-selftest drop|range|perm|cpu|reset|bins|pair|visitpair|swap|narrow|hist|sched|stride|visit2|hist2|seedless|stuck] TEST...\n");
  return 2;
}

int main(int argc, char **argv) {
  struct cfg c = {.K = 256, .n = 1000000, .line = 64, .stride = 1, .width = 8, .shuf = 1,
                  .warm = 1, .cpu = {0, 1}, .secs = 1.0, .seed = 1, .label = "-"};
  int i = 1, check = 0;
  unsigned long long K = c.K, stride = c.stride, line = c.line, d0 = 0, d1 = 0, cpu0 = 0, cpu1 = 1;
  if (argc == 2 && !strcmp(argv[1], "-hwcap")) {
    unsigned long h = getauxval(AT_HWCAP);
    printf("# hwcap atomics %d lrcpc %d\n", !!(h & (1ul << 8)), !!(h & (1ul << 15)));
    return 0;
  }
  if (argc == 2 && !strcmp(argv[1], "-list")) {
    for (size_t k = 0; k < sizeof GTESTS / sizeof GTESTS[0]; k++) if (GTESTS[k].name) printf("%s\n", GTESTS[k].name);
    return 0;
  }
  for (; i < argc && argv[i][0] == '-'; i += 2) {
    const char *o = argv[i], *v = i + 1 < argc ? argv[i + 1] : 0;
    if (!strcmp(o, "-check")) { check = 1; i--; continue; }
    if (!v) return usage();
    if (!strcmp(o, "-K")) { if (!num(v, &K)) return usage(); }
    else if (!strcmp(o, "-order")) {
      if (!strcmp(v, "seq")) c.shuf = 0; else if (!strcmp(v, "shuf")) c.shuf = 1; else return usage();
    } else if (!strcmp(o, "-stride")) { if (!num(v, &stride)) return usage(); }
    else if (!strcmp(o, "-warm")) {
      if (!strcmp(v, "none")) c.warm = 0; else if (!strcmp(v, "rd")) c.warm = 1; else return usage();
    } else if (!strcmp(o, "-line")) { if (!num(v, &line)) return usage(); }
    else if (!strcmp(o, "-cpus")) { if (!pair(v, ',', &cpu0, &cpu1)) return usage(); }
    else if (!strcmp(o, "-n")) c.n = strtoul(v, 0, 10);
    else if (!strcmp(o, "-t")) c.secs = atof(v);
    else if (!strcmp(o, "-w")) c.width = (unsigned)strtoul(v, 0, 10);
    else if (!strcmp(o, "-seed")) { unsigned long long x; if (!num(v, &x)) return usage(); c.seed = x; }
    else if (!strcmp(o, "-label")) c.label = v;
    else if (!strcmp(o, "-selftest")) {
      if (!strcmp(v, "drop")) c.selftest = 1; else if (!strcmp(v, "range")) c.selftest = 2;
      else if (!strcmp(v, "perm")) c.selftest = 3; else if (!strcmp(v, "cpu")) c.selftest = 4;
      else if (!strcmp(v, "reset")) c.selftest = 5; else if (!strcmp(v, "bins")) c.selftest = 6;
      else if (!strcmp(v, "pair")) c.selftest = 7;
      else if (!strcmp(v, "visitpair")) c.selftest = 8;
      else if (!strcmp(v, "swap")) c.selftest = 9;
      else if (!strcmp(v, "narrow")) c.selftest = 10;
      else if (!strcmp(v, "hist")) c.selftest = 11;
      else if (!strcmp(v, "sched")) c.selftest = 12;
      else if (!strcmp(v, "stride")) c.selftest = 13;
      else if (!strcmp(v, "visit2")) c.selftest = 14;
      else if (!strcmp(v, "hist2")) c.selftest = 15;
      else if (!strcmp(v, "seedless")) c.selftest = 16;
      else if (!strcmp(v, "stuck")) c.selftest = 17;
      else return usage();
    }
    else if (!strcmp(o, "-delay")) { if (!pair(v, ':', &d0, &d1)) return usage(); }
    else return usage();
  }
  const char *rule = litmus_rule_broken(K, stride, line, d0, d1, cpu0, cpu1);
  if (rule) { fprintf(stderr, "litmus: [harness] the configuration breaks the engine rule %s\n", rule); return usage(); }
  c.K = (size_t)K; c.stride = (unsigned)stride; c.line = (size_t)line; c.delay[0] = (unsigned)d0; c.delay[1] = (unsigned)d1;
  c.cpu[0] = (int)cpu0; c.cpu[1] = (int)cpu1;
  if (i >= argc || widx(c.width) < 0) return usage();
  cpu_set_t avail;
  if (sched_getaffinity(0, sizeof avail, &avail) ||
      !CPU_ISSET(c.cpu[0], &avail) || !CPU_ISSET(c.cpu[1], &avail)) {
    fprintf(stderr, "litmus: [harness] CPUs %d and %d are not both available\n", c.cpu[0], c.cpu[1]);
    return 2;
  }
  for (; i < argc; i++) {
    const struct test *t = 0;
    for (size_t k = 0; k < sizeof TESTS / sizeof TESTS[0]; k++)
      if (!strcmp(TESTS[k].name, argv[i])) t = &TESTS[k];
    for (size_t k = 0; k < sizeof GTESTS / sizeof GTESTS[0]; k++)
      if (GTESTS[k].name && !strcmp(GTESTS[k].name, argv[i])) t = &GTESTS[k];
    if (!t) { fprintf(stderr, "litmus: [harness] unknown test %s\n", argv[i]); return 2; }
    int r = check ? probe(&c, t) : run_batch(&c, t);
    if (r) return r;
  }
  return 0;
}
