/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 */
/* The ordering gate's engine (milestone 20, step 20.20a; tests/aarch64/atomics/litmus.sh, which
   states the gate's roster, acceptance criterion, timeouts, trusted base and stopping rule).
   Compiled with litmus.sh's litmus_table.h (TESTS: each test's name, kind and the two kernels
   that a64-atomics-gen writes to litmus.s) and linked with litmus.s.

     litmus [-n N] [-t SECONDS] [-delay D0:D1] TEST...

   First the known answers (`known` below) for every TEST, then each TEST's batch: rounds of
   K = 4096 instances on a fixed CPU pair (the first two CPUs of the affinity mask), until N
   instances (a multiple of K) or SECONDS seconds, whichever comes first; a batch that ends at
   or after SECONDS is not evidence, even with N instances. Each batch prints
     LITMUS TEST n=INSTANCES 00:C 01:C 10:C 11:C cpus=A,B
   counting each instance's outcome r0 r1: MP r0 the flag, r1 the data (forbidden 1 0); SB r0
   thread 0's load, r1 thread 1's (forbidden 0 0). Outcomes are reported, never judged here.

   An instance's two locations lie on 64-byte lines of their own, at random distinct lines of an
   arena of 4K lines. Each step j of a kernel visits instance visit[j], records K - j there in its
   thread's order record, runs D_t pacing nops, then the instance's accesses, storing vals[j]
   (1 in a round). The visiting order of a round is a fresh shuffle (seeded), then stride 31.
   The round protocol (B: a barrier of seq_cst atomics):
     1. reset: the thread that stores a location zeroes it (MP: thread 0 both; SB: each its own),
        each result-producing thread fills its result array with a sentinel, and thread 0 draws
        the visiting order; B; thread 0 checks that every location holds 0;
     2. warm-up: each thread loads the locations its kernel reads; B;
     3. run: each thread runs its kernel over all K instances; B;
     4. count: thread 0 tallies every instance's two whole records (a record missing or outside
        {0, 1} is not evidence), after checking that every location holds 1 (published); then
        the last thread at the next round's B decides, for both, whether the batch is over.
   Each worker checks every round that it runs on its CPU.

   Exit status: 0; 4 a known-answer pass failed (`FAIL TEST: known-answer pass P: ...`); 3 a
   batch is not evidence (`NOT EVIDENCE TEST: ...`: a round's records, or the deadline; the
   other batches still run); 2 a usage or harness error. */
#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

#define KB 4096  /* a batch round's instances */
#define KK 64    /* the known answers' */
#define STRIDE 31
#define LINE 64
#define SENTINEL 0xEEEEEEEEEEEEEEEEull
#define LD(p) (*(volatile uint64_t *)(p))

/* A kernel's arguments, at litmus.s's offsets (tests/A64AtomicsGen.lean, `kernel`): the
   locations the thread stores (MP: the writer's data, the reader's flag) and the other ones, the
   visiting order, K, the result arrays (MP reader: flag, data; SB: the thread's), the pacing, the
   thread's order record and the values its steps store. */
struct kargs {
  unsigned char **mine, **other;
  const size_t *visit;
  size_t K;
  uint64_t *r0, *r1;
  uint64_t delay;
  size_t *seq;
  const uint64_t *vals;
};
_Static_assert(offsetof(struct kargs, delay) == 48 && offsetof(struct kargs, seq) == 56 &&
               offsetof(struct kargs, vals) == 64, "litmus.s's layout");
typedef void kern(const struct kargs *);
struct test { const char *name; int mp; kern *k[2]; };  /* k[0] the writer or SB thread, k[1] the reader */
#include "litmus_table.h"
#define NTESTS (sizeof TESTS / sizeof TESTS[0])

struct bar { _Alignas(128) unsigned count; _Alignas(128) unsigned sense; };
struct batch {
  const struct test *t;
  size_t K, n;
  double secs;
  unsigned delay[2];
  int cpu[2];
  unsigned char **loc0, **loc1;  /* MP: data, flag; SB: thread 0's location, thread 1's */
  uint64_t *res0, *res1;         /* MP: the reader's flag and data; SB: thread 0's load, thread 1's */
  size_t *perm, *visit, *seq[2];
  uint64_t *vals, rng, srng, counts[4];
  size_t instances;
  double elapsed;  /* at the last round's count */
  struct bar bar;
  int error, stop, quit;
  struct timespec t0;
};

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
  } else
    while (__atomic_load_n(&b->sense, __ATOMIC_SEQ_CST) != *sense) {}
}

/* barrier() whose last arriver decides, before the release, whether the batch is over: both
   workers act on that one decision. */
static int round_barrier(struct batch *b, unsigned *sense) {
  *sense = !*sense;
  if (__atomic_add_fetch(&b->bar.count, 1, __ATOMIC_SEQ_CST) == 2) {
    __atomic_store_n(&b->quit, __atomic_load_n(&b->stop, __ATOMIC_SEQ_CST) || __atomic_load_n(&b->error, __ATOMIC_SEQ_CST),
                     __ATOMIC_SEQ_CST);
    __atomic_store_n(&b->bar.count, 0, __ATOMIC_SEQ_CST);
    __atomic_store_n(&b->bar.sense, *sense, __ATOMIC_SEQ_CST);
  } else
    while (__atomic_load_n(&b->bar.sense, __ATOMIC_SEQ_CST) != *sense) {}
  return __atomic_load_n(&b->quit, __ATOMIC_SEQ_CST);
}

/* Thread t's kernel over the batch's instances. */
static void call(struct batch *b, int t) {
  struct kargs a = {t ? b->loc1 : b->loc0, t ? b->loc0 : b->loc1, b->visit, b->K, 0, 0,
                    b->delay[t], b->seq[t], b->vals};
  if (b->t->mp) { a.r0 = b->res0; a.r1 = b->res1; } else a.r0 = t ? b->res1 : b->res0;
  b->t->k[t](&a);
}

/* The visiting order: a shuffle drawn from the batch's stream, then the stride. */
static void draw_visit(struct batch *b) {
  const size_t K = b->K;
  for (size_t i = 0; i < K; i++) b->perm[i] = i;
  for (size_t i = K; i > 1; i--) {
    size_t j = rnd(&b->srng) % i, x = b->perm[i - 1];
    b->perm[i - 1] = b->perm[j]; b->perm[j] = x;
  }
  for (size_t j = 0; j < K; j++) b->visit[j] = b->perm[(j * STRIDE) % K];
}

/* The tally of a round and of the known answers: each instance's bin r0 r1, from its whole
   records. Returns the first instance whose record is missing (the sentinel) or outside {0, 1},
   or K. */
static size_t tally(const uint64_t *r0, const uint64_t *r1, size_t K, uint64_t c[4]) {
  for (size_t i = 0; i < K; i++) {
    if (r0[i] > 1 || r1[i] > 1) return i;
    c[r0[i] * 2 + r1[i]]++;
  }
  return K;
}

static void fail(struct batch *b, const char *what, size_t i) {
  printf("NOT EVIDENCE %s: %s (instance %zu)\n", b->t->name, what, i);
  __atomic_store_n(&b->error, 1, __ATOMIC_SEQ_CST);
}

static void *lines(size_t bytes) {
  void *p = mmap(0, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) { fprintf(stderr, "litmus: harness: out of memory\n"); exit(2); }
  return p;
}

/* A batch of K instances, its locations placed and its visiting order's stream started. */
static struct batch *new_batch(const struct test *t, size_t K, const unsigned delay[2], const int cpu[2]) {
  struct batch *b = lines(sizeof *b);
  b->t = t; b->K = K; b->delay[0] = delay[0]; b->delay[1] = delay[1]; b->cpu[0] = cpu[0]; b->cpu[1] = cpu[1];
  b->rng = 0x9E3779B97F4A7C15ull + 1; b->srng = 0xD1B54A32D192ED03ull + 1;
  b->loc0 = lines(K * sizeof *b->loc0); b->loc1 = lines(K * sizeof *b->loc1);
  b->res0 = lines(8 * K); b->res1 = lines(8 * K);
  b->perm = lines(K * sizeof(size_t)); b->visit = lines(K * sizeof(size_t));
  b->seq[0] = lines(K * sizeof(size_t)); b->seq[1] = lines(K * sizeof(size_t));
  b->vals = lines(8 * K);
  const size_t nl = 4 * K;
  unsigned char *arena = lines(nl * LINE);
  size_t *ix = lines(nl * sizeof *ix);
  for (size_t i = 0; i < nl; i++) ix[i] = i;
  for (size_t i = nl; i > 1; i--) {
    size_t j = rnd(&b->rng) % i, x = ix[i - 1];
    ix[i - 1] = ix[j]; ix[j] = x;
  }
  for (size_t i = 0; i < K; i++) { b->loc0[i] = arena + ix[2 * i] * LINE; b->loc1[i] = arena + ix[2 * i + 1] * LINE; }
  munmap(ix, nl * sizeof *ix);
  for (size_t j = 0; j < K; j++) b->vals[j] = 1;
  return b;
}

/* ---- the rounds ---- */

static void reset(struct batch *b, int t) {
  const size_t K = b->K;
  if (b->t->mp) {
    if (t == 0) for (size_t i = 0; i < K; i++) { LD(b->loc0[i]) = 0; LD(b->loc1[i]) = 0; }
    else { memset(b->res0, 0xEE, 8 * K); memset(b->res1, 0xEE, 8 * K); }
  } else {
    unsigned char **mine = t ? b->loc1 : b->loc0;
    for (size_t i = 0; i < K; i++) LD(mine[i]) = 0;
    memset(t ? b->res1 : b->res0, 0xEE, 8 * K);
  }
  memset(b->seq[t], 0, K * sizeof(size_t));
  if (t == 0) draw_visit(b);
}

/* Each thread loads the locations its kernel reads: the MP reader the data (the flag's line is
   left to the writer), an SB thread the other's location. */
static void warm(struct batch *b, int t) {
  uint64_t acc = 0;
  unsigned char **r = b->t->mp ? (t ? b->loc0 : 0) : (t ? b->loc0 : b->loc1);
  if (r) for (size_t i = 0; i < b->K; i++) acc += LD(r[i]);
  __asm__ volatile("" :: "r"(acc));
}

static double since(const struct timespec *s) {
  struct timespec n;
  clock_gettime(CLOCK_MONOTONIC, &n);
  return (double)(n.tv_sec - s->tv_sec) + (double)(n.tv_nsec - s->tv_nsec) / 1e9;
}

static void count(struct batch *b) {
  for (size_t i = 0; i < b->K; i++)
    if (LD(b->loc0[i]) != 1 || LD(b->loc1[i]) != 1) { fail(b, "a location does not hold 1 after the round", i); return; }
  size_t bad = tally(b->res0, b->res1, b->K, b->counts);
  if (bad < b->K) { fail(b, "a result record is missing or outside {0, 1}", bad); return; }
  b->instances += b->K;
  b->elapsed = since(&b->t0);
  if (b->instances >= b->n || b->elapsed >= b->secs) b->stop = 1;
}

struct worker { struct batch *b; int t; };

static void *work(void *arg) {
  struct batch *b = ((struct worker *)arg)->b;
  const int t = ((struct worker *)arg)->t, cpu = b->cpu[t];
  unsigned sense = 0;
  cpu_set_t set;
  CPU_ZERO(&set);
  CPU_SET(cpu, &set);
  if (sched_setaffinity(0, sizeof set, &set)) {
    fprintf(stderr, "litmus: sched_setaffinity(%d): %s\n", cpu, strerror(errno));
    fail(b, "a worker could not be pinned", (size_t)cpu);
  }
  while (!round_barrier(b, &sense)) {
    if (sched_getcpu() != cpu) fail(b, "a worker is not on its CPU", (size_t)cpu);
    reset(b, t);
    barrier(&b->bar, &sense);
    if (t == 0)
      for (size_t i = 0; i < b->K; i++)
        if (LD(b->loc0[i]) || LD(b->loc1[i])) { fail(b, "a location does not hold 0 before the round", i); break; }
    warm(b, t);
    barrier(&b->bar, &sense);
    call(b, t);
    barrier(&b->bar, &sense);
    if (t == 0) count(b);
  }
  return 0;
}

static int run(const struct test *t, size_t n, double secs, const unsigned delay[2], const int cpu[2]) {
  struct batch *b = new_batch(t, KB, delay, cpu);
  b->n = n; b->secs = secs;
  clock_gettime(CLOCK_MONOTONIC, &b->t0);
  pthread_t th[2];
  struct worker w[2] = {{b, 0}, {b, 1}};
  for (int i = 0; i < 2; i++) {
    int e = pthread_create(&th[i], 0, work, &w[i]);
    if (e) { fprintf(stderr, "litmus: harness: pthread_create: %s\n", strerror(e)); exit(2); }
  }
  for (int i = 0; i < 2; i++) pthread_join(th[i], 0);
  if (b->error) return 3;
  /* The deadline holds for the whole budget: a last round that ends after it is not evidence. */
  if (b->elapsed >= secs) {
    printf("NOT EVIDENCE %s: %zu instances took %.3f s, past the %g s deadline\n", t->name, b->instances, b->elapsed, secs);
    return 3;
  }
  printf("LITMUS %s n=%zu 00:%llu 01:%llu 10:%llu 11:%llu cpus=%d,%d\n", t->name, b->instances,
         (unsigned long long)b->counts[0], (unsigned long long)b->counts[1], (unsigned long long)b->counts[2],
         (unsigned long long)b->counts[3], cpu[0], cpu[1]);
  fflush(stdout);
  return 0;
}

/* ---- the known answers ----

   The production kernels and tally, single-threaded, at K = 64, in the batch's own visiting
   order (the first one its stream draws at K = 64), on whole 8-byte observations:
     1. the MP writer alone: every location 0, step j storing 0x8877665500110000 + j (upper
        and lower halves both nonzero, so a narrowed store shows); each instance
        must hold, as data and as flag, the value of the step that visited it;
     2. the MP reader alone: first on full-width values distinct per instance and location
        (`wide`), then on the mixed pattern (`code`: 7, 13, 19 and 25 instances of 00, 01, 10
        and 11, spread over the instances); each instance's two records must be exactly its
        values, the locations unchanged, and the tally of the pattern exactly (7, 13, 19, 25);
     3. the MP reader's access order: its flag and data locations of instance i aliased to slot
        i of its own order record, where the kernel writes K - j at step j before its loads; so
        res[visit[j]] must be K - j for both records, for every j (a load of another instance
        reads another step's value, or 0);
     4. each SB thread alone, as 1 and 2 for its one store and its one load (its location 0,
        the other's `wide` and then `code`), the tally after both; then each as 3 on its load. */
static const uint64_t NCODE[4] = {7, 13, 19, 25};
static int code(size_t i) { size_t p = (37 * i) % KK; return p < 7 ? 0 : p < 20 ? 1 : p < 39 ? 2 : 3; }
static uint64_t wide(size_t i, int which) {
  return (which ? 0x1F2E3D4C5B6A0000ull : 0xF1E2D3C4B5A60000ull) | (uint64_t)(i + 1) << 8 | (which ? 0xA5 : 0x5A);
}
#define KFAIL(p, ...) do { if (!pass) { pass = p; snprintf(why, sizeof why, __VA_ARGS__); } } while (0)
#define U(x) ((unsigned long long)(x))

static int known(const struct test *t, const unsigned delay[2], const int cpu[2]) {
  struct batch *b = new_batch(t, KK, delay, cpu);
  const size_t K = KK;
  char why[200] = "";
  int pass = 0;
  draw_visit(b);
  for (size_t j = 0; j < K; j++) b->vals[j] = 0x8877665500110000ull + j;
  memset(b->res0, 0xEE, 8 * K); memset(b->res1, 0xEE, 8 * K);
  if (t->mp) {
    for (size_t i = 0; i < K; i++) { LD(b->loc0[i]) = 0; LD(b->loc1[i]) = 0; }
    call(b, 0);
    for (size_t j = 0; j < K; j++) {
      size_t i = b->visit[j];
      if (LD(b->loc0[i]) != b->vals[j] || LD(b->loc1[i]) != b->vals[j])
        KFAIL(1, "the writer left instance %zu data %#llx, flag %#llx, not step %zu's %#llx", i, U(LD(b->loc0[i])),
              U(LD(b->loc1[i])), j, U(b->vals[j]));
    }
    for (size_t i = 0; i < K; i++) { LD(b->loc1[i]) = wide(i, 0); LD(b->loc0[i]) = wide(i, 1); }
    call(b, 1);
    for (size_t i = 0; i < K; i++)
      if (b->res0[i] != wide(i, 0) || b->res1[i] != wide(i, 1) || LD(b->loc1[i]) != wide(i, 0) || LD(b->loc0[i]) != wide(i, 1))
        KFAIL(2, "instance %zu: recorded flag %#llx, data %#llx, not %#llx, %#llx", i, U(b->res0[i]), U(b->res1[i]),
              U(wide(i, 0)), U(wide(i, 1)));
    for (size_t i = 0; i < K; i++) { LD(b->loc1[i]) = (uint64_t)code(i) >> 1; LD(b->loc0[i]) = (uint64_t)code(i) & 1; }
    memset(b->res0, 0xEE, 8 * K); memset(b->res1, 0xEE, 8 * K);
    call(b, 1);
  } else {
    for (int th = 0; th < 2; th++) {
      unsigned char **mine = th ? b->loc1 : b->loc0, **other = th ? b->loc0 : b->loc1;
      const uint64_t *res = th ? b->res1 : b->res0;
      for (size_t i = 0; i < K; i++) { LD(mine[i]) = 0; LD(other[i]) = wide(i, th); }
      call(b, th);
      for (size_t j = 0; j < K; j++) {
        size_t i = b->visit[j];
        if (res[i] != wide(i, th) || LD(other[i]) != wide(i, th) || LD(mine[i]) != b->vals[j])
          KFAIL(4, "thread %d, step %zu, instance %zu: recorded %#llx (want %#llx), left its location %#llx (want %#llx)",
                th, j, i, U(res[i]), U(wide(i, th)), U(LD(mine[i])), U(b->vals[j]));
      }
    }
    memset(b->res0, 0xEE, 8 * K); memset(b->res1, 0xEE, 8 * K);
    for (int th = 0; th < 2; th++) {
      unsigned char **mine = th ? b->loc1 : b->loc0, **other = th ? b->loc0 : b->loc1;
      for (size_t i = 0; i < K; i++) { LD(mine[i]) = 0; LD(other[i]) = th ? (uint64_t)code(i) & 1 : (uint64_t)code(i) >> 1; }
      call(b, th);
    }
  }
  const int p2 = t->mp ? 2 : 4;
  for (size_t i = 0; i < K; i++)
    if (b->res0[i] != (uint64_t)code(i) >> 1 || b->res1[i] != ((uint64_t)code(i) & 1))
      KFAIL(p2, "the mixed pattern: instance %zu recorded %#llx, %#llx, not %d, %d", i, U(b->res0[i]), U(b->res1[i]),
            code(i) >> 1, code(i) & 1);
  uint64_t c[4] = {0, 0, 0, 0};
  size_t bad = tally(b->res0, b->res1, K, c);
  if (bad < K || memcmp(c, NCODE, sizeof c))
    KFAIL(p2, "the tally of the mixed pattern is (%llu, %llu, %llu, %llu), not (7, 13, 19, 25)", U(c[0]), U(c[1]), U(c[2]), U(c[3]));
  /* The access order: the reading threads' loads aliased to their own order records. */
  unsigned char **l0 = b->loc0, **l1 = b->loc1, **a0 = lines(K * sizeof *a0), **a1 = lines(K * sizeof *a1);
  for (int th = t->mp; th < 2; th++) {
    for (size_t i = 0; i < K; i++) {
      unsigned char *rec = (unsigned char *)&b->seq[th][i];
      a0[i] = t->mp || th ? rec : l0[i];
      a1[i] = t->mp || !th ? rec : l1[i];
    }
    memset(b->res0, 0xEE, 8 * K); memset(b->res1, 0xEE, 8 * K);
    memset(b->seq[th], 0, K * sizeof(size_t));
    b->loc0 = a0; b->loc1 = a1;
    call(b, th);
    b->loc0 = l0; b->loc1 = l1;
    for (size_t j = 0; j < K; j++) {
      size_t i = b->visit[j];
      uint64_t r = t->mp || !th ? b->res0[i] : b->res1[i];
      if (r != K - j || (t->mp && b->res1[i] != K - j))
        KFAIL(t->mp ? 3 : 4, "thread %d at step %zu loaded %#llx at instance %zu, not %#llx: another instance's location", th, j,
              U(r), i, U(K - j));
    }
  }
  if (pass) { printf("FAIL %s: known-answer pass %d: %s\n", t->name, pass, why); return 4; }
  printf("KNOWN %s: passes %s ok\n", t->name, t->mp ? "1, 2, 3" : "4");
  return 0;
}

static int usage(void) {
  fprintf(stderr, "usage: litmus [-n N] [-t SECONDS] [-delay D0:D1] TEST...  (N a multiple of %d)\n", KB);
  return 2;
}

int main(int argc, char **argv) {
  size_t n = 1u << 20;
  double secs = 120;
  unsigned delay[2] = {0, 0};
  int i = 1, cpu[2] = {-1, -1};
  for (; i + 1 < argc && argv[i][0] == '-'; i += 2) {
    char *end;
    if (!strcmp(argv[i], "-n")) { n = strtoull(argv[i + 1], &end, 10); if (*end) return usage(); }
    else if (!strcmp(argv[i], "-t")) { secs = strtod(argv[i + 1], &end); if (*end) return usage(); }
    else if (!strcmp(argv[i], "-delay")) { if (sscanf(argv[i + 1], "%u:%u", &delay[0], &delay[1]) != 2) return usage(); }
    else return usage();
  }
  if (i >= argc || n == 0 || n % KB) return usage();
  cpu_set_t avail;
  if (sched_getaffinity(0, sizeof avail, &avail)) { fprintf(stderr, "litmus: harness: sched_getaffinity\n"); return 2; }
  for (int c = 0, k = 0; c < CPU_SETSIZE && k < 2; c++) if (CPU_ISSET(c, &avail)) cpu[k++] = c;
  if (cpu[1] < 0) { fprintf(stderr, "litmus: harness: fewer than two CPUs\n"); return 2; }
  const struct test *ts[64];
  int nt = 0;
  for (; i < argc; i++) {
    const struct test *t = 0;
    for (size_t k = 0; k < NTESTS; k++) if (!strcmp(TESTS[k].name, argv[i])) t = &TESTS[k];
    if (!t || nt == 64) { fprintf(stderr, "litmus: harness: unknown test %s\n", argv[i]); return 2; }
    ts[nt++] = t;
  }
  for (int k = 0; k < nt; k++) { int r = known(ts[k], delay, cpu); if (r) return r; }
  fflush(stdout);
  int st = 0;
  for (int k = 0; k < nt; k++) if (run(ts[k], n, secs, delay, cpu)) st = 3;
  return st;
}
