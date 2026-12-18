/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 */
/* Milestone 20, step 20.0: litmus feasibility.

   Two threads run each test for up to N iterations or T seconds, meeting at a spin
   barrier before each iteration, and count every outcome. MP (message passing):
   writer stores data then flag, reader loads flag then data; the outcome flag=1,
   data=0 is forbidden when the writer releases and the reader acquires. SB (store
   buffering): each thread stores its own location and loads the other's; the
   outcome 0,0 is forbidden for sequentially consistent accesses. The relaxed
   variants show whether the setting can exhibit reordering at all; sb_stlr_ldapr is
   allowed by Arm (RCpc), and shows why seq_cst loads keep LDAR.

   Usage: litmus [iterations] [seconds]. Tests needing LSE or LRCPC are skipped,
   with a message, when the auxiliary vector lacks the feature. */
#define _GNU_SOURCE
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "hwcap.h"

struct line { volatile uint64_t v; char pad[120]; };
static struct line X, Y, B0, B1;
static struct line R0, R1;

enum { NEED_NONE, NEED_LSE, NEED_RCPC };
struct test { const char *name; int mp; int need; const char *forbidden; };

/* Each test is a writer (thread 0) and a reader (thread 1) in inline assembly. */
#define ASMV __asm__ volatile
static void t0(int id) {
  uint64_t one = 1, tmp, st;
  volatile uint64_t *x = &X.v, *y = &Y.v;
  switch (id) {
  case 0: ASMV("str %0, [%1]\n str %0, [%2]" ::"r"(one), "r"(x), "r"(y) : "memory"); break;
  case 1: ASMV("str %0, [%1]\n stlr %0, [%2]" ::"r"(one), "r"(x), "r"(y) : "memory"); break;
  case 2: ASMV("str %0, [%1]\n stlr %0, [%2]" ::"r"(one), "r"(x), "r"(y) : "memory"); break;
  case 3: ASMV("str %0, [%1]\n dmb ish\n str %0, [%2]" ::"r"(one), "r"(x), "r"(y) : "memory"); break;
  case 4: ASMV(".arch_extension lse\n str %1, [%2]\n swpl %1, %0, [%3]" : "=&r"(tmp) : "r"(one), "r"(x), "r"(y) : "memory"); break;
  case 5: ASMV("str %2, [%3]\n1: ldxr %0, [%4]\n stlxr %w1, %2, [%4]\n cbnz %w1, 1b"
               : "=&r"(tmp), "=&r"(st) : "r"(one), "r"(x), "r"(y) : "memory"); break;
  case 6: ASMV("str %0, [%1]\n dmb ish\n str %0, [%2]" ::"r"(one), "r"(x), "r"(y) : "memory"); break;
  /* SB, thread 0: store x, load y */
  case 7: ASMV("str %1, [%2]\n ldr %0, [%3]" : "=&r"(tmp) : "r"(one), "r"(x), "r"(y) : "memory"); R0.v = tmp; break;
  case 8: ASMV("stlr %1, [%2]\n ldar %0, [%3]" : "=&r"(tmp) : "r"(one), "r"(x), "r"(y) : "memory"); R0.v = tmp; break;
  case 9: ASMV("str %1, [%2]\n dmb ish\n ldr %0, [%3]" : "=&r"(tmp) : "r"(one), "r"(x), "r"(y) : "memory"); R0.v = tmp; break;
  case 10: ASMV(".arch_extension lse\n swpal %2, %1, [%3]\n ldar %0, [%4]" : "=&r"(tmp), "=&r"(st) : "r"(one), "r"(x), "r"(y) : "memory"); R0.v = tmp; break;
  case 11: ASMV(".arch_extension rcpc\n stlr %1, [%2]\n ldapr %0, [%3]" : "=&r"(tmp) : "r"(one), "r"(x), "r"(y) : "memory"); R0.v = tmp; break;
  }
}
static void t1(int id) {
  uint64_t a = 0, b = 0, st, zero = 0, one = 1;
  volatile uint64_t *x = &X.v, *y = &Y.v;
  switch (id) {
  case 0: ASMV("ldr %0, [%2]\n ldr %1, [%3]" : "=&r"(a), "=&r"(b) : "r"(y), "r"(x) : "memory"); break;
  case 1: ASMV("ldar %0, [%2]\n ldr %1, [%3]" : "=&r"(a), "=&r"(b) : "r"(y), "r"(x) : "memory"); break;
  case 2: ASMV(".arch_extension rcpc\n ldapr %0, [%2]\n ldr %1, [%3]" : "=&r"(a), "=&r"(b) : "r"(y), "r"(x) : "memory"); break;
  case 3: ASMV("ldr %0, [%2]\n dmb ishld\n ldr %1, [%3]" : "=&r"(a), "=&r"(b) : "r"(y), "r"(x) : "memory"); break;
  case 4: ASMV(".arch_extension lse\n ldadda %2, %0, [%3]\n ldr %1, [%4]" : "=&r"(a), "=&r"(b) : "r"(zero), "r"(y), "r"(x) : "memory"); break;
  case 5: ASMV("1: ldaxr %0, [%4]\n stxr %w2, %0, [%4]\n cbnz %w2, 1b\n ldr %1, [%5]"
               : "=&r"(a), "=&r"(b), "=&r"(st) : "r"(zero), "r"(y), "r"(x) : "memory"); break;
  case 6: ASMV("ldr %0, [%2]\n ldr %1, [%3]" : "=&r"(a), "=&r"(b) : "r"(y), "r"(x) : "memory"); break;
  case 7: ASMV("str %1, [%2]\n ldr %0, [%3]" : "=&r"(a) : "r"(one), "r"(y), "r"(x) : "memory"); break;
  case 8: ASMV("stlr %1, [%2]\n ldar %0, [%3]" : "=&r"(a) : "r"(one), "r"(y), "r"(x) : "memory"); break;
  case 9: ASMV("str %1, [%2]\n dmb ish\n ldr %0, [%3]" : "=&r"(a) : "r"(one), "r"(y), "r"(x) : "memory"); break;
  case 10: ASMV(".arch_extension lse\n swpal %2, %1, [%3]\n ldar %0, [%4]" : "=&r"(a), "=&r"(st) : "r"(one), "r"(y), "r"(x) : "memory"); break;
  case 11: ASMV(".arch_extension rcpc\n stlr %1, [%2]\n ldapr %0, [%3]" : "=&r"(a) : "r"(one), "r"(y), "r"(x) : "memory"); break;
  }
  if (id <= 6) { R0.v = a; R1.v = b; } else R1.v = a;
}

static const struct test TESTS[] = {
  {"mp_relaxed", 1, NEED_NONE, "allowed"},
  {"mp_stlr_ldar", 1, NEED_NONE, "forbidden"},
  {"mp_stlr_ldapr", 1, NEED_RCPC, "forbidden"},
  {"mp_dmbish_dmbishld", 1, NEED_NONE, "forbidden"},
  {"mp_swpl_ldadda", 1, NEED_LSE, "forbidden"},
  {"mp_stlxr_ldaxr", 1, NEED_NONE, "forbidden"},
  {"mp_dmbish_writer_only", 1, NEED_NONE, "allowed"},
  {"sb_relaxed", 0, NEED_NONE, "allowed"},
  {"sb_stlr_ldar", 0, NEED_NONE, "forbidden"},
  {"sb_dmbish", 0, NEED_NONE, "forbidden"},
  {"sb_swpal_ldar", 0, NEED_LSE, "forbidden"},
  {"sb_stlr_ldapr", 0, NEED_RCPC, "allowed"},
};

static volatile int cur_test, stop;
static volatile long iters;
static long counts[4];

static void barrier(volatile uint64_t *mine, volatile uint64_t *other, uint64_t round) {
  __atomic_store_n(mine, round, __ATOMIC_SEQ_CST);
  while (__atomic_load_n(other, __ATOMIC_SEQ_CST) < round) {}
}

static uint64_t round_no;
static void *thread1(void *arg) {
  (void)arg;
  uint64_t r = 0;
  for (;;) {
    barrier(&B1.v, &B0.v, ++r);
    if (stop) break;
    t1(cur_test);
    barrier(&B1.v, &B0.v, ++r);
  }
  return 0;
}

int main(int argc, char **argv) {
  long n = argc > 1 ? atol(argv[1]) : 200000;
  double secs = argc > 2 ? atof(argv[2]) : 10.0;
  struct m20_features f = m20_features();
  m20_print_features(stdout);
  printf("test\tkind\tforbidden-outcome\titerations\toutcomes(r0,r1:count)\tforbidden-count\tverdict\n");
  for (int id = 0; id < (int)(sizeof TESTS / sizeof TESTS[0]); id++) {
    const struct test *t = &TESTS[id];
    if ((t->need == NEED_LSE && !f.lse) || (t->need == NEED_RCPC && !f.lrcpc)) {
      printf("%s\t%s\t%s\t0\t-\t-\tskipped(feature absent)\n", t->name, t->mp ? "MP" : "SB", t->forbidden);
      fflush(stdout);
      continue;
    }
    memset(counts, 0, sizeof counts);
    cur_test = id;
    stop = 0;
    B0.v = B1.v = 0;
    round_no = 0;
    pthread_t th;
    pthread_create(&th, 0, thread1, 0);
    struct timespec s0, s1;
    clock_gettime(CLOCK_MONOTONIC, &s0);
    long i;
    for (i = 0; i < n; i++) {
      X.v = 0; Y.v = 0; R0.v = 0; R1.v = 0;
      barrier(&B0.v, &B1.v, ++round_no);
      t0(id);
      barrier(&B0.v, &B1.v, ++round_no);
      uint64_t r0 = R0.v, r1 = R1.v;
      counts[(r0 & 1) * 2 + (r1 & 1)]++;
      if ((i & 1023) == 0) {
        clock_gettime(CLOCK_MONOTONIC, &s1);
        if ((s1.tv_sec - s0.tv_sec) + (s1.tv_nsec - s0.tv_nsec) / 1e9 > secs) { i++; break; }
      }
    }
    stop = 1;
    barrier(&B0.v, &B1.v, ++round_no);
    pthread_join(th, 0);
    /* MP: r0 = flag, r1 = data; forbidden 1,0. SB: r0, r1 the two loads; forbidden 0,0. */
    long forb = t->mp ? counts[2] : counts[0];
    const char *verdict;
    if (!strcmp(t->forbidden, "forbidden")) verdict = forb ? "VIOLATION" : "ok(not observed)";
    else verdict = forb ? "observed(allowed)" : "not-observed(allowed)";
    printf("%s\t%s\t%s\t%ld\t00:%ld 01:%ld 10:%ld 11:%ld\t%ld\t%s\n", t->name, t->mp ? "MP" : "SB",
           t->forbidden, i, counts[0], counts[1], counts[2], counts[3], forb, verdict);
    fflush(stdout);
  }
  return 0;
}
