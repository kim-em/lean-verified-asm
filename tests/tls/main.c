/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The TLS harness driver (tests/tls/run.sh). acc.h lists the generated accessors
 * ACC(symbol, accessor prefix, initial value); they are looked up with dlsym, in the program
 * (the generated code linked in, or libgen.so linked) or, with LX_DLOPEN, in a dlopen'ed
 * library (LX_DLOPEN, its file name). In the main thread and then in two threads at once, for every accessor: the
 * address `<acc>_addr` returns is C's address of the variable (where C can name it:
 * lx_counter, lx_libtls and, by dlsym, lx_own), every accessor of a symbol returns the same
 * address, the variable starts at its initial value in every thread, and `<acc>_inc`
 * increments the thread's own instance (C sees it). The threads' addresses are pairwise
 * distinct, and the main thread's values are untouched by the others. Each thread counts its
 * checks and failures itself (thread-local); the counts are merged after the join.
 */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

__thread long lx_counter = 5;
extern __thread long lx_libtls;

struct acc { const char *sym, *name; long init; };
static const struct acc accs[] = {
#define ACC(s, n, i) {s, n, i},
#include "acc.h"
};
#define NACC (sizeof accs / sizeof accs[0])

static void *lib;
static _Thread_local int failures;
static _Thread_local long checks;
struct counts { int failures; long checks; };
static struct counts counts[3];
#define CHECK(c, ...) do { checks++; if (!(c)) { failures++; printf("FAIL: " __VA_ARGS__); printf("\n"); } } while (0)

static void *fn(const char *acc, const char *what) {
  char name[128];
  snprintf(name, sizeof name, "%s_%s", acc, what);
  void *f = dlsym(lib, name);
  if (!f) { printf("FAIL: no %s\n", name); exit(1); }
  return f;
}

/* C's address of the variable, if C can name it. */
static long *c_addr(const char *sym) {
  if (!strcmp(sym, "lx_counter")) return &lx_counter;
  if (!strcmp(sym, "lx_libtls")) return &lx_libtls;
  if (!strcmp(sym, "lx_own")) return dlsym(lib, "lx_own");
  return NULL;
}

struct seen { long *addr[NACC]; long val[NACC]; };

static void run(struct seen *out, const char *who) {
  for (size_t i = 0; i < NACC; i++) {
    const struct acc *a = &accs[i];
    long *(*addr)(void) = (long *(*)(void))fn(a->name, "addr");
    long (*inc)(void) = (long (*)(void))fn(a->name, "inc");
    long *p = addr();
    /* The value so far: the initial one, plus this thread's increments by earlier accessors. */
    long want = a->init;
    for (size_t j = 0; j < i; j++)
      if (!strcmp(accs[j].sym, a->sym)) {
        CHECK(out->addr[j] == p, "%s: %s and %s disagree on the address", who, accs[j].name, a->name);
        want++;
      }
    long *c = c_addr(a->sym);
    if (c) CHECK(c == p, "%s: %s_addr gives %p, C %p", who, a->name, (void *)p, (void *)c);
    CHECK(*p == want, "%s: %s holds %ld, expected %ld", who, a->name, *p, want);
    long v = inc();
    CHECK(v == want + 1 && *p == want + 1, "%s: %s_inc gives %ld (variable %ld), expected %ld", who, a->name, v, *p, want + 1);
    out->addr[i] = p;
  }
  for (size_t i = 0; i < NACC; i++) out->val[i] = *out->addr[i];
}

static struct seen seen[3];
static pthread_barrier_t bar;
static void *thread(void *arg) {
  long t = (long)arg;
  pthread_barrier_wait(&bar);
  run(&seen[t], t == 1 ? "thread 1" : "thread 2");
  pthread_barrier_wait(&bar); /* both alive: their instances coexist */
  counts[t].failures = failures;
  counts[t].checks = checks;
  return NULL;
}

int main(void) {
#ifdef LX_DLOPEN
  /* RTLD_LAZY, so the run without LD_BIND_NOW binds lazily (the first call of each PLT entry
     goes through the resolver); LD_BIND_NOW=1 makes it eager. */
  lib = dlopen(LX_DLOPEN, RTLD_LAZY | RTLD_LOCAL);
  if (!lib) { printf("FAIL: dlopen: %s\n", dlerror()); return 1; }
#else
  lib = RTLD_DEFAULT;
#endif
  run(&seen[0], "main");
  pthread_t th[2];
  pthread_barrier_init(&bar, NULL, 2);
  for (long t = 1; t <= 2; t++) pthread_create(&th[t - 1], NULL, thread, (void *)t);
  for (int t = 0; t < 2; t++) pthread_join(th[t], NULL);
  for (int t = 1; t <= 2; t++) { failures += counts[t].failures; checks += counts[t].checks; }
  for (size_t i = 0; i < NACC; i++) {
    CHECK(seen[1].addr[i] != seen[0].addr[i] && seen[2].addr[i] != seen[0].addr[i] &&
          seen[1].addr[i] != seen[2].addr[i], "%s: threads share an instance", accs[i].name);
    CHECK(*seen[0].addr[i] == seen[0].val[i], "%s: another thread changed the main thread's instance", accs[i].name);
  }
  if (failures) { printf("%d failures\n", failures); return 1; }
  printf("ok %ld checks\n", checks);
  return 0;
}
