/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The AArch64 TLS harness driver (milestone 20, step 20.12; tests/aarch64/tls/run.sh).
 * acc.h lists the generated accessors, ACC(fn, sym, dst, xmask, nzcv, desc, init, witness, b):
 * the function, its symbol, the register its address arrives in, the declared clobbers (a mask of
 * x0-x30, and NZCV), whether it is the descriptor call, the symbol's initial value, whether C
 * can find the symbol's address (dlsym, below), and whether it is the symbol's second accessor.
 * The accessors are found with dlsym, in the program (RTLD_DEFAULT) or, with LX_DLOPEN, in a
 * dlopen'ed library (RTLD_LAZY | RTLD_LOCAL). Each is called through tt_call (trampoline.S) with
 * every register x0-x29, q0-q31 and NZCV set to values drawn afresh for the call, on a test
 * stack of the thread's own (mmap'd): below the entry sp exactly the 16-byte frame record plus
 * the allowance are writable, filled with 0xa5, and below them a 16 MiB PROT_NONE guard, so a
 * write past the allowance faults, at any depth within the guard (the handler, on an alternate
 * signal stack, reports it as a stack failure of the accessor and exits 1). In the main thread
 * and then in two threads at once, per accessor, one check each:
 *   - addr: the address (dst) is C's, the address of the symbol in this thread, by dlsym of its
 *     name (in the handle above; lx_counter and lx_libtls are C's own &lx_counter, &lx_libtls;
 *     for an addend case `lx_big+K`, K bytes past lx_big's), where C can find it (witness);
 *   - same: for the second accessor of a symbol (b), the address is the first one's;
 *   - regs: every register of x0-x29 outside the declared clobbers holds its value from before
 *     the call;
 *   - lr: unless x30 is declared clobbered, x30 at the return is the call's return address (the
 *     accessor returned through it, not through another register);
 *   - nzcv: NZCV is unchanged, unless declared clobbered (no check then);
 *   - sp: sp is the entry sp; tpidr: TPIDR_EL0 is unchanged; simd: q0-q31 are unchanged (the
 *     model's clobbers name no SIMD register: the descriptor resolver keeps them all);
 *   - stack: the stack written below sp (TT_DEPTH, a lower bound on what was touched) is 0 for
 *     the static models, whose leaf code uses no stack, and for the descriptor call at most its
 *     frame record (16 bytes) plus the documented allowance (argument 1, a multiple of 16; 4096
 *     bytes, docs/ASM-aarch64.md, "Platform assumption: the resolver's stack"), which the guard
 *     enforces for every write, the scan measuring the depth reached;
 *   - value: the variable holds its initial value, plus this thread's increments so far (the
 *     driver increments it through the address after every check of it), so every thread
 *     starts at the initial value.
 * In the main thread only, per accessor: provider: the object that defines the accessor (dladdr's
 * dli_fname) is the file LX_PROVIDER, by device and inode: the library the case means to
 * exercise, or the executable itself.
 * After the join, per accessor: the three threads' addresses, recorded as integers while each
 * thread was alive, are pairwise distinct (distinct), and the main thread's value is untouched
 * by the others (kept). The failures name their check
 * (`FAIL <check>: ...`) for run.sh's negative controls. Prints `ok N checks; stack D S` (D the
 * deepest descriptor-call stack write, S the static models'), or the failures and exits 1.
 * `main ALLOWANCE probe DEPTH` instead makes one call, of tt_probe (an 8-byte store at
 * sp - DEPTH) on the test stack, and prints `probe ok DEPTH`, or the guard's stack failure.
 */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <signal.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

__thread long lx_counter = 5;
extern __thread long lx_libtls;

struct acc {
  const char *fn, *sym;
  int dst;
  unsigned long xmask;
  int nzcv, desc;
  long init;
  int witness, b;
};
static const struct acc accs[] = {
#define ACC(f, s, d, m, n, de, i, w, b) {f, s, d, m, n, de, i, w, b},
#include "acc.h"
};
#define NACC (sizeof accs / sizeof accs[0])

/* tt_ctx: offsets as in trampoline.S. */
struct tt_ctx {
  uint64_t out[30];            /* 0 */
  uint64_t nzcv_out, sp_out, tp_out, depth, fill, sp_call, tp_in, fn, nzcv_in, stack; /* 240 */
  uint64_t in[30];             /* 320 */
  uint64_t qin[64];            /* 560 */
  uint64_t qout[64];           /* 1072 */
  uint64_t lr_out, lr_ret;     /* 1584: x30 at the return, and the call's return address */
};
_Static_assert(__builtin_offsetof(struct tt_ctx, nzcv_out) == 240, "layout");
_Static_assert(__builtin_offsetof(struct tt_ctx, stack) == 312, "layout");
_Static_assert(__builtin_offsetof(struct tt_ctx, in) == 320, "layout");
_Static_assert(__builtin_offsetof(struct tt_ctx, qin) == 560, "layout");
_Static_assert(__builtin_offsetof(struct tt_ctx, qout) == 1072, "layout");
_Static_assert(__builtin_offsetof(struct tt_ctx, lr_out) == 1584, "layout");
extern void tt_call(struct tt_ctx *c, void *fn);
extern void tt_probe(long depth);

static long allowance = 4096;
static void *lib;
static _Thread_local int failures;
static _Thread_local long checks;
static _Thread_local uint64_t rng;
static _Thread_local uint64_t deep_desc, deep_static;
/* A failure's line is written whole, under stdout's lock: the threads report at once. */
#define CHECK(what, c, ...) do { checks++; if (!(c)) { failures++; flockfile(stdout); \
    printf("FAIL " what ": " __VA_ARGS__); printf("\n"); funlockfile(stdout); } } while (0)

/* A test stack: a GUARD of PROT_NONE, then `usable` writable bytes (the frame record and the
   allowance) up to the entry sp `top`, then 16 bytes the trampoline keeps the caller's sp and
   its context in. */
#define GUARD ((size_t)16 << 20)
struct tstack { char *map; size_t len; uintptr_t lo, top; };
static _Thread_local struct tstack tstack;
static _Thread_local const char *cur_who, *cur_fn;

static void stack_new(struct tstack *t, size_t usable) {
  /* Above the top: the caller's sp, the context and x30 at the return (trampoline.S). */
  size_t pg = (size_t)sysconf(_SC_PAGESIZE), body = (usable + 24 + pg - 1) / pg * pg;
  t->len = GUARD + body;
  t->map = mmap(NULL, t->len, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (t->map == MAP_FAILED || mprotect(t->map + GUARD, body, PROT_READ | PROT_WRITE)) {
    printf("FAIL setup: the test stack\n"); exit(2);
  }
  t->lo = (uintptr_t)t->map + GUARD;
  t->top = t->lo + usable;
  /* This thread's alternate signal stack, for the guard's fault. */
  static const size_t alt = 64 * 1024;
  stack_t ss = { .ss_sp = malloc(alt), .ss_size = alt, .ss_flags = 0 };
  if (!ss.ss_sp || sigaltstack(&ss, NULL)) { printf("FAIL setup: the signal stack\n"); exit(2); }
}

/* A fault in the guard of this thread's test stack: the accessor (or what it calls) wrote past
   the allowance. Any other fault is not ours: the default action. */
static void on_segv(int sig, siginfo_t *si, void *uc) {
  (void)uc;
  uintptr_t a = (uintptr_t)si->si_addr;
  if (tstack.map && a >= (uintptr_t)tstack.map && a < tstack.lo) {
    char buf[320];
    int n = snprintf(buf, sizeof buf, "FAIL stack: %s: %s writes %lu bytes below sp, past its frame record and the %ld-byte allowance (the guard faults)\n",
                     cur_who, cur_fn, (unsigned long)(tstack.top - a), allowance);
    if (n > 0) (void)!write(1, buf, (size_t)n);
    _exit(1);
  }
  signal(sig, SIG_DFL);
}

static uint64_t next(void) {
  rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
  return rng;
}

static void *find(const char *name) {
  void *f = dlsym(lib, name);
  if (!f) { printf("FAIL missing: no %s\n", name); exit(1); }
  return f;
}

/* C's address of the variable in this thread, where it can find it; for `name+K` (an addend
   case), K bytes past name's. */
static long *c_addr(const char *sym) {
  const char *plus = strchr(sym, '+');
  if (plus) {
    char base[64];
    snprintf(base, sizeof base, "%.*s", (int)(plus - sym), sym);
    char *b = dlsym(lib, base);
    return b ? (long *)(b + atol(plus + 1)) : NULL;
  }
  if (!strcmp(sym, "lx_counter")) return &lx_counter;
  if (!strcmp(sym, "lx_libtls")) return &lx_libtls;
  return dlsym(lib, sym);
}

#ifndef LX_PROVIDER
#error "LX_PROVIDER: the path of the file expected to define the accessors"
#endif

/* Whether the file dladdr names is LX_PROVIDER, by identity (device and inode), not by name: a
   file of the same name elsewhere on the search path is another file. */
static int is_provider(const char *f) {
  struct stat a, b;
  return *f && stat(f, &a) == 0 && stat(LX_PROVIDER, &b) == 0 && a.st_dev == b.st_dev && a.st_ino == b.st_ino;
}

/* The addresses as integers: a worker's instance ends with it, and so does a pointer to it. */
struct seen { uintptr_t addr[NACC]; long val[NACC]; };

static void run(struct seen *out, const char *who) {
  struct tt_ctx c;
  stack_new(&tstack, 16 + (size_t)allowance);
  cur_who = who;
  for (size_t i = 0; i < NACC; i++) {
    const struct acc *a = &accs[i];
    void *fn = find(a->fn);
    if (!strcmp(who, "main")) {
      Dl_info info;
      const char *f = dladdr(fn, &info) && info.dli_fname ? info.dli_fname : "";
      CHECK("provider", is_provider(f), "%s: %s is defined by '%s', not %s", who, a->fn, f, LX_PROVIDER);
    }
    memset(&c, 0, sizeof c);
    for (int r = 0; r < 30; r++) c.in[r] = next();
    for (int r = 0; r < 64; r++) c.qin[r] = next();
    c.nzcv_in = (next() & 0xf) << 28;
    c.fill = 16 + (uint64_t)allowance;
    c.stack = tstack.top;
    cur_fn = a->fn;
    tt_call(&c, fn);
    long *p = (long *)c.out[a->dst];
    if (a->witness) {
      long *w = c_addr(a->sym);
      CHECK("addr", w == p, "%s: %s gives %p, C %p", who, a->fn, (void *)p, (void *)w);
    }
    if (a->b) CHECK("same", i > 0 && out->addr[i - 1] == (uintptr_t)p, "%s: %s and %s disagree", who,
                    accs[i - 1].fn, a->fn);
    int bad = -1;
    for (int r = 0; r < 30; r++)
      if (!(a->xmask >> r & 1) && c.out[r] != c.in[r]) { bad = r; break; }
    CHECK("regs", bad < 0, "%s: %s changes x%d, which it does not declare", who, a->fn, bad);
    if (!(a->xmask >> 30 & 1))
      CHECK("lr", c.lr_out == c.lr_ret, "%s: %s returns with x30 %#lx, not its return address %#lx", who,
            a->fn, (unsigned long)c.lr_out, (unsigned long)c.lr_ret);
    if (!a->nzcv)
      CHECK("nzcv", c.nzcv_out == c.nzcv_in, "%s: %s changes NZCV (%#lx to %#lx)", who, a->fn,
            (unsigned long)c.nzcv_in, (unsigned long)c.nzcv_out);
    CHECK("sp", c.sp_out == c.sp_call, "%s: %s returns with sp %#lx, entered with %#lx", who,
          a->fn, (unsigned long)c.sp_out, (unsigned long)c.sp_call);
    CHECK("tpidr", c.tp_out == c.tp_in, "%s: %s changes TPIDR_EL0", who, a->fn);
    CHECK("simd", !memcmp(c.qin, c.qout, sizeof c.qin), "%s: %s changes a SIMD register", who, a->fn);
    if (a->desc) {
      if (c.depth > deep_desc) deep_desc = c.depth;
      CHECK("stack", (long)c.depth <= 16 + allowance, "%s: %s writes %lu bytes below sp, past its frame record and the %ld-byte allowance",
            who, a->fn, (unsigned long)c.depth, allowance);
    } else {
      if (c.depth > deep_static) deep_static = c.depth;
      CHECK("stack", c.depth == 0, "%s: %s writes %lu bytes below sp", who, a->fn, (unsigned long)c.depth);
    }
    /* The value so far: the initial one, plus this thread's increments by earlier accessors. */
    long want = a->init;
    for (size_t j = 0; j < i; j++)
      if (!strcmp(accs[j].sym, a->sym)) want++;
    CHECK("value", *p == want, "%s: %s's variable holds %ld, expected %ld", who, a->fn, *p, want);
    (*p)++;
    out->addr[i] = (uintptr_t)p;
  }
  for (size_t i = 0; i < NACC; i++) out->val[i] = *(long *)out->addr[i];
}

static struct seen seen[3];
struct counts { int failures; long checks; uint64_t deep_desc, deep_static; };
static struct counts counts[3];
static pthread_barrier_t bar;
static void *thread(void *arg) {
  long t = (long)arg;
  rng = 0x9e3779b97f4a7c15ULL * (uint64_t)(t + 1) | 1;
  pthread_barrier_wait(&bar);
  run(&seen[t], t == 1 ? "thread 1" : "thread 2");
  pthread_barrier_wait(&bar); /* both alive: their instances coexist */
  counts[t] = (struct counts){failures, checks, deep_desc, deep_static};
  return NULL;
}

int main(int argc, char **argv) {
  setvbuf(stdout, NULL, _IOLBF, 0); /* each line out before the guard's handler may _exit */
  if (argc > 1) allowance = atol(argv[1]);
  if (allowance < 0 || allowance % 16) { printf("FAIL setup: the allowance %ld is not a multiple of 16\n", allowance); return 2; }
  struct sigaction sa = { .sa_sigaction = on_segv, .sa_flags = SA_SIGINFO | SA_ONSTACK };
  sigemptyset(&sa.sa_mask);
  sigaction(SIGSEGV, &sa, NULL);
  if (argc > 3 && !strcmp(argv[2], "probe")) {
    struct tt_ctx c;
    memset(&c, 0, sizeof c);
    stack_new(&tstack, 16 + (size_t)allowance);
    cur_who = "main"; cur_fn = "tt_probe";
    c.in[0] = (uint64_t)atol(argv[3]);
    c.fill = 16 + (uint64_t)allowance;
    c.stack = tstack.top;
    tt_call(&c, (void *)tt_probe);
    printf("probe ok %s\n", argv[3]);
    return 0;
  }
#ifdef LX_DLOPEN
  /* RTLD_LAZY, so the run without LD_BIND_NOW would bind lazily; glibc resolves TLS descriptors
     at load time all the same (run.sh claims no lazy descriptor resolution). */
  lib = dlopen(LX_DLOPEN, RTLD_LAZY | RTLD_LOCAL);
  if (!lib) { printf("FAIL dlopen: %s\n", dlerror()); return 1; }
#else
  lib = RTLD_DEFAULT;
#endif
  rng = 0x2545f4914f6cdd1dULL;
  run(&seen[0], "main");
  pthread_t th[2];
  pthread_barrier_init(&bar, NULL, 2);
  for (long t = 1; t <= 2; t++) pthread_create(&th[t - 1], NULL, thread, (void *)t);
  for (int t = 0; t < 2; t++) pthread_join(th[t], NULL);
  for (int t = 1; t <= 2; t++) {
    failures += counts[t].failures; checks += counts[t].checks;
    if (counts[t].deep_desc > deep_desc) deep_desc = counts[t].deep_desc;
    if (counts[t].deep_static > deep_static) deep_static = counts[t].deep_static;
  }
  for (size_t i = 0; i < NACC; i++) {
    CHECK("distinct", seen[1].addr[i] != seen[0].addr[i] && seen[2].addr[i] != seen[0].addr[i] &&
          seen[1].addr[i] != seen[2].addr[i], "%s: threads share an instance", accs[i].fn);
    CHECK("kept", *(long *)seen[0].addr[i] == seen[0].val[i], "%s: another thread changed the main thread's instance", accs[i].fn);
  }
  if (failures) { printf("%d failures\n", failures); return 1; }
  printf("ok %ld checks; stack %lu %lu\n", checks, (unsigned long)deep_desc, (unsigned long)deep_static);
  return 0;
}
