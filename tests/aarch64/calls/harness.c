/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The runtime of the AArch64 calls and varargs harness (tests/aarch64/calls-harness.sh; milestone
 * 17, step 17.9): value patterns, masked comparisons, the failure report, running each test with
 * faults and traps reported as its failures, the helper's checks (its entry sp's alignment, and
 * unwinding through the generated function), and the GCC oracle.
 *
 * The oracle (a64_oracle) establishes, independently of the classifier and its HFA detector,
 * where a GCC-compiled callee `void f(T a, long s)` takes `a` from. For each candidate location,
 * in the order none (`a` consumes nothing), FP lanes (consecutive s, d or q registers, one per
 * 4-, 8- or 16-byte piece), GP (x0 on), and by reference (a pointer to a full copy in x0), it
 * replays a call with every bit of x0-x8, q0-q7 and a fresh stack area poisoned, except the
 * meaningful bits of `a` at the location and the sentinel `s` in the register the location's
 * cursors imply next; once with each of two values that differ in every meaningful bit. A
 * location succeeds when the callee recovers both `a` and `s` both times. Exactly one must
 * succeed, and it must be what the classifier predicted: a refusal (floating point) exactly
 * where GCC consumes FP lanes, and otherwise the same registers or reference. A candidate of
 * nonzero size with no value byte is recovered from every location, so for it only the
 * sentinel decides: exactly one GP advance (0 for FP lanes, n for GP, 1 by reference) must
 * succeed. Every replay checks the callee's entry sp is 16-byte aligned (a64_replay_sp).
 */
#define _GNU_SOURCE
#include "harness.h"
#include <setjmp.h>
#include <signal.h>
#include <stdlib.h>
#include <ucontext.h>
#include <unwind.h>

struct a64_regs a64_cap HIDDEN;
void *a64_btarget HIDDEN;
void (*a64_rec_check)(void) HIDDEN;
uint64_t a64_rec_x[2] HIDDEN;
uint64_t a64_rec_retsize HIDDEN;
uint64_t a64_rec_resreg HIDDEN = 8;
struct a64_regs a64_ecap HIDDEN;
void *a64_etarget HIDDEN;
uint64_t a64_replay_skew HIDDEN, a64_replay_sp HIDDEN;
unsigned char a64_rec_retmem[4096] HIDDEN;
unsigned char a64_oc_got[A64_OC_MAX] HIDDEN;
long a64_oc_s HIDDEN;
void *a64_gen HIDDEN;
const char *a64_test HIDDEN = "-";
int checks;
static int failures, n_refused, n_accepted;

void fillpat(void *p, size_t n, unsigned seed) {
  uint32_t x = seed * 2654435761u + 12345u;
  for (size_t i = 0; i < n; i++) {
    x = x * 1103515245u + 12345u;
    ((unsigned char *)p)[i] = (unsigned char)(x >> 16);
  }
}

/* Poison: a pattern no value takes by chance in every byte (bytes 0xa0-0xbf, varying). */
void poisonfill(void *p, size_t n, unsigned seed) {
  for (size_t i = 0; i < n; i++) ((unsigned char *)p)[i] = 0xa0 + ((i * 7 + seed) & 0x1f);
}

int cmpmask(const void *a, const void *b, size_t n, const unsigned char *mask) {
  for (size_t i = 0; i < n; i++)
    if ((((const unsigned char *)a)[i] ^ ((const unsigned char *)b)[i]) & mask[i]) return 1;
  return 0;
}

void a64_fail(const char *test, const char *what) {
  failures++;
  printf("FAIL %s: %s\n", test, what);
}

/* Faults and traps in a test are its failures. The handler runs on an alternate stack (a test
   may leave sp anywhere) and jumps back to a64_run. */
static sigjmp_buf run_jmp, replay_jmp;
static volatile int in_test, in_replay;
static void on_signal(int sig, siginfo_t *info, void *uctx) {
  ucontext_t *uc = uctx;
  /* A replay at a wrong location may fault: the location fails. */
  if (in_replay) siglongjmp(replay_jmp, 1);
  if (!in_test) {
    printf("FAIL %s: signal %d outside a test, pc %#llx\n", a64_test, sig,
           (unsigned long long)uc->uc_mcontext.pc);
    fflush(stdout);
    _exit(1);
  }
  char what[128];
  snprintf(what, sizeof what, "signal %d at pc %#llx (address %p, sp %#llx)", sig,
           (unsigned long long)uc->uc_mcontext.pc, info->si_addr,
           (unsigned long long)uc->uc_mcontext.sp);
  a64_fail(a64_test, what);
  siglongjmp(run_jmp, 1);
}

void a64_run(const char *test, void (*fn)(void)) {
  a64_test = test;
  a64_gen = NULL;
  if (sigsetjmp(run_jmp, 1) == 0) {
    in_test = 1;
    fn();
  }
  in_test = 0;
  a64_test = "-";
}

/* The helper's checks: its entry sp is 16-byte aligned, and _Unwind_Backtrace from it goes through
   the generated function (by its CFI) and on to a64_run. */
struct unwind_state { int saw_gen, saw_run, frames; };
static _Unwind_Reason_Code unwind_cb(struct _Unwind_Context *ctx, void *arg) {
  struct unwind_state *st = arg;
  int before = 0;
  uintptr_t ip = _Unwind_GetIPInfo(ctx, &before);
  void *fn = _Unwind_FindEnclosingFunction((void *)(before ? ip : ip - 1));
  if (fn == a64_gen) st->saw_gen = 1;
  else if (st->saw_gen && fn == (void *)a64_run) st->saw_run = 1;
  return ++st->frames > 64 ? _URC_END_OF_STACK : _URC_NO_REASON;
}
HIDDEN void a64_helper_c(uint64_t sp) {
  CHECK(sp % 16 == 0, a64_test, "sp not 16-byte aligned at the helper's entry");
  struct unwind_state st = {0, 0, 0};
  _Unwind_Backtrace(unwind_cb, &st);
  CHECK(st.saw_gen && st.saw_run, a64_test,
        "unwinding from the helper does not go through the generated function to a64_run");
}

/* The oracle. */
static unsigned char poison_x(int r, int b, int round) {
  return 0xa0 + ((r * 8 + b + round * 3) & 0x1f);
}
static unsigned char refbuf[A64_OC_MAX] __attribute__((aligned(64)));

static void place_masked(unsigned char *dst, const unsigned char *v, const unsigned char *m,
                         size_t n) {
  for (size_t i = 0; i < n; i++) dst[i] = (dst[i] & ~m[i]) | (v[i] & m[i]);
}

enum { L_NONE, L_FP, L_GP, L_REF };
/* Replays location (kind, base, n) with value `round`; whether the callee recovered both. */
static int replay(const struct oc_case *c, int kind, int base, int n, int round) {
  static struct a64_regs st;
  const unsigned char *v = round ? c->v1 : c->v0;
  long sent = round ? 0x5e5e7171a0a0b0b0L : 0x1234567890abcdefL;
  for (int r = 0; r < 9; r++)
    for (int b = 0; b < 8; b++) ((unsigned char *)&st.x[r])[b] = poison_x(r, b, round);
  poisonfill(st.q, sizeof st.q, 11 + round);
  poisonfill(st.stk, sizeof st.stk, 5 + round);
  int next = 0;   /* the sentinel's register */
  switch (kind) {
  case L_FP:
    for (int i = 0; i < n; i++) place_masked(st.q[i], v + i * base, c->mask + i * base, base);
    break;
  case L_GP:
    for (int j = 0; j < n; j++) {
      size_t len = c->size - 8 * j < 8 ? c->size - 8 * j : 8;
      place_masked((unsigned char *)&st.x[j], v + 8 * j, c->mask + 8 * j, len);
    }
    next = n;
    break;
  case L_REF:
    poisonfill(refbuf, sizeof refbuf, 3 + round);
    place_masked(refbuf, v, c->mask, c->size);
    st.x[0] = (uint64_t)refbuf;
    next = 1;
    break;
  }
  if (next < 8) st.x[next] = (uint64_t)sent;
  else memcpy(st.stk, &sent, 8);
  memset(a64_oc_got, 0, sizeof a64_oc_got);
  a64_oc_s = 0;
  a64_replay_sp = 1;
  if (sigsetjmp(replay_jmp, 1) != 0) {
    in_replay = 0;
    CHECK(a64_replay_sp % 16 == 0, "O", "sp not 16-byte aligned at the replayed callee's entry");
    return 0;
  }
  in_replay = 1;
  a64_replay((void *)c->fn, &st);
  in_replay = 0;
  CHECK(a64_replay_sp % 16 == 0, "O", "sp not 16-byte aligned at the replayed callee's entry");
  return !cmpmask(a64_oc_got, v, c->size, c->mask) && a64_oc_s == sent;
}

static const char *kind_name(int kind, int base, int n, char *buf, size_t sz) {
  switch (kind) {
  case L_NONE: snprintf(buf, sz, "none"); break;
  case L_FP: {
    char r = base == 4 ? 's' : base == 8 ? 'd' : 'q';
    if (n == 1) snprintf(buf, sz, "FP lane %c0", r);
    else snprintf(buf, sz, "FP lanes %c0-%c%d", r, r, n - 1);
    break;
  }
  case L_GP: snprintf(buf, sz, "GP x0-x%d", n - 1); break;
  default: snprintf(buf, sz, "by reference in x0"); break;
  }
  return buf;
}

void a64_oracle(const struct oc_case *c) {
  int kinds[16], bases[16], ns[16], nc = 0;
  kinds[nc] = L_NONE; bases[nc] = 0; ns[nc++] = 0;
  if (c->size > 0) {
    for (int base = 4; base <= 16; base *= 2)
      if (c->size % base == 0 && c->size / base <= 4) {
        kinds[nc] = L_FP; bases[nc] = base; ns[nc++] = c->size / base;
      }
    if (c->size <= 64) { kinds[nc] = L_GP; bases[nc] = 8; ns[nc++] = (c->size + 7) / 8; }
    kinds[nc] = L_REF; bases[nc] = 0; ns[nc++] = 1;
  }
  int ok = -1, nok = 0;
  char buf[64], what[256];
  /* No value byte, but a nonzero size: every location "recovers" the value, so only the
     sentinel tells them apart, by how far each advances the GP cursor (FP lanes and none: 0,
     GP: n, by reference: 1). Exactly one advance must succeed: 0 is FP lanes, which the
     classifier must refuse; otherwise it must accept with that many GP registers. */
  int blank = c->size > 0;
  for (size_t i = 0; i < c->size; i++) if (c->mask[i]) blank = 0;
  if (blank) {
    unsigned advs = 0;
    for (int i = 0; i < nc; i++)
      if (replay(c, kinds[i], bases[i], ns[i], 0) && replay(c, kinds[i], bases[i], ns[i], 1))
        advs |= 1u << (kinds[i] == L_GP ? ns[i] : kinds[i] == L_REF ? 1 : 0);
    int nadv = __builtin_popcount(advs), adv = advs ? __builtin_ctz(advs) : -1;
    if (nadv != 1) {
      snprintf(what, sizeof what, "%s (no value byte): %s GP advances by the GCC callee, not "
               "exactly one", c->name, nadv ? "several" : "no");
      CHECK(0, "O", what);
      return;
    }
    if (adv == 0) {
      n_refused++;
      printf("O: %s refused (GCC: no GP register, so FP lanes; no value byte)\n", c->name);
      snprintf(what, sizeof what, "%s: GCC consumes FP lanes, but the classifier accepts it", c->name);
      CHECK(c->verdict == OC_FP, "O", what);
      return;
    }
    n_accepted++;
    int k = c->verdict == OC_GP ? c->k : c->verdict == OC_REF ? 1 : -1;
    snprintf(what, sizeof what, "%s (no value byte): GCC advances the GP cursor by %d, but the "
             "classifier %s", c->name, adv, c->verdict == OC_FP ? "refuses it" : "predicts another");
    CHECK(k == adv, "O", what);
    return;
  }
  for (int i = 0; i < nc; i++)
    if (replay(c, kinds[i], bases[i], ns[i], 0) && replay(c, kinds[i], bases[i], ns[i], 1)) {
      if (ok < 0) ok = i;
      nok++;
    }
  if (nok != 1) {
    snprintf(what, sizeof what, "%s: %d locations consumed by the GCC callee, not exactly one",
             c->name, nok);
    CHECK(0, "O", what);
    return;
  }
  int kind = kinds[ok], n = ns[ok];
  kind_name(kind, bases[ok], n, buf, sizeof buf);
  if (kind == L_FP) {
    n_refused++;
    printf("O: %s refused (GCC: %s)\n", c->name, buf);
    snprintf(what, sizeof what, "%s: GCC consumes %s, but the classifier accepts it", c->name, buf);
    CHECK(c->verdict == OC_FP, "O", what);
    return;
  }
  n_accepted++;
  snprintf(what, sizeof what, "%s: GCC consumes %s, but the classifier %s", c->name, buf,
           c->verdict == OC_FP ? "refuses it" : "predicts another location");
  int want = kind == L_NONE ? OC_NONE : kind == L_GP ? OC_GP : OC_REF;
  CHECK(c->verdict == want && (want != OC_GP || c->k == n), "O", what);
}

int run_all(void);

/* a64_bstub and a64_rec copy A64_STK bytes from above their entry sp: keep that much stack above
   every test. */
__attribute__((noinline)) static int run_deep(void) {
  volatile char pad[16384];
  pad[0] = 0;
  run_all();
  return pad[0];
}

static char altstack[1 << 16];

int main(void) {
  setvbuf(stdout, NULL, _IOLBF, 0);
  stack_t ss = {.ss_sp = altstack, .ss_size = sizeof altstack, .ss_flags = 0};
  sigaltstack(&ss, NULL);
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_signal;
  sa.sa_flags = SA_SIGINFO | SA_ONSTACK | SA_NODEFER;
  sigaction(SIGSEGV, &sa, NULL);
  sigaction(SIGBUS, &sa, NULL);
  sigaction(SIGILL, &sa, NULL);
  sigaction(SIGTRAP, &sa, NULL);
  run_deep();
  printf("oracle: %d candidates with a float member, %d refused (GCC consumes FP lanes), "
         "%d accepted\n", n_refused + n_accepted, n_refused, n_accepted);
  printf("%d checks, %d failures\n", checks, failures);
  return failures != 0;
}
