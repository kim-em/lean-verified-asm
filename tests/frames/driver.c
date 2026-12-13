/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * Frames harness driver: runs every generated function (frames_cases.h, from frames-gen)
 * through frames_call and checks
 *   - the callee-saved registers survive the call;
 *   - the function's own checks (slot patterns and alignment, dynamic allocations and their
 *     alignment, %rsp after each release against an independent copy) pass;
 *   - the helpers frames_helper0..4 (taking exactly 0..4 stack arguments) are reached the
 *     expected number of times, with a 16-byte aligned stack and the expected stack arguments;
 *   - functions with an early epilogue run again with frames_zero set, so the early return is
 *     taken: before any helper call or trap, with the callee-saved registers and %rsp
 *     restored;
 *   - the first run of each case is on the main stack with the SIGILL handler on that stack
 *     too, so the kernel writes its signal frame just below the 128-byte red zone: a red-zone
 *     frame whose slots survive the trap is really outside the signal frame. The probe runs
 *     use an alternate signal stack. The handler checks which stack it runs on against the
 *     mode;
 *   - _Unwind_Backtrace unwinds through the generated function into frames_call (with the
 *     callee-saved registers recovered there through the generated CFI) and on to main, both
 *     from frames_helper and from a SIGILL handler for the generated `ud2` traps (so leaf and
 *     red-zone frames are unwound at run time too);
 *   - stack-clash probing: each case runs again on a fresh mmap'd stack. Every page between
 *     the deepest stack address the generated function uses (frames_low, which it records)
 *     and its entry must have been touched (mincore), so no page was skipped. Then, for each
 *     such page, the case runs once more on a fresh stack with that page made a guard page
 *     (PROT_NONE): the guard must fault before any page below it has been touched, so the
 *     stack is touched in order, a page at a time, as probing requires;
 *   - oversized dynamic allocations (gen_ovf0, gen_ovf1) trap before moving %rsp; any other
 *     trap than the generated in-line ones (xorl %eax, %eax; ud2) stops the driver with a
 *     failure;
 *   - the function returns with %rsp as before the call (trampoline), also when it returns
 *     with dynamic blocks still allocated (the generator's live cases).
 */
#define _GNU_SOURCE
#include <alloca.h>
#include <setjmp.h>
#include <signal.h>
#include <sys/mman.h>
#include <unistd.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ucontext.h>
#include <unwind.h>

struct frames_case {
  void (*fn)(void);
  int calls;
  int traps;
  int early; /* has an early epilogue, taken when frames_zero is set */
};
#include "frames_cases.h"

extern void frames_call(void (*fn)(void), const uint64_t vals[6], uint64_t out[6]);

unsigned char frames_bad;
unsigned char frames_zero;
uint64_t frames_sp, frames_blk, frames_blk2, frames_low, frames_top;

static uint64_t cur_vals[6];
static int cur_case;
static int helper_calls, trap_count;
static int failures;
static void *outer_fn; /* the function the unwinder must reach after frames_call */
static int ovf_mode;
static void *ovf_fn;
static sigjmp_buf ovf_jmp;

/* DWARF numbers of %rbx, %rbp, %r12-%r15, in the order of vals. */
static const int dwarf_regs[6] = {3, 6, 12, 13, 14, 15};

struct unwind_state {
  int frame;
  int saw_gen, saw_call, saw_main;
  int regs_ok;
};

int main(int argc, char **argv);

/* Frames before the generated function (the helper or the signal handler, the signal
   trampoline) are skipped; after it come frames_call and then main. */
static _Unwind_Reason_Code unwind_cb(struct _Unwind_Context *ctx, void *arg) {
  struct unwind_state *st = arg;
  int before = 0;
  uintptr_t ip = _Unwind_GetIPInfo(ctx, &before);
  void *fn = _Unwind_FindEnclosingFunction((void *)(before ? ip : ip - 1));
  if (fn == (void *)frames_cases[cur_case].fn) {
    st->saw_gen = 1;
  } else if (st->saw_gen && !st->saw_call) {
    if (fn == (void *)frames_call) {
      st->saw_call = 1;
      st->regs_ok = 1;
      for (int i = 0; i < 6; i++)
        if (_Unwind_GetGR(ctx, dwarf_regs[i]) != cur_vals[i]) st->regs_ok = 0;
    } else {
      st->saw_call = -1;
    }
  } else if (fn == outer_fn) {
    st->saw_main = 1;
  }
  st->frame++;
  return st->frame > 64 ? _URC_END_OF_STACK : _URC_NO_REASON;
}

static void check_unwind(const char *from) {
  struct unwind_state st = {0};
  _Unwind_Backtrace(unwind_cb, &st);
  if (!st.saw_gen || st.saw_call != 1 || !st.regs_ok || !st.saw_main) {
    printf("case %d: unwinding from %s failed (gen %d, caller %d, regs %d, main %d)\n",
           cur_case, from, st.saw_gen, st.saw_call, st.regs_ok, st.saw_main);
    failures++;
  }
}

static uint64_t arg_value(long id, int i) { return 0x5a000000u + (uint64_t)id * 16 + i; }

static void helper_common(long id, int n, const long *s, uintptr_t cfa) {
  helper_calls++;
  if (id != cur_case) {
    printf("case %d: helper called with id %ld\n", cur_case, id);
    failures++;
  }
  for (int i = 0; i < n; i++)
    if ((uint64_t)s[i] != arg_value(id, i)) {
      printf("case %d: stack argument %d is %#lx\n", cur_case, i, (unsigned long)s[i]);
      failures++;
    }
  /* The CFA is %rsp at the call site. */
  if (cfa % 16 != 0) {
    printf("case %d: misaligned stack at call\n", cur_case);
    failures++;
  }
  check_unwind("a helper");
}

/* One helper per number of stack arguments, so every call passes exactly the arguments the
   callee's prototype declares (six register arguments, then n on the stack). */
#define REGS long id, long r1, long r2, long r3, long r4, long r5
#define UNUSED (void)r1; (void)r2; (void)r3; (void)r4; (void)r5
#define CFA ((uintptr_t)__builtin_dwarf_cfa())
void frames_helper0(REGS) { UNUSED; helper_common(id, 0, NULL, CFA); }
void frames_helper1(REGS, long s0) { UNUSED; long s[] = {s0}; helper_common(id, 1, s, CFA); }
void frames_helper2(REGS, long s0, long s1) {
  UNUSED; long s[] = {s0, s1}; helper_common(id, 2, s, CFA);
}
void frames_helper3(REGS, long s0, long s1, long s2) {
  UNUSED; long s[] = {s0, s1, s2}; helper_common(id, 3, s, CFA);
}
void frames_helper4(REGS, long s0, long s1, long s2, long s3) {
  UNUSED; long s[] = {s0, s1, s2, s3}; helper_common(id, 4, s, CFA);
}

static char altstack[1 << 16];
/* Which stack the SIGILL handler must run on, set by each kind of run independently of
   set_sigill: the interrupted stack in the main-stack runs, the alternate one in the probe
   runs (fresh stacks) and the overflow checks. */
static int expect_alt;

static void on_sigill(int sig, siginfo_t *info, void *uctx) {
  (void)sig; (void)info;
  ucontext_t *uc = uctx;
  /* The stack the handler actually runs on, from the address of a local. */
  char here;
  uintptr_t h = (uintptr_t)&here, alt = (uintptr_t)altstack;
  int on_alt = h >= alt && h < alt + sizeof altstack;
  if (on_alt != expect_alt) {
    printf("case %d: SIGILL handler ran on the %s stack, expected the %s one\n", cur_case,
           on_alt ? "alternate" : "interrupted", expect_alt ? "alternate" : "interrupted");
    failures++;
  }
  if (ovf_mode) {
    /* An oversized dynAlloc must trap in the function, with %rsp not yet moved. */
    void *fn = _Unwind_FindEnclosingFunction((void *)uc->uc_mcontext.gregs[REG_RIP]);
    if (fn != ovf_fn || (uint64_t)uc->uc_mcontext.gregs[REG_RSP] != frames_sp) {
      printf("%s: trapped at the wrong place or with %%rsp moved\n",
             ovf_mode == 1 ? "gen_ovf0" : "gen_ovf1");
      failures++;
    }
    siglongjmp(ovf_jmp, 1);
  }
  /* Only the generated in-line traps (`xorl %eax, %eax; ud2`, bytes 31 c0 0f 0b) resume.
     Any other ud2 (dynAlloc's overflow trap, say) must not fire outside the overflow checks:
     it is a failure, and the run stops there rather than resume. check_cfi.py models the same
     rule (no fall-through after another ud2). */
  const unsigned char *pc = (const unsigned char *)uc->uc_mcontext.gregs[REG_RIP];
  if (!(pc[-2] == 0x31 && pc[-1] == 0xc0 && pc[0] == 0x0f && pc[1] == 0x0b)) {
    printf("case %d: unexpected trap (not an in-line harness trap) at %p\n", cur_case,
           (void *)pc);
    fflush(stdout);
    _exit(1);
  }
  trap_count++;
  check_unwind("a trap");
  uc->uc_mcontext.gregs[REG_RIP] += 2; /* skip the ud2 */
}

static void run_case(int i, uint64_t *out) {
  frames_bad = 0;
  helper_calls = 0;
  trap_count = 0;
  frames_low = UINT64_MAX;
  frames_call(frames_cases[i].fn, cur_vals, out);
}

static void check_case_n(int i, const uint64_t *out, const char *mode, int calls, int traps) {
  for (int r = 0; r < 6; r++)
    if (out[r] != cur_vals[r]) {
      printf("case %d%s: callee-saved register (dwarf %d) not preserved\n", i, mode,
             dwarf_regs[r]);
      failures++;
    }
  if (frames_bad) {
    printf("case %d%s: slot, allocation or release check failed\n", i, mode);
    failures++;
  }
  if (helper_calls != calls) {
    printf("case %d%s: helper called %d times, expected %d\n", i, mode, helper_calls, calls);
    failures++;
  }
  if (trap_count != traps) {
    printf("case %d%s: %d traps, expected %d\n", i, mode, trap_count, traps);
    failures++;
  }
}

static void check_case(int i, const uint64_t *out, const char *mode) {
  check_case_n(i, out, mode, frames_cases[i].calls, frames_cases[i].traps);
}

/* Running a case on a fresh stack. */
#define STACK_SIZE (1 << 20)
static ucontext_t main_ctx, case_ctx;
static int ctx_case;
static uint64_t ctx_out[6];
static size_t ctx_pad; /* bytes of stack used before the case, to vary the entry's page offset */
static void ctx_entry(void) {
  char *volatile pad = alloca(ctx_pad);
  (void)pad;
  run_case(ctx_case, ctx_out);
}

static long page_size;
static char *stk;
static volatile int guard_mode;
static uintptr_t guard_lo;
static sigjmp_buf guard_jmp;
static int guard_result; /* 1 ok, 2 pages below touched, 3 fault elsewhere */

static int resident_below(uintptr_t hi) {
  size_t n = (hi - (uintptr_t)stk) / page_size;
  static unsigned char vec[STACK_SIZE / 4096 + 1];
  if (n == 0) return 0;
  if (mincore(stk, n * page_size, vec) != 0) { perror("mincore"); exit(2); }
  for (size_t k = 0; k < n; k++)
    if (vec[k] & 1) return 1;
  return 0;
}

static void on_sigsegv(int sig, siginfo_t *si, void *uctx) {
  (void)uctx;
  if (!guard_mode) {
    signal(sig, SIG_DFL);
    raise(sig);
    return;
  }
  uintptr_t a = (uintptr_t)si->si_addr;
  /* SI_KERNEL: the kernel could not write a signal frame (it would have hit the guard). */
  int at_guard = (a >= guard_lo && a < guard_lo + page_size) || si->si_code == SI_KERNEL;
  guard_result = !at_guard ? 3 : resident_below(guard_lo) ? 2 : 1;
  siglongjmp(guard_jmp, 1);
}

static void fresh_stack(void) {
  char *p = mmap(stk, STACK_SIZE, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | (stk ? MAP_FIXED : 0), -1, 0);
  if (p == MAP_FAILED) { perror("mmap"); exit(2); }
  stk = p;
  madvise(stk, STACK_SIZE, MADV_NOHUGEPAGE);
  getcontext(&case_ctx);
  case_ctx.uc_stack.ss_sp = stk;
  case_ctx.uc_stack.ss_size = STACK_SIZE;
  case_ctx.uc_link = &main_ctx;
  makecontext(&case_ctx, ctx_entry, 0);
}

static void probe_check_pad(int i, size_t pad) {
  long page = page_size;
  expect_alt = 1;
  ctx_pad = pad;
  fresh_stack();
  ctx_case = i;
  outer_fn = (void *)ctx_entry;
  swapcontext(&main_ctx, &case_ctx);
  check_case(i, ctx_out, " (fresh stack)");
  uintptr_t base = (uintptr_t)stk, low = frames_low, top = frames_top - 8;
  if (low < base || top >= base + STACK_SIZE || low > top) {
    printf("case %d: stack bounds out of range\n", i);
    failures++;
    return;
  }
  /* Every page strictly above the page of `low`, up to the page of the entry %rsp, must have
     been touched: the probes leave no untouched page. */
  uintptr_t first = (low / page + 1) * page, last = top / page * page;
  if (first > last) return;
  size_t n = (last - first) / page + 1;
  unsigned char vec[STACK_SIZE / 4096 + 1];
  if (mincore((void *)first, n * page, vec) != 0) { perror("mincore"); exit(2); }
  for (size_t k = 0; k < n; k++)
    if (!(vec[k] & 1)) {
      printf("case %d (pad %zu): stack page at entry-%lu untouched (probe skipped)\n", i, pad,
             (unsigned long)(top - (first + k * page)));
      failures++;
      return;
    }
  /* Guard each of those pages (below the entry's page) in turn. */
  for (uintptr_t g = first; g < last; g += page) {
    fresh_stack();
    if (mprotect((void *)g, page, PROT_NONE) != 0) { perror("mprotect"); exit(2); }
    guard_lo = g;
    guard_result = 0;
    guard_mode = 1;
    if (sigsetjmp(guard_jmp, 1) == 0) swapcontext(&main_ctx, &case_ctx);
    guard_mode = 0;
    if (guard_result != 1) {
      printf("case %d (pad %zu): guard page at entry-%lu: %s\n", i, pad,
             (unsigned long)(top - g),
             guard_result == 0 ? "never touched" :
             guard_result == 2 ? "a page below it was touched first (probe skipped)" :
                                 "fault outside the guard page");
      failures++;
      return;
    }
  }
}

/* The probe checks with the entry %rsp at four different offsets within its page. */
static void probe_check(int i) {
  int before = failures;
  for (size_t pad = 0; pad < 4096 && failures == before; pad += 1024)
    probe_check_pad(i, pad);
}

static void ovf_check(int which, void (*fn)(void)) {
  uint64_t out[6];
  ovf_mode = which;
  ovf_fn = (void *)fn;
  if (sigsetjmp(ovf_jmp, 1) == 0) {
    frames_call(fn, cur_vals, out);
    printf("gen_ovf%d: the oversized allocation did not trap\n", which - 1);
    failures++;
  }
  ovf_mode = 0;
}

/* The SIGILL handler on the alternate stack (for the probe runs, so the kernel's signal frames
   do not touch the case's stack and hide a skipped probe), or on the interrupted stack (for the
   main-stack runs, so a signal frame over the red zone would be caught by the slot checks). */
static void set_sigill(int onstack) {
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_sigill;
  sa.sa_flags = SA_SIGINFO | SA_NODEFER | (onstack ? SA_ONSTACK : 0);
  sigaction(SIGILL, &sa, NULL);
}

int main(int argc, char **argv) {
  (void)argc; (void)argv;
  setvbuf(stdout, NULL, _IOLBF, 0); /* keep the report if a case crashes */
  page_size = sysconf(_SC_PAGESIZE);
  stack_t ss = {.ss_sp = altstack, .ss_size = sizeof altstack, .ss_flags = 0};
  sigaltstack(&ss, NULL);
  struct sigaction sv;
  memset(&sv, 0, sizeof sv);
  sv.sa_sigaction = on_sigsegv;
  sv.sa_flags = SA_SIGINFO | SA_ONSTACK | SA_NODEFER;
  sigaction(SIGSEGV, &sv, NULL);
  uint64_t seed = 0x9e3779b97f4a7c15ull;
  for (int i = 0; i < FRAMES_NCASES; i++) {
    cur_case = i;
    for (int r = 0; r < 6; r++) {
      seed = seed * 6364136223846793005ull + 1442695040888963407ull;
      cur_vals[r] = seed;
    }
    uint64_t out[6];
    outer_fn = (void *)main;
    set_sigill(0);
    expect_alt = 0;
    run_case(i, out);
    check_case(i, out, "");
    if (frames_cases[i].early) {
      /* The early epilogue comes before every helper call and trap. */
      frames_zero = 1;
      run_case(i, out);
      frames_zero = 0;
      check_case_n(i, out, " (early return)", 0, 0);
    }
    set_sigill(1);
    probe_check(i);
  }
  if (stk) munmap(stk, STACK_SIZE);
  expect_alt = 1;
  ovf_check(1, gen_ovf0);
  ovf_check(2, gen_ovf1);
  printf("frames: %d cases, %d failures\n", FRAMES_NCASES, failures);
  return failures != 0;
}
