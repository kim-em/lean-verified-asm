/*
 * Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
 * Released under the MIT licence, see the LICENSE file.
 *
 * Frames harness driver: runs every generated function (frames_cases.h, from frames-gen)
 * through frames_call and checks
 *   - the callee-saved registers survive the call;
 *   - the function's own checks (slot patterns and alignment, dynamic allocations and their
 *     alignment, %rsp after each release against an independent copy) pass;
 *   - frames_helper is reached the expected number of times, with a 16-byte aligned stack and
 *     the expected stack-passed arguments;
 *   - _Unwind_Backtrace unwinds through the generated function into frames_call (with the
 *     callee-saved registers recovered there through the generated CFI) and on to main, both
 *     from frames_helper and from a SIGILL handler for the generated `ud2` traps (so leaf and
 *     red-zone frames are unwound at run time too).
 */
#define _GNU_SOURCE
#include <signal.h>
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
};
#include "frames_cases.h"

extern void frames_call(void (*fn)(void), const uint64_t vals[6], uint64_t out[6]);

unsigned char frames_bad;
unsigned char frames_zero;
uint64_t frames_sp, frames_blk;

static uint64_t cur_vals[6];
static int cur_case;
static int helper_calls, trap_count;
static int failures;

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
  } else if (fn == (void *)main) {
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

void frames_helper(long id, long nargs, long r2, long r3, long r4, long r5, long s0, long s1,
                   long s2, long s3) {
  (void)r2; (void)r3; (void)r4; (void)r5;
  helper_calls++;
  if (id != cur_case) {
    printf("case %d: helper called with id %ld\n", cur_case, id);
    failures++;
  }
  long s[4] = {s0, s1, s2, s3};
  for (int i = 0; i < nargs && i < 4; i++)
    if ((uint64_t)s[i] != arg_value(id, i)) {
      printf("case %d: stack argument %d is %#lx\n", cur_case, i, (unsigned long)s[i]);
      failures++;
    }
  /* The CFA is %rsp at the call site. */
  if ((uintptr_t)__builtin_dwarf_cfa() % 16 != 0) {
    printf("case %d: misaligned stack at call\n", cur_case);
    failures++;
  }
  check_unwind("frames_helper");
}

static void on_sigill(int sig, siginfo_t *info, void *uctx) {
  (void)sig; (void)info;
  ucontext_t *uc = uctx;
  trap_count++;
  check_unwind("a trap");
  uc->uc_mcontext.gregs[REG_RIP] += 2; /* skip the ud2 */
}

int main(int argc, char **argv) {
  (void)argc; (void)argv;
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_sigill;
  sa.sa_flags = SA_SIGINFO;
  sigaction(SIGILL, &sa, NULL);
  uint64_t seed = 0x9e3779b97f4a7c15ull;
  for (int i = 0; i < FRAMES_NCASES; i++) {
    cur_case = i;
    for (int r = 0; r < 6; r++) {
      seed = seed * 6364136223846793005ull + 1442695040888963407ull;
      cur_vals[r] = seed;
    }
    uint64_t out[6];
    frames_bad = 0;
    helper_calls = 0;
    trap_count = 0;
    frames_call(frames_cases[i].fn, cur_vals, out);
    for (int r = 0; r < 6; r++)
      if (out[r] != cur_vals[r]) {
        printf("case %d: callee-saved register (dwarf %d) not preserved\n", i, dwarf_regs[r]);
        failures++;
      }
    if (frames_bad) {
      printf("case %d: slot, allocation or release check failed\n", i);
      failures++;
    }
    if (helper_calls != frames_cases[i].calls) {
      printf("case %d: helper called %d times, expected %d\n", i, helper_calls,
             frames_cases[i].calls);
      failures++;
    }
    if (trap_count != frames_cases[i].traps) {
      printf("case %d: %d traps, expected %d\n", i, trap_count, frames_cases[i].traps);
      failures++;
    }
  }
  printf("frames: %d cases, %d failures\n", FRAMES_NCASES, failures);
  return failures != 0;
}
