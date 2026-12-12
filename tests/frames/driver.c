/*
 * Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
 * Released under the MIT licence, see the LICENSE file.
 *
 * Frames harness driver: runs every generated function (frames_cases.h, from frames-gen)
 * through frames_call and checks
 *   - the callee-saved registers survive the call;
 *   - the function's own checks (slot patterns and alignment, dynamic allocations) pass;
 *   - for non-leaf functions, frames_helper is reached with a 16-byte aligned stack, and
 *     _Unwind_Backtrace unwinds from it through the generated function into frames_call
 *     (with the callee-saved registers recovered there through the generated CFI) and on to
 *     main.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <unwind.h>

struct frames_case {
  void (*fn)(void);
  int leaf;
};
#include "frames_cases.h"

extern void frames_call(void (*fn)(void), const uint64_t vals[6], uint64_t out[6]);

unsigned char frames_bad;
unsigned char frames_zero;

static uint64_t cur_vals[6];
static int cur_case;
static int helper_calls;
static int failures;

/* DWARF numbers of %rbx, %rbp, %r12-%r15, in the order of vals. */
static const int dwarf_regs[6] = {3, 6, 12, 13, 14, 15};

struct unwind_state {
  int frame;
  int saw_gen, saw_call, saw_main;
  int regs_ok;
};

int main(int argc, char **argv);

static _Unwind_Reason_Code unwind_cb(struct _Unwind_Context *ctx, void *arg) {
  struct unwind_state *st = arg;
  uintptr_t ip = _Unwind_GetIP(ctx);
  void *fn = _Unwind_FindEnclosingFunction((void *)(ip - 1));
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

void frames_helper(int id) {
  helper_calls++;
  if (id != cur_case) {
    printf("case %d: helper called with id %d\n", cur_case, id);
    failures++;
  }
  /* The CFA is %rsp at the call site. */
  if ((uintptr_t)__builtin_dwarf_cfa() % 16 != 0) {
    printf("case %d: misaligned stack at call\n", cur_case);
    failures++;
  }
  struct unwind_state st = {0};
  _Unwind_Backtrace(unwind_cb, &st);
  if (!st.saw_gen || st.saw_call != 1 || !st.regs_ok || !st.saw_main) {
    printf("case %d: unwinding failed (gen %d, caller %d, regs %d, main %d)\n", cur_case,
           st.saw_gen, st.saw_call, st.regs_ok, st.saw_main);
    failures++;
  }
}

int main(int argc, char **argv) {
  (void)argc; (void)argv;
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
    frames_call(frames_cases[i].fn, cur_vals, out);
    for (int r = 0; r < 6; r++)
      if (out[r] != cur_vals[r]) {
        printf("case %d: callee-saved register (dwarf %d) not preserved\n", i, dwarf_regs[r]);
        failures++;
      }
    if (frames_bad) {
      printf("case %d: slot or allocation check failed\n", i);
      failures++;
    }
    if (helper_calls != (frames_cases[i].leaf ? 0 : 1)) {
      printf("case %d: helper called %d times\n", i, helper_calls);
      failures++;
    }
  }
  printf("frames: %d cases, %d failures\n", FRAMES_NCASES, failures);
  return failures != 0;
}
