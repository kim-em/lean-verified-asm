/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * AArch64 frames harness driver (milestone 17, step 17.8): runs every generated function
 * (frames_cases.h, from a64-frames-gen) through frames_call (trampoline.S) and checks
 *   - x19-x29 and sp preserved across the call, and x30 at return equal to the call's return
 *     address, from a snapshot frames_call wrote on this very call (out is poisoned before each
 *     call, and frames_call writes a marker after its snapshot); for a function returning by
 *     `retaa` (milestone 21, step 21.15), which authenticates x30 without writing it, x30 is the
 *     return address as `paciasp` signed it at entry: `pacia1716` of it with the entry sp as
 *     the modifier (the same key and modifier, so the same value);
 *   - the function's own checks (the argument registers and the general-purpose save area
 *     after the prologue, every slot's pattern and alignment, before and after each trap and
 *     call): a failed one executes `brk #0xbad`, reported here with its address;
 *   - the helpers frames_helper0..4 (taking exactly 0..4 stack arguments) are reached the
 *     expected number of times, with the expected stack arguments, and with sp 16-byte aligned
 *     at entry (QEMU user mode never faults on a misaligned sp, so this is checked explicitly);
 *   - the traps (`brk #0x7a1`, SIGTRAP; `udf #0x7a2`, SIGILL) and helper calls happen in the
 *     expected order (one sequence of events: the kind of each trap, and each call), each trap
 *     inside the case's own function (frames_sizes, from frames.s) and with sp 16-byte aligned
 *     in the ucontext; any other trap is a failure that stops the driver;
 *   - functions with an early epilogue run again with bit 0 of x8 set, so the early return is
 *     taken: before any helper call or trap, with x19-x29, x30 and sp as above;
 *   - _Unwind_Backtrace from every helper call and every trap goes through the generated
 *     function into frames_call, recovering x19-x29 there through the generated CFI, and on to
 *     the outermost frame of the run (main, or the entry of a run on its own stack);
 *   - SIGBUS (natively, a misaligned sp faults) and SIGSEGV are failures that stop the driver.
 *
 * Cases whose frame needs more than SMALL_STACK bytes (frames past 1 MiB and 2^24 bytes) run
 * on a stack of their own: mmap'd, sized from the case (the frame and its realignment gap, the
 * callees' 64 KiB, a signal margin and a guard page below it), pre-touched (milestone 17 makes
 * no stack-clash claim), and entered by makecontext, with the signal handlers on a sigaltstack.
 * The others run on the normal stack, with the handlers on the interrupted stack.
 *
 * Milestone 21 (step 21.15): a protected case starts its body with the protector trap
 * (`brk #0x7a3`, the event P), whose handler checks that the canary (at sp + canary) is glibc's
 * __stack_chk_guard; in a protected dynamic frame that address must be exactly x29 - 8, and the
 * placement trap (below) checks the canary there again, with the block live. Before each run of
 * a protected case the stack its frame will use is cleared, so that no canary an earlier run
 * stored can pass for this run's. Each protected case also runs in smash mode, normally and with
 * the early return: the handler of the protector trap (of the placement trap, with the block
 * live and sp below it, in a dynamic frame) flips a bit of the canary, and the exercised
 * epilogue's check must then call __stack_chk_fail, which this driver defines (the link
 * resolves the functions' calls to it): in smash mode it records the call and jumps back out of
 * the case; otherwise a call is a failure, which abandons the run. Its entry stub records sp
 * before any prologue of the driver's, which must be where the exercised epilogue has it: in a
 * dynamic frame with the block still live (the early return, or the last one of an alloca
 * frame), the recorded block's address - dynout; otherwise (a released block, or a static
 * frame) the body's sp, as at the protector trap. With --ra-control (run.sh's
 * RA-state control, whose frames.s has no .cfi_negate_ra_state), before the first signed case that traps or calls
 * whose signed return address differs from the unsigned one in this process (computed with
 * the same modifier, by a call of frames_noop from the same place), the driver prints
 * "ra-control: case N", the case where unwinding must then fail first (a fault inside
 * _Unwind_Backtrace is reported "during unwinding").
 *
 * A dynamic case's checks of its block fail by `brk #0xbae` ("a dynamic-block check failed"),
 * which abandons the run (the body would go on to write through the block's address),
 * and its placement ends with `brk #0xbaf`, where the driver checks x10 = sp + dynout and
 * records x10 as the block's address: at each trap, at the helper's entry and at the early
 * epilogue's entry (`brk #0xbb0`), sp must be that address - dynout, the outgoing area adjoining
 * the block. A block of at least a page runs on a stack of its own, with the page of its first
 * probe's address (entry sp - probe) inaccessible: the descent's `ldr xzr, [sp]` must fault on
 * it exactly once (the handler restores the page and the probe re-executes).
 *
 * Each run of a case (normal, early return, smash) starts with a line "run: case N MODE", so that
 * every report is the run's that printed it.
 *
 * `frames_test --sigbus-selftest` checks instead that a load through a misaligned sp raises
 * SIGBUS (natively only: run.sh skips it under QEMU, saying so).
 */
#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <ucontext.h>
#include <unistd.h>
#include <unwind.h>

struct frames_case {
  void (*fn)(void);
  const char *events;   /* in order: B for brk #0x7a1, U for udf #0x7a2, H for a helper call */
  int early;            /* has an early epilogue, taken when bit 0 of x8 is set */
  unsigned long need;   /* the stack the frame needs below its entry sp */
  int nargs;            /* the helper's stack arguments */
  int pac;              /* 0: unsigned; 1: paciasp, autiasp; ret; 2: paciasp, retaa */
  long canary;          /* protected: the canary's offset from sp at the protector trap; or -1 */
  long dynout;          /* dynamic: sp = block - dynout at every event and at the early
                           epilogue (the block's address recorded at its placement); or -1 */
  long probe;           /* a block of a page or more: the first page probe's address is
                           entry sp - probe (the page it is in must fault on it); or -1 */
  int released;         /* dynamic: 1 if the block is released before the last return (sp the
                           body base again), 0 if it is live there (alloca); or -1 */
};
#include "frames_cases.h"

#define HIDDEN __attribute__((visibility("hidden")))
extern void frames_call(void (*fn)(void), const uint64_t vals[11], uint64_t out[15],
                        const uint64_t args[9]) HIDDEN;
extern void frames_misalign(void) HIDDEN;
extern void frames_noop(void) HIDDEN;
extern const char frames_ret[] HIDDEN; /* frames_call's return address from fn */
uint64_t frames_top HIDDEN, *frames_out HIDDEN;
extern const uint64_t frames_sizes[] HIDDEN; /* each gen_f<i>'s size, from frames.s */
#define SNAPSHOT_MARKER 0x5eedu /* out[14], written by frames_call after the snapshot */

#define SMALL_STACK (256u << 10)
#define CALLEE_STACK (64u << 10)
#define SIGNAL_MARGIN (64u << 10)

static uint64_t cur_vals[11];
static int cur_case;
static const char *cur_mode = ""; /* the run's mode, as check_case prints it */
static int n_events, failures;
static char events[8]; /* the events seen, as in frames_case.events */

static void event(char e) {
  if (n_events < (int)sizeof events - 1) events[n_events] = e;
  n_events++;
}
static void *outer_fn; /* the outermost function the unwinder must reach */
static int smash;      /* smash mode: the protector trap corrupts the canary */
static int chk_calls;  /* the calls of __stack_chk_fail in this run */
static sigjmp_buf chk_jmp;
static sigjmp_buf dyn_jmp; /* a failed dynamic-block check, or a call of __stack_chk_fail
                              outside a smash run, abandons the run (run_case) */
static int ra_control, ra_announced;
static uint64_t dyn_block; /* the block's address, recorded at the placement trap (0: none) */
static uint64_t body_sp;   /* sp at the protector trap (0: none) */
static int cur_early;      /* the run takes the early return */
static uintptr_t probe_page; /* the page the first probe must fault on (0: not armed) */
static int probe_hits;     /* faults of a page probe on it */
static volatile int in_unwind; /* inside _Unwind_Backtrace: a fault there is an unwinding one */
extern uintptr_t __stack_chk_guard; /* glibc's guard, which the protected prologues store */

/* As in A64FramesGen: x_i's value in case id, and stack argument k's. */
static uint64_t reg_arg(int id, int i) { return 0x4000 + (uint64_t)(id * 9 + i) % 0x4000; }
static uint64_t stack_arg(int id, int k) { return 0x8000 + (uint64_t)(id * 5 + k) % 0x4000; }

struct unwind_state {
  int frame;
  int saw_gen, saw_call, saw_outer;
  int regs_ok;
};

int main(int argc, char **argv);

/* Frames before the generated function (the helper, or the handler and the signal trampoline)
   are skipped; after it comes frames_call, then the run's outer frames. */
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
      for (int r = 0; r < 11; r++)
        if (_Unwind_GetGR(ctx, 19 + r) != cur_vals[r]) st->regs_ok = 0;
    } else {
      st->saw_call = -1;
    }
  } else if (fn == outer_fn) {
    st->saw_outer = 1;
  }
  st->frame++;
  return st->frame > 64 ? _URC_END_OF_STACK : _URC_NO_REASON;
}

static void check_unwind(const char *from) {
  struct unwind_state st = {0};
  in_unwind = 1;
  _Unwind_Backtrace(unwind_cb, &st);
  in_unwind = 0;
  if (!st.saw_gen || st.saw_call != 1 || !st.regs_ok || !st.saw_outer) {
    printf("case %d: unwinding from %s failed (gen %d, frames_call %d, x19-x29 %d, outer %d)\n",
           cur_case, from, st.saw_gen, st.saw_call, st.regs_ok, st.saw_outer);
    failures++;
  }
}

/* A dynamic case's sp at an event: the recorded block's address - dynout, the outgoing area
   adjoining the live block. */
static void check_dyn_sp(uint64_t sp, const char *at) {
  long d = frames_cases[cur_case].dynout;
  if (d < 0) return;
  if (dyn_block == 0 || sp != dyn_block - (uint64_t)d) {
    printf("case %d%s: a dynamic-block check failed: sp %#lx at %s, not the block's %#lx - %ld\n",
           cur_case, cur_mode, (unsigned long)sp, at, (unsigned long)dyn_block, d);
    failures++;
  }
}

/* Reached from frames_helper<n> (trampoline.S) with its entry sp. */
HIDDEN void frames_helper_common(long id, long n, const uint64_t *sp) {
  event('H');
  check_dyn_sp((uint64_t)(uintptr_t)sp, "the helper's entry");
  if (id != cur_case) {
    printf("case %d: helper called with id %ld\n", cur_case, id);
    failures++;
  }
  if ((uintptr_t)sp % 16 != 0) {
    printf("case %d: sp %p not 16-byte aligned at the helper's entry\n", cur_case, (void *)sp);
    failures++;
  }
  if (n != frames_cases[cur_case].nargs) {
    printf("case %d: frames_helper%ld called, expected frames_helper%d\n", cur_case, n,
           frames_cases[cur_case].nargs);
    failures++;
  }
  for (int k = 0; k < n; k++)
    if (sp[k] != stack_arg(cur_case, k)) {
      printf("case %d: stack argument %d is %#lx\n", cur_case, k, (unsigned long)sp[k]);
      failures++;
    }
  check_unwind("a helper");
}

static char altstack[1 << 16];
static int expect_alt;
static sigjmp_buf bus_jmp;
static volatile int bus_mode;

static const char *fn_offset(uintptr_t pc, char *buf, size_t n) {
  void *fn = _Unwind_FindEnclosingFunction((void *)pc);
  if (fn == (void *)frames_cases[cur_case].fn)
    snprintf(buf, n, "gen_f%d+%#lx", cur_case, (unsigned long)(pc - (uintptr_t)fn));
  else
    snprintf(buf, n, "%p", (void *)pc);
  return buf;
}

static void on_trap(int sig, siginfo_t *info, void *uctx) {
  (void)info;
  ucontext_t *uc = uctx;
  uintptr_t pc = uc->uc_mcontext.pc;
  char where[64];
  char here;
  uintptr_t h = (uintptr_t)&here, alt = (uintptr_t)altstack;
  int on_alt = h >= alt && h < alt + sizeof altstack;
  if (on_alt != expect_alt) {
    printf("case %d: the trap handler ran on the %s stack, expected the %s one\n", cur_case,
           on_alt ? "alternate" : "interrupted", expect_alt ? "alternate" : "interrupted");
    failures++;
  }
  if (uc->uc_mcontext.sp % 16 != 0) {
    printf("case %d: sp %#llx not 16-byte aligned at the trap at %s\n", cur_case,
           (unsigned long long)uc->uc_mcontext.sp, fn_offset(pc, where, sizeof where));
    failures++;
  }
  uint32_t insn = *(const uint32_t *)pc;
  if (sig == SIGTRAP && insn == (0xd4200000u | (0xbad << 5))) {
    printf("case %d: a check failed at %s\n", cur_case, fn_offset(pc, where, sizeof where));
    failures++;
  } else if (sig == SIGTRAP && insn == (0xd4200000u | (0xbae << 5))) {
    printf("case %d%s: a dynamic-block check failed at %s\n", cur_case, cur_mode,
           fn_offset(pc, where, sizeof where));
    failures++;
    /* The block's address is not to be trusted (the body would write through it): the run is
       abandoned, back to run_case (check_case then reports the missing snapshot). */
    siglongjmp(dyn_jmp, 1);
  } else if (sig == SIGTRAP && insn == (0xd4200000u | (0xbaf << 5)) &&
             frames_cases[cur_case].dynout >= 0) {
    /* The block placed (its address in x10): recorded, once per run, after the driver's own
       check that it adjoins the outgoing area at sp. */
    uint64_t x10 = uc->uc_mcontext.regs[10];
    if (dyn_block != 0 || x10 != uc->uc_mcontext.sp + (uint64_t)frames_cases[cur_case].dynout) {
      printf("case %d%s: a dynamic-block check failed: block %#lx placed at sp %#llx (the run's "
             "%s)\n", cur_case, cur_mode, (unsigned long)x10,
             (unsigned long long)uc->uc_mcontext.sp, dyn_block ? "second" : "first");
      failures++;
      siglongjmp(dyn_jmp, 1);
    }
    dyn_block = x10;
    if (frames_cases[cur_case].canary >= 0) {
      /* A protected dynamic frame: the canary at x29 - 8 is still the guard with sp below the
         block, and a smash run corrupts it here. */
      uint64_t *canary = (uint64_t *)(uintptr_t)(uc->uc_mcontext.regs[29] - 8);
      if (*canary != (uint64_t)__stack_chk_guard) {
        printf("case %d%s: the canary at x29 - 8 is %#lx with the block live, not "
               "__stack_chk_guard %#lx\n", cur_case, cur_mode, (unsigned long)*canary,
               (unsigned long)__stack_chk_guard);
        failures++;
      }
      if (smash) *canary ^= 1;
    }
  } else if (sig == SIGTRAP && insn == (0xd4200000u | (0xbb0 << 5)) &&
             frames_cases[cur_case].dynout >= 0) {
    check_dyn_sp(uc->uc_mcontext.sp, "the early epilogue's entry");
  } else if (sig == SIGTRAP && insn == (0xd4200000u | (0x7a3 << 5)) &&
             frames_cases[cur_case].canary >= 0) {
    event('P');
    body_sp = uc->uc_mcontext.sp;
    check_unwind("the protector trap");
    uint64_t *canary = (uint64_t *)(uintptr_t)(uc->uc_mcontext.sp + frames_cases[cur_case].canary);
    int dyn = frames_cases[cur_case].dynout >= 0;
    if (dyn && (uintptr_t)canary != uc->uc_mcontext.regs[29] - 8) {
      printf("case %d%s: the canary at sp + %ld is not at x29 - 8 (x29 %#llx)\n", cur_case,
             cur_mode, frames_cases[cur_case].canary,
             (unsigned long long)uc->uc_mcontext.regs[29]);
      failures++;
    }
    if (*canary != (uint64_t)__stack_chk_guard) {
      printf("case %d%s: the canary at sp + %ld is %#lx, not __stack_chk_guard %#lx\n", cur_case,
             cur_mode, frames_cases[cur_case].canary, (unsigned long)*canary,
             (unsigned long)__stack_chk_guard);
      failures++;
    }
    /* A dynamic frame's canary is smashed with the block live (the placement trap). */
    if (smash && !dyn) *canary ^= 1;
  } else if ((sig == SIGTRAP && insn == (0xd4200000u | (0x7a1 << 5))) ||
             (sig == SIGILL && insn == 0x7a2)) {
    /* Counted only where it interrupts the generated function itself. */
    uintptr_t fn = (uintptr_t)frames_cases[cur_case].fn;
    if (pc < fn || pc - fn >= frames_sizes[cur_case]) {
      printf("case %d: a trap at %p, outside gen_f%d\n", cur_case, (void *)pc, cur_case);
      failures++;
    }
    event(sig == SIGTRAP ? 'B' : 'U');
    check_dyn_sp(uc->uc_mcontext.sp, "a trap");
    check_unwind("a trap");
  } else {
    printf("case %d: unexpected signal %d at %s (instruction %#x)\n", cur_case, sig,
           fn_offset(pc, where, sizeof where), insn);
    fflush(stdout);
    _exit(1);
  }
  uc->uc_mcontext.pc += 4;
}

static void on_fault(int sig, siginfo_t *info, void *uctx) {
  ucontext_t *uc = uctx;
  if (bus_mode && sig == SIGBUS) siglongjmp(bus_jmp, 1);
  uintptr_t a = (uintptr_t)info->si_addr, pc = uc->uc_mcontext.pc;
  uintptr_t fn = (uintptr_t)frames_cases[cur_case].fn;
  if (sig == SIGSEGV && probe_page != 0 && a - probe_page < (uintptr_t)sysconf(_SC_PAGESIZE) &&
      pc - fn < frames_sizes[cur_case] && *(const uint32_t *)pc == 0xf94003ffu /* ldr xzr, [sp] */ &&
      uc->uc_mcontext.sp == a) {
    /* The first page probe of the block's descent: the page is made accessible again and the
       probe re-executed. */
    mprotect((void *)probe_page, (size_t)sysconf(_SC_PAGESIZE), PROT_READ | PROT_WRITE);
    probe_page = 0;
    probe_hits++;
    return;
  }
  char where[64];
  printf("case %d: %s%s at %s (address %p, sp %#llx)\n", cur_case,
         sig == SIGBUS ? "SIGBUS (a misaligned sp?)" : "SIGSEGV",
         in_unwind ? " during unwinding" : "",
         fn_offset(uc->uc_mcontext.pc, where, sizeof where), info->si_addr,
         (unsigned long long)uc->uc_mcontext.sp);
  fflush(stdout);
  _exit(1);
}

static void handlers(int onstack) {
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_trap;
  sa.sa_flags = SA_SIGINFO | SA_NODEFER | (onstack ? SA_ONSTACK : 0);
  sigaction(SIGTRAP, &sa, NULL);
  sigaction(SIGILL, &sa, NULL);
  expect_alt = onstack;
}

/* PACIA1716 (a hint): x17 signed with key A and the modifier x16. */
static uint64_t pacia(uint64_t value, uint64_t modifier) {
  register uint64_t x17 __asm__("x17") = value;
  register uint64_t x16 __asm__("x16") = modifier;
  __asm__("hint #8" : "+r"(x17) : "r"(x16));
  return x17;
}

/* The stack protector's failure handler, for the generated functions: an entry stub stores
   its sp (the caller's at the call, before any prologue) in chk_sp, then frames_chk_fail. */
HIDDEN uint64_t chk_sp;
__asm__(".text\n"
        "\t.globl __stack_chk_fail\n"
        "\t.type __stack_chk_fail, %function\n"
        "\t.p2align 2\n"
        "__stack_chk_fail:\n"
        "\thint #34\n"
        "\tmov x16, sp\n"
        "\tadrp x17, chk_sp\n"
        "\tstr x16, [x17, :lo12:chk_sp]\n"
        "\tb frames_chk_fail\n"
        "\t.size __stack_chk_fail, .-__stack_chk_fail\n"
        "\t.previous\n");

HIDDEN void frames_chk_fail(void) {
  chk_calls++;
  /* sp where the exercised epilogue has it: below the live block (the early return, or the
     last return of an alloca frame), or the body's sp (a released block, or a static frame). */
  const struct frames_case *c = &frames_cases[cur_case];
  int live = c->dynout >= 0 && (cur_early || c->released == 0);
  uint64_t want = live ? dyn_block - (uint64_t)c->dynout : body_sp;
  if ((live ? dyn_block : body_sp) == 0 || chk_sp != want) {
    if (live)
      printf("case %d%s: __stack_chk_fail called with sp %#lx, not the live block's %#lx - %ld\n",
             cur_case, cur_mode, (unsigned long)chk_sp, (unsigned long)dyn_block, c->dynout);
    else
      printf("case %d%s: __stack_chk_fail called with sp %#lx, not the body's %#lx (at the "
             "protector trap)\n", cur_case, cur_mode, (unsigned long)chk_sp,
             (unsigned long)body_sp);
    failures++;
  }
  if (smash) siglongjmp(chk_jmp, 1);
  printf("case %d%s: __stack_chk_fail called outside a smash run\n", cur_case, cur_mode);
  failures++;
  siglongjmp(dyn_jmp, 1);
}

/* Zero n bytes of the stack below the caller's sp, where the case's frame will be (frames_call
   is called from the same frame). */
static __attribute__((noinline)) void clear_stack(size_t n) {
  unsigned char *pad = __builtin_alloca(n);
  memset(pad, 0, n);
  __asm__ volatile("" : : "r"(pad) : "memory"); /* the stores are kept */
}

static __attribute__((noinline)) void run_case(int i, int early, uint64_t *out) {
  /* Each run starts with its own line, so every report after it, tagged with the run's mode or
     not, is the run's (controls.py). */
  printf("run: case %d%s\n", i, cur_mode);
  uint64_t args[9];
  for (int r = 0; r < 8; r++) args[r] = reg_arg(i, r);
  args[8] = 0x8000 + (early ? 1 : 0);
  if (ra_control && !ra_announced && !early && frames_cases[i].pac != 0 &&
      frames_cases[i].events[0] != 0) {
    /* frames_top as the case's own call will set it (the same call, from the same place). */
    uint64_t scratch[15];
    frames_call(frames_noop, cur_vals, scratch, args);
    uint64_t ra = (uint64_t)(uintptr_t)frames_ret, sra = pacia(ra, frames_top);
    if (sra != ra) {
      printf("ra-control: case %d (signed %#lx, unsigned %#lx)\n", i, (unsigned long)sra,
             (unsigned long)ra);
      ra_announced = 1;
    } else {
      printf("ra-control: case %d's signed return address equals the unsigned one\n", i);
    }
  }
  n_events = 0;
  memset(events, 0, sizeof events);
  dyn_block = body_sp = chk_sp = 0;
  cur_early = early;
  long page = sysconf(_SC_PAGESIZE);
  if (frames_cases[i].canary >= 0) clear_stack(frames_cases[i].need + 1024);
  if (frames_cases[i].probe >= 0) {
    /* The page of the first probe's address, made inaccessible: the probe must fault on it. The
       case runs on its own (pre-touched) stack, and the handlers on the alternate one. */
    uint64_t scratch[15];
    frames_call(frames_noop, cur_vals, scratch, args);
    probe_page = (uintptr_t)(frames_top - (uint64_t)frames_cases[i].probe) & ~(uintptr_t)(page - 1);
    probe_hits = 0;
    if (mprotect((void *)probe_page, (size_t)page, PROT_NONE) != 0) { perror("mprotect"); exit(2); }
  }
  memset(out, 0xa5, 15 * sizeof *out); /* poisoned: a snapshot not written by this call fails */
  if (sigsetjmp(dyn_jmp, 0) == 0) frames_call(frames_cases[i].fn, cur_vals, out, args);
  if (frames_cases[i].probe >= 0) {
    if (probe_page != 0) {
      mprotect((void *)probe_page, (size_t)page, PROT_READ | PROT_WRITE);
      probe_page = 0;
    }
    if (probe_hits != 1) {
      printf("case %d%s: a dynamic-block check failed: the block's first page probe faulted %d "
             "times on its page, expected once\n", i, cur_mode, probe_hits);
      failures++;
    }
  }
}

static void check_case(int i, const uint64_t *out, const char *mode, const char *expected) {
  if (out[14] != SNAPSHOT_MARKER) {
    printf("case %d%s: frames_call returned without writing its snapshot\n", i, mode);
    failures++;
    return;
  }
  for (int r = 0; r < 11; r++)
    if (out[r] != cur_vals[r]) {
      printf("case %d%s: x%d not preserved (%#lx, expected %#lx)\n", i, mode, 19 + r,
             (unsigned long)out[r], (unsigned long)cur_vals[r]);
      failures++;
    }
  /* retaa leaves x30 signed: the return address signed at entry (sp = frames_top). */
  uint64_t ra = frames_cases[i].pac == 2 ? pacia(out[12], frames_top) : out[12];
  if (out[11] != ra) {
    printf("case %d%s: x30 is %#lx at return, not the %sreturn address %#lx\n", i, mode,
           (unsigned long)out[11], frames_cases[i].pac == 2 ? "signed " : "",
           (unsigned long)ra);
    failures++;
  }
  if (out[13] != frames_top) {
    printf("case %d%s: sp is %#lx after the call, not %#lx\n", i, mode, (unsigned long)out[13],
           (unsigned long)frames_top);
    failures++;
  }
  if (n_events != (int)strlen(expected) || strcmp(events, expected) != 0) {
    printf("case %d%s: %d events (%s), expected %d (%s)\n", i, mode, n_events, events,
           (int)strlen(expected), expected);
    failures++;
  }
}

/* A smash run: the canary corrupted at the protector trap; the epilogue must call
   __stack_chk_fail, after every event of the run. */
static void run_smash(int i, int early, const char *mode) {
  static uint64_t out[15];
  static char m[64];
  snprintf(m, sizeof m, "%s (smash%s)", mode, early ? ", early return" : "");
  cur_mode = m;
  chk_calls = 0;
  smash = 1;
  if (sigsetjmp(chk_jmp, 0) == 0) run_case(i, early, out);
  smash = 0;
  const char *expected = early ? "P" : frames_cases[i].events;
  if (chk_calls != 1 || n_events != (int)strlen(expected) || strcmp(events, expected) != 0) {
    printf("case %d%s (smash%s): __stack_chk_fail called %d times after %d events (%s), "
           "expected once after %s\n", i, mode, early ? ", early return" : "", chk_calls,
           n_events, events, expected);
    failures++;
  }
}

static void run_both(int i, const char *mode) {
  uint64_t out[15];
  cur_mode = mode;
  run_case(i, 0, out);
  check_case(i, out, mode, frames_cases[i].events);
  if (frames_cases[i].early) {
    /* The early epilogue comes before every helper call and trap (but the protector trap). */
    char m[64];
    snprintf(m, sizeof m, "%s (early return)", mode);
    cur_mode = m;
    run_case(i, 1, out);
    check_case(i, out, m, frames_cases[i].canary >= 0 ? "P" : "");
    cur_mode = mode;
  }
  if (frames_cases[i].canary >= 0) {
    run_smash(i, 0, mode);
    if (frames_cases[i].early) run_smash(i, 1, mode);
  }
  cur_mode = "";
}

/* A run on a stack of its own. */
static ucontext_t main_ctx, case_ctx;
static int ctx_case, ctx_ran;
static __attribute__((noinline)) void ctx_entry(void) {
  ctx_ran = 1;
  run_both(ctx_case, " (own stack)");
}

static void own_stack(int i) {
  long page = sysconf(_SC_PAGESIZE);
  size_t size = frames_cases[i].need + CALLEE_STACK + SIGNAL_MARGIN;
  size = (size + page - 1) / page * page;
  char *base = mmap(NULL, size + page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1,
                    0);
  if (base == MAP_FAILED) { perror("mmap"); exit(2); }
  if (mprotect(base, page, PROT_NONE) != 0) { perror("mprotect"); exit(2); }
  memset(base + page, 0x5a, size); /* pre-touched: no stack-clash probing in milestone 17 */
  if (getcontext(&case_ctx) != 0) { perror("getcontext"); exit(2); }
  case_ctx.uc_stack.ss_sp = base + page;
  case_ctx.uc_stack.ss_size = size;
  case_ctx.uc_link = &main_ctx;
  makecontext(&case_ctx, ctx_entry, 0);
  ctx_case = i;
  outer_fn = (void *)ctx_entry;
  handlers(1);
  ctx_ran = 0;
  if (swapcontext(&main_ctx, &case_ctx) != 0) { perror("swapcontext"); exit(2); }
  if (!ctx_ran) {
    printf("case %d: the run on its own stack never started\n", i);
    failures++;
  }
  munmap(base, size + page);
}

static int sigbus_selftest(void) {
  bus_mode = 1;
  if (sigsetjmp(bus_jmp, 1) == 0) {
    frames_misalign();
    bus_mode = 0;
    printf("sigbus self-test: FAILED: a load through a misaligned sp did not fault\n");
    return 1;
  }
  bus_mode = 0;
  printf("sigbus self-test: ok (a load through a misaligned sp raises SIGBUS)\n");
  return 0;
}

int main(int argc, char **argv) {
  setvbuf(stdout, NULL, _IOLBF, 0); /* keep the report if a case crashes */
  stack_t ss = {.ss_sp = altstack, .ss_size = sizeof altstack, .ss_flags = 0};
  sigaltstack(&ss, NULL);
  struct sigaction sv;
  memset(&sv, 0, sizeof sv);
  sv.sa_sigaction = on_fault;
  sv.sa_flags = SA_SIGINFO | SA_ONSTACK | SA_NODEFER;
  sigaction(SIGSEGV, &sv, NULL);
  sigaction(SIGBUS, &sv, NULL);
  if (argc == 2 && strcmp(argv[1], "--sigbus-selftest") == 0) return sigbus_selftest();
  ra_control = argc == 2 && strcmp(argv[1], "--ra-control") == 0;
  uint64_t seed = 0x9e3779b97f4a7c15ull;
  int own = 0;
  for (int i = 0; i < FRAMES_NCASES; i++) {
    cur_case = i;
    for (int r = 0; r < 11; r++) {
      seed = seed * 6364136223846793005ull + 1442695040888963407ull;
      cur_vals[r] = seed;
    }
    if (frames_cases[i].need > SMALL_STACK || frames_cases[i].probe >= 0) {
      own_stack(i);
      own++;
    } else {
      outer_fn = (void *)main;
      handlers(0);
      run_both(i, "");
    }
  }
  printf("frames: %d cases (%d on their own stacks), %d failures\n", FRAMES_NCASES, own, failures);
  return failures != 0;
}
