/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * AArch64 blocks harness driver (milestone 19, step 19.6; tests/aarch64/blocks/run.sh). For each
 * generated case (blocks_cases.h, from a64-blocks-gen) and each of its runs:
 *   - the arena: 4096 bytes in a mapping with an inaccessible guard page on each side. A case
 *     runs twice, once with the arena against the low guard (arena[-1] faults) and once against
 *     the high one (arena[4096] faults), so an operand the generator put against an end of the
 *     arena has a guard right next to it; a fill-is-base case runs once, in the low arena at the
 *     fixed address LOW_ARENA (its displacement holds the address);
 *   - fill the whole mapping between the guards with random bytes (the source bytes and the
 *     canaries), and compute the expected contents with GCC's memcpy or memset;
 *   - set x0-x29 to random values, the base registers (or sp) to the operand addresses minus
 *     the displacements, a fill register to the fill byte replicated eight times, and NZCV to a
 *     random value in the first run and its complement in the second (so a block that writes
 *     any constant to a flag fails in one of them);
 *   - run the block (blocks_call, trampoline.S), with SIGSEGV and SIGBUS caught (on an
 *     alternate stack, since sp may point anywhere): a fault fails the run;
 *   - check: the mapping equals the expected contents (destination written, source unchanged,
 *     every canary intact), each of x0-x29 outside the case's clobbers is unchanged, NZCV is
 *     unchanged (no block clobbers it), sp after the call is the sp the block was entered with,
 *     and that sp was 16-byte aligned and, for an sp base, the value the case needs.
 * Each run counts its checks: one for sp at the call and one for the fault, then (without a
 * fault) one for the memory, one per register outside the clobbers, and one each for NZCV and sp
 * after the call, so 35 minus the number of clobbers. run.sh computes the total from the
 * inventory.
 *
 * Usage: blocks_test SEED [LIMIT [sp]] runs every case (the first LIMIT; with `sp`, every sp base
 * is off by 8, which the sp check must catch: run.sh's self-test), prints a line per failed
 * check, `FAIL case I run R [CLASS] (DESC): ...`, CLASS being fault, memory, reg, nzcv, sp or
 * spcall, and the summary `blocks: C cases, R runs, K checks, F failures`; exits 1 on a failure.
 * `blocks_test --sigbus-selftest` checks that a load through a misaligned sp raises SIGBUS
 * (natively only; run.sh skips it under QEMU, saying so).
 */
#include <setjmp.h>
#include <stdarg.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

struct blocks_case {
  void (*fn)(void);
  int kind; /* 0: copy, 1: set */
  int n;
  int src_reg; /* -1: none (a set), 31: sp */
  long long src_disp;
  int src_off;
  int dst_reg;
  long long dst_disp;
  int dst_off;
  int fill_reg; /* -1: no register fill */
  int fill;
  unsigned clobbers; /* bit i: x_i */
  int low; /* the low arena at LOW_ARENA, run once */
  const char *desc;
};

#include "blocks_cases.h"

#define NREGS 30
#define SP_REG 31
#define ARENA 4096
#define LOW_ARENA 0x10000000UL

void blocks_call(void);
void blocks_misalign(void);
void (*blocks_fn)(void);
uint64_t blocks_in[NREGS], blocks_out[NREGS + 2];
uint64_t blocks_nzcv_in, blocks_sp_in, blocks_sp_call, blocks_saved_sp;
uint32_t blocks_use_sp;

static long page;
static size_t rw; /* the accessible bytes of a mapping: ARENA rounded up to pages */
static unsigned char *region[3], *arena_at[3], *expected;

static uint64_t rng;
static uint64_t next(void) {
  rng ^= rng << 13;
  rng ^= rng >> 7;
  rng ^= rng << 17;
  return rng;
}

static sigjmp_buf jb;
static volatile sig_atomic_t in_block, bus_mode;
static volatile uintptr_t fault_addr, fault_pc;
static char altstack[1 << 16];

static void on_fault(int sig, siginfo_t *info, void *uctx) {
  ucontext_t *uc = uctx;
  if (!in_block && !bus_mode) {
    printf("blocks: signal %d outside a block, at pc %#llx\n", sig,
           (unsigned long long)uc->uc_mcontext.pc);
    fflush(stdout);
    _exit(2);
  }
  fault_addr = (uintptr_t)info->si_addr;
  fault_pc = (uintptr_t)uc->uc_mcontext.pc;
  siglongjmp(jb, sig);
}

/* A mapping of `rw` bytes between two guard pages, at `at` (MAP_FIXED_NOREPLACE) or anywhere. */
static unsigned char *guarded(uintptr_t at) {
  size_t total = rw + 2 * (size_t)page;
  int fl = MAP_PRIVATE | MAP_ANONYMOUS | (at ? MAP_FIXED_NOREPLACE : 0);
  unsigned char *base = mmap((void *)(at ? at - (uintptr_t)page : 0), total,
                             PROT_READ | PROT_WRITE, fl, -1, 0);
  if (base == MAP_FAILED || (at && base != (unsigned char *)(at - (uintptr_t)page))) {
    printf("blocks: cannot map an arena%s\n", at ? " at LOW_ARENA" : "");
    exit(2);
  }
  if (mprotect(base, (size_t)page, PROT_NONE) != 0 ||
      mprotect(base + page + rw, (size_t)page, PROT_NONE) != 0) {
    perror("mprotect");
    exit(2);
  }
  return base + page;
}

static long long checks;
static int break_sp; /* the self-test of the sp check: an sp base off by 8 */
static int failures, cur_failed;

static void fail(int i, int run, const char *cls, const char *fmt, ...)
    __attribute__((format(printf, 4, 5)));
static void fail(int i, int run, const char *cls, const char *fmt, ...) {
  va_list ap;
  printf("FAIL case %d run %d [%s] (%s): ", i, run, cls, blocks_cases[i].desc);
  va_start(ap, fmt);
  vprintf(fmt, ap);
  va_end(ap);
  printf("\n");
  cur_failed = 1;
}

/* Put v in the base register `reg`; a register (or sp) already given a value must get the same
   one (one base for both operands). */
static int assign(int reg, uint64_t v, int *have, uint64_t *sp_val) {
  if (reg == SP_REG) {
    if (blocks_use_sp && *sp_val != v) return 0;
    blocks_use_sp = 1;
    *sp_val = v;
    return 1;
  }
  if (have[reg] && blocks_in[reg] != v) return 0;
  have[reg] = 1;
  blocks_in[reg] = v;
  return 1;
}

static __attribute__((noinline)) int call_block(void) {
  int sig = sigsetjmp(jb, 1);
  if (sig == 0) {
    in_block = 1;
    blocks_call();
    in_block = 0;
    return 0;
  }
  in_block = 0;
  return sig;
}

/* One run of case i in arena k (0: low guard, 1: high guard, 2: LOW_ARENA). */
static void run(int i, int k, int run_no, uint64_t seed, unsigned nzcv4) {
  const struct blocks_case *c = &blocks_cases[i];
  unsigned char *reg = region[k], *a = arena_at[k];
  size_t at = (size_t)(a - reg);
  rng = (seed * 1000003ULL + (uint64_t)i) * 4 + 2 * (uint64_t)run_no + 1;
  for (int r = 0; r < 20; r++) next();
  for (size_t b = 0; b < rw; b++) reg[b] = (unsigned char)next();
  memcpy(expected, reg, rw);
  if (c->kind == 0)
    memcpy(expected + at + c->dst_off, expected + at + c->src_off, (size_t)c->n);
  else
    memset(expected + at + c->dst_off, c->fill, (size_t)c->n);
  int have[NREGS] = {0};
  for (int r = 0; r < NREGS; r++) blocks_in[r] = next();
  uint64_t rep = 0x0101010101010101ULL * (uint64_t)(unsigned char)c->fill;
  if (c->kind == 1 && c->fill_reg >= 0) {
    blocks_in[c->fill_reg] = rep;
    have[c->fill_reg] = 1;
  }
  blocks_use_sp = 0;
  uint64_t sp_val = 0;
  int ok = 1;
  if (c->kind == 0)
    ok &= assign(c->src_reg, (uint64_t)(uintptr_t)(a + c->src_off) - (uint64_t)c->src_disp, have,
                 &sp_val);
  ok &= assign(c->dst_reg, (uint64_t)(uintptr_t)(a + c->dst_off) - (uint64_t)c->dst_disp, have,
               &sp_val);
  if (!ok) {
    fail(i, run_no, "setup", "inconsistent base or fill registers");
    return;
  }
  blocks_sp_in = sp_val;
  blocks_nzcv_in = (uint64_t)(nzcv4 & 0xf) << 28;
  blocks_fn = c->fn;
  memset(blocks_out, 0xa5, sizeof blocks_out);
  blocks_sp_call = 1; /* poisoned: misaligned */
  if (break_sp && blocks_use_sp) blocks_sp_in += 8;
  int sig = call_block();
  /* sp at the call: recorded by the trampoline before the call, so checked even after a
     fault. */
  checks++;
  if (blocks_sp_call % 16 != 0 || (blocks_use_sp && blocks_sp_call != sp_val))
    fail(i, run_no, "spcall", "entered with sp %#llx (wanted %s%#llx, 16-byte aligned)",
         (unsigned long long)blocks_sp_call, blocks_use_sp ? "" : "any, ",
         (unsigned long long)sp_val);
  checks++;
  if (sig != 0) {
    long off = (long)(fault_pc - (uintptr_t)c->fn);
    fail(i, run_no, "fault", "signal %d at %s+%ld, address %p (arena %p)", sig,
         off >= 0 && off < 65536 ? "the block" : "?", off, (void *)fault_addr, (void *)a);
    return;
  }
  checks++;
  if (memcmp(reg, expected, rw) != 0) {
    size_t b = 0;
    while (reg[b] == expected[b]) b++;
    fail(i, run_no, "memory", "arena[%ld] (src %d, dst %d, n %d) is %02x, expected %02x",
         (long)b - (long)at, c->src_off, c->dst_off, c->n, reg[b], expected[b]);
  }
  for (int r = 0; r < NREGS; r++) {
    if (c->clobbers >> r & 1) continue;
    checks++;
    if (blocks_out[r] != blocks_in[r])
      fail(i, run_no, "reg", "x%d changed: %#llx, was %#llx", r,
           (unsigned long long)blocks_out[r], (unsigned long long)blocks_in[r]);
  }
  checks++;
  if ((blocks_out[NREGS] & 0xf0000000ULL) != blocks_nzcv_in)
    fail(i, run_no, "nzcv", "NZCV changed: %#llx, was %#llx",
         (unsigned long long)(blocks_out[NREGS] & 0xf0000000ULL),
         (unsigned long long)blocks_nzcv_in);
  checks++;
  if (blocks_out[NREGS + 1] != blocks_sp_call)
    fail(i, run_no, "sp", "sp moved: %#llx, entered with %#llx",
         (unsigned long long)blocks_out[NREGS + 1], (unsigned long long)blocks_sp_call);
}

static int sigbus_selftest(void) {
  bus_mode = 1;
  if (sigsetjmp(jb, 1) == 0) {
    blocks_misalign();
    bus_mode = 0;
    printf("sigbus self-test: FAILED: a load through a misaligned sp did not fault\n");
    return 1;
  }
  bus_mode = 0;
  printf("sigbus self-test: ok (a load through a misaligned sp raises SIGBUS)\n");
  return 0;
}

int main(int argc, char **argv) {
  setvbuf(stdout, NULL, _IOLBF, 0);
  stack_t ss = {.ss_sp = altstack, .ss_size = sizeof altstack, .ss_flags = 0};
  if (sigaltstack(&ss, NULL) != 0) {
    perror("sigaltstack");
    return 2;
  }
  struct sigaction sv;
  memset(&sv, 0, sizeof sv);
  sv.sa_sigaction = on_fault;
  sv.sa_flags = SA_SIGINFO | SA_ONSTACK | SA_NODEFER;
  sigaction(SIGSEGV, &sv, NULL);
  sigaction(SIGBUS, &sv, NULL);
  if (argc == 2 && strcmp(argv[1], "--sigbus-selftest") == 0) return sigbus_selftest();
  uint64_t seed = argc > 1 ? strtoull(argv[1], 0, 10) : 1;
  int limit = argc > 2 ? atoi(argv[2]) : BLOCKS_NCASES;
  break_sp = argc > 3 && strcmp(argv[3], "sp") == 0;
  if (limit > BLOCKS_NCASES) limit = BLOCKS_NCASES;
  page = sysconf(_SC_PAGESIZE);
  rw = ((size_t)ARENA + (size_t)page - 1) / (size_t)page * (size_t)page;
  region[0] = guarded(0);
  region[1] = guarded(0);
  region[2] = guarded(LOW_ARENA);
  arena_at[0] = region[0];
  arena_at[1] = region[1] + rw - ARENA;
  arena_at[2] = region[2];
  expected = malloc(rw);
  if (!expected) return 2;
  int runs = 0;
  for (int i = 0; i < limit; i++) {
    const struct blocks_case *c = &blocks_cases[i];
    cur_failed = 0;
    rng = seed * 0x9e3779b97f4a7c15ULL + (uint64_t)i * 2 + 1;
    for (int r = 0; r < 5; r++) next();
    unsigned nzcv4 = (unsigned)(next() >> 60);
    if (c->low) {
      run(i, 2, 0, seed, nzcv4);
      runs++;
    } else {
      run(i, 0, 0, seed, nzcv4);
      run(i, 1, 1, seed, ~nzcv4);
      runs += 2;
    }
    failures += cur_failed;
  }
  printf("blocks: %d cases, %d runs, %lld checks, %d failures\n", limit, runs, checks, failures);
  return failures != 0;
}
