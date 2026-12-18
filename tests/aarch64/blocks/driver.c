/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * AArch64 blocks harness driver (milestone 19, step 19.6; tests/aarch64/blocks/run.sh). For each
 * generated case (blocks_cases.h, from a64-blocks-gen) and each of its runs:
 *   - the arena: 4096 bytes in a mapping with an inaccessible guard page on each side, at an
 *     address that is a multiple of every alignment 1 to 16 (so an operand at an offset that is
 *     a multiple of its alignment meets the block's precondition, which is checked before the
 *     call). A case runs twice, once with the arena against the low guard (arena[-1] faults)
 *     and once against the high one (arena[4096] faults), so an operand the generator put
 *     against an end of the arena has a guard right next to it. A fill-is-base case runs only
 *     once, in the low arena at the fixed address LOW_ARENA (its displacement holds the
 *     address, so it cannot move), against its low guard, with one NZCV value;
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
 * Usage: blocks_test SEED [LIMIT [sp|trace]] runs every case (the first LIMIT; with `sp`, every
 * sp base is off by 8, which the sp check must catch: run.sh's self-test), prints a line per
 * failed check, `FAIL case I run R [CLASS] (DESC): ...`, CLASS being fault, memory, reg, nzcv,
 * sp, spcall or setup, with `trace` also `PASS case I run R` for each run without a failure
 * (run.sh's record that the mutants only the model can catch ran), and the summary
 * `blocks: C cases, R runs, K checks, F failures`; exits 1 on a failure.
 * A fault is reported with where it happened: in the block or not (blocks_sizes, from the
 * generator), and whether its address is in the mapping's low guard page, its high one, or
 * neither. `blocks_test --sigbus-selftest` checks that a load through a misaligned sp raises
 * SIGBUS at that load; it is built with -DBLOCKS_PROBE and no table (run.sh builds it on every
 * run and runs it natively only, saying so under QEMU).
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
  int align; /* the operands' addresses are multiples of it */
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

#ifdef BLOCKS_PROBE
/* The SIGBUS self-test's build (-DBLOCKS_PROBE): no cases. */
#define BLOCKS_NCASES 0
static const struct blocks_case *const blocks_cases = 0;
#else
#include "blocks_cases.h"
/* The generator's count is the table's length (check_blocks.py checks the rows themselves). */
_Static_assert(sizeof blocks_cases / sizeof blocks_cases[0] == BLOCKS_NCASES,
               "BLOCKS_NCASES is not the length of blocks_cases");
#endif

#define NREGS 30
#define SP_REG 31
#define ARENA 4096
#define LOW_ARENA 0x10000000UL

void blocks_call(void);
void blocks_misalign(void);
extern const char blocks_misalign_load[];
/* Each function's size (blocks.s); absent in the SIGBUS self-test's build. */
extern const uint64_t blocks_sizes[] __attribute__((weak));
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

/* A mapping of `rw` bytes between two guard pages, at `at` (MAP_FIXED_NOREPLACE); NULL if the
address is taken. */
static unsigned char *guarded(uintptr_t at) {
  size_t total = rw + 2 * (size_t)page;
  unsigned char *base = mmap((void *)(at - (uintptr_t)page), total, PROT_READ | PROT_WRITE,
                             MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (base == MAP_FAILED) return NULL;
  if (base != (unsigned char *)(at - (uintptr_t)page)) {
    munmap(base, total);
    return NULL;
  }
  if (mprotect(base, (size_t)page, PROT_NONE) != 0 ||
      mprotect(base + page + rw, (size_t)page, PROT_NONE) != 0) {
    perror("mprotect");
    exit(2);
  }
  return base + page;
}

/* The arenas' addresses are multiples of every alignment 1 to 16 (ALIGNS, their least common
   multiple), so an operand at an offset that is a multiple of its alignment is at such an
   address; a low-guard arena starts its mapping, a high-guard one ends it. The first free
   address from `from` up. */
#define ALIGNS 720720UL
static unsigned char *arena_from(uintptr_t from, int high, unsigned char **region_out) {
  for (uintptr_t m = from / ALIGNS + 1; m < from / ALIGNS + 1 + 4 * (uintptr_t)page; m++) {
    uintptr_t a = m * ALIGNS, r = high ? a + ARENA - rw : a;
    if (r % (uintptr_t)page != 0) continue;
    unsigned char *reg = guarded(r);
    if (reg) {
      *region_out = reg;
      return (unsigned char *)a;
    }
  }
  printf("blocks: cannot map an arena near %#lx\n", (unsigned long)from);
  exit(2);
}

static long long checks;
static int break_sp; /* the self-test of the sp check: an sp base off by 8 */
static int failures, cur_failed, run_fails, trace;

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
  run_fails++;
}

/* One run, and with `trace` its completion record. */
static void run(int i, int k, int run_no, uint64_t seed, unsigned nzcv4);
static void run_traced(int i, int k, int run_no, uint64_t seed, unsigned nzcv4) {
  int before = run_fails;
  run(i, k, run_no, seed, nzcv4);
  if (trace && run_fails == before) printf("PASS case %d run %d\n", i, run_no);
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
  /* The block's precondition: both operands at multiples of the alignment. */
  if ((uintptr_t)(a + c->dst_off) % (uintptr_t)c->align != 0 ||
      (c->kind == 0 && (uintptr_t)(a + c->src_off) % (uintptr_t)c->align != 0)) {
    fail(i, run_no, "setup", "an operand is not a multiple of the alignment %d", c->align);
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
    /* Where: in the block (its size from blocks_sizes) or not; the address in the mapping's
       low guard page, its high one, or neither. */
    uintptr_t off = fault_pc - (uintptr_t)c->fn;
    int inside = blocks_sizes && fault_pc >= (uintptr_t)c->fn && off < blocks_sizes[i];
    uintptr_t lo = (uintptr_t)reg - (uintptr_t)page, hi = (uintptr_t)reg + rw;
    const char *g = fault_addr >= lo && fault_addr < (uintptr_t)reg ? "the low guard"
                    : fault_addr >= hi && fault_addr < hi + (uintptr_t)page ? "the high guard"
                                                                         : "no guard";
    fail(i, run_no, "fault", "signal %d %s (pc +%#lx), address %p in %s (arena %p)", sig,
         inside ? "in the block" : "outside the block", (unsigned long)off, (void *)fault_addr,
         g, (void *)a);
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
  int sig = sigsetjmp(jb, 1);
  if (sig == 0) {
    blocks_misalign();
    bus_mode = 0;
    printf("sigbus self-test: FAILED: a load through a misaligned sp did not fault\n");
    return 1;
  }
  bus_mode = 0;
  if (sig != SIGBUS || fault_pc != (uintptr_t)blocks_misalign_load) {
    printf("sigbus self-test: FAILED: signal %d at pc %#lx, not SIGBUS at the load (%p)\n", sig,
           (unsigned long)fault_pc, (const void *)blocks_misalign_load);
    return 1;
  }
  printf("sigbus self-test: ok (a load through a misaligned sp raises SIGBUS, at the load)\n");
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
  trace = argc > 3 && strcmp(argv[3], "trace") == 0;
  if (limit > BLOCKS_NCASES) limit = BLOCKS_NCASES;
  page = sysconf(_SC_PAGESIZE);
  rw = ((size_t)ARENA + (size_t)page - 1) / (size_t)page * (size_t)page;
  arena_at[0] = arena_from(0x200000000UL, 0, &region[0]);
  arena_at[1] = arena_from(0x300000000UL, 1, &region[1]);
  region[2] = guarded(LOW_ARENA);
  if (!region[2]) {
    printf("blocks: cannot map the low arena at %#lx\n", LOW_ARENA);
    return 2;
  }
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
      run_traced(i, 2, 0, seed, nzcv4);
      runs++;
    } else {
      run_traced(i, 0, 0, seed, nzcv4);
      run_traced(i, 1, 1, seed, ~nzcv4);
      runs += 2;
    }
    failures += cur_failed;
  }
  printf("blocks: %d cases, %d runs, %lld checks, %d failures\n", limit, runs, checks, failures);
  return failures != 0;
}
