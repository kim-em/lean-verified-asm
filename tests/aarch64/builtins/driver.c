/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * AArch64 builtins and select harness driver (milestone 19, step 19.3; tests/aarch64/builtins/
 * run.sh). Runs every generated case (builtins_cases.h, from a64-builtins-gen) through bt_call
 * (trampoline.S), from inputs drawn from the seed and the case's key, and checks:
 *   - bswap against GCC's __builtin_bswap16/32/64; clz and ctz against __builtin_clz/clzll and
 *     __builtin_ctz/ctzll on the low w bits where they are nonzero, and against the defined
 *     result, w, where they are zero (GCC's builtins are undefined at zero). Every input's bits
 *     above w are set at random (so a block reading them fails), on 72 edge values (every single
 *     bit, 0, all ones, the low w bits zero under nonzero high bits, and others) and 24 random
 *     ones;
 *   - Select.gpr (dst := cc ? src : dst) and Select.csel (dst := cc ? a : b) for the case's
 *     condition against a C ternary: with NZCV set by the trampoline (`msr nzcv`, every one of
 *     the 16 values, four times), the condition from the flag bits as the Arm ARM's
 *     ConditionHolds tables it; with NZCV from the case's emitted `cmp ra, rb` (24 edge pairs at
 *     the cmp's width, then 16 random ones), the condition from C's comparison of the two values
 *     (==, unsigned and signed <, <=, >, >=, the sign of the difference and
 *     __builtin_sub_overflow), and NZCV after the block against the flags of that subtraction;
 *   - Const.movImm: dst holds the constant;
 *   - every result zero-extended from the width (a W write clears bits 63:32, the 16-bit bswap
 *     bits 63:16): the full 64 bits are compared;
 *   - every register of x0-x29 other than dst unchanged (callee-saved or not), x30 back at the
 *     call's return address, NZCV unchanged (no block writes it; a builtin's even runs take the
 *     16 values in turn, from one chosen by the seed and key, and each odd run the complement of
 *     the one before, so a block that writes a constant to a flag fails in one of them), sp
 *     after the call equal to sp at the call, sp at the call 16-byte aligned (QEMU user mode
 *     never faults on a misaligned sp, so this is checked explicitly), and d8-d15 (the
 *     callee-saved halves of v8-v15, entered with random values) unchanged;
 *   - trap: with a SIGTRAP handler, the signal is SIGTRAP at the block's first instruction,
 *     whose word is brk #0x3e8 (0xd4207d00) and the same as GCC's __builtin_trap()'s, with sp,
 *     x0-x29, x30, NZCV and d8-d15 in the signal context as at the call; and in a forked child with the
 *     default action (and RLIMIT_CORE 0: QEMU would otherwise write a core file), the child is
 *     killed by SIGTRAP. A block that falls through returns, and fails both.
 * A failure is classified: value (the low w bits wrong), zero (clz or ctz wrong where the low w
 * bits of the input are zero), upper (the low w bits right, bits 63:w not zero), select (a
 * select gave the other operand), reg, x30, nzcv, sp, spcall, simd, fault (a signal in a block other
 * than trap); for trap, with the handler, trap-return (no signal), trap-signal (not SIGTRAP),
 * trap-pc, trap-word or trap-sp, and in the child, child-return or child-signal. The pristine twin of each mutant must pass, and each mutant must fail
 * exactly with the classes run.sh lists for it.
 *
 * Each case's runs and checks: a bswap, clz or ctz case 96 runs, a select 64 (flags from the
 * trampoline) or 40 (from a cmp), a movImm 4, each run with 43 checks (sp at the call, the
 * fault check, the value, x0-x29 less dst, x30, NZCV, sp, d8-d15); a trap case 2 runs, with 45
 * checks (sp at the call, the signal, pc, the word, sp, x0-x29, x30, NZCV, d8-d15) and 1 (the
 * child's signal). Before anything else, every table entry's function must be bt_f<i>
 * (bt_fns, written by run.sh), or the driver exits 2.
 * The tallies count the runs of every builtin and width (and those with the low w bits zero,
 * and those with the whole register zero), of every select kind, condition, width and flag
 * source (and the runs in which the two operands differ at the width, as the condition held or
 * not), of movImm at both widths, and of trap; and which inputs ran: the single-bit inputs (a
 * mask of the bits) and all-ones runs of each builtin and width, its random inputs that are no
 * edge value at the width and new within their case (the sum and the minimum over the cases),
 * the NZCV values (a mask) of each builtin and width and of each trampoline-flag select, and,
 * for each cmp select, the pairs of named values (val_name: 0, 1, -1, the signed extremes and
 * others, named independently of cmp_pair) that the operands of its comparison were at the cmp's
 * width (run.sh lists the 24 edge pairs that must be among them) and its random operand pairs
 * that are not two named values and new within their case (the sum and the minimum over the
 * cases), both from its cases with two comparison registers. Every tally is read from what was
 * loaded for the run (bt_in, bt_nzcv_in) just before the call. After each case it prints
 * `done case I runs=R checks=K failed=F`, R the runs that completed (reached their last check)
 * and K the checks made; the summary's runs are the completed ones too. run.sh computes the
 * expected totals and tallies from the inventory.
 *
 * Usage: builtins_test SEED [LIMIT [sp|simd]] runs every case (the first LIMIT; with `sp`, the
 * trampoline enters every block with sp off by 8, which the sp check must catch, and with
 * `simd` it enters every block with d9 changed, which the d8-d15 check must catch; in both,
 * trap cases are skipped), prints a line per failed check, `FAIL case I run R [CLASS] (DESC): ...`, the
 * tallies, and the summary `builtins: C cases, R runs, K checks, F failures`; exits 1 on a
 * failure. `builtins_test --table` prints the case table as inventory lines (run.sh compares
 * them with builtins.txt). `builtins_test --sigbus-selftest` checks that a load through a
 * misaligned sp raises SIGBUS at the load (natively only; run.sh skips it under QEMU, saying so).
 */
#define _GNU_SOURCE
#include <setjmp.h>
#include <stdarg.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <ucontext.h>
#include <unistd.h>

struct bt_case {
  void (*fn)(void);
  int kind, w, dst, src, a, b, cc, cmp, ra, rb, cw;
  unsigned long long imm;
  unsigned key;
  const char *tag, *role;
};
#include "builtins_cases.h"

enum { K_BSWAP, K_CLZ, K_CTZ, K_GPR, K_CSEL, K_MOVIMM, K_TRAP, NKINDS };
static const char *kind_names[NKINDS] = {"bswap", "clz", "ctz", "gpr", "csel", "movimm", "trap"};
/* The conditions in the order of their encoding (Arm ARM, "Condition code"). */
static const char *cc_names[16] = {"eq", "ne", "cs", "cc", "mi", "pl", "vs", "vc",
                                   "hi", "ls", "ge", "lt", "gt", "le", "al", "nv"};

#define NREGS 30
#define EDGES 72
#define RANDOMS 24
#define BUILTIN_RUNS (EDGES + RANDOMS)
#define TRAMP_RUNS 64
#define CMP_PAIRS 24
#define CMP_RUNS (CMP_PAIRS + 16)
#define MOVIMM_RUNS 4
#define BRK_3E8 0xd4207d00u

void bt_call(void);
void bt_misalign(void);
void (*bt_fn)(void);
uint64_t bt_in[NREGS], bt_out[NREGS + 3], bt_vin[8], bt_vout[8];
uint64_t bt_nzcv_in, bt_sp_off, bt_sp_call, bt_saved_sp, bt_saved_tpidr, bt_ret, bt_v_clobber;
/* bt_fns[i] is bt_f<i>, from fns.c, which run.sh writes from the case count alone: each table
   entry's function must be its own (main checks). */
extern void (*const bt_fns[])(void);

/* GCC's own trap, to compare its instruction word with ours. */
__attribute__((noinline, used)) static void gcc_trap(void) { __builtin_trap(); }

static uint64_t rng;
static uint64_t next(void) {
  rng ^= rng << 13;
  rng ^= rng >> 7;
  rng ^= rng << 17;
  return rng;
}
static void seed_rng(uint64_t seed, unsigned key, int run) {
  rng = (seed * 1000003ULL + key) * 4096 + 2 * (uint64_t)run + 1;
  for (int k = 0; k < 20; k++) next();
}

static uint64_t mask(int w) { return w == 64 ? ~0ULL : (1ULL << w) - 1; }

/* ---- The oracles: GCC's builtins and C's comparisons. ---- */

static uint64_t gcc_bswap(int w, uint64_t v) {
  if (w == 16) return __builtin_bswap16((uint16_t)v);
  if (w == 32) return __builtin_bswap32((uint32_t)v);
  return __builtin_bswap64(v);
}
static uint64_t gcc_clz(int w, uint64_t v) {
  uint64_t x = v & mask(w);
  if (x == 0) return (uint64_t)w;
  if (w == 16) return (uint64_t)__builtin_clz((unsigned)x) - 16;
  if (w == 32) return (uint64_t)__builtin_clz((unsigned)x);
  return (uint64_t)__builtin_clzll(x);
}
static uint64_t gcc_ctz(int w, uint64_t v) {
  uint64_t x = v & mask(w);
  if (x == 0) return (uint64_t)w;
  if (w == 64) return (uint64_t)__builtin_ctzll(x);
  return (uint64_t)__builtin_ctz((unsigned)x);
}

/* The condition on the flag bits (n z c v = bits 3 2 1 0 of nz4). */
static int cond_flags(int cc, unsigned nz4) {
  int n = nz4 >> 3 & 1, z = nz4 >> 2 & 1, c = nz4 >> 1 & 1, v = nz4 & 1;
  switch (cc) {
  case 0: return z;
  case 1: return !z;
  case 2: return c;
  case 3: return !c;
  case 4: return n;
  case 5: return !n;
  case 6: return v;
  case 7: return !v;
  case 8: return c && !z;
  case 9: return !(c && !z);
  case 10: return n == v;
  case 11: return n != v;
  case 12: return !z && n == v;
  case 13: return !(!z && n == v);
  default: return 1; /* al, nv */
  }
}

static int64_t sext(int w, uint64_t x) { return w == 32 ? (int64_t)(int32_t)(uint32_t)x : (int64_t)x; }
static int sub_overflows(int w, uint64_t a, uint64_t b) {
  if (w == 32) {
    int32_t r;
    return __builtin_sub_overflow((int32_t)(uint32_t)a, (int32_t)(uint32_t)b, &r);
  }
  int64_t r;
  return __builtin_sub_overflow((int64_t)a, (int64_t)b, &r);
}

/* The condition after `cmp a, b` at width w, from C's comparisons of the values. */
static int cond_cmp(int cc, int w, uint64_t a, uint64_t b) {
  uint64_t ua = a & mask(w), ub = b & mask(w);
  int64_t sa = sext(w, ua), sb = sext(w, ub), sd = sext(w, (ua - ub) & mask(w));
  switch (cc) {
  case 0: return ua == ub;
  case 1: return ua != ub;
  case 2: return ua >= ub;
  case 3: return ua < ub;
  case 4: return sd < 0;
  case 5: return sd >= 0;
  case 6: return sub_overflows(w, ua, ub);
  case 7: return !sub_overflows(w, ua, ub);
  case 8: return ua > ub;
  case 9: return ua <= ub;
  case 10: return sa >= sb;
  case 11: return sa < sb;
  case 12: return sa > sb;
  case 13: return sa <= sb;
  default: return 1;
  }
}

/* NZCV (bits 3:0) after `cmp a, b` at width w. */
static unsigned cmp_nz4(int w, uint64_t a, uint64_t b) {
  uint64_t ua = a & mask(w), ub = b & mask(w);
  unsigned n = sext(w, (ua - ub) & mask(w)) < 0, z = ua == ub, c = ua >= ub,
           v = (unsigned)sub_overflows(w, ua, ub);
  return n << 3 | z << 2 | c << 1 | v;
}

/* ---- Inputs ---- */

static uint64_t edge(int w, int r) {
  if (r < 64) return 1ULL << r;
  switch (r) {
  case 64: return 0;
  case 65: return ~0ULL;
  case 66: return w == 64 ? 0 : 0xa5a5a5a5a5a5a5a5ULL << w;
  case 67: return 0x8000000000000001ULL;
  case 68: return 0x0123456789abcdefULL;
  case 69: return 0xfedcba9876543210ULL;
  case 70: return 0x00ff00ff00ff00ffULL;
  default: return mask(w) | (w == 64 ? 0 : 0x5a5a5a5a5a5a5a5aULL << w);
  }
}

/* The edge pairs of a cmp at width w. */
static void cmp_pair(int w, int r, uint64_t *a, uint64_t *b) {
  uint64_t m = mask(w), mn = 1ULL << (w - 1), mx = mn - 1, m1 = m;
  uint64_t p[CMP_PAIRS][2] = {
      {0, 0},     {1, 0},      {0, 1},           {m1, 0},          {0, m1},     {mn, 1},
      {mx, m1},   {mn, mn},    {mx, mx},         {mn, mx},         {mx, mn},    {5, 5},
      {-5ULL & m, 5}, {5, -5ULL & m}, {1, m1},  {m1, 1},          {mn, 0},     {0, mn},
      {mx, 0},    {0, mx},     {0x1234, 0x1235}, {0x1235, 0x1234}, {m1, m1},    {mn + 1, mn}};
  *a = p[r][0];
  *b = p[r][1];
}

/* ---- Running a block ---- */

static sigjmp_buf jb;
static volatile sig_atomic_t in_block, bus_mode, caught;
static uint64_t sig_regs[31], sig_sp, sig_pc, sig_pstate, sig_v[8];
static int sig_have_v;
static char altstack[1 << 16];

static void on_signal(int sig, siginfo_t *info, void *uctx) {
  (void)info;
  ucontext_t *uc = uctx;
  if (!in_block && !bus_mode) {
    printf("builtins: signal %d outside a block, at pc %#llx\n", sig,
           (unsigned long long)uc->uc_mcontext.pc);
    fflush(stdout);
    _exit(2);
  }
  for (int r = 0; r < 31; r++) sig_regs[r] = uc->uc_mcontext.regs[r];
  sig_sp = uc->uc_mcontext.sp;
  sig_pc = uc->uc_mcontext.pc;
  sig_pstate = uc->uc_mcontext.pstate;
  /* d8-d15: the low halves of v8-v15 in the signal frame's fpsimd_context record (magic
     0x46508001: the header, fpsr and fpcr, then the 32 vregs of 16 bytes). */
  sig_have_v = 0;
  const unsigned char *rs = (const unsigned char *)uc->uc_mcontext.__reserved;
  for (size_t o = 0; o + 8 <= sizeof uc->uc_mcontext.__reserved;) {
    uint32_t magic, size;
    memcpy(&magic, rs + o, 4);
    memcpy(&size, rs + o + 4, 4);
    if (magic == 0 || size < 8) break;
    if (magic == 0x46508001u && size >= 16 + 32 * 16) {
      for (int j = 0; j < 8; j++) memcpy(&sig_v[j], rs + o + 16 + 16 * (8 + j), 8);
      sig_have_v = 1;
      break;
    }
    o += size;
  }
  caught = sig;
  siglongjmp(jb, 1);
}

/* Calls the block; returns the signal that stopped it (the handler saves it in `caught`), or 0.
   sigsetjmp is the whole controlling expression, as POSIX requires. */
static __attribute__((noinline)) int call_block(void) {
  caught = 0;
  if (sigsetjmp(jb, 1) == 0) {
    in_block = 1;
    bt_call();
    in_block = 0;
    return 0;
  }
  in_block = 0;
  return caught;
}

static long long checks;
static int break_sp, break_v;
static int failures, cur_failed;

static void fail(int i, int run, const char *cls, const char *fmt, ...)
    __attribute__((format(printf, 4, 5)));
static void fail(int i, int run, const char *cls, const char *fmt, ...) {
  const struct bt_case *c = &bt_cases[i];
  va_list ap;
  printf("FAIL case %d run %d [%s] (%s w=%d %s%s%s): ", i, run, cls, kind_names[c->kind], c->w,
         c->tag, *c->role ? " " : "", c->role);
  va_start(ap, fmt);
  vprintf(fmt, ap);
  va_end(ap);
  printf("\n");
  cur_failed = 1;
}

/* The tallies. */
static long b_runs[3][3], b_zero[3][3], b_zraw[3][3]; /* kind, width 16/32/64 */
static long s_runs[2][16][2][2], s_taken[2][16][2][2], s_not[2][16][2][2]; /* kind, cc, w, cmp */
static long m_runs[2], t_runs;
/* The inputs that ran: the single-bit inputs (bit i: 1 << i) and all-ones runs of each builtin
   and width, the NZCV values (bit v: NZCV v) of each builtin and width and each select with NZCV
   from the trampoline, and the edge pairs (bit j: pair j) of each select with NZCV from a cmp. */
static uint64_t b_bits[3][3];
static long b_ones[3][3];
static unsigned b_nzcv[3][3], s_nzcv[2][16][2];
/* The cmp operands seen, by name (val_name), per select kind, condition, width and cmp width:
   s_seen[..][i][j] for the pair (name i, name j). */
#define NNAMES 10
static const char *val_names[NNAMES] = {"0", "1", "m1", "mn", "mx", "5", "-5", "0x1234", "0x1235",
                                        "mn+1"};
static unsigned char s_seen[2][16][2][2][NNAMES][NNAMES];
/* The name of x at width w, independently of cmp_pair: 0, 1, -1 (m1), the signed minimum and
   maximum (mn, mx), 5, -5, 0x1234, 0x1235 and mn + 1; -1 for any other value. */
static int val_name(int w, uint64_t x) {
  uint64_t m = mask(w), mn = 1ULL << (w - 1);
  uint64_t v[NNAMES] = {0, 1, m, mn, mn - 1, 5, (0 - 5ULL) & m, 0x1234, 0x1235, mn + 1};
  for (int j = 0; j < NNAMES; j++)
    if ((x & m) == v[j]) return j;
  return -1;
}
/* The random inputs of the builtins: per builtin and width, the number of random runs whose input
   (its low w bits) is no edge value at that width and differs from the case's earlier random
   inputs, summed, and its minimum over the cases. */
static long b_rand[3][3], b_randmin[3][3], b_rcases[3][3];
/* The random cmp operands of the selects: per select kind, condition and width, the number of
   random runs whose two loaded operands (at the cmp's width) are not both named values (val_name)
   and differ from the case's earlier ones, from the cases with two comparison registers, summed,
   and its minimum over those cases. */
static long s_rand[2][16][2], s_randmin[2][16][2], s_rcases[2][16][2];
/* The current case: its completed runs, and its random inputs (builtins) or random cmp operand
   pairs (selects) so far. */
static int cur_runs, cur_nrnd;
static uint64_t cur_rnd[RANDOMS], cur_rpair[CMP_RUNS - CMP_PAIRS][2];
/* Every tally is taken from what was loaded for the run (bt_in, bt_nzcv_in) just before the call,
   and a run counts as completed only after its last check. */
static int wi(int w) { return w == 16 ? 0 : w == 32 ? 1 : 2; }

/* The run's NZCV in: on even runs, the values in turn from one chosen by the seed and the key
(so every 32 runs see all 16); on odd runs, the complement of the one before. */
static unsigned nzcv_in(uint64_t seed, unsigned key, int r) {
  unsigned nz = (unsigned)((seed * 7 + key * 5 + (uint64_t)(r / 2)) % 16);
  return r % 2 ? (~nz & 15) : nz;
}

static void set_regs(void) {
  for (int r = 0; r < NREGS; r++) bt_in[r] = next();
  for (int j = 0; j < 8; j++) bt_vin[j] = next();
}

/* Tally run r of case c from what is loaded for it: bt_in and bt_nzcv_in. cond is a select's
   expected condition. */
static void observe(const struct bt_case *c, int r, int cond) {
  unsigned nz = (unsigned)(bt_nzcv_in >> 28) & 15;
  uint64_t m = mask(c->w);
  if (c->kind <= K_CTZ) {
    int k = c->kind, x = wi(c->w);
    uint64_t u = bt_in[c->src];
    b_runs[k][x]++;
    if ((u & m) == 0) b_zero[k][x]++;
    if (u == 0) b_zraw[k][x]++;
    if (u != 0 && (u & (u - 1)) == 0) b_bits[k][x] |= u;
    if (u == ~0ULL) b_ones[k][x]++;
    b_nzcv[k][x] |= 1u << nz;
    if (r >= EDGES && cur_nrnd < RANDOMS) cur_rnd[cur_nrnd++] = u & m;
  } else if (c->kind == K_GPR || c->kind == K_CSEL) {
    int k = c->kind - K_GPR, x = c->w == 64, y = c->cmp;
    uint64_t t = c->kind == K_GPR ? bt_in[c->src] : bt_in[c->a];
    uint64_t f = c->kind == K_GPR ? bt_in[c->dst] : bt_in[c->b];
    s_runs[k][c->cc][x][y]++;
    if ((t & m) != (f & m)) {
      if (cond) s_taken[k][c->cc][x][y]++;
      else s_not[k][c->cc][x][y]++;
    }
    if (!c->cmp) {
      s_nzcv[k][c->cc][x] |= 1u << nz;
    } else if (c->ra != c->rb) {
      /* The operands the cmp compares, at its width, by name. */
      int na = val_name(c->cw, bt_in[c->ra]), nb = val_name(c->cw, bt_in[c->rb]);
      if (na >= 0 && nb >= 0) s_seen[k][c->cc][x][c->cw == 64][na][nb] = 1;
      if (r >= CMP_PAIRS && cur_nrnd < CMP_RUNS - CMP_PAIRS) {
        cur_rpair[cur_nrnd][0] = bt_in[c->ra] & mask(c->cw);
        cur_rpair[cur_nrnd++][1] = bt_in[c->rb] & mask(c->cw);
      }
    }
  } else if (c->kind == K_MOVIMM) {
    m_runs[c->w == 64]++;
  }
}

/* After a builtin case: its random inputs that are no edge value and new. */
static void finish_random(const struct bt_case *c) {
  uint64_t m = mask(c->w);
  long n = 0;
  for (int j = 0; j < cur_nrnd; j++) {
    int fresh = 1;
    for (int e = 0; e < EDGES && fresh; e++)
      if ((edge(c->w, e) & m) == cur_rnd[j]) fresh = 0;
    for (int q = 0; q < j && fresh; q++)
      if (cur_rnd[q] == cur_rnd[j]) fresh = 0;
    n += fresh;
  }
  int k = c->kind, x = wi(c->w);
  if (b_rcases[k][x]++ == 0 || n < b_randmin[k][x]) b_randmin[k][x] = n;
  b_rand[k][x] += n;
}

/* After a cmp select case with two comparison registers: its random operand pairs that are not
   two named values and new. */
static void finish_cmp_random(const struct bt_case *c) {
  long n = 0;
  for (int j = 0; j < cur_nrnd; j++) {
    int fresh = val_name(c->cw, cur_rpair[j][0]) < 0 || val_name(c->cw, cur_rpair[j][1]) < 0;
    for (int q = 0; q < j && fresh; q++)
      if (cur_rpair[q][0] == cur_rpair[j][0] && cur_rpair[q][1] == cur_rpair[j][1]) fresh = 0;
    n += fresh;
  }
  int k = c->kind - K_GPR, x = c->w == 64;
  if (s_rcases[k][c->cc][x]++ == 0 || n < s_randmin[k][c->cc][x]) s_randmin[k][c->cc][x] = n;
  s_rand[k][c->cc][x] += n;
}

/* One run of a case other than trap. */
static void run_block(int i, int r, uint64_t seed) {
  const struct bt_case *c = &bt_cases[i];
  seed_rng(seed, c->key, r);
  set_regs();
  unsigned nz_in = nzcv_in(seed, c->key, r), nz_out = nz_in;
  uint64_t m = mask(c->w), exp = 0, other = 0, v = 0;
  int sel = c->kind == K_GPR || c->kind == K_CSEL, zero_in = 0, have_other = 0, sel_cond = 0;
  if (c->kind <= K_CTZ) {
    v = r < EDGES ? edge(c->w, r) : 0;
    if (r >= EDGES) {
      /* At least 9 random low bits, shifted to give the counts their range, under random high
         bits. */
      uint64_t x = next(), s = next() % (uint64_t)(c->w - 8), hi = next() & ~m;
      v = r % 3 == 0 ? ((x & m) >> s) | hi : r % 3 == 1 ? ((x << s) & m) | hi : x;
    }
    bt_in[c->src] = v;
    exp = c->kind == K_BSWAP ? gcc_bswap(c->w, v) : c->kind == K_CLZ ? gcc_clz(c->w, v) : gcc_ctz(c->w, v);
    zero_in = (v & m) == 0;
  } else if (sel) {
    int cond;
    if (c->cmp) {
      uint64_t a, b;
      if (r < CMP_PAIRS) {
        cmp_pair(c->cw, r, &a, &b);
        if (c->cw == 32) {
          a |= next() << 32;
          b |= next() << 32;
        }
      } else {
        a = next();
        b = r % 2 ? a + next() % 3 - 1 : next();
      }
      bt_in[c->ra] = a;
      bt_in[c->rb] = b;
      a = bt_in[c->ra];
      b = bt_in[c->rb];
      cond = cond_cmp(c->cc, c->cw, a, b);
      nz_out = cmp_nz4(c->cw, a, b);
      if (cond != cond_flags(c->cc, nz_out)) {
        printf("builtins: internal: cond_cmp and cond_flags disagree on %s after cmp %#llx, %#llx\n",
               cc_names[c->cc], (unsigned long long)a, (unsigned long long)b);
        exit(2);
      }
    } else {
      nz_in = (unsigned)r % 16;
      nz_out = nz_in;
      cond = cond_flags(c->cc, nz_in);
    }
    uint64_t t = c->kind == K_GPR ? bt_in[c->src] : bt_in[c->a];
    uint64_t f = c->kind == K_GPR ? bt_in[c->dst] : bt_in[c->b];
    exp = (cond ? t : f) & m;
    other = (cond ? f : t) & m;
    have_other = 1;
    sel_cond = cond;
  } else {
    exp = c->imm & m;
  }
  /* dst's own value must not be the result already (unless dst is a source). */
  int dst_is_src = (c->kind <= K_CTZ && c->src == c->dst) ||
                   (sel && (c->kind == K_GPR ? 1 : c->a == c->dst || c->b == c->dst)) ||
                   (sel && c->cmp && (c->ra == c->dst || c->rb == c->dst));
  while (!dst_is_src && bt_in[c->dst] == exp) bt_in[c->dst] = next();
  bt_nzcv_in = (uint64_t)nz_in << 28;
  observe(c, r, sel_cond);
  bt_fn = c->fn;
  bt_sp_off = break_sp ? 8 : 0;
  bt_v_clobber = break_v ? ~bt_vin[1] | 1 : 0;
  memset(bt_out, 0xa5, sizeof bt_out);
  memset(bt_vout, 0xa5, sizeof bt_vout);
  bt_sp_call = 1; /* poisoned: misaligned */
  int sig = call_block();
  checks++;
  if (bt_sp_call % 16 != 0 || bt_sp_call != bt_saved_sp)
    fail(i, r, "spcall", "entered with sp %#llx (the trampoline's sp %#llx, 16-byte aligned)",
         (unsigned long long)bt_sp_call, (unsigned long long)bt_saved_sp);
  checks++;
  if (sig != 0) {
    fail(i, r, "fault", "signal %d at %s+%ld", sig, "the block", (long)(sig_pc - (uintptr_t)c->fn));
    return;
  }
  checks++;
  uint64_t got = bt_out[c->dst];
  if (got != exp) {
    const char *cls = (got & m) == exp ? "upper"
                      : have_other && got == other ? "select"
                      : (c->kind == K_CLZ || c->kind == K_CTZ) && zero_in ? "zero"
                      : "value";
    fail(i, r, cls, "x%d = %#llx, expected %#llx (input %#llx, NZCV %x)", c->dst,
         (unsigned long long)got, (unsigned long long)exp, (unsigned long long)v, nz_in);
  }
  for (int k = 0; k < NREGS; k++) {
    if (k == c->dst) continue;
    checks++;
    if (bt_out[k] != bt_in[k])
      fail(i, r, "reg", "x%d changed: %#llx, was %#llx", k, (unsigned long long)bt_out[k],
           (unsigned long long)bt_in[k]);
  }
  checks++;
  if (bt_out[NREGS + 2] != bt_ret)
    fail(i, r, "x30", "x30 %#llx after the call, the return address is %#llx",
         (unsigned long long)bt_out[NREGS + 2], (unsigned long long)bt_ret);
  checks++;
  if (bt_out[NREGS] != (uint64_t)nz_out << 28)
    fail(i, r, "nzcv", "NZCV %#llx after the block, expected %#llx", (unsigned long long)bt_out[NREGS],
         (unsigned long long)nz_out << 28);
  checks++;
  if (bt_out[NREGS + 1] != bt_sp_call)
    fail(i, r, "sp", "sp moved: %#llx, entered with %#llx", (unsigned long long)bt_out[NREGS + 1],
         (unsigned long long)bt_sp_call);
  for (int j = 0; j < 8; j++) {
    checks++;
    if (bt_vout[j] != bt_vin[j])
      fail(i, r, "simd", "d%d changed: %#llx, was %#llx", 8 + j, (unsigned long long)bt_vout[j],
           (unsigned long long)bt_vin[j]);
  }
  cur_runs++;
}

/* GCC's brk word: the first brk among the first instructions of gcc_trap. */
static uint32_t gcc_brk_word(void) {
  const uint32_t *p = (const uint32_t *)(uintptr_t)gcc_trap;
  for (int k = 0; k < 8; k++)
    if ((p[k] & 0xffe0001fu) == 0xd4200000u) return p[k];
  return 0;
}

/* The trap case: run 0 with the handler, run 1 in a child with the default action. */
static void run_trap(int i, uint64_t seed) {
  const struct bt_case *c = &bt_cases[i];
  seed_rng(seed, c->key, 0);
  set_regs();
  unsigned nz = nzcv_in(seed, c->key, 0);
  bt_nzcv_in = (uint64_t)nz << 28;
  bt_fn = c->fn;
  bt_sp_off = 0;
  bt_v_clobber = 0;
  bt_sp_call = 1;
  int sig = call_block();
  checks++;
  if (bt_sp_call % 16 != 0 || bt_sp_call != bt_saved_sp)
    fail(i, 0, "spcall", "entered with sp %#llx (the trampoline's sp %#llx, 16-byte aligned)",
         (unsigned long long)bt_sp_call, (unsigned long long)bt_saved_sp);
  checks++;
  if (sig != SIGTRAP) {
    if (sig == 0) fail(i, 0, "trap-return", "the block returned");
    else fail(i, 0, "trap-signal", "signal %d, not SIGTRAP (%d)", sig, SIGTRAP);
  } else {
    checks++;
    if (sig_pc != (uintptr_t)c->fn)
      fail(i, 0, "trap-pc", "SIGTRAP at pc %#llx, not the block's first instruction %p",
           (unsigned long long)sig_pc, (void *)(uintptr_t)c->fn);
    checks++;
    uint32_t word = *(const uint32_t *)(uintptr_t)c->fn, gw = gcc_brk_word();
    if (word != BRK_3E8 || word != gw)
      fail(i, 0, "trap-word", "the word at the block is %#x, brk #0x3e8 is %#x, GCC's trap %#x", word,
           BRK_3E8, gw);
    checks++;
    if (sig_sp != bt_sp_call)
      fail(i, 0, "trap-sp", "sp %#llx at the trap, entered with %#llx", (unsigned long long)sig_sp,
           (unsigned long long)bt_sp_call);
    for (int k = 0; k < NREGS; k++) {
      checks++;
      if (sig_regs[k] != bt_in[k])
        fail(i, 0, "reg", "x%d %#llx at the trap, was %#llx", k, (unsigned long long)sig_regs[k],
             (unsigned long long)bt_in[k]);
    }
    checks++;
    if (sig_regs[30] != bt_ret)
      fail(i, 0, "x30", "x30 %#llx at the trap, the return address is %#llx",
           (unsigned long long)sig_regs[30], (unsigned long long)bt_ret);
    checks++;
    if ((sig_pstate & 0xf0000000ULL) != bt_nzcv_in)
      fail(i, 0, "nzcv", "NZCV %#llx at the trap, was %#llx",
           (unsigned long long)(sig_pstate & 0xf0000000ULL), (unsigned long long)bt_nzcv_in);
    for (int j = 0; j < 8; j++) {
      checks++;
      if (!sig_have_v) fail(i, 0, "simd", "no fpsimd record in the signal context for d%d", 8 + j);
      else if (sig_v[j] != bt_vin[j])
        fail(i, 0, "simd", "d%d %#llx at the trap, was %#llx", 8 + j, (unsigned long long)sig_v[j],
             (unsigned long long)bt_vin[j]);
    }
  }
  cur_runs++;
  t_runs++;
  fflush(stdout);
  pid_t pid = fork();
  if (pid < 0) {
    perror("fork");
    exit(2);
  }
  if (pid == 0) {
    struct rlimit rl = {0, 0};
    setrlimit(RLIMIT_CORE, &rl);
    signal(SIGTRAP, SIG_DFL);
    signal(SIGILL, SIG_DFL);
    signal(SIGSEGV, SIG_DFL);
    signal(SIGBUS, SIG_DFL);
    alarm(30);
    in_block = 1;
    bt_call();
    _exit(0);
  }
  int st = 0;
  if (waitpid(pid, &st, 0) != pid) {
    perror("waitpid");
    exit(2);
  }
  checks++;
  if (!WIFSIGNALED(st) || WTERMSIG(st) != SIGTRAP) {
    if (WIFEXITED(st)) fail(i, 1, "child-return", "the child exited %d: the block returned", WEXITSTATUS(st));
    else fail(i, 1, "child-signal", "the child was killed by signal %d, not SIGTRAP (%d)",
              WIFSIGNALED(st) ? WTERMSIG(st) : -1, SIGTRAP);
  }
  cur_runs++;
  t_runs++;
}

/* bt_misalign's load is its second instruction (trampoline.S): the fault must be SIGBUS there. */
static int sigbus_selftest(void) {
  bus_mode = 1;
  caught = 0;
  if (sigsetjmp(jb, 1) == 0) {
    bt_misalign();
    bus_mode = 0;
    printf("sigbus self-test: FAILED: a load through a misaligned sp did not fault\n");
    return 1;
  }
  bus_mode = 0;
  int sig = caught;
  uintptr_t load = (uintptr_t)bt_misalign + 4;
  if (sig != SIGBUS || sig_pc != load) {
    printf("sigbus self-test: FAILED: signal %d at pc %#llx, expected SIGBUS (%d) at the load %#llx\n",
           sig, (unsigned long long)sig_pc, SIGBUS, (unsigned long long)load);
    return 1;
  }
  printf("sigbus self-test: ok (a load through a misaligned sp raises SIGBUS at the load)\n");
  return 0;
}

static void print_table(void) {
  for (int i = 0; i < BT_NCASES; i++) {
    const struct bt_case *c = &bt_cases[i];
    printf("bt_f%d kind=%s w=%d dst=%d src=%d a=%d b=%d cc=%s flags=%s ra=%d rb=%d cw=%d "
           "imm=0x%llx key=%u tag=%s%s%s\n",
           i, kind_names[c->kind], c->w, c->dst, c->src, c->a, c->b, cc_names[c->cc],
           c->cmp ? "cmp" : "tramp", c->ra, c->rb, c->cw, c->imm, c->key, c->tag,
           *c->role ? " " : "", c->role);
  }
}

static void print_tallies(void) {
  static const int ws[3] = {16, 32, 64};
  for (int k = 0; k < 3; k++)
    for (int x = 0; x < 3; x++)
      printf("tally %s %d runs=%ld zero=%ld zraw=%ld ones=%ld bits=0x%llx nzcv=0x%x rand=%ld randmin=%ld\n",
             kind_names[k], ws[x], b_runs[k][x], b_zero[k][x], b_zraw[k][x], b_ones[k][x],
             (unsigned long long)b_bits[k][x], b_nzcv[k][x], b_rand[k][x], b_randmin[k][x]);
  for (int k = 0; k < 2; k++)
    for (int cc = 0; cc < 16; cc++)
      for (int x = 0; x < 2; x++)
        for (int y = 0; y < 2; y++)
          if (y) {
            printf("tally %s %s %d cmp runs=%ld taken=%ld not=%ld", kind_names[K_GPR + k], cc_names[cc],
                   x ? 64 : 32, s_runs[k][cc][x][y], s_taken[k][cc][x][y], s_not[k][cc][x][y]);
            for (int q = 0; q < 2; q++) {
              printf(" pairs%d=", q ? 64 : 32);
              int any = 0;
              for (int a = 0; a < NNAMES; a++)
                for (int b = 0; b < NNAMES; b++)
                  if (s_seen[k][cc][x][q][a][b]) printf("%s%s:%s", any++ ? "," : "", val_names[a], val_names[b]);
              if (!any) printf("-");
            }
            printf(" rand=%ld randmin=%ld\n", s_rand[k][cc][x], s_randmin[k][cc][x]);
          } else
            printf("tally %s %s %d tramp runs=%ld taken=%ld not=%ld nzcv=0x%x\n", kind_names[K_GPR + k],
                   cc_names[cc], x ? 64 : 32, s_runs[k][cc][x][y], s_taken[k][cc][x][y],
                   s_not[k][cc][x][y], s_nzcv[k][cc][x]);
  printf("tally movimm 32 runs=%ld\ntally movimm 64 runs=%ld\ntally trap runs=%ld\n", m_runs[0],
         m_runs[1], t_runs);
}

int main(int argc, char **argv) {
  setvbuf(stdout, NULL, _IOLBF, 0);
  for (int i = 0; i < BT_NCASES; i++)
    if (bt_cases[i].fn != bt_fns[i]) {
      printf("builtins: case %d calls %p, not its function bt_f%d at %p\n", i,
             (void *)(uintptr_t)bt_cases[i].fn, i, (void *)(uintptr_t)bt_fns[i]);
      return 2;
    }
  if (argc == 2 && strcmp(argv[1], "--table") == 0) {
    print_table();
    return 0;
  }
  stack_t ss = {.ss_sp = altstack, .ss_size = sizeof altstack, .ss_flags = 0};
  if (sigaltstack(&ss, NULL) != 0) {
    perror("sigaltstack");
    return 2;
  }
  struct sigaction sv;
  memset(&sv, 0, sizeof sv);
  sv.sa_sigaction = on_signal;
  sv.sa_flags = SA_SIGINFO | SA_ONSTACK | SA_NODEFER;
  sigaction(SIGTRAP, &sv, NULL);
  sigaction(SIGILL, &sv, NULL);
  sigaction(SIGSEGV, &sv, NULL);
  sigaction(SIGBUS, &sv, NULL);
  if (argc == 2 && strcmp(argv[1], "--sigbus-selftest") == 0) return sigbus_selftest();
  uint64_t seed = argc > 1 ? strtoull(argv[1], 0, 10) : 1;
  int limit = argc > 2 ? atoi(argv[2]) : BT_NCASES;
  break_sp = argc > 3 && strcmp(argv[3], "sp") == 0;
  break_v = argc > 3 && strcmp(argv[3], "simd") == 0;
  if (limit > BT_NCASES) limit = BT_NCASES;
  long runs = 0;
  for (int i = 0; i < limit; i++) {
    const struct bt_case *c = &bt_cases[i];
    cur_failed = 0;
    cur_runs = 0;
    cur_nrnd = 0;
    long long checks0 = checks;
    if (c->kind == K_TRAP) {
      if (break_sp || break_v) continue;
      run_trap(i, seed);
    } else {
      int n = c->kind <= K_CTZ ? BUILTIN_RUNS
          : c->kind == K_MOVIMM ? MOVIMM_RUNS
          : c->cmp ? CMP_RUNS : TRAMP_RUNS;
      for (int r = 0; r < n; r++) run_block(i, r, seed);
      if (c->kind <= K_CTZ) finish_random(c);
      if (c->cmp && c->ra != c->rb) finish_cmp_random(c);
    }
    runs += cur_runs;
    printf("done case %d runs=%d checks=%lld failed=%d\n", i, cur_runs, checks - checks0, cur_failed);
    failures += cur_failed;
  }
  print_tallies();
  printf("builtins: %d cases, %ld runs, %lld checks, %d failures\n", limit, runs, checks, failures);
  return failures != 0;
}
