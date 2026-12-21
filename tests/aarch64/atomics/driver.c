/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 */
/* The AArch64 atomics harness's driver (milestone 20, step 20.20a; tests/aarch64/atomics/run.sh).

   Linked with the generator's atomics.s, atomics_forced.s and atomics_retry.s (atomics_table.h),
   call.S (atomics_call: x0-x29 and NZCV in, x0-x29, NZCV and sp out, reentrant) and trampoline.S
   (the sp check's control).

     driver single CPU REPS [ID]    the single-threaded checks of every row (or row ID)
     driver race CPU M [ID]         the four-thread races
     driver sigill CPU              each row's function once, reporting SIGILL and where
     driver sptest CPU              the sp check's control: trampoline.S's block, which moves sp

   Every failure names its claim, `[claim ID]` (docs/ASM-aarch64.md, "The claims and their
   controls"). LXA_ATOMICS_SELFTEST breaks one of the driver's own checks for run.sh's controls
   (`cmodel`, `reorder`, `exit`, `retrykind`, `onepub`, `orlane`: see `selftest` below), and
   LXA_ATOMICS_SIGILL_STOP stops sigill early.

   Every check's result is a ledger line, `RUN <check> <case> <cpu> done EVIDENCE|fail <why>|skip
   <why>` (tests/aarch64/atomics/matrix.py join reads them, and refuses a done without its
   evidence): `calls=N` (the checked calls, counted per kind of call) for single, canary,
   forced and retry (a strong compare-exchange's retry `calls=RETRYOK,RETRY`, each kind's
   apart), and `calls=a,b,c,d` (each thread's) for race, a load or store race adding
   `sync=a,b,c,d` (each thread's synchronized calls after it: thread 0's publications, the
   readers' checked loads). Its output starts with the line `# cpu CPU: hwcap atomics A lrcpc R`
   and, if every case ran, ends with `END MODE`, its verdict line (matrix.py driver requires both
   and validates every record between them). The driver itself exits 0 unless the harness is
   broken (2: a usage error or M below 64).

   single: per row, at every naturally aligned offset of its object in the first 16 bytes of a
   64-byte region of directed canary bytes (0xC0 ^ i; the expected slot's region 0xE0 ^ i), on
   every exit (compare-exchange: success `ok`, compare mismatch `mismatch`, and, through the
   forced copy, the weak store failure `weakfail`), with 8 directed values (0, 1, all ones, the
   sign bit, 0x55.., 0xaa.. and two with distinct bytes, so that a byte lost or moved shows) and
   then REPS random ones; the mismatch exit at least 8n times, the k-th expected value differing
   from the object in bit k (mod 8n) alone, so that a comparison ignoring any bit is seen:
   the result register (the old value zero-extended, or the flag 0/1), the object and the
   expected slot as plain C computes them (cross-checked with GCC's __atomic builtins), every
   byte of both regions outside the object and the slot intact, every register outside the
   declared clobbers kept, NZCV kept unless the flags are declared, and sp kept. The value
   register carries random bits above the width. The forced copy's poison register differs from
   the object in every byte, and the slot must end with the observation, not the poison; its
   counter register, which it sets to its store-exclusive's status, must end 1 (the store ran and
   failed). The
   retry copy (counter 1, an interference value differing from the object in one bit, each bit in
   turn) must show one injected retry: the old value is the interference value, the object the
   operation applied to it, a strong compare-exchange whose first comparison passed fails on the
   retry's, with the interference value in the slot; a strong compare-exchange must also succeed
   after a retry whose interference value equals the expected one (exit `retryok`, run first).
   The counter ends 1 minus the times the loop reached its store-exclusive, which must be 2 (the
   failure edge taken), or 1 for a strong compare-exchange whose reload then mismatches. A weak compare-exchange
   that fails on the `ok` exit is checked as a failure (the object unchanged, the result 0, the
   observation in the slot) and retried only if every check of it passes, at most 8 times.
   Ledger cases: `single ID`, `canary ID@OFFSET@EXIT`, `forced ID`, `retry ID`.

   race: four threads, each pinned to its own CPU where there are four, call the row's function
   through atomics_call, M + 1 times (thread 0) or M times (the others), so that the total N is odd
   (fetch_or, fetch_and and exchange in whole rounds, rounded up: at least M), each recording what
   it gets back; M below 64 is a usage error (matrix.py join refuses a record with a thread below
   64 calls):
     fetch_add, fetch_sub   operand 1: the returned values are exactly init +- k (0 <= k < N), each
                            once, and the object ends init +- N;
     fetch_xor              each thread its own lane bit (bits 0-3, the object starting with
                            only those possibly set): its returned values show its bit
                            alternating and every higher bit clear, and the object ends with each
                            thread's parity;
     fetch_or, fetch_and    in rounds between barriers, each thread sets (clears) its lane bits
                            one at a time, in order; its returned values show exactly its bits
                            so far, every other thread's lane a prefix of its updates (its first
                            k bits set (cleared) and no other), and no bit above the width, and
                            the object ends the round all ones (zeros);
     fetch_nand             operand all ones (a NOT): init returned ceil(N/2) times and ~init
                            floor(N/2) times, and the object ends ~init;
     exchange               in rounds from 0, each thread writing its own values t + 4i + 1
                            (distinct within the round): from 0, the exchange that returned each
                            value leads, through its written value, to the next, through every
                            exchange of the round, to the round's final value (one chain), and
                            each thread's exchanges come along it in its program order;
     cas_*                  a C increment loop: every result is 0 or 1, the old values of the
                            successes are exactly init + k, each once, the object ends init + N,
                            a strong failure reports an observation different from its expected
                            value, and after the race a compare-exchange whose expected value
                            differs from the object in bit 0 returns 0, writes the object to the
                            slot and keeps it;
     load, store            the object starts p0; two writers alternate p1 and p2 (through the
                            store row, or the seq_cst store of the load row's size and path), two
                            readers load (through the load row, or the relaxed load of the store
                            row's): every value read is p0, p1 or p2, and the object ends p1 or p2
                            (p1 0x1122334455667788, p2 its complement, p0 p1 ^ 0x3c.., cut to the
                            width: pairwise different in every byte, and none 0); then thread 0
                            publishes p1 and p2 in turn through the store row, between barriers,
                            and each reader must load exactly it through the load row.
   Ledger case: `race ID`.

   sigill: every row's function is called once with valid operands; a SIGILL is caught
   (sigsetjmp) and reported with its offset in the function: `SIGILL ID yes OFFSET fault=F` or
   `SIGILL ID no fault=F` (F: the generator's offset of the row's first LSE or ldapr instruction,
   -1 if none), which matrix.py driver judges against the expected mapping (refusing a report
   without exactly one line per row). LXA_ATOMICS_SIGILL_STOP (run.sh's control) stops it after
   that many rows. */
#define _GNU_SOURCE
#include <pthread.h>
#include <sched.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>

struct arow {
  const char *id;
  void (*fn)(void), (*forced)(void), (*retry)(void);
  int op, rmw, size, succ, fail, path, weak;
  int ra, re, rv, rr, rp, rk, ri;
  unsigned clob;
  int flags, fault;
};
#include "atomics_table.h"

enum { LOAD, STORE, EXCHANGE, FETCH, CAS, FENCE };
enum { ADD, SUB, AND, OR, XOR, NAND };
enum { BASELINE, RCPC, LSE };

void atomics_call(void (*fn)(void), const uint64_t in[31], uint64_t out[33]);

static const char *cpu = "native";
static int hw_lse, hw_rcpc;
/* LXA_ATOMICS_SELFTEST, run.sh's controls of the driver's own checks: `cmodel` (the C model of
   fetch_nand computes fetch_and), `reorder` (an exchange race's first round replaced by a whole
   chain that visits thread 0's second exchange before its first), `exit` (exit 1 after a
   complete report: run.sh checks every driver's exit status) and `retrykind` (a strong
   compare-exchange's retryok calls made as retry calls), `onepub` (a load or store race's
   synchronized reads after one publication, not two) and `orlane` (an OR or AND race's thread 0
   seeing, in its first value of each round, thread 1's second lane bit updated and its first
   not). */
static const char *selftest = "";

static uint64_t rng = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(uint64_t *s) {
  uint64_t x = *s;
  x ^= x << 13; x ^= x >> 7; x ^= x << 17;
  return *s = x;
}

static uint64_t maskof(int n) { return n == 8 ? ~0ull : (1ull << (8 * n)) - 1; }

static uint64_t rmw_c(int op, uint64_t old, uint64_t v, int n) {
  uint64_t r = 0;
  switch (op) {
  case ADD: r = old + v; break;
  case SUB: r = old - v; break;
  case AND: r = old & v; break;
  case OR: r = old | v; break;
  case XOR: r = old ^ v; break;
  case NAND: r = strcmp(selftest, "cmodel") ? ~(old & v) : old & v; break;
  }
  return r & maskof(n);
}

/* The same through GCC's builtins at the width, on a local object. */
#define GCC_RMW(T)                                                                            \
  do {                                                                                        \
    T o = (T)old, x = (T)v;                                                                   \
    switch (op) {                                                                             \
    case ADD: __atomic_fetch_add(&o, x, __ATOMIC_SEQ_CST); break;                              \
    case SUB: __atomic_fetch_sub(&o, x, __ATOMIC_SEQ_CST); break;                              \
    case AND: __atomic_fetch_and(&o, x, __ATOMIC_SEQ_CST); break;                              \
    case OR: __atomic_fetch_or(&o, x, __ATOMIC_SEQ_CST); break;                                \
    case XOR: __atomic_fetch_xor(&o, x, __ATOMIC_SEQ_CST); break;                              \
    case NAND: __atomic_fetch_nand(&o, x, __ATOMIC_SEQ_CST); break;                            \
    }                                                                                         \
    r = (uint64_t)o;                                                                          \
  } while (0)
static uint64_t rmw_gcc(int op, uint64_t old, uint64_t v, int n) {
  uint64_t r = 0;
  if (n == 1) GCC_RMW(uint8_t); else if (n == 2) GCC_RMW(uint16_t);
  else if (n == 4) GCC_RMW(uint32_t); else GCC_RMW(uint64_t);
  return r;
}

static uint64_t rd(const unsigned char *p, int n) {
  uint64_t v = 0;
  for (int i = n - 1; i >= 0; i--) v = v << 8 | p[i];
  return v;
}
static void wr(unsigned char *p, int n, uint64_t v) {
  for (int i = 0; i < n; i++) p[i] = (unsigned char)(v >> (8 * i));
}

static int runnable(const struct arow *r) {
  return r->path == BASELINE || (r->path == RCPC && hw_rcpc) || (r->path == LSE && hw_lse);
}
static const char *missing(const struct arow *r) { return r->path == LSE ? "no-lse" : "no-rcpc"; }

/* ---- single ---- */

_Alignas(64) static unsigned char objr[64], slotr[64];
static unsigned char canary(int region, int i) { return (unsigned char)(0xC0 ^ i ^ (region ? 0x20 : 0)); }

/* The directed values, then (k >= NDIRECTED) random ones. Two of them have distinct bytes
   (the byte order of a load or store shows). A case's operands (its old value, and its operand
   with the whole register that carries it, the bits above the width random) are drawn once
   (operands()), so that every attempt of the case, a weak compare-exchange's bounded retries
   included, runs on the same ones; every call also gets fresh random values in the other
   registers. */
#define NDIRECTED 8
static uint64_t directed(int k, int n) {
  uint64_t m = maskof(n);
  switch (k < NDIRECTED ? k : NDIRECTED) {
  case 0: return 0;
  case 1: return 1;
  case 2: return m;
  case 3: return 1ull << (8 * n - 1);
  case 4: return 0x5555555555555555ull & m;
  case 5: return 0xaaaaaaaaaaaaaaaaull & m;
  case 6: return 0x0807060504030201ull & m;
  case 7: return 0x1112131415161718ull & m;
  default: return rnd(&rng) & m;
  }
}

/* The exits: op (not a compare-exchange), ok, mismatch, weakfail (the forced copy), and the
   retry copy's two kinds: retry (the interference value differs from the object) and, for a
   strong compare-exchange, retryok (it equals the object: the store-exclusive fails, the
   comparison still passes, and the second attempt must succeed). */
enum { EX_OP, EX_OK, EX_MISMATCH, EX_WEAKFAIL, EX_RETRY, EX_RETRYOK };
static const char *xname[] = {"op", "ok", "mismatch", "weakfail", "retry", "retryok"};
static const char spurious[] = "a spurious weak failure";
struct ops { uint64_t old, v, vreg; };   /* vreg: v's whole register, random above the width */
static struct ops operands(int k, int n) {
  struct ops o;
  o.old = directed(k, n);
  o.v = directed(k < NDIRECTED ? (k + 3) % NDIRECTED : k, n);
  o.vreg = n == 8 ? o.v : (rnd(&rng) << (8 * n)) | o.v;
  return o;
}

/* The call: atomics_call, or for the sp check's control (`driver sptest`) trampoline.S's
   atomics_call_sp, which restores the caller's sp after a block that moved it. */
static void (*caller)(void (*)(void), const uint64_t *, uint64_t *) = atomics_call;

/* One call of row r's function `fn` in kind `x` with the object at `off`, on the case's
   operands `o` (k: the case, for the mismatch and interference bits); returns NULL if every
   check passes, else what failed (in `why`). A weak compare-exchange's `ok` call that returned 0
   is checked as a failure that observed the object (every other invariant included), and
   returns `spurious` if it passes those checks: only then may the caller retry it. */
static char why[512];
static long ncalls[6];   /* the calls of each kind (exit) made: the ledger's counts, per kind */
static const char *one(const struct arow *r, int off, int x, int k, struct ops o) {
  ncalls[x]++;
  const int n = r->size ? r->size : 8;
  const uint64_t m = maskof(n);
  uint64_t in[31], out[33];
  for (int i = 0; i < 30; i++) in[i] = rnd(&rng);
  in[30] = (rnd(&rng) & 0xF) << 28;
  for (int i = 0; i < 64; i++) { objr[i] = canary(0, i); slotr[i] = canary(1, i); }
  unsigned char *obj = objr + off, *slot = slotr + off;
  uint64_t old = o.old, v = o.v, e = 0, poison = 0, inter = 0;
  if (r->op == CAS) {
    e = old;
    /* The k-th mismatch differs from the object in bit k (mod the width) alone: the caller runs
       at least 8n of them, so a comparison that ignores any one bit is seen. */
    if (x == EX_MISMATCH) e = old ^ (1ull << (k % (8 * n)));
    wr(slot, n, e);
  }
  if (r->op != FENCE) wr(obj, n, old);
  if (r->ra >= 0) in[r->ra] = (uint64_t)(uintptr_t)obj;
  if (r->re >= 0) in[r->re] = (uint64_t)(uintptr_t)slot;
  if (r->rv >= 0) in[r->rv] = o.vreg;
  void (*fn)(void) = r->fn;
  if (x == EX_WEAKFAIL) {
    fn = r->forced;
    for (int i = 0; i < n; i++) {
      unsigned char b = (unsigned char)(old >> (8 * i)), p = (unsigned char)(((b + 0x11) & 0x3f) | 1);
      if (p == b) p ^= 2;
      poison |= (uint64_t)p << (8 * i);
    }
    in[r->rp] = poison;
    /* The forced copy copies its store-exclusive's status into xK: it must end 1 (failed). */
    in[r->rk] = 0x5a5a5a5a5a5a5a5aull;
  }
  if (x == EX_RETRY || x == EX_RETRYOK) {
    fn = r->retry;
    /* retry: the interference value differs from the object in bit k (mod the width) alone. */
    inter = x == EX_RETRYOK ? old : (old ^ (1ull << (k % (8 * n)))) & m;
    in[r->rk] = 1;
    in[r->ri] = inter;
  }
  caller(fn, in, out);
  /* The expected effect. */
  uint64_t eobj = old, eres = 0, eslot = e;
  int hasres = r->rr >= 0;
  uint64_t base = x == EX_RETRY ? inter : old;
  int weakspur = 0;
  switch (r->op) {
  case LOAD: eres = old; break;
  case STORE: eobj = v; break;
  case EXCHANGE: eres = base; eobj = v; break;
  case FETCH:
    eres = base; eobj = rmw_c(r->rmw, base, v, n);
    if (eobj != rmw_gcc(r->rmw, base, v, n)) { snprintf(why, sizeof why, "[claim single.model] the C model and GCC disagree"); return why; }
    break;
  case CAS:
    if (x == EX_RETRY) { eobj = inter; eres = 0; eslot = inter; }
    else if (x == EX_RETRYOK) { eobj = v; eres = 1; }
    else if (x == EX_OK && r->weak && out[r->rr] == 0) { eobj = old; eres = 0; eslot = old; weakspur = 1; }
    else if (x == EX_OK) { eobj = v; eres = 1; }
    else { eobj = old; eres = 0; eslot = old; }
    break;
  case FENCE: break;
  }
#define FAILF(...) do { snprintf(why, sizeof why, __VA_ARGS__); return why; } while (0)  /* [relay] each caller names its claim */
  if (hasres && out[r->rr] != eres)
    FAILF("[claim single.result] result x%d = %#llx, want %#llx", r->rr, (unsigned long long)out[r->rr], (unsigned long long)eres);
  if (r->op != FENCE && rd(obj, n) != eobj)
    FAILF("[claim single.object] object %#llx, want %#llx", (unsigned long long)rd(obj, n), (unsigned long long)eobj);
  if (r->op == CAS && rd(slot, n) != eslot)
    FAILF("[claim single.slot] expected slot %#llx, want %#llx%s", (unsigned long long)rd(slot, n), (unsigned long long)eslot,
          x == EX_WEAKFAIL && rd(slot, n) == poison ? " (the poison: no writeback)" : "");
  for (int i = 0; i < 64; i++) {
    if ((r->op == FENCE || i < off || i >= off + n) && objr[i] != canary(0, i))
      FAILF("[claim single.canary] object region byte %d = %#x, canary %#x", i, objr[i], canary(0, i));
    if ((r->op != CAS || i < off || i >= off + n) && slotr[i] != canary(1, i))
      FAILF("[claim single.canary] slot region byte %d = %#x, canary %#x", i, slotr[i], canary(1, i));
  }
  for (int i = 0; i < 30; i++) {
    if ((r->clob >> i) & 1) continue;
    if ((x == EX_RETRY || x == EX_RETRYOK || x == EX_WEAKFAIL) && i == r->rk) continue;   /* checked below */
    if (out[i] != in[i])
      FAILF("[claim single.registers] x%d changed (%#llx to %#llx), not declared clobbered", i, (unsigned long long)in[i],
            (unsigned long long)out[i]);
  }
  /* The retry copy's counter ends 1 minus the times the loop reached its store-exclusive: 2
     when the injected failure was retried (the failure edge taken), 1 for a strong
     compare-exchange whose reload then fails the comparison. */
  if (x == EX_RETRY || x == EX_RETRYOK) {
    const long want = (x == EX_RETRY && r->op == CAS) ? 1 : 2, got = (long)(1 - out[r->rk]);
    if (got != want)
      FAILF("[claim retry.edge] the loop reached its store-exclusive %ld times, want %ld (the injected failure %s)", got, want,
            got < want ? "not retried" : "retried too often");
  }
  if (x == EX_WEAKFAIL && out[r->rk] != 1)
    FAILF("[claim forced.edge] the forced store-exclusive's status %#llx, want 1 (it did not run and fail)",
          (unsigned long long)out[r->rk]);
  if (!r->flags && (out[30] & 0xF0000000ull) != (in[30] & 0xF0000000ull))
    FAILF("[claim single.nzcv] NZCV changed (%#llx to %#llx), not declared clobbered", (unsigned long long)in[30], (unsigned long long)out[30]);
  if (out[31] != out[32])
    FAILF("[claim single.sp] sp %#llx after the block, want %#llx", (unsigned long long)out[31], (unsigned long long)out[32]);
  return weakspur ? spurious : NULL;
}

static int single(int reps, const char *only) {
  for (int ri = 0; ri < ATOMICS_NROWS; ri++) {
    const struct arow *r = &atomics_rows[ri];
    if (only && strcmp(only, r->id)) continue;
    const int n = r->size ? r->size : 8;
    int exits[3], nx = 0;
    if (r->op == CAS) { exits[nx++] = EX_OK; exits[nx++] = EX_MISMATCH; if (r->forced) exits[nx++] = EX_WEAKFAIL; }
    else exits[nx++] = EX_OP;
    if (!runnable(r)) {
      printf("RUN single %s %s skip %s\n", r->id, cpu, missing(r));
      if (r->op != FENCE)
        for (int off = 0; off < 16; off += n) for (int j = 0; j < nx; j++)
          printf("RUN canary %s@%d@%s %s skip %s\n", r->id, off, xname[exits[j]], cpu, missing(r));
      if (r->forced) printf("RUN forced %s %s skip %s\n", r->id, cpu, missing(r));
      if (r->retry) printf("RUN retry %s %s skip %s\n", r->id, cpu, missing(r));
      continue;
    }
    const char *sfail = NULL, *ffail = NULL;
    static char sbuf[600], fbuf[600];
    /* Every directed value, then REPS random ones; `calls` counts the checked calls. */
    const int nk = NDIRECTED + reps;
    long scalls = 0, fcalls = 0;
    if (r->op == FENCE) {
      const long before = ncalls[EX_OP];
      for (int k = 0; k < nk && !sfail; k++)
        if (one(r, 0, EX_OP, k, operands(k, n))) { snprintf(sbuf, sizeof sbuf, "%s", why); sfail = sbuf; }
      scalls = ncalls[EX_OP] - before;
    } else {
      for (int off = 0; off < 16; off += n)
        for (int j = 0; j < nx; j++) {
          const char *f = NULL;
          const long before = ncalls[exits[j]];
          const int kn = exits[j] == EX_MISMATCH && 8 * n > nk ? 8 * n : nk;   /* every bit */
          for (int k = 0; k < kn && !f; k++) {
            const struct ops o = operands(k, n);
            f = one(r, off, exits[j], k, o);
            /* A weak compare-exchange may fail spuriously (architecturally allowed): a success
               case that failed, with every invariant of a failure checked, is retried up to 8
               times. Any other diagnostic counts at once. */
            for (int t = 0; f == spurious && t < 8; t++) f = one(r, off, exits[j], k, o);
            if (f == spurious) f = "[claim single.weak-bounded] the weak compare-exchange failed spuriously 9 times running";
          }
          const long calls = ncalls[exits[j]] - before;   /* this exit's, counted by one() */
          scalls += calls;
          if (exits[j] == EX_WEAKFAIL) fcalls += calls;
          if (f) {
            printf("RUN canary %s@%d@%s %s fail %s\n", r->id, off, xname[exits[j]], cpu, f);
            if (!sfail) { snprintf(sbuf, sizeof sbuf, "at offset %d, %s: %s", off, xname[exits[j]], f); sfail = sbuf; }
            if (exits[j] == EX_WEAKFAIL && !ffail) { snprintf(fbuf, sizeof fbuf, "at offset %d: %s", off, f); ffail = fbuf; }
          } else {
            printf("RUN canary %s@%d@%s %s done calls=%ld\n", r->id, off, xname[exits[j]], cpu, calls);
          }
        }
    }
    if (sfail) printf("RUN single %s %s fail %s\n", r->id, cpu, sfail);
    else printf("RUN single %s %s done calls=%ld\n", r->id, cpu, scalls);
    if (r->forced) {
      if (ffail) printf("RUN forced %s %s fail %s\n", r->id, cpu, ffail);
      else printf("RUN forced %s %s done calls=%ld\n", r->id, cpu, fcalls);
    }
    if (r->retry) {
      /* A strong compare-exchange the retryok kind first, then every retry row the interference
         kind, with an interference value differing in each bit in turn. */
      const char *f = NULL;
      const long ok0 = ncalls[EX_RETRYOK], re0 = ncalls[EX_RETRY];
      const int kr = 8 * n > nk ? 8 * n : nk;
      /* (The `retrykind` self-test runs the first kind as the second.) */
      const int first = strcmp(selftest, "retrykind") ? EX_RETRYOK : EX_RETRY;
      if (r->op == CAS) for (int k = 0; k < nk && !f; k++) f = one(r, 0, first, k, operands(k, n));
      for (int k = 0; k < kr && !f; k++) f = one(r, 0, EX_RETRY, k, operands(k, n));
      /* The counts per kind, as one() counted them: a strong compare-exchange's retryok and
         retry calls apart, so that each kind's count is checked on its own. */
      if (f) printf("RUN retry %s %s fail %s\n", r->id, cpu, f);
      else if (r->op == CAS) printf("RUN retry %s %s done calls=%ld,%ld\n", r->id, cpu, ncalls[EX_RETRYOK] - ok0, ncalls[EX_RETRY] - re0);
      else printf("RUN retry %s %s done calls=%ld\n", r->id, cpu, ncalls[EX_RETRY] - re0);
    }
  }
  return 0;
}

/* ---- sptest: the sp check's control ---- */

void lxa_test_sp_drop(void);
void atomics_call_sp(void (*fn)(void), const uint64_t in[31], uint64_t out[33]);

/* trampoline.S's block, which moves sp by 16 and keeps every register and NZCV, run by `one` as
   a fence-like row through atomics_call_sp: the sp check must fail it. */
static int sptest(void) {
  static const struct arow t = {"sp-test", lxa_test_sp_drop, 0, 0, FENCE, 0, 0, 0, 0, BASELINE, 0,
                                -1, -1, -1, -1, 0, 0, 0, 0u, 0, -1};
  caller = atomics_call_sp;
  const char *f = one(&t, 0, EX_OP, 0, operands(0, 8));
  if (f) printf("RUN single sp-test %s fail %s\n", cpu, f);
  else printf("RUN single sp-test %s done calls=1\n", cpu);
  return 0;
}

/* ---- race ---- */

struct rctx {
  const struct arow *r, *peer;   /* peer: the tearing race's other row */
  int t, ops;
  unsigned char *obj;
  uint64_t init;
  uint64_t *got;                 /* the values returned */
  int ngot;
  long calls;                    /* the block calls this thread made in the race */
  long sync;                     /* load and store: its synchronized calls after the race (the
                                    publications, thread 0; the checked reads, the readers) */
  char err[256];
  pthread_barrier_t *bar;
  int xr, xrounds;               /* exchange: the operations a thread makes per round, the rounds */
  uint64_t *fins;                /* exchange: the object at the end of each round (thread 0);
                                    load and store: the object after the race (thread 0) */
};
/* A thread's failure: the first one is kept. */
#define TFAIL(...) do { if (!c->err[0]) snprintf(c->err, sizeof c->err, __VA_ARGS__); } while (0)  /* [relay] each caller names its claim */

/* The load and store races' patterns: p0 the initial value, p1 and p2 the writers'. They differ
   pairwise in every byte, and none is 0. */
static uint64_t pat(int k, uint64_t m) {
  const uint64_t p1 = 0x1122334455667788ull;
  return (k == 0 ? p1 ^ 0x3c3c3c3c3c3c3c3cull : k == 1 ? p1 : ~p1) & m;
}

static int cpus[4], ncpus;
#define NPUB 2   /* the load and store races' synchronized publications (p1, then p2) */

static uint64_t call1(const struct arow *r, unsigned char *obj, unsigned char *slot, uint64_t v, uint64_t *res) {
  uint64_t in[31] = {0}, out[33];
  if (r->ra >= 0) in[r->ra] = (uint64_t)(uintptr_t)obj;
  if (r->re >= 0) in[r->re] = (uint64_t)(uintptr_t)slot;
  if (r->rv >= 0) in[r->rv] = v;
  atomics_call(r->fn, in, out);
  if (res) *res = r->rr >= 0 ? out[r->rr] : 0;
  return out[31] == out[32] ? 0 : 1;
}

static void pin(int t) {
  if (ncpus < 1) return;
  cpu_set_t s;
  CPU_ZERO(&s);
  CPU_SET(cpus[t % ncpus], &s);
  sched_setaffinity(0, sizeof s, &s);
}

/* Whether every lane of V (thread u's bits u, u + 4, ... below the width, N bytes) is a prefix of
   its owner's updates: its first k bits set (OR) or clear (AND), for some k, and the rest not. */
static int lanes_ok(uint64_t v, int n, int or_) {
  for (int u = 0; u < 4; u++) {
    int open = 1;
    for (int b = u; b < 8 * n; b += 4) {
      const int done = (int)((v >> b) & 1) == or_;
      if (done && !open) return 0;
      if (!done) open = 0;
    }
  }
  return 1;
}

static void *racer(void *arg) {
  struct rctx *c = arg;
  const struct arow *r = c->r;
  const int n = r->size;
  const uint64_t m = maskof(n);
  pin(c->t);
  pthread_barrier_wait(c->bar);
  _Alignas(16) unsigned char slot[16];
  uint64_t res;
  if (r->op == FETCH && (r->rmw == OR || r->rmw == AND)) {
    int lane[64], nl = 0;
    for (int b = c->t; b < 8 * n; b += 4) lane[nl++] = b;
    uint64_t lanemask = 0;
    for (int i = 0; i < nl; i++) lanemask |= 1ull << lane[i];
    /* Whole rounds, rounded up, so that every thread makes at least M calls. */
    const int M = c->ops - (c->t == 0), rounds = (M + nl - 1) / nl;   /* the same for every thread */
    for (int rd_ = 0; rd_ < rounds; rd_++) {
      if (c->t == 0) wr(c->obj, n, r->rmw == OR ? 0 : m);
      pthread_barrier_wait(c->bar);
      uint64_t mine = r->rmw == OR ? 0 : lanemask;
      for (int i = 0; i < nl; i++) {
        uint64_t bitv = 1ull << lane[i];
        call1(r, c->obj, slot, r->rmw == OR ? bitv : (m & ~bitv), &res); c->calls++;
        if (i == 0 && c->t == 0 && !strcmp(selftest, "orlane")) res = r->rmw == OR ? (res | 0x20) & ~2ull : (res & ~0x20ull) | 2;
        if (res & ~m)   /* every value returned is the object's, at the width (zero-extended) */
          TFAIL("[claim race.or-and] thread %d got %#llx, with a bit above the width set", c->t, (unsigned long long)res);
        else if ((res & lanemask) != mine)
          TFAIL("[claim race.or-and] thread %d got %#llx, its lane %#llx", c->t, (unsigned long long)res, (unsigned long long)mine);
        else if (!lanes_ok(res, n, r->rmw == OR))
          TFAIL("[claim race.or-and] thread %d got %#llx, in which another thread's lane is no prefix of its updates", c->t,
                (unsigned long long)res);
        mine = r->rmw == OR ? (mine | bitv) : (mine & ~bitv);
      }
      pthread_barrier_wait(c->bar);
      if (c->t == 0 && rd(c->obj, n) != (r->rmw == OR ? m : 0))
        TFAIL("[claim race.or-and] round %d ended %#llx", rd_, (unsigned long long)rd(c->obj, n));
      pthread_barrier_wait(c->bar);
    }
    return 0;
  }
  if (r->op == EXCHANGE) {
    /* Rounds from 0, each thread writing its own values t + 4i + 1 (distinct in a round), so
       that every returned value names the exchange it came from: the round's exchanges must
       form one chain from 0 to the round's final value. */
    for (int rd_ = 0; rd_ < c->xrounds; rd_++) {
      if (c->t == 0) wr(c->obj, n, 0);
      pthread_barrier_wait(c->bar);
      for (int i = 0; i < c->xr; i++) {
        call1(r, c->obj, slot, (uint64_t)(c->t + 4 * i + 1) & m, &res); c->calls++;
        c->got[rd_ * c->xr + i] = res;
      }
      pthread_barrier_wait(c->bar);
      if (c->t == 0) c->fins[rd_] = rd(c->obj, n);
      pthread_barrier_wait(c->bar);
    }
    return 0;
  }
  for (int i = 0; i < c->ops; i++) {
    switch (r->op) {
    case FETCH: {
      uint64_t v = r->rmw == XOR ? 1ull << c->t : r->rmw == NAND ? m : 1;
      call1(r, c->obj, slot, v, &res); c->calls++;
      if (r->rmw == XOR) {
        /* The object starts with only bits 0-3 possibly set, and each thread toggles its own one
           of them: every value returned has every higher bit clear. */
        if (res & ~0xFull)
          TFAIL("[claim race.xor] thread %d op %d got %#llx, with a bit above bit 3 set, which no thread toggles", c->t, i,
                (unsigned long long)res);
        uint64_t want = ((c->init >> c->t) ^ (uint64_t)i) & 1;
        if (((res >> c->t) & 1) != want)
          TFAIL("[claim race.xor] thread %d op %d saw its bit %llu, want %llu", c->t, i,
                (unsigned long long)((res >> c->t) & 1), (unsigned long long)want);
      }
      c->got[c->ngot++] = res;
      break;
    }
    case CAS: {
      uint64_t e = rd(c->obj, n);
      for (;;) {
        wr(slot, n, e);
        call1(r, c->obj, slot, (e + 1) & m, &res); c->calls++;
        if (res == 1) { c->got[c->ngot++] = e; break; }
        /* A compare-exchange's result is exactly 0 or 1; after a failure the thread stops. */
        if (res != 0) { TFAIL("[claim race.cas-result] thread %d: a compare-exchange returned %#llx, not 0 or 1", c->t, (unsigned long long)res); return 0; }
        uint64_t obs = rd(slot, n);
        if (!r->weak && obs == e) {
          TFAIL("[claim race.cas-strong] a strong compare-exchange failed with the expected value %#llx observed", (unsigned long long)e);
          return 0;
        }
        e = obs;
      }
      break;
    }
    case LOAD: case STORE: {
      const struct arow *ld = r->op == LOAD ? r : c->peer, *st = r->op == STORE ? r : c->peer;
      /* The object starts p0; two writers alternate p1 and p2: a value read that is none of
         the three is torn, byte-permuted or invented. */
      uint64_t p0 = pat(0, m), p1 = pat(1, m), p2 = pat(2, m);
      if (c->t < 2) { call1(st, c->obj, slot, (i + c->t) & 1 ? p2 : p1, NULL); c->calls++; }
      else {
        call1(ld, c->obj, slot, 0, &res); c->calls++;
        if (res != p0 && res != p1 && res != p2)
          TFAIL("[claim race.load] torn value %#llx (patterns %#llx, %#llx, %#llx)", (unsigned long long)res,
                (unsigned long long)p0, (unsigned long long)p1, (unsigned long long)p2);
      }
      break;
    }
    }
  }
  if (r->op == LOAD || r->op == STORE) {
    /* The object after the race (thread 0, for the final-pattern check), then the synchronized
       reads: thread 0 publishes p1 and then p2 through the store row, each between barriers,
       and each reader must then load exactly it through the load row. */
    const struct arow *ld = r->op == LOAD ? r : c->peer, *st = r->op == STORE ? r : c->peer;
    pthread_barrier_wait(c->bar);
    if (c->t == 0) c->fins[0] = rd(c->obj, n);
    /* (The `onepub` self-test publishes p1 only.) */
    const int npub = strcmp(selftest, "onepub") ? NPUB : 1;
    for (int k = 1; k <= npub; k++) {
      pthread_barrier_wait(c->bar);
      if (c->t == 0) { call1(st, c->obj, slot, pat(k, m), NULL); c->sync++; }
      pthread_barrier_wait(c->bar);
      if (c->t >= 2) {
        call1(ld, c->obj, slot, 0, &res); c->sync++;
        if (res != pat(k, m))
          TFAIL("[claim race.load-sync] thread %d loaded %#llx after the publication of %#llx", c->t,
                (unsigned long long)res, (unsigned long long)pat(k, m));
      }
    }
  }
  return 0;
}

static int cmpu64(const void *a, const void *b) {
  uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
  return x < y ? -1 : x > y;
}

static const struct arow *find(const char *id) {
  for (int i = 0; i < ATOMICS_NROWS; i++) if (!strcmp(atomics_rows[i].id, id)) return &atomics_rows[i];
  return NULL;
}

static const char *pathname(int p) { return p == BASELINE ? "baseline" : p == RCPC ? "rcpc" : "lse"; }

static long race_calls[4], race_sync[4];   /* the last race1's block calls per thread, in the race
                                              and synchronized after it (the ledger's evidence) */
static const char *race1(const struct arow *r, int M, char *buf, size_t bl) {
  const int n = r->size;
  const uint64_t m = maskof(n);
  const struct arow *peer = NULL;
  if (r->op == LOAD || r->op == STORE) {
    char id[64];
    snprintf(id, sizeof id, r->op == LOAD ? "store.%d.seq_cst.-.%s" : "load.%d.relaxed.-.%s", n, pathname(r->path));
    peer = find(id);
    if (!peer) { snprintf(buf, bl, "[harness] no peer row %s", id); return buf; }
  }
  _Alignas(64) static unsigned char objbuf[64];
  unsigned char *obj = objbuf + 8;
  uint64_t init = r->op == FETCH && r->rmw == NAND ? (0x3c3c3c3c3c3c3c3cull & m) : (rnd(&rng) & m);
  if (r->op == LOAD || r->op == STORE) init = pat(0, m);
  if (r->op == FETCH && r->rmw == XOR) init = rnd(&rng) & 0xF;
  memset(objbuf, 0, sizeof objbuf);
  wr(obj, n, init);
  pthread_barrier_t bar;
  pthread_barrier_init(&bar, NULL, 4);
  struct rctx c[4];
  pthread_t th[4];
  int total = 0;
  /* exchange: rounds of xr operations a thread, its values below the width's range, rounded up
     so that every thread makes at least M. */
  const int xr = (uint64_t)M < (m - 1) / 4 ? M : (int)((m - 1) / 4), xrounds = (M + xr - 1) / xr;
  uint64_t *fins = calloc((size_t)xrounds + 1, sizeof(uint64_t));
  for (int t = 0; t < 4; t++) {
    memset(&c[t], 0, sizeof c[t]);
    c[t].r = r; c[t].peer = peer; c[t].t = t; c[t].ops = M + (t == 0); c[t].obj = obj; c[t].init = init;
    c[t].got = calloc((size_t)(c[t].ops > xr * xrounds ? c[t].ops : xr * xrounds) + 1, sizeof(uint64_t));
    c[t].bar = &bar;
    c[t].xr = xr; c[t].xrounds = xrounds; c[t].fins = fins;
    total += c[t].ops;
  }
  for (int t = 0; t < 4; t++) pthread_create(&th[t], NULL, racer, &c[t]);
  for (int t = 0; t < 4; t++) pthread_join(th[t], NULL);
  pthread_barrier_destroy(&bar);
  const char *res = NULL;
#define RFAIL(...) do { snprintf(buf, bl, __VA_ARGS__); res = buf; } while (0)  /* [relay] each caller names its claim */
  /* The store race's object after the race first (the synchronized reads that follow it would
     also see a dropped store), then each thread's failure. */
  if ((r->op == LOAD || r->op == STORE) && fins[0] != pat(1, m) && fins[0] != pat(2, m))
    RFAIL("[claim race.store] final %#llx is no writer's pattern (%#llx, %#llx)", (unsigned long long)fins[0],
          (unsigned long long)pat(1, m), (unsigned long long)pat(2, m));
  for (int t = 0; t < 4 && !res; t++) if (c[t].err[0]) RFAIL("%s", c[t].err);   /* [relay] tagged by TFAIL */
  for (int t = 0; t < 4; t++) { race_calls[t] = c[t].calls; race_sync[t] = c[t].sync; }
  uint64_t fin = rd(obj, n);
  if (!res && r->op == EXCHANGE && !strcmp(selftest, "reorder")) {
    /* The control: round 0 replaced by one whole chain from 0 through every exchange, thread 0's
       second exchange first, then its first, then every other in program order. */
    uint64_t prev = 0;
    for (int k = 0; k < 4 * xr; k++) {
      const int t = k / xr, i = k < 2 ? 1 - k : k % xr;
      c[t].got[i] = prev;
      prev = (uint64_t)(t + 4 * i + 1) & m;
    }
    fins[0] = prev;
  }
  if (!res && r->op == EXCHANGE) {
    /* Per round: who[v] is the exchange (t * xr + i) that returned v; from 0, each exchange's
       written value must lead to the next, through all 4 xr of them, to the final value, and
       each thread's exchanges must come in its program order (i increasing). */
    int *who = malloc(((size_t)4 * xr + 2) * sizeof(int));
    for (int rd_ = 0; rd_ < xrounds && !res; rd_++) {
      for (int v = 0; v <= 4 * xr; v++) who[v] = -1;
      for (int t = 0; t < 4 && !res; t++)
        for (int i = 0; i < xr && !res; i++) {
          uint64_t v = c[t].got[rd_ * xr + i];
          if (v > (uint64_t)(4 * xr)) RFAIL("[claim race.exchange] round %d: thread %d got %#llx, never written", rd_, t, (unsigned long long)v);
          else if (who[v] >= 0) RFAIL("[claim race.exchange] round %d: %#llx returned twice", rd_, (unsigned long long)v);
          else who[v] = t * xr + i;
        }
      uint64_t x = 0;
      int steps = 0, last[4] = {-1, -1, -1, -1};
      while (!res && who[x] >= 0 && steps <= 4 * xr) {
        const int op = who[x], t = op / xr, i = op % xr;
        if (i <= last[t])
          RFAIL("[claim race.exchange-order] round %d: thread %d's exchange %d comes after its exchange %d in the chain", rd_, t, i, last[t]);
        last[t] = i;
        x = (uint64_t)(t + 4 * i + 1) & m;
        steps++;
      }
      if (!res && (steps != 4 * xr || x != fins[rd_]))
        RFAIL("[claim race.exchange] round %d: the chain from 0 has %d of %d exchanges and ends %#llx, the object %#llx",
              rd_, steps, 4 * xr, (unsigned long long)x, (unsigned long long)fins[rd_]);
    }
    free(who);
  }
  free(fins);
  if (!res && r->op != LOAD && r->op != STORE && r->op != EXCHANGE && !(r->op == FETCH && (r->rmw == OR || r->rmw == AND))) {
    uint64_t *all = calloc((size_t)total + 1, sizeof(uint64_t)), *want = calloc((size_t)total + 1, sizeof(uint64_t));
    int na = 0, nw = 0;
    for (int t = 0; t < 4; t++) for (int i = 0; i < c[t].ngot; i++) all[na++] = c[t].got[i];
    if (r->op == FETCH && r->rmw == XOR) {
      uint64_t want_fin = init;
      for (int t = 0; t < 4; t++) if (c[t].ops & 1) want_fin ^= 1ull << t;
      if (fin != want_fin) RFAIL("[claim race.xor] final %#llx, want %#llx", (unsigned long long)fin, (unsigned long long)want_fin);
    } else if (r->op == FETCH && r->rmw == NAND) {
      int a = 0, b = 0;
      for (int i = 0; i < na; i++) { if (all[i] == init) a++; else if (all[i] == (~init & m)) b++; }
      if (fin != (~init & m) || a != (total + 1) / 2 || b != total / 2)
        RFAIL("[claim race.nand] final %#llx (want %#llx), init returned %d times (want %d), ~init %d (want %d), of %d",
              (unsigned long long)fin, (unsigned long long)(~init & m), a, (total + 1) / 2, b, total / 2, na);
    } else {
      int down = r->op == FETCH && r->rmw == SUB;
      for (int k = 0; k < total; k++) want[nw++] = (down ? init - (uint64_t)k : init + (uint64_t)k) & m;
      uint64_t want_fin = (down ? init - (uint64_t)total : init + (uint64_t)total) & m;
      if (fin != want_fin) RFAIL("[claim race.counter] final %#llx, want %#llx", (unsigned long long)fin, (unsigned long long)want_fin);
      if (!res) {
        qsort(all, (size_t)na, sizeof *all, cmpu64);
        qsort(want, (size_t)nw, sizeof *want, cmpu64);
        if (na != nw || memcmp(all, want, (size_t)na * sizeof *all))
          RFAIL("[claim race.counter] the values returned are not the expected multiset (%d values, want %d)", na, nw);
      }
    }
    free(all); free(want);
  }
  if (!res && r->op == CAS) {
    /* A compare-exchange that must fail, alone after the race: the expected value differs from
       the object in bit 0. It must return exactly 0, write the object to the slot and keep it. */
    _Alignas(16) unsigned char slot[16] = {0};
    uint64_t got;
    wr(slot, n, fin ^ 1);
    call1(r, obj, slot, (fin + 1) & m, &got);
    if (got != 0 || rd(slot, n) != fin || rd(obj, n) != fin)
      RFAIL("[claim race.cas-result] a failing compare-exchange returned %#llx, the slot %#llx and the object %#llx (want 0, %#llx, %#llx)",
            (unsigned long long)got, (unsigned long long)rd(slot, n), (unsigned long long)rd(obj, n),
            (unsigned long long)fin, (unsigned long long)fin);
  }
  for (int t = 0; t < 4; t++) free(c[t].got);
  return res;
}

/* The least M: every fetch_or and fetch_and thread completes a round at every width (8 bytes,
   16 lanes a thread), and each tearing reader loads. */
#define RACE_MIN_M 64
static int race(int M, const char *only) {
  if (M < RACE_MIN_M) { fprintf(stderr, "driver: [claim race.budget] race M %d is below %d\n", M, RACE_MIN_M); return 2; }
  cpu_set_t s;
  if (!sched_getaffinity(0, sizeof s, &s))
    for (int i = 0; i < CPU_SETSIZE && ncpus < 4; i++) if (CPU_ISSET(i, &s)) cpus[ncpus++] = i;
  for (int ri = 0; ri < ATOMICS_NROWS; ri++) {
    const struct arow *r = &atomics_rows[ri];
    if ((only && strcmp(only, r->id)) || r->op == FENCE) continue;
    if (!runnable(r)) { printf("RUN race %s %s skip %s\n", r->id, cpu, missing(r)); continue; }
    char buf[400];
    const char *f = race1(r, M, buf, sizeof buf);
    if (f) printf("RUN race %s %s fail %s\n", r->id, cpu, f);
    else if (r->op == LOAD || r->op == STORE)
      printf("RUN race %s %s done calls=%ld,%ld,%ld,%ld sync=%ld,%ld,%ld,%ld\n", r->id, cpu, race_calls[0], race_calls[1],
             race_calls[2], race_calls[3], race_sync[0], race_sync[1], race_sync[2], race_sync[3]);
    else printf("RUN race %s %s done calls=%ld,%ld,%ld,%ld\n", r->id, cpu, race_calls[0], race_calls[1],
                race_calls[2], race_calls[3]);
    fflush(stdout);
  }
  return 0;
}

/* ---- sigill ---- */

static sigjmp_buf ill_jmp;
static volatile uintptr_t ill_addr;
static void on_ill(int sig, siginfo_t *si, void *uc) {
  (void)sig; (void)uc;
  ill_addr = (uintptr_t)si->si_addr;
  siglongjmp(ill_jmp, 1);
}

/* One row's report: its function called once, a SIGILL caught (sigsetjmp) with its offset. */
static __attribute__((noinline)) void sigill1(const struct arow *r) {
  _Alignas(16) unsigned char o[16] = {0}, sl[16] = {0};
  if (sigsetjmp(ill_jmp, 1) == 0) {
    call1(r, o, sl, 1, NULL);
    printf("SIGILL %s no fault=%d\n", r->id, r->fault);
  } else {
    printf("SIGILL %s yes %ld fault=%d\n", r->id, (long)(ill_addr - (uintptr_t)r->fn), r->fault);
  }
  fflush(stdout);
}

static int sigill(void) {
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_ill;
  sa.sa_flags = SA_SIGINFO | SA_NODEFER;
  sigaction(SIGILL, &sa, NULL);
  /* The early-exit self-test (run.sh): stop after this many rows, as a crash would. */
  const int stop = getenv("LXA_ATOMICS_SIGILL_STOP") ? atoi(getenv("LXA_ATOMICS_SIGILL_STOP")) : ATOMICS_NROWS;
  for (int ri = 0; ri < ATOMICS_NROWS; ri++) {
    if (ri == stop) return 0;
    sigill1(&atomics_rows[ri]);
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "[harness] usage: driver single|race|sigill|sptest CPU [REPS|M] [ID]\n"); return 2; }
  cpu = argv[2];
  unsigned long h = getauxval(AT_HWCAP);
  hw_lse = (h >> 8) & 1;
  hw_rcpc = (h >> 15) & 1;
  if (getenv("LXA_ATOMICS_SELFTEST")) selftest = getenv("LXA_ATOMICS_SELFTEST");
  if (getenv("LXA_ATOMICS_SEED")) rng = strtoull(getenv("LXA_ATOMICS_SEED"), 0, 10) * 0x9E3779B97F4A7C15ull + 1;
  printf("# cpu %s: hwcap atomics %d lrcpc %d\n", cpu, hw_lse, hw_rcpc);
  const char *only = argc > 4 ? argv[4] : NULL;
  int st;
  if (!strcmp(argv[1], "single")) st = single(argc > 3 ? atoi(argv[3]) : 2, only);
  else if (!strcmp(argv[1], "race")) st = race(argc > 3 ? atoi(argv[3]) : 2000, only);
  else if (!strcmp(argv[1], "sigill")) st = sigill();
  else if (!strcmp(argv[1], "sptest")) st = sptest();
  else { fprintf(stderr, "driver: [harness] unknown mode %s\n", argv[1]); return 2; }
  if (!st) printf("END %s\n", argv[1]);   /* the verdict line: every case ran */
  return st ? st : !strcmp(selftest, "exit");
}
