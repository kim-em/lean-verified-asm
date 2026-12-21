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
   readers' checked loads) and a compare-exchange race `ok=a,b,c,d` (each thread's successes,
   counted from its record of its attempts). Its output starts with the line `# cpu CPU: hwcap atomics A lrcpc R`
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
   through atomics_call, each recording what it gets back; M below 64 is a usage error (matrix.py
   join refuses a record with a thread below 64 calls). A read-modify-write row runs in rounds
   between barriers, each thread making a round's calls (a compare-exchange: successes) in whole
   rounds, rounded up to at least M; thread 0 writes each round's initial value and reads its
   final one. Each call is stamped just before and just after it from one seq_cst counter, the
   race's clock. The recorder is checked first: each thread's log has exactly the calls it
   counted, every call's stamps are in order, and all of them are the clock's sequence 0 to
   2N - 1 (N calls), the clock ending at 2N; and, before the race, a live handoff through the same
   recorder (thread 1's update released only once thread 0's is complete) must show thread 1's
   call stamped after thread 0's and form one history. Each round's calls must form one history from the initial value to the final one
   (linearizability): an order of all of them, each thread's in its program order and each call
   after every call that completed (its stamp after) before it was invoked (its stamp before), in
   which each call returned the object as the calls before it left it and applied exactly its own
   update (a failed compare-exchange none, a strong one only on a mismatch), found by a
   depth-first search over each thread's next call. The operands keep a round's values apart, so that the search
   rarely branches:
     fetch_or, fetch_and,   each thread its lane bits t, t + 4, ... below the width (2n a round),
     fetch_xor              one a call, from 0 (fetch_and all ones, fetch_xor a random value):
                            each bit changes once a round;
     fetch_nand             random operands, 2n a round, from a random value;
     exchange               thread t's values t + 4i + 1 (distinct), from 0, min(M, (2^8n - 1) / 4)
                            a round;
     fetch_add, fetch_sub   thread t's operand t + 1, from a random value, min(M, (2^8n - 1) / 10)
                            a round (its values distinct);
     cas_*                  a C increment loop by t + 1, as fetch_add, recording each attempt
                            (its expected value, and a failure's observation in the slot): each
                            thread's successes are exactly a round's in every round, every
                            result is 0 or 1, a strong failure reports an observation different
                            from its expected value (either failure stops the thread), and after
                            the race a compare-exchange whose expected value differs from the
                            object in bit 0 returns 0, writes the object to the slot and keeps it;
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
   synchronized reads after one publication, not two), `orlane` (an OR or AND race's thread 0
   seeing, in its first value of each round, thread 1's second lane bit updated and its first
   not), `otherlanes` (every OR or AND value showing the other threads' lanes as they started the
   round), `stale` (a compare-exchange race's round 0 replaced by a failure observing a value
   overwritten before it was invoked), `casskip` (a compare-exchange race thread moving on
   to its next update after a failed attempt), `dropfail` (a failed attempt counted but not
   logged), `samestamp` (a call's completion stamp its invocation's) and `ownclock` (each
   handoff thread stamping from a clock of its own). */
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

/* A read-modify-write call, as its thread recorded it: its operand (a compare-exchange: the
   desired value), its expected value (a compare-exchange), the old value it returned (a
   compare-exchange: the expected value if it succeeded, its observation if not), whether a
   compare-exchange succeeded, and its invocation and completion stamps: the race's clock (one
   seq_cst counter every thread increments) just before the call and just after it. A call whose
   completion stamp is below another's invocation stamp happens before it (the release and
   acquire of the two increments), so it must come first in the history. */
struct rcall { uint64_t a, e, old, inv, res; int ok; };

struct rctx {
  const struct arow *r, *peer;   /* peer: the tearing race's other row */
  int t, ops;                    /* ops: load and store, the calls a thread makes */
  unsigned char *obj;
  long calls;                    /* the block calls this thread made in the race */
  long sync;                     /* load and store: its synchronized calls after the race (the
                                    publications, thread 0; the checked reads, the readers) */
  char err[256];
  pthread_barrier_t *bar;
  int xr, xrounds;               /* read-modify-write: a round's calls a thread (a compare-exchange:
                                    its successes), the rounds */
  const uint64_t *opv;           /* its operands, xr a round */
  const uint64_t *inits;         /* the object at the start of each round (thread 0 writes it) */
  struct rcall *log;             /* its calls, in program order */
  int nlog, cap;
  int *rstart;                   /* the index in log of each round's first call, and the end */
  uint64_t *clk;                 /* the race's clock */
  int *hflag;                    /* the handoff: thread 0's call is complete */
  uint64_t *fins;                /* read-modify-write: the object at the end of each round (thread 0);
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

/* The race's clock: one seq_cst counter every thread increments around each call (the
   `ownclock` self-test gives each thread a counter of its own). */
static uint64_t stamp(struct rctx *c) { return __atomic_fetch_add(c->clk, 1, __ATOMIC_SEQ_CST); }
static void logc(struct rctx *c, uint64_t a, uint64_t e, uint64_t old, int ok, uint64_t inv, uint64_t res) {
  if (c->nlog == c->cap) {
    c->cap = c->cap ? 2 * c->cap : 256;
    c->log = realloc(c->log, (size_t)c->cap * sizeof *c->log);
    if (!c->log) { fprintf(stderr, "driver: [harness] out of memory\n"); exit(2); }
  }
  c->log[c->nlog++] = (struct rcall){a, e, old, inv, res, ok};
}

/* Thread T's lane bits (T, T + 4, ... below the width, N bytes): its fetch_or, fetch_and and
   fetch_xor operands, one bit a call. */
static uint64_t lanes(int t, int n) {
  uint64_t l = 0;
  for (int b = t; b < 8 * n; b += 4) l |= 1ull << b;
  return l;
}

/* One read-modify-write update of thread C's, with operand A (INIT: the round's initial value;
   I: the call's index in the round), through the recorder: each call stamped before and after
   and logged (a compare-exchange: an increment loop, each attempt). The self-tests (run.sh's
   controls): `orlane`, thread 0's first value of each round with thread 1's second lane bit
   updated and its first not; `otherlanes`, every value with every other thread's lanes as they
   started the round; `casskip`, a compare-exchange moving on after a failed attempt;
   `dropfail`, a failed attempt counted but not logged; `samestamp`, a call's completion stamp
   its invocation's. */
static void rmw1(struct rctx *c, unsigned char *slot, uint64_t a, uint64_t init, int i) {
  const struct arow *r = c->r;
  const int n = r->size;
  const uint64_t m = maskof(n);
  uint64_t res;
  if (r->op != CAS) {
    const uint64_t t0 = stamp(c);
    call1(r, c->obj, slot, a, &res); c->calls++;
    const uint64_t t1 = strcmp(selftest, "samestamp") ? stamp(c) : t0;
    if (r->op == FETCH && (r->rmw == OR || r->rmw == AND)) {
      if (i == 0 && c->t == 0 && !strcmp(selftest, "orlane")) res = r->rmw == OR ? (res | 0x20) & ~2ull : (res & ~0x20ull) | 2;
      if (!strcmp(selftest, "otherlanes")) res = (res & lanes(c->t, n)) | (init & ~lanes(c->t, n));
    }
    logc(c, a, 0, res, 0, t0, t1);
    return;
  }
  uint64_t e = rd(c->obj, n);
  for (;;) {
    const uint64_t d = (e + a) & m;
    wr(slot, n, e);
    const uint64_t t0 = stamp(c);
    call1(r, c->obj, slot, d, &res); c->calls++;
    const uint64_t t1 = strcmp(selftest, "samestamp") ? stamp(c) : t0;
    if (res == 1) { logc(c, d, e, e, 1, t0, t1); return; }
    /* A compare-exchange's result is exactly 0 or 1, and a strong one fails only on a mismatch:
       either failure stops the thread (it could loop forever). */
    if (res != 0) { TFAIL("[claim race.cas-result] thread %d: a compare-exchange returned %#llx, not 0 or 1", c->t, (unsigned long long)res); return; }
    const uint64_t obs = rd(slot, n);
    if (strcmp(selftest, "dropfail")) logc(c, d, e, obs, 0, t0, t1);
    if (!r->weak && obs == e) {
      TFAIL("[claim race.cas-strong] a strong compare-exchange failed with the expected value %#llx observed", (unsigned long long)e);
      return;
    }
    if (!strcmp(selftest, "casskip")) return;
    e = obs;
  }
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
  if (r->op != LOAD && r->op != STORE) {
    /* Rounds between barriers: thread 0 writes the round's initial value, then every thread makes
       its calls in program order, recording each (a compare-exchange: an increment loop, each
       attempt), and thread 0 reads the round's final value. A failure stops the thread's calls,
       not its barriers. */
    for (int rd_ = 0; rd_ < c->xrounds; rd_++) {
      if (c->t == 0) wr(c->obj, n, c->inits[rd_]);
      pthread_barrier_wait(c->bar);
      c->rstart[rd_] = c->nlog;
      for (int i = 0; i < c->xr && !c->err[0]; i++) {
        rmw1(c, slot, c->opv[rd_ * c->xr + i], c->inits[rd_], i);
      }
      pthread_barrier_wait(c->bar);
      if (c->t == 0) c->fins[rd_] = rd(c->obj, n);
      pthread_barrier_wait(c->bar);
    }
    c->rstart[c->xrounds] = c->nlog;
    return 0;
  }
  /* Load and store: the object starts p0; two writers alternate p1 and p2: a value read that
     is none of the three is torn, byte-permuted or invented. */
  const struct arow *ld = r->op == LOAD ? r : c->peer, *st = r->op == STORE ? r : c->peer;
  const uint64_t p0 = pat(0, m), p1 = pat(1, m), p2 = pat(2, m);
  for (int i = 0; i < c->ops; i++) {
    if (c->t < 2) { call1(st, c->obj, slot, (i + c->t) & 1 ? p2 : p1, NULL); c->calls++; }
    else {
      call1(ld, c->obj, slot, 0, &res); c->calls++;
      if (res != p0 && res != p1 && res != p2)
        TFAIL("[claim race.load] torn value %#llx (patterns %#llx, %#llx, %#llx)", (unsigned long long)res,
              (unsigned long long)p0, (unsigned long long)p1, (unsigned long long)p2);
    }
  }
  {
    /* The object after the race (thread 0, for the final-pattern check), then the synchronized
       reads: thread 0 publishes p1 and then p2 through the store row, each between barriers,
       and each reader must then load exactly it through the load row. */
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

/* ---- the read-modify-write history ---- */

/* Call K applied to the object X: whether it can be (its old value is X, and a strong
   compare-exchange that failed expected something else), and the object after it. */
static int apply(const struct arow *r, const struct rcall *k, uint64_t x, uint64_t *nx) {
  if (k->old != x) return 0;
  if (r->op == EXCHANGE) *nx = k->a;
  else if (r->op == CAS) {
    if (!k->ok && !r->weak && k->e == x) return 0;
    *nx = k->ok ? k->a : x;
  } else *nx = rmw_c(r->rmw, x, k->a, r->size);
  return 1;
}

/* A round's search: each thread's calls (q, len), its state (each thread's calls applied, the
   object), the states known to lead nowhere (an open-addressed set), and the deepest reached. */
struct hstate { int p[4]; uint64_t x; };
struct hist {
  const struct arow *r;
  const struct rcall *q[4];
  int len[4];
  struct hstate *seen;
  unsigned char *used;
  size_t cap, nseen;
  long nodes;
  struct hstate best;
  int bestd;
};
#define HIST_NODES (1L << 20)   /* the states a round's search may visit */

static size_t hhash(const struct hstate *s, size_t cap) {
  uint64_t h = s->x * 0x9E3779B97F4A7C15ull;
  for (int t = 0; t < 4; t++) h = (h ^ (uint64_t)s->p[t]) * 0xBF58476D1CE4E5B9ull;
  return (size_t)(h ^ (h >> 31)) & (cap - 1);
}
static int hfind(struct hist *h, const struct hstate *s, int add) {
  if (add && 2 * (h->nseen + 1) > h->cap) {
    struct hstate *os = h->seen;
    unsigned char *ou = h->used;
    const size_t oc = h->cap;
    h->cap = oc ? 2 * oc : 1024;
    h->seen = malloc(h->cap * sizeof *h->seen);
    h->used = calloc(h->cap, 1);
    if (!h->seen || !h->used) { fprintf(stderr, "driver: [harness] out of memory\n"); exit(2); }
    h->nseen = 0;
    for (size_t i = 0; i < oc; i++) if (ou[i]) hfind(h, &os[i], 1);
    free(os); free(ou);
  }
  if (!h->cap) return 0;
  for (size_t i = hhash(s, h->cap);; i = (i + 1) & (h->cap - 1)) {
    if (!h->used[i]) {
      if (add) { h->used[i] = 1; h->seen[i] = *s; h->nseen++; }
      return 0;
    }
    if (h->seen[i].x == s->x && !memcmp(h->seen[i].p, s->p, sizeof s->p)) return 1;
  }
}

/* Whether thread T's next call may come next in state S: its old value fits the object (apply),
   and no other thread's next call completed before it was invoked (that call, and so every later
   one of its thread, would have to come first: real-time order). */
static int ready(const struct hist *h, const struct hstate *s, int t, uint64_t *nx) {
  if (s->p[t] >= h->len[t]) return 0;
  const struct rcall *k = &h->q[t][s->p[t]];
  for (int u = 0; u < 4; u++)
    if (u != t && s->p[u] < h->len[u] && h->q[u][s->p[u]].res < k->inv) return 0;
  return apply(h->r, k, s->x, nx);
}

/* S advanced through every ready call that keeps the object: taking one at once is never wrong
   (any history that takes it later, at the same object, still holds with it moved here: the
   calls between are other threads', none of which it must follow, since it is ready, and moving
   it earlier only eases its own real-time successors). Its depth, the calls applied. */
static int hclose(struct hist *h, struct hstate *s) {
  for (int moved = 1; moved;) {
    moved = 0;
    for (int t = 0; t < 4; t++) {
      uint64_t nx;
      while (ready(h, s, t, &nx) && nx == s->x) { s->p[t]++; moved = 1; }
    }
  }
  const int d = s->p[0] + s->p[1] + s->p[2] + s->p[3];
  if (d > h->bestd) { h->bestd = d; h->best = *s; }
  return d;
}

/* Whether the round's calls form one history from X0 to FIN: an order of all of them, each
   thread's in its program order and every call after each one that completed before it was
   invoked, in which each returned the object as the calls before it left it. A depth-first search (iterative: a round may have tens of thousands of calls); -1 if it
   visits more than HIST_NODES states. */
static int history(struct hist *h, uint64_t x0, uint64_t fin) {
  const int total = h->len[0] + h->len[1] + h->len[2] + h->len[3];
  struct frame { struct hstate s; int next; } *st = malloc(((size_t)total + 1) * sizeof *st);
  if (!st) { fprintf(stderr, "driver: [harness] out of memory\n"); exit(2); }
  int sp = 0, found = 0;
  st[sp].s = (struct hstate){{0, 0, 0, 0}, x0};
  st[sp].next = -1;
  sp++;
  while (sp > 0 && !found) {
    struct frame *f = &st[sp - 1];
    if (f->next < 0) {
      f->next = 0;
      if (hclose(h, &f->s) == total) { found = f->s.x == fin; sp--; continue; }
      if (hfind(h, &f->s, 0)) { sp--; continue; }
      if (++h->nodes > HIST_NODES) { found = -1; break; }
    }
    uint64_t nx = 0;
    int t = f->next;
    while (t < 4 && !ready(h, &f->s, t, &nx)) t++;
    if (t == 4) { hfind(h, &f->s, 1); sp--; continue; }
    f->next = t + 1;
    st[sp].s = f->s;
    st[sp].s.p[t]++;
    st[sp].s.x = nx;
    st[sp].next = -1;
    sp++;
  }
  free(st);
  return found;
}

/* history() over one round's calls Q (LEN each). */
static int hist_ok(const struct arow *r, const struct rcall *const q[4], const int len[4], uint64_t x0, uint64_t fin) {
  struct hist h;
  memset(&h, 0, sizeof h);
  h.r = r;
  h.bestd = -1;
  for (int t = 0; t < 4; t++) { h.q[t] = q[t]; h.len[t] = len[t]; }
  const int ok = history(&h, x0, fin);
  free(h.seen); free(h.used);
  return ok;
}

static const struct arow *find(const char *id) {
  for (int i = 0; i < ATOMICS_NROWS; i++) if (!strcmp(atomics_rows[i].id, id)) return &atomics_rows[i];
  return NULL;
}

static const char *pathname(int p) { return p == BASELINE ? "baseline" : p == RCPC ? "rcpc" : "lse"; }

/* The recorder's own checks, over NT threads' traces C and their clock's final value CLK: each
   thread's log covers exactly the calls it counted (race.record), and the stamps are the clock's
   sequence: each call's invocation stamp below its completion stamp, all 2N of them (N calls)
   exactly 0 to 2N - 1, each once, and the clock ending at 2N (race.stamps). WHAT names the run. */
static int cmpu64(const void *a, const void *b) {
  const uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
  return x < y ? -1 : x > y;
}
static int trace_check(const struct rctx *c, int nt, uint64_t clk, const char *what, char *buf, size_t bl) {
  long total = 0;
  for (int t = 0; t < nt; t++) {
    if (c[t].nlog != c[t].calls) {
      snprintf(buf, bl, "[claim race.record] %s: thread %d logged %d calls, but made %ld", what, t, c[t].nlog, c[t].calls);
      return 1;
    }
    total += c[t].nlog;
  }
  uint64_t *all = malloc(((size_t)total * 2 + 1) * sizeof *all);
  if (!all) { fprintf(stderr, "driver: [harness] out of memory\n"); exit(2); }
  size_t k = 0;
  int bad = 0;
  for (int t = 0; t < nt && !bad; t++)
    for (int j = 0; j < c[t].nlog && !bad; j++) {
      const struct rcall *x = &c[t].log[j];
      if (x->inv >= x->res) {
        snprintf(buf, bl, "[claim race.stamps] %s: thread %d's call %d is stamped %llu to %llu, not in order", what, t, j,
                 (unsigned long long)x->inv, (unsigned long long)x->res);
        bad = 1;
      }
      all[k++] = x->inv; all[k++] = x->res;
    }
  if (!bad) {
    qsort(all, k, sizeof *all, cmpu64);
    for (size_t i = 0; i < k && !bad; i++)
      if (all[i] != i) {
        snprintf(buf, bl, "[claim race.stamps] %s: the stamps are not one clock's 0 to %zu (the %zu-th is %llu)", what, k - 1, i,
                 (unsigned long long)all[i]);
        bad = 1;
      }
    if (!bad && clk != k) {
      snprintf(buf, bl, "[claim race.stamps] %s: the clock ended at %llu, not %zu (twice the calls)", what, (unsigned long long)clk, k);
      bad = 1;
    }
  }
  free(all);
  return bad;
}

/* The handoff: thread 0 makes one update (its first operand of round 0) from round 0's initial
   value, and thread 1, released only once thread 0's call is complete (a flag, release and
   acquire), makes its own, both through the race's recorder. */
static void *handoff_thr(void *arg) {
  struct rctx *c = arg;
  pin(c->t);
  _Alignas(16) unsigned char slot[16];
  if (c->t == 1) while (!__atomic_load_n(c->hflag, __ATOMIC_ACQUIRE)) {}
  rmw1(c, slot, c->opv[0], c->inits[0], 0);
  if (c->t == 0) __atomic_store_n(c->hflag, 1, __ATOMIC_RELEASE);
  return 0;
}
/* The handoff run and its checks: thread 1's first call stamped after thread 0's last
   (race.handoff), the recorder's checks (above), and its calls one history. */
static int handoff(const struct arow *r, unsigned char *obj, uint64_t *const opv[4], const uint64_t *inits, char *buf, size_t bl) {
  struct rctx c[2];
  pthread_t th[2];
  int flag = 0;
  _Alignas(64) static uint64_t clk, own[2];
  clk = own[0] = own[1] = 0;
  wr(obj, r->size, inits[0]);
  for (int t = 0; t < 2; t++) {
    memset(&c[t], 0, sizeof c[t]);
    c[t].r = r; c[t].t = t; c[t].obj = obj; c[t].opv = opv[t]; c[t].inits = inits; c[t].hflag = &flag;
    c[t].clk = strcmp(selftest, "ownclock") ? &clk : &own[t];
  }
  for (int t = 0; t < 2; t++) pthread_create(&th[t], NULL, handoff_thr, &c[t]);
  for (int t = 0; t < 2; t++) pthread_join(th[t], NULL);
  int bad = 0;
  for (int t = 0; t < 2 && !bad; t++) if (c[t].err[0]) { snprintf(buf, bl, "%s", c[t].err); bad = 1; }   /* [relay] tagged by TFAIL */
  if (!bad && c[0].nlog && c[1].nlog && c[1].log[0].inv <= c[0].log[c[0].nlog - 1].res) {
    snprintf(buf, bl, "[claim race.handoff] thread 1's first call, invoked after thread 0's completed, is stamped %llu, not after %llu",
             (unsigned long long)c[1].log[0].inv, (unsigned long long)c[0].log[c[0].nlog - 1].res);
    bad = 1;
  }
  if (!bad && trace_check(c, 2, strcmp(selftest, "ownclock") ? clk : own[0] + own[1], "the handoff", buf, bl)) bad = 1;
  if (!bad) {
    const struct rcall *q[4] = {c[0].log, c[1].log, NULL, NULL};
    const int len[4] = {c[0].nlog, c[1].nlog, 0, 0};
    if (hist_ok(r, q, len, inits[0], rd(obj, r->size)) != 1) {
      snprintf(buf, bl, "[claim race.history] the handoff: no history from %#llx to %#llx", (unsigned long long)inits[0],
               (unsigned long long)rd(obj, r->size));
      bad = 1;
    }
  }
  free(c[0].log); free(c[1].log);
  return bad;
}

static long race_ok[4];                    /* a compare-exchange race's successes per thread */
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
  memset(objbuf, 0, sizeof objbuf);
  wr(obj, n, pat(0, m));
  /* A read-modify-write race's rounds: a thread's calls a round (a compare-exchange: its
     successes), rounded up so that each makes at least M, with operands that keep a round's
     values apart: fetch_or, fetch_and and fetch_xor one lane bit a call (thread t's bits t,
     t + 4, ...: 2n), from 0 (all ones for fetch_and, random for fetch_xor), so that each bit
     changes once; fetch_nand random operands, 2n a round; exchange thread t's values t + 4i + 1
     from 0, all distinct (min(M, (2^8n - 1) / 4) a round); fetch_add, fetch_sub and a
     compare-exchange thread t's t + 1 from a random value, the round's values distinct (min(M,
     (2^8n - 1) / 10) a round). matrix.py's race_round is the same. */
  const int rmw = r->op != LOAD && r->op != STORE, op = r->op == FETCH ? r->rmw : -1;
  const uint64_t xcap = op == OR || op == AND || op == XOR || op == NAND ? (uint64_t)(2 * n)
                        : r->op == EXCHANGE ? m / 4 : m / 10;
  const int xr = !rmw ? 0 : (uint64_t)M < xcap ? M : (int)xcap, xrounds = rmw ? (M + xr - 1) / xr : 0;
  uint64_t *fins = calloc((size_t)xrounds + 1, sizeof(uint64_t)), *inits = calloc((size_t)xrounds + 1, sizeof(uint64_t));
  uint64_t *opv[4];
  for (int rd_ = 0; rd_ < xrounds; rd_++)
    inits[rd_] = op == OR || r->op == EXCHANGE ? 0 : op == AND ? m : rnd(&rng) & m;
  for (int t = 0; t < 4; t++) {
    opv[t] = calloc((size_t)xr * xrounds + 1, sizeof(uint64_t));
    for (int k = 0; k < xr * xrounds; k++) {
      const int i = k % xr;
      const uint64_t bit = 1ull << (t + 4 * (i % (2 * n)));
      opv[t][k] = op == OR || op == XOR ? bit : op == AND ? m & ~bit : op == NAND ? rnd(&rng) & m
                  : r->op == EXCHANGE ? (uint64_t)(t + 4 * i + 1) & m : (uint64_t)(t + 1);
    }
  }
  pthread_barrier_t bar;
  pthread_barrier_init(&bar, NULL, 4);
  struct rctx c[4];
  pthread_t th[4];
  _Alignas(64) static uint64_t clk;
  clk = 0;
  char hbuf[400];
  const int hbad = rmw && handoff(r, obj, opv, inits, hbuf, sizeof hbuf);
  for (int t = 0; t < 4; t++) {
    memset(&c[t], 0, sizeof c[t]);
    c[t].clk = &clk;
    c[t].r = r; c[t].peer = peer; c[t].t = t; c[t].ops = M; c[t].obj = obj;
    c[t].bar = &bar;
    c[t].xr = xr; c[t].xrounds = xrounds; c[t].opv = opv[t]; c[t].inits = inits; c[t].fins = fins;
    c[t].rstart = calloc((size_t)xrounds + 1, sizeof(int));
  }
  for (int t = 0; t < 4; t++) pthread_create(&th[t], NULL, racer, &c[t]);
  for (int t = 0; t < 4; t++) pthread_join(th[t], NULL);
  pthread_barrier_destroy(&bar);
  const char *res = NULL;
#define RFAIL(...) do { snprintf(buf, bl, __VA_ARGS__); res = buf; } while (0)  /* [relay] each caller names its claim */
  /* The store race's object after the race first (the synchronized reads that follow it would
     also see a dropped store), then each thread's failure. */
  if (!rmw && fins[0] != pat(1, m) && fins[0] != pat(2, m))
    RFAIL("[claim race.store] final %#llx is no writer's pattern (%#llx, %#llx)", (unsigned long long)fins[0],
          (unsigned long long)pat(1, m), (unsigned long long)pat(2, m));
  for (int t = 0; t < 4 && !res; t++) if (c[t].err[0]) RFAIL("%s", c[t].err);   /* [relay] tagged by TFAIL */
  /* The handoff's verdict, then the race's own trace (the recorder's checks). */
  if (!res && hbad) RFAIL("%s", hbuf);   /* [relay] tagged by handoff() */
  if (!res && rmw && trace_check(c, 4, clk, "the race", buf, bl)) res = buf;
  for (int t = 0; t < 4; t++) { race_calls[t] = c[t].calls; race_sync[t] = c[t].sync; race_ok[t] = 0; }
  uint64_t fin = rd(obj, n);
  /* A compare-exchange race's successes, counted from each thread's record of its attempts,
     apart from them: exactly xr a round (the ledger's ok= has each thread's total). */
  for (int t = 0; t < 4 && r->op == CAS; t++)
    for (int rd_ = 0; rd_ < xrounds; rd_++) {
      int k = 0;
      for (int j = c[t].rstart[rd_]; j < c[t].rstart[rd_ + 1]; j++) k += c[t].log[j].ok;
      race_ok[t] += k;
      if (!res && k != xr) RFAIL("[claim race.cas-successes] round %d: thread %d's compare-exchanges succeeded %d times, not %d", rd_, t, k, xr);
    }
  if (!res && r->op == EXCHANGE && !strcmp(selftest, "reorder")) {
    /* The control: round 0 replaced by one whole chain from 0 through every exchange, thread 0's
       second exchange first, then its first, then every other in program order. */
    uint64_t prev = 0;
    for (int k = 0; k < 4 * xr; k++) {
      const int t = k / xr, i = k < 2 ? 1 - k : k % xr;
      c[t].log[i].old = prev;
      prev = c[t].log[i].a;
    }
    fins[0] = prev;
  }
  /* Each round's calls must form one history from its initial value to its final one: an order
     of them all, each thread's in its program order, each call returning the object as the calls
     before it left it and applying its own update (a failed compare-exchange none). */
  /* The `stale` control: round 0 of a compare-exchange race replaced by thread 0's success from
     the initial value v to v + 1, completed, and only then thread 1's attempt expecting v + 1
     failing with v observed (stale), and its success from v + 1 to v + 3: without the real-time
     rule, the stale failure could go first. */
  const struct rcall stale[2][2] = {{{inits[0] + 1, inits[0], inits[0], 1, 2, 1}},
                                    {{inits[0] + 3, inits[0] + 1, inits[0], 3, 4, 0}, {inits[0] + 3, inits[0] + 1, inits[0] + 1, 5, 6, 1}}};
  for (int rd_ = 0; rd_ < xrounds && !res; rd_++) {
    struct hist h;
    memset(&h, 0, sizeof h);
    h.r = r;
    h.bestd = -1;
    for (int t = 0; t < 4; t++) { h.q[t] = c[t].log + c[t].rstart[rd_]; h.len[t] = c[t].rstart[rd_ + 1] - c[t].rstart[rd_]; }
    if (rd_ == 0 && r->op == CAS && !strcmp(selftest, "stale")) {
      for (int t = 0; t < 4; t++) { h.q[t] = t < 2 ? stale[t] : NULL; h.len[t] = t == 0 ? 1 : t == 1 ? 2 : 0; }
      fins[0] = (inits[0] + 3) & m;
    }
    const int ok = history(&h, inits[rd_], fins[rd_]), total = h.len[0] + h.len[1] + h.len[2] + h.len[3];
    if (ok < 0)
      RFAIL("[claim race.history] round %d: no history found from %#llx to %#llx within %ld states", rd_,
            (unsigned long long)inits[rd_], (unsigned long long)fins[rd_], HIST_NODES);
    else if (!ok) {
      char nx[4][24];
      for (int t = 0; t < 4; t++)
        if (h.best.p[t] < h.len[t]) snprintf(nx[t], sizeof nx[t], "%#llx", (unsigned long long)h.q[t][h.best.p[t]].old);
        else snprintf(nx[t], sizeof nx[t], "-");
      RFAIL("[claim race.history] round %d: no history from %#llx to %#llx: at best %d of %d calls (%d,%d,%d,%d) leave %#llx, and the threads' next returned %s, %s, %s, %s",
            rd_, (unsigned long long)inits[rd_], (unsigned long long)fins[rd_], h.bestd, total, h.best.p[0], h.best.p[1],
            h.best.p[2], h.best.p[3], (unsigned long long)h.best.x, nx[0], nx[1], nx[2], nx[3]);
    }
    free(h.seen); free(h.used);
  }
  free(fins); free(inits);
  for (int t = 0; t < 4; t++) { free(opv[t]); free(c[t].log); free(c[t].rstart); }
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
  return res;
}

/* The least M: every lane race (fetch_or, fetch_and, fetch_xor, fetch_nand) completes a round at every width (8 bytes,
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
    else if (r->op == CAS)
      printf("RUN race %s %s done calls=%ld,%ld,%ld,%ld ok=%ld,%ld,%ld,%ld\n", r->id, cpu, race_calls[0], race_calls[1],
             race_calls[2], race_calls[3], race_ok[0], race_ok[1], race_ok[2], race_ok[3]);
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
