/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 */
/* Milestone 20, step 20.0: the alignment-order matrix (Q2).

   For every case of cases.h, every offset and both base kinds (a general register,
   and sp), a forked child fills an arena with a byte pattern, calls the case
   function on arena+offset, and reports one TSV row: what happened (returned, or
   the signal with its si_code, faulting address, pc offset and, when the signal
   frame carries one, the ESR with its exception class and fault status), the
   returned value checked against the pattern, and which bytes changed.

   The ESR tells an SP alignment fault (EC 0x26) from a data alignment fault
   (EC 0x24, DFSC 0x21), which SIGBUS/BUS_ADRALN alone does not. */
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <ucontext.h>
#include <unistd.h>

#include "cases.h"
#include "hwcap.h"

#define ARENA_OFF 256 /* the target block starts 256 bytes into a fresh page */
#define SPAN 64       /* bytes checked around the target */

static unsigned char *page;
static unsigned char *target;
static case_fn current_fn;
static int current_size;

static unsigned char pattern(size_t i) { return (unsigned char)(i * 7 + 3); }

static void fill(void) {
  for (size_t i = 0; i < 4096; i++) page[i] = pattern(i);
}

static uint64_t expected_at(size_t off, int n) {
  uint64_t v = 0;
  for (int i = n - 1; i >= 0; i--) v = (v << 8) | pattern(off + i);
  return v;
}

static uint64_t ror64(uint64_t x, int r) { return (x >> r) | (x << (64 - r)); }

/* The value a case returns when it reads memory as it was. */
static uint64_t expected_value(const struct probe_case *c, size_t off) {
  if (!strcmp(c->kind, "load") || !strcmp(c->kind, "rmw") || !strcmp(c->kind, "cas") ||
      !strcmp(c->kind, "casfail")) {
    if (strstr(c->name, "xp_") || strstr(c->name, "casp")) {
      int h = c->size / 2;
      return expected_at(off, h) ^ ror64(expected_at(off + h, h), 32);
    }
    return expected_at(off, c->size);
  }
  return 0;
}

static void changed(char *buf, size_t n, size_t off, int size) {
  int inside = 0, outside = 0;
  for (size_t i = 0; i < 4096; i++)
    if (page[i] != pattern(i)) {
      if (i >= off && i < off + (size_t)size) inside++;
      else outside++;
    }
  if (!inside && !outside) snprintf(buf, n, "unchanged");
  else snprintf(buf, n, "changed:%d/%d%s%d", inside, size, outside ? ":OUTSIDE=" : ":outside=", outside);
}

static uint64_t find_esr(ucontext_t *uc, int *found) {
  unsigned char *p = (unsigned char *)uc->uc_mcontext.__reserved;
  unsigned char *end = p + sizeof uc->uc_mcontext.__reserved;
  *found = 0;
  while (p + 8 <= end) {
    uint32_t magic, size;
    memcpy(&magic, p, 4);
    memcpy(&size, p + 4, 4);
    if (magic == 0 || size < 8) break;
    if (magic == 0x45535201) { /* ESR_MAGIC */
      uint64_t esr;
      memcpy(&esr, p + 8, 8);
      *found = 1;
      return esr;
    }
    p += size;
  }
  return 0;
}

static const char *signame(int s) {
  switch (s) {
  case SIGBUS: return "SIGBUS";
  case SIGSEGV: return "SIGSEGV";
  case SIGILL: return "SIGILL";
  case SIGALRM: return "TIMEOUT";
  case SIGTRAP: return "SIGTRAP";
  default: return "SIGNAL";
  }
}

static char prefix[256];

static void handler(int sig, siginfo_t *si, void *ctx) {
  ucontext_t *uc = ctx;
  char out[512];
  int found;
  uint64_t esr = find_esr(uc, &found);
  long pcoff = (long)(uc->uc_mcontext.pc - (uint64_t)(uintptr_t)current_fn);
  long aoff = (long)((uintptr_t)si->si_addr - (uintptr_t)target);
  char esrs[96];
  const char *cls = "-";
  if (found) {
    unsigned ec = (unsigned)(esr >> 26) & 0x3f, dfsc = (unsigned)esr & 0x3f;
    if (ec == 0x26) cls = "SP-alignment";
    else if ((ec == 0x24 || ec == 0x25) && dfsc == 0x21) cls = "data-alignment";
    else if (ec == 0x24 || ec == 0x25) cls = "data-abort";
    else if (ec == 0x00) cls = "unknown-ec0";
    snprintf(esrs, sizeof esrs, "esr=%#lx:ec=%#x:dfsc=%#x", (unsigned long)esr, ec, dfsc);
  } else {
    snprintf(esrs, sizeof esrs, "esr=absent");
    if (sig == SIGBUS && si->si_code == BUS_ADRALN) cls = "alignment(no-esr)";
  }
  char mem[64];
  changed(mem, sizeof mem, (size_t)(target - page), current_size);
  int n = snprintf(out, sizeof out, "%s\t%s\t%s\tcode=%d:addr%+ld:pc%+ld:%s\t-\t%s\n", prefix,
                   signame(sig), cls, si->si_code, aoff, pcoff, esrs, mem);
  if (write(1, out, (size_t)n) < 0) _exit(3);
  _exit(0);
}

static const char *offclass(size_t off, int size) {
  if (off % (size_t)size == 0) return off % 16 == 0 ? "aligned" : "sp-only";
  if (off / 16 == (off + size - 1) / 16) return "within16";
  return "cross16";
}

static void run_one(const struct probe_case *c, int sp, size_t off, unsigned long *aux) {
  fflush(stdout);
  pid_t pid = fork();
  if (pid < 0) { perror("fork"); exit(2); }
  if (pid == 0) {
    stack_t ss;
    ss.ss_sp = malloc(1 << 16);
    ss.ss_size = 1 << 16;
    ss.ss_flags = 0;
    sigaltstack(&ss, 0);
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = handler;
    sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigaction(SIGBUS, &sa, 0);
    sigaction(SIGSEGV, &sa, 0);
    sigaction(SIGILL, &sa, 0);
    sigaction(SIGALRM, &sa, 0);
    sigaction(SIGTRAP, &sa, 0);
    fill();
    target = page + ARENA_OFF + off;
    current_fn = sp ? c->sp : c->gp;
    current_size = c->size;
    snprintf(prefix, sizeof prefix, "%s\t%s\t%s\t%s\t%d\t%s\t%zu\t%s", c->name, c->family, c->feature,
             c->kind, c->size, sp ? "sp" : "gp", off, offclass(ARENA_OFF + off, c->size));
    /* compare values for CAS: the current value (match) or its complement (fail) */
    uint64_t lo = expected_at(ARENA_OFF + off, c->size > 8 ? 8 : c->size);
    uint64_t hi = c->size > 8 ? expected_at(ARENA_OFF + off + 8, 8) : 0;
    if (!strcmp(c->name, "casp_8")) { lo = expected_at(ARENA_OFF + off, 4); hi = expected_at(ARENA_OFF + off + 4, 4); }
    if (!strcmp(c->kind, "casfail")) { lo = ~lo; hi = ~hi; }
    aux[0] = lo;
    aux[1] = hi;
    alarm(10);
    unsigned long r = current_fn(target, aux);
    alarm(0);
    char mem[64];
    changed(mem, sizeof mem, ARENA_OFF + off, c->size);
    uint64_t mask = c->size >= 8 ? ~0UL : ((1UL << (8 * c->size)) - 1);
    char val[96];
    if (!strcmp(c->kind, "store")) snprintf(val, sizeof val, "-");
    else if (c->kind[0] == 's' && c->kind[1] == 't') snprintf(val, sizeof val, "status=%lu", r);
    else {
      uint64_t e = expected_value(c, ARENA_OFF + off);
      if (strstr(c->name, "casp") || strstr(c->name, "xp_")) mask = ~0UL;
      if (((r ^ e) & mask) == 0) snprintf(val, sizeof val, "value=ok");
      else snprintf(val, sizeof val, "value=%#lx(expected %#lx)", r & mask, (unsigned long)(e & mask));
    }
    printf("%s\tRETURNED\t-\t-\t%s\t%s\n", prefix, val, mem);
    fflush(stdout);
    _exit(0);
  }
  int st;
  if (waitpid(pid, &st, 0) < 0) { perror("waitpid"); exit(2); }
  if (!WIFEXITED(st) || WEXITSTATUS(st) != 0)
    printf("%s\t%s\t%s\t%s\t%d\t%s\t%zu\t%s\tCHILD-DIED\t-\tstatus=%#x\t-\t-\n", c->name, c->family,
           c->feature, c->kind, c->size, sp ? "sp" : "gp", off, offclass(ARENA_OFF + off, c->size), st);
}

int main(int argc, char **argv) {
  const char *only = argc > 1 ? argv[1] : 0;
  page = mmap(0, 8192, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  unsigned char *resv = mmap(0, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (page == MAP_FAILED || resv == MAP_FAILED) { perror("mmap"); return 2; }
  unsigned long *aux = (unsigned long *)resv;
  aux[2] = (unsigned long)(uintptr_t)(resv + 1024); /* an unrelated aligned reservation */
  m20_print_features(stdout);
  printf("case\tfamily\tfeature\tkind\tsize\tbase\toffset\toffclass\toutcome\tclass\tdetail\tvalue\tmemory\n");
  for (size_t i = 0; i < sizeof CASES / sizeof CASES[0]; i++) {
    const struct probe_case *c = &CASES[i];
    if (only && !strstr(c->name, only)) continue;
    size_t offs[8];
    int n = 0;
    offs[n++] = 0;
    if (c->size >= 2) offs[n++] = 1;
    if (c->size >= 4) offs[n++] = (size_t)c->size / 2;
    if (c->size >= 2 && c->size < 16) offs[n++] = 16 - (size_t)c->size / 2;
    if (c->size <= 8) offs[n++] = (size_t)c->size; /* aligned for the access, not for sp */
    if (c->size == 16) offs[n++] = 8 + 4;
    /* the narrow exploratory row: misaligned for 4 inside an aligned 8-byte reservation */
    if (!strcmp(c->kind, "stxnarrow")) { n = 0; offs[n++] = 2; offs[n++] = 4; offs[n++] = 0; }
    for (int k = 0; k < n; k++)
      for (int sp = 0; sp < 2; sp++) {
        if (!strcmp(c->kind, "stxnarrow")) {
          aux[2] = (unsigned long)(uintptr_t)(page + ARENA_OFF); /* the aligned-down address */
          run_one(c, sp, offs[k], aux);
          aux[2] = (unsigned long)(uintptr_t)(resv + 1024);
        } else {
          run_one(c, sp, offs[k], aux);
        }
      }
  }
  return 0;
}
