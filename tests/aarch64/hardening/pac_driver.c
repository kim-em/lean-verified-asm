/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The hardening harness's PAC driver (tests/aarch64/hardening/run.sh, claim 4), linked with the
 * generated bp-{cm}.o (--bti --pac-ret: autiasp; ret) and bpc-{cm}.o (retaa), for each code
 * model.
 *
 *   pac_test native|emulated OFF_AUT OFF_RETAA
 *
 * OFF_AUT and OFF_RETAA are the byte offsets of the autiasp in hp_flip and of the retaa in
 * hc_flip, from run.sh's disassembly of the objects. First line: "hwcap: PACA=p BTI=b CPUID=c
 * APA=a API=i APA3=j". Then, as the CPU allows:
 *  - with HWCAP_PACA: the PAC field contains bit 54: natively NT_ARM_PAC_MASK's instruction mask
 *    (read from a traced child), under emulation the confirmed QEMU constant 0x007f000000000000
 *    (QEMU's user mode has no NT_ARM_PAC_MASK), which xpaci's strip must also give. hp_flip(0)
 *    and hc_flip(0) return 1234. hp_flip(1) and hc_flip(1), whose callback flips bit 54 of the
 *    saved signed x30 (the frame record at x29), each in a child process at 8 stack depths (so
 *    8 modifiers), must fault as the ID fields predict: under FPAC (APA, API or APA3 at least
 *    0b0100) SIGILL at the autiasp, else SIGSEGV; under FPACCOMBINE (0b0101) SIGILL at the
 *    retaa, else SIGSEGV. No check compares the signed x30 with the unsigned one (a PAC is 0
 *    about 1 time in 128).
 *  - without HWCAP_PACA (the hint-only path): hp_flip(0) returns 1234, the hints being nops;
 *    hc_flip(0), in a child, gets SIGILL at the retaa, UNDEFINED without FEAT_PAuth.
 *  - always: hp_leaf, hp_frame, hp_switch and hp_tail compute what they should.
 * Prints "pac: N checks, M failures".
 */
#define _GNU_SOURCE
#include <elf.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/ptrace.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <ucontext.h>
#include <unistd.h>
#ifndef NT_ARM_PAC_MASK
#define NT_ARM_PAC_MASK 0x406
#endif

extern long hp_flip(long), hp_leaf(long), hp_frame(long (*)(long), long), hp_switch(long),
    hp_tail(long);
extern long hc_flip(long);

static long checks, failures;
#define CHECK(cond, ...)            \
  do {                              \
    checks++;                       \
    if (!(cond)) {                  \
      failures++;                   \
      printf("FAIL: " __VA_ARGS__); \
      printf("\n");                 \
    }                               \
  } while (0)

#define FIELD_QEMU 0x007f000000000000ull
#define BIT54 (1ull << 54)

/* The callback of hp_flip and hc_flip: rec is their x29, the frame record {x29, x30}. */
void pac_flip_cb(uint64_t *rec, long flip) {
  if (flip) rec[1] ^= BIT54;
}

static int fault_fd = -1;
static void on_fault(int sig, siginfo_t *si, void *uc) {
  (void)si;
  uint64_t r[2] = {(uint64_t)sig, ((ucontext_t *)uc)->uc_mcontext.pc};
  if (write(fault_fd, r, sizeof r) != sizeof r) _exit(4);
  _exit(3);
}

/* Run f(arg) in a child at stack depth `depth`; the signal and pc of its fault, or 0 if it
   returned (with its result in *ret); -1, with *pc and *ret untouched, if there is no record
   (fork or waitpid failed, or the child died without writing one). */
static int faulting(long (*f)(long), long arg, int depth, uint64_t *pc, long *ret) {
  int fd[2];
  if (pipe(fd) != 0) { perror("pipe"); exit(2); }
  fflush(stdout);
  pid_t c = fork();
  if (c < 0) {
    perror("fork");
    close(fd[0]);
    close(fd[1]);
    return -1;
  }
  if (c == 0) {
    close(fd[0]);
    fault_fd = fd[1];
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = on_fault;
    sa.sa_flags = SA_SIGINFO;
    sigaction(SIGILL, &sa, 0);
    sigaction(SIGSEGV, &sa, 0);
    volatile char *pad = alloca(16 * depth + 16);
    pad[0] = 1;
    long (*volatile g)(long) = f;
    long r = g(arg);
    uint64_t z[2] = {0, (uint64_t)r};
    if (write(fd[1], z, sizeof z) != sizeof z) _exit(4);
    _exit(0);
  }
  close(fd[1]);
  uint64_t r[2] = {99, 0};
  ssize_t n = read(fd[0], r, sizeof r);
  close(fd[0]);
  int st;
  if (waitpid(c, &st, 0) != c) { perror("waitpid"); return -1; }
  if (n != sizeof r) return -1;
  *pc = r[1];
  *ret = (long)r[1];
  return (int)r[0];
}

static uint64_t xpaci(uint64_t p) {
  __asm__ volatile(".arch_extension pauth\n xpaci %0" : "+r"(p));
  return p;
}

/* NT_ARM_PAC_MASK's instruction mask, read from a traced child; 0 if any step fails. A failed
   fork returns before any kill, so kill only ever gets the child's own (positive) pid. */
static uint64_t pac_mask_native(void) {
  fflush(stdout);
  pid_t c = fork();
  if (c < 0) { perror("fork"); return 0; }
  if (c == 0) {
    if (ptrace(PTRACE_TRACEME, 0, 0, 0) != 0) _exit(2);
    raise(SIGSTOP);
    _exit(0);
  }
  int st;
  if (waitpid(c, &st, WUNTRACED) != c) {
    perror("waitpid");
    if (c > 0) kill(c, SIGKILL);
    waitpid(c, &st, 0);
    return 0;
  }
  struct { uint64_t data, insn; } m = {0, 0};
  struct iovec iov = {&m, sizeof m};
  long r = WIFSTOPPED(st) ? ptrace(PTRACE_GETREGSET, c, (void *)NT_ARM_PAC_MASK, &iov) : -1;
  if (c > 0 && !WIFEXITED(st) && !WIFSIGNALED(st)) {
    kill(c, SIGKILL);
    waitpid(c, &st, 0);
  }
  return r == 0 ? m.insn : 0;
}

static long leaf3(long x) { return 3 * x + 1; }

int main(int argc, char **argv) {
  if (argc != 4) { fprintf(stderr, "usage: pac_test native|emulated OFF_AUT OFF_RETAA\n"); return 2; }
  int emulated = strcmp(argv[1], "emulated") == 0;
  uint64_t off_aut = strtoull(argv[2], 0, 0), off_retaa = strtoull(argv[3], 0, 0);
  unsigned long hw = getauxval(AT_HWCAP), hw2 = getauxval(AT_HWCAP2);
  int paca = (hw >> 30) & 1, bti = (hw2 >> 17) & 1, cpuid = (hw >> 11) & 1;
  unsigned apa = 0, api = 0, apa3 = 0;
  if (cpuid) {
    uint64_t i1, i2;
    __asm__ volatile("mrs %0, ID_AA64ISAR1_EL1" : "=r"(i1));
    __asm__ volatile("mrs %0, S3_0_C0_C6_2" : "=r"(i2)); /* ID_AA64ISAR2_EL1 */
    apa = (i1 >> 4) & 15, api = (i1 >> 8) & 15, apa3 = (i2 >> 12) & 15;
  }
  printf("hwcap: PACA=%d BTI=%d CPUID=%d APA=%u API=%u APA3=%u\n", paca, bti, cpuid, apa, api, apa3);
  unsigned alg = apa > api ? apa : api;
  alg = alg > apa3 ? alg : apa3;

  /* The same program, signed or not, computes what it should. */
  for (long x = 0; x < 4; x++) {
    CHECK(hp_leaf(x) == leaf3(x), "hp_leaf(%ld)", x);
    CHECK(hp_frame(hp_leaf, x) == leaf3(x) + 1, "hp_frame(hp_leaf, %ld)", x);
    CHECK(hp_tail(x) == leaf3(x), "hp_tail(%ld)", x);
  }
  for (long i = 0; i <= 8; i++) CHECK(hp_switch(i) == (i < 6 ? 100 + 7 * i : 7), "hp_switch(%ld)", i);
  CHECK(hp_flip(0) == 1234, "hp_flip(0), intact");

  uint64_t pc = 0;
  long ret = 0;
  if (paca) {
    CHECK(cpuid && alg != 0, "HWCAP_PACA without readable ID fields (CPUID %d, APA/API/APA3 %u/%u/%u)",
          cpuid, apa, api, apa3);
    uint64_t field = emulated ? FIELD_QEMU : pac_mask_native();
    printf("pac: field 0x%016llx (%s)\n", (unsigned long long)field,
           emulated ? "QEMU's confirmed constant" : "NT_ARM_PAC_MASK");
    CHECK(field & BIT54, "the PAC field 0x%016llx does not contain bit 54", (unsigned long long)field);
    if (emulated) {
      uint64_t v = ~(1ull << 55), strip = v ^ xpaci(v);
      CHECK(strip == FIELD_QEMU, "xpaci strips 0x%016llx, not QEMU's constant", (unsigned long long)strip);
    }
    int fpac = alg >= 4, comb = alg >= 5;
    CHECK(hc_flip(0) == 1234, "hc_flip(0), intact");
    for (int d = 0; d < 8; d++) {
      int s = faulting(hp_flip, 1, d, &pc, &ret);
      uint64_t at = s < 0 ? 0 : pc - (uint64_t)(uintptr_t)hp_flip;
      if (s < 0)
        CHECK(0, "hp_flip(1) depth %d: no fault record", d);
      else if (fpac)
        CHECK(s == SIGILL && at == off_aut, "hp_flip(1) depth %d: signal %d at hp_flip+0x%llx, "
              "expected SIGILL at the autiasp, +0x%llx (FPAC)", d, s, (unsigned long long)at,
              (unsigned long long)off_aut);
      else
        CHECK(s == SIGSEGV, "hp_flip(1) depth %d: signal %d, expected SIGSEGV (no FPAC)", d, s);
      s = faulting(hc_flip, 1, d, &pc, &ret);
      at = s < 0 ? 0 : pc - (uint64_t)(uintptr_t)hc_flip;
      if (s < 0)
        CHECK(0, "hc_flip(1) depth %d: no fault record", d);
      else if (comb)
        CHECK(s == SIGILL && at == off_retaa, "hc_flip(1) depth %d: signal %d at hc_flip+0x%llx, "
              "expected SIGILL at the retaa, +0x%llx (FPACCOMBINE)", d, s, (unsigned long long)at,
              (unsigned long long)off_retaa);
      else
        CHECK(s == SIGSEGV, "hc_flip(1) depth %d: signal %d, expected SIGSEGV (no FPACCOMBINE)", d, s);
    }
    printf("pac: flips run (%s, %s)\n", fpac ? "FPAC" : "no FPAC", comb ? "FPACCOMBINE" : "no FPACCOMBINE");
  } else {
    printf("pac: flips not run (no HWCAP_PACA): the hint-only path\n");
    int s = faulting(hc_flip, 0, 0, &pc, &ret);
    uint64_t at = s < 0 ? 0 : pc - (uint64_t)(uintptr_t)hc_flip;
    if (s < 0)
      CHECK(0, "hc_flip(0) without PAuth: no fault record");
    else
      CHECK(s == SIGILL && at == off_retaa, "hc_flip(0) without PAuth: signal %d at hc_flip+0x%llx, "
          "expected SIGILL at the retaa, +0x%llx (UNDEFINED)", s, (unsigned long long)at,
          (unsigned long long)off_retaa);
  }
  printf("pac: %ld checks, %ld failures\n", checks, failures);
  return failures != 0;
}
