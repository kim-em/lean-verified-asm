/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The hardening harness's stack-smashing driver (tests/aarch64/hardening/run.sh, claim 5): runs
 * sp_copy_s, sp_copy_f and sp_copy_d (prot-{cm}.s, tests/A64HardeningGen.lean; no frame pointer,
 * a frame pointer, and a dynamic frame with a live 200-byte block), which copy len bytes into a
 * 32-byte buffer slot below their canary.
 *  - sp_observe sees the canary slot holding exactly glibc's __stack_chk_guard, above the buffer
 *    and within the 16 bytes past its end (the slot's alignment padding), at gap = canary - buf
 *    (the address checked, and 8-aligned, before it is read); and x29 at the call shows the
 *    layout: the driver's for sp_copy_s, the function's own frame record, linked to the
 *    driver's, for sp_copy_f and sp_copy_d (the driver is built with frame pointers). For
 *    sp_copy_d the canary is at exactly x29 - 8, and the block lies below the buffer, with
 *    sp_observe's own frame below the block (the call is made with sp lowered past it). Before
 *    each observation the stack below the driver's sp is cleared, so a canary left there by an
 *    earlier call cannot pass for this one's;
 *  - every copy of len 0..gap (the canary untouched) returns the buffer's first bytes;
 *  - overflowing, in a forked child (len gap + 1, the canary's first byte, and 64): with glibc's
 *    __stack_chk_fail the child must die by SIGABRT with "*** stack smashing detected ***" on
 *    stderr; built with -DOWN_CHK_FAIL the driver defines __stack_chk_fail itself (it reports on
 *    stderr and _exit(42)s), and the child must exit with status 42 after reporting.
 * After a valid observation it prints "sp: FN gap G"; after an invalid one it skips that
 * function's copies. Prints "sp: N checks, M failures"; run.sh requires N = sum of (2 G + 5).
 */
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

extern uint64_t sp_copy_s(const unsigned char *src, long len);
extern uint64_t sp_copy_f(const unsigned char *src, long len);
extern uint64_t sp_copy_d(const unsigned char *src, long len);
extern uintptr_t __stack_chk_guard;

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

static int observed, observe_bad;
static long gap;
static uintptr_t observed_fp; /* the caller's x29 at the call of sp_observe */
static uintptr_t observed_buf, observed_block, observed_canary, observed_frame;
void sp_observe(unsigned char *buf, uint64_t canary, uint64_t *canary_addr, unsigned char *block) {
  observed++;
  observed_buf = (uintptr_t)buf;
  observed_block = (uintptr_t)block;
  observed_canary = (uintptr_t)canary_addr;
  observed_frame = (uintptr_t)__builtin_frame_address(0);
  uintptr_t b = (uintptr_t)buf, a = (uintptr_t)canary_addr;
  gap = a >= b && a - b < 4096 ? (long)(a - b) : -1;
  /* The address is checked before it is read: above the buffer, within the slot's padding,
     8-aligned. */
  if (gap < 32 || gap >= 48 || (a & 7) != 0) {
    observe_bad = 1;
    return;
  }
  if (canary != __stack_chk_guard || *canary_addr != __stack_chk_guard) observe_bad = 1;
  /* Built with frame pointers (run.sh), so this function's frame record holds its caller's x29:
     the generated function's own frame record under a frame pointer, else the driver's. */
  observed_fp = *(uintptr_t *)__builtin_frame_address(0);
}

/* The x29 the generated function was called with (main's frame). */
static uintptr_t driver_fp;

/* The frame-pointer layout k shows at the probe: sp_copy_s (k = 0) leaves x29 alone, so
   sp_observe sees the driver's; sp_copy_f (k = 1) and sp_copy_d (k = 2) set x29 to their own
   frame record, above the buffer in their frame, linked to the driver's. sp_copy_d's canary is
   at x29 - 8, and its block (passed as the fourth argument; null from the others) is below the
   buffer, and sp_observe's frame below the block. */
static int fp_layout_ok(int k, uintptr_t buf_fp) {
  if (k == 0) return observed_fp == driver_fp && observed_block == 0;
  int own = observed_fp != driver_fp && observed_fp > buf_fp && observed_fp - buf_fp < 512 &&
            *(uintptr_t *)observed_fp == driver_fp;
  if (k == 1) return own && observed_block == 0;
  return own && observed_canary == observed_fp - 8 && observed_block != 0 &&
         observed_block + 200 <= buf_fp && observed_frame < observed_block;
}

/* Zero the stack below the caller's sp, where the generated function's frame will be. */
static __attribute__((noinline)) void clear_stack(void) {
  volatile unsigned char pad[8192];
  for (size_t i = 0; i < sizeof pad; i++) pad[i] = 0;
}

#ifdef OWN_CHK_FAIL
void __stack_chk_fail(void) {
  static const char msg[] = "own __stack_chk_fail called\n";
  if (write(2, msg, sizeof msg - 1) < 0) _exit(43);
  _exit(42);
}
#endif

static const struct {
  const char *name;
  uint64_t (*fn)(const unsigned char *, long);
} fns[] = {{"sp_copy_s", sp_copy_s}, {"sp_copy_f", sp_copy_f}, {"sp_copy_d", sp_copy_d}};
#define NFNS 3
static const char *const layouts[NFNS] = {"no-frame-pointer", "frame-pointer", "dynamic"};

static void overflow(int k, long len) {
  int fd[2];
  if (pipe(fd) != 0) { perror("pipe"); exit(2); }
  fflush(stdout);
  pid_t pid = fork();
  if (pid < 0) {
    perror("fork");
    close(fd[0]);
    close(fd[1]);
    CHECK(0, "%s(len=%ld): fork failed", fns[k].name, len);
    return;
  }
  if (pid == 0) {
    close(fd[0]);
    dup2(fd[1], 2);
    setenv("LIBC_FATAL_STDERR_", "1", 1);
    unsigned char src[128];
    memset(src, 0x41, sizeof src);
    fns[k].fn(src, len);
    _exit(0); /* not reached if the canary check works */
  }
  close(fd[1]);
  char err[4096];
  size_t n = 0;
  ssize_t r;
  while (n < sizeof err - 1 && (r = read(fd[0], err + n, sizeof err - 1 - n)) > 0) n += r;
  err[n] = 0;
  close(fd[0]);
  int st;
  if (waitpid(pid, &st, 0) != pid) {
    perror("waitpid");
    CHECK(0, "%s(len=%ld): waitpid failed", fns[k].name, len);
    return;
  }
#ifdef OWN_CHK_FAIL
  CHECK(WIFEXITED(st) && WEXITSTATUS(st) == 42 && strstr(err, "own __stack_chk_fail called"),
        "%s(len=%ld): child did not reach our __stack_chk_fail (status %#x, stderr '%s')",
        fns[k].name, len, st, err);
#else
  CHECK(WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT && strstr(err, "*** stack smashing detected ***"),
        "%s(len=%ld): child not killed by glibc's stack-smashing abort (status %#x, stderr '%s')",
        fns[k].name, len, st, err);
#endif
}

int main(void) {
  driver_fp = (uintptr_t)__builtin_frame_address(0);
  unsigned char src[64];
  for (int i = 0; i < 64; i++) src[i] = (unsigned char)(0x80 + 3 * i);
  for (int k = 0; k < NFNS; k++) {
    observed = observe_bad = 0;
    observed_fp = 0;
    clear_stack();
    fns[k].fn(src, 0);
    int fp_ok = observed == 1 && !observe_bad && fp_layout_ok(k, observed_buf);
    CHECK(observed == 1 && !observe_bad && fp_ok,
          "%s: the canary slot does not hold __stack_chk_guard within 16 bytes above the buffer "
          "(gap %ld), or x29 at the probe (%#lx; the driver's %#lx; canary %#lx, block %#lx) "
          "is not the %s layout's", fns[k].name, gap, (unsigned long)observed_fp,
          (unsigned long)driver_fp, (unsigned long)observed_canary,
          (unsigned long)observed_block, layouts[k]);
    /* An invalid observation gives no copy limit: report it and go on to the next function. */
    if (!fp_ok) continue;
    long g = gap;
    printf("sp: %s gap %ld\n", fns[k].name, g);
    for (long len = 0; len <= g; len++) {
      observed = observe_bad = 0;
      uint64_t want = 0, got = fns[k].fn(src, len);
      memcpy(&want, src, len < 8 ? len : 8);
      uint64_t mask = len >= 8 ? ~0ull : (1ull << (8 * len)) - 1;
      CHECK((got & mask) == want, "%s(len=%ld) returned %#lx", fns[k].name, len, (unsigned long)got);
      CHECK(observed == 1 && !observe_bad && gap == g, "%s(len=%ld): the canary slot moved or "
            "does not hold __stack_chk_guard", fns[k].name, len);
    }
    overflow(k, g + 1);
    overflow(k, 64);
  }
  printf("sp: %ld checks, %ld failures\n", checks, failures);
  return failures != 0;
}
