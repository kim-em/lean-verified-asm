/*
 * Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
 * Released under the MIT licence, see the LICENSE file.
 *
 * Hardening harness, stack smashing: runs sp_copy_s/f/d (prot-{cm}.s, tests/HardeningGen.lean),
 * which copy len bytes into a 32-byte buffer slot just below their canary.
 *  - within the buffer (len 0..32): the call returns the buffer's first bytes, and sp_observe
 *    sees the canary slot holding exactly the guard %fs:0x28, right above the buffer;
 *  - overflowing (len 40, 64), in a forked child: with glibc's __stack_chk_fail the child must
 *    die by SIGABRT with "*** stack smashing detected ***" on stderr; built with -DOWN_CHK_FAIL
 *    the driver defines __stack_chk_fail itself (it reports on stderr and _exit(42)s), and the
 *    child must exit with status 42 after reporting: the failed check calls __stack_chk_fail.
 * Prints "sp: N checks, M failures".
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

static long checks, failures;
#define CHECK(cond, ...)                                    \
  do {                                                      \
    checks++;                                               \
    if (!(cond)) {                                          \
      failures++;                                           \
      printf("FAIL: " __VA_ARGS__);                         \
      printf("\n");                                         \
    }                                                       \
  } while (0)

static uint64_t guard(void) {
  uint64_t g;
  __asm__ volatile("movq %%fs:0x28, %0" : "=r"(g));
  return g;
}

static int observed, observe_bad;
void sp_observe(unsigned char *buf, uint64_t canary, uint64_t *canary_addr) {
  observed++;
  if (canary != guard() || *canary_addr != guard() || (unsigned char *)canary_addr != buf + 32)
    observe_bad = 1;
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

static void overflow(int k, long len) {
  int fd[2];
  if (pipe(fd) != 0) { perror("pipe"); exit(2); }
  fflush(stdout);
  pid_t pid = fork();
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
  waitpid(pid, &st, 0);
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
  unsigned char src[64];
  for (int i = 0; i < 64; i++) src[i] = (unsigned char)(0x80 + 3 * i);
  for (int k = 0; k < 3; k++) {
    for (long len = 0; len <= 32; len++) {
      observed = observe_bad = 0;
      uint64_t want = 0, got = fns[k].fn(src, len);
      memcpy(&want, src, len < 8 ? len : 8);
      uint64_t mask = len >= 8 ? ~0ull : (1ull << (8 * len)) - 1;
      CHECK((got & mask) == want, "%s(len=%ld) returned %#lx", fns[k].name, len,
            (unsigned long)got);
      CHECK(observed == 1 && !observe_bad,
            "%s(len=%ld): the canary slot does not hold %%fs:0x28 right above the buffer",
            fns[k].name, len);
    }
    overflow(k, 40);
    overflow(k, 64);
  }
  printf("sp: %ld checks, %ld failures\n", checks, failures);
  return failures != 0;
}
