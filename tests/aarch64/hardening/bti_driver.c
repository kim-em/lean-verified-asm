/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The hardening harness's BTI driver (tests/aarch64/hardening/run.sh, claim 3), freestanding: it
 * is linked -nostdlib -static with bti_start.S and the generated bti-{cm}.o and bp-{cm}.o
 * (tests/A64HardeningGen.lean), so every input declares BTI and the image's pages are guarded
 * where the CPU has BTI (HWCAP2_BTI). Built with -mbranch-protection=standard.
 *
 *   bti_test run
 *       Prints "hwcap: PACA=p BTI=b", then calls, for each set s in hb (--bti: bti c entries)
 *       and hp (--bti --pac-ret: paciasp entries): s_leaf through a pointer (blr, BTYPE 10);
 *       s_frame(t_leaf, x), whose blr x9 reaches the given leaf, its own set's and the other
 *       set's (the leaves differ: hb_leaf(x) = 3x + 1, hp_leaf(x) = 3x + 3, so each result
 *       shows which leaf was reached); s_switch(i) for i = 0..8, whose dispatch br x2 (BTYPE
 *       11) lands on the bti j cases (i < 6; i >= 6 reaches the default by the bounds check's
 *       b.hs, a direct branch, so those calls check the bounds check, not a landing); and
 *       s_tail(x), whose br x16 (BTYPE 01) reaches s_leaf. Prints "bti: N checks, M failures".
 *   bti_test fault FN ARG
 *       FN one of leaf, tail, switch (of the hb set), hpleaf, hptail (of the hp set), called
 *       with ARG through a pointer, with a
 *       SIGILL and SIGSEGV handler that prints "fault: signal S pc 0xPC" and exits 3; if the call
 *       returns, prints "fault: none (returned R)" and exits 0. run.sh runs it on the negative
 *       controls, copies of bti-{cm}.s with one landing pad taken out.
 */
typedef unsigned long u64;

extern long hb_leaf(long), hb_frame(long (*)(long), long), hb_switch(long), hb_tail(long);
extern long hp_leaf(long), hp_frame(long (*)(long), long), hp_switch(long), hp_tail(long);

static long sys(long n, long a, long b, long c, long d) {
  register long x8 __asm__("x8") = n;
  register long x0 __asm__("x0") = a;
  register long x1 __asm__("x1") = b;
  register long x2 __asm__("x2") = c;
  register long x3 __asm__("x3") = d;
  __asm__ volatile("svc #0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2), "r"(x3) : "memory");
  return x0;
}
static void sys_exit(long st) {
  for (;;) sys(93, st, 0, 0, 0);
}
static void puts_(const char *s) {
  long n = 0;
  while (s[n]) n++;
  sys(64, 1, (long)s, n, 0);
}
static void putnum(u64 v, int hex) {
  char b[24];
  int i = 23;
  b[i] = 0;
  do {
    b[--i] = "0123456789abcdef"[v % (hex ? 16 : 10)];
    v /= hex ? 16 : 10;
  } while (v);
  if (hex) puts_("0x");
  puts_(b + i);
}
static int streq(const char *a, const char *b) {
  while (*a && *a == *b) a++, b++;
  return *a == *b;
}
static long atol_(const char *s) {
  long v = 0;
  while (*s >= '0' && *s <= '9') v = 10 * v + (*s++ - '0');
  return v;
}

static long checks, failures;
static void check(int ok, const char *what, long arg, long got) {
  checks++;
  if (ok) return;
  failures++;
  puts_("FAIL: ");
  puts_(what);
  puts_("(");
  putnum(arg, 0);
  puts_(") returned ");
  putnum(got, 0);
  puts_("\n");
}

/* The kernel's struct sigaction and the pc in its ucontext (arch/arm64 uapi: uc_flags, uc_link,
   uc_stack (24 bytes), uc_sigmask (8) and 120 bytes of padding, then the sigcontext, 16-aligned:
   fault_address, regs[31], sp, pc). */
struct ksigaction {
  void (*handler)(int, void *, void *);
  unsigned long flags;
  void (*restorer)(void);
  unsigned long mask;
};
#define SA_SIGINFO_ 4
static void on_fault(int sig, void *si, void *uc) {
  (void)si;
  u64 pc = *(u64 *)((char *)uc + 440);
  puts_("fault: signal ");
  putnum(sig, 0);
  puts_(" pc ");
  putnum(pc, 1);
  puts_("\n");
  sys_exit(3);
}

/* hp_flip's callback (bp-{cm}.o), not called here. */
void pac_flip_cb(u64 *rec, long flip) {
  (void)rec;
  (void)flip;
}

/* The generated leaves: p_leaf(x) = 3x + k, k = 1 for hb and 3 for hp (A64HardeningGen.leafK). */
static long leafv(long k, long x) { return 3 * x + k; }

static void run_set(const char *name, long k, long (*leaf)(long),
                    long (*frame)(long (*)(long), long), long (*sw)(long), long (*tail)(long),
                    long other_k, long (*other_leaf)(long)) {
  long (*volatile f)(long) = leaf;
  long (*volatile fr)(long (*)(long), long) = frame;
  long (*volatile s)(long) = sw;
  long (*volatile t)(long) = tail;
  for (long x = 0; x < 4; x++) {
    long r = f(x);
    check(r == leafv(k, x), name, x, r);
    r = fr(leaf, x);
    check(r == leafv(k, x) + 1, name, x, r);
    r = fr(other_leaf, x);
    check(r == leafv(other_k, x) + 1, name, x, r);
    r = t(x);
    check(r == leafv(k, x), name, x, r);
  }
  for (long i = 0; i <= 8; i++) {
    long r = s(i);
    check(r == (i < 6 ? 100 + 7 * i : 7), name, i, r);
  }
}

long bti_main(long *sp) {
  long argc = sp[0];
  char **argv = (char **)(sp + 1);
  long *p = sp + 1 + argc + 1;
  while (*p) p++;
  u64 hw = 0, hw2 = 0;
  for (u64 *a = (u64 *)(p + 1); a[0]; a += 2) {
    if (a[0] == 16) hw = a[1];
    if (a[0] == 26) hw2 = a[1];
  }
  if (argc >= 2 && streq(argv[1], "run")) {
    puts_("hwcap: PACA=");
    putnum((hw >> 30) & 1, 0);
    puts_(" BTI=");
    putnum((hw2 >> 17) & 1, 0);
    puts_("\n");
    run_set("hb", 1, hb_leaf, hb_frame, hb_switch, hb_tail, 3, hp_leaf);
    run_set("hp", 3, hp_leaf, hp_frame, hp_switch, hp_tail, 1, hb_leaf);
    puts_("bti: ");
    putnum(checks, 0);
    puts_(" checks, ");
    putnum(failures, 0);
    puts_(" failures\n");
    return failures != 0;
  }
  if (argc == 4 && streq(argv[1], "fault")) {
    struct ksigaction sa = {on_fault, SA_SIGINFO_, 0, 0};
    sys(134, 4, (long)&sa, 0, 8);  /* rt_sigaction(SIGILL) */
    sys(134, 11, (long)&sa, 0, 8); /* rt_sigaction(SIGSEGV) */
    long (*volatile f)(long) = streq(argv[2], "leaf")     ? hb_leaf
                               : streq(argv[2], "tail")   ? hb_tail
                               : streq(argv[2], "switch") ? hb_switch
                               : streq(argv[2], "hpleaf") ? hp_leaf
                               : streq(argv[2], "hptail") ? hp_tail
                                                          : 0;
    if (!f) return 2;
    long r = f(atol_(argv[3]));
    puts_("fault: none (returned ");
    putnum(r, 0);
    puts_(")\n");
    return 0;
  }
  puts_("usage: bti_test run | fault leaf|tail|switch|hpleaf|hptail ARG\n");
  return 2;
}
