/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 */
/* Milestone 20, step 20.0: the guest's CPU features, as every probe records them.

   Under QEMU user mode /proc/cpuinfo describes the host, so the features come from
   the auxiliary vector (getauxval(AT_HWCAP), AT_HWCAP2), and, when HWCAP_CPUID says
   the kernel (or emulator) lets EL0 read the ID registers, from MIDR_EL1,
   ID_AA64ISAR0_EL1, ID_AA64ISAR1_EL1 and ID_AA64MMFR2_EL1. CTR_EL0 gives the
   Exclusives reservation granule. A read that traps is recorded as "unreadable". */
#ifndef M20_HWCAP_H
#define M20_HWCAP_H
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/auxv.h>

#define M20_HWCAP_ATOMICS (1UL << 8)
#define M20_HWCAP_CPUID (1UL << 11)
#define M20_HWCAP_LRCPC (1UL << 15)
#define M20_HWCAP_USCAT (1UL << 25)
#define M20_HWCAP_ILRCPC (1UL << 26)
#define M20_HWCAP2_LRCPC3 (1UL << 46)
#define M20_HWCAP2_LSE128 (1UL << 47)

static sigjmp_buf m20_sysreg_jmp;
static void m20_sysreg_trap(int sig) { (void)sig; siglongjmp(m20_sysreg_jmp, 1); }

#define M20_READ_SYSREG(name, out, ok)                                  \
  do {                                                                  \
    struct sigaction sa_, old_;                                         \
    memset(&sa_, 0, sizeof sa_);                                        \
    sa_.sa_handler = m20_sysreg_trap;                                   \
    sigaction(SIGILL, &sa_, &old_);                                     \
    if (sigsetjmp(m20_sysreg_jmp, 1) == 0) {                            \
      unsigned long v_;                                                 \
      __asm__ volatile("mrs %0, " name : "=r"(v_));                     \
      (out) = v_;                                                       \
      (ok) = 1;                                                         \
    } else {                                                            \
      (ok) = 0;                                                         \
    }                                                                   \
    sigaction(SIGILL, &old_, 0);                                        \
  } while (0)

struct m20_features {
  unsigned long hwcap, hwcap2;
  int lse, lrcpc, lse2;
};

static struct m20_features m20_features(void) {
  struct m20_features f;
  f.hwcap = getauxval(AT_HWCAP);
  f.hwcap2 = getauxval(AT_HWCAP2);
  f.lse = (f.hwcap & M20_HWCAP_ATOMICS) != 0;
  f.lrcpc = (f.hwcap & M20_HWCAP_LRCPC) != 0;
  f.lse2 = (f.hwcap & M20_HWCAP_USCAT) != 0;
  return f;
}

/* Prints "# feature" lines: comments in every TSV the probes write. */
static void m20_print_features(FILE *o) {
  struct m20_features f = m20_features();
  fprintf(o, "# hwcap\t%#lx\n# hwcap2\t%#lx\n", f.hwcap, f.hwcap2);
  fprintf(o, "# HWCAP_ATOMICS(LSE)\t%d\n# HWCAP_LRCPC\t%d\n# HWCAP_USCAT(LSE2)\t%d\n",
          f.lse, f.lrcpc, f.lse2);
  fprintf(o, "# HWCAP_ILRCPC\t%d\n# HWCAP_CPUID\t%d\n# HWCAP2_LRCPC3\t%d\n# HWCAP2_LSE128\t%d\n",
          (f.hwcap & M20_HWCAP_ILRCPC) != 0, (f.hwcap & M20_HWCAP_CPUID) != 0,
          (f.hwcap2 & M20_HWCAP2_LRCPC3) != 0, (f.hwcap2 & M20_HWCAP2_LSE128) != 0);
  unsigned long v = 0;
  int ok = 0;
  M20_READ_SYSREG("ctr_el0", v, ok);
  if (ok)
    fprintf(o, "# CTR_EL0\t%#lx\t(ERG %lu: reservation granule %lu bytes)\n", v,
            (v >> 20) & 0xf, ((v >> 20) & 0xf) ? (4UL << ((v >> 20) & 0xf)) : 0UL);
  else
    fprintf(o, "# CTR_EL0\tunreadable\n");
  if (f.hwcap & M20_HWCAP_CPUID) {
    M20_READ_SYSREG("midr_el1", v, ok);
    if (ok)
      fprintf(o, "# MIDR_EL1\t%#lx\t(implementer %#lx part %#lx variant %lu revision %lu)\n", v,
              (v >> 24) & 0xff, (v >> 4) & 0xfff, (v >> 20) & 0xf, v & 0xf);
    else
      fprintf(o, "# MIDR_EL1\tunreadable\n");
    M20_READ_SYSREG("id_aa64isar0_el1", v, ok);
    if (ok)
      fprintf(o, "# ID_AA64ISAR0_EL1\t%#lx\t(Atomic %lu)\n", v, (v >> 20) & 0xf);
    else
      fprintf(o, "# ID_AA64ISAR0_EL1\tunreadable\n");
    M20_READ_SYSREG("id_aa64isar1_el1", v, ok);
    if (ok)
      fprintf(o, "# ID_AA64ISAR1_EL1\t%#lx\t(LRCPC %lu)\n", v, (v >> 20) & 0xf);
    else
      fprintf(o, "# ID_AA64ISAR1_EL1\tunreadable\n");
    M20_READ_SYSREG("id_aa64mmfr2_el1", v, ok);
    if (ok)
      fprintf(o, "# ID_AA64MMFR2_EL1\t%#lx\t(AT %lu)\n", v, (v >> 32) & 0xf);
    else
      fprintf(o, "# ID_AA64MMFR2_EL1\tunreadable\n");
  } else {
    fprintf(o, "# MIDR_EL1\tnot readable at EL0 (no HWCAP_CPUID)\n");
  }
}
#endif
