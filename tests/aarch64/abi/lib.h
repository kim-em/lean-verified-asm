/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 */
#ifndef PROBE_LIB_H
#define PROBE_LIB_H
#include <stdint.h>
#include <stddef.h>
#define STK 2048
#define RSTK 1024
#define MAXA 16
#define MAXS 64
struct pdump { uint64_t x[9]; uint64_t sp; unsigned char q[8][16]; unsigned char stk[STK]; };
extern struct pdump probe_dumpbuf, probe_retstate;
extern uint64_t probe_replay_sp, probe_retind;
extern unsigned char probe_retmem[MAXS];
extern unsigned char probe_got[MAXA][MAXS];
extern long long probe_gotw[MAXA];
extern unsigned char probe_va_snap[32];
void probe_replay(void *fn, struct pdump *st);
void probe_callret(void *fn, unsigned sel, void *x8buf);
void probe_reserve_call(void *fn, unsigned sel);
/* One argument (or result) under test. */
struct parg {
  const char *type;
  void *g0, *g1;            /* the two values; g1 = g0 ^ mask */
  unsigned char mask[MAXS];
  size_t size;
  int isint;                /* integer scalar: widened value checked */
  int isbool;               /* a _Bool scalar: 0 or 1, its byte written whole */
  long long w0, w1;         /* (long long) of g0 and of g1 */
};
void probe_init_val(struct parg *a, unsigned seed);
void probe_arg_case(const char *cname, int n, struct parg *a, void (*caller)(unsigned), void *callee,
                    int nnamed);
void probe_ret_case(const char *cname, struct parg *a, void *callee, void (*rcaller)(void));
void probe_row(const char *probe, const char *cname, const char *item, const char *fmt, ...);
#endif
