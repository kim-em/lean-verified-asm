/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 */
/* Generic locating and replaying for probe 17.0a/2. */
#include "lib.h"
#include <stdio.h>
#include <string.h>
#include <stdarg.h>
#include <stdlib.h>
struct pdump probe_dumpbuf, probe_retstate;
uint64_t probe_replay_sp, probe_retind;
unsigned char probe_retmem[MAXS];
unsigned char probe_got[MAXA][MAXS];
long long probe_gotw[MAXA];
unsigned char probe_va_snap[32];
static unsigned char refbuf[MAXA][128] __attribute__((aligned(64)));
static unsigned char x8buf[2][MAXS] __attribute__((aligned(64)));

void probe_row(const char *probe, const char *cname, const char *item, const char *fmt, ...) {
  va_list ap; va_start(ap, fmt);
  printf("%s\t%s\t%s\t", probe, cname, item); vprintf(fmt, ap); printf("\n");
  va_end(ap);
}

static uint32_t rnd_state;
static unsigned char rnd(void) { rnd_state = rnd_state * 1103515245u + 12345u; return rnd_state >> 16; }
void probe_init_val(struct parg *a, unsigned seed) {
  unsigned char *p0 = a->g0, *p1 = a->g1;
  rnd_state = seed * 2654435761u + 7;
  for (size_t i = 0; i < a->size; i++) { p0[i] = rnd(); }
  /* a _Bool scalar holds 0 or 1 */
  if (a->isbool) p0[0] &= 1;
  for (size_t i = 0; i < a->size; i++) p1[i] = p0[i] ^ a->mask[i];
}

static unsigned char poison_x(int r, int b) { return 0xa0 + r * 0 + ((r * 8 + b) & 0x0f) + 0x40 * (b & 1); }
static unsigned char poison_q(int r, int b) { return 0x55 ^ (r * 16 + b); }
static unsigned char poison_s(int o) { return 0xc3 ^ (o & 0xff); }

enum { L_NONE, L_X, L_Q, L_S, L_M };
struct chunkloc { int kind, at; };
struct argloc {
  int kind;                 /* 0 none, 1 chunks, 2 ref, 3 fp, 4 unknown */
  int nch; struct chunkloc ch[8];
  int refkind, refat, copyoff;   /* ref: pointer in x reg (L_X) or stack word (L_S); copy at sp+copyoff */
  unsigned qchanged;        /* fp: bitmask of q regs whose bytes changed */
  int qbytes[8];
};

static int match(const unsigned char *b0, const unsigned char *b1, const unsigned char *c0,
                 const unsigned char *c1, const unsigned char *m, int n) {
  for (int i = 0; i < n; i++) {
    if ((b0[i] ^ c0[i]) & m[i]) return 0;
    if ((b1[i] ^ c1[i]) & m[i]) return 0;
  }
  return 1;
}
static int allzero(const unsigned char *m, int n) { for (int i = 0; i < n; i++) if (m[i]) return 0; return 1; }

#define MAXC 8
/* Every placement of the argument consistent with both dumps, most specific first: a pointer to a
   full copy; consecutive x registers; consecutive q registers (8-byte chunks); q registers at a
   finer grain; a contiguous stack run (each matching offset); memory at x8 (results); chunk by
   chunk. Registers the caller merely used as temporaries also match, so the replay into the
   callee picks the candidate the callee actually reads. For a result (M0 set) the dumps hold no
   stack, and no stack placement is tried. */
static int locate(const struct pdump *D0, const struct pdump *D1, const struct parg *a,
                  const unsigned char *M0, const unsigned char *M1, struct argloc *C) {
  const unsigned char *v0 = a->g0, *v1 = a->g1;
  int nc = 0;
  memset(C, 0, sizeof(struct argloc) * MAXC);
  if (allzero(a->mask, a->size)) { C[0].kind = a->size ? 5 : 0; return 1; }
  int nch = (a->size + 7) / 8, withstack = M0 == NULL;
  /* by reference (a pointer into the dumped stack) */
  for (int r = 0; withstack && r < 9 + 32 && nc < MAXC; r++) {
    uint64_t w0, w1;
    if (r == 8) continue;   /* x8 is not an argument register */
    if (r < 9) { w0 = D0->x[r]; w1 = D1->x[r]; }
    else { memcpy(&w0, D0->stk + (r - 9) * 8, 8); memcpy(&w1, D1->stk + (r - 9) * 8, 8); }
    if (w0 != w1 || D0->sp != D1->sp || w0 < D0->sp || w0 - D0->sp > STK - a->size) continue;
    int off = w0 - D0->sp;
    if (r >= 9 && (r - 9) * 8 == off) continue;
    if (match(D0->stk + off, D1->stk + off, v0, v1, a->mask, a->size)) {
      struct argloc *L = &C[nc++]; L->kind = 2; L->refkind = r < 9 ? L_X : L_S; L->refat = r < 9 ? r : (r - 9) * 8; L->copyoff = off;
    }
  }
#define CHN(j) int n = a->size - 8 * (j) < 8 ? (int)(a->size - 8 * (j)) : 8; \
  const unsigned char *m = a->mask + 8 * (j), *c0 = v0 + 8 * (j), *c1 = v1 + 8 * (j)
  /* consecutive x registers (x0-x7) or q registers */
  for (int bank = 0; bank < 2; bank++)
    for (int r = 0; r + nch <= 8 && nc < MAXC; r++) {
      int ok = 1;
      for (int j = 0; j < nch && ok; j++) {
        CHN(j);
        if (allzero(m, n)) continue;
        const unsigned char *b0 = bank ? D0->q[r + j] : (const unsigned char *)&D0->x[r + j];
        const unsigned char *b1 = bank ? D1->q[r + j] : (const unsigned char *)&D1->x[r + j];
        ok = match(b0, b1, c0, c1, m, n);
      }
      if (ok) { struct argloc *L = &C[nc++]; L->kind = 1; L->nch = nch;
        for (int j = 0; j < nch; j++) { CHN(j); L->ch[j].kind = allzero(m, n) ? L_NONE : bank ? L_Q : L_X; L->ch[j].at = r + j; } }
    }
  /* FP registers at a finer grain */
  { struct argloc L; memset(&L, 0, sizeof L);
    for (int r = 0; r < 8; r++) {
      int k = 0; for (int b = 0; b < 16; b++) if (D0->q[r][b] != D1->q[r][b]) k = b + 1;
      if (k) { L.qchanged |= 1u << r; L.qbytes[r] = k; }
    }
    if (L.qchanged && nc < MAXC) { L.kind = 3; C[nc++] = L; } }
  /* contiguous runs on the stack and in the x8 buffer */
  for (int area = 0; area < 2; area++) {
    const unsigned char *A0 = area ? M0 : D0->stk, *A1 = area ? M1 : D1->stk;
    int lim = area ? MAXS : STK;
    if (!A0 || (!area && !withstack)) continue;
    for (int o = 0; o + (int)a->size <= lim && nc < MAXC; o += 8) {
      int ok = 1;
      for (int j = 0; j < nch && ok; j++) { CHN(j); ok = match(A0 + o + 8 * j, A1 + o + 8 * j, c0, c1, m, n); }
      if (ok) { struct argloc *L = &C[nc++]; L->kind = 1; L->nch = nch;
        for (int j = 0; j < nch; j++) { CHN(j); L->ch[j].kind = allzero(m, n) ? L_NONE : area ? L_M : L_S; L->ch[j].at = o + 8 * j; } }
    }
  }
  /* chunk by chunk, first match of each */
  if (nc < MAXC) {
    struct argloc L; memset(&L, 0, sizeof L); L.kind = 1; L.nch = nch; int ok = 1;
    for (int j = 0; j < nch; j++) {
      CHN(j);
      struct chunkloc *c = &L.ch[j]; c->kind = L_NONE;
      if (allzero(m, n)) continue;
      for (int r = 0; r < 9 && !c->kind; r++)
        if (match((const unsigned char *)&D0->x[r], (const unsigned char *)&D1->x[r], c0, c1, m, n)) { c->kind = L_X; c->at = r; }
      for (int r = 0; r < 8 && !c->kind; r++)
        if (match(D0->q[r], D1->q[r], c0, c1, m, n)) { c->kind = L_Q; c->at = r; }
      for (int o = 0; withstack && o + n <= STK && !c->kind; o += 8)
        if (match(D0->stk + o, D1->stk + o, c0, c1, m, n)) { c->kind = L_S; c->at = o; }
      if (M0) for (int o = 0; o + n <= MAXS && !c->kind; o += 8)
        if (match(M0 + o, M1 + o, c0, c1, m, n)) { c->kind = L_M; c->at = o; }
      if (!c->kind) ok = 0;
    }
    if (ok) C[nc++] = L;
  }
#undef CHN
  if (!nc) { C[0].kind = 4; nc = 1; }
  return nc;
}

/* The row for placement L of an object of `size` bytes. A stack run covers whole 8-byte slots
   (the stack argument area rounds each argument up to 8 bytes); a run in the result buffer at x8
   ends at the object's last byte, which is all the caller has to reserve. */
static void fmtloc(const struct argloc *L, size_t size, char *out, size_t sz) {
  char *p = out; size_t left = sz; int k;
#define AP(...) do { k = snprintf(p, left, __VA_ARGS__); p += k; left -= k; } while (0)
  out[0] = 0;
  switch (L->kind) {
  case 0: AP("none"); return;
  case 5: AP("nosig"); return;   /* size > 0 but no significant bits: only the cursors tell */
  case 2:
    if (L->refkind == L_X) AP("ref(x%d)", L->refat); else AP("ref(sp+%d)", L->refat);
    return;
  case 3:
    AP("fp(");
    for (int r = 0, f = 1; r < 8; r++) if (L->qchanged >> r & 1) { AP("%sq%d:%d", f ? "" : ",", r, L->qbytes[r]); f = 0; }
    AP(")"); return;
  case 4: AP("unknown"); return;
  }
  /* chunks: stack runs compressed */
  for (int j = 0; j < L->nch; j++) {
    const struct chunkloc *c = &L->ch[j];
    if (j) AP(",");
    switch (c->kind) {
    case L_NONE: AP("pad"); break;
    case L_X: AP("x%d", c->at); break;
    case L_Q: AP("q%d", c->at); break;
    case L_S: {
      int e = j; while (e + 1 < L->nch && L->ch[e + 1].kind == L_S && L->ch[e + 1].at == L->ch[e].at + 8) e++;
      AP("sp+%d", c->at); if (e > j) AP("..%d", L->ch[e].at + 7); j = e; break; }
    case L_M: {
      int e = j; while (e + 1 < L->nch && L->ch[e + 1].kind == L_M && L->ch[e + 1].at == L->ch[e].at + 8) e++;
      int last = size - 8 * e < 8 ? (int)(size - 8 * e) : 8;
      AP("mem(x8)+%d", c->at); if (e > j) AP("..%d", L->ch[e].at + last - 1); j = e; break; }
    }
  }
#undef AP
}

/* For integer scalars of under 8 bytes in an x register: what the other bits hold. */
static const char *extkind(uint64_t reg, const struct parg *a) {
  uint64_t v = 0; memcpy(&v, a->g0, a->size);
  int bits = a->size * 8;
  uint64_t z = v, s = v;
  if (bits < 64 && (v >> (bits - 1) & 1)) s = v | (~0ull << bits);
  if (a->mask[0] == 1) { z = v & 1; s = z; }
  if (reg == z && reg == s) return "zext64=sext64";
  if (reg == z) return "zext64";
  if (reg == s) return "sext64";
  if ((reg >> 32) == 0 && (uint32_t)reg == (uint32_t)s) return "sext32,hi0";
  if ((uint32_t)reg == (uint32_t)z) return "zext32,hi-junk";
  if ((uint32_t)reg == (uint32_t)s) return "sext32,hi-junk";
  return "junk";
}

/* Put value v of the argument (a->g0 or a->g1; Dq the dump taken with it, for FP registers)
   where L says. */
static void place(struct pdump *st, const struct argloc *L, const struct parg *a, int idx, const struct pdump *Dq,
                  unsigned char *M, const unsigned char *v) {
  if (L->kind == 2) {
    unsigned char *cp = refbuf[idx];
    for (int i = 0; i < 128; i++) cp[i] = 0xe7 ^ i;
    for (size_t i = 0; i < a->size; i++) { unsigned char mm = a->isbool ? 0xff : a->mask[i]; cp[i] = (cp[i] & ~mm) | (v[i] & mm); }
    uint64_t pw = (uint64_t)cp;
    if (L->refkind == L_X) st->x[L->refat] = pw; else memcpy(st->stk + L->refat, &pw, 8);
    return;
  }
  if (L->kind == 3) {
    /* only the bytes the row reports (up to the last that differs between the two values); the
       rest of the register stays poisoned */
    for (int r = 0; r < 8; r++) if (L->qchanged >> r & 1) memcpy(st->q[r], Dq->q[r], L->qbytes[r]);
    return;
  }
  if (L->kind != 1) return;
  for (int j = 0; j < L->nch; j++) {
    int n = a->size - 8 * j < 8 ? a->size - 8 * j : 8;
    unsigned char *dst = NULL;
    switch (L->ch[j].kind) {
    case L_X: dst = (unsigned char *)&st->x[L->ch[j].at]; break;
    case L_Q: dst = st->q[L->ch[j].at]; break;
    case L_S: dst = st->stk + L->ch[j].at; break;
    case L_M: dst = M + L->ch[j].at; break;
    default: continue;
    }
    /* a _Bool scalar is written whole (its other bits are 0); elsewhere only the masked bits,
       so the padding bits of a partial bit-field byte stay poisoned */
    for (int i = 0; i < n; i++) { unsigned char mm = a->isbool ? 0xff : a->mask[8 * j + i];
      dst[i] = (dst[i] & ~mm) | (v[8 * j + i] & mm); }
  }
}

static void poison(struct pdump *st, unsigned char *M) {
  for (int r = 0; r < 9; r++) for (int b = 0; b < 8; b++) ((unsigned char *)&st->x[r])[b] = poison_x(r, b);
  for (int r = 0; r < 8; r++) for (int b = 0; b < 16; b++) st->q[r][b] = poison_q(r, b);
  for (int o = 0; o < STK; o++) st->stk[o] = poison_s(o);
  if (M) for (int o = 0; o < MAXS; o++) M[o] = 0x3c ^ o;
}

/* Whether the callee (or caller) read value `val` (0: g0, 1: g1) of the argument. */
static int check_got(const char *cname, int i, const struct parg *a, int val, const unsigned char *got,
                     long long gotw, char *why, size_t wsz) {
  const unsigned char *v = val ? a->g1 : a->g0;
  long long w = val ? a->w1 : a->w0;
  for (size_t b = 0; b < a->size; b++)
    if ((got[b] ^ v[b]) & a->mask[b]) { snprintf(why, wsz, "value %d arg%d byte %zu got %02x want %02x mask %02x", val, i, b, got[b], v[b], a->mask[b]); return 0; }
  if (a->isint && gotw != w) { snprintf(why, wsz, "value %d arg%d widened got %llx want %llx", val, i, gotw, w); return 0; }
  return 1;
}

static int stackuse(const struct argloc *L) {
  int m = 0;
  if (L->kind == 1) for (int j = 0; j < L->nch; j++) if (L->ch[j].kind == L_S && L->ch[j].at + 8 > m) m = L->ch[j].at + 8;
  if (L->kind == 2 && L->refkind == L_S) m = L->refat + 8;
  return m;
}
static int usable_ret(const struct argloc *L) {
  if (L->kind == 2 || L->kind == 4) return 0;
  if (L->kind == 1) for (int j = 0; j < L->nch; j++) if (L->ch[j].kind == L_S) return 0;
  return 1;
}

/* Replay value `val` (0: every argument's g0, 1: every g1) into the callee, each argument at its
   current pick, every other bit poisoned. Sets failed[i] for each argument read wrongly (the
   first reason in why) and returns whether all were read. */
static int replay_args(void *callee, const char *cname, int n, struct parg *a, struct argloc C[][MAXC],
                       const int *pick, struct pdump *D, int val, int *failed, char *why, size_t wsz) {
  static struct pdump st;
  int allok = 1;
  poison(&st, NULL);
  for (int i = 0; i < n; i++)
    place(&st, &C[i][pick[i]], &a[i], i, val ? &D[i + 1] : &D[0], NULL, val ? a[i].g1 : a[i].g0);
  memset(probe_got, 0, sizeof probe_got); memset(probe_gotw, 0, sizeof probe_gotw);
  probe_replay(callee, &st);
  for (int i = 0; i < n; i++)
    if (!check_got(cname, i, &a[i], val, probe_got[i], probe_gotw[i], allok ? why : (char[160]){0}, wsz)) {
      allok = 0; failed[i] = 1;
    }
  return allok;
}

void probe_arg_case(const char *cname, int n, struct parg *a, void (*caller)(unsigned), void *callee, int nnamed) {
  static struct pdump D[MAXA + 1];
  for (int k = 0; k <= n; k++) {
    memset(&probe_dumpbuf, 0, sizeof probe_dumpbuf);
    probe_reserve_call((void *)caller, k == 0 ? 0 : 1u << (k - 1));
    D[k] = probe_dumpbuf;
  }
  static struct argloc C[MAXA][MAXC]; int nc[MAXA], pick[MAXA];
  for (int i = 0; i < n; i++) { nc[i] = locate(&D[0], &D[i + 1], &a[i], NULL, NULL, C[i]); pick[i] = 0;
    while (pick[i] + 1 < nc[i] && stackuse(&C[i][pick[i]]) > RSTK) pick[i]++; }
  /* replay into the callee with every unspecified bit poisoned, once with every argument's first
     value and once with every argument's second (which differs in every significant bit), so a
     placement that only matches the poison by chance is refused; on a wrong value, try the
     argument's next candidate placement */
  char result[200] = "ok"; int good = 0, rounds = 0;
  while (callee) {
    int advanced = 0, allok = 1, failed[MAXA] = {0}; char why[160];
    for (int val = 0; val < 2; val++)
      if (!replay_args(callee, cname, n, a, C, pick, D, val, failed, why, sizeof why)) {
        if (allok) snprintf(result, sizeof result, "FAIL %s", why);
        allok = 0;
      }
    for (int i = 0; i < n; i++)
      if (failed[i] && pick[i] + 1 < nc[i]) { pick[i]++; advanced = 1; }
    rounds++;
    if (allok) { good = 1; break; }
    if (!advanced) break;
  }
  /* an FP placement is every q register that differs between the dumps, which may include a
     temporary of the caller: keep a register only if the replay fails without it */
  if (good)
    for (int i = 0; i < n; i++) {
      struct argloc *L = &C[i][pick[i]];
      if (L->kind != 3) continue;
      for (int r = 0; r < 8; r++) {
        if (!(L->qchanged >> r & 1)) continue;
        L->qchanged &= ~(1u << r);
        int failed[MAXA] = {0}; char why[160];
        int ok = replay_args(callee, cname, n, a, C, pick, D, 0, failed, why, sizeof why) &&
                 replay_args(callee, cname, n, a, C, pick, D, 1, failed, why, sizeof why);
        if (ok) {
          char key[80];
          snprintf(key, sizeof key, "%d:%s%s:q%d", i, a[i].type, (nnamed >= 0 && i >= nnamed) ? ":unnamed" : "", r);
          L->qbytes[r] = 0; probe_row("fpdrop", cname, key, "dropped");
        }
        else L->qchanged |= 1u << r;
      }
    }
  char buf[256], item[64];
  for (int i = 0; i < n; i++) {
    const struct argloc *L = &C[i][pick[i]];
    fmtloc(L, a[i].size, buf, sizeof buf);
    snprintf(item, sizeof item, "%d:%s%s", i, a[i].type, (nnamed >= 0 && i >= nnamed) ? ":unnamed" : "");
    probe_row("arg", cname, item, "%s", buf);
    if (L->kind == 2) {
      uint64_t addr = D[0].sp + L->copyoff; int al = 1; while (al < 64 && !(addr & al)) al <<= 1;
      probe_row("argcopy", cname, item, "copy=sp+%d;align>=%d", L->copyoff, al);
    }
    if (L->kind == 1 && a[i].isint && a[i].size < 8 && L->ch[0].kind == L_X)
      probe_row("argext", cname, item, "%s", extkind(D[0].x[L->ch[0].at], &a[i]));
  }
  if (callee) probe_row("callee", cname, "-", "%s%s", good ? "ok" : result, rounds > 1 && good ? "" : "");
  if (nnamed >= 0) {
    uint64_t stack, grtop, vrtop; int32_t groffs, vroffs;
    memcpy(&stack, probe_va_snap, 8); memcpy(&grtop, probe_va_snap + 8, 8); memcpy(&vrtop, probe_va_snap + 16, 8);
    memcpy(&groffs, probe_va_snap + 24, 4); memcpy(&vroffs, probe_va_snap + 28, 4);
    /* The ABI facts: where the next stacked argument is, the register cursors, and that the save
       areas end on 16-byte boundaries. Where the callee puts its save areas is its own choice:
       those addresses are diagnostics (vaaddr). */
    probe_row("va", cname, "__stack-E", "%lld", (long long)(stack - probe_replay_sp));
    probe_row("va", cname, "__gr_offs", "%d", groffs);
    probe_row("va", cname, "__vr_offs", "%d", vroffs);
    probe_row("va", cname, "__gr_top%16", "%d", (int)(grtop % 16));
    probe_row("va", cname, "__vr_top%16", "%d", (int)(vrtop % 16));
    probe_row("vaaddr", cname, "__gr_top-E", "%lld", (long long)(grtop - probe_replay_sp));
    probe_row("vaaddr", cname, "__vr_top-E", "%lld", (long long)(vrtop - probe_replay_sp));
  }
}

/* Return value `val` of the result through placement L to the compiled caller, every other bit
   poisoned; whether the caller read it. */
static int replay_ret(const char *cname, const struct parg *a, const struct argloc *L, const struct pdump *D,
                      void (*rcaller)(void), int val, char *why, size_t wsz) {
  int indirect = 0;
  if (L->kind == 1) for (int j = 0; j < L->nch; j++) if (L->ch[j].kind == L_M) indirect = 1;
  poison(&probe_retstate, probe_retmem);
  place(&probe_retstate, L, a, 0, &D[val], probe_retmem, val ? a->g1 : a->g0);
  probe_retind = indirect ? a->size : 0;
  memset(probe_got, 0, sizeof probe_got); memset(probe_gotw, 0, sizeof probe_gotw);
  rcaller();
  return check_got(cname, 0, a, val, probe_got[0], probe_gotw[0], why, wsz);
}

void probe_ret_case(const char *cname, struct parg *a, void *callee, void (*rcaller)(void)) {
  static struct pdump D[2]; static unsigned char M[2][MAXS];
  for (int k = 0; k < 2; k++) {
    for (int o = 0; o < MAXS; o++) x8buf[k][o] = 0x3c ^ o;
    memset(&probe_dumpbuf, 0, sizeof probe_dumpbuf);   /* probe_callret dumps no stack */
    probe_callret(callee, k, x8buf[k]);
    D[k] = probe_dumpbuf; memcpy(M[k], x8buf[k], MAXS);
  }
  static struct argloc C[MAXC]; int nc = locate(&D[0], &D[1], a, M[0], M[1], C), pick = 0;
  /* stack positions and pointers are meaningless after a return */
  while (pick + 1 < nc && !usable_ret(&C[pick])) pick++;
  char result[200] = "SKIP(unlocated)"; int good = 0;
  for (; pick < nc; pick++) {
    if (!usable_ret(&C[pick])) continue;
    char why[160];
    /* both values, as for arguments */
    if (replay_ret(cname, a, &C[pick], D, rcaller, 0, why, sizeof why) &&
        replay_ret(cname, a, &C[pick], D, rcaller, 1, why, sizeof why)) { good = 1; break; }
    snprintf(result, sizeof result, "FAIL %s", why);
  }
  /* as for arguments: keep an FP register only if the caller misreads the result without it */
  if (good && C[pick].kind == 3) {
    struct argloc *L = &C[pick];
    for (int r = 0; r < 8; r++) {
      if (!(L->qchanged >> r & 1)) continue;
      L->qchanged &= ~(1u << r);
      char why[160];
      if (replay_ret(cname, a, L, D, rcaller, 0, why, sizeof why) && replay_ret(cname, a, L, D, rcaller, 1, why, sizeof why)) {
        char key[80]; snprintf(key, sizeof key, "%s:q%d", a->type, r);
        L->qbytes[r] = 0; probe_row("fpdrop", cname, key, "dropped");
      } else L->qchanged |= 1u << r;
    }
  }
  if (pick >= nc) pick = 0;
  const struct argloc *L = &C[pick]; char buf[256];
  int indirect = 0;
  if (L->kind == 1) for (int j = 0; j < L->nch; j++) if (L->ch[j].kind == L_M) indirect = 1;
  fmtloc(L, a->size, buf, sizeof buf);
  probe_row("ret", cname, a->type, "%s", buf);
  if (indirect) probe_row("retx0", cname, a->type, "%s", D[0].x[0] == (uint64_t)x8buf[0] ? "x0=x8" : "x0!=x8");
  if (L->kind == 1 && a->isint && a->size < 8 && L->ch[0].kind == L_X)
    probe_row("retext", cname, a->type, "%s", extkind(D[0].x[L->ch[0].at], a));
  probe_row("retcaller", cname, a->type, "%s", good ? "ok" : result);
}
