/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The C source of valid/comm_order.json: comm_order.s is what GCC 14 writes for it with
 *   gcc -O1 -fPIC -fcommon -fno-asynchronous-unwind-tables -fcf-protection=none -fno-ident -S
 * (tests/json/run.py, check `symorder`).
 */
int x;
static int sx;
int g(void) { return x + sx++; }
__attribute__((visibility("hidden"))) int hx;
static char buf[100];
int k(int i) { return hx + buf[i]; }
int z;
int y = 3;
static long big[4];
long *pb = big;
