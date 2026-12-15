/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * The C source of valid/decl_order.json: decl_order.s is what GCC 14 writes for it with
 *   gcc -O1 -fPIC -fno-asynchronous-unwind-tables -fcf-protection=none -fno-ident -S
 * (tests/json/run.py, check `symorder`).
 */
extern int foo;
extern int bar __attribute__((visibility("hidden")));
extern int wk __attribute__((weak));
extern void ext(void);
static int g(int);
int f(void) { return foo + bar + wk; }
int h(void) { ext(); return g(3); }
static __attribute__((noinline)) int g(int x) { return x * 2 + foo; }
int y = 3;
int *py = &foo;
