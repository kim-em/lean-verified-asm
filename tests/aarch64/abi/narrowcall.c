/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 */
/* Probe 17.0a/2, narrow arguments and results: does the caller extend a computed narrow
   argument, and does the callee extend a narrow result or rely on an argument's upper bits?
   Read from the assembly (run.sh records each function's instructions). */
void k_s8(signed char); void k_u8(unsigned char); void k_s16(short); void k_u16(unsigned short);
void k_s32(int); void k_u32(unsigned); void k_b(_Bool);
void k_stack(long, long, long, long, long, long, long, long, signed char, short, int);
void c_s8(long x, long y) { k_s8((signed char)(x + y)); }
void c_u8(long x, long y) { k_u8((unsigned char)(x + y)); }
void c_s16(long x, long y) { k_s16((short)(x + y)); }
void c_u16(long x, long y) { k_u16((unsigned short)(x + y)); }
void c_s32(long x, long y) { k_s32((int)(x + y)); }
void c_u32(long x, long y) { k_u32((unsigned)(x + y)); }
void c_b(long x, long y) { k_b((_Bool)(x & y)); }
void c_stack(long x, long y) { k_stack(0, 0, 0, 0, 0, 0, 0, 0, (signed char)(x + y), (short)(x - y), (int)(x * y)); }
long e_s8(signed char a) { return a; }
long e_u8(unsigned char a) { return a; }
long e_s16(short a) { return a; }
long e_s32(int a) { return a; }
long e_u32(unsigned a) { return a; }
long e_b(_Bool a) { return a; }
long e_stack(long a, long b, long c, long d, long e, long f, long g, long h, signed char i, short j, int k) { return i + j + k; }
signed char r_s8(long x, long y) { return x + y; }
unsigned char r_u8(long x, long y) { return x + y; }
short r_s16(long x, long y) { return x + y; }
int r_s32(long x, long y) { return x + y; }
_Bool r_b(long x, long y) { return x & y; }
