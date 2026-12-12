/*
 * Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
 * Released under the MIT licence, see the LICENSE file.
 */
#include "harness.h"
#include <stdlib.h>

struct regs stub_in, stub_out;
uint64_t stub_sret_size;
unsigned char stub_retmem[4096];
int failures, checks, trace;

void fillpat(void *p, size_t n, unsigned seed) {
  uint32_t x = seed * 2654435761u + 12345u;
  for (size_t i = 0; i < n; i++) {
    x = x * 1103515245u + 12345u;
    ((unsigned char *)p)[i] = (unsigned char)(x >> 16);
  }
}

int cmpmask(const void *a, const void *b, size_t n, const unsigned char *mask) {
  for (size_t i = 0; i < n; i++)
    if ((((const unsigned char *)a)[i] ^ ((const unsigned char *)b)[i]) & mask[i]) return 1;
  return 0;
}

int run_all(void);

/* The recording stub copies 4096 bytes from above its return address; this keeps that much
 * stack above every test, however small the environment block is. */
__attribute__((noinline)) static int run_deep(void) {
  volatile char pad[16384];
  pad[0] = 0;
  run_all();
  return pad[0];
}

int main(void) {
  setvbuf(stdout, NULL, _IOLBF, 0); /* keep the output of a run that crashes */
  trace = getenv("CALLS_TRACE") != NULL;
  run_deep();
  printf("%d checks, %d failures\n", checks, failures);
  return failures != 0;
}
