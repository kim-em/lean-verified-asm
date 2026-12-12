/*
 * Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
 * Released under the MIT licence, see the LICENSE file.
 *
 * Blocks harness driver. For each generated case (blocks_cases.h, from blocks-gen):
 *   - fill a 4096-byte arena with random bytes (the source bytes and the canaries);
 *   - compute the expected arena with GCC's memcpy or memset;
 *   - set every register but %rsp to a random value, the base registers to the operand
 *     addresses minus the displacements, a fill register to the fill byte replicated eight
 *     times, and the status flags to random values with DF clear (a fill register that is
 *     also the destination base holds 0 or all ones and addresses the low arena, mapped at a
 *     fixed address, with the displacement the address or one more);
 *   - run the block (through blocks_call, tests/blocks/trampoline.S);
 *   - check the arena equals the expected one (destination written, source unchanged, every
 *     other byte intact), every register outside the block's clobbers is unchanged, the status
 *     flags are unchanged (no block clobbers them), DF is still clear, and %rsp did not move.
 *
 * Usage: blocks_test SEED. Prints a line per failing case and a summary; exits 1 on failure.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

struct blocks_case {
  void (*fn)(void);
  int kind; /* 0: copy, 1: set */
  int n;
  int src_reg;
  long long src_disp;
  int src_off;
  int dst_reg;
  long long dst_disp;
  int dst_off;
  int fill_reg; /* -1: immediate */
  int fill;
  unsigned clobbers; /* bit i: register i (driver order) */
  int clobbers_flags;
  int low; /* the destination is in the low arena (base register 0, absolute displacement) */
  const char *desc;
};

#include "blocks_cases.h"

#define NREGS 15
static const char *const reg_names[NREGS] = {"rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp",
  "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"};

void blocks_call(void);
void (*blocks_fn)(void);
uint64_t blocks_in[NREGS], blocks_out[NREGS], blocks_flags_in, blocks_flags_out, blocks_top;
unsigned char blocks_rsp_bad;

#define ARENA 4096
static unsigned char static_arena[ARENA] __attribute__((aligned(64)));
/* The low arena, at a fixed address below 2^31 (BlockGen.lowArena). */
#define LOW_ARENA 0x10000000UL
static unsigned char expected[ARENA] __attribute__((aligned(64)));

static uint64_t rng;
static uint64_t next(void) {
  rng ^= rng << 13;
  rng ^= rng >> 7;
  rng ^= rng << 17;
  return rng;
}

/* CF, PF, AF, ZF, SF, OF. */
#define STATUS 0x8d5ULL
#define DF 0x400ULL

int main(int argc, char **argv) {
  uint64_t seed = argc > 1 ? strtoull(argv[1], 0, 10) : 1;
  int bad = 0;
  unsigned char *low = mmap((void *)LOW_ARENA, ARENA, PROT_READ | PROT_WRITE,
                            MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (low != (unsigned char *)LOW_ARENA) {
    printf("FAIL: cannot map the low arena at %#lx\n", LOW_ARENA);
    return 1;
  }
  int nlow = 0;
  for (int i = 0; i < BLOCKS_NCASES; i++) {
    const struct blocks_case *c = &blocks_cases[i];
    unsigned char *arena = c->low ? low : static_arena;
    nlow += c->low;
    rng = (seed * 1000003ULL + (uint64_t)i) * 2 + 1;
    for (int k = 0; k < 20; k++) next();
    for (int k = 0; k < ARENA; k++) arena[k] = (unsigned char)next();
    memcpy(expected, arena, ARENA);
    if (c->kind == 0)
      memcpy(expected + c->dst_off, expected + c->src_off, (size_t)c->n);
    else
      memset(expected + c->dst_off, c->fill, (size_t)c->n);
    for (int r = 0; r < NREGS; r++) blocks_in[r] = next();
    if (c->kind == 1 && c->fill_reg >= 0)
      blocks_in[c->fill_reg] = 0x0101010101010101ULL * (uint64_t)c->fill;
    /* A base register shared by source and destination gets the same value from both (the
       generator chose the displacements so). */
    if (c->kind == 0)
      blocks_in[c->src_reg] = (uint64_t)(uintptr_t)(arena + c->src_off) - (uint64_t)c->src_disp;
    blocks_in[c->dst_reg] = (uint64_t)(uintptr_t)(arena + c->dst_off) - (uint64_t)c->dst_disp;
    /* A fill register that is the destination base must hold both values (0 with an absolute
       displacement, or all ones with the displacement one more). */
    if (c->kind == 1 && c->fill_reg == c->dst_reg &&
        blocks_in[c->dst_reg] != 0x0101010101010101ULL * (uint64_t)c->fill) {
      printf("FAIL case %d (%s): inconsistent fill/base register\n", i, c->desc);
      bad = 1;
      continue;
    }
    blocks_flags_in = (next() & STATUS) | 0x202ULL; /* reserved bit 1, IF */
    blocks_fn = c->fn;
    blocks_rsp_bad = 0;
    blocks_call();
    int fail = 0;
    if (memcmp(arena, expected, ARENA) != 0) {
      int k = 0;
      while (arena[k] == expected[k]) k++;
      printf("FAIL case %d (%s): memory differs at arena[%d] (src %d, dst %d): %02x, expected %02x\n",
             i, c->desc, k, c->src_off, c->dst_off, arena[k], expected[k]);
      fail = 1;
    }
    for (int r = 0; r < NREGS; r++)
      if (!(c->clobbers >> r & 1) && blocks_out[r] != blocks_in[r]) {
        printf("FAIL case %d (%s): %%%s changed\n", i, c->desc, reg_names[r]);
        fail = 1;
      }
    if (!c->clobbers_flags && (blocks_flags_out & STATUS) != (blocks_flags_in & STATUS)) {
      printf("FAIL case %d (%s): status flags changed\n", i, c->desc);
      fail = 1;
    }
    if (blocks_flags_out & DF) {
      printf("FAIL case %d (%s): DF set\n", i, c->desc);
      fail = 1;
    }
    if (blocks_rsp_bad) {
      printf("FAIL case %d (%s): %%rsp moved\n", i, c->desc);
      fail = 1;
    }
    bad |= fail;
  }
  printf("%d cases (%d with the fill register as the base): %s\n", BLOCKS_NCASES, nlow,
         bad ? "FAILED" : "all passed");
  return bad;
}
