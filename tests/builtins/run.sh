#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Builtins and Select harness: generate the directed cases and COUNT random ones per seed
# with builtins-gen (checked by the program, code-model and instruction checkers), assemble
# them with `as --fatal-warnings`, link with the C driver (gcc) and run each case on edge and
# ITERS random inputs (bswap/clz/ctz against GCC's builtins and the defined result at zero,
# Select against C ternaries for every condition code, fabs/fneg against C's fabs and negation
# on float and double bit patterns, Const.zero, fmin/fmax against the documented policy and
# libm, the unsigned conversions against GCC's casts and the documented out-of-range results,
# fma against C's fma/fmaf, preserved registers, flags, DF and (with AVX) bits 255:128 of every
# %ymm, trap raising SIGILL).
#
# Usage: tests/builtins/run.sh [COUNT] [ITERS] [SEED...]   (default: 200 cases, 32, seed 1)
set -euo pipefail
cd "$(dirname "$0")/../.."
count=${1:-200}; shift || true
iters=${1:-32}; shift || true
seeds=("$@"); [ ${#seeds[@]} -eq 0 ] && seeds=(1)
lake build builtins-gen >/dev/null
. tests/elf/lib.sh
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0
for seed in "${seeds[@]}"; do
  out="$tmp/$seed"
  .lake/build/bin/builtins-gen "$seed" "$count" "$out"
  lxa_as "$out/builtins.s" "$out/builtins.o"
  gcc -O1 -Wall -Werror -I"$out" tests/builtins/driver.c tests/builtins/trampoline.S \
    "$out/builtins.o" -lm -o "$out/builtins_test"
  echo -n "seed $seed: "
  "$out/builtins_test" "$iters" || fail=1
done
lxa_compare "$tmp" || fail=1
exit $fail
