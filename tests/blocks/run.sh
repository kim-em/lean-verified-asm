#!/usr/bin/env bash
# Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
# Released under the MIT licence, see the LICENSE file.
#
# Blocks harness: generate Block.copy and Block.set functions with blocks-gen (every size 0 to
# 512 at every alignment 1 to 16 in full mode, a sample in quick mode), assemble them with
# `as --fatal-warnings`, link them with the C driver (gcc), and run them against GCC's memcpy
# and memset (memory, canaries, preserved registers and flags, DF; see driver.c).
#
# Usage: tests/blocks/run.sh [quick|full] [SEED...]   (default: quick, seed 1)
set -euo pipefail
cd "$(dirname "$0")/../.."
mode=${1:-quick}; shift || true
seeds=("$@"); [ ${#seeds[@]} -eq 0 ] && seeds=(1)
lake build blocks-gen >/dev/null
. tests/elf/lib.sh
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0
for seed in "${seeds[@]}"; do
  out="$tmp/$seed"
  .lake/build/bin/blocks-gen "$mode" "$seed" "$out" >/dev/null
  objs=()
  for s in "$out"/blocks*.s; do
    lxa_as "$s" "${s%.s}.o"
    objs+=("${s%.s}.o")
  done
  gcc -O2 -I"$out" tests/blocks/driver.c tests/blocks/trampoline.S "${objs[@]}" \
    -o "$out/blocks_test"
  echo -n "$mode seed $seed: "
  "$out/blocks_test" "$seed" || fail=1
done
lxa_compare "$tmp" || fail=1
exit $fail
