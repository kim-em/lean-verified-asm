#!/usr/bin/env bash
# Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
# Released under the MIT licence, see the LICENSE file.
#
# Frames harness: generate COUNT random frame functions per seed with frames-gen, link them
# with the C driver (gcc), run them (callee-saved preservation, slot contents and alignment,
# call-site alignment, unwinding with _Unwind_Backtrace, stack-clash probes on fresh stacks with
# guard pages, oversized-allocation traps), and check every unwind row against
# the instructions (check_cfi.py).
#
# Usage: tests/frames/run.sh [COUNT] [SEED...]   (default: 300 cases, seed 1)
set -euo pipefail
cd "$(dirname "$0")/../.."
count=${1:-300}; shift || true
seeds=("$@"); [ ${#seeds[@]} -eq 0 ] && seeds=(1)
lake build frames-gen >/dev/null
. tests/elf/lib.sh
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0
for seed in "${seeds[@]}"; do
  out="$tmp/$seed"
  .lake/build/bin/frames-gen "$seed" "$count" "$out"
  lxa_as "$out/frames.s" "$out/frames.o"
  gcc -O1 -fno-omit-frame-pointer -I"$out" tests/frames/driver.c tests/frames/trampoline.S \
    "$out/frames.o" -o "$out/frames_test"
  echo -n "seed $seed: "
  "$out/frames_test" || fail=1
  python3 tests/frames/check_cfi.py "$out/frames_test" || fail=1
done
lxa_compare "$tmp" || fail=1
exit $fail
