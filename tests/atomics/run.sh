#!/usr/bin/env bash
# Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
# Released under the MIT licence, see the LICENSE file.
#
# Atomics harness: generate every atomic block at every size and memory order with atomics-gen
# (checked by the program, PIE code-model and instruction checkers), assemble with
# `as --fatal-warnings`, link with the pthreads C driver and libatomic, and run it with ITERS
# iterations per thread (see tests/atomics/driver.c). Needs a CPU with cmpxchg16b.
#
# Usage: tests/atomics/run.sh [ITERS]   (default 2000)
set -euo pipefail
cd "$(dirname "$0")/../.."
iters=${1:-2000}
grep -qw cx16 /proc/cpuinfo || { echo "atomics: the CPU lacks cmpxchg16b"; exit 2; }
lake build atomics-gen >/dev/null
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/atomics-gen "$tmp"
as --fatal-warnings "$tmp/atomics.s" -o "$tmp/atomics.o"
gcc -O2 -Wall -Werror -fno-strict-aliasing -pthread -I"$tmp" tests/atomics/driver.c "$tmp/atomics.o" -latomic \
  -o "$tmp/atomics_test"
echo -n "atomics: "
"$tmp/atomics_test" "$iters"
