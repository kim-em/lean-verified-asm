#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Atomics harness: generate every atomic block at every size and memory order with atomics-gen
# (checked by the program, PIE code-model and instruction checkers), assemble with
# `as --fatal-warnings`, link with the pthreads C driver and libatomic, and run it with ITERS
# iterations per thread (see tests/atomics/driver.c). Needs a CPU with cmpxchg16b.
#
# Under LXA_EMIT=obj (tests/elf/run.sh) the direct object is linked instead of `as`'s, and
# compared with it.
#
# Usage: tests/atomics/run.sh [ITERS]   (default 2000)
set -euo pipefail
cd "$(dirname "$0")/../.."
. tests/elf/lib.sh
iters=${1:-2000}
grep -qw cx16 /proc/cpuinfo || { echo "atomics: the CPU lacks cmpxchg16b"; exit 2; }
lake build atomics-gen >/dev/null
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/atomics-gen "$tmp"
lxa_as "$tmp/atomics.s" "$tmp/atomics.o"
gcc -O2 -Wall -Werror -fno-strict-aliasing -pthread -I"$tmp" tests/atomics/driver.c "$tmp/atomics.o" -latomic \
  -o "$tmp/atomics_test"
echo -n "atomics: "
"$tmp/atomics_test" "$iters"
lxa_compare "$tmp"
