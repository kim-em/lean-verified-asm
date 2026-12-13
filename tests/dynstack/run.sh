#!/usr/bin/env bash
# Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
# Released under the MIT licence, see the LICENSE file.
#
# Dynamic-stack harness: for each seed and each code model (nonpic: a -no-pie executable;
# pie: a PIE; pic: a shared library loaded by a PIE), generate the dynamic-frame functions
# with dynstack-gen (through `emit`), link them with the C driver and the trampoline, and run
# the driver (see driver.c: VLA loops, alloca lifetime, unwinding, stack-clash probes with
# guard pages).
#
# Usage: tests/dynstack/run.sh [quick|long] [SEED...]   (default: quick, seed 1)
# Prints "dynstack: N checks, M failures" (totals over all runs).
set -uo pipefail
cd "$(dirname "$0")/../.."
mode=${1:-quick}; shift || true
case $mode in quick|long) ;; *) echo "usage: $0 [quick|long] [SEED...]"; exit 2 ;; esac
seeds=("$@"); [ ${#seeds[@]} -eq 0 ] && seeds=(1)
lake build dynstack-gen >/dev/null || { echo "dynstack: build of dynstack-gen failed"; exit 2; }
src=$PWD/tests/dynstack
. tests/elf/lib.sh
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
checks=0; failures=0
fail() { echo "FAIL: $*"; failures=$((failures + 1)); }
for seed in "${seeds[@]}"; do
  for cm in nonpic pie pic; do
    out="$tmp/$seed-$cm"
    if ! .lake/build/bin/dynstack-gen "$seed" "$cm" "$out"; then
      fail "dynstack-gen $seed $cm"; continue
    fi
    cflags=(-O1 -fno-omit-frame-pointer -I"$out" -rdynamic)
    if ! lxa_as "$out/dyn.s" "$out/dyn.o"; then
      fail "as rejects dyn.s ($cm)"; continue
    fi
    case $cm in
      nonpic) gcc "${cflags[@]}" -fno-pie -no-pie "$src/driver.c" "$src/trampoline.S" \
                "$out/dyn.o" -ldl -o "$out/dynstack_test" ;;
      pie) gcc "${cflags[@]}" -fPIE -pie -Wl,-z,text "$src/driver.c" "$src/trampoline.S" \
             "$out/dyn.o" -ldl -o "$out/dynstack_test" ;;
      pic) gcc -shared -Wl,-z,text -Wl,-z,defs -Wl,--unresolved-symbols=ignore-all \
             -o "$out/libdyn.so" "$out/dyn.o" &&
           gcc "${cflags[@]}" -fPIE -pie "$src/driver.c" "$src/trampoline.S" \
             -L"$out" -ldyn -Wl,-rpath,"$out" -ldl -o "$out/dynstack_test" ;;
    esac || { fail "linking ($cm)"; continue; }
    line=$("$out/dynstack_test" "$mode" "$seed" | tee "$out/log" | tail -1)
    status=${PIPESTATUS[0]}
    grep '^FAIL' "$out/log" | head -20 | sed "s/^/  seed $seed $cm: /"
    if [[ $line =~ ^dynstack:\ ([0-9]+)\ checks,\ ([0-9]+)\ failures$ ]]; then
      checks=$((checks + BASH_REMATCH[1])); failures=$((failures + BASH_REMATCH[2]))
      echo "  seed $seed $cm: $line"
      [ "$status" -eq 0 ] || [ "${BASH_REMATCH[2]}" -ne 0 ] || fail "driver exit status $status ($cm)"
    else
      fail "driver crashed or printed no summary ($cm, status $status)"
      tail -3 "$out/log"
    fi
  done
done
lxa_compare "$tmp" || fail "direct objects differ from as's"
echo "dynstack: $checks checks, $failures failures"
[ "$failures" -eq 0 ]
