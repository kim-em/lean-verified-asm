#!/usr/bin/env bash
# The calls and varargs harnesses: generate random signatures and variadic functions with
# `lake exe calls-harness`, compile them with GCC against tests/calls/, run, and check that
# the classifier's predictions match GCC in both call directions and through va_arg.
#   tests/calls-harness.sh [quick|long] [SEED]
# Each failing check prints a line `FAIL <test>: <what>`; the generated C has the prediction of
# each test as a comment.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-quick}
seed=${2:-1}
case "$mode" in
  quick) count=300; vcount=150 ;;
  long) count=4000; vcount=2000 ;;
  *) echo "usage: $0 [quick|long] [SEED]" >&2; exit 2 ;;
esac
# CALLS_HARNESS_DIR keeps the generated files for debugging.
if [ -n "${CALLS_HARNESS_DIR:-}" ]; then tmp=$CALLS_HARNESS_DIR; rm -rf "$tmp"; mkdir -p "$tmp"
else tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT; fi
lake exe calls-harness "$tmp" "$seed" "$count" "$vcount"
cflags=(-O2 -w -Wno-psabi -std=gnu11 -fno-strict-aliasing -Itests/calls)
objs=(); pids=()
for c in "$tmp"/*.c tests/calls/harness.c; do
  o="$tmp/$(basename "$c" .c).o"
  gcc "${cflags[@]}" -c "$c" -o "$o" 2>"$o.log" &
  objs+=("$o"); pids+=($!)
done
for i in "${!pids[@]}"; do
  if ! wait "${pids[$i]}"; then
    grep -v 'note:' "${objs[$i]}.log" | head -20 >&2; echo "calls-harness: gcc failed" >&2; exit 1
  fi
done
as --fatal-warnings "$tmp/vfuns.s" -o "$tmp/vfuns.o"
gcc -c tests/calls/stubs.S -o "$tmp/stubs.o"
gcc "${objs[@]}" "$tmp/vfuns.o" "$tmp/stubs.o" -o "$tmp/harness"
"$tmp/harness"
