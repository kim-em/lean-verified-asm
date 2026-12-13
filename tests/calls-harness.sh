#!/usr/bin/env bash
# The calls and varargs harnesses: generate random signatures and variadic functions with
# `lake exe calls-harness`, compile them with GCC (12 or later) against tests/calls/, run, and
# check that the classifier's predictions match GCC in both call directions and through
# va_arg.
#   [CC=gcc-13] tests/calls-harness.sh [quick|long] [SEED]
#   [CC=clang-15] tests/calls-harness.sh clang [SEED]
# `clang` mode looks for unflagged GCC/Clang differences: it keeps only the signatures whose
# layout depends on no GCC-compatibility rule (CallLayout.gccOnly), compiles with Clang, and
# expects every check to pass. It is a discovery tool, not part of CI.
# Each failing check prints a line `FAIL <test>: <what>`; the generated C has the prediction of
# each test as a comment.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-quick}
seed=${2:-1}
case "$mode" in
  quick) count=300; vcount=150 ;;
  long) count=4000; vcount=2000 ;;
  clang) count=4000; vcount=2000 ;;
  *) echo "usage: $0 [quick|long|clang] [SEED]" >&2; exit 2 ;;
esac
genflags=()
. tests/elf/lib.sh
# CALLS_HARNESS_DIR keeps the generated files for debugging. It must not exist yet or be
# empty: the harness never deletes anything there.
if [ -n "${CALLS_HARNESS_DIR:-}" ]; then
  tmp=$CALLS_HARNESS_DIR
  if [ -e "$tmp" ] && [ -n "$(ls -A "$tmp")" ]; then
    echo "calls-harness: CALLS_HARNESS_DIR ($tmp) is not empty" >&2; exit 2
  fi
  mkdir -p "$tmp"
else tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT; fi
if [ "$mode" = clang ]; then
  cc=${CC:-clang}; genflags=(--psabi-only)
else
  cc=${CC:-gcc}
  # The classifier follows GCC 12 and later, which ignore zero-width bit-fields of structures.
  major=$("$cc" -dumpversion | cut -d. -f1)
  if [ "$major" -lt 12 ]; then
    echo "calls-harness: needs GCC 12 or later ($cc is GCC $major)" >&2; exit 2
  fi
fi
cflags=(-O2 -w -Wno-psabi -std=gnu11 -fno-strict-aliasing -Itests/calls)
# build DIR [--mutate]: generate and link DIR/harness.
build() {
  local tmp=$1; shift
  lake exe calls-harness "${genflags[@]}" "$@" "$tmp" "$seed" "$count" "$vcount"
objs=(); pids=()
for c in "$tmp"/*.c tests/calls/harness.c; do
  o="$tmp/$(basename "$c" .c).o"
  "$cc" "${cflags[@]}" -c "$c" -o "$o" 2>"$o.log" &
  objs+=("$o"); pids+=($!)
done
for i in "${!pids[@]}"; do
  if ! wait "${pids[$i]}"; then
    grep -v 'note:' "${objs[$i]}.log" | head -20 >&2; echo "calls-harness: gcc failed" >&2; exit 1
  fi
done
lxa_as "$tmp/vfuns.s" "$tmp/vfuns.o"
"$cc" -c tests/calls/stubs.S -o "$tmp/stubs.o"
"$cc" "${objs[@]}" "$tmp/vfuns.o" "$tmp/stubs.o" -o "$tmp/harness"
}
# The checks must catch a wrong layout in every direction.
if [ "$mode" = quick ]; then
  count=20; vcount=20
  mkdir -p "$tmp/mutated"
  build "$tmp/mutated" --mutate
  out=$("$tmp/mutated/harness" || true)
  for d in 'A:' 'B:' 'va[0-9]*:'; do
    if ! grep -q "^FAIL call[0-9]*$d\|^FAIL $d" <<<"$out"; then
      echo "calls-harness: the mutated layout went undetected ($d)" >&2; exit 1
    fi
  done
  echo "calls-harness: mutated layout detected ($(grep -c '^FAIL' <<<"$out") failures)"
  count=300; vcount=150
fi
build "$tmp"
"$tmp/harness"
lxa_compare "$tmp"
