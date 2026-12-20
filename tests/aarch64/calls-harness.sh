#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# AArch64 calls and varargs harness, and the milestone-17 acceptance test (milestone 17, step
# 17.9; the CI step "AArch64: calls and varargs harness"). For each seed: generate random
# signatures, the boundary ones and the acceptance ones with a64-calls-harness (the host build,
# run natively), compile the C with the AArch64 `gcc` on PATH (GCC 13 or later), assemble the
# generated functions with `as --fatal-warnings`, link them -pie with tests/aarch64/calls/, run
# the result under `${LXA_EXEC:-}` (the oracle's refusals and locations, directions A, R, B and
# C, every layout against GCC), and check every unwind row of every generated function against
# its instructions (check_cfi.py, with each call's writable ranges, which also checks sp's
# alignment at every instruction boundary). In quick mode, first check_cfi's self-tests, then
# every mutation of `a64-calls-harness --mutate` must be caught in each direction it affects.
#
# Under QEMU (LXA_EXEC set) nothing is skipped: QEMU never faults on a misaligned sp (step
# 17.0a's probe 3), so the harness checks sp's alignment explicitly at every stub and GCC-side
# entry, and check_cfi.py statically at every instruction boundary.
#
#   tests/aarch64/calls-harness.sh [quick|long] [SEED...]    (arm64; default: quick, seed 1)
#   PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/calls-harness.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
mode=${1:-quick}; shift || true
seeds=("$@"); [ ${#seeds[@]} -eq 0 ] && seeds=(1)
case "$mode" in
  quick) count=150 ;;
  long) count=2000 ;;
  *) echo "usage: $0 [quick|long] [SEED...]" >&2; exit 2 ;;
esac
read -r -a exec_prefix <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "calls: on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)"
  exit 2
fi
major=$(gcc -dumpversion | cut -d. -f1)
if [ "$major" -lt 13 ]; then
  echo "calls: needs GCC 13 or later (gcc is GCC $major)" >&2; exit 2
fi
lake build a64-calls-harness >/dev/null || { echo "calls: build failed"; exit 2; }
gen=$PWD/.lake/build/bin/a64-calls-harness
dir=tests/aarch64/calls
cfi=tests/aarch64/frames/check_cfi.py
# CALLS_HARNESS_DIR keeps the generated files for debugging; it must be empty or not exist.
if [ -n "${CALLS_HARNESS_DIR:-}" ]; then
  tmp=$CALLS_HARNESS_DIR
  if [ -e "$tmp" ] && [ -n "$(ls -A "$tmp")" ]; then
    echo "calls: CALLS_HARNESS_DIR ($tmp) is not empty" >&2; exit 2
  fi
  mkdir -p "$tmp"
else tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT; fi
timeout_s=${LXA_CALLS_TIMEOUT:-900}
cflags=(-O2 -std=gnu11 -fno-strict-aliasing -w -Wno-psabi -I"$dir")
echo "gcc: $(command -v gcc): $(gcc --version | head -1)"
echo "as: $(command -v as): $(as --version | head -1)"
gcc -c -o "$tmp/stubs.o" "$dir/stubs.S"
gcc "${cflags[@]}" -fPIE -c -o "$tmp/harness.o" "$dir/harness.c"

# build OUT SEED COUNT [--mutate M]: generate, compile, assemble and link OUT/calls_test, which
# must be a PIE in the loader's view (tests/aarch64/elf_view.py check: no TEXTREL, a stack that
# is exactly RW).
build() {
  local out=$1 seed=$2 n=$3; shift 3
  mkdir -p "$out"
  "$gen" "$@" "$out" "$seed" "$n" > "$out/gen.log" || { cat "$out/gen.log"; return 1; }
  local objs=() pids=() c o i
  for c in "$out"/*.c; do
    o=${c%.c}.o
    gcc "${cflags[@]}" -fPIE -c -o "$o" "$c" 2> "$o.log" & pids+=($!); objs+=("$o")
  done
  for i in "${!pids[@]}"; do
    if ! wait "${pids[$i]}"; then
      echo "calls: gcc rejects $(basename "${objs[$i]%.o}").c:"
      grep -v 'note:' "${objs[$i]}.log" | head -20
      return 1
    fi
  done
  as --fatal-warnings -o "$out/gen.o" "$out/gen.s" 2> "$out/as.err" ||
    { echo "calls: as rejects gen.s:"; head -5 "$out/as.err"; return 1; }
  # gen.o must carry the printer's stack note (elf_view.py stacknote: one empty .note.GNU-stack, no flags).
  python3 -I tests/aarch64/elf_view.py stacknote "$out/gen.o" || return 1
  gcc -pie -o "$out/calls_test" "${objs[@]}" "$out/gen.o" "$tmp/harness.o" "$tmp/stubs.o" &&
    python3 -I tests/aarch64/elf_view.py check "$out/calls_test" pie
}

# run OUT: run OUT/calls_test into OUT/run.log; its status.
run() {
  local st=0
  timeout "$timeout_s" "${exec_prefix[@]}" "$1/calls_test" > "$1/run.log" 2>&1 || st=$?
  [ $st -eq 124 ] && echo "timed out after $timeout_s s" >> "$1/run.log"
  return $st
}

fail=0
if [ "$mode" = quick ]; then
  python3 "$cfi" --self-test || fail=1
  # Each mutation, and the directions it must be caught in (FAIL lines of A<k>, R<k>, B<k>,
  # C<k> tests and the oracle O; patterns of their own for the by-reference copies and for the
  # entry sp checks of each direction's callee, sp-A sp-B sp-C, of the generated variadic
  # callee, sp-E, and of the oracle's replayed callee, sp-O, which under QEMU must be the
  # explicit checks; and save-C for direction C's comparison of the GP save area with the
  # entry registers).
  muts=(
    "swap67:A R B" "stackMove:A R B C" "noPair:A R B C" "grOffs:C" "x8ToX0:A R B C"
    "naturalAlign:A R B C" "emptySlot:O A R B C" "hfaDropZero:O" "hfaCountZero:O A R B"
    "hfaUnpadded:O A R B" "noCopy:copy-named copy-unnamed" "spSkew:sp-A sp-B sp-C sp-E sp-O"
    "resX7:A R B C" "saveX7:save-C" "refusePadding:O" "zwUnionSkew:O A R B C")
  for entry in "${muts[@]}"; do
    m=${entry%%:*}; want=${entry#*:}
    out=$tmp/mut-$m
    build "$out" 1 10 --mutate "$m" || { fail=1; continue; }
    run "$out" || true
    missed=()
    for d in $want; do
      case $d in
        copy-named|copy-unnamed)
          pat="^FAIL B[0-9]+: by-reference ${d#copy-} argument [0-9]+: the original's address" ;;
        O) pat="^FAIL O: " ;;
        save-C) pat="^FAIL C[0-9]+: entry register x7 not in the GP save area" ;;
        # Natively the callee's first sp access may fault first (SIGBUS, signal 7) instead.
        # The generated variadic callee's entry (C) and the oracle's replayed GCC callee.
        sp-E)
          if [ -n "${LXA_EXEC:-}" ]; then
            pat="^FAIL C[0-9]+: sp not 16-byte aligned at the generated callee's entry"
          else pat="^FAIL C[0-9]+: (sp not 16-byte aligned at the generated callee's entry|signal 7 )"; fi ;;
        sp-O) pat="^FAIL O: sp not 16-byte aligned at the replayed callee's entry" ;;
        sp-?)
          if [ -n "${LXA_EXEC:-}" ]; then pat="^FAIL ${d#sp-}[0-9]+: sp not 16-byte aligned at "
          else pat="^FAIL ${d#sp-}[0-9]+: (sp not 16-byte aligned at |signal 7 )"; fi ;;
        *) pat="^FAIL $d[0-9]+: " ;;
      esac
      grep -Eq "$pat" "$out/run.log" || missed+=("$d")
    done
    if [ ${#missed[@]} -gt 0 ]; then
      echo "calls: mutation $m went undetected in: ${missed[*]}"; fail=1
    else
      echo "calls: mutation $m detected in $want ($(grep -c '^FAIL' "$out/run.log") failures)"
    fi
  done
fi
for seed in "${seeds[@]}"; do
  out=$tmp/$seed
  echo -n "seed $seed: "
  build "$out" "$seed" "$count" || { fail=1; continue; }
  cat "$out/gen.log"
  st=0; run "$out" || st=$?
  if [ $st -ne 0 ] || ! tail -n 1 "$out/run.log" | grep -Eq '^[0-9]+ checks, 0 failures$'; then
    echo "FAIL (exit $st):"
    grep -m 30 -E '^FAIL|timed out' "$out/run.log" || tail -n 30 "$out/run.log"
    fail=1
  else
    grep -m 20 '^O: ' "$out/run.log" | sed 's/^/  /'
    grep '^oracle: ' "$out/run.log"
    tail -n 1 "$out/run.log"
  fi
  # Every generated function's unwind rows, with its calls' writable ranges and results.
  python3 "$cfi" --functions 'gen_[abc][0-9]+' --names "$out/gen.names" --args-file "$out/gen.cfi" \
    "$out/gen.o" || fail=1
done
[ $fail -eq 0 ] && echo "calls: ok"
exit $fail
