#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The narrow atomics gate: ABI and execution, 1 to 8 bytes (milestone 20, step 20.20a; PLAN.md,
# *Testing*, "Atomics"; docs/ASM-aarch64.md, "The narrow atomics gate"):
#   tests/aarch64/atomics/run.sh [fixtures]                                        (arm64)
#   PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/atomics/run.sh
# under docs/AARCH64-TOOLCHAIN.md's conventions (the AArch64 `gcc` and `as` under their native
# names; AArch64 programs run under ${LXA_EXEC:-}).
#
# What is proved is not tested here: each block's code is its key's row of the shape table
# (AArch64Asm.Atomic.Mapping, shape_eq), with the features it needs and the byte offset of its
# first feature instruction (checks_iff, firstFeatureByte_eq), for every roster key
# (AArch64Asm.Atomic.Roster). This gate checks what the proofs cannot reach: that GNU as, the
# loader, a separately compiled C caller under AAPCS64 and the CPU or QEMU agree with them.
#
# Roster. 87 function checks (tests/A64AtomicsGen.lean, `all`): per width 1, 2, 4 and 8, one
# function per lowering family, 21 a width (below), and the three fences (relaxed, acquire,
# seq_cst); 5 contended counters; the feature trap and its positive control.
#   baseline  ldr ldar str stlr xchg_x fadd_x fsub_x fand_x for_x fxor_x fnand_x cas_x casw_x
#   lse       swp ldadd ldadd_neg ldclr_mvn ldset ldeor cas
#   rcpc      ldapr
#   counters  fadd_x_8 cas_x_8 fadd_x_1 (baseline), ldadd_8 cas_8 (lse)
#   trap      ldadd_8 (`ldaddal`) under QEMU's cortex-a53, SIGILL at the function plus the shape
#             table's first-feature byte (0); its control under neoverse-n1 returns the value
# Required cases per target (each exactly once):
#   native (the hosted arm job): the 87 functions and the 5 counters; /proc/cpuinfo must list
#     `atomics` and `lrcpc`. The trap and the control run under `qemu-aarch64` (Ubuntu's
#     qemu-user) on PATH.
#   QEMU (LXA_EXEC's first word is qemu-aarch64: the local gate, nightly): cortex-a53 the
#     baseline functions and fences, the baseline counters and the trap; a64fx (LSE, no LRCPC)
#     the LSE functions and counters; neoverse-n1 the `ldapr` functions and the control.
# Acceptance (caller.c, all exact): two patterns per width, every byte nonzero and distinct; the
# full x0 of each function with a result, the object as plain C computes it, the 8 bytes either
# side of the object unchanged; compare-exchange match and mismatch with the result 0 or 1, the
# expected slot and its 8 bytes either side, each weak attempt checked before the next (at most
# 16); a fence returns with x19-x28 unchanged (caller.c's call stub); a counter's 4 threads complete
# exactly 50001 calls each (a compare-exchange counter's successes, apart from its attempts)
# and the object ends at exactly 200004 (68 at width 1) between intact canaries.
# Timeouts: 60 s per function batch, 120 s per counter, 30 s per trap run.
# Exit status: 0 pass; 4 a verdict failed (a wrong value, a changed canary or slot, a counter,
# a missing or misplaced SIGILL); 3 not evidence (a missing case, a timeout, a crash, a CPU
# lacking a feature), even with a failed verdict too (both are reported); 2 a usage or harness
# error.
# Fixtures (`run.sh fixtures`): each runs this launcher with one edit (LXA_ATOMICS_FIXTURE, only
# with LXA_ATOMICS_FIXTURES=1) and requires its verdict line and exit status: `value` (ldr_1
# widened to ldrh), `canary` (str_1 widened to strh), `slot` (cas_x_4's mismatch write-back
# removed), `counter` (fadd_x_8 adding 2v), `skipped` (a counter thread stopping at half),
# `notrap` (ldadd_8's ldaddal replaced by an exclusive loop), `wrongpc` (a nop before it),
# `missing` (ldr_1 dropped from the table).
# Trusted base: the generator's emission outside the proved blocks (the wrapper's `ret`, the
# GNU-stack note, the table); this launcher; GCC for caller.c, GNU as and ld, the project's
# printer; glibc, pthreads, the loader, the CPU or QEMU; caller.c and its expected values.
# Stopping rule: one complete run per target with every required case passing, and every
# fixture giving its verdict and status.
set -uo pipefail
export LC_ALL=C
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
cd "$(dirname "$0")/../../.."
dir=tests/aarch64/atomics
. "$dir/lib.sh"
say() { echo "a64-atomics: $*"; }

if [ "${1:-}" = fixtures ]; then
  [ $# -eq 1 ] || { echo "usage: $dir/run.sh [fixtures]"; exit 2; }
  st=0
  while read -r f want re; do
    out=$(LXA_ATOMICS_FIXTURES=1 LXA_ATOMICS_FIXTURE=$f "$self" 2>&1); s=$?
    if [ "$s" = "$want" ] && grep -qE -- "$re" <<< "$out"; then say "fixture $f: exit $s, $(grep -m1 -E -- "$re" <<< "$out")"
    else say "fixture $f: FAILED: exit $s (want $want), verdict /$re/ $(grep -cE -- "$re" <<< "$out") times"; tail -5 <<< "$out"; st=4; fi
  done <<'EOF'
value 4 ^FAIL ldr_1: wrong value
canary 4 ^FAIL str_1: canary changed
slot 4 ^FAIL cas_x_4: expected slot
counter 4 ^FAIL counter:fadd_x_8: counter total
skipped 4 ^FAIL counter:fadd_x_8: thread completions
notrap 4 ^FAIL trap:ldadd_8: no SIGILL
wrongpc 4 ^FAIL trap:ldadd_8: SIGILL at \+4, not \+0
missing 3 ^missing case ldr_1$
EOF
  [ $st = 0 ] && say "fixtures: all 8 gave their verdicts and statuses"
  exit $st
fi
[ $# -eq 0 ] || { echo "usage: $dir/run.sh [fixtures]"; exit 2; }
fixture=${LXA_ATOMICS_FIXTURE:-}
[ -z "$fixture" ] || [ "${LXA_ATOMICS_FIXTURES:-}" = 1 ] ||
  { say "LXA_ATOMICS_FIXTURE needs LXA_ATOMICS_FIXTURES=1"; exit 2; }

read -r -a ex <<< "${LXA_EXEC:-}"
if [ ${#ex[@]} -gt 0 ] && [ "$(basename "${ex[0]}")" = qemu-aarch64 ]; then target=qemu
elif [ ${#ex[@]} -eq 0 ] && [ "$(uname -m)" = aarch64 ]; then target=native
else say "run natively on arm64, or with LXA_EXEC=\"qemu-aarch64 -L SYSROOT\""; exit 2; fi

lake build a64-atomics-gen > /dev/null || { say "the generator does not build"; exit 2; }
out=$(mktemp -d "${TMPDIR:-/tmp}/a64-atomics.XXXXXX"); trap 'rm -rf "$out"' EXIT
.lake/build/bin/a64-atomics-gen "$out" || { say "the generator failed"; exit 2; }
cflags=()
case $fixture in
  "") ;;
  value) atomics_mutate "$out/atomics.s" lxa_ldr_1 's/ldrb w0/ldrh w0' ;;
  canary) atomics_mutate "$out/atomics.s" lxa_str_1 's/strb w1/strh w1' ;;
  slot) atomics_mutate "$out/atomics.s" lxa_cas_x_4 'd/^\tstr w10, \[x2\]$' ;;
  counter) atomics_mutate "$out/atomics.s" lxa_fadd_x_8 's/add x9, x0, x2$/add x9, x0, x2, lsl #1' ;;
  skipped) cflags=(-DLXA_FIXTURE_SKIP) ;;
  notrap) atomics_mutate "$out/atomics.s" lxa_ldadd_8 \
    's/ldaddal x2, x0, \[x1\]/1: ldaxr x0, [x1]\n\tadd x9, x0, x2\n\tstlxr w10, x9, [x1]\n\tcbnz w10, 1b' ;;
  wrongpc) atomics_mutate "$out/atomics.s" lxa_ldadd_8 $'i/ldaddal/\tnop' ;;
  missing) [ "$(grep -c '{"ldr_1",' "$out/atomics_table.h")" = 1 ] && sed -i '/{"ldr_1",/d' "$out/atomics_table.h" ;;
  *) say "unknown fixture $fixture"; exit 2 ;;
esac || { say "fixture $fixture: the edit does not apply"; exit 2; }
as --fatal-warnings -o "$out/atomics.o" "$out/atomics.s" &&
  gcc -O2 -Wall -Werror ${cflags[@]+"${cflags[@]}"} -fPIE -I "$out" -c -o "$out/caller.o" "$dir/caller.c" &&
  gcc -pie -pthread -o "$out/caller" "$out/caller.o" "$out/atomics.o" ||
  { say "the caller does not build"; exit 2; }

fams() { local f w; for f in "$@"; do for w in 1 2 4 8; do echo "${f}_$w"; done; done; }
base=$(fams ldr ldar str stlr xchg_x fadd_x fsub_x fand_x for_x fxor_x fnand_x cas_x casw_x; echo fence_relaxed fence_acquire fence_seq_cst)
lse=$(fams swp ldadd ldadd_neg ldclr_mvn ldset ldeor cas)
rcpc=$(fams ldapr)
required=() res=$out/results failed=0 incomplete=0
: > "$res"
# run SECONDS RUNNER... -- CALLER-ARGS: one caller run, its lines appended to the results; a
# timeout, a crash or a harness error is reported here.
run() {
  local t=$1 s; shift
  local -a r=(); while [ "$1" != -- ]; do r+=("$1"); shift; done; shift
  timeout "$t" ${r[@]+"${r[@]}"} "$out/caller" "$@" >> "$res"; s=$?
  case $s in
    0) ;;
    124) say "timeout after $t s: ${r[*]} caller $*"; incomplete=1 ;;
    2) say "harness error: ${r[*]} caller ${*:1:3}"; exit 2 ;;
    *) say "caller exited $s: ${r[*]} caller ${*:1:3}"; incomplete=1 ;;
  esac
}
# shellcheck disable=SC2086
if [ $target = native ]; then
  feats=$(grep -m1 '^Features' /proc/cpuinfo)
  m=0
  if grep -qw atomics <<< "$feats"; then m=$((m | 1)); else say "not run: the CPU lacks atomics (FEAT_LSE)"; fi
  if grep -qw lrcpc <<< "$feats"; then m=$((m | 2)); else say "not run: the CPU lacks lrcpc (FEAT_LRCPC)"; fi
  say "native: $(uname -m), $feats"
  required+=($base $lse $rcpc counter:{fadd_x_8,cas_x_8,fadd_x_1,ldadd_8,cas_8} trap:ldadd_8 control:ldadd_8)
  run 60 -- funcs 0 $base
  [ $((m & 1)) = 0 ] || run 60 -- funcs 1 $lse
  [ $((m & 2)) = 0 ] || run 60 -- funcs 2 $rcpc
  for c in fadd_x_8 cas_x_8 fadd_x_1; do run 120 -- counter $c; done
  if [ $((m & 1)) = 1 ]; then for c in ldadd_8 cas_8; do run 120 -- counter $c; done; fi
  if command -v qemu-aarch64 > /dev/null; then
    say "trap: $(qemu-aarch64 --version | head -1)"
    run 30 qemu-aarch64 -cpu cortex-a53 -- trap ldadd_8 1
    run 30 qemu-aarch64 -cpu neoverse-n1 -- trap ldadd_8 0
  else say "not run: no qemu-aarch64 on PATH for the trap"; fi
else
  say "QEMU: $("${ex[0]}" --version | head -1)"
  required+=($base $lse $rcpc counter:{fadd_x_8,cas_x_8,fadd_x_1,ldadd_8,cas_8} trap:ldadd_8 control:ldadd_8)
  run 60 "${ex[@]}" -cpu cortex-a53 -- funcs 0 $base
  for c in fadd_x_8 cas_x_8 fadd_x_1; do run 120 "${ex[@]}" -cpu cortex-a53 -- counter $c; done
  run 30 "${ex[@]}" -cpu cortex-a53 -- trap ldadd_8 1
  run 60 "${ex[@]}" -cpu a64fx -- funcs 1 $lse
  for c in ldadd_8 cas_8; do run 120 "${ex[@]}" -cpu a64fx -- counter $c; done
  run 60 "${ex[@]}" -cpu neoverse-n1 -- funcs 2 $rcpc
  run 30 "${ex[@]}" -cpu neoverse-n1 -- trap ldadd_8 0
fi

# The verdict: each required case exactly once, passed.
n=0
for c in "${required[@]}"; do
  k=$(grep -cE "^(PASS $c( |$)|FAIL $c: )" "$res")
  if [ "$k" = 0 ]; then echo "missing case $c"; incomplete=1
  elif [ "$k" != 1 ]; then say "harness: case $c reported $k times"; exit 2
  elif grep -q "^FAIL $c: harness" "$res"; then grep "^FAIL $c: " "$res"; exit 2
  elif grep -q "^FAIL $c: " "$res"; then grep "^FAIL $c: " "$res"; failed=1
  else n=$((n + 1)); fi
done
grep -E '^PASS (casw_x|counter:)' "$res"
# Not evidence (3) wins over a failed verdict (4): a run that did not finish proves nothing
# about what it left out. Both are reported.
st=0; [ $failed = 0 ] || st=4; [ $incomplete = 0 ] || st=3
case $st in
  0) say "PASS: $n of ${#required[@]} required cases ($target)" ;;
  4) say "FAIL: $n of ${#required[@]} required cases passed ($target)" ;;
  *) say "NOT EVIDENCE: $n of ${#required[@]} required cases passed ($target)$([ $failed = 0 ] || echo ", and a verdict FAILED")" ;;
esac
exit $st
