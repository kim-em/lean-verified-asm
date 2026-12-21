#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The ordering gate, 8 bytes (milestone 20, step 20.20a; PLAN.md, *Testing*, "Atomics";
# docs/ASM-aarch64.md, "The ordering gate"), the launcher of litmus.c:
#   tests/aarch64/atomics/litmus.sh [fixtures]                                     (arm64)
#   PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/atomics/litmus.sh
# under docs/AARCH64-TOOLCHAIN.md's conventions, as run.sh.
#
# What is proved is not tested here: each kernel block is its key's row of the shape table
# (AArch64Asm.Atomic.Mapping, shape_eq). This gate checks what no proof reaches: that the CPU
# orders those instructions as the C11 orders require.
#
# Roster (tests/A64AtomicsGen.lean, `ltests`; the writer stores data then the flag, the reader
# loads the flag then the data; each SB thread stores its location and loads the other's):
#   MP  mp.sl@baseline (str; stlr / ldar; ldr), mp.sl@rcpc (str; stlr / ldapr; ldr),
#       mp.xf@baseline (str; exclusive exchange release / exclusive fetch_add(0) acquire; ldr),
#       mp.xf@lse (str; swpl / ldadda; ldr), mp.f@baseline (str; dmb ish; str / ldr; dmb ishld; ldr)
#   SB  sb.sc@baseline (stlr; ldar), sb.x@baseline (seq_cst exclusive exchange; ldar),
#       sb.x@lse (swpal; ldar), sb.f@baseline (str; dmb ish; ldr)
#   the matched relaxed controls mp.plain@baseline (str; str / ldr; ldr), first in the MP batch,
#   and sb.plain@baseline (str; ldr), first in the SB batch, all on one CPU pair.
# Settings (docs/ASM-aarch64.md): K 4096, a shuffled order with stride 31, reader warm-up,
# 64-byte lines; the reader delay 0:256 for MP and 0:0 for SB. Before each test's rounds, in the
# same engine process, litmus.c's known-answer passes run its kernels and the tally
# single-threaded (litmus.c, `known`).
# Acceptance (natively): every case and control exactly one result of exactly N = 2^20
# instances (2^12 under QEMU), its histogram summing to N, within its deadline, from this run
# (a fresh directory). A case passes with no forbidden outcome (MP 1 0, SB 0 0)
# and its control's relaxed outcome observed. Any forbidden outcome FAILs. A control that
# observed nothing makes its MP cases INSENSITIVE (informational, said in the summary) and its
# SB cases FAIL. Under QEMU (the local gate, nightly; -cpu neoverse-n1, which has LSE and
# LRCPC) the run is a smoke test: the known answers and complete results, no ordering verdict.
# Required cases: all of the roster. Natively a case whose feature /proc/cpuinfo lacks
# (`atomics` for @lse, `lrcpc` for @rcpc) is NOT RUN, which is not evidence.
# Timeouts: 120 s per case or control from its engine process's launch (`timeout`, which stops
# a round that never returns, and litmus.c -t from its start); either is not evidence. Every
# engine run gets the same CPU pair, the first two this launcher may run on.
# Exit status: 0 pass; 4 a verdict failed (a forbidden outcome, an insensitive SB control, a
# known-answer pass); 3 not evidence (a missing, partial or short result, a missing control, a
# feature not run, a timeout, a round not evidence), which wins over 4 (both are reported),
# except for a case whose known answers failed, which ran nothing; 2 usage or harness error.
# Fixtures (`litmus.sh fixtures`): each runs this launcher with LITMUS_FIXTURES=1 and one input,
# and requires its verdict line and exit status. LITMUS_RESULTS_FIXTURE="CASE:FILE ..." replaces
# each CASE's result with FILE's lines: `forbidden` (a forbidden outcome, sensitive control: 4),
# `forbidden-quiet` (the same with an insensitive control: 4), `sb-quiet` (an insensitive SB
# control: 4), `mp-quiet` (an insensitive MP control, the SB results fixed clean: 0 and the
# summary line), `short` (a short
# count: 3), `nocontrol` (the MP control's result removed: 3). LITMUS_KERNEL_FIXTURE=reader:
# `kernel`, mp.sl@baseline's reader visiting instance K-1-j at step j: known-answer pass 3, 4.
# The first four need the ordering verdict and run natively only. The children's summary lines
# go to stdout only, never to GITHUB_STEP_SUMMARY.
# Trusted base: this launcher and the generator (outside the proved blocks: the kernels' loop);
# the project's printer, GNU as and ld, GCC for litmus.c; litmus.c (the round protocol,
# sched_setaffinity, the visiting order, the tally); the Linux scheduler and the CPU or QEMU.
# Stopping rule: one complete run of the roster on the hosted arm job, with the known answers
# passing and every fixture giving its verdict and status.
set -uo pipefail
export LC_ALL=C
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
cd "$(dirname "$0")/../../.."
dir=tests/aarch64/atomics
. "$dir/lib.sh"
say() { echo "litmus: $*"; }
usage() { echo "usage: $dir/litmus.sh [fixtures]"; exit 2; }

read -r -a ex <<< "${LXA_EXEC:-}"
if [ ${#ex[@]} -gt 0 ] && [ "$(basename "${ex[0]}")" = qemu-aarch64 ]; then target=qemu N=4096
elif [ ${#ex[@]} -eq 0 ] && [ "$(uname -m)" = aarch64 ]; then target=native N=1048576
else say "run natively on arm64, or with LXA_EXEC=\"qemu-aarch64 -L SYSROOT\""; exit 2; fi
MPC=mp.plain@baseline SBC=sb.plain@baseline
# The CPU pair, chosen once for every engine run: the first two CPUs this process may run on.
pair=$(awk '/^Cpus_allowed_list/ { m = split($2, r, ",")
  for (i = 1; i <= m && k < 2; i++) { split(r[i], e, "-"); for (c = e[1]; c <= (e[2] == "" ? e[1] : e[2]) && k < 2; c++) p[k++] = c }
  print p[0] "," p[1] }' /proc/self/status)
[[ $pair =~ ^[0-9]+,[0-9]+$ ]] || { say "harness: fewer than two CPUs ($pair)"; exit 2; }
MP="mp.sl@baseline mp.sl@rcpc mp.xf@baseline mp.xf@lse mp.f@baseline"
SB="sb.sc@baseline sb.x@baseline sb.x@lse sb.f@baseline"

if [ "${1:-}" = fixtures ]; then
  [ $# -eq 1 ] || usage
  fx=$(mktemp -d "${TMPDIR:-/tmp}/a64-litmus-fx.XXXXXX"); trap 'rm -rf "$fx"' EXIT
  # line CASE N C00 C01 C10: a result whose 11 bin makes the histogram sum to N.
  line() { echo "LITMUS $1 n=$2 00:$3 01:$4 10:$5 11:$(($2 - $3 - $4 - $5)) cpus=$pair"; }
  line mp.sl@baseline $N 100 100 5 > "$fx/forbidden"
  line $MPC $N 100 100 7 > "$fx/mploud"
  line $MPC $N 100 100 0 > "$fx/mpquiet"
  line $SBC $N 0 100 100 > "$fx/sbquiet"
  line mp.sl@baseline $((N / 2)) 100 100 0 > "$fx/short"
  : > "$fx/empty"
  # mp-quiet's SB results, fixed so that its status does not depend on the live SB batch.
  sbok="$SBC:sbloud"; line $SBC $N 9 100 100 > "$fx/sbloud"
  for c in $SB; do line "$c" $N 0 100 100 > "$fx/ok-$c"; sbok+=" $c:ok-$c"; done
  st=0
  while IFS='|' read -r f nat want re rfix kfix; do
    if [ "$nat" = 1 ] && [ $target != native ]; then say "fixture $f: not run under QEMU (no ordering verdict)"; continue; fi
    rf=""; for p in $rfix; do rf+=" ${p%%:*}:$fx/${p#*:}"; done
    out=$(LITMUS_FIXTURES=1 LITMUS_RESULTS_FIXTURE="$rf" LITMUS_KERNEL_FIXTURE="$kfix" env -u GITHUB_STEP_SUMMARY "$self" < /dev/null 2>&1); s=$?
    if [ "$s" = "$want" ] && grep -qE -- "$re" <<< "$out"; then say "fixture $f: exit $s, $(grep -m1 -E -- "$re" <<< "$out")"
    else say "fixture $f: FAILED: exit $s (want $want), verdict /$re/ $(grep -cE -- "$re" <<< "$out") times"; tail -5 <<< "$out"; st=4; fi
  done <<EOF
forbidden|1|4|^FAIL mp.sl@baseline: forbidden outcome|mp.sl@baseline:forbidden $MPC:mploud|
forbidden-quiet|1|4|^FAIL mp.sl@baseline: forbidden outcome|mp.sl@baseline:forbidden $MPC:mpquiet|
sb-quiet|1|4|^FAIL sb.sc@baseline: insensitive|$SBC:sbquiet|
mp-quiet|1|0|^litmus: informational: insensitive:|$MPC:mpquiet $sbok|
short|0|3|^NOT EVIDENCE mp.sl@baseline: short count|mp.sl@baseline:short|
nocontrol|0|3|^NOT EVIDENCE $MPC: missing|$MPC:empty|
kernel|0|4|^FAIL mp.sl@baseline: known-answer pass 3||reader
EOF
  [ $st = 0 ] && say "fixtures: all gave their verdicts and statuses ($target)"
  exit $st
fi
[ $# -eq 0 ] || usage
rfix=${LITMUS_RESULTS_FIXTURE:-} kfix=${LITMUS_KERNEL_FIXTURE:-}
[ -z "${rfix// /}$kfix" ] || [ "${LITMUS_FIXTURES:-}" = 1 ] ||
  { say "LITMUS_RESULTS_FIXTURE and LITMUS_KERNEL_FIXTURE need LITMUS_FIXTURES=1"; exit 2; }

lake build a64-atomics-gen > /dev/null || { say "the generator does not build"; exit 2; }
out=$(mktemp -d "${TMPDIR:-/tmp}/a64-litmus.XXXXXX"); trap 'rm -rf "$out"' EXIT
.lake/build/bin/a64-atomics-gen "$out" || { say "the generator failed"; exit 2; }
# shellcheck disable=SC2086
[ "$(cut -d' ' -f1 "$out/litmus.txt" | sort)" = "$(printf '%s\n' $MP $SB $MPC $SBC | sort)" ] ||
  { say "harness: litmus.txt is not the roster"; exit 2; }
awk '{ print "kern " $3 ";"; if ($4 != $3) print "kern " $4 ";"
       t = t sprintf("  {\"%s\", %d, {%s, %s}},\n", $1, $2 == "mp", $3, $4) }
     END { printf "static const struct test TESTS[] = {\n%s};\n", t }' "$out/litmus.txt" > "$out/litmus_table.h"
case $kfix in
  "") ;;
  reader) atomics_mutate "$out/litmus.s" "$(awk '$1 == "mp.sl@baseline" { print $4 }' "$out/litmus.txt")" \
            's/ldr x26, \[x21\], #8$/sub x26, x22, #1' ;;
  *) say "unknown kernel fixture $kfix"; exit 2 ;;
esac || { say "fixture $kfix: the edit does not apply"; exit 2; }
as --fatal-warnings -o "$out/kernels.o" "$out/litmus.s" &&
  gcc -O2 -Wall -Werror -fPIE -I "$out" -c -o "$out/litmus.o" "$dir/litmus.c" &&
  gcc -pie -pthread -o "$out/litmus" "$out/litmus.o" "$out/kernels.o" ||
  { say "the engine does not build"; exit 2; }

res=$out/results failed=0 incomplete=0 skip=" " quiet=""
: > "$res"
if [ $target = native ]; then
  feats=$(grep -m1 '^Features' /proc/cpuinfo)
  say "native: $(uname -m), $feats"
  for c in $MP $SB; do
    case $c in
      *@lse) grep -qw atomics <<< "$feats" || { echo "NOT RUN $c: the CPU lacks atomics (FEAT_LSE)"; skip+="$c "; incomplete=1; } ;;
      *@rcpc) grep -qw lrcpc <<< "$feats" || { echo "NOT RUN $c: the CPU lacks lrcpc (FEAT_LRCPC)"; skip+="$c "; incomplete=1; } ;;
    esac
  done
else
  ex+=(-cpu neoverse-n1)
  say "QEMU: $("${ex[0]}" --version | head -1), -cpu neoverse-n1; a smoke run, no ordering verdict"
fi
# batch DELAY CONTROL CASES...: one engine run per test, the control first, each under its own
# timeout, its lines appended to the results.
batch() {
  local d=$1 c s; shift
  for c in "$@"; do
    case $skip in *" $c "*) continue ;; esac
    timeout 120 ${ex[@]+"${ex[@]}"} "$out/litmus" -cpus "$pair" -n $N -t 120 -delay "$d" "$c" > "$out/one"; s=$?
    cat "$out/one" >> "$res"
    case $s in
      0) ;;
      4) grep '^FAIL' "$out/one"; failed=1; skip+="$c " ;;
      3) grep '^NOT EVIDENCE' "$out/one"; incomplete=1 ;;
      124) echo "NOT EVIDENCE $c: timeout after 120 s"; incomplete=1 ;;
      *) say "harness error: the engine exited $s on $c"; exit 2 ;;
    esac
  done
}
# shellcheck disable=SC2086
batch 0:256 $MPC $MP
# shellcheck disable=SC2086
batch 0:0 $SBC $SB
for p in $rfix; do
  [ -r "${p#*:}" ] || { say "harness: no fixture file ${p#*:}"; exit 2; }
  awk -v c="${p%%:*}" '!($1 == "LITMUS" && $2 == c)' "$res" > "$res.t" && cat "${p#*:}" >> "$res.t" && mv "$res.t" "$res"
done
grep -E '^(KNOWN|LITMUS) ' "$res"

# usable CASE: n and o (the four outcome counts) from CASE's one complete result: exactly one
# line, every field well formed (canonical decimals, each bin at most N), on the pair, exactly
# N instances, a histogram summing to N. Otherwise 1, with why it is not evidence.
usable() {
  local l k
  l=$(awk -v c="$1" '$1 == "LITMUS" && $2 == c' "$res")
  k=$(grep -c . <<< "$l")
  [ "$k" != 0 ] || { why=missing; return 1; }
  [ "$k" = 1 ] || { why="reported $k times"; return 1; }
  local v='(0|[1-9][0-9]*)'
  [[ "$l" =~ ^LITMUS\ [^\ ]+\ n=$v\ 00:$v\ 01:$v\ 10:$v\ 11:$v\ cpus=([0-9]+,[0-9]+)$ ]] ||
    { why="malformed result: $l"; return 1; }
  n=${BASH_REMATCH[1]} o=("${BASH_REMATCH[@]:2:4}")
  [ "${BASH_REMATCH[6]}" = "$pair" ] || { why="ran on cpus=${BASH_REMATCH[6]}, not the pair $pair"; return 1; }
  for k in "${o[@]}"; do [ ${#k} -le ${#N} ] && [ "$k" -le $N ] || { why="a bin of $k exceeds $N"; return 1; }; done
  [ "$n" = $N ] || { why="short count $n of $N"; return 1; }
  k=$((o[0] + o[1] + o[2] + o[3]))
  [ "$k" = "$n" ] || { why="its histogram covers $k of $n instances"; return 1; }
}
# judge KIND CONTROL CASES...: each case's verdict line (KIND mp or sb: the forbidden bin, 2 or 0).
judge() {
  local kind=$1 ctl=$2 cok=0 cr=0 c f fb; shift 2
  fb=$([ "$kind" = mp ] && echo 2 || echo 0)
  case $skip in
    *" $ctl "*) ;;  # its known answers failed (reported): the control is unavailable
    *) if usable "$ctl"; then cok=1 cr=${o[$fb]}; else echo "NOT EVIDENCE $ctl: $why"; incomplete=1; fi ;;
  esac
  for c in "$@"; do
    case $skip in *" $c "*) continue ;; esac
    usable "$c" || { echo "NOT EVIDENCE $c: $why"; incomplete=1; continue; }
    f=${o[$fb]}
    if [ $target = qemu ]; then echo "SMOKE $c: $n instances ($f forbidden-shaped, no verdict under QEMU)"
    elif [ "$f" != 0 ]; then echo "FAIL $c: forbidden outcome, $f of $n instances"; failed=1
    elif [ $cok = 0 ]; then echo "NOT EVIDENCE $c: its control $ctl is unavailable"; incomplete=1
    elif [ "$cr" != 0 ]; then echo "PASS $c: no forbidden outcome in $n; $ctl observed $cr"
    elif [ "$kind" = mp ]; then echo "INSENSITIVE $c: $ctl observed nothing (informational)"; quiet+=" $c"
    else echo "FAIL $c: insensitive: $ctl observed nothing"; failed=1; fi
  done
}
# shellcheck disable=SC2086
judge mp $MPC $MP
# shellcheck disable=SC2086
judge sb $SBC $SB
if [ -n "$quiet" ]; then
  m="informational: insensitive:$quiet ($MPC observed no relaxed message passing on this run)"
  say "$m"; [ -z "${GITHUB_STEP_SUMMARY:-}" ] || echo "litmus: $m" >> "$GITHUB_STEP_SUMMARY"
fi
st=0; [ $failed = 0 ] || st=4; [ $incomplete = 0 ] || st=3
case $st in
  0) say "PASS ($target)" ;;
  4) say "FAIL ($target)" ;;
  *) say "NOT EVIDENCE ($target)$([ $failed = 0 ] || echo ", and a verdict FAILED")" ;;
esac
exit $st
