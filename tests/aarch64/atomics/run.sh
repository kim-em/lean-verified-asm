#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 atomics harness, 1 to 8 bytes (milestone 20, step 20.20a; generator
# tests/A64AtomicsGen.lean, matrix tests/aarch64/atomics/matrix.py):
#   tests/aarch64/atomics/run.sh [quick|long] [SEED...]                      (arm64; quick, seed 1)
#   PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/atomics/run.sh ...
# under docs/AARCH64-TOOLCHAIN.md's conventions: the AArch64 `gcc` and `as` under their native
# names, every AArch64 program run under `${LXA_EXEC:-}` and bounded by
# `timeout ${LXA_ATOMICS_TIMEOUT:-900}` (seconds), and LXA_A64_EXTRA_BIN (directories of `as` and
# `ld` under their native names, separated by spaces: the harness runs once more with each, first
# on PATH and given to `gcc -B`).
#
# Per seed, the generator writes the matrix's 942 rows (each a C11 operation, size, order pair and
# path: matrix.txt, which must equal both the checked-in tests/aarch64/atomics/matrix.txt and
# matrix.py's derivation from the C11 rules, byte for byte), each row's block as a function
# (atomics.s, with registers drawn from the seed), the forced weak failure and injected retry
# copies (atomics_forced.s, atomics_retry.s) and the driver's table. They are assembled with
# `as --fatal-warnings`, linked -pie with driver.c, call.S and trampoline.S, and run on each CPU:
#   - natively, the one CPU, whose AT_HWCAP (the driver's) must agree with /proc/cpuinfo's
#     Features on `atomics` and `lrcpc` (lib.sh's atomics_features);
#   - under QEMU (LXA_EXEC's first word's basename is qemu-aarch64), the models `-cpu help`
#     lists: quick, cortex-a53 (neither LSE nor LRCPC), a64fx (LSE) and neoverse-n1 (both), each
#     of which must be listed and report exactly those features; long, every listed model, at
#     least one per feature set.
# The driver's `single` (every check of driver.c, REPS 2, or 8 in long mode, after its 8 directed
# values) runs on every CPU, its `race` (M 2000 operations a thread, or LXA_ATOMICS_RACE_M, at
# least 64; long 20000) on the last quick model or natively, or in long mode on the first model of
# each feature set, and its `sigill` only under QEMU (D4), on each model lacking a feature, its
# report judged by `matrix.py sigill` (which refuses it unless it has exactly one line per row and
# the end line) against the expected mapping: its cases are ROW@MODEL, for each such model every
# row that must fault on it and every baseline row. Every driver run must exit 0. Each check's
# ledger lines must then satisfy `matrix.py join` against the CPUs the check ran on (the roster):
# every required case done on some CPU with exactly its check's evidence (the calls checked, per
# thread for a race, each the count the run's REPS and M give the case; the SIGILL report), and
# on every CPU of the roster one
# record of it, `done` where its path runs and the matching skip (`no-lse`, `no-rcpc`) where not;
# no failure, no duplicate, no unknown case, and natively under LXA_A64_REQUIRE_CPU_FEATURES
# (atomics,lrcpc: their names in /proc/cpuinfo; each must be present) no skip at all. Natively,
# sigill is not run and not joined.
#
# Every diagnostic that can fail the run names its claim, `[claim ID]` (docs/ASM-aarch64.md, "The
# claims and their controls"). Before the real run (on the first seed), the negative controls
# run: each breaks one claim and must be caught with that claim's id in its diagnostic (a control
# of several cases or checks: in each one's own, separated by `<|>`). They are mutants of single
# rows' functions (made by lib.sh's atomics_mutate on the assembly text) run through single, race
# or sigill, whose driver must exit 0 with the row's record; trampoline.S's block, which really moves sp; the driver's and
# the generator's self-tests of their own checks (LXA_ATOMICS_SELFTEST, LXA_ATOMICS_GEN_SELFTEST);
# broken ledgers, reports, matrices and claims tables given to the checks; and the feature
# checks given wrong features. Each is recorded with its diagnostic and printed `control NAME:
# caught`. Then `matrix.py claims` must find the claims table equal to the ids the sources name,
# every failure site tagged, and every control of run.sh caught by its own claim (the QEMU-only
# ones under QEMU; the atomicity controls, which depend on scheduling, may be reported instead).
set -uo pipefail
export LC_ALL=C
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
if [ -n "${LXA_A64_EXTRA_BIN:-}" ] && [ -z "${LXA_A64_ATOMICS_INNER:-}" ]; then
  abs=""
  for d in $LXA_A64_EXTRA_BIN; do
    a=$(cd "$d" 2>/dev/null && pwd -P) || { echo "a64-atomics: [harness] LXA_A64_EXTRA_BIN: no directory $d"; exit 2; }
    for t in as ld; do
      [ -x "$a/$t" ] || { echo "a64-atomics: [harness] LXA_A64_EXTRA_BIN: no executable $a/$t"; exit 2; }
    done
    abs="$abs $a"
  done
  st=0
  LXA_A64_ATOMICS_INNER=1 "$self" "$@" || st=$?
  for d in $abs; do
    s=0; LXA_A64_ATOMICS_INNER=1 LXA_A64_ATOMICS_DIR="$d" PATH="$d:$PATH" "$self" "$@" || s=$?
    [ $s -gt $st ] && st=$s
  done
  exit $st
fi
cd "$(dirname "$0")/../../.."
mode=${1:-quick}; shift || true
case $mode in
  quick) reps=2; race_m=${LXA_ATOMICS_RACE_M:-2000} ;;
  long) reps=8; race_m=${LXA_ATOMICS_RACE_M:-20000} ;;
  *) echo "usage: tests/aarch64/atomics/run.sh [quick|long] [SEED...]"; exit 2 ;;  # [harness]
esac
seeds=("$@"); [ ${#seeds[@]} -eq 0 ] && seeds=(1)
read -r -a ex <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "a64-atomics: on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)"
  exit 2  # [harness]
fi
B=()
[ -n "${LXA_A64_ATOMICS_DIR:-}" ] && B=("-B$LXA_A64_ATOMICS_DIR/")
cc() { gcc ${B[@]+"${B[@]}"} "$@"; }
if [ -n "${LXA_A64_ATOMICS_DIR:-}" ]; then
  for t in as ld; do
    got=$(command -v "$t") && got=$(cd "$(dirname "$got")" && pwd -P)
    [ "$got" = "$LXA_A64_ATOMICS_DIR" ] || { echo "a64-atomics: [harness] $t is $(command -v "$t"), not from $LXA_A64_ATOMICS_DIR"; exit 2; }
    "$LXA_A64_ATOMICS_DIR/$t" --version > /dev/null 2>&1 || { echo "a64-atomics: [harness] $LXA_A64_ATOMICS_DIR/$t does not run"; exit 2; }
    got=$(cc -print-prog-name="$t")
    [ "$got" = "$LXA_A64_ATOMICS_DIR/$t" ] || { echo "a64-atomics: [harness] gcc's $t is $got, not $LXA_A64_ATOMICS_DIR/$t"; exit 2; }
  done
fi
dir=tests/aarch64/atomics
. "$dir/lib.sh"
IFS=, read -r -a want_features <<< "${LXA_A64_REQUIRE_CPU_FEATURES:-}"
for f in ${want_features[@]+"${want_features[@]}"}; do
  case $f in atomics|lrcpc) ;; *) echo "a64-atomics: [harness] LXA_A64_REQUIRE_CPU_FEATURES: unknown feature $f (known: atomics lrcpc)"; exit 2 ;; esac
done

# The CPUs: under QEMU, models; natively, `native`.
qemu=""
if [ ${#ex[@]} -gt 0 ] && [ "$(basename "${ex[0]}")" = qemu-aarch64 ]; then qemu=${ex[0]}; fi
declare -A known=([cortex-a53]="0 0" [a64fx]="1 0" [neoverse-n1]="1 1")
if [ -n "$qemu" ]; then
  listed=$("$qemu" -cpu help | awk 'NR > 1 && NF == 1 { print $1 }')
  if [ "$mode" = quick ]; then
    cpus=(cortex-a53 a64fx neoverse-n1)
    for m in "${cpus[@]}"; do
      grep -qx -- "$m" <<< "$listed" || { echo "a64-atomics: [harness] $qemu lists no model $m (needed in quick mode)"; exit 2; }
    done
  else
    read -r -a cpus <<< "$(echo $listed)"
  fi
  echo "a64-atomics: $mode, seeds ${seeds[*]}, under $("$qemu" --version | head -1), models ${cpus[*]}"
else
  cpus=(native)
  echo "a64-atomics: $mode, seeds ${seeds[*]}, native ($(uname -m))"
fi
echo "as: $(command -v as): $(as --version | head -1)"
echo "gcc: $(command -v gcc)${B[*]:+ ${B[*]}}: $(gcc --version | head -1); as for gcc: $(cc -print-prog-name=as); ld for gcc: $(cc -print-prog-name=ld)"
lake build a64-atomics-gen >/dev/null || { echo "a64-atomics: [harness] build failed"; exit 2; }
gen=$PWD/.lake/build/bin/a64-atomics-gen
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
timeout_s=${LXA_ATOMICS_TIMEOUT:-900}
fail=0
bad() { echo "a64-atomics: FAIL: $*"; fail=1; }  # [relay] each caller's message is tagged
# control NAME caught|missed DIAGNOSTIC: a negative control's outcome and the diagnostic that
# caught it, recorded for the claims check (which requires the claim's id in it).
control() {
  printf '%s %s %s\n' "$1" "$2" "$(tr '\n' ' ' <<< "${3:-}")" >> "$tmp/controls"
  if [ "$2" = caught ]; then echo "control $1: caught (${3:-})" | cut -c1-220
  else echo "control $1: NOT CAUGHT (${3:-})" | cut -c1-260; fi
}
: > "$tmp/controls"
# on CPU PROGRAM ARGS...: run an AArch64 program on CPU, bounded.
on() {
  local c=$1; shift
  if [ "$c" = native ]; then timeout "$timeout_s" ${ex[@]+"${ex[@]}"} "$@"
  else timeout "$timeout_s" "${ex[@]}" -cpu "$c" "$@"; fi
}
# drive LOG CPU PROGRAM ARGS...: run the driver on CPU, its output in LOG; unless it exits 0,
# print the tagged diagnostic and return 1.
drive() {
  local log=$1 c=$2 st=0; shift 2
  on "$c" "$@" > "$log" 2>&1 || st=$?
  [ $st -eq 0 ] || { echo "[claim run.exit] ${*:2} on $c exited $st: $(tail -1 "$log" | cut -c1-120)"; return 1; }
}
# model_check CPU LSE RCPC: under QEMU, a known model must report its known features.
model_check() {
  [ -z "${known[$1]:-}" ] || [ "${known[$1]}" = "$2 $3" ] ||
    { echo "[claim run.models] model $1 reports LSE $2, LRCPC $3; expected ${known[$1]}"; return 1; }
}
# sets_check SETS...: long mode under QEMU must have run a model of every feature set (LSE, LRCPC).
sets_check() {
  local s st=0
  for s in 00 10 11; do
    [[ " $* " == *" $s "* ]] || { echo "[claim run.models] no model with LSE ${s:0:1}, LRCPC ${s:1:1}"; st=1; }
  done
  return $st
}
cc -fPIE -O2 -Wall -Wextra -Werror -c -o "$tmp/call.o" "$dir/call.S" || { echo "a64-atomics: [harness] call.S does not assemble"; exit 1; }
cc -fPIE -O2 -Wall -Wextra -Werror -c -o "$tmp/trampoline.o" "$dir/trampoline.S" || { echo "a64-atomics: [harness] trampoline.S does not assemble"; exit 1; }
objs="atomics atomics_forced atomics_retry"
# link DIR [BASE]: assemble DIR's .s files and link DIR/driver, taking any object DIR lacks from BASE.
link() {
  local d=$1 base=${2:-$1} o f srcs=()
  for o in $objs; do
    if [ -f "$d/$o.s" ]; then
      as --fatal-warnings -o "$d/$o.o" "$d/$o.s" 2> "$d/as.err" || { echo "as rejects $d/$o.s:"; head -5 "$d/as.err"; return 1; }
      srcs+=("$d/$o.o")
    else srcs+=("$base/$o.o"); fi
  done
  cc -fPIE -O2 -Wall -Wextra -Werror -I"$base" -c -o "$d/driver.o" "$dir/driver.c" &&
    cc -pie -pthread -o "$d/driver" "$d/driver.o" "$tmp/call.o" "$tmp/trampoline.o" "${srcs[@]}"
}
# The function name of row ID in the copy P (a, f or r).
fname() { local s=${2//.-/}; echo "lxa_${1}_${s//./_}"; }

# diags TEXT [N]: the first N (default all) diagnostic lines of a check's output, on one line.
diags() { grep -m"${2:-99}" -F 'FAIL' <<< "$1" | tr '\n' ' '; }  # [relay] not a site: it reads one

# The hwcap line of a driver log: "LSE RCPC".
hwcap() { awk 'NR == 1 && $1 == "#" { print $6, $8; exit }' "$1"; }

for seed in "${seeds[@]}"; do
  t=$tmp/s$seed; mkdir -p "$t"
  "$gen" "$seed" "$t" > "$t/gen.log" 2>&1 || { bad "seed $seed: the generator failed: $(tail -3 "$t/gen.log")"; continue; }  # [relay] the generator's diagnostic
  python3 -I "$dir/matrix.py" check "$dir/matrix.txt" "$t/matrix.txt" || { bad "seed $seed: the matrices differ"; continue; }  # [relay]
  link "$t" || { bad "[harness] seed $seed: the build failed"; continue; }
  export LXA_ATOMICS_SEED=$seed
  ref=neoverse-n1; [ -z "$qemu" ] && ref=native

  if [ "$seed" = "${seeds[0]}" ]; then
    # The negative controls (docs/ASM-aarch64.md, "The claims and their controls"): each breaks
    # one claim, and its diagnostic must name that claim (matrix.py claims checks it).
    # mutant NAME FILE ROW EDIT...: NAME's copy of FILE with ROW's function edited.
    mutant() {
      local name=$1 file=$2 id=$3; shift 3
      local m=$tmp/mut/$name p
      mkdir -p "$m"
      case $file in atomics.s) p=a ;; atomics_forced.s) p=f ;; atomics_retry.s) p=r ;; esac
      atomics_mutate "$t/$file" "$m/$file" "$(fname $p "$id")" "$@" || { control "$name" missed "the edit does not apply"; return 1; }
    }
    # failed LEDGER CHECK CASE: the reason of CASE's first failure in LEDGER, if any.
    # failed LEDGER CHECK CASE [CPU]: ... on CPU (default any).
    failed() { grep -m1 -E "^RUN $2 $3 ${4:-[^ ]+} fail " "$1" | cut -d' ' -f6-; }
    # expect NAME MODE CPU ROW (CHECK CASE)...: link the mutant, run the driver (MODE single,
    # race or sigill), which must exit 0 with the row's report whole (matrix.py report: every
    # case of the row once, done with the budget's evidence or failed; sigill: a whole report),
    # and require every listed failure. The diagnostic is each
    # case's own reason, separated by `<|>`: the claims check requires the claim in each.
    expect() {
      local name=$1 md=$2 c=$3 id=$4 m=$tmp/mut/$1 ok=1 why="" r st=0 rec; shift 4
      link "$m" "$t" || { control "$name" missed "does not build"; return; }
      case $md in
        sigill) on "$c" "$m/driver" sigill "$c" > "$m/sigill.log" 2>&1 || st=$?
                [ $st -ne 0 ] || python3 -I "$dir/matrix.py" sigill "$m/sigill.log" "$c" 0 0 > "$m/ledger" 2>/dev/null || st=$?
                rec=sigill ;;
        race) on "$c" "$m/driver" race "$c" "$race_m" "$id" > "$m/ledger" 2>&1 || st=$?; rec=race ;;
        *) on "$c" "$m/driver" single "$c" "$reps" "$id" > "$m/ledger" 2>&1 || st=$?; rec=single ;;
      esac
      [ $st -eq 0 ] || { control "$name" missed "the run exited $st: $(tail -1 "$m/ledger" | cut -c1-100)"; return; }
      if [ $rec != sigill ] && ! r=$(python3 -I "$dir/matrix.py" report "$m/ledger" "$id" $rec "$c" --reps "$reps" --race-m "$race_m"); then
        control "$name" missed "the row's report is not whole: $(head -1 <<< "$r")"; return
      fi
      while [ $# -gt 0 ]; do
        r=$(failed "$m/ledger" "$1" "$2" "$c")
        if [ -n "$r" ]; then why="${why:+$why <|> }$1 $2: $r"
        else ok=0; why="${why:+$why <|> }not $1 $2: $(grep -m1 -E "^RUN $1 $2 " "$m/ledger" | cut -d' ' -f5- | cut -c1-100)"; fi
        shift 2
      done
      if [ $ok = 1 ]; then control "$name" caught "$why"; else control "$name" missed "$why"; fi
    }
    w1=cas_weak.1.acq_rel.acquire.baseline w2=cas_weak.2.acq_rel.acquire.baseline
    s2=store.2.relaxed.-.baseline l4=load.4.relaxed.-.baseline a4=fetch_add.4.relaxed.-.lse
    b4=fetch_add.4.relaxed.-.baseline c4=cas_strong.4.relaxed.relaxed.baseline
    # single
    mutant load-sext atomics.s $l4 's/^\tldr w(\d+), /\tldrsw x\1, /1' &&
      expect load-sext single $ref $l4 single $l4
    mutant fetch-add-new atomics.s $a4 's/^(\tldadd (w\d+), (w\d+), \[x\d+\])$/\1\n\tadd \3, \3, \2/1' &&
      expect fetch-add-new single $ref $a4 single $a4
    mutant fetch-add-as-set atomics.s $a4 's/^\tldadd /\tldset /1' &&
      expect fetch-add-as-set single $ref $a4 single $a4
    mutant cas-no-writeback atomics.s $w1 'd/^\tstrb /1' &&
      expect cas-no-writeback single $ref $w1 canary "$w1@0@mismatch"
    mutant cas-no-writeback-forced atomics_forced.s $w1 'd/^\tstrb /2' &&
      expect cas-no-writeback-forced single $ref $w1 forced $w1
    mutant store-wide atomics.s $s2 's/^\tstrh /\tstr /1' &&
      expect store-wide single $ref $s2 canary "$s2@0@op"
    mutant cas-writeback-wide atomics.s $w1 's/^\tstrb (w\d+), /\tstr \1, /1' &&
      mutant cas-writeback-wide atomics_forced.s $w1 's/^\tstrb (w\d+), /\tstr \1, /2' &&
      expect cas-writeback-wide single $ref $w1 canary "$w1@0@mismatch" canary "$w1@0@weakfail"
    mutant cas-writeback-wide-h atomics.s $w2 's/^\tstrh (w\d+), /\tstr \1, /1' &&
      mutant cas-writeback-wide-h atomics_forced.s $w2 's/^\tstrh (w\d+), /\tstr \1, /2' &&
      expect cas-writeback-wide-h single $ref $w2 canary "$w2@0@mismatch" canary "$w2@0@weakfail"
    mutant writes-input atomics.s $l4 's/^(\tldr w\d+, \[(x\d+)\])$/\1\n\tadd \2, \2, #1/1' &&
      expect writes-input single $ref $l4 single $l4
    mutant sets-flags atomics.s $l4 's/^(\tldr (w\d+), \[x\d+\])$/\1\n\tcmp \2, \2/1' &&
      expect sets-flags single $ref $l4 single $l4
    # A block that really moves sp (trampoline.S), through call.S's capture.
    mkdir -p "$tmp/mut/sp-trampoline"
    on $ref "$t/driver" sptest $ref > "$tmp/mut/sp-trampoline/ledger" 2>&1
    r=$(failed "$tmp/mut/sp-trampoline/ledger" single sp-test)
    if [ -n "$r" ]; then control sp-trampoline caught "$r"; else control sp-trampoline missed "$(tail -1 "$tmp/mut/sp-trampoline/ledger")"; fi
    # A strong compare-exchange whose comparison ignores bit 1 (in the function and its retry copy).
    ign='s/^\tsubs wzr, (w\d+), (w\d+)$/\teor \1, \1, \2\n\ttst \1, #0xfffffffd\n\teor \1, \1, \2/1'
    mutant cas-ignore-bit1 atomics.s $c4 "$ign" && mutant cas-ignore-bit1 atomics_retry.s $c4 "$ign" &&
      expect cas-ignore-bit1 single $ref $c4 canary "$c4@0@mismatch"
    # A weak compare-exchange whose store-exclusive always fails: the bounded retries run out.
    mutant weak-always-fails atomics.s $w1 'i/^\tstlxrb /1/\tclrex' &&
      expect weak-always-fails single $ref $w1 canary "$w1@0@ok"
    # ... and that also writes a canary byte on each attempt: the failed attempt is checked.
    mutant weak-fail-canary atomics.s $w1 's/^(\tstlxrb (w\d+), (w\d+), \[(x\d+)\])$/\tclrex\n\tstrb wzr, [\4, #16]\n\1/1' &&
      expect weak-fail-canary single $ref $w1 canary "$w1@0@ok"
    # The forced copy branching to its fail label instead of running its store-exclusive.
    flab=$(awk -v f="$(fname f $w1):" '$0 == f { on = 1 } on && /cbnz w[0-9]+, \.La[0-9]+_fail$/ { sub(/.*, /, ""); print; exit }' "$t/atomics_forced.s")
    mutant forced-bypass atomics_forced.s $w1 "s/^\\tclrex\$/\\tb $flab/1" &&
      expect forced-bypass single $ref $w1 forced $w1
    # The C model checked against GCC's builtins: a C model of fetch_nand as fetch_and.
    mkdir -p "$tmp/mut/cmodel"
    LXA_ATOMICS_SELFTEST=cmodel on $ref "$t/driver" single $ref 1 fetch_nand.4.relaxed.-.baseline > "$tmp/mut/cmodel/ledger" 2>&1
    r=$(failed "$tmp/mut/cmodel/ledger" single fetch_nand.4.relaxed.-.baseline)
    if [ -n "$r" ]; then control cmodel caught "$r"; else control cmodel missed "no failure"; fi
    # retry
    mutant plain-rmw atomics_retry.s $b4 's/^\tldxr /\tldr /1' \
        's/^\tstxr (w\d+), (w\d+), (\[x\d+\])$/\tstr \2, \3\n\tmovz \1, #0, lsl #0/1' &&
      expect plain-rmw single $ref $b4 retry $b4
    mutant strong-weak-exit atomics_retry.s $c4 's/^\tcbnz (w\d+), (\.La\d+)_retry$/\tcbnz \1, \2_fail/1' &&
      expect strong-weak-exit single $ref $c4 retry $c4
    mutant strong-retry-fails atomics_retry.s $c4 's/^\tmovz (w\d+), #1, lsl #0$/\tmovz \1, #0, lsl #0/1' &&
      expect strong-retry-fails single $ref $c4 retry $c4
    # The retry copy without its interference (store and clrex): the first store-exclusive
    # succeeds, and only the pass count shows the failure edge untaken.
    mutant retry-no-interference atomics_retry.s $c4 'd/^\tstr w\d+, \[x\d+\]$/1' 'd/^\tclrex$/1' &&
      expect retry-no-interference single $ref $c4 retry $c4
    # race, per operation (gated: each breaks its oracle without any contention).
    mutant race-add-new atomics.s $a4 's/^(\tldadd (w\d+), (w\d+), \[x\d+\])$/\1\n\tadd \3, \3, \2/1' &&
      expect race-add-new race $ref $a4 race $a4
    x4=fetch_xor.4.relaxed.-.lse o4=fetch_or.4.relaxed.-.lse n4=fetch_nand.4.relaxed.-.baseline
    mutant race-xor-new atomics.s $x4 's/^(\tldeor (w\d+), (w\d+), \[x\d+\])$/\1\n\teor \3, \3, \2/1' &&
      expect race-xor-new race $ref $x4 race $x4
    mutant race-or-new atomics.s $o4 's/^(\tldset (w\d+), (w\d+), \[x\d+\])$/\1\n\torr \3, \3, \2/1' &&
      expect race-or-new race $ref $o4 race $o4
    mutant race-nand-and atomics.s $n4 'd/^\torn /1' && expect race-nand-and race $ref $n4 race $n4
    e8=exchange.8.relaxed.-.baseline
    mutant race-exchange-dropped atomics.s $e8 's/^\tstxr (w\d+), x\d+, \[x\d+\]$/\tmovz \1, #0, lsl #0/1' &&
      expect race-exchange-dropped race $ref $e8 race $e8
    # A whole chain that visits thread 0's exchanges out of its program order (the driver's
    # self-test replaces the first round's history).
    mkdir -p "$tmp/mut/race-exchange-reorder"
    LXA_ATOMICS_SELFTEST=reorder on $ref "$t/driver" race $ref "$race_m" $e8 > "$tmp/mut/race-exchange-reorder/ledger" 2>&1
    r=$(failed "$tmp/mut/race-exchange-reorder/ledger" race $e8)
    if [ -n "$r" ]; then control race-exchange-reorder caught "$r"; else control race-exchange-reorder missed "no failure"; fi
    k8=cas_strong.8.relaxed.relaxed.baseline
    mutant race-cas-no-write atomics.s $k8 's/^\tstxr (w\d+), x\d+, \[x\d+\]$/\tmovz \1, #0, lsl #0/1' &&
      expect race-cas-no-write race $ref $k8 race $k8
    # A compare-exchange returning 2 on failure, and a strong one whose comparison always fails.
    mutant race-cas-two atomics.s $k8 's/^\tmovz (w\d+), #0, lsl #0$/\tmovz \1, #2, lsl #0/1' &&
      expect race-cas-two race $ref $k8 race $k8
    mutant race-cas-always-fails atomics.s $k8 's/^\tb\.ne (\.La\d+_fail)$/\tb \1/1' &&
      expect race-cas-always-fails race $ref $k8 race $k8
    st8=store.8.relaxed.-.baseline ld8=load.8.relaxed.-.baseline
    mutant race-store-drops atomics.s $st8 'd/^\tstr x/1' && expect race-store-drops race $ref $st8 race $st8
    mutant race-load-zero atomics.s $ld8 's/^\tldr (x\d+), \[x\d+\]$/\tmovz \1, #0, lsl #0/1' &&
      expect race-load-zero race $ref $ld8 race $ld8
    # A load returning the initial pattern p0 whatever the object holds.
    mutant race-load-stale atomics.s $ld8 \
        's/^\tldr (x\d+), \[x\d+\]$/\tmovz \1, #0x4bb4\n\tmovk \1, #0x695a, lsl #16\n\tmovk \1, #0x0f78, lsl #32\n\tmovk \1, #0x2d1e, lsl #48/1' &&
      expect race-load-stale race $ref $ld8 race $ld8
    # The atomicity controls, reported, not gated (they depend on scheduling): an exclusive
    # loop as a plain load and store (lost updates), an 8-byte store split in two (torn values).
    # report_race NAME ROW: as expect, the driver exiting 0 with the row's race report whole;
    # then caught if it failed, reported if it is done.
    report_race() {
      local name=$1 id=$2 m=$tmp/mut/$1 r st=0
      link "$m" "$t" || { control "$name" missed "does not build"; return; }
      on $ref "$m/driver" race $ref "$race_m" "$id" > "$m/ledger" 2>&1 || st=$?
      [ $st -eq 0 ] || { control "$name" missed "the run exited $st: $(tail -1 "$m/ledger" | cut -c1-100)"; return; }
      if ! r=$(python3 -I "$dir/matrix.py" report "$m/ledger" "$id" race $ref --reps "$reps" --race-m "$race_m"); then
        control "$name" missed "the row's report is not whole: $(head -1 <<< "$r")"; return
      fi
      r=$(failed "$m/ledger" race "$id" $ref)
      if [ -n "$r" ]; then control "$name" caught "$r"
      elif grep -q "^RUN race $id $ref done" "$m/ledger"; then
        echo "$name reported" >> "$tmp/controls"; echo "control $name: not detected in this run (reported, not gated)"
      else control "$name" missed "no race record"; fi
    }
    mutant race-plain-rmw atomics.s $b4 's/^\tldxr /\tldr /1' \
        's/^\tstxr (w\d+), (w\d+), (\[x\d+\])$/\tstr \2, \3\n\tmovz \1, #0, lsl #0/1' &&
      report_race race-plain-rmw $b4
    mutant race-split-store atomics.s $st8 \
        's/^\tstr x(\d+), \[(x\d+)\]$/\tstr w\1, [\2]\n\tror x\1, x\1, #32\n\tstr w\1, [\2, #4]\n\tror x\1, x\1, #32/1' &&
      report_race race-split-store $st8
    # A race budget too small to run every oracle is refused, not recorded as done.
    st=0; on $ref "$t/driver" race $ref 1 $b4 > "$tmp/m1.ledger" 2> "$tmp/m1.err" || st=$?
    if [ $st -ne 0 ] && ! grep -q '^RUN race' "$tmp/m1.ledger"; then control race-budget caught "exit $st: $(head -1 "$tmp/m1.err")"
    else control race-budget missed "the driver accepts M=1"; fi
    # A complete report from a driver exiting 1: the exit status is checked, through drive.
    if d=$(LXA_ATOMICS_SELFTEST=exit drive "$tmp/exit.log" $ref "$t/driver" single $ref 1 $l4); then
      control run-exit missed "exit 0"
    elif grep -q "^RUN single $l4 [^ ]* done" "$tmp/exit.log"; then control run-exit caught "$d"
    else control run-exit missed "the report is not complete: $d"; fi
    # The model and feature checks, given wrong features.
    if d=$(model_check cortex-a53 1 0); then control run-model-features missed "accepted"; else control run-model-features caught "$d"; fi
    if d=$(sets_check 00 10); then control run-feature-sets missed "accepted"; else control run-feature-sets caught "$d"; fi
    if d=$(atomics_features 1 0 "Features : fp asimd atomics lrcpc"); then control run-hwcap-cpuinfo missed "accepted"
    else control run-hwcap-cpuinfo caught "$d"; fi
    if d=$(atomics_features 0 1 "Features : fp asimd lrcpc" atomics); then control run-required-feature missed "accepted"
    else control run-required-feature caught "$d"; fi
    # The generator's own checks, each given a broken input by its self-test.
    for g in combined own legality checked; do
      st=0; LXA_ATOMICS_GEN_SELFTEST=$g "$gen" "$seed" "$tmp/gen-$g" > "$tmp/gen-$g.log" 2>&1 || st=$?
      if [ $st -ne 0 ]; then control "gen-$g" caught "exit $st: $(head -1 "$tmp/gen-$g.log")"
      else control "gen-$g" missed "exit 0"; fi
    done
    # sigill (QEMU)
    if [ -n "$qemu" ]; then
      mutant baseline-lse atomics.s $l4 's/^\tldr (w\d+), (\[x\d+\])$/\t.arch_extension lse\n\tldadd wzr, \1, \2/1' &&
        expect baseline-lse sigill cortex-a53 $l4 sigill "$l4@cortex-a53"
      mutant lse-plain atomics.s $a4 's/^\tldadd (w\d+), (w\d+), (\[x\d+\])$/\tldr \2, \3/1' &&
        expect lse-plain sigill cortex-a53 $a4 sigill "$a4@cortex-a53"
      # The report must be whole: a driver stopping after 900 rows (its required rows on
      # a64fx all come earlier), and a row reported twice; matrix.py sigill must exit nonzero.
      on a64fx "$t/driver" sigill a64fx > "$tmp/sigill-full.log" 2>&1
      LXA_ATOMICS_SIGILL_STOP=900 on a64fx "$t/driver" sigill a64fx > "$tmp/sigill-stop.log" 2>&1
      { head -n -1 "$tmp/sigill-full.log"; grep '^SIGILL ' "$tmp/sigill-full.log" | tail -1; tail -1 "$tmp/sigill-full.log"; } > "$tmp/sigill-dup.log"
      for v in stop:sigill-early-exit dup:sigill-dup-report; do
        st=0; python3 -I "$dir/matrix.py" sigill "$tmp/sigill-${v%%:*}.log" a64fx 1 0 > /dev/null 2> "$tmp/sigill-${v%%:*}.err" || st=$?
        if [ $st -ne 0 ] && [ -s "$tmp/sigill-${v%%:*}.err" ]; then control "${v#*:}" caught "exit $st: $(head -1 "$tmp/sigill-${v%%:*}.err")"
        else control "${v#*:}" missed "exit $st: the report accepted"; fi
      done
      # A whole report whose first fault on a64fx (a required row) is 4 bytes off.
      awk '!d && $1 == "SIGILL" && $3 == "yes" { $4 = $4 + 4; d = 1 } { print }' "$tmp/sigill-full.log" > "$tmp/sigill-pc.log"
      wrong=$(awk '$1 == "SIGILL" && $3 == "yes" { print $2; exit }' "$tmp/sigill-pc.log")
      st=0; python3 -I "$dir/matrix.py" sigill "$tmp/sigill-pc.log" a64fx 1 0 > "$tmp/sigill-pc.ledger" 2>&1 || st=$?
      r=$(failed "$tmp/sigill-pc.ledger" sigill "$wrong@a64fx")
      if [ $st -eq 0 ] && [ -n "$r" ]; then control sigill-wrong-pc caught "$r"
      else control sigill-wrong-pc missed "exit $st, $wrong: ${r:-done}"; fi
    else
      echo "a64-atomics: the sigill controls are not run natively (D4)"
    fi
    # The matrix check refuses a matrix one row short, and one with an illegal row.
    head -n -1 "$dir/matrix.txt" > "$tmp/m-short.txt"
    { cat "$dir/matrix.txt"; echo "load 4 release - baseline"; } > "$tmp/m-illegal.txt"
    for f in m-short m-illegal; do
      if d=$(python3 -I "$dir/matrix.py" check "$tmp/$f.txt"); then control "matrix-$f" missed "accepted"
      else control "matrix-$f" caught "$d"; fi
    done
    # The claims check itself, on a synthetic table, source and controls: clean, it passes; it
    # must fail with the table missing a claim the source names, with a failure site that names
    # no claim, with a control caught by another claim, and with a control that did not run.
    # (The synthetic tags and sites are spelt through variables, so that this file names neither.)
    cl=$tmp/claims; mkdir -p "$cl/u"; tag="[claim" b=bad
    { echo '<!-- claims: begin -->'; echo '| `x.one` | `src.sh` | one | `run:c1` |'
      echo '| `x.two` | `src.sh` | two | `run:c2` |'; echo '<!-- claims: end -->'; } > "$cl/doc"
    printf '%s "%s x.one] one"\n%s "%s x.two] two"\n' "$b" "$tag" "$b" "$tag" > "$cl/src.sh"
    printf 'c1 caught %s x.one] one\nc2 caught %s x.two] two\n' "$tag" "$tag" > "$cl/controls"
    grep -v 'x.two' "$cl/doc" > "$cl/doc-drift"
    sed 's/`run:c2`/`runn:c2`/' "$cl/doc" > "$cl/doc-owner"
    { cat "$cl/src.sh"; echo "$b \"three\""; } > "$cl/u/src.sh"
    # A C source whose probe failure macro (PFAIL) names no claim at one of its two sites.
    mkdir -p "$cl/c"; pf=PFAIL
    sed 's/\.sh`/.c`/' "$cl/doc" > "$cl/doc-c"
    printf '%s("%s x.one] one");\n%s("%s x.two] two");\n' "$pf" "$tag" "$pf" "$tag" > "$cl/c/src.c"
    { cat "$cl/c/src.c"; echo "$pf(\"three\");"; } > "$cl/u/src.c"
    sed 's/x.one] one$/x.two] one/' "$cl/controls" > "$cl/controls-wrong"
    head -1 "$cl/controls" > "$cl/controls-short"
    mc() { python3 -I "$dir/matrix.py" claims "$1" run "$2" --src "$3"; }
    if ! d=$(mc "$cl/doc" "$cl/controls" "$cl/src.sh"); then bad "[harness] the claims check refuses its clean synthetic input: $d"; fi
    if ! d=$(mc "$cl/doc-c" "$cl/controls" "$cl/c/src.c"); then bad "[harness] the claims check refuses its clean synthetic C input: $d"; fi
    for v in drift:doc-drift:controls:src.sh untagged:doc:controls:u/src.sh untagged-c:doc-c:controls:u/src.c \
             wrong-id:doc:controls-wrong:src.sh not-run:doc:controls-short:src.sh owner:doc-owner:controls:src.sh; do
      IFS=: read -r name dc cc sc <<< "$v"
      if d=$(mc "$cl/$dc" "$cl/$cc" "$cl/$sc"); then control "claims-$name" missed "accepted"
      else control "claims-$name" caught "$(diags "$d")"; fi
    done
  fi

  # The real run.
  : > "$t/ledger"
  sigill_cpus="" all_cpus="" race_roster=""
  declare -A seen_set=() feat_of=()
  race_cpus=()
  for c in "${cpus[@]}"; do
    d=$(drive "$t/single-$c.log" "$c" "$t/driver" single "$c" "$reps") || bad "seed $seed: $d"  # [relay]
    read -r hl hr <<< "$(hwcap "$t/single-$c.log")"
    [ -n "${hl:-}" ] || { bad "[harness] seed $seed: driver single on $c printed no hwcap line"; continue; }
    if [ -n "$qemu" ]; then
      d=$(model_check "$c" "$hl" "$hr") || bad "$d"  # [relay]
    else
      d=$(atomics_features "$hl" "$hr" "$(grep -m1 '^Features' /proc/cpuinfo)" ${want_features[@]+"${want_features[@]}"}) || bad "$d"  # [relay]
    fi
    feat_of[$c]=$hl$hr
    all_cpus="${all_cpus:+$all_cpus,}$c:$hl$hr"
    grep '^RUN ' "$t/single-$c.log" >> "$t/ledger"
    if [ -z "${seen_set[$hl$hr]:-}" ]; then
      seen_set[$hl$hr]=$c
      [ "$mode" = long ] && race_cpus+=("$c")
    fi
    if [ -n "$qemu" ] && [ "$hl$hr" != 11 ]; then
      sigill_cpus="${sigill_cpus:+$sigill_cpus,}$c:$hl$hr"
      d=$(drive "$t/sigill-$c.log" "$c" "$t/driver" sigill "$c") || bad "seed $seed: $d"  # [relay]
      python3 -I "$dir/matrix.py" sigill "$t/sigill-$c.log" "$c" "$hl" "$hr" >> "$t/ledger" ||
        bad "seed $seed: the sigill report on $c is not whole"  # [relay] matrix.py's diagnostic
    fi
  done
  [ "$mode" = quick ] && race_cpus=("${cpus[-1]}")
  if [ -n "$qemu" ] && [ "$mode" = long ]; then
    d=$(sets_check "${!seen_set[@]}") || bad "$d"  # [relay]
  fi
  for c in "${race_cpus[@]}"; do
    race_roster="${race_roster:+$race_roster,}$c:${feat_of[$c]:-00}"
    d=$(drive "$t/race-$c.log" "$c" "$t/driver" race "$c" "$race_m") || bad "seed $seed: $d"  # [relay]
    grep '^RUN ' "$t/race-$c.log" >> "$t/ledger"
  done
  allow=no-lse,no-rcpc
  [ -z "$qemu" ] && [ ${#want_features[@]} -gt 0 ] && allow=""
  checks="single canary forced retry race"
  if [ -n "$qemu" ]; then
    checks="$checks sigill"
    [ -n "$sigill_cpus" ] || bad "[claim run.models] no model lacks LSE or LRCPC, so SIGILL is not checked"
  else
    echo "a64-atomics: sigill: not run natively (D4: QEMU only)"
  fi
  # join CHECK LEDGER: against the CPUs the check ran on (the roster; sigill: its models).
  join() {
    local r=$all_cpus
    case $1 in race) r=$race_roster ;; sigill) r=$sigill_cpus ;; esac
    python3 -I "$dir/matrix.py" join "$1" "$2" --allow-skip "$allow" --cpus "$r" --reps "$reps" --race-m "$race_m"
  }
  for k in $checks; do
    join "$k" "$t/ledger" || bad "seed $seed: $k: coverage"  # [relay] the join's diagnostics
  done

  if [ "$seed" = "${seeds[0]}" ]; then
    # The ledger controls: each must fail its join, for every check it applies to (nocpu and
    # calls: the roster checks, single ... race), each check's join with the claim (`<|>`
    # between them).
    for v in removed dup skip noevidence arity nocpu fail unknown calls; do
      ok=1 why=""
      for k in $checks; do
        case $v in nocpu|calls) [ "$k" != sigill ] || continue ;; esac
        case1=$(awk -v k="$k" '$1 == "RUN" && $2 == k && $5 == "done" { print $3; exit }' "$t/ledger")
        c1=$(awk -v k="$k" -v c="$case1" '$1 == "RUN" && $2 == k && $3 == c && $5 == "done" { print $4; exit }' "$t/ledger")
        case $v in
          removed) awk -v k="$k" -v c="$case1" '!($2 == k && $3 == c)' "$t/ledger" ;;
          dup) awk -v k="$k" -v c="$case1" '{ print } $2 == k && $3 == c && !d { print; d = 1 }' "$t/ledger" ;;
          # a done relabelled a skip
          skip) awk -v k="$k" -v c="$case1" '$2 == k && $3 == c && $5 == "done" { $5 = "skip"; $6 = "no-lse"; NF = 6 } { print }' "$t/ledger" ;;
          noevidence) awk -v k="$k" -v c="$case1" '$2 == k && $3 == c && $5 == "done" { NF = 5 } { print }' "$t/ledger" ;;
          arity) awk -v k="$k" -v c="$case1" '$2 == k && $3 == c && $5 == "done" { $6 = $6 ",1" } { print }' "$t/ledger" ;;
          # the case's record on one CPU only removed, the others kept
          nocpu) awk -v k="$k" -v c="$case1" -v u="$c1" '!($2 == k && $3 == c && $4 == u)' "$t/ledger" ;;
          # a done relabelled an explicit failure (with a claim), and a case of no row
          fail) awk -v k="$k" -v c="$case1" -v g="[claim" '$2 == k && $3 == c && $5 == "done" { $5 = "fail"; $6 = g " single.result] relabelled"; NF = 6 } { print }' "$t/ledger" ;;
          unknown) { cat "$t/ledger"; echo "RUN $k no.such.case $c1 done calls=1"; } ;;
          # one call fewer than the budget gives (a race: thread 0's)
          calls) awk -v k="$k" -v c="$case1" '$2 == k && $3 == c && $5 == "done" { split(substr($6, 7), x, ","); x[1]--; s = "calls=" x[1]; for (i = 2; i in x; i++) s = s "," x[i]; $6 = s } { print }' "$t/ledger" ;;
        esac > "$tmp/l-$v-$k"
        if d=$(join "$k" "$tmp/l-$v-$k"); then ok=0; why="${why:+$why <|> }the $k join accepts its ledger with $case1 $v"
        else why="${why:+$why <|> }$k: $(diags "$d")"; fi
      done
      if [ $ok = 1 ]; then control "join-$v" caught "$why"; else control "join-$v" missed "$why"; fi
    done
    # A strong compare-exchange's retry record from a driver whose retryok calls ran as retry
    # calls (the same total), in place of the clean one.
    mkdir -p "$tmp/mut/retry-kinds"
    LXA_ATOMICS_SELFTEST=retrykind on $ref "$t/driver" single $ref "$reps" $c4 > "$tmp/mut/retry-kinds/ledger" 2>&1
    rk=$(grep -m1 "^RUN retry $c4 " "$tmp/mut/retry-kinds/ledger" | cut -d' ' -f6)
    awk -v c="$c4" -v u="$ref" -v e="$rk" '$2 == "retry" && $3 == c && $4 == u { $6 = e } { print }' "$t/ledger" > "$tmp/l-retry-kinds"
    if d=$(join retry "$tmp/l-retry-kinds"); then control retry-kinds missed "${rk:-no record} accepted"
    else control retry-kinds caught "$(diags "$d" 1)"; fi
    # A load race's record from a driver that publishes once, not twice, after the race, in
    # place of the clean one.
    mkdir -p "$tmp/mut/race-onepub"
    LXA_ATOMICS_SELFTEST=onepub on $ref "$t/driver" race $ref "$race_m" $ld8 > "$tmp/mut/race-onepub/ledger" 2>&1
    rk=$(grep -m1 "^RUN race $ld8 $ref done " "$tmp/mut/race-onepub/ledger" | cut -d' ' -f6-)
    awk -v c="$ld8" -v e="$rk" '$2 == "race" && $3 == c { NF = 5; $6 = e } { print }' "$t/ledger" > "$tmp/l-race-onepub"
    if d=$(join race "$tmp/l-race-onepub"); then control race-onepub missed "${rk:-no record} accepted"
    else control race-onepub caught "$(diags "$d" 1)"; fi
    # A mutant's report with one placement missing, and with a targeted case also done: neither
    # is a whole report.
    mw=$tmp/mut/cas-writeback-wide/ledger
    grep -v -F "RUN canary $w1@1@mismatch " "$mw" > "$tmp/r-placement"
    { cat "$mw"; echo "RUN canary $w1@0@mismatch $ref done calls=$((8 + reps))"; } > "$tmp/r-contradict"
    # ... and with one record on another CPU.
    awk -v c="$w1@2@mismatch" '$2 == "canary" && $3 == c { $4 = "cortex-a53" } { print }' "$mw" > "$tmp/r-cpu"
    for v in placement contradict cpu; do
      if d=$(python3 -I "$dir/matrix.py" report "$tmp/r-$v" $w1 single $ref --reps "$reps" --race-m "$race_m"); then control "mutant-$v" missed "accepted"
      else control "mutant-$v" caught "$(diags "$d" 1)"; fi
    done
    # A canary record of a compare-exchange's mismatch exit with the directed values only (not
    # every bit), and an exchange race record whose threads made M calls (not whole rounds).
    cm=$(awk '$2 == "canary" && $3 ~ /^cas_strong\.8\..*@0@mismatch$/ && $5 == "done" { print $3; exit }' "$t/ledger")
    awk -v c="$cm" -v n=$((8 + reps)) '$2 == "canary" && $3 == c { $6 = "calls=" n } { print }' "$t/ledger" > "$tmp/l-bits-short"
    if d=$(join canary "$tmp/l-bits-short"); then control join-calls-bits missed "$cm accepted"
    else control join-calls-bits caught "$(diags "$d" 1)"; fi
    awk -v m="$race_m" '$2 == "race" && $3 == "exchange.1.relaxed.-.baseline" && $5 == "done" { $6 = "calls=" m+1 "," m "," m "," m } { print }' "$t/ledger" > "$tmp/l-race-short"
    if d=$(join race "$tmp/l-race-short"); then control race-calls-short missed "accepted"
    else control race-calls-short caught "$(diags "$d" 1)"; fi
    if [ -n "$qemu" ]; then
      # A skip relabelled a done on a model lacking the row's path, with the evidence of the
      # case's done record on another model.
      sk=$(awk '$1 == "RUN" && $2 == "single" && $5 == "skip" { print $3, $4; exit }' "$t/ledger")
      read -r sc su <<< "$sk"
      sv=$(awk -v c="$sc" '$2 == "single" && $3 == c && $5 == "done" { print $6; exit }' "$t/ledger")
      awk -v c="$sc" -v u="$su" -v e="$sv" '$2 == "single" && $3 == c && $4 == u { $5 = "done"; $6 = e; NF = 6 } { print }' "$t/ledger" > "$tmp/l-relabel"
      if d=$(join single "$tmp/l-relabel"); then control join-relabel-done missed "$sc on $su"
      else control join-relabel-done caught "$(diags "$d" 1)"; fi
      # Every model's SIGILL records are required: the last model's removed must fail, and a
      # model's record relabelled with another model's CPU.
      lastc=${sigill_cpus##*,}; lastc=${lastc%%:*}
      awk -v c="$lastc" '!($2 == "sigill" && $4 == c)' "$t/ledger" > "$tmp/l-nomodel"
      if d=$(join sigill "$tmp/l-nomodel"); then control join-sigill-model missed "$lastc"
      else control join-sigill-model caught "$(diags "$d" 1)"; fi
      firstc=${sigill_cpus%%:*}
      awk -v c="$firstc" -v u="$lastc" '!d && $2 == "sigill" && $4 == c { $4 = u; d = 1 } { print }' "$t/ledger" > "$tmp/l-othermodel"
      if d=$(join sigill "$tmp/l-othermodel"); then control join-sigill-cpu missed "$firstc as $lastc"
      else control join-sigill-cpu caught "$(diags "$d" | grep -o '[^:]*join.sigill-models[^;]*' | head -1)"; fi
    fi
    tags=""; [ -n "$qemu" ] && tags=qemu
    python3 -I "$dir/matrix.py" claims docs/ASM-aarch64.md run "$tmp/controls" $tags || fail=1  # [relay] the claims check's diagnostics
  fi
done
[ $fail -eq 0 ] && echo "a64-atomics: OK" || echo "a64-atomics: FAILED"
exit $fail
