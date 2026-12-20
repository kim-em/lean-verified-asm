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
# `as --fatal-warnings`, linked -pie with driver.c and call.S, and run on each CPU:
#   - natively, the one CPU, whose AT_HWCAP (the driver's) must agree with /proc/cpuinfo's
#     Features on `atomics` and `lrcpc`;
#   - under QEMU (LXA_EXEC's first word's basename is qemu-aarch64), the models `-cpu help`
#     lists: quick, cortex-a53 (neither LSE nor LRCPC), a64fx (LSE) and neoverse-n1 (both), each
#     of which must be listed and report exactly those features; long, every listed model, at
#     least one per feature set.
# The driver's `single` (every check of driver.c, REPS 2, or 8 in long mode, after its 8 directed
# values) runs on every CPU, its `race` (M 2000 operations a thread, or LXA_ATOMICS_RACE_M, at
# least 64; long 20000) on the last quick model or natively, or in long mode on the first model of
# each feature set, and its `sigill` only under QEMU (D4), on each model lacking a feature, its
# exit status checked and its report judged by `matrix.py sigill` (which refuses it unless it has
# exactly one line per row and the end line) against the expected mapping: its cases are
# ROW@MODEL, for each such model every row that must fault on it and every baseline row. Each
# check's ledger lines must then satisfy `matrix.py join` against the CPUs the check ran on (the
# roster): every required case done on some CPU with exactly its check's evidence (the calls
# checked, per thread for a race; the SIGILL report), and on every CPU of the roster one record
# of it, `done` where its path runs and the matching skip (`no-lse`, `no-rcpc`) where not; no
# failure, no duplicate, no unknown case, and natively under LXA_A64_REQUIRE_CPU_FEATURES
# (atomics,lrcpc: their names in /proc/cpuinfo; each must be present) no skip at all. Natively,
# sigill is not run and not joined.
#
# Before that (on the first seed), the negative controls run: each breaks one claim of
# docs/ASM-aarch64.md's table ("The claims and their controls") and must be caught by that
# claim's check, its failure reason matching. They are mutants of single rows' functions (made by
# lib.sh's atomics_mutate on the assembly text) run through single, race or sigill, and broken
# ledgers, reports and matrices given to the checks; each is printed `control NAME: caught`.
# Then `matrix.py claims` must find every claim of run.sh with all its controls caught (the
# QEMU-only claims under QEMU; the atomicity controls, which depend on scheduling, reported).
set -uo pipefail
export LC_ALL=C
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
if [ -n "${LXA_A64_EXTRA_BIN:-}" ] && [ -z "${LXA_A64_ATOMICS_INNER:-}" ]; then
  abs=""
  for d in $LXA_A64_EXTRA_BIN; do
    a=$(cd "$d" 2>/dev/null && pwd -P) || { echo "a64-atomics: LXA_A64_EXTRA_BIN: no directory $d"; exit 2; }
    for t in as ld; do
      [ -x "$a/$t" ] || { echo "a64-atomics: LXA_A64_EXTRA_BIN: no executable $a/$t"; exit 2; }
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
  *) echo "usage: tests/aarch64/atomics/run.sh [quick|long] [SEED...]"; exit 2 ;;
esac
seeds=("$@"); [ ${#seeds[@]} -eq 0 ] && seeds=(1)
read -r -a ex <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "a64-atomics: on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)"
  exit 2
fi
B=()
[ -n "${LXA_A64_ATOMICS_DIR:-}" ] && B=("-B$LXA_A64_ATOMICS_DIR/")
cc() { gcc ${B[@]+"${B[@]}"} "$@"; }
if [ -n "${LXA_A64_ATOMICS_DIR:-}" ]; then
  for t in as ld; do
    got=$(command -v "$t") && got=$(cd "$(dirname "$got")" && pwd -P)
    [ "$got" = "$LXA_A64_ATOMICS_DIR" ] || { echo "a64-atomics: $t is $(command -v "$t"), not from $LXA_A64_ATOMICS_DIR"; exit 2; }
    "$LXA_A64_ATOMICS_DIR/$t" --version > /dev/null 2>&1 || { echo "a64-atomics: $LXA_A64_ATOMICS_DIR/$t does not run"; exit 2; }
    got=$(cc -print-prog-name="$t")
    [ "$got" = "$LXA_A64_ATOMICS_DIR/$t" ] || { echo "a64-atomics: gcc's $t is $got, not $LXA_A64_ATOMICS_DIR/$t"; exit 2; }
  done
fi
dir=tests/aarch64/atomics
. "$dir/lib.sh"
IFS=, read -r -a want_features <<< "${LXA_A64_REQUIRE_CPU_FEATURES:-}"
for f in ${want_features[@]+"${want_features[@]}"}; do
  case $f in atomics|lrcpc) ;; *) echo "a64-atomics: LXA_A64_REQUIRE_CPU_FEATURES: unknown feature $f (known: atomics lrcpc)"; exit 2 ;; esac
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
      grep -qx -- "$m" <<< "$listed" || { echo "a64-atomics: $qemu lists no model $m (needed in quick mode)"; exit 2; }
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
lake build a64-atomics-gen >/dev/null || { echo "a64-atomics: build failed"; exit 2; }
gen=$PWD/.lake/build/bin/a64-atomics-gen
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
timeout_s=${LXA_ATOMICS_TIMEOUT:-900}
fail=0
bad() { echo "a64-atomics: FAIL: $*"; fail=1; }
# control NAME caught|missed [DETAIL]: a negative control's outcome, recorded for the claims check.
control() {
  echo "$1 $2" >> "$tmp/controls"
  if [ "$2" = caught ]; then echo "control $1: caught${3:+ ($3)}"; else bad "control $1: not caught${3:+ ($3)}"; fi
}
: > "$tmp/controls"
# on CPU PROGRAM ARGS...: run an AArch64 program on CPU, bounded.
on() {
  local c=$1; shift
  if [ "$c" = native ]; then timeout "$timeout_s" ${ex[@]+"${ex[@]}"} "$@"
  else timeout "$timeout_s" "${ex[@]}" -cpu "$c" "$@"; fi
}
cc -fPIE -O2 -Wall -Wextra -Werror -c -o "$tmp/call.o" "$dir/call.S" || { echo "a64-atomics: call.S does not assemble"; exit 1; }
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
    cc -pie -pthread -o "$d/driver" "$d/driver.o" "$tmp/call.o" "${srcs[@]}"
}
# The function name of row ID in the copy P (a, f or r).
fname() { local s=${2//.-/}; echo "lxa_${1}_${s//./_}"; }

# The hwcap line of a driver log: "LSE RCPC".
hwcap() { awk 'NR == 1 && $1 == "#" { print $6, $8; exit }' "$1"; }

for seed in "${seeds[@]}"; do
  t=$tmp/s$seed; mkdir -p "$t"
  "$gen" "$seed" "$t" > "$t/gen.log" 2>&1 || { bad "seed $seed: the generator failed:"; tail -5 "$t/gen.log"; continue; }
  python3 -I "$dir/matrix.py" check "$dir/matrix.txt" "$t/matrix.txt" || { bad "seed $seed: the matrices differ"; continue; }
  link "$t" || { bad "seed $seed: the build failed"; continue; }
  export LXA_ATOMICS_SEED=$seed
  ref=neoverse-n1; [ -z "$qemu" ] && ref=native

  if [ "$seed" = "${seeds[0]}" ]; then
    # The negative controls (docs/ASM-aarch64.md, "The claims and their controls"): each breaks
    # one claim and must be caught by that claim's check, its failure matching the regex given.
    # mutant NAME FILE ROW EDIT...: NAME's copy of FILE with ROW's function edited.
    mutant() {
      local name=$1 file=$2 id=$3; shift 3
      local m=$tmp/mut/$name p
      mkdir -p "$m"
      case $file in atomics.s) p=a ;; atomics_forced.s) p=f ;; atomics_retry.s) p=r ;; esac
      atomics_mutate "$t/$file" "$m/$file" "$(fname $p "$id")" "$@" || { control "$name" missed "the edit does not apply"; return 1; }
    }
    # caught LEDGER CHECK CASE REGEX: LEDGER fails CASE of CHECK with a reason matching REGEX.
    caught() { grep -E "^RUN $2 $3 [^ ]+ fail " "$1" | cut -d' ' -f6- | grep -qE -- "$4"; }
    # expect NAME MODE CPU ROW (CHECK CASE REGEX)...: link the mutant, run the driver (MODE
    # single, race or sigill), and require every listed failure.
    expect() {
      local name=$1 md=$2 c=$3 id=$4 m=$tmp/mut/$1 ok=1 why=""; shift 4
      link "$m" "$t" || { control "$name" missed "does not build"; return; }
      case $md in
        sigill) on "$c" "$m/driver" sigill "$c" > "$m/sigill.log" 2>&1
                python3 -I "$dir/matrix.py" sigill "$m/sigill.log" "$c" 0 0 > "$m/ledger" 2>/dev/null ;;
        race) on "$c" "$m/driver" race "$c" "$race_m" "$id" > "$m/ledger" 2>&1 ;;
        *) on "$c" "$m/driver" single "$c" "$reps" "$id" > "$m/ledger" 2>&1 ;;
      esac
      while [ $# -gt 0 ]; do
        if caught "$m/ledger" "$1" "$2" "$3"; then
          why="${why:+$why; }$1 $2: $(grep -m1 -E "^RUN $1 $2 [^ ]+ fail " "$m/ledger" | cut -d' ' -f6- | cut -c1-90)"
        else ok=0; why="${why:+$why; }not $1 $2 ~ /$3/: $(grep -m1 -E "^RUN $1 $2 " "$m/ledger" | cut -d' ' -f5- | cut -c1-100)"; fi
        shift 3
      done
      if [ $ok = 1 ]; then control "$name" caught "$why"; else control "$name" missed "$why"; fi
    }
    w1=cas_weak.1.acq_rel.acquire.baseline w2=cas_weak.2.acq_rel.acquire.baseline
    s2=store.2.relaxed.-.baseline l4=load.4.relaxed.-.baseline a4=fetch_add.4.relaxed.-.lse
    b4=fetch_add.4.relaxed.-.baseline c4=cas_strong.4.relaxed.relaxed.baseline
    # single
    mutant load-sext atomics.s $l4 's/^\tldr w(\d+), /\tldrsw x\1, /1' &&
      expect load-sext single $ref $l4 single $l4 'result x'
    mutant fetch-add-new atomics.s $a4 's/^(\tldadd (w\d+), (w\d+), \[x\d+\])$/\1\n\tadd \3, \3, \2/1' &&
      expect fetch-add-new single $ref $a4 single $a4 'result'
    mutant fetch-add-as-set atomics.s $a4 's/^\tldadd /\tldset /1' &&
      expect fetch-add-as-set single $ref $a4 single $a4 'op: object'
    mutant cas-no-writeback atomics.s $w1 'd/^\tstrb /1' &&
      expect cas-no-writeback single $ref $w1 canary "$w1@0@mismatch" 'expected slot'
    mutant cas-no-writeback-forced atomics_forced.s $w1 'd/^\tstrb /2' &&
      expect cas-no-writeback-forced single $ref $w1 forced $w1 'the poison: no writeback'
    mutant store-wide atomics.s $s2 's/^\tstrh /\tstr /1' &&
      expect store-wide single $ref $s2 canary "$s2@0@op" 'region byte'
    mutant cas-writeback-wide atomics.s $w1 's/^\tstrb (w\d+), /\tstr \1, /1' &&
      mutant cas-writeback-wide atomics_forced.s $w1 's/^\tstrb (w\d+), /\tstr \1, /2' &&
      expect cas-writeback-wide single $ref $w1 canary "$w1@0@mismatch" 'region byte' canary "$w1@0@weakfail" 'region byte'
    mutant cas-writeback-wide-h atomics.s $w2 's/^\tstrh (w\d+), /\tstr \1, /1' &&
      mutant cas-writeback-wide-h atomics_forced.s $w2 's/^\tstrh (w\d+), /\tstr \1, /2' &&
      expect cas-writeback-wide-h single $ref $w2 canary "$w2@0@mismatch" 'region byte' canary "$w2@0@weakfail" 'region byte'
    mutant writes-input atomics.s $l4 's/^(\tldr w\d+, \[(x\d+)\])$/\1\n\tadd \2, \2, #1/1' &&
      expect writes-input single $ref $l4 single $l4 'not declared clobbered'
    mutant sets-flags atomics.s $l4 's/^(\tldr (w\d+), \[x\d+\])$/\1\n\tcmp \2, \2/1' &&
      expect sets-flags single $ref $l4 single $l4 'NZCV changed'
    mkdir -p "$tmp/mut/sp-skew"
    LXA_ATOMICS_SP_SKEW=8 on $ref "$t/driver" single $ref 1 $l4 > "$tmp/mut/sp-skew/ledger" 2>&1
    if caught "$tmp/mut/sp-skew/ledger" single $l4 'sp 0x'; then control sp-skew caught; else control sp-skew missed; fi
    # A strong compare-exchange whose comparison ignores bit 1 (in the function and its retry copy).
    ign='s/^\tsubs wzr, (w\d+), (w\d+)$/\teor \1, \1, \2\n\ttst \1, #0xfffffffd\n\teor \1, \1, \2/1'
    mutant cas-ignore-bit1 atomics.s $c4 "$ign" && mutant cas-ignore-bit1 atomics_retry.s $c4 "$ign" &&
      expect cas-ignore-bit1 single $ref $c4 canary "$c4@0@mismatch" 'result|object'
    # A weak compare-exchange whose store-exclusive always fails: the bounded retries run out.
    mutant weak-always-fails atomics.s $w1 'i/^\tstlxrb /1/\tclrex' &&
      expect weak-always-fails single $ref $w1 canary "$w1@0@ok" 'spuriously 9 times'
    # ... and that also writes a canary byte on each attempt: the failed attempt is checked.
    mutant weak-fail-canary atomics.s $w1 's/^(\tstlxrb (w\d+), (w\d+), \[(x\d+)\])$/\tclrex\n\tstrb wzr, [\4, #16]\n\1/1' &&
      expect weak-fail-canary single $ref $w1 canary "$w1@0@ok" 'region byte'
    # retry
    mutant plain-rmw atomics_retry.s $b4 's/^\tldxr /\tldr /1' \
        's/^\tstxr (w\d+), (w\d+), (\[x\d+\])$/\tstr \2, \3\n\tmovz \1, #0, lsl #0/1' &&
      expect plain-rmw single $ref $b4 retry $b4 'result|object'
    mutant strong-weak-exit atomics_retry.s $c4 's/^\tcbnz (w\d+), (\.La\d+)_retry$/\tcbnz \1, \2_fail/1' &&
      expect strong-weak-exit single $ref $c4 retry $c4 'result|object'
    mutant strong-retry-fails atomics_retry.s $c4 's/^\tmovz (w\d+), #1, lsl #0$/\tmovz \1, #0, lsl #0/1' &&
      expect strong-retry-fails single $ref $c4 retry $c4 'result'
    # The retry copy without its interference (store and clrex): the first store-exclusive
    # succeeds, and only the pass count shows the failure edge untaken.
    mutant retry-no-interference atomics_retry.s $c4 'd/^\tstr w\d+, \[x\d+\]$/1' 'd/^\tclrex$/1' &&
      expect retry-no-interference single $ref $c4 retry $c4 'store-exclusive 1 times, want 2'
    # race, per operation (gated: each breaks its oracle without any contention).
    mutant race-add-new atomics.s $a4 's/^(\tldadd (w\d+), (w\d+), \[x\d+\])$/\1\n\tadd \3, \3, \2/1' &&
      expect race-add-new race $ref $a4 race $a4 'multiset|final'
    x4=fetch_xor.4.relaxed.-.lse o4=fetch_or.4.relaxed.-.lse n4=fetch_nand.4.relaxed.-.baseline
    mutant race-xor-new atomics.s $x4 's/^(\tldeor (w\d+), (w\d+), \[x\d+\])$/\1\n\teor \3, \3, \2/1' &&
      expect race-xor-new race $ref $x4 race $x4 'saw its bit'
    mutant race-or-new atomics.s $o4 's/^(\tldset (w\d+), (w\d+), \[x\d+\])$/\1\n\torr \3, \3, \2/1' &&
      expect race-or-new race $ref $o4 race $o4 'its lane'
    mutant race-nand-and atomics.s $n4 'd/^\torn /1' && expect race-nand-and race $ref $n4 race $n4 'init returned'
    e8=exchange.8.relaxed.-.baseline
    mutant race-exchange-dropped atomics.s $e8 's/^\tstxr (w\d+), x\d+, \[x\d+\]$/\tmovz \1, #0, lsl #0/1' &&
      expect race-exchange-dropped race $ref $e8 race $e8 'returned twice|chain'
    k8=cas_strong.8.relaxed.relaxed.baseline
    mutant race-cas-no-write atomics.s $k8 's/^\tstxr (w\d+), x\d+, \[x\d+\]$/\tmovz \1, #0, lsl #0/1' &&
      expect race-cas-no-write race $ref $k8 race $k8 'multiset|final'
    st8=store.8.relaxed.-.baseline ld8=load.8.relaxed.-.baseline
    mutant race-store-drops atomics.s $st8 'd/^\tstr x/1' && expect race-store-drops race $ref $st8 race $st8 "writer's pattern"
    mutant race-load-zero atomics.s $ld8 's/^\tldr (x\d+), \[x\d+\]$/\tmovz \1, #0, lsl #0/1' &&
      expect race-load-zero race $ref $ld8 race $ld8 'torn value 0 '
    # The atomicity controls, reported, not gated (they depend on scheduling): an exclusive
    # loop as a plain load and store (lost updates), an 8-byte store split in two (torn values).
    report_race() {
      local name=$1 id=$2 m=$tmp/mut/$1
      link "$m" "$t" || { control "$name" missed "does not build"; return; }
      on $ref "$m/driver" race $ref "$race_m" "$id" > "$m/ledger" 2>&1
      if grep -q "^RUN race $id [^ ]* fail" "$m/ledger"; then
        control "$name" caught "$(grep -m1 "^RUN race $id" "$m/ledger" | cut -d' ' -f6- | cut -c1-120)"
      elif grep -q "^RUN race $id [^ ]* done" "$m/ledger"; then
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
    if on $ref "$t/driver" race $ref 1 $b4 > "$tmp/m1.ledger" 2>&1 || grep -q '^RUN race' "$tmp/m1.ledger"; then
      control race-budget missed "the driver accepts M=1"
    else control race-budget caught "M=1 refused"; fi
    # sigill (QEMU)
    if [ -n "$qemu" ]; then
      mutant baseline-lse atomics.s $l4 's/^\tldr (w\d+), (\[x\d+\])$/\t.arch_extension lse\n\tldadd wzr, \1, \2/1' &&
        expect baseline-lse sigill cortex-a53 $l4 sigill "$l4@cortex-a53" 'unexpected SIGILL'
      mutant lse-plain atomics.s $a4 's/^\tldadd (w\d+), (w\d+), (\[x\d+\])$/\tldr \2, \3/1' &&
        expect lse-plain sigill cortex-a53 $a4 sigill "$a4@cortex-a53" 'no SIGILL'
      # The report must be whole: a driver stopping after 900 rows (its required rows on
      # a64fx all come earlier), and a row reported twice.
      on a64fx "$t/driver" sigill a64fx > "$tmp/sigill-full.log" 2>&1
      LXA_ATOMICS_SIGILL_STOP=900 on a64fx "$t/driver" sigill a64fx > "$tmp/sigill-stop.log" 2>&1
      if { python3 -I "$dir/matrix.py" sigill "$tmp/sigill-stop.log" a64fx 1 0 || true; } 2>&1 > /dev/null | grep -q 'no end line'; then
        control sigill-early-exit caught "no end line"
      else control sigill-early-exit missed "a report of 900 rows accepted"; fi
      { head -n -1 "$tmp/sigill-full.log"; grep '^SIGILL ' "$tmp/sigill-full.log" | tail -1; tail -1 "$tmp/sigill-full.log"; } > "$tmp/sigill-dup.log"
      if { python3 -I "$dir/matrix.py" sigill "$tmp/sigill-dup.log" a64fx 1 0 || true; } 2>&1 > /dev/null | grep -q 'more than one report'; then
        control sigill-dup-report caught "more than one report"
      else control sigill-dup-report missed "a row reported twice accepted"; fi
    else
      echo "a64-atomics: the sigill controls are not run natively (D4)"
    fi
    # The matrix check refuses a matrix one row short, and one with an illegal row.
    head -n -1 "$dir/matrix.txt" > "$tmp/m-short.txt"
    { cat "$dir/matrix.txt"; echo "load 4 release - baseline"; } > "$tmp/m-illegal.txt"
    for f in m-short m-illegal; do
      if python3 -I "$dir/matrix.py" check "$tmp/$f.txt" > /dev/null; then control "matrix-$f" missed
      else control "matrix-$f" caught; fi
    done
  fi

  # The real run.
  : > "$t/ledger"
  sigill_cpus="" all_cpus="" race_roster=""
  declare -A seen_set=() feat_of=()
  race_cpus=()
  for c in "${cpus[@]}"; do
    on "$c" "$t/driver" single "$c" "$reps" > "$t/single-$c.log" 2>&1; st=$?
    [ $st -eq 0 ] || bad "seed $seed: driver single on $c exited $st: $(tail -1 "$t/single-$c.log")"
    read -r hl hr <<< "$(hwcap "$t/single-$c.log")"
    [ -n "${hl:-}" ] || { bad "seed $seed: driver single on $c printed no hwcap line"; continue; }
    if [ -n "$qemu" ]; then
      [ -z "${known[$c]:-}" ] || [ "${known[$c]}" = "$hl $hr" ] ||
        bad "model $c reports LSE $hl, LRCPC $hr; expected ${known[$c]}"
    else
      feat=$(grep -m1 '^Features' /proc/cpuinfo)
      for p in "atomics $hl" "lrcpc $hr"; do
        read -r name v <<< "$p"
        has=0; grep -qw "$name" <<< "$feat" && has=1
        [ $has = "$v" ] || bad "AT_HWCAP says $name $v, /proc/cpuinfo says $has"
      done
      for f in ${want_features[@]+"${want_features[@]}"}; do
        case $f in atomics) v=$hl ;; lrcpc) v=$hr ;; esac
        [ "$v" = 1 ] || bad "the CPU lacks $f, which LXA_A64_REQUIRE_CPU_FEATURES requires"
      done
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
      on "$c" "$t/driver" sigill "$c" > "$t/sigill-$c.log" 2>&1; st=$?
      [ $st -eq 0 ] || bad "seed $seed: driver sigill on $c exited $st: $(tail -1 "$t/sigill-$c.log")"
      python3 -I "$dir/matrix.py" sigill "$t/sigill-$c.log" "$c" "$hl" "$hr" >> "$t/ledger" ||
        bad "seed $seed: the sigill report on $c is not whole"
    fi
  done
  [ "$mode" = quick ] && race_cpus=("${cpus[-1]}")
  if [ -n "$qemu" ] && [ "$mode" = long ]; then
    for s in 00 10 11; do [ -n "${seen_set[$s]:-}" ] || bad "no model with LSE ${s:0:1}, LRCPC ${s:1:1}"; done
  fi
  for c in "${race_cpus[@]}"; do
    race_roster="${race_roster:+$race_roster,}$c:${feat_of[$c]:-00}"
    on "$c" "$t/driver" race "$c" "$race_m" > "$t/race-$c.log" 2>&1; st=$?
    [ $st -eq 0 ] || bad "seed $seed: driver race on $c exited $st: $(tail -1 "$t/race-$c.log")"
    grep '^RUN ' "$t/race-$c.log" >> "$t/ledger"
  done
  allow=no-lse,no-rcpc
  [ -z "$qemu" ] && [ ${#want_features[@]} -gt 0 ] && allow=""
  checks="single canary forced retry race"
  if [ -n "$qemu" ]; then
    checks="$checks sigill"
    [ -n "$sigill_cpus" ] || bad "no model lacks LSE or LRCPC, so SIGILL is not checked"
  else
    echo "a64-atomics: sigill: not run natively (D4: QEMU only)"
  fi
  # join CHECK LEDGER: against the CPUs the check ran on (the roster; sigill: its models).
  join() {
    local r=$all_cpus
    case $1 in race) r=$race_roster ;; sigill) r=$sigill_cpus ;; esac
    python3 -I "$dir/matrix.py" join "$1" "$2" --allow-skip "$allow" --cpus "$r"
  }
  for k in $checks; do
    join "$k" "$t/ledger" || bad "seed $seed: $k: coverage"
  done

  if [ "$seed" = "${seeds[0]}" ]; then
    # The ledger controls: each must fail its join, for every check.
    for v in removed dup skip noevidence arity nocpu; do
      ok=1
      for k in $checks; do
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
        esac > "$tmp/l-$v-$k"
        if join "$k" "$tmp/l-$v-$k" > /dev/null; then ok=0; echo "a64-atomics: the $k join accepts its ledger with $case1 $v"; fi
      done
      if [ $ok = 1 ]; then control "join-$v" caught "$checks"; else control "join-$v" missed; fi
    done
    if [ -n "$qemu" ]; then
      # A skip relabelled a done (with evidence) on a model lacking the row's path.
      sk=$(awk '$1 == "RUN" && $2 == "single" && $5 == "skip" { print $3, $4; exit }' "$t/ledger")
      read -r sc su <<< "$sk"
      awk -v c="$sc" -v u="$su" '$2 == "single" && $3 == c && $4 == u { $5 = "done"; $6 = "calls=1"; NF = 6 } { print }' "$t/ledger" > "$tmp/l-relabel"
      if join single "$tmp/l-relabel" > /dev/null; then control join-relabel-done missed "$sc on $su"
      else control join-relabel-done caught "$sc on $su"; fi
      # Every model's SIGILL records are required: the last model's removed must fail.
      lastc=${sigill_cpus##*,}; lastc=${lastc%%:*}
      awk -v c="$lastc" '!($2 == "sigill" && $4 == c)' "$t/ledger" > "$tmp/l-nomodel"
      if join sigill "$tmp/l-nomodel" > /dev/null; then control join-sigill-model missed "$lastc"
      else control join-sigill-model caught "without $lastc"; fi
    fi
    tags=""; [ -n "$qemu" ] && tags=qemu
    python3 -I "$dir/matrix.py" claims docs/ASM-aarch64.md run "$tmp/controls" $tags || fail=1
  fi
done
[ $fail -eq 0 ] && echo "a64-atomics: OK" || echo "a64-atomics: FAILED"
exit $fail
