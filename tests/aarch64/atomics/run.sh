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
# The driver's `single` (every check of driver.c, REPS 2, or 8 in long mode) runs on every CPU,
# its `race` (M 2000 operations a thread, or LXA_ATOMICS_RACE_M; long 20000) on the last quick
# model or natively, or in long mode on the first model of each feature set, and its `sigill`
# only under QEMU (D4), on each model lacking a feature, judged by `matrix.py sigill` against the
# expected mapping. Each check's ledger lines, over all CPUs, must then satisfy
# `matrix.py join`: every required case done on some CPU, no failure, no duplicate, no unknown
# case, and no skip but `no-lse` and `no-rcpc`, and natively under
# LXA_A64_REQUIRE_CPU_FEATURES (atomics,lrcpc: their names in /proc/cpuinfo; each must be present)
# no skip at all. Natively, sigill's cases are recorded `skip native` and not joined.
#
# Before that (on the first seed), each check is shown to fail. Mutants of single
# rows' functions, made by lib.sh's atomics_mutate on the assembly text, must fail the check and
# case named here (atomics_expect_fail): a byte compare-exchange's writeback widened (canary on
# both its mismatch and weak-failure exits), a halfword store widened (canary), a 4-byte load
# sign-extending (single), fetch_add returning the new value (single), a block writing a register
# outside its clobbers (single), a block setting NZCV (single), a compare-exchange without its
# writeback (single, and forced: the poison stays), an exclusive loop as a plain load and store
# (retry), a strong compare-exchange with the weak exit on a store failure (retry), and under QEMU
# a baseline row with an LSE instruction and an lse row with its LSE instruction a plain load
# (sigill, on cortex-a53). A driver expecting sp off by 8 must fail its sp check. Each check's
# ledger with every record of one case removed, with one line repeated, and with every `done` of
# one case made a skip must fail its join; and a matrix with a row removed, and with the illegal
# row `load 4 release - baseline` added, must fail the three-way matrix check.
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
    # The functional mutants: NAME FILE ROW EDIT... (FILE's function for ROW).
    nm=0
    mutant() {
      local name=$1 file=$2 id=$3; shift 3
      local m=$tmp/mut/$name p
      mkdir -p "$m"
      case $file in atomics.s) p=a ;; atomics_forced.s) p=f ;; atomics_retry.s) p=r ;; esac
      atomics_mutate "$t/$file" "$m/$file" "$(fname $p "$id")" "$@" || { bad "mutant $name: the edit does not apply"; return 1; }
    }
    # check NAME MODE CPU ROW CHECK CASE...: link the mutant, run the driver, expect each failure.
    expect() {
      local name=$1 md=$2 c=$3 id=$4 m=$tmp/mut/$1; shift 4
      link "$m" "$t" || { bad "mutant $name: does not build"; return; }
      if [ "$md" = sigill ]; then
        on "$c" "$m/driver" sigill "$c" > "$m/sigill.log" 2>&1
        python3 -I "$dir/matrix.py" sigill "$m/sigill.log" "$c" 0 0 > "$m/ledger"
      else
        on "$c" "$m/driver" "$md" "$c" "$reps" "$id" > "$m/ledger" 2>&1
      fi
      while [ $# -gt 0 ]; do
        atomics_expect_fail "$name" "$m/ledger" "$1" "$2" || fail=1
        nm=$((nm + 1)); shift 2
      done
    }
    w1=cas_weak.1.acq_rel.acquire.baseline
    mutant cas-writeback-wide atomics.s $w1 's/^\tstrb (w\d+), /\tstr \1, /1' &&
      mutant cas-writeback-wide atomics_forced.s $w1 's/^\tstrb (w\d+), /\tstr \1, /2' &&
      expect cas-writeback-wide single $ref $w1 canary "$w1@0@mismatch" canary "$w1@0@weakfail"
    s2=store.2.relaxed.-.baseline
    mutant store-wide atomics.s $s2 's/^\tstrh /\tstr /1' && expect store-wide single $ref $s2 canary "$s2@0@op"
    l4=load.4.relaxed.-.baseline
    mutant load-sext atomics.s $l4 's/^\tldr w(\d+), /\tldrsw x\1, /1' && expect load-sext single $ref $l4 single $l4
    a4=fetch_add.4.relaxed.-.lse
    mutant fetch-add-new atomics.s $a4 's/^(\tldadd (w\d+), (w\d+), \[x\d+\])$/\1\n\tadd \3, \3, \2/1' &&
      expect fetch-add-new single $ref $a4 single $a4
    mutant writes-input atomics.s $l4 's/^(\tldr w\d+, \[(x\d+)\])$/\1\n\tadd \2, \2, #1/1' &&
      expect writes-input single $ref $l4 single $l4
    mutant sets-flags atomics.s $l4 's/^(\tldr (w\d+), \[x\d+\])$/\1\n\tcmp \2, \2/1' &&
      expect sets-flags single $ref $l4 single $l4
    mutant cas-no-writeback atomics.s $w1 'd/^\tstrb /1' &&
      mutant cas-no-writeback atomics_forced.s $w1 'd/^\tstrb /2' &&
      expect cas-no-writeback single $ref $w1 single $w1 forced $w1
    b4=fetch_add.4.relaxed.-.baseline
    mutant plain-rmw atomics_retry.s $b4 's/^\tldxr /\tldr /1' \
        's/^\tstxr (w\d+), (w\d+), (\[x\d+\])$/\tstr \2, \3\n\tmovz \1, #0, lsl #0/1' &&
      expect plain-rmw single $ref $b4 retry $b4
    c4=cas_strong.4.relaxed.relaxed.baseline
    mutant strong-weak-exit atomics_retry.s $c4 's/^\tcbnz (w\d+), (\.La\d+)_retry$/\tcbnz \1, \2_fail/1' &&
      expect strong-weak-exit single $ref $c4 retry $c4
    if [ -n "$qemu" ]; then
      mutant baseline-lse atomics.s $l4 's/^\tldr (w\d+), (\[x\d+\])$/\t.arch_extension lse\n\tldadd wzr, \1, \2/1' &&
        expect baseline-lse sigill cortex-a53 $l4 sigill $l4
      mutant lse-plain atomics.s $a4 's/^\tldadd (w\d+), (w\d+), (\[x\d+\])$/\tldr \2, \3/1' &&
        expect lse-plain sigill cortex-a53 $a4 sigill $a4
    else
      echo "a64-atomics: the sigill mutants are not run natively (D4)"
    fi
    LXA_ATOMICS_SP_SKEW=8 on $ref "$t/driver" single $ref 1 $l4 > "$tmp/skew.ledger" 2>&1
    atomics_expect_fail sp-skew "$tmp/skew.ledger" single $l4 || fail=1
    nm=$((nm + 1))
    # The matrix check refuses a matrix one row short, and one with an illegal row.
    head -n -1 "$dir/matrix.txt" > "$tmp/m-short.txt"
    { cat "$dir/matrix.txt"; echo "load 4 release - baseline"; } > "$tmp/m-illegal.txt"
    for f in m-short m-illegal; do
      if python3 -I "$dir/matrix.py" check "$tmp/$f.txt" > /dev/null; then bad "the matrix check accepts $f"; fi
      nm=$((nm + 1))
    done
  fi

  # The real run.
  : > "$t/ledger"
  declare -A seen_set=()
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
    grep '^RUN ' "$t/single-$c.log" >> "$t/ledger"
    if [ -z "${seen_set[$hl$hr]:-}" ]; then
      seen_set[$hl$hr]=$c
      [ "$mode" = long ] && race_cpus+=("$c")
    fi
    if [ -n "$qemu" ] && [ "$hl$hr" != 11 ]; then
      on "$c" "$t/driver" sigill "$c" > "$t/sigill-$c.log" 2>&1
      python3 -I "$dir/matrix.py" sigill "$t/sigill-$c.log" "$c" "$hl" "$hr" >> "$t/ledger"
    fi
  done
  [ "$mode" = quick ] && race_cpus=("${cpus[-1]}")
  if [ -n "$qemu" ] && [ "$mode" = long ]; then
    for s in 00 10 11; do [ -n "${seen_set[$s]:-}" ] || bad "no model with LSE ${s:0:1}, LRCPC ${s:1:1}"; done
  fi
  for c in "${race_cpus[@]}"; do
    on "$c" "$t/driver" race "$c" "$race_m" > "$t/race-$c.log" 2>&1; st=$?
    [ $st -eq 0 ] || bad "seed $seed: driver race on $c exited $st: $(tail -1 "$t/race-$c.log")"
    grep '^RUN ' "$t/race-$c.log" >> "$t/ledger"
  done
  allow=no-lse,no-rcpc
  [ -z "$qemu" ] && [ ${#want_features[@]} -gt 0 ] && allow=""
  checks="single canary forced retry race"
  if [ -n "$qemu" ]; then checks="$checks sigill"
  else
    python3 -I "$dir/matrix.py" required sigill | sed 's/^/RUN sigill /; s/$/ native skip native/' >> "$t/ledger"
    echo "a64-atomics: sigill: recorded skip native for every case (D4: QEMU only)"
  fi
  for k in $checks; do
    python3 -I "$dir/matrix.py" join "$k" "$t/ledger" --allow-skip "$allow" || bad "seed $seed: $k: coverage"
  done

  if [ "$seed" = "${seeds[0]}" ]; then
    # The ledger self-tests: each must fail its join.
    for k in $checks; do
      case1=$(awk -v k="$k" '$1 == "RUN" && $2 == k && $5 == "done" { print $3; exit }' "$t/ledger")
      awk -v k="$k" -v c="$case1" '!($2 == k && $3 == c)' "$t/ledger" > "$tmp/l-removed"
      awk -v k="$k" -v c="$case1" '{ print } $2 == k && $3 == c && !d { print; d = 1 }' "$t/ledger" > "$tmp/l-dup"
      awk -v k="$k" -v c="$case1" '$2 == k && $3 == c && $5 == "done" { $5 = "skip no-lse" } { print }' "$t/ledger" > "$tmp/l-skip"
      for v in removed dup skip; do
        if python3 -I "$dir/matrix.py" join "$k" "$tmp/l-$v" --allow-skip "$allow" > /dev/null; then
          bad "the $k join accepts its ledger with $case1 $v"
        fi
        nm=$((nm + 1))
      done
    done
    echo "a64-atomics: $nm self-tests run"
  fi
done
[ $fail -eq 0 ] && echo "a64-atomics: OK" || echo "a64-atomics: FAILED"
exit $fail
