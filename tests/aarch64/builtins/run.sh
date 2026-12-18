#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 builtins and select harness (milestone 19, step 19.3; PLAN.md, *Testing*,
# "Builtins and Select"; generator tests/A64BuiltinsGen.lean), the AArch64 counterpart of
# tests/builtins/run.sh:
#   tests/aarch64/builtins/run.sh [quick|long] [SEED...]                     (arm64; quick, seed 1)
#   PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/builtins/run.sh ...
# Both modes generate the directed families (every builtin at every width, Select.gpr and
# Select.csel at every condition and width with NZCV from the trampoline and from an emitted
# cmp, Const.movImm's forms, trap) and random cases: 300 (quick) or 3000 (long). Follows
# docs/AARCH64-TOOLCHAIN.md: the AArch64 `gcc` and `as` under their native names, every AArch64
# program run under `${LXA_EXEC:-}` (in its own directory, with `ulimit -c 0`: QEMU writes a core
# file for a fatal guest signal otherwise), bounded by `timeout ${LXA_BUILTINS_TIMEOUT:-600}`
# (seconds). Further AArch64 binutils can be given in LXA_A64_EXTRA_BIN (directories of tools
# under their native names, separated by spaces): the harness then runs once more with each,
# first on PATH and given to `gcc -B`.
#
# Per seed, the blocks (builtins.s, assembled with `as --fatal-warnings`) are linked -pie with
# the C driver and trampoline and run (driver.c: every run of every case against GCC's builtins
# and C's comparisons and ternaries, every register but dst, x30, NZCV and sp preserved, sp
# aligned at the call; trap raising SIGTRAP at its brk #0x3e8, GCC's __builtin_trap()); the driver
# must report exactly the cases, runs and checks this script computes from the generator's
# inventory (builtins.txt), with no failure, and its tallies must match the inventory too: the
# runs of every builtin and width (with at least the edge values whose low bits are zero), and of
# every select kind, condition, width and flag source, in which the operands differed both with
# the condition holding and not (only holding, for al and nv). The inventory must hold exactly the
# directed families written out below, and random cases of every kind but trap, with aliased
# registers; the driver's table must be the inventory.
#
# Before that, each check is shown to fail: every mutant (mut/: a block broken one way) must fail
# with exactly the classes of failure listed below for it, and its pristine twin, run on the same
# inputs, must pass; a run of all but the last case must fail the count and tally checks; a
# trampoline that enters every block with sp off by 8 must fail the sp check in every case run;
# an inventory without one directed case must fail the coverage check. Natively (LXA_EXEC unset)
# the driver's --sigbus-selftest must see a load through a misaligned sp fault; under QEMU, which
# never faults on one, it is skipped and the skip is printed, and the driver's explicit sp check
# stands in for it.
set -uo pipefail
export LC_ALL=C
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
tools="as ld"
if [ -n "${LXA_A64_EXTRA_BIN:-}" ] && [ -z "${LXA_A64_BUILTINS_INNER:-}" ]; then
  abs=""
  for d in $LXA_A64_EXTRA_BIN; do
    a=$(cd "$d" 2>/dev/null && pwd -P) || { echo "a64-builtins: LXA_A64_EXTRA_BIN: no directory $d"; exit 2; }
    for t in $tools; do
      [ -x "$a/$t" ] || { echo "a64-builtins: LXA_A64_EXTRA_BIN: no executable $a/$t"; exit 2; }
    done
    abs="$abs $a"
  done
  st=0
  LXA_A64_BUILTINS_INNER=1 "$self" "$@" || st=$?
  for d in $abs; do
    s=0; LXA_A64_BUILTINS_INNER=1 LXA_A64_BUILTINS_DIR="$d" PATH="$d:$PATH" "$self" "$@" || s=$?
    [ $s -gt $st ] && st=$s
  done
  exit $st
fi
cd "$(dirname "$0")/../../.."
mode=${1:-quick}; shift || true
case $mode in
  quick) count=300 ;;
  long) count=3000 ;;
  *) echo "usage: tests/aarch64/builtins/run.sh [quick|long] [SEED...]"; exit 2 ;;
esac
seeds=("$@"); [ ${#seeds[@]} -eq 0 ] && seeds=(1)
read -r -a ex <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "a64-builtins: on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)"
  exit 2
fi
B=()
if [ -n "${LXA_A64_BUILTINS_DIR:-}" ]; then
  B=("-B$LXA_A64_BUILTINS_DIR/")
  for t in $tools; do
    got=$(command -v "$t") && got=$(cd "$(dirname "$got")" && pwd -P)
    [ "$got" = "$LXA_A64_BUILTINS_DIR" ] || { echo "a64-builtins: $t is $(command -v "$t"), not from $LXA_A64_BUILTINS_DIR"; exit 2; }
  done
fi
cc() { gcc ${B[@]+"${B[@]}"} "$@"; }
lake build a64-builtins-gen >/dev/null || { echo "a64-builtins: build failed"; exit 2; }
gen=$PWD/.lake/build/bin/a64-builtins-gen
dir=$PWD/tests/aarch64/builtins
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
timeout_s=${LXA_BUILTINS_TIMEOUT:-600}
# No core files: QEMU user mode writes one into the current directory for every fatal guest
# signal (the trap cases' children) unless the limit is 0 (step 19.0's probe).
ulimit -c 0
fail=0
echo "a64-builtins: $mode ($count random cases), seeds ${seeds[*]}"
echo "as: $(command -v as): $(as --version | head -1)"
echo "gcc: $(command -v gcc)${B[*]:+ ${B[*]}}: $(gcc --version | head -1); as for gcc: $(cc -print-prog-name=as)"
bad() { echo "a64-builtins: FAIL: $*"; fail=1; }

cc -fPIE -O2 -Wall -Wextra -Werror -c -o "$tmp/trampoline.o" "$dir/trampoline.S" ||
  { echo "a64-builtins: trampoline.S does not assemble"; exit 1; }

# Assemble DIR/builtins.s and link DIR/builtins_test.
build() {
  as --fatal-warnings -o "$1/builtins.o" "$1/builtins.s" 2> "$1/as.err" ||
    { echo "as rejects $1/builtins.s:"; head -5 "$1/as.err"; return 1; }
  cc -fPIE -O2 -Wall -Wextra -Werror -I"$1" -c -o "$1/driver.o" "$dir/driver.c" &&
    cc -pie -o "$1/builtins_test" "$1/driver.o" "$tmp/trampoline.o" "$1/builtins.o"
}

# Run DIR/builtins_test ARGS... in DIR (where any core file would go), stdout to LOG: xrun DIR LOG ARGS...
xrun() {
  local d=$1 log=$2; shift 2
  (cd "$d" && timeout "$timeout_s" "${ex[@]}" ./builtins_test "$@" > "$log" 2> "$log.err")
}

# The runs of a case (driver.c: 96 for a builtin, 64 or 40 for a select with NZCV from the
# trampoline or a cmp, 4 for movImm, 2 for trap) and its checks (35 a run; 38 for trap).
runs_awk='
function get(k,   i) { for (i = 2; i <= NF; i++) if (index($i, k "=") == 1) return substr($i, length(k) + 2); return "" }
function runs(kind, flags) {
  if (kind == "bswap" || kind == "clz" || kind == "ctz") return 96
  if (kind == "gpr" || kind == "csel") return flags == "cmp" ? 40 : 64
  if (kind == "movimm") return 4
  return 2
}'

# The number of cases, runs and checks the driver must report for inventory $1.
expect() {
  awk "$runs_awk"'
  { k = get("kind"); r = runs(k, get("flags")); R += r; K += (k == "trap") ? 38 : 35 * r; C++ }
  END { printf "%d cases, %d runs, %d checks", C, R, K }' "$1"
}

# The driver's log $1 must end with exactly the counts $2 and no failure.
report_ok() {
  [ "$(tail -n 1 "$1")" = "builtins: $2, 0 failures" ]
}

# The driver's tallies in log $2 against inventory $1: every key once, its runs exactly, the
# zero-input runs of a builtin at least the edge values' (0, the low bits zero under ones, and
# the single bits at or above the width: 66 - w a case), and in every select key runs whose
# operands differ with the condition holding and with it failing (al and nv: holding only).
tallies() {
  awk "$runs_awk"'
  FNR == NR {
    k = get("kind"); w = get("w")
    if (k == "bswap" || k == "clz" || k == "ctz") { key = k " " w; zmin[key] += 66 - w }
    else if (k == "gpr" || k == "csel") key = k " " get("cc") " " w " " get("flags")
    else if (k == "movimm") key = k " " w
    else key = k
    want[key] += runs(k, get("flags")); next
  }
  $1 == "tally" {
    key = ""; for (i = 2; i <= NF && $i !~ /=/; i++) key = key (key == "" ? "" : " ") $i
    seen[key]++; r = get("runs")
    if (r != want[key] + 0) { printf "tally %s: %d runs, expected %d\n", key, r, want[key]; err++ }
    if (key in zmin && get("zero") < zmin[key]) { printf "tally %s: %d runs at a zero input, expected at least %d\n", key, get("zero"), zmin[key]; err++ }
    if ($2 == "gpr" || $2 == "csel") {
      t = get("taken"); n = get("not"); always = ($3 == "al" || $3 == "nv")
      if (t < 1 || (always ? n != 0 : n < 1)) { printf "tally %s: %d distinguishing runs taken, %d not\n", key, t, n; err++ }
    }
  }
  END {
    nk = split("bswap clz ctz", bk, " "); split("16 32 64", bw, " ")
    split("eq ne cs cc mi pl vs vc hi ls ge lt gt le al nv", ccs, " ")
    for (i = 1; i <= nk; i++) for (j = 1; j <= 3; j++) need[bk[i] " " bw[j]] = 1
    split("gpr csel", sk, " "); split("tramp cmp", fl, " ")
    for (i = 1; i <= 2; i++) for (c = 1; c <= 16; c++) for (j = 2; j <= 3; j++) for (f = 1; f <= 2; f++)
      need[sk[i] " " ccs[c] " " bw[j] " " fl[f]] = 1
    need["movimm 32"] = 1; need["movimm 64"] = 1; need["trap"] = 1
    for (key in need) if (seen[key] != 1) { printf "tally %s: printed %d times, expected once\n", key, seen[key]; err++ }
    for (key in seen) if (!(key in need)) { printf "unexpected tally %s\n", key; err++ }
    for (key in want) if (!(key in need)) { printf "unexpected case key %s\n", key; err++ }
    exit err > 0
  }' "$1" "$2"
}

# The inventory $1 holds the directed families exactly and random cases ($2 of them) of every kind
# but trap, with aliased registers.
coverage() {
  awk -v count="$2" '
  function get(k,   i) { for (i = 2; i <= NF; i++) if (index($i, k "=") == 1) return substr($i, length(k) + 2); return "" }
  {
    tag = get("tag"); k = get("kind"); w = get("w"); f = get("flags"); tags[tag]++
    if (tag == "bit") bit[k " " w]++
    else if (tag == "sel-gpr" || tag == "sel-csel") sel[tag " " k " " get("cc") " " w " " f]++
    else if (tag == "movimm") mi[w " " get("imm")]++
    else if (tag == "random") {
      rk[k]++
      if ((k == "bswap" || k == "clz" || k == "ctz") && get("src") == get("dst")) alias["src=dst"]++
      if (k == "csel" && (get("a") == get("dst") || get("b") == get("dst"))) alias["csel dst=a or b"]++
      if (f == "cmp" && get("ra") == get("rb")) alias["cmp ra=rb"]++
      if (f == "cmp" && get("cw") != w) alias["cmp at the other width"]++
    }
  }
  END {
    want["bit"] = 3 * 3 * 3; want["sel-gpr"] = 16 * 2 * 4; want["sel-csel"] = 16 * 2 * 5
    want["movimm"] = 14 + 8; want["trap"] = 1; want["random"] = count
    for (t in want) if (tags[t] != want[t]) { printf "family %s: %d cases, expected %d\n", t, tags[t], want[t]; err++ }
    for (t in tags) if (!(t in want)) { printf "unexpected family %s (%d cases)\n", t, tags[t]; err++ }
    split("bswap clz ctz", bk, " "); split("16 32 64", ws, " ")
    for (i = 1; i <= 3; i++) for (j = 1; j <= 3; j++)
      if (bit[bk[i] " " ws[j]] != 3) { printf "family bit: %d %s cases at %d bits, expected 3\n", bit[bk[i] " " ws[j]], bk[i], ws[j]; err++ }
    split("eq ne cs cc mi pl vs vc hi ls ge lt gt le al nv", ccs, " ")
    for (c = 1; c <= 16; c++) for (j = 2; j <= 3; j++) {
      split("sel-gpr gpr tramp 2|sel-gpr gpr cmp 2|sel-csel csel tramp 3|sel-csel csel cmp 2", rows, "|")
      for (r = 1; r <= 4; r++) {
        split(rows[r], x, " "); key = x[1] " " x[2] " " ccs[c] " " ws[j] " " x[3]
        if (sel[key] != x[4]) { printf "family %s: %d cases %s %d %s, expected %d\n", x[1], sel[key], ccs[c], ws[j], x[3], x[4]; err++ }
      }
    }
    # Const.movImm: one movz, movz at a higher halfword, movn, orr, and movz/movn with movks.
    n64 = split("0x0 0x1 0xffff 0x10000 0x12340000 0x1234000000000000 0xffffffffffff1234 0xffffffffffffffff 0x5555555555555555 0xffff0000ffff1234 0x1234000056780000 0x8000000000000000 0x123456789abcdef 0xfedcba9876543210", i64, " ")
    n32 = split("0x0 0x1 0xffff 0xffff1234 0xff00ff00 0x12345678 0x80000000 0xffffffff", i32, " ")
    for (i = 1; i <= n64; i++) if (mi["64 " i64[i]] != 1) { printf "family movimm: %d cases of %s at 64 bits, expected 1\n", mi["64 " i64[i]], i64[i]; err++ }
    for (i = 1; i <= n32; i++) if (mi["32 " i32[i]] != 1) { printf "family movimm: %d cases of %s at 32 bits, expected 1\n", mi["32 " i32[i]], i32[i]; err++ }
    nk = split("bswap clz ctz gpr csel movimm", kinds, " ")
    for (i = 1; i <= nk; i++) if (rk[kinds[i]] < 1) { printf "random: no %s case\n", kinds[i]; err++ }
    na = split("src=dst|csel dst=a or b|cmp ra=rb|cmp at the other width", al, "|")
    for (i = 1; i <= na; i++) if (alias[al[i]] < 1) { printf "random: no case with %s\n", al[i]; err++ }
    exit err > 0
  }' "$1"
}

# The classes of the failures of case $2 in log $1, sorted, separated by spaces.
classes() {
  grep -E "^FAIL case $2 run [0-9]+ \[" "$1" | sed -E 's/^[^[]*\[([a-z0-9]+)\].*/\1/' |
    sort -u | tr '\n' ' ' | sed 's/ $//'
}

if [ -z "${LXA_EXEC:-}" ]; then
  mkdir -p "$tmp/sigbus"
  printf '#define BT_NCASES 0\nstatic const struct bt_case bt_cases[1];\n' > "$tmp/sigbus/builtins_cases.h"
  if cc -fPIE -O2 -I"$tmp/sigbus" -o "$tmp/sigbus/builtins_test" "$dir/driver.c" "$tmp/trampoline.o" -pie; then
    xrun "$tmp/sigbus" "$tmp/sigbus/run.log" --sigbus-selftest || { bad "the SIGBUS self-test"; cat "$tmp/sigbus/run.log"; }
  else
    bad "the SIGBUS self-test does not build"
  fi
else
  echo "a64-builtins: skipped under QEMU (LXA_EXEC set): the native SIGBUS self-test of a misaligned"\
    "sp (QEMU user mode never faults on one, step 17.0a's probe 3); the driver checks sp's"\
    "alignment at every block's entry explicitly instead"
fi

# The mutants (A64BuiltinsGen.mutants) and the classes of failure each must cause, exactly.
declare -A mclass
mclass=([bswap16-no-and]="upper" [bswap32-as-x]="upper value" [clz16-no-orr]="zero"
  [clz32-as-x]="value zero" [ctz16-no-orr]="zero" [ctz64-as-w32]="value zero"
  [csel-swapped]="select" [csel-inverted]="select" [csel-w32-as-x]="upper" [extra-reg]="reg"
  [flags]="nzcv" [sp]="sp" [movimm-halfword]="value" [trap-nop]="trap" [trap-udf]="trap")

for seed in "${seeds[@]}"; do
  out=$tmp/$seed
  "$gen" "$seed" "$count" "$out" > "$out.gen" 2>&1 || { bad "seed $seed: a64-builtins-gen:"; head -5 "$out.gen"; continue; }
  build "$out" || { bad "seed $seed: the blocks do not build"; continue; }
  build "$out/mut" || { bad "seed $seed: the mutants do not build"; continue; }
  inv=$out/builtins.txt
  ncases=$(sed -n 's/^#define BT_NCASES \([0-9][0-9]*\)$/\1/p' "$out/builtins_cases.h")
  [ "$ncases" = "$(wc -l < "$inv")" ] || bad "seed $seed: the table has ${ncases:-no} cases, the inventory $(wc -l < "$inv")"
  for d in "$out" "$out/mut"; do
    xrun "$d" "$d/table.txt" --table && cmp -s "$d/table.txt" "$d/builtins.txt" ||
      bad "seed $seed: the driver's table in $d is not the inventory"
  done

  # The mutants: each fails exactly as listed, each twin passes, and they are exactly the listed ones.
  names=$(sed -n -E 's/.* mutant=([a-z0-9-]+)$/\1/p' "$out/mut/builtins.txt" | sort | tr '\n' ' ')
  [ "$names" = "$(printf '%s\n' "${!mclass[@]}" | sort | tr '\n' ' ')" ] || bad "seed $seed: the mutants are $names"
  st=0; xrun "$out/mut" "$out/mut/run.log" "$seed" || st=$?
  { [ $st -eq 1 ] && tail -n 1 "$out/mut/run.log" | grep -q '^builtins: '; } ||
    bad "seed $seed: the mutants' driver exited $st, not 1 after its summary"
  k=0; f0=$fail; nm=0
  while read -r line; do
    role=${line##* }; m=${role#*=}
    got=$(classes "$out/mut/run.log" "$k")
    case $role in
      twin=*) [ -z "$got" ] || bad "seed $seed: the twin of mutant $m fails ($got)" ;;
      mutant=*) nm=$((nm + 1))
        [ "$got" = "${mclass[$m]}" ] || bad "seed $seed: mutant $m: the driver reports [$got], expected [${mclass[$m]}]" ;;
      *) bad "seed $seed: mut/builtins.txt line $((k + 1)) has no role" ;;
    esac
    k=$((k + 1))
  done < "$out/mut/builtins.txt"
  [ $fail -eq "$f0" ] && echo "seed $seed: $nm mutants, each failing exactly as expected, and their twins passing"

  # The cases.
  want=$(expect "$inv")
  coverage "$inv" "$count" > "$out/coverage.log" || { bad "seed $seed: coverage:"; head -20 "$out/coverage.log"; }
  st=0; xrun "$out" "$out/run.log" "$seed" || st=$?
  if [ $st -ne 0 ] || ! report_ok "$out/run.log" "$want"; then
    [ $st -eq 124 ] && echo "timed out after $timeout_s s"
    bad "seed $seed: the driver (exit $st), expected \"builtins: $want, 0 failures\":"
    grep -m 20 -E '^(FAIL|builtins)' "$out/run.log"
  else
    echo "seed $seed: $(tail -n 1 "$out/run.log")"
  fi
  if tallies "$inv" "$out/run.log" > "$out/tallies.log"; then
    echo "seed $seed: $(grep -c '^tally' "$out/run.log") tallies agree with the inventory"
  else
    bad "seed $seed: the tallies:"; head -20 "$out/tallies.log"
  fi

  # The checks of this script fail when they should.
  last=$((ncases - 1))
  st=0; xrun "$out" "$out/short.log" "$seed" "$last" || st=$?
  report_ok "$out/short.log" "$want" && bad "seed $seed: a run of $last cases passes the count check"
  tallies "$inv" "$out/short.log" > /dev/null && bad "seed $seed: a run of $last cases passes the tally check"
  st=0; xrun "$out" "$out/badsp.log" "$seed" "$ncases" sp || st=$?
  nontrap=$(grep -vc ' kind=trap ' "$inv")
  nsp=$(grep -E '^FAIL case [0-9]+ run [0-9]+ \[spcall\]' "$out/badsp.log" | awk '{print $3}' | sort -u | wc -l)
  { [ $st -eq 1 ] && [ "$nsp" -eq "$nontrap" ] && ! grep -E '^FAIL' "$out/badsp.log" | grep -vq '\[spcall\]'; } ||
    bad "seed $seed: a trampoline with sp off by 8: exit $st, $nsp of $nontrap cases fail the sp check"
  for t in bit sel-csel movimm trap; do
    l=$(grep -n -m 1 " tag=$t\$" "$inv" | cut -d: -f1)
    sed "${l}d" "$inv" > "$out/shrunk.txt"
    coverage "$out/shrunk.txt" "$count" > /dev/null && bad "seed $seed: an inventory without line $l ($t) passes the coverage check"
  done
done
[ $fail -eq 0 ] && echo "a64-builtins: ok"
exit $fail
