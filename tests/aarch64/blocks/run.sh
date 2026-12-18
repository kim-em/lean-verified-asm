#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 blocks harness (milestone 19, step 19.6; PLAN.md, *Testing*, "Block copy and set";
# generator tests/A64BlockGen.lean), the AArch64 counterpart of tests/blocks/run.sh:
#   tests/aarch64/blocks/run.sh [quick|long] [SEED...]                       (arm64; quick, seed 1)
#   PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/blocks/run.sh ...
# Both modes generate every size 0 to 512 at every alignment 1 to 16, a copy and a set each (quick)
# or four of each (long), with random forms, registers, displacements, fills and placements, and
# the directed families; follows docs/AARCH64-TOOLCHAIN.md: the AArch64 `gcc`, `as` and `objdump`
# under their native names, every AArch64 program run under `${LXA_EXEC:-}`, bounded by
# `timeout ${LXA_BLOCKS_TIMEOUT:-600}` (seconds). Further AArch64 binutils can be given in
# LXA_A64_EXTRA_BIN (directories of tools under their native names, separated by spaces): the
# harness then runs once more with each, first on PATH and given to `gcc -B`.
#
# Per seed, the blocks (blocks.s, assembled with `as --fatal-warnings`) are linked -pie with the C
# driver and trampoline and run (driver.c: every run of every case against GCC's memcpy and
# memset in an arena between guard pages, with canaries, every register outside the clobbers,
# NZCV and sp preserved, sp aligned); the driver must report exactly the cases, runs and checks
# this script computes from the generator's inventory (blocks.txt), with no failure. The
# inventory must cover the grid exactly (every size and alignment, copy and set, `draws` times
# each) with every combination of kind, form and misaligned accesses at least 100 times and sp
# bases, one base for both operands and register fills among the random cases, and each
# directed family with exactly the number of cases this script expects (the `disp` family with
# exactly the sizes and displacements written out below); the driver's table must hold the
# inventory's values; and check_blocks.py's model of the assembled instructions (objdump) must
# agree with every function: exact source and destination footprints, values, aligned accesses
# without misaligned ones, exact clobbers, no sp or flag write, the form; and must have seen
# unaligned accesses of every width among the cases that allow them.
#
# Before that, each check is shown to fail: the mutants (mut/: blocks broken one way each) must
# fail the driver's and the model's checks this script expects of each by name (a misaligned
# access without misaligned accesses allowed is the model's alone: Linux user space does not
# fault on it, natively or under QEMU); a run of all but the last case must fail the count
# check; a driver whose sp is off by 8 must fail its sp check; an inventory with a grid or a
# directed case removed must fail the coverage check; and the model must refuse an inventory
# without its last function, with a loop marked unrolled, and with a clobber list one register
# short or one too long. Natively (LXA_EXEC unset) the driver's --sigbus-selftest must see a load
# through a misaligned sp fault (so sp-based blocks would fault on a misaligned sp); under QEMU,
# which never faults on one, it is skipped and the skip is printed, and the driver's explicit sp
# check stands in for it.
set -uo pipefail
export LC_ALL=C
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
tools="as objdump"
if [ -n "${LXA_A64_EXTRA_BIN:-}" ] && [ -z "${LXA_A64_BLOCKS_INNER:-}" ]; then
  abs=""
  for d in $LXA_A64_EXTRA_BIN; do
    a=$(cd "$d" 2>/dev/null && pwd -P) || { echo "a64-blocks: LXA_A64_EXTRA_BIN: no directory $d"; exit 2; }
    for t in $tools; do
      [ -x "$a/$t" ] || { echo "a64-blocks: LXA_A64_EXTRA_BIN: no executable $a/$t"; exit 2; }
    done
    abs="$abs $a"
  done
  st=0
  LXA_A64_BLOCKS_INNER=1 "$self" "$@" || st=$?
  for d in $abs; do
    s=0; LXA_A64_BLOCKS_INNER=1 LXA_A64_BLOCKS_DIR="$d" PATH="$d:$PATH" "$self" "$@" || s=$?
    [ $s -gt $st ] && st=$s
  done
  exit $st
fi
cd "$(dirname "$0")/../../.."
mode=${1:-quick}; shift || true
case $mode in
  quick) draws=1 ;;
  long) draws=4 ;;
  *) echo "usage: tests/aarch64/blocks/run.sh [quick|long] [SEED...]"; exit 2 ;;
esac
seeds=("$@"); [ ${#seeds[@]} -eq 0 ] && seeds=(1)
read -r -a ex <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "a64-blocks: on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)"
  exit 2
fi
B=()
if [ -n "${LXA_A64_BLOCKS_DIR:-}" ]; then
  B=("-B$LXA_A64_BLOCKS_DIR/")
  for t in $tools; do
    got=$(command -v "$t") && got=$(cd "$(dirname "$got")" && pwd -P)
    [ "$got" = "$LXA_A64_BLOCKS_DIR" ] || { echo "a64-blocks: $t is $(command -v "$t"), not from $LXA_A64_BLOCKS_DIR"; exit 2; }
  done
fi
cc() { gcc ${B[@]+"${B[@]}"} "$@"; }
lake build a64-blocks-gen >/dev/null || { echo "a64-blocks: build failed"; exit 2; }
gen=$PWD/.lake/build/bin/a64-blocks-gen
dir=tests/aarch64/blocks
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
timeout_s=${LXA_BLOCKS_TIMEOUT:-600}
fail=0
echo "a64-blocks: $mode, seeds ${seeds[*]}"
echo "as: $(command -v as): $(as --version | head -1)"
echo "objdump: $(command -v objdump): $(objdump --version | head -1)"
echo "gcc: $(command -v gcc)${B[*]:+ ${B[*]}}: $(gcc --version | head -1); as for gcc: $(cc -print-prog-name=as)"
bad() { echo "a64-blocks: FAIL: $*"; fail=1; }

cc -fPIE -O2 -Wall -Wextra -Werror -c -o "$tmp/trampoline.o" "$dir/trampoline.S" ||
  { echo "a64-blocks: trampoline.S does not assemble"; exit 1; }

# Assemble DIR/blocks.s, link DIR/blocks_test, disassemble DIR/od.txt.
build() {
  as --fatal-warnings -o "$1/blocks.o" "$1/blocks.s" 2> "$1/as.err" ||
    { echo "as rejects $1/blocks.s:"; head -5 "$1/as.err"; return 1; }
  cc -fPIE -O2 -Wall -Wextra -Werror -I"$1" -c -o "$1/driver.o" "$dir/driver.c" &&
    cc -pie -o "$1/blocks_test" "$1/driver.o" "$tmp/trampoline.o" "$1/blocks.o" || return 1
  objdump -d -M no-aliases --no-show-raw-insn "$1/blocks.o" > "$1/od.txt" || return 1
}

# The number of cases, runs and checks the driver must report for inventory $1 (driver.c: a
# fill-is-base case runs once, every other case twice; a run has 35 checks less one per clobber).
expect() {
  awk '{
    nc = 0; low = 0
    for (i = 2; i <= NF; i++) {
      if ($i ~ /^clob=/) { c = substr($i, 6); nc = (c == "-") ? 0 : split(c, parts, ",") }
      if ($i == "low=1") low = 1
    }
    runs = low ? 1 : 2; R += runs; K += runs * (35 - nc); C++
  } END { printf "%d cases, %d runs, %d checks", C, R, K }' "$1"
}

# The driver's log $1 must end with exactly the counts $2 and no failure.
report_ok() {
  [ "$(tail -n 1 "$1")" = "blocks: $2, 0 failures" ]
}

# The inventory $1 covers the grid (draws $2) and the directed families exactly.
coverage() {
  awk -v draws="$2" '
  function get(k,   i) { for (i = 2; i <= NF; i++) if (index($i, k "=") == 1) return substr($i, length(k) + 2); return "" }
  {
    tag = get("tag"); kind = get("kind"); n = get("n"); al = get("align"); tags[tag]++
    split(get("src"), s, ":"); split(get("dst"), d, ":")
    if (tag == "grid") {
      grid[kind " " n " " al]++
      combo[kind " " get("form") " " get("mis")]++
      if (s[1] == "sp") gsp_src++
      if (d[1] == "sp") gsp_dst++
      if (kind == "copy" && s[1] == d[1]) gsame++
      if (get("fill") ~ /^reg:/) gfreg++
    } else if (tag == "disp") {
      disp[kind " " n " " (kind == "copy" ? s[2] : d[2])]++
    }
    if (tag == "sp" && s[1] != "sp" && d[1] != "sp") { print "a sp case without an sp base: " $0; err++ }
    if (tag == "same-base" && s[1] != d[1]) { print "a same-base case with two bases: " $0; err++ }
    if (tag == "fill-is-base" && (get("fill") != ("reg:" d[1]) || get("low") != "1")) {
      print "a fill-is-base case whose fill is not its base: " $0; err++ }
    if (tag == "data-equal") { split(get("data"), dr, ","); if (dr[1] != dr[2]) {
      print "a data-equal case with two data registers: " $0; err++ } }
  }
  END {
    for (n = 0; n <= 512; n++) for (a = 1; a <= 16; a++) for (k = 0; k < 2; k++) {
      kind = k ? "set" : "copy"
      if (grid[kind " " n " " a] != draws) {
        printf "grid: %d %s cases of %d bytes at alignment %d, expected %d\n", grid[kind " " n " " a] + 0, kind, n, a, draws; err++ }
    }
    for (c in grid) total += grid[c]
    if (total != 513 * 16 * 2 * draws) { print "grid: " total " cases, expected " 513 * 16 * 2 * draws; err++ }
    split("copy set", kinds, " "); split("unrolled loop", forms, " ")
    for (k in kinds) for (f in forms) for (m = 0; m < 2; m++)
      if (combo[kinds[k] " " forms[f] " " m] < 100) {
        printf "grid: %d %s %s cases with mis=%d, expected at least 100\n", combo[kinds[k] " " forms[f] " " m], kinds[k], forms[f], m; err++ }
    if (gsp_src < 100 || gsp_dst < 100 || gsame < 100 || gfreg < 100) {
      printf "grid: %d sp sources, %d sp destinations, %d copies with one base, %d register fills, expected 100 each\n", gsp_src, gsp_dst, gsame, gfreg; err++ }
    # The directed families: their sizes, written out here.
    want["disp"] = 12 * 24 * 2; want["loop-disp"] = 24 * 3; want["sp"] = 9 * 5 * 4
    want["same-base"] = 4 * 6 * 3 * 2; want["fill-is-base"] = 5 * 12 * 2; want["data-equal"] = 8 * 2
    want["fill"] = 4 * 17; want["aligned"] = 5 * 3 * 2; want["loop-big"] = (2 + 3) * 2
    want["threshold"] = 4; want["grid"] = 513 * 16 * 2 * draws
    for (t in want) if (tags[t] != want[t]) { printf "family %s: %d cases, expected %d\n", t, tags[t], want[t]; err++ }
    for (t in tags) if (!(t in want)) { printf "unexpected family %s (%d cases)\n", t, tags[t]; err++ }
    ns = split("1 2 3 4 7 8 15 16 31 33 255 512", sizes, " ")
    nd = split("0 1 7 255 256 504 505 4095 4096 32760 32768 70000 -1 -256 -257 -512 -520 -4095 -4096 -70000 2147483648 -2147483648 1099511627779 -9223372036854775808", ds, " ")
    for (i = 1; i <= ns; i++) for (j = 1; j <= nd; j++) for (k = 0; k < 2; k++) {
      key = (k ? "set" : "copy") " " sizes[i] " " ds[j]
      if (disp[key] != 1) { printf "family disp: %d cases %s, expected 1\n", disp[key], key; err++ }
    }
    exit err > 0
  }' "$1"
}

# The model's verdicts on $2 (objdump) and $3 (inventory): its log in $1; the rest are
# check_blocks.py's options.
model() {
  local log=$1; shift
  python3 "$dir/check_blocks.py" "$@" > "$log" 2>&1
}

# The classes of the failures in log $1 of the function (model) or case (driver) $2.
classes() {
  grep -E "^(MODEL FAIL $2|FAIL case $2 run [0-9]+) \[" "$1" | sed -E 's/^[^[]*\[([a-z-]+)\].*/\1/' |
    sort -u | tr '\n' ' ' | sed 's/ $//'
}

if [ -z "${LXA_EXEC:-}" ]; then
  printf '#define BLOCKS_NCASES 0\nstatic const struct blocks_case blocks_cases[1];\n' > "$tmp/empty.h"
  mkdir -p "$tmp/sigbus" && cp "$tmp/empty.h" "$tmp/sigbus/blocks_cases.h"
  if cc -fPIE -O2 -I"$tmp/sigbus" -o "$tmp/sigbus/t" "$dir/driver.c" "$tmp/trampoline.o" -pie; then
    timeout "$timeout_s" "$tmp/sigbus/t" --sigbus-selftest || bad "the SIGBUS self-test"
  else
    bad "the SIGBUS self-test does not build"
  fi
else
  echo "a64-blocks: skipped under QEMU (LXA_EXEC set): the native SIGBUS self-test of a misaligned"\
    "sp (QEMU user mode never faults on one, step 17.0a's probe 3); the driver checks sp's"\
    "alignment at every block's entry explicitly instead"
fi

# The mutants: what the driver (by class) and the model must report for each, by name.
declare -A mrun mmodel
mrun=([drop-store]=memory [extra-store]=memory [widen]=memory [offset]=memory [over-read]=fault
  [under-read]=fault [disp-sign]=memory [value]=memory [clobber]=reg [flags]=nzcv [sp]=sp
  [misalign]="" [skip-loop]=memory [loop-extra]=fault [set-drop]=memory [set-over]=fault)
mmodel=([drop-store]=unwritten [extra-store]=write-outside [widen]=write-outside [offset]=twice
  [over-read]=read-outside [under-read]=read-outside [disp-sign]=read-outside [value]=value
  [clobber]=clobbers [flags]=instruction [sp]=sp [misalign]=unaligned [skip-loop]=form
  [loop-extra]=read-outside [set-drop]=unwritten [set-over]=write-outside)

for seed in "${seeds[@]}"; do
  out=$tmp/$seed
  "$gen" "$mode" "$seed" "$out" > "$out.gen" 2>&1 || { bad "seed $seed: a64-blocks-gen:"; head -5 "$out.gen"; continue; }
  build "$out" || { bad "seed $seed: the blocks do not build"; continue; }
  build "$out/mut" || { bad "seed $seed: the mutants do not build"; continue; }
  inv=$out/blocks.txt
  ncases=$(sed -n 's/^#define BLOCKS_NCASES \([0-9][0-9]*\)$/\1/p' "$out/blocks_cases.h")
  [ "$ncases" = "$(wc -l < "$inv")" ] || bad "seed $seed: the table has ${ncases:-no} cases, the inventory $(wc -l < "$inv")"

  # The mutants: each fails as expected, and they are exactly the expected ones.
  names=$(sed -E 's/.* mutant=([a-z-]+)$/\1/' "$out/mut/blocks.txt" | sort | tr '\n' ' ')
  [ "$names" = "$(printf '%s\n' "${!mrun[@]}" | sort | tr '\n' ' ')" ] ||
    bad "seed $seed: the mutants are $names"
  st=0; timeout "$timeout_s" "${ex[@]}" "$out/mut/blocks_test" "$seed" > "$out/mut/run.log" 2>&1 || st=$?
  [ $st -eq 1 ] || bad "seed $seed: the mutants' driver exited $st, not 1"
  model "$out/mut/model.log" "$out/mut/od.txt" "$out/mut/blocks.txt" && bad "seed $seed: the model passes the mutants"
  k=0; f0=$fail
  while read -r line; do
    fn=${line%% *}; m=${line##*mutant=}
    got=$(classes "$out/mut/run.log" "$k")
    if [ -z "${mrun[$m]}" ]; then
      [ -z "$got" ] || bad "seed $seed: mutant $m fails the driver's checks ($got), which cannot see it"
    else
      [[ " $got " == *" ${mrun[$m]} "* ]] || bad "seed $seed: mutant $m: the driver reports [${got}], expected ${mrun[$m]}"
    fi
    got=$(classes "$out/mut/model.log" "$fn")
    [ "$got" = "${mmodel[$m]}" ] || bad "seed $seed: mutant $m: the model reports [$got], expected ${mmodel[$m]}"
    k=$((k + 1))
  done < "$out/mut/blocks.txt"
  [ $fail -eq "$f0" ] && echo "seed $seed: $k mutants, each failing the checks expected of it"

  # The cases.
  want=$(expect "$inv")
  coverage "$inv" "$draws" > "$out/coverage.log" || { bad "seed $seed: coverage:"; head -20 "$out/coverage.log"; }
  st=0; timeout "$timeout_s" "${ex[@]}" "$out/blocks_test" "$seed" > "$out/run.log" 2>&1 || st=$?
  if [ $st -ne 0 ] || ! report_ok "$out/run.log" "$want"; then
    [ $st -eq 124 ] && echo "timed out after $timeout_s s"
    bad "seed $seed: the driver (exit $st), expected \"blocks: $want, 0 failures\":"; grep -m 20 -E '^(FAIL|blocks)' "$out/run.log"
  else
    echo "seed $seed: $(tail -n 1 "$out/run.log")"
  fi
  if model "$out/model.log" --table "$out/blocks_cases.h" "$out/od.txt" "$inv" &&
      tail -n 1 "$out/model.log" | grep -Eq '^check_blocks: [0-9]+ functions agree .*pair [1-9][0-9]*, 8-byte [1-9][0-9]*, 4-byte [1-9][0-9]*, 2-byte [1-9][0-9]*\)$'; then
    echo "seed $seed: $(tail -n 1 "$out/model.log")"
  else
    bad "seed $seed: the model:"; head -n 20 "$out/model.log"
  fi

  # The checks of this script fail when they should.
  last=$((ncases - 1))
  st=0; timeout "$timeout_s" "${ex[@]}" "$out/blocks_test" "$seed" "$last" > "$out/short.log" 2>&1 || st=$?
  report_ok "$out/short.log" "$want" && bad "seed $seed: a run of $last cases passes the count check"
  st=0; timeout "$timeout_s" "${ex[@]}" "$out/blocks_test" "$seed" "$ncases" sp > "$out/badsp.log" 2>&1 || st=$?
  { [ $st -eq 1 ] && grep -q '^FAIL case [0-9]* run [0-9]* \[spcall\]' "$out/badsp.log"; } ||
    bad "seed $seed: a driver with sp off by 8 passes its sp check (exit $st)"
  g=$(grep -n -m 1 ' tag=grid ' "$inv" | cut -d: -f1); d=$(grep -n -m 1 ' tag=sp ' "$inv" | cut -d: -f1)
  for l in "$g" "$d"; do
    sed "${l}d" "$inv" > "$out/shrunk.txt"
    coverage "$out/shrunk.txt" "$draws" > /dev/null && bad "seed $seed: an inventory without line $l passes the coverage check"
  done
  sed '$d' "$inv" > "$out/inv-short.txt"
  lf=$(grep -m 1 ' form=loop ' "$inv" | cut -d' ' -f1)
  sed "/^$lf /s/ form=loop / form=unrolled /" "$inv" > "$out/inv-form.txt"
  cf=$(grep -m 1 -E ' clob=x[0-9]+,' "$inv" | cut -d' ' -f1)
  sed -E "/^$cf /s/ clob=(x[0-9]+),/ clob=/" "$inv" > "$out/inv-clob-short.txt"
  sed -E "/^$cf /s/ clob=/ clob=x29,/" "$inv" > "$out/inv-clob-long.txt"
  grep -q "^$cf .*clob=.*x29" "$inv" && sed -E "/^$cf /s/ clob=/ clob=x30,/" "$inv" > "$out/inv-clob-long.txt"
  for t in "short inventory $(tail -n 1 "$inv" | cut -d' ' -f1)" "form form $lf" "clob-short clobbers $cf" "clob-long clobbers $cf"; do
    set -- $t; f=$1; cls=$2; fn=$3
    model "$out/m-$f.log" --only "$fn" "$out/od.txt" "$out/inv-$f.txt"
    [[ " $(classes "$out/m-$f.log" "$fn") $(classes "$out/m-$f.log" -) " == *" $cls "* ]] ||
      bad "seed $seed: the model does not refuse the inventory with $f ($cls of $fn)"
  done
done
[ $fail -eq 0 ] && echo "a64-blocks: ok"
exit $fail
