#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 builtins and select harness (milestone 19, step 19.3; PLAN.md, *Testing*,
# "Builtins"; generator tests/A64BuiltinsGen.lean), the AArch64 counterpart of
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
# With LXA_A64_EXTRA_BIN, gcc must itself resolve `as` and `ld` (`-print-prog-name`) to the
# directory in use, and every command that builds the harness runs traced (`gcc -v`, `-Wa,-v`,
# `-Wl,-v`): the as and ld it runs must be the directory's, printing their own versions. Per
# seed, the blocks (builtins.s, assembled with `as --fatal-warnings`) are linked -pie with the C
# driver and trampoline and run (driver.c: every run of every case against GCC's builtins and
# C's comparisons and ternaries, every register but dst, x30, NZCV, sp and d8-d15 preserved,
# sp aligned at the call; trap raising SIGTRAP at its brk #0x3e8, GCC's __builtin_trap()); the
# driver must report exactly the cases, runs and checks this script
# computes from the generator's inventory (builtins.txt), with no failure, and its tallies, read
# as numbers, must match the inventory too: the runs of every builtin and width (with at least the
# edge values whose low bits are zero, the all-ones and whole-register-zero ones, every
# single-bit input, all 16 NZCV values and fresh random inputs), and of every select kind,
# condition, width and flag source, in which the operands differed both with the condition
# holding and not (only holding, for al and nv), with all 16 NZCV values from the trampoline, or
# all 24 edge pairs at each cmp width used and fresh random pairs. The inventory must
# hold exactly the directed families written out below, each case in its operand shape (the
# registers' equalities and the cmp's width), and random cases of every kind but trap, with
# aliased registers; the driver's table must be the inventory, and each entry's function the
# case's own bt_f<i> (fns.c, written here from the case count).
#
# Before that, each check is shown to fail: every mutant (mut/: a block broken one way) must fail
# with exactly the classes of failure listed below for it (trap-udf as SIGILL with the handler
# and in the child, trap-nop by returning in both), and its pristine twin (the line before it,
# the same case with the same key) must complete all its runs and checks without a failure; a run
# of all but the last case must give a complete, clean report of the shortened inventory and fail
# the count and tally checks of the full one; tallies with one single-bit input, NZCV value or
# edge pair missing, or too few random inputs, random cmp pairs or whole-register zeros, must fail
# the tally check; a trampoline that enters every block with sp off by 8, or with d9 changed, must
# fail the sp or d8-d15 check in every case run; a function table with two entries swapped must
# be refused; an inventory without one directed case, or with one in another shape, must fail
# the coverage check. Natively (LXA_EXEC unset) the driver's
# --sigbus-selftest must see SIGBUS at the load through a misaligned sp; under QEMU, which never
# faults on one, it is skipped and the skip is printed, and the driver's explicit sp check stands
# in for it.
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
# gcc itself must assemble and link with the requested binutils (-B can be dropped by a wrapper).
for t in $tools; do
  p=$(cc -print-prog-name=$t)
  [ -n "$("$p" --version 2>/dev/null)" ] || { echo "a64-builtins: gcc's $t ($p) does not run"; exit 2; }
  [ -z "${LXA_A64_BUILTINS_DIR:-}" ] || [ "$p" = "$LXA_A64_BUILTINS_DIR/$t" ] ||
    { echo "a64-builtins: gcc -B$LXA_A64_BUILTINS_DIR/ uses $p for $t"; exit 2; }
done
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
echo "gcc: $(command -v gcc)${B[*]:+ ${B[*]}}: $(gcc --version | head -1); as and ld for gcc: $(cc -print-prog-name=as), $(cc -print-prog-name=ld)"
bad() { echo "a64-builtins: FAIL: $*"; fail=1; }
# Every image linked here must be a PIE in the loader's view (tests/aarch64/elf_view.py check:
# no TEXTREL, a stack that is exactly RW).
pieview() { python3 -I "$PWD/tests/aarch64/elf_view.py" check "$1" pie; }

# With extra binutils, every command that builds the harness runs traced: gcc with -v (its
# command trace) and -Wa,-v or -Wl,-v (the tool prints its version and goes on assembling or
# linking), `as` with -v. Each must succeed, and its trace must show the directory's own as or ld
# (by path: the assembler gcc runs, the linker collect2 runs) and only that tool's version, as
# `$D/as -v` and `$D/ld -v` print it; a `real-ld` in the directory, or a wrapper delegating to
# another tool, shows here. traced TOOLS LOG CMD...: output to LOG (ld -v prints to stdout);
# exits 2 on a wrong tool.
Av=(); Ta=(); Tl=()
if [ -n "${LXA_A64_BUILTINS_DIR:-}" ]; then
  D=$LXA_A64_BUILTINS_DIR
  Av=(-v); Ta=(-v -Wa,-v); Tl=(-v -Wl,-v)
  declare -A tref tver
  tref=([as]="$("$D/as" -v -o "$tmp/null.o" /dev/null 2>&1 | head -1)" [ld]="$("$D/ld" -v | head -1)")
  tver=([as]='^GNU assembler version' [ld]='^GNU ld')
fi
traced() {
  local tools=$1 log=$2 t ran ver; shift 2
  "$@" > "$log" 2>&1 || return 1
  [ -n "${LXA_A64_BUILTINS_DIR:-}" ] || return 0
  for t in $tools; do
    # The tool itself run directly (`as ...`): the one on PATH; otherwise the one in gcc's trace.
    if [ "$1" = "$t" ]; then ran=$(command -v "$t") && ran=$(cd "$(dirname "$ran")" && pwd -P)/$t
    else ran=$(awk -v t="$t" '$1 ~ ("(^|/)" t "$") { print $1 }' "$log" | sort -u); fi
    ver=$(grep -E "${tver[$t]}" "$log" | sort -u)
    [ "$ran" = "$D/$t" ] && [ "$ver" = "${tref[$t]}" ] ||
      { echo "a64-builtins: '$*' runs $t '$ran' ($ver), not $D/$t (${tref[$t]})"; exit 2; }
  done
}
traced as "$tmp/trampoline.err" cc ${Ta[@]+"${Ta[@]}"} -fPIE -O2 -Wall -Wextra -Werror -c -o "$tmp/trampoline.o" "$dir/trampoline.S" ||
  { echo "a64-builtins: trampoline.S does not assemble"; cat "$tmp/trampoline.err"; exit 1; }

# Write DIR/fns.c, bt_fns[i] = bt_f<i> for the N cases (from N alone, not the generator's table):
# fns DIR N [I J] (with I and J, entries I and J swapped, for the self-test).
fns() {
  local i n=$2 a=${3:--1} b=${4:--1}
  { for ((i = 0; i < n; i++)); do echo "extern void bt_f$i(void);"; done
    echo "void (*const bt_fns[])(void) = {"
    for ((i = 0; i < n; i++)); do
      if [ $i -eq "$a" ]; then echo "  bt_f$b,"; elif [ $i -eq "$b" ]; then echo "  bt_f$a,"; else echo "  bt_f$i,"; fi
    done
    echo "  0};"; } > "$1/fns.c"
}

# Assemble DIR/builtins.s and link DIR/builtins_test (each command traced: see traced).
build() {
  local n
  n=$(sed -n 's/^#define BT_NCASES \([0-9][0-9]*\)$/\1/p' "$1/builtins_cases.h")
  [ -n "$n" ] || { echo "no BT_NCASES in $1/builtins_cases.h"; return 1; }
  fns "$1" "$n"
  traced as "$1/as.err" as ${Av[@]+"${Av[@]}"} --fatal-warnings -o "$1/builtins.o" "$1/builtins.s" ||
    { echo "as rejects $1/builtins.s:"; head -5 "$1/as.err"; return 1; }
  # builtins.o must carry the printer's stack note (elf_view.py stacknote: one empty .note.GNU-stack, no flags).
  python3 -I "$PWD/tests/aarch64/elf_view.py" stacknote "$1/builtins.o" || return 1
  traced as "$1/driver.err" cc ${Ta[@]+"${Ta[@]}"} -fPIE -O2 -Wall -Wextra -Werror -I"$1" -c -o "$1/driver.o" "$dir/driver.c" &&
    traced as "$1/fns.err" cc ${Ta[@]+"${Ta[@]}"} -fPIE -O2 -Wall -Wextra -Werror -c -o "$1/fns.o" "$1/fns.c" &&
    traced ld "$1/link.err" cc ${Tl[@]+"${Tl[@]}"} -pie -o "$1/builtins_test" "$1/driver.o" "$1/fns.o" "$tmp/trampoline.o" "$1/builtins.o" ||
    { echo "the driver does not build:"; grep -v '^ \|^GNU \|^collect2 \|^/' "$1"/*.err | head -10; return 1; }
  pieview "$1/builtins_test"
}

# Run DIR/builtins_test ARGS... in DIR (where any core file would go), stdout to LOG: xrun DIR LOG ARGS...
xrun() {
  local d=$1 log=$2; shift 2
  (cd "$d" && timeout "$timeout_s" "${ex[@]}" ./builtins_test "$@" > "$log" 2> "$log.err")
}

# The runs of a case (driver.c: 96 for a builtin, 64 or 40 for a select with NZCV from the
# trampoline or a cmp, 4 for movImm, 2 for trap) and its checks (43 a run; 46 for trap).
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
  { k = get("kind"); r = runs(k, get("flags")); R += r; K += (k == "trap") ? 46 : 43 * r; C++ }
  END { printf "%d cases, %d runs, %d checks", C, R, K }' "$1"
}

# The driver's log $1 must end with exactly the counts $2 and no failure.
report_ok() {
  [ "$(tail -n 1 "$1")" = "builtins: $2, 0 failures" ]
}

# The driver's tallies in log $2 against inventory $1 (every count read as a number): every key
# once, its runs exactly; for a builtin and width, at least the zero-input runs of the edge values
# (0, the low bits zero under ones, and the single bits at or above the width: 66 - w a case) and
# one all-ones run and one run with the whole register zero a case, every single-bit input (all 64
# bits), all 16 NZCV values and at least 20 random inputs a case that are no edge value and new;
# for a select, runs whose operands differ with the condition holding and with it failing (al and
# nv: holding only), all 16 NZCV values from the trampoline, and, from the cmp cases with two
# comparison registers, all 24 edge pairs at each cmp width a case of the key uses and at least
# 14 random operand pairs a case that are not two named values and new.
tallies() {
  awk "$runs_awk"'
  FNR == NR {
    k = get("kind"); w = get("w")
    if (k == "bswap" || k == "clz" || k == "ctz") { key = k " " w; zmin[key] += 66 - w }
    else if (k == "gpr" || k == "csel") key = k " " get("cc") " " w " " get("flags")
    else if (k == "movimm") key = k " " w
    else key = k
    want[key] += runs(k, get("flags")); ncase[key]++
    if (get("flags") == "cmp" && get("ra") != get("rb")) { cws[key " " get("cw")]++; ncmp2[key]++ }
    next
  }
  $1 == "tally" {
    key = ""; for (i = 2; i <= NF && $i !~ /=/; i++) key = key (key == "" ? "" : " ") $i
    seen[key]++; r = get("runs") + 0
    if (r != want[key] + 0) { printf "tally %s: %d runs, expected %d\n", key, r, want[key]; err++ }
    if (!(want[key] + 0 > 0)) next
    if (key in zmin) {
      z = get("zero") + 0; o = get("ones") + 0
      if (z < zmin[key]) { printf "tally %s: %d runs at a zero input, expected at least %d\n", key, z, zmin[key]; err++ }
      if (o < ncase[key]) { printf "tally %s: %d all-ones runs, expected at least %d\n", key, o, ncase[key]; err++ }
      # The whole register zero (not only the low w bits) at least once a case.
      if (get("zraw") + 0 < ncase[key]) { printf "tally %s: %d runs with the whole register zero, expected at least %d\n", key, get("zraw"), ncase[key]; err++ }
      if (get("bits") != "0xffffffffffffffff") { printf "tally %s: single-bit inputs %s, expected every bit\n", key, get("bits"); err++ }
      if (get("nzcv") != "0xffff") { printf "tally %s: NZCV values %s, expected all 16\n", key, get("nzcv"); err++ }
      # The 24 random runs of each case: at least 20 inputs no edge value and new in the case.
      if (get("randmin") + 0 < 20 || get("rand") + 0 < 20 * ncase[key]) { printf "tally %s: %d random inputs that are no edge and new, at least %d in a case, expected at least 20 in each\n", key, get("rand"), get("randmin"); err++ }
    }
    if ($2 == "gpr" || $2 == "csel") {
      t = get("taken") + 0; n = get("not") + 0; always = ($3 == "al" || $3 == "nv")
      if (t < 1 || (always ? n != 0 : n < 1)) { printf "tally %s: %d distinguishing runs taken, %d not\n", key, t, n; err++ }
      if ($5 == "tramp" && get("nzcv") != "0xffff") { printf "tally %s: NZCV values %s, expected all 16\n", key, get("nzcv"); err++ }
      # The 24 edge pairs (a:b, as the driver names values: m1 = -1, mn and mx the signed
      # extremes), written out here rather than read from the table in the driver: every one must
      # have been compared at each cmp width the key uses, and none at a width it does not.
      if ($5 == "cmp") for (cw = 32; cw <= 64; cw += 32) {
        p = get("pairs" cw)
        if (cws[key " " cw] + 0 == 0) { if (p != "-") { printf "tally %s: cmp pairs at %d bits %s, expected none\n", key, cw, p; err++ }; continue }
        np = split("0:0 1:0 0:1 m1:0 0:m1 mn:1 mx:m1 mn:mn mx:mx mn:mx mx:mn 5:5 -5:5 5:-5 1:m1 m1:1 mn:0 0:mn mx:0 0:mx 0x1234:0x1235 0x1235:0x1234 m1:m1 mn+1:mn", ep, " ")
        for (q = 1; q <= np; q++)
          if (index("," p ",", "," ep[q] ",") == 0) { printf "tally %s: cmp edge pair %s never compared at %d bits\n", key, ep[q], cw; err++ }
      }
      # The 16 random runs of each cmp case with two comparison registers: at least 14 operand
      # pairs that are not two named values and new in the case.
      if ($5 == "cmp") {
        nc = ncmp2[key] + 0; rr = get("rand") + 0; rm = get("randmin") + 0
        if (nc > 0 ? (rm < 14 || rr < 14 * nc) : (rr != 0 || rm != 0)) { printf "tally %s: %d random cmp operand pairs that are not two named values and new, at least %d in a case, expected at least 14 in each of %d cases\n", key, rr, rm, nc; err++ }
      }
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
    for (key in need) if (seen[key] + 0 != 1) { printf "tally %s: printed %d times, expected once\n", key, seen[key]; err++ }
    for (key in seen) if (!(key in need)) { printf "unexpected tally %s\n", key; err++ }
    for (key in want) if (!(key in need)) { printf "unexpected case key %s\n", key; err++ }
    exit err > 0
  }' "$1" "$2"
}

# The inventory $1 holds the directed families exactly, each case in its required operand shape
# (the registers' equalities and the cmp's width, classified here, so the registers themselves are
# free), and random cases ($2 of them) of every kind but trap, with aliased registers. Counts are
# compared as numbers.
coverage() {
  awk -v count="$2" '
  function get(k,   i) { for (i = 2; i <= NF; i++) if (index($i, k "=") == 1) return substr($i, length(k) + 2); return "" }
  # The shape of a directed builtin or select case.
  function shape(k, f,   d, s, a, b, ra, rb, same) {
    d = get("dst") + 0; s = get("src") + 0; a = get("a") + 0; b = get("b") + 0
    ra = get("ra") + 0; rb = get("rb") + 0; same = (get("cw") == get("w"))
    if (k == "bswap" || k == "clz" || k == "ctz") {
      if (d == s) return d >= 19 ? "alias-callee-saved" : "alias"
      if (d == 18 && s < 18) return "distinct-x18"
      return (d < 18 && s < 18) ? "distinct" : "other"
    }
    if (k == "gpr") {
      if (f == "tramp") return d == s ? "tramp-alias" : "tramp-distinct"
      if (d != s && ra != rb && ra != d && ra != s && rb != d && rb != s && same) return "cmp-disjoint"
      if (d != s && ra == d && rb == s && !same) return "cmp-operands-other-width"
      return "other"
    }
    if (f == "tramp") {
      if (d != a && d != b && a != b) return "tramp-distinct"
      if (d == a && a != b) return "tramp-dst=a"
      if (d == b && a != b) return "tramp-dst=b"
      return "other"
    }
    if (d != a && d != b && a != b && same) {
      if (ra != rb && ra != d && ra != a && ra != b && rb != d && rb != a && rb != b) return "cmp-disjoint"
      if (ra == a && rb == a) return "cmp-ra=rb=a"
    }
    return "other"
  }
  BEGIN {
    fam["bit"] = "bswap clz ctz"; fam["sel-gpr"] = "gpr"; fam["sel-csel"] = "csel"
    fam["movimm"] = "movimm"; fam["trap"] = "trap"
    fam["random"] = "bswap clz ctz gpr csel movimm trap"
  }
  {
    tag = get("tag"); k = get("kind"); w = get("w"); f = get("flags"); tags[tag]++
    # The kinds of each family.
    if (tag in fam && index(" " fam[tag] " ", " " k " ") == 0) { printf "family %s: a %s case\n", tag, k; err++ }
    if (tag == "bit") shp["bit " k " " w " " shape(k, f)]++
    else if (tag == "sel-gpr" || tag == "sel-csel") shp[tag " " k " " get("cc") " " w " " shape(k, f)]++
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
    want["movimm"] = 14 + 8; want["trap"] = 1; want["random"] = count + 0
    for (t in want) if (tags[t] + 0 != want[t]) { printf "family %s: %d cases, expected %d\n", t, tags[t], want[t]; err++ }
    for (t in tags) if (!(t in want)) { printf "unexpected family %s (%d cases)\n", t, tags[t]; err++ }
    # Every directed shape, once for each builtin and width, and each select kind, condition and width.
    split("bswap clz ctz", bk, " "); split("16 32 64", ws, " ")
    for (i = 1; i <= 3; i++) for (j = 1; j <= 3; j++) {
      n = split("alias-callee-saved distinct distinct-x18", sh, " ")
      for (h = 1; h <= n; h++) need["bit " bk[i] " " ws[j] " " sh[h]] = 1
    }
    split("eq ne cs cc mi pl vs vc hi ls ge lt gt le al nv", ccs, " ")
    for (c = 1; c <= 16; c++) for (j = 2; j <= 3; j++) {
      n = split("tramp-distinct tramp-alias cmp-disjoint cmp-operands-other-width", sh, " ")
      for (h = 1; h <= n; h++) need["sel-gpr gpr " ccs[c] " " ws[j] " " sh[h]] = 1
      n = split("tramp-distinct tramp-dst=a tramp-dst=b cmp-disjoint cmp-ra=rb=a", sh, " ")
      for (h = 1; h <= n; h++) need["sel-csel csel " ccs[c] " " ws[j] " " sh[h]] = 1
    }
    for (key in need) if (shp[key] + 0 != 1) { printf "directed: %d cases %s, expected 1\n", shp[key], key; err++ }
    for (key in shp) if (!(key in need)) { printf "directed: unexpected shape %s (%d cases)\n", key, shp[key]; err++ }
    # Const.movImm: one movz, movz at a higher halfword, movn, orr, and movz/movn with movks.
    n64 = split("0x0 0x1 0xffff 0x10000 0x12340000 0x1234000000000000 0xffffffffffff1234 0xffffffffffffffff 0x5555555555555555 0xffff0000ffff1234 0x1234000056780000 0x8000000000000000 0x123456789abcdef 0xfedcba9876543210", i64, " ")
    n32 = split("0x0 0x1 0xffff 0xffff1234 0xff00ff00 0x12345678 0x80000000 0xffffffff", i32, " ")
    for (i = 1; i <= n64; i++) if (mi["64 " i64[i]] + 0 != 1) { printf "family movimm: %d cases of %s at 64 bits, expected 1\n", mi["64 " i64[i]], i64[i]; err++ }
    for (i = 1; i <= n32; i++) if (mi["32 " i32[i]] + 0 != 1) { printf "family movimm: %d cases of %s at 32 bits, expected 1\n", mi["32 " i32[i]], i32[i]; err++ }
    nk = split("bswap clz ctz gpr csel movimm", kinds, " ")
    for (i = 1; i <= nk; i++) if (rk[kinds[i]] + 0 < 1) { printf "random: no %s case\n", kinds[i]; err++ }
    na = split("src=dst|csel dst=a or b|cmp ra=rb|cmp at the other width", al, "|")
    for (i = 1; i <= na; i++) if (alias[al[i]] + 0 < 1) { printf "random: no case with %s\n", al[i]; err++ }
    exit err > 0
  }' "$1"
}

# The classes of the failures of case $2 in log $1, sorted, separated by spaces.
classes() {
  grep -E "^FAIL case $2 run [0-9]+ \[" "$1" | sed -E 's/^[^[]*\[([a-z0-9-]+)\].*/\1/' |
    sort -u | tr '\n' ' ' | sed 's/ $//'
}

if [ -z "${LXA_EXEC:-}" ]; then
  mkdir -p "$tmp/sigbus"
  printf '#define BT_NCASES 0\nstatic const struct bt_case bt_cases[1];\n' > "$tmp/sigbus/builtins_cases.h"
  fns "$tmp/sigbus" 0
  if traced "as ld" "$tmp/sigbus/build.err" cc ${Ta[@]+"${Ta[@]}"} ${Tl[@]+"${Tl[@]}"} -fPIE -O2 -I"$tmp/sigbus" -o "$tmp/sigbus/builtins_test" "$dir/driver.c" "$tmp/sigbus/fns.c" "$tmp/trampoline.o" -pie; then
    pieview "$tmp/sigbus/builtins_test" || bad "the SIGBUS self-test's driver is not a clean PIE"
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
  [flags]="nzcv" [sp]="sp" [movimm-halfword]="value" [trap-nop]="child-return trap-return"
  [trap-udf]="child-signal trap-signal")

# The runs and checks driver.c makes of the case on inventory line $1 (as in expect).
case_counts() {
  echo "$1" | awk "$runs_awk"'{ k = get("kind"); r = runs(k, get("flags")); printf "runs=%d checks=%d", r, (k == "trap") ? 46 : 43 * r }'
}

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

  # The mutants: each fails exactly as listed, and is the line after its pristine twin, which is
  # the same case (every field but the role) and completes all its runs and checks without a
  # failure; and they are exactly the listed ones.
  names=$(sed -n -E 's/.* mutant=([a-z0-9-]+)$/\1/p' "$out/mut/builtins.txt" | sort | tr '\n' ' ')
  [ "$names" = "$(printf '%s\n' "${!mclass[@]}" | sort | tr '\n' ' ')" ] || bad "seed $seed: the mutants are $names"
  [ "$(wc -l < "$out/mut/builtins.txt")" -eq $((2 * ${#mclass[@]})) ] ||
    bad "seed $seed: mut/builtins.txt has $(wc -l < "$out/mut/builtins.txt") lines, not a twin and a mutant for each of ${#mclass[@]}"
  st=0; xrun "$out/mut" "$out/mut/run.log" "$seed" || st=$?
  { [ $st -eq 1 ] && tail -n 1 "$out/mut/run.log" | grep -q '^builtins: '; } ||
    bad "seed $seed: the mutants' driver exited $st, not 1 after its summary"
  mapfile -t mlines < "$out/mut/builtins.txt"
  f0=$fail; nm=0
  for ((k = 1; k < ${#mlines[@]}; k += 2)); do
    tl=${mlines[$((k - 1))]}; ml=${mlines[$k]}
    m=${ml##* mutant=}
    t2=${tl#* }; m2=${ml#* }
    [[ $ml == *" mutant=$m" ]] && [[ $tl == *" twin=$m" ]] && [ "${t2% twin=*}" = "${m2% mutant=*}" ] &&
      [ "${tl#bt_f$((k - 1)) }" != "$tl" ] && [ "${ml#bt_f$k }" != "$ml" ] ||
      { bad "seed $seed: mut/builtins.txt lines $k and $((k + 1)) are not the twin and mutant of one case"; continue; }
    tc=$(case_counts "$tl")
    grep -qx "done case $((k - 1)) $tc failed=0" "$out/mut/run.log" ||
      bad "seed $seed: the twin of mutant $m did not complete with $tc and no failure"
    got=$(classes "$out/mut/run.log" "$((k - 1))")
    [ -z "$got" ] || bad "seed $seed: the twin of mutant $m fails ($got)"
    # A returning mutant completes all its runs and checks; a trap mutant both its runs, with the
    # signal check failing in the first (so only sp at the call and the signal: 2) and the child's
    # check (1).
    case $m in trap-*) mc="runs=2 checks=3" ;; *) mc=$(case_counts "$ml") ;; esac
    grep -qx "done case $k $mc failed=1" "$out/mut/run.log" ||
      bad "seed $seed: mutant $m did not complete with $mc: $(grep "^done case $k " "$out/mut/run.log")"
    got=$(classes "$out/mut/run.log" "$k")
    [ "$got" = "${mclass[$m]}" ] || bad "seed $seed: mutant $m: the driver reports [$got], expected [${mclass[$m]}]"
    if [ "$m" = trap-udf ]; then
      # The wrong signal is SIGILL (4), in the handler's run and in the child's.
      grep -qE "^FAIL case $k run 0 \[trap-signal\] .*: signal 4, not SIGTRAP" "$out/mut/run.log" &&
        grep -qE "^FAIL case $k run 1 \[child-signal\] .*killed by signal 4, not SIGTRAP" "$out/mut/run.log" ||
        bad "seed $seed: mutant trap-udf is not reported as SIGILL in both runs"
    fi
    nm=$((nm + 1))
  done
  [ $fail -eq "$f0" ] && echo "seed $seed: $nm mutants, each failing exactly as expected, and their twins completing without a failure"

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
  # A run of all but the last case: a complete, clean report of the shortened inventory, which
  # fails the count and tally checks of the full one.
  last=$((ncases - 1))
  head -n "$last" "$inv" > "$out/short.txt"
  st=0; xrun "$out" "$out/short.log" "$seed" "$last" || st=$?
  if [ $st -ne 0 ] || ! report_ok "$out/short.log" "$(expect "$out/short.txt")" ||
      ! tallies "$out/short.txt" "$out/short.log" > /dev/null; then
    bad "seed $seed: a run of $last cases (exit $st) is not a complete report of them"
  fi
  report_ok "$out/short.log" "$want" && bad "seed $seed: a run of $last cases passes the count check"
  tallies "$inv" "$out/short.log" > /dev/null && bad "seed $seed: a run of $last cases passes the tally check"
  # Tallies missing one single-bit input, one NZCV value or one cmp edge pair, or with too few
  # random inputs in a case.
  # (Each edit, RE|REPLACEMENT, is made on the first line matching RE.)
  for e in 'bits=0xffffffffffffffff|bits=0xfffffffffffdffff' '^(tally [a-z]+ [0-9]+ .*nzcv=)0xffff |\10xfffe ' \
      '^(tally [a-z]+ [a-z]+ [0-9]+ tramp .*nzcv=)0xffff$|\10x7fff' 'pairs32=0:0,|pairs32=' \
      '^(tally [a-z]+ [0-9]+ .*randmin=)[0-9]+$|\119' '^(tally [a-z]+ [13][62] .*zraw=)[0-9]+ |\10 ' \
      '^(tally [a-z]+ [a-z]+ [0-9]+ cmp .*randmin=)[0-9]+$|\113'; do
    re=${e%%|*}; to=${e#*|}
    sed -E "0,/$re/{s/$re/$to/}" "$out/run.log" > "$out/tallies-bad.log"
    cmp -s "$out/run.log" "$out/tallies-bad.log" && { bad "seed $seed: the tally edit $e changes nothing"; continue; }
    tallies "$inv" "$out/tallies-bad.log" > /dev/null && bad "seed $seed: tallies edited by $e pass the tally check"
  done
  st=0; xrun "$out" "$out/badsp.log" "$seed" "$ncases" sp || st=$?
  nontrap=$(grep -vc ' kind=trap ' "$inv")
  nsp=$(grep -E '^FAIL case [0-9]+ run [0-9]+ \[spcall\]' "$out/badsp.log" | awk '{print $3}' | sort -u | wc -l)
  { [ $st -eq 1 ] && [ "$nsp" -eq "$nontrap" ] && ! grep -E '^FAIL' "$out/badsp.log" | grep -vq '\[spcall\]'; } ||
    bad "seed $seed: a trampoline with sp off by 8: exit $st, $nsp of $nontrap cases fail the sp check"
  st=0; xrun "$out" "$out/badv.log" "$seed" "$ncases" simd || st=$?
  nv=$(grep -E '^FAIL case [0-9]+ run [0-9]+ \[simd\] .*: d9 changed' "$out/badv.log" | awk '{print $3}' | sort -u | wc -l)
  { [ $st -eq 1 ] && [ "$nv" -eq "$nontrap" ] && ! grep -E '^FAIL' "$out/badv.log" | grep -vq '\[simd\]'; } ||
    bad "seed $seed: a trampoline entering every block with d9 changed: exit $st, $nv of $nontrap cases fail the d8-d15 check"
  # A function table with two entries swapped: the driver must refuse it before running anything.
  mkdir -p "$out/badfn"
  fns "$out/badfn" "$ncases" 0 1
  cc -fPIE -O2 -c -o "$out/badfn/fns.o" "$out/badfn/fns.c" &&
    cc -pie -o "$out/badfn/builtins_test" "$out/driver.o" "$out/badfn/fns.o" "$tmp/trampoline.o" "$out/builtins.o" &&
    pieview "$out/badfn/builtins_test" ||
    bad "seed $seed: the swapped function table does not build as a clean PIE"
  st=0; xrun "$out/badfn" "$out/badfn/run.log" --table || st=$?
  { [ $st -eq 2 ] && grep -qx 'builtins: case 0 calls .*, not its function bt_f0 at .*' "$out/badfn/run.log"; } ||
    bad "seed $seed: a function table with bt_f0 and bt_f1 swapped: exit $st, $(head -1 "$out/badfn/run.log")"
  # Inventories without a directed case, and with a directed case in another shape: Select.gpr's
  # src = dst case made a copy of its distinct one, a builtin's alias case made distinct, a
  # disjoint cmp at the other width, the directed trap made a movimm and a directed constant a
  # trap.
  for t in bit sel-csel movimm trap; do
    l=$(grep -n -m 1 " tag=$t\$" "$inv" | cut -d: -f1)
    sed "${l}d" "$inv" > "$out/shrunk.txt"
    coverage "$out/shrunk.txt" "$count" > /dev/null && bad "seed $seed: an inventory without line $l ($t) passes the coverage check"
  done
  for e in 'gpr .*dst=28 src=28 .*flags=tramp|dst=28 src=28|dst=2 src=3' 'bswap .*dst=29 src=29 .*tag=bit|dst=29 src=29|dst=29 src=28' \
      'csel w=32 .*flags=cmp ra=22 rb=23 cw=32|cw=32|cw=64' 'kind=trap .*tag=trap$|kind=trap|kind=movimm' \
      'kind=movimm .*tag=movimm$|kind=movimm|kind=trap'; do
    IFS='|' read -r sel from to <<< "$e"
    l=$(grep -n -m 1 -E "$sel" "$inv" | cut -d: -f1)
    [ -n "$l" ] || { bad "seed $seed: no directed line matches $sel"; continue; }
    sed "${l}s/$from/$to/" "$inv" > "$out/reshaped.txt"
    coverage "$out/reshaped.txt" "$count" > /dev/null && bad "seed $seed: an inventory with line $l reshaped ($from to $to) passes the coverage check"
  done
done
[ $fail -eq 0 ] && echo "a64-builtins: ok"
exit $fail
