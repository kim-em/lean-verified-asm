#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 jump-table harness (milestone 19, step 19.8; generator tests/A64JumpHarness.lean),
# the AArch64 counterpart of tests/jump-harness.sh's switches:
#   tests/aarch64/jump-harness.sh [quick|long] [SEED]                       (arm64; quick, seed 1)
#   PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/jump-harness.sh ...
# quick: the directed switches and 20 random ones; long: the directed ones and 300 random ones.
# Follows docs/AARCH64-TOOLCHAIN.md: the AArch64 `gcc`, `as`, `ld`, `readelf` and `objdump` under
# their native names, every AArch64 program run under `${LXA_EXEC:-}`, bounded by
# `timeout ${LXA_JUMP_TIMEOUT:-600}` (seconds). Further AArch64 binutils can be given in
# LXA_A64_EXTRA_BIN (directories of tools under their native names, separated by spaces): the
# harness then runs once more with each, first on PATH and given to `gcc -B`; gcc must itself
# resolve `as` and `ld` (`-print-prog-name`) to that directory, and every command that assembles
# or links runs traced (`gcc -v`, `-Wa,-v`, `-Wl,-v`, `as -v`): the as and ld it actually runs
# must be the directory's, printing their own versions.
#
# The switches (a64-jump-harness: Jump.tableChecked and Jump.table dispatches in Frame.function
# leaf functions lx_sw<k>, each declared to and accepted by AArch64Asm.check under all three code
# models, under Bti.off and Bti.on) are assembled with `as --fatal-warnings -L` and linked with
# the C driver (driver.c, trampoline.S, and ref.c: GCC's compilation of the same switches as C
# switch statements, the reference), `-Wl,--fatal-warnings -Wl,--discard-none`, three ways: a
# -no-pie executable, a -pie -z text one, and a -shared -z text library called from a -pie -z
# text executable. Each output must have its ELF kind (ET_EXEC; ET_DYN with DF_1_PIE; ET_DYN
# without it), no TEXTREL (readelf -dW must succeed), and each run must exit 0 reporting exactly
# the switches, calls and checks this script computes from the inventory (sw.txt), with no
# failure: every index of a bounds-checked switch in range, 18 fixed ones out of range (n,
# negative, and 64-bit indices whose low 32 bits are in range) and 16 random ones, and every
# index of an unchecked one with each NZCV value, each result equal to GCC's switch, and x1-x29
# outside the switch's index and scratch registers, x30, sp, d8-d15 and (unchecked) NZCV
# unchanged. The driver's tallies, read as numbers, must match the inventory: the calls in and
# out of range,
# at least 8 negative and 6 32-bit-aliasing indices and the index n for a checked switch, every
# NZCV value entered with, and the registers changed exactly x0 and the index and scratch
# registers. The driver's table must be the inventory's, and the inventory must hold exactly the
# directed shapes written out below (coverage) and COUNT random switches of both kinds.
# jump_check.py then reads every table entry from each linked output (the library for the shared
# link) and checks that its target is an instruction of its own function, the tables' lengths and
# places in .rodata, no dynamic relocation inside a table and, under Bti.on, that every target is
# `bti j` by a hand-written bit check and by objdump (under Bti.off: that none is).
#
# The out-of-range entry: the edge switch (edge/edge.s, three entries) is linked static with
# edge.c (no C library) and GCC's c_sw0, at `-Ttext` and `--section-start=.rodata` computed from
# edge.o's own PREL32 relocations, so that its largest entry is exactly 2^31 - 4 and, in a second
# link, its smallest exactly -2^31 (jump_check.py reads the linked value); both must link and run
# (13 calls against GCC's switch). With the text 4 bytes further away, each must fail to link
# with exactly one diagnostic: ld's "relocation truncated to fit: R_AARCH64_PREL32 against
# `.text'" at that entry's offset in .rodata (step 19.0's probe).
#
# Each check is shown to fail: the mutants (mut/: a switch broken one way, after its pristine
# twin, the same switch, which must complete all its calls and checks without a failure) must
# complete their calls and fail with exactly the classes, the number of failing checks and the
# first failing index listed below; the Bti.on program without its pads (sw-nopads.s,
# which checkLandingPads refuses) and the Bti.on output checked as Bti.off must fail jump_check.py
# at every entry, and an entry moved 4 bytes or out of its function at that entry only; a run of
# all but the last switch must give a complete, clean report of the shortened inventory and fail
# the count and tally checks of the full one; edited tallies, inventories without a directed
# switch or with one reshaped or duplicated must fail; and a function table with a duplicated
# or missing row must be refused by the driver.
set -uo pipefail
export LC_ALL=C
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
tools="as ld readelf objdump"
if [ -n "${LXA_A64_EXTRA_BIN:-}" ] && [ -z "${LXA_A64_JUMP_INNER:-}" ]; then
  abs=""
  for d in $LXA_A64_EXTRA_BIN; do
    a=$(cd "$d" 2>/dev/null && pwd -P) || { echo "a64-jump: LXA_A64_EXTRA_BIN: no directory $d"; exit 2; }
    for t in $tools; do
      [ -x "$a/$t" ] || { echo "a64-jump: LXA_A64_EXTRA_BIN: no executable $a/$t"; exit 2; }
    done
    abs="$abs $a"
  done
  st=0
  LXA_A64_JUMP_INNER=1 "$self" "$@" || st=$?
  for d in $abs; do
    s=0; LXA_A64_JUMP_INNER=1 LXA_A64_JUMP_DIR="$d" PATH="$d:$PATH" "$self" "$@" || s=$?
    [ $s -gt $st ] && st=$s
  done
  exit $st
fi
cd "$(dirname "$0")/../.."
mode=${1:-quick}
seed=${2:-1}
case $mode in
  quick) count=20 ;;
  long) count=300 ;;
  *) echo "usage: tests/aarch64/jump-harness.sh [quick|long] [SEED]"; exit 2 ;;
esac
[[ $seed =~ ^[0-9]+$ ]] || { echo "a64-jump: the seed must be a number"; exit 2; }
read -r -a ex <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "a64-jump: on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)"
  exit 2
fi
B=()
if [ -n "${LXA_A64_JUMP_DIR:-}" ]; then
  B=("-B$LXA_A64_JUMP_DIR/")
  for t in $tools; do
    got=$(command -v "$t") && got=$(cd "$(dirname "$got")" && pwd -P)
    [ "$got" = "$LXA_A64_JUMP_DIR" ] || { echo "a64-jump: $t is $(command -v "$t"), not from $LXA_A64_JUMP_DIR"; exit 2; }
  done
fi
cc() { gcc ${B[@]+"${B[@]}"} "$@"; }
# gcc itself must assemble and link with the requested binutils (-B can be dropped by a wrapper).
for t in as ld; do
  p=$(cc -print-prog-name=$t)
  [ -n "$("$p" --version 2>/dev/null)" ] || { echo "a64-jump: gcc's $t ($p) does not run"; exit 2; }
  [ -z "${LXA_A64_JUMP_DIR:-}" ] || [ "$p" = "$LXA_A64_JUMP_DIR/$t" ] ||
    { echo "a64-jump: gcc -B$LXA_A64_JUMP_DIR/ uses $p for $t"; exit 2; }
done
as --version 2>/dev/null | grep -q aarch64 ||
  { echo "a64-jump: 'as' ($(command -v as)) is not an AArch64 assembler"; exit 2; }
lake build a64-jump-harness >/dev/null || { echo "a64-jump: build failed"; exit 2; }
gen=$PWD/.lake/build/bin/a64-jump-harness
dir=$PWD/tests/aarch64/jump
check=$PWD/tests/aarch64/jump_check.py
tmp=$(mktemp -d) && [ -d "$tmp" ] || { echo "a64-jump: mktemp -d failed"; exit 2; }
trap 'rm -rf "$tmp"' EXIT
timeout_s=${LXA_JUMP_TIMEOUT:-600}
fail=0
bad() { echo "a64-jump: FAIL: $*"; fail=1; }
echo "a64-jump: $mode ($count random switches), seed $seed"
echo "as: $(command -v as): $(as --version | head -1)"
echo "ld: $(command -v ld): $(ld --version | head -1)"
echo "gcc: $(command -v gcc)${B[*]:+ ${B[*]}}: $(gcc --version | head -1); as and ld for gcc: $(cc -print-prog-name=as), $(cc -print-prog-name=ld)"

# With extra binutils, every command that assembles or links runs traced: gcc with -v (its
# command trace) and -Wa,-v or -Wl,-v (the tool prints its version and goes on), `as` with -v.
# Each must succeed, and its trace must show the directory's own as or ld (by path: the
# assembler gcc runs, the linker collect2 runs) and only that tool's version, as `$D/as -v` and
# `$D/ld -v` print it. traced TOOLS LOG CMD...: output to LOG; exits 2 on a wrong tool. Without
# extra binutils the tools on PATH are the ones under test, and nothing is traced.
Av=(); Ta=(); Tl=()
if [ -n "${LXA_A64_JUMP_DIR:-}" ]; then
  D=$LXA_A64_JUMP_DIR
  Av=(-v); Ta=(-v -Wa,-v); Tl=(-v -Wl,-v)
  declare -A tref tver
  tref=([as]="$("$D/as" -v -o "$tmp/null.o" /dev/null 2>&1 | head -1)" [ld]="$("$D/ld" -v | head -1)")
  tver=([as]='^GNU assembler version' [ld]='^GNU ld')
fi
traced() {
  local tools=$1 log=$2 t ran ver st=0; shift 2
  "$@" > "$log" 2>&1 || st=$?
  [ -n "${LXA_A64_JUMP_DIR:-}" ] || return $st
  for t in $tools; do
    if [ "$1" = "$t" ]; then ran=$(command -v "$t") && ran=$(cd "$(dirname "$ran")" && pwd -P)/$t
    else ran=$(awk -v t="$t" '$1 ~ ("(^|/)" t "$") { print $1 }' "$log" | sort -u); fi
    ver=$(grep -E "${tver[$t]}" "$log" | sort -u)
    [ "$ran" = "$D/$t" ] && [ "$ver" = "${tref[$t]}" ] ||
      { echo "a64-jump: '$*' runs $t '$ran' ($ver), not $D/$t (${tref[$t]})" >&2; exit 2; }
  done
  return $st
}
# The tools' diagnostics in LOG, without the trace's own lines: ld's (an object or section
# location, or `ld:`), the compiler's (`file:line:`) and collect2's, the location lines `in
# function` excepted.
diag() { grep -E '^\(|\.o: |(^|/)ld: |^[^ ]*\.[chS]:[0-9]|^collect2: ' "$@" | grep -v ": in function \`"; }

cflags=(-O2 -Wall -Wextra -Werror)
traced as "$tmp/trampoline.err" cc ${Ta[@]+"${Ta[@]}"} -fPIE -c -o "$tmp/trampoline.o" "$dir/trampoline.S" ||
  { echo "a64-jump: trampoline.S does not assemble"; cat "$tmp/trampoline.err"; exit 1; }

# fns DIR N [DUP|-]: DIR/fns.c, jh_fns[k] = {lx_sw<k>, c_sw<k>} for the N switches (from N
# alone, not the generator's table), ended by {0, 0}; with DUP, row DUP repeats row 0 (a
# self-test).
fns() {
  local k n=$2 dup=${3:--1}
  { echo "struct jh_fn { long (*lx)(long); long (*c)(long); };"
    for ((k = 0; k < n; k++)); do echo "extern long lx_sw$k(long), c_sw$k(long);"; done
    echo "const struct jh_fn jh_fns[] = {"
    for ((k = 0; k < n; k++)); do
      if [ $k -eq "$dup" ]; then echo "  {lx_sw0, c_sw0},"; else echo "  {lx_sw$k, c_sw$k},"; fi
    done
    echo "  {0, 0}};"
    echo "const int jh_nfns = $n;"; } > "$1/fns.c"
}

# Compile DIR's driver objects (driver.o with DIR/jump_cases.h, ref.o, fns.o).
cdriver() {
  local n
  n=$(sed -n 's/^#define JH_NSW \([0-9][0-9]*\)$/\1/p' "$1/jump_cases.h")
  [ -n "$n" ] && [ "$n" -eq "$(wc -l < "$1/sw.txt")" ] ||
    { echo "$1/jump_cases.h has ${n:-no} switches, sw.txt $(wc -l < "$1/sw.txt")"; return 1; }
  fns "$1" "$n"
  traced as "$1/driver.err" cc ${Ta[@]+"${Ta[@]}"} "${cflags[@]}" -fPIE -I"$1" -c -o "$1/driver.o" "$dir/driver.c" &&
    traced as "$1/ref.err" cc ${Ta[@]+"${Ta[@]}"} "${cflags[@]}" -fPIE -c -o "$1/ref.o" "$1/ref.c" &&
    traced as "$1/fns.err" cc ${Ta[@]+"${Ta[@]}"} "${cflags[@]}" -fPIE -c -o "$1/fns.o" "$1/fns.c" ||
    { echo "the driver does not compile:"; diag "$1/driver.err" "$1/ref.err" "$1/fns.err" 2>/dev/null | head -10; return 1; }
}
asm() {
  traced as "$1.err" as ${Av[@]+"${Av[@]}"} --fatal-warnings -L -o "$1.o" "$1.s" ||
    { echo "as rejects $1.s:"; head -5 "$1.err"; return 1; }
}
ldflags=(-Wl,--fatal-warnings -Wl,--discard-none)
# link DIR NAME CM: link DIR/NAME.o with DIR's driver under the code model CM, as an executable
# (nonpic: -no-pie; pie: -pie -z text) or a -shared -z text library lib$NAME.so and a -pie -z
# text executable; prints the outputs (the one holding the tables first, the executable last).
link() {
  local d=$1 n=$2 cm=$3 drv=("$1/driver.o" "$1/fns.o" "$1/ref.o" "$tmp/trampoline.o")
  case $cm in
    nonpic) traced ld "$d/$n-$cm.err" cc ${Tl[@]+"${Tl[@]}"} -no-pie "${ldflags[@]}" -o "$d/$n-$cm" "${drv[@]}" "$d/$n.o" &&
      echo "$d/$n-$cm" ;;
    pie) traced ld "$d/$n-$cm.err" cc ${Tl[@]+"${Tl[@]}"} -pie -Wl,-z,text "${ldflags[@]}" -o "$d/$n-$cm" "${drv[@]}" "$d/$n.o" &&
      echo "$d/$n-$cm" ;;
    pic) traced ld "$d/$n-so.err" cc ${Tl[@]+"${Tl[@]}"} -shared -Wl,-z,text "${ldflags[@]}" -o "$d/lib$n.so" "$d/$n.o" &&
      traced ld "$d/$n-$cm.err" cc ${Tl[@]+"${Tl[@]}"} -pie -Wl,-z,text "${ldflags[@]}" -o "$d/$n-$cm" "${drv[@]}" \
        -L"$d" -l"$n" -Wl,-rpath,"$d" && echo "$d/lib$n.so $d/$n-$cm" ;;
  esac
}
# The ELF kind of FILE: exec (ET_EXEC), pie (ET_DYN with DF_1_PIE), shared (ET_DYN without it).
elftype() {
  local h d t
  h=$(readelf -hW "$1" 2>&1) || return 1
  d=$(readelf -dW "$1" 2>&1) || return 1
  t=$(awk '$1 == "Type:" { print $2 }' <<< "$h")
  if [ "$t" = DYN ]; then
    if grep -qE 'FLAGS_1.*[ :]PIE( |$)' <<< "$d"; then t=pie; else t=shared; fi
  elif [ "$t" = EXEC ]; then t=exec; fi
  echo "$t"
}
# hygiene KIND FILE: FILE is a KIND output without TEXTREL.
hygiene() {
  local t dyn
  t=$(elftype "$2") || { bad "readelf -hW/-dW $2 fails"; return; }
  [ "$t" = "$1" ] || bad "$2: ELF output kind $t, expected $1"
  dyn=$(readelf -dW "$2" 2>&1) || { bad "readelf -dW $2 fails"; return; }
  if grep -q TEXTREL <<< "$dyn"; then bad "$2 has TEXTREL"; fi
}
# Run EXE ARGS... in its directory, output to LOG: xrun LOG EXE ARGS...
xrun() {
  local log=$1 e=$2; shift 2
  (cd "$(dirname "$e")" && timeout "$timeout_s" ${ex[@]+"${ex[@]}"} "./$(basename "$e")" "$@" > "$log" 2>&1)
}

# The counts the driver must report for inventory $1, from this script's own formula: a checked
# switch of n entries makes n + 34 calls, an unchecked one 16 n; each call checks x0, every one of
# x1-x29 but the index and scratch registers, sp, x30, d8-d15, and for an unchecked switch NZCV.
expect() {
  awk '
  function get(k,   i) { for (i = 1; i <= NF; i++) if (index($i, k "=") == 1) return substr($i, length(k) + 2); return "" }
  { n = get("n") + 0; chk = (get("kind") == "checked")
    c = chk ? n + 34 : 16 * n
    r = 29; i = get("idx") + 0; t = get("tmp") + 0
    if (i >= 1 && i <= 29) r--
    if (t >= 1 && t <= 29) r--
    S++; C += c; X += c * (1 + r + 2 + 8 + (chk ? 0 : 1)) }
  END { printf "%d switches, %d calls, %d checks", S, C, X }' "$1"
}
report_ok() { [ "$(tail -n 1 "$1")" = "jump: $2, 0 failures" ]; }

# The tallies of log $2 against inventory $1, every count read as a number: one tally a switch;
# checked: n calls in range, 34 out, at least 8 negative, 6 with the low 32 bits in range and 1
# at n; unchecked: 16 n in range and none out; every NZCV value entered with (0xffff); and the
# registers that changed exactly x0, the index and the scratch register.
tallies() {
  awk '
  function get(k,   i) { for (i = 1; i <= NF; i++) if (index($i, k "=") == 1) return substr($i, length(k) + 2); return "" }
  function hex(s,   v, i, c) { v = 0; s = tolower(s); sub(/^0x/, "", s)
    for (i = 1; i <= length(s); i++) { c = index("0123456789abcdef", substr(s, i, 1)); if (c == 0) return -1; v = v * 16 + c - 1 }
    return v }
  FNR == NR { k = get("sw"); n[k] = get("n") + 0; chk[k] = (get("kind") == "checked")
    i = get("idx") + 0; t = get("tmp") + 0
    mask[k] = 1 + (i == 0 ? 0 : 2 ^ i) + (t == 0 ? 0 : 2 ^ t); ns++; next }
  $1 == "tally" {
    k = get("sw"); seen[k]++
    if (!(k in n)) { printf "a tally of unknown switch %s\n", k; err++; next }
    ir = get("inrange") + 0; oo = get("oob") + 0; ng = get("neg") + 0; al = get("alias32") + 0; at = get("atn") + 0
    if (chk[k]) {
      if (ir != n[k] || oo != 34 || ng < 8 || al < 6 || at < 1) { printf "switch %s: inrange=%d oob=%d neg=%d alias32=%d atn=%d, expected %d, 34, >= 8, >= 6, >= 1\n", k, ir, oo, ng, al, at, n[k]; err++ }
    } else if (ir != 16 * n[k] || oo != 0 || ng != 0 || al != 0 || at != 0) {
      printf "switch %s: inrange=%d oob=%d, expected %d, 0\n", k, ir, oo, 16 * n[k]; err++ }
    if (hex(get("nzcvin")) != 65535) { printf "switch %s: NZCV values entered %s, expected all 16\n", k, get("nzcvin"); err++ }
    if (hex(get("changed")) != mask[k]) { printf "switch %s: registers changed %s, expected %#x\n", k, get("changed"), mask[k]; err++ }
  }
  END {
    for (k in n) if (seen[k] + 0 != 1) { printf "switch %s: %d tallies\n", k, seen[k]; err++ }
    exit err > 0
  }' "$1" "$2"
}

# The inventory $1 holds exactly the directed switches below, each in its shape (kind, length,
# index and scratch registers, holes, and whether the first and last entries are cases or
# holes), and $2 random ones, of both kinds; no switch number twice.
coverage() {
  awk -v count="$2" '
  function get(k,   i) { for (i = 1; i <= NF; i++) if (index($i, k "=") == 1) return substr($i, length(k) + 2); return "" }
  BEGIN {
    want["len1"] = "checked 1 1 2 0 case case"
    want["len2-hole0"] = "checked 2 2 1 1 hole case"
    want["last-hole"] = "checked 3 3 4 1 case hole"
    want["idx-x0"] = "checked 5 0 9 1 case case"
    want["tmp-x0"] = "checked 5 9 0 1 case case"
    want["x18-x17"] = "checked 6 18 17 1 case case"
    want["x16-x18"] = "checked 6 16 18 2 case case"
    want["imm-max"] = "checked 4095 5 6 4090 case case"
    want["movz-min"] = "checked 4096 7 8 4091 case case"
    want["movz-max"] = "checked 65535 10 11 65530 case case"
    want["movk-min"] = "checked 65536 12 13 65531 case case"
    want["movk"] = "checked 65537 14 15 65532 case case"
    want["plain-len1"] = "plain 1 1 2 0 case case"
    want["plain-holes"] = "plain 5 0 3 3 hole hole"
    want["plain-x17"] = "plain 4 17 18 0 case case"
  }
  { k = get("sw"); if (k in nums) { printf "switch %s twice\n", k; err++ }; nums[k] = 1
    tag = get("tag")
    sh = get("kind") " " get("n") " " get("idx") " " get("tmp") " " get("holes") " " get("first") " " get("last")
    if (tag == "random") { nr++; kinds[get("kind")]++; next }
    if (!(tag in want)) { printf "unexpected tag %s\n", tag; err++; next }
    got[tag]++
    if (sh != want[tag]) { printf "directed %s: shape %s, expected %s\n", tag, sh, want[tag]; err++ } }
  END {
    for (t in want) if (got[t] + 0 != 1) { printf "directed %s: %d switches, expected 1\n", t, got[t]; err++ }
    if (nr + 0 != count + 0) { printf "%d random switches, expected %d\n", nr, count; err++ }
    if (count + 0 > 0 && (kinds["checked"] + 0 < 1 || kinds["plain"] + 0 < 1)) { printf "random switches of one kind only\n"; err++ }
    exit err > 0
  }' "$1"
}

# The table the driver of $1 prints against inventory $2.
table_ok() {
  xrun "$1.table" "$1" --table && cmp -s "$1.table" <(awk '{ print $1, $2, $3, $4, $5 }' "$2")
}

out=$tmp/g
"$gen" "$out" "$seed" "$count" > "$tmp/gen.log" 2>&1 || { bad "a64-jump-harness:"; head -10 "$tmp/gen.log"; exit 1; }
inv=$out/sw.txt
coverage "$inv" "$count" > "$tmp/coverage.log" || { bad "coverage:"; head -20 "$tmp/coverage.log"; }
want=$(expect "$inv")
nsw=$(wc -l < "$inv")
cdriver "$out" || { bad "the driver does not build"; exit 1; }

# The switches, under each BTI mode and code model.
nent=$(awk '{ s += substr($3, 3) } END { print s }' "$inv")
nrun=0; nchk=0; nread=0
for bti in off on; do
  asm "$out/sw-$bti" || { bad "sw-$bti.s does not assemble"; continue; }
  for cm in nonpic pie pic; do
    outs=$(link "$out" "sw-$bti" $cm) || { bad "linking sw-$bti ($cm):"; diag "$out/sw-$bti-$cm.err" | head -5; continue; }
    read -r -a o <<< "$outs"
    case $cm in
      nonpic) hygiene exec "${o[0]}" ;;
      pie) hygiene pie "${o[0]}" ;;
      pic) hygiene shared "${o[0]}"; hygiene pie "${o[1]}" ;;
    esac
    e=${o[${#o[@]} - 1]}
    table_ok "$e" "$inv" || bad "$e: the driver's table is not the inventory"
    st=0; xrun "$e.log" "$e" "$seed" || st=$?
    if [ $st -eq 0 ] && report_ok "$e.log" "$want"; then
      nrun=$((nrun + 1)); echo "sw-$bti ($cm): $(tail -n 1 "$e.log")"
    else
      [ $st -eq 124 ] && echo "timed out after $timeout_s s"
      bad "sw-$bti ($cm): the driver (exit $st), expected \"jump: $want, 0 failures\":"
      grep -m 10 -E '^(FAIL|jump)' "$e.log"
    fi
    tallies "$inv" "$e.log" > "$e.tallies" || { bad "sw-$bti ($cm): the tallies:"; head -10 "$e.tallies"; }
    if python3 -I "$check" tables "${o[0]}" "$inv" $bti objdump > "$e.check" 2>&1; then
      sed 's/^/  /' "$e.check"
      # The entries it read, and (Bti.on) found bti j at, must be every one of the inventory's.
      ne=$(sed -n -E 's/.* ([0-9]+) tables, ([0-9]+) entries .*/\1 \2/p' "$e.check")
      np=$(sed -n -E 's/.*; ([0-9]+) of them bti j .*/\1/p' "$e.check")
      if [ "$ne" = "$nsw $nent" ] && [ "$np" -eq "$([ $bti = on ] && echo "$nent" || echo 0)" ]; then
        nchk=$((nchk + 1)); nread=$((nread + ${ne#* }))
      else bad "jump_check.py ($bti) on ${o[0]} read '$ne' tables and entries ($np bti j), expected $nsw $nent"; fi
    else bad "jump_check.py ($bti) on ${o[0]}:"; head -10 "$e.check"; fi
  done
done
pie=$out/sw-on-pie

# jump_check.py fails when it should: the program without pads (refused by checkLandingPads)
# and the Bti.on output checked as Bti.off, at every entry and only that; one entry 4 bytes on
# (past its bti j) at that entry only; one entry out of its function, likewise.
# jfails LOG CLASS N: LOG has exactly N failures, all of class CLASS.
f0=$fail
jfails() {
  [ "$(grep -c '^FAIL ' "$1")" -eq "$3" ] && [ "$(grep -c "^FAIL \[$2\] " "$1")" -eq "$3" ]
}
if asm "$out/sw-nopads" && outs=$(link "$out" sw-nopads pie); then
  st=0; python3 -I "$check" tables "$outs" "$inv" on objdump > "$tmp/nopads.log" 2>&1 || st=$?
  { [ $st -eq 1 ] && jfails "$tmp/nopads.log" no-pad "$nent"; } ||
    bad "jump_check.py on the program without pads: exit $st, $(grep -c '^FAIL \[no-pad\]' "$tmp/nopads.log") [no-pad] of $(grep -c '^FAIL' "$tmp/nopads.log") failures, expected $nent"
else bad "the program without pads does not build"; fi
st=0; python3 -I "$check" tables "$pie" "$inv" off objdump > "$tmp/asoff.log" 2>&1 || st=$?
{ [ $st -eq 1 ] && jfails "$tmp/asoff.log" pad "$nent"; } ||
  bad "jump_check.py (off) on the Bti.on output: exit $st, $(grep -c '^FAIL \[pad\]' "$tmp/asoff.log") [pad] of $(grep -c '^FAIL' "$tmp/asoff.log") failures, expected $nent"
for p in "4 no-pad" "1048576 range"; do
  read -r delta cls <<< "$p"
  python3 -I "$check" poke "$pie" "$tmp/poked" 0 0 "$delta" || { bad "jump_check.py poke"; continue; }
  st=0; python3 -I "$check" tables "$tmp/poked" "$inv" on objdump > "$tmp/poked.log" 2>&1 || st=$?
  { [ $st -eq 1 ] && jfails "$tmp/poked.log" "$cls" 1 && grep -q "^FAIL \[$cls\] .*\.LJT0\[0\]" "$tmp/poked.log"; } ||
    bad "jump_check.py with .LJT0[0] moved by $delta: exit $st, $(grep '^FAIL' "$tmp/poked.log" | head -3)"
done

[ $fail -eq "$f0" ] && echo "jump_check.py self-tests: the program without pads, and the Bti.on output as Bti.off, fail at all $nent entries; .LJT0[0] moved 4 bytes or out of its function fails at that entry only"

# The driver's own checks fail when they should.
f0=$fail
# A run of all but the last switch: a complete, clean report of the shortened inventory, which
# fails the count and tally checks of the full one.
last=$((nsw - 1))
head -n "$last" "$inv" > "$tmp/short.txt"
st=0; xrun "$tmp/short.log" "$pie" "$seed" "$last" || st=$?
if [ $st -ne 0 ] || ! report_ok "$tmp/short.log" "$(expect "$tmp/short.txt")" ||
    ! tallies "$tmp/short.txt" "$tmp/short.log" > /dev/null; then
  bad "a run of $last switches (exit $st) is not a complete report of them"
fi
report_ok "$tmp/short.log" "$want" && bad "a run of $last switches passes the count check"
tallies "$inv" "$tmp/short.log" > /dev/null && bad "a run of $last switches passes the tally check"
# Tallies with one register missing from the changed set, too few negative indices, one NZCV
# value missing, one call in range less. (Each edit, RE|REPLACEMENT, on the first line matching.)
for e in '^(tally sw=0 .*changed=0x)([0-9a-f]*)7$|\1\23' '^(tally sw=0 .*neg=)[0-9]+ |\17 ' \
    '^(tally sw=0 .*nzcvin=)0xffff |\10x7fff ' '^(tally sw=1 inrange=)2 |\11 '; do
  re=${e%%|*}; to=${e#*|}
  sed -E "0,/$re/{s/$re/$to/}" "$pie.log" > "$tmp/tallies-bad.log"
  cmp -s "$pie.log" "$tmp/tallies-bad.log" && { bad "the tally edit $e changes nothing"; continue; }
  tallies "$inv" "$tmp/tallies-bad.log" > /dev/null && bad "tallies edited by $e pass the tally check"
done
# Inventories without a directed switch, with one reshaped, or with a row twice.
for t in len1 movk plain-holes; do
  grep -v " tag=$t\$" "$inv" > "$tmp/shrunk.txt"
  coverage "$tmp/shrunk.txt" "$count" > /dev/null && bad "an inventory without $t passes the coverage check"
done
for e in 'tag=imm-max$|n=4095 |n=4094 ' 'tag=idx-x0$|idx=0 |idx=1 ' 'tag=last-hole$|last=hole|last=case' \
    'tag=plain-x17$|kind=plain|kind=checked'; do
  IFS='|' read -r sel from to <<< "$e"
  l=$(grep -n -m 1 -E "$sel" "$inv" | cut -d: -f1)
  [ -n "$l" ] || { bad "no directed line matches $sel"; continue; }
  sed "${l}s/$from/$to/" "$inv" > "$tmp/reshaped.txt"
  coverage "$tmp/reshaped.txt" "$count" > /dev/null && bad "an inventory with line $l reshaped ($from to $to) passes the coverage check"
done
{ cat "$inv"; head -n 1 "$inv"; } > "$tmp/dup.txt"
coverage "$tmp/dup.txt" "$count" > /dev/null && bad "an inventory with a row twice passes the coverage check"
# A function table with row 1 a copy of row 0, or one row short: the driver refuses it.
mkdir -p "$tmp/badfn"
for v in dup short; do
  if [ $v = dup ]; then fns "$tmp/badfn" "$nsw" 1; else fns "$tmp/badfn" $((nsw - 1)); fi
  cc -fPIE -O2 -c -o "$tmp/badfn/fns.o" "$tmp/badfn/fns.c" &&
    cc -pie -o "$tmp/badfn/t" "$out/driver.o" "$tmp/badfn/fns.o" "$out/ref.o" "$tmp/trampoline.o" "$out/sw-on.o" ||
    { bad "the $v function table does not build"; continue; }
  st=0; xrun "$tmp/badfn/run.log" "$tmp/badfn/t" "$seed" || st=$?
  { [ $st -eq 2 ] && grep -q '^jump: a bad table' "$tmp/badfn/run.log"; } ||
    bad "a function table ($v): exit $st, $(head -1 "$tmp/badfn/run.log")"
done

[ $fail -eq "$f0" ] && echo "driver self-tests: a run of $last switches is complete and fails the full counts and tallies; 4 edited tallies, 8 edited inventories and 2 bad function tables are refused"

# The mutants (A64JumpHarness.mutants, each on the switch x3/x9 [100, 101, hole, 103, 104],
# default 105), the classes of failure each must cause, exactly, the number of failing checks and
# the index of the first: entry 0 and 1 swapped (indices 0 and 1); the bound 4 (index 4); b.hs to
# case 0 (the 34 indices out of range, from 5); case 3's value 102 (index 3); x5 written before
# the br (the 5 calls in range); NZCV written in an unchecked dispatch (cmp sets 0b0010: the 75
# of 80 calls entering with another value); sp moved in case 1 (index 1); d9 zeroed in case 3
# (index 3).
declare -A mclass mfails mfirst
mclass=([entry-swap]="value" [bound-low]="value" [bhs-case0]="value" [case-value]="value"
  [extra-reg]="reg" [nzcv]="nzcv" [sp]="sp" [simd]="simd")
mfails=([entry-swap]=2 [bound-low]=1 [bhs-case0]=34 [case-value]=1 [extra-reg]=5 [nzcv]=75 [sp]=1
  [simd]=1)
mfirst=([entry-swap]=0 [bound-low]=0x4 [bhs-case0]=0x5 [case-value]=0x3 [extra-reg]=0 [nzcv]=0 [sp]=0x1
  [simd]=0x3)
m=$out/mut
nm=0
if cdriver "$m" && asm "$m/sw" && outs=$(link "$m" sw pie); then
  table_ok "$outs" "$m/sw.txt" || bad "mut: the driver's table is not the inventory"
  names=$(sed -n -E 's/.* mutant=([a-z0-9-]+)$/\1/p' "$m/sw.txt" | sort | tr '\n' ' ')
  [ "$names" = "$(printf '%s\n' "${!mclass[@]}" | sort | tr '\n' ' ')" ] || bad "the mutants are $names"
  [ "$(wc -l < "$m/sw.txt")" -eq $((2 * ${#mclass[@]})) ] || bad "mut/sw.txt is not a twin and a mutant for each of ${#mclass[@]}"
  st=0; xrun "$m/run.log" "$outs" "$seed" || st=$?
  { [ $st -eq 1 ] && tail -n 1 "$m/run.log" | grep -q '^jump: '; } || bad "the mutants' driver exited $st, not 1 after its summary"
  mapfile -t ml < "$m/sw.txt"
  f0=$fail
  for ((k = 1; k < ${#ml[@]}; k += 2)); do
    tl=${ml[$((k - 1))]}; mu=${ml[$k]}; name=${mu##* mutant=}
    t2=${tl#* }; m2=${mu#* }
    [[ $mu == *" mutant=$name" ]] && [[ $tl == *" twin=$name" ]] && [ "${t2% twin=*}" = "${m2% mutant=*}" ] &&
      [ "${tl%% *}" = "sw=$((k - 1))" ] && [ "${mu%% *}" = "sw=$k" ] ||
      { bad "mut/sw.txt lines $k and $((k + 1)) are not the twin and mutant of one switch"; continue; }
    # Both complete every call and check (the counts of their own inventory line).
    c=$(expect <(echo "$tl") | sed -E 's/^1 switches, ([0-9]+) calls, ([0-9]+) checks$/calls=\1 checks=\2/')
    grep -qx "done sw $((k - 1)) $c failed=0" "$m/run.log" ||
      bad "the twin of mutant $name did not complete with $c and no failure"
    grep -q "^FAIL sw $((k - 1)) " "$m/run.log" && bad "the twin of mutant $name fails"
    grep -qx "done sw $k $c failed=${mfails[$name]}" "$m/run.log" ||
      bad "mutant $name did not complete with $c and ${mfails[$name]} failures: $(grep "^done sw $k " "$m/run.log")"
    grep -m 1 -E "^FAIL sw $k call " "$m/run.log" | grep -qE "^FAIL sw $k call [0-9]+ x=${mfirst[$name]} " ||
      bad "mutant $name: the first failure is not at index ${mfirst[$name]}: $(grep -m 1 -E "^FAIL sw $k " "$m/run.log")"
    got=$(grep -E "^FAIL sw $k call " "$m/run.log" | sed -E 's/^[^[]*\[([a-z0-9-]+)\].*/\1/' | sort -u | tr '\n' ' ' | sed 's/ $//')
    [ "$got" = "${mclass[$name]}" ] || bad "mutant $name: the driver reports [$got], expected [${mclass[$name]}]"
    nm=$((nm + 1))
  done
  [ $fail -eq "$f0" ] && echo "mut: $nm mutants, each failing exactly as expected, and their twins completing without a failure"
else bad "the mutants do not build"; fi

# The out-of-range entry. edge.o's table is .LJT0 at the start of its .rodata, and its entries'
# PREL32 relocations (against .text, addend: the target's offset in .text plus the entry's own
# offset) give the targets' offsets in .text. Linked first, edge.o's .text and .rodata start the
# output's, so with .rodata at R and .text at T entry j is T + a_j - R.
e=$out/edge
nedge=0
ecf=(-O2 -ffreestanding -fno-pie -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-jump-tables -Wall -Wextra -Werror)
if asm "$e/edge" &&
    traced as "$e/main.err" cc ${Ta[@]+"${Ta[@]}"} "${ecf[@]}" -c -o "$e/main.o" "$dir/edge.c" &&
    traced as "$e/ref.err" cc ${Ta[@]+"${Ta[@]}"} "${ecf[@]}" -c -o "$e/ref.o" "$e/ref.c"; then
  base=$(readelf -sW "$e/edge.o" | awk '$8 == ".LJT0" { print $2 }')
  mapfile -t rel < <(readelf -rW "$e/edge.o" | awk '/^Relocation section/ { s = $3 } s == "'"'"'.rela.rodata'"'"'" && /R_AARCH64/ { print $1, $3, $5, $7 }')
  if [ "$base" != 0000000000000000 ] || [ ${#rel[@]} -ne 3 ]; then
    bad "edge.o: .LJT0 at ${base:-nowhere}, ${#rel[@]} relocations in .rela.rodata, expected 0 and 3"
  else
    amax=-1; amin=-1; jmax=-1; jmin=-1
    for r in "${rel[@]}"; do
      read -r off typ sym add <<< "$r"
      [ "$typ" = R_AARCH64_PREL32 ] && [ "$sym" = .text ] || bad "edge.o: a $typ relocation against $sym in .rodata"
      j=$((16#$off / 4)); a=$((16#$add - 16#$off))
      if [ $amax -lt 0 ] || [ $a -gt $amax ]; then amax=$a; jmax=$j; fi
      if [ $amin -lt 0 ] || [ $a -lt $amin ]; then amin=$a; jmin=$j; fi
    done
    # edge DIR T R: link the edge program with .text at T and .rodata at R (.eh_frame 1 MiB past
    # .text, so that its own PREL32 words stay in range).
    edgelink() {
      traced ld "$e/$1.err" cc ${Tl[@]+"${Tl[@]}"} -static -nostdlib -nostartfiles -no-pie "${ldflags[@]}" \
        -Wl,-Ttext="$(printf '0x%x' "$2")" -Wl,--section-start=.rodata="$(printf '0x%x' "$3")" \
        -Wl,--section-start=.eh_frame="$(printf '0x%x' $(($2 + 0x100000)))" \
        -o "$e/$1" "$e/edge.o" "$e/main.o" "$e/ref.o"
    }
    # pos: the largest entry at 2^31 - 4, then 2^31; neg: the smallest at -2^31, then -2^31 - 4.
    for side in pos neg; do
      if [ $side = pos ]; then R=$((0x10000000)); T=$((R + (1 << 31) - 4 - amax)); j=$jmax; v=$(((1 << 31) - 4)); T2=$((T + 4)); R2=$R
      else T=$((0x10000000)); R=$((T + amin + (1 << 31))); j=$jmin; v=$((-(1 << 31))); T2=$T; R2=$((R + 4)); fi
      [ $((T % 4)) -eq 0 ] && [ $((R % 4)) -eq 0 ] || { bad "edge ($side): T $T or R $R not 4-aligned"; continue; }
      if edgelink "$side" $T $R; then
        python3 -I "$check" entry "$e/$side" 0 "$j" "$v" > "$e/$side.entry" || { bad "edge ($side):"; cat "$e/$side.entry"; }
        python3 -I "$check" tables "$e/$side" "$e/sw.txt" on objdump > "$e/$side.check" 2>&1 || { bad "edge ($side): jump_check.py:"; head -5 "$e/$side.check"; }
        st=0; xrun "$e/$side.log" "$e/$side" || st=$?
        { [ $st -eq 0 ] && [ "$(cat "$e/$side.log")" = "edge: ok 13 checks" ]; } ||
          bad "edge ($side): the run (exit $st): $(head -2 "$e/$side.log")"
      else bad "edge ($side): .LJT0[$j] = $v does not link:"; diag "$e/$side.err" | head -5; continue; fi
      # 4 bytes further: exactly ld's PREL32 overflow at that entry, and no output.
      if edgelink "$side-over" $T2 $R2; then bad "edge ($side): .LJT0[$j] 4 bytes past $v links"
      else
        want="(.rodata+$(printf '0x%x' $((4 * j)))): relocation truncated to fit: R_AARCH64_PREL32 against \`.text'"
        got=$(grep 'relocation truncated' "$e/$side-over.err")
        [ "$(diag "$e/$side-over.err")" = "$want"$'\n'"collect2: error: ld returned 1 exit status" ] &&
          [ ! -e "$e/$side-over" ] || { bad "edge ($side): ld's diagnostics 4 bytes past $v, expected only $want:"; diag "$e/$side-over.err" | head -5; }
        [ $fail -eq 0 ] && nedge=$((nedge + 1)) && echo "edge ($side): .LJT0[$j] = $v links and runs ($(cat "$e/$side.log")); 4 bytes further, ld: $got"
      fi
    done
  fi
else bad "the edge program does not build"; fi

if [ $fail -eq 0 ]; then
  echo "a64-jump: ok ($mode, seed $seed: $nsw switches ($count random) in $nrun linked programs (Bti.off" \
    "and Bti.on; -no-pie, -pie and a -shared library from a -pie), each report exact, $nchk ELF table checks" \
    "($nread entries read), no TEXTREL; the edge entries at 2^31 - 4 and -2^31 linked and run and 4" \
    "bytes past refused by ld in $nedge links; $nm mutants and every self-test failing as expected)"
fi
exit $fail
