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
# text executable. Every linked output, these and every other this script links, must be its
# kind in the loader's view (tests/aarch64/elf_view.py check: a dynamically linked executable, a
# PIE, a shared library, or for the edge program a static executable), with no TEXTREL and a
# stack that is exactly RW, and each run must exit 0 reporting exactly
# the switches, calls and checks this script computes from the inventory (sw.txt), with no
# failure: every index of a bounds-checked switch in range, 18 fixed ones out of range (n,
# negative, and 64-bit indices whose low 32 bits are in range) and 16 random ones, and every
# index of an unchecked one with each NZCV value, each result equal to GCC's switch, and x1-x29
# outside the switch's index and scratch registers, x30, sp, d8-d15 and (unchecked) NZCV
# unchanged. The driver's inputs, as the trampoline read them back at entry, must be the
# inventory's (jump_check.py inputs): a checked switch's indices in range once each, its indices
# out of range the 18 fixed ones and 16 distinct others, an unchecked switch's every (index, NZCV)
# pair once, every NZCV value entered with, and the registers changed the index and scratch
# registers and at most x0 besides. The driver's table must be the inventory's, and the inventory
# must hold exactly the directed shapes written out below (coverage) and COUNT random switches
# meeting the diversity minimums there. jump_check.py then reads every table entry from each
# linked output (the library for the shared link), with the case map (cases.txt), and checks each
# table's length (its end label), that each entry's target is its case's label (the default's
# for a hole), decoded by objdump, the tables' places in .rodata, that no relocation the loader
# applies (DT_RELA, DT_REL, DT_JMPREL, DT_RELR) writes a table, and, under Bti.on, that every
# target is `bti j` by a hand-written bit check and by objdump (under Bti.off: that none is).
#
# The out-of-range entry: the edge switch (edge/edge.s, three entries) is linked static with
# edge.c (no C library) and GCC's c_sw0, at `-Ttext` and `--section-start=.rodata` computed from
# edge.o's own PREL32 relocations, so that its largest entry is exactly 2^31 - 4 and, in a second
# link, its smallest exactly -2^31 (jump_check.py reads the linked value); both must link and run
# (13 calls against GCC's switch). With the text 4 bytes further away, each must fail to link
# with exactly one diagnostic, every other line of the log a known trace or context line: ld's
# "relocation truncated to fit: R_AARCH64_PREL32 against `.text'" at that entry's offset in
# .rodata (step 19.0's probe); that log with an indented diagnostic added, and the three
# overflows 1 MiB further, must be refused by that check.
#
# Each check is shown to fail: the mutants (mut/: a switch broken one way, after its pristine
# twin, the same switch, which must complete all its calls and checks without a failure) must
# complete their calls and fail with exactly the class and the failing indices listed below; the
# Bti.on program without its pads (sw-nopads.s, which checkLandingPads refuses), the Bti.on
# output checked as Bti.off, and a check with no disassembly must fail jump_check.py at every
# entry; an entry moved 4 bytes or out of its function, or two entries swapped, at those entries
# only; the last table one entry short in the inventory, at its length; and a DT_RELA or a
# DT_RELR relocation (of a -z pack-relative-relocs link) moved onto a table, at [dynrel]. A run
# of all but the last switch must give a complete, clean report of the shortened inventory and
# fail the count and input checks of the full one; edited inputs (one with x0 unchanged excepted,
# which must pass), inventories without a directed switch, with one reshaped or duplicated, or
# with the random switches collapsed or short, must fail; and a function table with a duplicated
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
view=$PWD/tests/aarch64/elf_view.py
tmp=$(mktemp -d) && [ -d "$tmp" ] || { echo "a64-jump: mktemp -d failed"; exit 2; }
trap 'rm -rf "$tmp"' EXIT
timeout_s=${LXA_JUMP_TIMEOUT:-600}
fail=0
# fail counts the failures, so that each part can tell whether it added one.
bad() { echo "a64-jump: FAIL: $*"; fail=$((fail + 1)); }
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
# The tools' diagnostics in LOG: every line but the known lines of the traces (the command lines
# gcc -v and collect2 print, a tool's absolute path then a space, gcc's after a space; cc1's
# include directories between its search lines; gcc's settings, version and configuration lines, cc1's include
# search, and the version lines -Wa,-v and -Wl,-v print) and ld's context lines (`FILE: in
# function `SYM':`), with ld's own `PATH/ld: ` prefix and the object before a section location
# (`FILE.o:(.rodata+0x4): ...`) dropped. Any other line is kept, so an unexpected diagnostic is
# never filtered away.
diag() {
  awk '
  /^#include .* search starts here:$/ { inc = 1; next }
  /^End of search list\.$/ { inc = 0; next }
  inc && /^ \/[^ ]*$/ { next }
  /^(COLLECT_[A-Z_]+|COMPILER_PATH|LIBRARY_PATH)=/ { next }
  /^ ?\/[^ :]*\/(ld|ld\.bfd|as|collect2|cc1|lto-wrapper|lto1) / { next }
  /^\tcompiled by GNU C version / { next }
  /^(Using built-in specs\.|Target: |Configured with: |Thread model: |Supported LTO compression algorithms: |gcc version |collect2 version |GNU ld |GNU assembler version |Reading specs from |#include |End of search list\.|ignoring (nonexistent|duplicate) directory |GNU C[0-9]* |GGC heuristics: |Compiler executable checksum: )/ { next }
  { sub(/^[^ :]*ld(\.bfd)?: /, "") }
  /^[^ ]*: in function `[^ ]*'"'"':$/ { next }
  { sub(/^[^ :(]*\.o:\(/, "("); print }' "$@"
}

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
# asm DIR/NAME: assemble the printer's DIR/NAME.s, which must carry the printer's stack note (elf_view.py stacknote: one empty .note.GNU-stack, no flags).
asm() {
  traced as "$1.err" as ${Av[@]+"${Av[@]}"} --fatal-warnings -L -o "$1.o" "$1.s" ||
    { echo "as rejects $1.s:"; head -5 "$1.err"; return 1; }
  python3 -I "$view" stacknote "$1.o"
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
# hygiene KIND FILE: FILE is a KIND image in the loader's view (elf_view.py check: no TEXTREL,
# a stack that is exactly RW).
hygiene() {
  local v
  v=$(python3 -I "$view" check "$2" "$1" 2>&1) || bad "$2 is not a clean $1 image: $(tr '\n' ';' <<< "$v")"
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

# The inputs of log $2 against inventory $1, of the switches $3 (a list) if given (jump_check.py
# inputs: the indices and NZCV values the calls were entered with, and the registers they
# changed).
tallies() { python3 -I "$check" inputs "$@"; }

# The inventory $1 holds exactly the directed switches below, each in its shape (kind, length,
# index and scratch registers, holes, and whether the first and last entries are cases or
# holes), and $2 random ones; no switch number twice. Of the c random ones: at least c/4
# (rounded down) unchecked and c/2 checked; min(19, c) index registers (all of x0-x18) and
# min(5, c) scratch registers; c/2 of 1 to 40 entries and c/8 of more (up to 600), c/16 of them
# checked and c/16 unchecked, with more than 400 in one if c >= 100; c/5 each with a hole first, a hole last, and no hole.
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
    if (tag == "random") { nr++; kinds[get("kind")]++; ri[get("idx")] = 1; rt[get("tmp")] = 1
      n = get("n") + 0; if (n > 40) { rlong++; rlk[get("kind")]++ } else rshort++; if (n > rmax) rmax = n
      if (get("first") == "hole") rfirst++; if (get("last") == "hole") rlast++; if (get("holes") == "0") rnone++
      next }
    if (!(tag in want)) { printf "unexpected tag %s\n", tag; err++; next }
    got[tag]++
    if (sh != want[tag]) { printf "directed %s: shape %s, expected %s\n", tag, sh, want[tag]; err++ } }
  END {
    for (t in want) if (got[t] + 0 != 1) { printf "directed %s: %d switches, expected 1\n", t, got[t]; err++ }
    if (nr + 0 != count + 0) { printf "%d random switches, expected %d\n", nr, count; err++ }
    c = nr + 0; ni = 0; nt = 0; for (r in ri) ni++; for (r in rt) nt++
    if (kinds["plain"] + 0 < int(c / 4) || kinds["checked"] + 0 < int(c / 2)) { printf "random: %d unchecked and %d checked, expected at least %d and %d\n", kinds["plain"], kinds["checked"], int(c / 4), int(c / 2); err++ }
    if (ni != (c < 19 ? c : 19) || nt < (c < 5 ? c : 5)) { printf "random: %d index and %d scratch registers, expected %d and at least %d\n", ni, nt, (c < 19 ? c : 19), (c < 5 ? c : 5); err++ }
    if (rshort + 0 < int(c / 2) || rlong + 0 < int(c / 8) || (c >= 100 && rmax + 0 <= 400)) { printf "random: %d of at most 40 entries, %d of more, at most %d, expected at least %d, %d and (from 100 switches) above 400\n", rshort, rlong, rmax, int(c / 2), int(c / 8); err++ }
    if (rlk["checked"] + 0 < int(c / 16) || rlk["plain"] + 0 < int(c / 16)) { printf "random: %d checked and %d unchecked of more than 40 entries, expected at least %d each\n", rlk["checked"], rlk["plain"], int(c / 16); err++ }
    if (rfirst + 0 < int(c / 5) || rlast + 0 < int(c / 5) || rnone + 0 < int(c / 5)) { printf "random: %d with a hole first, %d last, %d with none, expected at least %d each\n", rfirst, rlast, rnone, int(c / 5); err++ }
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
cases=$out/cases.txt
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
    tallies "$inv" "$e.log" > "$e.tallies" || { bad "sw-$bti ($cm): the inputs:"; head -10 "$e.tallies"; }
    if python3 -I "$check" tables "${o[0]}" "$inv" "$cases" $bti objdump > "$e.check" 2>&1; then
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

# jump_check.py fails when it should, each exactly as listed (jexpect LOG "CLASS:N ..." CLASS
# [ENTRY]: exit 1, exactly N failures of each CLASS and no other, and if ENTRY is given, each
# failure of CLASS naming it): the program without pads (refused by checkLandingPads) and the
# Bti.on output checked as Bti.off, at every entry; objdump replaced by /bin/true (nothing
# decoded), at every entry; one entry 4 bytes on (past its bti j: neither its label nor a pad)
# and one out of its function, at that entry; two entries of .LJT1 (its default and its case 1)
# swapped, at both; the last table's length one short in the inventory (and the case map); a
# DT_RELA relocation, and (in a -z pack-relative-relocs link, whose DT_RELR entries must be
# read) a DT_RELR address, moved onto .LJT0.
f0=$fail
jexpect() {
  local log=$1 want=$2 cls=${3:-} ent=${4:-} got
  got=$(sed -n -E 's/^FAIL \[([a-z-]+)\] .*/\1/p' "$log" | sort | uniq -c | awk '{ printf "%s%s:%d", (NR > 1 ? " " : ""), $2, $1 }')
  [ "$got" = "$want" ] || return 1
  [ -z "$ent" ] || [ "$(grep "^FAIL \[$cls\] " "$log" | grep -vcF "$ent")" -eq 0 ]
}
# jrun LOG WANT CLASS ENTRY -- ARGS...: run jump_check.py ARGS to LOG and jexpect it.
jrun() {
  local log=$1 want=$2 cls=$3 ent=$4 st=0; shift 5
  python3 -I "$check" "$@" > "$log" 2>&1 || st=$?
  { [ $st -eq 1 ] && jexpect "$log" "$want" "$cls" "$ent"; } ||
    bad "jump_check.py $* (exit $st): expected $want${ent:+ at $ent}, got: $(grep -m 3 '^FAIL' "$log")"
}
if asm "$out/sw-nopads" && outs=$(link "$out" sw-nopads pie); then
  hygiene pie "$outs"
  jrun "$tmp/nopads.log" "no-pad:$nent" "" "" -- tables "$outs" "$inv" "$cases" on objdump
else bad "the program without pads does not build"; fi
jrun "$tmp/asoff.log" "pad:$nent" "" "" -- tables "$pie" "$inv" "$cases" off objdump
jrun "$tmp/nodec.log" "decode:$nent" "" "" -- tables "$pie" "$inv" "$cases" on /bin/true
jrun "$tmp/nodec-off.log" "decode:$nent" "" "" -- tables "$out/sw-off-pie" "$inv" "$cases" off /bin/true
for p in "4 no-pad:1 target:1" "1048576 range:1"; do
  read -r delta w1 w2 <<< "$p"
  python3 -I "$check" poke "$pie" "$tmp/poked" 0 0 "$delta" || { bad "jump_check.py poke"; continue; }
  jrun "$tmp/poked.log" "$w1${w2:+ $w2}" "${w1%%:*}" ".LJT0[0]" -- tables "$tmp/poked" "$inv" "$cases" on objdump
done
python3 -I "$check" swap "$pie" "$tmp/swapped" 1 0 1 || bad "jump_check.py swap"
jrun "$tmp/swapped.log" "target:2" target ".LJT1[" -- tables "$tmp/swapped" "$inv" "$cases" on objdump
# Data at a target: a two-entry table whose cases label a `.word` (data, by its mapping symbol)
# and an `.inst` objdump cannot decode, each fails [decode] under either mode, and nothing else.
mkdir -p "$tmp/data"
cat > "$tmp/data/d.s" <<'EOF'
	.text
	.p2align 2
	.globl lx_sw0
	.type lx_sw0, %function
lx_sw0:
	nop
.Lc0_0:
	.word 0xd503249f
.Lc0_1:
	.inst 0xffffffff
	ret
	.size lx_sw0, . - lx_sw0
	.section .rodata
	.p2align 2
.LJT0:
	.4byte .Lc0_0 - .LJT0
	.4byte .Lc0_1 - .LJT0
.LJTE0:
	.section .note.GNU-stack,"",%progbits
EOF
echo "sw=0 kind=checked n=2 idx=1 tmp=2 holes=0 first=case last=case tag=data" > "$tmp/data/sw.txt"
echo "sw=0 cases=0,1" > "$tmp/data/cases.txt"
if traced as "$tmp/data/d.err" as ${Av[@]+"${Av[@]}"} --fatal-warnings -L -o "$tmp/data/d.o" "$tmp/data/d.s" &&
    traced ld "$tmp/data/so.err" cc ${Tl[@]+"${Tl[@]}"} -shared -nostdlib "${ldflags[@]}" -o "$tmp/data/d.so" "$tmp/data/d.o"; then
  hygiene shared "$tmp/data/d.so"
  for b in on off; do
    jrun "$tmp/data/$b.log" "decode:2" decode ".LJT0[" -- tables "$tmp/data/d.so" "$tmp/data/sw.txt" "$tmp/data/cases.txt" $b objdump
  done
else bad "the data-target library does not build:"; diag "$tmp/data/d.err" "$tmp/data/so.err" | head -5; fi
# The last table one entry short: its last entry dropped from the inventory and the case map.
awk -v l="$nsw" 'NR == l { for (i = 1; i <= NF; i++) { if ($i ~ /^n=/) $i = "n=" (substr($i, 3) - 1); if ($i == "last=hole") h = 1 }
  if (h) for (i = 1; i <= NF; i++) if ($i ~ /^holes=/) $i = "holes=" (substr($i, 7) - 1) } { print }' "$inv" > "$tmp/short-inv.txt"
awk -v l="$nsw" -v n="$(awk -v l="$nsw" 'NR == l { for (i = 1; i <= NF; i++) if ($i ~ /^n=/) print substr($i, 3) - 1 }' "$inv")" \
  'NR == l { split(substr($2, 7), c, ","); s = ""; for (i = 1; i in c; i++) if (c[i] != "" && c[i] + 0 != n) s = s (s == "" ? "" : ",") c[i]; $2 = "cases=" s } { print }' \
  "$cases" > "$tmp/short-cases.txt"
cmp -s "$inv" "$tmp/short-inv.txt" && bad "the shortened inventory is the inventory"
jrun "$tmp/shortlen.log" "length:1" length ".LJT$((nsw - 1))" -- tables "$pie" "$tmp/short-inv.txt" "$tmp/short-cases.txt" on objdump
# Relocations: the -pie output's DT_RELA, and a DT_RELR link's, each with one moved onto .LJT0.
python3 -I "$check" retarget "$pie" "$tmp/rela-moved" rela 0 || bad "jump_check.py retarget rela"
jrun "$tmp/rela.log" "dynrel:1" dynrel "writes .LJT0" -- tables "$tmp/rela-moved" "$inv" "$cases" on objdump
grep -qE ' [1-9][0-9]* relocations read \([^)]*DT_RELA[,)]' "$pie.check" || bad "jump_check.py read no DT_RELA relocation in $pie: $(tail -n 1 "$pie.check")"
relr=$out/sw-on-relr
# An ld that prints `-z pack-relative-relocs ignored` (2.42 did, and wrote DT_RELA; 2.45.1 and
# 2.46 wrote DT_RELR: docs/ASM-aarch64.md, "Other link facts, measured") must then write no
# DT_RELR, and the moved DT_RELA relocation above is the control.
nrelr=0
if traced ld "$relr.err" cc ${Tl[@]+"${Tl[@]}"} -pie -Wl,-z,text -Wl,-z,pack-relative-relocs "${ldflags[@]}" -o "$relr" \
    "$out/driver.o" "$out/fns.o" "$out/ref.o" "$tmp/trampoline.o" "$out/sw-on.o"; then
  hygiene pie "$relr"
  if grep -q 'warning: -z pack-relative-relocs ignored' "$relr.err"; then
    readelf -dW "$relr" | grep -q '(RELR)' && bad "ld ignores -z pack-relative-relocs but $relr has DT_RELR"
    echo "ld ignores -z pack-relative-relocs (no AArch64 DT_RELR): the DT_RELR control is not run with it"
  elif python3 -I "$check" tables "$relr" "$inv" "$cases" on objdump > "$relr.check" 2>&1 &&
      grep -qE ' [1-9][0-9]* relocations read \([^)]*DT_RELR' "$relr.check"; then
    python3 -I "$check" retarget "$relr" "$tmp/relr-moved" relr 0 || bad "jump_check.py retarget relr"
    st=0; python3 -I "$check" tables "$tmp/relr-moved" "$inv" "$cases" on objdump > "$tmp/relr.log" 2>&1 || st=$?
    # The moved address entry carries the bitmaps after it, so it may put several on tables.
    { [ $st -eq 1 ] && [ "$(grep -c '^FAIL ' "$tmp/relr.log")" -ge 1 ] &&
        [ "$(grep -c '^FAIL ' "$tmp/relr.log")" -eq "$(grep -c '^FAIL \[dynrel\] .*DT_RELR' "$tmp/relr.log")" ] &&
        grep -q '^FAIL \[dynrel\] .* writes \.LJT0' "$tmp/relr.log"; } ||
      bad "jump_check.py with a DT_RELR address moved onto .LJT0 (exit $st): $(grep -m 3 '^FAIL' "$tmp/relr.log")"
    # Only a bitmap's bit on .LJT0 (its address entry is just before the tables), and only the
    # dynamic section's DT_RELR to find it (the section is no longer SHT_RELR).
    python3 -I "$check" retarget "$relr" "$tmp/relr-bitmap" relr-bitmap 0 || bad "jump_check.py retarget relr-bitmap"
    readelf -SW "$tmp/relr-bitmap" | grep -q ' RELR ' && bad "$tmp/relr-bitmap still has an SHT_RELR section"
    jrun "$tmp/relr-bitmap.log" "dynrel:1" dynrel "(DT_RELR) writes .LJT0" -- tables "$tmp/relr-bitmap" "$inv" "$cases" on objdump
    nrelr=1
  else bad "jump_check.py on the DT_RELR link: $(grep -m 3 -E '^FAIL|relocations read' "$relr.check")"; fi
else bad "the -z pack-relative-relocs link fails:"; diag "$relr.err" | head -5; fi

[ $fail -eq "$f0" ] && echo "jump_check.py self-tests: the program without pads, the Bti.on output as Bti.off, and no disassembly fail at all $nent entries; .LJT0[0] moved 4 bytes or out of its function, and two entries of .LJT1 swapped, fail at those entries only; the last table one entry short fails its length; a DT_RELA relocation$([ $nrelr -eq 1 ] && echo ", a DT_RELR address and a DT_RELR bitmap bit (found only through PT_DYNAMIC)") moved onto .LJT0 fail [dynrel]; data at two targets fails [decode]"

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
# The inputs edited (each RE|REPLACEMENT, on the first line matching): the scratch register
# missing from the changed set, or one more register in it; one NZCV value never entered with;
# one index in range fewer; one (index, NZCV) pair of the unchecked plain-len1 fewer; the last
# random index out of range of switch 0 replaced by n (1, already a fixed one), or the first fixed
# one by 2^40. And an edit that must pass: x0 missing from the changed set (a switch may return
# its index).
pl=$(grep -m 1 ' tag=plain-len1$' "$inv" | sed -E 's/^sw=([0-9]+) .*/\1/')
for e in '^(inputs sw=0 .*changed=0x)7$|\13' '^(inputs sw=0 .*changed=0x)7$|\1f' \
    '^(inputs sw=0 .*nzcvin=)0xffff |\10x7fff ' '^(inputs sw=1 calls=36 inrange=)2 |\11 ' \
    "^(inputs sw=$pl calls=16 inrange=1 pairs=)16 |\\115 " '^(oob sw=0 x=.*,)0x[0-9a-f]+$|\10x1' \
    '^(oob sw=0 x=)0x1,|\10x10000000000,'; do
  re=${e%%|*}; to=${e#*|}
  sed -E "0,/$re/{s/$re/$to/}" "$pie.log" > "$tmp/tallies-bad.log"
  cmp -s "$pie.log" "$tmp/tallies-bad.log" && { bad "the inputs edit $e changes nothing"; continue; }
  tallies "$inv" "$tmp/tallies-bad.log" > /dev/null && bad "inputs edited by $e pass the inputs check"
done
sed -E '0,/^(inputs sw=0 .*changed=0x)7$/{s//\16/}' "$pie.log" > "$tmp/tallies-x0.log"
{ ! cmp -s "$pie.log" "$tmp/tallies-x0.log" && tallies "$inv" "$tmp/tallies-x0.log" > /dev/null; } ||
  bad "inputs with x0 unchanged (a switch returning its index) fail the inputs check"
# All 16 random indices out of range of switch 0 replaced by its n (1).
awk -F, -v OFS=, '/^oob sw=0 x=/ && !d { for (i = 19; i <= NF; i++) $i = "0x1"; d = 1 } { print }' "$pie.log" > "$tmp/tallies-atn.log"
{ ! cmp -s "$pie.log" "$tmp/tallies-atn.log" && ! tallies "$inv" "$tmp/tallies-atn.log" > /dev/null; } ||
  bad "inputs with the random indices out of range all n pass the inputs check"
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
# The random rows collapsed to one entry with fixed registers (kinds alternating), or kept but
# none longer than 40 entries: the minimums refuse both.
awk '/ tag=random$/ { $2 = (NR % 2 ? "kind=checked" : "kind=plain"); $3 = "n=1"; $4 = "idx=1"; $5 = "tmp=2"; $6 = "holes=0"; $7 = "first=case"; $8 = "last=case" } { print }' "$inv" > "$tmp/collapsed.txt"
coverage "$tmp/collapsed.txt" "$count" > /dev/null && bad "an inventory with its random switches collapsed passes the coverage check"
awk '/ tag=random$/ { n = substr($3, 3) + 0; if (n > 40) $3 = "n=40" } { print }' "$inv" > "$tmp/nolong.txt"
cmp -s "$inv" "$tmp/nolong.txt" && bad "no random switch has more than 40 entries"
coverage "$tmp/nolong.txt" "$count" > /dev/null && bad "an inventory without a random switch of more than 40 entries passes the coverage check"
awk '/ tag=random$/ { n = substr($3, 3) + 0; if (n > 40) $2 = "kind=plain" } { print }' "$inv" > "$tmp/longplain.txt"
cmp -s "$inv" "$tmp/longplain.txt" && bad "no random checked switch has more than 40 entries"
coverage "$tmp/longplain.txt" "$count" > /dev/null && bad "an inventory whose long random switches are all unchecked passes the coverage check"
# A function table with row 1 a copy of row 0, or one row short: the driver refuses it.
mkdir -p "$tmp/badfn"
for v in dup short; do
  if [ $v = dup ]; then fns "$tmp/badfn" "$nsw" 1; else fns "$tmp/badfn" $((nsw - 1)); fi
  traced as "$tmp/badfn/fns.err" cc ${Ta[@]+"${Ta[@]}"} -fPIE -O2 -c -o "$tmp/badfn/fns.o" "$tmp/badfn/fns.c" &&
    traced ld "$tmp/badfn/t.err" cc ${Tl[@]+"${Tl[@]}"} -pie -o "$tmp/badfn/t" "$out/driver.o" "$tmp/badfn/fns.o" "$out/ref.o" "$tmp/trampoline.o" "$out/sw-on.o" ||
    { bad "the $v function table does not build"; continue; }
  hygiene pie "$tmp/badfn/t"
  st=0; xrun "$tmp/badfn/run.log" "$tmp/badfn/t" "$seed" || st=$?
  { [ $st -eq 2 ] && grep -q '^jump: a bad table' "$tmp/badfn/run.log"; } ||
    bad "a function table ($v): exit $st, $(head -1 "$tmp/badfn/run.log")"
done

[ $fail -eq "$f0" ] && echo "driver self-tests: a run of $last switches is complete and fails the full counts and tallies; 8 edited inputs are refused and one with x0 unchanged accepted; 11 edited inventories and 2 bad function tables are refused"

# The mutants (A64JumpHarness.mutants, each on the switch x3/x9 [100, 101, hole, 103, 104],
# default 105, checked unless stated), the one class of failure each must cause and the index of
# every failing check, in call order (the driver's `fails` line), exactly: entry 0 and 1 swapped
# (indices 0 and 1); the bound 4 (index 4); b.hs to case 0 (the 34 indices out of range, the
# switch's own oob line); case 3's value 102 (index 3); x5 written before the br (the 5 indices in
# range); NZCV written in an unchecked dispatch (cmp sets 0b0010: each index 0 to 4 in the 15
# calls entering with another value); sp moved in case 1 (index 1); d9 zeroed in case 3 (index 3).
nzl=$(for i in 0 1 2 3 4; do for ((v = 0; v < 15; v++)); do echo "0x$i"; done; done | paste -sd,)
declare -A mclass mlist
mclass=([entry-swap]="value" [bound-low]="value" [bhs-case0]="value" [case-value]="value"
  [extra-reg]="reg" [nzcv]="nzcv" [sp]="sp" [simd]="simd")
mlist=([entry-swap]=0x0,0x1 [bound-low]=0x4 [bhs-case0]=oob [case-value]=0x3
  [extra-reg]=0x0,0x1,0x2,0x3,0x4 [nzcv]=$nzl
  [sp]=0x1 [simd]=0x3)
m=$out/mut
nm=0
if cdriver "$m" && asm "$m/sw" && outs=$(link "$m" sw pie); then
  hygiene pie "$outs"
  table_ok "$outs" "$m/sw.txt" || bad "mut: the driver's table is not the inventory"
  names=$(sed -n -E 's/.* mutant=([a-z0-9-]+)$/\1/p' "$m/sw.txt" | sort | tr '\n' ' ')
  [ "$names" = "$(printf '%s\n' "${!mclass[@]}" | sort | tr '\n' ' ')" ] || bad "the mutants are $names"
  [ "$(wc -l < "$m/sw.txt")" -eq $((2 * ${#mclass[@]})) ] || bad "mut/sw.txt is not a twin and a mutant for each of ${#mclass[@]}"
  st=0; xrun "$m/run.log" "$outs" "$seed" || st=$?
  { [ $st -eq 1 ] && tail -n 1 "$m/run.log" | grep -q '^jump: '; } || bad "the mutants' driver exited $st, not 1 after its summary"
  mapfile -t ml < "$m/sw.txt"
  f0=$fail
  # The inputs of every twin and mutant, before any failure list is read from them (the
  # extra-reg mutant excepted, whose changed registers include x5 by design: its list is fixed
  # indices in range); the bhs-case0 mutant's oob line, edited to call index 0 once instead, must
  # be refused.
  chk=$(grep -v ' mutant=extra-reg$' "$m/sw.txt" | sed -E 's/^sw=([0-9]+) .*/\1/' | paste -sd,)
  tallies "$m/sw.txt" "$m/run.log" "$chk" > "$m/inputs.log" || { bad "mut: the inputs:"; head -5 "$m/inputs.log"; }
  kb=$(sed -n -E 's/^sw=([0-9]+) .* mutant=bhs-case0$/\1/p' "$m/sw.txt")
  sed -E "s/^(oob sw=$kb x=.*,)0x[0-9a-f]+\$/\10x0/" "$m/run.log" > "$m/run-bad.log"
  { ! cmp -s "$m/run.log" "$m/run-bad.log" && ! tallies "$m/sw.txt" "$m/run-bad.log" "$kb" > /dev/null; } ||
    bad "mut: the bhs-case0 mutant's inputs with index 0 for one out of range pass the inputs check"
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
    want=${mlist[$name]}
    [ "$want" = oob ] && want=$(sed -n "s/^oob sw=$k x=//p" "$m/run.log")
    nf=$(tr ',' '\n' <<< "$want" | grep -c .)
    grep -qx "done sw $k $c failed=$nf" "$m/run.log" ||
      bad "mutant $name did not complete with $c and $nf failures: $(grep "^done sw $k " "$m/run.log")"
    got=$(grep "^fails sw=$k " "$m/run.log")
    [ "$got" = "fails sw=$k class=${mclass[$name]} x=$want" ] ||
      bad "mutant $name: the driver reports '$got', expected [${mclass[$name]}] at $want"
    grep -q "^fails sw=$((k - 1)) " "$m/run.log" && bad "the twin of mutant $name reports failures"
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
    # overflow_ok LOG J: LOG's diagnostics (diag) are exactly ld's PREL32 overflow at entry J and
    # collect2's summary.
    overflow_ok() {
      [ "$(diag "$1")" = "(.rodata+$(printf '0x%x' $((4 * $2)))): relocation truncated to fit: R_AARCH64_PREL32 against \`.text'"$'\n'"collect2: error: ld returned 1 exit status" ]
    }
    # pos: the largest entry at 2^31 - 4, then 2^31; neg: the smallest at -2^31, then -2^31 - 4.
    for side in pos neg; do
      fe=$fail
      if [ $side = pos ]; then R=$((0x10000000)); T=$((R + (1 << 31) - 4 - amax)); j=$jmax; v=$(((1 << 31) - 4)); T2=$((T + 4)); R2=$R
      else T=$((0x10000000)); R=$((T + amin + (1 << 31))); j=$jmin; v=$((-(1 << 31))); T2=$T; R2=$((R + 4)); fi
      [ $((T % 4)) -eq 0 ] && [ $((R % 4)) -eq 0 ] || { bad "edge ($side): T $T or R $R not 4-aligned"; continue; }
      if edgelink "$side" $T $R; then
        hygiene static "$e/$side"
        python3 -I "$check" entry "$e/$side" 0 "$j" "$v" > "$e/$side.entry" || { bad "edge ($side):"; cat "$e/$side.entry"; }
        python3 -I "$check" tables "$e/$side" "$e/sw.txt" "$e/cases.txt" on objdump > "$e/$side.check" 2>&1 || { bad "edge ($side): jump_check.py:"; head -5 "$e/$side.check"; }
        st=0; xrun "$e/$side.log" "$e/$side" || st=$?
        { [ $st -eq 0 ] && [ "$(cat "$e/$side.log")" = "edge: ok 13 checks" ]; } ||
          bad "edge ($side): the run (exit $st): $(head -2 "$e/$side.log")"
      else bad "edge ($side): .LJT0[$j] = $v does not link:"; diag "$e/$side.err" | head -5; continue; fi
      # 4 bytes further: exactly ld's PREL32 overflow at that entry, and no output.
      if edgelink "$side-over" $T2 $R2; then bad "edge ($side): .LJT0[$j] 4 bytes past $v links"
      else
        got=$(grep 'relocation truncated' "$e/$side-over.err")
        overflow_ok "$e/$side-over.err" "$j" && [ ! -e "$e/$side-over" ] ||
          { bad "edge ($side): ld's diagnostics 4 bytes past $v, expected only the overflow at entry $j:"; diag "$e/$side-over.err" | head -5; }
        # The same log with an indented diagnostic before collect2's line: refused too.
        sed '/^collect2: error: ld returned 1 exit status$/i\  error: an indented diagnostic' "$e/$side-over.err" > "$e/$side-indent.err"
        { ! cmp -s "$e/$side-over.err" "$e/$side-indent.err" && ! overflow_ok "$e/$side-indent.err" "$j"; } ||
          bad "edge ($side): the overflow with an indented diagnostic added passes the diagnostics check"
        # 1 MiB further, every entry overflows: three diagnostics, which overflow_ok refuses.
        if [ $side = pos ]; then T3=$((T2 + 0x100000)); R3=$R2; else T3=$T2; R3=$((R2 + 0x100000)); fi
        if edgelink "$side-far" $T3 $R3; then bad "edge ($side): the link 1 MiB further succeeds"
        else
          [ "$(diag "$e/$side-far.err" | grep -c 'relocation truncated to fit: R_AARCH64_PREL32')" -eq 3 ] &&
            ! overflow_ok "$e/$side-far.err" "$j" ||
            { bad "edge ($side): the link 1 MiB further, three overflows, is not refused by the diagnostics check:"; diag "$e/$side-far.err" | head -5; }
        fi
        [ $fail -eq "$fe" ] && nedge=$((nedge + 1)) && echo "edge ($side): .LJT0[$j] = $v links and runs ($(cat "$e/$side.log")); 4 bytes further, ld: $got"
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
exit $((fail > 0))
