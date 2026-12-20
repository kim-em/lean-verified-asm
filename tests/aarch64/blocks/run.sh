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
# Per seed, the blocks (blocks.s: each case's code the fragment Block.copy or Block.set returns,
# assembled with `as --fatal-warnings`) are linked -pie with the C driver and trampoline and run
# (driver.c: every run of every case against GCC's memcpy and memset in an arena between guard
# pages, with canaries, every register outside the fragment's declared clobbers, NZCV and sp
# preserved, sp aligned); the driver must report exactly the cases, runs and checks this script
# computes from the generator's inventory (blocks.txt), with no failure. The inventory must cover
# the grid exactly (every size and alignment, copy and set, `draws` times each) with every
# combination of kind, form (derived from the size and threshold, as the model derives it) and
# misaligned accesses at least 100 times, the default threshold and the forced forms counted
# apart (default unrolled below 256 and loop from 256, forced loops below 256, forced unrolled
# blocks from 256, 100 each per kind and misaligned setting), and sp bases, one base for both operands and register
# fills among the random cases, and each directed family exactly: every input tuple written out
# below from the families' specifications (sizes, alignments, operands, fills, thresholds, the
# addressing wanted, the operands' placements in the arena, the scratch registers of
# scratch-alias) exactly once; the driver's table must list the inventory's functions in
# order, once each, BLOCKS_NCASES of them, with its values; and check_blocks.py's model of the
# assembled instructions (objdump) must agree with every function: exact source and destination
# footprints, values, accesses aligned for every operand address the alignment allows without
# misaligned ones, declared clobbers exactly those the request's offered registers give by the
# specification, written exactly, neither sp nor NZCV declared (at every size) or written, the
# form the threshold specifies (a loop's one backward cbnz on the offered count, taken once per
# further iteration, each iteration one post-indexed move per operand), each operand's accesses
# (their sizes, encodings, base and offsets: direct or through the address scratch register
# offered for it, as the move list and the addressing forms' ranges specify); and must have seen unaligned
# accesses of every width among the cases that allow them.
#
# Before that, each check is shown to fail: the mutants (mut/: blocks broken one way each) must
# fail the driver's and the model's checks this script expects of each by name, the model given
# the mutants' table too (so each row the driver ran is the intended mutant), every run of each
# accounted for once by a failure or a completion record (the driver's `trace`), those that read
# or write past an end faulting in the block at an address in the guard page beyond that end (a
# misaligned access without misaligned accesses allowed, a loop branching on another register,
# a pair split into two direct stores past the pair's range, a setup through a register the
# caller did not offer (declared clobbered), a loop with no move in it and an `stur` where the
# scaled `str` is specified are the model's alone: they compute the right bytes, and Linux user
# space does not fault on a misaligned access, natively or under QEMU, so both their runs must
# complete with no failure); a run of all but the last case must pass with
# exactly its own counts and fail the full count check; a driver whose sp is off by 8 must fail
# its sp check; an inventory with a grid or a directed case removed, every grid threshold the
# default, or a directed operand moved off its arena end, must fail the coverage check;
# the model must refuse an inventory without its last function, with a loop's threshold raised
# past its size, with a direct access marked as wanting its base set up, with an alignment
# smaller than the accesses' though every sampled address is aligned, with sp or NZCV
# declared clobbered (also by an empty block), and with a clobber list one register short or one too long; and a table
# with a row repeated, the last row dropped, a count one short or a wrong alignment, and a
# mutants' table with a row running another mutant. Natively (LXA_EXEC unset) the driver's
# --sigbus-selftest must see SIGBUS at a load through a misaligned sp (so sp-based blocks would
# fault on a misaligned sp); under QEMU, which never faults on one, it is built (as on every run)
# but not run, the skip is printed, and the driver's explicit sp check stands in for it.
# With LXA_A64_EXTRA_BIN, each directory must provide `as`, `ld` and `objdump` that run, and GCC
# must resolve its `as` and `ld` there (as tests/aarch64/link-oracle.sh checks).
set -uo pipefail
export LC_ALL=C
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
tools="as ld objdump"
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
fi
cc() { gcc ${B[@]+"${B[@]}"} "$@"; }
if [ -n "${LXA_A64_BLOCKS_DIR:-}" ]; then
  # Each tool, on PATH and as GCC resolves it (as tests/aarch64/link-oracle.sh checks), is the
  # directory's, and runs.
  for t in $tools; do
    got=$(command -v "$t") && got=$(cd "$(dirname "$got")" && pwd -P)
    [ "$got" = "$LXA_A64_BLOCKS_DIR" ] || { echo "a64-blocks: $t is $(command -v "$t"), not from $LXA_A64_BLOCKS_DIR"; exit 2; }
    "$LXA_A64_BLOCKS_DIR/$t" --version > /dev/null 2>&1 || { echo "a64-blocks: $LXA_A64_BLOCKS_DIR/$t does not run"; exit 2; }
  done
  for t in as ld; do
    got=$(cc -print-prog-name="$t")
    [ "$got" = "$LXA_A64_BLOCKS_DIR/$t" ] || { echo "a64-blocks: gcc's $t is $got, not $LXA_A64_BLOCKS_DIR/$t"; exit 2; }
  done
fi
lake build a64-blocks-gen >/dev/null || { echo "a64-blocks: build failed"; exit 2; }
gen=$PWD/.lake/build/bin/a64-blocks-gen
dir=tests/aarch64/blocks
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
timeout_s=${LXA_BLOCKS_TIMEOUT:-600}
fail=0
echo "a64-blocks: $mode, seeds ${seeds[*]}"
echo "as: $(command -v as): $(as --version | head -1)"
echo "ld: $(command -v ld): $(ld --version | head -1)"
echo "objdump: $(command -v objdump): $(objdump --version | head -1)"
echo "gcc: $(command -v gcc)${B[*]:+ ${B[*]}}: $(gcc --version | head -1); as for gcc: $(cc -print-prog-name=as); ld for gcc: $(cc -print-prog-name=ld)"
bad() { echo "a64-blocks: FAIL: $*"; fail=1; }
# Every image linked here must be a PIE in the loader's view (tests/aarch64/elf_view.py check:
# no TEXTREL, a stack that is exactly RW).
pieview() { python3 -I tests/aarch64/elf_view.py check "$1" pie; }

cc -fPIE -O2 -Wall -Wextra -Werror -c -o "$tmp/trampoline.o" "$dir/trampoline.S" ||
  { echo "a64-blocks: trampoline.S does not assemble"; exit 1; }

# Assemble DIR/blocks.s, link DIR/blocks_test, disassemble DIR/od.txt.
build() {
  as --fatal-warnings -o "$1/blocks.o" "$1/blocks.s" 2> "$1/as.err" ||
    { echo "as rejects $1/blocks.s:"; head -5 "$1/as.err"; return 1; }
  # blocks.o must carry the printer's stack note (elf_view.py stacknote: one empty .note.GNU-stack, no flags).
  python3 -I tests/aarch64/elf_view.py stacknote "$1/blocks.o" || return 1
  cc -fPIE -O2 -Wall -Wextra -Werror -I"$1" -c -o "$1/driver.o" "$dir/driver.c" &&
    cc -pie -o "$1/blocks_test" "$1/driver.o" "$tmp/trampoline.o" "$1/blocks.o" && pieview "$1/blocks_test" || return 1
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
    # The form the threshold specifies (as check_blocks.py derives it).
    form = n == 0 ? "empty" : n + 0 >= get("thr") + 0 ? "loop" : "unrolled"
    if (tag == "grid") {
      grid[kind " " n " " al]++
      combo[kind " " form " " get("mis")]++
      # The default threshold and the forced forms, counted apart: a generator that always
      # used the default would still give both forms, but no loop below 256 bytes and no
      # unrolled block from 256 up.
      thr = get("thr") + 0
      if (n > 0 && thr == 256) fcombo[kind " " (n < 256 ? "default-unrolled" : "default-loop") " " get("mis")]++
      if (thr != 256 && n < 256 && form == "loop") fcombo[kind " forced-loop-below-256 " get("mis")]++
      if (thr != 256 && n >= 256 && form == "unrolled") fcombo[kind " forced-unrolled-from-256 " get("mis")]++
      if (s[1] == "sp") gsp_src++
      if (d[1] == "sp") gsp_dst++
      if (kind == "copy" && s[1] == d[1]) gsame++
      if (get("fill") ~ /^reg:/) gfreg++
    } else {
      got[tag " " kind " " n " " al " " get("mis") " " get("src") " " get("dst") " " get("fill") " " get("byte") " " get("thr") " " get("low") " " get("want") " " get("srcoff") " " get("dstoff") (tag == "data-equal" ? " " get("data") : "") (tag == "scratch-alias" ? " " get("data") " " get("addr") " " get("count") : "")]++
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
    split("default-unrolled default-loop forced-loop-below-256 forced-unrolled-from-256", fclass, " ")
    for (k in kinds) for (f in fclass) for (m = 0; m < 2; m++)
      if (fcombo[kinds[k] " " fclass[f] " " m] < 100) {
        printf "grid: %d %s %s cases with mis=%d, expected at least 100\n", fcombo[kinds[k] " " fclass[f] " " m], kinds[k], fclass[f], m; err++ }
    if (gsp_src < 100 || gsp_dst < 100 || gsame < 100 || gfreg < 100) {
      printf "grid: %d sp sources, %d sp destinations, %d copies with one base, %d register fills, expected 100 each\n", gsp_src, gsp_dst, gsame, gfreg; err++ }
    directed()
    for (k in pin) if (got[k] != pin[k]) { printf "directed: %d cases %s, expected %d\n", got[k], k, pin[k]; err++ }
    for (k in got) if (!(k in pin)) { printf "directed: %d unexpected cases %s\n", got[k], k; err++ }
    # The directed families: their sizes, written out here.
    want["disp"] = 12 * 24 * 2; want["loop-disp"] = 24 * 3; want["sp"] = 9 * 5 * 4
    want["same-base"] = 4 * 6 * 3 * 2; want["fill-is-base"] = 5 * 12 * 2; want["data-equal"] = 8 * 2
    want["fill"] = 4 * 17; want["aligned"] = 5 * 3 * 2; want["loop-big"] = (2 + 3) * 2
    want["threshold"] = 4; want["scaled"] = 8; want["scratch-alias"] = 8; want["grid"] = 513 * 16 * 2 * draws
    for (t in want) if (tags[t] != want[t]) { printf "family %s: %d cases, expected %d\n", t, tags[t], want[t]; err++ }
    for (t in tags) if (!(t in want)) { printf "unexpected family %s (%d cases)\n", t, tags[t]; err++ }
    exit err > 0
  }
  # The directed cases, written out here from the specifications of the families (A64BlockGen.lean):
  # each input tuple (family, kind, size, alignment, misaligned, operands, fill, threshold, low,
  # addressing wanted; the data registers for data-equal) exactly once.
  # Each tuple ends with the offsets so (a set: 0) and dof: each operand where its family puts
  # it (against an end of the arena for disp, loop-disp, fill-is-base and loop-big, so its guard
  # is next to it); data-equal and scratch-alias add their scratch registers (x).
  function e(tag, kind, n, al, mis, src, dst, fill, byte, thr, low, want, so, dof, x) {
    pin[tag " " kind " " n " " al " " mis " " src " " dst " " fill " " byte " " thr " " low " " want " " so " " dof (x == "" ? "" : " " x)]++ }
  function cp(tag, n, src, dst, thr, so, dof, x) { e(tag, "copy", n, 1, 1, src, dst, "-", 0, thr, 0, "", so, dof, x) }
  function neg(v) { return v == "0" ? v : v == "-9223372036854775808" ? "9223372036854775807" : v ~ /^-/ ? substr(v, 2) : "-" v }
  function directed(   ns, sz, nd, ds, i, j, r, rs, b, nf, fs, sh, al, de, k, t, lo) {
    ns = split("1 2 3 4 7 8 15 16 31 33 255 512", sz, " ")
    nd = split("0 1 7 255 256 504 505 4095 4096 32760 32768 70000 -1 -256 -257 -512 -520 -4095 -4096 -70000 2147483648 -2147483648 1099511627779 -9223372036854775808", ds, " ")
    for (i = 1; i <= ns; i++) for (j = 1; j <= nd; j++) {
      lo = j % 2 ? 0 : 4096 - sz[i]
      cp("disp", sz[i], "x0:" ds[j], "x1:" neg(ds[j]), 513, lo, 2112)
      e("disp", "set", sz[i], 1, 1, "-", "x2:" ds[j], "imm:90", 90, 513, 0, "", 0, lo) }
    for (j = 1; j <= nd; j++) {
      lo = j % 2
      cp("loop-disp", 300, "x3:" ds[j], "x4:" neg(ds[j]), 256, lo ? 0 : 3796, lo ? 3796 : 0)
      e("loop-disp", "set", 273, 1, 1, "-", "x8:" ds[j], "zero", 0, 256, 0, "", 0, lo ? 0 : 3823)
      e("loop-disp", "set", 1000, 1, 1, "-", "x16:" ds[j], "reg:x15", 195, 256, 0, "", 0, lo ? 3096 : 0) }
    ns = split("0 1 7 16 24 129 300 512 1000", sz, " "); nd = split("0 32 -48 4080 70000", ds, " ")
    for (i = 1; i <= ns; i++) for (j = 1; j <= nd; j++) {
      cp("sp", sz[i], "sp:" ds[j], "x1:0", 256, 0, 2048)
      cp("sp", sz[i], "x0:0", "sp:" ds[j], 256, 0, 2048)
      cp("sp", sz[i], "sp:" ds[j], "sp:" (ds[j] + 2048), 256, 0, 2048)
      e("sp", "set", sz[i], 1, 1, "-", "sp:" ds[j], "imm:129", 129, 256, 0, "", 0, 2048) }
    split("x0 x5 x17 x28", rs, " "); ns = split("1 7 24 129 300 512", sz, " "); nd = split("0 -16 4000", ds, " ")
    for (r = 1; r <= 4; r++) for (i = 1; i <= ns; i++) for (j = 1; j <= nd; j++) {
      cp("same-base", sz[i], rs[r] ":" ds[j], rs[r] ":" (ds[j] + 2048), 256, 64, 2112)
      cp("same-base", sz[i], rs[r] ":" ds[j], rs[r] ":" (ds[j] - 2048), 256, 2112, 64) }
    split("x0 x7 x9 x16 x29", rs, " ")
    ns = split("1:513 7:513 24:513 24:0 129:513 129:0 300:513 300:0 512:513 512:0 1000:0 4095:0", sh, " ")
    for (r = 1; r <= 5; r++) for (i = 1; i <= ns; i++) for (b = 0; b <= 255; b += 255) {
      split(sh[i], t, ":"); lo = i % 2 ? 0 : 4096 - t[1]
      e("fill-is-base", "set", t[1], 1, 1, "-", rs[r] ":" sprintf("%d", 268435456 + lo + (b == 255)), "reg:" rs[r], b, t[2], 1, "", 0, lo) }
    ns = split("1:1:1:513 7:1:1:513 15:1:1:513 24:4:0:513 100:4:0:513 300:1:0:0 300:2:0:0 300:4:0:0", de, " ")
    for (i = 1; i <= ns; i++) { split(de[i], t, ":")
      for (k = 0; k < 2; k++) e("data-equal", "copy", t[1], t[2], t[3], "x0:0", "x1:0", "-", 0, t[4], 0, "", 64, 2112, k ? "x3,x3" : "x9,x9") }
    nf = split("imm:0:0 imm:1:1 imm:15:15 imm:51:51 imm:85:85 imm:90:90 imm:127:127 imm:128:128 imm:129:129 imm:165:165 imm:170:170 imm:240:240 imm:254:254 imm:255:255 zero:-:0 reg:x5:150 reg:x5:0", fs, " ")
    ns = split("1 9 37 300", sz, " ")
    for (i = 1; i <= ns; i++) for (j = 1; j <= nf; j++) { split(fs[j], t, ":")
      e("fill", "set", sz[i], 1, 1, "-", "x1:0", t[1] (t[2] == "-" ? "" : ":" t[2]), t[3], 256, 0, "", 0, 2112) }
    split("1 2 4 8 16", al, " "); ns = split("7 33 300", sz, " ")
    for (k = 1; k <= 5; k++) for (i = 1; i <= ns; i++) {
      e("aligned", "copy", sz[i], al[k], 0, "x0:0", "x1:0", "-", 0, 256, 0, "", 64, 2112)
      e("aligned", "set", sz[i], al[k], 0, "-", "x1:0", "imm:165", 165, 256, 0, "", 0, 2112) }
    for (k = 0; k < 2; k++) {
      e("loop-big", "copy", 1024, 8, k, "x0:0", "x1:0", "-", 0, 256, 0, "", 0, 3072)
      e("loop-big", "copy", 2000, 8, k, "x0:0", "x1:0", "-", 0, 256, 0, "", 0, 2096)
      e("loop-big", "set", 2048, 8, k, "-", "x1:0", "imm:60", 60, 256, 0, "", 0, 2048)
      e("loop-big", "set", 4095, 8, k, "-", "x1:0", "imm:60", 60, 256, 0, "", 0, 0)
      e("loop-big", "set", 4096, 8, k, "-", "x1:0", "imm:60", 60, 256, 0, "", 0, 0) }
    # The default threshold (256), on both sides: 255 bytes unrolled, 256 the loop.
    for (i = 255; i <= 256; i++) {
      cp("threshold", i, "x0:0", "x1:0", 256, 64, 2112)
      e("threshold", "set", i, 1, 1, "-", "x1:0", "imm:17", 17, 256, 0, "", 0, 2112) }
    ns = split("2:8190:direct 2:8192:setup 4:16380:direct 4:16384:setup", sz, " ")
    for (i = 1; i <= ns; i++) { split(sz[i], t, ":")
      e("scaled", "copy", t[1], 1, 1, "x0:" t[2], "x1:" t[2], "-", 0, 513, 0, t[3], 64, 2112)
      e("scaled", "set", t[1], 1, 1, "-", "x2:" t[2], "imm:90", 90, 513, 0, t[3], 0, 2112) }
    # Unused scratch registers equal to a base (data, addr, count).
    cp("scratch-alias", 7, "x0:0", "x1:0", 256, 64, 2112, "x9,x0 x11,x12 -")
    cp("scratch-alias", 7, "x0:0", "x1:0", 256, 64, 2112, "x9,x1 x11,x12 -")
    cp("scratch-alias", 24, "x0:0", "x1:0", 256, 64, 2112, "x9,x10 x0,x1 -")
    cp("scratch-alias", 24, "x0:0", "x1:512", 256, 64, 2112, "x9,x10 x0,x12 -")
    cp("scratch-alias", 24, "x0:512", "x1:0", 256, 64, 2112, "x9,x10 x11,x1 -")
    cp("scratch-alias", 24, "x0:0", "x1:0", 256, 64, 2112, "x9,x10 x11,x12 x0")
    e("scratch-alias", "set", 7, 1, 1, "-", "x2:0", "zero", 0, 256, 0, "", 0, 2112, "x2 - -")
    e("scratch-alias", "set", 24, 1, 1, "-", "x2:0", "imm:90", 90, 256, 0, "", 0, 2112, "x9 x2 x2")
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

# The SIGBUS self-test's driver (no cases) is built on every run, with the flags of the real
# one, so a cross run catches a build failure the native run would hit; it runs natively only.
mkdir -p "$tmp/sigbus"
probe_ok=0
cc -fPIE -O2 -Wall -Wextra -Werror -DBLOCKS_PROBE -c -o "$tmp/sigbus/driver.o" "$dir/driver.c" &&
  cc -pie -o "$tmp/sigbus/t" "$tmp/sigbus/driver.o" "$tmp/trampoline.o" && probe_ok=1
[ $probe_ok -eq 0 ] || pieview "$tmp/sigbus/t" || bad "the SIGBUS self-test's driver is not a clean PIE"
if [ -z "${LXA_EXEC:-}" ]; then
  if [ $probe_ok -eq 1 ]; then
    st=0; timeout "$timeout_s" "$tmp/sigbus/t" --sigbus-selftest > "$tmp/sigbus/log" 2>&1 || st=$?
    # It must see SIGBUS, at the load through the misaligned sp.
    if [ $st -eq 0 ] && [ "$(cat "$tmp/sigbus/log")" = "sigbus self-test: ok (a load through a misaligned sp raises SIGBUS, at the load)" ]; then
      cat "$tmp/sigbus/log"
    else
      bad "the SIGBUS self-test (exit $st):"; cat "$tmp/sigbus/log"
    fi
  else
    bad "the SIGBUS self-test does not build"
  fi
else
  [ $probe_ok -eq 1 ] || bad "the SIGBUS self-test does not build"
  echo "a64-blocks: skipped under QEMU (LXA_EXEC set): running the native SIGBUS self-test of a misaligned"\
    "sp (QEMU user mode never faults on one, step 17.0a's probe 3); the driver checks sp's"\
    "alignment at every block's entry explicitly instead"
fi

# The mutants: what the driver (by class) and the model must report for each, by name.
declare -A mrun mmodel
mrun=([drop-store]=memory [extra-store]=memory [widen]=memory [offset]=memory [over-read]=fault
  [under-read]=fault [disp-sign]=memory [value]=memory [clobber]=reg [flags]=nzcv [sp]=sp
  [misalign]="" [skip-loop]=memory [loop-extra]=fault [dead-loop]="" [split-pair]=""
  [wrong-scratch]="" [empty-loop]="" [stur]=""
  [set-drop]=memory [set-over]=fault)
mmodel=([drop-store]=unwritten [extra-store]=write-outside [widen]=write-outside [offset]=twice
  [over-read]=read-outside [under-read]=read-outside [disp-sign]=read-outside [value]=value
  [clobber]=clobbers [flags]=instruction [sp]=sp [misalign]=unaligned [skip-loop]=form
  [loop-extra]=read-outside [dead-loop]=form [split-pair]=addressing [wrong-scratch]=clobbers
  [empty-loop]=form [stur]=addressing [set-drop]=unwritten
  [set-over]=write-outside)
# The guard page each faulting mutant must fault in, at a pc in the block.
declare -A mguard
mguard=([over-read]="the high guard" [under-read]="the low guard" [loop-extra]="the high guard"
  [set-over]="the high guard")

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
  # With completion records (`trace`): every run of every mutant must be accounted for.
  st=0; timeout "$timeout_s" "${ex[@]}" "$out/mut/blocks_test" "$seed" "$(wc -l < "$out/mut/blocks.txt")" trace > "$out/mut/run.log" 2>&1 || st=$?
  [ $st -eq 1 ] || bad "seed $seed: the mutants' driver exited $st, not 1"
  f0=$fail
  # With the mutants' table, so each row the driver ran is shown to be the intended mutant.
  model "$out/mut/model.log" --table "$out/mut/blocks_cases.h" "$out/mut/od.txt" "$out/mut/blocks.txt" &&
    bad "seed $seed: the model passes the mutants"
  grep -q '^MODEL FAIL - ' "$out/mut/model.log" && { bad "seed $seed: the mutants' table or inventory:"; grep '^MODEL FAIL - ' "$out/mut/model.log"; }
  k=0
  while read -r line; do
    fn=${line%% *}; m=${line##*mutant=}
    got=$(classes "$out/mut/run.log" "$k")
    # Each of its two runs either completed (PASS) or failed, not both, not neither.
    runs=$(grep -E "^(PASS case $k run [0-9]+$|FAIL case $k run [0-9]+ )" "$out/mut/run.log" |
      sed -E 's/^(PASS|FAIL) case [0-9]+ run ([0-9]+).*/\1 \2/' | sort -u | tr '\n' ' ')
    if [ -z "${mrun[$m]}" ]; then
      # Only the model can catch it: both runs must complete, with no failure.
      [ -z "$got" ] && [ "$runs" = "PASS 0 PASS 1 " ] ||
        bad "seed $seed: mutant $m, which the driver cannot see, did not complete both runs cleanly ($runs; $got)"
    else
      [ "$(echo "$runs" | grep -oE '[01] ' | sort -u | tr -d '\n')" = "0 1 " ] &&
        [ "$(echo "$runs" | grep -oE '[01] ' | wc -l)" -eq 2 ] ||
        bad "seed $seed: mutant $m's runs are not each accounted for once ($runs)"
      [[ " $got " == *" ${mrun[$m]} "* ]] || bad "seed $seed: mutant $m: the driver reports [${got}], expected ${mrun[$m]}"
    fi
    if [ "${mrun[$m]}" = fault ]; then
      # Every fault of the mutant (one per run) in the block, at an address in its guard page.
      nf=$(grep -cE "^FAIL case $k run [0-9]+ \[fault\]" "$out/mut/run.log")
      ng=$(grep -cE "^FAIL case $k run [0-9]+ \[fault\] .* in the block \(pc \+(0|0x[0-9a-f]+)\), address 0x[0-9a-f]+ in ${mguard[$m]} " "$out/mut/run.log")
      { [ "$nf" -ge 1 ] && [ "$nf" = "$ng" ]; } ||
        { bad "seed $seed: mutant $m: $ng of its $nf faults in the block and in ${mguard[$m]}:"
          grep -m 4 -E "^FAIL case $k run [0-9]+ \[fault\]" "$out/mut/run.log"; }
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
  head -n "$last" "$inv" > "$out/inv-head.txt"
  short=$(expect "$out/inv-head.txt")
  # The run of all but the last case passes, with its own counts, and fails the full counts.
  { [ $st -eq 0 ] && report_ok "$out/short.log" "$short" && [ "$short" != "$want" ]; } ||
    bad "seed $seed: a run of $last cases (exit $st) does not report exactly \"blocks: $short, 0 failures\""
  report_ok "$out/short.log" "$want" && bad "seed $seed: a run of $last cases passes the count check"
  st=0; timeout "$timeout_s" "${ex[@]}" "$out/blocks_test" "$seed" "$ncases" sp > "$out/badsp.log" 2>&1 || st=$?
  { [ $st -eq 1 ] && grep -q '^FAIL case [0-9]* run [0-9]* \[spcall\]' "$out/badsp.log"; } ||
    bad "seed $seed: a driver with sp off by 8 passes its sp check (exit $st)"
  g=$(grep -n -m 1 ' tag=grid ' "$inv" | cut -d: -f1); d=$(grep -n -m 1 ' tag=sp ' "$inv" | cut -d: -f1)
  for l in "$g" "$d"; do
    sed "${l}d" "$inv" > "$out/shrunk.txt"
    coverage "$out/shrunk.txt" "$draws" > /dev/null && bad "seed $seed: an inventory without line $l passes the coverage check"
  done
  # Every grid case at the default threshold (no forced form).
  sed -E '/ tag=grid /s/ thr=[0-9]+ / thr=256 /' "$inv" > "$out/default.txt"
  coverage "$out/default.txt" "$draws" > /dev/null && bad "seed $seed: an inventory without forced forms passes the coverage check"
  # A loop-disp copy whose source is moved off the arena's end into its middle.
  sed -E '0,/ tag=loop-disp kind=copy /s/( tag=loop-disp kind=copy .* srcoff=)[0-9]+ /\11000 /' "$inv" > "$out/moved.txt"
  cmp -s "$inv" "$out/moved.txt" && bad "seed $seed: no loop-disp copy to move"
  coverage "$out/moved.txt" "$draws" > /dev/null && bad "seed $seed: an inventory with a directed operand moved passes the coverage check"
  sed '$d' "$inv" > "$out/inv-short.txt"
  # A loop whose threshold is raised past its size (so unrolled is expected), and a direct
  # scaled access marked as wanting its base set up.
  lf=$(grep -m 1 ' tag=threshold kind=copy n=256 ' "$inv" | cut -d' ' -f1)
  sed "/^$lf /s/ thr=256 / thr=257 /" "$inv" > "$out/inv-form.txt"
  wf=$(grep -m 1 ' tag=scaled .* want=direct$' "$inv" | cut -d' ' -f1)
  sed "/^$wf /s/ want=direct$/ want=setup/" "$inv" > "$out/inv-want.txt"
  # An aligned-only copy at alignment 8, its 8-byte accesses at 8-aligned addresses, marked as
  # only 4-byte aligned: an operand at 4 modulo 8 would make them unaligned.
  af=$(grep -m 1 ' tag=aligned kind=copy n=33 align=8 mis=0 ' "$inv" | cut -d' ' -f1)
  sed "/^$af /s/ align=8 / align=4 /" "$inv" > "$out/inv-align.txt"
  sed "/^$lf /s/ clsp=0 / clsp=1 /" "$inv" > "$out/inv-clsp.txt"
  sed "/^$lf /s/ clnzcv=0 / clnzcv=1 /" "$inv" > "$out/inv-clnzcv.txt"
  # An empty block (n = 0, only `ret`) declaring sp and NZCV clobbered.
  ef=$(grep -m 1 ' kind=copy n=0 ' "$inv" | cut -d' ' -f1)
  sed -E "/^$ef /s/ clsp=0 clnzcv=0 / clsp=1 clnzcv=1 /" "$inv" > "$out/inv-empty.txt"
  cf=$(grep -m 1 -E ' clob=x[0-9]+,' "$inv" | cut -d' ' -f1)
  sed -E "/^$cf /s/ clob=(x[0-9]+),/ clob=/" "$inv" > "$out/inv-clob-short.txt"
  sed -E "/^$cf /s/ clob=/ clob=x29,/" "$inv" > "$out/inv-clob-long.txt"
  grep -q "^$cf .*clob=.*x29" "$inv" && sed -E "/^$cf /s/ clob=/ clob=x30,/" "$inv" > "$out/inv-clob-long.txt"
  for t in "short inventory $(tail -n 1 "$inv" | cut -d' ' -f1)" "form form $lf" "want addressing $wf" "align unaligned $af" \
      "clsp clobbers $lf" "clnzcv clobbers $lf" "empty clobbers $ef" "clob-short clobbers $cf" "clob-long clobbers $cf"; do
    set -- $t; f=$1; cls=$2; fn=$3
    model "$out/m-$f.log" --only "$fn" "$out/od.txt" "$out/inv-$f.txt"
    [[ " $(classes "$out/m-$f.log" "$fn") $(classes "$out/m-$f.log" -) " == *" $cls "* ]] ||
      bad "seed $seed: the model does not refuse the inventory with $f ($cls of $fn)"
  done
  # Tables the driver would run wrongly: a row repeated in place of the next, the last row
  # dropped, a count one short, a row with another alignment.
  h=$out/blocks_cases.h
  r1=$(grep -n -m 1 '^  {blk' "$h" | cut -d: -f1)
  sed "$((r1 + 1))d" "$h" | sed "${r1}p" > "$out/t-dup.h"
  rl=$(grep -n '^  {blk' "$h" | tail -n 1 | cut -d: -f1)
  sed "${rl}d" "$h" > "$out/t-drop.h"
  sed -E "s/^#define BLOCKS_NCASES [0-9]+$/#define BLOCKS_NCASES $last/" "$h" > "$out/t-count.h"
  sed -E "${r1}s/^(  \{blk0, [0-9]+, [0-9]+, )[0-9]+,/\117,/" "$h" > "$out/t-align.h"
  f1=$(head -n 1 "$inv" | cut -d' ' -f1)
  for t in dup drop count align; do
    model "$out/t-$t.log" --only "$f1" --table "$out/t-$t.h" "$out/od.txt" "$inv"
    [[ " $(classes "$out/t-$t.log" -) $(classes "$out/t-$t.log" "$f1") " == *" table "* ]] ||
      bad "seed $seed: the model accepts a table with $t"
  done
  # The mutants' table with one row's function replaced by the next mutant's (both rows then
  # run, and fail, the same block).
  sed -E 's/^  \{mut2, /  {mut1, /' "$out/mut/blocks_cases.h" > "$out/t-mswap.h"
  model "$out/t-mswap.log" --only mut0 --table "$out/t-mswap.h" "$out/mut/od.txt" "$out/mut/blocks.txt"
  [[ " $(classes "$out/t-mswap.log" -) " == *" table "* ]] ||
    bad "seed $seed: the model accepts a mutants' table with a row running another mutant"
done
[ $fail -eq 0 ] && echo "a64-blocks: ok"
exit $fail
