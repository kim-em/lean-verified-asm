#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 TLS harness (milestone 20, step 20.12; PLAN.md, *Testing*, "TLS"; generator
# tests/A64TlsGen.lean), the AArch64 counterpart of tests/tls/run.sh:
#   tests/aarch64/tls/run.sh [REPEAT]                                             (arm64)
#   PATH=$CROSS/wrap:$CROSS/bin:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/tls/run.sh
# Follows docs/AARCH64-TOOLCHAIN.md: the AArch64 `gcc`, `as`, `ld`, `objdump` and `readelf`
# under their native names, every AArch64 program run under `${LXA_EXEC:-}`, bounded by
# `timeout ${LXA_TLS_TIMEOUT:-300}` (seconds). Further AArch64 binutils can be given in
# LXA_A64_EXTRA_BIN (directories of tools under their native names, separated by spaces): the
# harness then runs once more with each, first on PATH and given to `gcc -B`; gcc must resolve
# `as` and `ld` to that directory (`-print-prog-name`). Every command that builds the harness runs
# traced (`gcc -v -Wa,-v`, `-Wl,-v`): the as and ld it ran must have the version of the ones on
# PATH (the ones the run reports), and with extra binutils be the directory's, by path.
#
# a64-tls-gen writes four programs of accessors, every access by `Tls.address` and checked by
# `check` (nonPic, pie, pic with iePic, pic), and their inventory (acc.txt), which must be
# exactly the one written out below: every accessor's symbol, model, destination and scratch
# registers, and the clobbers derived here from the model, every field of Clobbers (the
# registers, then sp, NZCV, the exclusive monitor and the UNKNOWN bytes, each 0 or 1:
# local-exec dst; initial-exec dst and tmp; the descriptor x0, x1, x30, dst, NZCV, the monitor
# and the UNKNOWN bytes, tlsDescClobbers). The objects' (`as --fatal-warnings`) TLS
# records (elf_view.py tls: every TLS section, symbol and relocation, and the words of each
# function one lies in, each with every field) must be exactly check_tls.py's OBJ_TLS, each
# accessor's words (its model's, with those registers) and its relocations at its words against
# its own symbol (check_tls.py obj).
# They are linked, with the driver (driver.c, trampoline.S) and
# libtls.so (which defines lx_libtls; the driver defines lx_counter), into:
#   nonpic   gen_nonpic.o in a -no-pie executable;        pie     gen_pie.o in a PIE;
#   ie-lib   libie.so (gen_ie.o) linked by a PIE;         ie-exe  gen_ie.o in a PIE;
#   dyn-lib  libdyn.so (gen_dyn.o) linked by a PIE (static TLS);
#   dyn-dlopen libdyn.so dlopen'ed by a PIE (dynamic TLS: its 1 MiB .tbss);
#   dyn-now-lib, dyn-now-dlopen  the same with libdynnow.so, linked -z now;
#   dyn-exe, dyn-nopie  gen_dyn.o in a PIE and in a -no-pie executable;
# gen_*.o first, so that its .tdata starts the TLS segment. Every library and executable is
# linked -z text (no TEXTREL may appear), the libraries and executables -z lazy but for
# libdynnow.so. Each linked accessor must hold the words GNU ld must leave (check_tls.py link):
# local-exec with the symbol's TPREL, computed here from PT_TLS and the symbol table; the
# relaxations to local-exec and initial-exec in executables (initial-exec kept for lx_libtls,
# the descriptor relaxed to initial-exec for it); in the libraries initial-exec and the
# descriptor kept, each against the one GOT slot or descriptor whose dynamic relocation
# identifies its symbol (by dynamic symbol, or by symbol index 0 and its TLS offset for the
# local and hidden ones), and no other TLS dynamic relocation. The note's lower bound
# (`AArch64Asm.notes`, notes.txt) must be the specification's, computed from gen_PROG.o itself
# (max(16, the section's alignment) + the symbol's offset in it + the addend), must not exceed
# any linked local-exec TPREL, must equal it for the .tdata symbols, and must be flagged out of
# range exactly when the computed bound is 2^24 or more (check_tls.py notes).
# Every object assembled from the printer's output must carry the printer's own stack note, one
# empty .note.GNU-stack with no flags (elf_view.py stacknote), whatever a link's other inputs give.
# Every output must be its kind in the loader's view (tests/aarch64/elf_view.py check: the
# libraries shared, the -no-pie drivers dynamic executables, the others PIEs; none with
# TEXTREL), and its loader relocation tables the sections whose dump check_tls.py reads (rels,
# before the linked words; check_tls.py also compares its TLS rows with the loader's).
#
# Lazy and eager binding: libdyn.so must have DT_TLSDESC_PLT and DT_TLSDESC_GOT (the lazy
# descriptor tags) and not be bound at load time, libdynnow.so neither tag and be bound at load
# time (DT_BIND_NOW, DF_BIND_NOW or DF_1_NOW, read through PT_DYNAMIC). Every executable runs
# with LD_BIND_NOW unset and set: glibc (2.39 to 2.43, step 20.0) resolves TLS descriptors at load
# time either way, so no lazy descriptor resolution is reachable and none is claimed tested.
# DF_STATIC_TLS is not expected (GNU ld on AArch64 never sets it, step 20.0) and only reported.
# Every run has GLIBC_TUNABLES's glibc.rtld.optional_static_tls pinned to 512 (glibc's default),
# overriding an inherited value: with a surplus above the 1 MiB block, the dlopen'ed library
# would get static TLS, and the slow path these runs require would not run.
#
# The driver checks, for every accessor, in the main thread and two more at once: the address
# against C's, every register outside the declared clobbers, NZCV unless declared, sp,
# TPIDR_EL0, q0-q31, the stack written below sp (none for the static models; for the descriptor
# at most its 16-byte frame record plus the documented allowance, 4096 bytes: each call runs on a
# test stack whose writable part is exactly that, above a 16 MiB guard, so any deeper write
# faults and fails `stack`), the value in each
# thread, distinct instances (their addresses kept as integers while each thread is alive), and
# in the main thread that the object defining each accessor (dladdr) is the case's own (`main`,
# or its library); and must report exactly the number of checks this script computes from its
# own inventory. A startup library must be a DT_NEEDED of its executable (linked after
# --no-as-needed: the driver reaches it only by dlsym, and Ubuntu's GCC defaults to --as-needed),
# and a dlopen'ed one not. Every executable listed below must be built and pass all its
# runs (2 per repeat). The deepest descriptor stack write of each executable is reported, and in
# every dlopen'ed (dynamic TLS) run, each repeat and binding, must exceed the frame record (the
# resolver's slow path ran, so the stack check measured something).
#
# Negative controls, each after its pristine twin has run and passed on the same inputs, each
# exiting 1 with its own diagnostics, at the accessor named: dyn-now-lib linked against
# libdyn.so, and dyn-now-lib with a lazy copy of libdyn.so named libdynnow.so first on its run
# path, must each fail exactly every accessor's `provider` (the driver checks the provider by
# file identity, not by name); the allowance at 0 (dyn-dlopen) must fail only `stack`; an
# accessor's declared clobbers without a register it writes (x1 of a descriptor, dyn-dlopen; tmp
# of an initial-exec one, ie-lib) only `regs`, at that accessor; ie-exe with an initial-exec
# accessor returning through its tmp, x30 cleared, only `lr`, there; dyn's last accessor claimed for
# another symbol only `addr` and `value`, all at that accessor; a driver without its last
# accessor must exit 0 and pass the run check (runok) with the shortened inventory's count, and
# fail it with the full one's; check_tls.py with the thread-pointer offsets moved by 16 must fail every
# TPREL word of nonpic, and only those; the obj check of gen_dyn.s with a changed register in its
# last accessor must fail at its words' record, and with each of six changes to its TLS records
# (the last accessor's relocations to another name, lx_own_hid local, lx_big's .size 8, its
# storage one byte short, its .tbss made file-backed, lx_libtls imported weak) with exactly
# those records missing and extra; the note's exactness must fail for every .tdata
# accessor, and only for those, when the driver comes first in the link; nonpic's lx_big bounds
# all 16 lower in a copy of the note's bounds must fail exactly those rows, and (with the addend
# cases) its lx_big+4096 bound set to 16 once, or flagged out of range once; libdyn.so with
# DT_RELACOUNT one more than its leading relative rows must fail rels once, at DT_RELACOUNT, and
# one less (a shorter valid prefix) must pass it; libdyn.so with
# DT_PLTRELSZ one row shorter must fail the linked words once, at the loader's rows; and a
# passing run's
# log with a failure line inserted before its summary must be refused (a run passes only with no
# failure line anywhere in its log); and a store just past the allowance, and one 80 KiB below
# sp, must each be the guard's one stack failure, after a store at the deepest allowed bytes
# runs. The drivers, like libdyn.so, must not be bound at load time.
#
# The addend cases (A64TlsGen.addendRows: local-exec to lx_big plus an addend, by
# `Emit.localExecSeq`) run by default; LXA_TLS_ADDENDS=0 leaves them out, in the generator and
# in the inventory.
set -uo pipefail
export LC_ALL=C
addends=${LXA_TLS_ADDENDS:-1}
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
tools="as ld"
if [ -n "${LXA_A64_EXTRA_BIN:-}" ] && [ -z "${LXA_A64_TLS_INNER:-}" ]; then
  abs=""
  for d in $LXA_A64_EXTRA_BIN; do
    a=$(cd "$d" 2>/dev/null && pwd -P) || { echo "a64-tls: LXA_A64_EXTRA_BIN: no directory $d"; exit 2; }
    for t in $tools readelf objdump; do
      [ -x "$a/$t" ] || { echo "a64-tls: LXA_A64_EXTRA_BIN: no executable $a/$t"; exit 2; }
    done
    abs="$abs $a"
  done
  st=0
  LXA_A64_TLS_INNER=1 "$self" "$@" || st=$?
  for d in $abs; do
    s=0; LXA_A64_TLS_INNER=1 LXA_A64_TLS_DIR="$d" PATH="$d:$PATH" "$self" "$@" || s=$?
    [ $s -gt $st ] && st=$s
  done
  exit $st
fi
cd "$(dirname "$0")/../../.."
root=$PWD
dir=$root/tests/aarch64/tls
view=$root/tests/aarch64/elf_view.py
# REPEAT, decimal (a leading zero too: 010 is ten), at least 1; used as normalized here for the
# runs and their count alike.
repeat=${1:-1}
[[ $repeat =~ ^[0-9]+$ ]] && repeat=$((10#$repeat)) && [ "$repeat" -ge 1 ] ||
  { echo "a64-tls: REPEAT must be a decimal count of at least 1, not '${1:-}'"; exit 2; }
read -r -a ex <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "a64-tls: on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)"
  exit 2
fi
B=()
if [ -n "${LXA_A64_TLS_DIR:-}" ]; then
  B=("-B$LXA_A64_TLS_DIR/")
  for t in $tools readelf objdump; do
    got=$(command -v "$t") && got=$(cd "$(dirname "$got")" && pwd -P)
    [ "$got" = "$LXA_A64_TLS_DIR" ] || { echo "a64-tls: $t is $(command -v "$t"), not from $LXA_A64_TLS_DIR"; exit 2; }
  done
fi
cc() { gcc ${B[@]+"${B[@]}"} "$@"; }
for t in $tools; do
  p=$(cc -print-prog-name=$t)
  [ -n "$("$p" --version 2>/dev/null)" ] || { echo "a64-tls: gcc's $t ($p) does not run"; exit 2; }
  [ -z "${LXA_A64_TLS_DIR:-}" ] || [ "$p" = "$LXA_A64_TLS_DIR/$t" ] ||
    { echo "a64-tls: gcc -B$LXA_A64_TLS_DIR/ uses $p for $t"; exit 2; }
done
as --version 2>/dev/null | grep -q aarch64 ||
  { echo "a64-tls: 'as' ($(command -v as)) is not an AArch64 assembler"; exit 2; }
lake build a64-tls-gen >/dev/null || { echo "a64-tls: build failed"; exit 2; }
tmp=$(mktemp -d) && [ -d "$tmp" ] || { echo "a64-tls: mktemp -d failed"; exit 2; }
trap 'rm -rf "$tmp"' EXIT
timeout_s=${LXA_TLS_TIMEOUT:-300}
fail=0
bad() { echo "a64-tls: FAIL: $*"; fail=1; }
echo "a64-tls: $(ld --version | head -1) ($(command -v ld)), gcc $(gcc -dumpversion)${B[0]:+ ${B[0]}}, addend cases $([ "$addends" = 1 ] && echo on || echo off)"

# Every command that builds the harness runs traced (as in tests/aarch64/builtins/run.sh): its
# trace must show exactly one as or ld, of the version of the one on PATH (the one this run
# reports; gcc may run its own copy of it), and with extra binutils the directory's own, by path.
# traced TOOLS LOG CMD...
D=${LXA_A64_TLS_DIR:-}
Ta=(-v -Wa,-v); Tl=(-v -Wl,-v); Av=(-v)
declare -A tref tver
tref=([as]="$(as -v -o "$tmp/null.o" /dev/null 2>&1 | head -1)" [ld]="$(ld -v | head -1)")
tver=([as]='^GNU assembler version' [ld]='^GNU ld')
traced() {
  local tools=$1 log=$2 t ran ver; shift 2
  "$@" > "$log" 2>&1 || return 1
  for t in $tools; do
    # The tool itself run directly (`as ...`): the one on PATH; otherwise the one in gcc's trace.
    if [ "$1" = "$t" ]; then ran=$(command -v "$t") && ran=$(cd "$(dirname "$ran")" && pwd -P)/$t
    else ran=$(awk -v t="$t" '$1 ~ ("(^|/)" t "$") { print $1 }' "$log" | sort -u); fi
    ver=$(grep -E "${tver[$t]}" "$log" | sort -u)
    [ -n "$ran" ] && [ "$(wc -l <<< "$ran")" -eq 1 ] && [ "$ver" = "${tref[$t]}" ] &&
      { [ -z "$D" ] || [ "$(cd "$(dirname "$ran")" && pwd -P)/$t" = "$D/$t" ]; } ||
      { echo "a64-tls: '$*' runs $t '${ran:-none}' ($ver), not ${D:+$D/$t, }${tref[$t]}"; exit 2; }
  done
}

gen_args=("$tmp"); [ "$addends" = 1 ] && gen_args+=(addends)
.lake/build/bin/a64-tls-gen "${gen_args[@]}" || bad "a64-tls-gen (above)"
cd "$tmp" || exit 2

# The inventory, written out: per row, the accessor, its symbol and its registers (dst, tmp);
# the model of each symbol in each program; the clobbers from the model.
cat > rows.txt <<'ROWS'
lx_own_a lx_own 0 1
lx_own_b lx_own 9 10
lx_own_loc_a lx_own_loc 17 16
lx_own_loc_b lx_own_loc 1 0
lx_own_hid_a lx_own_hid 14 15
lx_own_hid_b lx_own_hid 5 11
lx_big_a lx_big 13 3
lx_big_b lx_big 12 0
lx_counter_a lx_counter 2 7
lx_counter_b lx_counter 16 17
lx_libtls_a lx_libtls 6 2
lx_libtls_b lx_libtls 8 4
ROWS
# The addend cases: local-exec in nonpic and pie only.
cat > addend-rows.txt <<'ROWS'
lx_big_p8 lx_big+8 0 1
lx_big_p4096 lx_big+4096 9 10
lx_big_pfff8 lx_big+65528 17 16
lx_big_pfffff8 lx_big+1048568 1 0
ROWS
awk -v addends="$addends" '
  function model(p, s) {
    if (p == "ie") return "IE"
    if (p == "dyn") return "GD"
    return (s == "lx_counter" || s == "lx_libtls") ? "IE" : "LE" }
  function line(p, f, s, m, d, t,   c) {
    if (m == "LE") c = d " 0 0 0 0"
    else if (m == "IE") c = (d < t ? d "," t : t "," d) " 0 0 0 0"
    else { c = "0,1"; if (d > 1) c = c "," d; c = c ",30 0 1 1 1" }
    print p, f, s, m, d, t, c }
  FILENAME == "rows.txt" { f[++n] = $1; s[n] = $2; d[n] = $3; t[n] = $4; next }
  { af[++na] = $1; as[na] = $2; ad[na] = $3; at[na] = $4 }
  END {
    split("nonpic pie ie dyn", P, " ")
    for (k = 1; k <= 4; k++) {
      for (i = 1; i <= n; i++) line(P[k], f[i], s[i], model(P[k], s[i]), d[i], t[i])
      if (addends == 1 && k <= 2) for (i = 1; i <= na; i++) line(P[k], af[i], as[i], "LE", ad[i], at[i])
    } }' rows.txt addend-rows.txt > expected-acc.txt
if ! diff expected-acc.txt acc.txt > acc.diff; then
  bad "the inventory is not the expected one:"; head -20 acc.diff
fi

# acc.h for program $1 from inventory $2 (the driver's table): the clobbers as a mask, the
# symbol's initial value and whether C can find its address, and whether it is the second
# accessor of its symbol.
acch() {
  awk -v p="$1" '$1 == p {
    n = split($7, x, ","); m = 0; for (i = 1; i <= n; i++) m += 2 ^ x[i]
    base = $3; sub(/\+.*/, "", base)
    init = (base == "lx_own") ? 4369 : (base == "lx_own_loc") ? 8738 : (base == "lx_own_hid") ? 13107 : \
      (base == "lx_counter") ? 5 : (base == "lx_libtls") ? 7 : 0
    w = (base != "lx_own_loc" && base != "lx_own_hid")
    printf "ACC(\"%s\", \"%s\", %d, %.0fUL, %d, %d, %d, %d, %d)\n", $2, $3, $5, m, $9, $4 == "GD", init, w, ($2 ~ /_b$/) }' "$2"
}
# The checks driver.c must report for program $1 by inventory $2: per accessor and thread, regs,
# sp, tpidr, simd, stack and value, nzcv unless declared, lr unless x30 is declared, addr where C finds the address, same for
# a second accessor; in the main thread, provider; then distinct and kept.
expect() {
  awk -v p="$1" '$1 == p {
    base = $3; sub(/\+.*/, "", base)
    c = 6 + ($9 == 0) + (base != "lx_own_loc" && base != "lx_own_hid") + ($2 ~ /_b$/) + (("," $7 ",") !~ /,30,/)
    n += 3 * c + 3 }
    END { print n + 0 }' "$2"
}

# The objects, and their words and relocations.
for p in nonpic pie ie dyn; do
  traced as "gen_$p.as" as ${Av[@]+"${Av[@]}"} --fatal-warnings -o "gen_$p.o" "gen_$p.s" ||
    { bad "as rejects gen_$p.s"; head -5 "gen_$p.as"; continue; }
  # The printer's own stack note (elf_view.py stacknote): one empty .note.GNU-stack with no
  # flags, which a link's other inputs could otherwise make up for.
  python3 -I "$view" stacknote "gen_$p.o" || fail=1
  python3 -I "$dir/check_tls.py" obj "$p" "gen_$p.o" expected-acc.txt || fail=1
done
printf '__thread long lx_libtls = 7;\n' > libtls.c
traced "as ld" libtls.log cc ${Ta[@]+"${Ta[@]}"} ${Tl[@]+"${Tl[@]}"} -O1 -fPIC -shared -Wl,-z,text -o libtls.so libtls.c ||
  { bad "building libtls.so failed"; head -5 libtls.log; }
traced as tramp.log cc ${Ta[@]+"${Ta[@]}"} -c -o trampoline.o "$dir/trampoline.S" ||
  { bad "trampoline.S does not assemble"; head -5 tramp.log; }
lib() { # name obj z
  traced ld "$1.log" cc ${Tl[@]+"${Tl[@]}"} -shared -Wl,-z,text -Wl,-z,"$3" -Wl,-soname,"$1" -o "$1" "$2" -L. -Wl,--no-as-needed -ltls ||
    { bad "linking $1 failed"; head -5 "$1.log"; }
}
lib libie.so gen_ie.o lazy
lib libdyn.so gen_dyn.o lazy
lib libdynnow.so gen_dyn.o now
cflags=(-O1 -Wall -Werror -pthread -Wl,-z,text -Wl,--export-dynamic)
libs=(-L. -Wl,--no-as-needed -ltls -ldl -Wl,-rpath,"$tmp")
# The executables: NAME, its program, the object that must define its accessors at run time
# (`main`, or the library: the driver checks it, by dladdr, and a startup library must be a
# DT_NEEDED of the executable, a dlopen'ed one not), the objects linked first, and its link
# flags. The libraries come after `--no-as-needed`, since the driver reaches them only by dlsym
# (Ubuntu's GCC links `--as-needed` by default, which would drop them).
declare -A eprog eprov eobjs eflags
exe() { local n=$1; eprog[$n]=$2; eprov[$n]=$3; eobjs[$n]=$4; shift 4; eflags[$n]="$*"; }
exe nonpic nonpic main gen_nonpic.o -fno-pie -no-pie
exe pie pie main gen_pie.o -fPIE -pie
exe ie-lib ie libie.so "" -fPIE -pie -Wl,--no-as-needed -lie
exe ie-exe ie main gen_ie.o -fPIE -pie
exe dyn-lib dyn libdyn.so "" -fPIE -pie -Wl,--no-as-needed -ldyn
exe dyn-dlopen dyn libdyn.so "" -fPIE -pie -DLX_DLOPEN=\"libdyn.so\"
exe dyn-now-lib dyn libdynnow.so "" -fPIE -pie -Wl,--no-as-needed -ldynnow
exe dyn-now-dlopen dyn libdynnow.so "" -fPIE -pie -DLX_DLOPEN=\"libdynnow.so\"
exe dyn-exe dyn main gen_dyn.o -fPIE -pie
exe dyn-nopie dyn main gen_dyn.o -fno-pie -no-pie
# The note's twin: nonpic with the driver's objects first (lx_counter's .tdata then starts the
# segment).
exe nonpic-late nonpic main "" -fno-pie -no-pie gen_nonpic.o
# build NAME [INV [OUT [FLAG...]]]: the driver of NAME with acc.h of its program from the
# inventory INV (default the generator's acc.txt), into OUT (default NAME), its objects first,
# linked with the FLAGs, each one argument (a path in one may hold spaces; default NAME's, split
# at spaces: the table's flags hold no paths). The driver's provider is a path, which it checks
# by file identity: the executable OUT/main itself, or NAME's library as built here. Every
# OUT/main, the controls' included, must be its kind in the loader's view (a dynamic executable
# with -no-pie, a PIE otherwise: no TEXTREL, a stack exactly RW), unless bview is 0 (the stack
# control's, which checks its own); the executables that run get their full rules below.
bview=1
build() {
  local n=$1 inv=${2:-acc.txt} o=${3:-$1} fl prov
  if [ $# -gt 3 ]; then fl=("${@:4}"); else read -r -a fl <<< "${eflags[$n]}"; fi
  if [ "${eprov[$n]}" = main ]; then prov=$tmp/$o/main; else prov=$tmp/${eprov[$n]}; fi
  mkdir -p "$o"; acch "${eprog[$n]}" "$inv" > "$o/acc.h"
  traced "as ld" "$o/build.log" cc ${Ta[@]+"${Ta[@]}"} ${Tl[@]+"${Tl[@]}"} "${cflags[@]}" -I"$o" -o "$o/main" \
    -DLX_PROVIDER=\""$prov"\" ${eobjs[$n]} "$dir/driver.c" trampoline.o -Wl,-z,lazy "${fl[@]}" "${libs[@]}" ||
    { bad "building $o failed"; grep -iE 'error|undefined|warning' "$o/build.log" | head -5; return; }
  local k=pie; case " ${fl[*]} " in *" -no-pie "*) k=exec ;; esac
  [ "$bview" = 0 ] || python3 -I "$view" check "$o/main" $k > "$o/main.kind" 2>&1 ||
    { bad "$o/main, as $k:"; cat "$o/main.kind"; }
}
for e in "${!eprog[@]}"; do build "$e"; done
# The executables that run, written out: the table above must define exactly these and the
# note's twin, and each must be built (a missing one fails, and so does the run count below).
execs=(nonpic pie ie-lib ie-exe dyn-lib dyn-dlopen dyn-now-lib dyn-now-dlopen dyn-exe dyn-nopie)
[ "$(printf '%s\n' "${!eprog[@]}" | sort | tr '\n' ' ')" = "$(printf '%s\n' "${execs[@]}" nonpic-late | sort | tr '\n' ' ')" ] ||
  bad "the executables built are '${!eprog[*]}', not ${execs[*]} nonpic-late"
for e in "${execs[@]}" nonpic-late; do [ -x "$e/main" ] || bad "no executable $e"; done
# The startup libraries are DT_NEEDED, each by its own executable; no dlopen'ed one is.
for e in "${execs[@]}"; do
  [ -x "$e/main" ] || continue
  need=$(python3 -I "$view" show "$e/main" | sed -n 's/^needed //p' | tr ' ' '\n' | grep -E '^lib(ie|dyn|dynnow)\.so$' | tr '\n' ' ')
  case $e in *-lib) want="${eprov[$e]} " ;; *) want="" ;; esac
  [ "$need" = "$want" ] || bad "$e needs the harness libraries '$need', expected '$want'"
done

# Every output's kind in the loader's view (tests/aarch64/elf_view.py: a shared library, a
# dynamic executable or a PIE; no TEXTREL in any, and one PT_GNU_STACK, exactly RW), its relocation tables (rels: the loader's
# tables exactly the relocation sections whose dump check_tls.py reads, DT_RELAENT and
# DT_RELACOUNT's prefix as the loader applies them), checked before the linked words below, and its
# binding. libie.so, libdyn.so and libdynnow.so need exactly libtls.so, which defines their
# import lx_libtls, then libc.so.6 (DT_NEEDED, in order: every driver loads libtls.so itself,
# so no run would show it missing). libie.so and libdyn.so are
# -z lazy, and libdyn.so has the lazy descriptor tags DT_TLSDESC_PLT and DT_TLSDESC_GOT;
# libdynnow.so is bound at load time and has neither. The drivers are linked -z lazy (after the
# compiler's defaults: Ubuntu's GCC links -z now), so that a run without LD_BIND_NOW binds
# lazily: none may be bound at load time (DT_BIND_NOW, DF_BIND_NOW or DF_1_NOW).
for f in libtls.so libie.so libdyn.so libdynnow.so "${execs[@]/%//main}" nonpic-late/main; do
  [ -f "$f" ] || continue
  case $f in
    libtls.so) k=(shared rels) ;;
    libie.so) k=(shared rels lazy needed=libtls.so,libc.so.6) ;;
    libdyn.so) k=(shared rels lazy has=TLSDESC_PLT has=TLSDESC_GOT needed=libtls.so,libc.so.6) ;;
    libdynnow.so) k=(shared rels now lacks=TLSDESC_PLT lacks=TLSDESC_GOT needed=libtls.so,libc.so.6) ;;
    nonpic/*|nonpic-late/*|dyn-nopie/*) k=(exec rels lazy) ;;
    *) k=(pie rels lazy) ;;
  esac
  python3 -I "$view" check "$f" "${k[@]}" > "$f.view" 2>&1 || { bad "$f, as ${k[*]}:"; cat "$f.view"; }
done
statictls=$(for f in libie.so libdyn.so; do [ -f "$f" ] && python3 -I "$view" show "$f" | grep -qE '^flags .*STATIC_TLS' && echo "$f"; done | tr '\n' ' ')

# The linked words.
link() { python3 -I "$dir/check_tls.py" link "$@" > "link-$1-$(basename "$2" | tr / -).log" || {
  fail=1; cat "link-$1-$(basename "$2" | tr / -).log"; }; }
link shared libie.so gen_ie.o expected-acc.txt ie
link shared libdyn.so gen_dyn.o expected-acc.txt dyn
link shared libdynnow.so gen_dyn.o expected-acc.txt dyn
for e in nonpic:nonpic:gen_nonpic.o pie:pie:gen_pie.o ie-exe:ie:gen_ie.o dyn-exe:dyn:gen_dyn.o \
    dyn-nopie:dyn:gen_dyn.o nonpic-late:nonpic:gen_nonpic.o; do
  IFS=: read -r n p o <<< "$e"
  python3 -I "$dir/check_tls.py" link exe "$n/main" "$o" expected-acc.txt "$p" > "$n/link.log" ||
    { fail=1; cat "$n/link.log"; }
done
nlinked=$(cat link-*.log */link.log 2>/dev/null | sed -n 's/^check_tls: ok: \([0-9]*\) accessors.*/\1/p' | awk '{ n += $1 } END { print n + 0 }')
for e in nonpic:nonpic pie:pie; do
  IFS=: read -r n p <<< "$e"
  python3 -I "$dir/check_tls.py" notes "$n/main" "gen_$p.o" expected-acc.txt notes.txt "$p" || fail=1
done

# The runs. run NAME LOG ARGS...: the driver's output in LOG, its status returned.
# Every run's glibc has its optional static TLS surplus pinned to 512 bytes (glibc's default,
# far below the dlopen'ed library's 1 MiB .tbss), whatever GLIBC_TUNABLES the harness inherits
# (its other tunables kept): a dlopen'ed library's TLS is then dynamic, so the descriptor's slow
# path runs, which the runs below require.
tun=$(tr ':' '\n' <<< "${GLIBC_TUNABLES:-}" | grep -v '^glibc\.rtld\.optional_static_tls=' | grep . | tr '\n' ':')
tun=${tun}glibc.rtld.optional_static_tls=512
run() {
  local n=$1 log=$2 s=0; shift 2
  GLIBC_TUNABLES=$tun timeout "$timeout_s" ${ex[@]+"${ex[@]}"} "./$n/main" "$@" > "$log" 2>&1 || s=$?
  return $s
}
# runok LOG WANT: the log of a run that exited 0 is a pass: no failure line anywhere (one the
# driver dropped from its count is still a failure), and its last line `ok WANT checks; stack D
# S`; sets rd to D. Otherwise prints why, and fails.
runok() {
  local line; line=$(tail -n 1 "$1")
  if grep -q 'FAIL' "$1"; then echo "reports failures: $(grep -m1 FAIL "$1")"; return 1; fi
  if [[ $line =~ ^ok\ ([0-9]+)\ checks\;\ stack\ ([0-9]+)\ ([0-9]+)$ ]] && [ "${BASH_REMATCH[1]}" -eq "$2" ]; then
    rd=${BASH_REMATCH[2]}; return 0; fi
  echo "reports '$line', expected ok $2 checks"; return 1
}
prog_of() { case $1 in nonpic*) echo nonpic ;; pie) echo pie ;; ie-*) echo ie ;; *) echo dyn ;; esac; }
# Every run of a dlopen'ed library (each repeat, each binding) must show the resolver's slow
# path: its deepest descriptor write beyond the 16-byte frame record.
nrun=0; nchecks=0; stackrep=""
for e in "${execs[@]}"; do
  [ -x "$e/main" ] || continue
  want=$(expect "$(prog_of "$e")" expected-acc.txt)
  deep=0
  for r in $(seq "$repeat"); do
    for now in "" 1; do
      s=0; LD_BIND_NOW=$now run "$e" "$e/run.out" || s=$?
      if [ $s -ne 0 ]; then bad "$e (LD_BIND_NOW=$now, repeat $r) exits $s:"; head -10 "$e/run.out"; continue; fi
      if runok "$e/run.out" "$want" > "$e/why.txt"; then
        d=$rd
        case $e in *dlopen) [ "$d" -gt 16 ] || {
          bad "$e (LD_BIND_NOW=$now, repeat $r): the descriptor calls wrote $d bytes below sp, no more than their frame record: the dynamic-TLS path did not run"; continue; } ;; esac
        nrun=$((nrun + 1)); nchecks=$((nchecks + want))
        [ "$d" -gt "$deep" ] && deep=$d
      else bad "$e (LD_BIND_NOW=$now, repeat $r) $(cat "$e/why.txt")"; fi
    done
  done
  case $e in dyn-*) stackrep="$stackrep $e:$deep" ;; esac
done
[ "$nrun" -eq $((2 * repeat * ${#execs[@]})) ] || bad "$nrun of the $((2 * repeat * ${#execs[@]})) runs passed"

# The negative controls. ctl NAME EXE INV CLASSES FN ARGS...: the driver of EXE built from the
# inventory INV (as NAME), run with ARGS, must exit 1, every failure of one of CLASSES (`|`
# separated) and at accessor FN (unless ctl_anywhere is set: the stack control fails every
# descriptor accessor), and each of CLASSES failing at FN; the twin (EXE as built from the
# generator's inventory) ran and passed above.
nctl=0
ctl() {
  local n=$1 e=$2 inv=$3 cls=$4 fn=$5 o s=0; shift 5
  [ -x "$e/main" ] && grep -q '^ok ' "$e/run.out" || { bad "control $n: its twin $e did not run and pass"; return; }
  if [ "${inv#obj=}" != "$inv" ]; then  # obj=OBJ: E built with OBJ for its objects
    local keep=${eobjs[$e]}; o=ctl-$n; eobjs[$e]=${inv#obj=}; build "$e" acc.txt "$o"; eobjs[$e]=$keep
  elif [ "$inv" != - ]; then o=ctl-$n; build "$e" "$inv" "$o"; else o=$e; fi
  run "$o" "ctl-$n.out" "$@" || s=$?
  if [ $s -ne 1 ]; then bad "control $n exits $s, not 1"; head -3 "ctl-$n.out"; return; fi
  if grep '^FAIL' "ctl-$n.out" | grep -qvE "^FAIL ($cls): "; then
    bad "control $n fails other checks than $cls:"; grep '^FAIL' "ctl-$n.out" | grep -vE "^FAIL ($cls): " | head -3; return; fi
  if [ -z "${ctl_anywhere:-}" ] && grep '^FAIL' "ctl-$n.out" | grep -qvE "^FAIL ($cls): [^:]*: $fn[ ']"; then
    bad "control $n fails at another accessor than $fn:"; grep '^FAIL' "ctl-$n.out" | grep -vE "^FAIL ($cls): [^:]*: $fn[ ']" | head -3; return; fi
  local c
  for c in ${cls//|/ }; do
    grep -qE "^FAIL $c: [^:]*: $fn[ ']" "ctl-$n.out" || { bad "control $n: no $c failure at $fn"; head -3 "ctl-$n.out"; return; }
  done
  nctl=$((nctl + 1))
}
ctl_anywhere=1 ctl stack dyn-dlopen - stack lx_own_a 0
# The provider controls, each dyn-now-lib (its twin passed above) built as OUT with FLAGS, which
# must exit 1 with exactly a provider failure at each of its accessors, naming the file loaded
# instead (PATTERN, an ERE): linked against libdyn.so instead of libdynnow.so; and linked against
# libdynnow.so but with a lazy copy of libdyn.so, named libdynnow.so, earlier on its run path
# (the same name, another file).
np=$(awk '$1 == "dyn"' acc.txt | wc -l)
provctl() { # OUT PATTERN FLAG...
  local o=$1 pat=$2; shift 2
  [ -x dyn-now-lib/main ] && grep -q '^ok ' dyn-now-lib/run.out || { bad "provider control $o: its twin dyn-now-lib did not run and pass"; return; }
  build dyn-now-lib acc.txt "$o" "$@"
  local s=0 want="FAIL provider: main: "; run "$o" "$o.out" || s=$?
  if [ $s -eq 1 ] && [ "$(grep -c '^FAIL' "$o.out")" -eq "$np" ] &&
     [ "$(grep -F "$want" "$o.out" | grep -E " is defined by '$pat', not " | grep -cF "', not $tmp/libdynnow.so")" -eq "$np" ]; then nctl=$((nctl + 1))
  else bad "the provider control $o does not fail exactly its $np provider checks at '$pat' (status $s):"; grep FAIL "$o.out" | head -3; fi
}
provctl swap ".*/libdyn\.so" -fPIE -pie -Wl,--no-as-needed -ldyn
mkdir -p lazycopy && cp libdyn.so lazycopy/libdynnow.so
provctl samename ".*/lazycopy/libdynnow\.so" -fPIE -pie -Wl,-rpath,"$tmp/lazycopy" -Wl,--no-as-needed -ldynnow
awk '$1 == "dyn" && $2 == "lx_own_a" { $7 = ($5 > 1) ? "0," $5 ",30" : "0,30" } { print }' acc.txt > inv-regs.txt
ctl regs-desc dyn-dlopen inv-regs.txt regs lx_own_a
awk '$1 == "ie" && $2 == "lx_counter_a" { $7 = $5 } { print }' acc.txt > inv-regs-ie.txt
ctl regs-ie ie-lib inv-regs-ie.txt regs lx_counter_a
# The return control: ie-exe with gen_ie.s's lx_counter_a returning through its declared scratch
# register, x30 cleared (`mov xT, x30; mov x30, xzr; br xT` for its ret; asm_edit.py, by
# statement): every other check passes, and the lr check must fail there.
lrt=$(awk '$1 == "ie" && $2 == "lx_counter_a" { print $6 }' acc.txt)
if python3 -I "$root/tests/aarch64/asm_edit.py" gen_ie.s "sub=lx_counter_a=ret=mov x$lrt, x30; mov x30, xzr; br x$lrt" > gen_lr.s 2> gen_lr.err &&
   traced as gen_lr.as as ${Av[@]+"${Av[@]}"} --fatal-warnings -o gen_lr.o gen_lr.s; then
  ctl lr ie-exe obj=gen_lr.o lr lx_counter_a
else bad "the return control's gen_lr.s: $(head -1 gen_lr.err gen_lr.as 2>/dev/null | tr '\n' ' ')"; fi
# The address control claims dyn's last accessor for lx_big: no later accessor counts its
# increments, so its failures (addr, and value: lx_big's count) are all its own.
last=$(awk '$1 == "dyn" { f = $2 } END { print f }' acc.txt)
awk -v f="$last" '$1 == "dyn" && $2 == f { $3 = "lx_big" } { print }' acc.txt > inv-addr.txt
ctl addr dyn-dlopen inv-addr.txt "addr|value" "$last"
# The shortened run: complete, which the run check (runok, as for every run) accepts with the
# shortened inventory's count and refuses with the full one's.
awk '!($1 == "dyn" && $2 == "lx_libtls_b")' acc.txt > inv-short.txt
build dyn-dlopen inv-short.txt short
s=0; run short short.out || s=$?
if [ $s -ne 0 ] || ! runok short.out "$(expect dyn inv-short.txt)" > short.why; then
  bad "the shortened run does not pass with the shortened count ($(expect dyn inv-short.txt)), status $s: $(cat short.why 2>/dev/null)"
elif runok short.out "$(expect dyn expected-acc.txt)" > /dev/null; then bad "the run check accepts the shortened run with the full inventory's count"
else nctl=$((nctl + 1)); fi
# check_tls.py's own controls.
nle=$(awk '$1 == "nonpic" && ($4 == "LE" || $3 == "lx_counter")' expected-acc.txt | wc -l)
s=0; python3 -I "$dir/check_tls.py" link exe nonpic/main gen_nonpic.o expected-acc.txt nonpic 16 > tp16.out || s=$?
if [ $s -eq 1 ] && [ "$(grep -c '^FAIL link: ' tp16.out)" -eq "$nle" ] && [ "$(grep -c . tp16.out)" -eq "$nle" ]; then nctl=$((nctl + 1))
else bad "moving TPREL by 16 does not fail exactly the $nle TPREL accessors of nonpic with status 1 (status $s):"; head -3 tp16.out; fi
# The obj check's controls, each a copy of gen_dyn.s with a change, each of which must fail the
# obj check (its TLS records, elf_view.py tls) with exactly the missing and extra records listed,
# and exit 1. A change is asm_edit.py's edits by statement (`@EDIT;EDIT...`, whatever the
# source's spelling), or for a directive that only changes its operands, N lines by AWK (n
# counts them):
# - the last accessor's final add reading x2 for x1 (one word of its text record, no other);
# - the last accessor's four relocations naming lx_counter (its operands, not its labels; the
#   words do not change: their immediates are zero);
# - lx_own_hid without its .globl and .hidden (a second local name, every word the same);
# - lx_big's .size 8, whatever the size expression's spelling (its 1 MiB still reserved);
# - the storage after lx_big's label one byte short (.zero 1048575, its .size unchanged): the
#   section's size, and the symbol outside it;
# - lx_big's .tbss (which holds it alone) made a file-backed .tdata.lx_big;
# - lx_libtls imported weak (.weak lx_libtls added);
# - the accessor lx_own_a exported weak (its .globl made .weak): its function symbol;
# - lx_own_a marked .variant_pcs (STO_AARCH64_VARIANT_PCS in its st_other): its symbol;
# - lx_own_a's unwind info with x30 saved at CFA-16 (where its stp put x29), with x30 marked
#   undefined rather than restored at its ret, and moved to another code section at the same
#   offset: its FDE and its CFA operations; lx_own_a's prologue with .cfi_negate_ra_state
#   before a .cfi_def_cfa to the same row: its FDE (the RA state) and its CFA operations;
#   lx_own_b marked a signal
#   frame: its FDE and the CIE as gives it.
# recctl NAME N AWK|@EDITS RECORDS: RECORDS one `missing R` or `extra R` per line.
recctl() {
  local s=0 ed
  if [ "${3#@}" != "$3" ]; then  # @EDIT;EDIT...: asm_edit.py's edits, by statement (N unused)
    IFS=';' read -r -a ed <<< "${3#@}"
    python3 -I "$root/tests/aarch64/asm_edit.py" gen_dyn.s "${ed[@]}" > "gen_$1.s" 2> "gen_$1.err" || { bad "the obj control $1: $(head -1 "gen_$1.err")"; return; }
    ! cmp -s gen_dyn.s "gen_$1.s" || { bad "the obj control $1 changes nothing"; return; }
  else
    awk "$3"' END { exit n != '"$2"' }' gen_dyn.s > "gen_$1.s" || { bad "the obj control $1 changes no $2 lines of gen_dyn.s"; return; }
  fi
  traced as "gen_$1.as" as ${Av[@]+"${Av[@]}"} --fatal-warnings -o "gen_$1.o" "gen_$1.s" || { bad "as rejects gen_$1.s"; return; }
  python3 -I "$dir/check_tls.py" obj dyn "gen_$1.o" expected-acc.txt > "$1.out" || s=$?
  if [ $s -eq 1 ] && [ "$(sort "$1.out")" = "$(sed "s|^|FAIL obj: gen_$1.o: |" <<< "$4" | sort)" ]; then nctl=$((nctl + 1))
  else bad "the obj control $1 does not fail with exactly its TLS records (status $s):"; head -10 "$1.out"; fi
}
read -r lastd lasty <<< "$(awk -v f="$last" '$1 == "dyn" && $2 == f { print $5, $3 }' acc.txt)"
lastt=$(python3 -I "$view" tls gen_dyn.o | grep "^text \.text $last ")
aw=$(printf '%08x' $((0x8b010000 + lastd))); bw=$(printf '%08x' $((0x8b020000 + lastd)))
[ "$(grep -o " $aw" <<< "$lastt" | wc -l)" -eq 1 ] || bad "$last's text record $lastt has no one word $aw (add x$lastd, x0, x1)"
recctl objword - "@sub=$last=add x$lastd, x0, x1=add x$lastd, x0, x2" \
  "missing $lastt
extra ${lastt/ $aw/ $bw}"
rels=""
for w in "0x4 TLSDESC_ADR_PAGE21" "0x8 TLSDESC_LD64_LO12" "0xc TLSDESC_ADD_LO12" "0x10 TLSDESC_CALL"; do
  read -r o t <<< "$w"
  rels+="missing rel .text $last+$o R_AARCH64_$t $lasty+0x0"$'\n'"extra rel .text $last+$o R_AARCH64_$t lx_counter+0x0"$'\n'
done
recctl objrel - "@rename=$last=$lasty=lx_counter" "${rels%$'\n'}"
recctl objvis - '@drop=.globl lx_own_hid;drop=.hidden lx_own_hid' \
  "missing sym lx_own_hid GLOBAL HIDDEN TLS .tdata 0x10 8
extra sym lx_own_hid LOCAL DEFAULT TLS .tdata 0x10 8"
recctl objsize 1 '{ if ($0 ~ /^[ \t]*\.size[ \t]+lx_big[ \t]*,/) { $0 = "\t.size lx_big, 8"; n++ } print }' \
  "missing sym lx_big GLOBAL DEFAULT TLS .tbss 0x0 1048576
extra sym lx_big GLOBAL DEFAULT TLS .tbss 0x0 8"
recctl objback - '@init=lx_big=.zero 1048575' \
  "missing sec .tbss NOBITS 0x403 1048576 16
extra sec .tbss NOBITS 0x403 1048575 16
extra err the TLS symbol lx_big (value 0x0, size 1048576) is outside its section's 1048575 bytes"
recctl objprog 1 '{ if ($0 ~ /^[ \t]*\.section[ \t]+\.tbss[ \t]*,/) { $0 = "\t.section .tdata.lx_big,\"awT\",@progbits"; n++ } print }' \
  "missing sec .tbss NOBITS 0x403 1048576 16
extra sec .tdata.lx_big PROGBITS 0x403 1048576 16
missing sym lx_big GLOBAL DEFAULT TLS .tbss 0x0 1048576
extra sym lx_big GLOBAL DEFAULT TLS .tdata.lx_big 0x0 1048576"
recctl objweak - '@append=.weak lx_libtls' \
  "missing sym lx_libtls GLOBAL DEFAULT TLS UND 0x0 0
extra sym lx_libtls WEAK DEFAULT TLS UND 0x0 0"
read -r fv fz <<< "$(readelf -sW gen_dyn.o | awk '$4 == "FUNC" && $8 == "lx_own_a" { print $2, $3 }')"
if [[ ${fv:-} =~ ^[0-9a-f]+$ && ${fz:-} =~ ^[0-9]+$ ]]; then
  fv=0x$(printf %x $((16#$fv)))
  recctl objfnweak - '@drop=.globl lx_own_a;append=.weak lx_own_a' \
    "missing sym lx_own_a GLOBAL DEFAULT FUNC .text $fv $fz
extra sym lx_own_a WEAK DEFAULT FUNC .text $fv $fz"
else bad "the obj control objfnweak: gen_dyn.o has no one function lx_own_a"; fi
recctl objvpcs - '@append=.variant_pcs lx_own_a' \
  "missing sym lx_own_a GLOBAL DEFAULT FUNC .text $fv $fz
extra sym lx_own_a GLOBAL DEFAULT+VARIANT_PCS FUNC .text $fv $fz"
fd=$(python3 -I "$dir/check_tls.py" unwind gen_dyn.o | grep "^fde \.text+$fv\.\.")
fo=$(python3 -I "$dir/check_tls.py" unwind gen_dyn.o | grep "^ops \.text+$fv\.\.")
[ "$(grep -c "; +0x4 offset: r30 (x30) at cfa-8; +0x20 restore: r30 (x30);" <<< "$fo")" -eq 1 ] || bad "gen_dyn.o's CFA operations for lx_own_a are not one FDE's with its frame record: $fo"
[ "$(grep -c "; +0x4 CFA=sp+16 x29=c-16 x30=c-8; +0x20 CFA=sp+0\$" <<< "$fd")" -eq 1 ] || bad "gen_dyn.o's unwind rows for lx_own_a are not one FDE with its frame record: $fd"
recctl objcfa - '@sub=lx_own_a=.cfi_offset 30, -8=.cfi_offset 30, -16' \
  "missing $fd
extra ${fd/ x30=c-8;/ x30=c-16;}
missing $fo
extra ${fo/ at cfa-8;/ at cfa-16;}"
# Its epilogue marking x30 undefined rather than restored (frames-interp prints `u` for both).
recctl objundef - '@sub=lx_own_a=.cfi_restore 30=.cfi_undefined 30' \
  "missing $fd
extra ${fd% CFA=sp+0} CFA=sp+0 x30=undef; undefined x30 at +0x20
missing $fo
extra ${fo/ restore: r30 (x30);/ undefined: r30 (x30);}"
# Its prologue with `.cfi_negate_ra_state` (the return address marked signed, which it is not),
# then a `.cfi_def_cfa 31, 16` to the same CFA rule. Both records must catch it, and nothing
# else: the FDE's rows (check_cfi.py's raw_rows models RA_SIGN_STATE, DWARF column 34, so every
# row from the negation on shows `ra_state=1`), and its complete list of CFA operations (the ops
# record, which also shows the `.cfi_def_cfa` replacing the `.cfi_def_cfa_offset`).
recctl objnegra 1 '$0 == "lx_own_a:" { f = 1 } { if (f && $0 ~ /^[ \t]*\.cfi_def_cfa_offset 16$/) { print "\t.cfi_negate_ra_state"; $0 = "\t.cfi_def_cfa 31, 16"; n++; f = 0 } print }' \
  "missing $fd
extra ${fd/ x30=c-8;/ x30=c-8 ra_state=1;} ra_state=1
missing $fo
extra ${fo/; +0x4 def_cfa_offset: 16;/; +0x4 AARCH64_negate_ra_state; +0x4 def_cfa: r31 (sp) ofs 16;}"
# lx_own_b marked a signal frame (`.cfi_signal_frame`): as gives it a CIE of its own, "zRS",
# after the first CIE (0x14 bytes) and lx_own_a's FDE (0x20), so its FDE names that CIE.
read -r bv <<< "$(readelf -sW gen_dyn.o | awk '$4 == "FUNC" && $8 == "lx_own_b" { print $2 }')"
fdb=$(python3 -I "$dir/check_tls.py" unwind gen_dyn.o | grep "^fde \.text+0x$(printf %x $((16#${bv:-x})))\.\.")
cie=$(python3 -I "$dir/check_tls.py" unwind gen_dyn.o | grep "^cie 0x0;")
recctl objsig 1 '{ print } $0 == "lx_own_b:" { f = 1 } f && $0 ~ /^[ \t]*\.cfi_startproc$/ { print "\t.cfi_signal_frame"; n++; f = 0 }' \
  "missing $fdb
extra ${fdb/ cie 0x0 / cie 0x34 }
extra $(sed 's/^cie 0x0; \(.*\) Augmentation: "zR";/cie 0x34; \1 Augmentation: "zRS";/' <<< "$cie")"
# Its unwind rows moved, unchanged, to a second code section at the same offset (lx_own_a's own
# directives dropped; nops for its TLS sequence there, so no other record changes): the FDE's
# pc_begin relocation names that section, not .text.
ed="append=.section .text.lx,\"ax\",@progbits;append=.cfi_startproc;append=stp x29, x30, [sp, #-16]!;append=.cfi_def_cfa_offset 16"
ed+=";append=.cfi_offset 29, -16;append=.cfi_offset 30, -8$(printf ';append=nop%.0s' 1 2 3 4 5 6);append=ldp x29, x30, [sp], #16"
ed+=";append=.cfi_restore 30;append=.cfi_restore 29;append=.cfi_def_cfa_offset 0;append=ret;append=.cfi_endproc"
for c in .cfi_startproc ".cfi_def_cfa_offset 16" ".cfi_offset 29, -16" ".cfi_offset 30, -8" ".cfi_restore 30" ".cfi_restore 29" ".cfi_def_cfa_offset 0" .cfi_endproc; do
  ed="sub=lx_own_a=$c=;$ed"
done
recctl objsec - "@$ed" \
  "missing $fd
extra ${fd/#fde .text+/fde .text.lx+}
missing $fo
extra ${fo/#ops .text+/ops .text.lx+}"
# libie.so linked without libtls.so (after --no-as-needed, as lib() links; its import
# lx_libtls then unresolved at its link, as a shared library may leave it): its DT_NEEDED must
# fail exactly once, at the list.
if cc ${Tl[@]+"${Tl[@]}"} -shared -Wl,-z,text -Wl,-z,lazy -Wl,-soname,libie.so -o libie-ctl.so gen_ie.o -Wl,--no-as-needed > libie-ctl.log 2>&1; then
  s=0; python3 -I "$view" check libie-ctl.so shared rels lazy needed=libtls.so,libc.so.6 > libie-ctl.view 2>&1 || s=$?
  if [ $s -eq 1 ] && [ "$(grep -c . libie-ctl.view)" -eq 1 ] && grep -q "^FAIL: libie-ctl.so: needs libc.so.6, not exactly libtls.so libc.so.6" libie-ctl.view; then nctl=$((nctl + 1))
  else bad "libie.so without libtls.so does not fail its DT_NEEDED alone (status $s): $(tr '\n' ';' < libie-ctl.view)"; fi
else bad "the DT_NEEDED control: libie-ctl.so does not link"; head -3 libie-ctl.log; fi
# The nonpic driver built from gen_nonpic.s with its .note.GNU-stack flagged executable (`"x"`):
# ld then marks the stack executable, PT_GNU_STACK RWE, which no run shows; the loader's view
# must fail it exactly once, at the stack.
if awk '{ if ($0 ~ /^[ \t]*\.section[ \t]+\.note\.GNU-stack,"",@progbits$/) { sub(/,"",/, ",\"x\","); n++ } print }
    END { exit n != 1 }' gen_nonpic.s > gen_xstack.s && as --fatal-warnings -o gen_xstack.o gen_xstack.s; then
  keep=${eobjs[nonpic]}; eobjs[nonpic]=gen_xstack.o; bview=0; build nonpic acc.txt ctl-xstack; bview=1; eobjs[nonpic]=$keep
  s=0; python3 -I "$view" check ctl-xstack/main exec rels lazy > xstack.view 2>&1 || s=$?
  if [ $s -eq 1 ] && [ "$(grep -c . xstack.view)" -eq 1 ] && grep -q "^FAIL: ctl-xstack/main: its stack is not exactly RW: PT_GNU_STACK RWE$" xstack.view; then nctl=$((nctl + 1))
  else bad "the nonpic driver with an executable stack does not fail the loader's view once, at its stack (status $s): $(tr '\n' ';' < xstack.view)"; fi
else bad "the stack control: gen_nonpic.s has no one flagless .note.GNU-stack, or its copy does not assemble"; fi
# The object's own: gen_dyn.s without its .note.GNU-stack line, whose links would still get an RW
# stack from their other inputs, must fail elf_view.py stacknote exactly once, at that object.
if awk '$0 ~ /^[ \t]*\.section[ \t]+\.note\.GNU-stack,"",@progbits$/ { n++; next } { print }
    END { exit n != 1 }' gen_dyn.s > gen_nonote.s && as --fatal-warnings -o gen_nonote.o gen_nonote.s; then
  s=0; python3 -I "$view" stacknote gen_nonote.o > nonote.view 2>&1 || s=$?
  if [ $s -eq 1 ] && [ "$(grep -c . nonote.view)" -eq 1 ] && grep -qx "FAIL: gen_nonote.o: 0 .note.GNU-stack sections, not one" nonote.view; then nctl=$((nctl + 1))
  else bad "gen_dyn.s without its stack note does not fail the object's stack-note check once (status $s): $(tr '\n' ';' < nonote.view)"; fi
else bad "the object stack-note control: gen_dyn.s has no one flagless .note.GNU-stack, or its copy does not assemble"; fi
ntd=$(awk '$1 == "nonpic" && $4 == "LE" && $3 ~ /^lx_own/' expected-acc.txt | wc -l)
s=0; python3 -I "$dir/check_tls.py" notes nonpic-late/main gen_nonpic.o expected-acc.txt notes.txt nonpic > late.out || s=$?
if [ $s -eq 1 ] && [ "$(grep -c '^FAIL note: .*exact expected' late.out)" -eq "$ntd" ] && [ "$(grep -c . late.out)" -eq "$ntd" ]; then nctl=$((nctl + 1))
else bad "with the driver first, the note's exactness does not fail exactly the $ntd .tdata accessors with status 1 (status $s):"; head -3 late.out; fi
# The rels rule's controls, on copies of libdyn.so, whose DT_RELA table starts with its
# R_AARCH64_RELATIVE rows: DT_RELACOUNT one more than them, so that the prefix the loader takes
# as relative without reading the type holds another row, must fail it exactly once, at
# DT_RELACOUNT; one less, a shorter prefix of relative rows (the last one processed by its
# type), must pass it.
nrel=$(python3 -I "$view" rows libdyn.so | awk '$2 != 1027 { exit } { n++ } END { print n + 0 }')
[ "$nrel" -ge 1 ] || bad "the DT_RELACOUNT controls: libdyn.so's DT_RELA has no leading relative row"
for c in $((nrel + 1)) $((nrel - 1)); do
  if python3 -I "$view" patch libdyn.so "relacount-$c.so" "RELACOUNT=$c"; then
    s=0; v=$(python3 -I "$view" check "relacount-$c.so" shared rels 2>&1) || s=$?
    if [ "$c" -gt "$nrel" ]; then
      if [ $s -eq 1 ] && [ "$(grep -c . <<< "$v")" -eq 1 ] && grep -q "^FAIL: relacount-$c.so: DT_RELACOUNT $c, but DT_RELA's row $nrel is not" <<< "$v"; then nctl=$((nctl + 1))
      else bad "libdyn.so with DT_RELACOUNT $c ($nrel leading relative rows) does not fail rels once, at DT_RELACOUNT (status $s): $v"; fi
    elif [ $s -eq 0 ] && [ -z "$v" ]; then nctl=$((nctl + 1))
    else bad "libdyn.so with DT_RELACOUNT $c, a shorter prefix of its $nrel relative rows, does not pass rels (status $s): $v"; fi
  else bad "libdyn.so has no one DT_RELACOUNT to patch"; fi
done
# The count's control: check_tls.py's TLS relocations must be the loader's. A copy of
# libdyn.so with DT_PLTRELSZ one row (24 bytes) shorter, so that its last descriptor is in the
# section dump but not in the loader's table, must fail the linked-word check exactly at that
# comparison.
psz=$(python3 -I "$view" tag libdyn.so PLTRELSZ)
if [[ $psz =~ ^[0-9]+$ ]] && [ "$psz" -ge 24 ] && python3 -I "$view" patch libdyn.so pltrelsz-ctl.so "PLTRELSZ=$((psz - 24))"; then
  s=0; python3 -I "$dir/check_tls.py" link shared pltrelsz-ctl.so gen_dyn.o expected-acc.txt dyn > pltrelsz.out || s=$?
  if [ $s -eq 1 ] && [ "$(grep -c . pltrelsz.out)" -eq 1 ] && grep -q "^FAIL loader: pltrelsz-ctl.so: the section dump's TLS relocations" pltrelsz.out; then nctl=$((nctl + 1))
  else bad "libdyn.so with DT_PLTRELSZ one row shorter does not fail the linked words once, at the loader's rows (status $s):"; head -3 pltrelsz.out; fi
else bad "the count's control: libdyn.so has no DT_PLTRELSZ of a row or more to shorten ('$psz')"; fi
# The bounds' controls, each on a copy of notes.txt: nonpic's lx_big rows all 16 lower (the
# zero-addend ones 0, each addend row its addend alone: still consistent with one another) must
# fail exactly those rows, at the specification's bound; and (with the addend cases) its
# lx_big+4096 bound set to 16 must fail exactly once.
nbig=$(awk '$1 == "nonpic" && $3 ~ /^lx_big(\+|$)/' notes.txt | wc -l)
awk '$1 == "nonpic" && $3 ~ /^lx_big(\+|$)/ { $4 -= 16 } { print }' notes.txt > notes-shift.txt
s=0; python3 -I "$dir/check_tls.py" notes nonpic/main gen_nonpic.o expected-acc.txt notes-shift.txt nonpic > shift.out || s=$?
if [ $s -eq 1 ] && [ "$nbig" -ge 2 ] && [ "$(grep -c . shift.out)" -eq "$nbig" ] &&
   [ "$(grep -c "^FAIL note: .*for lx_big.*, not the specification's" shift.out)" -eq "$nbig" ]; then nctl=$((nctl + 1))
else bad "with nonpic's $nbig lx_big bounds 16 lower, the note check does not fail exactly those rows (status $s):"; head -3 shift.out; fi
if [ "$addends" = 1 ]; then
  awk '$1 == "nonpic" && $3 == "lx_big+4096" { $4 = 16; n++ } { print } END { exit n != 1 }' notes.txt > notes-addend.txt ||
    bad "the addend control: notes.txt has not exactly one nonpic lx_big+4096 row"
  s=0; python3 -I "$dir/check_tls.py" notes nonpic/main gen_nonpic.o expected-acc.txt notes-addend.txt nonpic > addend.out || s=$?
  if [ $s -eq 1 ] && [ "$(grep -c . addend.out)" -eq 1 ] && grep -q "^FAIL note: .*bound 16 for lx_big+4096, not the specification's 4112 " addend.out; then nctl=$((nctl + 1))
  else bad "with lx_big+4096's bound 16, the note check does not fail once, at its bound (status $s):"; head -3 addend.out; fi
  # The range flag: lx_big+4096 (bound 4112) flagged out of range must fail once, at the flag.
  awk '$1 == "nonpic" && $3 == "lx_big+4096" { $5 = "range" } { print }' notes.txt > notes-range.txt
  s=0; python3 -I "$dir/check_tls.py" notes nonpic/main gen_nonpic.o expected-acc.txt notes-range.txt nonpic > range.out || s=$?
  if [ $s -eq 1 ] && [ "$(grep -c . range.out)" -eq 1 ] && grep -q "^FAIL note: .*range flag range for lx_big+4096, not in " range.out; then nctl=$((nctl + 1))
  else bad "with lx_big+4096 flagged out of range, the note check does not fail once, at the flag (status $s):"; head -3 range.out; fi
fi
# The run check's control: dyn-exe's passing log with a worker's failure line inserted before
# its summary must be refused.
wd=$(expect dyn expected-acc.txt)
if [ -f dyn-exe/run.out ] && runok dyn-exe/run.out "$wd" > /dev/null; then
  sed '$i FAIL simd: thread 1: lx_own_a changes a SIMD register' dyn-exe/run.out > failed-ctl.out
  if runok failed-ctl.out "$wd" > /dev/null; then bad "a run log with a failure line before its ok summary is accepted"
  else nctl=$((nctl + 1)); fi
else bad "the failure-line control: dyn-exe's log is missing or not a pass"; fi
# The guard's control, on dyn-dlopen's driver: tt_probe's store at the deepest allowed bytes
# (the frame record plus the allowance below sp) runs; one just past them, and one 80 KiB below
# sp, must each exit 1 with exactly the guard's stack failure.
lim=$((16 + 4096))
s=0; run dyn-dlopen probe-in.out 4096 probe "$lim" || s=$?
if [ $s -eq 0 ] && [ "$(cat probe-in.out)" = "probe ok $lim" ]; then
  g=0
  for dp in $((lim + 8)) $((80 * 1024)); do
    s=0; run dyn-dlopen "probe-$dp.out" 4096 probe "$dp" || s=$?
    if [ $s -eq 1 ] && [ "$(grep -c . "probe-$dp.out")" -eq 1 ] &&
       grep -q "^FAIL stack: main: tt_probe writes $dp bytes below sp, past its frame record and the 4096-byte allowance (the guard faults)$" "probe-$dp.out"; then g=$((g + 1))
    else bad "a store $dp bytes below sp is not the guard's one stack failure (status $s): $(head -2 "probe-$dp.out")"; fi
  done
  [ $g -eq 2 ] && nctl=$((nctl + 1))
else bad "the guard's twin, a store $lim bytes below sp, does not run (status $s): $(head -2 probe-in.out)"; fi
wctl=33; [ "$addends" = 1 ] && wctl=35
[ "$nctl" -eq "$wctl" ] || bad "$nctl of the $wctl negative controls passed"

if [ $fail -eq 0 ]; then
  echo "a64-tls: ok (${tref[ld]}${D:+ ($D/ld)}; $(wc -l < acc.txt) accessors in 4 programs; $nlinked linked accessors' words; $nrun runs of ${#execs[@]} executables, $nchecks checks, 3 threads each, lazy and eager; descriptor stack (deepest, bytes below sp, frame record included):$stackrep; DF_STATIC_TLS: ${statictls:-none}; $nctl negative controls)"
fi
exit $fail
