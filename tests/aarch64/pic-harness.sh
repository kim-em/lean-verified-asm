#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 PIC and interposition harness (milestone 19, step 19.9; PLAN.md, *Testing*,
# "PIC"; generator tests/A64PicHarness.lean), the AArch64 counterpart of tests/pic-harness.sh,
# without TLS (milestone 20).
#   tests/aarch64/pic-harness.sh [quick|long] [SEED]                               (arm64)
#   PATH=$CROSS/wrap:$CROSS/bin:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/pic-harness.sh
# quick: the exhaustive variant and 5 random ones; long: the exhaustive variant and 60 random
# ones. Follows docs/AARCH64-TOOLCHAIN.md: the AArch64 `gcc`, `as` and `readelf` under their
# native names, every AArch64 program run under `${LXA_EXEC:-}`, bounded by
# `timeout ${LXA_PIC_TIMEOUT:-120}` (seconds). Further AArch64 binutils can be given in
# LXA_A64_EXTRA_BIN (directories of tools under their native names, separated by spaces): the
# harness then runs once more with each, first on PATH and given to `gcc -B`, as
# tests/aarch64/link-oracle.sh does.
#
# Per variant: libgen.so (generated, `pic`, checked by `check`, assembled with
# `as --fatal-warnings`), liboth.so and libint.so (C, -fPIC), all linked with -z text; main.c
# linked against them as a -no-pie and a -pie executable (load order: libint.so, then libgen.so,
# then liboth.so), and as a PIE that dlopens libgen.so. Every output must have no TEXTREL;
# libgen.so must have a GOT or PLT relocation (R_AARCH64_GLOB_DAT or R_AARCH64_JUMP_SLOT) and a
# symbolic R_AARCH64_ABS64 (its lx_ptrs word) against each preemptible own symbol, no GOT or
# PLT relocation against the others, and no dynamic relocation at all against a hidden one; the
# executables must pass every check, with lazy and with eager (LD_BIND_NOW) binding (in the
# dlopen PIE a probe, lazy.c and late.c, checks that the lazy run really binds libgen.so's PLT
# slot at the first call, and libgen.so must not be BIND_NOW). An executable needing a copy
# relocation of protected data or a canonical PLT entry of a protected function: linked
# -no-pie, ld must refuse it with its diagnostic (step 19.0's probes: 2.42, 2.45.1 and 2.46
# alike, so that a binutils change fails loudly); linked -pie (GCC's code reaches both through
# the GOT), it must link and its accesses agree.
set -uo pipefail
# The tools' messages are parsed, so in the C locale.
export LC_ALL=C
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
tools="as ld readelf"
if [ -n "${LXA_A64_EXTRA_BIN:-}" ] && [ -z "${LXA_A64_PIC_INNER:-}" ]; then
  abs=""
  for d in $LXA_A64_EXTRA_BIN; do
    a=$(cd "$d" 2>/dev/null && pwd -P) || { echo "a64-pic-harness: LXA_A64_EXTRA_BIN: no directory $d"; exit 2; }
    for t in $tools; do
      [ -x "$a/$t" ] || { echo "a64-pic-harness: LXA_A64_EXTRA_BIN: no executable $a/$t"; exit 2; }
    done
    abs="$abs $a"
  done
  st=0
  LXA_A64_PIC_INNER=1 "$self" "$@" || st=$?
  for d in $abs; do
    s=0; LXA_A64_PIC_INNER=1 LXA_A64_PIC_DIR="$d" PATH="$d:$PATH" "$self" "$@" || s=$?
    [ $s -gt $st ] && st=$s
  done
  exit $st
fi
cd "$(dirname "$0")/../.."
mode=${1:-quick}
seed=${2:-20261218}
case $mode in
  quick) count=6 ;;
  long) count=61 ;;
  *) echo "usage: tests/aarch64/pic-harness.sh [quick|long] [SEED]"; exit 2 ;;
esac
read -r -a ex <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "a64-pic-harness: on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)"
  exit 2
fi
B=()
if [ -n "${LXA_A64_PIC_DIR:-}" ]; then
  B=("-B$LXA_A64_PIC_DIR/")
  for t in $tools; do
    got=$(command -v "$t") && got=$(cd "$(dirname "$got")" && pwd -P)
    [ "$got" = "$LXA_A64_PIC_DIR" ] || { echo "a64-pic-harness: $t is $(command -v "$t"), not from $LXA_A64_PIC_DIR"; exit 2; }
  done
fi
cc() { gcc ${B[@]+"${B[@]}"} "$@"; }
for t in as ld; do
  p=$(cc -print-prog-name=$t)
  [ -n "$("$p" --version 2>/dev/null)" ] || { echo "a64-pic-harness: gcc's $t ($p) does not run"; exit 2; }
  [ -z "${LXA_A64_PIC_DIR:-}" ] || [ "$p" = "$LXA_A64_PIC_DIR/$t" ] ||
    { echo "a64-pic-harness: gcc -B$LXA_A64_PIC_DIR/ uses $p for $t"; exit 2; }
done
as --version 2>/dev/null | grep -q aarch64 ||
  { echo "a64-pic-harness: 'as' ($(command -v as)) is not an AArch64 assembler"; exit 2; }
lake build a64-pic-harness >/dev/null || { echo "a64-pic-harness: build failed"; exit 2; }
tmp=$(mktemp -d) && [ -d "$tmp" ] || { echo "a64-pic-harness: mktemp -d failed"; exit 2; }
trap 'rm -rf "$tmp"' EXIT
echo "a64-pic-harness: $(ld --version | head -1) ($(command -v ld)), gcc $(gcc -dumpversion)${B[0]:+ ${B[0]}}"
.lake/build/bin/a64-pic-harness "$tmp" "$seed" "$count" || exit 1
timeout_s=${LXA_PIC_TIMEOUT:-120}
fail=0
note() { echo "FAIL ($v): $*"; fail=1; }
notextrel() {
  if readelf -dW "$1" | grep -q TEXTREL; then note "$1 has TEXTREL"; fi
}
nrun=0; nchecks=0
# Run with lazy and with eager (LD_BIND_NOW) PLT binding; the program is told which, for its
# lazy-binding probe (lazy.c, late.c). Under QEMU, LD_BIND_NOW reaches the guest's loader
# through the environment, as natively.
run() {
  local now bind s
  for now in "" 1; do
    if [ -n "$now" ]; then bind=eager; else bind=lazy; fi
    s=0
    LD_BIND_NOW=$now timeout "$timeout_s" ${ex[@]+"${ex[@]}"} ./"$1" "$bind" > "$1.out" 2>&1 || s=$?
    if [ $s -eq 0 ]; then
      nrun=$((nrun + 1)); nchecks=$((nchecks + $(sed -n 's/^ok \([0-9]*\) checks$/\1/p' "$1.out")))
    elif [ $s -eq 124 ]; then note "$1 timed out after ${timeout_s}s (LD_BIND_NOW=$now)"
    else note "$1 fails (LD_BIND_NOW=$now, status $s):"; head -20 "$1.out"; fi
  done
}
nprot=0; nprotok=0; nrel=0
cflags=(-O1 -w -Wl,-z,text)
for d in "$tmp"/v*; do
  v=$(basename "$d"); cd "$d" || exit 2
  if ! as --fatal-warnings gen.s -o gen.o 2> as.err; then note "as rejects gen.s"; head -5 as.err; continue; fi
  if ! { cc "${cflags[@]}" -fPIC -shared -o liboth.so oth.c &&
      cc "${cflags[@]}" -fPIC -shared -o libint.so int.c &&
      cc "${cflags[@]}" -fPIC -shared -o liblate.so late.c &&
      cc "${cflags[@]}" -fPIC -c -o lazy.o lazy.c &&
      cc "${cflags[@]}" -Wl,-z,lazy -shared -o libgen.so gen.o lazy.o -L. -Wl,--no-as-needed -loth; } 2> ld.err; then
    note "linking the libraries failed"; head -5 ld.err; continue
  fi
  libs=(-L. -Wl,--no-as-needed -lint -lgen -loth -ldl -Wl,-rpath,"$d")
  cc "${cflags[@]}" -fno-pie -no-pie -o nopie main.c "${libs[@]}" 2> nopie.err ||
    { note "linking nopie failed"; head -5 nopie.err; }
  cc "${cflags[@]}" -fPIE -pie -o pie main.c "${libs[@]}" 2> pie.err ||
    { note "linking pie failed"; head -5 pie.err; }
  cc "${cflags[@]}" -fPIE -pie -DLX_DLOPEN -Wl,--export-dynamic -o piedl main.c \
    -L. -Wl,--no-as-needed -lint -loth -ldl -Wl,-rpath,"$d" 2> piedl.err ||
    { note "linking piedl failed"; head -5 piedl.err; }
  for f in libgen.so libint.so liboth.so nopie pie piedl; do [ -e "$f" ] && notextrel "$f"; done
  # libint.so comes before libgen.so in the load order.
  needed=$(readelf -dW nopie | sed -n 's/.*Shared library: \[\(lib[a-z]*\)\.so\].*/\1/p' | tr '\n' ' ')
  case $needed in *"libint libgen liboth"*) ;; *) note "nopie needs: $needed" ;; esac
  # Dynamic relocations of libgen.so against its own symbols (type and symbol, without the
  # version): every preemptible one has a GOT or PLT slot the loader binds, and a symbolic
  # ABS64 (its lx_ptrs word); no other one has a GOT or PLT slot, and a hidden one no symbolic
  # relocation at all. (A protected symbol's lx_ptrs word may stay a symbolic ABS64, which the
  # loader binds locally: the executables check its value.)
  readelf -rW libgen.so | awk 'NF >= 5 && $1 ~ /^[0-9a-f]+$/ { sub(/@.*/, "", $5); print $3, $5 }' > rels.txt
  while read -r s; do
    nrel=$((nrel + 1))
    grep -qE "^R_AARCH64_(GLOB_DAT|JUMP_SLOT) $s\$" rels.txt || note "no GOT or PLT relocation against preemptible $s"
    grep -qE "^R_AARCH64_ABS64 $s\$" rels.txt || note "no symbolic ABS64 against preemptible $s"
  done < pre.txt
  # The lazy-binding probe calls lx_late through a PLT slot, and libgen.so is not BIND_NOW.
  grep -qE "^R_AARCH64_JUMP_SLOT lx_late\$" rels.txt || note "no JUMP_SLOT for lx_late"
  readelf -dW libgen.so | grep -qE 'BIND_NOW|FLAGS.*NOW' && note "libgen.so is BIND_NOW"
  while read -r s; do
    nrel=$((nrel + 1))
    grep -qE "^R_AARCH64_(GLOB_DAT|JUMP_SLOT) $s\$" rels.txt &&
      note "GOT or PLT relocation against non-preemptible $s"
    if readelf --dyn-syms -W libgen.so | awk -v s="$s" '$8 == s { print $6 }' | grep -qx HIDDEN ||
        ! readelf --dyn-syms -W libgen.so | awk '{ print $8 }' | grep -qx "$s"; then
      grep -qE " $s\$" rels.txt && note "a dynamic relocation against hidden $s: $(grep -E " $s\$" rels.txt | head -1)"
    fi
  done < nonpre.txt
  for e in nopie pie piedl; do [ -x "$e" ] && run "$e"; done
  # A copy relocation of protected data, or a canonical PLT entry of a protected function, would
  # escape the library's own direct references. -no-pie: ld refuses both (step 19.0). -pie:
  # GCC's code goes through the GOT, so the link succeeds and the accesses must agree.
  for c in prot-*.c; do
    [ -e "$c" ] || continue
    for pie in -no-pie -pie; do
      b=${c%.c}$pie
      # `--no-as-needed`, as for the executables above: with Ubuntu's defaults (`--as-needed`,
      # and `--enable-new-dtags`, whose RUNPATH does not apply to libgen.so's own dependency)
      # the loader would not find liboth.so.
      if cc "${cflags[@]}" "${pie/-/-f}" "$pie" -o "$b" "$c" -L. -Wl,--no-as-needed -lgen -loth \
          -Wl,-rpath,"$d" 2> "$b.err"; then
        if [ "$pie" = -no-pie ]; then
          note "$b links: ld no longer refuses a copy relocation or canonical PLT entry of a protected symbol (step 19.0)"
        fi
        s=0; timeout "$timeout_s" ${ex[@]+"${ex[@]}"} ./"$b" > "$b.out" 2>&1 || s=$?
        if [ $s -eq 0 ]; then nprotok=$((nprotok + 1))
        else note "$b links, and its accesses disagree with the library's (status $s):"; head -5 "$b.out"; fi
      elif [ "$pie" = -no-pie ]; then
        grep -qE "against (non-copyable )?protected" "$b.err" || { note "$b fails to link:"; head -3 "$b.err"; }
        nprot=$((nprot + 1))
      else note "$b fails to link:"; grep -v collect2 "$b.err" | head -3; fi
    done
  done
done
if [ $fail -eq 0 ]; then
  echo "a64-pic-harness: ok ($mode, seed $seed: $count variants, $nrun runs of the executables, $nchecks checks; no TEXTREL; $nrel own symbols' dynamic relocations checked; $nprot protected-symbol -no-pie links refused by ld, $nprotok -pie links agree)"
fi
exit $fail
