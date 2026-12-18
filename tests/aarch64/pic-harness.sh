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
# then liboth.so), and as a PIE that dlopens libgen.so, all three -z lazy (and none BIND_NOW).
# Every requested variant must be there, with all three executables, and pass all six runs,
# each reporting exactly the number of checks this script computes from the generator's
# inventories (own.txt, weak.txt). The inventories must list every own symbol and undefined
# weak reference of gen.o, and variant 0's must be exactly every combination. Every linked output (liblate.so and the
# protected-symbol executables included) must have no TEXTREL (readelf must succeed) and its
# ELF kind (ET_EXEC for -no-pie, ET_DYN with DF_1_PIE for -pie, ET_DYN without it for
# -shared). gen.o must define each own symbol with its binding and visibility, and have each
# undefined weak reference undefined, weak and with its visibility. libgen.so must itself need
# liboth.so (DT_NEEDED); its dynamic symbols must be the own symbols of default and protected
# visibility, each with that visibility and binding, and no hidden one; a hidden undefined weak
# reference must be neither a dynamic symbol nor relocated against, and a default one a
# dynamic undefined weak symbol with a GLOB_DAT; every import with an address accessor must
# have a GLOB_DAT; it must have an R_AARCH64_GLOB_DAT (the address accessors' GOT slot) and a
# symbolic R_AARCH64_ABS64 (the lx_ptrs word) against each preemptible own symbol, and an
# R_AARCH64_JUMP_SLOT against each preemptible own function and each external function it
# calls (the generated `bl`s go through the PLT); no GOT or PLT relocation against a
# non-preemptible own symbol, and no dynamic relocation at all against a hidden one (a
# protected one's lx_ptrs word may stay a symbolic ABS64, which the loader binds locally). The
# executables must pass every check and print their count of checks, with lazy and with eager
# (LD_BIND_NOW) binding (in the dlopen PIE a probe, lazy.c and late.c, checks that the lazy run
# really binds libgen.so's PLT slot at the first call, and libgen.so must not be BIND_NOW).
# Variant 0 must have both protected-symbol programs. An executable needing a copy
# relocation of protected data or a canonical PLT entry of a protected function: linked
# -no-pie, ld must refuse it with its diagnostic (step 19.0's probes: 2.42, 2.45.1 and 2.46
# alike, so that a binutils change fails loudly); linked -pie (GCC's code reaches both through
# the GOT), it must link and its accesses agree (it prints `lx-prot ok NAME` only then). Each
# probe must exist exactly when own.txt has such a symbol, refer to it, and ld's refusal must
# name it.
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
  local dyn
  dyn=$(readelf -dW "$1" 2>&1) || { note "readelf -dW $1 fails: $(head -2 <<< "$dyn")"; return; }
  if grep -q TEXTREL <<< "$dyn"; then note "$1 has TEXTREL"; fi
}
nrun=0; nchecks=0
# Run with lazy and with eager (LD_BIND_NOW) PLT binding; the program is told which, for its
# lazy-binding probe (lazy.c, late.c). Under QEMU, LD_BIND_NOW reaches the guest's loader
# through the environment, as natively.
run() {
  local now bind s k want=$2
  for now in "" 1; do
    if [ -n "$now" ]; then bind=eager; else bind=lazy; fi
    s=0
    LD_BIND_NOW=$now timeout "$timeout_s" ${ex[@]+"${ex[@]}"} ./"$1" "$bind" > "$1.out" 2>&1 || s=$?
    if [ $s -eq 0 ]; then
      # Exactly one line `ok N checks`, with N the count this script expects (`expected`): a
      # run that exits 0 without it, or with fewer checks, did not run them all.
      k=$(sed -n 's/^ok \([0-9][0-9]*\) checks$/\1/p' "$1.out")
      if [[ $k =~ ^[0-9]+$ ]] && [ "$k" -eq "$want" ]; then nrun=$((nrun + 1)); nchecks=$((nchecks + k))
      else note "$1 exits 0 reporting '${k:-no}' checks, expected $want (LD_BIND_NOW=$now):"; head -5 "$1.out"; fi
    elif [ $s -eq 124 ]; then note "$1 timed out after ${timeout_s}s (LD_BIND_NOW=$now)"
    else note "$1 fails (LD_BIND_NOW=$now, status $s):"; head -20 "$1.out"; fi
  done
}
# elftype FILE: exec (ET_EXEC), pie (ET_DYN with DF_1_PIE), shared (ET_DYN without it), or
# what readelf says otherwise; fails when readelf does.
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
# isa KIND FILE...: each FILE is a KIND output.
isa() {
  local k=$1 f t; shift
  for f in "$@"; do
    t=$(elftype "$f") || { note "readelf -hW/-dW $f fails"; continue; }
    [ "$t" = "$k" ] || note "$f: ELF output kind $t, expected $k"
  done
}
# expected DLOPEN: the number of checks main.c must run, computed here from own.txt and
# weak.txt by this script's own formula (not from main.c, so that a generator that drops
# comparisons from main.c is caught). Per own symbol: its two accesses, the address against C's,
# the lx_ptrs word, and where C can see it its value through C (and for a function a direct
# call, except a library-only one in the dlopen build); per own data symbol the store and its
# reload, and C's view of the store where there is one. Per weak reference: the address, the
# word, and the load or call when present (the skipped call when an absent function). The
# rest: lx_int_present, the externals (lx_exe_data, lx_oth_data: 4; environ: 3; lx_exe_fn,
# lx_oth_fn: 3), strlen (4), and in the dlopen build the lazy-binding probe (2).
expected() {
  awk -v dl="$1" '
    FILENAME == "own.txt" {
      c = 4
      if ($5 != "none" || $3 != "hidden") c += ($2 == "func") ? 1 + (dl == 0 || $5 != "none") : 1
      if ($2 == "data") c += 1 + (($3 == "default" || ($5 == "none" && $3 == "protected")) || $5 != "none")
      n += c; next }
    FILENAME == "weak.txt" { n += ($4 == "absent") ? 2 + ($2 == "func") : 3; next }
    END { print n + 1 + 17 + 4 + (dl ? 2 : 0) }' own.txt weak.txt
}
# The exhaustive variant's inventories, which the generator must not shrink: every own-symbol
# combination of kind, visibility, binding and interposer, and every weak-reference case.
v0own=$(for k in data func; do for vis in default protected hidden; do for b in global weak; do
  for i in none exe lib both; do echo "$k $vis $b $i"; done; done; done; done | sort)
v0weak=$(for k in data func; do printf '%s\n' "$k default absent" "$k default exe" "$k default oth" "$k hidden absent"; done | sort)
nprot=0; nprotok=0; nrel=0; nweak=0
cflags=(-O1 -w -Wl,-z,text)
# Every requested variant, by index: a missing one is a failure, not a skipped one.
for ((i = 0; i < count; i++)); do
  v=v$i; d=$tmp/$v
  [ -d "$d" ] || { note "the generator wrote no $d"; continue; }
  cd "$d" || exit 2
  if ! as --fatal-warnings gen.s -o gen.o 2> as.err; then note "as rejects gen.s"; head -5 as.err; continue; fi
  if ! { cc "${cflags[@]}" -fPIC -shared -o liboth.so oth.c &&
      cc "${cflags[@]}" -fPIC -shared -o libint.so int.c &&
      cc "${cflags[@]}" -fPIC -shared -o liblate.so late.c &&
      cc "${cflags[@]}" -fPIC -c -o lazy.o lazy.c &&
      cc "${cflags[@]}" -Wl,-z,lazy -shared -o libgen.so gen.o lazy.o -L. -Wl,--no-as-needed -loth; } 2> ld.err; then
    note "linking the libraries failed"; head -5 ld.err; continue
  fi
  libs=(-L. -Wl,--no-as-needed -lint -lgen -loth -ldl -Wl,-rpath,"$d")
  # The drivers are linked -z lazy too (Ubuntu's gcc makes a PIE BIND_NOW by default), so that
  # the lazy run really binds their own PLT slots lazily.
  cc "${cflags[@]}" -Wl,-z,lazy -fno-pie -no-pie -o nopie main.c "${libs[@]}" 2> nopie.err ||
    { note "linking nopie failed"; head -5 nopie.err; }
  cc "${cflags[@]}" -Wl,-z,lazy -fPIE -pie -o pie main.c "${libs[@]}" 2> pie.err ||
    { note "linking pie failed"; head -5 pie.err; }
  cc "${cflags[@]}" -Wl,-z,lazy -fPIE -pie -DLX_DLOPEN -Wl,--export-dynamic -o piedl main.c \
    -L. -Wl,--no-as-needed -lint -loth -ldl -Wl,-rpath,"$d" 2> piedl.err ||
    { note "linking piedl failed"; head -5 piedl.err; }
  for f in libgen.so libint.so liboth.so liblate.so nopie pie piedl; do [ -e "$f" ] && notextrel "$f"; done
  isa shared libgen.so libint.so liboth.so liblate.so
  for f in nopie pie piedl; do
    [ -e "$f" ] || continue
    if [ $f = nopie ]; then isa exec $f; else isa pie $f; fi
    readelf -dW "$f" | grep -qE 'BIND_NOW|FLAGS.*NOW' && note "$f is BIND_NOW"
  done
  # libint.so comes before libgen.so in the load order.
  needed=$(readelf -dW nopie | sed -n 's/.*Shared library: \[\(lib[a-z]*\)\.so\].*/\1/p' | tr '\n' ' ')
  case $needed in *"libint libgen liboth"*) ;; *) note "nopie needs: $needed" ;; esac
  # libgen.so itself needs liboth.so (the executables need it too, so a run would not show it).
  if dyn=$(readelf -dW libgen.so 2>&1); then
    grep -qF 'Shared library: [liboth.so]' <<< "$dyn" || note "libgen.so does not need liboth.so"
  else note "readelf -dW libgen.so fails"; fi
  [ -s own.txt ] || note "no own.txt"
  # libgen.so's dynamic symbols (defined, without the version) and their visibility: exactly
  # the own symbols that are not hidden, each with its visibility.
  readelf --dyn-syms -W libgen.so | awk '$1 ~ /^[0-9]+:$/ && NF >= 8 { sub(/@.*/, "", $8); print $8, $6, $5, $7 }' > alldyn.txt ||
    note "readelf --dyn-syms libgen.so fails"
  awk '$4 != "UND"' alldyn.txt > dynsyms.txt
  # gen.o's symbol table (name, visibility, binding, section index): it keeps each definition's
  # binding and visibility, which the shared-library link may localize.
  readelf -sW gen.o | awk '$1 ~ /^[0-9]+:$/ && NF >= 8 { print $8, $6, $5, $7 }' > objsyms.txt ||
    note "readelf -sW gen.o fails"
  # The inventories against gen.o: every own symbol gen.o defines (`lx_s<N>`) is in own.txt,
  # and every undefined weak reference of gen.o in weak.txt, so the lists the checks below
  # walk cannot shrink; variant 0's are exactly every combination.
  [ -e weak.txt ] || note "no weak.txt"
  # unlisted LIST: the names on stdin that LIST does not have.
  unlisted() { awk 'NR == FNR { l[$1] = 1; next } !l[$1] { print $1 }' "$1" - | tr '\n' ' '; }
  m=$(awk '$4 != "UND" && $1 ~ /^lx_s[0-9]+$/' objsyms.txt | unlisted own.txt)
  [ -z "$m" ] || note "own.txt does not list gen.o's own symbols $m"
  m=$(awk '$4 == "UND" && $3 == "WEAK"' objsyms.txt | unlisted weak.txt)
  [ -z "$m" ] || note "weak.txt does not list gen.o's undefined weak references $m"
  if [ "$v" = v0 ]; then
    [ "$(cut -d' ' -f2- own.txt | awk '{ print $1, $2, $3, $4 }' | sort)" = "$v0own" ] ||
      note "variant 0's own.txt is not exactly every combination of kind, visibility, binding and interposer"
    [ "$(cut -d' ' -f2- weak.txt | sort)" = "$v0weak" ] ||
      note "variant 0's weak.txt is not exactly every weak-reference case"
  fi
  # Dynamic relocations of libgen.so (type and symbol, without the version).
  readelf -rW libgen.so | awk 'NF >= 5 && $1 ~ /^[0-9a-f]+$/ { sub(/@.*/, "", $5); print $3, $5 }' > rels.txt ||
    note "readelf -rW libgen.so fails"
  has() { grep -qE "^$1 $2\$" rels.txt; }
  while read -r s k vis bind interp; do
    nrel=$((nrel + 1))
    case $interp in none|exe|lib|both) ;; *) note "own.txt: bad interposer for $s: '$interp'" ;; esac
    got=$(awk -v s="$s" '$1 == s { print $2 }' dynsyms.txt)
    # The definition in gen.o: defined, with the expected binding and visibility.
    want="${vis^^} ${bind^^}"
    o=$(awk -v s="$s" '$1 == s && $4 != "UND" { print $2, $3 }' objsyms.txt)
    [ "$o" = "$want" ] || note "$s: gen.o defines it as '${o:-nothing}', expected $want"
    # An exported one keeps its binding in libgen.so's dynamic symbols too.
    if [ -n "$got" ]; then
      b=$(awk -v s="$s" '$1 == s { print $3 }' dynsyms.txt)
      [ "$b" = "${bind^^}" ] || note "$s: libgen.so's dynamic symbol has binding $b, expected ${bind^^}"
    fi
    case $vis in
      default) [ "$got" = DEFAULT ] || note "$s: default visibility, but libgen.so's dynamic symbol is '${got:-absent}'"
        # A preemptible own symbol: a GOT slot the loader binds, a symbolic word, and for a
        # function the PLT slot of the generated `bl`.
        has R_AARCH64_GLOB_DAT "$s" || note "no GLOB_DAT against preemptible $s"
        has R_AARCH64_ABS64 "$s" || note "no symbolic ABS64 against preemptible $s"
        [ "$k" = data ] || has R_AARCH64_JUMP_SLOT "$s" || note "no JUMP_SLOT against preemptible function $s" ;;
      protected|hidden)
        if [ $vis = protected ]; then [ "$got" = PROTECTED ] || note "$s: protected, but libgen.so's dynamic symbol is '${got:-absent}'"
        else [ -z "$got" ] || note "$s: hidden, but libgen.so exports it ($got)"
          grep -qE " $s\$" rels.txt && note "a dynamic relocation against hidden $s: $(grep -E " $s\$" rels.txt | head -1)"
        fi
        grep -qE "^R_AARCH64_(GLOB_DAT|JUMP_SLOT) $s\$" rels.txt &&
          note "GOT or PLT relocation against non-preemptible $s" ;;
      *) note "own.txt: bad line: $s $k $vis $bind" ;;
    esac
  done < own.txt
  # The undefined weak references: undefined and weak in gen.o, with their visibility. A hidden
  # one is resolved by ld (to 0) and must not reach libgen.so's dynamic symbols or relocations;
  # a default one stays a dynamic undefined weak symbol, bound through the GOT.
  while read -r s k vis where; do
    nweak=$((nweak + 1))
    o=$(awk -v s="$s" '$1 == s { print $2, $3, $4 }' objsyms.txt)
    [ "$o" = "${vis^^} WEAK UND" ] || note "$s: gen.o has it as '${o:-nothing}', expected ${vis^^} WEAK UND"
    dy=$(awk -v s="$s" '$1 == s { print $2, $3, $4 }' alldyn.txt)
    case $vis in
      hidden)
        [ -z "$dy" ] || note "hidden weak reference $s is a dynamic symbol of libgen.so ($dy)"
        grep -qE " $s\$" rels.txt && note "a dynamic relocation against hidden weak reference $s" ;;
      default)
        [ "$dy" = "DEFAULT WEAK UND" ] || note "weak reference $s: libgen.so's dynamic symbol is '${dy:-absent}', expected DEFAULT WEAK UND"
        has R_AARCH64_GLOB_DAT "$s" || note "no GLOB_DAT against weak reference $s" ;;
      *) note "weak.txt: bad line: $s $k $vis $where" ;;
    esac
  done < weak.txt
  # Nothing else exported but the accessors, lx_ptrs, lazy.c's functions and the section
  # symbols AArch64's ld puts in .dynsym (.init, .data).
  awk 'NR == FNR { own[$1] = 1; next } !own[$1] && $1 !~ /^(\.[a-z_.]+|lx_(ptrs|late|lazy_probe)|(lx_.*|environ)_(addr|load|call))$/' \
    own.txt dynsyms.txt | grep . > extra-syms.txt && note "libgen.so exports unexpected symbols: $(tr '\n' ' ' < extra-syms.txt)"
  # The external functions the library calls with `bl`, through its PLT; and every import with
  # an address or load accessor, through its GOT slot.
  for f in lx_exe_fn lx_oth_fn strlen; do has R_AARCH64_JUMP_SLOT $f || note "no JUMP_SLOT for the call to $f"; done
  for f in lx_exe_data lx_exe_fn lx_oth_data lx_oth_fn environ strlen; do
    has R_AARCH64_GLOB_DAT $f || note "no GLOB_DAT for the import $f"
  done
  # The lazy-binding probe calls lx_late through a PLT slot, and libgen.so is not BIND_NOW.
  has R_AARCH64_JUMP_SLOT lx_late || note "no JUMP_SLOT for lx_late"
  grep -qE 'BIND_NOW|FLAGS.*NOW' <<< "${dyn:-}" && note "libgen.so is BIND_NOW"
  # All three executables, each run twice (lazy and eager): six runs per variant.
  r0=$nrun
  for e in nopie pie piedl; do
    if [ $e = piedl ]; then want=$(expected 1); else want=$(expected 0); fi
    if [ -x "$e" ]; then run "$e" "$want"; else note "no executable $e"; fi
  done
  [ $((nrun - r0)) -eq 6 ] || note "$((nrun - r0)) of the 6 runs of the executables passed"

  # A copy relocation of protected data, or a canonical PLT entry of a protected function, would
  # escape the library's own direct references. -no-pie: ld refuses both (step 19.0). -pie:
  # GCC's code goes through the GOT, so the link succeeds and the accesses must agree.
  # Each probe exists exactly when own.txt has a protected symbol of its kind that nothing
  # interposes (the first one), and refers to it: prot-data.c stores to that object, prot-fn.c
  # takes that function's address. (Variant 0 has both, by its pinned own.txt.)
  for c in prot-data.c prot-fn.c; do
    if [ $c = prot-data.c ]; then k=data; else k=func; fi
    n=$(awk -v k=$k '$2 == k && $3 == "protected" && $5 == "none" { print $1; exit }' own.txt)
    if [ -z "$n" ]; then [ -e "$c" ] && note "$c exists, but own.txt has no protected $k without an interposer"; continue; fi
    [ -e "$c" ] || { note "no $c for the protected $k $n"; continue; }
    if [ $k = data ]; then grep -qF "extern long $n;" "$c" && grep -qF "{ $n = 5;" "$c"
    else grep -qF "extern long $n(void);" "$c" && grep -qF "(void *)&$n)" "$c"; fi ||
      note "$c does not refer to the protected $k $n"
  done
  for c in prot-*.c; do
    [ -e "$c" ] || continue
    if [ $c = prot-data.c ]; then k=data; else k=func; fi
    n=$(awk -v k=$k '$2 == k && $3 == "protected" && $5 == "none" { print $1; exit }' own.txt)
    for pie in -no-pie -pie; do
      b=${c%.c}$pie
      # `--no-as-needed`, as for the executables above: with Ubuntu's defaults (`--as-needed`,
      # and `--enable-new-dtags`, whose RUNPATH does not apply to libgen.so's own dependency)
      # the loader would not find liboth.so.
      if cc "${cflags[@]}" "${pie/-/-f}" "$pie" -o "$b" "$c" -L. -Wl,--no-as-needed -lgen -loth \
          -Wl,-rpath,"$d" 2> "$b.err"; then
        if [ "$pie" = -no-pie ]; then
          note "$b links: ld no longer refuses a copy relocation or canonical PLT entry of a protected symbol (step 19.0)"
        else isa pie "$b"; fi
        notextrel "$b"
        # The program prints its marker only after its comparisons succeed.
        s=0; timeout "$timeout_s" ${ex[@]+"${ex[@]}"} ./"$b" > "$b.out" 2>&1 || s=$?
        if [ $s -eq 0 ] && grep -qx "lx-prot ok $n" "$b.out"; then nprotok=$((nprotok + 1))
        elif [ $s -eq 0 ]; then note "$b exits 0 without its marker:"; head -5 "$b.out"
        else note "$b links, and its accesses disagree with the library's (status $s):"; head -5 "$b.out"; fi
      elif [ "$pie" = -no-pie ]; then
        # ld must refuse it for that symbol.
        grep -F "protected" "$b.err" | grep -qF "\`$n'" || { note "$b fails to link, but not for the protected $n:"; head -3 "$b.err"; }
        nprot=$((nprot + 1))
      else note "$b fails to link:"; grep -v collect2 "$b.err" | head -3; fi
    done
  done
done
if [ $fail -eq 0 ]; then
  echo "a64-pic-harness: ok ($mode, seed $seed: $count variants, $nrun runs of the executables, $nchecks checks; no TEXTREL; $nrel own symbols' and $nweak weak references' symbols and dynamic relocations checked; $nprot protected-symbol -no-pie links refused by ld, $nprotok -pie links agree)"
fi
exit $fail
