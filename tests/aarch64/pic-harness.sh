#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 PIC and interposition harness (milestone 19, step 19.9; PLAN.md, *Testing*,
# "PIC"; generator tests/A64PicHarness.lean), the AArch64 counterpart of tests/pic-harness.sh;
# thread-local data since milestone 20 (step 20.12).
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
# then liboth.so), and as a PIE that dlopens libgen.so, all three -z lazy (and none bound at
# load time).
# Every requested variant must be there, with all three executables, and pass all six runs, each
# reporting exactly the number of checks this script computes from the generator's inventories
# (own.txt, weak.txt). The inventories must list every own symbol, undefined weak reference and
# weak name of gen.o, and variant 0's must be exactly every combination. Every linked output
# (liblate.so and the protected-symbol executables included) must be its kind in the loader's
# view (tests/aarch64/elf_view.py: a dynamic executable for -no-pie, a PIE for -pie, a shared
# library for -shared), with no TEXTREL; libgen.so's loader relocation tables must be exactly the
# sections whose dump the checks read (rels), and its TLS rows, counted, the loader tables'. gen.o must define each own symbol with its binding, visibility and ELF type, and
# have each undefined weak reference undefined, weak and with its visibility. Every fixture
# symbol's provider is pinned: main.c, libint.so, liboth.so and liblate.so must define exactly the
# interposers, weak references and fixed externals (lx_exe_*, lx_int_present, lx_oth_*, lx_late)
# the inventories and the script put there, each with its binding (an interposer's from own.txt,
# variant 0's its symbol's own; every other one global), libgen.so must import exactly the fixed
# externals and default weak references, and each linked executable must export the executable's,
# with their bindings, (the -no-pie and -pie drivers are linked with --export-dynamic-symbol for
# its interposers). In the -no-pie one the executable's definitions of weak references (strong
# definitions, reached through libgen.so's weak references) are linked at 4 GiB (.lxhi), so the
# first one's address, which must be there, has a zero low half. libgen.so must
# itself need liboth.so (DT_NEEDED); among its own definitions, exactly those of default and
# protected visibility must be dynamic symbols, each with that visibility and binding, and besides
# them exactly lx_ptrs, the accessors (by their names, derived from the inventories), lazy.c's
# functions and ld's section symbols; a hidden undefined weak reference must be neither a dynamic
# symbol nor relocated against, and a default one a dynamic undefined weak symbol with a GLOB_DAT;
# every import with an address accessor must have a GLOB_DAT; it must have an R_AARCH64_GLOB_DAT
# (the address accessors' GOT slot) and a symbolic R_AARCH64_ABS64 (the lx_ptrs word) against each
# preemptible own symbol but a thread-local one, and an R_AARCH64_JUMP_SLOT against each
# preemptible own function and each external function it calls (the generated `bl`s go through
# the PLT); for a thread-local own symbol exactly one R_AARCH64_TLSDESC, against the symbol when it
# is default or protected (the loader binds a protected one locally), with no symbol and its
# offset in the TLS segment as the addend when it is hidden, and one against each thread-local
# import, and no other TLS dynamic relocation. Every lowering choice
# is pinned in gen.o: its .text relocations must be exactly each accessor's sequence, inside it
# (the GOT pair for an indirect name, adrp and a :lo12: for a protected or hidden own one, the
# scaled :lo12: load exactly where the generator asks for it (an even own.txt index), a CALL26 for
# a call but a weak reference's, which goes through the GOT, the four TLSDESC relocations of the
# descriptor sequence for a thread-local symbol), and its .data ones exactly lx_ptrs'
# ABS64 words, every addend 0; and every instruction of its .text (objdump, targets and move-wide
# immediates abstracted) exactly the own functions' and accessors' sequences, every operand
# 64-bit, the nullable call's `cbz x16` skipping just its `blr`; and all of gen.o against this
# script's own model (objdump --disassemble-zeroes, objcopy, readelf): its section headers
# (type, flags, entry size, link, info, alignment, address), every word of .text (move-wide
# immediates and adrp/ldr/add operands included), the bytes of .data, .rodata and .tdata (there
# exactly when the library defines thread-local data), every symbol's
# whole symtab entry (section, value, size, type, binding, visibility; local mapping and section
# symbols included), every relocation's offset (.rela.text at the model's relocated words,
# .rela.data at lx_ptrs' entries, .rela.eh_frame one PREL32 per FDE against .text at its
# function), and the CIE and every FDE (a leaf's with no CFA instructions); its GOT and PLT
# inventory exact (per symbol the number of GLOB_DAT and JUMP_SLOT relocations, no COPY; a
# default weak function has a JUMP_SLOT exactly when liboth.so provides it, and the crt names at
# most one of each); no GOT or PLT relocation against a non-preemptible own symbol, and no
# dynamic relocation at all against a hidden one (a protected one's lx_ptrs word may stay a
# symbolic ABS64, which the loader binds locally), and each lx_ptrs word's relocation must be at
# its own entry. The executables must pass every check
# and print their count of checks, with lazy and with eager (LD_BIND_NOW) binding (in the dlopen
# PIE a probe, lazy.c and late.c, checks that the lazy run really binds libgen.so's PLT slot at
# the first call, and libgen.so must not be BIND_NOW). Variant 0 must have both protected-symbol
# programs. An executable needing a copy relocation of protected data or a canonical PLT entry of
# a protected function: linked -no-pie, ld must refuse it with its diagnostic ("copy relocation
# against non-copyable protected symbol" and the name) (step 19.0's probes: 2.42, 2.45.1 and 2.46
# alike, so that a binutils change fails loudly); linked -pie (GCC's code reaches both through the
# GOT), it must link and its accesses agree (it prints `lx-prot ok NAME` only then). Each probe
# must exist exactly when own.txt has such a symbol, refer to it, and ld's refusal must name it.
set -uo pipefail
# The tools' messages are parsed, so in the C locale.
export LC_ALL=C
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
tools="as ld readelf objdump objcopy"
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
view=$PWD/tests/aarch64/elf_view.py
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
# ldran LOG: the link traced in LOG (`gcc -v -Wl,-v`: collect2's ld command line and ld's
# version) ran exactly one ld, of the version of the ld on PATH (the one this run reports), and
# with LXA_A64_PIC_DIR that directory's, by path; so every verdict on libgen.so and the
# executables is that ld's.
ldref=$(ld -v | head -1)
ldran() {
  local ran ver
  ran=$(awk '$1 ~ /(^|\/)ld$/ { print $1 }' "$1" | sort -u)
  ver=$(grep -E '^GNU ld' "$1" | sort -u)
  [ -n "$ran" ] && [ "$(wc -l <<< "$ran")" -eq 1 ] && [ "$ver" = "$ldref" ] &&
    { [ -z "${LXA_A64_PIC_DIR:-}" ] || [ "$(cd "$(dirname "$ran")" && pwd -P)/ld" = "$LXA_A64_PIC_DIR/ld" ]; } && return 0
  note "$1: the link ran ld '${ran:-none}' ($ver), not ${LXA_A64_PIC_DIR:+$LXA_A64_PIC_DIR/ld, }$ldref"; return 1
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
# isa KIND FILE [RULE...]: FILE is a KIND image in the loader's view (tests/aarch64/elf_view.py
# check: exec a dynamic -no-pie executable, pie a PIE, shared a shared library; no TEXTREL in
# any), with the RULEs (lazy: not bound at load time; needs=LIB: a DT_NEEDED LIB).
isa() {
  local v
  v=$(python3 -I "$view" check "$2" "$1" "${@:3}" 2>&1) || note "$(tr '\n' ' ' <<< "$v")"
}
# expected DLOPEN: the number of checks main.c must run, computed here from own.txt and
# weak.txt by this script's own formula (not from main.c, so that a generator that drops
# comparisons from main.c is caught). Per own symbol: its two accesses, the address against C's,
# the lx_ptrs word, and where C can see it its value through C (and for a function a direct
# call, except a library-only one in the dlopen build), and for an interposed default one the
# library's own definition through its handle; a thread-local one has one access (its value
# through its address) and no lx_ptrs word; per own data symbol the store and its
# reload, and C's view of the store where there is one. Per weak reference: the address, the
# word, and the load or call when present (the skipped call when an absent function), and a
# present function's call through its address. The rest: lx_int_present, the externals
# (lx_exe_data, lx_oth_data: 4; environ: 3; lx_exe_fn, lx_oth_fn: 4, with the call through the
# address; lx_exe_tls, lx_oth_tls: 2), strlen (4), and in the dlopen build the lazy-binding
# probe (2).
expected() {
  awk -v dl="$1" '
    FILENAME == "own.txt" {
      c = (($2 == "tls") ? 2 : 4) + ($3 == "default" && $5 != "none")
      if ($5 != "none" || $3 != "hidden") c += ($2 == "func") ? 1 + (dl == 0 || $5 != "none") : 1
      if ($2 == "data") c += 1 + (($3 == "default" || ($5 == "none" && $3 == "protected")) || $5 != "none")
      n += c; next }
    FILENAME == "weak.txt" { n += ($4 == "absent") ? 2 + ($2 == "func") : 3 + ($2 == "func"); next }
    END { print n + 1 + 19 + 4 + 4 + (dl ? 2 : 0) }' own.txt weak.txt
}
# The exhaustive variant's inventories, which the generator must not shrink: every own-symbol
# combination of kind, visibility, binding and interposer, and every weak-reference case.
v0own=$(for k in data func tls; do for vis in default protected hidden; do for b in global weak; do
  for i in none exe lib both; do echo "$k $vis $b $i"; done; done; done; done | sort)
v0weak=$(for k in data func; do printf '%s\n' "$k default absent" "$k default exe" "$k default oth" "$k hidden absent"; done | sort)
nprot=0; nprotok=0; nrel=0; nweak=0; ntlsrel=0; npctl=0
cflags=(-O1 -w -Wl,-z,text)
# Every requested variant, by index: a missing one is a failure, not a skipped one.
for ((i = 0; i < count; i++)); do
  v=v$i; d=$tmp/$v
  [ -d "$d" ] || { note "the generator wrote no $d"; continue; }
  cd "$d" || exit 2
  if ! as --fatal-warnings gen.s -o gen.o 2> as.err; then note "as rejects gen.s"; head -5 as.err; continue; fi
  # gen.o must carry the printer's stack note (elf_view.py stacknote: one empty .note.GNU-stack, no flags).
  sv=$(python3 -I "$view" stacknote gen.o 2>&1) || note "$(tr '\n' ' ' <<< "$sv")"
  if ! { cc "${cflags[@]}" -fPIC -shared -o liboth.so oth.c &&
      cc "${cflags[@]}" -fPIC -shared -o libint.so int.c &&
      cc "${cflags[@]}" -fPIC -shared -o liblate.so late.c &&
      cc "${cflags[@]}" -fPIC -c -o lazy.o lazy.c &&
      cc -v -Wl,-v "${cflags[@]}" -Wl,-z,lazy -shared -o libgen.so gen.o lazy.o -L. -Wl,--no-as-needed -loth > gen-ld.log 2>&1; } 2> ld.err; then
    note "linking the libraries failed"; head -5 ld.err; grep -E 'error|undefined' gen-ld.log | head -3; continue
  fi
  ldran gen-ld.log || continue
  libs=(-L. -Wl,--no-as-needed -lint -lgen -loth -ldl -Wl,-rpath,"$d")
  # The drivers are linked -z lazy too (Ubuntu's gcc makes a PIE BIND_NOW by default), so that
  # the lazy run really binds their own PLT slots lazily. The executable's interposers are
  # exported, so that the loader sees them even where nothing refers to them dynamically (an
  # interposer of a protected or hidden symbol, which the library must not reach); the dlopen
  # PIE exports everything.
  xexp=()
  for n in $(awk '$5 == "exe" || $5 == "both" { print $1 }' own.txt); do xexp+=("-Wl,--export-dynamic-symbol=$n"); done
  # The executable's (strong) definitions of weak functions (in .lxhi) start at 4 GiB in nopie,
  # so the first one's address has a zero low half (without unwind tables, whose PREL32 would not reach it; main.c does not
  # unwind).
  cc "${cflags[@]}" -Wl,-z,lazy -fno-pie -no-pie -fno-asynchronous-unwind-tables -fno-unwind-tables \
    -Wl,--section-start=.lxhi=0x100000000 ${xexp[@]+"${xexp[@]}"} \
    -v -Wl,-v -o nopie main.c "${libs[@]}" > nopie.err 2>&1 ||
    { note "linking nopie failed"; grep -E 'error|undefined' nopie.err | head -5; }
  cc "${cflags[@]}" -Wl,-z,lazy -fPIE -pie ${xexp[@]+"${xexp[@]}"} -v -Wl,-v -o pie main.c "${libs[@]}" > pie.err 2>&1 ||
    { note "linking pie failed"; grep -E 'error|undefined' pie.err | head -5; }
  cc "${cflags[@]}" -Wl,-z,lazy -fPIE -pie -DLX_DLOPEN -Wl,--export-dynamic -v -Wl,-v -o piedl main.c \
    -L. -Wl,--no-as-needed -lint -loth -ldl -Wl,-rpath,"$d" > piedl.err 2>&1 ||
    { note "linking piedl failed"; grep -E 'error|undefined' piedl.err | head -5; }
  for e in nopie pie piedl; do [ -e "$e" ] && { ldran "$e.err" || rm -f "$e"; }; done
  # libgen.so is -z lazy (the lazy-binding probe calls lx_late through its PLT slot), itself
  # needs liboth.so (the executables need it too, so a run would not show it), and its loader
  # relocation tables are exactly the sections whose dump the checks below read (rels).
  isa shared libgen.so rels lazy needs=liboth.so
  for f in libint.so liboth.so liblate.so; do isa shared "$f"; done
  for f in nopie pie piedl; do
    [ -e "$f" ] || continue
    if [ $f = nopie ]; then isa exec $f lazy; else isa pie $f lazy; fi
  done
  # libint.so comes before libgen.so in the load order.
  needed=$(python3 -I "$view" show nopie | sed -n 's/^needed //p' | tr ' ' '\n' | sed -n 's/^\(lib[a-z]*\)\.so$/\1/p' | tr '\n' ' ')
  case $needed in *"libint libgen liboth"*) ;; *) note "nopie needs: $needed" ;; esac
  [ -s own.txt ] || note "no own.txt"
  # libgen.so's dynamic symbols (defined, without the version) and their visibility: exactly
  # the own symbols that are not hidden, each with its visibility.
  readelf --dyn-syms -W libgen.so | awk '$1 ~ /^[0-9]+:$/ && NF >= 8 { sub(/@.*/, "", $8); print $8, $6, $5, $7, $4 }' > alldyn.txt ||
    note "readelf --dyn-syms libgen.so fails"
  awk '$4 != "UND"' alldyn.txt > dynsyms.txt
  # gen.o's symbol table (name, visibility, binding, section index, type): it keeps each
  # definition's binding and visibility, which the shared-library link may localize.
  readelf -sW gen.o | awk '$1 ~ /^[0-9]+:$/ && NF >= 8 { print $8, $6, $5, $7, $4 }' > objsyms.txt ||
    note "readelf -sW gen.o fails"
  # The inventories against gen.o: every own symbol gen.o has (`lx_s<N>`) is in own.txt, and
  # every undefined weak reference and every `lx_w<N>` of gen.o in weak.txt (whatever their
  # binding), so the lists the checks below walk cannot shrink; variant 0's are exactly every
  # combination.
  [ -e weak.txt ] || note "no weak.txt"
  # unlisted LIST: the names on stdin that LIST does not have. LIST is read in BEGIN, not as
  # the first of two inputs (`NR == FNR` holds throughout the second one when the first is
  # empty, which would make an empty LIST list everything).
  unlisted() {
    awk -v f="$1" 'BEGIN { while ((getline x < f) > 0) { split(x, a, " "); l[a[1]] = 1 } }
      NF && !l[$1] { print $1 }' | tr '\n' ' '
  }
  m=$(awk '$1 ~ /^lx_s[0-9]+$/' objsyms.txt | unlisted own.txt)
  [ -z "$m" ] || note "own.txt does not list gen.o's own symbols $m"
  m=$(awk '($4 == "UND" && $3 == "WEAK") || $1 ~ /^lx_w[0-9]+$/' objsyms.txt | unlisted weak.txt)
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
  while read -r s k vis bind interp _; do
    nrel=$((nrel + 1))
    case $interp in none|exe|lib|both) ;; *) note "own.txt: bad interposer for $s: '$interp'" ;; esac
    got=$(awk -v s="$s" '$1 == s { print $2 }' dynsyms.txt)
    # The definition in gen.o: defined, with the expected binding and visibility.
    want="${vis^^} ${bind^^}"
    o=$(awk -v s="$s" '$1 == s && $4 != "UND" { print $2, $3 }' objsyms.txt)
    [ "$o" = "$want" ] || note "$s: gen.o defines it as '${o:-nothing}', expected $want"
    # Its ELF type is its kind's.
    case $k in data) want=OBJECT ;; func) want=FUNC ;; tls) want=TLS ;; *) want="kind '$k'" ;; esac
    o=$(awk -v s="$s" '$1 == s && $4 != "UND" { print $5 }' objsyms.txt)
    [ "$o" = "$want" ] || note "$s: own $k, but gen.o's symbol has type '${o:-nothing}', expected $want"
    # An exported one keeps its binding in libgen.so's dynamic symbols too.
    if [ -n "$got" ]; then
      b=$(awk -v s="$s" '$1 == s { print $3 }' dynsyms.txt)
      [ "$b" = "${bind^^}" ] || note "$s: libgen.so's dynamic symbol has binding $b, expected ${bind^^}"
    fi
    case $vis in
      default) [ "$got" = DEFAULT ] || note "$s: default visibility, but libgen.so's dynamic symbol is '${got:-absent}'"
        # A preemptible own symbol: a GOT slot the loader binds, a symbolic word, and for a
        # function the PLT slot of the generated `bl`.
        # (A thread-local one: its descriptor, checked with the TLS relocations below.)
        if [ "$k" != tls ]; then
          has R_AARCH64_GLOB_DAT "$s" || note "no GLOB_DAT against preemptible $s"
          has R_AARCH64_ABS64 "$s" || note "no symbolic ABS64 against preemptible $s"
        fi
        [ "$k" != func ] || has R_AARCH64_JUMP_SLOT "$s" || note "no JUMP_SLOT against preemptible function $s" ;;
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
  # Every fixture's providers are pinned: the global definitions of each C fixture are exactly
  # the ones the inventories and the fixed externals put there, and nowhere else. main.c (in
  # both builds): the own symbols the executable interposes on (exe, both), the weak references
  # defined there (exe), lx_exe_data, lx_exe_fn and main. libint.so: the own symbols it
  # interposes on (lib, both) and lx_int_present. liboth.so: the weak references defined there
  # (oth), lx_oth_data and lx_oth_fn. liblate.so: lx_late. (libgen.so's are its exact exports,
  # below.) Each with its binding, its visibility (default) and its ELF type (the inventory's
  # kind: data OBJECT, func FUNC, tls TLS): an interposer's binding is own.txt's last column (weak or global;
  # variant 0's is its symbol's own binding, so both kinds of interposer are there), every
  # other definition global. A shared fixture's definitions are its dynamic symbols, so this
  # also checks that it exports them; each linked executable must export the executable's
  # (defined dynamic symbols of default visibility), so that the loader sees them.
  awk '!(($5 == "none" && $6 == "-") || ($5 != "none" && ($6 == "weak" || $6 == "global")))' own.txt |
    grep . > badbind.txt && note "own.txt: bad interposer binding: $(head -2 badbind.txt | tr '\n' ' ')"
  [ "$v" != v0 ] || ! awk '$5 != "none" && $6 != $4' own.txt | grep -q . ||
    note "variant 0's interposers do not have their symbols' bindings"
  # Each definition with its binding, visibility (default: C's interposers and externals all
  # are) and ELF type, the inventories' kind (data OBJECT, func FUNC, tls TLS).
  # interp WHERE...: the own symbols interposed in WHERE, with their interposers' binding.
  ty='function ty(k) { return k == "data" ? "OBJECT" : k == "func" ? "FUNC" : k == "tls" ? "TLS" : "kind " k }'
  interp() { awk -v w=" $* " "$ty"' index(w, " " $5 " ") { print $1, toupper($6), "DEFAULT", ty($2) }' own.txt; }
  # weakdef WHERE: the weak references defined in WHERE (exe or oth), global.
  weakdef() { awk -v w="$1" "$ty"' $4 == w { print $1, "GLOBAL DEFAULT", ty($2) }' weak.txt; }
  exeprov=$(interp exe both; weakdef exe
    printf '%s GLOBAL DEFAULT %s\n' lx_exe_data OBJECT lx_exe_fn FUNC lx_exe_tls TLS)
  # gdefs FILE [--dyn-syms]: FILE's defined global and weak symbols, with their binding,
  # visibility and type, sorted.
  gdefs() {
    readelf ${2:--s} -W "$1" | awk '$1 ~ /^[0-9]+:$/ && NF >= 8 && $7 != "UND" && $5 != "LOCAL" {
      sub(/@.*/, "", $8); print $8, $5, $6, $4 }' | sort
  }
  provides() {
    local what=$1 got=$2 want; want=$(sort <<< "$3")
    [ "$got" = "$want" ] || note "$what defines '$(echo $got)', expected '$(echo $want)'"
  }
  for e in nopie pie piedl; do
    [ -e "$e" ] || continue
    # Name and binding (an interposer's as own.txt says).
    got=$(readelf --dyn-syms -W $e | awk '$1 ~ /^[0-9]+:$/ && NF >= 8 && $7 != "UND" && $6 == "DEFAULT" { sub(/@.*/, "", $8); print $8 "@" $5 }')
    m=$(unlisted <(echo "$got") <<< "$(awk '{ print $1 "@" $2 }' <<< "$exeprov")")
    [ -z "$m" ] || note "$e does not export the executable's definitions with their bindings: $m"
  done
  # In nopie, the first function the executable defines for a weak reference is at 4 GiB (a zero low half).
  hi=$(awk '$2 == "func" && $4 == "exe" { print $1; exit }' weak.txt)
  if [ -n "$hi" ] && [ -e nopie ]; then
    a=$(readelf --dyn-syms -W nopie | awk -v s="$hi" '$1 ~ /^[0-9]+:$/ && NF >= 8 && $7 != "UND" { sub(/@.*/, "", $8) } $8 == s && $7 != "UND" { print $2; exit }')
    [ "${a:-}" = 0000000100000000 ] || note "nopie: $hi is at '${a:-nowhere}', not at 4 GiB"
  fi
  for dl in "" -DLX_DLOPEN; do
    if cc "${cflags[@]}" -fPIE $dl -c -o main$dl.o main.c 2> main$dl.err; then
      provides "main.c${dl:+ ($dl)}" "$(gdefs main$dl.o)" "$(echo "$exeprov"; echo main GLOBAL DEFAULT FUNC)"
    else note "main.c${dl:+ ($dl)} does not compile"; head -3 main$dl.err; fi
  done
  provides libint.so "$(gdefs libint.so --dyn-syms)" "$(interp lib both; echo lx_int_present GLOBAL DEFAULT OBJECT)"
  provides liboth.so "$(gdefs liboth.so --dyn-syms)" "$(weakdef oth; printf '%s GLOBAL DEFAULT %s\n' lx_oth_data OBJECT lx_oth_fn FUNC lx_oth_tls TLS)"
  provides liblate.so "$(gdefs liblate.so --dyn-syms)" "lx_late GLOBAL DEFAULT FUNC"
  # The providers' control (variant 0): libint.so built from int.c with its first thread-local
  # interposer of a symbol the executable interposes on too (`both`) not thread-local (its
  # `__thread` dropped; the executable's definition wins, so no run would see it) must differ
  # from its expected definitions at exactly that symbol's type, TLS for OBJECT.
  if [ "$v" = v0 ]; then
    n=$(awk '$2 == "tls" && $5 == "both" { print $1; exit }' own.txt)
    if [ -n "$n" ] && awk -v n="$n" '$0 ~ "^(__attribute__\\(\\(weak\\)\\) )?__thread long " n " = " { sub(/__thread /, ""); c++ } { print }
        END { exit c != 1 }' int.c > int-ctl.c && cc "${cflags[@]}" -fPIC -shared -o libint-ctl.so int-ctl.c; then
      isa shared libint-ctl.so
      d1=$(diff <({ interp lib both; echo lx_int_present GLOBAL DEFAULT OBJECT; } | sort) <(gdefs libint-ctl.so --dyn-syms) | grep '^[<>]' | sort)
      b=$(awk -v n="$n" '$1 == n { print toupper($6) }' own.txt)
      if [ "$d1" = "$(printf '< %s %s DEFAULT TLS\n> %s %s DEFAULT OBJECT' "$n" "$b" "$n" "$b")" ]; then npctl=$((npctl + 1))
      else note "libint.so with $n not thread-local does not differ from its definitions at exactly $n's type: $(tr '\n' ';' <<< "$d1")"; fi
    else note "the providers' control: no one thread-local interposer of a 'both' symbol in int.c to change, or libint-ctl.so does not build"; fi
  fi
  # libgen.so's own imports (its undefined lx_ names) are exactly the fixed externals, global,
  # and the default weak references, weak, each default. Each has the type ld gives it: the
  # definition's in liboth.so, which libgen.so is linked against (its data OBJECT, its
  # functions FUNC), and otherwise none (NOTYPE) but for the thread-local externals, which
  # their TLS relocations make TLS.
  provides "libgen.so (undefined)" "$(awk '$4 == "UND" && $1 ~ /^lx_/ { print $1, $3, $2, $5 }' alldyn.txt | sort)" \
    "$(printf '%s GLOBAL DEFAULT %s\n' lx_exe_data NOTYPE lx_exe_fn NOTYPE lx_oth_data OBJECT lx_oth_fn FUNC lx_exe_tls TLS lx_oth_tls TLS
      awk "$ty"' $3 == "default" { print $1, "WEAK DEFAULT", ($4 == "oth") ? ty($2) : "NOTYPE" }' weak.txt)"
  # lx_ptrs, entry by entry, in the generator's order (own symbols, the externals, the weak
  # references, strlen; derived here from the inventories): a symbolic R_AARCH64_ABS64 against
  # the entry's own name for a preemptible own symbol, an external and a default weak reference;
  # an R_AARCH64_RELATIVE to the symbol's address for a hidden own one; either for a protected
  # one; nothing for a hidden weak reference (ld resolves it to 0); no entry for a thread-local
  # symbol. No other relocation in it, and it is exactly that long.
  { awk '$2 != "tls" { print $1, ($3 == "hidden") ? "rel" : ($3 == "protected") ? "prot" : "sym" }' own.txt
    printf '%s sym\n' lx_exe_data lx_exe_fn lx_oth_data lx_oth_fn environ
    awk '{ print $1, ($3 == "hidden") ? "none" : "sym" }' weak.txt
    echo "strlen sym"; } > ptrs-want.txt
  readelf -sW libgen.so | awk '$1 ~ /^[0-9]+:$/ && NF >= 8 && $7 != "UND" { sub(/@.*/, "", $8); print $8, $2, $3 }' > libsyms.txt
  read -r pv ps < <(awk '$1 == "lx_ptrs" { print $2, $3; exit }' libsyms.txt)
  if [[ ${pv:-} =~ ^[0-9a-f]+$ ]] && [[ ${ps:-} =~ ^(0x[0-9a-f]+|[0-9]+)$ ]]; then
    declare -A at=()
    while read -r off t x; do
      o=$((16#$off - 16#$pv))
      [ $o -ge 0 ] && [ $o -lt $((ps)) ] || continue
      [ $((o % 8)) -eq 0 ] || note "lx_ptrs: $t at offset $o, not an entry"
      at[$((o / 8))]+="$t $x;"
    done < <(readelf -rW libgen.so | awk '$1 ~ /^[0-9a-f]+$/ && NF >= 4 {
      if ($3 == "R_AARCH64_RELATIVE") print $1, $3, $4; else { sub(/@.*/, "", $5); print $1, $3, $5 $6 $7 } }')
    j=0
    while read -r n w; do
      g=${at[$j]:-none}; unset "at[$j]"
      a=$(awk -v s="$n" '$1 == s { print $2; exit }' libsyms.txt)
      r="R_AARCH64_RELATIVE ${a:-?};"
      case $w in
        sym) [ "$g" = "R_AARCH64_ABS64 $n+0;" ] ;;
        rel) [[ $g =~ ^R_AARCH64_RELATIVE\ ([0-9a-f]+)\;$ ]] && [ -n "$a" ] && [ $((16#${BASH_REMATCH[1]})) -eq $((16#$a)) ] ;;
        prot) [ "$g" = "R_AARCH64_ABS64 $n+0;" ] ||
          { [[ $g =~ ^R_AARCH64_RELATIVE\ ([0-9a-f]+)\;$ ]] && [ -n "$a" ] && [ $((16#${BASH_REMATCH[1]})) -eq $((16#$a)) ]; } ;;
        none) [ "$g" = none ] ;;
      esac || note "lx_ptrs[$j] ($n, $w): relocated by '$g', expected $(case $w in sym) echo "R_AARCH64_ABS64 $n" ;; rel) echo "$r" ;; prot) echo "R_AARCH64_ABS64 $n or $r" ;; *) echo none ;; esac)"
      j=$((j + 1))
    done < ptrs-want.txt
    [ $((ps)) -eq $((8 * j)) ] || note "lx_ptrs is $ps bytes, expected $j entries"
    [ ${#at[@]} -eq 0 ] || note "lx_ptrs: relocations past its entries: ${at[*]}"
    unset at
  else note "libgen.so: no lx_ptrs in its symbol table ('${pv:-} ${ps:-}')"; fi
  # In gen.o, every lx_ptrs entry is an R_AARCH64_ABS64 against its own name (the assembler
  # keeps the symbol, whatever its visibility), and .data has no other relocation.
  ov=$(readelf -sW gen.o | awk '$1 ~ /^[0-9]+:$/ && $8 == "lx_ptrs" && $7 != "UND" { print $2; exit }')
  if [[ ${ov:-} =~ ^[0-9a-f]+$ ]]; then
    got=$(readelf -rW gen.o | awk -v t="'.rela.data'" '/^Relocation section/ { sec = $3 }
        $1 ~ /^[0-9a-f]+$/ && sec == t { print $1, $3, $5 $6 $7 }' |
      while read -r off t x; do echo "$(( (16#$off - 16#$ov) / 8 )):$((16#$off - 16#$ov)) $t $x"; done | sort -n | tr '\n' ';')
    w=$(awk '{ printf "%d:%d R_AARCH64_ABS64 %s+0;", NR - 1, 8 * (NR - 1), $1 }' ptrs-want.txt)
    [ "$got" = "$w" ] || note "gen.o's .data relocations are not exactly lx_ptrs' ABS64 words in order"
  else note "gen.o: no lx_ptrs"; fi
  # Nothing else exported but the accessors (their exact names, derived from the inventories:
  # an address accessor for every name, a load accessor for every data name that is present, a
  # call accessor for every function name), lx_ptrs, lazy.c's functions and the section symbols
  # AArch64's ld puts in .dynsym (.init, .data); and each of those exported, with its type.
  { awk '$2 == "tls" { print $1 "_tls", "FUNC"; next }
      { print $1 "_addr", "FUNC"; print $1 "_" (($2 == "data") ? "load" : "call"), "FUNC" }' own.txt
    printf '%s FUNC\n' lx_exe_data_addr lx_exe_data_load lx_exe_fn_addr lx_exe_fn_call \
      lx_oth_data_addr lx_oth_data_load lx_oth_fn_addr lx_oth_fn_call environ_addr environ_load \
      lx_exe_tls_tls lx_oth_tls_tls lx_strlen_call lx_strlen_addr lx_late lx_lazy_probe
    awk '{ print $1 "_addr", "FUNC"; if ($2 == "func") print $1 "_call", "FUNC"
      else if ($4 != "absent") print $1 "_load", "FUNC" }' weak.txt
    echo "lx_ptrs OBJECT"; } > exports-want.txt
  awk 'BEGIN { while ((getline x < "own.txt") > 0) { split(x, a, " "); own[a[1]] = 1 }
      while ((getline x < "exports-want.txt") > 0) { split(x, a, " "); ok[a[1]] = 1 } }
    !own[$1] && !ok[$1] && !($1 ~ /^\.[a-z_.]+$/ && $5 == "SECTION")' \
    dynsyms.txt | grep . > extra-syms.txt && note "libgen.so exports unexpected symbols: $(cut -d' ' -f1 extra-syms.txt | tr '\n' ' ')"
  while read -r n t; do
    g=$(awk -v s="$n" '$1 == s { print $2, $5 }' dynsyms.txt)
    [ "$g" = "DEFAULT $t" ] || note "libgen.so: $n is '${g:-not exported}', expected an exported $t"
  done < exports-want.txt
  # Every lowering choice is pinned at the object level: gen.o's .text relocations are exactly
  # the accessors' sequences, each inside its accessor, in order, for the access CodeModel
  # chooses (derived here from the inventories, not from the generator). An indirect name (a
  # preemptible own symbol, an import, a weak reference, strlen) is reached through its GOT
  # slot (ADR_GOT_PAGE, LD64_GOT_LO12_NC); a protected or hidden own symbol directly (adrp,
  # ADR_PREL_PG_HI21, then ADD_ABS_LO12_NC for an address; for a load LDST64_ABS_LO12_NC when
  # the generator asks for the aligned form, which it does exactly for an even index in own.txt,
  # else ADD_ABS_LO12_NC); every addend 0; a call is a `bl`
  # (CALL26: a JUMP_SLOT alone does not show it, ld makes one for a GOT-loaded function too),
  # except to a weak reference, the nullable sequence through its GOT slot. Nothing else in
  # .text is relocated.
  { awk '$2 == "tls" { print $1 "_tls", $1, "tls"; next }
      { d = ($3 == "default") ? "got" : "dir"
      l = (d == "got") ? "gotload" : ((NR - 1) % 2 == 0) ? "dirld" : "diradd"
      print $1 "_addr", $1, d; print $1 "_" (($2 == "data") ? "load" : "call"), $1, ($2 == "func") ? "bl" : l }' own.txt
    printf '%s\n' "lx_exe_data_addr lx_exe_data got" "lx_exe_data_load lx_exe_data gotload" \
      "lx_exe_fn_addr lx_exe_fn got" "lx_exe_fn_call lx_exe_fn bl" \
      "lx_oth_data_addr lx_oth_data got" "lx_oth_data_load lx_oth_data gotload" \
      "lx_oth_fn_addr lx_oth_fn got" "lx_oth_fn_call lx_oth_fn bl" \
      "environ_addr environ got" "environ_load environ gotload" \
      "lx_strlen_call strlen strcall" "lx_strlen_addr strlen got" \
      "lx_exe_tls_tls lx_exe_tls tls" "lx_oth_tls_tls lx_oth_tls tls"
    awk '{ print $1 "_addr", $1, "got"; if ($2 == "func") print $1 "_call", $1, "got"
      else if ($4 != "absent") print $1 "_load", $1, "gotload" }' weak.txt; } > seqs-want.txt
  readelf -rW gen.o | awk -v t="'.rela.text'" '/^Relocation section/ { sec = $3 } $1 ~ /^[0-9a-f]+$/ && sec == t {
      sub(/^R_AARCH64_/, "", $3); print $1, $3, $5 $6 $7 }' > textrels.txt
  readelf -sW gen.o | awk '$1 ~ /^[0-9]+:$/ && NF >= 8 && $4 == "FUNC" && $7 != "UND" { print $8, $2, $3 }' > funcs.txt
  nseq=0
  while read -r a n how; do
    read -r av asz < <(awk -v s="$a" '$1 == s { print $2, $3; exit }' funcs.txt)
    if [ -z "${av:-}" ]; then note "gen.o has no accessor $a"; continue; fi
    got=$(while read -r off t x; do
        [ $((16#$off)) -ge $((16#$av)) ] && [ $((16#$off)) -lt $((16#$av + asz)) ] && echo "$t $x"
      done < textrels.txt | tr '\n' ';')
    case $how in
      got|gotload) w="ADR_GOT_PAGE $n;LD64_GOT_LO12_NC $n;" ;;
      dir) w="ADR_PREL_PG_HI21 $n;ADD_ABS_LO12_NC $n;" ;;
      dirld) w="ADR_PREL_PG_HI21 $n;LDST64_ABS_LO12_NC $n;" ;;
      diradd) w="ADR_PREL_PG_HI21 $n;ADD_ABS_LO12_NC $n;" ;;
      bl) w="CALL26 $n;" ;;
      strcall) w="ADR_PREL_PG_HI21 .rodata;ADD_ABS_LO12_NC .rodata;CALL26 $n;" ;;
      # The descriptor sequence, against the symbol whatever its visibility.
      tls) w="TLSDESC_ADR_PAGE21 $n;TLSDESC_LD64_LO12 $n;TLSDESC_ADD_LO12 $n;TLSDESC_CALL $n;" ;;
    esac
    # Every reference's addend is 0.
    w=${w//;/+0;}
    [ "$got" = "$w" ] || note "$a: gen.o relocates it by '$got', expected '$w' ($how)"
    nseq=$((nseq + $(tr -cd ';' <<< "$w" | wc -c)))
    av=""
  done < seqs-want.txt
  [ "$(wc -l < textrels.txt)" -eq "$nseq" ] ||
    note "gen.o has $(wc -l < textrels.txt) .text relocations, its accessors' sequences $nseq"
  # Every instruction gen.o's .text has, pinned (so its operand widths and its one condition,
  # which no relocation or value shows, cannot change): exactly the own functions and the
  # accessors, each exactly its sequence (objdump, with branch and page targets and the
  # move-wide immediates, which the runs check, abstracted; every register 64-bit). An address
  # or load accessor computes in the register the generator gives its target (the registers
  # x0, x1, x7, x9, x15, x16, x17, x3 in turn, by the target's index: own symbols, the
  # externals, the weak references), then moves it to x0; a call accessor has a frame record;
  # the nullable call tests all of x16 (`cbz x16`) and skips just the `blr`; a thread-local
  # accessor (with a frame record, since it calls the resolver) is the descriptor sequence,
  # `adrp x0`, `ldr x1, [x0]`, `add x0, x0`, `blr x1`, then `mrs x1, tpidr_el0` and the address
  # in its register.
  objdump -d --no-show-raw-insn --disassemble-zeroes gen.o > dis.txt || note "objdump -d gen.o fails"
  # The cbz's target must be the instruction right after its blr, in the same function: the
  # check is decided at that next instruction, and a function that ends first (or a blr with no
  # cbz before it) records the failure in that function's own sequence, at once. (A
  # descriptor's `blr x1` calls the resolver, with no `cbz`; the sequences below pin it.)
  awk -F'\t' '
    function flush() { if (f != "") { if (after) seq = seq "BADTARGET;"; print f, seq } }
    /^[0-9a-f]+ <[^>]*>:$/ { flush(); f = $0; sub(/^[0-9a-f]+ </, "", f); sub(/>:$/, "", f); seq = ""; after = 0; tgt = ""; next }
    f != "" && $1 ~ /^ *[0-9a-f]+:$/ {
      a = $1; gsub(/[ :]/, "", a)
      if (after) { if (a != tgt) seq = seq "BADTARGET;"; after = 0; tgt = "" }
      op = $3; sub(/ +$/, "", op)
      if ($2 == "cbz") { tgt = op; sub(/^[^,]*, /, "", tgt); sub(/ .*/, "", tgt) }
      if ($2 == "blr" && op != "x1") after = 1
      gsub(/[0-9a-f]+ <[^>]*>/, "T", op)
      if ($2 == "mov" || $2 == "movk") sub(/#0x[0-9a-f]+/, "#K", op)
      seq = seq $2 (op == "" ? "" : " " op) ";"
    }
    END { flush() }' dis.txt | sed 's/ /|/' | sort > insns.txt
  {
    k='mov x0, #K;movk x0, #K, lsl #16;movk x0, #K, lsl #32;movk x0, #K, lsl #48;'
    fr='stp x29, x30, [sp, #-16]!;'; to='ldp x29, x30, [sp], #16;ret;'
    awk '$2 == "func" { print $1 }' own.txt | while read -r n; do echo "$n|${k}ret;"; done
    # Each target with its index, kind, access (got or direct) and load form.
    { awk '{ print $1, $2, ($3 == "default") ? "got" : "dir", ((NR - 1) % 2 == 0) ? "ld" : "add", "present" }' own.txt
      printf '%s\n' "lx_exe_data data got - present" "lx_exe_fn func got - present" \
        "lx_oth_data data got - present" "lx_oth_fn func got - present" "environ data got - present" \
        "lx_exe_tls tls got - present" "lx_oth_tls tls got - present"
      awk '{ print $1, $2, "got", "-", ($4 == "absent") ? "absent" : "present" }' weak.txt; } |
    awk '{ print NR - 1, $0 }' | while read -r i n kd acc form pres; do
      r=$(echo x0 x1 x7 x9 x15 x16 x17 x3 | cut -d' ' -f$((i % 8 + 1)))
      mv=""; [ "$r" = x0 ] || mv="mov x0, $r;"
      if [ $kd = tls ]; then
        echo "${n}_tls|${fr}adrp x0, T;ldr x1, [x0];add x0, x0, #0x0;blr x1;mrs x1, tpidr_el0;add $r, x0, x1;$mv$to"
        continue
      fi
      if [ $acc = got ]; then get="adrp $r, T;ldr $r, [$r];"; else get="adrp $r, T;add $r, $r, #0x0;"; fi
      echo "${n}_addr|$get${mv}ret;"
      if [ $kd = data ]; then
        [ $pres = present ] || continue
        if [ $acc = got ]; then l="$get""ldr $r, [$r];"
        elif [ $form = ld ]; then l="adrp $r, T;ldr $r, [$r];"
        else l="$get""ldr $r, [$r];"; fi
        echo "${n}_load|$l${mv}ret;"
      elif grep -qx "$n" <(cut -d' ' -f1 weak.txt); then
        echo "${n}_call|$fr${k}adrp x16, T;ldr x16, [x16];cbz x16, T;blr x16;$to"
      else echo "${n}_call|$fr${k}bl T;$to"; fi
    done
    echo "lx_strlen_call|${fr}adrp x0, T;add x0, x0, #0x0;bl T;$to"
    echo "lx_strlen_addr|adrp x9, T;ldr x9, [x9];mov x0, x9;ret;"
  } | sort > insns-want.txt
  if ! cmp -s insns.txt insns-want.txt; then
    note "gen.o's instructions differ from the accessors' and functions' sequences:"
    diff insns-want.txt insns.txt | head -6
  fi
  # gen.o, all of it, against this script's own model (from own.txt and weak.txt, with its own
  # encoder for the dozen instruction forms the generator uses): every generated section's bytes
  # (relocated fields are 0 in a RELA object), every section header, every symbol's whole
  # symbol-table entry, every relocation's offset (their types, symbols and addends are checked
  # above), and every FDE. So nothing the generator emits
  # is unchecked, whether or not a run executes it (an interposed function's own body is also
  # called at run time, through the library's handle).
  # w: a 32-bit instruction word; val SRC J: the generator's test value; mov0 V: V into x0.
  w() { printf '%08x\n' $(( $1 & 0xffffffff )); }
  val() { echo $(( ($1 << 56) | ($2 << 40) | (0x5A << 32) | 0x80000000 | ($1 << 16) | $2 )); }
  mov0() {
    w $(( 0xd2800000 | (($1 & 0xffff) << 5) )); w $(( 0xf2a00000 | ((($1 >> 16) & 0xffff) << 5) ))
    w $(( 0xf2c00000 | ((($1 >> 32) & 0xffff) << 5) )); w $(( 0xf2e00000 | ((($1 >> 48) & 0xffff) << 5) ))
  }
  ret=d65f03c0; stp=a9bf7bfd; ldp=a8c17bfd
  adrp() { w $(( 0x90000000 | $1 )); }; addi() { w $(( 0x91000000 | ($1 << 5) | $1 )); }
  ldr0() { w $(( 0xf9400000 | ($1 << 5) | $1 )); }; movx0() { [ "$1" -eq 0 ] || w $(( 0xaa0003e0 | ($1 << 16) )); }
  skip=$(val 0x55 0)
  # model.txt: per function, in the generator's order: NAME BINDING VISIBILITY FRAME WORDS...
  {
    awk '$2 == "func" { print NR - 1, $1, toupper($4), toupper($3) }' own.txt | while read -r j n b vis; do
      echo "$n $b $vis 0 $(mov0 "$(val 0x91 "$j")" | tr '\n' ' ')$ret"
    done
    { awk '{ print $1, $2, ($3 == "default") ? "got" : "dir", ((NR - 1) % 2 == 0) ? "ld" : "add", "present", "own" }' own.txt
      printf '%s\n' "lx_exe_data data got - present ext" "lx_exe_fn func got - present ext" \
        "lx_oth_data data got - present ext" "lx_oth_fn func got - present ext" "environ data got - present ext" \
        "lx_exe_tls tls got - present ext" "lx_oth_tls tls got - present ext"
      awk '{ print $1, $2, "got", "-", ($4 == "absent") ? "absent" : "present", "weak" }' weak.txt; } |
    awk '{ print NR - 1, $0 }' | while read -r i n kd acc form pres src; do
      r=$(echo 0 1 7 9 15 16 17 3 | cut -d' ' -f$((i % 8 + 1)))
      if [ $kd = tls ]; then
        # adrp x0; ldr x1, [x0]; add x0, x0; blr x1; mrs x1, tpidr_el0; add xR, x0, x1.
        echo "${n}_tls GLOBAL DEFAULT 1 $stp $(adrp 0) f9400001 $(addi 0) d63f0020 d53bd041 $(w $((0x8b010000 | r))) $(movx0 $r) $ldp $ret"
        continue
      fi
      if [ $acc = got ]; then get="$(adrp $r) $(ldr0 $r)"; else get="$(adrp $r) $(addi $r)"; fi
      echo "${n}_addr GLOBAL DEFAULT 0 $get $(movx0 $r) $ret"
      if [ $kd = data ]; then
        [ $pres = present ] || continue
        if [ $acc = got ] || [ $form = add ]; then l="$get $(ldr0 $r)"; else l="$(adrp $r) $(ldr0 $r)"; fi
        echo "${n}_load GLOBAL DEFAULT 0 $l $(movx0 $r) $ret"
      elif [ $src = weak ]; then
        echo "${n}_call GLOBAL DEFAULT 1 $stp $(mov0 "$skip" | tr '\n' ' ')$(adrp 16) $(ldr0 16) b4000050 d63f0200 $ldp $ret"
      else echo "${n}_call GLOBAL DEFAULT 1 $stp $(mov0 "$skip" | tr '\n' ' ')94000000 $ldp $ret"; fi
    done
    echo "lx_strlen_call GLOBAL DEFAULT 1 $stp $(adrp 0) $(addi 0) 94000000 $ldp $ret"
    echo "lx_strlen_addr GLOBAL DEFAULT 0 $(adrp 9) $(ldr0 9) $(movx0 9) $ret"
  } | tr -s ' ' > model.txt
  # The sections: exactly .text, .data, .rodata, .eh_frame, an empty .bss and .note.GNU-stack,
  # and their relocation, symbol and string tables.
  readelf -SW gen.o | awk '/^ *\[ *[0-9]+\]/ { sub(/^ *\[ *[0-9]+\] */, ""); if ($1 != "NULL") print $1, $5 }' |
    while read -r n sz; do echo "$n $((16#$sz))"; done > secs.txt
  got=$(awk '{ print $1 }' secs.txt | sort | tr '\n' ' ')
  # .tdata exactly when the library defines thread-local data.
  ntls=$(awk '$2 == "tls"' own.txt | wc -l); td=""; [ "$ntls" -eq 0 ] || td=".tdata "
  [ "$got" = ".bss .data .eh_frame .note.GNU-stack .rela.data .rela.eh_frame .rela.text .rodata .shstrtab .strtab .symtab $td.text " ] ||
    note "gen.o's sections are '$got'"
  for e in .bss .note.GNU-stack; do grep -qx "$e 0" secs.txt || note "gen.o's $e is not empty"; done
  # Every section header's other fields, exactly, in order: type, flags, entry size, link and
  # info (by section name for a relocation section's; .symtab's info is its count of local
  # symbols), alignment, and address 0. So .data is 8-aligned in the object itself, as the
  # scaled LDST64_ABS_LO12_NC loads need, whatever the link places before it.
  readelf -SW gen.o > shdr.txt
  nloc=$(readelf -sW gen.o | awk '$1 ~ /^[0-9]+:$/ && $5 == "LOCAL"' | wc -l)
  awk '/^ *\[ *[0-9]+\]/ { s = $0; sub(/^ *\[ */, "", s); i = s + 0; sub(/^[0-9]+\] */, "", s); n = split(s, f, " ")
      if (f[1] == "NULL") next
      if (n == 10) { fl = f[7]; lk = f[8]; inf = f[9]; al = f[10] } else { fl = "-"; lk = f[7]; inf = f[8]; al = f[9] }
      k++; name[k] = f[1]; idx[i] = f[1]; line[k] = f[2] " " fl " " f[6] " " lk " " inf " " al " " f[3] }
    END { for (j = 1; j <= k; j++) { split(line[j], g, " ")
        lk = (g[4] == 0) ? "-" : idx[g[4]]; inf = (g[1] == "RELA") ? idx[g[5]] : g[5]
        print name[j], g[1], g[2], g[3], lk, inf, g[6], g[7] } }' shdr.txt > shdr-got.txt
  { a=0000000000000000
    printf '%s\n' ".text PROGBITS AX 00 - 0 4 $a" ".rela.text RELA I 18 .symtab .text 8 $a" \
      ".data PROGBITS WA 00 - 0 8 $a" ".rela.data RELA I 18 .symtab .data 8 $a" ".bss NOBITS WA 00 - 0 1 $a" \
      ".rodata PROGBITS A 00 - 0 1 $a"
    [ -z "$td" ] || echo ".tdata PROGBITS WAT 00 - 0 8 $a"
    printf '%s\n' ".note.GNU-stack PROGBITS - 00 - 0 1 $a" ".eh_frame PROGBITS A 00 - 0 8 $a" \
      ".rela.eh_frame RELA I 18 .symtab .eh_frame 8 $a" ".symtab SYMTAB - 18 .strtab $nloc 8 $a" \
      ".strtab STRTAB - 00 - 0 1 $a" ".shstrtab STRTAB - 00 - 0 1 $a"; } > shdr-want.txt
  if ! cmp -s shdr-got.txt shdr-want.txt; then
    note "gen.o's section headers differ from the model's:"; diff shdr-want.txt shdr-got.txt | head -6
  fi
  # sameBytes SEC FMT WANT WHAT: section SEC of gen.o, as od -tFMT words, one per line, must be
  # exactly file WANT's lines; an objcopy failure (a non-AArch64 one, say) is reported as such.
  # (Not in a pipeline: note must run in this shell.)
  sameBytes() {
    rm -f sec.bin
    if ! objcopy -O binary -j "$1" gen.o sec.bin 2> objcopy.err; then
      note "objcopy -O binary -j $1 gen.o fails: $(head -1 objcopy.err)"; return
    fi
    od -An -v -t"$2" sec.bin | tr -s ' \n' '\n\n' | grep . > sec-got.txt
    cmp -s "$3" sec-got.txt || note "gen.o's $1 $4"
  }
  # .text: the model's words, the functions back to back.
  awk '{ for (i = 5; i <= NF; i++) print $i }' model.txt > text-want.txt
  sameBytes .text x4 text-want.txt "bytes differ from the model's"
  # .data: each own data symbol's value (8 bytes, in own.txt's order), then lx_ptrs' zero words.
  nptrs=$(wc -l < ptrs-want.txt)
  { awk '$2 == "data" { print NR - 1 }' own.txt | while read -r j; do printf '%016x\n' "$(val 0x91 "$j")"; done
    for ((k = 0; k < nptrs; k++)); do echo 0000000000000000; done; } > data-want.txt
  sameBytes .data x8 data-want.txt "bytes differ from the model's"
  # .rodata: the string main.c passes to strlen, and its terminating NUL.
  str=$(sed -n 's/.*p_lx_strlen_addr())("\([^"]*\)").*/\1/p' main.c | head -1)
  printf '%s\0' "$str" | od -An -v -tx1 | tr -s ' \n' '\n\n' | grep . > rodata-want.txt
  sameBytes .rodata x1 rodata-want.txt "is not the string '$str'"
  # .tdata: each thread-local own symbol's initial value (8 bytes, in own.txt's order).
  if [ -n "$td" ]; then
    awk '$2 == "tls" { print NR - 1 }' own.txt | while read -r j; do printf '%016x\n' "$(val 0x91 "$j")"; done > tdata-want.txt
    sameBytes .tdata x8 tdata-want.txt "bytes differ from the model's"
  fi
  # The symbol table: every symbol's whole entry (name, section, value, size, type, binding,
  # visibility), exactly, local ones included: the mapping symbols ($x at .text's start, $d at
  # .data's and at .eh_frame's first FDE) and the section symbols (named by their section, which
  # readelf versions print differently). The .symtab header's info pins how many are local.
  readelf -SW gen.o | awk '/^ *\[ *[0-9]+\]/ { s = $0; sub(/^ *\[ */, "", s); i = s + 0; sub(/^[0-9]+\] */, "", s); split(s, f, " "); print i, f[1] }' > secidx.txt
  readelf -sW gen.o | awk 'FILENAME == "secidx.txt" { sec[$1] = $2; next }
    $1 ~ /^[0-9]+:$/ && $1 != "0:" && NF >= 7 {
      s = ($7 == "UND") ? "UND" : sec[$7]; n = ($4 == "SECTION") ? "section:" s : $8
      v = $2; sub(/^0+/, "", v); print n, s, (v == "") ? 0 : v, $3, $4, $5, $6 }' secidx.txt - | sort > syms.txt
  {
    awk '{ print $1, $2, $3, $4 + 0, NF - 4 }' model.txt | { off=0
      while read -r n b vis fr k; do printf '%s .text %x %d FUNC %s %s\n' "$n" "$off" $((4 * k)) "$b" "$vis"; off=$((off + 4 * k)); done; }
    awk '$2 == "data" { printf "%s .data %x 8 OBJECT %s %s\n", $1, 8 * k++, toupper($4), toupper($3) } END { printf "lx_ptrs .data %x %d OBJECT GLOBAL DEFAULT\n", 8 * k, 8 * n }' n="$nptrs" own.txt
    printf '%s UND 0 0 NOTYPE GLOBAL DEFAULT\n' lx_exe_data lx_exe_fn lx_oth_data lx_oth_fn environ strlen
    # The thread-local imports are TLS symbols (`.type`, @tls_object); the thread-local own data
    # in .tdata, with the assembler's TLS-typed $d at its start.
    printf '%s UND 0 0 TLS GLOBAL DEFAULT\n' lx_exe_tls lx_oth_tls
    awk '$2 == "tls" { printf "%s .tdata %x 8 TLS %s %s\n", $1, 8 * k++, toupper($4), toupper($3) }' own.txt
    awk '{ print $1, "UND 0 0 NOTYPE WEAK", toupper($3) }' weak.txt
    echo '$x .text 0 0 NOTYPE LOCAL DEFAULT'; echo '$d .data 0 0 NOTYPE LOCAL DEFAULT'
    # The assembler's $d at .eh_frame's first FDE (after the 0x14-byte CIE), and its section symbols.
    echo '$d .eh_frame 14 0 NOTYPE LOCAL DEFAULT'
    if [ -n "$td" ]; then echo '$d .tdata 0 0 TLS LOCAL DEFAULT'; echo 'section:.tdata .tdata 0 0 SECTION LOCAL DEFAULT'; fi
    for x in .text .data .bss .rodata .note.GNU-stack .eh_frame; do echo "section:$x $x 0 0 SECTION LOCAL DEFAULT"; done
  } | sort > syms-want.txt
  if ! cmp -s syms.txt syms-want.txt; then
    note "gen.o's symbol table differs from the model's:"; diff syms-want.txt syms.txt | head -6
  fi
  # .eh_frame: one CIE (sp+0, return address x30) and one FDE per function, in order, covering
  # exactly it; a frame-record function's CFI follows its stp and its ldp.
  readelf --debug-dump=frames gen.o | awk '
    / CIE$/ { k = "CIE"; print k; next }
    / FDE / { r = $0; sub(/.*pc=/, "", r); split(r, p, /\.\./); print "FDE", p[1], p[2]; next }
    /Code alignment factor|Data alignment factor|Return address column|Augmentation:/ { x = $0; sub(/^ */, "", x); print "  " x }
    /DW_CFA_/ && !/DW_CFA_nop/ { x = $0; sub(/^ */, "", x); sub(/ to [0-9a-f]+$/, "", x); gsub(/ \([^)]*\)/, "", x); print "  " x }' > cfi.txt
  {
    echo CIE; echo '  Augmentation:          "zR"'; echo '  Code alignment factor: 4'
    echo '  Data alignment factor: -8'; echo '  Return address column: 30'; echo '  DW_CFA_def_cfa: r31 ofs 0'
    awk '{ print $4 + 0, NF - 4 }' model.txt | { off=0
      while read -r fr k; do
        printf 'FDE %016x %016x\n' "$off" $((off + 4 * k))
        if [ "$fr" = 1 ]; then
          printf '  %s\n' "DW_CFA_advance_loc: 4" "DW_CFA_def_cfa_offset: 16" "DW_CFA_offset: r29 at cfa-16" \
            "DW_CFA_offset: r30 at cfa-8" "DW_CFA_advance_loc: $((4 * (k - 1) - 4))" "DW_CFA_restore: r30" \
            "DW_CFA_restore: r29" "DW_CFA_def_cfa_offset: 0"
        fi
        off=$((off + 4 * k))
      done; }
  } > cfi-want.txt
  if ! cmp -s cfi.txt cfi-want.txt; then
    note "gen.o's .eh_frame differs from the model's:"; diff cfi-want.txt cfi.txt | head -6
  fi
  # The relocation sections, every entry's offset pinned (their types, symbols and addends are
  # checked above for .text and .data). .rela.text: the model's relocated words, in order,
  # exactly: each adrp and the word after it (its :lo12: or GOT load), each bl, and a
  # descriptor's add and blr x1 (the descriptor's adrp and ldr are an adrp and the word after it).
  awk 'BEGIN { o = 0 } { for (i = 5; i <= NF; i++) { if ($i ~ /^900000[01][0-9a-f]$/) { print o; print o + 4 }
      else if ($i == "94000000") print o; else if ($i == "d63f0020") { print o - 4; print o }; o += 4 } }' \
    model.txt > textoffs-want.txt
  awk '{ print $1 }' textrels.txt | while read -r x; do echo $((16#$x)); done > textoffs.txt
  cmp -s textoffs.txt textoffs-want.txt ||
    note "gen.o's .text relocations are not at the model's relocated words, in order"
  # .rela.eh_frame: exactly one R_AARCH64_PREL32 per FDE, at its pc_begin (8 bytes in), against
  # .text plus its function's offset (.text and .data both have address 0 in gen.o, so the
  # decoded ranges alone would not show the section).
  readelf --debug-dump=frames gen.o | awk '/ FDE / { print $1 }' > fdeoffs.txt
  readelf -rW gen.o | awk -v t="'.rela.eh_frame'" '/^Relocation section/ { sec = $3 } $1 ~ /^[0-9a-f]+$/ && sec == t {
      print $1, $3, $5, $6, $7 }' | while read -r o t x p ad; do echo "$((16#$o)) $t $x$p$((16#${ad:-0}))"; done > ehrels.txt
  awk '{ print NF - 4 }' model.txt | { off=0
    while read -r k && read -r f <&3; do echo "$((16#$f + 8)) R_AARCH64_PREL32 .text+$off"; off=$((off + 4 * k)); done; } 3< fdeoffs.txt > ehrels-want.txt
  [ "$(wc -l < fdeoffs.txt)" -eq "$(wc -l < model.txt)" ] || note "gen.o has $(wc -l < fdeoffs.txt) FDEs, the model $(wc -l < model.txt)"
  if ! cmp -s ehrels.txt ehrels-want.txt; then
    note "gen.o's .eh_frame relocations differ from the model's:"; diff ehrels-want.txt ehrels.txt | head -6
  fi
  # The external functions the library calls with `bl`, through its PLT; and every import with
  # an address or load accessor, through its GOT slot.
  for f in lx_exe_fn lx_oth_fn strlen; do has R_AARCH64_JUMP_SLOT $f || note "no JUMP_SLOT for the call to $f"; done
  for f in lx_exe_data lx_exe_fn lx_oth_data lx_oth_fn environ strlen; do
    has R_AARCH64_GLOB_DAT $f || note "no GLOB_DAT for the import $f"
  done
  # The lazy-binding probe calls lx_late through a PLT slot, and libgen.so is not BIND_NOW.
  has R_AARCH64_JUMP_SLOT lx_late || note "no JUMP_SLOT for lx_late"
  # The exact GOT and PLT inventory of libgen.so: for every symbol, how many GLOB_DAT and
  # JUMP_SLOT relocations name it (and no COPY). One GOT slot per name with an address or load
  # accessor (both accessors share it), one PLT slot per name called with `bl`: a preemptible
  # own data symbol 1/0, a preemptible own function 1/1, the data imports and environ 1/0,
  # lx_exe_fn, lx_oth_fn and strlen 1/1, lx_late 0/1, a default weak data reference 1/0; a
  # default weak function 1/0, but 1/1 when liboth.so defines it (it is called only through its
  # GOT slot, but GNU ld gives a function another shared library defines a PLT entry too:
  # 2.42, 2.45.1 and 2.46 alike); a thread-local symbol none (its descriptor is checked
  # below). The toolchain's crt names
  # (_ITM_*, __cxa_finalize, __gmon_start__) may have at most one of each; nothing else any.
  readelf -rW libgen.so | awk '$1 ~ /^[0-9a-f]+$/ && $3 ~ /^R_AARCH64_(GLOB_DAT|JUMP_SLOT|COPY)$/ {
      n = $5; sub(/@.*/, "", n); c[n] = c[n] " " $3 } END { for (n in c) print n c[n] }' |
    awk '{ g = 0; j = 0; o = 0; for (i = 2; i <= NF; i++) { if ($i == "R_AARCH64_GLOB_DAT") g++
      else if ($i == "R_AARCH64_JUMP_SLOT") j++; else o++ } print $1, g, j, o }' | sort > gotplt.txt
  { awk '$3 == "default" && $2 != "tls" { print $1, 1, ($2 == "func") ? 1 : 0 }' own.txt
    printf '%s\n' "lx_exe_data 1 0" "lx_exe_fn 1 1" "lx_oth_data 1 0" "lx_oth_fn 1 1" \
      "environ 1 0" "strlen 1 1" "lx_late 0 1"
    awk '$3 == "default" { print $1, 1, ($2 == "func" && $4 == "oth") ? 1 : 0 }' weak.txt
    printf '%s\n' "_ITM_deregisterTMCloneTable 01 01" "_ITM_registerTMCloneTable 01 01" \
      "__cxa_finalize 01 01" "__gmon_start__ 01 01"; } > gotplt-want.txt
  m=$(awk 'FILENAME == "gotplt-want.txt" { g[$1] = $2; j[$1] = $3; next }
      !($1 in g) || index(g[$1], $2) == 0 || index(j[$1], $3) == 0 || $4 != 0 { print $1 "(" $2 "/" $3 "/" $4 ")" }' \
      gotplt-want.txt gotplt.txt | tr '\n' ' ')
  [ -z "$m" ] || note "libgen.so: GOT/PLT relocations (GLOB_DAT/JUMP_SLOT/COPY) not as expected: $m"
  m=$(awk 'FILENAME == "gotplt.txt" { have[$1] = 1; next } (index($2, "0") == 0 || index($3, "0") == 0) && !have[$1] { print $1 }' \
      gotplt.txt gotplt-want.txt | tr '\n' ' ')
  [ -z "$m" ] || note "libgen.so: no GOT/PLT relocation for $m"
  # libgen.so's TLS dynamic relocations, exactly: one R_AARCH64_TLSDESC per thread-local own
  # symbol, against it when it is default or protected, else with no symbol and the symbol's
  # offset in the TLS segment (its value in libgen.so's symbol table) as the addend; one against
  # each thread-local import; nothing else (no TLS_TPREL64, DTPMOD64 or DTPREL64).
  readelf -rW libgen.so | awk '$1 ~ /^[0-9a-f]+$/ && $3 ~ /^R_AARCH64_TLS/ {
      if (NF >= 7) { n = $5; sub(/@.*/, "", n); print $3, n, $7 } else print $3, "-", $4 }' |
    while read -r t n ad; do echo "$t $n $((16#$ad))"; done | sort > tlsrels.txt
  { awk '$2 == "tls" && $3 != "hidden" { print "R_AARCH64_TLSDESC", $1, 0 }' own.txt
    awk '$2 == "tls" && $3 == "hidden" { print $1 }' own.txt | while read -r n; do
      a=$(awk -v s="$n" '$1 == s { print $2; exit }' libsyms.txt)
      echo "R_AARCH64_TLSDESC - $((16#${a:-ffff}))"; done
    printf 'R_AARCH64_TLSDESC %s 0\n' lx_exe_tls lx_oth_tls; } | sort > tlsrels-want.txt
  if ! cmp -s tlsrels.txt tlsrels-want.txt; then
    note "libgen.so's TLS dynamic relocations differ from the descriptors expected:"; diff tlsrels-want.txt tlsrels.txt | head -6
  fi
  # The count is the loader's: libgen.so's loader tables (elf_view.py rows, DT_RELA's and
  # DT_JMPREL's through PT_DYNAMIC, which the rels rule above pinned to the sections) hold
  # exactly the TLS rows of the dump, at the same offsets.
  readelf -rW libgen.so | awk '$1 ~ /^[0-9a-f]+$/ && $3 ~ /^R_AARCH64_TLS/ { o = $1; sub(/^0+/, "", o); print o, $3 }' | sort > tlsrows-dump.txt
  python3 -I "$view" rows libgen.so | awk 'BEGIN { t[1028] = "DTPMOD64"; t[1029] = "DTPREL64"; t[1030] = "TPREL64"; t[1031] = "TLSDESC" }
    $2 in t { print $1, ($2 == 1031 ? "R_AARCH64_" : "R_AARCH64_TLS_") t[$2] }' | sort > tlsrows-loader.txt
  cmp -s tlsrows-dump.txt tlsrows-loader.txt ||
    { note "libgen.so: the loader's TLS rows are not the dump's:"; diff tlsrows-dump.txt tlsrows-loader.txt | head -4; }
  ntlsrel=$((ntlsrel + $(wc -l < tlsrows-loader.txt)))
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
    if [ $k = data ]; then grep -qF "extern long $n;" "$c" && grep -qF "{ $n = (long)0x" "$c"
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
        # The program prints its marker only after its comparisons succeed.
        s=0; timeout "$timeout_s" ${ex[@]+"${ex[@]}"} ./"$b" > "$b.out" 2>&1 || s=$?
        if [ $s -eq 0 ] && grep -qx "lx-prot ok $n" "$b.out"; then nprotok=$((nprotok + 1))
        elif [ $s -eq 0 ]; then note "$b exits 0 without its marker:"; head -5 "$b.out"
        else note "$b links, and its accesses disagree with the library's (status $s):"; head -5 "$b.out"; fi
      elif [ "$pie" = -no-pie ]; then
        # ld must refuse it for that symbol.
        grep -qF "copy relocation against non-copyable protected symbol \`$n'" "$b.err" ||
          { note "$b fails to link, but not with ld's refusal of the protected $n:"; head -3 "$b.err"; }
        nprot=$((nprot + 1))
      else note "$b fails to link:"; grep -v collect2 "$b.err" | head -3; fi
    done
  done
done
[ "$npctl" -eq 1 ] || note "$npctl of the 1 providers' control passed"
if [ $fail -eq 0 ]; then
  echo "a64-pic-harness: ok ($mode, seed $seed: $count variants, $nrun runs of the executables, $nchecks checks; no TEXTREL; $nrel own symbols' and $nweak weak references' symbols and dynamic relocations checked, $ntlsrel TLS descriptors; $nprot protected-symbol -no-pie links refused by ld, $nprotok -pie links agree; $npctl providers' control)"
fi
exit $fail
