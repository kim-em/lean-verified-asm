#!/usr/bin/env bash
# The PIC and interposition harness (see tests/PicHarness.lean).
#   tests/pic-harness.sh [quick|long] [SEED]
# quick: the exhaustive variant and 5 random ones; long: the exhaustive variant and 60 random
# ones. Needs `gcc` (with `as` and `ld`, glibc's `dlopen`) and `readelf`.
#
# Per variant: libgen.so (generated, `pic`), liboth.so and libint.so (C, -fPIC), all linked
# with -z text; main.c linked against them as a -no-pie and a -pie executable (load order:
# libint.so, then libgen.so, then liboth.so), and as a PIE that dlopens libgen.so. Every
# output must have no TEXTREL; libgen.so must have a GOT or PLT relocation against each
# preemptible own symbol and none against the others; the executables must pass every check,
# with lazy and with eager binding (in the dlopen PIE a probe, lazy.c and late.c, checks that the
# lazy run really binds libgen.so's PLT slot at the first call). An executable needing a copy relocation of protected data or
# a canonical PLT entry of a protected function must fail to link, or run correctly.
set -uo pipefail
cd "$(dirname "$0")/.."
mode=${1:-quick}
seed=${2:-20261212}
case $mode in
  quick) count=6 ;;
  long) count=61 ;;
  *) echo "usage: tests/pic-harness.sh [quick|long] [SEED]"; exit 2 ;;
esac
lake build pic-harness >/dev/null || { echo "pic-harness: build failed"; exit 2; }
. tests/elf/lib.sh
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/pic-harness "$tmp" "$seed" "$count" || exit 1
fail=0
note() { echo "FAIL ($v): $*"; fail=1; }
notextrel() {
  if readelf -dW "$1" | grep -q TEXTREL; then note "$1 has TEXTREL"; fi
}
nrun=0; nchecks=0
# Run with lazy and with eager (LD_BIND_NOW) PLT binding; the program is told which, for its
# lazy-binding probe (lazy.c, late.c).
run() {
  for now in "" 1; do
    if [ -n "$now" ]; then bind=eager; else bind=lazy; fi
    if LD_BIND_NOW=$now ./"$1" "$bind" > "$1.out" 2>&1; then
      nrun=$((nrun + 1)); nchecks=$((nchecks + $(sed -n 's/^ok \([0-9]*\) checks$/\1/p' "$1.out")))
    else note "$1 fails (LD_BIND_NOW=$now):"; head -20 "$1.out"; fi
  done
}
nprot=0; nprotok=0
cflags=(-O1 -w -Wl,-z,text)
for d in "$tmp"/v*; do
  v=$(basename "$d"); cd "$d" || exit 2
  if ! lxa_as gen.s gen.o 2> as.err; then note "as rejects gen.s"; head -5 as.err; continue; fi
  if ! { gcc "${cflags[@]}" -fPIC -shared -o liboth.so oth.c &&
      gcc "${cflags[@]}" -fPIC -shared -o libint.so int.c &&
      gcc "${cflags[@]}" -fPIC -shared -o liblate.so late.c &&
      gcc "${cflags[@]}" -fPIC -c -o lazy.o lazy.c &&
      gcc "${cflags[@]}" -Wl,-z,lazy -shared -o libgen.so gen.o lazy.o -L. -Wl,--no-as-needed -loth; } 2> ld.err; then
    note "linking the libraries failed"; head -5 ld.err; continue
  fi
  libs=(-L. -Wl,--no-as-needed -lint -lgen -loth -ldl -Wl,-rpath,"$d")
  gcc "${cflags[@]}" -fno-pie -no-pie -o nopie main.c "${libs[@]}" 2> nopie.err ||
    { note "linking nopie failed"; head -5 nopie.err; }
  gcc "${cflags[@]}" -fPIE -pie -o pie main.c "${libs[@]}" 2> pie.err ||
    { note "linking pie failed"; head -5 pie.err; }
  gcc "${cflags[@]}" -fPIE -pie -DLX_DLOPEN -Wl,--export-dynamic -o piedl main.c \
    -L. -Wl,--no-as-needed -lint -loth -ldl -Wl,-rpath,"$d" 2> piedl.err ||
    { note "linking piedl failed"; head -5 piedl.err; }
  for f in libgen.so libint.so liboth.so nopie pie piedl; do [ -e "$f" ] && notextrel "$f"; done
  # libint.so comes before libgen.so in the load order.
  needed=$(readelf -dW nopie | sed -n 's/.*Shared library: \[\(lib[a-z]*\)\.so\].*/\1/p' | tr '\n' ' ')
  case $needed in *"libint libgen loth"*|*"libint libgen liboth"*) ;; *) note "nopie needs: $needed" ;; esac
  # Dynamic relocations of libgen.so against its own symbols: every preemptible one has a GOT
  # or PLT slot (or a TLS GOT pair) the loader binds; no other one does. (ld keeps a symbolic
  # R_X86_64_64 against a protected symbol in `lx_ptrs`, which the loader binds locally: the
  # executables check its value.)
  readelf -rW libgen.so | awk 'NF >= 5 && $1 ~ /^[0-9a-f]+$/ { sub(/@.*/, "", $5); print $3, $5 }' > rels.txt
  while read -r s; do
    grep -qE "^R_X86_64_(GLOB_DAT|JUMP_SLOT|DTPMOD64) $s\$" rels.txt || note "no GOT relocation against preemptible $s"
  done < pre.txt
  # The lazy-binding probe calls lx_late through a PLT slot, and libgen.so is not BIND_NOW.
  grep -qE "^R_X86_64_JUMP_SLOT lx_late\$" rels.txt || note "no JUMP_SLOT for lx_late"
  readelf -dW libgen.so | grep -qE 'BIND_NOW|FLAGS.*NOW' && note "libgen.so is BIND_NOW"
  while read -r s; do
    grep -qE "^R_X86_64_(GLOB_DAT|JUMP_SLOT|DTPMOD64|DTPOFF64|TPOFF64) $s\$" rels.txt &&
      note "GOT relocation against non-preemptible $s"
  done < nonpre.txt
  for e in nopie pie piedl; do [ -x "$e" ] && run "$e"; done
  # A copy relocation of protected data, or a canonical PLT entry of a protected function, would
  # escape the library's own direct references: the link must fail, or the accesses agree.
  for c in prot-*.c; do
    [ -e "$c" ] || continue
    for pie in -no-pie -pie; do
      b=${c%.c}$pie
      # `--no-as-needed`, as for the executables above: with Ubuntu's defaults (`--as-needed`,
      # and `--enable-new-dtags`, whose RUNPATH does not apply to libgen.so's own dependency)
      # the loader would not find liboth.so.
      if gcc "${cflags[@]}" "${pie/-/-f}" "$pie" -o "$b" "$c" -L. -Wl,--no-as-needed -lgen -loth \
          -Wl,-rpath,"$d" 2> "$b.err"; then
        if ./"$b" > "$b.out" 2>&1; then nprotok=$((nprotok + 1))
        else note "$b links, and its accesses disagree with the library's:"; head -5 "$b.out"; fi
      else
        grep -qE "protected (symbol|function)" "$b.err" || { note "$b fails to link:"; head -3 "$b.err"; }
        nprot=$((nprot + 1))
      fi
    done
  done
done
lxa_compare "$tmp" || fail=1
if [ $fail -eq 0 ]; then
  echo "pic-harness: ok ($mode, seed $seed: $count variants, $nrun executables, $nchecks checks; no TEXTREL; $nprot protected-symbol links rejected, $nprotok linked and agree)"
fi
exit $fail
