#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 encoding oracle: compares the encoder with GNU `as` (tests/A64EncodingOracle.lean).
#   tests/aarch64/encoding-oracle.sh [quick|large] [SEED]
# Needs AArch64 binutils under their native names first on PATH: `as`, `ld`, `objcopy`, `nm`,
# `readelf` and `objdump` (natively on arm64; elsewhere a cross binutils' directory, as in
# docs/AARCH64-TOOLCHAIN.md). Nothing is run, so LXA_EXEC is not used. The Lean
# program is the host build.
#
# Further AArch64 binutils (other versions; decision D1: every available version must agree)
# can be given in LXA_A64_EXTRA_BIN, directories of tools under their native names separated
# by spaces: the oracle then runs once more with each first on PATH, e.g.
#   PATH=$CROSS/wrap:$PATH LXA_A64_EXTRA_BIN=/path/to/binutils-2.46/bin tests/aarch64/encoding-oracle.sh
set -uo pipefail
# The tools' messages are parsed (`Error:`), so in the C locale.
export LC_ALL=C
# This script, by absolute path, for the reruns below (after the `cd`).
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
# The extra directories, relative to the caller's directory, made absolute (before the `cd`).
if [ -n "${LXA_A64_EXTRA_BIN:-}" ] && [ -z "${LXA_A64_ORACLE_INNER:-}" ]; then
  abs=""
  for d in $LXA_A64_EXTRA_BIN; do
    a=$(cd "$d" 2>/dev/null && pwd -P) || { echo "a64-encoding-oracle: LXA_A64_EXTRA_BIN: no directory $d"; exit 2; }
    abs="$abs $a"
  done
  LXA_A64_EXTRA_BIN=${abs# }
fi
cd "$(dirname "$0")/../.."
tools="as ld objcopy nm readelf objdump"
if [ -n "${LXA_A64_EXTRA_BIN:-}" ] && [ -z "${LXA_A64_ORACLE_INNER:-}" ]; then
  # Every directory must hold all six tools, or the extra run would silently test the
  # primary ones (or a mix).
  for d in $LXA_A64_EXTRA_BIN; do
    for t in $tools; do
      [ -x "$d/$t" ] || { echo "a64-encoding-oracle: LXA_A64_EXTRA_BIN: no executable $d/$t"; exit 2; }
    done
  done
  st=0
  LXA_A64_ORACLE_INNER=1 "$self" "$@" || st=$?
  for d in $LXA_A64_EXTRA_BIN; do
    s=0; LXA_A64_ORACLE_INNER=1 LXA_A64_ORACLE_DIR="$d" PATH="$d:$PATH" "$self" "$@" || s=$?
    [ $s -gt $st ] && st=$s
  done
  exit $st
fi
if [ -n "${LXA_A64_ORACLE_DIR:-}" ]; then
  want=$(cd "$LXA_A64_ORACLE_DIR" && pwd -P)
  for t in $tools; do
    got=$(command -v "$t") && got=$(cd "$(dirname "$got")" && pwd -P)
    [ "$got" = "$want" ] || { echo "a64-encoding-oracle: $t is $(command -v "$t"), not from $LXA_A64_ORACLE_DIR"; exit 2; }
  done
fi
mode=${1:-quick}
seed=${2:-20261215}
lake build a64-encoding-oracle >/dev/null || { echo "a64-encoding-oracle: build failed"; exit 2; }
exe=.lake/build/bin/a64-encoding-oracle
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0

if ! as --version 2>/dev/null | grep -q aarch64; then
  echo "a64-encoding-oracle: 'as' ($(command -v as)) is not an AArch64 assembler (put AArch64 binutils first on PATH)"
  exit 2
fi
echo "a64-encoding-oracle: $(as --version | head -1) ($(command -v as)), $mode, seed $seed"

st=0; "$exe" gen "$mode" "$seed" "$tmp" || st=$?
[ $st -eq 1 ] && fail=1
[ $st -gt 1 ] && exit 2

# The accepted samples: as must accept every one, with our words and relocations.
if ! as --fatal-warnings "$tmp/cases.s" -o "$tmp/cases.o" 2> "$tmp/cases.err"; then
  echo "FAIL: as rejects samples the checker accepts:"
  grep -E 'cases\.s:[0-9]+:' "$tmp/cases.err" | head -40 | while IFS=: read -r _ n rest; do
    echo "  line $n: $(sed -n "${n}p" "$tmp/cases.s" | sed 's/^\t//'):$rest"
  done
  exit 1
fi
# A tool that fails, whatever it printed, fails the run.
x() { "$@" || { echo "FAIL: $1 exits $? ($*)" >&2; exit 1; }; }
x objcopy -O binary --only-section=.text "$tmp/cases.o" "$tmp/text.bin"
x nm "$tmp/cases.o" > "$tmp/syms.txt"
x readelf -rW "$tmp/cases.o" > "$tmp/relocs.txt"
"$exe" compare "$mode" "$seed" "$tmp" || fail=1

# Our relocation fields against GNU ld's: the instances with external fixups, the far samples
# (their symbols at the ends of the fields' reach: link-args.txt), and the far GOT samples (in
# sections at the ends of ADR_GOT_PAGE's reach from .got, link-extra.txt), linked; the GOT
# kinds against the .got slots ld fills. link.s ends with a flagless .note.GNU-stack, and the
# linked image must be a static executable in the loader's view (elf_view.py check: an RW stack).
if ! as --fatal-warnings "$tmp/link.s" -o "$tmp/link.o" 2> "$tmp/link.err" ||
   ! xargs ld -e l_start -o "$tmp/link.elf" "$tmp/link.o" < "$tmp/link-args.txt" 2>> "$tmp/link.err"; then
  echo "FAIL: as or ld fails on the instances with external fixups:"; head -20 "$tmp/link.err"; fail=1
else
  python3 -I tests/aarch64/elf_view.py check "$tmp/link.elf" static || fail=1
  x objcopy -O binary --only-section=.text "$tmp/link.elf" "$tmp/link.bin"
  x objcopy -O binary --only-section=.got "$tmp/link.elf" "$tmp/link-got.bin"
  for sec in $(cat "$tmp/link-extra.txt"); do
    x objcopy -O binary --only-section="$sec" "$tmp/link.elf" "$tmp/link$sec.bin"
  done
  x nm "$tmp/link.elf" > "$tmp/link-syms.txt"
  x readelf -SW "$tmp/link.elf" > "$tmp/link-sections.txt"
  # Every symbol is defined in this static link, so ld fills the GOT statically (no dynamic
  # relocation, which a shared library's symbol would need, and no GOT relaxation).
  x readelf -rW "$tmp/link.elf" > "$tmp/link-relocs.txt"
  if grep -q R_AARCH64 "$tmp/link-relocs.txt"; then
    echo "FAIL: the linked object has dynamic relocations:"; head -5 "$tmp/link-relocs.txt"; fail=1
  fi
  "$exe" link "$mode" "$seed" "$tmp" || fail=1
fi

# The TLS instances (step 20.12), linked into a static executable (`ld -e l_start`), shared
# libraries (`ld -shared`: the descriptor kept, against global and local definitions, initial-exec
# kept, and both together, where ld relaxes the descriptor) and a PIE against libtlsext.so (which
# defines ext and ext2). Dynamic relocations are allowed here, but no TEXTREL: the shared and PIE
# links are `-z text`. Each image must be its kind in the loader's view (tests/aarch64/elf_view.py
# check, which reads the ELF header, the program headers and the dynamic tags through
# PT_DYNAMIC):
#   - the exec image a static executable (ET_EXEC, no PT_INTERP, no PT_DYNAMIC); its controls,
#     the same object linked -pie, and linked against libtlsext.so with --no-dynamic-linker,
#     must fail;
#   - the shared images shared libraries (ET_DYN with PT_DYNAMIC, not DF_1_PIE), and so is
#     libtlsext.so, checked as soon as it is linked; its control, the library linked from its
#     source with the .note.GNU-stack flagged executable, must fail exactly at its stack;
#   - the dyn image a PIE (ET_DYN with DF_1_PIE, PT_INTERP and PT_DYNAMIC) that needs
#     libtlsext.so; its controls, the same object linked -shared without the library, and linked
#     -pie against it with --no-dynamic-linker (no loader would load libtlsext.so), must fail.
# Every image must have no TEXTREL and exactly one PT_GNU_STACK, of flags exactly RW; the TEXTREL control is a shared library with a preemptible data word
# in .text, linked `-z notext`, which must fail exactly for its TEXTREL, and which `ld -z text`
# refuses with "read-only segment has dynamic relocations". Every image's loader relocation
# tables (DT_RELA, DT_JMPREL and their sizes, read through PT_DYNAMIC) must be exactly the
# relocation sections whose dump the stage reads, DT_RELAENT 24 and the table's first
# DT_RELACOUNT rows relative ones, with no DT_REL, DT_RELR (packed relative relocations, which the stage
# does not read) or other tag the view does not model (the `rels` rule). Its controls are
# copies of the desc image with DT_PLTRELSZ set to 0, with its PT_DYNAMIC header removed,
# its sections intact, with DT_SYMTAB one symbol on (the relocation sections' symbol table must
# be DT_SYMTAB's, and its strings DT_STRTAB's), and with a second DT_PLTREL, and of the ie image
# with DT_RELAENT 8, and with a second DT_RELAENT of the same 24 (every tag but the list ones a
# singleton); each must fail the rule. Every
# control must fail elf_view.py's check with exit 1 and exactly its own failures (a reader's
# error exits 3), the no-interpreter PIE for its missing PT_INTERP alone. Our words, resolved with the tables read from each image, or
# the relaxed words, must be ld's. Every relocation the dump declares must be a row read, no two
# rows' storage may overlap (16 bytes a descriptor, 8 any other), and every dynamic relocation
# row must be the very one an instance uses (A64EncodingOracle tlslink). Its controls, each on
# the desc image's dump:
#   - an extra R_AARCH64_TLS_DTPMOD64 row, and an extra TLSDESC row for another symbol at a
#     fresh offset, must each be the one failure;
#   - ext2's TLSDESC row moved to ext's must fail the storage check once, every other failure
#     at an access to ext2;
#   - a `.relr.dyn` section of one packed relative relocation, as readelf prints it, must fail
#     only the declared count.
view=tests/aarch64/elf_view.py
# viewfails IMAGE KIND RULE...: elf_view.py's failures of IMAGE as KIND (none: it passes).
viewfails() { python3 -I "$view" check "$@" 2>&1; }
# ctl IMAGE WHAT WANT KIND RULE...: the control IMAGE (WHAT) must fail elf_view.py's check as
# KIND with exit 1 (a reader's error exits 3) and exactly the failures WANT names, one line
# each: WANT is the failures' messages, separated by `;`, each the start of its line after
# `FAIL: IMAGE: `.
ctl() {
  local img=$1 what=$2 want=$3 v w s=0 ok=1 ws; shift 3
  v=$(viewfails "$img" "$@") || s=$?
  IFS=';' read -r -a ws <<< "$want"
  [ $s -eq 1 ] && [ "$(grep -c . <<< "$v")" -eq ${#ws[@]} ] || ok=0
  for w in "${ws[@]}"; do grep -qF -- "FAIL: $img: $w" <<< "$v" || ok=0; done
  [ $ok = 1 ] || { echo "FAIL: the $1 check of $what (status $s) does not fail exactly with: $want; it prints: ${v:-nothing}"; fail=1; }
}
tr0=$tmp/textrel
printf '%s\n' '	.text' '	.globl	lx_tr' '	.p2align 3' '	.xword	lx_pd' '	.data' '	.globl	lx_pd' 'lx_pd:' '	.xword	0' \
  '	.section .note.GNU-stack,"",%progbits' > "$tr0.s"
if as --fatal-warnings "$tr0.s" -o "$tr0.o" 2> "$tr0.err" && ld -shared -z notext -o "$tr0.so" "$tr0.o" 2>> "$tr0.err"; then
  ctl "$tr0.so" "the TEXTREL control (a preemptible word in .text)" "has TEXTREL" shared rels
  if ld -shared -z text -o "$tr0-z.so" "$tr0.o" 2> "$tr0-z.err"; then echo "FAIL: ld -z text links the TEXTREL control"; fail=1
  elif ! grep -q 'read-only segment has dynamic relocations' "$tr0-z.err"; then
    echo "FAIL: ld -z text refuses the TEXTREL control, but not for its text relocation:"; head -2 "$tr0-z.err"; fail=1; fi
else echo "FAIL: as or ld fails on the TEXTREL control:"; head -3 "$tr0.err"; fail=1; fi
tf=$fail
if ! as --fatal-warnings "$tmp/tls-lib.s" -o "$tmp/tls-lib.o" 2> "$tmp/tls-lib.err" ||
   ! ld -shared -z text -soname libtlsext.so -o "$tmp/libtlsext.so" "$tmp/tls-lib.o" 2>> "$tmp/tls-lib.err"; then
  echo "FAIL: as or ld fails on tls-lib.s:"; head -5 "$tmp/tls-lib.err"; fail=1
else
  viewfails "$tmp/libtlsext.so" shared rels || fail=1
  # Its control: the same source with the stack note flagged executable.
  sed 's/^\(\.section \.note\.GNU-stack,\)""/\1"x"/' "$tmp/tls-lib.s" > "$tmp/tls-libx.s"
  if ! cmp -s "$tmp/tls-lib.s" "$tmp/tls-libx.s" && as --fatal-warnings "$tmp/tls-libx.s" -o "$tmp/tls-libx.o" 2> "$tmp/tls-libx.err" &&
     ld -shared -z text -soname libtlsext.so -o "$tmp/libtlsextx.so" "$tmp/tls-libx.o" 2>> "$tmp/tls-libx.err"; then
    ctl "$tmp/libtlsextx.so" "libtlsext.so with an executable stack" "its stack is not exactly RW: PT_GNU_STACK RWE" shared rels
  else echo "FAIL: the executable-stack control of libtlsext.so does not build:"; head -3 "$tmp/tls-libx.err" 2>/dev/null; fail=1; fi
fi
for spec in exec:static desc:shared desc-local:shared ie:shared ie-local:shared both:shared dyn:pie; do
  IFS=: read -r n k <<< "$spec"; b=$tmp/tls-$n
  case $k in
    static) lcmd=(ld -e l_start -o "$b.elf" "$b.o") ;;
    shared) lcmd=(ld -shared -z text -o "$b.elf" "$b.o") ;;
    pie) lcmd=(ld -pie -z text -e l_start -o "$b.elf" "$b.o" "$tmp/libtlsext.so") ;;
  esac
  if ! as --fatal-warnings "$b.s" -o "$b.o" 2> "$b.err" || ! "${lcmd[@]}" 2>> "$b.err"; then
    echo "FAIL: as or ld fails on the TLS image $n:"; head -10 "$b.err"; fail=1; continue
  fi
  rules=(rels); [ "$k" = pie ] && rules+=(needs=libtlsext.so)
  viewfails "$b.elf" "$k" "${rules[@]}" || fail=1
  # The kinds' controls, each linked from the same object.
  if [ "$k" = static ]; then
    if ld -pie -e l_start -o "$b-pie.elf" "$b.o" 2> "$b-pie.err"; then ctl "$b-pie.elf" "$n linked -pie" "a pie image, not static" static
    else echo "FAIL: ld -pie fails on the TLS image $n (the static-executable check's control):"; head -3 "$b-pie.err"; fail=1; fi
    if ld -e l_start --no-dynamic-linker -o "$b-dyn.elf" "$b.o" --no-as-needed "$tmp/libtlsext.so" 2> "$b-dyn.err"; then
      ctl "$b-dyn.elf" "$n linked against libtlsext.so without an interpreter" \
        "a other (ET_EXEC, no PT_INTERP, a PT_DYNAMIC) image, not static" static
    else echo "FAIL: ld fails on the TLS image $n against libtlsext.so (the static-executable check's control):"; head -3 "$b-dyn.err"; fail=1; fi
  fi
  if [ "$k" = pie ]; then
    if ld -shared -z text -o "$b-so.elf" "$b.o" 2> "$b-so.err"; then
      ctl "$b-so.elf" "$n linked -shared without libtlsext.so" "a shared image, not pie;does not need libtlsext.so" pie needs=libtlsext.so
    else echo "FAIL: ld -shared fails on the TLS image $n (the PIE check's control):"; head -3 "$b-so.err"; fail=1; fi
    if ld -pie -z text --no-dynamic-linker -e l_start -o "$b-noi.elf" "$b.o" "$tmp/libtlsext.so" 2> "$b-noi.err"; then
      ctl "$b-noi.elf" "$n linked -pie --no-dynamic-linker" \
        "a other (ET_DYN, DF_1_PIE, no PT_INTERP, a PT_DYNAMIC) image, not pie" pie needs=libtlsext.so
    else echo "FAIL: ld --no-dynamic-linker fails on the TLS image $n (the PIE check's control):"; head -3 "$b-noi.err"; fail=1; fi
  fi
  x objcopy -O binary --only-section=.text "$b.elf" "$b.bin"
  x nm "$b.elf" > "$b-syms.txt"
  x readelf -rW "$b.elf" > "$b-relocs.txt"
  x readelf -lW "$b.elf" > "$b-segs.txt"
  awk '$1 == "TLS" { print $NF; f = 1 } END { if (!f) print "0" }' "$b-segs.txt" > "$b-tls.txt"
done
# The rels rule's controls, each a copy of an image with one change, each failing exactly as
# named: the desc image with DT_PLTRELSZ (its descriptors' table) set to 0, with its PT_DYNAMIC
# header made PT_NULL (its sections, .dynamic among them, intact), with DT_SYMTAB one symbol
# (24 bytes) on; the ie image with DT_RELAENT 8. The duplicate-tag controls append a second
# DT_PLTREL 7 to the desc image, and a second DT_RELAENT 24 (the same value) to the ie image,
# each relinked from its object with one spare dynamic slot (`--spare-dynamic-tags 1`) to hold
# it, so that they need no tag ld may leave out (DT_HASH is absent with --hash-style=gnu, the
# default of Ubuntu's ld) and no spare slots by default.
symtab=$(python3 -I "$view" tag "$tmp/tls-desc.elf" SYMTAB) || symtab=0
for img in desc ie; do
  [ -f "$tmp/tls-$img.elf" ] || continue
  if ld -shared -z text --spare-dynamic-tags 1 -o "$tmp/tls-$img-spare.elf" "$tmp/tls-$img.o" 2> "$tmp/tls-$img-spare.err"; then
    viewfails "$tmp/tls-$img-spare.elf" shared rels || fail=1
  else echo "FAIL: ld --spare-dynamic-tags 1 fails on the TLS image $img:"; head -3 "$tmp/tls-$img-spare.err"; fail=1; fi
done
nc=0
while IFS='|' read -r img c want; do
  i=$tmp/tls-$img.elf o=$tmp/tls-$img-ctl$nc.elf; nc=$((nc + 1))
  [ -f "$i" ] || continue
  if python3 -I "$view" patch "$i" "$o" "$c"; then ctl "$o" "the $img image with $c" "$want" shared rels
  else echo "FAIL: the $img image has no one entry to patch for $c (the rels rule's control)"; fail=1; fi
done <<CTL
desc|PLTRELSZ=0|the loader's relocation tables [none] are not the relocation sections
desc|nodynamic|a other (ET_DYN, no PT_INTERP, no PT_DYNAMIC) image, not shared;the loader's relocation tables [none] are not the relocation sections;the SHT_RELA section at 0x
desc|SYMTAB=$((symtab + 24))|the SHT_RELA section at
desc-spare|+PLTREL=7|a other (2 DT_PLTREL entries) image, not shared
ie|RELAENT=8|DT_RELAENT is [8], not one 24 with DT_RELA
ie-spare|+RELAENT=24|a other (2 DT_RELAENT entries) image, not shared
CTL
if [ $fail -eq $tf ]; then
  "$exe" tlslink "$mode" "$seed" "$tmp" || fail=1
  # The controls, after their twin above, each on a copy of the dumps with the desc image's
  # relocations changed: a copy of its first TLSDESC row as an R_AARCH64_TLS_DTPMOD64 at another
  # offset, and as a TLSDESC for another symbol at a fresh offset, appended (each must exit 1
  # with exactly that failure); ext2's TLSDESC row moved to ext's offset (exit 1, the storage
  # failure once, and every other failure at an access to ext2, whose words now name ext's
  # descriptor); and a `.relr.dyn` section of one entry appended (exit 1, exactly the count's
  # failure).
  first=$(grep -m1 R_AARCH64_TLSDESC "$tmp/tls-desc-relocs.txt")
  ext=$(awk '$3 == "R_AARCH64_TLSDESC" && $5 == "ext" { print $1 }' "$tmp/tls-desc-relocs.txt")
  for k in dtpmod other share relr; do
    c=$tmp/tlsctl-$k; mkdir -p "$c"; cp "$tmp"/tls-* "$c"/
    one=1
    case $k in
      dtpmod) row=$(sed 's/^[0-9a-f]*/00000000000ffff8/; s/R_AARCH64_TLSDESC /R_AARCH64_TLS_DTPMOD64/' <<< "$first")
        want="a dynamic relocation no instance uses: R_AARCH64_TLS_DTPMOD64 at ffff8" ;;
      other) row=$(sed 's/^[0-9a-f]*/00000000000fffe0/; s/ ext2* + / lx_unused + /' <<< "$first")
        want="a dynamic relocation no instance uses: R_AARCH64_TLSDESC at fffe0 (lx_unused + 0)" ;;
      share) row="ext2's TLSDESC row at $ext"; one=""
        awk -v o="$ext" '$3 == "R_AARCH64_TLSDESC" && $5 == "ext2" { $1 = o } { print }' "$tmp/tls-desc-relocs.txt" > "$c/tls-desc-relocs.txt"
        want="two dynamic relocations share storage: R_AARCH64_TLSDESC at $(sed 's/^0*//' <<< "$ext") (" ;;
      relr) row="Relocation section '.relr.dyn' at offset 0x1d0 contains 1 entry which relocates 1 location:"
        printf '%s\n' "" "$row" "Index: Entry            Address           Symbolic Address" \
          "0000:  0000000000020008 0000000000020008  l_relr" >> "$c/tls-desc-relocs.txt"
        n=$(awk '$3 ~ /^R_AARCH64_/' "$tmp/tls-desc-relocs.txt" | wc -l)
        want="the dump declares $((n + 1)) dynamic relocations, but has $n relocation rows" ;;
    esac
    # An appended row, with its section's (the last one's) declared count one more.
    case $k in dtpmod|other) printf '%s\n' "$row" |
      awk 'FNR == NR { r = $0; next } { l[++n] = $0 } /^Relocation section / { h = n }
        END { split(l[h], w, " "); for (i in w) if (w[i] == "contains") c = w[i + 1]
              sub(/contains [0-9]+ entr[a-z]*/, "contains " (c + 1) " entries", l[h])
              for (i = 1; i <= n; i++) print l[i]; print r }' - "$tmp/tls-desc-relocs.txt" > "$c/tls-desc-relocs.txt" ;; esac
    s=0; "$exe" tlslink "$mode" "$seed" "$c" > "$c/out" 2>&1 || s=$?
    nf=$(grep -c '^FAIL' "$c/out")
    if [ $s -ne 1 ] || [ "$(grep -cF "FAIL tls-desc: $want" "$c/out")" -ne 1 ] ||
       { [ -n "$one" ] && [ "$nf" -ne 1 ]; } ||
       { [ -z "$one" ] && grep '^FAIL' "$c/out" | grep -vF "FAIL tls-desc: $want" | grep -qv 'tlsdesc[_a-z0-9]*:ext2'; }; then
      echo "FAIL: the TLS link stage's control ($k: $row) does not fail as it should (status $s, $nf failures):"; grep FAIL "$c/out" | head -3; fail=1
    fi
  done
fi

# A GOT reference with an addend, in GNU's own syntax (`:got:ext+8`; Kraken cannot print it,
# and the checker refuses the AST forms): as accepts it and writes the +8 in both
# relocations, and ld drops it, linking each to ext's own slot (the same words as without
# the addend, and no slot holding ext+8): why `:got:` and `:got_lo12:` take no addend.
# Its image, from a source with a flagless .note.GNU-stack, must be a static executable in the
# loader's view.
ga="$tmp/got-addend"
printf '%s\n' '	.text' '	.globl	l_start' '	.p2align 12' 'l_start:' \
  '	adrp	x0, :got:ext+8' '	ldr	x0, [x0, :got_lo12:ext+8]' \
  '	adrp	x0, :got:ext' '	ldr	x0, [x0, :got_lo12:ext]' \
  '	.data' '	.globl	ext' '	.p2align 3' 'ext:' '	.quad	1, 2, 3' '	.section .note.GNU-stack,"",%progbits' > "$ga.s"
f0=$fail
if ! as --fatal-warnings "$ga.s" -o "$ga.o" 2> "$ga.err" || ! ld -e l_start -o "$ga.elf" "$ga.o" 2>> "$ga.err"; then
  echo "FAIL: as or ld rejects GNU's GOT addend syntax:"; head -5 "$ga.err"; fail=1
else
  python3 -I tests/aarch64/elf_view.py check "$ga.elf" static || fail=1
  x readelf -rW "$ga.o" > "$ga-relocs.txt"
  for r in ADR_GOT_PAGE LD64_GOT_LO12_NC; do
    grep -qE "R_AARCH64_$r +0+ ext \+ 8\$" "$ga-relocs.txt" ||
      { echo "FAIL: as writes no R_AARCH64_$r against ext + 8:"; cat "$ga-relocs.txt"; fail=1; }
  done
  x objcopy -O binary --only-section=.text "$ga.elf" "$ga-text.bin"
  x objcopy -O binary --only-section=.got "$ga.elf" "$ga-got.bin"
  read -r w0 w1 w2 w3 _ <<< "$(od -An -tx4 -v -N 16 "$ga-text.bin" | tr -s ' \n' ' ')"
  { [ -n "${w3:-}" ] && [ "$w0 $w1" = "$w2 $w3" ]; } ||
    { echo "FAIL: ld links :got:ext+8 to other words ($w0 $w1) than :got:ext (${w2:-} ${w3:-})"; fail=1; }
  e=$(nm "$ga.elf" | awk '$3 == "ext" { print $1 }')
  e8=$(printf '%016x' $((0x$e + 8)))
  slots=$(od -An -tx8 -v "$ga-got.bin" | tr -s ' \n' ' ')
  case " $slots " in *" $e "*) ;; *) echo "FAIL: no .got slot holds ext ($e): $slots"; fail=1 ;; esac
  case " $slots " in *" $e8 "*) echo "FAIL: a .got slot holds ext+8 ($e8): ld kept the addend"; fail=1 ;; esac
fi
[ $fail -eq $f0 ] && echo "a64-encoding-oracle: as writes :got:ext+8 and :got_lo12:ext+8 with addend 8, and ld drops it (ext's own slot)"

# The text path: objdump of as's object and of our words (`.inst`, with `.reloc`).
if ! as --fatal-warnings "$tmp/ours.s" -o "$tmp/ours.o" 2> "$tmp/ours.err"; then
  echo "FAIL: as rejects our words and relocations:"; head -20 "$tmp/ours.err"; exit 1
fi
for o in as:cases ours:ours; do
  if ! objdump -drz --no-show-raw-insn -w "$tmp/${o#*:}.o" > "$tmp/dis_${o%%:*}.txt"; then
    echo "FAIL: objdump failed on ${o#*:}.o"; exit 1
  fi
done
"$exe" text "$mode" "$seed" "$tmp" || fail=1

# The refused samples: as rejects each, or accepts it as a documented refusal.
# A rejection is `as` exiting 1 with an error (or, being fatal, a warning) at the sample's
# line; any other status (a crash) fails.
rst=0; as --fatal-warnings "$tmp/refused.s" -o "$tmp/refused.o" 2> "$tmp/refused.err" || rst=$?
rmsg=$(grep -cE 'refused\.s:[0-9]+: (Error|Warning):' "$tmp/refused.err")
if ! { [ $rst -eq 1 ] && [ "$rmsg" -gt 0 ]; } && ! { [ $rst -eq 0 ] && [ "$rmsg" -eq 0 ]; }; then
  echo "FAIL: as exits $rst on refused.s with $rmsg rejections"; head -5 "$tmp/refused.err"; exit 1
fi
"$exe" split "$mode" "$seed" "$tmp" || exit 2
if ! as "$tmp/refused-ok.s" -o "$tmp/refused-ok.o" 2> "$tmp/refused-ok.err"; then
  echo "FAIL: as rejects lines of refused.s it accepted there:"; head -20 "$tmp/refused-ok.err"; exit 1
fi
x nm "$tmp/refused-ok.o" > "$tmp/refused-syms.txt"
objdump -drz --no-show-raw-insn -w "$tmp/refused-ok.o" > "$tmp/dis_refused.txt" || { echo "FAIL: objdump failed on refused-ok.o"; exit 1; }
# The CONSTRAINED UNPREDICTABLE exclusives (refused, and rejected above as warnings): without
# --fatal-warnings, as warns at every line and assembles each, and the decoder must refuse every
# word (`refusals`).
u="$tmp/unpredictable"
nu=$(grep -c "^	" "$u.s")
ust=0; as "$u.s" -o "$u.o" 2> "$u.err" || ust=$?
if [ $ust -ne 0 ] || [ "$nu" -eq 0 ]; then
  echo "FAIL: as exits $ust on unpredictable.s ($nu samples)"; head -5 "$u.err"; exit 1
fi
for i in $(grep -n "^	" "$u.s" | cut -d: -f1); do
  grep -q "unpredictable.s:$i: Warning:" "$u.err" ||
    { echo "FAIL: as assembles $(sed -n "${i}p" "$u.s" | sed 's/^\t//') without a warning"; fail=1; }
done
x objcopy -O binary --only-section=.text "$u.o" "$u.bin"
# The literal spellings at the dispatch boundary (gen's boundary.s, instructions Kraken has no
# constructor for): as assembles each, with --fatal-warnings, and `refusals` checks the words
# and that the decoder refuses each.
b="$tmp/boundary"
if ! as --fatal-warnings "$b.s" -o "$b.o" 2> "$b.err"; then
  echo "FAIL: as rejects boundary.s:"; head -5 "$b.err"; exit 1
fi
x objcopy -O binary --only-section=.text "$b.o" "$b.bin"
"$exe" refusals "$mode" "$seed" "$tmp" || fail=1

# The printer's rules (instrIssues, step 15.2) on the accepted samples.
"$exe" issues "$mode" "$seed" || fail=1

# Feature-gated forms: as rejects each without its feature's `.arch_extension` (gated-F.s has
# every other feature's), at every sample line.
# gated-F-on.s, the same lines after F's own `.arch_extension` alone, is the positive control: as
# must assemble it to the checker's words with F alone (gated-F-on.bin).
for spec in "pauth:retaa retab" \
    "lse:ldadd ldaddalb ldclrah ldeorl ldsetal swp swpalb casb cash cas casal casp caspal" \
    "rcpc:ldaprb ldaprh ldapr"; do
  f=${spec%%:*}; g="$tmp/gated-$f.s"
  lines=$(grep -n "^	" "$g" | cut -d: -f1)
  n=$(echo "$lines" | grep -c .)
  for mn in ${spec#*:}; do
    grep -qE "^	$mn( |\$)" "$g" || { echo "FAIL: gated-$f.s has no $mn"; fail=1; }
  done
  gst=0; as --fatal-warnings "$g" -o "$tmp/g.o" 2> "$tmp/g.err" || gst=$?
  [ $gst -eq 1 ] || { echo "FAIL: as exits $gst on gated-$f.s, not 1"; fail=1; }
  f0=$fail
  for i in $lines; do
    if ! grep -q "gated-$f.s:$i: Error: selected processor does not support" "$tmp/g.err"; then
      echo "FAIL: as accepts a feature-gated form without .arch_extension $f: $(sed -n "${i}p" "$g")"; fail=1
    fi
  done
  if ! as --fatal-warnings "$tmp/gated-$f-on.s" -o "$tmp/g-on.o" 2> "$tmp/g-on.err"; then
    echo "FAIL: as rejects gated-$f-on.s, after .arch_extension $f alone:"; head -5 "$tmp/g-on.err"; fail=1
  else
    x objcopy -O binary --only-section=.text "$tmp/g-on.o" "$tmp/g-on.bin"
    cmp -s "$tmp/g-on.bin" "$tmp/gated-$f-on.bin" ||
      { echo "FAIL: as's words for gated-$f-on.s differ from the checker's with $f alone"; fail=1; }
  fi
  [ $fail -eq $f0 ] && echo "a64-encoding-oracle: as rejects all $n feature-gated samples without .arch_extension $f, and assembles them after it alone to the checker's words"
done

# The accepted instances printed as their word (`.inst`, AArch64.printInstr: a store-exclusive
# with status wzr and base sp): as warns of each one's mnemonic (inst.s), which
# --fatal-warnings makes a rejection, and, without it, assembles each to that word
# (inst-words.s).
nw=$(grep -c "^	" "$tmp/inst.s")
ist=0; as "$tmp/inst.s" -o "$tmp/inst.o" 2> "$tmp/inst.err" || ist=$?
f0=$fail
if [ "$nw" -eq 0 ]; then
  echo "FAIL: no accepted instance is printed as its word"; fail=1
elif [ $ist -ne 0 ] || ! as --fatal-warnings "$tmp/inst-words.s" -o "$tmp/inst-words.o" 2> "$tmp/inst-words.err"; then
  echo "FAIL: as rejects inst.s (exit $ist) or inst-words.s:"; head -5 "$tmp/inst.err" "$tmp/inst-words.err"; fail=1
else
  for i in $(grep -n "^	" "$tmp/inst.s" | cut -d: -f1); do
    grep -q "inst.s:$i: Warning: unpredictable: identical base and status registers" "$tmp/inst.err" ||
      { echo "FAIL: as assembles $(sed -n "${i}p" "$tmp/inst.s" | sed 's/^\t//') without a warning, so its word need not be printed"; fail=1; }
  done
  x objcopy -O binary --only-section=.text "$tmp/inst.o" "$tmp/inst.bin"
  x objcopy -O binary --only-section=.text "$tmp/inst-words.o" "$tmp/inst-words.bin"
  cmp -s "$tmp/inst.bin" "$tmp/inst-words.bin" ||
    { echo "FAIL: as's words for the mnemonics differ from the printed words"; fail=1; }
fi
[ $fail -eq $f0 ] && echo "a64-encoding-oracle: as warns of all $nw instances printed as their word, and assembles each mnemonic to the word printed"

[ $fail -eq 0 ] && echo "a64-encoding-oracle ($mode, $(as --version | head -1 | sed -E 's/\([^)]*\)//g' | grep -oE '[0-9]+\.[0-9]+(\.[0-9]+)?' | head -1)): ok"
exit $fail
