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
# kinds against the .got slots ld fills.
if ! as --fatal-warnings "$tmp/link.s" -o "$tmp/link.o" 2> "$tmp/link.err" ||
   ! xargs ld -e l_start -o "$tmp/link.elf" "$tmp/link.o" < "$tmp/link-args.txt" 2>> "$tmp/link.err"; then
  echo "FAIL: as or ld fails on the instances with external fixups:"; head -20 "$tmp/link.err"; fail=1
else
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
# defines ext and ext2): dynamic relocations are allowed here, but no TEXTREL: the shared and PIE
# links are `-z text`, every image's loader relocation tables (DT_RELA, DT_JMPREL and their
# sizes) must be exactly the relocation sections whose dump the stage reads (`loaderrels`; its
# control: the desc image with DT_PLTRELSZ 0 fails), the exec image must be a static executable (`execof`: ET_EXEC, no
# PT_INTERP, no PT_DYNAMIC; its controls: the same object linked -pie, and linked against
# libtlsext.so with --no-dynamic-linker, fail), the dyn image a PIE needing
# libtlsext.so (`pieof`; its control: the same object linked -shared without it fails), and every image's dynamic section must have
# no TEXTREL tag (`notextrel`;
# its control: a shared library with a preemptible data word in .text, linked `-z notext`, whose
# dynamic section readelf reads, has the tag, and `ld -z text` refuses it with "read-only
# segment has dynamic relocations"), and no DT_RELR (packed relative relocations, which the
# stage does not read). Our words, resolved with the tables read from each image, or the relaxed
# words, must be ld's, every relocation the dump declares a row read, no two rows' storage
# overlapping (16 bytes a descriptor, 8 any other), and every dynamic relocation row the very one
# an instance uses (A64EncodingOracle tlslink; its controls, each on the desc image's dump: an
# extra R_AARCH64_TLS_DTPMOD64 row, and an extra TLSDESC row for another symbol at a fresh
# offset, must each be the one failure; ext2's TLSDESC row moved to ext's must fail the storage
# check once, every other failure at an access to ext2; and a `.relr.dyn` section of one packed
# relative relocation, as readelf prints it, must fail only the declared count).
notextrel() {
  local d
  d=$(readelf -dW "$1" 2>&1) || { echo "FAIL: readelf -dW $1 fails: $(head -1 <<< "$d")"; return 1; }
  if grep -q TEXTREL <<< "$d"; then echo "FAIL: $1 has TEXTREL"; return 1; fi
  if grep -q '(RELR)' <<< "$d"; then echo "FAIL: $1 has DT_RELR"; return 1; fi
}
# loaderrels IMAGE: the relocations the loader sees are exactly the section dump's (readelf -r,
# which the stage reads): the tables DT_RELA/DT_RELASZ and DT_JMPREL/DT_PLTRELSZ point to, as
# (address, size), are exactly the allocated SHT_RELA sections, and there is no DT_REL table. A
# section the dynamic section does not cover, or covers only in part, fails. (Read from the ELF
# itself: readelf 2.46's -rD prints no rows for a DT_JMPREL table without DT_RELAENT.)
loaderrels() {
  python3 -I - "$1" <<'PY' || { echo "FAIL: $1: the relocations the loader sees are not the relocation sections'"; return 1; }
import struct, sys
d = open(sys.argv[1], "rb").read()
shoff, = struct.unpack_from("<Q", d, 0x28); shentsize, shnum = struct.unpack_from("<HH", d, 0x3a)
secs, tags = set(), {}
for i in range(shnum):
    _, typ, flags, addr, off, size = struct.unpack_from("<IIQQQQ", d, shoff + i * shentsize)
    if typ == 4 and flags & 2 and size:  # SHT_RELA, SHF_ALLOC
        secs.add((addr, size))
    if typ == 9 and flags & 2:  # SHT_REL
        sys.exit(1)
    if typ == 6:  # SHT_DYNAMIC
        for e in range(off, off + size, 16):
            t, v = struct.unpack_from("<qQ", d, e)
            if t == 0: break
            tags.setdefault(t, []).append(v)
one = lambda t: tags[t][0] if len(tags.get(t, [])) == 1 else None
if 17 in tags or 18 in tags:  # DT_REL, DT_RELSZ
    sys.exit(1)
tables = set()
for a, z in ((7, 8), (23, 2)):  # DT_RELA/DT_RELASZ, DT_JMPREL/DT_PLTRELSZ
    if a in tags or z in tags:
        if one(a) is None or one(z) is None: sys.exit(1)
        if one(z): tables.add((one(a), one(z)))
sys.exit(0 if tables == secs else 1)
PY
}
# execof IMAGE: IMAGE is a static executable (ET_EXEC, no PT_INTERP, no PT_DYNAMIC: so no
# DT_NEEDED), the exec image's kind (a PIE, or an executable linked against a library without
# an interpreter, relaxes alike, but is not the case the stage claims).
execof() {
  local h l
  h=$(readelf -hW "$1" 2>&1) && l=$(readelf -lW "$1" 2>&1) || { echo "FAIL: readelf fails on $1"; return 1; }
  [ "$(awk '$1 == "Type:" { print $2 }' <<< "$h")" = EXEC ] || { echo "FAIL: $1 is not ET_EXEC"; return 1; }
  if grep -qE '^ +INTERP ' <<< "$l"; then echo "FAIL: $1 has a program interpreter"; return 1; fi
  if grep -qE '^ +DYNAMIC ' <<< "$l"; then echo "FAIL: $1 has a dynamic section"; return 1; fi
}
# pieof IMAGE: IMAGE is a PIE (ET_DYN with DF_1_PIE) that needs libtlsext.so, the TLS provider of
# the dyn image (a shared object, or a link without the provider, relaxes the descriptor alike).
pieof() {
  local h d
  h=$(readelf -hW "$1" 2>&1) && d=$(readelf -dW "$1" 2>&1) || { echo "FAIL: readelf fails on $1"; return 1; }
  [ "$(awk '$1 == "Type:" { print $2 }' <<< "$h")" = DYN ] && grep -qE 'FLAGS_1.*[ :]PIE( |$)' <<< "$d" ||
    { echo "FAIL: $1 is not a PIE (ET_DYN with DF_1_PIE)"; return 1; }
  grep -qE '\(NEEDED\) +Shared library: \[libtlsext\.so\]' <<< "$d" ||
    { echo "FAIL: $1 does not need libtlsext.so"; return 1; }
}
tr0=$tmp/textrel
printf '%s\n' '	.text' '	.globl	lx_tr' '	.p2align 3' '	.xword	lx_pd' '	.data' '	.globl	lx_pd' 'lx_pd:' '	.xword	0' > "$tr0.s"
if as --fatal-warnings "$tr0.s" -o "$tr0.o" 2> "$tr0.err" && ld -shared -z notext -o "$tr0.so" "$tr0.o" 2>> "$tr0.err"; then
  if ! d=$(readelf -dW "$tr0.so" 2>&1); then echo "FAIL: readelf -dW fails on the TEXTREL control: $(head -1 <<< "$d")"; fail=1
  elif ! grep -q '(TEXTREL)' <<< "$d" || notextrel "$tr0.so" > /dev/null; then
    echo "FAIL: the TEXTREL control (a preemptible word in .text) has no TEXTREL, or notextrel accepts it"; fail=1; fi
  if ld -shared -z text -o "$tr0-z.so" "$tr0.o" 2> "$tr0-z.err"; then echo "FAIL: ld -z text links the TEXTREL control"; fail=1
  elif ! grep -q 'read-only segment has dynamic relocations' "$tr0-z.err"; then
    echo "FAIL: ld -z text refuses the TEXTREL control, but not for its text relocation:"; head -2 "$tr0-z.err"; fail=1; fi
else echo "FAIL: as or ld fails on the TEXTREL control:"; head -3 "$tr0.err"; fail=1; fi
tf=$fail
if ! as --fatal-warnings "$tmp/tls-lib.s" -o "$tmp/tls-lib.o" 2> "$tmp/tls-lib.err" ||
   ! ld -shared -z text -soname libtlsext.so -o "$tmp/libtlsext.so" "$tmp/tls-lib.o" 2>> "$tmp/tls-lib.err"; then
  echo "FAIL: as or ld fails on tls-lib.s:"; head -5 "$tmp/tls-lib.err"; fail=1
fi
for spec in exec:exec desc:shared desc-local:shared ie:shared ie-local:shared both:shared dyn:pie; do
  IFS=: read -r n k <<< "$spec"; b=$tmp/tls-$n
  case $k in
    exec) lcmd=(ld -e l_start -o "$b.elf" "$b.o") ;;
    shared) lcmd=(ld -shared -z text -o "$b.elf" "$b.o") ;;
    pie) lcmd=(ld -pie -z text -e l_start -o "$b.elf" "$b.o" "$tmp/libtlsext.so") ;;
  esac
  if ! as --fatal-warnings "$b.s" -o "$b.o" 2> "$b.err" || ! "${lcmd[@]}" 2>> "$b.err"; then
    echo "FAIL: as or ld fails on the TLS image $n:"; head -10 "$b.err"; fail=1; continue
  fi
  notextrel "$b.elf" || fail=1
  loaderrels "$b.elf" || fail=1
  if [ "$k" = exec ]; then
    execof "$b.elf" || fail=1
    # Its controls: the same object linked -pie, and linked against libtlsext.so without an
    # interpreter, must each not pass.
    if ld -pie -e l_start -o "$b-pie.elf" "$b.o" 2> "$b-pie.err"; then
      if execof "$b-pie.elf" > /dev/null; then echo "FAIL: the static-executable check accepts $n linked -pie"; fail=1; fi
    else echo "FAIL: ld -pie fails on the TLS image $n (the static-executable check's control):"; head -3 "$b-pie.err"; fail=1; fi
    if ld -e l_start --no-dynamic-linker -o "$b-dyn.elf" "$b.o" --no-as-needed "$tmp/libtlsext.so" 2> "$b-dyn.err"; then
      if ! readelf -dW "$b-dyn.elf" | grep -qE '\(NEEDED\) +Shared library: \[libtlsext\.so\]'; then
        echo "FAIL: the static-executable check's control $n against libtlsext.so does not need it"; fail=1
      elif execof "$b-dyn.elf" > /dev/null; then echo "FAIL: the static-executable check accepts $n linked against libtlsext.so"; fail=1; fi
    else echo "FAIL: ld fails on the TLS image $n against libtlsext.so (the static-executable check's control):"; head -3 "$b-dyn.err"; fail=1; fi
  fi
  if [ "$k" = pie ]; then
    pieof "$b.elf" || fail=1
    # Its control: the same object linked -shared, without the provider, must not pass.
    if ld -shared -z text -o "$b-so.elf" "$b.o" 2> "$b-so.err"; then
      if pieof "$b-so.elf" > /dev/null; then echo "FAIL: the PIE check accepts $n linked -shared without libtlsext.so"; fail=1; fi
    else echo "FAIL: ld -shared fails on the TLS image $n (the PIE check's control):"; head -3 "$b-so.err"; fail=1; fi
  fi
  x objcopy -O binary --only-section=.text "$b.elf" "$b.bin"
  x nm "$b.elf" > "$b-syms.txt"
  x readelf -rW "$b.elf" > "$b-relocs.txt"
  x readelf -lW "$b.elf" > "$b-segs.txt"
  awk '$1 == "TLS" { print $NF; f = 1 } END { if (!f) print "0" }' "$b-segs.txt" > "$b-tls.txt"
done
# loaderrels's control: a copy of the desc image with DT_PLTRELSZ (its descriptors' table) set to
# 0 must fail it.
if [ -f "$tmp/tls-desc.elf" ]; then
  if python3 -I - "$tmp/tls-desc.elf" "$tmp/tls-desc-norel.elf" <<'PY'
import struct, sys
d = bytearray(open(sys.argv[1], "rb").read())
shoff, = struct.unpack_from("<Q", d, 0x28); shentsize, shnum = struct.unpack_from("<HH", d, 0x3a)
hit = 0
for i in range(shnum):
    typ, = struct.unpack_from("<I", d, shoff + i * shentsize + 4)
    if typ == 6:  # SHT_DYNAMIC
        off, size = struct.unpack_from("<QQ", d, shoff + i * shentsize + 0x18)
        for e in range(off, off + size, 16):
            if struct.unpack_from("<q", d, e)[0] == 2:  # DT_PLTRELSZ
                struct.pack_into("<Q", d, e + 8, 0); hit += 1
open(sys.argv[2], "wb").write(d)
sys.exit(0 if hit == 1 else 1)
PY
  then if loaderrels "$tmp/tls-desc-norel.elf" > /dev/null; then echo "FAIL: loaderrels accepts the desc image with DT_PLTRELSZ 0"; fail=1; fi
  else echo "FAIL: the desc image has no one DT_PLTRELSZ to patch (loaderrels's control)"; fail=1; fi
fi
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
ga="$tmp/got-addend"
printf '%s\n' '	.text' '	.globl	l_start' '	.p2align 12' 'l_start:' \
  '	adrp	x0, :got:ext+8' '	ldr	x0, [x0, :got_lo12:ext+8]' \
  '	adrp	x0, :got:ext' '	ldr	x0, [x0, :got_lo12:ext]' \
  '	.data' '	.globl	ext' '	.p2align 3' 'ext:' '	.quad	1, 2, 3' > "$ga.s"
f0=$fail
if ! as --fatal-warnings "$ga.s" -o "$ga.o" 2> "$ga.err" || ! ld -e l_start -o "$ga.elf" "$ga.o" 2>> "$ga.err"; then
  echo "FAIL: as or ld rejects GNU's GOT addend syntax:"; head -5 "$ga.err"; fail=1
else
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
"$exe" refusals "$mode" "$seed" "$tmp" || fail=1

# The printer's rules (instrIssues, step 15.2) on the accepted samples.
"$exe" issues "$mode" "$seed" || fail=1

# Feature-gated forms: as rejects each without `.arch_extension pauth`.
n=$(($(wc -l < "$tmp/gated.s") - 1))
for g in retaa retab; do
  grep -qx "	$g" "$tmp/gated.s" || { echo "FAIL: gated.s has no $g"; fail=1; }
done
[ $n -eq 2 ] || { echo "FAIL: gated.s has $n samples, not 2"; fail=1; }
gst=0; as --fatal-warnings "$tmp/gated.s" -o "$tmp/g.o" 2> "$tmp/g.err" || gst=$?
[ $gst -eq 1 ] || { echo "FAIL: as exits $gst on gated.s, not 1"; fail=1; }
f0=$fail
for i in $(seq 2 $((n + 1))); do
  if ! grep -q "gated.s:$i: \(Error\|Warning\):" "$tmp/g.err"; then
    echo "FAIL: as accepts a feature-gated form without its directive: $(sed -n "${i}p" "$tmp/gated.s")"; fail=1
  fi
done
[ $fail -eq $f0 ] && echo "a64-encoding-oracle: as rejects all $n feature-gated samples without .arch_extension pauth"

[ $fail -eq 0 ] && echo "a64-encoding-oracle ($mode, $(as --version | head -1 | sed -E 's/\([^)]*\)//g' | grep -oE '[0-9]+\.[0-9]+(\.[0-9]+)?' | head -1)): ok"
exit $fail
