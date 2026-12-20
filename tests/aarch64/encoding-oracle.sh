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
# The malformed casp words (an odd first register in a pair: fields `as` never emits), which
# the decoder refuses (gen): objdump must call every one undefined.
mf="$tmp/malformed"
nm_=$(grep -c "\.inst" "$mf.s")
x as "$mf.s" -o "$mf.o"
objdump -d "$mf.o" > "$mf.dis" || { echo "FAIL: objdump failed on malformed.o"; exit 1; }
nu_=$(grep -cE '^ +[0-9a-f]+:.*; undefined$' "$mf.dis")
ni_=$(grep -cE '^ +[0-9a-f]+:' "$mf.dis")
if [ "$nm_" -eq 0 ] || [ "$nu_" -ne "$nm_" ] || [ "$ni_" -ne "$nm_" ]; then
  echo "FAIL: objdump calls $nu_ of the $nm_ malformed casp words undefined ($ni_ lines)"; grep -vE '; undefined$' "$mf.dis" | grep -E '^ +[0-9a-f]+:' | head -5; fail=1
else
  echo "a64-encoding-oracle: objdump calls all $nm_ malformed casp words undefined"
fi
# The probe words of the decoder (gen's mutants.s: single-bit mutants and field sweeps of the
# accepted words of step 20.5's forms), which objdump decodes in batches, and the decoder's
# readings of them (mutants-dec.s), which as assembles back (without --fatal-warnings: a status
# wzr store-exclusive at sp warns); `refusals` compares the two. Some objdump versions abort on
# some words (Ubuntu's 2.42, an assertion in get_sreg_qualifier_from_value): a batch objdump
# aborts on is bisected down to the words it aborts on alone, which go to mutants-crash.txt,
# for `refusals` to count and leave out of the comparison (it fails if there are too many, or
# if the decoder accepts one).
mu="$tmp/mutants"
tail -n +2 "$mu.s" > "$mu.lines"
: > "$mu.dis"; : > "$mu-crash.txt"
# Disassemble lines $1 to $2 of mutants.lines, appending objdump's instruction lines to
# mutants.dis, or bisect if objdump aborts (SIGABRT, status 134). Any other failure fails at
# once. So does a word objdump aborts on past the budget of 64 (as `refusals`' maxCrashes), a
# batch abort that neither half's words account for (objdump disassembles both halves, so no
# word alone is the cause), and more objdump calls than the budget's bisections can need (64
# words, a path of at most 2 calls a level each, 21 levels for 2^20 probe lines), so the
# bisection stays bounded whatever objdump does.
probe_calls=0
probe_dis() {
  local lo=$1 hi=$2 st=0
  probe_calls=$((probe_calls + 1))
  if [ $probe_calls -gt $((1 + 64 * 2 * 21)) ]; then
    echo "FAIL: more than $((1 + 64 * 2 * 21)) objdump calls bisecting the probe words"; exit 1
  fi
  { echo ".text"; sed -n "${lo},${hi}p" "$mu.lines"; } > "$mu.part.s"
  x as --fatal-warnings "$mu.part.s" -o "$mu.part.o"
  (ulimit -c 0; objdump -d -M no-aliases "$mu.part.o" > "$mu.part.dis" 2> "$mu.part.err") || st=$?
  if [ $st -eq 0 ]; then
    grep -E '^ +[0-9a-f]+:' "$mu.part.dis" >> "$mu.dis"
  elif [ $st -ne 134 ]; then
    echo "FAIL: objdump exits $st (not an abort) on probe lines $lo to $hi:"; head -3 "$mu.part.err"; exit 1
  elif [ "$lo" -eq "$hi" ]; then
    sed -n "${lo}p" "$mu.lines" >> "$mu-crash.txt"
    if [ "$(wc -l < "$mu-crash.txt")" -gt 64 ]; then
      echo "FAIL: objdump aborts on more than 64 probe words alone:"; head -5 "$mu-crash.txt"; exit 1
    fi
  else
    local mid=$(( (lo + hi) / 2 )) before
    before=$(wc -l < "$mu-crash.txt")
    probe_dis "$lo" "$mid"; probe_dis $((mid + 1)) "$hi"
    if [ "$(wc -l < "$mu-crash.txt")" -eq "$before" ]; then
      echo "FAIL: objdump aborts on probe lines $lo to $hi, but on no word of them alone"; exit 1
    fi
  fi
}
probe_dis 1 "$(wc -l < "$mu.lines")"
if ! as "$mu-dec.s" -o "$mu-dec.o" 2> "$mu-dec.err"; then
  echo "FAIL: as rejects the decoder's readings of the mutants:"; grep -E 'Error' "$mu-dec.err" | head -10; exit 1
fi
x objcopy -O binary --only-section=.text "$mu-dec.o" "$mu-dec.bin"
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
    if ! grep -q "gated-$f.s:$i: \(Error\|Warning\):" "$tmp/g.err"; then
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
    grep -q "inst.s:$i: Warning:" "$tmp/inst.err" ||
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
