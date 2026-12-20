#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 layout and branch relaxation agree with GNU `as`: `lake exe a64-layout` prints the
# checked (relaxed) programs of tests/A64LayoutTests.lean (each branch class at the edges of its
# range, relaxation rounds, alignment padding that shrinks and grows, entries of one section
# name, `b.al`/`b.nv`, `adr`), and the AArch64 `as` on PATH must assemble each with
# --fatal-warnings (it rejects a conditional branch out of range, so a branch relaxation missed
# fails here), with every section of the size our layout gives it and every label at our
# offset. Each program of `rejected` (unrelaxed, one word past a branch's or `adr`'s range, or a
# 4-byte word whose folded value is 2^32) must be rejected by `as` with an out-of-range error
# ("too large for field" for the word), so the ranges the layout uses are `as`'s. The
# CI step "AArch64: layout and relaxation agree with as". Further AArch64 assemblers, such as
# other binutils versions, can be given in LXA_A64_EXTRA_AS, separated by spaces, or as
# binutils directories in LXA_A64_EXTRA_BIN (as for tests/aarch64/printed.sh).
set -euo pipefail
read -r -a extra <<< "${LXA_A64_EXTRA_AS:-}"
# LXA_A64_EXTRA_BIN, directories of other binutils under native names (separated by spaces, as
# for tests/aarch64/encoding-oracle.sh), adds each one's `as`; a directory without one fails. Relative paths
# are taken from the caller's working directory, before the `cd`.
read -r -a extraBin <<< "${LXA_A64_EXTRA_BIN:-}"
for d in "${extraBin[@]}"; do
  [ -x "$d/as" ] || { echo "LXA_A64_EXTRA_BIN: no as in $d" >&2; exit 1; }
  extra+=("$(cd "$d" && pwd)/as")
done
cd "$(dirname "$0")/../.."
lake build a64-layout >/dev/null || { echo "layout: build failed"; exit 2; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/a64-layout "$tmp"
# How many branch and `adr` destinations each fixture has (a relaxed pair counts two), written
# here independently of `a64-layout`, so that an empty or short `NAME.branches` fails.
want_branches() {
  case $1 in
    concat|localcomms|alias|words|wordsglobal|commedge) echo 0 ;;
    samename|aligned|lo12|fwd[0-9]|bwd[0-9]) echo 1 ;;
    samenamefar|bal|adr|sample|extent|extentshort|fwd[0-9]r|bwd[0-9]r) echo 2 ;;
    shrink) echo 3 ;;
    cascade|grow) echo 4 ;;
    chain) echo 8 ;;
    *) echo missing ;;
  esac
}
fail=0; n=0
for asm in as "${extra[@]}"; do
  echo "as: $(command -v "$asm"): $("$asm" --version | head -1)"
  # The objdump of the same binutils: next to `as` under its name with `objdump` for `as`.
  od=${asm%as}objdump; command -v "$od" > /dev/null || od=objdump
  while read -r name; do
    o=$tmp/$name.$n.o
    # -L keeps the local labels (`.L…`) in the symbol table, for the offsets below.
    if ! "$asm" --fatal-warnings -L -o "$o" "$tmp/$name.s" 2> "$tmp/err"; then
      echo "FAIL: $asm rejects $name.s:"; head -5 "$tmp/err"; fail=1; continue
    fi
    # The printer's stack note: one empty .note.GNU-stack with no flags.
    python3 -I tests/aarch64/elf_view.py stacknote "$o" || fail=1
    # Each section's index, name and size (`[ N] NAME TYPE ADDRESS OFFSET SIZE ...`, hex).
    readelf -S -W "$o" | sed -n 's/^ *\[ *\([0-9]*\)\] */\1 /p' | awk '{ print $1, $2, $6 }' > "$tmp/secs"
    bad=0
    while read -r sec size; do
      hex=$(awk -v s="$sec" '$2 == s { print $3 }' "$tmp/secs")
      got=${hex:+$((16#$hex))}
      [ "$got" = "$size" ] || { echo "FAIL: $name: $sec is ${got:-missing} bytes with $asm, expected $size"; bad=1; }
    done < "$tmp/$name.sizes"
    # `readelf -s`: Num: Value Size Type Bind Vis Ndx Name.
    readelf -s -W "$o" | awk 'NR > 3 && $7 ~ /^[0-9]+$/ { print $7, $2, $8 }' > "$tmp/syms"
    while read -r sec label off; do
      want=$(printf '%016x' "$off")
      idx=$(awk -v s="$sec" '$2 == s { print $1; exit }' "$tmp/secs")
      grep -qxF "$idx $want $label" "$tmp/syms" ||
        { echo "FAIL: $name: $label is not at $sec offset $off with $asm:" \
            "$(awk -v l="$label" '$3 == l' "$tmp/syms" | head -1)"; bad=1; }
    done < "$tmp/$name.labels"
    # Every symbol of a literal size, at its size after relaxation (`readelf -s` prints a size
    # from 100000 in hexadecimal).
    readelf -s -W "$o" | awk 'NR > 3 { print $8, $3 }' > "$tmp/symsz"
    while read -r sym size; do
      got=$(awk -v s="$sym" '$1 == s { print $2; exit }' "$tmp/symsz")
      case $got in 0x*) got=$((16#${got#0x}));; esac
      [ "$got" = "$size" ] || { echo "FAIL: $name: symbol $sym is ${got:-missing} bytes with $asm, expected $size"; bad=1; }
    done < "$tmp/$name.symsizes"
    # The destination of every branch and `adr` that `as` resolves, as `objdump` decodes it:
    # both instructions of each relaxed pair (`b.!cc #8; b L`) go where the program means.
    "$od" -d --no-show-raw-insn "$o" > "$tmp/dis" || { echo "FAIL: $name: $od failed"; bad=1; }
    sec=; : > "$tmp/dests"
    while IFS= read -r line; do
      case $line in
        "Disassembly of section "*) sec=${line#Disassembly of section }; sec=${sec%:} ;;
        *)
          [[ $line =~ ^\ *([0-9a-f]+):$'\t'(b|bl|b\.[a-z]+|cbz|cbnz|tbz|tbnz|adr)$'\t'(.*)$ ]] || continue
          off=$((16#${BASH_REMATCH[1]})); ops=${BASH_REMATCH[3]}; last=${ops##*, }; dest=${last%% *}
          echo "$sec $off $((16#$dest))" >> "$tmp/dests" ;;
      esac
    done < "$tmp/dis"
    while read -r bsec boff bdest; do
      grep -qxF "$bsec $boff $bdest" "$tmp/dests" ||
        { echo "FAIL: $name: the branch at $bsec offset $boff does not go to $bdest with $asm:" \
            "$(awk -v s="$bsec" -v o="$boff" '$1 == s && $2 == o' "$tmp/dests")"; bad=1; }
    done < "$tmp/$name.branches"
    want=$(want_branches "$name"); got=$(wc -l < "$tmp/$name.branches")
    [ "$want" = "$got" ] ||
      { echo "FAIL: $name: $got branch destinations to check, expected $want"; bad=1; }
    if [ $bad -eq 0 ]; then echo "layout: $name.s agrees ($(wc -l < "$tmp/$name.labels") labels, $(wc -l < "$tmp/$name.branches") branch destinations)"; else fail=1; fi
  done < "$tmp/programs"
  while read -r name; do
    # A folded word must be refused for its field, a branch or `adr` as out of range.
    case $name in
      wordsfold*) why="too large for field of 4 bytes" ;;
      *) why="out of range" ;;
    esac
    if "$asm" --fatal-warnings -o "$tmp/r.o" "$tmp/$name.reject.s" 2> "$tmp/err"; then
      echo "FAIL: $asm accepts $name.reject.s, one word past the range"; fail=1
    elif ! grep -qiF "$why" "$tmp/err"; then
      echo "FAIL: $asm rejects $name.reject.s, but not with \"$why\":"; head -3 "$tmp/err"; fail=1
    else echo "layout: $asm rejects $name.reject.s: $(grep -iF -m1 "$why" "$tmp/err" | sed 's/^[^:]*:[0-9]*: //')"; fi
  done < "$tmp/rejected"
  n=$((n + 1))
done
[ $fail -eq 0 ] && echo "layout: ok"
exit $fail
