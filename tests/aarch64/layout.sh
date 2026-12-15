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
# offset. Each program of `rejected` (unrelaxed, one word past a branch's or `adr`'s range) must
# be rejected by `as` with an out-of-range error, so the ranges the layout uses are `as`'s. The
# CI step "AArch64: layout and relaxation agree with as". Further AArch64 assemblers, such as
# other binutils versions, can be given in LXA_A64_EXTRA_AS, separated by spaces, or as
# binutils directories in LXA_A64_EXTRA_BIN (as for tests/aarch64/printed.sh).
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build a64-layout >/dev/null || { echo "layout: build failed"; exit 2; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/a64-layout "$tmp"
read -r -a extra <<< "${LXA_A64_EXTRA_AS:-}"
# LXA_A64_EXTRA_BIN, directories of other binutils under native names (separated by spaces, as
# for tests/aarch64/encoding-oracle.sh), adds each one's `as`; a directory without one fails.
read -r -a extraBin <<< "${LXA_A64_EXTRA_BIN:-}"
for d in "${extraBin[@]}"; do
  [ -x "$d/as" ] || { echo "LXA_A64_EXTRA_BIN: no as in $d" >&2; exit 1; }
  extra+=("$(cd "$d" && pwd)/as")
done
fail=0; n=0
for asm in as "${extra[@]}"; do
  echo "as: $(command -v "$asm"): $("$asm" --version | head -1)"
  while read -r name; do
    o=$tmp/$name.$n.o
    # -L keeps the local labels (`.L…`) in the symbol table, for the offsets below.
    if ! "$asm" --fatal-warnings -L -o "$o" "$tmp/$name.s" 2> "$tmp/err"; then
      echo "FAIL: $asm rejects $name.s:"; head -5 "$tmp/err"; fail=1; continue
    fi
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
    if [ $bad -eq 0 ]; then echo "layout: $name.s agrees ($(wc -l < "$tmp/$name.labels") labels)"; else fail=1; fi
  done < "$tmp/programs"
  while read -r name; do
    if "$asm" --fatal-warnings -o "$tmp/r.o" "$tmp/$name.reject.s" 2> "$tmp/err"; then
      echo "FAIL: $asm accepts $name.reject.s, one word past the range"; fail=1
    elif ! grep -qi "out of range" "$tmp/err"; then
      echo "FAIL: $asm rejects $name.reject.s, but not as out of range:"; head -3 "$tmp/err"; fail=1
    else echo "layout: $asm rejects $name.reject.s: $(grep -i -m1 "out of range" "$tmp/err" | sed 's/^[^:]*:[0-9]*: //')"; fi
  done < "$tmp/rejected"
  n=$((n + 1))
done
[ $fail -eq 0 ] && echo "layout: ok"
exit $fail
