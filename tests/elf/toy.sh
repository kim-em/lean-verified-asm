#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The generic object writer on another machine: `toy-elf` writes the AArch64 object of
# tests/ToyArch.lean (`toyObject`, through `VerifiedAsm.Elf.writeObject` alone), and `readelf`
# must read it without a warning or an error, as an AArch64 relocatable object with AArch64
# relocations, AArch64 call frame information (its unwind rows checked through the epilogue),
# the mapping symbol `$x`, and symbols for relocations no item refers to (an undeclared name, a
# declared weak one, a supplied note section). The writer's refusals (CFI the toy's factors
# cannot encode, oversized FDEs, unnameable relocation targets) are checked in tests/ToyArch.lean.
#   tests/elf/toy.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build toy-elf >/dev/null
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/toy-elf "$tmp/toy.o"
fail=0
# run NAME ARGS...: readelf ARGS on the object; exit 0, nothing on stderr, no warning or error.
run() {
  local name=$1; shift
  if ! readelf "$@" "$tmp/toy.o" > "$tmp/$name.out" 2> "$tmp/$name.err"; then
    echo "FAIL: readelf $* exits non-zero"; fail=1
  fi
  if [ -s "$tmp/$name.err" ]; then echo "FAIL: readelf $* writes to stderr:"; cat "$tmp/$name.err"; fail=1; fi
  if grep -iE 'warning|error' "$tmp/$name.out"; then echo "FAIL: readelf $* reports the above"; fail=1; fi
}
# expect NAME PATTERN: the output of run NAME has a line matching PATTERN (extended regexp).
expect() {
  grep -qE -- "$2" "$tmp/$1.out" || { echo "FAIL: no line matching '$2' in readelf's $1 output"; fail=1; }
}
run all -a -W
expect all 'Machine: +AArch64$'
expect all 'Type: +REL \(Relocatable file\)'
expect all 'R_AARCH64_CALL26 +0+ g \+ 0$'
expect all 'R_AARCH64_ABS64 +0+ f \+ 0$'
expect all 'R_AARCH64_ABS32 +0+ \.debug_line \+ 0$'
expect all 'R_AARCH64_PREL32 +0+ \.text \+ 0$'
expect all ' 20 FUNC +GLOBAL DEFAULT +1 f$'
expect all 'NOTYPE +GLOBAL DEFAULT +UND g$'
# Relocations naming what no item refers to: an undeclared `h` (an undefined global), a declared
# weak `w` (kept, as relocated against), and the supplied note `.note.toy` (a section symbol).
expect all 'R_AARCH64_ABS64 +0+ h \+ 0$'
expect all 'R_AARCH64_ABS64 +0+ w \+ 0$'
expect all 'R_AARCH64_ABS64 +0+ \.note\.toy \+ 0$'
expect all 'NOTYPE +GLOBAL DEFAULT +UND h$'
expect all 'NOTYPE +WEAK +DEFAULT +UND w$'
expect all '0 SECTION LOCAL +DEFAULT +7 \.note\.toy$'
expect all '^ +\[ 7\] \.note\.toy +NOTE '
run debug --debug-dump=frames,info,line,aranges -W
expect debug 'Code alignment factor: 4$'
expect debug 'Data alignment factor: -8$'
expect debug 'Return address column: 30$'
expect debug 'DW_CFA_def_cfa: r31 \(sp\) ofs 0$'
expect debug 'DW_CFA_advance_loc: 4 to 0+4$'
expect debug 'DW_CFA_offset: r30 \(x30\) at cfa-8$'
expect debug 'advance Address by 4 to 0xc and Line by 1 to 4$'
expect debug 'DW_AT_high_pc +: \(addr\) 0x14$'
# The unwind table: the prologue's rules from 4, and after the epilogue's `ldp` (at `ret`, 0x10)
# the CFA `sp + 0` with `x29` and `x30` (`ra`) restored to their (undefined) initial rules.
run interp --debug-dump=frames-interp -W
expect interp '^ +LOC +CFA +x29 +ra +$'
expect interp '^0+4 +sp\+16 +c-16 +c-8 +$'
expect interp '^0+10 +sp\+0 +u +u +$'
# AAELF64's mapping symbol `$x` at the start of the A64 code in `.text`: local, `STT_NOTYPE`.
run syms -s -W
expect syms ': 0+ +0 NOTYPE +LOCAL +DEFAULT +1 \$x$'
[ $fail -eq 0 ] && echo "toy AArch64 object: readelf reads it as expected"
exit $fail
