#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The generic object writer on another machine: `toy-elf` writes the AArch64 object of
# tests/ToyArch.lean (`toyObject`, through `VerifiedAsm.Elf.writeObject` alone), and `readelf`
# must read it without a warning or an error, as an AArch64 relocatable object with AArch64
# relocations and AArch64 call frame information.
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
run debug --debug-dump=frames,info,line,aranges -W
expect debug 'Code alignment factor: 4$'
expect debug 'Data alignment factor: -8$'
expect debug 'Return address column: 30$'
expect debug 'DW_CFA_def_cfa: r31 \(sp\) ofs 0$'
expect debug 'DW_CFA_advance_loc: 4 to 0+4$'
expect debug 'DW_CFA_offset: r30 \(x30\) at cfa-8$'
expect debug 'advance Address by 4 to 0xc and Line by 1 to 4$'
expect debug 'DW_AT_high_pc +: \(addr\) 0x14$'
[ $fail -eq 0 ] && echo "toy AArch64 object: readelf reads it as expected"
exit $fail
