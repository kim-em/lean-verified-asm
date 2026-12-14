#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 printer's output assembles: `lake exe a64-printed` prints the programs of
# tests/A64ProgramTests.lean (every instruction form `aarch64`'s `instrIssues` accepts, `retaa`
# and `retab` after `.arch_extension pauth`, and a program with CFI, line information, comments,
# code alignment and every data-word shape), and the AArch64 `as` on PATH must assemble each with
# --fatal-warnings, to an AArch64 object whose `.text` has exactly the size of the program's
# instructions and alignment (no literal pool or padding added by `as`). The CI step
# "AArch64: printed programs assemble" (docs/AARCH64-TOOLCHAIN.md: native tool names; the CLI
# and generators are Lean programs built for the host and run natively). Further AArch64
# assemblers, such as other binutils versions (decision D1: every available version must
# accept the printed forms), can be given in LXA_A64_EXTRA_AS, separated by spaces:
#   tests/aarch64/printed.sh                                         (arm64)
#   PATH=$CROSS/wrap:$PATH LXA_A64_EXTRA_AS=/path/to/aarch64-linux-gnu-as tests/aarch64/printed.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build a64-printed >/dev/null || { echo "printed: build failed"; exit 2; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/a64-printed "$tmp"
read -r -a extra <<< "${LXA_A64_EXTRA_AS:-}"
fail=0; n=0
for asm in as "${extra[@]}"; do
  echo "as: $(command -v "$asm"): $("$asm" --version | head -1)"
  while read -r name size; do
    o=$tmp/$name.$n.o
    if ! "$asm" --fatal-warnings -o "$o" "$tmp/$name.s" 2> "$tmp/err"; then
      echo "FAIL: $asm rejects $name.s:"; cat "$tmp/err"; fail=1; continue
    fi
    readelf -h -S -W "$o" > "$tmp/re"
    grep -qE 'Machine: +AArch64$' "$tmp/re" || { echo "FAIL: $name: $asm made no AArch64 object"; fail=1; continue; }
    # The section table's `[ N] NAME TYPE ADDRESS OFFSET SIZE ...` rows, without the index.
    hex=$(sed -n 's/^ *\[ *[0-9]*\] *//p' "$tmp/re" | awk '$1 == ".text" { print $5 }')
    got=${hex:+$((16#$hex))}
    if [ "$got" != "$size" ]; then
      echo "FAIL: $name: .text is ${got:-missing} bytes with $asm, expected $size"; fail=1
    else echo "printed: $name.s assembles ($size bytes of code)"; fi
  done < "$tmp/sizes"
  n=$((n + 1))
done
[ $fail -eq 0 ] && echo "printed: ok"
exit $fail
