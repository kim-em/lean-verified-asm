#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 printer's output assembles: `lake exe a64-printed` prints the programs of
# tests/A64ProgramTests.lean (every instruction form `aarch64`'s `instrIssues` accepts, `retaa`
# and `retab` after `.arch_extension pauth`, the GOT forms (`adrp Xd, :got:s`,
# `ldr Xt, [Xn, :got_lo12:s]`), and a program with CFI, line information, comments,
# code alignment and every data-word shape) and of tests/A64FrameTests.lean (`frames`: the
# functions `Frame.function` emits for configurations of every frame shape, with their
# prologues, early and final epilogues and CFI), of tests/A64VarargsTests.lean (`varargs`:
# every shape of `va_start`'s code), of tests/A64BlockTests.lean (`blocks`: `Block.copy` and
# `Block.set` in every form) and of tests/A64JumpTests.lean (`jumps`, `jumps-bti`, `jumps-far`: dense switches
# through `Jump.tableChecked` in frame bodies, up to 4096 cases, without and with `bti j`, and
# with an unrelated branch relaxed before them, whose `.rela.rodata` must be exactly the
# R_AARCH64_PREL32 relocations their slots give, `NAME.slots`), and the AArch64 `as` on PATH must assemble each with
# --fatal-warnings, to an AArch64 object whose `.text` has exactly the size of the program's
# instructions, data and alignment, with each of its labels at the offset the core's layout gives
# it (no literal pool or padding added or left out by `as`), and every byte of it mapped as code
# or data (AAELF64's mapping symbols `$x`, `$d`) as the layout says. The CI step
# "AArch64: printed programs assemble" (docs/AARCH64-TOOLCHAIN.md: native tool names; the CLI
# and generators are Lean programs built for the host and run natively). Further AArch64
# assemblers, such as other binutils versions (decision D1: every available version must
# accept the printed forms), can be given in LXA_A64_EXTRA_AS, separated by spaces, or as
# binutils directories in LXA_A64_EXTRA_BIN:
#   tests/aarch64/printed.sh                                         (arm64)
#   PATH=$CROSS/wrap:$PATH LXA_A64_EXTRA_AS=/path/to/aarch64-linux-gnu-as tests/aarch64/printed.sh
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
lake build a64-printed >/dev/null || { echo "printed: build failed"; exit 2; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/a64-printed "$tmp"
fail=0; n=0
for asm in as "${extra[@]}"; do
  echo "as: $(command -v "$asm"): $("$asm" --version | head -1)"
  while read -r name size; do
    o=$tmp/$name.$n.o
    # -L keeps the local labels (`.L…`) in the symbol table, for the offsets below.
    if ! "$asm" --fatal-warnings -L -o "$o" "$tmp/$name.s" 2> "$tmp/err"; then
      echo "FAIL: $asm rejects $name.s:"; cat "$tmp/err"; fail=1; continue
    fi
    readelf -h -S -W "$o" > "$tmp/re"
    grep -qE 'Machine: +AArch64$' "$tmp/re" || { echo "FAIL: $name: $asm made no AArch64 object"; fail=1; continue; }
    # The printer's stack note: one empty .note.GNU-stack with no flags.
    python3 -I tests/aarch64/elf_view.py stacknote "$o" || fail=1
    # The section table's `[ N] NAME TYPE ADDRESS OFFSET SIZE ...` rows, without the index.
    hex=$(sed -n 's/^ *\[ *[0-9]*\] *//p' "$tmp/re" | awk '$1 == ".text" { print $5 }')
    got=${hex:+$((16#$hex))}
    if [ "$got" != "$size" ]; then
      echo "FAIL: $name: .text is ${got:-missing} bytes with $asm, expected $size"; fail=1
    else echo "printed: $name.s assembles ($size bytes of code)"; fi
    # Each label of .text at the offset the layout gives it (`nm`: VALUE TYPE NAME; t/T is .text).
    nm --special-syms "$o" > "$tmp/nm"
    while read -r label off; do
      want=$(printf '%016x' "$off")
      grep -qxF "$want t $label" "$tmp/nm" || grep -qxF "$want T $label" "$tmp/nm" ||
        { echo "FAIL: $name: $label is not at .text offset $off with $asm:" \
            "$(grep -E " $label\$" "$tmp/nm" || echo missing)"; fail=1; }
    done < "$tmp/$name.labels"
    # Every byte of .text mapped as the layout says (AAELF64 mapping symbols: `$x` code, `$d`
    # data; a byte's state is that of the last mapping symbol at or before it).
    if ! awk -v map="$tmp/$name.map" '
        function hex(h,   i, c, v) { v = 0; h = tolower(h)
          for (i = 1; i <= length(h); i++) { c = index("0123456789abcdef", substr(h, i, 1)) - 1; v = v * 16 + c }
          return v }
        $2 == "t" && $3 ~ /^\$[xd]/ { n++; a[n] = hex($1); k[n] = substr($3, 2, 1) }
        END {
          bad = 0
          while ((getline line < map) > 0) {
            split(line, f, " ")
            for (b = f[1]; b < f[1] + f[2]; b++) {
              st = ""; best = -1
              # Two mapping symbols of different kinds at one address leave the byte undecided.
              for (i = 1; i <= n; i++) if (a[i] <= b) {
                if (a[i] > best) { best = a[i]; st = k[i] } else if (a[i] == best && k[i] != st) st = "?"
              }
              if (st != f[3]) { printf "byte %d is mapped \"%s\", expected \"%s\"\n", b, st, f[3]; bad = 1; break }
            }
          }
          exit bad
        }' "$tmp/nm" > "$tmp/maperr"; then
      echo "FAIL: $name: mapping symbols with $asm: $(head -3 "$tmp/maperr" | tr '\n' ' ')"; fail=1
    fi
    # A jump table's slots (`NAME.slots`, `OFFSET ADDEND`): exactly these R_AARCH64_PREL32
    # relocations against .text in .rela.rodata, each slot's addend its case's offset plus 4k, so
    # its linked value is case - table (late slots' addends are past the end of .text). Every
    # `jumps*` program must have a nonempty one: a missing sidecar fails, it is not skipped.
    case "$name" in
      jumps*) if [ ! -s "$tmp/$name.slots" ]; then
          echo "FAIL: $name: no nonempty $name.slots from a64-printed"; fail=1
        fi ;;
    esac
    if [ -s "$tmp/$name.slots" ]; then
      readelf -rW "$o" | awk '/^Relocation section/ { sec = $3 }
        sec == "'"'"'.rela.rodata'"'"'" && $3 == "R_AARCH64_PREL32" && $5 == ".text" {
          o = $1; sub(/^0+/, "", o); if (o == "") o = "0"
          a = $7; sub(/^0+/, "", a); if (a == "") a = "0"; print o, a }
        sec == "'"'"'.rela.rodata'"'"'" && /R_AARCH64/ && !($3 == "R_AARCH64_PREL32" && $5 == ".text") { print "other", $0 }' \
        | sort > "$tmp/slots.got"
      sort "$tmp/$name.slots" > "$tmp/slots.want"
      if cmp -s "$tmp/slots.got" "$tmp/slots.want"; then
        echo "printed: $name.s: $(wc -l < "$tmp/slots.want") jump-table slots as declared"
      else
        echo "FAIL: $name: jump-table relocations with $asm differ from the slots:"
        diff "$tmp/slots.want" "$tmp/slots.got" | head -5; fail=1
      fi
    fi
  done < "$tmp/sizes"
  n=$((n + 1))
done
[ $fail -eq 0 ] && echo "printed: ok"
exit $fail
