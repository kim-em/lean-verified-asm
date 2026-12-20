#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 toolchain the AArch64 steps of CI use: `gcc`, `as`, `ld`, `readelf` and `objdump`
# on PATH must be AArch64 ones, and must preprocess, assemble, link and run the hand-written
# program tests/aarch64/toolchain.S. Natively on an arm64 machine, or on another machine with
# cross tools first on PATH and the programs run through an emulator:
#   tests/aarch64/toolchain.sh                                    (arm64)
#   PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/toolchain.sh
# (scripts/setup-aarch64-cross.sh makes `$CROSS/wrap`; docs/AARCH64-TOOLCHAIN.md). Every
# program built here runs as `${LXA_EXEC:-} program`.
set -euo pipefail
cd "$(dirname "$0")/../.."
src=tests/aarch64/toolchain.S
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0
# The emulator command, split into words (it may carry options such as `-L SYSROOT`).
read -r -a exec_prefix <<< "${LXA_EXEC:-}"
xrun() { "${exec_prefix[@]}" "$@"; }

machine=$(gcc -dumpmachine)
case $machine in
  aarch64-*) ;;
  *) echo "toolchain: gcc targets $machine, not AArch64 (put the AArch64 tools first on PATH)"; exit 1 ;;
esac
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "toolchain: on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)"
  exit 1
fi
echo "gcc: $(command -v gcc): $(gcc --version | head -1) ($machine)"
echo "as: $(command -v as): $(as --version | head -1)"
echo "ld: $(command -v ld): $(ld --version | head -1)"
echo "exec: ${LXA_EXEC:-(native, $(uname -m))}"

# Assembled two ways: `as` itself on the preprocessed source (with --fatal-warnings), and
# through `gcc -c`. The two objects must have the same code and data.
gcc -E -P -o "$tmp/t.s" "$src"
as --fatal-warnings -o "$tmp/as.o" "$tmp/t.s"
gcc -c -Wa,--fatal-warnings -o "$tmp/t.o" "$src"
for s in .text .rodata .data; do
  objcopy -O binary --only-section="$s" "$tmp/as.o" "$tmp/as$s.bin"
  objcopy -O binary --only-section="$s" "$tmp/t.o" "$tmp/t$s.bin"
  cmp -s "$tmp/as$s.bin" "$tmp/t$s.bin" || { echo "FAIL: $s differs between as and gcc -c"; fail=1; }
done

# expect FILE PATTERN WHAT: FILE has a line matching the extended regexp PATTERN.
expect() { grep -qE -- "$2" "$1" || { echo "FAIL: $3 (no line matching '$2')"; fail=1; }; }
readelf -h -s -r -W "$tmp/t.o" > "$tmp/re.out"
expect "$tmp/re.out" 'Machine: +AArch64$' "not an AArch64 object"
expect "$tmp/re.out" 'Type: +REL ' "not a relocatable object"
expect "$tmp/re.out" 'R_AARCH64_ADR_PREL_PG_HI21 +[0-9a-f]+ +\.rodata \+ 0$' "adrp of values"
expect "$tmp/re.out" 'R_AARCH64_ADD_ABS_LO12_NC +[0-9a-f]+ +\.rodata \+ 0$' ":lo12: of values"
expect "$tmp/re.out" 'R_AARCH64_LDST64_ABS_LO12_NC +[0-9a-f]+ +\.rodata \+ 28$' ":lo12: load of expected"
expect "$tmp/re.out" 'R_AARCH64_CALL26 +[0-9a-f]+ +puts \+ 0$' "the call of puts"
expect "$tmp/re.out" 'R_AARCH64_ABS64 +[0-9a-f]+ +\.data \+ 8$' "the absolute address in self"
expect "$tmp/re.out" 'FUNC +GLOBAL +DEFAULT +1 lxa_fact$' "lxa_fact's symbol"
# AAELF64's mapping symbols: `$x` at code, `$d` at data.
expect "$tmp/re.out" 'NOTYPE +LOCAL +DEFAULT +1 \$x$' "the mapping symbol \$x in .text"
expect "$tmp/re.out" 'NOTYPE +LOCAL +DEFAULT +[0-9]+ \$d$' "a mapping symbol \$d"
objdump -d --no-show-raw-insn "$tmp/t.o" > "$tmp/dis.out"
expect "$tmp/dis.out" 'ldaxr[[:space:]]+x1, \[x0\]' "ldaxr in the disassembly"
expect "$tmp/dis.out" 'stlxr[[:space:]]+w2, x1, \[x0\]' "stlxr in the disassembly"
expect "$tmp/dis.out" 'ldr[[:space:]]+x3, \[x0\], #8' "the post-indexed load"
# The unwind rows of lxa_fact: after its prologue the CFA is sp + 32 with x19, x29 and x30
# saved, and at its `ret` all three are restored.
readelf --debug-dump=frames-interp -W "$tmp/t.o" > "$tmp/cfi.out"
expect "$tmp/cfi.out" 'sp\+32 +c-16 +c-32 +c-24' "lxa_fact's saved registers in the unwind table"
# Its last instruction, the epilogue's `ret` (its symbol's value + size - 4), has its own row:
# CFA sp + 0 and x19, x29 and x30 back to their initial (undefined) rules.
if ! read -r fact_val fact_size < <(readelf -s -W "$tmp/t.o" |
       awk '$8 == "lxa_fact" { print $2, $3 }') || [ -z "${fact_size:-}" ]; then
  echo "FAIL: no symbol lxa_fact"; fail=1
else
  ret=$(printf '%016x' $((16#$fact_val + fact_size - 4)))
  expect "$tmp/cfi.out" "^$ret +sp\+0 +u +u +u +\$" "lxa_fact's restored rules at its ret (0x$ret)"
fi

# Linked as the toolchain's default (Ubuntu's: PIE; the Arm GNU Toolchain's: not), as a PIE
# and statically, and run. Each must be its kind in the loader's view (tests/aarch64/elf_view.py
# check: a PIE or a dynamically linked executable for the default, a PIE for -pie, a static
# executable for -static), with no TEXTREL and a stack that is exactly RW.
view=tests/aarch64/elf_view.py
for mode in default pie static; do
  case $mode in default) flags=() ;; pie) flags=(-pie) ;; static) flags=(-static) ;; esac
  if ! gcc "${flags[@]}" -o "$tmp/t-$mode" "$tmp/t.o" 2> "$tmp/ld.err"; then
    echo "FAIL: linking ($mode):"; cat "$tmp/ld.err"; fail=1; continue
  fi
  case $mode in
    default) kind=$(python3 -I "$view" kind "$tmp/t-default"); case $kind in pie|exec) ;; *) kind=exec ;; esac ;;
    pie) kind=pie ;;
    static) kind=static ;;
  esac
  python3 -I "$view" check "$tmp/t-$mode" "$kind" || fail=1
  st=0; out=$(xrun "$tmp/t-$mode") || st=$?
  if [ "$st" != 0 ] || [ "$out" != "toolchain: ok" ]; then
    echo "FAIL: the $mode executable exits $st, prints '$out' (want 0, 'toolchain: ok')"; fail=1
  else echo "toolchain: the $mode executable runs"; fi
done
[ -e "$tmp/t-default" ] && { readelf -h "$tmp/t-default" | grep -qE 'Machine: +AArch64$' ||
  { echo "FAIL: not an AArch64 executable"; fail=1; }; }
[ $fail -eq 0 ] && echo "toolchain: ok"
exit $fail
