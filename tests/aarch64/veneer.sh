#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# How GNU `ld` resolves a `CALL26`/`JUMP26` with an addend out of reach, the behaviour the range
# theorem models (`AArch64Asm.Link.LinkModel.relocSym`, docs/ASM-aarch64.md, "The range
# theorem"). A black-box probe: `bl f+4` and `b f+8`, each alone, to a definition
# 512 MiB away (sparse sections), linked with `ld`; then the branch and the veneer, disassembled.
#   1. The branch targets the veneer's entry (not the entry plus the addend), and the veneer
#      goes to f plus the addend.
#   2. With two addends to one symbol, `ld` (2.42, 2.45.1) emits a veneer for each, but branches
#      every call site to one of them, so one site reaches the wrong address: both branches
#      parse and target the same entry, a veneer to f or f+4, and the image's two veneers go to f
#      and f+4. Asserted, so that a change in `ld` shows up here; the docs record it as a hazard
#      the theorem does not cover.
#   3. Through a PLT entry the addend is kept: `bl ext+4` goes to ext@plt + 4.
# Every image is only disassembled, never run, but each must still be its kind in the loader's
# view (tests/aarch64/elf_view.py check: a static executable, the shared library, and a
# dynamically linked executable for the PLT case), with no TEXTREL and a stack that is exactly RW.
# The AArch64 `as`, `ld` and `objdump` must be first on PATH (tests/aarch64/toolchain.sh).
set -euo pipefail
view=$(cd "$(dirname "$0")" && pwd)/elf_view.py
note='\t.section .note.GNU-stack,"",%%progbits\n'
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0

# link NAME BRANCHES: assemble and link `_start: BRANCHES; ret` with f at 0x20000000.
link() {
  {
    printf '\t.text\n\t.globl _start\n_start:\n'
    printf '\t%s\n' "${@:2}"
    printf '\tret\n\t.section .far,"ax"\n\t.globl f\n\t.type f,%%function\n'
    printf 'f:\n\tnop\n\tnop\n\tnop\n\tret\n'
    printf "$note"
  } > "$tmp/$1.s"
  as --fatal-warnings -o "$tmp/$1.o" "$tmp/$1.s"
  ld -o "$tmp/$1" "$tmp/$1.o" -Ttext=0x400000 --section-start=.far=0x20000000
  python3 -I "$view" check "$tmp/$1" static || fail=1
  objdump -d --no-show-raw-insn "$tmp/$1" > "$tmp/$1.dis"
}

# target NAME N OP: the target address (hex) of the N-th branch (`b` or `bl`) of _start (from
# 1), if it is the opcode OP; else (another opcode, or no such branch) nothing. A `b` that became
# a `bl`, which writes the link register, fails here.
target() {
  local k=0 op arg
  # objdump prints `ADDR:  bl  TARGET <sym>`.
  while read -r _ op arg _; do
    case $op in
      bl|b) k=$((k + 1)); [ $k -eq "$2" ] && { [ "$op" = "$3" ] && echo "$arg"; return; } ;;
    esac
  done < <(sed -n '/<_start>:$/,/^$/p' "$tmp/$1.dis" | tail -n +2)
}

# insn NAME ADDR: the instruction at ADDR (hex), as `OP OPERANDS`.
insn() { grep -E "^ +$2:" "$tmp/$1.dis" | sed -E 's/^ +[0-9a-f]+:[[:space:]]+//'; }

# veneer NAME ADDR: if ADDR (hex) holds a veneer, `adrp x16, PAGE; add x16, x16, #IMM` (with an
# optional `, lsl #12`, which scales IMM by 4096; any other suffix is not decoded) and `br x16`,
# the address it goes to, PAGE + IMM (decimal); else nothing.
veneer() {
  local a=$((16#$2)) i1 i2 i3 page imm
  i1=$(insn "$1" "$2"); i2=$(insn "$1" "$(printf '%x' $((a + 4)))")
  i3=$(insn "$1" "$(printf '%x' $((a + 8)))")
  [[ $i1 =~ ^adrp[[:space:]]+x16,[[:space:]]*([0-9a-f]+) ]] || return 0
  page=$((16#${BASH_REMATCH[1]}))
  local re='^add[[:space:]]+x16,[[:space:]]*x16,[[:space:]]*#(0x[0-9a-f]+|[0-9]+)'
  re+='(,[[:space:]]*lsl[[:space:]]*#([0-9]+))?[[:space:]]*$'
  [[ $i2 =~ $re ]] || return 0
  imm=$((BASH_REMATCH[1]))
  case ${BASH_REMATCH[3]:-} in
    '' | 0) ;;
    12) imm=$((imm * 4096)) ;;
    *) return 0 ;;
  esac
  [[ $i3 =~ ^br[[:space:]]+x16[[:space:]]*$ ]] || return 0
  echo $((page + imm))
}

# The decoder itself, on a line `insn` would give: a shifted immediate is scaled, not read as
# the bare immediate.
veneer_self_test() {
  local d=$tmp/self
  printf '  %s:\tadrp\tx16, 20000000 <f>\n  %s:\tadd\tx16, x16, #0x4, lsl #12\n  %s:\tbr\tx16\n' \
    400000 400004 400008 > "$d.dis"
  [ "$(veneer self 400000)" = $((0x20000000 + 0x4000)) ] ||
    { echo "FAIL: veneer: the decoder misreads add #4, lsl #12"; fail=1; }
  printf '  %s:\tadrp\tx16, 20000000 <f>\n  %s:\tadd\tx16, x16, #0x4, lsl #3\n  %s:\tbr\tx16\n' \
    400000 400004 400008 > "$d.dis"
  [ -z "$(veneer self 400000)" ] ||
    { echo "FAIL: veneer: the decoder accepts an add with another shift"; fail=1; }
  printf '0000000000400000 <_start>:\n  400000:\tb\t400010 <f>\n  400004:\tbl\t400010 <f>\n\n' \
    > "$d.dis"
  [ "$(target self 1 b)" = 400010 ] && [ -z "$(target self 1 bl)" ] &&
    [ "$(target self 2 bl)" = 400010 ] && [ -z "$(target self 2 b)" ] ||
    { echo "FAIL: veneer: target does not check the branch's opcode"; fail=1; }
}
veneer_self_test

# dest NAME N OP: where the N-th branch of _start, of opcode OP, finally goes: `veneer ADDR`
# through a veneer, `direct ADDR` otherwise, `none` if there is no such branch or it is not OP.
dest() {
  local t v
  t=$(target "$1" "$2" "$3")
  [ -n "$t" ] || { echo none; return; }
  v=$(veneer "$1" "$t")
  if [ -n "$v" ]; then echo "veneer $v"; else echo "direct $((16#$t))"; fi
}

f=$((0x20000000))
link one 'bl f+4'
got=$(dest one 1 bl)
if [ "$got" = "veneer $((f + 4))" ]; then
  echo "veneer: bl f+4 goes to the veneer's entry, and the veneer to f+4"
else echo "FAIL: bl f+4 out of reach: $got, want 'veneer $((f + 4))'"; fail=1; fi
# The branch's field is the veneer's entry minus the place: no addend on top.
if grep -qE '^ +400000:[[:space:]]+bl[[:space:]]+[0-9a-f]+ <__f_veneer>$' "$tmp/one.dis"; then
  echo "veneer: the bl targets the veneer's entry itself"
else echo "FAIL: the bl does not target <__f_veneer> itself"; cat "$tmp/one.dis"; fail=1; fi

link jump 'b f+8'
got=$(dest jump 1 b)
if [ "$got" = "veneer $((f + 8))" ]; then echo "veneer: b f+8 likewise"
else echo "FAIL: b f+8 out of reach: $got, want 'veneer $((f + 8))'"; fail=1; fi

# Two addends: both calls parse and target the same entry, a veneer, which goes to f or f+4, so
# one of them reaches the wrong address; and the image has two veneers, one to f and one to f+4.
link two 'bl f' 'bl f+4'
t1=$(target two 1 bl); t2=$(target two 2 bl)
v1=""; [ -z "$t1" ] || v1=$(veneer two "$t1")
# Every veneer of the image, decoded: its destinations, sorted.
vs=$(grep -E '^ +[0-9a-f]+:[[:space:]]+adrp[[:space:]]+x16,' "$tmp/two.dis" |
  sed -E 's/^ +([0-9a-f]+):.*/\1/' | while read -r a; do veneer two "$a"; done | sort -n | xargs)
if [ -z "$t1" ] || [ -z "$t2" ]; then
  echo "FAIL: bl f; bl f+4: a branch does not parse or is not a bl ('$t1', '$t2')"
  cat "$tmp/two.dis"; fail=1
elif [ "$t1" != "$t2" ]; then
  echo "FAIL: ld now gives bl f and bl f+4 their own veneers ($t1, $t2): update docs/ASM-aarch64.md"
  fail=1
elif [ "$v1" != "$f" ] && [ "$v1" != "$((f + 4))" ]; then
  echo "FAIL: bl f; bl f+4: both target $t1, which is not a veneer to f or f+4 ('$v1')"; fail=1
elif [ "$vs" != "$f $((f + 4))" ]; then
  echo "FAIL: bl f; bl f+4: the veneers go to '$vs', not to f and f+4"; cat "$tmp/two.dis"; fail=1
else
  echo "veneer: bl f and bl f+4 both go through the veneer at 0x$t1, to $v1, of the two (to $vs):"
  echo "  a hazard"
fi

# Through a PLT entry the addend is kept: `bl ext+4`, `ext` a shared library's function, goes to
# ext@plt + 4 (and `bl ext` to the entry), unlike a veneer.
printf '\t.text\n\t.globl ext\n\t.type ext,%%function\next:\n\tnop\n\tret\n'"$note" > "$tmp/lib.s"
printf '\t.text\n\t.globl _start\n_start:\n\tbl ext+4\n\tbl ext\n\tret\n'"$note" > "$tmp/plt.s"
as --fatal-warnings -o "$tmp/lib.o" "$tmp/lib.s"
ld -shared -o "$tmp/lib.so" "$tmp/lib.o"
python3 -I "$view" check "$tmp/lib.so" shared || fail=1
as --fatal-warnings -o "$tmp/plt.o" "$tmp/plt.s"
ld --dynamic-linker /lib/ld-linux-aarch64.so.1 -o "$tmp/plt" "$tmp/plt.o" "$tmp/lib.so"
python3 -I "$view" check "$tmp/plt" exec || fail=1
objdump -d --no-show-raw-insn "$tmp/plt" > "$tmp/plt.dis"
p=$(sed -nE 's/^0*([0-9a-f]+) <ext@plt>:$/\1/p' "$tmp/plt.dis")
b1=$(target plt 1 bl); b2=$(target plt 2 bl)
if [ -n "$p" ] && [ "$b1" = "$(printf '%x' $((16#$p + 4)))" ] && [ "$b2" = "$p" ]; then
  echo "veneer: bl ext+4 goes to ext@plt+4 (0x$b1), bl ext to ext@plt (0x$b2)"
else
  echo "FAIL: through the PLT: bl ext+4 to '$b1', bl ext to '$b2', ext@plt at '$p'"
  cat "$tmp/plt.dis"; fail=1
fi

[ $fail -eq 0 ] && echo "veneer: ok"
exit $fail
