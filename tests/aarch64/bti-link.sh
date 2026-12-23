#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The BTI link oracle (milestone 21, step 21.16; generator tests/A64BtiLinkGen.lean): what `ld`
# does to BTI-marked links of the CLI's output, the BT2 assumption of docs/ASM-aarch64.md
# ("BTI"), which no proof reaches (`ld` is a black box):
#   tests/aarch64/bti-link.sh                                            (arm64)
#   PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/bti-link.sh
# Follows docs/AARCH64-TOOLCHAIN.md: `as`, `ld`, `readelf` and `objdump` under their native names
# (every link is `ld` alone, -nostdlib), each program run under `${LXA_EXEC:-}` and bounded by
# `timeout ${LXA_A64_BTI_TIMEOUT:-120}` (seconds). LXA_A64_EXTRA_BIN (binutils directories,
# separated by spaces) runs the whole oracle once more with each first on PATH.
#
# The expectations are per `ld` version (`ld --version`'s, without a date suffix), each measured:
# 2.42 (the hosted runner's), 2.45.1 (the Arm GNU toolchain's, the local gate's first) and 2.46
# (the local gate's second). Another version fails, so that a change is recorded, not assumed.
#
# Profiles (claim 1's runs), as tests/aarch64/hardening/run.sh has them: under an emulator, one
# per CPU of LXA_A64_QEMU_CPUS (default "max cortex-a57"); natively one, `native`. A `max`
# profile must run claim 1 (BTI enforced); elsewhere a CPU without BTI reports it not run.
#
# The claims (plan step 21.16), the objects all the CLI's (a64-bti-link-gen: `check`, then the
# printer, so each note is the one the checks justify; `readelf -n` of each object must show it):
#   1. The far `bl` (local QEMU gate only). far.s's bti_main calls lx_bt_far, a local label
#      without a pad (it does not escape, so the BTI check needs none, and the object is marked
#      BTI): far.o's R_AARCH64_CALL26 at the bl is to lx_bt_far (or .lx_far plus its offset), so
#      the object brings no veneer of its own. It is placed at 0x20000000
#      (--section-start=.lx_far=0x20000000), and the script checks it is beyond the linked bl's
#      +-128 MiB, linked -static with
#      tests/aarch64/hardening/bti_start.S (marked BTI and PAC). In the image the bl goes to a
#      veneer, `adrp x16; add x16; br x16` (BTYPE 01), whose target is ld's stub in the same
#      link unit, `bti c; b lx_bt_far`, and lx_bt_far still starts with its own `mov x0, #42`
#      (no pad). The image exits 42 in every profile. With BTI enforced
#      (QEMU -cpu max), each instruction traced (-one-insn-per-tb -d nochain,exec): the run goes
#      veneer, stub, lx_bt_far; and the negative control, the image with the stub's `bti c`
#      replaced by a `nop` (elf_view.py patch word@), dies of SIGILL with the stub the last
#      instruction executed. Natively the control's outcome decides whether BTI is enforced
#      (SIGILL: claim run; exit 42: not run, as on the hosted runner, which hides BTI); on
#      cortex-a57, which has no BTI, the control must exit 42 (not run).
#   2. BTI PLT shapes, with no -z option: every input is marked BTI, so each link is (BTI, one
#      PT_GNU_PROPERTY, and DT_AARCH64_BTI_PLT where there is a PLT); ext.s is in libext.so,
#      the one DT_NEEDED of each link below. Each image's relocation tables are the loader's
#      (elf_view.py check rels), and each ext@plt is, after its pad if any,
#      `adrp x16; ldr x17, [x16, #OFF]; add x16; br x17`, loading the slot of the one
#      R_AARCH64_JUMP_SLOT for ext among the rows the loader processes (elf_view.py rows):
#      - the PLT header's first instruction is `bti c`, in every link with a PLT;
#      - a PIE (call-pie.s's bti_main, `bl ext`): the bl targets ext@plt, which starts with
#        `bti c` in 2.45.1 and 2.46 and is unpadded (`adrp x16`) in 2.42;
#      - a -shared library (call-pic.s's lx_bt_shl, `bl ext`): ext@plt unpadded, every version;
#      - a non-PIC ET_EXEC (canon.s's bti_main, `adrp`/`add :lo12: ext` and `blr`): ext's
#        dynamic symbol is UND with ext@plt's address (the canonical entry), the linked
#        `adrp R; add R; blr R` computes that address, and the entry starts with `bti c`, every
#        version;
#      - the resolved destination's own pad: ext, looked up in libext.so as the loader does
#        (DT_GNU_HASH and DT_HASH through PT_DYNAMIC: elf_view.py lookup), lands on `bti c`
#        (the PLT entries reach it by `br x17`, BTYPE 01).
#   3. `-z force-bti -z bti-report=error` fails for an unmarked input (u.s: no option, no note),
#      linked -shared with bp.s: status 1, an error naming u.o, no output (2.45.1, 2.46); 2.42
#      ignores the option with a warning and links (BTI). The control: the same options with bp.s and bp2.s link,
#      BTI and PAC, with nothing on stderr (2.42: only that warning).
#   4. The PAC bit's AND and `-z force-bti` setting BTI only (-shared links; each mixed link in
#      both orders, so that no input's position explains it): bp + bp2 is "BTI, PAC"; bp + b
#      (BTI only) is "BTI"; bp + u has no note and no PT_GNU_PROPERTY; with -z force-bti, bp + u
#      is "BTI" (forced, with a warning naming u.o; PAC stays the AND) and bp + bp2 is
#      "BTI, PAC" (force-bti keeps the AND's PAC); bp + p (PAC only) is "PAC", and with
#      -z force-bti "BTI, PAC" (a warning naming p.o), so PAC's AND does not depend on BTI;
#      b + p (disjoint masks) has no note; and u alone under -z force-bti is "BTI" (a warning
#      naming u.o): the linker supplies the bit with no BTI input.
#      u.o has no .note.gnu.property section.
# Every linked output's feature set is checked twice: `readelf -n`'s, and the loader's, read
# from the one PT_GNU_PROPERTY segment at its address, with p_align 8 (elf_view.py property),
# when the expected set is not empty; when it is empty, there must be no PT_GNU_PROPERTY and no
# .note.gnu.property section.
# Prints the claims x profiles table, then "a64-bti-link: ok".
set -uo pipefail
export LC_ALL=C
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
tools="as ld readelf objdump"
if [ -n "${LXA_A64_EXTRA_BIN:-}" ] && [ -z "${LXA_A64_BTI_INNER:-}" ]; then
  abs=""
  for d in $LXA_A64_EXTRA_BIN; do
    a=$(cd "$d" 2>/dev/null && pwd -P) || { echo "a64-bti-link: LXA_A64_EXTRA_BIN: no directory $d"; exit 2; }
    for t in $tools; do
      [ -x "$a/$t" ] || { echo "a64-bti-link: LXA_A64_EXTRA_BIN: no executable $a/$t"; exit 2; }
    done
    abs="$abs $a"
  done
  st=0
  LXA_A64_BTI_INNER=1 "$self" "$@" || st=$?
  for d in $abs; do
    s=0; LXA_A64_BTI_INNER=1 PATH="$d:$PATH" "$self" "$@" || s=$?
    [ $s -gt $st ] && st=$s
  done
  exit $st
fi
cd "$(dirname "$0")/../.."
read -r -a ex <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "a64-bti-link: on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)"
  exit 2
fi
as --version 2>/dev/null | grep -q aarch64 ||
  { echo "a64-bti-link: 'as' ($(command -v as)) is not an AArch64 assembler"; exit 2; }
lake build a64-bti-link-gen >/dev/null || { echo "a64-bti-link: build failed"; exit 2; }
view=$PWD/tests/aarch64/elf_view.py
start=$PWD/tests/aarch64/hardening/bti_start.S
tmp=$(mktemp -d) && [ -n "$tmp" ] && [ -d "$tmp" ] ||
  { echo "a64-bti-link: cannot create a scratch directory (TMPDIR ${TMPDIR:-unset})"; exit 2; }
trap 'rm -rf "$tmp"' EXIT
ulimit -c 0 # QEMU writes a core file for a guest that dies of a signal
timeout_s=${LXA_A64_BTI_TIMEOUT:-120}
if [ -n "${LXA_EXEC:-}" ]; then
  read -r -a profiles <<< "${LXA_A64_QEMU_CPUS:-max cortex-a57}"; how=emulated
else
  profiles=(native); how=native
fi
[ ${#profiles[@]} -gt 0 ] || { echo "a64-bti-link: LXA_A64_QEMU_CPUS names no CPU"; exit 2; }

# The ld version's expectations.
ldv=$(ld --version | head -1)
# The version: the last field, without a date suffix (2.45.1.20251203 is 2.45.1).
mm=$(awk '{ print $NF }' <<< "$ldv" | sed -E 's/\.[0-9]{8}$//')
case $mm in
  2.42|2.42.0) pie_pad=0; report=0 ;;
  2.45.1|2.46|2.46.0) pie_pad=1; report=1 ;;
  *) echo "a64-bti-link: no recorded expectations for ld ${mm:-?} ($ldv): measure and add them"; exit 1 ;;
esac
echo "a64-bti-link: $ldv ($(command -v ld)), expectations of $mm: PIE entries $([ $pie_pad = 1 ] &&
  echo padded || echo unpadded), -z bti-report $([ $report = 1 ] && echo implemented || echo ignored);" \
  "profiles ${profiles[*]} ($how)"

fail=0
bad() { echo "FAIL: $*"; fail=1; }
declare -A res
note() { [ "${res[$1,$2]:-}" = FAIL ] || res[$1,$2]=$3; }
claimfail() { bad "claim $1 ($2): ${*:3}"; res[$1,$2]=FAIL; }
# The CPU-independent claims hold in every profile once checked.
static_fail() { bad "claim $1: ${*:2}"; for p in "${profiles[@]}"; do res[$1,$p]=FAIL; done; }

# features FILE: the AArch64 feature property `readelf -n` prints ("BTI, PAC", ...; "none").
features() {
  local f; f=$(readelf -n "$1" 2>/dev/null | sed -n 's/^ *Properties: AArch64 feature: //p' | head -1)
  echo "${f:-none}"
}
# marked FILE WANT KIND [RULE...]: FILE is a KIND image (elf_view.py check, with the RULEs) whose
# AArch64 feature property is WANT with one PT_GNU_PROPERTY, which itself gives the loader WANT
# (elf_view.py property: the note at the segment's address), or, for WANT none, no
# .note.gnu.property section and no PT_GNU_PROPERTY. Prints the failure and fails.
marked() {
  local o=$1 want=$2 got gp v lp; shift 2
  v=$(python3 -I "$view" check "$o" "$@" 2>&1) || { echo "$(tr '\n' ' ' <<< "$v")"; return 1; }
  lp=$(python3 -I "$view" property "$o" 2>&1) || { echo "$(tr '\n' ' ' <<< "$lp")"; return 1; }
  [ "$lp" = "$want" ] || { echo "$o: PT_GNU_PROPERTY gives the loader '$lp', expected '$want'"; return 1; }
  got=$(features "$o"); gp=$(readelf -lW "$o" | grep -c GNU_PROPERTY)
  if [ "$want" = none ]; then
    [ "$got" = none ] && [ "$gp" = 0 ] && ! readelf -SW "$o" | grep -q '\.note\.gnu\.property' ||
      { echo "$o: AArch64 feature '$got', $gp PT_GNU_PROPERTY; expected no note"; return 1; }
  else
    [ "$got" = "$want" ] && [ "$gp" = 1 ] ||
      { echo "$o: AArch64 feature '$got', $gp PT_GNU_PROPERTY; expected '$want' and one"; return 1; }
  fi
}
# dis FILE: FILE's disassembly, in FILE.dis. insn FILE ADDR: the instruction at ADDR (hex,
# without 0x), as `OP OPERANDS` (objdump's, its <symbol> and // comments dropped).
dis() { objdump -d --no-show-raw-insn "$1" > "$1.dis"; }
insn() { grep -E "^ +$2:" "$1.dis" | head -1 | sed -E 's/^ +[0-9a-f]+:[[:space:]]+//; s/[[:space:]]*\/\/.*$//; s/[[:space:]]*<[^>]*>$//; s/[[:space:]]+/ /'; }
# sym FILE NAME: the address (hex, without 0x or leading zeros) of the label objdump prints as
# <NAME>: in FILE.dis.
sym() { awk -v n="<$2>:" '$2 == n { sub(/^0+/, "", $1); print $1; exit }' "$1.dis"; }
# first FILE NAME: the first instruction at <NAME>.
first() { local a; a=$(sym "$1" "$2"); [ -n "$a" ] && insn "$1" "$a"; }
# target INSN: the branch target of `bl ADDR` or `b ADDR` (hex), else nothing.
target() { sed -nE 's/^(bl|b) ([0-9a-f]+)$/\2/p' <<< "$1"; }
hex() { printf '%x' "$1"; }

# --- The objects ----------------------------------------------------------------------------
g=$tmp/gen
.lake/build/bin/a64-bti-link-gen "$g" || { echo "a64-bti-link: a64-bti-link-gen failed"; exit 1; }
nobj=0
while read -r name mask; do
  as --fatal-warnings -o "$g/$name.o" "$g/$name.s" 2> "$g/as.err" ||
    { bad "as rejects $name.s: $(head -3 "$g/as.err")"; continue; }
  v=$(python3 -I "$view" stacknote "$g/$name.o" 2>&1) || bad "$v"
  got=$(features "$g/$name.o")
  [ "$got" = "$mask" ] || bad "$name.o: AArch64 feature '$got', check gave '$mask'"
  # An object without a bit has no property note at all (not one with another property).
  [ "$mask" != none ] || ! readelf -SW "$g/$name.o" | grep -q '\.note\.gnu\.property' ||
    bad "$name.o: a .note.gnu.property section, but check gave no bit"
  nobj=$((nobj + 1))
done < "$g/masks.txt"
as --fatal-warnings -o "$g/start.o" "$start" 2> "$g/as.err" || { bad "as rejects bti_start.S"; }
[ "$(features "$g/start.o")" = "BTI, PAC" ] || bad "bti_start.o: '$(features "$g/start.o")', expected 'BTI, PAC'"
echo "objects: $nobj assembled, each note as check gave it ($(awk '{ $1 = ""; print }' "$g/masks.txt" |
  sort | uniq -c | tr -s ' \n' ' '))"
[ $fail = 0 ] || { echo "a64-bti-link: the objects failed; nothing linked"; exit 1; }
cd "$g" || exit 2
dl=(-dynamic-linker /lib/ld-linux-aarch64.so.1)

# --- Claim 1: the far bl's stub (static checks) ---------------------------------------------
far_ok=0
if ld -o far start.o far.o --section-start=.lx_far=0x20000000 2> far.err; then
  if why=$(marked far BTI static); then
    dis far
    T=$(sym far lx_bt_far); M=$(sym far bti_main)
    # bti_main's bl, its veneer (adrp x16, PAGE; add x16, x16, #IMM; br x16) and the stub.
    blv=$(awk -v f="<bti_main>:" '$2 == f { on = 1; next } on && /^[0-9a-f]+ </ { on = 0 }
      on && $2 == "bl" { print $3; exit }' far.dis)
    V=$blv
    # far.o enters the link with a direct call: the R_AARCH64_CALL26 at bti_main's bl is to
    # lx_bt_far, or to the section symbol .lx_far plus lx_bt_far's offset in it; and in the image
    # the target is beyond the bl's reach (+-128 MiB), so the veneer is ld's.
    objdump -d --no-show-raw-insn far.o > far.o.dis
    ob=$(awk -v f="<bti_main>:" '$2 == f { s = $1; on = 1; next } on && /^[0-9a-f]+ </ { on = 0 }
      on && $2 == "bl" { a = $1; sub(":", "", a); print s, a; exit }' far.o.dis |
      { read -r s a && hex $((16#$a - 16#$s)); })
    tv=$(readelf -sW far.o | awk '$8 == "lx_bt_far" { v = $2; sub(/^0+/, "", v); print (v == "" ? 0 : v); exit }')
    rr=$(readelf -rW far.o | awk -v o="$ob" '$3 == "R_AARCH64_CALL26" { x = $1; sub(/^0+/, "", x)
      if (x == "") x = "0"; if (x == o) { r = $5 " " $6 " " $7; n++ } } END { print (n == 1 ? r : "count " n + 0) }')
    case "$rr" in
      "lx_bt_far + 0"|".lx_far + ${tv:-?}") ;;
      *) static_fail 1 "far.o: the CALL26 at bti_main's bl (+${ob:-?}) is '$rr', not to lx_bt_far"; rr="" ;;
    esac
    bs=$(awk -v f="<bti_main>:" '$2 == f { on = 1; next } on && /^[0-9a-f]+ </ { on = 0 }
      on && $2 == "bl" { a = $1; sub(":", "", a); print a; exit }' far.dis)
    dist=$((16#${T:-0} - 16#${bs:-0}))
    if [ -n "$rr" ] && [ -n "$bs" ] && { [ $dist -ge $((1 << 27)) ] || [ $dist -lt $((-(1 << 27))) ]; }; then
      echo "  far.o: bti_main's bl at +$ob has R_AARCH64_CALL26 $rr; lx_bt_far is linked $(printf '%#x' $dist) from it, beyond bl's reach"
    elif [ -n "$rr" ]; then static_fail 1 "far: lx_bt_far $T is $dist bytes from the bl at $bs, within bl's reach"; fi
    i1=$(insn far "$V"); i2=$(insn far "$(hex $((16#$V + 4)))"); i3=$(insn far "$(hex $((16#$V + 8)))")
    page=$(sed -nE 's/^adrp x16, ([0-9a-f]+)$/\1/p' <<< "$i1")
    imm=$(sed -nE 's/^add x16, x16, #0x([0-9a-f]+)$/\1/p' <<< "$i2")
    if [ -n "$T" ] && [ -n "$V" ] && [ -n "$page" ] && [ -n "$imm" ] && [ "$i3" = "br x16" ]; then
      Sb=$(hex $((16#$page + 16#$imm)))
      s1=$(insn far "$Sb"); s2=$(insn far "$(hex $((16#$Sb + 4)))")
      if [ "$Sb" != "$T" ] && [ "$s1" = "bti c" ] && [ "$(target "$s2")" = "$T" ] &&
          [ "$(insn far "$T")" = "mov x0, #0x2a" ]; then
        echo "  far: bti_main's bl -> veneer $V (adrp/add/br x16) -> stub $Sb (bti c; b $T) -> lx_bt_far $T ($(insn far "$T"))"
        python3 -I "$view" patch far far-ctl "word@0x$Sb=0xd503201f" && chmod +x far-ctl &&
          [ "$(objdump -d --no-show-raw-insn far-ctl | grep -E "^ +$Sb:" | awk '{ print $2 }')" = nop ] &&
          far_ok=1 || static_fail 1 "cannot write the control far-ctl"
      else static_fail 1 "far: the veneer goes to $Sb ('$s1'; '$s2'), not a bti c stub to lx_bt_far $T"; fi
    else static_fail 1 "far: bti_main's bl ($blv) is not to a veneer: '$i1'; '$i2'; '$i3'"; fi
  else static_fail 1 "$why"; fi
else static_fail 1 "ld far: $(head -3 far.err)"; fi

# --- Claim 2: the PLT shapes ----------------------------------------------------------------
# slot FILE: the GOT slot ext@plt loads, if the entry is (after its optional bti c) exactly
# `adrp x16, PAGE; ldr x17, [x16, #OFF]; add x16, x16, #OFF; br x17` (objdump prints the ldr's
# offset in decimal, omitted when 0, and the add's in hex), else nothing.
slot() {
  local a i1 i2 i3 i4 page off off2
  a=$(sym "$1" ext@plt); [ -n "$a" ] || return
  [ "$(insn "$1" "$a")" = "bti c" ] && a=$(hex $((16#$a + 4)))
  i1=$(insn "$1" "$a"); i2=$(insn "$1" "$(hex $((16#$a + 4)))")
  i3=$(insn "$1" "$(hex $((16#$a + 8)))"); i4=$(insn "$1" "$(hex $((16#$a + 12)))")
  page=$(sed -nE 's/^adrp x16, ([0-9a-f]+)$/\1/p' <<< "$i1")
  if [ "$i2" = "ldr x17, [x16]" ]; then off=0
  else off=$(sed -nE 's/^ldr x17, \[x16, #([0-9]+)\]$/\1/p' <<< "$i2"); fi
  off2=$(sed -nE 's/^add x16, x16, #0x([0-9a-f]+)$/\1/p' <<< "$i3")
  [ -n "$page" ] && [ -n "$off" ] && [ -n "$off2" ] && [ "$i4" = "br x17" ] &&
    [ "$off" = $((16#$off2)) ] && hex $((16#$page + off))
}
# slotsym FILE ADDR: `NAME VALUE SHNDX` of the symbol of the one R_AARCH64_JUMP_SLOT (1026) at
# ADDR (hex), with addend 0, among the rows the loader processes (elf_view.py rows: DT_RELA's,
# then DT_JMPREL's, read through PT_DYNAMIC; the link's `rels` rule ties them to the dumps), read
# from DT_SYMTAB as the loader reads it (elf_view.py dynsym); else nothing.
slotsym() {
  local i
  i=$(python3 -I "$view" rows "$1" | awk -v a="$2" '{ o = $1; sub(/^0+/, "", o) }
    o == a && $2 == 1026 && $4 == 0 { n++; i = $3 } END { if (n == 1) print i }')
  [ -n "$i" ] && python3 -I "$view" dynsym "$1" "$i"
}
plt() {
  local o=$1 kind=$2 want_pad=$3 h e what
  dis "$o"
  h=$(first "$o" .plt); e=$(first "$o" ext@plt)
  [ "$h" = "bti c" ] || { static_fail 2 "$o: the PLT header starts with '$h', not bti c"; return; }
  if [ "$want_pad" = 1 ]; then what="bti c"; [ "$e" = "bti c" ]
  else what="unpadded (adrp x16)"; [[ $e == "adrp x16, "* ]]; fi ||
    { static_fail 2 "$o ($kind): ext@plt starts with '$e', expected $what"; return; }
  # The entry dispatches by br x17 through the slot the loader relocates for ext.
  local sl; sl=$(slot "$o")
  [ -n "$sl" ] && [ "$(slotsym "$o" "$sl" | cut -d' ' -f1)" = ext ] ||
    { static_fail 2 "$o ($kind): ext@plt does not load ext's JUMP_SLOT and br x17 (slot '${sl:-}')"; return; }
  echo "  $o ($kind): PLT header bti c; ext@plt $what, then br x17 through ext's JUMP_SLOT at $sl"
}
if ld -shared -o libext.so ext.o 2> libext.err && why=$(marked libext.so BTI shared); then
  dis libext.so
  # The definition the loader binds ext to: looked up through libext.so's DT_GNU_HASH and DT_HASH
  # (elf_view.py lookup), a global or weak FUNC, whose address holds bti c.
  if lk=$(python3 -I "$view" lookup libext.so ext 2>&1); then read -r _ ev eb et <<< "$lk"
  else ev=""; eb=""; et="$(tr '\n' ' ' <<< "$lk")"; fi
  ep=$(insn libext.so "${ev:-none}")
  if [ "$et" = FUNC ] && [ "$ep" = "bti c" ]; then
    echo "  libext.so: the loader's lookup of ext (through its hash tables) gives $eb FUNC $ev, which lands on bti c"
  else static_fail 2 "libext.so: the loader's lookup of ext gives '${ev:-}' (${eb:-} $et), landing on '$ep', not a FUNC on bti c"; fi
  if ld -pie "${dl[@]}" -o pie start.o call-pie.o libext.so 2> pie.err &&
      why=$(marked pie BTI pie has=AARCH64_BTI_PLT needed=libext.so rels); then
    plt pie PIE $pie_pad
    b=$(awk -v f="<bti_main>:" '$2 == f { on = 1; next } on && /^[0-9a-f]+ </ { on = 0 }
      on && $2 == "bl" { print $3; exit }' pie.dis)
    [ -n "$b" ] && [ "$b" = "$(sym pie ext@plt)" ] || static_fail 2 "pie: bti_main's bl goes to '$b', not ext@plt"
  else static_fail 2 "pie: ${why:-$(head -3 pie.err)}"; fi
  if ld -shared -o libshl.so call-pic.o libext.so 2> shl.err &&
      why=$(marked libshl.so BTI shared has=AARCH64_BTI_PLT needed=libext.so rels); then
    plt libshl.so -shared 0
    b=$(awk -v f="<lx_bt_shl>:" '$2 == f { on = 1; next } on && /^[0-9a-f]+ </ { on = 0 }
      on && $2 == "bl" { print $3; exit }' libshl.so.dis)
    [ -n "$b" ] && [ "$b" = "$(sym libshl.so ext@plt)" ] ||
      static_fail 2 "libshl.so: lx_bt_shl's bl goes to '$b', not ext@plt"
  else static_fail 2 "libshl.so: ${why:-$(head -3 shl.err)}"; fi
  if ld -no-pie "${dl[@]}" -o exec start.o canon.o libext.so 2> exec.err &&
      why=$(marked exec BTI exec has=AARCH64_BTI_PLT needed=libext.so rels); then
    plt exec ET_EXEC 1
    read -r cname cv cn <<< "$(slotsym exec "$(slot exec)")"
    [ "${cname:-}" = ext ] && [ "${cn:-}" = UND ] && [ -n "${cv:-}" ] && [ "$cv" = "$(sym exec ext@plt)" ] ||
      static_fail 2 "exec: ext's dynamic symbol is '$cv' ($cn), not UND at ext@plt $(sym exec ext@plt)"
    [ "${cn:-}" = UND ] && echo "  exec: ext's dynamic symbol: UND at ext@plt ($cv), the canonical entry"
    # bti_main's call: adrp R, PAGE; add R, R, #IMM; blr R, with PAGE + IMM ext@plt.
    read -r c1 c2 c3 < <(awk -v f="<bti_main>:" '$2 == f { on = 1; next } on && /^[0-9a-f]+ </ { on = 0 }
      on && $2 == "adrp" { a = $1; sub(":", "", a); print a; exit }' exec.dis | while read -r a; do
        echo "$a $(hex $((16#$a + 4))) $(hex $((16#$a + 8)))"; done)
    ca=$(insn exec "${c1:-none}"); cb=$(insn exec "${c2:-none}"); cc=$(insn exec "${c3:-none}")
    r=$(sed -nE 's/^adrp (x[0-9]+), [0-9a-f]+$/\1/p' <<< "$ca")
    cp=$(sed -nE 's/^adrp x[0-9]+, ([0-9a-f]+)$/\1/p' <<< "$ca")
    ci=$(sed -nE "s/^add $r, $r, #0x([0-9a-f]+)\$/\1/p" <<< "$cb")
    if [ -n "$r" ] && [ -n "$ci" ] && [ "$cc" = "blr $r" ] &&
        [ "$(hex $((16#$cp + 16#$ci)))" = "$(sym exec ext@plt)" ]; then
      echo "  exec: bti_main's adrp/add/blr $r calls ext@plt $(sym exec ext@plt)"
    else static_fail 2 "exec: bti_main's call is '$ca; $cb; $cc', not adrp/add/blr to ext@plt"; fi
  else static_fail 2 "exec: ${why:-$(head -3 exec.err)}"; fi
else static_fail 2 "libext.so: ${why:-$(head -3 libext.err)}"; fi

# --- Claims 3 and 4: -z force-bti, -z bti-report=error, and the AND -------------------------
# shlink OUT FLAGS... -- OBJ...: an -shared link; status in $st, stderr in OUT.err.
shlink() {
  local o=$1 fl=(); shift
  while [ "$1" != -- ]; do fl+=("$1"); shift; done; shift
  st=0; ld -shared ${fl[@]+"${fl[@]}"} -o "$o" "$@" 2> "$o.err" || st=$?
}
# andlink CLAIM OUT WANT [NAME] WARN FLAGS... -- OBJ...: links, with WANT (marked), and stderr
# empty (WARN 0) or a BTI warning naming NAME.o (WARN 1; NAME defaults to u).
andlink() {
  local c=$1 o=$2 want=$3 w=u warn; shift 3
  case $1 in 0|1) ;; *) w=$1; shift ;; esac
  warn=$1; shift
  shlink "$o" "$@"
  if [ $st -ne 0 ]; then static_fail "$c" "$o: ld failed ($st): $(head -2 "$o.err")"; return; fi
  why=$(marked "$o" "$want" shared) || { static_fail "$c" "$why"; return; }
  if [ "$warn" = 1 ]; then
    grep -qE "(^|[ /])$w\\.o: warning: BTI" "$o.err" || { static_fail "$c" "$o: no warning naming $w.o: $(head -2 "$o.err")"; return; }
  else
    [ ! -s "$o.err" ] || { static_fail "$c" "$o: stderr: $(head -2 "$o.err")"; return; }
  fi
  echo "  $o: $(features "$o")$([ "$warn" = 1 ] && echo " (warning: $(grep -o "$w\\.o: warning: .*" "$o.err" | head -1))")"
}
andlink 4 and-bp-bp2.so "BTI, PAC" 0 -- bp.o bp2.o
andlink 4 and-bp-b.so BTI 0 -- bp.o b.o
andlink 4 and-b-bp.so BTI 0 -- b.o bp.o
andlink 4 and-bp-u.so none 0 -- bp.o u.o
andlink 4 and-u-bp.so none 0 -- u.o bp.o
andlink 4 force-bp-u.so BTI 1 -z force-bti -- bp.o u.o
andlink 4 force-u-bp.so BTI 1 -z force-bti -- u.o bp.o
andlink 4 force-bp-bp2.so "BTI, PAC" 0 -z force-bti -- bp.o bp2.o
# PAC without BTI: the AND keeps PAC when an input lacks BTI, and -z force-bti adds BTI to it.
andlink 4 and-bp-p.so PAC 0 -- bp.o p.o
andlink 4 and-p-bp.so PAC 0 -- p.o bp.o
andlink 4 force-bp-p.so "BTI, PAC" p 1 -z force-bti -- bp.o p.o
andlink 4 force-p-bp.so "BTI, PAC" p 1 -z force-bti -- p.o bp.o
# Disjoint nonzero masks intersect to nothing; and -z force-bti supplies BTI with no BTI input.
andlink 4 and-b-p.so none 0 -- b.o p.o
andlink 4 and-p-b.so none 0 -- p.o b.o
andlink 4 force-u.so BTI 1 -z force-bti -- u.o
shlink report-bp-u.so -z force-bti -z bti-report=error -- bp.o u.o
if [ $report = 1 ]; then
  if [ $st -eq 1 ] && grep -q 'u\.o: error: BTI is required by -z force-bti' report-bp-u.so.err &&
      [ ! -e report-bp-u.so ]; then
    echo "  report-bp-u.so: refused ($st): $(grep -o 'u\.o: error: .*' report-bp-u.so.err | head -1)"
  else static_fail 3 "report-bp-u.so: status $st (expected 1, the error and no output): $(head -2 report-bp-u.so.err)"; fi
else
  if [ $st -eq 0 ] && grep -q -- '-z bti-report=error ignored' report-bp-u.so.err &&
      why=$(marked report-bp-u.so BTI shared); then
    echo "  report-bp-u.so: ld $mm ignores -z bti-report=error ($(grep -o 'warning: -z bti-report=error ignored' report-bp-u.so.err)) and links: BTI"
  else static_fail 3 "report-bp-u.so: status $st ($mm ignores the option): ${why:-} $(head -2 report-bp-u.so.err)"; fi
fi
shlink report-bp-bp2.so -z force-bti -z bti-report=error -- bp.o bp2.o
# Its stderr: nothing where the option is implemented; else exactly the ignored-option warning.
if [ $report = 1 ]; then ctl_err_ok() { [ ! -s report-bp-bp2.so.err ]; }
else ctl_err_ok() { [ "$(wc -l < report-bp-bp2.so.err)" = 1 ] && grep -q -- 'warning: -z bti-report=error ignored$' report-bp-bp2.so.err; }; fi
if [ $st -eq 0 ] && why=$(marked report-bp-bp2.so "BTI, PAC" shared) && ctl_err_ok; then
  echo "  report-bp-bp2.so (control): links, $(features report-bp-bp2.so)"
else static_fail 3 "report-bp-bp2.so (control): status $st: ${why:-} $(head -2 report-bp-bp2.so.err)"; fi
for c in 2 3 4; do for p in "${profiles[@]}"; do note $c "$p" ok; done; done

# --- Claim 1's runs, per profile ------------------------------------------------------------
# run PROFILE TRACE CMD...: an AArch64 program in a profile, status in $st; under an emulator
# with TRACE 1, every instruction traced to $tmp/trace (one PC per line).
run() {
  local p=$1 tr=$2; shift 2
  local cpu=(); [ "$p" = native ] || cpu=(-cpu "$p")
  [ "$tr" = 1 ] && [ "$p" != native ] && cpu+=(-one-insn-per-tb -d nochain,exec -D "$tmp/qlog")
  st=0
  # In a subshell, so that its report of a guest's signal goes to $tmp/out too.
  (timeout "$timeout_s" ${ex[@]+"${ex[@]}"} ${cpu[@]+"${cpu[@]}"} "$@"; exit $?) > "$tmp/out" 2>&1 || st=$?
  [ $st -eq 124 ] && echo "  timed out after $timeout_s s: $*"
  if [ "$tr" = 1 ] && [ "$p" != native ]; then
    sed -nE 's/^Trace [0-9]+: [^[]*\[[0-9a-f]+\/0*([0-9a-f]+)\/.*/\1/p' "$tmp/qlog" > "$tmp/trace"
    rm -f "$tmp/qlog"
  fi
  return 0
}
for p in "${profiles[@]}"; do
  [ $far_ok = 1 ] || break
  run "$p" 1 ./far
  if [ $st -ne 42 ]; then claimfail 1 "$p" "far exits $st, not 42: $(head -3 "$tmp/out")"; continue; fi
  if [ "$p" != native ]; then
    # The run goes veneer, stub, lx_bt_far: consecutive instructions of the trace.
    seq="$(hex $((16#$V + 8))) $Sb $(hex $((16#$Sb + 4))) $T"
    [[ " $(tr '\n' ' ' < "$tmp/trace")" == *" $seq "* ]] ||
      { claimfail 1 "$p" "far's trace does not run $seq (veneer's br, stub, lx_bt_far)"; continue; }
  fi
  run "$p" 1 ./far-ctl
  if [ "$p" = cortex-a57 ] && [ $st -ne 42 ]; then
    claimfail 1 "$p" "far-ctl exits $st: cortex-a57 has no BTI, so it must exit 42"; continue
  elif [ $st -eq 42 ]; then
    [ "$p" = max ] && { claimfail 1 "$p" "far-ctl exits 42: BTI is not enforced on -cpu max"; continue; }
    echo "  $p: far exits 42 through the stub; far-ctl too: BTI not enforced, claim 1 not run"
    note 1 "$p" "not run (BTI not enforced)"
  elif [ $st -eq 132 ]; then
    if [ "$p" = native ]; then
      echo "  $p: far exits 42; far-ctl dies of SIGILL (BTI enforced)"; note 1 "$p" ok
    elif [ "$(tail -n 1 "$tmp/trace")" = "$Sb" ]; then
      echo "  $p: far exits 42 through the stub; far-ctl dies of SIGILL at the stub $Sb"; note 1 "$p" ok
    else claimfail 1 "$p" "far-ctl dies of SIGILL after $(tail -n 1 "$tmp/trace"), not at the stub $Sb"; fi
  else claimfail 1 "$p" "far-ctl exits $st (want SIGILL, 132, or 42 without BTI): $(head -3 "$tmp/out")"; fi
done

# --- The table ------------------------------------------------------------------------------
names=("" "far bl: ld's bti c stub, enforced" "BTI PLT shapes ($mm)" "force-bti + bti-report=error"
  "PAC's AND; force-bti sets BTI only")
printf '\n%-40s' "claim"; for p in "${profiles[@]}"; do printf ' | %-28s' "$p"; done; echo
for c in 1 2 3 4; do
  printf '%-40s' "$c. ${names[$c]}"
  for p in "${profiles[@]}"; do
    r=${res[$c,$p]:-FAIL (no result)}
    [[ $r == FAIL* ]] && fail=1
    if [ "$p" = max ] && [[ $r == "not run"* ]]; then bad "claim $c: the max profile must run it"; fi
    printf ' | %-28s' "$r"
  done
  echo
done
[ $fail -eq 0 ] && echo "a64-bti-link: ok ($ldv)"
exit $fail
