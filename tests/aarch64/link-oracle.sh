#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 link oracle (step 16.9 of milestone 16): assembles, links and runs the programs of
# tests/A64LinkSample.lean, which `lake exe a64-link-oracle DIR` checks with `check` and writes
# (tests/A64LinkOracle.lean). The AArch64 counterpart of tests/link-oracle.sh. It checks:
#   - the sample under each code model, linked `gcc -no-pie`, `-pie -Wl,-z,text`, and as a
#     shared library (`-shared -Wl,-z,text`) with a PIE harness that interposes its globals; the
#     executables again against a provider library of their imports: no R_AARCH64_COPY, and the
#     imports stay dynamic (GLOB_DAT, ABS64 or JUMP_SLOT); every run's results equal C's;
#   - ELF hygiene: every output of a successful link is its link's kind of image, in the
#     loader's view (tests/aarch64/elf_view.py: a dynamic or static executable, a PIE or a
#     shared library), with no TEXTREL and a GNU_STACK segment RW without E; every object the script assembles
#     or compiles on its own a .note.GNU-stack section with no flags;
#   - each negative sample (refused by `check`) fails to link with the expected diagnostic;
#   - the ld facts of step 16.0 (docs/ASM-aarch64.md), so that a binutils change fails loudly;
#   - the copy-relocation and canonical-PLT samples and cases: exactly the expected
#     R_AARCH64_COPY relocations and UND symbols with the PLT entry's value, pointer equality,
#     and the linked value of each case's data word (static when it reaches a copy or a PLT
#     entry, a dynamic relocation otherwise);
#   - the veneer sample runs, through `__*_veneer`s that write only x16 and x17;
#   - the edges of ADR_PREL_PG_HI21 (checked exactly by ld), ADR_GOT_PAGE (not checked: it wraps,
#     to the page 8 GiB below) and PREL32, linked with `ld` alone;
#   - the TLS samples (milestone 20, step 20.12; tests/A64TlsLinkSample.lean), linked -no-pie:
#     local-exec at TPREL 2^24 - 1 links and runs, at 2^24 ld refuses with its diagnostic (and the
#     checker's note flags it); the first TLS byte at TPREL 64 under .p2align 6; Codex's
#     counterexamples of step 20.0 (a weak definition replaced by another input's strong one,
#     linked at its offset or refused 16 MiB further; a 16 MiB .tbss.pad before the symbol's own
#     section, one object refused without --gc-sections and at TPREL 16 with it): each linked lx_f's TPREL
#     (its two adds' immediates) as listed, its address and value C's; and the TLS negatives,
#     refused by the checker (A64LinkOracle) and by ld with their diagnostics, the link's trace
#     (`-y`) showing libtlsneg.so's definition of the symbol for the le-dso ones (ld's diagnostic
#     is the same without the library; the control, le-dso without -ltlsneg, must fail that
#     check) and no definition for le-undef. Every refused TLS link, case or negative, is paired
#     with its twin: the same flags and inputs, the access local-exec replaced by initial-exec,
#     which must link to an output of the intended kind (a dynamic executable, or a PIE for
#     le-dso-pie), with exactly the refused link's ld argv, captured NUL-separated by an ld
#     wrapper on gcc's -B path, so the real ld on a real output shows the mode a refused link
#     ran in. The pairs' controls: -pie then --no-pie, -pie then -G, and -pie then --unique
#     --no-pie, must each be caught by the twin's kind; an rpath holding ` -pie ` must change
#     nothing; a flag for the refused link alone must fail the argv comparison. The addend cases (addend-inclusive TPREL at
#     the edge) run by default; LXA_TLS_ADDENDS=0 leaves them out.
# Every AArch64 program runs under `timeout ${LXA_LINK_TIMEOUT:-120}` (seconds).
#   tests/aarch64/link-oracle.sh                                     (arm64)
#   PATH=$CROSS/wrap:$CROSS/bin:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/link-oracle.sh
# Follows docs/AARCH64-TOOLCHAIN.md: native tool names, every AArch64 program run under
# `${LXA_EXEC:-}`. Further AArch64 binutils (other versions; decision D1: every available version
# must agree) can be given in LXA_A64_EXTRA_BIN, directories of tools under their native names
# separated by spaces: the oracle then runs once more with each, first on PATH and given to
# `gcc -B`, so that gcc assembles and links with it.
set -uo pipefail
# grep -q in a pipeline may exit before the writer finishes, which pipefail reports as a failure:
# `matches` reads all of its input.
matches() { grep "$@" > /dev/null; }
# The tools' messages are parsed, so in the C locale.
export LC_ALL=C
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
tools="as ld readelf objdump"
if [ -n "${LXA_A64_EXTRA_BIN:-}" ] && [ -z "${LXA_A64_LINK_INNER:-}" ]; then
  abs=""
  for d in $LXA_A64_EXTRA_BIN; do
    a=$(cd "$d" 2>/dev/null && pwd -P) || { echo "a64-link-oracle: LXA_A64_EXTRA_BIN: no directory $d"; exit 2; }
    for t in $tools; do
      [ -x "$a/$t" ] || { echo "a64-link-oracle: LXA_A64_EXTRA_BIN: no executable $a/$t"; exit 2; }
    done
    abs="$abs $a"
  done
  st=0
  LXA_A64_LINK_INNER=1 "$self" "$@" || st=$?
  for d in $abs; do
    s=0; LXA_A64_LINK_INNER=1 LXA_A64_LINK_DIR="$d" PATH="$d:$PATH" "$self" "$@" || s=$?
    [ $s -gt $st ] && st=$s
  done
  exit $st
fi
cd "$(dirname "$0")/../.."
view=$PWD/tests/aarch64/elf_view.py
edit=$PWD/tests/aarch64/asm_edit.py
read -r -a ex <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "a64-link-oracle: on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)"
  exit 2
fi
B=()
if [ -n "${LXA_A64_LINK_DIR:-}" ]; then
  B=("-B$LXA_A64_LINK_DIR/")
  for t in $tools; do
    got=$(command -v "$t") && got=$(cd "$(dirname "$got")" && pwd -P)
    [ "$got" = "$LXA_A64_LINK_DIR" ] || { echo "a64-link-oracle: $t is $(command -v "$t"), not from $LXA_A64_LINK_DIR"; exit 2; }
  done
fi
cc() { gcc ${B[@]+"${B[@]}"} "$@"; }
for t in as ld; do
  p=$(cc -print-prog-name=$t)
  [ -n "$("$p" --version 2>/dev/null)" ] || { echo "a64-link-oracle: gcc's $t ($p) does not run"; exit 2; }
  [ -z "${LXA_A64_LINK_DIR:-}" ] || [ "$p" = "$LXA_A64_LINK_DIR/$t" ] ||
    { echo "a64-link-oracle: gcc -B$LXA_A64_LINK_DIR/ uses $p for $t"; exit 2; }
done
as --version 2>/dev/null | matches aarch64 ||
  { echo "a64-link-oracle: 'as' ($(command -v as)) is not an AArch64 assembler"; exit 2; }
lake build a64-link-oracle >/dev/null || { echo "a64-link-oracle: build failed"; exit 2; }
tmp=$(mktemp -d) && [ -d "$tmp" ] || { echo "a64-link-oracle: mktemp -d failed"; exit 2; }
trap 'rm -rf "$tmp"' EXIT
fail=0
note() { echo "FAIL: $*"; fail=1; }
timeout_s=${LXA_LINK_TIMEOUT:-120}
echo "a64-link-oracle: $(ld --version | head -1) ($(command -v ld)), gcc $(gcc -dumpversion)${B[0]:+ ${B[0]}}"
addends=${LXA_TLS_ADDENDS:-1}
oargs=("$tmp"); [ "$addends" = 1 ] && oargs+=(addends)
.lake/build/bin/a64-link-oracle "${oargs[@]}" || note "the checker's verdicts (above)"
cd "$tmp" || { echo "a64-link-oracle: cannot enter $tmp"; exit 2; }

# ELF hygiene. Every object the script assembles or compiles on its own: one .note.GNU-stack
# section, empty and with no flags (so ld makes the stack not executable); the C harnesses gcc compiles
# within a link are covered by their outputs' GNU_STACK only. Every output of a successful link:
# its link's kind (exec, static, pie or shared, as elf_view.py defines them; TEXTREL fails every
# kind), and GNU_STACK with flags RW.
nobj=0; nout=0
# stackchk OBJ: OBJ has one .note.GNU-stack, empty and without flags (elf_view.py stacknote, the
# rule every AArch64 harness applies to the printer's objects). Prints the failure and fails.
stackchk() {
  local v
  v=$(python3 -I "$view" stacknote "$1" 2>&1) || { sed 's/^FAIL: //' <<< "$v" | tr '\n' ' '; echo; return 1; }
}
stacknote() {
  local why
  nobj=$((nobj + 1))
  why=$(stackchk "$1") || note "$why"
}
asm() {
  as --fatal-warnings "$1.s" -o "$1.o" 2> "$1.err" || { note "as rejects $1.s"; head -5 "$1.err"; return 1; }
  stacknote "$1.o"
}
# hygchk KIND FILE: FILE must be KIND in the loader's view (elf_view.py check, which every
# AArch64 harness applies to its linked outputs: no TEXTREL, and one PT_GNU_STACK, exactly RW).
# Prints the failures and fails.
hygchk() {
  local v
  v=$(python3 -I "$view" check "$2" "$1" 2>&1) || { tr '\n' ' ' <<< "$v"; echo; return 1; }
}
# hygiene KIND FILE...: hygchk of each FILE (KIND is exec, static, pie or shared), noting failures.
hygiene() {
  local f v k=$1; shift
  for f in "$@"; do
    nout=$((nout + 1))
    v=$(hygchk "$k" "$f") || note "$(tr '\n' ' ' <<< "$v")"
  done
}
# run_to OUT PROG ARGS: runs the AArch64 program PROG, bounded, its output in OUT; notes a
# failure (or a timeout) and fails then.
run_to() {
  local out=$1 s=0; shift
  timeout "$timeout_s" ${ex[@]+"${ex[@]}"} "$@" > "$out" 2>&1 || s=$?
  if [ $s -eq 124 ]; then note "running $* timed out after ${timeout_s}s"; head -20 "$out"; return 1
  elif [ $s -ne 0 ]; then note "running $* failed (status $s):"; head -20 "$out"; return 1; fi
}
run() { run_to run.out "$@"; }
# dynrel FILE SYM: the types of FILE's dynamic relocations against SYM, one per line; fails when
# readelf does.
dynrel() {
  local r
  r=$(readelf -rW "$1") || return 1
  awk -v s="$2" '$3 ~ /^R_AARCH64_/ && ($5 == s || index($5, s "@") == 1) { print $3 }' <<< "$r" | sort -u
}
# disasm FILE FN: FN's instructions, "MNEMONIC OPERANDS" per line.
disasm() {
  objdump -d --no-show-raw-insn "$1" | awk -v f="<$2>:" '$2 == f { on = 1; next } on && /^$/ { on = 0 }
    on && /^ +[0-9a-f]+:/ { sub(/^ +[0-9a-f]+:\t/, ""); gsub(/\t/, " "); print }'
}

# The samples. Every link also has extra.o, which defines the sample's hidden imports; the
# -strong links also strong.o, whose strong definitions replace the sample's weak ones.
if cc -c -fPIC -o extra.o extra.c && cc -c -fPIC -o strong.o strong.c; then
  stacknote extra.o; stacknote strong.o
else note "compiling extra.c or strong.c failed"; fi
for m in nonpic pie; do
  if [ $m = nonpic ]; then fl=(-no-pie -fno-pie); k=exec; else fl=(-pie -fPIE); k=pie; fi
  asm $m || continue
  for v in $m $m-strong; do
    if [ $v = $m ]; then objs=(extra.o); else objs=(extra.o strong.o); fi
    if cc "${fl[@]}" -Wl,-z,text -o $v $v-harness.c $m.o "${objs[@]}" 2> $v.ld; then
      hygiene $k $v; run ./$v
    else note "linking $v failed"; head -5 $v.ld; fi
  done
done
# The executables again, with their imports from a provider library: no copy relocations, and
# the imports stay dynamic. The harnesses are -fPIC, so that only the sample could make copies.
dynamic() {
  local s
  [ -z "$(readelf -rW "$1" | grep R_AARCH64_COPY)" ] || note "$1 has copy relocations"
  for s in lx_ext_data lx_ext_fn lx_nt_data lx_nt_fn lx_comm lx_weak_fn lx_weak_obj; do
    dynrel "$1" $s | matches -Ex 'R_AARCH64_(GLOB_DAT|ABS64|JUMP_SLOT)' || note "$1: no dynamic relocation for $s"
  done
}
if cc -shared -fPIC -o libprov.so provider.c 2> prov.ld; then
  hygiene shared libprov.so
  for m in nonpic pie; do
    if [ $m = nonpic ]; then fl=(-no-pie); k=exec; else fl=(-pie); k=pie; fi
    if cc "${fl[@]}" -fPIC -Wl,-z,text -o $m-dso $m-dso-harness.c $m.o extra.o -L. -lprov -Wl,-rpath,"$tmp" \
        2> $m-dso.ld; then
      hygiene $k $m-dso; dynamic $m-dso; run ./$m-dso
    else note "linking $m-dso failed"; head -5 $m-dso.ld; fi
  done
else note "building libprov.so failed"; head -5 prov.ld; fi
# PIC: a shared library, and a PIE harness linked against it that interposes its globals and
# defines its weak function and object; again with strong.o in the library (liblxs.so).
if asm pic; then
  for v in pic pic-strong; do
    if [ $v = pic ]; then objs=(extra.o); l=lx; else objs=(extra.o strong.o); l=lxs; fi
    if cc -shared -Wl,-z,text -o lib$l.so pic.o "${objs[@]}" 2> $v.ld &&
        cc -pie -fPIE -Wl,-z,text -o $v $v-harness.c -L. -l$l -Wl,-rpath,"$tmp" 2>> $v.ld; then
      hygiene shared lib$l.so; hygiene pie $v; run ./$v
    else note "linking $v failed"; head -5 $v.ld; fi
  done
fi

# The negatives: refused by the checker, and by ld with the listed diagnostic.
nneg=0
printf 'long lx_e = 5;\n' > neg.c
if cc -shared -fPIC -o libneg.so neg.c; then hygiene shared libneg.so; else note "building libneg.so failed"; fi
while IFS=$'\t' read -r name mode diag; do
  nneg=$((nneg + 1)); b=neg-$name
  [ -n "$diag" ] || { note "$b: no ld diagnostic listed"; continue; }
  asm "$b" || continue
  case $mode in
    pie) cmd=(cc -pie -nostartfiles -Wl,-z,text -Wl,-e,lx_f -o "$b" "$b.o" -L. -lneg) ;;
    pic) cmd=(cc -shared -Wl,-z,text -o "$b.so" "$b.o") ;;
    *) note "$b: unknown link mode $mode"; continue ;;
  esac
  if "${cmd[@]}" 2> "$b.ld"; then note "$b links, but the checker refuses it"
  else grep -qF -- "$diag" "$b.ld" || note "$b: ld did not report \"$diag\": $(grep -v collect2 "$b.ld" | head -1)"; fi
done < negatives.txt
[ "$nneg" -eq 11 ] || note "expected 11 negative samples, found $nneg"

# The ld facts of step 16.0 (facts.txt: NAME, the link, the check; see A64LinkSample.facts).
nfact=0
while IFS=$'\t' read -r name mode what; do
  nfact=$((nfact + 1)); b=fact-$name; out=$b
  asm "$b" || continue
  case $mode in
    nopie) cmd=(cc -no-pie -fPIC -Wl,-z,text -o "$b" "$b.c" "$b.o"); k=exec ;;
    pie) cmd=(cc -pie -fPIC -Wl,-z,text -o "$b" "$b.c" "$b.o"); k=pie ;;
    static) cmd=(cc -static -o "$b" "$b.c" "$b.o"); k=static ;;
    shared) cmd=(cc -shared -Wl,-z,text -o "lib$b.so" "$b.o"); out=lib$b.so; k=shared ;;
    *) note "fact $name: unknown link mode $mode"; continue ;;
  esac
  if ! "${cmd[@]}" 2> "$b.ld" || [ -s "$b.ld" ]; then
    note "fact $name: ld does not link it without a diagnostic: $(grep -v collect2 "$b.ld" | head -2 | tr '\n' ' ')"; continue
  fi
  hygiene $k "$out"
  if [ $mode = shared ] && [ -f "$b.c" ]; then
    cc -pie -fPIC -Wl,-z,text -o "$b" "$b.c" -L. -l"$b" -Wl,-rpath,"$tmp" 2> "$b.ld" ||
      { note "fact $name: linking the executable failed: $(head -2 "$b.ld")"; continue; }
    hygiene pie "$b"
  fi
  case $what in
    run) run "./$b" ;;
    link) ;;
    # The call site: lx_f + 8, after the frame's stp and mov.
    nop) [ "$(disasm "$b" lx_f | sed -n 3p)" = nop ] && ! disasm "$b" lx_f | matches '^bl ' ||
      note "fact $name: the bl at lx_f+8 did not become a nop: $(disasm "$b" lx_f | tr '\n' ';')" ;;
    plt) disasm "$b" lx_f | matches '^bl [0-9a-f]* <lx_w@plt>$' && dynrel "$b" lx_w | matches -x R_AARCH64_JUMP_SLOT ||
      note "fact $name: the bl does not go through a PLT entry: $(disasm "$b" lx_f | tr '\n' ';') $(dynrel "$b" lx_w | tr '\n' ' ')" ;;
    gotload)
      # adrp x0, PAGE; ldr x0, [x0, #OFF], with PAGE + OFF in .got.
      d=$(disasm "$b" lx_f | sed -n '1,2p' | tr '\n' ';')
      if [[ $d =~ ^adrp\ x0,\ ([0-9a-f]+)\ \<[^\>]*\>\;ldr\ x0,\ \[x0,\ \#([0-9]+)\]\;$ ]]; then
        ea=$((0x${BASH_REMATCH[1]} + BASH_REMATCH[2]))
        read -r ga gs < <(readelf -SW "$b" | sed 's/^ *\[ *[0-9]*\]//' | awk '$1 == ".got" { print $3, $5; exit }')
        [[ ${ga:-} =~ ^[0-9a-f]+$ && ${gs:-} =~ ^[0-9a-f]+$ ]] && [ $ea -ge $((0x$ga)) ] && [ $((ea + 8)) -le $((0x$ga + 0x$gs)) ] ||
          note "fact $name: lx_f loads from $(printf %x $ea), not from .got (${ga:-none}, size ${gs:-none})"
      else note "fact $name: lx_f is not a GOT load: $(disasm "$b" lx_f | tr '\n' ';')"; fi
      if d=$(dynrel "$b" lx_h); then [ -z "$d" ] || note "fact $name: a dynamic relocation against lx_h: $d"
      else note "fact $name: readelf -rW fails"; fi
      run "./$b" ;;
    *) note "fact $name: unknown check $what" ;;
  esac
done < facts.txt
[ "$nfact" -eq 14 ] || note "expected 14 facts, found $nfact"

# wordck EXE SPEC SYM TARGET: the linked data word at the case's lx_w8 (SPEC from the manifest,
# BYTES:abs:A for SYM+A or BYTES:rel:A for SYM+A - .; nothing to check for -). With a TARGET (the
# address the word must reach: the copy, or the PLT entry) the word must hold TARGET + A (- P)
# statically, with no dynamic relocation at it; without one it must carry a dynamic relocation
# against SYM with addend A. A TLS lx_w8 (in .tdata) is at the TLS segment's address plus its
# value. Prints what is wrong and fails when the word is wrong or cannot be read.
wordck() {
  local n k a val ty ndx addr off o got want i b dyn rt sign tls rel bytes hex='^[0-9a-f]+$'
  [ "$2" = - ] && return 0
  IFS=: read -r n k a <<< "$2"
  case "$n:$k" in 8:abs) rt=R_AARCH64_ABS64;; 4:abs) rt=R_AARCH64_ABS32;; 4:rel) rt=R_AARCH64_PREL32;; 8:rel) rt=R_AARCH64_PREL64;; *) echo "bad spec $2"; return 1;; esac
  [[ $a =~ ^-?[0-9]+$ ]] || { echo "bad spec $2"; return 1; }
  read -r val ty ndx < <(readelf -sW "$1" | awk '$8 == "lx_w8" { print $2, $4, $7; exit }')
  [[ ${val:-} =~ $hex && ${ndx:-} =~ ^[0-9]+$ ]] || { echo "no lx_w8"; return 1; }
  if [ "$ty" = TLS ]; then
    tls=$(readelf -lW "$1" | awk '$1 == "TLS" { sub(/^0x/, "", $3); print $3; exit }')
    [[ $tls =~ $hex ]] || { echo "lx_w8 is TLS, but there is no TLS segment"; return 1; }
    val=$(printf '%x' $((0x$tls + 0x$val)))
  fi
  if [ "$a" -lt 0 ]; then sign="-$(printf %x $((-a)))"; else sign="+$(printf %x "$a")"; fi
  rel=$(readelf -rW "$1") || { echo "readelf -rW fails"; return 1; }
  dyn=$(awk -v p="$val" -v s="$3" '{ o = $1; sub(/^0+/, "", o); q = p; sub(/^0+/, "", q) }
    o == q && o != "" { print $3, ($5 == s || index($5, s "@") == 1) ? "sym" : $5, $6 $7; exit }' <<< "$rel")
  if [ -z "$4" ]; then
    [ -n "$dyn" ] || { echo "no dynamic relocation at lx_w8"; return 1; }
    [ "$dyn" = "$rt sym $sign" ] || { echo "dynamic relocation at lx_w8: $dyn, expected $rt $3 $sign"; return 1; }
    return 0
  fi
  [ -z "$dyn" ] || { echo "a dynamic relocation at lx_w8 ($dyn), expected the static word"; return 1; }
  [[ $4 =~ $hex ]] || { echo "bad target $4"; return 1; }
  read -r addr off < <(readelf -SW "$1" | sed 's/^ *\[ */[/' | awk -v i="[$ndx]" '$1 == i { print $4, $5; exit }')
  [[ ${addr:-} =~ $hex && ${off:-} =~ $hex ]] || { echo "no section [$ndx] for lx_w8"; return 1; }
  o=$((0x$off + 0x$val - 0x$addr))
  bytes=$(od -An -tx1 -v -j "$o" -N "$n" "$1") || { echo "od fails"; return 1; }
  got=0; i=0
  for b in $bytes; do got=$((got | (0x$b << (8 * i)))); i=$((i + 1)); done
  [ "$i" -eq "$n" ] || { echo "read $i of the $n bytes of lx_w8"; return 1; }
  want=$((0x$4 + a)); [ "$k" = rel ] && want=$((want - 0x$val))
  [ "$n" -lt 8 ] && want=$((want & ((1 << (8 * n)) - 1)))
  [ "$got" -eq "$want" ] || { printf 'lx_w8 holds %x, expected %x\n' "$got" "$want"; return 1; }
}

# Copy relocations (nonPic, --assume-copy-relocs): the sample refers directly to libc's stdout
# and stderr, to libcopy.so's lx_copy_obj and to a common symbol libcopy.so also defines. The
# harness is -fPIC, so the copies are the sample's.
ncopy=0
if cc -shared -fPIC -o libcopy.so libcopy.c 2> copylib.ld && asm copy &&
    cc -no-pie -fPIC -Wl,-z,text -o copy copy-harness.c copy.o -L. -lcopy -Wl,-rpath,"$tmp" 2> copy.ld; then
  hygiene shared libcopy.so; hygiene exec copy
  # Every R_AARCH64_COPY, by symbol (without its version), with multiplicity: exactly one each.
  if r=$(readelf -rW copy); then
    copies=$(awk '$3 == "R_AARCH64_COPY" { s = $5; sub(/@.*/, "", s); print s }' <<< "$r" | sort)
    ncopy=$(grep -c . <<< "$copies")
    [ "$copies" = "$(printf '%s\n' stdout stderr lx_copy_obj lx_copy_comm | sort)" ] ||
      note "copy: the R_AARCH64_COPY relocations are not one each for stdout, stderr, lx_copy_obj, lx_copy_comm: $(tr '\n' ' ' <<< "$copies")"
  else note "copy: readelf -rW fails"; fi
  if run_to copy.out ./copy; then
    { grep -qx "lx-copy: stdout ok" copy.out && grep -qx "lx-copy: stderr ok" copy.out; } ||
      { note "copy: the streams loaded by the sample did not print"; head -5 copy.out; }
  fi
else note "linking copy failed"; head -5 copylib.ld copy.ld 2>/dev/null; fi
# What forces a copy: each case linked against libcopy.so with a trivial main, with the outcome
# copy-cases.txt lists (copy: an R_AARCH64_COPY for lx_copy_obj; nocopy: none; fail: no link,
# with the listed diagnostic), and the linked value of its data word (wordck).
ncc=0; nw=0
printf 'int main(void) { return 0; }\n' > cc-main.c
while IFS=$'\t' read -r name want word diag; do
  ncc=$((ncc + 1)); b=cc-$name
  asm "$b" || continue
  if cc -no-pie -fPIC -Wl,-z,text -o "$b" cc-main.c "$b.o" -L. -lcopy -Wl,-rpath,"$tmp" 2> "$b.ld"; then
    # The R_AARCH64_COPY records for lx_copy_obj: one (copy) or none (nocopy).
    if r=$(readelf -rW "$b"); then
      nc=$(awk '$3 == "R_AARCH64_COPY" && ($5 == "lx_copy_obj" || index($5, "lx_copy_obj@") == 1)' <<< "$r" | grep -c .)
      case $nc in 0) got=nocopy ;; 1) got=copy ;; *) got="$nc-copies" ;; esac
    else got=unreadable; note "copy case $name: readelf -rW fails"; fi
    hygiene exec "$b"
    tgt=""
    if [ "$got" = copy ]; then
      tgt=$(readelf --dyn-syms -W "$b" | awk '$8 == "lx_copy_obj" && $7 != "UND" { print $2; exit }')
      [[ $tgt =~ ^[0-9a-f]+$ ]] || { note "copy case $name: no address for the copy of lx_copy_obj"; tgt=unread; }
    fi
    w=$(wordck "$b" "$word" lx_copy_obj "$tgt") || note "copy case $name: ${w:-wordck fails}"
    [ "$word" = - ] || nw=$((nw + 1))
  else
    got=fail
    grep -qF -- "$diag" "$b.ld" || note "copy case $name: ld did not report \"$diag\": $(grep -v collect2 "$b.ld" | head -1)"
  fi
  [ "$got" = "$want" ] || { note "copy case $name: expected $want, ld gave $got"; head -3 "$b.ld"; }
done < copy-cases.txt
[ "$ncc" -eq 24 ] || note "expected 24 copy cases, found $ncc"

# Canonical PLT entries (nonPic, --assume-canonical-plt): the sample takes the addresses of libc's
# puts and of libplt.so's lx_plt_fn directly. The harness is -fPIC, so the canonical entries are
# the sample's: the executable's dynamic symbol is undefined, STT_FUNC, with the address of the
# function's PLT entry as its value. The sample writes its imports STT_FUNC (typed imports).
# canon EXE NAME: canonical (undefined, FUNC, value = NAME@plt's address), plain (undefined,
# value 0), defined (EXE defines it: a copy, for example), none (no dynamic symbol), or other.
canon() {
  local plt
  plt=$(objdump -d "$1" | awk -v s="<$2@plt>:" '$2 == s { print $1; exit }')
  readelf --dyn-syms -W "$1" | awk -v s="$2" -v plt="$plt" '$8 == s || index($8, s "@") == 1 {
    v = $2; sub(/^0+/, "", v); p = plt; sub(/^0+/, "", p)
    if ($7 != "UND") r = "defined"
    else if (v == "") r = "plain"
    else if ($4 == "FUNC" && v == p) r = "canonical"
    else r = "other(" $2 "/" $4 "/" $7 ", plt " plt ")"
    print r; f = 1; exit }
    END { if (!f) print "none" }'
}
nplt=0
# libplt.so from C (lx_plt_fn STT_FUNC), and a hand-written one whose lx_plt_fn is STT_NOTYPE: the
# sample's STT_FUNC import gives it a canonical entry against both.
mkdir -p plt-ntlib
printf '\t.text\n\t.globl lx_plt_fn\nlx_plt_fn:\tmov x0, #0x4242\n\tret\n\t.size lx_plt_fn, .-lx_plt_fn\n\t.globl lx_plt_fn_dso\n\t.type lx_plt_fn_dso, %%function\nlx_plt_fn_dso:\tadrp x0, :got:lx_plt_fn\n\tldr x0, [x0, :got_lo12:lx_plt_fn]\n\tret\n\t.section .note.GNU-stack,"",%%progbits\n' > plt-ntlib/lib.s
if cc -shared -fPIC -o libplt.so libplt.c 2> pltlib.ld && asm plt && asm plt-ntlib/lib &&
    cc -shared -Wl,-soname,libplt.so -o plt-ntlib/libplt.so plt-ntlib/lib.o 2>> pltlib.ld; then
  readelf --dyn-syms -W plt-ntlib/libplt.so | matches -E 'NOTYPE +GLOBAL +DEFAULT +[0-9]+ lx_plt_fn$' ||
    note "plt-ntlib/libplt.so: lx_plt_fn is not STT_NOTYPE"
  hygiene shared libplt.so plt-ntlib/libplt.so
  for v in plt plt-nt; do
    if [ $v = plt ]; then L=.; else L=plt-ntlib; fi
    if cc -no-pie -fPIC -Wl,-z,text -o "$v" plt-harness.c plt.o -L"$L" -lplt -Wl,-rpath,"$tmp/$L" 2> "$v.ld"; then
      hygiene exec "$v"
      for s in puts lx_plt_fn; do
        if [ "$(canon "$v" $s)" = canonical ]; then nplt=$((nplt + 1))
        else note "$v: $s has no canonical PLT entry ($(canon "$v" $s))"; fi
      done
      if run_to "$v.out" "./$v"; then
        grep -qx "lx-plt: puts ok" "$v.out" || { note "$v: puts called through the sample's address did not print"; head -5 "$v.out"; }
      fi
    else note "linking $v failed"; head -5 "$v.ld"; fi
  done
else note "building libplt.so or plt.o failed"; head -5 pltlib.ld 2>/dev/null; fi
# What gives the canonical entry: each case linked against libplt.so with a trivial main, with the
# outcome plt-cases.txt lists (canonical, plain, or fail: no link, with the listed diagnostic),
# and the linked value of its data word (wordck).
npc=0
while IFS=$'\t' read -r name want word diag; do
  npc=$((npc + 1)); b=pc-$name
  asm "$b" || continue
  if cc -no-pie -fPIC -Wl,-z,text -o "$b" cc-main.c "$b.o" -L. -lplt -Wl,-rpath,"$tmp" 2> "$b.ld"; then
    got=$(canon "$b" lx_plt_fn); hygiene exec "$b"
    tgt=$(objdump -d "$b" | awk '$2 == "<lx_plt_fn@plt>:" { print $1; exit }')
    w=$(wordck "$b" "$word" lx_plt_fn "$tgt") || note "plt case $name: ${w:-wordck fails}"
    [ "$word" = - ] || nw=$((nw + 1))
  else
    got=fail
    grep -qF -- "$diag" "$b.ld" || note "plt case $name: ld did not report \"$diag\": $(grep -v collect2 "$b.ld" | head -1)"
  fi
  [ "$got" = "$want" ] || { note "plt case $name: expected $want, ld gave $got"; head -3 "$b.ld"; }
done < plt-cases.txt
[ "$npc" -eq 22 ] || note "expected 22 plt cases, found $npc"

# Veneers: .lx_far 512 MiB above .text, non-PIE and PIE. Both calls go through a veneer ld adds,
# named __*_veneer (the name differs between versions), which writes only x16 and x17 (and the
# flags) and ends in br x16 or br x17.
nven=0
if asm veneer; then
  for m in nopie pie; do
    if [ $m = nopie ]; then fl=(-no-pie -fno-pie); k=exec; else fl=(-pie -fPIE -Wl,-z,text); k=pie; fi
    if cc "${fl[@]}" -Wl,--section-start=.lx_far=0x20000000 -o veneer-$m veneer-harness.c veneer.o \
        2> veneer-$m.ld; then
      hygiene $k veneer-$m; run ./veneer-$m
      for f in lx_vn_call lx_vn_far; do
        disasm veneer-$m $f | matches -E '^bl [0-9a-f]+ <__[^>]*_veneer>$' ||
          note "veneer-$m: the bl in $f does not go through a veneer: $(disasm veneer-$m $f | grep '^bl')"
      done
      v=$(objdump -d --no-show-raw-insn veneer-$m | awk '/^[0-9a-f]+ <__.*_veneer>:$/ { on = 1; n++; next }
        on && /^$/ { on = 0 } on && /^ +[0-9a-f]+:/ { sub(/^ +[0-9a-f]+:\t/, ""); gsub(/\t/, " "); print n ": " $0 }')
      n=$(awk -F: '{ print $1 }' <<< "$v" | sort -u | wc -l)
      [ "$n" -ge 2 ] || note "veneer-$m: $n veneers, expected 2 or more"
      nven=$((nven + n))
      # adrp, add and mov* write their first operand; ldr only with no writeback (no `!`, no
      # post-index), from a base of x16 or x17 or a literal.
      bad=$(grep -Ev ': ((adrp|add|mov|movz|movk) x1[67],|ldr x1[67], (\[x1[67](, #-?(0x)?[0-9a-f]+)?\]|[0-9a-f]+ <[^>]*>)$|br x1[67]$)' <<< "$v" || true)
      [ -z "$bad" ] || note "veneer-$m: a veneer instruction that writes another register: $bad"
      # Each veneer: one br, its last instruction.
      awk -F': ' '{ last[$1] = $2; if ($2 ~ /^br /) nbr[$1]++ }
        END { for (k in last) if (nbr[k] != 1 || last[k] !~ /^br x1[67]$/) exit 1 }' <<< "$v" ||
        note "veneer-$m: a veneer does not end in its only br x16 or br x17: $v"
    else note "linking veneer-$m failed"; head -5 veneer-$m.ld; fi
  done
fi

# The edges of the ranges, linked with ld alone (-Ttext=0x200000000, one section placed): ok,
# ok-page:P (the adrp reaches page P), ok-word:W (the PREL32 word, at the start of .data, holds
# W), truncated:KIND (ld reports it), ok-got (the adrp reaches .got's page) or wrap (it links,
# but ld does not check ADR_GOT_PAGE: the page displacement, 4 GiB, wraps to -4 GiB, so the adrp
# reaches the page 8 GiB (2^33) below .got's).
nfar=0
while IFS=$'\t' read -r name sec addr want; do
  nfar=$((nfar + 1)); b=far-$name
  asm "$b" || continue
  if ld -static -e lx_start -Ttext=0x200000000 --section-start="$sec=0x$addr" -o "$b" "$b.o" 2> "$b.ld"; then
    hygiene static "$b"
    case $want in
      ok-page:*)
        pg=$(disasm "$b" lx_start | awk '$1 == "adrp" { print $3; exit }')
        [ "$pg" = "${want#ok-page:}" ] || note "far $name: the adrp reaches ${pg:-nothing}, expected ${want#ok-page:}" ;;
      ok-word:*)
        read -r addr off < <(readelf -SW "$b" | sed 's/^ *\[ *[0-9]*\]//' | awk '$1 == ".data" { print $3, $4; exit }')
        if [[ ${off:-} =~ ^[0-9a-f]+$ ]] && bytes=$(od -An -tx1 -v -j $((0x$off)) -N 4 "$b"); then
          read -r b0 b1 b2 b3 <<< "$bytes"
          w=$(printf %x $((0x${b0:-0} | 0x${b1:-0} << 8 | 0x${b2:-0} << 16 | 0x${b3:-0} << 24)))
          [ -n "${b3:-}" ] && [ "$w" = "${want#ok-word:}" ] || note "far $name: the PREL32 word is ${w:-unreadable}, expected ${want#ok-word:}"
        else note "far $name: no .data"; fi ;;
      ok-got|wrap)
        # The first adrp in lx_start: its address and the page it reaches.
        read -r pa pg < <(objdump -d --no-show-raw-insn "$b" | awk '$2 == "<lx_start>:" { on = 1; next }
          on && /^$/ { exit } on && $2 == "adrp" { sub(/:$/, "", $1); print $1, $4; exit }')
        gp=$(readelf -SW "$b" | sed 's/^ *\[ *[0-9]*\]//' | awk '$1 == ".got" { print $3; exit }')
        if ! [[ ${pa:-} =~ ^[0-9a-f]+$ && ${pg:-} =~ ^[0-9a-f]+$ && ${gp:-} =~ ^[0-9a-f]+$ ]]; then
          note "far $name: no adrp or no .got"
        else
          gpage=$((0x$gp & ~0xfff)); ppage=$((0x$pa & ~0xfff))
          # The layout asked for: .got's page 0xfffff000 (ok-got) or 0x100000000 (wrap) ahead.
          if [ $want = ok-got ]; then dist=$((0xfffff000)); else dist=$((0x100000000)); fi
          [ $((gpage - ppage)) -eq $dist ] ||
            note "far $name: .got's page is $(printf %x $((gpage - ppage))) from the adrp's, expected $(printf %x $dist)"
          if [ $want = ok-got ]; then exp=$gpage
          else exp=$(( ((gpage - ppage + (1 << 32)) % (1 << 33) + (1 << 33)) % (1 << 33) - (1 << 32) + ppage ))
            [ $exp -ne $gpage ] || note "far $name: .got's page is within the adrp's reach"
          fi
          [ $((0x$pg)) -eq $exp ] || note "far $name ($want): the adrp at $pa reaches $pg, expected $(printf %x $exp) (.got at $gp)"
        fi ;;
      *) note "far $name: ld links it, expected $want" ;;
    esac
  else
    case $want in
      truncated:*) grep -qF "relocation truncated to fit: R_AARCH64_${want#truncated:}" "$b.ld" ||
        note "far $name: ld did not report R_AARCH64_${want#truncated:} truncated: $(head -1 "$b.ld")" ;;
      *) note "far $name: ld does not link it, expected $want: $(head -2 "$b.ld" | tr '\n' ' ')" ;;
    esac
  fi
done < far-cases.txt
[ "$nfar" -eq 15 ] || note "expected 15 far cases, found $nfar"

# The TLS samples (tls-cases.txt: NAME, LINK, OBJ, OUTCOME, TPREL, SYM, DIAG), which must be
# exactly the cases written out here, by name, link, object, verdict, TPREL, the accessed name+K
# and diagnostic. Every one is
# linked -no-pie from the object of case OBJ (tls-OBJ.s: its own, but gc-pad-gc links gc-pad's,
# so that only --gc-sections turns gc-pad's refusal into a run), with its other input
# (tls-NAME-b.s) and its C main (a trivial one for a failure); a run case's
# lx_f must be `mrs x0, tpidr_el0; add x0, x0, #HI, lsl #12; add x0, x0, #LO` with HI:LO its
# TPREL, and run (C's address and value); a fail case must be refused with its diagnostic. Before
# every case links, run or refused, each of its input objects' TLS records (every TLS section,
# symbol and relocation, each with every field) must be exactly its expected ones (tlsrecs,
# tlsexp: its access's local-exec pair at lx_f's words to name+K), whatever the program declares;
# a refused case's in its pair, with its twin's. A run's expected definition must hold the byte
# at name+K its C main reads and writes (tlsreach). Every
# case must reach its verdict (counted per verdict against this table). Each link runs traced
# (`gcc -v -Wl,-v`): the ld collect2 ran must be LXA_A64_LINK_DIR's, by path and version, and
# otherwise the version of the ld on PATH, so that every verdict is that ld's.
T=$'\t'
{ printf '%s\n' "le-edge${T}nopie${T}le-edge${T}run${T}ffffff${T}lx_v$T" \
    "le-over${T}nopie${T}le-over${T}fail${T}0${T}lx_v${T}relocation truncated to fit: R_AARCH64_TLSLE_ADD_TPREL_HI12 against symbol \`lx_v' defined in .tbss section in" \
    "le-align64${T}nopie${T}le-align64${T}run${T}40${T}lx_v$T" "weak-over${T}nopie${T}weak-over${T}run${T}118${T}lx_w$T" \
    "weak-over-far${T}nopie${T}weak-over-far${T}fail${T}0${T}lx_w${T}relocation truncated to fit: R_AARCH64_TLSLE_ADD_TPREL_HI12 against symbol \`lx_w' defined in .tbss section in" \
    "gc-pad${T}nopie${T}gc-pad${T}fail${T}0${T}lx_v${T}relocation truncated to fit: R_AARCH64_TLSLE_ADD_TPREL_HI12 against symbol \`lx_v' defined in .tbss.v section in" \
    "gc-pad-gc${T}nopie-gc${T}gc-pad${T}run${T}10${T}lx_v$T"
  [ "$addends" = 1 ] && printf '%s\n' "le-edge-addend${T}nopie${T}le-edge-addend${T}run${T}ffffff${T}lx_v+1$T" \
    "le-over-addend${T}nopie${T}le-over-addend${T}fail${T}0${T}lx_v+1${T}relocation truncated to fit: R_AARCH64_TLSLE_ADD_TPREL_HI12 against symbol \`lx_v' defined in .tbss section in"
} > tls-cases-want.txt
printf '%s\n' "le-dso${T}nopie${T}TLS relocation R_AARCH64_TLSLE_ADD_TPREL_HI12 against undefined symbol \`lx_d'" \
  "le-dso-pie${T}pie${T}TLS relocation R_AARCH64_TLSLE_ADD_TPREL_HI12 against undefined symbol \`lx_d'" \
  "le-undef${T}nopie${T}undefined reference to \`lx_u'" > tls-negatives-want.txt
cmp -s tls-cases.txt tls-cases-want.txt || { note "tls-cases.txt is not the expected cases:"; diff tls-cases-want.txt tls-cases.txt | head -6; }
cmp -s tls-negatives.txt tls-negatives-want.txt || { note "tls-negatives.txt is not the expected negatives:"; diff tls-negatives-want.txt tls-negatives.txt | head -6; }
ldref=$(ld -v | head -1)
# ldran LOG: the trace shows exactly one linker, the expected one.
ldran() {
  local ran ver
  ran=$(awk '$1 ~ /(^|\/)ld$/ { print $1 }' "$1" | sort -u)
  ver=$(grep -E '^GNU ld' "$1" | sort -u)
  [ -n "$ran" ] && [ "$(wc -l <<< "$ran")" -eq 1 ] && [ "$ver" = "$ldref" ] &&
    { [ -z "${LXA_A64_LINK_DIR:-}" ] || [ "$(cd "$(dirname "$ran")" && pwd -P)/ld" = "$LXA_A64_LINK_DIR/ld" ]; } && return 0
  note "$1: the link ran ld '${ran:-none}' ($ver), not ${LXA_A64_LINK_DIR:+$LXA_A64_LINK_DIR/ld, }$ldref"; return 1
}
# The refused TLS links, each paired with its twin (`pair`). ld's diagnostic for a refused link
# does not depend on the link's mode, and a refused link has no output, so the mode it ran in is
# shown by a twin: the same link, its flags and inputs byte-identical, the access object differing
# only in its access sequence, local-exec's two adds replaced by initial-exec's
# `adrp x1, :gottprel:S; ldr x1, [x1, :gottprel_lo12:S]; add x0, x0, x1` (to lx_d for le-undef,
# whose symbol no access can reach). The twin must link, and its output must be the intended
# kind in the loader's view (elf_view.py: a dynamic executable for nopie, a PIE for pie). The two
# links' ld argument vectors must be equal, compared as captured, so nothing is parsed:
# ldw/ld.bfd, first on gcc's -B path, writes its argv NUL-separated to $LXA_LD_ARGV (once; a
# second run for the same file fails) and runs the ld gcc would run without it ($LXA_LD_REAL).
# The pair links with -fuse-ld=bfd, so that collect2 looks for `ld.bfd` along the -B path and
# finds the wrapper even where the toolchain's driver puts a -B directory of its own, with an
# `ld`, ahead of ours. The mode is then
# the real ld's, on the twin's real output. Each pair links in its own two directories, through
# the same relative names (x.o, -o x, -L. to a link of libtlsneg.so), so that the argv can be
# equal; tls-main.o and every other input by one absolute path.
ldreal=$(cc -print-prog-name=ld)
[ -z "${LXA_A64_LINK_DIR:-}" ] || [ "$(cd "$(dirname "$ldreal")" && pwd -P)/ld" = "$LXA_A64_LINK_DIR/ld" ] ||
  note "gcc's ld is $ldreal, not $LXA_A64_LINK_DIR/ld"
mkdir -p ldw
printf '%s\n' '#!/bin/sh' \
  '[ ! -e "$LXA_LD_ARGV" ] || { echo "ldw: $LXA_LD_ARGV exists: ld ran twice" >&2; exit 99; }' \
  'printf '"'"'%s\0'"'"' "$@" > "$LXA_LD_ARGV" || exit 98' 'exec "$LXA_LD_REAL" "$@"' > ldw/ld.bfd
chmod +x ldw/ld.bfd
# wran LOG: the trace shows exactly one linker run, ldw/ld.bfd's, and ld's version line the
# expected one.
wran() {
  local n ver
  n=$(awk -v w="$tmp/ldw/ld.bfd " 'index($0, w) == 1' "$1" | wc -l)
  ver=$(grep -E '^GNU ld' "$1" | sort -u)
  [ "$n" -eq 1 ] && [ "$ver" = "$ldref" ]
}
# pairedit SRC EDIT...: SRC with EDITs made by statement, as `as` reads it, not by its spelling
# (tests/aarch64/asm_edit.py: the twin's ie, and every control's copy of a fixture). Prints why
# to stderr and fails when an edit does not apply.
pairedit() { python3 -I "$edit" "$@"; }
# twin SRC [SYM]: the twin's source (pairedit's ie edit).
twin() { pairedit "$1" "ie${2:+=$2}"; }
# The TLS records (elf_view.py tls: every TLS section, symbol and relocation, and every symbol
# that is not local, each with every field) of each fixture object, but its access's
# relocations and lx_f's symbol: KEY RECORD, KEY the case (its
# object tls-KEY.o), the case's other input (KEY-b: tls-CASE-b.o) or the negative (tlsneg-KEY.o).
# Each object's access (lx_f: mrs, then the local-exec pair at +0x4 and +0x8, then ret) adds its
# two relocations to the case's NAME+K, its words, and lx_f's symbol, global, default, a
# function at .text's start, of its four words (tlsexp). The layouts are the cases' own: le-edge's lx_v
# at 0xffffef in a .tbss that is the whole TLS segment, so at TPREL 16 + 0xffffef = 0xffffff
# (which its run shows), and le-over's one byte on.
tlsrecs=$(cat <<'REC'
le-edge sec .tbss NOBITS 0x403 16777200 1
le-edge sym lx_pad LOCAL DEFAULT TLS .tbss 0x0 16777199
le-edge sym lx_v GLOBAL DEFAULT TLS .tbss 0xffffef 1
le-over sec .tbss NOBITS 0x403 16777201 1
le-over sym lx_pad LOCAL DEFAULT TLS .tbss 0x0 16777200
le-over sym lx_v GLOBAL DEFAULT TLS .tbss 0xfffff0 1
le-align64 sec .tdata PROGBITS 0x403 8 64
le-align64 sym lx_v GLOBAL DEFAULT TLS .tdata 0x0 8
le-align64 data .tdata +0x0 5a00000000000000
weak-over sec .tdata PROGBITS 0x403 8 8
weak-over sym lx_w WEAK DEFAULT TLS .tdata 0x0 8
weak-over-b sec .tdata PROGBITS 0x403 264 8
weak-over-b sym lx_w GLOBAL DEFAULT TLS .tdata 0x100 8
weak-over-b data .tdata +0x100 2a00000000000000
weak-over-far sec .tdata PROGBITS 0x403 8 8
weak-over-far sym lx_w WEAK DEFAULT TLS .tdata 0x0 8
weak-over-far-b sec .tbss NOBITS 0x403 16777224 8
weak-over-far-b sym lx_w GLOBAL DEFAULT TLS .tbss 0x1000000 8
gc-pad sec .tbss.pad NOBITS 0x403 16777216 1
gc-pad sec .tbss.v NOBITS 0x403 1 1
gc-pad sym lx_v GLOBAL DEFAULT TLS .tbss.v 0x0 1
le-edge-addend sec .tbss NOBITS 0x403 16777200 1
le-edge-addend sym lx_pad LOCAL DEFAULT TLS .tbss 0x0 16777198
le-edge-addend sym lx_v GLOBAL DEFAULT TLS .tbss 0xffffee 2
le-over-addend sec .tbss NOBITS 0x403 16777200 1
le-over-addend sym lx_pad LOCAL DEFAULT TLS .tbss 0x0 16777199
le-over-addend sym lx_v GLOBAL DEFAULT TLS .tbss 0xffffef 1
le-dso sym lx_d GLOBAL DEFAULT TLS UND 0x0 0
le-dso-pie sym lx_d GLOBAL DEFAULT TLS UND 0x0 0
le-dso-pie-tr sym lx_d GLOBAL DEFAULT TLS UND 0x0 0
le-dso-pie-tr sym stderr GLOBAL DEFAULT NOTYPE UND 0x0 0
le-undef sym lx_u GLOBAL DEFAULT TLS UND 0x0 0
REC
)
# tlsexp KEY [NAME+K]: KEY's expected TLS records, with its access's local-exec pair to NAME+K.
tlsexp() {
  local acc=${2:-} b k=0
  awk -v key="$1" '$1 == key { sub(/^[^ ]+ /, ""); print }' <<< "$tlsrecs"
  [ -n "$acc" ] || return 0
  b=${acc%%+*}; [ "$b" != "$acc" ] && k=${acc#*+}
  printf 'rel .text lx_f+0x4 R_AARCH64_TLSLE_ADD_TPREL_HI12 %s+%#x\nrel .text lx_f+0x8 R_AARCH64_TLSLE_ADD_TPREL_LO12_NC %s+%#x\n' "$b" "$((k))" "$b" "$((k))" |
    sed 's/+0$/+0x0/'
  echo "text .text lx_f $lxle"
  echo "sym lx_f GLOBAL DEFAULT FUNC .text 0x0 16"
}
# lx_f's words as assembled, before relocation: `mrs x0, tpidr_el0; add x0, x0, #0, lsl #12;
# add x0, x0, #0; ret` (Arm ARM: MRS TPIDR_EL0 d53bd040, ADD (immediate) with sh 1 91400000 and
# sh 0 91000000, RET d65f03c0), and its twin's, `mrs x0, tpidr_el0; adrp x1, 0;
# ldr x1, [x1, #0]; add x0, x0, x1; ret` (ADRP 90000001, LDR (immediate, unsigned offset)
# f9400021, ADD (shifted register) 8b010000).
lxle="d53bd040 91400000 91000000 d65f03c0" lxie="d53bd040 90000001 f9400021 8b010000 d65f03c0"
# twinexp [SYM]: the twin's records from its refused object's (stdin): the local-exec pair made
# initial-exec's (adrp and ldr at the same words), to SYM+0x0 if given, which is then an undefined
# global TLS name too.
twinexp() {
  sed -e 's/ R_AARCH64_TLSLE_ADD_TPREL_HI12 / R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21 /' \
    -e 's/ R_AARCH64_TLSLE_ADD_TPREL_LO12_NC / R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC /' \
    -e "s/^text \.text lx_f $lxle\$/text .text lx_f $lxie/" -e "s/^sym lx_f GLOBAL DEFAULT FUNC \.text 0x0 16\$/sym lx_f GLOBAL DEFAULT FUNC .text 0x0 20/" \
    ${1:+-e "/^rel /s/ [^ ]*\$/ $1+0x0/"}
  [ -z "${1:-}" ] || echo "sym $1 GLOBAL DEFAULT TLS UND 0x0 0"
}
# tlsobj WHO OBJ EXPECTED: OBJ's TLS records must be exactly EXPECTED's (a file). Prints the
# failure (naming WHO) and fails.
tlsobj() {
  local out
  out=$(python3 -I "$view" tlscheck "$2" "$3") || { echo "$1's TLS records: $(sed "s|^FAIL: $2: ||" <<< "$out" | tr '\n' ';')"; return 1; }
}
# pair NAME MODE SRC DIAG KEY ACC [SYM]: the refused link of SRC (its object x.o) and its
# twin's (above), with the flags pfl and the inputs after x.o pin (both arrays; pneg: flags for
# the refused link alone, a control's; ptwin: a command that rewrites the twin's source, stdin
# to stdout, a control's). Prints each failure and fails: the twin's source must be SRC's statement for
# statement, with its access alone made initial-exec (asm_edit.py --twin-of); the refused object's TLS
# records must be exactly KEY's with its access to ACC (NAME+K), and the twin's the same made
# initial-exec (to SYM, if given; twinexp); both objects must have a flagless .note.GNU-stack
# (stackchk, as asm checks every other object's); the refused link must exit nonzero with DIAG, the
# twin link must succeed with an output of MODE's kind that passes hygchk, the two argv must be
# equal.
ptwin=()
pair() {
  local n=$1 mode=$2 src=$3 diag=$4 key=$5 acc=$6 sym=${7:-} d k want s1=0 s2=0 bad=0
  local dn=$tmp/pair/$n/neg dt=$tmp/pair/$n/twin
  rm -rf "$tmp/pair/$n"; mkdir -p "$dn" "$dt"
  cp "$src" "$dn/x.s"; twin "$src" "$sym" > "$dt/x.s" 2> "$dt/twin.err" || { echo "no twin: $(head -1 "$dt/twin.err")"; return 1; }
  if [ ${#ptwin[@]} -gt 0 ]; then
    mv "$dt/x.s" "$dt/twin.s"; "${ptwin[@]}" < "$dt/twin.s" > "$dt/x.s" 2> "$dt/twin.err" || { echo "no twin: $(head -1 "$dt/twin.err")"; return 1; }
    ! cmp -s "$dt/twin.s" "$dt/x.s" || { echo "the control's rewrite of the twin changes nothing"; return 1; }
  fi
  pairedit --twin-of "$src" "$dt/x.s" ${sym:+"$sym"} 2> "$dt/twin.err" ||
    { echo "the twin is not the source with its access alone made initial-exec: $(head -1 "$dt/twin.err")"; bad=1; }
  for d in "$dn" "$dt"; do
    as --fatal-warnings "$d/x.s" -o "$d/x.o" 2> "$d/as.err" || { echo "as rejects $d/x.s: $(head -1 "$d/as.err")"; return 1; }
    ln -sf "$tmp/libtlsneg.so" "$d/libtlsneg.so"
  done
  stackchk "$dn/x.o" > "$dn/stack" || { echo "the refused object: $(cat "$dn/stack")"; bad=1; }
  stackchk "$dt/x.o" > "$dt/stack" || { echo "the twin: $(cat "$dt/stack")"; bad=1; }
  tlsexp "$key" "$acc" > "$dn/tls.exp"; twinexp "$sym" < "$dn/tls.exp" > "$dt/tls.exp"
  tlsobj "the refused object" "$dn/x.o" "$dn/tls.exp" || bad=1
  tlsobj "the twin" "$dt/x.o" "$dt/tls.exp" || bad=1
  (cd "$dn" && LXA_LD_ARGV=$dn/argv LXA_LD_REAL=$ldreal gcc -B"$tmp/ldw/" ${B[@]+"${B[@]}"} -fuse-ld=bfd -v -Wl,-v \
    -fno-use-linker-plugin ${pfl[@]+"${pfl[@]}"} ${pneg[@]+"${pneg[@]}"} -o x "$tmp/tls-main.o" x.o ${pin[@]+"${pin[@]}"}) > "$dn/ld.log" 2>&1 || s1=$?
  (cd "$dt" && LXA_LD_ARGV=$dt/argv LXA_LD_REAL=$ldreal gcc -B"$tmp/ldw/" ${B[@]+"${B[@]}"} -fuse-ld=bfd -v -Wl,-v \
    -fno-use-linker-plugin ${pfl[@]+"${pfl[@]}"} -o x "$tmp/tls-main.o" x.o ${pin[@]+"${pin[@]}"}) > "$dt/ld.log" 2>&1 || s2=$?
  for d in "$dn" "$dt"; do wran "$d/ld.log" || { echo "$d/ld.log: the link did not run ldw/ld.bfd once, of $ldref"; bad=1; }; done
  if [ $s1 -eq 0 ] || ! grep -qF -- "$diag" "$dn/ld.log"; then
    echo "the link is not refused with \"$diag\" (status $s1): $(grep -E 'error|truncated|undefined' "$dn/ld.log" | head -1)"; bad=1; fi
  if [ $s2 -ne 0 ]; then echo "the twin does not link: $(grep -E 'error|undefined|unrecognized' "$dt/ld.log" | head -1)"; bad=1
  else
    case $mode in nopie) want=exec ;; pie) want=pie ;; esac
    k=$(python3 -I "$view" kind "$dt/x")
    if [ "$k" != "$want" ]; then echo "the twin's output is $k, not $want"; bad=1
    else hygchk "$want" "$dt/x" > "$dt/hyg" || { echo "the twin's output: $(tr '\n' ' ' < "$dt/hyg")"; bad=1; }; fi
  fi
  cmp -s "$dn/argv" "$dt/argv" || { echo "the refused link's ld argv is not the twin's: $(cmp "$dn/argv" "$dt/argv" 2>&1 | head -1)"; bad=1; }
  return $bad
}
# tlsreach CASE OBJ NAME+K: in CASE's expected records (its object's, keyed OBJ, and its other
# input's), the definition of NAME the link takes (the global one, or else the weak one) holds
# the byte at NAME+K its C main reads and writes. Prints the failure and fails.
tlsreach() {
  local b=${3%%+*} k=0 z
  [ "$b" != "$3" ] && k=${3#*+}
  z=$({ tlsexp "$2"; tlsexp "$1-b"; } | awk -v n="$b" '$1 == "sym" && $2 == n && $6 != "UND" { if ($3 == "GLOBAL") g = $8; else if ($3 == "WEAK" && w == "") w = $8 }
    END { print (g != "" ? g : w) }')
  [ -n "$z" ] && [ $((k)) -lt $((z)) ] || { echo "$3 is outside $b's ${z:-no} bytes, in the expected records"; return 1; }
}
printf 'int main(void) { return 0; }\n' > tls-main.c
cc -c -fPIE -o tls-main.o tls-main.c || note "compiling tls-main.c failed"
ntls=0; ntrun=0; ntfail=0
while IFS=$'\t' read -r name link obj outcome tp sym diag; do
  ntls=$((ntls + 1)); b=tls-$name
  [ -f "tls-$obj.o" ] || asm "tls-$obj" || continue
  objs=("tls-$obj.o")
  if [ -f "$b-b.s" ]; then asm "$b-b" || continue; objs+=("$b-b.o"); fi
  gc=(); [ "$link" = nopie-gc ] && gc=(-Wl,--gc-sections)
  # Linked or refused, every input object's TLS records, exactly: the other input's here, the
  # case's own here for a run and in its pair's copy for a refusal.
  if [ -f "$b-b.o" ]; then
    tlsexp "$name-b" > "$b-b.tls.exp"
    ext=$(tlsobj "$b-b.o" "$b-b.o" "$b-b.tls.exp") || { note "tls $name: $ext"; continue; }
  fi
  if [ "$outcome" = fail ]; then
    # A refusal: through its twin.
    pfl=(-no-pie -fno-pie ${gc[@]+"${gc[@]}"}); pin=("${objs[@]:1}"); pin=(${pin[@]+"${pin[@]/#/$tmp/}"}); pneg=()
    if pair "$b" nopie "tls-$obj.s" "$diag" "$obj" "$sym" > "$b.pair"; then ntfail=$((ntfail + 1))
    else note "tls $name: $(tr '\n' ';' < "$b.pair")"; fi
    continue
  fi
  tlsexp "$obj" "$sym" > "$b.tls.exp"
  ext=$(tlsobj "tls-$obj.o" "tls-$obj.o" "$b.tls.exp") || { note "tls $name: $ext"; continue; }
  ext=$(tlsreach "$name" "$obj" "$sym") || { note "tls $name: $ext"; continue; }
  m=$b.c; [ -f "$m" ] || m=tls-main.c
  ls=0; cc -v -Wl,-v -no-pie -fno-pie ${gc[@]+"${gc[@]}"} -o "$b" "$m" "${objs[@]}" > "$b.ld" 2>&1 || ls=$?
  ldran "$b.ld" || continue
  if [ $ls -eq 0 ]; then
    hygiene exec "$b"
    got=$(disasm "$b" lx_f | awk 'NR == 1 && $0 != "mrs x0, tpidr_el0" { bad = 1 }
      NR == 2 { if ($0 !~ /^add x0, x0, #0x[0-9a-f]+, lsl #12$/) bad = 1; h = $4; sub(/^#0x/, "", h); sub(/,$/, "", h) }
      NR == 3 { if ($0 !~ /^add x0, x0, #0x[0-9a-f]+$/) bad = 1; l = $4; sub(/^#0x/, "", l) }
      NR == 4 && $0 != "ret" { bad = 1 }
      END { if (!bad && NR == 4) print h, l }')
    read -r h l <<< "$got"
    if [[ ${h:-} =~ ^[0-9a-f]+$ && ${l:-} =~ ^[0-9a-f]+$ ]] && [ $((0x$h * 4096 + 0x$l)) -eq $((0x$tp)) ]; then :
    else note "tls $name: the linked lx_f is not local-exec at TPREL 0x$tp: $(disasm "$b" lx_f | tr '\n' ';')"; fi
    run "./$b" && { grep -qx "lx-tls ok" run.out && ntrun=$((ntrun + 1)) || note "tls $name: the run did not print lx-tls ok"; }
    # gc-pad-gc's TLS segment must be .tbss.v's one byte alone: .tbss.pad collected, not kept
    # after it (where the access's TPREL and the run would be the same).
    if [ "$name" = gc-pad-gc ]; then
      seg=$(readelf -lW "$b" | awk '$1 == "TLS" { n++; print $5, $6 } END { if (n != 1) print "segments", n }')
      read -r fs ms <<< "$seg"
      [[ $fs =~ ^0x[0-9a-f]+$ && $ms =~ ^0x[0-9a-f]+$ ]] && [ $((fs)) -eq 0 ] && [ $((ms)) -eq 1 ] ||
        note "tls $name: its PT_TLS p_filesz and p_memsz are not 0 and 1 (.tbss.v alone): $(tr '\n' ' ' <<< "$seg")"
    fi
  else note "tls $name: ld refuses it: $(grep -E 'error|truncated|undefined' "$b.ld" | head -2 | tr '\n' ' ')"; fi
done < tls-cases-want.txt
# The TLS records' controls, each a copy of a fixture's source with N lines changed, whose records
# must then differ from its key's exactly by the missing and extra records listed:
# - le-edge-addend (lx_v+1 of a two-byte lx_v) with `.size lx_v, 1`; with lx_v's storage one
#   byte short (`.zero 1`, its .size still 2); and with its low relocation to lx_v+4097 (LO12_NC
#   masks the 0x1000: the linked words would be the same);
# - weak-over's weak lx_w (eight bytes of .tdata, which the strong lx_w the link takes would
#   mask) declared nine bytes, and without its .size (st_size 0);
# - the refused le-over with `.size lx_v, 2`, one byte reserved, and without its .size;
#   weak-over-far without its weak definition (its label renamed: lx_w is then an undefined weak
#   name); le-over-addend with its low relocation to lx_v-1, and with its padding one byte longer
#   (lx_v at 0xfffff0: the overflow would then not be the addend's);
# - le-undef's access, both adds, moved after the ret (in lx_f still, at other words);
# - le-over-addend's mrs writing x1 (the access would then add to its caller's x0, ld's
#   diagnostic the same): lx_f's first word;
# - le-edge with an R_AARCH64_ABS32 at lx_f's ret (which the link would overwrite, the words
#   before relocation the same): the relocation, inside a recorded function, and its symbol;
# - le-over with an R_AARCH64_ABS64 starting four bytes before lx_f (its eight bytes overwrite
#   lx_f's mrs): the relocation, which meets lx_f, its symbol, and its crossing lx_f's bounds;
# - le-align64's lx_v initialised 0x5a0000000000005a (C reads only its first byte), and the
#   weak-over weak lx_w's initialiser 1 for 0 (the strong lx_w masks it): .tdata's bytes.
# The rows whose AWK is @EDIT;EDIT... are pairedit's edits, by statement (N unused).
# - gc-pad's .tbss.v made SHF_GNU_RETAIN ("awTR"), which --gc-sections then keeps whether
#   referenced or not: the section's flags;
# - le-edge's lx_f exported weak (its .globl made .weak): lx_f's symbol;
# - weak-over's lx_w initialised with the address of a local .bss object (an R_AARCH64_ABS64 in
#   .rela.tdata, which the strong lx_w would mask): the relocation, and its section symbol.
while IFS='|' read -r c src key acc nl prog want; do
  [ "$addends" = 1 ] || [ "${key%-addend}" = "$key" ] || continue
  if [ "${prog#@}" != "$prog" ]; then  # @EDIT;EDIT...: pairedit's edits, by statement
    IFS=';' read -r -a ed <<< "${prog#@}"
    pairedit "$src" "${ed[@]}" > "tlsctl-$c.s" 2> "tlsctl-$c.err" || { note "the TLS records control $c: $(head -1 "tlsctl-$c.err")"; continue; }
    ! cmp -s "$src" "tlsctl-$c.s" || { note "the TLS records control $c changes nothing"; continue; }
  else
    awk "$prog"' END { exit n != '"$nl"' }' "$src" > "tlsctl-$c.s" || { note "the TLS records control $c changes no $nl lines"; continue; }
  fi
  asm "tlsctl-$c" || continue
  tlsexp "$key" "$acc" > "tlsctl-$c.exp"
  s=0; python3 -I "$view" tlscheck "tlsctl-$c.o" "tlsctl-$c.exp" > "tlsctl-$c.out" || s=$?
  if [ $s -ne 1 ] || [ "$(sed "s|^FAIL: tlsctl-$c.o: ||" "tlsctl-$c.out" | sort)" != "$(tr ';' '\n' <<< "$want" | sort)" ]; then
    note "the TLS records control $c does not fail with exactly its records (status $s): $(tr '\n' ';' < "tlsctl-$c.out")"; fi
done <<'CTL'
size|tls-le-edge-addend.s|le-edge-addend|lx_v+1|1|{ if ($0 ~ /^[ \t]*\.size[ \t]+lx_v[ \t]*,/) { $0 = "\t.size lx_v, 1"; n++ } print }|missing sym lx_v GLOBAL DEFAULT TLS .tbss 0xffffee 2;extra sym lx_v GLOBAL DEFAULT TLS .tbss 0xffffee 1
back|tls-le-edge-addend.s|le-edge-addend|lx_v+1|-|@init=lx_v=.zero 1|missing sec .tbss NOBITS 0x403 16777200 1;extra sec .tbss NOBITS 0x403 16777199 1;extra err the TLS symbol lx_v (value 0xffffee, size 2) is outside its section's 16777199 bytes
lo4097|tls-le-edge-addend.s|le-edge-addend|lx_v+1|-|@lo=lx_v+4097|missing rel .text lx_f+0x8 R_AARCH64_TLSLE_ADD_TPREL_LO12_NC lx_v+0x1;extra rel .text lx_f+0x8 R_AARCH64_TLSLE_ADD_TPREL_LO12_NC lx_v+0x1001
weak|tls-weak-over.s|weak-over|lx_w|1|{ if ($0 ~ /^[ \t]*\.size[ \t]+lx_w[ \t]*,/) { $0 = "\t.size lx_w, 9"; n++ } print }|missing sym lx_w WEAK DEFAULT TLS .tdata 0x0 8;extra sym lx_w WEAK DEFAULT TLS .tdata 0x0 9;extra err the TLS symbol lx_w (value 0x0, size 9) is outside its section's 8 bytes
wnosize|tls-weak-over.s|weak-over|lx_w|1|{ if ($0 ~ /^[ \t]*\.size[ \t]+lx_w[ \t]*,/) { n++; next } print }|missing sym lx_w WEAK DEFAULT TLS .tdata 0x0 8;extra sym lx_w WEAK DEFAULT TLS .tdata 0x0 0
over|tls-le-over.s|le-over|lx_v|1|{ if ($0 ~ /^[ \t]*\.size[ \t]+lx_v[ \t]*,/) { $0 = "\t.size lx_v, 2"; n++ } print }|missing sym lx_v GLOBAL DEFAULT TLS .tbss 0xfffff0 1;extra sym lx_v GLOBAL DEFAULT TLS .tbss 0xfffff0 2;extra err the TLS symbol lx_v (value 0xfffff0, size 2) is outside its section's 16777201 bytes
nosize|tls-le-over.s|le-over|lx_v|1|{ if ($0 ~ /^[ \t]*\.size[ \t]+lx_v[ \t]*,/) { n++; next } print }|missing sym lx_v GLOBAL DEFAULT TLS .tbss 0xfffff0 1;extra sym lx_v GLOBAL DEFAULT TLS .tbss 0xfffff0 0
wgone|tls-weak-over-far.s|weak-over-far|lx_w|-|@label=lx_w=.Lgone|missing sym lx_w WEAK DEFAULT TLS .tdata 0x0 8;extra sym lx_w WEAK DEFAULT TLS UND 0x0 8
lom1|tls-le-over-addend.s|le-over-addend|lx_v+1|-|@lo=lx_v-1|missing rel .text lx_f+0x8 R_AARCH64_TLSLE_ADD_TPREL_LO12_NC lx_v+0x1;extra rel .text lx_f+0x8 R_AARCH64_TLSLE_ADD_TPREL_LO12_NC lx_v-0x1
shift|tls-le-over-addend.s|le-over-addend|lx_v+1|-|@init=lx_pad=.zero 16777200|missing sec .tbss NOBITS 0x403 16777200 1;extra sec .tbss NOBITS 0x403 16777201 1;missing sym lx_v GLOBAL DEFAULT TLS .tbss 0xffffef 1;extra sym lx_v GLOBAL DEFAULT TLS .tbss 0xfffff0 1
moved|tlsneg-le-undef.s|le-undef|lx_u|-|@moved|missing rel .text lx_f+0x4 R_AARCH64_TLSLE_ADD_TPREL_HI12 lx_u+0x0;missing rel .text lx_f+0x8 R_AARCH64_TLSLE_ADD_TPREL_LO12_NC lx_u+0x0;extra rel .text lx_f+0x8 R_AARCH64_TLSLE_ADD_TPREL_HI12 lx_u+0x0;extra rel .text lx_f+0xc R_AARCH64_TLSLE_ADD_TPREL_LO12_NC lx_u+0x0;missing text .text lx_f d53bd040 91400000 91000000 d65f03c0;extra text .text lx_f d53bd040 d65f03c0 91400000 91000000
mrs|tls-le-over-addend.s|le-over-addend|lx_v+1|-|@mrs=x1|missing text .text lx_f d53bd040 91400000 91000000 d65f03c0;extra text .text lx_f d53bd041 91400000 91000000 d65f03c0
abs32|tls-le-edge.s|le-edge|lx_v|-|@ret=.reloc ., R_AARCH64_ABS32, lx_x|extra rel .text lx_f+0xc R_AARCH64_ABS32 lx_x+0x0;extra sym lx_x GLOBAL DEFAULT NOTYPE UND 0x0 0
cross|tls-le-over.s|le-over|lx_v|-|@before=lx_f=.reloc ., R_AARCH64_ABS64, lx_x;before=lx_f=.word 0|extra rel .text +0x0 R_AARCH64_ABS64 lx_x+0x0;extra sym lx_x GLOBAL DEFAULT NOTYPE UND 0x0 0;missing sym lx_f GLOBAL DEFAULT FUNC .text 0x0 16;extra sym lx_f GLOBAL DEFAULT FUNC .text 0x4 16;extra err the relocation ABS64 at .text+0x0 (8 bytes) crosses the function lx_f's bounds [0x4, 0x14)
init|tls-le-align64.s|le-align64|lx_v|-|@init=lx_v=.xword 0x5a0000000000005a|missing data .tdata +0x0 5a00000000000000;extra data .tdata +0x0 5a0000000000005a
winit|tls-weak-over.s|weak-over|lx_w|-|@init=lx_w=.xword 1|extra data .tdata +0x0 0100000000000000
flag|tls-gc-pad.s|gc-pad|lx_v|1|{ if ($0 ~ /^[ \t]*\.section[ \t]+\.tbss\.v[ \t]*,/) { $0 = "\t.section .tbss.v,\"awTR\",@nobits"; n++ } print }|missing sec .tbss.v NOBITS 0x403 1 1;extra sec .tbss.v NOBITS 0x200403 1 1
weakf|tls-le-edge.s|le-edge|lx_v|1|{ if ($0 ~ /^[ \t]*\.globl[ \t]+lx_f[ \t]*$/) { $0 = "\t.weak lx_f"; n++ } print }|missing sym lx_f GLOBAL DEFAULT FUNC .text 0x0 16;extra sym lx_f WEAK DEFAULT FUNC .text 0x0 16
tdrel|tls-weak-over.s|weak-over|lx_w|-|@init=lx_w=.xword .Llx_b;append=.bss;append=.Llx_b: .zero 8|extra rel .tdata +0x0 R_AARCH64_ABS64 [.bss]+0x0;extra sym [.bss] LOCAL DEFAULT SECTION .bss 0x0 0
CTL
# le-over-addend's refusal is its addend's: its records are le-edge's, which links and runs at
# TPREL 0xffffff, but for the access's addend (+1 for +0).
if [ "$addends" = 1 ] && [ "$(tlsexp le-over-addend lx_v+1 | sed 's/+0x1$/+0x0/')" != "$(tlsexp le-edge lx_v)" ]; then
  note "le-over-addend's expected records are not le-edge's with the addend 1 for 0"; fi
wr=$(awk -F'\t' '$4 == "run"' tls-cases-want.txt | wc -l); wf=$(awk -F'\t' '$4 == "fail"' tls-cases-want.txt | wc -l)
[ "$ntrun" -eq "$wr" ] && [ "$ntfail" -eq "$wf" ] ||
  note "TLS cases: $ntrun of $wr linked and ran, $ntfail of $wf refused with their diagnostics and twins"
# The TLS negatives (tls-negatives.txt: NAME, MODE, DIAG), against libtlsneg.so.
ntneg=0; ntnegok=0; ntnegctl=0
if cc -shared -fPIC -o libtlsneg.so libtlsneg.c 2> tlsneg.ld; then hygiene shared libtlsneg.so
else note "building libtlsneg.so failed"; head -3 tlsneg.ld; fi
# The provider of the le-dso cases defines lx_d, as TLS, so that their refusal is local-exec's to
# a library's symbol, not le-undef's: its dynamic symbol table has exactly one defined global TLS
# lx_d, and an initial-exec access to it links against it, -no-pie and -pie, and runs, reading 3.
nd=$(readelf --dyn-syms -W libtlsneg.so | awk '$1 ~ /^[0-9]+:$/ && $4 == "TLS" && $5 == "GLOBAL" && $7 != "UND" { n = $8; sub(/@.*/, "", n); if (n == "lx_d") c++ } END { print c + 0 }')
[ "$nd" -eq 1 ] || note "libtlsneg.so's dynamic symbols have $nd defined global TLS lx_d, not 1"
printf '%s\n' '	.text' '	.globl	lx_ie_d' '	.type	lx_ie_d, %function' 'lx_ie_d:' \
  '	adrp	x0, :gottprel:lx_d' '	ldr	x0, [x0, :gottprel_lo12:lx_d]' '	mrs	x1, tpidr_el0' \
  '	ldr	x0, [x1, x0]' '	ret' '	.section	.note.GNU-stack,"",@progbits' > tlsneg-ie.s
printf 'long lx_ie_d(void);\nint main(void) { return lx_ie_d() == 3 ? 0 : 1; }\n' > tlsneg-ie.c
# modefl MODE: the negatives' link flags for MODE, into fl.
modefl() { case $1 in nopie) fl=(-no-pie -fno-pie) ;; pie) fl=(-pie -fPIE) ;; *) return 1 ;; esac; }
for m in nopie pie; do
  modefl "$m"; o=tlsneg-ie-$m
  if cc "${fl[@]}" -o "$o" tlsneg-ie.c tlsneg-ie.s -L. -Wl,--no-as-needed -ltlsneg -Wl,-rpath,"$tmp" 2> "$o.ld"; then
    case $m in nopie) hygiene exec "$o" ;; pie) hygiene pie "$o" ;; esac
    run "./$o" || note "initial-exec to libtlsneg.so's lx_d does not read 3 ($m)"
  else note "initial-exec to libtlsneg.so's lx_d does not link ($m): $(grep -E 'error|undefined' "$o.ld" | head -1)"; fi
done
# Each negative links with `-y SYM` (SYM the symbol its diagnostic names), and the trace must
# show the definitions the case means: libtlsneg.so's, by its path, when the library defines SYM
# (le-dso: ld's diagnostic is the same without the library, so only the trace shows that the
# library was in the link), and none otherwise (le-undef). defs LOG SYM: the files the trace
# shows defining SYM (after any prefix: a wrapped ld names its loader there, not `ld`). Each is
# a pair with its twin (above), which shows the mode it was linked in.
defs() { sed -n "s/^.*: \([^ :]*\): definition of $2\$/\1/p" "$1" | sort -u | tr '\n' ' '; }
libdefs() { readelf --dyn-syms -W libtlsneg.so | awk -v s="$1" '$1 ~ /^[0-9]+:$/ && $7 != "UND" { n = $8; sub(/@.*/, "", n); if (n == s) { print "./libtlsneg.so "; exit } }'; }
while IFS=$'\t' read -r name mode diag; do
  ntneg=$((ntneg + 1)); b=tlsneg-$name
  modefl "$mode" || { note "tls negative $name: unknown mode $mode"; continue; }
  sym=$(sed -n "s/.*\`\([^']*\)'.*/\1/p" <<< "$diag")
  tsym=""; [ "$name" = le-undef ] && tsym=lx_d
  pfl=(-Wl,-y,"$sym" "${fl[@]}"); pin=(-L. -ltlsneg -Wl,-rpath,"$tmp"); pneg=()
  if ! pair "$b" "$mode" "$b.s" "$diag" "$name" "$sym" "$tsym" > "$b.pair"; then
    note "tls negative $name: $(tr '\n' ';' < "$b.pair")"; continue; fi
  want=$(libdefs "$sym"); got=$(defs "$tmp/pair/$b/neg/ld.log" "$sym")
  if [ "$got" = "$want" ]; then ntnegok=$((ntnegok + 1))
  else note "tls negative $name: the link's definitions of $sym are '$got', expected '$want'"; fi
  # The control, on le-dso after its twin above: the same link without -ltlsneg gives ld's same
  # diagnostic, and must fail the definitions' check.
  if [ "$name" = le-dso ]; then
    ls=0; cc -v -Wl,-v -Wl,-y,"$sym" "${fl[@]}" -o "$b-nolib" tls-main.o "$tmp/pair/$b/neg/x.o" -Wl,-rpath,"$tmp" > "$b-nolib.ld" 2>&1 || ls=$?
    if ldran "$b-nolib.ld" && [ $ls -ne 0 ] && grep -qF -- "$diag" "$b-nolib.ld" && [ "$(defs "$b-nolib.ld" "$sym")" != "$want" ]; then ntnegctl=1
    else note "tls negative le-dso without -ltlsneg: not refused with \"$diag\" and no definition of $sym (status $ls, definitions '$(defs "$b-nolib.ld" "$sym")')"; fi
  fi
done < tls-negatives-want.txt
[ "$ntnegctl" -eq 1 ] || note "the le-dso control (without -ltlsneg) did not run"
[ "$ntnegok" -eq "$(wc -l < tls-negatives-want.txt)" ] ||
  note "$ntnegok of the $(wc -l < tls-negatives-want.txt) TLS negatives refused by ld with their diagnostics, twins and definitions"
# The pairs' controls, on le-dso-pie (pie) and le-dso (nopie), each after its pristine pair has
# passed above. Flags after the mode's that make ld link another kind must each be caught by
# the twin's kind (-pie then --no-pie: an executable; -pie then -G: a shared library, black box,
# 2.42, 2.45.1, 2.46, `ld -pie x.o -G` alone, `-G y.o` and `-G +8` (objects, which it links)
# giving one, while `-G 8`, `-G8` and `-G 0x10` leave a PIE and `-G 8.o` is `invalid number`;
# -pie then --unique, whose argument is optional, then --no-pie: an executable). An rpath with
# ` -pie ` inside it must not change the verdict, the nopie pair passing. A flag given to the
# refused link alone (--no-pie) must fail the argv comparison, and only it. The pair with GCC's
# `#` before both operands, and respelled, must pass; without its
# .note.GNU-stack it must fail at both objects' stack notes; and with only the low relocation to
# lx_d+8 must fail at the refused object's relocations.
npctl=0
modefl pie
while IFS='|' read -r n extra negx want; do
  read -r -a xe <<< "$extra"
  pfl=(-Wl,-y,lx_d "${fl[@]}" ${xe[@]+"${xe[@]}"}); pin=(-L. -ltlsneg -Wl,-rpath,"$tmp"); pneg=()
  [ -z "$negx" ] || pneg=("$negx")
  s=0; pair "pctl-$n" pie tlsneg-le-dso-pie.s "TLS relocation R_AARCH64_TLSLE_ADD_TPREL_HI12 against undefined symbol \`lx_d'" le-dso-pie lx_d > "pctl-$n.out" || s=$?
  if [ $s -ne 0 ] && grep -qF -- "$want" "pctl-$n.out"; then npctl=$((npctl + 1))
  else note "the pair control $n (pie, then '$extra${negx:+, and $negx for the refused link}') is not caught by \"$want\": $(tr '\n' ';' < "pctl-$n.out")"; fi
done <<'CTL'
no-pie|-Wl,--no-pie||the twin's output is exec, not pie
G|-Wl,-G||the twin's output is shared, not pie
unique|-Wl,--unique -Wl,--no-pie||the twin's output is exec, not pie
argv||-Wl,--no-pie|the refused link's ld argv is not the twin's
CTL
[ "$(grep -c . "pctl-argv.out")" -eq 1 ] || note "the argv pair control fails more than its argv comparison: $(tr '\n' ';' < pctl-argv.out)"
modefl nopie
pfl=(-Wl,-y,lx_d "${fl[@]}" "-Wl,-rpath,$tmp/one -pie two"); pin=(-L. -ltlsneg -Wl,-rpath,"$tmp"); pneg=()
if pair pctl-rpath nopie tlsneg-le-dso.s "TLS relocation R_AARCH64_TLSLE_ADD_TPREL_HI12 against undefined symbol \`lx_d'" le-dso lx_d > pctl-rpath.out; then npctl=$((npctl + 1))
else note "the pair control with an rpath holding ' -pie ' fails: $(tr '\n' ';' < pctl-rpath.out)"; fi
# Each of these copies of le-dso's (or le-dso-pie's) source is made by pairedit, by statement,
# not by spelling. pctlsrc NAME SRC EDIT...: the copy NAME.s, which must differ from SRC.
pctlsrc() {
  local n=$1 src=$2; shift 2
  pairedit "$src" "$@" > "$n.s" 2> "$n.err" || { note "the pair control $n: $(head -1 "$n.err")"; return 1; }
  ! cmp -s "$src" "$n.s" || { note "the pair control $n changes nothing"; return 1; }
}
DIAG="TLS relocation R_AARCH64_TLSLE_ADD_TPREL_HI12 against undefined symbol \`lx_d'"
# The same pair spelled with GCC's optional `#` before both operands and the shift, respelled
# as `as` reads alike (a tab, blanks around a comma or none, `lsl 12`, mnemonic and operator in
# capitals), and with the high add's shift left to `as` (no `lsl`) must each pass.
pfl=(-Wl,-y,lx_d "${fl[@]}"); pin=(-L. -ltlsneg -Wl,-rpath,"$tmp"); pneg=()
for f in hash odd noshift; do
  pctlsrc "tlsneg-le-dso-$f" tlsneg-le-dso.s "form=$f" || continue
  if pair "pctl-$f" nopie "tlsneg-le-dso-$f.s" "$DIAG" le-dso lx_d > "pctl-$f.out"; then npctl=$((npctl + 1))
  else note "the pair control spelled $f fails: $(tr '\n' ';' < "pctl-$f.out")"; fi
done
# With lx_d's declarations (again) after its first use, between the two adds (where the
# printer's declsAtUse writes them: they emit nothing), it must pass too.
if pctlsrc tlsneg-le-dso-decls tlsneg-le-dso.s \
    "after=add x0, x0, :tprel_hi12:lx_d, lsl #12=.globl lx_d" "after=add x0, x0, :tprel_hi12:lx_d, lsl #12=.type lx_d, @tls_object"; then
  if pair pctl-decls nopie tlsneg-le-dso-decls.s "$DIAG" le-dso lx_d > pctl-decls.out; then npctl=$((npctl + 1))
  else note "the pair control with lx_d's declarations between the adds fails: $(tr '\n' ';' < pctl-decls.out)"; fi
fi
# With debug-line and call-frame notes between the adds (`.loc` after a `.file`, inside a
# `.cfi_startproc`; they write only their own sections), and a string in .rodata spelling a
# tprel operand, a `;` and a `//` (data, no relocation, no statement break or comment), it must
# pass too.
HI="add x0, x0, :tprel_hi12:lx_d, lsl #12"
if pctlsrc tlsneg-le-dso-notes tlsneg-le-dso.s 'before=lx_f=.file 1 "lx.c"' "after=$HI=.cfi_startproc" \
    "after=$HI=.loc 1 2 0" "ret=.cfi_endproc" "append=.section .rodata" 'append=.ascii ":tprel_hi12:lx_d; //source"'; then
  if pair pctl-notes nopie tlsneg-le-dso-notes.s "$DIAG" le-dso lx_d > pctl-notes.out; then npctl=$((npctl + 1))
  else note "the pair control with notes between the adds and a tprel string fails: $(tr '\n' ';' < pctl-notes.out)"; fi
fi
# And its twin, with the `.loc` or the string dropped, or the string's text after its `//`
# changed (none in any TLS record, nor checked in the linked output), must fail at the twin's
# statements, and only there. The string's rewrite is sed's, by its text, not the reader's.
for d in loc string slash; do
  [ -f tlsneg-le-dso-notes.s ] || break
  case $d in
    loc) ptwin=(python3 -I "$edit" /dev/stdin "drop=.loc 1 2 0") ;;
    string) ptwin=(python3 -I "$edit" /dev/stdin 'drop=.ascii ":tprel_hi12:lx_d; //source"') ;;
    slash) ptwin=(sed 's|; //source"|; //broken"|') ;;
  esac
  s=0; pair pctl-lost nopie tlsneg-le-dso-notes.s "$DIAG" le-dso lx_d > pctl-lost.out || s=$?; ptwin=()
  if [ $s -ne 0 ] && [ "$(grep -c . pctl-lost.out)" -eq 1 ] && grep -qF "the twin is not the source with its access alone made initial-exec: " pctl-lost.out
  then npctl=$((npctl + 1))
  else note "the pair control whose twin loses its $d is not caught at the twin's statements alone: $(tr '\n' ';' < pctl-lost.out)"; fi
done
# Without its .note.GNU-stack, both objects of the pair must fail their stack note.
grep -v '^[[:space:]]*\.section[[:space:]]*\.note\.GNU-stack,' tlsneg-le-dso.s > tlsneg-le-dso-nonote.s
s=0; pair pctl-nonote nopie tlsneg-le-dso-nonote.s "$DIAG" le-dso lx_d > pctl-nonote.out || s=$?
if cmp -s tlsneg-le-dso.s tlsneg-le-dso-nonote.s; then note "the stack-note pair control changes nothing"
elif [ $s -ne 0 ] && grep -qE "^the refused object: .*/neg/x\.o: 0 \.note\.GNU-stack sections" pctl-nonote.out &&
  grep -qE "^the twin: .*/twin/x\.o: 0 \.note\.GNU-stack sections" pctl-nonote.out; then npctl=$((npctl + 1))
else note "the pair control without .note.GNU-stack is not caught at both objects' stack notes: $(tr '\n' ';' < pctl-nonote.out)"; fi
# With only its low relocation to lx_d+8 (ld's diagnostic, from the high one, unchanged), and
# to lx_d-8 (readelf: `lx_d - 8`, by its sign), it must fail at the refused object's relocations.
for t in +8 -8; do
  pctlsrc "tlsneg-le-dso-lo$t" tlsneg-le-dso.s "lo=lx_d$t" || continue
  s=0; pair "pctl-lo$t" nopie "tlsneg-le-dso-lo$t.s" "$DIAG" le-dso lx_d > "pctl-lo$t.out" || s=$?
  if [ $s -ne 0 ] && grep -qF "the refused object's TLS records: missing rel .text lx_f+0x8 R_AARCH64_TLSLE_ADD_TPREL_LO12_NC lx_d+0x0;extra rel .text lx_f+0x8 R_AARCH64_TLSLE_ADD_TPREL_LO12_NC lx_d${t:0:1}0x8;" "pctl-lo$t.out"; then npctl=$((npctl + 1))
  else note "the pair control with the low relocation to lx_d$t is not caught at the refused object's relocations: $(tr '\n' ';' < "pctl-lo$t.out")"; fi
done
# And le-dso-pie's with a word naming libc's stderr in its .text, after its function (ld's
# diagnostic unchanged, its TLS records too but for the undefined stderr, which le-dso-pie-tr's
# expect; the twin links, with a text relocation), it must fail at the twin's hygiene, for its
# TEXTREL.
modefl pie; pfl=(-Wl,-y,lx_d "${fl[@]}"); pin=(-L. -ltlsneg -Wl,-rpath,"$tmp"); pneg=()
if pctlsrc tlsneg-le-dso-pie-tr tlsneg-le-dso-pie.s "end=.xword stderr"; then
  s=0; pair pctl-textrel pie tlsneg-le-dso-pie-tr.s "$DIAG" le-dso-pie-tr lx_d > pctl-textrel.out || s=$?
  if [ $s -ne 0 ] && [ "$(grep -c . pctl-textrel.out)" -eq 1 ] && grep -qE "^the twin's output: .*: has TEXTREL" pctl-textrel.out; then npctl=$((npctl + 1))
  else note "the pair control with a text relocation is not caught at the twin's hygiene alone: $(tr '\n' ';' < pctl-textrel.out)"; fi
fi
modefl nopie
[ "$npctl" -eq 17 ] || note "$npctl of the 17 pair controls passed"

# References from a non-allocated section (issue #154; nonalloc-cases.txt: NAME, MODE, OUTCOME):
# each linked alone (with libtlsneg.so, which defines lx_d, kept with --no-as-needed so that every
# executable is dynamic: Ubuntu's gcc passes --as-needed, which drops the library when nothing
# refers to it, and then a -no-pie link is a static image; MODE nopie-def and pie-def also with
# na-def.o, a regular object defining lx_w): "link", "link-refused" (links, though the checker
# refuses it: a conservative refusal), or a failure with the listed ld diagnostic. The oracle
# binary checked that the checker accepts exactly the "link" cases.
nna=0
asm na-def || note "na-def.s does not assemble"
while IFS=$'\t' read -r name mode want; do
  nna=$((nna + 1)); b=na-$name
  asm "$b" || continue
  def=(); case $mode in *-def) def=(na-def.o); mode=${mode%-def} ;; esac
  case $mode in
    nopie) out=$b; k=exec; cmd=(cc -no-pie -nostartfiles -Wl,-z,text -Wl,-e,lx_f -o "$b" "$b.o" "${def[@]}" -L. -Wl,--no-as-needed -ltlsneg) ;;
    pie) out=$b; k=pie; cmd=(cc -pie -nostartfiles -Wl,-z,text -Wl,-e,lx_f -o "$b" "$b.o" "${def[@]}" -L. -Wl,--no-as-needed -ltlsneg) ;;
    shared) out=$b.so; k=shared; cmd=(cc -shared -Wl,-z,text -o "$b.so" "$b.o") ;;
    *) note "nonalloc case $name: unknown link mode $mode"; continue ;;
  esac
  if "${cmd[@]}" 2> "$b.ld"; then
    case $want in
      link|link-refused) hygiene $k "$out" ;;
      *) note "nonalloc case $name links, but ld must report \"$want\"" ;;
    esac
  elif [ "$want" = link ] || [ "$want" = link-refused ]; then note "nonalloc case $name does not link: $(grep -v collect2 "$b.ld" | head -1)"
  else grep -qF -- "$want" "$b.ld" || note "nonalloc case $name: ld did not report \"$want\": $(grep -v collect2 "$b.ld" | head -1)"; fi
done < nonalloc-cases.txt
[ "$nna" -eq 18 ] || note "expected 18 nonalloc cases, found $nna"

if [ $fail -eq 0 ]; then
  echo "a64-link-oracle: ok ($nna non-allocated-section cases; $(ld --version | head -1); nonpic, pie, pic samples linked and run, also with strong replacements of the weak definitions; nonpic and pie against a provider library, no copy relocations; $nneg negatives refused by ld; $nfact ld facts; copy sample with $ncopy copy relocations, $ncc copy cases; canonical-PLT sample with $nplt canonical entries against typed and untyped providers, $npc plt cases; $nw linked data words; $nven veneers; $nfar far cases; $ntls TLS cases ($ntrun linked and run, $ntfail refused, addend cases $([ "$addends" = 1 ] && echo on || echo off)), $ntneg TLS negatives refused by ld, each refusal with its twin, 17 pair controls; ELF hygiene of $nobj objects and $nout outputs)"
fi
exit $fail
