#!/usr/bin/env bash
# The link oracle: assembles, links and runs the code-model samples (see tests/LinkOracle.lean).
#   tests/link-oracle.sh
# Needs `gcc` (with `as` and `ld`) and `readelf`.
set -uo pipefail
cd "$(dirname "$0")/.."
lake build link-oracle >/dev/null || { echo "link-oracle: build failed"; exit 2; }
. tests/elf/lib.sh
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/link-oracle "$tmp" || exit 1
fail=0
note() { echo "FAIL: $*"; fail=1; }

asm() { lxa_as "$1.s" "$1.o" 2> "$1.err" || { note "as rejects $1.s"; head -5 "$1.err"; return 1; }; }

# No dynamic relocations against read-only segments.
notextrel() {
  if readelf -dW "$1" | grep -q TEXTREL; then note "$1 has TEXTREL"; fi
}

run() {
  if ! "$@" > "$tmp/run.out" 2>&1; then note "running $* failed:"; head -20 "$tmp/run.out"; fi
}

cd "$tmp"
# Non-PIC: a position-dependent executable.
if asm nonpic && gcc -no-pie -fno-pie -o nonpic nonpic-harness.c nonpic.o 2> nonpic.ld; then
  run ./nonpic
else note "linking nonpic failed"; head -5 nonpic.ld; fi
# PIE.
if asm pie && gcc -pie -fPIE -Wl,-z,text -o pie pie-harness.c pie.o 2> pie.ld; then
  notextrel pie; run ./pie
else note "linking pie failed"; head -5 pie.ld; fi
# The executables again, with their imports from a provider library: no copy relocations, and
# the imports stay dynamic.
dynamic() {
  local r; r=$(readelf -rW "$1")
  if grep -q R_X86_64_COPY <<< "$r"; then note "$1 has copy relocations"; fi
  for s in lx_ext_data lx_ext_fn lx_comm; do
    grep -Eq "R_X86_64_(GLOB_DAT|64) .* $s \+" <<< "$r" || note "$1: no dynamic relocation for $s"
  done
  grep -Eq "R_X86_64_TPOFF64 .* lx_tls_ext \+" <<< "$r" || note "$1: no R_X86_64_TPOFF64 for lx_tls_ext"
}
if gcc -shared -fPIC -o libprov.so provider.c 2> prov.ld; then
  for m in nonpic pie; do
    if [ "$m" = nonpic ]; then fl=(-no-pie); else fl=(-pie); fi
    if gcc "${fl[@]}" -fPIC -Wl,-z,text -o "$m-dso" "$m-dso-harness.c" "$m.o" -L. -lprov \
        -Wl,-rpath,"$tmp" 2> "$m-dso.ld"; then
      dynamic "$m-dso"; run "./$m-dso"
    else note "linking $m-dso failed"; head -5 "$m-dso.ld"; fi
  done
else note "building libprov.so failed"; head -5 prov.ld; fi
# Copy relocations (nonPic): the sample refers directly to libc's stdout and stderr, to
# libcopy.so's lx_copy_obj and to a common symbol libcopy.so also defines. The harness is -fPIC,
# so the copies are the sample's.
ncopy=0
if gcc -shared -fPIC -o libcopy.so libcopy.c 2> copylib.ld && asm copy &&
    gcc -no-pie -fPIC -Wl,-z,text -o copy copy-harness.c copy.o -L. -lcopy -Wl,-rpath,"$tmp" \
      2> copy.ld; then
  notextrel copy
  r=$(readelf -rW copy)
  for s in stdout stderr lx_copy_obj lx_copy_comm; do
    if grep -Eq "R_X86_64_COPY +[0-9a-f]+ +$s(@[^ ]*)? \+" <<< "$r"; then ncopy=$((ncopy + 1))
    else note "copy: no R_X86_64_COPY for $s"; fi
  done
  if ./copy > copy.out 2>&1; then
    { grep -qx "lx-copy: stdout ok" copy.out && grep -qx "lx-copy: stderr ok" copy.out; } ||
      { note "copy: the streams loaded by the sample did not print"; head -5 copy.out; }
  else note "running copy failed:"; head -20 copy.out; fi
else note "linking copy failed"; head -5 copylib.ld copy.ld 2>/dev/null; fi
# wordck EXE SPEC SYM TARGET: the linked data word at the case's lx_w (SPEC from the manifest,
# BYTES:abs:A for SYM+A or BYTES:rel:A for SYM+A - .; nothing to check for -). With a TARGET
# (the address a static word must reach: the copy, or the PLT entry) the word must hold
# TARGET + A (- P) statically, or carry a dynamic relocation against SYM with addend A; without one
# (nocopy, or no PLT entry) it must carry that dynamic relocation. Prints nothing when the word is right.
wordck() {
  local n k a val ndx addr off o got want i b dyn ty sign
  [ "$2" = - ] && return 0
  IFS=: read -r n k a <<< "$2"
  read -r val ndx < <(readelf -sW "$1" | awk '$8 == "lx_w" { print $2, $7; exit }')
  [ -n "${val:-}" ] || { echo "no lx_w"; return; }
  case "$n:$k" in 8:abs) ty=R_X86_64_64;; 4:abs) ty=R_X86_64_32;; 4:rel) ty=R_X86_64_PC32;; 8:rel) ty=R_X86_64_PC64;; *) echo "bad spec $2"; return;; esac
  if [ "$a" -lt 0 ]; then sign="-$(printf %x $((-a)))"; else sign="+$(printf %x "$a")"; fi
  dyn=$(readelf -rW "$1" | awk -v p="$val" -v s="$3" '{ o = $1; sub(/^0+/, "", o); q = p; sub(/^0+/, "", q) }
    o == q && o != "" { print $3, ($5 == s || index($5, s "@") == 1) ? "sym" : $5, $6 $7; exit }')
  if [ -n "$dyn" ]; then
    [ "$dyn" = "$ty sym $sign" ] || echo "dynamic relocation at lx_w: $dyn, expected $ty $3 $sign"
    return
  fi
  [ -n "$4" ] || { echo "no dynamic relocation at lx_w"; return; }
  read -r addr off < <(readelf -SW "$1" | sed 's/^ *\[ */[/' | awk -v i="[$ndx]" '$1 == i { print $4, $5; exit }')
  o=$((0x$off + 0x$val - 0x$addr)); got=0; i=0
  for b in $(od -An -tx1 -v -j "$o" -N "$n" "$1"); do got=$((got | (0x$b << (8 * i)))); i=$((i + 1)); done
  want=$((0x$4 + a)); [ "$k" = rel ] && want=$((want - 0x$val))
  [ "$n" -lt 8 ] && want=$((want & ((1 << (8 * n)) - 1)))
  [ "$got" -eq "$want" ] || printf 'lx_w holds %x, expected %x\n' "$got" "$want"
}
# What forces a copy: each case linked against libcopy.so with a trivial main, with the outcome
# copy-cases.txt lists (copy: an R_X86_64_COPY for lx_copy_obj; nocopy: none; fail: no link, with
# the listed ld diagnostic), and the linked value of the data word at lx_w (wordck).
ncc=0; nw=0
printf 'int main(void) { return 0; }\n' > cc-main.c
while IFS=$'\t' read -r name want word diag; do
  ncc=$((ncc + 1)); b=cc-$name
  asm "$b" || continue
  if gcc -no-pie -fPIC -Wl,-z,text -o "$b" cc-main.c "$b.o" -L. -lcopy -Wl,-rpath,"$tmp" 2> "$b.ld"; then
    if grep -Eq "R_X86_64_COPY +[0-9a-f]+ +lx_copy_obj +" <<< "$(readelf -rW "$b")"; then got=copy
    else got=nocopy; fi
    notextrel "$b"
    tgt=""; [ "$got" = copy ] && tgt=$(readelf --dyn-syms -W "$b" | awk '$8 == "lx_copy_obj" && $7 != "UND" { print $2; exit }')
    w=$(wordck "$b" "$word" lx_copy_obj "$tgt"); [ -z "$w" ] || note "copy case $name: $w"; [ "$word" = - ] || nw=$((nw + 1))
  else
    got=fail
    grep -qF -- "$diag" "$b.ld" || note "copy case $name: ld did not report \"$diag\": $(grep -v collect2 "$b.ld" | head -1)"
  fi
  [ "$got" = "$want" ] || { note "copy case $name: expected $want, ld gave $got"; head -3 "$b.ld"; }
done < copy-cases.txt
[ "$ncc" -eq 17 ] || note "expected 17 copy cases, found $ncc"
# Outside the contract of --assume-copy-relocs (docs/ASM-x86_64.md, "Copy relocations"): objects the
# checker accepts with the flag, linked against one of the whole-link requirements (the other
# objects are .asm, not .s, so that the LXA_EMIT=obj comparison does not pair them). Reported,
# not checked: they show what ld does, and why the flag is opt-in.
outside() { echo "link-oracle: outside the contract: $*"; }
mkdir -p oc-v1 oc-v2 oc-z
if asm oc-gc-sections && asm oc-addr; then
  # Retention: --gc-sections drops the forcing leaq; the PC32 word survives, dynamic.
  printf '#include <stdio.h>\nextern int lx_rel;\nextern long *lx_copy_obj_dso(void);\nint main(void) { printf("%%d\\n", (long *)((char *)&lx_rel + lx_rel) == lx_copy_obj_dso()); return 0; }\n' > oc-gc.c
  if gcc -no-pie -fPIC -Wl,-z,text -Wl,--gc-sections -o oc-gc oc-gc.c oc-gc-sections.o -L. -lcopy \
      -Wl,-rpath,"$tmp" 2> oc-gc.ld; then
    outside "gc-sections: $(readelf -rW oc-gc | grep -Eo 'R_X86_64_[A-Z0-9]+ +[0-9a-f]+ +lx_copy_obj' | awk '{print $1}' | tr '\n' ' ')run: $(./oc-gc 2>&1 | head -1)"
  else outside "gc-sections: does not link: $(head -1 oc-gc.ld)"; fi
  # No canonical PLT: another object's call lx_copy_obj@PLT; lx_addr then returns the PLT entry.
  printf '\t.text\n\t.globl lx_other\nlx_other:\tcall lx_copy_obj@PLT\n\tret\n\t.section .note.GNU-stack,"",@progbits\n' > oc-plt.asm
  printf '#include <stdio.h>\nextern long *lx_addr(void), *lx_copy_obj_dso(void);\nint main(void) { printf("%%d\\n", lx_addr() == lx_copy_obj_dso()); return 0; }\n' > oc-addr.c
  if as --64 oc-plt.asm -o oc-plt.o && gcc -no-pie -fPIC -Wl,-z,text -o oc-plt oc-addr.c oc-addr.o \
      oc-plt.o -L. -lcopy -Wl,-rpath,"$tmp" 2> oc-plt.ld; then
    outside "other-object @PLT: copy relocations $(readelf -rW oc-plt | grep -c 'R_X86_64_COPY.*lx_copy_obj'), lx_addr() == &lx_copy_obj in the library: $(./oc-plt 2>&1 | head -1)"
  else outside "other-object @PLT: does not link: $(head -1 oc-plt.ld)"; fi
  # One lookup identity: an old client library bound to lx_copy_obj@V1; the copy is of @@V2.
  printf 'long lx_copy_obj = 1;\n' > oc-v1/lib.c
  printf 'V1 { global: lx_copy_obj; local: *; };\n' > oc-v1/v.map
  printf 'extern long lx_copy_obj;\nlong *lx_old_view(void) { return &lx_copy_obj; }\n' > oc-client.c
  printf 'long lx_obj_v1 = 1;\nlong lx_obj_v2 = 2;\n__asm__(".symver lx_obj_v1, lx_copy_obj@V1");\n__asm__(".symver lx_obj_v2, lx_copy_obj@@V2");\n' > oc-v2/lib.c
  printf 'V1 { global: lx_copy_obj; local: *; };\nV2 { global: lx_copy_obj; } V1;\n' > oc-v2/v.map
  printf '#include <stdio.h>\nextern long *lx_addr(void), *lx_old_view(void);\nint main(void) { printf("%%d\\n", lx_addr() == lx_old_view()); return 0; }\n' > oc-ver.c
  if gcc -shared -fPIC -Wl,--version-script=oc-v1/v.map -Wl,-soname,libocv.so -o oc-v1/libocv.so oc-v1/lib.c &&
      gcc -shared -fPIC -o liboccl.so oc-client.c -Loc-v1 -locv &&
      gcc -shared -fPIC -Wl,--version-script=oc-v2/v.map -Wl,-soname,libocv.so -o oc-v2/libocv.so oc-v2/lib.c &&
      gcc -no-pie -fPIC -Wl,-z,text -o oc-ver oc-ver.c oc-addr.o -Loc-v2 -locv -L. -loccl \
        -Wl,-rpath,"$tmp/oc-v2:$tmp" 2> oc-ver.ld; then
    outside "versioned: $(readelf -rW oc-ver | grep -Eo 'R_X86_64_COPY .* lx_copy_obj@[A-Z0-9]+' | awk '{print $NF}'), lx_addr() == the V1 client's &lx_copy_obj: $(./oc-ver 2>&1 | head -1)"
  else outside "versioned: does not link: $(head -1 oc-ver.ld 2>/dev/null)"; fi
  # Accurate size: a provider whose lx_copy_obj has st_size 0 gets no copy; the contents are 0.
  printf '\t.data\n\t.globl lx_copy_obj\n\t.type lx_copy_obj, @object\n\t.p2align 3\nlx_copy_obj:\t.quad 0x7777\n\t.section .note.GNU-stack,"",@progbits\n' > oc-z/lib.asm
  printf '#include <stdio.h>\nextern long *lx_addr(void);\nint main(void) { printf("%%#lx\\n", *lx_addr()); return 0; }\n' > oc-z.c
  if as --64 oc-z/lib.asm -o oc-z/lib.o && gcc -shared -Wl,-soname,libocz.so -o oc-z/libocz.so oc-z/lib.o &&
      gcc -no-pie -fPIC -Wl,-z,text -o oc-zero oc-z.c oc-addr.o -Loc-z -locz -Wl,-rpath,"$tmp/oc-z" 2> oc-z.ld; then
    outside "size 0: copy relocations $(readelf -rW oc-zero | grep -c 'R_X86_64_COPY.*lx_copy_obj'), *lx_addr() = $(./oc-zero 2>&1 | head -1) (the library's value is 0x7777)"
  else outside "size 0: does not link: $(head -1 oc-z.ld)"; fi
fi
# Canonical PLT entries (nonPic): the sample takes the addresses of libc's puts and of
# libplt.so's lx_plt_fn directly. The harness is -fPIC, so the canonical entries are the sample's:
# the executable's dynamic symbol is undefined, STT_FUNC, with the address of the function's PLT
# stub as its value (psABI). The sample writes its imports STT_FUNC (`typedImports`).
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
printf '\t.text\n\t.globl lx_plt_fn\nlx_plt_fn:\tmovl $0x4242, %%eax\n\tret\n\t.size lx_plt_fn, .-lx_plt_fn\n\t.globl lx_plt_fn_dso\n\t.type lx_plt_fn_dso, @function\nlx_plt_fn_dso:\tmovq lx_plt_fn@GOTPCREL(%%rip), %%rax\n\tret\n\t.section .note.GNU-stack,"",@progbits\n' > plt-ntlib/lib.asm
if gcc -shared -fPIC -o libplt.so libplt.c 2> pltlib.ld && asm plt &&
    as --64 plt-ntlib/lib.asm -o plt-ntlib/lib.o && gcc -shared -Wl,-soname,libplt.so -o plt-ntlib/libplt.so plt-ntlib/lib.o; then
  readelf --dyn-syms -W plt-ntlib/libplt.so | grep -Eq 'NOTYPE +GLOBAL +DEFAULT +[0-9]+ lx_plt_fn$' ||
    note "plt-ntlib/libplt.so: lx_plt_fn is not STT_NOTYPE"
  for v in plt plt-nt; do
    if [ $v = plt ]; then L=.; else L=plt-ntlib; fi
    if gcc -no-pie -fPIC -Wl,-z,text -o "$v" plt-harness.c plt.o -L"$L" -lplt -Wl,-rpath,"$tmp/$L" \
        2> "$v.ld"; then
      notextrel "$v"
      for s in puts lx_plt_fn; do
        if [ "$(canon "$v" $s)" = canonical ]; then nplt=$((nplt + 1))
        else note "$v: $s has no canonical PLT entry ($(canon "$v" $s))"; fi
      done
      if "./$v" > "$v.out" 2>&1; then
        grep -qx "lx-plt: puts ok" "$v.out" || { note "$v: puts called through the sample's address did not print"; head -5 "$v.out"; }
      else note "running $v failed:"; head -20 "$v.out"; fi
    else note "linking $v failed"; head -5 "$v.ld"; fi
  done
else note "building libplt.so or plt.o failed"; head -5 pltlib.ld 2>/dev/null; fi
# What gives the canonical entry: each case linked against libplt.so with a trivial main, with the
# outcome plt-cases.txt lists (canonical, plain, or fail: no link, with the listed ld diagnostic),
# and the linked value of the data word at lx_w (wordck).
npc=0
while IFS=$'\t' read -r name want word diag; do
  npc=$((npc + 1)); b=pc-$name
  asm "$b" || continue
  if gcc -no-pie -fPIC -Wl,-z,text -o "$b" cc-main.c "$b.o" -L. -lplt -Wl,-rpath,"$tmp" 2> "$b.ld"; then
    got=$(canon "$b" lx_plt_fn); notextrel "$b"
    # A static word reaches the PLT entry: canonical, or (plain, .quad f - .) one the libraries
    # do not see, which is why the checker refuses it alone.
    tgt=$(objdump -d "$b" | awk '$2 == "<lx_plt_fn@plt>:" { print $1; exit }')
    w=$(wordck "$b" "$word" lx_plt_fn "$tgt"); [ -z "$w" ] || note "plt case $name: $w"; [ "$word" = - ] || nw=$((nw + 1))
  else
    got=fail
    grep -qF -- "$diag" "$b.ld" || note "plt case $name: ld did not report \"$diag\": $(grep -v collect2 "$b.ld" | head -1)"
  fi
  [ "$got" = "$want" ] || { note "plt case $name: expected $want, ld gave $got"; head -3 "$b.ld"; }
done < plt-cases.txt
[ "$npc" -eq 46 ] || note "expected 46 plt cases, found $npc"
# Addend bounds (issue #79): the sample at each end of the addend ranges, linked and run (the
# harness checks every value); one past each end, which the checker refuses, linked with a trivial
# main: ld links all but the cases addend-cases.txt lists with a diagnostic, which it must report.
nab=0
if asm addend && gcc -no-pie -fno-pie -o addend addend-harness.c addend.o 2> addend.ld; then
  run ./addend
else note "linking addend failed"; head -5 addend.ld; fi
while IFS=$'\t' read -r name diag; do
  nab=$((nab + 1)); b=ab-$name
  asm "$b" || continue
  if gcc -no-pie -o "$b" cc-main.c "$b.o" 2> "$b.ld"; then
    [ -z "$diag" ] || note "addend case $name: ld links it, expected \"$diag\""
  elif [ -z "$diag" ]; then
    note "addend case $name: ld refuses it: $(grep -v collect2 "$b.ld" | head -1)"
  else
    grep -qF -- "$diag" "$b.ld" || note "addend case $name: ld did not report \"$diag\": $(grep -v collect2 "$b.ld" | head -1)"
  fi
done < addend-cases.txt
[ "$nab" -eq 15 ] || note "expected 15 addend cases, found $nab"
# The extreme layouts the range theorem's premises allow (addend-far.txt, `addendFar`): a TLS
# block of 2^31 - 2^22 bytes, and an object about 0x7ed02000 bytes past the pie/pic instruction
# that refers to it. ld links the cases at the bounds and refuses one past them with the
# diagnostic listed, as the checker does; the PC-relative cases' distance from the instruction's
# end (lx_ab_f's leaq, 7 bytes) must be within the psABI's limit, 2^31 - 2^24 - 1, and far enough
# that one past the bound overflows. Linked, never run.
nfar=0
while IFS=$'\t' read -r name mode diag; do
  nfar=$((nfar + 1)); b=af-$name; out=$b
  asm "$b" || continue
  case $mode in
    nonpic) gcc -no-pie -fno-pie -o "$out" cc-main.c "$b.o" 2> "$b.ld" ;;
    pie) gcc -pie -o "$out" cc-main.c "$b.o" 2> "$b.ld" ;;
    *) out=$b.so; gcc -shared -o "$out" "$b.o" 2> "$b.ld" ;;
  esac
  st=$?
  if [ -n "$diag" ]; then
    if [ $st -eq 0 ]; then note "addend far case $name: ld links it, expected \"$diag\""
    else grep -qF -- "$diag" "$b.ld" || note "addend far case $name: ld did not report \"$diag\": $(grep -v collect2 "$b.ld" | head -2 | tr '\n' ' ')"; fi
  elif [ $st -ne 0 ]; then
    note "addend far case $name: ld refuses it: $(grep -v collect2 "$b.ld" | head -2 | tr '\n' ' ')"
  elif [ "$mode" != nonpic ]; then
    f=$(nm "$out" | awk '$3 == "lx_ab_f" { print $1 }'); x=$(nm "$out" | awk '$3 == "lx_ab_far" { print $1 }')
    d=$(( 16#${x:-0} - 16#${f:-0} - 7 ))
    [ $d -le $((0x7effffff)) ] && [ $d -ge $((0x7ec00000)) ] ||
      note "addend far case $name: the object is $(printf '%#x' $d) bytes past the instruction's end"
  fi
done < addend-far.txt
[ "$nfar" -eq 10 ] || note "expected 10 addend far cases, found $nfar"
# The pie/pic PC-relative range at the psABI's limit itself (addend-edge.txt, `addendEdge`): link
# once as generated, measure the distance from the anchor (ANCHOR+OFF: the leaq's end, or the
# .long's field) to lx_ab_far, resize the .bss padding (the only .zero of that size) so that the
# distance is exactly 0x7effffff, and link again: ld links A = 2^24 (the distance is checked
# again) and refuses A = 2^24 + 1 with the diagnostic listed, and a control, the same resized
# source with A = 2^24, links with the distance checked. The padding is edited in the .s, so
# these are always assembled with `as` (as .asm, so that the LXA_EMIT=obj comparison does not
# pair the resized source). Linked, never run.
edge_link() { # MODE OUT OBJ
  if [ "$1" = pie ]; then gcc -pie -o "$2" cc-main.c "$3" 2> "${3%.o}.ld"
  else gcc -shared -o "$2" "$3" 2> "${3%.o}.ld"; fi
}
edge_dist() { # OUT ANCHOR OFF
  local a x
  a=$(nm "$1" | awk -v s="$2" '$3 == s { print $1 }'); x=$(nm "$1" | awk '$3 == "lx_ab_far" { print $1 }')
  echo $(( 16#${x:-0} - 16#${a:-0} - $3 ))
}
nedge=0; nctl=0; pad=$((0x7ed00000))
while IFS=$'\t' read -r name mode anchor off k ctl diag; do
  nedge=$((nedge + 1)); b=ae-$name
  LC_ALL=C as --64 --fatal-warnings "$b.s" -o "$b.o" 2> "$b.err" || { note "as rejects $b.s"; head -3 "$b.err"; continue; }
  edge_link "$mode" "$b.out" "$b.o" || { note "addend edge case $name: ld refuses it as generated: $(grep -v collect2 "$b.ld" | head -2 | tr '\n' ' ')"; continue; }
  d=$(edge_dist "$b.out" "$anchor" "$off")
  newpad=$(( pad + 0x7effffff - d ))
  sed "s/^\t\.zero $pad\$/\t.zero $newpad/" "$b.s" > "$b.edge.asm"
  [ "$(grep -c "^	\.zero $newpad\$" "$b.edge.asm")" -eq 1 ] || { note "addend edge case $name: the padding was not resized"; continue; }
  LC_ALL=C as --64 --fatal-warnings "$b.edge.asm" -o "$b.edge.o" 2> "$b.err" || { note "as rejects $b.edge.asm"; continue; }
  if edge_link "$mode" "$b.edge.out" "$b.edge.o"; then
    if [ -n "$diag" ]; then note "addend edge case $name: ld links it, expected \"$diag\""
    else
      d=$(edge_dist "$b.edge.out" "$anchor" "$off")
      [ "$d" -eq $((0x7effffff)) ] || note "addend edge case $name: the object is $(printf '%#x' "$d") bytes past the anchor"
    fi
  elif [ -z "$diag" ]; then
    note "addend edge case $name: ld refuses it: $(grep -v collect2 "$b.edge.ld" | head -2 | tr '\n' ' ')"
  else
    grep -qF -- "$diag" "$b.edge.ld" || note "addend edge case $name: ld did not report \"$diag\": $(grep -v collect2 "$b.edge.ld" | head -2 | tr '\n' ' ')"
    # The control: the same resized source with the addend CTL, which must link with the object
    # exactly 0x7effffff bytes past the anchor, so the refusal is at that distance.
    sed "s/lx_ab_far+$k\([^0-9]\)/lx_ab_far+$ctl\1/" "$b.edge.asm" > "$b.ctl.asm"
    if [ "$(grep -c "lx_ab_far+$ctl[^0-9]" "$b.ctl.asm")" -ne 1 ] || cmp -s "$b.edge.asm" "$b.ctl.asm"; then
      note "addend edge case $name: the control's addend was not substituted"
    elif LC_ALL=C as --64 --fatal-warnings "$b.ctl.asm" -o "$b.ctl.o" 2> "$b.err" &&
         edge_link "$mode" "$b.ctl.out" "$b.ctl.o"; then
      d=$(edge_dist "$b.ctl.out" "$anchor" "$off")
      [ "$d" -eq $((0x7effffff)) ] || note "addend edge case $name: in the control the object is $(printf '%#x' "$d") bytes past the anchor"
      nctl=$((nctl + 1))
    else note "addend edge case $name: the control does not assemble or link: $(grep -v collect2 "$b.ctl.ld" 2>/dev/null | head -2 | tr '\n' ' ')"; fi
  fi
done < addend-edge.txt
[ "$nctl" -eq 4 ] || note "expected 4 addend edge controls, found $nctl"
[ "$nedge" -eq 8 ] || note "expected 8 addend edge cases, found $nedge"
# Outside the TLS contract (`tpAlignSample`; docs/ASM-x86_64.md, "Addend bounds"), in two
# layouts, each with PT_TLS p_memsz = 0x7fc00000: a companion .tbss aligned to 0x800000 at ld's
# default layout (p_align = 0x800000), and one aligned to 0x400000 with the TLS start placed at
# 0x800008 (p_align = 0x400000, misaligned p_vaddr). The static TLS size ld subtracts,
# align_up(p_vaddr + p_memsz, p_align) - p_vaddr, is then 2^31 and 0x7ffffff8: with A = 0 the
# control links, with the segment and the lea displacement (lx_ab_ta's static offset) checked
# exactly; with A = -2^22, which the checker accepts, ld refuses it. Linked, never run.
asm oc-tp-align-0 && asm oc-tp-align || note "assembling the oc-tp-align fixtures failed"
ntpa=0
for spec in "default 23 $((0x7fc00000 - 0x800000)) - 0x800000 -0x80000000" \
            "misaligned 22 $((0x7fc00000 - 0x3ffff8)) 0x800008 0x400000 -0x7ffffff8"; do
  read -r tag p2 zero vaddr align disp <<< "$spec"
  ntpa=$((ntpa + 1)); c=tp-align-$tag
  extra=(); [ "$vaddr" = - ] || extra=(-Wl,--section-start=.tbss="$vaddr")
  printf '\t.section .tbss,"awT",@nobits\n\t.p2align %d\n\t.zero %d\n\t.section .note.GNU-stack,"",@progbits\n' \
    "$p2" "$zero" > "$c-companion.asm"
  LC_ALL=C as --64 --fatal-warnings "$c-companion.asm" -o "$c-companion.o" 2> "$c.err" ||
    { note "as rejects $c-companion.asm"; head -3 "$c.err"; continue; }
  if gcc -pie -o "$c-0" cc-main.c oc-tp-align-0.o "$c-companion.o" "${extra[@]}" 2> "$c-0.ld"; then
    seg=$(readelf -lW "$c-0" | awk '$1 == "TLS" { print $3, $6, $8 }')
    want="$([ "$vaddr" = - ] && echo "$seg" | cut -d' ' -f1 || printf '0x%016x' "$vaddr") 0x7fc00000 $align"
    [ "$seg" = "$want" ] || note "$c: PT_TLS is \"$seg\" (p_vaddr p_memsz p_align), expected \"$want\""
    objdump -d --disassemble=lx_ab_f "$c-0" | grep -qE "lea +$disp\(%rax\),%rax" ||
      note "$c: the control's lea is not $disp(%rax): $(objdump -d --disassemble=lx_ab_f "$c-0" | grep lea)"
  else note "$c: ld refuses the control: $(grep -v collect2 "$c-0.ld" | head -2 | tr '\n' ' ')"; fi
  if gcc -pie -o "$c" cc-main.c oc-tp-align.o "$c-companion.o" "${extra[@]}" 2> "$c.ld"; then
    note "$c: ld links it, expected \"relocation truncated to fit: R_X86_64_TPOFF32\""
  else
    grep -qF "relocation truncated to fit: R_X86_64_TPOFF32" "$c.ld" ||
      note "$c: ld did not report \"relocation truncated to fit: R_X86_64_TPOFF32\": $(grep -v collect2 "$c.ld" | head -2 | tr '\n' ' ')"
  fi
done
# A jmp to a global of its own section, past the PC-relative range, which the checker accepts:
# as relaxes and resolves it, so its object has no relocation. The object writer refuses the
# fixture (`.lxa.refused`), so it is always assembled with `as`, in either emit mode.
grep -qs "depends on bytes across a relaxable branch" ab-jmp.lxa.refused || note "ab-jmp: the object writer does not refuse it"
if LC_ALL=C as --64 --fatal-warnings ab-jmp.s -o ab-jmp.o 2> ab-jmp.err; then
  [ -z "$(readelf -rW ab-jmp.o | grep -E '^[0-9a-f]+ ')" ] || note "ab-jmp.o has relocations: $(readelf -rW ab-jmp.o | grep -E '^[0-9a-f]+ ' | head -2)"
else note "as rejects ab-jmp.s"; head -5 ab-jmp.err; fi
# Outside the contract of --assume-canonical-plt (docs/ASM-x86_64.md, "Canonical PLT entries"):
# lx_pl_addr's leaq, accepted because of the movq $lx_plt_fn in .text.lx_force, against a
# -Bsymbolic libplt.so, and with --gc-sections dropping .text.lx_force. Reported, not checked.
if asm oc-plt-addr; then
  mkdir -p oc-sym
  printf '#include <stdio.h>\nextern void *lx_pl_addr(void), *lx_plt_fn_dso(void);\nint main(void) { printf("%%d\\n", lx_pl_addr() == lx_plt_fn_dso()); return 0; }\n' > oc-pl.c
  if gcc -shared -fPIC -Wl,-Bsymbolic -o oc-sym/libplt.so libplt.c &&
      gcc -no-pie -fPIC -Wl,-z,text -o oc-pl-sym oc-pl.c oc-plt-addr.o -Loc-sym -lplt \
        -Wl,-rpath,"$tmp/oc-sym" 2> oc-pl-sym.ld; then
    outside "plt -Bsymbolic: lx_plt_fn $(canon oc-pl-sym lx_plt_fn), lx_pl_addr() == the library's &lx_plt_fn: $(./oc-pl-sym 2>&1 | head -1)"
  else outside "plt -Bsymbolic: does not link: $(head -1 oc-pl-sym.ld 2>/dev/null)"; fi
  if gcc -no-pie -fPIC -Wl,-z,text -Wl,--gc-sections -o oc-pl-gc oc-pl.c oc-plt-addr.o -L. -lplt \
      -Wl,-rpath,"$tmp" 2> oc-pl-gc.ld; then
    outside "plt gc-sections: lx_plt_fn $(canon oc-pl-gc lx_plt_fn), lx_pl_addr() == the library's &lx_plt_fn: $(./oc-pl-gc 2>&1 | head -1)"
  else outside "plt gc-sections: does not link: $(head -1 oc-pl-gc.ld)"; fi
fi
# An untyped (STT_NOTYPE) import against the STT_NOTYPE provider: what the sample would be
# without `typedImports`. ld copies the function's bytes (R_X86_64_COPY) instead of making a PLT
# entry, so the address both sides agree on is in non-executable data: a call through it faults.
printf '\t.text\n\t.globl lx_pl_addr\nlx_pl_addr:\tmovq $lx_plt_fn, %%rax\n\tret\n\t.section .note.GNU-stack,"",@progbits\n' > oc-pl-nt.asm
if as --64 oc-pl-nt.asm -o oc-pl-nt.o && gcc -no-pie -fPIC -Wl,-z,text -o oc-pl-nt oc-pl.c oc-pl-nt.o \
    -Lplt-ntlib -lplt -Wl,-rpath,"$tmp/plt-ntlib" 2> oc-pl-nt.ld; then
  outside "plt untyped import, untyped provider: lx_plt_fn $(canon oc-pl-nt lx_plt_fn), copy relocations $(readelf -rW oc-pl-nt | grep -c 'R_X86_64_COPY.*lx_plt_fn'), lx_pl_addr() == the library's &lx_plt_fn: $(./oc-pl-nt 2>&1 | head -1)"
else outside "plt untyped import, untyped provider: does not link: $(head -1 oc-pl-nt.ld)"; fi
# References from a non-allocated section (issue #154): each case alone, linked under its code
# model, with the outcome nonalloc-cases.txt lists: link; link-dtpmod (links, with an
# R_X86_64_DTPMOD64 at the address lx_ld's leaq reaches: the local-dynamic pair's module slot);
# fail (exits nonzero; aborting, upstream 2.46 may leave a partial output); may-link (links, or
# fails reporting "in non-alloc section"); may-link-nodtpmod (the same, and when it links, with no
# R_X86_64_DTPMOD64). The two tested builds differ (docs/ASM-x86_64.md, "Non-allocated
# references, measured"): Ubuntu's 2.46-3ubuntu2.2 build failed every refused case with
# "relocation R_X86_64_... against symbol ... in non-alloc section"; upstream 2.46 failed the
# fail cases and linked the may-link ones. The oracle binary checked that
# the checker accepts exactly the link and link-dtpmod cases.
nna=0; nfail=0; nmay=0
while IFS=$'\t' read -r name cm want; do
  nna=$((nna + 1)); b=na-$name
  asm "$b" || continue
  case $cm in
    nonpic) out=$b; cmd=(gcc -no-pie -nostartfiles -Wl,-z,text -Wl,-e,lx_f -o "$b" "$b.o") ;;
    pie) out=$b; cmd=(gcc -pie -nostartfiles -Wl,-z,text -Wl,-e,lx_f -o "$b" "$b.o") ;;
    pic) out=$b.so; cmd=(gcc -shared -Wl,-z,text -o "$b.so" "$b.o") ;;
  esac
  if "${cmd[@]}" 2> "$b.ld"; then
    case $want in
      link|may-link) ;;
      may-link-nodtpmod)
        ! grep -q R_X86_64_DTPMOD64 <<< "$(readelf -rW "$out")" ||
          note "nonalloc case $name links with an R_X86_64_DTPMOD64, but the non-allocated sequence has no pair" ;;
      link-dtpmod)
        # The pair must be the one the local-dynamic leaq addresses: its RIP-relative target,
        # as objdump resolves it, is the R_X86_64_DTPMOD64's offset.
        lea=$(objdump -d --no-show-raw-insn "$out" | awk '/<lx_ld>:/ { f = 1; next } /^$/ { f = 0 }
          f && /lea .*\(%rip\)/ { sub(/.*# */, ""); print $1; exit }')
        mod=$(readelf -rW "$out" | awk '/R_X86_64_DTPMOD64/ { print $1; exit }')
        [ -n "$lea" ] && [ -n "$mod" ] && [ $((16#$lea)) -eq $((16#$mod)) ] ||
          note "nonalloc case $name: lx_ld's leaq reaches ${lea:-nothing}, the module slot is at ${mod:-nowhere}" ;;
      *) note "nonalloc case $name links, but ld must refuse it" ;;
    esac
  else
    case $want in
      link|link-dtpmod) note "nonalloc case $name does not link: $(grep -v collect2 "$b.ld" | head -1)" ;;
      may-link|may-link-nodtpmod)
        nmay=$((nmay + 1))
        grep -q 'in non-alloc section' "$b.ld" ||
          note "nonalloc case $name: ld refused it, but not for the non-allocated section: $(grep -v collect2 "$b.ld" | head -1)" ;;
      *) nfail=$((nfail + 1)) ;;
    esac
  fi
done < nonalloc-cases.txt
[ "$nna" -eq 40 ] || note "expected 40 nonalloc cases, found $nna"
# PIC: a shared library, and a PIE harness linked against it that interposes its globals.
if asm pic && gcc -shared -Wl,-z,text -o liblx.so pic.o 2> pic.ld &&
    gcc -pie -fPIE -Wl,-z,text -o pic pic-harness.c -L. -llx -Wl,-rpath,"$tmp" 2>> pic.ld; then
  notextrel liblx.so; notextrel pic; run ./pic
else note "linking pic failed"; head -5 pic.ld; fi
# PIC with initial-exec TLS: the GOT slots of the thread-pointer offsets are filled by the loader.
if asm pic-ie && gcc -shared -Wl,-z,text -o liblx-ie.so pic-ie.o 2> pic-ie.ld &&
    gcc -pie -fPIE -Wl,-z,text -o pic-ie pic-ie-harness.c -L. -llx-ie -Wl,-rpath,"$tmp" 2>> pic-ie.ld; then
  notextrel liblx-ie.so; notextrel pic-ie
  ntp=$(readelf -rW liblx-ie.so | grep -c R_X86_64_TPOFF64)
  [ "$ntp" -ge 4 ] || note "liblx-ie.so has $ntp R_X86_64_TPOFF64 relocations, expected 4"
  run ./pic-ie
else note "linking pic-ie failed"; head -5 pic-ie.ld; fi

# Folded `bt` immediates: `as` accepts `*.s` and rejects `*.rej.s` (a negative difference whose
# labels precede the instruction); the oracle binary checked the checker's verdicts.
nbt=0
for s in bt-*.s; do
  nbt=$((nbt + 1))
  case $s in
    *.rej.s)
      st=0; LC_ALL=C as --64 --fatal-warnings "$s" -o bt.o 2> bt.err || st=$?
      if [ $st -ne 1 ] || ! grep -q "Error: operand type mismatch for \`bt'" bt.err; then
        note "as on $s: expected exit 1 with \"operand type mismatch for \`bt'\", got exit $st:"
        head -3 bt.err
      fi ;;
    *) as --64 --fatal-warnings "$s" -o bt.o 2> bt.err || { note "as rejects $s"; head -3 bt.err; } ;;
  esac
done
[ "$nbt" -eq 4 ] || note "expected 4 bt fixtures, found $nbt"
# The return address after a relaxed GOT call: the call's successor with ld's default
# (prefix-addr), one byte early with suffix-nop (which call_correct does not cover).
if asm ret-addr; then
  for mode in default prefix-addr suffix-nop; do
    if [ $mode = default ]; then z=(); else z=(-Wl,-z,call-nop=$mode); fi
    if gcc -pie -Wl,-z,text "${z[@]}" -o "ra-$mode" ret-addr-harness.c ret-addr.o 2> ra.ld; then
      objdump -d "ra-$mode" | grep -A2 '<lx_ra_test>:' | grep -q 'call.*<lx_ra_callee>' ||
        note "ra-$mode: the GOT call was not relaxed to a direct call"
      st=0; "./ra-$mode" || st=$?
      # 0: the successor; 3: one byte before it (suffix-nop); anything else is a failure.
      if [ $mode = suffix-nop ]; then want=3; else want=0; fi
      [ $st -eq $want ] || note "ra-$mode: harness exit $st, expected $want"
    else note "linking ra-$mode failed"; head -5 ra.ld; fi
  done
fi

# Negative samples: the checker rejects them, and so must the linker with -z text.
# `neg-pie-gottpoff-lea` (`leaq lx_t@gottpoff(%rip), %rax`) is rejected by GNU `as` itself from
# 2.46 on, which passes if the message is the expected one; an older `as` (2.41) assembles it, and
# the linker must reject it. The object writer refuses it (`.lxa.refused`), so it is always
# assembled with `as`.
nneg=0; nasrej=0
for s in neg-*.s; do
  b=${s%.s}; nneg=$((nneg + 1))
  if [ "$b" = neg-pie-gottpoff-lea ]; then
    grep -qs "no relocation for @gottpoff" "$b.lxa.refused" || note "$b: the object writer does not refuse it"
    st=0; LC_ALL=C as --64 --fatal-warnings "$s" -o "$b.o" 2> "$b.err" || st=$?
    if [ $st -ne 0 ]; then
      grep -q "Error: @GOTTPOFF operator cannot be used with \`lea'" "$b.err" ||
        { note "as rejects $s, but not with \"@GOTTPOFF operator cannot be used with \`lea'\":"; head -3 "$b.err"; }
      nasrej=$((nasrej + 1)); continue
    elif lxa_version_ge "$(lxa_as_version)" 2.46; then
      note "as $(lxa_as_version) accepts $s"; continue
    fi
  else
    asm "$b" || continue
  fi
  case $b in
    neg-pie-*) cmd=(gcc -pie -nostartfiles -Wl,-z,text -Wl,-e,lx_f -o "$b" "$b.o") ;;
    neg-pic-*) cmd=(gcc -shared -Wl,-z,text -o "$b.so" "$b.o") ;;
  esac
  if "${cmd[@]}" 2> "$b.ld"; then note "$b links, but the checker rejects it"; fi
done

lxa_compare "$tmp" || fail=1
if [ $fail -eq 0 ]; then
  echo "link-oracle: ok (nonpic, pie, pic, pic-ie samples linked and run, no TEXTREL; nonpic and pie against a provider library, no copy relocations; nonpic copy sample with $ncopy copy relocations; $ncc copy cases; nonpic canonical-PLT sample with $nplt canonical entries against typed and untyped providers; $npc plt cases; $nna non-allocated-section cases ($nfail failing, $nmay of the may-link ones refused); nonpic addend sample at every bound, $nab cases past them, $nfar cases at the extreme layouts the premises allow, $nedge at the pie/pic limit itself ($nctl refused ones with a linked control at the same distance), $ntpa static TLS layouts outside the contract refused by ld, a relaxed same-section jmp without relocation; $nw linked data words of the cases checked; $nbt bt fixtures; return address after a relaxed GOT call; $nneg rejected samples fail to link or, $nasrej of them, to assemble)"
fi
exit $fail
