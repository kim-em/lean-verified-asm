#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Hardening harness (see tests/HardeningGen.lean, check.py and the C drivers). For each code
# model (nonpic: -no-pie executables; pie: PIEs; pic: shared libraries loaded by PIEs):
#  1. GNU_STACK: every object assembled from our output (the CET, incompatible, non-CET and
#     protected programs here, and the dynamic-stack harness's programs) has a non-executable
#     .note.GNU-stack, and every executable and shared library linked from them a GNU_STACK
#     segment RW (no E).
#  2. CET notes: `readelf -n` shows "x86 feature: IBT, SHSTK" on the CET and protected objects,
#     "IBT" alone on the one with incompatible functions (switch tables, a function-pointer
#     call, push+ret), and no x86 feature property on the
#     non-CET one. Linked with C compiled -fcf-protection=full the outputs keep exactly those
#     bits; adding one C object compiled -fcf-protection=none clears IBT and SHSTK (the property
#     is ANDed over the inputs, as the psABI says). The linked-output checks need a C runtime
#     carrying the property and are skipped (with a note) otherwise; the clearing check is
#     skipped (with a note) when the same link without the -fcf-protection=none object lacks
#     the bits.
#  3. Indirect branch targets (check.py ibt, on the linked CET and incompatible outputs, the
#     tables in the latter): every generated
#     function and the C function passed by pointer (in the executable that defines it, in
#     every model; a copy compiled without endbr64 must be refused) start with endbr64, every
#     indirect branch
#     in generated code is notrack, a function-pointer call, or the dispatch of a table whose
#     entries all land on endbr64, and IBT PLT entries start with endbr64. The programs run
#     (CET or not, -fcf-protection or not; endbr64 is a NOP without CET).
#  4. Stack smashing (sp_driver.c): protected copies within the buffer return normally with
#     the canary equal to %fs:0x28; overflows abort with glibc's "stack smashing detected"
#     (SIGABRT), and with the driver's own __stack_chk_fail exit 42 through it; without and
#     with a frame pointer and in a dynamic frame.
#
# Usage: tests/hardening/run.sh
# Prints "hardening: N checks, M failures" (N counts the checks here and the drivers' own).
set -uo pipefail
cd "$(dirname "$0")/../.."
lake build hardening-gen dynstack-gen >/dev/null || { echo "hardening: build failed"; exit 2; }
src=$PWD/tests/hardening
chk="python3 $src/check.py"
. tests/elf/lib.sh
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
checks=0; failures=0
ok() { checks=$((checks + 1)); }
bad() { checks=$((checks + 1)); failures=$((failures + 1)); echo "FAIL: $*"; }
# check DESCRIPTION COMMAND...: the command must succeed.
check() { local d=$1; shift; if out=$("$@" 2>&1); then ok; else bad "$d"; echo "$out" | head -5; fi; }
# feature FILE EXPECTED
feature() {
  local f; f=$($chk feature "$1")
  if [ "$f" = "$2" ]; then ok; else bad "$1: x86 feature '$f', expected '$2'"; fi
}
# driver OUTPUT-LINE-PREFIX COMMAND...: run a C driver, add its checks.
driver() {
  local p=$1; shift
  local line status
  line=$("$@" 2>&1 | tee "$tmp/drv.log" | tail -1); status=${PIPESTATUS[0]}
  grep '^FAIL' "$tmp/drv.log" | head -10
  if [[ $line =~ ^$p:\ ([0-9]+)\ checks,\ ([0-9]+)\ failures$ ]] && [ "$status" -eq 0 ]; then
    checks=$((checks + BASH_REMATCH[1])); failures=$((failures + BASH_REMATCH[2]))
  else
    bad "$* (status $status): $line"
  fi
}

.lake/build/bin/hardening-gen "$tmp" || bad "hardening-gen"
cd "$tmp"
# Does this toolchain's C runtime carry the CET property (so linked outputs can have it)?
echo 'int main(void) { return 0; }' > ctl.c
gcc -fcf-protection=full -o ctl ctl.c && crt=$($chk feature ctl) || crt=none
[ "$crt" = "IBT, SHSTK" ] || echo "note: the C runtime has no IBT/SHSTK property; linked-note checks skipped"

gcc -c -O2 -fcf-protection=none -fPIC "$src/cf_none.c" -o cf_none.o
for cf in full none; do
  gcc -c -O2 -fcf-protection=$cf -fPIE "$src/cet_driver.c" -o cet_driver_$cf.o
  gcc -c -O2 -fcf-protection=$cf -fno-pie "$src/cet_driver.c" -o cet_driver_np_$cf.o
  # Without h_frame and the switches (the CET program has neither a function-pointer call nor
  # a switch table: see HardeningGen).
  gcc -c -O2 -fcf-protection=$cf -DSHSTK_SUBSET -fPIE "$src/cet_driver.c" -o cet_driver_nofp_$cf.o
  gcc -c -O2 -fcf-protection=$cf -DSHSTK_SUBSET -fno-pie "$src/cet_driver.c" -o cet_driver_np_nofp_$cf.o
done

# link CM OUT OBJ C-OBJS...: link OBJ (the generated code) with C objects under CM; prints the
# executable, and for pic first the shared library (so ${outs%% *} is the output holding OBJ).
link() {
  local cm=$1 out=$2 obj=$3; shift 3
  case $cm in
    nonpic) gcc -no-pie -o "$out" "$@" "$obj" -ldl && echo "$out" ;;
    pie) gcc -pie -Wl,-z,text -o "$out" "$@" "$obj" -ldl && echo "$out" ;;
    pic) gcc -shared -Wl,-z,text -o "lib$out.so" "$obj" $([ -n "${LIBEXTRA:-}" ] && echo "$LIBEXTRA") &&
      gcc -pie -rdynamic -o "$out" "$@" -L. -l"$out" -Wl,-rpath,"$tmp" -ldl &&
      echo "lib$out.so $out" ;;
  esac
}

for cm in nonpic pie pic; do
  drv=cet_driver_$( [ $cm = nonpic ] && echo np_ )
  # 1, 2: objects.
  for p in cet incompat nocet prot; do
    if lxa_as "$p-$cm.s" "$p-$cm.o" -L; then ok; else bad "as $p-$cm.s"; continue; fi
    check "$p-$cm.o: .note.GNU-stack" $chk gnu-stack-obj "$p-$cm.o"
    if [ $p = nocet ]; then
      if grep -q 'note\.gnu\.property' "$p-$cm.s"; then bad "nocet-$cm.s has a .note.gnu.property"; else ok; fi
    fi
  done
  feature cet-$cm.o "IBT, SHSTK"
  feature prot-$cm.o "IBT, SHSTK"
  feature incompat-$cm.o "IBT"
  feature nocet-$cm.o none
  # 2, 3: CET program, linked with -fcf-protection=full C.
  base=none
  if outs=$(link $cm cet-$cm cet-$cm.o ${drv}nofp_full.o); then
    for o in $outs; do
      check "$o: GNU_STACK" $chk gnu-stack-bin "$o"
    done
    lib=${outs%% *}
    base=$($chk feature "$lib")
    [ "$crt" = "IBT, SHSTK" ] && feature "$lib" "IBT, SHSTK"
    check "$lib: indirect branch targets" $chk ibt "$lib" cet-names.txt /dev/null
    # The C function the generated code calls by pointer (in pic, through its GOT slot from
    # the library): checked in the binary that defines it, the executable in every model.
    exe=${outs##* }
    check "$exe: C function passed by pointer" $chk ibt "$exe" /dev/null /dev/null c_twice
    driver cet "./cet-$cm"
  else bad "linking cet-$cm"; fi
  # ... and the same check refuses a c_twice without endbr64 (C compiled -fcf-protection=none).
  if outs=$(link $cm cetc0-$cm cet-$cm.o ${drv}nofp_none.o); then
    exe=${outs##* }
    if $chk ibt "$exe" /dev/null /dev/null c_twice >/dev/null 2>&1; then
      bad "$exe: c_twice compiled without endbr64 passed the landing-pad check"
    else ok; fi
  else bad "linking cetc0-$cm"; fi
  # ... with one -fcf-protection=none object: the bits are cleared. Meaningful only when the
  # same link without it (the baseline, the output holding the generated code: the library in
  # pic) has both bits; otherwise it is skipped (the C runtime or startup objects already
  # clear them).
  if [ $cm = pic ]; then outs=$(LIBEXTRA=cf_none.o link $cm cetnone-$cm cet-$cm.o ${drv}nofp_full.o)
  else outs=$(link $cm cetnone-$cm cet-$cm.o ${drv}nofp_full.o cf_none.o); fi || bad "linking cetnone-$cm"
  if [ -n "$outs" ]; then
    f=$($chk feature "${outs%% *}")
    if [ "$base" != "IBT, SHSTK" ]; then
      echo "note: cetnone-$cm: skipped (the baseline ${lib:-?} has x86 feature '$base', not IBT, SHSTK)"
    else
      case $f in *IBT*|*SHSTK*) bad "${outs%% *}: x86 feature '$f' with a -fcf-protection=none input" ;; *) ok ;; esac
    fi
  fi
  [ -n "$outs" ] && driver cet "./cetnone-$cm"
  # The incompatible function: IBT only, also when linked.
  if outs=$(link $cm incompat-$cm incompat-$cm.o ${drv}full.o); then
    for o in $outs; do
      check "$o: GNU_STACK" $chk gnu-stack-bin "$o"
    done
    lib=${outs%% *}
    [ "$crt" = "IBT, SHSTK" ] && feature "$lib" "IBT"
    check "$lib: indirect branch targets" $chk ibt "$lib" ibt-names.txt cet-tables-$cm.txt
    # The copy of c_twice the generated code calls by pointer (h_frame; the CET program's
    # driver is built without it): checked in the executable that defines it.
    exe=${outs##* }
    check "$exe: C function passed by pointer" $chk ibt "$exe" /dev/null /dev/null c_twice
    driver cet "./incompat-$cm"
  else bad "linking incompat-$cm"; fi
  # ... and refused for a copy without endbr64.
  if outs=$(link $cm incompatc0-$cm incompat-$cm.o ${drv}none.o); then
    exe=${outs##* }
    if $chk ibt "$exe" /dev/null /dev/null c_twice >/dev/null 2>&1; then
      bad "$exe: c_twice compiled without endbr64 passed the landing-pad check"
    else ok; fi
  else bad "linking incompatc0-$cm"; fi
  # No CET: no property in the output, linked with full or none C; it runs.
  for cf in full none; do
    if outs=$(link $cm nocet-$cf-$cm nocet-$cm.o ${drv}$cf.o); then
      for o in $outs; do
        check "$o: GNU_STACK" $chk gnu-stack-bin "$o"
      done
      feature "${outs%% *}" none
      driver cet "./nocet-$cf-$cm"
    else bad "linking nocet-$cf-$cm"; fi
  done
  # 4: stack smashing, glibc's __stack_chk_fail and the driver's own.
  pf=-fPIE; [ $cm = nonpic ] && pf=-fno-pie
  for own in 0 1; do
    d=(); [ $own = 1 ] && d=(-DOWN_CHK_FAIL)
    gcc -c -O2 -fcf-protection=full $pf "${d[@]}" "$src/sp_driver.c" -o sp_driver_$own.o
    if outs=$(link $cm prot$own-$cm prot-$cm.o sp_driver_$own.o); then
      for o in $outs; do
        check "$o: GNU_STACK" $chk gnu-stack-bin "$o"
      done
      [ "$crt" = "IBT, SHSTK" ] && feature "${outs%% *}" "IBT, SHSTK"
      driver sp "./prot$own-$cm"
    else bad "linking prot$own-$cm"; fi
  done
  # 1: the dynamic-stack harness's programs.
  mkdir -p dyn-$cm
  if "$OLDPWD/.lake/build/bin/dynstack-gen" 1 $cm dyn-$cm && lxa_as dyn-$cm/dyn.s dyn-$cm/dyn.o; then
    ok
    check "dyn-$cm/dyn.o: .note.GNU-stack" $chk gnu-stack-obj dyn-$cm/dyn.o
    dsrc=$OLDPWD/tests/dynstack
    gcc -c -O1 -fno-omit-frame-pointer -Idyn-$cm $pf "$dsrc/driver.c" -o dyn-$cm/driver.o
    gcc -c "$dsrc/trampoline.S" -o dyn-$cm/trampoline.o
    if outs=$(link $cm dyn-$cm-bin dyn-$cm/dyn.o dyn-$cm/driver.o dyn-$cm/trampoline.o -rdynamic); then
      for o in $outs; do check "$o: GNU_STACK" $chk gnu-stack-bin "$o"; done
    else bad "linking dyn-$cm"; fi
  else bad "dynstack-gen/as ($cm)"; fi
done
if [ "${LXA_EMIT:-asm}" = obj ]; then
  if lxa_compare "$tmp"; then ok; else bad "direct objects differ from as's"; fi
fi
echo "hardening: $checks checks, $failures failures"
[ "$failures" -eq 0 ]
