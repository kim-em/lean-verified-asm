#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 hardening harness (milestone 21, step 21.14; generator tests/A64HardeningGen.lean,
# drivers in this directory), the AArch64 counterpart of tests/hardening/run.sh:
#   tests/aarch64/hardening/run.sh                                            (arm64)
#   PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/hardening/run.sh
# Follows docs/AARCH64-TOOLCHAIN.md, as tests/aarch64/dynstack/run.sh does: the AArch64 tools
# under their native names, each program run under `${LXA_EXEC:-}` and bounded by
# `timeout ${LXA_A64_HARDEN_TIMEOUT:-300}` (seconds); LXA_A64_EXTRA_BIN (binutils directories,
# separated by spaces) runs the whole harness once more with each, first on PATH and given to
# `gcc -B`.
#
# Profiles. Under an emulator (LXA_EXEC set) every program runs once per CPU of
# LXA_A64_QEMU_CPUS (default "max cortex-a57"), as `$LXA_EXEC -cpu CPU`: `max` has BTI and PAuth2
# with FPAC and FPACCOMBINE, `cortex-a57` neither (the hint-only path). A `max` profile must run
# every claim: a claim it reports "not run" fails the harness, and its PAC flips must fault as
# FPAC and FPACCOMBINE predict; `cortex-a57` must take the hint-only path. Other CPUs follow
# their ID fields. An empty LXA_A64_QEMU_CPUS fails. Natively there is one profile,
# `native`; LXA_A64_NATIVE_HWCAP2_BTI, when set, is the HWCAP2_BTI bit the native CPU must
# report (ci.yml's arm job sets 0: the hosted runner hides BTI, and a runner that starts exposing
# it must fail the job so that claim 3 is switched on there); LXA_A64_NATIVE_PAC_FLIPS, when
# set (ci.yml: "FPAC, FPACCOMBINE"), is the PAC outcome the native profile must give, so that a
# runner losing PAC or either fault fails rather than skipping claim 4; without it a native run
# follows the CPU's ID fields. A profile named `native` takes both, even under an emulator.
#
# The claims (plan step 21.14), each with the trust boundary it checks:
#   1. GNU-stack (as, ld): every object assembled from our output has a `.note.GNU-stack` that
#      is not executable, and every executable and shared library linked from them a GNU_STACK
#      segment RW (no E).
#   2. Notes (as, readelf, ld's AND): `readelf -n` of each object shows exactly the bits `check`
#      gave it (a64-hardening-gen's masks.txt: BTI, PAC, both), and an object with neither bit
#      (a signed frame without --pac-ret: the dynamic-stack generator's) has no
#      .note.gnu.property at all. Each link has a stated result (link_note's WANT), which the
#      AND of its relocatable inputs' bits must also give: that set with one PT_GNU_PROPERTY
#      segment, or, for none, no .note.gnu.property and no PT_GNU_PROPERTY. The unmarked C
#      object, cf_none.c, has no note; the image and library linked with it have none, while the
#      same links without it, with the same marked inputs, keep theirs (BTI; BTI, PAC). The set-up is chosen from the startup
#      objects' own notes: when crt1.o, crti.o, crtbegin.o and the rest all declare BTI and PAC,
#      the normal links of claims 4-6 are checked the same way, the AND taken over every
#      relocatable input ld's --trace --trace lists (the drivers' objects, the startup objects,
#      the archive members it selected, not whole archives); otherwise (Ubuntu 24.04's, the Arm GNU toolchain's)
#      the marked links are -nostdlib (bti_start.S, the static images of claim 3, and -shared
#      libraries of the generated objects).
#   3. BTI (BTYPE enforcement, PROT_BTI; where HWCAP2_BTI is set): in a -nostdlib -static image
#      of every input marked (bti_driver.c), the generated functions called through pointers
#      (blr: bti c and paciasp entries; the two sets' leaves give different results, so each
#      call shows its target), their table dispatches (br x2, BTYPE 11, the only indirect
#      branch of each linked switch: the bti j cases; the default arm
#      is reached by the bounds check's b.hs, a direct branch) and their br x16 tail calls (bti c
#      and paciasp entries) run. The negative controls, the same image with one pad taken out
#      (control.py: hb_leaf's bti c, case 2's bti j, hp_leaf's paciasp), fault with SIGILL
#      exactly at the padless instruction: called through a pointer, by each set's br x16 tail
#      call, and by the dispatch. Without HWCAP2_BTI the image runs but the claim is not run.
#   4. PAC (the real PAC, FPAC, the keys; where HWCAP_PACA is set): pac_driver.c, linked with
#      the --pac-ret objects (autiasp; ret, and retaa) per code model: the PAC field contains bit
#      54; flipping bit 54 of the saved signed x30 faults as the ID fields (APA, API or APA3)
#      predict, at 8 stack depths: SIGILL at the autiasp under FPAC and at the retaa under
#      FPACCOMBINE (else SIGSEGV). Without HWCAP_PACA, the hint-only path: the same --pac-ret
#      program runs correctly, and retaa is UNDEFINED (SIGILL at it); the flips are not run.
#      The driver's check count must be the exact one for its path (pac_checks).
#   5. Stack smashing (glibc's guard and handler): sp_driver.c per code model, with glibc's
#      __stack_chk_fail (SIGABRT, "stack smashing detected") and with the driver's own (exit 42),
#      without and with a frame pointer (x29 at the probe shows which: the driver's, or the
#      function's own frame record linked to it), and in a dynamic frame (sp_copy_d: a live
#      block below the buffer, the probe called with sp exactly at the block, captured before
#      the probe's prologue, the canary at exactly x29 - 8); the check count must be 2 G + 6
#      per function, for the canary gap G (32 <= G < 48) each of the three reports. The negative
#      controls (control.py, glibc's handler) are sp_copy_d without its failure call
#      (nocheck-d: exactly its two overflows fail, the G + 1 copy's child returning normally to
#      _exit(0), the 64-byte one not killed by glibc's abort) and with its canary moved to
#      x29 - 16 (moveslot-d: its layout passes, gap reported, and exactly its guard check fails,
#      the word read from x29 - 8 not the guard), and with its block freed (sp reset to the body
#      base) after the probe and before the copy (freeblock-d: exactly its G + 1 copies fail, each
#      run with sp off the block), and with sp moved for the first byte of its copy only
#      (earlysp-d: exactly its G copies of 1..G bytes fail, each by the OR of its per-byte sp
#      differences alone, the sample before the copy and sp_copied's sp both the block); each
#      run must exit 1 with exactly those failures, the other
#      functions passing. Every copy that does not overflow (len 0..G), in every function, must
#      run with sp where the probe saw it (the block in sp_copy_d, the buffer in the static
#      frames); the overflowing ones are checked for the handler's signal or exit and stderr.
#   6. Unwinding through signed frames (libgcc, as's CFI): the dynamic-stack harness's
#      functions, signed (a64-dynstack-gen SEED MODEL DIR adjacent|combined), linked with its
#      driver and trampoline per code model; the linked dyn_unwind must return in the form asked
#      for (retaa, or autiasp; ret), and its 10 unwinding cases (driver mode unwind) must all
#      pass. On a PAC CPU the control without `.cfi_negate_ra_state` must fail every case at the
#      unwinding probe (libgcc then reads the signed x30 as the return address): all 10, none
#      failing another check, in one of up to 3 runs (a zero PAC, about 1 in 128, lets a call
#      path's 5 cases pass; each run has new keys, and no run may fail another check), each failing an unwind assertion or
#      faulting inside _Unwind_Backtrace or backtrace(). The retaa form is not run
#      without HWCAP_PACA (UNDEFINED there), nor the control (the hints are nops).
# Prints the claims x profiles table, then "a64-hardening: ok" when every claim passed where it
# ran and every `max` profile ran every claim.
set -uo pipefail
export LC_ALL=C
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
if [ -n "${LXA_A64_EXTRA_BIN:-}" ] && [ -z "${LXA_A64_HARDEN_INNER:-}" ]; then
  abs=""
  for d in $LXA_A64_EXTRA_BIN; do
    a=$(cd "$d" 2>/dev/null && pwd -P) ||
      { echo "a64-hardening: LXA_A64_EXTRA_BIN: no directory $d"; exit 2; }
    for t in as ld; do
      [ -x "$a/$t" ] || { echo "a64-hardening: LXA_A64_EXTRA_BIN: no executable $a/$t"; exit 2; }
    done
    abs="$abs $a"
  done
  st=0
  LXA_A64_HARDEN_INNER=1 "$self" "$@" || st=$?
  for d in $abs; do
    s=0; LXA_A64_HARDEN_INNER=1 LXA_A64_HARDEN_DIR="$d" PATH="$d:$PATH" "$self" "$@" || s=$?
    [ $s -gt $st ] && st=$s
  done
  exit $st
fi
cd "$(dirname "$0")/../../.."
read -r -a ex <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "a64-hardening: on $(uname -m), set LXA_EXEC to an AArch64 emulator" \
    "(e.g. qemu-aarch64 -L SYSROOT)"
  exit 2
fi
B=()
[ -n "${LXA_A64_HARDEN_DIR:-}" ] && B=("-B$LXA_A64_HARDEN_DIR/")
cc() { gcc ${B[@]+"${B[@]}"} "$@"; }
if [ -n "${LXA_A64_HARDEN_DIR:-}" ]; then
  for t in as ld; do
    got=$(cc -print-prog-name="$t")
    [ "$got" = "$LXA_A64_HARDEN_DIR/$t" ] ||
      { echo "a64-hardening: gcc's $t is $got, not $LXA_A64_HARDEN_DIR/$t"; exit 2; }
  done
fi
lake build a64-hardening-gen a64-dynstack-gen >/dev/null || { echo "a64-hardening: build failed"; exit 2; }
bin=$PWD/.lake/build/bin
dir=$PWD/tests/aarch64/hardening
dyn=$PWD/tests/aarch64/dynstack
tmp=$(mktemp -d) && [ -n "$tmp" ] && [ -d "$tmp" ] ||
  { echo "a64-hardening: cannot create a scratch directory (TMPDIR ${TMPDIR:-unset})"; exit 2; }
trap 'rm -rf "$tmp"' EXIT
ulimit -c 0 # QEMU writes a core file for a guest that dies of a signal
timeout_s=${LXA_A64_HARDEN_TIMEOUT:-300}
if [ -n "${LXA_EXEC:-}" ]; then
  read -r -a profiles <<< "${LXA_A64_QEMU_CPUS:-max cortex-a57}"
  how=emulated
else
  profiles=(native); how=native
fi
[ ${#profiles[@]} -gt 0 ] || { echo "a64-hardening: LXA_A64_QEMU_CPUS names no CPU"; exit 2; }
echo "a64-hardening: profiles ${profiles[*]} ($how)"
echo "as: $(command -v as): $(as --version | head -1)"
echo "ld for gcc: $(cc -print-prog-name=ld): $($(cc -print-prog-name=ld) --version | head -1)"
echo "gcc: $(command -v gcc)${B[*]:+ ${B[*]}}: $(gcc --version | head -1)"

fail=0
bad() { echo "FAIL: $*"; fail=1; }
declare -A res
# note CLAIM PROFILE RESULT: record a claim's result in a profile ("ok", "not run (...)",
# "FAIL"); a FAIL is never overwritten.
note() { [ "${res[$1,$2]:-}" = FAIL ] || res[$1,$2]=$3; }
claimfail() { bad "claim $1 ($2): ${*:3}"; res[$1,$2]=FAIL; }
# The CPU-independent claims hold in every profile once checked.
static_fail() { bad "claim $1: ${*:2}"; for p in "${profiles[@]}"; do res[$1,$p]=FAIL; done; }

# run PROFILE CMD...: run an AArch64 program in a profile; output in $tmp/out, status in $st.
run() {
  local p=$1; shift
  local cpu=(); [ "$p" = native ] || cpu=(-cpu "$p")
  st=0
  timeout "$timeout_s" ${ex[@]+"${ex[@]}"} ${cpu[@]+"${cpu[@]}"} "$@" > "$tmp/out" 2>&1 || st=$?
  [ $st -eq 124 ] && echo "  timed out after $timeout_s s: $*"
  return 0
}

# features FILE: the AArch64 feature property `readelf -n` prints ("BTI, PAC", ...; "none").
features() {
  local f; f=$(readelf -n "$1" 2>/dev/null | sed -n 's/^ *Properties: AArch64 feature: //p' | head -1)
  echo "${f:-none}"
}
# and_of FILE...: the AND of the files' feature sets, as readelf prints a set.
and_of() {
  local f out=""
  for b in BTI PAC GCS; do
    local all=1
    for f in "$@"; do [[ ", $(features "$f"), " == *", $b, "* ]] || all=0; done
    [ $all = 1 ] && out="${out:+$out, }$b"
  done
  echo "${out:-none}"
}
n_obj=0; n_bin=0
gnu_stack_obj() {
  local fl
  n_obj=$((n_obj + 1))
  # Name Type Address Off Size ES [Flg] Lk Inf Al, after the index.
  fl=$(readelf -SW "$1" | sed -E 's/^ *\[ *[0-9]+\] //' | awk '$1 == ".note.GNU-stack" {
      print (NF == 10 ? $7 : "none"); f = 1 } END { if (!f) print "missing" }')
  [ "$fl" != missing ] && [[ $fl != *X* ]] || static_fail 1 "$1: .note.GNU-stack ${fl:-}"
}
gnu_stack_bin() {
  local fl
  n_bin=$((n_bin + 1))
  fl=$(readelf -lW "$1" | awk '$1 == "GNU_STACK" { s = ""; for (i = 7; i < NF; i++) s = s $i; print s; f = 1 }
    END { if (!f) print "missing" }')
  [ "$fl" = RW ] || static_fail 1 "$1: GNU_STACK $fl, expected RW"
}
# out_note OUT WANT: claim 2 on a linked output: its AArch64 feature property is WANT with one
# PT_GNU_PROPERTY segment, or, for WANT none, no .note.gnu.property section and no
# PT_GNU_PROPERTY.
out_note() {
  local o=$1 want=$2 got gp
  got=$(features "$o")
  gp=$(readelf -lW "$o" | grep -c GNU_PROPERTY)
  if [ "$want" = none ]; then
    [ "$got" = none ] && [ "$gp" = 0 ] && ! readelf -SW "$o" | grep -q '\.note\.gnu\.property' ||
      static_fail 2 "$o: AArch64 feature '$got', $gp PT_GNU_PROPERTY; expected no note"
  else
    [ "$got" = "$want" ] && [ "$gp" = 1 ] ||
      static_fail 2 "$o: AArch64 feature '$got', $gp PT_GNU_PROPERTY; expected '$want' and one"
  fi
}
# link_note OUT WANT INPUT...: claim 2 on a link: WANT is the stated (absolute) result, which the
# relocatable inputs' AND must also give, and OUT's note must be (out_note). Claim 1 on OUT too.
link_note() {
  local o=$1 want=$2; shift 2
  local a; a=$(and_of "$@")
  [ "$a" = "$want" ] || static_fail 2 "$o: the inputs' AND is '$a', expected '$want'"
  out_note "$o" "$want"
  echo "  $(basename "$o"): $(features "$o") (expected $want; the inputs' AND: $a)"
  gnu_stack_bin "$o"
}

# --- Generation, objects (claims 1 and 2) ---------------------------------------------------
g=$tmp/gen
"$bin/a64-hardening-gen" "$g" || { echo "a64-hardening: a64-hardening-gen failed"; exit 1; }
models=(nonpic pie pic)
for cm in "${models[@]}"; do
  for sg in adjacent combined; do
    "$bin/a64-dynstack-gen" 1 "$cm" "$g/dyn-$sg-$cm" "$sg" ||
      { echo "a64-hardening: a64-dynstack-gen 1 $cm $sg failed"; exit 1; }
    cp "$g/dyn-$sg-$cm/dyn.s" "$g/dyn-$sg-$cm.s"
    echo "dyn-$sg-$cm none" >> "$g/masks.txt"
  done
done
while read -r name mask; do
  if ! as --fatal-warnings -o "$g/$name.o" "$g/$name.s" 2> "$g/as.err"; then
    static_fail 1 "as rejects $name.s: $(head -3 "$g/as.err")"; continue
  fi
  gnu_stack_obj "$g/$name.o"
  got=$(features "$g/$name.o")
  [ "$got" = "$mask" ] || static_fail 2 "$name.o: AArch64 feature '$got', check gave '$mask'"
  if [ "$mask" = none ] && readelf -SW "$g/$name.o" | grep -q '\.note\.gnu\.property'; then
    static_fail 2 "$name.o: a .note.gnu.property without a bit"
  fi
done < "$g/masks.txt"
echo "objects: $(wc -l < "$g/masks.txt") assembled; notes as check gave them: $(awk '{ $1 = ""; print }' "$g/masks.txt" | sort | uniq -c | tr -s ' \n' ' ')"

# The startup objects' notes choose the set-up of the marked links.
startup=(crt1.o Scrt1.o crti.o crtn.o crtbegin.o crtend.o crtbeginS.o crtendS.o)
crt_marked=1
for f in "${startup[@]}"; do
  p=$(cc -print-file-name="$f")
  n=$(features "$p")
  echo "startup object $p: $n"
  [[ ", $n, " == *", BTI, "* && ", $n, " == *", PAC, "* ]] || crt_marked=0
done
if [ $crt_marked = 1 ]; then
  echo "set-up: the startup objects declare BTI and PAC: normal links are checked for the AND"
else
  echo "set-up: some startup object lacks BTI or PAC: the marked links are -nostdlib"
fi

cflags=(-O1 -Wall -Wextra -Werror -mbranch-protection=standard)
ff=(-ffreestanding -fno-builtin -fno-tree-loop-distribute-patterns -fno-stack-protector)
cc "${cflags[@]}" "${ff[@]}" -fno-pie -c "$dir/bti_driver.c" -o "$g/bti_driver.o" &&
  cc -c "$dir/bti_start.S" -o "$g/bti_start.o" &&
  cc -O1 -mbranch-protection=none -fPIC -c "$dir/cf_none.c" -o "$g/cf_none.o" ||
  { echo "a64-hardening: cannot build the drivers"; exit 1; }
# The unmarked object of the AND's negative case must itself have no note.
[ "$(features "$g/cf_none.o")" = none ] && ! readelf -SW "$g/cf_none.o" | grep -q '\.note\.gnu\.property' ||
  static_fail 2 "cf_none.o: a .note.gnu.property ('$(features "$g/cf_none.o")'); it must have none"

# --- Links (claims 1 and 2), and the images and programs of claims 3-6 ----------------------
# offset OBJ FN INSN: the offset in OBJ's function FN of its first instruction INSN.
offset() {
  local s a
  read -r s a < <(objdump -d --no-show-raw-insn "$1" | awk -v f="<$2>:" -v i="$3" '
    $2 == f { s = $1; on = 1; next }
    on && /^[0-9a-f]+ </ { on = 0 }
    on && $2 == i { a = $1; sub(":", "", a); print s, a; exit }')
  [ -n "${a:-}" ] && printf '0x%x\n' $((16#$a - 16#$s))
}
# image OUT OBJ...: a -nostdlib -static image of bti_start.o, the BTI driver and OBJ...
image() {
  local o=$1; shift
  cc -nostdlib -static -no-pie -o "$o" "$@" "$g/bti_start.o" "$g/bti_driver.o" 2> "$o.err" ||
    { echo "cannot link $o:"; head -5 "$o.err"; return 1; }
}
# prog CM OUT C-SOURCE FLAGS... -- OBJ...: a glibc program of the C source and the objects, as
# code model CM (pic: the objects in the shared library OUT.so, loaded by a PIE). A FLAG naming a
# .S file is another source. Each source is compiled to its own object first, so the link's
# relocatable inputs are files run.sh can read; ld's --trace, given twice so that it also lists
# the archive members it selects, of the link that holds the objects (the shared library under
# pic) lists them in OUT.trace.
prog() {
  local cm=$1 o=$2; shift 2
  local fl=() srcs=() ins=() objs=() pf=() i=0 x
  srcs=("$1"); shift
  while [ "$1" != -- ]; do case $1 in *.S) srcs+=("$1") ;; *) fl+=("$1") ;; esac; shift; done
  shift; objs=("$@")
  case $cm in nonpic) pf=(-fno-pie) ;; *) pf=(-fPIE) ;; esac
  for x in "${srcs[@]}"; do
    cc "${cflags[@]}" "${fl[@]}" "${pf[@]}" -c "$x" -o "$o.in$i.o" 2> "$o.err" ||
      { echo "cannot compile $x for $o:"; head -5 "$o.err"; return 1; }
    ins+=("$o.in$i.o"); i=$((i + 1))
  done
  case $cm in
    nonpic) cc "${cflags[@]}" "${fl[@]}" -no-pie -Wl,--trace,--trace -o "$o" "${ins[@]}" "${objs[@]}" > "$o.trace" ;;
    pie) cc "${cflags[@]}" "${fl[@]}" -pie -Wl,-z,text -Wl,--trace,--trace -o "$o" "${ins[@]}" "${objs[@]}" \
      > "$o.trace" ;;
    pic) cc -shared -Wl,-z,text -Wl,--trace,--trace -o "$o.so" "${objs[@]}" > "$o.trace" &&
      cc "${cflags[@]}" "${fl[@]}" -pie -rdynamic -Wl,-z,text -o "$o" "${ins[@]}" "$o.so" \
        -Wl,-rpath,"$(dirname "$o")" ;;
  esac 2> "$o.err" || { echo "cannot link $o:"; head -5 "$o.err"; return 1; }
}
# trace_and TRACE: "N SET": the number of relocatable inputs ld's --trace --trace lists (objects,
# and the archive members it selected, "(ARCHIVE)MEMBER" or "ARCHIVE(MEMBER)", extracted to read
# their notes) and the AND of their feature sets. A bare archive line is not an input: only its
# selected members are; shared objects and linker scripts are not relocatable and are skipped.
trace_and() {
  local t=$1 x=$1.in l f m n=0 files=()
  mkdir -p "$x"
  while IFS= read -r l; do
    m=""
    if [[ $l =~ ^\((.+)\)(.+)$ ]]; then f=${BASH_REMATCH[1]}; m=${BASH_REMATCH[2]}
    elif [[ $l =~ ^(.+\.a)\((.+)\)$ ]]; then f=${BASH_REMATCH[1]}; m=${BASH_REMATCH[2]}
    else f=$l; fi
    [ -f "$f" ] || continue
    if [ -n "$m" ]; then
      n=$((n + 1)); ar p "$f" "$m" > "$x/$n.o" 2>/dev/null || continue; f=$x/$n.o
    elif [[ "$(head -c 7 "$f")" == '!<arch>' || "$(head -c 7 "$f")" == '!<thin>' ]]; then
      continue
    fi
    readelf -h "$f" 2>/dev/null | grep -q '^ *Type: *REL ' && files+=("$f")
  done < "$t"
  echo "${#files[@]} $(and_of "${files[@]}")"
}
# prog_checks CM OUT WANT: every output linked from the objects (claim 1); when the startup
# objects are marked, the normal link's note (claim 2): WANT, which the AND over every
# relocatable input ld read (the driver's objects, the startup objects, archive members:
# trace_and) must also give, checked as out_note checks a -nostdlib link.
prog_checks() {
  local cm=$1 o=$2 want=$3
  gnu_stack_bin "$o"
  [ "$cm" = pic ] && gnu_stack_bin "$o.so"
  if [ $crt_marked = 1 ]; then
    # The output holding the objects: the shared library under pic.
    local out=$o; [ "$cm" = pic ] && out=$o.so
    local n w; read -r n w <<< "$(trace_and "$o.trace")"
    [ "$n" -gt 0 ] && [ "$w" = "$want" ] ||
      static_fail 2 "$out: the AND of its $n relocatable inputs is '$w', expected '$want'"
    out_note "$out" "$want"
    echo "  ${out#"$g"/}: $(features "$out") (a normal link; expected $want; the AND of its $n inputs: $w)"
  fi
}
# branches OUT FN: FN's indirect branches (br, blr, braa, ...) in the linked OUT, one per line.
branches() {
  objdump -d --no-show-raw-insn "$1" | awk -v f="<$2>:" '
    $2 == f { on = 1; next }
    on && /^[0-9a-f]+ </ { on = 0 }
    on && $1 ~ /:$/ && $2 ~ /^(br|blr|bra|blra)/ { print $2, $3 }'
}
# ret_form OUT FN: how FN returns in the linked OUT: "retaa" (paciasp at entry, every return a
# retaa), "autiasp; ret" (paciasp at entry, every ret right after an autiasp), else "other ...".
ret_form() {
  objdump -d --no-show-raw-insn "$1" | awk -v f="<$2>:" '
    $2 == f { on = 1; first = 1; next }
    on && /^[0-9a-f]+ </ { on = 0 }
    on && NF >= 2 && $1 ~ /:$/ {
      i = $2
      if (first) { entry = i; first = 0 }
      if (i == "retaa") nra++
      if (i == "autiasp") naut++
      if (i == "ret") { nret++; if (prev != "autiasp") bare++ }
      prev = i
    }
    END {
      if (entry == "paciasp" && nra > 0 && naut == 0 && nret == 0) print "retaa"
      else if (entry == "paciasp" && nret > 0 && bare == 0 && nra == 0) print "autiasp; ret"
      else printf "other (entry %s, %d retaa, %d autiasp, %d ret, %d without autiasp)\n", entry, nra, naut, nret, bare
    }'
}

declare -A built
for cm in "${models[@]}"; do
  echo "--- $cm"
  o=$g/$cm
  # Claim 3's image, and claim 2 on it, with the C object and without.
  if image "$o-bti" "$g/bti-$cm.o" "$g/bp-$cm.o"; then
    built[bti,$cm]=1
    # Claim 3's dispatch: each linked switch's only indirect branch is br x2 (BTYPE 11; x16 or
    # x17 would give BTYPE 01, which bti j accepts too).
    for f in hb_switch hp_switch; do
      bs=$(branches "$o-bti" "$f" | tr '\n' ';')
      if [ "$bs" = "br x2;" ]; then echo "  ${cm}-bti: $f dispatches by br x2"
      else static_fail 3 "$o-bti: $f's indirect branches are '$bs', expected exactly br x2"; built[bti,$cm]=""; fi
    done
    link_note "$o-bti" BTI "$g/bti-$cm.o" "$g/bp-$cm.o" "$g/bti_start.o" "$g/bti_driver.o"
  else static_fail 3 "linking the $cm image"; fi
  image "$o-cfnone" "$g/bti-$cm.o" "$g/bp-$cm.o" "$g/cf_none.o" &&
    link_note "$o-cfnone" none "$g/bti-$cm.o" "$g/bp-$cm.o" "$g/bti_start.o" "$g/bti_driver.o" \
      "$g/cf_none.o" || static_fail 2 "linking the $cm image with cf_none.o"
  for k in nopad-entry nopad-case; do
    python3 -I "$dir/control.py" "$g/bti-$cm.s" "$k" > "$g/bti-$cm-$k.s" &&
      as --fatal-warnings -o "$g/bti-$cm-$k.o" "$g/bti-$cm-$k.s" &&
      image "$o-$k" "$g/bti-$cm-$k.o" "$g/bp-$cm.o" && built[$k,$cm]=1 ||
      static_fail 3 "the $k control ($cm)"
  done
  k=nopad-hpentry
  python3 -I "$dir/control.py" "$g/bp-$cm.s" "$k" > "$g/bp-$cm-$k.s" &&
    as --fatal-warnings -o "$g/bp-$cm-$k.o" "$g/bp-$cm-$k.s" &&
    image "$o-$k" "$g/bti-$cm.o" "$g/bp-$cm-$k.o" && built[$k,$cm]=1 ||
    static_fail 3 "the $k control ($cm)"
  # Claim 2 on shared libraries of the generated objects alone. The cf_none.o control is the
  # {bp, bpc} baseline's exact inputs plus cf_none.o, so cf_none.o is the only difference.
  if [ "$cm" = pic ]; then
    for set in "BTI,_PAC bp bpc" "BTI bti bp" "PAC pac bp" "none pac bti" "none bp bpc cf_none"; do
      read -r -a s <<< "$set"; want=${s[0]//_/ }; s=("${s[@]:1}"); set=${s[*]}
      objs=(); for x in "${s[@]}"; do
        [ "$x" = cf_none ] && objs+=("$g/cf_none.o") || objs+=("$g/$x-pic.o"); done
      lib=$g/lib${set// /-}.so
      cc -shared -nostdlib -Wl,-z,text -o "$lib" "${objs[@]}" 2> "$lib.err" &&
        link_note "$lib" "$want" "${objs[@]}" || static_fail 2 "linking $lib: $(head -3 "$lib.err")"
    done
  fi
  # Claim 4's program.
  oa=$(offset "$g/bp-$cm.o" hp_flip autiasp); orr=$(offset "$g/bpc-$cm.o" hc_flip retaa)
  if [ -n "$oa" ] && [ -n "$orr" ] && prog "$cm" "$o-pac" "$dir/pac_driver.c" -- "$g/bp-$cm.o" "$g/bpc-$cm.o"; then
    built[pac,$cm]="$oa $orr"
    prog_checks "$cm" "$o-pac" "BTI, PAC"
  else static_fail 4 "building the $cm PAC program (autiasp at '$oa', retaa at '$orr')"; fi
  # Claim 5's programs.
  for own in 0 1; do
    d=(); [ $own = 1 ] && d=(-DOWN_CHK_FAIL)
    # Frame pointers in the driver: sp_observe reads its caller's x29 from its frame record.
    if prog "$cm" "$o-sp$own" "$dir/sp_driver.c" -fno-omit-frame-pointer -mno-omit-leaf-frame-pointer \
        ${d[@]+"${d[@]}"} -- "$g/prot-$cm.o"; then
      built[sp$own,$cm]=1
      prog_checks "$cm" "$o-sp$own" "BTI, PAC"
    else static_fail 5 "building the $cm stack-smashing program ($own)"; fi
  done
  # Claim 5's negative controls, with glibc's handler.
  for k in nocheck-d moveslot-d freeblock-d earlysp-d; do
    python3 -I "$dir/control.py" "$g/prot-$cm.s" "$k" > "$g/prot-$cm-$k.s" &&
      as --fatal-warnings -o "$g/prot-$cm-$k.o" "$g/prot-$cm-$k.s" &&
      prog "$cm" "$o-sp-$k" "$dir/sp_driver.c" -fno-omit-frame-pointer -mno-omit-leaf-frame-pointer \
        -- "$g/prot-$cm-$k.o" && built[sp-$k,$cm]=1 ||
      static_fail 5 "the $k control ($cm)"
  done
  # Claim 6's programs, signed; and the control without .cfi_negate_ra_state.
  for sg in adjacent combined; do
    for k in "" -nonegate; do
      w=$g/run-$sg-$cm$k; mkdir -p "$w"; cp "$g/dyn-$sg-$cm/dyn_cases.h" "$w/"
      if [ -z "$k" ]; then cp "$g/dyn-$sg-$cm.o" "$w/dyn.o"
      else python3 -I "$dir/control.py" "$g/dyn-$sg-$cm.s" nonegate > "$w/dyn.s" &&
        as --fatal-warnings -o "$w/dyn.o" "$w/dyn.s" || { static_fail 6 "control $w"; continue; }; fi
      if prog "$cm" "$w/test" "$dyn/driver.c" -rdynamic -I"$w" "$dyn/trampoline.S" -- "$w/dyn.o"; then
        # The linked dyn_unwind returns in the form asked for.
        wf="autiasp; ret"; [ "$sg" = combined ] && wf=retaa
        lo=$w/test; [ "$cm" = pic ] && lo=$w/test.so
        rf=$(ret_form "$lo" dyn_unwind)
        if [ "$rf" = "$wf" ]; then
          built[dyn$k,$sg,$cm]=1
          [ -z "$k" ] && echo "  ${lo#"$g"/}: dyn_unwind returns by $rf"
        else static_fail 6 "$lo: dyn_unwind returns by '$rf', expected '$wf'"; fi
        [ -z "$k" ] && prog_checks "$cm" "$w/test" none
      else static_fail 6 "building $w"; fi
    done
  done
done
echo "claim 1: .note.GNU-stack checked on $n_obj objects, GNU_STACK on $n_bin links"
for c in 1 2; do for p in "${profiles[@]}"; do note $c "$p" ok; done; done

# --- Runs (claims 3-6), per profile ---------------------------------------------------------
# The drivers' check counts: bti_driver.c's run_set, 4 values x 4 calls + 9 dispatches, for
# the sets hb and hp; pac_driver.c's 22 common checks, then without HWCAP_PACA the retaa one,
# with it the ID fields, the field, hc_flip(0) and 2 x 8 flips (and xpaci's strip, emulated).
bti_checks=50
pac_checks() { if [ "$1" = 0 ]; then echo 23; elif [ $how = emulated ]; then echo 42; else echo 41; fi; }
clean_unwind='^unwind: ([0-9]+) cases, 0 failed only unwind assertions with the blocks live, 0 failed another check, 0 faulted$'
for p in "${profiles[@]}"; do
  echo "--- profile $p"
  paca=""; btibit=""
  for cm in "${models[@]}"; do
    o=$g/$cm
    # Claim 3.
    if [ -n "${built[bti,$cm]:-}" ]; then
      run "$p" "$o-bti" run
      hw=$(grep '^hwcap: ' "$tmp/out"); line=$(tail -n 1 "$tmp/out")
      b=$(sed -n 's/^hwcap: PACA=[01] BTI=\([01]\)$/\1/p' <<< "$hw")
      paca=$(sed -n 's/^hwcap: PACA=\([01]\) .*/\1/p' <<< "$hw"); btibit=$b
      if [ $st -ne 0 ] || [ -z "$b" ] || [ "$line" != "bti: $bti_checks checks, 0 failures" ]; then
        claimfail 3 "$p" "$cm image: exit $st: $line"; grep '^FAIL' "$tmp/out" | head -5
      elif [ "$b" = 0 ]; then
        echo "  $cm: the image runs; $line; HWCAP2_BTI = 0: claim 3 not run"
        note 3 "$p" "not run (HWCAP2_BTI = 0)"
      else
        echo "  $cm: guarded image: $line"
        nm "$o-nopad-entry" > "$tmp/nm"
        leaf=$(awk '$3 == "hb_leaf" { print "0x" $1 }' "$tmp/nm" | sed 's/^0x0*/0x/')
        nm "$o-nopad-hpentry" > "$tmp/nm"
        hpleaf=$(awk '$3 == "hp_leaf" { print "0x" $1 }' "$tmp/nm" | sed 's/^0x0*/0x/')
        case2=$(objdump -d --no-show-raw-insn "$o-nopad-case" | awk '
          /<hb_switch>:/ { on = 1; next } on && /^[0-9a-f]+ </ { on = 0 }
          on && $2 == "mov" && $3 == "x0," && $4 == "#0x72" { a = $1; sub(":", "", a); print "0x" a; exit }' |
          sed 's/^0x0*/0x/')
        ok3=1
        for c in "nopad-entry leaf 5 $leaf" "nopad-entry tail 5 $leaf" "nopad-case switch 2 $case2" \
            "nopad-hpentry hpleaf 5 $hpleaf" "nopad-hpentry hptail 5 $hpleaf"; do
          read -r k f a want <<< "$c"
          run "$p" "$o-$k" fault "$f" "$a"
          line=$(tail -n 1 "$tmp/out")
          if [ $st -eq 3 ] && [ -n "$want" ] && [ "$line" = "fault: signal 4 pc $want" ]; then
            echo "  $cm: control $k ($f): SIGILL at the padless instruction $want"
          else
            claimfail 3 "$p" "$cm: control $k ($f): exit $st: $line (want SIGILL at '$want')"; ok3=0
          fi
        done
        [ $ok3 = 1 ] && note 3 "$p" ok
      fi
    fi
    # Claim 4.
    if [ -n "${built[pac,$cm]:-}" ]; then
      read -r oa orr <<< "${built[pac,$cm]}"
      run "$p" "$o-pac" "$how" "$oa" "$orr"
      line=$(tail -n 1 "$tmp/out")
      pa=$(sed -n 's/^hwcap: PACA=\([01]\) .*/\1/p' "$tmp/out")
      flips=$(grep '^pac: flips' "$tmp/out")
      # The named gate profiles' outcomes; other CPUs follow their ID fields.
      case $p in
        max) want_flips="pac: flips run (FPAC, FPACCOMBINE)" ;;
        cortex-a57) want_flips="pac: flips not run (no HWCAP_PACA): the hint-only path" ;;
        native) want_flips=${LXA_A64_NATIVE_PAC_FLIPS:+"pac: flips run ($LXA_A64_NATIVE_PAC_FLIPS)"} ;;
        *) want_flips="" ;;
      esac
      if [ $st -ne 0 ] || [ -z "$pa" ] || [ "$line" != "pac: $(pac_checks "$pa") checks, 0 failures" ]; then
        claimfail 4 "$p" "$cm: exit $st: $line (want $(pac_checks "${pa:-0}") checks)"; grep '^FAIL' "$tmp/out" | head -5
      elif [ -n "$want_flips" ] && [ "$flips" != "$want_flips" ]; then
        claimfail 4 "$p" "$cm: '$flips', but the $p profile must give '$want_flips'"
      elif [ "$pa" = 1 ] && [[ $flips == "pac: flips run ("* ]]; then
        echo "  $cm: PAC: $(grep '^hwcap: ' "$tmp/out"); $(grep '^pac: flips' "$tmp/out"); $line"
        note 4 "$p" ok
      elif [ "$pa" = 1 ]; then
        claimfail 4 "$p" "$cm: HWCAP_PACA set but '$flips'"
      else
        echo "  $cm: PAC: the hint-only path runs, retaa UNDEFINED; $line"
        note 4 "$p" "not run (no HWCAP_PACA; the hint-only path ok)"
      fi
    fi
    # Claim 5.
    for own in 0 1; do
      [ -n "${built[sp$own,$cm]:-}" ] || continue
      run "$p" "$o-sp$own"
      line=$(tail -n 1 "$tmp/out")
      # 2 G + 6 checks per function of gap G: the layout and the guard at the probe, 2 per copy
      # of len 0..G, 2 overflows; all three functions observed validly, with 32 <= G < 48.
      want=0; ng=0
      while read -r fn gg; do
        [ "$gg" -ge 32 ] && [ "$gg" -lt 48 ] && want=$((want + 2 * gg + 6)) && ng=$((ng + 1))
      done < <(sed -n 's/^sp: \(sp_copy_[sfd]\) gap \([0-9][0-9]*\)$/\1 \2/p' "$tmp/out")
      if [ $st -eq 0 ] && [ $ng = 3 ] && [ "$line" = "sp: $want checks, 0 failures" ]; then
        echo "  $cm: stack smashing ($([ $own = 1 ] && echo "own handler, exit 42" || echo "glibc's handler, SIGABRT")): $line"
        note 5 "$p" ok
      else claimfail 5 "$p" "$cm ($own): exit $st: $line ($ng valid gaps, want $want checks)"; grep '^FAIL' "$tmp/out" | head -5; fi
    done
    # The controls: exactly sp_copy_d's overflows fail (nocheck-d; the G + 1 copy's child
    # returns normally, status 0, and the 64-byte one is not killed by glibc's abort); exactly
    # its guard check, its layout passing and the word read from the slot not the guard
    # (moveslot-d, whose copies are then skipped); or exactly its G + 1 copies, each run with
    # sp back at the body base (freeblock-d: the block freed after the probe); or exactly its
    # G copies of 1..G bytes, by the OR of the per-byte sp differences alone, the sample before
    # the copy and sp_copied's sp both the block (earlysp-d: sp moved for the first byte only;
    # the copy of 0 bytes has no byte to copy). sp_copy_s and
    # sp_copy_f pass, with their 2 G + 6 checks.
    for k in nocheck-d moveslot-d freeblock-d earlysp-d; do
      [ -n "${built[sp-$k,$cm]:-}" ] || continue
      run "$p" "$o-sp-$k"
      line=$(tail -n 1 "$tmp/out")
      want=0; ng=0; gd=""
      while read -r fn gg; do
        if [ "$fn" = sp_copy_d ]; then gd=$gg
        elif [ "$gg" -ge 32 ] && [ "$gg" -lt 48 ]; then want=$((want + 2 * gg + 6)) ng=$((ng + 1)); fi
      done < <(sed -n 's/^sp: \(sp_copy_[sfd]\) gap \([0-9][0-9]*\)$/\1 \2/p' "$tmp/out")
      fails=$(grep '^FAIL: ' "$tmp/out")
      ok=1
      case $k in
        nocheck-d)
          [ -n "$gd" ] && want=$((want + 2 * gd + 6))
          fails=$(echo "$fails" | sed '2s/ (status .*//')
          wantf="FAIL: sp_copy_d(len=$((${gd:-0} + 1))): child not killed by glibc's stack-smashing abort (status 0, stderr '')
FAIL: sp_copy_d(len=64): child not killed by glibc's stack-smashing abort"
          wantl="sp: $want checks, 2 failures"
          what="two overflows (G + 1: status 0)" ;;
        moveslot-d)
          want=$((want + 2))
          # The word read from x29 - 8 itself must differ from the guard.
          re='^FAIL: sp_copy_d: the canary slot at buffer \+ [0-9]+ holds (0|0x[0-9a-f]+) \(passed (0|0x[0-9a-f]+)\), not __stack_chk_guard (0x[0-9a-f]+)$'
          if [[ $fails =~ $re ]] && [ "${BASH_REMATCH[1]}" != "${BASH_REMATCH[3]}" ]; then
            what="guard check (layout ok; the slot holds ${BASH_REMATCH[1]}, not the guard)"
          else ok=0; fi
          fails=$(echo "$fails" | sed 's/ holds .*//')
          wantf="FAIL: sp_copy_d: the canary slot at buffer + ${gd:-?}"
          wantl="sp: $want checks, 1 failures" ;;
        freeblock-d)
          [ -n "$gd" ] && want=$((want + 2 * gd + 6))
          fails=$(echo "$fails" | sed 's/: the copy ran with sp .*, not the block .*/: sp moved/')
          wantf=$(for ((l = 0; l <= ${gd:-0}; l++)); do echo "FAIL: sp_copy_d(len=$l): sp moved"; done)
          wantl="sp: $want checks, $((${gd:-0} + 1)) failures"
          what="$((${gd:-0} + 1)) copies (run with sp off the block)" ;;
        earlysp-d)
          [ -n "$gd" ] && want=$((want + 2 * gd + 6))
          re='^FAIL: sp_copy_d\(len=([0-9]+)\): the copy ran with sp (0x[0-9a-f]+) \(bytes copied with sp off it by OR (0x[0-9a-f]+)\) and sp_copied was called with (0x[0-9a-f]+), not the block (0x[0-9a-f]+)$'
          norm=""
          while IFS= read -r fl; do
            if [[ $fl =~ $re ]] && [ "${BASH_REMATCH[2]}" = "${BASH_REMATCH[5]}" ] &&
              [ "${BASH_REMATCH[4]}" = "${BASH_REMATCH[5]}" ]; then
              norm+="FAIL: sp_copy_d(len=${BASH_REMATCH[1]}): bytes copied off the block"$'\n'
            else norm+="$fl"$'\n'; fi
          done <<< "$fails"
          fails=${norm%$'\n'}
          wantf=$(for ((l = 1; l <= ${gd:-0}; l++)); do
            echo "FAIL: sp_copy_d(len=$l): bytes copied off the block"; done)
          wantl="sp: $want checks, ${gd:-0} failures"
          what="${gd:-0} copies of 1..G bytes (the first byte copied with sp off the block)" ;;
      esac
      # All keep sp_copy_d's layout (its gap reported, 32 <= G < 48).
      if [ $ok = 1 ] && [ $st -eq 1 ] && [ $ng = 2 ] && [ -n "$gd" ] && [ "$gd" -ge 32 ] &&
        [ "$gd" -lt 48 ] && [ "$line" = "$wantl" ] && [ "$fails" = "$wantf" ]; then
        echo "  $cm: control $k: caught, exactly sp_copy_d's $what failing: $line"
      else
        claimfail 5 "$p" "$cm: control $k: exit $st: $line (want exit 1, '$wantl', and exactly:" \
          "$(echo "$wantf" | tr '\n' ';'); got: $(grep '^FAIL: ' "$tmp/out" | tr '\n' ';'))"
      fi
    done
    # Claim 6.
    for sg in adjacent combined; do
      [ -n "${built[dyn,$sg,$cm]:-}" ] || continue
      if [ "$sg" = combined ] && [ "$paca" != 1 ]; then
        echo "  $cm: signed unwinding (retaa): not run (no HWCAP_PACA: retaa is UNDEFINED)"; continue
      fi
      run "$p" "$g/run-$sg-$cm/test" unwind 1
      line=$(tail -n 1 "$tmp/out")
      # The driver's unwinding cases: 5 sizes, each called directly and through the trampoline.
      ncases=10
      if [ $st -eq 0 ] && [[ $line =~ $clean_unwind ]] && [ "${BASH_REMATCH[1]}" = $ncases ]; then
        echo "  $cm: signed unwinding ($sg): $line"; note 6 "$p" ok
      else claimfail 6 "$p" "$cm ($sg): exit $st: $line"; fi
      if [ "$paca" = 1 ] && [ -n "${built[dyn-nonegate,$sg,$cm]:-}" ]; then
        # Every case reached the unwinding probe and failed there: A of them by an unwind
        # assertion with the blocks live, the rest (F) by a fault inside _Unwind_Backtrace or
        # backtrace() (U = F); none failed another check (O = 0). A case passes instead when the
        # PAC of the generated frame's signed return address happens to be 0 (about 1 time in
        # 128; then the signed and unsigned values agree), and the 5 cases of one call path share
        # that frame's modifier. So the control runs up to 3 times, each a new process with new
        # keys: every run must have all 10 cases and O = 0, its other cases passing (P), and some
        # run must have P = 0.
        re='^unwind: ([0-9]+) cases, ([0-9]+) failed only unwind assertions with the blocks live, 0 failed another check, ([0-9]+) faulted$'
        ure='^unwind: ([0-9]+) of the faulted cases faulted in the unwinder at a probe$'
        okc=0; tries=""
        for try in 1 2 3; do
          run "$p" "$g/run-$sg-$cm-nonegate/test" unwind 1
          line=$(tail -n 1 "$tmp/out"); uline=$(tail -n 2 "$tmp/out" | head -n 1)
          if [ $st -eq 0 ] && [[ $line =~ $re ]] && c=${BASH_REMATCH[1]} a=${BASH_REMATCH[2]} f=${BASH_REMATCH[3]} &&
            [[ $uline =~ $ure ]] && [ "${BASH_REMATCH[1]}" = "$f" ] && [ "$c" = "$ncases" ] &&
            [ $((a + f)) -le "$c" ]; then
            pp=$((c - a - f)); tries="$tries${tries:+, }run $try: $pp passed"
            if [ $pp = 0 ]; then okc=1; break; fi
          else okc=-1; break; fi
        done
        if [ $okc = 1 ]; then
          echo "  $cm: control nonegate ($sg): every case fails at the probe ($tries): $line; $uline"
        else claimfail 6 "$p" "$cm: control nonegate ($sg): exit $st: $uline / $line ($tries)" \
          "(want all $ncases cases failing in the unwinding at the probe, none another check)"; fi
      fi
    done
  done
  [ "$paca" = 1 ] || [ "${res[6,$p]:-}" = FAIL ] || [ -z "${res[6,$p]:-}" ] ||
    note 6 "$p" "ok (autiasp; ret only: retaa needs HWCAP_PACA)"
  # The native profile's HWCAP2_BTI expectation (the hosted runner: 0).
  if [ "$p" = native ] && [ -n "${LXA_A64_NATIVE_HWCAP2_BTI:-}" ]; then
    if [ "$btibit" = "$LXA_A64_NATIVE_HWCAP2_BTI" ]; then
      echo "  native: HWCAP2_BTI = $btibit, as LXA_A64_NATIVE_HWCAP2_BTI requires"
    else
      claimfail 3 "$p" "HWCAP2_BTI = '${btibit:-?}', but LXA_A64_NATIVE_HWCAP2_BTI is" \
        "$LXA_A64_NATIVE_HWCAP2_BTI (the runner changed: switch claim 3 on)"
    fi
  fi
done

# --- The table ------------------------------------------------------------------------------
names=("" "GNU-stack (as, ld)" "notes and the AND (as, readelf, ld)" "BTI (BTYPE, PROT_BTI)"
  "PAC (PAC, FPAC, keys)" "stack smashing (glibc guard, handler)" "signed unwinding (libgcc, CFI)")
printf '\n%-42s' "claim"; for p in "${profiles[@]}"; do printf ' | %-44s' "$p"; done; echo
for c in 1 2 3 4 5 6; do
  printf '%-42s' "$c. ${names[$c]}"
  for p in "${profiles[@]}"; do
    r=${res[$c,$p]:-FAIL (no result)}
    [[ $r == FAIL* ]] && fail=1
    if [ "$p" = max ] && [[ $r == "not run"* ]]; then
      bad "claim $c: the max profile must run it"; fail=1
    fi
    printf ' | %-44s' "$r"
  done
  echo
done
[ $fail -eq 0 ] && echo "a64-hardening: ok"
exit $fail
