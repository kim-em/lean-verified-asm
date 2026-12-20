#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# AArch64 end to end (step 15.9 of milestone 15; the CI step "AArch64: end to end"): the
# programs of tests/aarch64/e2e/ are written by `lean-verified-asm --target=aarch64` (the host
# build, run natively), non-PIC and with --pie, assembled by the AArch64 `as` on PATH with
# --fatal-warnings, linked with the C driver tests/aarch64/e2e/e2e.c by `gcc` (-fno-PIE
# -no-pie, and -fPIE -pie: never the default, which differs between Ubuntu's GCC and the cross
# GCC) and run under `${LXA_EXEC:-}` (docs/AARCH64-TOOLCHAIN.md), which must exit 0 printing
# "e2e: ok". The driver checks every result against C's:
#   - sum.json: a framed function (stp x29, x30 pre-index, mov x29, sp, a callee-saved pair),
#     a loop of post-index ldr and subs/b.ne, a bl to C's `scale`, and a global counter
#     through adrp and ldr/str :lo12:;
#   - bits.json: logical immediates, bitfields, csel/csinc, madd/smulh/udiv, clz/rev;
#   - relax.json: tbz across 40 KiB, and b.ne and cbz across 1.1 MiB of .zero, each taken or
#     falling through to a `b` over the zeros. Its printed source must have exactly those three
#     branches relaxed (and the near cbnz not), and in each assembled object (`objdump -d`) each
#     relaxed branch's target must be out of the original branch's reach (more than 32 KiB - 4
#     for tbz, 1 MiB - 4 for b.ne and cbz), so the relaxation was needed.
# Each run is bounded by `timeout` (LXA_E2E_TIMEOUT seconds, default 120), so a bad branch fails
# rather than hangs.
# Each object must have exactly the expected relocation types (`readelf -r`, as a set) and the
# printer's stack note (elf_view.py stacknote: one empty .note.GNU-stack with no flags), and each
# executable must be of the expected kind in the loader's view (tests/aarch64/elf_view.py check:
# a dynamically linked executable for -no-pie, a PIE for -pie), with no TEXTREL and a stack that
# is exactly RW. Further
# AArch64 assemblers, such as other binutils versions, can be given in LXA_A64_EXTRA_AS,
# separated by spaces, or as binutils directories in LXA_A64_EXTRA_BIN (separated by spaces, as
# for tests/aarch64/cli.sh: relative paths are taken from the caller's working directory, and a
# directory without an `as` fails); the objects of each are linked and run too. Every
# assembler's objects must be linked and run both with `-no-pie` and with `-pie`.
#   tests/aarch64/e2e.sh                                             (arm64)
#   PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/e2e.sh
set -euo pipefail
read -r -a extra <<< "${LXA_A64_EXTRA_AS:-}"
read -r -a extraBin <<< "${LXA_A64_EXTRA_BIN:-}"
for d in "${extraBin[@]}"; do
  [ -x "$d/as" ] || { echo "LXA_A64_EXTRA_BIN: no as in $d" >&2; exit 1; }
  extra+=("$(cd "$d" && pwd)/as")
done
cd "$(dirname "$0")/../.."
read -r -a exec_prefix <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "e2e: on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)"
  exit 2
fi
lake build lean-verified-asm >/dev/null || { echo "e2e: build failed"; exit 2; }
exe=$PWD/.lake/build/bin/lean-verified-asm
dir=tests/aarch64/e2e
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
asms=(as "${extra[@]}")
programs=(sum bits relax)
# The relocation types of each object, sorted; the same for both code models.
declare -A relocs=(
  [sum]="R_AARCH64_ADR_PREL_PG_HI21 R_AARCH64_CALL26 R_AARCH64_LDST64_ABS_LO12_NC"
  [bits]=""
  [relax]="")
# relax.json's conditional branches in the printed source, each with the line after it: the
# three far ones relaxed to an inverted branch over a `b`, the near cbnz as it is.
relaxed=$'\ttbnz w0, #0, #8\n\tb .Ltbz\n\tb.eq #8\n\tb .Lbne\n\tcbnz x2, #8\n\tb .Lcbz\n\tcbnz x9, .Lret\n\tmovz x9, #8, lsl #0'
# far OBJECT: each relaxed branch of relax.json's object (an inverted conditional branch to the
# word after next, then `b T`), as "MNEMONIC DISTANCE", DISTANCE from the conditional to T, and
# whether the original branch could not reach T; and each other conditional branch.
far() {
  objdump -d --no-show-raw-insn "$1" | python3 -c '
import re, sys
ins = []
for l in sys.stdin:
    m = re.match(r"\s*([0-9a-f]+):\s+(\S+)\s+(.*)$", l)
    if m: ins.append((int(m.group(1), 16), m.group(2), m.group(3)))
cond = re.compile(r"^(b\.[a-z]+|cbn?z|tbn?z)$")
for k, (a, op, args) in enumerate(ins):
    if not cond.match(op): continue
    t = int(re.search(r"([0-9a-f]+) <", args).group(1), 16)
    nxt = ins[k + 1] if k + 1 < len(ins) else None
    if t == a + 8 and nxt and nxt[0] == a + 4 and nxt[1] == "b":
        d = int(re.search(r"([0-9a-f]+) <", nxt[2]).group(1), 16) - a
        lim = 32764 if op.startswith("tb") else 1048572
        print(op, "relaxed", "needed" if d > lim else f"not needed (distance {d})")
    else:
        print(op, "near")
'
}
farWant=$'tbnz relaxed needed
b.eq relaxed needed
cbnz relaxed needed
cbnz near'
timeout_s=${LXA_E2E_TIMEOUT:-120}
fail=0; nruns=0; ran=()
for model in nopic pie; do
  case $model in
    nopic) flags=(); cflags=(-fno-PIE); link=(-no-pie); kind=exec ;;
    pie) flags=(--pie); cflags=(-fPIE); link=(-pie); kind=pie ;;
  esac
  for p in "${programs[@]}"; do
    s=$tmp/$model.$p.s
    if ! "$exe" "$dir/$p.json" -o "$s" --target=aarch64 "${flags[@]}" 2> "$tmp/err"; then
      echo "FAIL: $p.json ${flags[*]}: the CLI refuses it:"; head -5 "$tmp/err"; fail=1; continue
    fi
    if [ "$p" = relax ]; then
      awk '/^\t(b\.[a-z]+|cbn?z|tbn?z) / { print; if ((getline l) > 0) print l }' "$s" > "$tmp/branches"
      if [ "$(cat "$tmp/branches")" != "$relaxed" ]; then
        echo "FAIL: relax.json ${flags[*]}: the conditional branches are not relaxed as expected:"
        cat "$tmp/branches"; fail=1
      fi
    fi
    for n in "${!asms[@]}"; do
      o=$tmp/$model.$n.$p.o
      if ! "${asms[$n]}" --fatal-warnings -o "$o" "$s" 2> "$tmp/err"; then
        echo "FAIL: ${asms[$n]} rejects $p.json ${flags[*]}:"; head -5 "$tmp/err"; fail=1; continue
      fi
      readelf -h "$o" | grep -qE 'Machine: +AArch64$' || { echo "FAIL: $p: ${asms[$n]} made no AArch64 object"; fail=1; }
      python3 -I tests/aarch64/elf_view.py stacknote "$o" || fail=1
      if [ "$p" = relax ] && [ "$(far "$o")" != "$farWant" ]; then
        echo "FAIL: relax.json ${flags[*]} (${asms[$n]}): the assembled branches are not as expected:"
        far "$o"; fail=1
      fi
      got=$(readelf -r -W "$o" | awk '$3 ~ /^R_AARCH64_/ { print $3 }' | sort -u | tr '\n' ' ')
      [ "${got% }" = "${relocs[$p]}" ] ||
        { echo "FAIL: $p.json ${flags[*]} (${asms[$n]}): relocations ${got:-none} (expected ${relocs[$p]:-none})"; fail=1; }
    done
  done
  if ! gcc "${cflags[@]}" -O2 -Wall -Wextra -Werror -c -o "$tmp/$model.e2e.o" "$dir/e2e.c" 2> "$tmp/err"; then
    echo "FAIL: gcc ${cflags[*]} cannot compile e2e.c:"; head -5 "$tmp/err"; fail=1; continue
  fi
  for n in "${!asms[@]}"; do
    objs=(); for p in "${programs[@]}"; do [ -f "$tmp/$model.$n.$p.o" ] && objs+=("$tmp/$model.$n.$p.o"); done
    [ ${#objs[@]} -eq ${#programs[@]} ] || continue  # already reported
    x=$tmp/$model.$n.exe
    if ! gcc "${link[@]}" -o "$x" "$tmp/$model.e2e.o" "${objs[@]}" 2> "$tmp/err"; then
      echo "FAIL: gcc ${link[*]} cannot link the objects of ${asms[$n]}:"; head -5 "$tmp/err"; fail=1; continue
    fi
    python3 -I tests/aarch64/elf_view.py check "$x" "$kind" || fail=1
    st=0; timeout "$timeout_s" "${exec_prefix[@]}" "$x" > "$tmp/out" || st=$?
    if [ $st -ne 0 ] || [ "$(cat "$tmp/out")" != "e2e: ok" ]; then
      [ $st -eq 124 ] && echo "FAIL: $model, ${asms[$n]}, gcc ${link[*]}: timed out after $timeout_s s"
      echo "FAIL: $model, ${asms[$n]}, gcc ${link[*]}: exit $st:"; head -20 "$tmp/out"; fail=1
    else
      echo "e2e: $model (${flags[*]:-non-PIC}, gcc ${cflags[*]} ${link[*]}), ${asms[$n]}: ok"
      nruns=$((nruns + 1)); ran+=("$n ${link[*]}")
    fi
  done
done
for n in "${!asms[@]}"; do
  for mode in -no-pie -pie; do
    printf '%s\n' "${ran[@]}" | grep -qxF -- "$n $mode" ||
      { echo "FAIL: the objects of ${asms[$n]} were not linked with $mode and run"; fail=1; }
  done
done
[ $fail -eq 0 ] && echo "e2e: ok (${#programs[@]} programs, 2 code models, ${#asms[@]} assembler(s), $nruns runs)"
exit $fail
