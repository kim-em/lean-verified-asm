#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Frames harness: generate COUNT random frame functions per seed with frames-gen, link them
# with the C driver (gcc), run them (callee-saved preservation, slot contents and alignment,
# call-site alignment, unwinding with _Unwind_Backtrace, stack-clash probes on fresh stacks with
# guard pages, oversized-allocation traps), and check every unwind row against
# the instructions (check_cfi.py, which takes each call's callee from the object file's
# relocations). First, check_cfi.py's self-tests on two synthetic functions.
#
# Usage: tests/frames/run.sh [COUNT] [SEED...]   (default: 300 cases, seed 1)
set -euo pipefail
cd "$(dirname "$0")/../.."
count=${1:-300}; shift || true
seeds=("$@"); [ ${#seeds[@]} -eq 0 ] && seeds=(1)
lake build frames-gen >/dev/null
. tests/elf/lib.sh
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0

# Self-tests. Both functions end with a `ret` whose unwind row is wrong (the `addq` after the
# call is not described), so check_cfi finds errors exactly when it treats the call as
# returning.
# A: a call through the GOT to a returning `__stack_chk_failx` (not the failure handler: only
#    the exact name `__stack_chk_fail` does not return) must be checked through: errors.
# B: a call through the GOT to `__stack_chk_fail` defined in the executable, which ld relaxes
#    to `addr32 call` (a prefix before the mnemonic): the failure call, so no errors.
selftest() { # NAME CALLEE EXPECT(errors|clean)
  local d="$tmp/self-$1"; mkdir -p "$d"
  cat > "$d/f.s" <<EOS
	.text
	.globl gen_fself
	.type gen_fself, @function
gen_fself:
	.cfi_startproc
	subq \$8, %rsp
	.cfi_def_cfa_offset 16
	call *$2@GOTPCREL(%rip)
	addq \$8, %rsp
	ret
	.cfi_endproc
	.size gen_fself, .-gen_fself
	.section .note.GNU-stack,"",@progbits
EOS
  cat > "$d/main.s" <<EOS
	.text
	.globl main, $2
$2:
	ret
main:
	xorl %eax, %eax
	ret
	.section .note.GNU-stack,"",@progbits
EOS
  as --64 "$d/f.s" -o "$d/f.o" && as --64 "$d/main.s" -o "$d/main.o" &&
    gcc -no-pie "$d/f.o" "$d/main.o" -o "$d/exe" || { echo "frames self-test $1: build failed"; fail=1; return; }
  if [ "$1" = B ] && ! objdump -d "$d/exe" | grep -A4 '<gen_fself>:' | grep -q 'addr32 call'; then
    echo "frames self-test B: ld did not relax the GOT call to addr32 call"; fail=1; return
  fi
  local got=clean
  python3 tests/frames/check_cfi.py "$d/exe" "$d/f.o" > "$d/out" || got=errors
  if [ "$got" = "$3" ]; then echo "frames self-test $1: ok ($got)"
  else echo "frames self-test $1: expected $3, got $got"; cat "$d/out"; fail=1; fi
}
selftest A __stack_chk_failx errors
selftest B __stack_chk_fail clean
for seed in "${seeds[@]}"; do
  out="$tmp/$seed"
  .lake/build/bin/frames-gen "$seed" "$count" "$out"
  lxa_as "$out/frames.s" "$out/frames.o"
  gcc -O1 -fno-omit-frame-pointer -I"$out" tests/frames/driver.c tests/frames/trampoline.S \
    "$out/frames.o" -o "$out/frames_test"
  echo -n "seed $seed: "
  "$out/frames_test" || fail=1
  python3 tests/frames/check_cfi.py "$out/frames_test" "$out/frames.o" || fail=1
done
lxa_compare "$tmp" || fail=1
exit $fail
