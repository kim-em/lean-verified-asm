#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Frames harness: generate COUNT random frame functions per seed with frames-gen, link them
# with the C driver (gcc), run them (callee-saved preservation, slot contents and alignment,
# call-site alignment, unwinding with _Unwind_Backtrace, stack-clash probes on fresh stacks with
# guard pages, oversized-allocation traps), and check every unwind row against
# the instructions (check_cfi.py, which takes each call's callee from the object file's
# relocations). First, check_cfi.py's self-tests on six synthetic functions.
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

# Self-tests. Each function ends with a `ret` whose unwind row is wrong (the `addq` after the
# call is not described), so check_cfi reports that row (`CFA rule rsp+16 wrong`) exactly when
# it treats the call as returning.
# A: `call *__stack_chk_failx@GOTPCREL(%rip)` to a returning function in a shared library (ld
#    cannot relax it): not the failure handler (only the exact name `__stack_chk_fail` does
#    not return), so the row is checked: the diagnostic.
# B: `call *__stack_chk_fail@GOTPCREL(%rip)` to a `__stack_chk_fail` defined in the executable
#    (it traps), which ld relaxes to `addr32 call` (a prefix before the mnemonic): the failure
#    call, so clean.
# C: `call *__stack_chk_fail@GOTPCREL(%eip)` (glibc's, through the GOT, unrelaxed): at a 32-bit
#    address size the slot address is truncated, so the call is not trusted to reach the
#    handler and the row is checked: the diagnostic.
selftest() { # NAME CALLEE OPERAND(rip|eip) DEFINED(shared|exe|libc) LINKED(indirect|addr32) EXPECT(diag|clean)
  local d="$tmp/self-$1"; mkdir -p "$d"
  cat > "$d/f.s" <<EOS
	.text
	.globl gen_fself
	.type gen_fself, @function
gen_fself:
	.cfi_startproc
	subq \$8, %rsp
	.cfi_def_cfa_offset 16
	call *$2@GOTPCREL(%$3)
	addq \$8, %rsp
	ret
	.cfi_endproc
	.size gen_fself, .-gen_fself
	.section .note.GNU-stack,"",@progbits
EOS
  local stub="" lib=()
  case $4 in
    exe) stub="	.globl $2
$2:
	ud2" ;;
    shared)
      printf '\t.text\n\t.globl %s\n\t.type %s, @function\n%s:\n\tret\n\t.section .note.GNU-stack,"",@progbits\n' \
        "$2" "$2" "$2" > "$d/lib.s"
      as --64 "$d/lib.s" -o "$d/lib.o" && gcc -shared "$d/lib.o" -o "$d/libself.so" ||
        { echo "frames self-test $1: library build failed"; fail=1; return; }
      lib=(-L"$d" -lself) ;;
  esac
  cat > "$d/main.s" <<EOS
	.text
	.globl main
$stub
main:
	xorl %eax, %eax
	ret
	.section .note.GNU-stack,"",@progbits
EOS
  as --64 "$d/f.s" -o "$d/f.o" && as --64 "$d/main.s" -o "$d/main.o" &&
    gcc -no-pie "$d/f.o" "$d/main.o" "${lib[@]}" -o "$d/exe" ||
    { echo "frames self-test $1: build failed"; fail=1; return; }
  local call; call=$(objdump -d --no-show-raw-insn "$d/exe" | grep -A4 '<gen_fself>:' | grep 'call')
  case $5 in
    addr32) [[ $call == *"addr32 call"* ]] ;;
    indirect) [[ $call == *"call"*"*"* && $call != *addr32* ]] ;;
  esac || { echo "frames self-test $1: expected an $5 call, got: $call"; fail=1; return; }
  local st=0 got
  python3 tests/frames/check_cfi.py "$d/exe" "$d/f.o" > "$d/out" || st=$?
  if [ $st -eq 0 ] && grep -qx 'check_cfi: 1 functions, 0 errors' "$d/out"; then got=clean
  elif [ $st -eq 1 ] && grep -Eq '^gen_fself\+0x[0-9a-f]+: CFA rule rsp\+16 wrong' "$d/out" &&
      grep -Eqx 'check_cfi: 1 functions, [1-9][0-9]* errors' "$d/out"; then got=diag
  else got="something else (status $st)"; fi
  if [ "$got" = "$6" ]; then echo "frames self-test $1: ok ($got)"
  else echo "frames self-test $1: expected $6, got $got"; cat "$d/out"; fail=1; fi
}
selftest A __stack_chk_failx rip shared indirect diag
selftest B __stack_chk_fail rip exe addr32 clean
selftest C __stack_chk_fail eip libc indirect diag
# selftest_asm NAME EXPECT: check_cfi on a hand-written `gen_fself` (its body, between
# `.cfi_startproc` and `.cfi_endproc`, on stdin), linked into an executable whose `main` does not
# call it. EXPECT: `clean`, or an ERE that some diagnostic must match (and at least one error).
selftest_asm() {
  local d="$tmp/self-$1"; mkdir -p "$d"
  { printf '\t.text\n\t.globl gen_fself\n\t.type gen_fself, @function\ngen_fself:\n\t.cfi_startproc\n'
    cat
    printf '\t.cfi_endproc\n\t.size gen_fself, .-gen_fself\n\t.section .note.GNU-stack,"",@progbits\n'
  } > "$d/f.s"
  printf '\t.text\n\t.globl main\nmain:\n\txorl %%eax, %%eax\n\tret\n\t.section .note.GNU-stack,"",@progbits\n' \
    > "$d/main.s"
  as --64 "$d/f.s" -o "$d/f.o" && as --64 "$d/main.s" -o "$d/main.o" &&
    gcc -no-pie "$d/f.o" "$d/main.o" -o "$d/exe" ||
    { echo "frames self-test $1: build failed"; fail=1; return; }
  local st=0 got
  python3 tests/frames/check_cfi.py "$d/exe" "$d/f.o" > "$d/out" || st=$?
  if [ $st -eq 0 ] && grep -qx 'check_cfi: 1 functions, 0 errors' "$d/out"; then got=clean
  elif [ "$2" != clean ] && [ $st -eq 1 ] && grep -Eq "^gen_fself\+0x[0-9a-f]+: $2" "$d/out" &&
      grep -Eqx 'check_cfi: 1 functions, [1-9][0-9]* errors' "$d/out"; then got=diag
  else got="something else (status $st)"; fi
  if [ "$got" = "$([ "$2" = clean ] && echo clean || echo diag)" ]; then echo "frames self-test $1: ok ($got)"
  else echo "frames self-test $1: expected $2, got $got"; cat "$d/out"; fail=1; fi
}
# The frame of D and E: rbp, r14 and r15 saved at CFA-16, -24 and -32, %rsp at CFA-48.
dynframe='	pushq %rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq %rsp, %rbp
	.cfi_def_cfa_register 6
	pushq %r14
	.cfi_offset 14, -24
	pushq %r15
	.cfi_offset 15, -32
	subq $16, %rsp'
dynret='	lea -16(%rbp), %rsp
	popq %r15
	.cfi_restore 15
	popq %r14
	.cfi_restore 14
	popq %rbp
	.cfi_def_cfa 7, 8
	.cfi_restore 6
	ret'
# D: two dynamic allocations the way `Frame.dynAlloc` makes them (the probe loop left out),
#    then a byte store at 23(%rsp), into the second block (the borrow traps share one ud2). The
#    first allocation (64-aligned) leaves %rsp only known to be in [CFA-112, CFA-64], so the
#    second's `je` (the skip of a zero distance) is not certainly not taken. Taken, it would
#    leave %rsp where it was, which is all check_cfi knows when it keeps %rsp's interval from
#    before the allocation: then the store "may" hit CFA-32 (`r15 rule c-32 wrong`). The
#    distance is zero only with %rsp already at CFA - x, so on both paths %rsp <= CFA-73 and the
#    store is below the save area: clean (issue #34).
selftest_asm D clean <<EOS
$dynframe
	movq %rsp, %r11
	subq \$1, %r11
	jb .Lovf
	andq \$-64, %r11
	negq %r11
	addq %rsp, %r11
	je .Ldone0
	subq %r11, %rsp
	jmp .Ldone0
.Lovf:
	ud2
.Ldone0:
	movq %rsp, %r11
	subq \$24, %r11
	jb .Lovf
	andq \$-16, %r11
	negq %r11
	addq %rsp, %r11
	je .Ldone1
	subq %r11, %rsp
.Ldone1:
	movb \$91, 23(%rsp)
$dynret
EOS
# E: one register-sized allocation of 24 or 40 bytes (chosen by a branch), then the same store.
#    check_cfi follows the 24-byte path first (the jump target), so the `je` is reached first
#    with a zero-distance fact for 24 bytes, then (%r10 joined to [24, inf)) with a wider one.
#    Both exclude %rsp = CFA-48, so the join must keep their hull, not drop it, else the skip is
#    taken with %rsp at CFA-48 and the store "may" hit CFA-32: clean.
selftest_asm E clean <<EOS
$dynframe
	testq %rdi, %rdi
	je .Lsmall
	movq \$40, %r10
	jmp .Lsize
.Lsmall:
	movq \$24, %r10
.Lsize:
	movq %rsp, %r11
	subq %r10, %r11
	jb .Lovf
	andq \$-16, %r11
	negq %r11
	addq %rsp, %r11
	je .Ldone
	subq %r11, %rsp
	jmp .Ldone
.Lovf:
	ud2
.Ldone:
	movb \$91, 23(%rsp)
$dynret
EOS
# F: the zero-distance skip really taken: after `pushq %rbp`, %rsp (CFA-16) is 16-aligned, and a
#    zero-size 16-aligned allocation leaves it there. Only the taken `je` reaches .Lskip, whose
#    row (rbp at CFA-24) is wrong: reported (`rbp rule c-24 wrong`). A checker that dropped the
#    skip would call it clean.
selftest_asm F 'rbp rule c-24 wrong' <<'EOS'
	pushq %rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq %rsp, %rbp
	.cfi_def_cfa_register 6
	movq %rsp, %r11
	subq $0, %r11
	jb .Lovf
	andq $-16, %r11
	negq %r11
	addq %rsp, %r11
	je .Lskip
	subq %r11, %rsp
	jmp .Ldone
.Lovf:
	ud2
.Lskip:
	.cfi_remember_state
	.cfi_offset 6, -24
	nop
	.cfi_restore_state
.Ldone:
	movq %rbp, %rsp
	popq %rbp
	.cfi_def_cfa 7, 8
	.cfi_restore 6
	ret
EOS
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
# The generated programs only: the self-tests' hand-written sources stay on `as`.
lxa_compare "${seeds[@]/#/$tmp/}" || fail=1
exit $fail
