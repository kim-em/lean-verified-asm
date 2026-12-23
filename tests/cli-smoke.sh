#!/usr/bin/env bash
# Smoke test of the CLI's exit codes (see Main.lean; the fixtures are in tests/json/run.py).
#   tests/cli-smoke.sh [--no-native]
# `--no-native` (on a machine that is not x86-64, the AArch64 CI job): everything but the two
# checks that disassemble the x86-64 objects with `objdump`; the exit codes, the outputs' presence
# and the source-level checks all run.
set -uo pipefail
native=1
case "${1-}" in
  "") ;;
  --no-native) native=0 ;;
  *) echo "usage: tests/cli-smoke.sh [--no-native]"; exit 2 ;;
esac
cd "$(dirname "$0")/.."
root0=$PWD
exe=.lake/build/bin/lean-verified-asm
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0
expect() { local want=$1; shift; "$exe" "$@" >/dev/null 2>&1; local got=$?
  if [ "$got" != "$want" ]; then echo "FAIL: $* -> $got (want $want)"; fail=1; fi; }
echo '{}' > "$tmp/in.json"
# Every run is for x86-64 (`--target=x86_64`, required), but those checking the target itself.
x=--target=x86_64
expect 0 --help
"$exe" --help | grep -q '^  --target=aarch64; options: --bti --pac-ret$' || { echo "FAIL: --help does not list --target=aarch64 with its options"; fail=1; }
expect 1
expect 1 "$tmp/in.json"
expect 1 "$tmp/in.json" $x
expect 1 "$tmp/missing.json" -o "$tmp/out.s" $x
expect 1 "$tmp" -o "$tmp/out.s" $x
echo '{}' > "$tmp/unreadable.json"; chmod 000 "$tmp/unreadable.json"
if ! cat "$tmp/unreadable.json" >/dev/null 2>&1; then expect 1 "$tmp/unreadable.json" -o "$tmp/out.s" $x
else echo "cli-smoke: running as a user who can read mode-000 files; skipping that case"; fi
expect 1 "$tmp/in.json" -o --cet $x
expect 1 "$tmp/in.json" -o "$tmp/out.s" --pic --pie $x
expect 3 "$tmp/in.json" -o "$tmp/out.s" --pie --cet --features=popcnt $x
[ -e "$tmp/out.s" ] && { echo "FAIL: output written for invalid input"; fail=1; }
good=tests/json/valid/hello.json
# The target: required (exit 1 without it); an unknown one, or `--cet` with another target than
# x86-64, is a usage error (exit 1); the program's own target must be `--target`'s (another
# one, an unknown one, or none: exit 3).
expect 1 "$good" -o "$tmp/out.s"
expect 1 "$good" -o "$tmp/out.s" --cet
expect 3 "$good" -o "$tmp/out.s" --target=aarch64
expect 1 "$good" -o "$tmp/out.s" --target=aarch64 --cet
expect 1 "$good" -o "$tmp/out.s" --target=riscv64
expect 1 "$good" -o "$tmp/out.s" --target
expect 1 "$good" -o "$tmp/out.s" --target=x86_64 --target=aarch64
expect 0 "$good" -o "$tmp/out.s" --target=x86_64 --target=x86_64
expect 3 tests/json/invalid/target_aarch64.json -o "$tmp/out.s" $x
expect 3 tests/json/invalid/target_unknown.json -o "$tmp/out.s" $x
expect 3 tests/json/invalid/missing_target.json -o "$tmp/out.s" $x
expect 3 tests/json/invalid/version2.json -o "$tmp/out.s" $x
# AArch64 (`--target=aarch64`): source output, with the code models, `--decls-at-use` and the
# `pauth` feature (which `.arch_extension pauth` starts) and the opt-ins `--assume-copy-relocs`
# and `--assume-canonical-plt`; a `bl` to an undefined weak symbol is refused, and a call through
# its GOT slot accepted; `--emit=obj` and `--peephole` are not yet supported (exit 2, nothing
# written, even for a program that does not decode); a rejected program is exit 4, as is one
# without the canary check under `--stack-protector`; `--bti` and `--pac-ret` are AArch64's
# (exit 1 on x86-64) and mark rather than refuse (exit 0).
a=--target=aarch64
a64=tests/json/aarch64/valid/hello.json
expect 0 tests/json/invalid/target_aarch64.json -o "$tmp/out.s" $a
expect 0 "$a64" -o "$tmp/out.s" $a
grep -q '^	bl puts$' "$tmp/out.s" || { echo "FAIL: --target=aarch64: no bl puts in the source"; fail=1; }
expect 0 "$a64" -o "$tmp/out.s" --pie $a
expect 0 "$a64" -o "$tmp/out.s" --pic $a
expect 0 "$a64" -o "$tmp/out.s" --decls-at-use $a
expect 4 tests/json/aarch64/valid/pauth.json -o "$tmp/out.s" $a
expect 0 tests/json/aarch64/valid/pauth.json -o "$tmp/out.s" --features=pauth $a
[ "$(head -1 "$tmp/out.s")" = $'\t.arch_extension pauth' ] ||
  { echo "FAIL: --features=pauth: the source does not start with .arch_extension pauth"; fail=1; }
expect 1 "$a64" -o "$tmp/out.s" --features=popcnt $a
expect 0 "$a64" -o "$tmp/out.s" --assume-copy-relocs --assume-canonical-plt $a
expect 0 "$a64" -o "$tmp/out.s" --pie --assume-copy-relocs $a
expect 4 tests/json/aarch64/valid/weak_call.json -o "$tmp/out.s" $a
expect 0 tests/json/aarch64/valid/weak_got_call.json -o "$tmp/out.s" --pic $a
expect 3 "$a64" -o "$tmp/out.s" $x
expect 3 tests/json/aarch64/invalid/unknown_op.json -o "$tmp/out.s" $a
expect 4 "$a64" -o "$tmp/out.s" --stack-protector $a
expect 0 tests/json/aarch64/valid/hardened.json -o "$tmp/out.s" --stack-protector --bti --pac-ret $a
expect 0 "$a64" -o "$tmp/out.s" --bti --pac-ret $a
expect 1 tests/json/valid/hello.json -o "$tmp/out.s" --bti $x
expect 1 tests/json/valid/hello.json -o "$tmp/out.s" --pac-ret $x
for o in --emit=obj --peephole; do
  rm -f "$tmp/out.s"
  expect 2 "$a64" -o "$tmp/out.s" $o $a
  expect 2 "$a64" -o "$tmp/out.s" $o --emit=asm $a
  expect 2 tests/json/aarch64/invalid/unknown_op.json -o "$tmp/out.s" $o $a
  [ -e "$tmp/out.s" ] && { echo "FAIL: output written for $o --target=aarch64"; fail=1; }
done
"$exe" "$a64" -o "$tmp/out.s" --emit=obj $a 2> "$tmp/err"
grep -qx 'lean-verified-asm: not yet supported: --emit=obj for --target=aarch64' "$tmp/err" ||
  { echo "FAIL: --emit=obj --target=aarch64: $(cat "$tmp/err")"; fail=1; }
rm -f "$tmp/out.s"
expect 0 "$good" -o "$tmp/out.s" --pie $x
expect 0 "$good" -o "$tmp/out.s" --peephole $x
expect 0 "$good" -o "$tmp/out.o" --emit=obj $x
expect 0 "$good" -o "$tmp/out-p.o" --emit=obj --peephole $x
expect 5 "$good" -o "$tmp/no/such/dir/out.o" --emit=obj $x
# `--peephole` on both outputs: a fixture whose two rewrites are required (`movq %rbx, %rbx`
# deleted, `movl $0, %eax` to `xorl %eax, %eax` at a global function's `ret`). The objects with
# and without `--peephole` must differ, and their disassembly must show the rewrites.
pp=tests/json/valid/peephole.json
expect 0 "$pp" -o "$tmp/pp.o" --emit=obj $x
expect 0 "$pp" -o "$tmp/pp-opt.o" --emit=obj --peephole $x
expect 0 "$pp" -o "$tmp/pp-opt.s" --peephole $x
dis() { objdump -d --no-show-raw-insn "$1" | sed -n '/<main>:/,$p'; }
if cmp -s "$tmp/pp.o" "$tmp/pp-opt.o"; then
  echo "FAIL: --emit=obj --peephole gives the object without --peephole"; fail=1
fi
if [ $native = 1 ]; then
  dis "$tmp/pp.o" | grep -q 'mov  *%rbx,%rbx' && dis "$tmp/pp.o" | grep -q 'mov  *\$0x0,%eax' ||
    { echo "FAIL: the object without --peephole lacks the fixture's instructions"; fail=1; }
  if dis "$tmp/pp-opt.o" | grep -q 'mov  *%rbx,%rbx\|mov  *\$0x0,%eax' ||
     ! dis "$tmp/pp-opt.o" | grep -q 'xor  *%eax,%eax'; then
    echo "FAIL: the object with --peephole does not show the rewrites"; fail=1
  fi
else
  echo "cli-smoke: --no-native: the two disassembly checks of the --peephole objects left out"
fi
if grep -q 'movq\s*%rbx, %rbx\|movl\s*\$0, %eax' "$tmp/pp-opt.s" ||
   ! grep -q 'xorl\s*%eax, %eax' "$tmp/pp-opt.s"; then
  echo "FAIL: the source with --peephole does not show the rewrites"; fail=1
fi
expect 4 "$good" -o "$tmp/out.s" --stack-protector $x
expect 0 tests/json/valid/protected.json -o "$tmp/out.s" --stack-protector $x
expect 0 "$good" -o "$tmp/out.s" --emit=asm $x
# The last --emit= wins on x86-64: --emit=obj --emit=asm writes source.
expect 0 "$good" -o "$tmp/override.s" --emit=obj --emit=asm $x
if [ ! -f "$tmp/override.s" ] || head -c 4 "$tmp/override.s" | grep -q 'ELF' ||
   ! grep -q '^main:$' "$tmp/override.s"; then
  echo "FAIL: --emit=obj --emit=asm did not write the source of $good"; fail=1
fi
expect 4 tests/json/invalid/undefined_label.json -o "$tmp/out.s" $x
expect 5 "$good" -o "$tmp/no/such/dir/out.s" $x
# Assembly source never needs the working directory (only an object's `DW_AT_comp_dir` does):
# with absolute paths it is written even from a deleted directory.
mkdir "$tmp/gone"
if ! (cd "$tmp/gone" && rmdir "$tmp/gone" && "$root0/$exe" "$root0/$good" -o "$tmp/gone.s" $x \
      >/dev/null 2>&1 && [ -s "$tmp/gone.s" ]); then
  echo "FAIL: --emit=asm from a deleted working directory"; fail=1
fi
# An object needs the directory, but only once the program has passed: from a deleted directory
# an invalid program is still exit 3, a rejected one exit 4.
for c in "invalid/unknown_op.json 3" "invalid/undefined_label.json 4"; do
  set -- $c; mkdir "$tmp/gone"; st=0
  (cd "$tmp/gone" && rmdir "$tmp/gone" && "$root0/$exe" "$root0/tests/json/$1" -o "$tmp/gone.o" \
    --emit=obj $x >/dev/null 2>&1) || st=$?
  [ "$st" = "$2" ] || { echo "FAIL: --emit=obj from a deleted directory, $1: exit $st (want $2)"; fail=1; }
done
# Long procedures on a small native stack (1 MiB): 20000 `.cfi_def_cfa_offset` directives in one
# procedure (resolved and written to `.eh_frame` in loops, `Cfi.resolveOpsFromTR`), and 20000
# comments before each item of a general-dynamic TLS sequence (read past them in loops,
# `X86.nextNonComment`), through the checker, the hardening scan, the peephole pass and the
# object writer.
python3 - "$tmp/long.json" <<'PY'
import json, sys
n = 20000
C = [{"comment": "c"}] * n
lea = {"instr": {"op": "lea", "size": 64, "dst": "rdi", "addr": {"base": "rip",
       "disp": ["sub", {"sym": "x", "modifier": "tlsgd"}, "after_current_instruction"]}}}
call = {"instr": {"op": "call", "size": 64, "target": {"rel": ["sub",
        {"sym": "__tls_get_addr", "modifier": "PLT"}, "after_current_instruction"]}}}
items = ([{"label": "f"}, {"cfi": {"op": "startproc"}}] +
         [{"cfi": {"op": "defCfaOffset", "offset": 8}}] * n +
         [{"instr": {"op": "push", "size": 64, "src": "rbx"}},
          {"cfi": {"op": "adjustCfaOffset", "offset": 8}}] +
         C + [{"bytes": [0x66]}] + C + [lea] + C + [{"bytes": [0x66, 0x66, 0x48]}] + C + [call] +
         [{"instr": {"op": "pop", "size": 64, "dst": "rbx"}},
          {"cfi": {"op": "adjustCfaOffset", "offset": -8}},
          {"instr": {"op": "ret", "size": 64}}, {"cfi": {"op": "endproc"}}])
json.dump({"format": "lean-verified-asm", "version": 1, "target": "x86_64",
  "symbols": [{"name": "f", "type": "function", "definition": {"atLabel": {"size": {"bytes": 1}}}},
              {"name": "x", "type": "tls_object"}, {"name": "__tls_get_addr", "type": "function"}],
  "sections": [{"name": ".text", "items": items}]}, open(sys.argv[1], "w"))
PY
export LEAN_STACK_SIZE_KB=1024
expect 0 "$tmp/long.json" -o "$tmp/long.o" --pic --emit=obj $x
expect 0 "$tmp/long.json" -o "$tmp/long-p.o" --pic --peephole --emit=obj $x
# The protector scan reads the TLS padding past the comments: its only error is the `ret`.
"$exe" "$tmp/long.json" -o "$tmp/long.s" --pic --stack-protector $x 2> "$tmp/long.err"
if [ "$(grep -c 'under --stack-protector' "$tmp/long.err")" != 1 ] ||
   ! grep -q 'ret without a stack-protector canary check' "$tmp/long.err"; then
  echo "FAIL: the long TLS procedure under --stack-protector:"; head -3 "$tmp/long.err"; fail=1
fi
unset LEAN_STACK_SIZE_KB
# `inline-asm`: JSON on stdout, exit 4 for a refusal or a failed clobber check.
ia() { local want=$1 pat=$2; shift 2; local out got
  out=$("$exe" inline-asm $x "$@" 2>/dev/null); got=$?
  if [ "$got" != "$want" ] || ! printf '%s' "$out" | grep -q -- "$pat"; then
    echo "FAIL: inline-asm $* -> $got: $out (want $want, /$pat/)"; fail=1; fi; }
ia 0 '"items":\[{"instr":{"addrSize":64,"dst":"eax"' 'addl %ecx, %eax'
# A JSON input file named `inline-asm` still works with `-o`.
mkdir "$tmp/ia-file" && cp tests/json/valid/hello.json "$tmp/ia-file/inline-asm"
root=$PWD
if ! (cd "$tmp/ia-file" && "$root/$exe" inline-asm -o out.s $x >/dev/null 2>&1 && [ -s out.s ]); then
  echo "FAIL: a JSON input file named inline-asm with -o"; fail=1
fi
ia 0 '"printed":\["lock cmpxchgq %rcx, (%rdi)"\]' --clobbers cc,memory --output rax $'lock;\n\tcmpxchgq %rcx, (%rdi)'
ia 0 '"items":\[\]' ''
ia 4 '"column":2,"kind":"unknownMnemonic","line":2' $'nop\n\tsyscall'
ia 4 '"column":1,"kind":"unknownMnemonic","line":1' 'TEST0 out:%ecx in:%edi'
ia 0 '"printed":\["movl $1, %eax",".byte 0x0f, 0xa2"\]' --output eax --output ebx --output ecx --output edx $'movl $1, %eax\n\tcpuid'
ia 4 '"kind":"clobbers"' --output eax --output ecx --output edx 'cpuid'
ia 0 '"ok":true' --implicit-cc --output eax 'addl %ecx, %eax'
ia 4 '"kind":"clobbers"' --output eax 'addl %ecx, %eax'
ia 4 'reads CF without setting it first' --implicit-cc --output eax 'adcl %ecx, %eax'
ia 4 '"kind":"clobbers"' --clobbers memory 'addl %ecx, %eax'
ia 4 '"kind":"unknownClobber"' --clobbers rflags 'nop'
ia 4 '"kind":"clobbers"' --clobbers '' 'movl $1, %eax'
ia 0 '"ok":true' --clobbers flags --output eax 'addl %ecx, %eax'
ia 4 '"kind":"rejected"' 'popcntq %rax, %rcx'
ia 0 '"ok":true' --features=popcnt 'popcntq %rax, %rcx'
expect 1 inline-asm $x
expect 1 inline-asm $x --output rflags nop
expect 1 inline-asm $x nop nop
expect 1 inline-asm $x --bogus nop
# inline-asm takes the target too: required, and not yet supported for aarch64 (exit 2).
expect 1 inline-asm nop
expect 2 inline-asm --target=aarch64 nop
expect 1 inline-asm --target=riscv64 nop
expect 0 inline-asm nop $x
# Only at option boundaries: `--target=` as the operand of `--output` or `--clobbers` is not one.
expect 1 inline-asm --output $x rax nop
expect 1 inline-asm --clobbers $x nop
if [ $fail -eq 0 ]; then
  if [ $native = 1 ]; then echo "cli-smoke: ok"; else echo "cli-smoke: ok (--no-native)"; fi
fi
exit $fail
