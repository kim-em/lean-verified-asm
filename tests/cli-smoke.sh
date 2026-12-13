#!/usr/bin/env bash
# Smoke test of the CLI's exit codes (see Main.lean; the fixtures are in tests/json/run.py).
set -uo pipefail
cd "$(dirname "$0")/.."
exe=.lake/build/bin/lean-verified-asm
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0
expect() { local want=$1; shift; "$exe" "$@" >/dev/null 2>&1; local got=$?
  if [ "$got" != "$want" ]; then echo "FAIL: $* -> $got (want $want)"; fail=1; fi; }
echo '{}' > "$tmp/in.json"
expect 0 --help
expect 1
expect 1 "$tmp/in.json"
expect 1 "$tmp/missing.json" -o "$tmp/out.s"
expect 1 "$tmp" -o "$tmp/out.s"
echo '{}' > "$tmp/unreadable.json"; chmod 000 "$tmp/unreadable.json"
if ! cat "$tmp/unreadable.json" >/dev/null 2>&1; then expect 1 "$tmp/unreadable.json" -o "$tmp/out.s"
else echo "cli-smoke: running as a user who can read mode-000 files; skipping that case"; fi
expect 1 "$tmp/in.json" -o --cet
expect 1 "$tmp/in.json" -o "$tmp/out.s" --pic --pie
expect 3 "$tmp/in.json" -o "$tmp/out.s" --pie --cet --features=popcnt
[ -e "$tmp/out.s" ] && { echo "FAIL: output written for invalid input"; fail=1; }
good=tests/json/valid/hello.json
expect 0 "$good" -o "$tmp/out.s" --pie
expect 0 "$good" -o "$tmp/out.s" --peephole
expect 0 "$good" -o "$tmp/out.o" --emit=obj
expect 0 "$good" -o "$tmp/out-p.o" --emit=obj --peephole
expect 5 "$good" -o "$tmp/no/such/dir/out.o" --emit=obj
# `--peephole` on both outputs: a fixture whose two rewrites are required (`movq %rbx, %rbx`
# deleted, `movl $0, %eax` to `xorl %eax, %eax` at a global function's `ret`). The objects with
# and without `--peephole` must differ, and their disassembly must show the rewrites.
pp=tests/json/valid/peephole.json
expect 0 "$pp" -o "$tmp/pp.o" --emit=obj
expect 0 "$pp" -o "$tmp/pp-opt.o" --emit=obj --peephole
expect 0 "$pp" -o "$tmp/pp-opt.s" --peephole
dis() { objdump -d --no-show-raw-insn "$1" | sed -n '/<main>:/,$p'; }
if cmp -s "$tmp/pp.o" "$tmp/pp-opt.o"; then
  echo "FAIL: --emit=obj --peephole gives the object without --peephole"; fail=1
fi
dis "$tmp/pp.o" | grep -q 'mov  *%rbx,%rbx' && dis "$tmp/pp.o" | grep -q 'mov  *\$0x0,%eax' ||
  { echo "FAIL: the object without --peephole lacks the fixture's instructions"; fail=1; }
if dis "$tmp/pp-opt.o" | grep -q 'mov  *%rbx,%rbx\|mov  *\$0x0,%eax' ||
   ! dis "$tmp/pp-opt.o" | grep -q 'xor  *%eax,%eax'; then
  echo "FAIL: the object with --peephole does not show the rewrites"; fail=1
fi
if grep -q 'movq\s*%rbx, %rbx\|movl\s*\$0, %eax' "$tmp/pp-opt.s" ||
   ! grep -q 'xorl\s*%eax, %eax' "$tmp/pp-opt.s"; then
  echo "FAIL: the source with --peephole does not show the rewrites"; fail=1
fi
expect 4 "$good" -o "$tmp/out.s" --stack-protector
expect 0 tests/json/valid/protected.json -o "$tmp/out.s" --stack-protector
expect 0 "$good" -o "$tmp/out.s" --emit=asm
expect 4 tests/json/invalid/undefined_label.json -o "$tmp/out.s"
expect 5 "$good" -o "$tmp/no/such/dir/out.s"
[ $fail -eq 0 ] && echo "cli-smoke: ok"
exit $fail
