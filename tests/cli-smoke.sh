#!/usr/bin/env bash
# Smoke test of the CLI stub's exit codes.
set -uo pipefail
cd "$(dirname "$0")/.."
exe=.lake/build/bin/lean-x86asm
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
expect 1 "$tmp/in.json" -o --cet
expect 1 "$tmp/in.json" -o "$tmp/out.s" --pic --pie
expect 2 "$tmp/in.json" -o "$tmp/out.s" --pie --cet --features=popcnt
[ $fail -eq 0 ] && echo "cli-smoke: ok"
exit $fail
