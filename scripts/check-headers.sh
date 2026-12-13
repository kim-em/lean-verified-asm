#!/usr/bin/env bash
# Every tracked (and untracked, non-ignored) .lean file opens with a block comment whose
# first two lines are the copyright and licence header, LICENSE is exactly the Apache
# License 2.0 text, and NOTICE names the same holder. Exit 1 if anything is missing.
set -euo pipefail
cd "$(dirname "$0")/.."
holder='Copyright (c) 2026 Lean FRO, LLC'
licence='Released under the Apache License 2.0; see LICENSE.'
# SHA-256 of https://www.apache.org/licenses/LICENSE-2.0.txt
apache_sha256='cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30'
bad=0
tmp=$(umask 077; mktemp -d); trap 'rm -rf "$tmp"' EXIT
list=$tmp/list want=$tmp/want
printf '/-\n%s. All rights reserved.\n%s\n' "$holder" "$licence" > "$want"
git ls-files -z --cached --others --exclude-standard -- '*.lean' > "$list" ||
  { echo "check-headers: git ls-files failed"; exit 1; }
count=0
while IFS= read -r -d '' f; do
  count=$((count + 1))
  # The header is a block comment opening the file: `/-`, then the two lines below. The bytes
  # are compared with `cmp`, so nothing (such as a NUL) is lost; CRLF line endings are allowed.
  if ! head -n 3 -- "$f" | sed -e 's/\r$//' | cmp -s - "$want"; then
    echo "check-headers: $f: lines 1-3 are not \"/-\", \"$holder. All rights reserved.\", \"$licence\""
    bad=1
  fi
done < "$list"
[ "$count" -gt 0 ] || { echo "check-headers: no .lean files found"; bad=1; }
# C and assembly sources open with the same header in a block comment.
printf '/*\n * %s. All rights reserved.\n * %s\n' "$holder" "$licence" > "$tmp/wantc"
git ls-files -z --cached --others --exclude-standard -- '*.c' '*.h' '*.S' '*.s' > "$tmp/clist" ||
  { echo "check-headers: git ls-files failed"; exit 1; }
while IFS= read -r -d '' f; do
  if ! head -n 3 -- "$f" | sed -e 's/\r$//' | cmp -s - "$tmp/wantc"; then
    echo "check-headers: $f: lines 1-3 are not the C block-comment header"; bad=1
  fi
done < "$tmp/clist"
# No file of any kind keeps the old holder or licence wording.
if git grep -n -I -e 'lean-x86-64-asm contributors' -e 'MIT licence' -- ':!PLAN.md' ':!scripts/check-headers.sh'; then
  echo "check-headers: the lines above still carry the old copyright holder or MIT wording"; bad=1
fi
[ "$(sha256sum < LICENSE | cut -d' ' -f1)" = "$apache_sha256" ] ||
  { echo "check-headers: LICENSE is not exactly the Apache License 2.0 text"; bad=1; }
grep -qxF "$holder" NOTICE || { echo "check-headers: NOTICE does not contain \"$holder\""; bad=1; }
[ $bad -eq 0 ] && echo "check-headers: ok ($count .lean files)"
exit $bad
