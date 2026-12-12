#!/usr/bin/env bash
# Text-level scan of this repository's Lean sources for forbidden constructs.
# Complements `lake exe audit`, which checks theorem dependencies semantically.
set -euo pipefail
cd "$(dirname "$0")/.."
pattern='(^|[^A-Za-z_.])(sorry|admit|native_decide)([^A-Za-z_]|$)|^[[:space:]]*((private|protected|noncomputable|unsafe)[[:space:]]+)*axiom[[:space:]]|@\[[^]]*(extern|implemented_by)'
if [ "${1:-}" = "--include-fixtures" ]; then
  files=$(git ls-files --cached --others --exclude-standard '*.lean' | grep -v -e '^scripts/Audit.lean$' || true)
else
  files=$(git ls-files --cached --others --exclude-standard '*.lean' | grep -v -e '^scripts/Audit.lean$' -e '^tests/AuditFixture/Bad.lean$' || true)
fi
# Strip line comments and doc/block comments crudely before matching.
status=0
for f in $files; do
  if sed -e 's/--.*$//' "$f" | perl -0pe 's{/-.*?-/}{}gs' | grep -nE "$pattern" >/tmp/audit-hit.$$ 2>/dev/null; then
    sed "s|^|$f:|" /tmp/audit-hit.$$ >&2
    status=1
  fi
done
rm -f /tmp/audit-hit.$$
if [ $status -eq 0 ]; then echo "audit-source: clean"; else echo "audit-source: forbidden constructs found" >&2; fi
exit $status
