#!/usr/bin/env bash
# Checks that the audit tool can fail: the negative fixture must be rejected with
# every expected finding, and the positive fixture must pass.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build AuditFixture audit >/dev/null
lake exe audit AuditFixture.Good
if out=$(lake exe audit AuditFixture.Bad 2>&1); then
  echo "audit-selftest: the negative fixture passed the audit" >&2; exit 1
fi
for expect in \
  'theorem AuditFixture.usesSorry depends on axiom sorryAx' \
  'theorem AuditFixture.usesAxiom depends on axiom AuditFixture.myAxiom' \
  'theorem AuditFixture.usesOverride depends on @\[extern\]/@\[implemented_by\] on AuditFixture.overridden' \
  'theorem AuditFixture.usesNativeDecide depends on axiom' \
  'declares axiom AuditFixture.myAxiom' \
  'AuditFixture.overridden has @\[extern\]/@\[implemented_by\]'; do
  grep -q "$expect" <<<"$out" || { echo "audit-selftest: missing finding: $expect" >&2; echo "$out" >&2; exit 1; }
done
# The source scan must also flag the fixture if it is not excluded.
if scripts/audit-source.sh --include-fixtures >/dev/null 2>&1; then
  echo "audit-selftest: source scan accepted the negative fixture" >&2; exit 1
fi
echo "audit-selftest: ok"
