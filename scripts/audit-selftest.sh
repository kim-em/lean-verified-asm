#!/usr/bin/env bash
# Checks that both audits can fail. A negative fixture is generated in a scratch directory
# (it is never part of the repository's Lean code), compiled, and must be rejected with
# every expected finding; the positive fixture tests/AuditFixture/Good.lean must pass.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail() { echo "audit-selftest: $*" >&2; exit 1; }

mkdir -p "$tmp/src/AuditBad"
cat > "$tmp/src/AuditBad.lean" <<'LEAN'
namespace AuditBad
theorem usesSorry : 1 = 2 := sorry
axiom myAxiom : False
theorem usesAxiom : 1 = 2 := myAxiom.elim
def slowImpl (n : Nat) : Nat := n
@[implemented_by slowImpl] def overridden (n : Nat) : Nat := n
theorem usesOverride : overridden 0 = 0 := rfl
def other (n : Nat) : Nat := n
attribute [implemented_by slowImpl] other
theorem usesNativeDecide : 10 < 20 := by native_decide
/-- An inductive whose constructor's type depends on an axiom. -/
inductive Tainted : Prop where
  | mk (h : myAxiom = myAxiom) : Tainted
theorem usesTainted : Tainted = Tainted := rfl
end AuditBad
LEAN

lake build audit AuditFixture >/dev/null
lake exe audit AuditFixture.Good >/dev/null || fail "positive fixture rejected"

# Semantic audit.
mkdir -p "$tmp/olean"
# Lean (from v4.38.0-rc1) accepts `native_decide` only under `trustEvalAsAxioms`; the option is set
# for this fixture only, so the project-wide ban is unaffected.
lake env lean -DtrustEvalAsAxioms=true --root="$tmp/src" "$tmp/src/AuditBad.lean" -o "$tmp/olean/AuditBad.olean" >/dev/null 2>&1 || fail "negative fixture did not compile"
if out=$(LEAN_PATH="$tmp/olean:$(lake env printenv LEAN_PATH)" .lake/build/bin/audit AuditBad 2>&1); then
  fail "the negative fixture passed the semantic audit"
fi
for expect in \
  'theorem AuditBad.usesSorry depends on axiom sorryAx' \
  'theorem AuditBad.usesAxiom depends on axiom AuditBad.myAxiom' \
  'theorem AuditBad.usesOverride depends on @\[extern\]/@\[implemented_by\] on AuditBad.overridden' \
  'theorem AuditBad.usesNativeDecide depends on axiom' \
  'theorem AuditBad.usesTainted depends on axiom AuditBad.myAxiom' \
  'declares axiom AuditBad.myAxiom' \
  'AuditBad.overridden has @\[extern\]/@\[implemented_by\]' \
  'AuditBad.other has @\[extern\]/@\[implemented_by\]'; do
  grep -q "$expect" <<<"$out" || fail "semantic audit missed: $expect"$'\n'"$out"
done

# Source scan: exit status 1 (findings, not a scan failure), one hit per construct.
set +e; out=$(scripts/audit_source.py "$tmp/src" 2>&1); rc=$?; set -e
[ $rc -eq 1 ] || fail "source scan exited $rc on the negative fixture"$'\n'"$out"
for expect in ':2:sorry' ':3:axiom' ':6:@\[implemented_by' \
              ':9:attribute \[implemented_by' ':10:native_decide'; do
  grep -q "$expect" <<<"$out" || fail "source scan missed: $expect"$'\n'"$out"
done
# Comments and strings are not code: a clean file that mentions the constructs only there.
mkdir -p "$tmp/clean"
cat > "$tmp/clean/C.lean" <<'LEAN'
/- outer /- nested -/ still a comment: sorry axiom -/
def s : String := "sorry -- @[extern \"x\"] axiom"
def c : Char := '"'
-- native_decide
theorem t : True := trivial
LEAN
cat > "$tmp/clean/D.lean" <<'LEAN'
def «sorry» := 1
def n := `sorry
def r := r#"he said "sorry" "#
def i := s!"x {"sorry"} y"
LEAN
scripts/audit_source.py "$tmp/clean" >/dev/null || fail "source scan rejected a clean file"
# Code inside interpolations and attributes split across lines are still scanned.
mkdir -p "$tmp/tricky"
cat > "$tmp/tricky/T.lean" <<'LEAN'
def j := s!"x {(sorry : Nat)} y"
@[
  implemented_by foo]
def k := 1
LEAN
set +e; out=$(scripts/audit_source.py "$tmp/tricky" 2>&1); rc=$?; set -e
[ $rc -eq 1 ] && grep -q 'T.lean:1:sorry' <<<"$out" && grep -q 'T.lean:2:@\[ implemented_by' <<<"$out" \
  || fail "source scan missed interpolated sorry or multi-line attribute"$'\n'"$out"
# Explicit paths are relative to the caller's directory.
set +e; (cd "$tmp" && "$OLDPWD/scripts/audit_source.py" tricky >/dev/null 2>&1); rc=$?; set -e
[ $rc -eq 1 ] || fail "source scan resolved a relative path against the wrong directory (rc=$rc)"
# A file the scanner cannot read is a scan failure (status 2).
mkdir -p "$tmp/unreadable dir"; echo 'def ok := 1' > "$tmp/unreadable dir/X.lean"
chmod 000 "$tmp/unreadable dir/X.lean"
if ! cat "$tmp/unreadable dir/X.lean" >/dev/null 2>&1; then
  set +e; scripts/audit_source.py "$tmp/unreadable dir" >/dev/null 2>&1; rc=$?; set -e
  [ $rc -eq 2 ] || fail "source scan exited $rc on an unreadable file (want 2)"
else
  echo "audit-selftest: running as a user who can read mode-000 files; skipping that case"
fi
chmod 644 "$tmp/unreadable dir/X.lean"
# A missing directory is a scan failure.
set +e; scripts/audit_source.py "$tmp/does-not-exist" >/dev/null 2>&1; rc=$?; set -e
[ $rc -eq 2 ] || fail "source scan exited $rc on a missing directory (want 2)"
# The semantic audit also checks definitions, not only theorems.
cat > "$tmp/src/AuditDef.lean" <<'LEAN'
def proofCarrying : { n : Nat // n = 1 } := ⟨1, sorry⟩
LEAN
lake env lean --root="$tmp/src" "$tmp/src/AuditDef.lean" -o "$tmp/olean/AuditDef.olean" >/dev/null 2>&1 || fail "AuditDef did not compile"
if out=$(LEAN_PATH="$tmp/olean:$(lake env printenv LEAN_PATH)" .lake/build/bin/audit AuditDef 2>&1); then
  fail "a definition depending on sorry passed the semantic audit"
fi
grep -q 'declaration proofCarrying depends on axiom sorryAx' <<<"$out" || fail "semantic audit missed the definition"$'\n'"$out"
echo "audit-selftest: ok"
