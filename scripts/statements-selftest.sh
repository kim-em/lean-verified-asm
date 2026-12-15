#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Checks the statement dump's normalising options (scripts/Statements.lean): a fixture module
# is generated in a scratch directory (it is never part of the repository's Lean code),
# compiled, and dumped; pairs of its theorems must hash equal or different under the options:
# * `--explicit` drops an implicit argument that a type abbreviation's binder hides;
# * `--erase` counts the binders behind an abbreviation, and the application it exposes is
#   normalised in turn, each argument filtered once;
# and malformed commands (a missing value, an option as a value) fail before importing.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail() { echo "statements-selftest: $*" >&2; exit 1; }

mkdir -p "$tmp/src" "$tmp/olean"
cat > "$tmp/src/StmtFixture.lean" <<'LEAN'
namespace StmtFixture
abbrev Fn := {n : Nat} → Nat → Prop
def p : Fn := fun _ => True
abbrev UnboxT := {α : Type} → α → α
def unbox : UnboxT := fun x => x
def f {_n : Nat} (_m : Nat) : Prop := True
-- `--explicit StmtFixture.p`: the implicit `n` is behind `Fn`.
theorem pa : @p 42 5 := trivial
theorem pb : @p 7 5 := trivial
theorem pc : @p 7 6 := trivial
-- `--erase StmtFixture.unbox`: two binders, both behind `UnboxT`.
theorem ua : unbox (5 : Nat) = 5 := rfl
theorem ub : (5 : Nat) = 5 := rfl
-- Both: the exposed `@f 42 5` drops `42` and keeps `5`.
theorem ea : unbox (@f 42) 5 := trivial
theorem eb : @f 9 5 := trivial
theorem ec : @f 9 6 := trivial
end StmtFixture
LEAN

lake build statements >/dev/null
lake env lean --root="$tmp/src" "$tmp/src/StmtFixture.lean" -o "$tmp/olean/StmtFixture.olean" \
  >/dev/null 2>&1 || fail "fixture did not compile"
dump() { LEAN_PATH="$tmp/olean:$(lake env printenv LEAN_PATH)" .lake/build/bin/statements "$@"; }
# hash OUT NAME: the hash of theorem NAME in dump OUT.
hash() { grep "^StmtFixture\.$2 " <<<"$1" | cut -d' ' -f2; }
same() { [ "$(hash "$1" "$2")" = "$(hash "$1" "$3")" ] || fail "$4: $2 and $3 differ"$'\n'"$1"; }
diff_() { [ "$(hash "$1" "$2")" != "$(hash "$1" "$3")" ] || fail "$4: $2 and $3 agree"$'\n'"$1"; }

plain=$(dump StmtFixture 2>/dev/null)
diff_ "$plain" pa pb "no options"
diff_ "$plain" ua ub "no options"
diff_ "$plain" ea eb "no options"

out=$(dump --explicit StmtFixture.p StmtFixture 2>/dev/null)
same "$out" pa pb "--explicit through an abbreviation"
diff_ "$out" pb pc "--explicit keeps explicit arguments"

out=$(dump --erase StmtFixture.unbox StmtFixture 2>/dev/null)
same "$out" ua ub "--erase through an abbreviation"

out=$(dump --erase StmtFixture.unbox --explicit StmtFixture.f StmtFixture 2>/dev/null)
same "$out" ea eb "--erase exposing an --explicit application"
diff_ "$out" ea ec "--erase then --explicit keeps the exposed explicit argument"

# Malformed commands fail, and before importing (the module named does not exist).
for bad in "--explicit --erase NoSuchModule" "--erase" "--rename" "--rename noequals NoSuchModule" \
    "--unfold -x NoSuchModule" "--frobnicate NoSuchModule"; do
  # shellcheck disable=SC2086
  if err=$(dump $bad 2>&1); then fail "accepted: $bad"; fi
  grep -q "statements: " <<<"$err" || fail "no usage error for: $bad"$'\n'"$err"
  if grep -qi "unknown module\|object file .* does not exist" <<<"$err"; then
    fail "imported before rejecting: $bad"$'\n'"$err"
  fi
done
echo "statements-selftest: ok"
