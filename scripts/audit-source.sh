#!/usr/bin/env bash
# Text-level scan of Lean sources for forbidden constructs: sorry/admit/native_decide,
# axiom declarations, and @[extern]/@[implemented_by] in either attribute syntax.
# Complements `lake exe audit`, which checks declarations and theorem dependencies
# semantically. Line comments and block comments are stripped before matching; string
# literals are not, so a string mentioning `sorry` is reported (rephrase it).
#
# Usage: scripts/audit-source.sh [DIR]   (default: the tracked and untracked, non-ignored
# .lean files of this repository; with DIR, every .lean file under DIR)
set -uo pipefail
cd "$(dirname "$0")/.."
pattern='(^|[^A-Za-z_.])(sorry|admit|native_decide)([^A-Za-z_]|$)|^[[:space:]]*(@\[[^]]*\][[:space:]]*)?((private|protected|noncomputable|unsafe|partial)[[:space:]]+)*axiom[[:space:]]|(@\[|attribute[[:space:]]*\[)[^]]*(extern|implemented_by)'
list() {
  if [ $# -gt 0 ]; then find "$1" -name '*.lean' -print0
  else git ls-files -z --cached --others --exclude-standard -- '*.lean'
  fi
}
status=0; scanned=0
while IFS= read -r -d '' f; do
  [ "$f" = scripts/Audit.lean ] && continue   # the auditor names the constructs it looks for
  if ! text=$(sed -e 's/--.*$//' -- "$f" | perl -0pe 's{/-.*?-/}{}gs'); then
    echo "audit-source: cannot read $f" >&2; status=2; continue
  fi
  scanned=$((scanned + 1))
  if hits=$(grep -nE "$pattern" <<<"$text"); then
    sed "s|^|$f:|" <<<"$hits" >&2
    [ $status -eq 0 ] && status=1
  fi
done < <(list "$@")
case $status in
  0) echo "audit-source: $scanned files clean" ;;
  1) echo "audit-source: forbidden constructs found" >&2 ;;
  *) echo "audit-source: scan failed" >&2 ;;
esac
exit $status
