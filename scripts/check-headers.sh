#!/usr/bin/env bash
# Every tracked (and untracked, non-ignored) .lean file starts with the copyright and
# licence header, LICENSE is the Apache License 2.0, and NOTICE names the same holder.
# Exit 1 if anything is missing.
set -euo pipefail
cd "$(dirname "$0")/.."
holder='Copyright (c) 2026 Lean FRO, LLC'
licence='Released under the Apache License 2.0; see LICENSE.'
bad=0
while IFS= read -r f; do
  if [ "$(sed -n 2p "$f")" != "$holder. All rights reserved." ]; then
    echo "check-headers: $f: line 2 is not \"$holder. All rights reserved.\""; bad=1
  fi
  if [ "$(sed -n 3p "$f")" != "$licence" ]; then
    echo "check-headers: $f: line 3 is not \"$licence\""; bad=1
  fi
done < <(git ls-files --cached --others --exclude-standard '*.lean')
grep -qF 'Version 2.0, January 2004' LICENSE && grep -qF 'END OF TERMS AND CONDITIONS' LICENSE ||
  { echo "check-headers: LICENSE is not the Apache License 2.0"; bad=1; }
grep -qxF "$holder" NOTICE || { echo "check-headers: NOTICE does not contain \"$holder\""; bad=1; }
[ $bad -eq 0 ] && echo "check-headers: ok"
exit $bad
