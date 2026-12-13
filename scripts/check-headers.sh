#!/usr/bin/env bash
# Every tracked (and untracked, non-ignored) .lean file starts with the copyright header,
# and LICENSE names the same holder. Exit 1 if any file is missing it.
set -euo pipefail
cd "$(dirname "$0")/.."
holder='Copyright (c) 2026 Lean FRO, LLC'
bad=0
while IFS= read -r f; do
  if [ "$(sed -n 2p "$f")" != "$holder. All rights reserved." ]; then
    echo "check-headers: $f: line 2 is not \"$holder. All rights reserved.\""; bad=1
  fi
done < <(git ls-files --cached --others --exclude-standard '*.lean')
grep -qxF "$holder" LICENSE || { echo "check-headers: LICENSE does not contain \"$holder\""; bad=1; }
[ $bad -eq 0 ] && echo "check-headers: ok"
exit $bad
