#!/usr/bin/env bash
# Prints the module name of every tracked or untracked (non-ignored) Lean file under the
# given source roots, e.g. `scripts/lean-modules.sh LeanX86Asm` → LeanX86Asm LeanX86Asm.Cli ...
set -euo pipefail
cd "$(dirname "$0")/.."
for root in "$@"; do
  git ls-files --cached --others --exclude-standard -- "$root.lean" "$root/*.lean"
done | sed -e 's/\.lean$//' -e 's|/|.|g' | sort -u
