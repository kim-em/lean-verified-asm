#!/usr/bin/env bash
# The data oracle: assembles generated data programs with GNU `as` and compares sections,
# symbols and relocations with the Lean side (see tests/DataOracle.lean).
#   tests/data-oracle.sh [quick|large] [SEED]
# Needs `as`, `readelf` and `objdump` (binutils).
set -uo pipefail
cd "$(dirname "$0")/.."
mode=${1:-quick}
seed=${2:-20261212}
lake build data-oracle >/dev/null || { echo "data-oracle: build failed"; exit 2; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/data-oracle "$mode" "$seed" "$tmp"
