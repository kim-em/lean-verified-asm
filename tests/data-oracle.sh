#!/usr/bin/env bash
# The data oracle: assembles generated data programs with GNU `as`, and writes them directly
# (`Program.encodeObject`), and compares the sections, symbols and relocations of both objects
# with the Lean side's model (see tests/DataOracle.lean); then compares the two objects of every
# program after normalisation (tests/elf/compare.py).
#   [LXA_KEEP=DIR] tests/data-oracle.sh [quick|large] [SEED]   (LXA_KEEP: keep the programs in DIR)
# Needs `as`, `readelf` and `objdump` (binutils).
set -uo pipefail
cd "$(dirname "$0")/.."
mode=${1:-quick}
seed=${2:-20261212}
lake build data-oracle >/dev/null || { echo "data-oracle: build failed"; exit 2; }
if [ -n "${LXA_KEEP:-}" ]; then tmp=$LXA_KEEP; mkdir -p "$tmp"; else tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT; fi
.lake/build/bin/data-oracle "$mode" "$seed" "$tmp" || exit 1
# Testing item 8: every program's direct object against `as`'s, normalised.
python3 tests/elf/compare.py --pairs --quiet ${LXA_STATS:+--stats "$LXA_STATS"} "$tmp"
