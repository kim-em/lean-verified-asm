#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 data oracle: generates programs the AArch64 checker accepts, assembles each with
# GNU `as`, and compares the sections, symbols, mapping symbols and relocations of the object
# with the Lean side's model (tests/A64DataOracle.lean); also checks the checker's refusals.
#   [LXA_KEEP=DIR] tests/aarch64/data-oracle.sh [quick|large] [SEED]   (LXA_KEEP: keep the programs in a new DIR/run.XXXXXX)
# Needs AArch64 binutils under their native names first on PATH: `as`, `readelf` and `objdump`
# (natively on arm64; elsewhere a cross binutils' directory, as in docs/AARCH64-TOOLCHAIN.md).
# Nothing is linked or run, so LXA_EXEC is not used. The Lean program is the host build.
#
# Further AArch64 binutils (other versions; decision D1: every available version must agree)
# can be given in LXA_A64_EXTRA_BIN, directories of tools under their native names separated
# by spaces: the oracle then runs once more with each first on PATH, as the encoding oracle
# does (tests/aarch64/encoding-oracle.sh).
set -uo pipefail
export LC_ALL=C
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
if [ -n "${LXA_A64_EXTRA_BIN:-}" ] && [ -z "${LXA_A64_ORACLE_INNER:-}" ]; then
  abs=""
  for d in $LXA_A64_EXTRA_BIN; do
    a=$(cd "$d" 2>/dev/null && pwd -P) || { echo "a64-data-oracle: LXA_A64_EXTRA_BIN: no directory $d"; exit 2; }
    abs="$abs $a"
  done
  LXA_A64_EXTRA_BIN=${abs# }
fi
if [ -n "${LXA_KEEP:-}" ]; then mkdir -p "$LXA_KEEP" && LXA_KEEP=$(cd "$LXA_KEEP" && pwd -P); fi
cd "$(dirname "$0")/../.."
tools="as readelf objdump"
if [ -n "${LXA_A64_EXTRA_BIN:-}" ] && [ -z "${LXA_A64_ORACLE_INNER:-}" ]; then
  # Every directory must hold all three tools, or the extra run would silently test the
  # primary ones (or a mix).
  for d in $LXA_A64_EXTRA_BIN; do
    for t in $tools; do
      [ -x "$d/$t" ] || { echo "a64-data-oracle: LXA_A64_EXTRA_BIN: no executable $d/$t"; exit 2; }
    done
  done
  st=0
  LXA_A64_ORACLE_INNER=1 "$self" "$@" || st=$?
  k=0
  for d in $LXA_A64_EXTRA_BIN; do
    k=$((k + 1))
    keep=${LXA_KEEP:+$LXA_KEEP/extra$k}
    s=0; LXA_A64_ORACLE_INNER=1 LXA_A64_ORACLE_DIR="$d" LXA_KEEP="$keep" PATH="$d:$PATH" "$self" "$@" || s=$?
    [ $s -gt $st ] && st=$s
  done
  exit $st
fi
if [ -n "${LXA_A64_ORACLE_DIR:-}" ]; then
  want=$(cd "$LXA_A64_ORACLE_DIR" && pwd -P)
  for t in $tools; do
    got=$(command -v "$t") && got=$(cd "$(dirname "$got")" && pwd -P)
    [ "$got" = "$want" ] || { echo "a64-data-oracle: $t is $(command -v "$t"), not from $LXA_A64_ORACLE_DIR"; exit 2; }
  done
fi
mode=${1:-quick}
seed=${2:-20261216}
lake build a64-data-oracle >/dev/null || { echo "a64-data-oracle: build failed"; exit 2; }
if ! as --version 2>/dev/null | grep -q aarch64; then
  echo "a64-data-oracle: 'as' ($(command -v as)) is not an AArch64 assembler (put AArch64 binutils first on PATH)"
  exit 2
fi
for t in readelf objdump; do
  command -v "$t" >/dev/null || { echo "a64-data-oracle: no $t on PATH"; exit 2; }
done
echo "a64-data-oracle: $(as --version | head -1) ($(command -v as)), $mode, seed $seed"
# Each run writes into a fresh directory (with LXA_KEEP a new one inside it), so the checks below
# read this run's objects only, never those an earlier run left.
if [ -n "${LXA_KEEP:-}" ]; then
  mkdir -p "$LXA_KEEP" && tmp=$(mktemp -d "$LXA_KEEP/run.XXXXXX") || exit 2
  echo "a64-data-oracle: keeping the programs in $tmp"
else tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT; fi
st=0; .lake/build/bin/a64-data-oracle "$mode" "$seed" "$tmp" || st=$?
# Every object the oracle assembled from the printer's output must carry its stack note
# (tests/aarch64/elf_view.py stacknote: one empty .note.GNU-stack with no flags).
objs=(); for o in "$tmp"/*.o; do [ -e "$o" ] && objs+=("$o"); done
if [ ${#objs[@]} -eq 0 ]; then echo "FAIL: the data oracle assembled no object"; [ $st -gt 1 ] || st=1
# In batches (xargs), so that a large run's paths never exceed the argument limit.
elif ! printf '%s\0' "${objs[@]}" | xargs -0 python3 -I tests/aarch64/elf_view.py stacknote; then [ $st -gt 1 ] || st=1
else echo "a64-data-oracle: ${#objs[@]} objects carry the printer's stack note"; fi
exit $st
