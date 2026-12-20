#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Direct ELF output (PLAN.md, milestone 12 and Testing item 8): runs the harnesses that
# assemble and link test programs with LXA_EMIT=obj, so they link and run the objects
# `Program.encodeObject` writes instead of `as`'s, and each one ends by comparing every
# program's direct object with `as`'s object for its printed source (tests/elf/compare.py,
# via `lxa_compare` in tests/elf/lib.sh). The data oracle and the JSON fixtures compare their
# objects in every run (CI steps "Data oracle" and "JSON fixtures"), so they are not repeated.
#   tests/elf/run.sh [quick|long] [SEED]
# quick: the CI sizes of each harness; long: their nightly sizes with one SEED (default: the
# day of the year). Prints the comparison summary of every harness and their totals.
# Under LXA_PEEPHOLE=1 (CI step "Harnesses with --peephole") every program goes through the
# checked peephole pass first, the blocks harness's with `noabi` (see ci.yml).
set -uo pipefail
cd "$(dirname "$0")/../.."
mode=${1:-quick}
seed=${2:-$(date -u +%j | sed 's/^0*//')}
export LXA_EMIT=obj
stats=$(mktemp); trap 'rm -f "$stats"' EXIT
export LXA_STATS=$stats
fail=0
step() {
  echo "== $*"
  if ! "$@"; then echo "FAIL: $*"; fail=1; fi
}
case "$mode" in
  quick)
    step tests/link-oracle.sh
    step tests/pic-harness.sh quick
    step tests/calls-harness.sh quick
    step tests/frames/run.sh 150 1 2 22 44
    step tests/builtins/run.sh 200 32 1 2
    step env LXA_PEEPHOLE="${LXA_PEEPHOLE:+noabi}" tests/blocks/run.sh full 1
    step tests/jump-harness.sh quick
    step tests/dynstack/run.sh quick
    step tests/hardening/run.sh
    step tests/atomics/run.sh 2000
    step tests/atomics/mp.sh
    step tests/tls/run.sh
    ;;
  long)
    step tests/link-oracle.sh
    step tests/pic-harness.sh long "$seed"
    step tests/calls-harness.sh long "$seed"
    step tests/frames/run.sh 2000 "$seed"
    step tests/builtins/run.sh 2000 1000 "$seed"
    step env LXA_PEEPHOLE="${LXA_PEEPHOLE:+noabi}" tests/blocks/run.sh full "$seed"
    step tests/jump-harness.sh long "$seed"
    step tests/dynstack/run.sh long "$seed"
    step tests/hardening/run.sh
    step tests/atomics/run.sh 20000
    step tests/atomics/mp.sh 4000
    step tests/tls/run.sh 3
    ;;
  *) echo "usage: tests/elf/run.sh [quick|long] [SEED]"; exit 2 ;;
esac
# Totals over the harnesses' comparison summaries.
python3 - "$stats" <<'PY'
import re, sys
keys = ["objects", "failures", "identical", "sections", "decoded", "relsame", "relsecs", "lines", "linesame"]
tot = dict.fromkeys(keys, 0)
pat = re.compile(r"elf-compare: (\d+) objects, (\d+) failures; sections: (\d+)/(\d+) byte-identical, "
                 r"(\d+) decoded-equal; relocation sections: (\d+)/(\d+) identical entry lists; "
                 r"(\d+) with line information, (\d+) with")
n = 0
for line in open(sys.argv[1]):
    m = pat.match(line)
    if m:
        n += 1
        for k, v in zip(keys, m.groups()):
            tot[k] += int(v)
print(f"direct ELF output: {n} comparisons, {tot['objects']} objects, {tot['failures']} failures; "
      f"sections: {tot['identical']}/{tot['sections']} byte-identical, {tot['decoded']} decoded-equal; "
      f"relocation sections: {tot['relsame']}/{tot['relsecs']} identical entry lists; "
      f"{tot['lines']} with line information ({tot['linesame']} byte-identical)")
PY
if [ "$fail" = 0 ]; then echo "direct ELF output: ok"; else echo "direct ELF output: FAILED"; exit 1; fi
