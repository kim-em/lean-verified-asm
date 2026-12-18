#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
# Milestone 20, step 20.0: GCC's atomics against the plan's mapping and atomicsabi64.
# Usage: gcc/run.sh OUTDIR. Compiles (nothing runs) with the `gcc` on PATH and each
# compiler in LXA_M20_EXTRA_GCC (space-separated), -O2 -mno-outline-atomics, at
# -march=armv8-a, armv8.1-a (LSE), armv8.3-a (LSE+RCPC) and, exploratory, armv8.4-a (LSE2).
# Writes OUTDIR/gcc/{summary.tsv,seqs.tsv,compilers.txt}.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?usage: gcc/run.sh OUTDIR}/gcc
mkdir -p "$out"
read -r -a extra <<< "${LXA_M20_EXTRA_GCC:-}"
python3 -I "$here/gen.py" "$out/atomics.c" "$out/manifest.tsv"
printf 'compiler\tmarch\tfunction\top\torder\tfailure\twidth\tresult\tweak\tgot\tplan-expects\tvs-plan\tvs-atomicsabi64\tzero-dest\tplain-ldr-str\n' > "$out/summary.tsv"
: > "$out/seqs.tsv"; : > "$out/compilers.txt"
for cc in gcc "${extra[@]}"; do
  ver=$("$cc" --version | head -1)
  tag=$(printf '%s' "$ver" | tr -c 'A-Za-z0-9.' '_' | cut -c1-60)
  echo "$tag: $ver ($(command -v "$cc" || echo "$cc"))" >> "$out/compilers.txt"
  for march in armv8-a armv8.1-a armv8.3-a armv8.4-a; do
    o="$out/$tag-$march"
    if ! "$cc" -O2 -mno-outline-atomics -march="$march" -c "$out/atomics.c" -o "$o.o" 2> "$o.log"; then
      echo "compile failed: $cc -march=$march (see $o.log)" >&2; exit 1
    fi
    objdump -dr --no-show-raw-insn "$o.o" > "$o.dis"
    python3 -I "$here/compare.py" "$out/manifest.tsv" "$o.dis" "$tag" "$march" "$o.sum" "$o.seq"
    cat "$o.sum" >> "$out/summary.tsv"; cat "$o.seq" >> "$out/seqs.tsv"
  done
done
awk -F'\t' 'NR>1 {k=$1" "$2; n[k]++; if ($12=="match") m[k]++; if ($12=="libatomic") l[k]++; if ($12=="differs") d[k]++; if ($12=="inline") i[k]++}
  END {for (k in n) printf "%s: %d functions, %d match the plan, %d differ, 16-byte: %d libatomic, %d inline\n", k, n[k], m[k], d[k], l[k], i[k]}' "$out/summary.tsv" | sort | tee "$out/totals.txt"
