#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The golden corpus: every assembly file and object the test generators and the CLI produce
# from fixed inputs, hashed, so that a refactor can be checked to leave the output unchanged
# (milestone 13's "unchanged in meaning" check G).
#   scripts/golden.sh OUTDIR
# writes OUTDIR/files/... (the outputs), OUTDIR/sha256.txt (`sha256sum` of every `.s` and `.o`
# under files/, sorted by path) and OUTDIR/cli.txt (exit code and stderr of every CLI run).
# Compare two runs with `diff A/sha256.txt B/sha256.txt` and `diff A/cli.txt B/cli.txt` (the
# CLI's stderr starts with the program name).
#
# What is collected, every run deterministic (fixed seeds and counts):
# * the CLI on every case of tests/json/cases.json (its flags; `-o X.s`, and `--emit=obj` when
#   that succeeds), and again with `--peephole`;
# * the CLI on every program `json-gen` writes, with no flags, with `--emit=obj` and with
#   `--peephole`;
# * the data oracle (quick, seed 20261212, its programs kept as under `LXA_KEEP`);
# * the generators frames-gen (seed 1, 300 frames), jump-harness (seed 1, 20 switches), tls-gen,
#   atomics-gen, dynstack-gen (seed 1, each code model), builtins-gen (seed 1, 200),
#   blocks-gen (quick, seed 1), hardening-gen, pic-harness (seed 20261212, 6) and link-oracle,
#   each writing `BASE.s` and the direct objects `BASE.lxa.o` (tests/ElfOut.lean); all of them
#   again under `LXA_PEEPHOLE=1`.
# Every `.s` is also assembled by `as --64` in its own directory into `BASE.as.o`, with OUTDIR
# mapped to `/golden` in the DWARF directory names, so no path differs between runs. The calls harness is left out: its generator runs through `lake exe` with
# thousands of C files, and its assembly is covered by the frames and data programs.
# The CLI's direct objects of programs with line information name the working directory
# (`DW_AT_comp_dir`), so compare runs made from the same checkout path.
# Needs `as` and the build of every executable above (`lake build` and the named exes).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
[ $# -eq 1 ] || { echo "usage: $0 OUTDIR" >&2; exit 2; }
out=$1; mkdir -p "$out"; out=$(cd "$out" && pwd)
rm -rf "$out/files"; mkdir -p "$out/files"
cli=${LXA_CLI:-$root/.lake/build/bin/lean-verified-asm}
bin=$root/.lake/build/bin
lake build json-gen data-oracle frames-gen jump-harness tls-gen atomics-gen dynstack-gen \
  builtins-gen blocks-gen hardening-gen pic-harness link-oracle >/dev/null
: > "$out/cli.txt"

# run_cli LABEL INPUT OUTBASE FLAGS...: `.s` (and the direct object if that succeeds).
run_cli() {
  local label=$1 input=$2 base=$3; shift 3
  local st=0
  "$cli" "$input" -o "$base.s" "$@" 2> "$base.err" || st=$?
  { echo "== $label [$*]: exit $st"; cat "$base.err"; } >> "$out/cli.txt"
  if [ $st -eq 0 ]; then
    st=0; "$cli" "$input" -o "$base.lxa.o" --emit=obj "$@" 2> "$base.err" || st=$?
    { echo "== $label [$* --emit=obj]: exit $st"; cat "$base.err"; } >> "$out/cli.txt"
  fi
  rm -f "$base.err"
}

# 1. The JSON cases.
mkdir -p "$out/files/json"
python3 - tests/json/cases.json > "$out/cases.tsv" <<'PY'
import json, sys
for i, c in enumerate(json.load(open(sys.argv[1]))):
    print("\t".join([str(i), c["file"]] + c.get("flags", [])))
PY
while IFS=$'\t' read -r -a f; do
  i=${f[0]}; file=${f[1]}; flags=("${f[@]:2}")
  run_cli "case $i $file" "tests/json/$file" "$out/files/json/case$i" "${flags[@]}"
  run_cli "case $i $file" "tests/json/$file" "$out/files/json/case$i-peephole" "${flags[@]}" --peephole
done < "$out/cases.tsv"
rm -f "$out/cases.tsv"

# 2. json-gen's programs.
mkdir -p "$out/files/json-gen/in"
"$bin/json-gen" "$out/files/json-gen/in" >/dev/null
# Relative input paths, so the CLI's messages don't depend on OUTDIR.
(cd "$out/files/json-gen" && for p in in/*.json; do
  n=$(basename "$p" .json)
  run_cli "json-gen $n" "$p" "$n"
  run_cli "json-gen $n" "$p" "$n-peephole" --peephole
done)

# 3. The generators, plain and under LXA_PEEPHOLE=1.
gens() { # DIR
  local d=$1 g
  for g in data frames jump tls atomics dynstack-nonpic dynstack-pie dynstack-pic builtins blocks \
    hardening pic link; do mkdir -p "$d/$g"; done
  "$bin/data-oracle" quick 20261212 "$d/data" >/dev/null
  "$bin/frames-gen" 1 300 "$d/frames" >/dev/null
  "$bin/jump-harness" "$d/jump" 1 20 >/dev/null
  "$bin/tls-gen" "$d/tls" >/dev/null
  "$bin/atomics-gen" "$d/atomics" >/dev/null
  for cm in nonpic pie pic; do "$bin/dynstack-gen" 1 "$cm" "$d/dynstack-$cm" >/dev/null; done
  "$bin/builtins-gen" 1 200 "$d/builtins" >/dev/null
  "$bin/blocks-gen" quick 1 "$d/blocks" >/dev/null
  "$bin/hardening-gen" "$d/hardening" >/dev/null
  "$bin/pic-harness" "$d/pic" 20261212 6 >/dev/null
  "$bin/link-oracle" "$d/link" >/dev/null
}
gens "$out/files/gen"
LXA_PEEPHOLE=1 gens "$out/files/gen-peephole"

# 4. Every `.s` through `as`.
find "$out/files" -name '*.s' -print0 | sort -z | while IFS= read -r -d '' s; do
  (cd "$(dirname "$s")" && b=$(basename "$s" .s) &&
    as --64 --debug-prefix-map "$out/files=/golden" "$b.s" -o "$b.as.o" 2>/dev/null) || echo "== as refused ${s#"$out/"}" >> "$out/cli.txt"
done

(cd "$out/files" && find . \( -name '*.s' -o -name '*.o' \) -type f -print0 | sort -z |
  xargs -0 sha256sum) > "$out/sha256.txt"
echo "golden: $(wc -l < "$out/sha256.txt") files hashed, $(grep -c '^== ' "$out/cli.txt") CLI runs logged"
