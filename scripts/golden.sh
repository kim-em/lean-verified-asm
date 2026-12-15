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
# * the CLI on every case of tests/json/cases.json (its flags, after `--target=x86_64` unless
#   they name a target; `-o X.s`, and `--emit=obj` when
#   that succeeds), and again with `--peephole`;
# * the CLI on every program `json-gen` writes, with the target flags its `index.json` gives
#   (code model, `--cet`), with `--emit=obj` and again with `--peephole`;
# * the data oracle (quick, seed 20261212, its programs kept as under `LXA_KEEP`);
# * the generators frames-gen (seed 1, 300 frames), jump-harness (seed 1, 20 switches), tls-gen,
#   atomics-gen, dynstack-gen (seed 1, each code model), builtins-gen (seed 1, 200),
#   blocks-gen (quick, seed 1), hardening-gen, pic-harness (seed 20261212, 6) and link-oracle,
#   each writing `BASE.s` and the direct objects `BASE.lxa.o` (tests/ElfOut.lean); once with
#   `LXA_PEEPHOLE` unset and once with `LXA_PEEPHOLE=1`, whatever the caller's environment.
# Every x86-64 `.s` is also assembled by `as --64` in its own directory into `BASE.as.o`, with OUTDIR
# mapped to `/golden` in the DWARF directory names, so no path differs between runs; the CLI's
# AArch64 sources (`--target=aarch64`, listed in OUTDIR/a64.list) are hashed but not assembled
# (tests/aarch64/cli.sh assembles them with an AArch64 `as`). The calls
# harness is left out: its generator runs through `lake exe` with thousands of C files, and its
# assembly is covered by the frames and data programs.
# The CLI and the generators run in a staging directory, `$LXA_GOLDEN_STAGE` (default
# `$TMPDIR/lxa-golden-stage`, emptied first), with the CLI's inputs copied there and given by
# relative paths: objects with line information name the working directory (`DW_AT_comp_dir`)
# and the CLI's messages name the input, so runs from different checkouts and into different
# OUTDIRs compare equal. Don't run two at once with the same stage.
# `LXA_CLI` (default `.lake/build/bin/lean-verified-asm`) is the CLI to run; the script stops if
# it isn't an executable that prints its usage.
# Needs `as` and the build of every executable above (`lake build` and the named exes).
set -euo pipefail
start=$PWD
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
[ $# -eq 1 ] || { echo "usage: $0 OUTDIR" >&2; exit 2; }
out=$1; case $out in /*) ;; *) out=$start/$out ;; esac
mkdir -p "$out"; out=$(cd "$out" && pwd)
rm -rf "$out/files"; mkdir -p "$out/files"
cli=${LXA_CLI:-$root/.lake/build/bin/lean-verified-asm}
case $cli in /*) ;; *) cli=$start/$cli ;; esac
[ -f "$cli" ] && [ -x "$cli" ] || { echo "golden: the CLI $cli is not an executable" >&2; exit 2; }
st=0; usage=$("$cli" 2>&1) || st=$?
[ $st -eq 1 ] && [[ $usage == *usage:* ]] ||
  { echo "golden: $cli does not run as the CLI (exit $st): ${usage:0:200}" >&2; exit 2; }
bin=$root/.lake/build/bin
lake build json-gen data-oracle frames-gen jump-harness tls-gen atomics-gen dynstack-gen \
  builtins-gen blocks-gen hardening-gen pic-harness link-oracle >/dev/null
unset LXA_PEEPHOLE
stage=${LXA_GOLDEN_STAGE:-${TMPDIR:-/tmp}/lxa-golden-stage}
rm -rf "$stage"; mkdir -p "$stage/json-gen"
cp -r tests/json/valid tests/json/invalid tests/json/aarch64 "$stage/"
: > "$out/cli.txt"
: > "$out/a64.list"

# run_cli LABEL INPUT OUTBASE FLAGS...: `.s` (and the direct object if that succeeds), run in
# the stage with INPUT relative to it.
run_cli() {
  local label=$1 input=$2 base=$3; shift 3
  local st=0 f
  # Every run is for x86-64: `--target=x86_64` first, unless the flags name a target.
  for f in "$@"; do [[ $f == --target=* ]] && break; done
  [[ ${f:-} == --target=* ]] || set -- --target=x86_64 "$@"
  (cd "$stage" && "$cli" "$input" -o "$base.s" "$@") 2> "$base.err" || st=$?
  { echo "== $label [$*]: exit $st"; cat "$base.err"; } >> "$out/cli.txt"
  # AArch64 source: hashed, not assembled by step 4's x86-64 `as`.
  [[ " $* " == *" --target=aarch64 "* ]] && echo "$base.s" >> "$out/a64.list"
  if [ $st -eq 0 ]; then
    st=0; (cd "$stage" && "$cli" "$input" -o "$base.lxa.o" --emit=obj "$@") 2> "$base.err" || st=$?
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
  run_cli "case $i $file" "$file" "$out/files/json/case$i" "${flags[@]}"
  run_cli "case $i $file" "$file" "$out/files/json/case$i-peephole" "${flags[@]}" --peephole
done < "$out/cases.tsv"

# 2. json-gen's programs, with the flags of its index.json.
mkdir -p "$out/files/json-gen"
"$bin/json-gen" "$stage/json-gen" >/dev/null
python3 - "$stage/json-gen/index.json" > "$out/cases.tsv" <<'PY'
import json, sys
for c in json.load(open(sys.argv[1])):
    print("\t".join([c["name"]] + c["flags"]))
PY
[ -s "$out/cases.tsv" ] || { echo "golden: json-gen wrote no programs" >&2; exit 1; }
while IFS=$'\t' read -r -a f; do
  n=${f[0]}; flags=("${f[@]:1}")
  [ -f "$stage/json-gen/$n.json" ] || { echo "golden: json-gen: no $n.json" >&2; exit 1; }
  run_cli "json-gen $n" "json-gen/$n.json" "$out/files/json-gen/$n" "${flags[@]}"
  run_cli "json-gen $n" "json-gen/$n.json" "$out/files/json-gen/$n-peephole" "${flags[@]}" --peephole
done < "$out/cases.tsv"
rm -f "$out/cases.tsv"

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
# From the stage too: the data oracle's own `as` objects name the working directory.
(cd "$stage" && unset LXA_PEEPHOLE && gens "$out/files/gen")
(cd "$stage" && export LXA_PEEPHOLE=1 && gens "$out/files/gen-peephole")

# 4. Every `.s` through `as`.
find "$out/files" -name '*.s' -print0 | sort -z | while IFS= read -r -d '' s; do
  grep -qxF "$s" "$out/a64.list" && continue
  (cd "$(dirname "$s")" && b=$(basename "$s" .s) &&
    as --64 --debug-prefix-map "$out/files=/golden" "$b.s" -o "$b.as.o" 2>/dev/null) || echo "== as refused ${s#"$out/"}" >> "$out/cli.txt"
done

(cd "$out/files" && find . \( -name '*.s' -o -name '*.o' \) -type f -print0 | sort -z |
  xargs -0 sha256sum) > "$out/sha256.txt"
echo "golden: $(wc -l < "$out/sha256.txt") files hashed, $(grep -c '^== ' "$out/cli.txt") CLI runs logged"
