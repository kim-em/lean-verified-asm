#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Comments change nothing (tests/CommentProbe.lean): every program of the JSON corpus and of the
# golden corpus's generators (scripts/golden.sh's list, which leaves out the calls harness), with a comment inserted before every item and at the end of every section
# entry, must be
#   * accepted exactly when the original is, with the same errors (positions mapped back), for
#     its own target and for every code model with and without --cet and --stack-protector,
#     and non-PIC with --assume-copy-relocs and with --assume-canonical-plt;
#   * printed the same apart from the comment lines, and written by --emit=obj to the same bytes,
#     plain and with --peephole (checked in Lean, by `comment-probe` and the generators under
#     LXA_COMMENT_PROBE);
#   * assembled by `as --64` (the one on PATH; CI's is 2.46) to the same object as the original
#     (not with `-g`, whose line rows follow the source lines).
#   tests/comment-probe.sh [quick|wide]
# quick (CI): the JSON fixtures and json-gen's programs, and every generator at small counts.
# wide (nightly): the generators at the golden corpus's counts (scripts/golden.sh), plain and
# under LXA_PEEPHOLE=1.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
mode=${1:-quick}
case $mode in quick|wide) ;; *) echo "usage: $0 [quick|wide]" >&2; exit 2 ;; esac
lake build comment-probe json-gen data-oracle frames-gen jump-harness tls-gen atomics-gen \
  dynstack-gen builtins-gen blocks-gen hardening-gen pic-harness link-oracle >/dev/null
bin=$root/.lake/build/bin
work=$(mktemp -d "${TMPDIR:-/tmp}/comment-probe.XXXXXX")
trap 'rm -rf "$work"' EXIT

# 1. The JSON corpus: tests/json/cases.json (paths relative to tests/json) and json-gen's
# programs (absolute paths), with their flags.
"$bin/json-gen" "$work/json-gen" >/dev/null
python3 - tests/json/cases.json "$work/json-gen" > "$work/list.tsv" <<'PY'
import json, os, sys
for i, c in enumerate(json.load(open(sys.argv[1]))):
    if c.get("exit") == 1:
        continue  # the CLI refuses the flags (a usage error): no program to probe
    if any(f.startswith("--target=") for f in c.get("flags", [])):
        continue  # another target than x86-64's (comment-probe probes for --target=x86_64)
    print("\t".join(["case%d" % i, c["file"]] + c.get("flags", [])))
d = sys.argv[2]
for c in json.load(open(os.path.join(d, "index.json"))):
    print("\t".join(["gen-" + c["name"], os.path.join(d, c["name"] + ".json")] + c["flags"]))
PY
(cd tests/json && "$bin/comment-probe" "$work/json" "$work/list.tsv")

# 2. The generators, each program probed as it is written (a difference fails the generator).
gens() { # DIR: quick or golden counts
  local d=$1 g
  for g in data frames jump tls atomics dynstack-nonpic dynstack-pie dynstack-pic builtins blocks \
    hardening pic link; do mkdir -p "$d/$g"; done
  if [ "$mode" = quick ]; then
    "$bin/data-oracle" quick 1 "$d/data" >/dev/null
    "$bin/frames-gen" 1 40 "$d/frames" >/dev/null
    "$bin/jump-harness" "$d/jump" 1 6 >/dev/null
    "$bin/builtins-gen" 1 60 "$d/builtins" >/dev/null
    "$bin/pic-harness" "$d/pic" 1 3 >/dev/null
  else
    "$bin/data-oracle" quick 20261212 "$d/data" >/dev/null
    "$bin/frames-gen" 1 300 "$d/frames" >/dev/null
    "$bin/jump-harness" "$d/jump" 1 20 >/dev/null
    "$bin/builtins-gen" 1 200 "$d/builtins" >/dev/null
    "$bin/pic-harness" "$d/pic" 20261212 6 >/dev/null
  fi
  "$bin/tls-gen" "$d/tls" >/dev/null
  "$bin/atomics-gen" "$d/atomics" >/dev/null
  for cm in nonpic pie pic; do "$bin/dynstack-gen" 1 "$cm" "$d/dynstack-$cm" >/dev/null; done
  "$bin/blocks-gen" quick 1 "$d/blocks" >/dev/null
  "$bin/hardening-gen" "$d/hardening" >/dev/null
  "$bin/link-oracle" "$d/link" >/dev/null
}
mkdir -p "$work/gen"
(cd "$work/gen" && unset LXA_PEEPHOLE && LXA_COMMENT_PROBE=1 gens "$work/gen")
if [ "$mode" = wide ]; then
  mkdir -p "$work/gen-peephole"
  (cd "$work/gen-peephole" && LXA_PEEPHOLE=1 LXA_COMMENT_PROBE=1 gens "$work/gen-peephole")
fi

# 3. Every pair through `as`, under one file name in one directory (the line information names
# both), into identical objects; a source `as` refuses must be refused with comments too.
mkdir -p "$work/as"
pairs=0; refused=0; bad=0
while IFS= read -r -d '' c; do
  s=${c%.commented.s}.s
  [ -f "$s" ] || { echo "comment-probe: no $s for $c"; bad=$((bad + 1)); continue; }
  a=0; cp "$s" "$work/as/p.s"; (cd "$work/as" && as --64 p.s -o a.o 2>/dev/null) || a=$?
  b=0; cp "$c" "$work/as/p.s"; (cd "$work/as" && as --64 p.s -o b.o 2>/dev/null) || b=$?
  if [ $a -ne 0 ] || [ $b -ne 0 ]; then
    if [ $a -ne 0 ] && [ $b -ne 0 ]; then refused=$((refused + 1))
    else echo "comment-probe: as exits $a on ${s#"$work/"} but $b on its commented form"; bad=$((bad + 1)); fi
  elif ! cmp -s "$work/as/a.o" "$work/as/b.o"; then
    echo "comment-probe: as gives a different object for ${c#"$work/"}"; bad=$((bad + 1))
  fi
  pairs=$((pairs + 1))
  rm -f "$work/as/a.o" "$work/as/b.o"
done < <(find "$work" -name '*.commented.s' -print0 | sort -z)
[ $pairs -gt 0 ] || { echo "comment-probe: no programs" >&2; exit 1; }
echo "comment-probe ($mode): $pairs sources assembled with and without comments ($refused refused \
by as both ways), $bad differing"
[ $bad -eq 0 ]
