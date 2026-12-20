# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 atomics harness's shared helpers (milestone 20, step 20.20a), sourced by run.sh,
# compare.sh and litmus.sh.
#
# atomics_mutate IN OUT FUNC EDIT...: copies the assembly file IN to OUT with the function FUNC
#   (its lines from `FUNC:` to its `.size`) edited, failing unless every edit applies exactly as
#   specified. An EDIT is
#     s/REGEX/REPL/N   replace the N-th (1-based) line of the function matching REGEX (Python
#                      syntax; the whole line's match replaced by REPL, with \1 groups)
#     d/REGEX/N        delete the N-th matching line
#     i/REGEX/N/TEXT   insert TEXT (\t a tab, \n between lines) before the N-th matching line
#   The separator is the edit's second character, so a REGEX may contain `/` with another one.
# atomics_features LSE RCPC FEATURES [WANT...]: natively, AT_HWCAP's FEAT_LSE and FEAT_LRCPC (the
#   driver's or the engine's, 0 or 1) must agree with FEATURES, /proc/cpuinfo's Features line, on
#   `atomics` and `lrcpc`, and each feature WANT (LXA_A64_REQUIRE_CPU_FEATURES: atomics, lrcpc)
#   must be present; prints a tagged diagnostic per problem and returns 1 if there is one.
# tool DIR WANT VERDICT CMD...: every tool the scripts judge (the driver, the engine, the
#   comparator, matrix.py's verdicts) runs through this: CMD runs with DIR fresh (removed and
#   made), its stdout in DIR/out and stderr in DIR/err, and its exit status (left in DIR/status)
#   must be one of WANT (comma-separated) and, unless VERDICT is empty, a line of DIR/out must
#   match the ERE VERDICT, its verdict line; otherwise it prints the tagged diagnostic and
#   returns 1. The caller then validates DIR/out whole through matrix.py's record layer.
# vtool DIR SPEC CMD...: `tool` for a verdict, SPEC `S=ERE;S=ERE...`: the status must be one of
#   the Ss, and DIR/out must have exactly one verdict line (a line matching any of the EREs), and
#   it must match that status's own ERE: a missing, repeated or contradicting verdict line is
#   refused, as tool.verdict.

atomics_mutate() {
  python3 -I - "$@" <<'PY'
import re, sys
src, dst, fn, edits = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]
lines = open(src).read().split('\n')
try:
    a = lines.index(fn + ':')
except ValueError:
    sys.exit(f'atomics_mutate: [harness] no function {fn} in {src}')
b = next(i for i in range(a, len(lines)) if lines[i].lstrip().startswith(f'.size {fn},'))
body = lines[a + 1:b]
for e in edits:
    k, sep = e[0], e[1]
    parts = e[2:].split(sep)
    if k == 's': rx, repl, n = parts[0], parts[1], int(parts[2])
    elif k == 'd': rx, n = parts[0], int(parts[1])
    elif k == 'i': rx, n, text = parts[0], int(parts[1]), sep.join(parts[2:])
    else: sys.exit(f'atomics_mutate: [harness] bad edit {e}')
    hits = [i for i, l in enumerate(body) if re.search(rx, l)]
    if len(hits) < n: sys.exit(f'atomics_mutate: [harness] {fn}: {rx!r} matches {len(hits)} lines, not {n}')
    i = hits[n - 1]
    if k == 's': body[i] = re.sub(rx, repl, body[i], count=1)
    elif k == 'd': del body[i]
    else: body[i:i] = text.replace('\\t', '\t').split('\\n')
open(dst, 'w').write('\n'.join(lines[:a + 1] + body + lines[b:]))
PY
}

atomics_features() {
  local l=$1 r=$2 feat=$3 st=0 p name v has f
  shift 3
  for p in "atomics $l" "lrcpc $r"; do
    read -r name v <<< "$p"
    has=0; grep -qw "$name" <<< "$feat" && has=1
    [ "$has" = "$v" ] || { echo "[claim run.hwcap] AT_HWCAP says $name $v, /proc/cpuinfo says $has"; st=1; }
  done
  for f in "$@"; do
    case $f in atomics) v=$l ;; lrcpc) v=$r ;; *) echo "[harness] unknown feature $f"; st=1; continue ;; esac
    [ "$v" = 1 ] || { echo "[claim run.require-features] the CPU lacks $f, which LXA_A64_REQUIRE_CPU_FEATURES requires"; st=1; }
  done
  return $st
}

tool() {
  local d=$1 want=$2 verdict=$3 st=0
  shift 3
  rm -rf "$d"; mkdir -p "$d"
  "$@" > "$d/out" 2> "$d/err" || st=$?
  echo "$st" > "$d/status"
  case ",$want," in *",$st,"*) ;; *) echo "[claim tool.exit] $* exited $st, not $want: $(tail -1 "$d/err" | cut -c1-160)"; return 1 ;; esac
  [ -z "$verdict" ] || grep -qE -- "$verdict" "$d/out" ||
    { echo "[claim tool.verdict] $* (exit $st) printed no verdict line /$verdict/: $(tail -1 "$d/out" | cut -c1-120)"; return 1; }
}

vtool() {
  local d=$1 spec=$2 want="" st re p ps
  shift 2
  IFS=';' read -r -a ps <<< "$spec"
  for p in "${ps[@]}"; do want="${want:+$want,}${p%%=*}"; done
  tool "$d" "$want" '' "$@" || return 1
  st=$(cat "$d/status")
  for p in "${ps[@]}"; do [ "${p%%=*}" = "$st" ] && re=${p#*=}; done
  local all n
  all=$(for p in "${ps[@]}"; do printf '%s|' "(${p#*=})"; done)
  n=$(grep -cE -- "${all%|}" "$d/out")
  [ "$n" = 1 ] && grep -qE -- "$re" "$d/out" ||
    { echo "[claim tool.verdict] $* exited $st with $n verdict lines, not exactly one matching /$re/: $(grep -E -- "${all%|}" "$d/out" | head -2 | tr '\n' ' ' | cut -c1-160)"; return 1; }
}
