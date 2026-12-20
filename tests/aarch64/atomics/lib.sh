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
# atomics_expect_fail NAME LEDGER CHECK CASE: the mutant NAME passes the self-test if LEDGER has
#   `RUN CHECK CASE <cpu> fail ...`; otherwise it fails the harness (prints and returns 1).

atomics_mutate() {
  python3 -I - "$@" <<'PY'
import re, sys
src, dst, fn, edits = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]
lines = open(src).read().split('\n')
try:
    a = lines.index(fn + ':')
except ValueError:
    sys.exit(f'atomics_mutate: no function {fn} in {src}')
b = next(i for i in range(a, len(lines)) if lines[i].lstrip().startswith(f'.size {fn},'))
body = lines[a + 1:b]
for e in edits:
    k, sep = e[0], e[1]
    parts = e[2:].split(sep)
    if k == 's': rx, repl, n = parts[0], parts[1], int(parts[2])
    elif k == 'd': rx, n = parts[0], int(parts[1])
    elif k == 'i': rx, n, text = parts[0], int(parts[1]), sep.join(parts[2:])
    else: sys.exit(f'atomics_mutate: bad edit {e}')
    hits = [i for i, l in enumerate(body) if re.search(rx, l)]
    if len(hits) < n: sys.exit(f'atomics_mutate: {fn}: {rx!r} matches {len(hits)} lines, not {n}')
    i = hits[n - 1]
    if k == 's': body[i] = re.sub(rx, repl, body[i], count=1)
    elif k == 'd': del body[i]
    else: body[i:i] = text.replace('\\t', '\t').split('\\n')
open(dst, 'w').write('\n'.join(lines[:a + 1] + body + lines[b:]))
PY
}

atomics_expect_fail() {
  local name=$1 ledger=$2 check=$3 case=$4
  if grep -q -E "^RUN $check $case [^ ]+ fail" "$ledger"; then
    echo "mutant $name: detected ($check $case: $(grep -m1 -E "^RUN $check $case [^ ]+ fail" "$ledger" | cut -d' ' -f6- | cut -c1-120))"
    return 0
  fi
  echo "FAIL: mutant $name: not detected by $check $case"
  return 1
}
