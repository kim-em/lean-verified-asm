# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 atomics gates' shared helper (milestone 20, step 20.20a), sourced by run.sh.
#
# atomics_mutate FILE FUNC EDIT: edits the function FUNC (its lines from `FUNC:` to the next
#   `.Lend_FUNC:` or `.size FUNC,`) of the assembly file FILE in place, failing (exit 1) unless the
#   edit's pattern matches exactly one of its lines. An EDIT is
#     s/REGEX/REPL    replace the match (Python syntax; \t and \n allowed in REPL)
#     d/REGEX         delete the line
#     i/REGEX/TEXT    insert the line TEXT before it
atomics_mutate() {
  python3 -I - "$@" <<'PY'
import re, sys
path, fn, e = sys.argv[1:4]
lines = open(path).read().split('\n')
a = lines.index(fn + ':')
b = next(i for i in range(a, len(lines))
         if lines[i] == f'.Lend_{fn}:' or lines[i].lstrip().startswith(f'.size {fn},'))
k, parts = e[0], e[2:].split(e[1])
hits = [i for i in range(a + 1, b) if re.search(parts[0], lines[i])]
if len(hits) != 1: sys.exit(f'atomics_mutate: {fn}: /{parts[0]}/ matches {len(hits)} lines, not 1')
i = hits[0]
if k == 's': lines[i] = re.sub(parts[0], parts[1], lines[i], count=1)
elif k == 'd': del lines[i]
elif k == 'i': lines.insert(i, parts[1])
else: sys.exit(f'atomics_mutate: bad edit {e}')
open(path, 'w').write('\n'.join(lines))
PY
}
