#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Checks the committed AAPCS64 probe tables (tests/aarch64/abi/, milestone 17) against the Lean
# tables that assert them (tests/A64AbiTsvTests.lean), so that no probe row can be dropped
# silently:
# * every row of every tests/aarch64/abi/*/results.tsv belongs to a known probe: one the Lean
#   tests assert (COVERED), one a later step will (PENDING, with the step), or one that is not an
#   ABI fact (EXCLUDED, with the reason);
# * the TSVs of the GCC versions agree on every row outside EXCLUDED, except the differences
#   listed, each with its reason, in tests/aarch64/abi/differences.tsv (and every listed
#   difference is a real one);
# * every case of a COVERED probe has an entry in the Lean table, and every entry a case;
# * each entry's C declaration is the probe generator's (tests/aarch64/abi/gen.py, run into a
#   scratch directory: the `typedef BODY t_NAME;` lines of its types.h).
# Updating the tables after a new probe run: copy each compiler's results.tsv (and
# compiler.txt) into tests/aarch64/abi/<compiler>/ and gen.py into tests/aarch64/abi/, run this
# script, and add a Lean entry for each case it lists as missing.
#   scripts/check-abi-tsv.py
import os, re, subprocess, sys, tempfile

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
ABI = os.path.join(ROOT, 'tests', 'aarch64', 'abi')
LEAN = os.path.join(ROOT, 'tests', 'A64AbiTsvTests.lean')

# probe -> the Lean table that asserts its rows.
COVERED = {'layout': 'layoutTable'}
# probe -> the step that adds its assertions.
PENDING = {
    'arg': '17.6', 'callee': '17.6', 'ret': '17.6', 'retcaller': '17.6', 'retx0': '17.6',
    'psabi': '17.6', 'asm': '17.6', 'va': '17.7', 'probe': '17.6',
}
# probe -> why its rows are not ABI facts (and are not compared between compilers).
EXCLUDED = {
    'argcopy': 'frame offsets of the caller\'s argument copies, not ABI',
    'argext': 'describes the random test values (whether a sign bit happened to be set)',
    'retext': 'describes the random test values (whether a sign bit happened to be set)',
}
# Cases whose C declaration is not a typedef of gen.py's types.h.
BUILTIN = {'va_list': '__builtin_va_list'}

errors = []
def err(m): errors.append(m)

def read_tsv(path):
    rows = {}
    with open(path) as f:
        header = f.readline().rstrip('\n').split('\t')
        if header != ['compiler', 'probe', 'case', 'item', 'value']:
            err(f'{path}: unexpected header {header}')
        for n, line in enumerate(f, 2):
            line = line.rstrip('\n')
            if not line: continue
            cols = line.split('\t')
            if len(cols) != 5:
                err(f'{path}:{n}: {len(cols)} columns'); continue
            _, probe, case, item, value = cols
            key = (probe, case, item)
            if key in rows and rows[key] != value:
                err(f'{path}:{n}: {key} repeated with a different value')
            rows[key] = value
    return rows

tsvs = {}
for d in sorted(os.listdir(ABI)):
    p = os.path.join(ABI, d, 'results.tsv')
    if os.path.isfile(p): tsvs[d] = read_tsv(p)
if not tsvs:
    sys.exit(f'check-abi-tsv: no {ABI}/*/results.tsv')

# Every probe is known.
for d, rows in tsvs.items():
    for probe in sorted({k[0] for k in rows}):
        if probe not in COVERED and probe not in PENDING and probe not in EXCLUDED:
            err(f'{d}: unknown probe {probe!r} (add it to COVERED, PENDING or EXCLUDED)')

# The compilers agree, outside EXCLUDED and the listed differences.
listed = {}
dpath = os.path.join(ABI, 'differences.tsv')
with open(dpath) as f:
    for n, line in enumerate(f, 1):
        line = line.rstrip('\n')
        if not line or line.startswith('#'): continue
        cols = line.split('\t')
        if len(cols) != 4 or not cols[3].strip():
            err(f'{dpath}:{n}: want probe, case, item and a reason'); continue
        listed[tuple(cols[:3])] = cols[3]
names = list(tsvs)
compared = {d: {k: v for k, v in rows.items() if k[0] not in EXCLUDED} for d, rows in tsvs.items()}
differ = set()
for d in names[1:]:
    a, b = compared[names[0]], compared[d]
    for k in sorted(set(a) | set(b)):
        if a.get(k) != b.get(k):
            differ.add(k)
            if k not in listed:
                err(f'{names[0]} and {d} differ on {k}: {a.get(k)!r} against {b.get(k)!r} '
                    f'(list it, with its reason, in differences.tsv)')
for k in sorted(set(listed) - differ):
    err(f'differences.tsv lists {k}, on which the compilers agree')

# The Lean tables.
lean = open(LEAN).read()
def table(name):
    m = re.search(r'^def ' + name + r'\b.*?:= \[\n(.*?)^\]', lean, re.S | re.M)
    if not m:
        err(f'{LEAN}: no table {name}'); return {}
    entries = {}
    for case, c in re.findall(r'^  \("([^"]+)", "([^"]*)",', m.group(1), re.M):
        if case in entries: err(f'{name}: {case} twice')
        entries[case] = c
    return entries

# The generator's declarations.
decls = dict(BUILTIN)
with tempfile.TemporaryDirectory() as tmp:
    r = subprocess.run([sys.executable, '-I', os.path.join(ABI, 'gen.py'), tmp],
                       capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f'check-abi-tsv: gen.py failed: {r.stderr}')
    for line in open(os.path.join(tmp, 'types.h')):
        m = re.fullmatch(r'typedef (.*) t_([A-Za-z0-9_]+);\n', line)
        if m: decls[m.group(2)] = m.group(1).replace('long_a16_t', 'long_a16')

for probe, tname in COVERED.items():
    entries = table(tname)
    cases = set()
    for d, rows in tsvs.items():
        cases |= {k[1] for k in rows if k[0] == probe}
    for c in sorted(cases - set(entries)):
        err(f'{probe}: case {c} has no entry in {tname}')
    for c in sorted(set(entries) - cases):
        err(f'{tname}: entry {c} has no {probe} rows')
    for c, text in sorted(entries.items()):
        if c not in decls:
            err(f'{tname}: {c} is not a type of gen.py')
        elif ' '.join(decls[c].split()) != ' '.join(text.split()):
            err(f'{tname}: {c} is declared {text!r}, gen.py has {decls[c]!r}')

counts = {}
for rows in tsvs.values():
    for k in rows: counts[k[0]] = counts.get(k[0], 0) + 1
for e in errors: print(f'check-abi-tsv: {e}', file=sys.stderr)
if errors:
    sys.exit(f'check-abi-tsv: {len(errors)} problems')
print(f'check-abi-tsv: {len(tsvs)} compilers ({", ".join(names)}), agreeing; '
      + '; '.join(f'{p}: {counts.get(p, 0)} rows in all, asserted by {t}' for p, t in COVERED.items())
      + '; pending: ' + ', '.join(f'{p} ({s})' for p, s in sorted(PENDING.items()))
      + '; excluded: ' + ', '.join(sorted(EXCLUDED)))
