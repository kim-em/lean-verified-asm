#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Checks the committed AAPCS64 probe tables (tests/aarch64/abi/, milestone 17) against the Lean
# tables that assert them (tests/A64AbiTsvTests.lean), so that no probe row can be dropped
# silently:
# * each tests/aarch64/abi/<dir>/results.tsv comes from one compiler, whose ID (`gcc-VERSION-TARGET`,
#   as gcc/run.sh writes it) names the version in <dir> and in <dir>/compiler.txt, and no two
#   files share an ID;
# * every row of every tests/aarch64/abi/*/results.tsv belongs to a known probe: one the Lean
#   tests assert (COVERED), one a later step will (PENDING, with the step), or one that is not an
#   ABI fact (EXCLUDED, with the reason);
# * the TSVs of the GCC versions agree on every row outside EXCLUDED, except the differences
#   listed, each with its reason, in tests/aarch64/abi/differences.tsv (and every listed
#   difference is a real one);
# * each TSV has exactly the `layout`, `arg`, `callee`, `va`, `ret` and `retcaller` rows the
#   generator expects (tests/aarch64/abi/gen.py, run into a scratch directory, lists them in
#   expected-rows.tsv: sizeof, alignof and every named member's offset or bit mask; every
#   argument of every case; the va_list facts of each variadic case; each result), and a row for
#   every case it generates (cases.txt);
# * every `callee` and `retcaller` row (the replay of the located values into the compiled
#   callee or caller) is `ok`, unless tests/aarch64/abi/unresolved.tsv lists it with its reason
#   (and every listed row is one that is not `ok`);
# * the Lean table's generated part is what tests/aarch64/abi/c2lean.py makes of the generator's
#   declarations (types.h), so every case has an entry with the generator's C declaration, and
#   no entry is stale.
# After a new probe run (tests/aarch64/abi/run.sh, see docs/CALLS.md), copy each compiler's
# results.tsv and compiler.txt into tests/aarch64/abi/<dir>/, and run this script; after a
# change to gen.py, run it with --write, which regenerates the Lean table.
#   scripts/check-abi-tsv.py [--write]
import os, re, subprocess, sys, tempfile

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
ABI = os.path.join(ROOT, 'tests', 'aarch64', 'abi')
LEAN = os.path.join(ROOT, 'tests', 'A64AbiTsvTests.lean')

# probe -> the Lean table that asserts its rows.
COVERED = {'layout': 'layoutTable'}
# probe -> the step that adds its assertions.
PENDING = {
    'arg': '17.6', 'callee': '17.6', 'ret': '17.6', 'retcaller': '17.6', 'retx0': '17.6',
    'psabi': '17.6', 'asm': '17.6', 'va': '17.7',
}
# probe -> why its rows are not ABI facts (and are not compared between compilers).
EXCLUDED = {
    'argcopy': 'frame offsets of the caller\'s argument copies, not ABI',
    'vaaddr': 'where the callee put its va_list save areas, its own choice (the va rows hold the facts)',
    'argext': 'describes the random test values (whether a sign bit happened to be set)',
    'retext': 'describes the random test values (whether a sign bit happened to be set)',
}
# The probes whose rows replay the located values, and must say `ok`.
REPLAY = {'callee', 'retcaller'}
# Cases whose C declaration is not a typedef of gen.py's types.h.
BUILTIN = {'va_list': '__builtin_va_list'}

errors = []
def err(m): errors.append(m)

WRITE = sys.argv[1:] == ['--write']
if sys.argv[1:] and not WRITE:
    sys.exit('usage: check-abi-tsv.py [--write]')

def read_tsv(path):
    rows = {}
    ids = set()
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
            cid, probe, case, item, value = cols
            ids.add(cid)
            key = (probe, case, item)
            if key in rows and rows[key] != value:
                err(f'{path}:{n}: {key} repeated with a different value')
            rows[key] = value
    return rows, ids

tsvs = {}
seen_ids = {}
for d in sorted(os.listdir(ABI)):
    p = os.path.join(ABI, d, 'results.tsv')
    if not os.path.isfile(p): continue
    tsvs[d], ids = read_tsv(p)
    if len(ids) != 1:
        err(f'{d}: {len(ids)} compiler IDs ({sorted(ids)}), want one'); continue
    cid = ids.pop()
    m = re.fullmatch(r'gcc-(\d+\.\d+\.\d+)-[A-Za-z0-9_.-]+', cid)
    if not m:
        err(f'{d}: compiler ID {cid!r} is not gcc-VERSION-TARGET'); continue
    ver = m.group(1)
    if not d.endswith('-' + ver):
        err(f'{d}: the directory does not name the version of its compiler ID {cid}')
    cpath = os.path.join(ABI, d, 'compiler.txt')
    if not os.path.isfile(cpath) or ver not in open(cpath).read().split():
        err(f'{d}: compiler.txt does not record version {ver} (of {cid})')
    if cid in seen_ids:
        err(f'{d} and {seen_ids[cid]} have the same compiler ID {cid}')
    seen_ids[cid] = d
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

# Every replay passed, or is listed as unresolved.
unresolved = {}
upath = os.path.join(ABI, 'unresolved.tsv')
with open(upath) as f:
    for n, line in enumerate(f, 1):
        line = line.rstrip('\n')
        if not line or line.startswith('#'): continue
        cols = line.split('\t')
        if len(cols) != 4 or cols[0] not in REPLAY or not cols[3].strip():
            err(f'{upath}:{n}: want probe ({", ".join(sorted(REPLAY))}), case, item and a reason'); continue
        unresolved[tuple(cols[:3])] = cols[3]
failing = set()
for d, rows in tsvs.items():
    for k, v in sorted(rows.items()):
        if k[0] in REPLAY and v != 'ok':
            failing.add(k)
            if k not in unresolved:
                err(f'{d}: {k} is {v!r}, not ok (fix the probe, or list it, with its reason, in unresolved.tsv)')
for k in sorted(set(unresolved) - failing):
    err(f'unresolved.tsv lists {k}, which is ok everywhere')

# The Lean tables.
lean = open(LEAN).read()
BEGIN = '-- BEGIN GENERATED by tests/aarch64/abi/c2lean.py (scripts/check-abi-tsv.py --write)\n'
END = '-- END GENERATED\n'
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
    expected = {}
    for l in open(os.path.join(tmp, 'expected-rows.tsv')):
        probe, case, item = l.rstrip('\n').split('\t')
        expected.setdefault(probe, set()).add((case, item))
    gencases = [l.strip() for l in open(os.path.join(tmp, 'cases.txt')) if l.strip()]
    r = subprocess.run([sys.executable, '-I', os.path.join(ABI, 'c2lean.py'), os.path.join(tmp, 'types.h')],
                       capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f'check-abi-tsv: c2lean.py failed: {r.stderr}')
    generated = r.stdout

# The generated part of the Lean table.
if lean.count(BEGIN) != 1 or lean.count(END) != 1:
    sys.exit(f'check-abi-tsv: {LEAN}: no generated part ({BEGIN.strip()} ... {END.strip()})')
i = lean.index(BEGIN) + len(BEGIN); j = lean.index(END)
if lean[i:j] != generated:
    if WRITE:
        lean = lean[:i] + generated + lean[j:]
        open(LEAN, 'w').write(lean)
        print(f'check-abi-tsv: wrote the generated part of {LEAN}')
    else:
        err(f'{LEAN}: the generated part of the table is not c2lean.py\'s output for gen.py '
            f'(scripts/check-abi-tsv.py --write)')

# Every expected row is present, and no other.
for d, rows in tsvs.items():
    for probe, keys in expected.items():
        have = {(k[1], k[2]) for k in rows if k[0] == probe}
        for k in sorted(keys - have): err(f'{d}: no {probe} row {k[0]} {k[1]}')
        for k in sorted(have - keys): err(f'{d}: unexpected {probe} row {k[0]} {k[1]}')
    have_cases = {k[1] for k in rows}
    for c in gencases:
        if c != 'layout' and c not in have_cases: err(f'{d}: no rows for case {c}')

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
