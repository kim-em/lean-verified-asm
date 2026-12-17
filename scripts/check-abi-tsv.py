#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Checks the committed AAPCS64 probe tables (tests/aarch64/abi/, milestone 17) against the Lean
# tables that assert them (tests/A64AbiTsvTests.lean), so that no probe row can be dropped
# silently:
# * each tests/aarch64/abi/<dir>/results.tsv comes from one compiler, whose ID (`gcc-VERSION-TARGET`,
#   as gcc/run.sh writes it) names the version in <dir> and in <dir>/compiler.txt, no two
#   files share an ID, no <dir> has a compiler.txt without its results.tsv, and the baseline
#   tables (BASELINES) are present;
# * every row of every tests/aarch64/abi/*/results.tsv belongs to a known probe: one the Lean
#   tests assert (COVERED: the layout rows against `layoutTable`; ASSERTED: the passing rows
#   against the AAPCS64 classifier, each by the Lean definition named, which must exist), one a
#   later step will (PENDING, with the step), or one that is not an ABI fact (EXCLUDED, with the
#   reason);
# * the TSVs of the GCC versions agree on every row outside EXCLUDED, except the differences
#   listed, each with its reason and every compiler's value, in
#   tests/aarch64/abi/differences.tsv (every listed difference is a real one, and every
#   compiler still has the value recorded for it). A type a compiler rejects is one `unsupported` row (run.sh leaves
#   the type, and every case using it, out for that compiler), accepted only when
#   differences.tsv lists it; the cases left out are not compared, and the rows expected of that
#   compiler are those of gen.py --exclude; no table has a row, other than `unsupported`, for a
#   case its compiler does not generate;
# * each TSV has exactly the `layout`, `arg`, `callee`, `va`, `ret` and `retcaller` rows the
#   generator expects (tests/aarch64/abi/gen.py, run into a scratch directory, lists them in
#   expected-rows.tsv: sizeof, alignof and every named member's offset or bit mask; every
#   argument of every case; the va_list facts of each variadic case; each result), and a row for
#   every case it generates (cases.txt), one `asm` row per function of narrowcall.c, the
#   generator's member items being those of the
#   declarations as c2lean.py parses them;
# * every `callee` and `retcaller` row (the replay of the located values into the compiled
#   callee or caller) is `ok`, unless tests/aarch64/abi/unresolved.tsv lists it with its reason
#   (and every listed row is one that is not `ok`);
# * the Lean table's generated part is what tests/aarch64/abi/c2lean.py makes of the generator's
#   declarations (types.h) and mask fields (masks.txt), so every case has an entry with the
#   generator's C declaration and the bytes its probe values set, and no entry is stale; every
#   type an `arg` or `ret` row names has an entry;
# * the Lean table of narrowcall.c's functions (`narrowTable`, what each does with narrow
#   integers, for the `asm` rows) has exactly its functions, each with its C text.
# After a new probe run (tests/aarch64/abi/run.sh, see docs/CALLS.md), copy each compiler's
# results.tsv and compiler.txt into tests/aarch64/abi/<dir>/, and run this script; after a
# change to gen.py, run it with --write, which regenerates the Lean table.
#   scripts/check-abi-tsv.py [--write]
import hashlib, os, re, subprocess, sys, tempfile

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
ABI = os.path.join(ROOT, 'tests', 'aarch64', 'abi')
LEAN = os.path.join(ROOT, 'tests', 'A64AbiTsvTests.lean')

# probe -> the Lean table that asserts its rows.
COVERED = {'layout': 'layoutTable'}
# probe -> the Lean definition that asserts its rows against the classifier
# (`AArch64Asm.Call.classify`; tests/A64AbiTsvTests.lean, "The passing half").
ASSERTED = {
    'arg': 'argCaseFailures', 'ret': 'retFailure', 'callee': 'passingFailures',
    'retcaller': 'passingFailures', 'psabi': 'noteRule', 'asm': 'asmFailures',
}
# probe -> the step that adds its assertions.
PENDING = {'va': '17.7'}
# probe -> why its rows are not ABI facts (and are not compared between compilers).
EXCLUDED = {
    'argcopy': 'frame offsets of the caller\'s argument copies, not ABI',
    'retx0': 'x0 after an indirect result, which AAPCS64 does not specify (the result is in the x8 buffer: ret, retcaller)',
    'fpdrop': 'an FP register that changed between the dumps but that the replay does not need (left out of the row)',
    'vaaddr': 'where the callee put its va_list save areas, its own choice (the va rows hold the facts)',
    'argext': 'describes the random test values (whether a sign bit happened to be set)',
    'retext': 'describes the random test values (whether a sign bit happened to be set)',
}
# The baseline tables, which must be present (more compilers are found by listing the directory).
BASELINES = ['arm-15.2.1', 'ubuntu-15.2.0', 'ubuntu-13.3.0']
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
            if key in rows:
                err(f'{path}:{n}: {key} repeated')
            rows[key] = value
    return rows, ids

tsvs = {}
seen_ids = {}
for d in sorted(os.listdir(ABI)):
    p = os.path.join(ABI, d, 'results.tsv')
    if not os.path.isfile(p):
        if os.path.exists(os.path.join(ABI, d, 'compiler.txt')):
            err(f'{d}: compiler.txt but no results.tsv')
        continue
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
for d in BASELINES:
    if d not in tsvs: err(f'{d}: the baseline table {d}/results.tsv is missing')

# Every probe is known.
for d, rows in tsvs.items():
    for probe in sorted({k[0] for k in rows}):
        if probe not in COVERED and probe not in ASSERTED and probe not in PENDING \
                and probe not in EXCLUDED and probe != 'unsupported':
            err(f'{d}: unknown probe {probe!r} (add it to COVERED, ASSERTED, PENDING or EXCLUDED)')

# The generator's declarations, and what it generates for each compiler: every type, less those
# the compiler rejected (its `unsupported` rows, which run.sh got by rerunning gen.py with
# --exclude).
def run_gen(tmp, exclude):
    r = subprocess.run([sys.executable, '-I', os.path.join(ABI, 'gen.py'), tmp]
                       + (['--exclude', ','.join(sorted(exclude))] if exclude else []),
                       capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f'check-abi-tsv: gen.py failed: {r.stderr}')
    expected = {}
    for l in open(os.path.join(tmp, 'expected-rows.tsv')):
        probe, case, item = l.rstrip('\n').split('\t')
        expected.setdefault(probe, set()).add((case, item))
    gencases = [l.strip() for l in open(os.path.join(tmp, 'cases.txt')) if l.strip()]
    # every case column a row can have: the cases, the types (layout) and the translation units
    universe = set(gencases) | {k[0] for k in expected.get('layout', set())} \
        | {l.split()[0] for l in open(os.path.join(tmp, 'tus.txt')) if l.strip()}
    return expected, gencases, universe

decls = dict(BUILTIN)
with tempfile.TemporaryDirectory() as tmp:
    expected, gencases, universe = run_gen(tmp, set())
    for line in open(os.path.join(tmp, 'types.h')):
        m = re.fullmatch(r'typedef (.*) t_([A-Za-z0-9_]+);\n', line)
        if m: decls[m.group(2)] = m.group(1).replace('long_a16_t', 'long_a16')
    alltypes = [l.strip() for l in open(os.path.join(tmp, 'decls.txt')) if l.strip()]
    r = subprocess.run([sys.executable, '-I', os.path.join(ABI, 'c2lean.py'), '--members', os.path.join(tmp, 'types.h')],
                       capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f'check-abi-tsv: c2lean.py --members failed: {r.stderr}')
    parsed = {tuple(l.split('\t')) for l in r.stdout.splitlines()}
    r = subprocess.run([sys.executable, '-I', os.path.join(ABI, 'c2lean.py'), os.path.join(tmp, 'types.h'),
                        os.path.join(tmp, 'masks.txt')],
                       capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f'check-abi-tsv: c2lean.py failed: {r.stderr}')
    generated = r.stdout
per = {}       # compiler -> (expected, gencases, the cases left out for it)
for d, rows in tsvs.items():
    excl = {k[1] for k in rows if k[0] == 'unsupported'}
    for k, v in rows.items():
        if k[0] == 'unsupported' and (k[1] not in alltypes or k[2] != '-' or v != 'rejected'):
            err(f'{d}: {k} = {v!r} is not an `unsupported` row of a gen.py type (TYPE, -, rejected)')
    excl &= set(alltypes)
    if not excl:
        per[d] = (expected, gencases, set()); continue
    with tempfile.TemporaryDirectory() as tmp:
        e, g, u = run_gen(tmp, excl)
    per[d] = (e, g, universe - u)

# The compilers agree, outside EXCLUDED and the listed differences. A listed difference records
# each compiler's value (ABSENT when it has no such row; a SHA-256 prefix for a long value), and
# holds only while every compiler still has exactly that value.
ABSENT = '(absent)'
def recorded_form(v):
    if v is None: return ABSENT
    return v if len(v) <= 64 else 'sha256:' + hashlib.sha256(v.encode()).hexdigest()[:16]
listed = {}    # (probe, case, item) -> (reason, {compiler directory: recorded value})
dpath = os.path.join(ABI, 'differences.tsv')
with open(dpath) as f:
    for n, line in enumerate(f, 1):
        line = line.rstrip('\n')
        if not line or line.startswith('#'): continue
        cols = line.split('\t')
        if len(cols) != 6 or not cols[5].strip():
            err(f'{dpath}:{n}: want probe, case, item, compiler, value and a reason'); continue
        k, d, v, why = tuple(cols[:3]), cols[3], cols[4], cols[5]
        if d not in tsvs: err(f'{dpath}:{n}: {d} is not a table directory'); continue
        reason, vals = listed.setdefault(k, (why, {}))
        if why != reason: err(f'{dpath}:{n}: {k} has two reasons')
        if d in vals: err(f'{dpath}:{n}: {k} {d} twice')
        vals[d] = v
names = list(tsvs)
# A table has no rows for a case its compiler did not generate, except the `unsupported` marker.
for d, rows in tsvs.items():
    for k in sorted(rows):
        if k[0] != 'unsupported' and k[1] in per[d][2]:
            err(f'{d}: row {k} for a case it does not generate (it rejects a type the case uses)')
compared = {d: {k: v for k, v in rows.items() if k[0] not in EXCLUDED} for d, rows in tsvs.items()}
differ = set()
# Each row is compared across every compiler that generated its case (a case a compiler left
# out, because of a type it rejected, is not one of its rows; its `unsupported` row is).
for k in sorted(set().union(*compared.values())):
    have = {d: compared[d].get(k) for d in names if k[0] == 'unsupported' or k[1] not in per[d][2]}
    if len(set(have.values())) > 1:
        differ.add(k)
        if k not in listed:
            err(f'the compilers differ on {k}: '
                + ', '.join(f'{d} {v!r}' for d, v in have.items())
                + ' (list it, with its reason, in differences.tsv)')
for k in sorted(set(listed) - differ):
    err(f'differences.tsv lists {k}, on which the compilers agree')
for k in sorted(set(listed) & differ):
    have = {d: recorded_form(compared[d].get(k)) for d in names
            if k[0] == 'unsupported' or k[1] not in per[d][2]}
    rec = listed[k][1]
    for d in sorted(set(have) | set(rec)):
        if d not in rec:
            err(f'differences.tsv: {k} records no value for {d} (it has {have[d]!r})')
        elif d not in have:
            err(f'differences.tsv: {k} records {rec[d]!r} for {d}, which does not generate its case')
        elif rec[d] != have[d]:
            err(f'differences.tsv: {k} records {rec[d]!r} for {d}, which has {have[d]!r}')
for d, rows in tsvs.items():
    for k in sorted(rows):
        if k[0] == 'unsupported' and k not in listed:
            err(f'{d}: rejects type {k[1]}: list {k}, with its reason, in differences.tsv')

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

# The generator expects a layout row for every named member that c2lean.py parses, and no other.
probed = {k for k in expected.get('layout', set()) if k[0] in decls and k[0] not in BUILTIN
          and k[1] not in ('sizeof', 'alignof')}
for k in sorted(parsed - probed): err(f'gen.py does not probe {k[0]} {k[1]}, a member c2lean.py reads')
for k in sorted(probed - parsed): err(f'gen.py probes {k[0]} {k[1]}, not a member c2lean.py reads')

# One asm row per function of narrowcall.c, whatever its instructions.
asmfns = set(re.findall(r'^[A-Za-z_][A-Za-z_ ]*?\b([a-z]_[a-z0-9_]+)\([^;{]*\)\s*\{', open(os.path.join(ABI, 'narrowcall.c')).read(), re.M))
if not asmfns: err('narrowcall.c: no functions found')
for d, rows in tsvs.items():
    have = {k[2] for k in rows if k[0] == 'asm' and k[1] == 'narrowcall'}
    for f in sorted(asmfns - have): err(f'{d}: no asm row for narrowcall.c function {f}')
    for f in sorted(have - asmfns): err(f'{d}: asm row for {f}, not a function of narrowcall.c')
    for k in sorted(k for k in rows if k[0] == 'asm' and k[1] != 'narrowcall'): err(f'{d}: unexpected asm row {k}')

# Every expected row is present, and no other.
for d, rows in tsvs.items():
    expected_d, gencases_d, _ = per[d]
    for probe, keys in expected_d.items():
        have = {(k[1], k[2]) for k in rows if k[0] == probe}
        for k in sorted(keys - have): err(f'{d}: no {probe} row {k[0]} {k[1]}')
        for k in sorted(have - keys): err(f'{d}: unexpected {probe} row {k[0]} {k[1]}')
    have_cases = {k[1] for k in rows}
    for c in gencases_d:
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

# The passing rows' Lean checks exist, and every type an arg or ret row names has an entry.
for probe, name in sorted(ASSERTED.items()):
    if not re.search(r'^def ' + name + r'\b', lean, re.M):
        err(f'{LEAN}: no definition {name}, which asserts the {probe} rows')
entries = table('layoutTable')
for d, rows in tsvs.items():
    for k in rows:
        tys = [k[2].split(':')[1]] if k[0] == 'arg' and ':' in k[2] else [k[2]] if k[0] == 'ret' else []
        for t in tys:
            if t not in entries: err(f'{d}: {k} names {t!r}, which has no layoutTable entry')

# narrowTable has exactly narrowcall.c's functions, each with its C text (one line each).
nlines = {}
for line in open(os.path.join(ABI, 'narrowcall.c')):
    m = re.match(r'^[A-Za-z_][A-Za-z_ ]*?\b([a-z]_[a-z0-9_]+)\([^;{]*\)\s*\{.*\}$', line.rstrip('\n'))
    if m: nlines[m.group(1)] = line.rstrip('\n')
if set(nlines) != asmfns: err(f'narrowcall.c: a function is not on one line ({sorted(asmfns - set(nlines))})')
narrow = table('narrowTable')
for f in sorted(set(nlines) - set(narrow)): err(f'narrowTable: no entry for narrowcall.c function {f}')
for f in sorted(set(narrow) - set(nlines)): err(f'narrowTable: {f} is not a function of narrowcall.c')
for f in sorted(set(narrow) & set(nlines)):
    if narrow[f] != nlines[f]: err(f'narrowTable: {f} is {narrow[f]!r}, narrowcall.c has {nlines[f]!r}')

counts = {}
for rows in tsvs.values():
    for k in rows: counts[k[0]] = counts.get(k[0], 0) + 1
for e in errors: print(f'check-abi-tsv: {e}', file=sys.stderr)
if errors:
    sys.exit(f'check-abi-tsv: {len(errors)} problems')
print(f'check-abi-tsv: {len(tsvs)} compilers ({", ".join(names)}), agreeing; '
      + '; '.join(f'{p}: {counts.get(p, 0)} rows in all, asserted by {t}'
                  for p, t in list(COVERED.items()) + sorted(ASSERTED.items()))
      + '; pending: ' + ', '.join(f'{p} ({s})' for p, s in sorted(PENDING.items()))
      + '; excluded: ' + ', '.join(sorted(EXCLUDED)))
