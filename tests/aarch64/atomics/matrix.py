#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The AArch64 atomics matrix, its expected mapping, and the run ledger (milestone 20, 20.20a).

Usage:
  matrix.py rows                      print the matrix from the C11 rules (one row per line)
  matrix.py check FILE...             each FILE must equal `rows` byte for byte
  matrix.py expect ID                 the expected mapping's facts for one row
  matrix.py required CHECK [--compilers A,B] [--cpus CPU:LR,...]   the cases CHECK must cover
  matrix.py join CHECK LEDGER [--compilers A,B] [--cpus CPU:LR,...] [--allow-skip R,R]   the verdict
  matrix.py sigill LOG CPU HAS_LSE HAS_RCPC   the driver's SIGILL report as ledger lines
  matrix.py claims DOC SCRIPT CONTROLS [qemu]   every claim of SCRIPT has its controls caught
  matrix.py litmus-gated              the gated litmus tests and their paths (a Python literal)

The matrix is written here from the C11 rules (the table of 20.0's gcc/gen.py), not from the
Lean code: a row is `op size success failure path`. Loads take relaxed, consume, acquire and
seq_cst; stores relaxed, release and seq_cst; exchange, fetch_op and fences every order; a
compare-exchange every (success, failure) pair whose failure is a load order of load rank at most
the success order's (relaxed and release 0, consume 1, acquire and acq_rel 2, seq_cst 3). The
paths are baseline, rcpc and lse. 942 rows.

The expected mapping (the milestone 20 plan's narrow mapping, from its table of atomics):
  - `lse`: the row must use an LSE instruction when its path is lse and its operation is exchange,
    fetch_add, fetch_sub, fetch_and, fetch_or, fetch_xor or a compare-exchange;
  - `rcpc`: the row must use `ldapr` when its path is rcpc and it is a consume or acquire load;
  - `loop`: the row's code is an exclusive retry loop: exchange, fetch_op and the strong
    compare-exchange off the lse path, and fetch_nand on every path;
  - `forced`: the weak compare-exchange off the lse path (its store-exclusive's failure exits).

`sigill` judges the driver's report on a CPU without some feature: a row the mapping says uses
LSE (or `ldapr`) must fault, at the generator's offset of its first such instruction, on a CPU
without LSE (FEAT_LRCPC); a baseline row must not fault anywhere; other rows are not judged on
this CPU. The report must be whole, or `sigill` exits 1: exactly one well-formed line per row,
and the end line `SIGILL-END 942`. Its cases are `ROW@CPU`, required for
each CPU given to `required` and `join` as `--cpus CPU:LR` (L and R: the CPU has LSE, LRCPC):
the rows that must fault on it and every baseline row. Natively the driver is not run in this
mode, and nothing is joined.

The ledger: lines `RUN <check> <case> <cpu> <status>`, status `done EVIDENCE`, `fail <why>` or
`skip <reason>`. `join` fails on a required case with no `done` line (a skip never satisfies a
requirement), on a `done` without exactly its check's evidence fields and arity (EVIDENCE
below), on any `fail` line, on a skip whose reason is not allowed, on two lines for the same
(check, case, cpu), on a `ROW@CPU` case recorded on another CPU, and on a case that is not
required. For single, canary, forced, retry and race, `--cpus` is the roster: every CPU listed
must have one record of every required case, `done` where the row's path runs on it and the
matching skip (`no-lse`, `no-rcpc`) where not, and no other CPU may appear. Other lines are
ignored.

`claims` reads docs/ASM-aarch64.md's table of the harness's claims and their negative controls
(see its documentation below) against the controls a script ran."""
import sys

ORDERS = ['relaxed', 'consume', 'acquire', 'release', 'acq_rel', 'seq_cst']
LOAD_ORDERS = ['relaxed', 'consume', 'acquire', 'seq_cst']
STORE_ORDERS = ['relaxed', 'release', 'seq_cst']
RANK = {'relaxed': 0, 'release': 0, 'consume': 1, 'acquire': 2, 'acq_rel': 2, 'seq_cst': 3}
PATHS = ['baseline', 'rcpc', 'lse']
RMW = ['add', 'sub', 'and', 'or', 'xor', 'nand']
OPS = ['load', 'store', 'exchange'] + [f'fetch_{r}' for r in RMW] + ['cas_strong', 'cas_weak', 'fence']
SIZES = [1, 2, 4, 8]
NROWS = 942

# The litmus tests (litmus.sh; docs/ASM-aarch64.md, "The atomics harness"): name, paths.
LITMUS = [('mp.sl', ['baseline', 'rcpc']), ('mp.xf', ['baseline', 'lse']), ('mp.f', ['baseline']),
          ('sb.sc', ['baseline', 'rcpc']), ('sb.x', ['baseline', 'lse']), ('sb.f', ['baseline'])]


def rows():
    out = []
    for p in PATHS:
        for op in OPS:
            for size in (['-'] if op == 'fence' else SIZES):
                for s in ORDERS:
                    if op == 'load' and s not in LOAD_ORDERS: continue
                    if op == 'store' and s not in STORE_ORDERS: continue
                    if op.startswith('cas'):
                        for f in ORDERS:
                            if f in LOAD_ORDERS and RANK[f] <= RANK[s]:
                                out.append((op, str(size), s, f, p))
                    else:
                        out.append((op, str(size), s, '-', p))
    return out


def rid(r): return '.'.join(r)


def expect(r):
    op, size, s, f, p = r
    lse = p == 'lse' and (op == 'exchange' or op.startswith('cas') or
                          (op.startswith('fetch_') and op != 'fetch_nand'))
    rcpc = p == 'rcpc' and op == 'load' and s in ('consume', 'acquire')
    loop = op == 'fetch_nand' or (p != 'lse' and (op in ('exchange', 'cas_strong') or op.startswith('fetch_')))
    forced = op == 'cas_weak' and p != 'lse'
    return {'lse': lse, 'rcpc': rcpc, 'loop': loop, 'forced': forced}


# The evidence a `done` must carry, exactly these fields in this order: `calls=N` (the checked
# calls), `calls=A,B,C,D` (each race thread's), `report=no|yes@OFFSET` (sigill), `insns=OURS,GCC`
# (gcc), `n=N control=NAME:C` (litmus: the instances, and the batch's first control's relaxed
# count). Counts are positive, but a control's count, which may be 0.
EVIDENCE = {'single': 'calls=N', 'canary': 'calls=N', 'forced': 'calls=N', 'retry': 'calls=N',
            'race': 'calls=N,N,N,N', 'sigill': 'report=no|yes@N', 'gcc': 'insns=N,N',
            'litmus': 'n=N control=mp_plain|sb_plain:N'}
LITMUS_CONTROLS = ['mp_plain', 'sb_plain']


def pos(x): return x.isdigit() and int(x) > 0


def evidence_ok(check, words):
    if check == 'litmus':
        if len(words) != 2 or not words[0].startswith('n=') or not words[1].startswith('control='):
            return False
        name, _, c = words[1][len('control='):].partition(':')
        return pos(words[0][2:]) and name in LITMUS_CONTROLS and c.isdigit()
    if len(words) != 1: return False
    key, _, v = words[0].partition('=')
    if key != EVIDENCE[check].split('=')[0]: return False
    if check == 'sigill': return v == 'no' or (v.startswith('yes@') and v[4:].isdigit())
    parts = v.split(',')
    arity = {'race': 4, 'gcc': 2}.get(check, 1)
    return len(parts) == arity and all(pos(x) for x in parts)


def must_fault(r, lse, rcpc):
    e = expect(r)
    return (e['lse'] and not lse) or (e['rcpc'] and not rcpc)


def cpuset(spec):
    """`CPU:LR,...` -> [(cpu, lse, rcpc)]"""
    out = []
    for x in spec:
        c, _, f = x.partition(':')
        if len(f) != 2 or any(ch not in '01' for ch in f): sys.exit(f'matrix.py: bad --cpus entry {x}')
        out.append((c, f[0] == '1', f[1] == '1'))
    return out


def required(check, compilers, cpus=()):
    rs = rows()
    if check == 'single':
        return [rid(r) for r in rs]
    if check == 'canary':
        out = []
        for r in rs:
            if r[0] == 'fence': continue
            n = int(r[1])
            exits = ['op'] if not r[0].startswith('cas') else \
                ['ok', 'mismatch'] + (['weakfail'] if expect(r)['forced'] else [])
            out += [f'{rid(r)}@{off}@{x}' for off in range(0, 16, n) for x in exits]
        return out
    if check == 'forced':
        return [rid(r) for r in rs if expect(r)['forced']]
    if check == 'retry':
        return [rid(r) for r in rs if expect(r)['loop']]
    if check == 'race':
        return [rid(r) for r in rs if r[0] != 'fence']
    if check == 'sigill':
        return [f'{rid(r)}@{c}' for c, lse, rcpc in cpuset(cpus) for r in rs
                if must_fault(r, lse, rcpc) or r[4] == 'baseline']
    if check == 'gcc':
        return [f'{rid(r)}@{c}' for r in rs for c in compilers]
    if check == 'litmus':
        return [f'{t}@{w}@{p}' for t, ps in LITMUS for w in SIZES for p in ps]
    sys.exit(f'matrix.py: unknown check {check}')


def sigill(log, cpu, has_lse, has_rcpc):
    """The driver's report on CPU as ledger lines; exit 1 unless the report is whole: exactly
    one well-formed line per row of the matrix, and the end line `SIGILL-END 942`."""
    by, errs, end = {}, [], None
    ids = {rid(r) for r in rows()}
    for line in open(log):
        w = line.split()
        if w[:1] == ['SIGILL-END']:
            if end is not None: errs.append('two end lines')
            end = w[1:]
            continue
        if not w or w[0] != 'SIGILL': continue
        if end is not None: errs.append(f'a report after the end line: {line.strip()}')
        if len(w) < 3 or w[1] not in ids: errs.append(f'a report of no row: {line.strip()}'); continue
        ok = (len(w) == 5 and w[2] == 'yes' and w[3].isdigit()) or (len(w) == 4 and w[2] == 'no')
        if not ok or not w[-1].startswith('fault=') or not w[-1][6:].lstrip('-').isdigit():
            errs.append(f'a malformed report: {line.strip()}'); continue
        if w[1] in by: errs.append(f'{w[1]}: more than one report')
        by[w[1]] = w[2:]
    if end != [str(NROWS)]: errs.append(f'no end line `SIGILL-END {NROWS}` (the driver stopped early?)')
    miss = sorted(ids - set(by))
    if miss: errs.append(f'{len(miss)} rows unreported, e.g. {miss[0]}')
    for r in rows():
        i, e = rid(r), expect(r)
        case = f'RUN sigill {i}@{cpu} {cpu}'
        must = must_fault(r, has_lse, has_rcpc)
        if not must and r[4] != 'baseline': continue
        if i not in by: print(f'{case} fail no report'); continue
        got = by[i]
        fault = int(got[-1].split('=')[1])
        if must:
            if got[0] != 'yes': print(f'{case} fail no SIGILL, though the mapping requires '
                                      f'{"LSE" if e["lse"] else "ldapr"}')
            elif fault < 0: print(f'{case} fail the block has no instruction of the required class')
            elif int(got[1]) != fault: print(f'{case} fail SIGILL at +{got[1]}, not at +{fault}')
            else: print(f'{case} done report=yes@{got[1]}')
        else:
            print(f'{case} ' + ('done report=no' if got[0] == 'no' else f'fail an unexpected SIGILL at +{got[1]}'))
    for x in errs: print(f'FAIL: sigill {cpu}: {x}', file=sys.stderr)
    return 1 if errs else 0


def opt(args, name):
    if name in args:
        i = args.index(name)
        return [x for x in args[i + 1].split(',') if x]
    return []


ROSTER = ('single', 'canary', 'forced', 'retry', 'race')


def runnable(case, lse, rcpc):
    """None if the case's row runs on a CPU with these features, else the skip reason."""
    path = case.split('@')[0].split('.')[4]
    if path == 'lse' and not lse: return 'no-lse'
    if path == 'rcpc' and not rcpc: return 'no-rcpc'
    return None


def join(check, ledger, compilers, allow, cpus=()):
    req = set(required(check, compilers, cpus))
    seen, done, errs = set(), set(), []
    # The roster (single ... race, given --cpus): each CPU the check ran on has exactly one
    # record of every required case, `done` if its row runs there and the matching skip if not.
    roster = {c: (lse, rcpc) for c, lse, rcpc in cpuset(cpus)} if check in ROSTER else {}
    status_of = {}
    for n, line in enumerate(open(ledger), 1):
        w = line.split()
        if len(w) < 5 or w[0] != 'RUN' or w[1] != check: continue
        case, cpu, status = w[2], w[3], w[4]
        key = (case, cpu)
        if key in seen: errs.append(f'line {n}: a second record of {case} on {cpu}')
        seen.add(key)
        status_of[key] = (status, w[5] if len(w) > 5 else '?')
        if roster and cpu not in roster: errs.append(f'line {n}: {case} recorded on {cpu}, not on the roster')
        if case not in req: errs.append(f'line {n}: {case} is not a required {check} case')
        elif check == 'sigill' and case.split('@')[-1] != cpu:
            errs.append(f'line {n}: {case} recorded on {cpu}')
        elif status == 'done':
            if evidence_ok(check, w[5:]): done.add(case)
            else: errs.append(f'line {n}: {case} on {cpu}: done without its evidence ({EVIDENCE[check]})')
        elif status == 'fail': errs.append(f'{case} on {cpu}: failed: {" ".join(w[5:])}')
        elif status == 'skip':
            why = w[5] if len(w) > 5 else '?'
            if why not in allow: errs.append(f'{case} on {cpu}: skipped ({why}), which this run does not allow')
        else: errs.append(f'line {n}: unknown status {status}')
    for c, (lse, rcpc) in roster.items():
        nbad = 0
        for case in sorted(req):
            st, why = status_of.get((case, c), (None, None))
            want = runnable(case, lse, rcpc)
            if st is None: bad = 'no record'
            elif want is None and st == 'skip': bad = f'skipped ({why}), though its path runs on {c}'
            elif want is not None and st == 'done': bad = f'done, though {c} lacks its path'
            elif want is not None and st == 'skip' and why != want: bad = f'skipped ({why}), not {want}'
            else: continue
            nbad += 1
            if nbad <= 5: errs.append(f'{case} on {c}: {bad}')
        if nbad > 5: errs.append(f'... and {nbad - 5} more roster problems on {c}')
    missing = sorted(req - done)
    for m in missing[:20]: errs.append(f'{m}: no completed {check} run')
    if len(missing) > 20: errs.append(f'... and {len(missing) - 20} more {check} cases with no completed run')
    for e in errs: print(f'FAIL: {check}: {e}')
    print(f'{check}: {len(done)} of {len(req)} required cases done, {len(errs)} problems')
    return 1 if errs else 0


def claims(doc, script, controls, tags):
    """The claims table of DOC (docs/ASM-aarch64.md, between `<!-- claims: begin -->` and
    `<!-- claims: end -->`; rows `| `ID` | SCRIPT[, FLAG...] | claim | `CONTROL`, ... |`) against
    CONTROLS, the controls SCRIPT ran (lines `NAME caught|reported|missed`): every claim of
    SCRIPT (with a flag QEMU: only with the tag qemu) has at least one control, each of which ran
    and was caught (a claim flagged `reported`: ran); every control that ran is some claim's."""
    lines = open(doc).read().split('\n')
    try:
        a, b = lines.index('<!-- claims: begin -->'), lines.index('<!-- claims: end -->')
    except ValueError:
        sys.exit(f'matrix.py claims: {doc} has no claims table')
    got, errs = {}, []
    for l in open(controls):
        w = l.split()
        if len(w) != 2 or w[1] not in ('caught', 'reported', 'missed'): errs.append(f'bad line: {l.strip()}'); continue
        if w[0] in got: errs.append(f'control {w[0]} ran twice')
        got[w[0]] = w[1]
    ids, listed, nclaims, nctl = set(), set(), 0, 0
    for l in lines[a + 1:b]:
        if not l.startswith('| `'): continue
        cols = [c.strip() for c in l.strip().strip('|').split('|')]
        if len(cols) != 4: errs.append(f'malformed claims row: {l}'); continue
        cid, scr, _, ctl = cols
        cid = cid.strip('`')
        if cid in ids: errs.append(f'claim {cid} twice')
        ids.add(cid)
        parts = [x.strip() for x in scr.split(',')]
        if parts[0] != script: continue
        flags = set(parts[1:])
        names = [x.strip().strip('`') for x in ctl.split(',') if x.strip()]
        for c in names:
            if c in listed: errs.append(f'control {c} is listed under two claims')
        listed.update(names)
        if 'QEMU' in flags and 'qemu' not in tags: continue
        nclaims += 1
        if not names: errs.append(f'claim {cid} has no control')
        for c in names:
            nctl += 1
            st = got.get(c)
            if st is None: errs.append(f'claim {cid}: control {c} did not run')
            elif st != 'caught' and 'reported' not in flags: errs.append(f'claim {cid}: control {c} was not caught')
    for c in sorted(set(got) - listed): errs.append(f'control {c} belongs to no claim')
    for e in errs: print(f'FAIL: claims: {e}')
    print(f'claims ({script}): {nclaims} claims, {nctl} controls, {len(errs)} problems')
    return 1 if errs else 0


def main(a):
    if not a: sys.exit(__doc__)
    if a[0] == 'rows':
        rs = rows()
        assert len(rs) == NROWS, len(rs)
        sys.stdout.write(''.join(' '.join(r) + '\n' for r in rs))
    elif a[0] == 'check':
        want = ''.join(' '.join(r) + '\n' for r in rows())
        bad = 0
        for f in a[1:]:
            got = open(f).read()
            if got != want:
                gl, wl = got.splitlines(), want.splitlines()
                extra, miss = sorted(set(gl) - set(wl)), sorted(set(wl) - set(gl))
                print(f'FAIL: {f} differs from the C11 matrix: {len(gl)} rows (want {len(wl)}); '
                      f'extra {extra[:3]}, missing {miss[:3]}' + ('' if extra or miss else ', the order differs'))
                bad = 1
        sys.exit(bad)
    elif a[0] == 'expect':
        r = tuple(a[1].split('.'))
        e = expect(r)
        print(' '.join(k for k, v in e.items() if v) or '-')
    elif a[0] == 'sigill':
        sys.exit(sigill(a[1], a[2], a[3] == '1', a[4] == '1'))
    elif a[0] == 'required':
        print('\n'.join(required(a[1], opt(a, '--compilers'), opt(a, '--cpus'))))
    elif a[0] == 'claims':
        sys.exit(claims(a[1], a[2], a[3], a[4:]))
    elif a[0] == 'litmus-gated':
        print(repr(LITMUS))
    elif a[0] == 'join':
        sys.exit(join(a[1], a[2], opt(a, '--compilers'), opt(a, '--allow-skip'), opt(a, '--cpus')))
    else:
        sys.exit(__doc__)


main(sys.argv[1:])
