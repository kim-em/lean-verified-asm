#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The AArch64 atomics matrix, its expected mapping, and the run ledger (milestone 20, 20.20a).

Usage:
  matrix.py rows                      print the matrix from the C11 rules (one row per line)
  matrix.py check FILE...             each FILE must equal `rows` byte for byte
  matrix.py expect ID                 the expected mapping's facts for one row
  matrix.py required CHECK [--compilers A,B] [--cpus CPU:LR,...]   the cases CHECK must cover
  matrix.py join CHECK LEDGER [--compilers A,B] [--cpus CPU:LR,...] [--allow-skip R,R]
                [--reps R] [--race-m M] [--mutant CASE]   the verdict
  matrix.py sigill LOG CPU HAS_LSE HAS_RCPC   the driver's SIGILL report as ledger lines
  matrix.py report LEDGER ROW single|race CPU --reps R --race-m M   a control's driver run of ROW, whole
  matrix.py claims DOC SCRIPT CONTROLS [qemu] [pre-batch] [--src FILE...]   the claims, their sites and controls
  matrix.py litmus-gated              the gated litmus tests and their paths (a Python literal)
  matrix.py litmus-mutants            their mutants, by test and path (a Python literal)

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
below), on a single, canary, forced, retry or race `done` whose call counts are not the ones the
run's budget gives its case (`--reps R --race-m M`, required for them; calls()), on any `fail`
line (with `--mutant CASE`, a negative control's: on anything but exactly one `fail` of CASE
and every other case as a clean run's), on a skip whose reason is not allowed or of a check that
never skips (sigill, gcc), on two lines for the same
(check, case, cpu), on a `ROW@CPU` case recorded on another CPU, and on a case that is not
required. For single, canary, forced, retry and race, `--cpus` is the roster: every CPU listed
must have one record of every required case, `done` where the row's path runs on it and the
matching skip (`no-lse`, `no-rcpc`) where not, and no other CPU may appear. Other lines are
ignored.

Every diagnostic that can fail a run names the claim it checks, `[claim ID]` (docs/ASM-aarch64.md,
"The claims and their controls"); a failure that is the harness's own (a usage error, a build
that fails) says `[harness]`, and one that passes on a diagnostic its callee printed and tagged
says `[relay]`. `claims` checks the table against the sources and the controls a script ran
(see its documentation below)."""
import os
import re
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
# Their mutants (one ordering weakened or one barrier dropped), by test and path: each scheduled
# with its test and required in the results (litmus.sh decide's roster), never gated.
LITMUS_MUTANTS = {
    'mp.sl@baseline': ['stlr-str', 'ldar-ldr'], 'mp.sl@rcpc': ['stlr-str', 'ldapr-ldr'],
    'mp.xf@baseline': ['stlxr-stxr', 'ldaxr-ldxr'], 'mp.xf@lse': ['swpl-swp', 'ldadda-ldadd'],
    'mp.f@baseline': ['wdmb-drop', 'rdmb-drop'],
    'sb.sc@baseline': ['ldar-ldr'], 'sb.sc@rcpc': ['ldar-ldapr'], 'sb.x@baseline': ['ldar-ldr'],
    'sb.x@lse': ['swpal-swpa'], 'sb.f@baseline': ['dmb-drop']}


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
# (gcc; a load or store race also `sync=A,B,C,D`, each thread's synchronized calls after it),
# `n=N control=NAME:C` (litmus: the instances, and the batch's first control's relaxed
# count). Counts are positive, but a control's count, which may be 0. For single, canary, forced,
# retry and race, the counts must be the ones the driver's budget (REPS, M) gives the case (calls()).
EVIDENCE = {'single': 'calls=N', 'canary': 'calls=N', 'forced': 'calls=N', 'retry': 'calls=N',
            'race': 'calls=N,N,N,N', 'sigill': 'report=no|yes@N', 'gcc': 'insns=N,N',
            'litmus': 'n=N control=mp_plain|sb_plain:N'}
LITMUS_CONTROLS = ['mp_plain', 'sb_plain']
NDIRECTED = 8   # the driver's directed values (driver.c)
RACE_MIN_M = 64 # the driver's least race M
NPUB = 2        # the load and store races' synchronized publications (driver.c)
SYNC = (NPUB, 0, NPUB, NPUB)   # each thread's synchronized calls: publisher, writer, two readers


def pos(x): return x.isdigit() and int(x) > 0


def evidence_ok(check, words, case=''):
    """WORDS are CASE's evidence. A roster check's counts are digits (their values are calls()'s
    to judge), one per count it makes: a strong compare-exchange's retry two, its retryok and
    retry calls."""
    if check == 'litmus':
        if len(words) != 2 or not words[0].startswith('n=') or not words[1].startswith('control='):
            return False
        name, _, c = words[1][len('control='):].partition(':')
        return pos(words[0][2:]) and name in LITMUS_CONTROLS and c.isdigit()
    if check == 'race' and case.split('.')[0] in ('load', 'store'):
        # calls=... sync=a,b,c,d: each thread's synchronized calls after the race (counts_ok
        # judges them).
        s = words[1].split('=', 1) if len(words) == 2 else ['']
        if s[0] != 'sync' or len(s[1].split(',')) != 4 or not all(x.isdigit() for x in s[1].split(',')): return False
        words = words[:1]
    if len(words) != 1: return False
    key, _, v = words[0].partition('=')
    if key != EVIDENCE[check].split('=')[0]: return False
    if check == 'sigill': return v == 'no' or (v.startswith('yes@') and v[4:].isdigit())
    parts = v.split(',')
    if check in ROSTER: return len(parts) == len(calls(check, case, 0, RACE_MIN_M)) and all(x.isdigit() for x in parts)
    return len(parts) == 2 and all(pos(x) for x in parts)   # gcc


def calls(check, case, reps, M):
    """The calls the driver makes for CASE at budget REPS (single ...) or M (race), as a range
    (lo, hi) per count (hi None: unbounded), derived from the row as driver.c runs it: every
    directed value then REPS random ones (nk), a mismatch exit at least 8n times (each bit), the
    retry copy's retryok kind (a strong compare-exchange) and then at least 8n interference values;
    a weak compare-exchange's `ok` exit may retry a spurious failure up to 8 times a value. A race
    thread makes M calls (thread 0 M + 1); fetch_or and fetch_and whole rounds of 2n (its lanes),
    exchange whole rounds of min(M, (2^8n - 1) / 4), rounded up; a compare-exchange thread counts
    its failed attempts too (no upper bound)."""
    r = case.split('@')[0].split('.')
    op, n = r[0], 8 if r[1] == '-' else int(r[1])
    nk = NDIRECTED + reps
    def kn(x): return max(8 * n, nk) if x == 'mismatch' else nk
    def exits():
        if not op.startswith('cas'): return ['op']
        return ['ok', 'mismatch'] + (['weakfail'] if expect(tuple(r))['forced'] else [])
    def canary(x):
        lo = kn(x)
        return (lo, 9 * lo if op == 'cas_weak' and x == 'ok' else lo)
    offs = 16 // n
    if check == 'single':
        if op == 'fence': return [(nk, nk)]
        return [(sum(offs * canary(x)[0] for x in exits()), sum(offs * canary(x)[1] for x in exits()))]
    if check == 'canary': return [canary(case.split('@')[2])]
    if check == 'forced': return [(offs * nk, offs * nk)]
    if check == 'retry':
        # A strong compare-exchange: its retryok calls, then its retry calls, each counted apart.
        c = max(8 * n, nk)
        return [(nk, nk), (c, c)] if op == 'cas_strong' else [(c, c)]
    if check == 'race':
        m = (1 << (8 * n)) - 1
        out = []
        for t in range(4):
            if op in ('fetch_or', 'fetch_and'): c = -(-M // (2 * n)) * 2 * n
            elif op == 'exchange':
                xr = M if M < (m - 1) // 4 else (m - 1) // 4
                c = -(-M // xr) * xr
            else: c = M + (t == 0)
            out.append((c, None if op.startswith('cas') else c))
        return out
    return None


def counts_ok(check, case, words, budget):
    """A roster record's counts (its evidence, already well formed) against the budget: each
    count in calls()'s range, and a load or store race's synchronized calls exactly SYNC (thread
    0 publishes NPUB times, the other writer not at all, each reader loads each publication)."""
    got = words[0][len('calls='):].split(',')
    if not all(lo <= int(x) and (hi is None or int(x) <= hi) for x, (lo, hi) in zip(got, calls(check, case, *budget))):
        return False
    return len(words) < 2 or words[1] == 'sync=' + ','.join(map(str, SYNC))


def must_fault(r, lse, rcpc):
    e = expect(r)
    return (e['lse'] and not lse) or (e['rcpc'] and not rcpc)


def cpuset(spec):
    """`CPU:LR,...` -> [(cpu, lse, rcpc)]"""
    out = []
    for x in spec:
        c, _, f = x.partition(':')
        if len(f) != 2 or any(ch not in '01' for ch in f): sys.exit(f'matrix.py: [harness] bad --cpus entry {x}')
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
    sys.exit(f'matrix.py: [harness] unknown check {check}')


def sigill(log, cpu, has_lse, has_rcpc):
    """The driver's report on CPU as ledger lines; exit 1 unless the report is whole: exactly
    one well-formed line per row of the matrix, and the end line `SIGILL-END 942`."""
    by, errs, end = {}, [], None
    ids = {rid(r) for r in rows()}
    for line in open(log):
        w = line.split()
        if w[:1] == ['SIGILL-END']:
            if end is not None: errs.append('[claim sigill.whole] two end lines')
            end = w[1:]
            continue
        if not w or w[0] != 'SIGILL': continue
        if end is not None: errs.append(f'[claim sigill.whole] a report after the end line: {line.strip()}')
        if len(w) < 3 or w[1] not in ids: errs.append(f'[claim sigill.whole] a report of no row: {line.strip()}'); continue
        ok = (len(w) == 5 and w[2] == 'yes' and w[3].isdigit()) or (len(w) == 4 and w[2] == 'no')
        if not ok or not w[-1].startswith('fault=') or not w[-1][6:].lstrip('-').isdigit():
            errs.append(f'[claim sigill.whole] a malformed report: {line.strip()}'); continue
        if w[1] in by: errs.append(f'[claim sigill.whole] {w[1]}: more than one report')
        by[w[1]] = w[2:]
    if end != [str(NROWS)]: errs.append(f'[claim sigill.whole] no end line `SIGILL-END {NROWS}` (the driver stopped early?)')
    miss = sorted(ids - set(by))
    if miss: errs.append(f'[claim sigill.whole] {len(miss)} rows unreported, e.g. {miss[0]}')
    for r in rows():
        i, e = rid(r), expect(r)
        case = f'RUN sigill {i}@{cpu} {cpu}'
        must = must_fault(r, has_lse, has_rcpc)
        if not must and r[4] != 'baseline': continue
        if i not in by: print(f'{case} fail [claim sigill.whole] no report'); continue
        got = by[i]
        fault = int(got[-1].split('=')[1])
        if must:
            if got[0] != 'yes': print(f'{case} fail [claim sigill.fault] no SIGILL, though the mapping requires '
                                      f'{"LSE" if e["lse"] else "ldapr"}')
            elif fault < 0: print(f'{case} fail [claim sigill.fault] the block has no instruction of the required class')
            elif int(got[1]) != fault: print(f'{case} fail [claim sigill.fault] SIGILL at +{got[1]}, not at +{fault}')
            else: print(f'{case} done report=yes@{got[1]}')
        else:
            print(f'{case} ' + ('done report=no' if got[0] == 'no' else f'fail [claim sigill.baseline] an unexpected SIGILL at +{got[1]}'))
    for x in errs: print(f'FAIL: sigill {cpu}: {x}', file=sys.stderr)  # [relay] each tagged above
    return 1 if errs else 0


def opt(args, name):
    if name in args:
        i = args.index(name)
        return [x for x in args[i + 1].split(',') if x]
    return []


ROSTER = ('single', 'canary', 'forced', 'retry', 'race')


def report(ledger, row, mode, cpu, budget):
    """A negative control's driver run of ROW on CPU (MODE single: single, canary, forced and
    retry; race: race) as a whole: every record on CPU, and every case of ROW those checks
    require has exactly one record, `done`
    with its evidence and the budget's counts or a tagged `fail`; no other case, no skip, no
    second record (so no case both done and failed). Exit 1, naming what is wrong, if not."""
    checks = ['race'] if mode == 'race' else ['single', 'canary', 'forced', 'retry']
    errs, seen = [], {}
    req = {(k, c) for k in checks for c in required(k, []) if c.split('@')[0] == row}
    for n, line in enumerate(open(ledger), 1):
        w = line.split()
        if len(w) < 5 or w[0] != 'RUN' or w[1] not in checks: continue
        key = (w[1], w[2])
        if w[3] != cpu: errs.append(f'[claim join.mutant] line {n}: {w[1]} {w[2]} recorded on {w[3]}, not on {cpu}'); continue
        if key not in req: errs.append(f'[claim join.mutant] line {n}: {w[1]} {w[2]} is not a case of {row}'); continue
        seen[key] = seen.get(key, 0) + 1
        if seen[key] == 2: errs.append(f'[claim join.mutant] line {n}: {w[1]} {w[2]}: a second record (done and failed, or twice)')
        if w[4] == 'done':
            ok = evidence_ok(w[1], w[5:], w[2]) and counts_ok(w[1], w[2], w[5:], budget)
            if not ok: errs.append(f'[claim join.mutant] line {n}: {w[1]} {w[2]}: done without the budget\'s evidence: {" ".join(w[5:])}')
        elif w[4] == 'fail':
            if not CLAIM.search(line): errs.append(f'[claim claims.untagged] line {n}: a failure that names no claim')
        else: errs.append(f'[claim join.mutant] line {n}: {w[1]} {w[2]}: {w[4]}, neither done nor failed')
    miss = sorted(req - set(seen))
    if miss: errs.append(f'[claim join.mutant] {len(miss)} cases of {row} have no record, e.g. {miss[0][0]} {miss[0][1]}')
    for e in errs[:5]: print(f'FAIL: report: {e}')  # [relay] each tagged above
    return 1 if errs else 0


def runnable(case, lse, rcpc):
    """None if the case's row runs on a CPU with these features, else the skip reason."""
    path = case.split('@')[0].split('.')[4]
    if path == 'lse' and not lse: return 'no-lse'
    if path == 'rcpc' and not rcpc: return 'no-rcpc'
    return None


def join(check, ledger, compilers, allow, cpus=(), budget=None, mutant=None):
    """BUDGET (REPS, M): the driver's, for the call counts (single ... race). MUTANT: a negative
    control's case, which must have exactly one record, a tagged `fail`, while every other case is
    as a clean run's (the mutant's run is otherwise complete)."""
    req = set(required(check, compilers, cpus))
    if check in ROSTER and budget is None: sys.exit('matrix.py join: [harness] --reps and --race-m are required for ' + check)
    if mutant is not None and mutant not in req: sys.exit(f'matrix.py join: [harness] the mutant case {mutant} is not a required {check} case')
    mfail = []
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
        if key in seen: errs.append(f'[claim join.unique] line {n}: a second record of {case} on {cpu}')
        seen.add(key)
        status_of[key] = (status, w[5] if len(w) > 5 else '?')
        if roster and cpu not in roster: errs.append(f'[claim join.roster] line {n}: {case} recorded on {cpu}, not on the roster')
        if case not in req: errs.append(f'[claim join.unknown] line {n}: {case} is not a required {check} case')
        elif check == 'sigill' and case.split('@')[-1] != cpu:
            errs.append(f'[claim join.sigill-models] line {n}: {case} recorded on {cpu}')
        elif status == 'done':
            if not evidence_ok(check, w[5:], case):
                errs.append(f'[claim join.evidence] line {n}: {case} on {cpu}: done without its evidence ({EVIDENCE[check]})')
            elif check in ROSTER and not counts_ok(check, case, w[5:], budget):
                want = ','.join(f'{lo}' if lo == hi else f'{lo}..{hi or ""}' for lo, hi in calls(check, case, *budget))
                sync = ' sync=' + ','.join(map(str, SYNC)) if len(w) > 6 else ''
                errs.append(f'[claim join.calls] line {n}: {case} on {cpu}: {" ".join(w[5:])}, but its budget gives calls={want}{sync}')
            else: done.add(case)
        elif status == 'fail' and case == mutant:
            mfail.append(line.strip())
            if not CLAIM.search(line): errs.append(f'[claim claims.untagged] line {n}: a failure that names no claim')
        elif status == 'fail':
            errs.append(f'[claim join.fail] {case} on {cpu}: failed: {" ".join(w[5:])}')
            if not CLAIM.search(line): errs.append(f'[claim claims.untagged] line {n}: a failure that names no claim')
        elif status == 'skip':
            why = w[5] if len(w) > 5 else '?'
            # Only the roster checks and litmus skip a case (where its path does not run).
            if why not in allow or check not in ROSTER + ('litmus',): errs.append(f'[claim join.skips] {case} on {cpu}: skipped ({why}), which this run does not allow')
        else: errs.append(f'[claim join.unknown] line {n}: unknown status {status}')
    for c, (lse, rcpc) in roster.items():
        nbad = 0
        for case in sorted(req):
            st, why = status_of.get((case, c), (None, None))
            want = runnable(case, lse, rcpc)
            if st is None: bad = '[claim join.roster] no record'
            elif want is None and st == 'skip': bad = f'[claim join.skips] skipped ({why}), though its path runs on {c}'
            elif want is not None and st == 'done': bad = f'[claim join.roster-path] done, though {c} lacks its path'
            elif want is not None and st == 'skip' and why != want: bad = f'[claim join.skips] skipped ({why}), not {want}'
            else: continue
            nbad += 1
            if nbad <= 5: errs.append(f'{case} on {c}: {bad}')  # [relay] bad is tagged
        if nbad > 5: errs.append(f'... and {nbad - 5} more roster problems on {c}')  # [relay] the first five are tagged
    if mutant is not None:
        if len(mfail) != 1: errs.append(f'[claim join.mutant] the mutant case {mutant}: {len(mfail)} failing records, want exactly one')
        req, done = req - {mutant}, done - {mutant}
    missing = sorted(req - done)
    for m in missing[:20]: errs.append(f'[claim join.complete] {m}: no completed {check} run')
    if len(missing) > 20: errs.append(f'[claim join.complete] ... and {len(missing) - 20} more {check} cases with no completed run')
    for e in errs: print(f'FAIL: {check}: {e}')  # [relay] each tagged above
    print(f'{check}: {len(done)} of {len(req)} required cases done, {len(errs)} problems')
    return 1 if errs else 0


# The claims inventory. SOURCES are the harness's files, relative to the repository; each line
# that can fail a run (SITES, by the file's kind; pure comment lines aside) must name its claim,
# `[claim ID]`, or say `[harness]` (the harness's own failure) or `[relay]` (a failure whose tagged
# diagnostic its callee printed), in its text or a comment on the line.
SOURCES = ['tests/aarch64/atomics/' + f for f in
           ('driver.c', 'call.S', 'trampoline.S', 'litmus.c', 'matrix.py', 'run.sh', 'compare.sh',
            'litmus.sh', 'lib.sh')] + ['tests/A64AtomicsGen.lean']
CLAIM = re.compile(r'\[claim ([a-z][a-z0-9.-]*)\]')
# Each kind's failure-site patterns, each with an example line it must flag (the scanner's own
# check, run by every `claims`: each example untagged is a site, and tagged is not). In C every
# macro or function whose name contains FAIL (or is `fail`) is a site, so a new one is too. The
# examples are spelt in pieces, so that this file's own scan does not flag them.
SITES = {
    'c': [(r'\b\w*FAIL\w*\(', 'P' + 'FAIL("x");'), (r'\bfail\(', 'fa' + 'il(b, "x", i);'),
          (r'fprintf\(stderr', 'fpr' + 'intf(stderr, "x");'), (r'snprintf\((why|c->err|buf, bl)\b', 'snpr' + 'intf(why, sizeof why, "x");')],
    'py': [(r'errs\.append\(', 'errs.' + "append('x')"), (r'\bharness\(f?[\'"]', 'harn' + "ess('x')"),
           (r'\bwhy\.append\(', 'why.' + "append('x')"), (r'sys\.exit\(f?[\'"]', 'sys.' + "exit('x')"),
           (r'print\(f?[\'"].*\b(fail|FAIL)\b', 'pr' + "int('FA" + "IL: x')")],
    'sh': [(r'\bbad "', 'ba' + 'd "x"'), (r'\bFAIL\b', 'echo "FA' + 'IL: x"'), (r'\bexit [1-9]\b', 'ex' + 'it 1')],
    'lean': [(r'throw s!', 'thr' + 'ow s!"x"'), (r'\.error \(?s!', '.err' + 'or s!"x"'), (r'mapError', '|>.map' + 'Error id'),
             (r'IO\.eprintln', 'IO.epr' + 'intln "x"'), (r'IO\.Process\.exit', 'IO.Process.ex' + 'it 1')],
}
SITE_RE = {k: re.compile('|'.join(p for p, _ in v)) for k, v in SITES.items()}
KINDS = {'.c': ['c'], '.S': [], '.py': ['py'], '.sh': ['sh', 'py'], '.lean': ['lean']}
COMMENT = ('#', '//', '/*', '*', '--')


def tagged(line): return bool(CLAIM.search(line)) or '[harness]' in line or '[relay]' in line


def sites_selftest():
    """The scanner's own check: every pattern of SITES flags its example, untagged, and the
    example tagged is not a site."""
    errs = []
    for k, v in SITES.items():
        for p, ex in v:
            if not re.search(p, ex) or not SITE_RE[k].search(ex) or tagged(ex) or not tagged(ex + '  # [harness]'):
                errs.append(f'[claim claims.untagged] the {k} pattern {p} does not flag its example {ex}')
    return errs


def scan(paths):
    """{claim id: {file basename}} over PATHS, and the untagged failure sites ('file:line: text')."""
    ids, untagged = {}, []
    for f in paths:
        kinds = KINDS[os.path.splitext(f)[1]]
        for n, line in enumerate(open(f), 1):
            t = line.strip()
            if t.startswith(COMMENT): continue
            for m in CLAIM.finditer(line): ids.setdefault(m.group(1), set()).add(os.path.basename(f))
            if any(SITE_RE[k].search(line) for k in kinds) and not tagged(line):
                untagged.append(f'{os.path.basename(f)}:{n}: {t[:100]}')
    return ids, untagged


CONTROL = re.compile(r'^`(\w+):([\w.-]+)`(?: \((QEMU|reported|after)\))?$')
SCRIPTS = ('run', 'compare', 'litmus')   # the scripts that run controls and check their own
SEP = '<|>'                              # between a control's per-case diagnostics


def claims(doc, script, controls, tags, srcs=None):
    """The claims table of DOC (docs/ASM-aarch64.md, between `<!-- claims: begin -->` and
    `<!-- claims: end -->`; rows `| `ID` | `FILE`, ... | claim | `SCRIPT:CONTROL` [(FLAG)], ... |`)
    against the sources (SOURCES, or SRCS) and CONTROLS, the controls SCRIPT ran (lines
    `NAME caught|reported|missed DIAGNOSTIC`). It fails unless
      - the table's ids are exactly the ids the sources name, each row's files exactly the files
        naming its id, and no failure site is untagged;
      - every claim has a control, and no control is listed twice;
      - every control of SCRIPT listed (flag QEMU: only with the tag qemu) ran and was caught,
        its diagnostic naming the claim it is listed under (flag reported: or it ran, reported,
        or was caught by any claim), and every control SCRIPT ran is listed;
      - each control's owner is one of SCRIPTS, and each of a caught control's per-case
        diagnostics (separated by SEP) names its claim;
      - the scanner flags each of its patterns' examples (sites_selftest).
    With the tag pre-batch (litmus.sh before its batches, so before qualify's verdict) only the
    controls flagged `(after)`, which run after the batches, may not have run: every other
    control of SCRIPT must have."""
    root = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))
    paths = srcs if srcs else [os.path.join(root, f) for f in SOURCES]
    lines = open(doc).read().split('\n')
    try:
        a, b = lines.index('<!-- claims: begin -->'), lines.index('<!-- claims: end -->')
    except ValueError:
        sys.exit(f'matrix.py claims: [harness] {doc} has no claims table')
    errs, got = [], {}
    for l in open(controls):
        name, _, rest = l.rstrip('\n').partition(' ')
        st, _, diag = rest.partition(' ')
        if st not in ('caught', 'reported', 'missed'): errs.append(f'[claim claims.control] bad line: {l.strip()}'); continue
        if name in got: errs.append(f'[claim claims.control] control {name} ran twice')
        got[name] = (st, diag)
    errs += sites_selftest()
    src, untagged = scan(paths)
    for u in untagged: errs.append(f'[claim claims.untagged] a failure site names no claim: {u}')
    table, listed, nctl, mine = {}, set(), 0, 0
    for l in lines[a + 1:b]:
        if not l.startswith('| `'): continue
        cols = [c.strip() for c in l.strip().strip('|').split('|')]
        if len(cols) != 4: errs.append(f'[claim claims.inventory] malformed claims row: {l}'); continue
        cid, files, _, ctl = cols
        cid = cid.strip('`')
        if cid in table: errs.append(f'[claim claims.inventory] claim {cid} twice')
        table[cid] = {x.strip().strip('`') for x in files.split(',') if x.strip()}
        names = [x.strip() for x in ctl.split(',') if x.strip()]
        if not names: errs.append(f'[claim claims.inventory] claim {cid} has no control')
        for x in names:
            m = CONTROL.match(x)
            if not m: errs.append(f'[claim claims.inventory] claim {cid}: malformed control {x}'); continue
            scr, name, flag = m.groups()
            if scr not in SCRIPTS:
                errs.append(f'[claim claims.owner] claim {cid}: control {x} names no script ({", ".join(SCRIPTS)})'); continue
            if (scr, name) in listed: errs.append(f'[claim claims.inventory] control {scr}:{name} is listed twice')
            listed.add((scr, name))
            nctl += 1
            if scr != script or (flag == 'QEMU' and 'qemu' not in tags): continue
            mine += 1
            st, diag = got.get(name, (None, ''))
            if st is None:
                if not ('pre-batch' in tags and flag == 'after'):
                    errs.append(f'[claim claims.control] claim {cid}: control {name} did not run')
                continue
            elif st == 'reported' and flag == 'reported': continue
            elif st == 'caught' and flag == 'reported' and CLAIM.search(diag): continue   # any claim of the race
            elif st != 'caught': errs.append(f'[claim claims.control] claim {cid}: control {name} was not caught: {diag[:160]}')
            else:
                # Each targeted case's own diagnostic must name the claim (SEP between them).
                for seg in diag.split(SEP):
                    if f'[claim {cid}]' not in seg:
                        errs.append(f'[claim claims.control] claim {cid}: control {name} was caught by another claim: {seg.strip()[:160]}')
                        break
    for cid in sorted(set(src) - set(table)): errs.append(f'[claim claims.inventory] {cid} is named in {sorted(src[cid])} but not in the table')
    for cid in sorted(set(table) - set(src)): errs.append(f'[claim claims.inventory] {cid} is in the table but named in no source')
    for cid in sorted(set(table) & set(src)):
        if table[cid] != src[cid]: errs.append(f'[claim claims.inventory] {cid}: the table says {sorted(table[cid])}, the sources {sorted(src[cid])}')
    for c in sorted(set(got) - {n for s, n in listed if s == script}):
        errs.append(f'[claim claims.control] control {c} ran but belongs to no claim')
    for e in errs: print(f'FAIL: claims: {e}')  # [relay] each tagged above
    print(f'claims: {len(table)} claims, {nctl} controls; {script}: {mine} controls checked, {len(errs)} problems')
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
                print(f'FAIL: [claim matrix.three-way] {f} differs from the C11 matrix: {len(gl)} rows (want {len(wl)}); '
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
        rest = a[4:]
        srcs = rest[rest.index('--src') + 1:] if '--src' in rest else None
        sys.exit(claims(a[1], a[2], a[3], rest[:rest.index('--src')] if srcs else rest, srcs))
    elif a[0] == 'report':
        sys.exit(report(a[1], a[2], a[3], a[4], (int(opt(a, '--reps')[0]), int(opt(a, '--race-m')[0]))))
    elif a[0] == 'litmus-gated':
        print(repr(LITMUS))
    elif a[0] == 'litmus-mutants':
        print(repr(LITMUS_MUTANTS))
    elif a[0] == 'join':
        b = (int(opt(a, '--reps')[0]), int(opt(a, '--race-m')[0])) if '--reps' in a and '--race-m' in a else None
        mu = opt(a, '--mutant')
        sys.exit(join(a[1], a[2], opt(a, '--compilers'), opt(a, '--allow-skip'), opt(a, '--cpus'), b, mu[0] if mu else None))
    else:
        sys.exit(__doc__)


main(sys.argv[1:])
