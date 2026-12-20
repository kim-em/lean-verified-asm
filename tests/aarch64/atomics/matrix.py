#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The AArch64 atomics matrix, its expected mapping, and the run ledger (milestone 20, 20.20a).

Usage:
  matrix.py rows                      print the matrix from the C11 rules (one row per line)
  matrix.py check FILE...             each FILE must equal `rows` byte for byte
  matrix.py expect ID                 the expected mapping's facts for one row
  matrix.py required CHECK [--compilers A,B]   the execution cases CHECK must cover
  matrix.py join CHECK LEDGER [--compilers A,B] [--allow-skip R,R]   the coverage verdict
  matrix.py sigill LOG CPU HAS_LSE HAS_RCPC   the driver's SIGILL report as ledger lines

The matrix is written here from the C11 rules (the table of 20.0's gcc/gen.py), not from the
Lean code: a row is `op size success failure path`. Loads take relaxed, consume, acquire and
seq_cst; stores relaxed, release and seq_cst; exchange, fetch_op and fences every order; a
compare-exchange every (success, failure) pair whose failure is a load order of load rank at most
the success order's (relaxed and release 0, consume 1, acquire and acq_rel 2, seq_cst 3). The
paths are baseline, rcpc and lse. 942 rows.

The expected mapping (the plan's narrow mapping, `m20-plan.md`, *Atomics on AArch64*):
  - `lse`: the row must use an LSE instruction when its path is lse and its operation is exchange,
    fetch_add, fetch_sub, fetch_and, fetch_or, fetch_xor or a compare-exchange;
  - `rcpc`: the row must use `ldapr` when its path is rcpc and it is a consume or acquire load;
  - `loop`: the row's code is an exclusive retry loop: exchange, fetch_op and the strong
    compare-exchange off the lse path, and fetch_nand on every path;
  - `forced`: the weak compare-exchange off the lse path (its store-exclusive's failure exits).

`sigill` judges the driver's report on a CPU without some feature: a row the mapping says uses
LSE (or `ldapr`) must fault, at the generator's offset of its first such instruction, on a CPU
without LSE (FEAT_LRCPC); a baseline row must not fault anywhere; other rows are not judged on
this CPU. Natively the driver is not run in this mode, and run.sh records `skip native`.

The ledger: lines `RUN <check> <case> <cpu> <status>`, status `done`, `fail <why>` or
`skip <reason>`. `join` fails on a required case with no `done` line (a skip never satisfies a
requirement), on any `fail` line, on a skip whose reason is not allowed, on two lines for the same
(check, case, cpu), and on a case that is not required. Other lines are ignored."""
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


def required(check, compilers):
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
        return [rid(r) for r in rs if expect(r)['lse'] or expect(r)['rcpc'] or r[4] == 'baseline']
    if check == 'gcc':
        return [f'{rid(r)}@{c}' for r in rs for c in compilers]
    if check == 'litmus':
        return [f'{t}@{w}@{p}' for t, ps in LITMUS for w in SIZES for p in ps]
    sys.exit(f'matrix.py: unknown check {check}')


def sigill(log, cpu, has_lse, has_rcpc):
    by = {}
    for line in open(log):
        w = line.split()
        if len(w) >= 3 and w[0] == 'SIGILL': by[w[1]] = w[2:]
    for r in rows():
        i, e = rid(r), expect(r)
        if i not in by:
            print(f'RUN sigill {i} {cpu} fail no report'); continue
        got = by[i]
        fault = int(got[-1].split('=')[1])
        must = (e['lse'] and not has_lse) or (e['rcpc'] and not has_rcpc)
        if must:
            if got[0] != 'yes': print(f'RUN sigill {i} {cpu} fail no SIGILL, though the mapping requires '
                                      f'{"LSE" if e["lse"] else "ldapr"}')
            elif fault < 0: print(f'RUN sigill {i} {cpu} fail the block has no instruction of the required class')
            elif int(got[1]) != fault: print(f'RUN sigill {i} {cpu} fail SIGILL at +{got[1]}, not at +{fault}')
            else: print(f'RUN sigill {i} {cpu} done')
        elif r[4] == 'baseline':
            print(f'RUN sigill {i} {cpu} ' + ('done' if got[0] == 'no' else f'fail an unexpected SIGILL at +{got[1]}'))


def opt(args, name):
    if name in args:
        i = args.index(name)
        return [x for x in args[i + 1].split(',') if x]
    return []


def join(check, ledger, compilers, allow):
    req = set(required(check, compilers))
    seen, done, errs = set(), set(), []
    for n, line in enumerate(open(ledger), 1):
        w = line.split()
        if len(w) < 5 or w[0] != 'RUN' or w[1] != check: continue
        case, cpu, status = w[2], w[3], w[4]
        key = (case, cpu)
        if key in seen: errs.append(f'line {n}: a second record of {case} on {cpu}')
        seen.add(key)
        if case not in req: errs.append(f'line {n}: {case} is not a required {check} case')
        elif status == 'done': done.add(case)
        elif status == 'fail': errs.append(f'{case} on {cpu}: failed: {" ".join(w[5:])}')
        elif status == 'skip':
            why = w[5] if len(w) > 5 else '?'
            if why not in allow: errs.append(f'{case} on {cpu}: skipped ({why}), which this run does not allow')
        else: errs.append(f'line {n}: unknown status {status}')
    missing = sorted(req - done)
    for m in missing[:20]: errs.append(f'{m}: no completed {check} run')
    if len(missing) > 20: errs.append(f'... and {len(missing) - 20} more {check} cases with no completed run')
    for e in errs: print(f'FAIL: {check}: {e}')
    print(f'{check}: {len(done)} of {len(req)} required cases done, {len(errs)} problems')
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
        sigill(a[1], a[2], a[3] == '1', a[4] == '1')
    elif a[0] == 'required':
        print('\n'.join(required(a[1], opt(a, '--compilers'))))
    elif a[0] == 'join':
        sys.exit(join(a[1], a[2], opt(a, '--compilers'), opt(a, '--allow-skip')))
    else:
        sys.exit(__doc__)


main(sys.argv[1:])
