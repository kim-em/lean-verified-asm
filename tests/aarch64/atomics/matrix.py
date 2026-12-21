#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The AArch64 atomics matrix, its expected mapping, the record layer, and every verdict on
records (milestone 20, 20.20a).

Usage:
  matrix.py rows                      print the matrix from the C11 rules (one row per line)
  matrix.py check FILE...             each FILE must equal `rows` byte for byte
  matrix.py join CHECK LEDGER [--compilers A,B] [--cpus CPU:LR,...] [--allow-skip R,R]
                [--reps R] [--race-m M] [--mutant CASE] [--facts FACTS]   the verdict on a ledger
                (sigill: FACTS, a64-atomics-facts of the run's atomics.o, required)
  matrix.py driver LOG MODE CPU REPS M LEDGER [ROW [CHECK CASE]...]   a driver run's whole report
  matrix.py claims DOC SCRIPT CONTROLS [qemu] [pre-batch] [--src FILE...]   the claims, their sites and controls
  matrix.py litmus-decide ENV RECORDS RESULTS PLAN OUTDIR       the litmus verdict
  matrix.py litmus-fixture ENV RECORDS RESULTS [PLAN]          the same on a self-test's results
  matrix.py litmus-qualify QLINE RESULTS PLAN                  whether a QEMU may gate SB
  matrix.py litmus-probe PLAN RESULTS SUMMARY MODE CHOSEN      the probes' summary and sanity verdict
  matrix.py litmus-check OUT WIDTH CFG CPUS SEED TEST...       the kernel probe's report
  matrix.py litmus-choose PLAN RESULTS PHASE                   the probes' choice of configuration
  matrix.py litmus-cfg KNOB... [--set KEY=VALUE]               a batch's configuration, from its knobs
  matrix.py litmus-knobs CFG                                   the knobs of a configuration
  matrix.py litmus-rules-h                                     the engine rules as litmus.c's header
  matrix.py litmus-tests FAMILY                                the generated tests of a family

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

The record layer. Every line a verdict reads is a record, parsed here and nowhere else, and a
file of records is refused (exit 3, "not evidence") on its first line that is not one:
  - a ledger record `RUN CHECK CASE CPU STATUS ...`: CHECK one of EVIDENCE's; CASE one of the
    check's cases (a row, `ROW@OFFSET@EXIT`, `ROW@CPU`, `ROW@COMPILER`, `TEST@WIDTH@PATH`); CPU
    `-` for gcc and the case's own for sigill; STATUS `done` with exactly its check's evidence,
    typed (EVIDENCE), `fail` with a reason naming its claim, or `skip no-PATH` for the case's own
    path (single ... race and litmus only); no two records of one (check, case, CPU);
  - a driver report (`driver`): the header `# cpu CPU: hwcap atomics A lrcpc R`, then the
    mode's records, every one on CPU, exactly the cases the mode (and ROW) requires, each run or
    skipped as the header's features say, each done with its budget's counts, then the verdict
    line `END MODE`; sigill's report lines (`SIGILL ID yes|no ...`), exactly one per row, are
    judged against the mapping into ledger records;
  - a litmus plan: `budget N T` first and once, `model FAMILY MODEL L R` once per (family,
    model), and `batch FAMILY MODEL WIDTH CPUS CFG SEED TEST...`: its family's controls first, then
    tests of the family the inventory knows, none twice, one batch per (family, model, width),
    the CPUs two distinct ones, CFG all six knobs (litmus-cfg) and SEED the engine's seed (a
    decimal below 2^64), shared by the batch's kernel probe;
  - a litmus result `LITMUS TEST w=W cfg=CFG cpus=A,B seed=S n=N rounds=R 00:C 01:C 10:C 11:C
    relaxed=C kind=K budget=n:N,t:T stop=n|t elapsed=S label=L`, every field typed, its
    histogram summing to n and agreeing with relaxed, n whole rounds of K, the stop at its
    budget, its kind the inventory's; the results must be the plan's batches exactly, in order,
    each result with its batch's width, CFG, CPUs, seed, label (its model) and the plan's budget.
`join` judges a ledger: every required case done (a skip never satisfies a requirement), with
the budget's call counts (`--reps R --race-m M`), no failure (with `--mutant CASE`, a negative
control's: CASE must have failed and every other case be as a clean run's), no skip the run
does not allow, no case that is not required; for single ... race the roster (`--cpus CPU:LR`,
L and R: the CPU has LSE, LRCPC): every CPU listed has one record of every case, done where its
path runs and the matching skip where not, and no other CPU appears.

Exit status: 0 on a pass, 4 on a negative verdict (a failure where it gates, a refused ledger, a
claims problem, no qualification), 3 on records that are not evidence, 2 on a usage or harness
failure; anything else (Python's 1 for an exception) is a crash, never a verdict. Every
diagnostic that can fail a run names the claim it checks, `[claim ID]` (docs/ASM-aarch64.md,
"The claims and their controls"); a failure that is the harness's own says `[harness]`, and one
that passes on a diagnostic its callee printed and tagged says `[relay]`."""
import collections
import math
import os
import re
import sys

NEGATIVE, NOT_EVIDENCE, HARNESS = 4, 3, 2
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
GATED = dict(LITMUS)
# Their mutants (one ordering weakened or one barrier dropped), by test and path: each scheduled
# with its test and required in the results (the roster), never gated.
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


ROWS = {rid(r): r for r in rows()}


def expect(r):
    op, size, s, f, p = r
    lse = p == 'lse' and (op == 'exchange' or op.startswith('cas') or
                          (op.startswith('fetch_') and op != 'fetch_nand'))
    rcpc = p == 'rcpc' and op == 'load' and s in ('consume', 'acquire')
    loop = op == 'fetch_nand' or (p != 'lse' and (op in ('exchange', 'cas_strong') or op.startswith('fetch_')))
    forced = op == 'cas_weak' and p != 'lse'
    return {'lse': lse, 'rcpc': rcpc, 'loop': loop, 'forced': forced}


def harness(msg):
    print(f'matrix.py: {msg}')  # [relay] every caller's message says [harness]
    sys.exit(HARNESS)


class Bad(Exception):
    """Records that are not evidence; the message names the claim."""


# ---- the ledger records ----

# A done's evidence, exactly these fields in this order (a load or store race adds sync, a
# compare-exchange race ok):
# `calls` the checked calls (one count per kind: a strong compare-exchange's retry two, its
# retryok and retry calls; a race one per thread), `sync` a load or store race thread's
# synchronized calls after it, `ok` a compare-exchange race thread's successes, `report` sigill's, `insns` gcc's (ours, GCC's), `n` and
# `control` litmus's (the instances, and the batch's first control's relaxed count).
EVIDENCE = {'single': ['calls'], 'canary': ['calls'], 'forced': ['calls'], 'retry': ['calls'],
            'race': ['calls'], 'sigill': ['report'], 'gcc': ['insns'], 'litmus': ['n', 'control']}
ROSTER = ('single', 'canary', 'forced', 'retry', 'race')
SKIPS = ROSTER + ('litmus',)          # the checks that skip a case whose path does not run
LITMUS_CONTROL = {'mp': 'mp_plain', 'sb': 'sb_plain'}   # each family's first control, its batch's sensitivity
NDIRECTED = 8   # the driver's directed values (driver.c)
RACE_MIN_M = 64 # the driver's least race M
NPUB = 2        # the load and store races' synchronized publications (driver.c)
SYNC = (NPUB, 0, NPUB, NPUB)   # each thread's synchronized calls: publisher, writer, two readers
Run = collections.namedtuple('Run', 'check case cpu status ev line')
CLAIM = re.compile(r'\[claim ([a-z][a-z0-9.-]*)\]')
INT = re.compile(r'(0|[1-9][0-9]*)$')


def exits(r):
    if not r[0].startswith('cas'): return ['op']
    return ['ok', 'mismatch'] + (['weakfail'] if expect(r)['forced'] else [])


def cases(check):
    """The cases of a roster check, or litmus's (all of them: the requirement is every one)."""
    rs = rows()
    if check == 'single': return [rid(r) for r in rs]
    if check == 'canary':
        return [f'{rid(r)}@{off}@{x}' for r in rs if r[0] != 'fence' for off in range(0, 16, int(r[1])) for x in exits(r)]
    if check == 'forced': return [rid(r) for r in rs if expect(r)['forced']]
    if check == 'retry': return [rid(r) for r in rs if expect(r)['loop']]
    if check == 'race': return [rid(r) for r in rs if r[0] != 'fence']
    if check == 'litmus': return [f'{t}@{w}@{p}' for t, ps in LITMUS for w in SIZES for p in ps]
    harness(f'[harness] no case list for {check}')


CASES = {k: set(cases(k)) for k in SKIPS}


def case_path(check, case):
    return case.split('@')[2] if check == 'litmus' else ROWS[case.split('@')[0]][4]


def case_ok(check, case):
    if check in CASES: return case in CASES[check] or (check == 'single' and case == 'sp-test')
    row, _, tail = case.partition('@')
    if row not in ROWS: return False
    return bool(tail) and (check != 'gcc' or re.fullmatch(r'gcc-[0-9][0-9.]*', tail) is not None)


def ints(v, n):
    xs = v.split(',')
    return tuple(int(x) for x in xs) if len(xs) == n and all(INT.match(x) for x in xs) else None


def ncounts(check, case):
    return 1 if case == 'sp-test' else len(calls(check, case, 0, RACE_MIN_M))


def evidence(check, case, words, where):
    """A done's evidence WORDS, typed: {field: value}, exactly its check's fields in order."""
    op = case.split('.')[0]
    keys = EVIDENCE[check] + (['sync'] if check == 'race' and op in ('load', 'store') else []) + \
        (['ok'] if check == 'race' and op.startswith('cas') else [])
    kv = [w.partition('=') for w in words]
    if [k for k, _, _ in kv] != keys or any(not s for _, s, _ in kv):
        raise Bad(f'[claim record.fields] {where}: {check} {case}: done with {" ".join(words) or "no evidence"}, '
                  f'not exactly {" ".join(k + "=" for k in keys)}')
    v, ev = {k: x for k, _, x in kv}, {}
    if check in ROSTER:
        ev['calls'] = ints(v['calls'], ncounts(check, case))
        if 'sync' in v: ev['sync'] = ints(v['sync'], 4)
        if 'ok' in v: ev['ok'] = ints(v['ok'], 4)
    elif check == 'sigill':
        m = re.fullmatch(r'no|yes@(0|[1-9][0-9]*)', v['report'])
        ev['report'] = None if not m else int(m.group(1)) if m.group(1) else 'no'
    elif check == 'gcc':
        x = ints(v['insns'], 2)
        ev['insns'] = x if x and min(x) > 0 else None
    else:
        name, _, c = v['control'].partition(':')
        ev['n'] = int(v['n']) if INT.match(v['n']) and v['n'] != '0' else None
        # The control is the case's own family's first control (its batch's sensitivity).
        ev['control'] = (name, int(c)) if name == LITMUS_CONTROL[case[:2]] and INT.match(c) else None
    if any(x is None for x in ev.values()):
        raise Bad(f'[claim record.fields] {where}: {check} {case}: malformed evidence {" ".join(words)}')
    return ev


def parse_run(line, where):
    """One ledger record (see the header), typed."""
    w = line.split()
    if len(w) < 5 or w[0] != 'RUN' or w[1] not in EVIDENCE or w[4] not in ('done', 'fail', 'skip'):
        raise Bad(f'[claim record.kind] {where}: not a ledger record: {line.strip()[:120]}')
    check, case, cpu, st, rest = w[1], w[2], w[3], w[4], w[5:]
    if not case_ok(check, case): raise Bad(f'[claim record.fields] {where}: {case} is not a {check} case')
    if check == 'gcc' and cpu != '-': raise Bad(f'[claim record.fields] {where}: a gcc record\'s CPU is -, not {cpu}')
    if check == 'sigill' and case.split('@')[1] != cpu:
        raise Bad(f'[claim record.fields] {where}: {case} recorded on {cpu}, not on its own model')
    if st == 'done': ev = evidence(check, case, rest, where)
    elif st == 'fail':
        ev = ' '.join(rest)
        if not CLAIM.search(ev): raise Bad(f'[claim record.fields] {where}: {check} {case}: a failure that names no claim')
    else:
        ev = rest[0] if len(rest) == 1 else None
        if check not in SKIPS or case == 'sp-test' or ev != 'no-' + case_path(check, case) or ev == 'no-baseline':
            raise Bad(f'[claim record.fields] {where}: {check} {case}: skip {" ".join(rest)}, not its path\'s')
    return Run(check, case, cpu, st, ev, ' '.join(w))


def records(lines, where):
    """Ledger lines, every one a record, no (check, case, CPU) twice."""
    out, seen = [], set()
    for n, l in enumerate(lines, 1):
        r = parse_run(l, f'{where}:{n}')
        if (r.check, r.case, r.cpu) in seen: raise Bad(f'[claim record.unique] {where}:{n}: a second record of {r.check} {r.case} on {r.cpu}')
        seen.add((r.check, r.case, r.cpu))
        out.append(r)
    return out


def read_lines(path):
    return open(path).read().splitlines()


def read_ledger(path): return records(read_lines(path), path)


def calls(check, case, reps, M):
    """The calls the driver makes for CASE at budget REPS (single ...) or M (race), as a range
    (lo, hi) per count (hi None: unbounded), derived from the row as driver.c runs it: every
    directed value then REPS random ones (nk), a mismatch exit at least 8n times (each bit), the
    retry copy's retryok kind (a strong compare-exchange) and then at least 8n interference values;
    a weak compare-exchange's `ok` exit may retry a spurious failure up to 8 times a value. A race
    thread makes M calls (load and store), or whole rounds of race_round's length, rounded up to
    at least M; a compare-exchange thread counts its failed attempts too (no upper bound)."""
    r = case.split('@')[0].split('.')
    op, n = r[0], 8 if r[1] == '-' else int(r[1])
    nk = NDIRECTED + reps
    def kn(x): return max(8 * n, nk) if x == 'mismatch' else nk
    def canary(x):
        lo = kn(x)
        return (lo, 9 * lo if op == 'cas_weak' and x == 'ok' else lo)
    offs = 16 // n
    if check == 'single':
        if op == 'fence': return [(nk, nk)]
        return [(sum(offs * canary(x)[0] for x in exits(tuple(r))), sum(offs * canary(x)[1] for x in exits(tuple(r))))]
    if check == 'canary': return [canary(case.split('@')[2])]
    if check == 'forced': return [(offs * nk, offs * nk)]
    if check == 'retry':
        # A strong compare-exchange: its retryok calls, then its retry calls, each counted apart.
        c = max(8 * n, nk)
        return [(nk, nk), (c, c)] if op == 'cas_strong' else [(c, c)]
    xr = race_round(op, n, M)
    c = M if op in ('load', 'store') else -(-M // xr) * xr
    return [(c, None if op.startswith('cas') else c)] * 4


def race_round(op, n, M):
    """A read-modify-write race's round, the calls (a compare-exchange: the successes) each thread
    makes in it, as the driver's: 2n (the thread's lane bits) for fetch_or, fetch_and, fetch_xor
    and fetch_nand; min(M, (2^8n - 1) / 4) for exchange; min(M, (2^8n - 1) / 10) for fetch_add,
    fetch_sub and a compare-exchange (thread t adding t + 1, the round's values distinct)."""
    m = (1 << (8 * n)) - 1
    if op in ('fetch_or', 'fetch_and', 'fetch_xor', 'fetch_nand'): return 2 * n
    return min(M, m // 4 if op == 'exchange' else m // 10)


def counts_ok(r, budget):
    """A roster record's counts against the budget (REPS, M): each in calls()'s range, and a
    load or store race's synchronized calls exactly SYNC (thread 0 publishes NPUB times, the other
    writer not at all, each reader loads each publication), and a compare-exchange race's
    successes exactly its whole rounds' (race_successes)."""
    if r.case == 'sp-test': return r.ev['calls'] == (1,)
    rng = calls(r.check, r.case, *budget)
    return all(lo <= x and (hi is None or x <= hi) for x, (lo, hi) in zip(r.ev['calls'], rng)) and \
        r.ev.get('sync', SYNC) == SYNC and ('ok' not in r.ev or r.ev['ok'] == race_successes(r.case, budget[1]))


def race_successes(case, M):
    """A compare-exchange race's successes per thread: whole rounds of race_round's."""
    r = case.split('.')
    xr = race_round(r[0], int(r[1]), M)
    return (-(-M // xr) * xr,) * 4


def want_calls(r, budget):
    s = ','.join(f'{lo}' if lo == hi else f'{lo}..{hi or ""}' for lo, hi in calls(r.check, r.case, *budget))
    return f'calls={s}' + (' sync=' + ','.join(map(str, SYNC)) if 'sync' in r.ev else '') + \
        (' ok=' + ','.join(map(str, race_successes(r.case, budget[1]))) if 'ok' in r.ev else '')


def runnable(case, check, lse, rcpc):
    """None if the case's row runs on a CPU with these features, else the skip reason."""
    path = case_path(check, case)
    if path == 'lse' and not lse: return 'no-lse'
    if path == 'rcpc' and not rcpc: return 'no-rcpc'
    return None


def must_fault(r, lse, rcpc):
    e = expect(r)
    return (e['lse'] and not lse) or (e['rcpc'] and not rcpc)


LSE_INSN = re.compile(r'(cas|casp|swp|ld(add|clr|eor|set|smax|smin|umax|umin)|st(add|clr|eor|set|smax|smin|umax|umin))(a|l|al)?[bh]?')
RCPC_INSN = re.compile(r'ldapr[bh]?')


def first_faults(facts):
    """FACTS (a64-atomics-facts of atomics.o: every word of every function, decoded by this
    repository's decoder, independently of the generator's table) -> {function: [(offset in the
    function, mnemonic)]} of its LSE and ldapr instructions, in address order."""
    out, cur, lo = {}, None, 0
    for n, line in enumerate(read_lines(facts), 1):
        x = line.split('\t')
        if x[0] == 'F' and len(x) == 6: cur, lo = out.setdefault(x[1], []), int(x[3]); continue
        if x[0] != 'I' or len(x) != 10 or cur is None: harness(f'[harness] {facts}:{n}: not a facts line')
        mn = x[2].split(' ')[0]
        if LSE_INSN.fullmatch(mn) or RCPC_INSN.fullmatch(mn): cur.append((int(x[1]) - lo, mn))
    return out


def fault_at(faults, r, lse, rcpc):
    """The offset of row R's first instruction a CPU with LSE, RCPC lacks, decoded (None if none)."""
    for off, mn in faults.get('lxa_a_' + '_'.join(x for x in r if x != '-'), []):
        if (not lse and LSE_INSN.fullmatch(mn)) or (not rcpc and RCPC_INSN.fullmatch(mn)): return off
    return None


def sigill_runs(body, cpu, lse, rcpc, where):
    """sigill's report lines (exactly one `SIGILL ID yes OFFSET fault=F` or `SIGILL ID no
    fault=F` per row) judged against the mapping, as ledger records: a row that must fault on this
    CPU (it uses LSE or ldapr, which the CPU lacks) at its first such instruction, a baseline row
    never; other rows are not judged here."""
    by = {}
    for n, line in enumerate(body, 2):
        w = line.split()
        ok = len(w) >= 4 and w[0] == 'SIGILL' and w[1] in ROWS and (
            (len(w) == 5 and w[2] == 'yes' and INT.match(w[3])) or (len(w) == 4 and w[2] == 'no'))
        if not ok or not re.fullmatch(r'fault=(-1|0|[1-9][0-9]*)', w[-1]):
            raise Bad(f'[claim sigill.whole] {where}:{n}: a malformed report: {line.strip()[:100]}')
        if w[1] in by: raise Bad(f'[claim sigill.whole] {where}:{n}: {w[1]}: more than one report')
        by[w[1]] = w[2:]
    if len(by) != NROWS: raise Bad(f'[claim sigill.whole] {where}: {NROWS - len(by)} rows unreported (the driver stopped early?)')
    out = []
    for i, r in ROWS.items():
        must = must_fault(r, lse, rcpc)
        if not must and r[4] != 'baseline': continue
        got, fault = by[i], int(by[i][-1].split('=')[1])
        e = expect(r)
        if must:
            if got[0] != 'yes': res = f'fail [claim sigill.fault] no SIGILL, though the mapping requires {"LSE" if e["lse"] else "ldapr"}'
            elif fault < 0: res = 'fail [claim sigill.fault] the block has no instruction of the required class'
            elif int(got[1]) != fault: res = f'fail [claim sigill.fault] SIGILL at +{got[1]}, not at +{fault}'
            else: res = f'done report=yes@{got[1]}'
        else: res = 'done report=no' if got[0] == 'no' else f'fail [claim sigill.baseline] an unexpected SIGILL at +{got[1]}'
        out.append(f'RUN sigill {i}@{cpu} {cpu} {res}')
    return records(out, where)


MODE_CHECKS = {'single': ('single', 'canary', 'forced', 'retry'), 'race': ('race',), 'sptest': ('single',), 'sigill': ('sigill',)}


def driver(log, mode, cpu, budget, row=None):
    """A driver run's whole report (see the header): its records and the CPU's (LSE, LRCPC)."""
    ls = read_lines(log)
    m = re.fullmatch(r'# cpu (\S+): hwcap atomics ([01]) lrcpc ([01])', ls[0]) if ls else None
    if not m or m.group(1) != cpu: raise Bad(f'[claim record.kind] {log}:1: not the header `# cpu {cpu}: hwcap atomics A lrcpc R`')
    if len(ls) < 2 or ls[-1] != f'END {mode}':
        raise Bad(f'[claim tool.verdict] {log}: no verdict line `END {mode}` at its end (the driver stopped early?)')
    lse, rcpc = m.group(2) == '1', m.group(3) == '1'
    body = ls[1:-1]
    if mode == 'sigill': return sigill_runs(body, cpu, lse, rcpc, log), lse, rcpc
    rs = records(body, log)
    for r in rs:
        if r.check not in MODE_CHECKS[mode] or r.cpu != cpu:
            raise Bad(f'[claim record.fields] {log}: {r.check} {r.case} recorded on {r.cpu}, in a {mode} report on {cpu}')
    if mode == 'sptest': req = {('single', 'sp-test')}
    else: req = {(k, c) for k in MODE_CHECKS[mode] for c in CASES[k] if row is None or c.split('@')[0] == row}
    got = {(r.check, r.case) for r in rs}
    if got != req:
        miss, extra = sorted(req - got), sorted(got - req)
        raise Bad(f'[claim record.whole] {log}: the report is not the {mode} cases{" of " + row if row else ""}: '
                  f'{len(miss)} missing {miss[:2]}, extra {extra[:2]}')
    for r in rs:
        why = runnable(r.case, r.check, lse, rcpc) if r.case != 'sp-test' else None
        if r.status == 'skip' and why is None: raise Bad(f'[claim join.skips] {log}: {r.check} {r.case}: skipped, though its path runs on {cpu}')
        if r.status != 'skip' and why: raise Bad(f'[claim join.roster-path] {log}: {r.check} {r.case}: {r.status}, though {cpu} lacks its path')
        if r.status == 'done' and not counts_ok(r, budget):
            raise Bad(f'[claim join.calls] {log}: {r.check} {r.case}: {" ".join(r.line.split()[5:])}, but its budget gives {want_calls(r, budget)}')
    return rs, lse, rcpc


def driver_main(log, mode, cpu, reps, M, ledger, row=None, targets=()):
    """`driver`: the report's records into LEDGER; then each targeted (check, case)'s own
    diagnostic, `<|>` between them, on the line `TARGETS ...`: exit 0 if every one failed, 4 if
    one did not (its status shown)."""
    rs, _, _ = driver(log, mode, cpu, (reps, M), row)
    open(ledger, 'w').write(''.join(r.line + '\n' for r in rs))
    if not targets: return 0
    by = {(r.check, r.case): r for r in rs}
    segs, ok = [], True
    for k, c in targets:
        r = by.get((k, c))
        if r is None: harness(f'[harness] the target {k} {c} is not a case of the report')
        if r.status == 'fail': segs.append(f'{k} {c}: {r.ev}')
        else: ok = False; segs.append(f'not {k} {c}: {r.status}')
    print('TARGETS ' + ' <|> '.join(segs))
    return 0 if ok else NEGATIVE


def cpuset(spec):
    """`CPU:LR,...` -> [(cpu, lse, rcpc)]"""
    out = []
    for x in spec:
        c, _, f = x.partition(':')
        if len(f) != 2 or any(ch not in '01' for ch in f): harness(f'[harness] bad --cpus entry {x}')
        out.append((c, f[0] == '1', f[1] == '1'))
    return out


def required(check, compilers, cpus=()):
    if check in CASES: return sorted(CASES[check])
    if check == 'sigill':
        return [f'{rid(r)}@{c}' for c, lse, rcpc in cpuset(cpus) for r in rows()
                if must_fault(r, lse, rcpc) or r[4] == 'baseline']
    if check == 'gcc': return [f'{rid(r)}@{c}' for r in rows() for c in compilers]
    harness(f'[harness] unknown check {check}')


def join(check, ledger, compilers, allow, cpus=(), budget=None, mutant=None, facts=None):
    """The verdict on LEDGER's CHECK records (see the header). BUDGET (REPS, M): the driver's.
    MUTANT: a negative control's case, which must have failed, while every other case is as a
    clean run's (the mutant's run is otherwise complete)."""
    req = set(required(check, compilers, cpus))
    if check in ROSTER and budget is None: harness('[harness] --reps and --race-m are required for ' + check)
    if mutant is not None and mutant not in req: harness(f'[harness] the mutant case {mutant} is not a required {check} case')
    roster = {c: (lse, rcpc) for c, lse, rcpc in cpuset(cpus)} if check in ROSTER else {}
    sig = {c: (lse, rcpc) for c, lse, rcpc in cpuset(cpus)}
    if check == 'sigill' and facts is None: harness('[harness] --facts is required for sigill')
    faults = first_faults(facts) if check == 'sigill' else {}
    done, errs, by, mfail = set(), [], {}, False
    for r in read_ledger(ledger):
        if r.check != check: continue
        by[(r.case, r.cpu)] = r
        if roster and r.cpu not in roster: errs.append(f'[claim join.roster] {r.case} recorded on {r.cpu}, not on the roster')
        if r.case not in req: errs.append(f'[claim join.unknown] {r.case} on {r.cpu} is not a required {check} case'); continue
        if r.status == 'done':
            if check in ROSTER and not counts_ok(r, budget):
                errs.append(f'[claim join.calls] {r.case} on {r.cpu}: {" ".join(r.line.split()[5:])}, but its budget gives {want_calls(r, budget)}')
            elif check == 'sigill' and (r.ev['report'] != 'no') != must_fault(ROWS[r.case.split('@')[0]], *sig[r.cpu]):
                errs.append(f'[claim sigill.fault] {r.case}: report={r.line.split("=")[-1]}, but {r.cpu} must fault on it' if r.ev['report'] == 'no' else
                            f'[claim sigill.baseline] {r.case}: report={r.line.split("=")[-1]}, but no baseline row may fault')
            elif check == 'sigill' and r.ev['report'] != 'no' and \
                    r.ev["report"] != fault_at(faults, ROWS[r.case.split("@")[0]], *sig[r.cpu]):
                errs.append(f'[claim sigill.fault] {r.case}: report=yes@{r.ev["report"]}, but its first instruction {r.cpu} lacks, '
                            f'decoded, is at +{fault_at(faults, ROWS[r.case.split("@")[0]], *sig[r.cpu])}')
            else: done.add(r.case)
        elif r.status == 'fail' and r.case == mutant: mfail = True
        elif r.status == 'fail': errs.append(f'[claim join.fail] {r.case} on {r.cpu}: failed: {r.ev}')
        elif r.ev not in allow: errs.append(f'[claim join.skips] {r.case} on {r.cpu}: skipped ({r.ev}), which this run does not allow')
    for c, (lse, rcpc) in roster.items():
        nbad = 0
        for case in sorted(req):
            r, want = by.get((case, c)), runnable(case, check, lse, rcpc)
            if r is None: bad = '[claim join.roster] no record'
            elif want is None and r.status == 'skip': bad = f'[claim join.skips] skipped ({r.ev}), though its path runs on {c}'
            elif want is not None and r.status != 'skip': bad = f'[claim join.roster-path] {r.status}, though {c} lacks its path'
            elif want is not None and r.ev != want: bad = f'[claim join.skips] skipped ({r.ev}), not {want}'
            else: continue
            nbad += 1
            if nbad <= 5: errs.append(f'{case} on {c}: {bad}')  # [relay] bad is tagged
        if nbad > 5: errs.append(f'... and {nbad - 5} more roster problems on {c}')  # [relay] the first five are tagged
    if mutant is not None:
        if not mfail: errs.append(f'[claim join.mutant] the mutant case {mutant} did not fail')
        req, done = req - {mutant}, done - {mutant}
    missing = sorted(req - done)
    for m in missing[:20]: errs.append(f'[claim join.complete] {m}: no completed {check} run')
    if len(missing) > 20: errs.append(f'[claim join.complete] ... and {len(missing) - 20} more {check} cases with no completed run')
    for e in errs: print(f'FAIL: {check}: {e}')  # [relay] each tagged above
    print(f'{check}: {len(done)} of {len(req)} required cases done, {len(errs)} problems')
    return NEGATIVE if errs else 0


# ---- litmus: the inventory, the plan and the results ----

# The hand-written tests' kinds (litmus.c); a generated test's comes from GATED: forbidden, or
# mutant for one of its test and path's own mutations (LITMUS_MUTANTS).
HAND = {'mp_plain': 'allowed', 'mp_wfence': 'allowed', 'mp_rfence': 'allowed', 'sb_plain': 'allowed',
        'mp_rel_acq': 'forbidden', 'sb_sc': 'forbidden'}
CONTROLS = {'mp': ['mp_plain', 'mp_wfence', 'mp_rfence'], 'sb': ['sb_plain']}
# Each MP mutant's side: w (the writer's release or fence dropped) or r (the reader's acquire).
MP_SIDE = {'stlr-str': 'w', 'stlxr-stxr': 'w', 'swpl-swp': 'w', 'wdmb-drop': 'w',
           'ldar-ldr': 'r', 'ldapr-ldr': 'r', 'ldaxr-ldxr': 'r', 'ldadda-ldadd': 'r', 'rdmb-drop': 'r'}
# The models the runs may schedule under QEMU, and their features (LSE, LRCPC): the plan's
# measured features must agree.
FEATURES = {'cortex-a53': (False, False), 'cortex-a72': (False, False), 'cortex-a78ae': (True, True),
            'neoverse-n1': (True, True)}
# qualify's candidates, and the least budget its evidence may have (the long one).
CANDIDATES = ['cortex-a53', 'cortex-a72', 'cortex-a78ae']
QUALIFY_N, QUALIFY_T = 20000000, 30.0
# QEMU versions never allowed to gate store buffering, whatever a record says: 10.2.1 shows
# forbidden sb.sc outcomes (litmus.sh qualify). A version line matches one if the version is
# followed by the end of the line or a character that does not continue it (not a digit, nor a
# dot and a digit): `10.2.1 (Debian ...)` and `10.2.1-1` match, `10.2.10` and `10.2.1.1` do not.
EXCLUDED = ['10.2.1']
WIDTHS = ('1', '2', '4', '8')


def excluded(qline):
    return any(re.match(r'^qemu-aarch64 version ' + re.escape(v) + r'(?![0-9]|\.[0-9])', qline) for v in EXCLUDED)


def kind_of(t):
    """The kind the inventory gives test t, or None if it names no test."""
    if t in HAND: return HAND[t]
    name, sep, mut = t.partition('~')
    test, _, path = name.partition('@')
    if path not in GATED.get(test, []): return None
    if not sep: return 'forbidden'
    return 'mutant' if mut in LITMUS_MUTANTS.get(name, []) else None


def family(t): return 'mp' if t.startswith('mp') else 'sb'


def litmus_tests(fam):
    """The generated tests of FAMILY, each with its mutants, as litmus.sh schedules them."""
    out = []
    for t, ps in LITMUS:
        if family(t) != fam: continue
        for p in ps: out += [f'{t}@{p}'] + [f'{t}@{p}~{m}' for m in LITMUS_MUTANTS.get(f'{t}@{p}', [])]
    return out


# A batch's configuration, as the engine reports it: every knob given, each once.
SEED = re.compile(r'0|[1-9][0-9]{0,18}')
CFG_RX = re.compile(r'K=([1-9][0-9]*),order=(seq|shuf),stride=([1-9][0-9]*),warm=(none|rd),line=([1-9][0-9]*),delay=(0|[1-9][0-9]*):(0|[1-9][0-9]*)')
KNOBS = ['K', 'order', 'stride', 'warm', 'line', 'delay']
CPU_LIMIT = 1024   # glibc's CPU_SETSIZE: the engine's cpu_set_t holds CPUs 0 to 1023 (litmus_rules.h asserts it)
# The engine's rules for a configuration and its CPU pair, the one source of them: each an
# expression over K, stride, line, d0 and d1 (the delay), cpu0 and cpu1 in the syntax C and Python share (integers, parentheses,
# + - % & == != <= >= < > and gcd(a, b); && and || spelt `and` and `or` here). matrix.py checks
# every plan's and result's configuration against them (engine_rule()), and `litmus-rules-h`
# writes them as litmus_rules.h, with which litmus.c's main checks its own options: evidence the
# engine would refuse is never accepted.
ENGINE_RULES = [
    'K >= 1 and K <= 1048576',
    'stride >= 1 and stride <= 4294967295 and gcd(stride, K) == 1',
    'line >= 8 and line <= 65536 and (line & (line - 1)) == 0',
    'd0 <= 4294967295 and d1 <= 4294967295',
    f'cpu0 < {CPU_LIMIT} and cpu1 < {CPU_LIMIT} and cpu0 != cpu1',
]
RULE_TOKENS = re.compile(r'(\s+|K|stride|line|d0|d1|cpu0|cpu1|gcd|and|or|[0-9]+|[-+%&(),]|==|!=|<=|>=|<|>)')
assert all(not RULE_TOKENS.sub('', x) for x in ENGINE_RULES), 'an engine rule outside the shared syntax'


def engine_rule(cfg, cpus):
    """The first engine rule configuration CFG (CFG_RX) on CPUS (cpus_ok) breaks, or None."""
    m = CFG_RX.fullmatch(cfg)
    a, _, b = cpus.partition(',')
    v = dict(K=int(m.group(1)), stride=int(m.group(3)), line=int(m.group(5)), d0=int(m.group(6)), d1=int(m.group(7)),
             cpu0=int(a), cpu1=int(b))
    return next((x for x in ENGINE_RULES if not eval(x, {'__builtins__': {}, 'gcd': math.gcd}, v)), None)


def rules_h():
    """litmus_rules.h: the engine rules as litmus.c's check (gcd() defined before it)."""
    out = ['/* Generated by matrix.py litmus-rules-h from its ENGINE_RULES: do not edit. */',
           f'_Static_assert(CPU_SETSIZE == {CPU_LIMIT}, "matrix.py\'s CPU_LIMIT is not this cpu_set_t\'s size");',
           'static const char *litmus_rule_broken(unsigned long long K, unsigned long long stride, unsigned long long line,',
           '                                      unsigned long long d0, unsigned long long d1, unsigned long long cpu0,',
           '                                      unsigned long long cpu1) {']
    for x in ENGINE_RULES:
        c = x.replace(' and ', ' && ').replace(' or ', ' || ')
        out.append(f'  if (!({c})) return "{x}";')
    out += ['  (void)d0; (void)d1;', '  return 0;', '}']
    return '\n'.join(out) + '\n'


def cfg_of(args):
    """KNOB... (`-K n -order o -stride s -warm w -line l -delay a:b`, every one exactly once, and
    `--set KEY=VALUE` overrides) as the engine's cfg string."""
    v, sets = {}, []
    while args:
        k = args.pop(0)
        if k == '--set': sets.append(args.pop(0).partition('=')); continue
        if not k.startswith('-') or k[1:] not in KNOBS or k[1:] in v or not args: harness(f'[harness] litmus-cfg: bad knobs at {k}')
        v[k[1:]] = args.pop(0)
    for k, _, x in sets:
        if k not in v: harness(f'[harness] litmus-cfg: --set {k}: no such knob')
        v[k] = x
    if set(v) != set(KNOBS): harness(f'[harness] litmus-cfg: knobs {sorted(set(KNOBS) - set(v))} missing')
    s = ','.join(f'{k}={v[k]}' for k in KNOBS)
    if not CFG_RX.fullmatch(s): harness(f'[harness] litmus-cfg: {s} is not a configuration')
    if engine_rule(s, '0,1'): harness(f'[harness] litmus-cfg: {s} breaks the engine rule {engine_rule(s, "0,1")}')
    return s


def knobs_of(cfg):
    if not CFG_RX.fullmatch(cfg): harness(f'[harness] litmus-knobs: {cfg} is not a configuration')
    return ' '.join(f'-{k} {x.partition("=")[2]}' for k, x in zip(KNOBS, cfg.split(',')))


Batch = collections.namedtuple('Batch', 'fam model w cpus cfg seed tests')
Plan = collections.namedtuple('Plan', 'budget models batches')
RESULT = re.compile(r'LITMUS (\S+) w=(1|2|4|8) cfg=(\S+) cpus=((?:0|[1-9][0-9]*),(?:0|[1-9][0-9]*)) seed=(0|[1-9][0-9]{0,18}) n=([0-9]+) rounds=([0-9]+) '
                    r'00:([0-9]+) 01:([0-9]+) 10:([0-9]+) 11:([0-9]+) relaxed=([0-9]+) kind=(allowed|forbidden|mutant) '
                    r'budget=n:([0-9]+),t:([0-9]+(?:\.[0-9]+)?) stop=([nt]) elapsed=([0-9]+\.[0-9]+) label=(\S+)')
Result = collections.namedtuple('Result', 'test w cfg cpus seed n rounds bins relaxed kind budget stop elapsed label fam')


def cpus_ok(c):
    a, _, b = c.partition(',')
    return bool(INT.match(a)) and bool(INT.match(b)) and a != b


def parse_result(line, where):
    m = RESULT.fullmatch(line)
    if not m: raise Bad(f'[claim decide.parse] {where}: not a result: {line[:140]}')
    g = m.groups()
    t, w, cfg, cpus, seed, g = g[0], g[1], g[2], g[3], g[4], g[1:]
    r = Result(t, w, cfg, cpus, seed, int(g[4]), int(g[5]), tuple(int(x) for x in g[6:10]), int(g[10]), g[11],
               (int(g[12]), float(g[13])), g[14], float(g[15]), g[16], family(t))
    d = f'{where}: {t} w={w} on {r.label}'
    if not CFG_RX.fullmatch(cfg) or not cpus_ok(cpus): raise Bad(f'[claim record.fields] {d}: cfg={cfg} cpus={cpus} is no configuration and CPU pair')
    if engine_rule(cfg, cpus): raise Bad(f'[claim record.engine] {d}: cfg={cfg} cpus={cpus} breaks the engine rule {engine_rule(cfg, cpus)}, so the engine ran no such batch')
    want = kind_of(t)
    if want is None: raise Bad(f'[claim decide.kind] {d}: no such test in the inventory')
    if r.kind != want: raise Bad(f'[claim decide.kind] {d}: labelled kind={r.kind}, but the inventory says {want}')
    rx = r.bins[2] if r.fam == 'mp' else r.bins[0]
    if r.n <= 0 or sum(r.bins) != r.n: raise Bad(f'[claim decide.histogram] {d}: the histogram sums to {sum(r.bins)}, not n={r.n}')
    if r.relaxed != rx: raise Bad(f'[claim decide.histogram] {d}: relaxed={r.relaxed}, but the histogram has {rx}')
    K = int(CFG_RX.fullmatch(cfg).group(1))
    if r.rounds < 1 or r.n != r.rounds * K: raise Bad(f'[claim decide.budget] {d}: n={r.n} is not {r.rounds} whole rounds of K={K}')
    bn, bt = r.budget
    if (r.stop == 'n' and r.n < bn) or (r.stop == 't' and r.elapsed < bt):
        raise Bad(f'[claim decide.budget] {d}: stop={r.stop} at n={r.n}, {r.elapsed}s, before its budget n:{bn},t:{bt:g}')
    return r


def read_results(path):
    return [parse_result(l, f'{path}:{n}') for n, l in enumerate(read_lines(path), 1)]


def check_batch(b, where):
    """A batch's tests: (MP, SB) its family's controls first, then tests of the family the
    inventory knows; (probe) hand-written tests; none twice."""
    if len(set(b.tests)) != len(b.tests): raise Bad(f'[claim decide.unique] {where}: the {b.fam} batch w={b.w} on {b.model} has a test twice')
    # Every batch with an SB test runs undelayed, whatever its family or label: a delayed thread
    # runs after the other, which suppresses store buffering's relaxed outcome.
    sb = [t for t in b.tests if family(t) == 'sb']
    if sb and not b.cfg.endswith(',delay=0:0'):
        raise Bad(f'[claim decide.sb-delay] {where}: the {b.fam} batch w={b.w} on {b.model} runs SB tests ({" ".join(sb[:3])}) '
                  f'at {b.cfg}, not undelayed (delay=0:0)')
    if b.fam == 'probe':
        if not b.tests or any(t not in HAND for t in b.tests): raise Bad(f'[claim record.plan] {where}: a probe batch of {b.tests}')
        return
    c = CONTROLS[b.fam]
    if list(b.tests[:len(c)]) != c:
        raise Bad(f'[claim decide.controls] {where}: the {b.fam.upper()} batch w={b.w} on {b.model} does not start with its controls {c}')
    for t in b.tests[len(c):]:
        if t in HAND or kind_of(t) is None or family(t) != b.fam: raise Bad(f'[claim decide.kind] {where}: {t} is not a {b.fam} test of the inventory')


def read_plan(path):
    """The plan (see the header)."""
    budget, models, batches, keys = None, {}, [], set()
    for n, l in enumerate(read_lines(path), 1):
        x, where = l.split(), f'{path}:{n}'
        if n == 1:
            if len(x) != 3 or x[0] != 'budget' or not INT.match(x[1]) or not re.fullmatch(r'[0-9]+(\.[0-9]+)?', x[2]):
                raise Bad(f'[claim record.plan] {where}: the plan does not start with its budget: {l[:80]}')
            budget = (int(x[1]), float(x[2]))
        elif len(x) == 5 and x[0] == 'model' and x[1] in CONTROLS and x[3] in '01' and x[4] in '01' and len(x[3] + x[4]) == 2:
            if (x[1], x[2]) in models: raise Bad(f'[claim record.plan] {where}: a second model record of {x[1]} {x[2]}')
            models[(x[1], x[2])] = (x[3] == '1', x[4] == '1')
        elif len(x) >= 8 and x[0] == 'batch' and x[3] in WIDTHS and cpus_ok(x[4]) and CFG_RX.fullmatch(x[5]) and SEED.fullmatch(x[6]):
            if engine_rule(x[5], x[4]): raise Bad(f'[claim record.engine] {where}: cfg={x[5]} cpus={x[4]} breaks the engine rule {engine_rule(x[5], x[4])}')
            b = Batch(x[1], x[2], x[3], x[4], x[5], x[6], tuple(x[7:]))
            if b.fam != 'probe' and (b.fam, b.model) not in models: raise Bad(f'[claim record.plan] {where}: a batch of no model record')
            if (b.fam, b.model, b.w) in keys: raise Bad(f'[claim decide.unique] {where}: a second {b.fam} batch w={b.w} on {b.model}')
            keys.add((b.fam, b.model, b.w))
            check_batch(b, where)
            batches.append(b)
        else: raise Bad(f'[claim record.plan] {where}: not a plan record: {l[:100]}')
    if budget is None: raise Bad(f'[claim record.plan] {path}: an empty plan')
    return Plan(budget, models, batches)


def plan_of(results, where):
    """The self-tests' fixtures' plan: their results' batches as they ran (consecutive results of
    one width, cfg, CPUs and label), checked as a plan's would be."""
    batches, keys = [], set()
    for r in results:
        k = (r.fam, r.label, r.w, r.cpus, r.cfg, r.seed)
        if batches and batches[-1][0] == k: batches[-1][1].append(r.test); continue
        if (r.fam, r.label, r.w) in keys: raise Bad(f'[claim decide.unique] {where}: a second {r.fam} batch w={r.w} on {r.label}')
        keys.add((r.fam, r.label, r.w))
        batches.append((k, [r.test]))
    out = [Batch(f, m, w, c, g, sd, tuple(ts)) for (f, m, w, c, g, sd), ts in batches]
    for b in out: check_batch(b, where)
    return Plan(results[0].budget if results else None, {}, out)


def match(plan, results, where):
    """The results, exactly the plan's batches in order: [(batch, {test: result})]."""
    want = [(b, t) for b in plan.batches for t in b.tests]
    if len(results) != len(want): raise Bad(f'[claim decide.plan] {where}: {len(results)} results, but the plan has {len(want)}')
    out, i = [], 0
    for b in plan.batches:
        rs = {}
        for t in b.tests:
            r = results[i]; i += 1
            got, exp = (r.test, r.w, r.cfg, r.cpus, r.seed, r.label, r.budget), (t, b.w, b.cfg, b.cpus, b.seed, b.model, plan.budget)
            if got != exp: raise Bad(f'[claim decide.plan] {where}: result {i} is {got}, but the plan has {exp}')
            rs[t] = r
        out.append((b, rs))
    return out


def required_tests(fam, lse, rcpc):
    """A batch's tests the inventory requires on a model with these features: its family's
    controls and every gated test of the family on each path the model has, with its mutants."""
    return CONTROLS[fam] + [t for t in litmus_tests(fam) if not (('@lse' in t and not lse) or ('@rcpc' in t and not rcpc))]


def roster(env, qual, plan):
    """The (family, model) pairs a run must have, derived from ENV and the records (as litmus.sh
    schedules them), and per pair every (model, width, test) the inventory requires there (with
    the model's known features, or natively the plan's measured ones): the plan's are exactly
    those (and the results are the plan's)."""
    if env == 'native': want = {('mp', 'native'), ('sb', 'native')}
    else:
        sb = qual.get(env[len('qemu:'):]) or ['neoverse-n1']
        for x in sb:
            if x not in FEATURES: raise Bad(f'[claim decide.roster] no known features for the model {x}')
        if not (any(FEATURES[x][0] for x in sb) and any(FEATURES[x][1] for x in sb)) and 'neoverse-n1' not in sb:
            sb = sb + ['neoverse-n1']
        want = {('mp', 'neoverse-n1')} | {('sb', x) for x in sb}
    for (fam, x), f in plan.models.items():
        if x in FEATURES and f != FEATURES[x]: raise Bad(f'[claim decide.roster] the plan measured {x} as LSE, LRCPC {f}, not {FEATURES[x]}')
    if set(plan.models) != want: raise Bad(f'[claim decide.roster] the run must have {sorted(want)}; the plan has {sorted(plan.models)}')
    got = {(b.model, b.w, t) for b in plan.batches for t in b.tests}
    req = set()
    for fam, x in sorted(want):
        lse, rcpc = FEATURES[x] if x in FEATURES else plan.models[(fam, x)]
        req |= {(x, w, t) for w in WIDTHS for t in required_tests(fam, lse, rcpc)}
    if got != req:
        raise Bad(f'[claim decide.roster] the plan is not the roster (the families, widths and the models\' paths): '
                  f'missing {sorted(req - got)[:3]}, extra {sorted(got - req)[:3]}')


def decide(env, records, results, plan, outdir, fixture=False):
    """The verdict (litmus.sh's header): OUTDIR/summary.md and OUTDIR/ledger, the summary printed.
    A self-test's FIXTURE has no roster, and its plan, if none is given, is its results' batches."""
    qual = {}
    for l in open(records):
        m = re.match(r'^Qualified QEMU \(store buffering\): "(.*)": (.*)$', l.strip())
        if m: qual[m.group(1)] = m.group(2).split()
    native = env == 'native'
    qline = env[len('qemu:'):] if env.startswith('qemu:') else None
    if not native and qline is None: harness(f'[harness] litmus-decide: bad ENV {env}')
    # The exclusion comes before any record or model is looked up.
    ex = qline is not None and excluded(qline)
    if qline is not None:
        print(f'[claim decide.excluded] QEMU "{qline}" is {"" if ex else "not "}excluded (EXCLUDED: {", ".join(EXCLUDED)})')
    rs = read_results(results)
    if plan is None: p = plan_of(rs, results)
    else:
        p = read_plan(plan)
        if not fixture: roster(env, qual, p)
    S, L, fails = [], [], []
    stats = {f: {'batches': 0, 'sensitive': 0, 'tests': 0, 'forbidden': 0, 'gated': 0, 'ctl': collections.Counter(),
                 'n': collections.Counter(), 'reasons': set(), 'mut': [0, 0, 0]} for f in CONTROLS}
    for b, by in match(p, rs, results):
        first = CONTROLS[b.fam][0]
        sens = by[first].relaxed > 0
        fs = stats[b.fam]
        fs['batches'] += 1; fs['sensitive'] += sens
        for c in CONTROLS[b.fam]: fs['ctl'][c] += by[c].relaxed; fs['n'][c] += by[c].n
        if b.fam == 'mp': gates, why = (sens, 'insensitive on this runner') if native else (False, 'functional under QEMU')
        elif native: gates, why = True, ''
        elif ex: gates, why = False, f'not gated: [claim decide.excluded] QEMU "{qline}" is excluded'
        elif qline not in qual: gates, why = False, f'not gated: QEMU "{qline}" is not qualified'
        elif b.model not in qual[qline]: gates, why = False, f'not gated: model {b.model} is not qualified for "{qline}"'
        else: gates, why = True, ''
        if why: fs['reasons'].add(why)
        for t in b.tests[len(CONTROLS[b.fam]):]:
            r = by[t]
            name, _, mut = t.partition('~')
            test, _, path = name.partition('@')
            if r.kind == 'forbidden':
                fs['tests'] += 1; fs['gated'] += gates; fs['forbidden'] += r.relaxed
                case = f'RUN litmus {test}@{b.w}@{path} {b.model}'
                if r.relaxed and gates:
                    fails.append(f'{t} w={b.w} on {b.model}: the forbidden outcome {r.relaxed} times in {r.n}')
                    L.append(f'{case} fail [claim decide.gates] forbidden outcome {r.relaxed} times in {r.n}')
                else:
                    if r.relaxed: S.append(f'- [claim decide.reports] {t} w={b.w} on {b.model}: the forbidden outcome {r.relaxed} times in {r.n}, reported ({why})')
                    L.append(f'{case} done n={r.n} control={first}:{by[first].relaxed}')
            else:
                need = {'w': 'mp_rfence', 'r': 'mp_wfence'}.get(MP_SIDE[mut]) if b.fam == 'mp' else None
                if not sens: st = 'not counted (family insensitive)'
                elif need and by[need].relaxed == 0: st = f'not counted ({need} not observed)'
                else: st = 'detected' if r.relaxed else 'not detected'
                fs['mut'][0] += 1; fs['mut'][1] += not st.startswith('not counted'); fs['mut'][2] += st == 'detected'
                S.append(f'- mutant {t} w={b.w} on {b.model}: relaxed {r.relaxed} in {r.n}: {st}')
    def share(f, c):
        n = stats[f]['n'][c]
        return f'{c} {stats[f]["ctl"][c]:,}/{n / 1e6:.1f}M' if n else f'{c} not run'
    out = ['## AArch64 atomics litmus', '', f'Environment: {"native" if native else qline}', '']
    for f, ctls in CONTROLS.items():
        fs = stats[f]
        if not fs['batches']: continue
        c = ', '.join(share(f, x) for x in ctls)
        runs = f'{fs["tests"]} test runs, {fs["gated"]} gated, forbidden {fs["forbidden"]}'
        obs = f'{ctls[0]} observed in {fs["sensitive"]} of {fs["batches"]} batches'
        if f == 'mp' and native and fs['sensitive'] == 0:
            out.append(f'{f.upper()}: insensitive on this runner ({c}); MP tests informational; {runs}')
        elif fs['gated'] == 0: out.append(f'{f.upper()}: {"; ".join(sorted(fs["reasons"]))} ({obs}; {c}); {runs}')
        else: out.append(f'{f.upper()}: {"sensitive" if f == "mp" else "gated"} ({obs}; {c}); {runs}')
        m = fs['mut']
        out.append(f'{f.upper()} mutants: {m[0]} run, {m[1]} counted, {m[2]} detected (reported, never gated)')
    # One verdict line, then (on a failure) one line per gating failure.
    out += [''] + ([f'FAIL: [claim decide.gates] {len(fails)} gating failures'] + [f'- {x}' for x in fails] if fails
                   else ['No gating failure.']) + [''] + S
    if outdir:
        open(os.path.join(outdir, 'summary.md'), 'w').write('\n'.join(out) + '\n')
        open(os.path.join(outdir, 'ledger'), 'w').write(''.join(x + '\n' for x in L))
    print('\n'.join(out))
    return NEGATIVE if fails else 0


def qualify(qline, results, plan):
    p = read_plan(plan)
    if set(p.models) != {('sb', c) for c in CANDIDATES}:
        raise Bad(f'[claim qualify.roster] the plan\'s models are not the candidates {CANDIDATES} (SB only)')
    for (_, x), f in sorted(p.models.items()):
        if f != FEATURES[x]: raise Bad(f'[claim qualify.roster] the plan measured {x} as LSE, LRCPC {f}, not {FEATURES[x]}')
    # The required SB results, derived here: per candidate and width, sb_plain and every gated
    # SB test on each path the candidate has, with its mutants.
    got = {(b.model, b.w, t) for b in p.batches for t in b.tests}
    req = {(c, w, t) for c in CANDIDATES for w in WIDTHS for t in required_tests('sb', *FEATURES[c])}
    if got != req:
        raise Bad(f'[claim qualify.required] the plan is not the candidates\' SB roster: missing {sorted(req - got)[:3]}, extra {sorted(got - req)[:3]}')
    obs, runs, bad, short = collections.Counter(), collections.Counter(), [], []
    for b, by in match(p, read_results(results), results):
        runs[b.model] += 1; obs[b.model] += by['sb_plain'].relaxed > 0
        for t, r in by.items():
            if r.kind == 'forbidden' and r.relaxed: bad.append(f'{t} w={b.w} on {b.model}: forbidden outcome {r.relaxed} times in {r.n}')
            if r.budget[0] < QUALIFY_N or r.budget[1] < QUALIFY_T: short.append(f'{t} w={b.w} on {b.model}: budget n:{r.budget[0]},t:{r.budget[1]:g}')
    keep = [c for c in CANDIDATES if runs[c] == 4 and obs[c] == runs[c]]
    for c in CANDIDATES:
        print(f'{c}: sb_plain observed in {obs[c]} of {runs[c]} batches' +
              ('' if c in keep else ': [claim qualify.sb-plain] dropped (it must observe at every width)'))
    for x in bad: print('[claim qualify.forbidden] forbidden: ' + x)
    for x in short[:3]: print(f'[claim qualify.budget] below the long budget n:{QUALIFY_N},t:{QUALIFY_T:g}: ' + x)
    why = []
    if excluded(qline): why.append(f'[claim qualify.excluded] "{qline}" is excluded')
    else: print(f'[claim qualify.excluded] "{qline}" is not excluded (EXCLUDED: {", ".join(EXCLUDED)})')
    if bad: why.append('[claim qualify.forbidden] a forbidden outcome')
    if short: why.append(f'[claim qualify.budget] {len(short)} results below the long budget')
    if not keep: why.append('[claim qualify.sb-plain] no candidate observed relaxed store buffering in every batch')
    if keep and not any(FEATURES[c][0] for c in keep): why.append('[claim qualify.coverage] no kept model has LSE (sb.x@lse)')
    if keep and not any(FEATURES[c][1] for c in keep): why.append('[claim qualify.coverage] no kept model has LRCPC (sb.sc@rcpc)')
    if why:
        print('DOES NOT QUALIFY: ' + '; '.join(why))  # [relay] each reason is tagged
        return NEGATIVE
    print(f'QUALIFIES: Qualified QEMU (store buffering): "{qline}": {" ".join(keep)}')
    return 0


def probe(plan, results, summary, mode, chosen):
    """The probes' summary and sanity verdict: a forbidden outcome in a sanity test (the
    inventory's forbidden hand-written tests: mp_rel_acq, sb_sc) fails. The results must be the
    plan's, and include every sanity test at exactly the widths 1, 2, 4 and 8."""
    bs = match(read_plan(plan), read_results(results), results)
    rows_ = [r for b, by in bs for r in by.values()]
    have = {(r.test, r.w) for r in rows_ if HAND[r.test] == 'forbidden'}
    want = {(t, w) for t, k in HAND.items() if k == 'forbidden' for w in WIDTHS}
    if have != want:
        raise Bad(f'[claim probe.coverage] the sanity results are not every sanity test at every width: '
                  f'missing {sorted(want - have)[:3]}, extra {sorted(have - want)[:3]}')
    out = [f'## AArch64 atomics litmus: {mode}', '', f'Chosen configuration: `{chosen}`', '']
    agg = collections.OrderedDict()
    for r in rows_:
        d = agg.setdefault((r.label.split('/')[0], r.cfg, r.cpus, r.w), collections.OrderedDict())
        t = d.setdefault(r.test, [0, 0, 0, collections.Counter()])  # reps observed, reps, relaxed, histogram
        t[0] += r.relaxed > 0; t[1] += 1; t[2] += r.relaxed
        for o, v in zip(('00', '01', '10', '11'), r.bins): t[3][o] += v
    tests = list(HAND)
    out += ['| phase | configuration | CPUs | width | ' + ' | '.join(tests) + ' |', '|---|---|---|---|' + '---|' * len(tests)]
    for (ph, cfg, cpus, wd), d in agg.items():
        def cell(x):
            n = sum(x[3].values()) or 1
            return f'{x[0]}/{x[1]} ({x[2]}; 00 {100 * x[3]["00"] / n:.1f}%, 11 {100 * x[3]["11"] / n:.1f}%)'
        out.append(f'| {ph} | {cfg} | {cpus} | {wd} | ' + ' | '.join(cell(d[t]) if t in d else '' for t in tests) + ' |')
    out += ['', 'Each cell: repetitions that observed the relaxed (for mp_rel_acq and sb_sc, the forbidden) outcome, of those run, '
            'and (the total count; the shares of outcomes 0,0 and 1,1).']
    bad = [r for r in rows_ if HAND[r.test] == 'forbidden' and r.relaxed]
    out += ['', 'Forbidden outcomes in the sanity tests: ' +
            (', '.join(f'[claim probe.sanity] {r.test} {r.cfg} cpus {r.cpus} w {r.w}: {r.relaxed}' for r in bad) if bad else 'none')]
    open(summary, 'w').write('\n'.join(out) + '\n')
    print('\n'.join(out))
    return NEGATIVE if bad else 0


def choose(plan, results, phase):
    """The probes' choice among PHASE's configurations (the results so far, the plan's): the one in
    which both mp_plain and mp_wfence observed in the most repetitions (ties: the larger of their
    two totals' smaller, then the most repetitions in which sb_plain observed), as `REPS CFG`."""
    obs = collections.defaultdict(dict)   # cfg -> rep -> {test: relaxed}
    for b, by in match(read_plan(plan), read_results(results), results):
        if b.model.split('/')[0] == phase:
            for t, r in by.items(): obs[b.cfg].setdefault(b.model, {})[t] = r.relaxed
    if not obs: raise Bad(f'[claim decide.plan] {results}: no {phase} results to choose from')
    def score(cfg):
        reps = obs[cfg].values()
        both = sum(1 for d in reps if d.get('mp_plain', 0) > 0 and d.get('mp_wfence', 0) > 0)
        low = min(sum(d.get('mp_plain', 0) for d in reps), sum(d.get('mp_wfence', 0) for d in reps))
        return (both, low, sum(1 for d in reps if d.get('sb_plain', 0) > 0))
    best = max(sorted(obs), key=score)
    print(score(best)[0], best)
    return 0


def litmus_check(out, w, cfg, cpus, seed, tests):
    """The kernel probe's report: exactly `CHECK TEST w=W cfg=CFG cpus=CPUS seed=SEED ok` for each
    test, in order: every knob the engine echoes (its width, configuration, CPUs and seed) the
    batch's."""
    got = read_lines(out)
    names = [x.split(' ')[1] if x.startswith('CHECK ') and x.count(' ') > 1 else None for x in got]
    if names != list(tests) or any(not x.endswith(' ok') for x in got):
        raise Bad(f'[claim engine.check-records] the kernel probe at width {w} reported {len(got)} records, not exactly one ok for each of the {len(tests)} tests')
    for x, t in zip(got, tests):
        if x != f'CHECK {t} w={w} cfg={cfg} cpus={cpus} seed={seed} ok':
            raise Bad(f'[claim engine.check-knobs] the kernel probe ran {t} as {x[len("CHECK "):]!r}, not at the batch\'s w={w} cfg={cfg} cpus={cpus} seed={seed}')
    return 0


# The claims inventory. SOURCES are the harness's files, relative to the repository; each line
# that can fail a run (SITES, by the file's kind; pure comment lines aside) must name its claim,
# `[claim ID]`, or say `[harness]` (the harness's own failure) or `[relay]` (a failure whose tagged
# diagnostic its callee printed), in its text or a comment on the line.
SOURCES = ['tests/aarch64/atomics/' + f for f in
           ('driver.c', 'call.S', 'trampoline.S', 'litmus.c', 'matrix.py', 'run.sh', 'compare.sh',
            'litmus.sh', 'lib.sh')] + ['tests/A64AtomicsGen.lean', 'tests/A64AtomicsFacts.lean']
# Each kind's failure-site patterns, each with an example line it must flag (the scanner's own
# check, run by every `claims`: each example untagged is a site, and tagged is not). In C every
# macro or function whose name contains FAIL (or is `fail`) is a site, so a new one is too. The
# examples are spelt in pieces, so that this file's own scan does not flag them.
SITES = {
    'c': [(r'\b\w*FAIL\w*\(', 'P' + 'FAIL("x");'), (r'\bfail\(', 'fa' + 'il(b, "x", i);'),
          (r'fprintf\(stderr', 'fpr' + 'intf(stderr, "x");'), (r'snprintf\((why|c->err|buf, bl)\b', 'snpr' + 'intf(why, sizeof why, "x");')],
    'py': [(r'errs\.append\(', 'errs.' + "append('x')"), (r'\bharness\(f?[\'"]', 'harn' + "ess('x')"),
           (r'\bwhy\.append\(', 'why.' + "append('x')"), (r'sys\.exit\(f?[\'"]', 'sys.' + "exit('x')"),
           (r'print\(f?[\'"].*\b(fail|FAIL)\b', 'pr' + "int('FA" + "IL: x')"), (r'raise Bad\(', 'raise ' + "Bad('x')")],
    'sh': [(r'\bbad "', 'ba' + 'd "x"'), (r'\bFAIL\b', 'echo "FA' + 'IL: x"'), (r'\bexit [1-9]\b', 'ex' + 'it 1')],
    'lean': [(r'throw s!', 'thr' + 'ow s!"x"'), (r'\.error \(?s!', '.err' + 'or s!"x"'), (r'mapError', '|>.map' + 'Error id'),
             (r'IO\.eprintln', 'IO.epr' + 'intln "x"'), (r'IO\.Process\.exit', 'IO.Process.ex' + 'it 1')],
}
SITE_RE = {k: re.compile('|'.join(p for p, _ in v)) for k, v in SITES.items()}
KINDS = {'.c': ['c'], '.S': [], '.py': ['py'], '.sh': ['sh', 'py'], '.lean': ['lean']}
# Each kind's comment lines (a C block comment's continuation lines start with `*`; a shell
# `*)` case arm is code).
COMMENT = {'.c': ('//', '/*', '*'), '.S': ('//', '/*', '*'), '.py': ('#',), '.sh': ('#',), '.lean': ('--', '/-')}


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
            if t.startswith(COMMENT[os.path.splitext(f)[1]]): continue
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
        harness(f'[harness] claims: {doc} has no claims table')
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
    return NEGATIVE if errs else 0


def opt(args, name):
    if name in args:
        i = args.index(name)
        return [x for x in args[i + 1].split(',') if x]
    return []


def matrix_check(files):
    want = ''.join(' '.join(r) + '\n' for r in rows())
    bad = 0
    for f in files:
        got = open(f).read()
        if got != want:
            gl, wl = got.splitlines(), want.splitlines()
            extra, miss = sorted(set(gl) - set(wl)), sorted(set(wl) - set(gl))
            print(f'FAIL: [claim matrix.three-way] {f} differs from the C11 matrix: {len(gl)} rows (want {len(wl)}); '
                  f'extra {extra[:3]}, missing {miss[:3]}' + ('' if extra or miss else ', the order differs'))
            bad = NEGATIVE
    return bad


def run(a):
    c = a[0]
    if c == 'rows':
        assert len(ROWS) == NROWS, len(ROWS)
        sys.stdout.write(''.join(' '.join(r) + '\n' for r in rows()))
        return 0
    if c == 'check': return matrix_check(a[1:])
    if c == 'join':
        b = (int(opt(a, '--reps')[0]), int(opt(a, '--race-m')[0])) if '--reps' in a and '--race-m' in a else None
        mu = opt(a, '--mutant')
        fa = opt(a, '--facts')
        return join(a[1], a[2], opt(a, '--compilers'), opt(a, '--allow-skip'), opt(a, '--cpus'), b, mu[0] if mu else None,
                    fa[0] if fa else None)
    if c == 'driver':
        row = a[7] if len(a) > 7 and a[7] != '-' else None
        return driver_main(a[1], a[2], a[3], int(a[4]), int(a[5]), a[6], row, list(zip(a[8::2], a[9::2])))
    if c == 'claims':
        rest = a[4:]
        srcs = rest[rest.index('--src') + 1:] if '--src' in rest else None
        return claims(a[1], a[2], a[3], rest[:rest.index('--src')] if srcs else rest, srcs)
    if c == 'litmus-decide':
        if len(a) < 6 or not a[4]: raise Bad('[claim decide.plan] the verdict needs the plan: without it the coverage cannot be checked')
        return decide(a[1], a[2], a[3], a[4], a[5])
    if c == 'litmus-fixture': return decide(a[1], a[2], a[3], a[4] if len(a) > 4 else None, None, True)
    if c == 'litmus-qualify': return qualify(a[1], a[2], a[3])
    if c == 'litmus-probe': return probe(a[1], a[2], a[3], a[4], a[5])
    if c == 'litmus-check': return litmus_check(a[1], a[2], a[3], a[4], a[5], a[6:])
    if c == 'litmus-choose': return choose(a[1], a[2], a[3])
    if c == 'litmus-cfg': print(cfg_of(a[1:])); return 0
    if c == 'litmus-knobs': print(knobs_of(a[1])); return 0
    if c == 'litmus-rules-h': sys.stdout.write(rules_h()); return 0
    if c == 'litmus-tests': print(' '.join(litmus_tests(a[1]))); return 0
    harness('[harness] ' + __doc__)


def main(a):
    if not a: harness('[harness] ' + __doc__)
    try:
        sys.exit(run(a))
    except Bad as e:
        print(f'FAIL: not evidence: {e}')  # [relay] every Bad names its claim
        sys.exit(NOT_EVIDENCE)


main(sys.argv[1:])
