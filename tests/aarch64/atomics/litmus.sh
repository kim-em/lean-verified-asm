#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 atomics litmus harness (milestone 20, step 20.20a; engine tests/aarch64/atomics/
# litmus.c, whose header gives the round protocol; kernels from tests/A64AtomicsGen.lean):
#   tests/aarch64/atomics/litmus.sh quick OUTDIR      the gated run (CI's arm job, the local gate)
#   tests/aarch64/atomics/litmus.sh long OUTDIR       the same at the long budget (hand-dispatched)
#   tests/aarch64/atomics/litmus.sh qualify OUTDIR    whether this QEMU may gate store buffering
#   tests/aarch64/atomics/litmus.sh decide ENV RESULTS PLAN   the gating decision on results
#   tests/aarch64/atomics/litmus.sh sweep|pace OUTDIR the probes that chose the defaults
# natively on arm64, or with `PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT"`
# (docs/AARCH64-TOOLCHAIN.md): `gcc` and `as` under their native names, every program run under
# `${LXA_EXEC:-}`, each bounded by `timeout`.
#
# quick and long: the 40 gated tests (docs/ASM-aarch64.md, "The atomics harness": mp.sl, mp.xf and
# mp.f, the message-passing tests, and sb.sc, sb.x and sb.f, the store-buffering ones, at the flag
# widths 1, 2, 4 and 8 on their paths, their kernels the matrix rows' blocks) and their mutants (one
# ordering weakened or one barrier dropped), in batches per family, width and CPU: each batch runs
# first the family's controls (MP: mp_plain, mp_wfence, mp_rfence; SB: sb_plain), then the tests and
# mutants, all at the same knobs (LITMUS_CFG, default the probes' choice below; SB without its
# reader delay) and budget (quick: LITMUS_N instances or LITMUS_T seconds per test, default 1000000
# and 1, or 100000 under QEMU; long: LITMUS_LONG_N and LITMUS_LONG_T, 20000000 and 30). Natively, on
# two CPUs (LITMUS_CPUS, default the first two of the affinity mask), every path must be available
# (AT_HWCAP, agreeing with /proc/cpuinfo), or its tests are recorded `skip no-lse`/`no-rcpc`, which
# LXA_A64_REQUIRE_CPU_FEATURES=atomics,lrcpc refuses. Under QEMU, MP runs on neoverse-n1, and SB on
# the models this QEMU version is qualified on (docs/ASM-aarch64.md's `Qualified QEMU (store
# buffering)` records, matched exactly on `--version`'s first line), or on neoverse-n1 if none; if
# the qualified models do not cover both LSE and LRCPC between them, SB runs on neoverse-n1 too,
# reporting only. The generated matrix must first pass the three-way matrix check. Before each
# width's batch, the engine's kernel probe (`litmus -check`) runs every test of the batch. Every
# batch run, the budget and each (family, model) are written to OUTDIR/plan.txt; then `decide`
# judges the results against it, writing
# OUTDIR/summary.md (appended to $GITHUB_STEP_SUMMARY by the CI step) and OUTDIR/ledger (each done
# carrying `n=<instances> control=<control>:<its relaxed count>`), which `matrix.py join litmus`
# must accept.
#
# decide ENV RESULTS PLAN (ENV `native` or `qemu:<version line>`; RESULTS the engine's LITMUS
# lines, each labelled with its CPU model or `native`): every count is taken from the histogram (the
# relaxed outcome is MP's 1,0 bin and SB's 0,0 bin), and each test's kind from the inventory (the
# hand-written tests' own; a generated test is forbidden, or a mutant, by matrix.py's list of the
# gated tests and paths), and the results are refused (exit 3) if a line does not parse, a
# histogram does not sum to n or disagrees with its relaxed count, n is not whole rounds of K, the
# batch stopped before its budget (stop=n below n instances, stop=t before t seconds) or had
# another budget than the plan's, a result's kind label differs from the inventory's or names no
# test, a (model, width, test) appears twice, a batch lacks one of its family's controls, the
# plan is missing (only decide.py's decide-fixture, the self-tests', may omit it), the
# results are not exactly the plan, or the plan and the results do not have exactly
# the (family, model) pairs decide derives from ENV and the records, as this script schedules
# them: natively `native` for both; under QEMU MP on neoverse-n1 and SB on the qualified models
# (or neoverse-n1), with neoverse-n1 added unless they cover LSE and LRCPC, each with its known
# features, and per pair every (model, width, test) the inventory requires there (the family's
# controls and every gated test on each path the model has, with its mutants, matrix.py's
# LITMUS_MUTANTS, at widths 1, 2, 4 and 8) must be in both: a mutant must have run, not observed. QEMU 10.2.1 is excluded before any record or model is looked up (matched on a version
# boundary, so that 10.2.10 is not): it never gates. A batch's family is sensitive if its first
# control (mp_plain, sb_plain) observed
# its relaxed outcome. A forbidden outcome in a gated test fails where that test gates: natively, MP
# if its batch is sensitive and SB always; under a qualified QEMU on a qualified model, SB only.
# Elsewhere it is reported. A mutant's observation counts only if its batch is sensitive and, for
# MP, the control of its side observed (a reader's dropped acquire needs mp_wfence, a writer's
# dropped release mp_rfence); mutants are reported, never gated.
#
# qualify (under QEMU): sb_plain and every SB test on each candidate model (cortex-a53, cortex-a72,
# cortex-a78ae) at the long budget; prints `QUALIFIES` with the record line to add (the candidates
# whose sb_plain observed in every one of its 4 batches, one per width) if the plan's models are
# the candidates (SB only), the results are evidence as for decide and include every SB result
# qualify derives itself (sb_plain and each gated SB test on every path the candidate has, at
# every width), every result ran at least the long budget (20000000 instances, 30 seconds), the
# kept candidates include an LSE and an LRCPC model, and no SB test showed a forbidden outcome,
# and `DOES NOT QUALIFY` otherwise; 10.2.1 never qualifies (the same predicate as decide's).
#
# Every diagnostic that can fail a run names its claim, `[claim ID]` (docs/ASM-aarch64.md, "The
# claims and their controls"). Every quick, long and qualify run first runs the negative
# controls, each recorded with its diagnostic and printed `control NAME: caught`: supplied
# results with a forbidden outcome must fail natively (SB, and sensitive MP), under the recorded
# 11.1.4 on a qualified model, and under 10.2.10 recorded on a model, and must pass, reported,
# under 10.2.1 (also with a conflicting 10.2.1 record for cortex-a72), under 11.1.4 on an
# unqualified model, and natively in an insensitive MP batch; results with an unparsed line, an
# inconsistent or short histogram, rounds that do not make n, a stop before the budget, a budget
# not the plan's, a missing MP control, a duplicate, a test outside the plan, a relabelled kind or
# an unknown test must be refused, each for its reason, and so must the public verdict without a
# plan; qualify must refuse synthetic evidence whose plan has only sb_plain, lacks a candidate, or
# whose results lack one SB test, drop a candidate whose sb_plain did not observe at one width,
# and reject a set without an LSE model, one with a forbidden outcome, one below the long budget,
# and 10.2.1 (while accepting the complete, clean set, and 10.2.10); the probes' checks must
# refuse an unparsed line, an inconsistent histogram, a kind label not the inventory's and a batch
# reporting other tests, fail a forbidden outcome in sb_sc labelled allowed, and refuse a verdict
# missing a sanity test at one width; the engine must refuse a round with a result record dropped
# or set to 0x100, a visiting order that is not a permutation, a worker expecting another CPU and
# a location left 1 by the reset, the kernel probe must refuse a tally (count()'s) with r0 and r1
# swapped, and the engine the kernels of mp.sl@baseline with the reader's 2-byte flag result 0x100
# or the writer publishing 0, and (the kernel probe) the reader recording its flag in the data's
# slot and its 2-byte flag load narrowed to a byte. After a quick or long run, decide must refuse
# the run's plan and results without the first SB model's batches, without its width-8
# sb.sc@baseline, and without that test's mutant, the litmus join must refuse its ledger with a
# record removed, repeated, without its evidence or without its control field, and `matrix.py
# claims` must find the claims table equal to the sources' ids and every control of litmus.sh
# caught by its own claim; the controls that run before the batches are checked so (`matrix.py
# claims ... pre-batch`: all of them, but those flagged `(after)`) before any batch runs, and so before qualify issues a record. Each quick,
# long and qualify run generates into a fresh OUTDIR/work (removed first), so nothing a previous
# run left is reused.
#
# sweep: the controls (mp_plain, mp_wfence, mp_rfence, sb_plain, at width 8) on CPUs 0 and 1,
# 5 times at the per-push budget, in each of 24 configurations (K 16, 256, 4096; order seq, shuf;
# stride 1, 31; warm-up none, rd). The chosen configuration is the one in which both mp_plain and
# mp_wfence observed the relaxed outcome in the most of the 5 repetitions (ties: the larger of
# their two total counts' smaller, then the most repetitions in which sb_plain observed). It
# then runs 5 times on every pair of the first LITMUS_MAX_CPUS (default 4) available CPUs, and
# once at each width 1, 2, 4 and 8 with the forbidden-outcome sanity tests mp_rel_acq and sb_sc.
# pace: the first hosted run (50666811256) chose K 4096, shuf, stride 31, warm rd, where
# mp_wfence observed in 5 of 5 on CPUs 0,1 but only 1-4 of 5 on the other pairs and 0 of 1 at
# widths 2, 4 and 8. Its histograms show why: about 99.99% of mp_wfence's instances end 0,0, the
# reader running through all K instances before the fenced writer reaches them. pace slows the
# reader (litmus -delay 0:d, d nops before each instance) at d = 0, 4, 16, 64 and 256, with
# mp_plain, mp_wfence and mp_rfence, 5 times each on CPUs 0,1 at the per-push budget, in the
# configuration of LITMUS_CFG (default the first run's choice); chooses the d in which both
# mp_plain and mp_wfence observed in the most repetitions (ties: the larger smaller total); then
# runs it 5 times on every CPU pair, and 5 times at each width with sb_plain and the sanity tests.
# The probes write OUTDIR/results.tsv, summary.md and chosen.txt (decide.py's probe-batch and
# probe-verdict), and fail if a sanity test (forbidden by the inventory, whatever its label)
# observed its forbidden outcome, or (exit 3) if a line does not parse, a batch's histogram does
# not sum to n or disagrees with its relaxed count, a kind label is not the inventory's, or the
# batch did not report exactly the tests it ran.
#
# Exit status: 0 on success, 1 on a gating failure (a forbidden outcome where it gates, a ledger
# that does not cover the 40 tests, a self-test that does not fail), 2 or 3 on a usage or
# harness failure.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
mode=${1:-}
usage() { echo "[harness] usage: $0 quick|long|qualify|sweep|pace OUTDIR, or $0 decide ENV RESULTS PLAN" >&2; exit 2; }
case "$mode" in quick|long|qualify|sweep|pace|decide) ;; *) usage ;; esac
# The defaults: the first hosted run's configuration (run 50666811256) with the pacing run's
# reader delay (run 50667283143); docs/ASM-aarch64.md records both.
DEFAULT_CFG=${LITMUS_CFG:-"-K 4096 -order shuf -stride 31 -warm rd -delay 0:256"}
# The reader delay is MP's: SB's two threads are symmetric, and run undelayed (a delayed thread
# would run after the other, as the MP reader ran before the fenced writer).
SB_CFG="${DEFAULT_CFG% -delay *} -delay 0:0"
records=$root/docs/ASM-aarch64.md

# The gating decision (see the header), a pure function of ENV, the records and RESULTS.
decide_py() {
  cat <<'PY'
import re, sys, collections
# decide.py decide ENV RECORDS RESULTS SUMMARY LEDGER PLAN
# decide.py decide-fixture ENV RECORDS RESULTS SUMMARY LEDGER [PLAN]   (the self-tests' synthetic results)
# decide.py qualify QLINE RESULTS PLAN
# decide.py probe-batch PHASE REP TEST... < LINES     (the probes: one batch's lines, as TSV rows)
# decide.py probe-verdict RESULTS SUMMARY MODE CHOSEN (the probes' summary and sanity verdict)
# Exit 0 (pass), 4 (NEGATIVE: a gating failure, no qualification, a forbidden sanity outcome),
# 3 (results that are not evidence: malformed, inconsistent, duplicated, missing a matched
# control, or not the plan). Any other status (Python's 1 for an exception) is a crash, never a
# verdict; and each verdict prints its line (`No gating failure.`, `QUALIFIES:`, `DOES NOT
# QUALIFY:`), which the callers require. Every diagnostic names its claim (docs/ASM-aarch64.md,
# "The claims and their controls").
NEGATIVE = 4
RX = re.compile(r'^LITMUS (\S+) w=(\d+) cfg=(\S+) cpus=(\S+) n=(\d+) rounds=(\d+) 00:(\d+) 01:(\d+) '
                r'10:(\d+) 11:(\d+) relaxed=(\d+) kind=(\S+) budget=n:(\d+),t:([0-9.]+) stop=([nt]) '
                r'elapsed=([0-9.]+) label=(\S+)$')
# QEMU versions never allowed to gate store buffering, whatever a record says: 10.2.1 shows
# forbidden sb.sc outcomes (litmus.sh qualify). A version line matches one if the version is
# followed by the end of the line or a character that does not continue it (not a digit, nor a
# dot and a digit): `10.2.1 (Debian ...)` and `10.2.1-1` match, `10.2.10` and `10.2.1.1` do not.
EXCLUDED = ['10.2.1']
def excluded(qline):
    return any(re.match(r'^qemu-aarch64 version ' + re.escape(v) + r'(?![0-9]|\.[0-9])', qline) for v in EXCLUDED)
# Each MP mutant's side: w (the writer's release or fence dropped) or r (the reader's acquire).
MP_SIDE = {'stlr-str': 'w', 'stlxr-stxr': 'w', 'swpl-swp': 'w', 'wdmb-drop': 'w',
           'ldar-ldr': 'r', 'ldapr-ldr': 'r', 'ldaxr-ldxr': 'r', 'ldadda-ldadd': 'r', 'rdmb-drop': 'r'}
CONTROLS = {'mp': ['mp_plain', 'mp_wfence', 'mp_rfence'], 'sb': ['sb_plain']}
# The hand-written tests' kinds (litmus.c); a generated test's comes from GATED (matrix.py's
# list of the gated tests and their paths): forbidden, or mutant for a known mutation.
HAND = {'mp_plain': 'allowed', 'mp_wfence': 'allowed', 'mp_rfence': 'allowed', 'sb_plain': 'allowed',
        'mp_rel_acq': 'forbidden', 'sb_sc': 'forbidden'}
# The models the runs may schedule under QEMU, and their features (LSE, LRCPC): the plan's
# measured features must agree.
FEATURES = {'cortex-a53': (False, False), 'cortex-a72': (False, False), 'cortex-a78ae': (True, True),
            'neoverse-n1': (True, True)}
# qualify's candidates, and the least budget its evidence may have (the long one).
CANDIDATES = ['cortex-a53', 'cortex-a72', 'cortex-a78ae']
QUALIFY_N, QUALIFY_T = 20000000, 30.0

def kind_of(t):
    """The kind the inventory gives test t, or None if it names no test."""
    if t in HAND: return HAND[t]
    name, sep, mut = t.partition('~')
    test, _, path = name.partition('@')
    if path not in GATED.get(test, []): return None
    if not sep: return 'forbidden'
    if mut in MUTANTS.get(name, []): return 'mutant'   # this test and path's own mutants only
    return None

def harness(msg):
    print(f'litmus decide: not evidence: {msg}')  # [relay] every caller's message is tagged
    sys.exit(3)

def read_plan(plan):
    """The plan's models {(fam, model): (lse, rcpc)}, tests {(model, w, test)} and budget (n, t)."""
    models, tests, budget = {}, set(), None
    for l in open(plan):
        x = l.split()
        if len(x) == 5 and x[0] == 'model': models[(x[1], x[2])] = (x[3] == '1', x[4] == '1')
        elif len(x) == 4 and x[0] == 'test': tests.add((x[1], x[2], x[3]))
        elif len(x) == 3 and x[0] == 'budget': budget = (int(x[1]), float(x[2]))
    if budget is None: harness(f'[claim decide.budget] the plan {plan} has no budget')
    return models, tests, budget

def parse(results, plan):
    """The batches {(fam, w, cfg, cpus, label): {test: (n, relaxed, kind, budget)}}, every count
    from the histogram (relaxed: MP 1,0; SB 0,0), checked against the engine's totals, and
    whole rounds and a stop at a budget accounted for."""
    batches = collections.OrderedDict()
    seen = set()
    pbudget = read_plan(plan)[2] if plan else None
    for l in open(results):
        l = l.strip()
        if not l.startswith('LITMUS '): continue
        m = RX.match(l)
        if not m: harness(f'[claim decide.parse] unparsed line: {l}')
        t, w, cfg, cpus, label = m.group(1), m.group(2), m.group(3), m.group(4), m.group(17)
        n, rounds = int(m.group(5)), int(m.group(6)); bins = [int(m.group(i)) for i in range(7, 11)]
        kind = m.group(12)
        bn, bt, stop, el = int(m.group(13)), float(m.group(14)), m.group(15), float(m.group(16))
        want = kind_of(t)
        if want is None: harness(f'[claim decide.kind] {t}: no such test in the inventory')
        if kind != want: harness(f'[claim decide.kind] {t} w={w} on {label}: labelled kind={kind}, but the inventory says {want}')
        fam = 'mp' if t.startswith('mp') else 'sb'
        relaxed = bins[2] if fam == 'mp' else bins[0]
        if n <= 0 or sum(bins) != n: harness(f'[claim decide.histogram] {t} w={w} on {label}: the histogram sums to {sum(bins)}, not n={n}')
        if int(m.group(11)) != relaxed: harness(f'[claim decide.histogram] {t} w={w} on {label}: relaxed={m.group(11)}, but the histogram has {relaxed}')
        k = re.search(r'(?:^|,)K=(\d+)(?:,|$)', cfg)
        if not k or rounds < 1 or n != rounds * int(k.group(1)):
            harness(f'[claim decide.budget] {t} w={w} on {label}: n={n} is not {rounds} whole rounds of {cfg}')
        if stop == 'n' and n < bn or stop == 't' and el < bt:
            harness(f'[claim decide.budget] {t} w={w} on {label}: stop={stop} at n={n}, {el}s, before its budget n:{bn},t:{bt:g}')
        if pbudget and (bn, bt) != pbudget:
            harness(f'[claim decide.budget] {t} w={w} on {label}: budget n:{bn},t:{bt:g}, not the plan\'s n:{pbudget[0]},t:{pbudget[1]:g}')
        key = (label, w, t)
        if key in seen: harness(f'[claim decide.unique] {t} w={w} on {label}: two records')
        seen.add(key)
        batches.setdefault((fam, w, cfg, cpus, label), {})[t] = (n, relaxed, kind, (bn, bt))
    for (fam, w, cfg, cpus, label), rs in batches.items():
        for c in CONTROLS[fam]:
            if c not in rs: harness(f'[claim decide.controls] the {fam.upper()} batch w={w} on {label} has no {c} pre-pass')
    if plan:
        want = read_plan(plan)[1]
        if want != seen:
            miss, extra = sorted(want - seen), sorted(seen - want)
            harness(f'[claim decide.plan] the results are not the plan: missing {miss[:3]}, unplanned {extra[:3]}')
    return batches

def required_tests(fam, lse, rcpc, mutants=True):
    """A batch's tests the inventory requires on a model with these features: its family's
    controls and every gated test of the family on each path the model has, with (MUTANTS) each
    one's mutants (matrix.py's LITMUS_MUTANTS): they must have run, not observed."""
    gated = [f'{x}@{p}' for x, ps in GATED.items() if x.startswith(fam) for p in ps
             if (p != 'lse' or lse) and (p != 'rcpc' or rcpc)]
    return CONTROLS[fam] + gated + ([f'{g}~{mu}' for g in gated for mu in MUTANTS.get(g, [])] if mutants else [])

def roster(env, qual, plan, batches):
    """The (family, model) pairs a run must have, derived from ENV and the records (as litmus.sh
    schedules them), against the plan's and the results'; and per pair, every (model, width,
    test) the inventory requires there (required_tests, with the model's known features, or
    natively the plan's measured ones): the plan's and the results' tests are exactly those."""
    if env == 'native': want = {('mp', 'native'), ('sb', 'native')}
    else:
        qline = env[len('qemu:'):]
        sb = qual.get(qline) or ['neoverse-n1']
        for x in sb:
            if x not in FEATURES: harness(f'[claim decide.roster] no known features for the model {x}')
        if not (any(FEATURES[x][0] for x in sb) and any(FEATURES[x][1] for x in sb)) and 'neoverse-n1' not in sb:
            sb = sb + ['neoverse-n1']
        want = {('mp', 'neoverse-n1')} | {('sb', x) for x in sb}
    models = read_plan(plan)[0]
    got = {(fam, label) for (fam, w, cfg, cpus, label) in batches}
    for (fam, x), f in models.items():
        if x in FEATURES and f != FEATURES[x]: harness(f'[claim decide.roster] the plan measured {x} as LSE, LRCPC {f}, not {FEATURES[x]}')
    if set(models) != want or got != want:
        harness(f'[claim decide.roster] the run must have {sorted(want)}; the plan has {sorted(models)}, the results {sorted(got)}')
    ptests = read_plan(plan)[1]
    seen = {(label, w, t) for (fam, w, cfg, cpus, label), rs in batches.items() for t in rs}
    req = set()
    for fam, x in sorted(want):
        lse, rcpc = FEATURES[x] if x in FEATURES else models[(fam, x)]
        req |= {(x, w, t) for w in ('1', '2', '4', '8') for t in required_tests(fam, lse, rcpc)}
    # Exactly the derived roster: nothing missing, nothing extra.
    for what, got_ in (('plan', ptests), ('results', seen)):
        if got_ != req:
            miss, extra = sorted(req - got_), sorted(got_ - req)
            harness(f'[claim decide.roster] the {what}: not the roster (the families, widths and the models\' paths): '
                    f'missing {miss[:3]}, extra {extra[:3]}')

def qualify(qline, results, plan):
    b = parse(results, plan)
    models = read_plan(plan)[0]
    if set(models) != {('sb', c) for c in CANDIDATES}:
        harness(f'[claim qualify.roster] the plan\'s models are not the candidates {CANDIDATES} (SB only)')
    # The required SB results, derived here: per candidate and width, sb_plain and every gated
    # SB test on each path the candidate has.
    seen = {(label, w, t) for (fam, w, cfg, cpus, label), rs in b.items() for t in rs}
    req = {(c, w, t) for c in CANDIDATES for w in ('1', '2', '4', '8') for t in required_tests('sb', *FEATURES[c])}
    if seen != req:
        miss, extra = sorted(req - seen), sorted(seen - req)
        harness(f'[claim qualify.required] the results are not the candidates\' SB roster: missing {miss[:3]}, extra {extra[:3]}')
    obs, runs, bad, short = collections.Counter(), collections.Counter(), [], []
    for (fam, w, cfg, cpus, label), rs in b.items():
        n, r, k, (bn, bt) = rs['sb_plain']
        runs[label] += 1; obs[label] += r > 0
        for t, (n, r, k, (bn, bt)) in rs.items():
            if k == 'forbidden' and r: bad.append(f'{t} w={w} on {label}: forbidden outcome {r} times in {n}')
            if bn < QUALIFY_N or bt < QUALIFY_T: short.append(f'{t} w={w} on {label}: budget n:{bn},t:{bt:g}')
    keep = [c for c in CANDIDATES if runs[c] == 4 and obs[c] == runs[c]]
    for c in CANDIDATES:
        print(f'{c}: sb_plain observed in {obs[c]} of {runs[c]} batches' +
              ('' if c in keep else f': [claim qualify.sb-plain] dropped (it must observe at every width)'))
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
        print('DOES NOT QUALIFY: ' + '; '.join(why)); sys.exit(NEGATIVE)  # [relay] each reason is tagged
    print(f'QUALIFIES: Qualified QEMU (store buffering): "{qline}": {" ".join(keep)}')

def decide(env, records, results, summary, ledger, plan):
    qual = {}
    for l in open(records):
        m = re.match(r'^Qualified QEMU \(store buffering\): "(.*)": (.*)$', l.strip())
        if m: qual[m.group(1)] = m.group(2).split()
    native = env == 'native'
    qline = env[len('qemu:'):] if env.startswith('qemu:') else None
    if not native and qline is None: sys.exit(f'litmus decide: [harness] bad ENV {env}')
    # The exclusion comes before any record or model is looked up.
    ex = qline is not None and excluded(qline)
    if qline is not None:
        print(f'[claim decide.excluded] QEMU "{qline}" is {"" if ex else "not "}excluded (EXCLUDED: {", ".join(EXCLUDED)})')
    batches = parse(results, plan)
    if plan: roster(env, qual, plan, batches)
    S, L, fails = [], [], []
    fam_stats = {f: {'batches': 0, 'sensitive': 0, 'tests': 0, 'forbidden': 0, 'gated': 0, 'ctl': collections.Counter(),
                     'n': collections.Counter(), 'reasons': set(), 'mut': [0, 0, 0]} for f in ('mp', 'sb')}
    for (fam, w, cfg, cpus, label), rs in batches.items():
        ctl = {t: (n, r) for t, (n, r, k, _) in rs.items() if t in CONTROLS[fam]}
        first = CONTROLS[fam][0]
        sens = ctl[first][1] > 0
        fs = fam_stats[fam]
        fs['batches'] += 1; fs['sensitive'] += sens
        for c, (n, r) in ctl.items(): fs['ctl'][c] += r; fs['n'][c] += n
        if fam == 'mp':
            gates, why = (sens, 'insensitive on this runner') if native else (False, 'functional under QEMU')
        elif native:
            gates, why = True, ''
        elif ex:
            gates, why = False, f'not gated: [claim decide.excluded] QEMU "{qline}" is excluded'
        elif qline not in qual:
            gates, why = False, f'not gated: QEMU "{qline}" is not qualified'
        elif label not in qual[qline]:
            gates, why = False, f'not gated: model {label} is not qualified for "{qline}"'
        else:
            gates, why = True, ''
        if why: fs['reasons'].add(why)
        for t, (n, r, k, _) in rs.items():
            if k not in ('forbidden', 'mutant'): continue
            name, _, mut = t.partition('~')
            test, _, path = name.partition('@')
            if k == 'forbidden':
                fs['tests'] += 1; fs['gated'] += gates; fs['forbidden'] += r
                case = f'RUN litmus {test}@{w}@{path} {label}'
                if r and gates:
                    fails.append(f'[claim decide.gates] {t} w={w} on {label}: the forbidden outcome {r} times in {n}')
                    L.append(f'{case} fail [claim decide.gates] forbidden outcome {r} times in {n}')
                else:
                    if r: S.append(f'- [claim decide.reports] {t} w={w} on {label}: the forbidden outcome {r} times in {n}, reported ({why})')
                    L.append(f'{case} done n={n} control={first}:{ctl[first][1]}')
            else:
                side = MP_SIDE.get(mut) if fam == 'mp' else 'b'
                if side is None: harness(f'[harness] {t}: no side for the MP mutant {mut}')
                need = {'w': 'mp_rfence', 'r': 'mp_wfence'}.get(side)
                if not sens: st = 'not counted (family insensitive)'
                elif need and ctl[need][1] == 0: st = f'not counted ({need} not observed)'
                else: st = 'detected' if r else 'not detected'
                fs['mut'][0] += 1; fs['mut'][1] += not st.startswith('not counted'); fs['mut'][2] += st == 'detected'
                S.append(f'- mutant {t} w={w} on {label}: relaxed {r} in {n}: {st}')
    def share(f, c):
        n = fam_stats[f]['n'][c]
        return f'{c} {fam_stats[f]["ctl"][c]:,}/{n / 1e6:.1f}M' if n else f'{c} not run'
    out = ['## AArch64 atomics litmus', '', f'Environment: {"native" if native else qline}', '']
    for f, ctls in CONTROLS.items():
        fs = fam_stats[f]
        if not fs['batches']: continue
        c = ', '.join(share(f, x) for x in ctls)
        head = f.upper()
        runs = f'{fs["tests"]} test runs, {fs["gated"]} gated, forbidden {fs["forbidden"]}'
        obs = f'{ctls[0]} observed in {fs["sensitive"]} of {fs["batches"]} batches'
        if f == 'mp' and native and fs['sensitive'] == 0:
            out.append(f'{head}: insensitive on this runner ({c}); MP tests informational; {runs}')
        elif fs['gated'] == 0:
            out.append(f'{head}: {"; ".join(sorted(fs["reasons"]))} ({obs}; {c}); {runs}')
        else:
            word = 'sensitive' if f == 'mp' else 'gated'
            out.append(f'{head}: {word} ({obs}; {c}); {runs}')
        m = fs['mut']
        out.append(f'{head} mutants: {m[0]} run, {m[1]} counted, {m[2]} detected (reported, never gated)')
    out += [''] + ([f'FAIL: {x}' for x in fails] or ['No gating failure.']) + [''] + S  # [relay] fails are tagged
    open(summary, 'w').write('\n'.join(out) + '\n')
    open(ledger, 'w').write(''.join(x + '\n' for x in L))
    print('\n'.join(out))
    sys.exit(NEGATIVE if fails else 0)

PRX = re.compile(r'^LITMUS (\S+) w=(\d+) cfg=(\S+) cpus=(\S+) n=(\d+) rounds=(\d+) 00:(\d+) 01:(\d+) 10:(\d+) '
                 r'11:(\d+) relaxed=(\d+) kind=(\S+) ')

def probe_batch(phase, rep, want):
    """One probe batch's LITMUS lines (stdin) as TSV rows: each parsed, its histogram consistent
    and its kind the inventory's, and exactly the tests WANT, in order."""
    seen = []
    for l in sys.stdin:
        m = PRX.match(l)
        if not m: sys.exit('litmus: [claim probe.parse] unparsed line: ' + l.strip())
        g = m.groups(); test, n, bins = g[0], int(g[4]), [int(x) for x in g[6:10]]
        if sum(bins) != n or n == 0 or int(g[10]) != (bins[2] if test.startswith('mp') else bins[0]):
            sys.exit('litmus: [claim probe.histogram] inconsistent histogram: ' + l.strip())
        if HAND.get(test) != g[11]: sys.exit(f'litmus: [claim probe.kind] {test}: kind={g[11]}, but the inventory says {HAND.get(test)}')
        seen.append(test)
        print('\t'.join([phase, rep] + list(g)))
    if seen != want: sys.exit(f'litmus: [claim probe.batch] the batch reported {seen}, not {want}')

def probe_verdict(results, summary, mode, chosen):
    """The probes' summary, and the sanity verdict: a forbidden outcome in a sanity test (the
    inventory's forbidden tests: mp_rel_acq, sb_sc) fails. The verdict needs its evidence: every
    sanity test at exactly the widths 1, 2, 4 and 8 (refused with status 3 otherwise)."""
    rows = [l.rstrip('\n').split('\t') for l in open(results)][1:]
    have = {(r[2], r[3]) for r in rows if HAND.get(r[2]) == 'forbidden'}
    want = {(t, w) for t, k in HAND.items() if k == 'forbidden' for w in ('1', '2', '4', '8')}
    if have != want:
        print(f'litmus: [claim probe.coverage] the sanity results are not every sanity test at every width: '
              f'missing {sorted(want - have)[:3]}, extra {sorted(have - want)[:3]}'); sys.exit(3)
    out = open(summary, 'w')
    w = lambda s='': out.write(s + '\n')
    w(f'## AArch64 atomics litmus: {mode}')
    w(); w(f'Chosen configuration: `{chosen}`'); w()
    agg = collections.OrderedDict()
    for r in rows:
        key = (r[0], r[4], r[5], r[3])
        d = agg.setdefault(key, collections.OrderedDict())
        t = d.setdefault(r[2], [0, 0, 0, collections.Counter()])  # reps observed, reps, relaxed, histogram
        t[0] += int(r[12]) > 0; t[1] += 1; t[2] += int(r[12])
        for o, v in zip(('00', '01', '10', '11'), r[8:12]): t[3][o] += int(v)
    tests = ['mp_plain', 'mp_wfence', 'mp_rfence', 'sb_plain', 'mp_rel_acq', 'sb_sc']
    w('| phase | configuration | CPUs | width | ' + ' | '.join(tests) + ' |')
    w('|---|---|---|---|' + '---|' * len(tests))
    for (ph, cfg, cpus, wd), d in agg.items():
        def cell(x):
            n = sum(x[3].values()) or 1
            return f'{x[0]}/{x[1]} ({x[2]}; 00 {100 * x[3]["00"] / n:.1f}%, 11 {100 * x[3]["11"] / n:.1f}%)'
        cells = [cell(d[t]) if t in d else '' for t in tests]
        w(f'| {ph} | {cfg} | {cpus} | {wd} | ' + ' | '.join(cells) + ' |')
    w(); w('Each cell: repetitions that observed the relaxed (for mp_rel_acq and sb_sc, the forbidden) outcome, of those run, and (the total count; the shares of outcomes 0,0 and 1,1).')
    bad = [r for r in rows if HAND.get(r[2]) == 'forbidden' and int(r[12]) > 0]
    w(); w('Forbidden outcomes in the sanity tests: ' + (', '.join(f'[claim probe.sanity] {r[2]} {r[4]} cpus {r[5]} w {r[3]}: {r[12]}' for r in bad) if bad else 'none'))
    out.close()
    print(open(summary).read())
    sys.exit(NEGATIVE if bad else 0)

def main(a):
    # decide: the verdict, which needs the plan (its roster and coverage); decide-fixture: the
    # same on the self-tests' synthetic results, whose plan is optional.
    if a[0] == 'decide':
        if len(a) < 7: harness('[claim decide.plan] decide needs the plan: without it the coverage cannot be checked')
        decide(a[1], a[2], a[3], a[4], a[5], a[6])
    elif a[0] == 'decide-fixture': decide(a[1], a[2], a[3], a[4], a[5], a[6] if len(a) > 6 else None)
    elif a[0] == 'qualify': qualify(a[1], a[2], a[3])
    elif a[0] == 'probe-batch': probe_batch(a[1], a[2], a[3:])
    elif a[0] == 'probe-verdict': probe_verdict(a[1], a[2], a[3], a[4])
    else: sys.exit('decide.py: [harness] decide|qualify|probe-batch|probe-verdict ...')
PY
  # The gated tests and their paths, from matrix.py (not from the results or the plan).
  echo "GATED = dict($(python3 -I "$here/matrix.py" litmus-gated))"
  echo "MUTANTS = $(python3 -I "$here/matrix.py" litmus-mutants)"
  echo "main(sys.argv[1:])"
}

if [ "$mode" = decide ]; then
  [ $# -eq 3 ] || [ $# -eq 4 ] || usage
  d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
  decide_py > "$d/decide.py"
  st=0; python3 -I "$d/decide.py" decide "$2" "$records" "$3" /dev/null /dev/null ${4:+"$4"} || st=$?  # [relay] no plan: decide refuses
  [ $st -ne 4 ] || exit 1  # [relay] a gating failure, its diagnostic printed
  exit $st
fi

out=${2:-}
[ -n "$out" ] || usage
mkdir -p "$out"; out=$(cd "$out" && pwd)
summary=$out/summary.md
read -r -a exec_prefix <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "litmus: [harness] on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)" >&2
  exit 2  # [harness]
fi
qemu=""
if [ ${#exec_prefix[@]} -gt 0 ] && [ "$(basename "${exec_prefix[0]}")" = qemu-aarch64 ]; then qemu=${exec_prefix[0]}; fi
N=${LITMUS_N:-1000000}; T=${LITMUS_T:-1}
[ -n "$qemu" ] && [ "$mode" = quick ] && N=${LITMUS_N:-100000}
LN=${LITMUS_LONG_N:-20000000}; LT=${LITMUS_LONG_T:-30}
. "$here/lib.sh"
# tagged FILE: FILE's first tagged lines (a diagnostic names its claim), on one line.
tagged() { grep -F '[claim' "$1" | head -4 | tr '\n' ' '; }
# st_line TEST KIND RELAXED LABEL [ROUNDS [STOP]]: one synthetic LITMUS line (MP relaxed 1,0; SB
# 0,0): K 8, ROUNDS rounds (default 125: n = 1000), budget n:1000,t:1, stopped on STOP (n).
st_line() {
  local t=$1 k=$2 r=$3 lab=$4 rounds=${5:-125} stop=${6:-n} o
  if [[ $t == mp* ]]; then o="00:0 01:0 10:$r 11:$((1000 - r))"; else o="00:$r 01:$((1000 - r)) 10:0 11:0"; fi
  echo "LITMUS $t w=8 cfg=K=8 cpus=0,1 n=1000 rounds=$rounds $o relaxed=$r kind=$k budget=n:1000,t:1 stop=$stop elapsed=0.010 label=$lab"
}

if [ "$mode" = quick ] || [ "$mode" = long ] || [ "$mode" = qualify ]; then
  # A fresh work directory: nothing a previous run generated or built can stand in for this run's.
  work=$out/work; rm -rf "$work"; mkdir -p "$work"
  decide_py > "$work/decide.py"
  # The negative controls (docs/ASM-aarch64.md, "The claims and their controls"), each recorded
  # with its diagnostic for the claims check at the end, which requires the claim's id in it.
  : > "$work/controls"
  control() { # NAME caught|missed DIAGNOSTIC
    printf '%s %s %s\n' "$1" "$2" "$(tr '\n' ' ' <<< "${3:-}")" >> "$work/controls"
    if [ "$2" = caught ]; then echo "litmus: control $1: caught (${3:-})" | cut -c1-220
    else echo "litmus: control $1: NOT CAUGHT (${3:-})" | cut -c1-260; ctl_fail=1; fi
  }
  ctl_fail=0
  # decide's controls: supplied results, each with a forbidden outcome, must fail where they
  # gate and pass, reported, where they do not; results that are not evidence (unparsed, an
  # inconsistent histogram, rounds or a stop that do not account for n, a budget not the plan's,
  # a missing control, a duplicate, not the plan, a kind the inventory does not give) must be
  # refused.
  selftest() { # NAME WANT(fail|pass|refuse) ENV RECORDS PLAN LINES...
    local name=$1 want=$2 env=$3 rec=$4 plan=$5 f=$work/selftest-$1.txt st=0 d; shift 5
    printf '%s\n' "$@" > "$f"
    python3 -I "$work/decide.py" decide-fixture "$env" "$rec" "$f" /dev/null /dev/null ${plan:+"$plan"} > "$f.out" || st=$?
    d="exit $st: $(tagged "$f.out")"
    if { [ "$want" = fail ] && [ $st -eq 4 ]; } || { [ "$want" = refuse ] && [ $st -eq 3 ]; } ||
       { [ "$want" = pass ] && [ $st -eq 0 ] && grep -q 'forbidden outcome 1 times' "$f.out"; }; then
      control "decide-$name" caught "$d"
    else control "decide-$name" missed "want $want; $d"; fi
  }
  q11="qemu-aarch64 version 11.1.4"
  q10="qemu-aarch64 version 10.2.1 (Debian 1:10.2.1+ds-1ubuntu3.4)"
  q1010="qemu-aarch64 version 10.2.10"
  grep -qx "Qualified QEMU (store buffering): \"$q11\": .*cortex-a53.*" "$records" ||
    { echo "litmus: [harness] $records records no qualified \"$q11\" with cortex-a53"; exit 1; }
  # A record that (wrongly) qualifies 10.2.1 on cortex-a72: the exclusion must still hold. And
  # one that qualifies 10.2.10 on cortex-a53: 10.2.10 is not 10.2.1, so it gates.
  { cat "$records"; echo "Qualified QEMU (store buffering): \"$q10\": cortex-a72"; } > "$work/records-conflict.txt"
  { cat "$records"; echo "Qualified QEMU (store buffering): \"$q1010\": cortex-a53"; } > "$work/records-1010.txt"
  R=$records
  sb=("$(st_line sb_plain allowed 5 LABELX)" "$(st_line sb.sc@baseline forbidden 1 LABELX)")
  mpc() { echo "$(st_line mp_plain allowed "$1" native)"; echo "$(st_line mp_wfence allowed 0 native)"; echo "$(st_line mp_rfence allowed 0 native)"; }
  selftest sb-native fail native "$R" "" "${sb[@]//LABELX/native}"
  selftest sb-qemu-qualified fail "qemu:$q11" "$R" "" "${sb[@]//LABELX/cortex-a53}"
  selftest sb-qemu-10 pass "qemu:$q10" "$R" "" "${sb[@]//LABELX/cortex-a53}"
  selftest sb-qemu-10-conflicting-record pass "qemu:$q10" "$work/records-conflict.txt" "" "${sb[@]//LABELX/cortex-a72}"
  selftest sb-qemu-10-2-10 fail "qemu:$q1010" "$work/records-1010.txt" "" "${sb[@]//LABELX/cortex-a53}"
  selftest sb-qemu-unqualified-model pass "qemu:$q11" "$R" "" "${sb[@]//LABELX/neoverse-n1}"
  mapfile -t mp0 < <(mpc 0); mapfile -t mp3 < <(mpc 3)
  selftest mp-insensitive pass native "$R" "" "${mp0[@]}" "$(st_line mp.sl@baseline forbidden 1 native)"
  selftest mp-sensitive fail native "$R" "" "${mp3[@]}" "$(st_line mp.sl@baseline forbidden 1 native)"
  selftest unparsed refuse native "$R" "" "$(st_line sb_plain allowed 5 native) extra"
  selftest histogram-inconsistent refuse native "$R" "" "$(st_line sb_plain allowed 5 native)" \
    "$(st_line sb.sc@baseline forbidden 1 native | sed 's/relaxed=1/relaxed=0/')"
  selftest histogram-short refuse native "$R" "" "$(st_line sb_plain allowed 5 native)" \
    "$(st_line sb.sc@baseline forbidden 0 native | sed 's/01:1000/01:900/')"
  selftest rounds refuse native "$R" "" "$(st_line sb_plain allowed 5 native 124)"
  selftest stop-early refuse native "$R" "" "$(st_line sb_plain allowed 5 native 125 t)"
  selftest mp-control-missing refuse native "$R" "" "${mp3[0]}" "${mp3[2]}" "$(st_line mp.sl@baseline forbidden 0 native)"
  selftest duplicate refuse native "$R" "" "${sb[@]//LABELX/native}" "${sb[1]//LABELX/native}"
  printf 'budget 1000 1\ntest native 8 sb_plain\ntest native 8 sb.sc@baseline\ntest native 8 sb.x@baseline\n' > "$work/plan-selftest"
  selftest not-the-plan refuse native "$R" "$work/plan-selftest" "${sb[@]//LABELX/native}"
  printf 'budget 2000 1\ntest native 8 sb_plain\ntest native 8 sb.sc@baseline\n' > "$work/plan-budget"
  selftest budget-plan refuse native "$R" "$work/plan-budget" "${sb[@]//LABELX/native}"
  # A forbidden sb.sc outcome relabelled allowed, and a test the inventory does not have.
  selftest kind-relabelled refuse native "$R" "" "$(st_line sb_plain allowed 5 native)" "$(st_line sb.sc@baseline allowed 1 native)"
  selftest kind-unknown refuse native "$R" "" "$(st_line sb_plain allowed 5 native)" "$(st_line sb.zz@baseline forbidden 1 native)"
  # A mutant name of the family, but not one of this test and path's (mp.f@baseline has no
  # stlxr-stxr mutant).
  selftest extra-mutant refuse native "$R" "" "${mp3[@]}" "$(st_line 'mp.f@baseline~stlxr-stxr' mutant 0 native)"
  # The public verdict without a plan: refused (only the fixtures above may omit it).
  printf '%s\n' "${sb[@]//LABELX/native}" > "$work/noplan.txt"
  st=0; "$here/litmus.sh" decide native "$work/noplan.txt" > "$work/noplan.out" 2>&1 || st=$?
  if [ $st -eq 3 ]; then control decide-noplan caught "exit $st: $(tagged "$work/noplan.out")"; else control decide-noplan missed "exit $st"; fi

  # qualify's controls, on synthetic results for the three candidates (qgen.py: PLAN RESULTS
  # GATED [plain-only] [drop TEST] [zero MODEL] [zero-width MODEL W] [forbid TEST]
  # [drop-model MODEL] [budget N] [extra]: extra adds sb_plain at width 16 on cortex-a53).
  cat > "$work/qgen.py" <<'PY'
import sys
GATED, MUTANTS = dict(eval(sys.argv[3])), eval(sys.argv[4])
plan, res, opts = open(sys.argv[1], 'w'), open(sys.argv[2], 'w'), sys.argv[5:]
arg = lambda k, i=1: opts[opts.index(k) + i] if k in opts else None
C = {'cortex-a53': (0, 0), 'cortex-a72': (0, 0), 'cortex-a78ae': (1, 1)}
bn = int(arg('budget') or 20000000)
plan.write(f'budget {bn} 30\n')
for c, (l, r) in C.items():
    if arg('drop-model') == c: continue
    plan.write(f'model sb {c} {l} {r}\n')
    ts = [f'{x}@{p}' for x, ps in GATED.items() if x.startswith('sb') for p in ps
          if (p != 'lse' or l) and (p != 'rcpc' or r)]
    ts += [f'{g}~{mu}' for g in ts for mu in MUTANTS.get(g, [])]
    if 'plain-only' in opts: ts = []
    for w in (1, 2, 4, 8) + ((16,) if 'extra' in opts and c == 'cortex-a53' else ()):
        for t in ['sb_plain'] + (ts if w != 16 else []):
            plan.write(f'test {c} {w} {t}\n')
            if arg('drop') == t and c == 'cortex-a78ae' and w == 8: continue
            r0 = 5 if t == 'sb_plain' and arg('zero') != c and not (arg('zero-width') == c and arg('zero-width', 2) == str(w)) else 0
            if arg('forbid') == t: r0 = 1
            k = 'allowed' if t == 'sb_plain' else 'mutant' if '~' in t else 'forbidden'
            res.write(f'LITMUS {t} w={w} cfg=K=8 cpus=0,1 n=1000 rounds=125 00:{r0} 01:{1000 - r0} 10:0 11:0 '
                      f'relaxed={r0} kind={k} budget=n:{bn},t:30 stop=t elapsed=30.500 label={c}\n')
PY
  gated=$(python3 -I "$here/matrix.py" litmus-gated); mutants=$(python3 -I "$here/matrix.py" litmus-mutants)
  qtest() { # NAME WANT-EXIT GREP QLINE QGEN-OPTS...
    local name=$1 want=$2 pat=$3 ql=$4 d=$work/q-$1 st=0; shift 4
    mkdir -p "$d"
    python3 -I "$work/qgen.py" "$d/plan" "$d/results" "$gated" "$mutants" "$@"
    python3 -I "$work/decide.py" qualify "$ql" "$d/results" "$d/plan" > "$d/out" || st=$?
    if [ $st -eq "$want" ] && grep -q -- "$pat" "$d/out"; then
      if [ "$name" = clean ]; then echo "litmus: qualify accepts complete, clean evidence"
      else control "qualify-$name" caught "exit $st: $(tagged "$d/out")"; fi
    elif [ "$name" = clean ]; then echo "litmus: FAIL: [harness] qualify rejects complete, clean evidence: $(tail -1 "$d/out")"; ctl_fail=1
    else control "qualify-$name" missed "exit $st, want $want: $(tail -1 "$d/out")"; fi
  }
  qtest clean 0 QUALIFIES "$q11"
  qtest plan-short 3 'SB roster: missing' "$q11" plain-only
  qtest plan-extra 3 "SB roster: missing \[\], extra \[('cortex-a53', '16', 'sb_plain')" "$q11" extra
  qtest results-short 3 'not the plan' "$q11" drop sb.x@lse
  qtest roster 3 'not the candidates' "$q11" drop-model cortex-a72
  qtest no-lse-model 4 'no kept model has LSE' "$q11" zero cortex-a78ae
  qtest sb-plain-width 0 'cortex-a53: sb_plain observed in 3 of 4 batches: .claim qualify.sb-plain. dropped' "$q11" zero-width cortex-a53 4
  qtest forbidden 4 'a forbidden outcome' "$q11" forbid sb.f@baseline
  qtest budget 4 'below the long budget' "$q11" budget 1000000
  qtest excluded 4 'is excluded' "$q10"
  qtest 10-2-10 0 '"qemu-aarch64 version 10.2.10" is not excluded' "$q1010"

  # The probes' checks (sweep, pace), on synthetic batches: a line that does not parse, an
  # inconsistent histogram, a kind the inventory does not give, a batch reporting other tests
  # than it ran, and a forbidden outcome in a sanity test (labelled allowed: the inventory's
  # kind counts).
  ptest() { # NAME WANT-TESTS LINES...
    local name=$1 want=$2 st=0; shift 2
    # shellcheck disable=SC2086
    printf '%s\n' "$@" | python3 -I "$work/decide.py" probe-batch p 1 $want > /dev/null 2> "$work/p-$name.err" || st=$?
    if [ $st -ne 0 ] && [ -n "$(tagged "$work/p-$name.err")" ]; then control "probe-$name" caught "$(tagged "$work/p-$name.err")"
    else control "probe-$name" missed "exit $st"; fi
  }
  ptest unparsed mp_plain "LITMUS mp_plain w=8"
  ptest histogram mp_plain "$(st_line mp_plain allowed 3 p | sed 's/relaxed=3/relaxed=4/')"
  ptest kind mp_rel_acq "$(st_line mp_rel_acq allowed 0 p)"
  ptest batch "mp_plain mp_wfence" "$(st_line mp_plain allowed 3 p)"
  # The sanity verdict on both sanity tests at every width, sb_sc's width 8 with a forbidden
  # outcome labelled allowed; and the same without mp_rel_acq's width 1 (no verdict without it).
  printf 'phase\trep\ttest\twidth\tcfg\tcpus\tn\trounds\t00\t01\t10\t11\trelaxed\tkind\n' > "$work/p-sanity.tsv"
  for w in 1 2 4 8; do
    r=0; [ $w = 8 ] && r=3
    { st_line mp_rel_acq forbidden 0 p; st_line sb_sc forbidden $r p; } | sed "s/ w=8 / w=$w /" |
      python3 -I "$work/decide.py" probe-batch p3 1 mp_rel_acq sb_sc | sed 's/\tforbidden$/\tallowed/' >> "$work/p-sanity.tsv"
  done
  st=0; python3 -I "$work/decide.py" probe-verdict "$work/p-sanity.tsv" "$work/p-sanity.out.md" sweep - > "$work/p-sanity.out" || st=$?
  if [ $st -eq 4 ]; then control probe-sanity caught "$(tagged "$work/p-sanity.out")"; else control probe-sanity missed "exit $st"; fi
  awk -F'\t' '!($3 == "mp_rel_acq" && $4 == 1)' "$work/p-sanity.tsv" > "$work/p-short.tsv"
  st=0; python3 -I "$work/decide.py" probe-verdict "$work/p-short.tsv" "$work/p-short.out.md" sweep - > "$work/p-short.out" 2>&1 || st=$?
  if [ $st -eq 3 ]; then control probe-coverage caught "$(tagged "$work/p-short.out")"; else control probe-coverage missed "exit $st"; fi

  # The generator, the engine and its kernels.
  (cd "$root" && lake build a64-atomics-gen > /dev/null) || { echo "litmus: [harness] build failed" >&2; exit 2; }
  "$root/.lake/build/bin/a64-atomics-gen" 1 "$work" > "$work/gen.log" 2>&1 || { cat "$work/gen.log"; exit 2; }  # [relay] its diagnostic
  for f in matrix.txt litmus.s litmus_table.h litmus.txt; do
    [ -s "$work/$f" ] || { echo "litmus: [harness] the generator wrote no $f" >&2; exit 2; }
  done
  python3 -I "$here/matrix.py" check "$here/matrix.txt" "$work/matrix.txt" || { echo "litmus: FAIL: the matrices differ"; exit 1; }  # [relay]
  as --fatal-warnings -o "$work/litmus.o" "$work/litmus.s"
  gcc -O2 -Wall -Wextra -Werror -pthread -I"$work" -o "$work/litmus" "$here/litmus.c" "$work/litmus.o"
  {
    echo "uname: $(uname -a)"
    echo "gcc: $(gcc --version | head -1)"
    if [ -n "$qemu" ]; then echo "exec: ${LXA_EXEC} ($("$qemu" --version | head -1))"; fi
    echo "nproc: $(nproc)"
  } | tee "$out/versions.txt"
  # on MODEL PROGRAM ARGS...: run under LXA_EXEC (with -cpu MODEL under QEMU).
  on() {
    local m=$1; shift
    if [ "$m" = native ]; then timeout --foreground -k 5 "$limit" ${exec_prefix[@]+"${exec_prefix[@]}"} "$@"
    else timeout --foreground -k 5 "$limit" "${exec_prefix[@]}" -cpu "$m" "$@"; fi
  }
  limit=600
  cpus=${LITMUS_CPUS:-$(python3 -I -c 'import os; a = sorted(os.sched_getaffinity(0)); print(f"{a[0]},{a[1]}" if len(a) > 1 else "")')}
  [ -n "$cpus" ] || { echo "litmus: [harness] needs two CPUs" >&2; exit 2; }
  if [ "$mode" = quick ]; then n=$N; t=$T; else n=$LN; t=$LT; fi
  [ "$mode" = qualify ] && { n=$LN; t=$LT; }
  limit=$(awk -v t="$t" 'BEGIN { printf "%d", 30 * t + 300 }')
  # The CPUs (models) per family.
  if [ -n "$qemu" ]; then
    qline=$("$qemu" --version | head -1); env="qemu:$qline"
    listed=$("$qemu" -cpu help | awk 'NR > 1 && NF == 1 { print $1 }' || true)  # -cpu help exits 1
    qualified=$(grep -F "Qualified QEMU (store buffering): \"$qline\": " "$records" | sed 's/.*": //' || true)
    if [ "$mode" = qualify ]; then mp_models=(); read -r -a sb_models <<< "cortex-a53 cortex-a72 cortex-a78ae"
    else
      mp_models=(neoverse-n1)
      if [ -n "$qualified" ]; then read -r -a sb_models <<< "$qualified"; else sb_models=(neoverse-n1); fi
      # The qualified models must cover the lse and rcpc paths between them; otherwise
      # neoverse-n1 runs SB too, reporting only (it is not in the record).
      has_lse=0; has_rcpc=0
      for m in "${sb_models[@]}"; do
        read -r _ _ _ l _ r <<< "$("${exec_prefix[@]}" -cpu "$m" "$work/litmus" -hwcap)"
        if [ "$l" = 1 ]; then has_lse=1; fi
        if [ "$r" = 1 ]; then has_rcpc=1; fi
      done
      if [ $has_lse = 0 ] || [ $has_rcpc = 0 ]; then
        [[ " ${sb_models[*]} " == *" neoverse-n1 "* ]] || sb_models+=(neoverse-n1)
      fi
    fi
    for m in ${mp_models[@]+"${mp_models[@]}"} "${sb_models[@]}"; do
      grep -qx -- "$m" <<< "$listed" || { echo "litmus: [harness] $qemu lists no model $m" >&2; exit 2; }
    done
  else
    [ "$mode" = qualify ] && { echo "litmus: [harness] qualify runs under QEMU only" >&2; exit 2; }
    env=native; mp_models=(native); sb_models=(native)
  fi
  # The engine's controls: a result record dropped, one out of range (0x100), injected after the
  # kernels, a visiting order that is not a permutation, and each worker expecting another CPU;
  # then kernel mutants of mp.sl@baseline: the reader's 2-byte flag result with bit 8 set (a
  # 2-byte load returning 0x100), the writer publishing 0, and the reader recording its flag in
  # the data's slot too (the kernel probe).
  for x in drop range perm cpu reset bins; do
    ck=(); [ $x = bins ] && ck=(-check)
    st=0; on "${sb_models[0]}" "$work/litmus" "${ck[@]}" -K 20 -n 80 -cpus "$cpus" -selftest $x sb_plain > /dev/null 2> "$work/selftest-$x.err" || st=$?
    if [ $st -eq 3 ] && [ -n "$(tagged "$work/selftest-$x.err")" ]; then control "engine-$x" caught "$(tagged "$work/selftest-$x.err")"
    else control "engine-$x" missed "exit $st: $(head -1 "$work/selftest-$x.err")"; fi
  done
  kn=$(awk '$1 == "mp.sl@baseline" { print NR - 1; exit }' "$work/litmus.txt")
  kmut() { # NAME FUNC TEST WIDTH batch|check EDIT...: the engine must refuse the mutated kernel
    local name=$1 fn=$2 tst=$3 w=$4 how=$5 d=$work/k-$1 st=0 ck=(); shift 5
    mkdir -p "$d"
    [ "$how" = check ] && ck=(-check)
    atomics_mutate "$work/litmus.s" "$d/litmus.s" "$fn" "$@" || { control "$name" missed "the edit does not apply"; return; }
    { as --fatal-warnings -o "$d/litmus.o" "$d/litmus.s" &&
      gcc -O2 -Wall -Wextra -Werror -pthread -I"$work" -o "$d/litmus" "$here/litmus.c" "$d/litmus.o"; } ||
      { control "$name" missed "does not build"; return; }
    on "${sb_models[0]}" "$d/litmus" "${ck[@]}" -K 60 -n 600 -cpus "$cpus" -w "$w" "$tst" > /dev/null 2> "$d/err" || st=$?
    if [ $st -eq 3 ] && [ -n "$(tagged "$d/err")" ]; then control "$name" caught "$(tagged "$d/err")"
    else control "$name" missed "exit $st: $(head -1 "$d/err")"; fi
  }
  kmut kernel-result-0x100 "lxa_l${kn}_2_1" mp.sl@baseline 2 batch 'i/^\tstr x4, /1/\torr x4, x4, #0x100'
  kmut kernel-publish-0 "lxa_l${kn}_8_0" mp.sl@baseline 8 batch 's/^\tmovz x3, #1$/\tmovz x3, #0/1'
  kmut kernel-misroute "lxa_l${kn}_8_1" mp.sl@baseline 8 check 's/^\tstr x11, \[x24/\tstr x4, [x24/1'
  # The reader's 2-byte flag load narrowed to a byte (the probe's values pass).
  kmut kernel-narrow "lxa_l${kn}_2_1" mp.sl@baseline 2 check 's/^\tldarh (w\d+), /\tldarb \1, /1'
  # The reader walking the instances in its own order (K - 1 down to 0), not the visiting order's.
  kmut kernel-sequential "lxa_l${kn}_8_1" mp.sl@baseline 8 check 's/^\tldr x26, \[x21\], #8$/\tsub x26, x22, #1/1'
  # check_records OUT WIDTH TEST...: the kernel probe's output OUT is exactly one `CHECK TEST
  # w=WIDTH ok` per test, in order.
  check_records() {
    local out=$1 w=$2 x want; shift 2
    want=$(for x in "$@"; do echo "CHECK $x w=$w ok"; done)
    [ "$(cat "$out")" = "$want" ] || { echo "[claim engine.check-records] the kernel probe at width $w reported $(wc -l < "$out") records, not exactly one ok for each of the $# tests"; return 1; }
  }
  # A probe output with one test's record missing must be refused.
  printf 'CHECK mp_plain w=8 ok\nCHECK mp_rfence w=8 ok\n' > "$work/check-short.out"
  if d=$(check_records "$work/check-short.out" 8 mp_plain mp_wfence mp_rfence); then control probe-records missed "accepted"
  else control probe-records caught "$d"; fi
  [ $ctl_fail -eq 0 ] || { echo "litmus: FAIL: [relay] a negative control was not caught (above)"; exit 1; }
  # Before any verdict (qualify's record included): every control but those that run after the
  # batches (flagged `(after)` in the table) ran and was caught by its own claim, in its own
  # diagnostic.
  python3 -I "$here/matrix.py" claims "$records" litmus "$work/controls" pre-batch > "$work/claims-early.out" ||
    { cat "$work/claims-early.out"; echo "litmus: FAIL: [relay] the controls are not caught by their claims (above)"; exit 1; }
  echo "litmus: $mode, $env, CPUs $cpus, MP $DEFAULT_CFG, SB $SB_CFG, budget $n / ${t}s; MP on ${mp_models[*]:-none}, SB on ${sb_models[*]}"
  IFS=, read -r -a want_features <<< "${LXA_A64_REQUIRE_CPU_FEATURES:-}"
  raw=$out/results.txt; plan=$out/plan.txt; : > "$raw"; : > "$out/ledger"
  echo "budget $n $t" > "$plan"
  fail=0
  # run_family FAMILY MODEL: every width's kernel probe and batch, with the tests whose path the
  # model has.
  run_family() {
    local fam=$1 m=$2 hw lse rcpc w tests ctl knobs name path d
    hw=$(on "$m" "$work/litmus" -hwcap)
    lse=$(awk '{ print $4 }' <<< "$hw"); rcpc=$(awk '{ print $6 }' <<< "$hw")
    echo "model $fam $m $lse $rcpc" >> "$plan"
    if [ "$m" = native ]; then
      d=$(atomics_features "$lse" "$rcpc" "$(grep -m1 '^Features' /proc/cpuinfo || true)" ${want_features[@]+"${want_features[@]}"}) ||
        { echo "litmus: FAIL: $d"; fail=1; }  # [relay] lib.sh's diagnostic
    fi
    if [ "$fam" = mp ]; then ctl="mp_plain mp_wfence mp_rfence"; knobs=$DEFAULT_CFG; else ctl=sb_plain; knobs=$SB_CFG; fi
    tests=""
    while read -r name f _ path _; do
      [ "$f" = "$fam" ] || continue
      if { [ "$path" = lse ] && [ "$lse" != 1 ]; } || { [ "$path" = rcpc ] && [ "$rcpc" != 1 ]; }; then
        [[ $name == *~* ]] || for w in 1 2 4 8; do echo "RUN litmus ${name%@*}@$w@$path $m skip no-$path" >> "$out/ledger"; done
        continue
      fi
      tests="$tests $name"
    done < "$work/litmus.txt"
    for w in 1 2 4 8; do
      # shellcheck disable=SC2086
      on "$m" "$work/litmus" -check -K 60 -cpus "$cpus" -w "$w" $ctl $tests > "$work/check.out" 2> "$work/check.err" ||
        { echo "litmus: FAIL: the kernel probe ($fam, $m, width $w): $(head -1 "$work/check.err")"; exit 3; }  # [relay] the engine's diagnostic
      # shellcheck disable=SC2086
      d=$(check_records "$work/check.out" "$w" $ctl $tests) || { echo "litmus: FAIL: $m: $d"; exit 3; }  # [relay] tagged
      for name in $ctl $tests; do echo "test $m $w $name" >> "$plan"; done
      # shellcheck disable=SC2086
      on "$m" "$work/litmus" $knobs -cpus "$cpus" -w "$w" -n "$n" -t "$t" -seed $(( (RANDOM << 15) | RANDOM )) \
        -label "$m" $ctl $tests >> "$raw" || { echo "litmus: FAIL: the engine failed ($fam, $m, width $w)"; exit 3; }  # [relay] the engine's diagnostic
    done
  }
  for m in ${mp_models[@]+"${mp_models[@]}"}; do run_family mp "$m"; done
  for m in "${sb_models[@]}"; do run_family sb "$m"; done
  if [ "$mode" = qualify ]; then
    # A verdict is status 0 with its QUALIFIES line or 4 with its DOES NOT QUALIFY line; anything
    # else (a crash, or results that are not evidence) is not one.
    st=0; python3 -I "$work/decide.py" qualify "$qline" "$raw" "$plan" > "$out/qualify.out" || st=$?
    cat "$out/qualify.out"
    if { [ $st -eq 0 ] && grep -q '^QUALIFIES: ' "$out/qualify.out"; } || { [ $st -eq 4 ] && grep -q '^DOES NOT QUALIFY: ' "$out/qualify.out"; }; then exit 0; fi
    echo "litmus: FAIL: [harness] qualify gave no verdict (exit $st)"; exit 3
  fi
  st=0; python3 -I "$work/decide.py" decide "$env" "$records" "$raw" "$summary" "$out/ledger.decide" "$plan" || st=$?
  { [ $st -eq 0 ] && grep -qx 'No gating failure.' "$summary"; } || [ $st -eq 4 ] ||
    { echo "litmus: FAIL: the results are not evidence, or decide gave no verdict (exit $st)"; exit 3; }  # [relay] decide's diagnostic
  cat "$out/ledger.decide" >> "$out/ledger"
  [ $st -eq 0 ] || fail=1
  allow=no-lse,no-rcpc
  [ -z "$qemu" ] && [ ${#want_features[@]} -gt 0 ] && allow=""
  python3 -I "$here/matrix.py" join litmus "$out/ledger" --allow-skip "$allow" || fail=1  # [relay] the join's diagnostics
  # The roster: the run's plan and results without the first SB model's batches must be refused.
  m1=$(awk '$1 == "model" && $2 == "sb" { print $3; exit }' "$plan")
  awk -v m="$m1" '!($1 == "model" && $2 == "sb" && $3 == m) && !($1 == "test" && $2 == m && $4 ~ /^sb/)' "$plan" > "$work/plan-nomodel"
  awk -v l="label=$m1" '!($2 ~ /^sb/ && $NF == l)' "$raw" > "$work/results-nomodel"
  st=0; python3 -I "$work/decide.py" decide "$env" "$records" "$work/results-nomodel" /dev/null /dev/null "$work/plan-nomodel" > "$work/nomodel.out" || st=$?
  if [ $st -eq 3 ]; then control decide-roster caught "$(tagged "$work/nomodel.out")"; else control decide-roster missed "exit $st without $m1"; fi
  # ... and without one test at one width on that model (the width-8 sb.sc@baseline).
  awk -v m="$m1" '!($1 == "test" && $2 == m && $3 == 8 && $4 == "sb.sc@baseline")' "$plan" > "$work/plan-notuple"
  awk -v l="label=$m1" '!($2 == "sb.sc@baseline" && $3 == "w=8" && $NF == l)' "$raw" > "$work/results-notuple"
  st=0; python3 -I "$work/decide.py" decide "$env" "$records" "$work/results-notuple" /dev/null /dev/null "$work/plan-notuple" > "$work/notuple.out" || st=$?
  if [ $st -eq 3 ]; then control decide-roster-tuple caught "$(tagged "$work/notuple.out")"; else control decide-roster-tuple missed "exit $st without sb.sc@baseline w=8 on $m1"; fi
  # ... and with an extra batch (sb_plain at width 16): the roster is exact.
  { cat "$plan"; echo "test $m1 16 sb_plain"; } > "$work/plan-extra"
  { cat "$raw"; awk -v l="label=$m1" '$2 == "sb_plain" && $3 == "w=8" && $NF == l { $3 = "w=16"; print; exit }' "$raw"; } > "$work/results-extra"
  st=0; python3 -I "$work/decide.py" decide "$env" "$records" "$work/results-extra" /dev/null /dev/null "$work/plan-extra" > "$work/extra.out" || st=$?
  if [ $st -eq 3 ]; then control decide-roster-extra caught "$(tagged "$work/extra.out")"; else control decide-roster-extra missed "exit $st with sb_plain w=16 on $m1"; fi
  # ... and without one of that test's mutants (every scheduled mutant must have run).
  awk -v m="$m1" '!($1 == "test" && $2 == m && $3 == 8 && $4 == "sb.sc@baseline~ldar-ldr")' "$plan" > "$work/plan-nomutant"
  awk -v l="label=$m1" '!($2 == "sb.sc@baseline~ldar-ldr" && $3 == "w=8" && $NF == l)' "$raw" > "$work/results-nomutant"
  st=0; python3 -I "$work/decide.py" decide "$env" "$records" "$work/results-nomutant" /dev/null /dev/null "$work/plan-nomutant" > "$work/nomutant.out" || st=$?
  if [ $st -eq 3 ]; then control decide-roster-mutant caught "$(tagged "$work/nomutant.out")"; else control decide-roster-mutant missed "exit $st without sb.sc@baseline~ldar-ldr w=8 on $m1"; fi
  # The litmus join refuses its ledger with a test's records removed, one repeated, one
  # without its evidence, and one without its control field.
  c1=$(awk '$2 == "litmus" && $5 == "done" { print $3; exit }' "$out/ledger")
  awk -v c="$c1" '$3 != c' "$out/ledger" > "$work/l-removed"
  awk -v c="$c1" '{ print } $3 == c && !d { print; d = 1 }' "$out/ledger" > "$work/l-dup"
  awk -v c="$c1" '$3 == c && $5 == "done" { NF = 5 } { print }' "$out/ledger" > "$work/l-noevidence"
  awk -v c="$c1" '$3 == c && $5 == "done" { NF = 6 } { print }' "$out/ledger" > "$work/l-nocontrol"
  for v in removed dup noevidence nocontrol; do
    if python3 -I "$here/matrix.py" join litmus "$work/l-$v" --allow-skip "$allow" > "$work/l-$v.out"; then
      control "litmus-join-$v" missed "$c1"
    else control "litmus-join-$v" caught "$(tagged "$work/l-$v.out")"; fi
  done
  python3 -I "$here/matrix.py" claims "$records" litmus "$work/controls" || fail=1  # [relay] its diagnostics
  [ $ctl_fail -eq 0 ] || fail=1
  [ $fail -eq 0 ] && echo "litmus: OK" || echo "litmus: FAILED"
  exit $fail
fi

# The probes (sweep, pace): the standalone engine, the hand-written controls only, judged by
# decide.py's probe-batch and probe-verdict.
limit=$(awk -v t="$LT" 'BEGIN { printf "%d", 10 * t + 120 }')
gcc -O2 -pthread -DLITMUS_STANDALONE -o "$out/litmus" "$here/litmus.c"
decide_py > "$out/decide.py"
{
  echo "uname: $(uname -a)"
  echo "gcc: $(gcc --version | head -1)"
  if [ -n "${LXA_EXEC:-}" ]; then echo "exec: ${LXA_EXEC} ($("${exec_prefix[0]}" --version | head -1))"; fi
  echo "nproc: $(nproc)"
} | tee "$out/versions.txt"

# The CPUs litmus may use: natively the affinity mask; under QEMU user mode the host's, which
# is what sched_setaffinity pins.
# Phase 2 uses the pairs among the first LITMUS_MAX_CPUS (default 4: the hosted runner's count).
ncpu=$(nproc); maxcpu=${LITMUS_MAX_CPUS:-4}; [ "$ncpu" -le "$maxcpu" ] || ncpu=$maxcpu
[ "$ncpu" -ge 2 ] || { echo "litmus: [harness] needs at least 2 CPUs (have $ncpu)" >&2; exit 2; }

results=$out/results.tsv
printf 'phase\trep\ttest\twidth\tcfg\tcpus\tn\trounds\t00\t01\t10\t11\trelaxed\tkind\n' > "$results"
# batch PHASE REP CPUS WIDTH "KNOBS" N T TEST...: runs one litmus invocation, appends its rows.
batch() {
  local phase=$1 rep=$2 cpus=$3 w=$4 knobs=$5 n=$6 t=$7; shift 7
  local seed=$(( (RANDOM << 15) | RANDOM ))
  local lines
  # shellcheck disable=SC2086
  if ! lines=$(timeout --foreground -k 5 "$limit" ${exec_prefix[@]+"${exec_prefix[@]}"} "$out/litmus" $knobs \
                 -cpus "$cpus" -w "$w" -n "$n" -t "$t" -seed "$seed" -label "$phase/$rep" "$@"); then
    echo "litmus: FAILED: $phase rep $rep cpus $cpus w $w $knobs: $*" >&2; exit 3  # [relay] the engine's diagnostic
  fi
  printf '%s\n' "$lines" | python3 -I "$out/decide.py" probe-batch "$phase" "$rep" "$@" >> "$results" || exit 3  # [relay] probe-batch's diagnostic
}
CONTROLS="mp_plain mp_wfence mp_rfence sb_plain"
if [ "$mode" = sweep ]; then
  echo "=== phase 1: 24 configurations x 5 repetitions, the controls at width 8, CPUs 0,1, budget $N / ${T}s"
  for K in 16 256 4096; do for order in seq shuf; do for stride in 1 31; do for warm in none rd; do
    for rep in 1 2 3 4 5; do
      batch p1 "$rep" 0,1 8 "-K $K -order $order -stride $stride -warm $warm" "$N" "$T" $CONTROLS
    done
  done; done; done; done
  chosen=$(python3 -I - "$results" <<'PY'
import sys, collections
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])][1:]
obs = collections.defaultdict(dict)   # cfg -> rep -> {test: relaxed}
for r in rows:
    if r[0] != 'p1': continue
    obs[r[4]].setdefault(r[1], {})[r[2]] = int(r[12])
def score(cfg):
    reps = obs[cfg].values()
    both = sum(1 for d in reps if d.get('mp_plain', 0) > 0 and d.get('mp_wfence', 0) > 0)
    low = min(sum(d.get('mp_plain', 0) for d in reps), sum(d.get('mp_wfence', 0) for d in reps))
    sb = sum(1 for d in reps if d.get('sb_plain', 0) > 0)
    return (both, low, sb)
best = max(sorted(obs), key=score)
k = dict(kv.split('=') for kv in best.split(','))
print(f"{score(best)[0]} -K {k['K']} -order {k['order']} -stride {k['stride']} -warm {k['warm']} -line {k['line']}")
PY
)
  reps_ok=${chosen%% *}; knobs=${chosen#* }
  echo "$knobs" > "$out/chosen.txt"
  echo "=== chosen: $knobs (both MP controls observed in $reps_ok of 5 repetitions)"
  echo "=== phase 2: the chosen configuration on every CPU pair, 5 repetitions; widths 1, 2, 4; sanity tests"
  for a in $(seq 0 $((ncpu - 1))); do for b in $(seq $((a + 1)) $((ncpu - 1))); do
    for rep in 1 2 3 4 5; do batch p2 "$rep" "$a,$b" 8 "$knobs" "$N" "$T" $CONTROLS; done
  done; done
  for w in 1 2 4 8; do batch p3 1 0,1 "$w" "$knobs" "$N" "$T" $CONTROLS mp_rel_acq sb_sc; done
elif [ "$mode" = pace ]; then
  echo "=== pace 1: ${DEFAULT_CFG% -delay *}, reader delay 0, 4, 16, 64, 256 x 5 repetitions, CPUs 0,1, budget $N / ${T}s"
  base=${DEFAULT_CFG% -delay *}
  for d in 0 4 16 64 256; do for rep in 1 2 3 4 5; do
    batch q1 "$rep" 0,1 8 "$base -delay 0:$d" "$N" "$T" mp_plain mp_wfence mp_rfence
  done; done
  chosen=$(python3 -I - "$results" <<'PY'
import sys, collections
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])][1:]
obs = collections.defaultdict(dict)
for r in rows:
    if r[0] != 'q1': continue
    obs[r[4]].setdefault(r[1], {})[r[2]] = int(r[12])
def score(cfg):
    reps = obs[cfg].values()
    both = sum(1 for d in reps if d.get('mp_plain', 0) > 0 and d.get('mp_wfence', 0) > 0)
    low = min(sum(d.get('mp_plain', 0) for d in reps), sum(d.get('mp_wfence', 0) for d in reps))
    return (both, low)
best = max(sorted(obs), key=score)
print(score(best)[0], best.split('delay=0:')[1])
PY
)
  reps_ok=${chosen%% *}; d=${chosen#* }
  knobs="$base -delay 0:$d"
  echo "$knobs" > "$out/chosen.txt"
  echo "=== chosen: $knobs (both MP controls observed in $reps_ok of 5 repetitions)"
  echo "=== pace 2: every CPU pair, 5 repetitions; pace 3: every width, 5 repetitions, with sb_plain and the sanity tests"
  for a in $(seq 0 $((ncpu - 1))); do for b in $(seq $((a + 1)) $((ncpu - 1))); do
    for rep in 1 2 3 4 5; do batch q2 "$rep" "$a,$b" 8 "$knobs" "$N" "$T" mp_plain mp_wfence mp_rfence; done
  done; done
  for w in 1 2 4 8; do for rep in 1 2 3 4 5; do
    batch q3 "$rep" 0,1 "$w" "$knobs" "$N" "$T" $CONTROLS mp_rel_acq sb_sc
  done; done
fi

# The summary, and the sanity verdict: a forbidden outcome in mp_rel_acq or sb_sc fails.
st=0; python3 -I "$out/decide.py" probe-verdict "$results" "$summary" "$mode" "$(cat "$out/chosen.txt")" || st=$?
[ $st -ne 4 ] || exit 1  # [relay] a forbidden sanity outcome, its diagnostic printed
{ [ $st -eq 0 ] && grep -qx 'Forbidden outcomes in the sanity tests: none' "$summary"; } ||
  { echo "litmus: [harness] probe-verdict gave no verdict (status $st)"; exit 3; }
