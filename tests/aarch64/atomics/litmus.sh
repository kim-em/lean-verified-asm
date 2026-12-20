#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 atomics litmus harness (milestone 20, step 20.20a; engine tests/aarch64/atomics/
# litmus.c, whose header gives the round protocol; kernels from tests/A64AtomicsGen.lean):
#   tests/aarch64/atomics/litmus.sh quick OUTDIR      the gated run (CI's arm job, the local gate)
#   tests/aarch64/atomics/litmus.sh long OUTDIR       the same at the long budget (hand-dispatched)
#   tests/aarch64/atomics/litmus.sh qualify OUTDIR    whether this QEMU may gate store buffering
#   tests/aarch64/atomics/litmus.sh decide ENV RESULTS [PLAN]   the gating decision on results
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
# reporting only. The generated matrix must first pass the three-way matrix check. Every batch run
# is written to OUTDIR/plan.txt; then `decide` judges the results against it, writing
# OUTDIR/summary.md (appended to $GITHUB_STEP_SUMMARY by the CI step) and OUTDIR/ledger (each done
# carrying `n=<instances> control=<control>:<its relaxed count>`), which `matrix.py join litmus`
# must accept.
#
# decide ENV RESULTS [PLAN] (ENV `native` or `qemu:<version line>`; RESULTS the engine's LITMUS
# lines, each labelled with its CPU model or `native`): every count is taken from the histogram (the
# relaxed outcome is MP's 1,0 bin and SB's 0,0 bin), and each test's kind from the inventory (the
# hand-written tests' own; a generated test is forbidden, or a mutant, by matrix.py's list of the
# gated tests and paths), and the results are refused (exit 3) if a histogram does not sum to n or
# disagrees with its relaxed count, a result's kind label differs from the inventory's or names no
# test, a (model, width, test) appears twice, a batch lacks one of its family's controls, or the
# results are not exactly the plan. QEMU 10.2.1 is excluded before any record or model is looked up:
# it never gates. A batch's family is sensitive if its first control (mp_plain, sb_plain) observed
# its relaxed outcome. A forbidden outcome in a gated test fails where that test gates: natively, MP
# if its batch is sensitive and SB always; under a qualified QEMU on a qualified model, SB only.
# Elsewhere it is reported. A mutant's observation counts only if its batch is sensitive and, for
# MP, the control of its side observed (a reader's dropped acquire needs mp_wfence, a writer's
# dropped release mp_rfence); mutants are reported, never gated.
#
# qualify (under QEMU): sb_plain and every SB test on each candidate model (cortex-a53, cortex-a72,
# cortex-a78ae) at the long budget; prints `QUALIFIES` with the record line to add (the candidates
# whose sb_plain observed in every one of its 4 batches) if the plan's models are the candidates,
# the results include every SB result qualify derives itself (sb_plain and each gated SB test on
# every path the candidate has, at every width), the kept candidates include an LSE and an LRCPC
# model, and no SB test showed a forbidden outcome, and `DOES NOT QUALIFY` otherwise; 10.2.1 never
# qualifies.
#
# Every quick, long and qualify run first runs the negative controls (docs/ASM-aarch64.md, "The
# claims and their controls"), each printed `control NAME: caught`: supplied results with a
# forbidden outcome must fail natively (SB, and sensitive MP) and under the recorded 11.1.4 on a
# qualified model, and must pass, reported, under 10.2.1 (also with a conflicting 10.2.1 record for
# cortex-a72), under 11.1.4 on an unqualified model, and natively in an insensitive MP batch;
# results with an inconsistent or short histogram, a missing MP control, a duplicate, a test outside
# the plan, a relabelled kind or an unknown test must be refused, each for its reason; qualify must
# refuse synthetic evidence whose plan has only sb_plain or whose results lack one SB test, and
# reject a set without an LSE model, one with a forbidden outcome, and 10.2.1 (while accepting the
# complete, clean set); the engine must refuse a round with a result record dropped or set to 0x100,
# and the kernels of mp.sl@baseline with the reader's 2-byte flag result 0x100 or the writer
# publishing 0. After a quick or long run, the litmus join must refuse its ledger with a record
# removed, repeated, without its evidence or without its control field, and `matrix.py claims`
# must find every claim of litmus.sh with all its controls caught.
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
# The probes write OUTDIR/results.tsv, summary.md and chosen.txt, and fail if a sanity test
# observed its forbidden outcome, or (exit 3) if a batch's histogram does not sum to n or
# disagrees with its relaxed count, or the batch did not report exactly the tests it ran.
#
# Exit status: 0 on success, 1 on a gating failure (a forbidden outcome where it gates, a ledger
# that does not cover the 40 tests, a self-test that does not fail), 2 or 3 on a usage or
# harness failure.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
mode=${1:-}
usage() { echo "usage: $0 quick|long|qualify|sweep|pace OUTDIR, or $0 decide ENV RESULTS [PLAN]" >&2; exit 2; }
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
# decide.py decide ENV RECORDS RESULTS SUMMARY LEDGER [PLAN]
# decide.py qualify QLINE RESULTS PLAN
# Exit 0 (pass), 1 (a gating failure, or no qualification), 3 (results that are not evidence:
# malformed, inconsistent, duplicated, missing a matched control, or not the plan).
RX = re.compile(r'^LITMUS (\S+) w=(\d+) cfg=(\S+) cpus=(\S+) n=(\d+) rounds=(\d+) 00:(\d+) 01:(\d+) '
                r'10:(\d+) 11:(\d+) relaxed=(\d+) kind=(\S+) label=(\S+)$')
# QEMU versions never allowed to gate store buffering, whatever a record says: 10.2.1 shows
# forbidden sb.sc outcomes (litmus.sh qualify).
EXCLUDED = ['qemu-aarch64 version 10.2.1']
# Each MP mutant's side: w (the writer's release or fence dropped) or r (the reader's acquire).
MP_SIDE = {'stlr-str': 'w', 'stlxr-stxr': 'w', 'swpl-swp': 'w', 'wdmb-drop': 'w',
           'ldar-ldr': 'r', 'ldapr-ldr': 'r', 'ldaxr-ldxr': 'r', 'ldadda-ldadd': 'r', 'rdmb-drop': 'r'}
CONTROLS = {'mp': ['mp_plain', 'mp_wfence', 'mp_rfence'], 'sb': ['sb_plain']}
SB_MUTS = {'ldar-ldr', 'ldar-ldapr', 'swpal-swpa', 'dmb-drop'}
# The hand-written tests' kinds (litmus.c); a generated test's comes from GATED (matrix.py's
# list of the gated tests and their paths): forbidden, or mutant for a known mutation.
HAND = {'mp_plain': 'allowed', 'mp_wfence': 'allowed', 'mp_rfence': 'allowed', 'sb_plain': 'allowed',
        'mp_rel_acq': 'forbidden', 'sb_sc': 'forbidden'}
# qualify's candidates and their features (LSE, LRCPC).
CANDIDATES = {'cortex-a53': (False, False), 'cortex-a72': (False, False), 'cortex-a78ae': (True, True)}

def kind_of(t):
    """The kind the inventory gives test t, or None if it names no test."""
    if t in HAND: return HAND[t]
    name, sep, mut = t.partition('~')
    test, _, path = name.partition('@')
    if path not in GATED.get(test, []): return None
    if not sep: return 'forbidden'
    if mut in (MP_SIDE if test.startswith('mp') else SB_MUTS): return 'mutant'
    return None

def harness(msg):
    print(f'litmus decide: not evidence: {msg}')
    sys.exit(3)

def parse(results, plan):
    """The batches {(fam, w, cfg, cpus, label): {test: (n, relaxed, kind)}}, every count from the
    histogram (relaxed: MP 1,0; SB 0,0), checked against the engine's totals."""
    batches = collections.OrderedDict()
    seen = set()
    for l in open(results):
        l = l.strip()
        if not l.startswith('LITMUS '): continue
        m = RX.match(l)
        if not m: harness(f'unparsed line: {l}')
        t, w, cfg, cpus, label = m.group(1), m.group(2), m.group(3), m.group(4), m.group(13)
        n = int(m.group(5)); bins = [int(m.group(i)) for i in range(7, 11)]
        kind = m.group(12)
        want = kind_of(t)
        if want is None: harness(f'{t}: no such test in the inventory')
        if kind != want: harness(f'{t} w={w} on {m.group(13)}: labelled kind={kind}, but the inventory says {want}')
        fam = 'mp' if t.startswith('mp') else 'sb'
        relaxed = bins[2] if fam == 'mp' else bins[0]
        if n <= 0 or sum(bins) != n: harness(f'{t} w={w} on {label}: the histogram sums to {sum(bins)}, not n={n}')
        if int(m.group(11)) != relaxed: harness(f'{t} w={w} on {label}: relaxed={m.group(11)}, but the histogram has {relaxed}')
        key = (label, w, t)
        if key in seen: harness(f'{t} w={w} on {label}: two records')
        seen.add(key)
        batches.setdefault((fam, w, cfg, cpus, label), {})[t] = (n, relaxed, kind)
    for (fam, w, cfg, cpus, label), rs in batches.items():
        for c in CONTROLS[fam]:
            if c not in rs: harness(f'the {fam.upper()} batch w={w} on {label} has no {c} pre-pass')
    if plan:
        want = set()
        for l in open(plan):
            x = l.split()
            if len(x) == 4 and x[0] == 'test': want.add((x[1], x[2], x[3]))
        if want != seen:
            miss, extra = sorted(want - seen), sorted(seen - want)
            harness(f'the results are not the plan: missing {miss[:3]}, unplanned {extra[:3]}')
    return batches

def models(plan):
    out = {}
    for l in open(plan):
        x = l.split()
        if len(x) == 4 and x[0] == 'model': out[x[1]] = (x[2] == '1', x[3] == '1')
    return out

def qualify(qline, results, plan):
    b = parse(results, plan)
    if models(plan) != CANDIDATES: harness(f'the plan\'s models are not the candidates {sorted(CANDIDATES)}')
    feats = CANDIDATES
    # The required SB results, derived here: per candidate and width, sb_plain and every gated
    # SB test on each path the candidate has.
    seen = {(label, w, t) for (fam, w, cfg, cpus, label), rs in b.items() for t in rs}
    for c, (lse, rcpc) in CANDIDATES.items():
        for w in ('1', '2', '4', '8'):
            for t in ['sb_plain'] + [f'{x}@{p}' for x, ps in GATED.items() if x.startswith('sb') for p in ps
                                     if (p != 'lse' or lse) and (p != 'rcpc' or rcpc)]:
                if (c, w, t) not in seen: harness(f'qualify: no result for {t} w={w} on {c}')
    obs, runs, bad = collections.Counter(), collections.Counter(), []
    for (fam, w, cfg, cpus, label), rs in b.items():
        n, r, k = rs['sb_plain']
        runs[label] += 1; obs[label] += r > 0
        for t, (n, r, k) in rs.items():
            if k == 'forbidden' and r: bad.append(f'{t} w={w} on {label}: forbidden outcome {r} times in {n}')
    cands = list(feats)
    keep = [c for c in cands if runs[c] == 4 and obs[c] == runs[c]]
    for c in cands:
        print(f'{c}: sb_plain observed in {obs[c]} of {runs[c]} batches' + ('' if c in keep else ': dropped'))
    for x in bad: print('forbidden: ' + x)
    why = []
    if any(qline.startswith(e) for e in EXCLUDED): why.append(f'"{qline}" is excluded')
    if bad: why.append('a forbidden outcome')
    if not keep: why.append('no candidate observed relaxed store buffering in every batch')
    if keep and not any(feats[c][0] for c in keep): why.append('no kept model has LSE (sb.x@lse)')
    if keep and not any(feats[c][1] for c in keep): why.append('no kept model has LRCPC (sb.sc@rcpc)')
    if why:
        print('DOES NOT QUALIFY: ' + '; '.join(why)); sys.exit(1)
    print(f'QUALIFIES: Qualified QEMU (store buffering): "{qline}": {" ".join(keep)}')

def decide(env, records, results, summary, ledger, plan):
    qual = {}
    for l in open(records):
        m = re.match(r'^Qualified QEMU \(store buffering\): "(.*)": (.*)$', l.strip())
        if m: qual[m.group(1)] = m.group(2).split()
    native = env == 'native'
    qline = env[len('qemu:'):] if env.startswith('qemu:') else None
    if not native and qline is None: sys.exit(f'litmus decide: bad ENV {env}')
    excluded = qline is not None and any(qline.startswith(e) for e in EXCLUDED)
    batches = parse(results, plan)
    S, L, fails = [], [], []
    fam_stats = {f: {'batches': 0, 'sensitive': 0, 'tests': 0, 'forbidden': 0, 'gated': 0, 'ctl': collections.Counter(),
                     'n': collections.Counter(), 'reasons': set(), 'mut': [0, 0, 0]} for f in ('mp', 'sb')}
    for (fam, w, cfg, cpus, label), rs in batches.items():
        ctl = {t: (n, r) for t, (n, r, k) in rs.items() if t in CONTROLS[fam]}
        first = CONTROLS[fam][0]
        sens = ctl[first][1] > 0
        fs = fam_stats[fam]
        fs['batches'] += 1; fs['sensitive'] += sens
        for c, (n, r) in ctl.items(): fs['ctl'][c] += r; fs['n'][c] += n
        # The exclusion comes before any record or model is looked up.
        if fam == 'mp':
            gates, why = (sens, 'insensitive on this runner') if native else (False, 'functional under QEMU')
        elif native:
            gates, why = True, ''
        elif excluded:
            gates, why = False, f'not gated: QEMU "{qline}" is excluded'
        elif qline not in qual:
            gates, why = False, f'not gated: QEMU "{qline}" is not qualified'
        elif label not in qual[qline]:
            gates, why = False, f'not gated: model {label} is not qualified for "{qline}"'
        else:
            gates, why = True, ''
        if why: fs['reasons'].add(why)
        for t, (n, r, k) in rs.items():
            if k not in ('forbidden', 'mutant'): continue
            name, _, mut = t.partition('~')
            test, _, path = name.partition('@')
            if k == 'forbidden':
                fs['tests'] += 1; fs['gated'] += gates; fs['forbidden'] += r
                case = f'RUN litmus {test}@{w}@{path} {label}'
                if r and gates:
                    fails.append(f'{t} w={w} on {label}: the forbidden outcome {r} times in {n}')
                    L.append(f'{case} fail forbidden outcome {r} times in {n}')
                else:
                    if r: S.append(f'- {t} w={w} on {label}: the forbidden outcome {r} times in {n}, reported ({why})')
                    L.append(f'{case} done n={n} control={first}:{ctl[first][1]}')
            else:
                side = MP_SIDE.get(mut) if fam == 'mp' else 'b'
                if side is None: harness(f'{t}: no side for the MP mutant {mut}')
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
    out += [''] + ([f'FAIL: {x}' for x in fails] or ['No gating failure.']) + [''] + S
    open(summary, 'w').write('\n'.join(out) + '\n')
    open(ledger, 'w').write(''.join(x + '\n' for x in L))
    print('\n'.join(out))
    sys.exit(1 if fails else 0)

def main(a):
    if a[0] == 'decide': decide(a[1], a[2], a[3], a[4], a[5], a[6] if len(a) > 6 else None)
    elif a[0] == 'qualify': qualify(a[1], a[2], a[3])
    else: sys.exit('decide.py: decide|qualify ...')
PY
  # The gated tests and their paths, from matrix.py (not from the results or the plan).
  echo "GATED = dict($(python3 -I "$here/matrix.py" litmus-gated))"
  echo "main(sys.argv[1:])"
}

if [ "$mode" = decide ]; then
  [ $# -eq 3 ] || [ $# -eq 4 ] || usage
  d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
  decide_py > "$d/decide.py"
  st=0; python3 -I "$d/decide.py" decide "$2" "$records" "$3" /dev/null /dev/null ${4:+"$4"} || st=$?
  exit $st
fi

out=${2:-}
[ -n "$out" ] || usage
mkdir -p "$out"; out=$(cd "$out" && pwd)
summary=$out/summary.md
read -r -a exec_prefix <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "litmus: on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)" >&2
  exit 2
fi
qemu=""
if [ ${#exec_prefix[@]} -gt 0 ] && [ "$(basename "${exec_prefix[0]}")" = qemu-aarch64 ]; then qemu=${exec_prefix[0]}; fi
N=${LITMUS_N:-1000000}; T=${LITMUS_T:-1}
[ -n "$qemu" ] && [ "$mode" = quick ] && N=${LITMUS_N:-100000}
LN=${LITMUS_LONG_N:-20000000}; LT=${LITMUS_LONG_T:-30}

if [ "$mode" = quick ] || [ "$mode" = long ] || [ "$mode" = qualify ]; then
  work=$out/work; mkdir -p "$work"
  decide_py > "$work/decide.py"
  # The negative controls (docs/ASM-aarch64.md, "The claims and their controls"), recorded for
  # the claims check at the end.
  : > "$work/controls"
  control() { # NAME caught|missed [DETAIL]
    echo "$1 $2" >> "$work/controls"
    if [ "$2" = caught ]; then echo "litmus: control $1: caught${3:+ ($3)}"
    else echo "litmus: FAIL: control $1: not caught${3:+ ($3)}"; ctl_fail=1; fi
  }
  ctl_fail=0
  # decide's controls: supplied results, each with a forbidden outcome, must fail where they
  # gate and pass, reported, where they do not; results that are not evidence (an inconsistent
  # histogram, a missing control, a duplicate, not the plan, a kind the inventory does not
  # give) must be refused.
  st_line() { # TEST KIND RELAXED LABEL: one LITMUS line (MP relaxed 1,0; SB 0,0)
    local t=$1 k=$2 r=$3 lab=$4 o
    if [[ $t == mp* ]]; then o="00:0 01:0 10:$r 11:$((1000 - r))"; else o="00:$r 01:$((1000 - r)) 10:0 11:0"; fi
    echo "LITMUS $t w=8 cfg=K=16 cpus=0,1 n=1000 rounds=1 $o relaxed=$r kind=$k label=$lab"
  }
  selftest() { # NAME WANT(fail|pass|refuse:REASON) ENV RECORDS PLAN LINES...
    local name=$1 want=$2 env=$3 rec=$4 plan=$5 f=$work/selftest-$1.txt st=0; shift 5
    printf '%s\n' "$@" > "$f"
    python3 -I "$work/decide.py" decide "$env" "$rec" "$f" /dev/null /dev/null ${plan:+"$plan"} > "$f.out" || st=$?
    if { [ "$want" = fail ] && [ $st -eq 1 ]; } ||
       { [ "${want%%:*}" = refuse ] && [ $st -eq 3 ] && grep -qF -- "${want#refuse:}" "$f.out"; } ||
       { [ "$want" = pass ] && [ $st -eq 0 ] && grep -q 'forbidden outcome 1 times' "$f.out"; }; then
      control "decide-$name" caught "$want"
    else control "decide-$name" missed "exit $st, want $want: $(tail -1 "$f.out")"; fi
  }
  q11="qemu-aarch64 version 11.1.4"
  q10="qemu-aarch64 version 10.2.1 (Debian 1:10.2.1+ds-1ubuntu3.4)"
  grep -qx "Qualified QEMU (store buffering): \"$q11\": .*cortex-a53.*" "$records" ||
    { echo "litmus: FAIL: $records records no qualified \"$q11\" with cortex-a53"; exit 1; }
  # A record that (wrongly) qualifies 10.2.1 on cortex-a72: the exclusion must still hold.
  { cat "$records"; echo "Qualified QEMU (store buffering): \"$q10\": cortex-a72"; } > "$work/records-conflict.txt"
  R=$records
  sb=("$(st_line sb_plain allowed 5 LABELX)" "$(st_line sb.sc@baseline forbidden 1 LABELX)")
  mpc() { echo "$(st_line mp_plain allowed "$1" native)"; echo "$(st_line mp_wfence allowed 0 native)"; echo "$(st_line mp_rfence allowed 0 native)"; }
  selftest sb-native fail native "$R" "" "${sb[@]//LABELX/native}"
  selftest sb-qemu-qualified fail "qemu:$q11" "$R" "" "${sb[@]//LABELX/cortex-a53}"
  selftest sb-qemu-10 pass "qemu:$q10" "$R" "" "${sb[@]//LABELX/cortex-a53}"
  selftest sb-qemu-10-conflicting-record pass "qemu:$q10" "$work/records-conflict.txt" "" "${sb[@]//LABELX/cortex-a72}"
  selftest sb-qemu-unqualified-model pass "qemu:$q11" "$R" "" "${sb[@]//LABELX/neoverse-n1}"
  mapfile -t mp0 < <(mpc 0); mapfile -t mp3 < <(mpc 3)
  selftest mp-insensitive pass native "$R" "" "${mp0[@]}" "$(st_line mp.sl@baseline forbidden 1 native)"
  selftest mp-sensitive fail native "$R" "" "${mp3[@]}" "$(st_line mp.sl@baseline forbidden 1 native)"
  selftest histogram-inconsistent 'refuse:but the histogram has' native "$R" "" "$(st_line sb_plain allowed 5 native)" \
    "LITMUS sb.sc@baseline w=8 cfg=K=16 cpus=0,1 n=1000 rounds=1 00:1 01:999 10:0 11:0 relaxed=0 kind=forbidden label=native"
  selftest histogram-short 'refuse:the histogram sums to' native "$R" "" "$(st_line sb_plain allowed 5 native)" \
    "LITMUS sb.sc@baseline w=8 cfg=K=16 cpus=0,1 n=1000 rounds=1 00:0 01:900 10:0 11:0 relaxed=0 kind=forbidden label=native"
  selftest mp-control-missing 'refuse:pre-pass' native "$R" "" "${mp3[0]}" "${mp3[2]}" "$(st_line mp.sl@baseline forbidden 0 native)"
  selftest duplicate 'refuse:two records' native "$R" "" "${sb[@]//LABELX/native}" "${sb[1]//LABELX/native}"
  printf 'test native 8 sb_plain\ntest native 8 sb.sc@baseline\ntest native 8 sb.x@baseline\n' > "$work/plan-selftest"
  selftest not-the-plan 'refuse:not the plan' native "$R" "$work/plan-selftest" "${sb[@]//LABELX/native}"
  # A forbidden sb.sc outcome relabelled allowed, and a test the inventory does not have.
  selftest kind-relabelled 'refuse:labelled kind=' native "$R" "" "$(st_line sb_plain allowed 5 native)" "$(st_line sb.sc@baseline allowed 1 native)"
  selftest kind-unknown 'refuse:no such test' native "$R" "" "$(st_line sb_plain allowed 5 native)" "$(st_line sb.zz@baseline forbidden 1 native)"

  # qualify's controls, on synthetic results for the three candidates (qgen.py: PLAN RESULTS
  # [plain-only] [drop TEST] [zero MODEL] [forbid TEST]).
  cat > "$work/qgen.py" <<'PY'
import sys
GATED = dict(eval(sys.argv[3]))
plan, res, opts = open(sys.argv[1], 'w'), open(sys.argv[2], 'w'), sys.argv[4:]
C = {'cortex-a53': (0, 0), 'cortex-a72': (0, 0), 'cortex-a78ae': (1, 1)}
for c, (l, r) in C.items():
    plan.write(f'model {c} {l} {r}\n')
    ts = [f'{x}@{p}' for x, ps in GATED.items() if x.startswith('sb') for p in ps
          if (p != 'lse' or l) and (p != 'rcpc' or r)]
    if 'plain-only' in opts: ts = []
    for w in (1, 2, 4, 8):
        for t in ['sb_plain'] + ts:
            plan.write(f'test {c} {w} {t}\n')
            if 'drop' in opts and opts[opts.index('drop') + 1] == t and c == 'cortex-a78ae' and w == 8: continue
            r0 = 5 if t == 'sb_plain' and not ('zero' in opts and opts[opts.index('zero') + 1] == c) else 0
            if 'forbid' in opts and opts[opts.index('forbid') + 1] == t: r0 = 1
            k = 'allowed' if t == 'sb_plain' else 'forbidden'
            res.write(f'LITMUS {t} w={w} cfg=K=16 cpus=0,1 n=1000 rounds=1 00:{r0} 01:{1000 - r0} 10:0 11:0 '
                      f'relaxed={r0} kind={k} label={c}\n')
PY
  gated=$(python3 -I "$here/matrix.py" litmus-gated)
  qtest() { # NAME WANT-EXIT GREP QLINE QGEN-OPTS...
    local name=$1 want=$2 pat=$3 ql=$4 d=$work/q-$1 st=0; shift 4
    mkdir -p "$d"
    python3 -I "$work/qgen.py" "$d/plan" "$d/results" "$gated" "$@"
    python3 -I "$work/decide.py" qualify "$ql" "$d/results" "$d/plan" > "$d/out" || st=$?
    if [ $st -eq "$want" ] && grep -q -- "$pat" "$d/out"; then
      if [ "$name" = clean ]; then echo "litmus: qualify accepts complete, clean evidence"
      else control "qualify-$name" caught "exit $st"; fi
    elif [ "$name" = clean ]; then echo "litmus: FAIL: qualify rejects complete, clean evidence: $(tail -1 "$d/out")"; ctl_fail=1
    else control "qualify-$name" missed "exit $st, want $want: $(tail -1 "$d/out")"; fi
  }
  qtest clean 0 QUALIFIES "$q11"
  qtest plan-short 3 'no result for sb.sc' "$q11" plain-only
  qtest results-short 3 'not the plan' "$q11" drop sb.x@lse
  qtest no-lse-model 1 'no kept model has LSE' "$q11" zero cortex-a78ae
  qtest forbidden 1 'a forbidden outcome' "$q11" forbid sb.f@baseline
  qtest excluded 1 'is excluded' "$q10"

  # The generator, the engine and its kernels.
  (cd "$root" && lake build a64-atomics-gen > /dev/null) || { echo "litmus: build failed" >&2; exit 2; }
  "$root/.lake/build/bin/a64-atomics-gen" 1 "$work" > "$work/gen.log" 2>&1 || { cat "$work/gen.log"; exit 2; }
  python3 -I "$here/matrix.py" check "$here/matrix.txt" "$work/matrix.txt" || { echo "litmus: FAIL: the matrices differ"; exit 1; }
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
  [ -n "$cpus" ] || { echo "litmus: needs two CPUs" >&2; exit 2; }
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
      grep -qx -- "$m" <<< "$listed" || { echo "litmus: $qemu lists no model $m" >&2; exit 2; }
    done
  else
    [ "$mode" = qualify ] && { echo "litmus: qualify runs under QEMU only" >&2; exit 2; }
    env=native; mp_models=(native); sb_models=(native)
  fi
  # The engine's controls: a result record dropped, and one out of range (0x100), injected
  # after the kernels; then two kernel mutants of mp.sl@baseline: the reader's flag result with
  # bit 8 set (a 2-byte load returning 0x100), and the writer publishing 0.
  . "$here/lib.sh"
  for x in drop range; do
    case $x in drop) pat='no result record' ;; range) pat='outside {0, 1}' ;; esac
    st=0; on "${sb_models[0]}" "$work/litmus" -K 16 -n 64 -cpus "$cpus" -selftest $x sb_plain > /dev/null 2> "$work/selftest-$x.err" || st=$?
    if [ $st -eq 3 ] && grep -qF -- "$pat" "$work/selftest-$x.err"; then control "engine-$x" caught "$pat"
    else control "engine-$x" missed "exit $st: $(head -1 "$work/selftest-$x.err")"; fi
  done
  kn=$(awk '$1 == "mp.sl@baseline" { print NR - 1; exit }' "$work/litmus.txt")
  kmut() { # NAME FUNC TEST WIDTH PATTERN EDIT...: the engine must refuse the mutated kernel
    local name=$1 fn=$2 tst=$3 w=$4 pat=$5 d=$work/k-$1 st=0; shift 5
    mkdir -p "$d"
    atomics_mutate "$work/litmus.s" "$d/litmus.s" "$fn" "$@" || { control "$name" missed "the edit does not apply"; return; }
    { as --fatal-warnings -o "$d/litmus.o" "$d/litmus.s" &&
      gcc -O2 -Wall -Wextra -Werror -pthread -I"$work" -o "$d/litmus" "$here/litmus.c" "$d/litmus.o"; } ||
      { control "$name" missed "does not build"; return; }
    on "${sb_models[0]}" "$d/litmus" -K 64 -n 640 -cpus "$cpus" -w "$w" "$tst" > /dev/null 2> "$d/err" || st=$?
    if [ $st -eq 3 ] && grep -qF -- "$pat" "$d/err"; then control "$name" caught "$pat"
    else control "$name" missed "exit $st: $(head -1 "$d/err")"; fi
  }
  kmut kernel-result-0x100 "lxa_l${kn}_2_1" mp.sl@baseline 2 'outside {0, 1}' 'i/^\tstr x4, /1/\torr x4, x4, #0x100'
  kmut kernel-publish-0 "lxa_l${kn}_8_0" mp.sl@baseline 8 'not published' 's/^\tmovz x3, #1$/\tmovz x3, #0/1'
  [ $ctl_fail -eq 0 ] || { echo "litmus: FAIL: a negative control was not caught"; exit 1; }
  echo "litmus: $mode, $env, CPUs $cpus, MP $DEFAULT_CFG, SB $SB_CFG, budget $n / ${t}s; MP on ${mp_models[*]:-none}, SB on ${sb_models[*]}"
  IFS=, read -r -a want_features <<< "${LXA_A64_REQUIRE_CPU_FEATURES:-}"
  raw=$out/results.txt; plan=$out/plan.txt; : > "$raw"; : > "$plan"; : > "$out/ledger"
  fail=0
  # run_family FAMILY MODEL: every width's batch, with the tests whose path the model has.
  run_family() {
    local fam=$1 m=$2 hw lse rcpc w tests ctl knobs name path
    hw=$(on "$m" "$work/litmus" -hwcap)
    lse=$(awk '{ print $4 }' <<< "$hw"); rcpc=$(awk '{ print $6 }' <<< "$hw")
    echo "model $m $lse $rcpc" >> "$plan"
    if [ "$m" = native ]; then
      local feat has v f
      feat=$(grep -m1 '^Features' /proc/cpuinfo || true)
      for f in "atomics $lse" "lrcpc $rcpc"; do
        read -r name v <<< "$f"
        has=0; grep -qw "$name" <<< "$feat" && has=1
        [ "$has" = "$v" ] || { echo "litmus: FAIL: AT_HWCAP says $name $v, /proc/cpuinfo says $has"; fail=1; }
      done
      for f in ${want_features[@]+"${want_features[@]}"}; do
        case $f in atomics) v=$lse ;; lrcpc) v=$rcpc ;; *) echo "litmus: unknown feature $f" >&2; exit 2 ;; esac
        [ "$v" = 1 ] || { echo "litmus: FAIL: the CPU lacks $f, which LXA_A64_REQUIRE_CPU_FEATURES requires"; fail=1; }
      done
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
      for name in $ctl $tests; do echo "test $m $w $name" >> "$plan"; done
      # shellcheck disable=SC2086
      on "$m" "$work/litmus" $knobs -cpus "$cpus" -w "$w" -n "$n" -t "$t" -seed $(( (RANDOM << 15) | RANDOM )) \
        -label "$m" $ctl $tests >> "$raw" || { echo "litmus: FAIL: the engine failed ($fam, $m, width $w)"; exit 3; }
    done
  }
  for m in ${mp_models[@]+"${mp_models[@]}"}; do run_family mp "$m"; done
  for m in "${sb_models[@]}"; do run_family sb "$m"; done
  if [ "$mode" = qualify ]; then
    st=0; python3 -I "$work/decide.py" qualify "$qline" "$raw" "$plan" || st=$?
    [ $st -le 1 ] || exit $st
    exit 0
  fi
  st=0; python3 -I "$work/decide.py" decide "$env" "$records" "$raw" "$summary" "$out/ledger.decide" "$plan" || st=$?
  [ $st -le 1 ] || { echo "litmus: FAIL: the results are not evidence"; exit $st; }
  cat "$out/ledger.decide" >> "$out/ledger"
  [ $st -eq 0 ] || fail=1
  allow=no-lse,no-rcpc
  [ -z "$qemu" ] && [ ${#want_features[@]} -gt 0 ] && allow=""
  python3 -I "$here/matrix.py" join litmus "$out/ledger" --allow-skip "$allow" || fail=1
  # The litmus join refuses its ledger with a test's records removed, one repeated, one
  # without its evidence, and one without its control field.
  c1=$(awk '$2 == "litmus" && $5 == "done" { print $3; exit }' "$out/ledger")
  awk -v c="$c1" '$3 != c' "$out/ledger" > "$work/l-removed"
  awk -v c="$c1" '{ print } $3 == c && !d { print; d = 1 }' "$out/ledger" > "$work/l-dup"
  awk -v c="$c1" '$3 == c && $5 == "done" { NF = 5 } { print }' "$out/ledger" > "$work/l-noevidence"
  awk -v c="$c1" '$3 == c && $5 == "done" { NF = 6 } { print }' "$out/ledger" > "$work/l-nocontrol"
  for v in removed dup noevidence nocontrol; do
    if python3 -I "$here/matrix.py" join litmus "$work/l-$v" --allow-skip "$allow" > /dev/null; then
      control "litmus-join-$v" missed "$c1"
    else control "litmus-join-$v" caught "$c1"; fi
  done
  python3 -I "$here/matrix.py" claims "$records" litmus "$work/controls" || fail=1
  [ $ctl_fail -eq 0 ] || fail=1
  [ $fail -eq 0 ] && echo "litmus: OK" || echo "litmus: FAILED"
  exit $fail
fi

# The probes (sweep, pace): the standalone engine, the hand-written controls only.
limit=$(awk -v t="$LT" 'BEGIN { printf "%d", 10 * t + 120 }')
gcc -O2 -pthread -DLITMUS_STANDALONE -o "$out/litmus" "$here/litmus.c"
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
[ "$ncpu" -ge 2 ] || { echo "litmus: needs at least 2 CPUs (have $ncpu)" >&2; exit 2; }

results=$out/results.tsv
printf 'phase\trep\ttest\twidth\tcfg\tcpus\tn\trounds\t00\t01\t10\t11\trelaxed\tkind\n' > "$results"
# batch PHASE REP CPUS WIDTH "KNOBS" N T TEST...: runs one litmus invocation, appends its lines.
batch() {
  local phase=$1 rep=$2 cpus=$3 w=$4 knobs=$5 n=$6 t=$7; shift 7
  local seed=$(( (RANDOM << 15) | RANDOM ))
  local lines
  # shellcheck disable=SC2086
  if ! lines=$(timeout --foreground -k 5 "$limit" ${exec_prefix[@]+"${exec_prefix[@]}"} "$out/litmus" $knobs \
                 -cpus "$cpus" -w "$w" -n "$n" -t "$t" -seed "$seed" -label "$phase/$rep" "$@"); then
    echo "litmus: FAILED: $phase rep $rep cpus $cpus w $w $knobs: $*" >&2; exit 3
  fi
  printf '%s\n' "$lines" | python3 -I -c '
import sys, re
phase, rep, want = sys.argv[1], sys.argv[2], sys.argv[3:]
seen = []
for l in sys.stdin:
    m = re.match(r"LITMUS (\S+) w=(\d+) cfg=(\S+) cpus=(\S+) n=(\d+) rounds=(\d+) 00:(\d+) 01:(\d+) 10:(\d+) 11:(\d+) relaxed=(\d+) kind=(\S+)", l)
    if not m: sys.exit("litmus: unparsed line: " + l)
    g = m.groups(); test, n, bins = g[0], int(g[4]), [int(x) for x in g[6:10]]
    # The relaxed count is the MP 10 bin or the SB 00 bin, and the bins hold every instance.
    if sum(bins) != n or n == 0 or int(g[10]) != (bins[2] if test.startswith("mp") else bins[0]):
        sys.exit("litmus: inconsistent histogram: " + l)
    seen.append(test)
    print("\t".join([phase, rep] + list(g)))
if seen != want: sys.exit(f"litmus: the batch reported {seen}, not {want}")
' "$phase" "$rep" "$@" >> "$results" || exit 3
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
python3 -I - "$results" "$summary" "$mode" "$(cat "$out/chosen.txt")" <<'PY'
import sys, collections
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])][1:]
out, mode, chosen = open(sys.argv[2], 'w'), sys.argv[3], sys.argv[4]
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
bad = [r for r in rows if r[13] == 'forbidden' and int(r[12]) > 0]
w(); w('Forbidden outcomes in the sanity tests: ' + (', '.join(f'{r[2]} {r[4]} cpus {r[5]} w {r[3]}: {r[12]}' for r in bad) if bad else 'none'))
out.close()
print(open(sys.argv[2]).read())
sys.exit(1 if bad else 0)
PY
