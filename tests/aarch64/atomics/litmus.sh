#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 atomics litmus harness (milestone 20, step 20.20a; engine tests/aarch64/atomics/
# litmus.c, whose header gives the round protocol; kernels from tests/A64AtomicsGen.lean; every
# record and verdict in tests/aarch64/atomics/matrix.py):
#   tests/aarch64/atomics/litmus.sh quick OUTDIR      the gated run (CI's arm job, the local gate)
#   tests/aarch64/atomics/litmus.sh long OUTDIR       the same at the long budget (hand-dispatched)
#   tests/aarch64/atomics/litmus.sh qualify OUTDIR    whether this QEMU may gate store buffering
#   tests/aarch64/atomics/litmus.sh decide ENV RESULTS PLAN   the gating decision on results
#   tests/aarch64/atomics/litmus.sh sweep|pace OUTDIR the probes that chose the defaults
# natively on arm64, or with `PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT"`
# (docs/AARCH64-TOOLCHAIN.md): `gcc` and `as` under their native names, every program run under
# `${LXA_EXEC:-}`, each bounded by `timeout`, and every tool through lib.sh's `tool` (its exit
# status and verdict line checked, in a fresh directory), its output then validated whole by
# matrix.py's record layer.
#
# quick and long: the 40 gated tests (docs/ASM-aarch64.md, "The atomics harness": mp.sl, mp.xf and
# mp.f, the message-passing tests, and sb.sc, sb.x and sb.f, the store-buffering ones, at the flag
# widths 1, 2, 4 and 8 on their paths, their kernels the matrix rows' blocks) and their mutants (one
# ordering weakened or one barrier dropped), in batches per family, width and CPU: each batch runs
# first the family's controls (MP: mp_plain, mp_wfence, mp_rfence; SB: sb_plain), then the tests and
# mutants, all at the same configuration (LITMUS_CFG, every knob given, default the probes' choice
# below; SB with only its reader delay set to 0:0) and budget (quick: LITMUS_N instances or LITMUS_T
# seconds per test, default 1000000 and 1, or 100000 under QEMU; long: LITMUS_LONG_N and
# LITMUS_LONG_T, 20000000 and 30). Natively, on two CPUs (LITMUS_CPUS, default the first two of the
# affinity mask), every path must be available (AT_HWCAP, agreeing with /proc/cpuinfo), or its
# tests are recorded `skip no-lse`/`no-rcpc`, which LXA_A64_REQUIRE_CPU_FEATURES=atomics,lrcpc
# refuses. Under QEMU, MP runs on neoverse-n1, and SB on the models this QEMU version is qualified
# on (docs/ASM-aarch64.md's `Qualified QEMU (store buffering)` records, matched exactly on
# `--version`'s first line), or on neoverse-n1 if none; if the qualified models do not cover both
# LSE and LRCPC between them, SB runs on neoverse-n1 too, reporting only. The generated matrix must
# first pass the three-way matrix check. Before each width's batch, the engine's kernel probe
# (`litmus -check`) runs every test of the batch at the batch's configuration, and must report
# each one ok, echoing every knob it ran with, each the batch's (matrix.py litmus-check). Every batch's model,
# width, CPUs, configuration, seed and tests, the budget and each (family, model) are written to
# OUTDIR/plan.txt as it is scheduled; then `matrix.py litmus-decide` judges the results against
# it, writing the summary (OUTDIR/summary.md, appended to $GITHUB_STEP_SUMMARY by the CI step) and
# the ledger (each done carrying `n=<instances> control=<control>:<its relaxed count>`), which
# `matrix.py join litmus` must accept.
#
# decide (matrix.py litmus-decide; ENV `native` or `qemu:<version line>`): the plan and the
# results are records (matrix.py's header), and the results exactly the plan's batches; the plan
# must have exactly the (family, model) pairs decide derives from ENV and the records, as this
# script schedules them (natively `native` for both; under QEMU MP on neoverse-n1 and SB on the
# qualified models, or neoverse-n1, with neoverse-n1 added unless they cover LSE and LRCPC, each
# with its known features), and per pair exactly the (model, width, test) tuples the inventory
# requires there (the family's controls and every gated test on each path the model has, with
# its own mutants, at widths 1, 2, 4 and 8). QEMU 10.2.1 is excluded before any record or model is
# looked up (matched on a version boundary, so that 10.2.10 is not): it never gates. A batch's
# family is sensitive if its first control (mp_plain, sb_plain) observed its relaxed outcome. A
# forbidden outcome in a gated test fails where that test gates: natively, MP if its batch is
# sensitive and SB always; under a qualified QEMU on a qualified model, SB only. Elsewhere it is
# reported. A mutant's observation counts only if its batch is sensitive and, for MP, the control
# of its side observed (a reader's dropped acquire needs mp_wfence, a writer's dropped release
# mp_rfence); mutants are reported, never gated.
#
# qualify (under QEMU): sb_plain and every SB test, with its mutants, on each candidate model
# (cortex-a53, cortex-a72, cortex-a78ae) at the long budget; prints `QUALIFIES` with the record line
# to add (the candidates whose sb_plain observed in every one of its 4 batches, one per width) if
# the plan's models are the candidates (SB only), the plan is exactly the SB roster qualify derives
# itself, the results are the plan's, every result ran at least the long budget (20000000
# instances, 30 seconds), the kept candidates include an LSE and an LRCPC model, and no SB test
# showed a forbidden outcome, and `DOES NOT QUALIFY` otherwise; 10.2.1 never qualifies.
#
# Every diagnostic that can fail a run names its claim, `[claim ID]` (docs/ASM-aarch64.md, "The
# claims and their controls"). Every quick, long and qualify run generates into a fresh
# OUTDIR/work (removed first) and first runs the negative controls, each recorded with its
# diagnostic and printed `control NAME: caught`: the decision's (supplied results with a forbidden
# outcome must fail where they gate and pass, reported, where they do not; results and plans that
# are not evidence must be refused, each for its reason), qualify's, the probes' verdict's, the
# engine's own checks (its self-tests) and kernel mutants. `matrix.py claims ... pre-batch` then
# requires every control but those flagged `(after)` to have run and been caught by its own claim,
# before any batch runs, and so before qualify issues a record. After a quick or long run, decide
# must refuse the run's plan and results with the first SB model's batches removed, with one test
# or mutant removed, with a test added, and the litmus join its ledger with a record removed,
# repeated, or without its evidence; then `matrix.py claims` must find the claims table equal to
# the sources' ids and every control of litmus.sh caught by its own claim.
#
# sweep: the controls (mp_plain, mp_wfence, mp_rfence, sb_plain, at width 8) on CPUs 0 and 1,
# 5 times at the per-push budget, in each of 24 configurations (K 16, 256, 4096; order seq, shuf;
# stride 1, 31; warm-up none, rd; line 64, delay 0:0), and chooses one (matrix.py litmus-choose:
# both mp_plain and mp_wfence observed in the most repetitions; ties: the larger of their two
# totals' smaller, then the most repetitions in which sb_plain observed). It then runs 5 times on
# every pair of the first LITMUS_MAX_CPUS (default 4) available CPUs, and once at each width 1, 2,
# 4 and 8 with the forbidden-outcome sanity tests mp_rel_acq and sb_sc. pace: the first hosted run
# (50666811256) chose K 4096, shuf, stride 31, warm rd, where mp_wfence observed in 5 of 5 on CPUs
# 0,1 but only 1-4 of 5 on the other pairs and 0 of 1 at widths 2, 4 and 8: about 99.99% of its
# instances end 0,0, the reader running through all K instances before the fenced writer reaches
# them. pace slows the reader (the delay 0:d, d nops before each instance) at d = 0, 4, 16, 64 and
# 256, with mp_plain, mp_wfence and mp_rfence, 5 times each on CPUs 0,1 at the per-push budget, in
# LITMUS_CFG's configuration, chooses one as sweep does, then runs it 5 times on every CPU pair,
# and 5 times at each width with sb_plain and the sanity tests. The sanity tests run in two
# batches: MP's at the chosen configuration, SB's (sb_plain and sb_sc) at it undelayed, as every
# SB batch must (decide.sb-delay). The probes write OUTDIR/plan.txt,
# results.txt, summary.md and chosen.txt (matrix.py litmus-probe), and fail if a sanity test
# observed its forbidden outcome, or (exit 3) if the results are not the plan's or lack a sanity
# test at a width.
#
# Exit status: 0 on success, 1 on a gating failure (a forbidden outcome where it gates, a ledger
# that does not cover the 40 tests, a control not caught), 2 or 3 on a usage or harness failure
# or results that are not evidence.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
mode=${1:-}
usage() { echo "[harness] usage: $0 quick|long|qualify|sweep|pace OUTDIR, or $0 decide ENV RESULTS PLAN" >&2; exit 2; }
case "$mode" in quick|long|qualify|sweep|pace|decide) ;; *) usage ;; esac
. "$here/lib.sh"
mx() { python3 -I "$here/matrix.py" "$@"; }
# The defaults: the first hosted run's configuration (run 50666811256) with the pacing run's
# reader delay (run 50667283143); docs/ASM-aarch64.md records both. The reader delay is MP's: SB's
# two threads are symmetric, and run undelayed (a delayed thread would run after the other, as the
# MP reader ran before the fenced writer); only the delay is overridden.
# shellcheck disable=SC2086
CFG_MP=$(mx litmus-cfg ${LITMUS_CFG:--K 4096 -order shuf -stride 31 -warm rd -line 64 -delay 0:256})
CFG_SB=$(mx litmus-cfg $(mx litmus-knobs "$CFG_MP") --set delay=0:0)
records=$root/docs/ASM-aarch64.md
# The verdicts, each status with its own verdict line (lib.sh's vtool).
VDECIDE='0=^No gating failure\.$;4=^FAIL: \[claim decide\.gates\] '  # [relay] the verdict lines

if [ "$mode" = decide ]; then
  [ $# -eq 3 ] || [ $# -eq 4 ] || usage
  d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
  r=$(vtool "$d/v" "$VDECIDE;3=^FAIL: not evidence: " mx litmus-decide "$2" "$records" "$3" "${4:-}" "$d/v") ||  # [relay] its verdict lines
    { cat "$d/v/out"; echo "litmus: [harness] decide gave no verdict: $r"; exit 3; }
  cat "$d/v/out"
  st=$(cat "$d/v/status")
  [ "$st" != 4 ] || exit 1  # [relay] a gating failure, its diagnostic printed
  exit "$st"
fi

out=${2:-}
[ -n "$out" ] || usage
mkdir -p "$out"; out=$(cd "$out" && pwd)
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
# tagged FILE: FILE's first tagged lines (a diagnostic names its claim), on one line.
tagged() { grep -F '[claim' "$1" | head -4 | tr '\n' ' '; }
# A synthetic result's configuration, and the line: st_line TEST KIND RELAXED LABEL [ROUNDS
# [STOP]] (MP relaxed 1,0; SB 0,0): K 8, ROUNDS rounds (default 125: n = 1000), budget n:1000,t:1,
# stopped on STOP (n).
SCFG=K=8,order=seq,stride=1,warm=none,line=64,delay=0:0
st_line() {
  local t=$1 k=$2 r=$3 lab=$4 rounds=${5:-125} stop=${6:-n} o
  if [[ $t == mp* ]]; then o="00:0 01:0 10:$r 11:$((1000 - r))"; else o="00:$r 01:$((1000 - r)) 10:0 11:0"; fi
  echo "LITMUS $t w=8 cfg=$SCFG cpus=0,1 seed=1 n=1000 rounds=$rounds $o relaxed=$r kind=$k budget=n:1000,t:1 stop=$stop elapsed=0.010 label=$lab"
}
# refused NAME DIR WANT CMD...: a control whose tool run must end with a status in WANT, its
# diagnostic (stdout and stderr) naming the claim.
refused() {
  local name=$1 d=$2 want=$3 r; shift 3
  if r=$(tool "$d" "$want" '' "$@"); then control "$name" caught "exit $(cat "$d/status"): $(tagged "$d/out") $(tagged "$d/err")"
  else control "$name" missed "$r"; fi
}

if [ "$mode" = quick ] || [ "$mode" = long ] || [ "$mode" = qualify ]; then
  # A fresh work directory: nothing a previous run generated or built can stand in for this run's.
  work=$out/work; rm -rf "$work"; mkdir -p "$work"
  # The negative controls (docs/ASM-aarch64.md, "The claims and their controls"), each recorded
  # with its diagnostic for the claims check, which requires the claim's id in it.
  : > "$work/controls"
  control() { # NAME caught|missed DIAGNOSTIC
    printf '%s %s %s\n' "$1" "$2" "$(tr '\n' ' ' <<< "${3:-}")" >> "$work/controls"
    if [ "$2" = caught ]; then echo "litmus: control $1: caught (${3:-})" | cut -c1-220
    else echo "litmus: control $1: NOT CAUGHT (${3:-})" | cut -c1-260; ctl_fail=1; fi
  }
  ctl_fail=0
  # decide's controls, on synthetic results (a fixture's plan is its results' batches, checked as
  # a plan): with a forbidden outcome, they must fail where they gate (status 4 and the FAIL
  # line) and pass, reported, where they do not (0); results that are not evidence must be
  # refused (3), each for its reason.
  selftest() { # NAME WANT(fail|pass|refuse) ENV RECORDS PLAN LINES...
    local name=$1 want=$2 env=$3 rec=$4 plan=$5 f=$work/selftest-$1.txt d st; shift 5
    printf '%s\n' "$@" > "$f"
    d=$(tool "$work/st-$name" 0,3,4 '^(No gating failure\.|FAIL: )' mx litmus-fixture "$env" "$rec" "$f" ${plan:+"$plan"}) ||  # [relay] its verdict lines
      { control "decide-$name" missed "$d"; return; }
    st=$(cat "$work/st-$name/status"); d="exit $st: $(tagged "$work/st-$name/out")"
    if { [ "$want" = fail ] && [ "$st" = 4 ] && grep -q '^FAIL: \[claim decide.gates\]' "$work/st-$name/out"; } ||  # [relay] its verdict lines
       { [ "$want" = refuse ] && [ "$st" = 3 ]; } ||
       { [ "$want" = pass ] && [ "$st" = 0 ] && grep -q 'forbidden outcome 1 times' "$work/st-$name/out"; }; then
      control "decide-$name" caught "$d"
    else control "decide-$name" missed "want $want; $d"; fi
  }
  q11="qemu-aarch64 version 11.1.4"
  q10="qemu-aarch64 version 10.2.1 (Debian 1:10.2.1+ds-1ubuntu3.4)"
  q1010="qemu-aarch64 version 10.2.10"
  grep -qx "Qualified QEMU (store buffering): \"$q11\": .*cortex-a53.*" "$records" ||
    { echo "litmus: [harness] $records records no qualified \"$q11\" with cortex-a53"; exit 2; }
  # A record that (wrongly) qualifies 10.2.1 on cortex-a72: the exclusion must still hold. And
  # one that qualifies 10.2.10 on cortex-a53: 10.2.10 is not 10.2.1, so it gates.
  { cat "$records"; echo "Qualified QEMU (store buffering): \"$q10\": cortex-a72"; } > "$work/records-conflict.txt"
  { cat "$records"; echo "Qualified QEMU (store buffering): \"$q1010\": cortex-a53"; } > "$work/records-1010.txt"
  R=$records
  sb=("$(st_line sb_plain allowed 5 LABELX)" "$(st_line sb.sc@baseline forbidden 1 LABELX)")
  mpc() { st_line mp_plain allowed "$1" native; st_line mp_wfence allowed 0 native; st_line mp_rfence allowed 0 native; }
  selftest sb-native fail native "$R" "" "${sb[@]//LABELX/native}"
  selftest sb-qemu-qualified fail "qemu:$q11" "$R" "" "${sb[@]//LABELX/cortex-a53}"
  selftest sb-qemu-10 pass "qemu:$q10" "$R" "" "${sb[@]//LABELX/cortex-a53}"
  selftest sb-qemu-10-conflicting-record pass "qemu:$q10" "$work/records-conflict.txt" "" "${sb[@]//LABELX/cortex-a72}"
  selftest sb-qemu-10-2-10 fail "qemu:$q1010" "$work/records-1010.txt" "" "${sb[@]//LABELX/cortex-a53}"
  selftest sb-qemu-unqualified-model pass "qemu:$q11" "$R" "" "${sb[@]//LABELX/neoverse-n1}"
  mapfile -t mp0 < <(mpc 0); mapfile -t mp3 < <(mpc 3)
  selftest mp-insensitive pass native "$R" "" "${mp0[@]}" "$(st_line mp.sl@baseline forbidden 1 native)"
  selftest mp-sensitive fail native "$R" "" "${mp3[@]}" "$(st_line mp.sl@baseline forbidden 1 native)"
  # Not evidence: a line that does not parse (an extra field; a malformed elapsed time), an
  # inconsistent or short histogram, rounds that do not make n, a stop before the budget, the
  # same CPU twice, a configuration without all its knobs, a missing control, the controls after
  # a test, a duplicate, results that are not the plan's (another test, another budget, another
  # CPU pair), a relabelled kind, an unknown test and a mutant not of its test and path.
  selftest unparsed refuse native "$R" "" "$(st_line sb_plain allowed 5 native) extra"
  selftest elapsed refuse native "$R" "" "$(st_line sb_plain allowed 5 native | sed 's/elapsed=0.010/elapsed=1.2.3/')"
  selftest histogram-inconsistent refuse native "$R" "" "$(st_line sb_plain allowed 5 native)" \
    "$(st_line sb.sc@baseline forbidden 1 native | sed 's/relaxed=1/relaxed=0/')"
  selftest histogram-short refuse native "$R" "" "$(st_line sb_plain allowed 5 native)" \
    "$(st_line sb.sc@baseline forbidden 0 native | sed 's/01:1000/01:900/')"
  selftest rounds refuse native "$R" "" "$(st_line sb_plain allowed 5 native 124)"
  selftest stop-early refuse native "$R" "" "$(st_line sb_plain allowed 5 native 125 t)"
  selftest same-cpu refuse native "$R" "" "$(st_line sb_plain allowed 5 native | sed 's/cpus=0,1/cpus=0,0/')"
  selftest cfg-short refuse native "$R" "" "$(st_line sb_plain allowed 5 native | sed "s/cfg=$SCFG/cfg=K=8/")"
  # A configuration the engine refuses (stride 2 with K 8: not coprime, so no visiting order).
  selftest cfg-stride refuse native "$R" "" "$(st_line sb_plain allowed 5 native | sed "s/stride=1,/stride=2,/")"
  # CPUs the engine's cpu_set_t cannot hold (CPU_SETSIZE 1024).
  selftest cpus-range refuse native "$R" "" "$(st_line sb_plain allowed 5 native | sed 's/cpus=0,1/cpus=1024,1025/')"
  selftest mp-control-missing refuse native "$R" "" "${mp3[0]}" "${mp3[2]}" "$(st_line mp.sl@baseline forbidden 0 native)"
  selftest controls-last refuse native "$R" "" "$(st_line mp.sl@baseline forbidden 0 native)" "${mp3[@]}"
  selftest duplicate refuse native "$R" "" "${sb[@]//LABELX/native}" "${sb[1]//LABELX/native}"
  pl() { printf 'budget %s 1\nmodel sb native 1 1\nbatch sb native 8 %s %s 1 %s\n' "$1" "$2" "$SCFG" "$3"; }
  pl 1000 0,1 "sb_plain sb.sc@baseline sb.x@baseline" > "$work/plan-selftest"
  selftest not-the-plan refuse native "$R" "$work/plan-selftest" "${sb[@]//LABELX/native}"
  pl 2000 0,1 "sb_plain sb.sc@baseline" > "$work/plan-budget"
  selftest budget-plan refuse native "$R" "$work/plan-budget" "${sb[@]//LABELX/native}"
  pl 1000 2,3 "sb_plain sb.sc@baseline" > "$work/plan-cpus"
  selftest plan-cpus refuse native "$R" "$work/plan-cpus" "${sb[@]//LABELX/native}"
  # Plans that are not records: a test twice, a model twice, a second budget.
  { pl 1000 0,1 "sb_plain sb.sc@baseline"; echo "batch sb native 4 0,1 $SCFG 1 sb_plain sb.sc@baseline sb.sc@baseline"; } > "$work/plan-duptest"
  { pl 1000 0,1 "sb_plain sb.sc@baseline"; echo "model sb native 1 1"; } > "$work/plan-dupmodel"
  { pl 1000 0,1 "sb_plain sb.sc@baseline"; echo "budget 1000 1"; } > "$work/plan-dupbudget"
  for v in duptest dupmodel dupbudget; do
    selftest "plan-$v" refuse native "$R" "$work/plan-$v" "${sb[@]//LABELX/native}"
  done
  # SB results run with the reader delay (the MP configuration): both the plan and the results
  # agree on it, and the verdict must still refuse them.
  sbd=("${sb[@]//LABELX/native}"); sbd=("${sbd[@]//delay=0:0/delay=0:256}")
  selftest sb-delayed refuse native "$R" "" "${sbd[@]}"
  selftest kind-relabelled refuse native "$R" "" "$(st_line sb_plain allowed 5 native)" "$(st_line sb.sc@baseline allowed 1 native)"
  selftest kind-unknown refuse native "$R" "" "$(st_line sb_plain allowed 5 native)" "$(st_line sb.zz@baseline forbidden 1 native)"
  selftest extra-mutant refuse native "$R" "" "${mp3[@]}" "$(st_line 'mp.f@baseline~stlxr-stxr' mutant 0 native)"
  # The public verdict without a plan: refused (only the fixtures above may omit it).
  printf '%s\n' "${sb[@]//LABELX/native}" > "$work/noplan.txt"
  refused decide-noplan "$work/noplan" 3 "$here/litmus.sh" decide native "$work/noplan.txt"
  # The verdict wrapper refuses a verdict line that disagrees with its status (a gating failure's
  # line with status 0) and a contradicting second verdict line (the pass's and a gating
  # failure's, status 0); the lines spelt through a variable, so this file names no claim.
  fakev() { local st=${!#}; printf '%s\n' "${@:1:$#-1}"; return "$st"; }
  g=decide.gates
  if r=$(vtool "$work/vt" "$VDECIDE" fakev "FA""IL: [claim $g] synthetic" 0); then control tool-verdict-mismatch missed "accepted"
  else control tool-verdict-mismatch caught "$r"; fi
  if r=$(vtool "$work/vt" "$VDECIDE" fakev "No gating failure." "FA""IL: [claim $g] synthetic" 0); then control tool-verdict-two missed "accepted"
  else control tool-verdict-two caught "$r"; fi

  # qualify's controls, on synthetic plans and results for the three candidates (qgen.py: PLAN
  # RESULTS [plain-only] [drop TEST] [zero MODEL] [zero-width MODEL W] [forbid TEST] [drop-model
  # MODEL] [budget N] [extra] [delay] [misfeature] [stride]: extra adds sb.x@lse, a path it
  # lacks, to cortex-a53's batches; delay runs every batch with the reader delay 0:256;
  # misfeature records cortex-a78ae as measured without LSE and LRCPC; stride runs every batch at
  # stride 2, which the engine refuses with K 8).
  cat > "$work/qgen.py" <<'PY'
import sys
plan, res, cfg, opts = open(sys.argv[1], 'w'), open(sys.argv[2], 'w'), sys.argv[3], sys.argv[6:]
tests = {'0': sys.argv[4].split(), '1': sys.argv[5].split()}   # SB tests without, with LSE and LRCPC
arg = lambda k, i=1: opts[opts.index(k) + i] if k in opts else None
C = {'cortex-a53': '0', 'cortex-a72': '0', 'cortex-a78ae': '1'}
if 'delay' in opts: cfg = cfg.replace('delay=0:0', 'delay=0:256')
if 'stride' in opts: cfg = cfg.replace('stride=1,', 'stride=2,')
bn = int(arg('budget') or 20000000)
plan.write(f'budget {bn} 30\n')
for c, f in C.items():
    m = '0' if 'misfeature' in opts and c == 'cortex-a78ae' else f
    if arg('drop-model') != c: plan.write(f'model sb {c} {m} {m}\n')
for c, f in C.items():
    if arg('drop-model') == c: continue
    ts = [] if 'plain-only' in opts else tests[f] + (['sb.x@lse'] if 'extra' in opts and c == 'cortex-a53' else [])
    for w in (1, 2, 4, 8):
        plan.write(f'batch sb {c} {w} 0,1 {cfg} 1 ' + ' '.join(['sb_plain'] + ts) + '\n')
        for t in ['sb_plain'] + ts:
            if arg('drop') == t and c == 'cortex-a78ae' and w == 8: continue
            r0 = 5 if t == 'sb_plain' and arg('zero') != c and not (arg('zero-width') == c and arg('zero-width', 2) == str(w)) else 0
            if arg('forbid') == t: r0 = 1
            k = 'allowed' if t == 'sb_plain' else 'mutant' if '~' in t else 'forbidden'
            res.write(f'LITMUS {t} w={w} cfg={cfg} cpus=0,1 seed=1 n=1000 rounds=125 00:{r0} 01:{1000 - r0} 10:0 11:0 '
                      f'relaxed={r0} kind={k} budget=n:{bn},t:30 stop=t elapsed=30.500 label={c}\n')
PY
  sbtests=$(mx litmus-tests sb)
  sb0=$(tr ' ' '\n' <<< "$sbtests" | grep -v -e '@lse' -e '@rcpc' | tr '\n' ' ')
  qtest() { # NAME WANT-EXIT GREP QLINE QGEN-OPTS...
    local name=$1 want=$2 pat=$3 ql=$4 d=$work/q-$1 r; shift 4
    mkdir -p "$d.in"
    python3 -I "$work/qgen.py" "$d.in/plan" "$d.in/results" "$SCFG" "$sb0" "$sbtests" "$@"
    r=$(tool "$d" 0,3,4 '^(QUALIFIES: |DOES NOT QUALIFY: |FAIL: not evidence: )' mx litmus-qualify "$ql" "$d.in/results" "$d.in/plan") ||  # [relay] its verdict lines
      { control "qualify-$name" missed "$r"; return; }
    if [ "$(cat "$d/status")" = "$want" ] && grep -q -- "$pat" "$d/out"; then
      if [ "$name" = clean ]; then echo "litmus: qualify accepts complete, clean evidence"
      else control "qualify-$name" caught "exit $want: $(tagged "$d/out")"; fi
    elif [ "$name" = clean ]; then echo "litmus: FAIL: [harness] qualify rejects complete, clean evidence: $(tail -1 "$d/out")"; ctl_fail=1
    else control "qualify-$name" missed "exit $(cat "$d/status"), want $want: $(tail -1 "$d/out")"; fi
  }
  qtest clean 0 '^QUALIFIES: ' "$q11"
  qtest plan-short 3 'SB roster: missing' "$q11" plain-only
  qtest plan-extra 3 "SB roster: missing \[\], extra \[('cortex-a53', '1', 'sb.x@lse')" "$q11" extra
  qtest results-short 3 'but the plan has' "$q11" drop sb.x@lse
  qtest roster 3 'not the candidates' "$q11" drop-model cortex-a72
  qtest no-lse-model 4 'no kept model has LSE' "$q11" zero cortex-a78ae
  qtest sb-plain-width 0 'cortex-a53: sb_plain observed in 3 of 4 batches: .claim qualify.sb-plain. dropped' "$q11" zero-width cortex-a53 4
  qtest forbidden 4 'a forbidden outcome' "$q11" forbid sb.f@baseline
  qtest budget 4 'below the long budget' "$q11" budget 1000000
  qtest excluded 4 'is excluded' "$q10"
  qtest sb-delayed 3 'not undelayed' "$q11" delay
  qtest features 3 'measured cortex-a78ae as LSE, LRCPC' "$q11" misfeature
  qtest engine-stride 3 'breaks the engine rule stride' "$q11" stride
  qtest 10-2-10 0 '"qemu-aarch64 version 10.2.10" is not excluded' "$q1010"

  # The probes' verdict (sweep, pace), on synthetic sanity batches at every width, sb_sc's width
  # 8 with its forbidden outcome; the same without mp_rel_acq's width 1 (no verdict); and clean
  # ones run with the reader delay 0:256, SB's included (no verdict: decide.sb-delay).
  psan() { # NAME [short|delayed]: the sanity batches (short: without mp_rel_acq at width 1)
    local w r ts c=$SCFG
    [ "${2:-}" = delayed ] && c=${SCFG//delay=0:0/delay=0:256}
    echo "budget 1000 1" > "$work/$1.plan"; : > "$work/$1.txt"
    for w in 1 2 4 8; do
      r=0; [ $w = 8 ] && [ "${2:-}" != delayed ] && r=3
      ts="mp_rel_acq sb_sc"; [ "${2:-}" = short ] && [ $w = 1 ] && ts=sb_sc
      echo "batch probe p3/$w $w 0,1 $c 1 $ts" >> "$work/$1.plan"
      for x in $ts; do st_line "$x" forbidden $r "p3/$w" | sed "s/ w=8 / w=$w /; s/cfg=$SCFG/cfg=$c/" >> "$work/$1.txt"; done
    done
  }
  psan p-sanity; psan p-short short; psan p-delayed delayed
  if r=$(tool "$work/p-sanity" 4 '^Forbidden outcomes in the sanity tests: \[claim probe.sanity\]' mx litmus-probe \
           "$work/p-sanity.plan" "$work/p-sanity.txt" "$work/p-sanity.sum" sweep -); then
    control probe-sanity caught "$(tagged "$work/p-sanity/out")"
  else control probe-sanity missed "$r"; fi
  refused probe-coverage "$work/p-short" 3 mx litmus-probe "$work/p-short.plan" "$work/p-short.txt" "$work/p-short.sum" sweep -
  refused probe-sb-delayed "$work/p-delayed" 3 mx litmus-probe "$work/p-delayed.plan" "$work/p-delayed.txt" "$work/p-delayed.sum" pace -

  # The generator, the engine and its kernels.
  (cd "$root" && lake build a64-atomics-gen > /dev/null) || { echo "litmus: [harness] build failed" >&2; exit 2; }
  "$root/.lake/build/bin/a64-atomics-gen" 1 "$work" > "$work/gen.log" 2>&1 || { cat "$work/gen.log"; exit 2; }  # [relay] its diagnostic
  for f in matrix.txt litmus.s litmus_table.h litmus.txt; do
    [ -s "$work/$f" ] || { echo "litmus: [harness] the generator wrote no $f" >&2; exit 2; }
  done
  mx check "$here/matrix.txt" "$work/matrix.txt" || { echo "litmus: FAIL: [relay] the matrices differ"; exit 1; }
  as --fatal-warnings -o "$work/litmus.o" "$work/litmus.s"
  mx litmus-rules-h > "$work/litmus_rules.h"   # the engine rules' one source (matrix.py's)
  gcc -O2 -Wall -Wextra -Werror -pthread -I"$work" -o "$work/litmus" "$here/litmus.c" "$work/litmus.o"
  {
    echo "uname: $(uname -a)"
    echo "gcc: $(gcc --version | head -1)"
    if [ -n "$qemu" ]; then echo "exec: ${LXA_EXEC} ($("$qemu" --version | head -1))"; fi
    echo "nproc: $(nproc)"
  } | tee "$out/versions.txt"
  # on MODEL PROGRAM ARGS...: run under LXA_EXEC (with -cpu MODEL under QEMU), bounded.
  on() {
    local m=$1; shift
    if [ "$m" = native ]; then timeout --foreground -k 5 "$limit" ${exec_prefix[@]+"${exec_prefix[@]}"} "$@"
    else timeout --foreground -k 5 "$limit" "${exec_prefix[@]}" -cpu "$m" "$@"; fi
  }
  # hwcap MODEL: the engine's `# hwcap atomics A lrcpc R` on MODEL, as "A R".
  hwcap() {
    tool "$work/hwcap" 0 '^# hwcap atomics [01] lrcpc [01]$' on "$1" "$work/litmus" -hwcap > /dev/null ||
      { echo "litmus: [harness] the engine's hwcap on $1" >&2; exit 3; }
    awk '{ print $4, $6 }' "$work/hwcap/out"
  }
  limit=600
  cpus=${LITMUS_CPUS:-$(python3 -I -c 'import os; a = sorted(os.sched_getaffinity(0)); print(f"{a[0]},{a[1]}" if len(a) > 1 else "")')}
  [ -n "$cpus" ] || { echo "litmus: [harness] needs two CPUs" >&2; exit 2; }
  if [ "$mode" = quick ]; then n=$N; t=$T; else n=$LN; t=$LT; fi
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
        hw=$(hwcap "$m") || exit 3  # [relay] hwcap's diagnostic
        read -r l r <<< "$hw"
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
  # The engine's controls (its self-tests, each refused with status 3 and its claim): a result
  # record dropped, one out of range (0x100), injected after the kernels, a visiting order that
  # is not a permutation, each worker expecting another CPU, a location left 1 by the reset, and
  # (the kernel probe's bins and pairing passes) a tally with r0 and r1 swapped, and ones pairing
  # each instance's r0 with the r1 of the next instance, of the one visited at its index, and of
  # its neighbour (i ^ 1), one incrementing the 01 and 11 counters in each other's place while
  # recording the right bin (the probe's uniform passes), kernels walking the probe's fixed
  # order whatever the visiting order (its scheduled pass), a visiting order drawn without its
  # stride (the probe's known answer), a tally pairing r0 of instance i with the r1 of
  # visit[visit[i]] (the fixed order is its own inverse: only the scheduled order's tally passes
  # show it), and one counting a 00 as 11 once it has seen a 11, recording the right bin (the
  # mixed passes' histograms), and visiting orders drawn with the requested seed ignored (at
  # seed 7) or from a stream that never advances (the probe's two reference draws).
  for x in drop range perm cpu reset bins pair visitpair swap hist sched stride visit2 hist2 seedless stuck; do
    ck=(); case $x in bins|pair|visitpair|swap|hist|sched|stride|visit2|hist2|stuck) ck=(-check) ;; seedless) ck=(-check -seed 7) ;; esac
    refused "engine-$x" "$work/e-$x" 3 on "${sb_models[0]}" "$work/litmus" "${ck[@]}" -K 20 -n 80 -cpus "$cpus" -selftest $x sb_plain
  done
  # A tally whose index is narrowed to 8 bits, which only a probe at the batch's K (above 256)
  # shows: the kernel probe runs at the batch's configuration.
  # shellcheck disable=SC2046
  refused engine-narrow "$work/e-narrow" 3 on "${sb_models[0]}" "$work/litmus" -check $(mx litmus-knobs "$CFG_SB") -cpus "$cpus" -selftest narrow sb_plain
  # Kernel mutants of mp.sl@baseline: the reader's 2-byte flag result with bit 8 set (a 2-byte
  # load returning 0x100), the writer publishing 0, the reader recording its flag in the data's
  # slot (the kernel probe), its 2-byte flag load narrowed to a byte (the probe), and the reader
  # walking the instances in its own order (K - 1 down to 0), not the visiting order's (its order
  # record: in the probe and in a batch).
  kn=$(awk '$1 == "mp.sl@baseline" { print NR - 1; exit }' "$work/litmus.txt")
  kmut() { # NAME FUNC TEST WIDTH batch|check EDIT...: the engine must refuse the mutated kernel
    local name=$1 fn=$2 tst=$3 w=$4 how=$5 d=$work/k-$1 ck=(); shift 5
    mkdir -p "$d.src"
    [ "$how" = check ] && ck=(-check)
    atomics_mutate "$work/litmus.s" "$d.src/litmus.s" "$fn" "$@" || { control "$name" missed "the edit does not apply"; return; }
    { as --fatal-warnings -o "$d.src/litmus.o" "$d.src/litmus.s" &&
      gcc -O2 -Wall -Wextra -Werror -pthread -I"$work" -o "$d.src/litmus" "$here/litmus.c" "$d.src/litmus.o"; } ||
      { control "$name" missed "does not build"; return; }
    refused "$name" "$d" 3 on "${sb_models[0]}" "$d.src/litmus" "${ck[@]}" -K 60 -n 600 -cpus "$cpus" -w "$w" "$tst"
  }
  kmut kernel-result-0x100 "lxa_l${kn}_2_1" mp.sl@baseline 2 batch 'i/^\tstr x4, /1/\torr x4, x4, #0x100'
  kmut kernel-publish-0 "lxa_l${kn}_8_0" mp.sl@baseline 8 batch 's/^\tldr x3, \[x11\], #8$/\tmovz x3, #0/1'
  kmut kernel-misroute "lxa_l${kn}_8_1" mp.sl@baseline 8 check 's/^\tstr x11, \[x24/\tstr x4, [x24/1'
  kmut kernel-narrow "lxa_l${kn}_2_1" mp.sl@baseline 2 check 's/^\tldarh (w\d+), /\tldarb \1, /1'
  kmut kernel-sequential "lxa_l${kn}_8_1" mp.sl@baseline 8 check 's/^\tldr x26, \[x21\], #8$/\tsub x26, x22, #1/1'
  kmut kernel-sequential-run "lxa_l${kn}_8_1" mp.sl@baseline 8 batch 's/^\tldr x26, \[x21\], #8$/\tsub x26, x22, #1/1'
  # The writer storing at instance K - 1 - j at its step j (both addresses), while its order
  # record still names visit[j]: only the probe's step-distinct stored values show it.
  # The reader loading both locations, and recording both results, at instance K - 1 - j at its
  # step j, its order record still naming visit[j]; and an SB thread loading the other location
  # and recording its result the same way: only the probe's aliased access pass shows them.
  kmut kernel-raddr "lxa_l${kn}_8_1" mp.sl@baseline 8 check 's/^\tldr x1, \[x19, x26, lsl #3\]$/\tsub x10, x22, #1\n\tldr x1, [x19, x10, lsl #3]/1' \
    's/^\tldr x9, \[x20, x26, lsl #3\]$/\tldr x9, [x20, x10, lsl #3]/1' 's/^\tstr x4, \[x23, x26, lsl #3\]$/\tstr x4, [x23, x10, lsl #3]/1' \
    's/^\tstr x11, \[x24, x26, lsl #3\]$/\tstr x11, [x24, x10, lsl #3]/1'
  ks=$(awk '$1 == "sb.sc@baseline" { print NR - 1; exit }' "$work/litmus.txt")
  kmut kernel-sb-raddr "lxa_l${ks}_8_0" sb.sc@baseline 8 check 's/^\tldr x10, \[x20, x26, lsl #3\]$/\tsub x9, x22, #1\n\tldr x10, [x20, x9, lsl #3]/1' \
    's/^\tstr x12, \[x23, x26, lsl #3\]$/\tstr x12, [x23, x9, lsl #3]/1'
  kmut kernel-waddr "lxa_l${kn}_8_0" mp.sl@baseline 8 check 's/^\tldr x9, \[x19, x26, lsl #3\]$/\tsub x10, x22, #1\n\tldr x9, [x19, x10, lsl #3]/1' \
    's/^\tldr x1, \[x20, x26, lsl #3\]$/\tldr x1, [x20, x10, lsl #3]/1'
  # A probe report with one test's record missing must be refused, and so must one whose engine
  # ran at another K than the batch's (1024, or 2048 if the batch's is 1024).
  printf 'CHECK mp_plain w=8 cfg=%s cpus=%s seed=7 ok\nCHECK mp_rfence w=8 cfg=%s cpus=%s seed=7 ok\n' "$CFG_MP" "$cpus" "$CFG_MP" "$cpus" > "$work/check-short.out"
  refused probe-records "$work/check-short" 3 mx litmus-check "$work/check-short.out" 8 "$CFG_MP" "$cpus" 7 mp_plain mp_wfence mp_rfence
  kk=1024; [[ $CFG_MP == K=1024,* ]] && kk=2048
  # shellcheck disable=SC2046
  kcfg=$(mx litmus-cfg $(mx litmus-knobs "$CFG_MP") --set K=$kk)
  printf 'CHECK mp_plain w=8 cfg=%s cpus=%s seed=7 ok\n' "$kcfg" "$cpus" > "$work/check-k.out"
  refused probe-knobs "$work/check-k" 3 mx litmus-check "$work/check-k.out" 8 "$CFG_MP" "$cpus" 7 mp_plain
  # ... and one whose engine ran at another seed than the batch's (so on other locations, in
  # another visiting order).
  printf 'CHECK mp_plain w=8 cfg=%s cpus=%s seed=1 ok\n' "$CFG_MP" "$cpus" > "$work/check-seed.out"
  refused probe-seed "$work/check-seed" 3 mx litmus-check "$work/check-seed.out" 8 "$CFG_MP" "$cpus" 7 mp_plain
  [ $ctl_fail -eq 0 ] || { echo "litmus: FAIL: [relay] a negative control was not caught (above)"; exit 1; }
  # Before any verdict (qualify's record included): every control but those that run after the
  # batches (flagged `(after)` in the table) ran and was caught by its own claim.
  mx claims "$records" litmus "$work/controls" pre-batch > "$work/claims-early.out" ||
    { cat "$work/claims-early.out"; echo "litmus: FAIL: [relay] the controls are not caught by their claims (above)"; exit 1; }
  echo "litmus: $mode, $env, CPUs $cpus, MP $CFG_MP, SB $CFG_SB, budget $n / ${t}s; MP on ${mp_models[*]:-none}, SB on ${sb_models[*]}"
  IFS=, read -r -a want_features <<< "${LXA_A64_REQUIRE_CPU_FEATURES:-}"
  raw=$out/results.txt; plan=$out/plan.txt; : > "$raw"; : > "$out/ledger"
  echo "budget $n $t" > "$plan"
  fail=0
  # run_family FAMILY MODEL: every width's kernel probe and batch, with the tests whose path the
  # model has, each batch written to the plan before it runs.
  run_family() {
    local fam=$1 m=$2 hw lse rcpc w tests="" ctl cfg name path d seed
    hw=$(hwcap "$m") || exit 3  # [relay] hwcap's diagnostic
    read -r lse rcpc <<< "$hw"
    echo "model $fam $m $lse $rcpc" >> "$plan"
    if [ "$m" = native ]; then
      d=$(atomics_features "$lse" "$rcpc" "$(grep -m1 '^Features' /proc/cpuinfo || true)" ${want_features[@]+"${want_features[@]}"}) ||
        { echo "litmus: FAIL: $d"; fail=1; }  # [relay] lib.sh's diagnostic
    fi
    if [ "$fam" = mp ]; then ctl="mp_plain mp_wfence mp_rfence"; cfg=$CFG_MP; else ctl=sb_plain; cfg=$CFG_SB; fi
    for name in $(mx litmus-tests "$fam"); do
      path=${name#*@}; path=${path%%~*}
      if { [ "$path" = lse ] && [ "$lse" != 1 ]; } || { [ "$path" = rcpc ] && [ "$rcpc" != 1 ]; }; then
        [[ $name == *~* ]] || for w in 1 2 4 8; do echo "RUN litmus ${name%@*}@$w@$path $m skip no-$path" >> "$out/ledger"; done
        continue
      fi
      tests="$tests $name"
    done
    for w in 1 2 4 8; do
      # The kernel probe at the batch's own configuration and seed (one seed, in the plan, shared
      # by the probe and the batch), so that it runs at the batch's K, on its placement, in its
      # first round's visiting order too.
      seed=$(( (RANDOM << 15) | RANDOM ))
      # shellcheck disable=SC2046,SC2086
      d=$(tool "$work/check-$fam-$m-$w" 0 '' on "$m" "$work/litmus" -check $(mx litmus-knobs "$cfg") -cpus "$cpus" -w "$w" -seed "$seed" $ctl $tests) ||
        { echo "litmus: FAIL: the kernel probe ($fam, $m, width $w): $d $(tagged "$work/check-$fam-$m-$w/err")"; exit 3; }  # [relay] tagged
      # shellcheck disable=SC2086
      d=$(mx litmus-check "$work/check-$fam-$m-$w/out" "$w" "$cfg" "$cpus" "$seed" $ctl $tests) || { echo "litmus: FAIL: $m: $d"; exit 3; }  # [relay] tagged
      echo "batch $fam $m $w $cpus $cfg $seed $ctl$tests" >> "$plan"
      # shellcheck disable=SC2046,SC2086
      d=$(tool "$work/batch-$fam-$m-$w" 0 '' on "$m" "$work/litmus" $(mx litmus-knobs "$cfg") -cpus "$cpus" -w "$w" -n "$n" -t "$t" \
            -seed "$seed" -label "$m" $ctl $tests) ||
        { echo "litmus: FAIL: the engine ($fam, $m, width $w): $d $(tagged "$work/batch-$fam-$m-$w/err")"; exit 3; }  # [relay] tagged
      cat "$work/batch-$fam-$m-$w/out" >> "$raw"
    done
  }
  for m in ${mp_models[@]+"${mp_models[@]}"}; do run_family mp "$m"; done
  for m in "${sb_models[@]}"; do run_family sb "$m"; done
  if [ "$mode" = qualify ]; then
    # A verdict is status 0 with its QUALIFIES line or 4 with its DOES NOT QUALIFY line; anything
    # else (a crash, results that are not evidence, a line that disagrees) is not one.
    r=$(vtool "$work/qualify" '0=^QUALIFIES: ;4=^DOES NOT QUALIFY: ' mx litmus-qualify "$qline" "$raw" "$plan") ||
      { cat "$work/qualify/out"; echo "litmus: [harness] qualify gave no verdict: $r"; exit 3; }
    cp "$work/qualify/out" "$out/qualify.out"; cat "$out/qualify.out"
    exit 0
  fi
  # The verdict, in the fresh work directory: status 0 with `No gating failure.` or 4 with its
  # FAIL lines; its summary and ledger are this run's.
  vd=$work/decide
  r=$(vtool "$vd" "$VDECIDE" mx litmus-decide "$env" "$records" "$raw" "$plan" "$vd") ||
    { cat "$vd/out"; echo "litmus: [relay] the results are not evidence, or decide gave no verdict: $r"; exit 3; }
  st=$(cat "$vd/status")
  cat "$vd/out"
  cp "$vd"/summary.md "$out/summary.md"
  cat "$vd/ledger" >> "$out/ledger"
  [ "$st" = 0 ] || fail=1
  allow=no-lse,no-rcpc
  [ -z "$qemu" ] && [ ${#want_features[@]} -gt 0 ] && allow=""
  mx join litmus "$out/ledger" --allow-skip "$allow" || fail=1  # [relay] the join's diagnostics
  # The roster: the run's plan and results must be refused without the first SB model (its
  # model record and batches), without the width-8 sb.sc@baseline on it, without that test's
  # mutant, and with a test added (sb.sc@baseline twice in one batch is a duplicate, so the
  # extra is sb.x@lse on a model whose paths lack it, or else w=8's sb.f@baseline repeated at the
  # end of the batch: either way not the roster).
  m1=$(awk '$1 == "model" && $2 == "sb" { print $3; exit }' "$plan")
  awk -v m="$m1" '!(($1 == "model" || $1 == "batch") && $2 == "sb" && $3 == m)' "$plan" > "$work/plan-nomodel"
  awk -v l="label=$m1" '!($2 ~ /^sb/ && $NF == l)' "$raw" > "$work/results-nomodel"
  # drop_test TEST: the plan and the results without TEST at width 8 on m1.
  drop_test() {
    awk -v m="$m1" -v x="$1" '$1 == "batch" && $2 == "sb" && $3 == m && $4 == 8 { s = ""; for (i = 1; i <= NF; i++) if ($i != x) s = s (s == "" ? "" : " ") $i; $0 = s } { print }' "$plan"
  }
  drop_test sb.sc@baseline > "$work/plan-notuple"
  awk -v l="label=$m1" '!($2 == "sb.sc@baseline" && $3 == "w=8" && $NF == l)' "$raw" > "$work/results-notuple"
  drop_test sb.sc@baseline~ldar-ldr > "$work/plan-nomutant"
  awk -v l="label=$m1" '!($2 == "sb.sc@baseline~ldar-ldr" && $3 == "w=8" && $NF == l)' "$raw" > "$work/results-nomutant"
  # ... and with more than the roster: sb.x@lse added to m1's width-8 batch if m1 lacks LSE, or
  # else (every SB test is required there) a model the run does not schedule, with a batch.
  awk -v m="$m1" '$1 == "batch" && $2 == "sb" && $3 == m && $4 == 8 && $0 !~ / sb\.x@lse( |$)/ { $0 = $0 " sb.x@lse"; x = 1 }
    { print } END { if (!x) { print "model sb cortex-a55 0 0"; print "batch sb cortex-a55 8 0,1 '"$CFG_SB"' 1 sb_plain" } }' "$plan" > "$work/plan-extra"
  cp "$raw" "$work/results-extra"
  for v in nomodel:decide-roster notuple:decide-roster-tuple nomutant:decide-roster-mutant extra:decide-roster-extra; do
    refused "${v#*:}" "$work/r-${v%%:*}" 3 mx litmus-decide "$env" "$records" "$work/results-${v%%:*}" "$work/plan-${v%%:*}" "$work/r-${v%%:*}"
  done
  # The litmus join refuses its ledger with a test's records removed, one repeated, one without
  # its evidence, and one without its control's count.
  c1=$(awk '$2 == "litmus" && $5 == "done" { print $3; exit }' "$out/ledger")
  awk -v c="$c1" '$3 != c' "$out/ledger" > "$work/l-removed"
  awk -v c="$c1" '{ print } $3 == c && !d { print; d = 1 }' "$out/ledger" > "$work/l-dup"
  awk -v c="$c1" '$3 == c && $5 == "done" { NF = 5 } { print }' "$out/ledger" > "$work/l-noevidence"
  awk -v c="$c1" '$3 == c && $5 == "done" { NF = 6 } { print }' "$out/ledger" > "$work/l-nocontrol"
  awk -v c="$c1" '$3 == c && $5 == "done" { sub(/^control=(mp|sb)_plain/, "control=" (c ~ /^mp/ ? "sb" : "mp") "_plain", $7) } { print }' "$out/ledger" > "$work/l-othercontrol"
  for v in removed dup noevidence nocontrol othercontrol; do
    refused "litmus-join-$v" "$work/j-$v" 3,4 mx join litmus "$work/l-$v" --allow-skip "$allow"
  done
  mx claims "$records" litmus "$work/controls" || fail=1  # [relay] its diagnostics
  [ $ctl_fail -eq 0 ] || fail=1
  [ $fail -eq 0 ] && echo "litmus: OK" || echo "litmus: FAILED"
  exit $fail
fi

# The probes (sweep, pace): the standalone engine, the hand-written controls only, judged by
# matrix.py's litmus-choose and litmus-probe on the plan and results.
limit=$(awk -v t="$LT" 'BEGIN { printf "%d", 10 * t + 120 }')
mx litmus-rules-h > "$out/litmus_rules.h"
gcc -O2 -pthread -DLITMUS_STANDALONE -I"$out" -o "$out/litmus" "$here/litmus.c"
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

plan=$out/plan.txt results=$out/results.txt summary=$out/summary.md
echo "budget $N $T" > "$plan"; : > "$results"
# batch PHASE REP CPUS WIDTH CFG TEST...: one engine invocation, scheduled in the plan (labelled
# PHASE/I, I counting every batch), its results appended.
nb=0
batch() {
  local phase=$1 rep=$2 cpus=$3 w=$4 cfg=$5 d seed=$(( (RANDOM << 15) | RANDOM )); shift 5
  nb=$((nb + 1))
  echo "batch probe $phase/$nb $w $cpus $cfg $seed $*" >> "$plan"
  # shellcheck disable=SC2046
  d=$(tool "$out/run" 0 '' timeout --foreground -k 5 "$limit" ${exec_prefix[@]+"${exec_prefix[@]}"} "$out/litmus" $(mx litmus-knobs "$cfg") \
        -cpus "$cpus" -w "$w" -n "$N" -t "$T" -seed "$seed" -label "$phase/$nb" "$@") ||
    { echo "litmus: FAILED: $phase rep $rep cpus $cpus w $w $cfg: $* $d $(tail -1 "$out/run/err")" >&2; exit 3; }  # [relay] the engine's diagnostic
  cat "$out/run/out" >> "$results"
}
# choose PHASE: the chosen configuration among PHASE's (matrix.py litmus-choose), as "REPS CFG".
choose() { mx litmus-choose "$plan" "$results" "$1" || exit 3; }  # [relay] its diagnostic
CONTROLS="mp_plain mp_wfence mp_rfence sb_plain"
# sanity PHASE REP W CFG: the sanity tests at width W, on CPUs 0,1: MP's (with its controls) at CFG,
# SB's (with sb_plain) at CFG undelayed, as every SB batch runs (matrix.py: decide.sb-delay).
sanity() {
  batch "$1" "$2" 0,1 "$3" "$4" mp_plain mp_wfence mp_rfence mp_rel_acq
  # shellcheck disable=SC2046
  batch "$1" "$2" 0,1 "$3" "$(mx litmus-cfg $(mx litmus-knobs "$4") --set delay=0:0)" sb_plain sb_sc
}
if [ "$mode" = sweep ]; then
  echo "=== phase 1: 24 configurations x 5 repetitions, the controls at width 8, CPUs 0,1, budget $N / ${T}s"
  for K in 16 256 4096; do for order in seq shuf; do for stride in 1 31; do for warm in none rd; do
    for rep in 1 2 3 4 5; do
      batch p1 "$rep" 0,1 8 "K=$K,order=$order,stride=$stride,warm=$warm,line=64,delay=0:0" $CONTROLS
    done
  done; done; done; done
  read -r reps_ok cfg <<< "$(choose p1)"
  echo "$cfg" > "$out/chosen.txt"
  echo "=== chosen: $cfg (both MP controls observed in $reps_ok of 5 repetitions)"
  echo "=== phase 2: the chosen configuration on every CPU pair, 5 repetitions; widths 1, 2, 4; sanity tests"
  for a in $(seq 0 $((ncpu - 1))); do for b in $(seq $((a + 1)) $((ncpu - 1))); do
    for rep in 1 2 3 4 5; do batch p2 "$rep" "$a,$b" 8 "$cfg" $CONTROLS; done
  done; done
  for w in 1 2 4 8; do sanity p3 1 "$w" "$cfg"; done
elif [ "$mode" = pace ]; then
  echo "=== pace 1: $CFG_MP with the reader delay 0, 4, 16, 64, 256 x 5 repetitions, CPUs 0,1, budget $N / ${T}s"
  for d in 0 4 16 64 256; do for rep in 1 2 3 4 5; do
    # shellcheck disable=SC2046
    batch q1 "$rep" 0,1 8 "$(mx litmus-cfg $(mx litmus-knobs "$CFG_MP") --set delay=0:$d)" mp_plain mp_wfence mp_rfence
  done; done
  read -r reps_ok cfg <<< "$(choose q1)"
  echo "$cfg" > "$out/chosen.txt"
  echo "=== chosen: $cfg (both MP controls observed in $reps_ok of 5 repetitions)"
  echo "=== pace 2: every CPU pair, 5 repetitions; pace 3: every width, 5 repetitions, with sb_plain and the sanity tests (SB undelayed)"
  for a in $(seq 0 $((ncpu - 1))); do for b in $(seq $((a + 1)) $((ncpu - 1))); do
    for rep in 1 2 3 4 5; do batch q2 "$rep" "$a,$b" 8 "$cfg" mp_plain mp_wfence mp_rfence; done
  done; done
  for w in 1 2 4 8; do for rep in 1 2 3 4 5; do
    sanity q3 "$rep" "$w" "$cfg"
  done; done
fi

# The summary, and the sanity verdict: a forbidden outcome in mp_rel_acq or sb_sc fails (status 4
# and its claim), none passes (0 and `none`); anything else is no verdict.
r=$(vtool "$out/verdict" '0=^Forbidden outcomes in the sanity tests: none$;4=^Forbidden outcomes in the sanity tests: \[claim probe\.sanity\]' \
      mx litmus-probe "$plan" "$results" "$summary" "$mode" "$(cat "$out/chosen.txt")") ||
  { cat "$out/verdict/out"; echo "litmus: [harness] litmus-probe gave no verdict: $r"; exit 3; }
cat "$out/verdict/out"
[ "$(cat "$out/verdict/status")" != 4 ] || exit 1  # [relay] a forbidden sanity outcome, its diagnostic printed
