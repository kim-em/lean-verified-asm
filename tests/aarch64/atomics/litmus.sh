#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 atomics litmus harness (milestone 20, step 20.20a; engine tests/aarch64/atomics/
# litmus.c, whose header gives the round protocol):
#   tests/aarch64/atomics/litmus.sh sweep OUTDIR    the sensitivity sweep (the first hosted run)
#   tests/aarch64/atomics/litmus.sh pace OUTDIR     the pacing sweep (the second hosted run)
#   tests/aarch64/atomics/litmus.sh long OUTDIR     the chosen configuration at the long budget
# natively on arm64, or with `PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT"`
# (docs/AARCH64-TOOLCHAIN.md): `gcc` under its native name, every program run under
# `${LXA_EXEC:-}`, each bounded by `timeout`.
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
# long: the configuration in LITMUS_CFG (default: the built-in defaults below), 5 times at the
# long budget, on CPUs 0 and 1.
#
# OUTDIR gets results.tsv (one line per batch), summary.md (the job summary) and the chosen
# configuration (chosen.txt). The per-push budget is LITMUS_N instances or LITMUS_T seconds per
# batch (default 1000000 and 1); the long budget LITMUS_LONG_N and LITMUS_LONG_T (20000000, 30).
# Exits 0 when every batch ran (whatever it observed; this mode reports, it does not gate), 1 if
# a forbidden-outcome sanity test observed its forbidden outcome, 2 or 3 on a usage or harness
# failure.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mode=${1:-}; out=${2:-}
case "$mode" in sweep|pace|long) ;; *) echo "usage: $0 sweep|pace|long OUTDIR" >&2; exit 2 ;; esac
[ -n "$out" ] || { echo "usage: $0 sweep|pace|long OUTDIR" >&2; exit 2; }
mkdir -p "$out"; out=$(cd "$out" && pwd)
read -r -a exec_prefix <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "litmus: on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)" >&2
  exit 2
fi
N=${LITMUS_N:-1000000}; T=${LITMUS_T:-1}
LN=${LITMUS_LONG_N:-20000000}; LT=${LITMUS_LONG_T:-30}
# The defaults: the first hosted run's configuration (run 50666811256) with the pacing run's
# reader delay (run 50667283143); docs/ASM-aarch64.md records both.
DEFAULT_CFG=${LITMUS_CFG:-"-K 4096 -order shuf -stride 31 -warm rd -delay 0:256"}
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
  if ! lines=$(timeout --foreground -k 5 "$limit" "${exec_prefix[@]}" "$out/litmus" $knobs \
                 -cpus "$cpus" -w "$w" -n "$n" -t "$t" -seed "$seed" -label "$phase/$rep" "$@"); then
    echo "litmus: FAILED: $phase rep $rep cpus $cpus w $w $knobs: $*" >&2; exit 3
  fi
  printf '%s\n' "$lines" | python3 -I -c '
import sys, re
phase, rep = sys.argv[1], sys.argv[2]
for l in sys.stdin:
    m = re.match(r"LITMUS (\S+) w=(\d+) cfg=(\S+) cpus=(\S+) n=(\d+) rounds=(\d+) 00:(\d+) 01:(\d+) 10:(\d+) 11:(\d+) relaxed=(\d+) kind=(\S+)", l)
    if not m: sys.exit("litmus: unparsed line: " + l)
    print("\t".join([phase, rep] + list(m.groups())))
' "$phase" "$rep" >> "$results"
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
else
  knobs=$DEFAULT_CFG
  echo "$knobs" > "$out/chosen.txt"
  echo "=== long: $knobs, 5 repetitions at $LN / ${LT}s, CPUs 0,1"
  for rep in 1 2 3 4 5; do batch long "$rep" 0,1 8 "$knobs" "$LN" "$LT" $CONTROLS mp_rel_acq sb_sc; done
fi

# The summary, and the sanity verdict: a forbidden outcome in mp_rel_acq or sb_sc fails.
python3 -I - "$results" "$out/summary.md" "$mode" "$(cat "$out/chosen.txt")" <<'PY'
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
