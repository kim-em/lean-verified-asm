#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 atomics litmus harness (milestone 20, step 20.20a; engine tests/aarch64/atomics/
# litmus.c, whose header gives the round protocol; kernels from tests/A64AtomicsGen.lean):
#   tests/aarch64/atomics/litmus.sh quick OUTDIR      the gated run (CI's arm job, the local gate)
#   tests/aarch64/atomics/litmus.sh long OUTDIR       the same at the long budget (hand-dispatched)
#   tests/aarch64/atomics/litmus.sh qualify OUTDIR    whether this QEMU may gate store buffering
#   tests/aarch64/atomics/litmus.sh decide ENV RESULTS   the gating decision on given results
#   tests/aarch64/atomics/litmus.sh sweep|pace OUTDIR the probes that chose the defaults
# natively on arm64, or with `PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT"`
# (docs/AARCH64-TOOLCHAIN.md): `gcc` and `as` under their native names, every program run under
# `${LXA_EXEC:-}`, each bounded by `timeout`.
#
# quick and long: the 40 gated tests (docs/ASM-aarch64.md, "The atomics harness": mp.sl, mp.xf
# and mp.f, the message-passing tests, and sb.sc, sb.x and sb.f, the store-buffering ones, at the
# flag widths 1, 2, 4 and 8 on their paths, their kernels the matrix rows' blocks) and their
# mutants (one ordering weakened or one barrier dropped), in batches per family, width and CPU:
# each batch runs first the family's controls (MP: mp_plain, mp_wfence, mp_rfence; SB:
# sb_plain), then the tests and mutants, all at the same knobs (LITMUS_CFG, default the probes'
# choice below; SB without its reader delay) and budget (quick: LITMUS_N instances or LITMUS_T
# seconds per test, default 1000000 and 1, or 100000 under QEMU; long: LITMUS_LONG_N and
# LITMUS_LONG_T, 20000000 and 30). Natively, on two CPUs (LITMUS_CPUS, default the first two of
# the affinity mask), every path must be available (AT_HWCAP, agreeing with /proc/cpuinfo), or
# its tests are recorded `skip no-lse`/`no-rcpc`, which LXA_A64_REQUIRE_CPU_FEATURES=atomics,lrcpc
# refuses. Under QEMU, MP runs on neoverse-n1, and SB on the models this QEMU version is
# qualified on (docs/ASM-aarch64.md's `Qualified QEMU (store buffering)` records, matched exactly
# on `--version`'s first line), or on neoverse-n1 if none. Then `decide` judges the results,
# writing OUTDIR/summary.md (appended to $GITHUB_STEP_SUMMARY by the CI step) and OUTDIR/ledger,
# which `matrix.py join litmus` must accept.
#
# decide ENV RESULTS (ENV `native` or `qemu:<version line>`; RESULTS the engine's LITMUS lines,
# each labelled with its CPU model or `native`): a batch's family is sensitive if its first
# control (mp_plain, sb_plain) observed its relaxed outcome. A forbidden outcome in a gated test
# fails where that test gates: natively, MP if its batch is sensitive and SB always; under a
# qualified QEMU on a qualified model, SB only. Elsewhere it is reported. A mutant's observation
# counts only if its batch is sensitive and, for MP, the control of its side observed (a reader's
# dropped acquire needs mp_wfence, a writer's dropped release mp_rfence); mutants are reported,
# never gated. Every quick and long run first runs decide's self-test: supplied results with a
# forbidden outcome must fail natively (SB, and sensitive MP) and under the recorded 11.1.4 on a
# qualified model, and must pass, reported, under 10.2.1, under 11.1.4 on an unqualified model,
# and natively in an insensitive MP batch.
#
# qualify (under QEMU): sb_plain and every SB test on each candidate model (cortex-a53, cortex-a72,
# cortex-a78ae) at the long budget; prints `QUALIFIES` with the record line to add (the candidates
# whose sb_plain observed in every batch) if at least one candidate observed and no SB test showed
# a forbidden outcome, and `DOES NOT QUALIFY` otherwise.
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
# The probes write OUTDIR/results.tsv, summary.md and chosen.txt, and fail only if a sanity test
# observed its forbidden outcome.
#
# Exit status: 0 on success, 1 on a gating failure (a forbidden outcome where it gates, a ledger
# that does not cover the 40 tests, a self-test that does not fail), 2 or 3 on a usage or
# harness failure.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
mode=${1:-}
usage() { echo "usage: $0 quick|long|qualify|sweep|pace OUTDIR, or $0 decide ENV RESULTS" >&2; exit 2; }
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
env, records, results, summary, ledger = sys.argv[1:6]
qual = {}
for l in open(records):
    m = re.match(r'^Qualified QEMU \(store buffering\): "(.*)": (.*)$', l.strip())
    if m: qual[m.group(1)] = m.group(2).split()
native = env == 'native'
qline = env[len('qemu:'):] if env.startswith('qemu:') else None
if not native and qline is None: sys.exit(f'litmus decide: bad ENV {env}')
RX = re.compile(r'^LITMUS (\S+) w=(\d+) cfg=(\S+) cpus=(\S+) n=(\d+) rounds=(\d+) 00:(\d+) 01:(\d+) '
                r'10:(\d+) 11:(\d+) relaxed=(\d+) kind=(\S+) label=(\S+)$')
batches = collections.OrderedDict()
for l in open(results):
    l = l.strip()
    if not l.startswith('LITMUS '): continue
    m = RX.match(l)
    if not m: sys.exit(f'litmus decide: unparsed line: {l}')
    t, w, cfg, cpus, n = m.group(1), m.group(2), m.group(3), m.group(4), int(m.group(5))
    relaxed, kind, label = int(m.group(11)), m.group(12), m.group(13)
    fam = 'mp' if t.startswith('mp') else 'sb'
    batches.setdefault((fam, w, cfg, cpus, label), []).append((t, n, relaxed, kind))
S, L, fails = [], [], []
fam_stats = {f: {'batches': 0, 'sensitive': 0, 'tests': 0, 'forbidden': 0, 'gated': 0, 'ctl': collections.Counter(),
                 'n': collections.Counter(), 'reasons': set(), 'mut': [0, 0, 0]} for f in ('mp', 'sb')}
for (fam, w, cfg, cpus, label), rs in batches.items():
    ctl = {t: (n, r) for t, n, r, k in rs if k == 'allowed'}
    first = 'mp_plain' if fam == 'mp' else 'sb_plain'
    if first not in ctl: sys.exit(f'litmus decide: batch {fam} w={w} {label} has no {first} pre-pass')
    sens = ctl[first][1] > 0
    fs = fam_stats[fam]
    fs['batches'] += 1; fs['sensitive'] += sens
    for c, (n, r) in ctl.items(): fs['ctl'][c] += r; fs['n'][c] += n
    if fam == 'mp':
        gates, why = (sens, 'insensitive on this runner') if native else (False, 'functional under QEMU')
    elif native:
        gates, why = True, ''
    elif qline not in qual:
        gates, why = False, f'not gated: QEMU "{qline}" is not qualified'
    elif label not in qual[qline]:
        gates, why = False, f'not gated: model {label} is not qualified for "{qline}"'
    else:
        gates, why = True, ''
    if why: fs['reasons'].add(why)
    for t, n, r, k in rs:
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
                L.append(f'{case} done')
        else:
            side = {'stlr-str': 'w', 'stlxr-stxr': 'w', 'swpl-swp': 'w', 'wdmb-drop': 'w'}.get(mut, 'r' if fam == 'mp' else 'b')
            need = {'w': 'mp_rfence', 'r': 'mp_wfence'}.get(side)
            if not sens: st = 'not counted (family insensitive)'
            elif need and ctl.get(need, (0, 0))[1] == 0: st = f'not counted ({need} not observed)'
            else: st = 'detected' if r else 'not detected'
            fs['mut'][0] += 1; fs['mut'][1] += st.startswith('detected') or st == 'not detected'; fs['mut'][2] += st == 'detected'
            S.append(f'- mutant {t} w={w} on {label}: relaxed {r} in {n}: {st}')
def share(f, c):
    n = fam_stats[f]['n'][c]
    return f'{c} {fam_stats[f]["ctl"][c]:,}/{n / 1e6:.1f}M' if n else f'{c} not run'
out = ['## AArch64 atomics litmus', '', f'Environment: {"native" if native else qline}', '']
for f, ctls in (('mp', ['mp_plain', 'mp_wfence', 'mp_rfence']), ('sb', ['sb_plain'])):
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
PY
}

if [ "$mode" = decide ]; then
  [ $# -eq 3 ] || usage
  d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
  decide_py > "$d/decide.py"
  st=0; python3 -I "$d/decide.py" "$2" "$records" "$3" /dev/null /dev/null || st=$?
  exit $st
fi

out=${2:-}
[ -n "$out" ] || usage
mkdir -p "$out"; out=$(cd "$out" && pwd)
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
  # decide's self-test (quick and long): supplied results, each with a forbidden outcome.
  if [ "$mode" != qualify ]; then
    st_line() { # TEST KIND RELAXED LABEL: one LITMUS line (MP relaxed 1,0; SB 0,0)
      local t=$1 k=$2 r=$3 lab=$4 o
      if [[ $t == mp* ]]; then o="00:0 01:0 10:$r 11:$((1000 - r))"; else o="00:$r 01:$((1000 - r)) 10:0 11:0"; fi
      echo "LITMUS $t w=8 cfg=K=16 cpus=0,1 n=1000 rounds=1 $o relaxed=$r kind=$k label=$lab"
    }
    selftest() { # NAME WANT ENV LINES...
      local name=$1 want=$2 env=$3 f=$work/selftest-$1.txt st=0; shift 3
      printf '%s\n' "$@" > "$f"
      python3 -I "$work/decide.py" "$env" "$records" "$f" /dev/null /dev/null > "$f.out" || st=$?
      if [ "$want" = fail ] && [ $st -eq 1 ]; then echo "litmus: decide self-test $name: fails, as it must"
      elif [ "$want" = pass ] && [ $st -eq 0 ] && grep -q 'forbidden outcome 1 times' "$f.out"; then
        echo "litmus: decide self-test $name: passes and reports, as it must"
      else echo "litmus: FAIL: decide self-test $name: exit $st, want $want"; cat "$f.out"; exit 1; fi
    }
    q11="qemu-aarch64 version 11.1.4"
    q10="qemu-aarch64 version 10.2.1 (Debian 1:10.2.1+ds-1ubuntu3.4)"
    grep -qx "Qualified QEMU (store buffering): \"$q11\": .*cortex-a53.*" "$records" ||
      { echo "litmus: FAIL: $records records no qualified \"$q11\" with cortex-a53"; exit 1; }
    sb=("$(st_line sb_plain allowed 5 LABELX)" "$(st_line sb.sc@baseline forbidden 1 LABELX)")
    selftest sb-native fail native "${sb[@]//LABELX/native}"
    selftest sb-qemu-qualified fail "qemu:$q11" "${sb[@]//LABELX/cortex-a53}"
    selftest sb-qemu-10 pass "qemu:$q10" "${sb[@]//LABELX/cortex-a53}"
    selftest sb-qemu-unqualified-model pass "qemu:$q11" "${sb[@]//LABELX/neoverse-n1}"
    selftest mp-insensitive pass native "$(st_line mp_plain allowed 0 native)" "$(st_line mp_wfence allowed 0 native)" \
      "$(st_line mp_rfence allowed 0 native)" "$(st_line mp.sl@baseline forbidden 1 native)"
    selftest mp-sensitive fail native "$(st_line mp_plain allowed 3 native)" "$(st_line mp_wfence allowed 0 native)" \
      "$(st_line mp_rfence allowed 0 native)" "$(st_line mp.sl@baseline forbidden 1 native)"
  fi

  # The generator, the engine and its kernels.
  (cd "$root" && lake build a64-atomics-gen > /dev/null) || { echo "litmus: build failed" >&2; exit 2; }
  "$root/.lake/build/bin/a64-atomics-gen" 1 "$work" > "$work/gen.log" 2>&1 || { cat "$work/gen.log"; exit 2; }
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
    fi
    for m in ${mp_models[@]+"${mp_models[@]}"} "${sb_models[@]}"; do
      grep -qx -- "$m" <<< "$listed" || { echo "litmus: $qemu lists no model $m" >&2; exit 2; }
    done
  else
    [ "$mode" = qualify ] && { echo "litmus: qualify runs under QEMU only" >&2; exit 2; }
    env=native; mp_models=(native); sb_models=(native)
  fi
  echo "litmus: $mode, $env, CPUs $cpus, MP $DEFAULT_CFG, SB $SB_CFG, budget $n / ${t}s; MP on ${mp_models[*]:-none}, SB on ${sb_models[*]}"
  IFS=, read -r -a want_features <<< "${LXA_A64_REQUIRE_CPU_FEATURES:-}"
  raw=$out/results.txt; : > "$raw"; : > "$out/ledger"
  fail=0
  # run_family FAMILY MODEL: every width's batch, with the tests whose path the model has.
  run_family() {
    local fam=$1 m=$2 hw lse rcpc w tests ctl knobs name path
    hw=$(on "$m" "$work/litmus" -hwcap)
    lse=$(awk '{ print $4 }' <<< "$hw"); rcpc=$(awk '{ print $6 }' <<< "$hw")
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
      # shellcheck disable=SC2086
      on "$m" "$work/litmus" $knobs -cpus "$cpus" -w "$w" -n "$n" -t "$t" -seed $(( (RANDOM << 15) | RANDOM )) \
        -label "$m" $ctl $tests >> "$raw" || { echo "litmus: FAIL: the engine failed ($fam, $m, width $w)"; exit 3; }
    done
  }
  for m in ${mp_models[@]+"${mp_models[@]}"}; do run_family mp "$m"; done
  for m in "${sb_models[@]}"; do run_family sb "$m"; done
  if [ "$mode" = qualify ]; then
    python3 -I - "$raw" "$qline" "${sb_models[*]}" <<'PY'
import re, sys, collections
raw, qline, cands = sys.argv[1], sys.argv[2], sys.argv[3].split()
obs, runs, bad = collections.Counter(), collections.Counter(), []
for l in open(raw):
    m = re.match(r'^LITMUS (\S+) w=(\d+) .* relaxed=(\d+) kind=(\S+) label=(\S+)$', l.strip())
    if not m: continue
    t, w, r, k, lab = m.group(1), m.group(2), int(m.group(3)), m.group(4), m.group(5)
    if t == 'sb_plain': runs[lab] += 1; obs[lab] += r > 0
    if k == 'forbidden' and r: bad.append(f'{t} w={w} on {lab}: forbidden outcome {r} times')
keep = [c for c in cands if runs[c] and obs[c] == runs[c]]
for c in cands:
    print(f'{c}: sb_plain observed in {obs[c]} of {runs[c]} batches' + ('' if c in keep else ': dropped'))
for b in bad: print('forbidden: ' + b)
if keep and not bad:
    print(f'QUALIFIES: Qualified QEMU (store buffering): "{qline}": {" ".join(keep)}')
else:
    print('DOES NOT QUALIFY: ' + ('no candidate observed relaxed store buffering in every batch' if not keep else 'a forbidden outcome'))
PY
    exit 0
  fi
  st=0; python3 -I "$work/decide.py" "$env" "$records" "$raw" "$out/summary.md" "$out/ledger.decide" || st=$?
  cat "$out/ledger.decide" >> "$out/ledger"
  [ $st -eq 0 ] || fail=1
  allow=no-lse,no-rcpc
  [ -z "$qemu" ] && [ ${#want_features[@]} -gt 0 ] && allow=""
  python3 -I "$here/matrix.py" join litmus "$out/ledger" --allow-skip "$allow" || fail=1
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
