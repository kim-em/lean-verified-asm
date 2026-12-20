#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The x86-64 message-passing test (tests/atomics/mp.c): generate the atomic blocks with
# atomics-gen (as tests/atomics/run.sh does), assemble with `as --fatal-warnings` (or, under
# LXA_EMIT=obj, take the direct object and compare it with `as`'s), link the pthreads driver,
# and run it natively with ROUNDS rounds per run (1000 to 256000). Checked here, independently
# of the driver (`check_report`, `check_pairs` and `check_first`, first run on 29 fabricated
# reports they must reject):
#   - the clean run must exit 0 with a complete report: the classifier self-test's 50 cases;
#     one line per pair, the pairs exactly the 27 written out below (each named by its
#     functions), no duplicates; on each line every field exactly once, a nonnegative integer:
#     the round counts exactly the driver's schedule (from ROUNDS, quadrupled per retry, stopping
#     at the cap), the
#     outcomes summing to all the rounds run x 256, no forbidden
#     outcome and no torn value, the reader inside the publication window and seeing the flag
#     published at least 10 times each, each negative control showing the forbidden outcome at
#     least 10 times (and at most once per instance) in at least ROUNDS rounds, with no torn
#     value; and the `ok` line;
#   - under --mutate (no timing-sensitive step: no controls, no coverage quotas, no retry; per
#     pair, ROUNDS rounds whose first instance is writer-swapped, with a rendezvous between the
#     flag store and the data store, through the shared verdict and report, `mode=mutate`):
#     exit 1 with a forbidden-outcome FAIL line and a report line for each of the 27 pairs,
#     exactly once, exactly one forbidden outcome per round, and no other FAIL;
#   - under --inject-retry (a forbidden outcome injected into the first pair's first checked
#     attempt, which always retries): exit 1 with that one forbidden outcome counted after the
#     retry, in exactly one report row, the first pair's;
#   - under --inject-torn (a torn flag injected into the first attempt of the first pair's
#     writer-swapped control, which always retries): exit 1 with that control's torn-value FAIL
#     line only, its one torn value counted after the retry, in exactly one report row, the
#     first pair's;
#   - with no process to spare (`ulimit -u 1`): exit 2 promptly, a worker thread unable to
#     start (not checked as root, which the limit does not bind; the summary then says so).
#
# Usage: tests/atomics/mp.sh [ROUNDS]   (default 1000)
set -euo pipefail
cd "$(dirname "$0")/../.."
. tests/elf/lib.sh
rounds=${1:-1000}
[ "$(uname -m)" = x86_64 ] || { echo "mp: needs x86-64 (found $(uname -m))"; exit 2; }
grep -qw cx16 /proc/cpuinfo || { echo "mp: the CPU lacks cmpxchg16b"; exit 2; }
lake build atomics-gen >/dev/null
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/atomics-gen "$tmp"
lxa_as "$tmp/atomics.s" "$tmp/atomics.o"
gcc -O2 -Wall -Werror -fno-strict-aliasing -pthread -I"$tmp" tests/atomics/mp.c "$tmp/atomics.o" -latomic \
  -o "$tmp/mp_test"

# The pairs, written out: data store + [fence +] publication / acquisition [+ fence] + data load.
expected() {
  local n
  for n in 1 2 4 8; do
    local s=lxa_store_${n}_relaxed l=lxa_load_${n}_relaxed
    echo "$s+lxa_store_${n}_release/lxa_load_${n}_acquire+$l"
    echo "$s+lxa_store_${n}_seq_cst/lxa_load_${n}_seq_cst+$l"
    echo "$s+lxa_xchg_${n}_release/lxa_fetch_add_${n}_acquire+$l"
    echo "$s+lxa_rmw_add_${n}_release/lxa_cas_${n}_acquire+$l"
    echo "$s+lxa_fence_release+$s/$l+lxa_fence_acquire+$l"
    echo "$s+lxa_fence_seq_cst+$s/$l+lxa_fence_seq_cst+$l"
  done
  echo "lxa_store_8_relaxed+lxa_inl_store_16_release/lxa_inl_load_16_acquire+lxa_load_8_relaxed"
  echo "lxa_store_8_relaxed+lxa_store_16_release/lxa_load_16_acquire+lxa_load_8_relaxed"
  echo "lxa_store_8_relaxed+lxa_libstore_24_release/lxa_libload_24_acquire+lxa_load_8_relaxed"
}
expected | sort > "$tmp/want"
nwant=$(wc -l < "$tmp/want")
[ "$nwant" -eq 27 ] && [ -z "$(uniq -d "$tmp/want")" ] || { echo "mp: the expected list is not 27 distinct pairs"; exit 1; }
# The classifier's directed cases: 6 at each of the 6 widths, 2 more at each width but 1 byte,
# and 2 more at 16 and 24 bytes.
ncases=$((6 * 6 + 5 * 2 + 2 * 2))

# check_report FILE MIN KIND: the pair lines of FILE, numeric comparisons. A line starts with
# `mode=clean` or `mode=mutate`, then has exactly its mode's fields, each once, a nonnegative
# integer.
#   mode=mutate (KIND mutate): rounds forbidden torn 00 0d fd; ROUNDS rounds in one attempt,
#     exactly one forbidden outcome per round, no torn value, the outcomes summing to rounds x
#     256.
#   mode=clean (KINDs clean, retry, torn): the round counts are exactly the driver's schedule:
#     each control's attempts quadruple from MIN, the checked run's from the larger of the two
#     controls' last attempts, and every sequence stops at the cap 256000; the only repeat is an
#     injection's, of the first attempt (retry: the checked run's; torn: the writer-swapped
#     control's). KIND clean: no forbidden outcome; retry: exactly one, after a retry; torn: no
#     forbidden outcome, exactly one torn value in the writer-swapped control, after a retry.
check_report() {
  awk -v min="$2" -v kind="$3" -v ni=256 -v want=10 -v max=256000 '
    function bad(why) { print "mp: FAILED: " why ": " $0; err = 1 }
    function nxt(r) { return r > max / 4 ? max : r * 4 }
    # sched(start, k, forced): the last of k attempts from start (forced: the first attempt
    # always retries), the sum in T; -1 if the driver cannot run k attempts (a retry after an
    # attempt at the cap, other than the forced one).
    function sched(r, k, forced,   i) {
      T = r
      for (i = 2; i <= k; i++) {
        if (r >= max && !(forced && i == 2)) return -1
        r = nxt(r); T += r
      }
      return r
    }
    /^mp [^ :]*: / {
      n++
      mode = $3
      if (mode == "mode=mutate") f = "rounds forbidden torn 00 0d fd"
      else if (mode == "mode=clean") f = "rounds tries trounds forbidden torn 00 0d fd wswap wtorn wrounds wtries rswap rtorn rrounds rtries"
      else { bad("no mode=clean or mode=mutate first"); next }
      if ((kind == "mutate") != (mode == "mode=mutate")) { bad("the wrong mode for " kind); next }
      nk = split(f, ks, " ")
      delete v; delete known
      for (k = 1; k <= nk; k++) known[ks[k]] = 1
      for (i = 4; i <= NF; i++) {
        if ($i !~ /^[0-9a-z]+=[0-9]+$/) { bad("field " $i " is not KEY=NONNEGATIVE-INTEGER"); next }
        split($i, kv, "=")
        if (!(kv[1] in known)) { bad("unknown field " kv[1]); next }
        if (kv[1] in v) { bad("duplicate field " kv[1]); next }
        v[kv[1]] = kv[2] + 0
      }
      for (k = 1; k <= nk; k++) if (!(ks[k] in v)) { bad("missing field " ks[k]); next }
      if (mode == "mode=mutate") {
        if (v["rounds"] != min) bad("not ROUNDS rounds")
        if (v["forbidden"] != v["rounds"]) bad("not exactly one forbidden outcome per round")
        if (v["torn"] != 0) bad("torn values")
        if (v["00"] + v["0d"] + v["fd"] + v["forbidden"] + v["torn"] != v["rounds"] * ni)
          bad("the outcomes do not sum to rounds x " ni)
        next
      }
      if (v["tries"] < 1 || v["wtries"] < 1 || v["rtries"] < 1 || v["tries"] > 20 || v["wtries"] > 20 || v["rtries"] > 20)
        { bad("an attempt count out of range"); next }
      if (v["wrounds"] != sched(min, v["wtries"], kind == "torn") || v["rrounds"] != sched(min, v["rtries"], 0))
        bad("a control round count is not its schedule")
      start = v["wrounds"] > v["rrounds"] ? v["wrounds"] : v["rrounds"]
      if (v["rounds"] != sched(start, v["tries"], kind == "retry") || v["trounds"] != T)
        bad("the checked round counts are not its schedule")
      if (v["00"] + v["0d"] + v["fd"] + v["forbidden"] + v["torn"] != v["trounds"] * ni)
        bad("the outcomes do not sum to trounds x " ni)
      if (v["torn"] != 0 || v["rtorn"] != 0 || v["wtorn"] != (kind == "torn")) bad("torn values")
      if (kind == "torn" && v["wtries"] < 2) bad("the torn control did not retry")
      if (v["0d"] < want || v["fd"] < want) bad("too few in-window or published-flag reads")
      if (v["wswap"] < want || v["rswap"] < want) bad("a control showed the forbidden outcome too rarely")
      if (v["wswap"] > v["wrounds"] * ni || v["rswap"] > v["rrounds"] * ni) bad("a control count exceeds its instances")
      if ((kind == "clean" || kind == "torn") && v["forbidden"] != 0) bad("forbidden outcomes")
      if (kind == "retry" && (v["forbidden"] != 1 || v["tries"] < 2)) bad("not one forbidden outcome after a retry")
    }
    END { if (n == 0) { print "mp: FAILED: no pair lines"; err = 1 }; exit err }' "$1"
}

# The checker's own negative controls: a well-formed line passes; each broken one is rejected.
good="mode=clean rounds=1000 tries=1 trounds=1000 forbidden=0 torn=0 00=1000 0d=100 fd=254900 wswap=50 wtorn=0 wrounds=1000 wtries=1 rswap=50 rtorn=0 rrounds=1000 rtries=1"
echo "mp x/y: $good" > "$tmp/fake"
check_report "$tmp/fake" 1000 clean >/dev/null || { echo "mp: FAILED: check_report rejects a good line"; exit 1; }
# Capped: the controls at 256000 after 5 attempts from 1000, the checked run at 256000 in one
# attempt (accepted) or two (rejected: the driver stops at the cap).
capped="mode=clean rounds=256000 tries=1 trounds=256000 forbidden=0 torn=0 00=1000 0d=100 fd=65534900 wswap=50 wtorn=0 wrounds=256000 wtries=5 rswap=50 rtorn=0 rrounds=256000 rtries=5"
capped2="${capped/tries=1 trounds=256000/tries=2 trounds=512000}"
capped2="${capped2/fd=65534900/fd=131070900}"
echo "mp x/y: $capped" > "$tmp/fake"
check_report "$tmp/fake" 1000 clean >/dev/null || { echo "mp: FAILED: check_report rejects a good capped line"; exit 1; }
nfake=0
while IFS='|' read -r what line; do
  [ "$line" != "$good" ] || { echo "mp: FAILED: the checker's control \"$what\" is the good line"; exit 1; }
  echo "mp x/y: $line" > "$tmp/fake"
  if check_report "$tmp/fake" 1000 clean >/dev/null; then echo "mp: FAILED: check_report accepts $what"; exit 1; fi
  nfake=$((nfake + 1))
done <<FAKES
a missing field|${good/ torn=0/}
a duplicate field|$good forbidden=0
an unknown field|$good extra=0
a non-numeric value|${good/torn=0/torn=x}
a negative value|${good/torn=0/torn=-1}
an empty value|${good/torn=0/torn=}
a control count above its instances|${good/wswap=50/wswap=256001}
outcomes that do not sum|${good/00=1000/00=999}
a forbidden outcome|${good/forbidden=0 torn=0 00=1000/forbidden=1 torn=0 00=999}
a torn control value|${good/rtorn=0/rtorn=1}
too few published-flag reads|${good/0d=100 fd=254900/0d=254991 fd=9}
fewer checked rounds than a control|${good/wrounds=1000/wrounds=4000}
a control that did not run|${good/rtries=1/rtries=0}
a retried control at the first attempt's rounds|${good/wtries=1/wtries=2}
total rounds off the schedule|${good/trounds=1000 forbidden=0 torn=0 00=1000/trounds=1001 forbidden=0 torn=0 00=1256}
a retried check at the first attempt's rounds|${good/tries=1/tries=2}
a retry after an attempt at the cap|$capped2
no mode|${good/mode=clean /}
the mutant's mode|${good/mode=clean/mode=mutate}
FAKES
# As the --inject-torn report: accepted with one torn value after a retry, not without the retry.
tgood="${good/wtorn=0 wrounds=1000 wtries=1/wtorn=1 wrounds=4000 wtries=2}"
tgood="${tgood/rounds=1000 tries=1 trounds=1000/rounds=4000 tries=1 trounds=4000}"
tgood="${tgood/00=1000 0d=100 fd=254900/00=1000 0d=100 fd=1022900}"
echo "mp x/y: $tgood" > "$tmp/fake"
check_report "$tmp/fake" 1000 torn >/dev/null || { echo "mp: FAILED: check_report rejects a good --inject-torn line"; exit 1; }
echo "mp x/y: ${good/wtorn=0/wtorn=1}" > "$tmp/fake"
if check_report "$tmp/fake" 1000 torn >/dev/null; then echo "mp: FAILED: check_report accepts a torn control that did not retry"; exit 1; fi
nfake=$((nfake + 1))
# As the --mutate report (mode=mutate, its own fields): one forbidden outcome per round.
mgood="mode=mutate rounds=1000 forbidden=1000 torn=0 00=254999 0d=1 fd=0"
echo "mp x/y: $mgood" > "$tmp/fake"
check_report "$tmp/fake" 1000 mutate >/dev/null || { echo "mp: FAILED: check_report rejects a good --mutate line"; exit 1; }
while IFS='|' read -r what line; do
  [ "$line" != "$mgood" ] || { echo "mp: FAILED: the checker's control \"$what\" is the good line"; exit 1; }
  echo "mp x/y: $line" > "$tmp/fake"
  if check_report "$tmp/fake" 1000 mutate >/dev/null; then echo "mp: FAILED: check_report accepts a --mutate line with $what"; exit 1; fi
  nfake=$((nfake + 1))
done <<MFAKES
one forbidden outcome too few|${mgood/forbidden=1000 torn=0 00=254999/forbidden=999 torn=0 00=255000}
a clean-run field|$mgood wswap=50
other rounds than ROUNDS|${mgood/rounds=1000 forbidden=1000 torn=0 00=254999/rounds=4000 forbidden=4000 torn=0 00=1019999}
the clean mode|$good
MFAKES
[ "$nfake" -eq 24 ] || { echo "mp: FAILED: ran $nfake of the checker's 24 negative controls"; exit 1; }
# check_pairs LOG: LOG's numeric report covers exactly the expected pairs, each once.
check_pairs() {
  sed -n 's/^mp \([^ ]*\): .*/\1/p' "$1" | sort > "$tmp/got"
  cmp -s "$tmp/want" "$tmp/got" || { echo "mp: FAILED: $1: the pairs reported are not exactly the expected ones:"; diff "$tmp/want" "$tmp/got" || true; return 1; }
}
# Its negative controls: a report of every pair passes; one row only, a duplicated row, an unknown
# pair instead of an expected one, are rejected.
sed "s|.*|mp &: $good|" "$tmp/want" > "$tmp/fake"
check_pairs "$tmp/fake" >/dev/null || { echo "mp: FAILED: check_pairs rejects a complete report"; exit 1; }
head -1 "$tmp/fake" > "$tmp/fake1"
{ cat "$tmp/fake"; head -1 "$tmp/fake"; } > "$tmp/fake2"
{ tail -n +2 "$tmp/fake"; echo "mp x/y: $good"; } > "$tmp/fake3"
for f in fake1 fake2 fake3; do
  if check_pairs "$tmp/$f" >/dev/null; then echo "mp: FAILED: check_pairs accepts $f"; exit 1; fi
  nfake=$((nfake + 1))
done
first="lxa_store_1_relaxed+lxa_store_1_release/lxa_load_1_acquire+lxa_load_1_relaxed"
grep -qx "$first" "$tmp/want" || { echo "mp: the first pair is not in the expected list"; exit 1; }
firstre=$(printf '%s' "$first" | sed 's/[+.]/\\&/g')  # as an extended regular expression
# check_first LOG: LOG's numeric report is exactly one row, for the first pair (the injections).
check_first() {
  local got; got=$(sed -n 's/^mp \([^ ]*\): .*/\1/p' "$1")
  [ "$got" = "$first" ] || { echo "mp: FAILED: $1: the report is not exactly one row for $first: $got"; return 1; }
}
echo "mp $first: $good" > "$tmp/fake"
check_first "$tmp/fake" || { echo "mp: FAILED: check_first rejects the first pair's row"; exit 1; }
echo "mp wrong/pair: $good" > "$tmp/fake1"
{ echo "mp $first: $good"; echo "mp $first: $good"; } > "$tmp/fake2"
for f in fake1 fake2; do
  if check_first "$tmp/$f" >/dev/null; then echo "mp: FAILED: check_first accepts $f"; exit 1; fi
  nfake=$((nfake + 1))
done
[ "$nfake" -eq 29 ] || { echo "mp: FAILED: ran $nfake of the checkers' 29 negative controls"; exit 1; }
echo "mp: report checker: rejects all $nfake broken reports"


echo "mp: clean run"
st=0; "$tmp/mp_test" "$rounds" > "$tmp/clean.log" || st=$?
cat "$tmp/clean.log"
[ "$st" -eq 0 ] || { echo "mp: FAILED: the clean run exited $st"; exit 1; }
check_pairs "$tmp/clean.log" || exit 1
grep -qx "mp: classifier self-test: $ncases cases" "$tmp/clean.log" || { echo "mp: FAILED: the classifier self-test did not run $ncases cases"; exit 1; }
check_report "$tmp/clean.log" "$rounds" clean || exit 1
grep -q "^mp: ok: $nwant pairs," "$tmp/clean.log" || { echo "mp: FAILED: no complete ok line for $nwant pairs"; exit 1; }

# only_fails LOG PATTERN: every FAIL line of LOG matches the extended regular expression PATTERN.
only_fails() {
  grep '^FAIL: ' "$1" | grep -Ev "$2" > "$tmp/other" || true
  [ ! -s "$tmp/other" ] || { echo "mp: FAILED: $1 failed for another reason:"; cat "$tmp/other"; exit 1; }
}

echo "mp: the mutant (--mutate: ROUNDS rendezvous rounds per pair, one writer-swapped instance each; no controls, quotas or retries)"
st=0; "$tmp/mp_test" "$rounds" --mutate > "$tmp/mut.log" || st=$?
grep '^FAIL' "$tmp/mut.log" || true
[ "$st" -eq 1 ] || { echo "mp: FAILED: the mutant exited $st, not 1"; exit 1; }
only_fails "$tmp/mut.log" ': forbidden outcome \(flag published, data 0\) [0-9]+ times in [0-9]+ rounds x 256 instances$'
sed -n 's/^FAIL: message passing \([^ ]*\): forbidden outcome .*/\1/p' "$tmp/mut.log" | sort > "$tmp/mgot"
cmp -s "$tmp/want" "$tmp/mgot" || { echo "mp: FAILED: the mutant's forbidden outcomes are not exactly the expected pairs:"; diff "$tmp/want" "$tmp/mgot" || true; exit 1; }
check_pairs "$tmp/mut.log" || exit 1
check_report "$tmp/mut.log" "$rounds" mutate || exit 1
grep -q "^$nwant failures in $nwant pairs\$" "$tmp/mut.log" || { echo "mp: FAILED: the mutant's summary is not $nwant failures in $nwant pairs"; exit 1; }

echo "mp: --inject-retry (a forbidden outcome in the first checked attempt, which retries)"
st=0; "$tmp/mp_test" "$rounds" --inject-retry > "$tmp/retry.log" || st=$?
grep '^FAIL' "$tmp/retry.log" || true
[ "$st" -eq 1 ] || { echo "mp: FAILED: --inject-retry exited $st, not 1"; exit 1; }
[ "$(grep -c '^FAIL: ' "$tmp/retry.log")" -eq 1 ] &&
  grep -Eqx "FAIL: message passing $firstre: forbidden outcome \(flag published, data 0\) 1 times in [0-9]+ rounds x 256 instances" "$tmp/retry.log" ||
  { echo "mp: FAILED: --inject-retry did not fail with exactly its one forbidden outcome"; exit 1; }
check_first "$tmp/retry.log" || exit 1
check_report "$tmp/retry.log" "$rounds" retry || exit 1
grep -qx "1 failures in 1 pairs" "$tmp/retry.log" || { echo "mp: FAILED: --inject-retry's summary"; exit 1; }

echo "mp: --inject-torn (a torn flag in the first writer-swapped control attempt)"
st=0; "$tmp/mp_test" "$rounds" --inject-torn > "$tmp/torn.log" || st=$?
grep '^FAIL' "$tmp/torn.log" || true
[ "$st" -eq 1 ] || { echo "mp: FAILED: --inject-torn exited $st, not 1"; exit 1; }
[ "$(grep -c '^FAIL: ' "$tmp/torn.log")" -eq 1 ] &&
  grep -qx "FAIL: message passing $first: 1 torn values in the writer-swapped control" "$tmp/torn.log" ||
  { echo "mp: FAILED: --inject-torn did not fail with exactly the control's torn-value line"; exit 1; }
check_first "$tmp/torn.log" || exit 1
check_report "$tmp/torn.log" "$rounds" torn || exit 1
grep -qx "1 failures in 1 pairs" "$tmp/torn.log" || { echo "mp: FAILED: --inject-torn's summary"; exit 1; }

if [ "$(id -u)" -eq 0 ]; then
  echo "mp: worker start failure: not checked as root (RLIMIT_NPROC does not bind it)"
  nproc_note="the worker start check was skipped (root)"
else
  echo "mp: worker start failure (ulimit -u 1)"
  st=0; timeout 60 bash -c 'ulimit -u 1; exec "$1" "$2"' _ "$tmp/mp_test" "$rounds" > "$tmp/nproc.log" 2>&1 || st=$?
  cat "$tmp/nproc.log"
  [ "$st" -eq 2 ] && grep -q '^mp: cannot start worker thread ' "$tmp/nproc.log" ||
    { echo "mp: FAILED: with no thread to spare the driver exited $st, not 2 with its diagnostic"; exit 1; }
  nproc_note="the worker start failure was caught"
fi

lxa_compare "$tmp"
echo "mp: ok: $nwant pairs clean; the mutant showed the forbidden outcome in all $nwant; the injections and the checkers' $nfake broken reports were caught; $nproc_note"
