#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The x86-64 message-passing test (tests/atomics/mp.c): generate the atomic blocks with
# atomics-gen (as tests/atomics/run.sh does), assemble with `as --fatal-warnings` (or, under
# LXA_EMIT=obj, take the direct object and compare it with `as`'s), link the pthreads driver,
# and run it natively with ROUNDS rounds per run (1000 to 256000). Every native run has a
# deadline (600 s plus 60 s per 1000 rounds); a run that misses it fails with its own TIMEOUT
# diagnostic, not a verdict. Only the clean run depends on scheduling; the mutant and the
# injections have none of its timing-sensitive steps (swapped controls, coverage quotas).
# Checked here, independently of the driver (`check_report`, `check_pairs`, `check_first`,
# `check_no_fail` and `check_mut_verdicts`, first run on 40 fabricated reports they must reject,
# and the deadline on a command that overruns it, on two killed before it, and on fixed watchdog
# outputs):
#   - the clean run must exit 0 with a complete report and no FAIL line: the classifier
#     self-test's 63 cases; one `mode=clean` line per pair, the pairs exactly the 27 written out below (each named by
#     its functions), no duplicates; on each line every field exactly once, a nonnegative
#     integer: the round counts exactly the driver's schedule (from ROUNDS, quadrupled per
#     retry, stopping at the cap), the outcomes summing to all the rounds run x 256, no
#     forbidden outcome and no torn value, the reader inside the publication window and seeing
#     the flag published at least 10 times each, each negative control showing the forbidden
#     outcome at least 10 times (and at most once per instance), with no torn value; and the
#     `ok` line;
#   - under --mutate (per pair, ROUNDS rounds whose first instance is writer-swapped, with a
#     rendezvous between the flag store and the data store; `mode=mutate`): exit 1 with a
#     forbidden-outcome FAIL line and a report line for each of the 27 pairs, exactly once, the
#     rendezvous instance forbidden in every round and no other instance in any, each FAIL line
#     saying exactly that (ROUNDS times in ROUNDS rounds), and no other FAIL;
#   - under --inject-retry (`mode=retry`; a forbidden outcome injected into the first of exactly
#     two attempts of the clean run's checked loop, ROUNDS then 4 x ROUNDS rounds): exit 1 with
#     that one forbidden outcome, in the first attempt and not the second, in exactly one report
#     row, the first pair's;
#   - under --inject-torn (`mode=torn`; one flag read and one data read skipped by the reader, in
#     rounds 2 and 3, so only the rounds' poisoning of the buffers makes them torn, in the first
#     of exactly two attempts of the control's accumulation): exit 1 with those two torn values,
#     both in the first attempt and none in the second,
#     each attempt classifying exactly its rounds x 256 instances, no forbidden outcome in either
#     attempt, and its FAIL line only, in exactly one report row, the first pair's;
#   - under --fail-worker-start (the second worker thread's creation fails, the first already
#     running): exit 2 with its diagnostic, well inside a 30 s deadline.
#
# Usage: tests/atomics/mp.sh [ROUNDS]   (default 1000)
set -euo pipefail
cd "$(dirname "$0")/../.."
. tests/elf/lib.sh
rounds=${1:-1000}
[ "$(uname -m)" = x86_64 ] || { echo "mp: needs x86-64 (found $(uname -m))"; exit 2; }
grep -qw cx16 /proc/cpuinfo || { echo "mp: the CPU lacks cmpxchg16b"; exit 2; }
# parse_rounds STR: STR as a decimal number (leading zeros allowed: `01008` is 1008, not octal).
parse_rounds() {
  [[ "$1" =~ ^[0-9]{1,9}$ ]] || { echo "mp: ROUNDS must be a decimal number of at most 9 digits: $1" >&2; return 2; }
  echo $((10#$1))
}
# Its self-test: a zero-padded count is read in decimal, and the deadline computed from it.
[ "$(parse_rounds 01008)" = 1008 ] && [ $((600 + $(parse_rounds 01008) * 60 / 1000)) -eq 660 ] ||
  { echo "mp: FAILED: parse_rounds 01008"; exit 1; }
rounds=$(parse_rounds "$rounds") || exit 2
deadline=$((600 + rounds * 60 / 1000))
lake build atomics-gen >/dev/null
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/atomics-gen "$tmp"
lxa_as "$tmp/atomics.s" "$tmp/atomics.o"
gcc -O2 -Wall -Werror -fno-strict-aliasing -pthread -I"$tmp" tests/atomics/mp.c "$tmp/atomics.o" -latomic \
  -o "$tmp/mp_test"

# run_native LABEL LIMIT LOG COMMAND...: run COMMAND with output to LOG, its status in `st`. A run
# that overruns LIMIT seconds is killed and fails here with a TIMEOUT diagnostic. The watchdog
# decides: `timeout --verbose` says "sending signal" (on its own stderr, kept apart from
# COMMAND's) exactly when the deadline fires; it runs under LC_ALL=C, so that message is not
# translated (COMMAND inherits that locale). A run killed by a signal otherwise (the OOM killer,
# say: `timeout` then also returns 137) fails with a KILLED diagnostic instead.
run_native() {
  local label=$1 limit=$2 log=$3
  shift 3
  st=0
  LC_ALL=C timeout --verbose -k 10 "$limit" sh -c 'exec "$@" 2>&1' run_native "$@" > "$log" 2> "$tmp/watchdog" || st=$?
  native_verdict "$label" "$limit" "$log" "$tmp/watchdog" "$st"
}
# native_verdict LABEL LIMIT LOG WATCHDOG ST: given the watchdog's stderr WATCHDOG and the exit
# status ST, fail with TIMEOUT, KILLED or the watchdog's own failure, or return.
native_verdict() {
  local label=$1 limit=$2 log=$3 wd=$4 st=$5
  if grep -q 'sending signal' "$wd"; then
    cat "$log"; echo "mp: TIMEOUT: $label did not finish in $limit s"; exit 1
  fi
  [ ! -s "$wd" ] || { cat "$log" "$wd"; echo "mp: FAILED: $label: timeout itself failed"; exit 1; }
  if [ "$st" -gt 128 ]; then
    cat "$log"; echo "mp: KILLED: $label was killed by signal $((st - 128)) before its deadline"; exit 1
  fi
}
# Its negative controls, live: a command that overruns its deadline, and ones
# that kill themselves at once and after 0.3 s, both well inside a 60 s deadline.
out=$( (run_native "the deadline self-test" 1 "$tmp/to.log" sleep 30) 2>/dev/null ) && { echo "mp: FAILED: the deadline did not stop an overrun"; exit 1; }
[ "$out" = "mp: TIMEOUT: the deadline self-test did not finish in 1 s" ] || { echo "mp: FAILED: the deadline's diagnostic: $out"; exit 1; }
for cmd in 'kill -KILL $$' 'sleep 0.3; kill -KILL $$'; do
  out=$( (run_native "the kill self-test" 60 "$tmp/to.log" bash -c "$cmd") 2>/dev/null ) && { echo "mp: FAILED: a killed command passed"; exit 1; }
  [ "$out" = "mp: KILLED: the kill self-test was killed by signal 9 before its deadline" ] || { echo "mp: FAILED: the kill's diagnostic ($cmd): $out"; exit 1; }
done
# And the verdict itself, with no race: the watchdog's message and status 137 (its SIGKILL after
# an ignored TERM, the same status as an early kill) is a TIMEOUT; 137 with no message is KILLED.
: > "$tmp/to.log"
echo "timeout: sending signal TERM to command 'sh'" > "$tmp/wd.fired"
: > "$tmp/wd.quiet"
out=$( (native_verdict "the verdict self-test" 1 "$tmp/to.log" "$tmp/wd.fired" 137) ) && { echo "mp: FAILED: a fired watchdog passed"; exit 1; }
[ "$out" = "mp: TIMEOUT: the verdict self-test did not finish in 1 s" ] || { echo "mp: FAILED: the fired watchdog's diagnostic: $out"; exit 1; }
out=$( (native_verdict "the verdict self-test" 1 "$tmp/to.log" "$tmp/wd.quiet" 137) ) && { echo "mp: FAILED: a killed command passed"; exit 1; }
[ "$out" = "mp: KILLED: the verdict self-test was killed by signal 9 before its deadline" ] || { echo "mp: FAILED: the quiet watchdog's diagnostic: $out"; exit 1; }
(native_verdict "the verdict self-test" 1 "$tmp/to.log" "$tmp/wd.quiet" 0) || { echo "mp: FAILED: a clean exit failed"; exit 1; }
# The watchdog's locale, directly (whatever locales are installed): under another LC_ALL, the
# watchdog, and so the command it runs, must see LC_ALL=C.
(LC_ALL=de_DE.UTF-8 run_native "the locale self-test" 60 "$tmp/loc.log" sh -c 'printf "%s\n" "$LC_ALL"') 2>/dev/null ||
  { echo "mp: FAILED: the locale self-test failed"; exit 1; }
[ "$(cat "$tmp/loc.log")" = C ] || { echo "mp: FAILED: the watchdog runs with LC_ALL=$(cat "$tmp/loc.log"), not C"; exit 1; }
# And end to end, where this host translates the watchdog's message: an overrun under
# de_DE.UTF-8 is still a TIMEOUT. Elsewhere this is skipped (the direct check above stands).
de=$(LC_ALL=de_DE.UTF-8 timeout --verbose 0.01 sleep 5 2>&1 >/dev/null || true)
if [ -n "$de" ] && ! printf '%s' "$de" | grep -q 'sending signal'; then
  out=$( (LC_ALL=de_DE.UTF-8 run_native "the deadline self-test" 1 "$tmp/to.log" sleep 30) 2>/dev/null ) && { echo "mp: FAILED: the deadline did not stop an overrun"; exit 1; }
  [ "$out" = "mp: TIMEOUT: the deadline self-test did not finish in 1 s" ] || { echo "mp: FAILED: the deadline's diagnostic under de_DE.UTF-8: $out"; exit 1; }
  locale_note="also under de_DE.UTF-8, whose watchdog message is translated"
else
  locale_note="the de_DE.UTF-8 run skipped: timeout's message is not translated here (${de:-none})"
fi
echo "mp: deadline: an overrun is reported as a TIMEOUT ($locale_note), an early kill as KILLED, and status 137 by the watchdog's message; the watchdog runs with LC_ALL=C; native runs get $deadline s"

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
# The classifier's directed cases: the poison byte in no written value; 8 at each of the 6 widths
# (4 whole values, 2 changed bytes, 2 unwritten poisoned buffers), 2 more at each width but 1
# byte, and 2 more at 16 and 24 bytes.
ncases=$((1 + 6 * 8 + 5 * 2 + 2 * 2))

# check_report FILE MIN KIND: the pair lines of FILE, numeric comparisons. A line's first field is
# `mode=KIND`; then exactly that mode's fields, each once, a nonnegative integer.
#   clean: the round counts are exactly the driver's schedule: each control's attempts quadruple
#     from MIN, the checked run's from the larger of the two controls' last attempts, and every
#     sequence stops at the cap 256000; no forbidden outcome, no torn value, the coverage
#     quotas, the controls' sensitivity.
#   mutate: MIN rounds; the rendezvous instance forbidden in every round (sync), no forbidden
#     outcome elsewhere (other), no torn value.
#   retry: exactly two attempts, MIN then 4 x MIN rounds; exactly one forbidden outcome, no torn
#     value; per attempt (forbidden1, forbidden2, torn1, torn2) that one in the first, none in
#     the second, and the totals their sums.
#   torn: exactly two attempts, the last of 4 x MIN rounds, and the instances classified in them
#     (inst1, inst2) exactly MIN x 256 and 4 x MIN x 256; exactly the two injected torn values,
#     no forbidden outcome; per attempt those two in the first, none in the second, and the
#     totals their sums.
check_report() {
  awk -v min="$2" -v kind="$3" -v ni=256 -v want=10 -v max=256000 '
    function bad(why) { print "mp: FAILED: " why ": " $0; err = 1 }
    function nxt(r) { return r > max / 4 ? max : r * 4 }
    # sched(start, k): the last of k attempts from start, the sum in T; -1 if the driver cannot
    # run k attempts (a retry after an attempt at the cap).
    function sched(r, k,   i) {
      T = r
      for (i = 2; i <= k; i++) { if (r >= max) return -1; r = nxt(r); T += r }
      return r
    }
    /^mp [^ :]*: / {
      n++
      if ($3 != "mode=" kind) { bad("not mode=" kind " first"); next }
      if (kind == "clean") f = "rounds tries trounds forbidden torn 00 0d fd wswap wtorn wrounds wtries rswap rtorn rrounds rtries"
      else if (kind == "mutate") f = "rounds forbidden sync other torn 00 0d fd"
      else if (kind == "retry") f = "rounds tries trounds forbidden torn 00 0d fd forbidden1 forbidden2 torn1 torn2"
      else f = "rounds tries torn forbidden inst1 inst2 forbidden1 forbidden2 torn1 torn2"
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
      if (kind == "mutate") {
        if (v["rounds"] != min) bad("not ROUNDS rounds")
        if (v["sync"] != v["rounds"]) bad("the rendezvous instance was not forbidden in every round")
        if (v["other"] != 0) bad("forbidden outcomes outside the rendezvous instance")
        if (v["forbidden"] != v["sync"] + v["other"]) bad("the forbidden count is not sync + other")
        if (v["torn"] != 0) bad("torn values")
        if (v["00"] + v["0d"] + v["fd"] + v["forbidden"] + v["torn"] != v["rounds"] * ni)
          bad("the outcomes do not sum to rounds x " ni)
        next
      }
      if (kind == "retry") {
        if (v["tries"] != 2 || v["rounds"] != nxt(min) || v["trounds"] != min + nxt(min))
          bad("not exactly two attempts, of ROUNDS and 4 x ROUNDS rounds")
        if (v["forbidden"] != 1) bad("not exactly the one injected forbidden outcome")
        if (v["torn"] != 0) bad("torn values")
        if (v["00"] + v["0d"] + v["fd"] + v["forbidden"] + v["torn"] != v["trounds"] * ni)
          bad("the outcomes do not sum to trounds x " ni)
        if (v["forbidden1"] != 1 || v["forbidden2"] != 0) bad("the forbidden outcome not in the first attempt alone")
        if (v["torn1"] != 0 || v["torn2"] != 0) bad("torn values in an attempt")
        if (v["forbidden"] != v["forbidden1"] + v["forbidden2"] || v["torn"] != v["torn1"] + v["torn2"])
          bad("the totals are not the sums over the attempts")
        next
      }
      if (kind == "torn") {
        if (v["tries"] != 2 || v["rounds"] != nxt(min)) bad("not exactly two attempts, the last of 4 x ROUNDS rounds")
        if (v["inst1"] != min * ni || v["inst2"] != nxt(min) * ni)
          bad("the attempts did not classify ROUNDS x " ni " and 4 x ROUNDS x " ni " instances")
        if (v["torn"] != 2) bad("not exactly the two injected torn values")
        if (v["forbidden"] != 0) bad("forbidden outcomes")
        if (v["torn1"] != 2 || v["torn2"] != 0) bad("the torn values not in the first attempt alone")
        if (v["forbidden1"] != 0 || v["forbidden2"] != 0) bad("forbidden outcomes in an attempt")
        if (v["forbidden"] != v["forbidden1"] + v["forbidden2"] || v["torn"] != v["torn1"] + v["torn2"])
          bad("the totals are not the sums over the attempts")
        next
      }
      if (v["tries"] < 1 || v["wtries"] < 1 || v["rtries"] < 1 || v["tries"] > 20 || v["wtries"] > 20 || v["rtries"] > 20)
        { bad("an attempt count out of range"); next }
      if (v["wrounds"] != sched(min, v["wtries"]) || v["rrounds"] != sched(min, v["rtries"]))
        bad("a control round count is not its schedule")
      start = v["wrounds"] > v["rrounds"] ? v["wrounds"] : v["rrounds"]
      if (v["rounds"] != sched(start, v["tries"]) || v["trounds"] != T)
        bad("the checked round counts are not its schedule")
      if (v["00"] + v["0d"] + v["fd"] + v["forbidden"] + v["torn"] != v["trounds"] * ni)
        bad("the outcomes do not sum to trounds x " ni)
      if (v["torn"] != 0 || v["rtorn"] != 0 || v["wtorn"] != 0) bad("torn values")
      if (v["0d"] < want || v["fd"] < want) bad("too few in-window or published-flag reads")
      if (v["wswap"] < want || v["rswap"] < want) bad("a control showed the forbidden outcome too rarely")
      if (v["wswap"] > v["wrounds"] * ni || v["rswap"] > v["rrounds"] * ni) bad("a control count exceeds its instances")
      if (v["forbidden"] != 0) bad("forbidden outcomes")
    }
    END { if (n == 0) { print "mp: FAILED: no pair lines"; err = 1 }; exit err }' "$1"
}

# The checkers' own negative controls. For each KIND, a well-formed line passes and each broken
# one, read from stdin as `WHAT|LINE`, is rejected.
nfake=0
# fakes KIND GOOD: the broken lines on stdin must be rejected as KIND, GOOD accepted.
fakes() {
  local kind=$1 good=$2 what line
  echo "mp x/y: $good" > "$tmp/fake"
  check_report "$tmp/fake" 1000 "$kind" >/dev/null || { echo "mp: FAILED: check_report rejects a good $kind line"; exit 1; }
  while IFS='|' read -r what line; do
    [ "$line" != "$good" ] || { echo "mp: FAILED: the checker's control \"$what\" is the good line"; exit 1; }
    echo "mp x/y: $line" > "$tmp/fake"
    if check_report "$tmp/fake" 1000 "$kind" >/dev/null; then echo "mp: FAILED: check_report accepts a $kind line with $what"; exit 1; fi
    nfake=$((nfake + 1))
  done
}
good="mode=clean rounds=1000 tries=1 trounds=1000 forbidden=0 torn=0 00=1000 0d=100 fd=254900 wswap=50 wtorn=0 wrounds=1000 wtries=1 rswap=50 rtorn=0 rrounds=1000 rtries=1"
# Capped: the controls at 256000 after 5 attempts from 1000, the checked run at 256000 in one
# attempt (accepted) or two (rejected: the driver stops at the cap).
capped="mode=clean rounds=256000 tries=1 trounds=256000 forbidden=0 torn=0 00=1000 0d=100 fd=65534900 wswap=50 wtorn=0 wrounds=256000 wtries=5 rswap=50 rtorn=0 rrounds=256000 rtries=5"
echo "mp x/y: $capped" > "$tmp/fake"
check_report "$tmp/fake" 1000 clean >/dev/null || { echo "mp: FAILED: check_report rejects a good capped line"; exit 1; }
capped2="${capped/tries=1 trounds=256000/tries=2 trounds=512000}"
capped2="${capped2/fd=65534900/fd=131070900}"
fakes clean "$good" <<FAKES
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
mgood="mode=mutate rounds=1000 forbidden=1000 sync=1000 other=0 torn=0 00=254999 0d=1 fd=0"
fakes mutate "$mgood" <<FAKES
one forbidden outcome too few|${mgood/forbidden=1000 sync=1000 other=0 torn=0 00=254999/forbidden=999 sync=999 other=0 torn=0 00=255000}
a missed rendezvous offset by another forbidden outcome|${mgood/sync=1000 other=0/sync=999 other=1}
a clean-run field|$mgood wswap=50
other rounds than ROUNDS|${mgood/rounds=1000 forbidden=1000 sync=1000 other=0 torn=0 00=254999/rounds=4000 forbidden=4000 sync=4000 other=0 torn=0 00=1019999}
the clean mode|$good
FAKES
rgood="mode=retry rounds=4000 tries=2 trounds=5000 forbidden=1 torn=0 00=1000 0d=100 fd=1278899 forbidden1=1 forbidden2=0 torn1=0 torn2=0"
fakes retry "$rgood" <<FAKES
no retry|${rgood/rounds=4000 tries=2 trounds=5000 forbidden=1 torn=0 00=1000 0d=100 fd=1278899/rounds=1000 tries=1 trounds=1000 forbidden=1 torn=0 00=1000 0d=100 fd=254899}
two forbidden outcomes|${rgood/forbidden=1 torn=0 00=1000/forbidden=2 torn=0 00=999}
the forbidden outcome in the retry|${rgood/forbidden1=1 forbidden2=0/forbidden1=0 forbidden2=1}
FAKES
tgood="mode=torn rounds=4000 tries=2 torn=2 forbidden=0 inst1=256000 inst2=1024000 forbidden1=0 forbidden2=0 torn1=2 torn2=0"
fakes torn "$tgood" <<FAKES
no retry|${tgood/rounds=4000 tries=2/rounds=1000 tries=1}
one torn value|${tgood/torn=2/torn=1}
a retry that classified only ROUNDS rounds|${tgood/inst2=1024000/inst2=256000}
a first attempt that classified 4 x ROUNDS rounds|${tgood/inst1=256000/inst1=1024000}
the torn values in the retry|${tgood/torn1=2 torn2=0/torn1=0 torn2=2}
FAKES
[ "$nfake" -eq 32 ] || { echo "mp: FAILED: ran $nfake of check_report's 32 negative controls"; exit 1; }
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
# check_no_fail LOG: LOG (a clean report) has no FAIL line.
check_no_fail() {
  ! grep -n '^FAIL' "$1" || { echo "mp: FAILED: $1: the clean report has a FAIL line"; return 1; }
}
# Its negative control: a complete clean report passes, the same with a FAIL line does not.
sed "s|.*|mp &: $good|" "$tmp/want" > "$tmp/fake"
check_no_fail "$tmp/fake" >/dev/null || { echo "mp: FAILED: check_no_fail rejects a clean report"; exit 1; }
{ cat "$tmp/fake"; echo "FAIL: message passing $first: 1 torn values"; } > "$tmp/fake1"
if check_no_fail "$tmp/fake1" >/dev/null; then echo "mp: FAILED: check_no_fail accepts a FAIL line"; exit 1; fi
nfake=$((nfake + 1))

# check_mut_verdicts LOG ROUNDS: LOG (a mutant report) has, for each of its `mode=mutate` rows,
# exactly one verdict, and nothing else: the forbidden outcome ROUNDS times in ROUNDS rounds,
# which is also what that row reports.
check_mut_verdicts() {
  awk -v R="$2" '
    /^mp [^ ]*: mode=mutate / {
      p = $2; sub(/:$/, "", p); f[p] = ""; r[p] = ""
      for (i = 3; i <= NF; i++) { split($i, kv, "="); if (kv[1] == "forbidden") f[p] = kv[2]; if (kv[1] == "rounds") r[p] = kv[2] }
    }
    /^FAIL: / {
      p = $4; sub(/:$/, "", p)
      if (p in v) { print "a second verdict for " p; bad = 1 }
      v[p] = $0
    }
    END {
      for (p in f) {
        want = "FAIL: message passing " p ": forbidden outcome (flag published, data 0) " R " times in " R " rounds x 256 instances"
        if (!(p in v)) { print "no verdict for " p; bad = 1 }
        else if (v[p] != want || f[p] != R || r[p] != R) { print "the verdict for " p " is not " R " times in " R " rounds, as its row: " v[p]; bad = 1 }
      }
      for (p in v) if (!(p in f)) { print "a verdict without a row: " v[p]; bad = 1 }
      exit bad
    }' "$1" || { echo "mp: FAILED: $1: the mutant's verdicts do not match its report"; return 1; }
}
# Its negative controls: a complete mutant report passes; the same with every verdict saying
# `0 times in 0 rounds`, or with one verdict missing, does not.
sed "s|.*|mp &: $mgood|" "$tmp/want" > "$tmp/fake"
sed "s|.*|FAIL: message passing &: forbidden outcome (flag published, data 0) 1000 times in 1000 rounds x 256 instances|" "$tmp/want" >> "$tmp/fake"
check_mut_verdicts "$tmp/fake" 1000 >/dev/null || { echo "mp: FAILED: check_mut_verdicts rejects a mutant report"; exit 1; }
sed 's| 1000 times in 1000 rounds | 0 times in 0 rounds |' "$tmp/fake" > "$tmp/fake1"
grep -vF "FAIL: message passing $first:" "$tmp/fake" > "$tmp/fake2"
for f in "$tmp/fake1" "$tmp/fake2"; do
  ! cmp -s "$tmp/fake" "$f" || { echo "mp: FAILED: a fabricated mutant report is unchanged"; exit 1; }
  if check_mut_verdicts "$f" 1000 >/dev/null; then echo "mp: FAILED: check_mut_verdicts accepts $f"; exit 1; fi
  nfake=$((nfake + 1))
done
[ "$nfake" -eq 40 ] || { echo "mp: FAILED: ran $nfake of the checkers' 40 negative controls"; exit 1; }
echo "mp: report checker: rejects all $nfake broken reports"

echo "mp: clean run"
run_native "the clean run" "$deadline" "$tmp/clean.log" "$tmp/mp_test" "$rounds"
cat "$tmp/clean.log"
[ "$st" -eq 0 ] || { echo "mp: FAILED: the clean run exited $st"; exit 1; }
check_no_fail "$tmp/clean.log" || exit 1
check_pairs "$tmp/clean.log" || exit 1
grep -qx "mp: classifier self-test: $ncases cases" "$tmp/clean.log" || { echo "mp: FAILED: the classifier self-test did not run $ncases cases"; exit 1; }
check_report "$tmp/clean.log" "$rounds" clean || exit 1
grep -q "^mp: ok: $nwant pairs," "$tmp/clean.log" || { echo "mp: FAILED: no complete ok line for $nwant pairs"; exit 1; }

# only_fails LOG PATTERN: every FAIL line of LOG matches the extended regular expression PATTERN.
only_fails() {
  grep '^FAIL: ' "$1" | grep -Ev "$2" > "$tmp/other" || true
  [ ! -s "$tmp/other" ] || { echo "mp: FAILED: $1 failed for another reason:"; cat "$tmp/other"; exit 1; }
}

echo "mp: the mutant (--mutate: ROUNDS rendezvous rounds per pair, one writer-swapped instance each)"
run_native "the mutant" "$deadline" "$tmp/mut.log" "$tmp/mp_test" "$rounds" --mutate
grep '^FAIL' "$tmp/mut.log" || true
[ "$st" -eq 1 ] || { echo "mp: FAILED: the mutant exited $st, not 1"; exit 1; }
only_fails "$tmp/mut.log" ': forbidden outcome \(flag published, data 0\) [0-9]+ times in [0-9]+ rounds x 256 instances$'
sed -n 's/^FAIL: message passing \([^ ]*\): forbidden outcome .*/\1/p' "$tmp/mut.log" | sort > "$tmp/mgot"
cmp -s "$tmp/want" "$tmp/mgot" || { echo "mp: FAILED: the mutant's forbidden outcomes are not exactly the expected pairs:"; diff "$tmp/want" "$tmp/mgot" || true; exit 1; }
check_pairs "$tmp/mut.log" || exit 1
check_report "$tmp/mut.log" "$rounds" mutate || exit 1
check_mut_verdicts "$tmp/mut.log" "$rounds" || exit 1
grep -q "^$nwant failures in $nwant pairs\$" "$tmp/mut.log" || { echo "mp: FAILED: the mutant's summary is not $nwant failures in $nwant pairs"; exit 1; }

echo "mp: --inject-retry (a forbidden outcome in the first of two checked attempts)"
run_native "--inject-retry" "$deadline" "$tmp/retry.log" "$tmp/mp_test" "$rounds" --inject-retry
grep '^FAIL' "$tmp/retry.log" || true
[ "$st" -eq 1 ] || { echo "mp: FAILED: --inject-retry exited $st, not 1"; exit 1; }
[ "$(grep -c '^FAIL: ' "$tmp/retry.log")" -eq 1 ] &&
  grep -Eqx "FAIL: message passing $firstre: forbidden outcome \(flag published, data 0\) 1 times in [0-9]+ rounds x 256 instances" "$tmp/retry.log" ||
  { echo "mp: FAILED: --inject-retry did not fail with exactly its one forbidden outcome"; exit 1; }
check_first "$tmp/retry.log" || exit 1
check_report "$tmp/retry.log" "$rounds" retry || exit 1
grep -qx "1 failures in 1 pairs" "$tmp/retry.log" || { echo "mp: FAILED: --inject-retry's summary"; exit 1; }

echo "mp: --inject-torn (a skipped flag read and a skipped data read in the first of two attempts)"
run_native "--inject-torn" "$deadline" "$tmp/torn.log" "$tmp/mp_test" "$rounds" --inject-torn
grep '^FAIL' "$tmp/torn.log" || true
[ "$st" -eq 1 ] || { echo "mp: FAILED: --inject-torn exited $st, not 1"; exit 1; }
[ "$(grep -c '^FAIL: ' "$tmp/torn.log")" -eq 1 ] &&
  grep -qx "FAIL: message passing $first: 2 torn values in the clean-order attempts" "$tmp/torn.log" ||
  { echo "mp: FAILED: --inject-torn did not fail with exactly its torn-value line"; exit 1; }
check_first "$tmp/torn.log" || exit 1
check_report "$tmp/torn.log" "$rounds" torn || exit 1
grep -qx "1 failures in 1 pairs" "$tmp/torn.log" || { echo "mp: FAILED: --inject-torn's summary"; exit 1; }

# The second worker's creation fails, with the first already running: exit 2 at once (a driver
# that waited for the started worker would hang, and miss this deadline).
echo "mp: worker start failure (--fail-worker-start: the second of two)"
run_native "the worker start check" 30 "$tmp/start.log" "$tmp/mp_test" "$rounds" --fail-worker-start
cat "$tmp/start.log"
[ "$st" -eq 2 ] && grep -qx 'mp: cannot start worker thread 1: Resource temporarily unavailable' "$tmp/start.log" ||
  { echo "mp: FAILED: with its second worker unable to start the driver exited $st, not 2 with its diagnostic"; exit 1; }

lxa_compare "$tmp"
echo "mp: ok: $nwant pairs clean; the mutant showed the forbidden outcome in all $nwant; the injections and the checkers' $nfake broken reports were caught; the worker start failure was caught"
