#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The x86-64 message-passing test (tests/atomics/mp.c): generate the atomic blocks with
# atomics-gen (as tests/atomics/run.sh does), assemble with `as --fatal-warnings` (or, under
# LXA_EMIT=obj, take the direct object and compare it with `as`'s), link the pthreads driver,
# and run it natively with ROUNDS rounds per run (1000 to 256000). Then, checked here
# independently of the driver:
#   - the clean run must exit 0 with a complete report: the classifier self-test's 50 cases;
#     one line per pair, the pairs exactly the 27 written out below (each named by its
#     functions), no duplicates; on each line at least ROUNDS rounds, no forbidden outcome and
#     no torn value, the outcomes summing to rounds x 256, the reader inside the publication
#     window at least 10 times, and each negative control showing the forbidden outcome at
#     least 10 times in at least ROUNDS rounds; and the `ok` line;
#   - the same driver under --mutate (one writer-swapped round per pair, with a rendezvous
#     between the flag store and the data store) must exit 1, with a FAIL line for every one of
#     the 27 pairs giving the forbidden outcome in all 256 instances, and no other FAIL.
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

echo "mp: clean run"
st=0; "$tmp/mp_test" "$rounds" > "$tmp/clean.log" || st=$?
cat "$tmp/clean.log"
[ "$st" -eq 0 ] || { echo "mp: FAILED: the clean run exited $st"; exit 1; }
sed -n 's/^mp \([^ ]*\): .*/\1/p' "$tmp/clean.log" | sort > "$tmp/got"
[ -z "$(uniq -d "$tmp/got")" ] || { echo "mp: FAILED: duplicate pairs: $(uniq -d "$tmp/got" | tr '\n' ' ')"; exit 1; }
cmp -s "$tmp/want" "$tmp/got" || { echo "mp: FAILED: the pairs run are not the expected ones:"; diff "$tmp/want" "$tmp/got" || true; exit 1; }
grep -qx "mp: classifier self-test: $ncases cases" "$tmp/clean.log" || { echo "mp: FAILED: the classifier self-test did not run $ncases cases"; exit 1; }
# Each pair's counts (numeric comparisons).
awk -v min="$rounds" -v ni=256 -v want=10 '
  /^mp [^ :]*: / {
    delete v; for (i = 3; i <= NF; i++) { split($i, kv, "="); v[kv[1]] = kv[2] + 0 }
    ok = v["rounds"] >= min && v["forbidden"] == 0 && v["torn"] == 0 &&
      v["00"] + v["0d"] + v["fd"] == v["rounds"] * ni && v["0d"] >= want &&
      v["wswap"] >= want && v["wrounds"] >= min && v["rswap"] >= want && v["rrounds"] >= min
    if (!ok) { print "mp: FAILED: bad counts: " $0; bad = 1 }
    n++ }
  END { exit bad || n == 0 }' "$tmp/clean.log" || exit 1
grep -q "^mp: ok: $nwant pairs," "$tmp/clean.log" || { echo "mp: FAILED: no complete ok line for $nwant pairs"; exit 1; }

echo "mp: the mutant (--mutate: the checked runs publish the flag before the data, with a rendezvous)"
st=0; "$tmp/mp_test" "$rounds" --mutate > "$tmp/mut.log" || st=$?
grep '^FAIL' "$tmp/mut.log" || true
[ "$st" -eq 1 ] || { echo "mp: FAILED: the mutant exited $st, not 1"; exit 1; }
grep '^FAIL: ' "$tmp/mut.log" | grep -v ': forbidden outcome (flag published, data 0) 256 times in 1 rounds x 256 instances$' \
  > "$tmp/other" || true
[ ! -s "$tmp/other" ] || { echo "mp: FAILED: the mutant failed for another reason:"; cat "$tmp/other"; exit 1; }
sed -n 's/^FAIL: message passing \([^ ]*\): forbidden outcome .*/\1/p' "$tmp/mut.log" | sort > "$tmp/mgot"
cmp -s "$tmp/want" "$tmp/mgot" || { echo "mp: FAILED: the mutant's forbidden outcomes are not exactly the expected pairs:"; diff "$tmp/want" "$tmp/mgot" || true; exit 1; }
grep -q "^$nwant failures in $nwant pairs\$" "$tmp/mut.log" || { echo "mp: FAILED: the mutant's summary is not $nwant failures in $nwant pairs"; exit 1; }
lxa_compare "$tmp"
echo "mp: ok: $nwant pairs clean; the mutant showed the forbidden outcome in all $nwant"
