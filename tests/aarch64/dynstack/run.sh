#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 dynamic-stack harness (milestone 21, step 21.13; generator tests/A64DynStackGen.lean),
# the AArch64 counterpart of tests/dynstack/run.sh:
#   tests/aarch64/dynstack/run.sh [SEED...]                                    (arm64; seed 1)
#   PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/dynstack/run.sh
# Follows docs/AARCH64-TOOLCHAIN.md: the AArch64 `gcc` and `as` under their native names, every
# AArch64 program run under `${LXA_EXEC:-}`, bounded by `timeout ${LXA_DYNSTACK_TIMEOUT:-600}`
# (seconds). Further AArch64 binutils can be given in LXA_A64_EXTRA_BIN (directories of tools
# under their native names, separated by spaces): the harness then runs once more with each,
# first on PATH and given to `gcc -B` (gcc must resolve `as` and `ld` there).
#
# For each seed and each code model (nonpic: a -no-pie executable; pie: a PIE; pic: a shared
# library loaded by a PIE, whose callbacks must each have an R_AARCH64_JUMP_SLOT and no
# R_AARCH64_GLOB_DAT in libdyn.so), a64-dynstack-gen writes the dynamic-frame functions (dyn.s,
# checked by `emit` for that model); they are assembled with `as --fatal-warnings`, linked with
# the C driver and the trampoline, and run (driver.c, mode all: claims 1-4, which must report no
# failure), once with the system's page size and once with the guard fixture's mappings rounded
# to 64 KiB pages (the driver's PAGE argument: QEMU user mode has no 64 KiB-page mode). Then each
# claim's negative control, a copy of dyn.s with the feature taken out by control.py, linked the
# same way, must fail that claim, every case of it, with exactly the summary `expect` gives:
#   noprobe    (claim 4) no probes: every guard case reaches the sentinel without a fault, with
#              the system's pages and with 64 KiB ones (noprobe-64k);
#   norelease  (claim 1) no write of sp by the loops' releases: sp at the callback moves in every
#              run of more than one iteration, sp at the loop's exit is not its entry's in every
#              run (N = 1 included), and no other check fails;
#   lastrelease  (claim 1) the last iteration's release skipped: in every run (N = 1 included)
#              the exit check fails and no other check does;
#   staticcfa  (claim 3) dyn_unwind with a static frame's CFI (the CFA on sp): in every unwinding
#              case the only failures are named unwind assertions at the probe with the blocks
#              live, and none faults.
# The probe-less control must also run exactly the positive run's guard cases (the driver's
# "guard case:" lines), with each page geometry.
# The controls of claim 2 (a block released before the call is overwritten) and of the
# trampoline's checks (sp moved, x19 changed) are in the driver's mode all.
# Prints "a64-dynstack: ok" when every run is as expected.
set -uo pipefail
export LC_ALL=C
self="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
if [ -n "${LXA_A64_EXTRA_BIN:-}" ] && [ -z "${LXA_A64_DYNSTACK_INNER:-}" ]; then
  abs=""
  for d in $LXA_A64_EXTRA_BIN; do
    a=$(cd "$d" 2>/dev/null && pwd -P) ||
      { echo "a64-dynstack: LXA_A64_EXTRA_BIN: no directory $d"; exit 2; }
    for t in as ld; do
      [ -x "$a/$t" ] || { echo "a64-dynstack: LXA_A64_EXTRA_BIN: no executable $a/$t"; exit 2; }
    done
    abs="$abs $a"
  done
  st=0
  LXA_A64_DYNSTACK_INNER=1 "$self" "$@" || st=$?
  for d in $abs; do
    s=0; LXA_A64_DYNSTACK_INNER=1 LXA_A64_DYNSTACK_DIR="$d" PATH="$d:$PATH" "$self" "$@" || s=$?
    [ $s -gt $st ] && st=$s
  done
  exit $st
fi
cd "$(dirname "$0")/../../.."
seeds=("$@"); [ ${#seeds[@]} -eq 0 ] && seeds=(1)
read -r -a ex <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "a64-dynstack: on $(uname -m), set LXA_EXEC to an AArch64 emulator" \
    "(e.g. qemu-aarch64 -L SYSROOT)"
  exit 2
fi
B=()
if [ -n "${LXA_A64_DYNSTACK_DIR:-}" ]; then
  B=("-B$LXA_A64_DYNSTACK_DIR/")
fi
cc() { gcc ${B[@]+"${B[@]}"} "$@"; }
if [ -n "${LXA_A64_DYNSTACK_DIR:-}" ]; then
  for t in as ld; do
    got=$(cc -print-prog-name="$t")
    [ "$got" = "$LXA_A64_DYNSTACK_DIR/$t" ] ||
      { echo "a64-dynstack: gcc's $t is $got, not $LXA_A64_DYNSTACK_DIR/$t"; exit 2; }
  done
fi
lake build a64-dynstack-gen >/dev/null || { echo "a64-dynstack: build failed"; exit 2; }
gen=$PWD/.lake/build/bin/a64-dynstack-gen
dir=$PWD/tests/aarch64/dynstack
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
timeout_s=${LXA_DYNSTACK_TIMEOUT:-600}
fail=0
bad() { echo "FAIL: $*"; fail=1; }
echo "a64-dynstack: seeds ${seeds[*]}"
echo "as: $(command -v as): $(as --version | head -1)"
echo "gcc: $(command -v gcc)${B[*]:+ ${B[*]}}: $(gcc --version | head -1);" \
  "as for gcc: $(cc -print-prog-name=as); ld for gcc: $(cc -print-prog-name=ld)"
cflags=(-O1 -Wall -Wextra -Werror -rdynamic)

# link CM OUT SRC: assemble SRC and link it as code model CM into OUT/dynstack_test.
link() {
  local cm=$1 out=$2 src=$3
  as --fatal-warnings -o "$out/dyn.o" "$src" 2> "$out/as.err" ||
    { echo "as rejects $src:"; head -5 "$out/as.err"; return 1; }
  case $cm in
    nonpic) cc "${cflags[@]}" -fno-pie -no-pie -I"$out" -o "$out/dynstack_test" "$dir/driver.c" \
              "$dir/trampoline.S" "$out/dyn.o" ;;
    pie) cc "${cflags[@]}" -fPIE -pie -Wl,-z,text -I"$out" -o "$out/dynstack_test" "$dir/driver.c" \
           "$dir/trampoline.S" "$out/dyn.o" ;;
    pic) cc -shared -Wl,-z,text -o "$out/libdyn.so" "$out/dyn.o" && plt_ok "$out" &&
         cc "${cflags[@]}" -fPIE -pie -Wl,-z,text -I"$out" -o "$out/dynstack_test" "$dir/driver.c" \
           "$dir/trampoline.S" -L"$out" -ldyn -Wl,-rpath,"$out" ;;
  esac
}

# plt_ok OUT: in OUT/libdyn.so, every callback (the symbols OUT/dyn.o leaves undefined) has an
# R_AARCH64_JUMP_SLOT, so it is called through the PLT, and none an R_AARCH64_GLOB_DAT, so no
# call loads it from the GOT.
plt_ok() {
  local cbs n slots got ok=0
  cbs=$(readelf -sW "$1/dyn.o" | awk '$7 == "UND" && $8 != "" { print $8 }' | sort)
  slots=$(readelf -rW "$1/libdyn.so" | awk '$3 == "R_AARCH64_JUMP_SLOT" { print $5 }' | sort)
  got=$(readelf -rW "$1/libdyn.so" | awk '$3 == "R_AARCH64_GLOB_DAT" { print $5 }' | sort)
  n=$(grep -c . <<< "$cbs")
  [ -n "$cbs" ] || { echo "dyn.o has no undefined callback"; return 1; }
  for f in $cbs; do
    grep -qx "$f" <<< "$slots" || { echo "libdyn.so: no R_AARCH64_JUMP_SLOT for $f"; ok=1; }
    ! grep -qx "$f" <<< "$got" || { echo "libdyn.so: an R_AARCH64_GLOB_DAT for $f"; ok=1; }
  done
  [ $ok -eq 0 ] && echo "  libdyn.so: the $n callbacks through the PLT (R_AARCH64_JUMP_SLOT)"
  return $ok
}

# run OUT MODE SEED [PAGE]: run the driver; its last line in $line, its exit status in $st.
run() {
  st=0
  timeout "$timeout_s" ${ex[@]+"${ex[@]}"} "$1/dynstack_test" "$2" "$3" ${4:+"$4"} \
    > "$1/run.log" 2>&1 || st=$?
  line=$(tail -n 1 "$1/run.log")
  [ $st -eq 124 ] && echo "  timed out after $timeout_s s"
  return 0
}

# The summary each control must print, every one of its C cases failing the claim (C > 0; for
# the loops, M of them of more than one iteration).
expect() {
  local c=$2 m=${3:-M}
  case $1 in
    noprobe) echo "guard: $c cases, 0 faulted in the gap with the sentinel intact," \
      "$c reached the sentinel" ;;
    norelease) echo "loops: $c runs, $m of more than one iteration, $m with a moving sp," \
      "$c not restored at the loop's exit, 0 with another failure" ;;
    lastrelease) echo "loops: $c runs, $m of more than one iteration, 0 with a moving sp," \
      "$c not restored at the loop's exit, 0 with another failure" ;;
    staticcfa) echo "unwind: $c cases, $c failed only unwind assertions with the blocks live," \
      "0 failed another check, 0 faulted" ;;
  esac
}

for seed in "${seeds[@]}"; do
  for cm in nonpic pie pic; do
    base=$tmp/$seed-$cm
    "$gen" "$seed" "$cm" "$base" || { bad "a64-dynstack-gen $seed $cm"; continue; }
    if ! link "$cm" "$base" "$base/dyn.s"; then bad "linking ($seed $cm)"; continue; fi
    # Every claim; then again with the guard fixture's mappings in 64 KiB pages.
    for pg in "" 65536; do
      run "$base" all "$seed" $pg
      if [ $st -eq 0 ] && [[ $line =~ ^dynstack:\ ([0-9]+)\ checks,\ 0\ failures$ ]] &&
          [ "${BASH_REMATCH[1]}" -gt 0 ]; then
        echo "seed $seed $cm${pg:+ (pages of $pg)}: $line"
      else
        bad "seed $seed $cm${pg:+ (pages of $pg)}: exit $st: $line"
        grep '^FAIL' "$base/run.log" | head -20
      fi
      grep '^guard case: ' "$base/run.log" > "$base/cases${pg:+-64k}.txt"
    done
    for k in noprobe noprobe-64k norelease lastrelease staticcfa; do
      kind=${k%-64k}; pg=; [ "$k" = "$kind" ] || pg=65536
      out=$tmp/$seed-$cm-$k
      mkdir -p "$out"; cp "$base/dyn_cases.h" "$out/"
      python3 -I "$dir/control.py" "$base/dyn.s" "$kind" > "$out/dyn.s" ||
        { bad "control.py $kind ($seed $cm)"; continue; }
      if ! link "$cm" "$out" "$out/dyn.s"; then
        bad "linking the $kind control ($seed $cm)"; continue
      fi
      case $kind in
        noprobe) run "$out" guard "$seed" $pg ;;
        norelease|lastrelease) run "$out" loops "$seed" ;;
        staticcfa) run "$out" unwind "$seed" ;;
      esac
      c=$(sed -n 's/^[a-z]*: \([0-9][0-9]*\) .*/\1/p' <<< "$line")
      m=$(sed -n 's/^loops: [0-9]* runs, \([0-9][0-9]*\) of .*/\1/p' <<< "$line")
      if [ "$kind" = noprobe ]; then
        # The probe-less control runs exactly the positive run's guard cases, in order.
        grep '^guard case: ' "$out/run.log" > "$out/cases.txt"
        if [ -s "$out/cases.txt" ] && cmp -s "$out/cases.txt" "$base/cases${pg:+-64k}.txt"; then
          echo "seed $seed $cm: control $k: the positive run's" \
            "$(wc -l < "$out/cases.txt") guard cases"
        else
          bad "seed $seed $cm: control $k runs other guard cases than the positive run"
          diff "$base/cases${pg:+-64k}.txt" "$out/cases.txt" | head -5
        fi
      fi
      if [ $st -eq 0 ] && [ "${c:-0}" -gt 0 ] && [ "$line" = "$(expect "$kind" "$c" "$m")" ]; then
        echo "seed $seed $cm: control $k fails its claim, every case: $line"
      else
        bad "seed $seed $cm: control $k: exit $st: $line" \
          "(want: $(expect "$kind" "${c:-C}" "${m:-M}"))"
        tail -n 5 "$out/run.log"
      fi
    done
  done
done
[ $fail -eq 0 ] && echo "a64-dynstack: ok"
exit $fail
