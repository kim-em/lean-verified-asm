#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# AArch64 frames harness (milestone 17, step 17.8; the CI step "AArch64: frames harness"):
# first check_cfi.py's self-tests; then, for each seed, generate COUNT random frame functions
# and the directed ones with a64-frames-gen (the host build, run natively), assemble them with
# the AArch64 `as --fatal-warnings` on PATH, link them -pie with the C driver and trampoline
# (`gcc`), run the result under `${LXA_EXEC:-}` (preservation of x19-x29, x30 and sp, the
# argument registers and the general-purpose save area, slots, traps, early returns, the
# helpers' stack arguments, sp alignment at every helper entry and trap, unwinding with
# _Unwind_Backtrace from helpers and traps, large frames on stacks of their own), and check every
# unwind row against the instructions (check_cfi.py on the object, which also checks sp's
# alignment at every instruction boundary). Milestone 21 (step 21.15): the random and directed
# frames include protected, dynamic (mark, dynAlloc and release, or alloca), BTI-padded and
# signed ones (`autiasp; ret` and `retaa`), whose unwind rows check_cfi.py checks with the RA
# state (column 34); and the RA-state control: the first seed's frames.s without its
# `.cfi_negate_ra_state` lines must make libgcc's unwinder fail at the first signed case that
# traps or calls, and check_cfi.py report the rows. Natively (LXA_EXEC unset) the driver's
# --sigbus-selftest must see a load through a misaligned sp fault, so the run's SIGBUS handler
# would catch one; under QEMU, which never faults on a misaligned sp, that check is skipped
# and the skip is printed.
#
#   tests/aarch64/frames/run.sh [COUNT] [SEED...]        (arm64; default: 150 cases, seed 1)
#   PATH=$CROSS/wrap:$PATH LXA_EXEC="qemu-aarch64 -L $SYSROOT" tests/aarch64/frames/run.sh
set -euo pipefail
cd "$(dirname "$0")/../../.."
count=${1:-150}; shift || true
seeds=("$@"); [ ${#seeds[@]} -eq 0 ] && seeds=(1)
read -r -a exec_prefix <<< "${LXA_EXEC:-}"
if [ -z "${LXA_EXEC:-}" ] && [ "$(uname -m)" != aarch64 ]; then
  echo "frames: on $(uname -m), set LXA_EXEC to an AArch64 emulator (e.g. qemu-aarch64 -L SYSROOT)"
  exit 2
fi
lake build a64-frames-gen >/dev/null || { echo "frames: build failed"; exit 2; }
gen=$PWD/.lake/build/bin/a64-frames-gen
dir=tests/aarch64/frames
# Every image linked here must be a PIE in the loader's view (tests/aarch64/elf_view.py check:
# no TEXTREL, a stack that is exactly RW).
pieview() { python3 -I tests/aarch64/elf_view.py check "$1" pie; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
timeout_s=${LXA_FRAMES_TIMEOUT:-600}
fail=0
echo "as: $(command -v as): $(as --version | head -1)"
echo "objdump: $(command -v objdump): $(objdump --version | head -1)"
python3 "$dir/check_cfi.py" --self-test || fail=1
gcc -fPIE -O1 -Wall -Wextra -Werror -c -o "$tmp/trampoline.o" "$dir/trampoline.S" ||
  { echo "frames: trampoline.S does not assemble"; exit 1; }
if [ -z "${LXA_EXEC:-}" ]; then
  printf '#define FRAMES_NCASES 0\nstatic const struct frames_case frames_cases[1];\n' > "$tmp/frames_cases.h"
  gcc -fPIE -O1 -I"$tmp" -o "$tmp/sigbus" "$dir/driver.c" "$tmp/trampoline.o" -pie
  pieview "$tmp/sigbus" || fail=1
  "$tmp/sigbus" --sigbus-selftest || fail=1
else
  echo "frames: skipped under QEMU (LXA_EXEC set): the native SIGBUS self-test of a misaligned"\
    "sp (QEMU user mode never faults on one, step 17.0a's probe 3); sp's alignment is still"\
    "checked at every helper entry, every trap and, statically, every instruction boundary"
fi
for seed in "${seeds[@]}"; do
  out=$tmp/$seed
  "$gen" "$seed" "$count" "$out"
  as --fatal-warnings -o "$out/frames.o" "$out/frames.s" 2> "$out/as.err" ||
    { echo "seed $seed: as rejects frames.s:"; head -5 "$out/as.err"; fail=1; continue; }
  # frames.o must carry the printer's stack note (elf_view.py stacknote: one empty .note.GNU-stack, no flags).
  python3 -I tests/aarch64/elf_view.py stacknote "$out/frames.o" || fail=1
  gcc -fPIE -O1 -Wall -Wextra -Werror -I"$out" -c -o "$out/driver.o" "$dir/driver.c"
  gcc -pie -o "$out/frames_test" "$out/driver.o" "$tmp/trampoline.o" "$out/frames.o"
  pieview "$out/frames_test" || fail=1
  echo -n "seed $seed: "
  st=0; timeout "$timeout_s" "${exec_prefix[@]}" "$out/frames_test" > "$out/run.log" 2>&1 || st=$?
  if [ $st -ne 0 ] || ! tail -n 1 "$out/run.log" | grep -Eq '^frames: [0-9]+ cases .*, 0 failures$'; then
    [ $st -eq 124 ] && echo "timed out after $timeout_s s"
    echo "FAIL (exit $st):"; head -n 30 "$out/run.log"; fail=1
  else
    tail -n 1 "$out/run.log"
  fi
  # Exactly the generated functions, gen_f0 .. gen_f<n-1>, from the case table.
  n=$(sed -n 's/^#define FRAMES_NCASES \([0-9][0-9]*\)$/\1/p' "$out/frames_cases.h")
  python3 "$dir/check_cfi.py" --expect "${n:?no FRAMES_NCASES in frames_cases.h}" "$out/frames.o" || fail=1
done
# The RA-state control (milestone 21, step 21.15): the first seed's frames.s without its
# `.cfi_negate_ra_state` lines, so every row says the return address is unsigned. libgcc's
# unwinder must then fail at the first signed case that traps or calls (the run stops there,
# by a fault or a reported failure, and no earlier case fails), and check_cfi.py must report the
# rows (a rule's word or register holding the signed return address).
s1=$tmp/${seeds[0]}; ctl=$tmp/ra-control; mkdir -p "$ctl"
first=$(sed -n 's/^  {gen_f\([0-9]*\), "[A-Z][A-Z]*", [0-9]*, [0-9]*ul, [0-9]*, [12]},$/\1/p' \
  "$s1/frames_cases.h" | awk 'NR == 1')
if [ -z "$first" ]; then
  echo "ra-state control: FAIL: seed ${seeds[0]} has no signed case that traps or calls"; fail=1
else
  grep -v '^	\.cfi_negate_ra_state$' "$s1/frames.s" > "$ctl/frames.s"
  as --fatal-warnings -o "$ctl/frames.o" "$ctl/frames.s"
  gcc -pie -o "$ctl/frames_test" "$s1/driver.o" "$tmp/trampoline.o" "$ctl/frames.o"
  st=0; timeout "$timeout_s" "${exec_prefix[@]}" "$ctl/frames_test" > "$ctl/run.log" 2>&1 || st=$?
  got=$(grep -m 1 '^case ' "$ctl/run.log" || true)
  if [ $st -eq 0 ] || [ $st -eq 124 ] || ! [[ $got =~ ^case\ $first[:\ ] ]]; then
    echo "ra-state control: FAIL: expected the run to fail first at case $first (exit $st):"
    head -n 5 "$ctl/run.log"; fail=1
  else
    echo "ra-state control: the unwinder fails at the first signed case, $first (exit $st): $got"
  fi
  n1=$(sed -n 's/^#define FRAMES_NCASES \([0-9][0-9]*\)$/\1/p' "$s1/frames_cases.h")
  if python3 "$dir/check_cfi.py" --expect "$n1" "$ctl/frames.o" > "$ctl/cfi.log" 2>&1 ||
      ! grep -q 'it holds signed' "$ctl/cfi.log"; then
    echo "ra-state control: FAIL: check_cfi.py does not report the rows:"; tail -n 3 "$ctl/cfi.log"
    fail=1
  else
    echo "ra-state control: check_cfi.py reports the rows ($(tail -n 1 "$ctl/cfi.log"))"
  fi
fi
[ $fail -eq 0 ] && echo "frames: ok"
exit $fail
