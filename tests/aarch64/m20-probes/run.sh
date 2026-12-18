#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
# Milestone 20, step 20.0: the probes (no PR to main; results feed the plan).
#
#   tests/aarch64/m20-probes/run.sh OUTDIR
#
# Runs every probe family and writes its raw results under OUTDIR/<family>/:
#   features  the guest's CPU features (auxiliary vector, ID registers, CTR_EL0);
#             natively also /proc/cpuinfo and the sysfs MIDR_EL1
#   align     the Q2 alignment-order matrix (align/), analysed by align/analyze.py
#   litmus    message-passing and store-buffering feasibility (litmus/)
#   forms     the new instruction forms against `as` (forms/run.sh)
#   gcc       GCC's atomic sequences and the atomicsabi64 comparison (gcc/run.sh)
#   tls       the TLS relocations, relaxations and loader facts (tls/run.sh)
#
# The repo's AArch64 conventions apply (docs/AARCH64-TOOLCHAIN.md): tools by their
# native names on PATH, and every AArch64 program run through ${LXA_EXEC:-}, empty
# natively, `qemu-aarch64 -L SYSROOT` in cross runs.
#
# Environment:
#   LXA_M20_CPUS      QEMU CPU models for the per-CPU families (features, align,
#                     litmus); default every model `$LXA_EXEC -cpu help` lists.
#                     Ignored natively, where the one configuration is "native".
#   LXA_M20_FAMILIES  the families to run (default: features align litmus forms gcc tls)
#   LXA_M20_LITMUS    "ITERATIONS SECONDS" per litmus test (default natively
#                     "2000000 20", under QEMU "200000 10")
# Further binutils directories in LXA_M20_EXTRA_BIN and compilers in
# LXA_M20_EXTRA_GCC are used by the forms, gcc and tls families.
#
# Exit status: 0 when every family ran. A probe result that contradicts the plan is
# data, recorded in the outputs, not a failure.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
out=${1:?usage: run.sh OUTDIR}
mkdir -p "$out"
out=$(cd "$out" && pwd)

read -r -a ex <<< "${LXA_EXEC:-}"
if [ "$(uname -m)" != aarch64 ] && [ ${#ex[@]} -eq 0 ]; then
  echo "run.sh: not on aarch64 and LXA_EXEC is unset; set it to the emulator command" >&2
  exit 2
fi

families=${LXA_M20_FAMILIES:-features align litmus forms gcc tls}
has() { case " $families " in *" $1 "*) return 0;; *) return 1;; esac; }

if [ ${#ex[@]} -eq 0 ]; then
  cpus=native
  litmus_args=${LXA_M20_LITMUS:-2000000 20}
else
  if [ -n "${LXA_M20_CPUS:-}" ]; then
    cpus=$LXA_M20_CPUS
  else
    # qemu-aarch64 -cpu help exits 1 after listing the models
    cpus=$( { timeout 60 "${ex[@]}" -cpu help || true; } | awk 'NR > 1 { print $1 }' | tr '\n' ' ')
  fi
  litmus_args=${LXA_M20_LITMUS:-200000 10}
fi

build=$out/build
mkdir -p "$build"

# The tools, recorded with every run.
{
  echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "host: $(uname -a)"
  echo "LXA_EXEC: ${LXA_EXEC:-<native>}"
  [ ${#ex[@]} -gt 0 ] && echo "emulator: $(timeout 60 "${ex[0]}" --version | head -1)"
  echo "gcc: $(gcc --version | head -1)"
  echo "as: $(as --version | head -1)"
  echo "ld: $(ld --version | head -1)"
  echo "libc: $(gcc -print-file-name=libc.so.6)"
  echo "cpus: $cpus"
  echo "families: $families"
} > "$out/VERSIONS"
cat "$out/VERSIONS"

# One program per per-CPU family, built once (static, so the emulator needs no sysroot).
cc_static() { gcc -O2 -static -Wall -I"$here/common" "$@"; }
if has features; then
  cc_static -o "$build/features" "$here/common/features.c"
fi
if has align; then
  python3 "$here/align/gen.py" "$build"
  cc_static -O1 -I"$build" -o "$build/align" "$here/align/align.c" "$build/cases.S"
fi
if has litmus; then
  cc_static -pthread -o "$build/litmus" "$here/litmus/litmus.c"
fi

# The command prefix that runs an AArch64 program under CPU configuration $1.
prefix() {
  if [ "$1" = native ]; then pre=(); else pre=("${ex[@]}" -cpu "$1"); fi
}

if has features; then
  mkdir -p "$out/features"
  if [ "${cpus}" = native ]; then
    cat /proc/cpuinfo > "$out/features/proc-cpuinfo.txt" || true
    for f in /sys/devices/system/cpu/cpu*/regs/identification/midr_el1; do
      [ -r "$f" ] && echo "$f $(cat "$f")"
    done > "$out/features/sysfs-midr.txt" || true
    (lscpu || true) > "$out/features/lscpu.txt" 2>&1
    uname -a > "$out/features/uname.txt"
  fi
  for cpu in $cpus; do
    prefix "$cpu"
    timeout 120 "${pre[@]}" "$build/features" > "$out/features/$cpu.txt" 2>&1 \
      || echo "features: $cpu exited $?" >> "$out/features/$cpu.txt"
  done
fi

if has align; then
  mkdir -p "$out/align"
  for cpu in $cpus; do
    prefix "$cpu"
    timeout 600 "${pre[@]}" "$build/align" > "$out/align/$cpu.tsv" 2> "$out/align/$cpu.err" \
      || echo "align: $cpu exited $?" >&2
  done
  python3 "$here/align/analyze.py" "$out/align" > "$out/align/analysis.txt"
  cat "$out/align/analysis.txt"
fi

if has litmus; then
  mkdir -p "$out/litmus"
  read -r lit_n lit_s <<< "$litmus_args"
  for cpu in $cpus; do
    prefix "$cpu"
    timeout 900 "${pre[@]}" "$build/litmus" "$lit_n" "$lit_s" > "$out/litmus/$cpu.tsv" 2>&1 \
      || echo "litmus: $cpu exited $?" >&2
  done
fi

failed=
for fam in forms gcc tls; do
  if has "$fam"; then
    echo "== $fam"
    # A family that fails is reported, and the others still run.
    timeout 2400 "$here/$fam/run.sh" "$out" || { echo "run.sh: family $fam failed ($?)" >&2; failed="$failed $fam"; }
  fi
done
if [ -n "$failed" ]; then
  echo "m20 probes: families failed:$failed; results in $out" >&2
  exit 1
fi
echo "m20 probes: done, results in $out"
