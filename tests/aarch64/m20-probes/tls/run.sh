#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Milestone 20, step 20.0: the TLS probes (black-box runs of `as`, `ld`, `gcc` and the dynamic
# loader). Usage: tls/run.sh OUTDIR. Writes raw outputs under OUTDIR/tls/ and one row per probe
# to OUTDIR/tls/summary.tsv (probe, config, result, expected per the plan, verdict).
#
# Tools by their native names on PATH (gcc, as, ld, objdump, readelf). Every AArch64 program is
# run under ${LXA_EXEC:-} (empty natively; `qemu-aarch64 -L SYSROOT` in cross runs).
# LXA_M20_CONFIG names the configuration in the summary (default: native, or `cross`).
# LXA_M20_EXTRA_BIN: space-separated binutils directories (as, ld, objdump, readelf under native
# names) whose assemble-and-link-only probes are run too.
#
# Exit status 0 when the probes ran: an unexpected result is data, recorded as CONTRADICTS.
# Nonzero only when the probes could not run.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
[ $# -eq 1 ] || { echo "usage: $0 OUTDIR" >&2; exit 2; }
if [ "$(uname -m)" != aarch64 ] && [ -z "${LXA_EXEC:-}" ]; then
  echo "tls/run.sh: not on aarch64 and LXA_EXEC is unset" >&2
  exit 2
fi
for t in gcc as ld objdump readelf python3; do
  command -v "$t" >/dev/null || { echo "tls/run.sh: $t not on PATH" >&2; exit 2; }
done
mkdir -p "$1"
exec python3 -I "$here/tls_probe.py" "$(cd "$1" && pwd)"
