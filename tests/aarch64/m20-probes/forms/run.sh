#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
# Milestone 20, step 20.0: the forms probe. Usage: forms/run.sh OUTDIR
# Assembles every new form with the `as` on PATH and with each directory of
# LXA_M20_EXTRA_BIN (space-separated; each holds `as` and `objdump`). Writes OUTDIR/forms/.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?usage: forms/run.sh OUTDIR}/forms
mkdir -p "$out"
read -r -a extra <<< "${LXA_M20_EXTRA_BIN:-}"
python3 -I "$here/probe.py" "$out" "" "${extra[@]}"
