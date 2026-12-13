#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Displacement and moffs sweep (tests/DispSweep.lean): every memory operand form at the
# boundaries of the displacement widths and of the encoder's narrowing, at 64- and 32-bit
# address sizes, as one-instruction programs. The object writer must either match `as`
# byte for byte or refuse, and refuse only where `as` would write another length:
# * the accepted instructions, in one program: its .text must be byte-identical to `as`'s,
#   and the objects equal (tests/elf/compare.py);
# * each refused instruction: `as --fatal-warnings` must reject its source, or the encoder must
#   be unable to encode it, or `as` must encode it with another length than the encoder's.
#   tests/elf/dispsweep.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build disp-sweep >/dev/null
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/disp-sweep "$tmp"
as --64 --fatal-warnings "$tmp/accepted.s" -o "$tmp/accepted.o"
objcopy -O binary -j .text "$tmp/accepted.o" "$tmp/as.text"
objcopy -O binary -j .text "$tmp/accepted.lxa.o" "$tmp/lxa.text"
if ! cmp -s "$tmp/as.text" "$tmp/lxa.text"; then
  echo "FAIL: accepted.s: .text differs from as's; the first difference (as <, writer >):"
  diff <(objdump -d "$tmp/accepted.o" | tail -n +7) <(objdump -d "$tmp/accepted.lxa.o" | tail -n +7) |
    head -n 6
  exit 1
fi
python3 tests/elf/compare.py "$tmp/accepted.o" "$tmp/accepted.lxa.o"
python3 - "$tmp/refused" <<'PY'
import os, struct, subprocess, sys
d = sys.argv[1]
def text_size(path):
    b = open(path, "rb").read()
    shoff, = struct.unpack_from("<Q", b, 0x28)
    shentsize, shnum, shstrndx = struct.unpack_from("<HHH", b, 0x3a)
    sh = [struct.unpack_from("<IIQQQQIIQQ", b, shoff + k * shentsize) for k in range(shnum)]
    strtab = sh[shstrndx]
    for h in sh:
        o = strtab[4] + h[0]
        if b[o:b.index(b"\0", o)] == b".text":
            return h[5]
    raise SystemExit(f"{path}: no .text")
n = rejected = noenc = differs = 0
bad = []
for f in sorted(os.listdir(d)):
    if not f.endswith(".s"):
        continue
    n += 1
    base = os.path.join(d, f[:-2])
    enc = open(base + ".len").read().strip()
    r = subprocess.run(["as", "--64", "--fatal-warnings", base + ".s", "-o", base + ".o"],
                       capture_output=True)
    if r.returncode != 0:
        rejected += 1
        continue
    got = text_size(base + ".o") - 1  # without the ret
    if enc == "-":
        noenc += 1
    elif got == int(enc):
        src = open(base + ".s").read().splitlines()[1].strip()  # after `.section .text`
        bad.append(f"{base}.s: refused, but as encodes it in {got} bytes, as the encoder does: "
                   + src)
    else:
        differs += 1
for b in bad[:20]:
    print("FAIL " + b)
print(f"disp-sweep: {n} refused: {rejected} rejected by as, {noenc} the encoder cannot encode, "
      f"{differs} of another length in as, "
      f"{len(bad)} refused needlessly")
sys.exit(1 if bad else 0)
PY
