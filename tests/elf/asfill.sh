#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Assembler-fill sweep (tests/AsFillSweep.lean): `.p2align k` with no fill (`Item.align k
# .assembler`) at every padding below 512 and a sample up to 2^16 - 1, after an instruction and
# after data, and after items that must not change which came last. The object writer
# reproduces GNU `as` 2.46's fill (`X86Asm.Elf.asCodeFill`):
# * with `as` 2.46 or later, every section of the direct object must be byte-identical to
#   `as`'s (no alternative encodings: padding is not an instruction the encoder chooses), and
#   the objects equal after normalisation (tests/elf/compare.py);
# * an older `as` chooses other no-ops (2.41 puts the 11-byte ones first), so then only every
#   section's size is compared (the layout, which does not depend on the fill).
#   tests/elf/asfill.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
. tests/elf/lib.sh
lake build asfill-sweep >/dev/null
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/asfill-sweep "$tmp"
as --64 --fatal-warnings "$tmp/asfill.s" -o "$tmp/asfill.o"
v=$(lxa_as_version)
exact=0; lxa_version_ge "$v" 2.46 && exact=1
python3 - "$tmp/asfill.o" "$tmp/asfill.lxa.o" "$exact" "$v" <<'PY'
import struct, sys
def sections(path):
    b = open(path, "rb").read()
    shoff, = struct.unpack_from("<Q", b, 0x28)
    shentsize, shnum, shstrndx = struct.unpack_from("<HHH", b, 0x3a)
    sh = [struct.unpack_from("<IIQQQQIIQQ", b, shoff + k * shentsize) for k in range(shnum)]
    so = sh[shstrndx][4]
    out = {}
    for h in sh:
        name = b[so + h[0]:b.index(b"\0", so + h[0])].decode()
        if name.startswith(".t") or name in (".data", ".bss"):
            out[name] = (h[5], b[h[4]:h[4] + h[5]] if h[1] != 8 else None)
    return out
a, d = sections(sys.argv[1]), sections(sys.argv[2])
exact, v = sys.argv[3] == "1", sys.argv[4]
bad = []
if set(a) != set(d):
    bad.append(f"sections differ: only in as {sorted(set(a) - set(d))[:5]}, only in the writer {sorted(set(d) - set(a))[:5]}")
for n in sorted(set(a) & set(d)):
    (sa, ba), (sd, bd) = a[n], d[n]
    if sa != sd:
        bad.append(f"{n}: size {sa} in as, {sd} from the writer")
    elif exact and ba != bd:
        i = next(k for k in range(sa) if ba[k] != bd[k])
        bad.append(f"{n}: bytes differ from offset {i}: as {ba[i:i + 16].hex()}, writer {bd[i:i + 16].hex()}")
for m in bad[:20]:
    print("FAIL asfill: " + m)
code = sum(1 for n in a if n.startswith(".t"))
if code < 2000:
    bad.append(f"only {code} code sections")
    print(f"FAIL asfill: only {code} code sections")
what = "bytes and sizes" if exact else f"sizes only (as {v} is older than 2.46, whose fill the writer follows)"
print(f"asfill: {len(a)} sections compared ({what}), {len(bad)} differences")
sys.exit(1 if bad else 0)
PY
if [ $exact -eq 1 ]; then python3 tests/elf/compare.py "$tmp/asfill.o" "$tmp/asfill.lxa.o"; fi
