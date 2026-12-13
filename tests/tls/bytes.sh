#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The bytes of the general- and local-dynamic sequences of `Tls.address` (tls-gen's
# gen_pic.s, assembled with `as --fatal-warnings`) against gcc's (`gcc -O2 -fPIC -c`, as a black
# box), with `objdump -dr`. General dynamic, byte for byte with the same relocations at the same
# offsets: `66 48 8d 3d` + R_X86_64_TLSGD, then `66 66 48 e8` + R_X86_64_PLT32 __tls_get_addr
# (`data16 lea x@tlsgd(%rip), %rdi; data16 data16 rex.W call __tls_get_addr@PLT`, the TLS ABI's
# 16-byte sequence). Local dynamic: `48 8d 3d` + R_X86_64_TLSLD and `e8` + R_X86_64_PLT32 byte
# for byte; then the instruction with the R_X86_64_DTPOFF32 offset, looked for only in the same
# function and compared by its relocation (type and symbol), not by bytes (its destination
# and opcode may differ from gcc's: lea vs mov). Before the symbols are normalised for the
# comparison with gcc, the TLSGD, TLSLD and DTPOFF32 relocations of each of our accessors must
# target the accessor's own variable (`<var>_addr`, `<var>_inc`).
#
# Usage: tests/tls/bytes.sh [GCC]
set -euo pipefail
cd "$(dirname "$0")/../.."
cc=${1:-gcc}
lake build tls-gen >/dev/null
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/tls-gen "$tmp"
as --fatal-warnings "$tmp/gen_pic.s" -o "$tmp/gen.o"
cat > "$tmp/ref.c" <<'C'
extern __thread long lx_ext;
static __thread long lx_loc __attribute__((tls_model("local-dynamic"))) = 1;
long *gd(void) { return &lx_ext; }
long *ld(void) { return &lx_loc; }
C
"$cc" -O2 -fPIC -c -o "$tmp/ref.o" "$tmp/ref.c"
python3 - "$tmp/gen.o" "$tmp/ref.o" <<'PY'
import re, subprocess, sys
TLSREL = {"R_X86_64_TLSGD", "R_X86_64_TLSLD", "R_X86_64_DTPOFF32"}
wrong = []  # our accessors' TLS relocations against another variable
def insns(path):
    """The instructions: [offset, bytes, [(reloc offset - insn offset, type, symbol+addend)],
    function]."""
    out = subprocess.run(["objdump", "-dr", "-w", path], capture_output=True, text=True,
                         check=True).stdout
    res = []
    fn = None
    for line in out.splitlines():
        h = re.match(r"^[0-9a-f]+ <([^>]+)>:$", line)
        if h:
            fn = h.group(1)
            continue
        m = re.match(r"^\s*([0-9a-f]+):\t((?:[0-9a-f]{2} )+)", line)
        if not m:
            continue
        ins = [int(m.group(1), 16), m.group(2).split(), [], fn]
        res.append(ins)
        for off, typ, sym in re.findall(r"\t([0-9a-f]+): (R_X86_64_\w+)\t(\S+)", line):
            if fn.startswith("lx_") and typ in TLSREL:
                target = re.match(r"[^+-]+", sym).group(0)
                var = re.sub(r"(_ie)?_(addr|inc)$", "", fn)
                if target != var:
                    wrong.append(f"{path}: {fn}: {typ} targets {target}, not {var}")
            sym = re.sub(r"^(lx_\w+|\.tbss|\.tdata)", "SYM", sym)
            ins[2].append((int(off, 16) - ins[0], typ, sym))
    return res
def seqs(path):
    ins = insns(path)
    gd, ld, bad = set(), set(), []
    for i, (_, b, r, fn) in enumerate(ins):
        kinds = [t for (_, t, _) in r]
        if "R_X86_64_TLSGD" in kinds:
            gd.add(tuple((tuple(x[1]), tuple(x[2])) for x in ins[i:i + 2]))
        if "R_X86_64_TLSLD" in kinds:
            # the call, and the instruction with the DTPOFF32 offset, in the same function
            j = next((k for k in range(i + 2, len(ins)) if ins[k][3] == fn and
                      any(t == "R_X86_64_DTPOFF32" for (_, t, _) in ins[k][2])), None)
            if j is None:
                bad.append(f"{path}: {fn}: R_X86_64_TLSLD without a later R_X86_64_DTPOFF32 in the function")
                continue
            ld.add(tuple((tuple(x[1]), tuple(x[2])) for x in ins[i:i + 2] + [ins[j]]))
    return gd, ld, bad
ogd, old, obad = seqs(sys.argv[1])
rgd, rld, rbad = seqs(sys.argv[2])
ok = not obad and not rbad and not wrong
for b in obad + rbad + wrong:
    print(f"FAIL: {b}")
for name, o, r in [("general dynamic", ogd, rgd), ("local dynamic", old, rld)]:
    if len(r) != 1 or not o:
        print(f"FAIL: {name}: gcc {len(r)} sequences, ours {len(o)}"); ok = False; continue
    want = next(iter(r))
    for s in o:
        # The DTPOFF32 instruction: a relocation comparison (type and symbol), not its bytes.
        if name == "local dynamic":
            if s[:2] != want[:2] or [x[1:] for x in s[2][1]] != [x[1:] for x in want[2][1]]:
                print(f"FAIL: {name}: ours {s}, gcc {want}"); ok = False
        elif s != want:
            print(f"FAIL: {name}: ours {s}, gcc {want}"); ok = False
    then = ", then the DTPOFF32 relocation" if name == "local dynamic" else ""
    print(f"{name}: as gcc ({len(o)} distinct), bytes {' | '.join(' '.join(b) for b, _ in want[:2])}{then}")
sys.exit(0 if ok else 1)
PY
echo "tls bytes: ok (gcc: $cc)"
