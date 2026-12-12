#!/usr/bin/env bash
# Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
# Released under the MIT licence, see the LICENSE file.
#
# Compare the atomic blocks with what `gcc -O2 -S` emits for the same C11 operations (gcc as a
# black box), function by function: the memory accesses of the object (instructions with a
# `(%rdi)` operand, mnemonics without size suffix), the fences and the libatomic calls (a call
# and a tail call alike). At 16 bytes both call libatomic's `__atomic_*_16` (gcc also with
# -mcx16); the opt-in inline functions (`lxa_inl_*`) have no gcc counterpart. The one expected
# difference (docs/ASM.md, "Atomics"): the seq_cst fence, which must be `mfence` here
# (`lock orq $0, (%rsp)` in gcc). Any other difference fails.
#
# Usage: tests/atomics/compare.sh [GCC]   (default gcc)
set -euo pipefail
cd "$(dirname "$0")/../.."
cc=${1:-gcc}
lake build atomics-gen >/dev/null
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
.lake/build/bin/atomics-gen "$tmp"
python3 - "$tmp" <<'PY'
import sys
d = sys.argv[1]
orders = {"relaxed": "RELAXED", "consume": "CONSUME", "acquire": "ACQUIRE", "release": "RELEASE",
          "acq_rel": "ACQ_REL", "seq_cst": "SEQ_CST"}
fail_ord = {"release": "RELAXED", "acq_rel": "ACQUIRE"}
# C11 forbids some orders for loads and stores; gcc then uses seq_cst (as the blocks do).
load_ok = {"relaxed", "consume", "acquire", "seq_cst"}
store_ok = {"relaxed", "release", "seq_cst"}
ops = ["add", "sub", "and", "or", "xor", "nand"]
src = ["#include <stdint.h>", "#include <stdbool.h>", "typedef unsigned __int128 u128;"]
for n, t in [(1, "uint8_t"), (2, "uint16_t"), (4, "uint32_t"), (8, "uint64_t"), (16, "u128")]:
    for o, O in orders.items():
        lo = O if o in load_ok else "SEQ_CST"
        so = O if o in store_ok else "SEQ_CST"
        f = fail_ord.get(o, O)
        s = f"{n}_{o}"
        src += [f"{t} lxa_load_{s}({t} *p) {{ return __atomic_load_n(p, __ATOMIC_{lo}); }}",
                f"void lxa_store_{s}({t} *p, {t} v) {{ __atomic_store_n(p, v, __ATOMIC_{so}); }}",
                f"{t} lxa_xchg_{s}({t} *p, {t} v) {{ return __atomic_exchange_n(p, v, __ATOMIC_{O}); }}",
                f"bool lxa_cas_{s}({t} *p, {t} *e, {t} d) {{ return __atomic_compare_exchange_n(p, e, d, 0, __ATOMIC_{O}, __ATOMIC_{f}); }}"]
        for op in ops:
            if n <= 8:
                src.append(f"void lxa_rmw_{op}_{s}({t} *p, {t} v) {{ __atomic_fetch_{op}(p, v, __ATOMIC_{O}); }}")
            src.append(f"{t} lxa_fetch_{op}_{s}({t} *p, {t} v) {{ return __atomic_fetch_{op}(p, v, __ATOMIC_{O}); }}")
for o, O in orders.items():
    src.append(f"void lxa_fence_{o}(void) {{ __atomic_thread_fence(__ATOMIC_{O}); }}")
open(f"{d}/gcc.c", "w").write("\n".join(src) + "\n")
PY
"$cc" -O2 -w -mcx16 -S -o "$tmp/gcc.s" "$tmp/gcc.c"
python3 - "$tmp/atomics.s" "$tmp/gcc.s" <<'PY'
import re, sys
def bodies(path):
    out, cur = {}, None
    for line in open(path):
        m = re.match(r"^([A-Za-z_0-9]+):", line)
        if m:
            cur = m.group(1); out[cur] = []; continue
        line = line.strip()
        if cur is None or not line or line.startswith(".") or line.startswith("endbr"):
            continue
        out[cur].append(line)
    return out
def suffixless(m):
    for b in ["cmpxchg16b", "cmpxchg", "xadd", "xchg", "mov", "add", "sub", "and", "or", "xor",
              "mfence", "call", "jmp"]:
        if m.startswith(b): return b
    return m
def key(body):
    k = []
    for ins in body:
        parts = ins.split(None, 1)
        if parts[0] == "lock":
            mn = "lock " + suffixless(parts[1].split()[0]); ops = parts[1].split(None, 1)[1:]
        else:
            mn = suffixless(parts[0]); ops = parts[1:]
        o = ops[0] if ops else ""
        if "(%rdi)" in o or mn == "mfence" or "(%rsp)" in o and mn.startswith("lock"):
            k.append(mn)
        elif mn in ("call", "jmp") and "__atomic" in o:
            k.append("call " + o.split("@")[0])
    return k
ours, gcc = bodies(sys.argv[1]), bodies(sys.argv[2])
same = diff = unexpected = 0
for name in sorted(gcc):
    if name not in ours: continue
    a, b = key(ours[name]), key(gcc[name])
    if a == b:
        same += 1; continue
    diff += 1
    expected = name == "lxa_fence_seq_cst"
    if not expected: unexpected += 1
    if not expected or diff <= 3 or name == "lxa_fence_seq_cst":
        print(f"{'expected' if expected else 'UNEXPECTED'}: {name}: ours {a}, gcc {b}")
fence = key(ours.get("lxa_fence_seq_cst", []))
if fence != ["mfence"]:
    print(f"UNEXPECTED: lxa_fence_seq_cst is {fence}, not mfence"); unexpected += 1
n16 = sum(1 for n in gcc if n in ours and re.match(r"lxa_\w+_16_", n))
print(f"compare: {n16} 16-byte functions compared (libatomic calls in both)")
print(f"compare: {same} functions match gcc's memory accesses, {diff} differ ({unexpected} unexpectedly)")
sys.exit(1 if unexpected else 0)
PY
