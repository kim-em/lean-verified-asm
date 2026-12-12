#!/usr/bin/env bash
# Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
# Released under the MIT licence, see the LICENSE file.
#
# Compare the atomic blocks with what `gcc -O2 -S` emits for the same C11 operations (gcc as a
# black box), function by function: the memory accesses of the object (instructions with a
# `(%rdi)` operand, mnemonics without size suffix), the fences, and every libatomic call (a call
# and a tail call alike) with the immediate values of its order arguments (and the size of the
# generic entry points) in the argument registers at the call: at 16 bytes both call
# libatomic's `__atomic_*_16` (gcc also with -mcx16), and the generic calls are compared at 24
# bytes. The opt-in inline 16-byte functions (`lxa_inl_*`) and the generic calls at 16 bytes have
# no gcc counterpart. Every operation and order C11 allows must have a generated function (the
# orders it does not allow for loads and stores are intentionally not generated). The one
# expected difference (docs/ASM.md, "Atomics"): the seq_cst fence, which must be `mfence` here
# (`lock orq $0, (%rsp)` in gcc). Any other difference fails. The generated wrappers (and the
# driver's table) must be exactly an independently computed expected set, including those
# without a gcc counterpart. Then the comparison is run on mutated copies, each of which must
# fail: `lxa_load_16_seq_cst` passing order 0, not 5; the same with `movb $0, %sil` after the
# order is set (a partial write of an argument register); `lxa_libload_16_consume` dropped; a
# row dropped from the driver's table alone; the order unknown on both sides (it must not
# match); string instructions, with explicit operands, after the order is set in %rsi, and
# `scas`/`stos` after the size is set in %rdi (only %rdi unknown). And `movslq %eax, %rax`,
# its short form `movsl %eax, %rax` and `movsbl` must not make the order in `%rsi` unknown, nor
# `lodsb (%rsi), %al` the orders in %r8 and %r9.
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
# C11 forbids some orders for loads and stores: those functions are not generated.
load_ok = {"relaxed", "consume", "acquire", "seq_cst"}
store_ok = {"relaxed", "release", "seq_cst"}
ops = ["add", "sub", "and", "or", "xor", "nand"]
src = ["#include <stdint.h>", "#include <stdbool.h>", "typedef unsigned __int128 u128;",
       "struct big { uint64_t w[3]; };"]
for n, t in [(1, "uint8_t"), (2, "uint16_t"), (4, "uint32_t"), (8, "uint64_t"), (16, "u128")]:
    for o, O in orders.items():
        f = fail_ord.get(o, O)
        s = f"{n}_{o}"
        if o in load_ok:
            src.append(f"{t} lxa_load_{s}({t} *p) {{ return __atomic_load_n(p, __ATOMIC_{O}); }}")
        if o in store_ok:
            src.append(f"void lxa_store_{s}({t} *p, {t} v) {{ __atomic_store_n(p, v, __ATOMIC_{O}); }}")
        src += [f"{t} lxa_xchg_{s}({t} *p, {t} v) {{ return __atomic_exchange_n(p, v, __ATOMIC_{O}); }}",
                f"bool lxa_cas_{s}({t} *p, {t} *e, {t} d) {{ return __atomic_compare_exchange_n(p, e, d, 0, __ATOMIC_{O}, __ATOMIC_{f}); }}"]
        for op in ops:
            if n <= 8:
                src.append(f"void lxa_rmw_{op}_{s}({t} *p, {t} v) {{ __atomic_fetch_{op}(p, v, __ATOMIC_{O}); }}")
            src.append(f"{t} lxa_fetch_{op}_{s}({t} *p, {t} v) {{ return __atomic_fetch_{op}(p, v, __ATOMIC_{O}); }}")
for o, O in orders.items():
    f = fail_ord.get(o, O)
    s = f"24_{o}"
    if o in load_ok:
        src.append(f"void lxa_libload_{s}(struct big *p, struct big *r) {{ __atomic_load(p, r, __ATOMIC_{O}); }}")
    if o in store_ok:
        src.append(f"void lxa_libstore_{s}(struct big *p, struct big *v) {{ __atomic_store(p, v, __ATOMIC_{O}); }}")
    src += [f"void lxa_libxchg_{s}(struct big *p, struct big *v, struct big *r) {{ __atomic_exchange(p, v, r, __ATOMIC_{O}); }}",
            f"bool lxa_libcas_{s}(struct big *p, struct big *e, struct big *d) {{ return __atomic_compare_exchange(p, e, d, 0, __ATOMIC_{O}, __ATOMIC_{f}); }}"]
    src.append(f"void lxa_fence_{o}(void) {{ __atomic_thread_fence(__ATOMIC_{O}); }}")
open(f"{d}/gcc.c", "w").write("\n".join(src) + "\n")
PY
"$cc" -O2 -w -mcx16 -S -o "$tmp/gcc.s" "$tmp/gcc.c"
cat > "$tmp/cmp.py" <<'PY'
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
# Every name of each argument register, with its width: a 32- or 64-bit `mov $k` sets the
# whole register (a 32-bit write zero-extends); any other write to any alias invalidates it.
ALIASES = {
    "rdi": {"rdi": 64, "edi": 32, "di": 16, "dil": 8},
    "rsi": {"rsi": 64, "esi": 32, "si": 16, "sil": 8},
    "rdx": {"rdx": 64, "edx": 32, "dx": 16, "dl": 8, "dh": 8},
    "rcx": {"rcx": 64, "ecx": 32, "cx": 16, "cl": 8, "ch": 8},
    "r8": {"r8": 64, "r8d": 32, "r8w": 16, "r8b": 8},
    "r9": {"r9": 64, "r9d": 32, "r9w": 16, "r9b": 8},
}
ALIAS = {a: (r, w) for r, names in ALIASES.items() for a, w in names.items()}
def alias(o):
    return ALIAS.get(o.strip().lstrip("%"))
# The string instructions, with or without a b/w/l/q suffix and whatever their operands, and
# the registers each writes (without a `rep` prefix, which forgets everything): `movs` and
# `cmps` advance %rsi and %rdi, `stos` and `scas` %rdi, `lods` %rsi (and writes %rax). A `movs`
# spelling with a register operand is a sign-extending move (`movsl %eax, %rax` is `movslq`),
# which writes only its destination, like `movslq` and `movsbl`.
STRING = {"movs": {"rsi", "rdi"}, "cmps": {"rsi", "rdi"}, "stos": {"rdi"}, "scas": {"rdi"},
          "lods": {"rsi", "rax"}}
def string_writes(mnemonic, args):
    m = re.fullmatch(r"(movs|stos|lods|cmps|scas)[bwlq]?", mnemonic)
    if not m: return None
    if m[1] == "movs" and any("(" not in a for a in args): return None
    return STRING[m[1]]
# Instructions that write argument registers implicitly (everything tracked is forgotten): a
# `rep` prefix; `cqto` and the like; the one-operand multiply and divide; `cpuid`, `rdtsc`,
# `syscall`, `xgetbv`.
def implicit(mnemonic, args):
    if mnemonic in ("rep", "repe", "repz", "repne", "repnz"): return True
    if mnemonic in ("cqto", "cltd", "cwtd", "cpuid", "rdtsc", "rdtscp", "syscall", "xgetbv"):
        return True
    return bool(re.fullmatch(r"i?(mul|div)[bwlq]?", mnemonic)) and len(args) == 1
# The argument registers of each entry point holding an order (or the size), in order.
def order_regs(callee):
    if callee == "__atomic_load_16": return ["rsi"]
    if callee == "__atomic_compare_exchange_16": return ["r8", "r9"]
    if callee.endswith("_16"): return ["rcx"]
    if callee in ("__atomic_load", "__atomic_store"): return ["rdi", "rcx"]
    if callee == "__atomic_exchange": return ["rdi", "r8"]
    if callee == "__atomic_compare_exchange": return ["rdi", "r8", "r9"]
    return []
UNKNOWN = iter(range(10 ** 9))
def key(body):
    k, imm = [], {}
    for ins in body:
        parts = ins.split(None, 1)
        if parts[0] == "lock":
            mn = "lock " + suffixless(parts[1].split()[0]); ops = parts[1].split(None, 1)[1:]
        else:
            mn = suffixless(parts[0]); ops = parts[1:]
        o = ops[0] if ops else ""
        args = [a.strip() for a in o.split(",")] if o else []
        # Track immediates moved into the argument registers (`mov $k, %r` at 32 or 64 bits,
        # `xor %r, %r` = 0); any other write to an alias of one forgets it.
        if implicit(parts[0], args if parts[0] != "lock" else []):
            imm.clear()
        sw = string_writes(parts[0], args) if parts[0] != "lock" else None
        if sw is not None:
            for r in sw: imm.pop(r, None)
        dst = alias(args[-1]) if args else None
        if mn == "mov" and len(args) == 2 and args[0].startswith("$") and dst and dst[1] >= 32:
            imm[dst[0]] = int(args[0][1:], 0)
        elif mn == "xor" and len(args) == 2 and args[0] == args[1] and dst and dst[1] >= 32:
            imm[dst[0]] = 0
        elif mn not in ("call", "jmp", "push", "cmp", "test", "bt") and dst:
            imm.pop(dst[0], None)
        if mn.endswith("xchg") or mn.endswith("xadd"):
            for a in args:
                if alias(a): imm.pop(alias(a)[0], None)
        if "(%rdi)" in o or mn == "mfence" or "(%rsp)" in o and mn.startswith("lock"):
            k.append(mn)
        elif mn in ("call", "jmp") and "__atomic" in o:
            callee = o.split("@")[0]
            k.append("call " + callee + "(" + ", ".join(
                f"{r}={imm[r]}" if r in imm else f"{r}=unknown#{next(UNKNOWN)}"
                for r in order_regs(callee)) + ")")
            # (an argument unknown here never matches, even if also unknown in gcc's code)
    return k
ORDERS = ["relaxed", "consume", "acquire", "release", "acq_rel", "seq_cst"]
LOAD_OK = {"relaxed", "consume", "acquire", "seq_cst"}
STORE_OK = {"relaxed", "release", "seq_cst"}
OPS = ["add", "sub", "and", "or", "xor", "nand"]
def expected_names():
    """Every wrapper atomics-gen must write, computed independently of it."""
    e = set()
    for o in ORDERS:
        e.add(f"lxa_fence_{o}")
        for n in [1, 2, 4, 8]:
            s = f"{n}_{o}"
            if o in LOAD_OK: e.add(f"lxa_load_{s}")
            if o in STORE_OK: e.add(f"lxa_store_{s}")
            e |= {f"lxa_xchg_{s}", f"lxa_cas_{s}"}
            e |= {f"lxa_{k}_{op}_{s}" for k in ["rmw", "fetch"] for op in OPS}
        for pre in ["lxa_inl_", "lxa_"]:  # inline 16-byte, and 16-byte libatomic
            s = f"16_{o}"
            if o in LOAD_OK: e.add(f"{pre}load_{s}")
            if o in STORE_OK: e.add(f"{pre}store_{s}")
            e |= {f"{pre}xchg_{s}", f"{pre}cas_{s}"} | {f"{pre}fetch_{op}_{s}" for op in OPS}
        for n in [16, 24]:  # generic libatomic
            s = f"{n}_{o}"
            if o in LOAD_OK: e.add(f"lxa_libload_{s}")
            if o in STORE_OK: e.add(f"lxa_libstore_{s}")
            e |= {f"lxa_libxchg_{s}", f"lxa_libcas_{s}"}
    return e
ours, gcc = bodies(sys.argv[1]), bodies(sys.argv[2])
same = diff = unexpected = 0
want = expected_names()
got = {n for n in ours if n.startswith("lxa_")}
table = set(re.findall(r'\{"(lxa_[A-Za-z_0-9]+)"', open(sys.argv[3]).read()))
for name in sorted(want - got): print(f"UNEXPECTED: {name}: no generated function"); unexpected += 1
for name in sorted(got - want): print(f"UNEXPECTED: {name}: not an expected function"); unexpected += 1
for name in sorted(want ^ table): print(f"UNEXPECTED: {name}: the driver's table disagrees"); unexpected += 1
print(f"compare: {len(got & want)} of {len(want)} expected wrappers generated, all in the driver's table")
missing = sorted(n for n in gcc if n not in ours)
for name in missing:
    print(f"UNEXPECTED: {name}: no generated function"); unexpected += 1
for name in sorted(gcc):
    if name not in ours: continue
    a, b = key(ours[name]), key(gcc[name])
    if a == b:
        same += 1; continue
    diff += 1
    expected = name == "lxa_fence_seq_cst"
    if not expected: unexpected += 1
    if not expected or name == "lxa_fence_seq_cst":
        print(f"{'expected' if expected else 'UNEXPECTED'}: {name}: ours {a}, gcc {b}")
fence = key(ours.get("lxa_fence_seq_cst", []))
if fence != ["mfence"]:
    print(f"UNEXPECTED: lxa_fence_seq_cst is {fence}, not mfence"); unexpected += 1
calls = sum(1 for n in gcc if n in ours and any(x.startswith("call") for x in key(gcc[n])))
print(f"compare: {calls} libatomic calls compared with their order and size arguments")
print(f"compare: {same} functions match gcc's memory accesses and calls, {diff} differ "
      f"({unexpected} unexpectedly), {len(missing)} missing")
sys.exit(1 if unexpected else 0)
PY
python3 "$tmp/cmp.py" "$tmp/atomics.s" "$tmp/gcc.s" "$tmp/atomics_table.h"
# Mutations, each of which must be caught. 1: lxa_load_16_seq_cst passing relaxed (0) instead of seq_cst (5) must be caught.
awk '/^lxa_load_16_seq_cst:/ {m = 1} m && /movq \$5, %rsi/ {sub(/\$5/, "$0"); m = 0} {print}' \
  "$tmp/atomics.s" > "$tmp/mutated.s"
cmp -s "$tmp/atomics.s" "$tmp/mutated.s" && { echo "compare: the mutation did not apply"; exit 1; }
if python3 "$tmp/cmp.py" "$tmp/mutated.s" "$tmp/gcc.s" "$tmp/atomics_table.h" > "$tmp/mutated.out"; then
  echo "compare: the order mutation of lxa_load_16_seq_cst was not detected"; exit 1
fi
grep -q "UNEXPECTED: lxa_load_16_seq_cst" "$tmp/mutated.out" ||
  { echo "compare: the mutation failed for another reason"; cat "$tmp/mutated.out"; exit 1; }
echo "compare: the order mutation (lxa_load_16_seq_cst passing 0) is detected"
# 2: a partial write of the order register after it is set (`movb $0, %sil`).
awk '/^lxa_load_16_seq_cst:/ {m = 1} {print} m && /movq \$5, %rsi/ {print "\tmovb $0, %sil"; m = 0}' \
  "$tmp/atomics.s" > "$tmp/mutated2.s"
cmp -s "$tmp/atomics.s" "$tmp/mutated2.s" && { echo "compare: mutation 2 did not apply"; exit 1; }
if python3 "$tmp/cmp.py" "$tmp/mutated2.s" "$tmp/gcc.s" "$tmp/atomics_table.h" > "$tmp/mutated.out"; then
  echo "compare: the partial-register mutation (movb \$0, %sil) was not detected"; exit 1
fi
grep -q "UNEXPECTED: lxa_load_16_seq_cst" "$tmp/mutated.out" ||
  { echo "compare: mutation 2 failed for another reason"; cat "$tmp/mutated.out"; exit 1; }
echo "compare: the partial-register mutation (movb \$0, %sil) is detected"
# 3: a wrapper without a gcc counterpart dropped from the assembly and the driver's table.
awk '/^lxa_libload_16_consume:/ {skip = 1} /^\.Lend_lxa_libload_16_consume:/ {skip = 0; next} !skip' \
  "$tmp/atomics.s" > "$tmp/mutated3.s"
grep -v '"lxa_libload_16_consume"' "$tmp/atomics_table.h" > "$tmp/mutated3.h"
cmp -s "$tmp/atomics.s" "$tmp/mutated3.s" && { echo "compare: mutation 3 did not apply"; exit 1; }
if python3 "$tmp/cmp.py" "$tmp/mutated3.s" "$tmp/gcc.s" "$tmp/mutated3.h" > "$tmp/mutated.out"; then
  echo "compare: dropping lxa_libload_16_consume was not detected"; exit 1
fi
grep -q "UNEXPECTED: lxa_libload_16_consume: no generated function" "$tmp/mutated.out" ||
  { echo "compare: mutation 3 failed for another reason"; cat "$tmp/mutated.out"; exit 1; }
echo "compare: dropping lxa_libload_16_consume is detected"
# 4: a row dropped from the driver's table alone (the assembly intact).
grep -v '"lxa_libxchg_24_acquire"' "$tmp/atomics_table.h" > "$tmp/mutated4.h"
cmp -s "$tmp/atomics_table.h" "$tmp/mutated4.h" && { echo "compare: mutation 4 did not apply"; exit 1; }
if python3 "$tmp/cmp.py" "$tmp/atomics.s" "$tmp/gcc.s" "$tmp/mutated4.h" > "$tmp/mutated.out"; then
  echo "compare: dropping lxa_libxchg_24_acquire from the table was not detected"; exit 1
fi
grep -q "UNEXPECTED: lxa_libxchg_24_acquire: the driver's table disagrees" "$tmp/mutated.out" ||
  { echo "compare: mutation 4 failed for another reason"; cat "$tmp/mutated.out"; exit 1; }
[ "$(grep -c UNEXPECTED "$tmp/mutated.out")" = 1 ] ||
  { echo "compare: mutation 4 gave other failures"; cat "$tmp/mutated.out"; exit 1; }
echo "compare: dropping a row from the driver's table alone is detected"
# 5: an unknown order argument on both sides (`movslq %eax, %rsi` after the order is set, here
# and in gcc's code) must not match.
awk '/^lxa_load_16_seq_cst:/ {m = 1} {print} m && /movq \$5, %rsi/ {print "\tmovslq %eax, %rsi"; m = 0}' \
  "$tmp/atomics.s" > "$tmp/mutated5.s"
awk '/^lxa_load_16_seq_cst:/ {m = 1} m && /__atomic_load_16/ {print "\tmovslq %eax, %rsi"; m = 0} {print}' \
  "$tmp/gcc.s" > "$tmp/mutated5g.s"
if python3 "$tmp/cmp.py" "$tmp/mutated5.s" "$tmp/mutated5g.s" "$tmp/atomics_table.h" > "$tmp/mutated.out"; then
  echo "compare: an order argument unknown on both sides was taken for a match"; exit 1
fi
grep -Eq "UNEXPECTED: lxa_load_16_seq_cst: ours \[.*rsi=unknown#[0-9]+.*\], gcc \[.*rsi=unknown#[0-9]+" \
  "$tmp/mutated.out" ||
  { echo "compare: mutation 5 did not show %rsi unknown on both sides"; cat "$tmp/mutated.out"; exit 1; }
echo "compare: an order argument unknown on both sides is a mismatch"
# 6: a sign-extending move of another register keeps the known order, in both spellings
# (`movslq %eax, %rax` and its short form `movsl %eax, %rax`, not a string move).
for ins in 'movslq %eax, %rax' 'movsl %eax, %rax' 'movsbl (%rdx), %eax'; do
  awk -v ins="$ins" '/^lxa_load_16_seq_cst:/ {m = 1} {print} m && /movq \$5, %rsi/ {print "\t" ins; m = 0}' \
    "$tmp/atomics.s" > "$tmp/mutated6.s"
  python3 "$tmp/cmp.py" "$tmp/mutated6.s" "$tmp/gcc.s" "$tmp/atomics_table.h" > "$tmp/mutated.out" ||
    { echo "compare: '$ins' wrongly forgot the order in %rsi"; cat "$tmp/mutated.out"; exit 1; }
done
echo "compare: movslq %eax, %rax, movsl %eax, %rax and movsbl keep the order in %rsi"
# 7: string instructions with explicit operands after the order is set move %rsi: caught.
for ins in 'lodsq (%rsi), %rax' 'movsb (%rsi), (%rdi)' 'movsl' 'lods' 'cmpsb (%rdi), (%rsi)'; do
  awk -v ins="$ins" '/^lxa_load_16_seq_cst:/ {m = 1} {print} m && /movq \$5, %rsi/ {print "\t" ins; m = 0}' \
    "$tmp/atomics.s" > "$tmp/mutated7.s"
  if python3 "$tmp/cmp.py" "$tmp/mutated7.s" "$tmp/gcc.s" "$tmp/atomics_table.h" > "$tmp/mutated.out"; then
    echo "compare: '$ins' after the order was set was not detected"; exit 1
  fi
  grep -q "UNEXPECTED: lxa_load_16_seq_cst: ours \[.*rsi=unknown#" "$tmp/mutated.out" ||
    { echo "compare: mutation 7 ($ins) failed for another reason"; cat "$tmp/mutated.out"; exit 1; }
done
echo "compare: string instructions with explicit operands invalidate %rsi"
# 8: `scas` and `stos` with explicit operands after the size is set in %rdi, before a generic
# libatomic call: %rdi unknown, the order in %rcx still known.
for ins in 'scasb (%rdi), %al' 'scas %es:(%rdi), %al' 'stos %al, (%rdi)'; do
  awk -v ins="$ins" '/^lxa_libload_24_seq_cst:/ {m = 1} {print} m && /movq \$5, %rcx/ {print "\t" ins; m = 0}' \
    "$tmp/atomics.s" > "$tmp/mutated8.s"
  if python3 "$tmp/cmp.py" "$tmp/mutated8.s" "$tmp/gcc.s" "$tmp/atomics_table.h" > "$tmp/mutated.out"; then
    echo "compare: '$ins' after the size was set was not detected"; exit 1
  fi
  grep -Eq "UNEXPECTED: lxa_libload_24_seq_cst: ours \[.*call __atomic_load\(rdi=unknown#[0-9]+, rcx=5\)" \
    "$tmp/mutated.out" ||
    { echo "compare: mutation 8 ($ins) did not make only %rdi unknown"; cat "$tmp/mutated.out"; exit 1; }
done
echo "compare: scas and stos with explicit operands invalidate %rdi (and only it)"
# 9: a string instruction leaves the registers it cannot write: `lodsb (%rsi), %al` after the
# orders are set in %r8 and %r9 before __atomic_compare_exchange_16 still matches.
awk '/^lxa_cas_16_relaxed:/ {m = 1} {print} m && /movq \$0, %r9/ {print "\tlodsb (%rsi), %al"; m = 0}' \
  "$tmp/atomics.s" > "$tmp/mutated9.s"
cmp -s "$tmp/atomics.s" "$tmp/mutated9.s" && { echo "compare: mutation 9 did not apply"; exit 1; }
python3 "$tmp/cmp.py" "$tmp/mutated9.s" "$tmp/gcc.s" "$tmp/atomics_table.h" > "$tmp/mutated.out" ||
  { echo "compare: lodsb wrongly forgot the orders in %r8/%r9"; cat "$tmp/mutated.out"; exit 1; }
echo "compare: lodsb keeps the orders in %r8 and %r9"
