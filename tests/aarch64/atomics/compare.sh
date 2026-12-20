#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 atomics compared with GCC (milestone 20, step 20.20a):
#   tests/aarch64/atomics/compare.sh                                          (arm64)
#   PATH=$CROSS/wrap:$PATH tests/aarch64/atomics/compare.sh                   (any host)
# It runs nothing on the target, so it needs no LXA_EXEC.
#
# For every row of the matrix (tests/aarch64/atomics/matrix.txt), one C function with GCC's
# __atomic builtin for the row's operation, size and orders, its result used, compiled by the
# `gcc` on PATH with `-O2 -mno-outline-atomics` and `-march=armv8-a` (baseline rows),
# `armv8-a+rcpc` (rcpc) or `armv8-a+lse` (lse); and the generator's function for the row
# (atomics.s, seed 1, assembled with `as --fatal-warnings`). Both objects are read with
# `objdump -dr --no-show-raw-insn`, each function being its ELF symbol's extent (`objdump -t`:
# value and size; an instruction past it belongs to no function), and reduced to its key:
#   - the access sequence, in program order: every load, store (exclusive, ordered, LSE or
#     plain), `clrex` and barrier, as its mnemonic (size suffix included), the architectural
#     width of each data register (w or x), a barrier's operand (dmb ish against ishld), and for
#     an LSE load-operate or swap whether its destination is the zero register (the `st<op>`
#     aliases read as `ld<op>` with a zero destination); register numbers and every other
#     instruction left out;
#   - the loop shape: the number of backward branches to a load-exclusive;
#   - calls: the number of bl, blr and br instructions, of CALL26 and JUMP26 relocations, and of
#     branches whose resolved target is outside the function's extent (one per address).
# The retry expectation comes from the instruction family, not the other side: a function with a
# load-exclusive has exactly one back-edge to one, unless its row is a weak compare-exchange,
# which has none; a function without one has none. Both sides must meet it, have no call, and
# have equal keys, exactly. Each row gives a ledger line `RUN gcc ROW@gcc-VERSION - done
# insns=OURS,GCC|fail WHY`, and `matrix.py join gcc` must find every row done, with its evidence.
# A function name defined twice in an object is an error, and a GCC peer defined in more than
# one of the three path objects fails its row.
#
# The clean comparison must pass first. Then the negative controls run, each printed `control NAME:
# caught`: the gcc join must refuse its ledger with a record removed, repeated, without its
# evidence, or with evidence of the wrong arity; each mutant (one row of atomics.s edited by
# lib.sh's atomics_mutate, or the GCC side's C changed) must assemble and fail on exactly its row,
# with the key named here: ordering dropped from a load and a store, ldapr strengthened to ldar,
# swpal weakened to swpa (sequence), a release fence's dmb ish as dmb ishld (barrier operand), an
# 8-byte load's register as w (width), a byte ldxrb as ldxrh (size suffix), an ldadda's destination
# the zero register (zero destination), a strong compare-exchange exiting on a store failure and an
# LSE-path fetch_nand without its back-edge (retry expectation), a clrex inserted (sequence), a
# function deleted (missing function), a row's C function dropped (missing GCC peer), a baseline
# row's C function also in the rcpc object (duplicate GCC peer), a call inserted, a tail branch to a
# local label outside the function, resolved by `as` with no relocation, and a branch to an
# unlabelled helper just past the function's ELF extent (calls), and an 8-byte store split into two
# 4-byte stores (sequence). Last, `matrix.py claims` must find every claim of compare.sh in
# docs/ASM-aarch64.md's table with all its controls caught.
set -uo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../../.."
dir=tests/aarch64/atomics
. "$dir/lib.sh"
lake build a64-atomics-gen >/dev/null || { echo "a64-atomics-gcc: build failed"; exit 2; }
gen=$PWD/.lake/build/bin/a64-atomics-gen
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0
bad() { echo "a64-atomics-gcc: FAIL: $*"; fail=1; }
ver=gcc-$(gcc -dumpfullversion)
echo "a64-atomics-gcc: $(command -v gcc): $(gcc --version | head -1) ($ver); as: $(as --version | head -1); objdump: $(objdump --version | head -1)"

cat > "$tmp/cmp.py" <<'PY'
import re, sys
ORD = {o: f'__ATOMIC_{o.upper()}' for o in ['relaxed', 'consume', 'acquire', 'release', 'acq_rel', 'seq_cst']}

def rows(matrix):
    return [l.split() for l in open(matrix) if l.strip()]

def rid(r): return '.'.join(r)

def fname(r):
    return 'lxa_a_' + '_'.join(x for x in r if x != '-')

def csrc(matrix, path, drop):
    out = ['#include <stdint.h>']
    for r in rows(matrix):
        op, size, s, f, p = r
        if p != path or rid(r) == drop: continue
        n = fname(r)
        if op == 'fence':
            out.append(f'void {n}(void) {{ __atomic_thread_fence({ORD[s]}); }}'); continue
        t = f'uint{8 * int(size)}_t'
        if op == 'load':
            out.append(f'{t} {n}({t} *p) {{ return __atomic_load_n(p, {ORD[s]}); }}')
        elif op == 'store':
            out.append(f'void {n}({t} *p, {t} v) {{ __atomic_store_n(p, v, {ORD[s]}); }}')
        elif op == 'exchange':
            out.append(f'{t} {n}({t} *p, {t} v) {{ return __atomic_exchange_n(p, v, {ORD[s]}); }}')
        elif op.startswith('fetch_'):
            out.append(f'{t} {n}({t} *p, {t} v) {{ return __atomic_{op}(p, v, {ORD[s]}); }}')
        else:
            weak = int(op == 'cas_weak')
            out.append(f'_Bool {n}({t} *p, {t} *e, {t} d) {{ return __atomic_compare_exchange_n(p, e, d, {weak}, {ORD[s]}, {ORD[f]}); }}')
    print('\n'.join(out))

LSE_OP = r'(?:ldadd|ldclr|ldeor|ldset|ldsmax|ldsmin|ldumax|ldumin|swp)a?l?[bh]?'
ST_ALIAS = re.compile(r'^st(add|clr|eor|set|smax|smin|umax|umin)(l?)([bh]?)$')
LDX = re.compile(r'^ld(a?)x[rp][bh]?$')
BR = re.compile(r'^(b|b\..*|cbz|cbnz|tbz|tbnz)$')

def keys(od):
    """objdump -dr output, and `objdump -t`'s beside it (OD with .sym for .od) -> {function:
    (sequence tuple, back-edges, calls, instructions)}. A function is its ELF symbol's extent
    (value, size) in its section: an instruction after it belongs to no function, and a branch
    to one is a call."""
    syms = {}
    for line in open(od[:-3] + '.sym'):
        m = re.match(r'^([0-9a-f]+)\s.*\sF\s+(\S+)\s+([0-9a-f]+)\s+(\S+)$', line.rstrip())
        if m and m.group(2) != '*UND*':
            if m.group(4) in syms: sys.exit(f'compare: {od}: two functions named {m.group(4)}')
            syms[m.group(4)] = (m.group(2), int(m.group(1), 16), int(m.group(3), 16))
    ins, sec = {}, None
    for line in open(od):
        m = re.match(r'^Disassembly of section (\S+):$', line)
        if m: sec = m.group(1); continue
        m = re.match(r'^\s*([0-9a-f]+):\s+R_AARCH64_(CALL26|JUMP26)', line)
        if m: ins.setdefault(sec, []).append((int(m.group(1), 16), 'RELOC', '')); continue
        m = re.match(r'^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$', line)
        if m: ins.setdefault(sec, []).append((int(m.group(1), 16), m.group(2), m.group(3).split('//')[0].strip()))
    out = {}
    for fn, (sec, lo, size) in syms.items():
        mine = [x for x in ins.get(sec, []) if lo <= x[0] < lo + size]
        at = {a: mn for a, mn, _ in mine if mn != 'RELOC'}
        seq, back, calls = [], 0, set()
        for a, mn, ops in mine:
            if mn == 'RELOC' or mn in ('bl', 'blr', 'br'): calls.add(a); continue
            if BR.match(mn):
                t = re.search(r'\b([0-9a-f]+) <', ops)
                # A branch resolved to a target outside the function's extent (a tail call to
                # a helper, with no relocation) counts as a call.
                if not t or int(t.group(1), 16) not in at: calls.add(a); continue
                if int(t.group(1), 16) < a and LDX.match(at[int(t.group(1), 16)]): back += 1
                continue
            regs = re.findall(r'\b([wx])(?:\d+|zr)\b', ops.split('[')[0])
            zero = re.findall(r'\b[wx](\d+|zr)\b', ops.split('[')[0])
            st = ST_ALIAS.match(mn)
            if st:
                seq.append(f'ld{st.group(1)}{st.group(2)}{st.group(3)}:{regs[0] * 2}:zd'); continue
            if mn in ('dmb', 'dsb', 'isb'):
                seq.append(f'{mn}:{ops}'); continue
            if mn == 'clrex':
                seq.append(mn); continue
            if re.match(r'^(ld|st|cas)', mn) or mn.startswith('swp'):
                tok = f'{mn}:{"".join(regs)}'
                if re.fullmatch(LSE_OP, mn): tok += ':zd' if zero[1] == 'zr' else ':rd'
                seq.append(tok)
        out[fn] = (tuple(seq), back, len(calls), len(at))
    return out

def why(a, b):
    """The key two different sequences differ in."""
    if len(a) != len(b): return 'sequence'
    for x, y in zip(a, b):
        if x == y: continue
        xm, ym = x.split(':'), y.split(':')
        if xm[0] in ('dmb', 'dsb') and xm[0] == ym[0]: return 'barrier operand'
        if xm[0] == ym[0] and len(xm) > 2 and len(ym) > 2 and xm[1] == ym[1]: return 'zero destination'
        if xm[0] == ym[0]: return 'width'
        if re.sub(r'[bh]$', '', xm[0]) == re.sub(r'[bh]$', '', ym[0]): return 'size suffix'
        return 'sequence'
    return 'sequence'

def compare(matrix, ours_od, gcc_ods, comp):
    ours, gcc, dups = keys(ours_od), {}, set()
    for g in gcc_ods:
        for fn, k in keys(g).items():
            if fn in gcc: dups.add(fn)
            gcc[fn] = k
    for r in rows(matrix):
        i, n = rid(r), fname(r)
        case = f'RUN gcc {i}@{comp} -'
        if n not in ours: print(f'{case} fail missing function: no {n} in atomics.o'); continue
        if n not in gcc: print(f'{case} fail missing GCC peer: no {n} in GCC\'s objects'); continue
        if n in dups: print(f'{case} fail duplicate GCC peer: {n} in more than one of GCC\'s objects'); continue
        errs = []
        for side, (seq, back, calls, _) in (('ours', ours[n]), ('gcc', gcc[n])):
            ldx = any(LDX.match(t.split(':')[0]) for t in seq)
            want = 1 if ldx and r[0] != 'cas_weak' else 0
            if back != want: errs.append(f'retry expectation: {side} has {back} back-edges to a load-exclusive, want {want}')
            if calls: errs.append(f'calls: {side} has {calls}')
        if not errs and ours[n][:3] != gcc[n][:3]:
            errs.append(f'{why(ours[n][0], gcc[n][0])}: ours {" ".join(ours[n][0])} | gcc {" ".join(gcc[n][0])}')
        print(f'{case} ' + (f'fail {"; ".join(errs)}' if errs else f'done insns={ours[n][3]},{gcc[n][3]}'))

a = sys.argv[1:]
if a[0] == 'csrc': csrc(a[1], a[2], a[3] if len(a) > 3 else '')
elif a[0] == 'compare': compare(a[1], a[2], a[4:], a[3])
elif a[0] == 'keys':
    for fn, k in sorted(keys(a[1]).items()): print(fn, ' '.join(k[0]), k[1], k[2], k[3])
PY
py() { python3 -I "$tmp/cmp.py" "$@"; }

"$gen" 1 "$tmp" > "$tmp/gen.log" 2>&1 || { echo "a64-atomics-gcc: the generator failed"; tail -5 "$tmp/gen.log"; exit 1; }
python3 -I "$dir/matrix.py" check "$dir/matrix.txt" "$tmp/matrix.txt" || exit 1
declare -A march=([baseline]=armv8-a [rcpc]=armv8-a+rcpc [lse]=armv8-a+lse)
# gccobj DIR [DROP [DUP]]: compile each path's C (without row DROP; with the baseline row DUP's
# function also in the rcpc object) and disassemble it, with its symbol table.
gccobj() {
  local d=$1 p
  mkdir -p "$d"
  for p in baseline rcpc lse; do
    py csrc "$dir/matrix.txt" $p "${2:-}" > "$d/$p.c" || return 1
    if [ -n "${3:-}" ] && [ $p = rcpc ]; then
      py csrc "$dir/matrix.txt" baseline | grep -F " lxa_a_$(echo "$3" | sed 's/\.-//g; s/\./_/g')(" >> "$d/$p.c" || return 1
    fi
    gcc -O2 -mno-outline-atomics -march="${march[$p]}" -c -o "$d/$p.o" "$d/$p.c" &&
      objdump -dr --no-show-raw-insn "$d/$p.o" > "$d/$p.od" && objdump -t "$d/$p.o" > "$d/$p.sym" || return 1
  done
}
# ours FILE.s: assemble and disassemble, with the symbol table.
ours() {
  as --fatal-warnings -o "${1%.s}.o" "$1" 2> "${1%.s}.err" || { head -3 "${1%.s}.err"; return 1; }
  objdump -dr --no-show-raw-insn "${1%.s}.o" > "${1%.s}.od" && objdump -t "${1%.s}.o" > "${1%.s}.sym"
}
gccobj "$tmp/gcc" || { echo "a64-atomics-gcc: GCC failed"; exit 1; }
ours "$tmp/atomics.s" || { echo "a64-atomics-gcc: as rejects atomics.s"; exit 1; }
cmpw() { py compare "$dir/matrix.txt" "$1" "$ver" "$2/baseline.od" "$2/rcpc.od" "$2/lse.od"; }
cmpw "$tmp/atomics.od" "$tmp/gcc" > "$tmp/ledger"
grep ' fail ' "$tmp/ledger" | head -20 | sed 's/^/a64-atomics-gcc: FAIL: /'
python3 -I "$dir/matrix.py" join gcc "$tmp/ledger" --compilers "$ver" || { bad "the clean comparison"; exit 1; }
# The negative controls: each must be caught, and docs/ASM-aarch64.md's claims table must give
# every claim of compare.sh at least one, all caught (matrix.py claims).
: > "$tmp/controls"
control() { # NAME caught|missed DETAIL
  echo "$1 $2" >> "$tmp/controls"
  if [ "$2" = caught ]; then echo "control $1: caught${3:+ ($3)}"; else bad "control $1: not caught${3:+ ($3)}"; fi
}
# The gcc join refuses its ledger with a row's record removed, repeated, without its evidence,
# or with evidence of the wrong arity.
r1=$(awk '$2 == "gcc" && $5 == "done" { print $3; exit }' "$tmp/ledger")
awk -v c="$r1" '$3 != c' "$tmp/ledger" > "$tmp/l-removed"
awk -v c="$r1" '{ print } $3 == c { print }' "$tmp/ledger" > "$tmp/l-dup"
awk -v c="$r1" '$3 == c { print $1, $2, $3, $4, $5; next } { print }' "$tmp/ledger" > "$tmp/l-noevidence"
awk -v c="$r1" '$3 == c { $6 = "insns=5" } { print }' "$tmp/ledger" > "$tmp/l-arity"
for v in removed dup noevidence arity; do
  if python3 -I "$dir/matrix.py" join gcc "$tmp/l-$v" --compilers "$ver" > /dev/null; then
    control "gcc-join-$v" missed "$r1"
  else control "gcc-join-$v" caught "$r1"; fi
done

# The mutants: NAME ROW KEY, then the edits of ROW's function in atomics.s.
judge() {
  local name=$1 row=$2 key=$3 l=$4 got
  got=$(grep -c ' fail ' "$l")
  if [ "$got" = 1 ] && grep -q "^RUN gcc $row@$ver - fail $key:" "$l"; then
    control "$name" caught "$(grep ' fail ' "$l" | cut -d' ' -f6- | cut -c1-140)"
  else
    control "$name" missed "want exactly $row failing on $key; $got rows fail: $(grep ' fail ' "$l" | head -2 | cut -c1-200)"
  fi
}
mut() {
  local name=$1 row=$2 key=$3 m=$tmp/mut/$1; shift 3
  mkdir -p "$m"
  local fn="lxa_a_$(echo "$row" | sed 's/\.-//g; s/\./_/g')"
  atomics_mutate "$tmp/atomics.s" "$m/atomics.s" "$fn" "$@" || { control "$name" missed "the edit does not apply"; return; }
  ours "$m/atomics.s" || { control "$name" missed "does not assemble"; return; }
  cmpw "$m/atomics.od" "$tmp/gcc" > "$m/ledger"
  judge "$name" "$row" "$key" "$m/ledger"
}
mut load-relaxed load.4.acquire.-.baseline sequence 's/^\tldar /\tldr /1'
mut store-relaxed store.4.release.-.baseline sequence 's/^\tstlr /\tstr /1'
mut rcpc-stronger load.4.acquire.-.rcpc sequence 's/^\tldapr /\tldar /1'
mut swp-acquire exchange.4.seq_cst.-.lse sequence 's/^\tswpal /\tswpa /1'
mut fence-ishld fence.-.release.-.baseline 'barrier operand' 's/^\tdmb ish$/\tdmb ishld/1'
mut load-w load.8.acquire.-.baseline width 's/^\tldar x(\d+), /\tldar w\1, /1'
mut ldxrh fetch_add.1.relaxed.-.baseline 'size suffix' 's/^\tldxrb /\tldxrh /1'
mut ldadda-zero fetch_add.4.acquire.-.lse 'zero destination' 's/^\tldadda (w\d+), w\d+, /\tldadda \1, wzr, /1'
mut strong-weak-exit cas_strong.4.relaxed.relaxed.baseline 'retry expectation' 's/^\tcbnz (w\d+), (\.La\d+)_retry$/\tcbnz \1, \2_fail/1'
mut nand-no-loop fetch_nand.4.relaxed.-.lse 'retry expectation' 'd/^\tcbnz /1'
mut clrex load.4.relaxed.-.baseline sequence 'i/^\tret$/1/\tclrex'
mut call load.4.relaxed.-.baseline calls 'i/^\tret$/1/\tbl lxa_atomics_nowhere'
mut tail-branch load.4.relaxed.-.baseline calls 's/^\tret$/\tb .Lend_lxa_a_load_1_relaxed_baseline/1'
# A branch to an unlabelled helper just past the function's ELF extent (objdump prints it as
# the function's continuation), the ldar left unreachable.
mut helper-outside load.4.acquire.-.baseline calls 's/^\tldar (w\d+), (\[x\d+\])$/\tb .Lxhelper\n\tldar \1, \2/1' \
  's/^(\.Lend_lxa_a_load_4_acquire_baseline:)$/\1\n.Lxhelper:\n\tret/1'
mut split-store store.8.relaxed.-.baseline sequence 's/^\tstr x(\d+), \[(x\d+)\]$/\tstr w\1, [\2]\n\tstr w\1, [\2, #4]/1'
# A function deleted, a GCC peer missing, and a GCC peer defined in two path objects.
fn=lxa_a_load_2_seq_cst_baseline
mkdir -p "$tmp/mut/deleted"
sed "/^$fn:\$/,/^\t\.size $fn,/d" "$tmp/atomics.s" > "$tmp/mut/deleted/atomics.s"
if ours "$tmp/mut/deleted/atomics.s"; then
  cmpw "$tmp/mut/deleted/atomics.od" "$tmp/gcc" > "$tmp/mut/deleted/ledger"
  judge deleted load.2.seq_cst.-.baseline 'missing function' "$tmp/mut/deleted/ledger"
else control deleted missed "does not assemble"; fi
gccobj "$tmp/mut/nopeer" exchange.2.acq_rel.-.rcpc || bad "mutant nopeer: GCC failed"
cmpw "$tmp/atomics.od" "$tmp/mut/nopeer" > "$tmp/mut/nopeer.ledger"
judge nopeer exchange.2.acq_rel.-.rcpc 'missing GCC peer' "$tmp/mut/nopeer.ledger"
gccobj "$tmp/mut/duppeer" "" load.4.acquire.-.baseline || bad "mutant dup-peer: GCC failed"
cmpw "$tmp/atomics.od" "$tmp/mut/duppeer" > "$tmp/mut/duppeer.ledger"
judge dup-peer load.4.acquire.-.baseline 'duplicate GCC peer' "$tmp/mut/duppeer.ledger"
python3 -I "$dir/matrix.py" claims docs/ASM-aarch64.md compare "$tmp/controls" || fail=1
[ $fail -eq 0 ] && echo "a64-atomics-gcc: OK" || echo "a64-atomics-gcc: FAILED"
exit $fail
