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
#   - the loop shape: the number of retry edges: backward branches to a load-exclusive taken
#     when the last store-exclusive before them failed (cbnz on its status register, or tbnz on
#     its bit 0, with no write to that register between them);
#   - calls: the number of bl, blr and br instructions, of branch relocations (CALL26, JUMP26,
#     CONDBR19 and TSTBR14: a branch to another section or symbol), and of branches whose
#     resolved target is outside the function's extent (one per address);
#   - the paths (its control flow from the entry: each instruction to the next, a branch to its
#     target too, or only, for b; ret, br and a branch out of the function end a path, and so
#     does a trap, brk, udf or hlt, which must not be reached): every
#     access and barrier must lie on a path from the entry, and every barrier on every path from
#     the entry to an end (so that a fence's dmb cannot be branched over); no instruction the
#     entry reaches may fall through the end of the extent (a missing ret), and a ret must be
#     reached; and the loop shape counts only back-edges the entry reaches and the branch can
#     take. b, b.al and b.nv are always taken (A64 executes NV as AL), and so are cbz and tbz on
#     the zero register; cbnz and tbnz on it never.
# The retry expectation comes from the instruction family, not the other side: a function with a
# load-exclusive has exactly one back-edge to one, unless its row is a weak compare-exchange,
# which has none; a function without one has none. Both sides must meet it, have no call, and
# have equal keys, exactly, with every access reachable and every barrier on every path. Each
# row gives a ledger line `RUN gcc ROW@gcc-VERSION - done
# insns=OURS,GCC|fail WHY`, and `matrix.py join gcc` must find every row done, with its evidence.
# A function name defined twice in an object is an error; a row's GCC peer must be defined in its
# own path's object, and in no other.
#
# Every failure names its claim, `[claim ID]` (docs/ASM-aarch64.md, "The claims and their
# controls"). The clean comparison must pass first. Then the negative controls run, each
# recorded with its diagnostic and printed `control NAME: caught`: the gcc join must refuse its
# ledger with a record removed, repeated, without its evidence, or with evidence of the wrong
# arity, a second record of a row on another CPU (a gcc record's CPU is `-`), and the clean ledger
# as a mutant's; each mutant (one row of atomics.s edited by lib.sh's atomics_mutate, or the GCC side's C
# changed) must assemble, and its comparison must exit 0 with a complete ledger in which exactly
# its row fails, once, and every other row is done with its evidence (matrix.py join gcc
# --mutant): ordering dropped from a load and a store,
# ldapr strengthened to ldar, swpal weakened to swpa (sequence), a release fence's dmb ish as dmb
# ishld (barrier operand), an acq_rel fence branching over its dmb ish and a load over its ldr
# (reachable), a seq_cst fence whose dmb ish a cbnz can skip (barrier path), an exchange
# branching over its retry cbnz (retry expectation) and one without its ret (fall-through), a
# load jumped over by b.al and by cbz xzr (reachable), an exchange whose retry is cbnz wzr
# (retry expectation), a load followed by a branch to itself (no reachable ret), a brk before a
# load (a reachable trap), an exchange retrying with tbz on its status (on success, not failure),
# an 8-byte load's
# register as w (width), a byte ldxrb as ldxrh (size
# suffix), an ldadda's destination the zero register (zero destination), a strong
# compare-exchange exiting on a store failure and an LSE-path fetch_nand without its back-edge
# (retry expectation), a clrex inserted (sequence), a function deleted (missing function), a row's
# C function dropped (missing GCC peer), a baseline row's C function also in the rcpc object
# (duplicate GCC peer), a baseline row's C function moved to the lse object (a peer from another
# path), a call inserted, a tail branch to a local label outside the function, resolved by `as`
# with no relocation, a branch to an unlabelled helper just past the function's ELF extent, and a
# cbz to a helper in another section (calls), and an 8-byte store split into two 4-byte stores
# (sequence); and the join must refuse a mutant's ledger cut after its row, and one in which its
# row fails twice. Every comparison and join runs through lib.sh's `tool` (its exit status checked)
# and its ledger through matrix.py's record layer. Last, `matrix.py claims` must find the claims table equal to the sources' ids and
# every control of compare.sh caught by its own claim.
set -uo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../../.."
dir=tests/aarch64/atomics
. "$dir/lib.sh"
lake build a64-atomics-gen >/dev/null || { echo "a64-atomics-gcc: [harness] build failed"; exit 2; }
gen=$PWD/.lake/build/bin/a64-atomics-gen
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0
bad() { echo "a64-atomics-gcc: FAIL: $*"; fail=1; }  # [relay] each caller's message is tagged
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
STX = re.compile(r'^stl?x[rp][bh]?$')
TRAP = ('brk', 'udf', 'hlt')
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
            if m.group(4) in syms: sys.exit(f'compare: [harness] {od}: two functions named {m.group(4)}')
            syms[m.group(4)] = (m.group(2), int(m.group(1), 16), int(m.group(3), 16))
    ins, sec = {}, None
    for line in open(od):
        m = re.match(r'^Disassembly of section (\S+):$', line)
        if m: sec = m.group(1); continue
        # A branch relocation: the branch's target is another section or symbol, resolved at
        # link time, whatever its operand shows.
        m = re.match(r'^\s*([0-9a-f]+):\s+R_AARCH64_(CALL26|JUMP26|CONDBR19|TSTBR14)\b', line)
        if m: ins.setdefault(sec, []).append((int(m.group(1), 16), 'RELOC', '')); continue
        m = re.match(r'^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$', line)
        if m: ins.setdefault(sec, []).append((int(m.group(1), 16), m.group(2), m.group(3).split('//')[0].strip()))
    out = {}
    for fn, (sec, lo, size) in syms.items():
        mine = [x for x in ins.get(sec, []) if lo <= x[0] < lo + size]
        at = {a: mn for a, mn, _ in mine if mn != 'RELOC'}
        live, dead, skipped, fall, edges, noret, traps = paths(mine, at, lo)
        seq, back, calls = [], 0, set()
        for a, mn, ops in mine:
            if mn == 'RELOC' or mn in ('bl', 'blr', 'br'): calls.add(a); continue
            if BR.match(mn):
                t = re.search(r'\b([0-9a-f]+) <', ops)
                # A branch resolved to a target outside the function's extent (a tail call to
                # a helper, with no relocation) counts as a call.
                if not t or int(t.group(1), 16) not in at: calls.add(a); continue
                # A back-edge to a load-exclusive counts only if the entry reaches the branch,
                # the branch can take it (not a cbnz on the zero register, say), and it is
                # taken when the store-exclusive before it failed.
                tg = int(t.group(1), 16)
                if a in live and tg in edges[a] and tg < a and LDX.match(at[tg]) and on_failure(mine, tg, a, mn, ops): back += 1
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
        out[fn] = (tuple(seq), back, len(calls), len(at), dead, skipped, fall, noret, traps)
    return out

ACCESS = re.compile(r'^(ld|st|cas|swp|clrex|dmb|dsb|isb)')

def on_failure(mine, tg, a, mn, ops):
    """Whether the branch at A (to TG) is taken when the last store-exclusive between TG and A
    failed: cbnz on its status register, or tbnz on that register's bit 0, nothing between them
    writing it."""
    insns = [x for x in mine if x[1] != 'RELOC' and tg <= x[0] < a]
    st = [i for i, x in enumerate(insns) if STX.match(x[1])]
    if not st: return False
    s = insns[st[-1]][2].split(',')[0].strip()
    if any(x[2].split(',')[0].strip() == s for x in insns[st[-1] + 1:]): return False
    o = [x.strip() for x in ops.split(',')]
    return (mn == 'cbnz' and o[0] == s) or (mn == 'tbnz' and o[0] == s and o[1] in ('#0', '#0x0'))

FALL, OUT = 'fall', 'out'   # a successor past the function's extent: falling through it, a branch

def paths(mine, at, lo):
    """The function's control flow (each instruction to the next, a branch to its target as
    well, or only, for b; ret, br and a branch out of the function end a path, and so does
    falling through the end of its extent, which is a failure): the instructions the entry
    reaches (LIVE), the accesses and barriers it does not reach, the barriers some path from the
    entry to an end avoids, the reached instructions that fall through the extent's end (the
    last three as 'mnemonic+offset'), the edges, whether no ret is reached, and the reached traps
    (brk, udf, hlt: each ends its path, and is a failure)."""
    insns = [(a, mn, ops) for a, mn, ops in mine if mn != 'RELOC']
    nxt = {insns[i][0]: insns[i + 1][0] for i in range(len(insns) - 1)}
    def succ(a, mn, ops):
        t = re.search(r'\b([0-9a-f]+) <', ops)
        tgt = int(t.group(1), 16) if t and BR.match(mn) else None
        if mn in ('ret', 'br') or mn in TRAP: return []
        tk = tgt if tgt in at else OUT
        k = taken(mn, ops)
        if k == 'always': return [tk]
        if k == 'never': return [nxt.get(a, FALL)]
        return [nxt.get(a, FALL), tk] if BR.match(mn) else [nxt.get(a, FALL)]
    edges = {a: succ(a, mn, ops) for a, mn, ops in insns}
    trap = {a for a, mn, _ in insns if mn in TRAP}
    def reach(avoid):
        seen, todo, end = set(), [lo] if lo in at and lo != avoid else [], False
        while todo:
            a = todo.pop()
            if a in seen: continue
            seen.add(a)
            for b in edges[a]:
                if b in (FALL, OUT): end = True
                elif b != avoid and b not in seen: todo.append(b)
            if not edges[a] and a not in trap: end = True
        return seen, end
    live, _ = reach(None)
    acc = [(a, mn) for a, mn, _ in insns if ACCESS.match(mn)]
    dead = [f'{mn}+{a - lo}' for a, mn in acc if a not in live]
    skipped = [f'{mn}+{a - lo}' for a, mn in acc if a in live and mn in ('dmb', 'dsb', 'isb') and reach(a)[1]]
    fall = [f'{mn}+{a - lo}' for a, mn, _ in insns if a in live and FALL in edges[a]]
    noret = not any(mn == 'ret' and a in live for a, mn, _ in insns)
    traps = [f'{mn}+{a - lo}' for a, mn, _ in insns if a in live and a in trap]
    return live, dead, skipped, fall, edges, noret, traps

def taken(mn, ops):
    """Whether a branch is always taken, never taken, or either ('cond'; None if MN is no
    branch): b, b.al and b.nv (A64 executes NV as AL) always; cbz and tbz on the zero register
    always, cbnz and tbnz on it never."""
    if not BR.match(mn): return None
    if mn in ('b', 'b.al', 'b.nv'): return 'always'
    zr = re.match(r'^[wx]zr\b', ops) is not None
    if zr and mn in ('cbz', 'tbz'): return 'always'
    if zr and mn in ('cbnz', 'tbnz'): return 'never'
    return 'cond'

def why(a, b):
    """The key two different sequences differ in, with its claim."""
    if len(a) != len(b): return '[claim gcc.sequence] sequence'
    for x, y in zip(a, b):
        if x == y: continue
        xm, ym = x.split(':'), y.split(':')
        if xm[0] in ('dmb', 'dsb') and xm[0] == ym[0]: return '[claim gcc.barrier] barrier operand'
        if xm[0] == ym[0] and len(xm) > 2 and len(ym) > 2 and xm[1] == ym[1]: return '[claim gcc.zero-destination] zero destination'
        if xm[0] == ym[0]: return '[claim gcc.width] width'
        if re.sub(r'[bh]$', '', xm[0]) == re.sub(r'[bh]$', '', ym[0]): return '[claim gcc.suffix] size suffix'
        return '[claim gcc.sequence] sequence'
    return '[claim gcc.sequence] sequence'

PATHS = ['baseline', 'rcpc', 'lse']

def compare(matrix, ours_od, gcc_ods, comp):
    """GCC_ODS: the baseline, rcpc and lse objects' disassemblies, in that order."""
    ours, gcc = keys(ours_od), {p: keys(g) for p, g in zip(PATHS, gcc_ods)}
    for r in rows(matrix):
        i, n, path = rid(r), fname(r), r[4]
        case = f'RUN gcc {i}@{comp} -'
        where = [p for p in PATHS if n in gcc[p]]
        if n not in ours: print(f'{case} fail [claim gcc.present] missing function: no {n} in atomics.o'); continue
        if not where: print(f'{case} fail [claim gcc.present] missing GCC peer: no {n} in GCC\'s objects'); continue
        if len(where) > 1: print(f'{case} fail [claim gcc.unique-peer] duplicate GCC peer: {n} in the {" and ".join(where)} objects'); continue
        if where != [path]: print(f'{case} fail [claim gcc.peer-path] the GCC peer {n} is in the {where[0]} object, not the {path} one'); continue
        peer = gcc[path][n]
        errs = []
        for side, (seq, back, calls, _, dead, skipped, fall, noret, traps) in (('ours', ours[n]), ('gcc', peer)):
            ldx = any(LDX.match(t.split(':')[0]) for t in seq)
            want = 1 if ldx and r[0] != 'cas_weak' else 0
            if back != want: errs.append(f'[claim gcc.retry] retry expectation: {side} has {back} back-edges to a load-exclusive, want {want}')
            if calls: errs.append(f'[claim gcc.calls] calls: {side} has {calls}')
            if dead: errs.append(f'[claim gcc.reachable] {side}: no path from the entry reaches {" ".join(dead)}')
            if skipped: errs.append(f'[claim gcc.barrier-path] {side}: a path from the entry to the end avoids {" ".join(skipped)}')
            if fall: errs.append(f'[claim gcc.fallthrough] {side}: {" ".join(fall)} falls through the end of the function\'s extent')
            if noret: errs.append(f'[claim gcc.ret] {side}: no ret on a path from the entry')
            if traps: errs.append(f'[claim gcc.trap] {side}: the trap {" ".join(traps)} is on a path from the entry')
        if not errs and ours[n][:3] != peer[:3]:
            errs.append(f'{why(ours[n][0], peer[0])}: ours {" ".join(ours[n][0])} | gcc {" ".join(peer[0])}')  # [relay] why() names the claim
        print(f'{case} ' + (f'fail {"; ".join(errs)}' if errs else f'done insns={ours[n][3]},{peer[3]}'))  # [relay] errs are tagged

a = sys.argv[1:]
if a[0] == 'csrc': csrc(a[1], a[2], a[3] if len(a) > 3 else '')
elif a[0] == 'compare': compare(a[1], a[2], a[4:], a[3])
elif a[0] == 'keys':
    for fn, k in sorted(keys(a[1]).items()): print(fn, ' '.join(k[0]), *k[1:])
PY
py() { python3 -I "$tmp/cmp.py" "$@"; }

"$gen" 1 "$tmp" > "$tmp/gen.log" 2>&1 || { echo "a64-atomics-gcc: the generator failed: $(tail -3 "$tmp/gen.log")"; exit 1; }  # [relay] its diagnostic
python3 -I "$dir/matrix.py" check "$dir/matrix.txt" "$tmp/matrix.txt" || exit 1  # [relay] matrix.py's diagnostic
declare -A march=([baseline]=armv8-a [rcpc]=armv8-a+rcpc [lse]=armv8-a+lse)
# gccobj DIR [DROP [DUP [TO]]]: compile each path's C (without row DROP; with the baseline row
# DUP's function also in the TO object, default rcpc) and disassemble it, with its symbol table.
gccobj() {
  local d=$1 p
  mkdir -p "$d"
  for p in baseline rcpc lse; do
    py csrc "$dir/matrix.txt" $p "${2:-}" > "$d/$p.c" || return 1
    if [ -n "${3:-}" ] && [ $p = "${4:-rcpc}" ]; then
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
gccobj "$tmp/gcc" || { echo "a64-atomics-gcc: [harness] GCC failed"; exit 1; }
ours "$tmp/atomics.s" || { echo "a64-atomics-gcc: [harness] as rejects atomics.s"; exit 1; }
# cmpw DIR OURS GCC: the comparison of OURS (a disassembly) with GCC's objects in GCC, through
# `tool` (exit 0), its ledger DIR/out.
cmpw() { tool "$1" 0 '' py compare "$dir/matrix.txt" "$2" "$ver" "$3/baseline.od" "$3/rcpc.od" "$3/lse.od"; }
# gjoin DIR LEDGER [CASE]: the gcc join of LEDGER (with --mutant CASE), through `tool`: its
# status (0 a pass, 4 refused, 3 not evidence) in DIR/status, its verdict line required.
gjoin() {
  local v='^(gcc: [0-9]+ of [0-9]+ required cases done|FAIL: not evidence: )'  # [relay] the join's verdict lines
  tool "$1" 0,3,4 "$v" python3 -I "$dir/matrix.py" join gcc "$2" --compilers "$ver" ${3:+--mutant "$3"}
}
d=$(cmpw "$tmp/clean" "$tmp/atomics.od" "$tmp/gcc") || { bad "$d"; exit 1; }  # [relay] tool's diagnostic
cp "$tmp/clean/out" "$tmp/ledger"
grep ' fail ' "$tmp/ledger" | head -20 | sed 's/^/a64-atomics-gcc: FAIL: /'  # [relay] the ledger's tagged failures
d=$(gjoin "$tmp/clean-join" "$tmp/ledger") || { bad "$d"; exit 1; }  # [relay] tool's diagnostic
cat "$tmp/clean-join/out"
[ "$(cat "$tmp/clean-join/status")" = 0 ] || { bad "[relay] the clean comparison (above)"; exit 1; }
# The negative controls: each must be caught, and docs/ASM-aarch64.md's claims table must give
# every claim of compare.sh at least one, all caught (matrix.py claims).
: > "$tmp/controls"
control() { # NAME caught|missed DIAGNOSTIC: recorded for the claims check
  printf '%s %s %s\n' "$1" "$2" "$(tr '\n' ' ' <<< "${3:-}")" >> "$tmp/controls"
  if [ "$2" = caught ]; then echo "control $1: caught (${3:-})" | cut -c1-220
  else echo "control $1: NOT CAUGHT (${3:-})" | cut -c1-260; fi
}
# refused NAME DIR LEDGER [CASE]: the gcc join must refuse LEDGER (status 3 or 4, its diagnostic).
refused() {
  local d
  if ! d=$(gjoin "$2" "$3" "${4:-}"); then control "$1" missed "$d"
  elif [ "$(cat "$2/status")" = 0 ]; then control "$1" missed "accepted"
  else control "$1" caught "$(grep -m1 -F FAIL "$2/out")"; fi  # [relay] reads the join's diagnostic
}
# The gcc join refuses its ledger with a row's record removed, repeated, without its evidence,
# with evidence of the wrong arity, and with a second record of a row on another CPU; and the
# clean ledger as a mutant's (its row did not fail).
r1=$(awk '$2 == "gcc" && $5 == "done" { print $3; exit }' "$tmp/ledger")
awk -v c="$r1" '$3 != c' "$tmp/ledger" > "$tmp/l-removed"
awk -v c="$r1" '{ print } $3 == c { print }' "$tmp/ledger" > "$tmp/l-dup"
awk -v c="$r1" '$3 == c { print $1, $2, $3, $4, $5; next } { print }' "$tmp/ledger" > "$tmp/l-noevidence"
awk -v c="$r1" '$3 == c { $6 = "insns=5" } { print }' "$tmp/ledger" > "$tmp/l-arity"
awk -v c="$r1" '{ print } $3 == c { $4 = "cortex-a53"; print }' "$tmp/ledger" > "$tmp/l-cpu"
for v in removed dup noevidence arity cpu; do refused "gcc-join-$v" "$tmp/j-$v" "$tmp/l-$v"; done
refused mutant-done "$tmp/j-mutant-done" "$tmp/ledger" "$r1"

# The mutants: NAME ROW, then the edits of ROW's function in atomics.s. The comparison must
# exit 0 with a complete ledger: ROW failing, exactly once, and every other row done with its
# evidence (matrix.py join gcc --mutant).
judge() { # NAME ROW OURS GCC: the comparison (through cmpw), then its ledger's join as ROW's mutant's
  local name=$1 row=$2 m=$tmp/mut/$1 d
  d=$(cmpw "$m/cmp" "$3" "$4") || { control "$name" missed "$d"; return; }
  d=$(gjoin "$m/join" "$m/cmp/out" "$row@$ver") || { control "$name" missed "$d"; return; }
  if [ "$(cat "$m/join/status")" = 0 ]; then
    control "$name" caught "$(grep ' fail ' "$m/cmp/out" | cut -d' ' -f6- | cut -c1-160)"
  else
    control "$name" missed "want $row failing and every other row done: $(grep -m2 FAIL "$m/join/out" | tr '\n' ' ' | cut -c1-200)"  # [relay] reads the join's diagnostic
  fi
}
mut() {
  local name=$1 row=$2 m=$tmp/mut/$1; shift 2
  mkdir -p "$m"
  local fn="lxa_a_$(echo "$row" | sed 's/\.-//g; s/\./_/g')"
  atomics_mutate "$tmp/atomics.s" "$m/atomics.s" "$fn" "$@" || { control "$name" missed "the edit does not apply"; return; }
  ours "$m/atomics.s" || { control "$name" missed "does not assemble"; return; }
  judge "$name" "$row" "$m/atomics.od" "$tmp/gcc"
}
mut load-relaxed load.4.acquire.-.baseline 's/^\tldar /\tldr /1'
mut store-relaxed store.4.release.-.baseline 's/^\tstlr /\tstr /1'
mut rcpc-stronger load.4.acquire.-.rcpc 's/^\tldapr /\tldar /1'
mut swp-acquire exchange.4.seq_cst.-.lse 's/^\tswpal /\tswpa /1'
mut fence-ishld fence.-.release.-.baseline 's/^\tdmb ish$/\tdmb ishld/1'
# A fence branching over its barrier to its ret (the barrier never runs), one whose barrier a
# conditional branch can skip, and a load branching over its load.
mut fence-skip fence.-.acq_rel.-.baseline 's/^\tdmb ish$/\tb 1f\n\tdmb ish\n1:/1'
mut fence-cond-skip fence.-.seq_cst.-.baseline 's/^\tdmb ish$/\tcbnz x0, 1f\n\tdmb ish\n1:/1'
# An exchange branching over its retry edge (cbnz), so that a failed store-exclusive returns,
# and one whose ret is removed, falling through its extent into a trap.
mut retry-dead exchange.4.relaxed.-.baseline 's/^\t(cbnz w\d+, \.La\d+_retry)$/\tb 1f\n\t\1\n1:/1'
mut no-ret exchange.4.relaxed.-.baseline 'd/^\tret$/1' 's/^(\.Lend_lxa_a_exchange_4_relaxed_baseline:)$/\1\n\tudf #0/1'
# Always-taken branches over a load (b.al, cbz on the zero register), a never-taken retry edge
# (cbnz on the zero register), and a load followed by a branch to itself (no ret).
mut bal-skip load.4.acquire.-.baseline 's/^\tldar (w\d+), (\[x\d+\])$/\tb.al 1f\n\tldar \1, \2\n1:/1'
mut cbz-zr-skip load.4.acquire.-.baseline 's/^\tldar (w\d+), (\[x\d+\])$/\tcbz xzr, 1f\n\tldar \1, \2\n1:/1'
mut cbnz-zr-retry exchange.4.relaxed.-.baseline 's/^\tcbnz w\d+, (\.La\d+_retry)$/\tcbnz wzr, \1/1'
mut self-loop load.4.acquire.-.baseline 's/^\tret$/1:\n\tb 1b/1'
# A trap before the load (execution never reaches the load or the ret), and an exchange whose
# retry is tested on its status's bit 0 clear (taken after a successful store, not a failed one).
mut trap-load load.4.acquire.-.baseline 'i/^\tldar /1/\tbrk #0'
mut retry-on-success exchange.4.relaxed.-.baseline 's/^\tcbnz (w\d+), (\.La\d+_retry)$/\ttbz \1, #0, \2/1'
mut load-dead load.8.relaxed.-.baseline 's/^\tldr (x\d+), (\[x\d+\])$/\tb 1f\n\tldr \1, \2\n1:\n\tmovz \1, #0, lsl #0/1'
mut load-w load.8.acquire.-.baseline 's/^\tldar x(\d+), /\tldar w\1, /1'
mut ldxrh fetch_add.1.relaxed.-.baseline 's/^\tldxrb /\tldxrh /1'
mut ldadda-zero fetch_add.4.acquire.-.lse 's/^\tldadda (w\d+), w\d+, /\tldadda \1, wzr, /1'
mut strong-weak-exit cas_strong.4.relaxed.relaxed.baseline 's/^\tcbnz (w\d+), (\.La\d+)_retry$/\tcbnz \1, \2_fail/1'
mut nand-no-loop fetch_nand.4.relaxed.-.lse 'd/^\tcbnz /1'
mut clrex load.4.relaxed.-.baseline 'i/^\tret$/1/\tclrex'
mut call load.4.relaxed.-.baseline 'i/^\tret$/1/\tbl lxa_atomics_nowhere'
mut tail-branch load.4.relaxed.-.baseline 's/^\tret$/\tb .Lend_lxa_a_load_1_relaxed_baseline/1'
# A branch to an unlabelled helper just past the function's ELF extent (objdump prints it as
# the function's continuation), the ldar left unreachable.
mut helper-outside load.4.acquire.-.baseline 's/^\tldar (w\d+), (\[x\d+\])$/\tb .Lxhelper\n\tldar \1, \2/1' \
  's/^(\.Lend_lxa_a_load_4_acquire_baseline:)$/\1\n.Lxhelper:\n\tret/1'
# A cbz to a helper in another section: its operand shows the branch's own address, and only
# its CONDBR19 relocation shows where it goes.
mut cross-section load.4.acquire.-.baseline 's/^\tldar (w\d+), (\[x\d+\])$/\tcbz \1, .Lxother\n\tldar \1, \2/1' \
  's/^(\.Lend_lxa_a_load_4_acquire_baseline:)$/\1\n\t.pushsection .text.lxa_other,"ax",@progbits\n.Lxother:\n\tret\n\t.popsection/1'
mut split-store store.8.relaxed.-.baseline 's/^\tstr x(\d+), \[(x\d+)\]$/\tstr w\1, [\2]\n\tstr w\1, [\2, #4]/1'
# A function deleted, a GCC peer missing, a GCC peer defined in two path objects, and one
# defined only in another path's object.
fn=lxa_a_load_2_seq_cst_baseline
mkdir -p "$tmp/mut/deleted"
sed "/^$fn:\$/,/^\t\.size $fn,/d" "$tmp/atomics.s" > "$tmp/mut/deleted/atomics.s"
if ours "$tmp/mut/deleted/atomics.s"; then judge deleted load.2.seq_cst.-.baseline "$tmp/mut/deleted/atomics.od" "$tmp/gcc"
else control deleted missed "does not assemble"; fi
gccobj "$tmp/mut/nopeer/gcc" exchange.2.acq_rel.-.rcpc || bad "[harness] mutant nopeer: GCC failed"
judge nopeer exchange.2.acq_rel.-.rcpc "$tmp/atomics.od" "$tmp/mut/nopeer/gcc"
gccobj "$tmp/mut/dup-peer/gcc" "" load.4.acquire.-.baseline || bad "[harness] mutant dup-peer: GCC failed"
judge dup-peer load.4.acquire.-.baseline "$tmp/atomics.od" "$tmp/mut/dup-peer/gcc"
gccobj "$tmp/mut/moved-peer/gcc" load.4.acquire.-.baseline load.4.acquire.-.baseline lse || bad "[harness] mutant moved-peer: GCC failed"
judge moved-peer load.4.acquire.-.baseline "$tmp/atomics.od" "$tmp/mut/moved-peer/gcc"
# A comparison that stops after the mutant's row (a truncated ledger) must not count as a caught
# mutant: the load-relaxed mutant's ledger cut after its failing row.
r=load.4.acquire.-.baseline
awk -v c="$r@$ver" '{ print } $3 == c { exit }' "$tmp/mut/load-relaxed/cmp/out" > "$tmp/mut/truncated.ledger"
refused truncated "$tmp/mut/j-truncated" "$tmp/mut/truncated.ledger" "$r@$ver"
# ... nor one whose row fails twice.
awk -v c="$r@$ver" '{ print } $3 == c { print }' "$tmp/mut/load-relaxed/cmp/out" > "$tmp/mut/twice.ledger"
refused mutant-twice "$tmp/mut/j-twice" "$tmp/mut/twice.ledger" "$r@$ver"
python3 -I "$dir/matrix.py" claims docs/ASM-aarch64.md compare "$tmp/controls" || fail=1  # [relay] its diagnostics
[ $fail -eq 0 ] && echo "a64-atomics-gcc: OK" || echo "a64-atomics-gcc: FAILED"
exit $fail
