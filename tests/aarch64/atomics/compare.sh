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
# (atomics.s, seed 1, assembled with `as --fatal-warnings`). Both objects are read by
# `a64-atomics-facts` (tests/A64AtomicsFacts.lean), which decodes every word of each function
# symbol's extent (its ELF value and size; an instruction past it belongs to no function, and a
# run of zero words is decoded like any other, as udf #0) with our AArch64 decoder, and prints
# each instruction's text, control flow, branch target and tested register (a ret's too), written
# registers (architectural: w and x alike) and store-exclusive status register, and whether a
# branch relocation lies on it. Each function is analysed by one forward dataflow over its
# decoded control flow (analyse()): each register's provenance (a store-exclusive's status, with
# what the branches on it have established: failed, succeeded or either; x30 the caller's return
# address at the entry; anything else), refined on each edge of a cbz, cbnz, tbz or tbnz, an edge
# no provenance can take being infeasible; a known constant from an immediate move (movz, movn,
# mov of a bitmask); and the store-exclusives that may have failed, each from the store itself
# until a branch on its status establishes its success or a load-exclusive starts again. The words it reaches and its feasible edges give the
# paths. Each function is reduced to its key:
#   - the access sequence, in program order: every load, store (exclusive, ordered, LSE or
#     plain), `clrex` and barrier, as its mnemonic (size suffix included), the architectural
#     width of each data register (w or x), a barrier's operand (dmb ish against ishld), and for
#     an LSE load-operate or swap whether its destination is the zero register (the `st<op>`
#     aliases read as `ld<op>` with a zero destination); register numbers and every other
#     instruction left out;
#   - the loop shape: the number of retry edges: the DFS back-edges from the entry inside a
#     strongly connected component with an exclusive in it (a cycle re-entering the exclusive
#     sequence, wherever its branch lands), each proven only if the dataflow shows it taken only
#     when a store-exclusive failed (a cbnz, or tbnz on bit 0, on a register holding only failed
#     statuses on every path to it). An unproven one (a cmp and b.ne, a status register
#     overwritten, a branch whose status is known 0 there) is refused;
#   - calls: the number of bl, blr and br instructions, of branch relocations (CALL26, JUMP26,
#     CONDBR19 and TSTBR14: a branch to another section or symbol), and of branches whose
#     resolved target is outside the function's extent (one per address);
#   - the paths (its feasible control flow from the entry: each instruction to the next, a branch
#     to its target too, or only, for b; ret, br and a branch out of the function end a path, and
#     so does a trap, brk or udf, which must not be reached, and a word the decoder refuses, which
#     must not be reached either): every access and barrier must lie on a path from the entry,
#     every barrier on every path from the entry to an end (so that a fence's dmb cannot be
#     branched over), and so must every access, but a compare-exchange's store-exclusive, clrex
#     and writeback of the expected value, which are conditional; no instruction the entry reaches
#     may fall through the end of the extent (a missing ret), a ret must be reached, every reached
#     word must have a path to an end (no closed loop), and every reached return must be a plain
#     ret (not retaa or retab) through x30 with x30 unwritten on every path to it; outside a weak
#     compare-exchange, no store-exclusive that may have failed may reach a return. b, b.al and b.nv are always taken (A64 executes NV as AL), and so
#     are cbz and tbz on the zero register; cbnz and tbnz on it never.
# The retry expectation comes from the instruction family, not the other side: a function with a
# load-exclusive has exactly one retry edge, unless its row is a weak compare-exchange, which has
# none (its store failure exits); a function without one has none. Both sides must meet it, have no call, and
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
# load and a run of zero words before one (a reachable trap), an hlt before a load (a word the
# decoder refuses), an exchange retrying with tbz on its status (on success, not failure), an
# exchange whose status register is overwritten through its x name before the cbnz, an exchange
# and a weak compare-exchange retrying with cmp and b.ne (unproven retry edges), an exchange whose
# failed store exits at a cbnz just before its retry (the retry never taken on failure), a weak
# compare-exchange whose store failure branches back before its load-exclusive (a retry cycle),
# a load a cbz branches around (an access not on every path), returns through x0, after x30 is
# overwritten and through retaa (return register), an exchange branching around its retry test
# (a store that may have failed reaching the return), a compare-exchange skipping its store on a
# known constant (unreachable), a fence that may enter a closed loop, an 8-byte load's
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
lake build a64-atomics-gen a64-atomics-facts >/dev/null || { echo "a64-atomics-gcc: [harness] build failed"; exit 2; }
gen=$PWD/.lake/build/bin/a64-atomics-gen facts=$PWD/.lake/build/bin/a64-atomics-facts
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0
bad() { echo "a64-atomics-gcc: FAIL: $*"; fail=1; }  # [relay] each caller's message is tagged
ver=gcc-$(gcc -dumpfullversion)
echo "a64-atomics-gcc: $(command -v gcc): $(gcc --version | head -1) ($ver); as: $(as --version | head -1)"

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
COND = {'cbz', 'cbnz', 'tbz', 'tbnz'}

def keys(facts):
    """a64-atomics-facts' output for an object -> {function: its key and findings (a dict)}. A
    function is its ELF symbol's extent, every word of it decoded: a branch to a word outside it
    is a call."""
    fns, cur = {}, None
    for line in open(facts):
        x = line.rstrip('\n').split('\t')
        if x[0] == 'F':
            if x[1] in fns: sys.exit(f'compare: [harness] {facts}: two functions named {x[1]}')
            cur = fns[x[1]] = (int(x[3]), [])
        else:
            a, text, cf, t, r, bit, w, st, rel, k = x[1:]
            mn, _, ops = text.partition(' ')
            cur[1].append(dict(a=int(a), mn=mn, ops=ops, cf=cf, t=None if t == '-' else int(t), r=r, bit=bit,
                               w=set() if w == '-' else set(w.split(',')) - {'sp'}, st=st, reloc=rel == '1',
                               k=None if k == '-' else int(k)))
    out = {}
    for fn, (lo, mine) in fns.items():
        at = {x['a']: x for x in mine}
        k = analyse(mine, at, lo)
        seq, calls = [], set()
        for x in mine:
            a, mn, ops = x['a'], x['mn'], x['ops']
            if x['reloc'] or x['cf'] in ('bl', 'blr', 'br'): calls.add(a); continue
            if x['cf'] == 'b' or x['cf'].startswith('b.') or x['cf'] in COND:
                # A branch to a word outside the function's extent (a tail call to a helper,
                # with no relocation) counts as a call.
                if x['t'] not in at: calls.add(a)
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
        k.update(seq=tuple(seq), calls=len(calls), words=len(at))
        out[fn] = k
    return out

ACCESS = re.compile(r'^(ld|st|cas|swp|clrex|dmb|dsb|isb)')
FALL, OUT = 'fall', 'out'   # a successor past the function's extent: falling through it, a branch
OTHER, LR = 'other', 'lr'   # a register's provenance: anything else; the caller's return address

def values(t):
    """The values a provenance token allows: a store-exclusive's status 0 (success), 1 (failure)
    or either; a known constant; None for any (OTHER, LR)."""
    if t[0] == 'st': return {'ok': {0}, 'fail': {1}, '?': {0, 1}}[t[2]]
    if t[0] == 'k': return {t[1]}
    return None

def refine(v, p):
    """A register's provenance V (a set of tokens: OTHER, LR, ('st', store-exclusive, outcome)
    with the outcome '?', 'ok' or 'fail', and ('k', constant)) on an edge taken when the
    register's value satisfies P (None: whatever it holds). None if no token can take the edge."""
    if p is None: return v
    out = set()
    for t in v:
        vs = values(t) if isinstance(t, tuple) else None
        if vs is None: out.add(t); continue
        keep = {x for x in vs if p(x)}
        if not keep: continue
        out.add(t if t[0] == 'k' else ('st', t[1], 'ok' if keep == {0} else 'fail' if keep == {1} else '?'))
    return frozenset(out) or None

def analyse(mine, at, lo):
    """The function's control flow and data flow, from the decoded words, as one forward
    dataflow from the entry. The state at a word: each register's provenance (refine()), x30
    holding the caller's return address (LR) at the entry, and the store-exclusives that may have
    failed (pending): each store-exclusive is pending from the store itself until a branch on its
    status establishes its success (the register holding only its success) or a load-exclusive
    starts a new attempt. A store-exclusive sets its status register to its own token, an
    immediate move (movz, movn, mov of a bitmask) its destination to its constant, any other
    write to a register (by its architectural name: xN for wN too) makes it OTHER; a cbz, cbnz,
    tbz or tbnz refines the register it tests on each edge, and an edge no token can take is
    infeasible, as are cbnz and tbnz on the zero register's target and cbz and tbz's
    fall-through. Each word goes to the next, a branch to its
    target too, or only, as its encoding says; ret, br, a branch out of the function, a trap
    (brk, udf) and an undecoded word end a path, and so does falling through the end of the
    extent, which is a failure. Returns the findings: the words the dataflow reaches, its
    feasible edges, retry edges (a DFS back-edge inside a cycle with an exclusive in it: all, and
    those proven taken only when a store-exclusive failed), the accesses and barriers no path
    reaches, those some path to an end avoids, the reached words that fall through the extent's
    end, whether no ret is reached, the returns not through x30 holding the caller's return
    address, the returns a store-exclusive's failure reaches with no load-exclusive since, and the
    reached traps and undecoded words (each as 'mnemonic+offset')."""
    nxt = {mine[i]['a']: mine[i + 1]['a'] for i in range(len(mine) - 1)}
    def get(s, r): return s.get(r, frozenset([OTHER]))
    def out(x, s):
        """X's feasible edges from state S: [(successor, state, proven)], proven when the edge is
        taken only when a store-exclusive failed."""
        a, cf = x['a'], x['cf']
        s = dict(s)
        if LDX.match(x['mn']): s['#pend'] = frozenset()
        if x['st'] != '-': s['#pend'] = s.get('#pend', frozenset()) | {a}
        for r in x['w']:
            s[r] = frozenset([('st', a, '?')]) if r == x['st'] else \
                frozenset([('k', x['k'])]) if x['k'] is not None and len(x['w']) == 1 else frozenset([OTHER])
        if cf in ('ret', 'reta', 'br', 'trap', 'undecoded'): return []
        fall, tk = nxt.get(a, FALL), x['t'] if x['t'] in at else OUT
        k = taken(x)
        if k == 'always': return [(tk, s, False)]
        if k == 'never' or k is None: return [(fall, s, False)]
        if cf.startswith('b.'): return [(fall, s, False), (tk, s, False)]
        if cf in ('cbz', 'cbnz'): set_ = lambda v: v != 0
        else: set_ = lambda v, b=int(x['bit']): (v >> b) & 1 == 1
        taken_if = set_ if cf in ('cbnz', 'tbnz') else (lambda v: not set_(v))
        e = []
        for dest, p in ((tk, taken_if), (fall, lambda v: not taken_if(v))):
            w = refine(get(s, x['r']), p)
            if w is None: continue
            t = dict(s); t[x['r']] = w
            # Success established: the register holds only its store-exclusives' successes.
            if all(isinstance(q, tuple) and q[0] == 'st' and q[2] == 'ok' for q in w):
                t['#pend'] = s.get('#pend', frozenset()) - {q[1] for q in w}
            e.append((dest, t, dest == tk and all(isinstance(q, tuple) and q[0] == 'st' and q[2] == 'fail' for q in w)))
        return e
    def join(a, b):
        if a is None: return b
        return {r: (a.get(r, frozenset() if r == '#pend' else frozenset([OTHER])) |
                    b.get(r, frozenset() if r == '#pend' else frozenset([OTHER]))) for r in set(a) | set(b)}
    state = {}
    if lo in at:
        state[lo] = {'x30': frozenset([LR])}
        todo = [lo]
        while todo:
            a = todo.pop()
            for d, s, _ in out(at[a], state[a]):
                if d in (FALL, OUT): continue
                j = join(state.get(d), s)
                if j != state.get(d): state[d] = j; todo.append(d)
    live = set(state)
    edges, proven = {}, set()
    for a in live:
        es = out(at[a], state[a])
        edges[a] = list(dict.fromkeys(d for d, _, _ in es))
        for d, _, p in es:
            if p and all(p2 for d2, _, p2 in es if d2 == d): proven.add((a, d))
    # The retry edges: DFS back-edges from the entry inside a strongly connected component that
    # has an exclusive (a load- or store-exclusive) in it, wherever they land.
    back_edges, color = [], {}
    if lo in live:
        stack = [(lo, iter(edges[lo]))]; color[lo] = 1
        while stack:
            a, it = stack[-1]
            d = next(it, None)
            if d is None: color[a] = 2; stack.pop(); continue
            if d in (FALL, OUT): continue
            if color.get(d) == 1: back_edges.append((a, d))
            elif d not in color: color[d] = 1; stack.append((d, iter(edges[d])))
    comp = scc(live, edges)
    excl = {comp[a] for a in live if LDX.match(at[a]['mn']) or at[a]['st'] != '-'}
    retry = [(a, d) for a, d in back_edges if comp[a] == comp[d] and comp[a] in excl]
    def reach(avoid):
        seen, todo, end = set(), [lo] if lo in live and lo != avoid else [], False
        while todo:
            a = todo.pop()
            if a in seen: continue
            seen.add(a)
            for b in edges[a]:
                if b in (FALL, OUT): end = True
                elif b != avoid and b not in seen: todo.append(b)
            if not edges[a] and at[a]['cf'] not in ('trap', 'undecoded'): end = True
        return end
    def tag(x): return f'{x["mn"]}+{x["a"] - lo}'
    acc = [x for x in mine if ACCESS.match(x['mn'])]
    rets = [x for x in mine if x['a'] in live and x['cf'] in ('ret', 'reta')]
    # The reached words with no path to an end (a closed loop): the ends are the words with no
    # successor and those that leave the extent.
    pred = {a: set() for a in live}
    for a in live:
        for b in edges[a]:
            if b in pred: pred[b].add(a)
    ok = {a for a in live if not edges[a] or any(b in (FALL, OUT) for b in edges[a])}
    todo = list(ok)
    while todo:
        for b in pred[todo.pop()]:
            if b not in ok: ok.add(b); todo.append(b)
    return dict(
        every=len(retry), back=sum(e in proven for e in retry),
        dead=[tag(x) for x in acc if x['a'] not in live],
        avoided=[(x['mn'], tag(x)) for x in acc if x['a'] in live and reach(x['a'])],
        fall=[tag(x) for x in mine if x['a'] in live and FALL in edges[x['a']]],
        noret=not rets,
        loops=[tag(x) for x in mine if x['a'] in live and x['a'] not in ok],
        badret=[tag(x) for x in rets if x['cf'] != 'ret' or x['r'] != 'x30' or get(state[x['a']], 'x30') != frozenset([LR])],
        pending=[tag(x) for x in rets if state[x['a']].get('#pend')],
        traps=[tag(x) for x in mine if x['a'] in live and x['cf'] == 'trap'],
        undec=[f'+{x["a"] - lo}' for x in mine if x['a'] in live and x['cf'] == 'undecoded'])

def scc(nodes, edges):
    """Tarjan's strongly connected components of the graph: {node: component id}."""
    index, low, on, st, comp, n = {}, {}, set(), [], {}, [0]
    for v0 in sorted(nodes):
        if v0 in index: continue
        work = [(v0, iter([d for d in edges[v0] if d in nodes]))]
        index[v0] = low[v0] = n[0]; n[0] += 1; st.append(v0); on.add(v0)
        while work:
            v, it = work[-1]
            w = next(it, None)
            if w is not None:
                if w not in index:
                    index[w] = low[w] = n[0]; n[0] += 1; st.append(w); on.add(w)
                    work.append((w, iter([d for d in edges[w] if d in nodes])))
                elif w in on: low[v] = min(low[v], index[w])
                continue
            work.pop()
            if work: low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == index[v]:
                while True:
                    w = st.pop(); on.discard(w); comp[w] = v
                    if w == v: break
    return comp

def taken(x):
    """Whether a decoded branch is always taken, never taken, or either ('cond'; None if it is
    no direct branch): b, b.al and b.nv (A64 executes NV as AL) always; cbz and tbz on the zero
    register always, cbnz and tbnz on it never."""
    cf = x['cf']
    if cf in ('b', 'b.al', 'b.nv'): return 'always'
    if cf.startswith('b.'): return 'cond'
    if cf not in COND: return None
    if x['r'] == 'zr': return 'always' if cf in ('cbz', 'tbz') else 'never'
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
    """GCC_ODS: the baseline, rcpc and lse objects' facts, in that order."""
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
        errs, cas = [], r[0].startswith('cas_')
        for side, k in (('ours', ours[n]), ('gcc', peer)):
            ldx = any(LDX.match(t.split(':')[0]) for t in k['seq'])
            want = 1 if ldx and r[0] != 'cas_weak' else 0
            if k['every'] != k['back']: errs.append(f'[claim gcc.retry] {side} has {k["every"] - k["back"]} retry edges (a cycle through an exclusive) not proven taken only on a store-exclusive\'s failure')
            elif k['back'] != want: errs.append(f'[claim gcc.retry] retry expectation: {side} has {k["back"]} retry edges, want {want}')
            if k['pending'] and r[0] != 'cas_weak':
                errs.append(f'[claim gcc.retry] {side}: a store-exclusive that may have failed (its success not established) reaches the return {" ".join(k["pending"])} with no load-exclusive since')
            if k['undec']: errs.append(f'[claim gcc.decode] {side}: the decoder refuses the reached words {" ".join(k["undec"])}')
            if k['calls']: errs.append(f'[claim gcc.calls] calls: {side} has {k["calls"]}')
            if k['dead']: errs.append(f'[claim gcc.reachable] {side}: no path from the entry reaches {" ".join(k["dead"])}')
            bars = [t for mn, t in k['avoided'] if mn in ('dmb', 'dsb', 'isb')]
            # A compare-exchange's store-exclusive, its clrex and its writeback of the expected
            # value are conditional; every other access is on every path.
            accs = [t for mn, t in k['avoided'] if mn not in ('dmb', 'dsb', 'isb') and not (cas and (mn.startswith('st') or mn == 'clrex'))]
            if bars: errs.append(f'[claim gcc.barrier-path] {side}: a path from the entry to the end avoids {" ".join(bars)}')
            if accs: errs.append(f'[claim gcc.access-path] {side}: a path from the entry to the end avoids {" ".join(accs)}')
            if k['fall']: errs.append(f'[claim gcc.fallthrough] {side}: {" ".join(k["fall"])} falls through the end of the function\'s extent')
            if k['noret']: errs.append(f'[claim gcc.ret] {side}: no ret on a path from the entry')
            if k['loops']: errs.append(f'[claim gcc.loop] {side}: {" ".join(k["loops"][:4])} reached, with no path to an end (a closed loop)')
            if k['badret']: errs.append(f'[claim gcc.return] {side}: {" ".join(k["badret"])} is no plain ret through x30 holding the caller\'s return address')
            if k['traps']: errs.append(f'[claim gcc.trap] {side}: the trap {" ".join(k["traps"])} is on a path from the entry')
        if not errs and (ours[n]['seq'], ours[n]['calls']) != (peer['seq'], peer['calls']):
            errs.append(f'{why(ours[n]["seq"], peer["seq"])}: ours {" ".join(ours[n]["seq"])} | gcc {" ".join(peer["seq"])}')  # [relay] why() names the claim
        print(f'{case} ' + (f'fail {"; ".join(errs)}' if errs else f'done insns={ours[n]["words"]},{peer["words"]}'))  # [relay] errs are tagged

a = sys.argv[1:]
if a[0] == 'csrc': csrc(a[1], a[2], a[3] if len(a) > 3 else '')
elif a[0] == 'compare': compare(a[1], a[2], a[4:], a[3])
elif a[0] == 'keys':
    for fn, k in sorted(keys(a[1]).items()): print(fn, ' '.join(k['seq']), {x: y for x, y in k.items() if x != 'seq'})
PY
py() { python3 -I "$tmp/cmp.py" "$@"; }

"$gen" 1 "$tmp" > "$tmp/gen.log" 2>&1 || { echo "a64-atomics-gcc: the generator failed: $(tail -3 "$tmp/gen.log")"; exit 1; }  # [relay] its diagnostic
python3 -I "$dir/matrix.py" check "$dir/matrix.txt" "$tmp/matrix.txt" || exit 1  # [relay] matrix.py's diagnostic
declare -A march=([baseline]=armv8-a [rcpc]=armv8-a+rcpc [lse]=armv8-a+lse)
# gccobj DIR [DROP [DUP [TO]]]: compile each path's C (without row DROP; with the baseline row
# DUP's function also in the TO object, default rcpc) and decode its functions (a64-atomics-facts).
gccobj() {
  local d=$1 p
  mkdir -p "$d"
  for p in baseline rcpc lse; do
    py csrc "$dir/matrix.txt" $p "${2:-}" > "$d/$p.c" || return 1
    if [ -n "${3:-}" ] && [ $p = "${4:-rcpc}" ]; then
      py csrc "$dir/matrix.txt" baseline | grep -F " lxa_a_$(echo "$3" | sed 's/\.-//g; s/\./_/g')(" >> "$d/$p.c" || return 1
    fi
    gcc -O2 -mno-outline-atomics -march="${march[$p]}" -c -o "$d/$p.o" "$d/$p.c" &&
      "$facts" "$d/$p.o" > "$d/$p.facts" || return 1
  done
}
# ours FILE.s: assemble, and decode its functions.
ours() {
  as --fatal-warnings -o "${1%.s}.o" "$1" 2> "${1%.s}.err" || { head -3 "${1%.s}.err"; return 1; }
  "$facts" "${1%.s}.o" > "${1%.s}.facts"
}
gccobj "$tmp/gcc" || { echo "a64-atomics-gcc: [harness] GCC failed"; exit 1; }
ours "$tmp/atomics.s" || { echo "a64-atomics-gcc: [harness] as rejects atomics.s"; exit 1; }
# cmpw DIR OURS GCC: the comparison of OURS (an object's facts) with GCC's objects in GCC, through
# `tool` (exit 0), its ledger DIR/out.
cmpw() { tool "$1" 0 '' py compare "$dir/matrix.txt" "$2" "$ver" "$3/baseline.facts" "$3/rcpc.facts" "$3/lse.facts"; }
# gjoin DIR LEDGER [CASE]: the gcc join of LEDGER (with --mutant CASE), through `tool`: its
# status (0 a pass, 4 refused, 3 not evidence) in DIR/status, its verdict line required.
gjoin() {
  local v='^(gcc: [0-9]+ of [0-9]+ required cases done|FAIL: not evidence: )'  # [relay] the join's verdict lines
  tool "$1" 0,3,4 "$v" python3 -I "$dir/matrix.py" join gcc "$2" --compilers "$ver" ${3:+--mutant "$3"}
}
d=$(cmpw "$tmp/clean" "$tmp/atomics.facts" "$tmp/gcc") || { bad "$d"; exit 1; }  # [relay] tool's diagnostic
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
  judge "$name" "$row" "$m/atomics.facts" "$tmp/gcc"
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
# Two zero words (each `udf #0`) after a nop before the load: every word of the extent is
# decoded, so the zero run is a reached trap; and a word the decoder refuses (hlt) before it.
mut zero-run load.4.acquire.-.baseline 'i/^\tldar /1/\tnop\n\t.inst 0\n\t.inst 0'
mut undecoded load.4.acquire.-.baseline 'i/^\tldar /1/\thlt #0'
# An exchange whose status register is cleared through its X alias before its cbnz (the branch
# is never taken), one retrying through cmp and b.ne (a retry edge not proven failure-taken),
# and a weak compare-exchange retrying the same way (which must have no retry edge at all).
mut status-x-clobber exchange.4.relaxed.-.baseline 's/^(\tstxr w(\d+), .*)$/\1\n\tmovz x\2, #0/1'
mut cmp-retry exchange.4.relaxed.-.baseline 's/^\tcbnz (w\d+), (\.La\d+_retry)$/\tcmp \1, #0\n\tb.ne \2/1'
mut weak-cmp-retry cas_weak.4.relaxed.relaxed.baseline 's/^\tcbnz (w\d+), (\.La\d+)_fail$/\tcmp \1, #0\n\tb.ne \2_retry/1'
# An exchange whose failed store exits at a cbnz on its status just before the real retry, so
# the retry is never taken on failure (its status is known 0 there), and a weak compare-exchange
# whose store failure branches back to its load of the expected value, before the load-exclusive
# (a cycle through the exclusive, wherever it lands).
mut retry-exit-first exchange.4.relaxed.-.baseline 's/^\tcbnz (w\d+), (\.La\d+_retry)$/\tcbnz \1, 1f\n\tcbnz \1, \2/1' 's/^\tret$/1:\n\tret/1'
mut weak-retry-early cas_weak.4.relaxed.relaxed.baseline 's/^(\tldr w\d+, \[x\d+\])$/1:\n\1/1' 's/^\tcbnz (w\d+), \.La\d+_fail$/\tcbnz \1, 1b/1'
# A load a cbz on its own register branches around (the load reachable, but not on every path
# to the return), a return through x0, and a return after x30 is overwritten.
mut load-cond-skip load.4.acquire.-.baseline 's/^\tldar (w\d+), (\[x\d+\])$/\tcbz \1, 1f\n\tldar \1, \2\n1:/1'
mut ret-x0 load.4.acquire.-.baseline 's/^\tret$/\tret x0/1'
mut lr-clobber load.4.acquire.-.baseline 'i/^\tret$/1/\tmovz x30, #0, lsl #0'
# An exchange that branches around its retry test on a zero operand (so a failed store returns,
# its success never established), a strong compare-exchange whose cbz on a register just set to
# 0 skips its store (the store unreachable, with the constant known), a fence that may branch to
# an unconditional self-loop before its dmb (a closed loop), and a load returning with retaa (an
# authenticated return, which faults without pointer authentication; as .inst, since `as` takes
# it only with +pauth).
mut xchg-bypass exchange.4.relaxed.-.baseline 's/^(\tstxr (w\d+), (w\d+), (\[x\d+\]))$/\1\n\tcbz \3, 1f/1' 's/^\tret$/1:\n\tret/1'
mut cas-const-skip cas_strong.4.relaxed.relaxed.baseline 'i/^\tstxr /1/\tmovz w9, #0, lsl #0\n\tcbz w9, 1f' 's/^(\.La\d+_fail:)$/\1\n1:/1'
mut fence-loop fence.-.seq_cst.-.baseline 's/^\tdmb ish$/\tcbnz x0, 2f\n\tdmb ish/1' 's/^\tret$/\tret\n2:\n\tb 2b/1'
mut retaa load.4.acquire.-.baseline 's/^\tret$/\t.inst 0xd65f0bff/1'
mut load-dead load.8.relaxed.-.baseline 's/^\tldr (x\d+), (\[x\d+\])$/\tb 1f\n\tldr \1, \2\n1:\n\tmovz \1, #0, lsl #0/1'
mut load-w load.8.acquire.-.baseline 's/^\tldar x(\d+), /\tldar w\1, /1'
mut ldxrh fetch_add.1.relaxed.-.baseline 's/^\tldxrb /\tldxrh /1'
mut ldadda-zero fetch_add.4.acquire.-.lse 's/^\tldadda (w\d+), w\d+, /\tldadda \1, wzr, /1'
mut strong-weak-exit cas_strong.4.relaxed.relaxed.baseline 's/^\tcbnz (w\d+), (\.La\d+)_retry$/\tcbnz \1, \2_fail/1'
mut nand-no-loop fetch_nand.4.relaxed.-.lse 'd/^\tcbnz /1'
mut clrex load.4.relaxed.-.baseline 'i/^\tret$/1/\tclrex'
mut call load.4.relaxed.-.baseline 'i/^\tret$/1/\tbl lxa_atomics_nowhere'
mut tail-branch load.4.relaxed.-.baseline 's/^\tret$/\tb .Lend_lxa_a_load_1_relaxed_baseline/1'
# A branch to an unlabelled helper just past the function's ELF extent (no symbol marks where
# it begins), the ldar left unreachable.
mut helper-outside load.4.acquire.-.baseline 's/^\tldar (w\d+), (\[x\d+\])$/\tb .Lxhelper\n\tldar \1, \2/1' \
  's/^(\.Lend_lxa_a_load_4_acquire_baseline:)$/\1\n.Lxhelper:\n\tret/1'
# A cbz to a helper in another section: its encoded offset is 0 (its own address), and only
# its CONDBR19 relocation shows where it goes.
mut cross-section load.4.acquire.-.baseline 's/^\tldar (w\d+), (\[x\d+\])$/\tcbz \1, .Lxother\n\tldar \1, \2/1' \
  's/^(\.Lend_lxa_a_load_4_acquire_baseline:)$/\1\n\t.pushsection .text.lxa_other,"ax",@progbits\n.Lxother:\n\tret\n\t.popsection/1'
mut split-store store.8.relaxed.-.baseline 's/^\tstr x(\d+), \[(x\d+)\]$/\tstr w\1, [\2]\n\tstr w\1, [\2, #4]/1'
# A function deleted, a GCC peer missing, a GCC peer defined in two path objects, and one
# defined only in another path's object.
fn=lxa_a_load_2_seq_cst_baseline
mkdir -p "$tmp/mut/deleted"
sed "/^$fn:\$/,/^\t\.size $fn,/d" "$tmp/atomics.s" > "$tmp/mut/deleted/atomics.s"
if ours "$tmp/mut/deleted/atomics.s"; then judge deleted load.2.seq_cst.-.baseline "$tmp/mut/deleted/atomics.facts" "$tmp/gcc"
else control deleted missed "does not assemble"; fi
gccobj "$tmp/mut/nopeer/gcc" exchange.2.acq_rel.-.rcpc || bad "[harness] mutant nopeer: GCC failed"
judge nopeer exchange.2.acq_rel.-.rcpc "$tmp/atomics.facts" "$tmp/mut/nopeer/gcc"
gccobj "$tmp/mut/dup-peer/gcc" "" load.4.acquire.-.baseline || bad "[harness] mutant dup-peer: GCC failed"
judge dup-peer load.4.acquire.-.baseline "$tmp/atomics.facts" "$tmp/mut/dup-peer/gcc"
gccobj "$tmp/mut/moved-peer/gcc" load.4.acquire.-.baseline load.4.acquire.-.baseline lse || bad "[harness] mutant moved-peer: GCC failed"
judge moved-peer load.4.acquire.-.baseline "$tmp/atomics.facts" "$tmp/mut/moved-peer/gcc"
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
