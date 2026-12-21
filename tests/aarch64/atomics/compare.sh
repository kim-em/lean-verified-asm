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
# symbol's extent (its ELF value and size; a run of zero words is decoded like any other, as
# udf #0) with our AArch64 decoder, and prints each instruction's text, control flow, branch
# target and tested register (a ret's too), written registers (architectural: w and x alike),
# store-exclusive status register, and whether any relocation patches any of its bytes (its
# width by its type, from the reader's one table of the AArch64 ELF ABI's types; any other type
# is refused, gcc.reloc-type), and whether the symbol's section is code (PROGBITS, SHF_ALLOC and
# SHF_EXECINSTR; gcc.section).
#
# Each function must match one of its operation's templates (TEMPLATES), the shapes GCC's
# output and ours come in, instruction by instruction (shape()): every position names its
# mnemonic (a size suffix and width from the row) and each operand's role, a register letter or
# a branch label: P the object's address, E the expected slot's, V the operand, D the desired
# value, Q the expected value, O the loaded (old) value, S the store-exclusive status, C the
# LSE cas's compare register, R the result, B a copy of the object's address, T and N
# temporaries. So a compare reads the loaded and the expected value (two roles), the weak
# status is `subs wzr, ws, #0` (GCC's, read by the exit's b.eq) or `cbnz ws` (ours), the
# failure writeback stores the loaded value through the expected slot's address, and the
# store-exclusive stores the role its operation names (D, V, or a computed N) through the
# load-exclusive's base. Lines may be optional (GCC's zero-extension of a subword operand, its
# copy of the base), and a branch's target must be its label's position. A function that
# matches no template's structure (mnemonics, branches, length; or any relocation) fails as an
# unrecognized shape (gcc.shape). Within the template it matches, the roles must bind
# consistently (one register a role, the ret through x30) and keep their live ranges (gcc.roles):
# two live roles never share a register, an instruction that does not name a live role never
# writes its register (so no instruction clobbers the base, the loaded value or a result), no
# role is x30, and the status register is neither the store's data nor its base. The external
# roles must be the call interface's registers (gcc.interface), the roles a row needs coming from
# its operation, not the table: ours the generator's call table's (atomics_table.h; each needed
# role a register, every other -1), GCC's AAPCS64's (x0 the object, x1 the operand or the
# expected slot, x2 the desired value, the result in x0), and a GCC peer, a leaf with no save or
# restore, writes none of the callee-saved x19-x29, x30 and sp. Every template reads exactly its
# operation's inputs (checked when compare.sh starts). Then both
# sides' access sequences must be equal (gcc.sequence): every load, store (exclusive, ordered,
# LSE or plain) and barrier in program order, as its mnemonic, a barrier with its operand (dmb
# ish against ishld). Each row gives a ledger line
# `RUN gcc ROW@gcc-VERSION - done insns=OURS,GCC|fail WHY`, and `matrix.py join gcc` must find
# every row done, with its evidence. A function name defined twice in an object is an error; a
# row's GCC peer must be defined in its own path's object, and in no other.
#
# Every failure names its claim, `[claim ID]` (docs/ASM-aarch64.md, "The claims and their
# controls"). The clean comparison must pass first. Then the negative controls run, each
# recorded with its diagnostic and printed `control NAME: caught`: the gcc join must refuse its
# ledger with a record removed, repeated, without its evidence, or with evidence of the wrong
# arity, a second record of a row on another CPU (a gcc record's CPU is `-`), and the clean ledger
# as a mutant's; each mutant (one row of atomics.s edited by lib.sh's atomics_mutate, or the GCC
# side's C changed) must assemble, and its comparison must exit 0 with a complete ledger in which
# exactly its row fails, once, and every other row is done with its evidence (matrix.py join gcc
# --mutant). The mutants (each commented where it is made) break the sequence, a barrier
# operand, a register width or a size suffix; add a branch, trap, undecoded word, call,
# relocation (at a word or overlapping one) or instruction no template has; break a register
# role at any position (the weak status slot, the compare's operands, the writeback's base, the
# store's data), or bind it to another register than the interface's (ours swapping the object
# and the expected slot, a GCC peer taking its pointer in x1), drop a role the operation needs
# from the table or give it one the operation has not, or have a GCC peer write x19; count an 8-byte relocation's
# eight bytes (GOTREL64) and refuse an unknown type; give a row another operation's loop; put a
# function in a data section; or
# remove a function or a GCC peer, or put a peer in two objects or the wrong one. The join must also refuse a mutant's ledger cut after its row, and one in which
# its row fails twice. Every comparison and join runs through lib.sh's `tool` (its exit status
# checked) and its ledger through matrix.py's record layer. Last, `matrix.py claims` must find
# the claims table equal to the sources' ids and every control of compare.sh caught by its own
# claim.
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

STX = re.compile(r'^st(l?)xr[bh]?$')

# The templates. A row's function must be one of its operation's templates, instantiated at the
# row's size, instruction by instruction: each line a mnemonic (a class name below, given the
# size's suffix, or a literal one) and its operands, in which every register is a role: P the
# object's address, E the expected value's address, V the operand, D the desired value (the
# inputs, live from the entry), and every other capital letter a register the function defines
# (O the old value a load-exclusive or LSE access returns, Q the expected value, N the new
# value, T a temporary, S the store-exclusive's status, B the object's address copied, C the
# value cas compares and returns, R the result). `{W}` is the data width (x for 8 bytes, w
# otherwise), `@L` the branch target labelled `L:`, `MASK` and `EXT` the size's zero-extension
# mask and its extended-register compare. A line starting `?` may be absent. The roles are then
# checked against the registers' live ranges (roles()).
SFX = {'1': 'b', '2': 'h', '4': '', '8': ''}
MASKS = {'1': '#255', '2': '#65535'}
EXTS = {'1': ', uxtb #0', '2': ', uxth #0', '4': '', '8': ''}
CLASS = {'LD': '(?:ldr|ldar|ldapr)', 'ST': '(?:str|stlr)', 'LDX': 'ld(?:a)?xr', 'STX': 'st(?:l)?xr', 'CAS': 'cas(?:a|l|al)?',
         'SWP': 'swp(?:a|l|al)?', 'LDADD': 'ldadd(?:a|l|al)?', 'LDCLR': 'ldclr(?:a|l|al)?', 'LDEOR': 'ldeor(?:a|l|al)?',
         'LDSET': 'ldset(?:a|l|al)?', 'LDR': 'ldr', 'STR': 'str'}
INPUTS, RESULTS = set('PEVD'), set('OR')
ACCESS = re.compile(r'^(ld|st|cas|swp|clrex|dmb|dsb|isb)')
ZEXT = '?and {W}%s, {W}%s, MASK'

def llsc(body, data):
    return [ZEXT % ('V', 'V'), '?orr xB, xzr, xP', 'X: LDX {W}O, [xB]', *body, f'STX wS, {{W}}{data}, [xB]', 'cbnz wS, @X', 'ret']

def lse(op, pre=()):
    return [ZEXT % ('V', 'V'), *pre, f'{op} {{W}}{"N" if pre else "V"}, {{W}}O, [xP]', 'ret']

CAS_HEAD = ['LDR {W}Q, [xE]', ZEXT % ('D', 'D'), 'X: LDX {W}O, [xP]', 'subs {W}zr, {W}O, {W}QEXT', 'b.ne @F', 'STX wS, {W}D, [xP]']
CAS_GCC_EXIT = ['F: csinc wR, wzr, wzr, ne', 'b.eq @Z', 'STR {W}O, [xE]', 'Z: ret']
CAS_OURS_EXIT = ['movz wR, #1, lsl #0', 'b @Z', 'F: STR {W}O, [xE]', 'movz wR, #0, lsl #0', 'Z: ret']
CAS_LSE = ['LDR {W}Q, [xE]', ZEXT % ('D', 'D'), 'orr {W}C, {W}zr, {W}Q', 'CAS {W}C, {W}D, [xP]', 'subs {W}zr, {W}C, {W}QEXT',
           'csinc wR, wzr, wzr, ne', 'b.eq @Z', 'STR {W}C, [xE]', 'Z: ret']
BODY = {'fetch_add': ['add {W}N, {W}O, {W}V'], 'fetch_sub': ['sub {W}N, {W}O, {W}V'], 'fetch_and': ['and {W}N, {W}O, {W}V'],
        'fetch_or': ['orr {W}N, {W}O, {W}V'], 'fetch_xor': ['eor {W}N, {W}O, {W}V'],
        'fetch_nand': ['and {W}T, {W}O, {W}V', 'orn {W}N, {W}zr, {W}T']}
TEMPLATES = {
    'load': {'load': ['LD {W}O, [xP]', 'ret']},
    'store': {'store': [ZEXT % ('V', 'V'), 'ST {W}V, [xP]', 'ret']},
    'fence': {'no barrier': ['ret'], 'dmb ish': ['dmb ish', 'ret'], 'dmb ishld': ['dmb ishld', 'ret']},
    'exchange': {'LL/SC loop': llsc([], 'V'), 'swp': lse('SWP')},
    'fetch_add': {'LSE': lse('LDADD')}, 'fetch_sub': {'LSE': lse('LDADD', ['sub {W}N, {W}zr, {W}V'])},
    'fetch_and': {'LSE': lse('LDCLR', ['orn {W}N, {W}zr, {W}V'])}, 'fetch_or': {'LSE': lse('LDSET')},
    'fetch_xor': {'LSE': lse('LDEOR')}, 'fetch_nand': {},
    'cas_strong': {'LL/SC, exit by b.eq': CAS_HEAD + ['cbnz wS, @X'] + CAS_GCC_EXIT,
                   'LL/SC, exit by b': CAS_HEAD + ['cbnz wS, @X'] + CAS_OURS_EXIT, 'cas': CAS_LSE},
    'cas_weak': {'LL/SC, status compared': CAS_HEAD + ['subs wzr, wS, #0'] + CAS_GCC_EXIT,
                 'LL/SC, status tested by cbnz': CAS_HEAD + ['cbnz wS, @F'] + CAS_OURS_EXIT, 'cas': CAS_LSE},
}
for op, body in BODY.items(): TEMPLATES[op]['LL/SC loop'] = llsc(body, 'N')

def expand(lines, size):
    """A template at SIZE: its variants, each optional line present or absent (without the copy
    `orr xB, xzr, xP`, B is the input P; a MASK line only below 4 bytes), each a list of (label,
    mnemonic regex, operand pattern)."""
    vs = [[]]
    for l in lines:
        opt, l = l.startswith('?'), l.lstrip('?')
        if 'MASK' in l and size not in MASKS: continue
        vs = [v + [l] for v in vs] + (vs if opt else [])
    out = []
    for v in vs:
        if not any(l.startswith('orr xB') for l in v): v = [l.replace('xB', 'xP') for l in v]
        out.append([])
        for l in v:
            lab, _, l = l.rpartition(': ')
            mn, _, ops = l.partition(' ')
            out[-1].append((lab, CLASS[mn] + SFX[size] if mn in CLASS else re.escape(mn),
                            ops.replace('{W}', 'x' if size == '8' else 'w').replace('MASK', MASKS.get(size, '')).replace('EXT', EXTS[size])))
    return out

def operands(pat):
    """An operand pattern -> (regex, [role names in order]); a branch target is any immediate."""
    names = []
    def var(m): names.append(m.group(2)); return m.group(1) + r'(\d+)'
    rx = re.sub(r'([wx])([A-Z])(?![a-z])', var, re.escape(pat).replace('@', '@'))
    rx = re.sub(r'@[A-Z]', r'#-?\\d+', rx)
    return rx, names

def tag(mine, i): return f'{mine[i]["mn"] or "?"}+{mine[i]["a"] - mine[0]["a"]}'

def match(mine, variant):
    """MINE against one variant: None if its mnemonics or branch targets differ (the shape), else
    the roles' registers and their appearances, or a string, the first role broken."""
    if len(mine) != len(variant): return None
    at = {lab: i for i, (lab, _, _) in enumerate(variant) if lab}
    for i, (x, (_, mn, ops)) in enumerate(zip(mine, variant)):
        if not re.fullmatch(mn, x['mn']): return None
        t = re.search(r'@([A-Z])', ops)
        if t and x['t'] != mine[at[t.group(1)]]['a']: return None
        if (x['cf'] != '-') != bool(t or mn == 'ret'): return None
    reg, seen = {}, {}
    for i, (x, (_, mn, ops)) in enumerate(zip(mine, variant)):
        rx, names = operands(ops)
        m = re.fullmatch(rx, x['ops'])
        if not m: return f'{tag(mine, i)} is `{x["mn"]} {x["ops"]}`, not `{ops}`'
        for v, n in zip(names, m.groups()):
            if reg.setdefault(v, n) != n: return f'{tag(mine, i)}: {v} is x{n} here, x{reg[v]} before'
            seen.setdefault(v, []).append(i)
        if mn == 'ret' and x['r'] != 'x30': return f'{tag(mine, i)} returns through {x["r"]}, not x30'
    return roles(mine, reg, seen)

def roles(mine, reg, seen):
    """The roles' live ranges: an input from the entry, another role from its first appearance
    (its definition), to its last appearance, and across the whole loop if it appears in it and
    lives into it. Two roles live at once must be different registers, no instruction may write
    a role's register while it is live unless the role appears in it, no role is x30, and a
    store-exclusive's status is neither its data nor its address."""
    loop = [(j, i) for i, x in enumerate(mine) for j, y in enumerate(mine) if x['t'] is not None and x['t'] == y['a'] and j <= i]
    def live(v):
        lo, hi = (0 if v in INPUTS else min(seen[v]) + 1), (len(mine) - 1 if v in RESULTS else max(seen[v]))
        s = set(range(lo, hi + 1))
        for h, e in loop:
            if any(h <= i <= e for i in seen[v]) and (v in INPUTS or min(seen[v]) < h): s |= set(range(h, e + 1))
        return s
    lv = {v: live(v) for v in reg}
    for v, n in reg.items():
        if n == '30': return f'{v} is x30'
        for u in reg:
            if u < v and reg[u] == n and lv[u] & lv[v]: return f'{u} and {v} are both x{n}, live at once'
        for i in sorted(lv[v] - set(seen[v])):
            if f'x{n}' in mine[i]['w'] and i not in seen[v]: return f'{tag(mine, i)} writes x{n}, {v}, while it is live'
    for i, x in enumerate(mine):
        if STX.match(x['mn']) and x['st'] != '-' and re.findall(r'\b[wx](\d+)\b', x['ops']).count(x['st'][1:]) > 1:
            return f'{tag(mine, i)}: the status register is also its data or address'
    return reg

# The external roles' registers, by the call interface: GCC's by AAPCS64 (the arguments in x0,
# x1, x2 in the C signature's order, the result in x0), ours by the generator's call table
# (atomics_table.h: the object, the expected slot, the operand or desired value, the result).
def gcc_iface(op):
    if op == 'fence': return {}
    if op == 'load': return {'P': '0', 'O': '0'}
    if op == 'store': return {'P': '0', 'V': '1'}
    if op.startswith('cas'): return {'P': '0', 'E': '1', 'D': '2', 'R': '0'}
    return {'P': '0', 'V': '1', 'O': '0'}

# Every template reads exactly the inputs its operation's interface passes, so a matched
# function reads no register the call leaves unset.
for op, ts in TEMPLATES.items():
    for name, lines in ts.items():
        got = set(re.findall(r'(?:[wx]|\{W\})([A-Z])(?![a-z])', ' '.join(lines))) & INPUTS
        if got != set(gcc_iface(op)) & INPUTS:
            sys.exit(f'compare: [harness] the {op} template {name} reads {sorted(got)}, not its interface\'s inputs')

ENTRY = re.compile(r'\s*\{"([^"]+)", \w+, \w+, \w+, (?:-?\d+, ){7}(-?\d+), (-?\d+), (-?\d+), (-?\d+),')

def our_ifaces(table):
    """atomics_table.h -> {row id: its interface, or why the table's entry is not one}: ra the
    object, re the expected slot, rv the operand (a compare-exchange's desired value), rr the
    result. The roles a row's operation has (gcc_iface's, by the operation, not the table) must
    each have a register, and the others none (-1)."""
    out = {}
    for line in open(table):
        m = ENTRY.match(line)
        if not m: continue
        op = m.group(1).split('.')[0]
        ra, re_, rv, rr = m.group(2, 3, 4, 5)
        f = {'P': ra, 'E': re_, 'D' if op.startswith('cas') else 'V': rv, 'R' if op.startswith('cas') else 'O': rr}
        need = gcc_iface(op)
        bad = [f'no register for {k}' for k in need if f[k] == '-1'] + \
              [f'{k} in x{v}, which a {op} has not' for k, v in f.items() if k not in need and v != '-1']
        out[m.group(1)] = f'[claim gcc.interface] the call table gives {"; ".join(bad)}' if bad else {k: f[k] for k in need}
    return out

# The registers AAPCS64 has a callee preserve (x19-x29, the frame and link registers, sp): a
# GCC peer, a leaf with no save and restore in any template, writes none of them.
CALLEE = {f'x{i}' for i in range(19, 31)} | {'sp'}

def shape(mine, r, iface, aapcs=False):
    """Row R's function MINE against its operation's templates, its external roles bound to
    IFACE (AAPCS: GCC's, whose callee-saved registers it must not write): None, or why not
    (claimed)."""
    for i, x in enumerate(mine):
        if x['reloc']: return f'[claim gcc.shape] a relocation applies to {tag(mine, i)}'
        if aapcs and x['w'] & CALLEE:
            return f'[claim gcc.interface] {tag(mine, i)} writes {",".join(sorted(x["w"] & CALLEE))}, which AAPCS64 has the callee preserve'
    why = None
    for name, lines in TEMPLATES[r[0]].items():
        for v in expand(lines, r[1] if r[1] != '-' else '8'):
            m = match(mine, v)
            if isinstance(m, dict):
                bad = [f'{k} is {"x" + m[k] if k in m else "absent"}, but the call passes it in x{n}' for k, n in iface.items() if m.get(k) != n]
                if not bad: return None
                m = None
                if not why: why = f'[claim gcc.interface] {name}: {"; ".join(bad)}'
            if m and not why: why = f'[claim gcc.roles] {name}: {m}'
    if why: return why
    return f'[claim gcc.shape] in no template of {r[0]} (' + ', '.join(TEMPLATES[r[0]]) + f'): {" ; ".join(x["mn"] or "?" for x in mine)}'

def keys(facts):
    """a64-atomics-facts' output for an object -> {function: (its words, whether its section is
    code, its access sequence)}:
    every load, store, LSE access, clrex and barrier, as its mnemonic (a barrier with its operand)."""
    fns, code, cur = {}, {}, None
    for line in open(facts):
        x = line.rstrip('\n').split('\t')
        if x[0] == 'F':
            if x[1] in fns: sys.exit(f'compare: [harness] {facts}: two functions named {x[1]}')
            cur = fns[x[1]] = []
            code[x[1]] = x[5] == '1'
        else:
            a, text, cf, t, r, bit, w, st, rel = x[1:]
            mn, _, ops = text.partition(' ')
            cur.append(dict(a=int(a), mn='' if text == '?' else mn, ops=ops, cf=cf, t=None if t == '-' else int(t),
                            r=r, w=set() if w == '-' else set(w.split(',')), st=st, reloc=rel == '1'))
    return {fn: (mine, code[fn], tuple(f'{x["mn"]} {x["ops"]}' if x['mn'] in ('dmb', 'dsb', 'isb') else x['mn']
                             for x in mine if ACCESS.match(x['mn']))) for fn, mine in fns.items()}

def why(a, b):
    """The key two different access sequences differ in, with its claim."""
    if len(a) == len(b) and all(x == y or (x.split(' ')[0] == y.split(' ')[0] and x.startswith('dmb ')) for x, y in zip(a, b)):
        return '[claim gcc.barrier] barrier operand'
    return '[claim gcc.sequence] sequence'

PATHS = ['baseline', 'rcpc', 'lse']

def compare(matrix, ours_od, table, gcc_ods, comp):
    """TABLE: our call table (atomics_table.h); GCC_ODS: the baseline, rcpc and lse objects'
    facts, in that order."""
    ours, gcc, ifs = keys(ours_od), {p: keys(g) for p, g in zip(PATHS, gcc_ods)}, our_ifaces(table)
    for r in rows(matrix):
        i, n, path = rid(r), fname(r), r[4]
        case = f'RUN gcc {i}@{comp} -'
        where = [p for p in PATHS if n in gcc[p]]
        if n not in ours: print(f'{case} fail [claim gcc.present] missing function: no {n} in atomics.o'); continue
        if not where: print(f'{case} fail [claim gcc.present] missing GCC peer: no {n} in GCC\'s objects'); continue
        if len(where) > 1: print(f'{case} fail [claim gcc.unique-peer] duplicate GCC peer: {n} in the {" and ".join(where)} objects'); continue
        if where != [path]: print(f'{case} fail [claim gcc.peer-path] the GCC peer {n} is in the {where[0]} object, not the {path} one'); continue
        (a, ca, sa), (b, cb, sb) = ours[n], gcc[path][n]
        errs = [f'{side}: [claim gcc.section] {n} is not in a code section (PROGBITS, allocated, executable)'
                for side, c in (('ours', ca), ('gcc', cb)) if not c]
        if i not in ifs: sys.exit(f'compare: [harness] {table}: no entry for {i}')
        ea = ifs[i] if isinstance(ifs[i], str) else shape(a, r, ifs[i])  # [relay] our_ifaces() names the claim
        errs += [f'{side}: {e}' for side, e in (('ours', ea), ('gcc', shape(b, r, gcc_iface(r[0]), True))) if e]  # [relay] shape() names the claim
        if not errs and sa != sb: errs.append(f'{why(sa, sb)}: ours {" ".join(sa)} | gcc {" ".join(sb)}')  # [relay] why() names the claim
        print(f'{case} ' + (f'fail {"; ".join(errs)}' if errs else f'done insns={len(a)},{len(b)}'))  # [relay] errs are tagged

a = sys.argv[1:]
if a[0] == 'csrc': csrc(a[1], a[2], a[3] if len(a) > 3 else '')
elif a[0] == 'compare': compare(a[1], a[2], a[3], a[5:], a[4])
elif a[0] == 'retype':
    # retype OBJ FROM TO: the first RELA entry of type FROM given type TO (a control's object).
    b = bytearray(open(a[1], 'rb').read())
    shoff, shnum = int.from_bytes(b[0x28:0x30], 'little'), int.from_bytes(b[0x3C:0x3E], 'little')
    for k in range(shnum):
        h = shoff + 64 * k
        if int.from_bytes(b[h + 4:h + 8], 'little') != 4: continue
        off, size = int.from_bytes(b[h + 24:h + 32], 'little'), int.from_bytes(b[h + 32:h + 40], 'little')
        for e in range(off, off + size, 24):
            if int.from_bytes(b[e + 8:e + 12], 'little') == int(a[2]):
                b[e + 8:e + 12] = int(a[3]).to_bytes(4, 'little')
                open(a[1], 'wb').write(b)
                sys.exit(0)
    sys.exit(f'compare: [harness] {a[1]}: no relocation of type {a[2]}')
elif a[0] == 'keys':
    for fn, (_, _, k) in sorted(keys(a[1]).items()): print(fn, ' '.join(k))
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
cmpw() { tool "$1" 0 '' py compare "$dir/matrix.txt" "$2" "${4:-$tmp/atomics_table.h}" "$ver" "$3/baseline.facts" "$3/rcpc.facts" "$3/lse.facts"; }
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
judge() { # NAME ROW OURS GCC [TABLE]: the comparison (through cmpw), then its ledger's join as ROW's mutant's
  local name=$1 row=$2 m=$tmp/mut/$1 d
  d=$(cmpw "$m/cmp" "$3" "$4" "${5:-}") || { control "$name" missed "$d"; return; }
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
# Two zero words (each `udf #0`) before the load: every word of the extent is decoded, so the
# zero run is a trap in the function; and a word the decoder refuses (hlt) before it.
mut zero-run load.4.acquire.-.baseline 'i/^\tldar /1/\t.inst 0\n\t.inst 0'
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
# A fence whose dmb a cbz on a W register skips, its X register set to 1 << 32 (W zero); a load
# with a relocated immediate move (the linker rewrites it); an exchange retrying to its
# store-exclusive, not its load-exclusive (a failed store clears the reservation); a fence that
# sets x1 to 0 or 1 on two paths and then loops on cbnz x1 to itself; a fetch_add whose loop
# writes its base register; and a weak compare-exchange retrying to its load-exclusive (a strong
# one's loop).
mut width-skip fence.-.seq_cst.-.baseline 's/^\tdmb ish$/\tmovz x1, #1, lsl #32\n\tcbz w1, 1f\n\tdmb ish\n1:/1'
mut reloc-imm load.4.relaxed.-.baseline 'i/^\tret$/1/\tmovz x9, #:abs_g0:lxa_atomics_nowhere'
mut stxr-retry exchange.4.relaxed.-.baseline 's/^(\tstxr w\d+, .*)$/2:\n\1/1' 's/^\tcbnz (w\d+), \.La\d+_retry$/\tcbnz \1, 2b/1'
mut merged-loop fence.-.seq_cst.-.baseline 's/^\tdmb ish$/\tcbz x0, 1f\n\tmovz x1, #1\n\tb 2f\n1:\n\tmovz x1, #0\n2:\n\tcbnz x1, 2b\n\tdmb ish/1'
mut base-write fetch_add.4.relaxed.-.baseline 's/^(\tldxr w\d+, \[(x\d+)\])$/\1\n\tadd \2, \2, #8/1'
mut weak-strong-loop cas_weak.4.relaxed.relaxed.baseline 's/^\tcbnz (w\d+), (\.La\d+)_fail$/\tcbnz \1, \2_retry/1'
# A weak compare-exchange in GCC's shape, but its status slot `add w3, w3, #0`, which sets no
# flags (seed 1's registers); and the same with `subs wzr, w3, #0`, GCC's own, which must pass
# (the first's control: judged by the clean ledger's join, not as a mutant). A strong
# compare-exchange comparing its loaded value with itself, one writing back to the object, not
# the expected slot, and a load with an ABS16 relocation patching its bytes 1 and 2.
gccweak() { # STATUS-SLOT: the edits turning seed 1's weak compare-exchange into GCC's shape
  echo "s/^\tcbnz (w\d+), \.La\d+_fail$/\t$1/1"; echo 'd/^\tmovz w\d+, #1, lsl #0$/1'; echo 'd/^\tb \.La\d+_done$/1'
  echo 's/^(\.La\d+)_fail:$/\1_fail:\n\tcsinc w26, wzr, wzr, ne\n\tb.eq \1_done/1'; echo 'd/^\tmovz w\d+, #0, lsl #0$/1'
}
mapfile -t ed < <(gccweak 'add w3, w3, #0')
mut weak-status-add cas_weak.4.relaxed.relaxed.baseline "${ed[@]}"
mapfile -t ed < <(gccweak 'subs wzr, w3, #0')
m=$tmp/mut/weak-status-subs; mkdir -p "$m"
if atomics_mutate "$tmp/atomics.s" "$m/atomics.s" lxa_a_cas_weak_4_relaxed_relaxed_baseline "${ed[@]}" && ours "$m/atomics.s" &&
   d=$(cmpw "$m/cmp" "$m/atomics.facts" "$tmp/gcc") && d=$(gjoin "$m/join" "$m/cmp/out") && [ "$(cat "$m/join/status")" = 0 ]; then
  echo "control weak-status-subs: passes, as it must"
else bad "[harness] GCC's own weak shape, assembled as ours, does not pass: $(grep -m1 ' fail ' "$m/cmp/out" 2>/dev/null)"; fi
mut cas-cmp-self cas_strong.4.relaxed.relaxed.baseline 's/^\tsubs wzr, (w\d+), w\d+$/\tsubs wzr, \1, \1/1'
mut cas-wb-object cas_strong.4.relaxed.relaxed.baseline 's/^\tstr (w\d+), \[x1\]$/\tstr \1, [x4]/1'
# An exchange storing the value its load-exclusive returned (O and V one register while both live).
mut xchg-store-old exchange.1.relaxed.-.baseline 's/^(\tstxrb w\d+, )w\d+(, \[x\d+\])$/\1w21\2/1'
mut reloc-overlap load.4.acquire.-.baseline 'i/^\tldar /1/\t.reloc .+1, R_AARCH64_ABS16, lxa_atomics_nowhere'
# A function deleted, a GCC peer missing, a GCC peer defined in two path objects, and one
# defined only in another path's object.
fn=lxa_a_load_2_seq_cst_baseline
mkdir -p "$tmp/mut/deleted"
sed "/^$fn:\$/,/^\t\.size $fn,/d" "$tmp/atomics.s" > "$tmp/mut/deleted/atomics.s"
if ours "$tmp/mut/deleted/atomics.s"; then judge deleted load.2.seq_cst.-.baseline "$tmp/mut/deleted/atomics.facts" "$tmp/gcc"
else control deleted missed "does not assemble"; fi
# A load row's function moved to .rodata, its symbol still STT_FUNC and its bytes unchanged.
mkdir -p "$tmp/mut/rodata-fn"
sed '/^\t\.globl lxa_a_load_4_relaxed_baseline$/,/^lxa_a_load_4_relaxed_baseline:$/ s/^\t\.section \.text,"ax",@progbits$/\t.section .rodata,"a",@progbits/' \
  "$tmp/atomics.s" > "$tmp/mut/rodata-fn/atomics.s"
if ours "$tmp/mut/rodata-fn/atomics.s"; then judge rodata-fn load.4.relaxed.-.baseline "$tmp/mut/rodata-fn/atomics.facts" "$tmp/gcc"
else control rodata-fn missed "does not assemble"; fi
# A strong compare-exchange whose object and expected-slot registers are swapped throughout
# (consistent roles, the wrong interface: the call table's), and a GCC load peer whose pointer
# arrives in x1 (`uint32_t f(uint32_t *, uint32_t *p)`: AAPCS64 passes the row's in x0).
fn=lxa_a_cas_strong_4_relaxed_relaxed_baseline
read -r ra re < <(awk -F', ' '$1 ~ /"cas_strong\.4\.relaxed\.relaxed\.baseline"/ { print $12, $13 }' "$tmp/atomics_table.h")
mkdir -p "$tmp/mut/cas-swap-pe"
sed -E "/^$fn:\$/,/^\t\.size $fn,/ { s/\b([wx])$ra\b/\1@T/g; s/\b([wx])$re\b/\1$ra/g; s/([wx])@T/\1$re/g }" \
  "$tmp/atomics.s" > "$tmp/mut/cas-swap-pe/atomics.s"
if [ -n "$ra" ] && ! cmp -s "$tmp/atomics.s" "$tmp/mut/cas-swap-pe/atomics.s" && ours "$tmp/mut/cas-swap-pe/atomics.s"; then
  judge cas-swap-pe cas_strong.4.relaxed.relaxed.baseline "$tmp/mut/cas-swap-pe/atomics.facts" "$tmp/gcc"
else control cas-swap-pe missed "the edit does not apply"; fi
g=$tmp/mut/gcc-arg-swap/gcc
if gccobj "$g" load.4.relaxed.-.baseline &&
   echo 'uint32_t lxa_a_load_4_relaxed_baseline(uint32_t *u, uint32_t *p) { (void)u; return __atomic_load_n(p, __ATOMIC_RELAXED); }' >> "$g/baseline.c" &&
   gcc -O2 -mno-outline-atomics -march=armv8-a -c -o "$g/baseline.o" "$g/baseline.c" && "$facts" "$g/baseline.o" > "$g/baseline.facts"; then
  judge gcc-arg-swap load.4.relaxed.-.baseline "$tmp/atomics.facts" "$g"
else bad "[harness] mutant gcc-arg-swap: GCC failed"; fi
# Call tables giving a load row no result register (-1), and giving it an operand register it
# has not: the roles a row needs come from its operation, not from the table.
mkdir -p "$tmp/mut/table-no-result" "$tmp/mut/table-extra-role"
awk -F', ' -v OFS=', ' '$1 ~ /"load\.4\.relaxed\.-\.baseline"/ { $15 = "-1" } { print }' "$tmp/atomics_table.h" > "$tmp/mut/table-no-result/atomics_table.h"
awk -F', ' -v OFS=', ' '$1 ~ /"load\.4\.relaxed\.-\.baseline"/ { $14 = "5" } { print }' "$tmp/atomics_table.h" > "$tmp/mut/table-extra-role/atomics_table.h"
for v in no-result extra-role; do
  if cmp -s "$tmp/atomics_table.h" "$tmp/mut/table-$v/atomics_table.h"; then control "table-$v" missed "the edit does not apply"
  else judge "table-$v" load.4.relaxed.-.baseline "$tmp/atomics.facts" "$tmp/gcc" "$tmp/mut/table-$v/atomics_table.h"; fi
done
# A GCC exchange peer (LL/SC) whose store-exclusive status is w19, which AAPCS64 has the callee
# preserve: GCC's assembly with that register renamed, assembled.
g=$tmp/mut/gcc-status-x19/gcc fn=lxa_a_exchange_4_relaxed_baseline
if gccobj "$g" && gcc -O2 -mno-outline-atomics -march=armv8-a -S -o "$g/baseline.s" "$g/baseline.c" &&
   st=$(sed -n "/^$fn:/,/\.size\t$fn,/p" "$g/baseline.s" | grep -oP '^\tstxr\tw\K[0-9]+' | head -1) && [ -n "$st" ] &&
   sed -i -E "/^$fn:/,/\.size\t$fn,/ s/\bw$st\b/w19/g" "$g/baseline.s" &&
   as --fatal-warnings -o "$g/baseline.o" "$g/baseline.s" && "$facts" "$g/baseline.o" > "$g/baseline.facts"; then
  judge gcc-status-x19 exchange.4.relaxed.-.baseline "$tmp/atomics.facts" "$g"
else control gcc-status-x19 missed "the edit does not apply"; fi
# A load with an 8-byte relocation starting at a padding word just before it, so that only its
# second half patches the function: assembled as ABS64, then retyped GOTREL64 (307, which gas
# cannot write), whose eight bytes the facts reader must count; and the same retyped 281, a type
# the ABI leaves unallocated, which it must refuse.
fn=lxa_a_load_4_relaxed_baseline
mkdir -p "$tmp/mut/reloc-gotrel64" "$tmp/mut/reloc-unknown"
sed "s/^$fn:\$/\t.reloc ., BFD_RELOC_64, lxa_atomics_nowhere\n\t.word 0\n&/" "$tmp/atomics.s" > "$tmp/mut/reloc-gotrel64/atomics.s"
cp "$tmp/mut/reloc-gotrel64/atomics.s" "$tmp/mut/reloc-unknown/atomics.s"
m=$tmp/mut/reloc-gotrel64
if as --fatal-warnings -o "$m/atomics.o" "$m/atomics.s" && py retype "$m/atomics.o" 257 307 && "$facts" "$m/atomics.o" > "$m/atomics.facts"; then
  judge reloc-gotrel64 load.4.relaxed.-.baseline "$m/atomics.facts" "$tmp/gcc"
else control reloc-gotrel64 missed "does not assemble or decode"; fi
m=$tmp/mut/reloc-unknown
if as --fatal-warnings -o "$m/atomics.o" "$m/atomics.s" && py retype "$m/atomics.o" 257 281; then
  if "$facts" "$m/atomics.o" > "$m/atomics.facts" 2> "$m/facts.err"; then control reloc-unknown missed "the facts reader accepted it"
  else control reloc-unknown caught "$(head -1 "$m/facts.err")"; fi  # [relay] the reader's diagnostic
else control reloc-unknown missed "does not assemble"; fi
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
