#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Milestone 20, step 20.0: compare GCC's atomics with the plan's mapping and atomicsabi64.

Usage: compare.py MANIFEST OBJDUMP-OUTPUT COMPILER MARCH OUT-SUMMARY OUT-SEQS

For each generated function: the instruction sequence (objdump -dr), its "atomic set"
(the exclusive, ordered, LSE and barrier mnemonics, clrex, external calls, and for
relaxed loads and stores the plain access), and the set the plan's narrow mapping
(m20-plan.md, section 2, "Atomics on AArch64") and atomicsabi64's 32-bit and fence
tables predict for the -march's features.  16-byte functions are expected to call
libatomic (the plan's finding 8)."""
import re, sys

FEATS = {'armv8-a': set(), 'armv8.1-a': {'lse'}, 'armv8.3-a': {'lse', 'rcpc'},
         'armv8.4-a': {'lse', 'rcpc', 'lse2'}}
ACQ = {'consume', 'acquire', 'acq_rel', 'seq_cst'}
REL = {'release', 'acq_rel', 'seq_cst'}
SFX = {0: '', 1: 'b', 2: 'h', 4: '', 8: ''}
LSEOP = {'exchange': 'swp', 'fetch_add': 'ldadd', 'fetch_sub': 'ldadd', 'fetch_and': 'ldclr',
         'fetch_or': 'ldset', 'fetch_xor': 'ldeor'}
ATOMIC = re.compile(r'^(ld[a]?xr[bh]?|st[l]?xr[bh]?|ld[a]?xp|st[l]?xp|ldar[bh]?|stlr[bh]?|'
                    r'ldapr[bh]?|swp[a]?[l]?[bh]?|ld(add|clr|eor|set|smax|smin|umax|umin)'
                    r'[a]?[l]?[bh]?|st(add|clr|eor|set)[l]?[bh]?|casp?[a]?[l]?[bh]?|clrex)$')

def lsuf(o): return ('a' if o in ACQ else '') + ('l' if o in REL else '')

def norm(m, ops):
    """Map an st<op> alias back to ld<op> with a zero destination."""
    a = re.match(r'^st(add|clr|eor|set)([l]?)([bh]?)$', m)
    if a:
        return f'ld{a.group(1)}{a.group(2)}{a.group(3)}', True
    zr = bool(re.search(r'\b[wx]zr\b', ops.split(',')[1] if ',' in ops else ''))
    if m.startswith(('swp', 'ld')) and ATOMIC.match(m) and zr and not m.startswith(('ldxr', 'ldaxr', 'ldar', 'ldapr', 'ldxp', 'ldaxp')):
        return m, True
    return m, False

def expect(op, s, f, w, feats, abi):
    """The atomic set the plan (abi=False) or atomicsabi64 (abi=True) predicts."""
    x = SFX[w]
    loop = {f'ld{"a" if s in ACQ else ""}xr{x}', f'st{"l" if s in REL else ""}xr{x}'}
    if op == 'fence':
        return set() if s == 'relaxed' else {'dmb ishld'} if s in ('consume', 'acquire') \
            else ({'dmb ish'} if not abi or s != 'release' else {'dmb ish', 'dmb ishld+ishst'})
    if op == 'load':
        if s == 'relaxed': return {f'ldr{x}'}
        if s == 'seq_cst': return {f'ldar{x}'}
        return {f'ldapr{x}'} if 'rcpc' in feats else {f'ldar{x}'}
    if op == 'store':
        return {f'str{x}'} if s == 'relaxed' else {f'stlr{x}'}
    if op == 'fetch_nand':
        return loop
    if op in LSEOP:
        return {f'{LSEOP[op]}{lsuf(s)}{x}'} if 'lse' in feats else loop
    if op.startswith('cas'):
        if 'lse' in feats:
            return {f'cas{lsuf(s)}{x}'}
        return loop if abi else loop | {'clrex'}
    raise ValueError(op)

def parse(objdump):
    funcs, cur = {}, None
    for l in open(objdump):
        m = re.match(r'^[0-9a-f]+ <([^>]+)>:', l)
        if m:
            cur = funcs.setdefault(m.group(1), []); continue
        if cur is None: continue
        m = re.match(r'^\s+[0-9a-f]+:\s+R_AARCH64_\w+\s+(\S+)', l)
        if m:
            cur.append(('reloc', m.group(1))); continue
        m = re.match(r'^\s+[0-9a-f]+:\t(\S+)\t?(.*)$', l)
        if m:
            cur.append((m.group(1), ' '.join(m.group(2).split('//')[0].split())))
    return funcs

def main():
    manifest, dump, cc, march, out_sum, out_seq = sys.argv[1:7]
    feats = FEATS[march]
    funcs = parse(dump)
    with open(out_sum, 'w') as hs, open(out_seq, 'w') as hq:
        for l in open(manifest):
            name, op, s, f, w, used, weak = l.rstrip('\n').split('\t')
            w = int(w)
            ins = funcs.get(name, [])
            seq = ' ; '.join(f'{a} {b}'.strip() if a != 'reloc' else f'<{b}>' for a, b in ins)
            hq.write(f'{cc}\t{march}\t{name}\t{seq}\n')
            got, zr, plain, calls = set(), False, set(), set()
            for a, b in ins:
                if a == 'reloc':
                    calls.add(b); continue
                if a == 'dmb':
                    got.add(f'dmb {b}'); continue
                m, z = norm(a, b)
                if ATOMIC.match(m):
                    got.add(m); zr = zr or z
                elif re.match(r'^(ldr|str)[bh]?$', a) and '[sp' not in b:
                    plain.add(a)
            if op == 'fence' and got >= {'dmb ishld'} and 'dmb ishst' in got:
                got = (got - {'dmb ishld', 'dmb ishst'}) | {'dmb ishld+ishst'}
            if op in ('load', 'store') and s == 'relaxed':
                got |= plain
            got |= {f'bl {c}' for c in calls}
            if w == 16:
                pexp = aexp = None
                verdict_p = 'libatomic' if calls and all(c.startswith('__atomic') for c in calls) and not (got - {f'bl {c}' for c in calls}) else 'inline'
                verdict_a = '-'
            else:
                pexp = expect(op, s, f, w, feats, False)
                aexp = expect(op, s, f, w, feats, True)
                verdict_p = 'match' if got == pexp else 'differs'
                verdict_a = ('match' if (got == aexp or (op == 'fence' and s == 'release' and got & aexp == got and got)) else 'differs') \
                    if not (s == 'consume' or f == 'consume') else 'not-in-abi'
            ex = ','.join(sorted(pexp)) if pexp is not None else 'libatomic call'
            hs.write('\t'.join([cc, march, name, op, s, f, str(w), used, weak,
                                ','.join(sorted(got)) or '-', ex, verdict_p, verdict_a,
                                'zr-dest' if zr else '-', ','.join(sorted(plain)) or '-']) + '\n')

main()
