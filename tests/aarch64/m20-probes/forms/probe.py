#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Milestone 20, step 20.0: the forms probe (black-box GNU as/objdump behaviour).

Usage: probe.py OUTDIR BINDIR...   (each BINDIR holds `as` and `objdump`; "" = PATH)

Every new instruction form of milestone 20 is assembled on its own, in each mode its
feature allows, with and without --fatal-warnings:
  base   no directive, the assembler's default architecture
  ext    `.arch_extension lse` / `.arch_extension rcpc` before the line
  march  -march=armv8.1-a (lse) / -march=armv8.3-a (rcpc)
For an accepted form the word and objdump's disassembly are recorded.  Writes
OUTDIR/forms.tsv, OUTDIR/summary.tsv (one line per form, mode and assembler) and
OUTDIR/diff.tsv (forms whose result, word or disassembly differ between assemblers).
"""
import os, subprocess, sys, tempfile

DMB_OPTS = ['sy', 'st', 'ld', 'ish', 'ishst', 'ishld', 'nsh', 'nshst', 'nshld',
            'osh', 'oshst', 'oshld']

def forms():
    f = []                                   # (group, needs, text)
    add = lambda g, n, t: f.append((g, n, t))
    for o in DMB_OPTS:
        add('dmb', '', f'dmb {o}')
    for i in range(16):
        add('dmb', '', f'dmb #{i}')
    add('clrex', '', 'clrex')
    for i in (0, 5, 15):
        add('clrex', '', f'clrex #{i}')
    regs = [('b', 'w0'), ('h', 'w0'), ('', 'w0'), ('', 'x0')]
    for base in ('[x1]', '[x1, #0]', '[sp]'):
        for m, need in (('ldar', ''), ('stlr', ''), ('ldapr', 'rcpc')):
            for sz, r in regs:
                add('ordered', need, f'{m}{sz} {r}, {base}')
        for m in ('ldxr', 'ldaxr'):
            for sz, r in regs:
                add('excl', '', f'{m}{sz} {r}, {base}')
        for m in ('stxr', 'stlxr'):
            for sz, r in regs:
                add('excl', '', f'{m}{sz} w2, {r}, {base}')
        for m in ('ldxp', 'ldaxp'):
            add('pair', '', f'{m} w0, w1, {base}')
            add('pair', '', f'{m} x0, x1, {base}')
        for m in ('stxp', 'stlxp'):
            add('pair', '', f'{m} w3, w0, w1, {base}')
            add('pair', '', f'{m} w3, x0, x1, {base}')
    for base in ('[x2]', '[sp]'):
        for op in ('ldadd', 'ldclr', 'ldeor', 'ldset', 'swp', 'cas'):
            for o in ('', 'a', 'l', 'al'):
                for sz, r1, r2 in (('b', 'w0', 'w1'), ('h', 'w0', 'w1'), ('', 'w0', 'w1'),
                                   ('', 'x0', 'x1')):
                    add('lse', 'lse', f'{op}{o}{sz} {r1}, {r2}, {base}')
        for o in ('', 'a', 'l', 'al'):
            add('lse', 'lse', f'casp{o} w0, w1, w2, w3, {base}')
            add('lse', 'lse', f'casp{o} x0, x1, x2, x3, {base}')
    # The store aliases and their spellings with the zero register.
    for op in ('add', 'clr', 'eor', 'set'):
        for o in ('', 'l'):
            for sz, r, z in (('b', 'w0', 'wzr'), ('h', 'w0', 'wzr'), ('', 'w0', 'wzr'),
                             ('', 'x0', 'xzr')):
                add('alias', 'lse', f'st{op}{o}{sz} {r}, [x2]')
                add('alias', 'lse', f'ld{op}{o}{sz} {r}, {z}, [x2]')
        for o in ('a', 'al'):               # acquire forms have no store alias
            add('alias', 'lse', f'ld{op}{o} w0, wzr, [x2]')
            add('alias', 'lse', f'st{op}{o} w0, [x2]')
    for o in ('', 'a', 'l', 'al'):
        add('alias', 'lse', f'swp{o} w0, wzr, [x2]')
        add('alias', 'lse', f'cas{o} w0, wzr, [x2]')
    # Overlap forms the plan's AST admits and its checker refuses.
    ov = [
        ('', 'stxr w0, w0, [x1]'), ('', 'stxr w1, w0, [x1]'), ('', 'stlxr w0, x0, [x1]'),
        ('', 'stxrb w0, w0, [x1]'), ('', 'stxr w1, x0, [x1]'),
        ('', 'stxr w0, x1, [sp]'), ('', 'stxr wzr, w0, [x1]'),
        ('', 'stxp w0, w0, w1, [x2]'), ('', 'stxp w1, w0, w1, [x2]'),
        ('', 'stxp w2, w0, w1, [x2]'), ('', 'stlxp w0, x0, x1, [x2]'),
        ('', 'ldxp x0, x0, [x1]'), ('', 'ldaxp w0, w0, [x1]'), ('', 'ldxp x0, x1, [x0]'),
        ('', 'ldxp xzr, x1, [x4]'), ('', 'ldaxp xzr, x1, [x4]'), ('', 'ldxp x0, x0, [x0]'),
        ('', 'ldxr x0, [x0]'), ('', 'ldar x0, [x0]'), ('', 'stlr x0, [x0]'),
        ('', 'ldar x0, [x1, #8]'), ('', 'ldxr x0, [x1, #8]'),
        ('lse', 'casp x1, x2, x4, x5, [x0]'), ('lse', 'casp x0, x1, x3, x4, [x0]'),
        ('lse', 'casp x0, x2, x4, x5, [x0]'), ('lse', 'casp x0, x1, x0, x1, [x4]'),
        ('lse', 'casp x0, x1, x2, x3, [x0]'), ('lse', 'casp x30, xzr, x2, x3, [x4]'),
        ('lse', 'cas x0, x0, [x1]'), ('lse', 'cas x0, x1, [x0]'), ('lse', 'cas x1, x0, [x0]'),
        ('lse', 'ldadd x0, x0, [x0]'), ('lse', 'ldadd x0, x1, [x1]'),
        ('lse', 'swp x0, x1, [x1]'), ('lse', 'swp x0, x0, [x1]'),
    ]
    for need, t in ov:
        add('overlap', need, t)
    return f

EXT = {'lse': ('.arch_extension lse', '-march=armv8.1-a'),
       'rcpc': ('.arch_extension rcpc', '-march=armv8.3-a')}

def tool(bindir, name):
    return os.path.join(bindir, name) if bindir else name

def version(bindir):
    try:
        out = subprocess.run([tool(bindir, 'as'), '--version'], capture_output=True,
                             text=True, timeout=30).stdout
        return out.splitlines()[0].strip()
    except Exception as e:
        return f'unavailable ({e})'

def assemble(bindir, text, directive, flags, fatal, tmp):
    src = os.path.join(tmp, 'f.s'); obj = os.path.join(tmp, 'f.o')
    with open(src, 'w') as h:
        if directive:
            h.write(f'\t{directive}\n')
        h.write(f'\t{text}\n')
    if os.path.exists(obj):
        os.remove(obj)
    cmd = [tool(bindir, 'as')] + flags + (['--fatal-warnings'] if fatal else []) + ['-o', obj, src]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    msgs = [l.split(': ', 2)[-1] for l in p.stderr.splitlines()
            if 'Error' in l or 'Warning' in l]
    msg = ' | '.join(m.strip() for m in msgs)
    if p.returncode != 0 or not os.path.exists(obj):
        return 'error', msg, '', ''
    d = subprocess.run([tool(bindir, 'objdump'), '-d', obj], capture_output=True, text=True,
                       timeout=60).stdout
    word = dis = ''
    for l in d.splitlines():
        parts = l.split('\t')
        if len(parts) >= 3 and parts[0].strip() == '0:':
            word = parts[1].strip()
            dis = ' '.join(' '.join(parts[2:]).split())
            break
    return ('warn' if msg else 'ok'), msg, word, dis

def main():
    out = sys.argv[1]; bindirs = sys.argv[2:] or ['']
    os.makedirs(out, exist_ok=True)
    fs = forms()
    with open(os.path.join(out, 'forms.tsv'), 'w') as h:
        for g, n, t in fs:
            h.write(f'{g}\t{n or "-"}\t{t}\n')
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        for b in bindirs:
            v = version(b)
            for g, n, t in fs:
                modes = [('base', '', [])]
                if n:
                    d, m = EXT[n]
                    modes += [('ext', d, []), ('march', '', [m])]
                for mode, d, fl in modes:
                    for fatal in (False, True):
                        r, msg, w, dis = assemble(b, t, d, fl, fatal, tmp)
                        rows.append((g, t, n or '-', v, mode, 'fatal' if fatal else 'plain',
                                     r, w, dis, msg))
    with open(os.path.join(out, 'summary.tsv'), 'w') as h:
        h.write('group\tform\tneeds\tassembler\tmode\twarnings\tresult\tword\tdisasm\tmessage\n')
        for r in rows:
            h.write('\t'.join(r) + '\n')
    # Cross-version diff: the same form, mode and warning setting, different outcome.
    by = {}
    for r in rows:
        by.setdefault((r[1], r[4], r[5]), {})[r[3]] = (r[6], r[7], r[8])
    with open(os.path.join(out, 'diff.tsv'), 'w') as h:
        h.write('form\tmode\twarnings\tper-assembler (result word disasm)\n')
        for k, v in by.items():
            if len(set(v.values())) > 1:
                h.write('\t'.join(k) + '\t' +
                        ' || '.join(f'{a}: {" ".join(x)}' for a, x in v.items()) + '\n')
    print(f'forms: {len(fs)} forms, {len(rows)} assemblies, {len(bindirs)} assembler(s)')

main()
