#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Transcribe one of atomicsabi64's grid tables (an .rst file) into TSV rows.

Usage: rstgrid.py FILE START_HEADING STOP_HEADING
Prints: op <TAB> feature <TAB> cell-id <TAB> instructions (separated by ' ; ').
Rows whose operations share one code cell get the same cell-id.  Each code
cell is labelled with the feature cell beside it (never carried over)."""
import sys

def main():
    path, start, stop = sys.argv[1:4]
    lines = open(path).read().split('\n')
    i0 = next(i for i, l in enumerate(lines) if l.strip() == start)
    i1 = next(i for i, l in enumerate(lines) if i > i0 and l.strip() == stop)
    body = lines[i0:i1]
    hdr = next(i for i, l in enumerate(body) if '+===' in l)
    cand = [[i for i, c in enumerate(l) if c == '+'] for l in body[hdr:]
            if l.strip().startswith('+')]
    pos = max(cand, key=len)
    if len(pos) == 3:                     # no feature column
        pos = [pos[0], pos[1] - 1, pos[1], pos[2]]
    assert len(pos) == 4, pos
    ops, feat, code = [], [], []          # open cells
    ops_cell, feat_cell = [], []          # closed/current cell ids
    cid = 0
    out = []
    opcell_rows = []                      # code cells waiting for their op cell to close
    def toks(text_lines):
        t = []
        for l in text_lines:
            s = l.strip()
            while '``' in s:
                a = s.index('``'); b = s.index('``', a + 2)
                t.append(s[a + 2:b]); s = s[b + 2:]
        names, cur = [], ''
        for x in t:
            cur += x
            if cur.endswith(')') or not cur.endswith('('):
                if cur.endswith(')') or ')' in cur:
                    names.append(cur); cur = ''
        if cur: names.append(cur)
        return names
    for l in body[hdr + 1:]:
        if len(l) <= pos[3] or l[pos[0]] not in '|+':
            continue
        def seg(k): return l[pos[k] + 1:pos[k + 1]]
        border = [set(seg(k)) <= set('-=') and seg(k) != '' for k in range(3)]
        spans = l[pos[1]] not in '|+'          # operation cell spans the feature column
        if not border[0]:
            ops.append(l[pos[0] + 1:pos[2]] if spans else seg(0))
        if not border[1] and not spans:
            feat.append(seg(1))
        if not border[2]:
            c = seg(2).strip()
            if c and not c.startswith('..'):
                code.append(' '.join(c.split()))
        if border[2]:
            f = ' '.join(toks(feat)) or '(only)'
            cid += 1
            opcell_rows.append((f, cid, list(code)))
            code = []
        if border[1] or (border[0] and not border[1]):
            feat = []
        if border[0]:
            names = toks(ops)
            for (f, c, ins) in opcell_rows:
                for n in names:
                    out.append((n, f, c, ins))
            opcell_rows = []; ops = []
    for n, f, c, ins in out:
        print(f"{n}\t{f}\t{c}\t{' ; '.join(ins)}")

main()
