#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Analyse the alignment-order matrix (milestone 20, step 20.0, Q2).

  analyze.py [--out=OUTDIR] [LABEL=]DIR...

Each DIR holds one align TSV per CPU configuration (<cpu>.tsv, from align.c),
optionally under a configuration label given as LABEL=DIR. Writes, beside the
first DIR's TSVs, four evidence files kept apart as the plan and Codex's finding
3 require, and prints the verdicts:

  evidence-ordered-atomic.tsv   general-register rows: exclusive loads, LDAR, STLR,
                                LDAPR and the LSE rows (they must fault when
                                misaligned on a qualified CPU)
  evidence-stxr-order.tsv       general-register rows: STXR/STXP after CLREX,
                                misaligned (the IMPLEMENTATION DEFINED order)
  evidence-sp.tsv               every sp-base row, apart, with the per-row controls
                                and, per CPU, the CPU-level control: a naturally
                                aligned plain 4- or 8-byte LDR at sp = 4 or 8 mod 16
                                (cases ldr_4, ldr_8). sp checking is "enabled" where
                                that control takes an SP alignment fault, otherwise
                                "unavailable" (never "no fault"). 16-byte [sp] rows
                                cannot be data-aligned at a misaligned sp, so they
                                cannot tell the two fault causes apart on their own:
                                they are read against the CPU-level control.
  exploratory-lse2-within16.tsv FEAT_LSE2 CPUs, misaligned accesses within one
                                aligned 16-byte quantity: Arm specifies the access is
                                performed (B2.8.2.1.2, B2.8.2.1.3), checked as such
  exploratory-lse2-cross16.tsv  FEAT_LSE2 CPUs, accesses crossing a 16-byte boundary:
                                CONSTRAINED UNPREDICTABLE (performed or fault), and
                                for ordered accesses SCTLR_ELx.nAA
  exploratory.tsv               the other FEAT_LSE2 rows (aligned, sp-only offsets)
                                and the mismatch and narrow-store rows on every CPU

The gate (plan, 20.0): a row gates on a CPU that implements its instructions
(HWCAP) and lacks FEAT_LSE2 (HWCAP_USCAT). Q2's rule: a result outside Arm's
permitted set fails the gate; if every qualified CPU's misaligned store-exclusive
after CLREX returns status 1 (monitor check first), option a stands; if every one
faults, b; if they differ, d.
"""
import os, sys

def load(path):
    feats, rows, header = {}, [], None
    for line in open(path):
        line = line.rstrip('\n')
        if line.startswith('# '):
            k, _, v = line[2:].partition('\t')
            feats[k] = v
            continue
        f = line.split('\t')
        if header is None:
            header = f
            continue
        if len(f) != len(header):
            continue
        rows.append(dict(zip(header, f)))
    return feats, rows

def flag(feats, key):
    for k, v in feats.items():
        if k.startswith(key):
            return v.strip() == '1'
    return False

def is_alignment_fault(r):
    return r['outcome'] == 'SIGBUS' and r['class'] in ('data-alignment', 'alignment(no-esr)')

def ok_return(r):
    """An access that was performed (or a store-exclusive that ran) consistently."""
    if r['outcome'] != 'RETURNED':
        return False
    k, v, m = r['kind'], r['value'], r['memory']
    if 'OUTSIDE' in m:
        return False
    if k in ('load', 'casfail'):
        return v == 'value=ok' and m == 'unchanged'
    if k == 'rmw':
        return v == 'value=ok'
    if k == 'cas':
        return v == 'value=ok' and m.startswith('changed')
    if k == 'store':
        return m.startswith('changed')
    if k == 'stx':
        return v == 'status=1' and m == 'unchanged'
    if k == 'stxmatch':
        return (v == 'status=0' and m.startswith('changed')) or (v == 'status=1' and m == 'unchanged')
    return True

def judge(r, qualified):
    """(verdict, note) for a general-register row on a CPU qualified for it."""
    mis = r['offclass'] in ('within16', 'cross16')
    if not mis:
        return ('PASS', 'aligned access performed') if ok_return(r) else ('DEFECT', 'aligned access misbehaved')
    if r['kind'] == 'stx':
        if r['outcome'] == 'RETURNED' and r['value'] == 'status=1' and r['memory'] == 'unchanged':
            return ('ORDER-a', 'monitor check first: status 1, no store, no fault')
        if is_alignment_fault(r) and r['memory'] == 'unchanged':
            return ('ORDER-b', 'alignment fault first')
        return ('DEFECT', 'outside the permitted set {status 1 unchanged, alignment fault}')
    if is_alignment_fault(r) and r['memory'] == 'unchanged':
        return ('PASS', 'alignment fault')
    return ('DEFECT', 'misaligned access did not take an alignment fault')

def main():
    dirs = []
    args = sys.argv[1:]
    outdir = None
    if args and args[0].startswith('--out='):
        outdir = args.pop(0)[len('--out='):]
        os.makedirs(outdir, exist_ok=True)
    for a in args:
        label, _, d = a.rpartition('=')
        dirs.append((label, d))
    outdir = outdir or dirs[0][1]
    ev_oa, ev_stx, ev_sp, ev_x, ev_w, ev_c = [], [], [], [], [], []
    spcheck = []
    cols = ['config', 'cpu', 'LSE', 'LRCPC', 'LSE2', 'case', 'family', 'size', 'base', 'offset',
            'offclass', 'outcome', 'class', 'detail', 'value', 'memory', 'verdict', 'note']
    orders, defects, cpu_summ, sp_summ = {}, [], [], []
    for label, d in dirs:
        for fn in sorted(os.listdir(d)):
            if not fn.endswith('.tsv') or fn.startswith(('evidence', 'exploratory')):
                continue
            cpu = fn[:-4]
            feats, rows = load(os.path.join(d, fn))
            lse, rcpc, lse2 = flag(feats, 'HWCAP_ATOMICS'), flag(feats, 'HWCAP_LRCPC'), flag(feats, 'HWCAP_USCAT')
            cfg = label or os.path.basename(os.path.dirname(os.path.abspath(d)))
            counts = {}
            sp_classes = {}
            ctl = [r for r in rows if r['case'] in ('ldr_4', 'ldr_8') and r['base'] == 'sp'
                   and r['offclass'] == 'sp-only']
            if ctl and all(r['class'] == 'SP-alignment' for r in ctl):
                sp_state = 'enabled'
            elif ctl and all(r['outcome'] == 'RETURNED' for r in ctl):
                sp_state = 'unavailable'
            else:
                sp_state = 'inconsistent(' + ','.join(r['case'] + ':' + r['outcome'] + '/' + r['class'] for r in ctl) + ')'
            spcheck.append(f'{cfg}/{cpu}: sp checking {sp_state} (CPU-level control: plain ldr_4 at sp=4 mod 16, '
                           f'ldr_8 at sp=8 mod 16: ' + ', '.join(r['case'] + '=' + (r['class'] if r['outcome'] != 'RETURNED' else 'returned') for r in ctl) + ')')
            for r in rows:
                have = {'v80': True, 'lse': lse, 'rcpc': rcpc}[r['feature']]
                base = [cfg, cpu, str(int(lse)), str(int(rcpc)), str(int(lse2)), r['case'], r['family'],
                        r['size'], r['base'], r['offset'], r['offclass'], r['outcome'], r['class'],
                        r['detail'], r['value'], r['memory']]
                if not have:
                    v = ('ABSENT-OK', 'feature absent: SIGILL') if r['outcome'] == 'SIGILL' else \
                        ('NOTE', 'feature absent in HWCAP but the instruction did not trap')
                    if r['base'] == 'gp':
                        counts[v[0]] = counts.get(v[0], 0) + 1
                    continue
                explore = lse2 or r['family'] in ('excl-explore',)
                if r['base'] == 'sp':
                    spmis = (int(r['offset']) + 256) % 16 != 0
                    cls = r['class'] if r['outcome'] != 'RETURNED' else 'none'
                    key = ('sp-misaligned' if spmis else 'sp-aligned', r['offclass'])
                    sp_classes.setdefault(key, {}).setdefault(cls, 0)
                    sp_classes[key][cls] += 1
                    note = ''
                    if spmis and int(r['size']) == 16:
                        note = (f'16-byte [sp] row: cannot distinguish SP from data alignment fault on its own; '
                                f'CPU-level sp checking {sp_state}; observed {r["outcome"]}/{r["class"]}')
                    elif spmis and r['class'] == 'SP-alignment':
                        note = 'SP alignment fault (SP check before the access)'
                    elif spmis and r['outcome'] == 'RETURNED':
                        note = 'no SP alignment fault: SP checking not enabled or not emulated'
                    elif spmis and is_alignment_fault(r):
                        note = 'data alignment fault through a misaligned sp, no SP fault'
                    ev_sp.append(base + ['SP-EVIDENCE:sp-checking-' + sp_state.split('(')[0], note])
                    continue
                if explore:
                    if lse2 and r['family'] not in ('excl-explore', 'plain') and r['offclass'] == 'within16':
                        performed = ok_return(r) or (r['kind'] in ('stx',) and r['value'] == 'status=1')
                        ev_w.append(base + ['LSE2-WITHIN16:' + ('performed-as-specified' if performed else 'DEVIATES'),
                                            'Arm: an unaligned access within an aligned 16-byte quantity of Normal WB shareable memory is performed'])
                    elif lse2 and r['family'] not in ('excl-explore', 'plain') and r['offclass'] == 'cross16':
                        o = 'fault' if is_alignment_fault(r) else (
                            ('status1-no-fault' if r['kind'] == 'stx' else 'performed') if ok_return(r) else 'other')
                        ev_c.append(base + ['LSE2-CROSS16:' + o, 'CONSTRAINED UNPREDICTABLE: performed or alignment fault'
                                            + ('; ordered: SCTLR_ELx.nAA' if r['family'] in ('ordered', 'ldapr') else '')])
                    else:
                        ev_x.append(base + ['EXPLORATORY', 'LSE2 CPU' if lse2 else 'exploratory row'])
                    continue
                if r['family'] == 'plain':
                    continue
                verdict, note = judge(r, True)
                counts[verdict] = counts.get(verdict, 0) + 1
                row = base + [verdict, note]
                if r['kind'] == 'stx' and r['offclass'] in ('within16', 'cross16'):
                    ev_stx.append(row)
                    orders.setdefault(verdict, []).append(f'{cfg}/{cpu}:{r["case"]}@{r["offset"]}')
                else:
                    ev_oa.append(row)
                if verdict == 'DEFECT':
                    defects.append(f'{cfg}/{cpu}: {r["case"]} gp offset {r["offset"]}: {r["outcome"]} {r["class"]} {r["value"]} {r["memory"]} ({note})')
            cpu_summ.append(f'{cfg}/{cpu}: LSE={int(lse)} LRCPC={int(rcpc)} LSE2={int(lse2)} '
                            + ('[exploratory: LSE2]' if lse2 else '[qualified for v8.0 rows'
                               + (', LSE' if lse else '') + (', LDAPR' if rcpc else '') + ']')
                            + ' ' + ' '.join(f'{k}={v}' for k, v in sorted(counts.items())))
            sp_summ.append(f'{cfg}/{cpu}: ' + '; '.join(
                f'{a}/{b}: ' + ','.join(f'{c}={n}' for c, n in sorted(m.items()))
                for (a, b), m in sorted(sp_classes.items())))
    for name, rows in (('evidence-ordered-atomic.tsv', ev_oa), ('evidence-stxr-order.tsv', ev_stx),
                       ('evidence-sp.tsv', ev_sp), ('exploratory-lse2-within16.tsv', ev_w),
                       ('exploratory-lse2-cross16.tsv', ev_c), ('exploratory.tsv', ev_x)):
        with open(os.path.join(outdir, name), 'w') as f:
            f.write('\t'.join(cols) + '\n')
            for r in rows:
                f.write('\t'.join(r) + '\n')
    print('== configurations')
    for s in cpu_summ:
        print(s)
    print('== sp checking per CPU (CPU-level control; SCTLR_EL1.SA0 is not readable at EL0)')
    for s in spcheck:
        print(s)
    print('== sp-base rows (kept apart; 16-byte [sp] rows are read against the CPU-level control)')
    for s in sp_summ:
        print(s)
    print('== defects (results outside Arm\'s permitted set on a qualified CPU)')
    print('\n'.join(defects) if defects else 'none')
    print('== store-exclusive after CLREX, misaligned, general-register base, qualified CPUs')
    for k, v in sorted(orders.items()):
        print(f'{k}: {len(v)} rows')
    kinds = set(orders) - {'DEFECT'}
    if defects:
        decision = 'GATE FAILS: a result outside the permitted set (recorded as a defect, not followed)'
    elif kinds == {'ORDER-a'}:
        decision = 'a stands: every qualified CPU checks the monitor first (status 1, no fault)'
    elif kinds == {'ORDER-b'}:
        decision = 'b: every qualified CPU faults first'
    elif kinds == {'ORDER-a', 'ORDER-b'}:
        decision = 'd: qualified CPUs take different permitted orders'
    else:
        decision = 'no qualified evidence'
    print('== Q2 by the plan\'s rule: ' + decision)
    # Exploratory summary
    for title, ev in (('LSE2 within-16-byte misaligned (Arm: performed)', ev_w),
                      ('LSE2 cross-16-byte (CONSTRAINED UNPREDICTABLE)', ev_c)):
        print('== ' + title + ': verdict counts by CPU and family')
        agg = {}
        for r in ev:
            k = (r[0] + '/' + r[1], r[6])
            agg.setdefault(k, {}).setdefault(r[16], 0)
            agg[k][r[16]] += 1
        for k in sorted(agg):
            print(' '.join(k) + ': ' + ', '.join(f'{o}={n}' for o, n in sorted(agg[k].items())))
    print('== other exploratory rows (LSE2 aligned/sp-only, mismatch/narrow rows): outcome counts')
    agg = {}
    for r in ev_x:
        key = (r[0] + '/' + r[1], r[6], r[10] + ('' if r[6] != 'excl-explore' else ':' + r[5]))
        o = r[11] if r[11] != 'RETURNED' else 'returned:' + r[14]
        agg.setdefault(key, {}).setdefault(o, 0)
        agg[key][o] += 1
    for k in sorted(agg):
        print(' '.join(k) + ': ' + ', '.join(f'{o}={n}' for o, n in sorted(agg[k].items())))

if __name__ == '__main__':
    main()
