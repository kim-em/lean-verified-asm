#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The negative controls of the AArch64 dynamic-stack harness (tests/aarch64/dynstack/run.sh):
each is a64-dynstack-gen's dyn.s with one feature taken out, by statement.

    control.py SRC KIND

Prints SRC edited for KIND, every other line kept:
    noprobe    every probe `ldr xzr, [sp]` deleted (each dyn_big_* function must lose at least
               one): the probe-less build of claim 4;
    norelease  in each dyn_loop_* function, the release's `add sp, x16, #0` (the statement after
               the label .L<fn>_r_ok) deleted, exactly one per function: claim 1 without the
               release's write of sp;
    lastrelease  in each dyn_loop_* function, the release skipped in the last iteration only
               (`add x9, x21, #1; cmp x9, x19; b.eq .L<fn>_skiprel` after the call
               `bl dyn_observe`, the label after the release's `add sp, x16, #0`), exactly one
               per function: claim 1 with the final release missed;
    staticcfa  in dyn_unwind, the CFI a static frame would have: the CFA rule
               `.cfi_def_cfa 29, N` (on x29, installed by the prologue) made `.cfi_def_cfa 31, N`
               (on sp), and `.cfi_def_cfa_offset N+M` added after the next statement, which must
               be the body area's `sub sp, sp, #M`, exactly one each: claim 3 with the CFA on sp,
               right until a block is allocated.
Exits 1, saying why on stderr, when an edit does not apply exactly so.
"""
import re
import sys


def norm(line):
    """A statement's text, with its comment cut and its blanks normalised."""
    s = line.split('//')[0].strip()
    return re.sub(r'\s*,\s*', ', ', re.sub(r'\s+', ' ', s))


def functions(lines):
    """For each line, the function it is in: the last `name:` label not starting with .L."""
    cur, out = None, []
    for l in lines:
        m = re.match(r'^([A-Za-z_][A-Za-z0-9_]*):\s*$', l)
        if m:
            cur = m.group(1)
        out.append(cur)
    return out


def main():
    if len(sys.argv) != 3:
        sys.exit('usage: control.py SRC noprobe|norelease|lastrelease|staticcfa')
    src, kind = sys.argv[1], sys.argv[2]
    lines = open(src).read().split('\n')
    fns = functions(lines)
    out, edits, skip = [], {}, set()
    for i, l in enumerate(lines):
        f, s = fns[i], norm(l)
        if kind == 'noprobe' and s == 'ldr xzr, [sp]':
            edits[f] = edits.get(f, 0) + 1
            continue
        if kind == 'norelease' and f and f.startswith('dyn_loop_') and \
                s == 'add sp, x16, #0' and i > 0 and norm(lines[i - 1]) == f'.L{f}_r_ok:':
            edits[f] = edits.get(f, 0) + 1
            continue
        if kind == 'lastrelease' and f and f.startswith('dyn_loop_'):
            if s == 'bl dyn_observe':
                out += [l, '\tadd x9, x21, #1', '\tcmp x9, x19', f'\tb.eq .L{f}_skiprel']
                continue
            if s == 'add sp, x16, #0' and i > 0 and norm(lines[i - 1]) == f'.L{f}_r_ok:':
                edits[f] = edits.get(f, 0) + 1
                out += [l, f'.L{f}_skiprel:']
                continue
        if kind == 'staticcfa' and f == 'dyn_unwind':
            m = re.match(r'^\.cfi_def_cfa 29, (\d+)$', s)
            if m:
                nxt = re.match(r'^sub sp, sp, #(\d+)$', norm(lines[i + 1]))
                if not nxt:
                    sys.exit(f'control.py: staticcfa: {lines[i + 1]!r} after {l!r}')
                edits[f] = edits.get(f, 0) + 1
                n = int(m.group(1)) + int(nxt.group(1))
                out += [f'\t.cfi_def_cfa 31, {m.group(1)}', lines[i + 1],
                        f'\t.cfi_def_cfa_offset {n}']
                skip.add(i + 1)
                continue
        if i in skip:
            continue
        out.append(l)
    if kind not in ('noprobe', 'norelease', 'lastrelease', 'staticcfa'):
        sys.exit(f'control.py: unknown kind {kind}')
    defined = sorted({f for f in fns if f})
    want = {'noprobe': [f for f in defined if f.startswith('dyn_big_')],
            'norelease': [f for f in defined if f.startswith('dyn_loop_')],
            'lastrelease': [f for f in defined if f.startswith('dyn_loop_')],
            'staticcfa': ['dyn_unwind']}[kind]
    if not want:
        sys.exit(f'control.py: {kind}: no function to edit in {src}')
    for f in want:
        n = edits.get(f, 0)
        if n == 0 or (kind != 'noprobe' and n != 1):
            sys.exit(f'control.py: {kind}: {n} edits in {f}')
    sys.stdout.write('\n'.join(out))


main()
