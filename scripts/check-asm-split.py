#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Check that the milestone-13 split of docs/ASM.md lost no section.

Historical: a one-time check of step 13.10's split, against the old file at e90a97e. It is
not run in CI, and later edits of the new files' headings may make it fail; it records how
each old section was placed.

    scripts/check-asm-split.py [--base REV] [--lines]

Reads docs/ASM.md as it was before the split (at REV, default e90a97e, main before step
13.10) and checks, against the working tree's docs/ASM.md (shared), docs/ASM-x86_64.md and
docs/ASM-aarch64.md:

* every heading of the old file is listed in `PLACE` below, and every entry of `PLACE` is a
  heading of the old file;
* each old heading is a heading of exactly one of the new files, the one `PLACE` names (under
  its new title, if `PLACE` renames it), and of no other;
* where `PLACE` says a section was split (its heading kept in one file, part of its body
  moved under a new heading in another), that new heading is in the other file, exactly once.

With `--lines`, it also lists every non-blank line of the old file that is not, verbatim, a
line of one of the new files (the reworded ones). Exit status 0 if every check passes, 1
otherwise, 2 on a usage error or if REV cannot be read.
"""
import os
import re
import subprocess
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))
SHARED, X86, A64 = 'docs/ASM.md', 'docs/ASM-x86_64.md', 'docs/ASM-aarch64.md'
NEW = [SHARED, X86, A64]

# old heading -> (file, new heading or None if unchanged, [(other file, heading of the part
# moved there)])
PLACE = {
    'The assembly program: a guide for backend authors': (SHARED, None, []),
    'Overview': (SHARED, None, []),
    'Architectures': (SHARED, None, []),
    'Sections': (SHARED, None, []),
    # The alignment fill's bytes and the printing of constant expressions are x86-64's.
    'Items': (SHARED, None, [(X86, 'Items on x86-64')]),
    'Data constructors': (SHARED, None, []),
    'Symbols': (SHARED, None, []),
    'Names': (SHARED, None, []),
    'Printing': (SHARED, None, []),
    'Checking': (SHARED, None, []),
    'x86-64 instruction and data forms': (X86, None, []),
    'Observed `as` behaviour worth knowing': (X86, None, []),
    # CodeModel, preemptibility and indirection are the core's; the access sequences,
    # emitters, checker rules, copy relocations, TLS and the PIC harness are the target's.
    'Code models': (SHARED, None, [(X86, 'Code models on x86-64')]),
    # The shared section summarises the model; the Lean model is x86-64's (milestones 16, 20).
    'Link model': (SHARED, None, [(X86, 'The x86-64 link model')]),
    'Frames': (X86, None, []),
    'Hardening': (X86, None, []),
    'Building blocks': (X86, None, []),
    'Builtins': (X86, None, []),
    '`fabs` and `fneg`': (X86, None, []),
    '`fmin` and `fmax`': (X86, None, []),
    'Unsigned integer conversions': (X86, None, []),
    '`fma`': (X86, None, []),
    '`Const.zero`': (X86, None, []),
    'Select': (X86, None, []),
    'Block.copy and Block.set': (X86, None, []),
    'Linked fragments': (X86, None, []),
    'Jump.table': (X86, None, []),
    'Const.loadFloat and the constant pool': (X86, None, []),
    'Atomics': (X86, None, []),
    'Tls.address': (X86, None, []),
    'The dynamic area': (X86, None, []),
    'The stack protector': (X86, None, []),
    'Inline assembly': (X86, None, []),
    'Stepping scalar SSE': (X86, None, []),
    'JSON': (SHARED, None, [(X86, 'JSON on x86-64')]),
    'Versioning': (SHARED, None, []),
    # Integers and names are the format's; constant expressions, registers, addresses and
    # operands are x86-64's codec.
    'Values': (SHARED, None, [(X86, 'Constant expressions, registers, addresses and operands')]),
    'Instructions': (X86, None, []),
    'Items, sections, symbols': (SHARED, None, []),
    'Decoding, strictness and errors': (SHARED, None, []),
    'Encoding and the round trip': (SHARED, None, []),
    'The schema': (SHARED, None, []),
    'The phase-safe API': (X86, None, []),
    'The CLI': (SHARED, None, []),
    # The generic ELF writer is summarised in the shared "Object output".
    'Direct ELF output': (X86, None, [(SHARED, 'Object output')]),
    'What the object contains': (X86, None, []),
    'How it is tested (PLAN.md, Testing item 8)': (X86, None, []),
    'Encoder': (X86, None, []),
    'The peephole pass': (X86, None, []),
    'Regions, chunks and refusals': (X86, None, []),
    'What it rewrites': (X86, None, []),
    'The observation relation': (X86, None, []),
    'Tests': (X86, None, []),
}


def headings(text):
    """The headings of Markdown `text` outside fenced code. A fence closes only on its
    opening character, repeated at least as often, alone on its line."""
    out, fence = [], None
    for line in text.split('\n'):
        f = re.match(r'^ {0,3}(`{3,}|~{3,})(.*)$', line)
        if fence is None:
            if f and not (f.group(1)[0] == '`' and '`' in f.group(2)):
                fence = f.group(1)
                continue
        else:
            if f and f.group(1)[0] == fence[0] and len(f.group(1)) >= len(fence) \
                    and not f.group(2).strip():
                fence = None
            continue
        m = re.match(r'^ {0,3}#{1,6}\s+(.*?)(?:\s+#+)?\s*$', line)
        if m:
            out.append(m.group(1))
    return out


def main(argv):
    args = argv[1:]
    base, lines = 'e90a97e', False
    while args:
        a = args.pop(0)
        if a == '--base' and args:
            base = args.pop(0)
        elif a == '--lines':
            lines = True
        else:
            print(__doc__)
            return 2
    try:
        old = subprocess.run(['git', 'show', f'{base}:docs/ASM.md'], cwd=ROOT, check=True,
                             capture_output=True).stdout.decode()
    except subprocess.CalledProcessError as e:
        print(f'check-asm-split: cannot read docs/ASM.md at {base}: {e.stderr.decode().strip()}')
        return 2
    new = {f: open(os.path.join(ROOT, f), encoding='utf-8').read() for f in NEW}
    heads = {f: headings(t) for f, t in new.items()}
    bad = []
    old_heads = headings(old)
    for h in old_heads:
        if h not in PLACE:
            bad.append(f'old heading "{h}" is not placed')
    for h in PLACE:
        if h not in old_heads:
            bad.append(f'"{h}" is not a heading of the old docs/ASM.md')
    if len(set(old_heads)) != len(old_heads):
        bad.append('the old docs/ASM.md repeats a heading')
    for h in old_heads:
        if h not in PLACE:
            continue
        f, renamed, parts = PLACE[h]
        want = renamed or h
        n = heads[f].count(want)
        others = [g for g in NEW if g != f and (h in heads[g] or want in heads[g])]
        if n != 1:
            bad.append(f'"{h}": {n} headings "{want}" in {f}, expected 1')
        if others:
            bad.append(f'"{h}": also a heading of {", ".join(others)}')
        where = f'{f}' + (f' as "{renamed}"' if renamed else '')
        for g, part in parts:
            k = heads[g].count(part)
            if k != 1:
                bad.append(f'"{h}": {k} headings "{part}" in {g}, expected 1')
            where += f"; with a part in {g}, \"{part}\""
        print(f'  {h}: {where}')
    if lines:
        have = set()
        for t in new.values():
            have |= set(t.split('\n'))
        missing = [(i, l) for i, l in enumerate(old.split('\n'), 1) if l.strip() and l not in have]
        print(f'check-asm-split: {len(missing)} old lines reworded (not verbatim in the new files):')
        for i, l in missing:
            print(f'  {i}: {l}')
    for b in bad:
        print(f'check-asm-split: {b}')
    if bad:
        return 1
    print(f'check-asm-split: ok ({len(old_heads)} old headings, each in exactly one new file)')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
