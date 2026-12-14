#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Check that every reference into a Markdown document of this repository resolves.

    scripts/check-doc-refs.py [--verbose]

Scans every tracked text file (README, STATUS, PLAN.md, docs/, the Lean sources and their
docstrings, the scripts and the tests) for two kinds of reference:

1. **Named references**: a Markdown file name followed by one or more quoted or italic names,
   as the documentation writes them (with `<F>` for a file such as docs/ASM): `<F>.md`,
   "JSON"; <F>.md, "Hardening", "Trust assumption"; `<F>.md` "Printing" and "Items";
   `<F>.md` ("Select");
   <F>.md, *Copy relocations*. The file is looked up relative to the referring file, then
   the repository root, then docs/. Each name must be a heading of that file (any level, outside fenced code), or a bold
   run-in title opening a paragraph or list item there (`**Copy relocations** (issue …`,
   `**Floating point.** …`), which the documents also cite. Names are compared ignoring case,
   backticks, emphasis and runs of white space; a name may wrap across lines, also inside
   `--`, `#`, `//` and ` * ` comments.
2. **Markdown links** `[text](FILE.md)`, `[text](FILE.md#anchor)` and `[text](#anchor)`: the
   file must exist, and the anchor must be the GitHub slug of one of its headings.

PLAN.md is human-owned: broken references in it are listed, for the human, but do not fail
the check. Every other broken reference does. Exit status: 0 if every enforced reference
resolves, 1 otherwise, 2 on a usage or I/O error.
"""
import os
import re
import subprocess
import sys

checked = []
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))
HUMAN_OWNED = {'PLAN.md'}

# A Markdown file name, optionally with a directory, optionally in backticks.
FILE_RE = r'`?((?:[A-Za-z0-9_.-]+/)*[A-Za-z0-9_-]+\.md)`?'
# One cited name: "…", “…” or *…* (a single star, not bold). Names may wrap.
NAME_RE = r'(?:"([^"\n]{1,120}(?:\n[^"\n]{0,120}){0,2})"' \
          r'|“([^”\n]{1,120}(?:\n[^”\n]{0,120}){0,2})”' \
          r'|(?<!\*)\*(?![\s*])([^*\n]{1,120}(?:\n[^*\n]{0,120}){0,1})(?<![\s*])\*(?!\*))'
SEP_RE = r'\s*(?:,\s*and|,\s*or|,|and|or|;)?\s*'
REF_RE = re.compile(r'(?<![A-Za-z0-9_/.-])' + FILE_RE + r'\)?[ \t]*,?[ \t]*'
                    r'(?:\n[ \t]*(?:--|#|//|\*)?[ \t]*)?\(?(?:section[ \t]+)?(?=["“*])')
NAME_AT = re.compile(NAME_RE)
SEP_AT = re.compile(SEP_RE)
LINK_RE = re.compile(r'\]\(((?:[A-Za-z0-9_.-]+/)*[A-Za-z0-9_-]+\.md)?(?:#([^)\s]+))?\)')


def norm(s):
    """A cited or defined name, for comparison."""
    s = re.sub(r'\n[ \t]*(?:--|#|//|\*(?=\s))?[ \t]*', ' ', s)
    s = s.replace('`', '').replace('*', '')
    s = re.sub(r'\s+', ' ', s).strip()
    return s.rstrip('.:').strip().lower()


def slug(heading):
    """GitHub's anchor for a heading (before duplicate numbering)."""
    s = heading.strip().lower()
    s = re.sub(r'[^\w\- ]', '', s)
    return s.replace(' ', '-')


_targets = {}


def targets(path):
    """(names, anchors) of the Markdown file at `path`: its headings and bold run-in titles,
    normalised, and its headings' GitHub anchors."""
    if path in _targets:
        return _targets[path]
    names, anchors, counts = set(), set(), {}
    fence = False
    with open(path, encoding='utf-8') as f:
        for line in f:
            if re.match(r'^\s*(```|~~~)', line):
                fence = not fence
                continue
            if fence:
                continue
            m = re.match(r'^#{1,6}\s+(.*?)\s*#*\s*$', line)
            if m:
                names.add(norm(m.group(1)))
                a = slug(m.group(1).replace('`', ''))
                n = counts.get(a, 0)
                counts[a] = n + 1
                anchors.add(a if n == 0 else f'{a}-{n}')
                continue
            m = re.match(r'^\s*(?:[-*+]\s+|\d+\.\s+)?\*\*(.+?)\*\*', line)
            if m:
                names.add(norm(m.group(1)))
    _targets[path] = (names, anchors)
    return _targets[path]


def resolve(src, name):
    """The path of the Markdown file `name` cited from `src`, or None."""
    cands = [os.path.join(os.path.dirname(src), name), name, os.path.join('docs', name)]
    for c in cands:
        p = os.path.normpath(os.path.join(ROOT, c))
        if os.path.isfile(p):
            return p
    return None


def tracked():
    out = subprocess.run(['git', 'ls-files', '-z'], cwd=ROOT, check=True,
                         capture_output=True).stdout.decode()
    return [f for f in out.split('\0') if f]


def lineno(text, pos):
    return text.count('\n', 0, pos) + 1


def scan(rel, text, report):
    """Report every unresolved reference of file `rel` (contents `text`)."""
    for m in REF_RE.finditer(text):
        fname = m.group(1)
        pos = m.end()
        tgt = resolve(rel, fname)
        first = True
        while True:
            if not first:
                s = SEP_AT.match(text, pos)
                if not s or s.end() == pos and not text.startswith(('"', '“', '*'), pos):
                    break
                q = s.end()
            else:
                q = pos
            n = NAME_AT.match(text, q)
            if not n:
                break
            raw = n.group(1) or n.group(2) or n.group(3)
            pos = n.end()
            first = False
            where = f'{rel}:{lineno(text, n.start())}'
            if tgt is None:
                report(rel, where, f'{fname}: no such file')
                break
            checked.append(f'{where}: {fname}, "{re.sub(chr(92) + "s+", " ", raw).strip()}"')
            if norm(raw) not in targets(tgt)[0]:
                cited = re.sub(r'\s+', ' ', raw).strip()
                report(rel, where, f'{fname}, "{cited}": no such heading or titled paragraph')
    if not rel.endswith('.md'):
        return
    fence = False
    for i, line in enumerate(text.split('\n'), 1):
        if re.match(r'^\s*(```|~~~)', line):
            fence = not fence
        if fence:
            continue
        for m in LINK_RE.finditer(line):
            fname, anchor = m.group(1), m.group(2)
            if not fname and not anchor:
                continue
            tgt = os.path.join(ROOT, rel) if not fname else resolve(rel, fname)
            checked.append(f'{rel}:{i}: link {fname or ""}{"#" + anchor if anchor else ""}')
            if tgt is None:
                report(rel, f'{rel}:{i}', f'link to {fname}: no such file')
            elif anchor and anchor.lower() not in targets(tgt)[1]:
                report(rel, f'{rel}:{i}', f'link to {fname or rel}#{anchor}: no such anchor')


def main(argv):
    verbose = '--verbose' in argv[1:]
    if any(a not in ('--verbose',) for a in argv[1:]):
        print(__doc__)
        return 2
    enforced, human = [], []

    def report(rel, where, msg):
        (human if rel in HUMAN_OWNED else enforced).append(f'{where}: {msg}')
    nfiles = 0
    for rel in tracked():
        p = os.path.join(ROOT, rel)
        if not os.path.isfile(p) or os.path.islink(p):
            continue
        try:
            with open(p, encoding='utf-8') as f:
                text = f.read()
        except (UnicodeDecodeError, OSError):
            continue
        if '\0' in text:
            continue
        nfiles += 1
        scan(rel, text, report)
    if verbose:
        for c in checked:
            print(f'  {c}')
    for r in enforced:
        print(f'check-doc-refs: {r}')
    if human:
        print(f'check-doc-refs: {len(human)} broken reference(s) in human-owned files '
              f'(not enforced; pass them on):')
        for r in human:
            print(f'  {r}')
    if enforced:
        print(f'check-doc-refs: {len(enforced)} broken reference(s), of {len(checked)}')
        return 1
    print(f'check-doc-refs: ok ({len(checked)} references in {nfiles} files)')
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main(sys.argv))
    except (OSError, subprocess.CalledProcessError) as e:
        print(f'check-doc-refs: {e}')
        sys.exit(2)
