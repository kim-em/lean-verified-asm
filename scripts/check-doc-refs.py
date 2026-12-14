#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Check that every reference into a Markdown document of this repository resolves.

    scripts/check-doc-refs.py [--verbose]
    scripts/check-doc-refs.py --self-test

Scans every tracked text file (README, STATUS, PLAN.md, docs/, the Lean sources and their
docstrings, the scripts, the schema and the tests) for two kinds of reference:

1. **Named references**: a Markdown file name followed by one or more quoted or italic names,
   as the documentation writes them (with `<F>` for a file such as docs/ASM): `<F>.md`,
   "JSON"; <F>.md, "Hardening", "Trust assumption"; `<F>.md` "Printing" and "Items";
   `<F>.md` ("Select"); <F>.md, *Copy relocations*. The names after the first are separated
   by `,`, `and` or `or`, and a list may continue across lines, also across `--`, `#`, `//`
   and ` * ` comment prefixes. In JSON files, `\\"` delimits names too. The file is looked up
   relative to the referring file, then the repository root, then docs/. Each name must be a
   heading of that file (any level, outside fenced code), or a bold run-in title opening a
   paragraph or list item there (`**Copy relocations** (issue …`, `**Floating point.** …`),
   which the documents also cite. Names are compared ignoring case, backticks, emphasis and
   runs of white space.
2. **Markdown links** `[text](FILE.md)`, `[text](FILE.md#anchor)` and `[text](#anchor)`, with
   or without a title (`[text](FILE.md "title")`, whose title is not a citation), in Markdown
   files outside fenced code: the file is resolved relative to the linking file only, as
   GitHub does, and the anchor must be exactly one of the IDs GitHub generates for the file's
   headings (duplicates numbered `-1`, `-2`, … as GitHub numbers them).

PLAN.md is human-owned: broken references in it are listed, for the human, but do not fail
the check. Every other broken reference does. Exit status: 0 if every enforced reference
resolves, 1 otherwise, 2 on a usage or I/O error (a tracked file that cannot be read; files
that are not UTF-8 text are skipped, as is this script, whose self-test cases are broken on
purpose). `--self-test` runs the checker on generated
repositories and checks its verdicts.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

HUMAN_OWNED = {'PLAN.md'}

# A Markdown file name, optionally with a directory, optionally in backticks.
FILE_RE = r'`?((?:[A-Za-z0-9_.-]+/)*[A-Za-z0-9_-]+\.md)`?'
# White space, possibly across lines and their comment prefixes.
GAP_RE = r'(?:[ \t]|\n[ \t]*(?:--|#|//|\*(?=[ \t\n]))?)*'
# One cited name: "…", “…” or *…* (a single star, not bold). Names may wrap.
NAME_RE = r'(?:"([^"\n]{1,120}(?:\n[^"\n]{0,120}){0,2})"' \
          r'|“([^”\n]{1,120}(?:\n[^”\n]{0,120}){0,2})”' \
          r'|(?<!\*)\*(?![\s*])([^*\n]{1,120}(?:\n[^*\n]{0,120}){0,1})(?<![\s*])\*(?!\*))'
REF_RE = re.compile(r'(?<![A-Za-z0-9_/.-])' + FILE_RE + r'\)?[ \t]*,?' + GAP_RE +
                    r'\(?(?:section[ \t]+)?(?=["“*])')
NAME_AT = re.compile(NAME_RE)
SEP_AT = re.compile(GAP_RE + r'(?:,' + GAP_RE + r'(?:and|or)\b|,|and\b|or\b)' + GAP_RE)
# An inline link: `](destination` then an optional title, then `)`.
LINK_RE = re.compile(r'\]\((?:<([^<>\n]*)>|([^\s()<>]*))'
                     r'([ \t]+(?:"[^"\n]*"|\'[^\'\n]*\'|\([^()\n]*\)))?[ \t]*\)')
FENCE_RE = re.compile(r'^ {0,3}(`{3,}|~{3,})(.*)$')


def norm(s):
    """A cited or defined name, for comparison."""
    s = re.sub(r'\n[ \t]*(?:--|#|//|\*(?=\s))?[ \t]*', ' ', s)
    s = s.replace('`', '').replace('*', '')
    s = re.sub(r'\s+', ' ', s).strip()
    return s.rstrip('.:').strip().lower()


def slug(heading):
    """GitHub's anchor for a heading, before duplicate numbering: lower case, punctuation
    other than `-` and `_` removed, spaces to `-`."""
    s = heading.replace('`', '').strip().lower()
    s = re.sub(r'[^\w\- ]', '', s)
    return s.replace(' ', '-')


def unfenced(text):
    """The lines of Markdown `text` with their numbers, and whether each is outside fenced
    code. A fence closes only on the opening character, at least as many times, alone."""
    out, fence = [], None
    for i, line in enumerate(text.split('\n'), 1):
        m = FENCE_RE.match(line)
        if fence is None:
            if m and not (m.group(1)[0] == '`' and '`' in m.group(2)):
                fence = m.group(1)
                out.append((i, line, False))
                continue
            out.append((i, line, True))
        else:
            if m and m.group(1)[0] == fence[0] and len(m.group(1)) >= len(fence) \
                    and not m.group(2).strip():
                fence = None
            out.append((i, line, False))
    return out


class Checker:
    def __init__(self, root):
        self.root = root
        self._targets = {}
        self.checked, self.enforced, self.human = [], [], []

    def targets(self, path):
        """(names, anchors) of the Markdown file at `path`: its headings and bold run-in
        titles, normalised, and the anchor IDs GitHub generates for its headings."""
        if path in self._targets:
            return self._targets[path]
        names, anchors, occ = set(), set(), {}
        with open(path, encoding='utf-8') as f:
            text = f.read()
        for _, line, live in unfenced(text):
            if not live:
                continue
            m = re.match(r'^ {0,3}#{1,6}\s+(.*?)(?:\s+#+)?\s*$', line)
            if m:
                names.add(norm(m.group(1)))
                base = slug(m.group(1))
                # github-slugger: count per base slug, and skip every ID already generated.
                r = base
                while r in occ:
                    occ[base] += 1
                    r = f'{base}-{occ[base]}'
                occ[r] = 0
                anchors.add(r)
                continue
            m = re.match(r'^\s*(?:[-*+]\s+|\d+\.\s+)?\*\*(.+?)\*\*', line)
            if m:
                names.add(norm(m.group(1)))
        self._targets[path] = (names, anchors)
        return self._targets[path]

    def resolve(self, src, name, prose):
        """The path of the Markdown file `name` cited from `src`, or None. Links resolve
        relative to `src` only; prose citations also from the root and from docs/."""
        cands = [os.path.join(os.path.dirname(src), name)]
        if prose:
            cands += [name, os.path.join('docs', name)]
        for c in cands:
            p = os.path.normpath(os.path.join(self.root, c))
            if os.path.isfile(p):
                return p
        return None

    def report(self, rel, where, msg):
        (self.human if rel in HUMAN_OWNED else self.enforced).append(f'{where}: {msg}')

    def scan(self, rel, text):
        md = rel.endswith('.md')
        lines = unfenced(text) if md else None
        if md:
            # Mask fenced code, and link titles (a title is not a citation).
            masked = []
            for i, line, live in lines:
                if not live:
                    masked.append(' ' * len(line))
                    continue
                masked.append(LINK_RE.sub(
                    lambda m: m.group(0) if not m.group(3) else
                    m.group(0)[:m.start(3) - m.start(0)] + ' ' * len(m.group(3)) +
                    m.group(0)[m.end(3) - m.start(0):], line))
            body = '\n'.join(masked)
        elif rel.endswith('.json'):
            body = text.replace('\\"', ' "')
        else:
            body = text
        for m in REF_RE.finditer(body):
            fname = m.group(1)
            pos = m.end()
            tgt = self.resolve(rel, fname, True)
            first = True
            while True:
                q = pos
                if not first:
                    s = SEP_AT.match(body, pos)
                    if not s:
                        break
                    q = s.end()
                n = NAME_AT.match(body, q)
                if not n:
                    break
                raw = n.group(1) or n.group(2) or n.group(3)
                pos, first = n.end(), False
                where = f'{rel}:{body.count(chr(10), 0, n.start()) + 1}'
                cited = re.sub(r'\s+', ' ', raw).strip()
                self.checked.append(f'{where}: {fname}, "{cited}"')
                if tgt is None:
                    self.report(rel, where, f'{fname}: no such file')
                    break
                if norm(raw) not in self.targets(tgt)[0]:
                    self.report(rel, where,
                                f'{fname}, "{cited}": no such heading or titled paragraph')
        if not md:
            return
        for i, line, live in lines:
            if not live:
                continue
            for m in LINK_RE.finditer(line):
                dest = m.group(1) if m.group(1) is not None else m.group(2)
                fm = re.fullmatch(r'((?:[A-Za-z0-9_.-]+/)*[A-Za-z0-9_-]+\.md)?(?:#(.*))?', dest)
                if not dest or not fm:
                    continue
                fname, anchor = fm.group(1), fm.group(2)
                self.checked.append(f'{rel}:{i}: link {dest}')
                tgt = os.path.join(self.root, rel) if not fname else \
                    self.resolve(rel, fname, False)
                if tgt is None:
                    self.report(rel, f'{rel}:{i}', f'link to {fname}: no such file')
                elif anchor is not None and anchor not in self.targets(tgt)[1]:
                    self.report(rel, f'{rel}:{i}',
                                f'link to {fname or rel}#{anchor}: no such anchor')

    def run(self):
        out = subprocess.run(['git', 'ls-files', '-z'], cwd=self.root, check=True,
                             capture_output=True).stdout.decode()
        n = 0
        for rel in [f for f in out.split('\0') if f]:
            p = os.path.join(self.root, rel)
            if not os.path.isfile(p) or os.path.islink(p):
                continue
            if os.path.realpath(p) == os.path.realpath(__file__):
                continue  # this script: its self-test cases are deliberately broken
            with open(p, 'rb') as f:
                data = f.read()
            if b'\0' in data:
                continue
            try:
                text = data.decode('utf-8')
            except UnicodeDecodeError:
                continue
            n += 1
            self.scan(rel, text)
        return n


def check(root, verbose=False, quiet=False):
    c = Checker(root)
    nfiles = c.run()
    if quiet:
        return c
    if verbose:
        for x in c.checked:
            print(f'  {x}')
    for r in c.enforced:
        print(f'check-doc-refs: {r}')
    if c.human:
        print(f'check-doc-refs: {len(c.human)} broken reference(s) in human-owned files '
              f'(not enforced; pass them on):')
        for r in c.human:
            print(f'  {r}')
    if c.enforced:
        print(f'check-doc-refs: {len(c.enforced)} broken reference(s), of {len(c.checked)}')
    else:
        print(f'check-doc-refs: ok ({len(c.checked)} references in {nfiles} files)')
    return c


# Self-test cases: files of a generated repository, and the broken references expected
# (`file:line: message`, exactly).
SELF_TEST = {
    'docs/ASM.md': '''# Guide

## Direct ELF output

## Foo

## Foo

## Foo-1

[root-relative](docs/ASM-x86_64.md#direct-elf-output)
[relative](ASM-x86_64.md#direct-elf-output)
[Guide](ASM-x86_64.md "x86-64 guide")
[Guide](<ASM-x86_64.md> 'x86-64 guide')
[case](ASM-x86_64.md#Direct-ELF-Output)
[dup](#foo-1) [dup](#foo-1-1) [dup](#foo-2)
[fenced](#fake) [real](#real)

~~~markdown
```
# Fake
[inside](NOPE.md)
```
~~~

# Real

```
~~~
# Fake2
```
''',
    'docs/ASM-x86_64.md': '''# x86-64

## Direct ELF output

**Copy relocations** (issue …).
''',
    'schema/s.json': '{"description": "see docs/ASM.md, \\"Guide\\" and \\"Missing\\""}\n',
    'X.lean': '''-- docs/ASM-x86_64.md, "Direct ELF output",
-- "Missing", and *Copy relocations*
/-- `docs/ASM.md` ("Foo" and
"Absent"); `docs/ASM.md`, "Real" -/
''',
    'PLAN.md': 'See `docs/ASM.md`, "Gone".\n',
}
SELF_TEST_EXPECT = {
    'docs/ASM.md:11: link to docs/ASM-x86_64.md: no such file',
    'docs/ASM.md:15: link to ASM-x86_64.md#Direct-ELF-Output: no such anchor',
    'docs/ASM.md:16: link to docs/ASM.md#foo-2: no such anchor',
    'docs/ASM.md:17: link to docs/ASM.md#fake: no such anchor',
    'schema/s.json:1: docs/ASM.md, "Missing": no such heading or titled paragraph',
    'X.lean:2: docs/ASM-x86_64.md, "Missing": no such heading or titled paragraph',
    'X.lean:4: docs/ASM.md, "Absent": no such heading or titled paragraph',
}
SELF_TEST_HUMAN = {'PLAN.md:1: docs/ASM.md, "Gone": no such heading or titled paragraph'}


def self_test():
    ok = True
    tmp = tempfile.mkdtemp(prefix='check-doc-refs.')
    try:
        for rel, text in SELF_TEST.items():
            os.makedirs(os.path.join(tmp, os.path.dirname(rel)), exist_ok=True)
            with open(os.path.join(tmp, rel), 'w', encoding='utf-8') as f:
                f.write(text)
        subprocess.run(['git', 'init', '-q', tmp], check=True)
        subprocess.run(['git', 'add', '-A'], cwd=tmp, check=True)
        c = check(tmp, quiet=True)
        for got, want, what in [(set(c.enforced), SELF_TEST_EXPECT, 'enforced'),
                                (set(c.human), SELF_TEST_HUMAN, 'human-owned')]:
            for x in sorted(want - got):
                print(f'check-doc-refs self-test: {what}: missed: {x}')
                ok = False
            for x in sorted(got - want):
                print(f'check-doc-refs self-test: {what}: unexpected: {x}')
                ok = False
        # An unreadable tracked file is an I/O error (exit 2), not skipped.
        if hasattr(os, 'geteuid') and os.geteuid() != 0:
            p = os.path.join(tmp, 'X.lean')
            os.chmod(p, 0)
            r = subprocess.run([sys.executable, os.path.abspath(__file__), '--root', tmp],
                               capture_output=True, text=True)
            os.chmod(p, 0o644)
            if r.returncode != 2:
                print(f'check-doc-refs self-test: unreadable file: exit {r.returncode}, '
                      f'expected 2')
                ok = False
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    print('check-doc-refs self-test: ' + ('ok' if ok else 'FAILED'))
    return ok


def main(argv):
    args = argv[1:]
    root = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))
    verbose = False
    while args:
        a = args.pop(0)
        if a == '--verbose':
            verbose = True
        elif a == '--self-test':
            return 0 if self_test() else 1
        elif a == '--root' and args:
            root = os.path.abspath(args.pop(0))
        else:
            print(__doc__)
            return 2
    return 1 if check(root, verbose).enforced else 0


if __name__ == '__main__':
    try:
        sys.exit(main(sys.argv))
    except (OSError, subprocess.CalledProcessError) as e:
        print(f'check-doc-refs: {e}')
        sys.exit(2)
