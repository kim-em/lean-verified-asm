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
   relative to the referring file, then the repository root, then docs/, among the tracked
   files (an untracked file is not in the commit its readers see). Each name must be a
   heading of that file (any level, outside fenced code), or a bold run-in title opening a
   paragraph or list item there (`**Copy relocations** (issue …`, `**Floating point.** …`),
   which the documents also cite. Names are compared ignoring case, backticks, emphasis and
   runs of white space.
2. **Markdown links** `[text](FILE.md)`, `[text](FILE.md#anchor)` and `[text](#anchor)`, with
   or without a title (`[text](FILE.md "title")`, whose title is not a citation), also wrapped
   across lines, and reference definitions `[label]: FILE.md#anchor` that a `[text][label]`,
   `[label][]` or `[label]` uses, in Markdown files outside fenced code and code spans: the
   file is resolved relative to the linking file only, as GitHub does, among the tracked
   files, and the anchor must be exactly one of the IDs GitHub generates from the rendered
   text of the file's headings (duplicates numbered `-1`, `-2`, … as GitHub numbers them).

PLAN.md is human-owned: broken references in it are listed, for the human, but do not fail
the check. Every other broken reference does. Exit status: 0 if every enforced reference
resolves, 1 otherwise, 2 on a usage or I/O error (a tracked file that is missing from the
working tree or cannot be read; symbolic links and submodules are skipped, and so are files
that are not UTF-8 text and this script, whose self-test cases are broken on purpose).
`--self-test` runs the checker on generated repositories and checks its verdicts.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

HUMAN_OWNED = {'PLAN.md'}

# A Markdown file name, optionally with a directory, optionally in backticks.
FILE_RE = r'`?((?:[A-Za-z0-9_.-]+/)*[A-Za-z0-9_-]+\.md)`?'
# White space, possibly across up to three lines and their comment prefixes. Each character
# has one way to match (no nested repetition of the same characters), so that a file name
# followed by white space but no citation fails quickly.
GAP_RE = r'[ \t]*(?:\n[ \t]*(?:(?:--|#|//|\*(?=[ \t\n]))[ \t]*)?){0,3}'
# One cited name: "…", “…” or *…* (a single star, not bold). Names may wrap.
NAME_RE = r'(?:"([^"\n]{1,120}(?:\n[^"\n]{0,120}){0,2})"' \
          r'|“([^”\n]{1,120}(?:\n[^”\n]{0,120}){0,2})”' \
          r'|(?<!\*)\*(?![\s*])([^*\n]{1,120}(?:\n[^*\n]{0,120}){0,1})(?<![\s*])\*(?!\*))'
REF_RE = re.compile(r'(?<![A-Za-z0-9_/.-])' + FILE_RE + r'\)?(?:[ \t]*,)?' + GAP_RE +
                    r'\(?(?:section[ \t]+)?(?=["“*])')
NAME_AT = re.compile(NAME_RE)
SEP_AT = re.compile(GAP_RE + r'(?:,' + GAP_RE + r'(?:and|or)\b|,|and\b|or\b)' + GAP_RE)
# An inline link: `](destination` then an optional title, then `)`; the destination and the
# title may each start on a new line, as in a wrapped paragraph.
LINK_RE = re.compile(r'\]\([ \t]*\n?[ \t]*(?:<([^<>\n]*)>|([^\s()<>]*))'
                     r'((?:[ \t]*\n[ \t]*|[ \t]+)(?:"[^"]*"|\'[^\']*\'|\([^()]*\)))?'
                     r'[ \t]*\n?[ \t]*\)')
# A link reference definition `[label]: destination "title"`, alone on its line(s).
REFDEF_RE = re.compile(r'^ {0,3}\[([^\[\]\n]+)\]:[ \t]*\n?[ \t]*(?:<([^<>\n]*)>|(\S+))'
                       r'((?:[ \t]*\n[ \t]*|[ \t]+)(?:"[^"]*"|\'[^\']*\'|\([^()]*\)))?[ \t]*$',
                       re.M)
# The destinations that name a Markdown file of the repository, with an optional anchor.
DEST_RE = re.compile(r'((?:[A-Za-z0-9_.-]+/)*[A-Za-z0-9_-]+\.md)?(?:#(.*))?')
FENCE_RE = re.compile(r'^ {0,3}(`{3,}|~{3,})(.*)$')


def norm(s):
    """A cited or defined name, for comparison."""
    s = re.sub(r'\n[ \t]*(?:--|#|//|\*(?=\s))?[ \t]*', ' ', s)
    s = s.replace('`', '').replace('*', '')
    s = re.sub(r'\s+', ' ', s).strip()
    return s.rstrip('.:').strip().lower()


def rendered(heading):
    """The text of a heading's Markdown source as rendered: code spans verbatim, and outside
    them links and images reduced to their text, HTML tags, emphasis markers and backslash
    escapes removed."""
    out = []
    for k, part in enumerate(re.split(r'(`+[^`]*?`+)', heading)):
        if k % 2:
            out.append(part.strip('`'))
            continue
        part = re.sub(r'!?\[([^\[\]]*)\](?:\([^()]*\)|\[[^\[\]]*\])', r'\1', part)
        part = re.sub(r'<[^<>]+>', '', part)
        part = re.sub(r'\\([!-/:-@\[-`{-~])', '\0\\1', part)
        part = re.sub(r'(?<!\0)\*+', '', part)
        part = re.sub(r'(?<![\w\0])_+|(?<!\0)_+(?!\w)', '', part)
        out.append(part.replace('\0', '').replace('&amp;', '&'))
    return ''.join(out)


def slug(heading):
    """GitHub's anchor for a heading, before duplicate numbering: the rendered text, lower
    case, punctuation other than `-` and `_` removed, spaces to `-`."""
    s = rendered(heading).strip().lower()
    s = re.sub(r'[^\w\- ]', '', s)
    return s.replace(' ', '-')


def mask_code_spans(text):
    """`text` with each inline code span (a run of backticks to the next run of the same
    length, within a paragraph) replaced by spaces, keeping line breaks."""
    out, i = [], 0
    for m in re.finditer(r'`+', text):
        if m.start() < i:
            continue
        n = len(m.group(0))
        close = re.compile(r'(?<!`)`{%d}(?!`)' % n).search(text, m.end())
        if close is None or re.search(r'\n[ \t]*\n', text[m.end():close.start()]):
            continue
        out.append(text[i:m.start()])
        out.append(re.sub(r'[^\n]', ' ', text[m.start():close.end()]))
        i = close.end()
    out.append(text[i:])
    return ''.join(out)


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
        self.tracked = set()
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
                names.add(norm(rendered(m.group(1))))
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
            c = os.path.normpath(c)
            if c in self.tracked:  # a file of the commit, not one only in this working tree
                return os.path.join(self.root, c)
        return None

    def report(self, rel, where, msg):
        (self.human if rel in HUMAN_OWNED else self.enforced).append(f'{where}: {msg}')

    def scan(self, rel, text):
        md = rel.endswith('.md')
        lines = unfenced(text) if md else None
        if md:
            # Mask fenced code, and link titles (a title is not a citation).
            live_text = '\n'.join(line if live else ' ' * len(line) for _, line, live in lines)
            nocode = mask_code_spans(live_text)
            body = list(live_text)
            titles = [(m.start(3), m.end(3)) for m in LINK_RE.finditer(nocode) if m.group(3)]
            titles += [(m.start(4), m.end(4)) for m in REFDEF_RE.finditer(nocode) if m.group(4)]
            for a, b in titles:
                for k in range(a, b):
                    if body[k] != '\n':
                        body[k] = ' '
            body = ''.join(body)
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
        # Links, outside fenced code and code spans: inline ones, and the reference
        # definitions some `[text][label]`, `[label][]` or `[label]` uses.
        dests = [(m.start(), m.group(1) if m.group(1) is not None else m.group(2))
                 for m in LINK_RE.finditer(nocode)]
        lab = lambda x: re.sub(r'\s+', ' ', x).strip().casefold()
        defs = list(REFDEF_RE.finditer(nocode))
        spans = [(d.start(), d.end()) for d in defs]
        used = {lab(u.group(1) or u.group(2)) for u in
                re.finditer(r'\]\[([^\[\]]+)\]|\[([^\[\]]+)\](?!\()', nocode)
                if not any(a <= u.start() < b for a, b in spans)}
        dests += [(d.start(), d.group(2) if d.group(2) is not None else d.group(3))
                  for d in defs if lab(d.group(1)) in used]
        for at, dest in sorted(dests):
            fm = DEST_RE.fullmatch(dest)
            if not dest or not fm:
                continue
            fname, anchor = fm.group(1), fm.group(2)
            where = f'{rel}:{nocode.count(chr(10), 0, at) + 1}'
            self.checked.append(f'{where}: link {dest}')
            tgt = os.path.join(self.root, rel) if not fname else \
                self.resolve(rel, fname, False)
            if tgt is None:
                self.report(rel, where, f'link to {fname}: no such file')
            elif anchor is not None and anchor not in self.targets(tgt)[1]:
                self.report(rel, where, f'link to {fname or rel}#{anchor}: no such anchor')

    def run(self):
        out = subprocess.run(['git', 'ls-files', '-s', '-z'], cwd=self.root, check=True,
                             capture_output=True).stdout.decode()
        entries = []
        for e in out.split('\0'):
            if e:
                mode, _, _, rel = re.match(r'(\d+) (\S+) (\d+)\t(.*)', e, re.S).groups()
                if os.path.normpath(rel) not in self.tracked:  # once, not per merge stage
                    self.tracked.add(os.path.normpath(rel))
                    entries.append((mode, rel))
        n = 0
        for mode, rel in entries:
            # Symbolic links and submodules are not documents; every other entry is a regular
            # file, and one missing from the working tree is an I/O error, as is any unreadable.
            if mode in ('120000', '160000'):
                continue
            p = os.path.join(self.root, rel)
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

## [Linked](ASM-x86_64.md) heading

## snake_case and _emphasis_

[ok](#linked-heading) [raw](#linkedasm-x86_64md-heading) [ok](#snake_case-and-emphasis)
[wrapped](
NOPE.md) and `[code](NOPE2.md)` and ``a ` [code](NOPE3.md)``
[good][g], [bad][b] and [shortcut], titled [t][], not [unused]: or [x](
ASM-x86_64.md
'a title, docs/ASM.md, "Absent"')

[g]: ASM-x86_64.md#direct-elf-output
[b]: ASM-x86_64.md#nope
[shortcut]: <NOPE4.md>
[t]: ASM-x86_64.md
  "title"
[never]: NOPE5.md
[draft](Draft.md)

See docs/ASM-x86_64.md

```lean
theorem t : True := by
  trivial
  -- a comment
  -- another

  -- more
  -- more
  -- more
  -- more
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
    'Y.lean': 'See docs/ASM.md' + '\n  --   ' * 20 + '\n',
}
# Not tracked: a link to it is broken for readers of the commit.
SELF_TEST_UNTRACKED = {'docs/Draft.md': '# Draft\n'}
SELF_TEST_EXPECT = {
    'docs/ASM.md:11: link to docs/ASM-x86_64.md: no such file',
    'docs/ASM.md:15: link to ASM-x86_64.md#Direct-ELF-Output: no such anchor',
    'docs/ASM.md:16: link to docs/ASM.md#foo-2: no such anchor',
    'docs/ASM.md:17: link to docs/ASM.md#fake: no such anchor',
    'schema/s.json:1: docs/ASM.md, "Missing": no such heading or titled paragraph',
    'X.lean:2: docs/ASM-x86_64.md, "Missing": no such heading or titled paragraph',
    'X.lean:4: docs/ASM.md, "Absent": no such heading or titled paragraph',
    'docs/ASM.md:37: link to docs/ASM.md#linkedasm-x86_64md-heading: no such anchor',
    'docs/ASM.md:38: link to NOPE.md: no such file',
    'docs/ASM.md:45: link to ASM-x86_64.md#nope: no such anchor',
    'docs/ASM.md:46: link to NOPE4.md: no such file',
    'docs/ASM.md:50: link to Draft.md: no such file',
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
        for rel, text in SELF_TEST_UNTRACKED.items():
            with open(os.path.join(tmp, rel), 'w', encoding='utf-8') as f:
                f.write(text)
        t0 = time.monotonic()
        c = check(tmp, quiet=True)
        # A file name followed by white space and no citation must not backtrack.
        if time.monotonic() - t0 > 2:
            print(f'check-doc-refs self-test: slow: {time.monotonic() - t0:.1f}s')
            ok = False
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
        # So is a tracked file missing from the working tree.
        os.remove(os.path.join(tmp, 'Y.lean'))
        r = subprocess.run([sys.executable, os.path.abspath(__file__), '--root', tmp],
                           capture_output=True, text=True)
        if r.returncode != 2:
            print(f'check-doc-refs self-test: missing tracked file: exit {r.returncode}, '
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
