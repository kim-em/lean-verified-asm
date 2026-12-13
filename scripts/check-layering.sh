#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Layering check of the architecture-neutral core (PLAN.md, milestone 13):
# * no module of `VerifiedAsm` imports, directly or through other modules, a module of `X86Asm`
#   or `AArch64Asm`, Kraken's architecture instances (`Kraken.X64…`, `Kraken.AArch64…`,
#   `KrakenAArch64…`) or the root module `Kraken` (which re-exports X64);
# * `X86Asm` and `AArch64Asm` don't import each other (directly or through other modules);
# * no declaration under `X86Asm/` or `AArch64Asm/` is in namespace `VerifiedAsm`.
# The import closure is computed from the `import` lines of this repository's sources and of
# the packages under `.lake/packages` (run `lake build` or `lake update` first, so that they
# are there). A module found in neither is reported, so the check cannot pass by not seeing an
# import.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 - <<'PY'
import os, re, subprocess, sys

# Source roots: this repository, then every package's checkout.
roots = ['.']
pk = '.lake/packages'
if os.path.isdir(pk):
    roots += [os.path.join(pk, d) for d in sorted(os.listdir(pk))]

def path_of(mod):
    rel = mod.replace('.', '/') + '.lean'
    for r in roots:
        p = os.path.join(r, rel)
        if os.path.isfile(p):
            return p
    return None

IMPORT = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»]+)')

def imports(path):
    """The modules `path` imports: its `import` lines, before the first other command."""
    out = []
    in_comment = 0
    for line in open(path, encoding='utf-8'):
        s = line.strip()
        # Skip block comments (`/- … -/`, nesting) and line comments before the imports.
        while s:
            if in_comment:
                i, j = s.find('/-'), s.find('-/')
                if j < 0 and i < 0: s = ''; break
                if i >= 0 and (j < 0 or i < j): in_comment += 1; s = s[i + 2:]
                else: in_comment -= 1; s = s[j + 2:].strip()
            elif s.startswith('/-'): in_comment += 1; s = s[2:]
            else: break
        if not s or s.startswith('--'):
            continue
        if s == 'module' or s.startswith('prelude'):
            continue
        m = IMPORT.match(s)
        if not m:
            break
        out.append(m.group(1))
    return out

# Lean core and the standard library are not in any root, and are architecture-neutral.
CORE = ('Init', 'Std', 'Lean', 'Lake')

def core(mod):
    return mod.split('.')[0] in CORE

closure_cache = {}
problems = []

def closure(mod):
    """Every module `mod` imports, directly or not, with one import chain for each."""
    if mod in closure_cache:
        return closure_cache[mod]
    seen = {mod: [mod]}
    stack = [mod]
    while stack:
        m = stack.pop()
        if core(m):
            continue
        p = path_of(m)
        if p is None:
            problems.append(f'{mod}: cannot find the source of {m} (imported through {" -> ".join(seen[m])})')
            continue
        for n in imports(p):
            if n not in seen:
                seen[n] = seen[m] + [n]
                stack.append(n)
    closure_cache[mod] = seen
    return seen

def modules(root):
    r = subprocess.run(['scripts/lean-modules.sh', root], capture_output=True, text=True,
                       check=True)
    return [m for m in r.stdout.split() if m]

def forbidden_in_core(m):
    top = m.split('.')[0]
    return (top in ('X86Asm', 'AArch64Asm', 'KrakenAArch64') or m == 'Kraken' or
            m.startswith('Kraken.X64') or m.startswith('Kraken.AArch64'))

core_mods = modules('VerifiedAsm')
if not core_mods:
    problems.append('no modules under VerifiedAsm/')
def report(m, bad):
    """One problem per module: the shortest chain to a forbidden import, and how many more."""
    if bad:
        bad.sort(key=lambda nc: (len(nc[1]), nc[0]))
        n, chain = bad[0]
        more = f', and {len(bad) - 1} more forbidden modules' if len(bad) > 1 else ''
        problems.append(f'{m} imports {n} ({" -> ".join(chain)}){more}')

for m in core_mods:
    report(m, [(n, c) for n, c in closure(m).items() if forbidden_in_core(n)])

instances = ['X86Asm', 'AArch64Asm']
for a in instances:
    for m in modules(a):
        report(m, [(n, c) for n, c in closure(m).items()
                   if n.split('.')[0] in instances and n.split('.')[0] != a])

# Declarations in namespace `VerifiedAsm` outside the core: a `namespace VerifiedAsm…`, or a
# declaration whose name starts with `VerifiedAsm.` (also through `_root_.`).
DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|partial|unsafe|nonrec)\s+)*'
                  r'(?:def|theorem|lemma|abbrev|instance|structure|inductive|class|opaque|axiom|'
                  r'example|initialize|builtin_initialize|declare_syntax_cat|syntax|macro|elab)\s+'
                  r'(?:_root_\.)?VerifiedAsm\b')
NS = re.compile(r'^\s*namespace\s+(?:_root_\.)?VerifiedAsm\b')
for a in instances:
    if not os.path.isdir(a):
        continue
    for m in modules(a):
        p = m.replace('.', '/') + '.lean'
        for k, line in enumerate(open(p, encoding='utf-8'), 1):
            if NS.match(line) or DECL.match(line):
                problems.append(f'{p}:{k}: a declaration in namespace VerifiedAsm: {line.strip()}')

if problems:
    for q in problems:
        print('check-layering: ' + q)
    print(f'check-layering: {len(problems)} problem(s)')
    sys.exit(1)
print(f'check-layering: {len(core_mods)} core modules, no forbidden imports or declarations')
PY
