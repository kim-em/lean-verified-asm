#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Layering check of the architecture-neutral core (PLAN.md, milestone 13):
# * no module of `VerifiedAsm` imports, directly or through other modules, a module of `X86Asm`
#   or `AArch64Asm`, Kraken's architecture instances (`Kraken.X64…`, `Kraken.AArch64…`,
#   `KrakenAArch64…`), the root module `Kraken` (which re-exports X64), or a module of
#   lean-x86-float (`X86Float…`, x86-64 SSE floating point: the operations' NaN rules, MXCSR,
#   instruction sequences) other than its IEEE 754 encodings and C literal grammar
#   (`X86FLOAT_NEUTRAL` below);
# * `X86Asm` and `AArch64Asm` don't import each other (directly or through other modules);
# * no module of `VerifiedAsm`, `X86Asm` or `AArch64Asm` declares a name in another one's
#   namespace (no `VerifiedAsm.…` declaration in an x86-64 module, no `X86Asm.…` in the core).
# Imports are read with Lean's own header parser, and declarations are the elaborated names of
# the built modules (scripts/Layering.lean), so formatting and comments neither hide nor fake
# a violation. The import closure covers this repository's sources and the packages under
# `.lake/packages`; a module found in neither is reported, so the check cannot pass by not
# seeing an import. Self-tests (generated modules with each kind of violation, and look-alikes in
# comments) run first: the check fails if one is missed or a look-alike is reported.
# Needs the built packages (`lake build`; the script builds `VerifiedAsm` and `X86Asm` itself).
set -euo pipefail
cd "$(dirname "$0")/.."
if ! out=$(lake build VerifiedAsm X86Asm 2>&1); then
  echo "$out" | tail -40; echo "check-layering: the build failed"; exit 1
fi
LEAN_PATH=$(lake env printenv LEAN_PATH) python3 - <<'PY'
import os, subprocess, sys, tempfile

LEAN_PATH = os.environ['LEAN_PATH']

def lean(args, extra_path=None, check=True):
    env = dict(os.environ)
    if extra_path:
        env['LEAN_PATH'] = extra_path + os.pathsep + LEAN_PATH
    r = subprocess.run(['lean'] + args, capture_output=True, text=True, env=env)
    if check and r.returncode != 0:
        sys.exit(f'check-layering: lean {" ".join(args[:3])}… failed:\n{r.stdout}{r.stderr}')
    return r.stdout

def parse_imports(files):
    """Every file's imports, from Lean's header parser; a header that doesn't parse is a problem."""
    out, bad = {}, []
    files = sorted(set(files))
    for k in range(0, len(files), 500):
        for line in lean(['--run', 'scripts/Layering.lean', 'imports'] + files[k:k + 500]).splitlines():
            path, _, mods = line.partition('\t')
            if mods.startswith('!'):
                bad.append(f'{path}: the header does not parse: {mods[1:]}')
                out[path] = []
            else:
                out[path] = mods.split()
    return out, bad

# Lean core and the standard library are not in any root, and are architecture-neutral.
CORE = ('Init', 'Std', 'Lean', 'Lake')
INSTANCES = ['X86Asm', 'AArch64Asm']
# The modules of lean-x86-float with no x86-64 semantics: the binary formats and the decoding of
# encodings to values (no NaN rule, rounding or flag), and the grammar and parser of C floating
# constants (to an unrounded value). Every other `X86Float` module is x86-64 SSE arithmetic.
X86FLOAT_NEUTRAL = {'X86Float.Format', 'X86Float.Spec.Value', 'X86Float.Spec.Bijection',
                    'X86Float.Literal.Grammar', 'X86Float.Literal.Digits',
                    'X86Float.Literal.Parse', 'X86Float.Literal.ParseCorrect'}

def forbidden_in_core(m):
    top = m.split('.')[0]
    return (top in ('X86Asm', 'AArch64Asm', 'KrakenAArch64') or m == 'Kraken' or
            m.startswith('Kraken.X64') or m.startswith('Kraken.AArch64') or
            (top == 'X86Float' and m not in X86FLOAT_NEUTRAL))

def check_imports(roots, mods_of):
    """Problems with the imports of the modules `mods_of(lib)`, sources under `roots`."""
    problems = []
    def path_of(mod):
        rel = mod.replace('.', '/') + '.lean'
        for r in roots:
            p = os.path.join(r, rel)
            if os.path.isfile(p):
                return p
        return None
    files = []
    for r in roots:
        for d, sub, fs in os.walk(r):
            sub[:] = [s for s in sub if not s.startswith('.')]
            files += [os.path.join(d, f) for f in fs if f.endswith('.lean')]
    imports, bad = parse_imports(files)
    problems += bad
    cache = {}
    def closure(mod):
        """Every module `mod` imports, directly or not, with one import chain for each."""
        if mod in cache:
            return cache[mod]
        seen = {mod: [mod]}
        stack = [mod]
        while stack:
            m = stack.pop()
            if m.split('.')[0] in CORE:
                continue
            p = path_of(m)
            if p is None:
                problems.append(f'{mod}: cannot find the source of {m} (imported through {" -> ".join(seen[m])})')
                continue
            if p not in imports:
                problems.append(f'{mod}: no header read for {p}')
                continue
            for n in imports[p]:
                if n not in seen:
                    seen[n] = seen[m] + [n]
                    stack.append(n)
        cache[mod] = seen
        return seen
    def report(m, bad):
        """One problem per module: the shortest chain to a forbidden import, and how many more."""
        if bad:
            bad.sort(key=lambda nc: (len(nc[1]), nc[0]))
            n, chain = bad[0]
            more = f', and {len(bad) - 1} more forbidden modules' if len(bad) > 1 else ''
            problems.append(f'{m} imports {n} ({" -> ".join(chain)}){more}')
    core_mods = mods_of('VerifiedAsm')
    if not core_mods:
        problems.append('no modules under VerifiedAsm/')
    for m in core_mods:
        report(m, [(n, c) for n, c in closure(m).items() if forbidden_in_core(n)])
    for a in INSTANCES:
        for m in mods_of(a):
            report(m, [(n, c) for n, c in closure(m).items()
                       if n.split('.')[0] in INSTANCES and n.split('.')[0] != a])
    return problems, len(core_mods)

def check_decls(mods, extra_path=None):
    """`(module, name)` of every declaration outside its owner's namespace (Layering.lean)."""
    out = lean(['--run', 'scripts/Layering.lean', 'decls'] +
               (['--path', extra_path] if extra_path else []) + mods, extra_path)
    return [tuple(l.split('\t', 1)) for l in out.splitlines() if l]

def git_modules(lib):
    r = subprocess.run(['scripts/lean-modules.sh', lib], capture_output=True, text=True, check=True)
    return [m for m in r.stdout.split() if m]

# ---- Self-tests ------------------------------------------------------------------------------
failures = []
def expect(what, got, want):
    if sorted(set(got)) != sorted(want) or len(set(want)) != len(want):
        failures.append(f'self-test, {what}: reported {sorted(got)}, expected {sorted(want)}')

# Imports: each `Bad*` core module reaches `X86Asm.B` or an x86-64 float module in a way a
# line-based scan misses; `Ok` has look-alikes in comments and an allowed float module.
IMPORT_CASES = {
    'VerifiedAsm/BadModuleComment.lean': 'module -- a comment\nimport X86Asm.B\n',
    'VerifiedAsm/BadModuleBlock.lean': 'module /- a comment -/ import X86Asm.B\n',
    'VerifiedAsm/BadTwoPerLine.lean': 'import VerifiedAsm.Ok import X86Asm.B\n',
    'VerifiedAsm/BadThreePerLine.lean': 'module\npublic import VerifiedAsm.Ok public meta import X86Asm.B import all X86Asm.B\n',
    'VerifiedAsm/BadModifiers.lean': 'module\n\npublic meta import X86Asm.B\n',
    'VerifiedAsm/BadAll.lean': 'module\nimport all X86Asm.B\n',
    'VerifiedAsm/BadQuoted.lean': '/- a /- nested -/ comment -/ module\n/- a comment -/\nimport «X86Asm».«B»\n',
    'VerifiedAsm/BadFloat.lean': 'import X86Float.APIEnv\n',
    'VerifiedAsm/BadKraken.lean': 'import Kraken\n',
    'VerifiedAsm/BadIndirect.lean': 'import VerifiedAsm.BadModuleComment\n',
    'VerifiedAsm/Ok.lean': ('-- import X86Asm.B\n/- import X86Asm.B\n-/ module /- import X86Asm.B -/\n'
                            'public import X86Float.Format -- import X86Asm.B\n'
                            'def x := 1 -- import X86Asm.B\n'),
    'X86Asm/B.lean': 'def b := 1\n',
    'X86Asm/BadA64.lean': 'module\npublic import X86Asm.B public import AArch64Asm.C\n',
    'AArch64Asm/C.lean': 'def c := 1\n',
    'X86Float/APIEnv.lean': 'def f := 1\n',
    'X86Float/Format.lean': 'def f := 1\n',
    'Kraken.lean': 'def k := 1\n',
}
with tempfile.TemporaryDirectory(prefix='check-layering-') as t:
    for f, src in IMPORT_CASES.items():
        os.makedirs(os.path.join(t, os.path.dirname(f)), exist_ok=True)
        open(os.path.join(t, f), 'w', encoding='utf-8').write(src)
    def fs_modules(lib):
        return sorted(f[:-5].replace('/', '.') for f in IMPORT_CASES if f.startswith(lib + '/'))
    probs, _ = check_imports([t], fs_modules)
    expect('imports', [p.split(' ')[0] for p in probs],
           [f[:-5].replace('/', '.') for f in IMPORT_CASES if '/Bad' in f])

# Declarations: each `Bad*` module declares a name in another library's namespace, without the
# text `namespace VerifiedAsm` or `def VerifiedAsm.` on one line; `Comment` has look-alikes in
# comments and strings only; `Use` makes Lean realize equation lemmas of `VerifiedAsm.f`
# (from `Def`) in an x86-64 module, which are not its declarations.
DECL_CASES = [
    ('VerifiedAsm/LayeringSelfTest/Def.lean',
     'def VerifiedAsm.f : Nat → Nat\n  | 0 => 1\n  | n + 1 => n\n'),
    ('X86Asm/LayeringSelfTest/BadQuoted.lean',
     'namespace «VerifiedAsm»\ndef quoted := 1\nend «VerifiedAsm»\n'),
    ('X86Asm/LayeringSelfTest/BadRoot.lean',
     'namespace X86Asm\ntheorem\n  _root_.VerifiedAsm.root : True := trivial\nend X86Asm\n'),
    ('X86Asm/LayeringSelfTest/BadPrivate.lean', 'private def VerifiedAsm.priv := 1\n'),
    ('X86Asm/LayeringSelfTest/BadStructure.lean',
     'structure «VerifiedAsm».S where\n  x : Nat\n'),
    ('VerifiedAsm/LayeringSelfTest/BadReverse.lean', 'def X86Asm.rev := 1\n'),
    ('X86Asm/LayeringSelfTest/Comment.lean',
     '/- namespace VerifiedAsm\ndef VerifiedAsm.x := 1 -/\n-- namespace VerifiedAsm\n'
     'namespace X86Asm\n/-- See `namespace VerifiedAsm`. -/\ndef ok := "namespace VerifiedAsm"\n'
     'end X86Asm\n'),
    ('X86Asm/LayeringSelfTest/Use.lean',
     'import VerifiedAsm.LayeringSelfTest.Def\n'
     'theorem X86Asm.useF : VerifiedAsm.f 0 = 1 ∧ VerifiedAsm.f 3 = 2 := by\n'
     '  simp [VerifiedAsm.f]\n'
     'theorem X86Asm.useF\' (n : Nat) : VerifiedAsm.f (n + 1) = n := by\n'
     '  unfold VerifiedAsm.f; rfl\n'),
]
with tempfile.TemporaryDirectory(prefix='check-layering-') as t:
    mods = []
    for f, src in DECL_CASES:
        p = os.path.join(t, f)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'w', encoding='utf-8').write(src)
        lean(['-R', t, '-o', p[:-5] + '.olean', '-i', p[:-5] + '.ilean', p], t)
        mods.append(f[:-5].replace('/', '.'))
    got = check_decls(mods, t)
    expect('declarations', set(m for m, _ in got),
           [f[:-5].replace('/', '.') for f, _ in DECL_CASES if '/Bad' in f])

if failures:
    for q in failures:
        print('check-layering: ' + q)
    sys.exit(1)

# ---- The check -------------------------------------------------------------------------------
roots = ['.']
pk = '.lake/packages'
if os.path.isdir(pk):
    roots += [os.path.join(pk, d) for d in sorted(os.listdir(pk))]
problems, ncore = check_imports(roots, git_modules)
libs = ['VerifiedAsm'] + [a for a in INSTANCES if os.path.isdir(a)]
for m, n in check_decls([m for lib in libs for m in git_modules(lib)]):
    problems.append(f'{m}: declares {n}, in the namespace of another library')

if problems:
    for q in problems:
        print('check-layering: ' + q)
    print(f'check-layering: {len(problems)} problem(s)')
    sys.exit(1)
print(f'check-layering: self-tests passed; {ncore} core modules, no forbidden imports or '
      'declarations')
PY
