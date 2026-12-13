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
# The modules of each library are its tracked or untracked (not ignored) `.lean` files, the root
# file `Lib.lean` included, and the same list is used for every rule. The script builds them and
# reads the built modules (scripts/Layering.lean): the import graph is the one recorded in the
# `.olean` headers, and declarations are the elaborated names, so neither the formatting of a
# source file nor comments, file names or source directories can hide or fake a violation, and
# files no checked module imports play no part. Self-tests (a generated repository with each
# kind of violation, and look-alikes that must pass) run first: the check fails if one is missed
# or a look-alike is reported.
set -euo pipefail
cd "$(dirname "$0")/.."
LEAN_PATH=$(lake env printenv LEAN_PATH) python3 - <<'PY'
import os, subprocess, sys, tempfile

LEAN_PATH = os.environ['LEAN_PATH']
LAYERING = os.path.abspath('scripts/Layering.lean')
OWNERS = ['VerifiedAsm', 'X86Asm', 'AArch64Asm']
INSTANCES = ['X86Asm', 'AArch64Asm']
# The modules of lean-x86-float with no x86-64 semantics: the binary formats and the decoding of
# encodings to values (no NaN rule, rounding or flag), and the grammar and parser of C floating
# constants (to an unrounded value). Every other `X86Float` module is x86-64 SSE arithmetic.
X86FLOAT_NEUTRAL = {'X86Float.Format', 'X86Float.Spec.Value', 'X86Float.Spec.Bijection',
                    'X86Float.Literal.Grammar', 'X86Float.Literal.Digits',
                    'X86Float.Literal.Parse', 'X86Float.Literal.ParseCorrect'}

def run(cmd, lean_path, cwd='.'):
    # `lean` runs in this repository, so that elan picks its toolchain (`lean-toolchain`).
    env = dict(os.environ, LEAN_PATH=lean_path)
    r = subprocess.run(cmd, capture_output=True, text=True, env=env, cwd=cwd)
    if r.returncode != 0:
        sys.exit(f'check-layering: {" ".join(cmd[:4])}… failed:\n{r.stdout[-4000:]}{r.stderr[-4000:]}')
    return r.stdout

def library_files(base, lib):
    """The library's source files (relative paths): `lib.lean` and `lib/**.lean`, tracked or
    untracked but not ignored (as scripts/lean-modules.sh lists them)."""
    out = run(['git', 'ls-files', '--cached', '--others', '--exclude-standard', '--',
               f'{lib}.lean', f'{lib}/*.lean'], LEAN_PATH, cwd=base)
    return sorted(set(f for f in out.splitlines() if f and os.path.isfile(os.path.join(base, f))))

def module_of(f):
    return f[:-len('.lean')].replace('/', '.')

def forbidden_in_core(m):
    top = m.split('.')[0]
    return (top in ('X86Asm', 'AArch64Asm', 'KrakenAArch64') or m == 'Kraken' or
            m.startswith('Kraken.X64') or m.startswith('Kraken.AArch64') or
            (top == 'X86Float' and m not in X86FLOAT_NEUTRAL))

def check(base, lean_path, extra_path=None):
    """The problems of the libraries under `base` (built; `extra_path` first on the search path):
    a list of (module, problem)."""
    files = {lib: library_files(base, lib) for lib in OWNERS}
    allfiles = [f for lib in OWNERS for f in files[lib]]
    problems = []
    if not files['VerifiedAsm']:
        problems.append(('VerifiedAsm', 'no modules'))
    out = run(['lean', '--run', LAYERING, 'scan'] + (['--path', extra_path] if extra_path else [])
              + allfiles, lean_path)
    graph = {}
    for line in out.splitlines():
        kind, m, rest = (line.split('\t') + [''])[:3]
        if kind == 'import':
            graph[m] = rest.split()
        elif kind == 'decl':
            problems.append((m, f'declares {rest}, in the namespace of another library'))
    def closure(mod):
        """Every module `mod` imports, directly or not, with one import chain for each."""
        seen = {mod: [mod]}
        stack = [mod]
        while stack:
            m = stack.pop()
            for n in graph.get(m, []):
                if n not in seen:
                    seen[n] = seen[m] + [n]
                    stack.append(n)
        return seen
    def report(m, bad):
        """One problem per module: the shortest chain to a forbidden import, and how many more."""
        if bad:
            bad.sort(key=lambda nc: (len(nc[1]), nc[0]))
            n, chain = bad[0]
            more = f', and {len(bad) - 1} more forbidden modules' if len(bad) > 1 else ''
            problems.append((m, f'imports {n} ({" -> ".join(chain)}){more}'))
    for lib in OWNERS:
        for f in files[lib]:
            m = module_of(f)
            if m not in graph:
                problems.append((m, 'not in the built import graph'))
                continue
            c = closure(m)
            if lib == 'VerifiedAsm':
                report(m, [(n, ch) for n, ch in c.items() if forbidden_in_core(n)])
            else:
                report(m, [(n, ch) for n, ch in c.items()
                           if n.split('.')[0] in INSTANCES and n.split('.')[0] != lib])
    return problems, len(files['VerifiedAsm'])

# ---- Self-tests ------------------------------------------------------------------------------
# A generated repository, compiled module by module in this order (`lean -o`); `BAD_IMPORT` and
# `BAD_DECL` are the modules that must be reported, for an import or a declaration, and no other
# module may be.
CASES = [
    # Stubs for the forbidden and allowed targets.
    ('X86Asm/B.lean', 'module\npublic def b := 1\n'),
    ('AArch64Asm.lean',  # a library with only its root file
     'module\npublic def AArch64Asm.c := 1\npublic def VerifiedAsm.a64 := 1\n'),
    ('X86Float/APIEnv.lean', 'module\npublic def X86Float.apiEnv := 1\n'),
    ('X86Float/Format.lean', 'module\npublic def X86Float.format := 1\n'),
    ('Kraken.lean', 'module\npublic def k := 1\n'),
    ('Shared/has-dash.lean', 'module\npublic import X86Asm.B\n'),
    ('Shared/ok-dash.lean', 'module\npublic def d := 1\n'),
    # Imports.
    ('VerifiedAsm/Ok.lean',
     '-- import X86Asm.B\n/- import X86Asm.B\n-/ module /- import X86Asm.B -/\n'
     'public import X86Float.Format -- import X86Asm.B\npublic import Shared.«ok-dash»\n'
     'public def x := 1 -- import X86Asm.B\n'),
    ('VerifiedAsm/BadModuleComment.lean', 'module -- a comment\nimport X86Asm.B\n'),
    ('VerifiedAsm/BadModuleBlock.lean', 'module /- a comment -/ import X86Asm.B\n'),
    ('VerifiedAsm/BadTwoPerLine.lean', 'import VerifiedAsm.Ok import X86Asm.B\n'),
    ('VerifiedAsm/BadThreePerLine.lean',
     'module\npublic import VerifiedAsm.Ok public meta import X86Asm.B import all X86Asm.B\n'),
    ('VerifiedAsm/BadAll.lean', 'module\nimport all X86Asm.B\n'),
    ('VerifiedAsm/BadQuoted.lean',
     '/- a /- nested -/ comment -/ module\n/- a comment -/\nimport «X86Asm».«B»\n'),
    ('VerifiedAsm/BadDash.lean', 'module\nimport Shared.«has-dash»\n'),
    ('VerifiedAsm/BadFloat.lean', 'import X86Float.APIEnv\n'),
    ('VerifiedAsm/BadKraken.lean', 'import Kraken\n'),
    ('VerifiedAsm/BadIndirect.lean', 'import VerifiedAsm.BadModuleComment\n'),
    ('X86Asm/BadA64.lean', 'module\npublic import X86Asm.B public import AArch64Asm\n'),
    # Declarations.
    ('VerifiedAsm/LayeringSelfTest/Def.lean',
     'def VerifiedAsm.f : Nat → Nat\n  | 0 => 1\n  | n + 1 => n\ndef VerifiedAsm.fixture := 0\n'),
    ('X86Asm/LayeringSelfTest/BadQuoted.lean',
     'namespace «VerifiedAsm»\ndef quoted := 1\nend «VerifiedAsm»\n'),
    ('X86Asm/LayeringSelfTest/BadRoot.lean',
     'namespace X86Asm\ntheorem\n  _root_.VerifiedAsm.root : True := trivial\nend X86Asm\n'),
    ('X86Asm/LayeringSelfTest/BadPrivate.lean', 'private def VerifiedAsm.priv := 1\n'),
    ('X86Asm/LayeringSelfTest/BadStructure.lean', 'structure «VerifiedAsm».S where\n  x : Nat\n'),
    ('X86Asm/LayeringSelfTest/BadAddDecl.lean',
     'import VerifiedAsm.LayeringSelfTest.Def\nimport Lean\nopen Lean Elab Command in\n'
     'run_cmd liftCoreM do\n  let n := `VerifiedAsm.fixture.x86Extension\n'
     '  addDecl (.defnDecl (mkDefinitionValEx n [] (mkConst ``Nat) (mkNatLit 0) .abbrev .safe []))\n'),
    ('VerifiedAsm/LayeringSelfTest/BadReverse.lean', 'def X86Asm.rev := 1\n'),
    ('X86Asm/LayeringSelfTest/Comment.lean',
     '/- namespace VerifiedAsm\ndef VerifiedAsm.x := 1 -/\n-- namespace VerifiedAsm\n'
     'namespace X86Asm\n/-- See `namespace VerifiedAsm`. -/\ndef ok := "namespace VerifiedAsm"\n'
     'end X86Asm\n'),
    # Lean realizes equation lemmas of `VerifiedAsm.f` here: not this module's declarations.
    ('X86Asm/LayeringSelfTest/Use.lean',
     'import VerifiedAsm.LayeringSelfTest.Def\n'
     'theorem X86Asm.useF : VerifiedAsm.f 0 = 1 ∧ VerifiedAsm.f 3 = 2 := by\n'
     '  simp [VerifiedAsm.f]\n'
     'theorem X86Asm.useF\' (n : Nat) : VerifiedAsm.f (n + 1) = n := by\n'
     '  unfold VerifiedAsm.f; rfl\n'),
]
BAD_IMPORT = ['VerifiedAsm.BadModuleComment', 'VerifiedAsm.BadModuleBlock',
              'VerifiedAsm.BadTwoPerLine', 'VerifiedAsm.BadThreePerLine', 'VerifiedAsm.BadAll',
              'VerifiedAsm.BadQuoted', 'VerifiedAsm.BadDash', 'VerifiedAsm.BadFloat',
              'VerifiedAsm.BadKraken', 'VerifiedAsm.BadIndirect', 'X86Asm.BadA64']
BAD_DECL = ['AArch64Asm', 'X86Asm.LayeringSelfTest.BadQuoted', 'X86Asm.LayeringSelfTest.BadRoot',
            'X86Asm.LayeringSelfTest.BadPrivate', 'X86Asm.LayeringSelfTest.BadStructure',
            'X86Asm.LayeringSelfTest.BadAddDecl', 'VerifiedAsm.LayeringSelfTest.BadReverse']
failures = []
with tempfile.TemporaryDirectory(prefix='check-layering-') as t:
    run(['git', 'init', '-q', t], LEAN_PATH)
    for f, src in CASES:
        p = os.path.join(t, f)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'w', encoding='utf-8').write(src)
        # Only the generated modules and Lean's own on the search path.
        run(['lean', '-R', t, '-o', p[:-len('.lean')] + '.olean', p], t)
    probs, _ = check(t, t, t)
    got_imp = sorted(set(m for m, q in probs if q.startswith('imports ')))
    got_decl = sorted(set(m for m, q in probs if q.startswith('declares ')))
    other = [f'{m}: {q}' for m, q in probs if not q.startswith(('imports ', 'declares '))]
    if got_imp != sorted(BAD_IMPORT):
        failures.append(f'imports: reported {got_imp}, expected {sorted(BAD_IMPORT)}')
    if got_decl != sorted(BAD_DECL):
        failures.append(f'declarations: reported {got_decl}, expected {sorted(BAD_DECL)}')
        failures += [f'{m}: {q}' for m, q in probs
                     if q.startswith('declares ') and m not in BAD_DECL]
    failures += other
if failures:
    for q in failures:
        print('check-layering: self-test, ' + q)
    sys.exit(1)

# ---- The check -------------------------------------------------------------------------------
libs = [lib for lib in OWNERS if library_files('.', lib)]
r = subprocess.run(['lake', 'build'] + libs, capture_output=True, text=True)
if r.returncode != 0:
    print((r.stdout + r.stderr)[-4000:])
    sys.exit('check-layering: the build failed')
problems, ncore = check('.', LEAN_PATH)
if problems:
    for m, q in problems:
        print(f'check-layering: {m}: {q}')
    print(f'check-layering: {len(problems)} problem(s)')
    sys.exit(1)
print(f'check-layering: self-tests passed; {ncore} core modules ({", ".join(libs)} checked), '
      'no forbidden imports or declarations')
PY
