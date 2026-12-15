#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Layering check of the architecture-neutral core (PLAN.md, milestone 13):
# * no module of `VerifiedAsm` imports, directly or through other modules, a module of `X86Asm`
#   or `AArch64Asm`, Kraken's architecture instances (`Kraken.X64…`, `Kraken.AArch64…`,
#   `KrakenAArch64…`, the runners), the root module `Kraken` (which re-exports X64), or a module
#   of lean-hardware-float (`X86Float…`, x86-64 SSE floating point: the operations' NaN rules,
#   MXCSR, instruction sequences) other than its IEEE 754 encodings and C literal grammar, or any
#   module of its `AArch64Float…` (Arm FPCR and NaN rules); its `IEEEFloat…` modules are allowed;
# * `X86Asm` and `AArch64Asm` don't import each other (directly or through other modules), and
#   each imports only its own architecture's Kraken modules: `AArch64Asm` none of Kraken's root
#   module `Kraken`, `Kraken.X64…` and the x86-64 runner, `X86Asm` none of `Kraken.AArch64…`,
#   `KrakenAArch64…`, the AArch64 runner and `AArch64Float…`;
# * no module of `VerifiedAsm`, `X86Asm` or `AArch64Asm` declares a name in another one's
#   namespace (no `VerifiedAsm.…` declaration in an x86-64 module, no `X86Asm.…` in the core).
# The modules of each library are the `.lean` files Lake's globs build (`Lib.lean` and every
# `.lean` file under `Lib/`, read from the file system, ignored files included), and the same
# list is used for every rule. The script builds them, and scripts/Layering.lean checks the built modules:
# the import graph recorded in the `.olean` headers, walked on Lean names (breadth-first, for a
# shortest chain), and the elaborated declaration names. So neither the formatting of a source
# file nor comments, module names (`«with space»`, `«with-dash»`, `α`) or source directories can
# hide or fake a violation, and files no checked module imports play no part. Self-tests (a
# generated repository with each kind of violation, and look-alikes that must pass) run first:
# the check fails if one is missed or a look-alike is reported.
set -euo pipefail
cd "$(dirname "$0")/.."
LEAN_PATH=$(lake env printenv LEAN_PATH) python3 - <<'PY'
import json, os, subprocess, sys, tempfile

LEAN_PATH = os.environ['LEAN_PATH']
LAYERING = os.path.abspath('scripts/Layering.lean')
OWNERS = ['VerifiedAsm', 'X86Asm', 'AArch64Asm']

def run(cmd, lean_path, cwd='.'):
    # `lean` runs in this repository, so that elan picks its toolchain (`lean-toolchain`).
    env = dict(os.environ, LEAN_PATH=lean_path)
    r = subprocess.run(cmd, capture_output=True, env=env, cwd=cwd)
    if r.returncode != 0:
        out = (r.stdout + r.stderr).decode('utf-8', 'replace')
        sys.exit(f'check-layering: {" ".join(cmd[:4])}… failed:\n{out[-8000:]}')
    return r.stdout

def library_files(base, lib):
    """The library's source files (relative paths): `lib.lean` and every `.lean` file under
    `lib/`, from the file system, as Lake's globs `lib` and `lib.+` build them (tracked,
    untracked or ignored alike)."""
    files = [f'{lib}.lean'] if os.path.isfile(os.path.join(base, f'{lib}.lean')) else []
    for d, _, fs in os.walk(os.path.join(base, lib)):
        rel = os.path.relpath(d, base)
        files += [os.path.join(rel, f).replace(os.sep, '/') for f in fs if f.endswith('.lean')]
    return sorted(files)

def check(base, lean_path, extra_path=None):
    """The problems of the libraries under `base` (built; `extra_path` first on the search path):
    `(file, kind, message)` from scripts/Layering.lean, and the number of core modules."""
    files = [f for lib in OWNERS for f in library_files(base, lib)]
    out = run(['lean', '--run', LAYERING, 'check'] + (['--path', extra_path] if extra_path else [])
              + files, lean_path)
    problems, core = [], None
    for line in out.decode('utf-8').splitlines():
        o = json.loads(line)
        if o['kind'] == 'summary':
            core = o['core']
        else:
            problems.append((o['file'], o['kind'], o['message']))
    if core is None:
        sys.exit('check-layering: no summary from scripts/Layering.lean')
    if core == 0:
        problems.append(('VerifiedAsm', 'import', 'no modules'))
    return problems, core

# ---- Self-tests ------------------------------------------------------------------------------
# A generated repository, compiled file by file in this order (`lean -o`); `BAD_IMPORT` and
# `BAD_DECL` are the files that must be reported, for an import or a declaration, and no other
# file may be. `CHAINS`: the chain a report must give (the shortest).
CASES = [
    # Stubs for the forbidden and allowed targets, and helpers outside the libraries.
    ('X86Asm/B.lean', 'module\npublic def b := 1\n'),
    ('AArch64Asm.lean',  # a library's root file
     'module\npublic def AArch64Asm.c := 1\npublic def VerifiedAsm.a64 := 1\n'),
    ('X86Float/APIEnv.lean', 'module\npublic def X86Float.apiEnv := 1\n'),
    ('X86Float/Format.lean', 'module\npublic def X86Float.format := 1\n'),
    ('AArch64Float/Policy.lean', 'module\npublic def AArch64Float.policy := 1\n'),
    ('IEEEFloat/Spec.lean', 'module\npublic def IEEEFloat.spec := 1\n'),
    ('Kraken.lean', 'module\npublic def k := 1\n'),
    ('Kraken/X64/Stub.lean', 'module\npublic def kx := 1\n'),
    ('Kraken/AArch64/Stub.lean', 'module\npublic def ka := 1\n'),
    ('Shared/has-dash.lean', 'module\npublic import X86Asm.B\n'),
    ('Shared/with space.lean', 'module\npublic import X86Asm.B\n'),
    ('Shared/ok-dash.lean', 'module\npublic def d := 1\n'),
    ('Shared/Short.lean', 'module\npublic import X86Asm.B\n'),
    ('Shared/Long2.lean', 'module\npublic import X86Asm.B\n'),
    ('Shared/Long1.lean', 'module\npublic import Shared.Long2\n'),
    # Imports.
    ('VerifiedAsm/Ok.lean',
     '-- import X86Asm.B\n/- import X86Asm.B\n-/ module /- import X86Asm.B -/\n'
     'public import X86Float.Format -- import X86Asm.B\npublic import Shared.«ok-dash»\n'
     'public def x := 1 -- import X86Asm.B\n'),
    ('VerifiedAsm/with-dash.lean', 'module\npublic import VerifiedAsm.Ok\n'),
    ('VerifiedAsm/clean space.lean', 'module\npublic import VerifiedAsm.«with-dash»\n'),
    ('VerifiedAsm/BadModuleComment.lean', 'module -- a comment\nimport X86Asm.B\n'),
    ('VerifiedAsm/BadModuleBlock.lean', 'module /- a comment -/ import X86Asm.B\n'),
    ('VerifiedAsm/BadTwoPerLine.lean', 'import VerifiedAsm.Ok import X86Asm.B\n'),
    ('VerifiedAsm/BadThreePerLine.lean',
     'module\npublic import VerifiedAsm.Ok public meta import X86Asm.B import all X86Asm.B\n'),
    ('VerifiedAsm/BadAll.lean', 'module\nimport all X86Asm.B\n'),
    ('VerifiedAsm/BadQuoted.lean',
     '/- a /- nested -/ comment -/ module\n/- a comment -/\nimport «X86Asm».«B»\n'),
    ('VerifiedAsm/BadDash.lean', 'module\nimport Shared.«has-dash»\n'),
    ('VerifiedAsm/BadSpace.lean', 'module\nimport Shared.«with space»\n'),
    ('VerifiedAsm/α.lean', 'module\nimport X86Asm.B\n'),
    ('VerifiedAsm/BadChain.lean', 'module\nimport Shared.Short\nimport Shared.Long1\n'),
    ('VerifiedAsm/BadFloat.lean', 'import X86Float.APIEnv\n'),
    ('VerifiedAsm/BadA64Float.lean', 'import AArch64Float.Policy\n'),
    ('VerifiedAsm/OkIEEE.lean', 'import IEEEFloat.Spec\n'),
    ('VerifiedAsm/BadKraken.lean', 'import Kraken\n'),
    ('VerifiedAsm/BadIndirect.lean', 'import VerifiedAsm.BadModuleComment\n'),
    ('X86Asm/BadA64.lean', 'module\npublic import X86Asm.B public import AArch64Asm\n'),
    # Each instance imports its own architecture's Kraken modules only (and the shared ones).
    ('X86Asm/OkX64.lean', 'module\npublic import Kraken\npublic import Kraken.X64.Stub\n'),
    ('X86Asm/BadA64Kraken.lean', 'module\npublic import Kraken.AArch64.Stub\n'),
    ('X86Asm/BadA64Float.lean', 'import AArch64Float.Policy\n'),
    ('AArch64Asm/OkA64.lean', 'module\npublic import Kraken.AArch64.Stub\npublic import IEEEFloat.Spec\n'),
    ('AArch64Asm/BadX64Kraken.lean', 'module\npublic import Kraken.AArch64.Stub\npublic import Kraken.X64.Stub\n'),
    ('AArch64Asm/BadKrakenRoot.lean', 'module\npublic import Kraken\n'),
    ('AArch64Asm/BadX86.lean', 'module\npublic import AArch64Asm.OkA64\npublic import X86Asm.B\n'),
    ('VerifiedAsm/BadKrakenA64.lean', 'module\npublic import Kraken.AArch64.Stub\n'),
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
    # Lean realizes `VerifiedAsm.f.eq_1` here; a helper added under it is still a declaration.
    ('X86Asm/LayeringSelfTest/BadHelper.lean',
     'import VerifiedAsm.LayeringSelfTest.Def\nimport Lean\n'
     'theorem X86Asm.useEq : VerifiedAsm.f 0 = 1 := VerifiedAsm.f.eq_1\n'
     'open Lean Elab Command in\n'
     'run_cmd liftCoreM do\n  let n := `VerifiedAsm.f.eq_1._helper\n'
     '  addDecl (.defnDecl (mkDefinitionValEx n [] (mkConst ``Nat) (mkNatLit 0) .abbrev .safe []))\n'),
    ('VerifiedAsm/LayeringSelfTest/BadReverse.lean', 'def X86Asm.rev := 1\n'),
    ('X86Asm/LayeringSelfTest/Comment.lean',
     '/- namespace VerifiedAsm\ndef VerifiedAsm.x := 1 -/\n-- namespace VerifiedAsm\n'
     'namespace X86Asm\n/-- See `namespace VerifiedAsm`. -/\ndef ok := "namespace VerifiedAsm"\n'
     'end X86Asm\n'),
    # A private core definition, used under `import all`: Lean realizes its equation lemmas and
    # splitter (named with the core module's private prefix) here; not this module's.
    ('VerifiedAsm/LayeringSelfTest/Priv.lean',
     'module\nprivate def VerifiedAsm.g : Nat → Nat\n  | 0 => 1\n  | n + 1 => n\n'),
    ('X86Asm/LayeringSelfTest/UsePriv.lean',
     'module\nimport all VerifiedAsm.LayeringSelfTest.Priv\n'
     'theorem X86Asm.useG : VerifiedAsm.g 0 = 1 ∧ VerifiedAsm.g 3 = 2 := by\n'
     '  simp [VerifiedAsm.g]\n'
     'theorem X86Asm.useG\' (n : Nat) : VerifiedAsm.g n ≤ n + 1 := by\n'
     '  unfold VerifiedAsm.g; split <;> omega\n'),
    # Lean realizes equation lemmas, splitters and congruence equations of `VerifiedAsm.f` here:
    # not this module's declarations.
    ('X86Asm/LayeringSelfTest/Use.lean',
     'import VerifiedAsm.LayeringSelfTest.Def\n'
     'theorem X86Asm.useF : VerifiedAsm.f 0 = 1 ∧ VerifiedAsm.f 3 = 2 := by\n'
     '  simp [VerifiedAsm.f]\n'
     'theorem X86Asm.useF\' (n : Nat) : VerifiedAsm.f (n + 1) = n := by\n'
     '  unfold VerifiedAsm.f; rfl\n'
     'theorem X86Asm.useSplit (n : Nat) : VerifiedAsm.f n ≤ n + 1 := by\n'
     '  unfold VerifiedAsm.f; split <;> omega\n'),
]
BAD_IMPORT = ['VerifiedAsm/BadModuleComment.lean', 'VerifiedAsm/BadModuleBlock.lean',
              'VerifiedAsm/BadTwoPerLine.lean', 'VerifiedAsm/BadThreePerLine.lean',
              'VerifiedAsm/BadAll.lean', 'VerifiedAsm/BadQuoted.lean', 'VerifiedAsm/BadDash.lean',
              'VerifiedAsm/BadSpace.lean', 'VerifiedAsm/α.lean', 'VerifiedAsm/BadChain.lean',
              'VerifiedAsm/BadFloat.lean', 'VerifiedAsm/BadA64Float.lean', 'VerifiedAsm/BadKraken.lean',
              'VerifiedAsm/BadIndirect.lean', 'X86Asm/BadA64.lean', 'X86Asm/BadA64Kraken.lean',
              'X86Asm/BadA64Float.lean', 'AArch64Asm/BadX64Kraken.lean',
              'AArch64Asm/BadKrakenRoot.lean', 'AArch64Asm/BadX86.lean',
              'VerifiedAsm/BadKrakenA64.lean']
BAD_DECL = ['AArch64Asm.lean', 'X86Asm/LayeringSelfTest/BadQuoted.lean',
            'X86Asm/LayeringSelfTest/BadRoot.lean', 'X86Asm/LayeringSelfTest/BadPrivate.lean',
            'X86Asm/LayeringSelfTest/BadStructure.lean', 'X86Asm/LayeringSelfTest/BadAddDecl.lean',
            'X86Asm/LayeringSelfTest/BadHelper.lean', 'VerifiedAsm/LayeringSelfTest/BadReverse.lean']
CHAINS = {'VerifiedAsm/BadChain.lean': '(VerifiedAsm.BadChain -> Shared.Short -> X86Asm.B)',
          'VerifiedAsm/BadSpace.lean': '(VerifiedAsm.BadSpace -> Shared.«with space» -> X86Asm.B)'}
failures = []
with tempfile.TemporaryDirectory(prefix='check-layering-') as t:
    for f, src in CASES:
        p = os.path.join(t, f)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'w', encoding='utf-8').write(src)
        # Only the generated modules and Lean's own on the search path.
        run(['lean', '-R', t, '-o', p[:-len('.lean')] + '.olean', p], t)
    probs, _ = check(t, t, t)
    for kind, want in (('import', BAD_IMPORT), ('decl', BAD_DECL)):
        got = sorted(set(f for f, k, _ in probs if k == kind))
        if got != sorted(want):
            failures.append(f'{kind}: reported {got}, expected {sorted(want)}')
            failures += [f'{f}: {q}' for f, k, q in probs if k == kind and f not in want]
    for f, chain in CHAINS.items():
        if not any(g == f and k == 'import' and chain in q for g, k, q in probs):
            failures.append(f'{f}: no report with the chain {chain}: '
                            f'{[q for g, _, q in probs if g == f]}')
    # `BadHelper`: the helper is reported, the realized `eq_1` is not.
    helper = [q for f, _, q in probs if f == 'X86Asm/LayeringSelfTest/BadHelper.lean']
    if helper != ['declares VerifiedAsm.f.eq_1._helper, in the namespace of another library']:
        failures.append(f'BadHelper: {helper}')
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
    for f, _, q in problems:
        print(f'check-layering: {f}: {q}')
    print(f'check-layering: {len(problems)} problem(s)')
    sys.exit(1)
print(f'check-layering: self-tests passed; {ncore} core modules ({", ".join(libs)} checked), '
      'no forbidden imports or declarations')
PY
