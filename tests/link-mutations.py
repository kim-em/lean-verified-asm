#!/usr/bin/env python3
# Mutation check of the code-model rules: disables each rule (or emitter choice) in turn and
# checks that a `#guard` of tests/LinkTests.lean fails. A mutation counts as caught only when
# Lake exits normally with status 1 and only guard failures are reported. A signal, another
# exit status, any other error (compilation, dependency, toolchain) or a failure without a
# reported guard is a build failure; a mutation survives only if the build succeeds. Surviving
# mutations and build failures both fail the script. Restores every file.
# LinkTests must not import X86Asm.Link.Lowering (nor Chain, CallOut, Tls), whose rfl and
# correctness proofs pin the emitted sequences: an emitter mutation would then be a build failure.
# The addend rule (`Program.relocErrors`, `RelocKind.addendRange` in X86Asm/Link) is not mutated
# here: `Program.relocs_ok` relies on it, so a mutation is a build failure; its layout bounds
# (`Check.layout`) and the relaxed-branch exemption are. `itemGap` is pinned by
# `Program.instr_relocs_ok`, which states the gap as the encoded instruction's end.
# Usage: tests/link-mutations.py (from anywhere in the repository).
import os, re, subprocess, sys
W=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CM=W+'/X86Asm/Program/CodeModel.lean'; B=W+'/VerifiedAsm/Program/Basic.lean'
V=W+'/VerifiedAsm/Program/CodeModel.lean'
muts=[
 ('common', B, '(!s.definedHere || s.isCommon || cm == .pic)', '(!s.definedHere || cm == .pic)'),
 ('tlsld-exec', CM, 'if si.pre || cm != .pic then some (.tlsModel l "tlsld")', 'if si.pre then some (.tlsModel l "tlsld")'),
 ('dtpoff-exec-section', CM, ' || (!r.inCode && sec.isCode)', ''),
 ('gd-weak', CM, 'if si.nullable then some (.tlsModel l "tlsgd")', 'if false then some (.tlsModel l "tlsgd")'),
 ('ie-addq', CM, '  | .regular .W64 .W64 (.mov (.reg (.low _ .W64)) (.regOrMem (.mem a))) false => ie a\n', '  | .regular .W64 .W64 (.mov (.reg (.low _ .W64)) (.regOrMem (.mem a))) false => ie a\n  | .regular .W64 .W64 (.add (.reg (.low _ .W64)) (.regOrMem (.mem a))) false => ie a\n'),
 ('ie-emit', CM, '[movq dst (.regOrMem (.mem (ripRel (.sym .gottpoff sym)))), addq dst (.regOrMem (.mem fsZero))]', '[movq dst (.regOrMem (.mem fsZero)), addq dst (.regOrMem (.mem (ripRel (.sym .gottpoff sym))))]'),
 ('dyn-alloc', CM, 'sec.flags.alloc && sec.flags.write && !sec.isTls', 'sec.flags.write && !sec.isTls'),
 ('diff-subtrahend', CM, '[a, b].filterMap (fun x =>', '[a].filterMap (fun x =>'),
 ('merge-diff', CM, 'if defs[a]?.any (·.sec.flags.merge) || defs[b]?.any (·.sec.flags.merge) then', 'if false then'),
 ('merge-pcrel', CM, '(if sec.flags.merge then some (.mergeFolded l) else none)', 'none'),
 ('rel8-range', CM, '!narrowInRange cum si ii n defs[r.sym]? r.addend', 'false'),
 ('align-unbounded', CM, 'if k ≤ maxLog2Align then some (2 ^ k - 1) else none', 'if k ≤ maxLog2Align then some (2 ^ k - 1) else some 0'),
 ('folded-range', CM, 'if diffFits cums bounds defs (X86.ctxField aw (X86.isNarrowLea i) c) a b\n', 'if true || diffFits cums bounds defs (X86.ctxField aw (X86.isNarrowLea i) c) a b\n'),
 ('imm8-nonneg', CM, '(nonneg := c == .imm8)', '(nonneg := false)'),
 ('imm8-zero', CM, 'if nonneg then d == 0 else', 'if nonneg then false else'),
 ('nullable-plt', CM, 'else if si.nullable then some (.nullableDirect l)\n    else if r.addend', 'else if false then some (.nullableDirect l)\n    else if r.addend'),
 ('copy-opt-in', CM, '{ i with copyForced := assumeCopy && i.copy &&', '{ i with copyForced := i.copy &&'),
 ('copy-check', CM, 'let relies := si.pre && (si.copyForced || si.cpltForced) && Check.copyExempt sec r', 'let relies := false'),
 ('copy-evidence', CM, 'let relies := si.pre && (si.copyForced || si.cpltForced)', 'let relies := si.pre && (si.copy || si.cpltForced)'),
 ('plt-evidence', CM, 'let relies := si.pre && (si.copyForced || si.cpltForced)', 'let relies := si.pre && (si.copyForced || si.cplt)'),
 ('addend-top', W+'/X86Asm/Link/Relocs.lean', 'def layout : Layout := ⟨2 ^ 22, 2 ^ 24, 2 ^ 24, 2 ^ 22, 2 ^ 22⟩', 'def layout : Layout := ⟨2 ^ 22, 2 ^ 25, 2 ^ 24, 2 ^ 22, 2 ^ 22⟩'),
 ('addend-reach', W+'/X86Asm/Link/Relocs.lean', 'def layout : Layout := ⟨2 ^ 22, 2 ^ 24, 2 ^ 24, 2 ^ 22, 2 ^ 22⟩', 'def layout : Layout := ⟨2 ^ 22, 2 ^ 24, 2 ^ 25, 2 ^ 22, 2 ^ 22⟩'),
 ('addend-tls-static', W+'/X86Asm/Link/Relocs.lean', 'def layout : Layout := ⟨2 ^ 22, 2 ^ 24, 2 ^ 24, 2 ^ 22, 2 ^ 22⟩', 'def layout : Layout := ⟨2 ^ 22, 2 ^ 24, 2 ^ 24, 2 ^ 23, 2 ^ 22⟩'),
 ('addend-tls-block', W+'/X86Asm/Link/Relocs.lean', 'def layout : Layout := ⟨2 ^ 22, 2 ^ 24, 2 ^ 24, 2 ^ 22, 2 ^ 22⟩', 'def layout : Layout := ⟨2 ^ 22, 2 ^ 24, 2 ^ 24, 2 ^ 22, 2 ^ 23⟩'),
 ('relax-global', W+'/X86Asm/Link/Relocs.lean', '!(it.isInstr && si.global && !it.relaxesTo f.symbol)', '!(it.isInstr && si.global)'),
 # The checker reads a data word's addend from its fixup (`X86.wordFixup`), not from its `Ref`.
 ('word-addend', W+'/X86Asm/Link/Relocs.lean', 'kind := RelocKind.ofField n false false, symbol := l,\n                              addend := a }', 'kind := RelocKind.ofField n false false, symbol := l,\n                              addend := 0 }'),
 ('copy-forced', CM, 'copyForced := assumeCopy && i.copy && forced.contains l && !viaPlt.contains l,', 'copyForced := assumeCopy && i.copy && !viaPlt.contains l,'),
 ('copy-plt', CM, 'copyForced := assumeCopy && i.copy && forced.contains l && !viaPlt.contains l,', 'copyForced := assumeCopy && i.copy && forced.contains l,'),
 ('copy-forces-write', CM, 'r.mod.isNone && !r.branch && sec.flags.alloc && !sec.flags.write && !sec.isTls', 'r.mod.isNone && !r.branch && sec.flags.alloc && !sec.isTls'),
 ('copy-forces-alloc', CM, 'r.mod.isNone && !r.branch && sec.flags.alloc && !sec.flags.write && !sec.isTls', 'r.mod.isNone && !r.branch && !sec.flags.write && !sec.isTls'),
 ('copy-tls', CM, '!sec.isTls && !(sec.flags.alloc', '!(sec.flags.alloc'),
 ('copy-long-data', CM, ' && !(sec.flags.alloc && sec.flags.write && r.field matches .abs 4 _)', ''),
 ('copy-pic', V, 'cm == .nonPic && s.preemptible cm && s.type == .object', 's.preemptible cm && s.type == .object'),
 ('copy-function', V, 's.preemptible cm && s.type == .object &&', 's.preemptible cm &&'),
 ('copy-weak', V, "s.type == .object && !Symbol.nullable s\n", "s.type == .object\n"),
 ('plt-opt-in', CM, 'cpltForced := assumePlt && i.cplt &&', 'cpltForced := i.cplt &&'),
 ('plt-check', CM, '(si.copyForced || si.cpltForced) && Check.copyExempt sec r', 'si.copyForced && Check.copyExempt sec r'),
 ('plt-forced', CM, 'cpltForced := assumePlt && i.cplt && pltForced.contains l }', 'cpltForced := assumePlt && i.cplt }'),
 ('plt-forces-abs', CM, 'forcesCopy sec r && r.field.isAbs', 'forcesCopy sec r'),
 ('plt-pic', V, 'cm == .nonPic && s.preemptible cm && s.type == .function', 's.preemptible cm && s.type == .function'),
 ('plt-function', V, 's.preemptible cm && s.type == .function &&', 's.preemptible cm &&'),
 ('plt-branch-addend', CM, 'if si.pre && si.cpltForced && r.branch && r.addend != 0 then some (.pltAddend l) else\n', ''),
 ('plt-typed-target', W+'/X86Asm/Interface.lean', 't.codeModel == .nonPic && t.assumeCanonicalPlt', 'false'),
 ('plt-typed-print', W+'/VerifiedAsm/Program/Print.lean', 'if typedImports then [s!"\\t.type {n}, @function"] else []', '[]'),
 ('plt-weak', V, "s.type == .function && !Symbol.nullable s\n", "s.type == .function\n"),
 ('entry-mod', CM, '  r.mod.isSome || (r.branch && si.global && !(r.relaxable && si.here && !si.weak))', '  (r.branch && si.global && !(r.relaxable && si.here && !si.weak))'),
 ('entry-branch', CM, '  r.mod.isSome || (r.branch && si.global && !(r.relaxable && si.here && !si.weak))', '  r.mod.isSome'),
 ('entry-branch-binding', CM, '  r.mod.isSome || (r.branch && si.global && !(r.relaxable && si.here && !si.weak))', '  r.mod.isSome || (r.branch && !(r.relaxable && si.here && !si.weak))'),
 ('entry-relax', CM, '  r.mod.isSome || (r.branch && si.global && !(r.relaxable && si.here && !si.weak))', '  r.mod.isSome || (r.branch && si.global)'),
 ('entry-relax-here', CM, '  r.mod.isSome || (r.branch && si.global && !(r.relaxable && si.here && !si.weak))', '  r.mod.isSome || (r.branch && si.global && !(r.relaxable && !si.weak))'),
 ('entry-relax-weak', CM, '  r.mod.isSome || (r.branch && si.global && !(r.relaxable && si.here && !si.weak))', '  r.mod.isSome || (r.branch && si.global && !(r.relaxable && si.here))'),
 ('entry-relaxable-call', CM, "    | .regular _ _ (.jcc ..) _ | .regular _ _ (.jmp (.rel _) _) _ => true\n", "    | .regular _ _ (.jcc ..) _ | .regular _ _ (.jmp (.rel _) _) _ | .regular _ _ (.call (.rel _) _) _ => true\n"),
 ('got-call', CM, '  | .got => [callMem (ripRel (.sym .got sym))]', '  | .got => [callq (.sym .plt sym)]'),
]
env=dict(os.environ)
GUARD=re.compile(r'^error: tests/LinkTests\.lean:\d+:\d+: Expression$')

def build():
    """Builds LinkTests; returns (return code, failed guards, other errors)."""
    r = subprocess.run(['lake', 'build', 'LinkTests'], cwd=W, env=env, capture_output=True,
                       text=True)
    lines = (r.stdout + r.stderr).splitlines()
    guards = [l for l in lines if GUARD.match(l)]
    other = [l for l in lines if l.startswith('error:') and not GUARD.match(l)
             and l not in ('error: build failed',)]
    return r.returncode, guards, other

# The unmutated tree must build and pass, or nothing below means anything.
rc, guards, other = build()
if rc != 0 or guards or other:  # including a signal (negative exit)
    print(f'link-mutations: FAIL, the unmutated build fails (exit {rc}):')
    for l in (guards + other)[:10]: print('  ' + l)
    sys.exit(2)

caught, survived, broken = [], [], []
for name, f, old, new in muts:
    src = open(f).read()
    if src.count(old) != 1:
        print(f'{name}: BUILD-FAILURE (mutation site not found once in {os.path.relpath(f, W)})')
        broken.append(name); continue
    open(f, 'w').write(src.replace(old, new))
    try:
        rc, guards, other = build()
    finally:
        open(f, 'w').write(src)
    if rc not in (0, 1) or other or (rc == 1 and not guards) or (rc == 0 and guards):
        # A signal, an abnormal exit, a compile, dependency or toolchain failure, or an
        # unexplained one: no evidence that a test caught the mutation.
        why = (f'terminated by signal {-rc}' if rc < 0 else
               other[0] if other else
               f'unexpected exit status {rc}' if rc not in (0, 1) else
               'guard failures with exit 0' if rc == 0 else
               'failed without a LinkTests guard failure')
        print(f'{name}: BUILD-FAILURE (exit {rc}; {why})')
        broken.append(name)
    elif guards:
        print(f'{name}: caught by {len(guards)} LinkTests guard(s), e.g. {guards[0][7:].split(": ")[0]}')
        caught.append(name)
    else:
        # Only reached for a successful build (exit 0, no errors).
        print(f'{name}: NOT CAUGHT (the build succeeded)')
        survived.append(name)
    sys.stdout.flush()

if survived or broken:
    print(f'link-mutations: FAIL, {len(survived)} survived, {len(broken)} build failures, '
          f'{len(caught)} caught')
    sys.exit(1)
print(f'link-mutations: ok, all {len(caught)} mutations caught by LinkTests guards')
