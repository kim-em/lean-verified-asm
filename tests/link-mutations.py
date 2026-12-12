#!/usr/bin/env python3
# Mutation check of the code-model rules: disables each rule (or emitter choice) in turn and
# checks that `lake build LinkTests` fails, i.e. that the unit tests catch it. Restores every
# file. Usage: tests/link-mutations.py (from anywhere in the repository).
import subprocess, sys, os
W=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CM=W+'/LeanX86Asm/Program/CodeModel.lean'; B=W+'/LeanX86Asm/Program/Basic.lean'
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
 ('rel8-range', CM, '!narrowInRange s.items ii n r.sym r.addend', 'false'),
 ('nullable-plt', CM, 'else if si.nullable then some (.nullableDirect l)\n    else if r.addend', 'else if false then some (.nullableDirect l)\n    else if r.addend'),
 ('got-call', CM, '  | .got => [callMem (ripRel (.sym .got sym))]', '  | .got => [callq (.sym .plt sym)]'),
]
env=dict(os.environ)
ok=True
for name,f,old,new in muts:
    src=open(f).read()
    assert src.count(old)==1, name
    open(f,'w').write(src.replace(old,new))
    try:
        r=subprocess.run(['lake','build','LinkTests'],cwd=W,env=env,capture_output=True,text=True)
        caught = r.returncode!=0
        guards=[l for l in r.stdout.splitlines() if l.startswith('error: tests/')]
        print(f'{name}: {"caught" if caught else "NOT CAUGHT"} ({len(guards)} test errors)', flush=True)
        ok = ok and caught
    finally:
        open(f,'w').write(src)
print(f'link-mutations: {"ok, all " + str(len(muts)) + " mutations caught" if ok else "FAIL, a mutation survived"}')
sys.exit(0 if ok else 1)
