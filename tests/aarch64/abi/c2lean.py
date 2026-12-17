#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Translates the probed C types (the `typedef BODY t_NAME;` lines of the types.h that gen.py
# writes) into the entries of `layoutTable` in tests/A64AbiTsvTests.lean, one
# `("NAME", "BODY",\n    ENTRY,\n    MASK),` per type, on stdout. MASK is the type's mask fields
# from gen.py's masks.txt, each as the path of member indices (into the members as laid out) and
# array element indices that leads to it (`some [[0], [1, 0]]` for `*a *s.b`; `[]` for `*` and
# `b`, the whole object), or `none` for a type with no mask (a layout-only type).
# scripts/check-abi-tsv.py runs it and compares its output with the table (`--write` replaces
# the table's generated part).
#   c2lean.py TYPES_H MASKS
# With --members, it instead lists the `layout` items of each aggregate's named members, as
# `NAME<TAB>offsetof.MEMBER` (a field or flexible array member) or `NAME<TAB>bits.MEMBER` (a
# bit-field), which scripts/check-abi-tsv.py compares with the rows the generator expects.
#   c2lean.py --members TYPES_H
# It reads exactly the C that gen.py writes (the declarations, nested struct and union bodies,
# arrays, flexible members, bit-fields, `_Alignas`, `packed` and `aligned` attributes, and the
# typedefs long_a16_t, t_long_a16, t_i128_a8 and t_long_a4) and fails on anything else.
import re, sys
MEMBERS=sys.argv[1]=='--members'
lines=[l for l in open(sys.argv[2 if MEMBERS else 1]) if l.startswith('typedef ') and ' t_' in l]
MASKS={}
if not MEMBERS:
    for l in open(sys.argv[2]):
        n,fs=l.rstrip('\n').split('\t'); MASKS[n]=fs.split()
BASE={'signed char':('.char','b1',True),'unsigned char':('uchar','b1',False),'char':('uchar','b1',False),
 'short':('.short','b2',True),'unsigned short':('ushort','b2',False),'int':('.int','b4',True),
 'unsigned int':('uint','b4',False),'long':('.long','b8',True),'unsigned long':('.ulong','b8',False),
 '_Bool':('.bool','b1',False),'__int128':('.int128','b16',True),'unsigned __int128':('uint128','b16',False),
 'void *':('.ptr',None,False),'float':('.float',None,False),'double':('.double',None,False),
 'long double':('.float128',None,False)}
class P:
    def __init__(s,t): s.t=t; s.i=0
    def ws(s):
        while s.i<len(s.t) and s.t[s.i]==' ': s.i+=1
    def peek(s,w): s.ws(); return s.t.startswith(w,s.i)
    def eat(s,w):
        s.ws(); assert s.t.startswith(w,s.i),(w,s.t[s.i:]); s.i+=len(w)
    def attrs(s):
        # al: an explicit aligned(N), 1 included; 0 when there is none
        packed=False; al=0
        while s.peek('__attribute__'):
            s.ws(); m=re.match(r'__attribute__\(\(((?:[^()]|\([^()]*\))*)\)\)',s.t[s.i:]); body=m.group(1); s.i+=m.end()
            for a in [x.strip() for x in body.split(',')]:
                if a=='packed': packed=True
                else:
                    m=re.fullmatch(r'aligned\((\d+)\)',a); assert m,a; al=int(m.group(1))
        return packed,al
    def num(s):
        s.ws(); m=re.match(r'\d+',s.t[s.i:]); s.i+=m.end(); return int(m.group())
    def ident(s):
        s.ws(); m=re.match(r'[A-Za-z_][A-Za-z0-9_]*',s.t[s.i:]); assert m; s.i+=m.end(); return m.group()
    def agg(s):
        kind='st' if s.peek('struct') else 'un'; s.eat('struct' if kind=='st' else 'union')
        packed,al=s.attrs(); s.eat('{'); ms=[]
        while not s.peek('}'): ms+=s.member()
        s.eat('}'); p2,al2=s.attrs(); packed=packed or p2; al=max(al,al2)
        return kind,ms,packed,al
    def basetype(s, member=False):
        # An attribute after a scalar type is the type's alignment in a typedef (aligned(1)
        # lowers it), but the member's own in a member declaration, where it only raises
        # (GCC: `struct { char c; long __attribute__((aligned(1))) v; }` has v at 8). Returns
        # the type and, in a member, that attribute (0 if none).
        s.ws()
        if s.peek('struct') or s.peek('union'):
            return ('agg',s.agg()),0
        for td, base, al in (('long_a16_t', 'long', 16), ('t_long_a16', 'long', 16), ('t_i128_a8', '__int128', 8),
                             ('t_long_a4', 'long', 4)):
            if s.peek(td): s.eat(td); return ('base', base, al),0
        for k in sorted(BASE,key=len,reverse=True):
            if s.t.startswith(k,s.i) and not s.t[s.i+len(k)].isalnum():
                s.i+=len(k); p,al=s.attrs()
                return (('base',k,0),al) if member else (('base',k,al),0)
        raise Exception(s.t[s.i:])
    def member(s):
        aa=0
        if s.peek('_Alignas('): s.eat('_Alignas('); aa=s.num(); s.eat(')')
        bt,ma=s.basetype(member=True); out=[]
        if ma>1: aa=max(aa,ma)
        while True:
            if s.peek(':'):
                s.eat(':'); out.append(('bf','',bt,s.num(),aa))
            else:
                n=s.ident()
                if s.peek(':'): s.eat(':'); out.append(('bf',n,bt,s.num(),aa))
                elif s.peek('[]'): s.eat('[]'); out.append(('flex',n,bt,aa))
                elif s.peek('['):
                    s.eat('['); k=s.num(); s.eat(']'); out.append(('fld',n,('arr',bt,k),aa))
                else:
                    # a member's aligned(N) only raises its alignment: aligned(1) is none
                    _,a2=s.attrs(); out.append(('fld',n,bt,max(aa,a2 if a2>1 else 0)))
            if s.peek(','): s.eat(','); continue
            s.eat(';'); return out
def ty(bt):
    if bt[0]=='base':
        assert bt[2]==0, bt
        return BASE[bt[1]][0]
    if bt[0]=='arr':
        e=bt[1]; ea=0
        if e[0]=='base' and e[2]: ea=e[2]; e=('base',e[1],0)
        return f'(.array {ty(e)} {bt[2]} {ea})'
    return '('+aggexpr(*bt[1])+')'
def aggexpr(kind,ms,packed,al):
    s=f'{kind} [{", ".join(mem(m) for m in ms)}]'
    if packed: s+=' (packed := true)'
    if al>1: s+=f' (minAlign := {al})'
    return s
def mem(m):
    aa=lambda a: f' {a}' if a else ''
    if m[0] in ('fld','flex'):
        bt=m[2]; a=m[3]
        ta=''
        if bt[0]=='base' and bt[2]: ta=f' (typeAlign := {bt[2]})'; bt=('base',bt[1],0)
        return f'{"F" if m[0]=="fld" else "X"} "{m[1]}" {ty(bt)}{aa(a)}{ta}'
    _,n,bt,w,a=m; base=BASE[bt[1]]
    assert a==0, ('_Alignas on a bit-field', m)
    ta=f' (typeAlign := {bt[2]})' if bt[2] else ''
    return f'B "{n}" .{base[1]} {"true" if base[2] else "false"} {w}{ta}'
def maskpath(agg,f):
    # The path of mask field f in the aggregate agg (c2lean's parse), or [] for the whole object:
    # `*F` sets a field or an array element F whole, `=F` a bit-field; F is a member name followed
    # by `.member` and `[index]` steps (`*s.a`, `*e[0].a`, `*a[0]`).
    if f in ('*','b'): return []
    assert f[0] in '*=' and re.fullmatch(r'[A-Za-z_]\w*(?:\[\d+\]|\.[A-Za-z_]\w*)*',f[1:]), f
    bt=('agg',agg); path=[]; last=None
    for name,idx in re.findall(r'([A-Za-z_]\w*)|\[(\d+)\]',f[1:]):
        if idx:
            assert bt[0]=='arr' and int(idx)<bt[2], (f,bt); path.append(int(idx)); bt=bt[1]; last='elem'
            continue
        assert last in (None,'fld','elem') and bt[0]=='agg', (f,bt)
        kind,ms,_,_=bt[1]
        # a union lays out no member for a flexible array member
        ms=[x for x in ms if not (kind=='un' and x[0]=='flex')]
        i=[k for k,x in enumerate(ms) if x[1]==name]; assert len(i)==1, (f,name)
        path.append(i[0]); last=ms[i[0]][0]; bt=ms[i[0]][2]
    # a flexible array member has no size to set, and only a bit-field is assigned
    assert last in (('bf',) if f[0]=='=' else ('fld','elem')), f
    return path
# maskpath's own cases
_t=lambda b: P(b+' ').agg()
assert maskpath(_t('struct { float a[2]; }'),'*a[1]')==[0,1]
assert maskpath(_t('struct { char c; struct { long a; } e[2]; }'),'*e[1].a')==[1,1,0]
assert maskpath(_t('union { struct { float a, b; } s; float c[2]; }'),'*s.b')==[0,1]
assert maskpath(_t('struct { char c; int f : 3; }'),'=f')==[1]
for _b,_f in [('struct { char c; int f : 3; }','*f'),('struct { char c; int f; }','=f'),
              ('struct { float a[2]; }','*a[2]'),('struct { float a[2]; }','*a.b'),
              ('struct { char c; char t[]; }','*t'),('struct { float a[2]; }','*a[0]x'),
              ('struct { float a[2]; }','*a..b')]:
    try: maskpath(_t(_b),_f)
    except AssertionError: continue
    raise Exception(('maskpath accepts',_b,_f))
for l in lines:
    m=re.fullmatch(r'typedef (.*) t_([A-Za-z0-9_]+);\n',l); body,name=m.groups()
    c=body.replace('long_a16_t','long_a16')
    p=P(body+' ')
    if p.peek('struct') or p.peek('union'):
        kind,ms,packed,al=p.agg()
        if MEMBERS:
            for x in ms:
                if x[1]: print(f'{name}\t{"bits" if x[0]=="bf" else "offsetof"}.{x[1]}')
        e=f'.{"struct" if kind=="st" else "union"} [{", ".join(mem(x) for x in ms)}]'
        if packed: e+=' (packed := true)'
        if al>1: e+=f' (minAlign := {al})'
    else:
        bt,_=p.basetype(); e=f'.scalar {BASE[bt[1]][0]}'+(f' {bt[2]}' if bt[2] else '')
    p.ws(); assert p.i>=len(body), (name, body[p.i:])
    if MEMBERS: continue
    if name in MASKS:
        fs=MASKS.pop(name)
        isagg=p.t.lstrip().startswith(('struct','union'))
        assert isagg or all(f in ('*','b') for f in fs), (name,fs)
        mk='some ['+', '.join('['+', '.join(map(str,maskpath((kind,ms,packed,al) if isagg else None,f)))+']'
                              for f in fs)+']'
    else: mk='none'
    print(f'  ("{name}", "{c}",\n    {e},\n    {mk}),')
assert not MASKS, ('masks of types not in types.h', sorted(MASKS))
