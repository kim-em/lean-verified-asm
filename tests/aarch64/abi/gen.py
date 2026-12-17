# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Probe 17.0a/2 generator: writes the C sources of the GCC layout and passing probes into OUT.
# Usage: python3 -I gen.py OUT [--exclude NAME,...]
#   OUT/decl/NAME.c declares type NAME alone (with the typedefs it uses), for every type; run.sh
#   compiles each, and reruns gen.py with --exclude naming the types the compiler rejects, which
#   are then left out of types.h, with every type whose declaration names one of them (at any
#   depth) and every case that uses any of these. OUT/masks.txt lists each type's mask fields.
import sys, os, re

OUT = sys.argv[1]
if sys.argv[2:3] == ['--exclude'] and len(sys.argv) == 4:
    EXCLUDE = set(x for x in sys.argv[3].split(',') if x)
elif len(sys.argv) == 2:
    EXCLUDE = set()
else:
    sys.exit('usage: gen.py OUT [--exclude NAME,...]')
os.makedirs(OUT, exist_ok=True)

# The type words of the declarations below (a declarator's last word is its name unless it is one).
TYPE_WORDS = {'signed', 'unsigned', 'char', 'short', 'int', 'long', '_Bool', '__int128', 'float', 'double',
              'void', 'struct', 'union', 'long_a16', 'long_a16_t', 't_i128_a8', 't_long_a16',
              't_long_a4'}
def members_of(body):
    """The named top-level members of a struct or union body, in order, each as '*name' (a field or
    flexible array member: its offset is probed) or '=name' (a named bit-field: its bits are)."""
    if '{' not in body: return []
    i = body.index('{') + 1; depth = 0; j = i
    while depth > 0 or body[j] != '}':
        depth += {'{': 1, '}': -1}.get(body[j], 0); j += 1
    inner = body[i:j]
    flat = ''; depth = 0                                   # nested bodies dropped
    for ch in inner:
        if ch == '{': depth += 1
        elif ch == '}': depth -= 1
        elif depth == 0: flat += ch
    flat = re.sub(r'__attribute__\(\((?:[^()]|\([^()]*\))*\)\)|_Alignas\(\d+\)', ' ', flat)
    out = []
    for decl in flat.split(';'):
        for d in decl.split(','):
            d = d.strip()
            if not d: continue
            bit = ':' in d
            words = d.split(':')[0].split('[')[0].replace('*', ' ').split()
            if words and words[-1] not in TYPE_WORDS:
                out.append(('=' if bit else '*') + words[-1])
    return out
# name: (typedef body, mask fields, isint)
#   mask fields: '*' whole object; '*f' memset member f; '=f' assign -1 to (bit-)field f; 'b' a _Bool.
#   A struct or union without explicit mask fields gets those of its named members, so that its
#   padding is never part of the value (members_of); one with a nested struct or union member
#   must list its leaves (as s_arr_w16 does), since a whole member would include its padding.
T = {}
def ty(name, body, fields=None, isint=False):
    if fields is None:
        if body.lstrip().startswith(('struct', 'union')):
            inner = body[body.index('{') + 1:]
            nested = re.search(r'\b(struct|union)\b', inner) or any(
                re.search(r'\bt_' + m + r'\b', inner) and T[m][0].lstrip().startswith(('struct', 'union'))
                for m in T)
            if nested:
                sys.exit(f'gen.py: {name} has a nested struct or union member: give its mask fields')
            fields = tuple(members_of(body))
        else:
            fields = ('*',)
    T[name] = (body, fields, isint)

# scalars
for n, c in [('schar', 'signed char'), ('uchar', 'unsigned char'), ('char', 'char'), ('short', 'short'),
             ('ushort', 'unsigned short'), ('int', 'int'), ('uint', 'unsigned int'), ('long', 'long'),
             ('ulong', 'unsigned long')]:
    ty(n, c, isint=True)
ty('bool', '_Bool', ('b',), isint=True)
ty('i128', '__int128')
ty('u128', 'unsigned __int128')
ty('ptr', 'void *')
ty('float', 'float')
ty('double', 'double')
ty('ldouble', 'long double')
ty('long_a16', 'long __attribute__((aligned(16)))', isint=True)
ty('long_a32', 'long __attribute__((aligned(32)))', isint=True)
ty('i128_a8', '__int128 __attribute__((aligned(8)))')
ty('long_a4', 'long __attribute__((aligned(4)))', isint=True)
# whole-aligned against member-aligned
ty('s_l2', 'struct { long a, b; }')
ty('s_w16', 'struct { long a, b; } __attribute__((aligned(16)))')
ty('s_m16', 'struct { _Alignas(16) long a; long b; }')
ty('s_w16_1', 'struct { long a; } __attribute__((aligned(16)))', ('*a',))
ty('s_m16_c', 'struct { _Alignas(16) char c; }', ('*c',))
ty('s_ma16_l', 'struct { long_a16 a; }')
# plain against packed and aligned
ty('s_i128', 'struct { __int128 a; }')
ty('s_i128_pa16', 'struct __attribute__((packed, aligned(16))) { __int128 a; }')
ty('s_i128_p', 'struct __attribute__((packed)) { __int128 a; }')
ty('s_i128_pa8', 'struct __attribute__((packed, aligned(8))) { __int128 a; }')
ty('s_l2_p', 'struct __attribute__((packed)) { long a, b; }')
ty('s_cl', 'struct { char c; long l; }', ('*c', '*l'))
ty('s_cl_p', 'struct __attribute__((packed)) { char c; long l; }')
ty('s_cl_pa16', 'struct __attribute__((packed, aligned(16))) { char c; long l; }', ('*c', '*l'))
ty('s_m16_p', 'struct __attribute__((packed)) { _Alignas(16) long a; long b; }', ('*a', '*b'))
ty('s_i128m_p', 'struct __attribute__((packed)) { __int128 a __attribute__((aligned(16))); }')
# aligned(32)
ty('s_w32', 'struct { long a; } __attribute__((aligned(32)))', ('*a',))
ty('s_m32', 'struct { _Alignas(32) long a; }', ('*a',))
# 9-16 bytes
ty('s_li', 'struct { long a; int b; }', ('*a', '*b'))
ty('s_3i', 'struct { int a, b, c; }')
ty('s_c9', 'struct { char c[9]; }')
ty('s_c16', 'struct { char c[16]; }')
ty('s_l3', 'struct { long a, b, c; }')
ty('s_c17', 'struct { char c[17]; }')
# empty, flexible, zero-length
ty('s_empty', 'struct { }', ())
ty('s_empty_a16', 'struct { } __attribute__((aligned(16)))', ())
ty('s_zarr', 'struct { int a[0]; }', ())
ty('s_flex', 'struct { long a; char b[]; }', ('*a',))
ty('s_zl', 'struct { long a; int z[0]; }', ('*a',))
ty('s_e_l', 'struct { struct { } e; long a; }', ('*a',))
ty('s_l_z128', 'struct { long a; __int128 z[0]; }', ('*a',))
ty('s_c16_f128', 'struct { char x[16]; __int128 tail[]; }', ('*x',))
ty('s_c16_f128_pa16', 'struct __attribute__((packed, aligned(16))) { char x[16]; __int128 tail[]; }', ('*x',))
# unions
ty('u_lc12', 'union { long a; char c[12]; }', ('*c',))
ty('u_i128c', 'union { __int128 a; char c; }', ('*a',))
ty('u_fi', 'union { float f; int i; }')
ty('u_fd', 'union { float f; double d; }')
ty('u_ff', 'union { float a; float b; }')
ty('u_sf2', 'union { struct { float a, b; } s; float c[2]; }', ('*s.a', '*s.b', '*c'))
ty('u_df2', 'union { double d; float f[2]; }')
ty('u_lc_p', 'union __attribute__((packed)) { long a; char c; }')
# float members, not HFAs (and HFAs for contrast)
ty('s_fi', 'struct { float a; int b; }')
ty('s_dl', 'struct { double a; long b; }')
ty('s_f5', 'struct { float a, b, c, d, e; }')
ty('s_fd', 'struct { float a; double b; }', ('*a', '*b'))
ty('s_f3c', 'struct { float a[3]; char c; }', ('*a', '*c'))
ty('s_ff_a16', 'struct { float a, b; } __attribute__((aligned(16)))', ('*a', '*b'))
ty('s_f_bf0_f', 'struct { float a; int : 0; float b; }', ('*a', '*b'))
ty('s_f_e_f', 'struct { float a; struct { } e; float b; }', ('*a', '*b'))
ty('s_d_a16', 'struct { double a; } __attribute__((aligned(16)))', ('*a',))
ty('s_ldl', 'struct { long double a; long b; }')
ty('s_ff', 'struct { float a, b; }')
ty('s_d4', 'struct { double a[4]; }')
ty('s_d5', 'struct { double a[5]; }')
ty('s_ld', 'struct { long double a; }')
# bit-fields
ty('b_c_ul1_c', 'struct { char a; unsigned long : 1; char b; }', ('*a', '*b'))
ty('b_l3', 'struct { long a : 3; }', ('=a',))
ty('b_i128_3', 'struct { __int128 a : 3; }', ('=a',))
ty('b_la16_3', 'struct { long_a16 a : 3; }', ('=a',))
ty('b_i128_64_l', 'struct { __int128 a : 64; long b; }', ('=a', '*b'))
ty('b_c_l0_c', 'struct { char a; long : 0; char b; }', ('*a', '*b'))
ty('b_c_ul1', 'struct { char a; unsigned long : 1; }', ('*a',))
ty('b_c_i128_1u', 'struct { char a; __int128 : 1; }', ('*a',))
ty('s_l_ea16', 'struct { long a; struct { } __attribute__((aligned(16))) e; }', ('*a',))
ty('s_c_ea16', 'struct { char a; struct { } __attribute__((aligned(16))) e; }', ('*a',))

# ---- 17.0a addendum (plan revision 7) ----
# every packed/bit-field combination, between two chars
_UNITS = [('char', 'char'), ('short', 'short'), ('int', 'int'), ('long', 'long'), ('i128', '__int128'),
          ('la16', 'long_a16')]
for _pk in (False, True):
    for _kind in ('named', 'unnamed', 'zero'):
        for _un, _ut in _UNITS:
            _n = f"bx_{'p' if _pk else 'u'}_{_kind}_{_un}"
            _bf = {'named': f'{_ut} b : 3', 'unnamed': f'{_ut} : 3', 'zero': f'{_ut} : 0'}[_kind]
            _pre = 'struct __attribute__((packed))' if _pk else 'struct'
            ty(_n, f'{_pre} {{ char a; {_bf}; char c; }}', ('*a', '=b', '*c') if _kind == 'named' else ('*a', '*c'))
# a member _Alignas(16) next to a packed bit-field; a bit-field typedef over-alignment under packed, alone
ty('bx_p_named_c_m16', 'struct __attribute__((packed)) { char a; int b : 3; _Alignas(16) char c; }', ('*a', '=b', '*c'))
ty('bx_p_named_ul1', 'struct __attribute__((packed)) { char a; unsigned long b : 1; char c; }', ('*a', '=b', '*c'))
ty('bx_p_zero_ul', 'struct __attribute__((packed)) { char a; unsigned long : 0; char c; }', ('*a', '*c'))
ty('bx_p_la16_alone', 'struct __attribute__((packed)) { long_a16 b : 3; }', ('=b',))
ty('bx_p_la16_c', 'struct __attribute__((packed)) { char a; long_a16 b : 3; }', ('*a', '=b'))
# whole-aggregate alignment and HFAs: 1-4 float and double members, plain, aligned(8), aligned(16)
for _bt, _bn in (('float', 'f'), ('double', 'd')):
    for _k in (1, 2, 3, 4):
        _mem = ', '.join('abcd'[:_k])
        for _al in ('', '8', '16'):
            _n = f'h_{_bn}{_k}' + (f'_a{_al}' if _al else '')
            _body = f'struct {{ {_bt} {_mem}; }}' + (f' __attribute__((aligned({_al})))' if _al else '')
            ty(_n, _body, tuple('*' + c for c in 'abcd'[:_k]))
for _al in ('', '8', '16'):
    _sfx = f'_a{_al}' if _al else ''
    _attr = f' __attribute__((aligned({_al})))' if _al else ''
    ty(f'hu_sf2{_sfx}', f'union {{ struct {{ float a, b; }} s; float c[2]; }}{_attr}', ('*s.a', '*s.b', '*c'))
    ty(f'hu_f_f2{_sfx}', f'union {{ float a; float b[2]; }}{_attr}', ('*b',))
    ty(f'hu_d_f2{_sfx}', f'union {{ double d; float f[2]; }}{_attr}')
# size-0 members and HFAs (plan finding 15), and size-0 types (the zero-size rule)
ty('h_f_z0', 'struct { float f; float z[0]; }', ('*f',))
ty('h_f_flex', 'struct { float f; float z[]; }', ('*f',))
ty('h_d_z0', 'struct { double d; double z[0]; }', ('*d',))
ty('h_f_bf0_d', 'struct { float a; long : 0; float b; }', ('*a', '*b'))
ty('h_f_e16_f', 'struct { float a; struct { } __attribute__((aligned(16))) e; float b; }', ('*a', '*b'))
ty('z_bf0', 'struct { int : 0; }', ())
ty('z_lbf0', 'struct { long : 0; }', ())
ty('z_bf0_flex', 'struct { int : 0; char t[]; }', ())
ty('z_bf0_flex16', 'struct { int : 0; _Alignas(16) char t[]; }', ())
ty('z_e_e', 'struct { struct { } a; struct { } __attribute__((aligned(16))) b; }', ())
# _Alignas on a flexible member against an aggregate modifier (17.2's struct FX)
ty('s_fx', 'struct { char n; _Alignas(16) char tail[]; }', ('*n',))
ty('s_fx_w16', 'struct { char n; char tail[]; } __attribute__((aligned(16)))', ('*n',))
ty('s_l_fx16', 'struct { long a; _Alignas(16) char tail[]; }', ('*a',))
# __int128 bit-fields: named and unnamed, alone and after a char
ty('bi_named', 'struct { __int128 a : 3; }', ('=a',))
ty('bi_unnamed', 'struct { __int128 : 3; }', ())
ty('bi_c_named', 'struct { char c; __int128 a : 3; }', ('*c', '=a'))
ty('bi_c_unnamed', 'struct { char c; __int128 : 3; }', ('*c',))
ty('bi_named_65', 'struct { __int128 a : 65; }', ('=a',))
ty('bi_c_named_p', 'struct __attribute__((packed)) { char c; __int128 a : 3; }', ('*c', '=a'))

# ---- 17.2 review (Codex round 1) ----
# a typedef's alignment on a member, lowering (i128_a8) and raising (long_a16), packed and not;
# an array of an over-aligned element type
ty('s_c_i128a8', 'struct { char c; t_i128_a8 v; }', ('*c', '*v'))
ty('s_i128a8_1', 'struct { t_i128_a8 v; }', ('*v',))
ty('s_c_la16t', 'struct { char c; t_long_a16 v; }', ('*c', '*v'))
ty('s_c_la16t_p', 'struct __attribute__((packed)) { char c; t_long_a16 v; }', ('*c', '*v'))
ty('s_c_i128a8_p', 'struct __attribute__((packed)) { char c; t_i128_a8 v; }', ('*c', '*v'))
ty('s_c_i128a8_fx', 'struct { char c; t_i128_a8 tail[]; }', ('*c',))
# bit-fields of a typedef that lowers the alignment: a container of the type's size, at a
# multiple of the typedef's alignment (i128_a8 v : 100 after 72 bits fits at 72; long_a4 v : 40
# after 32 bits at 32), and the typedef's alignment for the aggregate
ty('bt_c_i128a8_65', 'struct { char c; t_i128_a8 v : 65; }')
ty('bt_c_i128a8_3', 'struct { char c; t_i128_a8 v : 3; }')
ty('bt_lc_i128a8_100', 'struct { long a; char c; t_i128_a8 v : 100; }')
ty('bt_i_la4_40', 'struct { int i; t_long_a4 v : 40; }')
ty('bt_c_la4_3', 'struct { char c; t_long_a4 v : 3; }')
ty('bt_c_la4_62', 'struct { char c; t_long_a4 v : 62; }')
ty('bt_c_i128a8_0', 'struct { char c; t_i128_a8 : 0; char d; }')
ty('bt_c_la4_0', 'struct { char c; t_long_a4 : 0; char d; }')
ty('bt_c_la4_u7', 'struct { char c; t_long_a4 : 7; char d; }')
ty('bt_p_c_i128a8_65', 'struct __attribute__((packed)) { char c; t_i128_a8 v : 65; }')
ty('bt_p_c_la4_0', 'struct __attribute__((packed)) { char c; t_long_a4 : 0; char d; }')
ty('bu_i128a8_65', 'union { t_i128_a8 v : 65; }')
ty('bu_c_la4_40', 'union { char c; t_long_a4 v : 40; }')
# arrays of a scalar typedef that lowers the alignment: the array has the typedef's alignment
ty('s_c_i128a8_arr2', 'struct { char c; t_i128_a8 a[2]; }')
ty('s_c_la4_arr3', 'struct { char c; t_long_a4 a[3]; }')
ty('s_arr_w16', 'struct { struct { long a; } __attribute__((aligned(16))) e[1]; }', ('*e[0].a',))

# Layout-only bit-field types: name -> (body, named bit-fields and members)
LB = [
    ('lb_c_i20', 'struct { char a; int b : 20; }', ['*a', '=b']),
    ('lb_i3_i30', 'struct { int a : 3; int b : 30; }', ['=a', '=b']),
    ('lb_c4_s10', 'struct { char a : 4; short b : 10; }', ['=a', '=b']),
    ('lb_c_i0_c', 'struct { char a; int : 0; char b; }', ['*a', '*b']),
    ('lb_c_i128_0_c', 'struct { char a; __int128 : 0; char b; }', ['*a', '*b']),
    ('lb_p_c_i20', 'struct __attribute__((packed)) { char a; int b : 20; }', ['*a', '=b']),
    ('lb_c_l7_c', 'struct { char a; long b : 7; char c; }', ['*a', '=b', '*c']),
    ('lb_u_c_l5u', 'union { char a; long : 5; }', ['*a']),
    ('lb_u_c_l5', 'union { char a; long b : 5; }', ['*a', '=b']),
    ('lb_s_l63u', 'struct { short a; long : 63; }', ['*a']),
    ('lb_c_i1u_c', 'struct { char a; int : 1; char b; }', ['*a', '*b']),
    ('lb_l33_l33', 'struct { long a : 33; long b : 33; }', ['=a', '=b']),
    ('lb_c3_i9', 'struct { char a[3]; int b : 9; }', ['*a', '=b']),
    ('lb_c_i128_1u', 'struct { char a; __int128 : 1; }', ['*a']),
    ('lb_c_la16_1u', 'struct { char a; long_a16 : 1; }', ['*a']),
    ('lb_c_s1u', 'struct { char a; short : 1; }', ['*a']),
    ('lb_c_ul1u_p', 'struct __attribute__((packed)) { char a; unsigned long : 1; char b; }', ['*a', '*b']),
    ('lb_i_c9', 'struct { int a : 9; char b; }', ['=a', '*b']),
]

def fieldnames(fields):
    return [f[1:] for f in fields if f[0] in '*=']

# ---- argument cases: (name, arg types, nnamed or None) ----
CASES = []
POS_TYPES = [t for t in T if t not in ('long',)]
for t in POS_TYPES:
    CASES.append((f'{t}.p0', [t, 'long'], None))
    CASES.append((f'{t}.p1', ['long', t, 'long'], None))
    CASES.append((f'{t}.p7', ['long'] * 7 + [t, 'long'], None))
    CASES.append((f'{t}.p8', ['long'] * 8 + ['int', t, 'long'], None))
CASES.append(('long.p8', ['long'] * 9, None))
# the plan review's empty-aligned cursor case: eight longs, a stacked int, a 16-aligned empty struct, then a long
CASES.append(('s_empty_a16.p8i', ['long'] * 8 + ['int', 's_empty_a16', 'long'], None))
CASES.append(('s_empty_a16.p7i', ['long'] * 7 + ['s_empty_a16', 'long', 'long'], None))
CASES.append(('s_empty_a16.p1x', ['long', 's_empty_a16', 'long'], None))
CASES.append(('s_empty.p8i', ['long'] * 8 + ['int', 's_empty', 'long'], None))
# narrow arguments on the stack, two in a row
CASES.append(('narrow.stack', ['long'] * 8 + ['schar', 'uchar', 'short', 'ushort', 'int', 'uint', 'bool', 'long'], None))
CASES.append(('narrow.regs', ['schar', 'uchar', 'short', 'ushort', 'int', 'uint', 'bool', 'char'], None))
# variadic: (named..., unnamed...)
VA_TYPES = ['bi_named', 'bi_unnamed', 'bi_c_named', 'bx_u_named_i128', 'bx_u_zero_i128', 'bx_p_named_la16', 'bx_u_named_la16', 'h_f2_a8', 'h_f2_a16', 'h_d1_a16', 'h_f_z0', 'h_f_flex', 'z_bf0', 'z_bf0_flex16', 's_fx', 's_fx_w16', 'b_c_i128_1u', 's_l_ea16', 'long', 'i128', 'i128_a8', 's_i128', 's_i128_pa16', 's_i128_p', 's_m16', 's_w16', 's_li', 's_3i',
            's_c9', 's_l3', 's_c17', 's_empty', 's_empty_a16', 'u_i128c', 's_fi', 's_dl', 'double', 's_ff',
            'b_la16_3', 'b_i128_3', 'b_l3', 's_l_z128', 's_cl_pa16', 's_m16_c', 'long_a16', 's_c16_f128',
            's_c16_f128_pa16', 's_d_a16', 'ldouble']
for t in VA_TYPES:
    CASES.append((f'va.{t}.n1', ['int', t, 'long'], 1))
    CASES.append((f'va.{t}.n7', ['long'] * 7 + [t, 'long'], 7))
    CASES.append((f'va.{t}.n8', ['long'] * 8 + [t, 'long'], 8))
    CASES.append((f'va.{t}.n1x', ['int', 'long', t, 'long'], 1))
CASES.append(('va.none.n1', ['int'], 1))
CASES.append(('va.none.n8', ['long'] * 8 + ['int'], 8))
CASES.append(('va.none.n9', ['long'] * 9 + ['int'], 9))
# a named 16-aligned composite on the stack after eight longs, then unnamed (17.7: stackOffset = 16)
CASES.append(('va.named_s_m16.n9', ['long'] * 8 + ['s_m16', 'long'], 9))
CASES.append(('va.named_i128.n9', ['long'] * 8 + ['i128', 'long'], 9))
# callees built with -mgeneral-regs-only (integer-only signature)
GRO = {'va.gro.n1': (['int', 'long', 'long'], 1), 'va.gro.n8': (['long'] * 8 + ['int', 'long'], 8)}
for k, (a, n) in GRO.items():
    CASES.append((k, a, n))

def decl_body(n):
    """The C type of `typedef ... t_n;` in types.h."""
    if n in T:
        b = T[n][0]
        return b.replace('long_a16 a', 'long_a16_t a').replace('{ long_a16 ', '{ long_a16_t ').replace('; long_a16 ', '; long_a16_t ')
    return next(b for m, b, _ in LB if m == n).replace('long_a16 ', 'long_a16_t ')

def hdr(f):
    f.write('/*\n * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.\n * Released under the Apache License 2.0; see LICENSE.\n */\n')

PRELUDE = '#include <stdarg.h>\n#include <string.h>\n#include "lib.h"\ntypedef long long_a16_t __attribute__((aligned(16)));\n'
ALL = list(T) + [n for n, _, _ in LB]
unknown = EXCLUDE - set(ALL)
if unknown:
    sys.exit(f'gen.py: --exclude names unknown types {sorted(unknown)}')
# The probed types each declaration names (t_i128_a8 and the like), and all those it needs, at
# any depth, in declaration order.
DEPS = {n: {m for m in ALL if m != n and re.search(r'\bt_' + m + r'\b', decl_body(n))} for n in ALL}
def needs(n):
    seen, todo = set(), list(DEPS[n])
    while todo:
        m = todo.pop()
        if m not in seen: seen.add(m); todo.extend(DEPS[m])
    return [m for m in ALL if m in seen]
# One declaration TU per type, for every type: the prelude of types.h, the typedefs of the
# probed types it needs, and its own.
os.makedirs(f'{OUT}/decl', exist_ok=True)
for n in ALL:
    with open(f'{OUT}/decl/{n}.c', 'w') as f:
        hdr(f); f.write(PRELUDE)
        for m in needs(n): f.write(f'typedef {decl_body(m)} t_{m};\n')
        f.write(f'typedef {decl_body(n)} t_{n};\n')
with open(f'{OUT}/decls.txt', 'w') as f:
    for n in ALL: f.write(n + '\n')

# Leave out the excluded types, the types that need one of them, and the cases that use any.
EXCLUDE |= {n for n in ALL if EXCLUDE & set(needs(n))}
for n in EXCLUDE: T.pop(n, None)
LB = [x for x in LB if x[0] not in EXCLUDE]
CASES = [c for c in CASES if not EXCLUDE & set(c[1])]
GRO = {k: v for k, v in GRO.items() if not EXCLUDE & set(v[0])}
RET_TYPES = [t for t in T]

def cid(s):
    return s.replace('.', '_')

with open(f'{OUT}/types.h', 'w') as f:
    hdr(f)
    f.write('#ifndef PROBE_TYPES_H\n#define PROBE_TYPES_H\n' + PRELUDE)
    for n in list(T) + [n for n, _, _ in LB]:
        f.write(f'typedef {decl_body(n)} t_{n};\n')
    f.write('#endif\n')

def mask_fn(n, fields):
    # the probe's buffers (the mask, the replayed values, the result buffer) hold MAXS bytes
    s = f'_Static_assert(sizeof(t_{n}) <= MAXS, "t_{n} is larger than the probe buffers (MAXS)");\n'
    s += f'static void mask_{n}(unsigned char *out) {{\n  t_{n} m; memset(&m, 0, sizeof m);\n'
    for fl in fields:
        if fl == '*': s += '  memset(&m, 0xff, sizeof m);\n'
        elif fl == 'b': s += '  m = 1;\n'
        elif fl[0] == '*': s += f'  memset(&m.{fl[1:]}, 0xff, sizeof m.{fl[1:]});\n'
        elif fl[0] == '=': s += f'  m.{fl[1:]} = -1;\n'
    s += '  memcpy(out, &m, sizeof m);\n}\n'
    return s

files = []
def tu(name, body):
    with open(f'{OUT}/{name}.c', 'w') as f:
        hdr(f); f.write('#include "types.h"\n'); f.write(body)
    files.append(name)

main = []
main.append('#include <stdio.h>\n#include <stdlib.h>\n')
for n, (b, fields, isint) in T.items():
    main.append(mask_fn(n, fields))

caselist = []
for k, (name, args, nnamed) in enumerate(CASES):
    c = cid(name)
    params = ', '.join(f'{t}' for t in args[:nnamed] if True) if nnamed is not None else ', '.join(args)
    if nnamed is not None:
        proto = ', '.join('t_' + t for t in args[:nnamed]) + ', ...'
    else:
        proto = ', '.join('t_' + t for t in args)
    # caller TU
    body = ''
    for i, t in enumerate(args):
        body += f't_{t} g_{c}_{i}_0, g_{c}_{i}_1;\n'
    body += f'extern void dump_{c}({proto}) __asm__("probe_dump");\n'
    body += f'__attribute__((noinline)) void caller_{c}(unsigned sel) {{\n  dump_{c}(' + \
        ', '.join(f'((sel >> {i}) & 1 ? g_{c}_{i}_1 : g_{c}_{i}_0)' for i in range(len(args))) + ');\n}\n'
    tu(f'a_{c}_caller', body)
    # callee TU
    named = args if nnamed is None else args[:nnamed]
    body = f'void callee_{c}(' + ', '.join(f't_{t} a{i}' for i, t in enumerate(named)) + \
        (', ...' if nnamed is not None else '') + ') {\n'
    if nnamed is not None:
        body += f'  va_list ap; va_start(ap, a{nnamed - 1}); memcpy(probe_va_snap, &ap, sizeof ap);\n'
    for i, t in enumerate(args):
        if i < len(named):
            body += f'  memcpy(probe_got[{i}], &a{i}, sizeof a{i});\n'
            if T[t][2]: body += f'  probe_gotw[{i}] = (long long)a{i};\n'
        else:
            body += f'  {{ t_{t} v = va_arg(ap, t_{t}); memcpy(probe_got[{i}], &v, sizeof v);'
            if T[t][2]: body += f' probe_gotw[{i}] = (long long)v;'
            body += ' }\n'
    if nnamed is not None: body += '  va_end(ap);\n'
    body += '}\n'
    tu(f'a_{c}_callee', body)
    # main part
    m = f'extern void caller_{c}(unsigned);\nextern void callee_{c}(void);\n'
    for i, t in enumerate(args):
        m += f'extern t_{t} g_{c}_{i}_0, g_{c}_{i}_1;\n'
    m += f'static void run_{c}(void) {{\n  static struct parg a[{len(args)}];\n'
    for i, t in enumerate(args):
        m += f'  a[{i}].type = "{t}"; a[{i}].g0 = &g_{c}_{i}_0; a[{i}].g1 = &g_{c}_{i}_1; a[{i}].size = sizeof(t_{t});\n'
        m += f'  mask_{t}(a[{i}].mask); a[{i}].isint = {1 if T[t][2] else 0}; a[{i}].isbool = {1 if T[t][1] == ('b',) else 0}; probe_init_val(&a[{i}], {k * 31 + i});\n'
        if T[t][2]: m += f'  a[{i}].w0 = (long long)g_{c}_{i}_0; a[{i}].w1 = (long long)g_{c}_{i}_1;\n'
    m += f'  probe_arg_case("{name}", {len(args)}, a, caller_{c}, (void *)callee_{c}, {nnamed if nnamed is not None else -1});\n}}\n'
    main.append(m)
    caselist.append((name, f'run_{c}', 'gro' if name in GRO else ''))

for k, t in enumerate(RET_TYPES):
    c = cid('ret.' + t); name = 'ret.' + t
    body = f't_{t} gr_{c}_0, gr_{c}_1;\nt_{t} ret_{c}(unsigned sel) {{ return sel ? gr_{c}_1 : gr_{c}_0; }}\n'
    tu(f'r_{c}_callee', body)
    body = f'extern t_{t} fakeret_{c}(void) __asm__("probe_fakeret");\n'
    body += f'__attribute__((noinline)) void rcaller_{c}(void) {{\n  t_{t} r = fakeret_{c}();\n  memcpy(probe_got[0], &r, sizeof r);\n'
    if T[t][2]: body += '  probe_gotw[0] = (long long)r;\n'
    body += '}\n'
    tu(f'r_{c}_caller', body)
    m = f'extern t_{t} gr_{c}_0, gr_{c}_1;\nextern void ret_{c}(void);\nextern void rcaller_{c}(void);\n'
    m += f'static void run_{c}(void) {{\n  static struct parg a;\n  a.type = "{t}"; a.g0 = &gr_{c}_0; a.g1 = &gr_{c}_1; a.size = sizeof(t_{t});\n'
    m += f'  mask_{t}(a.mask); a.isint = {1 if T[t][2] else 0}; a.isbool = {1 if T[t][1] == ('b',) else 0}; probe_init_val(&a, {9000 + k});\n'
    if T[t][2]: m += f'  a.w0 = (long long)gr_{c}_0; a.w1 = (long long)gr_{c}_1;\n'
    m += f'  probe_ret_case("{name}", &a, (void *)ret_{c}, rcaller_{c});\n}}\n'
    main.append(m)
    caselist.append((name, f'run_{c}', ''))

# layout
lay = 'static void run_layout(void) {\n  unsigned char mk[64]; char hex[200];\n'
layout_items = []
def layrow(n, fields):
    s = f'  probe_row("layout", "{n}", "sizeof", "%zu", sizeof(t_{n}));\n'
    s += f'  probe_row("layout", "{n}", "alignof", "%zu", _Alignof(t_{n}));\n'
    layout_items.extend([(n, 'sizeof'), (n, 'alignof')])
    for fl in fields:
        layout_items.append((n, ('offsetof.' if fl[0] == '*' else 'bits.') + fl[1:]))
        if fl[0] == '*':
            s += f'  probe_row("layout", "{n}", "offsetof.{fl[1:]}", "%zu", offsetof(t_{n}, {fl[1:]}));\n'
        elif fl[0] == '=':
            s += (f'  {{ t_{n} m; memset(&m, 0, sizeof m); m.{fl[1:]} = -1; memcpy(mk, &m, sizeof m);\n'
                  f'    hex[0] = 0; for (size_t i = 0; i < sizeof m; i++) sprintf(hex + 2 * i, "%02x", mk[i]);\n'
                  f'    probe_row("layout", "{n}", "bits.{fl[1:]}", "%s", hex); }}\n')
    return s
# Every named member is probed, whatever the value masks above use.
for n, (b, fields, _) in T.items():
    lay += layrow(n, members_of(b))
for n, b, fields in LB:
    lay += layrow(n, members_of(b))
lay += '  probe_row("layout", "va_list", "sizeof", "%zu", sizeof(va_list));\n'
lay += '  probe_row("layout", "va_list", "alignof", "%zu", _Alignof(va_list));\n'
layout_items.extend([('va_list', 'sizeof'), ('va_list', 'alignof')])
for fld in ['__stack', '__gr_top', '__vr_top', '__gr_offs', '__vr_offs']:
    layout_items.append(('va_list', f'offsetof.{fld}'))
    lay += f'  probe_row("layout", "va_list", "offsetof.{fld}", "%zu", offsetof(__builtin_va_list, {fld}));\n'
lay += '}\n'
main.append(lay)
caselist.insert(0, ('layout', 'run_layout', ''))

tab = 'static const struct { const char *name; void (*fn)(void); } cases[] = {\n'
for name, fn, _ in caselist:
    tab += f'  {{"{name}", {fn}}},\n'
tab += '};\n'
main.append(tab)
main.append('''int main(int argc, char **argv) {
  setvbuf(stdout, NULL, _IOLBF, 0);
  for (size_t i = 0; i < sizeof cases / sizeof cases[0]; i++) {
    int want = argc < 2;
    for (int k = 1; k < argc; k++) if (!strcmp(argv[k], cases[i].name)) want = 1;
    if (want) cases[i].fn();
  }
  return 0;
}
''')
with open(f'{OUT}/main.c', 'w') as f:
    hdr(f); f.write('#include "types.h"\n#include <stddef.h>\n'); f.write(''.join(main))
with open(f'{OUT}/tus.txt', 'w') as f:
    for n in files:
        f.write(n + (' gro' if any(n.startswith('a_' + cid(g) + '_callee') for g in GRO) else ' -') + '\n')
with open(f'{OUT}/cases.txt', 'w') as f:
    for name, _, _ in caselist:
        f.write(name + '\n')
# The mask fields of every type (mask_fn), for c2lean.py, which carries them into the Lean table:
# the type, a tab, and the fields separated by spaces.
with open(f'{OUT}/masks.txt', 'w') as f:
    for n, (_, fields, _) in T.items():
        f.write(n + '\t' + ' '.join(fields) + '\n')
# The rows the probe must print, whatever their values, for scripts/check-abi-tsv.py: probe,
# case and item. Every `layout` row, every argument's `arg` row and every case's `callee` row,
# the `va` facts of each variadic case, and each result's `ret` and `retcaller` rows. (The
# rows of argcopy, argext, retext and retx0 depend on where the value went, those of psabi and
# asm on what the compiler printed or emitted, and vaaddr is a diagnostic.)
VA_FACTS = ['__stack-E', '__gr_offs', '__vr_offs', '__gr_top%16', '__vr_top%16']
with open(f'{OUT}/expected-rows.tsv', 'w') as f:
    for n, item in layout_items:
        f.write(f'layout\t{n}\t{item}\n')
    for name, args, nnamed in CASES:
        for i, t in enumerate(args):
            unnamed = ':unnamed' if nnamed is not None and i >= nnamed else ''
            f.write(f'arg\t{name}\t{i}:{t}{unnamed}\n')
        f.write(f'callee\t{name}\t-\n')
        if nnamed is not None:
            for item in VA_FACTS:
                f.write(f'va\t{name}\t{item}\n')
    for t in RET_TYPES:
        f.write(f'ret\tret.{t}\t{t}\n')
        f.write(f'retcaller\tret.{t}\t{t}\n')
