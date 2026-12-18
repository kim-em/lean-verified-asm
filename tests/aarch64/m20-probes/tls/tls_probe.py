# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Milestone 20, step 20.0: the TLS probes. Run by tls/run.sh, which documents the interface.
# Everything here is black-box: inputs are written, assembled, linked and run, and the outputs
# (relocations, words, dynamic tags, run results) are read back with readelf and objdump.
#
# Probes (the plan's 20.0 TLS list):
#   relocs      relocation numbers and addends of every TLS operator (AAELF64)
#   firstbyte   the TPREL of the executable's first TLS byte, run, for several alignments
#   weakover    Codex counterexample 1: a weak TLS definition overridden by a strong one
#   gcsect      Codex counterexample 2: preceding .tbss removed by --gc-sections
#   le24        ld's diagnostic at TPREL = 2^24 (hi12), and 2^24 - 1, with and without addend
#   relax       the relaxation matrix (LE/IE/TLSDESC x symbol class x link mode), exact words
#   slots       retained GOT slots in -shared: dynamic symbol index and addend
#   statictls   DF_STATIC_TLS
#   lazy        DT_TLSDESC_PLT / DT_TLSDESC_GOT under -z lazy and -z now
#   stack       the TLSDESC resolver's stack use below sp, static and dynamic TLS, run
import os
import re
import shlex
import subprocess
import sys
from pathlib import Path

OUT = Path(sys.argv[1]) / 'tls'
WORK = OUT / 'work'
WORK.mkdir(parents=True, exist_ok=True)
EXEC = shlex.split(os.environ.get('LXA_EXEC', ''))
CONFIG = os.environ.get('LXA_M20_CONFIG') or ('cross' if EXEC else 'native')
EXTRA = os.environ.get('LXA_M20_EXTRA_BIN', '').split()
RUN_TIMEOUT = 120

rows = []
log = open(OUT / 'log.txt', 'w')


def row(probe, cfg, result, expected, verdict):
    rows.append((probe, cfg, result, expected, verdict))
    print(f'{verdict:11} {probe} [{cfg}] {result}', file=log, flush=True)


def sh(argv, cwd=WORK, env=None, timeout=300):
    """Run argv; return (returncode, combined output)."""
    e = dict(os.environ)
    if env:
        e.update(env)
    try:
        p = subprocess.run(argv, cwd=cwd, env=e, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, timeout=timeout)
        out = p.stdout
        rc = p.returncode
    except subprocess.TimeoutExpired as x:
        out = (x.stdout or b'').decode() if isinstance(x.stdout, bytes) else (x.stdout or '')
        rc = 'timeout'
    print(f'$ {" ".join(map(str, argv))}\n{out}[rc={rc}]', file=log, flush=True)
    return rc, out


def run(argv, env=None):
    return sh(['timeout', str(RUN_TIMEOUT)] + EXEC + argv, env=env, timeout=RUN_TIMEOUT + 30)


def write(name, text):
    p = WORK / name
    p.write_text(text)
    return p


# ---- binutils sets ------------------------------------------------------------------------

class Bin:
    def __init__(self, d):
        self.d = d
        self.tool = lambda t: (str(Path(d) / t) if d else t)
        rc, out = sh([self.tool('as'), '--version'])
        m = re.search(r'(\d+\.\d+(\.\d+)?)', out.splitlines()[0] if out else '')
        self.ver = m.group(1) if m else '?'
        self.name = f'{CONFIG}/as-{self.ver}' if d else CONFIG


def bin_sets():
    sets = [Bin(None)]
    for d in EXTRA:
        b = Bin(d)
        b.name = f'{CONFIG}+extra-binutils-{b.ver}'
        sets.append(b)
    return sets


def assemble(b, name, src):
    write(name + '.s', src)
    return sh([b.tool('as'), '-o', name + '.o', name + '.s'])


def readelf_relocs(b, f):
    """List of (section, type number, type name, sym index, sym name, addend)."""
    rc, out = sh([b.tool('readelf'), '-rW', f])
    res, sec = [], None
    for line in out.splitlines():
        m = re.match(r"Relocation section '([^']+)'", line)
        if m:
            sec = m.group(1)
            continue
        m = re.match(r'^\s*([0-9a-f]+)\s+([0-9a-f]+)\s+(R_\S+)\s*(.*)$', line)
        if not m:
            continue
        info = int(m.group(2), 16)
        rest = m.group(4).strip()
        name, add = '', 0
        m2 = re.match(r'^([0-9a-f]+)\s+(\S+)\s*([+-])\s*([0-9a-f]+)$', rest)
        if m2:
            name = m2.group(2)
            add = int(m2.group(4), 16) * (1 if m2.group(3) == '+' else -1)
        elif re.match(r'^[0-9a-f]+$', rest):
            add = int(rest, 16)
        elif rest:
            name = rest
        res.append((sec, info & 0xffffffff, m.group(3), info >> 32, name, add))
    return res


def disasm(b, f):
    """{function: [(word hex, mnemonic, operands)]} from objdump -d."""
    rc, out = sh([b.tool('objdump'), '-d', '-z', f])
    funcs, cur = {}, None
    for line in out.splitlines():
        m = re.match(r'^[0-9a-f]+ <([^>]+)>:$', line)
        if m:
            cur = m.group(1)
            funcs[cur] = []
            continue
        m = re.match(r'^\s*[0-9a-f]+:\s+([0-9a-f]{8})\s+(\S+)\s*(.*)$', line)
        if m and cur is not None:
            funcs[cur].append((m.group(1), m.group(2), m.group(3).split('//')[0].strip()))
    return funcs


def dyntags(b, f):
    rc, out = sh([b.tool('readelf'), '-dW', f])
    tags = {}
    for line in out.splitlines():
        m = re.match(r'^\s*0x[0-9a-f]+\s+\((\S+)\)\s+(.*)$', line)
        if m:
            tags.setdefault(m.group(1), []).append(m.group(2).strip())
    return tags


def pt_tls(b, f):
    """(p_vaddr, p_memsz, p_align) of PT_TLS, or None."""
    rc, out = sh([b.tool('readelf'), '-lW', f])
    for line in out.splitlines():
        t = line.split()
        if t and t[0] == 'TLS':
            return int(t[2], 16), int(t[5], 16), int(t[7], 16)
    return None


def imm_of(op):
    m = re.search(r'#(0x[0-9a-f]+|\d+)', op)
    return int(m.group(1), 0) if m else 0


def le_value(insns):
    """TPREL encoded in a local-exec or relaxed sequence (add hi/lo, or movz/movk)."""
    v, seen = 0, False
    for w, mn, op in insns:
        if mn == 'add' and '#' in op and op.count(',') >= 2 and 'x' in op:
            s = imm_of(op)
            if 'lsl #12' in op:
                s <<= 12
            v += s
            seen = True
        elif mn in ('movz', 'mov') and '#' in op:
            sh_ = re.search(r'lsl #(\d+)', op)
            v = imm_of(op) << (int(sh_.group(1)) if sh_ else 0)
            seen = True
        elif mn == 'movk':
            sh_ = re.search(r'lsl #(\d+)', op)
            k = int(sh_.group(1)) if sh_ else 0
            v = (v & ~(0xffff << k)) | (imm_of(op) << k)
            seen = True
    return v if seen else None


# ---- sequences ----------------------------------------------------------------------------

def seq_le(s, rd='x0', fn='acc'):
    return f'''\t.globl {fn}\n\t.type {fn},%function\n{fn}:
\tmrs {rd}, tpidr_el0
\tadd {rd}, {rd}, #:tprel_hi12:{s}, lsl #12
\tadd {rd}, {rd}, #:tprel_lo12_nc:{s}
\tret
\t.size {fn}, .-{fn}
'''


def seq_ie(s, fn='acc'):
    return f'''\t.globl {fn}\n\t.type {fn},%function\n{fn}:
\tadrp x1, :gottprel:{s}
\tldr x1, [x1, #:gottprel_lo12:{s}]
\tmrs x0, tpidr_el0
\tadd x0, x0, x1
\tret
\t.size {fn}, .-{fn}
'''


def seq_desc(s, fn='acc'):
    return f'''\t.globl {fn}\n\t.type {fn},%function\n{fn}:
\tstp x29, x30, [sp, #-16]!
\tadrp x0, :tlsdesc:{s}
\tldr x1, [x0, #:tlsdesc_lo12:{s}]
\tadd x0, x0, #:tlsdesc_lo12:{s}
\t.tlsdesccall {s}
\tblr x1
\tmrs x1, tpidr_el0
\tadd x0, x0, x1
\tldp x29, x30, [sp], #16
\tret
\t.size {fn}, .-{fn}
'''


# Return TPREL(sym + add) itself: x0 = 0 + hi12 + lo12.
def seq_tprel(s, fn):
    return f'''\t.globl {fn}\n\t.type {fn},%function\n{fn}:
\tmov x0, #0
\tadd x0, x0, #:tprel_hi12:{s}, lsl #12
\tadd x0, x0, #:tprel_lo12_nc:{s}
\tret
\t.size {fn}, .-{fn}
'''


def shape(insns):
    return ','.join(mn for w, mn, op in insns if mn not in ('stp', 'ldp', 'ret'))


def words(insns):
    return ' '.join(f'{w}:{mn}' for w, mn, op in insns if mn not in ('stp', 'ldp', 'ret'))


# ---- relocs -------------------------------------------------------------------------------

RELOC_EXPECT = [
    ('add x0, x0, #:tprel_hi12:v, lsl #12', 549, 0),
    ('add x0, x0, #:tprel_lo12_nc:v', 551, 0),
    ('add x0, x0, #:tprel_hi12:v+0x10, lsl #12', 549, 0x10),
    ('add x0, x0, #:tprel_lo12_nc:v+0x10', 551, 0x10),
    ('add x0, x0, #:tprel_hi12:v+0x123456, lsl #12', 549, 0x123456),
    ('add x0, x0, #:tprel_lo12_nc:v+0x123456', 551, 0x123456),
    ('adrp x1, :gottprel:v', 541, 0),
    ('ldr x1, [x1, #:gottprel_lo12:v]', 542, 0),
    ('adrp x0, :tlsdesc:v', 562, 0),
    ('ldr x1, [x0, #:tlsdesc_lo12:v]', 563, 0),
    ('add x0, x0, #:tlsdesc_lo12:v', 564, 0),
    ('.tlsdesccall v\n\tblr x1', 569, 0),
]
# Forms outside the plan's table, recorded only.
RELOC_INFO = [
    'add x0, x0, #:tprel_hi12:v-0x10, lsl #12',
    'add x0, x0, #:tprel_lo12_nc:v-0x10',
    'adrp x1, :gottprel:v+8',
    'ldr x1, [x1, #:gottprel_lo12:v+8]',
    'adrp x0, :tlsdesc:v+8',
    'add x0, x0, #:tlsdesc_lo12:v+8',
    'add x0, x0, #:tprel_lo12:v',
    'add x0, x0, #:tprel_hi12:v',
]


def probe_relocs(b):
    for i, (ins, num, add) in enumerate(RELOC_EXPECT):
        nm = f'reloc{i}'
        rc, out = assemble(b, nm, f'\t.text\n\t{ins}\n')
        exp = f'type {num}, addend {add:#x}'
        if rc != 0:
            row('relocs', b.name, f'{ins!r}: as refused: {out.strip()[:200]}', exp, 'CONTRADICTS')
            continue
        rs = readelf_relocs(b, nm + '.o')
        got = '; '.join(f'type {t} {n}, sym {s}, addend {a:#x}' for _, t, n, _, s, a in rs)
        ok = len(rs) == 1 and rs[0][1] == num and rs[0][5] == add and rs[0][4] == 'v'
        row('relocs', b.name, f'{ins!r}: {got}', exp, 'OK' if ok else 'CONTRADICTS')
    for i, ins in enumerate(RELOC_INFO):
        nm = f'relocx{i}'
        rc, out = assemble(b, nm, f'\t.text\n\t{ins}\n')
        if rc != 0:
            res = f'{ins!r}: as refused: ' + ' | '.join(
                l.split('Error: ')[-1] for l in out.strip().splitlines() if 'Error' in l)[:200]
        else:
            rs = readelf_relocs(b, nm + '.o')
            res = f'{ins!r}: ' + '; '.join(f'type {t} {n}, addend {a:#x}'
                                           for _, t, n, _, s, a in rs)
        row('relocs-extra', b.name, res, '(not in the plan; recorded)', 'INFO')


# ---- ld-only TPREL probes -----------------------------------------------------------------

def link_exe(b, name, objs, extra=()):
    return sh([b.tool('ld'), '-o', name, '-e', 'acc', *extra, *objs])


def le_tprel_of(b, exe, fn='acc'):
    f = disasm(b, exe)
    return le_value(f.get(fn, [])), f.get(fn, [])


def probe_weakover(b):
    # Unit A: a weak definition of w at offset 0 of its own .tdata, and a local-exec reference.
    # Unit B: a strong w after PAD bytes. The unit-A bound is 16 + 0 + 0 = 16.
    a = '\t.section .tdata,"awT",%progbits\n\t.p2align 3\n\t.weak w\n\t.type w,%object\nw:\t.quad 1\n' \
        '\t.text\n' + seq_le('w')
    assemble(b, 'wo_a', a)
    for pad, kind in ((0x100, 'tdata'), (0x1000000, 'tbss')):
        flags = '"awT",%progbits' if kind == 'tdata' else '"awT",%nobits'
        fill = f'\t.zero {pad}\n'
        bsrc = (f'\t.section .{kind},{flags}\n\t.p2align 3\npad:\n{fill}'
                f'\t.globl w\n\t.type w,%object\nw:\t' + ('.quad 2\n' if kind == 'tdata' else '.zero 8\n'))
        assemble(b, f'wo_b{pad:x}', bsrc)
        rc, out = link_exe(b, f'wo_{pad:x}', ['wo_a.o', f'wo_b{pad:x}.o'])
        if rc == 0:
            v, _ = le_tprel_of(b, f'wo_{pad:x}')
            res = f'pad {pad:#x}: ld accepts; final TPREL(w) = {v:#x} (unit A bound 0x10)'
        else:
            msg = ' | '.join(l for l in out.splitlines() if 'relocation' in l or 'error' in l.lower())
            res = f'pad {pad:#x}: ld refuses: {msg[:300]}'
        exp = ('in range, TPREL far from the unit bound' if pad < 0x1000000
               else 'out of range although the unit bound is 16: ld diagnoses')
        row('weakover', b.name, res, exp, 'INFO')


def probe_gcsect(b):
    src = ('\t.section .tbss.pad,"awT",%nobits\n\t.p2align 3\npad:\t.zero 0x1000000\n'
           '\t.section .tbss.v,"awT",%nobits\n\t.p2align 3\nv:\t.zero 8\n'
           '\t.section .text.acc,"ax",%progbits\n' + seq_le('v'))
    assemble(b, 'gc', src)
    for flags, tag in (((), 'no --gc-sections'), (('--gc-sections',), '--gc-sections')):
        rc, out = link_exe(b, 'gc_' + ('y' if flags else 'n'), ['gc.o'], flags)
        if rc == 0:
            v, _ = le_tprel_of(b, 'gc_' + ('y' if flags else 'n'))
            res = f'{tag}: ld accepts; TPREL(v) = {v:#x}'
        else:
            msg = ' | '.join(l for l in out.splitlines() if 'relocation' in l or 'error' in l.lower())
            res = f'{tag}: ld refuses: {msg[:300]}'
        exp = 'refused (TPREL 0x1000010)' if not flags else 'accepted, TPREL 0x10'
        ok = (rc != 0) if not flags else (rc == 0)
        row('gcsect', b.name, res, exp, 'OK' if ok else 'CONTRADICTS')


def probe_le24(b):
    cases = [  # (pad, addend, expected TPREL)
        ((1 << 24) - 17, 0, (1 << 24) - 1),
        ((1 << 24) - 16, 0, 1 << 24),
        ((1 << 24) - 17, 1, 1 << 24),
        ((1 << 24) - 18, 1, (1 << 24) - 1),
    ]
    for pad, add, tp in cases:
        sym = f'v+{add}' if add else 'v'
        src = (f'\t.section .tbss,"awT",%nobits\n\t.p2align 0\npad:\t.zero {pad}\nv:\t.zero 2\n'
               '\t.text\n' + seq_le(sym))
        nm = f'le24_{pad:x}_{add}'
        assemble(b, nm, src)
        rc, out = link_exe(b, nm, [nm + '.o'])
        if rc == 0:
            v, _ = le_tprel_of(b, nm)
            tls = pt_tls(b, nm)
            res = f'TPREL({sym}) = {tp:#x}: ld accepts; encoded {v:#x}; PT_TLS {tls}'
        else:
            msg = ' | '.join(l.strip() for l in out.splitlines() if l.strip())
            res = f'TPREL({sym}) = {tp:#x}: ld refuses: {msg[:400]}'
        exp = 'accepted' if tp < (1 << 24) else 'refused (hi12 check 0 <= X < 2^24, addend-inclusive)'
        ok = (rc == 0) == (tp < (1 << 24))
        row('le24', b.name, res, exp, 'OK' if ok else 'CONTRADICTS')


# ---- relaxation matrix, slots, DF_STATIC_TLS, lazy ----------------------------------------

DEFS = ('\t.section .tdata,"awT",%progbits\n\t.p2align 3\n'
        '\t.type lv,%object\nlv:\t.quad 0x11\n\t.size lv,8\n'
        '\t.quad 0\n'
        '\t.globl gv\n\t.type gv,%object\ngv:\t.quad 0x22\n\t.size gv,8\n'
        '\t.weak uw\n\t.text\n')
LIB = ('\t.section .tdata,"awT",%progbits\n\t.p2align 3\n'
       '\t.globl dv\n\t.type dv,%object\ndv:\t.quad 0x33\n\t.size dv,8\n'
       '\t.text\n\t.globl libf\n\t.type libf,%function\nlibf:\tret\n')
MODES = {
    'exe-nopie': ['-e', 'acc'],
    'exe-pie': ['-pie', '-e', 'acc'],
    'shared': ['-shared'],
}


def classify(seq, sh_):
    table = {
        'mrs,add,add': 'LE',
        'adrp,ldr,mrs,add': 'IE (kept)',
        'movz,movk,mrs,add': 'IE->LE (movz/movk)',
        'mov,movk,mrs,add': 'IE->LE (movz/movk)',
        'adrp,ldr,add,blr,mrs,add': 'TLSDESC (kept)',
        'adrp,ldr,nop,nop,mrs,add': 'TLSDESC->IE',
        'movz,movk,nop,nop,mrs,add': 'TLSDESC->LE',
        'mov,movk,nop,nop,mrs,add': 'TLSDESC->LE',
    }
    return table.get(sh_, f'other ({sh_})')


def plan_expect(seq, sym, mode, ie_alongside):
    """The plan's finding 8 and its TLS models, as an expectation (or None: no claim)."""
    exe = mode.startswith('exe')
    if seq == 'le':
        # The plan's pic model never emits local-exec, and it says nothing of what ld does
        # with one in -shared: no claim.
        if mode == 'shared':
            return None
        return 'LE' if sym in ('lv', 'gv') else None
    if seq == 'ie':
        if exe and sym in ('lv', 'gv'):
            return 'IE->LE (movz/movk)'
        if exe and sym == 'dv':
            return 'IE (kept)'
        if mode == 'shared':
            return 'IE (kept)'
        return None
    if sym == 'ue' and exe:
        return None
    if seq == 'desc':
        if exe and sym in ('lv', 'gv'):
            return 'TLSDESC->LE'
        if mode == 'exe-pie' and sym == 'dv':
            return 'TLSDESC->IE'
        if exe and sym == 'dv':
            return 'TLSDESC->IE'
        if mode == 'shared':
            if sym == 'ue':
                # "keeps descriptors in -shared (except alongside an IE access, or for an
                # undefined symbol)": the exception is read as relaxed to IE.
                return 'TLSDESC->IE'
            if sym == 'uw':
                return None
            if ie_alongside:
                return 'TLSDESC->IE'
            return 'TLSDESC (kept)'
    return None


def probe_relax(b):
    assemble(b, 'lib', LIB)
    rc, out = sh([b.tool('ld'), '-shared', '-soname', 'libtlsp.so', '-o', 'libtlsp.so', 'lib.o'])
    if rc != 0:
        row('relax', b.name, 'cannot link the DSO: ' + out[:200], '', 'INFO')
        return
    for seq, gen in (('le', seq_le), ('ie', seq_ie), ('desc', seq_desc)):
        for sym in ('lv', 'gv', 'dv', 'uw', 'ue'):
            for mode, flags in list(MODES.items()) + [('shared+IE', ['-shared'])]:
                if mode == 'shared+IE' and seq != 'desc':
                    continue
                ie = mode == 'shared+IE'
                nm = f'rx_{seq}_{sym}_{mode.replace("+", "_")}'
                src = (DEFS + ('\t.globl ue\n' if sym == 'ue' else '') + gen(sym)
                       + (seq_ie(sym, fn='ie_alongside') if ie else ''))
                rc, out = assemble(b, nm, src)
                if rc != 0:
                    row('relax', b.name, f'{seq} {sym} {mode}: as refused', '', 'INFO')
                    continue
                rc, out = sh([b.tool('ld'), '-o', nm, *flags, nm + '.o', 'libtlsp.so'])
                exp = plan_expect(seq, sym, 'shared' if ie else mode, ie)
                if rc != 0:
                    msg = ' | '.join(l.strip() for l in out.splitlines() if l.strip())[:300]
                    res = f'{seq} {sym} {mode}: ld refuses: {msg}'
                    got = 'refused'
                else:
                    f = disasm(b, nm)
                    insns = f.get('acc', [])
                    got = classify(seq, shape(insns))
                    tp = le_value(insns) if 'LE' in got else None
                    dyn = [(n, s, a) for sec, t, n, si, s, a in readelf_relocs(b, nm)
                           if 'TLS' in n]
                    res = (f'{seq} {sym} {mode}: {got}; words {words(insns)}'
                           + (f'; TPREL {tp:#x}' if tp is not None else '')
                           + (f'; dyn {dyn}' if dyn else ''))
                    (OUT / 'relax').mkdir(exist_ok=True)
                if exp is None:
                    verdict = 'INFO'
                else:
                    verdict = 'OK' if got == exp else 'CONTRADICTS'
                row('relax', b.name, res, exp or '(no claim in the plan)', verdict)


def probe_slots(b):
    # -shared, local TLS symbol lv accessed by IE and by TLSDESC: the retained slots.
    for seq, gen in (('ie', seq_ie), ('desc', seq_desc)):
        nm = f'slot_{seq}'
        assemble(b, nm, DEFS + gen('lv'))
        rc, out = sh([b.tool('ld'), '-shared', '-o', nm + '.so', nm + '.o'])
        if rc != 0:
            row('slots', b.name, f'{seq} lv: ld refuses: {out[:200]}', '', 'CONTRADICTS')
            continue
        dyn = [(t, n, si, a) for sec, t, n, si, s, a in readelf_relocs(b, nm + '.so')
               if 'TLS' in n]
        # lv is at offset 0 of .tdata, gv at 16; so TPREL slot addend 0 and the symbol index 0.
        ok = bool(dyn) and all(si == 0 for t, n, si, a in dyn) and all(a == 0 for *_, a in dyn)
        res = f'{seq} lv (offset 0 in the module TLS block): ' + '; '.join(
            f'{n} ({t}) symidx {si} addend {a:#x}' for t, n, si, a in dyn)
        row('slots', b.name, res, 'dynamic symbol index 0, the offset as the addend',
            'OK' if ok else 'CONTRADICTS')
    # A local at a nonzero offset: put a second local after gv.
    src = DEFS.replace('\t.weak uw', '\t.type lw,%object\nlw:\t.quad 0x44\n\t.weak uw') + seq_ie('lw') + seq_desc('lw', fn='acc2')
    assemble(b, 'slot_off', src)
    rc, out = sh([b.tool('ld'), '-shared', '-o', 'slot_off.so', 'slot_off.o'])
    if rc == 0:
        rs = [(t, n, si, a) for sec, t, n, si, s, a in readelf_relocs(b, 'slot_off.so') if 'TLS' in n]
        ok = bool(rs) and all(si == 0 and a == 0x18 for t, n, si, a in rs)
        row('slots', b.name, 'IE and TLSDESC on lw (offset 0x18): ' + '; '.join(
            f'{n} ({t}) symidx {si} addend {a:#x}' for t, n, si, a in rs),
            'dynamic symbol index 0, addend 0x18', 'OK' if ok else 'CONTRADICTS')


def probe_statictls(b):
    for seq, gen in (('ie', seq_ie), ('desc', seq_desc)):
        nm = f'st_{seq}'
        assemble(b, nm, DEFS + gen('gv'))
        rc, out = sh([b.tool('ld'), '-shared', '-o', nm + '.so', nm + '.o'])
        if rc != 0:
            row('statictls', b.name, f'{seq}: ld refuses', '', 'INFO')
            continue
        tags = dyntags(b, nm + '.so')
        flags = ' '.join(tags.get('FLAGS', []))
        has = 'STATIC_TLS' in flags
        # The plan lists DF_STATIC_TLS as a probe item but makes no claim; SYSVABI64 says a
        # shared library containing initial-exec TLS must have it set.
        exp = ('SYSVABI64: set (initial-exec in a shared library); plan: no claim'
               if seq == 'ie' else 'clear')
        row('statictls', b.name, f'ld -shared with {seq} on gv: FLAGS = {flags or "(none)"}; '
            f'DF_STATIC_TLS {"set" if has else "clear"}', exp, 'INFO')


def probe_lazy(b):
    assemble(b, 'lz', DEFS + seq_desc('gv') + seq_desc('dv', fn='acc2'))
    for z in ('lazy', 'now'):
        rc, out = sh([b.tool('ld'), '-shared', '-z', z, '-o', f'lz_{z}.so', 'lz.o', 'libtlsp.so'])
        if rc != 0:
            row('lazy', b.name, f'-z {z}: ld refuses', '', 'INFO')
            continue
        tags = dyntags(b, f'lz_{z}.so')
        t = {k: v for k, v in tags.items() if 'TLSDESC' in k or k in ('FLAGS', 'FLAGS_1', 'BIND_NOW', 'PLTGOT', 'JMPREL')}
        rel = [(n, sec) for sec, tn, n, si, s, a in readelf_relocs(b, f'lz_{z}.so') if 'TLSDESC' in n]
        res = f'-z {z}: tags {t}; TLSDESC relocs {sorted(set(rel))}'
        exp = 'DT_TLSDESC_PLT/GOT present' if z == 'lazy' else 'no lazy TLSDESC tags'
        has = 'TLSDESC_PLT' in tags
        ok = has == (z == 'lazy')
        row('lazy', b.name, res, exp, 'OK' if ok else 'CONTRADICTS')


# ---- runs (PATH toolchain only) -----------------------------------------------------------

DRIVER_FIRST = r'''
#include <stdio.h>
extern long tprel_first(void);
int main(void) {
  char *tp;
  __asm__ volatile("mrs %0, tpidr_el0" : "=r"(tp));
  long off = tprel_first();
  printf("%ld %d\n", off, tp[off] == 0x5a);
  return 0;
}
'''


def probe_firstbyte():
    write('first.c', DRIVER_FIRST)
    b = Bin(None)
    for k in (0, 3, 4, 5, 6, 12):
        src = (f'\t.section .tdata,"awT",%progbits\n\t.p2align {k}\n\t.globl first\nfirst:\t.byte 0x5a\n'
               '\t.text\n' + seq_tprel('first', 'tprel_first'))
        nm = f'first{k}'
        write(nm + '.s', src)
        for mode in ('-no-pie', '-pie', '-static'):
            exe = f'{nm}{mode}'
            pie = ['-fPIE'] if mode == '-pie' else []
            rc, out = sh(['gcc', *pie, mode, '-o', exe, 'first.c', nm + '.s'])
            if rc != 0:
                row('firstbyte', CONFIG, f'align 2^{k} {mode}: build failed: {out[:200]}', '', 'INFO')
                continue
            tls = pt_tls(b, exe)
            rc, out = run(['./' + exe])
            vals = out.split()
            if rc != 0 or len(vals) < 2:
                row('firstbyte', CONFIG, f'align 2^{k} {mode}: run failed rc={rc}: {out[:200]}',
                    '', 'INFO')
                continue
            off, hit = int(vals[0]), vals[1] == '1'
            vaddr, memsz, align = tls
            # SYSVABI64: TPREL of segment offset o is 16 + PADsize + o,
            # PADsize = (p_vaddr - 16) mod p_align.
            rc2, symout = sh(['readelf', '-sW', exe])
            o = None
            for line in symout.splitlines():
                t = line.split()
                if len(t) >= 8 and t[7] == 'first' and t[3] == 'TLS':
                    o = int(t[1], 16)
            model = 16 + ((vaddr - 16) % align) + (o or 0)
            bound = 16 + 0
            ok = hit and off == model and off >= bound
            res = (f'align 2^{k} {mode}: TPREL(first) = {off}, byte read back {hit}, '
                   f'PT_TLS vaddr {vaddr:#x} align {align}, sym offset {o}; SYSVABI64 model {model}')
            row('firstbyte', CONFIG, res,
                'the ABI model value, and >= 16 + offset in its own section (tprelNote bound)',
                'OK' if ok else 'CONTRADICTS')


def probe_statictls_gcc():
    write('ie.c', '__thread int x __attribute__((tls_model("initial-exec")));\n'
          'int f(void) { return x; }\n')
    rc, out = sh(['gcc', '-shared', '-fPIC', '-o', 'ie_gcc.so', 'ie.c'])
    if rc != 0:
        row('statictls', CONFIG, f'gcc -shared initial-exec: build failed {out[:200]}', '', 'INFO')
        return
    tags = dyntags(Bin(None), 'ie_gcc.so')
    flags = ' '.join(tags.get('FLAGS', []))
    rel = [n for sec, t, n, si, s, a in readelf_relocs(Bin(None), 'ie_gcc.so') if 'TLS' in n]
    row('statictls', CONFIG, f'gcc -shared -fPIC, tls_model("initial-exec"): relocs {rel}; FLAGS = '
        f'{flags or "(none)"}; DF_STATIC_TLS {"set" if "STATIC_TLS" in flags else "clear"}',
        'SYSVABI64: set; plan: no claim', 'INFO')


def probe_le24_run():
    # The in-range edge, run: TPREL = 2^24 - 1, read and write the byte there.
    b = Bin(None)
    pad = (1 << 24) - 17
    src = (f'\t.section .tbss,"awT",%nobits\n\t.p2align 0\npad:\t.zero {pad}\n\t.globl v\nv:\t.zero 1\n'
           '\t.text\n' + seq_tprel('v', 'tprel_first'))
    write('le24run.s', src)
    drv = DRIVER_FIRST.replace('tp[off] == 0x5a', '(tp[off] = 0x5a, tp[off] == 0x5a)')
    write('le24run.c', drv)
    rc, out = sh(['gcc', '-no-pie', '-o', 'le24run', 'le24run.c', 'le24run.s'])
    if rc != 0:
        row('le24-run', CONFIG, f'build failed: {out[:300]}', '', 'INFO')
        return
    rc, out = run(['./le24run'])
    exp = f'{(1 << 24) - 1} 1'
    row('le24-run', CONFIG, f'TPREL(v) at the edge: run rc={rc} output {out.strip()!r}; PT_TLS {pt_tls(b, "le24run")}',
        exp, 'OK' if (rc == 0 and out.split()[:2] == exp.split()) else 'CONTRADICTS')


def probe_weakover_run():
    b = Bin(None)
    a = ('\t.section .tdata,"awT",%progbits\n\t.p2align 3\n\t.weak w\n\t.type w,%object\nw:\t.quad 1\n'
         '\t.text\n' + seq_tprel('w', 'tprel_first'))
    bb = ('\t.section .tdata,"awT",%progbits\n\t.p2align 3\npad:\t.zero 0x100\n'
          '\t.globl w\n\t.type w,%object\nw:\t.quad 0x5a\n')
    write('wor_a.s', a)
    write('wor_b.s', bb)
    rc, out = sh(['gcc', '-no-pie', '-o', 'wor', 'first.c', 'wor_a.s', 'wor_b.s'])
    if rc != 0:
        row('weakover-run', CONFIG, f'build failed: {out[:300]}', '', 'INFO')
        return
    rc, out = run(['./wor'])
    row('weakover-run', CONFIG,
        f'weak w (unit A, offset 0) overridden by strong w after 0x100 bytes: output {out.strip()!r} '
        f'(TPREL, strong value read back)', 'TPREL 0x118 = 280, not the unit A bound 16',
        'OK' if out.split()[:2] == ['280', '1'] else 'CONTRADICTS')


STACK_LIB = r'''
	.section .tbss,"awT",%nobits
	.p2align 4
	.globl {var}
	.type {var},%object
{var}:	.zero {size}
	.size {var},{size}
	.text
	.globl {fn}
	.type {fn},%function
// {fn}(depth, out): out[0] = TPREL of {var}, out[1] = deepest byte written below sp by the
// descriptor call (0 if none), out[2]/out[3] = the descriptor's resolver word before/after.
{fn}:
	stp x29, x30, [sp, #-48]!
	mov x29, sp
	stp x19, x20, [sp, #16]
	str x21, [sp, #32]
	mov x19, x1
	mov x20, x0
	adrp x21, :tlsdesc:{var}
	add x21, x21, #:tlsdesc_lo12:{var}
	ldr x6, [x21]
	str x6, [x19, #16]
	mov x2, sp
	sub x3, x2, x20
	mov x4, #0xa5a5
	movk x4, #0xa5a5, lsl #16
	movk x4, #0xa5a5, lsl #32
	movk x4, #0xa5a5, lsl #48
1:	cmp x3, x2
	b.hs 2f
	str x4, [x3], #8
	b 1b
2:	adrp x0, :tlsdesc:{var}
	ldr x1, [x0, #:tlsdesc_lo12:{var}]
	add x0, x0, #:tlsdesc_lo12:{var}
	.tlsdesccall {var}
	blr x1
	str x0, [x19]
	mov x2, sp
	sub x3, x2, x20
3:	cmp x3, x2
	b.hs 4f
	ldrb w6, [x3]
	cmp w6, #0xa5
	b.ne 4f
	add x3, x3, #1
	b 3b
4:	sub x3, x2, x3
	str x3, [x19, #8]
	ldr x6, [x21]
	str x6, [x19, #24]
	ldr x21, [sp, #32]
	ldp x19, x20, [sp, #16]
	ldp x29, x30, [sp], #48
	ret
	.size {fn}, .-{fn}
'''

STACK_DRV = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
typedef void (*probe_t)(long, uint64_t *);
extern void probe_static(long, uint64_t *);
#define DEPTH (64 * 1024)
static const char *where(uint64_t a) {
  static char buf[256];
  Dl_info i;
  if (a && dladdr((void *)a, &i) && i.dli_fname) {
    const char *b = strrchr(i.dli_fname, '/');
    snprintf(buf, sizeof buf, "%s+%#lx(%s)", b ? b + 1 : i.dli_fname,
             (unsigned long)(a - (uint64_t)i.dli_fbase), i.dli_sname ? i.dli_sname : "?");
  } else snprintf(buf, sizeof buf, "%#lx", (unsigned long)a);
  return buf;
}
static void one(const char *mod, const char *when, probe_t p) {
  uint64_t o[4] = {0};
  p(DEPTH, o);
  char before[256];
  snprintf(before, sizeof before, "%s", where(o[2]));
  printf("%s\t%s\toffset=%ld\tdepth=%lu\tresolver_before=%s\tresolver_after=%s\n", mod, when,
         (long)o[0], (unsigned long)o[1], before, where(o[3]));
  fflush(stdout);
}
static probe_t P[3];
static const char *N[3] = {"static", "dlopen-small", "dlopen-1MiB"};
static void *thr(void *x) {
  for (int k = 0; k < 3; k++) if (P[k]) { one(N[k], "thread-first", P[k]); one(N[k], "thread-second", P[k]); }
  return 0;
}
int main(int argc, char **argv) {
  P[0] = probe_static;
  const char *libs[2] = {argv[1], argv[2]};
  const char *syms[2] = {"probe_dyn", "probe_big"};
  for (int k = 0; k < 2; k++) {
    void *h = dlopen(libs[k], RTLD_NOW);
    if (!h) { printf("%s\tdlopen failed: %s\n", N[k + 1], dlerror()); continue; }
    P[k + 1] = (probe_t)dlsym(h, syms[k]);
  }
  for (int k = 0; k < 3; k++) if (P[k]) { one(N[k], "main-first", P[k]); one(N[k], "main-second", P[k]); }
  pthread_t t;
  pthread_create(&t, 0, thr, 0);
  pthread_join(t, 0);
  return 0;
}
'''


def probe_stack():
    lib = STACK_LIB
    for z in ('lazy', 'now'):
        ok = True
        for fn, var, size, so in (('probe_static', 'tv_static', 16, f'libst_{z}.so'),
                                  ('probe_dyn', 'tv_dyn', 16, f'libdyn_{z}.so'),
                                  ('probe_big', 'tv_big', 1 << 20, f'libbig_{z}.so')):
            write(f'{fn}.s', lib.format(fn=fn, var=var, size=size))
            rc, out = sh(['gcc', '-shared', '-o', so, f'{fn}.s', f'-Wl,-z,{z}',
                          f'-Wl,-soname,{so}'])
            if rc != 0:
                row('stack', CONFIG, f'-z {z}: cannot build {so}: {out[:300]}', '', 'INFO')
                ok = False
        if not ok:
            continue
        write('stack.c', STACK_DRV)
        exe = f'stack_{z}'
        rc, out = sh(['gcc', '-fPIE', '-pie', '-o', exe, 'stack.c', f'./libst_{z}.so', '-ldl', '-lpthread',
                      f'-Wl,-rpath,{WORK}', '-Wl,--no-as-needed', f'-Wl,-z,{z}'])
        if rc != 0:
            row('stack', CONFIG, f'-z {z}: cannot build the driver: {out[:300]}', '', 'INFO')
            continue
        for env, tag in (({}, ''), ({'LD_BIND_NOW': '1'}, ' LD_BIND_NOW=1')):
            if z == 'now' and env:
                continue
            rc, out = run([f'./{exe}', str(WORK / f'libdyn_{z}.so'), str(WORK / f'libbig_{z}.so')],
                          env=env)
            (OUT / f'stack_{z}{tag.strip().replace("=", "")}.txt').write_text(out)
            lines = [l for l in out.splitlines() if '\t' in l]
            if rc != 0 or not lines:
                row('stack', CONFIG, f'-z {z}{tag}: run failed rc={rc}: {out[:300]}', '', 'INFO')
                continue
            deepest = 0
            for l in lines:
                m = re.search(r'depth=(\d+)', l)
                if m:
                    deepest = max(deepest, int(m.group(1)))
                row('stack', CONFIG, f'-z {z}{tag}: ' + l.replace('\t', ' '),
                    '(the plan names no figure: input to generalDynamic_runs StackFree n)', 'INFO')
            row('stack-max', CONFIG, f'-z {z}{tag}: deepest byte written below sp = {deepest}',
                '(no plan figure)', 'INFO')


def main():
    sets = bin_sets()
    for b in sets:
        probe_relocs(b)
        probe_weakover(b)
        probe_gcsect(b)
        probe_le24(b)
        probe_relax(b)
        probe_slots(b)
        probe_statictls(b)
        probe_lazy(b)
    probe_firstbyte()
    probe_statictls_gcc()
    probe_le24_run()
    probe_weakover_run()
    probe_stack()
    with open(OUT / 'summary.tsv', 'w') as f:
        f.write('probe\tconfig\tresult\texpected\tverdict\n')
        for r in rows:
            f.write('\t'.join(str(x).replace('\t', ' ').replace('\n', ' ') for x in r) + '\n')
    n = {}
    for r in rows:
        n[r[4]] = n.get(r[4], 0) + 1
    print(f'tls: {len(rows)} rows: ' + ', '.join(f'{k} {v}' for k, v in sorted(n.items())))
    print(f'tls: summary in {OUT / "summary.tsv"}')


main()
