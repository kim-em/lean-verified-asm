#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The AArch64 jump-table harness's ELF and input checks (tests/aarch64/jump-harness.sh).

    jump_check.py tables ELF INVENTORY CASES on|off OBJDUMP
    jump_check.py inputs INVENTORY LOG [K1,K2,...]
    jump_check.py entry ELF TABLE ENTRY VALUE
    jump_check.py poke ELF OUT TABLE ENTRY DELTA
    jump_check.py swap ELF OUT TABLE ENTRY1 ENTRY2
    jump_check.py retarget ELF OUT rela|relr|relr-bitmap TABLE

`tables` reads every jump table of the linked ELF itself: its own small ELF64 reader finds each
switch's table `.LJT<k>`, the label `.LJTE<k>` after its last entry, its function `lx_sw<k>` and
the labels of its cases `.Lc<k>_<j>` and default `.Ld<k>` in the symbol table (the objects are
assembled with `as -L` and linked with `--discard-none`, so the `.L` symbols are there), reads
each entry word from the table's bytes and takes its target, the table's address plus the
sign-extended word, as the dispatch does. Nothing is read from the generator's programs: the
inventory gives each table's length and the case map (CASES, `sw=K cases=J1,J2,...`: the
switch's entries that are cases, the others holes) the label each entry must reach. It checks:

  [symbol]   each `.LJT<k>`, `.LJTE<k>` and `lx_sw<k>` exactly once, the function with a size,
             no other `.LJT` symbol, and each label an entry must reach exactly once;
  [section]  each table 4-aligned, in `.rodata`, allocated, neither writable nor executable,
             and inside it;
  [length]   each table exactly 4 * n bytes (`.LJTE<k>` - `.LJT<k>`, n from the inventory),
             every table, the last included; consecutive tables adjacent, in switch order;
  [range]    each target 4-aligned and inside its switch's function, in an executable section;
  [target]   entry j's target is the address of `.Lc<k>_<j>` if j is a case, else of `.Ld<k>`;
  [targets]  each table's distinct targets: one per case and one for the default if there is a
             hole;
  [decode]   objdump disassembles an instruction at every target (not data: a `.word` or
             `.inst` line, or `(bad)`, is no instruction);
  [no-pad]   (on) each target's instruction is `bti j`, by both decoders;
  [pad]      (off) no target's instruction is `bti j`, by either decoder;
  [decoder]  the two decoders agree on every instruction objdump disassembles in an executable
             section: a hand-written bit check (`bti j` is HINT #36, the word 0xd503249f: Arm ARM,
             "BTI": HINT with CRm = 0b0100, op2 = 0b100) and `OBJDUMP -d`;
  [dynrel]   no dynamic relocation applies to a byte of a table: every relocation the loader
             reads, from the dynamic section (DT_RELA, DT_REL, DT_JMPREL and DT_RELR, the
             packed relative relocations, decoded) and from every allocated relocation section
             (SHT_RELA, SHT_REL, SHT_RELR), each taken to write the 8 bytes at its offset; a
             relocation format it cannot read (Android's packed ones, an entry size other than
             the ELF64 one) is itself a failure.

It prints one `FAIL [class] ...` line per failure and a summary, and exits 1 on any failure.

`inputs` checks a driver log (driver.c) against the inventory, switch by switch, from the
indices and flags the calls were entered with: a bounds-checked switch of n entries called once
at each index of [0, n) and at 34 indices out of range, the first 18 exactly the fixed list
(driver.c, computed here from n) and the 16 random ones distinct, out of range and not fixed; an
unchecked one at each of the 16 n pairs of an index in range and an NZCV value, once, and never
out of range; every NZCV value entered with; and the registers of x0-x29 that changed including
the index and scratch registers (x0 excepted: a switch may return its index) and no other but
x0.

`entry` checks that entry ENTRY of table TABLE holds VALUE (a signed decimal); `poke` writes a
copy of ELF with that entry's word changed by DELTA, `swap` one with two entries exchanged, and
`retarget` one whose first DT_RELA relocation, or first DT_RELR address, is moved onto table
TABLE, or (relr-bitmap) whose DT_RELR table is an address off the tables and a bitmap selecting
TABLE's first word, found only through PT_DYNAMIC (the script's negative controls). `inputs`
with switch numbers checks those switches only."""
import re
import struct
import subprocess
import sys

SHT_SYMTAB, SHT_RELA, SHT_NOBITS, SHT_REL, SHT_RELR = 2, 4, 8, 9, 19
# Android's packed relocation sections (SHT_ANDROID_REL, _RELA, _RELR), which this reader refuses.
SHT_PACKED = {0x60000001: 'SHT_ANDROID_REL', 0x60000002: 'SHT_ANDROID_RELA',
              0x6fffff00: 'SHT_ANDROID_RELR'}
SHF_WRITE, SHF_ALLOC, SHF_EXEC = 1, 2, 4
PT_LOAD, PT_DYNAMIC = 1, 2
DT_NULL, DT_PLTRELSZ, DT_RELA, DT_RELASZ, DT_RELAENT = 0, 2, 7, 8, 9
DT_REL, DT_RELSZ, DT_RELENT, DT_PLTREL, DT_JMPREL = 17, 18, 19, 20, 23
DT_RELRSZ, DT_RELR, DT_RELRENT = 35, 36, 37
DT_PACKED = {0x6000000f: 'DT_ANDROID_REL', 0x60000010: 'DT_ANDROID_RELSZ',
             0x60000011: 'DT_ANDROID_RELA', 0x60000012: 'DT_ANDROID_RELASZ',
             0x6fffe000: 'DT_ANDROID_RELR', 0x6fffe001: 'DT_ANDROID_RELRSZ',
             0x6fffe003: 'DT_ANDROID_RELRENT', 0x6fffe005: 'DT_ANDROID_RELRCOUNT'}
BTI_J = 0xd503249f
M64 = (1 << 64) - 1


class Elf:
    def __init__(self, path):
        self.path = path
        self.b = open(path, 'rb').read()
        b = self.b
        if b[:4] != b'\x7fELF' or b[4] != 2 or b[5] != 1:
            raise SystemExit(f'{path}: not a little-endian ELF64 file')
        (self.machine,) = struct.unpack_from('<H', b, 0x12)
        if self.machine != 183:
            raise SystemExit(f'{path}: e_machine {self.machine}, not AArch64 (183)')
        phoff, shoff = struct.unpack_from('<QQ', b, 0x20)
        phentsize, phnum, shentsize, shnum, shstrndx = struct.unpack_from('<HHHHH', b, 0x36)
        self.phdrs = []
        for i in range(phnum):
            f = struct.unpack_from('<IIQQQQQQ', b, phoff + i * phentsize)
            self.phdrs.append(dict(type=f[0], flags=f[1], off=f[2], vaddr=f[3], filesz=f[5],
                                   memsz=f[6]))
        self.secs = []
        for i in range(shnum):
            f = struct.unpack_from('<IIQQQQIIQQ', b, shoff + i * shentsize)
            self.secs.append(dict(name=f[0], type=f[1], flags=f[2], addr=f[3], off=f[4], size=f[5],
                                  link=f[6], info=f[7], align=f[8], entsize=f[9]))
        strtab = self.secs[shstrndx]
        for s in self.secs:
            s['name'] = self.cstr(strtab['off'] + s['name'])
        self.syms = []
        for s in self.secs:
            if s['type'] != SHT_SYMTAB:
                continue
            st = self.secs[s['link']]
            for o in range(s['off'], s['off'] + s['size'], 24):
                name, info, other, shndx, value, size = struct.unpack_from('<IBBHQQ', b, o)
                self.syms.append(dict(name=self.cstr(st['off'] + name), type=info & 15,
                                      bind=info >> 4, shndx=shndx, value=value, size=size))

    def cstr(self, o):
        return self.b[o:self.b.index(b'\0', o)].decode()

    def sec_at(self, addr, n=1):
        for s in self.secs:
            if s['flags'] & SHF_ALLOC and s['type'] != SHT_NOBITS and \
                    s['addr'] <= addr and addr + n <= s['addr'] + s['size']:
                return s
        return None

    def off_of(self, addr, n):
        s = self.sec_at(addr, n)
        return None if s is None else s['off'] + addr - s['addr']

    def word(self, addr):
        o = self.off_of(addr, 4)
        return None if o is None else struct.unpack_from('<I', self.b, o)[0]

    def load_off(self, addr, n):
        """The file offset of the n bytes at addr, as the loader maps them (a PT_LOAD's file
        bytes), or None."""
        for p in self.phdrs:
            if p['type'] == PT_LOAD and p['vaddr'] <= addr and addr + n <= p['vaddr'] + p['filesz']:
                return p['off'] + addr - p['vaddr']
        return None

    def dynamic(self):
        """The dynamic section's entries, (tag, value) up to DT_NULL, from PT_DYNAMIC."""
        out = []
        for p in self.phdrs:
            if p['type'] != PT_DYNAMIC:
                continue
            for o in range(p['off'], p['off'] + p['filesz'], 16):
                tag, val = struct.unpack_from('<qQ', self.b, o)
                if tag == DT_NULL:
                    break
                out.append((tag, val))
        return out

    def relocs(self):
        """Every relocation the loader can apply, as (where it comes from, offset), and the
        failures: the formats this reader cannot read."""
        out, bad = [], []

        def table(src, off, size, ent, fmt):
            if off is None or size % ent:
                bad.append(f'{src}: {size} bytes at file offset {off}, not ELF64 entries of {ent}')
                return
            if fmt == 'relr':
                where = 0
                for o in range(off, off + size, 8):
                    w, = struct.unpack_from('<Q', self.b, o)
                    if w & 1 == 0:
                        out.append((src, w))
                        where = w + 8
                    else:
                        for i in range(1, 64):
                            if w >> i & 1:
                                out.append((src, where + 8 * (i - 1)))
                        where += 8 * 63
            else:
                for o in range(off, off + size, ent):
                    out.append((src, struct.unpack_from('<Q', self.b, o)[0]))

        d = self.dynamic()
        tags = dict(d)
        for t, _ in d:
            if t in DT_PACKED:
                bad.append(f'the dynamic section has {DT_PACKED[t]}, a format not read here')
        for addr_t, size_t, ent_t, ent, fmt, name in (
                (DT_RELA, DT_RELASZ, DT_RELAENT, 24, 'rela', 'DT_RELA'),
                (DT_REL, DT_RELSZ, DT_RELENT, 16, 'rel', 'DT_REL'),
                (DT_RELR, DT_RELRSZ, DT_RELRENT, 8, 'relr', 'DT_RELR')):
            if addr_t in tags or size_t in tags:
                if ent_t in tags and tags[ent_t] != ent:
                    bad.append(f'{name}: entries of {tags[ent_t]} bytes, not {ent}')
                    continue
                size = tags.get(size_t, 0)
                table(name, self.load_off(tags.get(addr_t, 0), size), size, ent, fmt)
        if DT_JMPREL in tags or DT_PLTRELSZ in tags:
            kind = tags.get(DT_PLTREL)
            if kind not in (DT_RELA, DT_REL):
                bad.append(f'DT_JMPREL with DT_PLTREL {kind}, neither DT_RELA nor DT_REL')
            else:
                size = tags.get(DT_PLTRELSZ, 0)
                table('DT_JMPREL', self.load_off(tags.get(DT_JMPREL, 0), size), size,
                      24 if kind == DT_RELA else 16, 'rela' if kind == DT_RELA else 'rel')
        for s in self.secs:
            if s['type'] in SHT_PACKED:
                bad.append(f'section {s["name"]} is {SHT_PACKED[s["type"]]}, a format not read here')
            elif s['type'] in (SHT_RELA, SHT_REL, SHT_RELR) and s['flags'] & SHF_ALLOC:
                ent, fmt = {SHT_RELA: (24, 'rela'), SHT_REL: (16, 'rel'),
                            SHT_RELR: (8, 'relr')}[s['type']]
                table(f'section {s["name"]}', s['off'], s['size'], ent, fmt)
        return out, bad


def sext32(w):
    return w - (1 << 32) if w & 0x80000000 else w


def fields(line):
    return dict(x.split('=', 1) for x in line.split() if '=' in x)


def inventory(path):
    sws = []
    for line in open(path):
        f = fields(line)
        sws.append(dict(k=int(f['sw']), n=int(f['n']), holes=int(f['holes']),
                        checked=f['kind'] == 'checked', idx=int(f['idx']), tmp=int(f['tmp'])))
    if [w['k'] for w in sws] != list(range(len(sws))):
        raise SystemExit(f'{path}: the switches are not numbered 0 to {len(sws) - 1} in order')
    return sws


def case_map(path, sws):
    cs = {}
    for line in open(path):
        f = fields(line)
        k = int(f['sw'])
        if k in cs:
            raise SystemExit(f'{path}: switch {k} twice')
        cs[k] = {int(j) for j in f['cases'].split(',') if j}
    for w in sws:
        k, n = w['k'], w['n']
        if k not in cs or not all(0 <= j < n for j in cs[k]) or n - len(cs[k]) != w['holes']:
            raise SystemExit(f'{path}: switch {k}: cases {sorted(cs.get(k, []))}, not those of '
                             f'{n} entries with {w["holes"]} holes')
    if set(cs) != {w['k'] for w in sws}:
        raise SystemExit(f'{path}: switches {sorted(set(cs))}, not the inventory\'s')
    return cs


def objdump_insns(objdump, path):
    """Every instruction objdump disassembles: address -> its text, whitespace normalised. A line
    that is not an instruction is not one: data (`.word`, `.byte`, ...: objdump prints `.inst` for
    an encoding it cannot decode, and a directive for data its mapping symbols mark), `(bad)`, and
    an empty one; such an address has no instruction."""
    out = subprocess.run([objdump, '-d', '--no-show-raw-insn', path], capture_output=True,
                         text=True, check=True).stdout
    insns = {}
    for line in out.splitlines():
        m = re.match(r'^\s*([0-9a-f]+):\t(.*)$', line)
        if m:
            t = ' '.join(m.group(2).split('//')[0].split())
            if t and not t.startswith('.') and not t.startswith('(bad)') and '<unknown>' not in t:
                insns[int(m.group(1), 16)] = t
    return insns


def find(e, name, fails):
    s = [x for x in e.syms if x['name'] == name]
    if len(s) != 1:
        fails.append(('symbol', f'{len(s)} symbols {name}, expected 1'))
        return None
    return s[0]


def tables(path, inv, cases, mode, objdump):
    e = Elf(path)
    sws = inventory(inv)
    cmap = case_map(cases, sws)
    fails = []
    insns = objdump_insns(objdump, path)
    # The decoders agree on every disassembled instruction of an executable section.
    ndec = 0
    for a, t in insns.items():
        s = e.sec_at(a, 4)
        if s is None or not s['flags'] & SHF_EXEC:
            continue
        w = e.word(a)
        ndec += 1
        if (w == BTI_J) != (t == 'bti j'):
            fails.append(('decoder', f'{a:#x}: word {w:#010x}, objdump "{t}"'))
    known = {f'.LJT{w["k"]}' for w in sws} | {f'.LJTE{w["k"]}' for w in sws}
    for x in e.syms:
        if x['name'].startswith('.LJT') and x['name'] not in known:
            fails.append(('symbol', f'an unexpected table symbol {x["name"]}'))
    rel, relbad = e.relocs()
    for m in relbad:
        fails.append(('dynrel', m))
    placed = []
    nent = npads = ntargets = 0
    for w in sws:
        k, n, holes = w['k'], w['n'], w['holes']
        t = find(e, f'.LJT{k}', fails)
        te = find(e, f'.LJTE{k}', fails)
        f = find(e, f'lx_sw{k}', fails)
        if t is None or te is None or f is None:
            continue
        if f['size'] == 0:
            fails.append(('symbol', f'lx_sw{k} has no size'))
        base = t['value']
        if te['value'] - base != 4 * n:
            fails.append(('length', f'.LJT{k}: {te["value"] - base} bytes to .LJTE{k}, not 4 * {n}'))
        s = e.sec_at(base, 4 * n)
        if base % 4 or s is None or s['name'] != '.rodata' or s['flags'] & (SHF_WRITE | SHF_EXEC) \
                or not s['flags'] & SHF_ALLOC:
            fails.append(('section', f'.LJT{k} at {base:#x}: {n} entries not 4-aligned in a '
                          f'read-only .rodata (in {s["name"] if s else "no section"})'))
            continue
        placed.append((k, base, n))
        labels = {}
        for j in sorted(cmap[k]) + ([None] if holes else []):
            name = f'.Lc{k}_{j}' if j is not None else f'.Ld{k}'
            sym = find(e, name, fails)
            labels[j] = None if sym is None else (name, sym['value'])
        targets = set()
        for j in range(n):
            nent += 1
            wd = e.word(base + 4 * j)
            tgt = (base + sext32(wd)) % (1 << 64)
            targets.add(tgt)
            ts = e.sec_at(tgt, 4)
            if tgt % 4 or not (f['value'] <= tgt < f['value'] + f['size']) or ts is None or \
                    not ts['flags'] & SHF_EXEC:
                fails.append(('range', f'.LJT{k}[{j}] = {sext32(wd)}: target {tgt:#x} not an aligned '
                              f'instruction of lx_sw{k} [{f["value"]:#x}, {f["value"] + f["size"]:#x})'))
                continue
            lab = labels.get(j if j in cmap[k] else None)
            if lab is not None and tgt != lab[1]:
                fails.append(('target', f'.LJT{k}[{j}]: target {tgt:#x}, not {lab[0]} at '
                              f'{lab[1]:#x}'))
            if tgt not in insns:
                fails.append(('decode', f'.LJT{k}[{j}]: objdump decodes no instruction at {tgt:#x}'))
                continue
            bit = e.word(tgt) == BTI_J
            od = insns[tgt] == 'bti j'
            if bit and od:
                npads += 1
            if mode == 'on' and not (bit and od):
                fails.append(('no-pad', f'.LJT{k}[{j}]: target {tgt:#x} is not bti j (word '
                              f'{e.word(tgt):#010x}, objdump "{insns[tgt]}")'))
            if mode == 'off' and (bit or od):
                fails.append(('pad', f'.LJT{k}[{j}]: target {tgt:#x} is bti j under Bti.off'))
        want = (n - holes) + (1 if holes else 0)
        ntargets += len(targets)
        if len(targets) != want:
            fails.append(('targets', f'.LJT{k}: {len(targets)} distinct targets, expected {want}'))
    # Each relocation (the dynamic section and the sections list the same ones) once, with the
    # tables whose bytes it writes.
    where = {}
    for src, r in rel:
        where.setdefault(r, set()).add(src)
    for r in sorted(where):
        on = [f'.LJT{k}' for k, base, n in placed if r < base + 4 * n and base < r + 8]
        if on:
            fails.append(('dynrel', f'a relocation at {r:#x} ({", ".join(sorted(where[r]))}) '
                          f'writes {", ".join(on)}'))
    placed.sort(key=lambda x: x[1])
    if [k for k, _, _ in placed] != sorted(k for k, _, _ in placed):
        fails.append(('length', 'the tables are not in the order of the switches'))
    for (k, a, n), (k2, a2, _) in zip(placed, placed[1:]):
        if a2 - a != 4 * n:
            fails.append(('length', f'.LJT{k2} is {a2 - a} bytes after .LJT{k}, not 4 * {n}'))
    for c, m in fails:
        print(f'FAIL [{c}] {path}: {m}')
    srcs = sorted({src for src, _ in rel})
    if not fails:
        print(f'jump_check: {path}: {len(sws)} tables, {nent} entries ({ntargets} distinct targets, '
              f'each its case\'s or the default\'s label in its function; {npads} of them bti j by '
              f'the bit check and objdump), {ndec} instructions decoded alike, {len(where)} '
              f'relocations read ({", ".join(srcs) or "none"}), none on a table')
    return 1 if fails else 0


def fixed_oob(n):
    """driver.c's 18 fixed indices out of range, as unsigned 64-bit values."""
    return [x & M64 for x in (n, n + 1, n + 2, 2 * n + 1, 2**31 - 1, 2**31, 2**32 - 1, 2**32,
                              2**32 + n - 1, 2**63 - 1, -1, -2, -n, -2**31, -2**32,
                              -2**32 + n - 1, -2**63, -2**63 + n - 1)]


def inputs(inv, log, only=None):
    sws = inventory(inv)
    if only is not None:
        sws = [w for w in sws if w['k'] in only]
    got, oob, fails = {}, {}, []
    for line in open(log):
        if line.startswith('inputs ') or line.startswith('oob '):
            f = fields(line)
            k = int(f['sw'])
            d = got if line.startswith('inputs ') else oob
            if k in d:
                fails.append(f'switch {k}: a second "{line.split()[0]}" line')
            d[k] = f
    for w in sws:
        k, n = w['k'], w['n']
        if k not in got or k not in oob:
            fails.append(f'switch {k}: no inputs or oob line')
            continue
        f = got[k]
        calls, inr, pairs, pdup = (int(f[x]) for x in ('calls', 'inrange', 'pairs', 'pairdup'))
        xs = [int(x, 16) for x in oob[k]['x'].split(',') if x]
        if any(0 <= (x - (1 << 64) if x >> 63 else x) < n for x in xs):
            fails.append(f'switch {k}: an index in range on the oob line')
        if w['checked']:
            fx = fixed_oob(n)
            rnd = xs[18:]
            if (calls, inr, pairs, pdup) != (n + 34, n, n, 0):
                fails.append(f'switch {k}: calls={calls} inrange={inr} pairs={pairs} pairdup={pdup}, '
                             f'expected {n + 34}, {n}, {n}, 0 (each index in range once)')
            if xs[:18] != fx:
                fails.append(f'switch {k}: the first indices out of range are not the fixed 18 '
                             f'for n = {n}')
            if len(rnd) != 16 or len(set(rnd)) != 16 or set(rnd) & set(fx):
                fails.append(f'switch {k}: {len(rnd)} more indices out of range, '
                             f'{len(set(rnd))} distinct, {len(set(rnd) & set(fx))} of them fixed; '
                             f'expected 16 distinct ones not fixed')
        else:
            if (calls, inr, pairs, pdup, len(xs)) != (16 * n, n, 16 * n, 0, 0):
                fails.append(f'switch {k}: calls={calls} inrange={inr} pairs={pairs} pairdup={pdup}, '
                             f'{len(xs)} out of range, expected {16 * n}, {n}, {16 * n}, 0, 0 (each '
                             f'index in range with each NZCV value once)')
        if int(f['nzcvin'], 16) != 0xffff:
            fails.append(f'switch {k}: NZCV values entered with {f["nzcvin"]}, expected all 16')
        need = {r for r in (w['idx'], w['tmp']) if r != 0}
        allow = need | {0}
        ch = {r for r in range(30) if int(f['changed'], 16) >> r & 1}
        if not need <= ch or not ch <= allow:
            fails.append(f'switch {k}: registers changed {sorted(ch)}, expected {sorted(need)} and '
                         f'perhaps x0')
    extra = (set(got) | set(oob)) - {w['k'] for w in sws}
    if extra and only is None:
        fails.append(f'inputs of switches {sorted(extra)}, not in the inventory')
    for m in fails:
        print(f'FAIL [inputs] {log}: {m}')
    if not fails:
        print(f'jump_check: {log}: the inputs of {len(sws)} switches')
    return 1 if fails else 0


def entry(path, table, j, value):
    e = Elf(path)
    fails = []
    t = find(e, f'.LJT{table}', fails)
    if t is None:
        print(f'FAIL [symbol] {path}: {fails}')
        return 1
    w = e.word(t['value'] + 4 * j)
    if w is None or sext32(w) != value:
        print(f'FAIL [entry] {path}: .LJT{table}[{j}] = {None if w is None else sext32(w)}, '
              f'expected {value}')
        return 1
    print(f'jump_check: {path}: .LJT{table}[{j}] = {value}')
    return 0


def entry_off(e, table, j):
    t = find(e, f'.LJT{table}', [])
    if t is None:
        raise SystemExit(f'{e.path}: no .LJT{table}')
    return e.off_of(t['value'] + 4 * j, 4)


def poke(path, out, table, j, delta):
    e = Elf(path)
    o = entry_off(e, table, j)
    b = bytearray(e.b)
    w, = struct.unpack_from('<I', b, o)
    struct.pack_into('<I', b, o, (w + delta) % (1 << 32))
    open(out, 'wb').write(b)
    return 0


def swap(path, out, table, j1, j2):
    """Exchange two entries (each word is its target relative to the table's start)."""
    e = Elf(path)
    o1, o2 = entry_off(e, table, j1), entry_off(e, table, j2)
    b = bytearray(e.b)
    w1, w2 = (struct.unpack_from('<I', b, o)[0] for o in (o1, o2))
    struct.pack_into('<I', b, o1, w2)
    struct.pack_into('<I', b, o2, w1)
    open(out, 'wb').write(b)
    return 0


def dyn_off(e, tag):
    """The file offset of the value of the dynamic entry TAG."""
    for p in e.phdrs:
        if p['type'] != PT_DYNAMIC:
            continue
        for o in range(p['off'], p['off'] + p['filesz'], 16):
            t, = struct.unpack_from('<q', e.b, o)
            if t == tag:
                return o + 8
    raise SystemExit(f'{e.path}: no dynamic entry {tag}')


def retarget_bitmap(path, out, table):
    """A copy of ELF whose DT_RELR table is two words, an address just before table TABLE (on no
    table) and a bitmap selecting only the word after it, the table's first, and whose
    relocation sections are no longer SHT_RELR (so that only the loader's view, PT_DYNAMIC, finds
    the relocation)."""
    e = Elf(path)
    t = find(e, f'.LJT{table}', [])
    tags = dict(e.dynamic())
    if DT_RELR not in tags or tags.get(DT_RELRSZ, 0) < 16 or t is None:
        raise SystemExit(f'{path}: no DT_RELR table of two words, or no .LJT{table}')
    a = (t['value'] & ~7) - 8
    b = bytearray(e.b)
    o = e.load_off(tags[DT_RELR], 16)
    struct.pack_into('<QQ', b, o, a, 0b11)
    struct.pack_into('<Q', b, dyn_off(e, DT_RELRSZ), 16)
    shoff, = struct.unpack_from('<Q', b, 0x28)
    shentsize, = struct.unpack_from('<H', b, 0x3a)
    for i, s in enumerate(e.secs):
        if s['type'] == SHT_RELR:
            struct.pack_into('<I', b, shoff + i * shentsize + 4, 1)
    open(out, 'wb').write(b)
    return 0


def retarget(path, out, kind, table):
    if kind == 'relr-bitmap':
        return retarget_bitmap(path, out, table)
    e = Elf(path)
    t = find(e, f'.LJT{table}', [])
    tags = dict(e.dynamic())
    tag, size = (DT_RELA, DT_RELASZ) if kind == 'rela' else (DT_RELR, DT_RELRSZ)
    if tag not in tags or tags.get(size, 0) < 8 or t is None:
        raise SystemExit(f'{path}: no {kind} relocation to move, or no .LJT{table}')
    o = e.load_off(tags[tag], 8)
    b = bytearray(e.b)
    # A DT_RELR table starts with an address entry (even); r_offset is a DT_RELA entry's first word.
    struct.pack_into('<Q', b, o, t['value'] & ~7)
    open(out, 'wb').write(b)
    return 0


def main(a):
    if len(a) == 6 and a[0] == 'tables' and a[4] in ('on', 'off'):
        return tables(a[1], a[2], a[3], a[4], a[5])
    if len(a) == 3 and a[0] == 'inputs':
        return inputs(a[1], a[2])
    if len(a) == 4 and a[0] == 'inputs':
        return inputs(a[1], a[2], {int(k) for k in a[3].split(',')})
    if len(a) == 5 and a[0] == 'entry':
        return entry(a[1], int(a[2]), int(a[3]), int(a[4]))
    if len(a) == 6 and a[0] == 'poke':
        return poke(a[1], a[2], int(a[3]), int(a[4]), int(a[5]))
    if len(a) == 6 and a[0] == 'swap':
        return swap(a[1], a[2], int(a[3]), int(a[4]), int(a[5]))
    if len(a) == 5 and a[0] == 'retarget' and a[3] in ('rela', 'relr', 'relr-bitmap'):
        return retarget(a[1], a[2], a[3], int(a[4]))
    print(__doc__.split('\n\n')[1])
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
