#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The AArch64 jump-table harness's ELF checks (tests/aarch64/jump-harness.sh).

    jump_check.py tables ELF INVENTORY on|off OBJDUMP
    jump_check.py entry ELF TABLE ENTRY VALUE
    jump_check.py poke ELF OUT TABLE ENTRY DELTA

`tables` reads every jump table of the linked ELF itself: its own small ELF64 reader finds each
switch's table `.LJT<k>` and function `lx_sw<k>` in the symbol table (the objects are assembled
with `as -L` and linked with `--discard-none`, so the `.L` symbols are there), reads each entry
word from the table's bytes and takes its target, the table's address plus the sign-extended
word, as the dispatch does. Nothing is read from the generator's programs; the inventory gives
only each table's length and holes, and the length is checked against the ELF: consecutive tables
are exactly 4 * n bytes apart. It checks:

  [symbol]   each `.LJT<k>` and `lx_sw<k>` exactly once, the function with a size, and no other
             `.LJT` symbol;
  [section]  each table 4-aligned, in `.rodata`, allocated, neither writable nor executable,
             and inside it;
  [length]   consecutive tables 4 * n apart, in the order of the switches;
  [range]    each target 4-aligned and inside its switch's function, in an executable section;
  [targets]  each table's distinct targets: one per case and one for the default if there is a
             hole;
  [no-pad]   (on) each target's instruction is `bti j`, by both decoders;
  [pad]      (off) no target's instruction is `bti j`, by either decoder;
  [decoder]  the two decoders agree on every instruction objdump disassembles in an executable
             section: a hand-written bit check (`bti j` is HINT #36, the word 0xd503249f: Arm ARM,
             "BTI": HINT with CRm = 0b0100, op2 = 0b100) and `OBJDUMP -d`;
  [dynrel]   no dynamic relocation (an allocated SHT_RELA section) applies inside a table.

It prints one `FAIL [class] ...` line per failure and a summary, and exits 1 on any failure.
`entry` checks that entry ENTRY of table TABLE holds VALUE (a signed decimal); `poke` writes a
copy of ELF with that entry's word changed by DELTA (for the script's self-tests)."""
import re
import struct
import subprocess
import sys

SHT_RELA, SHT_NOBITS, SHT_SYMTAB = 4, 8, 2
SHF_WRITE, SHF_ALLOC, SHF_EXEC = 1, 2, 4
BTI_J = 0xd503249f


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
        shoff, = struct.unpack_from('<Q', b, 0x28)
        shentsize, shnum, shstrndx = struct.unpack_from('<HHH', b, 0x3a)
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

    def relas(self):
        """The dynamic relocations' offsets: those of every allocated SHT_RELA section."""
        out = []
        for s in self.secs:
            if s['type'] == SHT_RELA and s['flags'] & SHF_ALLOC:
                for o in range(s['off'], s['off'] + s['size'], 24):
                    out.append(struct.unpack_from('<Q', self.b, o)[0])
        return out


def sext32(w):
    return w - (1 << 32) if w & 0x80000000 else w


def inventory(path):
    sws = []
    for line in open(path):
        f = dict(x.split('=', 1) for x in line.split())
        sws.append((int(f['sw']), int(f['n']), int(f['holes'])))
    if [k for k, _, _ in sws] != list(range(len(sws))):
        raise SystemExit(f'{path}: the switches are not numbered 0 to {len(sws) - 1} in order')
    return sws


def objdump_insns(objdump, path):
    """Every instruction objdump disassembles: address -> its text, whitespace normalised."""
    out = subprocess.run([objdump, '-d', '--no-show-raw-insn', path], capture_output=True,
                         text=True, check=True).stdout
    insns = {}
    for line in out.splitlines():
        m = re.match(r'^\s*([0-9a-f]+):\t(.*)$', line)
        if m:
            insns[int(m.group(1), 16)] = ' '.join(m.group(2).split('//')[0].split())
    return insns


def find(e, name, fails):
    s = [x for x in e.syms if x['name'] == name]
    if len(s) != 1:
        fails.append(('symbol', f'{len(s)} symbols {name}, expected 1'))
        return None
    return s[0]


def tables(path, inv, mode, objdump):
    e = Elf(path)
    sws = inventory(inv)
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
    known = {f'.LJT{k}' for k, _, _ in sws}
    for x in e.syms:
        if x['name'].startswith('.LJT') and x['name'] not in known:
            fails.append(('symbol', f'an unexpected table symbol {x["name"]}'))
    rel = e.relas()
    placed = []
    nent = npads = ntargets = 0
    for k, n, holes in sws:
        t = find(e, f'.LJT{k}', fails)
        f = find(e, f'lx_sw{k}', fails)
        if t is None or f is None:
            continue
        if f['size'] == 0:
            fails.append(('symbol', f'lx_sw{k} has no size'))
        base = t['value']
        s = e.sec_at(base, 4 * n)
        if base % 4 or s is None or s['name'] != '.rodata' or s['flags'] & (SHF_WRITE | SHF_EXEC) \
                or not s['flags'] & SHF_ALLOC:
            fails.append(('section', f'.LJT{k} at {base:#x}: {n} entries not 4-aligned in a '
                          f'read-only .rodata (in {s["name"] if s else "no section"})'))
            continue
        placed.append((k, base, n))
        for r in rel:
            if base <= r < base + 4 * n:
                fails.append(('dynrel', f'a dynamic relocation at {r:#x}, in .LJT{k}'))
        targets = set()
        for j in range(n):
            nent += 1
            w = e.word(base + 4 * j)
            tgt = (base + sext32(w)) % (1 << 64)
            targets.add(tgt)
            ts = e.sec_at(tgt, 4)
            if tgt % 4 or not (f['value'] <= tgt < f['value'] + f['size']) or ts is None or \
                    not ts['flags'] & SHF_EXEC:
                fails.append(('range', f'.LJT{k}[{j}] = {sext32(w)}: target {tgt:#x} not an aligned '
                              f'instruction of lx_sw{k} [{f["value"]:#x}, {f["value"] + f["size"]:#x})'))
                continue
            bit = e.word(tgt) == BTI_J
            od = insns.get(tgt) == 'bti j'
            if bit and od:
                npads += 1
            if mode == 'on' and not (bit and od):
                fails.append(('no-pad', f'.LJT{k}[{j}]: target {tgt:#x} is not bti j (word '
                              f'{e.word(tgt):#010x}, objdump "{insns.get(tgt)}")'))
            if mode == 'off' and (bit or od):
                fails.append(('pad', f'.LJT{k}[{j}]: target {tgt:#x} is bti j under Bti.off'))
        want = (n - holes) + (1 if holes else 0)
        ntargets += len(targets)
        if len(targets) != want:
            fails.append(('targets', f'.LJT{k}: {len(targets)} distinct targets, expected {want}'))
    placed.sort(key=lambda x: x[1])
    if [k for k, _, _ in placed] != sorted(k for k, _, _ in placed):
        fails.append(('length', 'the tables are not in the order of the switches'))
    for (k, a, n), (k2, a2, _) in zip(placed, placed[1:]):
        if a2 - a != 4 * n:
            fails.append(('length', f'.LJT{k2} is {a2 - a} bytes after .LJT{k}, not 4 * {n}'))
    for c, m in fails:
        print(f'FAIL [{c}] {path}: {m}')
    if not fails:
        print(f'jump_check: {path}: {len(sws)} tables, {nent} entries ({ntargets} distinct targets, '
              f'each an instruction of its function; {npads} of them bti j by the bit check and '
              f'objdump), {ndec} instructions decoded alike, no dynamic relocation in a table')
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


def poke(path, out, table, j, delta):
    e = Elf(path)
    t = find(e, f'.LJT{table}', [])
    o = e.off_of(t['value'] + 4 * j, 4)
    b = bytearray(e.b)
    w, = struct.unpack_from('<I', b, o)
    struct.pack_into('<I', b, o, (w + delta) % (1 << 32))
    open(out, 'wb').write(b)
    return 0


def main(a):
    if len(a) == 5 and a[0] == 'tables' and a[3] in ('on', 'off'):
        return tables(a[1], a[2], a[3], a[4])
    if len(a) == 5 and a[0] == 'entry':
        return entry(a[1], int(a[2]), int(a[3]), int(a[4]))
    if len(a) == 6 and a[0] == 'poke':
        return poke(a[1], a[2], int(a[3]), int(a[4]), int(a[5]))
    print(__doc__.split('\n\n')[1])
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
