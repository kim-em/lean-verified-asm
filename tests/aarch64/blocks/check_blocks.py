#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The AArch64 blocks harness's model (milestone 19, step 19.6; tests/aarch64/blocks/run.sh).

    check_blocks.py [--only FN,...] [--table blocks_cases.h] OBJDUMP INVENTORY

OBJDUMP is `objdump -d -M no-aliases --no-show-raw-insn` of the assembled blocks; INVENTORY is
the generator's `blocks.txt`. Every function of the inventory must be in the object, and no
other; each is executed here, on its own model of the instructions the blocks may contain, from
the state the C driver sets up (the base registers or sp at the operand addresses minus the
displacements, a fill register holding the replicated fill byte), and must:

  * read only the source, `[S, S + n)` (a set reads nothing): class `read-outside`;
  * write only the destination, `[D, D + n)`: `write-outside`; every byte of it exactly once:
    `unwritten`, `twice`; with the source's bytes (a copy) or the fill byte (a set): `value`;
  * without misaligned accesses (`mis=0`), make every access naturally aligned (8 bytes for each
    register of a pair, the size otherwise) for every operand address the alignment allows:
    the size must divide the requested alignment and the access's offset from its operand,
    not merely the address sampled: `unaligned`;
  * write exactly the registers of the clobber list its fragment declares (`clob=`), never sp,
    and declare neither sp nor NZCV clobbered (`clsp=0`, `clnzcv=0`): `clobbers`, `sp`;
  * contain only the instructions the blocks use (none of which writes NZCV): `instruction`;
  * have the form the threshold specifies, derived here from `n` and `thr` (nothing but `ret`
    for n = 0, a loop, with its one `cbnz`, from `thr` bytes up, unrolled below), and for the
    directed `want=` cases the addressing asked for (`setup`: an `add`/`sub` of the address,
    `direct`: none): `form`;
  * end at its `ret`: `runaway`.

With `--table`, the driver's table must list the inventory's functions in its order, each
once, `BLOCKS_NCASES` must be their number, and every row must hold the inventory line's values
(class `table`). With `--only`, only the functions listed are executed (the self-tests of run.sh).

Prints `MODEL FAIL FN [CLASS]: ...` for each function that fails (its first failure), and
the summary `check_blocks: F functions agree with the model (L loops; unaligned accesses with
misaligned allowed: pair P, 8-byte E, 4-byte W, 2-byte H)`; exits 1 on a failure. This model is
written from the Arm ARM's descriptions of these instructions, independently of the generator
and of the driver.
"""
import re
import sys

MASK = (1 << 64) - 1
ARENA = 0x40000000          # the model's arena (any page-aligned address)
LOW_ARENA = 0x10000000      # the driver's low arena (BlockGen.lowArena)
SP_DEFAULT = 0x7ff00000     # sp when it is not a base (16-byte aligned)
LOADS = {'ldr': 0, 'ldur': 0, 'ldrh': 2, 'ldurh': 2, 'ldrb': 1, 'ldurb': 1, 'ldp': 0}
STORES = {'str': 0, 'stur': 0, 'strh': 2, 'sturh': 2, 'strb': 1, 'sturb': 1, 'stp': 0}
UNSCALED = {'ldur', 'ldurh', 'ldurb', 'stur', 'sturh', 'sturb'}


class Fail(Exception):
    def __init__(self, cls, msg):
        super().__init__(msg)
        self.cls = cls


def parse_objdump(text):
    """{function: [(address, mnemonic, operands)]} in order."""
    fns, cur = {}, None
    for line in text.split('\n'):
        h = re.match(r'^([0-9a-f]+) <([^>]+)>:$', line)
        if h:
            cur = h.group(2)
            if cur in fns:
                raise SystemExit(f'check_blocks: {cur} twice in the object')
            fns[cur] = []
            continue
        m = re.match(r'^\s+([0-9a-f]+):\t(\S+)(?:\t(.*))?$', line)
        if m and cur is not None:
            fns[cur].append((int(m.group(1), 16), m.group(2), (m.group(3) or '').strip()))
    return fns


def parse_inventory(text):
    cases = []
    for line in text.split('\n'):
        if not line.strip():
            continue
        f = line.split()
        kv = dict(x.split('=', 1) for x in f[1:])
        kv['fn'] = f[0]
        cases.append(kv)
    return cases


def imm(s):
    s = s.strip()
    if not s.startswith('#'):
        raise Fail('instruction', f'not an immediate: {s}')
    return int(s[1:], 0)


def rep8(b):
    return (b & 0xff) * 0x0101010101010101


class Machine:
    def __init__(self, case):
        self.case = case
        self.n = int(case['n'])
        self.copy = case['kind'] == 'copy'
        base = LOW_ARENA if case['low'] == '1' else ARENA
        self.S = base + int(case['srcoff'])
        self.D = base + int(case['dstoff'])
        self.align = int(case['align'])
        self.mis = case['mis'] == '1'
        # Every register: an arbitrary value no address is near.
        self.r = {f'x{i}': (0x5a5a000000000000 + i * 0x0123456789ab) & MASK for i in range(31)}
        self.r['sp'] = SP_DEFAULT
        self.written = set()
        self.mem = {}
        self.wcount = {}
        self.unaligned = {16: 0, 8: 0, 4: 0, 2: 0}
        self.loops = 0
        have = set()
        if case['kind'] == 'set' and case['fill'].startswith('reg:'):
            fr = case['fill'].split(':')[1]
            self.r[fr] = rep8(int(case['byte']))
            have.add(fr)
        for which, addr in (('src', self.S), ('dst', self.D)):
            if case[which] == '-':
                continue
            b, d = case[which].split(':')
            v = (addr - int(d)) & MASK
            if b in have and self.r[b] != v:
                raise Fail('setup', f'inconsistent base {b}')
            have.add(b)
            self.r[b] = v

    def src_byte(self, a):
        # The initial memory: a fixed pattern, distinct from address to address.
        return ((a * 0x9E3779B97F4A7C15) >> 29) & 0xff

    def reg(self, name):
        if name in ('xzr', 'wzr'):
            return 0
        if name in ('sp', 'wsp'):
            return self.r['sp'] if name == 'sp' else self.r['sp'] & 0xffffffff
        if name[0] == 'w':
            return self.r['x' + name[1:]] & 0xffffffff
        if name[0] == 'x':
            return self.r[name]
        raise Fail('instruction', f'register {name}')

    def set(self, name, v):
        if name in ('xzr', 'wzr'):
            return
        if name in ('sp', 'wsp'):
            raise Fail('sp', 'sp written')
        x = 'x' + name[1:]
        if x not in self.r or x == 'x30':
            raise Fail('clobbers', f'{name} written')
        self.r[x] = (v & 0xffffffff) if name[0] == 'w' else (v & MASK)
        self.written.add(x)

    def access(self, addr, size, elem, store, vals=None):
        """Read or write `size` bytes at addr; each register of `elem` bytes is checked for
        alignment."""
        lo, hi = (self.D, self.D + self.n) if store else (self.S, self.S + self.n)
        if not self.copy and not store:
            raise Fail('read-outside', f'a set reads [{addr:#x}, +{size})')
        if addr < lo or addr + size > hi:
            what = 'write' if store else 'read'
            raise Fail(f'{what}-outside',
                       f'{what} of [{addr:#x}, +{size}) outside [{lo:#x}, +{self.n})')
        for e in range(0, size, elem):
            # Without misaligned accesses, each access must be aligned for every operand the
            # request allows: its natural alignment divides the requested one, and its offset
            # from the operand is a multiple of it.
            if not self.mis and (self.align % elem or (addr + e - lo) % elem):
                raise Fail('unaligned', f'{elem}-byte access at offset {addr + e - lo} of an'
                           f' operand aligned to {self.align}')
            if (addr + e) % elem:
                self.unaligned[16 if size == 16 else elem] += 1
        if store:
            for k in range(size):
                a = addr + k
                self.mem[a] = (vals >> (8 * k)) & 0xff
                self.wcount[a] = self.wcount.get(a, 0) + 1
            return None
        v = 0
        for k in range(size):
            a = addr + k
            v |= self.mem.get(a, self.src_byte(a)) << (8 * k)
        return v

    def run(self, insns):
        pc_of = {a: i for i, (a, _, _) in enumerate(insns)}
        i, steps = 0, 0
        while True:
            if i >= len(insns):
                raise Fail('runaway', 'ran off the end of the function')
            steps += 1
            if steps > 200000:
                raise Fail('runaway', 'no ret after 200000 instructions')
            _, mn, ops = insns[i]
            i += 1
            if mn == 'ret':
                if ops not in ('', 'x30'):
                    raise Fail('instruction', f'ret {ops}')
                return
            if mn in LOADS or mn in STORES:
                self.mem_insn(mn, ops)
                continue
            a = [x.strip() for x in ops.split(',')]
            if mn == 'movz':
                sh = imm(a[2].replace('lsl', '').strip()) if len(a) > 2 else 0
                self.set(a[0], imm(a[1]) << sh)
            elif mn == 'movk':
                sh = imm(a[2].replace('lsl', '').strip()) if len(a) > 2 else 0
                old = self.reg(a[0])
                self.set(a[0], (old & ~(0xffff << sh)) | (imm(a[1]) << sh))
            elif mn == 'orr' and len(a) == 3 and a[1] == 'xzr' and a[2].startswith('#'):
                self.set(a[0], imm(a[2]))
            elif mn in ('add', 'sub') and len(a) >= 3:
                x = self.reg(a[1])
                if a[2].startswith('#'):
                    y = imm(a[2])
                    if len(a) == 4:
                        if a[3] != 'lsl #12':
                            raise Fail('instruction', f'{mn} {ops}')
                        y <<= 12
                elif len(a) == 4 and a[3] in ('uxtx', 'uxtx #0', 'lsl #0') and a[2][0] == 'x':
                    y = self.reg(a[2])
                elif len(a) == 3 and a[2][0] == 'x':
                    y = self.reg(a[2])
                else:
                    raise Fail('instruction', f'{mn} {ops}')
                if not a[0].startswith('x') and a[0] != 'sp':
                    raise Fail('instruction', f'{mn} {ops}')
                self.set(a[0], x + y if mn == 'add' else x - y)
            elif mn == 'cbnz' and len(a) == 2:
                t = re.match(r'^([0-9a-f]+)\b', a[1])
                if not t or int(t.group(1), 16) not in pc_of:
                    raise Fail('instruction', f'cbnz to {a[1]}')
                if self.reg(a[0]) != 0:
                    j = pc_of[int(t.group(1), 16)]
                    if j < i:
                        self.loops += 1
                    i = j
            else:
                raise Fail('instruction', f'{mn} {ops}')

    def mem_insn(self, mn, ops):
        m = re.match(r'^(.*?),?\s*\[([^\]]+)\](!?)(?:,\s*(#\S+))?$', ops)
        if not m or m.group(3):
            raise Fail('instruction', f'{mn} {ops}')
        rts = [x.strip() for x in m.group(1).split(',') if x.strip()]
        inner = [x.strip() for x in m.group(2).split(',')]
        base = inner[0]
        off = imm(inner[1]) if len(inner) > 1 else 0
        if len(inner) > 2:
            raise Fail('instruction', f'{mn} {ops}')
        post = imm(m.group(4)) if m.group(4) else None
        if post is not None and off:
            raise Fail('instruction', f'{mn} {ops}')
        if base not in ('sp',) and not re.match(r'^x([0-9]|[12][0-9]|30)$', base):
            raise Fail('instruction', f'{mn} base {base}')
        pair = mn in ('ldp', 'stp')
        if len(rts) != (2 if pair else 1):
            raise Fail('instruction', f'{mn} {ops}')
        elem = LOADS.get(mn, STORES.get(mn))
        if elem == 0:
            w = rts[0][0]
            if w not in 'xw' or any(r[0] != w for r in rts):
                raise Fail('instruction', f'{mn} {ops}')
            elem = 8 if w == 'x' else 4
        elif any(r[0] != 'w' for r in rts):
            raise Fail('instruction', f'{mn} {ops}')
        if mn in UNSCALED and not -256 <= off <= 255:
            raise Fail('instruction', f'{mn} offset {off}')
        if pair and elem != 8:
            raise Fail('instruction', f'{mn} {ops}')
        addr = (self.reg(base) + off) & MASK
        size = elem * len(rts)
        if mn in STORES:
            v = 0
            for k, r in enumerate(rts):
                v |= (self.reg(r) & ((1 << (8 * elem)) - 1)) << (8 * elem * k)
            self.access(addr, size, elem, True, v)
        else:
            v = self.access(addr, size, elem, False)
            for k, r in enumerate(rts):
                self.set(r, (v >> (8 * elem * k)) & ((1 << (8 * elem)) - 1))
        if post is not None:
            self.set(base, self.reg(base) + post)

    def check_form(self, insns):
        # The expected form, from the request alone (Block's specification: no code for 0
        # bytes, the loop from `thr` bytes up), not from the generator's lowering.
        has_cbnz = any(mn == 'cbnz' for _, mn, _ in insns)
        n, thr = int(self.case['n']), int(self.case['thr'])
        form = 'empty' if n == 0 else 'loop' if n >= thr else 'unrolled'
        if (form == 'loop') != has_cbnz or (form == 'empty') != (len(insns) == 1):
            raise Fail('form', f'form {form}, {len(insns)} instructions, cbnz {has_cbnz}')
        setup = any(mn in ('add', 'sub') for _, mn, _ in insns)
        want = self.case.get('want')
        if want is not None and (want == 'setup') != setup:
            raise Fail('form', f'addressing {want} expected, base set up: {setup}')
        if self.case['clsp'] != '0' or self.case['clnzcv'] != '0':
            raise Fail('clobbers', f'the fragment declares sp {self.case["clsp"]}, NZCV'
                       f' {self.case["clnzcv"]}')

    def finish(self):
        for k in range(self.n):
            a = self.D + k
            c = self.wcount.get(a, 0)
            if c == 0:
                raise Fail('unwritten', f'destination byte {k} not written')
            if c > 1:
                raise Fail('twice', f'destination byte {k} written {c} times')
            want = self.src_byte(self.S + k) if self.copy else int(self.case['byte'])
            if self.mem[a] != want:
                raise Fail('value', f'destination byte {k} is {self.mem[a]:#x}, expected {want:#x}')
        clob = set() if self.case['clob'] == '-' else set(self.case['clob'].split(','))
        if self.written != clob:
            raise Fail('clobbers', f'writes {sorted(self.written)}, clobbers {sorted(clob)}')


def c_int(x):
    """A number as a64-blocks-gen writes it in the table."""
    x = x.strip()
    if x.startswith('(') and x.endswith(')'):
        x = x[1:-1].strip()
    if x == '-9223372036854775807LL - 1':
        return -2 ** 63
    return int(x.rstrip('uL'))


def table_rows(text):
    """The rows of blocks_cases.h, in order: [(function, [its 13 numeric fields])], and the
    BLOCKS_NCASES it defines."""
    rows, ncases = [], None
    for line in text.split('\n'):
        m = re.match(r'^  \{(\w+), (.*), "[^"]*"\},$', line)
        if m:
            rows.append((m.group(1), [c_int(x) for x in m.group(2).split(',')]))
        d = re.match(r'^#define BLOCKS_NCASES (\d+)$', line)
        if d:
            ncases = int(d.group(1))
    return rows, ncases


def expected_row(c):
    """The table row the driver must have for inventory line c."""
    reg = lambda b: 31 if b == 'sp' else int(b[1:])
    copy = c['kind'] == 'copy'
    sb, sd = c['src'].split(':') if copy else ('-', '0')
    db, dd = c['dst'].split(':')
    fill = c['fill']
    clob = 0 if c['clob'] == '-' else sum(1 << int(r[1:]) for r in c['clob'].split(','))
    return [0 if copy else 1, int(c['n']), int(c['align']), reg(sb) if copy else -1, int(sd), int(c['srcoff']),
            reg(db), int(dd), int(c['dstoff']), int(fill.split(':')[1][1:])
            if fill.startswith('reg:') else -1, int(c['byte']), clob, int(c['low'])]


def main():
    args = sys.argv[1:]
    only, table = None, None
    while args and args[0].startswith('--'):
        if args[0] == '--only' and len(args) > 1:
            only = set(args[1].split(','))
            args = args[2:]
        elif args[0] == '--table' and len(args) > 1:
            table = args[1]
            args = args[2:]
        else:
            break
    if len(args) != 2:
        print('usage: check_blocks.py [--only FN,...] [--table blocks_cases.h] OBJDUMP INVENTORY')
        return 2
    fns = parse_objdump(open(args[0]).read())
    cases = parse_inventory(open(args[1]).read())
    bad = 0
    names = [c['fn'] for c in cases]
    if sorted(names) != sorted(fns) or len(set(names)) != len(names):
        print(f'MODEL FAIL - [inventory]: the object defines {len(fns)} functions, the inventory'
              f' lists {len(names)} ({sorted(set(fns) ^ set(names))[:5]} differ)')
        bad += 1
    if table is not None:
        # The driver runs the first BLOCKS_NCASES rows in order: they must be exactly the
        # inventory's functions, in its order, each once, and the array no longer.
        rows, ncases = table_rows(open(table).read())
        if [r[0] for r in rows] != names or ncases != len(names):
            print(f'MODEL FAIL - [table]: the table has {len(rows)} rows (BLOCKS_NCASES {ncases}),'
                  f' {len(set(r[0] for r in rows))} distinct, not the inventory\'s {len(names)}'
                  ' in order')
            bad += 1
        rows = dict(rows)
        for c in cases:
            if c['fn'] in rows and rows[c['fn']] != expected_row(c):
                print(f'MODEL FAIL {c["fn"]} [table]: row {rows[c["fn"]]},'
                      f' inventory {expected_row(c)}')
                bad += 1
    loops = 0
    una = {16: 0, 8: 0, 4: 0, 2: 0}
    for c in cases:
        insns = fns.get(c['fn'])
        if insns is None or (only is not None and c['fn'] not in only):
            continue
        try:
            m = Machine(c)
            m.check_form(insns)
            m.run(insns)
            m.finish()
            loops += m.loops > 0
            for k in una:
                una[k] += m.unaligned[k]
        except Fail as e:
            print(f'MODEL FAIL {c["fn"]} [{e.cls}]: {e} ({c["tag"]}, {c["kind"]} n={c["n"]})')
            bad += 1
    if bad:
        print(f'check_blocks: {bad} of {len(cases)} functions disagree with the model')
        return 1
    print(f'check_blocks: {len(cases)} functions agree with the model ({loops} loops; unaligned'
          f' accesses with misaligned allowed: pair {una[16]}, 8-byte {una[8]}, 4-byte {una[4]},'
          f' 2-byte {una[2]})')
    return 0


if __name__ == '__main__':
    sys.exit(main())
