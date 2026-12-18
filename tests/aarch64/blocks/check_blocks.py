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
  * declare neither sp nor NZCV clobbered (`clsp=0`, `clnzcv=0`, checked at every size, n = 0
    included), and declare exactly the scratch registers the specification derives from the
    request (`data=`, `addr=`, `count=`: the registers the caller offered; see
    `expected_clobbers`), and write exactly those, never sp: `clobbers`, `sp`;
  * contain only the instructions the blocks use (none of which writes NZCV): `instruction`;
  * have the form the threshold specifies, derived here from `n` and `thr` (nothing but `ret`
    for n = 0, a loop from `thr` bytes up, unrolled below, no branch): a loop has one `cbnz`, a
    backward one, taken n / step - 1 times in the execution (the step: 16 bytes, or without
    misaligned accesses at an alignment not a multiple of 8, the widest of 4, 2, 1 dividing it):
    the `cbnz` tests the count register offered, and each of its executions, the final untaken
    one included, ends an iteration of exactly one post-indexed move per operand since the
    branch target (a load and a store for a copy): `form`;
  * access each operand as Block's specification says, written out here (`moves`, `fits`,
    `loop_step`): unrolled, the move list's sizes in order, through the operand's base at
    displacement + offset when every move has an addressing form there, otherwise all through
    the address scratch register the request offers for that operand at the moves' offsets; a
    loop, n / step accesses of the step post-indexed by it, then the tail's moves, through that
    register; each in its encoding (`ldp`/`stp` for a pair, the scaled form whenever the offset
    is a multiple of the size in [0, 4095 x size], the unscaled otherwise, post-indexed in the
    loop); and for the `want=` cases, direct or set up as asked: `addressing`;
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
import math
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


# The expected shape of a block, from Block's specification (AArch64Asm/Block/Code.lean's
# docstrings), written out here: the move list, the addressing forms' ranges (the Arm ARM's
# LDP/STP, LDR/STR (immediate, unsigned offset) and LDUR/STUR), and the loop's step.

def moves(n, align, mis):
    """[(offset, bytes)]: from offset 0, the largest of 16, 8, 4, 2, 1 bytes that fits in what
    is left, whose natural alignment (8 for a pair) divides the offset and, without misaligned
    accesses, the alignment."""
    out, o = [], 0
    while o < n:
        for k in (16, 8, 4, 2, 1):
            ka = 8 if k == 16 else k
            if k <= n - o and o % ka == 0 and (mis or align % ka == 0):
                break
        out.append((o, k))
        o += k
    return out


def fits(k, d):
    """An access of k bytes at offset d from its base has an addressing form."""
    if k == 16:
        return d % 8 == 0 and -512 <= d <= 504
    return (0 <= d < 4096 * k and d % k == 0) or -256 <= d <= 255


def loop_step(align, mis):
    """The bytes one loop iteration moves: a pair, unless misaligned accesses are off and the
    alignment is not a multiple of 8; then the widest of 4, 2, 1 dividing it."""
    if mis or align % 8 == 0:
        return 16
    return 4 if align % 4 == 0 else 2 if align % 2 == 0 else 1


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
        self.acc = []        # (store, bytes, base, offset, post-index) of each access, in order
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
        mark = None   # the accesses made before the last arrival at the loop's target
        while True:
            if i >= len(insns):
                raise Fail('runaway', 'ran off the end of the function')
            steps += 1
            if steps > 200000:
                raise Fail('runaway', 'no ret after 200000 instructions')
            pc, mn, ops = insns[i]
            if pc == self.loop_at:
                mark = len(self.acc)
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
                # Every execution of the loop's branch, taken or not, ends an iteration: one
                # post-indexed move per operand since the branch target (a load and a store
                # for a copy, a store for a set).
                seg = [] if mark is None else self.acc[mark:]
                kinds = sorted(x[0] for x in seg)
                if (mark is None or kinds != ([False, True] if self.copy else [True]) or
                        any(x[4] is None for x in seg)):
                    raise Fail('form', f'a loop iteration made {len(seg)} accesses'
                               f' ({[x[5] for x in seg]}), not one post-indexed move per'
                               ' operand')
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
        form = ('post' if post is not None else 'pair' if pair else
                'unscaled' if mn in UNSCALED else 'scaled')
        self.acc.append((mn in STORES, size, base, off, post, form))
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
        # bytes, the loop from `thr` bytes up), not from the generator's lowering. A loop has
        # exactly one branch, a backward `cbnz`; the other forms none.
        cbnz = [(a, ops) for a, mn, ops in insns if mn == 'cbnz']
        n, thr = int(self.case['n']), int(self.case['thr'])
        self.form = form = 'empty' if n == 0 else 'loop' if n >= thr else 'unrolled'
        if (form == 'empty') != (len(insns) == 1) or len(cbnz) != (form == 'loop'):
            raise Fail('form', f'form {form}, {len(insns)} instructions, {len(cbnz)} cbnz')
        self.loop_at = None
        if cbnz:
            # On the count register the request offers, back to an earlier instruction.
            t = re.match(r'^([^,]+),\s*([0-9a-f]+)\b', cbnz[0][1])
            if not t or int(t.group(2), 16) >= cbnz[0][0]:
                raise Fail('form', f'the loop\'s cbnz {cbnz[0][1]} is not a backward branch')
            if t.group(1) != self.case['count']:
                raise Fail('form', f'the loop\'s cbnz tests {t.group(1)}, not the count'
                           f' {self.case["count"]}')
            self.loop_at = int(t.group(2), 16)

    def request(self):
        """The scratch registers the request offers: the data registers, the address scratch
        registers ([] when absent; source then destination for a copy) and the count (None)."""
        c = self.case
        addr = [] if c['addr'] == '-' else c['addr'].split(',')
        return c['data'].split(','), addr, None if c['count'] == '-' else c['count']

    def operands(self):
        """[(which, base, displacement, address scratch register offered or None)]."""
        _, addr, _ = self.request()
        out = []
        for k, which in enumerate(('src', 'dst') if self.copy else ('dst',)):
            base, d = self.case[which].split(':')
            out.append((which, base, int(d), addr[k] if k < len(addr) else None))
        return out

    def direct(self, d):
        """Unrolled, an operand at displacement d is accessed through its own base exactly when
        every move has an addressing form there."""
        return all(fits(k, d + o) for o, k in moves(self.n, self.align, self.mis))

    def expected_clobbers(self):
        """The registers the specification says the block writes, all from those the request
        offers: a copy's first data register, its second when a pair is moved (a loop of pairs,
        or a pair among the unrolled moves), an operand's address scratch register when it is
        set up (always in a loop), the count in a loop; a set's data register for an immediate
        fill other than 0, its address scratch register and count likewise. None for n = 0."""
        if self.n == 0:
            return set()
        data, _, count = self.request()
        loop = self.form == 'loop'
        out = set()
        if self.copy:
            out.add(data[0])
            pair = (loop_step(self.align, self.mis) == 16 if loop else
                    any(k == 16 for _, k in moves(self.n, self.align, self.mis)))
            if pair:
                out.add(data[1])
        elif self.case['fill'].startswith('imm:') and int(self.case['byte']) != 0:
            out.add(data[0])
        for which, _, d, t in self.operands():
            if loop or not self.direct(d):
                if t is None:
                    raise Fail('setup', f'the {which} needs an address scratch register')
                out.add(t)
        if loop:
            if count is None:
                raise Fail('setup', 'the loop needs a count register')
            out.add(count)
        return out

    def check_shape(self):
        """The declared clobbers against the request, then each operand's accesses, in order,
        against the specification: unrolled, the moves' sizes, each through the operand's base
        at displacement + offset when every move has an addressing form there (direct),
        otherwise through the address scratch register the request offers for it (set up) at
        the move's offset; a loop, n / step accesses of the step post-indexed by it, then the
        tail's moves at their offsets, through that register, and its backward branch taken
        n / step - 1 times. Each access in its encoding: `ldp`/`stp` for a pair, the scaled
        form when its offset is a multiple of its size in [0, 4095 x size], the unscaled
        otherwise, post-indexed in the loop."""
        if self.case['clsp'] != '0' or self.case['clnzcv'] != '0':
            raise Fail('clobbers', f'the fragment declares sp {self.case["clsp"]}, NZCV'
                       f' {self.case["clnzcv"]}')
        declared = set() if self.case['clob'] == '-' else set(self.case['clob'].split(','))
        exp = self.expected_clobbers()
        if declared != exp:
            raise Fail('clobbers', f'declares {sorted(declared)}, the request specifies'
                       f' {sorted(exp)}')
        n, al = self.n, self.align
        if n == 0:
            return
        enc = lambda k, off: 'pair' if k == 16 else 'scaled' if (
            0 <= off < 4096 * k and off % k == 0) else 'unscaled'
        direct_all = True
        for which, base, d, t in self.operands():
            acc = [a for a in self.acc if a[0] == (which == 'dst')]
            if self.form == 'unrolled':
                ms = moves(n, al, self.mis)
                direct = self.direct(d)
                direct_all = direct_all and direct
                want = ([(k, base, d + o, None, enc(k, d + o)) for o, k in ms] if direct else
                        [(k, t, o, None, enc(k, o)) for o, k in ms])
            else:
                w = loop_step(al, self.mis)
                tail = moves(n % w, math.gcd(al, w), self.mis)
                want = ([(w, t, 0, w, 'post')] * (n // w) +
                        [(k, t, o, None, enc(k, o)) for o, k in tail])
                if self.loops != n // w - 1:
                    raise Fail('form', f'the loop branched back {self.loops} times, expected'
                               f' {n // w - 1}')
                direct = False
            got = [a[1:] for a in acc]
            if got != want:
                raise Fail('addressing', f'{which} accesses {got[:3]}... ({len(got)}), expected'
                           f' {want[:3]}... ({len(want)}): {"direct" if direct else "set up"}'
                           f' from {base}{d:+d}')
        want = self.case.get('want')
        if want is not None and (want == 'direct') != direct_all:
            raise Fail('addressing', f'addressing {want} expected, direct: {direct_all}')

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
        self.check_shape()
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
