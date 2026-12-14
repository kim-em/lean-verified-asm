#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Check the CFI of the generated frame functions against the instructions.

For every generated function (`gen_f*`, `gen_ovf0`, `gen_ovf1`) in a linked executable, this
script interprets the disassembly (`objdump -d`) abstractly. It tracks the registers' values
(CFA plus an interval, an integer interval, or a distance from `%rsp`), which callee-saved
registers still hold their entry values, which CFA-relative stack words hold the entry value
of which register or the entry return address (`RA`, at CFA-8 on entry) or a known value, and
the 8-byte values stored in `%rip`-relative C globals (until the next call). At every
instruction address it then checks that the unwind row (computed from the raw CFA
instructions of `readelf --debug-dump=frames`) is correct there: the CIE's return-address
column is 16, the CFA rule computes the CFA, each callee-saved register rule recovers the
entry value, and the return-address rule is CFA-8 and that word still holds the entry return
address.

The interpretation is independent of the generator: it knows only the x86-64 instructions the
frame code uses (push, pop, mov, lea, add, sub, and, neg, jumps, call, ret, ud2). A store
invalidates every tracked word it may overlap; when its address is unknown, that is every
word. A write to a register it does not model makes the register unknown and its entry value
lost. Subtractions are taken not to wrap: the generated code checks for borrows (`jb`) where
it matters, and the paths that would wrap trap. Only stack words at or above `%rsp`'s upper
bound survive a step (a signal may write below `%rsp`), and across a call only those above the
callee's stack-argument area too (the driver's `frames_helper{n}` takes n stack arguments;
any other callee forgets every word). `ud2` falls through only after `xorl %eax, %eax`, the
harness's in-line trap, which is the one the driver resumes from; any other `ud2` stops the
driver.

Usage: check_cfi.py EXECUTABLE
"""

import re
import subprocess
import sys

CALLEE = ["rbx", "rbp", "r12", "r13", "r14", "r15"]
GPRS = ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp",
        "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
CALLER_SAVED = ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11"]

# Register names by 64-bit register, for detecting writes to sub-registers.
ALIASES = {
    "rax": {"rax", "eax", "ax", "al", "ah"},
    "rbx": {"rbx", "ebx", "bx", "bl", "bh"},
    "rcx": {"rcx", "ecx", "cx", "cl", "ch"},
    "rdx": {"rdx", "edx", "dx", "dl", "dh"},
    "rsi": {"rsi", "esi", "si", "sil"},
    "rdi": {"rdi", "edi", "di", "dil"},
    "rsp": {"rsp", "esp", "sp", "spl"},
    "rbp": {"rbp", "ebp", "bp", "bpl"},
}
for _n in range(8, 16):
    ALIASES[f"r{_n}"] = {f"r{_n}", f"r{_n}d", f"r{_n}w", f"r{_n}b"}
FULL = {alias: r for r, names in ALIASES.items() for alias in names}

INF = float("inf")

# Abstract register values: None (unknown) or (kind, lo, hi), the value being
#   "cfa":  CFA + x,        x in [lo, hi]
#   "neg":  -CFA + x,       x in [lo, hi]
#   "abs":  x,              x in [lo, hi]
#   "dist": %rsp - CFA + x, x in [lo, hi]  (follows %rsp: kept exact across %rsp updates)
# Bounds may be infinite. Arithmetic is on integers: a subtraction is taken not to wrap, which
# holds on the paths the generated code continues on (it checks for borrows with `jb`).


def val_add(v, k):
    return None if v is None else (v[0], v[1] + k, v[2] + k)


def exact(v, kind="cfa"):
    """The offset of an exact value of the kind, or None."""
    if v is not None and v[0] == kind and v[1] == v[2] and abs(v[1]) != INF:
        return int(v[1])
    return None


def val_join(a, b):
    """Join with widening: a bound that moves goes to infinity (so loops converge)."""
    if a is None or b is None or a[0] != b[0]:
        return None
    lo = a[1] if b[1] >= a[1] else -INF
    hi = a[2] if b[2] <= a[2] else INF
    return (a[0], lo, hi)


def zero_join(a, b):
    """Join two `zero_sp` facts: their hull (the %rsp values that make the result zero on either
    path) when both paths carry one; no fact (the `je` may be taken at any %rsp) otherwise. Not
    widened: the fact is recomputed from the addition's operands, which are."""
    if a is None or b is None:
        return None
    return ("cfa", min(a[1], b[1]), max(a[2], b[2]))


class State:
    """Abstract machine state, CFA-relative.

    regs: register -> abstract value (above); `rsp` and `rbp` among them.
    holds: the set of callee-saved registers holding their entry value.
    mem: CFA-relative 8-byte word offset -> what it holds: ("entry", r) for the entry value of
    register r, or of the return address (r = RA, at CFA-8 on entry), or ("val", v) for an
    abstract value v (a stored %rsp, say).
    glob: C global (8 bytes, by symbol) -> the abstract value stored there by this function,
    forgotten at every call. Globals are not on the stack, so stores to them leave `mem` alone.
    """

    def __init__(self, regs, holds, mem, glob=None, borrow=False, zero_sp=None):
        self.regs, self.holds, self.mem = regs, holds, mem
        self.glob = glob if glob is not None else {}
        # The last instruction was a subtraction that certainly borrowed (so a following `jb`
        # is certainly taken).
        self.borrow = borrow
        # The last instruction was the addition `add %rsp, r` of `dynAlloc`'s distance, whose
        # result is %rsp - CFA + x for x in [lo, hi]: then ("cfa", -hi, -lo), the values %rsp
        # must have for the result to be zero. A following `je` (the skip of a zero distance)
        # is taken only with %rsp in that interval as well (never, if the two are disjoint).
        # Without this, the skip path would keep %rsp's whole interval from before the
        # allocation, losing that %rsp ends up at CFA - x on both paths.
        self.zero_sp = zero_sp

    @property
    def rsp(self):
        return exact(self.regs.get("rsp"))

    @property
    def rbp(self):
        return exact(self.regs.get("rbp"))

    def copy(self):
        return State(dict(self.regs), set(self.holds), dict(self.mem), dict(self.glob),
                     self.borrow, self.zero_sp)

    def join(self, other):
        regs = {r: val_join(self.regs.get(r), other.regs.get(r)) for r in GPRS}
        mem = {}
        for k, v in self.mem.items():
            o = other.mem.get(k)
            if o == v:
                mem[k] = v
            elif o is not None and v[0] == o[0] == "val":
                j = val_join(v[1], o[1])
                if j is not None:
                    mem[k] = ("val", j)
        glob = {k: v for k, v in self.glob.items() if other.glob.get(k) == v}
        return State(regs, self.holds & other.holds, mem, glob, self.borrow and other.borrow,
                     zero_join(self.zero_sp, other.zero_sp))

    def same(self, other):
        return (self.regs, self.holds, self.mem, self.glob, self.borrow, self.zero_sp) == (
            other.regs, other.holds, other.mem, other.glob, other.borrow, other.zero_sp)


RA = "return address"


def entry_state():
    regs = {r: None for r in GPRS}
    regs["rsp"] = ("cfa", -8, -8)
    return State(regs, set(CALLEE), {-8: ("entry", RA)})


def parse_int(text):
    text = text.strip()
    neg = text.startswith("-")
    if neg:
        text = text[1:]
    value = int(text, 16) if text.startswith("0x") else int(text)
    return -value if neg else value


def generated(name):
    return name.startswith("gen_f") or name in ("gen_ovf0", "gen_ovf1")


# Instruction prefixes objdump prints as separate tokens. They do not change what these
# instructions do to the tracked state, except `addr32`, which is only stripped before a
# `call` or `jmp` (where ld writes it when it relaxes a GOT call to a direct one).
PREFIXES = ("notrack", "bnd", "data16", "cs", "ds")
CALL_RELOCS = ("R_X86_64_PLT32", "R_X86_64_PC32", "R_X86_64_GOTPCRELX",
               "R_X86_64_REX_GOTPCRELX", "R_X86_64_GOTPCREL")


def strip_prefixes(mnem, rest):
    while True:
        if mnem in PREFIXES or (mnem == "addr32" and re.match(r"(call|jmp)", rest)):
            parts = rest.split(None, 1)
            if not parts:
                return mnem, rest
            mnem, rest = parts[0], parts[1] if len(parts) > 1 else ""
        else:
            return mnem, rest


def call_relocs(obj):
    """{(function, offset): symbol} for the calls of the generated functions in the object file
    `obj`, from its relocations: a call's callee is the symbol of a call relocation (PC32,
    PLT32, or GOTPCREL[X] for a call through the GOT slot) with addend -4 in it, provided the
    call as assembled is direct (`call f`, `call f@PLT`) or exactly `call *f@GOTPCREL(%rip)`:
    no `addr32` prefix, no `%eip` (whose truncated slot address need not be `f`'s), no segment
    or other operand. This is the callee as assembled, which the linker's relaxations
    (`addr32 call f`) keep."""
    out = subprocess.run(["objdump", "-dr", "--no-show-raw-insn", obj],
                         check=True, capture_output=True, text=True).stdout
    callees, cur, start, last = {}, None, 0, None
    for line in out.splitlines():
        m = re.match(r"^([0-9a-f]+) <(.*)>:$", line)
        if m:
            cur = m.group(2) if generated(m.group(2)) else None
            start, last = int(m.group(1), 16), None
            continue
        if cur is None:
            continue
        r = re.match(r"^\s+[0-9a-f]+:\s+(R_X86_64_\w+)\s+(\S+)$", line)
        if r:
            sym = re.fullmatch(r"([A-Za-z_.][\w.]*)-0x4", r.group(2))
            if last is not None and last[1] and r.group(1) in CALL_RELOCS and sym:
                callees[(cur, last[0])] = sym.group(1)
            continue
        m = re.match(r"^\s+([0-9a-f]+):\s+(\S+)\s*(.*)$", line)
        if m:
            raw = m.group(2) + " " + m.group(3).split("#")[0]
            mnem, ops = strip_prefixes(m.group(2), m.group(3).split("#")[0].strip())
            named = mnem.startswith("call") and "addr32" not in raw.split() and (
                re.fullmatch(r"[0-9a-f]+(\s+<[^>]*>)?", ops) is not None
                or re.fullmatch(r"\*(0x0)?\(%rip\)", ops) is not None)
            last = (int(m.group(1), 16) - start, named)
    return callees


def disassemble(exe, callees):
    """Return {function: [(addr, mnemonic, operands)]} for the generated functions. A call's
    operands end with `;callee=f` when the object file's relocations name its callee
    (`call_relocs`)."""
    out = subprocess.run(
        ["objdump", "-d", "--no-show-raw-insn", exe],
        check=True, capture_output=True, text=True).stdout
    funcs, cur, start = {}, None, 0
    for line in out.splitlines():
        m = re.match(r"^([0-9a-f]+) <(.*)>:$", line)
        if m:
            name = m.group(2)
            cur = name if generated(name) else None
            start = int(m.group(1), 16)
            if cur:
                funcs[cur] = []
            continue
        if cur is None:
            continue
        m = re.match(r"^\s+([0-9a-f]+):\s+(\S+)\s*(.*)$", line)
        if m:
            text = m.group(3)
            mnem, text = strip_prefixes(m.group(2), text)
            ops = text.split("#")[0].strip()
            # A %rip-relative operand: `@ADDR(%rip)`, with the effective address from objdump's
            # comment, so stores to C globals can be tracked by address. Without the comment
            # the operand stays as it is (an unknown global address).
            eff = re.search(r"#\s*([0-9a-f]+) <", text)
            if eff and "(%rip)" in ops:
                ops = re.sub(r"-?(?:0x)?[0-9a-f]*\(%rip\)", "@" + eff.group(1) + "(%rip)", ops)
            addr = int(m.group(1), 16)
            callee = callees.get((cur, addr - start))
            if mnem.startswith("call") and callee:
                ops += f" ;callee={callee}"
            funcs[cur].append((addr, mnem, ops))
    return funcs


DWARF_NAMES = {3: "rbx", 6: "rbp", 7: "rsp", 12: "r12", 13: "r13", 14: "r14", 15: "r15",
               16: "ra"}


def unwind_rows(exe):
    """Return a list of FDEs: (lo, hi, [(loc, {column: rule})]).

    The rows are computed here from the raw CFA instructions (`readelf --debug-dump=frames`),
    not taken from `frames-interp`, whose `u` conflates a register with no rule (unchanged:
    the unwinder uses the current value) and an explicit `DW_CFA_undefined` (the caller's
    value is unavailable). Rules: `rsp+N`/`rbp+N` for the CFA, `c-N` for a register saved at
    CFA-N, `u` for no rule or `DW_CFA_same_value`, `undef` for `DW_CFA_undefined`; anything
    else is recorded as `?` and fails the check."""
    out = subprocess.run(
        ["readelf", "--debug-dump=frames", exe],
        check=True, capture_output=True, text=True).stdout
    fdes, cies = [], {}
    cur = None  # ("cie", offset, state) or ("fde", lo, hi, rows, state, cie_state, stack)

    def reg_of(text):
        m = re.match(r"r(\d+)", text)
        return DWARF_NAMES.get(int(m.group(1)), "r" + m.group(1)) if m else "?"

    def snapshot(st):
        row = {"CFA": st["cfa"], "racol": cur["racol"]}
        row.update(st["regs"])
        return row

    for line in out.splitlines():
        m = re.match(r"^([0-9a-f]+) [0-9a-f]+ [0-9a-f]+ CIE", line)
        if m:
            cur = {"kind": "cie", "st": {"cfa": "?", "regs": {}}, "racol": None}
            cies[int(m.group(1), 16)] = cur
            continue
        m = re.search(r"FDE cie=([0-9a-f]+) pc=([0-9a-f]+)\.\.([0-9a-f]+)", line)
        if m:
            cie = cies.get(int(m.group(1), 16))
            init = cie["st"] if cie else {"cfa": "?", "regs": {}}
            st = {"cfa": init["cfa"], "regs": dict(init["regs"])}
            lo = int(m.group(2), 16)
            cur = {"kind": "fde", "st": st, "init": init, "stack": [], "loc": lo,
                   "racol": cie["racol"] if cie else None}
            cur["rows"] = [(lo, snapshot(st))]
            fdes.append((lo, int(m.group(3), 16), cur["rows"]))
            continue
        m = re.match(r"^\s+Return address column:\s+(\d+)", line)
        if m and cur is not None and cur["kind"] == "cie":
            cur["racol"] = int(m.group(1))
            continue
        m = re.match(r"^\s+DW_CFA_(\w+)(?::\s*(.*))?$", line)
        if not m or cur is None:
            continue
        op, arg = m.group(1), (m.group(2) or "")
        st = cur["st"]
        if op.startswith("advance_loc"):
            loc = int(re.search(r"to ([0-9a-f]+)", arg).group(1), 16)
            cur["loc"] = loc
            continue
        if op == "nop":
            continue
        if op == "def_cfa":
            mm = re.match(r"(r\d+) \(\w+\) ofs (\d+)", arg)
            st["cfa"] = f"{reg_of(mm.group(1))}+{mm.group(2)}" if mm else "?"
        elif op == "def_cfa_offset":
            base = st["cfa"].split("+")[0]
            st["cfa"] = f"{base}+{int(arg)}"
        elif op == "def_cfa_register":
            off = st["cfa"].split("+")[1] if "+" in st["cfa"] else "?"
            st["cfa"] = f"{reg_of(arg)}+{off}"
        elif op == "offset":
            mm = re.match(r"(r\d+) \(\w+\) at cfa(-\d+)", arg)
            if mm:
                st["regs"][reg_of(mm.group(1))] = "c" + mm.group(2)
        elif op == "restore":
            r = reg_of(arg)
            init = cur.get("init", {"regs": {}})["regs"]
            if r in init:
                st["regs"][r] = init[r]
            else:
                st["regs"].pop(r, None)
        elif op == "undefined":
            st["regs"][reg_of(arg)] = "undef"
        elif op == "same_value":
            st["regs"][reg_of(arg)] = "u"
        elif op == "remember_state":
            cur["stack"].append({"cfa": st["cfa"], "regs": dict(st["regs"])})
            continue
        elif op == "restore_state":
            if cur["stack"]:
                saved = cur["stack"].pop()
                st["cfa"], st["regs"] = saved["cfa"], saved["regs"]
                cur["st"] = st
        else:
            st["cfa"] = "?"
        if cur["kind"] == "fde":
            cur["rows"].append((cur["loc"], snapshot(st)))
    return fdes


def row_at(fdes, addr):
    for lo, hi, rows in fdes:
        if lo <= addr < hi:
            best = None
            for loc, row in rows:
                if loc <= addr:
                    best = row
            return best
    return None


def operands(ops):
    """Split AT&T operands at top-level commas."""
    parts, depth, cur = [], 0, ""
    for ch in ops:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        parts.append(cur.strip())
    return parts


def mem_operand(op):
    """Parse disp(%base) -> (disp, base), or None (also for indexed operands)."""
    m = re.match(r"^(-?(?:0x)?[0-9a-f]*)\(%(\w+)\)$", op)
    if not m:
        return None
    return (parse_int(m.group(1)) if m.group(1) else 0, m.group(2))


def signed64(v):
    return v - (1 << 64) if v >= (1 << 63) else v


def step(st, mnem, ops, errors, where):
    """Apply one instruction to the state (in place). Returns False after ret/jmp (and the
    noreturn call to `__stack_chk_fail`).

    Words that may be below the stack pointer are dead (a signal handler may overwrite them),
    so only words at or above its upper bound are kept (none, if that is unknown)."""
    st.borrow = False
    st.zero_sp = None
    falls = step_raw(st, mnem, ops, errors, where)
    keep_above(st, 0)
    return falls


def keep_above(st, extra):
    """Keep only the tracked words at or above `%rsp`'s upper bound plus `extra` bytes."""
    sp = st.regs.get("rsp")
    if sp is None or sp[0] != "cfa" or sp[2] == INF:
        st.mem = {}
    else:
        st.mem = {w: r for w, r in st.mem.items() if w >= sp[2] + extra}


def freeze(st, v):
    """A value as stored: a `dist` value (relative to the current `%rsp`) becomes a plain
    interval, since the stored copy does not follow later `%rsp` changes."""
    if v is None or v[0] != "dist":
        return v
    sp = st.regs.get("rsp")
    if sp is None or sp[0] != "cfa":
        return None
    return ("abs", sp[1] + v[1], sp[2] + v[2])


def operand_width(mnem, base, ops_l):
    """The width of a memory access: from the suffix, else from a register operand (8 when
    unknown, which over-approximates the bytes a store may touch)."""
    if base != mnem:
        return {"b": 1, "w": 2, "l": 4, "q": 8}.get(mnem[-1], 8)
    for op in ops_l:
        name = op.lstrip("%")
        if op.startswith("%") and name in FULL:
            if name == FULL[name]:
                return 8
            if name.startswith("e") or name.endswith("d"):
                return 4
            if name.endswith("w") or len(name) == 2 and name[1] in "xpi":
                return 2
            return 1
    return 8


def store(st, addr, width, what):
    """A store of `width` bytes at the abstract address `addr` (None: anywhere). Every tracked
    word the store may overlap is invalidated; an exact, aligned 8-byte store records `what`."""
    if addr is None or addr[0] != "cfa":
        st.mem.clear()
        return
    lo, hi = addr[1], addr[2]
    for w in list(st.mem):
        if lo < w + 8 and w < hi + width:
            del st.mem[w]
    if lo == hi and width == 8 and what is not None:
        st.mem[int(lo)] = what


def set_rsp(st, new, delta=None):
    """%rsp becomes `new`. `dist` values follow it: by `-delta` when %rsp moved by a known
    `delta`, else they are frozen to plain numbers using the old %rsp."""
    old = st.regs.get("rsp")
    for r in GPRS:
        v = st.regs.get(r)
        if r == "rsp" or v is None or v[0] != "dist":
            continue
        if delta is not None:
            st.regs[r] = val_add(v, -delta)
        elif old is not None and old[0] == "cfa":
            st.regs[r] = ("abs", old[1] + v[1], old[2] + v[2])
        else:
            st.regs[r] = None
    st.regs["rsp"] = new


def step_raw(st, mnem, ops, errors, where):
    ops_l = operands(ops)
    base = mnem
    for b in ("sub", "add", "and", "lea", "mov", "cmp", "test", "or", "neg", "xor"):
        if mnem == b or (mnem[:-1] == b and mnem[-1] in "lqwb"):
            base = b
    dst = ops_l[-1] if ops_l else ""
    src = ops_l[0] if len(ops_l) > 1 else None

    def address(op):
        """The abstract address of a memory operand; None if unknown, "global" for %rip."""
        if op.endswith("(%rip)"):
            key = op[:-len("(%rip)")]
            return ("global", int(key[1:], 16) if key.startswith("@") else None)
        m = mem_operand(op)
        if m is None:
            return None
        disp, reg = m
        return val_add(st.regs.get(reg), disp)

    def value(op):
        if op.startswith("$"):
            k = signed64(parse_int(op[1:]))
            return ("abs", k, k)
        if op.startswith("%"):
            r = op[1:]
            return st.regs.get(r) if r in GPRS else None
        return None

    if mnem.startswith("push"):
        reg = ops_l[0].lstrip("%")
        sp = st.regs.get("rsp")
        if sp is None:
            errors.append(f"{where}: push with unknown %rsp")
            return True
        set_rsp(st, val_add(sp, -8), -8)
        what = ("entry", reg) if reg in st.holds else (
            ("val", freeze(st, st.regs[reg])) if freeze(st, st.regs.get(reg)) is not None
            else None)
        store(st, st.regs["rsp"], 8, what)
        return True
    if mnem.startswith("pop"):
        reg = ops_l[0].lstrip("%")
        sp = st.regs.get("rsp")
        if sp is None:
            errors.append(f"{where}: pop with unknown %rsp")
            return True
        word = st.mem.get(st.rsp) if st.rsp is not None else None
        if reg in CALLEE:
            if word == ("entry", reg):
                st.holds.add(reg)
            else:
                st.holds.discard(reg)
        st.regs[reg] = word[1] if word is not None and word[0] == "val" else None
        set_rsp(st, val_add(sp, 8), 8)
        return True
    if mnem.startswith("ret"):
        return False
    if mnem.startswith("jmp"):
        return False
    if mnem.startswith("call"):
        # The callee named by the relocations (`call_relocs`), if any.
        callee = re.search(r";callee=(\S+)$", ops)
        callee = callee.group(1) if callee else None
        # `__stack_chk_fail` (the stack protector's failure call; this exact name, direct or
        # through the PLT or the GOT) does not return.
        if callee == "__stack_chk_fail":
            return False
        # The callee returns with %rsp restored; it pushes the return address below %rsp, may
        # write its stack arguments (8 * n bytes at %rsp: the driver's frames_helper{n} takes
        # n), and may change the caller-saved registers and the C globals. Only the words at
        # or above %rsp's upper bound plus the argument area are known to survive (none for
        # another callee, whose arguments are unknown).
        m = re.fullmatch(r"frames_helper(\d)", callee) if callee else None
        if m:
            keep_above(st, 8 * int(m.group(1)))
        else:
            st.mem = {}
        for r in CALLER_SAVED:
            st.regs[r] = None
        st.glob.clear()
        return True
    if mnem.startswith("j"):
        return True
    if base in ("cmp", "test") or mnem in ("ud2", "nop", "endbr64") or mnem.startswith("nop"):
        return True

    # Memory destinations.
    if "(" in dst:
        a = address(dst)
        width = operand_width(mnem, base, ops_l)
        if a is not None and a[0] == "global":
            # C globals are not on the stack. Forget every tracked global the store may
            # overlap (all of them for an unknown address), then record an 8-byte value.
            if a[1] is None:
                st.glob = {}
                return True
            st.glob = {k: v for k, v in st.glob.items() if not (k < a[1] + width and a[1] < k + 8)}
            if base == "mov" and width == 8 and src and src.startswith("%") and \
                    src[1:] in GPRS and freeze(st, st.regs.get(src[1:])) is not None:
                st.glob[a[1]] = freeze(st, st.regs[src[1:]])
            return True
        if base == "or" and src == "$0x0":
            return True  # a probe: the value is unchanged
        what = None
        if base == "mov" and width == 8 and src and src.startswith("%"):
            r = src[1:]
            if r in st.holds:
                what = ("entry", r)
            elif freeze(st, st.regs.get(r)) is not None:
                what = ("val", freeze(st, st.regs[r]))
        store(st, a, width, what)
        return True

    reg = FULL.get(dst.lstrip("%"))
    if reg is None:
        return True
    full = dst.lstrip("%") == reg
    new = None
    if full:
        cur = st.regs.get(reg)
        if base == "mov" and src is not None:
            if "(" in src:
                a = address(src)
                if a is not None and a[0] == "global":
                    new = st.glob.get(a[1]) if a[1] is not None else None
                elif a is not None and exact(a) is not None:
                    word = st.mem.get(exact(a))
                    if word is not None and word[0] == "val":
                        new = word[1]
                    elif word == ("entry", reg) and reg in CALLEE:
                        st.regs[reg] = None
                        st.holds.add(reg)
                        return True
            else:
                new = value(src)
                if src.startswith("%") and src[1:] in st.holds and src[1:] == reg:
                    return True
        elif base == "lea" and src is not None:
            a = address(src)
            new = None if a is None or a[0] == "global" else a
        elif base in ("add", "sub") and src is not None:
            sv = value(src)
            sign = 1 if base == "add" else -1
            if cur is not None and sv is not None:
                if sv[0] == "abs":
                    lo, hi = (sv[1], sv[2]) if sign == 1 else (-sv[2], -sv[1])
                    new = (cur[0], cur[1] + lo, cur[2] + hi)
                    if base == "sub" and cur[0] == "abs" and cur[1] >= 0 and sv[1] >= 0 \
                            and new[2] < 0:
                        st.borrow = True  # a nonnegative minus a larger one: CF is set
                    if reg == "rsp" and sv[1] == sv[2]:
                        set_rsp(st, new, sign * sv[1])
                        st.holds.discard(reg)
                        return True
                elif base == "add" and cur[0] == "neg" and src == "%rsp":
                    new = ("dist", cur[1], cur[2])
                    # Its value is %rsp - CFA + x: zero exactly when %rsp = CFA - x.
                    st.zero_sp = ("cfa", -cur[2], -cur[1])
                elif base == "sub" and reg == "rsp" and sv[0] == "dist":
                    new = ("cfa", -sv[2], -sv[1])  # %rsp - (%rsp - CFA + x) = CFA - x
                elif cur[0] == sv[0] and base == "sub" and cur[0] in ("cfa", "neg"):
                    new = ("abs", cur[1] - sv[2], cur[2] - sv[1])
                elif {cur[0], sv[0]} == {"cfa", "neg"} and base == "add":
                    new = ("abs", cur[1] + sv[1], cur[2] + sv[2])
        elif base == "and" and src is not None and src.startswith("$") and cur is not None:
            k = signed64(parse_int(src[1:]))
            if k < 0 and (-k) & (-k - 1) == 0 and cur[0] in ("cfa", "abs"):
                # Rounding down to a multiple of A = -k (the CFA is 16-aligned, but A may be
                # larger): the result is in (v - A, v], and stays nonnegative for a number.
                lo = cur[1] - (-k - 1)
                if cur[0] == "abs" and cur[1] >= 0:
                    lo = max(lo, 0)
                new = (cur[0], lo, cur[2])
        elif base == "neg" and cur is not None:
            flip = {"cfa": "neg", "neg": "cfa", "abs": "abs"}.get(cur[0])
            new = None if flip is None else (flip, -cur[2], -cur[1])
    if reg in CALLEE:
        st.holds.discard(reg)
    if reg == "rsp":
        set_rsp(st, new)
    else:
        st.regs[reg] = new
    return True


def check_row(st, row, errors, where):
    if row is None:
        errors.append(f"{where}: no unwind row")
        return
    if row.get("racol") != 16:
        errors.append(f"{where}: return-address column {row.get('racol')}, not 16")
    cfa = row.get("CFA", "?")
    m = re.match(r"^(rsp|rbp)\+(\d+)$", cfa)
    if not m:
        errors.append(f"{where}: unexpected CFA rule {cfa}")
    else:
        rel = st.rsp if m.group(1) == "rsp" else st.rbp
        if rel is None or rel + int(m.group(2)) != 0:
            errors.append(f"{where}: CFA rule {cfa} wrong (rsp={st.regs.get('rsp')}, "
                          f"rbp={st.regs.get('rbp')})")
    if row.get("ra") != "c-8":
        errors.append(f"{where}: return-address rule {row.get('ra')}")
    elif st.mem.get(-8) != ("entry", RA):
        errors.append(f"{where}: CFA-8 may no longer hold the return address (stack {st.mem})")
    for reg in CALLEE:
        rule = row.get(reg, "u")
        if rule == "undef":
            errors.append(f"{where}: {reg} rule undefined: the caller's value is lost")
        elif rule == "u":
            if reg not in st.holds:
                errors.append(f"{where}: {reg} rule u but its entry value is lost")
        else:
            m = re.match(r"^c(-\d+)$", rule)
            if not m or st.mem.get(int(m.group(1))) != ("entry", reg):
                errors.append(f"{where}: {reg} rule {rule} wrong (stack {st.mem})")



def check_function(name, insns, fdes):
    """Compute the abstract state at every reachable instruction (a forward dataflow
    fixpoint over fall-through and jump edges, joining at merges), then check the unwind
    row at each of them."""
    errors = []
    index = {a: i for i, (a, _, _) in enumerate(insns)}
    states = {insns[0][0]: entry_state()}
    work = [insns[0][0]]
    steps = 0
    while work:
        steps += 1
        if steps > 100000:
            errors.append(f"{name}: dataflow did not converge")
            break
        addr = work.pop()
        i = index[addr]
        _, mnem, ops = insns[i]
        st = states[addr].copy()
        falls = step(st, mnem, ops, [], "")
        if mnem == "ud2" and not (i > 0 and insns[i - 1][1:] == ("xor", "%eax,%eax")):
            # The driver resumes only after the harness's in-line traps (`xorl %eax, %eax;
            # ud2`); any other ud2 (dynAlloc's overflow trap) stops the run with a failure.
            falls = False
        if mnem == "jb" and states[addr].borrow:
            falls = False  # the subtraction before it certainly borrowed
        succs = []
        if falls and i + 1 < len(insns):
            succs.append((insns[i + 1][0], st))
        taken = st
        zero = states[addr].zero_sp
        if mnem == "je" and zero is not None:
            # Taken only if the result before it is zero, so only with %rsp in `zero` too.
            sp = st.regs.get("rsp")
            if sp is None or sp[0] != "cfa":
                sp = ("cfa", -INF, INF)
            lo, hi = max(sp[1], zero[1]), min(sp[2], zero[2])
            if lo > hi:
                taken = None  # the result is certainly not zero: never taken
            else:
                taken = st.copy()
                set_rsp(taken, ("cfa", lo, hi), 0)
        if mnem.startswith("j") and taken is not None:
            m = re.match(r"^([0-9a-f]+)\b", ops)
            if m:
                target = int(m.group(1), 16)
                if target in index:
                    succs.append((target, taken))
                else:
                    errors.append(f"{name}+{addr - insns[0][0]:#x}: jump out of the function")
        for t, out in succs:
            old = states.get(t)
            new = out if old is None else old.join(out)
            if old is None or not new.same(old):
                states[t] = new
                work.append(t)
    for addr, mnem, ops in insns:
        if addr not in states:
            continue
        where = f"{name}+{addr - insns[0][0]:#x}"
        st = states[addr]
        check_row(st, row_at(fdes, addr), errors, where)
        step(st.copy(), mnem, ops, errors, where)
    return errors


def main():
    if len(sys.argv) != 3:
        sys.exit("usage: check_cfi.py EXE OBJ (OBJ: the generated functions' object file)")
    exe, obj = sys.argv[1], sys.argv[2]
    funcs = disassemble(exe, call_relocs(obj))
    fdes = unwind_rows(exe)
    errors = []
    for name, insns in sorted(funcs.items()):
        errors += check_function(name, insns, fdes)
    for e in errors[:50]:
        print(e)
    print(f"check_cfi: {len(funcs)} functions, {len(errors)} errors")
    sys.exit(1 if errors or not funcs else 0)


if __name__ == "__main__":
    main()
