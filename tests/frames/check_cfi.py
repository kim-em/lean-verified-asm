#!/usr/bin/env python3
# Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
# Released under the MIT licence, see the LICENSE file.
"""Check the CFI of the generated frame functions against the instructions.

For every function `gen_f*` in a linked executable, this script interprets the
disassembly (`objdump -d`) abstractly: it tracks `%rsp` and `%rbp` relative to
the CFA, which registers still hold their entry values, and which stack words
(CFA-relative) hold the entry value of which register. At every instruction
address it then checks that the unwind row printed by
`readelf --debug-dump=frames-interp` is correct there: the CFA rule computes
the CFA, each callee-saved register rule recovers the entry value, and the
return address is at CFA-8.

The interpretation is independent of the generator: it knows only the x86-64
instructions the frame code uses (push, pop, mov/lea/add/sub/and to the stack
pointer, jumps, call, ret). Any other instruction that writes `%rsp` makes the
stack pointer unknown, and any write to a register makes its entry value lost.

Usage: check_cfi.py EXECUTABLE
"""

import re
import subprocess
import sys

CALLEE = ["rbx", "rbp", "r12", "r13", "r14", "r15"]

# Register names by 64-bit register, for detecting writes to sub-registers.
ALIASES = {
    "rbx": {"rbx", "ebx", "bx", "bl", "bh"},
    "rbp": {"rbp", "ebp", "bp", "bpl"},
    "r12": {"r12", "r12d", "r12w", "r12b"},
    "r13": {"r13", "r13d", "r13w", "r13b"},
    "r14": {"r14", "r14d", "r14w", "r14b"},
    "r15": {"r15", "r15d", "r15w", "r15b"},
}
FULL = {alias: r for r, names in ALIASES.items() for alias in names}


class State:
    """Abstract machine state, CFA-relative.

    rsp, rbp: the register equals CFA + value, or None if unknown.
    holds: the set of callee-saved registers holding their entry value.
    mem: CFA-relative 8-byte word offset -> register whose entry value it holds.
    """

    def __init__(self, rsp, rbp, holds, mem):
        self.rsp, self.rbp, self.holds, self.mem = rsp, rbp, holds, mem

    def copy(self):
        return State(self.rsp, self.rbp, set(self.holds), dict(self.mem))

    def join(self, other):
        return State(
            self.rsp if self.rsp == other.rsp else None,
            self.rbp if self.rbp == other.rbp else None,
            self.holds & other.holds,
            {k: v for k, v in self.mem.items() if other.mem.get(k) == v},
        )

    def same(self, other):
        return (self.rsp, self.rbp, self.holds, self.mem) == (
            other.rsp, other.rbp, other.holds, other.mem)


def entry_state():
    return State(-8, None, set(CALLEE), {})


def parse_int(text):
    text = text.strip()
    neg = text.startswith("-")
    if neg:
        text = text[1:]
    value = int(text, 16) if text.startswith("0x") else int(text)
    return -value if neg else value


def disassemble(exe):
    """Return {function: [(addr, mnemonic, operands)]} for gen_f* functions."""
    out = subprocess.run(
        ["objdump", "-d", "--no-show-raw-insn", exe],
        check=True, capture_output=True, text=True).stdout
    funcs, cur = {}, None
    for line in out.splitlines():
        m = re.match(r"^([0-9a-f]+) <(.*)>:$", line)
        if m:
            cur = m.group(2) if m.group(2).startswith("gen_f") else None
            if cur:
                funcs[cur] = []
            continue
        if cur is None:
            continue
        m = re.match(r"^\s+([0-9a-f]+):\s+(\S+)\s*(.*)$", line)
        if m:
            ops = m.group(3).split("#")[0].strip()
            funcs[cur].append((int(m.group(1), 16), m.group(2), ops))
    return funcs


def unwind_rows(exe):
    """Return a list of FDEs: (lo, hi, [(loc, {column: rule})])."""
    out = subprocess.run(
        ["readelf", "--debug-dump=frames-interp", exe],
        check=True, capture_output=True, text=True).stdout
    # readelf prints no rows for an FDE without instructions; its rule is the CIE's
    # initial row, which is the first row printed for the CIE.
    fdes, cur, cols, cie = [], None, None, None
    for line in out.splitlines():
        m = re.search(r"FDE .*pc=([0-9a-f]+)\.\.([0-9a-f]+)", line)
        if m:
            lo = int(m.group(1), 16)
            cur = (lo, int(m.group(2), 16), [] if not (cie and cie[2]) else [(lo, cie[2][0][1])])
            fdes.append(cur)
            cols = None
            continue
        if re.search(r" CIE ", line):
            cie = cur = (0, 0, [])
            cols = None
            continue
        if cur is None:
            continue
        fields = line.split()
        if not fields:
            continue
        if fields[0] == "LOC":
            cols = fields[1:]
            continue
        if cols and re.match(r"^[0-9a-f]{16}$", fields[0]):
            cur[2].append((int(fields[0], 16), dict(zip(cols, fields[1:]))))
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
    """Parse disp(%base) -> (disp, base), or None."""
    m = re.match(r"^(-?(?:0x)?[0-9a-f]*)\(%(\w+)\)$", op)
    if not m:
        return None
    return (parse_int(m.group(1)) if m.group(1) else 0, m.group(2))


def step(st, mnem, ops, errors, where):
    """Apply one instruction to the state (in place). Returns False after ret/jmp.

    Words below the stack pointer are dead (a signal handler may overwrite them), so
    they are dropped whenever the stack pointer is known."""
    falls = step_raw(st, mnem, ops, errors, where)
    if st.rsp is not None:
        st.mem = {w: r for w, r in st.mem.items() if w >= st.rsp}
    return falls


def step_raw(st, mnem, ops, errors, where):
    ops_l = operands(ops)
    base = mnem
    for b in ("sub", "add", "and", "lea", "mov", "cmp", "test", "or"):
        if mnem == b or (mnem[:-1] == b and mnem[-1] in "lqwb"):
            base = b
    dst = ops_l[-1] if ops_l else ""

    def address(op):
        m = mem_operand(op)
        if m is None:
            return None
        disp, reg = m
        rel = {"rsp": st.rsp, "rbp": st.rbp}.get(reg)
        return None if rel is None else rel + disp

    if mnem.startswith("push"):
        reg = ops_l[0].lstrip("%")
        if st.rsp is None:
            errors.append(f"{where}: push with unknown %rsp")
            return True
        st.rsp -= 8
        st.mem.pop(st.rsp, None)
        if reg in st.holds:
            st.mem[st.rsp] = reg
        return True
    if mnem.startswith("pop"):
        reg = ops_l[0].lstrip("%")
        if st.rsp is None:
            errors.append(f"{where}: pop with unknown %rsp")
            return True
        word = st.mem.get(st.rsp)
        if reg in CALLEE:
            if word == reg:
                st.holds.add(reg)
            else:
                st.holds.discard(reg)
        if reg == "rbp":
            st.rbp = None
        st.rsp += 8
        return True
    if mnem.startswith("ret"):
        return False
    if mnem == "jmp" or mnem.startswith("jmp"):
        return False
    if mnem.startswith("call"):
        return True
    if mnem.startswith("j"):
        return True

    # Writes to %rsp.
    if dst == "%rsp":
        src = ops_l[0] if len(ops_l) > 1 else None
        if base == "sub" and src and src.startswith("$"):
            st.rsp = None if st.rsp is None else st.rsp - parse_int(src[1:])
        elif base == "add" and src and src.startswith("$"):
            st.rsp = None if st.rsp is None else st.rsp + parse_int(src[1:])
        elif base == "lea" and src:
            st.rsp = address(src)
        elif base == "mov" and src == "%rbp":
            st.rsp = st.rbp
        else:
            st.rsp = None
        return True
    # Writes to %rbp.
    if dst == "%rbp" and base == "mov" and ops_l[0] == "%rsp":
        st.rbp = st.rsp
        st.holds.discard("rbp")
        return True
    # Instructions without a destination.
    if base in ("cmp", "test"):
        return True
    # Memory destinations: invalidate the words touched.
    if mem_operand(dst):
        a = address(dst)
        if a is not None:
            if base == "or" and ops_l[0] == "$0x0":
                return True
            width = {"b": 1, "w": 2, "l": 4}.get(mnem[-1], 8) if base != mnem else 8
            for w in list(st.mem):
                if w < a + width and a < w + 8:
                    del st.mem[w]
        return True
    reg = FULL.get(dst.lstrip("%"))
    if reg is not None:
        st.holds.discard(reg)
        if reg == "rbp":
            st.rbp = None
    return True


def check_row(st, row, errors, where):
    if row is None:
        errors.append(f"{where}: no unwind row")
        return
    cfa = row.get("CFA", "?")
    m = re.match(r"^(rsp|rbp)\+(\d+)$", cfa)
    if not m:
        errors.append(f"{where}: unexpected CFA rule {cfa}")
    else:
        rel = st.rsp if m.group(1) == "rsp" else st.rbp
        if rel is None or rel + int(m.group(2)) != 0:
            errors.append(f"{where}: CFA rule {cfa} wrong (rsp={st.rsp}, rbp={st.rbp})")
    if row.get("ra") != "c-8":
        errors.append(f"{where}: return-address rule {row.get('ra')}")
    for reg in CALLEE:
        rule = row.get(reg, "u")
        if rule == "u":
            if reg not in st.holds:
                errors.append(f"{where}: {reg} rule u but its entry value is lost")
        else:
            m = re.match(r"^c(-\d+)$", rule)
            if not m or st.mem.get(int(m.group(1))) != reg:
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
        succs = []
        if falls and i + 1 < len(insns):
            succs.append(insns[i + 1][0])
        if mnem.startswith("j"):
            m = re.match(r"^([0-9a-f]+)\b", ops)
            if m:
                target = int(m.group(1), 16)
                if target in index:
                    succs.append(target)
                else:
                    errors.append(f"{name}+{addr - insns[0][0]:#x}: jump out of the function")
        for t in succs:
            old = states.get(t)
            new = st if old is None else old.join(st)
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
    exe = sys.argv[1]
    funcs = disassemble(exe)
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
