#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Check the CFI of the generated frame functions against the instructions.

For every generated function (`gen_f*`, and `gen_ovf0`/`gen_ovf1`) in a linked executable, this script interprets the
disassembly (`objdump -d`) abstractly: it tracks `%rsp` and `%rbp` relative to
the CFA, which registers still hold their entry values, and which stack words
(CFA-relative) hold the entry value of which register, or the entry return address
(`RA`, at CFA-8 on entry). At every instruction
address it then checks that the unwind row (computed from the raw CFA instructions
of `readelf --debug-dump=frames`) is correct there: the CFA rule computes
the CFA, each callee-saved register rule recovers the entry value, and the
return-address rule is CFA-8 and that word still holds the entry return address.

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
    mem: CFA-relative 8-byte word offset -> register whose entry value it holds (or RA, the
    entry return address).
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


RA = "return address"


def entry_state():
    return State(-8, None, set(CALLEE), {-8: RA})


def parse_int(text):
    text = text.strip()
    neg = text.startswith("-")
    if neg:
        text = text[1:]
    value = int(text, 16) if text.startswith("0x") else int(text)
    return -value if neg else value


def disassemble(exe):
    """Return {function: [(addr, mnemonic, operands)]} for the generated functions."""
    out = subprocess.run(
        ["objdump", "-d", "--no-show-raw-insn", exe],
        check=True, capture_output=True, text=True).stdout
    funcs, cur = {}, None
    for line in out.splitlines():
        m = re.match(r"^([0-9a-f]+) <(.*)>:$", line)
        if m:
            name = m.group(2)
            cur = name if name.startswith("gen_f") or name in ("gen_ovf0", "gen_ovf1") else None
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
        row = {"CFA": st["cfa"]}
        row.update(st["regs"])
        return row

    for line in out.splitlines():
        m = re.match(r"^([0-9a-f]+) [0-9a-f]+ [0-9a-f]+ CIE", line)
        if m:
            cur = {"kind": "cie", "st": {"cfa": "?", "regs": {}}}
            cies[int(m.group(1), 16)] = cur
            continue
        m = re.search(r"FDE cie=([0-9a-f]+) pc=([0-9a-f]+)\.\.([0-9a-f]+)", line)
        if m:
            cie = cies.get(int(m.group(1), 16))
            init = cie["st"] if cie else {"cfa": "?", "regs": {}}
            st = {"cfa": init["cfa"], "regs": dict(init["regs"])}
            lo = int(m.group(2), 16)
            cur = {"kind": "fde", "st": st, "init": init, "stack": [], "loc": lo,
                   "rows": [(lo, snapshot(st))]}
            fdes.append((lo, int(m.group(3), 16), cur["rows"]))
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
    elif st.mem.get(-8) != RA:
        errors.append(f"{where}: CFA-8 no longer holds the return address (stack {st.mem})")
    for reg in CALLEE:
        rule = row.get(reg, "u")
        if rule == "undef":
            errors.append(f"{where}: {reg} rule undefined: the caller's value is lost")
        elif rule == "u":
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
