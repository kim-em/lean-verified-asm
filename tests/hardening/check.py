#!/usr/bin/env python3
# Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
# Released under the MIT licence, see the LICENSE file.
"""Binary checks for tests/hardening/run.sh, using readelf and objdump as black boxes.

  check.py gnu-stack-obj OBJ
      OBJ has a `.note.GNU-stack` section, not executable (no `X` flag).
  check.py gnu-stack-bin BIN
      BIN (an executable or shared library) has a `GNU_STACK` segment with flags `RW` (no `E`).
  check.py feature FILE
      prints the `x86 feature:` property of FILE (`readelf -n`), e.g. `IBT, SHSTK`, or `none`.
      The assembler's own `x86 ISA used` / `x86 feature used` properties do not count.
  check.py ibt BIN NAMES TABLES [CFUNC...]
      BIN contains the generated functions listed in NAMES (one per line) and the jump tables
      listed in TABLES (`label length abs|rel notrack|plain`; BIN's objects were assembled with
      `as -L`, so the table labels are in its symbol table). Checks that every generated
      function and every CFUNC (C functions whose addresses the program passes around) starts
      with `endbr64`; that every indirect `jmp`/`call` in the generated functions is `notrack`,
      or is a plain `jmp` that is the dispatch of a `plain` table (one per table, in the table's
      function) whose every entry lands on `endbr64`, or is a plain `call *` (a function-pointer
      call, whose targets are the functions above); that the `notrack` tables' dispatches are
      `notrack`; and, if BIN declares IBT, that every PLT entry starts with `endbr64`.
"""
import re
import subprocess
import sys


def run(*cmd):
    return subprocess.run(cmd, check=True, capture_output=True, text=True).stdout


def fail(msg):
    print("FAIL: " + msg)
    sys.exit(1)


def cmd_gnu_stack_obj(obj):
    for line in run("readelf", "-SW", obj).splitlines():
        m = re.match(r"^\s*\[\s*\d+\]\s+\.note\.GNU-stack\s+(.*)$", line)
        if m:
            f = m.group(1).split()
            # Type Address Off Size ES [Flg] Lk Inf Al
            flags = f[5] if len(f) == 9 else ""
            if "X" in flags:
                fail(f"{obj}: .note.GNU-stack has flags {flags} (executable stack)")
            print(f"{obj}: .note.GNU-stack, flags '{flags}'")
            return
    fail(f"{obj}: no .note.GNU-stack section")


def cmd_gnu_stack_bin(binary):
    for line in run("readelf", "-lW", binary).splitlines():
        f = line.split()
        if f and f[0] == "GNU_STACK":
            flags = "".join(f[6:-1])
            if flags != "RW":
                fail(f"{binary}: GNU_STACK flags {flags}, expected RW")
            print(f"{binary}: GNU_STACK RW")
            return
    fail(f"{binary}: no GNU_STACK segment")


def feature(path):
    out = run("readelf", "-n", path)
    m = re.search(r"x86 feature: ([^\n]*)", out)
    return m.group(1).strip() if m else "none"


def cmd_feature(path):
    print(feature(path))


def disasm(path):
    """Address -> instruction text, for every instruction; and the PLT entries' addresses."""
    out = {}
    plt = []
    for line in run("objdump", "-d", "--no-show-raw-insn", path).splitlines():
        m = re.match(r"^([0-9a-f]+) <([^>]+)>:", line)
        if m:
            if m.group(2).endswith("@plt"):
                plt.append((int(m.group(1), 16), m.group(2)))
            continue
        m = re.match(r"^\s*([0-9a-f]+):\s+(.*)$", line)
        if m:
            out[int(m.group(1), 16)] = re.sub(r"\s+", " ", m.group(2).strip())
    return out, plt


def symbols(path):
    """Name -> (address, size)."""
    out = {}
    for line in run("readelf", "-sW", path).splitlines():
        f = line.split()
        if len(f) >= 8 and f[0].endswith(":") and f[0][:-1].isdigit() and f[6] != "UND":
            out.setdefault(f[7], (int(f[1], 16), int(f[2], 0)))
    return out


def sections(path):
    out = []
    for line in run("readelf", "-SW", path).splitlines():
        m = re.match(r"^\s*\[\s*\d+\]\s+(\S+)\s+(\S+)\s+([0-9a-f]+)\s+([0-9a-f]+)\s+([0-9a-f]+)",
                     line)
        if m and m.group(2) != "NOBITS":
            out.append((int(m.group(3), 16), int(m.group(4), 16), int(m.group(5), 16)))
    return out


def read_at(path, secs, addr, n):
    for a, off, size in secs:
        if a and a <= addr and addr + n <= a + size:
            with open(path, "rb") as fh:
                fh.seek(off + addr - a)
                return fh.read(n)
    fail(f"{path}: address {addr:#x} is in no section")


def cmd_ibt(binary, names, tables, *cfuncs):
    dis, plt = disasm(binary)
    syms = symbols(binary)
    secs = sections(binary)
    fns = [n.strip() for n in open(names) if n.strip()]
    for n in fns + list(cfuncs):
        if n not in syms:
            fail(f"{binary}: no symbol {n}")
        a, _ = syms[n]
        if dis.get(a) != "endbr64":
            fail(f"{binary}: {n} starts with {dis.get(a)!r}, not endbr64")
    # The tables and their dispatch functions (the table h_switch_x belongs to h_switch_x).
    tabs = {}
    nent = 0
    for line in open(tables):
        label, n, form, kind = line.split()
        if label not in syms:
            fail(f"{binary}: no symbol {label} (assembled without -L?)")
        base, _ = syms[label]
        for j in range(int(n)):
            if form == "abs":
                target = int.from_bytes(read_at(binary, secs, base + 8 * j, 8), "little")
            else:
                target = base + int.from_bytes(read_at(binary, secs, base + 4 * j, 4), "little",
                                               signed=True)
            if dis.get(target) != "endbr64":
                fail(f"{binary}: {label}[{j}] -> {target:#x}: {dis.get(target)!r}, not endbr64")
            nent += 1
        tabs[label.replace(".LJT_", "")] = kind
    nind = {"notrack": 0, "jmp": 0, "call": 0}
    for n in fns:
        a, size = syms[n]
        ind = [(x, t) for x, t in dis.items() if a <= x < a + size
               and re.match(r"^(notrack )?(jmp|call)q? \*", t)]
        for x, t in ind:
            if t.startswith("notrack"):
                nind["notrack"] += 1
                if tabs.get(n) != "notrack":
                    fail(f"{binary}: {n}: unexpected notrack branch {t}")
            elif t.startswith("call"):
                nind["call"] += 1
            else:
                nind["jmp"] += 1
                if tabs.get(n) != "plain":
                    fail(f"{binary}: {n}: plain indirect jump {t} that is no endbr64 table's dispatch")
        if tabs.get(n) is not None and len([1 for _, t in ind if "jmp" in t]) != 1:
            fail(f"{binary}: {n}: expected exactly one table dispatch")
    nplt = 0
    if "IBT" in feature(binary):
        for a, name in plt:
            if dis.get(a) != "endbr64":
                fail(f"{binary}: PLT entry {name} starts with {dis.get(a)!r}")
            nplt += 1
    print(f"{binary}: {len(fns)} generated and {len(cfuncs)} C functions start with endbr64; "
          f"{nent} table entries land on endbr64; indirect branches: {nind['notrack']} notrack, "
          f"{nind['jmp']} table dispatches, {nind['call']} pointer calls; {nplt} PLT entries "
          f"with endbr64")


if __name__ == "__main__":
    {"gnu-stack-obj": cmd_gnu_stack_obj, "gnu-stack-bin": cmd_gnu_stack_bin,
     "feature": cmd_feature, "ibt": cmd_ibt}[sys.argv[1]](*sys.argv[2:])
