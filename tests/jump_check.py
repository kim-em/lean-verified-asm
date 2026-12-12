#!/usr/bin/env python3
# Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
# Released under the MIT licence, see the LICENSE file.
"""Binary checks for tests/jump-harness.sh, using readelf and objdump as black boxes.

  jump_check.py notrack OBJ
      every indirect `jmp` in OBJ's code is `notrack`.
  jump_check.py endbr BIN TABLES FORM
      BIN is a linked executable or shared library whose objects were assembled with `as -L`
      (so the `.LJT*` labels are in its symbol table); TABLES lists each table's label and length;
      FORM is `abs` (8-byte absolute entries) or `rel` (4-byte entries relative to the table).
      Every entry of every table is read from BIN's bytes, and the instruction at each target must
      be `endbr64`. Also every indirect `jmp` must be `notrack` or go through such a table, which
      holds since the program's only indirect jumps are the dispatches: it is checked that there
      are exactly as many plain indirect `jmp`s in our functions as tables.
  jump_check.py pool OBJ N4 N8
      OBJ has `.rodata.cst4` of N4 4-byte entries and `.rodata.cst8` of N8 8-byte entries (an absent
      section counts as 0), both mergeable (`M`) with the entry size set.
"""
import re
import subprocess
import sys


def run(*cmd):
    return subprocess.run(cmd, check=True, capture_output=True, text=True).stdout


def fail(msg):
    print("FAIL: " + msg)
    sys.exit(1)


def disasm(path):
    """Address -> (mnemonic text, function), for every instruction in the executable sections."""
    out = {}
    fn = None
    for line in run("objdump", "-d", "--no-show-raw-insn", path).splitlines():
        m = re.match(r"^[0-9a-f]+ <([^>]+)>:", line)
        if m:
            fn = m.group(1)
            continue
        m = re.match(r"^\s*([0-9a-f]+):\s+(.*)$", line)
        if m:
            out[int(m.group(1), 16)] = (m.group(2).strip(), fn)
    return out


def indirect_jmps(dis, ours):
    return [(a, t) for a, (t, f) in dis.items()
            if ours(f) and re.match(r"^(notrack\s+)?jmp\s+\*", t)]


def sections(path):
    """Name -> (address, file offset, size, entry size, flags)."""
    out = {}
    for line in run("readelf", "-SW", path).splitlines():
        m = re.match(r"^\s*\[\s*\d+\]\s+(\S+)\s+\S+\s+([0-9a-f]+)\s+([0-9a-f]+)\s+([0-9a-f]+)"
                     r"\s+([0-9a-f]+)\s+(\S*)", line)
        if m:
            out[m.group(1)] = (int(m.group(2), 16), int(m.group(3), 16), int(m.group(4), 16),
                               int(m.group(5), 16), m.group(6))
    return out


def symbols(path):
    out = {}
    for line in run("readelf", "-sW", path).splitlines():
        f = line.split()
        if len(f) >= 8 and f[0].endswith(":") and f[0][:-1].isdigit():
            out[f[7]] = int(f[1], 16)
    return out


def read_at(path, secs, addr, n):
    """The n bytes at virtual address addr, from the section containing it."""
    for name, (a, off, size, _, _) in secs.items():
        if a and a <= addr and addr + n <= a + size:
            with open(path, "rb") as fh:
                fh.seek(off + addr - a)
                return fh.read(n)
    fail(f"address {addr:#x} is in no section")


def cmd_notrack(obj):
    dis = disasm(obj)
    js = indirect_jmps(dis, lambda f: True)
    if not js:
        fail(f"{obj}: no indirect jmp")
    for a, t in js:
        if not t.startswith("notrack"):
            fail(f"{obj}: {a:#x}: {t} is not notrack")
    print(f"{obj}: {len(js)} indirect jmps, all notrack")


def cmd_endbr(binary, tables, form):
    dis = disasm(binary)
    secs = sections(binary)
    syms = symbols(binary)
    ntab = 0
    nent = 0
    for line in open(tables):
        label, n = line.split()
        n = int(n)
        if label not in syms:
            fail(f"{binary}: no symbol {label} (assembled without -L?)")
        base = syms[label]
        ntab += 1
        for j in range(n):
            if form == "abs":
                target = int.from_bytes(read_at(binary, secs, base + 8 * j, 8), "little")
            else:
                target = base + int.from_bytes(read_at(binary, secs, base + 4 * j, 4), "little",
                                               signed=True)
            ins = dis.get(target)
            if ins is None or ins[0] != "endbr64":
                fail(f"{binary}: {label}[{j}] -> {target:#x}: {ins}")
            nent += 1
    plain = [t for _, t in indirect_jmps(dis, lambda f: f is not None and f.startswith("lx_sw"))
             if not t.startswith("notrack")]
    if len(plain) != ntab:
        fail(f"{binary}: {len(plain)} plain indirect jmps in lx_sw*, {ntab} tables")
    print(f"{binary}: {nent} entries of {ntab} tables land on endbr64")


def cmd_pool(obj, n4, n8):
    secs = sections(obj)
    for name, n, es in [(".rodata.cst4", int(n4), 4), (".rodata.cst8", int(n8), 8)]:
        if name not in secs:
            if n:
                fail(f"{obj}: no {name}, expected {n} entries")
            continue
        _, _, size, entsize, flags = secs[name]
        if size != n * es or entsize != es or "M" not in flags or "A" not in flags:
            fail(f"{obj}: {name} has size {size}, entsize {entsize}, flags {flags}; "
                 f"expected {n * es}, {es}, AM")
    print(f"{obj}: {n4} float and {n8} double pool entries, mergeable")


if __name__ == "__main__":
    {"notrack": cmd_notrack, "endbr": cmd_endbr, "pool": cmd_pool}[sys.argv[1]](*sys.argv[2:])
