#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The object and linked-image checks of the AArch64 TLS harness (tests/aarch64/tls/run.sh).

Every expectation is computed here, from the Arm ARM's encodings and the TLS ABI, not from the
encoder or from `ld`'s output: the words are encoded by the functions below, and the TLS offsets
from the image's `PT_TLS` and symbol table (variant I: the first TLS byte is at
TPREL `align_up(16, p_align)`, SYSVABI64 "Thread Local Storage"; a TLS symbol's `st_value` is
its offset in the segment).

    check_tls.py obj PROG OBJ ACC
        OBJ (gen_PROG.o, assembled from the generator's source) defines lx_own GLOBAL DEFAULT,
        lx_own_loc LOCAL DEFAULT and lx_own_hid GLOBAL HIDDEN, each once, and holds, for each
        accessor of PROG in ACC (acc.txt), exactly the words of its model's sequence with its
        registers, in its function (immediates zero), and exactly its model's relocations, each
        against the accessor's own symbol, at the sequence's words.
    check_tls.py link KIND IMAGE OBJ ACC PROG [TPSHIFT]
        Each accessor of PROG in the linked IMAGE (KIND `exe`: OBJ linked into an executable, with
        lx_counter defined by the driver and lx_libtls by libtls.so; `shared`: OBJ as the shared
        library) holds OBJ's words with each relocated word as GNU ld must leave it: local-exec
        with the symbol's TPREL; initial-exec and the descriptor kept against the GOT slot or
        descriptor that carries the symbol's dynamic relocation (R_AARCH64_TLS_TPREL64,
        R_AARCH64_TLSDESC: by its dynamic symbol when it is preemptible, by symbol index 0 and its
        TLS offset as the addend when it is local to the module, a hidden name included); or
        relaxed, initial-exec to local-exec (`movz Xd, #TPREL >> 16, lsl #16; movk Xd, #TPREL &
        0xffff`, the registers kept) and the descriptor to local-exec (`movz x0; movk x0; nop;
        nop`) or initial-exec (`adrp x0; ldr x0, [x0, :lo12:slot]; nop; nop`) in an executable,
        for a symbol it defines or not. The image's TLS dynamic relocations must be exactly
        the slots and descriptors the accessors use, one each. TPSHIFT (a negative control)
        moves the expected thread-pointer offsets.
    check_tls.py notes IMAGE OBJ ACC NOTES PROG
        For each local-exec accessor of PROG, the note's lower bound (NOTES, notes.txt) is the
        one the note's specification gives from OBJ (gen_PROG.o) itself: max(16, a) + the
        symbol's offset in its section + the addend, a the section's alignment (docs/ASM-aarch64.md,
        "The local-exec note"), the addend rows (`lx_big+K`) included, and its range flag
        (`range`, "out of range if linked as written") is there exactly when that bound is 2^24
        or more (`in` otherwise, `-` with no bound). It is at most the linked
        TPREL, and equal to it for the symbols in .tdata, whose section starts the TLS segment
        (gen_PROG.o is the first input) at an alignment of at most 16.

Prints `FAIL <check>: ...` lines and exits 1 on a failure; on success prints one summary line of
what ran.
"""
import os
import re
import struct
import subprocess
import sys

VIEW = os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir, "elf_view.py")
TLS_TYPES = {1028: "R_AARCH64_TLS_DTPMOD64", 1029: "R_AARCH64_TLS_DTPREL64",
             1030: "R_AARCH64_TLS_TPREL64", 1031: "R_AARCH64_TLSDESC"}

OWN_TDATA = {"lx_own", "lx_own_loc", "lx_own_hid"}
# Defined by the generated program (local or hidden: not preemptible in a shared library), and
# by the C side.
LOCAL_IN_LIB = {"lx_own_loc", "lx_own_hid"}
DEFINED_IN_EXE = {"lx_own", "lx_own_loc", "lx_own_hid", "lx_big", "lx_counter"}

NOP, RET = 0xD503201F, 0xD65F03C0
STP_FRAME, LDP_FRAME = 0xA9BF7BFD, 0xA8C17BFD


def mrs_tp(t): return 0xD53BD040 | t
def add_imm(d, n, imm, sh): return 0x91000000 | sh << 22 | (imm & 0xFFF) << 10 | n << 5 | d
def add_reg(d, n, m): return 0x8B000000 | m << 16 | n << 5 | d
def ldr64(t, n, off): return 0xF9400000 | (off >> 3 & 0x1FF) << 10 | n << 5 | t
def blr(n): return 0xD63F0000 | n << 5
def movz16(d, imm): return 0xD2A00000 | (imm & 0xFFFF) << 5 | d
def movk0(d, imm): return 0xF2800000 | (imm & 0xFFFF) << 5 | d


def adrp(d, target, pc):
    delta = ((target >> 12) - (pc >> 12)) & 0x1FFFFF
    return 0x90000000 | (delta & 3) << 29 | (delta >> 2) << 5 | d


fails = []


def fail(check, msg):
    fails.append(f"FAIL {check}: {msg}")


def tool(*argv):
    return subprocess.run(argv, capture_output=True, text=True, check=True).stdout


def read_acc(path, prog):
    rows = []
    for line in open(path):
        f = line.split()
        if f and f[0] == prog:
            rows.append({"fn": f[1], "sym": f[2], "model": f[3], "dst": int(f[4]), "tmp": int(f[5])})
    return rows


def sequence(r):
    """The model's sequence with the row's registers, immediates zero, and its relocations by
    word index."""
    d, t = r["dst"], r["tmp"]
    if r["model"] == "LE":
        return ([mrs_tp(d), add_imm(d, d, 0, 1), add_imm(d, d, 0, 0), RET],
                {1: "R_AARCH64_TLSLE_ADD_TPREL_HI12", 2: "R_AARCH64_TLSLE_ADD_TPREL_LO12_NC"})
    if r["model"] == "IE":
        return ([adrp(d, 0, 0), ldr64(d, d, 0), mrs_tp(t), add_reg(d, d, t), RET],
                {0: "R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21", 1: "R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC"})
    if r["model"] == "GD":
        return ([STP_FRAME, adrp(0, 0, 0), ldr64(1, 0, 0), add_imm(0, 0, 0, 0), blr(1), mrs_tp(1),
                 add_reg(d, 0, 1), LDP_FRAME, RET],
                {1: "R_AARCH64_TLSDESC_ADR_PAGE21", 2: "R_AARCH64_TLSDESC_LD64_LO12",
                 3: "R_AARCH64_TLSDESC_ADD_LO12", 4: "R_AARCH64_TLSDESC_CALL"})
    raise SystemExit(f"unknown model {r['model']}")


class Elf:
    def __init__(self, path):
        self.path = path
        self.data = open(path, "rb").read()
        self.secs = []  # (name, type, addr, off, size)
        self.secinfo = {}  # section index -> (type, flags, size)
        for line in tool("readelf", "-SW", path).splitlines():
            m = re.match(r"\s*\[\s*(\d+)\]\s+(\S+)\s+(\S+)\s+([0-9a-f]+)\s+([0-9a-f]+)\s+([0-9a-f]+)"
                         r"\s+[0-9a-f]+\s+([A-Za-z]*)\s+\d+\s+\d+\s+\d+\s*$", line)
            if m:
                self.secs.append((m.group(2), m.group(3), int(m.group(4), 16), int(m.group(5), 16),
                                  int(m.group(6), 16)))
                self.secinfo[int(m.group(1))] = (m.group(3), m.group(7), int(m.group(6), 16))
        self.funcs, self.tls, self.tlsattr, self.tlsext = {}, {}, {}, {}  # tlsext: (value, size, shndx)
        for line in tool("readelf", "-sW", path).splitlines():
            f = line.split()
            if len(f) >= 8 and f[0].endswith(":"):
                if f[3] == "FUNC" and f[6] != "UND":
                    self.funcs[f[7]] = (int(f[1], 16), int(f[2], 0))
                elif f[3] == "TLS" and f[6] != "UND":
                    self.tls[f[7]] = int(f[1], 16)
                    self.tlsattr.setdefault(f[7], []).append((f[4], f[5], int(f[2], 0)))
                    self.tlsext.setdefault(f[7], []).append((int(f[1], 16), int(f[2], 0), int(f[6]) if f[6].isdigit() else -1))
        self.pt_tls = None
        for line in tool("readelf", "-lW", path).splitlines():
            f = line.split()
            if f and f[0] == "TLS":
                self.pt_tls = (int(f[2], 16), int(f[-1], 16))

    def words(self, addr, n, text_only=False):
        for name, typ, a, off, size in self.secs:
            if typ == "PROGBITS" and a <= addr and addr + 4 * n <= a + size and (a or name == ".text"):
                o = off + addr - a
                return [int.from_bytes(self.data[o + 4 * i:o + 4 * i + 4], "little") for i in range(n)]
        raise SystemExit(f"{self.path}: no section holds {addr:#x}")

    def tprel(self, sym, shift=0):
        """TPREL(S + A) of `sym`, or of `name+K` (an addend case)."""
        name, _, k = sym.partition("+")
        _, align = self.pt_tls
        return (16 + align - 1) // align * align + self.tls[name] + int(k or 0) + shift


def obj_relocs(path):
    """Per function: [(offset in the function, type, symbol)]."""
    out = tool("objdump", "-dr", "-w", path)
    rel, fn, start = {}, None, 0
    for line in out.splitlines():
        h = re.match(r"^([0-9a-f]+) <([^>]+)>:$", line)
        if h:
            fn, start = h.group(2), int(h.group(1), 16)
            rel[fn] = []
            continue
        for off, typ, sym in re.findall(r"\t([0-9a-f]+): (R_AARCH64_\w+)\t(\S+)", line):
            rel[fn].append((int(off, 16) - start, typ, sym))
    return rel


# The binding, visibility and size (st_size) of each TLS name the generated objects define (the
# local and hidden cases are the point of lx_own_loc and lx_own_hid; lx_big's 1 MiB is what its
# addend accesses, up to lx_big+0xffff8, stay inside), and the type of its section, which must be
# a TLS one (SHF_TLS): PROGBITS for the initialised names, NOBITS for lx_big's zeros, which must
# take no file space. The section must also back it, every byte of the symbol, as assembled.
OBJ_ATTRS = {"lx_own": ("GLOBAL", "DEFAULT", 8), "lx_own_loc": ("LOCAL", "DEFAULT", 8),
             "lx_own_hid": ("GLOBAL", "HIDDEN", 8), "lx_big": ("GLOBAL", "DEFAULT", 1 << 20)}
OBJ_SECTYPE = {"lx_own": "PROGBITS", "lx_own_loc": "PROGBITS", "lx_own_hid": "PROGBITS",
               "lx_big": "NOBITS"}


def check_obj(prog, objp, accp):
    o = Elf(objp)
    rel = obj_relocs(objp)
    rows = read_acc(accp, prog)
    for name, want in OBJ_ATTRS.items():
        if o.tlsattr.get(name) != [want]:
            fail("obj", f"{objp}: the TLS symbol {name} is {o.tlsattr.get(name, 'undefined')}, expected one {want[0]} {want[1]} of {want[2]} bytes")
        # Its section must be a TLS one of its type, and back it: every byte of [st_value,
        # st_value + st_size) in the section.
        for v, z, i in o.tlsext.get(name, []):
            typ, flags, size = o.secinfo.get(i, ("none", "", 0))
            if typ != OBJ_SECTYPE[name] or "T" not in flags:
                fail("obj", f"{objp}: the TLS symbol {name} is in a {typ} section with flags {flags or 'none'}, "
                     f"not a TLS {OBJ_SECTYPE[name]} one")
            elif v + z > size:
                fail("obj", f"{objp}: the TLS symbol {name} (st_value {v:#x}, st_size {z}) is not inside "
                     f"its section's {size} bytes")
    for r in rows:
        want, wrel = sequence(r)
        if r["fn"] not in o.funcs:
            fail("obj", f"{objp}: no function {r['fn']}"); continue
        addr, size = o.funcs[r["fn"]]
        if size != 4 * len(want):
            fail("obj", f"{objp}: {r['fn']} is {size} bytes, its {r['model']} sequence {4 * len(want)}"); continue
        got = o.words(addr, len(want))
        if got != want:
            fail("obj", f"{objp}: {r['fn']} ({r['model']}, x{r['dst']}, x{r['tmp']}): words "
                 f"{' '.join(f'{w:08x}' for w in got)}, expected {' '.join(f'{w:08x}' for w in want)}")
        name, _, k = r["sym"].partition("+")
        target = f"{name}+{int(k):#x}" if k else name
        exp = sorted((4 * i, t, target) for i, t in wrel.items())
        if sorted(rel.get(r["fn"], [])) != exp:
            fail("obj", f"{objp}: {r['fn']}: relocations {sorted(rel.get(r['fn'], []))}, expected {exp}")
    return len(rows)


def dyn_tls_relocs(path):
    """The TLS dynamic relocations: [(offset, type, symbol or '', addend)], from the section
    dump (`readelf -rW`, for the symbol names), which must be exactly the TLS rows of the
    loader's tables (`elf_view.py rows`: DT_RELA's and DT_JMPREL's, through PT_DYNAMIC), row for
    row (offset, type, symbol index, addend)."""
    out, seen = [], []
    for line in tool("readelf", "-rW", path).splitlines():
        f = line.split()
        if len(f) >= 3 and f[2] in TLS_TYPES.values():
            idx = int(f[1], 16) >> 32
            if idx == 0:
                out.append((int(f[0], 16), f[2], "", int(f[3], 16) if len(f) > 3 else 0))
            else:
                add = int(f[-1], 16) if f[-2] == "+" else -int(f[-1], 16)
                out.append((int(f[0], 16), f[2], f[4].split("@")[0], add))
            seen.append((int(f[0], 16), f[2], idx, out[-1][3]))
    loader = []
    for line in tool("python3", "-I", VIEW, "rows", path).splitlines():
        off, typ, idx, add = line.split()
        if int(typ) in TLS_TYPES:
            loader.append((int(off, 16), TLS_TYPES[int(typ)], int(idx), int(add)))
    if sorted(seen) != sorted(loader):
        fail("loader", f"{path}: the section dump's TLS relocations {sorted(seen)[:6]} are not the "
             f"loader tables' {sorted(loader)[:6]} ({len(seen)} and {len(loader)} rows)")
    return out


def treatment(kind, model, sym):
    """What ld leaves of the access: LE (the local-exec words), IE (the initial-exec words, slot
    kept), GD (the descriptor kept), IE>LE, GD>LE or GD>IE (relaxed). From the relaxation matrix of
    step 20.0 (U, A, 2.42, H), docs/ASM-aarch64.md: in an executable every access to a symbol the
    executable defines becomes local-exec, and one to a shared library's symbol initial-exec;
    a shared library keeps both (and has no initial-exec alongside a descriptor here)."""
    if kind == "exe":
        local = sym in DEFINED_IN_EXE
        return {"LE": "LE", "IE": "IE>LE" if local else "IE", "GD": "GD>LE" if local else "GD>IE"}[model]
    return {"IE": "IE", "GD": "GD"}[model]


def check_link(kind, image, objp, accp, prog, shift=0):
    e, o = Elf(image), Elf(objp)
    rows = read_acc(accp, prog)
    dyn = dyn_tls_relocs(image)
    used, tally = set(), {}

    def slot(rtype, sym, fn):
        """The one dynamic relocation of type rtype for sym: by name, or index 0 and its offset."""
        if kind == "shared" and sym in LOCAL_IN_LIB:
            hits = [d for d in dyn if d[1] == rtype and d[2] == "" and d[3] == e.tls[sym]]
            how = f"symbol index 0, addend {e.tls[sym]:#x}"
        else:
            hits = [d for d in dyn if d[1] == rtype and d[2] == sym and d[3] == 0]
            how = f"symbol {sym}"
        if len(hits) != 1:
            fail("slot", f"{image}: {fn}: {len(hits)} {rtype} relocations with {how}, expected 1")
            return None
        used.add(hits[0])
        return hits[0][0]

    for r in rows:
        tmpl, wrel = sequence(r)
        addr, size = e.funcs.get(r["fn"], (None, 0))
        if addr is None or size != 4 * len(tmpl):
            fail("link", f"{image}: no function {r['fn']} of {4 * len(tmpl)} bytes"); continue
        oaddr, _ = o.funcs[r["fn"]]
        want = o.words(oaddr, len(tmpl))
        t = treatment(kind, r["model"], r["sym"])
        tally[t] = tally.get(t, 0) + 1
        need_tp = t in ("LE", "IE>LE", "GD>LE")
        if need_tp:
            tp = e.tprel(r["sym"], shift)
            if not 0 <= tp < 1 << 24:
                fail("tprel", f"{image}: {r['fn']}: TPREL {tp:#x} out of [0, 2^24)")
        s = None
        if t in ("IE", "GD>IE"):
            s = slot("R_AARCH64_TLS_TPREL64", r["sym"], r["fn"])
        elif t == "GD":
            s = slot("R_AARCH64_TLSDESC", r["sym"], r["fn"])
        if s is None and t in ("IE", "GD>IE", "GD"):
            continue
        for i, rt in wrel.items():
            w, pc = want[i], addr + 4 * i
            reg = w & 0x1F
            if t == "LE":
                w |= ((tp >> 12 if rt.endswith("HI12") else tp) & 0xFFF) << 10
            elif t == "IE>LE":
                w = movz16(reg, tp >> 16) if rt.endswith("PAGE21") else movk0(reg, tp)
            elif t in ("IE", "GD"):
                if rt.endswith("PAGE21"):
                    w = adrp(reg, s, pc)
                elif rt.endswith("LD64_LO12") or rt.endswith("LO12_NC"):
                    w |= (s & 0xFFF) >> 3 << 10
                elif rt.endswith("ADD_LO12"):
                    w |= (s & 0xFFF) << 10
            elif t == "GD>LE":
                w = {"R_AARCH64_TLSDESC_ADR_PAGE21": movz16(0, tp >> 16),
                     "R_AARCH64_TLSDESC_LD64_LO12": movk0(0, tp)}.get(rt, NOP)
            elif t == "GD>IE":
                w = {"R_AARCH64_TLSDESC_ADR_PAGE21": adrp(0, s, pc),
                     "R_AARCH64_TLSDESC_LD64_LO12": ldr64(0, 0, s & 0xFFF)}.get(rt, NOP)
            want[i] = w
        got = e.words(addr, len(tmpl))
        if got != want:
            fail("link", f"{image}: {r['fn']} ({r['model']} {r['sym']}, {t}): words "
                 f"{' '.join(f'{w:08x}' for w in got)}, expected {' '.join(f'{w:08x}' for w in want)}")
    extra = [d for d in dyn if d not in used]
    if extra:
        fail("slot", f"{image}: TLS dynamic relocations no accessor uses: {extra}")
    return len(rows), tally


def obj_tls_defs(path):
    """The object's TLS definitions: name -> (binding, offset in its section, the section's
    alignment, whether it is SHF_MERGE), read from its section headers and symbol table."""
    d = open(path, "rb").read()
    shoff, = struct.unpack_from("<Q", d, 0x28)
    shentsize, shnum = struct.unpack_from("<HH", d, 0x3A)
    secs = [struct.unpack_from("<IIQQQQIIQQ", d, shoff + i * shentsize) for i in range(shnum)]
    out = {}
    for _, typ, _, _, off, size, link, _, _, ent in secs:
        if typ != 2:  # SHT_SYMTAB
            continue
        strs = secs[link][4]
        for e in range(off, off + size, ent):
            nm, info, _, shndx, value, _ = struct.unpack_from("<IBBHQQ", d, e)
            if info & 0xF != 6 or shndx == 0 or shndx >= 0xFF00:  # STT_TLS, defined
                continue
            name = d[strs + nm:d.index(b"\0", strs + nm)].decode()
            flags, align = secs[shndx][2], secs[shndx][8]
            out[name] = (info >> 4, value, align, bool(flags & 0x10))
    return out


def note_bound(defs, sym):
    """The bound the local-exec note specification gives (docs/ASM-aarch64.md, "The local-exec
    note"): max(16, a) + the symbol's offset in its section + A for a strong or local definition
    in the unit, a its section's alignment; 16 + A in a mergeable section; none (`-`) for a weak
    definition or a name the unit does not define."""
    name, _, k = sym.partition("+")
    if name not in defs or defs[name][0] == 2:  # undefined here, or STB_WEAK
        return None
    bind, off, align, merge = defs[name]
    return (16 if merge else max(16, align) + off) + int(k or 0)


def check_notes(image, objp, accp, notesp, prog):
    e = Elf(image)
    defs = obj_tls_defs(objp)
    rows = {r["fn"]: r for r in read_acc(accp, prog) if r["model"] == "LE"}
    seen = set()
    for line in open(notesp):
        p, fn, sym, bound, flag = line.split()
        if p != prog:
            continue
        seen.add(fn)
        if fn not in rows or rows[fn]["sym"] != sym:
            fail("note", f"the note names {fn} ({sym}), which is no local-exec accessor of {sym}"); continue
        tp = e.tprel(sym)
        want = note_bound(defs, sym)
        # The range flag ("out of range if linked as written") exactly when the specification's
        # bound reaches 2^24, TLSLE_ADD_TPREL_HI12's limit.
        wflag = "-" if want is None else "range" if want >= 1 << 24 else "in"
        if flag != wflag:
            fail("note", f"{image}: {fn}: the note's range flag {flag} for {sym}, not {wflag} "
                 f"(the specification's bound {'-' if want is None else want})")
        if bound == "-" or want is None:
            if (bound == "-") != (want is None):
                fail("note", f"{image}: {fn}: the note's bound {bound} for {sym}, the specification's "
                     f"{'-' if want is None else want}")
            continue
        b = int(bound)
        if b != want:
            fail("note", f"{image}: {fn}: the note's bound {b} for {sym}, not the specification's {want} "
                 f"(max(16, the section's alignment) + the offset in it + the addend, from {objp})")
        if b > tp or (sym.partition("+")[0] in OWN_TDATA and b != tp):
            fail("note", f"{image}: {fn}: the note's bound {b} for {sym}, the linked TPREL {tp}"
                 f"{' (exact expected: .tdata starts the segment)' if sym in OWN_TDATA else ''}")
    for fn in rows:
        if fn not in seen:
            fail("note", f"the note does not list {fn}")
    return len(rows)


def main(argv):
    if argv[:1] == ["obj"] and len(argv) == 4:
        n = check_obj(*argv[1:])
        what = f"{n} accessors' words and relocations in {argv[2]}"
    elif argv[:1] == ["link"] and len(argv) in (6, 7):
        n, tally = check_link(*argv[1:6], shift=int(argv[6]) if len(argv) == 7 else 0)
        what = f"{n} accessors in {argv[2]} ({', '.join(f'{k} {v}' for k, v in sorted(tally.items()))})"
    elif argv[:1] == ["notes"] and len(argv) == 6:
        n = check_notes(*argv[1:])
        what = f"the note's bounds of {n} local-exec accessors against {argv[1]}"
    else:
        print(__doc__)
        return 2
    for f in fails[:40]:
        print(f)
    if fails:
        return 1
    print(f"check_tls: ok: {what}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
