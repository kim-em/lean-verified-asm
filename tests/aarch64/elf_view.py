#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The loader's view of an AArch64 ELF image, and the image kinds the AArch64 harnesses claim.

The view is what the kernel and the dynamic loader read, and nothing else:
- the ELF header's `e_type`;
- the program headers: `PT_INTERP` (its string read at `p_offset`, as the kernel reads it),
  `PT_DYNAMIC` and the `PT_LOAD` segments;
- the dynamic tags, read through `PT_DYNAMIC` at its address mapped through the `PT_LOAD`
  segments, as the loader reads them in memory. That covers `DT_NEEDED` (its strings through
  `DT_STRTAB`), `DT_FLAGS`, `DT_FLAGS_1`, `DT_TEXTREL`, `DT_BIND_NOW`, and the relocation tables
  `DT_RELA`/`DT_RELASZ` and `DT_JMPREL`/`DT_PLTRELSZ` point to.

Section headers are not part of the view. The `rels` rule reads them only to compare the
loader's relocation tables with the sections whose dump (`readelf -r`) the harnesses read.

    elf_view.py check IMAGE KIND [RULE...]
        IMAGE is a KIND image, and every RULE holds. KIND is one of:
          static  ET_EXEC, no PT_INTERP and no PT_DYNAMIC (a static executable);
          exec    ET_EXEC with PT_INTERP and PT_DYNAMIC (a dynamically linked executable);
          pie     ET_DYN with DF_1_PIE, PT_INTERP and PT_DYNAMIC;
          shared  ET_DYN with PT_DYNAMIC, not DF_1_PIE (a shared library).
        Every image with PT_DYNAMIC must have no TEXTREL (DT_TEXTREL, or DF_TEXTREL in DT_FLAGS).
        A RULE is one of:
          needs=LIB  a DT_NEEDED entry LIB;
          lazy       not bound at load time: no DT_BIND_NOW, DF_BIND_NOW or DF_1_NOW;
          now        bound at load time: one of those;
          has=TAG, lacks=TAG  the dynamic tag DT_TAG present, or absent (TAG as in `show`);
          rels       the loader reads the relocations the dumps show, and nothing else:
                     - the tables DT_RELA/DT_RELASZ and DT_JMPREL/DT_PLTRELSZ (each tag exactly
                       once if either of its pair is there, DT_PLTREL DT_RELA, sizes whole
                       24-byte rows) are, as (address, size), exactly the allocated non-empty
                       SHT_RELA sections, each at the file offset its address maps to, so the
                       sections' rows (`readelf -r`) are the loader's bytes;
                     - DT_RELAENT is one 24 exactly when there is DT_RELA;
                     - DT_RELACOUNT (0 if absent): the loader takes DT_RELA's first that many
                       rows as R_AARCH64_RELATIVE without reading their type (glibc's
                       elf_dynamic_do_Rela), so each must be one, with symbol index 0 (later
                       rows, relative ones included, it processes by their type); DT_JMPREL
                       must have no relative row;
                     - each section's sh_link symbol table, through which the dump names a row's
                       symbol, is the SHT_DYNSYM at DT_SYMTAB, and its string table the one at
                       DT_STRTAB of DT_STRSZ bytes, each at the file offset its address maps to
                       (a section of symbol-less rows may have none);
                     - no tag this view does not model the processing of: DT_REL, DT_RELR and
                       their companions, DT_RELCOUNT, Android's packed tables,
                       DT_AARCH64_VARIANT_PCS, or any tag not named in `TAGS`; and no SHT_REL
                       or SHT_RELR section.
        Every tag but DT_NEEDED, DT_AUXILIARY and DT_FILTER must appear at most once. The
        verdict comes after every rule, so an error any rule finds in the view fails it.
        Prints `FAIL: IMAGE: ...` per failure and exits 1; exits 0 silently otherwise.
    elf_view.py tag IMAGE TAG
        Prints the value of IMAGE's one DT_TAG (read through PT_DYNAMIC); exits 1 unless there
        is exactly one.
    elf_view.py rows IMAGE
        Prints the rows the loader processes, DT_RELA's and then DT_JMPREL's, one per line:
        `OFFSET TYPE SYMINDEX ADDEND` (the offset in hex, the others in decimal).
    elf_view.py kind IMAGE
        Prints IMAGE's kind (as above), or `other (WHY)`.
    elf_view.py show IMAGE
        Prints the view: `kind K`, `interp PATH`, `needed LIB...`, `tags TAG...`,
        `flags FLAG...` and `flags_1 FLAG...`, one line each.
    elf_view.py patch IMAGE OUT TAG=VALUE | +TAG=VALUE | nodynamic
        Writes a copy of IMAGE to OUT with one change, read through PT_DYNAMIC:
        - TAG=VALUE: the one DT_TAG entry set to VALUE;
        - +TAG=VALUE: a DT_TAG entry of VALUE appended, in the terminator's slot, when the
          entry after it is a DT_NULL too (a spare slot, which `ld --spare-dynamic-tags`
          reserves);
        - nodynamic: PT_DYNAMIC's program header made PT_NULL, its sections intact.
        These are the harnesses' negative controls. Exits 1 if there is no single such entry,
        no spare slot, or no such header.

Exits 2 when IMAGE is not an ELF64 little-endian AArch64 file, and 3 when it cannot be read
(truncated, or offsets outside it): neither is ever a check's verdict, which is 1.
"""
import struct
import sys

ET_EXEC, ET_DYN = 2, 3
PT_LOAD, PT_DYNAMIC, PT_INTERP = 1, 2, 3
SHT_RELA, SHT_REL, SHT_RELR, SHT_DYNSYM, SHT_STRTAB, SHF_ALLOC = 4, 9, 19, 11, 3, 2
TAGS = {
    1: "NEEDED", 2: "PLTRELSZ", 3: "PLTGOT", 4: "HASH", 5: "STRTAB", 6: "SYMTAB", 7: "RELA",
    8: "RELASZ", 9: "RELAENT", 10: "STRSZ", 11: "SYMENT", 12: "INIT", 13: "FINI", 14: "SONAME",
    15: "RPATH", 16: "SYMBOLIC", 17: "REL", 18: "RELSZ", 19: "RELENT", 20: "PLTREL", 21: "DEBUG",
    22: "TEXTREL", 23: "JMPREL", 24: "BIND_NOW", 25: "INIT_ARRAY", 26: "FINI_ARRAY",
    27: "INIT_ARRAYSZ", 28: "FINI_ARRAYSZ", 29: "RUNPATH", 30: "FLAGS", 32: "PREINIT_ARRAY",
    33: "PREINIT_ARRAYSZ", 35: "RELRSZ", 36: "RELR", 37: "RELRENT",
    0x6FFFFEF5: "GNU_HASH", 0x6FFFFEF6: "TLSDESC_PLT", 0x6FFFFEF7: "TLSDESC_GOT",
    0x6FFFFFF0: "VERSYM", 0x6FFFFFF9: "RELACOUNT", 0x6FFFFFFA: "RELCOUNT", 0x6FFFFFFB: "FLAGS_1",
    0x6FFFFFFC: "VERDEF", 0x6FFFFFFD: "VERDEFNUM", 0x6FFFFFFE: "VERNEED", 0x6FFFFFFF: "VERNEEDNUM",
}
TAGS.update({0x6000000F: "ANDROID_REL", 0x60000010: "ANDROID_RELSZ", 0x60000011: "ANDROID_RELA",
             0x60000012: "ANDROID_RELASZ", 0x6FFFFDF4: "GNU_FLAGS_1", 0x70000001: "AARCH64_BTI_PLT",
             0x70000003: "AARCH64_PAC_PLT", 0x70000005: "AARCH64_VARIANT_PCS"})
BYNAME = {v: k for k, v in TAGS.items()}
# The tags that change how the loader reads or applies relocations, beyond DT_RELA and
# DT_JMPREL as modelled here: the rels rule refuses them (and any tag not in TAGS).
UNMODELLED = {"REL", "RELSZ", "RELENT", "RELCOUNT", "RELR", "RELRSZ", "RELRENT", "ANDROID_REL",
              "ANDROID_RELSZ", "ANDROID_RELA", "ANDROID_RELASZ", "AARCH64_VARIANT_PCS"}
R_AARCH64_RELATIVE = 1027
REPEATABLE = {1, 0x7FFFFFFD, 0x7FFFFFFF}  # DT_NEEDED, DT_AUXILIARY, DT_FILTER
DF = {0x1: "ORIGIN", 0x2: "SYMBOLIC", 0x4: "TEXTREL", 0x8: "BIND_NOW", 0x10: "STATIC_TLS"}
DF_1 = {0x1: "NOW", 0x2: "GLOBAL", 0x4: "GROUP", 0x8: "NODELETE", 0x80: "INITFIRST",
        0x800: "NODEFLIB", 0x08000000: "PIE"}


def names(bits, table):
    out = [n for b, n in sorted(table.items()) if bits & b]
    rest = bits & ~sum(table)
    return out + ([f"{rest:#x}"] if rest else [])


class View:
    """The loader's view of one image; `errs` collects what cannot be read as the loader would."""

    def __init__(self, path):
        self.path = path
        d = self.data = open(path, "rb").read()
        if d[:4] != b"\x7fELF" or d[4] != 2 or d[5] != 1 or struct.unpack_from("<H", d, 18)[0] != 183:
            print(f"elf_view: {path} is not an ELF64 little-endian AArch64 file")
            raise SystemExit(2)
        self.errs = []
        self.type, = struct.unpack_from("<H", d, 16)
        phoff, = struct.unpack_from("<Q", d, 0x20)
        phentsize, phnum = struct.unpack_from("<HH", d, 0x36)
        self.phdrs = []  # (index, type, offset, vaddr, filesz, memsz)
        for i in range(phnum):
            t, _, off, va, _, fsz, msz, _ = struct.unpack_from("<IIQQQQQQ", d, phoff + i * phentsize)
            self.phdrs.append((i, t, off, va, fsz, msz))
        self.loads = [p for p in self.phdrs if p[1] == PT_LOAD]
        interp = [p for p in self.phdrs if p[1] == PT_INTERP]
        dyn = [p for p in self.phdrs if p[1] == PT_DYNAMIC]
        self.interp = self.dynamic = None
        if len(interp) > 1:
            self.errs.append(f"{len(interp)} PT_INTERP headers")
        elif interp:
            _, _, off, _, fsz, _ = interp[0]
            s = d[off:off + fsz]
            if not s or s[-1] != 0 or b"\0" in s[:-1] or len(s) < 2:
                self.errs.append("PT_INTERP is not one NUL-terminated path")
            else:
                self.interp = s[:-1].decode("latin-1")
        self.tags = []  # (tag, value), in order, up to DT_NULL
        if len(dyn) > 1:
            self.errs.append(f"{len(dyn)} PT_DYNAMIC headers")
        elif dyn:
            self.dynamic = dyn[0]
            _, _, _, va, _, msz = dyn[0]
            o = self.offset(va, msz)
            if o is None:
                self.errs.append(f"PT_DYNAMIC ({va:#x}, {msz:#x} bytes) is not in a PT_LOAD segment's file bytes")
            else:
                for e in range(o, o + msz - msz % 16, 16):
                    t, v = struct.unpack_from("<qQ", d, e)
                    if t == 0:
                        break
                    self.tags.append((t, v))
                else:
                    self.errs.append("PT_DYNAMIC has no DT_NULL")
        # Every tag but the list ones (DT_NEEDED, DT_AUXILIARY, DT_FILTER) is a singleton: a
        # second one is an error, whichever check would read it.
        for t in sorted({t for t, _ in self.tags} - REPEATABLE):
            n = sum(1 for u, _ in self.tags if u == t)
            if n > 1:
                self.errs.append(f"{n} DT_{TAGS.get(t, hex(t))} entries")
        self.flags = self.one("FLAGS") or 0
        self.flags_1 = self.one("FLAGS_1") or 0
        self.needed = []
        strtab, strsz = self.one("STRTAB"), self.one("STRSZ")
        for t, v in self.tags:
            if t == 1:
                o = self.offset(strtab, strsz) if strtab is not None and strsz is not None else None
                if o is None or v >= strsz:
                    self.errs.append("a DT_NEEDED string outside DT_STRTAB")
                    continue
                self.needed.append(d[o + v:o + strsz].split(b"\0", 1)[0].decode("latin-1"))

    def offset(self, va, size):
        """The file offset of the loaded bytes [va, va + size), or None if no PT_LOAD's file bytes hold them."""
        for _, _, off, pva, fsz, _ in self.loads:
            if pva <= va and va + size <= pva + fsz:
                return off + va - pva
        return None

    def all(self, name):
        return [v for t, v in self.tags if t == BYNAME[name]]

    def one(self, name):
        vs = self.all(name)
        if len(vs) > 1 and f"{len(vs)} DT_{name} entries" not in self.errs:
            self.errs.append(f"{len(vs)} DT_{name} entries")
        return vs[0] if vs else None

    def has(self, name):
        return bool(self.all(name))

    def textrel(self):
        return self.has("TEXTREL") or bool(self.flags & 0x4)

    def now(self):
        return self.has("BIND_NOW") or bool(self.flags & 0x8) or bool(self.flags_1 & 0x1)

    def kind(self):
        """The image's kind, or `other (WHY)`."""
        if self.errs:
            return f"other ({'; '.join(self.errs)})"
        i, dy = self.interp is not None, self.dynamic is not None
        pie = bool(self.flags_1 & 0x08000000)
        if self.type == ET_EXEC and not i and not dy:
            return "static"
        if self.type == ET_EXEC and i and dy and not pie:
            return "exec"
        if self.type == ET_DYN and pie and i and dy:
            return "pie"
        if self.type == ET_DYN and dy and not pie:
            return "shared"
        t = {ET_EXEC: "ET_EXEC", ET_DYN: "ET_DYN"}.get(self.type, f"e_type {self.type}")
        return (f"other ({t}{', DF_1_PIE' if pie else ''}, "
                f"{'a' if i else 'no'} PT_INTERP, {'a' if dy else 'no'} PT_DYNAMIC)")

    def table(self, a, z):
        """The loader's table DT_a/DT_z: (address, size, its rows [(offset, type, symbol index,
        addend)]), None if it has neither tag; failures go to `errs`-like lists by the caller."""
        if not (self.has(a) or self.has(z)):
            return None
        if len(self.all(a)) != 1 or len(self.all(z)) != 1:
            return f"not exactly one DT_{a} and one DT_{z}"
        va, sz = self.all(a)[0], self.all(z)[0]
        o = self.offset(va, sz)
        if sz % 24:
            return f"DT_{z} {sz:#x} is not a whole number of 24-byte Elf64_Rela rows"
        if sz and o is None:
            return f"the DT_{a} table ({va:#x}, {sz:#x} bytes) is not in a PT_LOAD segment's file bytes"
        rows = []
        for e in range(o or 0, (o or 0) + sz, 24):
            off, info, add = struct.unpack_from("<QQq", self.data, e)
            rows.append((off, info & 0xFFFFFFFF, info >> 32, add))
        return va, sz, rows

    def rows_at(self, va, size):
        """The Elf64_Rela rows at the loaded bytes [va, va + size)."""
        o = self.offset(va, size)
        if o is None:
            return []
        return [(off, info & 0xFFFFFFFF, info >> 32, add) for off, info, add in
                (struct.unpack_from("<QQq", self.data, e) for e in range(o, o + size - size % 24, 24))]

    def rows(self):
        """Every row the loader processes: DT_RELA's, then DT_JMPREL's (each a failure string if unreadable)."""
        out = []
        for a, z in (("RELA", "RELASZ"), ("JMPREL", "PLTRELSZ")):
            t = self.table(a, z)
            if isinstance(t, tuple):
                out += t[2]
        return out

    def rels(self):
        """The failures of the `rels` rule."""
        out, d = [], self.data
        for t, _ in self.tags:
            n = TAGS.get(t)
            if n is None or n in UNMODELLED:
                out.append(f"has DT_{n or hex(t)}, which this view does not model")
        if self.has("JMPREL") and self.one("PLTREL") != 7:
            out.append("DT_PLTREL is not DT_RELA")
        tables, relative = set(), {}
        for a, z in (("RELA", "RELASZ"), ("JMPREL", "PLTRELSZ")):
            t = self.table(a, z)
            if t is None:
                continue
            if isinstance(t, str):
                out.append(t)
                continue
            va, sz, rows = t
            if sz:
                tables.add((va, sz))
            relative[a] = [i for i, r in enumerate(rows) if r[1] == R_AARCH64_RELATIVE]
            if a == "RELA":
                # The loader takes the first DT_RELACOUNT rows as R_AARCH64_RELATIVE without
                # reading their type (glibc's elf_dynamic_do_Rela), and processes the rest by
                # their type, relative rows among them: the prefix must be relative rows, each
                # with symbol index 0.
                n = self.one("RELACOUNT") or 0
                bad = [i for i in range(min(n, len(rows))) if rows[i][1] != R_AARCH64_RELATIVE or rows[i][2]]
                if n > len(rows):
                    out.append(f"DT_RELACOUNT {n} exceeds DT_RELA's {len(rows)} rows")
                elif bad:
                    out.append(f"DT_RELACOUNT {n}, but DT_RELA's row {bad[0]} is not an R_AARCH64_RELATIVE "
                               f"with symbol index 0 (type {rows[bad[0]][1]}, symbol {rows[bad[0]][2]})")
        if self.has("RELA") != self.has("RELAENT") or (self.has("RELAENT") and self.one("RELAENT") != 24):
            out.append(f"DT_RELAENT is {self.all('RELAENT') or 'absent'}, not one 24 with DT_RELA")
        if self.has("RELACOUNT") and not self.has("RELA"):
            out.append("DT_RELACOUNT without DT_RELA")
        if relative.get("JMPREL"):
            out.append("DT_JMPREL has R_AARCH64_RELATIVE rows")
        shoff, = struct.unpack_from("<Q", d, 0x28)
        shentsize, shnum = struct.unpack_from("<HH", d, 0x3A)
        secs = set()
        sh = [struct.unpack_from("<IIQQQQI", d, shoff + i * shentsize) for i in range(shnum)]
        for _, typ, flags, addr, off, size, link in sh:
            if typ in (SHT_REL, SHT_RELR) and flags & SHF_ALLOC:
                out.append(f"has an allocated {'SHT_REL' if typ == SHT_REL else 'SHT_RELR'} section")
            if typ == SHT_RELA and flags & SHF_ALLOC and size:
                secs.add((addr, size))
                if self.offset(addr, size) != off:
                    out.append(f"the SHT_RELA section at {addr:#x} is not at the file offset its address maps to")
                # The dump names a row's symbol through the section's sh_link symbol table and
                # that table's string table; the loader through DT_SYMTAB and DT_STRTAB. They
                # must be the same tables, at the file offsets their addresses map to.
                if link == 0 and all(r[2] == 0 for r in self.rows_at(addr, size)):
                    continue
                st = sh[link] if 0 < link < shnum else None
                ss = sh[st[6]] if st and 0 < st[6] < shnum else None
                if (st is None or st[1] != SHT_DYNSYM or st[3] != self.one("SYMTAB")
                        or self.offset(st[3], st[5]) != st[4]):
                    out.append(f"the SHT_RELA section at {addr:#x}: its symbol table is not DT_SYMTAB's "
                               f"(sh_link {link}, at {st[3] if st else 0:#x}; DT_SYMTAB {self.one('SYMTAB') or 0:#x})")
                elif (ss is None or ss[1] != SHT_STRTAB or ss[3] != self.one("STRTAB") or ss[5] != self.one("STRSZ")
                        or self.offset(ss[3], ss[5]) != ss[4]):
                    out.append(f"the SHT_RELA section at {addr:#x}: its symbol table's strings are not "
                               f"DT_STRTAB's (at {ss[3] if ss else 0:#x}; DT_STRTAB {self.one('STRTAB') or 0:#x})")
        if tables != secs:
            fmt = lambda s: ", ".join(f"({a:#x}, {z:#x})" for a, z in sorted(s)) or "none"
            out.append(f"the loader's relocation tables [{fmt(tables)}] are not the relocation "
                       f"sections [{fmt(secs)}]")
        return out


def check(path, kind, rules):
    v = View(path)
    got = v.kind()
    known = len(v.errs)  # the errors the kind already reports
    out = []
    if got != kind:
        out.append(f"a {got} image, not {kind}")
    if v.dynamic is not None and v.textrel():
        out.append("has TEXTREL")
    for r in rules:
        key, _, arg = r.partition("=")
        if key == "needs":
            if arg not in v.needed:
                out.append(f"does not need {arg} (DT_NEEDED: {' '.join(v.needed) or 'none'})")
        elif r == "lazy":
            if v.now():
                out.append("is bound at load time (DT_BIND_NOW, DF_BIND_NOW or DF_1_NOW)")
        elif r == "now":
            if not v.now():
                out.append("is not bound at load time (no DT_BIND_NOW, DF_BIND_NOW or DF_1_NOW)")
        elif key in ("has", "lacks") and arg in BYNAME:
            if v.has(arg) != (key == "has"):
                out.append(f"{'has no' if key == 'has' else 'has'} DT_{arg}")
        elif r == "rels":
            out += v.rels()
        else:
            print(f"elf_view: unknown rule {r}")
            raise SystemExit(2)
    # The verdict comes after every rule: an error any of them recorded in the view (a
    # duplicate tag one of them read, say) fails it too.
    out += v.errs[known:]
    for m in out:
        print(f"FAIL: {path}: {m}")
    return 1 if out else 0


def show(path):
    v = View(path)
    print(f"kind {v.kind()}")
    print(f"interp {v.interp or '-'}")
    print("needed", *v.needed)
    print("tags", *[TAGS.get(t, f"{t:#x}") for t, _ in v.tags])
    print("flags", *names(v.flags, DF))
    print("flags_1", *names(v.flags_1, DF_1))
    return 0


def patch(path, out, what):
    v = View(path)
    d = bytearray(v.data)
    phoff, = struct.unpack_from("<Q", d, 0x20)
    phentsize, = struct.unpack_from("<H", d, 0x36)
    if what == "nodynamic":
        if v.dynamic is None:
            return 1
        struct.pack_into("<I", d, phoff + v.dynamic[0] * phentsize, 0)
    elif what.startswith("+"):
        # Append: the entry goes in the terminator's slot, and the DT_NULL after it (a spare
        # slot, `ld --spare-dynamic-tags`) becomes the terminator.
        name, _, val = what[1:].partition("=")
        if v.dynamic is None or name not in BYNAME:
            return 1
        msz = v.dynamic[5]
        base = v.offset(v.dynamic[3], msz)
        at = base + 16 * len(v.tags)
        if 16 * (len(v.tags) + 2) > msz or struct.unpack_from("<q", d, at + 16)[0] != 0:
            return 1
        struct.pack_into("<qQ", d, at, BYNAME[name], int(val, 0))
    else:
        name, _, val = what.partition("=")
        if v.dynamic is None or name not in BYNAME or len(v.all(name)) != 1:
            return 1
        base = v.offset(v.dynamic[3], v.dynamic[5])
        i = [t for t, _ in v.tags].index(BYNAME[name])
        struct.pack_into("<Q", d, base + 16 * i + 8, int(val, 0))
    open(out, "wb").write(d)
    return 0


def rows(path):
    for off, typ, sym, add in View(path).rows():
        print(f"{off:x} {typ} {sym} {add}")
    return 0


def main(argv):
    if len(argv) == 3 and argv[0] == "tag":
        vs = View(argv[1]).all(argv[2]) if argv[2] in BYNAME else []
        print(*vs)
        return 0 if len(vs) == 1 else 1
    if len(argv) == 2 and argv[0] == "rows":
        return rows(argv[1])
    if len(argv) >= 3 and argv[0] == "check":
        return check(argv[1], argv[2], argv[3:])
    if len(argv) == 2 and argv[0] == "kind":
        print(View(argv[1]).kind())
        return 0
    if len(argv) == 2 and argv[0] == "show":
        return show(argv[1])
    if len(argv) == 4 and argv[0] == "patch":
        return patch(*argv[1:])
    print(__doc__)
    return 2


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except (OSError, struct.error, ValueError, IndexError) as e:
        # A reader error is not a check's verdict: exit 3, never the failures' 1.
        print(f"elf_view: cannot read {sys.argv[2:3]}: {e!r}")
        sys.exit(3)
