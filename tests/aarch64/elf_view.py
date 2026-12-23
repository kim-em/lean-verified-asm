#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""The loader's view of an AArch64 ELF image, and the image kinds the AArch64 harnesses claim.

The view is what the kernel and the dynamic loader read, and nothing else:
- the ELF header's `e_type`;
- the program headers: `PT_INTERP` (its string read at `p_offset`, as the kernel reads it),
  `PT_DYNAMIC`, the `PT_LOAD` segments and `PT_GNU_STACK` (whose flags the kernel and the
  loader take for the stack's);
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
        Every image must have exactly one PT_GNU_STACK, with p_flags exactly PF_R | PF_W (a
        stack that is not executable; without the header the kernel's default would be).
        A RULE is one of:
          needs=LIB  a DT_NEEDED entry LIB;
          needed=LIB,LIB...  exactly these DT_NEEDED entries, in this order;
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
    elf_view.py patch IMAGE OUT TAG=VALUE | +TAG=VALUE | nodynamic | word@VA=VALUE
        Writes a copy of IMAGE to OUT with one change, read through PT_DYNAMIC or, for word@,
        the PT_LOAD segments:
        - TAG=VALUE: the one DT_TAG entry set to VALUE;
        - +TAG=VALUE: a DT_TAG entry of VALUE appended, in the terminator's slot, when the
          entry after it is a DT_NULL too (a spare slot, which `ld --spare-dynamic-tags`
          reserves);
        - nodynamic: PT_DYNAMIC's program header made PT_NULL, its sections intact;
        - word@VA=VALUE: the 32-bit little-endian word loaded at address VA set to VALUE (an
          instruction replaced).
        These are the harnesses' negative controls. Exits 1 if there is no single such entry,
        no spare slot, no such header, or no PT_LOAD's file bytes hold the word.
    elf_view.py property IMAGE
        Prints the AArch64 feature set (GNU_PROPERTY_AARCH64_FEATURE_1_AND) as the loader reads
        it: from the one PT_GNU_PROPERTY segment's bytes at its address, mapped through the
        PT_LOAD segments (and at its p_offset in the file, which must agree), with p_align 8
        (ELF64's; glibc's loader ignores the segment otherwise), parsed as
        NT_GNU_PROPERTY_TYPE_0 notes named "GNU". The set is printed as `readelf -n` prints it
        (`BTI, PAC`, `BTI`, `PAC`, `GCS` ..., comma-separated), `none` when the image has no
        PT_GNU_PROPERTY or the segment has no such property. Exits 1, printing `FAIL: IMAGE:
        ...`, for two or more PT_GNU_PROPERTY headers, a p_align other than 8, a segment no
        PT_LOAD maps, a malformed note or property, or the property twice.
    elf_view.py dynsym IMAGE INDEX
        Prints `NAME VALUE SHNDX` (VALUE in hex, SHNDX `UND` for 0) of the dynamic symbol
        INDEX, as the loader reads it: the Elf64_Sym at DT_SYMTAB + 24 INDEX and its name at
        DT_STRTAB (within DT_STRSZ), both through PT_DYNAMIC and the PT_LOAD segments.
        Exits 1, printing `FAIL: IMAGE: ...`, when they cannot be read so.
    elf_view.py lookup IMAGE NAME
        Looks NAME up as the loader does when IMAGE provides it: through DT_GNU_HASH (its Bloom
        filter, bucket and chain) and through DT_HASH, each one the image has (at least one), via
        PT_DYNAMIC, reading DT_SYMTAB and DT_STRTAB as `dynsym` does. Prints `INDEX VALUE BIND
        TYPE` (VALUE in hex) of the definition found. Exits 1, printing `FAIL: IMAGE: ...`, when
        a table does not find a defined (SHN_UNDEF excluded) global or weak NAME, or the tables
        disagree.
    elf_view.py stacknote OBJ...
        Each relocatable object OBJ (ET_REL, read through its section headers) has exactly one
        .note.GNU-stack section, an empty SHT_PROGBITS one with no flags (sh_flags 0, sh_size
        0): the printer's promise, checked on every object a harness assembles from its output.
        Prints `FAIL: OBJ: ...` per failure and exits 1; exits 0 silently otherwise.
    elf_view.py tls OBJ
        Prints the TLS records of the relocatable object OBJ (ET_REL), the assembler's output
        rather than the loader's view, read through its section headers, sorted, one per line:
          sec NAME TYPE FLAGS SIZE ALIGN        each SHF_TLS section (FLAGS the whole sh_flags
                                                mask, in hex);
          data NAME +0xOFF HEX                  each 8-byte chunk of such a section's file bytes
                                                that is not all zero (the rest are zero);
          sym NAME BIND VIS TYPE WHERE VALUE SIZE
                                                each STT_TLS symbol (but the `$x`/`$d` mapping
                                                symbols) and each symbol a `rel` record names
                                                (WHERE its section, UND, ABS or COM; a section
                                                symbol's NAME `[SECTION]`);
          rel SECTION AT TYPE TARGET            each relocation of a TLS type, against an
                                                STT_TLS symbol, into an SHF_TLS section, or of
                                                any type whose written bytes (r_offset, plus its
                                                type's width) meet a `text` function (AT
                                                `FUNC+0xOFF` inside the FUNC symbol that covers
                                                it, else `+0xOFF`; TARGET the symbol and its
                                                signed addend, `lx_v+0x1`);
          text SECTION FUNC WORDS               each FUNC symbol a TLS relocation lies in: its
                                                bytes before relocation, as 32-bit words in hex;
        so the records cover every byte and every relocation of each TLS section and function;
        and then `err WHY` for what no expectation may hold: an SHT_REL section, a TLS symbol
        outside a TLS section, or outside its section's bytes, a function outside its section's
        file bytes, or a recorded relocation that crosses a `text` function's or a TLS
        section's bounds, or whose width is not known.
    elf_view.py tlscheck OBJ EXPECTED
        OBJ's `tls` records are exactly EXPECTED's lines (but blank and `#` lines), as a
        multiset, with no field unchecked: prints `FAIL: OBJ: missing R` and `FAIL: OBJ: extra R`
        per difference and exits 1, or exits 0 silently. Exits 2 when OBJ is not ET_REL.

Exits 2 when IMAGE is not an ELF64 little-endian AArch64 file, and 3 when it cannot be read
(truncated, or offsets outside it): neither is ever a check's verdict, which is 1.
"""
import collections
import re
import struct
import sys

ET_EXEC, ET_DYN = 2, 3
PT_LOAD, PT_DYNAMIC, PT_INTERP, PT_GNU_STACK = 1, 2, 3, 0x6474E551
PF_X, PF_W, PF_R = 1, 2, 4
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
        self.stacks = []  # each PT_GNU_STACK's p_flags
        for i in range(phnum):
            t, fl, off, va, _, fsz, msz, _ = struct.unpack_from("<IIQQQQQQ", d, phoff + i * phentsize)
            self.phdrs.append((i, t, off, va, fsz, msz))
            if t == PT_GNU_STACK:
                self.stacks.append(fl)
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
    if [f for f in v.stacks] != [PF_R | PF_W]:
        out.append("its stack is not exactly RW: PT_GNU_STACK " + (" ".join(
            "".join(c for c, b in (("R", PF_R), ("W", PF_W), ("E", PF_X)) if f & b) + (f" {f:#x}" if f & ~7 else "")
            for f in v.stacks) or "absent"))
    for r in rules:
        key, _, arg = r.partition("=")
        if key == "needed":
            if v.needed != (arg.split(",") if arg else []):
                out.append(f"needs {' '.join(v.needed) or 'nothing'}, not exactly {arg.replace(',', ' ') or 'nothing'} (DT_NEEDED, in order)")
        elif key == "needs":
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


PT_GNU_PROPERTY, NT_GNU_PROPERTY_TYPE_0, AARCH64_FEATURE_1_AND = 0x6474E553, 5, 0xC0000000
FEATURE_BITS = ((1, "BTI"), (2, "PAC"), (4, "GCS"))


def prop_features(path):
    """The AArch64 feature set PT_GNU_PROPERTY gives the loader, or a list of failures."""
    v = View(path)
    hs = [p for p in v.phdrs if p[1] == PT_GNU_PROPERTY]
    if not hs:
        return "none"
    if len(hs) > 1:
        return [f"{len(hs)} PT_GNU_PROPERTY headers"]
    _, _, off, va, fsz, msz = hs[0]
    align = [struct.unpack_from("<Q", v.data, struct.unpack_from("<Q", v.data, 0x20)[0] + i *
                                struct.unpack_from("<H", v.data, 0x36)[0] + 48)[0]
             for i, t, *_ in v.phdrs if t == PT_GNU_PROPERTY][0]
    if align != 8:
        return [f"PT_GNU_PROPERTY's p_align is {align}, not 8 (the loader ignores the segment)"]
    at = v.offset(va, msz)
    if at is None or fsz != msz:
        return [f"PT_GNU_PROPERTY at {va:#x} ({msz:#x} bytes) is not in a PT_LOAD's file bytes"]
    if at != off:
        return [f"PT_GNU_PROPERTY's p_offset {off:#x} is not where its address maps ({at:#x})"]
    d, end, masks = v.data, at + msz, []
    while at < end:
        if at + 12 > end:
            return ["a truncated note header in PT_GNU_PROPERTY"]
        nsz, dsz, typ = struct.unpack_from("<III", d, at)
        name_end = at + 12 + ((nsz + 3) & ~3)
        desc_end = name_end + ((dsz + 7) & ~7)
        if desc_end > end:
            return ["a note overruns PT_GNU_PROPERTY"]
        if typ == NT_GNU_PROPERTY_TYPE_0 and d[at + 12:at + 12 + nsz] == b"GNU\0":
            q, qend = name_end, name_end + dsz
            while q < qend:
                if q + 8 > qend:
                    return ["a truncated property"]
                pt, psz = struct.unpack_from("<II", d, q)
                if q + 8 + psz > qend:
                    return ["a property overruns its note"]
                if pt == AARCH64_FEATURE_1_AND:
                    if psz != 4:
                        return [f"GNU_PROPERTY_AARCH64_FEATURE_1_AND of {psz} bytes"]
                    masks.append(struct.unpack_from("<I", d, q + 8)[0])
                q += 8 + ((psz + 7) & ~7)
        at = desc_end
    if len(masks) > 1:
        return ["GNU_PROPERTY_AARCH64_FEATURE_1_AND twice"]
    if not masks:
        return "none"
    names = [n for b, n in FEATURE_BITS if masks[0] & b]
    if masks[0] & ~7:
        names.append(f"{masks[0] & ~7:#x}")
    return ", ".join(names) or "none"


def dyn_sym(v, i):
    """(name, value, shndx, bind, type) of DT_SYMTAB's symbol i, or a failure string."""
    symtab, strtab, strsz = v.one("SYMTAB"), v.one("STRTAB"), v.one("STRSZ")
    if symtab is None or strtab is None or strsz is None:
        return "no DT_SYMTAB, DT_STRTAB or DT_STRSZ"
    o = v.offset(symtab + 24 * i, 24)
    so = v.offset(strtab, strsz)
    if o is None or so is None:
        return f"symbol {i} or the string table is not in a PT_LOAD's file bytes"
    name_off, info, _, shndx, value, _ = struct.unpack_from("<IBBHQQ", v.data, o)
    if name_off >= strsz:
        return f"symbol {i}'s name is outside DT_STRSZ"
    nm = v.data[so + name_off:so + strsz].split(b"\0", 1)[0].decode("latin-1")
    return nm, value, shndx, info >> 4, info & 15


def gnu_hash_find(v, name):
    """The index DT_GNU_HASH gives for name (None: not found), or a failure string."""
    base = v.offset(v.one("GNU_HASH"), 16)
    if base is None:
        return "DT_GNU_HASH is not in a PT_LOAD's file bytes"
    d = v.data
    nb, symoff, bsz, shift = struct.unpack_from("<IIII", d, base)
    h = 5381
    for c in name.encode():
        h = (h * 33 + c) & 0xFFFFFFFF
    if nb == 0 or bsz == 0:
        return None
    word, = struct.unpack_from("<Q", d, base + 16 + 8 * ((h // 64) % bsz))
    m = (1 << (h % 64)) | (1 << ((h >> shift) % 64))
    if word & m != m:
        return None
    buckets = base + 16 + 8 * bsz
    i, = struct.unpack_from("<I", d, buckets + 4 * (h % nb))
    if i == 0:
        return None
    if i < symoff:
        return f"a DT_GNU_HASH bucket below symoffset ({i} < {symoff})"
    chain = buckets + 4 * nb
    while True:
        ch, = struct.unpack_from("<I", d, chain + 4 * (i - symoff))
        if (ch | 1) == (h | 1):
            r = dyn_sym(v, i)
            if isinstance(r, str):
                return r
            if r[0] == name:
                return i
        if ch & 1:
            return None
        i += 1


def sysv_hash_find(v, name):
    """The index DT_HASH gives for name (None: not found), or a failure string."""
    base = v.offset(v.one("HASH"), 8)
    if base is None:
        return "DT_HASH is not in a PT_LOAD's file bytes"
    d = v.data
    nb, nc = struct.unpack_from("<II", d, base)
    h = 0
    for c in name.encode():
        h = ((h << 4) + c) & 0xFFFFFFFF
        g = h & 0xF0000000
        if g:
            h ^= g >> 24
        h &= ~g & 0xFFFFFFFF
    if nb == 0:
        return None
    i, = struct.unpack_from("<I", d, base + 8 + 4 * (h % nb))
    seen = 0
    while i != 0:
        if i >= nc or seen > nc:
            return f"a DT_HASH chain leaves its {nc} entries"
        r = dyn_sym(v, i)
        if isinstance(r, str):
            return r
        if r[0] == name:
            return i
        i, = struct.unpack_from("<I", d, base + 8 + 4 * nb + 4 * i)
        seen += 1
    return None


def lookup_cmd(path, name):
    v = View(path)
    fails, found = [], {}
    tables = [(t, f) for t, f in (("GNU_HASH", gnu_hash_find), ("HASH", sysv_hash_find)) if v.has(t)]
    if v.dynamic is None or not tables:
        fails.append("no PT_DYNAMIC, or neither DT_GNU_HASH nor DT_HASH")
    for t, f in tables:
        r = f(v, name)
        if isinstance(r, str):
            fails.append(r)
        elif r is None:
            fails.append(f"DT_{t} does not find {name}")
        else:
            s = dyn_sym(v, r)
            if isinstance(s, str):
                fails.append(s)
            elif s[2] == 0 or s[3] not in (1, 2):
                fails.append(f"DT_{t} finds symbol {r}, not a defined global or weak {name}")
            else:
                found[t] = (r, s)
    if not fails and len({x for x in found.values()}) != 1:
        fails.append("DT_GNU_HASH and DT_HASH find different symbols: " + str(found))
    fails += v.errs
    if fails:
        for m in fails:
            print(f"FAIL: {path}: {m}")
        return 1
    r, s = next(iter(found.values()))
    print(r, f"{s[1]:x}", {1: "GLOBAL", 2: "WEAK"}[s[3]], {0: "NOTYPE", 1: "OBJECT", 2: "FUNC"}.get(s[4], str(s[4])))
    return 0


def dynsym_cmd(path, i):
    v = View(path)
    r = dyn_sym(v, int(i)) if v.dynamic is not None else "no PT_DYNAMIC"
    if isinstance(r, str) or v.errs:
        for m in ([r] if isinstance(r, str) else []) + v.errs:
            print(f"FAIL: {path}: {m}")
        return 1
    print(r[0], f"{r[1]:x}", "UND" if r[2] == 0 else r[2])
    return 0


def property_cmd(path):
    r = prop_features(path)
    if isinstance(r, list):
        for m in r:
            print(f"FAIL: {path}: {m}")
        return 1
    print(r)
    return 0


def patch(path, out, what):
    v = View(path)
    d = bytearray(v.data)
    phoff, = struct.unpack_from("<Q", d, 0x20)
    phentsize, = struct.unpack_from("<H", d, 0x36)
    if what.startswith("word@"):
        va, _, val = what[5:].partition("=")
        at = v.offset(int(va, 0), 4)
        if at is None:
            return 1
        struct.pack_into("<I", d, at, int(val, 0))
    elif what == "nodynamic":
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


# The TLS records of a relocatable object (`tls`, `tlscheck`): every section, symbol and
# relocation that has to do with thread-local storage, each with every field, so that a
# harness compares an object's whole TLS set against one declarative expectation, exactly.
# The AArch64 TLS relocation types (include/elf/aarch64.h, binutils 2.46): 512 to 573 static,
# 1028 to 1031 dynamic.
TLS_RELOCS = dict(enumerate("""TLSGD_ADR_PREL21 TLSGD_ADR_PAGE21 TLSGD_ADD_LO12_NC TLSGD_MOVW_G1
TLSGD_MOVW_G0_NC TLSLD_ADR_PREL21 TLSLD_ADR_PAGE21 TLSLD_ADD_LO12_NC TLSLD_MOVW_G1
TLSLD_MOVW_G0_NC TLSLD_LD_PREL19 TLSLD_MOVW_DTPREL_G2 TLSLD_MOVW_DTPREL_G1
TLSLD_MOVW_DTPREL_G1_NC TLSLD_MOVW_DTPREL_G0 TLSLD_MOVW_DTPREL_G0_NC TLSLD_ADD_DTPREL_HI12
TLSLD_ADD_DTPREL_LO12 TLSLD_ADD_DTPREL_LO12_NC TLSLD_LDST8_DTPREL_LO12 TLSLD_LDST8_DTPREL_LO12_NC
TLSLD_LDST16_DTPREL_LO12 TLSLD_LDST16_DTPREL_LO12_NC TLSLD_LDST32_DTPREL_LO12
TLSLD_LDST32_DTPREL_LO12_NC TLSLD_LDST64_DTPREL_LO12 TLSLD_LDST64_DTPREL_LO12_NC
TLSIE_MOVW_GOTTPREL_G1 TLSIE_MOVW_GOTTPREL_G0_NC TLSIE_ADR_GOTTPREL_PAGE21
TLSIE_LD64_GOTTPREL_LO12_NC TLSIE_LD_GOTTPREL_PREL19 TLSLE_MOVW_TPREL_G2 TLSLE_MOVW_TPREL_G1
TLSLE_MOVW_TPREL_G1_NC TLSLE_MOVW_TPREL_G0 TLSLE_MOVW_TPREL_G0_NC TLSLE_ADD_TPREL_HI12
TLSLE_ADD_TPREL_LO12 TLSLE_ADD_TPREL_LO12_NC TLSLE_LDST8_TPREL_LO12 TLSLE_LDST8_TPREL_LO12_NC
TLSLE_LDST16_TPREL_LO12 TLSLE_LDST16_TPREL_LO12_NC TLSLE_LDST32_TPREL_LO12
TLSLE_LDST32_TPREL_LO12_NC TLSLE_LDST64_TPREL_LO12 TLSLE_LDST64_TPREL_LO12_NC TLSDESC_LD_PREL19
TLSDESC_ADR_PREL21 TLSDESC_ADR_PAGE21 TLSDESC_LD64_LO12 TLSDESC_ADD_LO12 TLSDESC_OFF_G1
TLSDESC_OFF_G0_NC TLSDESC_LDR TLSDESC_ADD TLSDESC_CALL TLSLE_LDST128_TPREL_LO12
TLSLE_LDST128_TPREL_LO12_NC TLSLD_LDST128_DTPREL_LO12 TLSLD_LDST128_DTPREL_LO12_NC""".split(), 512))
TLS_RELOCS.update({1028: "TLS_DTPMOD64", 1029: "TLS_DTPREL64", 1030: "TLS_TPREL64", 1031: "TLSDESC"})
# The data relocations a TLS section's initialiser may carry, by name; any other type prints as
# its number (R_AARCH64_#N).
DATA_RELOCS = {257: "ABS64", 258: "ABS32", 259: "ABS16", 260: "PREL64", 261: "PREL32", 262: "PREL16"}


def reloc_width(typ):
    """The bytes a relocation of TYPE writes at its offset (include/elf/aarch64.h, binutils 2.46):
    none for R_AARCH64_NONE; the data relocations' 8, 4 or 2; one instruction's 4 for the static
    instruction relocations (263 to 313, and the TLS ones, 512 to 573); 8 (16 for TLSDESC) for
    the dynamic ones. None for any other type, whose extent this view does not know."""
    if typ in (0, 256):
        return 0
    if typ in (257, 260, 307):
        return 8
    if typ in (258, 261, 308):
        return 4
    if typ in (259, 262):
        return 2
    if 263 <= typ <= 313 or 512 <= typ <= 573:
        return 4
    if 1024 <= typ <= 1032:
        return 16 if typ == 1031 else 8
    return None
SHF_TLS, STT_FUNC, STT_SECTION, STT_TLS = 0x400, 2, 3, 6
SHN_UNDEF, SHN_ABS, SHN_COMMON = 0, 0xFFF1, 0xFFF2
BINDS = {0: "LOCAL", 1: "GLOBAL", 2: "WEAK"}
VISES = {0: "DEFAULT", 1: "INTERNAL", 2: "HIDDEN", 3: "PROTECTED"}
STO_AARCH64_VARIANT_PCS = 0x80


def other_name(other):
    """The whole st_other: its visibility, then each other bit (AAELF64's STO_AARCH64_VARIANT_PCS
    by name, any other in hex), `+`-joined: `DEFAULT`, `DEFAULT+VARIANT_PCS`."""
    rest = other & ~3
    return "+".join([VISES[other & 3]] + (["VARIANT_PCS"] if rest & STO_AARCH64_VARIANT_PCS else []) +
                    ([f"{rest & ~STO_AARCH64_VARIANT_PCS:#x}"] if rest & ~STO_AARCH64_VARIANT_PCS else []))
STTS = {0: "NOTYPE", 1: "OBJECT", 2: "FUNC", 3: "SECTION", 4: "FILE", 5: "COMMON", 6: "TLS"}
SHTS = {1: "PROGBITS", 8: "NOBITS"}


def sections(path):
    """The relocatable object's bytes, section headers (as `Elf64_Shdr` tuples) and section
    names. Exits 2 (not a check's verdict) unless it is an ELF64 little-endian AArch64 ET_REL."""
    d = open(path, "rb").read()
    if d[:4] != b"\x7fELF" or d[4] != 2 or d[5] != 1 or struct.unpack_from("<H", d, 18)[0] != 183:
        print(f"elf_view: {path} is not an ELF64 little-endian AArch64 file")
        raise SystemExit(2)
    if struct.unpack_from("<H", d, 16)[0] != 1:
        print(f"elf_view: {path} is not a relocatable object (ET_REL)")
        raise SystemExit(2)
    shoff, = struct.unpack_from("<Q", d, 0x28)
    shentsize, shnum, shstrndx = struct.unpack_from("<HHH", d, 0x3A)
    sh = [struct.unpack_from("<IIQQQQIIQQ", d, shoff + i * shentsize) for i in range(shnum)]
    strs = sh[shstrndx][4]
    names = [d[strs + h[0]:d.index(b"\0", strs + h[0])].decode("latin-1") for h in sh]
    return d, sh, names


def stacknote(paths):
    """Each relocatable OBJ has exactly one `.note.GNU-stack` section, and it is an empty
    SHT_PROGBITS section with no flags: the printer's promise (every program it prints ends with
    `.section .note.GNU-stack,"",@progbits`), so that ld never makes the stack executable on the
    object's account, whatever the other inputs of a link carry. Prints `FAIL: OBJ: ...` per
    failure and exits 1; exits 0 silently otherwise."""
    bad = 0
    for path in paths:
        _, sh, names = sections(path)
        notes = [h for h, n in zip(sh, names) if n == ".note.GNU-stack"]
        why = None
        if len(notes) != 1:
            why = f"{len(notes)} .note.GNU-stack sections, not one"
        elif (notes[0][1], notes[0][2], notes[0][5]) != (1, 0, 0):
            h = notes[0]
            why = (f"its .note.GNU-stack is {SHTS.get(h[1], h[1])}, flags {h[2]:#x}, {h[5]} bytes, "
                   "not an empty PROGBITS section with no flags")
        if why:
            print(f"FAIL: {path}: {why}")
            bad = 1
    return bad


def tls_records(path):
    """The object's TLS records, sorted, one line each:
    - `sec NAME TYPE FLAGS SIZE ALIGN`, for each SHF_TLS section (FLAGS the whole sh_flags
      mask, in hex, so that no bit goes unread), and `data NAME +0xOFF HEX` for each 8-byte
      chunk of its file bytes that is not all zero;
    - `sym NAME BIND VIS TYPE WHERE VALUE SIZE` (VIS the whole st_other: its visibility, and
      any other bit, other_name), for each STT_TLS symbol but the mapping
      symbols, each symbol that is not local (every global, weak or undefined name the object
      defines or references, of any type), and each symbol a TLS record below refers to
      (WHERE: its section's name, UND, ABS or COM; a section symbol's NAME is `[SECTION]`);
    - `rel SECTION AT TYPE TARGET`, for each relocation of a TLS type, against an STT_TLS
      symbol, or applying to an SHF_TLS section, and each of any type whose written bytes meet a
      `text` function (AT: `FUNC+0xOFF` inside the FUNC symbol of
      SECTION that covers it, otherwise `+0xOFF`; TARGET the symbol and the signed addend,
      `lx_v+0x1` or `lx_v-0x1`);
    - `text SECTION FUNC WORDS`, for each FUNC symbol a TLS relocation lies inside: its bytes as
      assembled, before relocation, as little-endian 32-bit words in hex (`bytes HEX` if its
      size is not a whole number of words);
    - `err WHY`, for what no expectation may hold: an SHT_REL section (no addends), a TLS
      symbol outside a TLS section, or outside its section's bytes, or a function outside its
      section's file bytes."""
    d, sh, names = sections(path)
    shnum = len(sh)

    def cstr(off):
        return d[off:d.index(b"\0", off)].decode("latin-1")

    out, err, texts = [], [], {}

    for i, h in enumerate(sh):
        if h[2] & SHF_TLS:
            out.append(f"sec {names[i]} {SHTS.get(h[1], h[1])} {h[2]:#x} {h[5]} {h[8]}")
            if h[1] != 8:  # its bytes: each 8-byte chunk with a nonzero byte (the rest are zero)
                b = d[h[4]:h[4] + h[5]]
                for o in range(0, len(b), 8):
                    if any(b[o:o + 8]):
                        out.append(f"data {names[i]} +{o:#x} {b[o:o + 8].hex()}")
    syms, symtab = [], next((i for i, h in enumerate(sh) if h[1] == 2), None)
    if symtab is not None:
        h = sh[symtab]
        strs = sh[h[6]][4]
        for k in range(h[5] // 24):
            nm, info, other, shndx, val, size = struct.unpack_from("<IBBHQQ", d, h[4] + 24 * k)
            syms.append((cstr(strs + nm), info >> 4, info & 15, other, shndx, val, size))

    def where(shndx):
        return {SHN_UNDEF: "UND", SHN_ABS: "ABS", SHN_COMMON: "COM"}.get(shndx, names[shndx] if shndx < shnum else str(shndx))

    def sname(k):
        nm, _, typ, _, shndx, _, _ = syms[k]
        return f"[{where(shndx)}]" if typ == STT_SECTION else nm

    # Mapping symbols ($x, $d: AAELF64's markers of code and data, which `as` types STT_TLS in a
    # TLS section) carry no TLS meaning, so only a relocation's reference brings one in.
    wanted = {k for k, y in enumerate(syms) if k and (y[1] != 0 or y[2] == STT_TLS and not re.match(r"\$[xd](\.|$)", y[0]))}
    # Every relocation, with the function of its section that covers its offset (if any). A
    # relocation is TLS's when its type is a TLS one, its symbol a TLS symbol or its section an
    # SHF_TLS one; a function one of those lies in is recorded (`text`), and then so is every
    # relocation inside it, of any type: the records cover every byte and every relocation of
    # each TLS section and of each such function.
    rels = []
    for i, h in enumerate(sh):
        if h[1] == 9:
            err.append(f"err the SHT_REL section {names[i]}: its relocations have no addends")
        if h[1] != 4:
            continue
        tgt = h[7]
        funcs = [(y[5], y[6], y[0]) for y in syms if y[2] == STT_FUNC and y[4] == tgt]
        for r in range(h[5] // 24):
            off, info, add = struct.unpack_from("<QQq", d, h[4] + 24 * r)
            typ, k = info & 0xFFFFFFFF, info >> 32
            fn = next(((v, z, n) for v, z, n in funcs if v <= off < v + z), None)
            tls = typ in TLS_RELOCS or (k < len(syms) and syms[k][2] == STT_TLS) or (tgt < shnum and sh[tgt][2] & SHF_TLS)
            rels.append((tgt, off, typ, k, add, fn, tls))
            if tls and fn:
                texts[(tgt, fn)] = None
    # A relocation writes [off, off + width): it is recorded when that range meets a recorded
    # function (not only when it starts in one), and one that crosses a recorded function's or a
    # TLS section's boundary, or whose width is not known, is an `err` no expectation holds.
    regions = {}
    for tgt, (v, z, n) in texts:
        regions.setdefault(tgt, []).append((v, v + z, f"the function {n}"))
    for i, h in enumerate(sh):
        if h[2] & SHF_TLS:
            regions.setdefault(i, []).append((0, h[5], f"the TLS section {names[i]}"))
    for tgt, off, typ, k, add, fn, tls in rels:
        w = reloc_width(typ)
        meets = [(a, b, what) for a, b, what in regions.get(tgt, []) if off < b and a < off + max(w or 1, 1)]
        if not tls and not meets:
            continue
        if w is None:
            err.append(f"err the relocation of type {typ} at {names[tgt]}+{off:#x} has no known width")
        for a, b, what in meets:
            if w and not (a <= off and off + w <= b):
                err.append(f"err the relocation {DATA_RELOCS.get(typ) or TLS_RELOCS.get(typ) or typ} at "
                           f"{names[tgt]}+{off:#x} ({w} bytes) crosses {what}'s bounds [{a:#x}, {b:#x})")
        wanted.add(k)
        at = f"{fn[2]}+{off - fn[0]:#x}" if fn else f"+{off:#x}"
        tn = f"R_AARCH64_{TLS_RELOCS.get(typ) or DATA_RELOCS.get(typ) or f'#{typ}'}"
        out.append(f"rel {names[tgt]} {at} {tn} {sname(k) if k < len(syms) else k}"
                   f"{'-' if add < 0 else '+'}{abs(add):#x}")
    for tgt, (v, z, n) in texts:
        t = sh[tgt]
        if t[1] == 8 or v + z > t[5]:
            err.append(f"err the function {n} (value {v:#x}, size {z}) is outside {names[tgt]}'s file bytes")
            continue
        b = d[t[4] + v:t[4] + v + z]
        ws = " ".join(f"{w:08x}" for w in struct.unpack(f"<{z // 4}I", b)) if z % 4 == 0 else f"bytes {b.hex()}"
        out.append(f"text {names[tgt]} {n} {ws}")
    for k in sorted(wanted):
        nm, bind, typ, vis, shndx, val, size = syms[k]
        out.append(f"sym {sname(k)} {BINDS.get(bind, bind)} {other_name(vis)} {STTS.get(typ, typ)} "
                   f"{where(shndx)} {val:#x} {size}")
        if typ == STT_TLS and shndx not in (SHN_UNDEF, SHN_ABS, SHN_COMMON):
            if not sh[shndx][2] & SHF_TLS:
                err.append(f"err the TLS symbol {nm} is in {names[shndx]}, not a TLS section")
            elif val + size > sh[shndx][5]:
                err.append(f"err the TLS symbol {nm} (value {val:#x}, size {size}) is outside its "
                           f"section's {sh[shndx][5]} bytes")
    def key(line):  # by kind, then field by field, offsets by number
        return [(int(m.group(2), 16), m.group(1)) if (m := re.fullmatch(r"(.*)\+0x([0-9a-f]+)", f)) else (0, f)
                for f in line.split()]
    return sorted(out, key=lambda ln: (ln[:3], key(ln))) + err


def tlscheck(path, expected):
    """OBJ's TLS records (`tls`) are exactly the lines of EXPECTED (`#` comments and blank lines
    aside), as a multiset (a record twice is two records): prints each missing and each extra
    record, and exits 1 if there is one."""
    got = collections.Counter(tls_records(path))
    want = collections.Counter(ln.strip() for ln in open(expected) if ln.strip() and not ln.lstrip().startswith("#"))
    miss = sorted((want - got).elements())
    extra = sorted((got - want).elements())
    for m in miss:
        print(f"FAIL: {path}: missing {m}")
    for x in extra:
        print(f"FAIL: {path}: extra {x}")
    return 1 if miss or extra else 0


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
    if len(argv) == 2 and argv[0] == "tls":
        print(*tls_records(argv[1]), sep="\n")
        return 0
    if len(argv) == 3 and argv[0] == "lookup":
        return lookup_cmd(argv[1], argv[2])
    if len(argv) == 3 and argv[0] == "dynsym":
        return dynsym_cmd(argv[1], argv[2])
    if len(argv) == 2 and argv[0] == "property":
        return property_cmd(argv[1])
    if len(argv) >= 2 and argv[0] == "stacknote":
        return stacknote(argv[1:])
    if len(argv) == 3 and argv[0] == "tlscheck":
        return tlscheck(*argv[1:])
    print(__doc__)
    return 2


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except (OSError, struct.error, ValueError, IndexError) as e:
        # A reader error is not a check's verdict: exit 3, never the failures' 1.
        print(f"elf_view: cannot read {sys.argv[2:3]}: {e!r}")
        sys.exit(3)
