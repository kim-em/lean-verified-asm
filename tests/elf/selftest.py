#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Self-test of tests/elf/compare.py: objects that differ in what the linker does with them must
be told apart. Each case assembles a small source with `as`, then makes a second object, by
patching the first one's bytes or by assembling another source. The two objects behave
differently once linked, yet they agree on the sections, symbols and relocation entries an
earlier version of the comparator looked at. The comparator must find a difference. Every
object must also compare equal to an unchanged copy of itself, two encodings of the same
line table (DWARF versions whose `DW_LNE_set_address` operands sit at different offsets) must
compare equal, and so must a DWARF 5 line table (with `.debug_line_str` relocations) and its
copy.

    tests/elf/selftest.py      (needs `as`, `readelf` and `objdump`)
"""
import os
import shutil
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import compare  # noqa: E402


def rels_named(o, name):
    """The entries of the (first) relocation section `name` of a `compare.Obj`."""
    return o.rels[min(i for i, h in o.secs.items() if h["name"] == name)]


def assemble(d, name, src):
    s, o = os.path.join(d, name + ".s"), os.path.join(d, name + ".o")
    open(s, "w", encoding="utf-8").write(src)
    subprocess.run(["as", "--64", "--fatal-warnings", s, "-o", o], check=True)
    return o


class Elf:
    """Section headers of an ELF64 little-endian object, for patching."""

    def __init__(self, path):
        self.path = path
        self.b = bytearray(open(path, "rb").read())
        self.shoff, = struct.unpack_from("<Q", self.b, 40)
        self.shnum, self.shstrndx = struct.unpack_from("<HH", self.b, 60)
        stroff = self.hdr(self.shstrndx)["offset"]
        self.names = {}
        for i in range(self.shnum):
            n = self.hdr(i)["name"]
            end = self.b.index(0, stroff + n)
            self.names[self.b[stroff + n:end].decode()] = i

    def hdr(self, i):
        f = struct.unpack_from("<IIQQQQIIQQ", self.b, self.shoff + 64 * i)
        return dict(zip(["name", "type", "flags", "addr", "offset", "size", "link", "info",
                         "align", "entsize"], f))

    def set_hdr(self, name, field, value):
        i = self.names[name]
        layout = {"flags": (8, "<Q"), "link": (40, "<I"), "info": (44, "<I")}
        at, fmt = layout[field]
        struct.pack_into(fmt, self.b, self.shoff + 64 * i + at, value)

    def data(self, name):
        h = self.hdr(self.names[name])
        return h["offset"], h["size"]

    def replace(self, name, content):
        """Give section `name` the bytes `content`, appended at the end of the file."""
        i = self.names[name]
        while len(self.b) % 8:
            self.b.append(0)
        struct.pack_into("<QQ", self.b, self.shoff + 64 * i + 24, len(self.b), len(content))
        self.b += content

    def relas(self, name):
        """The entries of a RELA section: [(offset, info, addend)]."""
        off, size = self.data(name)
        return [struct.unpack_from("<QQq", self.b, off + 24 * k) for k in range(size // 24)]

    def set_relas(self, name, entries):
        self.replace(name, b"".join(struct.pack("<QQq", *e) for e in entries))

    def save(self, path):
        open(path, "wb").write(self.b)
        return path


def rela_info_case(d):
    a = assemble(d, "rela", "\t.text\n\tcall ext\n\tmovq ext2(%rip), %rax\n\t.data\n\t.quad 1\n")
    e = Elf(a)
    e.set_hdr(".rela.text", "info", e.names[".data"])  # the relocations now apply to .data
    return a, e.save(os.path.join(d, "rela-mut.o"))


def got_case(d):
    syms = "\t.data\nbase:\t.quad 0\nlocal:\t.quad 0\n\t.text\n"
    a = assemble(d, "got", syms + "\tmovq local@GOTPCREL(%rip), %rax\n")       # local - 4
    b = assemble(d, "got-mut", syms + "\tmovq base+8@GOTPCREL(%rip), %rax\n")  # base + 4
    return a, b


def dwarf_case(d):
    src = ('\t.file 1 "a.c"\n\t.text\n\t.loc 1 1 1\n\tnop\n\tret\n'
           '\t.section .text.b,"ax",@progbits\n\t.loc 1 2 1\n\tnop\n\tret\n')
    a = assemble(d, "dwarf", src)
    e = Elf(a)
    off, size = e.data(".rela.debug_aranges")
    # The entries: the `.debug_info` offset, then the two ranges' addresses. Point the first
    # range at the second section too (same size, so the same decoded ranges).
    infos = [struct.unpack_from("<Q", e.b, off + 24 * k + 8)[0] for k in range(size // 24)]
    assert len(infos) == 3 and infos[1] != infos[2] and infos[1] & 0xffffffff == 1
    struct.pack_into("<Q", e.b, off + 24 + 8, infos[2])
    return a, e.save(os.path.join(d, "dwarf-mut.o"))


CET_NOTE = ('\t.section .note.gnu.property,"a",@note\n\t.p2align 3\n\t.long 4\n\t.long 16\n'
            '\t.long 5\n\t.asciz "GNU"\n\t.long 0xc0000002\n\t.long 4\n\t.long 3\n\t.long 0\n')


def note_case(d):
    a = assemble(d, "note", "\t.text\n\tendbr64\n\tret\n" + CET_NOTE)
    e = Elf(a)
    e.set_hdr(".note.gnu.property", "flags", 0)  # no longer SHF_ALLOC
    return a, e.save(os.path.join(d, "note-mut.o"))


def cie_case(d):
    a = assemble(d, "cie", "\t.text\n\t.zero 64\nf:\t.cfi_startproc\n\tret\n\t.cfi_endproc\n")
    e = Elf(a)
    off, size = e.data(".eh_frame")
    at = e.b.index(bytes([0x7a, 0x52, 0]), off)  # augmentation "zR"
    aug = at + 3 + 1 + 1 + 1 + 1                   # code align, data align, RA, aug length
    assert e.b[aug] == 0x1b
    e.b[aug] = 0x13                                 # pcrel | udata4
    return a, e.save(os.path.join(d, "cie-mut.o"))


def got_section_case(d):
    a = assemble(d, "gotsec", "\t.data\n\t.quad 0, 0\n\t.text\n\tleaq .data@GOTPCREL(%rip), %rax\n")
    e = Elf(a)
    off, size = e.data(".symtab")
    data_ndx = e.names[".data"]
    for k in range(size // 24):
        info, other, shndx = struct.unpack_from("<BBH", e.b, off + 24 * k + 4)
        if info & 0xf == 3 and shndx == data_ndx:     # STT_SECTION for .data
            struct.pack_into("<Q", e.b, off + 24 * k + 8, 8)  # st_value 0 -> 8
            return a, e.save(os.path.join(d, "gotsec-mut.o"))
    raise RuntimeError("no .data section symbol")


def order_case(d):
    sa = '\t.section .text.a,"ax",@progbits\nfa:\tnop\n'
    sb = '\t.section .text.b,"ax",@progbits\nfb:\tret\n'
    return assemble(d, "order", sa + sb), assemble(d, "order-mut", sb + sa)


# A pair that must compare equal although its bytes differ: the same program assembled with the
# default DWARF version and with `-gdwarf-4`, whose DW_LNE_set_address operands move.
LINES_SRC = ('\t.file 1 "a.c"\n\t.text\n\t.loc 1 1 1\n\tnop\n\t.loc 1 3 2\n\tret\n'
             '\t.section .text.b,"ax",@progbits\n\t.loc 1 2 1\n\tnop\n\tret\n')


def copy_moved_case(d):
    """Codex's mutation: the first row's `DW_LNS_copy` moved before the `DW_LNE_set_address`
    that precedes it (the relocation follows its operand). The rows decode the same, but once
    linked the first row is at address 0, not at the start of `.text`."""
    a = assemble(d, "copy", LINES_SRC)
    e = Elf(a)
    off, size = e.data(".debug_line")
    at = e.b.index(bytes([0, 9, 2]), off)
    assert at + 11 < off + size and e.b[at + 11] == 1  # set_address, then DW_LNS_copy
    e.b[at:at + 12] = bytes([1]) + e.b[at:at + 11]
    roff, rsize = e.data(".rela.debug_line")
    for k in range(rsize // 24):
        r, = struct.unpack_from("<Q", e.b, roff + 24 * k)
        if r == at - off + 3:
            struct.pack_into("<Q", e.b, roff + 24 * k, r + 1)
            return a, e.save(os.path.join(d, "copy-mut.o"))
    raise RuntimeError("no relocation at the DW_LNE_set_address operand")


def lines_unrelocated_case(d):
    """Every `.debug_line` relocation turned into `R_X86_64_NONE` against symbol 0: the rows
    decode the same, but no longer reach their sections."""
    a = assemble(d, "unrel", LINES_SRC)
    e = Elf(a)
    roff, rsize = e.data(".rela.debug_line")
    for k in range(rsize // 24):
        struct.pack_into("<QQ", e.b, roff + 24 * k, struct.unpack_from("<Q", e.b, roff + 24 * k)[0], 0)
        struct.pack_into("<q", e.b, roff + 24 * k + 16, 0)
    return a, e.save(os.path.join(d, "unrel-mut.o"))


def lines_equal_case(d):
    a = assemble(d, "lines", LINES_SRC)
    b = os.path.join(d, "lines4.o")
    subprocess.run(["as", "--64", "--fatal-warnings", "-gdwarf-4", os.path.join(d, "lines.s"),
                    "-o", b], check=True)
    oa, ob = compare.Obj(a), compare.Obj(b)
    moved = [r[0] for r in rels_named(oa, ".rela.debug_line")] != [r[0] for r in rels_named(ob, ".rela.debug_line")]
    return moved and not compare.compare(a, b, compare.collections.Counter())


def operand_relocated(e):
    """The first `DW_LNE_set_address` operand of `.debug_line` (its section offset) and the
    index of its relocation."""
    off, size = e.data(".debug_line")
    op = e.b.index(bytes([0, 9, 2]), off) + 3 - off
    k = [r[0] for r in e.relas(".rela.debug_line")].index(op)
    return op, k


def duplicate_operand_case(d):
    """Codex's mutation: an overflowing `R_X86_64_32` added before the `R_X86_64_64` of a
    `DW_LNE_set_address` operand. `ld` applies both (and fails); the rows still decode the
    same."""
    a = assemble(d, "dup", LINES_SRC)
    e = Elf(a)
    op, k = operand_relocated(e)
    rs = e.relas(".rela.debug_line")
    sym = rs[k][1] >> 32
    rs.insert(k, (op, (sym << 32) | 10, 1 << 32))
    e.set_relas(".rela.debug_line", rs)
    return a, e.save(os.path.join(d, "dup-mut.o"))


def partial_operand_case(d):
    """Codex's mutation: with `R_X86_64_32` on an eight-byte `DW_LNE_set_address` operand (in
    both objects), the upper word, which the relocation leaves alone, set to 1: the rows are
    `2^32` apart once linked."""
    a0 = assemble(d, "part", LINES_SRC)
    e = Elf(a0)
    op, k = operand_relocated(e)
    rs = e.relas(".rela.debug_line")
    rs[k] = (rs[k][0], (rs[k][1] >> 32 << 32) | 10, rs[k][2])
    e.set_relas(".rela.debug_line", rs)
    a = e.save(os.path.join(d, "part32.o"))
    off, _ = e.data(".debug_line")
    struct.pack_into("<I", e.b, off + op + 4, 1)
    return a, e.save(os.path.join(d, "part32-mut.o"))


def dwarf5(d, name):
    s = os.path.join(d, name + ".s")
    open(s, "w").write(LINES_SRC)
    o = os.path.join(d, name + ".o")
    subprocess.run(["as", "--64", "--fatal-warnings", "-gdwarf-5", s, "-o", o], check=True)
    return o


def string_moved_case(d):
    """Codex's mutation: in a DWARF 5 file table whose entries 0 and 1 have the same name, the
    relocation of entry 1's name moved onto entry 0's, and entry 1's field given the raw string
    offset. The names decode the same; once `ld` merges the strings, entry 1's is wrong."""
    a = dwarf5(d, "str5")
    e = Elf(a)
    off, size = e.data(".debug_line")
    sites = compare.header_sites(bytes(e.b[off:off + size]))
    files = sorted(o for o, (_, t, _, _) in sites.items() if t == "file")
    assert len(files) == 2
    rs = e.relas(".rela.debug_line")
    k = [r[0] for r in rs].index(files[1])
    assert rs[k][2] == rs[[r[0] for r in rs].index(files[0])][2]
    struct.pack_into("<I", e.b, off + files[1], rs[k][2])
    rs[k] = (files[0],) + rs[k][1:]
    e.set_relas(".rela.debug_line", rs)
    return a, e.save(os.path.join(d, "str5-mut.o"))


def dwarf5_case(d):
    """A DWARF 5 line table (its file table refers to `.debug_line_str`, so `.debug_line` has
    relocations outside `DW_LNE_set_address` operands too) compares equal to itself, and the
    comparator locates every one of those relocations at a directory or file-table field."""
    o = dwarf5(d, "lines5")
    ob = compare.Obj(o)
    rels = rels_named(ob, ".rela.debug_line")
    _, _, others = compare.line_sequences(o, ob.secs, ob.syms, rels, ob.data[".debug_line"])
    ops = {r[0] for r in rels if r[1] == "R_X86_64_64"}
    located = len(others) == len(rels) - len(ops) > 0 and \
        all(site[0] != "offset" for site, *_ in others)
    same = shutil.copy(o, o + ".copy")
    return located and not compare.compare(o, same, compare.collections.Counter())


def section_space_case(d):
    """Codex: a section whose name contains a space, with one payload byte changed."""
    a = assemble(d, "space", '\t.section "has space","a"\n\t.byte 1, 2, 3, 4\n')
    e = Elf(a)
    off, _ = e.data("has space")
    e.b[off] ^= 0xff
    return a, e.save(os.path.join(d, "space-mut.o"))


def abbrev_reloc_case(d):
    """Codex: the relocation of the compilation unit header's `debug_abbrev_offset` dropped
    (made `R_X86_64_NONE` against symbol 0): the unit decodes the same, but once linked with
    other units it may read another unit's abbreviation table."""
    a = assemble(d, "abbrev", LINES_SRC)
    e = Elf(a)
    rs = e.relas(".rela.debug_info")
    k = [r[0] for r in rs].index(6)
    rs[k] = (6, 0, 0)
    e.set_relas(".rela.debug_info", rs)
    return a, e.save(os.path.join(d, "abbrev-mut.o"))


def name_patch(d, tag, src, old, new):
    """`src` assembled, and a copy with the section name `old` rewritten in place to `new` (no
    longer, padded with NULs) in the section header string table."""
    a = assemble(d, tag, src)
    e = Elf(a)
    off, size = e.data(".shstrtab")
    k = e.b.index(old.encode() + b"\0", off)
    assert k < off + size and len(new) <= len(old)
    e.b[k:k + len(old)] = new.encode().ljust(len(old), b"\0")
    return a, e.save(os.path.join(d, tag + "-mut.o"))


def spaced_byte(d, tag, name):
    """Codex: sections `name` and `foo` in one object (`as` keeps them apart), and one byte of
    `name` changed."""
    a = assemble(d, tag, f'\t.section "foo","a"\n\t.byte 1\n'
                         f'\t.section "{name}","a"\n\t.byte 2\n')
    e = Elf(a)
    off, _ = e.data(name)
    e.b[off] ^= 0xff
    return a, e.save(os.path.join(d, tag + "-mut.o"))


def trailing_space_case(d):
    return spaced_byte(d, "trail", "foo ")


def leading_space_case(d):
    return spaced_byte(d, "lead", " foo")


def trailing_rename_case(d):
    """Codex: a `@nobits` section named `"foo "` renamed `foo` (`readelf -SW` pads the name
    column, so the two read the same there; with no contents, only the name tells them
    apart)."""
    return name_patch(d, "trailren", '\t.section "foo ","aw",@nobits\n\t.zero 4\n', "foo ",
                      "foo")


def utf8_case(d):
    """Codex: a section named `café` (`readelf -SW` shows it truncated) beside `foo`, one byte
    of it changed; the object also compares equal to its copy (as every case's does)."""
    return spaced_byte(d, "utf8", "caf\u00e9")


def abbrev_dup_case(d):
    """Codex: an overflowing `R_X86_64_32` added before the relocation of the unit header's
    `debug_abbrev_offset`, at the same offset (`ld` applies both, and fails); the last
    relocation at the site is unchanged."""
    a = assemble(d, "abbrevdup", LINES_SRC)
    e = Elf(a)
    rs = e.relas(".rela.debug_info")
    k = [r[0] for r in rs].index(6)
    rs.insert(k, (6, (rs[k][1] >> 32 << 32) | 10, 1 << 32))
    e.set_relas(".rela.debug_info", rs)
    return a, e.save(os.path.join(d, "abbrevdup-mut.o"))


def dwarf64_abbrev(d, version, at):
    """64-bit DWARF `version` (gcc -gdwarf64, as a black box: the `as` here has no 64-bit DWARF
    option): the relocation of `debug_abbrev_offset`, at `at` after the 12-byte initial length
    and the version (and in DWARF 5 the unit type and address size), dropped."""
    c = os.path.join(d, "d64.c")
    open(c, "w").write("int f(int x) { return x + 1; }\n")
    a = os.path.join(d, f"d64v{version}.o")
    subprocess.run(["gcc", "-O1", f"-gdwarf-{version}", "-gdwarf64", "-c", c, "-o", a],
                   check=True)
    e = Elf(a)
    off, _ = e.data(".debug_info")
    assert struct.unpack_from("<I", e.b, off)[0] == 0xffffffff
    assert struct.unpack_from("<H", e.b, off + 12)[0] == version
    rs = e.relas(".rela.debug_info")
    k = [r[0] for r in rs].index(at)
    rs[k] = (at, 0, 0)
    e.set_relas(".rela.debug_info", rs)
    return a, e.save(os.path.join(d, f"d64v{version}-mut.o"))


def dwarf64_v5_case(d):
    return dwarf64_abbrev(d, 5, 16)


def dwarf64_v4_case(d):
    return dwarf64_abbrev(d, 4, 14)


def symtab_info_case(d):
    """Codex: `.symtab`'s `sh_info` set to 0 (`ld -r` rejects the object)."""
    a = assemble(d, "syminfo", "\t.text\nloc:\tnop\n\t.globl g\ng:\tret\n")
    e = Elf(a)
    e.set_hdr(".symtab", "info", 0)
    return a, e.save(os.path.join(d, "syminfo-mut.o"))


def quote_rela_case(d):
    """Codex: a relocation in a section named `data'quote` against `g1` or `g2` (both objects
    refer to both, elsewhere): `readelf -rW` quotes the name as `'.reladata'quote'`, so the
    relocation section is told by its offset and named from the string table."""
    src = "\t.data\n\t.quad g1\n\t.quad g2\n\t.section \"data'quote\",\"aw\"\n\t.quad {}\n"
    return assemble(d, "quote", src.format("g1")), assemble(d, "quote-mut", src.format("g2"))


def comdat_case(d):
    """Codex: two COMDAT groups, each with a `.text.foo` and so a `.rela.text.foo` (names need
    not be unique); the object compares equal to its copy, and changing the second group's call
    from `ext2` to `ext1` (both objects call both in `.text`) is a difference."""
    src = ("\t.text\n\tcall ext1\n\tcall ext2\n"
           "\t.section .text.foo,\"axG\",@progbits,foo1,comdat\n\tcall ext1\n"
           "\t.section .text.foo,\"axG\",@progbits,foo2,comdat\n\tcall {}\n")
    return assemble(d, "comdat", src.format("ext2")), assemble(d, "comdat-mut", src.format("ext1"))


def comdat_swap_case(d):
    """Codex: `ext1` and `ext2` swapped between two COMDAT groups' `.text.foo`: the pooled
    relocations of `.text.foo` are the same, but the linker keeps or discards each group on its
    own, so the relocations are compared per group signature."""
    src = ("\t.section .text.foo,\"axG\",@progbits,foo1,comdat\n\tcall {}\n"
           "\t.section .text.foo,\"axG\",@progbits,foo2,comdat\n\tcall {}\n")
    return (assemble(d, "comdat-swap", src.format("ext1", "ext2")),
            assemble(d, "comdat-swap-mut", src.format("ext2", "ext1")))


def default_stmt_case(d):
    """Codex: the line table's `default_is_stmt` flipped from 1 to 0 (DWARF 3 header: length,
    version, header length, minimum instruction length, then the flag)."""
    a = assemble(d, "stmt", LINES_SRC)
    e = Elf(a)
    off, _ = e.data(".debug_line")
    assert struct.unpack_from("<H", e.b, off + 4)[0] == 3 and e.b[off + 11] == 1
    e.b[off + 11] = 0
    return a, e.save(os.path.join(d, "stmt-mut.o"))


CASES = [("relocation section linkage", rela_info_case), ("GOT relocation target", got_case),
         ("DWARF relocations", dwarf_case), ("CET note flags", note_case),
         ("CIE pointer encoding", cie_case), ("section order", order_case),
         ("GOT relocation against a section symbol's value", got_section_case),
         ("line row before DW_LNE_set_address", copy_moved_case),
         ("line table without relocations", lines_unrelocated_case),
         ("two relocations on a line address operand", duplicate_operand_case),
         ("line address bytes a relocation leaves alone", partial_operand_case),
         ("DWARF 5 file name relocation moved to another entry", string_moved_case),
         ("a section whose name has a space", section_space_case),
         ("the compilation unit's abbreviation-table relocation", abbrev_reloc_case),
         (".symtab sh_info", symtab_info_case),
         ("the line table's default_is_stmt", default_stmt_case),
         ('a byte of section "foo " beside "foo"', trailing_space_case),
         ('a byte of section " foo" beside "foo"', leading_space_case),
         ('@nobits section "foo " renamed "foo"', trailing_rename_case),
         ('a byte of section "caf\u00e9" (UTF-8) beside "foo"', utf8_case),
         ("a second relocation at the abbreviation-table offset", abbrev_dup_case),
         ("64-bit DWARF 5 abbreviation-table relocation", dwarf64_v5_case),
         ("64-bit DWARF 4 abbreviation-table relocation", dwarf64_v4_case),
         ("a relocation in a section whose name has an apostrophe", quote_rela_case),
         ("a relocation in the second of two COMDAT .rela.text.foo", comdat_case),
         ("ext1 and ext2 swapped between two COMDAT groups", comdat_swap_case)]


def pairs_rc(*dirs):
    here = os.path.dirname(os.path.abspath(__file__))
    return subprocess.run([sys.executable, os.path.join(here, "compare.py"), "--pairs", *dirs],
                          capture_output=True).returncode


def valid_pair(d):
    """A directory with one test program whose direct object is `as`'s own (a valid pair)."""
    v = os.path.join(d, "valid")
    os.makedirs(v, exist_ok=True)
    o = assemble(v, "p", "\t.text\n\tret\n")
    os.replace(o, os.path.join(v, "p.lxa.o"))
    return v


def missing_dir_case(d):
    """Codex: `--pairs` with a missing directory alongside a valid pair fails (and the valid
    pair alone passes)."""
    v = valid_pair(d)
    return pairs_rc(v) == 0 and pairs_rc(v, os.path.join(d, "missing")) != 0


def empty_dir_case(d):
    """`--pairs` on a directory with no test programs fails."""
    empty = os.path.join(d, "empty")
    os.makedirs(empty, exist_ok=True)
    return pairs_rc(empty) != 0


def main():
    failures = 0
    with tempfile.TemporaryDirectory() as d:
        for name, case in CASES:
            a, b = case(d)
            same = shutil.copy(a, a + ".copy")
            if compare.compare(a, same, compare.collections.Counter()):
                print(f"FAIL {name}: an object differs from its copy")
                failures += 1
            diffs = compare.compare(a, b, compare.collections.Counter())
            if diffs:
                print(f"ok {name}: {diffs[0][:160]}")
            else:
                print(f"FAIL {name}: the changed object compares equal")
                failures += 1
        if lines_equal_case(d):
            print("ok equivalent line tables (moved DW_LNE_set_address operands) compare equal")
        else:
            print("FAIL equivalent line tables: they compare different, or no operand moved")
            failures += 1
        if dwarf5_case(d):
            print("ok a DWARF 5 line table compares equal to itself, its string relocations "
                  "located at header fields")
        else:
            print("FAIL a DWARF 5 line table: its string relocations are not all located at "
                  "header fields, or it differs from itself")
            failures += 1
        if missing_dir_case(d):
            print("ok --pairs fails on a missing directory beside a valid pair")
        else:
            print("FAIL --pairs accepts a missing directory beside a valid pair (or rejects the pair)")
            failures += 1
        if empty_dir_case(d):
            print("ok --pairs fails on a directory without test programs")
        else:
            print("FAIL --pairs accepts a directory without test programs")
            failures += 1
    print(f"elf-compare self-test: {len(CASES) + 4} cases, {failures} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
