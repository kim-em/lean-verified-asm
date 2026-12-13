#!/usr/bin/env python3
# Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
# Released under the MIT licence, see the LICENSE file.
"""Self-test of tests/elf/compare.py: objects that differ in what the linker does with them must
be told apart. Each case assembles a small source with `as`, then makes a second object, by
patching the first one's bytes or by assembling another source. The two objects behave
differently once linked, yet they agree on the sections, symbols and relocation entries an
earlier version of the comparator looked at. The comparator must find a difference. Every
object must also compare equal to an unchanged copy of itself, and two encodings of the same
line table (DWARF versions whose `DW_LNE_set_address` operands sit at different offsets) must
compare equal.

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


def assemble(d, name, src):
    s, o = os.path.join(d, name + ".s"), os.path.join(d, name + ".o")
    open(s, "w").write(src)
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


CASES = [("relocation section linkage", rela_info_case), ("GOT relocation target", got_case),
         ("DWARF relocations", dwarf_case), ("CET note flags", note_case),
         ("CIE pointer encoding", cie_case), ("section order", order_case),
         ("GOT relocation against a section symbol's value", got_section_case)]

# A pair that must compare equal although its bytes differ: the same program assembled with the
# default DWARF version and with `-gdwarf-4`, whose DW_LNE_set_address operands move.
LINES_SRC = ('\t.file 1 "a.c"\n\t.text\n\t.loc 1 1 1\n\tnop\n\t.loc 1 3 2\n\tret\n'
             '\t.section .text.b,"ax",@progbits\n\t.loc 1 2 1\n\tnop\n\tret\n')


def lines_equal_case(d):
    a = assemble(d, "lines", LINES_SRC)
    b = os.path.join(d, "lines4.o")
    subprocess.run(["as", "--64", "--fatal-warnings", "-gdwarf-4", os.path.join(d, "lines.s"),
                    "-o", b], check=True)
    oa, ob = compare.Obj(a), compare.Obj(b)
    moved = [r[0] for r in oa.rels[".rela.debug_line"]] != [r[0] for r in ob.rels[".rela.debug_line"]]
    return moved and not compare.compare(a, b, compare.collections.Counter())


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
    print(f"elf-compare self-test: {len(CASES) + 1} cases, {failures} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
