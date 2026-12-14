#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
"""Compare a directly written ELF object with GNU `as`'s object for the same program
(PLAN.md, Testing item 8), through `readelf` and `objdump` only (black boxes).

    compare.py [--quiet] AS_OBJECT DIRECT_OBJECT
    compare.py --pairs [--quiet] [--as-flags FLAGS] [--stats FILE] DIR...

With `--pairs`, every `X.s` under each DIR (recursively) must have a direct object
`X.lxa.o` (and `X-L.lxa.o`, compared with `as -L`, when present); `X.s` is assembled with
`as --64 --fatal-warnings` and the two objects are compared. A `X.s` without `X.lxa.o` is an
error, so no test program is skipped silently, unless `X.lxa.refused` records that the writer
refused it with the `as` path (the data oracle writes these); refusals are listed and counted.
A `X.rej.s` is a source `as` is expected to reject (a link-oracle fixture) and is not paired.
A DIR that does not exist, or DIRs with no test program and no recorded refusal, are a
failure, so a wrong harness path cannot pass. Section names are exact, spaces and UTF-8
included (read by index from the section header string table, not from `readelf`'s display;
relocation sections are found by their file offset).

The normalised object (see `docs/ASM-x86_64.md`, "Direct ELF output"):

* every section but the symbol, string and relocation tables, the note `.note.gnu.property` and
  the debug sections: name, type, flags, entry size, alignment, size, contents (`objdump -s`)
  and the order of these sections. Code sections whose bytes differ are compared by their
  disassembly (`objdump -d`, same addresses and instruction text: the encoder's documented
  alternative encodings, docs/ENCODING.md) and reported as decoded-equal;
* the named symbols (not section symbols), as a multiset of name, value, size, type, binding,
  visibility and section name (`UND`, `COM`, `ABS`); and in each object, that `.symtab`'s
  `sh_info` is the index of the first non-local symbol (every symbol below it local, every one
  from it on not);
* every relocation section's header: the section it applies to (`sh_info`) and its symbol table
  (`sh_link`), by name, its type, flags, entry size and alignment; the relocations are matched
  by the section they apply to;
* every relocation of every section, by offset: type, target and addend. For a relocation type
  linear in the symbol (`LINEAR`: absolute, PC-relative, PLT and TLS offsets), a relocation
  against a section symbol or a local symbol of a non-mergeable section is normalised to the
  section and the symbol's value plus the addend; against a symbol of a mergeable section it
  keeps the symbol (a merged entry is found from the symbol, not the section offset). For the
  other types (GOT slots, TLS GOT entries) a section or local symbol is kept as such (the
  symbol selects the slot), with the addend. Any other symbol: its name and the addend;
* `.note.gnu.property`: the `x86 feature` (`GNU_PROPERTY_X86_FEATURE_1_AND`) property only, and
  when either object has it, the note section's type, flags and alignment. `as` may add its own
  `x86 ISA used` / `x86 feature used` notes (a configuration option of binutils), which say
  nothing about the program;
* line information: the decoded line rows of each sequence (linked address, file path, line,
  column, `is_stmt` from `default_is_stmt` and `DW_LNS_negate_stmt`; a row's linked address is the relocation of the `DW_LNE_set_address` operand in
  effect, its type and target, plus the advance since, when it is one `R_X86_64_64` replacing
  the whole operand; otherwise every relocation at the operand, the operand's bytes and the
  advance; or the bare decoded address when no relocation is in effect) and each sequence's
  linked end; the compilation unit's `DW_AT_name`, code range (`DW_AT_low_pc`/`high_pc` or
  the `.debug_ranges` list), `DW_AT_stmt_list` and `DW_AT_language`, and the `.debug_aranges`
  table; the other relocations of `.debug_line` by site (the DWARF 5 directory or file-table
  entry and field, else the offset), of `.debug_aranges` and `.debug_ranges` (by offset), and
  those of the unit header's `debug_abbrev_offset` (32- or 64-bit DWARF) and of the unit's
  address and section-offset attributes, every relocation at each in order (decoded addresses are section offsets, so only the relocations
  say which section they are in). Not compared: `DW_AT_comp_dir` and
  `DW_AT_producer`, the `DW_TAG_subprogram` entries some `as` versions add, and the bytes and
  string forms of these sections (the summary counts the objects whose `.debug_line` and
  `.debug_aranges` are byte-identical);
* `.eh_frame`: bytes and relocations as above (when the bytes differ:
  `readelf --debug-dump=frames-interp` and every CIE's header, augmentation data included,
  reported as decoded-equal).

`tests/elf/selftest.py` checks that the comparator tells apart objects that link differently.

Exit status 0 when every pair is equal after normalisation. The last line of output counts the
objects and the byte-identical sections.
"""
import collections
import os
import re
import struct
import subprocess
import sys
import tempfile

SKIP = {".symtab", ".strtab", ".shstrtab", ".note.gnu.property"}
DEBUG = re.compile(r"^\.debug_")


def run(cmd, check=True):
    p = subprocess.run(cmd, capture_output=True, encoding="utf-8", errors="surrogateescape")
    if check and p.returncode != 0:
        raise RuntimeError(f"{' '.join(cmd)} failed: {p.stderr.strip()[:400]}")
    return p


def section_names(obj):
    """The exact name of every section, by index, from the section header table and its string
    table (ELF: `e_shoff`, `e_shentsize`, `e_shnum`, `e_shstrndx`; `sh_name` and `sh_offset`):
    `readelf -SW` pads its name column, so a name with leading or trailing spaces can't be read
    from it."""
    b = open(obj, "rb").read()
    shoff, = struct.unpack_from("<Q", b, 0x28)
    shentsize, shnum, shstrndx = struct.unpack_from("<HHH", b, 0x3a)
    hdr = [struct.unpack_from("<IIQQQQIIQQ", b, shoff + k * shentsize) for k in range(shnum)]
    strs = hdr[shstrndx][4]
    names = {}
    for k, h in enumerate(hdr):
        o = strs + h[0]
        names[k] = b[o:b.index(b"\0", o)].decode("utf-8", "surrogateescape")
    return names


def sections(obj):
    """`readelf -SW`: index -> dict, with the exact names of `section_names`."""
    out = {}
    names = section_names(obj)
    for line in run(["readelf", "-SW", obj]).stdout.splitlines():
        # The name may contain spaces (a quoted section name): everything up to the type.
        m = re.match(r"\s*\[\s*(\d+)\]\s(.*?)\s+(\S+)\s+([0-9a-f]{16})\s+([0-9a-f]+)\s+([0-9a-f]+)"
                     r"\s+([0-9a-f]+)\s+(\S*?)\s*(\d+)\s+(\d+)\s+(\d+)\s*$", line)
        if not m:
            continue
        i = int(m.group(1))
        if i == 0:
            continue
        # The name by index from the string table: `readelf` may render it otherwise (it
        # truncates some UTF-8 names).
        out[i] = {"name": names[i], "type": m.group(3), "size": int(m.group(6), 16),
                  "es": int(m.group(7), 16), "flags": m.group(8), "link": int(m.group(9)),
                  "info": int(m.group(10)), "align": int(m.group(11))}
    if set(out) != set(names) - {0}:
        raise SystemExit(f"{obj}: readelf -SW lists sections {sorted(out)}, the section header "
                         f"table {len(names)}")
    return out


def symbols(obj):
    """`readelf -sW`: number -> dict."""
    out = {}
    for line in run(["readelf", "-sW", "--unicode=hex", obj]).stdout.splitlines():
        m = re.match(r"\s*(\d+):\s+([0-9a-f]+)\s+(\d+|0x[0-9a-f]+)\s+(\S+)\s+(\S+)\s+(\S+)"
                     r"\s+(\S+)\s?(.*)$", line)
        if not m:
            continue
        out[int(m.group(1))] = {"value": int(m.group(2), 16), "size": int(m.group(3), 0),
                                "type": m.group(4), "bind": m.group(5), "vis": m.group(6),
                                "ndx": m.group(7), "name": m.group(8)}
    return out


def section_headers(obj):
    """Every section header, by index: (sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size,
    sh_link, sh_info, sh_addralign, sh_entsize)."""
    b = open(obj, "rb").read()
    shoff, = struct.unpack_from("<Q", b, 0x28)
    shentsize, shnum = struct.unpack_from("<HH", b, 0x3a)
    return [struct.unpack_from("<IIQQQQIIQQ", b, shoff + k * shentsize) for k in range(shnum)]


SHT_RELA, SHT_REL, SHT_GROUP = 4, 9, 17


def groups(obj):
    """Section index -> the signature of its section group (`SHT_GROUP`: a flag word, then the
    member indices; the signature is the name of symbol `sh_info` of the table `sh_link`)."""
    b = open(obj, "rb").read()
    hdrs = section_headers(obj)
    out = {}
    for h in hdrs:
        if h[1] != SHT_GROUP:
            continue
        symtab = hdrs[h[6]]
        strtab = hdrs[symtab[6]]
        st_name, = struct.unpack_from("<I", b, symtab[4] + 24 * h[7])
        o = strtab[4] + st_name
        sig = b[o:b.index(b"\0", o)].decode("utf-8", "surrogateescape")
        for k in range(1, h[5] // 4):
            m, = struct.unpack_from("<I", b, h[4] + 4 * k)
            out[m] = sig
    return out


def relocations(obj):
    """`readelf -rW`: relocation section index -> [(offset, type, symbol number, addend)].
    Each `Relocation section ... at offset 0x...` heading is matched to its section by that file
    offset (`sh_offset` of an `SHT_RELA`/`SHT_REL` section), not by `readelf`'s quoted name,
    which a name containing `'` makes ambiguous, and which need not be unique (two COMDAT
    groups each with a `.rela.text.foo`). Every relocation section with entries must appear,
    with as many entries as its header says."""
    hdrs = section_headers(obj)
    names = section_names(obj)
    by_off = {h[4]: k for k, h in enumerate(hdrs) if h[1] in (SHT_RELA, SHT_REL) and h[5] > 0}
    out = {}
    counts = {}
    cur = None
    for line in run(["readelf", "-rW", "--unicode=hex", obj]).stdout.splitlines():
        if line.startswith("Relocation section "):
            m = re.search(r" at offset 0x([0-9a-f]+) contains (\d+) entr(?:y|ies):$", line)
            if not m or int(m.group(1), 16) not in by_off:
                raise SystemExit(f"{obj}: readelf -rW heading not matched to a relocation "
                                 f"section: {line!r}")
            k = by_off[int(m.group(1), 16)]
            if k in out:
                raise SystemExit(f"{obj}: relocation section [{k}] {names[k]!r} listed twice")
            cur = out.setdefault(k, [])
            counts[k] = int(m.group(2))
            continue
        # An entry with a symbol: value, name and signed addend; without one (symbol 0, as in
        # `R_X86_64_NONE`): the addend alone.
        m = re.match(r"([0-9a-f]{16})\s+([0-9a-f]{16})\s+(\S+)\s+(?:(?:[0-9a-f]+\s+.*?)?"
                     r"\s*([+-])\s*([0-9a-f]+)|([0-9a-f]+))\s*$", line)
        if m and cur is not None:
            info = int(m.group(2), 16)
            if m.group(4) is not None:
                add = int(m.group(5), 16) * (-1 if m.group(4) == "-" else 1)
            else:
                add = int(m.group(6), 16)
            cur.append((int(m.group(1), 16), m.group(3), info >> 32, add))
    for k in by_off.values():
        h = hdrs[k]
        want = h[5] // h[9] if h[9] else None
        if k not in out or len(out[k]) != counts[k] or (want is not None and want != counts[k]):
            raise SystemExit(f"{obj}: relocation section [{k}] {names[k]!r}: "
                             f"{len(out.get(k, []))} entries read, {counts.get(k)} listed, "
                             f"{want} in its header")
    return out


def contents(obj):
    """`objdump -s`: section name -> bytes."""
    out = {}
    cur = None
    for line in run(["objdump", "-s", obj]).stdout.splitlines():
        m = re.match(r"Contents of section (.*):$", line)
        if m:
            cur = out.setdefault(m.group(1), bytearray())
            continue
        m = re.match(r" ([0-9a-f]+) ((?:[0-9a-f]{2,8} ?){1,4})", line)
        if m and cur is not None:
            cur += bytes.fromhex(m.group(2).replace(" ", ""))
    return {k: bytes(v) for k, v in out.items()}


def disassembly(obj, sec):
    """The instructions of a section: (address, text) with the raw bytes dropped."""
    out = []
    for line in run(["objdump", "-d", "-w", "--no-show-raw-insn", "-j", sec, obj]).stdout.splitlines():
        m = re.match(r"\s+([0-9a-f]+):\s+(.*)$", line)
        if m:
            out.append((int(m.group(1), 16), re.sub(r"\s+", " ", m.group(2)).strip()))
    return out


def features(obj):
    """The `x86 feature:` properties of `readelf -n`."""
    return sorted(l.strip() for l in run(["readelf", "-n", obj]).stdout.splitlines()
                  if re.search(r"x86 feature:", l) and "used" not in l)


def header_sites(data):
    """The fields of the directory and file-name tables of DWARF 5 `.debug_line` headers (DWARF 5,
    6.2.4): offset -> (unit, "dir" or "file", entry, content type). Other versions have none."""
    sites = {}
    pos, unit = 0, 0

    def uleb(p):
        v, sh = 0, 0
        while True:
            b = data[p]; p += 1
            v |= (b & 0x7f) << sh; sh += 7
            if b < 0x80:
                return v, p
    sizes = {0x0b: 1, 0x05: 2, 0x06: 4, 0x07: 8, 0x1e: 16, 0x1f: 4, 0x0e: 4, 0x17: 4}
    while pos + 4 <= len(data):
        length, = struct.unpack_from("<I", data, pos)
        off = 8 if length == 0xffffffff else 4
        if off == 8:
            length, = struct.unpack_from("<Q", data, pos + 4)
            off = 12
        end = pos + off + length
        version, = struct.unpack_from("<H", data, pos + off)
        if version == 5:
            # Version, address and segment selector sizes, header length; then the minimum
            # instruction length, maximum operations, default_is_stmt, line base, line range,
            # opcode base and the standard opcode lengths.
            p = pos + off + 4 + (8 if off == 12 else 4)
            opcode_base = data[p + 5]
            p += 6 + opcode_base - 1
            for table in ("dir", "file"):
                nfmt = data[p]; p += 1
                fmt = []
                for _ in range(nfmt):
                    ct, p = uleb(p)
                    form, p = uleb(p)
                    fmt.append((ct, form))
                count, p = uleb(p)
                for e in range(count):
                    for ct, form in fmt:
                        if form in sizes:
                            if form in (0x1f, 0x0e, 0x17):
                                sites[p] = (unit, table, e, ct)
                            p += 4 if form in (0x1f, 0x0e, 0x17) and off == 4 else \
                                8 if form in (0x1f, 0x0e, 0x17) else sizes[form]
                        elif form == 0x08:     # DW_FORM_string
                            p = data.index(0, p) + 1
                        elif form == 0x0f:     # DW_FORM_udata
                            _, p = uleb(p)
                        elif form == 0x09:     # DW_FORM_block
                            n, p = uleb(p)
                            p += n
                        else:
                            return sites
        pos, unit = end, unit + 1
    return sites


def line_sequences(obj, secs, syms, rels, data):
    """The line rows per sequence: [(section, end, [(addr, path, line, col, is_stmt)])], from
    `readelf --debug-dump=rawline`, with the file table and the relocations `rels` of
    `.debug_line` outside `DW_LNE_set_address` operands (by site, `header_sites`; `data` is the
    section's bytes). Each row's address, and each sequence's end, is the address it has once
    linked, from the last `DW_LNE_set_address` operand before it: with one `R_X86_64_64` there,
    which replaces the whole operand, its type and normalised target plus the advance since;
    with any other relocations, all of them, the operand's bytes and the advance; with none (or
    no `DW_LNE_set_address`), the decoded address. So equivalent encodings that move the
    operands compare equal, and a row that a relocation no longer reaches, or reaches
    differently, does not. A sequence's section is its first row's (or its end's) relocation
    target."""
    raw = run(["readelf", "--debug-dump=rawline", obj]).stdout
    dirs, files = {}, {}
    operands = set()  # offsets of DW_LNE_set_address operands
    seqs = []
    table = None
    state = None
    rows = None
    num = r"(0x[0-9a-fA-F]+|\d+)"

    default_stmt = None

    def fresh():
        return {"addr": 0, "file": 1, "line": 1, "col": 0, "op": None, "base": 0,
                "stmt": default_stmt}
    for line in raw.splitlines():
        if m := re.search(r"Initial value of 'is_stmt':\s*(\d+)", line):
            default_stmt = int(m.group(1))
            continue
        if "The Directory Table" in line:
            table = "dirs"; continue
        if "The File Name Table" in line:
            table = "files"; continue
        if "Line Number Statements" in line:
            table = None
            state = fresh()
            rows = []
            continue
        f = line.split("\t")
        if table == "dirs" and len(f) >= 2 and f[0].strip().isdigit():
            dirs[int(f[0])] = re.sub(r"^\(.*?\):\s*", "", f[-1].strip())
        elif table == "files" and len(f) >= 3 and f[0].strip().isdigit():
            files[int(f[0])] = (int(f[1]), re.sub(r"^\(.*?\):\s*", "", f[-1].strip()))
        elif state is not None:
            row = False
            if m := re.search(r"Set is_stmt to (\d+)", line):
                state["stmt"] = int(m.group(1))
            elif m := re.search(r"Set File Name to entry (\d+)", line):
                state["file"] = int(m.group(1))
            elif m := re.search(r"Set column to (\d+)", line):
                state["col"] = int(m.group(1))
            elif m := re.search(r"set Address to " + num, line):
                state["addr"] = state["base"] = int(m.group(1), 0)
                # The operand follows the opcode's 0, its length (one byte) and 2.
                o = re.match(r"\s*\[0x([0-9a-f]+)\]", line)
                state["op"] = int(o.group(1), 16) + 3 if o else None
                if o:
                    operands.add(state["op"])
            elif m := re.search(r"Advance Line by -?\d+ to (\d+)", line):
                state["line"] = int(m.group(1))
            elif m := re.search(r"Advance PC by (?:constant )?\d+ to " + num, line):
                state["addr"] = int(m.group(1), 0)
            elif m := re.search(r"Special opcode \d+: advance Address by \d+ to " + num +
                                r" and Line by -?\d+ to (\d+)", line):
                state["addr"] = int(m.group(1), 0)
                state["line"] = int(m.group(2))
                row = True
            elif re.search(r"\]\s+Copy", line):
                row = True
            elif "End of Sequence" in line:
                seqs.append((rows, (state["addr"], state["op"], state["base"])))
                state = fresh()
                rows = []
            if row:
                rows.append(((state["addr"], state["op"], state["base"]), state["file"],
                             state["line"], state["col"], state["stmt"]))

    def path(fi):
        d, n = files.get(fi, (0, f"?{fi}"))
        return os.path.normpath(os.path.join(dirs[d], n) if d in dirs else n)
    at_op = {}
    for r in rels:
        if r[0] in operands:
            at_op.setdefault(r[0], []).append(r)
    # The others by site: the directory or file-table entry and field of a DWARF 5 header
    # (`header_sites`), or the bare offset when they relocate anything else.
    sites = header_sites(data)
    others = sorted(((sites.get(r[0], ("offset", r[0])), r[1]) + target(r, secs, syms)
                     for r in rels if r[0] not in operands), key=repr)

    def linked(a):
        addr, op, base = a
        rs = at_op.get(op, [])
        if not rs:
            return ("unrelocated", addr)
        if len(rs) == 1 and rs[0][1] == "R_X86_64_64" and data[op - 1:op] == b"\x02" and \
                data[op - 2:op - 1] == b"\x09":
            # One relocation that replaces the whole eight-byte operand.
            t, add = target(rs[0], secs, syms)
            if t[0] == "sec":
                return (rs[0][1], t, add + addr - base)
            return (rs[0][1], t, add, addr - base)
        # Anything else: every relocation, the operand's bytes and the advance since.
        return ("relocations", tuple((r[1],) + target(r, secs, syms) for r in rs),
                bytes(data[op:op + 8]).hex(), addr - base)
    out = []
    for rs, end in seqs:
        lrows = [(linked(a), path(fi), l, c, st) for (a, fi, l, c, st) in rs]
        lend = linked(end)
        first = (lrows[0][0] if lrows else lend)
        out.append((str(first[1]) if first[0] != "unrelocated" else "?", lend, lrows))
    return sorted(out, key=lambda s: str(s)), [path(i) for i in sorted(files)], others


# The compilation unit attributes whose relocations are compared: addresses and offsets into
# other debug sections (not the string offsets, which depend on the strings).
CU_RELOCATED = ("DW_AT_low_pc", "DW_AT_high_pc", "DW_AT_stmt_list", "DW_AT_ranges")


def compile_unit(obj):
    """The compared attributes of the first compilation unit (`readelf -wi`), and the offsets in
    `.debug_info` of those in `CU_RELOCATED`."""
    out, offs = {}, {}
    unit = False
    for line in run(["readelf", "-wi", obj]).stdout.splitlines():
        if "DW_TAG_compile_unit" in line:
            unit = True; continue
        if unit and "Abbrev Number" in line:
            break
        m = re.match(r"\s*<([0-9a-f]+)>\s+(DW_AT_\w+)\s*:\s*(.*)$", line)
        if unit and m and m.group(2) in CU_RELOCATED:
            offs[m.group(2)] = int(m.group(1), 16)
        if unit and m and m.group(2) not in ("DW_AT_comp_dir", "DW_AT_producer"):
            v = re.sub(r"^\(indirect string, offset: 0x[0-9a-f]+\): ", "", m.group(3).strip())
            v = re.sub(r"^\(index: 0x[0-9a-f]+\): ", "", v)
            out[m.group(2)] = v
    return out, offs


def ranges_and_aranges(obj):
    r = run(["readelf", "--debug-dump=Ranges", "--debug-dump=aranges", obj]).stdout
    out = []
    for line in r.splitlines():
        m = re.match(r"\s+(?:[0-9a-f]{8}\s+)?([0-9a-f]{16})\s+([0-9a-f]{16})", line)
        if m:
            out.append((int(m.group(1), 16), int(m.group(2), 16)))
    return out


# The relocation types whose value is linear in the symbol's address (`S + A`, `S + A - P`, or an
# offset of `S + A` from the thread pointer or the TLS block): for them a local symbol may be
# replaced by its section and the symbol's value added to the addend. For the others (GOT
# slots, TLS descriptors and module entries) the symbol selects an entry and the addend adjusts
# the entry's address, so the symbol is kept.
LINEAR = {"R_X86_64_8", "R_X86_64_16", "R_X86_64_32", "R_X86_64_32S", "R_X86_64_64",
          "R_X86_64_PC8", "R_X86_64_PC16", "R_X86_64_PC32", "R_X86_64_PC64", "R_X86_64_PLT32",
          "R_X86_64_TPOFF32", "R_X86_64_TPOFF64", "R_X86_64_DTPOFF32", "R_X86_64_DTPOFF64",
          "R_X86_64_GOTOFF64"}


def target(r, secs, syms):
    """A relocation's normalised (target, addend). For a `LINEAR` type, a section symbol or a
    local symbol of a non-mergeable section is its section and offset, and a local symbol of a
    mergeable section keeps its section and value, and the addend. For other types a section
    symbol is its section, a local symbol its section and value, with the addend. Any other
    symbol is its name and the addend."""
    off, ty, si, add = r
    s = syms.get(si)
    if s is None:
        return (("?", si), add)
    if s["ndx"].isdigit():
        sec = secs.get(int(s["ndx"]), {"name": "?", "flags": ""})
        merge = "M" in sec["flags"]
        if ty not in LINEAR:
            if s["type"] == "SECTION":
                return (("slot-sec", sec["name"], s["value"]), add)
            if s["bind"] == "LOCAL":
                return (("slot-local", sec["name"], s["value"]), add)
        elif s["type"] == "SECTION" or (s["bind"] == "LOCAL" and not merge):
            return (("sec", sec["name"]), s["value"] + add)
        elif s["bind"] == "LOCAL":
            return (("mergesym", sec["name"], s["value"]), add)
    return (("sym", s["name"]), add)


def sym_section(s, secs):
    if s["ndx"].isdigit():
        return secs.get(int(s["ndx"]), {"name": "?"})["name"]
    return s["ndx"]


class Obj:
    def __init__(self, path):
        self.path = path
        self.secs = sections(path)
        self.syms = symbols(path)
        self.rels = relocations(path)
        self.groups = groups(path)
        self.data = contents(path)
        self.byname = {s["name"]: s for s in self.secs.values()}


def compare(a_path, b_path, stats):
    """Differences between `as`'s object `a` and the direct object `b` (a list of strings)."""
    a, b = Obj(a_path), Obj(b_path)
    diffs = []

    def plain(o):
        return {n for n in o.byname if n not in SKIP and not n.startswith(".rela")
                and not DEBUG.match(n)}
    pa, pb = plain(a), plain(b)
    if pa != pb:
        diffs.append(f"sections: only in as: {sorted(pa - pb)}, only in direct: {sorted(pb - pa)}")
    else:
        # The order of the compared sections (the linker lays input sections out in order).
        oa = [a.secs[i]["name"] for i in sorted(a.secs) if a.secs[i]["name"] in pa]
        ob = [b.secs[i]["name"] for i in sorted(b.secs) if b.secs[i]["name"] in pb]
        if oa != ob:
            diffs.append(f"section order: {oa} (as) vs {ob} (direct)")
    for n in sorted(pa & pb):
        sa, sb = a.byname[n], b.byname[n]
        for k in ("type", "flags", "es", "align", "size"):
            if sa[k] != sb[k]:
                diffs.append(f"{n}: {k} {sa[k]} (as) vs {sb[k]} (direct)")
        da, db = a.data.get(n, b""), b.data.get(n, b"")
        stats["sections"] += 1
        if da == db:
            stats["identical"] += 1
        elif "X" in sa["flags"] and len(da) == len(db) and \
                disassembly(a_path, n) == disassembly(b_path, n):
            stats["decoded"] += 1
        elif n == ".eh_frame" and len(da) == len(db) and frames(a_path) == frames(b_path) \
                and cie_headers(a_path) == cie_headers(b_path):
            stats["decoded"] += 1
        else:
            first = next((i for i in range(min(len(da), len(db))) if da[i] != db[i]),
                         min(len(da), len(db)))
            diffs.append(f"{n}: contents differ at offset {first:#x}")
    # Symbols.
    def symset(o):
        return collections.Counter(
            (s["name"], s["value"], s["size"], s["type"], s["bind"], s["vis"], sym_section(s, o.secs))
            for s in o.syms.values() if s["type"] != "SECTION" and s["name"])
    # `.symtab`'s `sh_info` is one more than the last local symbol's index: the locals (the
    # null symbol included) come first (System V ABI, "Symbol Table").
    def first_global(o):
        h = o.byname.get(".symtab")
        if h is None:
            return None
        bad = [i for i, sy in o.syms.items() if (sy["bind"] == "LOCAL") != (i < h["info"])]
        return f"sh_info {h['info']}, symbol {bad[0]} is {o.syms[bad[0]]['bind']}" if bad else None
    for o, who in ((a, "as"), (b, "direct")):
        if (e := first_global(o)) is not None:
            diffs.append(f".symtab ({who}): {e}")
    ca, cb = symset(a), symset(b)
    if ca != cb:
        diffs.append(f"symbols: only in as: {sorted((ca - cb).elements())[:6]}, "
                     f"only in direct: {sorted((cb - ca).elements())[:6]}")
    # Relocation sections: each one's header (type, flags, entry size, alignment), the section
    # it applies to (`sh_info`) and its symbol table (`sh_link`), resolved to names. The
    # relocations are then found from the section they apply to, not from their name.
    # Keyed by section index (names need not be unique: two COMDAT groups' `.rela.text.foo`),
    # their headers compared as a multiset; each relocation section's entries go to the section
    # its `sh_info` names (same-named targets, like the rest of this comparator, together).
    def relsecs(o):
        out = []
        for i in sorted(o.secs):
            h = o.secs[i]
            if h["type"] in ("RELA", "REL"):
                applies = o.secs.get(h["info"], {"name": "?"})["name"]
                link = o.secs.get(h["link"], {"name": "?"})["name"]
                out.append((i, (h["name"], applies, link, h["type"], h["flags"], h["es"],
                                h["align"])))
        return out
    rsa, rsb = relsecs(a), relsecs(b)
    if sorted(r for _, r in rsa) != sorted(r for _, r in rsb):
        diffs.append(f"relocation sections (applies to, symbol table, type, flags, entry size, "
                     f"alignment): {rsa} (as) vs {rsb} (direct)")
    def applied(o, rs):
        out = {}
        for i, (_name, applies, *_rest) in rs:
            out.setdefault(applies, []).extend(o.rels.get(i, []))
        return out
    ra_all, rb_all = applied(a, rsa), applied(b, rsb)
    # The relocations of sections in a group, by target name, as a multiset of (group signature,
    # the target section's relocations): same-named sections of different COMDAT groups are
    # kept and discarded independently by the linker, so pooling them is not enough.
    def grouped(o, rs):
        out = {}
        for i, (_name, applies, *_rest) in rs:
            sig = o.groups.get(o.secs[i]["info"])
            if sig is not None:
                out.setdefault(applies, []).append(
                    (sig, sorted((r[0], r[1]) + target(r, o.secs, o.syms) for r in o.rels.get(i, []))))
        return {n: sorted(v) for n, v in out.items()}
    ga, gb = grouped(a, rsa), grouped(b, rsb)
    if ga != gb:
        diffs.append(f"relocations by COMDAT group: {ga} (as) vs {gb} (direct)")
    def rels(o, allr, n):
        return sorted((r[0], r[1]) + target(r, o.secs, o.syms) for r in allr.get(n, []))
    for n in sorted((pa & pb) | {".eh_frame"}):
        ra, rb = rels(a, ra_all, n), rels(b, rb_all, n)
        stats["relsecs"] += 1 if ra or rb else 0
        if ra != rb:
            only_a = [x for x in ra if x not in rb][:4]
            only_b = [x for x in rb if x not in ra][:4]
            diffs.append(f"relocations of {n}: as has {only_a}, direct has {only_b}")
        elif ra:
            ia = [x[:2] + (x[3],) for x in ra_all.get(n, [])]
            ib = [x[:2] + (x[3],) for x in rb_all.get(n, [])]
            if ia == ib:
                stats["relsame"] += 1
    if features(a_path) != features(b_path):
        diffs.append(f"x86 feature property: {features(a_path)} (as) vs {features(b_path)} (direct)")
    # The note carrying the CET property: its section's type, flags and alignment (the linker
    # merges it into `PT_GNU_PROPERTY` only when it is an allocated note).
    if features(a_path) or features(b_path):
        def note(o):
            h = o.byname.get(".note.gnu.property")
            return h and (h["type"], h["flags"], h["align"])
        if note(a) != note(b):
            diffs.append(f".note.gnu.property (type, flags, alignment): {note(a)} (as) vs "
                         f"{note(b)} (direct)")
    # Line information.
    la = ".debug_line" in a.byname
    lb = ".debug_line" in b.byname
    if la != lb:
        diffs.append(f".debug_line: {'present' if la else 'absent'} (as) vs "
                     f"{'present' if lb else 'absent'} (direct)")
    elif la:
        sa, fa, la_ = line_sequences(a_path, a.secs, a.syms, ra_all.get(".debug_line", []),
                                     a.data.get(".debug_line", b""))
        sb, fb, lb_ = line_sequences(b_path, b.secs, b.syms, rb_all.get(".debug_line", []),
                                     b.data.get(".debug_line", b""))
        if la_ != lb_:
            diffs.append(f"relocations of .debug_line outside DW_LNE_set_address operands: "
                         f"{la_[:4]} (as) vs {lb_[:4]} (direct)")
        if fa != fb:
            diffs.append(f"line table files: {fa} (as) vs {fb} (direct)")
        if sa != sb:
            diffs.append(f"line rows differ: {str(sa)[:300]} (as) vs {str(sb)[:300]} (direct)")
        (cua, cra), (cub, crb) = compile_unit(a_path), compile_unit(b_path)
        if cua != cub:
            diffs.append(f"compilation unit: {cua} (as) vs {cub} (direct)")
        # The relocations of the compilation unit's address and section-offset attributes.
        # The unit header's `debug_abbrev_offset`, whose relocation picks the table (DWARF 5,
        # 7.5.1.1; DWARF 4, 7.5.1.1): after the initial length (4 bytes, or 12 in 64-bit DWARF:
        # 0xffffffff and an 8-byte length) and the 2-byte version, and in DWARF 5 also the unit
        # type and address size.
        def header(o, offs):
            d = o.data.get(".debug_info", b"")
            if len(d) >= 4:
                n = 12 if struct.unpack_from("<I", d, 0)[0] == 0xffffffff else 4
                if len(d) >= n + 2:
                    v, = struct.unpack_from("<H", d, n)
                    offs = dict(offs, debug_abbrev_offset=n + (4 if v == 5 else 2))
            return offs
        cra, crb = header(a, cra), header(b, crb)

        # Every relocation at each site, in the order of the relocation table.
        def curels(o, allr, offs):
            byoff = {}
            for r in allr.get(".debug_info", []):
                byoff.setdefault(r[0], []).append(r)
            return {at: [(r[1],) + target(r, o.secs, o.syms) for r in byoff.get(off, [])]
                    for at, off in offs.items()}
        cia, cib = curels(a, ra_all, cra), curels(b, rb_all, crb)
        if cia != cib:
            diffs.append(f"compilation unit relocations: {cia} (as) vs {cib} (direct)")
        if ranges_and_aranges(a_path) != ranges_and_aranges(b_path):
            diffs.append("address ranges differ")
        # Decoded addresses in a relocatable object are section offsets, the same for every
        # section: the relocations say which section each one is in.
        for n in (".debug_aranges", ".debug_ranges"):
            ra, rb = rels(a, ra_all, n), rels(b, rb_all, n)
            if ra != rb:
                diffs.append(f"relocations of {n}: as has {ra[:4]}, direct has {rb[:4]}")
        stats["lines"] += 1
        if all(a.data.get(n) == b.data.get(n) for n in (".debug_line", ".debug_aranges")):
            stats["linesame"] += 1
    return diffs


def cie_headers(obj):
    """For each FDE of `.eh_frame`, in order, its CIE's header (`readelf --debug-dump=frames`):
    version, augmentation, alignment factors, return address column and augmentation data (the
    FDE pointer encoding, which decides how the linker reads every initial location)."""
    cies, cur, out = {}, None, []
    for line in run(["readelf", "--debug-dump=frames", obj]).stdout.splitlines():
        if m := re.match(r"([0-9a-f]{8}) [0-9a-f]+ [0-9a-f]+ CIE", line):
            cur = cies.setdefault(m.group(1), [])
        elif m := re.match(r"[0-9a-f]{8} [0-9a-f]+ [0-9a-f]+ FDE cie=([0-9a-f]{8})", line):
            cur = None
            out.append(m.group(1))
        elif cur is not None and (m := re.match(
                r"\s+(Version|Augmentation|Code alignment factor|Data alignment factor|"
                r"Return address column|Augmentation data):\s*(.*)$", line)):
            cur.append((m.group(1), m.group(2).strip()))
    return [tuple(cies.get(c, [])) for c in out]


def frames(obj):
    return re.sub(r"^[0-9a-f]{8} [0-9a-f]{16} [0-9a-f]{8} ", "",
                  run(["readelf", "--debug-dump=frames-interp", obj]).stdout, flags=re.M)


def main(argv):
    quiet = "--quiet" in argv
    argv = [x for x in argv if x != "--quiet"]
    statsfile = None
    if "--stats" in argv:
        i = argv.index("--stats"); statsfile = argv[i + 1]; del argv[i:i + 2]
    stats = collections.Counter()
    failures = 0
    pairs = []
    refused = []
    if argv and argv[0] == "--pairs":
        if len(argv) < 2:
            print("FAIL --pairs: no directory given")
            failures += 1
        for d in argv[1:]:
            if not os.path.isdir(d):
                print(f"FAIL {d}: not a directory")
                failures += 1
                continue
            for root, _, names in os.walk(d):
                for n in sorted(names):
                    if n.endswith(".s") and not n.endswith(".rej.s"):
                        base = os.path.join(root, n[:-2])
                        if not os.path.exists(base + ".lxa.o") and \
                                os.path.exists(base + ".lxa.refused"):
                            msg = open(base + ".lxa.refused").read().strip()
                            if "use the `as` path" in msg:
                                refused.append(f"{base}.s: {msg}")
                                continue
                        if not os.path.exists(base + ".lxa.o"):
                            print(f"FAIL {base}.s: no direct object {base}.lxa.o")
                            failures += 1
                            continue
                        pairs.append((base + ".s", base + ".lxa.o", []))
                        if os.path.exists(base + "-L.lxa.o"):
                            pairs.append((base + ".s", base + "-L.lxa.o", ["-L"]))
        if not pairs and not refused:
            print(f"FAIL {' '.join(argv[1:])}: no test programs found")
            failures += 1
    elif len(argv) == 2:
        pairs.append((None, argv[1], argv[0]))
    else:
        print(__doc__)
        return 2
    with tempfile.TemporaryDirectory() as tmp:
        for k, (src, direct, extra) in enumerate(pairs):
            if src is None:
                ref = extra
            else:
                ref = os.path.join(tmp, f"{k}.o")
                p = run(["as", "--64", "--fatal-warnings", *extra, src, "-o", ref], check=False)
                if p.returncode != 0:
                    print(f"FAIL {src}: as rejects it: {p.stderr.strip()[:300]}")
                    failures += 1
                    continue
            try:
                diffs = compare(ref, direct, stats)
            except RuntimeError as e:
                diffs = [str(e)]
            stats["objects"] += 1
            if diffs:
                failures += 1
                print(f"FAIL {direct}:")
                for d in diffs[:12]:
                    print(f"  {d}")
            elif not quiet:
                print(f"ok {direct}")
    line = (f"elf-compare: {stats['objects']} objects, {failures} failures; sections: "
            f"{stats['identical']}/{stats['sections']} byte-identical, {stats['decoded']} "
            f"decoded-equal; relocation sections: {stats['relsame']}/{stats['relsecs']} "
            f"identical entry lists; {stats['lines']} with line information, "
            f"{stats['linesame']} with byte-identical .debug_line and .debug_aranges")
    if refused:
        line += f"; {len(refused)} refused by the writer (the `as` path)"
    for r in refused:
        print(f"refused {r}")
    print(line)
    if statsfile:
        with open(statsfile, "a") as f:
            f.write(line + "\n")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
