/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Elf.Bytes
public import Std.Data.HashMap.Basic

/-!
# ELF64 relocatable objects

The file format of a little-endian ELF64 relocatable object (`ET_REL`), from the ELF
specification (the System V ABI, *Object Files*: the ELF header, section headers, the symbol
table and relocation entries), for the machines whose ABI uses the standard ELF64 layout: the
caller gives `e_machine` (`EM_X86_64` is 62, `EM_AARCH64` 183) and the relocation type
numbers, which the processor supplements define (for x86-64, `X86Asm.Elf.Arch`). The
serializer assumes what x86-64 and AArch64 share, and changing `e_machine` alone does not make
it right for an ABI that departs from it: `e_flags` is 0, and relocations are `RELA` only, each
the standard `Elf64_Rela` whose `r_info` is the little-endian 64-bit word
`ELF64_R_INFO(sym, type)` (symbol index in the high 32 bits). Little-endian MIPS64, for
instance, lays `r_info` out otherwise (the 4-byte symbol index first, then the 1-byte
`r_ssym`, then three 1-byte relocation types) and needs its own `e_flags`, so it is not
supported.

`serialize` lays a list of sections out after the 64-byte ELF header, each at an
offset aligned to its `addralign`, and writes the section header table (8-byte aligned) after
them. Section 0 is the null section, which the caller does not list; `.shstrtab` is built
here and is the last section. The caller gives section names, and section header fields that
refer to other sections (`link`, `info`) as indices in the final table (1 is the first listed
section).
-/

@[expose] public section

namespace VerifiedAsm.Elf

/-! ## Constants -/

/-- Section types (`sh_type`). -/
def shtProgbits : Nat := 1
def shtSymtab : Nat := 2
def shtStrtab : Nat := 3
def shtRela : Nat := 4
def shtNote : Nat := 7
def shtNobits : Nat := 8

/-- Section flags (`sh_flags`). -/
def shfWrite : Nat := 0x1
def shfAlloc : Nat := 0x2
def shfExecinstr : Nat := 0x4
def shfMerge : Nat := 0x10
def shfStrings : Nat := 0x20
def shfInfoLink : Nat := 0x40
def shfTls : Nat := 0x400

/-- Symbol bindings (`ELF64_ST_BIND`). -/
def stbLocal : Nat := 0
def stbGlobal : Nat := 1
def stbWeak : Nat := 2

/-- Symbol types (`ELF64_ST_TYPE`). -/
def sttNotype : Nat := 0
def sttObject : Nat := 1
def sttFunc : Nat := 2
def sttSection : Nat := 3
def sttTls : Nat := 6

/-- Symbol visibilities (`ELF64_ST_VISIBILITY`, the low bits of `st_other`). -/
def stvDefault : Nat := 0
def stvInternal : Nat := 1
def stvHidden : Nat := 2
def stvProtected : Nat := 3

/-- Special section indices. -/
def shnUndef : Nat := 0
def shnAbs : Nat := 0xfff1
def shnCommon : Nat := 0xfff2

/-! ## Sections -/

/-- One section of the object. `data` holds the file contents; a `SHT_NOBITS` section has none,
and its size is `nobitsSize`. -/
structure Section where
  name : String
  type : Nat
  flags : Nat := 0
  addralign : Nat := 1
  entsize : Nat := 0
  link : Nat := 0
  info : Nat := 0
  data : ByteArray := .empty
  nobitsSize : Nat := 0
  deriving Inhabited

/-- The section's size (`sh_size`). -/
def Section.size (s : Section) : Nat := if s.type == shtNobits then s.nobitsSize else s.data.size

/-- A symbol table entry (`Elf64_Sym`). `shndx` is the index of the defining section, or
`shnUndef`, `shnAbs`, `shnCommon`. -/
structure Sym where
  name : String
  bind : Nat := stbLocal
  type : Nat := sttNotype
  visibility : Nat := stvDefault
  shndx : Nat := shnUndef
  value : Nat := 0
  size : Nat := 0
  deriving Inhabited, Repr

/-- A relocation entry with an explicit addend (`Elf64_Rela`): `type` is the machine's relocation
type, `sym` the symbol's index in the symbol table. -/
structure Rela where
  offset : Nat
  sym : Nat
  type : Nat
  addend : Int
  deriving Inhabited, Repr

/-- A string table: the strings in order, each NUL-terminated, after an initial NUL, and the
offset of each. Equal strings share one entry. -/
structure StrTab where
  bytes : ByteArray := ByteArray.empty.push 0
  index : Std.HashMap String Nat := {}

/-- Add `s` (if new); its offset. The empty string is at offset 0. -/
def StrTab.add (t : StrTab) (s : String) : StrTab × Nat :=
  if s.isEmpty then (t, 0) else
  match t.index[s]? with
  | some o => (t, o)
  | none =>
    let o := t.bytes.size
    ({ bytes := t.bytes.pushCStr s, index := t.index.insert s o }, o)

/-- The symbol table and its string table: entry 0 is the null symbol, then `syms`. The
caller lists the local symbols first, and gives the index of the first non-local one
(the symbol table's `sh_info`). -/
def symtabBytes (syms : Array Sym) : ByteArray × ByteArray :=
  let null : ByteArray := ByteArray.empty.pushN 24
  let (out, strs) := syms.foldl (init := (null, ({} : StrTab))) fun (out, strs) s =>
    let (strs, nameOff) := strs.add s.name
    let out := out.pushLe 4 nameOff
    let out := out.push (s.bind * 16 + s.type).toUInt8
    let out := out.push (s.visibility % 4).toUInt8
    let out := out.pushLe 2 s.shndx
    let out := out.pushLe 8 s.value
    (out.pushLe 8 s.size, strs)
  (out, strs.bytes)

/-- The bytes of a `.rela` section. -/
def relaBytes (rs : Array Rela) : ByteArray :=
  rs.foldl (init := .empty) fun out r =>
    ((out.pushLe 8 r.offset).pushLe 8 (r.sym * 2 ^ 32 + r.type)).pushLe 8 r.addend

/-- The 64-byte ELF header of a relocatable object for the machine `machine` (`e_machine`) with
`shnum` section headers at `shoff`, the last of which is the section name table. -/
def header (machine shoff shnum : Nat) : ByteArray :=
  let ident : List UInt8 := [0x7f, 0x45, 0x4c, 0x46,  -- "\x7fELF"
    2,  -- ELFCLASS64
    1,  -- ELFDATA2LSB
    1,  -- EV_CURRENT
    0,  -- ELFOSABI_NONE
    0] -- ABI version
  let b := (ByteArray.empty.pushList ident).pushN 7
  let b := b.pushLe 2 1      -- e_type: ET_REL
  let b := b.pushLe 2 machine -- e_machine
  let b := b.pushLe 4 1      -- e_version
  let b := b.pushLe 8 0      -- e_entry
  let b := b.pushLe 8 0      -- e_phoff
  let b := b.pushLe 8 shoff  -- e_shoff
  let b := b.pushLe 4 0      -- e_flags
  let b := b.pushLe 2 64     -- e_ehsize
  let b := b.pushLe 2 0      -- e_phentsize
  let b := b.pushLe 2 0      -- e_phnum
  let b := b.pushLe 2 64     -- e_shentsize
  let b := b.pushLe 2 shnum  -- e_shnum
  b.pushLe 2 (shnum - 1)     -- e_shstrndx: the last section

/-- The object file for the machine `machine`: the ELF header, each section's contents at an
aligned offset, then the section header table (null section, the given sections, `.shstrtab`). -/
def serialize (machine : Nat) (secs : Array Section) : ByteArray := Id.run do
  -- The section name table holds every name, `.shstrtab` included.
  let (names, offs) := secs.foldl (init := (({} : StrTab), (#[] : Array Nat))) fun (t, offs) s =>
    let (t, o) := t.add s.name
    (t, offs.push o)
  let (names, shstrOff) := names.add ".shstrtab"
  let all := secs.push { name := ".shstrtab", type := shtStrtab, data := names.bytes }
  let offs := offs.push shstrOff
  let mut out := header machine 0 0
  let mut fileOffs : Array Nat := #[]
  for s in all do
    if s.type == shtNobits then
      fileOffs := fileOffs.push out.size
    else
      out := out.padTo s.addralign
      fileOffs := fileOffs.push out.size
      out := out ++ s.data
  out := out.padTo 8
  let shoff := out.size
  -- The null section header.
  out := out.pushN 64
  for h : i in [0:all.size] do
    let s := all[i]
    out := out.pushLe 4 (offs[i]?.getD 0)
    out := out.pushLe 4 s.type
    out := out.pushLe 8 s.flags
    out := out.pushLe 8 0                 -- sh_addr
    out := out.pushLe 8 (fileOffs[i]?.getD 0)
    out := out.pushLe 8 s.size
    out := out.pushLe 4 s.link
    out := out.pushLe 4 s.info
    out := out.pushLe 8 s.addralign
    out := out.pushLe 8 s.entsize
  -- Patch the header with the table's offset and size.
  let hdr := header machine shoff (all.size + 1)
  return hdr ++ out.extract 64 out.size

/-! ## Relocations before symbol numbering -/

/-- What a relocation is against: the section symbol of a section (by name), or a named
symbol. -/
inductive Target where
  | sec (name : String)
  | sym (name : String)
  deriving BEq, Hashable, Repr, Inhabited

/-- A relocation whose symbol is not numbered yet; `type` is the machine's relocation type. -/
structure Reloc where
  offset : Nat
  type : Nat
  target : Target
  addend : Int
  deriving Repr, Inhabited

end VerifiedAsm.Elf
