/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Decode.Decode
import AArch64Asm.Frame.Code
import Kraken.AArch64.Print

/-!
# AArch64 atomics harness: the comparator's instruction facts

`a64-atomics-facts OBJ` (milestone 20, step 20.20a; `tests/aarch64/atomics/compare.sh`) reads the
AArch64 ELF64 relocatable object `OBJ` and prints, for every defined function symbol (`STT_FUNC`),
its line `F NAME SECTION VALUE SIZE CODE` (`CODE` 1 if the section is code: `SHT_PROGBITS` with
`SHF_ALLOC` and `SHF_EXECINSTR`, else 0) and then one line per 4-byte word of its extent, each
decoded by this repository's decoder (`AArch64Asm.Decode.decode`), tab-separated:

    I  OFFSET  TEXT  FLOW  TARGET  REG  BIT  WRITES  STATUS  RELOC

* `OFFSET`: the word's offset in its section; `TEXT`: Kraken's printing of the instruction
  (`Kraken.AArch64.Print.instr`), or `?` for a word the decoder refuses;
* `FLOW`: `b`, `b.CC` (the condition, `al` and `nv` included), `cbz`, `cbnz`, `tbz`, `tbnz`,
  `bl`, `blr`, `br`, `ret`, `reta` (`retaa`, `retab`), `trap` (`brk`, `udf`), `undecoded`, or
  `-` for an instruction that
  falls through; `TARGET`: a direct branch's target, as a section offset;
* `REG` and `BIT`: the register a `cbz`, `cbnz`, `tbz` or `tbnz` tests, or a `ret` returns
  through (its architectural name, `xN`, or `zr`; `x30` for `retaa` and `retab`), and the bit a
  `tbz` or `tbnz` tests;
* `WRITES`: the general-purpose registers the instruction writes, by architectural name (`xN`,
  for a write to `wN` too; `AArch64Asm.Frame.Writes.ofInstr`), and `sp`, comma-separated;
* `STATUS`: a store-exclusive's status register (`xN` or `zr`);
* `RELOC`: `1` if a relocation of any type patches a byte of the word, wherever it starts (the
  linker rewrites it: a branch's target, an immediate, an address; its patch 2, 4 or 8 bytes by
  its type, from `relocTable`), else `0`.

`-` stands for an empty field. The comparator matches each function's shape and derives its
access sequence from these facts alone, not from a disassembler's text. An object that is not an
AArch64 ELF64 little-endian file, or a function whose extent is not whole words inside its
section, or a REL relocation section, is an error (exit 2), and so is a relocation of a type the
AArch64 ELF ABI does not define for a relocatable object (`relocTable`).
-/

open Kraken.AArch64

namespace A64AtomicsFacts

/-- The little-endian number of `n` bytes at `o`. -/
def le (b : ByteArray) (o n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => acc * 256 + (b.get! (o + i)).toNat) 0

/-- The NUL-terminated string at `o`. -/
partial def cstr (b : ByteArray) (o : Nat) (acc : String := "") : String :=
  if o ≥ b.size || b.get! o = 0 then acc else cstr b (o + 1) (acc.push (Char.ofNat (b.get! o).toNat))

structure Section where
  name : String
  type : Nat
  flags : Nat
  offset : Nat
  size : Nat
  link : Nat
  info : Nat
  deriving Inhabited

def reg : XRegOrXzr → String
  | .reg r => Print.xreg .W64 r
  | .XZR => "zr"

def regZr {w : RegWidth} : RegOrZr w → String
  | .low r _ => reg r

def target (addr : Nat) : ConstExpr → String
  | .int64 d => toString (Int.ofNat addr + d.toInt)
  | _ => "-"

/-- A store-exclusive's status register, if the operation is one. -/
def status {w : RegWidth} : Operation w → Option String
  | .STXR s _ _ | .STXRB s _ _ | .STXRH s _ _ | .STLXR s _ _ | .STLXRB s _ _ | .STLXRH s _ _
  | .STXP s _ _ _ | .STLXP s _ _ _ => some (regZr s)
  | _ => none

/-- The control-flow fields: `FLOW TARGET REG BIT`. -/
def flow (addr : Nat) {w : RegWidth} : Operation w → List String
  | .B t => ["b", target addr t, "-", "-"]
  | .B_cond cc t => [s!"b.{Print.cond cc}", target addr t, "-", "-"]
  | .CBZ r t => ["cbz", target addr t, regZr r, "-"]
  | .CBNZ r t => ["cbnz", target addr t, regZr r, "-"]
  | .TBZ r b t => ["tbz", target addr t, regZr r, toString b]
  | .TBNZ r b t => ["tbnz", target addr t, regZr r, toString b]
  | .BL t => ["bl", target addr t, "-", "-"]
  | .BLR _ | .BLR_tlsdesc _ _ => ["blr", "-", "-", "-"]
  | .BR _ => ["br", "-", "-", "-"]
  | .RET r => ["ret", "-", regZr r, "-"]
  | .RETA _ => ["reta", "-", "x30", "-"]
  | .BRK _ | .UDF _ => ["trap", "-", "-", "-"]
  | _ => ["-", "-", "-", "-"]

/-- The relocation types the AArch64 ELF ABI (aaelf64) defines for an ELF64 relocatable object,
as ranges `(first, last, bytes)`, with the bytes each patches from its offset. Every other type
(the ILP32 ones, the dynamic ones from 1024, which only a linked file carries, and the unallocated
numbers) is refused. -/
def relocTable : List (Nat × Nat × Nat) := [
  (0, 0, 0),        -- R_AARCH64_NONE
  (257, 257, 8),    -- ABS64
  (258, 258, 4),    -- ABS32
  (259, 259, 2),    -- ABS16
  (260, 260, 8),    -- PREL64
  (261, 261, 4),    -- PREL32
  (262, 262, 2),    -- PREL16
  (263, 280, 4),    -- MOVW_UABS_G0 ... CONDBR19: instructions
  (282, 293, 4),    -- JUMP26 ... MOVW_PREL_G3: instructions
  (299, 306, 4),    -- LDST128_ABS_LO12_NC ... MOVW_GOTOFF_G3: instructions
  (307, 307, 8),    -- GOTREL64
  (308, 308, 4),    -- GOTREL32
  (309, 313, 4),    -- GOT_LD_PREL19 ... LD64_GOTPAGE_LO15: instructions
  (314, 314, 4),    -- PLT32
  (315, 315, 4),    -- GOTPCREL32
  (512, 573, 4)]    -- the TLS relocations (TLSGD ... TLSLD_LDST128_DTPREL_LO12_NC): instructions

/-- The bytes a relocation of type `t` patches, if `relocTable` has it. -/
def patched (t : Nat) : Option Nat :=
  (relocTable.find? fun (lo, hi, _) => lo ≤ t && t ≤ hi).map (·.2.2)

def orDash (l : List String) : String := if l.isEmpty then "-" else ",".intercalate l

/-- One word's line. -/
def word (addr w : Nat) (reloc : Bool) : String :=
  let r := if reloc then "1" else "0"
  match AArch64Asm.Decode.decodeNat w with
  | none => "\t".intercalate ["I", toString addr, "?", "undecoded", "-", "-", "-", "-", "-", r]
  | some i =>
    let wr := AArch64Asm.Frame.Writes.ofInstr i
    let ws := wr.xregs.map (Print.xreg .W64) ++ (if wr.sp then ["sp"] else [])
    "\t".intercalate (["I", toString addr, Print.instr i] ++ flow addr i.operation ++
      [orDash ws, (status i.operation).getD "-", r])

def fail {α : Type} (msg : String) : IO α := do
  IO.eprintln s!"a64-atomics-facts: [harness] {msg}"
  IO.Process.exit 2  -- [harness] its message

/-- A relocation of a type `relocTable` does not have: refused, the object not compared. -/
def refuseReloc {α : Type} (path : String) (sec t : Nat) : IO α := do
  IO.eprintln s!"a64-atomics-facts: [claim gcc.reloc-type] {path}: a relocation of type {t} (section {sec}), which the AArch64 ELF ABI does not define for an ELF64 relocatable object"
  IO.Process.exit 2  -- [claim gcc.reloc-type]

def facts (path : String) : IO Unit := do
  let b ← IO.FS.readBinFile path
  unless b.size ≥ 64 && le b 0 4 = 0x464C457F && b.get! 4 = 2 && b.get! 5 = 1 && le b 0x12 2 = 183 do
    fail s!"{path}: not an AArch64 ELF64 little-endian object"
  let shoff := le b 0x28 8
  let shnum := le b 0x3C 2
  let shstr := le b 0x3E 2
  unless shoff + 64 * shnum ≤ b.size && shstr < shnum do fail s!"{path}: bad section headers"
  let raw := (List.range shnum).map fun i =>
    let o := shoff + 64 * i
    (le b o 4, Section.mk "" (le b (o + 4) 4) (le b (o + 8) 8) (le b (o + 24) 8) (le b (o + 32) 8) (le b (o + 40) 4) (le b (o + 44) 4))
  let strOff := (raw[shstr]!).2.offset
  let secs := raw.toArray.map fun (n, s) => { s with name := cstr b (strOff + n) }
  for s in secs do
    unless s.type = 8 || s.offset + s.size ≤ b.size do fail s!"{path}: section {s.name} past the end"
  -- Every byte a relocation (RELA sections) patches, as (section, offset).
  let mut relocs : Std.HashSet (Nat × Nat) := {}
  for s in secs do
    if s.type = 9 then fail s!"{path}: a REL section ({s.name}): AArch64 objects use RELA"
    if s.type = 4 then
      for k in [0:s.size / 24] do
        let o := le b (s.offset + 24 * k) 8
        let t := le b (s.offset + 24 * k + 8) 4
        match patched t with
        | none => refuseReloc path s.info t
        | some n => for i in [0:n] do relocs := relocs.insert (s.info, o + i)
  for s in secs do
    if s.type = 2 then
      let strtab := secs[s.link]!
      for k in [0:s.size / 24] do
        let o := s.offset + 24 * k
        let shndx := le b (o + 6) 2
        if (b.get! (o + 4)).toNat % 16 = 2 && shndx ≠ 0 && shndx < 0xff00 then
          let name := cstr b (strtab.offset + le b o 4)
          let lo := le b (o + 8) 8
          let size := le b (o + 16) 8
          let sec := secs[shndx]!
          unless lo % 4 = 0 && size % 4 = 0 && lo + size ≤ sec.size do
            fail s!"{path}: function {name} is not whole words inside {sec.name}"
          let code := if sec.type = 1 && sec.flags &&& 6 = 6 then "1" else "0"
          IO.println s!"F\t{name}\t{sec.name}\t{lo}\t{size}\t{code}"
          for j in [0:size / 4] do
            let a := lo + 4 * j
            IO.println (word a (le b (sec.offset + a) 4) ((List.range 4).any fun i => relocs.contains (shndx, a + i)))

end A64AtomicsFacts

def main (args : List String) : IO UInt32 := do
  if args.length != 1 then
    IO.eprintln "a64-atomics-facts: [harness] usage: a64-atomics-facts OBJ"
    return 2
  A64AtomicsFacts.facts args[0]!
  return 0
