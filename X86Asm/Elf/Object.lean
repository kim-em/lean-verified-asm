/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Link.Relocs
import X86Asm.Elf.Dwarf

/-!
# Direct ELF object output

`Program.encodeObject : Program → ObjOptions → Except String ByteArray` writes an x86-64
ELF relocatable object directly, the object GNU `as` makes from `Program.print`'s source. Like
`Program.print` it does not check the program; it is meant for programs `check` accepts
(`X86Asm.encodeObject` takes a `CheckedProgram`). `docs/ASM.md`, "Direct ELF output",
describes the output and how it compares with `as`'s.

**Sections.** The entries of a section name are concatenated in program order into one ELF
section. `.text`, `.data` and `.bss` always exist and come first (as in `as`'s output); the other
sections follow in order of first appearance, each followed by its `.rela` section when it has
relocations, then `.note.GNU-stack` (always), the `.note.gnu.property` note under `cet` (IBT, and
SHSTK under `shstk`), the line information sections, `.eh_frame`, `.symtab` and `.strtab`. A
section's alignment is the largest of its alignment items (at least 1).

**Layout and branch sizes.** Instructions are encoded by `Encode.encode` (`encodeAs`: with the
`67` prefix `as` emits for `addr32` on an instruction without a memory operand). A `jmp` to `label + k`
or a `jcc` whose label is defined in the same ELF section, and is not a weak symbol, is
*relaxable*: it takes the short form (`rel8`) when its displacement fits, the near form
otherwise. The sizes are a fixed point: every relaxable branch starts short, and each round walks
the branches in order and makes near a short branch whose displacement does not fit at the
current layout, which includes the branches made near earlier in the round. A later target is
estimated at its previous address plus the growth so far, carried through each alignment item
in between (absorbed by its padding, or moving the target to the next boundary:
`shiftThrough`), as observed from `as`. Rounds repeat until none changes (at most one round per
relaxable branch, plus one). Other branches to labels are near;
a `jmp` to a constant displacement `k` is short exactly when `-128 ≤ k < 128` (the printer's
choice), `call` near and `jrcxz` short. Alignment pads with the printer's no-op fill in code
sections (`codePad`) and with zeros elsewhere; an alignment with the assembler's fill
(`AlignFill.assembler`) pads code with GNU `as` 2.46's own fill (`asCodeFill`, which depends on
whether data or an instruction came last in the section) and has the same size.

**Layout-sensitive references are refused.** In rare layouts the fixed point differs from
`as`'s (both valid: every displacement fits). Labels name the same items either way, but a
value that depends on the bytes between two places can differ. For every reference except a
plain label (addend 0) and a modified one, `encodeObject` checks each span its value depends
on (`refSpans`): `label .. label + k` for `label + k`; `end .. end + k` for a constant offset
`k` from an instruction (a `jmp` to a displacement, `k(%rip)`, with `k` the displacement the
encoder writes, `loweredMem`: narrowed to signed 32 bits at a 32-bit address size and in a
`lea` into a 16- or 32-bit register); both `label .. label + k` and
`. - k .. .` for a PC-relative `label + k - .`, and also `label .. .` when `label` is in the
word's section (the value is then a number, whatever `k`); and `a .. b` for a label difference
in a data word. A span is stable when, closed at both ends, it meets no relaxable branch and no
alignment item other than `Item.align 0 _` (either fill) after the section's first relaxable branch, even an
empty one at either end (`unstableItems`, `stableSpan`). Instructions `as` encodes with another
length than the encoder are refused outright (`asLengthDiffers`: the encoder's displacement
field against a model of `as`'s, checked against `as` by `tests/elf/dispsweep.sh`). A program
with an unstable span is refused, naming the `as` path.

One form is exempt: the relative jump-table entries `Jump.table` writes (`jumpTableEntries`).
These are `.long c + 4i - .` at `t + 4i`, in a run of entries directly after the label `t`
(comments may come between them), in
a section without relaxable branches. Each one is read as the difference `c - t`, which is
checked like any label difference when `c` and `t` share a section. Otherwise it is a plain
reference to `c`. This rests on an assumption: **code addresses are abstract labels, never
observed as numbers**, the precondition of the peephole pass's observation relation (PLAN.md,
"Peephole optimisation"). The entry's value may differ from `as`'s when code between the case
labels changes size. It still names the same case label, as long as the consumer only adds
`t` back and branches there, as `Jump.table`'s dispatch does.

**Fields resolved here.** As `as` does (observed as a black box), a PC-relative field without a
modifier whose label is defined in the same ELF section is filled in, without a relocation, when
it is a data word (any binding), or an instruction's field and the label is not a weak symbol and
either not a global symbol or the target of a relaxable branch. Its value must fit the field. A
label difference `a - b` in a data word is filled in likewise. Every other field gets a
relocation.

**Relocations.** The kind is the encoder's fixup kind (`Fixup.kind`, the relaxable GOT kinds
included) or the data word's (`X86.wordFixup`), except that a direct `call`/`jmp`/`jcc` with
`R_X86_64_PC32` against a global, weak or undefined symbol itself (no offset) gets
`R_X86_64_PLT32`, as `as` gives it; a branch to `sym + k`, `k ≠ 0`, keeps `R_X86_64_PC32`.
The symbol is the target's own for a global, weak, undefined or common symbol, for a modified
reference (`@GOTPCREL`, TLS), and for a reference into a mergeable section that is PC-relative or
has a non-zero addend (a `.L` label then becomes a local symbol, since the linker cannot find a
merged entry from a section offset); otherwise the reference is against the section symbol, with
the label's offset added to the addend.

**Symbols.** Section symbols for the sections relocations refer to; the program's local symbols,
then the kept `.L` labels; then the global and weak symbols in symbol-table order, names
referenced but not in the table (as undefined globals), and `_GLOBAL_OFFSET_TABLE_` (undefined)
when the program uses a modifier other than `@PLT`, as `as` adds it. An undefined weak symbol
nothing refers to is left out, as `as` does. A local common symbol is allocated at the end of
`.bss`, in symbol-table order, at its alignment.

**Line information and CFI.** A `.loc` gives a row at the address of the next instruction in
program order, in that instruction's section; `.loc`s with no instruction after them give none,
and a `.loc` at line 0 gives none (as in `as`).
Each section with rows has one sequence, in the order of the sections' first rows (as in `as`'s
output), which also orders the compilation unit's address ranges.
`X86Asm.Elf.Dwarf` writes the line table, the compilation unit and `.eh_frame`.
-/
open VerifiedAsm

open VerifiedAsm VerifiedAsm.Elf
namespace X86Asm.Elf

open Encode

/-- Options of the object writer: the CET note (as in `PrintOptions`), and the compilation
directory recorded in the line information (`DW_AT_comp_dir`; `as` records its working
directory). -/
structure ObjOptions where
  cet : Bool := false
  shstk : Bool := false
  compDir : Option String := none
  /-- Keep every label as a local symbol, as `as -L` does (`.L` labels included). -/
  keepLocals : Bool := false
  deriving Repr, Inhabited

/-- The ELF relocation type number of a relocation kind. -/
def _root_.X86Asm.Encode.RelocKind.elfType : RelocKind → Nat
  | .abs8 => r8 | .abs16 => r16 | .abs32 => r32 | .abs32s => r32s | .abs64 => rX86_64
  | .pc8 => rPc8 | .pc16 => rPc16 | .pc32 => rPc32 | .pc64 => rPc64 | .gotpcrel => rGotpcrel
  | .gotpcrelx => rGotpcrelx | .rexGotpcrelx => rRexGotpcrelx | .plt32 => rPlt32
  | .gottpoff => rGottpoff | .tlsgd => rTlsgd | .tlsld => rTlsld | .tpoff32 => rTpoff32
  | .tpoff64 => rTpoff64 | .dtpoff32 => rDtpoff32 | .dtpoff64 => rDtpoff64

/-- Code alignment padding from offset `off` to `2 ^ k`: the fill of `X86.codeAlign` (`90`, then
`66 90`, then repeated `0f 1f 40 00`). -/
def codePad (off k : Nat) : List UInt8 :=
  let b1 := k ≥ 1 && off % 2 == 1
  let o := if b1 then off + 1 else off
  let b2 := k ≥ 2 && o % 4 == 2
  let o := if b2 then o + 2 else o
  let n := if k ≥ 3 then (2 ^ k - o % 2 ^ k) % 2 ^ k / 4 else 0
  -- Built in time linear in the padding.
  (if b1 then [0x90] else []) ++ (if b2 then [0x66, 0x90] else []) ++
    (List.replicate n [0x0f, 0x1f, 0x40, 0x00]).flatten

/-- The `n`-byte no-op GNU `as` 2.46 pads code with, for `1 ≤ n ≤ 11`: the SDM's multi-byte
`nop` forms (`90`, `66 90`, `0f 1f 00`, … `66 0f 1f 84 00 00 00 00 00`), then `66 2e 0f 1f 84
00 00 00 00 00` and `66 66 2e 0f 1f 84 00 00 00 00 00` (operand-size and `%cs` prefixes on the
8-byte form); empty otherwise. -/
def asNop : Nat → List UInt8
  | 1 => [0x90]
  | 2 => [0x66, 0x90]
  | 3 => [0x0f, 0x1f, 0x00]
  | 4 => [0x0f, 0x1f, 0x40, 0x00]
  | 5 => [0x0f, 0x1f, 0x44, 0x00, 0x00]
  | 6 => [0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00]
  | 7 => [0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00]
  | 8 => [0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | 9 => [0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | 10 => [0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | 11 => [0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | _ => []

/-- `n` bytes of no-ops as GNU `as` 2.46 writes them: the `n % 11`-byte no-op first, then
`n / 11` 11-byte ones. -/
def asNops (n : Nat) : List UInt8 :=
  asNop (n % 11) ++ (List.replicate (n / 11) (asNop 11)).flatten

/-- The fill GNU `as` 2.46 chooses for `n` bytes of `.p2align` padding (no fill given) in a code
section, observed as a black box (`tests/elf/asfill.sh` checks it against `as`: every padding at
alignments `2 ^ 1` to `2 ^ 9`, so every length up to 511, and 16 sampled paddings at each of
`2 ^ 10` to `2 ^ 16`, each after an instruction and after data). When the last
directive before it in the section that emitted anything was data (`.byte`, `.ascii`, `.zero`,
`.long`, …), not an instruction, the fill starts with a one-byte `nop` (`90`); labels, `.loc`,
CFI, comments and alignments do not count. The rest, `m` bytes, is `asNops m` when `m ≤ 87`, else a
`jmp` over the rest followed by its no-ops: `eb` with an 8-bit displacement when it fits (`m ≤
129`), otherwise `e9` with a 32-bit one. -/
def asCodeFill (n : Nat) (afterData : Bool) : List UInt8 :=
  let (pre, m) := if afterData && n > 0 then ([0x90], n - 1) else ([], n)
  pre ++ if m ≤ 87 then asNops m
    else if m ≤ 129 then [0xeb, UInt8.ofNat (m - 2)] ++ asNops (m - 2)
    else [0xe9] ++ Encode.leBytes 4 (m - 5) ++ asNops (m - 5)

/-- The padding of `.p2align k` at offset `off`. -/
def padding (off k : Nat) : Nat := (2 ^ k - off % 2 ^ k) % 2 ^ k

/-- An instruction's encoding as `as` assembles its printed form. The printer writes `addr32`
before an instruction at a 32-bit address size whose text does not show it (no memory operand),
and `as` then emits the `67` prefix, which has no effect there; the encoder drops it
(`Encode.normAddr`), so it is put back here: after a `notrack` (`3E`) prefix, else first. -/
def encodeAs (i : Instr) (bs : BranchSize) : Except EncodeError Fragment := do
  let f ← encode i bs
  let aw := match i with | .regular aw .. | .avx aw .. => aw
  let n ← lower i
  if aw == .W32 && n.addr == .W64 then
    let (pre, rest) := if f.bytes.head? == some 0x3e then ([0x3e], f.bytes.drop 1) else ([], f.bytes)
    return { bytes := pre ++ [0x67] ++ rest,
             fixups := f.fixups.map fun x => { x with offset := x.offset + 1 } }
  return f

/-- The writer's message for an instruction the encoder cannot encode (`as` can: the checker
accepts some forms the encoder does not have, such as label differences in immediates,
`btq $.Lb-.La`): refused, naming the `as` path. -/
def cannotEncode (i : Instr) (e : EncodeError) : String :=
  s!"cannot encode {Kraken.X64.ATT.instr i}: {e}; the object writer cannot write this \
    instruction, use the `as` path (`print`, `--emit=asm`) for this program"

/-- The address size of an instruction. -/
def addrSize : Instr → Width
  | .regular aw .. | .avx aw .. => aw

/-- The memory operand of an instruction as the encoder lowers it (`Encode.lower`), if it has
one (an instruction has at most one), with the constant displacement as written, before the
encoder narrows it (`Encode.lowerMem`). -/
def loweredMem (i : Instr) : Option (NormInstr Value × Mem Value × Option Int) :=
  match Encode.lower i with
  | .error _ => none
  | .ok n =>
    let written := (X86.instrConsts i).findSome? fun (ctx, c) =>
      if ctx == .disp || ctx == .rip || ctx == .absMem then
        match Encode.cexpr c with | .ok (.const v) => some v | _ => none
      else none
    n.args.findSome? fun | .mem m => some (n, m, written) | _ => none

/-- The width of the displacement field GNU `as` writes for a ModRM memory operand with base
`base` and constant displacement `v` as written (observed as a black box, and checked against
`as` by the displacement sweep in `tests/elf/dispsweep.sh`): 32 bits without a base register or
with `%rip`; otherwise from the value, where a spelling in `[2^31, 2^32)` stands for its signed
32-bit counterpart (`4294967295(%eax)` is `-1(%eax)`, `disp8`) but one below `-2^31` does not
(`-4294967295(%eax)` keeps `disp32`): none for 0 (an 8-bit 0 for `%rbp`/`%r13`), 8 bits in
`[-128, 127]`, else 32. -/
def asDispWidth (base : Option RegOrRip) (v : Option Int) : Nat :=
  match base, v with
  | some (.reg b), some v =>
    let v := if 2 ^ 31 ≤ v ∧ v < 2 ^ 32 then v - 2 ^ 32 else v
    if v == 0 then (if b.num % 8 == 5 then 1 else 0)
    else if -128 ≤ v ∧ v ≤ 127 then 1 else 4
  | _, _ => 4

/-- The width of the displacement field the encoder writes for a lowered memory operand
(`Encode.encodeMemBody`). -/
def encDispWidth (m : Mem Value) : Option Nat :=
  match Encode.encodeMemBody false m with
  | .ok r => some r.disp.size
  | .error _ => none

/-- Why GNU `as` encodes an instruction with another length than the encoder, if it does
(docs/ENCODING.md, "Canonical choices and alternatives"; the near `jcc` to a local label `as`
relaxes is a relaxable branch here):
* `xchg` of `%ax` or `%rax` with itself: `as` writes `66 90` and `90`, the encoder
  `66 87 c0` and `48 87 c0`;
* a `mov` between the accumulator and an absolute address (no base, no index) at a 32-bit
  address size: `as` writes the `moffs32` form (`67 A0`–`A3`), the encoder a ModRM operand;
* a displacement field whose width differs: the encoder's (`encDispWidth`, of the operand it
  lowers, whose constant displacement it narrows to signed 32 bits at a 32-bit address size or
  in a `lea` into a 16- or 32-bit register) against `as`'s (`asDispWidth`, of the value as
  written): `-4294967295(%eax)` and `lea -4294967295(%rax), %ecx` are `1(...)`, a `disp8` for
  the encoder and a `disp32` for `as`.
The writer refuses these instructions (`shape`), naming the `as` path. -/
def asLengthDiffers (i : Instr) : Option String :=
  let selfXchg := match i with
    | .regular _ w (.xchg (.reg (.low .rax _)) (.low .rax _)) _ => w == Width.W16 || w == Width.W64
    | _ => false
  if selfXchg then some "GNU `as` encodes `xchg` of the accumulator with itself as a `nop`" else
  match loweredMem i with
  | none => none
  | some (n, m, v) =>
    let acc := n.args.any fun | .reg r => isAcc r | _ => false
    if n.addr == .W32 && n.mnem == .mov && m.base.isNone && m.index.isNone && acc then
      some "GNU `as` encodes a `mov` between the accumulator and an absolute address at a \
        32-bit address size with a `moffs32` operand"
    else match encDispWidth m with
      | some w =>
        let asw := asDispWidth m.base v
        if w != asw then
          some s!"GNU `as` writes a {asw}-byte displacement field (from the value as written), \
            the encoder a {w}-byte one"
        else none
      | none => none

/-- How an item is laid out. -/
inductive Shape where
  /-- Fixed size `n`. -/
  | fixed (n : Nat)
  /-- A relaxable branch: its short and near encodings and its target in the same section. -/
  | relax (short near : Fragment) (target : Kraken.Label) (addend : Int)
  /-- `.p2align k`. -/
  | align (k : Nat)
  deriving Inhabited

/-- The target of a branch the layout may relax (see the module documentation), before the
same-section condition: a `jcc`'s label, or a `jmp`'s `label + k` without a modifier. -/
def relaxCandidate : Instr → Option (Kraken.Label × Int)
  | .regular _ _ (.jcc _ l) _ => some (l, 0)
  | .regular _ _ (.jmp (.rel (.sub t .after_current_instruction)) _) _ => X86.labelAddend t
  | _ => none

/-- A direct `call`/`jmp`/`jcc` (whose `R_X86_64_PC32` becomes `R_X86_64_PLT32` against a
global, weak or undefined symbol). -/
def isDirectBranch : Instr → Bool
  | .regular _ _ (.jcc ..) _ | .regular _ _ (.jmp (.rel _) _) _
  | .regular _ _ (.call (.rel _) _) _ => true
  | _ => false

/-- The branch size of a non-relaxable instruction: a `jmp` to a constant displacement `k` is
short when `-128 ≤ k < 128`, as the printer writes it; everything else near. -/
def fixedBranchSize : Instr → BranchSize
  | .regular _ _ (.jmp (.rel (.int64 k)) _) _ =>
    if -128 ≤ k.toInt ∧ k.toInt < 128 then .short else .near
  | _ => .near

/-- An ELF section of the program: its name and kind, and its items (the entries' items
concatenated). -/
structure PSec where
  name : SectionName
  items : Array Item := #[]
  deriving Inhabited

/-- A relocation before its target is chosen: its section, offset, fixup (offset 0 relative to
the given offset), and whether it is a direct branch's. -/
structure Pending where
  sec : Nat
  offset : Nat
  fixup : Fixup
  branch : Bool
  deriving Inhabited

/-- The assembler's state over the program. -/
structure Asm where
  secs : Array PSec
  /-- For each program section entry: its ELF section and the index of its first item there. -/
  entries : Array (Nat × Nat)
  /-- Each label's section and item index. -/
  labels : Std.HashMap Kraken.Label (Nat × Nat)
  symbols : Std.HashMap Kraken.Label Symbol

namespace Asm

/-- The sections of `p`, entries concatenated: `.text`, `.data`, `.bss`, then the others in order
of first appearance. -/
def ofProgram (p : Program) : Asm := Id.run do
  let mut secs : Array PSec := #[{ name := .text }, { name := .data }, { name := .bss }]
  let mut entries : Array (Nat × Nat) := #[]
  let mut labels : Std.HashMap Kraken.Label (Nat × Nat) := {}
  let mut byName : Std.HashMap String Nat := {(".text", 0), (".data", 1), (".bss", 2)}
  for s in p.sections do
    let idx := byName[s.name.name]?.getD secs.size
    if idx == secs.size then
      secs := secs.push { name := s.name }
      byName := byName.insert s.name.name idx
    let start := secs[idx]!.items.size
    entries := entries.push (idx, start)
    for (it, k) in s.items.zipIdx do
      if let .kraken (.label l) := it then
        if !labels.contains l then labels := labels.insert l (idx, start + k)
    secs := secs.modify idx fun ps => { ps with items := ps.items ++ s.items.toArray }
  let symbols := p.symbols.foldl (init := {}) fun m s => m.insert s.name s
  return { secs, entries, labels, symbols }

def isGlobal (a : Asm) (l : Kraken.Label) : Bool :=
  a.symbols[l]?.any (·.binding != .local)

def isWeak (a : Asm) (l : Kraken.Label) : Bool :=
  a.symbols[l]?.any (·.binding == .weak)

/-- The section of a label defined here. -/
def secOf (a : Asm) (l : Kraken.Label) : Option Nat := a.labels[l]?.map (·.1)

/-- The shape of item `k` of section `si`. -/
def shape (a : Asm) (si : Nat) (it : Item) : Except String Shape := do
  match it with
  | .kraken (.instr i) =>
    if let some why := asLengthDiffers i then
      throw s!"{Kraken.X64.ATT.instr i}: {why}, so the object would differ from `as`'s; use \
        the `as` path (`print`, `--emit=asm`) for this program"
    let relax := match relaxCandidate i with
      | some (l, k) => if a.secOf l == some si && !a.isWeak l then some (l, k) else none
      | none => none
    match relax with
    | some (l, k) =>
      match encodeAs i .short, encodeAs i .near with
      | .ok s, .ok n => return .relax s n l k
      | .error _, .ok n => return .fixed n.size
      | _, .error e => throw (cannotEncode i e)
    | none =>
      match encodeAs i (fixedBranchSize i) with
      | .ok f => return .fixed f.size
      | .error e => throw (cannotEncode i e)
  | .kraken (.label _) | .loc .. | .cfi _ | .comment _ => return .fixed 0
  | .kraken (.byteArray b) => return .fixed b.size
  | .kraken (.word n _) => return .fixed n
  | .zero n => return .fixed n
  | .align k _ => return .align k

/-- The item offsets of a section (one more than items: the last is the section's size), with
the relaxable branches in `near` taking the near form. -/
def offsets (shapes : Array Shape) (near : Array Bool) : Array Nat := Id.run do
  let mut out := Array.mkEmpty (shapes.size + 1)
  let mut o := 0
  for h : k in [0:shapes.size] do
    out := out.push o
    o := o + match shapes[k] with
      | .fixed n => n
      | .relax s n .. => if near[k]! then n.size else s.size
      | .align k => padding o k
  return out.push o

/-- The growth `g` of the layout at a branch carried to a later item `t`, through the alignment
items between them (positions `aligns[p]`, `aligns[p+1]`, ... below `t`), on the previous
layout `old`: an alignment item that started at `old[j]` now starts at `old[j] + g` and ends at
the next multiple of its alignment, so the items after it move by that end minus their
previous start. -/
def shiftThrough (sh : Array Shape) (old aligns : Array Nat) (p t g : Nat) : Nat := Id.run do
  let mut g := g
  for q in [p:aligns.size] do
    let j := aligns[q]!
    if g == 0 || j ≥ t then break
    if let .align kk := sh[j]! then
      let s := old[j]! + g
      g := s + padding s kk - old[j + 1]!
  return g

/-- Lay out every section: the shapes, the branch forms (`true`: near) and the offsets, at the
fixed point described in the module documentation. -/
def layout (a : Asm) : Except String (Array (Array Shape × Array Bool × Array Nat)) := do
  let shapes ← a.secs.mapIdxM fun si s => s.items.mapM (a.shape si)
  let mut near := shapes.map fun sh => sh.map fun _ => false
  let relaxable := shapes.foldl (fun n sh => n + (sh.filter (· matches .relax ..)).size) 0
  let mut offs := shapes.zipWith (fun sh nr => offsets sh nr) near
  -- Per section: the positions of its alignment items, and for each item position the index in
  -- that list of the first alignment item at or after it.
  let alignsOf : Array (Array Nat) := shapes.map fun sh =>
    (List.range sh.size).filter (fun j => sh[j]! matches .align _) |>.toArray
  let firstAlignOf : Array (Array Nat) := (shapes.zip alignsOf).map fun (sh, al) => Id.run do
    let mut out := Array.replicate (sh.size + 1) al.size
    let mut p := al.size
    for j' in [0:sh.size] do
      let j := sh.size - 1 - j'
      if sh[j]! matches .align _ then p := p - 1
      out := out.set! j p
    return out
  for _ in [0:relaxable + 1] do
    let mut changed := false
    for si in [0:shapes.size] do
      let sh := shapes[si]!
      let aligns := alignsOf[si]!
      let firstAlign := firstAlignOf[si]!
      let old := offs[si]!
      let mut nr := near[si]!
      let mut os : Array Nat := Array.mkEmpty (sh.size + 1)
      let mut o := 0
      for k in [0:sh.size] do
        os := os.push o
        match sh[k]! with
        | .relax s n l add =>
          if !nr[k]! then
            let t := (a.labels[l]?.map (·.2)).getD 0
            -- A later target is estimated at its previous address plus the growth so far,
            -- carried through each alignment item in between: from its previous start moved by
            -- the growth, the padding ends at the next boundary, which may absorb the growth
            -- or move the rest further (`shiftThrough`).
            let tgt : Int := if t ≤ k then os[t]! else
              old[t]! + shiftThrough sh old aligns firstAlign[k + 1]! t (o - old[k]!)
            let d : Int := tgt + add - (o + s.size)
            if d < -128 ∨ d > 127 then
              nr := nr.set! k true
              changed := true
          o := o + if nr[k]! then n.size else s.size
        | .fixed n => o := o + n
        | .align kk => o := o + padding o kk
      offs := offs.set! si (os.push o)
      near := near.set! si nr
    if !changed then break
  offs := shapes.zipWith (fun sh nr => offsets sh nr) near
  return (shapes.zip (near.zip offs)).map fun (s, n, o) => (s, n, o)

end Asm

/-- The result of assembling the program sections. -/
structure Assembled where
  /-- Per section: contents (empty for `@nobits`), size, alignment. -/
  data : Array ByteArray
  sizes : Array Nat
  aligns : Array Nat
  pending : Array Pending
  /-- Each label's section and offset. -/
  labelOff : Std.HashMap Kraken.Label (Nat × Nat)
  rows : Array (Nat × Row)
  fdes : Array Fde
  deriving Inhabited

/-- Whether `v` fits a field of kind `k` (as the linker would check it). -/
def fitsKind (k : RelocKind) (v : Int) : Bool :=
  match k.range with
  | some (lo, hi) => lo ≤ v && v ≤ hi
  | none => true

/-- A place a constant refers to: a label, or a position in the item's own section. -/
inductive Place where
  | label (l : Kraken.Label)
  | here (pos : Int)
  deriving Inhabited

/-- A span of bytes a value depends on: from a place to that place plus `d`, between two
labels, or none that can be checked (always refused). -/
inductive Span where
  | delta (p : Place) (d : Int)
  | between (a b : Kraken.Label)
  /-- From a label to the item's own start, when the label is in the item's section. -/
  | hereTo (l : Kraken.Label)
  | never
  deriving Inhabited

/-- The spans an item's value depends on (see the module documentation), for an item starting
at `start` and ending at `stop` (`relax`: a relaxable branch). Every reference except a plain
label (addend 0) has some: `label + k` has `label .. label + k`; a constant offset `k` from an
instruction (a `jmp` to a displacement, `k(%rip)`) has `end .. end + k`; a PC-relative
`label + k - anchor` (`k ≠ 0`) has both `label .. label + k` and `anchor - k .. anchor`; a label
difference `a - b` in a data word has `a .. b`. Modified references (GOT, PLT, TLS) have none. -/
def refSpans : Item → Nat → Nat → Bool → List Span
  | .kraken (.instr i), start, stop, relax =>
    let size : Int := (stop : Int) - start
    (X86.instrConsts i).flatMap fun (ctx, c) =>
      let L := Encode.lin c
      if L.syms.any (·.1.2.isSome) then [] else
      -- The processor adds the instruction's end to a branch target or `(%rip)` displacement.
      let a := L.after + if ctx == .branch || ctx == .rip then 1 else 0
      let b := L.before
      -- An anchor of a relaxable branch moves with its size: refused.
      if relax && a != 0 then [.never] else
      match L.syms.filter (·.2 != 0) with
      | [((l, _), 1)] =>
        if L.k == 0 then []
        else if a + b == 0 then [.delta (.label l) (L.k + a * size)]
        else if a + b == -1 then
          [.delta (.label l) L.k, .delta (.here (start - a * size)) (-L.k)]
        else []
      | [] =>
        -- The span of a constant displacement is the one the encoder writes: it narrows the
        -- constant to signed 32 bits at a 32-bit address size and in a `lea` into a 16- or 32-bit
        -- register (`4294967287(%eip)` is `-9(%eip)`).
        let k := match ctx, loweredMem i with
          | .disp, some (_, { disp := .const v, .. }, _)
          | .rip, some (_, { disp := .const v, .. }, _)
          | .absMem, some (_, { disp := .const v, .. }, _) => v
          | _, _ => L.k
        if a + b == 1 && k + a * size != 0 then [.delta (.here start) (k + a * size)] else []
      | _ => []
  | .kraken (.word n e), start, _, _ =>
    match X86.wordShape n e with
    | some (.abs l k) => if k == 0 then [] else [.delta (.label l) k]
    | some (.pcRel l k) =>
      -- In the word's own section the value is a number, `l + k - .`: the span from `l` to the
      -- word (`hereTo`), whatever `k`; elsewhere `k = 0` is a plain reference.
      [.hereTo l] ++ if k == 0 then [] else [.delta (.label l) k, .delta (.here start) (-k)]
    | some (.diff x y) => [.between x y]
    | _ => []
  | _, _, _, _ => []

/-- Per section: the items whose start or size may differ from `as`'s layout, as
`(start, end, alignment?)` in this layout, in order: the relaxable branches, and every
alignment item after the first of them except `Item.align 0 _` (either fill), which never adds bytes. Every item before a section's first relaxable branch
is where `as` puts it, and so are the bytes between two places with none of these items in
between. -/
def unstableItems (sh : Array Shape) (offs : Array Nat) : Array (Nat × Nat × Bool) := Id.run do
  let mut out := #[]
  let mut seen := false
  for k in [0:sh.size] do
    match sh[k]! with
    | .relax .. =>
      seen := true
      out := out.push (offs[k]!, offs[k + 1]!, false)
    | .align kk => if seen && kk ≥ 1 then out := out.push (offs[k]!, offs[k + 1]!, true)
    | .fixed _ => pure ()
  return out

/-- Whether the closed span from `x` to `y` (either order) meets no item of `u` (an
`unstableItems` list): no relaxable branch overlaps it, and no alignment item overlaps it or
starts at either end, even one that adds no bytes. -/
def stableSpan (u : Array (Nat × Nat × Bool)) (x y : Int) : Bool := Id.run do
  let lo := min x y
  let hi := max x y
  -- The first item ending at or after `lo` (ends are increasing).
  let mut l := 0
  let mut r := u.size
  for _ in [0:64] do
    if l ≥ r then break
    let m := (l + r) / 2
    if (u[m]!.2.1 : Int) < lo then l := m + 1 else r := m
  -- Before the first item at or after `lo`, only items ending at `lo` can miss the span.
  for q in [l:u.size] do
    let (s, e, al) := u[q]!
    if (s : Int) > hi then break
    let meets := if al then (s : Int) ≥ lo || (e : Int) > lo
      else (s : Int) < hi && (e : Int) > lo
    if meets then return false
    if (s : Int) ≥ lo then break
  return true

/-- The relative jump-table entries of a section, as `Jump.table` writes them: after a label
`t`, the run of data words `.long c + 4i - .` (entry `i` at `t + 4i`, so its value is `c - t`),
in a section without relaxable branches. Each maps its item index to `(c, t)`. The run starts
right after the label and ends at the first item that is neither such an entry nor a comment
(which adds no bytes). -/
def jumpTableEntries (items : Array Item) (sh : Array Shape) :
    Std.HashMap Nat (Kraken.Label × Kraken.Label) := Id.run do
  let mut out := {}
  if sh.any (· matches .relax ..) then return out
  let mut table : Option (Kraken.Label × Nat) := none
  for (it, j) in items.zipIdx do
    let entry : Option Kraken.Label := match it, table with
      | .kraken (.word 4 e), some (_, i) => match X86.wordShape 4 e with
        | some (.pcRel c k) => if k == 4 * (i : Int) then some c else none
        | _ => none
      | _, _ => none
    match entry, table with
    | some c, some (t, i) =>
      out := out.insert j (c, t)
      table := some (t, i + 1)
    | _, _ =>
      table := match it with
        | .kraken (.label t) => some (t, 0)
        -- A comment adds no bytes: the run goes on after it.
        | .comment _ => table
        | _ => none
  return out

/-- Assemble the program sections (see the module documentation). -/
def assemble (a : Asm) (p : Program) : Except String Assembled := do
  let lay ← a.layout
  let labelOff : Std.HashMap Kraken.Label (Nat × Nat) :=
    a.labels.fold (init := {}) fun m l (si, k) => m.insert l (si, lay[si]!.2.2[k]!)
  let off (l : Kraken.Label) : Option (Nat × Nat) := labelOff[l]?
  -- Refuse the references whose meaning depends on branch sizes (see the module documentation).
  let unstable := lay.map fun (sh, _, offs) => unstableItems sh offs
  for si in [0:a.secs.size] do
    let (sh, _, offs) := lay[si]!
    let tables := jumpTableEntries a.secs[si]!.items sh
    for (it, k) in a.secs[si]!.items.zipIdx do
      -- A jump-table entry is `c - t`: a label difference (or a plain reference to another
      -- section's `c`).
      let spans := match tables[k]? with
        | some (c, t) =>
          if (off c).map (fun (x : Nat × Nat) => x.1) == (off t).map (fun (x : Nat × Nat) => x.1)
          then [Span.between c t] else []
        | none => refSpans it offs[k]! offs[k + 1]! (sh[k]! matches .relax ..)
      for sp in spans do
        let placeAt (p : Place) : Option (Nat × Int) := match p with
          | .here pos => some (si, pos)
          | .label l => (off l).map fun (ts, to) => (ts, (to : Int))
        let ok := match sp with
          | .never => false
          | .delta p d => match placeAt p with
            | some (ts, pos) => stableSpan unstable[ts]! pos (pos + d)
            | none => true
          | .hereTo l => match off l with
            | some (ts, to) => ts != si || stableSpan unstable[si]! to offs[k]!
            | none => true
          | .between x y => match off x, off y with
            | some (sx, ox), some (sy, oy) => sx != sy || stableSpan unstable[sx]! ox oy
            | _, _ => true
        unless ok do
          let what := match it with
            | .kraken (.instr i) => Kraken.X64.ATT.instr i
            | .kraken (.word n e) => X86.printWord n e
            | _ => "an item"
          throw s!"{what}: its value depends on bytes across a relaxable branch or an alignment \
            after one, whose sizes may differ from `as`'s; use the `as` path (`print`, \
            `--emit=asm`) for this program"
  let mut data : Array ByteArray := a.secs.map fun _ => .empty
  let mut aligns : Array Nat := a.secs.map fun _ => 1
  let mut pending : Array Pending := #[]
  let mut rows : Array (Nat × Row) := #[]
  let mut locs : Array (Nat × Nat × Nat) := #[]
  let mut fdes : Array Fde := #[]
  -- Per section: whether the last item that emitted anything was data, not an instruction
  -- (`asCodeFill`).
  let mut afterData : Array Bool := a.secs.map fun _ => false
  for (s, ei) in p.sections.zipIdx do
    let (si, start) := a.entries[ei]!
    let (shapes, near, offs) := lay[si]!
    let nobits := s.name.isNobits
    let code := s.name.isCode
    let mut buf := data[si]!
    let mut align := aligns[si]!
    let mut fde : Option (Nat × List (Nat × CfiDirective) × Option Nat) := none
    let mut ad := afterData[si]!
    for (it, j) in s.items.zipIdx do
      let k := start + j
      let o := offs[k]!
      -- Only items the printer writes a directive for count (empty data prints nothing).
      match it with
      | .kraken (.instr _) => ad := false
      | .kraken (.byteArray b) => if b.size > 0 then ad := true
      | .kraken (.word ..) => ad := true
      | .zero n => if n > 0 then ad := true
      | _ => pure ()
      match it with
      | .kraken (.instr i) =>
        -- The pending `.loc`s become rows at this instruction.
        for (f, l, c) in locs do rows := rows.push (si, { addr := o, file := f, line := l, col := c })
        locs := #[]
        let (frag, relaxable) ← match shapes[k]! with
          | .relax sf nf .. => pure (if near[k]! then nf else sf, true)
          | _ => match encodeAs i (fixedBranchSize i) with
            | .ok f => pure (f, false)
            | .error e => throw (cannotEncode i e)
        let mut bytes := frag.bytes
        for f in frag.fixups do
          let local_ := f.kind.pcrel && f.kind.modifier?.isNone &&
            !a.isWeak f.symbol && (!a.isGlobal f.symbol || relaxable)
          match off f.symbol with
          | some (ts, to) =>
            if local_ && ts == si then
              let v : Int := (to : Int) + f.addend - (o + f.offset)
              unless fitsKind f.kind v do
                throw s!"{Kraken.X64.ATT.instr i}: the displacement {v} to {f.symbol} does not fit"
              bytes := Encode.patch bytes f.offset (Encode.leBytes f.kind.bytes v)
            else
              pending := pending.push { sec := si, offset := o + f.offset, fixup := f,
                                        branch := isDirectBranch i }
          | none =>
            pending := pending.push { sec := si, offset := o + f.offset, fixup := f,
                                      branch := isDirectBranch i }
        buf := buf.pushList bytes
      | .kraken (.label _) => pure ()
      | .kraken (.byteArray b) => buf := buf ++ b
      | .kraken (.word n e) =>
        match X86.wordShape n e with
        | some (.constant v) => buf := buf.pushLe n v
        | some (.diff x y) =>
          match off x, off y with
          | some (sx, ox), some (sy, oy) =>
            if sx != sy then throw s!"the label difference {x} - {y} spans two sections"
            buf := buf.pushLe n ((ox : Int) - oy)
          | _, _ => throw s!"the label difference {x} - {y} has an undefined label"
        | some (.pcRel l add) =>
          match off l with
          | some (ts, to) =>
            if ts == si then
              let v : Int := (to : Int) + add - o
              unless intFits n v do throw s!"the data word {l} - . does not fit {n} bytes"
              buf := buf.pushLe n v
            else
              pending := pending.push { sec := si, offset := o, fixup := (X86.wordFixup n e).get!,
                                        branch := false }
              buf := buf.pushN n
          | none =>
            pending := pending.push { sec := si, offset := o, fixup := (X86.wordFixup n e).get!,
                                      branch := false }
            buf := buf.pushN n
        | some (.abs ..) | some (.modified ..) =>
          match X86.wordFixup n e with
          | some f =>
            pending := pending.push { sec := si, offset := o, fixup := f, branch := false }
            buf := buf.pushN n
          | none => throw s!"unsupported data word {X86.printWord n e}"
        | none => throw s!"unsupported data word {X86.printWord n e}"
      | .zero n => if !nobits then buf := buf.pushN n
      | .align kk fill =>
        align := max align (2 ^ kk)
        -- `.p2align 0` (printed in data sections, and in code with the assembler's fill; nothing
        -- in code otherwise) starts no fragment in `as`.
        if kk ≥ 1 then
          if let some (st, ops, none) := fde then fde := some (st, ops, some ops.length)
        if !nobits then
          if code then
            -- `ad` is the state before this item (an alignment does not change it).
            buf := buf.pushList (match fill with
              | .explicit => codePad o kk
              | .assembler => asCodeFill (padding o kk) ad)
          else buf := buf.pushN (padding o kk)
      -- `as` ignores a `.loc` at line 0 (no row, no state change).
      | .loc f l c => if l != 0 then locs := locs.push (f, l, c)
      -- A comment is only text: nothing in the object.
      | .comment _ => pure ()
      | .cfi .startproc => fde := some (o, [], none)
      | .cfi .endproc =>
        match fde with
        | some (st, ops, ba) =>
          fdes := fdes.push { sec := s.name.name, start := st, stop := o, ops := ops.reverse,
                              beforeAlign := ba }
          fde := none
        | none => throw "a .cfi_endproc without .cfi_startproc"
      | .cfi d =>
        match fde with
        | some (st, ops, ba) => fde := some (st, (o, d) :: ops, ba)
        | none => throw "a CFI directive outside .cfi_startproc/.cfi_endproc"
    if fde.isSome then throw "a .cfi_startproc without .cfi_endproc"
    data := data.set! si buf
    afterData := afterData.set! si ad
    aligns := aligns.set! si align
  let sizes := lay.map fun (_, _, o) => o.back!
  return { data, sizes, aligns, pending, labelOff, rows, fdes }

/-- The ELF symbol type of a symbol. -/
def symType : SymType → Nat
  | .function => sttFunc | .object => sttObject | .tlsObject => sttTls | .notype => sttNotype

def visOf : Visibility → Nat
  | .default => stvDefault | .protected => stvProtected | .hidden => stvHidden
  | .internal => stvInternal

/-- The `.note.gnu.property` note of `X86.cetNote`: `GNU_PROPERTY_X86_FEATURE_1_AND` with IBT
and, when `shstk`, SHSTK. -/
def cetNote (shstk : Bool) : Section :=
  let d := ByteArray.empty
  let d := ((d.pushLe 4 4).pushLe 4 16).pushLe 4 5
  let d := d.pushList [0x47, 0x4e, 0x55, 0]
  let d := ((d.pushLe 4 0xc0000002).pushLe 4 4).pushLe 4 (if shstk then 3 else 1)
  { name := ".note.gnu.property", type := shtNote, flags := shfAlloc, addralign := 8,
    data := d.pushLe 4 0 }

/-- Every name an item refers to. -/
def itemRefs : Item → List Kraken.Label
  | .kraken (.instr i) => X86.instrRefs i
  | .kraken (.word _ e) => X86.constRefs e
  | _ => []

/-- Whether an item uses a relocation modifier other than `@PLT`. -/
def usesGot : Item → Bool
  | .kraken (.instr i) => (X86.instrConsts i).any fun (_, c) =>
      (X86.constMods c).any (·.1 != .plt)
  | .kraken (.word _ e) => (X86.constMods e).any (·.1 != .plt)
  | _ => false

/-- The CIE's CFA offset, from which `.eh_frame` resolves the relative CFI directives, is the
one the checker resolves them from. -/
theorem initialCfaOffset_eq : initialCfaOffset = x86_64.cfiInitialCfaOffset := rfl

/-- **The object writer** (see the module documentation). -/
def _root_.X86Asm.Program.encodeObject (p : Program) (opts : ObjOptions := {}) :
    Except String ByteArray := do
  let a := Asm.ofProgram p
  let asm ← assemble a p
  let mut sizes := asm.sizes
  let mut aligns := asm.aligns
  -- Local common symbols, at the end of `.bss` (section 2).
  let mut labelOff := asm.labelOff
  for s in p.symbols do
    if let (.local, some (.common size al)) := (s.binding, s.definition) then
      let o := alignUp sizes[2]! (max al 1)
      labelOff := labelOff.insert s.name (2, o)
      sizes := sizes.set! 2 (o + size)
      aligns := aligns.set! 2 (max aligns[2]! (max al 1))
  let secName (si : Nat) : String := a.secs[si]!.name.name
  -- Choose each relocation's target and kind.
  let mut keepLabels : Array Kraken.Label := #[]
  let mut keepSeen : Std.HashSet Kraken.Label := {}
  let mut relocs : Array (Array Reloc) := a.secs.map fun _ => #[]
  for r in asm.pending do
    let f := r.fixup
    let l := f.symbol
    let defined := labelOff[l]?
    let global := a.isGlobal l
    -- A direct branch to `sym` itself (no offset: the field is the instruction's last four
    -- bytes, so the addend is `-4`) against a global or undefined symbol is `PLT32`, as `as`
    -- writes it; `sym + k` with `k ≠ 0` stays `PC32`.
    let kind := if r.branch && f.kind == .pc32 && f.addend == -4 && (global || defined.isNone)
      then .plt32 else f.kind
    let (target, addend) := match defined with
      | some (ts, to) =>
        if global then (Target.sym l, f.addend)
        else if f.kind.modifier?.isSome then (.sym l, f.addend)
        else if a.secs[ts]!.name.flags.merge && (f.kind.pcrel || f.addend != 0) then
          (.sym l, f.addend)
        else (.sec (secName ts), f.addend + to)
      | none => (.sym l, f.addend)
    if let .sym n := target then
      if defined.isSome && !global && !a.symbols.contains n && !keepSeen.contains n then
        keepLabels := keepLabels.push n
        keepSeen := keepSeen.insert n
    relocs := relocs.modify r.sec fun rs =>
      rs.push { offset := r.offset, type := kind.elfType, target, addend }
  relocs := relocs.map fun rs => rs.qsort (·.offset < ·.offset)
  -- Line information and CFI.
  -- One sequence per section, in the order of the sections' first rows (as `as` orders them).
  let seqOrder := asm.rows.foldl (init := (#[] : Array Nat)) fun o (si, _) =>
    if o.contains si then o else o.push si
  let seqs : List Sequence := seqOrder.toList.filterMap fun si =>
    let rows := asm.rows.filter (·.1 == si) |>.map (·.2)
    if rows.isEmpty then none
    else some { sec := secName si, size := sizes[si]!, rows := rows.toList }
  let debug := lineSections p.files opts.compDir seqs
  let eh := ehFrame asm.fdes.toList
  let extra : List DebugSection := debug ++ eh.toList
  -- Section indices: program sections (each with its `.rela`), the notes, the debug sections
  -- and `.eh_frame` (each with its `.rela`), `.symtab`, `.strtab`.
  let mut index : Std.HashMap String Nat := {}
  let mut n := 1
  for si in [0:a.secs.size] do
    index := index.insert (secName si) n
    n := n + (if relocs[si]!.isEmpty then 1 else 2)
  n := n + 1  -- `.note.GNU-stack`
  if opts.cet then n := n + 1
  for d in extra do
    index := index.insert d.name n
    n := n + (if d.relocs.isEmpty then 1 else 2)
  let symtabIdx := n
  -- Symbols.
  let referenced : Std.HashSet Kraken.Label :=
    p.sections.foldl (init := {}) fun m s => s.items.foldl (init := m) fun m it =>
      (itemRefs it).foldl (init := m) fun m l => m.insert l
  let secTargets : Std.HashSet String :=
    (relocs.toList.flatMap (·.toList) ++ extra.flatMap (·.relocs.toList)).foldl
      (init := {}) fun m r => match r.target with
        | .sec s => m.insert s
        | .sym _ => m
  let secSyms : List String := (index.toList.map (·.1)).filter secTargets.contains
  let secSyms := secSyms.mergeSort fun x y => index[x]! ≤ index[y]!
  let defSym (s : Symbol) : Sym :=
    let bind := match s.binding with
      | .local => stbLocal | .global => stbGlobal | .weak => stbWeak
    let base : Sym := { name := s.name, bind, type := symType s.type,
                        visibility := visOf s.visibility }
    match s.definition with
    | none => { base with type := if s.type == .tlsObject then sttTls else sttNotype }
    | some (.common size al) =>
      if s.binding == .local then
        { base with shndx := index[secName 2]!, value := (labelOff[s.name]?.map (·.2)).getD 0,
                    size, type := sttObject }
      else { base with shndx := shnCommon, value := al, size, type := sttObject }
    | some (.atLabel sz _) =>
      let (ls, lo) := labelOff[s.name]?.getD (0, 0)
      let size := match sz with
        | .bytes k => k
        | .untilLabel e => (labelOff[e]?.map (·.2)).getD lo - lo
      { base with shndx := index[secName ls]!, value := lo, size }
  let mut syms : Array Sym := secSyms.toArray.map fun s =>
    { name := "", type := sttSection, shndx := index[s]! }
  for s in p.symbols do
    if s.binding == .local then syms := syms.push (defSym s)
  -- Under `keepLocals`, every label that is not a symbol, in program order.
  let mut kept := keepLabels
  if opts.keepLocals then
    let mut seen : Std.HashSet Kraken.Label := keepLabels.foldl (·.insert ·) {}
    for s in p.sections do
      for it in s.items do
        if let .kraken (.label l) := it then
          if !a.symbols.contains l && !seen.contains l then
            kept := kept.push l
            seen := seen.insert l
  for l in kept do
    let (ls, lo) := labelOff[l]!
    syms := syms.push { name := l, shndx := index[secName ls]!, value := lo }
  let firstGlobal := syms.size + 1
  for s in p.symbols do
    if s.binding != .local then
      if !(s.binding == .weak && s.definition.isNone && !referenced.contains s.name) then
        syms := syms.push (defSym s)
  -- Names referenced but neither defined nor in the symbol table.
  let mut extraUndef : Array Kraken.Label := #[]
  let mut undefSeen : Std.HashSet Kraken.Label := {}
  for s in p.sections do
    for it in s.items do
      for l in itemRefs it do
        if !labelOff.contains l && !a.symbols.contains l && !undefSeen.contains l then
          extraUndef := extraUndef.push l
          undefSeen := undefSeen.insert l
  for l in extraUndef do syms := syms.push { name := l, bind := stbGlobal }
  if p.sections.any (·.items.any usesGot) && !undefSeen.contains "_GLOBAL_OFFSET_TABLE_" then
    syms := syms.push { name := "_GLOBAL_OFFSET_TABLE_", bind := stbGlobal }
  -- Symbol numbers: the null symbol is 0.
  let symIndex : Std.HashMap Target Nat := syms.zipIdx.foldl (init := {}) fun m (s, i) =>
    if s.type == sttSection then
      match secSyms[i]? with
      | some sn => m.insert (.sec sn) (i + 1)
      | none => m
    else if m.contains (.sym s.name) then m else m.insert (.sym s.name) (i + 1)
  let toRela (r : Reloc) : Except String Rela :=
    match symIndex[r.target]? with
    | some i => .ok { offset := r.offset, sym := i, type := r.type, addend := r.addend }
    | none => .error s!"no symbol for the relocation target {repr r.target}"
  -- The sections.
  let mut out : Array Section := #[]
  for si in [0:a.secs.size] do
    let ps := a.secs[si]!
    let f := ps.name.flags
    let flags := (if f.alloc then shfAlloc else 0) ||| (if f.write then shfWrite else 0) |||
      (if f.exec then shfExecinstr else 0) ||| (if f.merge then shfMerge else 0) |||
      (if f.strings then shfStrings else 0) ||| (if f.tls then shfTls else 0)
    out := out.push { name := ps.name.name, type := if f.nobits then shtNobits else shtProgbits,
                      flags, addralign := aligns[si]!, entsize := if f.merge then f.entsize else 0,
                      data := asm.data[si]!, nobitsSize := sizes[si]! }
    if !relocs[si]!.isEmpty then
      let rs ← relocs[si]!.mapM toRela
      out := out.push { name := ".rela" ++ ps.name.name, type := shtRela, flags := shfInfoLink,
                        addralign := 8, entsize := 24, link := symtabIdx,
                        info := index[ps.name.name]!, data := relaBytes rs }
  out := out.push { name := ".note.GNU-stack", type := shtProgbits }
  if opts.cet then out := out.push (cetNote opts.shstk)
  for d in extra do
    out := out.push { name := d.name, type := d.type, flags := d.flags, addralign := d.addralign,
                      entsize := d.entsize, data := d.data }
    if !d.relocs.isEmpty then
      let rs ← d.relocs.mapM toRela
      out := out.push { name := ".rela" ++ d.name, type := shtRela, flags := shfInfoLink,
                        addralign := 8, entsize := 24, link := symtabIdx, info := index[d.name]!,
                        data := relaBytes (rs.qsort (·.offset < ·.offset)) }
  -- The indices the symbols and relocation sections use are the sections' positions.
  unless symtabIdx == out.size + 1 && index.toList.all fun (nm, i) => (out[i - 1]?.map (·.name)) == some nm do
    throw "internal error: section indices disagree with the section list"
  let (symBytes, strBytes) := symtabBytes syms
  out := out.push { name := ".symtab", type := shtSymtab, addralign := 8, entsize := 24,
                    link := symtabIdx + 1, info := firstGlobal, data := symBytes }
  out := out.push { name := ".strtab", type := shtStrtab, data := strBytes }
  -- Section indices from `SHN_LORESERVE` (0xff00) up need ELF's extended numbering
  -- (`SHN_XINDEX`), which is not written: refuse such objects.
  unless out.size + 2 < 0xff00 do
    throw s!"{out.size + 2} sections: the object writer supports fewer than 65280 (no extended section numbering)"
  return serialize out

end X86Asm.Elf
