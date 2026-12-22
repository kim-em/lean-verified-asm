/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Program.X86
import VerifiedAsm.Program.Check
import X86Asm.Interface
import X86Asm.Elf.Object
import CommentProbe
import DataOracleCore

/-!
# The data oracle

The x86-64 instance (`x86Oracle`) of the data oracle's core (`tests/DataOracleCore.lean`: the
generators, the layout model, the tools' parsers and the comparison), its fixtures and its
driver.

Generates programs exercising every data item kind, section kind, symbol binding, visibility
and type, and string escaping (fixed boundary programs plus random ones from a deterministic
seed). Each program must pass `Program.check`; it is printed, assembled with GNU `as
--fatal-warnings`, and the object is read back with `readelf -SW`, `readelf -sW`, `readelf -rW`,
`readelf -n` and `objdump -s`. The oracle compares, against a layout model computed here
independently of the printer:

* every section of the program: type, flags, entry size, alignment, size and contents
  (instructions' bytes, including the SDM's multi-byte no-ops, and code alignment padding,
  which must be the no-op-only fill of `codePad`, or with the assembler's fill `as` 2.46's
  own (`gasFill`); relocated fields are zero, since x86-64 uses RELA);
* every symbol: section (or `UND`/`COM`), value, size, type (an import is `TLS` exactly when
  declared `tlsObject`), binding and visibility; no other
  named symbol appears, except `.L` labels `as` keeps for references into mergeable sections;
* every relocation of every program section: offset, type, and target normalised to either a
  symbol name (global, weak, undefined and global common symbols) or a section offset (local
  symbols and labels, through the section symbol or the local symbol), plus the addend;
* `.note.GNU-stack` is present and has no flags; the CET property note says IBT, and is absent
  without `cet`;
* fixtures: `addrProgram` (instructions at both address widths, exact bytes),
  `tlsImportProgram` (TLS relocations against imported symbols, with explicit targets),
  `relocInstrProgram` (instructions with TLS and `@PLT` relocations: exact bytes and
  relocations), `quotedInstrProgram` and `quotedNamesProgram` (instructions referring to quoted
  names: exact bytes and relocations), `commProgram` (`.comm` items: the local common symbols'
  places in `.bss` follow the `.comm` directives' order), and, for `dwarfProgram`, the
  DWARF line rows (`readelf -wL`: each `.loc` row at its
  instruction's address, multi-byte no-ops included) and the CFA rules over the function
  (`readelf -wF`).

The printing options get programs of their own: `u-…` (the fixtures with symbols and a
quarter of the random programs, printed with `PrintOptions.declsAtUse`; the same model, so
every symbol's attributes must be as without it) and `a…` (random programs whose alignments
take the assembler's fill at random, with data between functions so that alignments follow
data too, and `declsAtUse` at random; only with `as` 2.46 or later, whose fill the writer
follows).

The fixtures name their targets: `Draft.finalize` must not drop any of their words (it drops
a deferred word of a random program when no candidate target exists).

Usage: `data-oracle [quick|large] [SEED] [TMPDIR]`.
-/

open X86Asm VerifiedAsm Names DataOracle

instance : Inhabited SymModifier := ⟨.got⟩

/-! ## Instructions and words -/

def instrItem (op : Operation .W64) : Item := .instr (.regular .W64 .W64 op false)

def pRet : PItem x86_64 := .ready (instrItem .ret) (.bytes [0xc3])
def pNop : PItem x86_64 := .ready (instrItem (.nop 1)) (.bytes [0x90])
def pEndbr : PItem x86_64 := .ready (instrItem .endbr64) (.bytes [0xf3, 0x0f, 0x1e, 0xfa])

/-- The SDM's recommended multi-byte `NOP` sequences (Vol. 2B, `NOP`, Table 4-12), as the
expected bytes of `nop n`, written down independently of the printer. -/
def sdmNop : Nat → List UInt8
  | 2 => [0x66, 0x90]
  | 3 => [0x0f, 0x1f, 0x00]
  | 4 => [0x0f, 0x1f, 0x40, 0x00]
  | 5 => [0x0f, 0x1f, 0x44, 0x00, 0x00]
  | 6 => [0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00]
  | 7 => [0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00]
  | 8 => [0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | 9 => [0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | _ => [0x90]

/-- A generated function's body before its `.loc` and `ret`: maybe `endbr64`, up to three
`nop`s, and maybe one `nop n` (`1 ≤ n ≤ 9`). -/
def genFnBody : Gen (List (PItem x86_64)) := do
  let mut out := #[]
  if ← chance 1 2 then out := out.push pEndbr
  for _ in [0:← below 4] do out := out.push pNop
  if ← chance 1 2 then
    let n := (← below 9) + 1
    out := out.push (.ready (instrItem (.nop n)) (.bytes (sdmNop n)))
  return out.toList

def relocType (pc : Bool) (n : Nat) : String :=
  (if pc then "R_X86_64_PC" else "R_X86_64_") ++ toString (8 * n)

/-- The relocation `as` emits for `sym@m` in an `n`-byte data word. -/
def modRelocType (m : SymModifier) (n : Nat) : String :=
  match m with
  | .got => "R_X86_64_GOTPCREL" | .plt => "R_X86_64_PLT32" | .gottpoff => "R_X86_64_GOTTPOFF"
  | .tlsgd => "R_X86_64_TLSGD" | .tlsld => "R_X86_64_TLSLD"
  | .tpoff => if n == 8 then "R_X86_64_TPOFF64" else "R_X86_64_TPOFF32"
  | .dtpoff => if n == 8 then "R_X86_64_DTPOFF64" else "R_X86_64_DTPOFF32"

/-- A data word under a modifier: `@GOTPCREL` or one of the TLS modifiers, in 4 bytes when
PC-relative, else 4 or 8; the target among the TLS symbols for the TLS modifiers. -/
def genModWord : Gen (PItem x86_64) := do
  let m ← pick [SymModifier.got, .gottpoff, .tlsgd, .tlsld, .tpoff, .dtpoff]
  let n ← if m.pcRelative then pure 4 else pick [4, 8]
  let i ← below 1000
  let a : Int := (← below 17 : Nat) - 8
  return .modW n (!(m == .got || m == .plt)) (modRelocType m n)
    (fun t => Item.symModified n m t (Int64.ofInt a)) i a

/-! ## Code padding -/

/-- The expected padding aligning code at offset `off` to `2 ^ k`: no-ops only, never a jump. Up
to an even offset with `nop` (`90`), then to a multiple of 4 with `xchg %ax, %ax` (`66 90`),
then with 4-byte `nopl 0(%rax)` (`0f 1f 40 00`, SDM Vol. 2B, NOP). -/
def codePad (off k : Nat) : List UInt8 := Id.run do
  let mut out := #[]
  let mut o := off
  if k ≥ 1 && o % 2 == 1 then out := out ++ #[0x90]; o := o + 1
  if k ≥ 2 && o % 4 == 2 then out := out ++ #[0x66, 0x90]; o := o + 2
  if k ≥ 3 then
    while o % 2 ^ k != 0 do out := out ++ #[0x0f, 0x1f, 0x40, 0x00]; o := o + 4
  return out.toList

/-- The no-ops GNU `as` 2.46 writes, by length (observed with `as`; `tests/elf/asfill.sh`). -/
def gasNops : List (List UInt8) :=
  [[0x90], [0x66, 0x90], [0x0f, 0x1f, 0x00], [0x0f, 0x1f, 0x40, 0x00],
   [0x0f, 0x1f, 0x44, 0x00, 0x00], [0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00],
   [0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00], [0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
   [0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
   [0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
   [0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]]

/-- The expected fill of `.p2align` with no fill in code, `pad` bytes, written down from the
observed behaviour of GNU `as` 2.46 (independently of the writer's `asCodeFill`): a `90` first
when data came last; then, for more than 87 bytes left, `jmp` over the rest (`eb rel8` up to
129 bytes left, else `e9 rel32`); then the remainder modulo 11 as one no-op and 11-byte no-ops. -/
def gasFill (pad : Nat) (afterData : Bool) : List UInt8 := Id.run do
  let mut out : Array UInt8 := #[]
  let mut left := pad
  if afterData && left > 0 then out := out.push 0x90; left := left - 1
  if left > 87 then
    if left - 2 < 128 then
      out := out ++ #[0xeb, (left - 2).toUInt8]; left := left - 2
    else
      out := out ++ #[0xe9] ++ (expectLE 4 (left - 5)).toArray; left := left - 5
  if left % 11 != 0 then out := out ++ (gasNops[left % 11 - 1]!).toArray
  for _ in [0:left / 11] do out := out ++ (gasNops[10]!).toArray
  return out.toList

/-! ## The x86-64 instance -/

/-- The data oracle on x86-64: the CET property note says IBT exactly with `cet`, and never
SHSTK (the generated programs do not declare it); `as` keeps `.L` labels for references into
mergeable sections and adds `_GLOBAL_OFFSET_TABLE_`; no mapping symbols. -/
def x86Oracle : OracleArch x86_64 where
  genFnBody := genFnBody
  ret := pRet
  constWord n v := .kraken (.word n (.int64 (Int64.ofInt v)))
  absWord n t a := .kraken (.word n (.add (.label t) (.int64 (Int64.ofInt a))))
  pcWord n t a :=
    .kraken (.word n (.sub (.add (.label t) (.int64 (Int64.ofInt a))) .before_current_instruction))
  diffWord n l1 l2 := .kraken (.word n (.sub (.label l1) (.label l2)))
  genModWord := genModWord
  dataRelocType := relocType
  codePad fill off k afterData :=
    [(true, match fill with
      | .explicit => codePad off k
      | .assembler => gasFill ((2 ^ k - off % 2 ^ k) % 2 ^ k) afterData)]
  ignoredSymbol _ n := n.startsWith ".L" || n == "_GLOBAL_OFFSET_TABLE_"
  noteMask := some (X86.cetMask false)
  noteIssues opts notes :=
    let ibt := (notes.splitOn "x86 feature: IBT").length > 1
    let shstk := (notes.splitOn "SHSTK").length > 1
    let cet := opts.featureAnd.isSome
    if ibt != cet || shstk then [s!"CET note: cet={cet}, readelf -n:\n{notes}"] else []

/-! ## Boundary programs -/

/-- Every binding × visibility × type combination, in its section kind. -/
def comboProgram : Draft x86_64 := Id.run do
  let mut secs := #[]
  let mut syms := #[]
  let mut i := 0
  for (ty, sec) in [(SymType.function, SectionName.text), (.object, .data), (.tlsObject, .tdata),
      (.notype, .rodata), (.object, .bss), (.tlsObject, .tbss)] do
    let mut items := #[]
    for b in [Binding.«local», .global, .weak] do
      for v in [Visibility.default, .protected, .hidden, .internal] do
        if b == .«local» && v != .default then continue
        let name := s!"c{i}"
        i := i + 1
        let body := if sec.isCode then #[pRet] else #[pZero 4]
        items := items.push (pAlign 2) |>.push (pLabel name) |>.append body
        syms := syms.push { name, binding := b, visibility := v, type := ty,
                            definition := some (.atLabel (.bytes body.size) 2) }
    secs := secs.push (sec, items)
  for (v, j) in [Visibility.default, .protected, .hidden, .internal].zipIdx do
    syms := syms.push { name := s!"com{j}", visibility := v, type := .object,
                        definition := some (.common 24 16) }
    syms := syms.push { name := s!"und{j}", visibility := v }
    syms := syms.push { name := s!"wund{j}", binding := .weak, visibility := v }
  syms := syms.push { name := "lcom1", binding := .«local», type := .object, definition := some (.common 3 1) }
  syms := syms.push { name := "lcom2", binding := .«local», type := .object, definition := some (.common 40 32) }
  -- References to every kind of target.
  secs := secs.push (.data, #[.abs 8 0 1, .abs 8 1 2, .abs 4 2 3, .pc 4 3 (-4), .pc 8 4 0,
    .abs 2 5 0, .abs 1 6 0, .diff 4 0 1])
  let opts : PrintOptions := { featureAnd := some (X86Asm.X86.cetMask false) }
  return { sections := secs, symbols := syms, files := [], opts }

/-- `.comm` items (`Item.comm`): common symbols placed in code, data, `.bss` (between an
alignment and the label it aligns) and a mergeable section, in another order than the symbol
table's, and two left unplaced; data words refer to each, so the local ones' places in `.bss`
(`as` allocates them in the order of their `.comm` directives) are checked through the
relocations as well as the symbols. -/
def commProgram : Draft x86_64 :=
  let pComm (l : String) : PItem x86_64 := .ready (Item.comm l) .nothing
  let word (l : String) : PItem x86_64 := .ready (Item.symAbs 8 l 0) (.absW 8 l 0)
  { sections := #[
      (.bss, #[pZero 3, pComm "lc2", pAlign 3, pComm "gc", pLabel "b0", pZero 5]),
      (.text, #[pLabel "f", pRet, pLabel ".Lf_end", pComm "lc1"]),
      (.rodataCst8, #[pComm "lc3", pZero 8]),
      (.data, #[pAlign 3, pLabel "d0", word "lc1", word "lc2", word "lc3", word "lc4", word "gc",
        word "gu"])]
    symbols := #[
      { name := "lc1", binding := .«local», type := .object, definition := some (.common 8 8) },
      { name := "lc2", binding := .«local», type := .object, definition := some (.common 3 1) },
      { name := "lc3", binding := .«local», type := .object, definition := some (.common 4 16) },
      { name := "lc4", binding := .«local», type := .object, definition := some (.common 2 2) },
      { name := "gc", visibility := .hidden, type := .object, definition := some (.common 16 16) },
      { name := "gu", type := .object, definition := some (.common 1 1) },
      { name := "b0", type := .object, definition := some (.atLabel (.bytes 5) 3) },
      { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lf_end")) },
      { name := "d0", type := .object, definition := some (.atLabel (.bytes 48) 3) }]
    opts := {} }

/-- Every byte value, each followed by the digit `7` (so octal escapes must have three digits),
with enough printable bytes that the printer uses `.ascii`. -/
def allAscii : List UInt8 := (List.range 256).flatMap fun b => [b.toUInt8, 0x37]

/-- String escaping: every byte value, long strings, all byte pairs around quotes and
backslashes, and every standard section kind. -/
def stringProgram : Draft x86_64 :=
  let all := (List.range 256).map (·.toUInt8)
  let tricky : List UInt8 := [0x22, 0x5c, 0x5c, 0x22, 0x30, 0x00, 0x31, 0x5c, 0x30, 0x0a, 0x37]
  let long := (List.range 5000).map fun i => (i * 7 % 256).toUInt8
  let ints := [1, 2, 4, 8].flatMap fun n =>
    let b := 8 * n
    [0, 1, -1, 2 ^ (b - 1) - 1, -(2 ^ (b - 1)), 2 ^ b - 1, 2 ^ (b - 1)].map (pInt n)
  { sections := #[
      (.rodata, #[pLabel "all", pBytes all, pLabel "tricky", pBytes tricky, pLabel "long",
        pBytes long, pLabel "empty", pBytes [], pLabel "allascii", pBytes allAscii]),
      (.rodataStr, #[pLabel ".Ls", pBytes ("hello\n\"w\\orld\"".toUTF8.toList ++ [0])]),
      (.rodataCst8, #[pLabel ".Lc8", pBytes (expectLE 8 0x3ff0000000000000)]),
      (.rodataCst16, #[pLabel ".Lc16", pBytes (expectLE 16 (2 ^ 127 + 5))]),
      (.data, #[pLabel "ints"] ++ ints.toArray ++ #[.abs 8 0 0, .pc 4 1 0, .pc 4 2 0,
        .ready (Item.float32Bits 0x7fc00001) (.bytes (expectLE 4 0x7fc00001)),
        .ready (Item.float64Bits 0xfff0000000000000) (.bytes (expectLE 8 0xfff0000000000000)),
        x86Oracle.pConstWord 8 Int64.minValue, x86Oracle.pConstWord 4 (-1),
        x86Oracle.pConstWord 2 65535, x86Oracle.pConstWord 1 (-128)]),
      (.bss, #[pAlign 6, pLabel "b", pZero 100]),
      (.tbss, #[pAlign 3, pLabel "tb", pZero 8]),
      (.tdata, #[pLabel "td", pInt 8 42]),
      (.text, #[pAlign 4, pLabel "f", pEndbr, pRet, pAlign 3, pLabel ".L0_0"])],
    symbols := #[{ name := "all", type := .object, definition := some (.atLabel (.bytes 256)) },
      { name := "tricky", binding := .«local», type := .object,
        definition := some (.atLabel (.bytes tricky.length)) },
      { name := "long", binding := .weak, type := .object,
        definition := some (.atLabel (.bytes 5000)) },
      { name := "empty", type := .object, definition := some (.atLabel (.bytes 0)) },
      { name := "allascii", type := .object, definition := some (.atLabel (.bytes 512)) },
      { name := "ints", type := .object, definition := some (.atLabel (.bytes 60)) },
      { name := "b", type := .object, definition := some (.atLabel (.bytes 100) 6) },
      { name := "tb", type := .tlsObject, definition := some (.atLabel (.bytes 8) 3) },
      { name := "td", type := .tlsObject, definition := some (.atLabel (.bytes 8)) },
      { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".L0_0") 4) }],
    files := ["str\"ing\\s.c"], opts := { featureAnd := some (X86Asm.X86.cetMask false) } }

/-- Unusual symbol and section names. -/
def nameProgram : Draft x86_64 :=
  let names := ["a b", "q\"uote", "back\\slash", "dollar$", "$lead", "a$1", "mid$dle", "at-sym", "9digit", ".dot", "é€😀",
    "#hash", "comma,", "colon:", "plus+minus-", "(paren)", "semi;", "tab-free~`'", "."]
  let secs := names.zipIdx.map fun (n, i) =>
    let s : SectionName := if i % 2 == 0 then .data else .custom "my sec, \"q\" \\" { write := true }
    (s, #[pLabel n, pInt 4 i, .abs 8 i 0])
  { sections := secs.toArray,
    symbols := (names.zipIdx.map fun (n, i) =>
      { name := n, binding := if i % 3 == 0 then .«local» else if i % 3 == 1 then .global else .weak,
        type := .object, definition := some (.atLabel (.bytes 4)) }).toArray ++
      #[{ name := "undef \"x\"" }, { name := "ünd" }] }

/-- An assembled function with `.loc` rows and CFI, including multi-byte no-ops (whose rows must
be at their own addresses) and code alignment; `checkDwarf` reads back the line table and the
CFA rules. Layout: `nop 2` at 0, `push %rbp` at 2, `nop 7` at 3, `pop %rbp` at 10, `ret` at
11, padding to 16, `nop 5` at 16, `ret` at 21. -/
def dwarfProgram : Draft x86_64 :=
  let push : PItem x86_64 := .ready (instrItem (.push (.regOrMem (.reg .rbp)))) (.bytes [0x55])
  let pop : PItem x86_64 := .ready (instrItem (.pop (.reg .rbp))) (.bytes [0x5d])
  let nop (n : Nat) (bs : List UInt8) : PItem x86_64 := .ready (instrItem (.nop n)) (.bytes bs)
  { sections := #[(.text, #[pAlign 4, pLabel "fx", pCfi .startproc,
      pLoc 1 10 0, nop 2 [0x66, 0x90],
      pLoc 1 11 4, push, pCfi (.defCfaOffset 16), pCfi (.offset 6 (-16)),
      pLoc 1 12 0, nop 7 [0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00],
      pLoc 1 13 0, pop, pCfi (.defCfaOffset 8),
      pLoc 2 14 0, pRet, pAlign 4,
      pLoc 2 15 0, nop 5 [0x0f, 0x1f, 0x44, 0x00, 0x00],
      pLoc 1 16 0, pRet, pCfi .endproc, pLabel ".Lfx_end"])],
    symbols := #[{ name := "fx", type := .function,
                   definition := some (.atLabel (.untilLabel ".Lfx_end") 4) }],
    files := ["fx.c", "fy.h"] }

/-- Both address widths: each instruction at 64- and at 32-bit address size (`addr32`, `%eip`,
32-bit registers), with its bytes from the SDM encoding (`67` is the address-size prefix). -/
def addrProgram : Draft x86_64 :=
  let rbx : AddrExpr := { base := some (.reg .rbx), idx := none }
  let sib : AddrExpr := { base := some (.reg .rbx), idx := some ⟨.rcx, .W32⟩, disp := .int64 8 }
  let rip : AddrExpr := { base := some .rip, idx := none }
  let abs : AddrExpr := { base := none, idx := none, disp := .int64 16 }
  let both (mk : Width → Instr) (bs : List UInt8) : List (PItem x86_64) :=
    [.ready (.instr (mk .W64)) (.bytes bs), .ready (.instr (mk .W32)) (.bytes (0x67 :: bs))]
  let ins : List (PItem x86_64) :=
    both (fun aw => .regular aw .W64 (.mov (.reg .rax) (.regOrMem (.mem rbx))) false) [0x48, 0x8b, 0x03] ++
    both (fun aw => .regular aw .W32 (.mov (.reg .eax) (.regOrMem (.mem sib))) false)
      [0x8b, 0x44, 0x8b, 0x08] ++
    both (fun aw => .regular aw .W64 (.mov (.reg .rax) (.regOrMem (.mem rip))) false)
      [0x48, 0x8b, 0x05, 0, 0, 0, 0] ++
    both (fun aw => .regular aw .W64 (.mov (.reg .rcx) (.regOrMem (.mem abs))) false)
      [0x48, 0x8b, 0x0c, 0x25, 0x10, 0, 0, 0] ++
    both (fun aw => .regular aw .W64 (.lea .rax rbx) false) [0x48, 0x8d, 0x03] ++
    both (fun aw => .regular aw .W64 .ret false) [0xc3] ++
    [.ready (.instr (A := x86_64) (.regular .W64 .W64 (.jrcxz ".Lj64") false)) (.bytes [0xe3, 0x00]),
     pLabel ".Lj64",
     .ready (.instr (A := x86_64) (.regular .W32 .W64 (.jrcxz ".Lj32") false)) (.bytes [0x67, 0xe3, 0x00]),
     pLabel ".Lj32"]
  { sections := #[(.text, ins.toArray)] }

/-- Imported thread-local symbols: TLS relocations against them, and their `TLS UND` entries
(the weak one, unreferenced, is dropped). `utls` is a global import nothing refers to: `as`
infers `STT_TLS` for referenced imports, so only its `TLS` type depends on the
`.type …, @tls_object` declaration alone. The targets are explicit (no candidate pool), so each
relocation is expected whatever `Draft.finalize` picks. -/
def tlsImportProgram : Draft x86_64 :=
  let w (n : Nat) (m : SymModifier) (t : String) (a : Int) : PItem x86_64 :=
    .ready (Item.symModified n m t (Int64.ofInt a)) (.modW n (modRelocType m n) t a)
  { sections := #[(.data, #[w 4 .tpoff "itls" 1, w 8 .dtpoff "ntls" 0, w 4 .gottpoff "itls" (-4),
      w 4 .tlsgd "ntls" 0])],
    symbols := #[{ name := "itls", type := .tlsObject }, { name := "ntls", type := .tlsObject },
      { name := "wtls", binding := .weak, type := .tlsObject },
      { name := "utls", type := .tlsObject }] }

/-- Relocated instructions the checker accepts (black-box behaviour of GNU `as` 2.41 and 2.46):
`@tpoff` and `@dtpoff` in 64-bit `lea` and in both fields of one `mov` (each operand its own
`R_X86_64_TPOFF32`); `@gottpoff`, `@tlsgd` and `@tlsld` in their psABI forms (`movq`/`addq
sym@gottpoff(%rip), %r64`, `leaq sym@tlsgd(%rip), %rdi`: the only ones `as` 2.46 accepts; see
`Encode.tlsForm`); `@GOTPCREL` in the legacy `adcx`, in VEX `rorx` and the FMA3 forms, and in SSE (`movdqu`,
scalar arithmetic and conversions; `R_X86_64_GOTPCREL`, never relaxable); and
`@PLT` forms that keep
`R_X86_64_PLT32` to non-default-visibility symbols: `call`, `(%rip)` operands and indirect
jumps in the same section, a direct `jmp` to a weak one, or to one in another section; and a
label difference as an immediate (`btq $.Ld1-.Ld0, %rax`, which `as` folds). Bytes from the SDM
(opcode, ModRM, SIB-free `disp32`, VEX for `rorx` and FMA3). The items whose case `keep` selects:
`some "base"` for the functions the `@PLT` references name, `none` for the instructions every
fixture has, `some "adcx"`/`some "rorx"`/`some "sse"`/`some "fma"` for the ADX, BMI2, scalar SSE
and FMA3 ones (also fixtures of their own, `relocinstr-adcx`/`-rorx`/`-sse`/`-fma`), and `some "labeldiff"` for the one the object writer refuses (the
encoder has no label differences). -/
def relocInstrCases (keep : Option String → Bool) : Draft x86_64 :=
  let rax : AddrExpr := { base := some (.reg .rax), idx := none }
  let rbx : AddrExpr := { base := some (.reg .rbx), idx := none }
  let rip (d : ConstExpr) : AddrExpr :=
    { base := some .rip, idx := none, disp := .sub d .after_current_instruction }
  let i (ins : Instr) (bs : List UInt8) (rels : List (Nat × String × String × Int)) : PItem x86_64 :=
    .ready (.instr ins) (.code bs rels)
  let o (op : Operation .W64) := Instr.regular .W64 .W64 op false
  let z4 : List UInt8 := [0, 0, 0, 0]
  let tp := "R_X86_64_TPOFF32"
  let plt := "R_X86_64_PLT32"
  let fn (n : String) (b : Binding) (v : Visibility) : Symbol :=
    { name := n, binding := b, visibility := v, type := .function,
      definition := some (.atLabel (.bytes 1)) }
  let cases : Array (Option String × PItem x86_64) := #[
        (some "base", pLabel "h"), (some "base", pRet), (some "base", pLabel "w"),
        (some "base", pRet),
        (none, i (o (.lea .rax { rax with disp := .sym .tpoff "tv" })) ([0x48, 0x8d, 0x80] ++ z4)
          [(3, tp, "tv", 0)]),
        (none, i (o (.lea .rcx { rbx with disp := .sym .dtpoff "tv" })) ([0x48, 0x8d, 0x8b] ++ z4)
          [(3, "R_X86_64_DTPOFF32", "tv", 0)]),
        (none, i (o (.mov (.mem { rax with disp := .sym .tpoff "tv" }) (.imm (.sym .tpoff "tv"))))
          ([0x48, 0xc7, 0x80] ++ z4 ++ z4) [(3, tp, "tv", 0), (7, tp, "tv", 0)]),
        (none, i (o (.mov (.reg .rax) (.regOrMem (.mem (rip (.sym .gottpoff "tv"))))))
          ([0x48, 0x8b, 0x05] ++ z4) [(3, "R_X86_64_GOTTPOFF", "tv", -4)]),
        (some "adcx", i (o (.adcx .rax (.mem (rip (.sym .got "h"))))) ([0x66, 0x48, 0x0f, 0x38, 0xf6, 0x05] ++ z4)
          [(6, "R_X86_64_GOTPCREL", "h", -4)]),
        (none, i (o (.add (.reg .rax) (.regOrMem (.mem (rip (.sym .gottpoff "tv")))))) ([0x48, 0x03, 0x05] ++ z4)
          [(3, "R_X86_64_GOTTPOFF", "tv", -4)]),
        (none, i (o (.lea .rdi (rip (.sym .tlsld "tv")))) ([0x48, 0x8d, 0x3d] ++ z4)
          [(3, "R_X86_64_TLSLD", "tv", -4)]),
        (none, i (o (.lea .rdi (rip (.sym .tlsgd "tv")))) ([0x48, 0x8d, 0x3d] ++ z4)
          [(3, "R_X86_64_TLSGD", "tv", -4)]),
        (none, i (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm1)) (.mem (rip (.sym .got "h")))))
          ([0xf3, 0x0f, 0x6f, 0x0d] ++ z4) [(4, "R_X86_64_GOTPCREL", "h", -4)]),
        (some "rorx", i (o (.rorx .rax (.mem (rip (.sym .got "h"))) (.int64 1)))
          ([0xc4, 0xe3, 0xfb, 0xf0, 0x05] ++ z4 ++ [0x01]) [(5, "R_X86_64_GOTPCREL", "h", -5)]),
        (some "sse", i (.avx .W64 .W128 (.addsd (.xmm .mm1) (.mem (rip (.sym .got "h")))))
          ([0xf2, 0x0f, 0x58, 0x0d] ++ z4) [(4, "R_X86_64_GOTPCREL", "h", -4)]),
        (some "sse", i (.avx .W64 .W128 (.cvtsi2ss .W64 (.xmm .mm3) (.mem (rip (.sym .got "h")))))
          ([0xf3, 0x48, 0x0f, 0x2a, 0x1d] ++ z4) [(5, "R_X86_64_GOTPCREL", "h", -4)]),
        (some "sse", i (.avx .W64 .W128 (.cvtsi2sd .W64 (.xmm .mm0) (.mem (rip (.sym .got "h")))))
          ([0xf2, 0x48, 0x0f, 0x2a, 0x05] ++ z4) [(5, "R_X86_64_GOTPCREL", "h", -4)]),
        (some "sse", i (.avx .W64 .W128 (.cvttsd2si .W64 .rax (.mem (rip (.sym .got "h")))))
          ([0xf2, 0x48, 0x0f, 0x2c, 0x05] ++ z4) [(5, "R_X86_64_GOTPCREL", "h", -4)]),
        (some "sse", i (.avx .W64 .W128 (.ucomiss (.xmm .mm9) (.mem (rip (.sym .got "h")))))
          ([0x44, 0x0f, 0x2e, 0x0d] ++ z4) [(4, "R_X86_64_GOTPCREL", "h", -4)]),
        (some "fma", i (.avx .W64 .W128 (.vfmadd231sd (.xmm .mm0) (.xmm .mm1) (.mem (rip (.sym .got "h")))))
          ([0xc4, 0xe2, 0xf1, 0xb9, 0x05] ++ z4) [(5, "R_X86_64_GOTPCREL", "h", -4)]),
        (some "fma", i (.avx .W64 .W128 (.vfnmsub213ss (.xmm .mm9) (.xmm .mm12) (.mem (rip (.sym .got "h")))))
          ([0xc4, 0x62, 0x19, 0xaf, 0x0d] ++ z4) [(5, "R_X86_64_GOTPCREL", "h", -4)]),
        (some "labeldiff", pLabel ".Ld0"),
        (some "labeldiff", i (o (.bt (.reg .rax) (.imm (.sub (.label ".Ld1") (.label ".Ld0")))))
          [0x48, 0x0f, 0xba, 0xe0, 0x05] []),
        (some "labeldiff", pLabel ".Ld1"),
        (none, i (o (.call (.rel (.sub (.sym .plt "h") .after_current_instruction)) false)) (0xe8 :: z4)
          [(1, plt, "h", -4)]),
        (none, i (o (.lea .rax (rip (.sym .plt "h")))) ([0x48, 0x8d, 0x05] ++ z4) [(3, plt, "h", -4)]),
        (none, i (o (.jmp (.mem (rip (.sym .plt "h"))) false)) ([0xff, 0x25] ++ z4) [(2, plt, "h", -4)]),
        (none, i (o (.jmp (.rel (.sub (.sym .plt "w") .after_current_instruction)) false)) (0xe9 :: z4)
          [(1, plt, "w", -4)]),
        (none, i (o (.jmp (.rel (.sub (.sym .plt "x") .after_current_instruction)) false)) (0xe9 :: z4)
          [(1, plt, "x", -4)])]
  { sections := #[
      (.tdata, #[pLabel "tv", pZero 8]),
      (.text, (cases.filter (keep ·.1)).map (·.2)),
      (.custom ".text.x" SectionName.text.flags, #[pLabel "x", pRet])],
    symbols := #[{ name := "tv", type := .tlsObject, definition := some (.atLabel (.bytes 8)) },
      fn "h" .global .hidden, fn "w" .weak .«protected», fn "x" .global .internal] }

/-- Instructions referring to names that need quotes (issue #56), which `x86_64.printInstr`
prints quoted: a leading `$`, a space, a register's spelling, a digit, non-ASCII, `"` and `\`
inside, a leading `.`; in `(%rip)` operands (with an addend and under `@GOTPCREL`), direct
`call`/`jmp`/`je` targets (under `@PLT` or not), immediates, a `%fs:` address under `@tpoff`, a
base-register displacement and a VEX operand. Bytes and relocations as GNU `as` 2.41 and 2.46
give them (black-box; the same for both). -/
def quotedInstrProgram : Draft x86_64 :=
  let rip (d : ConstExpr) : AddrExpr :=
    { base := some .rip, idx := none, disp := .sub d .after_current_instruction }
  let i (ins : Instr) (bs : List UInt8) (rels : List (Nat × String × String × Int)) : PItem x86_64 :=
    .ready (.instr ins) (.code bs rels)
  let o (op : Operation .W64) := Instr.regular .W64 .W64 op false
  let z4 : List UInt8 := [0, 0, 0, 0]
  let movRip (d : ConstExpr) := o (.mov (.reg .rax) (.regOrMem (.mem (rip d))))
  let fsTpoff : AddrExpr :=
    { base := none, idx := none, disp := .sym .tpoff "t\\u", seg := some .fs }
  let rbxDot : AddrExpr := { base := some (.reg .rbx), idx := none, disp := .label ".dot" }
  { sections := #[(.text, #[
      i (movRip (.label "$1")) ([0x48, 0x8b, 0x05] ++ z4) [(3, "R_X86_64_PC32", "$1", -4)],
      i (movRip (.add (.label "$1") (.int64 8))) ([0x48, 0x8b, 0x05] ++ z4)
        [(3, "R_X86_64_PC32", "$1", 4)],
      i (movRip (.sym .got "$1")) ([0x48, 0x8b, 0x05] ++ z4)
        [(3, "R_X86_64_REX_GOTPCRELX", "$1", -4)],
      i (o (.call (.rel (.sub (.sym .plt "a b") .after_current_instruction)) false)) (0xe8 :: z4)
        [(1, "R_X86_64_PLT32", "a b", -4)],
      i (o (.call (.rel (.sub (.label "a b") .after_current_instruction)) false)) (0xe8 :: z4)
        [(1, "R_X86_64_PLT32", "a b", -4)],
      i (o (.jmp (.rel (.sub (.label "%rax") .after_current_instruction)) false)) (0xe9 :: z4)
        [(1, "R_X86_64_PLT32", "%rax", -4)],
      i (.regular .W64 .W64 (.jcc .e "9") false) ([0x0f, 0x84] ++ z4)
        [(2, "R_X86_64_PLT32", "9", -4)],
      i (o (.mov (.reg .rax) (.imm (.label "é")))) ([0x48, 0xc7, 0xc0] ++ z4)
        [(3, "R_X86_64_32S", "é", 0)],
      i (.regular .W64 .W32 (.mov (.reg .eax) (.imm (.add (.label "q\"x") (.int64 4)))) false)
        (0xb8 :: z4) [(1, "R_X86_64_32", "q\"x", 4)],
      i (o (.mov (.reg .rax) (.regOrMem (.mem fsTpoff)))) ([0x64, 0x48, 0x8b, 0x04, 0x25] ++ z4)
        [(5, "R_X86_64_TPOFF32", "t\\u", 0)],
      i (o (.lea .rcx rbxDot)) ([0x48, 0x8d, 0x8b] ++ z4) [(3, "R_X86_64_32S", ".dot", 0)],
      i (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm1)) (.mem (rip (.label "$1")))))
        ([0xf3, 0x0f, 0x6f, 0x0d] ++ z4) [(4, "R_X86_64_PC32", "$1", -4)]])],
    symbols := #[{ name := "$1" }, { name := "a b" }, { name := "%rax" }, { name := "9" },
      { name := "é" }, { name := "q\"x" }, { name := "t\\u", type := .tlsObject },
      { name := ".dot" }] }

/-- Every character of `nameChars` leading a name and inside one (`c` ++ `"z"`, `"x"` ++ `c` ++
`"y"`), each name an import referred to from a `(%rip)` operand, a direct `call` and, unless it
has `,` or `;` (`quotedNameUnderModifier`), under `@GOTPCREL`. -/
def quotedNamesProgram : Draft x86_64 :=
  let rip (d : ConstExpr) : AddrExpr :=
    { base := some .rip, idx := none, disp := .sub d .after_current_instruction }
  let i (ins : Instr) (bs : List UInt8) (rels : List (Nat × String × String × Int)) : PItem x86_64 :=
    .ready (.instr ins) (.code bs rels)
  let o (op : Operation .W64) := Instr.regular .W64 .W64 op false
  let z4 : List UInt8 := [0, 0, 0, 0]
  let names := nameChars.flatMap fun c => [s!"{c}z", s!"x{c}y"]
  let refs (n : String) : List (PItem x86_64) :=
    [i (o (.mov (.reg .rax) (.regOrMem (.mem (rip (.label n)))))) ([0x48, 0x8b, 0x05] ++ z4)
      [(3, "R_X86_64_PC32", n, -4)],
     i (o (.call (.rel (.sub (.label n) .after_current_instruction)) false)) (0xe8 :: z4)
      [(1, "R_X86_64_PLT32", n, -4)]] ++
    (if n.toList.any (fun c => c == ',' || c == ';') then [] else
      [i (o (.mov (.reg .rcx) (.regOrMem (.mem (rip (.sym .got n)))))) ([0x48, 0x8b, 0x0d] ++ z4)
        [(3, "R_X86_64_REX_GOTPCRELX", n, -4)]])
  { sections := #[(.text, (names.flatMap refs).toArray)],
    symbols := (names.map ({ name := · })).toArray }

/-- The relocation instructions the object writer supports (it must write the object). -/
def relocInstrProgram : Draft x86_64 := relocInstrCases fun t => t != some "labeldiff"

/-- The cases tagged `m` alone, with the supporting symbols. -/
def relocInstrOnly (m : String) : Draft x86_64 := relocInstrCases fun t => t == some "base" || t == some m

/-- The expected line rows of `dwarfProgram` (file, line, address) and its CFA rules (address,
CFA, `%rbp` rule). -/
def dwarfRows : List (String × Nat × Nat) :=
  [("fx.c", 10, 0), ("fx.c", 11, 2), ("fx.c", 12, 3), ("fx.c", 13, 10), ("fy.h", 14, 11),
   ("fy.h", 15, 16), ("fx.c", 16, 21)]
def dwarfCfa : List (Nat × String × String) :=
  [(0, "rsp+8", "u"), (3, "rsp+16", "c-16"), (11, "rsp+8", "c-16")]

/-! ## Driver -/

/-- Assembles and compares one program: `as`'s object, and the object written directly
(`Program.encodeObject`, `tag.lxa.o`), each against the model. With `refusal`, the writer must
instead refuse the program, naming `refusal` and the `as` path (recorded in `tag.lxa.refused`). Returns the error messages and
the counts (of `as`'s object). -/
def runOne (dir : String) (tag : String) (d : Draft x86_64) (fixture : Bool := false)
    (refusal : Option String := none) : IO (Array String × Nat × Nat × Nat) := do
  let f := d.finalize x86Oracle
  if fixture && f.dropped > 0 then
    return (#[s!"{tag}: finalize dropped {f.dropped} deferred words"], 0, 0, 0)
  let errs := f.prog.check
  if !errs.isEmpty then
    return (#[s!"{tag}: checker rejects the generated program: {errs.take 3}"], 0, 0, 0)
  let src := s!"{dir}/{tag}.s"
  let obj := s!"{dir}/{tag}.o"
  let direct := s!"{dir}/{tag}.lxa.o"
  -- Under `LXA_PEEPHOLE`, the program through `check` and `peephole`; those that do not pass
  -- the code-model check (narrow references, which the oracle tests) are left as they are.
  let prog ← peepholeChecked {} f.prog (lenient := true)
  IO.FS.writeFile src (prog.print f.opts)
  CommentProbe.hook s!"{dir}/{tag}" prog f.opts
  let (rc, _, err) ← run "as" #["--64", "--fatal-warnings", src, "-o", obj]
  if rc != 0 then return (#[s!"{tag}: as fails ({src}):\n{err}"], 0, 0, 0)
  let (msgs, counts) ← checkObj x86Oracle tag src obj f
  let has (e m : String) : Bool := (e.splitOn m).length > 1
  match prog.encodeObject { featureAnd := f.opts.featureAnd } with
  | .error e =>
    -- Only an expected refusal (`refusal`: the message names it and the `as` path) is
    -- recorded, in `tag.lxa.refused`, which tests/elf/compare.py counts; anything else fails.
    if let some m := refusal then
      if has e m && has e "use the `as` path" then
        IO.FS.writeFile s!"{dir}/{tag}.lxa.refused" (e ++ "\n")
        return (msgs, counts)
    return (msgs.push s!"{tag}: the object writer fails: {e}", counts)
  | .ok b =>
    if let some m := refusal then
      return (msgs.push s!"{tag}: the object writer accepts it, but should refuse {m}", counts)
    IO.FS.writeBinFile direct b
  let (dmsgs, _) ← checkObj x86Oracle tag src direct f
  return (msgs ++ dmsgs, counts)

/-- `readelf --debug-dump=decodedline,frames-interp` of the assembled `dwarfProgram` against
`dwarfRows` and `dwarfCfa`. -/
def checkDwarf (obj : String) : IO (Array String) := do
  let (rc, out, err) ← run "readelf" #["-wL", obj]
  if rc != 0 || !err.isEmpty then return #[s!"dwarf: readelf -wL fails: {err}"]
  -- Rows: file, line, address (`0` or `0x…`), [view], stmt flag.
  let rows := (out.splitOn "\n").filterMap fun ln =>
    match words ln with
    | f :: l :: a :: _ =>
      if f == "fx.c" || f == "fy.h" then
        match l.toNat?, hexVal (if a.startsWith "0x" then sdrop a 2 else a) with
        | some l, some a => some (f, l, a)
        | _, _ => none
      else none
    | _ => none
  let mut msgs := #[]
  if rows != dwarfRows then msgs := msgs.push s!"dwarf: line rows {rows}, expected {dwarfRows}"
  let (rc, out, err) ← run "readelf" #["-wF", obj]
  if rc != 0 || !err.isEmpty then return msgs.push s!"dwarf: readelf -wF fails: {err}"
  -- The FDE's table (after the CIE's): a header `LOC CFA <regs…>`, then one row per address.
  let lines := ((out.splitOn "\n").map words).dropWhile (!·.contains "FDE")
  let some hdr := lines.find? (·.head? == some "LOC") | return msgs.push "dwarf: no CFA table"
  let rbp := hdr.idxOf "rbp"
  let cfa := lines.filterMap fun ws =>
    match ws with
    | a :: c :: _ =>
      if a.length == 16 then (hexVal a).map fun a => (a, c, ws.getD rbp "u") else none
    | _ => none
  if cfa != dwarfCfa then msgs := msgs.push s!"dwarf: CFA rules {cfa}, expected {dwarfCfa}"
  if !out.contains "pc=0000000000000000..0000000000000016" then
    msgs := msgs.push "dwarf: FDE does not cover the function (0..0x16)"
  return msgs

def main (args : List String) : IO UInt32 := do
  let mode := args[0]?.getD "quick"
  let seed := (args[1]?.bind String.toNat?).getD 20261212
  let dir ← match args[2]? with
    | some d => pure d
    | none => do
      let d := "tmp-tests/data-oracle"
      IO.FS.createDirAll d
      pure d
  let n := if mode == "large" then 5000 else 200
  let fixed : List (String × Draft x86_64) :=
    [("combos", comboProgram), ("strings", stringProgram), ("names", nameProgram),
     ("addr", addrProgram), ("tlsimport", tlsImportProgram), ("relocinstr", relocInstrProgram),
     ("relocinstr-adcx", relocInstrOnly "adcx"), ("relocinstr-rorx", relocInstrOnly "rorx"),
     ("relocinstr-sse", relocInstrOnly "sse"), ("relocinstr-fma", relocInstrOnly "fma"),
     ("quotedinstr", quotedInstrProgram), ("quotednames", quotedNamesProgram),
     ("comm", commProgram)]
  -- The instructions the object writer refuses (the encoder has no label differences): `as`'s
  -- object is checked, and the writer must refuse exactly that instruction.
  let refusedFixtures : List (String × Draft x86_64 × String) :=
    [("relocinstr-labeldiff", relocInstrOnly "labeldiff", "unsupported expression")]
  let random := (List.range n).map fun i =>
    (s!"r{i}", randomDraft x86Oracle (UInt64.ofNat (seed * 1000003 + i)))
  -- Printing options. `u…`: the first quarter of the random programs and the fixtures with
  -- symbols, with the declarations at their first use (the same model: only the order of `as`'s
  -- symbol table may change). `a…`: programs of their own, with alignments that take the
  -- assembler's fill (and data between functions) and, at random, the declarations at their
  -- first use. The writer follows `as` 2.46's fill, so these need `as` 2.46 or later.
  let du (d : Draft x86_64) : Draft x86_64 := { d with opts := { d.opts with declsAtUse := true } }
  let declsAtUse := [("u-combos", du comboProgram), ("u-names", du nameProgram),
      ("u-tlsimport", du tlsImportProgram), ("u-relocinstr", du relocInstrProgram),
      ("u-quotedinstr", du quotedInstrProgram), ("u-comm", du commProgram)] ++
    (random.take (n / 4)).map fun (t, d) => (s!"u-{t}", du d)
  let asNew := (← asVersion).any fun (a, b) => a > 2 || (a == 2 && b ≥ 46)
  let asFill := if !asNew then [] else (List.range (n / 4)).map fun i =>
    (s!"a{i}", randomDraft x86Oracle (UInt64.ofNat (seed * 1000003 + 500009 + i)) (printOpts := true))
  unless asNew do
    IO.println "data-oracle: `as` is older than 2.46 (or its version is unknown): the \
      assembler-fill programs are not checked (the writer follows 2.46's fill)"
  unless asFill.isEmpty ||
      asFill.any (fun (_, d) => d.sections.any fun (_, ps) => ps.any fun p =>
        match p with
        | .ready (Item.align _ .assembler) _ => true
        | _ => false) do
    IO.eprintln "FAIL the assembler-fill programs have no assembler-fill alignment"
    return 1
  let mut failures := 0
  -- The all-bytes fixture must go through the `.ascii` escape path.
  unless (Print.byteLines ⟨allAscii.toArray⟩).all (·.startsWith "\t.ascii ") do
    IO.eprintln "FAIL the all-bytes fixture is not printed with .ascii"
    failures := failures + 1
  let mut totals := (0, 0, 0)
  -- Line rows and CFA rules of an assembled function.
  let (msgs, _) ← runOne dir "dwarf" dwarfProgram (fixture := true)
  let msgs ← if msgs.isEmpty then checkDwarf s!"{dir}/dwarf.o" else pure msgs
  let msgs ← if msgs.isEmpty then checkDwarf s!"{dir}/dwarf.lxa.o" else pure msgs
  if !msgs.isEmpty then
    failures := failures + 1
    for msg in msgs.toList do IO.eprintln s!"FAIL {msg}"
  for (tag, d, m) in refusedFixtures do
    let (msgs, ns, nsy, nr) ← runOne dir tag d (fixture := true) (refusal := some m)
    totals := (totals.1 + ns, totals.2.1 + nsy, totals.2.2 + nr)
    if !msgs.isEmpty then
      failures := failures + 1
      for msg in msgs.toList.take 10 do IO.eprintln s!"FAIL {msg}"
  for ((tag, d), k) in (fixed ++ random ++ declsAtUse ++ asFill).zipIdx do
    let (msgs, ns, nsy, nr) ← runOne dir tag d (fixture := k < fixed.length)
    totals := (totals.1 + ns, totals.2.1 + nsy, totals.2.2 + nr)
    if !msgs.isEmpty then
      failures := failures + 1
      for msg in msgs.toList.take 10 do IO.eprintln s!"FAIL {msg}"
  let progs := fixed.length + refusedFixtures.length + n + 1 + declsAtUse.length + asFill.length
  IO.println s!"data-oracle ({mode}, seed {seed}): {progs} programs, {totals.1} sections, \
    {totals.2.1} symbols, {totals.2.2} relocations checked, {failures} failing programs"
  return if failures == 0 then 0 else 1
