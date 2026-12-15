/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Program.X86
import VerifiedAsm.Program.Check
import X86Asm.Interface
import X86Asm.Elf.Object
import CommentProbe

/-!
# The data oracle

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

open X86Asm VerifiedAsm Names

instance : Inhabited SymModifier := ⟨.got⟩

/-! ## Random numbers (SplitMix64) -/

abbrev Gen := StateM UInt64

def next : Gen UInt64 := do
  let s := (← get) + 0x9e3779b97f4a7c15
  set s
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  return z ^^^ (z >>> 31)

/-- Uniform in `[0, n)` (`0` when `n = 0`). -/
def below (n : Nat) : Gen Nat := do
  if n == 0 then return 0
  return (← next).toNat % n

def chance (num den : Nat) : Gen Bool := return (← below den) < num

def pick {α} [Inhabited α] (xs : List α) : Gen α := do return xs[← below xs.length]!

/-! ## Expected contents -/

/-- What the oracle expects an item to assemble to. -/
inductive Exp where
  | bytes (bs : List UInt8)
  | align (k : Nat) (fill : AlignFill)
  | label (l : String)
  /-- A data word: `kind` is `abs` (`sym + a`), `pc` (`sym + a - .`), `diff` (`l1 - l2`), or a
  constant. -/
  | absW (n : Nat) (sym : String) (a : Int)
  | pcW (n : Nat) (sym : String) (a : Int)
  | diffW (n : Nat) (l1 l2 : String)
  /-- `sym@m + a`: a relocation of the modifier's type. -/
  | modW (n : Nat) (m : SymModifier) (sym : String) (a : Int)
  /-- An instruction's bytes (relocated fields zero) and its relocations: offset in the
  instruction, type, symbol, addend. -/
  | code (bs : List UInt8) (rels : List (Nat × String × String × Int))
  | nothing
  deriving Inhabited

/-- Little-endian bytes of `v` modulo `2 ^ (8 n)`, computed with shifts (independently of
`Item.leBytes`). -/
def expectLE (n : Nat) (v : Int) : List UInt8 :=
  (List.range n).map fun i => (UInt8.ofNat ((v >>> (8 * i)) % 256).toNat)

/-- A pre-item: an item with its expectation, or a data word whose target is chosen once all
labels are known (`pick` indexes the candidate list). -/
inductive PItem where
  | ready (it : Item) (e : Exp)
  | abs (n pick : Nat) (a : Int)
  | pc (n pick : Nat) (a : Int)
  | diff (n pick1 pick2 : Nat)
  /-- `sym@m + a`, the symbol picked among symbol-table entries (TLS ones for TLS modifiers). -/
  | modW (n : Nat) (m : SymModifier) (pick : Nat) (a : Int)
  deriving Inhabited

def instrItem (op : Operation .W64) : Item := .instr (.regular .W64 .W64 op false)

def pRet : PItem := .ready (instrItem .ret) (.bytes [0xc3])
def pNop : PItem := .ready (instrItem (.nop 1)) (.bytes [0x90])
def pEndbr : PItem := .ready (instrItem .endbr64) (.bytes [0xf3, 0x0f, 0x1e, 0xfa])
def pLabel (l : String) : PItem := .ready (Item.label l) (.label l)
def pAlign (k : Nat) (fill : AlignFill := .explicit) : PItem :=
  .ready (Item.align k fill) (Exp.align k fill)
def pZero (n : Nat) : PItem := .ready (Item.zero n) (.bytes (List.replicate n 0))
def pBytes (bs : List UInt8) : PItem := .ready (Item.bytes ⟨bs.toArray⟩) (.bytes bs)
def pInt (n : Nat) (v : Int) : PItem :=
  match (Item.int? n v : Option Item) with
  | some it => .ready it (.bytes (expectLE n v))
  -- A rejected valid value must fail the comparison, so the expectation stays.
  | none => .ready (Item.zero 0) (.bytes (expectLE n v))
def pConstWord (n : Nat) (v : Int64) : PItem :=
  .ready (Item.kraken (.word n (.int64 v))) (.bytes (expectLE n v.toInt))
def pCfi (c : CfiDirective) : PItem := .ready (.cfi c) .nothing
def pLoc (f l c : Nat) : PItem := .ready (.loc f l c) .nothing

/-! ## Generated programs -/

structure Draft where
  sections : Array (SectionName × Array PItem) := #[]
  symbols : Array Symbol := #[]
  files : List String := []
  opts : PrintOptions := {}

/-- The item size of a pre-item, when known without layout (for object sizes). -/
def PItem.size : PItem → Nat
  | .ready _ (.bytes bs) | .ready _ (.code bs _) => bs.length
  | .abs n .. | .pc n .. | .diff n .. | .modW n .. => n
  | _ => 0

/-- Interesting values for an integer of `n` bytes. -/
def intValue (n : Nat) : Gen Int := do
  let b := 8 * n
  let r := (← next).toNat % 2 ^ b
  pick [0, 1, -1, 2 ^ (b - 1) - 1, -(2 ^ (b - 1)), 2 ^ b - 1, 2 ^ (b - 1), (r : Int),
    (r : Int) - 2 ^ (b - 1)]

/-- Characters for weird names: printable ASCII and a few multi-byte UTF-8 characters. -/
def nameChars : List Char :=
  ((List.range 95).map (fun i => Char.ofNat (32 + i))).filter (· != '@') ++ ['é', '€', 'ß', '😀', 'λ']

/-- A symbol name, unique through the index; weird (quoted) with some probability. -/
def genName (idx : Nat) : Gen String := do
  if ← chance 1 2 then return s!"s{idx}"
  let len ← below 12
  let mut s := ""
  for _ in [0:len] do s := s.push (← pick nameChars)
  -- No leading or trailing space and no `.L` prefix; the index makes the name unique and keeps
  -- it apart from section names.
  return "x" ++ s ++ s!"#{idx}"

/-- Random bytes, biased towards printable text when `text`. -/
def genBytes (len : Nat) (text : Bool) : Gen (List UInt8) := do
  let mut out := #[]
  for _ in [0:len] do
    let b ← if text && (← chance 3 4) then (return (32 + (← below 95)).toUInt8)
      else (return (← below 256).toUInt8)
    out := out.push b
  return out.toList

/-- One data item for a progbits data section (`tls`: no references, as in `.tdata`). -/
def genDataItem : Gen PItem := do
  match ← below 12 with
  | 0 | 1 => let n ← pick [1, 2, 4, 8]; return pInt n (← intValue n)
  | 2 =>
    let b := (← next).toUInt32
    return .ready (Item.float32Bits b) (.bytes (expectLE 4 b.toNat))
  | 3 =>
    let b ← next
    return .ready (Item.float64Bits b) (.bytes (expectLE 8 b.toNat))
  | 4 => return pBytes (← genBytes (← below 40) (← chance 1 2))
  | 5 =>
    let s ← genBytes (← below 30) true
    return pBytes (s ++ [0])
  | 6 => return pZero (← below 20)
  | 7 => return .abs (← pick [1, 2, 4, 8]) (← below 1000) ((← below 17 : Nat) - 8 : Int)
  | 8 => return .pc (← pick [4, 8]) (← below 1000) ((← below 17 : Nat) - 8 : Int)
  | 9 => return .diff (← pick [4, 8]) (← below 1000) (← below 1000)
  | 10 =>
    let m ← pick [SymModifier.got, .gottpoff, .tlsgd, .tlsld, .tpoff, .dtpoff]
    let n ← if m.pcRelative then pure 4 else pick [4, 8]
    return .modW n m (← below 1000) ((← below 17 : Nat) - 8 : Int)
  | _ => let n ← pick [1, 2, 4, 8]; return pConstWord n (Int64.ofInt (← intValue n))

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

structure St where
  draft : Draft := {}
  nextSym : Nat := 0
  nextFn : Nat := 0
  /-- The printing-options programs (`a…`): alignments take the assembler's fill at random,
  code sections get data between functions, and the declarations are printed at their first
  use at random. Off, the generator draws exactly what it did before these existed. -/
  printOpts : Bool := false

abbrev GenP := StateT St Gen

def liftG {α} (g : Gen α) : GenP α := fun s => do return (← g, s)

def addSym (s : Symbol) : GenP Unit :=
  modify fun st => { st with draft := { st.draft with symbols := st.draft.symbols.push s } }

def freshName : GenP String := do
  let st ← get
  set { st with nextSym := st.nextSym + 1 }
  liftG (genName st.nextSym)

def freshGen : GenP LabelGen := do
  let st ← get
  set { st with nextFn := st.nextFn + 1 }
  return LabelGen.forFunction st.nextFn

/-- A random binding and visibility (local symbols have default visibility). -/
def genBindVis : Gen (Binding × Visibility) := do
  let b ← pick [Binding.«local», .global, .weak]
  let v ← if b == .«local» then pure .default else pick [Visibility.default, .protected, .hidden, .internal]
  return (b, v)

/-- Pre-items of one fragment of section `s`. -/
def genFragment (s : SectionName) : GenP (Array PItem) := do
  let mut out := #[]
  let mut g ← freshGen
  let count ← liftG (below 6)
  let cfi := s.isCode && (← liftG (chance 1 2))
  if cfi then out := out.push (pCfi .startproc)
  for _ in [0:count] do
    -- Code alignments up to 256 bytes: `as`'s own padding would put jumps in the larger ones.
    let k ← liftG (below (if s.isCode then 9 else 6))
    let k := if s.flags.merge then min k (Nat.log2 s.flags.entsize) else k
    let aligned ← liftG (chance 1 2)
    if aligned then
      -- (Nested `if`s: a `←` inside `&&` would run whatever the mode, and change the draws.)
      let fill ← if (← get).printOpts then
          (do if ← liftG (chance 1 2) then pure AlignFill.assembler else pure .explicit)
        else pure .explicit
      out := out.push (pAlign k fill)
    let (b, v) ← liftG genBindVis
    let name ← freshName
    if s.isCode then
      let (endL, g') := g.fresh
      g := g'
      out := out.push (pLabel name)
      if ← liftG (chance 1 2) then out := out.push pEndbr
      for _ in [0:← liftG (below 4)] do out := out.push pNop
      if ← liftG (chance 1 2) then
        let n := (← liftG (below 9)) + 1
        out := out.push (.ready (instrItem (.nop n)) (.bytes (sdmNop n)))
      if ← liftG (chance 1 3) then out := out.push (pLoc 1 ((← liftG (below 999)) + 1) (← liftG (below 80)))
      out := out.push pRet
      out := out.push (pLabel endL)
      -- Data after the function, so that the next alignment follows data.
      if (← get).printOpts then
        if ← liftG (chance 1 3) then
          if ← liftG (chance 1 2) then out := out.push (pZero ((← liftG (below 3)) + 1))
          else out := out.push (pBytes (← liftG (genBytes ((← liftG (below 5)) + 1) false)))
      let ty ← liftG (pick [SymType.function, .notype])
      addSym { name, binding := b, visibility := v, type := ty,
               definition := some (.atLabel (.untilLabel endL) (if aligned then k else 0)) }
      if ← liftG (chance 1 4) then out := out.push (.abs 8 (← liftG (below 1000)) 0)
    else
      let body : Array PItem ← if s.isNobits then pure #[pZero (← liftG (below 40))]
        else if s.flags.merge then
          let e := s.flags.entsize
          if s.flags.strings then
            -- Strings of `e`-byte units, ending in a zero unit.
            let units ← liftG (below 8)
            let bs ← liftG (genBytes (units * e) true)
            pure #[pBytes (bs.map (fun b => if b == 0 then 1 else b) ++ List.replicate e 0)]
          else pure #[pBytes (← liftG (genBytes e false))]
        else do
          let mut items := #[]
          for _ in [0:(← liftG (below 4)) + 1] do
            let it ← liftG genDataItem
            -- No relocations in TLS data.
            let it := if s.isTls then match it with
              | .abs .. | .pc .. | .modW .. => pInt 4 7 | i => i else it
            items := items.push it
          pure items
      let size := (body.toList.map PItem.size).sum
      if ← liftG (chance 1 5) then
        -- A local label instead of a symbol.
        let (l, g') := g.fresh
        g := g'
        out := out.push (pLabel l) ++ body
      else
        let ty : SymType ← if s.isTls then pure .tlsObject else liftG (pick [.object, .notype])
        out := out.push (pLabel name) ++ body
        let sz ← if ← liftG (chance 1 6) then liftG (below (size + 1)) else pure size
        addSym { name, binding := b, visibility := v, type := ty,
                 definition := some (.atLabel (.bytes sz) (if aligned then k else 0)) }
  if cfi then out := out.push (pCfi (.defCfaOffset 16)) |>.push (pCfi .endproc)
  return out

/-- Custom section kinds (flags), all valid. -/
def customFlags : List SectionFlags :=
  [{}, { write := true }, { write := true, exec := true }, { exec := true },
   { merge := true, entsize := 4 }, { merge := true, strings := true, entsize := 2 },
   { write := true, tls := true }, { write := true, tls := true, nobits := true },
   { write := true, nobits := true }, { alloc := false }, { alloc := false, write := true },
   { alloc := false, merge := true, strings := true, entsize := 1 }]

def customNames : List String := [".c.sec", "my  sec", ".text.hot", "q\"s,1", "-dash.2", ".x\\y", "_c-3"]

/-- A random program. -/
def genProgram : GenP Unit := do
  -- A per-program assignment of flags to custom names, so repeated names agree.
  let mut customs : Array SectionName := #[]
  for n in customNames do
    -- `.text.…` names must have the code flags.
    let f ← if n.startsWith ".text." then pure { exec := true } else liftG (pick customFlags)
    customs := customs.push (.custom n f)
  let kinds := [SectionName.text, .data, .rodata, .rodataStr, .rodataCst8, .rodataCst16, .bss,
    .tdata, .tbss] ++ customs.toList
  let nfrag ← liftG (below 8)
  let mut secs := #[]
  for _ in [0:nfrag + 1] do
    let s ← liftG (pick kinds)
    secs := secs.push (s, ← genFragment s)
  -- Common and undefined symbols.
  for _ in [0:← liftG (below 4)] do
    let name ← freshName
    let local_ ← liftG (chance 1 3)
    let vis ← if local_ then pure .default else liftG (pick [Visibility.default, .hidden, .protected, .internal])
    let size := (← liftG (below 64)) + 1
    let align := 2 ^ (← liftG (below 7))
    addSym { name, binding := if local_ then .«local» else .global, visibility := vis,
             type := .object, definition := some (.common size align) }
  for _ in [0:← liftG (below 5)] do
    let name ← freshName
    let (b, v) ← liftG genBindVis
    addSym { name, binding := if b == .«local» then .global else b, visibility := v,
             type := ← liftG (pick [.notype, .function, .object, .tlsObject]) }
  let cet ← liftG (chance 1 2)
  let declsAtUse ← if (← get).printOpts then liftG (chance 1 2) else pure false
  modify fun st =>
    { st with draft := { st.draft with sections := secs, files := ["gen.c"],
                                       opts := { cet, declsAtUse } } }

/-! ## Boundary programs -/

/-- Every binding × visibility × type combination, in its section kind. -/
def comboProgram : Draft := Id.run do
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
  return { sections := secs, symbols := syms, files := [], opts := { cet := true } }

/-- `.comm` items (`Item.comm`): common symbols placed in code, data, `.bss` (between an
alignment and the label it aligns) and a mergeable section, in another order than the symbol
table's, and two left unplaced; data words refer to each, so the local ones' places in `.bss`
(`as` allocates them in the order of their `.comm` directives) are checked through the
relocations as well as the symbols. -/
def commProgram : Draft :=
  let pComm (l : String) : PItem := .ready (Item.comm l) .nothing
  let word (l : String) : PItem := .ready (Item.symAbs 8 l 0) (.absW 8 l 0)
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
def stringProgram : Draft :=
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
        pConstWord 8 Int64.minValue, pConstWord 4 (-1), pConstWord 2 65535, pConstWord 1 (-128)]),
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
    files := ["str\"ing\\s.c"], opts := { cet := true } }

/-- Unusual symbol and section names. -/
def nameProgram : Draft :=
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
def dwarfProgram : Draft :=
  let push : PItem := .ready (instrItem (.push (.regOrMem (.reg .rbp)))) (.bytes [0x55])
  let pop : PItem := .ready (instrItem (.pop (.reg .rbp))) (.bytes [0x5d])
  let nop (n : Nat) (bs : List UInt8) : PItem := .ready (instrItem (.nop n)) (.bytes bs)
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
def addrProgram : Draft :=
  let rbx : AddrExpr := { base := some (.reg .rbx), idx := none }
  let sib : AddrExpr := { base := some (.reg .rbx), idx := some ⟨.rcx, .W32⟩, disp := .int64 8 }
  let rip : AddrExpr := { base := some .rip, idx := none }
  let abs : AddrExpr := { base := none, idx := none, disp := .int64 16 }
  let both (mk : Width → Instr) (bs : List UInt8) : List PItem :=
    [.ready (.instr (mk .W64)) (.bytes bs), .ready (.instr (mk .W32)) (.bytes (0x67 :: bs))]
  let ins : List PItem :=
    both (fun aw => .regular aw .W64 (.mov (.reg .rax) (.regOrMem (.mem rbx))) false) [0x48, 0x8b, 0x03] ++
    both (fun aw => .regular aw .W32 (.mov (.reg .eax) (.regOrMem (.mem sib))) false)
      [0x8b, 0x44, 0x8b, 0x08] ++
    both (fun aw => .regular aw .W64 (.mov (.reg .rax) (.regOrMem (.mem rip))) false)
      [0x48, 0x8b, 0x05, 0, 0, 0, 0] ++
    both (fun aw => .regular aw .W64 (.mov (.reg .rcx) (.regOrMem (.mem abs))) false)
      [0x48, 0x8b, 0x0c, 0x25, 0x10, 0, 0, 0] ++
    both (fun aw => .regular aw .W64 (.lea .rax rbx) false) [0x48, 0x8d, 0x03] ++
    both (fun aw => .regular aw .W64 .ret false) [0xc3] ++
    [.ready (.instr (.regular .W64 .W64 (.jrcxz ".Lj64") false)) (.bytes [0xe3, 0x00]), pLabel ".Lj64",
     .ready (.instr (.regular .W32 .W64 (.jrcxz ".Lj32") false)) (.bytes [0x67, 0xe3, 0x00]),
     pLabel ".Lj32"]
  { sections := #[(.text, ins.toArray)] }

/-- Imported thread-local symbols: TLS relocations against them, and their `TLS UND` entries
(the weak one, unreferenced, is dropped). `utls` is a global import nothing refers to: `as`
infers `STT_TLS` for referenced imports, so only its `TLS` type depends on the
`.type …, @tls_object` declaration alone. The targets are explicit (no candidate pool), so each
relocation is expected whatever `Draft.finalize` picks. -/
def tlsImportProgram : Draft :=
  let w (n : Nat) (m : SymModifier) (t : String) (a : Int) : PItem :=
    .ready (Item.symModified n m t (Int64.ofInt a)) (.modW n m t a)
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
def relocInstrCases (keep : Option String → Bool) : Draft :=
  let rax : AddrExpr := { base := some (.reg .rax), idx := none }
  let rbx : AddrExpr := { base := some (.reg .rbx), idx := none }
  let rip (d : ConstExpr) : AddrExpr :=
    { base := some .rip, idx := none, disp := .sub d .after_current_instruction }
  let i (ins : Instr) (bs : List UInt8) (rels : List (Nat × String × String × Int)) : PItem :=
    .ready (.instr ins) (.code bs rels)
  let o (op : Operation .W64) := Instr.regular .W64 .W64 op false
  let z4 : List UInt8 := [0, 0, 0, 0]
  let tp := "R_X86_64_TPOFF32"
  let plt := "R_X86_64_PLT32"
  let fn (n : String) (b : Binding) (v : Visibility) : Symbol :=
    { name := n, binding := b, visibility := v, type := .function,
      definition := some (.atLabel (.bytes 1)) }
  let cases : Array (Option String × PItem) := #[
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
def quotedInstrProgram : Draft :=
  let rip (d : ConstExpr) : AddrExpr :=
    { base := some .rip, idx := none, disp := .sub d .after_current_instruction }
  let i (ins : Instr) (bs : List UInt8) (rels : List (Nat × String × String × Int)) : PItem :=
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
def quotedNamesProgram : Draft :=
  let rip (d : ConstExpr) : AddrExpr :=
    { base := some .rip, idx := none, disp := .sub d .after_current_instruction }
  let i (ins : Instr) (bs : List UInt8) (rels : List (Nat × String × String × Int)) : PItem :=
    .ready (.instr ins) (.code bs rels)
  let o (op : Operation .W64) := Instr.regular .W64 .W64 op false
  let z4 : List UInt8 := [0, 0, 0, 0]
  let names := nameChars.flatMap fun c => [s!"{c}z", s!"x{c}y"]
  let refs (n : String) : List PItem :=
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
def relocInstrProgram : Draft := relocInstrCases fun t => t != some "labeldiff"

/-- The cases tagged `m` alone, with the supporting symbols. -/
def relocInstrOnly (m : String) : Draft := relocInstrCases fun t => t == some "base" || t == some m

/-- The expected line rows of `dwarfProgram` (file, line, address) and its CFA rules (address,
CFA, `%rbp` rule). -/
def dwarfRows : List (String × Nat × Nat) :=
  [("fx.c", 10, 0), ("fx.c", 11, 2), ("fx.c", 12, 3), ("fx.c", 13, 10), ("fy.h", 14, 11),
   ("fy.h", 15, 16), ("fx.c", 16, 21)]
def dwarfCfa : List (Nat × String × String) :=
  [(0, "rsp+8", "u"), (3, "rsp+16", "c-16"), (11, "rsp+8", "c-16")]

/-! ## Finalising: resolving word targets -/

/-- Finalised program, with its expectation per item. -/
structure Final where
  prog : X86Asm.Program
  exps : List (SectionName × List Exp)
  opts : PrintOptions
  /-- Deferred words left out for want of a candidate target (none in the fixtures). -/
  dropped : Nat := 0

def Draft.finalize (d : Draft) : Final := Id.run do
  -- Label → section, for candidate targets.
  let labelSecs := d.sections.toList.flatMap fun (s, ps) => ps.toList.filterMap fun
    | .ready _ (.label l) => some (l, s)
    | _ => none
  let isTlsLabel (l : String) := labelSecs.any fun (l', s) => l' == l && s.isTls
  let defined := labelSecs.map (·.1)
  let extra := d.symbols.toList.filterMap fun s =>
    if (s.definition.isNone && s.type != .tlsObject) ||
      (match s.definition with | some (.common ..) => true | _ => false)
    then some s.name else none
  let cands := (defined.filter (!isTlsLabel ·)) ++ extra
  let candsArr := cands.toArray
  let target (i : Nat) : Option String := candsArr[i % candsArr.size]?
  -- Symbol-table entries, for modifiers: TLS symbols (defined in TLS sections, or imported) for
  -- the TLS modifiers, others otherwise. Only plain names are accepted under modifiers.
  let isTlsSym (s : Symbol) := (s.definition.isSome && isTlsLabel s.name) ||
    (s.definition.isNone && s.type == .tlsObject)
  let tlsSyms := (d.symbols.toList.filter fun s =>
    isTlsSym s && Names.isPlain s.name).map (·.name) |>.toArray
  let otherSyms := (d.symbols.toList.filter fun s =>
    !isTlsSym s && Names.isPlain s.name).map (·.name) |>.toArray
  let mut secs := #[]
  let mut exps := #[]
  let mut dropped := 0
  for (s, ps) in d.sections do
    let here := (labelSecs.filter (·.2 == s)).map (·.1) |>.toArray
    let mut items := #[]
    let mut es := #[]
    for p in ps do
      match p with
      | .ready it e =>
        items := items.push it
        -- An instruction's bytes are code (`Exp.code`), for the assembler's fill.
        es := es.push (match it, e with
          | .kraken (.instr _), .bytes bs => .code bs []
          | _, e => e)
      | .abs n i a =>
        match target i with
        | some t => items := items.push (.kraken (.word n (.add (.label t) (.int64 (Int64.ofInt a)))))
                    es := es.push (.absW n t a)
        | none => dropped := dropped + 1
      | .pc n i a =>
        match target i with
        | some t => items := items.push (.kraken (.word n (.sub (.add (.label t) (.int64 (Int64.ofInt a))) .before_current_instruction)))
                    es := es.push (.pcW n t a)
        | none => dropped := dropped + 1
      | .diff n i j =>
        match here[i % here.size]?, here[j % here.size]? with
        | some l1, some l2 => items := items.push (.kraken (.word n (.sub (.label l1) (.label l2))))
                              es := es.push (.diffW n l1 l2)
        | _, _ => dropped := dropped + 1
      | .modW n m i a =>
        let pool := if m == .got || m == .plt then otherSyms else tlsSyms
        match pool[i % pool.size]? with
        | some t => items := items.push (Item.symModified n m t (Int64.ofInt a))
                    es := es.push (.modW n m t a)
        | none => dropped := dropped + 1
    secs := secs.push ({ name := s, items := items.toList } : Section)
    exps := exps.push (s, es.toList)
  return { prog := { sections := secs.toList, symbols := d.symbols.toList, files := d.files },
           exps := exps.toList, opts := d.opts, dropped }

/-! ## The layout model -/

/-- A byte of expected contents; `none` is a byte the comparison skips (resolved words, checked
separately). -/
abbrev EByte := Option UInt8

structure ESec where
  name : String
  sec : SectionName
  bytes : Array EByte := #[]
  log2Align : Nat := 0
  /-- Whether the last item that emitted anything was data rather than an instruction. -/
  afterData : Bool := false
  deriving Inhabited

/-- A relocation target, normalised. -/
inductive RelTarget where
  | sym (name : String)
  | loc (sec : String) (off : Int)
  deriving DecidableEq, Repr, Inhabited

structure ERel where
  sec : String
  offset : Nat
  type : String
  target : RelTarget
  addend : Int
  deriving DecidableEq, Repr, Inhabited

structure Model where
  secs : Array ESec := #[]
  labels : Std.HashMap String (String × Nat) := {}
  relocs : Array ERel := #[]

def relocType (pc : Bool) (n : Nat) : String :=
  (if pc then "R_X86_64_PC" else "R_X86_64_") ++ toString (8 * n)

/-- The relocation `as` emits for `sym@m` in an `n`-byte data word. -/
def modRelocType (m : SymModifier) (n : Nat) : String :=
  match m with
  | .got => "R_X86_64_GOTPCREL" | .plt => "R_X86_64_PLT32" | .gottpoff => "R_X86_64_GOTTPOFF"
  | .tlsgd => "R_X86_64_TLSGD" | .tlsld => "R_X86_64_TLSLD"
  | .tpoff => if n == 8 then "R_X86_64_TPOFF64" else "R_X86_64_TPOFF32"
  | .dtpoff => if n == 8 then "R_X86_64_DTPOFF64" else "R_X86_64_DTPOFF32"

def Model.secIdx (m : Model) (name : String) : Option Nat :=
  m.secs.findIdx? (·.name == name)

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

/-- Lays the finalised program out: section offsets, labels and contents (words still zero). -/
def layout (f : Final) : Model := Id.run do
  let mut m : Model := {}
  for (s, es) in f.exps do
    if (m.secIdx s.name).isNone then
      m := { m with secs := m.secs.push { name := s.name, sec := s } }
    let idx := (m.secIdx s.name).getD 0
    let mut e := m.secs[idx]!
    for x in es do
      match x with
      | .bytes bs =>
        e := { e with bytes := e.bytes ++ bs.toArray.map some, afterData := e.afterData || !bs.isEmpty }
      | .code bs _ => e := { e with bytes := e.bytes ++ bs.toArray.map some, afterData := false }
      | Exp.align k fill =>
        let pad := (2 ^ k - e.bytes.size % 2 ^ k) % 2 ^ k
        let fill : Array EByte := if s.isCode then
            (match fill with
              | .explicit => codePad e.bytes.size k
              | .assembler => gasFill pad e.afterData).toArray.map some
          else Array.replicate pad (some 0)
        e := { e with bytes := e.bytes ++ fill, log2Align := max e.log2Align k }
      | .label l => m := { m with labels := m.labels.insert l (s.name, e.bytes.size) }
      -- Relocated fields are zero; resolved words are checked separately.
      | .absW n .. | .modW n .. =>
        e := { e with bytes := e.bytes ++ Array.replicate n (some 0), afterData := true }
      | .pcW n .. | .diffW n .. =>
        e := { e with bytes := e.bytes ++ Array.replicate n none, afterData := true }
      | .nothing => pure ()
    m := { m with secs := m.secs.set! idx e }
  return m

/-! ## Reading the tools' output -/

/-! String helpers on character lists. -/
def sdrop (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)
def stake (s : String) (n : Nat) : String := String.ofList (s.toList.take n)
def sdropRight (s : String) (n : Nat) : String := String.ofList (s.toList.take (s.length - n))
def strimLeft (s : String) : String := String.ofList (s.toList.dropWhile (· == ' '))
def strim (s : String) : String :=
  String.ofList ((s.toList.dropWhile (· == ' ')).reverse.dropWhile (· == ' ')).reverse

def hexVal (s : String) : Option Nat :=
  let s := if s.startsWith "0x" then sdrop s 2 else s
  if s.isEmpty then none else
  s.foldl (init := some 0) fun acc c => do
    let a ← acc
    let d ← if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
      else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55) else none
    return a * 16 + d

def words (s : String) : List String := (s.splitOn " ").filter (· != "")

structure ASec where
  idx : Nat
  name : String
  type : String
  flags : String
  entsize : Nat
  size : Nat
  align : Nat
  deriving Repr, Inhabited

/-- The text of the first `k` blank-separated tokens of `s` (after its first character, a
blank), keeping the blanks between them. -/
def prefixTokens (k : Nat) (s : String) : String := Id.run do
  let mut out := ""
  let mut seen := 0
  let mut inTok := false
  for c in (s.toList.drop 1) do
    if c == ' ' then
      if inTok then
        inTok := false
        if seen == k then break
    else if !inTok then
      inTok := true
      seen := seen + 1
    out := out.push c
  return String.ofList (out.toList.reverse.dropWhile (· == ' ')).reverse

/-- `readelf -SW`: fields are read from the right, since names may contain spaces and the flag
column may be empty (the 16-digit address column tells which). -/
def parseSections (out : String) : List ASec :=
  (out.splitOn "\n").filterMap fun line => do
    let line := strimLeft line
    guard (line.startsWith "[")
    let close ← (line.splitOn "]").head?
    let idx ← (strim (sdrop close 1)).toNat?
    let rest := sdrop line (close.length + 1)
    let t := (words rest).toArray
    let n := t.size
    guard (n ≥ 8)
    let al ← t[n-1]?.bind String.toNat?
    let noFlags := (t[n-7]?.map (·.length)) == some 16
    let (flags, es, size, ty, nameEnd) :=
      if noFlags then ("", t[n-4]!, t[n-5]!, t[n-8]!, n - 8)
      else (t[n-4]!, t[n-5]!, t[n-6]!, t[n-9]!, n - 9)
    return { idx, name := prefixTokens nameEnd rest, type := ty, flags,
             entsize := (hexVal es).getD 0, size := (hexVal size).getD 0, align := al }

structure ASym where
  value : Nat
  size : Nat
  type : String
  bind : String
  vis : String
  ndx : String
  name : String
  deriving Repr, Inhabited

/-- Splits off `k` blank-separated fields; the rest starts after the single following blank. -/
def fields (k : Nat) (s : String) : List String × String := Id.run do
  let mut rest := s.toList
  let mut out := #[]
  for _ in [0:k] do
    rest := rest.dropWhile (· == ' ')
    out := out.push (String.ofList (rest.takeWhile (· != ' ')))
    rest := rest.dropWhile (· != ' ')
  return (out.toList, String.ofList (rest.drop 1))

/-- `readelf -sW`. -/
def parseSymbols (out : String) : List ASym :=
  (out.splitOn "\n").filterMap fun line => do
    let (fs, name) := fields 7 line
    let num ← fs[0]?
    guard (num.endsWith ":" && (sdropRight num 1).toNat?.isSome)
    let size ← fs[2]?
    let size ← if size.startsWith "0x" then hexVal size else size.toNat?
    return { value := ← hexVal fs[1]!, size, type := fs[3]!, bind := fs[4]!, vis := fs[5]!,
             ndx := fs[6]!, name }

structure ARel where
  sec : String
  offset : Nat
  type : String
  sym : String
  addend : Int
  deriving Repr, Inhabited

/-- `readelf -rW`: the symbol name and addend are split at the last ` + ` or ` - `. -/
def parseRelocs (out : String) : List ARel := Id.run do
  let mut sec := ""
  let mut rels := #[]
  for line in out.splitOn "\n" do
    if line.startsWith "Relocation section '" then
      let name := ((sdrop line 20).splitOn "' at offset").head!
      sec := if name.startsWith ".rela" then sdrop name 5 else name
      continue
    let (fs, rest) := fields 4 line
    let some off := fs[0]?.bind hexVal | continue
    unless (fs[0]!.length == 16) do continue
    let ty := fs[2]!
    let parts := rest.splitOn " + "
    let partsM := rest.splitOn " - "
    let (sym, addend) :=
      if parts.length ≥ 2 && (partsM.length < 2 || (" + ".intercalate parts.dropLast).length ≥
          (" - ".intercalate partsM.dropLast).length) then
        (" + ".intercalate parts.dropLast, ((hexVal parts.getLast!).getD 0 : Int))
      else if partsM.length ≥ 2 then
        (" - ".intercalate partsM.dropLast, -((hexVal partsM.getLast!).getD 0 : Int))
      else (rest, 0)
    rels := rels.push { sec, offset := off, type := ty, sym, addend }
  return rels.toList

/-- `objdump -s`: section name → bytes. -/
def parseContents (out : String) : List (String × Array UInt8) := Id.run do
  let mut res : Array (String × Array UInt8) := #[]
  for line in out.splitOn "\n" do
    if line.startsWith "Contents of section " && line.endsWith ":" then
      res := res.push (sdropRight (sdrop line 20) 1, #[])
    else if line.startsWith " " && !res.isEmpty then
      let l := sdrop line 1
      let addr := String.ofList (l.toList.takeWhile (· != ' '))
      unless (hexVal addr).isSome do continue
      let hex := (stake (sdrop l (addr.length + 1)) 35).toList.filter (· != ' ')
      let mut bs := res.back!.2
      for i in [0:hex.length / 2] do
        bs := bs.push ((hexVal (String.ofList [hex[2*i]!, hex[2*i+1]!])).getD 0).toUInt8
      res := res.set! (res.size - 1) (res.back!.1, bs)
  return res.toList

/-! ## Comparison -/

/-- The name as `readelf --unicode=hex` displays it. -/
def displayName (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    if c.toNat < 128 then acc.push c
    else acc ++ "<0x" ++ String.join ((String.singleton c).toUTF8.toList.map fun b =>
      (sdrop (Print.hexByte b) 2)) ++ ">"

def flagLetters (f : SectionFlags) : String :=
  (if f.write then "W" else "") ++ (if f.alloc then "A" else "") ++ (if f.exec then "X" else "") ++
  (if f.merge then "M" else "") ++ (if f.strings then "S" else "") ++ (if f.tls then "T" else "")

structure Obj where
  secs : List ASec
  syms : List ASym
  rels : List ARel
  contents : List (String × Array UInt8)
  notes : String

abbrev Check := StateT (Array String) IO

def fail (msg : String) : Check Unit := modify (·.push msg)

def symTypeStr : SymType → String
  | .function => "FUNC" | .object => "OBJECT" | .tlsObject => "TLS" | .notype => "NOTYPE"

def bindStr : Binding → String | .«local» => "LOCAL" | .global => "GLOBAL" | .weak => "WEAK"

def visStr : Visibility → String
  | .default => "DEFAULT" | .protected => "PROTECTED" | .hidden => "HIDDEN" | .internal => "INTERNAL"

/-- Compares the object with the model. Returns counts of checked sections, symbols and
relocations. -/
def compare (f : Final) (m : Model) (o : Obj) : Check (Nat × Nat × Nat) := do
  let secName (ndx : String) : String :=
    match ndx.toNat? with
    | some i => (o.secs.find? (·.idx == i)).map (·.name) |>.getD s!"?{i}"
    | none => ndx
  let secOf (name : String) := o.secs.find? (·.name == name)
  -- Local commons: allocated in `.bss` after its contents, in the order of the `.comm`
  -- directives: those `.comm` items place, in program order, then the others in symbol order.
  let mut bssEnd := ((m.secs.find? (·.name == ".bss")).map (·.bytes.size)).getD 0
  let mut bssAlign := ((m.secs.find? (·.name == ".bss")).map (·.log2Align)).getD 0
  let mut lcomm : Std.HashMap String Nat := {}
  let placed := f.prog.sections.flatMap fun sec => sec.items.filterMap fun
    | .comm l => some l
    | _ => none
  let commOrder := placed.filterMap (fun l => f.prog.symbols.find? (·.name == l)) ++
    f.prog.symbols.filter (fun s => !placed.contains s.name)
  for s in commOrder do
    if let (.«local», some (.common size align)) := (s.binding, s.definition) then
      bssEnd := (bssEnd + align - 1) / align * align
      lcomm := lcomm.insert s.name bssEnd
      bssEnd := bssEnd + size
      bssAlign := max bssAlign (Nat.log2 align)
  -- Sections.
  for e in m.secs do
    let some a := secOf e.name | fail s!"section {e.name} missing"; continue
    let fl := e.sec.flags
    let ty := if fl.nobits then "NOBITS" else "PROGBITS"
    let (size, al) := if e.name == ".bss" then (bssEnd, bssAlign) else (e.bytes.size, e.log2Align)
    if a.type != ty || a.flags != flagLetters fl || a.entsize != fl.entsize || a.size != size ||
        a.align != 2 ^ al then
      fail s!"section {e.name}: got {repr a}, expected {ty} {flagLetters fl} es={fl.entsize} size={size} al={2 ^ al}"
    unless fl.nobits || e.bytes.isEmpty do
      let got := ((o.contents.find? (·.1 == e.name)).map (·.2)).getD #[]
      if got.size != e.bytes.size then fail s!"section {e.name}: {got.size} bytes, expected {e.bytes.size}"
      else
        for i in [0:got.size] do
          if let some b := e.bytes[i]! then
            if got[i]! != b then
              fail s!"section {e.name} byte {i}: got {got[i]!}, expected {b}"; break
  -- `.note.GNU-stack` and the CET note.
  match secOf ".note.GNU-stack" with
  | some a => if a.flags != "" || a.type != "PROGBITS" then fail s!".note.GNU-stack: {repr a}"
  | none => fail ".note.GNU-stack missing"
  let ibt := (o.notes.splitOn "x86 feature: IBT").length > 1
  let shstk := (o.notes.splitOn "SHSTK").length > 1
  if ibt != f.opts.cet || shstk then
    fail s!"CET note: cet={f.opts.cet}, readelf -n:\n{o.notes}"
  -- Symbols.
  let named := o.syms.filter fun s => s.name != "" && s.type != "SECTION" && s.type != "FILE"
  let referenced := f.exps.flatMap fun (_, es) => es.flatMap fun
    | .absW _ t _ | .pcW _ t _ | .modW _ _ t _ => [t]
    | .code _ rs => rs.map (·.2.2.1)
    | _ => []
  let mut nsyms := 0
  for s in f.prog.symbols do
    nsyms := nsyms + 1
    let dn := displayName s.name
    -- `as` drops weak undefined symbols that nothing refers to.
    if s.definition.isNone && s.binding == .weak && !referenced.contains s.name then
      if named.any (·.name == dn) then fail s!"unreferenced weak undefined symbol {dn} present"
      continue
    let some a := named.find? (·.name == dn) | fail s!"symbol {dn} missing"; continue
    let (ndx, value, size, ty, bind, vis) : String × Nat × Nat × String × String × String :=
      match s.definition with
      -- Imports are `TLS` when declared `tlsObject`, else `NOTYPE`.
      | none => ("UND", 0, 0, if s.type == .tlsObject then "TLS" else "NOTYPE", bindStr s.binding,
                 visStr s.visibility)
      | some (.common size align) =>
        if s.binding == .«local» then (".bss", lcomm.getD s.name 0, size, "OBJECT", "LOCAL", "DEFAULT")
        else ("COM", align, size, "OBJECT", "GLOBAL", visStr s.visibility)
      | some (.atLabel sz _) =>
        let (sec, off) := m.labels.getD s.name ("?", 0)
        let size := match sz with
          | .bytes n => n
          | .untilLabel e => (m.labels.getD e ("?", 0)).2 - off
        let ty := if (m.secs.find? (·.name == sec)).any (·.sec.isTls) then "TLS" else symTypeStr s.type
        (sec, off, size, ty, bindStr s.binding, visStr s.visibility)
    let got := (secName a.ndx, a.value, a.size, a.type, a.bind, a.vis)
    if got != (ndx, value, size, ty, bind, vis) then
      fail s!"symbol {dn}: got {got}, expected {(ndx, value, size, ty, bind, vis)}"
  let expectedNames := (f.prog.symbols.filter fun s =>
    !(s.definition.isNone && s.binding == .weak && !referenced.contains s.name)).map (displayName ·.name)
  for a in named do
    unless expectedNames.contains a.name || a.name.startsWith ".L" ||
        a.name == "_GLOBAL_OFFSET_TABLE_" do
      fail s!"unexpected symbol {a.name}"
  -- Relocations: expected from the words.
  let symInfo (n : String) := f.prog.symbols.find? (·.name == n)
  let normExpected (t : String) (a : Int) : RelTarget × Int :=
    match symInfo t with
    | some s =>
      match s.definition, s.binding with
      | some (.common ..), .«local» => (.loc ".bss" ((lcomm.getD t 0 : Nat) + a), 0)
      | some (.atLabel ..), .«local» =>
        let (sec, off) := m.labels.getD t ("?", 0)
        (.loc sec (off + a), 0)
      | _, _ => (.sym (displayName t), a)
    | none =>
      let (sec, off) := m.labels.getD t ("?", 0)
      (.loc sec (off + a), 0)
  let mut expRels : Array (String × Nat × String × RelTarget × Int) := #[]
  let mut secOffs : Std.HashMap String Nat := {}
  for (s, es) in f.exps do
    let mut off := secOffs.getD s.name 0
    for x in es do
      match x with
      | .bytes bs => off := off + bs.length
      | .code bs rs =>
        for (o, ty, t, a) in rs do
          let (tg, ad) := normExpected t a
          expRels := expRels.push (s.name, off + o, ty, tg, ad)
        off := off + bs.length
      | .modW n m t a =>
        let (tg, ad) := normExpected t a
        expRels := expRels.push (s.name, off, modRelocType m n, tg, ad)
        off := off + n
      | Exp.align k _ => off := off + (2 ^ k - off % 2 ^ k) % 2 ^ k
      | .absW n t a =>
        let (tg, ad) := normExpected t a
        expRels := expRels.push (s.name, off, relocType false n, tg, ad)
        off := off + n
      | .pcW n t a =>
        let (sec, toff) := m.labels.getD t ("", 0)
        let got := ((o.contents.find? (·.1 == s.name)).map (·.2)).getD #[]
        -- `as` resolves PC-relative words to labels of the same section.
        let v : Int := if sec == s.name then toff + a - off else 0
        if (got.extract off (off + n)).toList != expectLE n v then
          fail s!"{s.name}+{off}: pc-relative word to {t}: expected field {v}"
        if sec != s.name then
          let (tg, ad) := normExpected t a
          expRels := expRels.push (s.name, off, relocType true n, tg, ad)
        off := off + n
      | .diffW n l1 l2 =>
        let v : Int := ((m.labels.getD l1 ("", 0)).2 : Int) - (m.labels.getD l2 ("", 0)).2
        let got := ((o.contents.find? (·.1 == s.name)).map (·.2)).getD #[]
        if (got.extract off (off + n)).toList != expectLE n v then
          fail s!"{s.name}+{off}: difference {l1}-{l2} not resolved to {v}"
        off := off + n
      | _ => pure ()
    secOffs := secOffs.insert s.name off
  let progSecs := m.secs.map (·.name)
  let normActual (r : ARel) : RelTarget × Int :=
    if o.secs.any (·.name == r.sym) && !(named.any (·.name == r.sym)) then (.loc r.sym r.addend, 0)
    else match named.find? (·.name == r.sym) with
      | some a => if a.bind == "LOCAL" then (.loc (secName a.ndx) (a.value + r.addend), 0)
        else (.sym r.sym, r.addend)
      | none => (.sym r.sym, r.addend)
  let actRels := (o.rels.filter (progSecs.contains ·.sec)).map fun r =>
    let (t, a) := normActual r
    (r.sec, r.offset, r.type, t, a)
  let key (x : String × Nat × String × RelTarget × Int) := s!"{x.1}|{x.2.1}"
  let sortR (xs : List (String × Nat × String × RelTarget × Int)) :=
    (xs.toArray.qsort fun a b => key a < key b).toList
  let e := sortR expRels.toList
  let g := sortR actRels
  if e != g then
    let missing := e.filter (!g.contains ·)
    let extra := g.filter (!e.contains ·)
    fail s!"relocations differ: missing {repr (missing.take 3)}, unexpected {repr (extra.take 3)}"
  return (m.secs.size, nsyms, e.length)

/-! ## Driver -/

def run (cmd : String) (args : Array String) : IO (UInt32 × String × String) := do
  let o ← IO.Process.output { cmd, args }
  return (o.exitCode, o.stdout, o.stderr)

/-- Reads an object with `readelf` and `objdump` and compares it with the model. -/
def checkObj (tag src obj : String) (f : Final) : IO (Array String × Nat × Nat × Nat) := do
  let mut outs := #[]
  for (cmd, args) in [("readelf", #["-SW", obj]), ("readelf", #["-sW", "--unicode=hex", obj]),
      ("readelf", #["-rW", "--unicode=hex", obj]), ("readelf", #["-nW", obj]),
      ("objdump", #["-s", obj])] do
    let (rc, out, err) ← run cmd args
    if rc != 0 || !err.isEmpty then
      return (#[s!"{tag}: {cmd} {args} fails ({rc}):\n{err}"], 0, 0, 0)
    outs := outs.push out
  let (secs, syms, rels, notes, contents) := (outs[0]!, outs[1]!, outs[2]!, outs[3]!, outs[4]!)
  let o : Obj := { secs := parseSections secs, syms := parseSymbols syms, rels := parseRelocs rels,
                   contents := parseContents contents, notes }
  let (counts, msgs) ← (compare f (layout f) o).run #[]
  return (msgs.map (s!"{tag} ({src}, {obj}): " ++ ·), counts)

/-- Assembles and compares one program: `as`'s object, and the object written directly
(`Program.encodeObject`, `tag.lxa.o`), each against the model. With `refusal`, the writer must
instead refuse the program, naming `refusal` and the `as` path (recorded in `tag.lxa.refused`). Returns the error messages and
the counts (of `as`'s object). -/
def runOne (dir : String) (tag : String) (d : Draft) (fixture : Bool := false)
    (refusal : Option String := none) : IO (Array String × Nat × Nat × Nat) := do
  let f := d.finalize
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
  let (msgs, counts) ← checkObj tag src obj f
  let has (e m : String) : Bool := (e.splitOn m).length > 1
  match prog.encodeObject { cet := f.opts.cet, shstk := f.opts.shstk } with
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
  let (dmsgs, _) ← checkObj tag src direct f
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

/-- The `(major, minor)` version of the `as` on `PATH`, from the first line of `as --version`
(its first number `a.b` outside parentheses). -/
def asVersion : IO (Option (Nat × Nat)) := do
  let (rc, out, _) ← run "as" #["--version"]
  if rc != 0 then return none
  let line := (out.splitOn "\n").headD ""
  -- Drop parenthesised parts (`GNU assembler (GNU Binutils) 2.46`).
  let (kept, _) := line.toList.foldl (init := ([], 0)) fun (acc, depth) c =>
    if c == '(' then (acc, depth + 1) else if c == ')' then (acc, depth - 1)
    else if depth == 0 then (c :: acc, depth) else (acc, depth)
  let words := (String.ofList kept.reverse).splitOn " "
  return words.findSome? fun w =>
    match (w.splitOn "-").headD "" |>.splitOn "." with
    | a :: b :: _ => match a.toNat?, b.toNat? with
      | some a, some b => some (a, b)
      | _, _ => none
    | _ => none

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
  let fixed : List (String × Draft) :=
    [("combos", comboProgram), ("strings", stringProgram), ("names", nameProgram),
     ("addr", addrProgram), ("tlsimport", tlsImportProgram), ("relocinstr", relocInstrProgram),
     ("relocinstr-adcx", relocInstrOnly "adcx"), ("relocinstr-rorx", relocInstrOnly "rorx"),
     ("relocinstr-sse", relocInstrOnly "sse"), ("relocinstr-fma", relocInstrOnly "fma"),
     ("quotedinstr", quotedInstrProgram), ("quotednames", quotedNamesProgram),
     ("comm", commProgram)]
  -- The instructions the object writer refuses (the encoder has no label differences): `as`'s
  -- object is checked, and the writer must refuse exactly that instruction.
  let refusedFixtures : List (String × Draft × String) :=
    [("relocinstr-labeldiff", relocInstrOnly "labeldiff", "unsupported expression")]
  let random := (List.range n).map fun i =>
    let st := ((genProgram.run {}).run (UInt64.ofNat (seed * 1000003 + i))).1.2
    (s!"r{i}", st.draft)
  -- Printing options. `u…`: the first quarter of the random programs and the fixtures with
  -- symbols, with the declarations at their first use (the same model: only the order of `as`'s
  -- symbol table may change). `a…`: programs of their own, with alignments that take the
  -- assembler's fill (and data between functions) and, at random, the declarations at their
  -- first use. The writer follows `as` 2.46's fill, so these need `as` 2.46 or later.
  let du (d : Draft) : Draft := { d with opts := { d.opts with declsAtUse := true } }
  let declsAtUse := [("u-combos", du comboProgram), ("u-names", du nameProgram),
      ("u-tlsimport", du tlsImportProgram), ("u-relocinstr", du relocInstrProgram),
      ("u-quotedinstr", du quotedInstrProgram), ("u-comm", du commProgram)] ++
    (random.take (n / 4)).map fun (t, d) => (s!"u-{t}", du d)
  let asNew := (← asVersion).any fun (a, b) => a > 2 || (a == 2 && b ≥ 46)
  let asFill := if !asNew then [] else (List.range (n / 4)).map fun i =>
    let st := ((genProgram.run { printOpts := true }).run
      (UInt64.ofNat (seed * 1000003 + 500009 + i))).1.2
    (s!"a{i}", st.draft)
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
