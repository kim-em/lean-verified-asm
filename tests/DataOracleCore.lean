/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import VerifiedAsm.Program.Basic
import VerifiedAsm.Program.Names
import VerifiedAsm.Program.Print

/-!
# The data oracle's architecture-independent core

What the data oracle (`tests/DataOracle.lean`, x86-64) shares with every architecture's
instance:

* the random numbers (SplitMix64), the weird names and the random strings;
* the generators of sections, symbols, data items and common symbols (`genFragment`,
  `genProgram`, `genDataItem`);
* `Draft.finalize`, which resolves the targets of deferred data words;
* the layout model (`layout`), the parsers of `readelf -SW`, `-sW`, `-rW` and `objdump -s`;
* the comparison of the sections, symbols and relocations of an object with the model
  (`compare`, `checkObj`).

An architecture fills an `OracleArch`: the instruction items of a generated function, with
their expected bytes, and the section alignment instructions give; its data words and the
widths of the absolute ones; the relocation types of data words; the code padding of an
alignment; the symbols `as` adds that the comparison ignores, by section; its mapping symbols
(AAELF64's `$x`/`$d`), compared as the runs of code and data they mark, and their type by
section; and the check of the notes. The driver (assembling, the direct object writer, the
fixtures) stays in each architecture's oracle.
-/

namespace DataOracle

open VerifiedAsm Names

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
  /-- `sym@m + a`: a relocation of type `rel` (the modifier's, for an `n`-byte word). -/
  | modW (n : Nat) (rel : String) (sym : String) (a : Int)
  /-- An instruction's bytes (relocated fields zero) and its relocations: offset in the
  instruction, type, symbol, addend. -/
  | code (bs : List UInt8) (rels : List (Nat × String × String × Int))
  | nothing
  deriving Inhabited

/-- Little-endian bytes of `v` modulo `2 ^ (8 n)`, computed with shifts (independently of
`Item.leBytes`). -/
def expectLE (n : Nat) (v : Int) : List UInt8 :=
  (List.range n).map fun i => (UInt8.ofNat ((v >>> (8 * i)) % 256).toNat)

variable {A : Arch}

/-- A pre-item: an item with its expectation, or a data word whose target is chosen once all
labels are known (`pick` indexes the candidate list). -/
inductive PItem (A : Arch) where
  | ready (it : Item A) (e : Exp)
  | abs (n pick : Nat) (a : Int)
  | pc (n pick : Nat) (a : Int)
  | diff (n pick1 pick2 : Nat)
  /-- `sym@m + a`, the symbol picked among symbol-table entries (TLS ones when `tls`): `word`
  makes the word for the symbol, and `rel` is its relocation type. -/
  | modW (n : Nat) (tls : Bool) (rel : String) (word : Kraken.Label → Item A) (pick : Nat) (a : Int)

instance : Inhabited (PItem A) := ⟨.ready (.zero 0) .nothing⟩

def pLabel (l : String) : PItem A := .ready (Item.label l) (.label l)
def pAlign (k : Nat) (fill : AlignFill := .explicit) : PItem A :=
  .ready (Item.align k fill) (Exp.align k fill)
def pZero (n : Nat) : PItem A := .ready (Item.zero n) (.bytes (List.replicate n 0))
def pBytes (bs : List UInt8) : PItem A := .ready (Item.bytes ⟨bs.toArray⟩) (.bytes bs)
def pInt (n : Nat) (v : Int) : PItem A :=
  match (Item.int? n v : Option (Item A)) with
  | some it => .ready it (.bytes (expectLE n v))
  -- A rejected valid value must fail the comparison, so the expectation stays.
  | none => .ready (Item.zero 0) (.bytes (expectLE n v))
def pCfi (c : CfiDirective) : PItem A := .ready (.cfi c) .nothing
def pLoc (f l c : Nat) : PItem A := .ready (.loc f l c) .nothing

/-! ## What an architecture supplies -/

/-- The architecture's part of the data oracle. -/
structure OracleArch (A : Arch) where
  /-- The instructions of a generated function's body, before its optional `.loc` and its
  return (`ret`), with their expected bytes. -/
  genFnBody : Gen (List (PItem A))
  /-- The return instruction ending a generated function, with its expected bytes. -/
  ret : PItem A
  /-- `log2` of the alignment an instruction needs: the generator realigns code (an explicit
  alignment) after the data it puts between functions, and the layout model raises the
  alignment of a section holding an instruction to it (AArch64: 2, since GNU `as` gives a
  section with an instruction at least 4-byte alignment). `0`: none. -/
  instrLog2Align : Nat := 0
  /-- The widths, in bytes, of the absolute data words `sym + a` the generator draws (AArch64
  has no 1- and 2-byte symbolic words). -/
  absWordWidths : List Nat := [1, 2, 4, 8]
  /-- Whether the generator keeps the absolute and PC-relative words it draws in thread-local
  data (x86-64: no, it replaces them with constants). -/
  tlsWords : Bool := false
  /-- A constant data word of `n` bytes. -/
  constWord : Nat → Int → Item A
  /-- `sym + a` as a data word of `n` bytes. -/
  absWord : Nat → Kraken.Label → Int → Item A
  /-- `sym + a - .` as a data word of `n` bytes. -/
  pcWord : Nat → Kraken.Label → Int → Item A
  /-- `l1 - l2` as a data word of `n` bytes. -/
  diffWord : Nat → Kraken.Label → Kraken.Label → Item A
  /-- A data word under a relocation modifier (`PItem.modW`), the generator's draw for it. -/
  genModWord : Gen (PItem A)
  /-- The relocation `as` emits for an `n`-byte data word `sym + a` (`pc = false`) or
  `sym + a - .` (`pc = true`). -/
  dataRelocType : (pc : Bool) → (n : Nat) → String
  /-- The padding of an alignment to `2 ^ k` at offset `off` of a code section, with the fill
  and `afterData` (`ESec.afterData`: whether the last item before it other than alignments that
  emitted anything was data; not the kind of the last emitted run, since padding leaves it
  unchanged): pieces of bytes, each code (`true`) or data. -/
  codePad : AlignFill → (off k : Nat) → (afterData : Bool) → List (Bool × List UInt8)
  /-- Named symbols `as` may add that the comparison ignores, by the name of their section
  (`UND` and `ABS` for those without one) and their own name. In a program section, a mapping
  symbol is not judged here but by the runs it marks (`mappingKind`). -/
  ignoredSymbol : (sec name : String) → Bool
  /-- The mapping symbols (AAELF64's `$x` and `$d`): the kind a name marks, code (`true`) or
  data (`false`), or `none` for a name that is not one; `none` overall for an architecture
  without them. In each program section, the comparison reads the runs they mark: every byte
  has the kind of the mapping symbol at the greatest offset at or before it (two of different
  kinds at one offset are ambiguous), or, before the first one, data in a non-executable
  section and nothing in an executable one; and every byte must have the kind of its run in
  the model (`ESec.runs`). So a mapping symbol that repeats the kind before it (`$d` at zero
  padding after data) changes nothing, and is accepted. -/
  mappingKind : Option (String → Option Bool) := none
  /-- The `readelf` type of the mapping symbols in a section (each a local symbol of default
  visibility and size 0): `TLS` in a thread-local section on AArch64. -/
  mappingType : SectionName → String := fun _ => "NOTYPE"
  /-- The failures of the notes (`readelf -nW`) under the printing options. -/
  noteIssues : PrintOptions → String → List String
  /-- The property-note mask for a half of the programs (the draw `cet`; x86-64: IBT), or none
  (AArch64, which prints no note yet). -/
  noteMask : Option UInt32 := none

/-! ## Generated programs -/

structure Draft (A : Arch) where
  sections : Array (SectionName × Array (PItem A)) := #[]
  symbols : Array Symbol := #[]
  files : List String := []
  opts : PrintOptions := {}

/-- The item size of a pre-item, when known without layout (for object sizes). -/
def PItem.size : PItem A → Nat
  | .ready _ (.bytes bs) | .ready _ (.code bs _) => bs.length
  | .abs n .. | .pc n .. | .diff n .. | .modW n .. => n
  | _ => 0

/-- A constant data word, with its expected bytes. -/
def OracleArch.pConstWord (oa : OracleArch A) (n : Nat) (v : Int64) : PItem A :=
  .ready (oa.constWord n v.toInt) (.bytes (expectLE n v.toInt))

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
def genDataItem (oa : OracleArch A) : Gen (PItem A) := do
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
  | 7 => return .abs (← pick oa.absWordWidths) (← below 1000) ((← below 17 : Nat) - 8 : Int)
  | 8 => return .pc (← pick [4, 8]) (← below 1000) ((← below 17 : Nat) - 8 : Int)
  | 9 => return .diff (← pick [4, 8]) (← below 1000) (← below 1000)
  | 10 => oa.genModWord
  | _ => let n ← pick [1, 2, 4, 8]; return oa.pConstWord n (Int64.ofInt (← intValue n))

structure St (A : Arch) where
  draft : Draft A := {}
  nextSym : Nat := 0
  nextFn : Nat := 0
  /-- The printing-options programs (`a…`): alignments take the assembler's fill at random,
  code sections get data between functions, and the declarations are printed at their first
  use at random. Off, the generator draws exactly what it did before these existed. -/
  printOpts : Bool := false

abbrev GenP (A : Arch) := StateT (St A) Gen

def liftG {α} (g : Gen α) : GenP A α := fun s => do return (← g, s)

def addSym (s : Symbol) : GenP A Unit :=
  modify fun st => { st with draft := { st.draft with symbols := st.draft.symbols.push s } }

def freshName : GenP A String := do
  let st ← get
  set { st with nextSym := st.nextSym + 1 }
  liftG (genName st.nextSym)

def freshGen : GenP A LabelGen := do
  let st ← get
  set { st with nextFn := st.nextFn + 1 }
  return LabelGen.forFunction st.nextFn

/-- A random binding and visibility (local symbols have default visibility). -/
def genBindVis : Gen (Binding × Visibility) := do
  let b ← pick [Binding.«local», .global, .weak]
  let v ← if b == .«local» then pure .default else pick [Visibility.default, .protected, .hidden, .internal]
  return (b, v)

/-- Pre-items of one fragment of section `s`. -/
def genFragment (oa : OracleArch A) (s : SectionName) : GenP A (Array (PItem A)) := do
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
      out := out ++ (← liftG oa.genFnBody).toArray
      if ← liftG (chance 1 3) then out := out.push (pLoc 1 ((← liftG (below 999)) + 1) (← liftG (below 80)))
      out := out.push oa.ret
      out := out.push (pLabel endL)
      -- Data after the function, so that the next alignment follows data.
      if (← get).printOpts then
        if ← liftG (chance 1 3) then
          if ← liftG (chance 1 2) then out := out.push (pZero ((← liftG (below 3)) + 1))
          else out := out.push (pBytes (← liftG (genBytes ((← liftG (below 5)) + 1) false)))
          if oa.instrLog2Align > 0 then out := out.push (pAlign oa.instrLog2Align)
      let ty ← liftG (pick [SymType.function, .notype])
      addSym { name, binding := b, visibility := v, type := ty,
               definition := some (.atLabel (.untilLabel endL) (if aligned then k else 0)) }
      if ← liftG (chance 1 4) then out := out.push (.abs 8 (← liftG (below 1000)) 0)
    else
      let body : Array (PItem A) ← if s.isNobits then pure #[pZero (← liftG (below 40))]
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
            let it ← liftG (genDataItem oa)
            -- No relocations in TLS data, but for the absolute and PC-relative words of an
            -- architecture that keeps them (`tlsWords`).
            let it := if s.isTls then match it with
              | .abs .. | .pc .. => if oa.tlsWords then it else pInt 4 7
              | .modW .. => pInt 4 7 | i => i else it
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
def genProgram (oa : OracleArch A) : GenP A Unit := do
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
    secs := secs.push (s, ← genFragment oa s)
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
                                       opts := { featureAnd := if cet then oa.noteMask else none,
                                                 declsAtUse } } }

/-- The random program of `seed`, with or without the printing options (`St.printOpts`). -/
def randomDraft (oa : OracleArch A) (seed : UInt64) (printOpts : Bool := false) : Draft A :=
  ((genProgram oa |>.run { printOpts }).run seed).1.2.draft

/-! ## Finalising: resolving word targets -/

/-- Finalised program, with its expectation per item. -/
structure Final (A : Arch) where
  prog : VerifiedAsm.Program A
  exps : List (SectionName × List Exp)
  opts : PrintOptions
  /-- Deferred words left out for want of a candidate target (none in the fixtures). -/
  dropped : Nat := 0

def Draft.finalize (oa : OracleArch A) (d : Draft A) : Final A := Id.run do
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
        | some t => items := items.push (oa.absWord n t a)
                    es := es.push (.absW n t a)
        | none => dropped := dropped + 1
      | .pc n i a =>
        match target i with
        | some t => items := items.push (oa.pcWord n t a)
                    es := es.push (.pcW n t a)
        | none => dropped := dropped + 1
      | .diff n i j =>
        match here[i % here.size]?, here[j % here.size]? with
        | some l1, some l2 => items := items.push (oa.diffWord n l1 l2)
                              es := es.push (.diffW n l1 l2)
        | _, _ => dropped := dropped + 1
      | .modW n tls rel word i a =>
        let pool := if tls then tlsSyms else otherSyms
        match pool[i % pool.size]? with
        | some t => items := items.push (word t)
                    es := es.push (.modW n rel t a)
        | none => dropped := dropped + 1
    secs := secs.push ({ name := s, items := items.toList } : Section A)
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
  /-- Whether the last item other than an alignment that emitted anything was data rather than
  an instruction. Alignments leave it unchanged, whatever their padding (so after data and a
  code alignment's no-ops it is still `true`): it is not the kind of the last run (`runs`). -/
  afterData : Bool := false
  /-- The runs of code (`true`) and data bytes: where each starts, in order, each of the other
  kind than the one before (`OracleArch.mappingKind`). -/
  runs : Array (Nat × Bool) := #[]
  deriving Inhabited

/-- Appends `bs`, of code (`code`) or data, to the section. -/
def ESec.emit (e : ESec) (code : Bool) (bs : Array EByte) : ESec :=
  if bs.isEmpty then e else
  let runs := if e.runs.back?.map (·.2) == some code then e.runs else e.runs.push (e.bytes.size, code)
  { e with bytes := e.bytes ++ bs, runs }

/-- A relocation target, normalised. -/
inductive RelTarget where
  | sym (name : String)
  | loc (sec : String) (off : Int)
  /-- A local label of a mergeable section, at `off`, the addend kept apart (as
  `tests/elf/compare.py` does): the label selects the entry the linker may move or merge apart
  from its neighbours, and the addend is from it. `as` keeps the label for a nonzero addend or
  a PC-relative word; otherwise it refers to the entry by the section symbol, `loc sec off`. -/
  | merge (sec : String) (off : Int)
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
  /-- Each fragment's (of `Final.exps`, in order) expectations' places: the offset in the
  section where each starts and its size (an alignment's padding included). -/
  items : Array (Array (Nat × Nat)) := #[]

def Model.secIdx (m : Model) (name : String) : Option Nat :=
  m.secs.findIdx? (·.name == name)

/-- Lays the finalised program out: section offsets, labels and contents (words still zero). -/
def layout (oa : OracleArch A) (f : Final A) : Model := Id.run do
  let mut m : Model := {}
  for (s, es) in f.exps do
    if (m.secIdx s.name).isNone then
      m := { m with secs := m.secs.push { name := s.name, sec := s } }
    let idx := (m.secIdx s.name).getD 0
    let mut e := m.secs[idx]!
    let mut places := #[]
    for x in es do
      let start := e.bytes.size
      match x with
      | .bytes bs =>
        e := { e.emit false (bs.toArray.map some) with afterData := e.afterData || !bs.isEmpty }
      | .code bs _ =>
        e := { e.emit true (bs.toArray.map some) with
               afterData := false, log2Align := max e.log2Align oa.instrLog2Align }
      | Exp.align k fill =>
        let pad := (2 ^ k - e.bytes.size % 2 ^ k) % 2 ^ k
        let pieces : List (Bool × List UInt8) := if s.isCode then
            oa.codePad fill e.bytes.size k e.afterData
          else [(false, List.replicate pad 0)]
        for (code, bs) in pieces do e := e.emit code (bs.toArray.map some)
        e := { e with log2Align := max e.log2Align k }
      | .label l => m := { m with labels := m.labels.insert l (s.name, e.bytes.size) }
      -- Relocated fields are zero; resolved words are checked separately.
      | .absW n .. | .modW n .. =>
        e := { e.emit false (Array.replicate n (some 0)) with afterData := true }
      | .pcW n .. | .diffW n .. =>
        e := { e.emit false (Array.replicate n none) with afterData := true }
      | .nothing => pure ()
      places := places.push (start, e.bytes.size - start)
    m := { m with secs := m.secs.set! idx e, items := m.items.push places }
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
  /-- The file offset (`Off`) and `sh_info` (`Inf`: for a relocation section, the index of
  the section it applies to). -/
  offset : Nat := 0
  info : Nat := 0
  /-- `sh_link` (`Lk`: for a relocation section, the index of its symbol table). -/
  link : Nat := 0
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
    let (flags, es, size, off, ty, nameEnd) :=
      if noFlags then ("", t[n-4]!, t[n-5]!, t[n-6]!, t[n-8]!, n - 8)
      else (t[n-4]!, t[n-5]!, t[n-6]!, t[n-7]!, t[n-9]!, n - 9)
    return { idx, name := prefixTokens nameEnd rest, type := ty, flags,
             entsize := (hexVal es).getD 0, size := (hexVal size).getD 0, align := al,
             offset := (hexVal off).getD 0, info := (t[n-2]?.bind String.toNat?).getD 0,
             link := (t[n-3]?.bind String.toNat?).getD 0 }

structure ASym where
  value : Nat
  size : Nat
  type : String
  bind : String
  vis : String
  ndx : String
  name : String
  /-- The index in the symbol table (`Num`), which a relocation's `r_info` names. -/
  num : Nat := 0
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
             ndx := fs[6]!, name, num := (sdropRight num 1).toNat! }

structure ARel where
  sec : String
  offset : Nat
  type : String
  sym : String
  addend : Int
  /-- The symbol's index in the symbol table (`r_info >> 32`, ELF64). -/
  symIdx : Nat
  /-- The file offset of the relocation section holding it, which `compare` maps to the
  section it applies to (by the header's `sh_info`, `Obj.relocated`); `sec` is that section's
  name as the relocation section's name suggests, before. -/
  relOff : Nat := 0
  deriving Repr, Inhabited

/-- `readelf -rW`: the relocation section's file offset from its heading, the symbol index from
`Info`; the symbol name and addend are split at the last ` + ` or ` - `. -/
def parseRelocs (out : String) : List ARel := Id.run do
  let mut sec := ""
  let mut relOff := 0
  let mut rels := #[]
  for line in out.splitOn "\n" do
    if line.startsWith "Relocation section '" then
      let parts := (sdrop line 20).splitOn "' at offset "
      let name := parts.head!
      sec := if name.startsWith ".rela" then sdrop name 5 else name
      relOff := ((parts[1]?.bind fun r => (r.splitOn " ").head?).bind hexVal).getD 0
      continue
    let (fs, rest) := fields 4 line
    let some off := fs[0]?.bind hexVal | continue
    unless (fs[0]!.length == 16) do continue
    let ty := fs[2]!
    let symIdx := ((fs[1]?.bind hexVal).getD 0) / 2 ^ 32
    let parts := rest.splitOn " + "
    let partsM := rest.splitOn " - "
    let (sym, addend) :=
      if parts.length ≥ 2 && (partsM.length < 2 || (" + ".intercalate parts.dropLast).length ≥
          (" - ".intercalate partsM.dropLast).length) then
        (" + ".intercalate parts.dropLast, ((hexVal parts.getLast!).getD 0 : Int))
      else if partsM.length ≥ 2 then
        (" - ".intercalate partsM.dropLast, -((hexVal partsM.getLast!).getD 0 : Int))
      else (rest, 0)
    rels := rels.push { sec, offset := off, type := ty, sym, addend, symIdx, relOff }
  return rels.toList

/-- `readelf -rW`'s headings: each relocation section's file offset and declared entry count
(`contains N entries`, or `1 entry`). -/
def parseRelocHeads (out : String) : List (Nat × Nat) :=
  (out.splitOn "\n").filterMap fun line => do
    guard (line.startsWith "Relocation section '")
    let rest ← ((sdrop line 20).splitOn "' at offset ")[1]?
    let off ← (rest.splitOn " ").head? >>= hexVal
    let n ← ((rest.splitOn " contains ")[1]? >>= fun c => (c.splitOn " ").head?) >>= String.toNat?
    return (off, n)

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
  /-- Each `readelf -rW` heading's relocation section file offset and declared entry count. -/
  relHeads : List (Nat × Nat) := []

abbrev Check := StateT (Array String) IO

def fail (msg : String) : Check Unit := modify (·.push msg)

def symTypeStr : SymType → String
  | .function => "FUNC" | .object => "OBJECT" | .tlsObject => "TLS" | .notype => "NOTYPE"

def bindStr : Binding → String | .«local» => "LOCAL" | .global => "GLOBAL" | .weak => "WEAK"

def visStr : Visibility → String
  | .default => "DEFAULT" | .protected => "PROTECTED" | .hidden => "HIDDEN" | .internal => "INTERNAL"

/-- The kind of each byte of a section (`some true` code, `some false` data, `none` unmapped) by
the mapping symbols `marks` (offset and kind; `OracleArch.mappingKind`), in a section of
`size` bytes, executable or not: the kind of the mapping symbol at the greatest offset at or
before the byte, or before the first one data in a non-executable section and unmapped in an
executable one. An offset holding mapping symbols of both kinds is ambiguous (`.error` with
the least such offset), wherever it is: at the section's end too, where a single mark is
harmless. -/
def mappedKinds (exec : Bool) (size : Nat) (marks : List (Nat × Bool)) :
    Except Nat (Array (Option Bool)) := do
  let offs := marks.map (·.1)
  if let some i := (offs.filter fun i => marks.contains (i, true) && marks.contains (i, false)).min? then
    throw i
  let mut out := #[]
  let mut cur : Option Bool := if exec then none else some false
  for i in [0:size] do
    if let some (_, k) := marks.find? (·.1 == i) then cur := some k
    out := out.push cur
  return out

/-- The kind of each of the `extent` bytes of a section by the model's runs (`ESec.runs`); the
bytes after the model's (the local common symbols `as` allocates at the end of `.bss`) are
data. -/
def ESec.kinds (e : ESec) (extent : Nat) : Array (Option Bool) := Id.run do
  let mut out := #[]
  let mut cur : Option Bool := none
  for i in [0:extent] do
    if i == e.bytes.size then cur := some false
    if let some (_, k) := e.runs.toList.find? (·.1 == i) then cur := some k
    out := out.push cur
  return out

/-- The runs the mapping symbols `marks` of section `e`, of `extent` bytes (its model's, and
in `.bss` the local commons after them), mark agree with the model's (`mappedKinds`,
`ESec.kinds`): the first byte where they differ is reported, and a mark past the end. -/
def checkRuns (e : ESec) (extent : Nat) (marks : List (Nat × Bool)) : Check Unit := do
  let kindText : Option Bool → String
    | some true => "code" | some false => "data" | none => "unmapped"
  if let some (o, _) := marks.find? (·.1 > extent) then
    fail s!"section {e.name}: a mapping symbol at offset {o}, past its end ({extent})"
  match mappedKinds e.sec.flags.exec extent marks with
  | .error off => fail s!"section {e.name}: mapping symbols of both kinds at offset {off}"
  | .ok got =>
    let want := e.kinds extent
    match (List.range extent).find? (fun i => got[i]! != want[i]!) with
    | some i => fail s!"section {e.name} byte {i}: mapped as {kindText got[i]!}, but it is \
        {kindText want[i]!} (mapping symbols {marks})"
    | none => pure ()

/-- What a library computes for a program, for `compare` to check against the object and the
model besides the model's own: its relocations (section, offset, type, symbol, addend: before
`as`'s folding), the places of its labels (section and offset), its section sizes, and the
data words whose fixup `as` folds (section, offset and the fixup's relocation type). -/
structure Fixups where
  relocs : List (String × Nat × String × String × Int)
  labels : Std.HashMap String (String × Nat)
  sizes : Std.HashMap String Nat
  folded : List (String × Nat × String)
  /-- The local common symbols' offsets in `.bss`. -/
  commons : Std.HashMap String Nat

/-- Compares the object with the model (and, given, with the library's `fixups`). Returns counts
of checked sections, symbols and relocations. -/
def compare (oa : OracleArch A) (f : Final A) (m : Model) (o : Obj)
    (fixups : Option (Fixups) := none) : Check (Nat × Nat × Nat) := do
  let secName (ndx : String) : String :=
    match ndx.toNat? with
    | some i => (o.secs.find? (·.idx == i)).map (·.name) |>.getD s!"?{i}"
    | none => ndx
  let secOf (name : String) := o.secs.find? (·.name == name)
  -- The sections `as` makes of its own and relocates itself, the only exemptions from the
  -- comparisons of the object's sections and relocations with the model's, both ways: the
  -- CFI's `.eh_frame` and the line information's `.debug_*`.
  let asMetadata (n : String) : Bool := n == ".eh_frame" || n.startsWith ".debug_"
  -- Each relocation's section: the one its relocation section's header applies it to
  -- (`sh_info`), found by the header's file offset, not by its name.
  -- Only nonempty headers, and exactly one per heading (an empty one may share the offset).
  -- The header's type with each, for the `RELA` check below.
  let relHdrs := o.rels.map fun r =>
    match o.secs.filter fun h => h.offset == r.relOff && h.size > 0 && (h.type == "RELA" || h.type == "REL") with
    | [h] => ({ r with sec := ((o.secs.find? fun (x : ASec) => x.idx == h.info).map (fun (x : ASec) => x.name)).getD s!"?{h.info}" }, h.type)
    | hs => ({ r with sec := s!"?({hs.length} relocation sections at {r.relOff})" }, "?")
  let rels := relHdrs.map (·.1)
  -- At most one symbol table, and one when there are symbols or relocations (`as` leaves it
  -- out of an object without either), which every relocation section links to (`sh_link`):
  -- the one the symbol indices are looked up in. Each nonempty relocation section has exactly one heading, whose
  -- declared count is its size over its entry size and the number of rows parsed.
  let symtabs := o.secs.filter (·.type == "SYMTAB")
  if symtabs.length > 1 ||
      (symtabs.isEmpty && (!o.syms.isEmpty || o.secs.any fun a => a.type == "RELA" || a.type == "REL")) then
    fail s!"{symtabs.length} symbol tables"
  for h in o.secs do
    unless h.type == "RELA" || h.type == "REL" do continue
    if symtabs.length == 1 && h.link != symtabs[0]!.idx then
      fail s!"relocation section {h.name}: links to section {h.link}, not the symbol table"
    if h.size == 0 then continue
    let rows := (o.rels.filter (·.relOff == h.offset)).length
    match o.relHeads.filter (·.1 == h.offset) with
    | [(_, n)] =>
      if n != rows || (h.entsize > 0 && h.size / h.entsize != n) then
        fail s!"relocation section {h.name}: {n} entries declared, {rows} parsed, size {h.size} \
          of entries of {h.entsize}"
    | hs => fail s!"relocation section {h.name}: {hs.length} headings at its offset"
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
  -- A `.bss` `as` makes only for local commons is compared too.
  let secs := if lcomm.isEmpty || m.secs.any (·.name == ".bss") then m.secs
    else m.secs.push { name := ".bss", sec := .bss }
  let extent (e : ESec) := if e.name == ".bss" then bssEnd else e.bytes.size
  -- Sections.
  for e in secs do
    let some a := secOf e.name | fail s!"section {e.name} missing"; continue
    let k := (o.secs.filter (·.name == e.name)).length
    if k > 1 then fail s!"section {e.name}: {k} sections of that name"
    let fl := e.sec.flags
    let ty := if fl.nobits then "NOBITS" else "PROGBITS"
    let (size, al) := if e.name == ".bss" then (bssEnd, bssAlign) else (e.bytes.size, e.log2Align)
    if a.type != ty || a.flags != flagLetters fl || a.entsize != fl.entsize || a.size != size ||
        a.align != 2 ^ al then
      fail s!"section {e.name}: got {repr a}, expected {ty} {flagLetters fl} es={fl.entsize} size={size} al={2 ^ al}"
    -- The library's size of each section the model expects (the `.bss` made for local commons
    -- alone included) must be the object's.
    if let some lib := fixups then
      match lib.sizes[e.name]? with
      | none => fail s!"section {e.name}: not in the library's layout"
      | some n => if n != a.size then
          fail s!"section {e.name}: {a.size} bytes, the library's layout has {n}"
    unless fl.nobits || e.bytes.isEmpty do
      let got := ((o.contents.find? (·.1 == e.name)).map (·.2)).getD #[]
      if got.size != e.bytes.size then fail s!"section {e.name}: {got.size} bytes, expected {e.bytes.size}"
      else
        for i in [0:got.size] do
          if let some b := e.bytes[i]! then
            if got[i]! != b then
              fail s!"section {e.name} byte {i}: got {got[i]!}, expected {b}"; break
  if let some lib := fixups then
    for (n, _) in lib.sizes.toList do
      unless secs.any (·.name == n) do fail s!"section {n}: in the library's layout, not the model's"
  -- The object's other sections: only those `as` adds whatever the program, the default
  -- `.text`, `.data` and `.bss` empty, and metadata (relocations, the symbol and string tables,
  -- notes, which `noteIssues` checks, the CFI's `.eh_frame` and the line information's
  -- `.debug_*`).
  for a in o.secs do
    if a.idx == 0 || a.type == "NULL" || secs.any (·.name == a.name) then continue
    let isDefault := [".text", ".data", ".bss"].contains a.name && a.size == 0
    let isMeta := ["RELA", "REL", "SYMTAB", "STRTAB", "NOTE"].contains a.type ||
      a.name == ".note.GNU-stack" || asMetadata a.name
    unless isDefault || isMeta do
      fail s!"section {a.name}: in the object, not the model's ({a.type}, {a.size} bytes)"
  -- The defaults the model leaves out: exactly one each, of their type and flags (and empty).
  for (n, ty, fl) in [(".text", "PROGBITS", "AX"), (".data", "PROGBITS", "WA"), (".bss", "NOBITS", "WA")] do
    if secs.any (·.name == n) then continue
    match o.secs.filter (·.name == n) with
    | [a] => if a.type != ty || a.flags != fl then fail s!"section {n}: {a.type} {a.flags}, expected {ty} {fl}"
    | xs => fail s!"section {n}: {xs.length} sections"
  -- `.note.GNU-stack` and the architecture's notes.
  let stacks := (o.secs.filter (·.name == ".note.GNU-stack")).length
  if stacks > 1 then fail s!".note.GNU-stack: {stacks} sections"
  match secOf ".note.GNU-stack" with
  | some a => if a.flags != "" || a.type != "PROGBITS" then fail s!".note.GNU-stack: {repr a}"
  | none => fail ".note.GNU-stack missing"
  for msg in oa.noteIssues f.opts o.notes do fail msg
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
      -- Imports are `TLS` when declared `tlsObject`, `FUNC` when declared `function` and
      -- printed with `PrintOptions.typedImports`, else `NOTYPE`.
      | none => ("UND", 0, 0, if s.type == .tlsObject then "TLS"
                   else if s.type == .function && f.opts.typedImports then "FUNC" else "NOTYPE",
                 bindStr s.binding, visStr s.visibility)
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
  -- The mapping symbols of the program sections (`OracleArch.mappingKind`): each a local
  -- symbol of default visibility and size 0, of the section's mapping type; and the runs of
  -- code and data they mark, byte by byte, those of the model.
  let progSecs := secs.map (·.name)
  let kindOf (a : ASym) : Option Bool :=
    if progSecs.contains (secName a.ndx) then oa.mappingKind.bind (· a.name) else none
  let isMapping (a : ASym) := (kindOf a).isSome
  if oa.mappingKind.isSome then
    for e in secs do
      -- From the whole symbol table, `SECTION` and `FILE` entries included, so that a mapping
      -- name of the wrong type is reported.
      let marks := o.syms.filterMap fun a =>
        if secName a.ndx == e.name then (kindOf a).map (a, ·) else none
      for (a, _) in marks do
        if (a.size, a.type, a.bind, a.vis) != (0, oa.mappingType e.sec, "LOCAL", "DEFAULT") then
          fail s!"mapping symbol {a.name} at {e.name}+{a.value}: got {repr a}, expected a \
            LOCAL DEFAULT {oa.mappingType e.sec} symbol of size 0"
      checkRuns e (extent e) (marks.map fun (a, k) => (a.value, k))
      -- A code mark starts an instruction: at a multiple of the instruction alignment.
      for (a, k) in marks do
        if k && a.value % 2 ^ oa.instrLog2Align != 0 then
          fail s!"mapping symbol {a.name} at {e.name}+{a.value}: code, not at a multiple of \
            {2 ^ oa.instrLog2Align}"
  let expectedNames := (f.prog.symbols.filter fun s =>
    !(s.definition.isNone && s.binding == .weak && !referenced.contains s.name)).map (displayName ·.name)
  for a in named do
    unless expectedNames.contains a.name || oa.ignoredSymbol (secName a.ndx) a.name || isMapping a do
      fail s!"unexpected symbol {a.name}"
  -- One entry per declared name, so that the entry a relocation names by its index is the one
  -- checked above.
  for n in expectedNames.eraseDups do
    let k := (named.filter (·.name == n)).length
    if k > 1 then fail s!"symbol {n}: {k} entries"
  -- Relocations: expected from the words.
  let symInfo (n : String) := f.prog.symbols.find? (·.name == n)
  -- A target normalised as `readelf` shows it after `as`'s folding, with the labels' places.
  -- The PC-relative data word types, to whose targets in a mergeable section `as` keeps the
  -- label even with a zero addend.
  let pcTypes := [oa.dataRelocType true 4, oa.dataRelocType true 8]
  let normWith (labels : Std.HashMap String (String × Nat)) (commons : Std.HashMap String Nat)
      (ty t : String) (a : Int) : RelTarget × Int :=
    -- A local label: its section and offset with the addend, but in a mergeable section, for a
    -- nonzero addend or a PC-relative word, the entry at the label and the addend apart
    -- (`RelTarget.merge`).
    let atLoc (t : String) (a : Int) : RelTarget × Int :=
      let (sec, off) := labels.getD t ("?", 0)
      if (a != 0 || pcTypes.contains ty) && (m.secs.find? (·.name == sec)).any (·.sec.flags.merge) then
        (.merge sec off, a)
      else (.loc sec (off + a), 0)
    match symInfo t with
    | some s =>
      match s.definition, s.binding with
      | some (.common ..), .«local» => (.loc ".bss" ((commons.getD t 0 : Nat) + a), 0)
      | some (.atLabel ..), .«local» => atLoc t a
      | _, _ => (.sym (displayName t), a)
    | none => atLoc t a
  let normExpected := normWith m.labels lcomm
  let mut expRels : Array (String × Nat × String × RelTarget × Int) := #[]
  let mut expFolded : Array (String × Nat × String) := #[]
  let mut secOffs : Std.HashMap String Nat := {}
  for (s, es) in f.exps do
    let mut off := secOffs.getD s.name 0
    for x in es do
      match x with
      | .bytes bs => off := off + bs.length
      | .code bs rs =>
        for (o, ty, t, a) in rs do
          let (tg, ad) := normExpected ty t a
          expRels := expRels.push (s.name, off + o, ty, tg, ad)
        off := off + bs.length
      | .modW n rel t a =>
        let (tg, ad) := normExpected rel t a
        expRels := expRels.push (s.name, off, rel, tg, ad)
        off := off + n
      | Exp.align k _ => off := off + (2 ^ k - off % 2 ^ k) % 2 ^ k
      | .absW n t a =>
        let (tg, ad) := normExpected (oa.dataRelocType false n) t a
        expRels := expRels.push (s.name, off, oa.dataRelocType false n, tg, ad)
        off := off + n
      | .pcW n t a =>
        let (sec, toff) := m.labels.getD t ("", 0)
        let got := ((o.contents.find? (·.1 == s.name)).map (·.2)).getD #[]
        -- `as` resolves PC-relative words to labels of the same section.
        let v : Int := if sec == s.name then toff + a - off else 0
        if (got.extract off (off + n)).toList != expectLE n v then
          fail s!"{s.name}+{off}: pc-relative word to {t}: expected field {v}"
        if sec != s.name then
          let (tg, ad) := normExpected (oa.dataRelocType true n) t a
          expRels := expRels.push (s.name, off, oa.dataRelocType true n, tg, ad)
        else expFolded := expFolded.push (s.name, off, oa.dataRelocType true n)
        off := off + n
      | .diffW n l1 l2 =>
        let v : Int := ((m.labels.getD l1 ("", 0)).2 : Int) - (m.labels.getD l2 ("", 0)).2
        let got := ((o.contents.find? (·.1 == s.name)).map (·.2)).getD #[]
        if (got.extract off (off + n)).toList != expectLE n v then
          fail s!"{s.name}+{off}: difference {l1}-{l2} not resolved to {v}"
        off := off + n
      | _ => pure ()
    secOffs := secOffs.insert s.name off
  -- The target by its symbol index (`r_info`), not its name: several local symbols (`$d`, a
  -- label and a section) can share one.
  let normActual (r : ARel) : RelTarget × Int :=
    match o.syms.find? (·.num == r.symIdx) with
    | none => (.sym s!"<symbol {r.symIdx} of {r.sym}>", r.addend)
    | some a =>
      if a.type == "SECTION" then (.loc (secName a.ndx) (a.value + r.addend), 0)
      else if a.bind != "LOCAL" then (.sym a.name, r.addend)
      else if (r.addend != 0 || pcTypes.contains r.type) &&
          (o.secs.find? (·.name == secName a.ndx)).any (·.flags.contains 'M') then
        (.merge (secName a.ndx) a.value, r.addend)
      else (.loc (secName a.ndx) (a.value + r.addend), 0)
  for r in rels do
    if let some a := o.syms.find? (·.num == r.symIdx) then
      if a.type != "SECTION" && a.name != r.sym then
        fail s!"{r.sec}+{r.offset}: relocation names {r.sym}, but its symbol {r.symIdx} is {a.name}"
  -- Every relocation applies to a program section, compared below in both directions, or to
  -- metadata `as` relocates itself (the CFI's `.eh_frame`, the line information's `.debug_*`).
  for (r, ty) in relHdrs do
    if progSecs.contains r.sec && ty != "RELA" then
      fail s!"relocation at {r.sec}+{r.offset} ({r.type} {r.sym}): in a {ty} section, not RELA"
  for r in rels do
    unless progSecs.contains r.sec || asMetadata r.sec do
      fail s!"relocation at {r.sec}+{r.offset} ({r.type} {r.sym}): applies to a section the model \
        does not have"
  let actRels := (rels.filter (progSecs.contains ·.sec)).map fun r =>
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
  -- The library's own relocations of the program, when given, must be the object's too; its
  -- folded words the model's; its labels' places the model's, the local labels `as` leaves
  -- out of the symbol table included.
  if let some lib := fixups then
    let key2 (x : String × Nat × String) := s!"{x.1}|{x.2.1}|{x.2.2}"
    let sort2 (xs : List (String × Nat × String)) := (xs.toArray.qsort fun a b => key2 a < key2 b).toList
    let (ef, lf) := (sort2 expFolded.toList, sort2 lib.folded)
    if ef != lf then
      fail s!"folded words differ from the library's: expected {(ef.filter (!lf.contains ·)).take 3} \
        missing, {(lf.filter (!ef.contains ·)).take 3} unexpected"
    for (l, place) in m.labels.toList do
      match lib.labels[l]? with
      | some p => if p != place then fail s!"label {displayName l}: the library places it at {p}, the model at {place}"
      | none => fail s!"label {displayName l}: not in the library's layout"
    for (l, _) in lib.labels.toList do
      unless m.labels.contains l do fail s!"label {displayName l}: in the library's layout, not the model's"
    -- Its local commons' offsets: the object's symbols' values in `.bss`, and the model's.
    for (n, off) in lcomm.toList do
      match lib.commons[n]? with
      | none => fail s!"local common {displayName n}: not in the library's layout"
      | some lo =>
        if lo != off then fail s!"local common {displayName n}: the library places it at .bss+{lo}, the model at {off}"
        match named.find? (·.name == displayName n) with
        | some a => if a.value != lo then
            fail s!"local common {displayName n}: the library places it at .bss+{lo}, as at {a.value}"
        | none => pure ()
    for (n, _) in lib.commons.toList do
      unless lcomm.contains n do fail s!"local common {displayName n}: in the library's layout, not the model's"
    let mf := sortR (lib.relocs.map fun (sec, off, ty, t, a) =>
      let (tg, ad) := normWith lib.labels lib.commons ty t a
      (sec, off, ty, tg, ad))
    if mf != g then
      let missing := mf.filter (!g.contains ·)
      let extra := g.filter (!mf.contains ·)
      fail s!"relocations differ from the library's fixups: missing {repr (missing.take 3)}, \
        unexpected {repr (extra.take 3)}"
  return (m.secs.size, nsyms, e.length)

/-! ## Running the tools -/

def run (cmd : String) (args : Array String) : IO (UInt32 × String × String) := do
  let o ← IO.Process.output { cmd, args }
  return (o.exitCode, o.stdout, o.stderr)

/-- Reads an object with `readelf` (`-SW`, `-sW`, `-rW`, `-nW`) and `objdump -s`; `.error` with
the message of the first tool that fails. -/
def readObj (tag obj : String) : IO (Except String Obj) := do
  let mut outs := #[]
  for (cmd, args) in [("readelf", #["-SW", obj]), ("readelf", #["-sW", "--unicode=hex", obj]),
      ("readelf", #["-rW", "--unicode=hex", obj]), ("readelf", #["-nW", obj]),
      ("objdump", #["-s", obj])] do
    let (rc, out, err) ← run cmd args
    if rc != 0 || !err.isEmpty then
      return .error s!"{tag}: {cmd} {args} fails ({rc}):\n{err}"
    outs := outs.push out
  let (secs, syms, rels, notes, contents) := (outs[0]!, outs[1]!, outs[2]!, outs[3]!, outs[4]!)
  return .ok { secs := parseSections secs, syms := parseSymbols syms, rels := parseRelocs rels,
               contents := parseContents contents, notes, relHeads := parseRelocHeads rels }

/-- The failures of the comparison of the object `o` with the model of `f`, and the counts. -/
def compareObj (oa : OracleArch A) (f : Final A) (o : Obj) (fixups : Option Fixups := none) :
    IO (Array String × Nat × Nat × Nat) := do
  let (counts, msgs) ← (compare oa f (layout oa f) o fixups).run #[]
  return (msgs, counts)

/-- Reads an object with `readelf` and `objdump` and compares it with the model. -/
def checkObj (oa : OracleArch A) (tag src obj : String) (f : Final A) (fixups : Option Fixups := none) :
    IO (Array String × Nat × Nat × Nat) := do
  match ← readObj tag obj with
  | .error e => return (#[e], 0, 0, 0)
  | .ok o =>
    let (msgs, counts) ← compareObj oa f o fixups
    return (msgs.map (s!"{tag} ({src}, {obj}): " ++ ·), counts)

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

end DataOracle
