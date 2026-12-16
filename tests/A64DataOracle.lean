/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Interface
import DataOracleCore

/-!
# The AArch64 data oracle (`lake exe a64-data-oracle`)

The AArch64 instance (`a64Oracle`) of the data oracle's core (`tests/DataOracleCore.lean`: the
generators, the layout model, the tools' parsers and the comparison), its fixtures and its
driver; `tests/aarch64/data-oracle.sh` runs it with AArch64 binutils first on `PATH`.

Every program is checked by `AArch64Asm.check` under a target (a code model and the opt-ins),
printed from the checked program (`AArch64Asm.print`), assembled with GNU `as
--fatal-warnings`, and the object is read back with `readelf -SW`, `-sW`, `-rW`, `-nW` and
`objdump -s`. Only programs the checker accepts are assembled: the random programs cycle
through the targets (non-PIC, non-PIC with `--assume-copy-relocs` and
`--assume-canonical-plt`, PIE, PIC), and each data word of a random program the checker refuses
for its target (a direct reference to a preemptible name, an `ABS32` word under PIE, …) is
replaced by a constant word of the same width before the program is assembled (`accept`; the
counts are reported). The oracle compares, against the layout model:

* every section of the program: type, flags, entry size, alignment (a section holding an
  instruction is at least 4-byte aligned), size and contents: instructions' bytes (the
  encoder's fragment, its relocated fields zero: AArch64 uses RELA; `nop` and `ret` written
  down here), and code padding, zero bytes to the word (`.p2align min(k, 2)`, data) and then
  `nop` words (`.p2alignl k`, code), which is also GNU `as`'s own fill (`.p2align k`);
* every symbol, as on x86-64 (an undefined function is `FUNC` under `Target.typedImports`,
  non-PIC with `--assume-canonical-plt`, where `AArch64Asm.print` declares its type); AAELF64's mapping symbols `$x` and `$d` are not extra symbols but
  the marks of the code and data runs, which must be the model's, byte by byte (a repeated
  mark, such as `$d` at the zero padding after data, changes nothing), each a local symbol of
  size 0, of type `TLS` in a thread-local section and `NOTYPE` elsewhere; `$d` in the
  synthesized `.eh_frame` is ignored;
* every relocation of every program section: offset, `R_AARCH64_*` type, and target (a symbol
  name, or a section offset for local ones), plus the addend; the GOT relocations are against
  the symbol;
* `.note.GNU-stack` is present with no flags, and there is no property note;
* fixtures: every relocation kind in scope (`ADR_PREL_PG_HI21`, `ADD_ABS_LO12_NC`,
  `LDST8/16/32/64_ABS_LO12_NC`, `prfm`'s `LDST64`, `CALL26`, `JUMP26`, `ADR_GOT_PAGE`,
  `LD64_GOT_LO12_NC`, `ABS64`, `ABS32`, `PREL64`, `PREL32`) with symbols and addends, under
  each code model and with the opt-ins, and the branches and `adr` `as` resolves
  (`CONDBR19`, `TSTBR14`, `ADR_PREL_LO21`, a `bl` to a local function); the mapping runs, the
  section alignment, the thread-local sections; binding, visibility and type combinations;
  string escaping; weird names; `.comm` items.

The checker's refusals are tested too (`refusals`): programs it must refuse, each with the
reason it must give, and what `as` does with the unchecked program (it accepts most of them,
which is why the checker refuses them).

The five hooks the AArch64 instance needs from `OracleArch` each have a test (`hookTests`):
the comparison with the hook set as on x86-64 must fail on a fixture that the instance passes,
or (the widths) the generator with x86-64's widths draws words the checker refuses.

No direct object is compared (the AArch64 object writer is milestone 22's).

Usage: `a64-data-oracle [quick|large] [SEED] [TMPDIR]`.
-/

open VerifiedAsm Names DataOracle AArch64Asm Kraken.AArch64

namespace A64DataOracle

abbrev A := aarch64

/-! ## Instructions and words -/

def ins {w} (op : Operation w) : Instr := ⟨w, op⟩
def L (l : String) : ConstExpr := .label l
def plus (l : String) (k : Int64) : ConstExpr := .add (.label l) (.int64 k)
def off (b : RegOrSp .W64) (k : Int64) : AddrExpr :=
  { base := b, off := .imm { imm := .int64 k, index := none } }
def offE (b : RegOrSp .W64) (e : ConstExpr) : AddrExpr :=
  { base := b, off := .imm { imm := e, index := none } }
def pre (b : RegOrSp .W64) (k : Int64) : AddrExpr :=
  { base := b, off := .imm { imm := .int64 k, index := some .Pre } }
def immE (e : ConstExpr) : ExtOrImmReg := .imm { imm := e, shift := .S0 }

/-- The encoder's bytes of an instruction, its relocated fields zero (none when it refuses
the instruction, which then fails the comparison). -/
def encBytes (i : Instr) : List UInt8 :=
  match Encode.encode i with
  | .ok f => f.bytes
  | .error _ => []

/-- `ret` (`0xd65f03c0`) and `nop` (`0xd503201f`), written down from the Arm ARM. -/
def retBytes : List UInt8 := [0xc0, 0x03, 0x5f, 0xd6]
def nopBytes : List UInt8 := [0x1f, 0x20, 0x03, 0xd5]

def pRet : PItem A := .ready (Item.instr (ins (.RET .X30))) (.bytes retBytes)
def pNop : PItem A := .ready (Item.instr (ins (.NOP (w := .W64)))) (.bytes nopBytes)
/-- An instruction, with the encoder's bytes. -/
def pIns (i : Instr) : PItem A := .ready (Item.instr i) (.bytes (encBytes i))
/-- An instruction with its relocations (offset in the instruction, type, symbol, addend). -/
def pRel (i : Instr) (rels : List (Nat × String × String × Int)) : PItem A :=
  .ready (Item.instr i) (.code (encBytes i) rels)

/-- One instruction of a generated function's body (no symbol: the relocated forms are the
fixtures'): `add #imm`, `movz`, a pair store with writeback, a load from the stack, `bti`. -/
def genInstr : Gen Instr := do
  match ← below 5 with
  | 0 => return ins (.ADD_e (w := .W64) .X0 .X1 (immE (.int64 (Int64.ofNat (← below 4096)))))
  | 1 => return ins (.MOVZ (w := .W64) .X2 (.int64 (Int64.ofNat (← below 65536))) .LSL16)
  | 2 => return ins (.STP (w := .W64) .X29 .X30 (pre .SP (-16)))
  | 3 => return ins (.LDR (w := .W64) .X0 (.addr (off .SP (Int64.ofNat (8 * (← below 512))))))
  | _ => return ins (.BTI .C)

/-- A generated function's body before its `.loc` and `ret`: up to three `nop`s and maybe one
other instruction. -/
def genFnBody : Gen (List (PItem A)) := do
  let mut out := #[]
  for _ in [0:← below 4] do out := out.push pNop
  if ← chance 1 2 then out := out.push (pIns (← genInstr))
  return out.toList

def relocType (pc : Bool) (n : Nat) : String :=
  (if pc then "R_AARCH64_PREL" else "R_AARCH64_ABS") ++ toString (8 * n)

/-- The padding aligning code at offset `off` to `2 ^ k`, whatever the fill: zero bytes to the
next multiple of `2 ^ min(k, 2)` (data: `as` marks them `$d`), then `nop` words (code). -/
def codePad (off k : Nat) : List (Bool × List UInt8) :=
  let a := 2 ^ min k 2
  let z := (a - off % a) % a
  let n := (2 ^ k - (off + z) % 2 ^ k) % 2 ^ k
  [(false, List.replicate z 0), (true, (List.replicate (n / 4) nopBytes).flatten)]

/-! ## The AArch64 instance -/

/-- The data oracle on AArch64: no data-word relocation modifiers (`genModWord` draws an
`ABS64` word instead), absolute words of 4 and 8 bytes, instructions aligned to 4, `$x`/`$d`
mapping symbols (`TLS` in thread-local sections), and no notes. `as` adds `$d` in the
`.eh_frame` it synthesizes, and in a `.bss` it makes only for local common symbols (where `$d`
is ignored: a `.bss` of the program is a program section, whose mapping symbols are judged by
their runs); and it keeps `.L` labels for references into mergeable sections. -/
def a64Oracle : OracleArch A where
  genFnBody := genFnBody
  ret := pRet
  instrLog2Align := 2
  absWordWidths := [4, 8]
  constWord n v := .kraken (.word n (.int64 (Int64.ofInt v)))
  absWord n t a := .kraken (.word n (.add (.label t) (.int64 (Int64.ofInt a))))
  pcWord n t a :=
    .kraken (.word n (.sub (.add (.label t) (.int64 (Int64.ofInt a))) .before_current_instruction))
  diffWord n l1 l2 := .kraken (.word n (.sub (.label l1) (.label l2)))
  genModWord := do return .abs 8 (← below 1000) ((← below 17 : Nat) - 8 : Int)
  dataRelocType := relocType
  codePad _ off k _ := codePad off k
  ignoredSymbol sec n :=
    n.startsWith ".L" || (n == "$d" && (sec == ".eh_frame" || sec == ".bss"))
  mappingKind := some fun n => if n == "$x" then some true else if n == "$d" then some false else none
  mappingType s := if s.isTls then "TLS" else "NOTYPE"
  noteIssues _ notes :=
    if (notes.toList.all Char.isWhitespace) then [] else [s!"unexpected notes, readelf -n:\n{notes}"]

/-! ## Accepted programs -/

/-- The targets the random programs cycle through. -/
def targets : Array (String × Target) := #[
  ("non-PIC", {}),
  ("non-PIC, opt-ins", { assumeCopyRelocs := true, assumeCanonicalPlt := true }),
  ("PIE", { codeModel := .pie }),
  ("PIC", { codeModel := .pic })]

def errText (es : Array AArch64Asm.Error) : List String := es.toList.take 3 |>.map toString

/-- The finalised program with each data word the checker refuses under `t` replaced by a
constant word of the same width, until it accepts the program (a replacement may withdraw the
evidence another reference relied on, so this repeats); the number of words replaced. The
errors are those of a refusal at anything else than a deferred data word, which the generator
must not produce. -/
def accept (t : Target) (f : Final A) : Final A × Nat × Array AArch64Asm.Error := Id.run do
  let mut f := f
  let mut replaced := 0
  for _ in [0:20] do
    let es := checkErrors t f.prog
    if es.isEmpty then return (f, replaced, #[])
    let mut at_ : Std.HashSet (Nat × Nat) := {}
    for e in es do
      match e.itemPos? with
      | some (.item si ii) => at_ := at_.insert (si, ii)
      | _ => return (f, replaced, es)
    let exps := f.exps.toArray
    let mut secs := #[]
    let mut newExps := #[]
    for ((sec, si), (sn, es')) in f.prog.sections.zipIdx.zip exps.toList do
      let mut items := #[]
      let mut ex := #[]
      for ((it, e), ii) in (sec.items.zip es').zipIdx do
        if at_.contains (si, ii) then
          match e with
          | .absW n .. | .pcW n .. | .diffW n .. =>
            items := items.push (a64Oracle.constWord n 0)
            ex := ex.push (Exp.bytes (expectLE n 0))
            replaced := replaced + 1
          | _ => return (f, replaced, es)
        else
          items := items.push it
          ex := ex.push e
      secs := secs.push { sec with items := items.toList }
      newExps := newExps.push (sn, ex.toList)
    f := { f with prog := { f.prog with sections := secs.toList }, exps := newExps.toList }
  return (f, replaced, checkErrors t f.prog)

/-! ## Fixtures -/

/-- A global object `n` of `size` bytes at its label. -/
def objSym (n : String) (size : Nat) (b : Binding := .global) (v : Visibility := .default)
    (al : Nat := 0) : Symbol :=
  { name := n, binding := b, visibility := v, type := .object,
    definition := some (.atLabel (.bytes size) al) }

def fnSym (n endL : String) (b : Binding := .global) (v : Visibility := .default) : Symbol :=
  { name := n, binding := b, visibility := v, type := .function,
    definition := some (.atLabel (.untilLabel endL)) }

/-- A word with its expectation, the target named. -/
def wAbs (n : Nat) (t : String) (a : Int) : PItem A :=
  .ready (a64Oracle.absWord n t a) (.absW n t a)
def wPc (n : Nat) (t : String) (a : Int) : PItem A :=
  .ready (a64Oracle.pcWord n t a) (.pcW n t a)

/-- `ldr x1, [x0, e]`, `str x1, [x0, e]`, and the narrower loads, with `e` as the offset. -/
def ldrX (e : ConstExpr) : Instr := ins (.LDR (w := .W64) .X1 (.addr (offE .X0 e)))
def ldrW (e : ConstExpr) : Instr := ins (.LDR (w := .W32) .W1 (.addr (offE .X0 e)))
def ldrb (e : ConstExpr) : Instr := ins (.LDRB .W1 (offE .X0 e))
def ldrh (e : ConstExpr) : Instr := ins (.LDRH .W1 (offE .X0 e))
def strX (e : ConstExpr) : Instr := ins (.STR (w := .W64) .X1 (offE .X0 e))
def addLo (e : ConstExpr) : Instr := ins (.ADD_e (w := .W64) .X0 .X0 (immE e))
def adrp (e : ConstExpr) : Instr := ins (.ADRP .X0 e)
def gotPage (s : String) : Instr := ins (.ADRP .X2 (.pg_hi21 (.sym .got s)))
def gotLo (s : String) : Instr := ins (.LDR (w := .W64) .X2 (.addr (offE .X2 (.lo12 (.sym .got s)))))

def r (ty : String) (sym : String) (a : Int := 0) : Nat × String × String × Int :=
  (0, s!"R_AARCH64_{ty}", sym, a)

/-- The data the reference fixtures name: `d` (a global object of 32 bytes), `.Ld` (a local
label in it), `h` (hidden, 16 bytes), `lo` (local, 16 bytes), in `.data`, 8-aligned. -/
def refData : Array (PItem A) :=
  #[pAlign 3, pLabel "d", pZero 8, pLabel ".Ld", pZero 24, pLabel "h", pZero 16, pLabel "lo",
    pZero 16]

def refSyms : List Symbol :=
  [objSym "d" 32 (al := 3), objSym "h" 16 (v := .hidden), objSym "lo" 16 (b := .«local»)]

/-- Every in-scope relocation kind from code, to names the code model lets the program reach
directly (`direct`, under every code model: hidden, local, a local label) and through the GOT
(global names), with addends; and the branches and `adr` `as` resolves within the section, with
the encoder's bytes of the same instruction with its literal displacement. -/
def kindsCode (direct : List String) (gotSyms : List String) (callSyms : List String) :
    Array (PItem A) := Id.run do
  let mut out := #[pAlign 2, pLabel "f"]
  for (s, k) in direct.zipIdx do
    let a : Int64 := Int64.ofNat (8 * (k % 2))
    out := out ++ #[
      pRel (adrp (plus s a)) [r "ADR_PREL_PG_HI21" s a.toInt],
      pRel (addLo (.lo12 (plus s a))) [r "ADD_ABS_LO12_NC" s a.toInt],
      pRel (ldrb (.lo12 (plus s (a + 1)))) [r "LDST8_ABS_LO12_NC" s (a.toInt + 1)],
      pRel (ldrh (.lo12 (plus s (a + 2)))) [r "LDST16_ABS_LO12_NC" s (a.toInt + 2)],
      pRel (ldrW (.lo12 (plus s (a + 4)))) [r "LDST32_ABS_LO12_NC" s (a.toInt + 4)],
      pRel (ldrX (.lo12 (plus s a))) [r "LDST64_ABS_LO12_NC" s a.toInt],
      pRel (strX (.lo12 (L s))) [r "LDST64_ABS_LO12_NC" s],
      pRel (ins (.PRFM .pldl1keep (offE .X0 (.lo12 (plus s 8))))) [r "LDST64_ABS_LO12_NC" s 8]]
  for s in gotSyms do
    out := out ++ #[pRel (gotPage s) [r "ADR_GOT_PAGE" s], pRel (gotLo s) [r "LD64_GOT_LO12_NC" s]]
  for s in callSyms do
    out := out ++ #[pRel (ins (.BL (L s))) [r "CALL26" s], pRel (ins (.B (L s))) [r "JUMP26" s]]
  -- Resolved by `as`: each to `.Lt`, 4 instructions on from the first.
  out := out ++ #[
    .ready (Item.instr (ins (.B_cond .EQ (L ".Lt")))) (.bytes (encBytes (ins (.B_cond .EQ (.int64 16))))),
    .ready (Item.instr (ins (.CBZ (w := .W64) .X0 (L ".Lt"))))
      (.bytes (encBytes (ins (.CBZ (w := .W64) .X0 (.int64 12))))),
    .ready (Item.instr (ins (.TBZ (w := .W32) .W0 3 (L ".Lt"))))
      (.bytes (encBytes (ins (.TBZ (w := .W32) .W0 3 (.int64 8))))),
    .ready (Item.instr (ins (.ADR .X0 (L ".Lt")))) (.bytes (encBytes (ins (.ADR .X0 (.int64 4))))),
    pLabel ".Lt",
    .ready (Item.instr (ins (.BL (L "lf")))) (.bytes (encBytes (ins (.BL (.int64 8))))),
    pRet, pLabel "lf", pRet, pLabel ".Llf_end", pRet, pLabel ".Lf_end"]
  return out

/-- Data words of every kind, to names the code model lets the program reach directly. -/
def kindsWords (abs32 : Bool) : Array (PItem A) :=
  #[pAlign 3, pLabel "w", wAbs 8 "d" 16, wAbs 8 ".Ld" (-8), wAbs 8 "h" 4, wAbs 8 "lo" 8,
    wAbs 8 "lcm" 8, wAbs 8 "hcm" 0] ++
  (if abs32 then #[wAbs 4 "d" 4, wAbs 4 "lo" (-4), wAbs 4 "hx" 64] else #[pZero 12]) ++
  #[wPc 4 "h" 0, wPc 8 "lo" 4, wPc 4 "w" 0, wPc 8 ".Lw" 0, pLabel ".Lw", pZero 4]

def kindsSyms : List Symbol :=
  refSyms ++ [fnSym "f" ".Lf_end", fnSym "lf" ".Llf_end" (b := .«local»),
    { name := "hx", visibility := .hidden },
    { name := "ext", type := .function }, { name := "eo", type := .object },
    { name := "lcm", binding := .«local», type := .object, definition := some (.common 16 8) },
    { name := "hcm", visibility := .hidden, type := .object, definition := some (.common 16 8) },
    objSym "w" 72 (v := .hidden) (al := 3)]

/-- The relocation kinds under the code model `cm` (`nonPic`: `ABS32` words too; `pic`: the
global definitions `d` and `f` are preemptible, so they are reached through the GOT and the
PLT). -/
def kindsProgram (cm : CodeModel) : Draft A :=
  let direct := if cm == .pic then ["h", "lo", ".Ld", "hx"] else ["d", "h", "lo", ".Ld", "hx"]
  { sections := #[(.text, kindsCode direct ["d", "ext", "eo"] ["f", "ext"]), (.data, refData),
      (.custom ".data.rel.ro" { write := true }, kindsWords (cm == .nonPic))],
    symbols := kindsSyms.toArray }

/-- Copy relocations and canonical PLT entries (`--assume-copy-relocs`,
`--assume-canonical-plt`, non-PIC): direct references to an extern object `eo` and to an extern
function `ef`, which the program's `adrp` forces. -/
def copyProgram : Draft A :=
  { sections := #[(.text, #[pLabel "f",
      pRel (adrp (L "eo")) [r "ADR_PREL_PG_HI21" "eo"], pRel (ldrX (.lo12 (L "eo"))) [r "LDST64_ABS_LO12_NC" "eo"],
      pRel (adrp (plus "eo" 8)) [r "ADR_PREL_PG_HI21" "eo" 8],
      pRel (adrp (L "ef")) [r "ADR_PREL_PG_HI21" "ef"], pRel (addLo (.lo12 (L "ef"))) [r "ADD_ABS_LO12_NC" "ef"],
      pRet, pLabel ".Lf_end"]),
      (.data, #[pAlign 3, wAbs 8 "eo" 0, wAbs 8 "ef" 0, wAbs 4 "eo" 4, wPc 4 "ef" 0])],
    symbols := #[fnSym "f" ".Lf_end", { name := "eo", type := .object }, { name := "ef", type := .function }] }

/-- Mapping runs and alignment: in `.text`, code, data, zero padding after data (a repeated `$d`
and then `$x` at the `nop`s), data at a word, `as`'s own fill after data; a section of one
`ret` (aligned to 4 by the instruction alone); an executable section of data only; CFI (`$d` in
`.eh_frame`); data and padding in `.data`, `.tdata` and `.tbss` (`$d` of type `TLS`). -/
def mappingProgram : Draft A :=
  { sections := #[
      (.text, #[pLabel "m", pRet, pBytes [1], pAlign 4, pRet, pBytes [1, 2], pAlign 4 .assembler,
        pRet, pAlign 3, pInt 4 7, pAlign 2, pAlign 4, pRet, pZero 3, pAlign 2, pNop,
        pLabel ".Lm_end"]),
      (.custom ".text.one" { exec := true }, #[pLabel "one", pRet, pLabel ".Lone_end"]),
      (.custom ".text.data" { exec := true }, #[pBytes [1, 2, 3]]),
      (.custom ".text.cfi" { exec := true }, #[pLabel "c", pCfi .startproc, pNop,
        pCfi (.defCfaOffset 16), pRet, pCfi .endproc, pLabel ".Lc_end"]),
      (.data, #[pBytes [1], pAlign 3, pInt 8 5, pZero 4]),
      (.tdata, #[pLabel "td", pInt 1 9, pAlign 3, pInt 8 1]),
      (.tbss, #[pLabel "tb", pZero 1, pAlign 3, pZero 8])],
    symbols := #[fnSym "m" ".Lm_end", fnSym "one" ".Lone_end", fnSym "c" ".Lc_end",
      { name := "td", type := .tlsObject, definition := some (.atLabel (.bytes 16)) },
      { name := "tb", type := .tlsObject, definition := some (.atLabel (.bytes 16)) }] }

/-- Every binding × visibility × type combination, in its section kind; commons and imports;
data words to some of them (non-PIC). -/
def comboProgram : Draft A := Id.run do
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
                            definition := some (.atLabel (.bytes 4) 2) }
    secs := secs.push (sec, items)
  for (v, j) in [Visibility.default, .protected, .hidden, .internal].zipIdx do
    syms := syms.push { name := s!"com{j}", visibility := v, type := .object,
                        definition := some (.common 24 16) }
    syms := syms.push { name := s!"und{j}", visibility := v }
    syms := syms.push { name := s!"wund{j}", binding := .weak, visibility := v }
  syms := syms.push { name := "lcom1", binding := .«local», type := .object, definition := some (.common 3 1) }
  syms := syms.push { name := "lcom2", binding := .«local», type := .object, definition := some (.common 40 32) }
  -- Words to a local, a global and a hidden data symbol, and a difference.
  secs := secs.push (.data, #[pAlign 3, wAbs 8 "c8" 1, wAbs 8 "c9" 2, wAbs 4 "c12" 0, wPc 4 "c10" 0,
    wPc 8 "c13" 0, .diff 4 0 1])
  return { sections := secs, symbols := syms, files := [], opts := {} }

/-- `.comm` items (`Item.comm`), as in the x86-64 fixture: placed in code, data, `.bss` and a
mergeable section, in another order than the symbol table's, two left unplaced; data words to
each (non-PIC with the opt-ins, for the commons of default visibility). -/
def commProgram : Draft A :=
  let pComm (l : String) : PItem A := .ready (Item.comm l) .nothing
  { sections := #[
      (.bss, #[pZero 3, pComm "lc2", pAlign 3, pComm "gc", pLabel "b0", pZero 5]),
      (.text, #[pLabel "f", pRet, pLabel ".Lf_end", pComm "lc1"]),
      (.rodataCst8, #[pComm "lc3", pZero 8]),
      (.data, #[pAlign 3, pLabel "d0", wAbs 8 "lc1" 0, wAbs 8 "lc2" 0, wAbs 8 "lc3" 0, wAbs 8 "lc4" 0,
        wAbs 8 "gc" 0, wAbs 8 "gu" 0])]
    symbols := #[
      { name := "lc1", binding := .«local», type := .object, definition := some (.common 8 8) },
      { name := "lc2", binding := .«local», type := .object, definition := some (.common 3 1) },
      { name := "lc3", binding := .«local», type := .object, definition := some (.common 4 16) },
      { name := "lc4", binding := .«local», type := .object, definition := some (.common 2 2) },
      { name := "gc", visibility := .hidden, type := .object, definition := some (.common 16 16) },
      { name := "gu", type := .object, definition := some (.common 1 1) },
      { name := "b0", type := .object, definition := some (.atLabel (.bytes 5) 3) },
      fnSym "f" ".Lf_end",
      { name := "d0", type := .object, definition := some (.atLabel (.bytes 48) 3) }]
    opts := {} }

/-- Every byte value (each followed by `7`), long strings, quotes and backslashes, and every
standard section kind. -/
def stringProgram : Draft A :=
  let all := (List.range 256).map (·.toUInt8)
  let allAscii : List UInt8 := (List.range 256).flatMap fun b => [b.toUInt8, 0x37]
  let tricky : List UInt8 := [0x22, 0x5c, 0x5c, 0x22, 0x30, 0x00, 0x31, 0x5c, 0x30, 0x0a, 0x37]
  let long := (List.range 5000).map fun i => (i * 7 % 256).toUInt8
  let ints := [1, 2, 4, 8].flatMap fun n =>
    let b := 8 * n
    [0, 1, -1, 2 ^ (b - 1) - 1, -(2 ^ (b - 1)), 2 ^ b - 1, 2 ^ (b - 1)].map (pInt n)
  { sections := #[
      (.rodata, #[pLabel "all", pBytes all, pLabel "tricky", pBytes tricky, pLabel "long",
        pBytes long, pLabel "allascii", pBytes allAscii]),
      (.rodataStr, #[pLabel ".Ls", pBytes ("hello\n\"w\\orld\"".toUTF8.toList ++ [0])]),
      (.rodataCst16, #[pLabel ".Lc16", pBytes (expectLE 16 (2 ^ 127 + 5))]),
      (.data, #[pLabel "ints"] ++ ints.toArray ++ #[
        .ready (Item.float32Bits 0x7fc00001) (.bytes (expectLE 4 0x7fc00001)),
        .ready (Item.float64Bits 0xfff0000000000000) (.bytes (expectLE 8 0xfff0000000000000)),
        a64Oracle.pConstWord 8 Int64.minValue, a64Oracle.pConstWord 4 (-1),
        a64Oracle.pConstWord 2 65535, a64Oracle.pConstWord 1 (-128)]),
      (.bss, #[pAlign 6, pLabel "b", pZero 100]),
      (.text, #[pAlign 4, pLabel "f", pRet, pAlign 3, pLabel ".L0_0"])],
    symbols := #[{ name := "all", type := .object, definition := some (.atLabel (.bytes 256)) },
      { name := "tricky", binding := .«local», type := .object,
        definition := some (.atLabel (.bytes tricky.length)) },
      { name := "long", binding := .weak, type := .object, definition := some (.atLabel (.bytes 5000)) },
      { name := "allascii", type := .object, definition := some (.atLabel (.bytes 512)) },
      { name := "ints", type := .object, definition := some (.atLabel (.bytes 60)) },
      { name := "b", type := .object, definition := some (.atLabel (.bytes 100) 6) },
      { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".L0_0") 4) }],
    files := ["str\"ing\\s.c"] }

/-- Unusual symbol and section names (data words refer to them: data words quote names; the
checker refuses names needing quotes in instructions, which Kraken's printer does not quote). -/
def nameProgram : Draft A :=
  let names := ["a b", "q\"uote", "back\\slash", "dollar$", "$lead", "a$1", "mid$dle", "at-sym",
    "9digit", ".dot", "é€😀", "#hash", "comma,", "colon:", "plus+minus-", "(paren)", "semi;",
    "tab-free~`'", "."]
  let secs := names.zipIdx.map fun (n, i) =>
    let s : SectionName := if i % 2 == 0 then .data else .custom "my sec, \"q\" \\" { write := true }
    (s, #[pLabel n, pInt 4 i, pZero 4, wAbs 8 n 0])
  { sections := secs.toArray,
    symbols := (names.zipIdx.map fun (n, i) =>
      { name := n, binding := if i % 3 == 0 then .«local» else if i % 3 == 1 then .global else .weak,
        type := .object, definition := some (.atLabel (.bytes 4)) }).toArray ++
      #[{ name := "undef \"x\"" }, { name := "ünd" }] }

/-- The fixtures, each with its target. -/
def fixtures : List (String × Draft A × Target) :=
  [("kinds", kindsProgram .nonPic, {}), ("kinds-pie", kindsProgram .pie, { codeModel := .pie }),
   ("kinds-pic", kindsProgram .pic, { codeModel := .pic }),
   ("copy", copyProgram, { assumeCopyRelocs := true, assumeCanonicalPlt := true }),
   ("mapping", mappingProgram, {}), ("combos", comboProgram, {}),
   ("comm", commProgram, { assumeCopyRelocs := true, assumeCanonicalPlt := true }),
   ("strings", stringProgram, {}), ("names", nameProgram, {})]

/-! ## Refusals -/

/-- A program the checker must refuse: its target, a part of the reason it must give, and
whether GNU `as` accepts the unchecked program (printed with `Program.print`). -/
structure Refusal where
  tag : String
  draft : Draft A
  target : Target := {}
  reason : String
  asAccepts : Bool

/-- A function `f` with `items` after its first instruction, `d`, `h` and `lo` in `.data`. -/
def refProg (items : Array (PItem A)) (extra : Array (SectionName × Array (PItem A)) := #[])
    (syms : List Symbol := []) : Draft A :=
  { sections := #[(.text, #[pLabel "f", pNop] ++ items ++ #[pRet, pLabel ".Lf_end"]),
      (.data, refData)] ++ extra,
    symbols := (refSyms ++ [fnSym "f" ".Lf_end"] ++ syms).toArray }

def refusals : List Refusal := [
  { tag := "narrow-word", draft := refProg #[] #[(.rodata, #[.ready (a64Oracle.absWord 2 "d" 0) (.absW 2 "d" 0)])],
    reason := "a data word outside the supported shapes", asAccepts := true },
  { tag := "got-local", draft := refProg #[pIns (gotPage "lo"), pIns (gotLo "lo")],
    reason := "which has local binding", asAccepts := true },
  { tag := "mapping-name", draft := refProg #[] #[(.rodata, #[pLabel "$d", pZero 4])]
      [objSym "$d" 4], reason := "reserved for AAELF64 mapping symbols", asAccepts := true },
  { tag := "instr-offset", draft := refProg #[pBytes [1]],
    reason := "not a multiple of 4", asAccepts := true },
  { tag := "abs32-pie", draft := refProg #[] #[(.data, #[wAbs 4 "h" 0])],
    target := { codeModel := .pie }, reason := "4-byte absolute data word", asAccepts := true },
  { tag := "text-reloc", draft := refProg #[] #[(.rodata, #[pAlign 3, wAbs 8 "h" 0])],
    target := { codeModel := .pie }, reason := "writable", asAccepts := true },
  { tag := "preemptible", draft := refProg #[pIns (adrp (L "ext"))] #[] [{ name := "ext" }],
    reason := "it may be in a shared library", asAccepts := true },
  { tag := "nullable-call", draft := refProg #[pIns (ins (.BL (L "wk")))] #[]
      [{ name := "wk", binding := .weak }], reason := "weak", asAccepts := true },
  { tag := "fold-weak", draft := refProg #[] #[(.custom ".data.w" { write := true },
      #[pLabel "wd", pZero 4, wPc 4 "wd" 0])] [objSym "wd" 4 (b := .weak)],
    reason := "weak", asAccepts := true },
  { tag := "non-alloc", draft := refProg #[pIns (adrp (L ".Ln"))]
      #[(.custom ".nl" { alloc := false }, #[pLabel ".Ln", pZero 8])],
    reason := "non-allocated", asAccepts := true },
  { tag := "quoted-instr", draft := refProg #[pIns (ins (.BL (L "a b")))] #[] [{ name := "a b" }],
    reason := "quot", asAccepts := false },
  { tag := "got-addend", draft := refProg #[pIns (ins (.ADRP .X0 (.pg_hi21 (.add (.sym .got "d") (.int64 8)))))],
    reason := "bare symbol", asAccepts := false },
  { tag := "lo12-misaligned", draft := refProg #[pIns (adrp (L "d")), pIns (ldrX (.lo12 (plus "d" 4)))],
    reason := "multiple of", asAccepts := true }]

/-- The checker refuses the program giving the reason, and `as` accepts or rejects the unchecked
program as recorded. -/
def runRefusal (dir : String) (rf : Refusal) : IO (Array String) := do
  let f := rf.draft.finalize a64Oracle
  let es := checkErrors rf.target f.prog
  let text := es.toList.map toString
  let mut msgs := #[]
  if es.isEmpty then msgs := msgs.push s!"refusal {rf.tag}: the checker accepts it"
  else unless text.any (fun t => (t.splitOn rf.reason).length > 1) do
    msgs := msgs.push s!"refusal {rf.tag}: the checker refuses it, but not for {rf.reason}: {text.take 3}"
  let src := s!"{dir}/refused-{rf.tag}.s"
  IO.FS.writeFile src (f.prog.print f.opts)
  let (rc, _, err) ← run "as" #["--fatal-warnings", src, "-o", s!"{dir}/refused-{rf.tag}.o"]
  if (rc == 0) != rf.asAccepts then
    let did := if rc == 0 then "accepts" else "rejects"
    let want := if rf.asAccepts then "accept" else "reject"
    msgs := msgs.push s!"refusal {rf.tag}: as {did} it ({src}), expected it to {want}: {err}"
  return msgs

/-! ## Driver -/

/-- Checks one program under `t` (a random one made acceptable first, `accept`), prints the
checked program, assembles it and compares the object with the model. Returns the error
messages, the counts and the number of words replaced. -/
def runOne (dir tag : String) (d : Draft A) (t : Target) (fixture : Bool := false) :
    IO (Array String × (Nat × Nat × Nat) × Nat) := do
  let f := d.finalize a64Oracle
  if fixture && f.dropped > 0 then
    return (#[s!"{tag}: finalize dropped {f.dropped} deferred words"], (0, 0, 0), 0)
  -- `AArch64Asm.print` types the undefined functions under `Target.typedImports`.
  let f := { f with opts := { f.opts with typedImports := t.typedImports } }
  let (f, replaced, es) := if fixture then (f, 0, checkErrors t f.prog) else accept t f
  if !es.isEmpty then
    return (#[s!"{tag}: the checker refuses the generated program: {errText es}"], (0, 0, 0), replaced)
  let c ← match AArch64Asm.check t f.prog with
    | .ok c => pure c
    | .error es => return (#[s!"{tag}: check fails: {errText es}"], (0, 0, 0), replaced)
  let src := s!"{dir}/{tag}.s"
  let obj := s!"{dir}/{tag}.o"
  IO.FS.writeFile src (AArch64Asm.print c f.opts)
  let (rc, _, err) ← run "as" #["--fatal-warnings", src, "-o", obj]
  if rc != 0 then return (#[s!"{tag}: as fails ({src}):\n{err}"], (0, 0, 0), replaced)
  let (msgs, counts) ← checkObj a64Oracle tag src obj f
  return (msgs, counts, replaced)

/-! ## The hooks' tests -/

/-- Whether `msgs` has a message containing `s`. -/
def mentions (msgs : Array String) (s : String) : Bool := msgs.any fun m => (m.splitOn s).length > 1

/-- A mapping symbol `n` at `value` in the section `sec` of `o` (local, `NOTYPE`, size 0). -/
def _root_.DataOracle.Obj.withMark (o : Obj) (sec n : String) (value : Nat) : Obj :=
  match o.secs.find? (·.name == sec) with
  | some a =>
    let m : ASym := { value := value, size := 0, type := "NOTYPE", bind := "LOCAL",
                      vis := "DEFAULT", ndx := toString a.idx, name := n }
    { o with syms := o.syms ++ [m] }
  | none => o

/-- The tests of the five hooks of `OracleArch` the AArch64 instance needs, on the object of
the `mapping` fixture (in `dir`) and on generated programs: for each, the comparison with the
hook as x86-64 has it fails, and with the instance's passes. -/
def hookTests (dir : String) (seed : UInt64) : IO (Array String) := do
  let f := mappingProgram.finalize a64Oracle
  let o ← match ← readObj "mapping" s!"{dir}/mapping.o" with
    | .ok o => pure o
    | .error e => return #[s!"hooks: {e}"]
  let mut msgs := #[]
  let (base, _) ← compareObj a64Oracle f o
  if !base.isEmpty then msgs := msgs.push s!"hooks: the mapping fixture fails: {base.toList.take 3}"
  -- 1. Absolute word widths: with x86-64's, the generator draws 1- and 2-byte symbolic words,
  -- which the checker refuses; with AArch64's it draws none.
  let narrow (d : Draft A) := d.sections.any fun (_, ps) => ps.any fun
    | .abs n .. => n != 4 && n != 8
    | _ => false
  let wide := (List.range 200).map fun i => randomDraft { a64Oracle with absWordWidths := [1, 2, 4, 8] }
    (seed * 1000003 + UInt64.ofNat i)
  let refused := wide.filter fun d =>
    narrow d && (checkErrors {} (d.finalize a64Oracle).prog).any fun e =>
      ((toString e).splitOn "a data word outside the supported shapes").length > 1
  if refused.isEmpty then
    msgs := msgs.push "hooks (widths): with 1- and 2-byte absolute words, no program is refused for them"
  let own := (List.range 200).map fun i => randomDraft a64Oracle (seed * 1000003 + UInt64.ofNat i)
  if own.any narrow then msgs := msgs.push "hooks (widths): the generator draws a 1- or 2-byte absolute word"
  -- 2. Section alignment: without the instruction alignment, `.text.one` (one `ret`) is 1-aligned.
  let (m2, _) ← compareObj { a64Oracle with instrLog2Align := 0 } f o
  unless mentions m2 "section .text.one" do
    msgs := msgs.push s!"hooks (alignment): .text.one passes without the instruction alignment: {m2.toList.take 2}"
  -- 3. Mapping runs: `as` repeats `$d` at the zero padding after data in `.text`, which the runs
  -- accept; a repeated `$x` is accepted too, but a `$d` at an instruction is not.
  let text := o.secs.find? (·.name == ".text")
  let marks := (o.syms.filter fun a => text.any (toString ·.idx == a.ndx) &&
      (a.name == "$x" || a.name == "$d")).map (fun a => (a.value, a.name))
  let sorted := (marks.toArray.qsort fun a b => a.1 < b.1).toList
  unless (sorted.zip sorted.tail).any (fun (a, b) => a.2 == b.2) do
    msgs := msgs.push s!"hooks (runs): as repeats no mapping symbol in .text: {sorted}"
  let xs := (marks.filter (·.2 == "$x")).map (·.1)
  let (m3a, _) ← compareObj a64Oracle f (xs.foldl (fun o v => o.withMark ".text" "$x" v) o)
  unless m3a.isEmpty do msgs := msgs.push s!"hooks (runs): repeated $x refused: {m3a.toList.take 2}"
  -- (`ret` at 16, after the padding's `nop`s.)
  let (m3b, _) ← compareObj a64Oracle f (o.withMark ".text" "$d" 16)
  unless mentions m3b "section .text byte 16: mapped as data" do
    msgs := msgs.push s!"hooks (runs): a $d at an instruction passes: {m3b.toList.take 2}"
  let (m3c, _) ← compareObj a64Oracle f (o.withMark ".data" "$x" 0)
  unless mentions m3c "section .data byte 0: mapped as code" do
    msgs := msgs.push s!"hooks (runs): a $x in .data passes: {m3c.toList.take 2}"
  -- 4. Ignored symbols, by section: `$d` in `.eh_frame` is ignored only there.
  let (m4, _) ← compareObj { a64Oracle with ignoredSymbol := fun _ _ => false } f o
  unless mentions m4 "unexpected symbol $d" do
    msgs := msgs.push s!"hooks (ignored): the $d of .eh_frame passes without the hook: {m4.toList.take 2}"
  if !(o.secs.any (·.name == ".eh_frame")) then
    msgs := msgs.push "hooks (ignored): the mapping fixture has no .eh_frame"
  -- 5. Mapping symbol type: `TLS` in `.tdata` and `.tbss`.
  let (m5, _) ← compareObj { a64Oracle with mappingType := fun _ => "NOTYPE" } f o
  unless mentions m5 "mapping symbol $d at .tdata" && mentions m5 "mapping symbol $d at .tbss" do
    msgs := msgs.push s!"hooks (type): TLS mapping symbols pass as NOTYPE: {m5.toList.take 2}"
  return msgs

def main (args : List String) : IO UInt32 := do
  let mode := args[0]?.getD "quick"
  let seed := (args[1]?.bind String.toNat?).getD 20261216
  let dir ← match args[2]? with
    | some d => pure d
    | none => do
      let d := "tmp-tests/a64-data-oracle"
      IO.FS.createDirAll d
      pure d
  let n := if mode == "large" then 5000 else 200
  let random := (List.range n).map fun i =>
    (s!"r{i}", randomDraft a64Oracle (UInt64.ofNat (seed * 1000003 + i)), (targets[i % targets.size]!).2)
  let du (d : Draft A) : Draft A := { d with opts := { d.opts with declsAtUse := true } }
  let declsAtUse := (fixtures.filter fun x => !x.2.1.symbols.isEmpty).map (fun (t, d, tg) => (s!"u-{t}", du d, tg)) ++
    (random.take (n / 4)).map fun (t, d, tg) => (s!"u-{t}", du d, tg)
  let asFill := (List.range (n / 4)).map fun i =>
    (s!"a{i}", randomDraft a64Oracle (UInt64.ofNat (seed * 1000003 + 500009 + i)) (printOpts := true),
      (targets[i % targets.size]!).2)
  let mut failures := 0
  let mut totals := (0, 0, 0)
  let mut replaced := 0
  let mut words := 0
  for ((tag, d, t), k) in (fixtures ++ random ++ declsAtUse ++ asFill).zipIdx do
    let (msgs, (ns, nsy, nr), rp) ← runOne dir tag d t (fixture := k < fixtures.length)
    totals := (totals.1 + ns, totals.2.1 + nsy, totals.2.2 + nr)
    replaced := replaced + rp
    words := words + rp + nr
    if !msgs.isEmpty then
      failures := failures + 1
      for msg in msgs.toList.take 10 do IO.eprintln s!"FAIL {msg}"
  for rf in refusals do
    let msgs ← runRefusal dir rf
    if !msgs.isEmpty then
      failures := failures + 1
      for msg in msgs.toList do IO.eprintln s!"FAIL {msg}"
  let hm ← hookTests dir (UInt64.ofNat seed)
  if !hm.isEmpty then
    failures := failures + 1
    for msg in hm.toList do IO.eprintln s!"FAIL {msg}"
  let progs := fixtures.length + n + declsAtUse.length + asFill.length
  IO.println s!"a64-data-oracle ({mode}, seed {seed}): {progs} programs, {totals.1} sections, \
    {totals.2.1} symbols, {totals.2.2} relocations checked; {replaced} refused data words \
    replaced by constants; {refusals.length} refusals; the five OracleArch hooks tested; \
    {failures} failing programs"
  return if failures == 0 then 0 else 1

end A64DataOracle

def main (args : List String) : IO UInt32 := A64DataOracle.main args
