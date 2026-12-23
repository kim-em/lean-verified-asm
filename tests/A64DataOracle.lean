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
  | _ => return ins (.BTI (some .C))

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

/-- The kind of an AAELF64 mapping symbol name: `$x` or `$x.…` code, `$d` or `$d.…` data. -/
def mappingName (n : String) : Option Bool :=
  if n == "$x" || n.startsWith "$x." then some true
  else if n == "$d" || n.startsWith "$d." then some false else none

/-- The data oracle on AArch64: no data-word relocation modifiers (`genModWord` draws an
`ABS64` word instead), absolute words of 4 and 8 bytes, instructions aligned to 4, `$x`/`$d`
mapping symbols, bare or with a `.` suffix (`TLS` in thread-local sections), and no notes. `as`
adds `$d` in the `.eh_frame` it synthesizes, which is ignored (a `.bss` it makes only for local
commons is compared as a program section), and keeps `.L` labels for references into mergeable
sections. -/
def a64Oracle : OracleArch A where
  genFnBody := genFnBody
  ret := pRet
  instrLog2Align := 2
  absWordWidths := [4, 8]
  tlsWords := true
  constWord n v := .kraken (.word n (.int64 (Int64.ofInt v)))
  absWord n t a := .kraken (.word n (.add (.label t) (.int64 (Int64.ofInt a))))
  pcWord n t a :=
    .kraken (.word n (.sub (.add (.label t) (.int64 (Int64.ofInt a))) .before_current_instruction))
  diffWord n l1 l2 := .kraken (.word n (.sub (.label l1) (.label l2)))
  genModWord := do return .abs 8 (← below 1000) ((← below 17 : Nat) - 8 : Int)
  dataRelocType := relocType
  codePad _ off k _ := codePad off k
  ignoredSymbol sec n := n.startsWith ".L" || (sec == ".eh_frame" && mappingName n == some false)
  mappingKind := some mappingName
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

/-- Whether `as` should see the undefined functions typed (`.type f, %function`, so `FUNC` in
the object), stated here apart from the library's `Target.typedImports`: exactly non-PIC with
canonical PLT entries assumed (docs/ASM-aarch64.md). -/
def expectTypedImports (t : Target) : Bool :=
  match t.codeModel with
  | .nonPic => t.assumeCanonicalPlt
  | _ => false

def errText (es : Array AArch64Asm.Error) : List String := es.toList.take 3 |>.map toString

/-- The positions of the data words of `f` every target must accept, by construction (the
rules of docs/ASM-aarch64.md, stated here apart from the checker): a PC-relative word, an
absolute 8-byte one, or under non-PIC an absolute 4-byte one, in an allocated section,
thread-local ones included (and for an absolute word writable, unless under non-PIC; a
PC-relative word in a non-allocated section too, and under non-PIC an absolute one), to a label of a section that is not
thread-local, and allocated if the word's section is, either no symbol's or a local or hidden symbol's
defined at it (not weak, not common), at an address within the label's section (by the model,
`layout`), and under non-PIC an absolute 8-byte word in writable data to an extern object
that is not weak; and a difference of two such labels of one section that is not mergeable, of 4 or 8
bytes, or of 2 (1) in a section of fewer than 32768 (128) bytes. An absolute 8-byte word the
loader may relocate (in an allocated section, under `--pie` or `--pic` any, under non-PIC one to
an extern object or an undefined weak name of default visibility) is also at a multiple of 8, in
a section aligned to 8. Nothing in it is preemptible, needs a text relocation, folds to a weak
label, may overflow or is a dynamic relocation at an unaligned place. -/
def legalWords (t : Target) (f : Final A) : Std.HashSet (Nat × Nat) := Id.run do
  let m := layout a64Oracle f
  let nonPic := match t.codeModel with | .nonPic => true | _ => false
  -- Thread-local storage is fine (the data-word rules apply unchanged); thread-local targets are
  -- not (`okTarget`).
  let okSec (s : SectionName) := s.flags.alloc
  -- An absolute word needs a writable section unless under non-PIC (else a text relocation).
  let absOk (s : SectionName) := s.flags.write || nonPic
  let symOk (l : String) : Bool := match f.prog.symbols.find? (fun (sy : Symbol) => sy.name == l) with
    | none => true
    | some (sy : Symbol) => sy.binding != Binding.weak && (match sy.definition with
        | some (.atLabel ..) => true
        | _ => false) && (sy.binding == Binding.«local» || sy.visibility == Visibility.hidden)
  -- An extern object, not weak: under non-PIC an `ABS64` word in writable data is a dynamic
  -- relocation to it, with no copy relocation.
  let externObject (l : String) : Bool :=
    match f.prog.symbols.find? (fun (sy : Symbol) => sy.name == l) with
    | some (sy : Symbol) => sy.definition.isNone && sy.binding == Binding.global && sy.type == SymType.object
    | none => false
  -- An undefined weak name: an `ABS64` word with no addend in writable data holds 0 when it is
  -- absent, under every code model; under non-PIC only to an object or a hidden name (a shared
  -- library's function would make it a PLT entry). Not a thread-local one.
  let weakUndef (l : String) : Bool :=
    match f.prog.symbols.find? (fun (sy : Symbol) => sy.name == l) with
    | some (sy : Symbol) => sy.definition.isNone && sy.binding == Binding.weak &&
        sy.type != SymType.tlsObject &&
        (!nonPic || sy.type == SymType.object || sy.visibility == Visibility.hidden)
    | none => false
  -- The target's section must be allocated only for a word in an allocated one (one that is
  -- loaded can't reach one that is not); from a non-allocated section, any.
  let okTarget (src : SectionName) (l : String) (a : Int) : Bool :=
    match m.labels[l]?, symOk l with
    | some (sec, off), true =>
      match m.secs.find? (fun (e : ESec) => e.name == sec) with
      | some e => (e.sec.flags.alloc || !src.flags.alloc) && !e.sec.isTls && 0 ≤ (off : Int) + a &&
          (off : Int) + a ≤ e.bytes.size
      | none => false
    | _, _ => false
  -- A word the loader may relocate is at a multiple of 8 of a section aligned to 8.
  let mayRelocate (l : String) : Bool := !nonPic || externObject l ||
    (weakUndef l && (f.prog.symbols.find? (fun (sy : Symbol) => sy.name == l)).any
      (·.visibility == Visibility.default))
  let aligned8 (sn : SectionName) (si ii : Nat) : Bool :=
    (m.secs.find? (fun (e : ESec) => e.name == sn.name)).any (·.log2Align ≥ 3) &&
      ((m.items[si]?.bind (·[ii]?)).map (·.1 % 8 == 0)).getD false
  let mut out : Std.HashSet (Nat × Nat) := {}
  for ((sn, es), si) in f.exps.zipIdx do
    for (e, ii) in es.zipIdx do
      -- PC-relative words and differences in any storage, a non-allocated section included
      -- (resolved at link time to a defined label); absolute words in allocated storage, and
      -- under non-PIC in a non-allocated section too.
      let ok : Bool := match e with
        | .absW 8 l a =>
          ((okSec sn && absOk sn && (okTarget sn l a || (nonPic && sn.flags.write && externObject l))) ||
            (okSec sn && sn.flags.write && a == 0 && weakUndef l)) &&
              (!mayRelocate l || aligned8 sn si ii) ||
            (nonPic && !sn.flags.alloc && okTarget sn l a)
        | .absW 4 l a => nonPic && okTarget sn l a
        | .pcW _ l a => okTarget sn l a
        | .diffW n l1 l2 =>
          match m.labels[l1]?, m.labels[l2]? with
          | some (s1, _), some (s2, _) =>
            match m.secs.find? (fun (e : ESec) => e.name == s1) with
            | some e => s1 == s2 && !e.sec.flags.merge && symOk l1 && symOk l2 &&
                (n ≥ 4 || (n == 2 && e.bytes.size < 32768) || (n == 1 && e.bytes.size < 128))
            | none => false
          | _, _ => false
        | _ => false
      if ok then out := out.insert (si, ii)
  return out

/-- The finalised program with each data word the checker refuses under `t` replaced by a
constant word of the same width, until it accepts the program (a replacement may withdraw the
evidence another reference relied on, so this repeats); the number of words replaced. The
errors are those of a refusal at anything else than a deferred data word, which the generator
must not produce, or at a word every target must accept (`legalWords`), which is a failure,
never replaced. -/
def accept (t : Target) (f : Final A) : Final A × Nat × Array AArch64Asm.Error := Id.run do
  let legal := legalWords t f
  let mut f := f
  let mut replaced := 0
  for _ in [0:20] do
    let es := checkErrors t f.prog
    if es.isEmpty then return (f, replaced, #[])
    let mut at_ : Std.HashSet (Nat × Nat) := {}
    for e in es do
      match e.itemPos? with
      | some (.item si ii) =>
        if legal.contains (si, ii) then
          return (f, replaced, es.filter fun e => e.itemPos? == some (.item si ii))
        at_ := at_.insert (si, ii)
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
def gotPage (s : String) : Instr := ins (.ADRP .X2 (.got_entry .got s))
def gotLo (s : String) : Instr :=
  ins (.LDR (w := .W64) .X2 (.addr (offE .X2 (.got_entry_lo12 .got s))))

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
(global names), with addends; `bl` and `b` with addends to a hidden function of another section,
and to a local one there; and the branches and `adr` `as` resolves within the section, with the
encoder's bytes of the same instruction with its literal displacement (and the driver
compares `as`'s with the symbolic fragment resolved: `libFacts`). -/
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
  -- With an aligned addend, to the hidden function `hf` of another section (never through the
  -- PLT): one addend for both, since two would share a veneer (`Interface.sharedVeneers`).
  out := out ++ #[pRel (ins (.BL (plus "hf" 8))) [r "CALL26" "hf" 8],
    pRel (ins (.B (plus "hf" 8))) [r "JUMP26" "hf" 8]]
  -- To the local function `lhf` of that section: kept too (against the section symbol).
  out := out ++ #[pRel (ins (.BL (L "lhf"))) [r "CALL26" "lhf"],
    pRel (ins (.B (plus "lhf" 4))) [r "JUMP26" "lhf" 4]]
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
    { name := "hx", visibility := .hidden }, fnSym "hf" ".Lhf_end" (v := .hidden),
    fnSym "lhf" ".Llhf_end" (b := .«local»),
    { name := "ext", type := .function }, { name := "eo", type := .object },
    { name := "wk", binding := .weak },
    { name := "lcm", binding := .«local», type := .object, definition := some (.common 16 8) },
    { name := "hcm", visibility := .hidden, type := .object, definition := some (.common 16 8) },
    objSym "w" 72 (v := .hidden) (al := 3)]

/-- Words in `.tdata` to ordinary (not TLS) names the code model lets the program reach
directly: absolute and PC-relative, each absolute one 8-aligned (under `--pie` and `--pic` it
is a dynamic relocation, `Interface.dynWordAlignIssue`). -/
def tdataWords (direct : List String) : Array (PItem A) :=
  (direct.filter (· != "hx")).toArray.flatMap fun s => #[pAlign 3, wAbs 8 s 8, wPc 4 s 0, wPc 8 s 4]

/-- The relocation kinds under the code model `cm` (`nonPic`: `ABS32` words too; `pic`: the
global definitions `d` and `f` are preemptible, so they are reached through the GOT and the
PLT); the GOT also for an undefined weak name `wk`; words in `.tdata` to names of `.data`. -/
def kindsProgram (cm : CodeModel) : Draft A :=
  let direct := if cm == .pic then ["h", "lo", ".Ld", "hx"] else ["d", "h", "lo", ".Ld", "hx"]
  { sections := #[(.text, kindsCode direct ["d", "ext", "eo", "wk"] ["f", "ext"]), (.data, refData),
      (.custom ".data.rel.ro" { write := true }, kindsWords (cm == .nonPic)),
      (.tdata, tdataWords direct),
      (.custom ".text.hf" { exec := true }, #[pLabel "hf", pNop, pNop, pNop, pNop, pRet, pLabel ".Lhf_end",
        pLabel "lhf", pNop, pRet, pLabel ".Llhf_end"])],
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
      (.data, #[pAlign 3, wAbs 8 "eo" 0, wAbs 8 "ef" 0, wAbs 4 "eo" 4, wPc 4 "ef" 0]),
      (.tdata, #[pAlign 3, wAbs 8 "eo" 0, wAbs 8 "ef" 8, wPc 4 "eo" 0, wPc 8 "ef" 4, wAbs 4 "eo" 4,
        wAbs 4 "ef" 0])],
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
        a64Oracle.pConstWord 2 65535, a64Oracle.pConstWord 1 (-128),
        -- PC-relative words to labels of mergeable sections, with a zero addend: `as` keeps the
        -- labels.
        pAlign 3, wPc 4 ".Ls" 0, wPc 8 ".Lc16" 0, wPc 4 ".Ls" 2]),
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

/-- Label differences of every width, 1- and 2-byte ones included (values that fit), forward and
backward, in data sections. -/
def narrowProgram : Draft A :=
  let dw (n : Nat) (a b : String) : PItem A := .ready (a64Oracle.diffWord n a b) (.diffW n a b)
  -- The checker bounds a difference by its section's size: 1-byte ones in a section of fewer
  -- than 128 bytes, 2-byte ones in one of fewer than 32768.
  { sections := #[(.data, #[pLabel ".La", pZero 3, pLabel ".Lb", dw 1 ".Lb" ".La", dw 1 ".La" ".Lb",
      dw 2 ".Lb" ".La", dw 4 ".La" ".Lb"]),
      (.custom ".data.n2" { write := true }, #[pLabel ".Lp", pZero 200, pLabel ".Lq",
      dw 2 ".Lq" ".Lp", dw 2 ".Lp" ".Lq", dw 4 ".Lq" ".Lp", dw 8 ".Lp" ".Lq"])] }

/-- A `tbz` out of reach, which `check` relaxes to `tbnz w0, #3, #8; b .Lfar`, so that what
follows it moves by 4: a relocation kept just after it (`bl ext`'s `CALL26`, at 8, not 4), a
label difference spanning it (`.Le - .Ls`: 8, not 4; in `.text` and in `.rodata`), the padding of an alignment after it (4
bytes of `nop`, not 8) and the `b`'s displacement. The expectations are the relaxed program's
layout, written down here: `.Ls` at 0, the pair at 0 and 4, `.Le` at 8, the `bl` at 8, padding
12 to 15, `.Lm` at 16, zeros to `.Lfar` at 16 + 4 + 40000 = 40020. -/
def relaxProgram : Draft A :=
  let far : Nat := 40020
  let pair := encBytes (ins (.TBNZ (w := .W32) .W0 3 (.int64 8))) ++
    encBytes (ins (.B (.int64 (Int64.ofNat (far - 4)))))
  let dw (n : Nat) (a b : String) : PItem A := .ready (a64Oracle.diffWord n a b) (.diffW n a b)
  { sections := #[(.text, #[pLabel "rx", pLabel ".Ls",
      .ready (Item.instr (ins (.TBZ (w := .W32) .W0 3 (L ".Lfar")))) (.bytes pair),
      pLabel ".Le", pRel (ins (.BL (L "ext"))) [r "CALL26" "ext"], pAlign 4, pLabel ".Lm", pRet,
      pZero 40000, pLabel ".Lfar", pRet,
      dw 4 ".Le" ".Ls", dw 4 ".Lm" ".Ls", dw 4 ".Lfar" ".Le", pLabel ".Lrx_end"]),
      -- The same differences stored in `.rodata`, outside the labels' section.
      (.rodata, #[dw 4 ".Le" ".Ls", dw 4 ".Lm" ".Ls", dw 8 ".Lfar" ".Le"])],
    symbols := #[fnSym "rx" ".Lrx_end", { name := "ext", type := .function }] }

/-- Relocations stored in custom thread-local sections (the generator draws only constant
words there, for x86-64's sake): in a `.tdata`-like `.tdata.c`, absolute and PC-relative words
to ordinary names of `.data` (a hidden object, a local label) and to an extern object `eo`,
whose copy the `adrp` forces (non-PIC, `--assume-copy-relocs`); a thread-local object of its
own and of a custom `.tbss`-like section `.tbss.c`. -/
def customTlsProgram : Draft A :=
  { sections := #[
      (.text, #[pLabel "f", pRel (adrp (L "eo")) [r "ADR_PREL_PG_HI21" "eo"], pRet, pLabel ".Lf_end"]),
      (.data, refData),
      (.custom ".tdata.c" { write := true, tls := true }, #[pAlign 3, pLabel "tc", wAbs 8 "h" 4,
        wAbs 8 ".Ld" 0, wPc 4 "h" 0, wPc 8 ".Ld" 8, wAbs 8 "eo" 0, wAbs 4 "eo" 8, wPc 4 "eo" 0]),
      (.custom ".tbss.c" { write := true, tls := true, nobits := true }, #[pAlign 3, pLabel "tz", pZero 16])],
    symbols := (refSyms ++ [fnSym "f" ".Lf_end", { name := "eo", type := .object },
      { name := "tc", type := .tlsObject, definition := some (.atLabel (.bytes 40) 3) },
      { name := "tz", type := .tlsObject, definition := some (.atLabel (.bytes 16) 3) }]).toArray }

/-- PC-relative words in read-only sections to names of another section the code model lets the
program reach directly (a hidden object, a local object, a local label of `.data`), for PIE
and PIC: in `.rodata` and in a read-only custom section, `PREL32` and `PREL64` with addends,
which need no text relocation. -/
def roPrelProgram : Draft A :=
  let words : Array (PItem A) := #[pAlign 3, wPc 4 "h" 0, wPc 4 "lo" 4, wPc 8 ".Ld" 8, wPc 8 "h" 12]
  { sections := #[(.data, refData), (.rodata, words), (.custom ".rodata.p" {}, words)],
    symbols := refSyms.toArray }

/-- The only references to the extern object `eo` and the extern function `ef` (non-PIC with
the opt-in `fl`): PC-relative words of `n` bytes in `.data`, which force the copy relocation
(`--assume-copy-relocs`) or the canonical PLT entry (`--assume-canonical-plt`) themselves. -/
def prelForceProgram (n : Nat) (sym : String) (ty : SymType) : Draft A :=
  { sections := #[(.text, #[pLabel "f", pRet, pLabel ".Lf_end"]),
      (.data, #[pAlign 3, wPc n sym 0, wPc n sym 8])],
    symbols := #[fnSym "f" ".Lf_end", { name := sym, type := ty }] }

/-- `.tdata` `ABS64` words to preemptible names under PIE and PIC: the extern object `eo`, and
under PIC the global definition `d` (which a shared library's user may interpose). -/
def tdataPreProgram (cm : CodeModel) : Draft A :=
  { sections := #[(.data, refData),
      (.tdata, #[pAlign 3, wAbs 8 "eo" 0, wAbs 8 "eo" 8] ++ (if cm == .pic then #[wAbs 8 "d" 4] else #[]))],
    symbols := (refSyms ++ [({ name := "eo", type := .object } : Symbol)]).toArray }

/-- Plain non-PIC, no opt-in: `ABS64` words in `.data` to an extern object `eo`, the only
references to it (a dynamic relocation, no copy relocation). -/
def absExternProgram : Draft A :=
  { sections := #[(.text, #[pLabel "f", pRet, pLabel ".Lf_end"]),
      (.data, #[pAlign 3, wAbs 8 "eo" 0, wAbs 8 "eo" 16])],
    symbols := #[fnSym "f" ".Lf_end", { name := "eo", type := .object }] }

/-- Relocations in reopened thread-local sections, whose offsets include the earlier fragments'
bytes: `.tdata` and a custom `.tdata.r`, each in two fragments with `.data` between, words in
both (non-PIC). -/
def tlsReopenProgram : Draft A :=
  let tr : SectionName := .custom ".tdata.r" { write := true, tls := true }
  { sections := #[(.data, refData),
      (.tdata, #[pAlign 3, pLabel "t1", pInt 4 1, wPc 4 "h" 0, wAbs 8 "lo" 8]),
      (tr, #[pAlign 3, pLabel "t2", pZero 12, wAbs 8 "h" 0]),
      (.data, #[pAlign 3, pLabel ".Lmid", pZero 8]),
      (.tdata, #[pInt 1 3, pAlign 3, wAbs 8 ".Ld" 4, wPc 8 ".Lmid" 0, wAbs 4 "h" 2]),
      (tr, #[wPc 4 "lo" 0, wAbs 8 ".Lmid" 0])],
    symbols := (refSyms ++ [({ name := "t1", type := .tlsObject, definition := some (.atLabel (.bytes 8)) } : Symbol),
      { name := "t2", type := .tlsObject, definition := some (.atLabel (.bytes 12)) }]).toArray }

/-- PC-relative words before code in an executable section: `PREL32` and `PREL64` to a hidden
object of `.data` (relocations) and to a label of the section (folded), then a function; the
mapping runs `$d` at 0 and `$x` at the code (non-PIC and PIE). -/
def execPrelProgram : Draft A :=
  { sections := #[(.data, refData),
      (.custom ".text.p" { exec := true }, #[pAlign 3, wPc 4 "h" 0, wPc 8 "h" 8, wPc 4 ".Lpc" 0,
        wPc 8 ".Lpc" 4, pAlign 2, pLabel "pf", pNop, pLabel ".Lpc", pRet, pLabel ".Lpf_end"])],
    symbols := (refSyms ++ [fnSym "pf" ".Lpf_end"]).toArray }

/-- PC-relative words in a non-allocated custom section to labels of `.data` (a hidden object, a
local label) and of another non-allocated section, resolved at link time: under every code
model. -/
def nonAllocPrelProgram : Draft A :=
  { sections := #[(.data, refData),
      (.custom ".nl.q" { alloc := false }, #[pLabel ".Lnq", pZero 8, pLabel "nq", pZero 8]),
      (.custom ".nl.p" { alloc := false }, #[wPc 4 "h" 0, wPc 4 ".Ld" 4, wPc 8 "lo" 8,
        wPc 4 ".Lnq" 4, wPc 8 "nq" 0])],
    symbols := (refSyms ++ [objSym "nq" 8 (b := .«local»)]).toArray }

/-- Absolute words in a non-allocated custom section (non-PIC), resolved at link time: `ABS64`
and `ABS32` to labels of `.data` (a hidden object, a local label) and of another non-allocated
section. -/
def nonAllocAbsProgram : Draft A :=
  { sections := #[(.data, refData),
      (.custom ".nl.q" { alloc := false }, #[pLabel ".Lnq", pZero 8, pLabel "nq", pZero 8]),
      (.custom ".nl.a" { alloc := false }, #[wAbs 8 "h" 0, wAbs 8 ".Ld" 4, wAbs 4 "lo" 8,
        wAbs 4 ".Lnq" 4, wAbs 8 "nq" 0])],
    symbols := (refSyms ++ [objSym "nq" 8 (b := .«local»)]).toArray }

/-- `ABS64` words with no addend in writable data (`.data`, `.tdata`) to undefined weak names:
an object and a hidden name everywhere, and an untyped default-visibility one except under
non-PIC (`pic`). -/
def weakAbsProgram (pic : Bool) : Draft A :=
  let ws := #[wAbs 8 "wo" 0, wAbs 8 "wh" 0] ++ (if pic then #[wAbs 8 "wn" 0] else #[])
  { sections := #[(.data, #[pAlign 3] ++ ws), (.tdata, #[pAlign 3] ++ ws)],
    symbols := #[{ name := "wo", binding := .weak, type := .object },
      { name := "wh", binding := .weak, visibility := .hidden },
      { name := "wn", binding := .weak }] }

/-- The fixtures, each with its target. -/
def fixtures : List (String × Draft A × Target) :=
  [("custom-tls", customTlsProgram, { assumeCopyRelocs := true }),
   ("kinds", kindsProgram .nonPic, {}), ("kinds-pie", kindsProgram .pie, { codeModel := .pie }),
   ("kinds-pic", kindsProgram .pic, { codeModel := .pic }),
   ("ro-prel-pie", roPrelProgram, { codeModel := .pie }), ("ro-prel-pic", roPrelProgram, { codeModel := .pic }),
   ("kinds-optin", kindsProgram .nonPic, { assumeCopyRelocs := true, assumeCanonicalPlt := true }),
   ("exec-prel", execPrelProgram, {}), ("exec-prel-pie", execPrelProgram, { codeModel := .pie }),
   ("abs-extern", absExternProgram, {}), ("weak-abs", weakAbsProgram false, {}),
   ("weak-abs-pie", weakAbsProgram true, { codeModel := .pie }),
   ("weak-abs-pic", weakAbsProgram true, { codeModel := .pic }),
   ("nonalloc-abs", nonAllocAbsProgram, {}), ("nonalloc-prel", nonAllocPrelProgram, {}), ("nonalloc-prel-pic", nonAllocPrelProgram, { codeModel := .pic }), ("tls-reopen", tlsReopenProgram, {}),
   ("narrow", narrowProgram, {}), ("narrow-pie", narrowProgram, { codeModel := .pie }),
   ("narrow-pic", narrowProgram, { codeModel := .pic }), ("relax", relaxProgram, {}),
   ("prel32-copy", prelForceProgram 4 "eo" .object, { assumeCopyRelocs := true }),
   ("prel64-copy", prelForceProgram 8 "eo" .object, { assumeCopyRelocs := true }),
   ("prel32-cplt", prelForceProgram 4 "ef" .function, { assumeCanonicalPlt := true }),
   ("prel64-cplt", prelForceProgram 8 "ef" .function, { assumeCanonicalPlt := true }),
   ("tdata-pre-pie", tdataPreProgram .pie, { codeModel := .pie }),
   ("tdata-pre-pic", tdataPreProgram .pic, { codeModel := .pic }),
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
  -- Kraken prints a name that is not an identifier quoted (`Print.symbol`), which `as` reads.
  { tag := "quoted-instr", draft := refProg #[pIns (ins (.BL (L "a b")))] #[] [{ name := "a b" }],
    reason := "quot", asAccepts := true },
  { tag := "got-addend",
    draft := refProg #[pIns (ins (.ADRP .X0 (.add (.got_entry .got "d") (.int64 8))))],
    reason := "whole operand", asAccepts := false },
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
  -- A rejection is `as` exiting 1 with an error (or, being fatal, a warning) at a line of the
  -- source, as in the encoding oracle; an acceptance is 0 with none. Anything else (a crash,
  -- a failure unrelated to the source) fails.
  let diags := (err.splitOn "\n").filter fun l =>
    let rest := l.drop (src.length + 1)
    l.startsWith (src ++ ":") && !(rest.takeWhile Char.isDigit).isEmpty &&
      let tail := rest.dropWhile Char.isDigit
      tail.startsWith ": Error:" || tail.startsWith ": Warning:"
  let rejected := rc == 1 && !diags.isEmpty
  let accepted := rc == 0 && diags.isEmpty
  if rf.asAccepts && !accepted || !rf.asAccepts && !rejected then
    let want := if rf.asAccepts then "accept" else "reject (exit 1, a diagnostic on the source)"
    msgs := msgs.push s!"refusal {rf.tag}: as exits {rc} with {diags.length} diagnostics on {src}, \
      expected it to {want}: {err}"
  return msgs

/-- The checked program's own facts, from one pass over `itemFixups`, the entries under test:
each item's fixups at the offsets of `Layout.finalLayout`, split by `fixupResolvedByAs` (with
the target's symbol facts). Those `as` leaves are the relocations; those it resolves, in a data
word, are its folded sites; and the bytes of every item whose fixups `as` resolves all, an
instruction (its encoding, `Encode.encode`, with those fixups) or a data word (a zero field
with them), resolved (`Fragment.resolve`) with the labels' section offsets, are compared with
the object's (a message per difference). With the labels' places, the section sizes (the
local commons at the end of `.bss` included) and the local commons' offsets, `compare` checks the rest against the object and
the model. First, every item's offset of `Layout.finalLayout` is compared with the model `m`'s
place of the draft's item (of `f`, the program `c` checks), a relaxed instruction's parts 4
bytes apart. -/
def libFacts (c : CheckedProgram) (f : Final A) (m : Model) (o : Obj) : Fixups × Array String := Id.run do
  let p := c.program
  let t := c.target
  let L := Layout.finalLayout p
  let at_ (l : Kraken.Label) : Option Int := L.labels[l]?.map fun (_, off) => (off : Int)
  let mut relocs := #[]
  let mut folded := #[]
  let mut msgs := #[]
  -- Every item's offset, against the model's places of the draft's items: an instruction the
  -- model expects `4k` bytes of (`k > 1`, relaxed) is `k` instructions of the checked program,
  -- 4 bytes apart; any other item is one.
  for ((s, si), (q, places)) in (f.prog.sections.zipIdx.zip (p.sections.zip m.items.toList)) do
    let sn := s.name.name
    let mut j := 0
    for (it, ii) in s.items.zipIdx do
      let (start, size) := places[ii]?.getD (0, 0)
      let k := match it with
        | .kraken (.instr _) => if size > 4 then size / 4 else 1
        | _ => 1
      for r in [0:k] do
        let lo := L.offset (si, j)
        if lo != start + 4 * r then
          msgs := msgs.push s!"{sn} item {ii}{if k > 1 then s!" (part {r})" else ""}: the library places it at {lo}, the model at {start + 4 * r}"
        j := j + 1
    if j != q.items.length then
      msgs := msgs.push s!"{sn}: {q.items.length} items in the checked program, the model's account {j}"
  if f.prog.sections.length != p.sections.length || m.items.size != p.sections.length then
    msgs := msgs.push s!"{f.prog.sections.length} sections drafted, {p.sections.length} checked, {m.items.size} modelled"
  for (s, si) in p.sections.zipIdx do
    let sn := s.name.name
    let got := ((o.contents.find? (·.1 == sn)).map (·.2)).getD #[]
    for (it, ii) in s.items.zipIdx do
      let pc := L.offset (si, ii)
      let fixes := itemFixups it
      let isRes (x : VerifiedAsm.Encode.Fixup Encode.RelocKind) :=
        fixupResolvedByAs x (AArch64Asm.Item.isInstr it)
          (p.relocInfo t.codeModel t.assumeCopyRelocs t.assumeCanonicalPlt sn x.symbol)
      let (res, kept) := fixes.partition isRes
      for x in kept do
        relocs := relocs.push (sn, pc + x.offset, x.kind.elfName, x.symbol, x.addend)
      -- The bytes of an item `as` resolves entirely, from these very fixups.
      let base : Option (String × List UInt8) := match it with
        | .kraken (.instr i) =>
          let i : Instr := i
          match Encode.encode i with
          | .ok frag => some (toString i, frag.bytes)
          | .error _ => none
        | .kraken (.word n _) =>
          if res.isEmpty then none else some (s!"the {n}-byte word", List.replicate n 0)
        | _ => none
      if let .kraken (.word ..) := it then
        for x in res do folded := folded.push (sn, pc + x.offset, x.kind.elfName)
      let some (what, bytes) := base | continue
      unless kept.isEmpty && !s.name.flags.nobits do continue
      let frag : VerifiedAsm.Encode.Fragment Encode.RelocKind := { bytes, fixups := res }
      match frag.resolve at_ pc with
      | .error e => msgs := msgs.push s!"{sn}+{pc}: cannot resolve {what}: {e}"
      | .ok bs =>
        let actual := (got.extract pc (pc + bs.length)).toList
        if actual != bs then
          msgs := msgs.push s!"{sn}+{pc}: {what} resolved by the library to {bs}, but as gives {actual}"
  return ({ relocs := relocs.toList, labels := L.labels, sizes := L.sizes, folded := folded.toList,
            commons := L.commons }, msgs)

/-! ## Driver -/

/-- A random draft with its custom TLS sections renamed into the TLS families, `.tbss.<name>`
for a `NOBITS` one and `.tdata.<name>` for the others: the checker refuses any other TLS name
(`Interface.tlsSectionName`: GNU ld's default scripts put only those in the TLS segment), and
the generator's custom names and kinds, shared with x86-64, pair freely. The generator's TLS
kinds have exactly `.tbss`'s and `.tdata`'s flags, as the core's family rule requires; the
renaming is one-to-one, so repeated names still agree. -/
def tlsFamilies (d : Draft A) : Draft A :=
  { d with sections := d.sections.map fun (n, items) => match n with
    | .custom name f =>
      if f.tls && !Interface.tlsSectionName name then
        (.custom ((if f.nobits then ".tbss." else ".tdata.") ++ name) f, items)
      else (n, items)
    | _ => (n, items) }

/-- Checks one program under `t` (a random one made acceptable first, `accept`), prints the
checked program, assembles it and compares the object with the model and with the checked
program's fixups (`libFacts`). A draft's expectations describe the layout of the checked,
relaxed program (`relaxProgram`). Returns the error
messages, the counts and the number of words replaced. -/
def runOne (dir tag : String) (d : Draft A) (t : Target) (fixture : Bool := false) :
    IO (Array String × (Nat × Nat × Nat) × Nat) := do
  let f := (if fixture then d else tlsFamilies d).finalize a64Oracle
  if fixture && f.dropped > 0 then
    return (#[s!"{tag}: finalize dropped {f.dropped} deferred words"], (0, 0, 0), 0)
  let (f, replaced, es) := if fixture then (f, 0, checkErrors t f.prog) else accept t f
  if !es.isEmpty then
    return (#[s!"{tag}: the checker refuses the generated program: {errText es}"], (0, 0, 0), replaced)
  let c ← match AArch64Asm.check t f.prog with
    | .ok c => pure c
    | .error es => return (#[s!"{tag}: check fails: {errText es}"], (0, 0, 0), replaced)
  let src := s!"{dir}/{tag}.s"
  let obj := s!"{dir}/{tag}.o"
  -- Printed with the draft's own options: `AArch64Asm.print` types the undefined functions
  -- itself. The model expects them typed by `expectTypedImports`.
  IO.FS.writeFile src (AArch64Asm.print c f.opts)
  let (rc, _, err) ← run "as" #["--fatal-warnings", src, "-o", obj]
  if rc != 0 then return (#[s!"{tag}: as fails ({src}):\n{err}"], (0, 0, 0), replaced)
  let fm := { f with opts := { f.opts with typedImports := expectTypedImports t } }
  -- The object is read once, for the model, the library's fixups, bytes and sizes.
  match ← readObj tag obj with
  | .error e => return (#[e], (0, 0, 0), replaced)
  | .ok o =>
    let (lib, bmsgs) := libFacts c fm (layout a64Oracle fm) o
    let (msgs, counts) ← compareObj a64Oracle fm o (some lib)
    let msgs := msgs ++ bmsgs
    return (msgs.map (s!"{tag} ({src}, {obj}): " ++ ·), counts, replaced)

/-! ## The hooks' tests -/

/-- Whether `msgs` has a message containing `s`. -/
def mentions (msgs : Array String) (s : String) : Bool := msgs.any fun m => (m.splitOn s).length > 1

/-- A symbol `n` of type `ty` at `value` in the section `sec` of `o` (local, size 0), in place
of the mapping symbols `as` put there (unless `keep`), so that the result does not depend on
the marks `as` adds. -/
def _root_.DataOracle.Obj.withMark (o : Obj) (sec n : String) (value : Nat) (ty : String := "NOTYPE")
    (keep : Bool := false) : Obj :=
  match o.secs.find? (·.name == sec) with
  | some a =>
    let m : ASym := { value := value, size := 0, type := ty, bind := "LOCAL",
                      vis := "DEFAULT", ndx := toString a.idx, name := n }
    let syms := if keep then o.syms else o.syms.filter fun x =>
      !(x.ndx == toString a.idx && x.value == value && (mappingName x.name).isSome)
    { o with syms := syms ++ [m] }
  | none => o

/-- The finalised fixture `tag` (as `runOne` prints it for `t`) and its object in `dir`. -/
def loadFixture (dir tag : String) (d : Draft A) (t : Target) : IO (Except String (Final A × Obj)) := do
  let f := d.finalize a64Oracle
  let f := { f with opts := { f.opts with typedImports := expectTypedImports t } }
  return (← readObj tag s!"{dir}/{tag}.o").map (f, ·)

/-- The tests of the five hooks of `OracleArch` the AArch64 instance needs, on the objects of the
`mapping`, `comm` and `kinds` fixtures (in `dir`) with mapping symbols injected at offsets inside
runs, each in place of any `as` put there (`Obj.withMark`), so that they do not depend on the
marks `as` may add, and on generated programs: for each,
the comparison with the hook as x86-64 has it fails, and with the instance's passes. The
`mapping` fixture's layout: in `.text`, `ret` at 0, data 4 to 7 (`.byte` and zero padding),
`nop`s 8 to 15, `ret` at 16; in `.data`, a `.quad` at 8; in `.tdata`, one at 8. -/
def hookTests (dir : String) (seed : UInt64) : IO (Array String) := do
  let (f, o) ← match ← loadFixture dir "mapping" mappingProgram {} with
    | .ok x => pure x
    | .error e => return #[s!"hooks: {e}"]
  let mut msgs := #[]
  let textEnd := ((o.secs.find? (·.name == ".text")).map (·.size)).getD 0
  let check (what : String) (oa : OracleArch A) (o : Obj) (f : Final A) (want : Option String) :
      IO (Option String) := do
    let (m, _) ← compareObj oa f o
    match want with
    | none => return if m.isEmpty then none else some s!"hooks ({what}): fails: {m.toList.take 2}"
    | some w => return if mentions m w then none else some s!"hooks ({what}): passes, or not with \
        {w}: {m.toList.take 2}"
  let mut cases : List (String × OracleArch A × Obj × Final A × Option String) := [
    ("fixture", a64Oracle, o, f, none),
    -- 2. Section alignment: without the instruction alignment, `.text.one` (one `ret`) is 1-aligned.
    ("alignment", { a64Oracle with instrLog2Align := 0 }, o, f, some "section .text.one"),
    -- 3. Mapping runs: marks repeating their run's kind pass; a mark of the other kind in a run
    -- fails, bare or dotted (`$x.1`, `$d.foo`).
    ("runs, repeated", a64Oracle, (o.withMark ".text" "$d" 6).withMark ".text" "$x.7" 12, f, none),
    ("runs, $d at code", a64Oracle, o.withMark ".text" "$d" 16, f,
      some "section .text byte 16: mapped as data"),
    ("runs, $d.foo at code", a64Oracle, o.withMark ".text" "$d.foo" 18, f,
      some "section .text byte 18: mapped as data"),
    ("runs, $x.1 at data", a64Oracle, o.withMark ".text" "$x.1" 6, f,
      some "section .text byte 6: mapped as code"),
    ("runs, $x in .data", a64Oracle, o.withMark ".data" "$x" 10, f,
      some "section .data byte 10: mapped as code"),
    -- A mark at the section's end alone passes; two of both kinds there fail.
    ("runs, $d at the end", a64Oracle, o.withMark ".text" "$d" textEnd, f, none),
    ("runs, both at the end", a64Oracle,
      (o.withMark ".text" "$d" textEnd).withMark ".text" "$x" textEnd (keep := true), f,
      some s!"section .text: mapping symbols of both kinds at offset {textEnd}"),
    -- A code mark inside an instruction (the `ret` at 16) fails, though the runs agree.
    ("runs, $x inside an instruction", a64Oracle, o.withMark ".text" "$x" 17, f,
      some "mapping symbol $x at .text+17: code, not at a multiple of 4"),
    -- `.rela.eh_frame` applied to the empty default `.bss`, which the model lacks, fails.
    ("relocations, unexpected section", a64Oracle,
      { o with secs := o.secs.map fun a => if a.name == ".rela.eh_frame" then
          { a with info := ((o.secs.find? (·.name == ".bss")).map (·.idx)).getD 0 } else a }, f,
      some "relocation at .bss+"),
    -- A second section named `.data` fails.
    ("sections, duplicate", a64Oracle,
      { o with secs := o.secs ++ ((o.secs.find? (·.name == ".data")).map fun a => { a with idx := o.secs.length }).toList }, f,
      some "section .data: 2 sections of that name"),
    -- A second symbol table fails; so does a relocation section linked to another section.
    ("symbol tables, two", a64Oracle,
      { o with secs := o.secs ++ ((o.secs.find? (·.«type» == "SYMTAB")).map fun a =>
          { a with idx := o.secs.length, name := ".symtab2" }).toList }, f,
      some "2 symbol tables"),
    ("relocations, sh_link", a64Oracle,
      { o with secs := o.secs.map fun a => if a.name == ".rela.eh_frame" then { a with link := 0 } else a }, f,
      some "relocation section .rela.eh_frame: links to section 0"),
    -- A parsed row dropped fails against the heading's count.
    ("relocations, count", a64Oracle, { o with rels := o.rels.drop 1 }, f, some "entries declared"),
    -- A second `.note.GNU-stack`, executable, fails.
    ("sections, two stack notes", a64Oracle,
      { o with secs := o.secs ++ ((o.secs.find? (·.name == ".note.GNU-stack")).map fun a =>
          { a with idx := o.secs.length, flags := "X" }).toList }, f,
      some ".note.GNU-stack: 2 sections"),
    -- An unexpected section with contents fails.
    ("sections, extra", a64Oracle,
      { o with secs := o.secs ++ [ASec.mk o.secs.length ".rodata.extra" "PROGBITS" "A" 0 8 1 0 0 0] }, f,
      some "section .rodata.extra: in the object, not the model's"),
    -- The defaults the model leaves out (`.bss` here): a second one fails, and so does one of
    -- another type.
    ("sections, default twice", a64Oracle,
      { o with secs := o.secs ++ ((o.secs.find? (·.name == ".bss")).map fun a =>
          { a with idx := o.secs.length }).toList }, f, some "section .bss: 2 sections"),
    ("sections, default type", a64Oracle,
      { o with secs := o.secs.map fun a => if a.name == ".bss" then { a with «type» := "PROGBITS" } else a }, f,
      some "section .bss: PROGBITS WA, expected NOBITS WA"),
    -- 4. Ignored symbols, by section: a `$d` in `.eh_frame` is ignored only there.
    ("ignored", a64Oracle, o.withMark ".eh_frame" "$d" 4, f, none),
    ("ignored, no hook", { a64Oracle with ignoredSymbol := fun _ _ => false },
      o.withMark ".eh_frame" "$d" 4, f, some "unexpected symbol $d"),
    -- 5. Mapping symbol type: `TLS` in `.tdata`, checked before the symbol table's `SECTION`
    -- and `FILE` entries are set aside.
    ("type", a64Oracle, o.withMark ".tdata" "$d" 10 "TLS", f, none),
    ("type, NOTYPE", { a64Oracle with mappingType := fun _ => "NOTYPE" },
      o.withMark ".tdata" "$d" 10 "TLS", f, some "mapping symbol $d at .tdata+10"),
    ("type, SECTION", a64Oracle, o.withMark ".tdata" "$d" 12 "SECTION", f,
      some "mapping symbol $d at .tdata+12")]
  -- The runs over the local commons `as` allocates after `.bss`'s contents (`comm`: they start
  -- at 16), and in a `.bss` made for them alone (`kinds`).
  -- A PC-relative word's label of a mergeable section, zero addend, replaced by the section
  -- symbol and the label's offset: `as` keeps the label, so it fails.
  match ← loadFixture dir "strings" stringProgram {} with
  | .ok (fs, os) =>
    match os.rels.find? (fun x => x.sym == ".Ls" && x.type == "R_AARCH64_PREL32" && x.addend == 0),
        os.syms.find? (·.name == ".Ls"), os.syms.find? (fun x => x.«type» == "SECTION" && x.name == ".rodata.str1.1") with
    | some rl, some a, some sec =>
      let os2 := { os with rels := os.rels.map fun x =>
        if x.sec == rl.sec && x.offset == rl.offset then { x with symIdx := sec.num, sym := sec.name, addend := a.value } else x }
      cases := cases ++ [("mergeable, PC-relative", a64Oracle, os2, fs, some "relocations differ")]
    | _, _, _ => msgs := msgs.push "hooks: no PREL32 against .Ls in strings"
  | .error e => msgs := msgs.push s!"hooks: {e}"
  match ← loadFixture dir "comm" commProgram { assumeCopyRelocs := true, assumeCanonicalPlt := true } with
  | .ok (fc, oc) =>
    cases := cases ++ [("runs, commons", a64Oracle, oc.withMark ".bss" "$x" 16, fc,
      some "section .bss byte 16: mapped as code")]
  | .error e => msgs := msgs.push s!"hooks: {e}"
  match ← loadFixture dir "kinds" (kindsProgram .nonPic) {} with
  | .ok (fk, ok) =>
    cases := cases ++ [("runs, commons alone", a64Oracle, ok.withMark ".bss" "$x" 4, fk,
      some "section .bss byte 4: mapped as code")]
    -- Relocation targets by symbol index: the `R_AARCH64_ADR_GOT_PAGE` against `d` retargeted
    -- to a second, local, symbol `d`, 4 bytes on, after the first in the table (which a lookup
    -- by name finds), fails.
    match ok.rels.find? (fun x => x.sym == "d" && x.type == "R_AARCH64_ADR_GOT_PAGE"),
        ok.syms.find? (·.name == "d") with
    | some rl, some a =>
      let n := ok.syms.foldl (init := 0) (fun m x => max m x.num) + 1
      let o2 := { ok with
        syms := ok.syms ++ [{ a with value := a.value + 4, bind := "LOCAL", num := n }]
        rels := ok.rels.map fun x => if x.sec == rl.sec && x.offset == rl.offset then { x with symIdx := n } else x }
      -- The same with a second global `d`: two entries of a declared name fail.
      let o3 := { ok with
        syms := ok.syms ++ [{ a with value := a.value + 4, num := n }]
        rels := ok.rels.map fun x => if x.sec == rl.sec && x.offset == rl.offset then { x with symIdx := n } else x }
      -- `.rela.data.rel.ro` applied to `.data` (its `sh_info`) fails, whatever its name says.
      let o4 := { ok with secs := ok.secs.map fun a => if a.name == ".rela.data.rel.ro" then
          { a with info := ((ok.secs.find? (·.name == ".data")).map (·.idx)).getD 0 } else a }
      -- `.rela.data.rel.ro` as `REL` fails; an empty header at its offset, first in the table
      -- and applied to `.data`, changes nothing.
      let o6 := { ok with secs := ok.secs.map fun a => if a.name == ".rela.data.rel.ro" then { a with «type» := "REL" } else a }
      let dataIdx := ((ok.secs.find? (·.name == ".data")).map (·.idx)).getD 0
      let o7 := match ok.secs.find? (·.name == ".rela.data.rel.ro") with
        | some h =>
          let e : ASec := { h with idx := ok.secs.length, name := ".rela.empty", size := 0, info := dataIdx }
          { ok with secs := e :: ok.secs }
        | none => ok
      cases := cases ++ [("relocations, REL", a64Oracle, o6, fk, some "in a REL section, not RELA"),
        ("relocations, empty header", a64Oracle, o7, fk, none)]
      cases := cases ++ [("relocation by index", a64Oracle, o2, fk, some "relocations differ"),
        ("relocations, sh_info", a64Oracle, o4, fk, some "relocations differ"),
        ("relocation by index, global", a64Oracle, o3, fk, some "symbol d: 2 entries")]
    | _, _ => msgs := msgs.push "hooks: no GOT relocation against d in kinds"
  | .error e => msgs := msgs.push s!"hooks: {e}"
  for (what, oa, o, f, want) in cases do
    if let some m ← check what oa o f want then msgs := msgs.push m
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
  -- The random programs' words every target must accept (`legalWords`), never replaced.
  let legal := (random ++ asFill).foldl (init := 0) fun n (_, d, t) =>
    n + (legalWords t (d.finalize a64Oracle)).size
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
    replaced by constants, {legal} legal by construction kept; {refusals.length} refusals; the five OracleArch hooks tested; \
    {failures} failing programs"
  return if failures == 0 then 0 else 1

end A64DataOracle

def main (args : List String) : IO UInt32 := A64DataOracle.main args
