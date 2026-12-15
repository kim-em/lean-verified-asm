/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Check
public import X86Asm.Program.X86
public import X86Asm.Att.Parse
public import X86Asm.InlineAsm.Clobbers

/-!
# GNU extended inline-asm templates

A C compiler's inline assembly reaches this library as the *template* text after operand
substitution (GCC manual, "Extended Asm"), for example `addl %ecx, %eax`, with the declared
clobbers. `parseTemplate` turns it into checked instructions (`Item.instr`) in the current
section, or refuses it with a diagnostic naming the construct and its position. Nothing is
passed through as text (PLAN.md, "Inline assembly blocks"). It is total and pure.

**Statements** (GNU `as` manual, "Statements", and the i386 "Special Characters" node). A
statement ends at a newline or at `;`, the x86 statement separator; tabs are whitespace, so the
usual `"\n\t"` joins are plain separators. Empty and whitespace-only statements are skipped (the
compiler barrier `""` gives no items).

**Comments.** As GNU `as` for x86-64 ELF reads them: `#` starts a comment to the end of the line
(anywhere on the line; so `;` after it separates nothing, and a `#` line such as `# 12 "f.c"` or
`#APP` is a comment, which changes no bytes); `/* … */` is a comment that reads as one space,
even when it spans lines (it then separates nothing: `nop /*⏎*/ nop` is one statement, as for
`as`); an unterminated `/*` is refused. `/` is *not* a comment character: on x86-64 GNU/Linux
`as` reads it as division (black-box checked: `movl $4/2, %eax` assembles to `movl $2`), which
the printer's language does not have, so it is refused. String literals and character constants
are recognised (so the `;` in `.ascii "a;b"` and the `#` in `movb $'#, %al` neither separate nor
comment) and then refused.

**Each statement** (`prepare`) is refused when it is a label definition (a first word followed
by `:`: `1:`, `foo:`, `foo: nop`, `labelDefinition`), a directive (a first word starting with
`.`, `directive`), has an unknown mnemonic (`Att.unknownHead?`, so `frob "a"` is
`unknownMnemonic`), or contains a string literal or character constant. A statement that is only
prefixes (`lock;` and `rep;`, as in `lock; cmpxchgq …`, the Linux `LOCK_PREFIX` spelling)
applies them to the next statement, as `as` does (black-box checked: `lock; cmpxchgq %rcx,
(%rdi)` and `lock cmpxchgq %rcx, (%rdi)` assemble to the same bytes). `as` emits a standalone
prefix's byte before the next instruction's own prefixes, while on one line it orders them
itself (`lock; incw (%rax)` is `f0 66 ff 00`, `lock incw (%rax)` is `66 f0 ff 00`), so a fold
is kept only when the encoder's bytes for the folded instruction are the prefix bytes followed
by those of the instruction alone, with the same relocations (`foldKeepsBytes`), and refused
otherwise (`foldedPrefix`); a standalone `data16` or `addr32` is always refused (see
`prefixByte`). A
template ending in prefixes is refused (`danglingPrefix`). A statement whose mnemonic is one
of `opaques` (`pause`, `lfence`, `sfence`, `rdtsc`, `rdtscp`, `cpuid`: instructions Kraken
lacks) gives that instruction's bytes (`Opaque.item`); it takes no prefixes
(`unsupportedPrefix`) and no operands (`unsupportedInstruction`), and `rdtscp` needs the
feature `rdtscp` (`rejected`). Every other statement is one instruction, read by the
AT&T parser `X86Asm.Att.parseInstr` (the printer's language and its relaxations; see there);
its refusals keep their kinds and positions (`refusalOf`); an unknown mnemonic is refused as
such before its operands are read (`unknownMnemonic`).

The instruction must then have no `X86.instrIssues` (the printer renders it faithfully), pass
`checkInstr` (encodable, its CPU features enabled), and print and parse back to itself.
-/

@[expose] public section

namespace X86Asm.InlineAsm

open VerifiedAsm

/-! ## Diagnostics -/

/-- A position in the template: the character offset from 0, and the line and column from 1. -/
structure Pos where
  offset : Nat
  line : Nat
  column : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Why a template (or a part of it) is refused. -/
inductive Refusal where
  /-- An assembler directive (`.byte`, `.pushsection`, …). -/
  | directive (name : String)
  /-- A label definition (`1:`, `foo:`). -/
  | labelDefinition (name : String)
  /-- A local-label reference (`1b`, `1f`). -/
  | localLabelReference (ref : String)
  /-- A pseudo-prefix the printer does not write (`{vex}`, `{load}`, …). -/
  | pseudoPrefix (name : String)
  /-- A prefix the printer does not write (`repe`, `fs`, `data32`, `xacquire`, …). -/
  | unsupportedPrefix (name : String)
  /-- Prefixes at the end of the template, with no instruction to apply to. -/
  | danglingPrefix (name : String)
  /-- A prefix in its own statement (`lock;`) that `as` would emit before the next
  instruction's own prefixes, which no printed instruction reproduces (`lock; incw (%rax)` is
  `f0 66 ff 00`, `lock incw (%rax)` is `66 f0 ff 00`). -/
  | foldedPrefix (name : String)
  /-- A mnemonic the parser does not know (an unknown word, or an instruction Kraken lacks,
  such as `syscall` or `int3`), refused before the operands are read. -/
  | unknownMnemonic (mnemonic : String)
  /-- A known mnemonic, but no instruction prints as the statement. -/
  | unsupportedInstruction (mnemonic : String)
  /-- A mnemonic without a size suffix whose operands do not determine the size. -/
  | ambiguousSuffix (mnemonic : String) (forms : List String)
  /-- `movabs`, which Kraken's AST does not record. -/
  | movabs (mnemonic : String)
  /-- A mnemonic with an encoding suffix (`mov.s`, `.d8`, `.d32`). -/
  | mnemonicSuffix (mnemonic : String)
  /-- A string literal. -/
  | stringLiteral
  /-- A character constant (`'a`). -/
  | characterConstant
  /-- A character outside the accepted grammar. -/
  | unsupportedCharacter (c : Char)
  /-- A number outside GNU `as`'s integer forms, or outside 64 bits. -/
  | unsupportedNumber (token : String)
  /-- The tokens do not form an instruction. -/
  | syntax (message : String)
  /-- A `/*` comment without its `*/`. -/
  | unterminatedComment
  /-- The printer would not render the instruction faithfully (`X86.instrIssues`). -/
  | formIssues (issues : List FormIssue)
  /-- The instruction checker rejects it (unsupported, unencodable, or a feature disabled). -/
  | rejected (e : InstrCheckError)
  /-- The printed instruction does not parse back to it. -/
  | roundTrip (printed : String)
  /-- A clobber name that is not a register name nor `cc`, `memory` or `redzone`. -/
  | unknownClobber (name : String)
  deriving Repr

/-- The constructor's name (the tests' expected refusal kinds). -/
def Refusal.kind : Refusal → String
  | .directive .. => "directive" | .labelDefinition .. => "labelDefinition"
  | .localLabelReference .. => "localLabelReference" | .pseudoPrefix .. => "pseudoPrefix"
  | .unsupportedPrefix .. => "unsupportedPrefix" | .danglingPrefix .. => "danglingPrefix"
  | .foldedPrefix .. => "foldedPrefix"
  | .unknownMnemonic .. => "unknownMnemonic"
  | .unsupportedInstruction .. => "unsupportedInstruction"
  | .ambiguousSuffix .. => "ambiguousSuffix" | .movabs .. => "movabs"
  | .mnemonicSuffix .. => "mnemonicSuffix" | .stringLiteral => "stringLiteral"
  | .characterConstant => "characterConstant"
  | .unsupportedCharacter .. => "unsupportedCharacter"
  | .unsupportedNumber .. => "unsupportedNumber" | .syntax .. => "syntax"
  | .unterminatedComment => "unterminatedComment"
  | .formIssues .. => "formIssues" | .rejected .. => "rejected" | .roundTrip .. => "roundTrip"
  | .unknownClobber .. => "unknownClobber"

/-- The text of a refusal. -/
def Refusal.describe : Refusal → String
  | .directive n => s!"directive `{n}` (directives are not supported in inline asm)"
  | .labelDefinition n => s!"label definition `{n}:` (labels are not supported in inline asm)"
  | .localLabelReference r => s!"local-label reference `{r}` (labels are not supported in inline asm)"
  | .pseudoPrefix t => s!"pseudo-prefix `\{{t}}` is not supported here"
  | .unsupportedPrefix n => s!"prefix `{n}` is not supported"
  | .danglingPrefix n => s!"prefix `{n}` at the end of the template, with no instruction"
  | .foldedPrefix n =>
    s!"prefix `{n}` in its own statement would change what `as` emits for the instruction; write it on the instruction's line"
  | .unknownMnemonic m => s!"unknown or unsupported instruction `{m}`"
  | .unsupportedInstruction m => s!"no supported form of `{m}` has these operands"
  | .ambiguousSuffix m fs => s!"`{m}` needs a size suffix here: it could be any of {fs}"
  | .movabs m => s!"`{m}` is not supported (Kraken's AST does not record `movabs`)"
  | .mnemonicSuffix m => s!"mnemonic `{m}` has an encoding suffix, which is not supported"
  | .stringLiteral => "string literal (not supported in inline asm)"
  | .characterConstant => "character constant (not supported in inline asm)"
  | .unsupportedCharacter c => s!"character {repr c} is not supported"
  | .unsupportedNumber t => s!"number `{t}` is not supported"
  | .syntax m => m
  | .unterminatedComment => "unterminated `/*` comment"
  | .formIssues is => s!"the instruction would not print faithfully: {repr is}"
  | .rejected e => s!"the instruction checker rejects it: {e}"
  | .roundTrip p => s!"the instruction prints as `{p}`, which does not parse back to it"
  | .unknownClobber n => s!"unknown clobber `{n}`"

/-- The refusal for a parser error. -/
def refusalOf : Att.ParseError.Kind → Refusal
  | .unsupportedCharacter c => .unsupportedCharacter c
  | .unsupportedNumber t => .unsupportedNumber t
  | .localLabelReference t => .localLabelReference t
  | .syntax m => .syntax m
  | .unknownMnemonic m => .unknownMnemonic m
  | .unsupportedPrefix p => .unsupportedPrefix p
  | .pseudoPrefix p => .pseudoPrefix p
  | .movabs m => .movabs m
  | .mnemonicSuffix m => .mnemonicSuffix m
  | .noForm m => .unsupportedInstruction m
  | .ambiguous m fs => .ambiguousSuffix m fs

/-- A refusal, with where it is: the position in the template and the statement (after comment
removal), or none for a clobber. -/
structure Error where
  pos : Option Pos
  statement : String
  refusal : Refusal
  deriving Repr

instance : ToString Error where
  toString e := match e.pos with
    | some p => s!"inline asm, line {p.line}, column {p.column}: {e.refusal.describe}" ++
        (if e.statement.isEmpty then "" else s!" in `{e.statement}`")
    | none => s!"inline asm: {e.refusal.describe}"

/-! ## Statements -/

/-- A statement: its characters after comment removal (tabs read as spaces), each with its
offset in the template. -/
abbrev Stmt := Array (Char × Nat)

/-- The text of a statement. -/
def Stmt.text (s : Stmt) : String := String.ofList (s.toList.map (·.1))

/-- The position of template offset `o`. -/
def posOf (t : String) (o : Nat) : Pos :=
  let pre := t.toList.take o
  let line := pre.count '\n' + 1
  let col := (pre.reverse.takeWhile (· != '\n')).length + 1
  { offset := o, line, column := col }

/-- Drop leading and trailing spaces. -/
def Stmt.trim (s : Stmt) : Stmt :=
  ((s.toList.dropWhile (·.1 == ' ')).reverse.dropWhile (·.1 == ' ')).reverse.toArray

/-- The lexer's state: in code, in a `#` comment, or in a `/*` comment opened at an offset. -/
inductive LexState where
  | code
  | line
  | block (start : Nat)
  /-- In a string literal opened at an offset (kept in the statement, refused by `prepare`). -/
  | str (start : Nat)

/-- Append the current statement, trimmed, unless it is empty. -/
def flush (cur : Stmt) (out : Array Stmt) : Array Stmt :=
  let s := cur.trim
  if s.isEmpty then out else out.push s

/-- Split the template's characters into statements (see the module documentation). A refusal
is the offset and the reason. -/
def lexAux : List (Char × Nat) → LexState → Stmt → Array Stmt → Except (Nat × Refusal) (Array Stmt)
  | [], .block o, _, _ => .error (o, .unterminatedComment)
  | [], .str o, _, _ => .error (o, .stringLiteral)
  | [], _, cur, out => .ok (flush cur out)
  | ('\\', i) :: (c, j) :: rest, .str o, cur, out =>
    lexAux rest (.str o) ((cur.push ('\\', i)).push (c, j)) out
  | (c, i) :: rest, .str o, cur, out =>
    if c == '"' then lexAux rest .code (cur.push (c, i)) out
    else lexAux rest (.str o) (cur.push (c, i)) out
  | (c, _) :: rest, .line, cur, out =>
    if c == '\n' then lexAux rest .code #[] (flush cur out) else lexAux rest .line cur out
  | ('*', _) :: ('/', _) :: rest, .block _, cur, out => lexAux rest .code cur out
  | _ :: rest, .block o, cur, out => lexAux rest (.block o) cur out
  | ('/', i) :: ('*', _) :: rest, .code, cur, out => lexAux rest (.block i) (cur.push (' ', i)) out
  | (c, i) :: rest, .code, cur, out =>
    if c == '\n' || c == ';' then lexAux rest .code #[] (flush cur out)
    else if c == '#' then lexAux rest .line cur out
    else if c == '"' then lexAux rest (.str i) (cur.push (c, i)) out
    else if c == '\'' then
      -- A character constant `'c` (or `'\c`): its character is not a separator or comment.
      match rest with
      | ('\\', j) :: (d, k) :: rest' =>
        lexAux rest' .code (((cur.push (c, i)).push ('\\', j)).push (d, k)) out
      | (d, j) :: rest' => lexAux rest' .code ((cur.push (c, i)).push (d, j)) out
      | [] => .ok (flush (cur.push (c, i)) out)
    else if c == '\t' then lexAux rest .code (cur.push (' ', i)) out
    else lexAux rest .code (cur.push (c, i)) out
termination_by l => l.length

/-- The template's statements (see the module documentation). -/
def lex (t : String) : Except (Nat × Refusal) (Array Stmt) :=
  lexAux (t.toList.zipIdx) .code #[] #[]

/-! ## Statements before the parser -/

/-- A character of a word: a letter, digit, `_`, `.` or `$` (`as` symbol characters, as in
`Att.isWordChar`; a `$` cannot start a word there, but that does not matter for the label and
directive checks). -/
def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '$'

/-- The words (maximal runs of word characters) with their indices. -/
def words (s : Stmt) : List (String × Nat) :=
  let rec go : List (Char × Nat) → Nat → Option (List Char × Nat) → List (String × Nat) →
      List (String × Nat)
    | [], _, cur, acc => (match cur with
        | some (w, j) => (String.ofList w.reverse, j) :: acc
        | none => acc).reverse
    | (c, _) :: rest, k, cur, acc =>
      if isWordChar c then
        match cur with
        | some (w, j) => go rest (k + 1) (some (c :: w, j)) acc
        | none => go rest (k + 1) (some ([c], k)) acc
      else
        match cur with
        | some (w, j) => go rest (k + 1) none ((String.ofList w.reverse, j) :: acc)
        | none => go rest (k + 1) none acc
  go s.toList 0 none []

/-- A statement for the parser: its text, the template offset of each character, and whether
it is only prefixes (`lock;`). -/
structure Prepared where
  text : String
  offs : Array Nat
  prefixOnly : Bool
  deriving Repr, Inhabited

/-- The checks before the parser (see the module documentation), on a non-empty trimmed
statement. A refusal is the index in the statement and the reason. -/
def prepare (s : Stmt) (pfx : String := "") : Except (Nat × Refusal) Prepared := do
  let cs := s.map (·.1)
  let ws := words s
  -- Label definitions and directives, named by their first word, before anything they contain.
  if let some (w0, 0) := ws.head? then
    let after := (cs.toList.drop w0.length).dropWhile (· == ' ')
    if after.head? == some ':' then throw (0, .labelDefinition w0)
    if w0.startsWith "." then throw (0, .directive w0)
  -- An unknown mnemonic, before the literals in its operands (`frob "a"`), with the pending
  -- prefixes `pfx` of earlier statements (`repe; cmpsb` is refused for its prefix).
  let lead := if pfx.isEmpty then 0 else pfx.length + 1
  if let some (m, k) := Att.unknownHead? ((if pfx.isEmpty then "" else pfx ++ " ") ++ s.text)
      (Opaque.named? · |>.isSome) then
    if k ≥ lead then throw (k - lead, .unknownMnemonic m)
  for h : k in [0:cs.size] do
    if cs[k] == '"' then throw (k, .stringLiteral)
    if cs[k] == '\'' then throw (k, .characterConstant)
  -- Only prefix words and spaces: the prefixes of the next statement.
  let prefixOnly := !ws.isEmpty && ws.all (Att.isPrefixWord ·.1.toLower) &&
    cs.all (fun c => isWordChar c || c == ' ')
  return { text := s.text, offs := s.map (·.2), prefixOnly }

/-- Apply pending prefixes (from statements that were only prefixes) to a statement. -/
def Prepared.withPrefix (p : Prepared) (pfx : String) (pfxOffs : Array Nat) : Prepared :=
  if pfx.isEmpty then p else
  { p with text := pfx ++ " " ++ p.text, offs := pfxOffs.push (pfxOffs.back?.getD 0) ++ p.offs }

/-! ## The template parser -/

/-- Check one parsed instruction: printed faithfully, accepted by the instruction checker, and
printing and parsing back to itself. -/
def checkParsed (fs : FeatureSet) (i : Instr) : Except Refusal Instr := do
  let issues := X86.instrIssues i
  if !issues.isEmpty then throw (.formIssues issues)
  match checkInstr fs i with
  | .error e => throw (.rejected e)
  | .ok _ =>
    let printed := x86_64.printInstr i
    match Att.parseInstr printed with
    | .ok i' => if i' == i then return i else throw (.roundTrip printed)
    | .error _ => throw (.roundTrip printed)

/-- The byte of a prefix word that may stand in its own statement: those GNU `as` 2.46 takes
there silently (black-box checked with `--fatal-warnings`). Not `data16` or `addr32`: `as`
warns "stand-alone prefix" about both (and an `addr32` alone leaves it encoding the next
instruction for 64-bit addresses and then prefixing `67`, which can change the relocation:
`addr32; movl sym, %eax` is `67 8b 04 25` with `R_X86_64_32S`), so they are refused
(`foldedPrefix`). -/
def prefixByte : String → Option UInt8
  | "lock" => some 0xF0 | "rep" => some 0xF3 | "notrack" => some 0x3E | _ => none

/-- Whether folding the standalone prefixes `pfx` into the instruction `i` keeps what `as`
emits: their bytes, then the bytes and relocations of the instruction without them (`i0`), as
the encoder writes them (it agrees with `as`, `tests/encoding-oracle.sh`). -/
def foldKeepsBytes (fs : FeatureSet) (pfx : String) (i i0 : Instr) : Bool :=
  match ((pfx.splitOn " ").filter (· ≠ "")).mapM (prefixByte ·.toLower), checkInstr fs i,
      checkInstr fs i0 with
  | some bs, .ok f, .ok f0 =>
    f.bytes == bs ++ f0.bytes &&
      f.fixups == f0.fixups.map fun x => { x with offset := x.offset + bs.length }
  | _, _, _ => false

/-- A template's item as the program printer writes it (`VerifiedAsm.Print`, without the
leading tab): an instruction's printing, or the bytes of an instruction of `opaques` (a
`.byte` or `.ascii` line). -/
def itemText? : Item → Option String
  | .kraken (.instr i) => some (x86_64.printInstr i)
  | .kraken (.byteArray b) => some ("\n".intercalate ((Print.byteLines b).map fun l => (l.drop 1).copy))
  | _ => none

/-- Parse a substituted inline-asm template into instructions in the current section, or refuse
it with the first problem (see the module documentation). `clobbers` are the declared clobber
names, refused when unknown (`checkClobbers` checks them against the instructions); `features`
are the enabled CPU features for `checkInstr`. -/
def parseTemplate (template : String) (clobbers : List String := [])
    (features : FeatureSet := []) : Except Error (Array Item) := do
  let at_ (o : Nat) (stmt : String) (r : Refusal) : Error :=
    { pos := some (posOf template o), statement := stmt, refusal := r }
  for c in clobbers do
    unless isClobberName c do
      throw { pos := none, statement := "", refusal := .unknownClobber c }
  let stmts ← match lex template with
    | .ok s => pure s
    | .error (o, r) => throw (at_ o "" r)
  let mut items : Array Item := #[]
  let mut pfx : String := ""
  let mut pfxOffs : Array Nat := #[]
  for s in stmts do
    let p ← match prepare s pfx with
      | .ok p => pure p
      | .error (k, r) => throw (at_ (s[k]?.map (·.2) |>.getD 0) s.text r)
    if p.prefixOnly then
      pfx := if pfx.isEmpty then p.text else pfx ++ " " ++ p.text
      pfxOffs := if pfxOffs.isEmpty then p.offs else pfxOffs.push (p.offs[0]?.getD 0) ++ p.offs
      continue
    let alone := p
    let folded := pfx
    let p := p.withPrefix pfx pfxOffs
    pfx := ""; pfxOffs := #[]
    let offAt (k : Nat) : Nat := p.offs[k]?.getD (p.offs.back?.map (· + 1) |>.getD 0)
    -- An instruction Kraken lacks (`opaques`): its bytes, with no prefixes and no operands.
    if let some h := Att.head? p.text then
      if let some o := Opaque.named? h.mnemonic then
        if let some (pf, k) := h.prefixes.head? then
          throw (at_ (offAt k) p.text (if pf.startsWith "{" then
            .pseudoPrefix (pf.drop 1 |>.dropEnd 1).copy else .unsupportedPrefix pf))
        if h.operands then
          throw (at_ (offAt h.mnemonicAt) p.text (.unsupportedInstruction h.mnemonic))
        if let some f := o.feature then
          unless features.contains f do
            throw (at_ (offAt h.mnemonicAt) p.text (.rejected (.featureDisabled f)))
        items := items.push o.item
        continue
    match Att.parseInstr p.text with
    | .error e => throw (at_ (offAt e.offset) p.text (refusalOf e.kind))
    | .ok i =>
      match checkParsed features i with
      | .error r =>
        let k := match Att.lex p.text with
          | .ok ts => (Att.split ts.toList p.text.length).toOption.map (·.mnemonicAt) |>.getD 0
          | .error _ => 0
        throw (at_ (offAt k) p.text r)
      | .ok i =>
        unless folded.isEmpty do
          let ok := match Att.parseInstr alone.text with
            | .ok i0 => foldKeepsBytes features folded i i0
            | .error _ => false
          unless ok do throw (at_ (offAt 0) p.text (.foldedPrefix folded))
        items := items.push (Item.instr i)
  if !pfx.isEmpty then
    throw (at_ (pfxOffs[0]?.getD 0) pfx (.danglingPrefix pfx))
  return items

end X86Asm.InlineAsm
