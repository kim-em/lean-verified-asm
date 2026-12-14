/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Check
import X86Asm.Program.X86
import X86Asm.InlineAsm.Clobbers

/-!
# GNU extended inline-asm templates

A C compiler's inline assembly reaches this library as the *template* text after operand
substitution (GCC manual, "Extended Asm"), for example `addl %ecx, %eax`, with the declared
clobbers. `parseTemplate` turns it into checked instructions (`Item.instr`) in the current
section, or refuses it with a diagnostic naming the construct and its position. Nothing is
passed through as text (PLAN.md, "Inline assembly blocks").

**Statements** (GNU `as` manual, "Statements", and the i386 "Special Characters" node). A
statement ends at a newline or at `;`, the x86 statement separator; tabs are whitespace, so the
usual `"\n\t"` joins are plain separators. Empty and whitespace-only statements are skipped (the
compiler barrier `""` gives no items).

**Comments.** As GNU `as` for x86-64 ELF reads them: `#` starts a comment to the end of the line
(anywhere on the line; so `;` after it separates nothing, and a `#` line such as `# 12 "f.c"` or
`#APP` is a comment, which changes no bytes); `/* … */` is a comment that reads as one space,
even when it spans lines (it then separates nothing: `nop /*⏎*/ nop` is one statement, as for
`as`); an unterminated `/*` is refused. `/` is *not* a comment character: on x86-64 GNU/Linux
`as` reads it as division (black-box checked: `movl $4/2, %eax` assembles to `movl $2`).
String literals and character constants are recognised (so the `;` in `.ascii "a;b"` and the
`#` in `movb $'#, %al` neither separate nor comment) and then refused.

**The grammar accepted** (`prepare`, then Kraken's AT&T parser on each statement):

* only printable ASCII letters, digits, spaces and `% $ , ( ) : . _ @ + - *` outside comments;
  everything else is refused by character (`unsupportedCharacter`), including `"` (strings,
  `stringLiteral`), `'` (character constants, `characterConstant`), `/`, `~`, `<`, `>`, `|`,
  `&`, `^`, `!`, `[`, `]`, `\`, `=` and every non-ASCII character. This also keeps Lean's own
  syntax away from Kraken's parser, which runs on Lean's tokenizer: `--` would start a Lean
  comment (`pushq $5--5` would read as `pushq $5`), so `--` is refused (`doubleMinus`);
* numbers are `0`, decimal, octal (`010`), hexadecimal (`0x…`) or binary (`0b…`), as GNU `as`
  reads them; `1b`/`1f` are local-label references (`localLabelReference`); anything else that
  starts with a digit (`1_0`, `0o10`, `1.5`, `1e5`) is refused (`unsupportedNumber`);
* a statement is an instruction: a mnemonic, optionally after prefixes, with its operands. A
  first word followed by `:` is a label definition (`labelDefinition`: `1:`, `foo:`, `foo: nop`),
  a first word starting with `.` a directive (`directive`), `{…}` a pseudo-prefix
  (`pseudoPrefix`; Kraken's parser drops `{disp32}` on a branch, which changes the bytes);
* mnemonics, prefixes and register names may be in any case (`as` accepts `NOP` and `%EAX`);
  they are lowercased for Kraken's parser, which knows only lower case; symbol names keep
  their case;
* a statement that is only prefixes (`lock;` and `rep;`, as in `lock; cmpxchgq …`, the Linux
  `LOCK_PREFIX` spelling) applies them to the next statement, as `as` does (black-box checked:
  `lock; cmpxchgq %rcx, (%rdi)` and `lock cmpxchgq %rcx, (%rdi)` assemble to the same bytes); a
  template ending in prefixes is refused (`danglingPrefix`);
* `movabs` is refused (`movabs`): Kraken's AST does not record it, and `movq $1, %rax` (7 bytes)
  is not `movabsq $1, %rax` (10 bytes); so are mnemonics with a `.` (the encoding suffixes
  `.s`, `.d8`, `.d32`: `mnemonicSuffix`).

Each statement must then parse, with Kraken's parser, to exactly one instruction; it must have
no `X86.instrIssues` (the printer renders it faithfully), pass `checkInstr` (encodable, its CPU
features enabled), and print and parse back to the same instruction. A failing parse is
`unknownMnemonic` when Kraken stops at the mnemonic (it does not know the instruction, e.g.
`cpuid`, `pause`), `unsupportedPrefix` when it stops at a leading prefix it does not know
(`repe`, `fs`, `data32`), and otherwise `unsupportedInstruction` with Kraken's message.

**Kraken's parser is a run-time parameter.** It is `Kraken.X64.Parser.parse : String → IO
Program`, implemented by `@[implemented_by]` (it elaborates the text in a Lean environment
loaded at run time), which this library may not depend on (PLAN.md, "Ground rules": the audit
walks every library definition). `parseTemplate` therefore takes the statement parser as an
argument: pass `Kraken.X64.Parser.parse` (import `Kraken.X64.Parser`; it must not be called
concurrently, and needs Kraken's `.olean` files on `LEAN_PATH`, as under `lake exe`). The
tests do exactly that.
-/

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
  /-- A pseudo-prefix (`{disp32}`, `{vex}`, `{load}`, …). -/
  | pseudoPrefix (text : String)
  /-- A prefix Kraken's parser does not accept here (`repe`, `fs`, `data32`, `xacquire`, …). -/
  | unsupportedPrefix (name : String)
  /-- Prefixes at the end of the template, with no instruction to apply to. -/
  | danglingPrefix (name : String)
  /-- A mnemonic Kraken's parser does not know (an unknown word, or an instruction Kraken
  lacks, such as `cpuid` or `pause`). -/
  | unknownMnemonic (mnemonic : String) (detail : String)
  /-- A known mnemonic whose operands (or prefixes) Kraken's parser rejects. -/
  | unsupportedInstruction (mnemonic : String) (detail : String)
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
  /-- A number outside GNU `as`'s integer forms that Kraken's parser reads the same way. -/
  | unsupportedNumber (token : String)
  /-- `--` (a Lean comment to Kraken's parser). -/
  | doubleMinus
  /-- A `/*` comment without its `*/`. -/
  | unterminatedComment
  /-- The statement parsed to this many directives, not one instruction (`nop nop`). -/
  | notOneInstruction (count : Nat)
  /-- The statement parsed to a directive that is not an instruction. -/
  | notAnInstruction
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
  | .unknownMnemonic .. => "unknownMnemonic"
  | .unsupportedInstruction .. => "unsupportedInstruction" | .movabs .. => "movabs"
  | .mnemonicSuffix .. => "mnemonicSuffix" | .stringLiteral => "stringLiteral"
  | .characterConstant => "characterConstant"
  | .unsupportedCharacter .. => "unsupportedCharacter"
  | .unsupportedNumber .. => "unsupportedNumber" | .doubleMinus => "doubleMinus"
  | .unterminatedComment => "unterminatedComment"
  | .notOneInstruction .. => "notOneInstruction" | .notAnInstruction => "notAnInstruction"
  | .formIssues .. => "formIssues" | .rejected .. => "rejected" | .roundTrip .. => "roundTrip"
  | .unknownClobber .. => "unknownClobber"

/-- The text of a refusal. -/
def Refusal.describe : Refusal → String
  | .directive n => s!"directive `{n}` (directives are not supported in inline asm)"
  | .labelDefinition n => s!"label definition `{n}:` (labels are not supported in inline asm)"
  | .localLabelReference r => s!"local-label reference `{r}` (labels are not supported in inline asm)"
  | .pseudoPrefix t => s!"pseudo-prefix `{t}` is not supported"
  | .unsupportedPrefix n => s!"prefix `{n}` is not supported"
  | .danglingPrefix n => s!"prefix `{n}` at the end of the template, with no instruction"
  | .unknownMnemonic m d => s!"unknown or unsupported instruction `{m}` ({d})"
  | .unsupportedInstruction m d => s!"unsupported form of `{m}`: {d}"
  | .movabs m => s!"`{m}` is not supported (Kraken's AST does not record `movabs`)"
  | .mnemonicSuffix m => s!"mnemonic `{m}` has an encoding suffix, which is not supported"
  | .stringLiteral => "string literal (not supported in inline asm)"
  | .characterConstant => "character constant (not supported in inline asm)"
  | .unsupportedCharacter c => s!"character {repr c} is not supported"
  | .unsupportedNumber t => s!"number `{t}` is not supported"
  | .doubleMinus => "`--` is not supported"
  | .unterminatedComment => "unterminated `/*` comment"
  | .notOneInstruction n => s!"the statement reads as {n} instructions, not one"
  | .notAnInstruction => "the statement is not an instruction"
  | .formIssues is => s!"the instruction would not print faithfully: {repr is}"
  | .rejected e => s!"the instruction checker rejects it: {e}"
  | .roundTrip p => s!"the instruction prints as `{p}`, which does not parse back to it"
  | .unknownClobber n => s!"unknown clobber `{n}`"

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

/-! ## Words and the checks before Kraken's parser -/

def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'

/-- The characters accepted outside comments. -/
def isAllowedChar (c : Char) : Bool :=
  c.isAlphanum || " %$,():._@+-*".contains c

/-- The words (maximal runs of letters, digits, `_` and `.`) with their indices. -/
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

/-- The prefixes GNU `as` knows for x86 (GNU `as` manual, i386 "Instruction Prefixes"),
written as words before a mnemonic. -/
def gasPrefixes : List String :=
  ["lock", "rep", "repe", "repz", "repne", "repnz", "notrack", "data16", "data32", "addr16",
   "addr32", "rex", "rex64", "cs", "ds", "es", "fs", "gs", "ss", "xacquire", "xrelease", "bnd"]

def isPrefixWord (w : String) : Bool :=
  let w := w.toLower
  gasPrefixes.contains w || w.startsWith "rex."

def allDigits (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-- Whether a word that starts with a digit is a number GNU `as` and Kraken's parser read the
same way: `0`, decimal, octal, hexadecimal or binary. -/
def numberOk (w : String) : Bool :=
  let cs := w.toList
  match cs with
  | ['0'] => true
  | '0' :: x :: ds =>
    if x == 'x' || x == 'X' then !ds.isEmpty && ds.all Char.isHexDigit
    else if x == 'b' || x == 'B' then !ds.isEmpty && ds.all (fun c => c == '0' || c == '1')
    else (x :: ds).all (fun c => '0' ≤ c && c ≤ '7')
  | d :: ds => d.isDigit && d != '0' && ds.all Char.isDigit
  | [] => false

/-- Whether a word is a local-label reference `Nb`/`Nf`. -/
def isLocalRef (w : String) : Bool :=
  (w.endsWith "b" || w.endsWith "f") && allDigits (w.dropEnd 1).copy

/-- A statement ready for Kraken's parser: its text (mnemonic, prefixes and registers
lowercased), the template offset of each character, the mnemonic and its index, or the prefixes
when the statement is only prefixes. -/
structure Prepared where
  text : String
  offs : Array Nat
  mnemonic : String
  mnemonicAt : Nat
  /-- Whether the statement starts with a prefix word. -/
  prefixed : Bool
  /-- The statement is only these prefixes (`lock;`). -/
  prefixOnly : Bool
  deriving Repr, Inhabited

/-- The checks before Kraken's parser (see the module documentation), on a non-empty trimmed
statement. A refusal is the index in the statement and the reason. -/
def prepare (s : Stmt) : Except (Nat × Refusal) Prepared := do
  let cs := s.map (·.1)
  -- Pseudo-prefixes first: their braces are otherwise refused characters.
  if cs[0]? == some '{' then
    let t := String.ofList (cs.toList.takeWhile (· != '}')) ++ "}"
    throw (0, .pseudoPrefix t)
  let ws := words s
  -- Label definitions and directives, named by their first word, before anything they contain.
  if let some (w0, 0) := ws.head? then
    let after := (cs.toList.drop w0.length).dropWhile (· == ' ')
    if after.head? == some ':' then throw (0, .labelDefinition w0)
    if w0.startsWith "." then throw (0, .directive w0)
  for h : k in [0:cs.size] do
    let c := cs[k]
    if c == '"' then throw (k, .stringLiteral)
    if c == '\'' then throw (k, .characterConstant)
    unless isAllowedChar c do throw (k, .unsupportedCharacter c)
    if c == '-' && cs[k + 1]? == some '-' then throw (k, .doubleMinus)
  let some (w0, j0) := ws.head? | throw (0, .unknownMnemonic s.text "no mnemonic")
  if j0 != 0 then throw (0, .unknownMnemonic s.text "no mnemonic")
  for (w, j) in ws do
    if w.front.isDigit then
      if isLocalRef w then throw (j, .localLabelReference w)
      unless numberOk w do throw (j, .unsupportedNumber w)
  -- Prefixes, then the mnemonic.
  let pfx := ws.takeWhile (isPrefixWord ·.1)
  let rest := ws.drop pfx.length
  -- Words to lowercase: the prefixes, the mnemonic, and every word right after `%`.
  let lowerAt : List (Nat × Nat) :=
    (pfx ++ rest.take 1).map (fun (w, j) => (j, w.length)) ++
      (ws.filter fun (_, j) => j > 0 && cs[j - 1]? == some '%').map (fun (w, j) => (j, w.length))
  let lowered := cs.mapIdx fun k c =>
    if lowerAt.any (fun (j, n) => j ≤ k && k < j + n) then c.toLower else c
  let text := String.ofList lowered.toList
  let offs := s.map (·.2)
  match rest.head? with
  | none =>
    -- Only prefixes: nothing else may follow them.
    let lastEnd := match pfx.getLast? with | some (w, j) => j + w.length | none => 0
    if lastEnd != cs.size then throw (lastEnd, .unknownMnemonic s.text "no mnemonic")
    return { text, offs, mnemonic := "", mnemonicAt := 0, prefixed := true, prefixOnly := true }
  | some (m, j) =>
    let m := m.toLower
    if m.startsWith "movabs" then throw (j, .movabs m)
    if m.contains '.' then throw (j, .mnemonicSuffix m)
    return { text, offs, mnemonic := m, mnemonicAt := j, prefixed := !pfx.isEmpty,
             prefixOnly := false }

/-- Apply pending prefixes (from statements that were only prefixes) to a statement. -/
def Prepared.withPrefix (p : Prepared) (pfx : String) (pfxOffs : Array Nat) : Prepared :=
  if pfx.isEmpty then p else
  { p with text := pfx ++ " " ++ p.text, offs := pfxOffs.push (pfxOffs.back?.getD 0) ++ p.offs,
           mnemonicAt := p.mnemonicAt + pfx.length + 1, prefixed := true }

/-- The column (from 0) of a Kraken parser message `<input>:1:C: msg`, and the message. -/
def krakenColumn (msg : String) : Option Nat × String :=
  match msg.splitOn ":" with
  | "<input>" :: _ :: c :: rest =>
    match c.toNat? with
    | some n => (some n, (":".intercalate rest).trimAscii.copy)
    | none => (none, msg)
  | _ => (none, msg)

/-- Classify a failed parse of `p` by where Kraken's parser stopped (see the module
documentation). The result is the index in `p.text` and the refusal. -/
def classifyParseError (p : Prepared) (msg : String) : Nat × Refusal :=
  let (col, detail) := krakenColumn msg
  let first := (p.text.toList.takeWhile isWordChar)
  match col with
  | some 0 =>
    if p.prefixed then (0, .unsupportedPrefix (String.ofList first))
    else (0, .unknownMnemonic p.mnemonic detail)
  | some c =>
    if c == p.mnemonicAt && !p.prefixed then (c, .unknownMnemonic p.mnemonic detail)
    else (c, .unsupportedInstruction p.mnemonic detail)
  | none => (p.mnemonicAt, .unsupportedInstruction p.mnemonic detail)

/-! ## The template parser -/

/-- Check one parsed statement: exactly one instruction, printed faithfully, accepted by the
instruction checker, and printing back to itself through `parse`. -/
def checkParsed (parse : String → IO _root_.Program) (fs : FeatureSet) (p : Prepared)
    (prog : _root_.Program) : IO (Except (Nat × Refusal) Instr) := do
  match prog with
  | [.instr i] =>
    let issues := X86.instrIssues i
    if !issues.isEmpty then return .error (p.mnemonicAt, .formIssues issues)
    match checkInstr fs i with
    | .error e => return .error (p.mnemonicAt, .rejected e)
    | .ok _ =>
      let printed := x86_64.printInstr i
      let back ← try (some <$> parse printed) catch _ => pure none
      if back == some [.instr i] then return .ok i
      else return .error (p.mnemonicAt, .roundTrip printed)
  | [.label l] => return .error (0, .labelDefinition l)
  | [_] => return .error (0, .notAnInstruction)
  | ds => return .error (0, .notOneInstruction ds.length)

/-- Parse a substituted inline-asm template into instructions in the current section, or refuse
it with the first problem (see the module documentation). `parse` is Kraken's AT&T parser,
`Kraken.X64.Parser.parse`; `clobbers` are the declared clobber names, refused when unknown
(`checkClobbers` checks them against the instructions); `features` are the enabled CPU features
for `checkInstr`. -/
def parseTemplate (parse : String → IO _root_.Program) (template : String)
    (clobbers : List String := []) (features : FeatureSet := []) :
    IO (Except Error (Array Item)) := do
  let at_ (o : Nat) (stmt : String) (r : Refusal) : Error :=
    { pos := some (posOf template o), statement := stmt, refusal := r }
  for c in clobbers do
    unless isClobberName c do
      return .error { pos := none, statement := "", refusal := .unknownClobber c }
  let stmts ← match lex template with
    | .ok s => pure s
    | .error (o, r) => return .error (at_ o "" r)
  let mut items : Array Item := #[]
  let mut pfx : String := ""
  let mut pfxOffs : Array Nat := #[]
  for s in stmts do
    let p ← match prepare s with
      | .ok p => pure p
      | .error (k, r) => return .error (at_ (s[k]?.map (·.2) |>.getD 0) s.text r)
    if p.prefixOnly then
      pfx := if pfx.isEmpty then p.text else pfx ++ " " ++ p.text
      pfxOffs := if pfxOffs.isEmpty then p.offs else pfxOffs.push (p.offs[0]?.getD 0) ++ p.offs
      continue
    let p := p.withPrefix pfx pfxOffs
    pfx := ""; pfxOffs := #[]
    let offAt (k : Nat) : Nat := p.offs[k]?.getD (p.offs.back?.map (· + 1) |>.getD 0)
    let prog ← try (Except.ok <$> parse p.text) catch e => pure (.error (toString e))
    match prog with
    | .error msg =>
      let (k, r) := classifyParseError p msg
      return .error (at_ (offAt k) p.text r)
    | .ok prog =>
      match ← checkParsed parse features p prog with
      | .error (k, r) => return .error (at_ (offAt k) p.text r)
      | .ok i => items := items.push (Item.instr i)
  if !pfx.isEmpty then
    return .error (at_ (pfxOffs[0]?.getD 0) pfx (.danglingPrefix pfx))
  return .ok items

end X86Asm.InlineAsm
