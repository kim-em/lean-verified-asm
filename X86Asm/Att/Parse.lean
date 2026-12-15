/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Att.Lex
public import Std.Data.HashMap

/-!
# The AT&T parser

`parseInstr : String → Except ParseError Instr` reads one instruction statement in exactly the
language the printer writes (`x86_64.printInstr`, Kraken's AT&T printer `Kraken.X64.ATT.instr`),
plus a few relaxations that GNU `as` assembles to the same bytes. It is total and pure, and has
its own lexer (`X86Asm.Att.lex`); it does not use Kraken's run-time parser.

**How a statement is read.** The tokens split into a *head*, the prefixes and pseudo-prefixes
(`lock`, `rep`, `addr32`, `notrack`, `data16`, `{disp8}`, `{disp32}`), the mnemonic, and the
operands, split at the commas outside parentheses. Each operand is read into an `Opnd`: a
register, an immediate `$e`, a memory reference `seg:disp(base,index,scale)` (or an absolute
`seg:disp`), or `*` and an operand. Expressions are those the printer writes: numbers, symbols
(words, or quoted names such as `"$1"` and `"a b"`), `sym@modifier` and `.`, joined by `+` and `-` (left-associative); a number may carry a unary `-`.

**The mnemonic table is the printer's.** `samples` lists every operation at every width, with
the variants that change the mnemonic (condition codes, `rep`, the `movsx` source kinds, the
`nop` lengths, …); `table` prints each, at each address size and with and without `lock`, and
files it under the mnemonic it prints. A statement's candidates are the samples filed under its
mnemonic; `rebuild` fills a sample's operands from the parsed ones (`rebuildOp` and
`rebuildAvx` match every constructor, with no wildcard, so a new Kraken operation fails to
compile here until it is handled).

**The printer decides.** A candidate is accepted only when it prints back to the statement:
`shape (print i)` must equal the statement's shape (its head and operand tokens, numbers by
value, with two normalisations applied to both sides: a `0` displacement before `(` is dropped,
and an omitted index scale reads as `1`). The first candidate that does is the result. So every
accepted instruction is one whose printing is the statement, up to the relaxations below; where
the printer is not injective (a width index the operation does not use, such as `ret` at any
width, or the scalar SSE operations at any vector width), the first candidate in `table` order
wins: widths `W64`, `W32`, `W16`, `W8` and `W128`, `W256`, `W512`, address size `W64` first.

**Relaxations**, each assembling to the same bytes as the canonical spelling (checked by the
corpus differential, `tests/inline-asm/run.py`):

* case: mnemonics, prefixes, register names and modifiers in any case, and spaces anywhere
  between tokens (symbols keep their case), except that the mnemonic must be followed by a
  space (`as` refuses `movl%eax,%ecx` and `movl$1,%eax`);
* the prefixes of one statement in any order (`rep addr32 movsb`), and a redundant `addr32`
  when the memory operand's registers are 32-bit (`addr32 movl (%eax), %ecx`);
* a size suffix the printer leaves out, on the mnemonics `as` accepts it on (`suffixable`:
  `bsfq`, `cmovneq`, `leaq`, `cvtsi2sdq`, `seteb`), when it is the operation's width; `q` on
  `call`, `ret`, `leave` and an indirect `jmp` (`as` refuses `jmpq foo` and `addll`);
* a size suffix the printer writes but the statement leaves out (`mov %eax, %ebx`), when exactly
  one width of a general-purpose instruction fits the operands (otherwise `ambiguous`; never for
  vector instructions, as `as` refuses `mov %rax, %xmm1`);
* the GNU `as` and Intel aliases: condition codes (`jz`, `setnae`, `cmovc`, …), `sal`, `cqo`,
  `cdq`, `cwd`, `cdqe`, `cwde`, `cbw`, and `movzbl`/`movslq`-style names with a register source;
* `xchg` with its memory operand first, and a shift or rotate with no count (by 1);
* `0(…)` for `(…)`, `(b,i)` for `(b,i,1)`, and a signed zero (`$-0`, `-0(%rax)`) for `0`;
* a symbol quoted or not when it lexes as a word (`"foo"` for `foo`, `.foo` for the printer's
  `".foo"`; `unquote`).

Literals are signed 64-bit: `0` to `2^63 - 1`, and with a unary `-` down to `-2^63`. GNU `as`
also takes the unsigned bit patterns up to `2^64 - 1` (`$0xffffffffffffffff` for `$-1`); they
are refused (`unsupportedNumber`).
-/

@[expose] public section

namespace X86Asm.Att

open Kraken.X64

/-! ## Operands -/

/-- A memory reference as written: `seg:disp(base,index,scale)`, or `seg:disp` without
parentheses. -/
structure MemOp where
  seg : Option Segment := none
  disp : Option ConstExpr := none
  parens : Bool := false
  base : Option String := none
  index : Option String := none
  scale : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- An operand as written. -/
inductive Opnd where
  | reg (name : String)
  | imm (e : ConstExpr)
  | mem (m : MemOp)
  | ind (o : Opnd)
  deriving DecidableEq, Repr, Inhabited

def modifiers : List SymModifier := [.got, .plt, .tpoff, .gottpoff, .tlsgd, .tlsld, .dtpoff]

abbrev TokList := List (Tok × Nat)

def offsetOf (ts : TokList) (dflt : Nat) : Nat := (ts.head?.map (·.2)).getD dflt

/-- A number as an `Int64`, negated or not. -/
def int64Of (neg : Bool) (n : Nat) (at_ : Nat) : Except ParseError ConstExpr :=
  if neg then
    if n ≤ 2 ^ 63 then .ok (.int64 (Int64.ofInt (-(n : Int))))
    else .error ⟨at_, .unsupportedNumber s!"-{n}"⟩
  else if n < 2 ^ 63 then .ok (.int64 (Int64.ofNat n))
  else .error ⟨at_, .unsupportedNumber s!"{n}"⟩

/-- One term of an expression, and the number of tokens it takes. -/
def term (ts : TokList) (endAt : Nat) : Except ParseError (ConstExpr × Nat) :=
  match ts with
  | (.punct '-', _) :: (.num n, j) :: _ => do return (← int64Of true n j, 2)
  | (.num n, j) :: _ => do return (← int64Of false n j, 1)
  | (.word ".", _) :: _ => .ok (.before_current_instruction, 1)
  | (.word s, _) :: (.modifier m, j) :: _ =>
    match modifiers.find? (fun x => (toString x).toLower == m) with
    | some x => .ok (.sym x s, 2)
    | none => .error ⟨j, .syntax s!"unknown modifier `@{m}`"⟩
  | (.word s, _) :: _ => .ok (.label s, 1)
  | (.quoted s, _) :: (.modifier m, j) :: _ =>
    match modifiers.find? (fun x => (toString x).toLower == m) with
    | some x => .ok (.sym x s, 2)
    | none => .error ⟨j, .syntax s!"unknown modifier `@{m}`"⟩
  | (.quoted s, _) :: _ => .ok (.label s, 1)
  | (_, j) :: _ => .error ⟨j, .syntax "expected a number or a symbol"⟩
  | [] => .error ⟨endAt, .syntax "expected a number or a symbol"⟩

/-- The rest of an expression after `acc`: `+ term` or `- term`, repeated (`fuel` bounds the
steps, at least one token each). -/
def exprRest (endAt : Nat) : Nat → ConstExpr → TokList → Except ParseError ConstExpr
  | _, acc, [] => .ok acc
  | 0, _, (_, j) :: _ => .error ⟨j, .syntax "expression too long"⟩
  | fuel + 1, acc, (.punct c, j) :: rest =>
    if c == '+' || c == '-' then do
      let (t, k) ← term rest endAt
      exprRest endAt fuel (if c == '+' then .add acc t else .sub acc t) (rest.drop k)
    else .error ⟨j, .syntax s!"unexpected `{c}` in an expression"⟩
  | _, _, (_, j) :: _ => .error ⟨j, .syntax "expected `+` or `-`"⟩

/-- An expression (`endAt`: the offset to report when it is empty). -/
def expr (ts : TokList) (endAt : Nat) : Except ParseError ConstExpr := do
  let (t, k) ← term ts endAt
  exprRest endAt ts.length t (ts.drop k)

/-- Split tokens at the commas outside parentheses. -/
def splitCommas (ts : TokList) : List TokList :=
  let rec go : TokList → Nat → TokList → List TokList → List TokList
    | [], _, cur, acc => (cur.reverse :: acc).reverse
    | (.punct ',', _) :: rest, 0, cur, acc => go rest 0 [] (cur.reverse :: acc)
    | (t, i) :: rest, d, cur, acc =>
      let d' := if t == .punct '(' then d + 1 else if t == .punct ')' then d - 1 else d
      go rest d' ((t, i) :: cur) acc
  go ts 0 [] []

/-- A memory reference after its segment, if any. -/
def memOp (seg : Option Segment) (ts : TokList) (endAt : Nat) : Except ParseError MemOp := do
  match ts.findIdx? (·.1 == .punct '(') with
  | none =>
    if ts.isEmpty then throw ⟨endAt, .syntax "expected an operand"⟩
    return { seg, disp := some (← expr ts endAt) }
  | some k =>
    let dispToks := ts.take k
    let disp ← if dispToks.isEmpty then pure none else some <$> expr dispToks endAt
    let inner := ts.drop (k + 1)
    let openAt := (ts[k]?.map (·.2)).getD endAt
    let some (_, closeAt) := inner.getLast? | throw ⟨openAt, .syntax "expected `)`"⟩
    unless inner.getLast?.map (·.1) == some (.punct ')') do
      throw ⟨closeAt, .syntax "expected `)` at the end of a memory operand"⟩
    let inner := inner.dropLast
    let regAt (t : TokList) : Except ParseError (Option String) :=
      match t with
      | [] => .ok none
      | [(.reg r, _)] => .ok (some r)
      | (_, j) :: _ => .error ⟨j, .syntax "expected a register"⟩
    match splitCommas inner with
    | [b] => return { seg, disp, parens := true, base := ← regAt b }
    | [b, i] => return { seg, disp, parens := true, base := ← regAt b, index := ← regAt i }
    | [b, i, [(.num s, _)]] =>
      return { seg, disp, parens := true, base := ← regAt b, index := ← regAt i, scale := some s }
    | _ => throw ⟨openAt, .syntax "expected `(base)`, `(base,index)` or `(base,index,scale)`"⟩

/-- An operand. -/
def operand (endAt : Nat) : TokList → Except ParseError Opnd
  | (.punct '*', _) :: rest => .ind <$> operand endAt rest
  | (.punct '$', j) :: rest => do
    if rest.isEmpty then throw ⟨j, .syntax "expected an immediate after `$`"⟩
    return .imm (← expr rest endAt)
  | [(.reg r, _)] => .ok (.reg r)
  | (.reg s, j) :: (.punct ':', _) :: rest =>
    match s with
    | "fs" => .mem <$> memOp (some .fs) rest endAt
    | "gs" => .mem <$> memOp (some .gs) rest endAt
    | _ => .error ⟨j, .syntax s!"segment `%{s}` is not supported (only `%fs` and `%gs`)"⟩
  | ts => .mem <$> memOp none ts endAt

/-! ## From operands to Kraken's types -/

def allReg64 : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

def allMm : List RegMm :=
  [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14,
   .mm15, .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23, .mm24, .mm25, .mm26, .mm27,
   .mm28, .mm29, .mm30, .mm31]

def widths : List Width := [.W64, .W32, .W16, .W8]
def avxWidths : List AvxWidth := [.W128, .W256, .W512]
def condCodes : List CondCode :=
  [.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]

/-- The registers of a width. -/
def regsOf : (w : Width) → List (Reg w)
  | .W8 => allReg64.map (Reg.low · .W8) ++ [.ah, .bh, .ch, .dh]
  | .W16 => allReg64.map (Reg.low · .W16)
  | .W32 => allReg64.map (Reg.low · .W32)
  | .W64 => allReg64.map (Reg.low · .W64)

def avxRegsOf : (w : AvxWidth) → List (AvxReg w)
  | .W128 => allMm.map .xmm
  | .W256 => allMm.map .ymm
  | .W512 => allMm.map .zmm

/-- The register of width `w` the printer writes as `%n`. -/
def regNamed (w : Width) (n : String) : Option (Reg w) :=
  (regsOf w).find? (ATT.reg · == "%" ++ n)

def avxNamed (w : AvxWidth) (n : String) : Option (AvxReg w) :=
  (avxRegsOf w).find? (ATT.avxReg · == "%" ++ n)

/-- The 64-bit register whose `aw`-bit name is `n`. -/
def reg64Named (aw : Width) (n : String) : Option Reg64 :=
  allReg64.find? (fun r => ATT.reg (Reg.low r aw) == "%" ++ n)

def hasSymbol : ConstExpr → Bool
  | .label _ | .sym .. => true
  | .add a b | .sub a b => hasSymbol a || hasSymbol b
  | _ => false

def scaleOf : Nat → Option Width
  | 1 => some .W8 | 2 => some .W16 | 4 => some .W32 | 8 => some .W64 | _ => none

/-- The address of a memory reference at address size `aw`. A `%rip` displacement naming a
symbol is relative to the end of the instruction, as `as` reads `sym(%rip)`. -/
def MemOp.toAddr (aw : Width) (m : MemOp) : Option AddrExpr := do
  let base ← match m.base with
    | none => some none
    | some "rip" => if aw == .W64 then some (some .rip) else none
    | some "eip" => if aw == .W32 then some (some .rip) else none
    | some n => (reg64Named aw n).map (some ∘ .reg)
  let idx ← match m.index with
    | none => if m.scale.isSome then none else some none
    | some n => do
      let r ← reg64Named aw n
      let s ← scaleOf (m.scale.getD 1)
      some (some ⟨r, s⟩)
  if !m.parens && (base.isSome || idx.isSome) then none
  let d := m.disp.getD (.int64 0)
  let disp := if base == some .rip && hasSymbol d then .sub d .after_current_instruction else d
  return { base, idx, disp, seg := m.seg }

def toReg (w : Width) : Opnd → Option (Reg w)
  | .reg n => regNamed w n
  | _ => none

def toAddr (aw : Width) : Opnd → Option AddrExpr
  | .mem m => m.toAddr aw
  | _ => none

def toRm (w aw : Width) : Opnd → Option (RegOrMem w)
  | .reg n => (regNamed w n).map .reg
  | .mem m => (m.toAddr aw).map .mem
  | _ => none

def toOperand (w aw : Width) : Opnd → Option (Operand w)
  | .imm e => some (.imm e)
  | o => (toRm w aw o).map .regOrMem

def toCount : Opnd → Option ShiftCountExpr
  | .reg "cl" => some .cl
  | .imm e => some (.imm8 e)
  | _ => none

def toImm : Opnd → Option ConstExpr
  | .imm e => some e
  | _ => none

def toAvx (w : AvxWidth) : Opnd → Option (AvxReg w)
  | .reg n => avxNamed w n
  | _ => none

def toAvxRm (w : AvxWidth) (aw : Width) : Opnd → Option (AvxRegOrMem w)
  | .reg n => (avxNamed w n).map .avx
  | .mem m => (m.toAddr aw).map .mem
  | _ => none

/-- A bare symbol: a `jcc` target. -/
def toLabel : Opnd → Option String
  | .mem { seg := none, disp := some (.label l), parens := false, .. } => some l
  | _ => none

/-- An expression as a first term and the signed terms after it. -/
def flatten : ConstExpr → ConstExpr × List (Bool × ConstExpr)
  | .add a b => let (f, r) := flatten a; (f, r ++ [(true, b)])
  | .sub a b => let (f, r) := flatten a; (f, r ++ [(false, b)])
  | e => (e, [])

def unflatten (f : ConstExpr) (r : List (Bool × ConstExpr)) : ConstExpr :=
  r.foldl (fun acc (p, x) => if p then .add acc x else .sub acc x) f

/-- The offset `n` of `.+n` or `.-n`. -/
def dotOffset : ConstExpr → Option Int
  | .add .before_current_instruction (.int64 k) => some k.toInt
  | .sub .before_current_instruction (.int64 k) => some (-k.toInt)
  | _ => none

/-- The direct branch targets a bare expression may be, in order: the printer writes a
`.rel (.int64 k)` as `.+(2+k)` (a short `jmp`) or `.+(5+k)`, a `.rel e` relative to the end of
the instruction as `e`, and any other `.rel e` as `.+5+e` (the encoding oracle's form, tried
before the relative reading of the same text). -/
def relTargets (isJmp : Bool) (e : ConstExpr) : List RelRegOrMem :=
  let ints := match dotOffset e with
    | some n => ((if isJmp then [n - 2] else []) ++ [n - 5]).filterMap fun k =>
        if -2 ^ 63 ≤ k && k < 2 ^ 63 then some (RelRegOrMem.rel (.int64 (Int64.ofInt k))) else none
    | none => []
  let long := match flatten e with
    | (.before_current_instruction, (true, .int64 5) :: (true, t) :: rest) => [.rel (unflatten t rest)]
    | _ => []
  ints ++ long ++ [.rel (.sub e .after_current_instruction)]

def toTargets (isJmp : Bool) (aw : Width) : Opnd → List RelRegOrMem
  | .ind (.reg n) => ((regNamed .W64 n).map RelRegOrMem.reg).toList
  | .ind (.mem m) => ((m.toAddr aw).map RelRegOrMem.mem).toList
  | .mem { seg := none, disp := some e, parens := false, .. } => relTargets isJmp e
  | _ => []

/-! ## Rebuilding a sample with the parsed operands -/

/-- The operation `op` with the operands `os` instead of its own, as the printer orders them
(source first), at address size `aw`; several when the operands may be read several ways. -/
def rebuildOp {w : Width} (aw : Width) (os : List Opnd) (op : Operation w) : List (Operation w) :=
  let rm := toRm w aw
  let opd := toOperand w aw
  let rg := toReg w
  let one (f : RegOrMem w → Operation w) : List (Operation w) := match os with
    | [x] => (f <$> rm x).toList | _ => []
  let alu (f : RegOrMem w → Operand w → Operation w) : List (Operation w) := match os with
    | [x, d] => (do pure (f (← rm d) (← opd x))).toList | _ => []
  let rmReg (f : Reg w → RegOrMem w → Operation w) : List (Operation w) := match os with
    | [x, d] => (do pure (f (← rg d) (← rm x))).toList | _ => []
  let shift (f : RegOrMem w → ShiftCountExpr → Operation w) : List (Operation w) := match os with
    | [c, d] => (do pure (f (← rm d) (← toCount c))).toList | _ => []
  let dbl (f : RegOrMem w → Reg w → ShiftCountExpr → Operation w) : List (Operation w) :=
    match os with
    | [c, x, d] => (do pure (f (← rm d) (← rg x) (← toCount c))).toList | _ => []
  let xr (f : RegOrMem w → Reg w → Operation w) : List (Operation w) := match os with
    | [x, d] => (do pure (f (← rm d) (← rg x))).toList | _ => []
  let bmi (f : Reg w → RegOrMem w → Reg w → Operation w) : List (Operation w) := match os with
    | [c, x, d] => (do pure (f (← rg d) (← rm x) (← rg c))).toList | _ => []
  let addr (f : AddrExpr → Operation w) : List (Operation w) := match os with
    | [a] => (f <$> toAddr aw a).toList | _ => []
  let label (f : String → Operation w) : List (Operation w) := match os with
    | [t] => (f <$> toLabel t).toList | _ => []
  let branch (isJmp : Bool) (f : RelRegOrMem → Operation w) : List (Operation w) := match os with
    | [t] => (toTargets isJmp aw t).map f | _ => []
  match op with
  | .mov .. => alu .mov
  | .movsx (w' := w') .. => match os with
    | [x, d] => (do pure (Operation.movsx (← rm d) (← toRm w' aw x))).toList | _ => []
  | .movzx (w' := w') .. => match os with
    | [x, d] => (do pure (Operation.movzx (← rm d) (← toRm w' aw x))).toList | _ => []
  | .push _ => match os with | [x] => (Operation.push <$> opd x).toList | _ => []
  | .pop _ => one .pop
  | .leave => [.leave]
  | .setcc cc _ => one (.setcc cc)
  | .cmovcc cc .. => rmReg (.cmovcc cc)
  | .cbw => [.cbw]
  | .cwd => [.cwd]
  | .movs r => [.movs r]
  | .stos r => [.stos r]
  | .lea .. => match os with
    | [a, d] => (do pure (Operation.lea (← rg d) (← toAddr aw a))).toList | _ => []
  | .add .. => alu .add
  | .adc .. => alu .adc
  | .adcx .. => rmReg .adcx
  | .adox .. => rmReg .adox
  | .inc _ => one .inc
  | .dec _ => one .dec
  | .neg _ => one .neg
  | .sub .. => alu .sub
  | .sbb .. => alu .sbb
  | .cmp .. => alu .cmp
  | .mul _ => one .mul
  | .mulx .. => match os with
    | [x, lo, hi] => (do pure (Operation.mulx (← rg hi) (← rg lo) (← rm x))).toList | _ => []
  | .imul1 _ => one .imul1
  | .imul none .. => match os with
    | [b, a] => (do pure (Operation.imul none (← rm a) (← opd b))).toList | _ => []
  | .imul (some _) .. => match os with
    | [b, a, d] => (do pure (Operation.imul (some (← rm d)) (← rm a) (← opd b))).toList | _ => []
  | .div _ => one .div
  | .idiv _ => one .idiv
  | .test .. => alu .test
  | .and .. => alu .and
  | .not _ => one .not
  | .or .. => alu .or
  | .xor .. => alu .xor
  | .shl .. => shift .shl
  | .shr .. => shift .shr
  | .sar .. => shift .sar
  | .shld .. => dbl .shld
  | .shrd .. => dbl .shrd
  | .rol .. => shift .rol
  | .ror .. => shift .ror
  | .rcl .. => shift .rcl
  | .rcr .. => shift .rcr
  | .bswap _ => match os with | [d] => (Operation.bswap <$> rg d).toList | _ => []
  | .tzcnt .. => rmReg .tzcnt
  | .lzcnt .. => rmReg .lzcnt
  | .bsf .. => rmReg .bsf
  | .bsr .. => rmReg .bsr
  | .popcnt .. => rmReg .popcnt
  | .bt .. => alu .bt
  | .bts .. => alu .bts
  | .btr .. => alu .btr
  | .btc .. => alu .btc
  | .xchg .. => xr .xchg
  | .xadd .. => xr .xadd
  | .cmpxchg .. => xr .cmpxchg
  | .cmpxchg16b _ => addr .cmpxchg16b
  | .rorx .. => match os with
    | [i, x, d] => (do pure (Operation.rorx (← rg d) (← rm x) (← toImm i))).toList | _ => []
  | .shlx .. => bmi .shlx
  | .shrx .. => bmi .shrx
  | .sarx .. => bmi .sarx
  | .cld => [.cld]
  | .std => [.std]
  | .jcc cc _ => label (.jcc cc)
  | .jrcxz _ => label .jrcxz
  | .jmp _ nt => branch true (.jmp · nt)
  | .call _ nt => branch false (.call · nt)
  | .ret => [.ret]
  | .ud2 => [.ud2]
  | .hlt => [.hlt]
  | .endbr64 => [.endbr64]
  | .nop n => match os with
    -- The printer writes the lengths without a single-instruction form as `nop N`.
    | [.mem { seg := none, disp := some (.int64 k), parens := false, .. }] => [.nop k.toInt.toNat]
    | _ => [.nop n]
  | .nopalign .. => []
  | .prefetch h _ => addr (.prefetch h)
  | .mfence => [.mfence]

/-- `rebuildOp` for the vector operations. -/
def rebuildAvx {w : AvxWidth} (aw : Width) (os : List Opnd) (op : AvxOperation w) :
    List (AvxOperation w) :=
  let arm := toAvxRm w aw
  let two (f : AvxRegOrMem w → AvxRegOrMem w → AvxOperation w) : List (AvxOperation w) :=
    match os with
    | [x, d] => (do pure (f (← arm d) (← arm x))).toList | _ => []
  let imm2 (f : AvxRegOrMem w → AvxRegOrMem w → ConstExpr → AvxOperation w) :
      List (AvxOperation w) := match os with
    | [i, x, d] => (do pure (f (← arm d) (← arm x) (← toImm i))).toList | _ => []
  let three (f : AvxRegOrMem w → AvxRegOrMem w → AvxRegOrMem w → AvxOperation w) :
      List (AvxOperation w) := match os with
    | [b, a, d] => (do pure (f (← arm d) (← arm a) (← arm b))).toList | _ => []
  let two128 (f : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation w) :
      List (AvxOperation w) := match os with
    | [x, d] => (do pure (f (← toAvxRm .W128 aw d) (← toAvxRm .W128 aw x))).toList | _ => []
  let scalar (f : AvxReg .W128 → AvxRegOrMem .W128 → AvxOperation w) : List (AvxOperation w) :=
    match os with
    | [x, d] => (do pure (f (← toAvx .W128 d) (← toAvxRm .W128 aw x))).toList | _ => []
  let fma (f : AvxReg .W128 → AvxReg .W128 → AvxRegOrMem .W128 → AvxOperation w) :
      List (AvxOperation w) := match os with
    | [x, a, d] => (do pure (f (← toAvx .W128 d) (← toAvx .W128 a) (← toAvxRm .W128 aw x))).toList
    | _ => []
  let movIn (f : (n : Width) → AvxReg w → RegOrMem n → AvxOperation w) (n : Width) :
      List (AvxOperation w) := match os with
    | [x, d] => (do pure (f n (← toAvx w d) (← toRm n aw x))).toList | _ => []
  let movOut (f : (n : Width) → RegOrMem n → AvxReg w → AvxOperation w) (n : Width) :
      List (AvxOperation w) := match os with
    | [x, d] => (do pure (f n (← toRm n aw d) (← toAvx w x))).toList | _ => []
  let movq (f : AvxReg w → AvxReg w → AvxOperation w) : List (AvxOperation w) := match os with
    | [x, d] => (do pure (f (← toAvx w d) (← toAvx w x))).toList | _ => []
  let cvtIn (f : (n : Width) → AvxReg .W128 → RegOrMem n → AvxOperation w) (n : Width) :
      List (AvxOperation w) := match os with
    | [x, d] => (do pure (f n (← toAvx .W128 d) (← toRm n aw x))).toList | _ => []
  let cvtOut (f : (n : Width) → Reg n → AvxRegOrMem .W128 → AvxOperation w) (n : Width) :
      List (AvxOperation w) := match os with
    | [x, d] => (do pure (f n (← toReg n d) (← toAvxRm .W128 aw x))).toList | _ => []
  match op with
  | .movups .. => two .movups
  | .vmovups .. => two .vmovups
  | .movaps .. => two .movaps
  | .vmovaps .. => two .vmovaps
  | .movapd .. => two .movapd
  | .vmovdqa .. => two .vmovdqa
  | .subps .. => two .subps
  | .addps .. => two .addps
  | .andps .. => two .andps
  | .andpd .. => two .andpd
  | .andnps .. => two .andnps
  | .andnpd .. => two .andnpd
  | .orps .. => two .orps
  | .orpd .. => two .orpd
  | .xorps .. => two .xorps
  | .xorpd .. => two .xorpd
  | .movdqu .. => two .movdqu
  | .movdqa .. => two .movdqa
  | .paddd .. => two .paddd
  | .pand .. => two .pand
  | .pandn .. => two .pandn
  | .por .. => two .por
  | .pxor .. => two .pxor
  | .pshufb .. => two .pshufb
  | .pshufd .. => imm2 .pshufd
  | .palignr .. => imm2 .palignr
  | .pblendw .. => imm2 .pblendw
  | .movIn n .. => movIn .movIn n
  | .movOut n .. => movOut .movOut n
  | .movq .. => movq .movq
  | .movss .. => two128 .movss
  | .movsd .. => two128 .movsd
  | .addss .. => scalar .addss
  | .addsd .. => scalar .addsd
  | .subss .. => scalar .subss
  | .subsd .. => scalar .subsd
  | .mulss .. => scalar .mulss
  | .mulsd .. => scalar .mulsd
  | .divss .. => scalar .divss
  | .divsd .. => scalar .divsd
  | .sqrtss .. => scalar .sqrtss
  | .sqrtsd .. => scalar .sqrtsd
  | .minss .. => scalar .minss
  | .minsd .. => scalar .minsd
  | .maxss .. => scalar .maxss
  | .maxsd .. => scalar .maxsd
  | .cvtss2sd .. => scalar .cvtss2sd
  | .cvtsd2ss .. => scalar .cvtsd2ss
  | .ucomiss .. => scalar .ucomiss
  | .ucomisd .. => scalar .ucomisd
  | .comiss .. => scalar .comiss
  | .comisd .. => scalar .comisd
  | .cvtsi2ss n .. => cvtIn .cvtsi2ss n
  | .cvtsi2sd n .. => cvtIn .cvtsi2sd n
  | .cvttss2si n .. => cvtOut .cvttss2si n
  | .cvttsd2si n .. => cvtOut .cvttsd2si n
  | .vmovdqu .. => two .vmovdqu
  | .vmovIn n .. => movIn .vmovIn n
  | .vmovOut n .. => movOut .vmovOut n
  | .vmovq .. => movq .vmovq
  | .vzeroupper => [.vzeroupper]
  | .vfmadd132ss .. => fma .vfmadd132ss
  | .vfmadd132sd .. => fma .vfmadd132sd
  | .vfmadd213ss .. => fma .vfmadd213ss
  | .vfmadd213sd .. => fma .vfmadd213sd
  | .vfmadd231ss .. => fma .vfmadd231ss
  | .vfmadd231sd .. => fma .vfmadd231sd
  | .vfmsub132ss .. => fma .vfmsub132ss
  | .vfmsub132sd .. => fma .vfmsub132sd
  | .vfmsub213ss .. => fma .vfmsub213ss
  | .vfmsub213sd .. => fma .vfmsub213sd
  | .vfmsub231ss .. => fma .vfmsub231ss
  | .vfmsub231sd .. => fma .vfmsub231sd
  | .vfnmadd132ss .. => fma .vfnmadd132ss
  | .vfnmadd132sd .. => fma .vfnmadd132sd
  | .vfnmadd213ss .. => fma .vfnmadd213ss
  | .vfnmadd213sd .. => fma .vfnmadd213sd
  | .vfnmadd231ss .. => fma .vfnmadd231ss
  | .vfnmadd231sd .. => fma .vfnmadd231sd
  | .vfnmsub132ss .. => fma .vfnmsub132ss
  | .vfnmsub132sd .. => fma .vfnmsub132sd
  | .vfnmsub213ss .. => fma .vfnmsub213ss
  | .vfnmsub213sd .. => fma .vfnmsub213sd
  | .vfnmsub231ss .. => fma .vfnmsub231ss
  | .vfnmsub231sd .. => fma .vfnmsub231sd
  | .sha256rnds2 .. => match os with
    | [_, x, d] => (do pure (AvxOperation.sha256rnds2 (← toAvxRm .W128 aw d)
        (← toAvxRm .W128 aw x))).toList
    | _ => []
  | .sha256msg1 .. => two128 .sha256msg1
  | .sha256msg2 .. => two128 .sha256msg2
  | .vmovdqu32 .. => two .vmovdqu32
  | .vmovdqa32 .. => two .vmovdqa32
  | .vpaddd .. => three .vpaddd
  | .vprord .. => imm2 .vprord
  | .vpsrld .. => imm2 .vpsrld
  | .vpternlogd .. => match os with
    | [i, c, b, d] => (do pure (AvxOperation.vpternlogd (← arm d) (← arm b) (← arm c)
        (← toImm i))).toList
    | _ => []
  | .vpshufb .. => three .vpshufb
  | .vshufps .. => match os with
    | [i, b, a, d] => (do pure (AvxOperation.vshufps (← arm d) (← arm a) (← arm b)
        (← toImm i))).toList
    | _ => []
  | .vpermi2q .. => three .vpermi2q
  | .vpermi2d .. => three .vpermi2d
  | .vinserti64x4 .. => match os with
    | [i, b, a, d] => (do pure (AvxOperation.vinserti64x4 (← arm d) (← arm a)
        (← toAvxRm .W256 aw b) (← toImm i))).toList
    | _ => []

/-- A sample instruction with the operands `os`, at address size `aw`, with `lock`. -/
def rebuild (aw : Width) (lock : Bool) (os : List Opnd) : Instr → List Instr
  | .regular _ w op _ => (rebuildOp aw os op).map (.regular aw w · lock)
  | .avx _ w op => if lock then [] else (rebuildAvx aw os op).map (.avx aw w ·)

/-! ## The samples and the mnemonic table -/

def sampleAddr : AddrExpr := { base := some (.reg .rax), idx := none }

/-- Every operation at width `w`, with the variants that change its mnemonic. -/
def sampleOps (w : Width) : List (Operation w) :=
  let r : Reg w := .low .rax w
  let x : RegOrMem w := .reg r
  let o : Operand w := .regOrMem x
  let a := sampleAddr
  [.mov x o, .push o, .pop x, .leave, .cbw, .cwd, .movs false, .movs true, .stos false,
   .stos true, .lea r a, .add x o, .adc x o, .adcx r x, .adox r x, .inc x, .dec x, .neg x,
   .sub x o, .sbb x o, .cmp x o, .mul x, .mulx r r x, .imul1 x, .imul none x o,
   .imul (some x) x o, .div x, .idiv x, .test x o, .and x o, .not x, .or x o, .xor x o,
   .shl x .cl, .shr x .cl, .sar x .cl, .shld x r .cl, .shrd x r .cl, .rol x .cl, .ror x .cl,
   .rcl x .cl, .rcr x .cl, .bswap r, .tzcnt r x, .lzcnt r x, .bsf r x, .bsr r x, .popcnt r x,
   .bt x o, .bts x o, .btr x o, .btc x o, .xchg x r, .xadd x r, .cmpxchg x r, .cmpxchg16b a,
   .rorx r x (.int64 0), .shlx r x r, .shrx r x r, .sarx r x r, .cld, .std, .jrcxz "l", .ret,
   .ud2, .hlt, .endbr64, .mfence] ++
  widths.flatMap (fun v =>
    [.movsx (w' := v) x (.reg (.low .rax v)), .movsx (w' := v) x (.mem a),
     .movzx (w' := v) x (.reg (.low .rax v)), .movzx (w' := v) x (.mem a)]) ++
  condCodes.flatMap (fun cc => [.setcc cc x, .cmovcc cc r x, .jcc cc "l"]) ++
  [false, true].flatMap (fun nt => [.jmp (.reg .rax) nt, .call (.reg .rax) nt]) ++
  (List.range 9).map (fun k => .nop (k + 1)) ++
  [PrefetchLevel.t0, .t1, .t2, .nta].map (.prefetch · a)

def avx0 : (w : AvxWidth) → AvxReg w
  | .W128 => .xmm .mm0
  | .W256 => .ymm .mm0
  | .W512 => .zmm .mm0

/-- Every vector operation at width `w`, with the variants that change its mnemonic. -/
def sampleAvxOps (w : AvxWidth) : List (AvxOperation w) :=
  let v := avx0 w
  let y : AvxRegOrMem w := .avx v
  let x0 : AvxReg .W128 := .xmm .mm0
  let y0 : AvxRegOrMem .W128 := .avx x0
  let i : ConstExpr := .int64 0
  [.movups y y, .vmovups y y, .movaps y y, .vmovaps y y, .movapd y y, .vmovdqa y y, .subps y y,
   .addps y y, .andps y y, .andpd y y, .andnps y y, .andnpd y y, .orps y y, .orpd y y,
   .xorps y y, .xorpd y y, .movdqu y y, .movdqa y y, .paddd y y, .pand y y, .pandn y y,
   .por y y, .pxor y y, .pshufb y y, .pshufd y y i, .palignr y y i, .pblendw y y i, .movq v v,
   .movss y0 y0, .movsd y0 y0, .addss x0 y0, .addsd x0 y0, .subss x0 y0, .subsd x0 y0,
   .mulss x0 y0, .mulsd x0 y0, .divss x0 y0, .divsd x0 y0, .sqrtss x0 y0, .sqrtsd x0 y0,
   .minss x0 y0, .minsd x0 y0, .maxss x0 y0, .maxsd x0 y0, .cvtss2sd x0 y0, .cvtsd2ss x0 y0,
   .ucomiss x0 y0, .ucomisd x0 y0, .comiss x0 y0, .comisd x0 y0, .vmovdqu y y, .vmovq v v,
   .vzeroupper, .vfmadd132ss x0 x0 y0, .vfmadd132sd x0 x0 y0, .vfmadd213ss x0 x0 y0,
   .vfmadd213sd x0 x0 y0, .vfmadd231ss x0 x0 y0, .vfmadd231sd x0 x0 y0, .vfmsub132ss x0 x0 y0,
   .vfmsub132sd x0 x0 y0, .vfmsub213ss x0 x0 y0, .vfmsub213sd x0 x0 y0, .vfmsub231ss x0 x0 y0,
   .vfmsub231sd x0 x0 y0, .vfnmadd132ss x0 x0 y0, .vfnmadd132sd x0 x0 y0,
   .vfnmadd213ss x0 x0 y0, .vfnmadd213sd x0 x0 y0, .vfnmadd231ss x0 x0 y0,
   .vfnmadd231sd x0 x0 y0, .vfnmsub132ss x0 x0 y0, .vfnmsub132sd x0 x0 y0,
   .vfnmsub213ss x0 x0 y0, .vfnmsub213sd x0 x0 y0, .vfnmsub231ss x0 x0 y0,
   .vfnmsub231sd x0 x0 y0, .sha256rnds2 y0 y0, .sha256msg1 y0 y0, .sha256msg2 y0 y0,
   .vmovdqu32 y y, .vmovdqa32 y y, .vpaddd y y y, .vprord y y i, .vpsrld y y i,
   .vpternlogd y y y i, .vpshufb y y y, .vshufps y y y i, .vpermi2q y y y, .vpermi2d y y y,
   .vinserti64x4 y y (.avx (.ymm .mm0)) i] ++
  widths.flatMap fun n =>
    let g : RegOrMem n := .reg (.low .rax n)
    [.movIn n v g, .movOut n g v, .vmovIn n v g, .vmovOut n g v, .cvtsi2ss n x0 g,
     .cvtsi2ss n x0 (.mem sampleAddr), .cvtsi2sd n x0 g, .cvtsi2sd n x0 (.mem sampleAddr),
     .cvttss2si n (.low .rax n) y0, .cvttsd2si n (.low .rax n) y0]

/-- The samples, in the order `parseInstr` tries them. `setcc` comes first at `W8`, its only
encodable width, which a memory operand does not show. -/
def samples : List Instr :=
  condCodes.map (fun cc => .regular .W64 .W8 (.setcc cc (.reg (.low .rax .W8))) false) ++
  widths.flatMap (fun w => (sampleOps w).map (.regular .W64 w · false)) ++
  avxWidths.flatMap (fun w => (sampleAvxOps w).map (.avx .W64 w ·))

/-- The prefix words GNU `as` knows for x86 (GNU `as` manual, i386 "Instruction Prefixes"). -/
def gasPrefixes : List String :=
  ["lock", "rep", "repe", "repz", "repne", "repnz", "notrack", "data16", "data32", "addr16",
   "addr32", "rex", "rex64", "cs", "ds", "es", "fs", "gs", "ss", "xacquire", "xrelease", "bnd"]

def isPrefixWord (w : String) : Bool := gasPrefixes.contains w || w.startsWith "rex."

/-- A statement split into its head and operands: the prefixes (pseudo-prefixes written
`{name}`), the mnemonic, and the operands' tokens. -/
structure Split where
  prefixes : List (String × Nat)
  mnemonic : String
  mnemonicAt : Nat
  ops : List TokList
  deriving Inhabited

/-- Split the tokens of a statement. Mnemonics and prefixes are lowercased. -/
def split (ts : TokList) (endAt : Nat) : Except ParseError Split :=
  let rec go : TokList → List (String × Nat) → Except ParseError Split
    | [], _ => .error ⟨endAt, .syntax "no mnemonic"⟩
    | (.pseudo p, i) :: rest, pfx => go rest (pfx ++ [("{" ++ p ++ "}", i)])
    | (.word w, i) :: rest, pfx =>
      let l := w.toLower
      if isPrefixWord l && !rest.isEmpty then go rest (pfx ++ [(l, i)])
      else
        -- GNU `as` needs a space between the mnemonic and its operands (`movl%eax` is refused).
        match rest with
        | (_, j) :: _ =>
          if j ≤ i + w.length then .error ⟨j, .syntax "expected a space after the mnemonic"⟩
          else .ok { prefixes := pfx, mnemonic := l, mnemonicAt := i, ops := splitCommas rest }
        | [] => .ok { prefixes := pfx, mnemonic := l, mnemonicAt := i, ops := [] }
    | (_, i) :: _, _ => .error ⟨i, .syntax "expected a mnemonic"⟩
  go ts []

/-- What a candidate must print as: the head and the operands' tokens, normalised. -/
structure Shape where
  prefixes : List String
  mnemonic : String
  ops : List (List Tok)
  deriving DecidableEq, Repr, Inhabited

/-- A unary `-` before `0` (after nothing, `$`, `*`, `:`, `(`, `+` or `-`) is dropped: the
printer writes zero unsigned. -/
def dropNegZero : Option Tok → List Tok → List Tok
  | prev, .punct '-' :: .num 0 :: rest =>
    if prev.all (fun p => [Tok.punct '$', .punct '*', .punct ':', .punct '(', .punct '+',
        .punct '-'].contains p) then .num 0 :: dropNegZero (some (.num 0)) rest
    else .punct '-' :: dropNegZero (some (.punct '-')) (.num 0 :: rest)
  | _, t :: rest => t :: dropNegZero (some t) rest
  | _, [] => []

/-- A quoted name that also lexes as a word, other than `.`, is that word: `as` reads `".foo"`
and `.foo` as the same symbol, and the printer quotes names that are not plain
(`Names.quote`). -/
def unquote : Tok → Tok
  | .quoted s =>
    match s.toList with
    | c :: cs => if isWordStart c && cs.all isWordChar && s != "." then .word s else .quoted s
    | [] => .quoted s
  | t => t

/-- The normalisations applied to both sides: a quoted name that lexes as a word is the word
(`unquote`), a signed zero reads as `0`, a `0` displacement before `(` is dropped, and an index
without a scale gets scale `1`. -/
def normOperand (ts : List Tok) : List Tok :=
  let ts := dropNegZero none (ts.map unquote)
  let dropZero : List Tok → List Tok
    | .num 0 :: .punct '(' :: rest => .punct '(' :: rest
    | .punct '*' :: .num 0 :: .punct '(' :: rest => .punct '*' :: .punct '(' :: rest
    | .reg s :: .punct ':' :: .num 0 :: .punct '(' :: rest =>
      .reg s :: .punct ':' :: .punct '(' :: rest
    | .punct '*' :: .reg s :: .punct ':' :: .num 0 :: .punct '(' :: rest =>
      .punct '*' :: .reg s :: .punct ':' :: .punct '(' :: rest
    | ts => ts
  let ts := dropZero ts
  match ts.reverse with
  | .punct ')' :: .reg _ :: .punct ',' :: .reg _ :: .punct '(' :: _
  | .punct ')' :: .reg _ :: .punct ',' :: .punct '(' :: _ =>
    ts.dropLast ++ [.punct ',', .num 1, .punct ')']
  | _ => ts

/-- The order the printer writes prefixes in. Prefixes of one statement are compared in this
order, as GNU `as` emits them in its own order whatever the order written (black-box checked:
`rep addr32 movsb` and `addr32 rep movsb` both assemble to `67 f3 a4`). -/
def prefixOrder : List String :=
  ["lock", "addr32", "rep", "notrack", "data16", "{disp8}", "{disp32}"]

def prefixRank (p : String) : Nat := prefixOrder.idxOf p

def Split.shape (s : Split) : Shape :=
  { prefixes := (s.prefixes.map (·.1)).mergeSort (prefixRank · ≤ prefixRank ·),
    mnemonic := s.mnemonic,
    ops := s.ops.map fun o => normOperand (o.map (·.1)) }

/-- The shape of a printed instruction. -/
def shapeOf (text : String) : Option Shape :=
  match lex text with
  | .error _ => none
  | .ok ts => match split ts.toList text.length with
    | .ok s => some s.shape
    | .error _ => none

/-- The instruction's printing (`x86_64.printInstr`). -/
def print (i : Instr) : String := x86_64.printInstr i

/-- The mnemonic table: each sample under the mnemonic it prints, at every address size and
with and without `lock`, in `samples` order; and every prefix the printer writes. -/
def tableAndPrefixes : Std.HashMap String (Array Instr) × List String :=
  samples.foldl (fun (m, pfx) s =>
    let variants : List Instr := match s with
      | .regular _ w op _ => [Width.W64, .W32, .W16].flatMap fun aw =>
          [.regular aw w op false, .regular aw w op true]
      | .avx _ w op => [Width.W64, .W32, .W16].map fun aw => .avx aw w op
    variants.foldl (fun (m, pfx) v =>
      match shapeOf (print v) with
      | some sh =>
        let arr := m.getD sh.mnemonic #[]
        let m := if arr.contains s then m else m.insert sh.mnemonic (arr.push s)
        (m, sh.prefixes.foldl (fun acc p => if acc.contains p then acc else acc ++ [p]) pfx)
      | none => (m, pfx)) (m, pfx)) ({}, [])

def table : Std.HashMap String (Array Instr) := tableAndPrefixes.1

/-- The prefixes and pseudo-prefixes the printer writes. -/
def printedPrefixes : List String := tableAndPrefixes.2

/-! ## Relaxations -/

def suffixOf : Width → String
  | .W8 => "b" | .W16 => "w" | .W32 => "l" | .W64 => "q"

def widthOfSuffix : Char → Option Width
  | 'b' => some .W8 | 'w' => some .W16 | 'l' => some .W32 | 'q' => some .W64 | _ => none

/-- The operations whose width index the printer does not show. -/
def widthFree {w : Width} : Operation w → Bool
  | .cld | .std | .jcc .. | .jrcxz _ | .jmp .. | .call .. | .ret | .ud2 | .hlt | .endbr64
  | .nop _ | .nopalign .. | .prefetch .. | .mfence | .cmpxchg16b _ => true
  | _ => false

/-- The mnemonics the printer writes without a size suffix that GNU `as` 2.46 also accepts with
one (black-box checked, every width and operand form): `lea`, the ADX, BMI and bit-scan
operations, `cmovcc`, `setcc`, `shld`/`shrd`, `bswap`, the `cvt` conversions, `call`, `jmp`,
`ret` and `leave`. Not `movsx`/`movzx` (their suffix names the source), `cmpxchg16b`, `movd`,
`movq` or the width-free operations. -/
def suffixable (m : String) : Bool :=
  ["lea", "adcx", "adox", "bsf", "bsr", "tzcnt", "lzcnt", "popcnt", "shld", "shrd", "bswap",
   "mulx", "rorx", "shlx", "shrx", "sarx", "cvtsi2ss", "cvtsi2sd", "cvttss2si", "cvttsd2si",
   "call", "jmp", "ret", "leave"].contains m || m.startsWith "cmov" || m.startsWith "set"

/-- Whether a suffix `s` on a `suffixable` mnemonic is one GNU `as` accepts for the instruction:
the operation's width, and for `call`, `ret`, `leave` and an indirect `jmp` only `q` (`as`
refuses `jmpq foo`, and gives `callw`/`retw` other bytes). -/
def suffixOk (s : Width) : Instr → Bool
  | .regular _ w op _ =>
    match op with
    | .call .. | .ret | .leave => s == .W64 && w == .W64
    | .jmp (.rel _) _ => false
    | .jmp .. => s == .W64 && w == .W64
    | _ => !widthFree op && w == s
  | .avx _ _ op => match op with
    | .cvtsi2ss n .. | .cvtsi2sd n .. | .cvttss2si n .. | .cvttsd2si n .. => n == s
    | _ => false

/-- The condition-code aliases GNU `as` accepts (Intel SDM, Jcc, SETcc and CMOVcc), to the
spellings the printer writes. -/
def ccAlias : String → Option String
  | "z" => some "e" | "nz" => some "ne" | "c" => some "b" | "nae" => some "b"
  | "nc" => some "ae" | "nb" => some "ae" | "na" => some "be" | "nbe" => some "a"
  | "pe" => some "p" | "po" => some "np" | "nge" => some "l" | "nl" => some "ge"
  | "ng" => some "le" | "nle" => some "g"
  | _ => none

/-- `movzbl`-style names of `movzx`/`movsx` with a register source: the extension, the source
width and the destination width. -/
def extName (m : String) : Option (Bool × Width × Width) :=
  if m.length == 6 && (m.startsWith "movz" || m.startsWith "movs") then
    match (m.toList[4]?.bind widthOfSuffix), (m.toList[5]?.bind widthOfSuffix) with
    | some a, some b => if a.bits < b.bits then some (m.startsWith "movz", a, b) else none
    | _, _ => none
  else none

/-- The aliases of a mnemonic, each with the check its result must pass. -/
def aliases (m : String) : List (String × (Instr → Bool)) :=
  let any : Instr → Bool := fun _ => true
  let cc := ["j", "set", "cmov"].filterMap fun p =>
    if m.startsWith p then (ccAlias (m.drop p.length).copy).map (p ++ ·) else none
  let intel := match m with
    | "cqo" => ["cqto"] | "cdq" => ["cltd"] | "cwd" => ["cwtd"] | "cdqe" => ["cltq"]
    | "cwde" => ["cwtl"] | "cbw" => ["cbtw"] | _ => []
  let sal := if m.startsWith "sal" then ["shl" ++ (m.drop 3).copy] else []
  let ext := match extName m with
    | some (z, a, b) =>
      [(if z then "movzx" else "movsx", fun i => match i with
        | .regular _ w (.movzx (w' := w') _ (.reg _)) _ => z && w' == a && w == b
        | .regular _ w (.movsx (w' := w') _ (.reg _)) _ => !z && w' == a && w == b
        | _ => false)]
    | none => []
  (cc ++ intel ++ sal).map (·, any) ++ ext

/-- The statement's mnemonic rewrites after itself (see the module documentation): its
aliases, then without a size suffix (and that name's aliases), each with its check. -/
def rewrites (m : String) : List (String × (Instr → Bool)) :=
  let stripped := match m.toList.getLast? >>= widthOfSuffix with
    | some s =>
      let m' := (m.dropEnd 1).copy
      ((m', suffixOk s) :: (aliases m').map fun (a, c) => (a, fun i => c i && suffixOk s i))
        |>.filter (suffixable ·.1)
    | none => []
  aliases m ++ stripped

/-- The operand rewrites, as `(shape, operands)` lists: `xchg` with its operands swapped, and a
shift or rotate with the count `$1`. -/
def operandRewrites (m : String) (shape : List (List Tok)) (os : List Opnd) :
    List (List (List Tok) × List Opnd) :=
  let stem := if (m.toList.getLast? >>= widthOfSuffix).isSome then (m.dropEnd 1).copy else m
  let swap := match shape, os with
    | [a, b], [x, y] => if m.startsWith "xchg" then [([b, a], [y, x])] else []
    | _, _ => []
  let shifts := ["shl", "sal", "shr", "sar", "rol", "ror", "rcl", "rcr"]
  let count := match shape, os with
    | [a], [x] =>
      if shifts.contains m || shifts.contains stem then
        [([[.punct '$', .num 1], a], [.imm (.int64 1), x])]
      else []
    | _, _ => []
  swap ++ count

/-! ## The parser -/

/-- The address sizes to try: that of the memory operand's registers, or all three when it
names none. -/
def addressSizes (os : List Opnd) (at_ : Nat) : Except ParseError (List Width) := do
  let rec names : Opnd → List String
    | .mem m => m.base.toList ++ m.index.toList
    | .ind o => names o
    | _ => []
  let ws ← (os.flatMap names).mapM fun n =>
    if n == "rip" then pure Width.W64 else if n == "eip" then pure .W32
    else if (reg64Named .W64 n).isSome then pure .W64
    else if (reg64Named .W32 n).isSome then pure .W32
    else throw ⟨at_, .syntax s!"`%{n}` cannot address memory"⟩
  match ws with
  | [] => return [.W64, .W32, .W16]
  | w :: rest =>
    if rest.all (· == w) then return [w]
    else throw ⟨at_, .syntax "memory operands mix 32- and 64-bit registers"⟩

/-- The first candidate under mnemonic `mn` that prints as `target` and passes `ok`. -/
def attempt (mn : String) (target : Shape) (aws : List Width) (lock : Bool) (os : List Opnd)
    (ok : Instr → Bool) : Option Instr :=
  let target := { target with mnemonic := mn }
  (table.getD mn #[]).toList.findSome? fun s =>
    aws.findSome? fun aw =>
      (rebuild aw lock os s).find? fun i => ok i && shapeOf (print i) == some target

/-- Whether `m` (lowercase) is a mnemonic of the table, directly or through an alias or a size
suffix (see `rewrites` and `parseInstr`). -/
def knownMnemonic (m : String) : Bool :=
  ((m, fun _ => true) :: rewrites m).any (table.contains ·.1) ||
    (m :: (aliases m).map (·.1)).any fun st => widths.any fun s => table.contains (st ++ suffixOf s)

/-- The head of a statement, read before the lexer: its prefix words and pseudo-prefixes
(`{name}` without spaces), lowercased with their offsets, the mnemonic and its offset, and
whether anything follows it. `none` when the statement does not start that way (an empty
statement, a mnemonic not followed by a space or the end, a character that cannot start a
word), for the lexer and `split` to report. -/
structure Head where
  prefixes : List (String × Nat)
  mnemonic : String
  mnemonicAt : Nat
  operands : Bool
  deriving Inhabited

def head? (text : String) : Option Head :=
  let cs := text.toList.toArray
  let isSpace (c : Char) := c == ' ' || c == '\t'
  let skip (i : Nat) : Nat := Id.run do
    let mut j := i
    while h : j < cs.size do
      if isSpace cs[j] then j := j + 1 else break
    return j
  -- The token at `i` (no spaces), and the offset after it.
  let token (i : Nat) : String × Nat := Id.run do
    let mut j := i
    while h : j < cs.size do
      if isSpace cs[j] then break else j := j + 1
    return (String.ofList (cs.extract i j).toList, j)
  let rec go (fuel i : Nat) (pfx : List (String × Nat)) : Option Head :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      let i := skip i
      let (t, j) := token i
      let more := skip j < cs.size
      if t.startsWith "{" && t.endsWith "}" && more then go fuel j (pfx ++ [(t.toLower, i)])
      else match t.toList with
        | c :: rest =>
          if isWordStart c && rest.all isWordChar then
            let l := t.toLower
            if isPrefixWord l && more then go fuel j (pfx ++ [(l, i)])
            else some { prefixes := pfx, mnemonic := l, mnemonicAt := i, operands := more }
          else none
        | [] => none
  go (cs.size + 1) 0 []

/-- The mnemonic of a statement and its offset, when `head?` reads one that is unknown
(`knownMnemonic`) and the statement's prefixes are all ones the printer writes (otherwise the
prefix is what `parseInstr` reports). `extra` are further mnemonics to count as known. -/
def unknownHead? (text : String) (extra : String → Bool := fun _ => false) :
    Option (String × Nat) := do
  let h ← head? text
  if h.prefixes.all (printedPrefixes.contains ·.1) && !h.mnemonic.startsWith "movabs" &&
      !h.mnemonic.contains '.' && !isPrefixWord h.mnemonic && !extra h.mnemonic &&
      !knownMnemonic h.mnemonic then
    some (h.mnemonic, h.mnemonicAt)
  else none

/-- Parse one instruction statement (see the module documentation). -/
def parseInstr (text : String) : Except ParseError Instr := do
  -- An unknown mnemonic is refused before anything else of the statement is read (its
  -- operands may not even lex: `frob %`), unless a prefix is refused first.
  if let some (m, k) := unknownHead? text then throw ⟨k, .unknownMnemonic m⟩
  let ts ← lex text
  let sp ← split ts.toList text.length
  let m := sp.mnemonic
  for (p, i) in sp.prefixes do
    unless printedPrefixes.contains p do
      if p.startsWith "{" then throw ⟨i, .pseudoPrefix (p.drop 1 |>.dropEnd 1).copy⟩
      else throw ⟨i, .unsupportedPrefix p⟩
  if m.startsWith "movabs" then throw ⟨sp.mnemonicAt, .movabs m⟩
  if m.contains '.' then throw ⟨sp.mnemonicAt, .mnemonicSuffix m⟩
  let any : Instr → Bool := fun _ => true
  let names := (m, any) :: rewrites m
  let stems := m :: (aliases m).map (·.1)
  unless knownMnemonic m do throw ⟨sp.mnemonicAt, .unknownMnemonic m⟩
  let os ← sp.ops.mapM fun o => do
    if o.isEmpty then throw ⟨sp.mnemonicAt, .syntax "empty operand"⟩
    operand text.length o
  let aws ← addressSizes os sp.mnemonicAt
  let lock := sp.prefixes.any (·.1 == "lock")
  -- A redundant `addr32` (the memory operand's registers are 32-bit) assembles to the same
  -- bytes as none (black-box checked: `addr32 movl (%eax), %ecx` is `67 8b 08`).
  let shape := if aws == [.W32] then
      { sp.shape with prefixes := sp.shape.prefixes.erase "addr32" }
    else sp.shape
  let opVariants := (shape.ops, os) :: operandRewrites m shape.ops os
  -- The statement as written, its aliases and suffix-less names, then the operand rewrites.
  let found := opVariants.findSome? fun (sh, os) =>
    names.findSome? fun (mn, ok) => attempt mn { shape with ops := sh } aws lock os ok
  if let some i := found then return i
  -- A missing size suffix: exactly one width must fit.
  let added := (opVariants.flatMap fun (sh, os) => stems.flatMap fun st => widths.filterMap
    fun s => attempt (st ++ suffixOf s) { shape with ops := sh } aws lock os fun i =>
      -- Not for vector instructions (`as` refuses `mov %rax, %xmm1`).
      match i with | .regular _ _ op _ => !widthFree op | .avx .. => false).eraseDups
  match added with
  | [i] => return i
  | [] => throw ⟨sp.mnemonicAt, .noForm m⟩
  | is => throw ⟨sp.mnemonicAt, .ambiguous m (is.map print)⟩

end X86Asm.Att
