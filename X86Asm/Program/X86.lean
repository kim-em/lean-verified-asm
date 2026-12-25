/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Kraken
public import VerifiedAsm.Program.Print
public import VerifiedAsm.Program.Rules

/-!
# The x86-64 architecture

`x86_64 : Arch` over Kraken's AST. Instructions are printed by Kraken's AT&T printer
(`Kraken.X64.ATT.instr`), with their names quoted first (`printInstr`); data words are printed
here.

**What the instruction printer renders faithfully.** Kraken's printer writes constant
expressions without parentheses and labels without quotes (Kraken gaps 1 and 2 in
`docs/KRAKEN.md`), and prints some instructions in spellings `as` rejects or reads differently.
`instrIssues` therefore reports every instruction outside these shapes, which the printer
renders exactly (each item names its Kraken gap, if any):

* an immediate or non-`%rip` displacement is a plain integer, a label `l`, a modified symbol
  `l@m` (Kraken's `ConstExpr.sym`), `a + i`, `a - i` with `i ≥ 0` (for an atom `a` of the last
  two kinds), or `l₁ - l₂` (`operandShape`, gap 2; the checker also requires `l₁` and `l₂` in
  one section); an addend `i` is not `Int64.minValue` (a plain `Int64.minValue` is fine: Kraken
  prints it as `-9223372036854775808`, which `as` reads as `-2^63`, e.g. in
  `movq $-9223372036854775808, %rax`, which it assembles as `movabs`);
* a branch target (`jmp`/`call` with `.rel`) is `t - after_current_instruction` with `t` an atom
  plus an optional addend, printed as `t`, or an integer `k` with `-2³¹ ≤ k < 2³¹`, printed
  relative to `.` (`unanchoredBranch`, gap 3: other targets, e.g. `.rel (.label l)`, print as
  text `as` rejects or misreads);
* a `(%rip)` displacement is either a plain integer, or `t - after_current_instruction` with `t`
  an atom plus an optional addend (`unanchoredRipDisp`, gap 3), printed as `t(%rip)`;
* PC-relative modifiers (`@GOTPCREL`, `@PLT`, `@gottpoff`, `@tlsgd`, `@tlsld`) appear only in
  branch targets and `(%rip)` displacements, and the others (`@tpoff`, `@dtpoff`) only outside
  them (`misplacedModifier`, gap 5); in direct branch targets only `@PLT` (`as` rejects
  `jmp x@GOTPCREL`, and puts GOT and TLS relocations on a branch displacement);
* the address size is 32 or 64 bits, and direct `jmp`/`call`/`jcc` have a 64-bit address size
  (`addressSize`: 16-bit addressing does not exist in 64-bit mode, and `as` skips `addr32` on
  a direct branch with a warning); `jecxz` is the 32-bit `jrcxz`; gap 6, the lost 32-bit
  address size, is fixed;
* `leave` has a 16- or 64-bit operand size (`leaveWidth`; gap 7, `leavew`, is fixed, and the
  other widths print as spellings `as` rejects), and `cbw`/`cwd` are not 8-bit
  (`signExtendWidth`, printed as the rejected `cbwb`/`cwdb`);
* `@tpoff`/`@dtpoff` only in signed 32-bit fields: displacements at 64-bit address size (not
  of a `lea` into a 16- or 32-bit register) and immediates of 64-bit operations
  (`modifierField`);
* `@gottpoff` only in `movq`/`addq sym@gottpoff(%rip), %r64`, and `@tlsgd`/`@tlsld` only in
  `leaq sym@tlsgd(%rip), %rdi` (`modifierInstr`; the psABI forms, which the linker's TLS
  relaxations rewrite, and the only ones GNU `as` 2.46 accepts);
* no 32-bit address size on `nop N` (`addressSize`: `as` lengthens it by the prefix);
* no `lea` with a segment override (`leaSegment`; `lea` ignores it and `as` warns);
* `notrack` only on indirect branches (`notrackDirect`; `as` rejects it on direct ones), and
  not with a segment override (`notrackSegment`; `notrack` is the `%ds` prefix, and `as`
  rejects two segment prefixes);
* no `nopalign` pseudo-instruction (`nopAlign`, gap 8: printed as `.align`, whose fill need not
  be a no-op); use `Item.align`;
* `nop N` has `1 ≤ N ≤ 9` and no `lock` (`nopLength`; gap 4 is fixed: lengths 2–9 print as the
  SDM's recommended single instructions, and other lengths have none).

`InstrFormOk` states these rules as a proposition, per operand constant and its context
(`ConstFormOk`, `FieldOk`, `TlsFormsOk`) and per instruction (`SpecialFormOk`,
`AddressSizeOk`), and `instrIssues_eq_nil_iff` proves `instrIssues` exact for it.

Each remaining restriction is lifted when the corresponding Kraken printer gap is fixed.
Names are quoted here (`printInstr`, working around gap 1), so instructions may refer to any
valid name except those `as` misreads quoted (the generic checker's `backslashNameInInstr` and
`quotedNameUnderModifier`).
-/

@[expose] public section
open VerifiedAsm

namespace X86Asm.X86

open Names

/-! ## Constant expressions -/

/-- The value of a label-free constant without `.`, in `as`'s 64-bit arithmetic. -/
def constValue : ConstExpr → Option Int64
  | .int64 i => some i
  | .add a b => do return (← constValue a) + (← constValue b)
  | .sub a b => do return (← constValue a) - (← constValue b)
  | _ => none

/-- Every name in a constant: labels and modified symbols. -/
def constRefs : ConstExpr → List Kraken.Label
  | .label l | .sym _ l => [l]
  | .add a b | .sub a b => constRefs a ++ constRefs b
  | _ => []

/-- The modifiers in a constant, with their symbols. -/
def constMods : ConstExpr → List (SymModifier × Kraken.Label)
  | .sym m l => [(m, l)]
  | .add a b | .sub a b => constMods a ++ constMods b
  | _ => []

/-- A constant expression in a data word of `size` bytes. Names are quoted when needed,
`before_current_instruction` is `.` (the word's address) and `after_current_instruction` is
`(.+size)`. Right operands of `+`/`-` are parenthesised when compound, so the printed
expression has the AST's structure (`as` evaluates `+` and `-` left to right). -/
def const (size : Nat) (e : ConstExpr) (paren : Bool := false) : String :=
  match e with
  | .label l => quote l
  | .sym m l => s!"{quote l}@{m}"
  | .int64 i => Print.int64Lit i
  | .before_current_instruction => "."
  | .after_current_instruction => s!"(.+{size})"
  | .add a b => wrap s!"{const size a}+{const size b true}"
  | .sub a b => wrap s!"{const size a}-{const size b true}"
where
  wrap (s : String) : String := if paren then "(" ++ s ++ ")" else s

/-- The TLS modifiers, whose symbol must be thread-local. -/
def isTls : SymModifier → Bool
  | .got | .plt => false
  | _ => true

/-- `l + a` for a label `l` (`l`, `l + i`, `l - i`). -/
def labelAddend : ConstExpr → Option (Kraken.Label × Int)
  | .label l => some (l, 0)
  | .add (.label l) (.int64 i) => some (l, i.toInt)
  | .sub (.label l) (.int64 i) => some (l, -i.toInt)
  | _ => none

/-- `l@m + a` (`l@m`, `l@m + i`, `l@m - i`). -/
def modAddend : ConstExpr → Option (SymModifier × Kraken.Label × Int)
  | .sym m l => some (m, l, 0)
  | .add (.sym m l) (.int64 i) => some (m, l, i.toInt)
  | .sub (.sym m l) (.int64 i) => some (m, l, -i.toInt)
  | _ => none

/-- The shape of a data word (see `WordShape`):
* a label-free constant without `.`;
* `l + a` (absolute) and `l + a - .` (relative to the word);
* `l₁ - l₂`;
* `l@m + a` for `@tpoff`/`@dtpoff` in 4 or 8 bytes, and `l@m + a - .` for `@GOTPCREL`,
  `@gottpoff`, `@tlsgd` and `@tlsld` in 4 bytes (printed `l@m+a`: `as` makes these relative to
  the word itself). `@PLT` is not supported in data: for a local symbol, `as` 2.41 emits an
  absolute `R_X86_64_32` for `.long sym@PLT`. -/
def wordShape (n : Nat) (e : ConstExpr) : Option WordShape :=
  if !validWidth n then none else
  match constValue e with
  | some v => some (.constant v.toInt)
  | none =>
    match e with
    | .sub (.label a) (.label b) => some (.diff a b)
    | .sub x .before_current_instruction =>
      match labelAddend x, modAddend x with
      | some (l, a), _ => some (.pcRel l a)
      | none, some (m, l, a) =>
        if m.pcRelative && m != .plt && n == 4 then some (.modified (toString m) (isTls m) l a)
        else none
      | none, none => none
    | _ =>
      match labelAddend e, modAddend e with
      | some (l, a), _ => some (.abs l a)
      | none, some (m, l, a) =>
        if !m.pcRelative && (n == 4 || n == 8) then some (.modified (toString m) (isTls m) l a)
        else none
      | none, none => none

/-- A data word: `.byte`/`.short`/`.long`/`.quad` and its operand. -/
def printWord (n : Nat) (e : ConstExpr) : String :=
  let operand := match e with
    | .sub x .before_current_instruction =>
      match modAddend x with
      | some (m, _, _) => if m.pcRelative then const n x else const n e
      | none => const n e
    | _ => const n e
  s!"{_root_.dataWordDirective n} {operand}"

/-! ## Instruction operands -/

/-- Where a constant appears in an instruction. -/
inductive Ctx where
  /-- The displacement of a memory operand with a base or index register other than `%rip`. -/
  | disp
  /-- An immediate of an operand of width `w` (a 32-bit field, sign-extended, at 64 bits). -/
  | imm (w : Width)
  /-- An 8-bit immediate (shift counts, bit indices, AVX and `rorx` selectors). -/
  | imm8
  /-- The displacement of a memory operand without base or index (an absolute address). -/
  | absMem
  /-- The displacement of a `(%rip)` operand. -/
  | rip
  /-- A direct branch target (`.rel`). -/
  | branch
  deriving DecidableEq, Repr

def addr (a : AddrExpr) : List (Ctx × ConstExpr) :=
  match a.base, a.idx with
  | some .rip, _ => [(.rip, a.disp)]
  | none, none => [(.absMem, a.disp)]
  | _, _ => [(.disp, a.disp)]

def rm {w} : RegOrMem w → List (Ctx × ConstExpr)
  | .reg _ => []
  | .mem a => addr a

def avxRm {w} : AvxRegOrMem w → List (Ctx × ConstExpr)
  | .avx _ => []
  | .mem a => addr a

def operand {w : Width} : Operand w → List (Ctx × ConstExpr)
  | .regOrMem o => rm o
  | .imm c => [(.imm w, c)]

/-- An operand whose immediate form is 8 bits (`bt` and family). -/
def operand8 {w} : Operand w → List (Ctx × ConstExpr)
  | .regOrMem o => rm o
  | .imm c => [(.imm8, c)]

def count : ShiftCountExpr → List (Ctx × ConstExpr)
  | .cl => []
  | .imm8 c => [(.imm8, c)]

def target : RelRegOrMem → List (Ctx × ConstExpr)
  | .rel c => [(.branch, c)]
  | .reg _ => []
  | .mem a => addr a

def imm (c : ConstExpr) : List (Ctx × ConstExpr) := [(.imm8, c)]

/-- The constants of an operation, with where they appear. -/
def operation {w} : Operation w → List (Ctx × ConstExpr)
  | .mov d o | .add d o | .adc d o | .sub d o | .sbb d o | .and d o | .or d o | .xor d o
  | .cmp d o | .test d o => rm d ++ operand o
  | .bt d o | .bts d o | .btr d o | .btc d o => rm d ++ operand8 o
  | .movsx d m | .movzx d m => rm d ++ rm m
  | .push o => operand o
  | .pop d | .setcc _ d | .inc d | .dec d | .neg d | .not d | .mul d | .imul1 d
  | .div d | .idiv d | .xchg d _ | .xadd d _ | .cmpxchg d _ => rm d
  | .cmovcc _ _ m | .adcx _ m | .adox _ m | .mulx _ _ m
  | .tzcnt _ m | .lzcnt _ m | .bsf _ m | .bsr _ m | .popcnt _ m
  | .shlx _ m _ | .shrx _ m _ | .sarx _ m _ => rm m
  | .rorx _ m i => rm m ++ imm i
  | .imul d m o => (d.elim [] rm) ++ rm m ++ operand o
  | .lea _ a | .prefetch _ a | .cmpxchg16b a => addr a
  | .shl d c | .shr d c | .sar d c | .rol d c | .ror d c | .rcl d c | .rcr d c
  | .shld d _ c | .shrd d _ c => rm d ++ count c
  | .jcc _ _ | .jrcxz _ => []
  | .jmp t _ | .call t _ => target t
  | .cbw | .cwd | .leave | .movs _ | .stos _ | .bswap _ | .cld | .std | .ret | .ud2 | .hlt
  | .endbr64 | .nop _ | .nopalign _ _ | .mfence => []

/-- The constants of an AVX operation. -/
def avxOperation {w} : AvxOperation w → List (Ctx × ConstExpr)
  | .movups d m | .vmovups d m | .movaps d m | .vmovaps d m | .vmovdqa d m | .subps d m
  | .addps d m | .movdqu d m | .movdqa d m | .paddd d m | .pshufb d m | .vmovdqu d m
  | .sha256rnds2 d m | .sha256msg1 d m | .sha256msg2 d m | .vmovdqu32 d m | .vmovdqa32 d m
  | .movapd d m | .movss d m | .movsd d m
  | .andps d m | .andpd d m | .andnps d m | .andnpd d m | .orps d m | .orpd d m
  | .xorps d m | .xorpd d m | .pand d m | .pandn d m | .por d m | .pxor d m =>
    avxRm d ++ avxRm m
  | .pshufd d m i | .palignr d m i | .pblendw d m i | .vprord d m i | .vpsrld d m i =>
    avxRm d ++ avxRm m ++ imm i
  | .vpaddd d m₁ m₂ | .vpshufb d m₁ m₂ | .vpermi2q d m₁ m₂ | .vpermi2d d m₁ m₂ =>
    avxRm d ++ avxRm m₁ ++ avxRm m₂
  | .vpternlogd d m₁ m₂ i | .vshufps d m₁ m₂ i | .vinserti64x4 d m₁ m₂ i =>
    avxRm d ++ avxRm m₁ ++ avxRm m₂ ++ imm i
  | .addss _ m | .addsd _ m | .subss _ m | .subsd _ m | .mulss _ m | .mulsd _ m | .divss _ m
  | .divsd _ m | .sqrtss _ m | .sqrtsd _ m | .minss _ m | .minsd _ m | .maxss _ m | .maxsd _ m
  | .cvtss2sd _ m | .cvtsd2ss _ m | .ucomiss _ m | .ucomisd _ m | .comiss _ m | .comisd _ m
  | .vfmadd132ss _ _ m | .vfmadd132sd _ _ m | .vfmadd213ss _ _ m | .vfmadd213sd _ _ m
  | .vfmadd231ss _ _ m | .vfmadd231sd _ _ m | .vfmsub132ss _ _ m | .vfmsub132sd _ _ m
  | .vfmsub213ss _ _ m | .vfmsub213sd _ _ m | .vfmsub231ss _ _ m | .vfmsub231sd _ _ m
  | .vfnmadd132ss _ _ m | .vfnmadd132sd _ _ m | .vfnmadd213ss _ _ m | .vfnmadd213sd _ _ m
  | .vfnmadd231ss _ _ m | .vfnmadd231sd _ _ m | .vfnmsub132ss _ _ m | .vfnmsub132sd _ _ m
  | .vfnmsub213ss _ _ m | .vfnmsub213sd _ _ m | .vfnmsub231ss _ _ m | .vfnmsub231sd _ _ m
  | .cvttss2si _ _ m | .cvttsd2si _ _ m => avxRm m
  | .cvtsi2ss _ _ m | .cvtsi2sd _ _ m => rm m
  | .vmovIn _ _ m | .movIn _ _ m => rm m
  | .vmovOut _ d _ | .movOut _ d _ => rm d
  | .vmovq _ _ | .movq _ _ | .vzeroupper => []

/-- Every constant of an instruction, with where it appears. -/
def instrConsts : Instr → List (Ctx × ConstExpr)
  | .regular _ _ op _ => operation op
  | .avx _ _ op => avxOperation op

/-- The label operands of `jcc`/`jrcxz`. -/
def branchLabels : Instr → List Kraken.Label
  | .regular _ _ (.jcc _ l) _ | .regular _ _ (.jrcxz l) _ => [l]
  | _ => []

/-- A label or modified symbol. -/
def isAtom : ConstExpr → Bool
  | .label _ | .sym _ _ => true
  | _ => false

/-- Every name an instruction refers to. -/
def instrRefs (i : Instr) : List Kraken.Label :=
  branchLabels i ++ (instrConsts i).flatMap (constRefs ·.2)

/-- The names an instruction refers to under a modifier, with whether it is a TLS modifier. -/
def instrModRefs (i : Instr) : List (Kraken.Label × Bool) :=
  (instrConsts i).flatMap fun (_, c) => (constMods c).map fun (m, l) => (l, isTls m)

/-- A direct `jmp` (not `call`): its target is the one `@PLT` reference form `as` resolves to a
global non-default-visibility symbol of the same section. -/
def isDirectJmp : Instr → Bool
  | .regular _ _ (.jmp (.rel _) _) _ => true
  | _ => false

/-- The names an instruction refers to under `@PLT`, each with whether the reference is the
target of a direct `jmp` (see `Arch.instrPltRefs`). -/
def instrPltRefs (i : Instr) : List (Kraken.Label × Bool) :=
  (instrConsts i).flatMap fun (c, e) => (constMods e).filterMap fun (m, l) =>
    if m == .plt then some (l, c == .branch && isDirectJmp i) else none

/-- The labels of a constant outside modifiers (`l`, not `l@m`). -/
def constLabels : ConstExpr → List Kraken.Label
  | .label l => [l]
  | .add a b | .sub a b => constLabels a ++ constLabels b
  | _ => []

/-- The names an instruction refers to plainly, one entry per occurrence: neither under a
modifier nor in an operand that is a label difference `l₁ - l₂`. Each operand constant is
classified on its own, so `t@tpoff` in one operand does not exempt `t` in another. -/
def instrPlainRefs (i : Instr) : List Kraken.Label :=
  branchLabels i ++ (instrConsts i).flatMap fun
    | (_, .sub (.label _) (.label _)) => []
    | (_, e) => constLabels e

/-- The label differences in an instruction's operands. -/
def instrDiffs (i : Instr) : List (Kraken.Label × Kraken.Label) :=
  (instrConsts i).filterMap fun
    | (_, .sub (.label a) (.label b)) => some (a, b)
    | _ => none

/-- An atom plus an optional addend: `a`, `a + i`, `a - i` (`i ≥ 0`). -/
def isTarget : ConstExpr → Bool
  | .label _ | .sym _ _ => true
  | .add a (.int64 i) => isAtom a && i != Int64.minValue
  | .sub a (.int64 i) => isAtom a && i ≥ 0
  | _ => false


/-- The operand shapes Kraken's printer renders unambiguously. -/
def simpleShape : ConstExpr → Bool
  | .int64 _ => true
  | .label _ | .sym _ _ => true
  | .add a (.int64 i) => isAtom a && i != Int64.minValue
  | .sub a (.int64 i) => isAtom a && i ≥ 0
  | .sub (.label _) (.label _) => true
  | _ => false

/-- Modifier placement: a modifier is PC-relative exactly in a PC-relative context (`pcCtx`:
a `(%rip)` displacement). -/
def ModifierPlaced (pcCtx : Bool) (m : SymModifier) : Prop := m.pcRelative = pcCtx

instance (pcCtx : Bool) (m : SymModifier) : Decidable (ModifierPlaced pcCtx m) := by
  unfold ModifierPlaced; infer_instance

/-- The modifiers a direct branch target takes: only `@PLT` (`as` rejects `jmp x@GOTPCREL`, and
makes the GOT and TLS relocations of the others against a branch displacement). -/
def BranchModifierOk (m : SymModifier) : Prop := m = .plt

instance (m : SymModifier) : Decidable (BranchModifierOk m) := by
  unfold BranchModifierOk; infer_instance

/-- A plain integer constant: the only `(%rip)` displacement other than an anchored target. -/
def isInt : ConstExpr → Bool
  | .int64 _ => true
  | _ => false

/-- Modifiers placed against `ModifierPlaced`. -/
def modIssues (pcCtx : Bool) (e : ConstExpr) : List FormIssue :=
  (constMods e).filterMap fun (m, _) =>
    if ModifierPlaced pcCtx m then none else some (.misplacedModifier (toString m))

/-- Modifiers in a direct branch target other than `BranchModifierOk`. -/
def branchModIssues (e : ConstExpr) : List FormIssue :=
  (constMods e).filterMap fun (m, _) =>
    if BranchModifierOk m then none else some (.misplacedModifier (toString m))

/-- Why one operand constant would not print faithfully. -/
def constIssues : Ctx × ConstExpr → List FormIssue
  | (.branch, .sub e .after_current_instruction) =>
    if isTarget e then branchModIssues e else [.unanchoredBranch]
  | (.branch, .int64 k) => if Int32Ok k.toInt then [] else [.unanchoredBranch]
  | (.branch, _) => [.unanchoredBranch]
  | (.rip, .sub e .after_current_instruction) =>
    if isTarget e then modIssues true e else [.unanchoredRipDisp]
  | (.rip, e) => if isInt e then [] else [.unanchoredRipDisp]
  | (.disp, e) | (.absMem, e) | (.imm _, e) | (.imm8, e) =>
    if simpleShape e then modIssues false e else [.operandShape]

/-- The signedness of the 32-bit relocation field of a displacement other than `(%rip)`: signed
at 64-bit address size (`aw`), except in a `lea` into a 16- or 32-bit register (`narrow`,
`isNarrowLea`), which keeps only the low bits of the address; otherwise unsigned
(zero-extended). It classifies the relocation's field, not the width of the displacement `as`
emits: `movq 8(%rax), %rcx` has an 8-bit displacement, and a relocated one is 32 bits. The
code-model checker's relocation fields (`ctxField`) use it too. -/
def signedDisp (aw : Width) (narrow : Bool) : Bool := aw == .W64 && !narrow

/-- The operand contexts where `@tpoff`/`@dtpoff` fit, in an instruction of address size `aw`
(`narrow`: a `lea` into a 16- or 32-bit register, `isNarrowLea`): the immediate of a 64-bit
operation (a sign-extended 32-bit field) and a displacement at 64-bit address size (a signed
32-bit field). This is the rule of the `modifierField` diagnostic, not an encoding width:
`(%rip)` and branch contexts pass it because these modifiers are refused there by modifier
placement (`ModifierPlaced`, `misplacedModifier`), and a branch may well be encoded with an
8-bit displacement. -/
def Ctx.Signed32 (aw : Width) (narrow : Bool) : Ctx → Prop
  | .imm w => w = .W64
  | .imm8 => False
  | .disp | .absMem => signedDisp aw narrow = true
  | .rip | .branch => True

instance (aw : Width) (narrow : Bool) (c : Ctx) : Decidable (c.Signed32 aw narrow) := by
  cases c <;> unfold Ctx.Signed32 <;> infer_instance

/-- The field rule for one modifier: one that is not PC-relative (`@tpoff`, `@dtpoff`) only in
a context of `Ctx.Signed32`. -/
def FieldModOk (aw : Width) (narrow : Bool) (c : Ctx) (m : SymModifier) : Prop :=
  m.pcRelative = false → c.Signed32 aw narrow

instance (aw : Width) (narrow : Bool) (c : Ctx) (m : SymModifier) :
    Decidable (FieldModOk aw narrow c m) := by
  unfold FieldModOk; infer_instance

/-- `@tpoff`/`@dtpoff` make signed 32-bit relocations, which `as` accepts only in signed 32-bit
fields: a displacement at 64-bit address size, or the immediate of a 64-bit operation. It
rejects them in 32-bit-address displacements and 32-bit immediates ("differ in signedness") and
in 8- and 16-bit immediates. A `lea` into a 16- or 32-bit register (`narrow`) keeps only the
low bits of the address, so `as` treats its displacement as unsigned too ("differ in
signedness" for `lea t@tpoff(%rax), %eax`, while `%rax` is accepted). -/
def fieldIssues (aw : Width) (narrow : Bool) : Ctx × ConstExpr → List FormIssue
  | (c, e) => (constMods e).filterMap fun (m, _) =>
    -- A modifier misplaced in a `(%rip)` or branch field is `misplacedModifier`.
    if FieldModOk aw narrow c m then none else some (.modifierField (toString m))

/-- The PC-relative TLS modifiers, whose uses the linker's TLS relaxations rewrite:
`@gottpoff`, `@tlsgd` and `@tlsld`. -/
def isRelaxModifier : SymModifier → Bool
  | .gottpoff | .tlsgd | .tlsld => true
  | _ => false

/-- Whether `i` is a psABI form of the PC-relative TLS modifier `m`, the only forms GNU `as`
2.46 accepts (observed as a black box; `Encode.tlsForm` is the encoder's side):
`movq`/`addq sym@gottpoff(%rip), %r64` for `@gottpoff` and `leaq sym@tlsgd(%rip), %rdi` (or
`@tlsld`), any addend. (A segment override is left to `leaSegment` and to the encoder.) -/
def tlsForm (m : SymModifier) : Instr → Bool
  | .regular .W64 .W64 (.mov (.reg _) (.regOrMem (.mem a))) false
  | .regular .W64 .W64 (.add (.reg _) (.regOrMem (.mem a))) false =>
    m == .gottpoff && a.base == some .rip && a.idx.isNone
  | .regular .W64 .W64 (.lea .rdi a) false =>
    (m == .tlsgd || m == .tlsld) && a.base == some .rip && a.idx.isNone
  | _ => false

/-- The TLS form rule for one modifier in a `(%rip)` operand of `i`: a relaxed TLS modifier
(`isRelaxModifier`) only in its psABI forms (`tlsForm`). -/
def TlsModOk (i : Instr) (m : SymModifier) : Prop :=
  isRelaxModifier m = true → tlsForm m i = true

instance (i : Instr) (m : SymModifier) : Decidable (TlsModOk i m) := by
  unfold TlsModOk; infer_instance

/-- `@gottpoff`, `@tlsgd` or `@tlsld` in a `(%rip)` operand outside their psABI forms
(`TlsModOk`): the forms the linker's TLS relaxations rewrite. GNU `as` 2.46 rejects every other
use ("@GOTTPOFF operator cannot be used with …", "requires 64-bit dest register", "requires
`%rdi' as dest register", "requires `%rip' as base register"); 2.41 rejected only `@gottpoff`
and `@tlsld` in SSE and VEX instructions. Elsewhere than a `(%rip)` operand they are
`misplacedModifier`. -/
def tlsRelaxIssues (i : Instr) : List FormIssue :=
  (instrConsts i).flatMap fun (c, e) =>
    if c != .rip then [] else
    (constMods e).filterMap fun (m, _) =>
      if TlsModOk i m then none else some (.modifierInstr (toString m))

/-- The address size of an instruction. The one selector of it: the form checks, the object
writer (`Elf.encodeAs`) and the code-model checker's references and folded ranges use it. -/
def addrWidth : Instr → Width
  | .regular aw .. | .avx aw .. => aw

/-- A direct `jmp`/`call`/`jcc`. It has no address operand, so `as` skips (and warns about) an
`addr32` prefix on it; its `R_X86_64_PC32` becomes `R_X86_64_PLT32` against a global, weak or
undefined symbol (`Elf.Object`). -/
def isDirectBranch : Instr → Bool
  | .regular _ _ (.jmp (.rel _) _) _ | .regular _ _ (.call (.rel _) _) _
  | .regular _ _ (.jcc ..) _ => true
  | _ => false

/-- A `nop N`. -/
def isNop : Instr → Bool
  | .regular _ _ (.nop _) _ => true
  | _ => false

/-- A `lea` into a 16- or 32-bit register: it keeps only the low bits of the address, so `as`
emits its displacement as an unsigned field (`R_X86_64_32`), not a signed one. -/
def isNarrowLea : Instr → Bool
  | .regular _ .W16 (.lea ..) _ | .regular _ .W32 (.lea ..) _ => true
  | _ => false

/-- The lengths of `nop N`: `1 ≤ N ≤ 9`, the SDM's recommended single instructions (other
lengths have none). -/
def NopLengthOk (n : Nat) : Prop := 1 ≤ n ∧ n ≤ 9

instance (n : Nat) : Decidable (NopLengthOk n) := by unfold NopLengthOk; infer_instance

/-- The operand sizes of `leave`: 16 or 64 bits (`leavew`, `leave`; the others print as
spellings `as` rejects). -/
def LeaveWidthOk (w : Width) : Prop := w = .W16 ∨ w = .W64

instance (w : Width) : Decidable (LeaveWidthOk w) := by unfold LeaveWidthOk; infer_instance

/-- The operand sizes of `cbw`/`cwd`: not 8 bits (printed as the rejected `cbwb`/`cwdb`). -/
def SignExtendWidthOk (w : Width) : Prop := w ≠ .W8

instance (w : Width) : Decidable (SignExtendWidthOk w) := by
  unfold SignExtendWidthOk; infer_instance

/-- The address size is 64 bits, or 32 bits on an instruction other than a direct branch
(`isDirectBranch`) or a no-op (`isNop`, which `as` would lengthen by the prefix, and whose
memory forms it rejects). 16-bit addressing does not exist in 64-bit mode. -/
def AddressSizeOk (i : Instr) : Prop :=
  addrWidth i = .W64 ∨ (addrWidth i = .W32 ∧ isDirectBranch i = false ∧ isNop i = false)

instance (i : Instr) : Decidable (AddressSizeOk i) := by unfold AddressSizeOk; infer_instance

/-- The special cases of `instrIssues`, by instruction. -/
def specialIssues : Instr → List FormIssue
  | .regular _ _ (.nop n) lock =>
    if NopLengthOk n ∧ lock = false then [] else [.nopLength n]
  | .regular _ w .leave _ => if LeaveWidthOk w then [] else [.leaveWidth]
  | .regular _ w .cbw _ | .regular _ w .cwd _ =>
    if SignExtendWidthOk w then [] else [.signExtendWidth]
  | .regular _ _ (.nopalign ..) _ => [.nopAlign]
  | .regular _ _ (.jmp (.rel _) true) _ | .regular _ _ (.call (.rel _) true) _ =>
    [.notrackDirect]
  -- `notrack` is the `%ds` prefix: `as` rejects it with another segment override.
  | .regular _ _ (.jmp (.mem a) true) _ | .regular _ _ (.call (.mem a) true) _ =>
    if a.seg = none then [] else [.notrackSegment]
  -- `lea` computes the offset only; `as` warns that a segment override is ineffectual.
  | .regular _ _ (.lea _ a) _ => if a.seg = none then [] else [.leaSegment]
  | _ => []

/-- An address size outside `AddressSizeOk`. -/
def addressSizeIssues (i : Instr) : List FormIssue :=
  if AddressSizeOk i then [] else [.addressSize]

/-- Why an instruction would not print faithfully (see the module documentation). Empty exactly
when `InstrFormOk` holds (`instrIssues_eq_nil_iff`). -/
def instrIssues (i : Instr) : List FormIssue :=
  let consts := instrConsts i
  specialIssues i ++ addressSizeIssues i ++ consts.flatMap constIssues ++
    consts.flatMap (fieldIssues (addrWidth i) (isNarrowLea i)) ++ tlsRelaxIssues i

/-! ## The forms the printer renders faithfully

`InstrFormOk i` states, per operand constant and its context, and per instruction for the
special cases, exactly when `instrIssues i` is empty (`instrIssues_eq_nil_iff`). It is the
instruction case of `ItemOk` (through `Arch.InstrFormOk`), so a producer shows that the
instructions it emits are accepted from these rules, without unfolding the diagnostics.

It follows the sharing criterion of `VerifiedAsm.Program.WellFormed`. The rules that are tables,
limits or plain predicates are defined once, above, and the diagnostics decide them: the shapes
`isTarget`, `simpleShape` and `isInt`; modifier placement (`ModifierPlaced`,
`BranchModifierOk`); the `@tpoff`/`@dtpoff` fields (`Ctx.Signed32`, `FieldModOk`); the TLS
forms (`isRelaxModifier`, `tlsForm`, `TlsModOk`); the special cases' limits (`NopLengthOk`,
`LeaveWidthOk`, `SignExtendWidthOk`); the address size (`AddressSizeOk`); the integer branch
range `Int32Ok`; and the instruction tests `addrWidth`, `isDirectBranch`, `isNop` and
`isNarrowLea`. The diagnostics themselves (`specialIssues`, `addressSizeIssues`, `constIssues`,
`fieldIssues`, `tlsRelaxIssues`), which choose which rule applies to which part of the
instruction, are the checker's, and a lemma for each proves it agrees with the proposition
here. `InstrFormOk` is decided by `instrIssues`, so the checker runs no new code. -/

/-- The special cases, by instruction: `nop N` has `NopLengthOk N` and no `lock`; `leave` has
`LeaveWidthOk`, and `cbw`/`cwd` have `SignExtendWidthOk`; there is no `nopalign`; `notrack` only
on indirect branches, and not with a segment override; no `lea` with a segment override. -/
def SpecialFormOk : Instr → Prop
  | .regular _ _ (.nop n) lock => NopLengthOk n ∧ lock = false
  | .regular _ w .leave _ => LeaveWidthOk w
  | .regular _ w .cbw _ | .regular _ w .cwd _ => SignExtendWidthOk w
  | .regular _ _ (.nopalign ..) _ => False
  | .regular _ _ (.jmp (.rel _) true) _ | .regular _ _ (.call (.rel _) true) _ => False
  | .regular _ _ (.jmp (.mem a) true) _ | .regular _ _ (.call (.mem a) true) _ => a.seg = none
  | .regular _ _ (.lea _ a) _ => a.seg = none
  | _ => True

/-- The shape of an operand constant `e` in context `c`, with its modifiers where `as` reads
them:
* a direct branch target is `t - after_current_instruction` with `t` an atom plus an optional
  addend (`isTarget`) whose modifier, if any, is `@PLT` (`BranchModifierOk`), or an integer
  with `Int32Ok`;
* a `(%rip)` displacement is `t - after_current_instruction` with `t` as above and its modifier,
  if any, PC-relative (`ModifierPlaced true`), or a plain integer (`isInt`);
* any other constant has a shape the printer renders unambiguously (`simpleShape`) and no
  PC-relative modifier (`ModifierPlaced false`). -/
def ConstFormOk : Ctx → ConstExpr → Prop
  | .branch, .sub t .after_current_instruction =>
    isTarget t = true ∧ ∀ p ∈ constMods t, BranchModifierOk p.1
  | .branch, .int64 k => Int32Ok k.toInt
  | .branch, _ => False
  | .rip, .sub t .after_current_instruction =>
    isTarget t = true ∧ ∀ p ∈ constMods t, ModifierPlaced true p.1
  | .rip, e => isInt e = true
  | _, e => simpleShape e = true ∧ ∀ p ∈ constMods e, ModifierPlaced false p.1

/-- Every modifier of `e` in context `c` satisfies the field rule `FieldModOk`. -/
def FieldOk (aw : Width) (narrow : Bool) (c : Ctx) (e : ConstExpr) : Prop :=
  ∀ p ∈ constMods e, FieldModOk aw narrow c p.1

/-- Every modifier in a `(%rip)` operand of `i` satisfies the TLS form rule `TlsModOk`. -/
def TlsFormsOk (i : Instr) : Prop :=
  ∀ e, (Ctx.rip, e) ∈ instrConsts i → ∀ p ∈ constMods e, TlsModOk i p.1

/-- **The instruction forms the printer's form checks accept** (see the module documentation):
the special cases, the address size, and each operand constant's shape, modifier placement and
field. Equivalent to `instrIssues i = []` (`instrIssues_eq_nil_iff`). It states exactly the
checks listed there, not that `as` accepts the printed text: other spellings `as` refuses are
not among them (for example `.regular .W64 .W64 .ret true` satisfies it and prints `lock ret`,
which `as` rejects), and encodability is the encoder's check. -/
structure InstrFormOk (i : Instr) : Prop where
  special : SpecialFormOk i
  addressSize : AddressSizeOk i
  shapes : ∀ c ∈ instrConsts i, ConstFormOk c.1 c.2
  fields : ∀ c ∈ instrConsts i, FieldOk (addrWidth i) (isNarrowLea i) c.1 c.2
  tls : TlsFormsOk i

theorem specialIssues_eq_nil_iff (i : Instr) : specialIssues i = [] ↔ SpecialFormOk i := by
  rcases i with ⟨aw, w, op, lock⟩ | ⟨aw, w, op⟩
  · cases op
    all_goals first
      | (simp [specialIssues, SpecialFormOk]; done)
      | (cases w <;> simp [specialIssues, SpecialFormOk]; done)
      | (rename_i t nt; cases t <;> cases nt <;> simp [specialIssues, SpecialFormOk]; done)
  · simp [specialIssues, SpecialFormOk]

theorem addressSizeIssues_eq_nil_iff (i : Instr) : addressSizeIssues i = [] ↔ AddressSizeOk i := by
  unfold addressSizeIssues
  split <;> simp_all

theorem constIssues_eq_nil_iff (c : Ctx) (e : ConstExpr) :
    constIssues (c, e) = [] ↔ ConstFormOk c e := by
  have hb (t : ConstExpr) : branchModIssues t = [] ↔ ∀ p ∈ constMods t, BranchModifierOk p.1 := by
    simp [branchModIssues, List.filterMap_eq_nil_iff]
  have hm (b : Bool) (t : ConstExpr) :
      modIssues b t = [] ↔ ∀ p ∈ constMods t, ModifierPlaced b p.1 := by
    simp [modIssues, List.filterMap_eq_nil_iff]
  have hi {c : Prop} [Decidable c] {x : List FormIssue} {y : FormIssue} :
      (if c then x else [y]) = [] ↔ c ∧ x = [] := by
    split <;> simp_all
  cases c with
  | branch | rip =>
    rcases e with _ | _ | _ | _ | _ | ⟨a, b⟩ | ⟨a, b⟩ <;> (try cases b) <;>
      simp [constIssues, ConstFormOk, hi, hb, hm, isInt]
  | _ =>
    simp only [constIssues, ConstFormOk]
    by_cases h : simpleShape e = true <;> simp [h, hm]

theorem fieldIssues_eq_nil_iff (aw : Width) (narrow : Bool) (c : Ctx) (e : ConstExpr) :
    fieldIssues aw narrow (c, e) = [] ↔ FieldOk aw narrow c e := by
  simp [fieldIssues, FieldOk, List.filterMap_eq_nil_iff]

theorem tlsRelaxIssues_eq_nil_iff (i : Instr) : tlsRelaxIssues i = [] ↔ TlsFormsOk i := by
  simp only [tlsRelaxIssues, TlsFormsOk, List.flatMap_eq_nil_iff]
  constructor
  · intro h e he p hp
    have := h _ he
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.filterMap_eq_nil_iff,
      ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not] at this
    exact this p hp
  · rintro h ⟨c, e⟩ hx
    by_cases hc : c = .rip
    · subst hc
      simpa [List.filterMap_eq_nil_iff] using h e hx
    · simp [hc]

/-- **`instrIssues` reports nothing exactly when the instruction has a form the printer renders
faithfully.** -/
theorem instrIssues_eq_nil_iff (i : Instr) : instrIssues i = [] ↔ InstrFormOk i := by
  have hc (x : Ctx × ConstExpr) : constIssues x = [] ↔ ConstFormOk x.1 x.2 :=
    constIssues_eq_nil_iff x.1 x.2
  have hf (x : Ctx × ConstExpr) :
      fieldIssues (addrWidth i) (isNarrowLea i) x = [] ↔
        FieldOk (addrWidth i) (isNarrowLea i) x.1 x.2 :=
    fieldIssues_eq_nil_iff _ _ x.1 x.2
  simp only [instrIssues, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, hc, hf,
    specialIssues_eq_nil_iff, addressSizeIssues_eq_nil_iff, tlsRelaxIssues_eq_nil_iff]
  exact ⟨fun ⟨⟨⟨⟨hs, ha⟩, hsh⟩, hfi⟩, ht⟩ => ⟨hs, ha, hsh, hfi, ht⟩,
    fun ⟨hs, ha, hsh, hfi, ht⟩ => ⟨⟨⟨⟨hs, ha⟩, hsh⟩, hfi⟩, ht⟩⟩

/-- `InstrFormOk` is decided by `instrIssues`. Also found for `x86_64.InstrFormOk i`, which
reduces to it. -/
instance (i : Instr) : Decidable (InstrFormOk i) :=
  decidable_of_iff _ (instrIssues_eq_nil_iff i)

/-! ## Quoting names

Kraken's AT&T printer writes labels raw (Kraken gap 1). `printInstr` first rewrites every label
of the instruction to its `as` spelling (`Names.quote`: plain names unchanged, others in double
quotes), so the printer writes quoted names; an instruction referring only to plain names is
unchanged. -/

namespace MapLabels

/-- `e` with `f` applied to every label, plain or under a modifier. -/
def const (f : Kraken.Label → Kraken.Label) : ConstExpr → ConstExpr
  | .label l => .label (f l)
  | .sym m l => .sym m (f l)
  | .add a b => .add (const f a) (const f b)
  | .sub a b => .sub (const f a) (const f b)
  | e@(.int64 _) | e@.before_current_instruction | e@.after_current_instruction => e

def addr (f : Kraken.Label → Kraken.Label) (a : AddrExpr) : AddrExpr :=
  { a with disp := const f a.disp }

def rm (f : Kraken.Label → Kraken.Label) {w} : RegOrMem w → RegOrMem w
  | .reg r => .reg r
  | .mem a => .mem (addr f a)

def avxRm (f : Kraken.Label → Kraken.Label) {w} : AvxRegOrMem w → AvxRegOrMem w
  | .avx r => .avx r
  | .mem a => .mem (addr f a)

def operand (f : Kraken.Label → Kraken.Label) {w} : Operand w → Operand w
  | .regOrMem o => .regOrMem (rm f o)
  | .imm c => .imm (const f c)

def count (f : Kraken.Label → Kraken.Label) : ShiftCountExpr → ShiftCountExpr
  | .cl => .cl
  | .imm8 c => .imm8 (const f c)

def target (f : Kraken.Label → Kraken.Label) : RelRegOrMem → RelRegOrMem
  | .rel c => .rel (const f c)
  | .reg r => .reg r
  | .mem a => .mem (addr f a)

/-- `operation` with `f` applied to every label (one case per constructor, no wildcard, so
a new Kraken operation fails to compile here until it is handled). -/
def operation (f : Kraken.Label → Kraken.Label) {w} : Operation w → Operation w
  | .mov x0 x1 => .mov (rm f x0) (operand f x1)
  | .movsx x0 x1 => .movsx (rm f x0) (rm f x1)
  | .movzx x0 x1 => .movzx (rm f x0) (rm f x1)
  | .push x0 => .push (operand f x0)
  | .pop x0 => .pop (rm f x0)
  | .leave => .leave
  | .setcc x0 x1 => .setcc x0 (rm f x1)
  | .cmovcc x0 x1 x2 => .cmovcc x0 x1 (rm f x2)
  | .cbw => .cbw
  | .cwd => .cwd
  | .movs x0 => .movs x0
  | .stos x0 => .stos x0
  | .lea x0 x1 => .lea x0 (addr f x1)
  | .add x0 x1 => .add (rm f x0) (operand f x1)
  | .adc x0 x1 => .adc (rm f x0) (operand f x1)
  | .adcx x0 x1 => .adcx x0 (rm f x1)
  | .adox x0 x1 => .adox x0 (rm f x1)
  | .inc x0 => .inc (rm f x0)
  | .dec x0 => .dec (rm f x0)
  | .neg x0 => .neg (rm f x0)
  | .sub x0 x1 => .sub (rm f x0) (operand f x1)
  | .sbb x0 x1 => .sbb (rm f x0) (operand f x1)
  | .cmp x0 x1 => .cmp (rm f x0) (operand f x1)
  | .mul x0 => .mul (rm f x0)
  | .mulx x0 x1 x2 => .mulx x0 x1 (rm f x2)
  | .imul1 x0 => .imul1 (rm f x0)
  | .imul x0 x1 x2 => .imul (Option.map (rm f) x0) (rm f x1) (operand f x2)
  | .div x0 => .div (rm f x0)
  | .idiv x0 => .idiv (rm f x0)
  | .test x0 x1 => .test (rm f x0) (operand f x1)
  | .and x0 x1 => .and (rm f x0) (operand f x1)
  | .not x0 => .not (rm f x0)
  | .or x0 x1 => .or (rm f x0) (operand f x1)
  | .xor x0 x1 => .xor (rm f x0) (operand f x1)
  | .shl x0 x1 => .shl (rm f x0) (count f x1)
  | .shr x0 x1 => .shr (rm f x0) (count f x1)
  | .sar x0 x1 => .sar (rm f x0) (count f x1)
  | .shld x0 x1 x2 => .shld (rm f x0) x1 (count f x2)
  | .shrd x0 x1 x2 => .shrd (rm f x0) x1 (count f x2)
  | .rol x0 x1 => .rol (rm f x0) (count f x1)
  | .ror x0 x1 => .ror (rm f x0) (count f x1)
  | .rcl x0 x1 => .rcl (rm f x0) (count f x1)
  | .rcr x0 x1 => .rcr (rm f x0) (count f x1)
  | .bswap x0 => .bswap x0
  | .tzcnt x0 x1 => .tzcnt x0 (rm f x1)
  | .lzcnt x0 x1 => .lzcnt x0 (rm f x1)
  | .bsf x0 x1 => .bsf x0 (rm f x1)
  | .bsr x0 x1 => .bsr x0 (rm f x1)
  | .popcnt x0 x1 => .popcnt x0 (rm f x1)
  | .bt x0 x1 => .bt (rm f x0) (operand f x1)
  | .bts x0 x1 => .bts (rm f x0) (operand f x1)
  | .btr x0 x1 => .btr (rm f x0) (operand f x1)
  | .btc x0 x1 => .btc (rm f x0) (operand f x1)
  | .xchg x0 x1 => .xchg (rm f x0) x1
  | .xadd x0 x1 => .xadd (rm f x0) x1
  | .cmpxchg x0 x1 => .cmpxchg (rm f x0) x1
  | .cmpxchg16b x0 => .cmpxchg16b (addr f x0)
  | .rorx x0 x1 x2 => .rorx x0 (rm f x1) (const f x2)
  | .shlx x0 x1 x2 => .shlx x0 (rm f x1) x2
  | .shrx x0 x1 x2 => .shrx x0 (rm f x1) x2
  | .sarx x0 x1 x2 => .sarx x0 (rm f x1) x2
  | .cld => .cld
  | .std => .std
  | .jcc x0 x1 => .jcc x0 (f x1)
  | .jrcxz x0 => .jrcxz (f x0)
  | .jmp x0 x1 => .jmp (target f x0) x1
  | .call x0 x1 => .call (target f x0) x1
  | .ret => .ret
  | .ud2 => .ud2
  | .hlt => .hlt
  | .endbr64 => .endbr64
  | .nop x0 => .nop x0
  | .nopalign x0 x1 => .nopalign x0 x1
  | .prefetch x0 x1 => .prefetch x0 (addr f x1)
  | .mfence => .mfence

/-- `avxOperation` with `f` applied to every label (one case per constructor, no wildcard, so
a new Kraken operation fails to compile here until it is handled). -/
def avxOperation (f : Kraken.Label → Kraken.Label) {w} : AvxOperation w → AvxOperation w
  | .movups x0 x1 => .movups (avxRm f x0) (avxRm f x1)
  | .vmovups x0 x1 => .vmovups (avxRm f x0) (avxRm f x1)
  | .movaps x0 x1 => .movaps (avxRm f x0) (avxRm f x1)
  | .vmovaps x0 x1 => .vmovaps (avxRm f x0) (avxRm f x1)
  | .movapd x0 x1 => .movapd (avxRm f x0) (avxRm f x1)
  | .vmovdqa x0 x1 => .vmovdqa (avxRm f x0) (avxRm f x1)
  | .subps x0 x1 => .subps (avxRm f x0) (avxRm f x1)
  | .addps x0 x1 => .addps (avxRm f x0) (avxRm f x1)
  | .andps x0 x1 => .andps (avxRm f x0) (avxRm f x1)
  | .andpd x0 x1 => .andpd (avxRm f x0) (avxRm f x1)
  | .andnps x0 x1 => .andnps (avxRm f x0) (avxRm f x1)
  | .andnpd x0 x1 => .andnpd (avxRm f x0) (avxRm f x1)
  | .orps x0 x1 => .orps (avxRm f x0) (avxRm f x1)
  | .orpd x0 x1 => .orpd (avxRm f x0) (avxRm f x1)
  | .xorps x0 x1 => .xorps (avxRm f x0) (avxRm f x1)
  | .xorpd x0 x1 => .xorpd (avxRm f x0) (avxRm f x1)
  | .movdqu x0 x1 => .movdqu (avxRm f x0) (avxRm f x1)
  | .movdqa x0 x1 => .movdqa (avxRm f x0) (avxRm f x1)
  | .paddd x0 x1 => .paddd (avxRm f x0) (avxRm f x1)
  | .pand x0 x1 => .pand (avxRm f x0) (avxRm f x1)
  | .pandn x0 x1 => .pandn (avxRm f x0) (avxRm f x1)
  | .por x0 x1 => .por (avxRm f x0) (avxRm f x1)
  | .pxor x0 x1 => .pxor (avxRm f x0) (avxRm f x1)
  | .pshufb x0 x1 => .pshufb (avxRm f x0) (avxRm f x1)
  | .pshufd x0 x1 x2 => .pshufd (avxRm f x0) (avxRm f x1) (const f x2)
  | .palignr x0 x1 x2 => .palignr (avxRm f x0) (avxRm f x1) (const f x2)
  | .pblendw x0 x1 x2 => .pblendw (avxRm f x0) (avxRm f x1) (const f x2)
  | .movIn x0 x1 x2 => .movIn x0 x1 (rm f x2)
  | .movOut x0 x1 x2 => .movOut x0 (rm f x1) x2
  | .movq x0 x1 => .movq x0 x1
  | .movss x0 x1 => .movss (avxRm f x0) (avxRm f x1)
  | .movsd x0 x1 => .movsd (avxRm f x0) (avxRm f x1)
  | .addss x0 x1 => .addss x0 (avxRm f x1)
  | .addsd x0 x1 => .addsd x0 (avxRm f x1)
  | .subss x0 x1 => .subss x0 (avxRm f x1)
  | .subsd x0 x1 => .subsd x0 (avxRm f x1)
  | .mulss x0 x1 => .mulss x0 (avxRm f x1)
  | .mulsd x0 x1 => .mulsd x0 (avxRm f x1)
  | .divss x0 x1 => .divss x0 (avxRm f x1)
  | .divsd x0 x1 => .divsd x0 (avxRm f x1)
  | .sqrtss x0 x1 => .sqrtss x0 (avxRm f x1)
  | .sqrtsd x0 x1 => .sqrtsd x0 (avxRm f x1)
  | .minss x0 x1 => .minss x0 (avxRm f x1)
  | .minsd x0 x1 => .minsd x0 (avxRm f x1)
  | .maxss x0 x1 => .maxss x0 (avxRm f x1)
  | .maxsd x0 x1 => .maxsd x0 (avxRm f x1)
  | .cvtss2sd x0 x1 => .cvtss2sd x0 (avxRm f x1)
  | .cvtsd2ss x0 x1 => .cvtsd2ss x0 (avxRm f x1)
  | .ucomiss x0 x1 => .ucomiss x0 (avxRm f x1)
  | .ucomisd x0 x1 => .ucomisd x0 (avxRm f x1)
  | .comiss x0 x1 => .comiss x0 (avxRm f x1)
  | .comisd x0 x1 => .comisd x0 (avxRm f x1)
  | .cvtsi2ss x0 x1 x2 => .cvtsi2ss x0 x1 (rm f x2)
  | .cvtsi2sd x0 x1 x2 => .cvtsi2sd x0 x1 (rm f x2)
  | .cvttss2si x0 x1 x2 => .cvttss2si x0 x1 (avxRm f x2)
  | .cvttsd2si x0 x1 x2 => .cvttsd2si x0 x1 (avxRm f x2)
  | .vmovdqu x0 x1 => .vmovdqu (avxRm f x0) (avxRm f x1)
  | .vmovIn x0 x1 x2 => .vmovIn x0 x1 (rm f x2)
  | .vmovOut x0 x1 x2 => .vmovOut x0 (rm f x1) x2
  | .vmovq x0 x1 => .vmovq x0 x1
  | .vzeroupper => .vzeroupper
  | .vfmadd132ss x0 x1 x2 => .vfmadd132ss x0 x1 (avxRm f x2)
  | .vfmadd132sd x0 x1 x2 => .vfmadd132sd x0 x1 (avxRm f x2)
  | .vfmadd213ss x0 x1 x2 => .vfmadd213ss x0 x1 (avxRm f x2)
  | .vfmadd213sd x0 x1 x2 => .vfmadd213sd x0 x1 (avxRm f x2)
  | .vfmadd231ss x0 x1 x2 => .vfmadd231ss x0 x1 (avxRm f x2)
  | .vfmadd231sd x0 x1 x2 => .vfmadd231sd x0 x1 (avxRm f x2)
  | .vfmsub132ss x0 x1 x2 => .vfmsub132ss x0 x1 (avxRm f x2)
  | .vfmsub132sd x0 x1 x2 => .vfmsub132sd x0 x1 (avxRm f x2)
  | .vfmsub213ss x0 x1 x2 => .vfmsub213ss x0 x1 (avxRm f x2)
  | .vfmsub213sd x0 x1 x2 => .vfmsub213sd x0 x1 (avxRm f x2)
  | .vfmsub231ss x0 x1 x2 => .vfmsub231ss x0 x1 (avxRm f x2)
  | .vfmsub231sd x0 x1 x2 => .vfmsub231sd x0 x1 (avxRm f x2)
  | .vfnmadd132ss x0 x1 x2 => .vfnmadd132ss x0 x1 (avxRm f x2)
  | .vfnmadd132sd x0 x1 x2 => .vfnmadd132sd x0 x1 (avxRm f x2)
  | .vfnmadd213ss x0 x1 x2 => .vfnmadd213ss x0 x1 (avxRm f x2)
  | .vfnmadd213sd x0 x1 x2 => .vfnmadd213sd x0 x1 (avxRm f x2)
  | .vfnmadd231ss x0 x1 x2 => .vfnmadd231ss x0 x1 (avxRm f x2)
  | .vfnmadd231sd x0 x1 x2 => .vfnmadd231sd x0 x1 (avxRm f x2)
  | .vfnmsub132ss x0 x1 x2 => .vfnmsub132ss x0 x1 (avxRm f x2)
  | .vfnmsub132sd x0 x1 x2 => .vfnmsub132sd x0 x1 (avxRm f x2)
  | .vfnmsub213ss x0 x1 x2 => .vfnmsub213ss x0 x1 (avxRm f x2)
  | .vfnmsub213sd x0 x1 x2 => .vfnmsub213sd x0 x1 (avxRm f x2)
  | .vfnmsub231ss x0 x1 x2 => .vfnmsub231ss x0 x1 (avxRm f x2)
  | .vfnmsub231sd x0 x1 x2 => .vfnmsub231sd x0 x1 (avxRm f x2)
  | .sha256rnds2 x0 x1 => .sha256rnds2 (avxRm f x0) (avxRm f x1)
  | .sha256msg1 x0 x1 => .sha256msg1 (avxRm f x0) (avxRm f x1)
  | .sha256msg2 x0 x1 => .sha256msg2 (avxRm f x0) (avxRm f x1)
  | .vmovdqu32 x0 x1 => .vmovdqu32 (avxRm f x0) (avxRm f x1)
  | .vmovdqa32 x0 x1 => .vmovdqa32 (avxRm f x0) (avxRm f x1)
  | .vpaddd x0 x1 x2 => .vpaddd (avxRm f x0) (avxRm f x1) (avxRm f x2)
  | .vprord x0 x1 x2 => .vprord (avxRm f x0) (avxRm f x1) (const f x2)
  | .vpsrld x0 x1 x2 => .vpsrld (avxRm f x0) (avxRm f x1) (const f x2)
  | .vpternlogd x0 x1 x2 x3 => .vpternlogd (avxRm f x0) (avxRm f x1) (avxRm f x2) (const f x3)
  | .vpshufb x0 x1 x2 => .vpshufb (avxRm f x0) (avxRm f x1) (avxRm f x2)
  | .vshufps x0 x1 x2 x3 => .vshufps (avxRm f x0) (avxRm f x1) (avxRm f x2) (const f x3)
  | .vpermi2q x0 x1 x2 => .vpermi2q (avxRm f x0) (avxRm f x1) (avxRm f x2)
  | .vpermi2d x0 x1 x2 => .vpermi2d (avxRm f x0) (avxRm f x1) (avxRm f x2)
  | .vinserti64x4 x0 x1 x2 x3 => .vinserti64x4 (avxRm f x0) (avxRm f x1) (avxRm f x2) (const f x3)

/-- `i` with `f` applied to every label of its operands. -/
def instr (f : Kraken.Label → Kraken.Label) : Instr → Instr
  | .regular aw w op lock => .regular aw w (operation f op) lock
  | .avx aw w op => .avx aw w (avxOperation f op)

end MapLabels

/-- The AT&T text of an instruction: Kraken's printer (`Kraken.X64.ATT.instr`), with the names
quoted when needed (`Names.quote`). GNU `as` 2.41 and 2.46 read every valid name quoted in
every operand position, except one ending in `\` (refused by the checker,
`backslashNameInInstr`) and, under a relocation modifier, one with `,` or `;`
(`quotedNameUnderModifier`). -/
def printInstr (i : Instr) : String :=
  Kraken.X64.ATT.instr (MapLabels.instr quote i)

/-- Code alignment to `2 ^ k` with explicit no-op fill, never a jump: `.p2align k` lets `as`
choose the padding, and for large paddings it emits a short `jmp` over the rest. Instead, one
`nop` (`90`) aligns to 2, one `xchg %ax, %ax` (`66 90`, `.p2alignw` fill) to 4, and repeated
4-byte `nopl 0(%rax)` (`0f 1f 40 00`, `.p2alignl` fill) to `2 ^ k`; each step's padding is a
multiple of its fill's length, and the last step sets the section's alignment to `2 ^ k`. -/
def codeAlign (k : Nat) : List String :=
  (if k ≥ 1 then [".p2align 1, 0x90"] else []) ++
  (if k ≥ 2 then [".p2alignw 2, 0x9066"] else []) ++
  (if k ≥ 3 then [s!".p2alignl {k}, 0x00401f0f"] else [])

/-- `GNU_PROPERTY_X86_FEATURE_1_AND` (x86-64 psABI, *Program Property*): bit 0 IBT, bit 1
SHSTK. -/
def featureAndType : UInt32 := 0xc0000002

/-- The CET mask under `--cet`: IBT, and SHSTK when `shstk`. SHSTK is declared only when the
shadow-stack check (`Hardening.shstkCompatible`) finds every function compatible. -/
def cetMask (shstk : Bool) : UInt32 := if shstk then 3 else 1

/-- The note's section and alignment. -/
def propertyNoteHeader : List String :=
  ["\t.section .note.gnu.property,\"a\",@note", "\t.p2align 3"]

/-- A `.long` line in decimal; `as` writes the value's four bytes little-endian
(`Property.le32`). -/
def longDec (w : UInt32) : String := "\t.long " ++ Print.decimal w.toNat

/-- A `.long` line in hexadecimal (the same bytes as `longDec`). -/
def longHex (w : UInt32) : String := "\t.long " ++ Print.hexWord w.toNat

/-- The note's name, `"GNU\0"`: `as` writes the bytes `47 4e 55 00`, `Property.gnuName`'s
(`gnuName_bytes`). -/
def asciiGnu : String := "\t.ascii \"GNU\\000\""

/-- **The `.note.gnu.property` note holding `p`**: the payload's words (`Property.words32`), as
`.long` lines, but the name (word 3) as `.ascii` and `pr_type` (word 4) in hexadecimal, as the
x86-64 printer has always written it (`cetNote_text`). -/
def propertyNote (p : Property) : List String :=
  match Property.words32 p.payload with
  | [w0, w1, w2, _, w4, w5, w6, w7] =>
    propertyNoteHeader ++
      [longDec w0, longDec w1, longDec w2, asciiGnu, longHex w4, longDec w5, longDec w6, longDec w7]
  | _ => []

/-- `.ascii "GNU\000"`'s bytes are the payload's name word. -/
theorem gnuName_bytes : Property.le32 Property.gnuName = [0x47, 0x4e, 0x55, 0] := by decide

/-- **The printed words are exactly the payload** (as AArch64's `propertyNote_bytes`): the note
is the header and the eight words, the name as `.ascii` of its bytes and the others as `.long`,
and the words' little-endian bytes are `p.payload`. -/
theorem propertyNote_bytes (p : Property) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 : UInt32,
      Property.words32 p.payload = [w0, w1, w2, w3, w4, w5, w6, w7] ∧
      [w0, w1, w2, w3, w4, w5, w6, w7].flatMap Property.le32 = p.payload ∧
      w3 = Property.gnuName ∧
      propertyNote p = propertyNoteHeader ++
        [longDec w0, longDec w1, longDec w2, asciiGnu, longHex w4, longDec w5, longDec w6,
          longDec w7] := by
  have hw := Property.payload_words p
  refine ⟨_, _, _, _, _, _, _, _, hw, ?_, rfl, ?_⟩
  · rw [← hw]; exact Property.words32_le32 _ (by rw [Property.payload_length])
  · simp only [propertyNote, hw]

/-- **The CET note's text is unchanged** by the shared payload (milestone 21, step 21.1): the
lines of the note before it, written out. -/
theorem cetNote_text (shstk : Bool) :
    propertyNote ⟨featureAndType, cetMask shstk⟩ =
      [ "\t.section .note.gnu.property,\"a\",@note", "\t.p2align 3", "\t.long 4", "\t.long 16",
        "\t.long 5", "\t.ascii \"GNU\\000\"", "\t.long 0xc0000002", "\t.long 4",
        if shstk then "\t.long 3" else "\t.long 1", "\t.long 0" ] := by
  cases shstk <;> decide +kernel

/-- **The CET note's bytes are unchanged** by the shared payload: the 32 bytes the object writer
wrote before it (`n_namesz`, `n_descsz`, `n_type`, `"GNU\0"`, `pr_type`, `pr_datasz`, the mask,
padding). -/
theorem cetPayload_eq (shstk : Bool) :
    (⟨featureAndType, cetMask shstk⟩ : Property).payload =
      [4, 0, 0, 0, 16, 0, 0, 0, 5, 0, 0, 0, 0x47, 0x4e, 0x55, 0, 2, 0, 0, 0xc0, 4, 0, 0, 0,
        if shstk then 3 else 1, 0, 0, 0, 0, 0, 0, 0] := by
  cases shstk <;> decide

end X86

open X86 in
/-- x86-64 over Kraken's AST (whose `Instr` and `ConstExpr` live in the root namespace).
Reducible, so that `x86_64.Instr` is `Instr` to instance search and `simp`: a core fragment's
`prog : Kraken.Program x86_64.Instr x86_64.Const` is then an x86-64 `_root_.Program`. -/
@[reducible] def x86_64 : Arch where
  Instr := _root_.Instr
  Const := _root_.ConstExpr
  label := .label
  instrRefs := X86.instrRefs
  instrModRefs := X86.instrModRefs
  instrPltRefs := X86.instrPltRefs
  instrPlainRefs := X86.instrPlainRefs
  instrDiffs := X86.instrDiffs
  maxInstrSize := 15
  instrIssues := X86.instrIssues
  InstrFormOk := X86.InstrFormOk
  instrIssues_eq_nil_iff := X86.instrIssues_eq_nil_iff
  wordShape := X86.wordShape
  printInstr := X86.printInstr
  quotesInstrNames := true
  printWord := X86.printWord
  printCodeAlign := X86.codeAlign
  cfiOffsetAlign := 8
  cfiInitialCfaOffset := 8
  commentPrefix := "#"
  featureAndNote := some ⟨X86.featureAndType, X86.propertyNote⟩

/-- The property-note mask for the CET options `cet` (IBT) and `shstk` (SHSTK too): no note
without `cet`. The interface derives `featureAnd` from them (`X86Asm.print`, `objOptions`). -/
def X86.cetFeatureAnd (cet shstk : Bool) : Option UInt32 :=
  if cet then some (X86.cetMask shstk) else none

/-- **The printed note is the one before the shared payload** (milestone 21, step 21.1): under
the mask `cetFeatureAnd cet shstk`, the printer ends with the lines it printed for `cet` and
`shstk` before (the CET note under `cet`, nothing otherwise), whatever the other options. -/
theorem X86.noteLines_cet (opts : PrintOptions) (cet shstk : Bool) :
    Print.noteLines x86_64 { opts with featureAnd := X86.cetFeatureAnd cet shstk } =
      if cet then
        [ "\t.section .note.gnu.property,\"a\",@note", "\t.p2align 3", "\t.long 4",
          "\t.long 16", "\t.long 5", "\t.ascii \"GNU\\000\"", "\t.long 0xc0000002",
          "\t.long 4", if shstk then "\t.long 3" else "\t.long 1", "\t.long 0" ]
      else [] := by
  cases cet
  · rfl
  · exact X86.cetNote_text shstk

/-! The program layer's types over `x86_64`. The x86-64 code is written over these, so that
field notation finds the x86-64 functions on them (`p.checkLink` is `X86Asm.Program.checkLink`)
as well as the core's (`p.print` is `VerifiedAsm.Program.print`): Lean unfolds an `abbrev`
when it looks up a field. -/

/-- An x86-64 assembly program. -/
abbrev Program := VerifiedAsm.Program x86_64

/-- An item of an x86-64 section body. -/
abbrev Item := VerifiedAsm.Item x86_64

/-- An x86-64 section and its items. -/
abbrev Section := VerifiedAsm.Section x86_64

namespace Item

/-- `sym + offset` as an absolute data word of `bytes` (4 or 8) bytes (`.long`/`.quad`). -/
def symAbs (bytes : Nat) (sym : Kraken.Label) (offset : Int64) : Item :=
  .kraken (.word bytes (.add (.label sym) (.int64 offset)))

/-- `sym + offset - .` as a 32-bit PC-relative data word (`.long sym+offset-.`), relative to
the word's own address. -/
def symPcRel32 (sym : Kraken.Label) (offset : Int64) : Item :=
  .kraken (.word 4 (.sub (.add (.label sym) (.int64 offset)) .before_current_instruction))

/-- `sym@m + offset` as a data word: for the PC-relative modifiers a 4-byte word relative to
itself (`.long sym@GOTPCREL+offset`), for `@tpoff`/`@dtpoff` an absolute word of `bytes` (4 or
8) bytes. -/
def symModified (bytes : Nat) (m : SymModifier) (sym : Kraken.Label) (offset : Int64) :
    Item :=
  if m.pcRelative then
    .kraken (.word 4 (.sub (.add (.sym m sym) (.int64 offset)) .before_current_instruction))
  else .kraken (.word bytes (.add (.sym m sym) (.int64 offset)))

end Item

end X86Asm
