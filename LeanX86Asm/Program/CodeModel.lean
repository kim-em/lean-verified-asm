/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Program.X86
public import LeanX86Asm.Program.Check

/-!
# Code models

How references to symbols are emitted under each code model (`CodeModel`: `nonPic`, `pie`,
`pic`, all with the small address-size model), and the checker rules that enforce it.

**Access.** A reference has a kind (`RefKind`: the address of data, a load of data, a call, the
address of a function) and a symbol, which is *preemptible* or not (`Symbol.preemptible`: a
definition elsewhere may take its place at link or load time). `CodeModel.access` picks how the
reference reaches it:

| reference          | preemptible     | not preemptible, `nonPic` | not preemptible, `pie`/`pic` |
|--------------------|-----------------|---------------------------|------------------------------|
| data or function address | GOT: `movq s@GOTPCREL(%rip), %r` | absolute: `movq $s, %r` | PC-relative: `leaq s(%rip), %r` |
| data load          | GOT, then `movq (%r), %r` | absolute: `movq s, %r` | PC-relative: `movq s(%rip), %r` |
| call               | PLT: `call s@PLT` | direct: `call s`         | direct: `call s`             |

Preemptible symbols go through the GOT and PLT under every code model, including `nonPic`:
unlike GCC's position-dependent code, nothing relies on copy relocations or canonical PLT
entries, so every reference to a symbol binds to the same (possibly interposed) definition.
Labels that are not in the symbol table (`.L…`) are never preemptible. An undefined weak symbol
(`Symbol.nullable`) may resolve to 0, which no direct reference can reach, so it is treated like
a preemptible one: the emitters take `pre := CodeModel.indirectName` (preemptible or nullable).

**Thread-local access** (`CodeModel.tlsModel`). Local-exec for non-preemptible symbols in
executables (`nonPic`, `pie`); initial-exec for preemptible ones in executables, and in shared
libraries only with the explicit opt-in (it needs static TLS space); otherwise general-dynamic
(preemptible) or local-dynamic (not), which call `__tls_get_addr` with the instruction padding
the psABI prescribes for linker relaxation. The address ends up in a register:

* local-exec: `movq %fs:0, %r; leaq s@tpoff(%r), %r`;
* initial-exec: `movq %fs:0, %r; addq s@gottpoff(%rip), %r`;
* general-dynamic: `.byte 0x66; leaq s@tlsgd(%rip), %rdi; .byte 0x66, 0x66, 0x48;
  call __tls_get_addr@PLT`, result in `%rax`;
* local-dynamic: `leaq s@tlsld(%rip), %rdi; call __tls_get_addr@PLT;
  leaq s@dtpoff(%rax), %rax`.

The dynamic models are calls: they clobber the caller-saved registers and need an aligned
stack, and the program must declare `__tls_get_addr` (undefined, global, `function`).

**Checker rules** (`Program.checkCodeModel`). Every relocated reference of an instruction or a
data word (`Ref`) is classified by its field; the rules are:

* a reference to an indirect (preemptible or nullable) symbol goes through `@GOTPCREL` or `@PLT`
  (or a TLS modifier), except an absolute 64-bit data word in a writable, non-TLS section (a
  symbolic dynamic relocation). This rejects direct PC-relative references, same-section
  `sym - .` words and label differences `sym - .Lx` (whatever `.Lx` labels), which `as` resolves
  against the local definition (`preemptibleDirect`, `nullableDirect`);
* a relocated field is at least 4 bytes wide (`narrowReference`); exempt are the references
  `as` resolves itself (`Ref.resolvedByAs`): PC-relative ones to a direct label of their own
  section, which in an instruction must not be a global or weak symbol (`as` keeps a
  relocation against those, e.g. `R_X86_64_PC8` for a `jrcxz`);
* no folded same-section `w - .` word or difference `w - .Lx` for a weak `w`, which a strong
  definition elsewhere may replace at static link time (`replaceableFolded`);
* no symbolic `(%eip)` operand under `pie` and `pic`: the address is truncated to 32 bits
  (`eipReference`);
* under `pie` and `pic`, absolute references (`R_X86_64_32`, `_32S`, `_64`, and the narrow ones)
  appear only as 64-bit data words in writable, non-TLS sections, where `R_X86_64_64` becomes a
  relative or symbolic dynamic relocation (`absoluteInPic`). In code and read-only data they
  would need text relocations (`-z text` rejects them), and narrower ones cannot hold a
  run-time address;
* `@tpoff` only on non-preemptible symbols and not in `pic`; `@gottpoff` not in `pic` unless
  initial-exec is allowed there, and never for an undefined weak symbol (it needs a static TLS
  allocation); `@tlsld` and `@dtpoff` only on non-preemptible symbols (the local-dynamic
  sequence finds the unit's own module, not an interposed definition), and `@dtpoff` in code
  only in `pic` (an executable's `ld` rewrites it to the thread-pointer offset) (`tlsModel`);
* `@gottpoff` only in `movq`/`addq s@gottpoff(%rip), %r64`, the forms the linker can relax to
  local-exec in an executable (`gottpoffForm`);
* `@tlsgd` and `@tlsld` only in the sequences above (`tlsSequence`), which the linker may
  rewrite;
* `@PLT` only as the target of a direct `call` or `jmp` (`pltOutsideBranch`):
  `leaq s@PLT(%rip)` is the PLT entry's address, not the function's; and without addend
  (`pltAddend`: `s@PLT+1` jumps into the stub).

`@GOTPCREL` is allowed everywhere. The rules are about references as written; the relocations
actually emitted are checked against the same code model by `Program.checkLink`
(`LeanX86Asm.Link.Relocs`). The structural checker (`Program.check`) is a
separate pass; these rules assume it holds.
-/

@[expose] public section

namespace LeanX86Asm

/-- Kraken code: directives over Kraken's x86-64 instructions and constants. -/
abbrev Code := List (Kraken.Directive _root_.Instr _root_.ConstExpr)

/-- What a reference to a symbol does. -/
inductive RefKind where
  /-- Put the address of a data symbol in a register. -/
  | dataAddr
  /-- Load 64 bits from a data symbol into a register. -/
  | dataLoad
  /-- Call a function. -/
  | call
  /-- Put the address of a function in a register. -/
  | funcAddr
  deriving DecidableEq, Repr, Inhabited

/-- How a reference reaches its symbol. -/
inductive Access where
  /-- An absolute address in the instruction (`R_X86_64_32S`). -/
  | abs
  /-- Relative to the instruction (`R_X86_64_PC32`; a direct call for `call`). -/
  | pcrel
  /-- Through the symbol's GOT slot (`R_X86_64_GOTPCREL` and relaxable variants). -/
  | got
  /-- Through the PLT (`R_X86_64_PLT32`). -/
  | plt
  deriving DecidableEq, Repr, Inhabited

/-- The thread-local storage access models of the psABI's TLS supplement. -/
inductive TlsModel where
  | localExec | initialExec | localDynamic | generalDynamic
  deriving DecidableEq, Repr, Inhabited

/-- Whether `l` is preemptible under `cm` given the symbol table: a symbol by
`Symbol.preemptible`; a name not in the table (a local label) is not. -/
def CodeModel.preemptibleName (cm : CodeModel) (syms : List Symbol) (l : Kraken.Label) : Bool :=
  match syms.find? (·.name == l) with
  | some s => s.preemptible cm
  | none => false

/-- A symbol that may stay undefined at run time, with address zero: an undefined weak symbol.
(With default visibility it is also preemptible.) -/
def Symbol.nullable (s : Symbol) : Bool := s.binding == .weak && !s.definedHere

/-- Whether `l` is nullable (`Symbol.nullable`) given the symbol table. -/
def nullableName (syms : List Symbol) (l : Kraken.Label) : Bool :=
  match syms.find? (·.name == l) with
  | some s => s.nullable
  | none => false

/-- Whether references to `l` must be indirect (through the GOT or PLT): `l` is preemptible, or
nullable (a direct PC-relative or absolute reference to an absent symbol does not link, and
a GOT slot holds zero). This is the `pre` the emitters take. -/
def CodeModel.indirectName (cm : CodeModel) (syms : List Symbol) (l : Kraken.Label) : Bool :=
  cm.preemptibleName syms l || nullableName syms l

/-- Whether `l` is a global or weak symbol of the table. -/
def globalName (syms : List Symbol) (l : Kraken.Label) : Bool :=
  match syms.find? (·.name == l) with
  | some s => s.binding != .local
  | none => false

/-- Whether `l` is a weak symbol of the table. -/
def weakName (syms : List Symbol) (l : Kraken.Label) : Bool :=
  match syms.find? (·.name == l) with
  | some s => s.binding == .weak
  | none => false

namespace CodeModel

/-- How a reference of kind `k` to a symbol that needs (`pre`, see `CodeModel.indirectName`) or
does not need indirect access is emitted. -/
def access (cm : CodeModel) (pre : Bool) : RefKind → Access
  | .call => if pre then .plt else .pcrel
  | .dataAddr | .dataLoad | .funcAddr =>
    if pre then .got else if cm == .nonPic then .abs else .pcrel

/-- The TLS model for a symbol that is (`pre`) or is not preemptible. `iePic` allows
initial-exec in shared libraries. -/
def tlsModel (cm : CodeModel) (pre : Bool) (iePic : Bool := false) : TlsModel :=
  match cm with
  | .pic => if iePic then .initialExec else if pre then .generalDynamic else .localDynamic
  | .nonPic | .pie => if pre then .initialExec else .localExec

end CodeModel

namespace Emit

/-- `t(%rip)`: the displacement is `t` minus the end of the instruction. -/
def ripRel (t : ConstExpr) : AddrExpr :=
  { base := some .rip, idx := none, disp := .sub t .after_current_instruction, seg := none }

/-- `t`, an absolute address. -/
def absAt (t : ConstExpr) : AddrExpr := { base := none, idx := none, disp := t, seg := none }

/-- `d(%r)`. -/
def regAt (r : Reg64) (d : ConstExpr := .int64 0) : AddrExpr :=
  { base := some (.reg r), idx := none, disp := d, seg := none }

/-- `%fs:0`: the thread pointer's self-pointer (the TCB's first word). -/
def fsZero : AddrExpr := { base := none, idx := none, disp := .int64 0, seg := some .fs }

def ins (op : Operation .W64) : Kraken.Directive _root_.Instr _root_.ConstExpr :=
  .instr (.regular .W64 .W64 op false)

/-- `movq src, %dst`. -/
def movq (dst : Reg64) (src : Operand .W64) := ins (.mov (.reg (.low dst .W64)) src)

/-- `leaq a, %dst`. -/
def leaq (dst : Reg64) (a : AddrExpr) := ins (.lea (.low dst .W64) a)

/-- `addq src, %dst`. -/
def addq (dst : Reg64) (src : Operand .W64) := ins (.add (.reg (.low dst .W64)) src)

/-- `call t`. -/
def callq (t : ConstExpr) := ins (.call (.rel (.sub t .after_current_instruction)) false)

/-- The address of `sym` in `dst`. -/
def addrSeq (a : Access) (sym : Kraken.Label) (dst : Reg64) : Code :=
  match a with
  | .abs => [movq dst (.imm (.label sym))]
  | .pcrel => [leaq dst (ripRel (.label sym))]
  | .got | .plt => [movq dst (.regOrMem (.mem (ripRel (.sym .got sym))))]

/-- 64 bits at `sym`, in `dst`. -/
def loadSeq (a : Access) (sym : Kraken.Label) (dst : Reg64) : Code :=
  match a with
  | .abs => [movq dst (.regOrMem (.mem (absAt (.label sym))))]
  | .pcrel => [movq dst (.regOrMem (.mem (ripRel (.label sym))))]
  | .got | .plt =>
    [movq dst (.regOrMem (.mem (ripRel (.sym .got sym)))), movq dst (.regOrMem (.mem (regAt dst)))]

/-- A call to `sym`. -/
def callSeq (a : Access) (sym : Kraken.Label) : Code :=
  match a with
  | .plt => [callq (.sym .plt sym)]
  | _ => [callq (.label sym)]

/-- `__tls_get_addr`, which the dynamic TLS models call. -/
def tlsGetAddr : Kraken.Label := "__tls_get_addr"

/-- The call to `__tls_get_addr` of the dynamic TLS sequences. -/
def tlsCall : Kraken.Directive _root_.Instr _root_.ConstExpr := callq (.sym .plt tlsGetAddr)

/-- `leaq sym@m(%rip), %rdi`: the argument of `__tls_get_addr`. -/
def tlsArg (m : SymModifier) (sym : Kraken.Label) := leaq .rdi (ripRel (.sym m sym))

/-- The general-dynamic padding before and after `leaq sym@tlsgd(%rip), %rdi`: `data16`, and
`data16 data16 rex64` on the call, so the sequence is 16 bytes. -/
def gdPrefix : ByteArray := ⟨#[0x66]⟩
def gdInfix : ByteArray := ⟨#[0x66, 0x66, 0x48]⟩

/-- The address of the thread-local `sym` under model `m`, in `dst` (the dynamic models leave
it in `%rax`, ignoring `dst`). -/
def tlsAddrSeq (m : TlsModel) (sym : Kraken.Label) (dst : Reg64) : Code :=
  match m with
  | .localExec => [movq dst (.regOrMem (.mem fsZero)), leaq dst (regAt dst (.sym .tpoff sym))]
  | .initialExec =>
    [movq dst (.regOrMem (.mem fsZero)), addq dst (.regOrMem (.mem (ripRel (.sym .gottpoff sym))))]
  | .generalDynamic =>
    [.byteArray gdPrefix, tlsArg .tlsgd sym, .byteArray gdInfix, tlsCall]
  | .localDynamic => [tlsArg .tlsld sym, tlsCall, leaq .rax (regAt .rax (.sym .dtpoff sym))]

/-- Where `tlsAddrSeq` leaves the address. -/
def tlsResult (m : TlsModel) (dst : Reg64) : Reg64 :=
  match m with
  | .localExec | .initialExec => dst
  | .generalDynamic | .localDynamic => .rax

/-- Program items. -/
def items (c : Code) : List (Item x86_64) := c.map .kraken

end Emit

namespace CodeModel

open Emit

/-- The address of the data symbol `sym` in `dst`, for a symbol that is (`pre`) or is not
preemptible. -/
def dataAddr (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst : Reg64) : Code :=
  addrSeq (cm.access pre .dataAddr) sym dst

/-- 64 bits at the data symbol `sym` in `dst`. -/
def dataLoad (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst : Reg64) : Code :=
  loadSeq (cm.access pre .dataLoad) sym dst

/-- A call to `sym`. -/
def call (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) : Code :=
  callSeq (cm.access pre .call) sym

/-- The address of the function `sym` in `dst`. -/
def funcAddr (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst : Reg64) : Code :=
  addrSeq (cm.access pre .funcAddr) sym dst

/-- The address of the thread-local `sym` (in `Emit.tlsResult`). -/
def tlsAddr (cm : CodeModel) (pre : Bool) (sym : Kraken.Label) (dst : Reg64)
    (iePic : Bool := false) : Code :=
  tlsAddrSeq (cm.tlsModel pre iePic) sym dst

end CodeModel

/-! ## Relocated references -/

/-- The field a reference is stored in: an absolute field of `bytes` bytes, sign-extended to 64
bits or not, or a PC-relative one. -/
inductive Field where
  | abs (bytes : Nat) (signed : Bool)
  | pcrel (bytes : Nat)
  deriving DecidableEq, Repr, Inhabited

def Field.bytes : Field → Nat
  | .abs n _ | .pcrel n => n

def Field.isAbs : Field → Bool
  | .abs .. => true
  | .pcrel _ => false

/-- A reference to a symbol that may need a relocation: the symbol, its modifier, and the field.
`inCode`: an instruction operand (rather than a data word); `branch`: a direct branch target. -/
structure Ref where
  sym : Kraken.Label
  mod : Option SymModifier
  field : Field
  inCode : Bool
  branch : Bool := false
  /-- The addend (`sym + addend`). -/
  addend : Int := 0
  /-- A `(%eip)` operand: PC-relative at a 32-bit address size, so the address is truncated
  to 32 bits. -/
  eip : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- What the checker knows of a reference's symbol: it needs indirect access (preemptible or
nullable), it is nullable, it is defined in the reference's section, it is a global or weak
symbol. -/
structure SymInfo where
  pre : Bool
  nullable : Bool
  here : Bool
  global : Bool
  /-- A weak symbol: a definition here may be replaced at static link time by a strong one. -/
  weak : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- `as` resolves a reference itself, with no relocation: a PC-relative one to a label of its
own section, which for an instruction must not be a global or weak symbol (`as` keeps a
relocation against those, even in the same section; a data word `sym - .` it resolves). -/
def Ref.resolvedByAs (r : Ref) (si : SymInfo) : Bool :=
  match r.field with
  | .pcrel _ => si.here && !si.pre && !si.weak && !(r.inCode && si.global)
  | .abs .. => false

namespace X86

/-- `t` as a label or a modified symbol, and its addend. -/
def atomOf (t : ConstExpr) : Option (Kraken.Label × Option SymModifier × Int) :=
  match labelAddend t, modAddend t with
  | some (l, a), _ => some (l, none, a)
  | none, some (m, l, a) => some (l, some m, a)
  | none, none => none

/-- A `lea` into a 16- or 32-bit register: it keeps only the low bits of the address, so `as`
emits its displacement as an unsigned field (`R_X86_64_32`, as for `X86.fieldIssues`). -/
def isNarrowLea : Instr → Bool
  | .regular _ .W16 (.lea ..) _ | .regular _ .W32 (.lea ..) _ => true
  | _ => false

/-- The field of a non-PC-relative operand constant: displacements are signed 32 bits at a
64-bit address size (except in a `lea` into a 16- or 32-bit register, `narrow`) and
zero-extended otherwise; immediates of 64-bit operations are signed 32 bits, and the others
their operand's width (`imm8`: 8 bits). -/
def ctxField (aw : Width) (narrow : Bool := false) : Ctx → Field
  | .disp | .absMem => .abs 4 (aw == .W64 && !narrow)
  | .imm .W64 => .abs 4 true
  | .imm .W32 => .abs 4 false
  | .imm .W16 => .abs 2 false
  | .imm .W8 | .imm8 => .abs 1 false
  | .rip | .branch => .pcrel 4

/-- The reference of one operand constant, if it has one: label-free constants and label
differences (`l₁ - l₂`, resolved by `as` within a section) have none. -/
def ctxRef (aw : Width) (narrow : Bool := false) : Ctx × ConstExpr → Option Ref
  | (c, e) =>
    if (constValue e).isSome then none else
    match c, e with
    | .rip, .sub t .after_current_instruction | .branch, .sub t .after_current_instruction =>
      (atomOf t).map fun (l, m, a) =>
        { sym := l, mod := m, field := .pcrel 4, inCode := true, branch := c == .branch,
          addend := a, eip := c == .rip && aw != .W64 }
    | _, .sub (.label _) (.label _) => none
    | c, e => (atomOf e).map fun (l, m, a) =>
      { sym := l, mod := m, field := ctxField aw narrow c, inCode := true, addend := a }

/-- The references of an instruction. -/
def instrRefList (i : Instr) : List Ref :=
  let aw := match i with | .regular aw .. | .avx aw .. => aw
  let br := match i with
    | .regular _ _ (.jcc _ l) _ =>
      [{ sym := l, mod := none, field := .pcrel 4, inCode := true, branch := true }]
    | .regular _ _ (.jrcxz l) _ =>
      [{ sym := l, mod := none, field := .pcrel 1, inCode := true, branch := true }]
    | _ => []
  br ++ (instrConsts i).filterMap (ctxRef aw (isNarrowLea i))

/-- The reference of a data word of `n` bytes, if it has one (by `wordShape`). -/
def wordRef (n : Nat) (e : ConstExpr) : Option Ref :=
  match wordShape n e with
  | some (.abs l _) => some { sym := l, mod := none, field := .abs n false, inCode := false }
  | some (.pcRel l _) => some { sym := l, mod := none, field := .pcrel n, inCode := false }
  | some (.modified _ _ l _) =>
    let x := match e with | .sub x .before_current_instruction => x | x => x
    (modAddend x).map fun (m, _, _) =>
      { sym := l, mod := some m, field := if m.pcRelative then .pcrel 4 else .abs n true,
        inCode := false }
  | _ => none

/-- The initial-exec forms GNU `ld` can relax to local-exec (psABI TLS supplement):
`movq sym@gottpoff(%rip), %r` and `addq sym@gottpoff(%rip), %r` into a 64-bit register, at a
64-bit address size, without addend. -/
def isIeForm (i : Instr) : Bool :=
  let ie (a : AddrExpr) : Bool := match a with
    | { base := some .rip, idx := none, disp := .sub (.sym .gottpoff _) .after_current_instruction,
        seg := none } => true
    | _ => false
  match i with
  | .regular .W64 .W64 (.mov (.reg (.low _ .W64)) (.regOrMem (.mem a))) false => ie a
  | .regular .W64 .W64 (.add (.reg (.low _ .W64)) (.regOrMem (.mem a))) false => ie a
  | _ => false

/-- Whether `d` is `leaq sym@m(%rip), %rdi` for some `sym` (the argument of `__tls_get_addr`). -/
def isTlsArg (m : SymModifier) (d : Kraken.Directive _root_.Instr _root_.ConstExpr) : Bool :=
  match d with
  | .instr (.regular .W64 .W64 (.lea (.low .rdi .W64)
      { base := some .rip, idx := none, disp := .sub (.sym m' _) .after_current_instruction,
        seg := none }) false) => m' == m
  | _ => false

/-- Whether the items from index `i` of a section body are part of a dynamic TLS sequence in
which index `i` is the `leaq` (see the module documentation). -/
def tlsSequenceAt (items : Array (Item x86_64)) (i : Nat) (m : SymModifier) : Bool :=
  let get (j : Nat) : Option (Kraken.Directive _root_.Instr _root_.ConstExpr) :=
    match items[j]? with | some (.kraken d) => some d | _ => none
  match m with
  | .tlsgd =>
    i ≥ 1 && get (i - 1) == some (.byteArray Emit.gdPrefix) && (get i).any (isTlsArg .tlsgd) &&
      get (i + 1) == some (.byteArray Emit.gdInfix) && get (i + 2) == some Emit.tlsCall
  | .tlsld => (get i).any (isTlsArg .tlsld) && get (i + 1) == some Emit.tlsCall
  | _ => true

end X86

/-! ## The checker -/

namespace Check

/-- The code-model error of one reference, if any (see the module documentation): `si`
describes its symbol, and `writable` says whether its section is writable and not thread-local. -/
def refError? (cm : CodeModel) (iePic writable : Bool) (si : SymInfo) (r : Ref) :
    Option ErrorKind :=
  let l := r.sym
  -- An absolute 64-bit data word in writable data: a dynamic relocation is allowed there.
  let dynWord := r.field == .abs 8 false && !r.inCode && writable
  if r.eip && cm != .nonPic then some (.eipReference l) else
  match r.mod with
  | none =>
    if si.pre then
      if dynWord then none
      else some (if si.nullable then .nullableDirect l else .preemptibleDirect l)
    -- `as` folds a same-section `w - .` word even for a weak `w`, which a strong definition
    -- elsewhere may replace at static link time.
    else if !r.inCode && r.field matches .pcrel _ && si.here && si.weak then
      some (.replaceableFolded l)
    else if r.resolvedByAs si then none
    else if r.field.bytes < 4 then some (.narrowReference l)
    else if cm != .nonPic && r.field.isAbs && !dynWord then some (.absoluteInPic l)
    else none
  | some .tpoff => if si.pre || cm == .pic then some (.tlsModel l "tpoff") else none
  | some .gottpoff =>
    -- Initial-exec needs a real static TLS allocation: not for a possibly absent weak symbol.
    if (cm == .pic && !iePic) || si.nullable then some (.tlsModel l "gottpoff")
    else if !r.inCode then some (.gottpoffForm l) else none
  | some .tlsgd => if r.inCode then none else some (.tlsSequence l)
  | some .tlsld =>
    if si.pre then some (.tlsModel l "tlsld")
    else if r.inCode then none else some (.tlsSequence l)
  | some .dtpoff =>
    -- In an executable `ld` rewrites `@dtpoff` in code to the offset from the thread pointer.
    if si.pre || (r.inCode && cm != .pic) then some (.tlsModel l "dtpoff") else none
  | some .plt =>
    if !r.branch then some (.pltOutsideBranch l)
    else if r.addend != 0 then some (.pltAddend l) else none
  | some .got => none

/-- The code-model errors of one reference in section `sec`, at `pos`. -/
def refErrors (cm : CodeModel) (iePic : Bool) (pos : Pos) (sec : SectionName) (si : SymInfo)
    (r : Ref) : List CheckError :=
  (refError? cm iePic (sec.flags.write && !sec.isTls) si r).toList.map (⟨pos, ·⟩)

end Check

/-- What the checker knows of `l` for a reference in section `sec`, given the label definitions
and the symbol table. -/
def SymInfo.of (defs : Std.HashMap String Check.LabelDef) (syms : List Symbol) (cm : CodeModel)
    (sec : SectionName) (l : Kraken.Label) : SymInfo :=
  { pre := cm.indirectName syms l, nullable := nullableName syms l,
    here := defs[l]?.any (·.sec == sec), global := globalName syms l, weak := weakName syms l }

/-- What the checker knows of `l` for a reference in section `sec` of `p` under `cm`. -/
def Program.symInfo (p : Program x86_64) (cm : CodeModel) (sec : SectionName) (l : Kraken.Label) :
    SymInfo :=
  SymInfo.of (Check.labelDefs p).1 p.symbols cm sec l

open Check in
/-- The code-model errors of a program under `cm` (see the module documentation); `iePic`
allows initial-exec TLS in shared libraries. Independent of `Program.check`, which should also
hold. -/
def Program.checkCodeModel (p : Program x86_64) (cm : CodeModel) (iePic : Bool := false) :
    List CheckError :=
  let defs := (labelDefs p).1
  p.sections.zipIdx.flatMap fun (s, si) =>
    let arr := s.items.toArray
    s.items.zipIdx.flatMap fun (it, ii) =>
      let pos := Pos.item si ii
      let info := SymInfo.of defs p.symbols cm s.name
      let refs : List Ref := match it with
        | .kraken (.instr i) => X86.instrRefList i
        | .kraken (.word n e) => (X86.wordRef n e).toList
        | _ => []
      -- `a - b` locates `a` relative to `b`: `as` computes it from `a`'s local definition.
      let diffs : List Kraken.Label := match it with
        | .kraken (.instr i) => (X86.instrDiffs i).map fun (a, _) => a
        | .kraken (.word n e) => match X86.wordShape n e with
          | some (.diff a _) => [a]
          | _ => []
        | _ => []
      let ieForm : List CheckError := match it with
        | .kraken (.instr i) =>
          if refs.any (·.mod == some .gottpoff) && !X86.isIeForm i then
            refs.filterMap fun r =>
              if r.mod == some .gottpoff then some ⟨pos, .gottpoffForm r.sym⟩ else none
          else []
        | _ => []
      (refs.flatMap fun r =>
        refErrors cm iePic pos s.name (info r.sym) r ++
        match r.mod with
        | some m@(.tlsgd) | some m@(.tlsld) =>
          if r.inCode && !X86.tlsSequenceAt arr ii m then [⟨pos, .tlsSequence r.sym⟩] else []
        | _ => []) ++
      ieForm ++
      diffs.filterMap fun a =>
        if (info a).pre then
          some ⟨pos, if (info a).nullable then .nullableDirect a else .preemptibleDirect a⟩
        else if (info a).weak then some ⟨pos, .replaceableFolded a⟩
        else none

/-- `checkCodeModel` finds nothing. -/
def Program.codeModelOk (p : Program x86_64) (cm : CodeModel) (iePic : Bool := false) : Bool :=
  (p.checkCodeModel cm iePic).isEmpty

end LeanX86Asm
