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
Labels that are not in the symbol table (`.L…`) are never preemptible.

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

* a reference to a preemptible symbol goes through `@GOTPCREL` or `@PLT` (or a TLS modifier),
  except an absolute 64-bit data word in a writable, non-TLS section (a symbolic dynamic
  relocation). This rejects direct PC-relative references and same-section `sym - .` words,
  which bind to the local definition (`preemptibleDirect`);
* a relocated field is at least 4 bytes wide (`narrowReference`); a PC-relative reference to a
  non-preemptible label in its own section is resolved by `as` and exempt;
* under `pie` and `pic`, absolute references (`R_X86_64_32`, `_32S`, `_64`, and the narrow ones)
  appear only as 64-bit data words in writable, non-TLS sections, where `R_X86_64_64` becomes a
  relative or symbolic dynamic relocation (`absoluteInPic`). In code and read-only data they
  would need text relocations (`-z text` rejects them), and narrower ones cannot hold a
  run-time address;
* `@tpoff` only on non-preemptible symbols and not in `pic`; `@gottpoff` not in `pic` unless
  initial-exec is allowed there (`tlsModel`);
* `@tlsgd` and `@tlsld` only in the sequences above (`tlsSequence`), which the linker may
  rewrite.

`@GOTPCREL` and `@PLT` are allowed everywhere (the structural checker restricts `@PLT` to
symbols whose PLT relocation `as` keeps). The structural checker (`Program.check`) is a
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

namespace CodeModel

/-- How a reference of kind `k` to a symbol that is (`pre`) or is not preemptible is emitted. -/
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
`inCode`: an instruction operand (rather than a data word). -/
structure Ref where
  sym : Kraken.Label
  mod : Option SymModifier
  field : Field
  inCode : Bool
  deriving DecidableEq, Repr, Inhabited

/-- `as` resolves a PC-relative reference to a non-preemptible label of its own section (`here`)
itself: no relocation. -/
def Ref.resolvedByAs (r : Ref) (pre here : Bool) : Bool :=
  match r.field with
  | .pcrel _ => here && !pre
  | .abs .. => false

namespace X86

/-- `t` with its addend dropped, as a label or a modified symbol. -/
def atomOf (t : ConstExpr) : Option (Kraken.Label × Option SymModifier) :=
  match labelAddend t, modAddend t with
  | some (l, _), _ => some (l, none)
  | none, some (m, l, _) => some (l, some m)
  | none, none => none

/-- The field of a non-PC-relative operand constant: displacements are signed 32 bits at a
64-bit address size and zero-extended at 32 bits; immediates of 64-bit operations are signed 32
bits, and the others their operand's width (`imm8`: 8 bits). -/
def ctxField (aw : Width) : Ctx → Field
  | .disp | .absMem => .abs 4 (aw == .W64)
  | .imm .W64 => .abs 4 true
  | .imm .W32 => .abs 4 false
  | .imm .W16 => .abs 2 false
  | .imm .W8 | .imm8 => .abs 1 false
  | .rip | .branch => .pcrel 4

/-- The reference of one operand constant, if it has one: label-free constants and label
differences (`l₁ - l₂`, resolved by `as` within a section) have none. -/
def ctxRef (aw : Width) : Ctx × ConstExpr → Option Ref
  | (c, e) =>
    if (constValue e).isSome then none else
    match c, e with
    | .rip, .sub t .after_current_instruction | .branch, .sub t .after_current_instruction =>
      (atomOf t).map fun (l, m) => { sym := l, mod := m, field := .pcrel 4, inCode := true }
    | _, .sub (.label _) (.label _) => none
    | c, e => (atomOf e).map fun (l, m) => { sym := l, mod := m, field := ctxField aw c, inCode := true }

/-- The references of an instruction. -/
def instrRefList (i : Instr) : List Ref :=
  let aw := match i with | .regular aw .. | .avx aw .. => aw
  let br := match i with
    | .regular _ _ (.jcc _ l) _ => [{ sym := l, mod := none, field := .pcrel 4, inCode := true }]
    | .regular _ _ (.jrcxz l) _ => [{ sym := l, mod := none, field := .pcrel 1, inCode := true }]
    | _ => []
  br ++ (instrConsts i).filterMap (ctxRef aw)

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

/-- The code-model error of one reference, if any (see the module documentation): `pre` is its
symbol's preemptibility, `here` whether the symbol is defined in the reference's section, and
`writable` whether that section is writable and not thread-local. -/
def refError? (cm : CodeModel) (iePic writable pre here : Bool) (r : Ref) : Option ErrorKind :=
  let l := r.sym
  -- An absolute 64-bit data word in writable data: a dynamic relocation is allowed there.
  let dynWord := r.field == .abs 8 false && !r.inCode && writable
  match r.mod with
  | none =>
    if pre then (if dynWord then none else some (.preemptibleDirect l))
    else if r.resolvedByAs pre here then none
    else if r.field.bytes < 4 then some (.narrowReference l)
    else if cm != .nonPic && r.field.isAbs && !dynWord then some (.absoluteInPic l)
    else none
  | some .tpoff => if pre || cm == .pic then some (.tlsModel l "tpoff") else none
  | some .gottpoff => if cm == .pic && !iePic then some (.tlsModel l "gottpoff") else none
  | some .tlsgd | some .tlsld => if r.inCode then none else some (.tlsSequence l)
  | some .got | some .plt | some .dtpoff => none

/-- The code-model errors of one reference in section `sec`, at `pos`. -/
def refErrors (cm : CodeModel) (iePic : Bool) (pos : Pos) (sec : SectionName) (pre here : Bool)
    (r : Ref) : List CheckError :=
  (refError? cm iePic (sec.flags.write && !sec.isTls) pre here r).toList.map (⟨pos, ·⟩)

end Check

open Check in
/-- The code-model errors of a program under `cm` (see the module documentation); `iePic`
allows initial-exec TLS in shared libraries. Independent of `Program.check`, which should also
hold. -/
def Program.checkCodeModel (p : Program x86_64) (cm : CodeModel) (iePic : Bool := false) :
    List CheckError :=
  let defs := (labelDefs p).1
  let pre := cm.preemptibleName p.symbols
  p.sections.zipIdx.flatMap fun (s, si) =>
    let arr := s.items.toArray
    s.items.zipIdx.flatMap fun (it, ii) =>
      let pos := Pos.item si ii
      let here (l : Kraken.Label) := defs[l]?.any (·.sec == s.name)
      let refs := match it with
        | .kraken (.instr i) => X86.instrRefList i
        | .kraken (.word n e) => (X86.wordRef n e).toList
        | _ => []
      refs.flatMap fun r =>
        refErrors cm iePic pos s.name (pre r.sym) (here r.sym) r ++
        match r.mod with
        | some m@(.tlsgd) | some m@(.tlsld) =>
          if r.inCode && !X86.tlsSequenceAt arr ii m then [⟨pos, .tlsSequence r.sym⟩] else []
        | _ => []

/-- `checkCodeModel` finds nothing. -/
def Program.codeModelOk (p : Program x86_64) (cm : CodeModel) (iePic : Bool := false) : Bool :=
  (p.checkCodeModel cm iePic).isEmpty

end LeanX86Asm
