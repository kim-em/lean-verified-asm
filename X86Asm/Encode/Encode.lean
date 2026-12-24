/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Encode.NormInstr
public import X86Asm.Encode.Format

/-!
# Encoding normalised instructions

`encodeNorm : BranchSize → NormInstr Value → Except EncodeError Encoding`, written from the
opcode tables of the Intel SDM, Vol. 2 (chapters 3–4 and appendix A) and the ModRM/SIB tables of
Vol. 2A, §2.1.5 and §2.2.1. `docs/ENCODING.md` lists the forms, the canonical choice made for
each, and the alternatives.

`encodeNorm` accepts only canonical `NormInstr`s (see `X86Asm.Encode.NormInstr`), so that the
decoder can invert it: non-canonical sizes, operand orders, prefixes and immediate
representations are rejected rather than silently normalised. `X86Asm.Encode.lower`
produces canonical instructions from Kraken's.
-/

@[expose] public section

namespace X86Asm.Encode

/-- The form of a branch to a label or a relative target: `short` (`rel8`) or `near`
(`rel32`). `call` is always near and `jrcxz` always short. -/
inductive BranchSize where
  | short
  | near
  deriving DecidableEq, Repr, Inhabited

/-! ## Operand helpers -/

/-- The contents of the ModRM `reg` field: an opcode extension or a register number (bit 3
goes to `REX.R`). -/
structure RegField where
  num : Nat
  needsRex : Bool := false
  highByte : Bool := false
  deriving Repr

def RegField.digit (n : Nat) : RegField := { num := n }

def RegField.ofReg (r : RegW) : RegField :=
  let i := regInfo r.reg
  { num := i.num, needsRex := i.needsRex, highByte := i.highByte }

/-- An encoded r/m operand: ModRM `mod` and `rm`, SIB, displacement, the `REX.X`/`REX.B` bits,
REX constraints of a byte register, and the segment override. -/
structure RmEnc where
  md : Nat
  rm : Nat
  sib : Option Sib := none
  disp : Field := .none
  rexX : Bool := false
  rexB : Bool := false
  needsRex : Bool := false
  highByte : Bool := false
  seg : Option Segment := none
  deriving Repr

def _root_.Width.scaleBits : Width → Nat
  | .W8 => 0 | .W16 => 1 | .W32 => 2 | .W64 => 3

/-- Whether a value is a constant in `[lo, hi]`. -/
def Value.constIn (lo hi : Int) : Value → Bool
  | .const v => lo ≤ v && v ≤ hi
  | .sym .. => false

def Value.fitsI8 (v : Value) : Bool := v.constIn (-128) 127

/-- The field of a symbol reference: of `bytes` bytes, PC-relative when anchored, with
`R_X86_64_32S` rather than `R_X86_64_32` when `sx`, and with the kind of its modifier (see
`RelocKind.withModifier`). -/
def symField (bytes : Nat) (sx : Bool) (s : Kraken.Label) (k : Int) (a : Option Anchor)
    (m : Option SymModifier) : Except EncodeError Field :=
  let base := RelocKind.ofField bytes a.isSome sx
  match base.withModifier m, m with
  | some kind, _ => .ok (.sym kind s k a)
  | none, some m => .error (.modifierField m s!"a field of kind {base.elfName}")
  | none, none => .ok (.sym base s k a)

/-- A 32-bit displacement field. A symbol gets `R_X86_64_32S` when `sx` (the processor
sign-extends the displacement to a 64-bit address) and `R_X86_64_32` otherwise. -/
def disp32 (sx : Bool) : Value → Except EncodeError Field
  | .const v =>
    if -2 ^ 31 ≤ v ∧ v < 2 ^ 31 then .ok (.const 4 v) else .error (.dispOutOfRange v)
  | .sym s k a m => symField 4 sx s k a m

/-- The ModRM `mod` field and the displacement of a memory operand with base register `b`
(SDM Vol. 2A, Table 2-2): none for the constant 0 (but an 8-bit 0 for base `%rbp`/`%r13`, whose
`mod = 00` encodings mean something else), 8 bits for a constant in `[-128, 127]`, else 32 bits. -/
def baseDisp (sx : Bool) (b : Reg64) (v : Value) : Except EncodeError (Nat × Field) :=
  match v with
  | .const 0 => if b.num % 8 = 5 then pure (1, Field.const 1 0) else pure (0, Field.none)
  | .const c =>
    if -128 ≤ c ∧ c ≤ 127 then pure (1, Field.const 1 c)
    else do pure (2, ← disp32 sx v)
  | v => do pure (2, ← disp32 sx v)

/-- Encode a memory operand (SDM Vol. 2A, Tables 2-2 and 2-3, and §2.2.1.6 for RIP-relative
addressing). The displacement is omitted when it is the constant 0 and the base is not
`%rbp`/`%r13`, is 8 bits when it is a constant in `[-128, 127]`, and is 32 bits otherwise.
`sx` selects the relocation of a symbolic displacement (see `disp32`).

A `@GOTPCREL` displacement with an `%fs:` or `%gs:` override is rejected (unsupported, though
GNU `as` accepts it), on every instruction and with every addend: a linker may relax a GOT
reference, depending on the instruction and the addend, into one that uses the symbol's address
directly (GNU `ld`, as a black box, rewrites such a load to an immediate move or a `lea`), and
the segment override would then be lost. Compiler output doesn't need the combination.

`encodeMemBody` is the encoding proper, without that check (split out for the inverse proof). -/
def encodeMemBody (sx : Bool) (m : Mem Value) : Except EncodeError RmEnc := do
  match m.base, m.index with
  | some .rip, some _ => .error .ripWithIndex
  | some .rip, none => return { md := 0, rm := 5, disp := ← disp32 sx m.disp, seg := m.seg }
  | none, none =>
    return { md := 0, rm := 4, sib := some ⟨0, 4, 5⟩, disp := ← disp32 sx m.disp, seg := m.seg }
  | none, some ⟨r, s⟩ =>
    if r = .rsp then .error .rspIndex else
    return { md := 0, rm := 4, sib := some ⟨s.scaleBits, r.num % 8, 5⟩,
             disp := ← disp32 sx m.disp, rexX := 8 ≤ r.num, seg := m.seg }
  | some (.reg b), idx =>
    let (md, disp) ← baseDisp sx b m.disp
    match idx with
    | none =>
      if b.num % 8 = 4 then
        return { md, rm := 4, sib := some ⟨0, 4, 4⟩, disp, rexB := 8 ≤ b.num, seg := m.seg }
      else return { md, rm := b.num % 8, disp, rexB := 8 ≤ b.num, seg := m.seg }
    | some ⟨r, s⟩ =>
      if r = .rsp then .error .rspIndex else
      return { md, rm := 4, sib := some ⟨s.scaleBits, r.num % 8, b.num % 8⟩, disp,
               rexX := 8 ≤ r.num, rexB := 8 ≤ b.num, seg := m.seg }

/-- A `@GOTPCREL` displacement with a segment override (rejected by `encodeMem`). -/
def Mem.segGot (m : Mem Value) : Bool := m.seg.isSome && m.disp matches .sym _ _ _ (some .got)

@[inherit_doc encodeMemBody]
def encodeMem (sx : Bool) (m : Mem Value) : Except EncodeError RmEnc :=
  if m.segGot then
    .error (.unsupported "a @GOTPCREL displacement with a segment override")
  else encodeMemBody sx m

/-- Encode a register or memory operand. A symbolic displacement gets `R_X86_64_32S` at a 64-bit
address size unless `sx` is false (GNU `as` uses `R_X86_64_32` for a 16- or 32-bit `lea`,
which truncates the address anyway). -/
def encodeRm (aw : Width) (a : Arg Value) (sx : Bool := aw == .W64) : Except EncodeError RmEnc :=
  match a with
  | .reg r =>
    let i := regInfo r.reg
    .ok { md := 3, rm := i.num % 8, rexB := 8 ≤ i.num, needsRex := i.needsRex,
          highByte := i.highByte }
  | .xmm n => .ok { md := 3, rm := n % 8, rexB := 8 ≤ n }
  | .mem m => encodeMem sx m
  | .imm _ => .error (.invalidOperands "an immediate in a register or memory position")

/-- The REX prefix needed, if any. -/
def rexOf (w r x b needs high : Bool) : Except EncodeError (Option Rex) :=
  if w || r || x || b || needs then
    if high then .error .highByteWithRex else .ok (some { w, r, x, b })
  else .ok none

/-- Whether GNU `as` marks a `sym@GOTPCREL(%rip)` operand of this instruction as relaxable
(`R_X86_64_GOTPCRELX`, or `R_X86_64_REX_GOTPCRELX` with a REX prefix), which lets the linker
rewrite the instruction to use the symbol's address directly when it binds locally (System V
AMD64 psABI). Observed with `as` as a black box (default
`-mrelax-relocations=yes`): a 32- or 64-bit `mov` load (`8B`), an ALU load (`03`, `0B`, `13`,
`1B`, `23`, `2B`, `33`, `3B`), `test` (`85`), and an indirect `call` or `jmp` (`FF /2`, `FF /4`);
every other use (`lea`, stores, 16-bit operands, a 16-bit `push`, `pop`, `imul`, SSE, ...) stays
`R_X86_64_GOTPCREL`. (A 64-bit `push`, `FF /6`, is `R_X86_64_GOTPCREL` for `as` 2.41 and
`R_X86_64_GOTPCRELX` for 2.46: `encodeChecks` refuses it, see `NormInstr.pushGot`.) -/
def gotRelaxable (opsize : Bool) (opcode : List UInt8) (reg : Nat) : Bool :=
  match opcode with
  | [0xFF] => reg = 2 ∨ reg = 4
  | [o] => !opsize && [0x8B, 0x03, 0x0B, 0x13, 0x1B, 0x23, 0x2B, 0x33, 0x3B, 0x85].contains o
  | _ => false

/-- An instruction with a ModRM byte. -/
def withModRM (pfx : Prefixes) (rexW : Bool) (opcode : List UInt8) (reg : RegField)
    (rm : RmEnc) (imm : Field := .none) : Except EncodeError Encoding := do
  let rex ← rexOf rexW (8 ≤ reg.num) rm.rexX rm.rexB (reg.needsRex || rm.needsRex)
    (reg.highByte || rm.highByte)
  let disp := match rm.disp with
    | .sym .gotpcrel s k a =>
      if gotRelaxable pfx.opsize opcode (reg.num % 8) then
        .sym (if rex.isSome then .rexGotpcrelx else .gotpcrelx) s k a
      else rm.disp
    | d => d
  return { pfx := { pfx with seg := rm.seg }, rex, opcode, modrm := some ⟨rm.md, reg.num % 8, rm.rm⟩,
           sib := rm.sib, disp, imm }

/-- A VEX-encoded instruction with a ModRM byte (SDM Vol. 2A, §2.3): the three-byte VEX prefix
(`vexC4`, with `R̄`, `X̄`, `B̄` from the operands, `L = 0`), the opcode byte `op` of map `map`,
and ModRM. The general-purpose BMI2 forms use it, whose registers are 32 or 64 bits wide, and
the FMA3 scalar forms, whose registers are `%xmm0`–`%xmm15`, so no REX constraint of a byte
register arises. A `@GOTPCREL` displacement stays
`R_X86_64_GOTPCREL` (GNU `as` doesn't mark VEX instructions as relaxable). -/
def withVex (pfx : Prefixes) (map pp : Nat) (w : Bool) (vvvv : Nat) (op : UInt8) (reg : RegField)
    (rm : RmEnc) (imm : Field := .none) : Encoding :=
  { pfx := { pfx with seg := rm.seg }, rex := none,
    opcode := vexC4 (8 ≤ reg.num) rm.rexX rm.rexB map w vvvv pp ++ [op],
    modrm := some ⟨rm.md, reg.num % 8, rm.rm⟩, sib := rm.sib, disp := rm.disp, imm }

/-- The `VEX.0F38` opcode of an FMA3 scalar instruction (SDM Vol. 2A–2C, `VFMADD*SS`/`SD`,
`VFMSUB*`, `VFNMADD*`, `VFNMSUB*`): `99`, `A9`, `B9` for the orders `132`, `213`, `231`, plus `2`
for `fmsub`, `4` for `fnmadd` and `6` for `fnmsub`. -/
def fmaOpcode (op : FmaOp) (ord : FmaOrder) : UInt8 :=
  (match ord with | .o132 => 0x99 | .o213 => 0xA9 | .o231 => 0xB9) +
  (match op with | .fmadd => 0 | .fmsub => 2 | .fnmadd => 4 | .fnmsub => 6)

/-- An instruction with the register in the low three bits of the last opcode byte. -/
def withOpReg (pfx : Prefixes) (rexW : Bool) (opcode : List UInt8) (last : UInt8) (r : RegField)
    (imm : Field := .none) : Except EncodeError Encoding := do
  let rex ← rexOf rexW false false (8 ≤ r.num) r.needsRex r.highByte
  return { pfx, rex, opcode := opcode ++ [last + UInt8.ofNat (r.num % 8)], imm }

/-- An instruction without ModRM. -/
def plain (pfx : Prefixes) (rexW : Bool) (opcode : List UInt8) (imm : Field := .none) :
    Encoding :=
  { pfx, rex := if rexW then some { w := true } else none, opcode, imm }

/-- A register operand of width `w`. -/
def gprOf (w : Width) : Arg Value → Except EncodeError RegW
  | .reg r => if r.w = w then .ok r else .error (.invalidOperands s!"a {r.w} register in a {w} instruction")
  | _ => .error (.invalidOperands "a non-register operand in a register position")

/-- A register or memory operand of width `w`. -/
def rmOf (w : Width) : Arg Value → Except EncodeError (Arg Value)
  | a@(.reg r) => if r.w = w then .ok a else .error (.invalidOperands s!"a {r.w} register in a {w} instruction")
  | a@(.mem _) => .ok a
  | _ => .error (.invalidOperands "an operand that is not a register or memory")

def xmmOf : Arg Value → Except EncodeError Nat
  | .xmm n => if n < 16 then .ok n else .error (.invalidRegister s!"%xmm{n}")
  | _ => .error (.invalidOperands "a non-xmm operand in an xmm position")

/-- An xmm register or memory operand. -/
def xmmRmOf : Arg Value → Except EncodeError (Arg Value)
  | a@(.xmm n) => if n < 16 then .ok a else .error (.invalidRegister s!"%xmm{n}")
  | a@(.mem _) => .ok a
  | _ => .error (.invalidOperands "an operand that is not an xmm register or memory")

def isAcc (r : RegW) : Bool :=
  match r.reg with
  | .low .rax _ => true
  | _ => false

/-- `0x66` and `REX.W` for an operand size. -/
def sizeBits : Width → Bool × Bool
  | .W16 => (true, false)
  | .W64 => (false, true)
  | _ => (false, false)

/-- The opcode of an operation with a byte form `b` and a word/doubleword/quadword form `b+1`. -/
def opc8 (w : Width) (b : UInt8) : UInt8 := if w = .W8 then b else b + 1

/-- The canonical signed range of an operand-size immediate. -/
def immRange (w : Width) : Int × Int := (-2 ^ (w.bits - 1), 2 ^ (w.bits - 1) - 1)

/-- Check that a constant immediate is in `[lo, hi]`. -/
def checkImm (lo hi : Int) : Value → Except EncodeError Unit
  | .const v => if lo ≤ v ∧ v ≤ hi then .ok () else .error (.immOutOfRange v lo hi)
  | .sym .. => .ok ()

/-- The immediate field of an operand-size immediate: `ib` for byte operations, `iw`, or a
32-bit `id` (sign-extended for 64-bit operations, which can't take a wider immediate). -/
def immZ (w : Width) (v : Value) : Except EncodeError Field := do
  match w with
  | .W64 => checkImm (-2 ^ 31) (2 ^ 31 - 1) v
  | w => let (lo, hi) := immRange w; checkImm lo hi v
  let bytes := match w with | .W8 => 1 | .W16 => 2 | _ => 4
  match v with
    | .const c => return .const bytes c
    | .sym s k a m => symField bytes (w == .W64) s k a m

/-- A sign-extended 8-bit immediate (`ib` of `83`, `6B`, `6A`), for a constant in
`[-128, 127]`. -/
def imm8s (v : Value) : Except EncodeError Field :=
  match v with
  | .const c => .ok (.const 1 c)
  | .sym s k a m => symField 1 false s k a m

/-- An unsigned 8-bit count or selector. -/
def immU8 (v : Value) : Except EncodeError Field := do
  checkImm 0 255 v
  match v with
    | .const c => return .const 1 c
    | .sym s k a m => symField 1 false s k a m

/-- A branch displacement of `bytes` bytes (1 or 4). The value is the displacement itself (the
target minus the end of the instruction): `sym + k - .` (anchored at the end, as for a branch to
a label) is a PC-relative field, but an unanchored `sym + k` is the displacement's absolute
value, so it gets an absolute field (`R_X86_64_32S`, as the processor sign-extends it). There is
no relocation that checks a signed 8-bit absolute value, so the short form rejects that case. A
`@PLT` target needs the near form, and no modifier fits a rel8 field (`jrcxz`, a short `jmp` or
`jcc`: unencodable, as for GNU `as`). No other modifier is allowed in a branch displacement: GNU
`as` rejects `jmp`/`jcc sym@GOTPCREL` (the GOT-indirect branch is `jmp *sym@GOTPCREL(%rip)`),
which is unencodable when `gotRejected`, and `call sym@GOTPCREL`, which `as` accepts and which
branches into data, is not supported. (A TLS modifier never reaches here: `modifierCheck`
refuses `jmp sym@gottpoff` and the like, which `as` 2.46 rejects.) -/
def relField (bytes : Nat) (v : Value) (gotRejected : Bool := false) : Except EncodeError Field :=
  match v with
  | .const v =>
    let lim : Int := 2 ^ (8 * bytes - 1)
    if -lim ≤ v ∧ v < lim then .ok (.const bytes v) else .error (.relOutOfRange v)
  | .sym s k (some a) none => symField bytes false s k (some a) none
  | .sym s k (some a) (some .plt) => symField bytes false s k (some a) (some .plt)
  | .sym _ _ (some _) (some m) =>
    if bytes = 1 then .error (.modifierField m "a rel8 branch displacement")
    else if m = .got ∧ gotRejected then .error (.modifierField m "a jmp or jcc displacement")
    else .error (.unsupported s!"a branch displacement with @{m}")
  | .sym _ _ none (some m) =>
    if bytes = 1 then .error (.modifierField m "a rel8 branch displacement")
    else .error (.unsupported s!"a branch displacement with @{m}")
  | .sym s k none none =>
    if bytes = 4 then .ok (.sym .abs32s s k none)
    else .error (.unsupported "a short branch with an absolute symbolic displacement")

def _root_.CondCode.num : CondCode → Nat
  | .o => 0 | .no => 1 | .c => 2 | .nc => 3 | .z => 4 | .nz => 5 | .be => 6 | .a => 7
  | .s => 8 | .ns => 9 | .p => 10 | .np => 11 | .l => 12 | .ge => 13 | .le => 14 | .g => 15

def _root_.CondCode.ofNum (n : Nat) : CondCode :=
  match n % 16 with
  | 0 => .o | 1 => .no | 2 => .c | 3 => .nc | 4 => .z | 5 => .nz | 6 => .be | 7 => .a
  | 8 => .s | 9 => .ns | 10 => .p | 11 => .np | 12 => .l | 13 => .ge | 14 => .le | _ => .g

def _root_.PrefetchLevel.digit : PrefetchLevel → Nat
  | .nta => 0 | .t0 => 1 | .t1 => 2 | .t2 => 3

/-- The single-instruction `nop` forms, as whether they start with an `0x66` prefix and the
remaining bytes: up to 9 bytes the SDM's recommended forms (Vol. 2B, `NOP`, Table 4-12); 10 and
11 bytes the 9-byte form with a CS prefix and with another `66` before it, the longest single
`nop`s GNU `as` emits as alignment padding (observed as a black box; `.nops` rejects a single
`nop` longer than 11 bytes). -/
def nopBytes : Nat → Option (Bool × List UInt8)
  | 1 => some (false, [0x90])
  | 2 => some (true, [0x90])
  | 3 => some (false, [0x0F, 0x1F, 0x00])
  | 4 => some (false, [0x0F, 0x1F, 0x40, 0x00])
  | 5 => some (false, [0x0F, 0x1F, 0x44, 0x00, 0x00])
  | 6 => some (true, [0x0F, 0x1F, 0x44, 0x00, 0x00])
  | 7 => some (false, [0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00])
  | 8 => some (false, [0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00])
  | 9 => some (true, [0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00])
  | 10 => some (true, [0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00])
  | 11 => some (true, [0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00])
  | _ => none

/-- Mnemonics without an operand size: their `size` is `W64`. -/
def Mnem.sizeless : Mnem → Bool
  | .jcc _ | .jmp | .call | .jrcxz | .ret | .ud2 | .hlt | .endbr64 | .mfence | .nop _
  | .cld | .std | .prefetch _ | .sseMov _ | .sseOp _ | .pshufd | .movqXX | .cmpxchg16b
  | .fma .. => true
  | _ => false

/-- Mnemonics that may carry `lock` (SDM Vol. 2A, `LOCK`), with a memory destination. -/
def Mnem.lockable : Mnem → Bool
  | .alu op => op != .cmp
  | .unary .not | .unary .neg | .inc | .dec | .xchg | .xadd | .cmpxchg | .cmpxchg16b => true
  | .bt op => op != .bt
  | _ => false

/-- Mnemonics whose address size matters without a memory operand. -/
def Mnem.usesAddrSize : Mnem → Bool
  | .movs | .stos | .jrcxz => true
  | _ => false

def Arg.isMem {V} : Arg V → Bool
  | .mem _ => true
  | _ => false

/-- The address of a `moffs` operand (`A0`–`A3`), for a `mov` between memory `m` and a register
(`acc`: the accumulator) at a 64-bit address size with neither base nor index: a constant that a
ModRM displacement can't hold, or, with `movabs` and the accumulator, any address (a symbol then
gets `R_X86_64_64`, as for GNU `as`'s `movabsq sym, %rax`). -/
def moffs? (aw : Width) (movabs acc : Bool) (m : Mem Value) : Option Value :=
  match aw, m.base, m.index, m.disp with
  | .W64, none, none, .const v =>
    if -2 ^ 31 ≤ v ∧ v < 2 ^ 31 ∧ !(movabs && acc) then none else some (.const v)
  | .W64, none, none, v => if movabs && acc then some v else none
  | _, _, _, _ => none

/-- Whether a `mov` between memory `m` and a register (`acc`: the accumulator) at address size
`aw` takes a `moffs32` operand (`67 A0`–`A3`): the accumulator and an absolute address (neither
base nor index) at a 32-bit address size, as GNU `as` encodes it (issue #57). Its 4-byte field
is the displacement field `encodeMem` makes for the ModRM form (`04 25 disp32`, with
`R_X86_64_32` for a symbol), so only the field's offset differs from that form. -/
def moffs32 (aw : Width) (acc : Bool) (m : Mem Value) : Bool :=
  decide (aw = .W32) && acc && m.base.isNone && m.index.isNone

/-- Whether `encodeNorm` (with `movabs`) encodes `i` with a `moffs64` operand, whose address is
a full 64 bits. -/
def NormInstr.usesMoffs (movabs : Bool) (i : NormInstr Value) : Bool :=
  match i.mnem, i.args with
  | .mov, [.reg d, .mem m] | .mov, [.mem m, .reg d] => (moffs? i.addr movabs (isAcc d) m).isSome
  | _, _ => false

def Arg.isImm {V} : Arg V → Bool
  | .imm _ => true
  | _ => false

def Arg.hasSeg {V} : Arg V → Bool
  | .mem m => m.seg.isSome
  | _ => false

/-- `notrack` is allowed on an indirect `jmp` or `call` (SDM Vol. 1, §18.3.8) without a segment
override (GNU `as` rejects the two together: both are segment-class prefixes). -/
def NormInstr.notrackOk {V} (i : NormInstr V) : Bool :=
  !i.notrack || ((i.mnem == .jmp || i.mnem == .call) && !i.args.any Arg.isImm &&
    !i.args.any Arg.hasSeg)

/-! ## The encoder -/

/-- The PC-relative TLS modifier (`@gottpoff`, `@tlsgd`, `@tlsld`) of a field value, if any. -/
def Value.pcTls : Value → Option SymModifier
  | .sym _ _ _ (some .gottpoff) => some .gottpoff
  | .sym _ _ _ (some .tlsgd) => some .tlsgd
  | .sym _ _ _ (some .tlsld) => some .tlsld
  | _ => none

/-- The PC-relative TLS modifier of an operand's displacement or immediate, if any. -/
def Arg.pcTls : Arg Value → Option SymModifier
  | .mem m => m.disp.pcTls
  | .imm v => v.pcTls
  | _ => none

/-- The error for the PC-relative TLS modifier `m` outside its psABI forms (`tlsForm`). -/
def tlsFormError (m : SymModifier) : EncodeError :=
  if m = .gottpoff then .modifierField m "anything but movq or addq sym@gottpoff(%rip), %r64"
  else .modifierField m s!"anything but leaq sym@{m}(%rip), %rdi"

/-- `%rip`-relative, without an index: the memory operand of the TLS forms. -/
def Mem.ripOnly {V} (m : Mem V) : Bool := m.base == some .rip && m.index.isNone

/-- The forms of an instruction with the PC-relative TLS modifier `m` (somewhere in its
operands): only the code sequences of the System V psABI TLS supplement, which the linker's TLS
relaxations rewrite, and which GNU `as` 2.46 accepts (observed as a black box; it refuses every
other use, with "@GOTTPOFF operator cannot be used with ...", "requires `%rip' as base register",
"requires 64-bit dest register", "requires `%rdi' as dest register" and the like):

* `@gottpoff` (initial exec): `movq` or `addq sym@gottpoff+k(%rip), %r64`, the memory operand
  the source, into any 64-bit register;
* `@tlsgd` and `@tlsld` (general and local dynamic): `leaq sym@tlsgd+k(%rip), %rdi`.

Everything else is unencodable (`modifierField`): stores, other mnemonics and widths, SSE and
VEX instructions, `(%eip)`, other bases, an index, immediates and branch targets. GNU `as` 2.41
accepted most of these; the encoder refuses what either version refuses. A `@gottpoff` load with
an `%fs:` or `%gs:` override, which `as` accepts, is unsupported: the linker's initial-exec
relaxation rewrites the load to an immediate move, and the segment override would then be
meaningless. (`as` refuses a segment override on `lea`, `@tlsgd` or not, under
`--fatal-warnings`.) -/
def tlsForm (m : SymModifier) (i : NormInstr Value) : Except EncodeError Unit :=
  match m, i.mnem, i.args with
  | .gottpoff, .mov, [.reg d, .mem a] | .gottpoff, .alu .add, [.reg d, .mem a] =>
    if i.size = .W64 ∧ i.addr = .W64 ∧ d.w = .W64 ∧ a.ripOnly = true then
      if a.seg.isSome then .error (.unsupported "a @gottpoff load with a segment override")
      else .ok ()
    else .error (tlsFormError m)
  | .tlsgd, .lea, [.reg d, .mem a] | .tlsld, .lea, [.reg d, .mem a] =>
    if i.size = .W64 ∧ i.addr = .W64 ∧ d = ⟨.W64, .low .rdi .W64⟩ ∧ a.ripOnly = true ∧ a.seg = none
    then .ok ()
    else .error (tlsFormError m)
  | m, _, _ => .error (tlsFormError m)

/-- A 64-bit `push` of a `@GOTPCREL` slot. GNU `as` 2.41 gives it `R_X86_64_GOTPCREL` and 2.46
`R_X86_64_GOTPCRELX` (observed as a black box; a 16-bit `push` and `pop` keep
`R_X86_64_GOTPCREL` in both), so the form is unsupported rather than matched to one version. No
emitter produces it. -/
def NormInstr.pushGot (i : NormInstr Value) : Bool :=
  i.mnem == .push && i.size == .W64 && i.args matches [.mem { disp := .sym _ _ _ (some .got), .. }]

/-- The relocation-modifier checks of `encodeChecks`, at the `NormInstr` boundary (`lower` makes
them too): the PC-relative TLS modifiers only in their psABI forms (`tlsForm`), and no 64-bit
`push` of a GOT slot (`NormInstr.pushGot`). -/
def modifierCheck (i : NormInstr Value) : Except EncodeError Unit :=
  match i.args.findSome? Arg.pcTls with
  | some m => tlsForm m i
  | none =>
    if i.pushGot then .error (.unsupported "a 64-bit push of a @GOTPCREL slot") else .ok ()

/-- The instruction-wide checks of `encodeNorm`: the address size, the operand size of sizeless
mnemonics, `rep`, at most one memory operand, `lock`, `notrack`, and the relocation modifiers
(`modifierCheck`). -/
def encodeChecks (i : NormInstr Value) : Except EncodeError Unit :=
  if ¬(i.addr = .W64 ∨ i.addr = .W32) then throw (.addressSize i.addr)
  else if i.addr = .W32 ∧ !(i.hasMem || i.mnem.usesAddrSize) then
    throw (.invalidOperands "a 32-bit address size without a memory operand")
  else if i.mnem.sizeless ∧ i.size ≠ .W64 then
    throw (.invalidOperands s!"an operand size on {repr i.mnem}")
  else if i.rep ∧ ¬(i.mnem = .movs ∨ i.mnem = .stos) then
    throw (.invalidOperands "rep on a non-string instruction")
  else if (i.args.filter Arg.isMem).length > 1 then throw .memToMem
  else if i.lock ∧ !i.mnem.lockable then
    throw (.lockNotAllowed s!"{repr i.mnem} is not lockable")
  else if i.lock ∧ !(i.args.head?.map Arg.isMem).getD false then
    throw (.lockNotAllowed "the destination is not memory")
  else if !i.notrackOk then
    throw (.notrackNotAllowed "only on an indirect jmp or call without a segment override")
  else modifierCheck i

/-- The per-form part of `encodeNorm`, after `encodeChecks`. -/
def encodeBody (bs : BranchSize) (i : NormInstr Value) (movabs : Bool := false) :
    Except EncodeError Encoding := do
  let w := i.size
  let aw := i.addr
  let o16 := (sizeBits w).1
  let rw := (sizeBits w).2
  let pfx : Prefixes := { addr32 := aw = .W32, opsize := o16, lock := i.lock }
  let pfx0 : Prefixes := { addr32 := aw = .W32, lock := i.lock, notrack := i.notrack }
  let need16 : Except EncodeError Unit :=
    if w = .W8 then .error (.invalidOperands s!"{repr i.mnem} with an 8-bit operand size") else pure ()
  match i.mnem, i.args with
  -- Binary ALU operations: `00`–`3D`, `80`, `81`, `83`.
  | .alu op, [dst, .reg s] => do
    let s ← gprOf w (.reg s)
    withModRM pfx rw [opc8 w (UInt8.ofNat (op.digit * 8))] (.ofReg s) (← encodeRm aw (← rmOf w dst))
  | .alu op, [.reg d, .mem m] => do
    let d ← gprOf w (.reg d)
    withModRM pfx rw [opc8 w (UInt8.ofNat (op.digit * 8 + 2))] (.ofReg d) (← encodeRm aw (.mem m))
  | .alu op, [dst, .imm v] => do
    let dst ← rmOf w dst
    let accDst := match dst with | .reg r => isAcc r | _ => false
    if w = .W8 then
      let f ← immZ w v
      if accDst then return plain pfx rw [UInt8.ofNat (op.digit * 8 + 4)] f
      else withModRM pfx rw [0x80] (.digit op.digit) (← encodeRm aw dst) f
    else if v.fitsI8 then
      withModRM pfx rw [0x83] (.digit op.digit) (← encodeRm aw dst) (← imm8s v)
    else
      let f ← immZ w v
      if accDst then return plain pfx rw [UInt8.ofNat (op.digit * 8 + 5)] f
      else withModRM pfx rw [0x81] (.digit op.digit) (← encodeRm aw dst) f
  -- `test`: `84`/`85`, `A8`/`A9`, `F6`/`F7 /0`.
  | .test, [a, .reg s] => do
    let s ← gprOf w (.reg s)
    withModRM pfx rw [opc8 w 0x84] (.ofReg s) (← encodeRm aw (← rmOf w a))
  | .test, [a, .imm v] => do
    let a ← rmOf w a
    let f ← immZ w v
    match a with
    | .reg r => if isAcc r then return plain pfx rw [opc8 w 0xA8] f
                else withModRM pfx rw [opc8 w 0xF6] (.digit 0) (← encodeRm aw a) f
    | _ => withModRM pfx rw [opc8 w 0xF6] (.digit 0) (← encodeRm aw a) f
  -- `mov`: `88`–`8B`, `A0`–`A3`, `B0`/`B8`+r, `C6`/`C7 /0`. The `moffs64` forms `A0`–`A3`
  -- (accumulator to or from a 64-bit absolute address) are used only for constant addresses
  -- outside the signed 32-bit range of a ModRM displacement (or with `movabs`); at a 32-bit
  -- address size the accumulator and an absolute address always take `moffs32` (`67 A0`–`A3`,
  -- the displacement field of `encodeMem`), as GNU `as` writes them.
  | .mov, [.reg d, .mem m] | .mov, [.mem m, .reg d] => do
    let load := i.args.head? matches some (.reg _)
    match moffs? aw movabs (isAcc d) m with
    | some v =>
      let d ← gprOf w (.reg d)
      let disp ← match v with
        | .const v =>
          unless isAcc d ∧ -2 ^ 63 ≤ v ∧ v < 2 ^ 63 do throw (.dispOutOfRange v)
          pure (Field.const 8 v)
        | .sym s k a md => symField 8 false s k a md
      return { pfx := { pfx with seg := m.seg }, rex := if rw then some { w := true } else none,
               opcode := [opc8 w (if load then 0xA0 else 0xA2)], disp }
    | none =>
      let d ← gprOf w (.reg d)
      if moffs32 aw (isAcc d) m then
        let r ← encodeMem false m
        return { pfx := { pfx with seg := m.seg }, rex := if rw then some { w := true } else none,
                 opcode := [opc8 w (if load then 0xA0 else 0xA2)], disp := r.disp }
      else if load then withModRM pfx rw [opc8 w 0x8A] (.ofReg d) (← encodeRm aw (.mem m))
      else withModRM pfx rw [opc8 w 0x88] (.ofReg d) (← encodeRm aw (.mem m))
  | .mov, [dst, .reg s] => do
    let s ← gprOf w (.reg s)
    withModRM pfx rw [opc8 w 0x88] (.ofReg s) (← encodeRm aw (← rmOf w dst))
  | .mov, [.reg d, .imm v] => do
    let d ← gprOf w (.reg d)
    match w with
    | .W8 => withOpReg pfx rw [] 0xB0 (.ofReg d) (← immZ w v)
    | .W64 =>
      if let .sym s k a md := v then
        if movabs then withOpReg pfx rw [] 0xB8 (.ofReg d) (← symField 8 false s k a md)
        else withModRM pfx rw [0xC7] (.digit 0) (← encodeRm aw (.reg d)) (← immZ w v)
      else if v.constIn (-2 ^ 31) (2 ^ 31 - 1) && !movabs then
        withModRM pfx rw [0xC7] (.digit 0) (← encodeRm aw (.reg d)) (← immZ w v)
      else
        let c ← match v with
          | .const c =>
            if -2 ^ 63 ≤ c ∧ c < 2 ^ 63 then pure c else throw (.immOutOfRange c (-2 ^ 63) (2 ^ 63 - 1))
          | _ => pure 0
        withOpReg pfx rw [] 0xB8 (.ofReg d) (.const 8 c)
    | _ => withOpReg pfx rw [] 0xB8 (.ofReg d) (← immZ w v)
  | .mov, [.mem m, .imm v] => do
    withModRM pfx rw [opc8 w 0xC6] (.digit 0) (← encodeRm aw (.mem m)) (← immZ w v)
  -- `movsx`/`movzx`/`movslq`: `0F BE`/`BF`, `0F B6`/`B7`, `63`.
  | .movsx sw, [.reg d, src] => do
    let d ← gprOf w (.reg d)
    let op ← match sw, w with
      | .W8, .W16 | .W8, .W32 | .W8, .W64 => pure [0x0F, 0xBE]
      | .W16, .W32 | .W16, .W64 => pure [0x0F, 0xBF]
      | .W32, .W64 => pure [0x63]
      | _, _ => throw (.invalidOperands s!"movsx from {sw} to {w}")
    withModRM pfx rw op (.ofReg d) (← encodeRm aw (← rmOf sw src))
  | .movzx sw, [.reg d, src] => do
    let d ← gprOf w (.reg d)
    let op ← match sw, w with
      | .W8, .W16 | .W8, .W32 | .W8, .W64 => pure [0x0F, 0xB6]
      | .W16, .W32 | .W16, .W64 => pure [0x0F, 0xB7]
      | _, _ => throw (.invalidOperands s!"movzx from {sw} to {w}")
    withModRM pfx rw op (.ofReg d) (← encodeRm aw (← rmOf sw src))
  -- `lea`: `8D`.
  | .lea, [.reg d, .mem m] => do
    need16
    if m.seg.isSome then throw .segmentOnLea
    let d ← gprOf w (.reg d)
    withModRM pfx rw [0x8D] (.ofReg d) (← encodeRm aw (.mem m) (sx := aw == .W64 && w == .W64))
  -- `xchg`: `86`/`87`, `90`+r.
  | .xchg, [dst, .reg s] => do
    let s ← gprOf w (.reg s)
    let dst ← rmOf w dst
    match w, dst with
    | .W8, _ => withModRM pfx rw [0x86] (.ofReg s) (← encodeRm aw dst)
    | _, .reg d =>
      if isAcc s && !isAcc d then withOpReg pfx rw [] 0x90 (.ofReg d)
      else if isAcc d && !isAcc s then
        throw (.invalidOperands "xchg with the accumulator as destination (canonical form: xchg r, acc)")
      else withModRM pfx rw [0x87] (.ofReg s) (← encodeRm aw dst)
    | _, _ => withModRM pfx rw [0x87] (.ofReg s) (← encodeRm aw dst)
  -- `xadd`: `0F C0`/`C1`; `cmpxchg`: `0F B0`/`B1`; `cmpxchg16b`: `REX.W 0F C7 /1`.
  | .xadd, [dst, .reg s] => do
    let s ← gprOf w (.reg s)
    withModRM pfx rw [0x0F, opc8 w 0xC0] (.ofReg s) (← encodeRm aw (← rmOf w dst))
  | .cmpxchg, [dst, .reg s] => do
    let s ← gprOf w (.reg s)
    withModRM pfx rw [0x0F, opc8 w 0xB0] (.ofReg s) (← encodeRm aw (← rmOf w dst))
  | .cmpxchg16b, [.mem m] =>
    withModRM pfx0 true [0x0F, 0xC7] (.digit 1) (← encodeRm aw (.mem m))
  -- Group 3 (`F6`/`F7`) and group 4/5 `inc`/`dec` (`FE`/`FF /0`, `/1`).
  | .unary op, [dst] => do
    withModRM pfx rw [opc8 w 0xF6] (.digit op.digit) (← encodeRm aw (← rmOf w dst))
  | .inc, [dst] => withModRM pfx rw [opc8 w 0xFE] (.digit 0) (← encodeRm aw (← rmOf w dst))
  | .dec, [dst] => withModRM pfx rw [opc8 w 0xFE] (.digit 1) (← encodeRm aw (← rmOf w dst))
  -- `imul`: `0F AF`, `6B`, `69`.
  | .imul2, [.reg d, src] => do
    need16
    let d ← gprOf w (.reg d)
    withModRM pfx rw [0x0F, 0xAF] (.ofReg d) (← encodeRm aw (← rmOf w src))
  | .imul3, [.reg d, src, .imm v] => do
    need16
    let d ← gprOf w (.reg d)
    let rm ← encodeRm aw (← rmOf w src)
    if v.fitsI8 then withModRM pfx rw [0x6B] (.ofReg d) rm (← imm8s v)
    else withModRM pfx rw [0x69] (.ofReg d) rm (← immZ w v)
  -- Shifts and rotates: `D0`–`D3`, `C0`/`C1`.
  | .shift op, [dst, .reg c] => do
    unless c = ⟨.W8, .low .rcx .W8⟩ do throw (.invalidOperands "a shift count register other than %cl")
    withModRM pfx rw [opc8 w 0xD2] (.digit op.digit) (← encodeRm aw (← rmOf w dst))
  | .shift op, [dst, .imm v] => do
    let rm ← encodeRm aw (← rmOf w dst)
    if v = .const 1 then withModRM pfx rw [opc8 w 0xD0] (.digit op.digit) rm
    else withModRM pfx rw [opc8 w 0xC0] (.digit op.digit) rm (← immU8 v)
  -- `shld`/`shrd`: `0F A4`/`A5`, `0F AC`/`AD`.
  | .shld, [dst, .reg s, cnt] | .shrd, [dst, .reg s, cnt] => do
    need16
    let s ← gprOf w (.reg s)
    let rm ← encodeRm aw (← rmOf w dst)
    let base : UInt8 := if i.mnem = .shld then 0xA4 else 0xAC
    match cnt with
    | .reg c =>
      unless c = ⟨.W8, .low .rcx .W8⟩ do throw (.invalidOperands "a shift count register other than %cl")
      withModRM pfx rw [0x0F, base + 1] (.ofReg s) rm
    | .imm v => withModRM pfx rw [0x0F, base] (.ofReg s) rm (← immU8 v)
    | _ => throw (.invalidOperands "a shift count that is not %cl or an immediate")
  -- Bit tests: `0F A3`/`AB`/`B3`/`BB`, `0F BA /4`–`/7`.
  | .bt op, [dst, .reg s] => do
    need16
    let s ← gprOf w (.reg s)
    withModRM pfx rw [0x0F, 0xA3 + UInt8.ofNat ((op.digit - 4) * 8)] (.ofReg s)
      (← encodeRm aw (← rmOf w dst))
  | .bt op, [dst, .imm v] => do
    need16
    withModRM pfx rw [0x0F, 0xBA] (.digit op.digit) (← encodeRm aw (← rmOf w dst)) (← immU8 v)
  -- Bit scans and counts.
  | .scan op, [.reg d, src] => do
    need16
    let d ← gprOf w (.reg d)
    let (rep, b) : Option RepPfx × UInt8 := match op with
      | .bsf => (none, 0xBC) | .bsr => (none, 0xBD) | .popcnt => (some .f3, 0xB8)
      | .lzcnt => (some .f3, 0xBD) | .tzcnt => (some .f3, 0xBC)
    withModRM { pfx with rep } rw [0x0F, b] (.ofReg d) (← encodeRm aw (← rmOf w src))
  | .bswap, [.reg d] => do
    unless w = .W32 ∨ w = .W64 do throw (.invalidOperands s!"bswap with a {w} operand")
    withOpReg pfx rw [0x0F] 0xC8 (.ofReg (← gprOf w (.reg d)))
  | .cmov cc, [.reg d, src] => do
    need16
    let d ← gprOf w (.reg d)
    withModRM pfx rw [0x0F, 0x40 + UInt8.ofNat cc.num] (.ofReg d) (← encodeRm aw (← rmOf w src))
  | .set cc, [dst] => do
    unless w = .W8 do throw (.invalidOperands s!"set{repr cc} with a {w} operand")
    withModRM pfx rw [0x0F, 0x90 + UInt8.ofNat cc.num] (.digit 0) (← encodeRm aw (← rmOf w dst))
  -- Branches.
  | .jcc cc, [.imm v] =>
    match bs with
    | .short => return plain pfx0 false [0x70 + UInt8.ofNat cc.num] (← relField 1 v true)
    | .near => return plain pfx0 false [0x0F, 0x80 + UInt8.ofNat cc.num] (← relField 4 v true)
  | .jmp, [.imm v] =>
    match bs with
    | .short => return plain pfx0 false [0xEB] (← relField 1 v true)
    | .near => return plain pfx0 false [0xE9] (← relField 4 v true)
  | .call, [.imm v] => return plain pfx0 false [0xE8] (← relField 4 v)
  | .jrcxz, [.imm v] => return plain pfx0 false [0xE3] (← relField 1 v)
  | .jmp, [t] => do
    let t ← rmOf .W64 t
    withModRM pfx0 false [0xFF] (.digit 4) (← encodeRm aw t)
  | .call, [t] => do
    let t ← rmOf .W64 t
    withModRM pfx0 false [0xFF] (.digit 2) (← encodeRm aw t)
  | .ret, [] => return plain pfx0 false [0xC3]
  | .leave, [] =>
    unless w = .W64 ∨ w = .W16 do throw (.invalidOperands s!"leave with a {w} operand size")
    return plain { pfx0 with opsize := w = .W16 } false [0xC9]
  -- Stack: `50`+r, `58`+r, `6A`, `68`, `FF /6`, `8F /0`, `C9`. The default operand size is 64.
  | .push, [src] | .pop, [src] => do
    unless w = .W64 ∨ w = .W16 do throw (.invalidOperands s!"{repr i.mnem} with a {w} operand")
    let pfx := { pfx0 with opsize := w = .W16 }
    let isPush := i.mnem = .push
    match src with
    | .reg r => withOpReg pfx false [] (if isPush then 0x50 else 0x58) (.ofReg (← gprOf w (.reg r)))
    | .mem m =>
      if isPush then withModRM pfx false [0xFF] (.digit 6) (← encodeRm aw (.mem m))
      else withModRM pfx false [0x8F] (.digit 0) (← encodeRm aw (.mem m))
    | .imm v =>
      if !isPush then throw (.invalidOperands "pop to an immediate")
      else if v.fitsI8 then return plain pfx false [0x6A] (← imm8s v)
      else return plain pfx false [0x68] (← immZ w v)
    | .xmm _ => throw (.invalidOperands "push/pop of an xmm register")
  | .cbw, [] => do need16; return plain pfx rw [0x98]
  | .cwd, [] => do need16; return plain pfx rw [0x99]
  | .movs, [] => return plain { pfx with rep := if i.rep then some .f3 else none } rw [opc8 w 0xA4]
  | .stos, [] => return plain { pfx with rep := if i.rep then some .f3 else none } rw [opc8 w 0xAA]
  | .ud2, [] => return plain pfx0 false [0x0F, 0x0B]
  | .hlt, [] => return plain pfx0 false [0xF4]
  | .endbr64, [] => return plain { pfx0 with rep := some .f3 } false [0x0F, 0x1E, 0xFA]
  | .mfence, [] => return plain pfx0 false [0x0F, 0xAE, 0xF0]
  | .cld, [] => return plain pfx0 false [0xFC]
  | .std, [] => return plain pfx0 false [0xFD]
  | .nop n, [] =>
    match nopBytes n with
    | some (o, b) => return plain { pfx0 with opsize := o } false b
    | none => throw (.nopLength n)
  | .prefetch h, [.mem m] => withModRM pfx0 false [0x0F, 0x18] (.digit h.digit) (← encodeRm aw (.mem m))
  -- Legacy SSE moves: load form `reg, r/m` (also between registers) and store form `m, reg`.
  | .sseMov op, [d, s] => do
    let (mp, rep, ld, st) : Bool × Option RepPfx × UInt8 × UInt8 := match op with
      | .movups => (false, none, 0x10, 0x11) | .movaps => (false, none, 0x28, 0x29)
      | .movapd => (true, none, 0x28, 0x29) | .movdqa => (true, none, 0x6F, 0x7F)
      | .movdqu => (false, some .f3, 0x6F, 0x7F) | .movss => (false, some .f3, 0x10, 0x11)
      | .movsd => (false, some .f2, 0x10, 0x11)
    let pfx := { pfx0 with opsize := mp, rep }
    match d, s with
    | .xmm d, s =>
      withModRM pfx false [0x0F, ld] { num := ← xmmOf (.xmm d) } (← encodeRm aw (← xmmRmOf s))
    | .mem m, .xmm s =>
      withModRM pfx false [0x0F, st] { num := ← xmmOf (.xmm s) } (← encodeRm aw (.mem m))
    | _, _ => throw (.invalidOperands s!"{repr op} operands")
  | .sseOp op, [.xmm d, s] => do
    -- The mandatory prefix (`66`, `F3` or `F2`) and the opcode `0F b`.
    let (mp, rep, b) : Bool × Option RepPfx × UInt8 := match op with
      | .addps => (false, none, 0x58) | .subps => (false, none, 0x5C)
      | .paddd => (true, none, 0xFE) | .andps => (false, none, 0x54)
      | .andpd => (true, none, 0x54) | .andnps => (false, none, 0x55)
      | .andnpd => (true, none, 0x55) | .orps => (false, none, 0x56)
      | .orpd => (true, none, 0x56) | .xorps => (false, none, 0x57)
      | .xorpd => (true, none, 0x57) | .pand => (true, none, 0xDB)
      | .pandn => (true, none, 0xDF) | .por => (true, none, 0xEB) | .pxor => (true, none, 0xEF)
      | .addss => (false, some .f3, 0x58) | .addsd => (false, some .f2, 0x58)
      | .subss => (false, some .f3, 0x5C) | .subsd => (false, some .f2, 0x5C)
      | .mulss => (false, some .f3, 0x59) | .mulsd => (false, some .f2, 0x59)
      | .divss => (false, some .f3, 0x5E) | .divsd => (false, some .f2, 0x5E)
      | .sqrtss => (false, some .f3, 0x51) | .sqrtsd => (false, some .f2, 0x51)
      | .minss => (false, some .f3, 0x5D) | .minsd => (false, some .f2, 0x5D)
      | .maxss => (false, some .f3, 0x5F) | .maxsd => (false, some .f2, 0x5F)
      | .cvtss2sd => (false, some .f3, 0x5A) | .cvtsd2ss => (false, some .f2, 0x5A)
      | .ucomiss => (false, none, 0x2E) | .ucomisd => (true, none, 0x2E)
      | .comiss => (false, none, 0x2F) | .comisd => (true, none, 0x2F)
    withModRM { pfx0 with opsize := mp, rep } false [0x0F, b] { num := ← xmmOf (.xmm d) }
      (← encodeRm aw (← xmmRmOf s))
  -- `cvtsi2ss`/`cvtsi2sd`: `F3`/`F2 [REX.W] 0F 2A /r`; `cvttss2si`/`cvttsd2si`: `F3`/`F2
  -- [REX.W] 0F 2C /r`. `REX.W` for a 64-bit integer.
  | .cvtsi2ss, [.xmm d, src] | .cvtsi2sd, [.xmm d, src] => do
    unless w = .W32 ∨ w = .W64 do throw (.invalidOperands s!"{repr i.mnem} from a {w} integer")
    let rep := if i.mnem = .cvtsi2ss then RepPfx.f3 else .f2
    withModRM { pfx0 with rep := some rep } rw [0x0F, 0x2A] { num := ← xmmOf (.xmm d) }
      (← encodeRm aw (← rmOf w src))
  | .cvttss2si, [.reg r, src] | .cvttsd2si, [.reg r, src] => do
    unless w = .W32 ∨ w = .W64 do throw (.invalidOperands s!"{repr i.mnem} to a {w} register")
    let rep := if i.mnem = .cvttss2si then RepPfx.f3 else .f2
    withModRM { pfx0 with rep := some rep } rw [0x0F, 0x2C] (.ofReg (← gprOf w (.reg r)))
      (← encodeRm aw (← xmmRmOf src))
  | .pshufd, [.xmm d, s, .imm v] =>
    withModRM { pfx0 with opsize := true } false [0x0F, 0x70] { num := ← xmmOf (.xmm d) }
      (← encodeRm aw (← xmmRmOf s)) (← immU8 v)
  -- `movd`/`movq`: `66 0F 6E`/`7E` (`REX.W` for 64 bits), `F3 0F 7E` and `66 0F D6`.
  | .movdIn, [.xmm d, src] => do
    unless w = .W32 ∨ w = .W64 do throw (.invalidOperands s!"movd/movq with a {w} operand")
    let x : RegField := { num := ← xmmOf (.xmm d) }
    match src with
    | .mem m =>
      if w = .W64 then withModRM { pfx0 with rep := some .f3 } false [0x0F, 0x7E] x (← encodeRm aw (.mem m))
      else withModRM { pfx0 with opsize := true } false [0x0F, 0x6E] x (← encodeRm aw (.mem m))
    | src => withModRM { pfx0 with opsize := true } rw [0x0F, 0x6E] x (← encodeRm aw (← rmOf w src))
  | .movdOut, [dst, .xmm s] => do
    unless w = .W32 ∨ w = .W64 do throw (.invalidOperands s!"movd/movq with a {w} operand")
    let x : RegField := { num := ← xmmOf (.xmm s) }
    match dst with
    | .mem m =>
      if w = .W64 then withModRM { pfx0 with opsize := true } false [0x0F, 0xD6] x (← encodeRm aw (.mem m))
      else withModRM { pfx0 with opsize := true } false [0x0F, 0x7E] x (← encodeRm aw (.mem m))
    | dst => withModRM { pfx0 with opsize := true } rw [0x0F, 0x7E] x (← encodeRm aw (← rmOf w dst))
  | .movqXX, [.xmm d, .xmm s] =>
    withModRM { pfx0 with rep := some .f3 } false [0x0F, 0x7E] { num := ← xmmOf (.xmm d) }
      (← encodeRm aw (.xmm (← xmmOf (.xmm s))))
  -- ADX: `66 0F 38 F6 /r` (`adcx`), `F3 0F 38 F6 /r` (`adox`); `REX.W` for 64 bits.
  | .adx op, [.reg d, src] => do
    unless w = .W32 ∨ w = .W64 do throw (.invalidOperands s!"{repr op} with a {w} operand")
    let d ← gprOf w (.reg d)
    let pfx := { pfx0 with opsize := op = .adcx, rep := if op = .adox then some .f3 else none }
    withModRM pfx rw [0x0F, 0x38, 0xF6] (.ofReg d) (← encodeRm aw (← rmOf w src))
  -- BMI2 (VEX, `L = 0`, `W1` for 64 bits): `mulx` `VEX.F2.0F38 F6 /r` (low half in `vvvv`),
  -- `rorx` `VEX.F2.0F3A F0 /r ib`, `shlx`/`sarx`/`shrx` `VEX.{66,F3,F2}.0F38 F7 /r` (count in
  -- `vvvv`).
  | .mulx, [.reg hi, .reg lo, src] => do
    unless w = .W32 ∨ w = .W64 do throw (.invalidOperands s!"mulx with a {w} operand")
    let hi ← gprOf w (.reg hi)
    let lo ← gprOf w (.reg lo)
    return withVex pfx0 2 3 rw (regInfo lo.reg).num 0xF6 (.ofReg hi) (← encodeRm aw (← rmOf w src))
  | .rorx, [.reg d, src, .imm v] => do
    unless w = .W32 ∨ w = .W64 do throw (.invalidOperands s!"rorx with a {w} operand")
    let d ← gprOf w (.reg d)
    let rm ← encodeRm aw (← rmOf w src)
    return withVex pfx0 3 3 rw 0 0xF0 (.ofReg d) rm (← immU8 v)
  | .shiftx op, [.reg d, src, .reg c] => do
    unless w = .W32 ∨ w = .W64 do throw (.invalidOperands s!"{repr op} with a {w} operand")
    let d ← gprOf w (.reg d)
    let c ← gprOf w (.reg c)
    let pp := match op with | .shlx => 1 | .sarx => 2 | .shrx => 3
    return withVex pfx0 2 pp rw (regInfo c.reg).num 0xF7 (.ofReg d) (← encodeRm aw (← rmOf w src))
  -- FMA3 scalar: `VEX.LIG.66.0F38.W0` (`ss`) or `W1` (`sd`) with opcode `fmaOpcode`, `L = 0` (as
  -- GNU `as` writes them); `dst` in ModRM.reg, `src2` in `vvvv`, `src3` in ModRM.rm.
  | .fma op ord sd, [.xmm d, .xmm s2, s3] => do
    let d ← xmmOf (.xmm d)
    let v ← xmmOf (.xmm s2)
    return withVex pfx0 2 1 sd v (fmaOpcode op ord) { num := d } (← encodeRm aw (← xmmRmOf s3))
  | m, _ => throw (.invalidOperands s!"{repr m} with these operands")

/-- Encode one canonical normalised instruction. With `movabs`, a 64-bit `mov` of an immediate to
a register always takes the 10-byte form `REX.W B8+r imm64` (`R_X86_64_64` for a symbol, as for
GNU `as`'s `movabsq $sym, %r`), and a `mov` between the accumulator and an absolute address at
a 64-bit address size always takes the `moffs64` form (`A0`–`A3`, `R_X86_64_64` for a symbol, as for `movabsq sym,
%rax`), for symbols outside the small code model's signed 32-bit range; by default each takes
the shortest form. -/
def encodeNorm (bs : BranchSize) (i : NormInstr Value) (movabs : Bool := false) :
    Except EncodeError Encoding := do
  encodeChecks i
  encodeBody bs i movabs

end X86Asm.Encode
