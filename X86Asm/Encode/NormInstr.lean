/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Encode.Basic

/-!
# Normalised instructions

`NormInstr V` is the instruction language shared by the encoder and the decoder: a mnemonic
(with alias spellings merged), the operand size, the address size, the `lock` and `rep` flags,
and the operands in Intel order (destination first). Field values have type `V`:

* the encoder works on `NormInstr Value`, whose immediates, displacements and branch
  displacements may be symbol references;
* the decoder produces `NormInstr Int`, a *resolved* instruction.

Canonical conventions (both directions follow them):

* `size` is the operand size; it is `W64` for instructions without one (branches, `ret`,
  `nop`, SSE moves and arithmetic, the FMA3 forms). For `movsx`/`movzx` the source width is in
  the mnemonic; for `movd`/`movq` between GPRs and xmm registers, `size` is the GPR width.
* `addr` is `W32` only when an `0x67` prefix is emitted: a memory operand or a string
  instruction at a 32-bit address size, or `jecxz`. Otherwise it is `W64`.
* An immediate of the operand size is kept as a signed value of that width (so `$255` and `$-1`
  are the same 8-bit immediate); an 8-bit count or selector (shift counts, bit offsets, `shld`,
  `pshufd`, `rorx`) is kept unsigned, in `[0, 255]`.
* A displacement is kept as a signed 32-bit value (a symbolic one as the 32-bit field it fills),
  except the absolute address of a `moffs` accumulator move, a signed 64-bit value beyond the
  32-bit range; a branch target is kept as its displacement
  from the end of the instruction (Kraken's `.rel` convention).
-/

@[expose] public section

namespace X86Asm.Encode

/-- The eight binary ALU operations, in opcode order (`/digit` of `80`/`81`/`83`). -/
inductive AluOp where
  | add | or | adc | sbb | and | sub | xor | cmp
  deriving DecidableEq, Repr, Inhabited

def AluOp.digit : AluOp → Nat
  | .add => 0 | .or => 1 | .adc => 2 | .sbb => 3 | .and => 4 | .sub => 5 | .xor => 6 | .cmp => 7

def AluOp.ofDigit : Nat → AluOp
  | 0 => .add | 1 => .or | 2 => .adc | 3 => .sbb | 4 => .and | 5 => .sub | 6 => .xor | _ => .cmp

/-- The unary group-3 operations of `F6`/`F7` (`/2`–`/7`). -/
inductive UnOp where
  | not | neg | mul | imul | div | idiv
  deriving DecidableEq, Repr, Inhabited

def UnOp.digit : UnOp → Nat
  | .not => 2 | .neg => 3 | .mul => 4 | .imul => 5 | .div => 6 | .idiv => 7

/-- Shifts and rotates (`/digit` of `C0`/`C1`/`D0`–`D3`). -/
inductive ShiftOp where
  | rol | ror | rcl | rcr | shl | shr | sar
  deriving DecidableEq, Repr, Inhabited

def ShiftOp.digit : ShiftOp → Nat
  | .rol => 0 | .ror => 1 | .rcl => 2 | .rcr => 3 | .shl => 4 | .shr => 5 | .sar => 7

/-- Bit scans and counts: `0F BC`/`0F BD`/`0F B8`, with `F3` for the counting forms. -/
inductive ScanOp where
  | bsf | bsr | popcnt | lzcnt | tzcnt
  deriving DecidableEq, Repr, Inhabited

/-- The bit tests `bt`, `bts`, `btr`, `btc` (`/digit` 4–7 of `0F BA`). -/
inductive BtOp where
  | bt | bts | btr | btc
  deriving DecidableEq, Repr, Inhabited

def BtOp.digit : BtOp → Nat
  | .bt => 4 | .bts => 5 | .btr => 6 | .btc => 7

def BtOp.ofDigit : Nat → BtOp
  | 4 => .bt | 5 => .bts | 6 => .btr | _ => .btc

/-- Legacy SSE moves with a load form (`reg, r/m`) and a store form (`r/m, reg`). -/
inductive SseMov where
  | movups | movaps | movapd | movdqa | movdqu | movss | movsd
  deriving DecidableEq, Repr, Inhabited

/-- Legacy SSE/SSE2 operations `xmm, xmm/m`: packed arithmetic and bitwise operations (`m128`),
and the scalar floating-point arithmetic, conversions between `ss` and `sd`, and comparisons
(`m32` for `ss`, `m64` for `sd`). -/
inductive SseOp where
  | addps | subps | paddd
  | andps | andpd | andnps | andnpd | orps | orpd | xorps | xorpd
  | pand | pandn | por | pxor
  | addss | addsd | subss | subsd | mulss | mulsd | divss | divsd | sqrtss | sqrtsd
  | minss | minsd | maxss | maxsd | cvtss2sd | cvtsd2ss | ucomiss | ucomisd | comiss | comisd
  deriving DecidableEq, Repr, Inhabited

/-- The ADX additions with carry (`66`/`F3 0F 38 F6`): `adcx` through CF, `adox` through OF. -/
inductive AdxOp where
  | adcx | adox
  deriving DecidableEq, Repr, Inhabited

/-- The BMI2 shifts without flags (`VEX.LZ.{66,F3,F2}.0F38 F7`). -/
inductive ShiftXOp where
  | shlx | sarx | shrx
  deriving DecidableEq, Repr, Inhabited

/-- The FMA3 fused multiply-add operations: `fmadd` (`a * b + c`), `fmsub` (`a * b - c`),
`fnmadd` (`-(a * b) + c`) and `fnmsub` (`-(a * b) - c`), with one rounding. -/
inductive FmaOp where
  | fmadd | fmsub | fnmadd | fnmsub
  deriving DecidableEq, Repr, Inhabited

/-- The operand order of an FMA3 instruction (`dst, src2, src3` in Intel order): `132` is
`dst * src3 ± src2`, `213` is `src2 * dst ± src3` and `231` is `src2 * src3 ± dst`. -/
inductive FmaOrder where
  | o132 | o213 | o231
  deriving DecidableEq, Repr, Inhabited

/-- Normalised mnemonics. -/
inductive Mnem where
  | alu (op : AluOp)
  | test
  | mov
  | movsx (src : Width)
  | movzx (src : Width)
  | lea
  | xchg
  | xadd
  | cmpxchg
  | cmpxchg16b
  | unary (op : UnOp)
  | inc
  | dec
  /-- `imul r, r/m` (`0F AF`). -/
  | imul2
  /-- `imul r, r/m, imm` (`6B`/`69`); also the two-operand immediate form `imul $i, r`. -/
  | imul3
  | shift (op : ShiftOp)
  | shld
  | shrd
  /-- `bt`/`bts`/`btr`/`btc r/m, r` (`0F A3`/`AB`/`B3`/`BB`) and `r/m, imm8` (`0F BA /4`–`/7`). -/
  | bt (op : BtOp)
  | scan (op : ScanOp)
  | bswap
  | cmov (cc : CondCode)
  | set (cc : CondCode)
  | jcc (cc : CondCode)
  | jmp
  | call
  | jrcxz
  | ret
  | push
  | pop
  | leave
  /-- `cbtw`/`cwtl`/`cltq` by operand size. -/
  | cbw
  /-- `cwtd`/`cltd`/`cqto` by operand size. -/
  | cwd
  | movs
  | stos
  | ud2
  | hlt
  | endbr64
  | mfence
  | nop (len : Nat)
  | cld
  | std
  | prefetch (h : PrefetchLevel)
  | sseMov (op : SseMov)
  | sseOp (op : SseOp)
  | pshufd
  /-- `movd`/`movq` from a GPR or memory into an xmm register. -/
  | movdIn
  /-- `movd`/`movq` from an xmm register to a GPR or memory. -/
  | movdOut
  /-- `movq` between xmm registers. -/
  | movqXX
  /-- `cvtsi2ss`/`cvtsi2sd xmm, r/m32|64`: `size` is the integer width. -/
  | cvtsi2ss
  | cvtsi2sd
  /-- `cvttss2si`/`cvttsd2si r32|64, xmm/m`: `size` is the integer width. -/
  | cvttss2si
  | cvttsd2si
  /-- `adcx`/`adox r, r/m` (32 or 64 bits). -/
  | adx (op : AdxOp)
  /-- `mulx hi, lo, r/m` (BMI2, VEX; `lo` in `VEX.vvvv`). -/
  | mulx
  /-- `rorx r, r/m, imm8` (BMI2, VEX). -/
  | rorx
  /-- `shlx`/`sarx`/`shrx r, r/m, count` (BMI2, VEX; the count register in `VEX.vvvv`). -/
  | shiftx (op : ShiftXOp)
  /-- The FMA3 scalar fused multiply-adds `xmm, xmm, xmm/m` (VEX, `sd` for double precision:
  `m64` and `VEX.W1`; otherwise `ss`, `m32` and `VEX.W0`; `src2` in `VEX.vvvv`). -/
  | fma (op : FmaOp) (order : FmaOrder) (sd : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- A memory operand. -/
structure Mem (V : Type) where
  base : Option RegOrRip
  index : Option AddrIndex
  disp : V
  seg : Option Segment := none
  deriving DecidableEq, Repr

/-- An operand. Branch displacements, counts and immediates are all `imm`. -/
inductive Arg (V : Type) where
  | reg (r : RegW)
  | xmm (n : Nat)
  | mem (m : Mem V)
  | imm (v : V)
  deriving DecidableEq, Repr

/-- A normalised instruction (see the module docstring). -/
structure NormInstr (V : Type) where
  mnem : Mnem
  size : Width := .W64
  addr : Width := .W64
  lock : Bool := false
  rep : Bool := false
  /-- `notrack`, on an indirect `jmp` or `call`. -/
  notrack : Bool := false
  args : List (Arg V) := []
  deriving DecidableEq, Repr

instance {V} [Inhabited V] : Inhabited (NormInstr V) := ⟨{ mnem := .ret }⟩

def Mem.map {V W} (f : V → W) (m : Mem V) : Mem W := { m with disp := f m.disp }

def Arg.map {V W} (f : V → W) : Arg V → Arg W
  | .reg r => .reg r
  | .xmm n => .xmm n
  | .mem m => .mem (m.map f)
  | .imm v => .imm (f v)

def NormInstr.hasMem {V} (i : NormInstr V) : Bool :=
  i.args.any fun | .mem _ => true | _ => false

/-- How an immediate operand is kept and checked: of the operand size (signed, sign-extended
from 8 or 32 bits where the opcode does so), an unsigned 8-bit count/selector, or a branch
displacement. -/
inductive ImmKind where
  | opsize (w : Width)
  | u8
  | rel
  deriving DecidableEq, Repr

/-- The kind of the immediate operands of an instruction with this mnemonic and size. -/
def immKind (m : Mnem) (w : Width) : ImmKind :=
  match m with
  | .shift _ | .shld | .shrd | .bt _ | .pshufd | .rorx => .u8
  | .jcc _ | .jmp | .call | .jrcxz => .rel
  | _ => .opsize w

/-- The canonical form of a constant immediate of kind `k`: signed of the operand width, or
unsigned 8-bit. -/
def ImmKind.canon : ImmKind → Int → Int
  | .opsize w, v => signed w.bits v
  | .u8, v => v % 256
  | .rel, v => signed 64 v

end X86Asm.Encode
