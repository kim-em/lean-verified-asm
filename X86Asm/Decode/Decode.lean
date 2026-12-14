/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Encode.Lower

/-!
# Decoder

`decode : ByteArray → (pc : Nat) → Except DecodeError (NormInstr Int × Nat)` decodes the
instruction at offset `pc` into a normalised, resolved instruction and its length. It covers the
encoder's output language, and also accepts the obvious alternative encodings of the same
instructions (8- or 32-bit displacements and immediates whatever their value, the `8A`/`8B`
register-to-register forms of `mov`, legacy prefixes in any order), so that GNU `as`'s choices
decode too. It rejects bytes outside that language with `DecodeError.invalid`, including
prefixes that an instruction doesn't use (a stray `0x66`, `REX.W`, `rep`, segment override or
`0x67`) and `lock` where the encoder rejects it (an instruction that isn't lockable, or one
without a memory destination).

Branch targets are decoded as their displacement from the end of the instruction (Kraken's `.rel`
convention), so decoding doesn't depend on `pc` except through the bytes it reads.

The core is `decodeList` on a list of bytes, which is what the round-trip theorems are about.
-/

@[expose] public section

namespace X86Asm.Decode

open X86Asm.Encode

/-- Why bytes don't decode. -/
inductive DecodeError where
  /-- The bytes end in the middle of an instruction. -/
  | truncated
  /-- The bytes are outside the decoder's language. -/
  | invalid (what : String)
  deriving DecidableEq, Repr, Inhabited

instance : ToString DecodeError where
  toString
    | .truncated => "truncated instruction"
    | .invalid w => s!"invalid or unsupported encoding: {w}"

abbrev D := StateT (List UInt8) (Except DecodeError)

def fail {α} (what : String) : D α := throw (.invalid what)

/-- The next byte. -/
def byte : D Nat := do
  match ← get with
  | [] => throw .truncated
  | b :: rest => set rest; return b.toNat

/-- `n` bytes, little-endian, as an unsigned number. -/
def leNat : Nat → D Nat
  | 0 => pure 0
  | n + 1 => do
    let b ← byte
    let r ← leNat n
    return b + 256 * r

/-- `n` bytes, little-endian, unsigned, as an integer. -/
def leU (n : Nat) : D Int := do return ((← leNat n : Nat) : Int)

/-- `n` bytes, little-endian, sign-extended. -/
def leInt (n : Nat) : D Int := do return signed (8 * n) (← leNat n)

/-- Legacy prefixes, in any order, each at most once, except that `66` may repeat (and `2E`
occur), which `done` allows on `nop` only. -/
def parsePrefixes (p : Prefixes) : List UInt8 → Except DecodeError (Prefixes × List UInt8)
  | [] => .ok (p, [])
  | b :: rest =>
    let dup := Except.error (.invalid "repeated prefix")
    match b.toNat with
    | 0x64 => if p.seg.isNone then parsePrefixes { p with seg := some .fs } rest else dup
    | 0x65 => if p.seg.isNone then parsePrefixes { p with seg := some .gs } rest else dup
    | 0x67 => if !p.addr32 then parsePrefixes { p with addr32 := true } rest else dup
    | 0x66 => if !p.opsize then parsePrefixes { p with opsize := true } rest
      else parsePrefixes { p with extra66 := p.extra66 + 1 } rest
    | 0x2E => if !p.cs then parsePrefixes { p with cs := true } rest else dup
    | 0xF0 => if !p.lock then parsePrefixes { p with lock := true } rest else dup
    | 0xF2 => if p.rep.isNone then parsePrefixes { p with rep := some .f2 } rest else dup
    | 0xF3 => if p.rep.isNone then parsePrefixes { p with rep := some .f3 } rest else dup
    | 0x3E => if !p.notrack then parsePrefixes { p with notrack := true } rest else dup
    | 0x26 | 0x36 => .error (.invalid "an ES/SS segment prefix")
    | _ => .ok (p, b :: rest)

/-- The decoding context: legacy prefixes and the REX prefix. -/
structure Ctx where
  pfx : Prefixes
  rex : Option Rex

namespace Ctx
def hasRex (c : Ctx) : Bool := c.rex.isSome
def w (c : Ctx) : Bool := c.rex.any (·.w)
def r (c : Ctx) : Nat := if c.rex.any (·.r) then 8 else 0
def x (c : Ctx) : Nat := if c.rex.any (·.x) then 8 else 0
def b (c : Ctx) : Nat := if c.rex.any (·.b) then 8 else 0
def aw (c : Ctx) : Width := if c.pfx.addr32 then .W32 else .W64
/-- The operand size of an instruction with a byte form (`byteOp`) or the standard
16/32/64-bit forms. -/
def size (c : Ctx) (byteOp : Bool) : Width :=
  if byteOp then .W8 else if c.w then .W64 else if c.pfx.opsize then .W16 else .W32
/-- The operand size of push/pop (64 by default, 16 with `0x66`). -/
def size64 (c : Ctx) : Width := if c.pfx.opsize then .W16 else .W64
end Ctx

def ModRM.read : D ModRM := do
  let b ← byte
  return ⟨b / 64, b / 8 % 8, b % 8⟩

def scaleOf : Nat → Width
  | 0 => .W8 | 1 => .W16 | 2 => .W32 | _ => .W64

/-- A memory operand (`md ≠ 3`), with its SIB byte and displacement. -/
def readMem (c : Ctx) (m : ModRM) : D (Mem Int) := do
  let seg := c.pfx.seg
  if m.rm = 4 then
    let s ← byte
    let scale := s / 64
    let idx := s / 8 % 8 + c.x
    let base := s % 8
    let index ← if idx = 4 then
        if scale = 0 then pure none else fail "a scaled SIB without an index"
      else pure (some ⟨Reg64.ofNum idx, scaleOf scale⟩)
    if base = 5 ∧ m.md = 0 then
      return { base := none, index, disp := ← leInt 4, seg }
    let disp ← match m.md with
      | 0 => pure 0
      | 1 => leInt 1
      | _ => leInt 4
    return { base := some (.reg (Reg64.ofNum (base + c.b))), index, disp, seg }
  else if m.rm = 5 ∧ m.md = 0 then
    return { base := some .rip, index := none, disp := ← leInt 4, seg }
  else
    let disp ← match m.md with
      | 0 => pure 0
      | 1 => leInt 1
      | _ => leInt 4
    return { base := some (.reg (Reg64.ofNum (m.rm + c.b))), index := none, disp, seg }

/-- The r/m operand as a general-purpose register of width `w` or memory. -/
def rmGpr (c : Ctx) (w : Width) (m : ModRM) : D (Arg Int) :=
  if m.md = 3 then pure (.reg (regOfNum w (m.rm + c.b) c.hasRex)) else .mem <$> readMem c m

/-- The r/m operand as an xmm register or memory. -/
def rmXmm (c : Ctx) (m : ModRM) : D (Arg Int) :=
  if m.md = 3 then pure (.xmm (m.rm + c.b)) else .mem <$> readMem c m

/-- The r/m operand, which must be memory. -/
def rmMem (c : Ctx) (m : ModRM) : D (Arg Int) :=
  if m.md = 3 then fail "a register where memory is required" else .mem <$> readMem c m

def regGpr (c : Ctx) (w : Width) (m : ModRM) : Arg Int := .reg (regOfNum w (m.reg + c.r) c.hasRex)

def regXmm (c : Ctx) (m : ModRM) : Arg Int := .xmm (m.reg + c.r)

/-- An operand-size immediate (`iz`: 2 bytes at 16 bits, else 4). -/
def immZ (w : Width) : D Int :=
  match w with
  | .W8 => leInt 1
  | .W16 => leInt 2
  | _ => leInt 4

/-- Which prefixes an instruction uses: `0x66`, `F2`/`F3`, `REX.W`. -/
structure Uses where
  opsize : Bool := false
  rep : Bool := false
  w : Bool := false

/-- An instruction with an operand size uses `0x66` and `REX.W`. -/
def sized : Uses := { opsize := true, w := true }

/-- The decoded instruction, after checking that every prefix present was used. -/
def done (c : Ctx) (u : Uses) (mnem : Mnem) (size : Width) (args : List (Arg Int))
    (rep := false) : D (NormInstr Int) := do
  if c.pfx.opsize ∧ !u.opsize then fail "an unused 0x66 prefix"
  if c.pfx.rep.isSome ∧ !u.rep then fail "an unused F2/F3 prefix"
  if c.w ∧ !u.w then fail "an unused REX.W"
  let n : NormInstr Int :=
    { mnem, size, addr := c.aw, lock := c.pfx.lock, rep, notrack := c.pfx.notrack, args }
  if c.pfx.addr32 ∧ !(n.hasMem || mnem.usesAddrSize) then fail "an unused 0x67 prefix"
  if c.pfx.seg.isSome ∧ !n.hasMem then fail "a segment prefix without a memory operand"
  -- `3E` is `notrack` on an indirect branch (and a DS override, which the encoder never emits,
  -- elsewhere).
  if !n.notrackOk then fail "a 3E prefix other than notrack on an indirect jmp or call"
  if (c.pfx.cs || c.pfx.extra66 != 0) ∧ !(mnem matches .nop _) then
    fail "a CS or repeated 66 prefix outside nop"
  if c.pfx.lock ∧ !(mnem.lockable && (args.head?.map Arg.isMem).getD false) then
    fail "a lock prefix on an instruction that isn't lockable or has no memory destination"
  return n

def accOf (w : Width) : Arg Int := .reg ⟨w, .low .rax w⟩

def clReg : Arg Int := .reg ⟨.W8, .low .rcx .W8⟩

def shiftOf : Nat → D ShiftOp
  | 0 => pure .rol | 1 => pure .ror | 2 => pure .rcl | 3 => pure .rcr | 4 => pure .shl
  | 5 => pure .shr | 7 => pure .sar | _ => fail "shift group /6"

def unaryOf : Nat → D UnOp
  | 2 => pure .not | 3 => pure .neg | 4 => pure .mul | 5 => pure .imul | 6 => pure .div
  | 7 => pure .idiv | _ => fail "group 3 /1"

def prefetchOf : Nat → D PrefetchLevel
  | 0 => pure .nta | 1 => pure .t0 | 2 => pure .t1 | 3 => pure .t2 | _ => fail "0F 18 /4-/7"

/-- The mandatory prefix of an SSE opcode: none, `66`, `F3` or `F2`. -/
inductive Mand where
  | none | p66 | f3 | f2
  deriving DecidableEq

def Ctx.mand (c : Ctx) : D Mand :=
  match c.pfx.opsize, c.pfx.rep with
  | false, none => pure .none
  | true, none => pure .p66
  | false, some .f3 => pure .f3
  | false, some .f2 => pure .f2
  | true, some _ => fail "both 66 and F2/F3"

/-- Two-byte opcodes `0F xx`. `total` is the length of the input, to compute the length of
`nop`. -/
def decode0F (c : Ctx) (total : Nat) : D (NormInstr Int) := do
  let o ← byte
  let mand : Uses := { opsize := true, rep := true }
  -- Opcode groups indexed by a condition code or register come first.
  if 0x40 ≤ o ∧ o < 0x50 then
    let w := c.size false
    let m ← ModRM.read
    done c sized (.cmov (CondCode.ofNum (o - 0x40))) w [regGpr c w m, ← rmGpr c w m]
  else if 0x80 ≤ o ∧ o < 0x90 then
    done c {} (.jcc (CondCode.ofNum (o - 0x80))) .W64 [.imm (← leInt 4)]
  else if 0x90 ≤ o ∧ o < 0xA0 then
    let m ← ModRM.read
    unless m.reg = 0 do fail "setcc with a nonzero ModRM.reg"
    done c {} (.set (CondCode.ofNum (o - 0x90))) .W8 [← rmGpr c .W8 m]
  else if 0xC8 ≤ o ∧ o < 0xD0 then
    let w := c.size false
    -- The SDM leaves a 16-bit `bswap` undefined; the encoder rejects it.
    if w = .W16 then fail "a 16-bit bswap"
    done c sized .bswap w [.reg (regOfNum w (o - 0xC8 + c.b) c.hasRex)]
  else
  match o with
  | 0x0B => done c {} .ud2 .W64 []
  | 0x10 | 0x11 =>
    let op ← match ← c.mand with
      | .none => pure SseMov.movups | .f3 => pure .movss | .f2 => pure .movsd
      | .p66 => fail "movupd"
    let m ← ModRM.read
    if o = 0x10 then done c mand (.sseMov op) .W64 [regXmm c m, ← rmXmm c m]
    else done c mand (.sseMov op) .W64 [← rmXmm c m, regXmm c m]
  | 0x18 =>
    let m ← ModRM.read
    let h ← prefetchOf m.reg
    done c {} (.prefetch h) .W64 [← rmMem c m]
  | 0x1E =>
    if c.pfx.rep = some .f3 ∧ !c.pfx.opsize then
      if (← byte) = 0xFA then done c mand .endbr64 .W64 [] else fail "F3 0F 1E without FA"
    else fail "0F 1E"
  | 0x1F =>
    let m ← ModRM.read
    unless m.reg = 0 do fail "0F 1F /1-/7"
    -- The operand has no effect; GNU `as` also accepts a register (`nopl %eax`).
    discard <| rmGpr c .W32 m
    let len := total - (← get).length
    done c { opsize := true } (.nop len) .W64 []
  | 0x28 | 0x29 =>
    let op ← match ← c.mand with
      | .none => pure SseMov.movaps | .p66 => pure .movapd | _ => fail "F2/F3 0F 28"
    let m ← ModRM.read
    if o = 0x28 then done c mand (.sseMov op) .W64 [regXmm c m, ← rmXmm c m]
    else done c mand (.sseMov op) .W64 [← rmXmm c m, regXmm c m]
  | 0x2A =>
    let op ← match ← c.mand with
      | .f3 => pure Mnem.cvtsi2ss | .f2 => pure .cvtsi2sd | _ => fail "cvtpi2ps/cvtpi2pd (MMX)"
    let w := if c.w then Width.W64 else .W32
    let m ← ModRM.read
    done c { mand with w := true } op w [regXmm c m, ← rmGpr c w m]
  | 0x2C =>
    let op ← match ← c.mand with
      | .f3 => pure Mnem.cvttss2si | .f2 => pure .cvttsd2si | _ => fail "cvttps2pi/cvttpd2pi (MMX)"
    let w := if c.w then Width.W64 else .W32
    let m ← ModRM.read
    done c { mand with w := true } op w [regGpr c w m, ← rmXmm c m]
  | 0x2E | 0x2F | 0x51 | 0x54 | 0x55 | 0x56 | 0x57 | 0x58 | 0x59 | 0x5A | 0x5C | 0x5D | 0x5E
  | 0x5F | 0xDB | 0xDF | 0xEB | 0xEF | 0xFE =>
    let op ← match o, ← c.mand with
      | 0x58, .none => pure SseOp.addps | 0x5C, .none => pure .subps
      | 0xFE, .p66 => pure .paddd
      | 0x54, .none => pure .andps | 0x54, .p66 => pure .andpd
      | 0x55, .none => pure .andnps | 0x55, .p66 => pure .andnpd
      | 0x56, .none => pure .orps | 0x56, .p66 => pure .orpd
      | 0x57, .none => pure .xorps | 0x57, .p66 => pure .xorpd
      | 0xDB, .p66 => pure .pand | 0xDF, .p66 => pure .pandn
      | 0xEB, .p66 => pure .por | 0xEF, .p66 => pure .pxor
      | 0x58, .f3 => pure .addss | 0x58, .f2 => pure .addsd
      | 0x5C, .f3 => pure .subss | 0x5C, .f2 => pure .subsd
      | 0x59, .f3 => pure .mulss | 0x59, .f2 => pure .mulsd
      | 0x5E, .f3 => pure .divss | 0x5E, .f2 => pure .divsd
      | 0x51, .f3 => pure .sqrtss | 0x51, .f2 => pure .sqrtsd
      | 0x5D, .f3 => pure .minss | 0x5D, .f2 => pure .minsd
      | 0x5F, .f3 => pure .maxss | 0x5F, .f2 => pure .maxsd
      | 0x5A, .f3 => pure .cvtss2sd | 0x5A, .f2 => pure .cvtsd2ss
      | 0x2E, .none => pure .ucomiss | 0x2E, .p66 => pure .ucomisd
      | 0x2F, .none => pure .comiss | 0x2F, .p66 => pure .comisd
      | _, _ => fail "an unsupported SSE arithmetic opcode"
    let m ← ModRM.read
    done c mand (.sseOp op) .W64 [regXmm c m, ← rmXmm c m]
  | 0x6E =>
    unless (← c.mand) = .p66 do fail "0F 6E without 66"
    let w := if c.w then Width.W64 else .W32
    let m ← ModRM.read
    done c { mand with w := true } .movdIn w [regXmm c m, ← rmGpr c w m]
  | 0x6F | 0x7F =>
    let op ← match ← c.mand with
      | .p66 => pure SseMov.movdqa | .f3 => pure .movdqu | _ => fail "an MMX movq"
    let m ← ModRM.read
    if o = 0x6F then done c mand (.sseMov op) .W64 [regXmm c m, ← rmXmm c m]
    else done c mand (.sseMov op) .W64 [← rmXmm c m, regXmm c m]
  | 0x70 =>
    unless (← c.mand) = .p66 do fail "pshufw/pshufhw/pshuflw"
    let m ← ModRM.read
    let src ← rmXmm c m
    done c mand .pshufd .W64 [regXmm c m, src, .imm (← leU 1)]
  | 0x7E =>
    match ← c.mand with
    | .p66 =>
      let w := if c.w then Width.W64 else .W32
      let m ← ModRM.read
      done c { mand with w := true } .movdOut w [← rmGpr c w m, regXmm c m]
    | .f3 =>
      let m ← ModRM.read
      if m.md = 3 then done c mand .movqXX .W64 [regXmm c m, ← rmXmm c m]
      else done c mand .movdIn .W64 [regXmm c m, ← rmMem c m]
    | _ => fail "an MMX movd"
  | 0xD6 =>
    unless (← c.mand) = .p66 do fail "0F D6 without 66"
    let m ← ModRM.read
    -- The register form is `movq %xmm(reg), %xmm(rm)`, the same instruction as `F3 0F 7E`.
    if m.md = 3 then done c mand .movqXX .W64 [← rmXmm c m, regXmm c m]
    else done c mand .movdOut .W64 [← rmMem c m, regXmm c m]
  | 0x38 =>
    -- `adcx` (`66 0F 38 F6`) and `adox` (`F3 0F 38 F6`): 32 bits, or 64 with `REX.W`.
    if (← byte) = 0xF6 then
      let op ← match ← c.mand with
        | .p66 => pure AdxOp.adcx | .f3 => pure .adox | _ => fail "0F 38 F6 without 66 or F3"
      let w := if c.w then Width.W64 else .W32
      let m ← ModRM.read
      done c { mand with w := true } (.adx op) w [regGpr c w m, ← rmGpr c w m]
    else fail "0F 38 other than F6"
  | 0xAE =>
    if (← byte) = 0xF0 then done c {} .mfence .W64 [] else fail "0F AE other than mfence"
  | 0xAF =>
    let w := c.size false
    let m ← ModRM.read
    done c sized .imul2 w [regGpr c w m, ← rmGpr c w m]
  | 0xA4 | 0xA5 | 0xAC | 0xAD =>
    let w := c.size false
    let m ← ModRM.read
    let dst ← rmGpr c w m
    let cnt ← if o % 2 = 0 then Arg.imm <$> leU 1 else pure clReg
    done c sized (if o < 0xA8 then .shld else .shrd) w [dst, regGpr c w m, cnt]
  | 0xB0 | 0xB1 | 0xC0 | 0xC1 =>
    let w := c.size (o % 2 = 0)
    let m ← ModRM.read
    done c sized (if o < 0xC0 then .cmpxchg else .xadd) w [← rmGpr c w m, regGpr c w m]
  | 0xB6 | 0xB7 | 0xBE | 0xBF =>
    let w := c.size false
    let sw := if o % 2 = 0 then Width.W8 else .W16
    let m ← ModRM.read
    done c sized (if o < 0xB8 then .movzx sw else .movsx sw) w [regGpr c w m, ← rmGpr c sw m]
  | 0xB8 | 0xBC | 0xBD =>
    let op ← match o, c.pfx.rep with
      | 0xB8, some .f3 => pure ScanOp.popcnt | 0xBC, some .f3 => pure .tzcnt
      | 0xBD, some .f3 => pure .lzcnt | 0xBC, none => pure .bsf | 0xBD, none => pure .bsr
      | _, _ => fail "0F B8 without F3, or F2 on a bit scan"
    let w := c.size false
    let m ← ModRM.read
    done c { sized with rep := true } (.scan op) w [regGpr c w m, ← rmGpr c w m]
  | 0xBA =>
    let w := c.size false
    let m ← ModRM.read
    unless 4 ≤ m.reg do fail "0F BA /0-/3"
    let dst ← rmGpr c w m
    done c sized (.bt (BtOp.ofDigit m.reg)) w [dst, .imm (← leU 1)]
  | 0xA3 | 0xAB | 0xB3 | 0xBB =>
    let w := c.size false
    let m ← ModRM.read
    done c sized (.bt (BtOp.ofDigit ((o - 0xA3) / 8 + 4))) w [← rmGpr c w m, regGpr c w m]
  | 0xC7 =>
    let m ← ModRM.read
    unless m.reg = 1 ∧ c.w do fail "cmpxchg8b or another 0F C7 form"
    done c { w := true } .cmpxchg16b .W64 [← rmMem c m]
  | _ => fail s!"0F {o}"

/-- The FMA3 operation and order of a `VEX.66.0F38` opcode (the inverse of `fmaOpcode`). -/
def fmaOfOpcode (o : Nat) : Option (FmaOp × FmaOrder) :=
  let ord? : Option FmaOrder :=
    if 0x99 ≤ o ∧ o < 0xA0 then some .o132 else if 0xA9 ≤ o ∧ o < 0xB0 then some .o213
    else if 0xB9 ≤ o ∧ o < 0xC0 then some .o231 else none
  let op? : Option FmaOp :=
    match o % 16 with
    | 9 => some .fmadd | 11 => some .fmsub | 13 => some .fnmadd | 15 => some .fnmsub | _ => none
  match ord?, op? with
  | some ord, some op => some (op, ord)
  | _, _ => none

/-- The opcode after a three-byte VEX prefix (SDM Vol. 2A, §2.3.5), with the context `c` whose
REX bits are VEX's `W`, `R`, `X`, `B`, the opcode map `map`, the register `v` of `VEX.vvvv`,
`VEX.L` and the implied prefix `pp`: the general-purpose BMI2 forms, whose `L` is 0 and whose
operand size is 32 bits, or 64 with `W`, and the FMA3 scalar forms (`VEX.66.0F38`, `W` for
`sd`), whose `L` is ignored by the processor but which the encoder (like GNU `as`) writes with
`L = 0`, the only form decoded. -/
def decodeVex (c : Ctx) (map v l pp : Nat) : D (NormInstr Int) := do
  unless l = 0 do fail "VEX.L = 1"
  let o ← byte
  let w := if c.w then Width.W64 else .W32
  let vreg : Arg Int := .reg (regOfNum w v true)
  match map, o, pp with
  | 2, 0xF6, 3 =>
    let m ← ModRM.read
    let s ← rmGpr c w m
    done c { w := true } .mulx w [regGpr c w m, vreg, s]
  | 2, 0xF7, 1 | 2, 0xF7, 2 | 2, 0xF7, 3 =>
    let op := if pp = 1 then ShiftXOp.shlx else if pp = 2 then .sarx else .shrx
    let m ← ModRM.read
    let s ← rmGpr c w m
    done c { w := true } (.shiftx op) w [regGpr c w m, s, vreg]
  | 3, 0xF0, 3 =>
    unless v = 0 do fail "rorx with VEX.vvvv other than 1111"
    let m ← ModRM.read
    let s ← rmGpr c w m
    done c { w := true } .rorx w [regGpr c w m, s, .imm (← leU 1)]
  | 2, o, 1 =>
    match fmaOfOpcode o with
    | some (op, ord) =>
      let m ← ModRM.read
      let s ← rmXmm c m
      done c { w := true } (.fma op ord c.w) .W64 [regXmm c m, .xmm v, s]
    | none => fail "an unsupported VEX instruction"
  | _, _, _ => fail "an unsupported VEX instruction"

/-- One-byte opcodes. -/
def decode1 (c : Ctx) (total : Nat) : D (NormInstr Int) := do
  let o ← byte
  if o < 0x40 ∧ o % 8 < 6 then
    let op := AluOp.ofDigit (o / 8)
    let w := c.size (o % 2 = 0)
    match o % 8 with
    | 0 | 1 =>
      let m ← ModRM.read
      done c sized (.alu op) w [← rmGpr c w m, regGpr c w m]
    | 2 | 3 =>
      let m ← ModRM.read
      done c sized (.alu op) w [regGpr c w m, ← rmGpr c w m]
    | _ => done c sized (.alu op) w [accOf w, .imm (← immZ w)]
  else if 0x50 ≤ o ∧ o < 0x60 then
    let w := c.size64
    let r := Arg.reg (regOfNum w (o % 8 + c.b) c.hasRex)
    done c { opsize := true } (if o < 0x58 then .push else .pop) w [r]
  else if 0x70 ≤ o ∧ o < 0x80 then
    done c {} (.jcc (CondCode.ofNum (o - 0x70))) .W64 [.imm (← leInt 1)]
  else if 0x91 ≤ o ∧ o < 0x98 ∨ o = 0x90 ∧ c.b = 8 then
    let w := c.size false
    done c sized .xchg w [.reg (regOfNum w (o - 0x90 + c.b) c.hasRex), accOf w]
  else if 0xB0 ≤ o ∧ o < 0xC0 then
    let w := c.size (o < 0xB8)
    let r := Arg.reg (regOfNum w (o % 8 + c.b) c.hasRex)
    let v ← if w = .W64 then leInt 8 else immZ w
    done c sized .mov w [r, .imm v]
  else match o with
  | 0x0F => decode0F c total
  | 0x63 =>
    unless c.w do fail "movsxd without REX.W"
    let m ← ModRM.read
    done c sized (.movsx .W32) .W64 [regGpr c .W64 m, ← rmGpr c .W32 m]
  | 0x68 | 0x6A =>
    let w := c.size64
    let v ← if o = 0x6A then leInt 1 else immZ w
    done c { opsize := true } .push w [.imm v]
  | 0x69 | 0x6B =>
    let w := c.size false
    let m ← ModRM.read
    let src ← rmGpr c w m
    let v ← if o = 0x6B then leInt 1 else immZ w
    done c sized .imul3 w [regGpr c w m, src, .imm v]
  | 0x80 | 0x81 | 0x83 =>
    let w := c.size (o = 0x80)
    let m ← ModRM.read
    let dst ← rmGpr c w m
    let v ← if o = 0x81 then immZ w else leInt 1
    done c sized (.alu (AluOp.ofDigit m.reg)) w [dst, .imm v]
  | 0x84 | 0x85 | 0x86 | 0x87 | 0x88 | 0x89 =>
    let w := c.size (o % 2 = 0)
    let m ← ModRM.read
    let mn := if o < 0x86 then Mnem.test else if o < 0x88 then .xchg else .mov
    let dst ← rmGpr c w m
    let src := regGpr c w m
    -- `xchg` of the accumulator with another register is canonically `xchg r, acc`.
    if o = 0x87 ∧ dst = accOf w ∧ src ≠ accOf w then done c sized mn w [src, dst]
    else done c sized mn w [dst, src]
  | 0x8A | 0x8B =>
    let w := c.size (o = 0x8A)
    let m ← ModRM.read
    done c sized .mov w [regGpr c w m, ← rmGpr c w m]
  | 0x8D =>
    let w := c.size false
    let m ← ModRM.read
    done c sized .lea w [regGpr c w m, ← rmMem c m]
  | 0x8F =>
    let m ← ModRM.read
    unless m.reg = 0 do fail "8F /1-/7"
    done c { opsize := true } .pop c.size64 [← rmGpr c c.size64 m]
  | 0x90 =>
    -- The length counts every prefix consumed (`66`, a redundant REX).
    let len := total - (← get).length
    done c { opsize := true } (.nop len) .W64 []
  | 0x98 => done c sized .cbw (c.size false) []
  | 0x99 => done c sized .cwd (c.size false) []
  | 0xA0 | 0xA1 | 0xA2 | 0xA3 =>
    -- `moffs`: the accumulator and an absolute address of the address size.
    let w := c.size (o % 2 = 0)
    let disp ← if c.pfx.addr32 then leInt 4 else leInt 8
    let mem := Arg.mem { base := none, index := none, disp, seg := c.pfx.seg }
    done c sized .mov w (if o < 0xA2 then [accOf w, mem] else [mem, accOf w])
  | 0xA4 | 0xA5 | 0xAA | 0xAB =>
    let rep ← match c.pfx.rep with
      | none => pure false | some .f3 => pure true | some .f2 => fail "repne on movs/stos"
    done c { sized with rep := true } (if o < 0xA8 then .movs else .stos) (c.size (o % 2 = 0)) []
      (rep := rep)
  | 0xA8 | 0xA9 =>
    let w := c.size (o = 0xA8)
    done c sized .test w [accOf w, .imm (← immZ w)]
  | 0xC0 | 0xC1 | 0xD0 | 0xD1 | 0xD2 | 0xD3 =>
    let w := c.size (o % 2 = 0)
    let m ← ModRM.read
    let op ← shiftOf m.reg
    let dst ← rmGpr c w m
    let cnt ← if o < 0xD0 then Arg.imm <$> leU 1 else if o < 0xD2 then pure (.imm 1) else pure clReg
    done c sized (.shift op) w [dst, cnt]
  | 0xC3 => done c {} .ret .W64 []
  | 0xC4 =>
    -- A three-byte VEX prefix: `66`, `F2`, `F3`, `lock` and REX may not precede it (`done`
    -- also rejects an unused `66`, `F2`/`F3` or `lock`, but not a REX without W).
    if c.hasRex || c.pfx.opsize || c.pfx.rep.isSome || c.pfx.lock then
      fail "a VEX prefix after a REX, 66, F2, F3 or F0 prefix"
    let p1 ← byte
    let p2 ← byte
    let vc : Ctx := { pfx := c.pfx, rex := some { w := p2 / 128 = 1, r := p1 / 128 = 0,
                                                  x := p1 / 64 % 2 = 0, b := p1 / 32 % 2 = 0 } }
    decodeVex vc (p1 % 32) (15 - p2 / 8 % 16) (p2 / 4 % 2) (p2 % 4)
  | 0xC6 | 0xC7 =>
    let w := c.size (o = 0xC6)
    let m ← ModRM.read
    unless m.reg = 0 do fail "C6/C7 /1-/7"
    let dst ← rmGpr c w m
    done c sized .mov w [dst, .imm (← immZ w)]
  | 0xC9 => done c { opsize := true } .leave c.size64 []
  | 0xE3 => done c {} .jrcxz .W64 [.imm (← leInt 1)]
  | 0xE8 => done c {} .call .W64 [.imm (← leInt 4)]
  | 0xE9 => done c {} .jmp .W64 [.imm (← leInt 4)]
  | 0xEB => done c {} .jmp .W64 [.imm (← leInt 1)]
  | 0xF4 => done c {} .hlt .W64 []
  | 0xF6 | 0xF7 =>
    let w := c.size (o = 0xF6)
    let m ← ModRM.read
    if m.reg = 0 then
      let dst ← rmGpr c w m
      done c sized .test w [dst, .imm (← immZ w)]
    else
      let op ← unaryOf m.reg
      done c sized (.unary op) w [← rmGpr c w m]
  | 0xFC => done c {} .cld .W64 []
  | 0xFD => done c {} .std .W64 []
  | 0xFE | 0xFF =>
    let m ← ModRM.read
    match o, m.reg with
    | _, 0 | _, 1 =>
      let w := c.size (o = 0xFE)
      done c sized (if m.reg = 0 then .inc else .dec) w [← rmGpr c w m]
    | 0xFF, 2 => done c {} .call .W64 [← rmGpr c .W64 m]
    | 0xFF, 4 => done c {} .jmp .W64 [← rmGpr c .W64 m]
    | 0xFF, 6 => done c { opsize := true } .push c.size64 [← rmGpr c c.size64 m]
    | _, _ => fail "an unsupported FE/FF form"
  | _ => fail s!"opcode {o}"

/-- Decode the instruction at the start of `bs`, without the length limit. -/
def decodeCore (bs : List UInt8) : Except DecodeError (NormInstr Int × Nat) := do
  let (pfx, rest) ← parsePrefixes {} bs
  let (rex, rest) := match rest with
    | b :: rest' => if 0x40 ≤ b.toNat ∧ b.toNat < 0x50 then
        (some { w := b.toNat / 8 % 2 = 1, r := b.toNat / 4 % 2 = 1, x := b.toNat / 2 % 2 = 1,
                b := b.toNat % 2 = 1 }, rest')
      else (none, rest)
    | [] => (none, [])
  let (n, rest) ← (decode1 { pfx, rex } bs.length).run rest
  return (n, bs.length - rest.length)

/-- Decode the instruction at the start of `bs`: the instruction and its length. An
instruction is at most 15 bytes long (SDM Vol. 2A, chapter 2), so only the first 15 bytes are
read; an instruction that would need more is invalid. -/
def decodeList (bs : List UInt8) : Except DecodeError (NormInstr Int × Nat) :=
  match decodeCore (bs.take 15) with
  | .error .truncated =>
    .error (if 15 < bs.length then .invalid "an instruction longer than 15 bytes" else .truncated)
  | r => r

/-- Decode the instruction at offset `pc` of `bs` (at most 15 bytes are read). -/
def decode (bs : ByteArray) (pc : Nat) : Except DecodeError (NormInstr Int × Nat) :=
  decodeList (bs.extract pc (pc + 15)).data.toList

end X86Asm.Decode
