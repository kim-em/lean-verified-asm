/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Encode.Basic

/-!
# The instruction format

The structured form of an encoded instruction (Intel SDM Vol. 2A, chapter 2, "Instruction
Format"): legacy prefixes, an optional REX prefix, one to three opcode bytes, an optional ModRM
byte, an optional SIB byte, a displacement and an immediate. `Encoding.serialize` lays it out
as bytes, turning symbolic displacement and immediate fields into fixups.

Legacy prefixes are emitted in one fixed order, the order GNU `as` uses: segment override,
or `notrack`, `0x67`, `0x66`, `lock` (`0xF0`), then `0xF2`/`0xF3` (a `rep` prefix or an SSE mandatory
prefix), immediately followed by REX (if any) and the opcode.
-/

@[expose] public section

namespace X86Asm.Encode

/-- `0xF2` or `0xF3`: a `rep` prefix, or the mandatory prefix of an SSE or counting opcode. -/
inductive RepPfx where
  | f2
  | f3
  deriving DecidableEq, Repr, Inhabited

/-- The legacy prefixes of an instruction. -/
structure Prefixes where
  seg : Option Segment := none
  addr32 : Bool := false
  opsize : Bool := false
  lock : Bool := false
  rep : Option RepPfx := none
  /-- A CS segment prefix (`2E`) and repeated `66` prefixes: the decoder accepts these on
  `nop` only (GNU `as` pads with `66 2E 0F 1F …`); the encoder emits its long `nop`s as opcode
  bytes and never sets them. -/
  cs : Bool := false
  extra66 : Nat := 0
  /-- `notrack` (`3E`, the DS segment prefix) on an indirect `jmp` or `call`. GNU `as` emits it
  first, where a segment override would go (the two can't be combined). -/
  notrack : Bool := false
  deriving DecidableEq, Repr, Inhabited

def _root_.Segment.byte : Segment → UInt8
  | .fs => 0x64
  | .gs => 0x65

def RepPfx.byte : RepPfx → UInt8
  | .f2 => 0xF2
  | .f3 => 0xF3

def Prefixes.bytes (p : Prefixes) : List UInt8 :=
  (p.seg.map Segment.byte).toList ++ (if p.notrack then [0x3E] else []) ++ (if p.addr32 then [0x67] else []) ++
    (if p.opsize then [0x66] else []) ++ List.replicate p.extra66 0x66 ++
    (if p.cs then [0x2E] else []) ++ (if p.lock then [0xF0] else []) ++
    (p.rep.map RepPfx.byte).toList

/-- A REX prefix `0100WRXB`. -/
structure Rex where
  w : Bool := false
  r : Bool := false
  x : Bool := false
  b : Bool := false
  deriving DecidableEq, Repr, Inhabited

def Rex.byte (x : Rex) : UInt8 :=
  0x40 + (if x.w then 8 else 0) + (if x.r then 4 else 0) + (if x.x then 2 else 0) +
    (if x.b then 1 else 0)

/-- The three-byte VEX prefix `C4 [R̄ X̄ B̄ m-mmmm] [W v̄v̄v̄v̄ L pp]` (SDM Vol. 2A, §2.3.5): the
inverted REX bits `r`, `x`, `b` (an extended ModRM `reg`, SIB index, ModRM `rm`/SIB base), the
opcode map `map` (`1` = `0F`, `2` = `0F 38`, `3` = `0F 3A`), `W`, the extra register operand
`vvvv` (stored inverted; `1111` when unused), the vector length `L` (`0` here: the GPR forms are
`LZ`) and the implied mandatory prefix `pp` (`0` none, `1` = `66`, `2` = `F3`, `3` = `F2`).

The two-byte form `C5 [R̄ v̄v̄v̄v̄ L pp]` implies map `0F`, `W = 0` and no `X`/`B`, so it can't
express any instruction of the maps `0F 38` and `0F 3A`, which hold all the BMI2 forms the
encoder has (`mulx`, `rorx`, `shlx`, `sarx`, `shrx`): those always take `C4`, as GNU `as`
writes them (observed as a black box, including with the `{vex2}` pseudo-prefix, which `as`
ignores for them). The encoder keeps the VEX prefix at the start of `Encoding.opcode`; no
legacy `66`/`F2`/`F3`/`lock` or REX prefix may precede it. -/
def vexC4 (r x b : Bool) (map : Nat) (w : Bool) (vvvv : Nat) (pp : Nat) : List UInt8 :=
  [0xC4, UInt8.ofNat ((if r then 0 else 0x80) + (if x then 0 else 0x40) + (if b then 0 else 0x20) + map),
   UInt8.ofNat ((if w then 0x80 else 0) + (15 - vvvv) * 8 + pp)]

/-- A ModRM byte: `mod` (2 bits), `reg` (3 bits), `rm` (3 bits). -/
structure ModRM where
  md : Nat
  reg : Nat
  rm : Nat
  deriving DecidableEq, Repr, Inhabited

def ModRM.byte (m : ModRM) : UInt8 := UInt8.ofNat (m.md % 4 * 64 + m.reg % 8 * 8 + m.rm % 8)

/-- A SIB byte: `scale` (2 bits, log₂ of the factor), `index` (3 bits), `base` (3 bits). -/
structure Sib where
  scale : Nat
  index : Nat
  base : Nat
  deriving DecidableEq, Repr, Inhabited

def Sib.byte (s : Sib) : UInt8 := UInt8.ofNat (s.scale % 4 * 64 + s.index % 8 * 8 + s.base % 8)

/-- A displacement or immediate field: absent, a constant of `bytes` bytes (written
little-endian, modulo `2^(8 bytes)`), or a symbol reference that becomes a fixup. -/
inductive Field where
  | none
  | const (bytes : Nat) (v : Int)
  | sym (kind : RelocKind) (s : Kraken.Label) (addend : Int) (anchor : Option Anchor)
  deriving DecidableEq, Repr, Inhabited

def Field.size : Field → Nat
  | .none => 0
  | .const n _ => n
  | .sym k _ _ _ => k.bytes

/-- The low `n` bytes of `x`, little-endian. -/
def leBytesNat : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => UInt8.ofNat x :: leBytesNat n (x / 256)

/-- The `n`-byte little-endian representation of `v` modulo `2^(8n)`. -/
def leBytes (n : Nat) (v : Int) : List UInt8 := leBytesNat n (v % 2 ^ (8 * n)).toNat

def Field.bytes : Field → List UInt8
  | .none => []
  | .const n v => leBytes n v
  | .sym k _ _ _ => List.replicate k.bytes 0

/-- The fixup of a field at byte `off` of an instruction of `len` bytes. A PC-relative value
`s + k - start` is `s + (k + off) - P`, and `s + k - end` is `s + (k - (len - off)) - P`,
where `P = start + off` is the field's address. The addend is reduced to the signed 64-bit range
of an ELF64 RELA addend after this adjustment (the linker computes modulo `2^64`), as GNU `as`
does: `call f@PLT-0x8000000000000000` gets the addend `0x7ffffffffffffffc`. -/
def Field.fixups (off len : Nat) : Field → List Fixup
  | .sym kind s k anchor =>
    let adj : Int := match anchor with
      | Option.none => 0
      | some .start => off
      | some .finish => (off : Int) - len
    [{ offset := off, kind, symbol := s, addend := signed 64 (k + adj) }]
  | _ => []

/-- An encoded instruction in structured form. For a VEX-encoded instruction, `rex` is absent and
`opcode` starts with the VEX prefix (`vexC4`). -/
structure Encoding where
  pfx : Prefixes := {}
  rex : Option Rex := none
  opcode : List UInt8
  modrm : Option ModRM := none
  sib : Option Sib := none
  disp : Field := .none
  imm : Field := .none
  deriving DecidableEq, Repr, Inhabited

/-- The bytes before the displacement. -/
def Encoding.head (e : Encoding) : List UInt8 :=
  e.pfx.bytes ++ (e.rex.map Rex.byte).toList ++ e.opcode ++ (e.modrm.map ModRM.byte).toList ++
    (e.sib.map Sib.byte).toList

def Encoding.size (e : Encoding) : Nat := e.head.length + e.disp.size + e.imm.size

/-- Lay out the instruction as bytes, with zero placeholders and fixups for symbol
references. -/
def Encoding.serialize (e : Encoding) : Fragment :=
  let dOff := e.head.length
  let iOff := dOff + e.disp.size
  let len := iOff + e.imm.size
  { bytes := e.head ++ e.disp.bytes ++ e.imm.bytes
    fixups := e.disp.fixups dOff len ++ e.imm.fixups iOff len }

end X86Asm.Encode
