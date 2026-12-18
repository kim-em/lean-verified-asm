/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Step
import AArch64Asm.Result
import AArch64Asm.Aligned

/-!
# The AArch64 step lemmas against Kraken's executable semantics (milestone 19, step 19.1)

Each step lemma of `AArch64Asm.Step` states the state and `pc` one instruction leads to. Here
every form is run once in Kraken's executable semantics (`Executable.step` of a one-instruction
program at the synthetic layout `Program.fakeLayout`, then `Effects.run`) from pseudo-random
states, and the result must be the lemma's conclusion, computed from the formula the lemma
states: registers of both widths, `sp` and `xzr` operands, every shift and extension, the three
indexings of `ldp`/`stp`, bases in a general register and in `sp`, and both outcomes of every
conditional branch. Loads read memory filled with random bytes around the base; their lemmas'
bytes `bs` are read from it (`Mem.loadBytes`). A `brk` must fault.

`AArch64Asm.Aligned`'s syntactic check is tested in the same way: random instructions, among them
every kind that may write `sp`; each whose check says it does not write `sp` (`writesSp` false)
must leave `sp` unchanged, and the `sp` writers in the pool must change it in some run (a positive
control for the test itself).
-/

namespace A64StepTests

open Kraken.AArch64 AArch64Asm

deriving instance Inhabited for ImmShift, ExtendType, ExtendAmount, ShiftType, CondCode,
  MemExtendAmount

instance {w : RegWidth} : Inhabited (MovShift w) := ⟨.LSL0⟩

/-! ## Pseudo-random numbers (xorshift64) -/

abbrev G := StateM UInt64

def rand : G UInt64 := modifyGet fun (x : UInt64) =>
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  (x, x)

def below (n : Nat) : G Nat := return (← rand).toNat % n

def coin : G Bool := return (← below 2) == 0

def pick {α : Type} [Inhabited α] (l : List α) : G α := return l[← below l.length]!

/-! ## Operands and states -/

def xregs : List XReg := [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12,
  .X13, .X14, .X15, .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28,
  .X29, .X30]

def xreg (n : Nat) : XReg := xregs.getD n .X0

def randX : G XReg := return xreg (← below 31)

def randW : G RegWidth := return if ← coin then .W32 else .W64

/-- A general register or `xzr` (one in 32). -/
def randZr (w : RegWidth) : G (RegOrZr w) := do
  let n ← below 32
  return if n < 31 then .low (.reg (xreg n)) w else .low .XZR w

/-- A general register or `sp` (one in 32). -/
def randSp (w : RegWidth) : G (RegOrSp w) := do
  let n ← below 32
  return if n < 31 then .low (.reg (xreg n)) w else .low .SP w

def randFlags : G StatusFlags := do
  let x ← rand
  return ⟨x &&& 1 != 0, x &&& 2 != 0, x &&& 4 != 0, x &&& 8 != 0⟩

def condCodes : List CondCode :=
  [.EQ, .NE, .CS, .CC, .MI, .PL, .VS, .VC, .HI, .LS, .GE, .LT, .GT, .LE, .AL, .NV]

/-- Fill `[lo, lo + n)` with random bytes. -/
def fill (m : DataMem) (lo : UInt64) (n : Nat) : G DataMem := do
  let mut m := m
  for i in [0:n] do
    m := m.insert (lo + i.toUInt64).toBitVec (← rand).toUInt8
  return m

/-- A random state, with memory `[base - 256, base + 256)` filled (`base` 16-byte aligned) and
`sp` aligned. -/
def randState (base : UInt64) : G MachineData := do
  let mut regs : Reg64s := {}
  for r in xregs do regs := regs.setXReg r (← rand)
  regs := { regs with SP := (← rand) &&& ~~~15 }
  let dmem ← fill {} (base - 256) 512
  return { regs, status := ← randFlags, tpidrEL0 := ← rand, dmem }

def randBase : G UInt64 := return ((← rand) &&& 0x0000_7fff_ffff_fff0) + 0x1000

/-- `b` holds `v`. -/
def setBase (s : MachineData) (b : XRegOrSp) (v : UInt64) : MachineData :=
  match b with
  | .reg r => { s with regs := s.regs.setXReg r v.toBitVec }
  | .SP => { s with regs := { s.regs with SP := v } }

def randBaseReg : G XRegOrSp := do
  if (← below 4) == 0 then return .SP
  return .reg (← randX)

/-! ## Running one instruction -/

/-- The bytes `n` bytes from `a` (the lemma's `bs`). -/
def bytesAt (m : DataMem) (a : BitVec 64) (n : Nat) : List UInt8 :=
  (Mem.loadBytes m a n).getD []

/-- Run `i` once from `s` (at the start of `[i]` at the synthetic layout) and compare with
`expect`), given the program's executable: the lemma's successor state and `pc`. -/
def check (name : String) (i : Instr) (s : MachineData)
    (expect : Executable → MachineData × Int64) : List String :=
  let e := Program.fakeLayout [.instr i]
  match (Executable.step e ⟨s, e.startAddr⟩ .done).run (hash s.regs) with
  | .error msg => [s!"{name}: the step failed ({msg}) where the lemma has a successor"]
  | .ok st =>
    let (d, pc) := expect e
    (if st.data == d then [] else [s!"{name}: the state differs from the lemma's"]) ++
    (if st.pc == pc then [] else [s!"{name}: pc {st.pc}, the lemma's {pc}"])

/-- The fall-through address. -/
def fall (e : Executable) : Int64 := e.addrOf 1

/-- The range of the instruction (the lemmas' `range p 0`). -/
def rng (e : Executable) : Std.Rco Int64 := ⟨e.addrOf 0, e.addrOf 1⟩

/-! ## The cases -/

def addSub : G (List String) := do
  let w ← randW
  let dst ← randSp w
  let src ← randSp w
  let c : Int64 := .ofNat (← below 4096)
  let sh ← pick [ImmShift.S0, .S12]
  let s ← randState (← randBase)
  let fa := check "add (immediate)" ⟨w, .ADD_e dst src (.imm ⟨.int64 c, sh⟩)⟩ s fun e =>
    ({ s with regs := s.regs.setRegOrSp dst (s.regs.getRegOrSp src + immValue w c sh) }, fall e)
  let fs := check "sub (immediate)" ⟨w, .SUB_e dst src (.imm ⟨.int64 c, sh⟩)⟩ s fun e =>
    ({ s with regs := s.regs.setRegOrSp dst (s.regs.getRegOrSp src - immValue w c sh) }, fall e)
  let ext : ExtRegExpr := ⟨⟨.W64, ← randZr .W64⟩,
    ⟨← pick [.UXTB, .SXTB, .UXTH, .SXTH, .UXTW, .SXTW, .UXTX, .SXTX],
      ← pick [.E0, .E1, .E2, .E3, .E4]⟩⟩
  let ev := BitVec.ofInt w.bits ((s.regs.getRegOrZr64 ext.reg.reg.base).apply_extend ext.ext)
  let fae := check "add (extended register)" ⟨w, .ADD_e dst src (.ext ext)⟩ s fun e =>
    ({ s with regs := s.regs.setRegOrSp dst (s.regs.getRegOrSp src + ev) }, fall e)
  let fse := check "sub (extended register)" ⟨w, .SUB_e dst src (.ext ext)⟩ s fun e =>
    ({ s with regs := s.regs.setRegOrSp dst (s.regs.getRegOrSp src - ev) }, fall e)
  return fa ++ fs ++ fae ++ fse

def shifted : G (List String) := do
  let w ← randW
  let dst ← randZr w
  let src ← randZr w
  let sr : ShiftRegExpr w :=
    ⟨← randZr w, .ofNat (← below w.bits), ← pick [.LSL, .LSR, .ASR, .ROR]⟩
  let s ← randState (← randBase)
  let v e := sr.interp s.regs (rng e)
  let f1 := check "add (shifted register)" ⟨w, .ADD_s dst src sr⟩ s fun e =>
    ({ s with regs := s.regs.setRegOrZr dst (s.regs.getRegOrZr src + v e) }, fall e)
  let f2 := check "sub (shifted register)" ⟨w, .SUB_s dst src sr⟩ s fun e =>
    ({ s with regs := s.regs.setRegOrZr dst (s.regs.getRegOrZr src - v e) }, fall e)
  let f3 := check "and (shifted register)" ⟨w, .AND_s dst src sr⟩ s fun e =>
    ({ s with regs := s.regs.setRegOrZr dst (s.regs.getRegOrZr src &&& v e) }, fall e)
  let f4 := check "orr (shifted register)" ⟨w, .ORR_s dst src sr⟩ s fun e =>
    ({ s with regs := s.regs.setRegOrZr dst (s.regs.getRegOrZr src ||| v e) }, fall e)
  return f1 ++ f2 ++ f3 ++ f4

def logicalImm : G (List String) := do
  let w ← randW
  let dst ← randSp w
  let src ← randZr w
  let c : Int64 := .ofBitVec (← rand).toBitVec
  let s ← randState (← randBase)
  let f1 := check "and (immediate)" ⟨w, .AND_i dst src (.int64 c)⟩ s fun e =>
    ({ s with regs := (s.regs.setRegOrSp dst
      (s.regs.getRegOrZr src &&& BitVec.ofInt w.bits c.toInt)) }, fall e)
  let f2 := check "orr (immediate)" ⟨w, .ORR_i dst src (.int64 c)⟩ s fun e =>
    ({ s with regs := (s.regs.setRegOrSp dst
      (s.regs.getRegOrZr src ||| BitVec.ofInt w.bits c.toInt)) }, fall e)
  return f1 ++ f2

def moveShift : (w : RegWidth) → G (MovShift w)
  | .W32 => pick [.LSL0, .LSL16]
  | .W64 => pick [.LSL0, .LSL16, .LSL32, .LSL48]

def moves : G (List String) := do
  let w ← randW
  let dst ← randZr w
  let c : Int64 := .ofNat (← below 65536)
  let sh ← moveShift w
  let s ← randState (← randBase)
  let imm := BitVec.ofInt w.bits c.toInt &&& 0xFFFF#w.bits
  let f1 := check "movz" ⟨w, .MOVZ dst (.int64 c) sh⟩ s fun e =>
    ({ s with regs := s.regs.setRegOrZr dst (imm <<< sh.toNat) }, fall e)
  let f2 := check "movk" ⟨w, .MOVK dst (.int64 c) sh⟩ s fun e =>
    ({ s with regs := (s.regs.setRegOrZr dst
      ((s.regs.getRegOrZr dst &&& ~~~(0xFFFF#w.bits <<< sh.toNat)) ||| (imm <<< sh.toNat))) },
      fall e)
  let f3 := check "movn" ⟨w, .MOVN dst (.int64 c) sh⟩ s fun e =>
    ({ s with regs := s.regs.setRegOrZr dst (~~~(imm <<< sh.toNat)) }, fall e)
  return f1 ++ f2 ++ f3

def bits : G (List String) := do
  let w ← randW
  let dst ← randZr w
  let src ← randZr w
  let src₂ ← randZr w
  let cc ← pick condCodes
  let s₀ ← randState (← randBase)
  -- Small values too, so `clz` sees leading zeros.
  let small := ((← rand) >>> (← below 64).toUInt64).toBitVec
  let s := match src, ← coin with
    | .low (.reg r) _, true => { s₀ with regs := s₀.regs.setXReg r small }
    | _, _ => s₀
  let v := s.regs.getRegOrZr src
  let f1 := check "clz" ⟨w, .CLZ dst src⟩ s fun e =>
    ({ s with regs := s.regs.setRegOrZr dst v.clz }, fall e)
  let f2 := check "rbit" ⟨w, .RBIT dst src⟩ s fun e =>
    ({ s with regs := s.regs.setRegOrZr dst v.reverse }, fall e)
  let f3 := check "rev" ⟨w, .REV dst src⟩ s fun e =>
    ({ s with regs := s.regs.setRegOrZr dst (revValue w v) }, fall e)
  let f4 := check "rev16" ⟨w, .REV16 dst src⟩ s fun e =>
    ({ s with regs := s.regs.setRegOrZr dst (rev16Value w v) }, fall e)
  let f5 := check "csel" ⟨w, .CSEL dst src src₂ cc⟩ s fun e =>
    ({ s with regs := (s.regs.setRegOrZr dst
      (if cc.interp s.status then v else s.regs.getRegOrZr src₂)) }, fall e)
  return f1 ++ f2 ++ f3 ++ f4 ++ f5

/-- Loads and stores with an immediate offset and no writeback, scaled and unscaled. -/
def loadStore : G (List String) := do
  let w ← randW
  let base ← randBase
  let b ← randBaseReg
  let c : Int64 := .ofInt ((← below 192 : Nat) - 96 : Int)
  let dst ← randZr w
  let src ← randZr w
  let dst32 ← randZr .W32
  let src32 ← randZr .W32
  let s := setBase (← randState base) b base
  let a := s.regs.getRegOrSp64 b + c.toBitVec
  let m : AddrExpr := ⟨.low b .W64, .imm ⟨.int64 c, none⟩⟩
  let u : UnscaledAddrExpr := ⟨.low b .W64, .int64 c⟩
  let ld (bs : List UInt8) (r : RegOrZr w) : MachineData :=
    { s with regs := s.regs.setRegOrZr r (BitVec.ofInt w.bits (Int.ofBytes bs)) }
  let ld8 (bs : List UInt8) : MachineData :=
    { s with regs := s.regs.setRegOrZr dst32 ((BitVec.ofInt 8 (Int.ofBytes bs)).setWidth 32) }
  let ld16 (bs : List UInt8) : MachineData :=
    { s with regs := s.regs.setRegOrZr dst32 ((BitVec.ofInt 16 (Int.ofBytes bs)).setWidth 32) }
  let st : MachineData :=
    { s with dmem := Mem.storeInt s.dmem a w.bytes (s.regs.getRegOrZr src).toInt }
  let st8 : MachineData :=
    { s with dmem := Mem.storeInt s.dmem a 1 ((s.regs.getRegOrZr src32).setWidth 8).toInt }
  let st16 : MachineData :=
    { s with dmem := Mem.storeInt s.dmem a 2 ((s.regs.getRegOrZr src32).setWidth 16).toInt }
  return check "ldr" ⟨w, .LDR dst (.addr m)⟩ s (fun e => (ld (bytesAt s.dmem a w.bytes) dst, fall e)) ++
    check "ldrb" ⟨.W32, .LDRB dst32 m⟩ s (fun e => (ld8 (bytesAt s.dmem a 1), fall e)) ++
    check "ldrh" ⟨.W32, .LDRH dst32 m⟩ s (fun e => (ld16 (bytesAt s.dmem a 2), fall e)) ++
    check "str" ⟨w, .STR src m⟩ s (fun e => (st, fall e)) ++
    check "strb" ⟨.W32, .STRB src32 m⟩ s (fun e => (st8, fall e)) ++
    check "strh" ⟨.W32, .STRH src32 m⟩ s (fun e => (st16, fall e)) ++
    check "ldur" ⟨w, .LDUR dst u⟩ s (fun e => (ld (bytesAt s.dmem a w.bytes) dst, fall e)) ++
    check "ldurb" ⟨.W32, .LDURB dst32 u⟩ s (fun e => (ld8 (bytesAt s.dmem a 1), fall e)) ++
    check "ldurh" ⟨.W32, .LDURH dst32 u⟩ s (fun e => (ld16 (bytesAt s.dmem a 2), fall e)) ++
    check "stur" ⟨w, .STUR src u⟩ s (fun e => (st, fall e)) ++
    check "sturb" ⟨.W32, .STURB src32 u⟩ s (fun e => (st8, fall e)) ++
    check "sturh" ⟨.W32, .STURH src32 u⟩ s (fun e => (st16, fall e))

def ldrswReg : G (List String) := do
  let base ← randBase
  let b ← randBaseReg
  let idx ← randX
  let b := if b == .reg idx then .SP else b
  let dst ← randZr .W64
  let ext : MemExtend := ⟨.UXTX, ← pick [.E0, .E2]⟩
  let s := setBase (← randState base) b base
  let s := { s with regs := s.regs.setXReg idx (BitVec.ofNat 64 (← below 32)) }
  let er : MemExtRegExpr := ⟨⟨.W64, .low (.reg idx) .W64⟩, ext⟩
  let a := s.regs.getRegOrSp64 b +
    BitVec.ofInt 64 ((s.regs.getRegOrZr64 er.reg.reg.base).apply_mem_extend er.ext)
  return check "ldrsw (register offset)" ⟨.W64, .LDRSW dst (.addr ⟨.low b .W64, .reg er⟩)⟩ s
    fun e => ({ s with regs := (s.regs.setRegOrZr dst
      ((BitVec.ofInt 32 (Int.ofBytes (bytesAt s.dmem a 4))).signExtend 64)) }, fall e)

def pairs : G (List String) := do
  let w ← randW
  let base ← randBase
  let b ← randBaseReg
  let i ← pick [none, some Index.Pre, some .Post]
  let c : Int64 := .ofInt (((← below 12 : Nat) : Int) * 16 - 96)
  let r₁ ← randZr w
  let r₂ ← randZr w
  let s := setBase (← randState base) b base
  let a := immAddr s.regs b c i
  let a₂ := a + BitVec.ofNat 64 w.bytes
  let m : AddrExpr := ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩
  let fl := check s!"ldp ({reprStr i})" ⟨w, .LDP r₁ r₂ m⟩ s fun e =>
    ({ s with regs := (((immWb s.regs b c i).setRegOrZr r₁
        (BitVec.ofInt w.bits (Int.ofBytes (bytesAt s.dmem a w.bytes)))).setRegOrZr r₂
        (BitVec.ofInt w.bits (Int.ofBytes (bytesAt s.dmem a₂ w.bytes)))) }, fall e)
  let fs := check s!"stp ({reprStr i})" ⟨w, .STP r₁ r₂ m⟩ s fun e =>
    ({ s with regs := immWb s.regs b c i, dmem := (Mem.storeInt
        (Mem.storeInt s.dmem a w.bytes (s.regs.getRegOrZr r₁).toInt) a₂ w.bytes
        (s.regs.getRegOrZr r₂).toInt) }, fall e)
  return fl ++ fs

def branches : G (List String) := do
  let cc ← pick condCodes
  let off : Int64 := .ofInt (((← below 64 : Nat) : Int) * 4 - 128)
  let w ← randW
  let r ← randZr w
  let s₀ ← randState (← randBase)
  let s := match r, ← coin with
    | .low (.reg x) _, true => { s₀ with regs := s₀.regs.setXReg x 0 }
    | _, _ => s₀
  let rr ← randZr .W64
  let tgt (e : Executable) := e.addrOf 0 + off
  let f1 := check "b" ⟨.W64, .B (.int64 off)⟩ s fun e => (s, tgt e)
  let f2 := check "b.cond" ⟨.W64, .B_cond cc (.int64 off)⟩ s fun e =>
    (s, if cc.interp s.status then tgt e else fall e)
  let f3 := check "cbz" ⟨w, .CBZ r (.int64 off)⟩ s fun e =>
    (s, if s.regs.getRegOrZr r = 0 then tgt e else fall e)
  let f4 := check "cbnz" ⟨w, .CBNZ r (.int64 off)⟩ s fun e =>
    (s, if s.regs.getRegOrZr r ≠ 0 then tgt e else fall e)
  let f5 := check "br" ⟨.W64, .BR rr⟩ s fun _ => (s, Int64.ofBitVec (s.regs.getRegOrZr rr))
  let e := Program.fakeLayout [.instr ⟨.W64, .BRK 1⟩]
  let f6 := match (Executable.step e ⟨s, e.startAddr⟩ .done).run 0 with
    | .ok _ => ["brk: the step completed"]
    | .error _ => []
  return f1 ++ f2 ++ f3 ++ f4 ++ f5 ++ f6

/-! ## `writesSp` -/

/-- A random instruction, about one in three of a kind that may write `sp`. -/
def randOp : G Instr := do
  let w ← randW
  let b ← randBaseReg
  let i ← pick [none, some Index.Pre, some .Post]
  let c : Int64 := .ofInt (((← below 12 : Nat) : Int) * 16 - 96)
  let m : AddrExpr := ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩
  let k : Int64 := .ofNat ((← below 8) * 16)
  match ← below 12 with
  | 0 => return ⟨w, .ADD_e (← randSp w) (← randSp w) (.imm ⟨.int64 k, .S0⟩)⟩
  | 1 => return ⟨w, .SUB_e (← randSp w) (← randSp w) (.imm ⟨.int64 k, .S0⟩)⟩
  | 2 => return ⟨w, .AND_i (← randSp w) (← randZr w) (.int64 (-16))⟩
  | 3 => return ⟨w, .ORR_i (← randSp w) (← randZr w) (.int64 k)⟩
  | 4 => return ⟨w, .LDR (← randZr w) (.addr m)⟩
  | 5 => return ⟨w, .STR (← randZr w) m⟩
  | 6 => return ⟨w, .LDP (← randZr w) (← randZr w) m⟩
  | 7 => return ⟨w, .STP (← randZr w) (← randZr w) m⟩
  | 8 => return ⟨.W32, .LDRB (← randZr .W32) m⟩
  | 9 => return ⟨.W32, .STRH (← randZr .W32) m⟩
  | 10 => return ⟨w, .MOVZ (← randZr w) (.int64 k) .LSL0⟩
  | _ => return ⟨w, .ADD_s (← randZr w) (← randZr w) ⟨← randZr w, 0, .LSL⟩⟩

/-- Every instruction `writesSp` clears leaves `sp` alone; returns the failures and whether an
`sp` writer changed `sp`. -/
def keepsSpCase : G (List String × Bool) := do
  let op ← randOp
  let base ← randBase
  let b ← randBaseReg
  let s := setBase (← randState base) b base
  -- Point every register at the memory, so most accesses succeed.
  let s := xregs.foldl (fun s r => { s with regs := s.regs.setXReg r base.toBitVec }) s
  let s := { s with regs := { s.regs with SP := base } }
  let e := Program.fakeLayout [.instr op]
  match (Executable.step e ⟨s, e.startAddr⟩ .done).run (hash s.regs) with
  | .error _ => return ([], false)
  | .ok st =>
    let changed := st.data.regs.SP != s.regs.SP
    if Operation.writesSp op.operation then return ([], changed)
    else if changed then return ([s!"writesSp: {reprStr op} changed sp but is not flagged"], false)
    else return ([], false)

/-- `keepsSpB` on a few programs. -/
def keepsSpBFailures : List String :=
  let add : Directive := .instr ⟨.W64, .ADD_e (.low (.reg .X0) .W64) (.low .SP .W64)
    (.imm ⟨.int64 16, .S0⟩)⟩
  let sub : Directive := .instr ⟨.W64, .SUB_e (.low .SP .W64) (.low .SP .W64)
    (.imm ⟨.int64 16, .S0⟩)⟩
  let ldr : Directive := .instr ⟨.W64, .LDR (.low (.reg .X0) .W64)
    (.addr ⟨.low .SP .W64, .imm ⟨.int64 8, none⟩⟩)⟩
  let stpPre : Directive := .instr ⟨.W64, .STP (.low (.reg .X29) .W64) (.low (.reg .X30) .W64)
    ⟨.low .SP .W64, .imm ⟨.int64 (-16), some .Pre⟩⟩⟩
  let ldrPostX : Directive := .instr ⟨.W64, .LDR (.low (.reg .X0) .W64)
    (.addr ⟨.low (.reg .X1) .W64, .imm ⟨.int64 8, some .Post⟩⟩)⟩
  (if keepsSpB [.label "a", add, ldr, ldrPostX, .word 4 (.int64 0)] then []
    else ["keepsSpB: rejects a program that does not write sp"]) ++
  (if keepsSpB [add, sub] then ["keepsSpB: accepts sub sp, sp, #16"] else []) ++
  (if keepsSpB [ldr, stpPre] then ["keepsSpB: accepts stp with sp writeback"] else [])

/-! ## The driver -/

def iterations : Nat := 300

def run : StateT (Array String) IO Unit := do
  let gens : List (String × G (List String)) := [("add/sub", addSub), ("shifted", shifted),
    ("logical", logicalImm), ("moves", moves), ("bits", bits), ("load/store", loadStore),
    ("ldrsw", ldrswReg), ("pairs", pairs), ("branches", branches)]
  let mut seed : UInt64 := 0x9e3779b97f4a7c15
  let mut failures : Array String := #[]
  for (_, g) in gens do
    for _ in [0:iterations] do
      let (fs, seed') := g.run seed
      seed := seed'
      failures := failures ++ fs.toArray
  let mut spChanged := false
  for _ in [0:iterations * 4] do
    let ((fs, ch), seed') := keepsSpCase.run seed
    seed := seed'
    failures := failures ++ fs.toArray
    spChanged := spChanged || ch
  if !spChanged then failures := failures.push "writesSp: no sp writer changed sp (test is vacuous)"
  failures := failures ++ keepsSpBFailures.toArray
  -- One message per distinct failure.
  let distinct := failures.foldl (fun acc f => if acc.contains f then acc else acc.push f) #[]
  modify (· ++ distinct.map ("a64 step: " ++ ·))

end A64StepTests
