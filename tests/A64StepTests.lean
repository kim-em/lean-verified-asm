/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Step
import AArch64Asm.Result
import AArch64Asm.Aligned

/-!
# The AArch64 step lemmas against Kraken's executable semantics (milestone 19, step 19.1)

Each step lemma of `AArch64Asm.Step` states the state and `pc` one instruction leads to. Here every
form is run once in Kraken's executable semantics (`Executable.step` of a one-instruction program at
the synthetic layout `Program.fakeLayout`, then `Effects.run`) from pseudo-random states, and the
result must be the lemma's conclusion, computed from the formula the lemma states: registers of both
widths, `sp` and `xzr` operands, every shift and extension, the three indexings of `ldr`/`str`,
their B/H forms and `ldp`/`stp`, bases in a general register and in `sp`, and both outcomes of every
conditional branch. Loads read memory filled with random bytes around the base; their lemmas' bytes
`bs` are read from it (`Mem.loadBytes`). `cmp` is also run with its operand just below, at and just
above the immediate, checking carry, zero and the `b.hs` that follows. A `brk` must raise Kraken's
breakpoint with its immediate. The `Step.*` theorems themselves are also applied to concrete
programs (`progA_run`, `progB_run`, `progC_run`, `progD_run`: loads, a pair store with post-index
writeback, a taken `cbnz` to a label, a post-indexed `ldr`/`str` pair), their premises discharged,
so that a lemma with an unsatisfiable premise or a wrong conclusion does not build;
`relTable_entry_two` reads a relative jump table's entry 2 from the range premise of the fixup its
word leaves, `progF_run` loads a negative entry with `Step.ldrsw_reg` from the table's image, and
`progE_aligned` lifts a run to an aligned one in a unit whose prologue writes `sp`
(`gstepUntil_aligned`).

`AArch64Asm.Aligned`'s syntactic check is tested in the same way: random instructions, among them
every kind that may write `sp`; each whose check says it does not write `sp` (`writesSp` false)
must leave `sp` unchanged (and most must execute); one fixed control of each kind it flags (the
`add`/`sub`/`and`/`orr`/`eor` destinations and every load and store with `sp` writeback, pre and
post) must execute and change `sp`.
-/

namespace A64StepTests

open Kraken.AArch64 AArch64Asm

section Runs

/- The runs execute no pointer-authentication instruction, and their code refers to no symbol. -/
attribute [local instance] PACFunction.unimplemented SymbolResolver.empty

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
  let zd ← randZr w
  let a := s.regs.getRegOrSp src
  let b := immValue w c sh
  let fsub := check "subs (immediate)" ⟨w, .SUBS_e zd src (.imm ⟨.int64 c, sh⟩)⟩ s fun e =>
    ({ s with regs := s.regs.setRegOrZr zd (a - b), status := StatusFlags.subs (a - b) a b },
      fall e)
  let fcmp := check "cmp (immediate)" ⟨w, .SUBS_e (.low .XZR w) src (.imm ⟨.int64 c, sh⟩)⟩ s
    fun e => ({ s with status := StatusFlags.subs (a - b) a b }, fall e)
  -- `subs_c` and `subs_z`: the carry is the unsigned `≥`, zero is equality.
  let fc := if (StatusFlags.subs (a - b) a b).c == decide (b.toNat ≤ a.toNat) then []
    else ["subs_c: the carry differs"]
  let fz := if (StatusFlags.subs (a - b) a b).z == decide (a = b) then []
    else ["subs_z: the zero flag differs"]
  return fa ++ fs ++ fae ++ fse ++ fsub ++ fcmp ++ fc ++ fz

/-- `cmp xn, #c` with `xn` just below, at and just above `c`: the carry (`subs_c`) and zero
(`subs_z`) flags Kraken sets, the lemma's formula for them, and the `b.hs` decision on them
(`cs_subs`, taken exactly when `xn ≥ c`): the bound check of a jump table. Random operands
almost never meet these three cases. -/
def cmpDirected : G (List String) := do
  let w ← randW
  let r ← randX
  let c : Nat := (← below 4095) + 1
  let off : Int64 := .ofInt (((← below 64 : Nat) : Int) * 4 - 128)
  let s₀ ← randState (← randBase)
  let cases : List (Int × Bool × Bool) := [(-1, false, false), (0, true, true), (1, true, false)]
  let mut fs : List String := []
  for (d, expC, expZ) in cases do
    let s := { s₀ with regs := s₀.regs.setXReg r (BitVec.ofInt 64 (c + d)) }
    let i : Instr := ⟨w, .SUBS_e (.low .XZR w) (.low (.reg r) w) (.imm ⟨.int64 (.ofNat c), .S0⟩)⟩
    let e := Program.fakeLayout [.instr i]
    match (Executable.step e ⟨s, e.startAddr⟩ .done).run (hash s.regs) with
    | .error msg => fs := fs ++ [s!"cmp at {d}: the step failed ({msg})"]
    | .ok st =>
      let a := s.regs.getRegOrSp (.low (.reg r) w)
      let b := immValue w (.ofNat c) .S0
      if st.data.status != StatusFlags.subs (a - b) a b then
        fs := fs ++ [s!"cmp at {d}: the flags differ from the lemma's"]
      if st.data.status.c != expC then fs := fs ++ [s!"cmp at {d}: carry {st.data.status.c}"]
      if st.data.status.z != expZ then fs := fs ++ [s!"cmp at {d}: zero {st.data.status.z}"]
      if CondCode.CS.interp st.data.status != expC then
        fs := fs ++ [s!"cmp at {d}: cs_subs's b.hs decision differs"]
      -- `b.hs` itself, from the state the `cmp` leaves.
      let eb := Program.fakeLayout [.instr ⟨.W64, .B_cond .CS (.int64 off)⟩]
      match (Executable.step eb ⟨st.data, eb.startAddr⟩ .done).run (hash st.data.regs) with
      | .error msg => fs := fs ++ [s!"b.hs at {d}: the step failed ({msg})"]
      | .ok st' =>
        let want := if expC then eb.addrOf 0 + off else eb.addrOf 1
        if st'.pc != want then fs := fs ++ [s!"b.hs at {d}: pc {st'.pc}, expected {want}"]
  return fs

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
  let a := s.regs.getRegOrZr src
  let f5 := check "subs (shifted register)" ⟨w, .SUBS_s dst src sr⟩ s fun e =>
    ({ s with regs := s.regs.setRegOrZr dst (a - v e),
              status := StatusFlags.subs (a - v e) a (v e) }, fall e)
  let f6 := check "cmp (shifted register)" ⟨w, .SUBS_s (.low .XZR w) src sr⟩ s fun e =>
    ({ s with status := StatusFlags.subs (a - v e) a (v e) }, fall e)
  let n ← below w.bits
  let f7 := check "lsl (immediate)" ⟨w, .UBFM dst src ((w.bits - n) % w.bits) (w.bits - 1 - n)⟩ s
    fun e => ({ s with regs := s.regs.setRegOrZr dst (a <<< n) }, fall e)
  return f1 ++ f2 ++ f3 ++ f4 ++ f5 ++ f6 ++ f7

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
  -- The immediate forms take an offset, a pre- or a post-index; the unscaled ones an offset.
  let i ← pick [none, some Index.Pre, some .Post]
  let dst ← randZr w
  let src ← randZr w
  let dst32 ← randZr .W32
  let src32 ← randZr .W32
  let s := setBase (← randState base) b base
  let a := s.regs.getRegOrSp64 b + c.toBitVec
  let ai := immAddr s.regs b c i
  let wb := immWb s.regs b c i
  let m : AddrExpr := ⟨.low b .W64, .imm ⟨.int64 c, i⟩⟩
  let u : UnscaledAddrExpr := ⟨.low b .W64, .int64 c⟩
  let ld (rs : Reg64s) (bs : List UInt8) (r : RegOrZr w) : MachineData :=
    { s with regs := rs.setRegOrZr r (BitVec.ofInt w.bits (Int.ofBytes bs)) }
  let ld8 (rs : Reg64s) (bs : List UInt8) : MachineData :=
    { s with regs := rs.setRegOrZr dst32 ((BitVec.ofInt 8 (Int.ofBytes bs)).setWidth 32) }
  let ld16 (rs : Reg64s) (bs : List UInt8) : MachineData :=
    { s with regs := rs.setRegOrZr dst32 ((BitVec.ofInt 16 (Int.ofBytes bs)).setWidth 32) }
  let st (rs : Reg64s) (x : BitVec 64) : MachineData :=
    { s with regs := rs, dmem := Mem.storeInt s.dmem x w.bytes (s.regs.getRegOrZr src).toInt }
  let st8 (rs : Reg64s) (x : BitVec 64) : MachineData :=
    { s with regs := rs,
             dmem := Mem.storeInt s.dmem x 1 ((s.regs.getRegOrZr src32).setWidth 8).toInt }
  let st16 (rs : Reg64s) (x : BitVec 64) : MachineData :=
    { s with regs := rs,
             dmem := Mem.storeInt s.dmem x 2 ((s.regs.getRegOrZr src32).setWidth 16).toInt }
  let ix := reprStr i
  return check s!"ldr ({ix})" ⟨w, .LDR dst (.addr m)⟩ s
      (fun e => (ld wb (bytesAt s.dmem ai w.bytes) dst, fall e)) ++
    check s!"ldrb ({ix})" ⟨.W32, .LDRB dst32 m⟩ s
      (fun e => (ld8 wb (bytesAt s.dmem ai 1), fall e)) ++
    check s!"ldrh ({ix})" ⟨.W32, .LDRH dst32 m⟩ s
      (fun e => (ld16 wb (bytesAt s.dmem ai 2), fall e)) ++
    check s!"str ({ix})" ⟨w, .STR src m⟩ s (fun e => (st wb ai, fall e)) ++
    check s!"strb ({ix})" ⟨.W32, .STRB src32 m⟩ s (fun e => (st8 wb ai, fall e)) ++
    check s!"strh ({ix})" ⟨.W32, .STRH src32 m⟩ s (fun e => (st16 wb ai, fall e)) ++
    check "ldur" ⟨w, .LDUR dst u⟩ s (fun e => (ld s.regs (bytesAt s.dmem a w.bytes) dst, fall e)) ++
    check "ldurb" ⟨.W32, .LDURB dst32 u⟩ s (fun e => (ld8 s.regs (bytesAt s.dmem a 1), fall e)) ++
    check "ldurh" ⟨.W32, .LDURH dst32 u⟩ s (fun e => (ld16 s.regs (bytesAt s.dmem a 2), fall e)) ++
    check "stur" ⟨w, .STUR src u⟩ s (fun e => (st s.regs a, fall e)) ++
    check "sturb" ⟨.W32, .STURB src32 u⟩ s (fun e => (st8 s.regs a, fall e)) ++
    check "sturh" ⟨.W32, .STURH src32 u⟩ s (fun e => (st16 s.regs a, fall e))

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
  let imm ← below 65536
  let e := Program.fakeLayout [.instr ⟨.W64, .BRK imm⟩]
  -- The step's effect: the execute access, then the breakpoint with its immediate.
  let f6 := match Executable.step e ⟨s, e.startAddr⟩ .done with
    | .require_exec_access _ k => match k () with
      | .breakpoint i => if i == BitVec.ofNat 16 imm then [] else [s!"brk #{imm}: immediate {i}"]
      | _ => [s!"brk #{imm}: not a breakpoint"]
    | _ => [s!"brk #{imm}: not an execute access then a breakpoint"]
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
  match ← below 13 with
  | 12 => return ⟨w, .EOR_i (← randSp w) (← randZr w) (.int64 k)⟩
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
`sp` writer changed `sp`, and whether the instruction executed. -/
def keepsSpCase : G (List String × Bool × Bool) := do
  let op ← randOp
  let base ← randBase
  let b ← randBaseReg
  let s := setBase (← randState base) b base
  -- Point every register at the memory, so most accesses succeed.
  let s := xregs.foldl (fun s r => { s with regs := s.regs.setXReg r base.toBitVec }) s
  let s := { s with regs := { s.regs with SP := base } }
  let e := Program.fakeLayout [.instr op]
  match (Executable.step e ⟨s, e.startAddr⟩ .done).run (hash s.regs) with
  | .error _ => return ([], false, false)
  | .ok st =>
    let changed := st.data.regs.SP != s.regs.SP
    if Operation.writesSp op.operation then return ([], changed, true)
    else if changed then
      return ([s!"writesSp: {reprStr op} changed sp but is not flagged"], false, true)
    else return ([], false, true)

/-- **The `sp` writers, one per kind `writesSp` flags**, each from a state where it executes
(`sp` aligned and pointing into filled memory) and changes `sp`: the destination forms to `sp`
and every load and store kind with `sp` writeback, pre- and post-indexed. -/
def spControls : List (String × Instr) :=
  let sp64 : RegOrSp .W64 := .low .SP .W64
  let x (r : XReg) (w : RegWidth) : RegOrZr w := .low (.reg r) w
  let pre : AddrExpr := ⟨sp64, .imm ⟨.int64 (-16), some .Pre⟩⟩
  let post : AddrExpr := ⟨sp64, .imm ⟨.int64 16, some .Post⟩⟩
  [("add sp", ⟨.W64, .ADD_e sp64 sp64 (.imm ⟨.int64 16, .S0⟩)⟩),
   ("sub sp", ⟨.W64, .SUB_e sp64 sp64 (.imm ⟨.int64 16, .S0⟩)⟩),
   ("and sp", ⟨.W64, .AND_i sp64 (x .X1 .W64) (.int64 (-16))⟩),
   ("orr sp", ⟨.W64, .ORR_i sp64 (x .X1 .W64) (.int64 32)⟩),
   ("eor sp", ⟨.W64, .EOR_i sp64 (x .X1 .W64) (.int64 32)⟩)] ++
  ([("pre", pre), ("post", post)].flatMap fun (n, m) =>
    [(s!"ldr ({n})", ⟨.W64, .LDR (x .X0 .W64) (.addr m)⟩),
     (s!"ldrsw ({n})", ⟨.W64, .LDRSW (x .X0 .W64) (.addr m)⟩),
     (s!"str ({n})", ⟨.W64, .STR (x .X0 .W64) m⟩),
     (s!"ldp ({n})", ⟨.W64, .LDP (x .X0 .W64) (x .X2 .W64) m⟩),
     (s!"stp ({n})", ⟨.W64, .STP (x .X0 .W64) (x .X2 .W64) m⟩),
     (s!"ldrb ({n})", ⟨.W32, .LDRB (x .X0 .W32) m⟩),
     (s!"strb ({n})", ⟨.W32, .STRB (x .X0 .W32) m⟩),
     (s!"ldrsb ({n})", ⟨.W64, .LDRSB (x .X0 .W64) m⟩),
     (s!"ldrh ({n})", ⟨.W32, .LDRH (x .X0 .W32) m⟩),
     (s!"strh ({n})", ⟨.W32, .STRH (x .X0 .W32) m⟩),
     (s!"ldrsh ({n})", ⟨.W64, .LDRSH (x .X0 .W64) m⟩),
     (s!"ldpsw ({n})", ⟨.W64, .LDPSW (x .X0 .W64) (x .X2 .W64) m⟩)])

/-- Each control is flagged, executes, and changes `sp`. -/
def spControlFailures (base : UInt64) (s : MachineData) : List String :=
  -- `x1` holds a 16-byte-aligned value other than `sp`'s, for the logical forms.
  let s := { s with regs := { s.regs.setXReg .X1 (base + 0x100).toBitVec with SP := base } }
  spControls.flatMap fun (name, op) =>
    let e := Program.fakeLayout [.instr op]
    (if Operation.writesSp op.operation then [] else [s!"writesSp: {name} is not flagged"]) ++
    match (Executable.step e ⟨s, e.startAddr⟩ .done).run (hash s.regs) with
    | .error msg => [s!"writesSp control {name} did not execute: {msg}"]
    | .ok st => if st.data.regs.SP != s.regs.SP then []
      else [s!"writesSp control {name} left sp unchanged"]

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

end Runs

/-! ## The theorems, applied

The runtime cases compare the semantics with each lemma's formula; here the `Step.*` theorems
themselves are applied to concrete programs, their premises discharged and their conclusions
carried to a concrete final state, so a lemma with an unsatisfiable premise or a wrong
conclusion fails to build. The steps are at nonzero indices, the loads read memory framed off
by the separation premise, and the stores' bytes are checked in separation form. -/

open Std.ExtHashMap in
/-- `movz x0, #7; ldr x1, [x2, #8]; cmp x1, #5; lsl w3, w0, #16`. -/
def progA : Kraken.AArch64.Program :=
  [.instr ⟨.W64, .MOVZ (.low (.reg .X0) .W64) (.int64 7) .LSL0⟩,
   .instr ⟨.W64, .LDR (.low (.reg .X1) .W64) (.addr ⟨.low (.reg .X2) .W64, .imm ⟨.int64 8, none⟩⟩)⟩,
   .instr ⟨.W64, .SUBS_e (.low .XZR .W64) (.low (.reg .X1) .W64) (.imm ⟨.int64 5, .S0⟩)⟩,
   .instr ⟨.W32, .UBFM (.low (.reg .X3) .W32) (.low (.reg .X0) .W32) 16 15⟩]

open Std.ExtHashMap in
theorem progA_run [PACFunction] (R : SymbolResolver) [Kraken.WellFormedLayout progA]
    (s : MachineData) (bs : List UInt8) (hl : bs.length = 8)
    (hd : s.dmem = bs.At ((s.regs.getXReg .X2).toBitVec + 8#64)) :
    Step.Run R progA (fun st => st.pc = progA.toExecutable.addrOf 4 ∧
      st.data.regs.getXReg .X0 = 7 ∧
      st.data.regs.getXReg .X1 = UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes bs)) ∧
      st.data.regs.getXReg .X3 = 0x70000 ∧
      st.data.status.c = decide (5 ≤ (BitVec.ofInt 64 (Int.ofBytes bs)).toNat) ∧
      memory st.data = memory s)
      ⟨s, progA.toExecutable.addrOf 0⟩ := by
  refine Step.movz (k := 0) rfl ?_
  refine Step.ldr (k := 1) (bs := bs) (Rest := emp) rfl (fun h => nomatch h) ?_ hl ?_
  · rw [sep_emp]
    simp [getXReg_setXReg_ne, hd]
  refine Step.cmp_imm (k := 2) rfl ?_
  refine Step.lsl_imm (k := 3) (n := 16) (by decide) rfl ?_
  refine .done _ ⟨rfl, ?_, ?_, ?_, ?_, rfl⟩
  · simp [getXReg_setXReg_ne, getXReg_setXReg_self]
  · simp [getXReg_setXReg_ne, getXReg_setXReg_self]
  · simp [getXReg_setXReg_ne, getXReg_setXReg_self]
  · dsimp only
    rw [subs_c]
    simp [getXReg_setXReg_self]

open Std.ExtHashMap in
/-- `ldp x3, x4, [sp, #16]` after a label: a pair load through `sp` at index 1. -/
def progB : Kraken.AArch64.Program :=
  [.label "f",
   .instr ⟨.W64, .LDP (.low (.reg .X3) .W64) (.low (.reg .X4) .W64)
     ⟨.low .SP .W64, .imm ⟨.int64 16, none⟩⟩⟩]

open Std.ExtHashMap in
theorem progB_run [PACFunction] (R : SymbolResolver) [Kraken.WellFormedLayout progB]
    (s : MachineData) (bs bs₂ : List UInt8) (hl : bs.length = 8) (hl₂ : bs₂.length = 8)
    (ha : SpAligned s)
    (hd : s.dmem = (bs ++ bs₂).At (s.regs.SP.toBitVec + 16#64)) :
    Step.Run R progB (fun st => st.pc = progB.toExecutable.addrOf 2 ∧
      st.data.regs.getXReg .X3 = UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes bs)) ∧
      st.data.regs.getXReg .X4 = UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes bs₂)) ∧
      st.data.regs.SP = s.regs.SP)
      ⟨s, progB.toExecutable.addrOf 1⟩ := by
  refine Step.ldp (k := 1) (bs := bs) (bs₂ := bs₂) (Rest := emp) (i := none) rfl (fun _ => ha) ?_
    hl hl₂ ?_
  · rw [sep_emp]
    have key : (Eq (bs.At (s.regs.SP.toBitVec + 16#64)) ⋆
        Eq (bs₂.At (s.regs.SP.toBitVec + 16#64 + BitVec.ofNat 64 bs.length))) s.dmem := by
      rw [← Mem.At_append_sep _ _ _ (by simp [hl, hl₂])]; exact hd.symm
    rw [hl] at key
    exact key
  refine .done _ ⟨rfl, ?_, ?_, rfl⟩
  · simp [getXReg_setXReg_ne, getXReg_setXReg_self]
  · simp [getXReg_setXReg_self]

open Std.ExtHashMap in
/-- `cbnz x0, L; brk #0; L: stp x3, x4, [x5], #16`: a taken branch to a label, then a pair store
with post-index writeback. -/
def progC : Kraken.AArch64.Program :=
  [.instr ⟨.W64, .CBNZ (.low (.reg .X0) .W64) (.label "L")⟩,
   .instr ⟨.W64, .BRK 0⟩,
   .label "L",
   .instr ⟨.W64, .STP (.low (.reg .X3) .W64) (.low (.reg .X4) .W64)
     ⟨.low (.reg .X5) .W64, .imm ⟨.int64 16, some .Post⟩⟩⟩]

open Std.ExtHashMap in
/-- The branch lands on `L` (not the `brk`, which has no step), and the store writes `x3` at the
old `x5` and `x4` after it, and advances `x5` by 16. -/
theorem progC_run [PACFunction] (R : SymbolResolver) [Kraken.WellFormedLayout progC]
    (s : MachineData) (bs bs₂ : List UInt8) (hl : bs.length = 8) (hl₂ : bs₂.length = 8)
    (hx : s.regs.getXReg .X0 ≠ 0)
    (hd : s.dmem = (bs ++ bs₂).At (s.regs.getXReg .X5).toBitVec) :
    Step.Run R progC (fun st => st.pc = progC.toExecutable.addrOf 4 ∧
      st.data.regs.getXReg .X5 = s.regs.getXReg .X5 + 16 ∧
      st.data.dmem =⋆
        Eq ((Int.toBytes 8 (s.regs.getXReg .X3).toBitVec.toInt).At
          (s.regs.getXReg .X5).toBitVec) ⋆
        Eq ((Int.toBytes 8 (s.regs.getXReg .X4).toBitVec.toInt).At
          ((s.regs.getXReg .X5).toBitVec + 8#64)) ⋆ emp)
      ⟨s, progC.toExecutable.addrOf 0⟩ := by
  have key : (Eq (bs.At (s.regs.getXReg .X5).toBitVec) ⋆
      Eq (bs₂.At ((s.regs.getXReg .X5).toBitVec + 8#64)) ⋆ emp) s.dmem := by
    rw [sep_emp]
    have h := (Mem.At_append_sep bs bs₂ (s.regs.getXReg .X5).toBitVec
      (by simp [hl, hl₂])).symm ▸ hd.symm
    rw [hl] at h
    exact h
  refine Step.cbnz (k := 0) rfl (fun _ => ?_) (fun h => absurd ?_ hx)
  · have ht : Step.target R progC 0 (.label "L") = progC.toExecutable.addrOf 2 := by
      simp only [Step.target, evalBranchTarget_label]
      exact Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (p := progC)
        (lbl := "L") rfl)
    rw [ht]
    refine Step.label (k := 2) rfl ?_
    refine Step.stp (k := 3) (bs := bs) (bs₂ := bs₂) (Rest := emp) rfl (fun h => nomatch h)
      (by simpa using key) hl hl₂ ?_
    refine .done _ ⟨rfl, ?_, ?_⟩
    · dsimp only
      simp only [immWb_some, setRegOrSp64_reg, getRegOrSp64_reg, getXReg_setXReg_self]
      rfl
    · have e3 : s.regs.getRegOrZr (.low (.reg .X3) .W64) = (s.regs.getXReg .X3).toBitVec := by
        simp
      have e4 : s.regs.getRegOrZr (.low (.reg .X4) .W64) = (s.regs.getXReg .X4).toBitVec := by
        simp
      dsimp only
      simp only [immAddr_post, getRegOrSp64_reg, e3, e4]
      exact Interp.storeInt_sep₂ key hl hl₂ _ _
  · have e0 : s.regs.getRegOrZr (.low (.reg .X0) .W64) = (s.regs.getXReg .X0).toBitVec := by
      simp
    rw [e0] at h
    exact UInt64.toBitVec_inj.1 h

/-- **A relative jump table's entry 2**, from the range premise of the relocation its word
actually leaves (`itemFixups` of the word, as `CheckedProgram.relocs_ok` takes it: every fixup's
`InRange (S + addend) (place + offset)`, the entry at `t + 8`): the image holds `c - t` at
`t + 8`, and `ldrsw` reads it back. -/
theorem relTable_entry_two (A : Kraken.Label → Int64) (c t : Int) (hc : A "c" = Int64.ofInt c)
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ DataImage A ((relTable ["a", "b", "c"]).map (.word 4 ·)) (Int64.ofInt t) ⋆ R)
    (hR : ∀ f ∈ itemFixups (.kraken (.word 4 ((relTable ["a", "b", "c"])[2]'(by decide)))),
      f.kind.InRange (c + f.addend) (t + 8 + f.offset)) :
    (∃ R', m =⋆ Eq ((Int.toBytes 4 (A "c" - Int64.ofInt t).toInt).At
        (Int64.ofInt t + 8).toBitVec) ⋆ R') ∧
      BitVec.signExtend 64 (BitVec.ofInt 32
        (Int.ofBytes (Int.toBytes 4 (A "c" - Int64.ofInt t).toInt))) =
        (A "c" - Int64.ofInt t).toBitVec := by
  have hw : AArch64.wordFixup 4 ((relTable ["a", "b", "c"])[2]'(by decide)) =
      some { offset := 0, kind := .prel32, symbol := "c", addend := 8 } :=
    wordFixup_pcRelWord "c" (.ofNat (4 * 2)) (by decide)
  have hf : Prel32Fits (A "c") (Int64.ofInt t) := by
    rw [hc]
    have h8 : (Int64.ofNat (4 * 2)).toInt = 8 := by decide
    exact Prel32Fits.of_wordFixup (k := .ofNat (4 * 2)) hw (by omega)
      (hR _ (by simp [itemFixups, hw]))
  refine ⟨?_, Prel32Fits.ldrsw hf⟩
  exact DataImage.relTable_entry A (cs := ["a", "b", "c"]) (i := 2) (by simp) h

open Std.ExtHashMap in
/-- `ldr w1, [x2], #4; str w1, [x3], #4`: one iteration of a 4-byte copy loop, post-indexed. -/
def progD : Kraken.AArch64.Program :=
  [.instr ⟨.W32, .LDR (.low (.reg .X1) .W32)
     (.addr ⟨.low (.reg .X2) .W64, .imm ⟨.int64 4, some .Post⟩⟩)⟩,
   .instr ⟨.W32, .STR (.low (.reg .X1) .W32) ⟨.low (.reg .X3) .W64, .imm ⟨.int64 4, some .Post⟩⟩⟩]

open Std.ExtHashMap in
/-- The word is read at the old `x2` and written at the old `x3`, and both advance by 4. -/
theorem progD_run [PACFunction] (R : SymbolResolver) [Kraken.WellFormedLayout progD]
    (s : MachineData) (bs bs₂ : List UInt8) (hl : bs.length = 4) (hl₂ : bs₂.length = 4)
    (hd : s.dmem =⋆ Eq (bs.At (s.regs.getXReg .X2).toBitVec) ⋆
      Eq (bs₂.At (s.regs.getXReg .X3).toBitVec) ⋆ emp) :
    Step.Run R progD (fun st => st.pc = progD.toExecutable.addrOf 2 ∧
      st.data.regs.getXReg .X2 = s.regs.getXReg .X2 + 4 ∧
      st.data.regs.getXReg .X3 = s.regs.getXReg .X3 + 4 ∧
      st.data.regs.getXReg .X1 =
        UInt64.ofBitVec ((BitVec.ofInt 32 (Int.ofBytes bs)).setWidth 64) ∧
      st.data.dmem =⋆ Eq (bs.At (s.regs.getXReg .X2).toBitVec) ⋆
        Eq ((Int.toBytes 4 (BitVec.ofInt 32 (Int.ofBytes bs)).toInt).At
          (s.regs.getXReg .X3).toBitVec) ⋆ emp)
      ⟨s, progD.toExecutable.addrOf 0⟩ := by
  refine Step.ldr (k := 0) (bs := bs)
    (Rest := Eq (bs₂.At (s.regs.getXReg .X3).toBitVec) ⋆ emp) rfl (fun h => nomatch h)
    (by simp only [immAddr_post, getRegOrSp64_reg]; rw [← sep_assoc]; exact hd) hl ?_
  have hd₂ := hd
  rw [sep_assoc, sep_comm_l] at hd₂
  refine Step.str (k := 1) (bs := bs₂) rfl (fun h => nomatch h)
    (by simpa [getXReg_setXReg_ne] using hd₂) hl₂ ?_
  refine .done _ ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [getXReg_setXReg_ne, getXReg_setXReg_self]
  · simp [getXReg_setXReg_ne, getXReg_setXReg_self]
  · simp [getXReg_setXReg_ne, getXReg_setXReg_self]
  · have hst := Mem.storeInt_sep _ 4 bs₂ _ s.dmem ⟨hd₂, hl₂⟩
      (BitVec.ofInt 32 (Int.ofBytes bs)).toInt
    rw [sep_comm_l, ← sep_assoc] at hst
    simpa [getXReg_setXReg_ne, getXReg_setXReg_self] using hst

/-- The labels of `relTable_entry_two`'s table at `0x2000`, with case `c` below it, so its
entry is negative. -/
def tblA (l : Kraken.Label) : Int64 := if l == "c" then 0x1000 else 0x3000

open Std.ExtHashMap in
/-- `L: ldrsw x0, [x1, x0, lsl #2]`: the jump-table load, at index 1, its destination the index. -/
def progF : Kraken.AArch64.Program :=
  [.label "L",
   .instr ⟨.W64, .LDRSW (.low (.reg .X0) .W64)
     (.addr ⟨.low (.reg .X1) .W64, .reg ⟨⟨.W64, .low (.reg .X0) .W64⟩, ⟨.UXTX, .E2⟩⟩⟩)⟩]

open Std.ExtHashMap in
/-- **`Step.ldrsw_reg` on a table's image**: with the table `relTable ["a", "b", "c"]` at
`0x2000` (`x1`) and index 2 (`x0`), the bytes of entry 2 come from the table's image
(`DataImage.relTable_entry`), its fit from the relocation the word leaves
(`Prel32Fits.of_wordFixup`, its range premise decided), and `x0` ends holding the sign-extended
entry, `0x1000 - 0x2000`, negative. -/
theorem progF_run [PACFunction] (R : SymbolResolver) [Kraken.WellFormedLayout progF]
    (s : MachineData) {Rm : Mem 64 → Prop} (hx0 : s.regs.getXReg .X0 = 2)
    (hx1 : s.regs.getXReg .X1 = 0x2000)
    (h : s.dmem =⋆ DataImage tblA ((relTable ["a", "b", "c"]).map (.word 4 ·)) 0x2000 ⋆ Rm) :
    Step.Run R progF (fun st => st.pc = progF.toExecutable.addrOf 2 ∧
      st.data.regs.getXReg .X0 = 0xFFFF_FFFF_FFFF_F000)
      ⟨s, progF.toExecutable.addrOf 1⟩ := by
  have hw : AArch64.wordFixup 4 ((relTable ["a", "b", "c"])[2]'(by decide)) =
      some { offset := 0, kind := .prel32, symbol := "c", addend := 8 } :=
    wordFixup_pcRelWord "c" (.ofNat (4 * 2)) (by decide)
  have hR : ∀ f ∈ itemFixups (.kraken (.word 4 ((relTable ["a", "b", "c"])[2]'(by decide)))),
      f.kind.InRange (0x1000 + f.addend) (0x2000 + 8 + f.offset) := by
    simp only [itemFixups, hw, Option.toList_some, List.mem_singleton, forall_eq]
    decide
  have hf : Prel32Fits (tblA "c") (Int64.ofInt 0x2000) := by
    have h8 : (Int64.ofNat (4 * 2)).toInt = 8 := by decide
    exact Prel32Fits.of_wordFixup (S := 0x1000) (k := .ofNat (4 * 2)) hw (by omega)
      (hR _ (by simp [itemFixups, hw]))
  obtain ⟨R', hm⟩ := DataImage.relTable_entry tblA (cs := ["a", "b", "c"]) (i := 2) (by decide) h
  refine Step.ldrsw_reg (k := 1) (bs := Int.toBytes 4 (tblA "c" - 0x2000).toInt) (Rest := R') rfl
    (fun h => nomatch h) ?_ (Int.toBytes_length ..) ?_
  · have ha : s.regs.getRegOrSp64 (.reg .X1) + BitVec.ofInt 64
        ((s.regs.getRegOrZr64 (.reg .X0)).apply_mem_extend ⟨.UXTX, .E2⟩) =
        ((0x2000 : Int64) + .ofNat (4 * 2)).toBitVec := by
      simp only [getRegOrSp64_reg, getRegOrZr64_reg, hx0, hx1]
      decide
    exact ha ▸ hm
  refine .done _ ⟨rfl, ?_⟩
  have hx := Prel32Fits.ldrsw hf
  simp only [setRegOrZr_low_reg, getXReg_setXReg_self]
  rw [show (Int64.ofInt 0x2000 : Int64) = 0x2000 from rfl] at hx
  rw [BitVec.setWidth_eq, hx]
  decide

/-! ### A local alignment lift in a unit that writes `sp`

`progE` opens with a prologue that writes `sp` (`sub sp, sp, #16`), so `keepsSpB progE` is false
and neither `eventually_aligned` nor `Verified.toAligned` applies. The run from index 1 (the call
sequence, say) stays at indices 1 and 2 (the invariant `I`), stops at the end (index 3), and the
prologue is neither in `I` nor a stop; `gstepUntil_aligned` lifts it. -/

open Std.ExtHashMap in
/-- `sub sp, sp, #16; movz x0, #1; movz x1, #2`. -/
def progE : Kraken.AArch64.Program :=
  [.instr ⟨.W64, .SUB_e (.low .SP .W64) (.low .SP .W64) (.imm ⟨.int64 16, .S0⟩)⟩,
   .instr ⟨.W64, .MOVZ (.low (.reg .X0) .W64) (.int64 1) .LSL0⟩,
   .instr ⟨.W64, .MOVZ (.low (.reg .X1) .W64) (.int64 2) .LSL0⟩]

/-- The prologue writes `sp`. -/
example : keepsSpB progE = false := by decide

open Std.ExtHashMap in
/-- `progE`'s addresses `0`–`3` are distinct (every directive is an instruction). -/
theorem progE_addrOf_inj [l : Kraken.WellFormedLayout progE] {j k : Nat} (hj : j ≤ 3)
    (hk : k ≤ 3) (h : progE.toExecutable.addrOf j = progE.toExecutable.addrOf k) : j = k := by
  have he := Kraken.Program.sizeBefore_eq_of_addrOf_eq progE h
  have hsz (i : Nat) (hi : i < 3) : 0 < l.size i ∧ progE.toExecutable.sizeBefore (i + 1) =
      progE.toExecutable.sizeBefore i + l.size i := by
    obtain ⟨d, hd, hdi⟩ : ∃ d, progE[i]? = some d ∧ ∃ op, d = .instr op := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> exact ⟨_, rfl, _, rfl⟩
    obtain ⟨op, rfl⟩ := hdi
    refine ⟨?_, progE.toExecutable.sizeBefore_succ (c := ⟨.instr op, l.size i⟩) ?_⟩
    · simp only [Kraken.Layout.size, hd]; exact l.instrSize_pos i
    · simp [Kraken.Layout.apply_getElem?, hd]
  have h0 : (Kraken.Program.toExecutable progE).sizeBefore 0 = 0 := by
    simp [Kraken.Executable.sizeBefore]
  have p0 := (hsz 0 (by decide)).1
  have p1 := (hsz 1 (by decide)).1
  have p2 := (hsz 2 (by decide)).1
  have s1 : (Kraken.Program.toExecutable progE).sizeBefore 1 =
      (Kraken.Program.toExecutable progE).sizeBefore 0 + l.size 0 := (hsz 0 (by decide)).2
  have s2 : (Kraken.Program.toExecutable progE).sizeBefore 2 =
      (Kraken.Program.toExecutable progE).sizeBefore 1 + l.size 1 := (hsz 1 (by decide)).2
  have s3 : (Kraken.Program.toExecutable progE).sizeBefore 3 =
      (Kraken.Program.toExecutable progE).sizeBefore 2 + l.size 2 := (hsz 2 (by decide)).2
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> omega

open Std.ExtHashMap VerifiedAsm in
theorem progE_aligned [PACFunction] [Kraken.WellFormedLayout progE] (s : MachineData)
    (ha : SpAligned s) :
    Eventually (fun st P => (st.pc = progE.toExecutable.addrOf 1 ∨
        st.pc = progE.toExecutable.addrOf 2) ∧
      gstepUntil (alignedMachine SymbolResolver.empty) (fun _ => True) progE.toExecutable
        (fun st => st.pc = progE.toExecutable.addrOf 3) st P)
      (fun st => (st.pc = progE.toExecutable.addrOf 3 ∧ st.data.regs.getXReg .X1 = 2) ∧
        st.data.regs.SP = s.regs.SP)
      ⟨s, progE.toExecutable.addrOf 1⟩ := by
  let e := progE.toExecutable
  -- The invariant puts the pc at the movz instructions only: not at the prologue.
  have hloc : ∀ st : MachineState, (st.pc = e.addrOf 1 ∨ st.pc = e.addrOf 2) →
      ∀ c ∈ e.directivesAtAddress st.pc, Directive.keepsSp c.directive = true := by
    intro st hI c hc
    obtain ⟨⟨i, hi⟩, rfl, hpc⟩ := Kraken.Program.mem_directivesAtAddress progE hc
    have hi3 : i < 3 := by simpa [progE] using hi
    change e.addrOf i = st.pc at hpc
    have hi1 : 1 ≤ i := by
      rcases hI with h | h <;> rw [h] at hpc
      · have := progE_addrOf_inj (j := i) (k := 1) (by omega) (by omega) hpc; omega
      · have := progE_addrOf_inj (j := i) (k := 2) (by omega) (by omega) hpc; omega
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> rfl
  have hstep (k : Nat) (i : Instr) (hk : progE[k]? = some (.instr i)) (s' : MachineData)
      (mid : MachineState → Prop) :
      @step1 _ SymbolResolver.empty e ⟨s', e.addrOf k⟩ mid =
        (@Directive.interp e.labels _ SymbolResolver.empty (.instr i) s'
          (Step.range progE k) (fun s'' => .done ⟨s'', e.addrOf (k + 1)⟩)
          (fun a s'' => .done ⟨s'', a⟩)).All mid := by
    exact Step.step1_at _ hk s' mid
  have hns (k : Nat) (hk : k < 3) : ¬ e.addrOf k = e.addrOf 3 := fun h => by
    have := progE_addrOf_inj (j := k) (k := 3) (by omega) (Nat.le_refl 3) h; omega
  have h : Eventually (fun st P => (st.pc = e.addrOf 1 ∨ st.pc = e.addrOf 2) ∧
      gstepUntil machine (fun _ => True) e (fun st => st.pc = e.addrOf 3) st P)
      (fun st => st.pc = e.addrOf 3 ∧ st.data.regs.getXReg .X1 = 2) ⟨s, e.addrOf 1⟩ := by
    refine .step _ _ ⟨.inl rfl, hns 1 (by decide), fun _ _ _ => trivial,
      (hstep 1 _ rfl s _).mpr (by rw [Interp.movz]; exact rfl)⟩ ?_
    rintro _ rfl
    refine .step _ _ ⟨.inr rfl, hns 2 (by decide), fun _ _ _ => trivial,
      (hstep 2 _ rfl _ _).mpr (by rw [Interp.movz]; exact rfl)⟩ ?_
    rintro _ rfl
    exact .done _ ⟨rfl, by simp [getXReg_setXReg_self]⟩
  exact gstepUntil_aligned _ hloc h ha

/-- The lift takes a guarded run of `progE` linked against any resolver `R` (here a hypothesis),
and gives one of `alignedMachine R`: the run's resolver is kept, not reset to the empty one. -/
example [PACFunction] (R : SymbolResolver) [Kraken.WellFormedLayout progE]
    (I : MachineState → Prop) (stop : MachineState → Prop) (post : MachineState → Prop)
    (init : MachineState)
    (hloc : ∀ st, I st → ∀ c ∈ progE.toExecutable.directivesAtAddress st.pc,
      Directive.keepsSp c.directive = true)
    (h : Eventually (fun st P => I st ∧ ¬ stop st ∧
      VerifiedAsm.CallGuard machine (fun _ => True) progE.toExecutable st ∧ @step1 _ R progE.toExecutable st P)
      post init)
    (ha : SpAligned init.data) :
    Eventually (fun st P => I st ∧
      VerifiedAsm.gstepUntil (alignedMachine R) (fun _ => True) progE.toExecutable stop st P)
      (fun st => post st ∧ st.data.regs.SP = init.data.regs.SP) init :=
  gstepUntil_aligned I hloc h ha

/-! ## The driver -/

def iterations : Nat := 300

def run : StateT (Array String) IO Unit := do
  let gens : List (String × G (List String)) := [("add/sub", addSub),
    ("cmp bounds", cmpDirected), ("shifted", shifted),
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
  let mut executed := 0
  for _ in [0:iterations * 4] do
    let ((fs, ch, ex), seed') := keepsSpCase.run seed
    seed := seed'
    failures := failures ++ fs.toArray
    spChanged := spChanged || ch
    if ex then executed := executed + 1
  -- Most random instructions must execute, or the check above says little.
  if executed < iterations * 2 then
    failures := failures.push
      s!"writesSp: only {executed} of {iterations * 4} random instructions executed"
  if !spChanged then failures := failures.push "writesSp: no sp writer changed sp (test is vacuous)"
  let ((base, s), seed') := (do let b ← randBase; return (b, ← randState b)).run seed
  seed := seed'
  failures := failures ++ (spControlFailures base s).toArray
  failures := failures ++ keepsSpBFailures.toArray
  -- One message per distinct failure.
  let distinct := failures.foldl (fun acc f => if acc.contains f then acc else acc.push f) #[]
  modify (· ++ distinct.map ("a64 step: " ++ ·))

end A64StepTests
