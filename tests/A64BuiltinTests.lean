/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Builtin.Spec
import AArch64Asm.Select.Spec
import AArch64Asm.Const.MovImm
import AArch64Asm.Interface
import A64AgreeParts

/-!
# Unit tests of the AArch64 builtins, `Select` and `Const.movImm`

`#guard`s, run at build time (`lake build A64BuiltinTests`, and so by `lake test`), on
`AArch64Asm.Builtin`, `AArch64Asm.Select` and `AArch64Asm.Const.MovImm` (milestone 19, step
19.2):

* the printed text of every block at every width (the 16-bit `clz`'s `lsl` prints as its
  `ubfm` form);
* every block, at every width and condition, and `movImm` on a sample of constants and on
  explicit `orr` cases (`orr ..., wzr, ...` at 32 bits, and 64-bit immediates with the top bit
  set), in a function from `Frame.function`, passes `AArch64Asm.check` under every code model
  (so the encoder accepts every instruction, and every `movz`/`movk`/`movn`/`orr` immediate);
* runs in Kraken's executable semantics (`Program.fakeLayout`, memory empty so that any access
  faults) from a state with every register distinct, against independent `Nat` models: the byte
  reversal, `clz` and `ctz` (the width at zero) at 0, 1, every single bit and pseudo-random
  values, for distinct registers and for `src = dst` (`clz` and `ctz` scan the bits one by
  one, so they share no code with `BitVec.clz`'s `Nat.log2`); every register but `dst`, `sp`, NZCV and
  memory unchanged; and the results zero-extended (the 16-bit `bswap` clears bits 63:16);
* `Select.gpr` and `Select.csel` for every condition and every NZCV, at both widths, against
  the Arm ARM's `ConditionHolds` written out from the condition's encoding (bits 3:1 choose the
  test, bit 0 inverts it except for `1111`), with aliased operands;
* `Const.movImm` at both widths on every constant whose halfwords are drawn from
  `{0, 0xffff, 0x1234, 0x8000}` and on pseudo-random ones: the value, and exactly the Arm
  ARM's preferred sequence of mnemonics, from an independent logical-immediate model (a
  repeated element with exactly two cyclic bit changes) and the halfword counts, including
  constants that both forms can load (`0xffff0000` at 32 bits takes `movz`,
  `0x8000800080008000` takes `orr`);
* `trap`'s step is Kraken's breakpoint with immediate `0x3e8`.

The GCC-linked harness is step 19.3's.
-/

open Kraken.AArch64 VerifiedAsm AArch64Asm AArch64Asm.Builtin

namespace A64BuiltinTests

/-! ## Text -/

def lines (p : Code) : List String := p.map Print.directive

#guard lines (bswapProg .w16 .X0 .X1) == ["rev16 w0, w1", "and w0, w0, #65535"]
#guard lines (bswapProg .w32 .X0 .X1) == ["rev w0, w1"]
#guard lines (bswapProg .w64 .X0 .X0) == ["rev x0, x0"]
#guard lines (clzProg .w16 .X2 .X3) ==
  ["ubfm w2, w3, #16, #15", "orr w2, w2, #32768", "clz w2, w2"]
#guard lines (clzProg .w32 .X2 .X3) == ["clz w2, w3"]
#guard lines (clzProg .w64 .X2 .X3) == ["clz x2, x3"]
#guard lines (ctzProg .w16 .X4 .X5) == ["orr w4, w5, #65536", "rbit w4, w4", "clz w4, w4"]
#guard lines (ctzProg .w32 .X4 .X5) == ["rbit w4, w5", "clz w4, w4"]
#guard lines (ctzProg .w64 .X4 .X5) == ["rbit x4, x5", "clz x4, x4"]
#guard lines trapProg == ["brk #1000"]
#guard lines (Select.gprProg .CS .W32 .X0 .X1) == ["csel w0, w1, w0, cs"]
#guard lines (Select.cselProg .NV .W64 .X0 .X1 .X2) == ["csel x0, x1, x2, nv"]

-- `movImm`: `movz`, `movz` at a higher halfword, `movn`, `orr`, and two-instruction sequences.
def mi (w : RegWidth) (n : Nat) : List String := lines (Const.movImmProg w .X3 (BitVec.ofNat _ n))

#guard mi .W64 0 == ["movz x3, #0, lsl #0"]
#guard mi .W64 0x12340000 == ["movz x3, #4660, lsl #16"]
#guard mi .W64 0x1234000000000000 == ["movz x3, #4660, lsl #48"]
#guard mi .W64 0xffffffffffff1234 == ["movn x3, #60875, lsl #0"]
#guard mi .W64 0xffffffffffffffff == ["movn x3, #0, lsl #0"]
#guard mi .W64 0x5555555555555555 == ["orr x3, xzr, #6148914691236517205"]
#guard mi .W64 0xffff0000ffff1234 == ["movn x3, #60875, lsl #0", "movk x3, #0, lsl #32"]
#guard mi .W64 0x1234000056780000 == ["movz x3, #22136, lsl #16", "movk x3, #4660, lsl #48"]
#guard mi .W32 0xffff1234 == ["movn w3, #60875, lsl #0"]
#guard mi .W32 0xff00ff00 == ["orr w3, wzr, #4278255360"]
#guard mi .W32 0x12345678 == ["movz w3, #22136, lsl #0", "movk w3, #4660, lsl #16"]

/-! ## `AArch64Asm.check` under every code model -/

def fSym : Symbol :=
  { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lf_end")) }

def cms : List CodeModel := [.nonPic, .pie, .pic]

/-- The code in one leaf function `f`, from `Frame.function`, passes `check` under every code
model. -/
def checks (p : Code) : Bool :=
  match Frame.function { leaf := true } "f" [.code { prog := p }] with
  | .error _ => false
  | .ok items =>
    let prog : AArch64Asm.Program :=
      { sections := [{ name := .text, items := items ++ [Item.label ".Lf_end"] }],
        symbols := [fSym] }
    cms.all fun cm => (AArch64Asm.check { codeModel := cm } prog) matches .ok _

def regPairs : List (XReg × XReg) := [(.X0, .X1), (.X5, .X5), (.X9, .X0), (.X17, .X15)]

#guard OpWidth.all.all fun w => regPairs.all fun (d, s) =>
  checks (bswapProg w d s ++ clzProg w d s ++ ctzProg w d s)
#guard checks trapProg
#guard Select.allCondCodes.all fun cc => [RegWidth.W32, .W64].all fun w =>
  checks (Select.gprProg cc w .X0 .X1 ++ Select.cselProg cc w .X2 .X3 .X3)

/-! ## Pseudo-random numbers (xorshift64) -/

def xorshift (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

/-- `n` pseudo-random 64-bit values. -/
def randoms (n : Nat) (seed : UInt64 := 0x2545f4914f6cdd1d) : List Nat :=
  ((List.range n).foldl (fun (acc, x) _ => let x := xorshift x; (x.toNat :: acc, x))
    (([] : List Nat), seed)).1

/-- 0, 1, every single bit, some edge values, and pseudo-random values. -/
def values : List Nat :=
  [0, 1, 0xff, 0xff00, 0xffff, 0x10000, 0x8000_0000, 0xffff_ffff, 0x1_0000_0000,
    0xffff_ffff_ffff_ffff, 0xdead_0000_beef_0000, 0x0000_f000_0000_0001] ++
  (List.range 64).map (2 ^ ·) ++ randoms 200

#guard checks ((values.take 40).flatMap fun n =>
  Const.movImmProg .W64 .X3 (BitVec.ofNat 64 n) ++ Const.movImmProg .W32 .X4 (BitVec.ofNat 32 n))

-- The `orr` forms: at 32 bits (`orr ..., wzr, ...`), and at 64 bits with the top bit set.
def orrCases : List (RegWidth × Nat) :=
  [(.W32, 0xff00_ff00), (.W32, 0x5555_5555), (.W32, 0x8000_0001), (.W32, 0x7fff_fffe),
   (.W64, 0x8000_8000_8000_8000), (.W64, 0xaaaa_aaaa_aaaa_aaaa), (.W64, 0x8000_0000_0000_0001),
   (.W64, 0xfffe_fffe_fffe_fffe)]

-- The 32-bit `movz` and `movk` fallback.
#guard mi .W32 0x1234_5678 == ["movz w3, #22136, lsl #0", "movk w3, #4660, lsl #16"] &&
  checks (Const.movImmProg .W32 .X3 0x1234_5678#32)

#guard orrCases.all fun (w, n) =>
  let p := Const.movImmProg w .X4 (BitVec.ofNat _ n)
  (lines p).length == 1 && ((lines p).headD "").startsWith
    (if w == .W32 then "orr w4, wzr, #" else "orr x4, xzr, #") && checks p

/-! ## Runs in Kraken's executable semantics -/

/- The runs execute no pointer-authentication instruction, and their code refers to no symbol. -/
attribute [local instance] PACFunction.unimplemented SymbolResolver.empty

/-- Run `p` from `s` to its end. -/
def run (p : Code) (s : MachineData) (fuel : Nat := 1000) : Except String MachineData := do
  let e := Program.fakeLayout p
  let stop := e.addrOf p.length
  let mut st : MachineState := { data := s, pc := e.startAddr }
  for _ in [0:fuel] do
    if st.pc == stop then return st.data
    st ← (e.step st .done).run (hash st.data.regs)
  throw "out of fuel"

def xregs : List XReg := [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12,
  .X13, .X14, .X15, .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28,
  .X29, .X30]

/-- Every register a distinct value, `src` holding `v`, `sp` and NZCV set, memory empty. -/
def init (src : XReg) (v : Nat) (flags : StatusFlags := ⟨true, false, true, false⟩) :
    MachineData :=
  let regs : Reg64s := xregs.zipIdx.foldl (init := { SP := 0x7fff_0000 })
    fun r (x, i) => r.setXReg x (BitVec.ofNat 64 (0x0123_4567_89ab_cdef * (i + 3) + i))
  { regs := regs.setXReg src (BitVec.ofNat 64 v), status := flags, tpidrEL0 := 0x5a5a }

/-- `p` from `s` leaves `expect` in `dst` and changes nothing else. -/
def runs (p : Code) (s : MachineData) (dst : XReg) (expect : Nat) : Bool :=
  match run p s with
  | .error _ => false
  | .ok s' =>
    (s'.regs.getXReg dst).toNat == expect &&
      A64AgreeParts.agrees { xregs := [dst] } s s' && s'.dmem == s.dmem

/-! ### `Nat` models -/

def bswapNat (bits x : Nat) : Nat :=
  let x := x % 2 ^ bits
  (List.range (bits / 8)).foldl (fun acc i => acc * 256 + x / 2 ^ (8 * i) % 256) 0

/-- Scans the bits from the most significant down, counting zeros until the first one. (This
avoids `Nat.log2`, which `BitVec.clz` itself uses.) -/
def clzNat (bits x : Nat) : Nat :=
  let x := x % 2 ^ bits
  ((List.range bits).reverse.takeWhile fun i => x / 2 ^ i % 2 = 0).length

/-- Scans the bits from the least significant up, counting zeros until the first one. -/
def ctzNat (bits x : Nat) : Nat :=
  let x := x % 2 ^ bits
  ((List.range bits).takeWhile fun i => x / 2 ^ i % 2 = 0).length

#guard bswapNat 16 0x1234 == 0x3412 && bswapNat 32 0x12345678 == 0x78563412
#guard clzNat 16 0 == 16 && clzNat 16 1 == 15 && clzNat 64 (2 ^ 63) == 0 &&
  clzNat 32 0x00ff_0000 == 8 && ctzNat 64 0 == 64 && ctzNat 32 0x80 == 7 && ctzNat 16 0x8000 == 15

-- Every builtin at every width, for every register pair (`src = dst` included) and value.
#guard OpWidth.all.all fun w => regPairs.all fun (d, src) => values.all fun v =>
  let s := init src v
  runs (bswapProg w d src) s d (bswapNat w.bits v) &&
    runs (clzProg w d src) s d (clzNat w.bits v) &&
    runs (ctzProg w d src) s d (ctzNat w.bits v)

-- The 16-bit forms read only the low halfword: bits above it are ignored, and the result is
-- zero-extended.
#guard runs (bswapProg .w16 .X0 .X1) (init .X1 0xffff_ffff_ffff_1234) .X0 0x3412
#guard runs (clzProg .w16 .X0 .X1) (init .X1 0xffff_ffff_ffff_0000) .X0 16
#guard runs (ctzProg .w16 .X0 .X1) (init .X1 0xffff_ffff_ffff_0000) .X0 16
#guard runs (ctzProg .w16 .X0 .X0) (init .X0 0x0001_0000) .X0 16

/-! ### `Select` -/

/-- The condition's encoding (Arm ARM, C1.2.4). -/
def condNum : CondCode → Nat
  | .EQ => 0 | .NE => 1 | .CS => 2 | .CC => 3 | .MI => 4 | .PL => 5 | .VS => 6 | .VC => 7
  | .HI => 8 | .LS => 9 | .GE => 10 | .LT => 11 | .GT => 12 | .LE => 13 | .AL => 14 | .NV => 15

/-- The Arm ARM's `ConditionHolds`: bits 3:1 choose the test, bit 0 inverts it, except for
`1111`. -/
def holds (cc : CondCode) (f : StatusFlags) : Bool :=
  let c := condNum cc
  let base := match c / 2 with
    | 0 => f.z | 1 => f.c | 2 => f.n | 3 => f.v | 4 => f.c && !f.z | 5 => f.n == f.v
    | 6 => f.n == f.v && !f.z | _ => true
  if c % 2 = 1 && c != 15 then !base else base

def allFlags : List StatusFlags :=
  (List.range 16).map fun i => ⟨i % 2 = 1, i / 2 % 2 = 1, i / 4 % 2 = 1, i / 8 % 2 = 1⟩

#guard Select.allCondCodes.all fun cc => [RegWidth.W32, .W64].all fun w => allFlags.all fun f =>
  let s := init .X1 0xfedc_ba98_7654_3210 f
  let a := (s.regs.getXReg .X1).toNat % 2 ^ w.bits
  let b := (s.regs.getXReg .X2).toNat % 2 ^ w.bits
  let d := (s.regs.getXReg .X0).toNat % 2 ^ w.bits
  runs (Select.cselProg cc w .X0 .X1 .X2) s .X0 (if holds cc f then a else b) &&
    runs (Select.gprProg cc w .X0 .X1) s .X0 (if holds cc f then a else d) &&
    -- aliased: `dst = a`, `a = b`
    runs (Select.cselProg cc w .X1 .X1 .X2) s .X1 (if holds cc f then a else b) &&
    runs (Select.cselProg cc w .X0 .X2 .X2) s .X0 b

/-! ### `Const.movImm` -/

def halves : List Nat := [0, 0xffff, 0x1234, 0x8000]

/-- Every constant whose halfwords are in `halves`, at width `w`. -/
def halfwordValues (w : RegWidth) : List Nat :=
  (List.range (4 ^ (w.bits / 16))).map fun k =>
    (List.range (w.bits / 16)).foldl (fun acc i => acc + halves[k / 4 ^ i % 4]! * 2 ^ (16 * i)) 0

/-- `n` is a logical (bitmask) immediate at `bits` bits (Arm ARM, `DecodeBitMasks`): neither
all zeros nor all ones, and a repetition of an element of 2, 4, ..., `bits` bits which is a
rotated run of ones. An element is such a run exactly when, read cyclically, its bits change
value exactly twice. This is independent of the encoder's `encodeBitMask`. -/
def logicalNat (bits n : Nat) : Bool :=
  let bit (i : Nat) := n / 2 ^ i % 2
  [2, 4, 8, 16, 32, 64].any fun e => e ≤ bits &&
    (List.range bits).all (fun i => bit i == bit (i % e)) &&
    ((List.range e).filter fun i => bit i != bit ((i + 1) % e)).length == 2

#guard logicalNat 64 0x5555_5555_5555_5555 && logicalNat 32 0xff00_ff00 &&
  logicalNat 32 0xffff_0000 && logicalNat 64 0x8000_8000_8000_8000 && logicalNat 64 1 &&
  !logicalNat 64 0 && !logicalNat 32 0xffff_ffff && !logicalNat 64 0x1234 &&
  !logicalNat 64 0x5 && !logicalNat 32 0x0001_0003

/-- The mnemonics of the Arm ARM's preferred `MOV` sequence for `n` at `bits` bits: one `movz`
when at most one halfword is nonzero; otherwise one `movn` when at most one halfword is not
`0xffff`; otherwise one `orr` when `n` is a logical immediate; otherwise `movz` (or `movn`, when
`0xffff` halfwords outnumber zero ones) and one `movk` per remaining halfword that differs from
that background. -/
def movMnemonics (bits n : Nat) : List String :=
  let hs := (List.range (bits / 16)).map fun i => n / 2 ^ (16 * i) % 2 ^ 16
  let nz := hs.countP (· != 0)
  let nf := hs.countP (· != 0xffff)
  if nz ≤ 1 then ["movz"]
  else if nf ≤ 1 then ["movn"]
  else if logicalNat bits n then ["orr"]
  else if nf < nz then "movn" :: List.replicate (nf - 1) "movk"
  else "movz" :: List.replicate (nz - 1) "movk"

def mnemonics (p : Code) : List String := (lines p).map fun l => (l.splitOn " ").headD ""

-- Both a move-wide and a logical immediate: the move-wide form wins at one instruction, `orr`
-- wins against a longer sequence.
#guard movMnemonics 32 0xffff_0000 == ["movz"] && mi .W32 0xffff_0000 == ["movz w3, #65535, lsl #16"]
#guard movMnemonics 32 0x0000_ffff == ["movz"] && mi .W32 0x0000_ffff == ["movz w3, #65535, lsl #0"]
#guard movMnemonics 64 0xffff_ffff_0000_ffff == ["movn"] &&
  mi .W64 0xffff_ffff_0000_ffff == ["movn x3, #65535, lsl #16"]
#guard movMnemonics 64 0x8000_8000_8000_8000 == ["orr"] &&
  mi .W64 0x8000_8000_8000_8000 == ["orr x3, xzr, #-9223231297218904064"]
#guard movMnemonics 64 0x0000_ffff_ffff_0000 == ["orr"] &&
  mnemonics (Const.movImmProg .W64 .X3 0x0000_ffff_ffff_0000#64) == ["orr"]
#guard movMnemonics 64 0xffff_0000_ffff_1234 == ["movn", "movk"]
#guard movMnemonics 64 0x1234_0000_5678_9abc == ["movz", "movk", "movk"]

-- The value, and exactly the preferred sequence.
#guard [RegWidth.W32, .W64].all fun w =>
  (halfwordValues w ++ values.map (· % 2 ^ w.bits)).all fun n =>
    let p := Const.movImmProg w .X7 (BitVec.ofNat _ n)
    runs p (init .X1 0) .X7 n && mnemonics p == movMnemonics w.bits n

/-! ### `trap` -/

#guard
  let e := Program.fakeLayout trapProg
  match Executable.step e ⟨init .X0 0, e.startAddr⟩ .done with
  | .require_exec_access _ k => match k () with
    | .breakpoint i => i == BitVec.ofNat 16 0x3e8
    | _ => false
  | _ => false

end A64BuiltinTests
