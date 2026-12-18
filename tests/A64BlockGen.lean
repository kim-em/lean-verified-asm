/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Block.Code
import AArch64Asm.Interface

/-!
# AArch64 blocks harness: generator

`a64-blocks-gen MODE SEED OUTDIR` (milestone 19, step 19.6; `tests/aarch64/blocks/run.sh`)
writes, in `OUTDIR`:

* `blocks.s`: the functions `blk0`, `blk1`, ..., each the code of the fragment `Block.copy` or
  `Block.set` returns followed by `ret`, each checked as a program of its own (`AArch64Asm.emit`,
  PIE), and `blocks_sizes`, their sizes; the inventory and the table record the fragment's
  declared clobbers, which the driver and the model check;
* `blocks_cases.h`: the table the C driver `tests/aarch64/blocks/driver.c` runs;
* `blocks.txt`: the inventory, one line per function, which `run.sh` checks for coverage and
  from which it computes the number of checks the driver must report, and which
  `check_blocks.py` reads to run its own model of every function's instructions;
* `mut/`: the same three files for the mutants (`mut0`, ...): blocks deliberately broken one way
  each, which `run.sh` runs to show that every check can fail.

The grid is every size 0 to 512 at every alignment 1 to 16, with one copy and one set at each
point (`MODE` `quick`) or four of each (`long`). The other parameters of a grid case are random
(from `SEED`): the form (the default loop threshold, forced unrolled, or forced loop), whether
misaligned accesses are allowed, the base registers (any of `x0`–`x29` or `sp`, the same one for
both operands one time in six), the displacements (zero, small, at the ends of the pair, scaled
and unscaled offset ranges and beyond them, medium, near ±2^31, and any 64-bit value), the
scratch registers (equal data registers one time in eight), the fill (zero, an immediate or a
register), and where the operands lie in the driver's 4096-byte arena (apart, adjacent in either
order, or against either end of it). A draw `Block.copy` or `Block.set` refuses is drawn again.

After the grid come the directed families (`directed`), each tagged, every case of which must be
accepted (the generator fails otherwise, so a family cannot shrink by refusal): the
displacements at each addressing form's ends and beyond (`disp`, `loop-disp`), `sp` bases
(`sp`), one base register for both operands (`same-base`), a fill register that is the
destination base (`fill-is-base`, in the driver's low arena at a fixed address, fill 0 or `0xff`),
equal data registers when no pair is moved (`data-equal`), every kind of fill (`fill`), aligned
accesses only (`aligned`), large loops (`loop-big`), the default threshold's two sides
(`threshold`), and the scaled halfword and word forms' last offsets and the first beyond them
(`scaled`, with the addressing each must use, `want=`), and unused scratch registers equal to an
operand base (`scratch-alias`). `run.sh` pins every directed input tuple, placements included.

Registers are `x0`–`x29` (the driver sets them all; `x30` holds the return address), numbered as
in the driver; `sp` is 31.
-/

open Kraken.AArch64 VerifiedAsm AArch64Asm AArch64Asm.Block

namespace A64BlockGen

/-! ## Random numbers (xorshift64) -/

abbrev Rand := StateM UInt64

def next : Rand UInt64 := do
  let mut x ← get
  x := x ^^^ (x <<< 13)
  x := x ^^^ (x >>> 7)
  x := x ^^^ (x <<< 17)
  set x
  return x

def below (n : Nat) : Rand Nat := do
  if n == 0 then return 0
  return (← next).toNat % n

def chance (num den : Nat) : Rand Bool := do return (← below den) < num

def pick {α : Type} [Inhabited α] (xs : List α) : Rand α := do
  return xs[← below xs.length]!

/-! ## Registers -/

instance : Inhabited XReg := ⟨.X0⟩

/-- The registers the driver sets, in its order: `x0`–`x29`. -/
def regs : List XReg :=
  [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15, .X16,
   .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

def regIdx (r : XReg) : Nat := (regs.idxOf? r).getD 99

def regName (r : XReg) : String := s!"x{regIdx r}"

/-- A base's number in the driver: the register's, or 31 for `sp`. -/
def baseIdx : XRegOrSp → Nat
  | .reg r => regIdx r
  | .SP => 31

def baseName : XRegOrSp → String
  | .reg r => regName r
  | .SP => "sp"

/-! ## Cases -/

inductive Op where
  | copy (a : CopyArgs)
  | set (a : SetArgs)

instance : Inhabited Op := ⟨.set { n := 0, dst := ⟨.SP, 0⟩, fill := .zero }⟩

structure Case where
  op : Op
  /-- Offsets of the source and destination in the driver's arena (multiples of the
  alignment). -/
  srcOff : Nat := 0
  dstOff : Nat
  /-- The fill byte (a set; for a register fill, the byte the driver replicates into it). -/
  fill : UInt8 := 0
  /-- The destination is in the driver's low arena, at the fixed address `lowArena`. -/
  low : Bool := false
  /-- The family (`grid` or a directed family's name). -/
  tag : String
  /-- A mutant's name and its code (the mutants only). -/
  mutant : Option (String × Code) := none
  /-- The addressing `check_blocks.py` must see, besides what it derives itself: `direct` (every
  access through the operand's base) or `setup` (through a set-up register); the `scaled` family
  only. -/
  want : String := ""
  /-- The clobbers recorded instead of the fragment's (the `wrong-scratch` mutant only: a block
  that writes a register the caller did not offer, and declares it). -/
  declare : Option (List XReg) := none
  deriving Inhabited

def Case.n : Case → Nat
  | { op := .copy a, .. } => a.n
  | { op := .set a, .. } => a.n

/-- The arena's size, in bytes. -/
def arena : Nat := 4096

/-- The fixed address of the driver's low arena (`LOW_ARENA` in `driver.c`). -/
def lowArena : Int := 0x10000000

def roundUp (n a : Nat) : Nat := (n + a - 1) / a * a

def roundDown (n a : Nat) : Nat := n / a * a

/-- The displacement classes: zero, small, the ends of the pair range and beyond, the ends of
the scaled and unscaled ranges and beyond, medium, near ±2^31, any 64-bit value, and fixed large
ones. -/
def dispOf (n : Nat) : Rand Int := do
  match ← below 9 with
  | 0 | 1 => return 0
  | 2 => return ((← below 129 : Nat) : Int) - 64
  | 3 => pick ([-520, -512, -8, 8, 496, 504, 505, 512] : List Int)
  | 4 => pick ([-257, -256, 255, 256, 4095, 4096, 8190, 16380, 32760, 32768] : List Int)
  | 5 => return ((← below (1 <<< 21) : Nat) : Int) - (1 <<< 20)
  | 6 => pick ([-2 ^ 31, -2 ^ 31 - 1, 2 ^ 31 - 1 - (n : Int), 2 ^ 31] : List Int)
  | 7 => return ((← next).toNat : Int) - 2 ^ 63
  | _ => pick ([2 ^ 40 + 3, -2 ^ 52, 2 ^ 63 - 1, -2 ^ 63] : List Int)

/-- The offset nearest `off` (searching both ways) that is a multiple of `a` and, for an `sp`
base with displacement `d`, makes `sp = arena + off - d` 16-byte aligned. -/
def spFix (off a : Nat) (d : Int) : Option Nat :=
  let good (o : Nat) : Bool := o % a == 0 && ((o : Int) - d) % 16 == 0
  (List.range 256).findSome? fun k =>
    if good (off + k) then some (off + k)
    else if k ≤ off && good (off - k) then some (off - k) else none

/-- An `sp`-based operand's offset, fixed (`spFix`); other operands' as they are. -/
def fixFor (b : XRegOrSp) (off a : Nat) (d : Int) : Option Nat :=
  if b = .SP then spFix off a d else some off

/-- Both operands lie in the arena, and a copy's do not overlap. -/
def placed (n so dO : Nat) (copy : Bool) : Bool :=
  so + n ≤ arena && dO + n ≤ arena && (!copy || so + n ≤ dO || dO + n ≤ so)

/-- A copy's offsets: apart, adjacent in either order, or against either end of the arena. -/
def copyOffsets (n a : Nat) : Rand (Nat × Nat) := do
  let first := roundUp 64 a + a * (← below (64 / a + 1))
  let hi := roundDown (arena - n) a
  match ← below 6 with
  | 0 => return (first, first + roundUp n a)
  | 1 => return (first + roundUp n a, first)
  | 2 => return (0, hi)
  | 3 => return (hi, 0)
  | _ => return (first, roundUp 2048 a + a * (← below (64 / a + 1)))

/-- A set's offset: against either end of the arena, or anywhere. -/
def setOffset (n a : Nat) : Rand Nat := do
  let hi := roundDown (arena - n) a
  match ← below 3 with
  | 0 => return 0
  | 1 => return hi
  | _ => return a * (← below (hi / a + 1))

def anyReg : Rand XReg := pick regs

def anyBase : Rand XRegOrSp := do
  if ← chance 1 8 then return .SP else return .reg (← anyReg)

/-- The loop threshold: the default (256), forced unrolled, or forced loop (refused, and drawn
again, below the loop's size). -/
def threshold (n : Nat) : Rand Nat := do
  match ← below 4 with
  | 0 => return 256
  | 1 => return maxUnrolled + 1
  | _ => return ← below (n + 1)

def optPair : Rand (Option (XReg × XReg)) := do
  if ← chance 7 8 then return some (← anyReg, ← anyReg) else return none

def optReg : Rand (Option XReg) := do
  if ← chance 7 8 then return some (← anyReg) else return none

/-- A random copy of `n` bytes at alignment `a`, drawn until `Block.copy` accepts it. -/
def genCopy (n a : Nat) : (fuel : Nat) → Rand Case
  | 0 => panic! "a64-blocks-gen: no accepted copy drawn"
  | fuel + 1 => do
  let sb ← anyBase
  let db ← if ← chance 1 6 then pure sb else anyBase
  let sd ← dispOf n
  let dd0 ← dispOf n
  let (so0, dO0) ← copyOffsets n a
  let d1 ← anyReg
  let d2 ← if ← chance 1 8 then pure d1 else anyReg
  let addr ← optPair
  let count ← optReg
  let loopThreshold ← threshold n
  let misaligned ← chance 1 2
  match fixFor sb so0 a sd with
  | none => genCopy n a fuel
  | some so =>
  -- With one base, the displacements differ by the distance between the operands.
  let shared := decide (sb = db)
  let dd := if shared then sd + dO0 - so else dd0
  match (if shared then some dO0 else fixFor db dO0 a dd) with
  | none => genCopy n a fuel
  | some dO =>
  let args : CopyArgs := {
    n, align := a, src := ⟨sb, sd⟩, dst := ⟨db, dd⟩, data := (d1, d2),
    addr, count, loopThreshold, misaligned, loopLabel := ".Lloop" }
  if args.ok && placed n so dO true then
    return { op := .copy args, srcOff := so, dstOff := dO, tag := "grid" }
  else genCopy n a fuel

/-- A random set, drawn until `Block.set` accepts it and the fill register is not the base. -/
def genSet (n a : Nat) : (fuel : Nat) → Rand Case
  | 0 => panic! "a64-blocks-gen: no accepted set drawn"
  | fuel + 1 => do
  let db ← anyBase
  let dd ← dispOf n
  let off0 ← setOffset n a
  let b : UInt8 := .ofNat (← below 256)
  let fill : Fill ← match ← below 4 with
    | 0 => pure .zero
    | 1 => pure (.imm 0)
    | 2 => pure (.imm b)
    | _ => pure (.reg (← anyReg))
  let data ← anyReg
  let addr ← optReg
  let count ← optReg
  let loopThreshold ← threshold n
  let misaligned ← chance 1 2
  match fixFor db off0 a dd with
  | none => genSet n a fuel
  | some off =>
  let args : SetArgs := {
    n, align := a, dst := ⟨db, dd⟩, fill, data, addr, count,
    loopThreshold, misaligned, loopLabel := ".Lloop" }
  let fillOk := match fill with | .reg r => decide (db ≠ .reg r) | _ => true
  let byte := match fill with | .zero => 0 | .imm b' => b' | .reg _ => b
  if args.ok && fillOk && placed n 0 off false then
    return { op := .set args, dstOff := off, fill := byte, tag := "grid" }
  else genSet n a fuel

/-- The grid: every size 0 to 512 at every alignment 1 to 16. -/
def sizes : List Nat := List.range 513

def aligns : List Nat := (List.range 16).map (· + 1)

/-- The grid's cases: `draws` copies and `draws` sets at each point. -/
def genGrid (draws : Nat) : Rand (List Case) := do
  let mut cs := #[]
  for n in sizes do
    for a in aligns do
      for _ in [0:draws] do
        cs := cs.push (← genCopy n a 10000)
        cs := cs.push (← genSet n a 10000)
  return cs.toList

/-! ## The directed families -/

def x (r : XReg) (d : Int := 0) : Addr := ⟨.reg r, d⟩
def spAt (d : Int := 0) : Addr := ⟨.SP, d⟩

def copyCase (tag : String) (a : CopyArgs) (so dO : Nat) : Case :=
  { op := .copy a, srcOff := so, dstOff := dO, tag }

def setCase (tag : String) (a : SetArgs) (dO : Nat) (b : UInt8) (low := false) : Case :=
  { op := .set a, dstOff := dO, fill := b, tag, low }

/-- The displacements of `disp` and `loop-disp`: each addressing form's ends and just beyond
(the pair's `[-512, 504]`, the unscaled `[-256, 255]`, the scaled byte form's `4095`), the 12-bit
`add`/`sub` immediate's ends (`±4095`, `±4096`), the 16-bit `movz`'s, ±2^31 and 64-bit ones. -/
def boundaryDisps : List Int :=
  [0, 1, 7, 255, 256, 504, 505, 4095, 4096, 32760, 32768, 70000, -1, -256, -257, -512, -520,
   -4095, -4096, -70000, 2 ^ 31, -2 ^ 31, 2 ^ 40 + 3, -2 ^ 63]

/-- The opposite displacement (`2^63 - 1` for `-2^63`, whose negation is out of range). -/
def neg (d : Int) : Int := if d = -2 ^ 63 then 2 ^ 63 - 1 else -d

/-- Every size class at every boundary displacement, unrolled: a copy (from `x0 + d` to
`x1 - d`, the source against the arena's low or high end) and a set (at `x2 + d`). -/
def dispFamily : List Case :=
  ([1, 2, 3, 4, 7, 8, 15, 16, 31, 33, 255, 512] : List Nat).flatMap fun n =>
    boundaryDisps.zipIdx.flatMap fun (d, j) =>
      [copyCase "disp" {
          n, src := x .X0 d, dst := x .X1 (neg d), addr := some (.X11, .X12),
          loopThreshold := maxUnrolled + 1 } (if j % 2 == 0 then 0 else arena - n) 2112,
       setCase "disp" {
          n, dst := x .X2 d, fill := .imm 0x5a, addr := some .X11,
          loopThreshold := maxUnrolled + 1 } (if j % 2 == 0 then 0 else arena - n) 0x5a]

/-- The loop form at every boundary displacement: a copy of 300 bytes, a zero set of 273 and a
register set of 1000. -/
def loopDispFamily : List Case :=
  boundaryDisps.zipIdx.flatMap fun (d, j) =>
    let lo := j % 2 == 0
    [copyCase "loop-disp" {
        n := 300, src := x .X3 d, dst := x .X4 (neg d), addr := some (.X5, .X6),
        count := some .X7 } (if lo then 0 else arena - 300) (if lo then arena - 300 else 0),
     setCase "loop-disp" {
        n := 273, dst := x .X8 d, fill := .zero, addr := some .X13,
        count := some .X14 } (if lo then 0 else arena - 273) 0,
     setCase "loop-disp" {
        n := 1000, dst := x .X16 d, fill := .reg .X15, addr := some .X17,
        count := some .X18 } (if lo then arena - 1000 else 0) 0xc3]

/-- `sp` bases: the source, the destination, both (one base), and a set's destination, at
displacements keeping `sp` 16-byte aligned, every size class and both forms. -/
def spFamily : List Case :=
  ([0, 1, 7, 16, 24, 129, 300, 512, 1000] : List Nat).flatMap fun n =>
    ([0, 32, -48, 4080, 70000] : List Int).flatMap fun d =>
      let sc : CopyArgs := {
        n, src := spAt d, dst := x .X1, addr := some (.X11, .X12),
        count := some .X13 }
      [copyCase "sp" sc 0 2048,
       copyCase "sp" { sc with src := x .X0, dst := spAt d } 0 2048,
       copyCase "sp" { sc with dst := spAt (d + 2048) } 0 2048,
       setCase "sp" { n, dst := spAt d, fill := .imm 0x81, addr := some .X11, count := some .X13 }
         2048 0x81]

/-- One base register for both operands, the destination after or before the source. -/
def sameBaseFamily : List Case :=
  ([.X0, .X5, .X17, .X28] : List XReg).flatMap fun r =>
    ([1, 7, 24, 129, 300, 512] : List Nat).flatMap fun n =>
      ([0, -16, 4000] : List Int).flatMap fun d =>
        let a : CopyArgs := {
          n, src := x r d, dst := x r (d + 2048), addr := some (.X11, .X12),
          count := some .X13 }
        [copyCase "same-base" a 64 2112,
         copyCase "same-base" { a with dst := x r (d - 2048) } 2112 64]

/-- The sizes and forms of `fill-is-base`: `true` is the loop. -/
def fillIsBaseShapes : List (Nat × Bool) :=
  [(1, false), (7, false), (24, false), (24, true), (129, false), (129, true), (300, false),
   (300, true), (512, false), (512, true), (1000, true), (4095, true)]

/-- A fill register that is also the destination base: it holds the replicated fill byte and is
the address base, so the destination is that value plus the displacement, in the driver's low
arena at the fixed address `lowArena`. With fill 0 the register is 0 and the displacement the
absolute address; with fill `0xff` it is all ones (`-1`) and the displacement one more, so the
fill bytes are nonzero (a block that addressed correctly but stored the wrong value fails). -/
def fillIsBaseFamily : List Case :=
  ([.X0, .X7, .X9, .X16, .X29] : List XReg).flatMap fun r =>
    fillIsBaseShapes.zipIdx.flatMap fun ((n, loop), j) =>
      ([0, 0xff] : List UInt8).map fun b =>
        let off := if j % 2 == 0 then 0 else arena - n
        let d := lowArena + off + (if b = 0xff then 1 else 0)
        setCase "fill-is-base" {
          n, dst := x r d, fill := .reg r, data := .X10,
          addr := some .X11, count := some .X12, loopThreshold := if loop then 0 else 513 }
          off b (low := true)

/-- Equal data registers, where no pair is moved: unrolled below 16 bytes, unrolled at
alignment 4 without misaligned accesses, and the narrow loops. -/
def dataEqualFamily : List Case :=
  ([(1, 1, true, 513), (7, 1, true, 513), (15, 1, true, 513), (24, 4, false, 513),
    (100, 4, false, 513), (300, 1, false, 0), (300, 2, false, 0), (300, 4, false, 0)] :
      List (Nat × Nat × Bool × Nat)).flatMap fun (n, align, misaligned, loopThreshold) =>
    ([.X9, .X3] : List XReg).map fun d =>
      copyCase "data-equal" {
        n, align, misaligned, loopThreshold, src := x .X0, dst := x .X1,
        data := (d, d), addr := some (.X11, .X12), count := some .X13 } 64 2112

/-- Every kind of fill: immediates that are logical immediates (`orr`) and that are not
(`movz`/`movk`), with the sign bit set and clear, zero, and a register. -/
def fillFamily : List Case :=
  let fills : List (Fill × UInt8) :=
    ([0x00, 0x01, 0x0f, 0x33, 0x55, 0x5a, 0x7f, 0x80, 0x81, 0xa5, 0xaa, 0xf0, 0xfe, 0xff] :
        List UInt8).map (fun b => (.imm b, b)) ++
      [(.zero, 0), (.reg .X5, 0x96), (.reg .X5, 0)]
  ([1, 9, 37, 300] : List Nat).flatMap fun n => fills.map fun (fill, b) =>
    setCase "fill" { n, dst := x .X1, fill, addr := some .X11, count := some .X12 } 2112 b

/-- Without misaligned accesses, at alignments 1 to 16, unrolled and as a loop. -/
def alignedFamily : List Case :=
  ([1, 2, 4, 8, 16] : List Nat).flatMap fun align => ([7, 33, 300] : List Nat).flatMap fun n =>
    [copyCase "aligned" {
        n, align, misaligned := false, src := x .X0, dst := x .X1,
        addr := some (.X11, .X12), count := some .X13 } 64 2112,
     setCase "aligned" {
        n, align, misaligned := false, dst := x .X1, fill := .imm 0xa5,
        addr := some .X11, count := some .X12 } 2112 0xa5]

/-- Large loops, with and without misaligned accesses. -/
def loopBigFamily : List Case :=
  [true, false].flatMap fun misaligned =>
    (([1024, 2000] : List Nat).map fun n =>
      copyCase "loop-big" {
        n, align := 8, misaligned, src := x .X0, dst := x .X1,
        addr := some (.X11, .X12), count := some .X13 } 0 (arena - n)) ++
    (([2048, 4095, 4096] : List Nat).map fun n =>
      setCase "loop-big" {
        n, align := 8, misaligned, dst := x .X1, fill := .imm 0x3c,
        addr := some .X11, count := some .X12 } (roundDown (arena - n) 8) 0x3c)

/-- The default threshold's two sides: 255 bytes unrolled, 256 the loop. -/
def thresholdFamily : List Case :=
  ([255, 256] : List Nat).flatMap fun n =>
    [copyCase "threshold" {
        n, src := x .X0, dst := x .X1, addr := some (.X11, .X12),
        count := some .X13 } 64 2112,
     setCase "threshold" {
        n, dst := x .X1, fill := .imm 0x11, addr := some .X11,
        count := some .X12 } 2112 0x11]

/-- The scaled halfword and word forms' last offset and the first beyond it (8190 and 8192,
16380 and 16384): a copy (both operands at the displacement) and a set of one access of that
width, unrolled. In range the access is direct; beyond it the base is set up (`want`). -/
def scaledFamily : List Case :=
  ([(2, 8190, "direct"), (2, 8192, "setup"), (4, 16380, "direct"), (4, 16384, "setup")] :
      List (Nat × Int × String)).flatMap fun (n, d, want) =>
    [{ copyCase "scaled" {
          n, src := x .X0 d, dst := x .X1 d, addr := some (.X11, .X12)
          loopThreshold := maxUnrolled + 1 } 64 2112 with want },
     { setCase "scaled" {
          n, dst := x .X2 d, fill := .imm 0x5a, addr := some .X11
          loopThreshold := maxUnrolled + 1 } 2112 0x5a with want }]

/-- Scratch registers the block does not use, equal to an operand base (allowed: only the
scratch registers used are checked against the bases): the second data register of a copy that
moves no pair, as the source or the destination base; the address scratch registers of a direct
unrolled copy, as both bases; when only one copy operand is set up, the other's address scratch
register as that other operand's base (both ways); the count of an unrolled copy, as the source
base; the data register of a zero set and the address register of a direct set, as the
destination base. -/
def scratchAliasFamily : List Case :=
  [copyCase "scratch-alias" {
      n := 7, src := x .X0, dst := x .X1, data := (.X9, .X0), addr := some (.X11, .X12) } 64 2112,
   copyCase "scratch-alias" {
      n := 7, src := x .X0, dst := x .X1, data := (.X9, .X1), addr := some (.X11, .X12) } 64 2112,
   copyCase "scratch-alias" {
      n := 24, src := x .X0, dst := x .X1, addr := some (.X0, .X1) } 64 2112,
   copyCase "scratch-alias" {
      n := 24, src := x .X0, dst := x .X1 512, addr := some (.X0, .X12) } 64 2112,
   copyCase "scratch-alias" {
      n := 24, src := x .X0 512, dst := x .X1, addr := some (.X11, .X1) } 64 2112,
   copyCase "scratch-alias" {
      n := 24, src := x .X0, dst := x .X1, addr := some (.X11, .X12), count := some .X0 } 64 2112,
   setCase "scratch-alias" { n := 7, dst := x .X2, fill := .zero, data := .X2 } 2112 0,
   setCase "scratch-alias" {
      n := 24, dst := x .X2, fill := .imm 0x5a, addr := some .X2, count := some .X2 } 2112 0x5a]

def directed : List Case :=
  dispFamily ++ loopDispFamily ++ spFamily ++ sameBaseFamily ++ fillIsBaseFamily ++
    dataEqualFamily ++ fillFamily ++ alignedFamily ++ loopBigFamily ++ thresholdFamily ++
    scaledFamily ++ scratchAliasFamily

/-! ## The mutants

Each mutant is a block whose code is broken in one way, with the failure `run.sh` expects from
the driver and from `check_blocks.py` (it knows them by name, independently). -/

open Frame (movInto subImm spReg imm12)

def cp37 : CopyArgs := { n := 37, src := x .X0, dst := x .X1, loopThreshold := maxUnrolled + 1 }

def loop300 : CopyArgs :=
  { n := 300, src := x .X0, dst := x .X1, addr := some (.X11, .X12), count := some .X13,
    loopThreshold := 0, loopLabel := ".Lloop" }

def isCbnz : Directive → Bool
  | .instr ⟨_, .CBNZ _ _⟩ => true
  | _ => false

def mutCopy (name : String) (a : CopyArgs) (so dO : Nat) (f : Code → Code) : Case :=
  { copyCase "mutant" a so dO with mutant := some (name, f a.prog) }

def mutSet (name : String) (a : SetArgs) (dO : Nat) (b : UInt8) (f : Code → Code) : Case :=
  { setCase "mutant" a dO b with mutant := some (name, f a.prog) }

def mutants : List Case :=
  let st37 : SetArgs := { n := 37, dst := x .X1, fill := .imm 0x5a, loopThreshold := 513 }
  let st300 : SetArgs := {
    n := 300, dst := x .X1, fill := .zero, addr := some .X11,
    count := some .X12, loopThreshold := 0, loopLabel := ".Lloop" }
  let st256 : SetArgs := {
    n := 256, dst := x .X1, fill := .imm 0x11, addr := some .X11, count := some .X12,
    loopLabel := ".Lloop" }
  let sp512 : SetArgs := {
    n := 16, dst := x .X2 512, fill := .imm 0x5a, addr := some .X11,
    loopThreshold := maxUnrolled + 1 }
  let st32 : SetArgs := {
    n := 32, dst := x .X1, fill := .imm 0x11, addr := some .X11, count := some .X12,
    loopThreshold := 0, loopLabel := ".Lloop" }
  let z8 : SetArgs := { n := 8, dst := x .X1 8, fill := .zero, loopThreshold := maxUnrolled + 1 }
  [ mutCopy "drop-store" cp37 64 2112 (·.dropLast),
    mutCopy "extra-store" cp37 64 2112 (· ++ [store .b1 (x .X1) 37 (.reg .X9) (.reg .X9)]),
    mutCopy "widen" cp37 64 2112 (·.dropLast ++ [store .b2 (x .X1) 36 (.reg .X9) (.reg .X9)]),
    mutCopy "offset" cp37 64 2112 (·.dropLast ++ [store .b1 (x .X1) 35 (.reg .X9) (.reg .X9)]),
    mutCopy "over-read" cp37 (arena - 37) 64 (· ++ [load .b1 (x .X0) 37 .X9 .X10]),
    mutCopy "under-read" cp37 0 2112 ([load .b1 (x .X0 (-1)) 0 .X9 .X10] ++ ·),
    mutCopy "disp-sign" { n := 8, src := x .X0 (-16), dst := x .X1, loopThreshold := 513 } 64 2112
      (fun c => [load .b8 (x .X0 16) 0 .X9 .X10] ++ c.drop 1),
    mutSet "value" st37 2112 0x5a (fun c => movInto .X9 (rep8 0x5b).toNat ++ c.drop 1),
    mutCopy "clobber" cp37 64 2112 (· ++ movInto .X20 1),
    mutCopy "flags" cp37 64 2112
      (· ++ [Emit.ins (.SUBS_e (.low .XZR .W64) (Frame.xs .X0) (imm12 0))]),
    mutCopy "sp" cp37 64 2112 (· ++ [subImm spReg spReg 16]),
    mutCopy "misalign" {
        n := 8, align := 8, misaligned := false, src := x .X0, dst := x .X1,
        loopThreshold := 513 } 64 2112
      (fun _ => copyMoves (x .X0) (x .X1) .X9 .X10 [(0, .b1), (1, .b4), (5, .b2), (7, .b1)]),
    mutCopy "skip-loop" loop300 64 2112 (·.filter (!isCbnz ·)),
    mutCopy "loop-extra" loop300 (arena - 300) 64 (fun c =>
      (setup (x .X0) .X11 ++ setup (x .X1) .X12) ++ movInto .X13 19 ++
        c.drop (setup (x .X0) .X11 ++ setup (x .X1) .X12 ++ movInto .X13 18).length),
    -- A 256-byte set, which the default threshold makes a loop, unrolled, with a backward
    -- `cbnz xzr` that is never taken.
    mutSet "dead-loop" st256 2112 0x11 (fun _ =>
      [.label ".Lloop"] ++ ({ st256 with loopThreshold := maxUnrolled + 1 } : SetArgs).prog ++
        [Emit.ins (.CBNZ (.low .XZR .W64) (.label ".Lloop"))]),
    -- A 16-byte set at `x2 + 512`, the first pair offset beyond `stp`'s 504, as two direct
    -- 8-byte stores instead of the base set up and one `stp`.
    mutSet "split-pair" sp512 2112 0x5a (fun _ =>
      movInto .X9 (rep8 0x5a).toNat ++
        [store .b8 (x .X2 512) 0 (.reg .X9) (.reg .X9), store .b8 (x .X2 512) 8 (.reg .X9) (.reg .X9)]),
    -- `sp512` set up through `x20`, which the caller did not offer, declared clobbered (so the
    -- driver does not check it) instead of `x11`.
    { mutSet "wrong-scratch" sp512 2112 0x5a (fun _ =>
        movInto .X9 (rep8 0x5a).toNat ++ setup (x .X2 512) .X20 ++
          [store .b16 ⟨.reg .X20, 0⟩ 0 (.reg .X9) (.reg .X9)]) with
      declare := some [.X9, .X20] },
    -- A 32-byte loop set whose loop counts down with no store in it, the two stores after it.
    mutSet "empty-loop" st32 2112 0x11 (fun _ =>
      movInto .X9 (rep8 0x11).toNat ++ setup (x .X1) .X11 ++ movInto .X12 2 ++
        [.label ".Lloop"] ++ loopTail .X12 ".Lloop" ++
        [postStore .b16 .X11 (.reg .X9) (.reg .X9), postStore .b16 .X11 (.reg .X9) (.reg .X9)]),
    -- `str xzr, [x1, #8]`, the scaled form the specification prefers, as `stur`.
    mutSet "stur" z8 2112 0 (fun _ => [Emit.ins (.STUR (xzr' .XZR) (umem (x .X1 8) 8))]),
    mutSet "set-drop" st300 2112 0 (·.dropLast),
    mutSet "set-over" st37 (arena - 37) 0x5a (· ++ [store .b1 (x .X1) 37 (.reg .X9) (.reg .X9)]) ]

/-! ## Output -/

def withLabel (c : Case) (i : Nat) : Case :=
  let l := s!".Lloop_{i}"
  match c.op with
  | .copy a => { c with op := .copy { a with loopLabel := l } }
  | .set a => { c with op := .set { a with loopLabel := l } }

def Case.errors (c : Case) : List String :=
  match c.op with
  | .copy a => a.errors
  | .set a => a.errors

/-- The fragment the checked constructor returns: `Block.copy` or `Block.set`. The harness runs
its code (or, for a mutant, the mutated code) and checks its declared clobbers. -/
def Case.frag (c : Case) : Except String Fragment :=
  match c.op with
  | .copy a => Block.copy a
  | .set a => Block.set a

/-- The code run: the fragment's, or the mutant's. -/
def Case.code (c : Case) (f : Fragment) : Code :=
  match c.mutant with
  | some (_, code) => code
  | none => f.prog

def Case.threshold : Case → Nat
  | { op := .copy a, .. } => a.loopThreshold
  | { op := .set a, .. } => a.loopThreshold

def mask (rs : List XReg) : Nat := rs.foldl (fun m r => m ||| (1 <<< regIdx r)) 0

def cInt (i : Int) : String :=
  if i = -2 ^ 63 then "(-9223372036854775807LL - 1)" else if i < 0 then s!"({i}LL)" else s!"{i}LL"

def fillText : Fill → String
  | .zero => "zero"
  | .imm b => s!"imm:{b.toNat}"
  | .reg r => s!"reg:{regName r}"

def regsText (rs : List XReg) : String :=
  if rs.isEmpty then "-" else ",".intercalate (rs.map regName)

def bit (b : Bool) : Nat := if b then 1 else 0

/-- The case's line in the inventory (`blocks.txt`), with the clobbers `f` declares. The form is
not recorded: `check_blocks.py` derives it from `n` and `thr` (the threshold's specification:
the loop from `thr` bytes up, nothing for 0 bytes). -/
def Case.line (c : Case) (fn : String) (f : Fragment) : String :=
  let (addr, count) := match c.op with
    | .copy a => (a.addr.map (fun (s, d) => s!"{regName s},{regName d}"), a.count)
    | .set a => (a.addr.map regName, a.count)
  let common := s!"thr={c.threshold} srcoff={c.srcOff} dstoff={c.dstOff} " ++
    s!"addr={addr.getD "-"} count={(count.map regName).getD "-"} " ++
    s!"clob={regsText (c.declare.getD f.clobbers.xregs)} clsp={bit f.clobbers.sp} " ++
    s!"clnzcv={bit f.clobbers.nzcv} low={bit c.low}" ++
    (if c.want.isEmpty then "" else s!" want={c.want}")
  let mut' := match c.mutant with | some (m, _) => s!" mutant={m}" | none => ""
  match c.op with
  | .copy a =>
    s!"{fn} tag={c.tag} kind=copy n={a.n} align={a.align} mis={bit a.misaligned} " ++
      s!"src={baseName a.src.base}:{a.src.disp} dst={baseName a.dst.base}:{a.dst.disp} " ++
      s!"fill=- byte=0 data={regName a.data.1},{regName a.data.2} {common}{mut'}"
  | .set a =>
    s!"{fn} tag={c.tag} kind=set n={a.n} align={a.align} mis={bit a.misaligned} " ++
      s!"src=- dst={baseName a.dst.base}:{a.dst.disp} fill={fillText a.fill} " ++
      s!"byte={c.fill.toNat} data={regName a.data} {common}{mut'}"

/-- `{fn, kind, n, align, src reg (-1: none, 31: sp), src disp, src offset, dst reg, dst disp,
dst offset, fill reg (-1: none), fill byte, clobber mask, low, description}`, the clobber mask
from the fragment `f`. -/
def Case.row (c : Case) (fn : String) (f : Fragment) : String :=
  let (kind, align, src, srcReg, dst, fillReg) : Nat × Nat × Addr × Int × Addr × Int :=
    match c.op with
    | .copy a => (0, a.align, a.src, baseIdx a.src.base, a.dst, -1)
    | .set a => (1, a.align, ⟨.SP, 0⟩, -1, a.dst,
        match a.fill with | .reg r => (regIdx r : Int) | _ => -1)
  let mutName := match c.mutant with | some (m, _) => s!" {m}" | none => ""
  s!"  \{{fn}, {kind}, {c.n}, {align}, {srcReg}, {cInt src.disp}, {c.srcOff}, " ++
    s!"{baseIdx dst.base}, {cInt dst.disp}, {c.dstOff}, {fillReg}, {c.fill.toNat}, " ++
    s!"{mask (c.declare.getD f.clobbers.xregs)}u, {bit c.low}, \"{c.tag}{mutName} n={c.n}\"},\n"

def fnSym (name : String) : Symbol :=
  { name, type := .function, definition := some (.atLabel (.untilLabel s!".Lend_{name}")) }

/-- The function `name`: the block's code and `ret`, as a program of its own. -/
def program (code : Code) (name : String) : AArch64Asm.Program :=
  let body := [Item.align 2 .explicit, Item.kraken (A := aarch64) (.label name)] ++
    code.map (Item.kraken (A := aarch64)) ++
    [Item.kraken (A := aarch64) Frame.retInstr,
     Item.kraken (A := aarch64) (.label s!".Lend_{name}")]
  { sections := [{ name := .text, items := body }], symbols := [fnSym name] }

/-- Write `blocks.s`, `blocks_cases.h` and `blocks.txt` for `cases` (functions `pfx0`, ...), each
from the fragment its checked constructor returns (a refusal fails the generator). `blocks.s`
ends with `blocks_sizes`, each function's size, for the driver's report of where a fault is. -/
def write (dir pfx : String) (cases : List Case) : IO UInt32 := do
  IO.FS.createDirAll dir
  let mut src := ""
  let mut hdr := "/* Generated by a64-blocks-gen. */\n"
  let mut inv := ""
  let mut rows := ""
  for (c, i) in cases.zipIdx do
    let fn := s!"{pfx}{i}"
    let f ← match c.frag with
      | .ok f => pure f
      | .error e => IO.eprintln s!"a64-blocks-gen: {fn} ({c.tag}): refused: {e}"; return 1
    match AArch64Asm.emit { codeModel := .pie } (program (c.code f) fn) with
    | .ok s => src := src ++ s
    | .error es =>
      for e in es.toList.take 5 do IO.eprintln s!"a64-blocks-gen: {fn} ({c.tag}): check: {e}"
      return 1
    hdr := hdr ++ s!"extern void {fn}(void);\n"
    inv := inv ++ c.line fn f ++ "\n"
    rows := rows ++ c.row fn f
  hdr := hdr ++ s!"#define BLOCKS_NCASES {cases.length}\n"
  hdr := hdr ++ "static const struct blocks_case blocks_cases[] = {\n" ++ rows ++ "};\n"
  src := src ++ "\t.section .rodata\n\t.globl blocks_sizes\n\t.hidden blocks_sizes\n" ++
    "\t.p2align 3\nblocks_sizes:\n" ++
    String.join ((List.range cases.length).map fun i =>
      s!"\t.quad .Lend_{pfx}{i}-{pfx}{i}\n") ++
    "\t.section .note.GNU-stack,\"\",@progbits\n"
  IO.FS.writeFile (dir ++ "/blocks.s") src
  IO.FS.writeFile (dir ++ "/blocks_cases.h") hdr
  IO.FS.writeFile (dir ++ "/blocks.txt") inv
  return 0

def main (args : List String) : IO UInt32 := do
  let [mode, seedS, out] := args
    | IO.eprintln "usage: a64-blocks-gen quick|long SEED OUTDIR"; return 2
  let draws ← match mode with
    | "long" => pure 4
    | "quick" => pure 1
    | _ => IO.eprintln "a64-blocks-gen: MODE is quick or long"; return 2
  let some seed := seedS.toNat? | IO.eprintln "a64-blocks-gen: bad seed"; return 2
  -- Every directed case and every mutant's arguments must be accepted.
  for c in directed ++ mutants do
    let errs := (withLabel c 0).errors
    unless errs.isEmpty do
      IO.eprintln s!"a64-blocks-gen: a {c.tag} case (n = {c.n}) is refused: {errs}"; return 1
  let grid := Id.run ((genGrid draws).run' (UInt64.ofNat (2 * seed + 1)))
  let cases := (grid ++ directed).zipIdx.map fun (c, i) => withLabel c i
  let st ← write out "blk" cases
  if st != 0 then return st
  -- The mutants' labels are their own (`.Lloop_m{i}`), in their own file.
  let muts := mutants.zipIdx.map fun (c, i) =>
    let l := s!".Lloop_m{i}"
    let relabel : Directive → Directive
      | .label ".Lloop" => .label l
      | .instr ⟨w, .CBNZ r (.label ".Lloop")⟩ => .instr ⟨w, .CBNZ r (.label l)⟩
      | d => d
    { c with mutant := c.mutant.map fun (m, code) => (m, code.map relabel) }
  write (out ++ "/mut") "mut" muts

end A64BlockGen

def main (args : List String) : IO UInt32 := A64BlockGen.main args
