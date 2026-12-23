/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Block.Code
import AArch64Asm.Interface
import AArch64Asm.Frame.Function
import A64AgreeParts

/-!
# Unit tests of the AArch64 block copy and block set code

`#guard`s, run at build time (`lake build A64BlockTests`, and so by `lake test`), on
`AArch64Asm.Block.Code` (milestone 19, step 19.4):

* the move list tiles `[0, n)` for every `n < 600` and alignment 1–16, with and without
  misaligned accesses; every move is at a multiple of its natural alignment, and without
  misaligned accesses that alignment divides `align`; every move fits from offset 0 up to
  `maxUnrolled` (the theorems `moves_tiles`, `moves_dvd`, `moves_aligned` and `fits_rel` prove
  these; the tests pin the evaluated lists down);
* the text at each size class's boundaries: pairs at the ends of their offset range, the scaled
  single form at its end, `ldur`/`stur`, a base set up by `add`, `sub` and `movz`/`movk`, the
  loop threshold, and each fill;
* every refusal of `CopyArgs.errors` and `SetArgs.errors`, and every allowed aliasing: equal
  bases, a fill register equal to the destination base, `sp` bases, equal data registers when no
  pair is moved;
* the fragments, in a function from `Frame.function`, pass `AArch64Asm.check` under every code
  model (so the encoder accepts every instruction);
* runs in Kraken's executable semantics (`Program.fakeLayout`): every size 0–80 and a set of
  larger ones, displacements of every class, both forms, every fill, `sp` and aliased bases,
  against the expected bytes, with guard bytes around the destination, the source unchanged, and
  every register outside the clobbers, `sp` and NZCV unchanged. The full harness against
  `memcpy`/`memset` is step 19.6's.
-/

open Kraken.AArch64 VerifiedAsm AArch64Asm AArch64Asm.Block

namespace A64BlockTests

/-! ## The move list -/

/-- `Tiles`, evaluated. -/
def tiles : Nat → List (Nat × Size) → Nat → Bool
  | o, [], e => o == e
  | o, (p, s) :: ms, e => p == o && tiles (o + s.bytes) ms e

def movesOk (n align : Nat) (mis : Bool) : Bool :=
  let ms := moves n align mis
  tiles 0 ms n &&
    ms.all (fun (o, s) => o % s.align == 0 && (mis || align % s.align == 0)) &&
    (decide (maxUnrolled < n) || ms.all fun (o, s) => fits s o)

#guard (List.range 600).all fun n => (List.range 16).all fun a =>
  movesOk n (a + 1) true && movesOk n (a + 1) false

-- The greedy tiling: pairs, then 8, 4, 2, 1.
#guard moves 31 == [(0, .b16), (16, .b8), (24, .b4), (28, .b2), (30, .b1)]
-- Without misaligned accesses, at alignment 4: words only; at 2: halfwords; pairs from 8.
#guard moves 12 4 false == [(0, .b4), (4, .b4), (8, .b4)]
#guard moves 5 2 false == [(0, .b2), (2, .b2), (4, .b1)]
#guard moves 24 8 false == [(0, .b16), (16, .b8)]
-- A non-power-of-two alignment: 12 allows 4-byte accesses.
#guard moves 8 12 false == [(0, .b4), (4, .b4)]
#guard moves 0 == []

/-! ## The text -/

def lines (f : Except String Fragment) : List String := match f with
  | .ok f => f.prog.map Print.directive
  | .error e => ["refused: " ++ e]

def ax (r : XReg) (d : Int := 0) : Addr := ⟨.reg r, d⟩
def asp (d : Int := 0) : Addr := ⟨.SP, d⟩

def cp (n : Nat) (src dst : Addr) : CopyArgs := { n, src, dst, addr := some (.X11, .X12) }

#guard lines (copy { n := 0, src := ax .X0, dst := ax .X1 }) == []
#guard lines (set { n := 0, dst := ax .X1, fill := .imm 7 }) == []

#guard lines (copy { n := 31, src := ax .X0, dst := ax .X1 }) ==
  ["ldp x9, x10, [x0]", "stp x9, x10, [x1]", "ldr x9, [x0, #16]", "str x9, [x1, #16]",
   "ldr w9, [x0, #24]", "str w9, [x1, #24]", "ldrh w9, [x0, #28]", "strh w9, [x1, #28]",
   "ldrb w9, [x0, #30]", "strb w9, [x1, #30]"]

-- Pairs at the ends of their range, and one past.
#guard lines (copy (cp 16 (ax .X0 504) (ax .X1 (-512)))) ==
  ["ldp x9, x10, [x0, #504]", "stp x9, x10, [x1, #-512]"]
#guard lines (copy (cp 16 (ax .X0 512) (ax .X1 (-520)))) ==
  ["add x11, x0, #512", "sub x12, x1, #520", "ldp x9, x10, [x11]", "stp x9, x10, [x12]"]
-- A pair at an offset that is not a multiple of 8.
#guard lines (copy (cp 16 (ax .X0 4) (ax .X1))) ==
  ["add x11, x0, #4", "ldp x9, x10, [x11]", "stp x9, x10, [x1]"]
-- Single accesses: the scaled form to its end, then `ldur`/`stur`, then a set-up base.
#guard lines (copy (cp 8 (ax .X0 32760) (ax .X1 (-256)))) ==
  ["ldr x9, [x0, #32760]", "stur x9, [x1, #-256]"]
#guard lines (copy (cp 8 (ax .X0 32768) (ax .X1 (-257)))) ==
  ["movz x11, #32768, lsl #0", "add x11, x0, x11, uxtx #0", "sub x12, x1, #257",
   "ldr x9, [x11]", "str x9, [x12]"]
#guard lines (copy (cp 4 (ax .X0 3) (ax .X1 16380))) ==
  ["ldur w9, [x0, #3]", "str w9, [x1, #16380]"]
#guard lines (copy (cp 1 (ax .X0 4095) (ax .X1 4096))) ==
  ["movz x12, #4096, lsl #0", "add x12, x1, x12, uxtx #0", "ldrb w9, [x0, #4095]",
   "strb w9, [x12]"]
#guard lines (copy (cp 2 (ax .X0 255) (ax .X1 (-4096)))) ==
  ["movz x12, #61440, lsl #0", "movk x12, #65535, lsl #16", "movk x12, #65535, lsl #32",
   "movk x12, #65535, lsl #48", "add x12, x1, x12, uxtx #0", "ldurh w9, [x0, #255]",
   "strh w9, [x12]"]
-- A block whose last move only is out of reach sets up the whole operand.
#guard lines (copy (cp 24 (ax .X0 (-512)) (ax .X1))) ==
  ["sub x11, x0, #512", "ldp x9, x10, [x11]", "stp x9, x10, [x1]", "ldr x9, [x11, #16]",
   "str x9, [x1, #16]"]
#guard lines (copy (cp 24 (ax .X0 496) (ax .X1))) ==
  ["ldp x9, x10, [x0, #496]", "stp x9, x10, [x1]", "ldr x9, [x0, #512]", "str x9, [x1, #16]"]
-- `sp` bases.
#guard lines (copy (cp 12 (asp 8) (asp 64))) ==
  ["ldr x9, [sp, #8]", "str x9, [sp, #64]", "ldr w9, [sp, #16]", "str w9, [sp, #72]"]
#guard lines (copy (cp 16 (asp 1) (ax .X0))) ==
  ["add x11, sp, #1", "ldp x9, x10, [x11]", "stp x9, x10, [x0]"]

-- The loop threshold: 255 unrolled, 256 the loop.
def lp (n : Nat) : CopyArgs :=
  { n, src := ax .X0, dst := ax .X1, addr := some (.X11, .X12), count := some .X13,
    loopLabel := ".Lcp" }

#guard (lines (copy (lp 255))).length == 2 * (moves 255).length
#guard !(lines (copy (lp 255))).contains ".Lcp:"
#guard lines (copy (lp 256)) ==
  ["add x11, x0, #0", "add x12, x1, #0", "movz x13, #16, lsl #0", ".Lcp:",
   "ldp x9, x10, [x11], #16", "stp x9, x10, [x12], #16", "sub x13, x13, #1", "cbnz x13, .Lcp"]
#guard lines (copy { lp 300 with src := asp (-8), dst := ax .X1 70000 }) ==
  ["sub x11, sp, #8", "movz x12, #4464, lsl #0", "movk x12, #1, lsl #16",
   "add x12, x1, x12, uxtx #0", "movz x13, #18, lsl #0", ".Lcp:",
   "ldp x9, x10, [x11], #16", "stp x9, x10, [x12], #16", "sub x13, x13, #1", "cbnz x13, .Lcp",
   "ldr x9, [x11]", "str x9, [x12]", "ldr w9, [x11, #8]", "str w9, [x12, #8]"]
-- The largest size: two halfwords of count.
#guard (lines (copy (lp (2 ^ 31 - 1)))).take 4 ==
  ["add x11, x0, #0", "add x12, x1, #0", "movz x13, #65535, lsl #0", "movk x13, #2047, lsl #16"]
-- A lowered threshold, and a raised one up to `maxUnrolled`.
#guard (lines (copy { lp 16 with loopThreshold := 16 })).contains "cbnz x13, .Lcp"
#guard !(lines (copy { lp 512 with loopThreshold := 513 })).contains "cbnz x13, .Lcp"

-- The narrow loop: no misaligned accesses at alignment 4 moves words, then a halfword and a byte.
#guard lines (copy { lp 263 with misaligned := false, align := 4 }) ==
  ["add x11, x0, #0", "add x12, x1, #0", "movz x13, #65, lsl #0", ".Lcp:",
   "ldr w9, [x11], #4", "str w9, [x12], #4", "sub x13, x13, #1", "cbnz x13, .Lcp",
   "ldrh w9, [x11]", "strh w9, [x12]", "ldrb w9, [x11, #2]", "strb w9, [x12, #2]"]
-- At alignment 8 without misaligned accesses, the loop still moves pairs.
#guard (lines (copy { lp 300 with misaligned := false, align := 8 })).contains
  "ldp x9, x10, [x11], #16"

-- The fills.
def st (n : Nat) (fill : Fill) : SetArgs :=
  { n, dst := ax .X1, fill, addr := some .X11, count := some .X13, loopLabel := ".Lst" }

#guard lines (set (st 21 .zero)) == ["stp xzr, xzr, [x1]", "str wzr, [x1, #16]", "strb wzr, [x1, #20]"]
#guard lines (set (st 3 (.imm 0))) == ["strh wzr, [x1]", "strb wzr, [x1, #2]"]
#guard lines (set (st 8 (.imm 1))) == ["orr x9, xzr, #72340172838076673", "str x9, [x1]"]
-- A logical immediate with the top bit set prints as a negative decimal (in `samples` too).
#guard lines (set (st 8 (.imm 0x81))) == ["orr x9, xzr, #-9114861777597660799", "str x9, [x1]"]
#guard lines (set (st 8 (.imm 0xab))) ==
  ["movz x9, #43947, lsl #0", "movk x9, #43947, lsl #16", "movk x9, #43947, lsl #32",
   "movk x9, #43947, lsl #48", "str x9, [x1]"]
#guard (lines (set (st 4 (.imm 0xff)))).length == 5
#guard lines (set (st 4 (.reg .X5))) == ["str w5, [x1]"]
#guard lines (set (st 256 (.reg .X5))) ==
  ["add x11, x1, #0", "movz x13, #16, lsl #0", ".Lst:", "stp x5, x5, [x11], #16",
   "sub x13, x13, #1", "cbnz x13, .Lst"]
#guard lines (set { st 259 .zero with dst := asp 16 }) ==
  ["add x11, sp, #16", "movz x13, #16, lsl #0", ".Lst:", "stp xzr, xzr, [x11], #16",
   "sub x13, x13, #1", "cbnz x13, .Lst", "strh wzr, [x11]", "strb wzr, [x11, #2]"]

-- The narrow set loop at alignment 1: bytes.
#guard lines (set { st 300 .zero with misaligned := false, align := 1 }) ==
  ["add x11, x1, #0", "movz x13, #300, lsl #0", ".Lst:", "strb wzr, [x11], #1",
   "sub x13, x13, #1", "cbnz x13, .Lst"]

/-! ## The clobbers -/

/-- The clobbered registers of an accepted request (`none` for a refused one, so a guard expecting
`some []` fails on a refusal). -/
def clob (f : Except String Fragment) : Option (List XReg) := match f with
  | .ok f => some f.clobbers.xregs
  | .error _ => none

def noFlagsNoSp (f : Except String Fragment) : Bool := match f with
  | .ok f => !f.clobbers.sp && !f.clobbers.nzcv
  | .error _ => false

#guard clob (copy (cp 8 (ax .X0) (ax .X1))) == some [.X9]
#guard clob (copy (cp 16 (ax .X0) (ax .X1))) == some [.X9, .X10]
#guard clob (copy (cp 16 (ax .X0 4) (ax .X1))) == some [.X9, .X10, .X11]
#guard clob (copy (cp 8 (ax .X0) (ax .X1 (-300)))) == some [.X9, .X12]
#guard clob (copy (lp 300)) == some [.X9, .X10, .X11, .X12, .X13]
#guard clob (copy (cp 0 (ax .X0) (ax .X1))) == some []
#guard clob (set (st 21 .zero)) == some []
#guard clob (set (st 21 (.reg .X5))) == some []
#guard clob (set (st 21 (.imm 3))) == some [.X9]
#guard clob (set (st 300 (.imm 3))) == some [.X9, .X11, .X13]
#guard clob (set (st 300 .zero)) == some [.X11, .X13]
-- The narrow loop (no misaligned accesses, alignment 4) has no pair, so no second data register.
#guard clob (copy { lp 300 with misaligned := false, align := 4 }) == some [.X9, .X11, .X12, .X13]
#guard clob (set { st 300 (.imm 3) with misaligned := false, align := 2 }) ==
  some [.X9, .X11, .X13]
-- An absent `addr` the form needs is not listed (the request is refused).
#guard clob (copy { lp 300 with addr := none }) == none
#guard [copy (lp 300), copy (cp 31 (asp 3) (ax .X1 70000)), copy (cp 5 (ax .X0) (ax .X1))].all
  noFlagsNoSp
#guard [set (st 300 (.imm 3)), set (st 7 .zero), set { st 40 (.reg .X5) with dst := asp 1 }].all
  noFlagsNoSp

/-! ## Refusals -/

def refused (f : Except String Fragment) (msg : String) : Bool := match f with
  | .ok _ => false
  | .error e => (e.splitOn msg).length > 1

def accepted (f : Except String Fragment) : Bool := f matches .ok _

#guard refused (copy { cp 8 (ax .X0) (ax .X1) with align := 0 }) "alignment 0"
#guard refused (copy { lp (2 ^ 31) with loopThreshold := 16 }) "2 GiB"
#guard accepted (copy (lp (2 ^ 31 - 1)))
#guard refused (copy (cp 8 (ax .X0 (2 ^ 63)) (ax .X1))) "source displacement"
#guard refused (copy (cp 8 (ax .X0) (ax .X1 (-2 ^ 63 - 1)))) "destination displacement"
#guard accepted (copy (cp 8 (ax .X0 (2 ^ 63 - 1)) (ax .X1 (-2 ^ 63))))
-- The loop's needs.
#guard refused (copy { lp 300 with addr := none }) "addr"
#guard refused (copy { lp 300 with count := none }) "count"
#guard refused (copy { lp 300 with loopLabel := "" }) "loopLabel"
#guard refused (copy { lp 300 with loopLabel := "loop" }) "loopLabel"
-- A `.L` label that is not a plain name (the checker refuses quoted names in instructions).
#guard refused (copy { lp 300 with loopLabel := ".Ltwo words" }) "loopLabel"
#guard refused (set { st 300 .zero with loopLabel := ".L\"q" }) "loopLabel"
#guard accepted (copy { lp 300 with loopLabel := ".Lcp$1.x_2" })
#guard refused (copy { lp 15 with loopThreshold := 8 }) "fewer than 16 bytes"
-- `n = 0` needs nothing, even with a zero threshold.
#guard lines (copy { n := 0, src := ax .X0, dst := ax .X1, loopThreshold := 0 }) == []
#guard lines (set { n := 0, dst := ax .X1, fill := .imm 9, loopThreshold := 0 }) == []
-- Without misaligned accesses, every alignment has a loop.
#guard [1, 2, 3, 4, 6, 8, 12, 16].all fun al =>
  accepted (copy { lp 2049 with misaligned := false, align := al }) &&
  accepted (set { st 2049 (.imm 7) with misaligned := false, align := al })
-- A missing register gives only its own reason, not a clash of the placeholders.
#guard match copy { lp 300 with addr := none, count := none } with
  | .error e => (e.splitOn "used twice").length == 1 | .ok _ => false
-- The unrolled form's limit, refused without building the move list (a 2^30-move list would
-- exhaust the stack).
#guard refused (copy { lp 513 with loopThreshold := 514 }) "maxUnrolled"
#guard refused (copy { lp (2 ^ 30) with loopThreshold := 2 ^ 31 }) "maxUnrolled"
#guard refused (set { st (2 ^ 30) (.reg .X5) with loopThreshold := 2 ^ 31 }) "maxUnrolled"
-- A displacement no form reaches, without `addr`.
#guard refused (copy { n := 16, src := ax .X0 4, dst := ax .X1 }) "addr"
#guard refused (set { n := 1, dst := ax .X1 (-300), fill := .zero }) "addr"
-- Scratch registers: used twice, or a base.
#guard refused (copy { cp 16 (ax .X0) (ax .X1) with data := (.X9, .X9) }) "used twice"
#guard refused (copy (cp 8 (ax .X9) (ax .X1))) "source base"
#guard refused (copy (cp 8 (ax .X0) (ax .X9))) "destination base"
#guard refused (copy { cp 16 (ax .X0) (ax .X1) with data := (.X9, .X1) }) "destination base"
#guard refused (copy { cp 8 (ax .X0 32768) (ax .X1) with addr := some (.X9, .X12) }) "used twice"
#guard refused (copy (cp 8 (ax .X0 32768) (ax .X11))) "destination base"
#guard refused (copy { lp 300 with count := some .X11 }) "used twice"
#guard refused (copy { lp 300 with count := some .X0 }) "source base"
#guard refused (set { st 300 (.imm 3) with data := .X11 }) "used twice"
#guard refused (set { st 300 (.imm 3) with dst := ax .X9 }) "destination base"
#guard refused (set { st 300 (.imm 3) with dst := ax .X13 }) "destination base"
-- A fill register among the scratch.
#guard refused (set (st 300 (.reg .X11))) "fill register"
#guard refused (set (st 300 (.reg .X13))) "fill register"
#guard refused (set { st 8 (.reg .X12) with dst := ax .X1 (-300), addr := some .X12 })
  "fill register"
-- A missing register is not reported as a clash with the fill (the placeholder for an absent
-- `addr` is `data`).
#guard match set { st 300 (.reg .X9) with addr := none } with
  | .error e => (e.splitOn "fill register").length == 1 && (e.splitOn "addr").length > 1
  | .ok _ => false

-- Allowed aliasing.
-- Equal bases (and equal displacements: a copy onto itself, which the contract excludes by
-- separation, but the code serves).
#guard accepted (copy (cp 40 (ax .X0) (ax .X0 64)))
#guard accepted (copy { lp 300 with src := ax .X0, dst := ax .X0 4096 })
-- Equal data registers when no pair is moved.
#guard accepted (copy { cp 15 (ax .X0) (ax .X1) with data := (.X9, .X9) })
#guard refused (copy { cp 16 (ax .X0) (ax .X1) with data := (.X9, .X9) }) "used twice"
-- Unused scratch registers may alias anything.
#guard accepted (copy { cp 8 (ax .X0) (ax .X1) with data := (.X9, .X0), addr := some (.X0, .X1) })
#guard accepted (set { st 8 (.reg .X9) with data := .X9 })
-- The fill register is the destination base.
#guard accepted (set (st 40 (.reg .X1)))
#guard accepted (set (st 300 (.reg .X1)))
-- `sp` bases.
#guard accepted (copy (cp 40 (asp 8) (asp 64)))
#guard accepted (copy { lp 300 with src := asp, dst := asp 512 })
#guard accepted (set { st 300 .zero with dst := asp })

/-! ## `AArch64Asm.check` under every code model -/

def fSym : Symbol :=
  { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lf_end")) }

def cms : List CodeModel := [.nonPic, .pie, .pic]

/-- The fragments in one leaf function `f`, from `Frame.function`. -/
def program (fs : List (Except String Fragment)) : Except String AArch64Asm.Program := do
  let fs ← fs.mapM id
  let items ← Frame.function { leaf := true } "f" (fs.map .code)
  return { sections := [{ name := .text, items := items ++ [Item.label ".Lf_end"] }],
           symbols := [fSym] }

/-- The program passes `check` under every code model. -/
def checks (p : Except String AArch64Asm.Program) : Bool :=
  match p with
  | .error _ => false
  | .ok p => cms.all fun cm => (AArch64Asm.check { codeModel := cm } p) matches .ok _

/-- A sample of every form and displacement class. -/
def samples : List (Except String Fragment) :=
  let disps : List Int := [0, 1, 7, 255, 256, 504, 505, 4095, 4096, 32760, 32768, 70000, -1,
    -256, -257, -512, -4095, -4096, -70000]
  let sizes : List Nat := [1, 2, 3, 4, 7, 8, 15, 16, 31, 33, 255, 512]
  let label (k : Nat) := s!".Lb{k}"
  (sizes.zipIdx.flatMap fun (n, i) => disps.zipIdx.flatMap fun (d, j) =>
    let k := i * 100 + j
    [copy { cp n (ax .X0 d) (asp d) with loopThreshold := 513 },
     set { st n (.imm 0x5a) with dst := ax .X1 d, loopThreshold := 513, loopLabel := label k }]) ++
  (disps.zipIdx.flatMap fun (d, j) =>
    [copy { lp 300 with src := ax .X0 d, dst := asp (-d), loopLabel := label (5000 + j) },
     set { st 273 .zero with dst := ax .X1 d, loopLabel := label (6000 + j) },
     set { st 4095 (.reg .X5) with dst := asp d, loopLabel := label (7000 + j) }]) ++
  -- A logical-immediate fill (`orr`, printed as a negative decimal), and the narrow loops.
  (disps.zipIdx.flatMap fun (d, j) =>
    [set { st 37 (.imm 0x81) with dst := ax .X1 d },
     set { st 300 (.imm 0x81) with dst := asp d, loopLabel := label (8000 + j) }]) ++
  ([1, 2, 4].zipIdx.flatMap fun (al, j) =>
    [copy { lp 263 with misaligned := false, align := al, loopLabel := label (9000 + j) },
     set { st 263 (.imm 0x81) with
       misaligned := false, align := al, loopLabel := label (9100 + j) }])

/-- The samples' program (printed by `lake exe a64-printed` as `blocks`, which
`tests/aarch64/printed.sh` assembles with GNU `as`). -/
def blocksProgram : AArch64Asm.Program := match program samples with
  | .ok p => p
  | .error _ => { sections := [], symbols := [] }

#guard checks (program samples)

/-! ## Runs in Kraken's executable semantics -/

/- The runs execute no pointer-authentication instruction, and their code refers to no symbol. -/
attribute [local instance] PACFunction.unimplemented SymbolResolver.empty

/-- Run `p` from `s` to its end. -/
def run (p : Code) (s : MachineData) (fuel : Nat := 200000) : Except String MachineData := do
  let e := Program.fakeLayout p
  let stop := e.addrOf p.length
  let mut st : MachineState := { data := s, pc := e.startAddr }
  for _ in [0:fuel] do
    if st.pc == stop then return st.data
    st ← (e.step st .done).run (hash st.data.regs)
  throw "out of fuel"

/-- A byte span `[lo, hi)` a load or store of a step asked access to. -/
abbrev Span := Nat × Nat

/-- `Effects.run`, also collecting the spans of every `require_read_access` and
`require_write_access` on the way (as `A64BlockInvariantsTests.runEffects` does for writes). -/
def runEffects (h : UInt64) : Effects → Except String (MachineState × List Span × List Span)
  | .require_read_access p ok => do
    let (s, rs, ws) ← runEffects h (ok ())
    return (s, (p.lower.val, p.upper.val) :: rs, ws)
  | .require_write_access p ok => do
    let (s, rs, ws) ← runEffects h (ok ())
    return (s, rs, (p.lower.val, p.upper.val) :: ws)
  | .require_exec_access _ ok => runEffects h (ok ())
  | @Kraken.Effects.undefined _ _ t cont => runEffects h (cont (t.from_hash h))
  | e => (e.run h).map (·, [], [])

/-- Run `p` from `s` to its end, with every span read and written. -/
def runSpans (p : Code) (s : MachineData) (fuel : Nat := 200000) :
    Except String (MachineData × List Span × List Span) := do
  let e := Program.fakeLayout p
  let stop := e.addrOf p.length
  let mut st : MachineState := { data := s, pc := e.startAddr }
  let mut rs : List Span := []
  let mut ws : List Span := []
  for _ in [0:fuel] do
    if st.pc == stop then return (st.data, rs, ws)
    let (st', r, w) ← runEffects (hash st.data.regs) (e.step st .done)
    st := st'
    rs := r ++ rs
    ws := w ++ ws
  throw "out of fuel"

/-- Every span lies in `[A, A + n)`. -/
def within (A : UInt64) (n : Nat) (sp : List Span) : Bool :=
  sp.all fun (lo, hi) => A.toNat ≤ lo && hi ≤ A.toNat + n

def srcAt : UInt64 := 0x100000
def dstAt : UInt64 := 0x200000
def spAt : UInt64 := 0x300000
def guard : Nat := 48

/-- A byte of the initial pattern at `a` (distinct regions get distinct bytes). -/
def pat (a : UInt64) : UInt8 := ((a * 0x9E3779B97F4A7C15) >>> 40).toUInt8

def fillMem (m : DataMem) (lo : UInt64) (n : Nat) : DataMem := Id.run do
  let mut m := m
  for i in [0:n] do
    let a := lo + i.toUInt64
    m := m.insert a.toBitVec (pat a)
  return m

def bytes (m : DataMem) (lo : UInt64) (n : Nat) : Option (List UInt8) :=
  Mem.loadBytes m lo.toBitVec n

def xregs : List XReg := [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12,
  .X13, .X14, .X15, .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28,
  .X29, .X30]

/-- The initial state: every register a distinct junk value, then `x0` at the source, `x1` at
the destination, `sp` at its area, `x5` the fill pattern `rep8 0xc3`; NZCV `1010`; memory filled
with the pattern on `[a − guard, a + n + guard)` for each `a` of `at` (and nowhere else, so an
access outside faults). -/
def init (at_ : List UInt64) (n : Nat) : MachineData :=
  let regs : Reg64s := xregs.zipIdx.foldl (init := { SP := spAt })
    fun r (x, i) => r.setXReg x (BitVec.ofNat 64 (0xdead0000 + i))
  let regs := (regs.setXReg .X0 srcAt.toBitVec).setXReg .X1 dstAt.toBitVec
  let regs := regs.setXReg .X5 (rep8 0xc3)
  let m := at_.foldl (init := ∅) fun m a => fillMem m (a - guard.toUInt64) (n + 2 * guard)
  { regs, status := ⟨true, false, true, false⟩, dmem := m }

/-- Everything outside the registers `cl` is unchanged (`Clobbers.Agree { xregs := cl }`,
`A64AgreeParts.agrees`). -/
def keeps (cl : List XReg) (s s' : MachineData) : Bool :=
  A64AgreeParts.agrees { xregs := cl } s s'

/-- Every byte of the filled windows (`init at_ n`) outside `[D, D + n)` is unchanged. -/
def outsideSame (at_ : List UInt64) (n : Nat) (D : UInt64) (s s' : MachineData) : Bool :=
  at_.all fun a => (List.range (n + 2 * guard)).all fun i =>
    let x := a - guard.toUInt64 + i.toUInt64
    (x - D).toNat < n || bytes s'.dmem x 1 == bytes s.dmem x 1

/-- The run of a copy (followed by `extra`, for the negative checks): `[D, D + n)` holds the
source's bytes, every other mapped byte (the source and the guards around both operands) is
unchanged, every load reads inside `[S, S + n)` and every store writes inside `[D, D + n)` (so
an overread into the source's guard, which a source ending at an unmapped page would fault on,
is caught), and everything outside the clobbers is unchanged. `S` and `D` are the operands' addresses in
the initial state. -/
def copyRuns (a : CopyArgs) (S D : UInt64) (extra : Code := []) : Bool :=
  match copy a with
  | .error _ => false
  | .ok f =>
    let s := init [S, D] a.n
    match runSpans (f.prog ++ extra) s with
    | .error _ => false
    | .ok (s', rs, ws) =>
      bytes s'.dmem D a.n == bytes s.dmem S a.n && outsideSame [S, D] a.n D s s' &&
      within S a.n rs && within D a.n ws && keeps f.clobbers.xregs s s'

/-- The run of a set with fill byte `b`: no load at all, and every store inside `[D, D + n)`. -/
def setRuns (a : SetArgs) (D : UInt64) (b : UInt8) (extra : Code := []) : Bool :=
  match set a with
  | .error _ => false
  | .ok f =>
    let s := init [D] a.n
    match runSpans (f.prog ++ extra) s with
    | .error _ => false
    | .ok (s', rs, ws) =>
      bytes s'.dmem D a.n == some (List.replicate a.n b) && outsideSame [D] a.n D s s' &&
      rs.isEmpty && within D a.n ws && keeps f.clobbers.xregs s s'

-- Every size 0–80, unrolled, at displacements of every class, and through `sp`.
#guard (List.range 81).all fun n =>
  copyRuns (cp n (ax .X0) (ax .X1)) srcAt dstAt &&
  copyRuns (cp n (ax .X0 (-3)) (asp 4096)) (srcAt - 3) (spAt + 4096) &&
  copyRuns { cp n (ax .X0 5) (ax .X1 (-70001)) with misaligned := false } (srcAt + 5)
    (dstAt - 70001) &&
  setRuns (st n .zero) dstAt 0 &&
  setRuns { st n (.imm 0xab) with dst := asp 504 } (spAt + 504) 0xab &&
  setRuns { st n (.reg .X5) with dst := ax .X1 (-257) } (dstAt - 257) 0xc3

/-- The displacement from `base` down to the nearest multiple of `al` (so the operand
`[base, #alignDisp base al]` is `al`-aligned, as `align := al` requires). -/
def alignDisp (base : UInt64) (al : Nat) : Int := -((base.toNat % al : Nat) : Int)

/-- `base + d` as an address. -/
def addD (base : UInt64) (d : Int) : UInt64 := UInt64.ofBitVec (base.toBitVec + BitVec.ofInt 64 d)

-- The fixtures meet each declared alignment.
#guard (List.range 16).all fun a => [srcAt, dstAt, spAt].all fun b =>
  (addD b (alignDisp b (a + 1))).toNat % (a + 1) == 0

-- Without misaligned accesses, every alignment up to 16, at addresses that meet it.
#guard (List.range 16).all fun a => [0, 1, 9, 17, 40].all fun n =>
  let al := a + 1
  let ds := alignDisp srcAt al
  let dd := alignDisp dstAt al
  copyRuns { cp n (ax .X0 ds) (ax .X1 dd) with align := al, misaligned := false }
    (addD srcAt ds) (addD dstAt dd) &&
  setRuns { st n (.imm 1) with align := al, misaligned := false, dst := ax .X1 dd }
    (addD dstAt dd) 1

-- The loop, around its threshold and with tails of every length (256–271).
#guard ([16, 17, 31, 32, 47, 255, 300, 527] ++ (List.range 16).map (256 + ·)).all fun n =>
  copyRuns { lp n with loopThreshold := 16 } srcAt dstAt &&
  copyRuns { lp n with loopThreshold := 16, src := asp (-8), dst := ax .X1 70000 } (spAt - 8)
    (dstAt + 70000) &&
  setRuns { st n (.imm 0x7f) with loopThreshold := 16 } dstAt 0x7f &&
  setRuns { st n (.reg .X5) with loopThreshold := 16, dst := asp (-4096) } (spAt - 4096) 0xc3

-- The narrow loops, without misaligned accesses: every tail length of each loop size, at
-- alignments 1, 2, 4 (and 8, which moves pairs).
-- (`srcAt`, `dstAt` and `spAt` are multiples of 2^20, so every address here meets `al`.)
#guard [1, 2, 4, 8].all fun al => [srcAt, dstAt, spAt - (4 * al).toUInt64,
  dstAt + (8 * al).toUInt64].all (·.toNat % al == 0)
#guard [1, 2, 4, 8].all fun al => (List.range 17).all fun k =>
  let n := 16 + k
  copyRuns { lp n with loopThreshold := 16, misaligned := false, align := al } srcAt dstAt &&
  copyRuns { lp n with
      loopThreshold := 16, misaligned := false, align := al, src := asp (-4 * al : Int),
      dst := ax .X1 (8 * al : Int) }
    (spAt - (4 * al).toUInt64) (dstAt + (8 * al).toUInt64) &&
  setRuns { st n (.imm 0x81) with loopThreshold := 16, misaligned := false, align := al }
    dstAt 0x81
#guard copyRuns { lp 513 with misaligned := false, align := 2 } srcAt dstAt
-- Non-power-of-two alignments in the loop, at addresses that meet them.
#guard [3, 6, 12].all fun al =>
  let ds := alignDisp srcAt al
  let dd := alignDisp dstAt al
  copyRuns { lp 301 with misaligned := false, align := al, src := ax .X0 ds, dst := ax .X1 dd }
    (addD srcAt ds) (addD dstAt dd)
-- The narrow loop moves no pair, so `data.2` may alias `data.1` or a live scratch register.
#guard copyRuns { lp 300 with misaligned := false, align := 4, data := (.X9, .X9) } srcAt dstAt
#guard copyRuns { lp 300 with misaligned := false, align := 2, data := (.X9, .X11) } srcAt dstAt
#guard refused (copy { lp 300 with data := (.X9, .X9) }) "used twice"
-- The loop's minimum is one iteration of its own size: a 7-byte loop at alignment 4 (one word
-- and a 3-byte tail), but no 3-byte one.
#guard copyRuns { lp 7 with misaligned := false, align := 4, loopThreshold := 4 } srcAt dstAt
#guard (lines (copy { lp 7 with misaligned := false, align := 4, loopThreshold := 4 })).contains
  "cbnz x13, .Lcp"
#guard refused (copy { lp 3 with misaligned := false, align := 4, loopThreshold := 2 })
  "fewer than 4 bytes"
#guard setRuns { st 1 (.imm 5) with misaligned := false, align := 1, loopThreshold := 1 } dstAt 5
#guard setRuns { st 777 (.reg .X5) with misaligned := false, align := 1 } dstAt 0xc3

-- The largest unrolled size, and the default threshold's first loop size.
#guard copyRuns { lp 512 with loopThreshold := 513 } srcAt dstAt
#guard copyRuns (lp 256) srcAt dstAt
#guard setRuns (st 256 .zero) dstAt 0

-- Equal bases: a copy between two parts of one buffer.
#guard copyRuns { cp 40 (ax .X0) (ax .X0 64) with data := (.X9, .X10) } srcAt (srcAt + 64)
#guard copyRuns { lp 300 with dst := ax .X0 4096 } srcAt (srcAt + 4096)

-- The checks catch a broken run: a copy missing its last store; a set of the wrong byte; and,
-- with the payload left correct, one extra byte stored just past the destination, just before
-- it, or into the source's guard.
def dropLast (a : CopyArgs) : Bool :=
  let s := init [srcAt, dstAt] a.n
  match run a.prog.dropLast s with
  | .error _ => false
  | .ok s' => bytes s'.dmem dstAt a.n == bytes s.dmem srcAt a.n

/-- `strb wzr, [r, #k]` (or `sturb` for a negative `k`): a stray byte store. -/
def stray (r : XReg) (k : Int) : Code := [store .b1 ⟨.reg r, k⟩ 0 .XZR .XZR]

-- The pattern is not zero at the stray bytes, so the stray stores change them.
#guard [dstAt + 31, dstAt - 1, srcAt - 1, srcAt + 31].all (pat · != 0)

#guard copyRuns (cp 31 (ax .X0) (ax .X1)) srcAt dstAt && !dropLast (cp 31 (ax .X0) (ax .X1))
#guard !setRuns (st 31 (.imm 2)) dstAt 3
#guard !copyRuns (cp 31 (ax .X0) (ax .X1)) srcAt dstAt (stray .X1 31)
#guard !copyRuns (cp 31 (ax .X0) (ax .X1)) srcAt dstAt (stray .X1 (-1))
#guard !copyRuns (cp 31 (ax .X0) (ax .X1)) srcAt dstAt (stray .X0 (-1))
#guard !copyRuns (cp 31 (ax .X0) (ax .X1)) srcAt dstAt (stray .X0 31)
#guard !setRuns (st 31 (.imm 2)) dstAt 2 (stray .X1 31)

-- An overread is caught: the 2-byte loop's `ldrh w9, [x11], #2` widened to `ldr w9, [x11], #2`
-- (stride and store unchanged, so the copied bytes are still right) reads two bytes past the
-- source on its last iteration.
def widen (d : Directive) : Directive :=
  if d = postLoad .b2 .X11 .X9 .X10 then Emit.ins (.LDR (wz (.reg .X9)) (.addr (postMem .X11 2)))
  else d

def widenCopy (a : CopyArgs) : Except String Fragment :=
  (copy a).map fun f => { f with prog := f.prog.map widen }

def widenRuns (a : CopyArgs) : Bool :=
  match widenCopy a, copy a with
  | .ok f, .ok g =>
    let s := init [srcAt, dstAt] a.n
    f.prog != g.prog &&
    match runSpans f.prog s with
    | .error _ => false
    | .ok (s', rs, _) =>
      -- The payload is right; only the read range shows the fault.
      bytes s'.dmem dstAt a.n == bytes s.dmem srcAt a.n && !within srcAt a.n rs
  | _, _ => false

#guard copyRuns { lp 33 with misaligned := false, align := 2, loopThreshold := 16 } srcAt dstAt
#guard widenRuns { lp 33 with misaligned := false, align := 2, loopThreshold := 16 }

-- The fill register is the destination base: `x5` holds `rep8 0xc3`, used as an address with
-- a displacement into the buffer, unrolled, set up (`add`), and in the loop.
def x5At (d : Int) : UInt64 := addD (UInt64.ofBitVec (rep8 0xc3)) d

#guard [0, 8, 40, 504, 70000].all fun d =>
  setRuns { st 37 (.reg .X5) with dst := ax .X5 d } (x5At d) 0xc3 &&
  setRuns { st 300 (.reg .X5) with dst := ax .X5 d } (x5At d) 0xc3 &&
  setRuns { st 263 (.reg .X5) with dst := ax .X5 d, misaligned := false, align := 1 }
    (x5At d) 0xc3

end A64BlockTests
