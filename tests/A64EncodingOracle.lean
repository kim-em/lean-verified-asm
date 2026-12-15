/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Check
import AArch64Asm.Program.AArch64
import Kraken.AArch64.Print

/-!
# The AArch64 encoding oracle (`lake exe a64-encoding-oracle`)

Driven by `tests/aarch64/encoding-oracle.sh`, which runs GNU `as`, `ld`, `objcopy`, `nm`,
`readelf` and `objdump` for AArch64 (under their native names, `docs/AARCH64-TOOLCHAIN.md`).

The generator (`samples`) is independent of the encoder: for every encoding class of the Arm
ARM's A64 index that milestone 15 covers, it produces instructions (Kraken `Instr`s) at every
operand boundary, on both sides of it, systematically and at random (seeded). Each sample is
printed with Kraken's printer (`Kraken.AArch64.Print.instr`), or with an explicit spelling (the
hexadecimal and negative spellings of logical immediates), and the checker
(`AArch64Asm.checkInstr`, every feature enabled) sorts it:

* **accepted** samples go to `cases.s`, each after its own label `i_<k>`: GNU `as` must accept
  every one, and its bytes and relocations must equal the encoder's `Fragment` (local branch
  and `adr` targets resolved at `as`'s addresses; `adrp` and `:lo12:` of a local label are a
  relocation against `.text`, as `as` leaves them). Both are then resolved in full, with the
  external symbols placed where the fields can hold them, and must give the same word; the
  instances with an external fixup, linked by GNU `ld`, must give our resolved words. With the
  decoder (step 15.4, `decoder?`), both words must decode to `normalise` of the sample.
* **refused** samples go to `refused.s`, one per line. Either `as` rejects the line too, or `as`
  accepts it, and then the sample must match `expectedRefusal`, which says why the checker
  refuses a form `as` accepts (it assembles another instruction: `ldr` with an unscaled offset
  is `ldur`, `add #-1` is `sub #1`; or the form is outside milestone 15), and which mnemonics
  `objdump` must show for `as`'s word. Anything else is a gap, and fails.
* **feature-gated** samples (`retaa`, `retab`): `as` must reject them without
  `.arch_extension pauth`, and the checker without `pauth`.

Every instance is one 4-byte word, so `as`'s layout and ours are the same. The stages:

* `gen MODE SEED DIR` writes `cases.s`, `refused.s`, `gated.s` and `link.s`, and fails (1) if the checker
  accepts a feature-gated sample without its feature.
* `compare MODE SEED DIR` reads `as`'s output for `cases.s` (`text.bin`, the `.text` bytes;
  `syms.txt`, `nm`; `relocs.txt`, `readelf -rW`), checks every accepted sample, and writes
  `ours.s`: our words as `.inst 0x…` (so that `as` maps them as code, `$x`) with our remaining
  fixups as `.reloc` directives.
* `link MODE SEED DIR` compares `ld`'s link of `link.s` (`link.bin`, `link-syms.txt`) with our
  fragments resolved at the linked addresses.
* `text MODE SEED DIR` compares `objdump -drz --no-show-raw-insn -w` of `as`'s object
  (`dis_as.txt`) and of `ours.s` assembled (`dis_ours.txt`), line by line: `objdump` prints the
  preferred aliases (`mov`, `cmp`, `lsl`, …), so the comparison is objdump against objdump.
  Each instance must disassemble to exactly one known instruction.
* `split MODE SEED DIR` reads `as`'s messages for `refused.s` (`refused.err`) and writes
  `refused-ok.s`, the lines `as` accepted, each after a label `r_<j>`.
* `refusals MODE SEED DIR` classifies the refused samples, with `objdump` of `refused-ok.s`
  assembled (`dis_refused.txt`).
-/

open Kraken.AArch64 AArch64Asm AArch64Asm.Encode VerifiedAsm.Encode

namespace A64Oracle

-- The generator picks from lists of Kraken's operand enumerations.
deriving instance Inhabited for RegWidth, ImmShift, ExtendType, ExtendAmount, ShiftType, CondCode,
  PrefetchOp, MemExtendType

inductive Mode | quick | large
  deriving BEq

def parseMode : String → Option Mode
  | "quick" => some .quick
  | "large" => some .large
  | _ => none

/-! ## Random numbers (splitmix64) -/

abbrev G := StateM UInt64

def rand : G UInt64 := modifyGet fun (s : UInt64) =>
  let s : UInt64 := s + 0x9E3779B97F4A7C15
  let z : UInt64 := s
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)

/-- A number in `[0, n)`. -/
def below (n : Nat) : G Nat := do
  let r ← rand
  return if n = 0 then 0 else r.toNat % n

/-- An integer in `[lo, hi]`. -/
def between (lo hi : Int) : G Int := do
  return lo + (← below (hi - lo + 1).toNat)

def pick {α} [Inhabited α] (xs : List α) : G α := do
  return xs[← below xs.length]!

/-- A register number, 31 (`sp` or the zero register), 30 and 0 more often. -/
def reg : G Nat := do
  if (← below 5) = 0 then pick [0, 30, 31] else below 32

def widths : List RegWidth := [.W32, .W64]

/-! ## Operands -/

def xregs : Array XReg := #[.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12,
  .X13, .X14, .X15, .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28,
  .X29, .X30]

/-- Register `n` where 31 is the zero register. -/
def rz (w : RegWidth) (n : Nat) : RegOrZr w :=
  if h : n < 31 then .low (.reg xregs[n]) w else .low .XZR w

/-- Register `n` where 31 is the stack pointer. -/
def rs (w : RegWidth) (n : Nat) : RegOrSp w :=
  if h : n < 31 then .low (.reg xregs[n]) w else .low .SP w

def ci (v : Int) : ConstExpr := .int64 (Int64.ofInt v)

def bits : RegWidth → Nat
  | .W32 => 32
  | .W64 => 64

def conds : List CondCode :=
  [.EQ, .NE, .CS, .CC, .MI, .PL, .VS, .VC, .HI, .LS, .GE, .LT, .GT, .LE, .AL, .NV]

def prfops : List PrefetchOp :=
  [.pldl1keep, .pldl1strm, .pldl2keep, .pldl2strm, .pldl3keep, .pldl3strm,
   .plil1keep, .plil1strm, .plil2keep, .plil2strm, .plil3keep, .plil3strm,
   .pstl1keep, .pstl1strm, .pstl2keep, .pstl2strm, .pstl3keep, .pstl3strm]

/-- The labels a sample can name: its own (`i_k`), the next and previous instances', the end
of the instances, and two external symbols. -/
inductive Ref | self | next | prev | last | ext | ext2

def Ref.label (k : Nat) : Ref → String
  | .self => s!"i_{k}"
  | .next => s!"i_{k + 1}"
  | .prev => s!"i_{k - 1}"
  | .last => "i_end"
  | .ext => "ext"
  | .ext2 => "ext2"

/-- A constant expression naming labels relative to the sample's index. -/
abbrev Tgt := Nat → ConstExpr

def lbl (r : Ref) : Tgt := fun k => .label (r.label k)
def lblPlus (r : Ref) (a : Int) : Tgt := fun k =>
  if a < 0 then .sub (.label (r.label k)) (ci (-a)) else .add (.label (r.label k)) (ci a)
def lit (v : Int) : Tgt := fun _ => ci v

instance : Inhabited Tgt := ⟨lit 0⟩

/-! ## Samples -/

/-- A generated instruction of encoding class `cls`, given its index (for its labels), and its
spelling if it is not Kraken's printing. -/
structure Sample where
  cls : String
  instr : Nat → Instr
  spelling : Option String := none

abbrev Gen := StateT (Array Sample) G

def emit (cls : String) (i : Nat → Instr) (spelling : Option String := none) : Gen Unit :=
  modify (·.push { cls, instr := i, spelling })

def emit' (cls : String) (i : Instr) : Gen Unit := emit cls fun _ => i

def liftG {α} (x : G α) : Gen α := StateT.lift x

/-- How many random samples a class gets, per mode. -/
def count (m : Mode) (q : Nat) : Nat := if m == .quick then q else 10 * q

/-! ### Arithmetic -/

def addSubE (k : Nat) (w : RegWidth) (d n : Nat) (s : ExtOrImmReg) : Instr :=
  match k with
  | 0 => ⟨w, .ADD_e (rs w d) (rs w n) s⟩
  | 1 => ⟨w, .ADDS_e (rz w d) (rs w n) s⟩
  | 2 => ⟨w, .SUB_e (rs w d) (rs w n) s⟩
  | _ => ⟨w, .SUBS_e (rz w d) (rs w n) s⟩

def addSubS (k : Nat) (w : RegWidth) (d n : Nat) (s : ShiftRegExpr w) : Instr :=
  match k with
  | 0 => ⟨w, .ADD_s (rz w d) (rz w n) s⟩
  | 1 => ⟨w, .ADDS_s (rz w d) (rz w n) s⟩
  | 2 => ⟨w, .SUB_s (rz w d) (rz w n) s⟩
  | _ => ⟨w, .SUBS_s (rz w d) (rz w n) s⟩

def genAddSubImm (m : Mode) : Gen Unit := do
  let cls := "add/sub (immediate)"
  for w in widths do
    for k in [0, 1, 2, 3] do
      for v in [0, 1, 4095, 4096, -1, -4096, 8192] do
        for sh in [ImmShift.S0, .S12] do
          let d ← liftG reg; let n ← liftG reg
          emit' cls (addSubE k w d n (.imm ⟨ci v, sh⟩))
      -- `sp` in each position.
      emit' cls (addSubE k w 31 (← liftG reg) (.imm ⟨ci 16, .S0⟩))
      emit' cls (addSubE k w (← liftG reg) 31 (.imm ⟨ci 16, .S12⟩))
  for _ in [0:count m 200] do
    let w ← liftG (pick widths)
    let v ← liftG (between 0 4095)
    emit' cls (addSubE (← liftG (below 4)) w (← liftG reg) (← liftG reg)
      (.imm ⟨ci v, ← liftG (pick [.S0, .S12])⟩))
  -- `:lo12:` (only `add`, without `lsl #12`, takes it).
  for t in [lbl .ext, lblPlus .ext 16, lblPlus .ext (-8), lbl .self, lblPlus .next 4] do
    for w in widths do
      for k in [0, 1, 2, 3] do
        let d ← liftG reg; let n ← liftG reg
        emit cls fun i => addSubE k w d n (.imm ⟨.lo12 (t i), .S0⟩)
    let d ← liftG reg; let n ← liftG reg
    emit cls fun i => addSubE 0 .W64 d n (.imm ⟨.lo12 (t i), .S12⟩)

def extendTypes : List ExtendType := [.UXTB, .UXTH, .UXTW, .UXTX, .SXTB, .SXTH, .SXTW, .SXTX]
def extendAmounts : List ExtendAmount := [.E0, .E1, .E2, .E3, .E4]

def genAddSubExt (m : Mode) : Gen Unit := do
  let cls := "add/sub (extended register)"
  for w in widths do
    for k in [0, 1, 2, 3] do
      for ty in extendTypes do
        for a in extendAmounts do
          let x := (ty == .UXTX || ty == .SXTX) && w == .W64
          -- The width the Arm ARM asks for, and (sometimes) the other one.
          let rw : RegWidth := if x then .W64 else .W32
          emit' cls (addSubE k w (← liftG reg) (← liftG reg) (.ext ⟨⟨rw, rz rw (← liftG reg)⟩, ⟨ty, a⟩⟩))
          if (← liftG (below 4)) = 0 then
            let ow : RegWidth := if x then .W32 else .W64
            emit' cls (addSubE k w (← liftG reg) (← liftG reg) (.ext ⟨⟨ow, rz ow (← liftG reg)⟩, ⟨ty, a⟩⟩))
  for _ in [0:count m 100] do
    let w ← liftG (pick widths)
    let ty ← liftG (pick extendTypes)
    let rw ← liftG (pick widths)
    emit' cls (addSubE (← liftG (below 4)) w (← liftG reg) (← liftG reg)
      (.ext ⟨⟨rw, rz rw (← liftG reg)⟩, ⟨ty, ← liftG (pick extendAmounts)⟩⟩))

def shiftTypes : List ShiftType := [.LSL, .LSR, .ASR, .ROR]

def genAddSubShift (m : Mode) : Gen Unit := do
  let cls := "add/sub (shifted register)"
  for w in widths do
    for k in [0, 1, 2, 3] do
      for sh in shiftTypes do
        for a in ([0, 1, bits w - 1, bits w, -1] : List Int) do
          emit' cls (addSubS k w (← liftG reg) (← liftG reg) ⟨rz w (← liftG reg), Int64.ofInt a, sh⟩)
  for _ in [0:count m 150] do
    let w ← liftG (pick widths)
    let a ← liftG (below (bits w))
    emit' cls (addSubS (← liftG (below 4)) w (← liftG reg) (← liftG reg)
      ⟨rz w (← liftG reg), Int64.ofNat a, ← liftG (pick [.LSL, .LSR, .ASR])⟩)

def carry (k : Nat) (w : RegWidth) (d n m : Nat) : Instr :=
  match k with
  | 0 => ⟨w, .ADC (rz w d) (rz w n) (rz w m)⟩
  | 1 => ⟨w, .ADCS (rz w d) (rz w n) (rz w m)⟩
  | 2 => ⟨w, .SBC (rz w d) (rz w n) (rz w m)⟩
  | _ => ⟨w, .SBCS (rz w d) (rz w n) (rz w m)⟩

def genCarry (m : Mode) : Gen Unit := do
  for w in widths do
    for k in [0, 1, 2, 3] do
      emit' "add/sub (with carry)" (carry k w 31 31 31)
  for _ in [0:count m 40] do
    emit' "add/sub (with carry)"
      (carry (← liftG (below 4)) (← liftG (pick widths)) (← liftG reg) (← liftG reg) (← liftG reg))

/-! ### Logical -/

def logicI (k : Nat) (w : RegWidth) (d n : Nat) (imm : ConstExpr) : Instr :=
  match k with
  | 0 => ⟨w, .AND_i (rs w d) (rz w n) imm⟩
  | 1 => ⟨w, .ANDS_i (rz w d) (rz w n) imm⟩
  | 2 => ⟨w, .ORR_i (rs w d) (rz w n) imm⟩
  | _ => ⟨w, .EOR_i (rs w d) (rz w n) imm⟩

def logicS (k : Nat) (w : RegWidth) (d n : Nat) (s : ShiftRegExpr w) : Instr :=
  match k with
  | 0 => ⟨w, .AND_s (rz w d) (rz w n) s⟩
  | 1 => ⟨w, .ANDS_s (rz w d) (rz w n) s⟩
  | 2 => ⟨w, .ORR_s (rz w d) (rz w n) s⟩
  | 3 => ⟨w, .ORN_s (rz w d) (rz w n) s⟩
  | 4 => ⟨w, .EOR_s (rz w d) (rz w n) s⟩
  | 5 => ⟨w, .EON_s (rz w d) (rz w n) s⟩
  | 6 => ⟨w, .BIC_s (rz w d) (rz w n) s⟩
  | _ => ⟨w, .BICS_s (rz w d) (rz w n) s⟩

def hexDigits (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- Every bitmask of an `m`-bit operation, from its definition (the Arm ARM's "Logical
(immediate)"), independently of the encoder: an element of `e` bits (2 to `m`) holding a run of
`1 ≤ r < e` ones, rotated right by `0 ≤ q < e`, replicated to `m` bits. -/
def bitmasks (m : Nat) : List Nat :=
  ([2, 4, 8, 16, 32, 64].filter (· ≤ m)).flatMap fun e =>
    (List.range e).tail.flatMap fun r =>
      (List.range e).map fun q =>
        let run := 2 ^ r - 1
        let x := (run >>> q ||| run <<< (e - q)) % 2 ^ e
        (List.range (m / e)).foldl (fun acc j => acc ||| x <<< (j * e)) 0

/-- `i`'s printing with its last operand `#…` replaced by `#imm`. -/
def respell (i : Instr) (imm : String) : String :=
  let s := Print.instr i
  match s.splitOn ", #" with
  | [] => s
  | parts => ", #".intercalate (parts.dropLast ++ [imm])

def genLogicalImm (m : Mode) : Gen Unit := do
  let cls := "logical (immediate)"
  for w in widths do
    let mb := bits w
    let pats := bitmasks mb
    for (v, j) in pats.zipIdx do
      let k := j % 4
      let d ← liftG reg; let n ← liftG reg
      -- The spellings: Kraken's (the Int64 decimal: negative from 2^63 at 64 bits), the
      -- negative one at 32 bits (from 2^31), and hexadecimal. Quick mode takes one, in turn.
      let neg : Int := if w == .W32 && v ≥ 2 ^ 31 then (v : Int) - 2 ^ 32 else v
      let base := logicI k w d n (ci v)
      let forms : List (Instr × Option String) :=
        [(base, none), (logicI k w d n (ci neg), none), (base, some (respell base s!"0x{hexDigits v}"))]
      let forms := if m == .quick then [forms.getD (j % 3) (base, none)] else forms
      for (i, sp) in forms do emit cls (fun _ => i) sp
    -- Not bitmasks: zero, all ones, out of range, random values.
    for v in [0, -1, 2 ^ mb - 1, 5, 2 ^ mb, -(2 ^ (mb - 1)) - 1] do
      emit' cls (logicI (← liftG (below 4)) w (← liftG reg) (← liftG reg) (ci v))
    for _ in [0:count m 20] do
      let v ← liftG (below (2 ^ mb))
      emit' cls (logicI (← liftG (below 4)) w (← liftG reg) (← liftG reg) (ci v))

def genLogicalShift (m : Mode) : Gen Unit := do
  let cls := "logical (shifted register)"
  for w in widths do
    for k in List.range 8 do
      for sh in shiftTypes do
        for a in [0, bits w - 1, bits w] do
          emit' cls (logicS k w (← liftG reg) (← liftG reg) ⟨rz w (← liftG reg), Int64.ofInt a, sh⟩)
  for _ in [0:count m 150] do
    let w ← liftG (pick widths)
    emit' cls (logicS (← liftG (below 8)) w (← liftG reg) (← liftG reg)
      ⟨rz w (← liftG reg), Int64.ofNat (← liftG (below (bits w))), ← liftG (pick shiftTypes)⟩)

/-! ### Move wide, bitfield, extract -/

def moveWide (k : Nat) (w : RegWidth) (d : Nat) (imm : ConstExpr) (sh : Nat) : Instr :=
  match w with
  | .W32 =>
    let s : MovShift .W32 := if sh = 0 then .LSL0 else .LSL16
    match k with
    | 0 => ⟨.W32, .MOVZ (rz .W32 d) imm s⟩
    | 1 => ⟨.W32, .MOVK (rz .W32 d) imm s⟩
    | _ => ⟨.W32, .MOVN (rz .W32 d) imm s⟩
  | .W64 =>
    let s : MovShift .W64 := match sh with | 0 => .LSL0 | 1 => .LSL16 | 2 => .LSL32 | _ => .LSL48
    match k with
    | 0 => ⟨.W64, .MOVZ (rz .W64 d) imm s⟩
    | 1 => ⟨.W64, .MOVK (rz .W64 d) imm s⟩
    | _ => ⟨.W64, .MOVN (rz .W64 d) imm s⟩

def genMoveWide (m : Mode) : Gen Unit := do
  let cls := "move wide (immediate)"
  for w in widths do
    for k in [0, 1, 2] do
      for sh in List.range (bits w / 16) do
        for v in [0, 1, 65535, 65536, -1] do
          emit' cls (moveWide k w (← liftG reg) (ci v) sh)
  for _ in [0:count m 60] do
    let w ← liftG (pick widths)
    emit' cls (moveWide (← liftG (below 3)) w (← liftG reg) (ci (← liftG (below 65536)))
      (← liftG (below (bits w / 16))))

def bitfield (k : Nat) (w : RegWidth) (d n r s : Nat) : Instr :=
  match k with
  | 0 => ⟨w, .SBFM (rz w d) (rz w n) r s⟩
  | 1 => ⟨w, .BFM (rz w d) (rz w n) r s⟩
  | _ => ⟨w, .UBFM (rz w d) (rz w n) r s⟩

def genBitfield (m : Mode) : Gen Unit := do
  let cls := "bitfield"
  -- Every (immr, imms) at 32 bits (one operation each in quick mode, in turn; all three in
  -- large), and the out-of-range ends; at 64 bits, at random (every pair in large mode).
  for r in List.range 32 do
    for s in List.range 32 do
      let ks := if m == .quick then [(r * 32 + s) % 3] else [0, 1, 2]
      for k in ks do emit' cls (bitfield k .W32 (← liftG reg) (← liftG reg) r s)
  for w in widths do
    for k in [0, 1, 2] do
      for (r, s) in [(bits w, 0), (0, bits w), (bits w - 1, bits w - 1)] do
        emit' cls (bitfield k w (← liftG reg) (← liftG reg) r s)
  if m == .quick then
    for _ in [0:600] do
      emit' cls (bitfield (← liftG (below 3)) .W64 (← liftG reg) (← liftG reg) (← liftG (below 64))
        (← liftG (below 64)))
  else
    for r in List.range 64 do
      for s in List.range 64 do
        for k in [0, 1, 2] do emit' cls (bitfield k .W64 (← liftG reg) (← liftG reg) r s)

def genExtract (_ : Mode) : Gen Unit := do
  for w in widths do
    for lsb in List.range (bits w + 1) do
      emit' "extract" ⟨w, .EXTR (rz w (← liftG reg)) (rz w (← liftG reg)) (rz w (← liftG reg)) lsb⟩

/-! ### Data processing: 1, 2 and 3 sources -/

def dp2 (k : Nat) (w : RegWidth) (d n m : Nat) : Instr :=
  match k with
  | 0 => ⟨w, .LSLV (rz w d) (rz w n) (rz w m)⟩
  | 1 => ⟨w, .LSRV (rz w d) (rz w n) (rz w m)⟩
  | 2 => ⟨w, .ASRV (rz w d) (rz w n) (rz w m)⟩
  | 3 => ⟨w, .RORV (rz w d) (rz w n) (rz w m)⟩
  | 4 => ⟨w, .SDIV (rz w d) (rz w n) (rz w m)⟩
  | _ => ⟨w, .UDIV (rz w d) (rz w n) (rz w m)⟩

def dp1 (k : Nat) (w : RegWidth) (d n : Nat) : Instr :=
  match k with
  | 0 => ⟨w, .CLZ (rz w d) (rz w n)⟩
  | 1 => ⟨w, .CLS (rz w d) (rz w n)⟩
  | 2 => ⟨w, .RBIT (rz w d) (rz w n)⟩
  | 3 => ⟨w, .REV (rz w d) (rz w n)⟩
  | 4 => ⟨w, .REV16 (rz w d) (rz w n)⟩
  | _ => ⟨.W64, .REV32 (rz .W64 d) (rz .W64 n)⟩

def dp3 (k : Nat) (w : RegWidth) (d n m a : Nat) : Instr :=
  match k with
  | 0 => ⟨w, .MADD (rz w d) (rz w n) (rz w m) (rz w a)⟩
  | 1 => ⟨w, .MSUB (rz w d) (rz w n) (rz w m) (rz w a)⟩
  | 2 => ⟨.W64, .SMULH (rz .W64 d) (rz .W64 n) (rz .W64 m)⟩
  | 3 => ⟨.W64, .UMULH (rz .W64 d) (rz .W64 n) (rz .W64 m)⟩
  | 4 => ⟨.W64, .SMADDL (rz .W64 d) (rz .W32 n) (rz .W32 m) (rz .W64 a)⟩
  | 5 => ⟨.W64, .UMADDL (rz .W64 d) (rz .W32 n) (rz .W32 m) (rz .W64 a)⟩
  | 6 => ⟨.W64, .SMSUBL (rz .W64 d) (rz .W32 n) (rz .W32 m) (rz .W64 a)⟩
  | _ => ⟨.W64, .UMSUBL (rz .W64 d) (rz .W32 n) (rz .W32 m) (rz .W64 a)⟩

def genDataProc (m : Mode) : Gen Unit := do
  for w in widths do
    for k in List.range 6 do
      emit' "data processing (2 source)" (dp2 k w 31 31 31)
      emit' "data processing (1 source)" (dp1 k w 31 31)
    for k in List.range 8 do
      emit' "data processing (3 source)" (dp3 k w 31 31 31 31)
  for _ in [0:count m 60] do
    let w ← liftG (pick widths)
    emit' "data processing (2 source)" (dp2 (← liftG (below 6)) w (← liftG reg) (← liftG reg) (← liftG reg))
    emit' "data processing (1 source)" (dp1 (← liftG (below 6)) w (← liftG reg) (← liftG reg))
    emit' "data processing (3 source)"
      (dp3 (← liftG (below 8)) w (← liftG reg) (← liftG reg) (← liftG reg) (← liftG reg))

/-! ### Conditional select and compare -/

def condSel (k : Nat) (w : RegWidth) (d n m : Nat) (c : CondCode) : Instr :=
  match k with
  | 0 => ⟨w, .CSEL (rz w d) (rz w n) (rz w m) c⟩
  | 1 => ⟨w, .CSINC (rz w d) (rz w n) (rz w m) c⟩
  | 2 => ⟨w, .CSINV (rz w d) (rz w n) (rz w m) c⟩
  | _ => ⟨w, .CSNEG (rz w d) (rz w n) (rz w m) c⟩

def condCmp (k : Nat) (w : RegWidth) (n mOrImm nzcv : Nat) (c : CondCode) : Instr :=
  match k with
  | 0 => ⟨w, .CCMP_reg (rz w n) (rz w mOrImm) nzcv c⟩
  | 1 => ⟨w, .CCMP_imm (rz w n) mOrImm nzcv c⟩
  | 2 => ⟨w, .CCMN_reg (rz w n) (rz w mOrImm) nzcv c⟩
  | _ => ⟨w, .CCMN_imm (rz w n) mOrImm nzcv c⟩

def genCond (m : Mode) : Gen Unit := do
  for w in widths do
    for c in conds do
      for k in [0, 1, 2, 3] do
        emit' "conditional select" (condSel k w (← liftG reg) (← liftG reg) (← liftG reg) c)
        let x ← if k % 2 = 0 then liftG reg else liftG (pick [0, 31])
        emit' "conditional compare" (condCmp k w (← liftG reg) x (← liftG (pick [0, 15])) c)
    for k in [1, 3] do
      emit' "conditional compare" (condCmp k w (← liftG reg) 32 0 .EQ)
    for k in [0, 1, 2, 3] do
      emit' "conditional compare" (condCmp k w (← liftG reg) 3 16 .NE)
  for _ in [0:count m 60] do
    let w ← liftG (pick widths)
    let c ← liftG (pick conds)
    emit' "conditional select"
      (condSel (← liftG (below 4)) w (← liftG reg) (← liftG reg) (← liftG reg) c)
    emit' "conditional compare"
      (condCmp (← liftG (below 4)) w (← liftG reg) (← liftG (below 32)) (← liftG (below 16)) c)

/-! ### Loads and stores -/

/-- The single loads and stores (and `prfm`) through an `AddrExpr`: name, log2 of the access
size, and the instruction for a transfer register (for `prfm`, an index into `prfops`). -/
def singles : List (String × Nat × (Nat → AddrExpr → Instr)) := [
  ("ldr x", 3, fun r a => ⟨.W64, .LDR (rz .W64 r) (.addr a)⟩),
  ("ldr w", 2, fun r a => ⟨.W32, .LDR (rz .W32 r) (.addr a)⟩),
  ("str x", 3, fun r a => ⟨.W64, .STR (rz .W64 r) a⟩),
  ("str w", 2, fun r a => ⟨.W32, .STR (rz .W32 r) a⟩),
  ("ldrb", 0, fun r a => ⟨.W32, .LDRB (rz .W32 r) a⟩),
  ("strb", 0, fun r a => ⟨.W32, .STRB (rz .W32 r) a⟩),
  ("ldrsb w", 0, fun r a => ⟨.W32, .LDRSB (rz .W32 r) a⟩),
  ("ldrsb x", 0, fun r a => ⟨.W64, .LDRSB (rz .W64 r) a⟩),
  ("ldrh", 1, fun r a => ⟨.W32, .LDRH (rz .W32 r) a⟩),
  ("strh", 1, fun r a => ⟨.W32, .STRH (rz .W32 r) a⟩),
  ("ldrsh w", 1, fun r a => ⟨.W32, .LDRSH (rz .W32 r) a⟩),
  ("ldrsh x", 1, fun r a => ⟨.W64, .LDRSH (rz .W64 r) a⟩),
  ("ldrsw", 2, fun r a => ⟨.W64, .LDRSW (rz .W64 r) (.addr a)⟩),
  ("prfm", 3, fun r a => ⟨.W64, .PRFM (prfops[r % 18]!) a⟩)]

def unscaledOps : List (Nat → UnscaledAddrExpr → Instr) := [
  fun r a => ⟨.W64, .LDUR (rz .W64 r) a⟩, fun r a => ⟨.W32, .LDUR (rz .W32 r) a⟩,
  fun r a => ⟨.W64, .STUR (rz .W64 r) a⟩, fun r a => ⟨.W32, .STUR (rz .W32 r) a⟩,
  fun r a => ⟨.W32, .LDURB (rz .W32 r) a⟩, fun r a => ⟨.W32, .STURB (rz .W32 r) a⟩,
  fun r a => ⟨.W32, .LDURSB (rz .W32 r) a⟩, fun r a => ⟨.W64, .LDURSB (rz .W64 r) a⟩,
  fun r a => ⟨.W32, .LDURH (rz .W32 r) a⟩, fun r a => ⟨.W32, .STURH (rz .W32 r) a⟩,
  fun r a => ⟨.W32, .LDURSH (rz .W32 r) a⟩, fun r a => ⟨.W64, .LDURSH (rz .W64 r) a⟩,
  fun r a => ⟨.W64, .LDURSW (rz .W64 r) a⟩]

/-- The pairs: log2 of the element size, and the instruction. -/
def pairs : List (Nat × (Nat → Nat → AddrExpr → Instr)) := [
  (3, fun r s a => ⟨.W64, .LDP (rz .W64 r) (rz .W64 s) a⟩),
  (2, fun r s a => ⟨.W32, .LDP (rz .W32 r) (rz .W32 s) a⟩),
  (3, fun r s a => ⟨.W64, .STP (rz .W64 r) (rz .W64 s) a⟩),
  (2, fun r s a => ⟨.W32, .STP (rz .W32 r) (rz .W32 s) a⟩),
  (2, fun r s a => ⟨.W64, .LDPSW (rz .W64 r) (rz .W64 s) a⟩)]

def immAddr (b : Nat) (v : Int) (ix : Option Index := none) : AddrExpr :=
  ⟨rs .W64 b, .imm ⟨ci v, ix⟩⟩

def memExtendTypes : List MemExtendType := [.UXTW, .SXTW, .UXTX, .SXTX]
def memExtendAmounts : List MemExtendAmount := [.E0, .E1, .E2, .E3]

/-- A transfer register different from the base `b` (31 is never both, they are `xzr` and `sp`). -/
def other (b : Nat) : G Nat := do
  let r ← reg
  return if r = b ∧ r ≠ 31 then (r + 1) % 31 else r

def genLoadStore (m : Mode) : Gen Unit := do
  for (_, sz, mk) in singles do
    let s : Int := 2 ^ sz
    let cls := "load/store (unsigned immediate)"
    let offs : List Int := [0, s, 4095 * s, 4096 * s, -s, -256, 255] ++
      (if sz > 0 then [s / 2, s + 1, 4095 * s + 1] else [4096, 1])
    for v in offs do
      let b ← liftG reg
      emit' cls (mk (← liftG (other b)) (immAddr b v))
    for _ in [0:count m 8] do
      let b ← liftG reg
      emit' cls (mk (← liftG (other b)) (immAddr b (s * (← liftG (below 4096)))))
    -- `:lo12:`.
    for t in [lbl .ext, lblPlus .ext (8 * s), lbl .self, lblPlus .ext2 (-s)] do
      let b ← liftG reg
      let r ← liftG (other b)
      emit cls fun i => mk r ⟨rs .W64 b, .imm ⟨.lo12 (t i), none⟩⟩
    -- Pre- and post-index, writeback to a transferred register.
    let cls := "load/store (pre/post-indexed)"
    for ix in [Index.Pre, .Post] do
      for v in [-256, 255, -257, 256, 0, 1, -1] do
        let b ← liftG reg
        emit' cls (mk (← liftG (other b)) (immAddr b v (some ix)))
      for _ in [0:count m 3] do
        let b ← liftG reg
        emit' cls (mk (← liftG (other b)) (immAddr b (← liftG (between (-256) 255)) (some ix)))
      let b ← liftG (below 31)
      emit' cls (mk b (immAddr b 8 (some ix)))
      emit cls fun i => mk 1 ⟨rs .W64 2, .imm ⟨.lo12 (lbl .ext i), some ix⟩⟩
    -- Register offsets.
    let cls := "load/store (register offset)"
    for ty in memExtendTypes do
      for a in memExtendAmounts do
        let iw : RegWidth := if ty == .UXTX || ty == .SXTX then .W64 else .W32
        let b ← liftG reg
        emit' cls (mk (← liftG reg) ⟨rs .W64 b, .reg ⟨⟨iw, rz iw (← liftG reg)⟩, ⟨ty, a⟩⟩⟩)
        if (← liftG (below 3)) = 0 then
          let ow : RegWidth := if iw == .W64 then .W32 else .W64
          emit' cls (mk (← liftG reg) ⟨rs .W64 b, .reg ⟨⟨ow, rz ow (← liftG reg)⟩, ⟨ty, a⟩⟩⟩)
    for _ in [0:count m 2] do
      let ty ← liftG (pick memExtendTypes)
      let iw : RegWidth := if ty == .UXTX || ty == .SXTX then .W64 else .W32
      let a : MemExtendAmount := if (← liftG (below 2)) = 0 then .E0 else
        match sz with | 0 => .E0 | 1 => .E1 | 2 => .E2 | _ => .E3
      emit' cls (mk (← liftG reg) ⟨rs .W64 (← liftG reg), .reg ⟨⟨iw, rz iw (← liftG reg)⟩, ⟨ty, a⟩⟩⟩)
  -- Every prefetch operation.
  for (p, j) in prfops.zipIdx do
    emit' "load/store (unsigned immediate)" ⟨.W64, .PRFM p (immAddr (← liftG reg) (8 * j))⟩
    emit' "load/store (register offset)"
      ⟨.W64, .PRFM p ⟨rs .W64 (← liftG reg), .reg ⟨⟨.W64, rz .W64 (← liftG reg)⟩, ⟨.UXTX, .E3⟩⟩⟩⟩
  -- Unscaled.
  for mk in unscaledOps do
    for v in [-256, 255, -257, 256, 0, 1, -1] do
      emit' "load/store (unscaled immediate)" (mk (← liftG reg) ⟨rs .W64 (← liftG reg), ci v⟩)
    for _ in [0:count m 3] do
      emit' "load/store (unscaled immediate)"
        (mk (← liftG reg) ⟨rs .W64 (← liftG reg), ci (← liftG (between (-256) 255))⟩)
    emit "load/store (unscaled immediate)" fun i => mk 0 ⟨rs .W64 1, .lo12 (lbl .ext i)⟩
  -- Pairs.
  for (sz, mk) in pairs do
    let s : Int := 2 ^ sz
    let cls := "load/store pair"
    for ix in [none, some Index.Pre, some .Post] do
      for v in [-64 * s, 63 * s, -65 * s, 64 * s, 0, s / 2, s] do
        let b ← liftG reg
        let r1 ← liftG (other b)
        let r2 ← liftG (other b)
        let r2 := if r1 = r2 ∧ r1 ≠ 31 then (r1 + 1) % 31 else r2
        let r2 := if r2 = b ∧ b ≠ 31 then (r2 + 1) % 31 else r2
        emit' cls (mk r1 r2 (immAddr b v ix))
      for _ in [0:count m 3] do
        let b ← liftG reg
        let r1 ← liftG (other b)
        let r2 ← liftG (other b)
        emit' cls (mk r1 r2 (immAddr b (s * (← liftG (between (-64) 63))) ix))
      -- The same register twice; writeback to a transferred register.
      emit' cls (mk 3 3 (immAddr 1 0 ix))
      emit' cls (mk 31 31 (immAddr 1 s ix))
      emit' cls (mk 4 5 (immAddr 5 s ix))
    emit' cls (mk 0 1 ⟨rs .W64 2, .reg ⟨⟨.W64, rz .W64 3⟩, ⟨.UXTX, .E0⟩⟩⟩)
    emit cls fun i => mk 0 1 ⟨rs .W64 2, .imm ⟨.lo12 (lbl .ext i), none⟩⟩

/-! ### Branches, PC-relative addressing, system -/

def localTargets : List Tgt :=
  [lbl .self, lbl .next, lbl .prev, lbl .last, lblPlus .next 4, lblPlus .self (-8)]

def externTargets : List Tgt := [lbl .ext, lblPlus .ext 8, lblPlus .ext2 (-4)]

/-- Literal displacements at the ends of a `bits`-bit field of words, out of range by one,
misaligned, and random. -/
def litTargets (bits : Nat) (n : Nat) : G (List Tgt) := do
  let lim : Int := 2 ^ (bits + 1)
  let mut out := [lit 0, lit 4, lit (-4), lit (lim - 4), lit (-lim), lit lim, lit (-lim - 4), lit 2]
  for _ in [0:n] do out := lit (4 * (← between (-(lim / 4)) (lim / 4 - 1))) :: out
  return out

def genBranches (m : Mode) : Gen Unit := do
  let r := count m 4
  -- ADR: a byte displacement in [-2^20, 2^20).
  for t in localTargets ++ externTargets ++ [lit 0, lit 1, lit 1048575, lit (-1048576),
      lit 1048576, lit (-1048577), lit 3] do
    let d ← liftG reg
    emit "pc-relative (adr, adrp)" fun i => ⟨.W64, .ADR (rz .W64 d) (t i)⟩
  for _ in [0:count m 10] do
    let v ← liftG (between (-1048576) 1048575)
    emit' "pc-relative (adr, adrp)" ⟨.W64, .ADR (rz .W64 (← liftG reg)) (ci v)⟩
  -- ADRP: symbols only (GNU `as` refuses integer targets, "bad expression"; the decoder's
  -- literal page displacements are not printed, step 15.2's `instrIssues`).
  for t in [lbl .self, lbl .next, lblPlus .next 4096, lbl .ext, lblPlus .ext 4096, lblPlus .ext 5,
      lblPlus .ext2 (-4100)] do
    let d ← liftG reg
    emit "pc-relative (adr, adrp)" fun i => ⟨.W64, .ADRP (rz .W64 d) (t i)⟩
    let d ← liftG reg
    emit "pc-relative (adr, adrp)" fun i => ⟨.W64, .ADRP (rz .W64 d) (.pg_hi21 (t i))⟩
  -- B and BL: imm26.
  for t in localTargets ++ externTargets ++ (← liftG (litTargets 27 r)) do
    emit "unconditional branch (immediate)" fun i => ⟨.W64, .B (t i)⟩
    emit "unconditional branch (immediate)" fun i => ⟨.W64, .BL (t i)⟩
  -- B.cond: imm19, every condition.
  for c in conds do
    for t in localTargets.take 2 ++ externTargets.take 1 ++ [lit (2 ^ 20 - 4), lit (-2 ^ 20)] do
      emit "conditional branch (immediate)" fun i => ⟨.W64, .B_cond c (t i)⟩
  for t in (← liftG (litTargets 20 r)) do
    let c ← liftG (pick conds)
    emit "conditional branch (immediate)" fun i => ⟨.W64, .B_cond c (t i)⟩
  -- CBZ/CBNZ: imm19.
  for w in widths do
    for t in localTargets ++ externTargets ++ (← liftG (litTargets 20 r)) do
      let n ← liftG reg
      emit "compare and branch" fun i => ⟨w, .CBZ (rz w n) (t i)⟩
      let n ← liftG reg
      emit "compare and branch" fun i => ⟨w, .CBNZ (rz w n) (t i)⟩
  -- TBZ/TBNZ: every bit, and one past the width; imm14.
  for w in widths do
    for b in List.range (bits w + 1) do
      let t ← liftG (pick (localTargets ++ externTargets ++ [lit 8, lit (-32768), lit 32764]))
      let n ← liftG reg
      emit "test and branch" fun i => ⟨w, .TBZ (rz w n) b (t i)⟩
      let n ← liftG reg
      emit "test and branch" fun i => ⟨w, .TBNZ (rz w n) b (t i)⟩
    for t in (← liftG (litTargets 15 r)) do
      emit "test and branch" fun i => ⟨w, .TBZ (rz w 3) 1 (t i)⟩
  -- Register branches, every register.
  for n in List.range 32 do
    emit' "unconditional branch (register)" ⟨.W64, .BR (rz .W64 n)⟩
    emit' "unconditional branch (register)" ⟨.W64, .BLR (rz .W64 n)⟩
    emit' "unconditional branch (register)" ⟨.W64, .RET (rz .W64 n)⟩
    emit' "system register move" ⟨.W64, .MRS (rz .W64 n) .TPIDR_EL0⟩
  emit' "unconditional branch (register)" ⟨.W64, .RETA .A⟩
  emit' "unconditional branch (register)" ⟨.W64, .RETA .B⟩
  -- Hints and exceptions.
  for i in [(⟨.W64, .NOP⟩ : Instr), ⟨.W32, .NOP⟩, ⟨.W64, .BTI .C⟩, ⟨.W64, .BTI .J⟩, ⟨.W64, .BTI .JC⟩,
      ⟨.W64, .PACISP .A⟩, ⟨.W64, .PACISP .B⟩, ⟨.W64, .AUTISP .A⟩, ⟨.W64, .AUTISP .B⟩] do
    emit' "hints" i
  for v in [0, 1, 65535, 65536] do
    emit' "exception generation" ⟨.W64, .BRK v⟩
    emit' "exception generation" ⟨.W64, .UDF v⟩
  for _ in [0:count m 8] do
    emit' "exception generation" ⟨.W64, .BRK (← liftG (below 65536))⟩
    emit' "exception generation" ⟨.W64, .UDF (← liftG (below 65536))⟩

/-- Forms outside milestone 15's set (the checker says `unsupported`), most of which GNU `as`
accepts. -/
def genUnsupported : Gen Unit := do
  let cls := "outside milestone 15"
  emit' cls ⟨.W64, .LDR .X0 (.lit (.addr ⟨"ext"⟩))⟩
  emit' cls ⟨.W32, .LDR .W0 (.lit (.addr ⟨"ext"⟩))⟩
  emit' cls ⟨.W64, .LDR .X0 (.lit (.pool ⟨ci 5⟩))⟩
  emit' cls ⟨.W64, .LDRSW .X0 (.lit (.addr ⟨"ext"⟩))⟩
  emit' cls ⟨.W64, .ADRP .X0 (.pg_hi21 (.sym .got "ext"))⟩
  emit' cls ⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.lo12 (.sym .got "ext"), none⟩⟩)⟩
  emit' cls ⟨.W64, .ADRP .X0 (.pg_hi21 (.sym .gottprel "ext"))⟩
  emit' cls ⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.lo12 (.sym .gottprel "ext"), none⟩⟩)⟩
  emit' cls ⟨.W64, .ADRP .X0 (.pg_hi21 (.sym .tlsdesc "ext"))⟩
  emit' cls ⟨.W64, .ADD_e .X0 .X0 (.imm ⟨.lo12 (.sym .tlsdesc "ext"), .S0⟩)⟩
  emit' cls ⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.hi12 (.sym .tprel "ext"), .S12⟩)⟩
  emit' cls ⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.lo12 (.sym .tprel "ext"), .S0⟩)⟩
  emit' cls ⟨.W64, .BLR_tlsdesc "ext" .X1⟩
  emit' cls ⟨.W64, .B (.add (ci 4) (ci 4))⟩
  emit' cls ⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.label "ext", .S0⟩)⟩

/-- Every sample, in a fixed order, from the seed. -/
def samples (m : Mode) (seed : Nat) : Array Sample :=
  let gen : Gen Unit := do
    genAddSubImm m; genAddSubExt m; genAddSubShift m; genCarry m; genLogicalImm m
    genLogicalShift m; genMoveWide m; genBitfield m; genExtract m; genDataProc m; genCond m
    genLoadStore m; genBranches m; genUnsupported
  ((gen.run #[]).run (UInt64.ofNat seed)).1.2

/-- The feature-gated samples: `as` needs `.arch_extension pauth` for them. -/
def gated : List Instr := [⟨.W64, .RETA .A⟩, ⟨.W64, .RETA .B⟩]

/-- Every feature. -/
def allFeatures : FeatureSet := [.pauth]

/-- A sample at index `k`: its class, instruction, text, and the checker's verdict. -/
structure Inst where
  k : Nat
  cls : String
  instr : Instr
  text : String
  check : Except InstrCheckError (Fragment RelocKind)

def insts (m : Mode) (seed : Nat) : Array Inst :=
  (samples m seed).mapIdx fun k s =>
    let i := s.instr k
    -- One line: `.tlsdesccall sym` and its `blr` are separated by `;`.
    let text := "; ".intercalate ((s.spelling.getD (Print.instr i)).splitOn "\n")
    { k, cls := s.cls, instr := i, text, check := checkInstr allFeatures i }

def Inst.accepted (i : Inst) : Bool := i.check matches .ok _

/-! ## Files -/

/-- The header of `cases.s` and `refused.s`: two lines. -/
def header : String := ".arch_extension pauth\n.text\n"

def gen (m : Mode) (seed : Nat) (dir : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll dir
  let is := insts m seed
  -- Every sample has its label, so that the labels the instances name exist; refused samples
  -- leave theirs empty.
  let mut s := header
  let mut r := header
  for i in is do
    s := s ++ s!"i_{i.k}:\n"
    if i.accepted then s := s ++ s!"\t{i.text} // i_{i.k}\n"
    else r := r ++ s!"\t{i.text} // i_{i.k}\n"
  s := s ++ s!"i_{is.size}:\ni_end:\n"
  IO.FS.writeFile (dir / "cases.s") s
  IO.FS.writeFile (dir / "refused.s") r
  -- The instances with a fixup against an external symbol, linked by GNU `ld` with the two
  -- symbols defined (global, so `as` leaves the relocations to `ld`) in their middle.
  let ext := is.filter fun i => match i.check with
    | .ok f => f.fixups.any fun x => x.symbol = "ext" || x.symbol = "ext2"
    | .error _ => false
  let half := ext.size / 2
  let mut l := header ++ ".globl ext\n.globl ext2\nl_start:\n"
  for (i, j) in ext.zipIdx do
    if j = half then l := l ++ "\t.balign 16\next:\n" ++ String.join (List.replicate 16 "\tnop\n") ++
      "ext2:\n" ++ String.join (List.replicate 16 "\tnop\n")
    l := l ++ s!"i_{i.k}:\n\t{i.text} // i_{i.k}\n"
  IO.FS.writeFile (dir / "link.s") l
  IO.FS.writeFile (dir / "gated.s") (".text\n" ++ String.join (gated.map (s!"\t{Print.instr ·}\n")))
  let nAcc := (is.filter (·.accepted)).size
  IO.println s!"a64-encoding-oracle: {is.size} samples: {nAcc} accepted, {is.size - nAcc} refused; {gated.length} feature-gated"
  let mut fail : UInt32 := 0
  for g in gated do
    match checkInstr [] g with
    | .error (.featureDisabled _) => pure ()
    | _ => IO.eprintln s!"FAIL: the checker accepts {Print.instr g} without its feature"; fail := 1
    unless (checkInstr allFeatures g) matches .ok _ do
      IO.eprintln s!"FAIL: the checker refuses {Print.instr g} with every feature"; fail := 1
  return fail

/-! ## Reading the tools' output -/

def parseHex (s : String) : Option Nat :=
  let s := if s.startsWith "0x" then (s.drop 2).toString else s
  if s.isEmpty then none else
  s.foldl (fun acc c => do
    let a ← acc
    let d ← if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
      else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none
    return a * 16 + d) (some 0)

def words (s : String) : List String :=
  (s.splitOn " ").flatMap (·.splitOn "\t") |>.filter (· ≠ "")

/-- `nm` output: label name ↦ address. -/
def parseSyms (s : String) : Std.HashMap String Nat := Id.run do
  let mut m : Std.HashMap String Nat := {}
  for line in s.splitOn "\n" do
    match words line with
    | [a, _, n] => if let some v := parseHex a then m := m.insert n v
    | _ => pure ()
  return m

structure Reloc where
  offset : Nat
  type : String
  sym : String
  addend : Int
  deriving Repr, BEq

/-- `readelf -rW` output. -/
def parseRelocs (s : String) : Array Reloc := Id.run do
  let mut out := #[]
  for line in s.splitOn "\n" do
    match words line with
    | off :: _ :: ty :: _ :: sym :: sign :: add :: _ =>
      if ty.startsWith "R_AARCH64" then
        if let (some o, some a) := (parseHex off, parseHex add) then
          out := out.push { offset := o, type := ty, sym, addend := if sign = "-" then -(a : Int) else a }
    | _ => pure ()
  return out

def allKinds : List RelocKind := [.call26, .jump26, .condbr19, .tstbr14, .adrPrelLo21,
  .adrPrelPgHi21, .addAbsLo12Nc, .ldst8AbsLo12Nc, .ldst16AbsLo12Nc, .ldst32AbsLo12Nc,
  .ldst64AbsLo12Nc, .abs64, .abs32, .prel32, .prel64]

def kindOfElf (s : String) : Option RelocKind := allKinds.find? (·.elfName == s)

/-- The kinds GNU `as` resolves itself against a label of the same section: the branches and
`adr`. `adrp` and `:lo12:` keep their relocation (against the section symbol). -/
def asResolves : RelocKind → Bool
  | .call26 | .jump26 | .condbr19 | .tstbr14 | .adrPrelLo21 => true
  | _ => false

def hex8 (n : Nat) : String :=
  let h := hexDigits n
  String.ofList (List.replicate (8 - h.length) '0') ++ h

def hexWord (bs : List UInt8) : String := s!"0x{hex8 (readLe bs)}"

/-! ## The decoder check (step 15.4)

`decoder?` is the decoder and `normalise` of `AArch64Asm.Decode` (step 15.4): `decode` of a
fully resolved word, and `normalise L pc i` of the sample (its targets resolved with the labels
at `L`, at address `pc`). Until that step lands it is `none`, and `compare` says the check did
not run. To wire it up: import `AArch64Asm.Decode` and set
`decoder? := some ⟨AArch64Asm.Decode.decode, AArch64Asm.Decode.normalise⟩` (adapting the
arguments to their final signatures). -/

structure Decoder where
  decode : UInt32 → Option Instr
  normalise : (Kraken.Label → Option Int) → Int → Instr → Option Instr

def decoder? : Option Decoder := none

/-! ## Compare -/

/-- Where the external symbols are placed for the full resolution: far away (but in reach of
`adrp`, `b`, `bl`, and aligned for every `:lo12:` access) and close to the instance (in reach of
every field). -/
def placements (pc : Int) : List (Kraken.Label → Option Int) :=
  [fun s => if s = "ext2" then some 0x80040 else some 0x80000,
   fun s => if s = "ext2" then some (pc / 16 * 16 + 0x80) else some (pc / 16 * 16 + 0x40)]

def compare (m : Mode) (seed : Nat) (dir : System.FilePath) : IO UInt32 := do
  let text ← IO.FS.readBinFile (dir / "text.bin")
  let syms := parseSyms (← IO.FS.readFile (dir / "syms.txt"))
  let relocs := parseRelocs (← IO.FS.readFile (dir / "relocs.txt"))
  let relocAt : Std.HashMap Nat (List Reloc) :=
    relocs.foldl (fun acc r => acc.insert r.offset ((acc.getD r.offset []) ++ [r])) {}
  let L : Kraken.Label → Option Int := fun s => (syms.get? s).map Int.ofNat
  let all := insts m seed
  let is := all.filter (·.accepted)
  let mut ours := header
  let mut failures : Array String := #[]
  let mut exact := 0
  let mut decoded := 0
  let mut localOnly := 0
  let mut seen : Nat := 0
  for i in all do
    let fail (msg : String) := s!"[i_{i.k}] {i.text} ({i.cls}): {msg}"
    -- Every label, in `cases.s`'s order, so that objdump names the same ones.
    let .ok f := i.check | ours := ours ++ s!"i_{i.k}:\n"; continue
    let some pc := syms.get? s!"i_{i.k}" | failures := failures.push (fail "no label"); continue
    let asBytes := (text.extract pc (pc + 4)).data.toList
    let asRel := relocAt.getD pc []
    seen := seen + asRel.length
    -- Resolve what `as` resolves; the rest are relocations, a local label's against `.text`.
    let local_ := f.fixups.filter fun x => asResolves x.kind && (L x.symbol).isSome
    let extern := f.fixups.filter fun x => !(asResolves x.kind && (L x.symbol).isSome)
    let key (x : Fixup RelocKind) : Reloc :=
      match L x.symbol with
      | some a => { offset := pc + x.offset, type := x.kind.elfName, sym := ".text", addend := a + x.addend }
      | none => { offset := pc + x.offset, type := x.kind.elfName, sym := x.symbol, addend := x.addend }
    let oursRel := extern.map key
    ours := ours ++ s!"i_{i.k}:\n"
    match ({ f with fixups := local_ } : Fragment RelocKind).resolve L pc with
    | .error e => failures := failures.push (fail s!"resolve failed: {e}")
    | .ok bs =>
      ours := ours ++ s!"\t.inst {hexWord bs}\n" ++ String.join (oursRel.map fun r =>
        s!"\t.reloc i_{i.k}, {r.type}, {r.sym}{if r.addend < 0 then "" else "+"}{r.addend}\n")
      if bs.length ≠ 4 || asBytes.length ≠ 4 then
        failures := failures.push (fail s!"not one word: ours {bs.length} bytes, as's {asBytes.length}")
      else if bs != asBytes then
        failures := failures.push (fail s!"words differ: ours {hexWord bs}, as {hexWord asBytes}")
      else if oursRel != asRel then
        failures := failures.push (fail s!"relocations differ: ours {repr oursRel}, as {repr asRel}")
      else exact := exact + 1
      -- Fully resolved, both ways: our fragment, and `as`'s word with its relocations.
      let asFix := asRel.filterMap fun r => (kindOfElf r.type).map fun kind =>
        ({ offset := r.offset - pc, kind, symbol := r.sym, addend := r.addend } : Fixup RelocKind)
      if asFix.length ≠ asRel.length then
        failures := failures.push (fail s!"unknown relocation types: {repr asRel}")
      let mut resolved := false
      for P in placements pc do
        let L' : Kraken.Label → Option Int := fun s =>
          if s = ".text" then some 0 else (L s).orElse fun _ => P s
        match f.resolve L' pc, ({ bytes := asBytes, fixups := asFix } : Fragment RelocKind).resolve L' pc with
        | .ok o, .ok t =>
          resolved := true
          if o != t then
            failures := failures.push (fail s!"resolved words differ: ours {hexWord o}, as {hexWord t}")
          if let some d := decoder? then
            match d.normalise L' pc i.instr with
            | none => failures := failures.push (fail "normalise failed")
            | some n =>
              for (who, w) in [("our", o), ("as's", t)] do
                if d.decode (UInt32.ofNat (readLe w)) != some n then
                  failures := failures.push (fail s!"{who} resolved word {hexWord w} does not decode to normalise")
              decoded := decoded + 1
        | .error _, .error _ => pure ()
        | .ok _, .error e => failures := failures.push (fail s!"as's relocations don't resolve where ours do: {e}")
        | .error e, .ok _ => failures := failures.push (fail s!"our fixups don't resolve where as's do: {e}")
      -- A `:lo12:` load or store of a local label at an address the access size does not
      -- divide resolves neither way, wherever the external symbols are.
      if !resolved then
        if f.fixups.all (L ·.symbol |>.isSome) then localOnly := localOnly + 1
        else failures := failures.push (fail "no symbol placement resolves the fixups")
  if seen ≠ relocs.size then
    failures := failures.push s!"{relocs.size - seen} relocations at no instance"
  IO.FS.writeFile (dir / "ours.s") (ours ++ s!"i_{all.size}:\ni_end:\n")
  for f in failures.toList.take 50 do IO.eprintln s!"FAIL {f}"
  IO.println s!"a64-encoding-oracle: {is.size} accepted instances: {exact} identical (word and relocations), {failures.size} failures; {localOnly} resolve at no placement on either side (a local :lo12: target the access size does not divide)"
  match decoder? with
  | some _ => IO.println s!"a64-encoding-oracle: decoder: {decoded} resolved instances decode to normalise"
  | none => IO.println "a64-encoding-oracle: decoder check not run (AArch64Asm.Decode, step 15.4, is not wired up)"
  return if failures.isEmpty then 0 else 1

/-! ## Link

`link.s` (the instances with a fixup against `ext` or `ext2`) assembled and linked by GNU `ld`
(`link.bin`, the linked `.text`; `link-syms.txt`, `nm`): each word must equal our fragment
resolved at the linked addresses. This checks every instruction relocation kind's field
(`RelocKind.apply`) against `ld`, independently of our own code. -/

def link (m : Mode) (seed : Nat) (dir : System.FilePath) : IO UInt32 := do
  let text ← IO.FS.readBinFile (dir / "link.bin")
  let syms := parseSyms (← IO.FS.readFile (dir / "link-syms.txt"))
  let L : Kraken.Label → Option Int := fun s => (syms.get? s).map Int.ofNat
  let some base := syms.get? "l_start" | IO.eprintln "FAIL: no l_start in the linked object"; return 1
  let mut failures : Array String := #[]
  let mut n := 0
  let mut kinds : Std.HashSet String := {}
  for i in insts m seed do
    let .ok f := i.check | continue
    unless f.fixups.any (fun x => x.symbol = "ext" || x.symbol = "ext2") do continue
    n := n + 1
    for x in f.fixups do kinds := kinds.insert x.kind.elfName
    let fail (msg : String) := s!"[i_{i.k}] {i.text} ({i.cls}): {msg}"
    let some pc := syms.get? s!"i_{i.k}" | failures := failures.push (fail "no label"); continue
    let ldBytes := (text.extract (pc - base) (pc - base + 4)).data.toList
    match f.resolve L pc with
    | .error e => failures := failures.push (fail s!"resolve failed where ld's link succeeded: {e}")
    | .ok o =>
      if o != ldBytes then
        failures := failures.push (fail s!"linked words differ: ours {hexWord o}, ld {hexWord ldBytes}")
  for f in failures.toList.take 50 do IO.eprintln s!"FAIL {f}"
  IO.println s!"a64-encoding-oracle: {n} instances linked by ld: {n - failures.size} resolve to ld's words, {failures.size} failures; kinds {kinds.toList.mergeSort (· ≤ ·)}"
  return if failures.isEmpty then 0 else 1

/-! ## Text -/

/-- `objdump -drz --no-show-raw-insn -w` output: address ↦ the instruction lines there (text,
with the relocations `-w` puts on the same line). -/
def parseObjdump (path : System.FilePath) : IO (Std.HashMap Nat (Array String)) := do
  let mut out : Std.HashMap Nat (Array String) := {}
  for line in (← IO.FS.readFile path).splitOn "\n" do
    match line.splitOn ":\t" with
    | a :: rest =>
      if !rest.isEmpty && a.startsWith " " then
        if let some addr := parseHex a.trimAscii.toString then
          out := out.insert addr ((out.getD addr #[]).push (":\t".intercalate rest))
    | [] => pure ()
  return out

def textCheck (m : Mode) (seed : Nat) (dir : System.FilePath) : IO UInt32 := do
  let syms := parseSyms (← IO.FS.readFile (dir / "syms.txt"))
  let dAs ← parseObjdump (dir / "dis_as.txt")
  let dOurs ← parseObjdump (dir / "dis_ours.txt")
  let is := (insts m seed).filter (·.accepted)
  let mut failures : Array String := #[]
  for i in is do
    let fail (msg : String) := s!"[i_{i.k}] {i.text} ({i.cls}): {msg}"
    let some pc := syms.get? s!"i_{i.k}" | failures := failures.push (fail "no label"); continue
    let a := dAs.getD pc #[]
    let o := dOurs.getD pc #[]
    if a.size ≠ 1 || o.size ≠ 1 then
      failures := failures.push (fail s!"objdump shows {a.size} (as) and {o.size} (ours) instructions: {a} / {o}")
    else if (a[0]!.splitOn "undefined").length > 1 || (a[0]!.splitOn ".inst").length > 1 then
      failures := failures.push (fail s!"objdump can't decode as's word: {a[0]!}")
    else if a[0]! != o[0]! then
      failures := failures.push (fail s!"objdump shows '{o[0]!}' for ours, '{a[0]!}' for as")
  for f in failures.toList.take 50 do IO.eprintln s!"FAIL {f}"
  IO.println s!"a64-encoding-oracle: objdump agrees on {is.size - failures.size} of {is.size} instances, {failures.size} failures"
  return if failures.isEmpty then 0 else 1

/-! ## Refusals -/

/-- The line numbers of `as`'s messages about `file` (`file:N: Error: …`, `file:N: Warning: …`). -/
def messageLines (file err : String) : Std.HashSet Nat :=
  (err.splitOn "\n").foldl (fun acc l =>
    match l.splitOn ":" with
    | f :: n :: _ => if f.endsWith file then (n.toNat?.map acc.insert).getD acc else acc
    | _ => acc) {}

def refusedInsts (m : Mode) (seed : Nat) : Array Inst := (insts m seed).filter (!·.accepted)

/-- The line of `refused.s` that holds refused sample `j` (after the two-line header). -/
def refusedLine (j : Nat) : Nat := j + 3

def split (m : Mode) (seed : Nat) (dir : System.FilePath) : IO UInt32 := do
  let bad := messageLines "refused.s" (← IO.FS.readFile (dir / "refused.err"))
  let mut s := header
  for (i, j) in (refusedInsts m seed).zipIdx do
    unless bad.contains (refusedLine j) do s := s ++ s!"r_{j}:\n\t{i.text} // i_{i.k}\n"
  s := s ++ "r_end:\n"
  IO.FS.writeFile (dir / "refused-ok.s") s
  return 0

/-- The unscaled (or, for `prfm`, `prfum`) mnemonic of a load or store. -/
def unscaledMnemonic (mn : String) : String :=
  if mn = "prfm" then "prfum" else (mn.take 2).toString ++ "u" ++ (mn.drop 2).toString

/-- The mnemonic of Kraken's printing. -/
def mnemonicOf (i : Instr) : String := ((Print.instr i).splitOn " ").headD ""

/-- Why the checker refuses a form GNU `as` accepts, and the mnemonics `objdump` may show for
the word `as` assembles (empty: any). Each entry is a documented refusal
(`docs/ASM-aarch64.md`): `as` would silently assemble a different instruction, or the form is
outside milestone 15. -/
def expectedRefusal (i : Instr) (e : InstrCheckError) : Option (String × List String) :=
  match e, i with
  | .unencodable (.unscaledOffset mn _ _), _ =>
    some ("an unscaled offset: as assembles the unscaled form (write ldur/stur)", [unscaledMnemonic mn])
  | .unencodable (.immOutOfRange _ v _ _), ⟨_, .ADD_e ..⟩ =>
    some (if v < 0 then "a negative immediate: as assembles sub" else "an immediate above 4095: as shifts it (lsl #12)",
      if v < 0 then ["sub"] else ["add", "mov"])
  | .unencodable (.immOutOfRange _ v _ _), ⟨_, .ADDS_e ..⟩ =>
    some (if v < 0 then "a negative immediate: as assembles subs" else "an immediate above 4095: as shifts it (lsl #12)",
      if v < 0 then ["subs", "cmp"] else ["adds", "cmn"])
  | .unencodable (.immOutOfRange _ v _ _), ⟨_, .SUB_e ..⟩ =>
    some (if v < 0 then "a negative immediate: as assembles add" else "an immediate above 4095: as shifts it (lsl #12)",
      if v < 0 then ["add", "mov"] else ["sub"])
  | .unencodable (.immOutOfRange _ v _ _), ⟨_, .SUBS_e ..⟩ =>
    some (if v < 0 then "a negative immediate: as assembles adds" else "an immediate above 4095: as shifts it (lsl #12)",
      if v < 0 then ["adds", "cmn"] else ["subs", "cmp"])
  | .unencodable (.invalidOperands _), ⟨_, .ADD_e _ _ (.ext _)⟩ =>
    some ("an extended register of the wrong width: as silently uses the other width", ["add"])
  | .unencodable (.invalidOperands _), ⟨_, .ADDS_e _ _ (.ext _)⟩ =>
    some ("an extended register of the wrong width: as silently uses the other width", ["adds", "cmn"])
  | .unencodable (.invalidOperands _), ⟨_, .SUB_e _ _ (.ext _)⟩ =>
    some ("an extended register of the wrong width: as silently uses the other width", ["sub"])
  | .unencodable (.invalidOperands _), ⟨_, .SUBS_e _ _ (.ext _)⟩ =>
    some ("an extended register of the wrong width: as silently uses the other width", ["subs", "cmp"])
  | .unsupported (.unsupportedExpr (.lo12 _)), ⟨_, .ADD_e _ _ (.imm ⟨_, .S12⟩)⟩ =>
    some (":lo12: with lsl #12: as relocates the unshifted field (ADD_ABS_LO12_NC)", ["add"])
  | .unencodable (.immOutOfRange _ v _ _), ⟨.W32, .AND_i ..⟩
  | .unencodable (.immOutOfRange _ v _ _), ⟨.W32, .ANDS_i ..⟩
  | .unencodable (.immOutOfRange _ v _ _), ⟨.W32, .ORR_i ..⟩
  | .unencodable (.immOutOfRange _ v _ _), ⟨.W32, .EOR_i ..⟩ =>
    if v < 0 then
      some ("a 32-bit logical immediate below -2^31: as takes its low 32 bits (the encoder takes [-2^31, 2^32) only)",
        ["and", "ands", "tst", "orr", "mov", "eor"])
    else none
  | .unsupported (.unsupportedExpr e), ⟨_, .B _⟩ | .unsupported (.unsupportedExpr e), ⟨_, .BL _⟩ =>
    if (lin e).map (·.2.isEmpty) == some true then
      some ("an integer expression as a branch target: Kraken reads it as absolute, as as relative", [mnemonicOf i])
    else none
  | .unsupported (.unsupportedExpr (.sym ..)), _ =>
    some ("a relocation modifier (milestones 16 and 20)", [])
  | .unsupported (.unsupported _), ⟨_, .LDR _ (.lit _)⟩ | .unsupported (.unsupported _), ⟨_, .LDRSW _ (.lit _)⟩ =>
    some ("a literal load (decision D6)", ["ldr", "ldrsw"])
  | .unsupported (.unsupported _), ⟨_, .BLR_tlsdesc ..⟩ => some ("TLS descriptors (milestone 20)", ["blr"])
  | .unsupported (.unsupportedExpr (.pg_hi21 (.sym ..))), _ | .unsupported (.unsupportedExpr (.lo12 (.sym ..))), _
  | .unsupported (.unsupportedExpr (.hi12 (.sym ..))), _ =>
    some ("a relocation modifier (milestones 16 and 20)", [])
  | _, _ => none

/-- The first word of an `objdump` instruction text (its mnemonic). -/
def mnemonic (t : String) : String := ((t.splitOn "\t").headD "").trimAscii.toString

def refusals (m : Mode) (seed : Nat) (dir : System.FilePath) : IO UInt32 := do
  let bad := messageLines "refused.s" (← IO.FS.readFile (dir / "refused.err"))
  let syms := parseSyms (← IO.FS.readFile (dir / "refused-syms.txt"))
  let dis ← parseObjdump (dir / "dis_refused.txt")
  let mut failures : Array String := #[]
  let mut rejected := 0
  let mut rules : Std.HashMap String Nat := {}
  -- Per class: accepted by the checker; refused, and rejected by `as`; refused, accepted by `as`.
  let mut table : Std.HashMap String (Nat × Nat × Nat) := {}
  let mut order : Array String := #[]
  for i in insts m seed do
    unless table.contains i.cls do
      order := order.push i.cls; table := table.insert i.cls (0, 0, 0)
    if i.accepted then
      let (a, r, o) := table.getD i.cls (0, 0, 0)
      table := table.insert i.cls (a + 1, r, o)
  for (i, j) in (refusedInsts m seed).zipIdx do
    let .error e := i.check | continue
    let (a, r, o) := table.getD i.cls (0, 0, 0)
    if bad.contains (refusedLine j) then
      rejected := rejected + 1; table := table.insert i.cls (a, r + 1, o); continue
    table := table.insert i.cls (a, r, o + 1)
    let fail (msg : String) := s!"[i_{i.k}] {i.text} ({i.cls}): {msg}"
    let shown := match syms.get? s!"r_{j}" with
      | some a => (dis.getD a #[]).toList
      | none => []
    match expectedRefusal i.instr e with
    | none => failures := failures.push (fail s!"a gap: the checker refuses it ({e}), GNU as accepts it as {shown}")
    | some (why, mns) =>
      if !mns.isEmpty && !(shown.any fun t => mns.contains (mnemonic t)) then
        failures := failures.push (fail s!"refused ({why}), but as assembles {shown}, not {mns}")
      else rules := rules.insert why (rules.getD why 0 + 1)
  let total := (refusedInsts m seed).size
  IO.println s!"a64-encoding-oracle: {total} refused samples: as rejects {rejected}, accepts {total - rejected}"
  for (why, n) in rules.toList.mergeSort (fun a b => a.1 ≤ b.1) do IO.println s!"  {n}: {why}"
  IO.println "a64-encoding-oracle: per class: accepted (bytes compared); refused, as rejects; refused, as accepts (documented)"
  for c in order do
    let (a, r, o) := table.getD c (0, 0, 0)
    IO.println s!"  {c}: {a}; {r}; {o}"
  for f in failures.toList.take 50 do IO.eprintln s!"FAIL {f}"
  if !failures.isEmpty then IO.println s!"a64-encoding-oracle: {failures.size} unexplained refusals"
  return if failures.isEmpty then 0 else 1

/-! ## The printer's rules (step 15.2)

`AArch64Asm.AArch64.instrIssues` says which instructions Kraken's printer renders as GNU `as`
reads them. `issues` runs it on every sample: no accepted sample's word may differ from `as`'s
(checked by `compare`), so an issue on one is a form the full checker refuses although it would
print and encode faithfully (listed, by reason); and every refused sample that `as` accepts
as something other than what Kraken means is one the printer's rules must refuse, unless the
encoder already does (both refuse it: the check holds by construction). -/

def issueText : VerifiedAsm.FormIssue → String
  | .arch w => w
  | e => reprStr e

/-- The accepted forms the printer's rules refuse, known: `prfm` with a `:lo12:` offset, which
GNU `as` assembles to the encoder's word with `LDST64_ABS_LO12_NC` (the oracle checks it), but
which `instrIssues` takes only in single loads and stores. -/
def printerOnly (i : Instr) : Bool :=
  match i with
  | ⟨_, .PRFM _ { off := .imm { imm := .lo12 _, index := none }, .. }⟩ => true
  | _ => false

def issues (m : Mode) (seed : Nat) : IO UInt32 := do
  let mut byIssue : Std.HashMap String (Nat × String) := {}
  let mut clean := 0
  let mut failures : Array String := #[]
  let all := insts m seed
  for i in all do
    let iss := AArch64Asm.AArch64.instrIssues i.instr
    if !i.accepted then continue
    if iss.isEmpty then clean := clean + 1; continue
    unless printerOnly i.instr do
      failures := failures.push s!"[i_{i.k}] {i.text} ({i.cls}): encodes as GNU as does, but instrIssues gives {iss.map issueText}"
    for x in iss do
      let t := issueText x
      let (n, ex) := byIssue.getD t (0, i.text)
      byIssue := byIssue.insert t (n + 1, ex)
  let acc := (all.filter (·.accepted)).size
  IO.println s!"a64-encoding-oracle: instrIssues: {clean} of the {acc} accepted samples print faithfully; refused by the printer's rules only:"
  for (t, n, ex) in byIssue.toList.mergeSort (fun a b => a.1 ≤ b.1) do
    IO.println s!"  {n}: {t} (e.g. {ex})"
  for f in failures.toList.take 50 do IO.eprintln s!"FAIL {f}"
  return if failures.isEmpty then 0 else 1

/-- Counts per class: accepted, refused. -/
def stats (m : Mode) (seed : Nat) : IO UInt32 := do
  let mut t : Std.HashMap String (Nat × Nat) := {}
  let mut order : Array String := #[]
  for i in insts m seed do
    unless t.contains i.cls do order := order.push i.cls
    let (a, r) := t.getD i.cls (0, 0)
    t := t.insert i.cls (if i.accepted then (a + 1, r) else (a, r + 1))
  IO.println "class: accepted, refused"
  for c in order do
    let (a, r) := t.getD c (0, 0)
    IO.println s!"  {c}: {a}, {r}"
  return 0

end A64Oracle

open A64Oracle in
def main (args : List String) : IO UInt32 := do
  let run (f : Mode → Nat → System.FilePath → IO UInt32) (m seed dir : String) : IO UInt32 :=
    match parseMode m, seed.toNat? with
    | some m, some seed => f m seed dir
    | _, _ => do IO.eprintln "bad mode or seed"; return 2
  match args with
  | ["gen", m, seed, dir] => run gen m seed dir
  | ["compare", m, seed, dir] => run compare m seed dir
  | ["text", m, seed, dir] => run textCheck m seed dir
  | ["link", m, seed, dir] => run link m seed dir
  | ["split", m, seed, dir] => run split m seed dir
  | ["refusals", m, seed, dir] => run refusals m seed dir
  | ["issues", m, seed] => run (fun m s _ => issues m s) m seed "."
  | ["stats", m, seed] => run (fun m s _ => stats m s) m seed "."
  | _ =>
    IO.eprintln "usage: a64-encoding-oracle (gen|compare|link|text|split|refusals) (quick|large) SEED DIR\n       a64-encoding-oracle stats (quick|large) SEED"
    return 2
