/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Check
import AArch64Asm.Program.AArch64
import AArch64Asm.Decode.Normalise
import Kraken.AArch64.Print

/-!
# The AArch64 encoding oracle (`lake exe a64-encoding-oracle`)

Driven by `tests/aarch64/encoding-oracle.sh`, which runs GNU `as`, `ld`, `objcopy`, `nm`,
`readelf` and `objdump` for AArch64 (under their native names, `docs/AARCH64-TOOLCHAIN.md`).

The generator (`samples`) is independent of the encoder: for every encoding class of the Arm
ARM's A64 index that milestone 15 covers, the GOT and TLS forms (milestones 16 and 20), and the
ordered, exclusive and atomic accesses and the barriers (step 20.5's forms, `genAtomic`), it
produces instructions (Kraken `Instr`s) at every
operand boundary, on both sides of it, systematically and at random (seeded). Each sample is
printed with the repository's printer (`AArch64.printInstr`: Kraken's text, or the word of a
form GNU `as` refuses under `--fatal-warnings`), or with an explicit spelling (the
hexadecimal and negative spellings of logical immediates), and the checker
(`AArch64Asm.checkInstr`, every feature enabled) sorts it:

* **accepted** samples go to `cases.s`, each after its own label `i_<k>`: GNU `as` must accept
  every one, and its bytes and relocations must equal the encoder's `Fragment` (local branch
  and `adr` targets resolved at `as`'s addresses; `adrp` and `:lo12:` of a local label are a
  relocation against `.text`, as `as` leaves them), and `.text` must hold exactly those words.
  Both are then resolved in full, with the external symbols placed far and near and the GOT and
  TLS tables of `withLink L G T I D` supplied (`Placement`), and must give the same word,
  resolving exactly where the fields' ranges say (`expectResolves`); the instances with an
  external fixup and no TLS one (`Inst.linked`; the TLS link stage is step 20.12's), and far
  samples (`farSamples`), linked by GNU `ld`, must give our resolved words. With the
  decoder (step 15.4), every resolved word must decode to `normalise` of the sample.
* **refused** samples go to `refused.s`, one per line. Either `as` rejects the line too, or `as`
  accepts it, and then the sample must match `expectedRefusal`, which says why the checker
  refuses a form `as` accepts (it assembles another instruction: `ldr` with an unscaled offset
  is `ldur`, `add #-1` is `sub #1`; or the form is outside milestone 15), and which mnemonics
  `objdump` must show for `as`'s word. Anything else is a gap, and fails.
* **feature-gated** samples (`gated`: `retaa` and `retab`, and every form of the inventory that
  needs a feature, `Form.feature`, generated from `Form.all`):
  `as` must reject each without its feature's `.arch_extension`, the others given, and assemble
  it after that one alone to the checker's word with that feature alone (both after `.arch
  armv8-a`). Under every feature list (`featureLists`: every list of length 0 to 4 over the
  features, in every order and with repeats), the checker must refuse each gated form, and
  every accepted sample of step 20.5's forms, exactly when the list lacks the feature it needs
  (`neededFeature`, `gatingFailure`), and otherwise give the word it gives with every feature.
  And every word the decoder accepts, anywhere here (the accepted samples' words, the probes,
  the whole classes), must come back from the checker, one word and no fixup, under exactly
  the lists with the feature its reading needs, and be refused as `featureDisabled` under
  the others (`roundTripFailure`).
* **printed as their word**: the accepted samples `AArch64.printInstr` writes as `.inst`, with
  Kraken's text in a comment. `as` must warn of that text and, without `--fatal-warnings`,
  assemble it to that word.
* **CONSTRAINED UNPREDICTABLE** exclusives (`unpredictable`, by the Arm ARM's rules on the
  sample's registers, `exclOverlap`): `as` must warn of each and, without `--fatal-warnings`,
  give the word of the sample's own fields (`exclusiveWord`), which the decoder must refuse.
* **operand patterns**: every form of step 20.5 with register slots is sampled at every
  operand assignment of them (`slotAssignments`, `caspAssignments`: every equality pattern of
  its slots, each class at 0, ordinary even or odd, 30 or 31, and `casp`'s successor pairs as
  constraints on the classes), the probes' source too, at every value of each slot
  (`slotSample`), and `casp` at every sweep of `caspSweeps` (all 32 × 32 values of each pair with the
  other pair valid or `x30, xzr`, of both together, and every pair of invalid kinds, `pairKind`)
  at every base of `caspBases` (`x8` and `sp`), each required at each, and at every base. `gen` reads each sample's form (`Form.ofInstr`), pattern and slot values back
  from its operands and requires every form of the inventory (`Form.all`, independent of the
  generator), all its patterns, every value of each slot in an accepted sample (`slotValues`)
  and `casp`'s full sweeps, and requires the checker to accept exactly the samples whose
  operands `operandsValid` allows, and to refuse the others as `unencodable` under every
  feature list.
* **probe words** (`probeWords`): the single-bit mutants of every distinct accepted word of
  step 20.5's forms, every value of every field of each form (`Form.fields`), and of every pair
  of its fixed fields jointly, and every operand assignment of each form, the samples' own,
  crossed with every value of each fixed field, every joint corruption of its reserved
  register fields, and every pair of fixed fields jointly at the corner assignments (and, in
  large mode, the all-ordinary ones) (`assignmentProbes`); and the regression set (`regressionWords`,
  `regressionInstrs`), required among the probes and the samples. The decoder must refuse each forbidden by its fields
  (`byDesignRefusal`, checked in `gen`, with no tool), and read each legal by its fields (some
  form's fixed fields, `formsOf`, and no semantic refusal) as that form, also with no tool; of
  the others, each that `objdump -M
  no-aliases` calls undefined or aborts on (`maxCrashes`), and decode each it reads as one of
  the forms (`formMnemonics`) to one with its mnemonic, which `as` assembles back to the probe;
  inside the forms' encoding classes (`atomicClass`) `objdump` must read every other as a form.
* **whole classes**: every word of the barrier class (4096) and of the `casp` class (2 ^ 18),
  which the decoder must read as the Arm ARM says, checked in Lean (`exhaustiveFailures`).

Every instance is one 4-byte word, so `as`'s layout and ours are the same. The stages:

* `gen MODE SEED DIR` writes `cases.s`, `refused.s`, `gated-F.s` and `gated-F-on.s` for each
  feature `F` (with every other feature, and with `F` alone) with the words expected of the
  latter (`gated-F-on.bin`), `inst.s` and `inst-words.s` (the samples printed as their word:
  their comments' mnemonics and their words), `unpredictable.s`, `malformed.s`, `mutants.s`
  and `mutants-dec.s` (the mutants, and the decoder's readings of them), `link.s` and `link-args.txt` (`ld`'s arguments for the far samples), and fails (1) if
  the checker accepts a feature-gated sample without its feature or refuses a far sample.
* `compare MODE SEED DIR` reads `as`'s output for `cases.s` (`text.bin`, the `.text` bytes;
  `syms.txt`, `nm`; `relocs.txt`, `readelf -rW`), checks every accepted sample, and writes
  `ours.s`: our words as `.inst 0x…` (so that `as` maps them as code, `$x`) with our remaining
  fixups as `.reloc` directives.
* `link MODE SEED DIR` compares `ld`'s link of `link.s` (`link.bin`, `link-syms.txt`) with our
  fragments resolved at the linked addresses, the far samples included.
* `text MODE SEED DIR` compares `objdump -drz --no-show-raw-insn -w` of `as`'s object
  (`dis_as.txt`) and of `ours.s` assembled (`dis_ours.txt`), line by line: `objdump` prints the
  preferred aliases (`mov`, `cmp`, `lsl`, …), so the comparison is objdump against objdump.
  Each instance must disassemble to exactly one known instruction.
* `split MODE SEED DIR` reads `as`'s messages for `refused.s` (`refused.err`) and writes
  `refused-ok.s`, the lines `as` accepted, each after a label `r_<j>`.
* `refusals MODE SEED DIR` classifies the refused samples, with `objdump` of `refused-ok.s`
  assembled (`dis_refused.txt`), decodes `as`'s words for `unpredictable.s`
  (`unpredictable.bin`), and checks the decoder on the mutants against `objdump`
  (`mutants.dis`) and `as` (`mutants-dec.bin`).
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
  deriving Inhabited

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
      -- The spellings: Kraken's (the Int64 decimal: unsigned at 32 bits, negative from 2^63
      -- at 64), the other decimal one (negative at 32 bits from 2^31, unsigned at 64 bits from
      -- 2^63, written out since Kraken's Int64 can't print it; below those the two decimal
      -- spellings coincide and only one is emitted in large mode), and hexadecimal. Quick
      -- mode takes one, in turn.
      let base := logicI k w d n (ci v)
      let other : Option (Instr × Option String) :=
        if w == .W32 && v ≥ 2 ^ 31 then some (logicI k w d n (ci ((v : Int) - 2 ^ 32)), none)
        else if w == .W64 && v ≥ 2 ^ 63 then some (base, some (respell base s!"{v}"))
        else none
      let hex := (base, some (respell base s!"0x{hexDigits v}"))
      let forms : List (Instr × Option String) := [(base, none)] ++ other.toList ++ [hex]
      let forms := if m == .quick then [forms.getD (j % forms.length) (base, none)] else forms
      for (i, sp) in forms do emit cls (fun _ => i) sp
    -- Not bitmasks (zero, all ones), out of range, the signed endpoint, random values.
    -- At 32 bits, `2 ^ 32 + 1`: out of range, though its low bits are a bitmask.
    -- The signed endpoint `-2^(mb-1)` (a bitmask, in quick mode too), and one below it.
    for v in [0, -1, 2 ^ mb - 1, 5, 2 ^ mb, -(2 ^ (mb - 1)), -(2 ^ (mb - 1)) - 1] ++ (if mb = 32 then [2 ^ 32 + 1] else []) do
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
        -- Distinct from each other (even both 31, the zero register twice) and from the base.
        let r2 := if r1 = r2 then (r1 + 1) % 32 else r2
        let r2 := if r2 = b ∧ b ≠ 31 then (r2 + 1) % 32 else r2
        let r2 := if r2 = r1 then (r2 + 1) % 32 else r2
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
      emit' cls (mk 5 4 (immAddr 5 s ix))
    emit' cls (mk 0 1 ⟨rs .W64 2, .reg ⟨⟨.W64, rz .W64 3⟩, ⟨.UXTX, .E0⟩⟩⟩)
    emit cls fun i => mk 0 1 ⟨rs .W64 2, .imm ⟨.lo12 (lbl .ext i), none⟩⟩

/-! ### Branches, PC-relative addressing, system -/

def localTargets : List Tgt :=
  [lbl .self, lbl .next, lbl .prev, lbl .last, lblPlus .next 4, lblPlus .self (-8)]

def externTargets : List Tgt := [lbl .ext, lblPlus .ext 8, lblPlus .ext2 (-4)]

/-- Literal displacements at the ends of a signed `bits`-bit field of words (`imm26`, `imm19`,
`imm14`: bytes in `[-2^(bits+1), 2^(bits+1) - 4]`), one word inside them, out of range by one
word, misaligned, and random. -/
def litTargets (bits : Nat) (n : Nat) : G (List Tgt) := do
  let lim : Int := 2 ^ (bits + 1)
  let mut out := [lit 0, lit 4, lit (-4), lit (lim - 4), lit (lim - 8), lit (-lim), lit (-lim + 4),
    lit lim, lit (-lim - 4), lit 2]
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
  for t in localTargets ++ externTargets ++ (← liftG (litTargets 26 r)) do
    emit "unconditional branch (immediate)" fun i => ⟨.W64, .B (t i)⟩
    emit "unconditional branch (immediate)" fun i => ⟨.W64, .BL (t i)⟩
  -- B.cond: imm19, every condition.
  for c in conds do
    for t in localTargets.take 2 ++ externTargets.take 1 ++ [lit (2 ^ 20 - 4), lit (-2 ^ 20)] do
      emit "conditional branch (immediate)" fun i => ⟨.W64, .B_cond c (t i)⟩
  for t in (← liftG (litTargets 19 r)) do
    let c ← liftG (pick conds)
    emit "conditional branch (immediate)" fun i => ⟨.W64, .B_cond c (t i)⟩
  -- CBZ/CBNZ: imm19.
  for w in widths do
    for t in localTargets ++ externTargets ++ (← liftG (litTargets 19 r)) do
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
    for t in (← liftG (litTargets 14 r)) do
      emit "test and branch" fun i => ⟨w, .TBZ (rz w 3) 1 (t i)⟩
      emit "test and branch" fun i => ⟨w, .TBNZ (rz w 4) (bits w - 1) (t i)⟩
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

/-! ### The GOT forms (milestone 16) -/

/-- `:got:` (an `adrp` target) and `:got_lo12:` of a sample's label. -/
def gotPage (r : Ref) : Tgt := fun k => .pg_hi21 (.sym .got (r.label k))
def gotLo12 (r : Ref) : Tgt := fun k => .lo12 (.sym .got (r.label k))

/-- `adrp Xd, :got:s` and `ldr Xt, [Xn, :got_lo12:s]` (`ADR_GOT_PAGE`, `LD64_GOT_LO12_NC`) of
the global symbols `ext` and `ext2`, with random registers (not of local labels: `as` writes
their relocation against the section symbol plus an offset, and `ld` drops the offset, so the
slot would hold the section's start; the code-model checker refuses them); and the GOT modifier everywhere else
a `:lo12:` or an `adrp` target goes (GNU `as` assembles `:got_lo12:` in a store, a narrower or
signed load and `prfm` with `LD64_GOT_LO12_NC` all the same, scaled by 8: a documented
refusal), with an addend, and in the other operator. -/
def genGot (m : Mode) : Gen Unit := do
  let cls := "GOT (adrp, ldr)"
  let refs := [Ref.ext, .ext2]
  let ldr (t b : Nat) (e : ConstExpr) (ix : Option Index := none) : Instr :=
    ⟨.W64, .LDR (rz .W64 t) (.addr ⟨rs .W64 b, .imm ⟨e, ix⟩⟩)⟩
  for r in refs do
    let d ← liftG reg
    emit cls fun i => ⟨.W64, .ADRP (rz .W64 d) (gotPage r i)⟩
    let b ← liftG reg
    let t ← liftG reg
    emit cls fun i => ldr t b (gotLo12 r i)
  for _ in [0:count m 10] do
    let r ← liftG (pick refs)
    let d ← liftG reg
    emit cls fun i => ⟨.W64, .ADRP (rz .W64 d) (gotPage r i)⟩
    let r ← liftG (pick refs)
    let b ← liftG reg
    let t ← liftG reg
    emit cls fun i => ldr t b (gotLo12 r i)
  -- Every other single load and store (the 64-bit `ldr` is the first), and `add`.
  for (_, _, mk) in singles.drop 1 do
    emit cls fun i => mk 1 ⟨rs .W64 2, .imm ⟨gotLo12 .ext i, none⟩⟩
  emit cls fun i => addSubE 0 .W64 1 2 (.imm ⟨gotLo12 .ext i, .S0⟩)
  emit cls fun i => addSubE 0 .W64 1 2 (.imm ⟨gotLo12 .ext i, .S12⟩)
  -- Writeback, a pair, an unscaled access; the operators swapped; addends; `s@got` alone.
  emit cls fun i => ldr 1 2 (gotLo12 .ext i) (some .Pre)
  emit cls fun i => ldr 1 2 (gotLo12 .ext i) (some .Post)
  emit cls fun i => ⟨.W64, .LDP .X0 .X1 ⟨.X2, .imm ⟨gotLo12 .ext i, none⟩⟩⟩
  emit cls fun i => ⟨.W64, .LDUR .X0 ⟨.X1, gotLo12 .ext i⟩⟩
  emit cls fun i => ⟨.W64, .ADRP .X0 (gotLo12 .ext i)⟩
  emit cls fun i => ldr 0 1 (gotPage .ext i)
  emit cls fun _ => ⟨.W64, .ADRP .X0 (.pg_hi21 (.add (.sym .got "ext") (ci 8)))⟩
  emit cls fun _ => ldr 0 1 (.lo12 (.add (.sym .got "ext") (ci 8)))
  emit cls fun _ => ⟨.W64, .ADRP .X0 (.sym .got "ext")⟩
  emit cls fun _ => ⟨.W64, .MOVZ .X0 (.sym .got "ext") .LSL0⟩

/-! ### The TLS forms (milestone 20, step 20.7) -/

/-- A TLS modifier of a sample's label. -/
def tlsSym (m : SymModifier) (r : Ref) : Tgt := fun k => .sym m (r.label k)

/-- `i` printed with its operand `op` (Kraken's printing of a bare TLS operand) given the addend
`a`, in GNU's syntax (`:gottprel_lo12:ext+8`): Kraken's printer renders an addend only under the
local-exec operators (step 20.3b), so the initial-exec and descriptor samples with one, which
the checker refuses, are written by hand. -/
def withAddend (i : Instr) (op : String) (a : Int) : String :=
  let t := if a < 0 then s!"{op}-{-a}" else s!"{op}+{a}"
  (Print.instr i).replace op t

/-- `i`, of the TP-relative operators of `ext`, in GNU's syntax (`:tprel_hi12:ext`,
`:tprel_lo12_nc:ext`): Kraken's printer renders those only in `add`'s two forms
(`:tprel_hi12:` with `lsl #12`, an unshifted `:tprel_lo12_nc:`, `Print.addSrc`), and elsewhere
prints `:hi12:`/`:lo12:` of `ext@tprel`, which `as` rejects; so the misplaced ones are written by
hand, and `as` still decides what it makes of each. -/
def gnuTprel (i : Instr) : String :=
  ((Print.instr i).replace ":lo12:ext@tprel" ":tprel_lo12_nc:ext").replace ":hi12:ext@tprel"
    ":tprel_hi12:ext"

/-- AAELF64's TLS forms (`TLSLE_ADD_TPREL_HI12` and `_LO12_NC`, `TLSIE_ADR_GOTTPREL_PAGE21`
and `_LD64_GOTTPREL_LO12_NC`, `TLSDESC_ADR_PAGE21`, `_LD64_LO12`, `_ADD_LO12` and `_CALL`) of
the global symbols `ext` and `ext2` (not of local labels, as the GOT forms), with random
registers, at both widths where the `add` has them; the local-exec ones with addends of both
signs, as Kraken prints them (`s+a`, `s-a`, `s+-a`). Then each modifier where its relocation does not go: GNU `as` assembles many of
these (a `:lo12:` with `lsl #12`, keeping the shift; a `:tprel_hi12:` without, adding it; the
GOT-indirect and descriptor `:lo12:` in any load or store, with the 64-bit relocation; their
addends, which the relocations don't take; a TP-relative load, `TLSLE_LDST64_TPREL_LO12_NC`),
documented refusals; it rejects the others (`adds` and `sub`, writeback, `adrp` of a TPREL). -/
def genTls (m : Mode) : Gen Unit := do
  let cls := "TLS (add, adrp, ldr, blr)"
  let refs := [Ref.ext, .ext2]
  let ldr (t b : Nat) (e : ConstExpr) (ix : Option Index := none) : Instr :=
    ⟨.W64, .LDR (rz .W64 t) (.addr ⟨rs .W64 b, .imm ⟨e, ix⟩⟩)⟩
  let add (w : RegWidth) (d n : Nat) (e : ConstExpr) (sh : ImmShift) : Instr :=
    addSubE 0 w d n (.imm ⟨e, sh⟩)
  for _ in [0:count m 4] do
    for r in refs do
      let (d, t, b) := (← liftG reg, ← liftG reg, ← liftG reg)
      emit cls fun i => ⟨.W64, .ADRP (rz .W64 d) (.pg_hi21 (tlsSym .gottprel r i))⟩
      emit cls fun i => ldr t b (.lo12 (tlsSym .gottprel r i))
      let (d, t, b, c) := (← liftG reg, ← liftG reg, ← liftG reg, ← liftG reg)
      emit cls fun i => ⟨.W64, .ADRP (rz .W64 d) (.pg_hi21 (tlsSym .tlsdesc r i))⟩
      emit cls fun i => ldr t b (.lo12 (tlsSym .tlsdesc r i))
      emit cls fun i => ⟨.W64, .BLR_tlsdesc (r.label i) (rz .W64 c)⟩
      for w in widths do
        for (e, sh) in [(tlsSym .tprel r, ImmShift.S12), (tlsSym .tprel r, .S0), (tlsSym .tlsdesc r, .S0)] do
          let d ← liftG reg; let n ← liftG reg
          emit cls fun i => add w d n (if sh == .S12 then .hi12 (e i) else .lo12 (e i)) sh
  -- The local-exec addends, of both signs and both shapes (`ext+a` and `ext-a`, so a negative
  -- one prints as `ext+-8` or `ext--8`), and an explicit zero, as Kraken prints them.
  for a in [16, -8, 4096, 0xfff, -0x1000, 0] do
    let d ← liftG reg; let n ← liftG reg
    let e := ConstExpr.sym .tprel "ext"
    for withA in [ConstExpr.add e (ci a), .sub e (ci (-a))] do
      emit' cls (add .W64 d n (.lo12 withA) .S0)
      emit' cls (add .W64 d n (.hi12 withA) .S12)
  -- A misplaced TP-relative operator of `ext`, in GNU's spelling (`gnuTprel`).
  let tp := ConstExpr.sym .tprel "ext"
  let emitTp (i : Instr) : Gen Unit := emit cls (fun _ => i) (some (gnuTprel i))
  -- Misplaced: the shifts.
  emitTp (add .W64 1 2 (.lo12 tp) .S12)
  emit cls fun i => add .W64 1 2 (.lo12 (tlsSym .tlsdesc .ext i)) .S12
  emitTp (add .W64 1 2 (.hi12 tp) .S0)
  -- In the other instructions: every single load and store but the 64-bit `ldr`, `adds`, `sub`,
  -- `subs`, writeback, a pair, an unscaled access, the other operator, the other modifier.
  for (_, _, mk) in singles.drop 1 do
    emit cls fun i => mk 1 ⟨rs .W64 2, .imm ⟨.lo12 (tlsSym .gottprel .ext i), none⟩⟩
    emit cls fun i => mk 1 ⟨rs .W64 2, .imm ⟨.lo12 (tlsSym .tlsdesc .ext i), none⟩⟩
  for k in [1, 2, 3] do
    emitTp (addSubE k .W64 1 2 (.imm ⟨.lo12 tp, .S0⟩))
    emitTp (addSubE k .W64 1 2 (.imm ⟨.hi12 tp, .S12⟩))
    emit cls fun i => addSubE k .W64 1 2 (.imm ⟨.lo12 (tlsSym .tlsdesc .ext i), .S0⟩)
  emit cls fun i => ldr 1 2 (.lo12 (tlsSym .gottprel .ext i)) (some .Pre)
  emit cls fun i => ldr 1 2 (.lo12 (tlsSym .tlsdesc .ext i)) (some .Post)
  emit cls fun i => ⟨.W64, .LDP .X0 .X1 ⟨.X2, .imm ⟨.lo12 (tlsSym .gottprel .ext i), none⟩⟩⟩
  emit cls fun i => ⟨.W64, .LDUR .X0 ⟨.X1, .lo12 (tlsSym .tlsdesc .ext i)⟩⟩
  emitTp (ldr 0 1 (.lo12 tp))
  emitTp (ldr 0 1 (.hi12 tp))
  emit cls fun i => ldr 0 1 (.pg_hi21 (tlsSym .gottprel .ext i))
  emit cls fun i => ⟨.W64, .ADRP .X0 (.pg_hi21 (tlsSym .tprel .ext i))⟩
  emit cls fun i => ⟨.W64, .ADRP .X0 (.lo12 (tlsSym .gottprel .ext i))⟩
  emitTp ⟨.W64, .ADRP .X0 (.hi12 tp)⟩
  emit cls fun i => add .W64 1 2 (.lo12 (tlsSym .gottprel .ext i)) .S0
  emit cls fun i => add .W64 1 2 (.hi12 (tlsSym .tlsdesc .ext i)) .S12
  emit cls fun i => add .W64 1 2 (.hi12 (lbl .ext i)) .S12
  emit cls fun i => ⟨.W64, .MOVZ .X0 (tlsSym .tprel .ext i) .LSL0⟩
  -- The GOT-indirect and descriptor forms with an addend, by hand.
  let adrpG := (⟨.W64, .ADRP .X0 (.pg_hi21 (.sym .gottprel "ext"))⟩ : Instr)
  let adrpD := (⟨.W64, .ADRP .X0 (.pg_hi21 (.sym .tlsdesc "ext"))⟩ : Instr)
  let addD := add .W64 0 0 (.lo12 (.sym .tlsdesc "ext")) .S0
  for (bare, mk, op) in [
      (adrpG, fun e => (⟨.W64, .ADRP .X0 (.pg_hi21 e)⟩ : Instr), ":gottprel:ext"),
      (ldr 0 0 (.lo12 (.sym .gottprel "ext")), fun e => ldr 0 0 (.lo12 e), ":gottprel_lo12:ext"),
      (adrpD, fun e => ⟨.W64, .ADRP .X0 (.pg_hi21 e)⟩, ":tlsdesc:ext"),
      (ldr 1 0 (.lo12 (.sym .tlsdesc "ext")), fun e => ldr 1 0 (.lo12 e), ":tlsdesc_lo12:ext"),
      (addD, fun e => add .W64 0 0 (.lo12 e) .S0, ":tlsdesc_lo12:ext")] do
    let m : SymModifier := if (op.splitOn "gottprel").length > 1 then .gottprel else .tlsdesc
    emit cls (fun _ => mk (.add (.sym m "ext") (ci 8))) (some (withAddend bare op 8))

/-! ### The ordered, exclusive and atomic accesses and the barriers (milestone 20, step 20.5) -/

def barrierOps : List BarrierOp :=
  [.OSHLD, .OSHST, .OSH, .NSHLD, .NSHST, .NSH, .ISHLD, .ISHST, .ISH, .LD, .ST, .SY]
def atomicOps : List AtomicOp := [.ADD, .CLR, .EOR, .SET, .SWP]
def orders : List AtomicOrder := [.plain, .acquire, .release, .acquireRelease]

/-- The address `[Xn|SP]` of register `n` (31 is `sp`). -/
def base (n : Nat) : BaseAddrExpr := ⟨rs .W64 n⟩

/-- The one-register forms at `[Xn|SP]`, at each size: load-acquire, load-acquire RCpc,
store-release, load-exclusive and load-acquire exclusive (`t`, then the base `b`). -/
def orderedOps : List (Nat → Nat → Instr) := [
  fun t b => ⟨.W32, .LDARB (rz .W32 t) (base b)⟩, fun t b => ⟨.W32, .LDARH (rz .W32 t) (base b)⟩,
  fun t b => ⟨.W32, .LDAR (rz .W32 t) (base b)⟩, fun t b => ⟨.W64, .LDAR (rz .W64 t) (base b)⟩,
  fun t b => ⟨.W32, .LDAPRB (rz .W32 t) (base b)⟩, fun t b => ⟨.W32, .LDAPRH (rz .W32 t) (base b)⟩,
  fun t b => ⟨.W32, .LDAPR (rz .W32 t) (base b)⟩, fun t b => ⟨.W64, .LDAPR (rz .W64 t) (base b)⟩,
  fun t b => ⟨.W32, .STLRB (rz .W32 t) (base b)⟩, fun t b => ⟨.W32, .STLRH (rz .W32 t) (base b)⟩,
  fun t b => ⟨.W32, .STLR (rz .W32 t) (base b)⟩, fun t b => ⟨.W64, .STLR (rz .W64 t) (base b)⟩]

def loadExclOps : List (Nat → Nat → Instr) := [
  fun t b => ⟨.W32, .LDXRB (rz .W32 t) (base b)⟩, fun t b => ⟨.W32, .LDXRH (rz .W32 t) (base b)⟩,
  fun t b => ⟨.W32, .LDXR (rz .W32 t) (base b)⟩, fun t b => ⟨.W64, .LDXR (rz .W64 t) (base b)⟩,
  fun t b => ⟨.W32, .LDAXRB (rz .W32 t) (base b)⟩, fun t b => ⟨.W32, .LDAXRH (rz .W32 t) (base b)⟩,
  fun t b => ⟨.W32, .LDAXR (rz .W32 t) (base b)⟩, fun t b => ⟨.W64, .LDAXR (rz .W64 t) (base b)⟩]

/-- The store-exclusives, at each size: status `s`, stored `t`, base `b`. -/
def storeExclOps : List (Nat → Nat → Nat → Instr) := [
  fun s t b => ⟨.W32, .STXRB (rz .W32 s) (rz .W32 t) (base b)⟩,
  fun s t b => ⟨.W32, .STXRH (rz .W32 s) (rz .W32 t) (base b)⟩,
  fun s t b => ⟨.W32, .STXR (rz .W32 s) (rz .W32 t) (base b)⟩,
  fun s t b => ⟨.W64, .STXR (rz .W32 s) (rz .W64 t) (base b)⟩,
  fun s t b => ⟨.W32, .STLXRB (rz .W32 s) (rz .W32 t) (base b)⟩,
  fun s t b => ⟨.W32, .STLXRH (rz .W32 s) (rz .W32 t) (base b)⟩,
  fun s t b => ⟨.W32, .STLXR (rz .W32 s) (rz .W32 t) (base b)⟩,
  fun s t b => ⟨.W64, .STLXR (rz .W32 s) (rz .W64 t) (base b)⟩]

/-- The load-exclusive pairs (`t`, `t2`, base `b`) and store-exclusive pairs (status `s`
first), at both widths. -/
def loadPairOps : List (Nat → Nat → Nat → Instr) := widths.flatMap fun w =>
  [fun t t2 b => ⟨w, .LDXP (rz w t) (rz w t2) (base b)⟩,
   fun t t2 b => ⟨w, .LDAXP (rz w t) (rz w t2) (base b)⟩]
def storePairOps : List (Nat → Nat → Nat → Nat → Instr) := widths.flatMap fun w =>
  [fun s t t2 b => ⟨w, .STXP (rz .W32 s) (rz w t) (rz w t2) (base b)⟩,
   fun s t t2 b => ⟨w, .STLXP (rz .W32 s) (rz w t) (rz w t2) (base b)⟩]

/-- The atomic memory operations and compare and swaps, every operation and ordering at each
size: operand (or compare) `s`, destination (or new value) `t`, base `b`. -/
def lseOps : List (Nat → Nat → Nat → Instr) :=
  (atomicOps.flatMap fun op => orders.flatMap fun o =>
    [fun s t b => ⟨.W32, .ATOMICB op o (rz .W32 s) (rz .W32 t) (base b)⟩,
     fun s t b => ⟨.W32, .ATOMICH op o (rz .W32 s) (rz .W32 t) (base b)⟩,
     fun s t b => ⟨.W32, .ATOMIC op o (rz .W32 s) (rz .W32 t) (base b)⟩,
     fun s t b => ⟨.W64, .ATOMIC op o (rz .W64 s) (rz .W64 t) (base b)⟩]) ++
  (orders.flatMap fun o =>
    [fun s t b => ⟨.W32, .CASB o (rz .W32 s) (rz .W32 t) (base b)⟩,
     fun s t b => ⟨.W32, .CASH o (rz .W32 s) (rz .W32 t) (base b)⟩,
     fun s t b => ⟨.W32, .CAS o (rz .W32 s) (rz .W32 t) (base b)⟩,
     fun s t b => ⟨.W64, .CAS o (rz .W64 s) (rz .W64 t) (base b)⟩])

/-- `casp` at every ordering and both widths: the compare pair `s`, `s2`, the new pair `t`,
`t2`, base `b`. -/
def caspOps : List (Nat → Nat → Nat → Nat → Nat → Instr) := orders.flatMap fun o =>
  widths.map fun w => fun s s2 t t2 b => ⟨w, .CASP o (rz w s) (rz w s2) (rz w t) (rz w t2) (base b)⟩

/-- Every set partition of `n` slots, as each slot's block (restricted growth strings: a slot's
block is an earlier one or the next new one). -/
def partitions : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (partitions n).flatMap fun p =>
    (List.range (if p.isEmpty then 1 else p.foldl max 0 + 2)).map (p ++ [·])

/-- The corner values of a class of equal register slots: 0, an ordinary register, 30 and 31
(the zero register, or `sp` as the base). `none` is the ordinary one. -/
def cornerValues : List (Option Nat) := [some 0, none, some 30, some 31]

/-- The register values of `k` classes of equal slots, some of them (`deps`, pairs of a class
and the class it follows) the register after another's (a `casp` pair's second register): each
other class at each corner value (`cornerValues`), the `j`-th ordinary one register `2 j + 2`
(even) or, in the odd variant, `2 j + 3`; every class value at most 31 and the classes
distinct. -/
def classValues (k : Nat) (deps : List (Nat × Nat)) : List (List Nat) := Id.run do
  let free := (List.range k).filter fun c => !(deps.any (·.1 == c))
  let mut out : Array (List Nat) := #[]
  for odd in [false, true] do
    let choices := free.foldl (fun acc _ => acc.flatMap fun vs =>
      (cornerValues.filter fun v => v.isNone || !vs.contains v).map (vs ++ [·])) [([] : List (Option Nat))]
    for vs in choices do
      -- The free classes' values, the `j`-th ordinary one by parity.
      let (vals, _) := (free.zip vs).foldl (fun (m, j) (c, v) => match v with
        | some v => (m.insert c v, j)
        | none => (m.insert c (2 * j + (if odd then 3 else 2)), j + 1))
        (({} : Std.HashMap Nat Nat), 0)
      -- The dependent classes, each the register after its own (chains of up to `k`).
      let vals := (List.range k).foldl (fun m _ => deps.foldl (fun m (c, d) =>
        match m.get? c, m.get? d with
        | none, some v => m.insert c (v + 1)
        | _, _ => m) m) vals
      let cs := (List.range k).filterMap vals.get?
      if cs.length == k && cs.all (· ≤ 31) && cs.eraseDups.length == k then out := out.push cs
  return out.toList.eraseDups

/-- Every operand assignment of `n` register slots, the one source of the operands of step
20.5's forms in both the samples and the probes: every equality pattern of the slots (each
partition, `partitions`), and, for each subset of `pairs` (`casp`'s `(s, s2)` and `(t, t2)`),
that pair's second slot's class the register after its first slot's class (`classValues`), so
the slots of a class move together; each class at each corner value, an ordinary class even
or odd, the classes distinct. Distinct. -/
def operandAssignments (n : Nat) (pairs : List (Nat × Nat)) : List (List Nat) := Id.run do
  let mut seen : Std.HashSet (List Nat) := {}
  let mut out : Array (List Nat) := #[]
  for p in partitions n do
    let k := if p.isEmpty then 0 else p.foldl max 0 + 1
    for m in List.range (2 ^ pairs.length) do
      let sub := (pairs.zipIdx.filter fun (_, j) => (m >>> j) % 2 == 1).map (·.1)
      let deps := sub.map fun (a, b) => (p.getD b 0, p.getD a 0)
      -- A pair's registers in one class, or one class after two others, is no assignment.
      if deps.any (fun (c, d) => c == d) || (deps.map (·.1)).eraseDups.length != deps.length then continue
      for vs in classValues k deps do
        let a := p.map fun b => vs.getD b 0
        unless seen.contains a do seen := seen.insert a; out := out.push a
  return out.toList

/-- The operand assignments of `n` register slots with no pairs (`operandAssignments`). -/
def slotAssignments (n : Nat) : List (List Nat) := operandAssignments n []

/-- `casp`'s operand assignments (`s`, `s2`, `t`, `t2`, base): `operandAssignments` with each
pair's second register's class free or the register after its first's. -/
def caspAssignments : List (List Nat) := operandAssignments 5 [(0, 1), (2, 3)]

-- Odd and even ordinary registers; `casp x4, x7, x6, x7, [x7]`'s class shape (the malformed
-- compare pair's second register the valid new pair's second and the base), as `x2, x5, x4,
-- x5, [x5]`; and an isolated `w0`/`x0` status/base overlap.
#guard (slotAssignments 3).contains [31, 3, 31] && (slotAssignments 3).contains [31, 2, 31] &&
  caspAssignments.contains [2, 5, 4, 5, 5] && (slotAssignments 3).contains [0, 2, 0] &&
  (List.range 6).all fun n => (slotAssignments n).eraseDups.length == (slotAssignments n).length

/-- The Bell numbers B(0) to B(6), written out: how many partitions a set of that many slots
has. -/
def bell : Nat → Nat
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 15 | 5 => 52 | 6 => 203 | _ => 0

/-- Whether `r` is a restricted growth string of length `k`: it starts at block 0 and each
entry is at most one more than every entry before it. -/
def isRgs (k : Nat) (r : List Nat) : Bool :=
  r.length == k && (r.foldl (fun (ok, m) x => (ok && x ≤ m, max m (x + 1))) (true, 0)).1

/-- A slot vector's equality pattern: its restricted growth string, and the block that is
register 31, if any. -/
def patternOf (rs : List Nat) : List Nat × Option Nat :=
  let (rgs, seen) := rs.foldl (fun (acc, seen) r =>
    match seen.idxOf? r with
    | some j => (acc ++ [j], seen)
    | none => (acc ++ [seen.length], seen ++ [r])) (([] : List Nat), ([] : List Nat))
  (rgs, seen.idxOf? 31)

/-- The values every register slot must take in an accepted sample (`gen` checks each form's
slots): every register, 0 to 31 (31 the zero register, or `sp` in a base slot), but in a `casp`
pair, whose first register is even and second the next: the even ones first, the odd second. -/
def slotValues (casp : Bool) (j : Nat) : List Nat :=
  if casp && j < 4 then (List.range 16).map fun r => 2 * r + j % 2 else List.range 32

/-- A `casp` pair's kind, by the Arm ARM's rule (an even register and the next; `x30, xzr`):
valid, or invalid by an odd first register, a repeated register, `x30` followed by another than
`xzr`, an even register below 30 followed by `xzr`, or another register not the next. -/
def pairKind (a b : Nat) : String :=
  if a % 2 == 1 then "odd first"
  else if b == a then "repeated"
  else if a == 30 then (if b == 31 then "valid" else "x30 not followed by xzr")
  else if b == 31 then "ending in xzr"
  else if b == a + 1 then "valid" else "not the next"

/-- The invalid pair kinds (`pairKind`). -/
def invalidKinds : List String :=
  ["odd first", "repeated", "x30 not followed by xzr", "ending in xzr", "not the next"]

#guard ((List.range 32).flatMap fun a => (List.range 32).map (pairKind a)).eraseDups.length == 6

/-- The other slots of a per-slot sample: slot `j` of `k` is `v`, the others distinct registers
below 31 and not `v` (so no two slots alias, and every form's sample is valid). -/
def slotSample (k j v : Nat) : List Nat :=
  let others := ((List.range 31).filter (· != v)).take (k - 1)
  others.take j ++ [v] ++ others.drop j

/-- The bases every `casp` sweep (`caspSweeps`) runs at: an ordinary register and `sp`. -/
def caspBases : List Nat := [8, 31]

/-- `casp`'s operand sweeps, each a list of compare and new pairs `(s, s2, t, t2)` that the
generator emits at every base of `caspBases` and `gen` requires at every one, for every form:
every value of each pair (all 32 × 32) with the other a valid pair (`x4, x5` or `x0, x1`) or
the zero-register pair `x30, xzr` (whose second register is no encoded field), every value of
the two pairs together (identical), and one representative of each invalid kind (`pairKind`)
per pair, all 25 combinations. -/
def caspSweeps : List (String × List (Nat × Nat × Nat × Nat)) :=
  let all := (List.range 32).flatMap fun a => (List.range 32).map (a, ·)
  [("the compare pair at every value, the new pair x4, x5", all.map fun (a, b) => (a, b, 4, 5)),
   ("the new pair at every value, the compare pair x0, x1", all.map fun (a, b) => (0, 1, a, b)),
   ("the compare pair at every value, the new pair x30, xzr", all.map fun (a, b) => (a, b, 30, 31)),
   ("the new pair at every value, the compare pair x30, xzr", all.map fun (a, b) => (30, 31, a, b)),
   ("the two pairs together at every value", all.map fun (a, b) => (a, b, a, b)),
   ("one of each invalid kind of pair in each pair",
     [(1, 2), (0, 0), (0, 2), (4, 31), (30, 29)].flatMap fun (s, s2) =>
       [(5, 6), (2, 2), (4, 6), (6, 31), (30, 0)].map fun (t, t2) => (s, s2, t, t2))]

/-- An even register (`casp`'s pairs start at one), and now and then an odd one. -/
def pairStart : G Nat := do
  let r ← reg
  return if (← below 6) = 0 then r else r - r % 2

/-- Every instruction cited in a review of this oracle (rounds 13 to 19), with its class:
directed samples (`genAtomic`), which `gen` requires among the samples by their text
(`regressionTexts`), so dropping one fails. -/
def regressionInstrs : List (String × Instr) :=
  let c := "atomic memory operations, cas, casp"
  let o := "ordered and exclusive loads and stores"
  let casp (a b x y n : Nat) : Instr :=
    ⟨.W64, .CASP .plain (rz .W64 a) (rz .W64 b) (rz .W64 x) (rz .W64 y) (base n)⟩
  [(c, casp 0 1 4 31 31), (c, casp 0 0 0 0 31), (c, casp 30 31 28 29 31), (c, casp 30 31 4 7 8),
   (c, casp 4 5 10 12 4), (c, casp 4 7 6 7 7),
   (o, ⟨.W64, .LDAPR (rz .W64 12) (base 22)⟩), (o, ⟨.W64, .LDAPR (rz .W64 8) (base 31)⟩),
   (o, ⟨.W64, .LDAR (rz .W64 31) (base 31)⟩), (o, ⟨.W64, .LDAR (rz .W64 31) (base 30)⟩),
   (o, ⟨.W64, .STXR (rz .W32 0) (rz .W64 1) (base 0)⟩),
   (o, ⟨.W64, .STXR (rz .W32 31) (rz .W64 2) (base 31)⟩),
   (o, ⟨.W64, .STXR (rz .W32 31) (rz .W64 3) (base 31)⟩)]

/-- The regression instructions as the reviews cite them. -/
def regressionTexts : List String :=
  ["casp x0, x1, x4, xzr, [sp]", "casp x0, x0, x0, x0, [sp]", "casp x30, xzr, x28, x29, [sp]",
   "casp x30, xzr, x4, x7, [x8]", "casp x4, x5, x10, x12, [x4]", "casp x4, x7, x6, x7, [x7]",
   "ldapr x12, [x22]", "ldapr x8, [sp]", "ldar xzr, [sp]", "ldar xzr, [x30]",
   "stxr w0, x1, [x0]", "stxr wzr, x2, [sp]", "stxr wzr, x3, [sp]"]

#guard regressionInstrs.map (Print.instr ·.2) == regressionTexts

/-- Milestone 20's forms of step 20.5: every `dmb` option and `clrex`; every load-acquire,
load-acquire RCpc, store-release, exclusive, atomic memory operation, `cas` and `casp`, at every
size, ordering and width, at the register boundaries (0, 30, and 31: the zero register
transferred, `sp` as the base), and at random. The operand overlaps are sampled on purpose:
GNU `as` warns of those the Arm ARM makes CONSTRAINED UNPREDICTABLE (a store-exclusive's
status register equal to a transferred register or to its base, a load-exclusive pair into one
register twice), which `--fatal-warnings` makes a rejection, and the encoder refuses; it
accepts the LSE overlaps silently (`Rs = Rt`, `Rt = Rn`, a `casp` base inside a pair), as the
encoder does. A store-exclusive with status `wzr` and base `sp`, which the Arm ARM permits but
`as` warns of, is printed as its word (`AArch64.printInstr`); the script checks that word
against `as`'s for the mnemonic, assembled without `--fatal-warnings` (`inst.s`). The `casp`
pairs are even registers and the next (`x30`, `xzr` among them), and now and then not, which
`as` rejects. -/
def genAtomic (m : Mode) : Gen Unit := do
  -- The regression set's instructions, directed.
  for (cls, i) in regressionInstrs do emit' cls i
  let cls := "barriers (dmb, clrex)"
  for o in barrierOps do emit' cls ⟨.W64, .DMB o⟩
  emit' cls ⟨.W64, .CLREX⟩
  let cls := "ordered and exclusive loads and stores"
  -- The boundaries: low registers, 30, and 31 (the zero register; `sp` as the base).
  for mk in orderedOps ++ loadExclOps do
    for (t, b) in [(0, 1), (30, 31), (31, 30), (1, 1)] do emit' cls (mk t b)
    for _ in [0:count m 3] do
      let (t, b) := (← liftG reg, ← liftG reg)
      emit' cls (mk t b)
  for mk in storeExclOps do
    -- `s = t` and `s = b` (refused, `as` warns); `s = b = 31` (status `wzr`, base `sp`:
    -- permitted, printed as its word), and with `t = 31` too (refused, `as` warns). Each
    -- refusal has an accepted twin that differs only in the aliasing register: `(1, 1, 2)` and
    -- `(2, 1, 2)` in `s`, `(3, 1, 2)`; `(31, 31, 2)` in `s`, `(30, 31, 2)`; `(31, 31, 31)` in
    -- `s`, `(30, 31, 31)`, and in `t`, `(31, 1, 31)`.
    for (s, t, b) in [(0, 1, 2), (30, 31, 31), (31, 1, 30), (2, 1, 31), (1, 1, 2), (2, 1, 2),
        (3, 1, 2), (31, 31, 2), (30, 31, 2), (31, 1, 31), (31, 31, 31)] do
      emit' cls (mk s t b)
    for _ in [0:count m 3] do
      let (s, t, b) := (← liftG reg, ← liftG reg, ← liftG reg)
      emit' cls (mk s t b)
  for mk in loadPairOps do
    -- `t = t2` (refused, `as` warns), the zero register first (atomicsabi64's 128-bit store).
    -- The refusals' twins differ only in `t2`: `(1, 1, 2)`, `(1, 3, 2)`; `(31, 31, 0)`,
    -- `(31, 30, 0)`.
    for (t, t2, b) in [(0, 1, 2), (30, 31, 31), (31, 1, 4), (1, 0, 1), (1, 1, 2), (1, 3, 2),
        (31, 31, 0), (31, 30, 0)] do
      emit' cls (mk t t2 b)
    for _ in [0:count m 3] do
      let (t, t2, b) := (← liftG reg, ← liftG reg, ← liftG reg)
      emit' cls (mk t t2 b)
  for mk in storePairOps do
    -- `s = t`, `s = t2` and `s = b` (refused, `as` warns), each with its accepted twin that
    -- differs only in `s`: `(4, 1, 2, 3)`; status `wzr` with a stored zero register at `sp`,
    -- first or second, `(31, 31, 1, 31)` and `(31, 1, 31, 31)`, twins `(30, 31, 1, 31)` and
    -- `(0, 1, 31, 31)` (a zero second source at `sp`).
    for (s, t, t2, b) in [(0, 1, 2, 3), (31, 30, 29, 31), (30, 31, 1, 31), (1, 1, 2, 3),
        (2, 1, 2, 3), (3, 1, 2, 3), (4, 1, 2, 3), (31, 1, 2, 31), (31, 31, 1, 31),
        (31, 1, 31, 31), (0, 1, 31, 31), (5, 0, 0, 2)] do
      emit' cls (mk s t t2 b)
    for _ in [0:count m 3] do
      let (s, t, t2, b) := (← liftG reg, ← liftG reg, ← liftG reg, ← liftG reg)
      emit' cls (mk s t t2 b)
  -- Every operand assignment of each form's register slots (`slotAssignments`; `gen` checks
  -- that each form has them all).
  for mk in orderedOps ++ loadExclOps do
    for p in slotAssignments 2 do
      if let [t, b] := p then emit' cls (mk t b)
  for mk in storeExclOps do
    for p in slotAssignments 3 do
      if let [s, t, b] := p then emit' cls (mk s t b)
  for mk in loadPairOps do
    for p in slotAssignments 3 do
      if let [t, t2, b] := p then emit' cls (mk t t2 b)
  for mk in storePairOps do
    for p in slotAssignments 4 do
      if let [s, t, t2, b] := p then emit' cls (mk s t t2 b)
  -- Every value, 0 to 31, in each register slot (`slotValues`), the other slots distinct
  -- registers below 31 (`slotSample`; `gen` checks each form's slots).
  for mk in orderedOps ++ loadExclOps do
    for j in [0:2] do
      for v in [0:32] do
        if let [t, b] := slotSample 2 j v then emit' cls (mk t b)
  for mk in storeExclOps do
    for j in [0:3] do
      for v in [0:32] do
        if let [s, t, b] := slotSample 3 j v then emit' cls (mk s t b)
  for mk in loadPairOps do
    for j in [0:3] do
      for v in [0:32] do
        if let [t, t2, b] := slotSample 3 j v then emit' cls (mk t t2 b)
  for mk in storePairOps do
    for j in [0:4] do
      for v in [0:32] do
        if let [s, t, t2, b] := slotSample 4 j v then emit' cls (mk s t t2 b)
  let cls := "atomic memory operations, cas, casp"
  for mk in lseOps do
    for p in slotAssignments 3 do
      if let [s, t, b] := p then emit' cls (mk s t b)
  for mk in caspOps do
    for p in caspAssignments do
      if let [s, s2, t, t2, b] := p then emit' cls (mk s s2 t t2 b)
  for mk in lseOps do
    for j in [0:3] do
      for v in [0:32] do
        if let [s, t, b] := slotSample 3 j v then emit' cls (mk s t b)
  for mk in caspOps do
    -- Every sweep at every base (`caspSweeps`, `caspBases`; `gen` checks the checker against
    -- the even-and-next rule on each, and requires each sweep at each base).
    for (_, ps) in caspSweeps do
      for base in caspBases do
        for (s, s2, t, t2) in ps do emit' cls (mk s s2 t t2 base)
    -- The whole valid space: every valid compare pair, every valid new pair (`x30, xzr` among
    -- them, identical pairs included), every base (`sp` as 31).
    for s in [0:16] do
      for t in [0:16] do
        for b in [0:32] do emit' cls (mk (2 * s) (2 * s + 1) (2 * t) (2 * t + 1) b)
  for mk in lseOps do
    -- The overlaps the Arm ARM permits (`Rs = Rt`, `Rt = Rn`, `Rs = Rn`).
    for (s, t, b) in [(0, 1, 2), (31, 30, 31), (30, 31, 30), (3, 3, 4), (5, 6, 6), (7, 8, 7)] do
      emit' cls (mk s t b)
    for _ in [0:count m 2] do
      let (s, t, b) := (← liftG reg, ← liftG reg, ← liftG reg)
      emit' cls (mk s t b)
  for mk in caspOps do
    -- `x30`, `xzr`; a base inside a pair; identical pairs (the 128-bit load); odd pairs and a
    -- second register not the next (refused), each with an accepted twin that mends only the
    -- bad pair: `(0, 1, 4, 5, 6)`, `(2, 3, 4, 5, 0)`, `(2, 3, 6, 7, 1)`, `(0, 1, 2, 3, 3)`.
    for (s, s2, t, t2, b) in [(0, 1, 2, 3, 4), (30, 31, 28, 29, 31), (2, 3, 30, 31, 2),
        (4, 5, 6, 7, 7), (1, 2, 4, 5, 6), (0, 1, 4, 5, 6), (2, 3, 5, 6, 0), (2, 3, 4, 5, 0),
        (2, 4, 6, 7, 1), (2, 3, 6, 7, 1), (0, 1, 2, 2, 3), (0, 1, 2, 3, 3), (0, 1, 0, 1, 2)] do
      emit' cls (mk s s2 t t2 b)
    for _ in [0:count m 2] do
      let (s, t, b) := (← liftG pairStart, ← liftG pairStart, ← liftG reg)
      emit' cls (mk s (s + 1) t (t + 1) b)

/-- Forms outside the encoder (the checker says `unsupported`), most of which GNU `as`
accepts. -/
def genUnsupported : Gen Unit := do
  let cls := "unsupported (literal loads, expressions)"
  emit' cls ⟨.W64, .LDR .X0 (.lit (.addr ⟨"ext"⟩))⟩
  emit' cls ⟨.W32, .LDR .W0 (.lit (.addr ⟨"ext"⟩))⟩
  emit' cls ⟨.W64, .LDR .X0 (.lit (.pool ⟨ci 5⟩))⟩
  emit' cls ⟨.W64, .LDRSW .X0 (.lit (.addr ⟨"ext"⟩))⟩
  emit' cls ⟨.W64, .B (.add (ci 4) (ci 4))⟩
  emit' cls ⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.label "ext", .S0⟩)⟩

/-- Every sample, in a fixed order, from the seed. -/
def samples (m : Mode) (seed : Nat) : Array Sample :=
  let gen : Gen Unit := do
    genAddSubImm m; genAddSubExt m; genAddSubShift m; genCarry m; genLogicalImm m
    genLogicalShift m; genMoveWide m; genBitfield m; genExtract m; genDataProc m; genCond m
    -- Step 20.5's forms before the branches, whose `tbz` to `i_end` must stay in reach.
    genAtomic m; genLoadStore m; genBranches m; genGot m; genTls m; genUnsupported
  ((gen.run #[]).run (UInt64.ofNat seed)).1.2

/-- Every feature. -/
def allFeatures : FeatureSet := Feature.all

/-- The `.arch_extension` directives of features `fs`, one line each. -/
def archExtensions (fs : List Feature) : String :=
  String.join (fs.map fun f => s!".arch_extension {f.name}\n")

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
    let text := "; ".intercalate ((s.spelling.getD (AArch64.printInstr i)).splitOn "\n")
    { k, cls := s.cls, instr := i, text, check := checkInstr allFeatures i }

def Inst.accepted (i : Inst) : Bool := i.check matches .ok _

/-- Whether an accepted instance goes to `ld`'s link: it has a fixup against an external
symbol, and no TLS one (`ld` links those against a TLS definition, with the link model of step
20.8: until then the TLS forms are checked against `as`'s relocations and resolved against
supplied tables, `compare`, but not linked). -/
def Inst.linked (i : Inst) : Bool :=
  match i.check with
  | .ok f => f.fixups.any (fun x => x.symbol = "ext" || x.symbol = "ext2") &&
    f.fixups.all (!·.kind.targetClass.tls)
  | .error _ => false

/-! ## Documented refusals -/

/-- The unscaled (or, for `prfm`, `prfum`) mnemonic of a load or store. -/
def unscaledMnemonic (mn : String) : String :=
  if mn = "prfm" then "prfum" else (mn.take 2).toString ++ "u" ++ (mn.drop 2).toString

/-- The mnemonic of Kraken's printing. -/
def mnemonicOf (i : Instr) : String := ((Print.instr i).splitOn " ").headD ""

/-- The access size in bytes and the address of a single load or store (or `prfm`) through an
`AddrExpr`, from the Arm ARM's sizes, independently of the encoder. -/
def singleAccess : Instr → Option (Int × AddrExpr)
  | ⟨w, .LDR _ (.addr a)⟩ | ⟨w, .STR _ a⟩ => some (bits w / 8, a)
  | ⟨_, .LDRB _ a⟩ | ⟨_, .STRB _ a⟩ | ⟨_, .LDRSB _ a⟩ => some (1, a)
  | ⟨_, .LDRH _ a⟩ | ⟨_, .STRH _ a⟩ | ⟨_, .LDRSH _ a⟩ => some (2, a)
  | ⟨_, .LDRSW _ (.addr a)⟩ => some (4, a)
  | ⟨_, .PRFM _ a⟩ => some (8, a)
  | _ => none

/-- A label-free constant: its value. -/
def litValue (e : ConstExpr) : Option Int :=
  match lin e with
  | some (v, []) => some v
  | _ => none

/-- Whether an expression has a relocation modifier (`:got:`, `:tprel:`, …). -/
def hasSym : ConstExpr → Bool
  | .sym .. => true
  | .add a b | .sub a b => hasSym a || hasSym b
  | .pg_hi21 a | .lo12 a | .hi12 a => hasSym a
  | _ => false

/-- Whether an expression has a TLS relocation modifier (`:gottprel:`, `:tlsdesc:`, `:tprel:`). -/
def hasTls : ConstExpr → Bool
  | .sym m _ => m != .got
  | .add a b | .sub a b => hasTls a || hasTls b
  | .pg_hi21 a | .lo12 a | .hi12 a => hasTls a
  | _ => false

/-- The two GOT forms of milestone 16, from AAELF64's `ADR_GOT_PAGE` and `LD64_GOT_LO12_NC`
(an `adrp` and a 64-bit `ldr` with an unsigned offset, of a bare symbol: `GDAT(S + A)` with
`A = 0`), independently of the checker. -/
def gotForm : Instr → Bool
  | ⟨.W64, .ADRP _ (.pg_hi21 (.sym .got _))⟩ => true
  | ⟨.W64, .LDR _ (.addr { off := .imm { imm := .lo12 (.sym .got _), index := none }, .. })⟩ => true
  | _ => false

/-- A modifier's operand `:m:l + a`: the modifier, the label and the constant added to it
(`sym m l` with integers added or subtracted), independently of the encoder. -/
def modOperand : ConstExpr → Option (SymModifier × Kraken.Label × Int)
  | .sym m l => some (m, l, 0)
  | .add a (.int64 k) => (modOperand a).map fun (m, l, c) => (m, l, c + k.toInt)
  | .sub a (.int64 k) => (modOperand a).map fun (m, l, c) => (m, l, c - k.toInt)
  | _ => none

/-- The TLS forms of milestone 20, from AAELF64's TLS relocation table: an `adrp` of a
GOT-indirect or descriptor page and a 64-bit `ldr` of its low 12 bits (`TLSIE_ADR_GOTTPREL_PAGE21`
and `_LD64_GOTTPREL_LO12_NC`, `TLSDESC_ADR_PAGE21` and `_LD64_LO12`), of a bare symbol (`GTPREL`
and `GTLSDESC` take no addend); an `add` of `:tprel_hi12:` with `lsl #12` and of
`:tprel_lo12_nc:` without (`TLSLE_ADD_TPREL_HI12` and `_LO12_NC`, `TPREL(S + A)`), and of a
bare `:tlsdesc_lo12:` (`TLSDESC_ADD_LO12`); and the `.tlsdesccall` marker (`TLSDESC_CALL`),
independently of the checker. -/
def tlsForm : Instr → Bool
  | ⟨.W64, .ADRP _ (.pg_hi21 (.sym .gottprel _))⟩ | ⟨.W64, .ADRP _ (.pg_hi21 (.sym .tlsdesc _))⟩ =>
    true
  | ⟨.W64, .LDR _ (.addr { off := .imm { imm := .lo12 (.sym .gottprel _), index := none }, .. })⟩ =>
    true
  | ⟨.W64, .LDR _ (.addr { off := .imm { imm := .lo12 (.sym .tlsdesc _), index := none }, .. })⟩ =>
    true
  | ⟨_, .ADD_e _ _ (.imm ⟨.hi12 e, .S12⟩)⟩ => (modOperand e matches some (.tprel, _, _))
  | ⟨_, .ADD_e _ _ (.imm ⟨.lo12 e, .S0⟩)⟩ =>
    (modOperand e matches some (.tprel, _, _)) || (e matches .sym .tlsdesc _)
  | ⟨_, .BLR_tlsdesc ..⟩ => true
  | _ => false

/-- The operator around a modifier (`pg_hi21`, `lo12` or `hi12`) and its operand. -/
def modifierAt : ConstExpr → Option (String × SymModifier × Kraken.Label × Int)
  | .pg_hi21 o => (modOperand o).map ("pg_hi21", ·)
  | .lo12 o => (modOperand o).map ("lo12", ·)
  | .hi12 o => (modOperand o).map ("hi12", ·)
  | _ => none

/-- Whether `i` is an `add` (not `adds` or `sub`) of an immediate with shift `sh`. -/
def isAddImm (i : Instr) (sh : ImmShift) : Bool :=
  match i with
  | ⟨_, .ADD_e _ _ (.imm ⟨_, s⟩)⟩ => s == sh
  | _ => false

/-- Whether `i` is a 64-bit `ldr` with an unsigned offset. -/
def isLdr64 : Instr → Bool
  | ⟨.W64, .LDR _ (.addr { off := .imm { index := none, .. }, .. })⟩ => true
  | _ => false

/-- Whether `i` is a single load or store (or `prfm`) with an unsigned offset. -/
def isUnsignedAccess (i : Instr) : Bool :=
  match singleAccess i with
  | some (_, { off := .imm { index := none, .. }, .. }) => true
  | _ => false

/-- Why a modifier outside the GOT and TLS forms (`gotForm`, `tlsForm`) is refused. -/
def modifierWhy (i : Instr) (e : ConstExpr) : String :=
  if !hasTls e then gotWhy else
  match modifierAt e with
  | none => tlsOther
  | some (op, m, _, a) =>
    let indirect := m == .gottprel || m == .tlsdesc
    if op == "lo12" && isAddImm i .S12 && (m == .tprel || (m == .tlsdesc && a == 0)) then tlsShift
    else if op == "hi12" && isAddImm i .S0 && m == .tprel then tlsNoShift
    else if indirect && a ≠ 0 && ((op == "pg_hi21" && i matches ⟨.W64, .ADRP ..⟩) ||
        (op == "lo12" && isLdr64 i) || (op == "lo12" && m == .tlsdesc && isAddImm i .S0)) then
      tlsAddend
    else if indirect && a == 0 && op == "lo12" && isUnsignedAccess i && !isLdr64 i then tlsNarrow
    else if m == .tprel && a == 0 && op == "lo12" && isLdr64 i then tlsLdst
    else tlsOther
where
  gotWhy := "the GOT modifier outside adrp and a 64-bit ldr (as assembles :got_lo12: in any \
    load or store with LD64_GOT_LO12_NC, scaled by 8)"
  tlsShift := "a TLS :lo12: with lsl #12: as keeps the shift, the relocation's low 12 bits in \
    the shifted field"
  tlsNoShift := "a :tprel_hi12: without lsl #12: as adds the shift"
  tlsAddend := "a GOT-indirect or descriptor TLS modifier with an addend: as writes it, but \
    GTPREL and GTLSDESC take none"
  tlsNarrow := "a GOT-indirect or descriptor TLS :lo12: outside a 64-bit ldr (as assembles it \
    in any load or store with the 64-bit relocation, scaled by 8)"
  tlsLdst := "a TP-relative :lo12: in a load (as assembles TLSLE_LDST64_TPREL_LO12_NC, outside \
    the encoder's kinds)"
  tlsOther := "a TLS modifier outside its relocations' forms"

/-- An add/sub (immediate) instruction's immediate, and the mnemonics `as` makes of it with a
negative immediate (the opposite operation) and with an unshifted one above 4095 (the same,
shifted). -/
def addSubImm : Instr → Option (ImmExpr × List String × List String)
  | ⟨_, .ADD_e _ _ (.imm x)⟩ => some (x, ["sub"], ["add", "mov"])
  | ⟨_, .ADDS_e _ _ (.imm x)⟩ => some (x, ["subs", "cmp"], ["adds", "cmn"])
  | ⟨_, .SUB_e _ _ (.imm x)⟩ => some (x, ["add", "mov"], ["sub"])
  | ⟨_, .SUBS_e _ _ (.imm x)⟩ => some (x, ["adds", "cmn"], ["subs", "cmp"])
  | _ => none

/-- An add/sub (extended register) instruction's width, extended register, and mnemonics. -/
def addSubExt : Instr → Option (RegWidth × ExtRegExpr × List String)
  | ⟨w, .ADD_e _ _ (.ext x)⟩ => some (w, x, ["add"])
  | ⟨w, .ADDS_e _ _ (.ext x)⟩ => some (w, x, ["adds", "cmn"])
  | ⟨w, .SUB_e _ _ (.ext x)⟩ => some (w, x, ["sub"])
  | ⟨w, .SUBS_e _ _ (.ext x)⟩ => some (w, x, ["subs", "cmp"])
  | _ => none

/-- A 32-bit logical (immediate) instruction's immediate. -/
def logical32Imm : Instr → Option ConstExpr
  | ⟨.W32, .AND_i _ _ e⟩ | ⟨.W32, .ANDS_i _ _ e⟩ | ⟨.W32, .ORR_i _ _ e⟩ | ⟨.W32, .EOR_i _ _ e⟩ =>
    some e
  | _ => none

/-- Why the checker refuses a form GNU `as` accepts, and the mnemonics `objdump` must show for
the word `as` assembles. Each entry is a documented refusal (`docs/ASM-aarch64.md`): `as` would
silently assemble a different instruction, or the form is outside milestone 15. Each is
checked against the sample's own operands (the checker's error only picks the entry), so a
checker regression that refuses a good form is a gap. -/
def documented (i : Instr) : Option (String × List String) :=
  unscaledRule <|> addSubImmRule <|> logicalRule <|> extRule <|> exprRule <|> otherRule
where
  unscaledRule := do
    let (n, a) ← singleAccess i
    let .imm { imm, index := none } := a.off | none
    let v ← litValue imm
    -- Not a scaled offset, but in the unscaled form's range.
    guard ((v < 0 ∨ v % n ≠ 0 ∨ v / n ≥ 4096) ∧ -256 ≤ v ∧ v ≤ 255)
    some ("an unscaled offset: as assembles the unscaled form (write ldur/stur)",
      [unscaledMnemonic (mnemonicOf i)])
  addSubImmRule := do
    let (x, neg, big) ← addSubImm i
    let v ← litValue x.imm
    -- What `as` can encode unshifted, or (without an explicit `lsl #12`) shifted.
    let fits (u : Int) := (0 ≤ u ∧ u ≤ 4095) ∨ (x.shift == .S0 ∧ u % 4096 = 0 ∧ 0 ≤ u / 4096 ∧ u / 4096 ≤ 4095)
    if v < 0 ∧ fits (-v) then
      some ("a negative immediate: as assembles the opposite operation", neg)
    else if x.shift == .S0 ∧ v > 4095 ∧ fits v then
      some ("an immediate above 4095: as shifts it (lsl #12)", big)
    else none
  logicalRule := do
    let v ← litValue (← logical32Imm i)
    guard (v < -2 ^ 31)
    some ("a 32-bit logical immediate below -2^31: as takes its low 32 bits (the encoder takes [-2^31, 2^32) only)",
      ["and", "ands", "tst", "orr", "mov", "eor"])
  extRule := do
    let (w, x, mns) ← addSubExt i
    let want : RegWidth := match x.ext.type, w with
      | .UXTX, .W64 | .SXTX, .W64 => .W64
      | _, _ => .W32
    guard (x.reg.w ≠ want)
    some ("an extended register of the wrong width: as silently uses the other width", mns)
  exprRule :=
    match i with
    | ⟨_, .ADD_e _ _ (.imm ⟨.lo12 t, .S12⟩)⟩ =>
      if hasSym t then some (modifierWhy i (.lo12 t), ["add"])
      else some (":lo12: with lsl #12: as keeps the shift and puts ADD_ABS_LO12_NC's low 12 bits in the shifted field", ["add"])
    | ⟨_, .B t⟩ | ⟨_, .BL t⟩ =>
      if !(t matches .int64 _) && (litValue t).isSome then
        some ("an integer expression as a branch target: Kraken reads it as absolute, as as relative", [mnemonicOf i])
      else none
    | _ =>
      if gotForm i || tlsForm i then none else
      match (AArch64Asm.AArch64.instrConsts i).find? (hasSym ·.2) with
      | some (_, e) => some (modifierWhy i e, [mnemonicOf i])
      | none => none
  otherRule :=
    match i with
    | ⟨_, .LDR _ (.lit _)⟩ | ⟨_, .LDRSW _ (.lit _)⟩ => some ("a literal load (decision D6)", ["ldr", "ldrsw"])
    | _ => none

/-- Why the checker refuses a form GNU `as` accepts, and the mnemonics `objdump` must show for
the word `as` assembles (`documented`, from the sample's own operands: the checker's error is
not consulted, so a checker that wrongly refuses a good form is a gap). -/
def expectedRefusal (i : Instr) (_e : InstrCheckError) : Option (String × List String) :=
  documented i

/-- The relocation GNU `as` emits for a modifier, by where it is (`adrp`'s page, a `:lo12:` in
a load or store or elsewhere, an `add`'s `:…_hi12:`), with its symbol and addend. -/
def modifierReloc (inLoad : Bool) (e : ConstExpr) : Option (String × Kraken.Label × Int) := do
  let (op, m, l, a) ← modifierAt e
  let ty ← match op, m with
    | "pg_hi21", .got => some "R_AARCH64_ADR_GOT_PAGE"
    | "lo12", .got => some "R_AARCH64_LD64_GOT_LO12_NC"
    | "pg_hi21", .gottprel => some "R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21"
    | "lo12", .gottprel => some "R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC"
    | "pg_hi21", .tlsdesc => some "R_AARCH64_TLSDESC_ADR_PAGE21"
    | "lo12", .tlsdesc => some (if inLoad then "R_AARCH64_TLSDESC_LD64_LO12" else "R_AARCH64_TLSDESC_ADD_LO12")
    | "hi12", .tprel => some "R_AARCH64_TLSLE_ADD_TPREL_HI12"
    | "lo12", .tprel =>
      some (if inLoad then "R_AARCH64_TLSLE_LDST64_TPREL_LO12_NC" else "R_AARCH64_TLSLE_ADD_TPREL_LO12_NC")
    | _, _ => none
  return (ty, l, a)

/-- `objdump`'s relocation column, at the end of the line (`$`): the type, then the target
(`sym`, `sym+0x…`, `sym-0x…`). In `refused-ok.s` the `i_k` labels are undefined symbols. -/
def relocText (ty : String) (l : Kraken.Label) (a : Int) : String :=
  let t := if a = 0 then s!"{l}" else if a > 0 then s!"{l}+0x{hexDigits a.toNat}"
    else s!"{l}-0x{hexDigits (-a).toNat}"
  s!"{ty}\t{t}$"

/-- What `objdump` must also show (in its line with `$` appended) for a documented refusal:
`:lo12:` with `lsl #12` keeps the shift, with `ADD_ABS_LO12_NC` (or the TLS modifier's
relocation) filling the (shifted) immediate field, and `:tprel_hi12:` without it gets it; a
modifier or literal load, its relocation, with the symbol and addend. -/
def requiredText (i : Instr) : List String :=
  match i with
  | ⟨_, .ADD_e _ _ (.imm ⟨.lo12 t, .S12⟩)⟩ =>
    if hasTls t then
      match modifierReloc false (.lo12 t) with
      | some (ty, l, a) => ["lsl #12", relocText ty l a]
      | none => ["(an unknown modifier's relocation)"]
    else if hasSym t then ["(a modifier with lsl #12)"] else
    match lin t with
    | some (c, [(l, 1)]) => ["lsl #12", relocText "R_AARCH64_ADD_ABS_LO12_NC" l c]
    | _ => ["(an unexpected :lo12: target)"]
  | ⟨_, .ADD_e _ _ (.imm ⟨.hi12 t, .S0⟩)⟩ =>
    match modifierReloc false (.hi12 t) with
    | some (ty, l, a) => ["lsl #12", relocText ty l a]
    | none => ["(an unknown modifier's relocation)"]
  | ⟨_, .LDR _ (.lit (.addr { label }))⟩ | ⟨_, .LDRSW _ (.lit (.addr { label }))⟩ =>
    [relocText "R_AARCH64_LD_PREL_LO19" label 0]
  | _ =>
    let cs := AArch64Asm.AArch64.instrConsts i
    let r := cs.filterMap fun c =>
      (modifierReloc (singleAccess i).isSome c.2).map fun (ty, l, a) => relocText ty l a
    -- A modifier this table does not know can't be matched.
    if r.isEmpty && cs.any (hasSym ·.2) then ["(an unknown modifier's relocation)"] else r

/-- A misplaced GOT modifier GNU `as` accepts (every version so far): `:got_lo12:s`, of a bare
symbol, as the unsigned offset of any single load or store other than the 64-bit `ldr` (which
`as` assembles with `LD64_GOT_LO12_NC`, scaled by 8 whatever the access size). -/
def gotMisuseAssembles (i : Instr) : Bool :=
  !gotForm i && match singleAccess i with
    | some (_, { off := .imm { imm := .lo12 (.sym .got _), index := none }, .. }) => true
    | _ => false

/-- The documented refusals GNU `as` must accept (2.46): the literal loads, the misplaced GOT
modifiers it accepts (`gotMisuseAssembles`), and the misplaced TLS modifiers `modifierWhy`
names (the TP-relative ones in GNU's spelling, `gnuTprel`), so that a broken fixture or printing
(`:gto:`) is not taken for an expected rejection. (`as` rejects the other misplaced GOT
modifiers, in `add`, with writeback, in pairs, with an addend, and the TLS ones
`modifierWhy.tlsOther` names: those may go either way.) -/
def mustAssemble (i : Instr) (why : String) : Bool :=
  why == "a literal load (decision D6)" || (why == modifierWhy.gotWhy && gotMisuseAssembles i) ||
    [modifierWhy.tlsShift, modifierWhy.tlsNoShift, modifierWhy.tlsAddend, modifierWhy.tlsNarrow,
      modifierWhy.tlsLdst].contains why

/-! ## Far symbols

Linked by GNU `ld` only: instructions naming absolute symbols (`ld --defsym`) at the far ends
of their fields' reach, so that the high bits of every displacement are exercised against `ld`.
They are first in `link.s`, linked at `farBase` (`-Ttext`), sample `j` (label `f_j`, symbol
`far_j`) at `farBase + 4 j`. -/

def farBase : Int := 0x110000000

/-- Each sample: the instruction naming `far_j`, and `far_j`'s address given the sample's. -/
def farSamples : List ((ConstExpr → Instr) × (Int → Int)) :=
  let page (v : Int) : Int := v / 4096 * 4096
  let ldst (k : Nat) (t : ConstExpr) : Instr :=
    let a : AddrExpr := ⟨rs .W64 10, .imm ⟨.lo12 t, none⟩⟩
    match k with
    | 0 => ⟨.W64, .LDR (rz .W64 9) (.addr a)⟩
    | 1 => ⟨.W32, .LDR (rz .W32 9) (.addr a)⟩
    | 2 => ⟨.W32, .LDRH (rz .W32 9) a⟩
    | 3 => ⟨.W32, .LDRB (rz .W32 9) a⟩
    | _ => ⟨.W64, .STR (rz .W64 9) a⟩
  -- Branches: the last word in reach either way, and well inside.
  ([fun t => ⟨.W64, .B t⟩, fun t => ⟨.W64, .BL t⟩].flatMap fun mk =>
    [2 ^ 27 - 4, -2 ^ 27, 0x7000000, -0x7000004].map fun d => (mk, (· + d))) ++
  ([fun t => ⟨.W64, .B_cond .NE t⟩, fun t => ⟨.W64, .CBZ (rz .W64 3) t⟩,
      fun t => ⟨.W32, .CBNZ (rz .W32 5) t⟩].flatMap fun mk =>
    [2 ^ 20 - 4, -2 ^ 20, 960 * 1024, -960 * 1024].map fun d => (mk, (· + d))) ++
  ([fun t => ⟨.W64, .TBZ (rz .W64 1) 63 t⟩, fun t => ⟨.W32, .TBNZ (rz .W32 2) 5 t⟩].flatMap fun mk =>
    [2 ^ 15 - 4, -2 ^ 15, 28 * 1024, -28 * 1024].map fun d => (mk, (· + d))) ++
  ([2 ^ 20 - 1, -2 ^ 20, 0xABCDE, -0xABCDF].map fun d =>
    (fun t => ⟨.W64, .ADR (rz .W64 4) t⟩, (· + d))) ++
  -- adrp: the last page in reach forwards, 3 GiB forwards, 256 MiB back, and the last page in
  -- reach backwards, exactly 4 GiB (`farBase` is above 4 GiB).
  ([fun t => ⟨.W64, .ADRP (rz .W64 6) t⟩, fun t => ⟨.W64, .ADRP (rz .W64 7) (.pg_hi21 t)⟩].flatMap fun mk =>
    [fun pc => page pc + (2 ^ 20 - 1) * 4096 + 0x123, fun pc => pc + 0xC0000789,
     fun pc => page pc - 2 ^ 28 + 0x456, fun pc => page pc - 2 ^ 32 + 0xabc].map fun f => (mk, f)) ++
  -- :lo12: with nontrivial low bits, aligned for the access.
  [(fun t => addSubE 0 .W64 8 9 (.imm ⟨.lo12 t, .S0⟩), fun _ => 0x12345ABC),
   (fun t => addSubE 0 .W32 8 9 (.imm ⟨.lo12 t, .S0⟩), fun _ => 0x9876FFF),
   (ldst 0, fun _ => 0x12345FF8), (ldst 1, fun _ => 0x23456AB4), (ldst 2, fun _ => 0x3456FFE),
   (ldst 3, fun _ => 0x456789FF), (ldst 4, fun _ => 0x56789A08)]

def farInstr (j : Nat) : Instr :=
  match farSamples[j]? with
  | some (mk, _) => mk (.label s!"far_{j}")
  | none => ⟨.W64, .NOP⟩

/-- Where `ld` is told to put `.got` (`--section-start`), for the far GOT samples. -/
def gotBase : Int := 0x200000000

/-- The sections of the far GOT samples and their addresses: the last page in reach of
`ADR_GOT_PAGE` forwards from `.got` (whose slots are in its first page), and exactly 4 GiB
back. Only in-range ends: `ld` does not check `ADR_GOT_PAGE`'s range at all (black box, 2.42,
2.45.1 and 2.46: past ±4 GiB the page silently wraps), so the window is a hypothesis the user
must guarantee, and an out-of-range sample would link. `.got` stays above `.text`: below it,
`ld` fails with an internal error. -/
def farGotSections : List (String × Int) :=
  [(".fgot_fwd", gotBase - 2 ^ 32 + 4096), (".fgot_back", gotBase + 2 ^ 32)]

/-- The far GOT samples: in each section of `farGotSections`, `adrp` and `ldr` of the GOT slot of
a symbol of their own (`fg_j`, absolute: `ld --defsym`, at `farGotValue j`). -/
def farGotSamples : List (Nat × (Kraken.Label → Instr)) :=
  [0, 1].flatMap fun sec =>
    [(sec, fun l => ⟨.W64, .ADRP (rz .W64 6) (.pg_hi21 (.sym .got l))⟩),
     (sec, fun l => ⟨.W64, .LDR (rz .W64 7) (.addr ⟨rs .W64 8, .imm ⟨.lo12 (.sym .got l), none⟩⟩)⟩),
     (sec, fun l => ⟨.W64, .ADRP (rz .W64 30) (.pg_hi21 (.sym .got l))⟩)]

/-- The value of `fg_j`: distinct from every other symbol's, so that its slot is the only one
holding it. -/
def farGotValue (j : Nat) : Int := 0x7700000 + 0x48 * j

def farGotInstr (j : Nat) : Instr :=
  match farGotSamples[j]? with
  | some (_, mk) => mk s!"fg_{j}"
  | none => ⟨.W64, .NOP⟩

/-- The section name and the address of far GOT sample `j`, each after the section's earlier
samples. -/
def farGotPlace (j : Nat) : String × Int :=
  match farGotSamples[j]?, (farGotSamples[j]?.bind fun (sec, _) => farGotSections[sec]?) with
  | some (sec, _), some (name, a) =>
    (name, a + 4 * ((farGotSamples.take j).filter (·.1 == sec)).length)
  | _, _ => ("", 0)

/-- The classes of step 20.5's forms (`genAtomic`). -/
def atomicClasses : List String :=
  ["barriers (dmb, clrex)", "ordered and exclusive loads and stores",
   "atomic memory operations, cas, casp"]

/-- The feature a form needs, from its constructor alone (not the checker's): FEAT_PAuth for
`retaa`/`retab`, FEAT_LSE for the atomic memory operations, `cas` and `casp`, FEAT_LRCPC for
`ldapr`; the barriers, ordered accesses and exclusives are Armv8.0 and need none. -/
def neededFeature : Instr → Option Feature
  | ⟨_, .RETA _⟩ => some .pauth
  | ⟨_, .ATOMIC ..⟩ | ⟨_, .ATOMICB ..⟩ | ⟨_, .ATOMICH ..⟩ | ⟨_, .CAS ..⟩ | ⟨_, .CASB ..⟩
  | ⟨_, .CASH ..⟩ | ⟨_, .CASP ..⟩ => some .lse
  | ⟨_, .LDAPR ..⟩ | ⟨_, .LDAPRB ..⟩ | ⟨_, .LDAPRH ..⟩ => some .rcpc
  | _ => none

/-- Every subset of the features, `[]` included. -/
def featureSubsets : List FeatureSet :=
  Feature.all.foldr (fun f acc => acc ++ acc.map (f :: ·)) [[]]

/-- The orderings of a list. -/
def orderings {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (orderings xs).flatMap fun p =>
    (List.range (p.length + 1)).map fun k => p.take k ++ x :: p.drop k

/-- The feature lists the checker is run under: every list of length 0 to 4 over the features,
in every order and with repeats (the command line keeps the list it is given,
`--features=rcpc,lse`; a repeated entry must not stand in for a missing one, `[lse, lse,
pauth]`). -/
def featureLists : List FeatureSet :=
  (List.range 5).flatMap fun n =>
    (List.range n).foldl (fun ls _ => ls.flatMap fun l => Feature.all.map (l ++ [·])) [[]]

#guard featureLists.length == 1 + 3 + 9 + 27 + 81 && featureLists.eraseDups.length == featureLists.length &&
  featureSubsets.all (fun s => (orderings s).all featureLists.contains) && featureLists.contains [.lse, .lse, .pauth]

/-- Why the checker gates `g` wrongly, if it does: under every feature list, it must
refuse `g` with `featureDisabled f` exactly when the subset lacks the feature `f` that `g`
needs (`neededFeature`), and otherwise accept it as one word with no fixup, the same word as
with every feature. -/
def gatingFailure (g : Instr) : Option String := Id.run do
  let .ok ref := checkInstr allFeatures g | return some "refused with every feature"
  for fs in featureLists do
    match neededFeature g, checkInstr fs g with
    | some f, .error (.featureDisabled f') =>
      unless f' == f && !fs.contains f do return some s!"refused for {f'} with {fs}"
    | some f, .ok _ =>
      if !fs.contains f then return some s!"accepted with {fs}, without {f}"
    | none, .error e => return some s!"refused with {fs}: {e}"
    | _, .error e => return some s!"refused with {fs}: {e}"
    | _, _ => pure ()
    if let .ok a := checkInstr fs g then
      unless a.fixups.isEmpty && ref.fixups.isEmpty && a.bytes.length == 4 && a.bytes == ref.bytes do
        return some s!"with {fs}, not the one word with no fixup it is with every feature"
  return none

/-- The Arm ARM's "Load/store exclusive" fields, `size 001000 o2 L o1 Rs o0 Rt2 Rn Rt` (written
here, not taken from the encoder). -/
def exclFieldsWord (size o2 l o1 rs o0 rt2 rn rt : Nat) : Nat :=
  size <<< 30 ||| 0x08000000 ||| o2 <<< 23 ||| l <<< 22 ||| o1 <<< 21 ||| rs <<< 16 |||
    o0 <<< 15 ||| rt2 <<< 10 ||| rn <<< 5 ||| rt

/-- A register's number, 31 for the zero register or `sp`. -/
def zrNo {w} : RegOrZr w → Nat
  | .low .XZR _ => 31
  | .low (.reg x) _ => xregs.idxOf x
def spNo {w} : RegOrSp w → Nat
  | .low .SP _ => 31
  | .low (.reg x) _ => xregs.idxOf x

/-- The word of a store-exclusive or exclusive pair, from the sample's own operands: what `as`
must emit for it, whatever the printer wrote. -/
def exclusiveWord : Instr → Option Nat
  | ⟨w, .STXR s t a⟩ => some (exclFieldsWord (if w == .W64 then 3 else 2) 0 0 0 (zrNo s) 0 31 (spNo a.base) (zrNo t))
  | ⟨_, .STXRB s t a⟩ => some (exclFieldsWord 0 0 0 0 (zrNo s) 0 31 (spNo a.base) (zrNo t))
  | ⟨_, .STXRH s t a⟩ => some (exclFieldsWord 1 0 0 0 (zrNo s) 0 31 (spNo a.base) (zrNo t))
  | ⟨w, .STLXR s t a⟩ => some (exclFieldsWord (if w == .W64 then 3 else 2) 0 0 0 (zrNo s) 1 31 (spNo a.base) (zrNo t))
  | ⟨_, .STLXRB s t a⟩ => some (exclFieldsWord 0 0 0 0 (zrNo s) 1 31 (spNo a.base) (zrNo t))
  | ⟨_, .STLXRH s t a⟩ => some (exclFieldsWord 1 0 0 0 (zrNo s) 1 31 (spNo a.base) (zrNo t))
  | ⟨w, .LDXP t t2 a⟩ => some (exclFieldsWord (if w == .W64 then 3 else 2) 0 1 1 31 0 (zrNo t2) (spNo a.base) (zrNo t))
  | ⟨w, .LDAXP t t2 a⟩ => some (exclFieldsWord (if w == .W64 then 3 else 2) 0 1 1 31 1 (zrNo t2) (spNo a.base) (zrNo t))
  | ⟨w, .STXP s t t2 a⟩ => some (exclFieldsWord (if w == .W64 then 3 else 2) 0 0 1 (zrNo s) 0 (zrNo t2) (spNo a.base) (zrNo t))
  | ⟨w, .STLXP s t t2 a⟩ => some (exclFieldsWord (if w == .W64 then 3 else 2) 0 0 1 (zrNo s) 1 (zrNo t2) (spNo a.base) (zrNo t))
  | _ => none

/-- `casp`'s word from the sample's own fields (`size 001000 0 L 1 Rs o0 11111 Rn Rt`, `size` 0
for W and 1 for X pairs, `L` acquire and `o0` release; written here, not taken from the
encoder): only the first register of each pair has a field. -/
def caspFieldsWord : Instr → Option Nat
  | ⟨w, .CASP o s _ t _ a⟩ =>
    let (l, o0) := match o with
      | .plain => (0, 0) | .acquire => (1, 0) | .release => (0, 1) | .acquireRelease => (1, 1)
    some (exclFieldsWord (if w == .W64 then 1 else 0) 0 l 1 (zrNo s) o0 31 (spNo a.base) (zrNo t))
  | _ => none

-- GNU `objdump` calls `0x08607c83` (`caspa w0, w1, w3, w4, [x4]`, an odd new pair) undefined.
#guard caspFieldsWord ⟨.W32, .CASP .acquire .W0 .W1 .W3 .W4 ⟨.X4⟩⟩ == some 0x08607c83

/-- A word's four bytes, little-endian. -/
def le4 (n : Nat) : List UInt8 := (List.range 4).map fun j => UInt8.ofNat (n >>> (8 * j))

/-- Whether an exclusive's operands are CONSTRAINED UNPREDICTABLE, by the Arm ARM's rules on
its register numbers (written out here, not the checker's verdict): a store-exclusive whose
status register `s` is a transferred register (`s = t`, or `s = t2` in a pair; 31, `wzr`, is a
number like the others) or the base (`s = n`, `n` not 31: with `n = 31` the base is `sp`, not
`wzr`); a load-exclusive pair with `t = t2`. `none` for the other forms. -/
def exclOverlap : Instr → Option Bool
  | ⟨_, .STXR s t a⟩ | ⟨_, .STXRB s t a⟩ | ⟨_, .STXRH s t a⟩ | ⟨_, .STLXR s t a⟩
  | ⟨_, .STLXRB s t a⟩ | ⟨_, .STLXRH s t a⟩ =>
    some (zrNo s == zrNo t || (zrNo s == spNo a.base && spNo a.base != 31))
  | ⟨_, .STXP s t t2 a⟩ | ⟨_, .STLXP s t t2 a⟩ =>
    some (zrNo s == zrNo t || zrNo s == zrNo t2 || (zrNo s == spNo a.base && spNo a.base != 31))
  | ⟨_, .LDXP t t2 _⟩ | ⟨_, .LDAXP t t2 _⟩ => some (zrNo t == zrNo t2)
  | _ => none

/-- The register slots of a form of step 20.5, in the order of its builder (`orderedOps`, ...,
`caspOps`): the numbers of `s` (and `casp`'s `s2`), `t`, `t2` and the base `n`, where it has
them. -/
def slotRegs : Instr → Option (List Nat)
  | ⟨_, .LDAR t a⟩ | ⟨_, .LDARB t a⟩ | ⟨_, .LDARH t a⟩ | ⟨_, .LDAPR t a⟩ | ⟨_, .LDAPRB t a⟩
  | ⟨_, .LDAPRH t a⟩ | ⟨_, .STLR t a⟩ | ⟨_, .STLRB t a⟩ | ⟨_, .STLRH t a⟩ | ⟨_, .LDXR t a⟩
  | ⟨_, .LDXRB t a⟩ | ⟨_, .LDXRH t a⟩ | ⟨_, .LDAXR t a⟩ | ⟨_, .LDAXRB t a⟩
  | ⟨_, .LDAXRH t a⟩ => some [zrNo t, spNo a.base]
  | ⟨_, .STXR s t a⟩ | ⟨_, .STXRB s t a⟩ | ⟨_, .STXRH s t a⟩ | ⟨_, .STLXR s t a⟩
  | ⟨_, .STLXRB s t a⟩ | ⟨_, .STLXRH s t a⟩ => some [zrNo s, zrNo t, spNo a.base]
  | ⟨_, .LDXP t t2 a⟩ | ⟨_, .LDAXP t t2 a⟩ => some [zrNo t, zrNo t2, spNo a.base]
  | ⟨_, .STXP s t t2 a⟩ | ⟨_, .STLXP s t t2 a⟩ => some [zrNo s, zrNo t, zrNo t2, spNo a.base]
  | ⟨_, .ATOMIC _ _ s t a⟩ | ⟨_, .ATOMICB _ _ s t a⟩ | ⟨_, .ATOMICH _ _ s t a⟩
  | ⟨_, .CAS _ s t a⟩ | ⟨_, .CASB _ s t a⟩ | ⟨_, .CASH _ s t a⟩ => some [zrNo s, zrNo t, spNo a.base]
  | ⟨_, .CASP _ s s2 t t2 a⟩ => some [zrNo s, zrNo s2, zrNo t, zrNo t2, spNo a.base]
  | _ => none

/-- `casp`'s two pairs' register numbers. -/
def caspPairsOf : Instr → Option ((Nat × Nat) × (Nat × Nat))
  | ⟨_, .CASP _ s s2 t t2 _⟩ => some ((zrNo s, zrNo s2), (zrNo t, zrNo t2))
  | _ => none

/-! ### The inventory of step 20.5's forms

Independent of the builders (`orderedOps`, ..., `caspOps`): `Form` names each form, by
constructor, size or width, operation and ordering, and `Form.all` lists them from the option
types' own enumerations, each checked complete by an exhaustive `match` (`BarrierOp.idx`, ...,
no wildcard): a new option is a missing arm, then a `#guard` failure until listed. Kraken's
`Operation` is checked to have the 136 constructors this inventory was written against, so a
new constructor fails the build until it is classified here. -/

/-- A size: byte, halfword, word, doubleword. -/
inductive Sz | b | h | w | x
  deriving DecidableEq, Hashable, Repr

/-- A form of step 20.5. -/
inductive Form
  | dmb (o : BarrierOp) | clrex
  | ldar (s : Sz) | ldapr (s : Sz) | stlr (s : Sz) | ldxr (s : Sz) | ldaxr (s : Sz)
  | stxr (s : Sz) | stlxr (s : Sz)
  | ldxp (w : RegWidth) | ldaxp (w : RegWidth) | stxp (w : RegWidth) | stlxp (w : RegWidth)
  | atomic (op : AtomicOp) (o : AtomicOrder) (s : Sz) | cas (o : AtomicOrder) (s : Sz)
  | casp (o : AtomicOrder) (w : RegWidth)
  deriving DecidableEq, Hashable, Repr

def BarrierOp.idx : BarrierOp → Nat
  | .OSHLD => 0 | .OSHST => 1 | .OSH => 2 | .NSHLD => 3 | .NSHST => 4 | .NSH => 5
  | .ISHLD => 6 | .ISHST => 7 | .ISH => 8 | .LD => 9 | .ST => 10 | .SY => 11
def AtomicOp.idx : AtomicOp → Nat | .ADD => 0 | .CLR => 1 | .EOR => 2 | .SET => 3 | .SWP => 4
def AtomicOrder.idx : AtomicOrder → Nat
  | .plain => 0 | .acquire => 1 | .release => 2 | .acquireRelease => 3
def Sz.idx : Sz → Nat | .b => 0 | .h => 1 | .w => 2 | .x => 3
def RegWidth.idx : RegWidth → Nat | .W32 => 0 | .W64 => 1

def invBarriers : List BarrierOp :=
  [.OSHLD, .OSHST, .OSH, .NSHLD, .NSHST, .NSH, .ISHLD, .ISHST, .ISH, .LD, .ST, .SY]
def invOps : List AtomicOp := [.ADD, .CLR, .EOR, .SET, .SWP]
def invOrders : List AtomicOrder := [.plain, .acquire, .release, .acquireRelease]
def invSizes : List Sz := [.b, .h, .w, .x]
def invWidths : List RegWidth := [.W32, .W64]

#guard invBarriers.map BarrierOp.idx == List.range 12
#guard invOps.map AtomicOp.idx == List.range 5
#guard invOrders.map AtomicOrder.idx == List.range 4
#guard invSizes.map Sz.idx == List.range 4
#guard invWidths.map RegWidth.idx == List.range 2

-- Kraken's `Operation` has the 136 constructors `Form.ofInstr` was written against.
open Lean in
#guard_msgs in
#eval show CoreM Unit from do
  let .inductInfo v ← getConstInfo ``Kraken.AArch64.Operation | throwError "not an inductive"
  unless v.ctors.length == 136 do
    throwError s!"Operation has {v.ctors.length} constructors, not 136: classify the new ones in Form.ofInstr"

/-- Every form of step 20.5: 153. -/
def Form.all : List Form :=
  invBarriers.map .dmb ++ [.clrex] ++
  ([Form.ldar, .ldapr, .stlr, .ldxr, .ldaxr, .stxr, .stlxr].flatMap invSizes.map) ++
  ([Form.ldxp, .ldaxp, .stxp, .stlxp].flatMap invWidths.map) ++
  (invOps.flatMap fun op => invOrders.flatMap fun o => invSizes.map (.atomic op o)) ++
  (invOrders.flatMap fun o => invSizes.map (.cas o)) ++
  (invOrders.flatMap fun o => invWidths.map (.casp o))

#guard Form.all.length == 153 && Form.all.eraseDups.length == 153

/-- The size of a 32-bit (`w`) or 64-bit (`x`) register form. -/
def szOf : RegWidth → Sz | .W32 => .w | .W64 => .x

/-- The form of a step 20.5 instruction, from its constructor and width. -/
def Form.ofInstr : Instr → Option Form
  | ⟨_, .DMB o⟩ => some (.dmb o) | ⟨_, .CLREX⟩ => some .clrex
  | ⟨_, .LDARB ..⟩ => some (.ldar .b) | ⟨_, .LDARH ..⟩ => some (.ldar .h)
  | ⟨w, .LDAR ..⟩ => some (.ldar (szOf w))
  | ⟨_, .LDAPRB ..⟩ => some (.ldapr .b) | ⟨_, .LDAPRH ..⟩ => some (.ldapr .h)
  | ⟨w, .LDAPR ..⟩ => some (.ldapr (szOf w))
  | ⟨_, .STLRB ..⟩ => some (.stlr .b) | ⟨_, .STLRH ..⟩ => some (.stlr .h)
  | ⟨w, .STLR ..⟩ => some (.stlr (szOf w))
  | ⟨_, .LDXRB ..⟩ => some (.ldxr .b) | ⟨_, .LDXRH ..⟩ => some (.ldxr .h)
  | ⟨w, .LDXR ..⟩ => some (.ldxr (szOf w))
  | ⟨_, .LDAXRB ..⟩ => some (.ldaxr .b) | ⟨_, .LDAXRH ..⟩ => some (.ldaxr .h)
  | ⟨w, .LDAXR ..⟩ => some (.ldaxr (szOf w))
  | ⟨_, .STXRB ..⟩ => some (.stxr .b) | ⟨_, .STXRH ..⟩ => some (.stxr .h)
  | ⟨w, .STXR ..⟩ => some (.stxr (szOf w))
  | ⟨_, .STLXRB ..⟩ => some (.stlxr .b) | ⟨_, .STLXRH ..⟩ => some (.stlxr .h)
  | ⟨w, .STLXR ..⟩ => some (.stlxr (szOf w))
  | ⟨w, .LDXP ..⟩ => some (.ldxp w) | ⟨w, .LDAXP ..⟩ => some (.ldaxp w)
  | ⟨w, .STXP ..⟩ => some (.stxp w) | ⟨w, .STLXP ..⟩ => some (.stlxp w)
  | ⟨_, .ATOMICB op o ..⟩ => some (.atomic op o .b) | ⟨_, .ATOMICH op o ..⟩ => some (.atomic op o .h)
  | ⟨w, .ATOMIC op o ..⟩ => some (.atomic op o (szOf w))
  | ⟨_, .CASB o ..⟩ => some (.cas o .b) | ⟨_, .CASH o ..⟩ => some (.cas o .h)
  | ⟨w, .CAS o ..⟩ => some (.cas o (szOf w))
  | ⟨w, .CASP o ..⟩ => some (.casp o w)
  | _ => none

/-- How many register slots a form has (`slotRegs`), from the Arm ARM's syntax: the barriers
have none. -/
def Form.slots : Form → Nat
  | .dmb _ | .clrex => 0
  | .ldar _ | .ldapr _ | .stlr _ | .ldxr _ | .ldaxr _ => 2
  | .stxr _ | .stlxr _ | .ldxp _ | .ldaxp _ | .atomic .. | .cas .. => 3
  | .stxp _ | .stlxp _ => 4
  | .casp .. => 5

/-- The feature a form needs (no wildcard: a new form is a missing arm): FEAT_LRCPC for `ldapr`,
FEAT_LSE for the atomic memory operations, `cas` and `casp`, none for the others. -/
def Form.feature : Form → Option Feature
  | .ldapr _ => some .rcpc
  | .atomic .. | .cas .. | .casp .. => some .lse
  | .dmb _ | .clrex | .ldar _ | .stlr _ | .ldxr _ | .ldaxr _ | .stxr _ | .stlxr _ | .ldxp _
  | .ldaxp _ | .stxp _ | .stlxp _ => none

/-- A form's encoding fields, from the Arm ARM's encoding diagrams (no wildcard: a new form is a
missing arm): each field's name, lowest bit, width, and `none` for an operand (a register the
syntax names) or `some v` for a field the form fixes at `v` (opcode bits, the size, the
ordering bits, `dmb`'s option, should-be-one fields). -/
def Form.fields : Form → List (String × Nat × Nat × Option Nat)
  -- `dmb`'s option is `CRm` (the Arm ARM's table), `op2` 101; `clrex`'s `CRm` is 1111, `op2`
  -- 010.
  | .dmb o =>
    let crm := match o with
      | .OSHLD => 1 | .OSHST => 2 | .OSH => 3 | .NSHLD => 5 | .NSHST => 6 | .NSH => 7
      | .ISHLD => 9 | .ISHST => 10 | .ISH => 11 | .LD => 13 | .ST => 14 | .SY => 15
    barrierFields (some crm) 5
  | .clrex => barrierFields (some 15) 2
  | .ldapr s => lseFields s.idx 1 0 (some 31) 1 4
  | .atomic op o s =>
    let (o3, opc) := match op with
      | .ADD => (0, 0) | .CLR => (0, 1) | .EOR => (0, 2) | .SET => (0, 3) | .SWP => (1, 0)
    lseFields s.idx (acq o) (rel o) none o3 opc
  -- `size 00 1 0 00 o2 L o1 Rs o0 Rt2`, from the "Load/store exclusive" and "ordered" tables.
  | .ldar s => exclFields s.idx 1 1 0 (some 31) 1 (some 31)
  | .stlr s => exclFields s.idx 1 0 0 (some 31) 1 (some 31)
  | .ldxr s => exclFields s.idx 0 1 0 (some 31) 0 (some 31)
  | .ldaxr s => exclFields s.idx 0 1 0 (some 31) 1 (some 31)
  | .stxr s => exclFields s.idx 0 0 0 none 0 (some 31)
  | .stlxr s => exclFields s.idx 0 0 0 none 1 (some 31)
  | .ldxp w => exclFields (2 + (A64Oracle.RegWidth.idx w)) 0 1 1 (some 31) 0 none
  | .ldaxp w => exclFields (2 + (A64Oracle.RegWidth.idx w)) 0 1 1 (some 31) 1 none
  | .stxp w => exclFields (2 + (A64Oracle.RegWidth.idx w)) 0 0 1 none 0 none
  | .stlxp w => exclFields (2 + (A64Oracle.RegWidth.idx w)) 0 0 1 none 1 none
  | .cas o s => exclFields s.idx 1 (acq o) 1 none (rel o) (some 31)
  | .casp o w => exclFields (A64Oracle.RegWidth.idx w) 0 (acq o) 1 none (rel o) (some 31)
where
  /-- An ordering's acquire bit (`A`, `L`) and release bit (`R`, `o0`). -/
  acq : AtomicOrder → Nat | .acquire | .acquireRelease => 1 | .plain | .release => 0
  rel : AtomicOrder → Nat | .release | .acquireRelease => 1 | .plain | .acquire => 0
  /-- `110 1010 100 L op0 op1 CRn CRm op2 Rt` (the top-level `op0` 110 and 1010, the system
  class 100): `11010101000000110011 CRm op2 11111`. -/
  barrierFields (crm : Option Nat) (op2 : Nat) : List (String × Nat × Nat × Option Nat) :=
    [("110", 29, 3, some 6), ("1010", 25, 4, some 10), ("100", 22, 3, some 4),
     ("L", 21, 1, some 0), ("op0", 19, 2, some 0), ("op1", 16, 3, some 3), ("CRn", 12, 4, some 3),
     ("CRm", 8, 4, crm), ("op2", 5, 3, some op2), ("Rt", 0, 5, some 31)]
  /-- `size 11 1 V 00 A R 1 Rs o3 opc 00 Rn Rt` (the load/store class's `op0` bits apart). -/
  lseFields (size a r : Nat) (rs : Option Nat) (o3 opc : Nat) :
      List (String × Nat × Nat × Option Nat) :=
    [("size", 30, 2, some size), ("11", 28, 2, some 3), ("1", 27, 1, some 1), ("V", 26, 1, some 0),
     ("00", 24, 2, some 0), ("A", 23, 1, some a), ("R", 22, 1, some r), ("1", 21, 1, some 1),
     ("Rs", 16, 5, rs), ("o3", 15, 1, some o3), ("opc", 12, 3, some opc), ("00", 10, 2, some 0),
     ("Rn", 5, 5, none), ("Rt", 0, 5, none)]
  /-- `size 00 1 0 00 o2 L o1 Rs o0 Rt2 Rn Rt` (`001000`, the load/store class's `op0` bits
  apart): `Rs` is a register (the status, or `cas`'s compare) or 11111, `Rt2` a register (the
  pairs) or 11111. -/
  exclFields (size o2 l o1 : Nat) (rs : Option Nat) (o0 : Nat) (rt2 : Option Nat) :
      List (String × Nat × Nat × Option Nat) :=
    [("size", 30, 2, some size), ("00", 28, 2, some 0), ("1", 27, 1, some 1), ("V", 26, 1, some 0),
     ("00", 24, 2, some 0), ("o2", 23, 1, some o2), ("L", 22, 1, some l), ("o1", 21, 1, some o1),
     ("Rs", 16, 5, rs), ("o0", 15, 1, some o0), ("Rt2", 10, 5, rt2), ("Rn", 5, 5, none),
     ("Rt", 0, 5, none)]

/-- A form's fixed fields as a mask and their value under it (`Form.fields`). -/
def Form.pattern (f : Form) : Nat × Nat :=
  f.fields.foldl (fun (m, v) (_, lo, w, x) => match x with
    | some x => (m ||| ((2 ^ w - 1) <<< lo), v ||| (x <<< lo))
    | none => (m, v)) (0, 0)

/-- Every form with its fixed fields (`Form.pattern`), computed once. -/
def formPatterns : Array (Form × Nat × Nat) := Form.all.toArray.map fun f => (f, f.pattern)

/-- The forms whose fixed fields a word has (`Form.pattern`). -/
def formsOf (w : Nat) : List Form :=
  (formPatterns.filterMap fun (f, m, v) => if w &&& m == v then some f else none).toList

-- No two forms share their fixed fields, and each fits its widths.
#guard Form.all.all fun f => (formsOf f.pattern.2) == [f] &&
  f.fields.all fun (_, _, w, x) => x.all (· < 2 ^ w)

-- Each form's fields are disjoint and cover the word's 32 bits.
#guard Form.all.all fun f =>
  let ms := f.fields.map fun (_, lo, w, _) => (2 ^ w - 1) <<< lo
  ms.foldl (· + ·) 0 == 0xffffffff && ms.foldl (· ||| ·) 0 == 0xffffffff

/-- A form's instruction (no wildcard), at base `b`: `w0`/`x0` and the next registers. -/
def Form.toInstr (b : Nat) : Form → Instr
  | .dmb o => ⟨.W64, .DMB o⟩
  | .clrex => ⟨.W64, .CLREX⟩
  | .ldar .b => ⟨.W32, .LDARB .W0 (base b)⟩ | .ldar .h => ⟨.W32, .LDARH .W0 (base b)⟩
  | .ldar .w => ⟨.W32, .LDAR .W0 (base b)⟩ | .ldar .x => ⟨.W64, .LDAR .X0 (base b)⟩
  | .ldapr .b => ⟨.W32, .LDAPRB .W0 (base b)⟩ | .ldapr .h => ⟨.W32, .LDAPRH .W0 (base b)⟩
  | .ldapr .w => ⟨.W32, .LDAPR .W0 (base b)⟩ | .ldapr .x => ⟨.W64, .LDAPR .X0 (base b)⟩
  | .stlr .b => ⟨.W32, .STLRB .W0 (base b)⟩ | .stlr .h => ⟨.W32, .STLRH .W0 (base b)⟩
  | .stlr .w => ⟨.W32, .STLR .W0 (base b)⟩ | .stlr .x => ⟨.W64, .STLR .X0 (base b)⟩
  | .ldxr .b => ⟨.W32, .LDXRB .W0 (base b)⟩ | .ldxr .h => ⟨.W32, .LDXRH .W0 (base b)⟩
  | .ldxr .w => ⟨.W32, .LDXR .W0 (base b)⟩ | .ldxr .x => ⟨.W64, .LDXR .X0 (base b)⟩
  | .ldaxr .b => ⟨.W32, .LDAXRB .W0 (base b)⟩ | .ldaxr .h => ⟨.W32, .LDAXRH .W0 (base b)⟩
  | .ldaxr .w => ⟨.W32, .LDAXR .W0 (base b)⟩ | .ldaxr .x => ⟨.W64, .LDAXR .X0 (base b)⟩
  | .stxr .b => ⟨.W32, .STXRB .W0 .W1 (base b)⟩ | .stxr .h => ⟨.W32, .STXRH .W0 .W1 (base b)⟩
  | .stxr .w => ⟨.W32, .STXR .W0 .W1 (base b)⟩ | .stxr .x => ⟨.W64, .STXR .W0 .X1 (base b)⟩
  | .stlxr .b => ⟨.W32, .STLXRB .W0 .W1 (base b)⟩ | .stlxr .h => ⟨.W32, .STLXRH .W0 .W1 (base b)⟩
  | .stlxr .w => ⟨.W32, .STLXR .W0 .W1 (base b)⟩ | .stlxr .x => ⟨.W64, .STLXR .W0 .X1 (base b)⟩
  | .ldxp w => ⟨w, .LDXP (rz w 0) (rz w 1) (base b)⟩
  | .ldaxp w => ⟨w, .LDAXP (rz w 0) (rz w 1) (base b)⟩
  | .stxp w => ⟨w, .STXP .W0 (rz w 1) (rz w 2) (base b)⟩
  | .stlxp w => ⟨w, .STLXP .W0 (rz w 1) (rz w 2) (base b)⟩
  | .atomic op o .b => ⟨.W32, .ATOMICB op o .W0 .W1 (base b)⟩
  | .atomic op o .h => ⟨.W32, .ATOMICH op o .W0 .W1 (base b)⟩
  | .atomic op o .w => ⟨.W32, .ATOMIC op o .W0 .W1 (base b)⟩
  | .atomic op o .x => ⟨.W64, .ATOMIC op o .X0 .X1 (base b)⟩
  | .cas o .b => ⟨.W32, .CASB o .W0 .W1 (base b)⟩ | .cas o .h => ⟨.W32, .CASH o .W0 .W1 (base b)⟩
  | .cas o .w => ⟨.W32, .CAS o .W0 .W1 (base b)⟩ | .cas o .x => ⟨.W64, .CAS o .X0 .X1 (base b)⟩
  | .casp o w => ⟨w, .CASP o (rz w 0) (rz w 1) (rz w 2) (rz w 3) (base b)⟩

#guard Form.all.all fun f => Form.ofInstr (f.toInstr 31) == some f && Form.ofInstr (f.toInstr 4) == some f

/-- The feature-gated samples, with their feature: `as` needs its `.arch_extension` for each,
and the checker the feature. FEAT_PAuth's authenticated returns, and every form of the
inventory that needs a feature (`Form.feature`), at the bases `sp` and `x4`. -/
def gated : List (Feature × Instr) :=
  [(.pauth, ⟨.W64, .RETA .A⟩), (.pauth, ⟨.W64, .RETA .B⟩)] ++
  Form.all.flatMap fun f => match f.feature with
    | some ft => [(ft, f.toInstr 31), (ft, f.toInstr 4)]
    | none => []

/-- Whether a form of step 20.5's operands are valid, by the Arm ARM (not the checker): an
exclusive unless `exclOverlap`; `casp` when each pair is an even register and the next; every
other form with register slots always (the LSE overlaps are permitted). -/
def operandsValid (i : Instr) : Option Bool :=
  match exclOverlap i, caspPairsOf i, slotRegs i with
  | some bad, _, _ => some !bad
  | _, some ((s, s2), (t, t2)), _ => some (s % 2 == 0 && s2 == s + 1 && t % 2 == 0 && t2 == t + 1)
  | _, _, some _ => some true
  | _, _, _ => none

/-- Whether a store-exclusive is the permitted one GNU `as` warns of: status `wzr`, base `sp`,
stored register not the zero register (so not an overlap), which the printer must print as its
word. -/
def statusZrSp : Instr → Bool
  | ⟨_, .STXR s t a⟩ | ⟨_, .STXRB s t a⟩ | ⟨_, .STXRH s t a⟩ | ⟨_, .STLXR s t a⟩
  | ⟨_, .STLXRB s t a⟩ | ⟨_, .STLXRH s t a⟩ => zrNo s == 31 && spNo a.base == 31 && zrNo t != 31
  | _ => false

/-- The word of a refused sample of step 20.5's forms, built from its own fields, where its
fields fit the encoding: a CONSTRAINED UNPREDICTABLE exclusive (`exclusiveWord`), and a `casp`
with an odd first register in either pair (its odd `Rs` or `Rt`). The decoder must refuse
each. (A `casp` pair with an even first register and another second has no field for the
second, so its fields are a valid `casp`'s, and no word of its own.) -/
def refusedWord (i : Instr) : Option Nat :=
  if exclOverlap i == some true then exclusiveWord i else
  match caspPairsOf i with
  | some ((s, _), (t, _)) => if s % 2 == 1 || t % 2 == 1 then caspFieldsWord i else none
  | none => none

/-- The CONSTRAINED UNPREDICTABLE exclusives (`exclOverlap`), which GNU `as` warns of and
assembles, the checker must refuse, and the decoder must refuse. -/
def unpredictable (is : Array Inst) : Array Inst :=
  is.filter fun i => exclOverlap i.instr == some true

/-- The mnemonics of step 20.5's forms as `objdump -M no-aliases` prints them, from the Arm
ARM's names (not Kraken's printer): 103. -/
def formMnemonics : List String :=
  let ord := ["", "a", "l", "al"]
  let sz := ["b", "h", ""]
  ["dmb", "clrex", "ldxp", "ldaxp", "stxp", "stlxp"] ++
  (["ldar", "ldapr", "stlr", "ldxr", "ldaxr", "stxr", "stlxr"].flatMap fun m => sz.map (m ++ ·)) ++
  (["ldadd", "ldclr", "ldeor", "ldset", "swp", "cas"].flatMap fun m =>
    ord.flatMap fun o => sz.map (m ++ o ++ ·)) ++
  ord.map ("casp" ++ ·)

#guard formMnemonics.length == 103 && formMnemonics.eraseDups.length == 103

/-- The encoding class of step 20.5's forms a word is in, by the class's fixed opcode bits in
the Arm ARM: "Load/store exclusive", "Load/store ordered" and "Compare and swap" (`size 001000
...`), "Atomic memory operations" (`size 111 0 00 A R 1 Rs o3 opc 00 Rn Rt`), and the
"Barriers" class enclosing `DMB` and `CLREX` (`11010101000000110011 CRm op2 Rt`, `dsb`,
`isb`, `sb` and the others among its siblings). -/
def atomicClass (w : Nat) : Option String :=
  if w &&& 0x3f000000 == 0x08000000 then some "exclusive, ordered and compare and swap"
  else if w &&& 0x3f200c00 == 0x38200000 then some "atomic memory operation"
  else if w &&& 0xfffff000 == 0xd5033000 then some "barrier"
  else none

/-- Why the decoder must refuse a word, whatever any tool says, if it must: by its fields, a
word in one of the forms' encoding classes (`atomicClass`) with no form's fixed fields
(`formsOf`, derived from `Form.fields`: a fixed field off every form's value, such as a
should-be-one field not all ones, an opcode no form has or a `dmb` option with no name; `gen`
probes each form's fixed fields at every value at every operand assignment, `assignmentProbes`);
and, written out, the Arm ARM's
semantic refusals of a form's operand fields (`size 001000 o2 L o1 Rs o0 Rt2 Rn Rt`): a
store-exclusive whose `Rs` is its `Rt`, its `Rt2` (a pair) or its `Rn` (not 31), a
load-exclusive pair with `Rt = Rt2` (CONSTRAINED UNPREDICTABLE), a `casp` with an odd `Rs` or
`Rt`. -/
def byDesignRefusal (w : Nat) : Option String :=
  let f (lo n : Nat) := (w >>> lo) % 2 ^ n
  let (rs, rt2, rn, rt) := (f 16 5, f 10 5, f 5 5, f 0 5)
  match atomicClass w, formsOf w with
  | some c, [] => some s!"in the {c} class, the fixed fields of no form"
  | _, fs =>
    if fs.any (· matches .stxr _ | .stlxr _) && (rs == rt || (rs == rn && rn != 31)) then
      some "a CONSTRAINED UNPREDICTABLE store-exclusive (Rs = Rt, Rt2 or Rn)"
    else if fs.any (· matches .stxp _ | .stlxp _) && (rs == rt || rs == rt2 || (rs == rn && rn != 31)) then
      some "a CONSTRAINED UNPREDICTABLE store-exclusive (Rs = Rt, Rt2 or Rn)"
    else if fs.any (· matches .ldxp _ | .ldaxp _) && rt == rt2 then
      some "a CONSTRAINED UNPREDICTABLE load-exclusive pair (Rt = Rt2)"
    else if fs.any (· matches .casp ..) && (rs % 2 == 1 || rt % 2 == 1) then
      some "a casp with an odd first register"
    else none

-- `cas` with `Rt2 = 0`, `ldapr` with `Rs = 0` and `clrex` with `CRm = 0` are forbidden; a `cas` is not.
#guard (byDesignRefusal 0x88a00081).isSome && (byDesignRefusal 0xf8a0c080).isSome &&
  (byDesignRefusal 0xd503305f).isSome && (byDesignRefusal 0x88a07c81).isNone

/-- `dmb`'s option of a `CRm` value, by the Arm ARM's table (`none`: no name, 0, 4, 8, 12). -/
def crmOption : Nat → Option BarrierOp
  | 1 => some .OSHLD | 2 => some .OSHST | 3 => some .OSH | 5 => some .NSHLD | 6 => some .NSHST
  | 7 => some .NSH | 9 => some .ISHLD | 10 => some .ISHST | 11 => some .ISH | 13 => some .LD
  | 14 => some .ST | 15 => some .SY | _ => none

/-- Why the decoder's reading `d` of word `w` does not round-trip, if it does not: under every
feature list (`featureLists`), the checker must give `w` back for it (one word, no fixup)
exactly when the list has the feature its form needs (`neededFeature`, from the constructor), and refuse
it with `featureDisabled` of that feature otherwise. -/
def roundTripFailure (w : Nat) (d : Instr) : Option String := Id.run do
  for fs in featureLists do
    match neededFeature d, checkInstr fs d with
    | some f, .error (.featureDisabled f') =>
      unless f' == f && !fs.contains f do
        return some s!"decodes to {Print.instr d}, which the checker refuses for {f'} with {fs}"
    | some f, .ok _ =>
      if !fs.contains f then return some s!"decodes to {Print.instr d}, which the checker accepts with {fs}, without {f}"
    | _, .error e => return some s!"decodes to {Print.instr d}, which the checker refuses with {fs} ({e})"
    | _, _ => pure ()
    if let .ok a := checkInstr fs d then
      unless a.fixups.isEmpty && a.bytes == le4 w do
        return some s!"decodes to {Print.instr d}, which encodes to {hexDigits (readLe a.bytes)} with {fs}"
  return none

/-- Why the decoder's reading `d` of word `w` is wrong, if it is: it must be form `f`, and the
checker must give `w` back for it (one word, no fixup). -/
def readingFailure (w : Nat) (f : Form) (d : Instr) : Option String :=
  if Form.ofInstr d != some f then some s!"decodes to {Print.instr d}, not {reprStr f}"
  else roundTripFailure w d

/-- Every word of the classes of step 20.5's forms small enough to check whole (their variable
space at most about 2 ^ 20), against the decoder, in Lean, with no tool: the "Barriers" class
`11010101000000110011 CRm op2 Rt` (4096 words), which the decoder must accept exactly as
`dmb` with a named option (`op2 = 101`, `Rt = 11111`, `crmOption`) and as `clrex` (`CRm =
1111`, `op2 = 010`, `Rt = 11111`); and `casp`, `0 sz 001000 0 L 1 Rs o0 11111 Rn Rt` (2 ^ 18
words), which it must accept exactly when `Rs` and `Rt` are even, as `casp` of width `sz`
with the ordering of `L` and `o0`, the pairs from `Rs` and `Rt` and base `Rn`. The others are
larger (2 ^ 23 and 2 ^ 24) and probed, not checked whole. The failures, and how many words. -/
def exhaustiveFailures : Array String × Nat := Id.run do
  let mut out : Array String := #[]
  let mut n := 0
  for v in [0:4096] do
    let w := 0xd5033000 ||| v
    n := n + 1
    let (crm, op2, rt) := ((v >>> 8) % 16, (v >>> 5) % 8, v % 32)
    let want : Option Form :=
      if op2 == 5 && rt == 31 then (crmOption crm).map .dmb
      else if w == 0xd5033f5f then some .clrex else none
    match want, AArch64Asm.Decode.decodeBytes (le4 w) with
    | none, some d => out := out.push s!"{hexDigits w}: a barrier-class word outside dmb and clrex, decoded as {Print.instr d}"
    | some f, none => out := out.push s!"{hexDigits w}: {reprStr f}, refused"
    | some f, some d => if let some why := readingFailure w f d then out := out.push s!"{hexDigits w}: {why}"
    | none, none => pure ()
  for v in [0:2 ^ 18] do
    let (rt, rn, o0, rs, l, sz) := (v % 32, (v >>> 5) % 32, (v >>> 10) % 2, (v >>> 11) % 32,
      (v >>> 16) % 2, (v >>> 17) % 2)
    let w := (sz <<< 30) ||| 0x08200000 ||| (l <<< 22) ||| (rs <<< 16) ||| (o0 <<< 15) |||
      (31 <<< 10) ||| (rn <<< 5) ||| rt
    n := n + 1
    let o : AtomicOrder := match l, o0 with
      | 0, 0 => .plain | 1, 0 => .acquire | 0, _ => .release | _, _ => .acquireRelease
    let wd : RegWidth := if sz == 1 then .W64 else .W32
    match rs % 2 == 0 && rt % 2 == 0, AArch64Asm.Decode.decodeBytes (le4 w) with
    | false, some d => out := out.push s!"{hexDigits w}: a casp with an odd first register, decoded as {Print.instr d}"
    | true, none => out := out.push s!"{hexDigits w}: a valid casp, refused"
    | true, some d =>
      if let some why := readingFailure w (.casp o wd) d then out := out.push s!"{hexDigits w}: {why}"
      else if caspPairsOf d != some ((rs, rs + 1), (rt, rt + 1)) || (slotRegs d).bind (·.getLast?) != some rn then
        out := out.push s!"{hexDigits w}: decodes to {Print.instr d}, not the pairs from {rs} and {rt} at base {rn}"
    | false, none => pure ()
  return (out, n)

/-- How many probe words `objdump` may abort on (Ubuntu's 2.42 aborts on some), which are left
out of the comparison with it. -/
def maxCrashes : Nat := 64

/-- How many distinct accepted words of each form are mutated: the first in sample order (every
word of every form but `casp`, whose valid space alone is 8192 words). -/
def mutantCap : Nat := 1024

/-- Every value of every field of word `w` (`f`'s fields), the others kept, and, if `joint`,
every value of every pair of `f`'s fixed fields jointly, the others kept. -/
def fieldSweeps (f : Form) (w : Nat) (joint : Bool) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for (_, lo, wd, _) in f.fields do
    let cleared := w &&& ((0xffffffff : Nat) ^^^ ((2 ^ wd - 1) <<< lo))
    for v in [0:2 ^ wd] do out := out.push (cleared ||| (v <<< lo))
  let fixed := (f.fields.filter fun (_, _, _, x) => x.isSome).toArray
  if joint then
    for a in [0:fixed.size] do
      for b in [a + 1:fixed.size] do
        let (_, lo, wd, _) := fixed[a]!
        let (_, lo', wd', _) := fixed[b]!
        let cleared := w &&& ((0xffffffff : Nat) ^^^ ((2 ^ wd - 1) <<< lo) ^^^ ((2 ^ wd' - 1) <<< lo'))
        for v in [0:2 ^ wd] do
          for v' in [0:2 ^ wd'] do out := out.push (cleared ||| (v <<< lo) ||| (v' <<< lo'))
  return out

/-- The operand field of each of a form's register slots (`slotRegs`' order), `none` for
`casp`'s second registers, which have no field. -/
def Form.slotFields : Form → List (Option String)
  | .dmb _ | .clrex => []
  | .ldar _ | .ldapr _ | .stlr _ | .ldxr _ | .ldaxr _ => [some "Rt", some "Rn"]
  | .stxr _ | .stlxr _ | .atomic .. | .cas .. => [some "Rs", some "Rt", some "Rn"]
  | .ldxp _ | .ldaxp _ => [some "Rt", some "Rt2", some "Rn"]
  | .stxp _ | .stlxp _ => [some "Rs", some "Rt", some "Rt2", some "Rn"]
  | .casp .. => [some "Rs", none, some "Rt", none, some "Rn"]

-- Each form's slots name exactly its operand fields (`Form.fields`' `none` ones), once each.
#guard Form.all.all fun f => f.slotFields.length == f.slots &&
  (f.slotFields.filterMap id).mergeSort (· ≤ ·) ==
    ((f.fields.filter fun (_, _, _, x) => x.isNone).map (·.1)).mergeSort (· ≤ ·)

/-- A form's word with its register slots `rs` (`slotRegs`' order) in their operand fields,
from the Arm ARM's fields (`Form.fields`), not the encoder. -/
def Form.operandWord (f : Form) (rs : List Nat) : Nat :=
  (f.slotFields.zip rs).foldl (fun w (n, r) => match n with
    | some n => match f.fields.find? (·.1 == n) with
      | some (_, lo, _, _) => w ||| (r <<< lo)
      | none => w
    | none => w) f.pattern.2

/-- A form's operand assignments (`slotAssignments`, `caspAssignments`), the samples' own. -/
def Form.assignments (f : Form) : List (List Nat) :=
  if f matches .casp .. then caspAssignments else slotAssignments f.slots

/-- The probes of a form's operand assignments: the word of each assignment
(`Form.operandWord`) with each fixed field at each of its values, the others kept, and with
every set of two or more of its reserved register fields (fixed 5-bit `Rs`, `Rt2`, `Rt`) at
every combination of their corrupt values (`0xc8c083df`, `ldar xzr, [x30]` with both `Rs` and
`Rt2` 0, among them); and, at every assignment of corner registers (each 0, 1, 30 or 31) and,
in large mode, at the all-ordinary ones, every value of every field and of every pair of fixed
fields jointly, opcode fields included (`fieldSweeps`; `0xc8df03ff`, `ldar xzr, [sp]` with `o0`
and `Rt2` 0). Distinct. -/
def assignmentProbes (md : Mode) (f : Form) : Array Nat := Id.run do
  let fixed := f.fields.filter fun (_, _, _, x) => x.isSome
  let regs := (fixed.filter fun (n, _, wd, _) => wd == 5 && ["Rs", "Rt2", "Rt"].contains n).toArray
  -- Every subset of two or more reserved register fields.
  let subsets := (List.range (2 ^ regs.size)).filterMap fun m =>
    let sub := (List.range regs.size).filter fun j => (m >>> j) % 2 == 1
    if sub.length ≥ 2 then some (sub.map (regs[·]!)) else none
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array Nat := #[]
  let mut words : Std.HashSet Nat := {}
  for rs in f.assignments do
    let w := f.operandWord rs
    if words.contains w then continue
    words := words.insert w
    for (_, lo, wd, _) in fixed do
      let cleared := w &&& ((0xffffffff : Nat) ^^^ ((2 ^ wd - 1) <<< lo))
      for v in [0:2 ^ wd] do
        let m := cleared ||| (v <<< lo)
        unless seen.contains m do seen := seen.insert m; out := out.push m
    -- Every pair of fixed fields jointly, opcode fields included, at every combination of
    -- values: at every corner assignment (every register 0, 1, 30 or 31: `casp`'s `x0, x1`
    -- among them) and, in large mode, at the all-ordinary ones (every slot its own ordinary
    -- register, even and odd), the others sampled by those.
    if rs.all ([0, 1, 30, 31].contains ·) ||
        (md == .large && rs.eraseDups.length == rs.length && rs.all (· ∉ [0, 30, 31])) then
      for m in fieldSweeps f w true do
        unless seen.contains m do seen := seen.insert m; out := out.push m
    for sub in subsets do
      let cleared := sub.foldl (fun c (_, lo, wd, _) => c &&& ((0xffffffff : Nat) ^^^ ((2 ^ wd - 1) <<< lo))) w
      let combos := sub.foldl (fun acc (_, lo, wd, x) => acc.flatMap fun c =>
        ((List.range (2 ^ wd)).filter (some · != x)).map fun v => c ||| (v <<< lo)) [cleared]
      for m in combos do
        unless seen.contains m do seen := seen.insert m; out := out.push m
  return out

#guard (assignmentProbes .quick (.ldar .x)).contains 0xc8c083df &&
  (assignmentProbes .quick (.ldar .x)).contains 0xc8df83ff &&
  (assignmentProbes .quick (.ldar .x)).contains 0xc8df03ff &&
  (assignmentProbes .quick (.ldapr .x)).contains 0xf8a0c000 &&
  (assignmentProbes .quick (.stxr .x)).contains 0xc81f03e3 &&
  (assignmentProbes .quick (.stxr .x)).contains 0xc81f03e2

/-- Every word cited in a review of this oracle (rounds 13 to 19) and in its guards: `gen`
requires each among the probes, or in a class checked whole (`exhaustiveFailures`), so a
generator change that drops one fails. -/
def regressionWords : List Nat :=
  [0x482500a4, 0x483f7ffc, 0x88a00081, 0xc8007c01, 0xc81f03e2, 0xc81f03e3, 0xc8c083df,
   0xc8df03ff, 0xc8df83ff, 0xd503309e, 0xf8a0c000, 0xf8a0c080, 0xf8bfc2cc, 0xf8bfc3e8,
   0xd503305f, 0x88a07c81, 0x08607c83, 0xd5033b9f, 0xd503309f]


/-- The probe words of the decoder: the single-bit mutants of the distinct accepted words of
step 20.5's forms (at most `mutantCap` of each form) (each word with each of its 32 bits flipped), and every value of every field
(`Form.fields`, all `2 ^ width`) of each form's word at base `x4` (`Form.toInstr`), the other
fields kept, and every value of every pair of its fixed (non-operand) fields jointly; and each
form's operand assignments, the samples' own, crossed with its fixed-field corruptions
(`assignmentProbes`); and the words of the regression set's instructions (`regressionInstrs`)
and their single-bit mutants, in every mode, outside the cap. Distinct, in a fixed order. -/
def probeWords (md : Mode) (is : Array Inst) : Array Nat := Id.run do
  let mut words : Std.HashSet Nat := {}
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array Nat := #[]
  -- The regression instructions' words and their mutants, whatever the samples before them
  -- (in large mode, other samples fill `ldapr`'s cap before `ldapr x12, [x22]`, `0xf8bfc2cc`).
  for (_, i) in regressionInstrs do
    let .ok a := checkInstr allFeatures i | continue
    let w := readLe a.bytes
    for m in #[w] ++ (List.range 32).toArray.map (w ^^^ 1 <<< ·) do
      unless seen.contains m do seen := seen.insert m; out := out.push m
  let mut perForm : Std.HashMap Form Nat := {}
  for i in is do
    unless atomicClasses.contains i.cls do continue
    let .ok a := i.check | continue
    let w := readLe a.bytes
    if words.contains w then continue
    -- At most `mutantCap` words of each form, the first in sample order.
    let some f := Form.ofInstr i.instr | continue
    if perForm.getD f 0 ≥ mutantCap then continue
    perForm := perForm.insert f (perForm.getD f 0 + 1)
    words := words.insert w
    for j in [0:32] do
      let m := w ^^^ (1 <<< j)
      unless seen.contains m do seen := seen.insert m; out := out.push m
  for f in Form.all do
    for m in assignmentProbes md f do
      unless seen.contains m do seen := seen.insert m; out := out.push m
    -- (`gen` fails if the checker refuses `f.toInstr 4`.)
    let .ok a := checkInstr allFeatures (f.toInstr 4) | continue
    for m in fieldSweeps f (readLe a.bytes) true do
      unless seen.contains m do seen := seen.insert m; out := out.push m
  return out

/-! ## Files -/

/-- The header of `cases.s` and `refused.s`: every feature's `.arch_extension`, then `.text`. -/
def header : String := archExtensions Feature.all ++ ".text\n"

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
  let ext := is.filter (·.linked)
  let half := ext.size / 2
  let mut l := header ++ ".globl ext\n.globl ext2\nl_start:\n"
  -- The far samples, first; `ld`'s arguments define their symbols.
  let mut args := s!"-Ttext=0x{hexDigits farBase.toNat}\n"
  let mut fail : UInt32 := 0
  for ((_, at_), j) in farSamples.zipIdx do
    let i := farInstr j
    unless (checkInstr allFeatures i) matches .ok _ do
      IO.eprintln s!"FAIL: the checker refuses the far sample {Print.instr i}"; fail := 1
    l := l ++ s!"f_{j}:\n\t{Print.instr i}\n"
    args := args ++ s!"--defsym=far_{j}=0x{hexDigits (at_ (farBase + 4 * j)).toNat}\n"
  -- The intentional negative samples, the documented refusals (`documented`, from the operands
  -- alone), must stay refused: `as` accepts them, as another instruction.
  for i in is do
    if let (some (why, _), true) := (documented i.instr, i.accepted) then
      IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): the checker accepts a documented refusal ({why})"
      fail := 1
  for (i, j) in ext.zipIdx do
    if j = half then l := l ++ "\t.balign 16\next:\n" ++ String.join (List.replicate 16 "\tnop\n") ++
      "ext2:\n" ++ String.join (List.replicate 16 "\tnop\n")
    l := l ++ s!"i_{i.k}:\n\t{i.text} // i_{i.k}\n"
  -- The far GOT samples, in their own sections, with `.got` at `gotBase`.
  args := args ++ s!"--section-start=.got=0x{hexDigits gotBase.toNat}\n"
  for (name, a) in farGotSections do
    args := args ++ s!"--section-start={name}=0x{hexDigits a.toNat}\n"
  for j in List.range farGotSamples.length do
    let i := farGotInstr j
    unless (checkInstr allFeatures i) matches .ok _ do
      IO.eprintln s!"FAIL: the checker refuses the far GOT sample {Print.instr i}"; fail := 1
    let (name, _) := farGotPlace j
    l := l ++ s!".section {name},\"ax\",@progbits\ng_{j}:\n\t{Print.instr i}\n"
    args := args ++ s!"--defsym=fg_{j}=0x{hexDigits (farGotValue j).toNat}\n"
  IO.FS.writeFile (dir / "link-args.txt") args
  IO.FS.writeFile (dir / "link-extra.txt") (" ".intercalate (farGotSections.map (·.1)) ++ "\n")
  IO.FS.writeFile (dir / "link.s") l
  -- Each feature's gated samples: after every other feature's `.arch_extension` (`gated-F.s`,
  -- which `as` must reject line by line), and after its own alone (`gated-F-on.s`, the same
  -- lines, which `as` must assemble to `gated-F-on.bin`, the words the checker gives with that
  -- feature alone).
  for f in Feature.all do
    let others := Feature.all.filter (· != f)
    let gs := (gated.filter (·.1 == f)).map (·.2)
    let body := String.join (gs.map fun g => s!"\t{Print.instr g}\n")
    -- `.arch armv8-a` first: no feature from the assembler's default target.
    IO.FS.writeFile (dir / s!"gated-{f.name}.s")
      (".arch armv8-a\n" ++ archExtensions others ++ ".text\n" ++ body)
    IO.FS.writeFile (dir / s!"gated-{f.name}-on.s")
      (".arch armv8-a\n" ++ archExtensions [f] ++ ".text\n" ++ body)
    let mut bytes : Array UInt8 := #[]
    for g in gs do
      -- (`gatingFailure`, below, checks the fragments.)
      if let .ok a := checkInstr [f] g then bytes := bytes ++ a.bytes.toArray
    IO.FS.writeBinFile (dir / s!"gated-{f.name}-on.bin") ⟨bytes⟩
  -- The accepted instances printed as their word (`.inst 0x…\t// m`, `AArch64.printInstr`):
  -- the mnemonics `m` of their comments (`inst.s`) and their words (`inst-words.s`), for `as`
  -- to assemble both. The comment must be Kraken's text.
  let words := is.filter fun i => i.accepted && AArch64.printInstr i.instr != Print.instr i.instr
  let mut inst := header
  for i in words do
    match i.text.splitOn "\t// " with
    | [w, m] =>
      unless w.startsWith ".inst 0x" && w.length == 16 && m == Print.instr i.instr &&
          (exclusiveWord i.instr).map (fun n => ".inst 0x" ++
            String.ofList (List.replicate (8 - (hexDigits n).length) '0') ++ hexDigits n) == some w do
        IO.eprintln s!"FAIL: [i_{i.k}] {i.text}: not `.inst` and the word of its fields with Kraken's text ({Print.instr i.instr}) in a comment"
        fail := 1
      inst := inst ++ s!"i_{i.k}:\n\t{m} // i_{i.k}\n"
    | _ =>
      IO.eprintln s!"FAIL: [i_{i.k}] {i.text}: printed as a word without one mnemonic comment"
      fail := 1
  IO.FS.writeFile (dir / "inst.s") inst
  IO.FS.writeFile (dir / "inst-words.s") (header ++ String.join (words.toList.map fun i =>
    s!"i_{i.k}:\n\t{i.text} // i_{i.k}\n"))
  -- Every refused sample of step 20.5's forms whose fields fit the encoding (`refusedWord`):
  -- the decoder must refuse the word of its fields. The malformed `casp` words (the ones `as`
  -- never emits) go to `malformed.s`, as `.inst`, for `objdump` to call undefined.
  let mut malformed : Array Nat := #[]
  let mut nref := 0
  for i in is do
    unless atomicClasses.contains i.cls && !i.accepted do continue
    let some w := refusedWord i.instr | continue
    nref := nref + 1
    if let some d := AArch64Asm.Decode.decodeBytes (le4 w) then
      IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): the word of its fields {hexDigits w} decodes to {Print.instr d}"
      fail := 1
    if (caspPairsOf i.instr).isSome && !malformed.contains w then malformed := malformed.push w
  IO.FS.writeFile (dir / "malformed.s") (".text\n" ++ String.join (malformed.toList.map fun w =>
    s!"\t.inst 0x{hexDigits w}\n"))
  IO.println s!"a64-encoding-oracle: the decoder refuses the words of the fields of all {nref} refused samples whose fields fit the encoding ({malformed.size} distinct malformed casp words)"
  -- The probe words (`probeWords`: the single-bit mutants and the field sweeps), as `.inst` (`mutants.s`), for
  -- `objdump` to decode (`refusals` checks the decoder against it); and the decoder's reading of
  -- each, where it is one of step 20.5's forms, else the word (`mutants-dec.s`), for `as` to
  -- assemble back to the probes.
  let ms := probeWords m is
  -- Every probe forbidden by its fields (`byDesignRefusal`) the decoder refuses, with no tool.
  let mut nDesign : Std.HashMap String Nat := {}
  let mut nDesignDecoded := 0
  for w in ms do
    if let some why := byDesignRefusal w then
      nDesign := nDesign.insert why (nDesign.getD why 0 + 1)
      if let some d := AArch64Asm.Decode.decodeBytes (le4 w) then
        IO.eprintln s!"FAIL: probe {hexDigits w}: forbidden by its fields ({why}), but the decoder decodes {Print.instr d}"
        fail := 1; nDesignDecoded := nDesignDecoded + 1
  IO.println s!"a64-encoding-oracle: {nDesign.fold (fun a _ n => a + n) 0} of the {ms.size} probe words are forbidden by their fields, and the decoder decodes {nDesignDecoded} of them"
  for (why, n) in nDesign.toList.mergeSort (fun a b => a.1 ≤ b.1) do IO.println s!"  {n}: {why}"
  -- Every probe the decoder accepts round-trips through the checker under every feature
  -- subset (`roundTripFailure`).
  let mut nTrip := 0
  let mut tripFails : Array String := #[]
  for w in ms do
    if let some d := AArch64Asm.Decode.decodeBytes (le4 w) then
      nTrip := nTrip + 1
      if let some why := roundTripFailure w d then tripFails := tripFails.push s!"probe {hexDigits w}: {why}"
  for f in tripFails.toList.take 50 do IO.eprintln s!"FAIL: {f}"
  unless tripFails.isEmpty do fail := 1
  IO.println s!"a64-encoding-oracle: all {nTrip} probe words the decoder accepts re-encode to themselves under exactly the feature lists with the features their forms need ({tripFails.size} failures)"
  -- Every legal probe (some form's fixed fields, `formsOf`, and not refused by
  -- `byDesignRefusal`) the decoder reads as one of those forms, with no tool: `objdump`
  -- calling it undefined, or aborting on it, is no evidence it may be refused.
  let mut nLegal := 0
  let mut legalFails : Array String := #[]
  for w in ms do
    let fs := formsOf w
    if fs.isEmpty || (byDesignRefusal w).isSome then continue
    nLegal := nLegal + 1
    match AArch64Asm.Decode.decodeBytes (le4 w) with
    | none => legalFails := legalFails.push s!"probe {hexDigits w}: has the fixed fields of {fs.map reprStr} and no refused operands, but the decoder refuses it"
    | some d =>
      unless (Form.ofInstr d).any fs.contains do
        legalFails := legalFails.push s!"probe {hexDigits w}: has the fixed fields of {fs.map reprStr}, but decodes to {Print.instr d}"
  for f in legalFails.toList.take 50 do IO.eprintln s!"FAIL: {f}"
  unless legalFails.isEmpty do fail := 1
  IO.println s!"a64-encoding-oracle: the decoder reads all {nLegal} legal probe words (a form's fixed fields, operands allowed) as their forms ({legalFails.size} failures)"
  -- Each form's fixed-field words are among the probes (above), and the checker's word of each
  -- form has the form's fixed fields (`Form.pattern`).
  let mut nFixed := 0
  let probeSet : Std.HashSet Nat := ms.foldl (·.insert ·) {}
  for f in Form.all do
    -- Each form's operand assignments crossed with its fixed-field corruptions are probes.
    let ws := assignmentProbes m f
    nFixed := nFixed + ws.size
    unless ws.all probeSet.contains do
      IO.eprintln s!"FAIL: {reprStr f}: its operand assignments crossed with its fixed-field corruptions are not all probes"; fail := 1
    let (m, v) := f.pattern
    match checkInstr allFeatures (f.toInstr 4) with
    | .ok a =>
      unless readLe a.bytes &&& m == v do
        IO.eprintln s!"FAIL: {reprStr f}: the checker's word {hexDigits (readLe a.bytes)} lacks the form's fixed fields"; fail := 1
    | .error e => IO.eprintln s!"FAIL: {reprStr f}: the checker refuses {Print.instr (f.toInstr 4)} ({e})"; fail := 1
  IO.println s!"a64-encoding-oracle: the probes hold every form's operand assignments (every equality pattern of its register slots, each class at 0, ordinary even or odd, 30 or 31) crossed with every value of each fixed field, every joint corruption of its reserved register fields, and every pair of fixed fields jointly at the corner assignments{if m == .large then " and the all-ordinary ones" else ""} ({nFixed} words)"
  -- The classes small enough to check whole (`exhaustiveFailures`).
  -- The regression set: every word cited in a review among the probes or in a class checked
  -- whole, every cited instruction among the samples.
  let wholeClass (w : Nat) : Bool := atomicClass w == some "barrier" || w &&& 0xbfa07c00 == 0x08207c00
  let texts : Std.HashSet String := is.foldl (fun acc i => acc.insert (Print.instr i.instr)) {}
  for w in regressionWords do
    unless probeSet.contains w || wholeClass w do
      IO.eprintln s!"FAIL: the regression word {hexDigits w} is no probe"; fail := 1
  for t in regressionTexts do
    unless texts.contains t do
      IO.eprintln s!"FAIL: the regression instruction {t} is no sample"; fail := 1
  IO.println s!"a64-encoding-oracle: the regression set's {regressionWords.length} words are probes (or in a class checked whole) and its {regressionTexts.length} instructions samples"
  let (exFails, exN) := exhaustiveFailures
  for f in exFails.toList.take 50 do IO.eprintln s!"FAIL: {f}"
  unless exFails.isEmpty do fail := 1
  IO.println s!"a64-encoding-oracle: the decoder reads all {exN} words of the barrier and casp classes as the Arm ARM says ({exFails.size} failures)"
  IO.FS.writeFile (dir / "mutants.s") (".text\n" ++ String.join (ms.toList.map fun w =>
    s!"\t.inst 0x{hexDigits w}\n"))
  IO.FS.writeFile (dir / "mutants-dec.s") (header ++ String.join (ms.toList.map fun w =>
    match AArch64Asm.Decode.decodeBytes (le4 w) with
    | some d => if (Form.ofInstr d).isSome then s!"\t{Print.instr d}\n" else s!"\t.inst 0x{hexDigits w}\n"
    | none => s!"\t.inst 0x{hexDigits w}\n"))
  -- The refused exclusives (`unpredictable`): `as` must warn of each, and, without
  -- `--fatal-warnings`, give words the decoder refuses (`refusals`).
  IO.FS.writeFile (dir / "unpredictable.s") (header ++ String.join ((unpredictable is).toList.map
    fun i => s!"\t{i.text} // i_{i.k}\n"))
  let nAcc := (is.filter (·.accepted)).size
  IO.println s!"a64-encoding-oracle: {is.size} samples: {nAcc} accepted ({words.size} printed as their word), {is.size - nAcc} refused ({(unpredictable is).size} CONSTRAINED UNPREDICTABLE exclusives); {gated.length} feature-gated; {farSamples.length} far and {farGotSamples.length} far GOT (linked only)"
  -- The gating, under every feature list: of each gated form, which must need its
  -- feature, and of every accepted sample of step 20.5's forms (the Armv8.0 ones need none).
  let mut gatings := 0
  -- Every form of the inventory that needs a feature has its gated samples (by `Form.ofInstr`,
  -- not the mnemonic), under that feature, and no other form has any.
  let gatedForms := gated.filterMap fun (ft, g) => (Form.ofInstr g).map (·, ft)
  for f in Form.all do
    let here := gatedForms.filter (·.1 == f)
    match f.feature with
    | some ft =>
      if here.isEmpty || here.any (·.2 != ft) then
        IO.eprintln s!"FAIL: {reprStr f}: needs {ft}, but has no gated sample under it"; fail := 1
    | none =>
      unless here.isEmpty do
        IO.eprintln s!"FAIL: {reprStr f}: needs no feature, but is gated"; fail := 1
    if neededFeature (f.toInstr 31) != f.feature then
      IO.eprintln s!"FAIL: {reprStr f}: neededFeature and Form.feature differ"; fail := 1
  for (f, g) in gated do
    gatings := gatings + 1
    if neededFeature g != some f then
      IO.eprintln s!"FAIL: the gated {Print.instr g} needs {neededFeature g}, not {f}"; fail := 1
    if let some why := gatingFailure g then
      IO.eprintln s!"FAIL: the checker gates {Print.instr g} wrongly: {why}"; fail := 1
  for i in is do
    unless atomicClasses.contains i.cls do continue
    if i.accepted then
      gatings := gatings + 1
      if let some why := gatingFailure i.instr then
        IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): the checker gates it wrongly: {why}"; fail := 1
      -- Its word, decoded, round-trips (`roundTripFailure`) like every word the decoder accepts.
      if let .ok a := checkInstr allFeatures i.instr then
        match AArch64Asm.Decode.decodeBytes a.bytes with
        | some d => if let some why := roundTripFailure (readLe a.bytes) d then
            IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): its word {why}"; fail := 1
        | none => IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): the decoder refuses its word"; fail := 1
    -- A refused one has invalid operands (an overlap, a `casp` pair): `unencodable` under
    -- every feature list, never `featureDisabled`.
    else
      for fs in featureLists do
        unless checkInstr fs i.instr matches .error (.unencodable _) do
          IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): refused with every feature, but not as unencodable with {fs}"
          fail := 1
    -- Accepted exactly when its operands are valid (`operandsValid`: not an exclusive overlap,
    -- `casp`'s pairs even and next); the permitted status `wzr`, base `sp` (`statusZrSp`)
    -- printed as its word, and no other.
    match operandsValid i.instr with
    | some ok =>
      if i.accepted != ok then
        IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): {if ok then "refused, valid operands" else "accepted, invalid operands (an overlap or a casp pair)"}"
        fail := 1
    | none =>
      if !(i.instr matches ⟨_, .DMB _⟩ || i.instr matches ⟨_, .CLREX⟩) then
        IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): no operand rule"; fail := 1
    if statusZrSp i.instr != (AArch64.printInstr i.instr != Print.instr i.instr) then
      IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): {if statusZrSp i.instr then "not" else ""} printed as its word, as status wzr with base sp is"
      fail := 1
  IO.println s!"a64-encoding-oracle: the checker gates {gatings} forms right under all {featureLists.length} feature lists (every list of length 0 to 4, in every order, with repeats)"
  -- Every form of the inventory (`Form.all`, independent of the builders) is sampled: with
  -- every equality pattern of its register slots but `casp`'s; every value in each slot
  -- (`slotValues`) in an accepted sample; and `casp` with all 32 × 32 values of each pair, the
  -- other a valid one. Each is read back from the samples' operands.
  let mut pats : Std.HashMap Form (Std.HashSet (List Nat × Option Nat)) := {}
  let mut tuples : Std.HashMap Form (Std.HashSet (List Nat)) := {}
  let mut vals : Std.HashMap (Form × Nat) (Std.HashSet Nat) := {}
  -- `casp`'s samples, by form, pairs and base (for `caspSweeps`).
  let mut caspSeen : Std.HashSet (Form × Nat × Nat × Nat × Nat × Nat) := {}
  let mut kinds : Std.HashMap (Form × Bool) (Std.HashSet (String × String)) := {}
  let mut validSpace : Std.HashMap Form (Std.HashSet (Nat × Nat × Nat)) := {}
  let mut seen : Std.HashSet Form := {}
  let validPair (a b : Nat) : Bool := a % 2 == 0 && b == a + 1
  for i in is do
    unless atomicClasses.contains i.cls do continue
    let some f := Form.ofInstr i.instr
      | IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): not a form of the inventory"; fail := 1; continue
    seen := seen.insert f
    if let some rs := slotRegs i.instr then
      if rs.length != f.slots then
        IO.eprintln s!"FAIL: [i_{i.k}] {i.text}: {rs.length} register slots, not {f.slots}"; fail := 1
      pats := pats.insert f ((pats.getD f {}).insert (patternOf rs))
      tuples := tuples.insert f ((tuples.getD f {}).insert rs)
      -- The probes' field packer (`Form.operandWord`) agrees with the encoder on each accepted one.
      if let .ok a := i.check then
        unless readLe a.bytes == f.operandWord rs do
          IO.eprintln s!"FAIL: [i_{i.k}] {i.text}: the encoder's word {hexDigits (readLe a.bytes)}, not the fields' {hexDigits (f.operandWord rs)}"; fail := 1
      if i.accepted then
        for (v, j) in rs.zipIdx do vals := vals.insert (f, j) ((vals.getD (f, j) {}).insert v)
    if let some ((c, c2), (t, t2)) := caspPairsOf i.instr then
      let base := ((slotRegs i.instr).bind (·.getLast?)).getD 0
      let atSp := base == 31
      caspSeen := caspSeen.insert (f, c, c2, t, t2, base)
      kinds := kinds.insert (f, atSp) ((kinds.getD (f, atSp) {}).insert (pairKind c c2, pairKind t t2))
      if validPair c c2 && validPair t t2 then
        if let some [_, _, _, _, b] := slotRegs i.instr then
          validSpace := validSpace.insert f ((validSpace.getD f {}).insert (c, t, b))
  let mut npat := 0
  let mut nval := 0
  for f in Form.all do
    unless seen.contains f do
      IO.eprintln s!"FAIL: {reprStr f}: a form of step 20.5 with no sample"; fail := 1; continue
    for j in [0:f.slots] do
      let want := slotValues (f matches .casp ..) j
      let got := vals.getD (f, j) {}
      nval := nval + want.length
      let missing := want.filter (!got.contains ·)
      unless missing.isEmpty do
        IO.eprintln s!"FAIL: {reprStr f}: register slot {j} has no accepted sample of {missing}"; fail := 1
    if f matches .casp .. then
      -- Every sweep at every base, read back from the samples' operands.
      for (name, ps) in caspSweeps do
        for base in caspBases do
          let n := (ps.filter fun (c, c2, t, t2) => caspSeen.contains (f, c, c2, t, t2, base)).length
          npat := npat + n
          unless n == ps.length do
            IO.eprintln s!"FAIL: {reprStr f}: {n} of the {ps.length} samples of {name}, at base {base}"; fail := 1
      -- The whole valid space: each valid compare pair, each valid new pair, each base.
      let n := (validSpace.getD f {}).size
      npat := npat + n
      unless n == 16 * 16 * 32 do
        IO.eprintln s!"FAIL: {reprStr f}: {n} of the 16 × 16 × 32 valid compare pairs, new pairs and bases"; fail := 1
      for (atSp, place) in [(false, "an ordinary base"), (true, "base sp")] do
        for k in invalidKinds do
          for k' in invalidKinds do
            npat := npat + 1
            unless (kinds.getD (f, atSp) {}).contains (k, k') do
              IO.eprintln s!"FAIL: {reprStr f}: no sample with a compare pair {k} and a new pair {k'}, at {place}"; fail := 1
    if f.slots > 0 then
      -- Every operand assignment (`slotAssignments`, `caspAssignments`), read back from the
      -- samples' operands.
      let want := if f matches .casp .. then caspAssignments else slotAssignments f.slots
      let got := tuples.getD f {}
      let n := (want.filter got.contains).length
      npat := npat + n
      unless n == want.length do
        IO.eprintln s!"FAIL: {reprStr f}: {n} of the {want.length} operand assignments of its {f.slots} register slots"; fail := 1
      -- Independently of the generator: the samples' partitions of the `k` slots must be all
      -- `bell k` of them, and their partitions with no block or one block register 31 all
      -- `bell (k + 1)` (a partition into `j` blocks has `j + 1` choices, and
      -- `Σ_j S(k, j) (j + 1) = B(k + 1)`).
      let set := (pats.getD f {}).toList
      let rgss := (set.map (·.1)).eraseDups
      let k := f.slots
      npat := npat + set.length
      unless rgss.all (isRgs k) && set.all (fun (r, z) => (z.all (· < r.foldl max 0 + 1))) &&
          rgss.length == bell k && set.length == bell (k + 1) do
        IO.eprintln s!"FAIL: {reprStr f}: {rgss.length} of the B({k}) = {bell k} partitions of its {k} register slots, {set.length} of the B({k + 1}) = {bell (k + 1)} patterns with register 31"
        fail := 1
  IO.println s!"a64-encoding-oracle: all {Form.all.length} forms of step 20.5 sampled ({seen.size} seen), with every equality pattern of their register slots and casp's pairs swept ({npat} patterns and pairs), every value of each slot accepted ({nval} values), and the checker agrees with the operand rules on each sample"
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

/-- `readelf -rW` output: the relocations, the number the section headers declare, and any
relocation row that does not parse. -/
def parseRelocs (s : String) : Array Reloc × Nat × Array String := Id.run do
  let mut out := #[]
  let mut declared := 0
  let mut bad := #[]
  for line in s.splitOn "\n" do
    let ws := words line
    if line.startsWith "Relocation section" then
      match (ws.dropWhile (· ≠ "contains")).drop 1 with
      | n :: _ => declared := declared + (n.toNat?.getD 0)
      | [] => bad := bad.push line
      continue
    -- A row: a hexadecimal offset, the info word, the type, and then a symbol with an addend,
    -- or (no symbol) just the addend.
    match ws with
    | off :: info :: ty :: rest =>
      if (parseHex off).isNone || (parseHex info).isNone then continue
      let some o := parseHex off | continue
      unless ty.startsWith "R_AARCH64_" do bad := bad.push line; continue
      match rest with
      | [_, sym, sign, add] =>
        if let some a := parseHex add then
          out := out.push { offset := o, type := ty, sym, addend := if sign = "-" then -(a : Int) else a }
        else bad := bad.push line
      | [add] =>
        if let some a := parseHex add then out := out.push { offset := o, type := ty, sym := "", addend := a }
        else bad := bad.push line
      | _ => bad := bad.push line
    | _ => if (line.splitOn "R_AARCH64").length > 1 then bad := bad.push line
  return (out, declared, bad)

def allKinds : List RelocKind := [.call26, .jump26, .condbr19, .tstbr14, .adrPrelLo21,
  .adrPrelPgHi21, .addAbsLo12Nc, .ldst8AbsLo12Nc, .ldst16AbsLo12Nc, .ldst32AbsLo12Nc,
  .ldst64AbsLo12Nc, .abs64, .abs32, .prel32, .prel64, .adrGotPage, .ld64GotLo12Nc,
  .tlsleAddTprelHi12, .tlsleAddTprelLo12Nc, .tlsieAdrGottprelPage21, .tlsieLd64GottprelLo12Nc,
  .tlsdescAdrPage21, .tlsdescLd64Lo12, .tlsdescAddLo12, .tlsdescCall]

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

Every fully resolved word (ours, `as`'s with its relocations, and `ld`'s) must decode
(`AArch64Asm.Decode.decodeBytes`) to `AArch64Asm.Decode.normalise S pc` of the sample, its
targets resolved with the symbol map `S` (`withLink L G T I D`: the labels, their GOT slots,
their thread-pointer offsets, those offsets' GOT slots and their TLS descriptors), at address
`pc`. -/

/-- Whether `bs`, at `pc` with the symbol map `S`, decodes to the sample's normal form. -/
def decodesTo (S : AArch64Asm.Decode.SymMap) (pc : Int) (i : Instr) (bs : List UInt8) : Bool :=
  AArch64Asm.Decode.decodeBytes bs == some (AArch64Asm.Decode.normalise S pc i)

/-! ## Compare -/

/-- A placement for the full resolution: the external symbols at `sym`, and some entries of
the other tables (`withLink`): GOT slots at `got`, thread-pointer offsets at `tprel`, their GOT
slots at `gottprel` and TLS descriptors at `tlsdesc` (the others at `slotOf`, `tprelOf`,
`gottprelOf` and `tlsdescOf` of their symbol's address). -/
structure Placement where
  sym : Kraken.Label → Option Int
  got : Kraken.Label → Option Int := fun _ => none
  tprel : Kraken.Label → Option Int := fun _ => none
  gottprel : Kraken.Label → Option Int := fun _ => none
  tlsdesc : Kraken.Label → Option Int := fun _ => none
  deriving Inhabited

/-- The GOT slot of the symbol at `x`, unless a placement says otherwise: 8-aligned, in reach,
apart from the symbol, and different for the words of a 128 KiB window. -/
def slotOf (x : Int) : Int := 0x100000 + 8 * (x / 4 % 0x8000)

/-- The thread-pointer offset, its GOT slot and the TLS descriptor of the symbol at `x`,
unless a placement says otherwise: the offset in `TLSLE_ADD_TPREL_HI12`'s range, the slots
8-aligned (a descriptor is two), in reach, apart from the symbol and the other tables, and
different for the words of a 128 KiB window. -/
def tprelOf (x : Int) : Int := 0x10 + 0x123 * (x / 4 % 0x8000)
def gottprelOf (x : Int) : Int := 0x200000 + 8 * (x / 4 % 0x8000)
def tlsdescOf (x : Int) : Int := 0x300000 + 16 * (x / 4 % 0x8000)

/-- The symbol map of a placement, with the labels at `L`. -/
def Placement.map (P : Placement) (L : Kraken.Label → Option Int) : AArch64Asm.Decode.SymMap :=
  let L' : Kraken.Label → Option Int := fun s =>
    if s = ".text" then some 0 else (L s).orElse fun _ => P.sym s
  let or (t : Kraken.Label → Option Int) (f : Int → Int) : Kraken.Label → Option Int :=
    fun s => (t s).orElse fun _ => (L' s).map f
  withLink L' (or P.got slotOf) (or P.tprel tprelOf) (or P.gottprel gottprelOf)
    (or P.tlsdesc tlsdescOf)

/-- Where the external symbols are placed for the full resolution: far away (but in reach of
`adrp`, `b`, `bl`, and aligned for every `:lo12:` access) and close to the instance (in reach of
every field). -/
def placements (pc : Int) : List Placement :=
  [{ sym := fun s => if s = "ext2" then some 0x80040 else some 0x80000 },
   { sym := fun s => if s = "ext2" then some (pc / 16 * 16 + 0x80) else some (pc / 16 * 16 + 0x40) }]

/-- For a fixup against an external symbol at `P`, the values `S + A` at its field's ends: the
last in reach and the first out of it either way, and (for the branches) a misaligned one. -/
def boundaryTargets (kind : RelocKind) (P : Int) : List Int :=
  let page (v : Int) : Int := v / 4096 * 4096
  let ends (lim step : Int) : List Int := [lim - step, lim, -lim, -lim - step]
  match kind with
  | .call26 | .jump26 => (ends (2 ^ 27) 4 ++ [2, -2]).map (P + ·)
  | .condbr19 => (ends (2 ^ 20) 4 ++ [2, -2]).map (P + ·)
  | .tstbr14 => (ends (2 ^ 15) 4 ++ [2, -2]).map (P + ·)
  | .adrPrelLo21 => (ends (2 ^ 20) 1).map (P + ·)
  | .adrPrelPgHi21 | .adrGotPage | .tlsieAdrGottprelPage21 | .tlsdescAdrPage21 =>
    (ends (2 ^ 20) 1).map (page P + 4096 * · + 0x123)
  | .ldst16AbsLo12Nc | .ldst32AbsLo12Nc | .ldst64AbsLo12Nc | .ld64GotLo12Nc
  | .tlsieLd64GottprelLo12Nc | .tlsdescLd64Lo12 => [0x80001, 0x80002, 0x80004]
  -- `TPREL_HI12`: `[0, 2^24)`, both ends and one past each; the place doesn't matter.
  | .tlsleAddTprelHi12 => [0, 2 ^ 24 - 1, 2 ^ 24, -1]
  | _ => []

/-- The placements of `f`'s external symbols at its fields' ends (`boundaryTargets`), the other
external symbol far; for a GOT or TLS kind, of the symbol's entry in its table. -/
def boundaryPlacements (L : Kraken.Label → Option Int) (pc : Int) (f : Fragment RelocKind) :
    List Placement :=
  let far := (placements pc).head!
  f.fixups.flatMap fun x =>
    if (L x.symbol).isSome then [] else
    (boundaryTargets x.kind (pc + x.offset)).map fun t =>
      let at_ : Kraken.Label → Option Int := fun s => if s = x.symbol then some (t - x.addend) else none
      match x.kind.targetClass with
      | .plain => { sym := fun s => (at_ s).orElse fun _ => far.sym s }
      | .got => { far with got := at_ }
      | .tprel => { far with tprel := at_ }
      | .gottprel => { far with gottprel := at_ }
      | .tlsdesc => { far with tlsdesc := at_ }

/-- Whether a fixup can resolve with the symbol (or its table entry) at `S`, the fixup at `P`:
the field ranges and alignments of AAELF64's relocation tables, independently of
`RelocKind.apply`. -/
def expectResolves (kind : RelocKind) (S A P : Int) : Bool :=
  let x := S + A
  let d := x - P
  let page (v : Int) : Int := v / 4096
  match kind with
  | .call26 | .jump26 => d % 4 = 0 && -2 ^ 27 ≤ d && d < 2 ^ 27
  | .condbr19 => d % 4 = 0 && -2 ^ 20 ≤ d && d < 2 ^ 20
  | .tstbr14 => d % 4 = 0 && -2 ^ 15 ≤ d && d < 2 ^ 15
  | .adrPrelLo21 => -2 ^ 20 ≤ d && d < 2 ^ 20
  | .adrPrelPgHi21 | .adrGotPage | .tlsieAdrGottprelPage21 | .tlsdescAdrPage21 =>
    let pd := page x - page P; -2 ^ 20 ≤ pd && pd < 2 ^ 20
  | .addAbsLo12Nc | .ldst8AbsLo12Nc | .tlsleAddTprelLo12Nc | .tlsdescAddLo12 => true
  | .ldst16AbsLo12Nc => x % 2 = 0
  | .ldst32AbsLo12Nc => x % 4 = 0
  | .ldst64AbsLo12Nc | .ld64GotLo12Nc | .tlsieLd64GottprelLo12Nc | .tlsdescLd64Lo12 => x % 8 = 0
  | .tlsleAddTprelHi12 => 0 ≤ x && x < 2 ^ 24
  | _ => true

def compare (m : Mode) (seed : Nat) (dir : System.FilePath) : IO UInt32 := do
  let text ← IO.FS.readBinFile (dir / "text.bin")
  let syms := parseSyms (← IO.FS.readFile (dir / "syms.txt"))
  let (relocs, declared, unparsed) := parseRelocs (← IO.FS.readFile (dir / "relocs.txt"))
  let relocAt : Std.HashMap Nat (List Reloc) :=
    relocs.foldl (fun acc r => acc.insert r.offset ((acc.getD r.offset []) ++ [r])) {}
  let L : Kraken.Label → Option Int := fun s => (syms.get? s).map Int.ofNat
  let all := insts m seed
  let is := all.filter (·.accepted)
  let mut ours := header
  let mut failures : Array String := #[]
  let mut exact := 0
  let mut decoded := 0
  let mut unresolvable := 0
  let mut refusedAt : Std.HashSet String := {}
  let mut seen : Nat := 0
  -- The layout: every label (refused samples' too) after the words of the accepted samples
  -- before it, and nothing else in `.text`.
  let mut before := 0
  for i in all do
    if syms.get? s!"i_{i.k}" != some (4 * before) then
      failures := failures.push s!"i_{i.k} at {syms.get? s!"i_{i.k}"}, not {4 * before}"
    if i.accepted then before := before + 1
  for l in [s!"i_{all.size}", "i_end"] do
    if syms.get? l != some (4 * before) then
      failures := failures.push s!"{l} at {syms.get? l}, not {4 * before}"
  if text.size ≠ 4 * is.size then
    failures := failures.push s!".text is {text.size} bytes, not 4 × {is.size} accepted instances"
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
      -- Fully resolved, both ways: our fragment, and `as`'s word with its relocations. (The GOT
      -- samples name global symbols only, whose relocations are against the symbol.)
      let asFix := asRel.filterMap fun r => (kindOfElf r.type).map fun kind =>
        ({ offset := r.offset - pc, kind, symbol := r.sym, addend := r.addend } : Fixup RelocKind)
      if asFix.length ≠ asRel.length then
        failures := failures.push (fail s!"unknown relocation types: {repr asRel}")
      for P in placements pc ++ boundaryPlacements L pc f do
        let S' := P.map L
        let expect := f.fixups.all fun x =>
          match S' x.kind x.symbol with
          | some S => expectResolves x.kind S x.addend (pc + x.offset)
          | none => false
        match f.resolveWith S' pc,
            ({ bytes := asBytes, fixups := asFix } : Fragment RelocKind).resolveWith S' pc with
        | .ok o, .ok t =>
          if !expect then
            failures := failures.push (fail s!"resolves (ours {hexWord o}, as's {hexWord t}) where the fields can't hold the fixups")
          if o != t then
            failures := failures.push (fail s!"resolved words differ: ours {hexWord o}, as {hexWord t}")
          for (who, w) in [("our", o), ("as's", t)] do
            if decodesTo S' pc i.instr w then decoded := decoded + 1
            else failures := failures.push (fail s!"{who} resolved word {hexWord w} decodes to {repr (AArch64Asm.Decode.decodeBytes w)}, not normalise {repr (AArch64Asm.Decode.normalise S' pc i.instr)}")
        | .error e, .error _ =>
          if expect then failures := failures.push (fail s!"resolves neither way where the fields hold the fixups: {e}")
          else
            unresolvable := unresolvable + 1
            for x in f.fixups do
              if let some S := S' x.kind x.symbol then
                if !expectResolves x.kind S x.addend (pc + x.offset) then
                  let d := S + x.addend - (pc + x.offset)
                  let why := if asResolves x.kind && x.kind != .adrPrelLo21 && d % 4 ≠ 0 then "misaligned"
                    else if x.kind matches .ldst16AbsLo12Nc | .ldst32AbsLo12Nc | .ldst64AbsLo12Nc
                      | .ld64GotLo12Nc | .tlsieLd64GottprelLo12Nc | .tlsdescLd64Lo12 then "misaligned"
                    else "out of range"
                  refusedAt := refusedAt.insert s!"{x.kind.elfName} {why}"
        | .ok _, .error e => failures := failures.push (fail s!"as's relocations don't resolve where ours do: {e}")
        | .error e, .ok _ => failures := failures.push (fail s!"our fixups don't resolve where as's do: {e}")
  if seen ≠ relocs.size then
    failures := failures.push s!"{relocs.size - seen} relocations at no instance"
  if relocs.size ≠ declared then
    failures := failures.push s!"readelf lists {declared} relocations, {relocs.size} parsed"
  for l in unparsed do failures := failures.push s!"unparsed relocation row: {l}"
  -- Every PC-relative kind's overflow, and every branch kind's alignment, is exercised.
  let wanted := ["R_AARCH64_CALL26", "R_AARCH64_JUMP26", "R_AARCH64_CONDBR19", "R_AARCH64_TSTBR14"].flatMap
    (fun k => [s!"{k} out of range", s!"{k} misaligned"]) ++
    ["R_AARCH64_ADR_PREL_LO21 out of range", "R_AARCH64_ADR_PREL_PG_HI21 out of range",
     "R_AARCH64_LDST16_ABS_LO12_NC misaligned", "R_AARCH64_LDST32_ABS_LO12_NC misaligned",
     "R_AARCH64_LDST64_ABS_LO12_NC misaligned", "R_AARCH64_ADR_GOT_PAGE out of range",
     "R_AARCH64_LD64_GOT_LO12_NC misaligned", "R_AARCH64_TLSLE_ADD_TPREL_HI12 out of range",
     "R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21 out of range",
     "R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC misaligned", "R_AARCH64_TLSDESC_ADR_PAGE21 out of range",
     "R_AARCH64_TLSDESC_LD64_LO12 misaligned"]
  for w in wanted do
    unless refusedAt.contains w do failures := failures.push s!"no placement exercises {w}"
  IO.FS.writeFile (dir / "ours.s") (ours ++ s!"i_{all.size}:\ni_end:\n")
  for f in failures.toList.take 50 do IO.eprintln s!"FAIL {f}"
  IO.println s!"a64-encoding-oracle: {is.size} accepted instances: {exact} identical (word and relocations), {failures.size} failures; {unresolvable} placements resolve neither way, as the fields' ranges and alignments say ({refusedAt.size} kinds and reasons: {refusedAt.toList.mergeSort (· ≤ ·)})"
  IO.println s!"a64-encoding-oracle: decoder: {decoded} resolved words (ours and as's, at each placement) decode to normalise"
  return if failures.isEmpty then 0 else 1

/-! ## Link

`link.s` (the instances with a fixup against `ext` or `ext2` and no TLS fixup, the far samples
and the far GOT samples) assembled and linked by GNU `ld` (`link.bin`, the linked `.text`; `link-syms.txt`,
`nm`; `link-sections.txt`, `readelf -SW`; `link-got.bin`, the linked `.got`; `link.SECTION.bin`,
the far GOT samples' sections): each word must equal our fragment resolved at the linked
addresses, a GOT kind's at the address of the `.got` slot that `ld` filled with the symbol's
address (the only slot holding it; every symbol is defined in the link, so `ld` fills its slot
statically, with no dynamic relocation).
This checks every instruction relocation kind's field (`RelocKind.apply`) against `ld`,
independently of our own code. -/

/-- `readelf -SW` output: section name ↦ address and size. -/
def parseSections (s : String) : Std.HashMap String (Nat × Nat) := Id.run do
  let mut m : Std.HashMap String (Nat × Nat) := {}
  for line in s.splitOn "\n" do
    match line.splitOn "]" with
    | pre :: rest =>
      unless pre.trimAscii.startsWith "[" do continue
      match words ("]".intercalate rest) with
      | name :: _ :: addr :: _ :: size :: _ =>
        if let (some a, some n) := (parseHex addr, parseHex size) then m := m.insert name (a, n)
      | _ => pure ()
    | [] => pure ()
  return m

def link (m : Mode) (seed : Nat) (dir : System.FilePath) : IO UInt32 := do
  let text ← IO.FS.readBinFile (dir / "link.bin")
  let syms := parseSyms (← IO.FS.readFile (dir / "link-syms.txt"))
  let L : Kraken.Label → Option Int := fun s => (syms.get? s).map Int.ofNat
  let some base := syms.get? "l_start" | IO.eprintln "FAIL: no l_start in the linked object"; return 1
  let secs := parseSections (← IO.FS.readFile (dir / "link-sections.txt"))
  let some (gotAddr, gotSize) := secs.get? ".got" | IO.eprintln "FAIL: no .got in the linked object"; return 1
  let gotBytes ← IO.FS.readBinFile (dir / "link-got.bin")
  if (gotAddr : Int) ≠ gotBase || gotBytes.size ≠ gotSize || gotSize % 8 ≠ 0 then
    IO.eprintln s!"FAIL: .got at {gotAddr}, {gotSize} bytes ({gotBytes.size} dumped), not at {gotBase} in 8-byte slots"
    return 1
  -- The slots: address and contents.
  let slots : List (Int × Nat) := (List.range (gotSize / 8)).map fun (j : Nat) =>
    ((gotAddr + 8 * j : Nat), readLe (gotBytes.extract (8 * j) (8 * j + 8)).data.toList)
  let G : Kraken.Label → Option Int := fun s => (L s).bind fun v =>
    match slots.filter (·.2 == v.toNat) with
    | [(a, _)] => some a
    | _ => none
  let S := withGot L G
  let mut failures : Array String := #[]
  let mut gotSlots := 0
  let mut n := 0
  let mut kinds : Std.HashSet String := {}
  for i in insts m seed do
    let .ok f := i.check | continue
    unless i.linked do continue
    n := n + 1
    for x in f.fixups do kinds := kinds.insert x.kind.elfName
    let fail (msg : String) := s!"[i_{i.k}] {i.text} ({i.cls}): {msg}"
    let some pc := syms.get? s!"i_{i.k}" | failures := failures.push (fail "no label"); continue
    for x in f.fixups do
      if x.kind.targetClass == .got then
        if (G x.symbol).isNone then failures := failures.push (fail s!"no single .got slot holds the address of {x.symbol}")
        else gotSlots := gotSlots + 1
    let ldBytes := (text.extract (pc - base) (pc - base + 4)).data.toList
    match f.resolveWith S pc with
    | .error e => failures := failures.push (fail s!"resolve failed where ld's link succeeded: {e}")
    | .ok o =>
      if o != ldBytes then
        failures := failures.push (fail s!"linked words differ: ours {hexWord o}, ld {hexWord ldBytes}")
      else if !decodesTo S pc i.instr ldBytes then
        failures := failures.push (fail s!"ld's word {hexWord ldBytes} does not decode to normalise")
  -- The far samples, each where `gen` put it, its symbol where `ld --defsym` did.
  let mut reached : Std.HashSet (String × Int) := {}
  for ((_, at_), j) in farSamples.zipIdx do
    let i := farInstr j
    n := n + 1
    let fail (msg : String) := s!"[f_{j}] {Print.instr i} (far): {msg}"
    let some pc := syms.get? s!"f_{j}" | failures := failures.push (fail "no label"); continue
    if (pc : Int) ≠ farBase + 4 * j then failures := failures.push (fail s!"at {pc}, not farBase + {4 * j}")
    if L s!"far_{j}" != some (at_ pc) then
      failures := failures.push (fail s!"far_{j} at {L s!"far_{j}"}, not {at_ pc}")
    let .ok f := checkInstr allFeatures i | failures := failures.push (fail "refused"); continue
    for x in f.fixups do
      if let some S := L x.symbol then
        let P : Int := pc + x.offset
        let d := if x.kind == .adrPrelPgHi21 then (S + x.addend) / 4096 - P / 4096 else S + x.addend - P
        reached := reached.insert (x.kind.elfName, d)
      kinds := kinds.insert x.kind.elfName
      if !((L x.symbol).map (expectResolves x.kind · x.addend (pc + x.offset))).getD false then
        failures := failures.push (fail s!"{x.symbol} is out of the field's reach (linked at {syms.get? x.symbol}, instance at {pc})")
    let ldBytes := (text.extract (pc - base) (pc - base + 4)).data.toList
    match f.resolve L pc with
    | .error e => failures := failures.push (fail s!"resolve failed where ld's link succeeded: {e}")
    | .ok o =>
      if o != ldBytes then
        failures := failures.push (fail s!"linked words differ: ours {hexWord o}, ld {hexWord ldBytes}")
      else if !decodesTo S pc i ldBytes then
        failures := failures.push (fail s!"ld's word {hexWord ldBytes} does not decode to normalise")
  -- The far GOT samples, each where `gen` put it, its slot where `ld` did.
  for j in List.range farGotSamples.length do
    let i := farGotInstr j
    n := n + 1
    let fail (msg : String) := s!"[g_{j}] {Print.instr i} (far GOT): {msg}"
    let (sec, at_) := farGotPlace j
    let some pc := syms.get? s!"g_{j}" | failures := failures.push (fail "no label"); continue
    if (pc : Int) ≠ at_ then failures := failures.push (fail s!"at {pc}, not {at_}")
    if L s!"fg_{j}" != some (farGotValue j) then
      failures := failures.push (fail s!"fg_{j} at {L s!"fg_{j}"}, not {farGotValue j}")
    let .ok f := checkInstr allFeatures i | failures := failures.push (fail "refused"); continue
    for x in f.fixups do
      kinds := kinds.insert x.kind.elfName
      match S x.kind x.symbol with
      | none => failures := failures.push (fail s!"no single .got slot holds the address of {x.symbol}")
      | some T =>
        gotSlots := gotSlots + 1
        let P : Int := pc + x.offset
        if x.kind == .adrGotPage then reached := reached.insert (x.kind.elfName, T / 4096 - P / 4096)
        if !expectResolves x.kind T x.addend P then
          failures := failures.push (fail s!"the slot of {x.symbol}, at {T}, is out of the field's reach")
    let secBytes ← IO.FS.readBinFile (dir / s!"link{sec}.bin")
    let some (secAddr, _) := secs.get? sec | failures := failures.push (fail s!"no section {sec}"); continue
    let ldBytes := (secBytes.extract (pc - secAddr) (pc - secAddr + 4)).data.toList
    match f.resolveWith S pc with
    | .error e => failures := failures.push (fail s!"resolve failed where ld's link succeeded: {e}")
    | .ok o =>
      if o != ldBytes then
        failures := failures.push (fail s!"linked words differ: ours {hexWord o}, ld {hexWord ldBytes}")
      else if !decodesTo S pc i ldBytes then
        failures := failures.push (fail s!"ld's word {hexWord ldBytes} does not decode to normalise")
  -- Every PC-relative kind at both ends of its reach (for `adrp`, in pages).
  let ends (k : String) (lim step : Int) : List (String × Int) := [(k, lim - step), (k, -lim)]
  let wanted := ends "R_AARCH64_JUMP26" (2 ^ 27) 4 ++ ends "R_AARCH64_CALL26" (2 ^ 27) 4 ++
    ends "R_AARCH64_CONDBR19" (2 ^ 20) 4 ++ ends "R_AARCH64_TSTBR14" (2 ^ 15) 4 ++
    ends "R_AARCH64_ADR_PREL_LO21" (2 ^ 20) 1 ++ ends "R_AARCH64_ADR_PREL_PG_HI21" (2 ^ 20) 1 ++
    ends "R_AARCH64_ADR_GOT_PAGE" (2 ^ 20) 1
  for w in wanted do
    unless reached.contains w do failures := failures.push s!"no far sample has {w.1} at {w.2}"
  for f in failures.toList.take 50 do IO.eprintln s!"FAIL {f}"
  IO.println s!"a64-encoding-oracle: {n} instances linked by ld ({farSamples.length} far, {farGotSamples.length} far GOT): {n - failures.size} resolve to ld's words and decode to normalise, {failures.size} failures; {gotSlots} GOT fixups at the .got slot holding their symbol's address ({slots.length} slots); kinds {kinds.toList.mergeSort (· ≤ ·)}"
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

/-- The first word of an `objdump` instruction text (its mnemonic). -/
def mnemonic (t : String) : String := ((t.splitOn "\t").headD "").trimAscii.toString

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
    else if (a[0]!.splitOn "undefined").length > 1 || (mnemonic a[0]!).startsWith "." ||
        (mnemonic o[0]!).startsWith "." then
      -- `.inst` (not decoded), `.word` (mapped as data), or any other directive.
      failures := failures.push (fail s!"objdump shows a directive, not an instruction: '{a[0]!}' (as), '{o[0]!}' (ours)")
    else if a[0]! != o[0]! then
      failures := failures.push (fail s!"objdump shows '{o[0]!}' for ours, '{a[0]!}' for as")
  -- Nothing else in either object's disassembly.
  for (who, d) in [("as's", dAs), ("our", dOurs)] do
    let n := d.fold (fun acc _ v => acc + v.size) 0
    if n ≠ is.size then
      failures := failures.push s!"{who} disassembly has {n} instructions, not {is.size}"
  for f in failures.toList.take 50 do IO.eprintln s!"FAIL {f}"
  IO.println s!"a64-encoding-oracle: objdump agrees on {is.size - failures.size} of {is.size} instances, {failures.size} failures"
  return if failures.isEmpty then 0 else 1

/-! ## Refusals -/

/-- The line numbers of `as`'s messages about `file` (`file:N: Error: …`, `file:N: Warning: …`). -/
def messageLines (file err : String) : Std.HashSet Nat :=
  (err.splitOn "\n").foldl (fun acc l =>
    match l.splitOn ":" with
    -- Rejections only (`--fatal-warnings`): not `Info:` notes.
    | f :: n :: sev :: _ =>
      if f.endsWith file && (sev == " Error" || sev == " Warning") then (n.toNat?.map acc.insert).getD acc
      else acc
    | _ => acc) {}

def refusedInsts (m : Mode) (seed : Nat) : Array Inst := (insts m seed).filter (!·.accepted)

/-- The line of `refused.s` that holds refused sample `j` (after the header). -/
def refusedLine (j : Nat) : Nat := j + (header.splitOn "\n").length

def split (m : Mode) (seed : Nat) (dir : System.FilePath) : IO UInt32 := do
  let bad := messageLines "refused.s" (← IO.FS.readFile (dir / "refused.err"))
  let mut s := header
  for (i, j) in (refusedInsts m seed).zipIdx do
    unless bad.contains (refusedLine j) do s := s ++ s!"r_{j}:\n\t{i.text} // i_{i.k}\n"
  s := s ++ "r_end:\n"
  IO.FS.writeFile (dir / "refused-ok.s") s
  return 0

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
      if let some (why, _) := documented i.instr then
        if mustAssemble i.instr why then
          failures := failures.push s!"[i_{i.k}] {i.text} ({i.cls}): as rejects a supported form ({why})"
      rejected := rejected + 1; table := table.insert i.cls (a, r + 1, o); continue
    table := table.insert i.cls (a, r, o + 1)
    let fail (msg : String) := s!"[i_{i.k}] {i.text} ({i.cls}): {msg}"
    let shown := match syms.get? s!"r_{j}" with
      | some a => (dis.getD a #[]).toList
      | none => []
    match expectedRefusal i.instr e with
    | none => failures := failures.push (fail s!"a gap: the checker refuses it ({e}), GNU as accepts it as {shown}")
    | some (why, mns) =>
      let need := requiredText i.instr
      if !(shown.any fun t => mns.contains (mnemonic t) && need.all fun n => ((t ++ "$").splitOn n).length > 1) then
        failures := failures.push (fail s!"refused ({why}), but as assembles {shown}, not {mns} with {need}")
      else rules := rules.insert why (rules.getD why 0 + 1)
  -- The CONSTRAINED UNPREDICTABLE exclusives, as `as` assembles them without
  -- `--fatal-warnings` (`unpredictable.bin`): the decoder refuses every word.
  let ub := (← IO.FS.readBinFile (dir / "unpredictable.bin")).data.toList
  let us := unpredictable (insts m seed)
  if ub.length != 4 * us.size then
    failures := failures.push s!"unpredictable.bin has {ub.length} bytes, not 4 for each of the {us.size} unpredictable exclusives"
  else
    for (i, j) in us.zipIdx do
      let w := (ub.drop (4 * j)).take 4
      if let some d := AArch64Asm.Decode.decodeBytes w then
        failures := failures.push s!"[i_{i.k}] {i.text} ({i.cls}): as's word {hexWord w} decodes to {Print.instr d}"
      -- The word holds the sample's own operands, whatever the printer wrote.
      if exclusiveWord i.instr != some (readLe w) then
        failures := failures.push s!"[i_{i.k}] {i.text} ({i.cls}): as's word {hexWord w}, not the sample's fields {(exclusiveWord i.instr).map hex8}"
  IO.println s!"a64-encoding-oracle: as gives the CONSTRAINED UNPREDICTABLE exclusives' {us.size} words from their own fields, and the decoder refuses each"
  -- The probe words (`probeWords`: single-bit mutants and field sweeps) against `objdump -M
  -- no-aliases` (`mutants.dis`). First, a word forbidden by its fields (`byDesignRefusal`) the
  -- decoder refuses, whatever `objdump` and `as` say. Otherwise: an undefined word the decoder
  -- refuses; one `objdump` decodes as a form of step 20.5 (`formMnemonics`) the decoder decodes
  -- to such a form (with `objdump`'s mnemonic) that `as` assembles back to the word
  -- (`mutants-dec.bin`); the others (neither tool a form of step 20.5) are skipped.
  let ms := probeWords m (insts m seed)
  -- `objdump`'s lines, by word (the batches' addresses are their own), and the words it aborts
  -- on (`mutants-crash.txt`, bisected out by the script).
  let mut dis : Std.HashMap Nat String := {}
  for line in (← IO.FS.readFile (dir / "mutants.dis")).splitOn "\n" do
    match line.splitOn "\t" with
    | a :: w :: rest =>
      if let (some _, some w) := (parseHex (a.trimAscii.toString.dropEnd 1).toString, parseHex w.trimAscii.toString) then
        dis := dis.insert w ("\t".intercalate rest)
    | _ => pure ()
  let crashed : Std.HashSet Nat := ((← IO.FS.readFile (dir / "mutants-crash.txt")).splitOn "\n").foldl
    (fun acc l => match parseHex (l.replace ".inst" "").trimAscii.toString with
      | some w => acc.insert w | none => acc) {}
  -- A `ByteArray`, read by index: a list's `drop` per probe was quadratic in the probes.
  let back ← IO.FS.readBinFile (dir / "mutants-dec.bin")
  if back.size != 4 * ms.size then
    failures := failures.push s!"mutants-dec.bin has {back.size} bytes, not 4 for each of the {ms.size} mutants"
  let mut nUndef := 0
  let mut nForm := 0
  let mut nSkip := 0
  let mut nDesign := 0
  let mut nCrash := 0
  for (w, j) in ms.zipIdx do
    let d := AArch64Asm.Decode.decodeBytes (le4 w)
    let form := d.bind Form.ofInstr
    let shown := d.map Print.instr
    -- A word `objdump` aborts on, forbidden by its fields or not, counts against the budget.
    if crashed.contains w then
      nCrash := nCrash + 1
      if let some x := shown then failures := failures.push s!"probe {hex8 w}: objdump aborts on it, and the decoder decodes {x}"
      continue
    -- Forbidden by its fields: `gen` checks the decoder refuses it, with no tool.
    if (byDesignRefusal w).isSome then nDesign := nDesign + 1; continue
    let some t := dis.get? w
      | failures := failures.push s!"probe {hex8 w}: no objdump line"; continue
    let mn := mnemonic t
    if (t.splitOn "; undefined").length > 1 then
      nUndef := nUndef + 1
      if let some x := shown then failures := failures.push s!"probe {hex8 w}: objdump calls it undefined, the decoder decodes {x}"
    else if formMnemonics.contains mn then
      match d, form with
      | some d, some _ =>
        nForm := nForm + 1
        if mnemonicOf d != mn then
          failures := failures.push s!"probe {hex8 w}: objdump decodes {t}, the decoder {Print.instr d}"
        let bs := (back.extract (4 * j) (4 * j + 4)).data.toList
        if readLe bs != w then
          failures := failures.push s!"probe {hex8 w}: the decoder decodes {Print.instr d}, which as assembles to {hexWord bs}"
      | none, _ => failures := failures.push s!"probe {hex8 w}: objdump decodes {t}, the decoder refuses it"
      | some d, none => failures := failures.push s!"probe {hex8 w}: objdump decodes {t}, the decoder {Print.instr d}, not a form of step 20.5"
    else if let some c := atomicClass w then
      -- Inside a class and not forbidden by its fields, it has a form's fixed fields
      -- (`formsOf`; the unsupported siblings, `ldsmax`, `ldlar`, ..., are forbidden by theirs).
      failures := failures.push s!"probe {hex8 w}: in the {c} class with the fixed fields of {(formsOf w).map reprStr}, objdump decodes {t}"
    else
      if let some x := shown then
        if form.isSome then failures := failures.push s!"probe {hex8 w}: objdump decodes {t}, not a form of step 20.5, the decoder {x}"
      nSkip := nSkip + 1
  unless crashed.isEmpty do
    IO.println s!"a64-encoding-oracle: objdump aborts on the probe words {(crashed.toList.mergeSort (· ≤ ·)).take maxCrashes |>.map hex8}"
  if nCrash != crashed.size then
    failures := failures.push s!"mutants-crash.txt has {crashed.size} words, {crashed.size - nCrash} of them not probe words"
  if nCrash > maxCrashes then
    failures := failures.push s!"objdump aborts on {nCrash} probe words, more than {maxCrashes}"
  IO.println s!"a64-encoding-oracle: {ms.size} probe words: {nDesign} forbidden by their fields (gen checks them); objdump aborts on {nCrash} (left out; the decoder refuses each); {nUndef} undefined (the decoder refuses each); {nForm} of the forms (the decoder agrees with objdump, and as assembles its reading back); {nSkip} outside the classes (skipped)"
  let total := (refusedInsts m seed).size
  for l in bad.toList do
    unless refusedLine 0 ≤ l ∧ l < refusedLine total do
      failures := failures.push s!"as's message at refused.s:{l}, not a sample line"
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

def issues (m : Mode) (seed : Nat) : IO UInt32 := do
  let mut byIssue : Std.HashMap String (Nat × String) := {}
  let mut clean := 0
  let mut failures : Array String := #[]
  let all := insts m seed
  for i in all do
    let iss := AArch64Asm.AArch64.instrIssues i.instr
    if !i.accepted then continue
    if iss.isEmpty then clean := clean + 1; continue
    failures := failures.push s!"[i_{i.k}] {i.text} ({i.cls}): encodes as GNU as does, but instrIssues gives {iss.map issueText}"
    for x in iss do
      let t := issueText x
      let (n, ex) := byIssue.getD t (0, i.text)
      byIssue := byIssue.insert t (n + 1, ex)
  let acc := (all.filter (·.accepted)).size
  IO.println s!"a64-encoding-oracle: instrIssues: {clean} of the {acc} accepted samples print faithfully; refused by the printer's rules:"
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
