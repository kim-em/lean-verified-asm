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
ARM's A64 index that milestone 15 covers, and the GOT and TLS forms (milestones 16 and 20), it
produces instructions (Kraken `Instr`s) at every
operand boundary, on both sides of it, systematically and at random (seeded). The ordered,
exclusive and atomic accesses and the barriers (step 20.5's forms) are a fixed roster of
directed cases instead (`roster`, `genAtomic`), the same in both modes, each with its expected
verdict (`Expect`); their exhaustive claims are left to Lean theorems (step 20.6b). Each sample is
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
  external fixup and no TLS one (`Inst.linked`), and far samples (`farSamples`), linked by GNU
  `ld`, must give our resolved words. The instances with a TLS fixup (`Inst.tlsLinked`) are
  linked by `ld` into the executable, shared and position-independent images of `tlsImages`,
  and must give the word resolved with the `withLink` values read from each image, or the
  relaxed word `ld` is documented to write. With the
  decoder (step 15.4), every resolved word must decode to `normalise` of the sample.
* **refused** samples go to `refused.s`, one per line. Either `as` rejects the line too, or `as`
  accepts it, and then the sample must match `expectedRefusal`, which says why the checker
  refuses a form `as` accepts (it assembles another instruction: `ldr` with an unscaled offset
  is `ldur`, `add #-1` is `sub #1`; or the form is outside milestone 15), and which mnemonics
  `objdump` must show for `as`'s word. Anything else is a gap, and fails.
* **feature-gated** samples (`gated`: `retaa` and `retab`, and every accepted roster case
  whose constructor needs a feature, `neededFeature`, every form of the inventory that needs
  one among them, `Form.feature`):
  `as` must reject each without its feature's `.arch_extension`, the others given, with
  `Error: selected processor does not support` at its line, and assemble it after that one
  alone to the checker's word with that feature alone (both after `.arch armv8-a`). Under every feature list (`featureLists`: every list of length 0 to 4 over the
  features, in every order and with repeats), the checker must refuse each gated form, and
  every accepted roster case, exactly when the list lacks the feature it needs
  (`neededFeature`, `gatingFailure`), and otherwise give the word it gives with every feature.
  And every word the decoder accepts, anywhere here (the roster's words and the whole
  classes), must come back from the checker, one word and no fixup, under exactly
  the lists with the feature its reading needs, and be refused as `featureDisabled` under
  the others (`roundTripFailure`).
* **printed as their word**: the accepted samples `AArch64.printInstr` writes as `.inst`, with
  Kraken's text in a comment (the roster's `Expect.inst` cases, the single store-exclusives
  with status `wzr` and base `sp`). `as` must warn of that text (`instDiag`) and, without
  `--fatal-warnings`, assemble it to that word.
* **the roster** (`roster`, step 20.5's forms): one designated case per form (`g1`, one-to-one
  onto `Form.all`), register 31 as `sp` and the zero register (`g3`), `casp` pairs (`g4`), the
  CONSTRAINED UNPREDICTABLE exclusives and their legal twins (`g5`), the `.inst` cases (`g6`) and
  the dispatch neighbours (`g7`, and `boundaryLiterals`, spellings Kraken has no instruction
  for), every instruction a review cited among them (`citedTexts`). Each case's path:
  - `accept`: accepted, and assembled, compared and disassembled like every accepted sample;
  - `inst`: accepted, and printed as its word (above);
  - `error d`: refused as `invalidOperands`, and `as` rejects it with `Error: d` at its line;
  - `warn o d`: refused for the overlap `o`, and `as` warns `Warning: d` at its line and,
    without `--fatal-warnings` (`unpredictable.s`), gives the word of its own fields
    (`exclusiveWord`), which the decoder must refuse;
  - a literal (`boundary.s`): `as --fatal-warnings` assembles it to its word, which the decoder
    must refuse.
  `gen` checks each case's checker verdict and printing, and the Arm ARM's overlap rule
  (`exclOverlap`) against it; `refusals` checks `as`'s messages.
* **Lean fixtures**: the decoder on every word a review cited and on the dispatch neighbours,
  and the checker on the cited feature and operand cases, by kernel `decide` (`example`s), and
  the roster's completeness and the printer's `.inst` predicate (`#guard`), at build time.
* **whole classes**: every word of the barrier class (4096) and of the `casp` class (2 ^ 18),
  which the decoder must read as the Arm ARM says, checked in Lean (`exhaustiveFailures`).

Every instance is one 4-byte word, so `as`'s layout and ours are the same. The stages:

* `gen MODE SEED DIR` writes `cases.s`, `refused.s`, `gated-F.s` and `gated-F-on.s` for each
  feature `F` (with every other feature, and with `F` alone) with the words expected of the
  latter (`gated-F-on.bin`), `inst.s` and `inst-words.s` (the samples printed as their word:
  their comments' mnemonics and their words), `unpredictable.s`, `boundary.s`, `link.s` and
  `link-args.txt` (`ld`'s arguments for the far samples), and fails (1) if the checker gives a
  roster case another verdict, gates a sample wrongly, refuses a far sample, or misreads a word
  of the whole classes.
* `compare MODE SEED DIR` reads `as`'s output for `cases.s` (`text.bin`, the `.text` bytes;
  `syms.txt`, `nm`; `relocs.txt`, `readelf -rW`), checks every accepted sample, and writes
  `ours.s`: our words as `.inst 0x…` (so that `as` maps them as code, `$x`) with our remaining
  fixups as `.reloc` directives.
* `link MODE SEED DIR` compares `ld`'s link of `link.s` (`link.bin`, `link-syms.txt`) with our
  fragments resolved at the linked addresses, the far samples included.
* `tlslink MODE SEED DIR` compares `ld`'s link of each `tls-NAME.s` (`tls-NAME.bin`,
  `tls-NAME-syms.txt`, `tls-NAME-relocs.txt`, `tls-NAME-tls.txt`, the TLS segment's alignment)
  with the TLS instances resolved or relaxed (`tlsLink`).
* `text MODE SEED DIR` compares `objdump -drz --no-show-raw-insn -w` of `as`'s object
  (`dis_as.txt`) and of `ours.s` assembled (`dis_ours.txt`), line by line: `objdump` prints the
  preferred aliases (`mov`, `cmp`, `lsl`, …), so the comparison is objdump against objdump.
  Each instance must disassemble to exactly one known instruction.
* `split MODE SEED DIR` reads `as`'s messages for `refused.s` (`refused.err`) and writes
  `refused-ok.s`, the lines `as` accepted, each after a label `r_<j>`.
* `refusals MODE SEED DIR` classifies the refused samples, with `objdump` of `refused-ok.s`
  assembled (`dis_refused.txt`), checks `as`'s message and diagnostic at each refused roster
  case, and decodes `as`'s words for `unpredictable.s` (`unpredictable.bin`) and `boundary.s`
  (`boundary.bin`).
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

/-! ### The ordered, exclusive and atomic accesses and the barriers (milestone 20, step 20.5)

A fixed roster of directed cases (`roster`), each with its expected verdict (`Expect`), the
same in both modes: no random or systematic sampling. The exhaustive claims about these forms
are Lean's (step 20.6b); until they land, `exhaustiveFailures` checks the barrier class and the
`casp` class word by word. -/

/-- The address `[Xn|SP]` of register `n` (31 is `sp`). -/
def base (n : Nat) : BaseAddrExpr := ⟨rs .W64 n⟩

/-! ### The inventory of step 20.5's forms

`Form` names each form, by constructor, size or width, operation and ordering, and `Form.all`
lists them from the option types' own enumerations, each checked complete by an exhaustive `match` (`BarrierOp.idx`, ...,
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

/-- The feature a form needs (no wildcard: a new form is a missing arm): FEAT_LRCPC for `ldapr`,
FEAT_LSE for the atomic memory operations, `cas` and `casp`, none for the others. -/
def Form.feature : Form → Option Feature
  | .ldapr _ => some .rcpc
  | .atomic .. | .cas .. | .casp .. => some .lse
  | .dmb _ | .clrex | .ldar _ | .stlr _ | .ldxr _ | .ldaxr _ | .stxr _ | .stlxr _ | .ldxp _
  | .ldaxp _ | .stxp _ | .stlxp _ => none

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

/-! ### The roster -/

/-- Which overlap the checker refuses a CONSTRAINED UNPREDICTABLE exclusive for. -/
inductive Overlap | status | pair
  deriving BEq, Repr

/-- A roster case's expected verdict: its path (the module docstring's table). -/
inductive Expect
  /-- The checker accepts it; `as --fatal-warnings` assembles it to the same word, with no
  message. -/
  | accept
  /-- The checker accepts it and the printer writes it as `.inst` (a single store-exclusive
  with status `wzr` and base `sp`); `as` warns of its mnemonic (`instDiag`) and assembles it to
  that word. -/
  | inst
  /-- The checker refuses it as `invalidOperands`; `as` rejects it with `Error: diag`. -/
  | error (diag : String)
  /-- The checker refuses it for the overlap `o`; `as` warns `Warning: diag` and, without
  `--fatal-warnings`, assembles the word of its own fields, which the decoder refuses. -/
  | warn (o : Overlap) (diag : String)
  deriving BEq, Repr

/-- `as`'s warning of a store-exclusive with status `wzr` and base `sp` (2.42 and 2.46). -/
def instDiag : String := "unpredictable: identical base and status registers"

/-- A roster case: the instruction, its verdict, and the review round that cited it. -/
structure Case where
  instr : Instr
  expect : Expect
  cite : String := ""

def xr (n : Nat) : RegOrZr .W64 := rz .W64 n
def wr (n : Nat) : RegOrZr .W32 := rz .W32 n
def caspX (s s2 t t2 b : Nat) : Instr := ⟨.W64, .CASP .plain (xr s) (xr s2) (xr t) (xr t2) (base b)⟩

/-- `as`'s diagnostics for `casp` pairs (2.42 and 2.46). -/
def evenDiag : String := "reg pair must start from even reg"
def nextDiag : String := "reg pair must be contiguous"
/-- `as`'s warnings of the CONSTRAINED UNPREDICTABLE exclusives (2.42 and 2.46). -/
def transferDiag : String := "unpredictable: identical transfer and status registers"
def baseDiag : String := "unpredictable: identical base and status registers"
def pairDiag : String := "unpredictable load of register pair"

/-- G1: one designated representative per form, `Form.toInstr 4` (registers 0 to 3, base
`x4`). -/
def g1 : List Case := Form.all.map fun f => ⟨f.toInstr 4, .accept, ""⟩

/-- G3: register 31 as `sp` and as the zero register, and the cited single-register forms. -/
def g3 : List Case :=
  [⟨⟨.W64, .LDAR (xr 31) (base 31)⟩, .accept, "r19"⟩,
   ⟨⟨.W64, .LDAR (xr 31) (base 30)⟩, .accept, "r18"⟩,
   ⟨⟨.W64, .LDAPR (xr 8) (base 31)⟩, .accept, "r14"⟩,
   ⟨⟨.W64, .LDAPR (xr 12) (base 22)⟩, .accept, "r15"⟩,
   ⟨⟨.W64, .LDAPR (xr 0) (base 1)⟩, .accept, "r9"⟩,
   ⟨⟨.W32, .LDAPRB (wr 0) (base 1)⟩, .accept, ""⟩,
   ⟨⟨.W32, .ATOMIC .ADD .plain (wr 0) (wr 1) (base 31)⟩, .accept, "r2"⟩,
   ⟨⟨.W32, .ATOMIC .ADD .plain (wr 0) (wr 31) (base 1)⟩, .accept, ""⟩,
   ⟨⟨.W64, .STLXP (wr 0) (xr 1) (xr 31) (base 31)⟩, .accept, "r4"⟩,
   ⟨⟨.W64, .STLXP (wr 31) (xr 1) (xr 2) (base 31)⟩, .accept, ""⟩,
   ⟨⟨.W32, .STLR (wr 31) (base 31)⟩, .accept, ""⟩,
   ⟨⟨.W64, .LDXR (xr 31) (base 31)⟩, .accept, ""⟩,
   ⟨⟨.W64, .CAS .plain (xr 0) (xr 31) (base 31)⟩, .accept, ""⟩,
   ⟨⟨.W64, .ATOMIC .SWP .acquireRelease (xr 31) (xr 31) (base 31)⟩, .accept, ""⟩,
   ⟨⟨.W32, .CASP .plain (wr 0) (wr 1) (wr 2) (wr 3) (base 31)⟩, .accept, "r2"⟩]

/-- G4: `casp` pairs, valid (an even register and the next, `x30, xzr` among them, the base
inside a pair) and not. -/
def g4 : List Case :=
  [⟨caspX 0 1 0 1 2, .accept, "r1"⟩, ⟨caspX 0 1 0 1 0, .accept, "r6"⟩,
   ⟨caspX 30 31 30 31 31, .accept, "r11"⟩, ⟨caspX 30 31 30 31 30, .accept, "r11"⟩,
   ⟨caspX 30 31 0 1 0, .accept, "r12"⟩,
   ⟨caspX 30 31 28 29 31, .accept, "r13"⟩, ⟨caspX 2 3 4 5 8, .accept, "r20"⟩,
   ⟨⟨.W32, .CASP .acquireRelease (wr 4) (wr 5) (wr 6) (wr 7) (base 4)⟩, .accept, ""⟩,
   ⟨caspX 0 1 2 5 4, .error nextDiag, "r5"⟩, ⟨caspX 2 2 4 5 8, .error nextDiag, "r8"⟩,
   ⟨caspX 0 3 4 5 8, .error nextDiag, "r9"⟩, ⟨caspX 0 0 4 4 8, .error nextDiag, "r10"⟩,
   ⟨caspX 30 31 4 7 8, .error nextDiag, "r15"⟩, ⟨caspX 0 1 4 31 31, .error nextDiag, "r16"⟩,
   ⟨caspX 0 0 0 0 31, .error nextDiag, "r17"⟩, ⟨caspX 4 5 10 12 4, .error nextDiag, "r18"⟩,
   ⟨caspX 4 7 6 7 7, .error nextDiag, "r19"⟩, ⟨caspX 3 4 6 7 3, .error evenDiag, "r20"⟩,
   ⟨caspX 1 2 4 5 8, .error evenDiag, ""⟩, ⟨caspX 29 30 0 1 2, .error evenDiag, ""⟩,
   ⟨⟨.W32, .CASP .plain (wr 0) (wr 1) (wr 3) (wr 4) (base 2)⟩, .error evenDiag, ""⟩]

/-- G5: the CONSTRAINED UNPREDICTABLE exclusives, and legal twins (a base inside a pair, a
status register beside the data). -/
def g5 : List Case :=
  [⟨⟨.W64, .LDXP (xr 1) (xr 1) (base 2)⟩, .warn .pair pairDiag, "r1"⟩,
   ⟨⟨.W64, .STXP (wr 1) (xr 1) (xr 2) (base 3)⟩, .warn .status transferDiag, "r2"⟩,
   ⟨⟨.W64, .STXP (wr 2) (xr 1) (xr 2) (base 3)⟩, .warn .status transferDiag, "r2"⟩,
   ⟨⟨.W64, .STXR (wr 16) (xr 16) (base 1)⟩, .warn .status transferDiag, "r10"⟩,
   ⟨⟨.W64, .STXR (wr 0) (xr 1) (base 0)⟩, .warn .status baseDiag, "r18"⟩,
   ⟨⟨.W64, .STLXP (wr 31) (xr 1) (xr 31) (base 31)⟩, .warn .status transferDiag, "r3"⟩,
   ⟨⟨.W32, .STLXRB (wr 2) (wr 3) (base 2)⟩, .warn .status baseDiag, ""⟩,
   ⟨⟨.W64, .LDXP (xr 1) (xr 2) (base 2)⟩, .accept, "r5"⟩,
   ⟨⟨.W64, .STXP (wr 0) (xr 1) (xr 2) (base 1)⟩, .accept, "r5"⟩,
   ⟨⟨.W32, .STXRB (wr 0) (wr 1) (base 2)⟩, .accept, "r10"⟩]

/-- G6: the single store-exclusives with status `wzr` and base `sp`, printed as `.inst`. -/
def g6 : List Case :=
  [⟨⟨.W64, .STXR (wr 31) (xr 1) (base 31)⟩, .inst, "r3"⟩,
   ⟨⟨.W64, .STXR (wr 31) (xr 2) (base 31)⟩, .inst, "r17"⟩,
   ⟨⟨.W64, .STXR (wr 31) (xr 3) (base 31)⟩, .inst, "r19"⟩,
   ⟨⟨.W32, .STLXRB (wr 31) (wr 1) (base 31)⟩, .inst, ""⟩]

/-- G7: the supported neighbours of the atomic classes where the decoder's masks meet: register
offset beside the atomic memory operations (`prfm`, `0xf8bfcacc`, and `ldr`), bit 21 clear
(`ldur`), the pair class beside the exclusive class (`stp`), the hint space beside the barriers
(`nop`), `cas` beside `casp` (`cash`). -/
def g7 : List Case :=
  [⟨⟨.W64, .PRFM .plil3keep ⟨rs .W64 22, .reg ⟨⟨.W32, rz .W32 31⟩, ⟨.SXTW, .E0⟩⟩⟩⟩, .accept, "r20"⟩,
   ⟨⟨.W64, .LDR (xr 0) (.addr ⟨rs .W64 1, .reg ⟨⟨.W64, xr 2⟩, ⟨.UXTX, .E0⟩⟩⟩)⟩, .accept, ""⟩,
   ⟨⟨.W64, .LDUR (xr 0) ⟨rs .W64 1, ci (-1)⟩⟩, .accept, ""⟩,
   ⟨⟨.W64, .STP (xr 0) (xr 1) ⟨rs .W64 2, .imm ⟨ci 0, none⟩⟩⟩, .accept, ""⟩,
   ⟨⟨.W64, .NOP⟩, .accept, ""⟩,
   ⟨⟨.W32, .CASH .plain (wr 2) (wr 4) (base 8)⟩, .accept, "r20"⟩]

/-- G7's spellings Kraken has no constructor for: the literal text, the word `as` must give
for it, and the round that cited it. The decoder must refuse each word. -/
def boundaryLiterals : List (String × Nat × String) :=
  [("dsb ish", 0xd5033b9f, "r12"), ("clrex #0", 0xd503305f, "r10"), ("isb", 0xd5033fdf, ""),
   ("ldsmax w0, w1, [x2]", 0xb8204041, "r11")]

/-- The roster's groups, by sample class. -/
def rosterGroups : List (String × List Case) :=
  [("atomic G1 (one per form)", g1), ("atomic G3 (sp and the zero register)", g3),
   ("atomic G4 (casp pairs)", g4), ("atomic G5 (warned exclusives and twins)", g5),
   ("atomic G6 (.inst)", g6), ("atomic G7 (dispatch neighbours)", g7)]

/-- The sample classes of the roster. -/
def atomicClasses : List String := rosterGroups.map (·.1)

/-- Every roster case, with its class, in order. -/
def roster : List (String × Case) := rosterGroups.flatMap fun (c, cs) => cs.map (c, ·)

#guard roster.length == 153 + 15 + 21 + 10 + 4 + 6 && roster.length + boundaryLiterals.length ≤ 256

/-- The roster, in order. -/
def genAtomic : Gen Unit := do
  for (cls, c) in roster do emit' cls c.instr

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
    genAtomic; genLoadStore m; genBranches m; genGot m; genTls m; genUnsupported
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

/-- Whether an accepted instance goes to the TLS link stage (step 20.12): it has a TLS fixup, and
every fixup is against `ext` or `ext2`, which the TLS images define as thread-local. -/
def Inst.tlsLinked (i : Inst) : Bool :=
  match i.check with
  | .ok f => f.fixups.any (·.kind.targetClass.tls) &&
    f.fixups.all (fun x => x.symbol = "ext" || x.symbol = "ext2")
  | .error _ => false

/-- The TLS model an instance's fixups belong to: local-exec (`tprel`), initial-exec
(`gottprel`) or the descriptor (`tlsdesc`), by its first TLS fixup's target class. -/
def Inst.tlsClass (i : Inst) : Option TargetClass :=
  match i.check with
  | .ok f => (f.fixups.find? (·.kind.targetClass.tls)).map (·.kind.targetClass)
  | .error _ => none

/-- The TLS images of the link stage: name, the models of the instances linked into it, where
`ext` and `ext2` are defined (`global` or `local` here, in `.tdata`, or `ext`, in the shared
library `libtlsext.so`), and the link (`exec`: `ld` static; `shared`: `ld -shared`; `pie`:
`ld -pie` against `libtlsext.so`). Each shared image keeps the descriptor only without an
initial-exec access to the same symbol (`desc`, `desc-local`); `both` has the two, and `ld`
relaxes its descriptors to initial-exec. -/
def tlsImages : List (String × List TargetClass × String × String) :=
  [("exec", [.tprel, .gottprel, .tlsdesc], "global", "exec"),
   ("desc", [.tprel, .tlsdesc], "global", "shared"),
   ("desc-local", [.tprel, .tlsdesc], "local", "shared"),
   ("ie", [.tprel, .gottprel], "global", "shared"),
   ("ie-local", [.tprel, .gottprel], "local", "shared"),
   ("both", [.tprel, .gottprel, .tlsdesc], "global", "shared"),
   ("dyn", [.gottprel, .tlsdesc], "ext", "pie")]

/-- The definitions of `ext` and `ext2` in `.tdata`, global or local: `ext` 0x2000 bytes in, so
that every local-exec sample's `TPREL(S + A)`, negative addends included, is in range. -/
def tlsDefs (global : Bool) : String :=
  let g (n : String) := if global then s!".globl {n}\n" else ""
  ".section .tdata,\"awT\",%progbits\n.p2align 4\n" ++ g "ext" ++ g "ext2" ++
  ".type ext, %tls_object\n.type ext2, %tls_object\n.zero 0x2000\next:\n.quad 1\n" ++
  ".zero 0x1230\next2:\n.quad 2\n"

/-- A flagless `.note.GNU-stack`, as `Print` ends every program with: `ld` then gives each
linked image (`link.s`'s and the TLS ones) a `PT_GNU_STACK` of `RW`, which `elf_view.py check`
requires of every linked output. -/
def stackNote : String := ".section .note.GNU-stack,\"\",%progbits\n"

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

/-- The feature a form needs, from its constructor alone (not the checker's): FEAT_PAuth for
`retaa`/`retab`, FEAT_LSE for the atomic memory operations, `cas` and `casp`, FEAT_LRCPC for
`ldapr`; the barriers, ordered accesses and exclusives are Armv8.0 and need none. -/
def neededFeature : Instr → Option Feature
  | ⟨_, .RETA _⟩ => some .pauth
  | ⟨_, .ATOMIC ..⟩ | ⟨_, .ATOMICB ..⟩ | ⟨_, .ATOMICH ..⟩ | ⟨_, .CAS ..⟩ | ⟨_, .CASB ..⟩
  | ⟨_, .CASH ..⟩ | ⟨_, .CASP ..⟩ => some .lse
  | ⟨_, .LDAPR ..⟩ | ⟨_, .LDAPRB ..⟩ | ⟨_, .LDAPRH ..⟩ => some .rcpc
  | _ => none

/-- The feature lists the checker is run under: every list of length 0 to 4 over the features,
in every order and with repeats (the command line keeps the list it is given,
`--features=rcpc,lse`; a repeated entry must not stand in for a missing one, `[lse, lse,
pauth]`). -/
def featureLists : List FeatureSet :=
  (List.range 5).flatMap fun n =>
    (List.range n).foldl (fun ls _ => ls.flatMap fun l => Feature.all.map (l ++ [·])) [[]]

#guard featureLists.length == 1 + 3 + 9 + 27 + 81 && featureLists.eraseDups.length == featureLists.length &&
  featureLists.contains [.rcpc, .lse] && featureLists.contains [.lse, .lse, .pauth]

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

/-- The register slots of a form of step 20.5, in the order of the Arm ARM's syntax: the
numbers of `s` (and `casp`'s `s2`), `t`, `t2` and the base `n`, where it has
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

/-- Whether a store-exclusive is the permitted one GNU `as` warns of: status `wzr`, base `sp`,
stored register not the zero register (so not an overlap), which the printer must print as its
word. -/
def statusZrSp : Instr → Bool
  | ⟨_, .STXR s t a⟩ | ⟨_, .STXRB s t a⟩ | ⟨_, .STXRH s t a⟩ | ⟨_, .STLXR s t a⟩
  | ⟨_, .STLXRB s t a⟩ | ⟨_, .STLXRH s t a⟩ => zrNo s == 31 && spNo a.base == 31 && zrNo t != 31
  | _ => false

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
with the ordering of `L` and `o0`, the pairs from `Rs` and `Rt` and base `Rn`. Step 20.6b's
class theorems replace it. The failures, and how many words. -/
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

/-- The feature-gated samples, with their feature: FEAT_PAuth's authenticated returns, and every
accepted roster case whose constructor needs a feature (`neededFeature`). `as` must reject each
without its feature's `.arch_extension` and assemble it after that one alone; the checker must
gate each by its feature under every feature list (`gatingFailure`). -/
def gated : List (Feature × Instr) :=
  [(.pauth, ⟨.W64, .RETA .A⟩), (.pauth, ⟨.W64, .RETA .B⟩)] ++
  roster.filterMap fun (_, c) =>
    if c.expect == .accept then (neededFeature c.instr).map (·, c.instr) else none

/-- The roster's samples, each with its case (`genAtomic` emits them in order). -/
def atomicInsts (is : Array Inst) : Array (Inst × Case) :=
  (is.filter (atomicClasses.contains ·.cls)).zip (roster.map (·.2)).toArray

/-- The CONSTRAINED UNPREDICTABLE exclusives of the roster (`Expect.warn`): `as` must warn of
each and, without `--fatal-warnings`, give the word of its own fields (`exclusiveWord`), which
the decoder must refuse. -/
def unpredictable (is : Array Inst) : Array Inst :=
  (atomicInsts is).filterMap fun (i, c) => if c.expect matches .warn .. then some i else none

/-! ### Lean fixtures

L1: the decoder on every word a review cited and on the dispatch neighbours, by kernel
`decide`. L2: the checker's verdict and error constructor on the cited feature and operand
cases, by kernel `decide`. L3: the roster's completeness, the regression set and the printer's
`.inst` predicate, by `#guard`. -/

/-- L1, the words the decoder must refuse. -/
def l1Refused : List Nat := [0xc87f0441, 0x08607c83, 0xf8ffc020, 0x08000041, 0xc8107c30, 0xd503305f,
    0xd503309f, 0xd5033b9f, 0x483f7ffc, 0xd503309e, 0x88a00081, 0xf8a0c080, 0xf8a0c000,
    0xc8df83ff, 0xc81f03e2, 0xc8007c01, 0xc8c083df, 0x482500a4, 0xc81f03e3, 0xc8df03ff,
    0x483f7bfc, 0x48a20104, 0xd5033fdf, 0xb8204041]

open AArch64Asm.Decode in
example : ∀ w ∈ l1Refused, decodeNat w = none := by decide

/-- L1, the words the decoder must read, and as what. -/
def l1Reads : List (Nat × Instr) := [(0xf8bfc2cc, ⟨.W64, .LDAPR (xr 12) (base 22)⟩),
    (0xf8bfc3e8, ⟨.W64, .LDAPR (xr 8) (base 31)⟩),
    (0x88a07c81, ⟨.W32, .CAS .plain (wr 0) (wr 1) (base 4)⟩), (0x48227d04, caspX 2 3 4 5 8),
    (0x48a27d04, ⟨.W32, .CASH .plain (wr 2) (wr 4) (base 8)⟩),
    (0xf8bfcacc, ⟨.W64, .PRFM .plil3keep ⟨rs .W64 22, .reg ⟨⟨.W32, rz .W32 31⟩, ⟨.SXTW, .E0⟩⟩⟩⟩),
    (0xd5033bbf, ⟨.W64, .DMB .ISH⟩), (0xd5033f5f, ⟨.W64, .CLREX⟩),
    (0xf8626820, ⟨.W64, .LDR (xr 0) (.addr ⟨rs .W64 1, .reg ⟨⟨.W64, xr 2⟩, ⟨.UXTX, .E0⟩⟩⟩)⟩),
    (0xa9000440, ⟨.W64, .STP (xr 0) (xr 1) ⟨rs .W64 2, .imm ⟨ci 0, none⟩⟩⟩),
    (0xd503201f, ⟨.W64, .NOP⟩)]

open AArch64Asm.Decode in
example : ∀ p ∈ l1Reads, decodeNat p.1 = some p.2 := by decide

/-- L2: `ldapr x8, [sp]` needs `rcpc` (round 14's witnessed mutant accepted it under `[]`). -/
example : (checkInstr [] ⟨.W64, .LDAPR (xr 8) (base 31)⟩) matches .error (.featureDisabled .rcpc) := by
  decide
example : (checkInstr [.rcpc] ⟨.W64, .LDAPR (xr 8) (base 31)⟩) matches .ok _ := by decide
/-- L2: a malformed `casp` is `invalidOperands` with LSE absent too, not `featureDisabled`
(round 3). -/
example : (checkInstr [] (caspX 0 1 2 5 4)) matches .error (.unencodable (.invalidOperands _)) := by
  decide
example : (checkInstr [] ⟨.W32, .ATOMIC .ADD .plain (wr 0) (wr 1) (base 2)⟩) matches
    .error (.featureDisabled .lse) := by decide
example : (checkInstr [.lse] ⟨.W64, .LDAPR (xr 0) (base 1)⟩) matches
    .error (.featureDisabled .rcpc) := by decide
example : (checkInstr [.lse, .rcpc, .lse] ⟨.W64, .LDAPR (xr 0) (base 1)⟩) matches .ok _ := by decide
example : (checkInstr [] ⟨.W64, .DMB .ISH⟩) matches .ok _ := by decide
example : (checkInstr [] ⟨.W64, .STXR (wr 0) (xr 1) (base 0)⟩) matches
    .error (.unencodable (.statusOverlap _)) := by decide
example : (checkInstr [] ⟨.W64, .LDXP (xr 1) (xr 1) (base 2)⟩) matches
    .error (.unencodable (.pairOverlap _)) := by decide

/-- Every instruction a review cited (rounds 1 to 21), in Kraken's text: each is a roster case
or a literal of `boundaryLiterals` (`ldsetal x0, x1, [sp, #8]`, round 1, has no instruction:
the base takes no offset). -/
def citedTexts : List String :=
  ["casp x0, x1, x0, x1, [x2]", "ldxp x1, x1, [x2]", "casp w0, w1, w2, w3, [sp]",
   "ldadd w0, w1, [sp]", "stxp w1, x1, x2, [x3]", "stxp w2, x1, x2, [x3]",
   "stlxp wzr, x1, xzr, [sp]", "stxr wzr, x1, [sp]", "stlxp w0, x1, xzr, [sp]",
   "casp x0, x1, x2, x5, [x4]", "ldxp x1, x2, [x2]", "stxp w0, x1, x2, [x1]",
   "casp x0, x1, x0, x1, [x0]", "casp x2, x2, x4, x5, [x8]", "casp x0, x3, x4, x5, [x8]",
   "ldapr x0, [x1]", "casp x0, x0, x4, x4, [x8]", "clrex #0", "stxr w16, x16, [x1]",
   "stxrb w0, w1, [x2]", "casp x30, xzr, x30, xzr, [sp]", "casp x30, xzr, x30, xzr, [x30]", "casp x30, xzr, x0, x1, [x0]",
   "dmb ish", "dsb ish", "casp x30, xzr, x28, x29, [sp]", "ldapr x8, [sp]",
   "casp x30, xzr, x4, x7, [x8]", "ldapr x12, [x22]", "casp x0, x1, x4, xzr, [sp]",
   "casp x0, x0, x0, x0, [sp]", "stxr wzr, x2, [sp]", "casp x4, x5, x10, x12, [x4]",
   "ldar xzr, [x30]", "stxr w0, x1, [x0]", "casp x4, x7, x6, x7, [x7]", "ldar xzr, [sp]",
   "stxr wzr, x3, [sp]", "cash w2, w4, [x8]", "casp x3, x4, x6, x7, [x3]",
   "prfm plil3keep, [x22, wzr, sxtw #0]", "ldsmax w0, w1, [x2]"]

/-- Every raw word a review cited (rounds 1 to 21): each is an L1 word, or the word of an
accepted roster case. -/
def citedWords : List Nat :=
  [0xc87f0441, 0x08607c83, 0xf8ffc020, 0x08000041, 0xc8107c30, 0xd5033b9f, 0xd503309f,
   0x483f7ffc, 0xd503309e, 0x88a00081, 0xf8a0c080, 0xf8a0c000, 0xf8bfc2cc, 0xc8df83ff,
   0xc81f03e2, 0xc8c083df, 0xc8007c01, 0x482500a4, 0xc8df03ff, 0xc81f03e3, 0x48a20104,
   0x483f7bfc, 0x48227d04, 0xf8bfcacc, 0x483e7fde, 0xd503305f]

/-- The words Ubuntu's 2.42 `objdump` aborts on, which no roster word may be. -/
def abortWords : List Nat := [0xdd8339bf, 0xdd833abf, 0xdd833bbf, 0xddc339bf, 0xddc33abf, 0xddc33bbf]

-- L3: every cited word is an L1 word or an accepted roster case's, every cited instruction
-- is in the roster; the designated G1 entries are one per form;
-- the printer writes `.inst` for exactly the G6 cases, with Kraken's text in the comment and
-- the word of the case's fields; and no roster word is one `objdump` 2.42 aborts on.
#guard citedWords.all fun w => l1Refused.contains w || l1Reads.any (·.1 == w) ||
  roster.any fun (_, c) => c.expect == .accept &&
    (match checkInstr allFeatures c.instr with | .ok a => readLe a.bytes == w | .error _ => false)
#guard citedTexts.all fun t => roster.any (Print.instr ·.2.instr == t) || boundaryLiterals.any (·.1 == t)
#guard g1.map (Form.ofInstr ·.instr) == Form.all.map some
#guard roster.all fun (_, c) =>
  (AArch64.printInstr c.instr != Print.instr c.instr) == (c.expect == .inst) &&
  (c.expect != .inst || (exclusiveWord c.instr).any fun w =>
    AArch64.printInstr c.instr == ".inst 0x" ++
      String.ofList (List.replicate (8 - (hexDigits w).length) '0') ++ hexDigits w ++ "\t// " ++ Print.instr c.instr)
#guard roster.all fun (_, c) => match checkInstr allFeatures c.instr with
  | .ok a => !abortWords.contains (readLe a.bytes)
  | .error _ => true
#guard boundaryLiterals.all fun (_, w, _) => !abortWords.contains w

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
  -- The TLS images' sources (step 20.12), and the shared library defining `ext` and `ext2`.
  for (name, cls, defs, _) in tlsImages do
    let mut t := header ++ "l_start:\n"
    for i in is do
      if i.tlsLinked && (i.tlsClass.map cls.contains).getD false then
        t := t ++ s!"i_{i.k}:\n\t{i.text} // i_{i.k}\n"
    if defs != "ext" then t := t ++ tlsDefs (defs == "global")
    IO.FS.writeFile (dir / s!"tls-{name}.s") (t ++ stackNote)
  IO.FS.writeFile (dir / "tls-lib.s") (tlsDefs true ++ stackNote)
  IO.FS.writeFile (dir / "link-args.txt") args
  IO.FS.writeFile (dir / "link-extra.txt") (" ".intercalate (farGotSections.map (·.1)) ++ "\n")
  IO.FS.writeFile (dir / "link.s") (l ++ stackNote)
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
  -- The literal spellings at the dispatch boundary (`boundaryLiterals`), for `as` to assemble
  -- to their words (`boundary.bin`, checked in `refusals`).
  IO.FS.writeFile (dir / "boundary.s") (header ++ String.join (boundaryLiterals.map fun (t, _, _) =>
    s!"\t{t}\n"))
  -- The classes small enough to check whole (`exhaustiveFailures`).
  let (exFails, exN) := exhaustiveFailures
  for f in exFails.toList.take 50 do IO.eprintln s!"FAIL: {f}"
  unless exFails.isEmpty do fail := 1
  IO.println s!"a64-encoding-oracle: the decoder reads all {exN} words of the barrier and casp classes as the Arm ARM says ({exFails.size} failures)"
  -- The refused exclusives (`unpredictable`): `as` must warn of each, and, without
  -- `--fatal-warnings`, give words the decoder refuses (`refusals`).
  IO.FS.writeFile (dir / "unpredictable.s") (header ++ String.join ((unpredictable is).toList.map
    fun i => s!"\t{i.text} // i_{i.k}\n"))
  let nAcc := (is.filter (·.accepted)).size
  IO.println s!"a64-encoding-oracle: {is.size} samples: {nAcc} accepted ({words.size} printed as their word), {is.size - nAcc} refused ({(unpredictable is).size} CONSTRAINED UNPREDICTABLE exclusives); {gated.length} feature-gated; {farSamples.length} far and {farGotSamples.length} far GOT (linked only)"
  -- The roster: every case is a sample, each gets its expected verdict from the checker, and
  -- the printer writes `.inst` for exactly the `Expect.inst` ones (the permitted status `wzr`,
  -- base `sp`, `statusZrSp`); an exclusive is refused as an overlap exactly when the Arm ARM's
  -- rule says it is CONSTRAINED UNPREDICTABLE (`exclOverlap`).
  let ais := atomicInsts is
  unless ais.size == roster.length && (is.filter (atomicClasses.contains ·.cls)).size == roster.length do
    IO.eprintln s!"FAIL: {ais.size} roster samples, not {roster.length}"; fail := 1
  for (i, c) in ais do
    let ok := match c.expect, i.check with
      | .accept, .ok _ | .inst, .ok _ => true
      | .error _, .error (.unencodable (.invalidOperands _)) => true
      | .warn .status _, .error (.unencodable (.statusOverlap _)) => true
      | .warn .pair _, .error (.unencodable (.pairOverlap _)) => true
      | _, _ => false
    unless ok do
      let got := match i.check with | .ok _ => "accepts it" | .error e => s!"refuses it ({e})"
      IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): expected {reprStr c.expect}, but the checker {got}"
      fail := 1
    let asWord := AArch64.printInstr i.instr != Print.instr i.instr
    unless asWord == (c.expect == .inst) && statusZrSp i.instr == (c.expect == .inst) do
      IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): {if asWord then "" else "not "}printed as its word, {reprStr c.expect}"
      fail := 1
    if let some ov := exclOverlap i.instr then
      unless ov == (c.expect matches .warn ..) do
        IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): the Arm ARM's overlap rule says {ov}, the case {reprStr c.expect}"
        fail := 1
  -- The gating, under every feature list: of each gated form, which must need its feature, and
  -- of every accepted roster case (the Armv8.0 ones need none), whose word, decoded, also
  -- round-trips; a refused one is `unencodable` under every list, never `featureDisabled`.
  let mut gatings := 0
  -- Every form of the inventory that needs a feature has a gated sample (by `Form.ofInstr`,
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
  for (i, _) in ais do
    if i.accepted then
      gatings := gatings + 1
      if let some why := gatingFailure i.instr then
        IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): the checker gates it wrongly: {why}"; fail := 1
      if let .ok a := checkInstr allFeatures i.instr then
        match AArch64Asm.Decode.decodeBytes a.bytes with
        | some d => if let some why := roundTripFailure (readLe a.bytes) d then
            IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): its word {why}"; fail := 1
        | none => IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): the decoder refuses its word"; fail := 1
    else
      for fs in featureLists do
        unless checkInstr fs i.instr matches .error (.unencodable _) do
          IO.eprintln s!"FAIL: [i_{i.k}] {i.text} ({i.cls}): refused with every feature, but not as unencodable with {fs}"
          fail := 1
  IO.println s!"a64-encoding-oracle: the checker gates {gatings} forms right under all {featureLists.length} feature lists (every list of length 0 to 4, in every order, with repeats)"
  let count (p : Expect → Bool) := (roster.filter (p ·.2.expect)).length
  IO.println s!"a64-encoding-oracle: the roster's {roster.length} cases ({Form.all.length} forms, one each) get their verdicts: {count (· == .accept)} accepted, {count (· == .inst)} printed as their word, {count (· matches .error _)} invalid operands, {count (· matches .warn ..)} CONSTRAINED UNPREDICTABLE; {boundaryLiterals.length} literal spellings"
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

/-! ## The TLS link (step 20.12)

The TLS instances (`Inst.tlsLinked`), linked by GNU `ld` into the images of `tlsImages`, a static
executable, shared libraries and a PIE against a shared library: for each image, `tls-NAME.bin`
(the linked `.text`), `tls-NAME-syms.txt` (`nm`), `tls-NAME-relocs.txt` (`readelf -rW`, the
dynamic relocations, allowed here) and `tls-NAME-tls.txt` (the `PT_TLS` alignment). The tables of
`withLink L G T I D` are read from each image: `T` from the TLS segment (variant I: the first
byte at `TPREL` `align_up(16, p_align)`, SYSVABI64; a TLS symbol's `nm` value is its offset in
the segment), `I` and `D` from the dynamic relocations, the one `R_AARCH64_TLS_TPREL64` or
`R_AARCH64_TLSDESC` that identifies the symbol, by its dynamic symbol, or for a local definition
by symbol index 0 and its offset as the addend. A word `ld` keeps must equal our fragment
resolved with them, and decode to `normalise`; a word `ld` relaxes (initial-exec and the
descriptor in the executable, the descriptor beside initial-exec or in the PIE) must equal the
relaxed instruction, encoded here from the sample's resolved values: initial-exec to
local-exec `movz Xd, #TPREL >> 16, lsl #16` (the `adrp`'s register) and `movk Xt, #TPREL & 0xffff`
(the `ldr`'s); the descriptor to local-exec `movz x0`, `movk x0` (`x0` whatever the sample's
registers), `nop`, `nop`, and to initial-exec the `adrp` of the slot with the sample's register,
`ldr x0, [Xn, #lo12]` with the sample's base register, then `nop`, `nop` (observed in binutils
2.42, 2.45.1 and 2.46). Every image's TLS dynamic relocations must be exactly the slots and
descriptors its instances use, and the image has no other dynamic relocation, of any kind:
every relocation the dump's section headers declare is a row read here (a packed relative
relocation's `.relr.dyn` row is not, and fails), and no two rows' storage overlaps (a
descriptor 16 bytes, any other slot 8). -/

/-- AArch64's `movz Xd, #imm, lsl #16`, `movk Xd, #imm`, `adrp`, `ldr Xt, [Xn, #off]` and `nop`,
from the Arm ARM's encodings (not the encoder's). -/
def movz16 (d imm : Nat) : Nat := 0xd2a00000 ||| (imm % 0x10000) <<< 5 ||| d
def movk0 (d imm : Nat) : Nat := 0xf2800000 ||| (imm % 0x10000) <<< 5 ||| d
def adrpWord (d : Nat) (target pc : Int) : Nat :=
  let delta := ((target / 4096 - pc / 4096) % 0x200000).toNat
  0x90000000 ||| (delta % 4) <<< 29 ||| (delta / 4) <<< 5 ||| d
def ldr64Word (t n off : Nat) : Nat := 0xf9400000 ||| ((off / 8) % 0x200) <<< 10 ||| n <<< 5 ||| t
def nopWord : Nat := 0xd503201f

def leWord (n : Nat) : List UInt8 := (List.range 4).map fun j => UInt8.ofNat (n >>> (8 * j))

def tlsLink (m : Mode) (seed : Nat) (dir : System.FilePath) : IO UInt32 := do
  let is := insts m seed
  let mut failures : Array String := #[]
  let mut summary : Array String := #[]
  let mut total := 0
  for (name, cls, defs, link) in tlsImages do
    let text ← IO.FS.readBinFile (dir / s!"tls-{name}.bin")
    let syms := parseSyms (← IO.FS.readFile (dir / s!"tls-{name}-syms.txt"))
    let (relocs, declared, badRows) := parseRelocs (← IO.FS.readFile (dir / s!"tls-{name}-relocs.txt"))
    for b in badRows do failures := failures.push s!"tls-{name}: a relocation row that does not parse: {b}"
    -- Every relocation the dump's section headers declare is a row read here: a packed relative
    -- relocation (`.relr.dyn`, whose rows are not `R_AARCH64_` rows) or any other row skipped
    -- would otherwise go unchecked.
    if declared != relocs.size + badRows.size then
      failures := failures.push s!"tls-{name}: the dump declares {declared} dynamic relocations, but has {relocs.size + badRows.size} relocation rows"
    let align := (parseHex ((← IO.FS.readFile (dir / s!"tls-{name}-tls.txt")).trimAscii.toString)).getD 0
    let some base := syms.get? "l_start" | failures := failures.push s!"tls-{name}: no l_start"; continue
    let L : Kraken.Label → Option Int := fun s => (syms.get? s).map Int.ofNat
    -- TPREL of a symbol defined in the image.
    let T : Kraken.Label → Option Int := fun s =>
      if defs == "ext" || align == 0 then none else
      (L s).map fun v => ((16 + align - 1) / align * align : Nat) + v
    -- The one dynamic relocation row of type `ty` that identifies the symbol, by its index in the
    -- dump: its whole row (type, symbol and addend; the offset is the slot) is what an instance
    -- uses, and every row, of any kind, must be one an instance uses (below), so a duplicate
    -- fails, and another row at the same slot fails the storage check above.
    let rows := relocs.zipIdx
    -- The rows' storage is distinct: no two overlap (a descriptor is 16 bytes, every other slot
    -- 8), so no two symbols, or kinds, share a slot or descriptor.
    let size (r : Reloc) : Nat := if r.type == "R_AARCH64_TLSDESC" then 16 else 8
    let byOff := relocs.toList.mergeSort (fun a b => a.offset ≤ b.offset)
    for (r, r') in byOff.zip byOff.tail do
      if r'.offset < r.offset + size r then
        failures := failures.push s!"tls-{name}: two dynamic relocations share storage: {r.type} at {hexDigits r.offset} ({r.sym} + {r.addend}) and {r'.type} at {hexDigits r'.offset} ({r'.sym} + {r'.addend})"
    let slotRow (ty : String) (s : Kraken.Label) : Option (Reloc × Nat) :=
      let hits := rows.filter fun (r, _) => r.type == ty &&
        (if defs == "local" then r.sym == "" && some r.addend == (L s) else r.sym == s && r.addend == 0)
      match hits.toList with
      | [h] => some h
      | _ => none
    let I (s : Kraken.Label) : Option Int := (slotRow "R_AARCH64_TLS_TPREL64" s).map (·.1.offset)
    let D (s : Kraken.Label) : Option Int := (slotRow "R_AARCH64_TLSDESC" s).map (·.1.offset)
    let S := withLink L (fun _ => none) T I D
    let mut used : Std.HashSet Nat := {}
    let mut tally : Std.HashMap String Nat := {}
    let mut n := 0
    for i in is do
      unless i.tlsLinked && (i.tlsClass.map cls.contains).getD false do continue
      let .ok f := i.check | continue
      n := n + 1
      let fail (msg : String) := s!"tls-{name}: [i_{i.k}] {i.text} ({i.cls}): {msg}"
      let some pc := syms.get? s!"i_{i.k}" | failures := failures.push (fail "no label"); continue
      let ldBytes := (text.extract (pc - base) (pc - base + 4)).data.toList
      let some x := f.fixups.find? (·.kind.targetClass.tls) | continue
      let w0 := readLe f.bytes
      let reg := w0 % 32
      let tp := (T x.symbol).getD 0
      -- What `ld` does with the instance in this image.
      let treat := match x.kind.targetClass, link, name with
        | .tprel, _, _ => "LE"
        | .gottprel, "exec", _ => "IE>LE"
        | .gottprel, _, _ => "IE"
        | _, "exec", _ => "GD>LE"
        | _, _, "desc" | _, _, "desc-local" => "GD"
        | _, _, _ => "GD>IE"
      tally := tally.insert treat ((tally.getD treat 0) + 1)
      let rowOf := slotRow (if treat == "GD" then "R_AARCH64_TLSDESC" else "R_AARCH64_TLS_TPREL64") x.symbol
      let slotOf := rowOf.map (·.1.offset : Reloc × Nat → Int)
      if treat ∈ ["IE", "GD", "GD>IE"] then
        match rowOf with
        | none => failures := failures.push (fail s!"no single dynamic relocation identifies the {if treat == "GD" then "descriptor" else "slot"} of {x.symbol}"); continue
        | some (_, j) => used := used.insert j
      if treat ∈ ["LE", "IE>LE", "GD>LE"] && (T x.symbol).isNone then
        failures := failures.push (fail s!"no TPREL for {x.symbol}"); continue
      let a := slotOf.getD 0
      let relaxed : Option Nat := match treat, x.kind with
        | "IE>LE", .tlsieAdrGottprelPage21 => some (movz16 reg (tp.toNat >>> 16))
        | "IE>LE", _ => some (movk0 reg tp.toNat)
        | "GD>LE", .tlsdescAdrPage21 => some (movz16 0 (tp.toNat >>> 16))
        | "GD>LE", .tlsdescLd64Lo12 => some (movk0 0 tp.toNat)
        | "GD>LE", _ => some nopWord
        | "GD>IE", .tlsdescAdrPage21 => some (adrpWord reg a pc)
        | "GD>IE", .tlsdescLd64Lo12 => some (ldr64Word 0 (w0 / 32 % 32) (a.toNat % 4096))
        | "GD>IE", _ => some nopWord
        | _, _ => none
      match relaxed with
      | some w =>
        if leWord w != ldBytes then
          failures := failures.push (fail s!"{treat}: ld's word {hexWord ldBytes}, the relaxed {hexWord (leWord w)}")
      | none =>
        match f.resolveWith S pc with
        | .error e => failures := failures.push (fail s!"{treat}: resolve failed where ld's link succeeded: {e}")
        | .ok o =>
          if o != ldBytes then
            failures := failures.push (fail s!"{treat}: linked words differ: ours {hexWord o}, ld {hexWord ldBytes}")
          else if !decodesTo S pc i.instr ldBytes then
            failures := failures.push (fail s!"{treat}: ld's word {hexWord ldBytes} does not decode to normalise")
    -- Every dynamic relocation row (`R_AARCH64_TLS_DTPMOD64`, `_DTPREL64` and the non-TLS kinds
    -- included) is the very row an instance's slot or descriptor uses.
    for (r, j) in rows do
      unless used.contains j do
        failures := failures.push s!"tls-{name}: a dynamic relocation no instance uses: {r.type} at {hexDigits r.offset} ({r.sym} + {r.addend})"
    let ts := tally.toList.mergeSort (fun a b => a.1 ≤ b.1)
    -- Every model the image links has instances.
    if cls.any (fun c => !(is.any fun i => i.tlsLinked && i.tlsClass == some c)) || n == 0 then
      failures := failures.push s!"tls-{name}: no instance of a model it links"
    summary := summary.push s!"{name} {n} ({", ".intercalate (ts.map fun (k, v) => s!"{k} {v}")})"
    total := total + n
  for f in failures.toList.take 50 do IO.eprintln s!"FAIL {f}"
  IO.println s!"a64-encoding-oracle: TLS link: {total} instances in {tlsImages.length} images: {"; ".intercalate summary.toList}; {failures.size} failures"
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

/-- `as`'s messages about `file`, by line: each one's severity (`Error`, `Warning`) and text. -/
def messagesAt (file err : String) : Std.HashMap Nat (List (String × String)) :=
  (err.splitOn "\n").foldl (fun acc l =>
    match l.splitOn ":" with
    | f :: n :: sev :: rest =>
      let sev := sev.trimAscii.toString
      if f.endsWith file && (sev == "Error" || sev == "Warning") then
        match n.toNat? with
        | some k => acc.insert k (acc.getD k [] ++ [(sev, ":".intercalate rest)])
        | none => acc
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
  let f0 := failures.size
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
  -- Without `--fatal-warnings` too, `as`'s warning at each line is exactly the case's own
  -- diagnostic, once GNU's echo of the instruction (from ` --`, with or without a space
  -- before the instruction) is stripped.
  let umsgs := messagesAt "unpredictable.s" (← IO.FS.readFile (dir / "unpredictable.err"))
  let uCases := (atomicInsts (insts m seed)).filterMap fun (i, c) =>
    match c.expect with | .warn _ d => some (i, d) | _ => none
  if uCases.size != us.size then
    failures := failures.push s!"{uCases.size} warned roster cases, but {us.size} lines of unpredictable.s"
  for ((i, d), j) in uCases.zipIdx do
    let here := umsgs.getD (refusedLine j) []
    unless here.any fun (s, t) => s == "Warning" &&
        ((t.splitOn " --").headD "").trimAscii.toString == d do
      failures := failures.push s!"[i_{i.k}] {i.text} ({i.cls}): without --fatal-warnings, as says {here}, not Warning: {d}"
  IO.println s!"a64-encoding-oracle: as gives the CONSTRAINED UNPREDICTABLE exclusives' {us.size} words from their own fields, with each case's warning, and the decoder refuses each ({failures.size - f0} failures)"
  -- Each refused roster case: `as`'s message at its line is its path's, `Error` for invalid
  -- operands and `Warning` for an overlap, with the case's diagnostic.
  let f1 := failures.size
  let msgs := messagesAt "refused.s" (← IO.FS.readFile (dir / "refused.err"))
  let refK : Std.HashMap Nat Nat :=
    (refusedInsts m seed).zipIdx.foldl (fun acc (i, j) => acc.insert i.k j) {}
  let mut nDiag := 0
  for (i, c) in atomicInsts (insts m seed) do
    let want : Option (String × String) := match c.expect with
      | .error d => some ("Error", d) | .warn _ d => some ("Warning", d) | _ => none
    let some (sev, d) := want | continue
    nDiag := nDiag + 1
    let some j := refK.get? i.k
      | failures := failures.push s!"[i_{i.k}] {i.text} ({i.cls}): not a refused sample"; continue
    let here := msgs.getD (refusedLine j) []
    unless here.any fun (s, t) => s == sev && (t.splitOn d).length > 1 do
      failures := failures.push s!"[i_{i.k}] {i.text} ({i.cls}): as says {here}, not {sev}: {d}"
  IO.println s!"a64-encoding-oracle: as gives each of the roster's {nDiag} refused cases its path's message and diagnostic ({failures.size - f1} failures)"
  -- The literal spellings at the dispatch boundary (`boundary.bin`, `as --fatal-warnings`):
  -- each its word, which the decoder refuses.
  let f2 := failures.size
  let bb := (← IO.FS.readBinFile (dir / "boundary.bin")).data.toList
  if bb.length != 4 * boundaryLiterals.length then
    failures := failures.push s!"boundary.bin has {bb.length} bytes, not 4 for each of the {boundaryLiterals.length} literals"
  else
    for ((t, w, _), j) in boundaryLiterals.zipIdx do
      let got := readLe ((bb.drop (4 * j)).take 4)
      if got != w then failures := failures.push s!"{t}: as gives {hex8 got}, not {hex8 w}"
      if let some d := AArch64Asm.Decode.decodeBytes (le4 w) then
        failures := failures.push s!"{t} ({hex8 w}): the decoder decodes {Print.instr d}"
  IO.println s!"a64-encoding-oracle: as assembles the {boundaryLiterals.length} literal spellings at the dispatch boundary to their words, and the decoder refuses each ({failures.size - f2} failures)"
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
  | ["tlslink", m, seed, dir] => run tlsLink m seed dir
  | ["split", m, seed, dir] => run split m seed dir
  | ["refusals", m, seed, dir] => run refusals m seed dir
  | ["issues", m, seed] => run (fun m s _ => issues m s) m seed "."
  | ["stats", m, seed] => run (fun m s _ => stats m s) m seed "."
  | _ =>
    IO.eprintln "usage: a64-encoding-oracle (gen|compare|link|tlslink|text|split|refusals) (quick|large) SEED DIR\n       a64-encoding-oracle stats (quick|large) SEED"
    return 2
