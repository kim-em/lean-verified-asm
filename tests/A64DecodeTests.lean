/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import A64EncodeTests
import AArch64Asm.Decode.Normalise
import AArch64Asm.Decode.Inverse.Branch
import AArch64Asm.Decode.Inverse.Resolve
import AArch64Asm.Decode.Inverse.DataReg
import AArch64Asm.Decode.Inverse.Atomic

/-!
# AArch64 decoder unit tests (milestone 15, step 15.4)

* **Known words.** Every word of the encoder's unit tests (`A64EncodeTests.known`,
  `atomicKnown`, `lseKnown`, `accepted` and `tls`, the words GNU `as` gives for Kraken's printed
  forms) decodes to `normalise` of its
  instruction; the ones with a fixup do so after `Fragment.resolveWith`, under several layouts
  of all five tables of `withLink L G T I D`.
* **decode ∘ encode = normalise** on generated instances of every encoder class, at both
  widths, at the ends of every field's range and past them (the encoder refuses those), with
  symbolic targets, `:lo12:` fields and the GOT and TLS modifiers resolved under several
  layouts, and constant expressions folded.
* **The decoder's image is the encoder's.** Every word `decode` accepts encodes back to itself,
  and its decoded instruction is already normal (`normalise` leaves it unchanged): over random
  words in every class's encoding space, over uniformly random words, and over every logical
  immediate `N:immr:imms` (exactly one decodable word per bitmask value).
* **`none`** for a sample of words outside the encoder's set: unallocated and reserved
  encodings, other instructions (SIMD, literal loads, the atomic memory operations Kraken lacks,
  `ldlar`/`stllr`, other hints, barriers and system registers), and the forms the encoder
  refuses (writeback to a transferred register, a pair load into one register, a
  store-exclusive's status register that is stored or the base, an odd `casp` register, the
  byte register offset with `S = 0`, a logical immediate with `immr` above its element size,
  `smulh` with `Ra ≠ 31`, …).
* **The inverse's toolkit** (milestone 19, step 19.17: `AArch64Asm.Decode.Inverse.Bits` and
  `Resolve`), on representative forms (not every field kind the class proofs meet; the logical
  immediates' bitmask, for one, is not exercised): `clz` (registers and fixed fields); `b` and
  `adr` with a literal displacement and with a symbol (`JUMP26`, `ADR_PREL_LO21`); `adrp` of a
  modifier's page (`ADR_GOT_PAGE` and the TLS pages, `immhi:immlo`); `ldr` with `:lo12:`
  (`LDST64_ABS_LO12_NC`, a scaled field, or under a modifier, `LD64_GOT_LO12_NC` and the TLS
  loads); at a symbolic width, `ldr` with a literal offset, `ldrsb` with
  `:lo12:` and `extr`; `udf` (a bare operand); and a fixed word (`nop`). Each is the full
  statement `encode i = .ok f → f.resolveWith S pc = .ok bs →
  decodeBytes bs = some (normalise S pc i)`, for every symbol map `S`, as a private theorem the audit checks. The `b`,
  `udf` and `nop` ones call the class proof (`AArch64Asm.Decode.Inverse.Branch.inverse`, step
  19.21).
-/

open Kraken.AArch64 AArch64Asm.Encode AArch64Asm.Decode VerifiedAsm.Encode

namespace A64DecodeTests

/-! ## The round trip -/

/-- The link with every label at `l`, every GOT slot at `g`, every thread-pointer offset `t`,
its GOT slot at `i` and every TLS descriptor at `d`. -/
def link (l g t i d : Int) : SymMap :=
  withLink (fun _ => some l) (fun _ => some g) (fun _ => some t) (fun _ => some i) (fun _ => some d)

/-- The layouts the round trip resolves under: the five tables at distinct addresses, the
instruction at `pc` (backwards, forwards, far for `adrp`, and across `2^64`; a thread-pointer
offset small, at the top of `TPREL_HI12`'s range, and out of it). -/
def layouts : List (SymMap × Int) :=
  [(link 0x41238 0x52ff8 0x1238 0x53010 0x54020, 0x40000),
   (link 0x10 0x3008 0x10 0x3020 0x3ff0, 0x7ff0),
   (link 0x12345678 0x7654320 0xfffff8 0x7654328 0x7654330, 0x1000),
   (link (2 ^ 64 - 8) (2 ^ 64 - 16) (2 ^ 64 - 8) (2 ^ 64 - 24) (2 ^ 64 - 32), 8)]

/-- What the round trip gives for one instruction. -/
inductive Outcome where
  /-- The encoder refuses it (and `normalise` leaves it unchanged). -/
  | refused
  /-- It encodes, but resolves under none of the layouts (a fixup out of range). -/
  | unresolved
  /-- It encodes, and under every layout where it resolves the word decodes to its normal form. -/
  | ok
  | bad (msg : String)

def roundTrip (i : Instr) : Outcome :=
  match encode i with
  | .error _ =>
    if layouts.all fun (S, pc) => normalise S pc i == i then .refused
    else .bad s!"{Print.instr i}: refused, but normalise rewrites it"
  | .ok f =>
    let rs := layouts.filterMap fun (S, pc) =>
      match f.resolveWith S pc with
      | .ok bs => some (S, pc, bs)
      | .error _ => none
    -- Where the fixup doesn't resolve, `normalise` leaves the instruction alone.
    if !(layouts.all fun (S, pc) =>
        (f.resolveWith S pc).toOption.isSome || normalise S pc i == i) then
      .bad s!"{Print.instr i}: unresolved, but normalise rewrites it"
    else
    if rs.isEmpty then .unresolved else
    match rs.find? fun (S, pc, bs) => decodeBytes bs != some (normalise S pc i) with
    | some (S, pc, bs) =>
      .bad s!"{Print.instr i} at {pc}: decoded {(decodeBytes bs).map Print.instr}, normal form \
        {Print.instr (normalise S pc i)}"
    | none => .ok

/-- The failures of a class's instances, and how many round-tripped, were refused, and didn't
resolve. -/
structure Stats where
  ok : Nat := 0
  refused : Nat := 0
  unresolved : Nat := 0
  bad : List String := []
  deriving Repr

def stats (is : List Instr) : Stats :=
  is.foldl (init := {}) fun s i =>
    match roundTrip i with
    | .ok => { s with ok := s.ok + 1 }
    | .refused => { s with refused := s.refused + 1 }
    | .unresolved => { s with unresolved := s.unresolved + 1 }
    | .bad m => { s with bad := m :: s.bad }

/-! ## Known words -/

/-- The encoder's known words, each decoded (after resolving its fixup) to its normal form. -/
def knownFailures : List String :=
  (A64EncodeTests.known ++ A64EncodeTests.atomicKnown ++ A64EncodeTests.lseKnown ++
      A64EncodeTests.accepted ++ A64EncodeTests.tls).filterMap fun (i, _) =>
    match roundTrip i with
    | .ok => none
    | .bad m => some m
    | .refused => some s!"{Print.instr i}: refused"
    | .unresolved => some s!"{Print.instr i}: unresolved"

/-- info: [] -/
#guard_msgs in
#eval knownFailures

-- Spot checks against the words GNU `as` gives.
#guard decode 0x913ffc20 == some ⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.int64 4095, .S0⟩)⟩
#guard decode 0x121f7820 == some ⟨.W32, .AND_i .W0 .W1 (.int64 0xfffffffe)⟩
#guard decode 0x927ff820 == some ⟨.W64, .AND_i .X0 .X1 (.int64 (-2))⟩
#guard decode 0x36180040 == some ⟨.W32, .TBZ .W0 3 (.int64 8)⟩
#guard decode 0xb6fbffe3 == some ⟨.W64, .TBZ .X3 63 (.int64 32764)⟩
#guard decode 0xd503201f == some ⟨.W64, .NOP⟩
#guard decode 0xd65f03c0 == some ⟨.W64, .RET .X30⟩
#guard decode 0xd65f03e0 == some ⟨.W64, .RET .XZR⟩
#guard decode 0xf0ffffe3 == some ⟨.W64, .ADRP .X3 (.int64 (-4096))⟩
#guard decode 0x707fffe0 == some ⟨.W64, .ADR .X0 (.int64 1048575)⟩
#guard decode 0x38627820 == some ⟨.W32, .LDRB .W0 ⟨.X1, .reg ⟨⟨.W64, .X2⟩, ⟨.UXTX, .E0⟩⟩⟩⟩
#guard decode 0x78626820 == some ⟨.W32, .LDRH .W0 ⟨.X1, .reg ⟨⟨.W64, .X2⟩, ⟨.UXTX, .E0⟩⟩⟩⟩
#guard decode 0xa9bf7bfd == some ⟨.W64, .STP .X29 .X30 ⟨.SP, .imm ⟨.int64 (-16), some .Pre⟩⟩⟩
#guard decode 0x00000000 == some ⟨.W64, .UDF 0⟩
-- Milestone 20's forms: `ldaxr x1, [x0]`, `stlxr w2, x1, [x0]`, `ldxp xzr, x1, [x4]`,
-- `ldaddal x1, x2, [sp]`, `ldaprb w0, [x1]`, `casp x30, xzr, x2, x3, [x4]`, `dmb ishld`, `clrex`.
#guard decode 0xc85ffc01 == some ⟨.W64, .LDAXR .X1 ⟨.X0⟩⟩
#guard decode 0xc802fc01 == some ⟨.W64, .STLXR .W2 .X1 ⟨.X0⟩⟩
#guard decode 0xc87f049f == some ⟨.W64, .LDXP .XZR .X1 ⟨.X4⟩⟩
#guard decode 0xf8e103e2 == some ⟨.W64, .ATOMIC .ADD .acquireRelease .X1 .X2 ⟨.SP⟩⟩
#guard decode 0x38bfc020 == some ⟨.W32, .LDAPRB .W0 ⟨.X1⟩⟩
#guard decode 0x483e7c82 == some ⟨.W64, .CASP .plain .X30 .XZR .X2 .X3 ⟨.X4⟩⟩
#guard decode 0xd50339bf == some ⟨.W64, .DMB .ISHLD⟩
#guard decode 0xd5033f5f == some ⟨.W64, .CLREX⟩

-- Normalisation of what the encoding loses.
def L0 : Kraken.Label → Option Int := fun _ => some 0x41238
/-- The GOT slots, elsewhere. -/
def G0 : Kraken.Label → Option Int := fun _ => some 0x52ff8
/-- The labels at `L0`, the GOT slots at `G0`, the thread-pointer offsets 0x123458, their GOT
slots at 0x53010 and the TLS descriptors at 0x54028. -/
def S0 : SymMap :=
  withLink L0 G0 (fun _ => some 0x123458) (fun _ => some 0x53010) (fun _ => some 0x54028)
#guard normalise S0 0 ⟨.W32, .NOP⟩ == ⟨.W64, .NOP⟩
#guard normalise S0 0 ⟨.W64, .TBZ .X3 5 (.int64 8)⟩ == ⟨.W32, .TBZ .W3 5 (.int64 8)⟩
#guard normalise S0 0 ⟨.W64, .TBNZ .X3 32 (.int64 8)⟩ == ⟨.W64, .TBNZ .X3 32 (.int64 8)⟩
#guard normalise S0 0 ⟨.W32, .AND_i .W0 .W1 (.int64 (-2))⟩ == ⟨.W32, .AND_i .W0 .W1 (.int64 0xfffffffe)⟩
#guard normalise S0 0 ⟨.W64, .AND_i .X0 .X1 (.int64 (-2))⟩ == ⟨.W64, .AND_i .X0 .X1 (.int64 (-2))⟩
#guard normalise S0 0 ⟨.W64, .MOVZ .X0 (.add (.int64 1) (.int64 2)) .LSL0⟩ ==
  ⟨.W64, .MOVZ .X0 (.int64 3) .LSL0⟩
#guard normalise S0 0 ⟨.W64, .RET .X19⟩ == ⟨.W64, .RET .X19⟩
-- Resolution: displacements, the page displacement, the low 12 bits.
#guard normalise S0 0x40000 ⟨.W64, .B (.label "f")⟩ == ⟨.W64, .B (.int64 0x1238)⟩
#guard normalise S0 0x40000 ⟨.W64, .ADRP .X0 (.pg_hi21 (.label "f"))⟩ ==
  ⟨.W64, .ADRP .X0 (.int64 0x1000)⟩
#guard normalise S0 0x40000 ⟨.W64, .ADD_e .X0 .X0 (.imm ⟨.lo12 (.label "f"), .S0⟩)⟩ ==
  ⟨.W64, .ADD_e .X0 .X0 (.imm ⟨.int64 0x238, .S0⟩)⟩
#guard normalise S0 0x40000 ⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.lo12 (.label "f"), none⟩⟩)⟩ ==
  ⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.int64 0x238, none⟩⟩)⟩
-- An undefined symbol is left alone.
#guard normalise (fun _ _ => none) 0 ⟨.W64, .B (.label "f")⟩ ==
  ⟨.W64, .B (.label "f")⟩
-- The GOT forms: the page displacement and the low 12 bits of the slot (at `G0`), not of the
-- symbol (at `L0`).
#guard normalise S0 0x40000 ⟨.W64, .ADRP .X0 (.pg_hi21 (.sym .got "f"))⟩ ==
  ⟨.W64, .ADRP .X0 (.int64 0x12000)⟩
#guard normalise S0 0x40000 ⟨.W64, .LDR .X1 (.addr ⟨.X0, .imm ⟨.lo12 (.sym .got "f"), none⟩⟩)⟩ ==
  ⟨.W64, .LDR .X1 (.addr ⟨.X0, .imm ⟨.int64 0xff8, none⟩⟩)⟩
-- No slot, or a misaligned one, or a GOT form the encoder refuses: left alone.
#guard normalise (withGot L0 fun _ => none) 0 ⟨.W64, .ADRP .X0 (.pg_hi21 (.sym .got "f"))⟩ ==
  ⟨.W64, .ADRP .X0 (.pg_hi21 (.sym .got "f"))⟩
#guard normalise (withGot L0 fun _ => some 0x52ffc) 0
    ⟨.W64, .LDR .X1 (.addr ⟨.X0, .imm ⟨.lo12 (.sym .got "f"), none⟩⟩)⟩ ==
  ⟨.W64, .LDR .X1 (.addr ⟨.X0, .imm ⟨.lo12 (.sym .got "f"), none⟩⟩)⟩
#guard normalise S0 0 ⟨.W64, .STR .X1 ⟨.X0, .imm ⟨.lo12 (.sym .got "f"), none⟩⟩⟩ ==
  ⟨.W64, .STR .X1 ⟨.X0, .imm ⟨.lo12 (.sym .got "f"), none⟩⟩⟩

/-- Whether `normalise` leaves `i` unchanged (under `S` at `pc`). -/
def unchanged (i : Instr) (S : SymMap := S0) (pc : Int := 0) : Bool :=
  normalise S pc i == i

-- What the encoder refuses is never rewritten into something it accepts: a logical immediate
-- that truncates to a bitmask, constant expressions that fold out of range, a `tbz` bit past
-- the width (or a misaligned target, which would otherwise become the W form), and symbols
-- that are undefined, out of range or misaligned for their fixup.
#guard (encode ⟨.W32, .AND_i .W0 .W1 (.int64 0x100000001)⟩).toOption.isNone
#guard (encode ⟨.W32, .AND_i .W0 .W1 (.int64 1)⟩).toOption.isSome
#guard unchanged ⟨.W32, .AND_i .W0 .W1 (.int64 0x100000001)⟩
#guard unchanged ⟨.W32, .AND_i .W0 .W1 (.int64 (-2147483649))⟩
#guard unchanged ⟨.W64, .MOVZ .X0 (.add (.int64 65535) (.int64 1)) .LSL0⟩
#guard unchanged ⟨.W64, .ADD_e .X0 .X1 (.imm ⟨.add (.int64 4000) (.int64 100), .S0⟩)⟩
#guard unchanged ⟨.W64, .LDR .X0 (.addr ⟨.X1, .imm ⟨.add (.int64 4) (.int64 0), none⟩⟩)⟩
#guard unchanged ⟨.W64, .TBZ .X0 64 (.int64 8)⟩
#guard unchanged ⟨.W64, .TBNZ .X0 3 (.int64 6)⟩
#guard unchanged ⟨.W64, .B (.label "f")⟩ (withGot (fun _ => none) G0)
#guard unchanged ⟨.W64, .TBZ .X0 3 (.label "f")⟩
#guard unchanged ⟨.W64, .LDR .X0 (.addr ⟨.X0, .imm ⟨.lo12 (.label "f"), none⟩⟩)⟩
  (withGot (fun _ => some 0x41234) G0)
#guard unchanged ⟨.W64, .ADRP .X0 (.label "f")⟩ (withGot (fun _ => some (2 ^ 33)) G0)

/-! ## Generated instances of every class -/

def ws : List RegWidth := [.W32, .W64]
def rs : List Nat := [0, 1, 17, 30, 31]
/-- Register numbers `(d, n, m)`: distinct, all 31, mixed. -/
def r3 : List (Nat × Nat × Nat) := [(0, 1, 2), (31, 31, 31), (30, 17, 0), (1, 31, 30)]
def lbl : ConstExpr := .label "s"
def symk (k : Int64) : ConstExpr := .add (.label "s") (.int64 k)
def lit (k : Int) : ConstExpr := .int64 (Int64.ofInt k)
def conds : List CondCode :=
  [.EQ, .NE, .CS, .CC, .MI, .PL, .VS, .VC, .HI, .LS, .GE, .LT, .GT, .LE, .AL, .NV]
def shifts : List ShiftType := [.LSL, .LSR, .ASR, .ROR]
def extends_ : List ExtendType := [.UXTB, .UXTH, .UXTW, .UXTX, .SXTB, .SXTH, .SXTW, .SXTX]
def amounts : List ExtendAmount := [.E0, .E1, .E2, .E3, .E4]

def genAddSubImm : List Instr :=
  ws.flatMap fun w => r3.flatMap fun (d, n, _) =>
    [lit 0, lit 1, lit 4095, lit 1234, lit 4096, lit (-1), .add (lit 4000) (lit 95), .lo12 lbl,
      .lo12 (symk 16), lbl, .lo12 (.sym .tprel "s"), .lo12 (.add (.sym .tprel "s") (lit 16)),
      .hi12 (.sym .tprel "s"), .hi12 (.add (.sym .tprel "s") (lit 4096)), .hi12 lbl,
      .lo12 (.sym .tlsdesc "s"), .lo12 (.sym .gottprel "s")].flatMap fun e =>
      [ImmShift.S0, .S12].flatMap fun sh =>
        let i : ExtOrImmReg := .imm ⟨e, sh⟩
        [⟨w, .ADD_e (sp w d) (sp w n) i⟩, ⟨w, .ADDS_e (zr w d) (sp w n) i⟩,
         ⟨w, .SUB_e (sp w d) (sp w n) i⟩, ⟨w, .SUBS_e (zr w d) (sp w n) i⟩]

def genAddSubExt : List Instr :=
  ws.flatMap fun w => r3.flatMap fun (d, n, m) =>
    extends_.flatMap fun t => amounts.flatMap fun a => ws.flatMap fun rw =>
      let e : ExtOrImmReg := .ext ⟨⟨rw, zr rw m⟩, ⟨t, a⟩⟩
      [⟨w, .ADD_e (sp w d) (sp w n) e⟩, ⟨w, .ADDS_e (zr w d) (sp w n) e⟩,
       ⟨w, .SUB_e (sp w d) (sp w n) e⟩, ⟨w, .SUBS_e (zr w d) (sp w n) e⟩]

def shiftAmounts : List Int64 := [0, 1, 31, 32, 63, 64, -1]

def genAddSubShift : List Instr :=
  ws.flatMap fun w => r3.flatMap fun (d, n, m) =>
    shifts.flatMap fun s => shiftAmounts.flatMap fun a =>
      let s2 : ShiftRegExpr w := ⟨zr w m, a, s⟩
      [⟨w, .ADD_s (zr w d) (zr w n) s2⟩, ⟨w, .ADDS_s (zr w d) (zr w n) s2⟩,
       ⟨w, .SUB_s (zr w d) (zr w n) s2⟩, ⟨w, .SUBS_s (zr w d) (zr w n) s2⟩]

def genLogicalShift : List Instr :=
  ws.flatMap fun w => r3.flatMap fun (d, n, m) =>
    shifts.flatMap fun s => shiftAmounts.flatMap fun a =>
      let s2 : ShiftRegExpr w := ⟨zr w m, a, s⟩
      let (d, n) := (zr w d, zr w n)
      [⟨w, .AND_s d n s2⟩, ⟨w, .BIC_s d n s2⟩, ⟨w, .ORR_s d n s2⟩, ⟨w, .ORN_s d n s2⟩,
       ⟨w, .EOR_s d n s2⟩, ⟨w, .EON_s d n s2⟩, ⟨w, .ANDS_s d n s2⟩, ⟨w, .BICS_s d n s2⟩]

def genCarry : List Instr :=
  ws.flatMap fun w => r3.flatMap fun (d, n, m) =>
    let (d, n, m) := (zr w d, zr w n, zr w m)
    [⟨w, .ADC d n m⟩, ⟨w, .ADCS d n m⟩, ⟨w, .SBC d n m⟩, ⟨w, .SBCS d n m⟩]

def logicalValues : List ConstExpr :=
  [lit 1, lit 2, lit 0xff, lit 0x5555555555555555, lit (-2), lit 0x80000000, lit 0xfffffffe,
   lit 0x7fffffff, lit (-(2 ^ 31)), lit 0x0f0f0f0f, lit 0x8000000000000000,
   lit 0x7fffffffffffffff, lit 0x3c3c3c3c, lit 0xffff0000ffff0000, lit (-4294967296),
   .add (lit 0xf0) (lit 0xf), .sub (lit 0) (lit 4), lit 5, lit 0, lit (-1), lit 0xffffffff,
   lit 0x100000001, lit (-(2 ^ 31) - 1), lbl]

def genLogicalImm : List Instr :=
  ws.flatMap fun w => [(0, 1), (31, 31), (30, 17)].flatMap fun (d, n) =>
    logicalValues.flatMap fun c =>
      [⟨w, .AND_i (sp w d) (zr w n) c⟩, ⟨w, .ORR_i (sp w d) (zr w n) c⟩,
       ⟨w, .EOR_i (sp w d) (zr w n) c⟩, ⟨w, .ANDS_i (zr w d) (zr w n) c⟩]

def moveValues : List ConstExpr :=
  [lit 0, lit 1, lit 65535, lit 1234, .add (lit 65000) (lit 535), lit 65536, lit (-1), lbl]

def genMoveWide : List Instr :=
  rs.flatMap fun d => moveValues.flatMap fun i =>
    ([MovShift.LSL0, .LSL16].flatMap fun sh =>
      [(⟨.W32, .MOVZ (zr .W32 d) i sh⟩ : Instr), ⟨.W32, .MOVK (zr .W32 d) i sh⟩,
       ⟨.W32, .MOVN (zr .W32 d) i sh⟩]) ++
    ([MovShift.LSL0, .LSL16, .LSL32, .LSL48].flatMap fun sh =>
      [(⟨.W64, .MOVZ (zr .W64 d) i sh⟩ : Instr), ⟨.W64, .MOVK (zr .W64 d) i sh⟩,
       ⟨.W64, .MOVN (zr .W64 d) i sh⟩])

/-- Every `(immr, imms)` at 32 bits (and past them by one), a sample at 64. -/
def genBitfield : List Instr :=
  let w32 := (List.range 33).flatMap fun r => (List.range 33).flatMap fun s =>
    let (d, n) := (zr .W32 0, zr .W32 1)
    [(⟨.W32, .SBFM d n r s⟩ : Instr), ⟨.W32, .BFM d n r s⟩, ⟨.W32, .UBFM d n r s⟩]
  let w64 := [0, 1, 31, 32, 62, 63, 64].flatMap fun r => [0, 1, 31, 32, 62, 63, 64].flatMap fun s =>
    r3.flatMap fun (d, n, _) =>
      let (d, n) := (zr .W64 d, zr .W64 n)
      [(⟨.W64, .SBFM d n r s⟩ : Instr), ⟨.W64, .BFM d n r s⟩, ⟨.W64, .UBFM d n r s⟩]
  w32 ++ w64

def genExtract : List Instr :=
  ws.flatMap fun w => r3.flatMap fun (d, n, m) =>
    [0, 1, 8, 31, 32, 63, 64].map fun lsb => ⟨w, .EXTR (zr w d) (zr w n) (zr w m) lsb⟩

def genDp : List Instr :=
  (ws.flatMap fun w => r3.flatMap fun (d, n, m) =>
    let (d, n, m) := (zr w d, zr w n, zr w m)
    [⟨w, .UDIV d n m⟩, ⟨w, .SDIV d n m⟩, ⟨w, .LSLV d n m⟩, ⟨w, .LSRV d n m⟩, ⟨w, .ASRV d n m⟩,
     ⟨w, .RORV d n m⟩, ⟨w, .RBIT d n⟩, ⟨w, .REV16 d n⟩, ⟨w, .REV d n⟩, ⟨w, .CLZ d n⟩,
     ⟨w, .CLS d n⟩, ⟨w, .MADD d n m d⟩, ⟨w, .MSUB d n m n⟩]) ++
  (r3.flatMap fun (d, n, m) =>
    let (dx, nx, mx, nw, mw) := (zr .W64 d, zr .W64 n, zr .W64 m, zr .W32 n, zr .W32 m)
    [⟨.W64, .REV32 dx nx⟩, ⟨.W64, .SMULH dx nx mx⟩, ⟨.W64, .UMULH dx nx mx⟩,
     ⟨.W64, .SMADDL dx nw mw dx⟩, ⟨.W64, .UMADDL dx nw mw nx⟩, ⟨.W64, .SMSUBL dx nw mw mx⟩,
     ⟨.W64, .UMSUBL dx nw mw dx⟩])

def genCond : List Instr :=
  ws.flatMap fun w => conds.flatMap fun c => r3.flatMap fun (d, n, m) =>
    let (d, n, m) := (zr w d, zr w n, zr w m)
    [⟨w, .CSEL d n m c⟩, ⟨w, .CSINC d n m c⟩, ⟨w, .CSINV d n m c⟩, ⟨w, .CSNEG d n m c⟩] ++
    ([(0, 0), (31, 15), (32, 0), (0, 16), (17, 9)].flatMap fun (i, f) =>
      [⟨w, .CCMP_imm n i f c⟩, ⟨w, .CCMN_imm n i f c⟩, ⟨w, .CCMP_reg n m f c⟩,
       ⟨w, .CCMN_reg n m f c⟩])

def genPcRel : List Instr :=
  rs.flatMap fun d =>
    let d := zr .W64 d
    ([lit 0, lit 1, lit (-1), lit 4096, lit 1048575, lit (-1048576), lit 1048576, lbl, symk 12,
      .sub lbl (lit 12)].map fun t => (⟨.W64, .ADR d t⟩ : Instr)) ++
    ([lit 0, lit 4096, lit (-4096), lit (2 ^ 32 - 4096), lit (-(2 ^ 32)), lit 4095, lit (2 ^ 32),
      lbl, .pg_hi21 lbl, .pg_hi21 (symk 16), symk 4096, .pg_hi21 (.sym .got "s"),
      .pg_hi21 (.add (.sym .got "s") (lit 8)), .lo12 (.sym .got "s"), .pg_hi21 (.sym .gottprel "s"),
      .pg_hi21 (.sym .tlsdesc "s"), .pg_hi21 (.sym .tprel "s"),
      .pg_hi21 (.add (.sym .tlsdesc "s") (lit 8))].map fun t => ⟨.W64, .ADRP d t⟩)

def genBranch : List Instr :=
  ([lit 0, lit 4, lit (-4), lit (2 ^ 27 - 4), lit (-(2 ^ 27)), lit (2 ^ 27), lit 2, lbl,
    symk 8].flatMap fun t => [(⟨.W64, .B t⟩ : Instr), ⟨.W64, .BL t⟩]) ++
  (conds.flatMap fun c => [lit 0, lit 1048572, lit (-1048576), lit 1048576, lbl].map fun t =>
    ⟨.W64, .B_cond c t⟩) ++
  (ws.flatMap fun w => rs.flatMap fun r =>
    [lit 8, lit 1048572, lit (-1048576), lit 6, lbl, symk 4].flatMap fun t =>
      [⟨w, .CBZ (zr w r) t⟩, ⟨w, .CBNZ (zr w r) t⟩]) ++
  (ws.flatMap fun w => rs.flatMap fun r => [0, 1, 5, 31, 32, 40, 63, 64].flatMap fun b =>
    [lit 8, lit 32764, lit (-32768), lit 32768, lbl].flatMap fun t =>
      [⟨w, .TBZ (zr w r) b t⟩, ⟨w, .TBNZ (zr w r) b t⟩])

def genSystem : List Instr :=
  (rs.flatMap fun r =>
    let r := zr .W64 r
    [⟨.W64, .BR r⟩, ⟨.W64, .BLR r⟩, ⟨.W64, .BLR_tlsdesc "s" r⟩, ⟨.W64, .RET r⟩,
      ⟨.W64, .MRS r .TPIDR_EL0⟩]) ++
  [⟨.W64, .RETA .A⟩, ⟨.W64, .RETA .B⟩, ⟨.W64, .NOP⟩, ⟨.W32, .NOP⟩, ⟨.W64, .BTI .C⟩,
   ⟨.W64, .BTI .J⟩, ⟨.W64, .BTI .JC⟩, ⟨.W64, .PACISP .A⟩, ⟨.W64, .PACISP .B⟩,
   ⟨.W64, .AUTISP .A⟩, ⟨.W64, .AUTISP .B⟩] ++
  ([0, 1, 1000, 65535, 65536].flatMap fun i => [⟨.W64, .BRK i⟩, ⟨.W64, .UDF i⟩])

/-- The single loads and stores (and `prfm`), each with its access size, transferring register
number `rt`. -/
def singles (rt : Nat) : List (Nat × (AddrExpr → Instr)) :=
  let x := zr .W64 rt
  let w := zr .W32 rt
  [(3, fun a => ⟨.W64, .STR x a⟩), (3, fun a => ⟨.W64, .LDR x (.addr a)⟩),
   (2, fun a => ⟨.W32, .STR w a⟩), (2, fun a => ⟨.W32, .LDR w (.addr a)⟩),
   (2, fun a => ⟨.W64, .LDRSW x (.addr a)⟩),
   (1, fun a => ⟨.W32, .STRH w a⟩), (1, fun a => ⟨.W32, .LDRH w a⟩),
   (1, fun a => ⟨.W64, .LDRSH x a⟩), (1, fun a => ⟨.W32, .LDRSH w a⟩),
   (0, fun a => ⟨.W32, .STRB w a⟩), (0, fun a => ⟨.W32, .LDRB w a⟩),
   (0, fun a => ⟨.W64, .LDRSB x a⟩), (0, fun a => ⟨.W32, .LDRSB w a⟩)]

def prfops : List PrefetchOp :=
  [.pldl1keep, .pldl1strm, .pldl2keep, .pldl2strm, .pldl3keep, .pldl3strm,
   .plil1keep, .plil1strm, .plil2keep, .plil2strm, .plil3keep, .plil3strm,
   .pstl1keep, .pstl1strm, .pstl2keep, .pstl2strm, .pstl3keep, .pstl3strm]

/-- The addresses of a single access of `2 ^ size` bytes from base `rn`. -/
def addrs (size rn : Nat) : List AddrExpr :=
  let b := sp .W64 rn
  let z : Int := 2 ^ size
  ([lit 0, lit z, lit (4095 * z), lit (4096 * z), lit 1, lit (-z), .sub (lit (3 * z)) (lit z),
    .lo12 lbl, .lo12 (symk 16), .lo12 (.sym .got "s"), .lo12 (.sym .gottprel "s"),
    .lo12 (.sym .tlsdesc "s"), .lo12 (.sym .tprel "s")].map fun e => ⟨b, .imm ⟨e, none⟩⟩) ++
  ([lit 0, lit 8, lit (-256), lit 255, lit 256, lit (-257)].flatMap fun e =>
    [⟨b, .imm ⟨e, some .Pre⟩⟩, ⟨b, .imm ⟨e, some .Post⟩⟩]) ++
  ([MemExtendType.UXTW, .UXTX, .SXTW, .SXTX].flatMap fun t =>
    [MemExtendAmount.E0, .E1, .E2, .E3].flatMap fun a => ws.flatMap fun rw =>
      [rs.head!, 17, 31].map fun m => ⟨b, .reg ⟨⟨rw, zr rw m⟩, ⟨t, a⟩⟩⟩)

def genSingle : List Instr :=
  [(0, 1), (1, 1), (31, 31), (30, 0), (17, 31)].flatMap fun (rt, rn) =>
    ((singles rt).flatMap fun (size, f) => (addrs size rn).map f) ++
    (prfops.flatMap fun p => (addrs 3 rn).map fun a => ⟨.W64, .PRFM p a⟩)

def unscaleds (rt : Nat) : List (UnscaledAddrExpr → Instr) :=
  let x := zr .W64 rt
  let w := zr .W32 rt
  [fun a => ⟨.W64, .STUR x a⟩, fun a => ⟨.W64, .LDUR x a⟩, fun a => ⟨.W32, .STUR w a⟩,
   fun a => ⟨.W32, .LDUR w a⟩, fun a => ⟨.W64, .LDURSW x a⟩, fun a => ⟨.W32, .STURH w a⟩,
   fun a => ⟨.W32, .LDURH w a⟩, fun a => ⟨.W64, .LDURSH x a⟩, fun a => ⟨.W32, .LDURSH w a⟩,
   fun a => ⟨.W32, .STURB w a⟩, fun a => ⟨.W32, .LDURB w a⟩, fun a => ⟨.W64, .LDURSB x a⟩,
   fun a => ⟨.W32, .LDURSB w a⟩]

def genUnscaled : List Instr :=
  [(0, 1), (31, 31), (30, 30)].flatMap fun (rt, rn) => (unscaleds rt).flatMap fun f =>
    [lit 0, lit (-1), lit (-256), lit 255, lit 256, lit (-257), .add (lit 1) (lit 2)].map fun e =>
      f ⟨sp .W64 rn, e⟩

def genPair : List Instr :=
  [(0, 1, 31), (0, 0, 1), (1, 2, 1), (31, 31, 31), (30, 29, 2), (2, 1, 1)].flatMap fun (t1, t2, n) =>
    [none, some Index.Pre, some .Post].flatMap fun ix =>
      [(2, 0), (2, 1), (3, 0), (3, 1), (2, 2)].flatMap fun (scale, kind) =>
        let z : Int := 2 ^ scale
        [lit 0, lit z, lit (63 * z), lit (-64 * z), lit (64 * z), lit 2, .add (lit z) (lit z)].filterMap
          fun e =>
            let a : AddrExpr := ⟨sp .W64 n, .imm ⟨e, ix⟩⟩
            match scale, kind with
            | 2, 0 => some ⟨.W32, .STP (zr .W32 t1) (zr .W32 t2) a⟩
            | 2, 1 => some ⟨.W32, .LDP (zr .W32 t1) (zr .W32 t2) a⟩
            | 3, 0 => some ⟨.W64, .STP (zr .W64 t1) (zr .W64 t2) a⟩
            | 3, 1 => some ⟨.W64, .LDP (zr .W64 t1) (zr .W64 t2) a⟩
            | 2, 2 => some ⟨.W64, .LDPSW (zr .W64 t1) (zr .W64 t2) a⟩
            | _, _ => none

/-- The base registers of milestone 20's forms: `x0`, `x17`, `x30` and `sp`. -/
def bases : List BaseAddrExpr := [0, 17, 30, 31].map fun n => ⟨sp .W64 n⟩

def orders : List AtomicOrder := [.plain, .acquire, .release, .acquireRelease]

/-- The single ordered and exclusive accesses of register `t` at `a`, at every size. -/
def singleAtomics (t : Nat) (a : BaseAddrExpr) : List Instr :=
  (ws.flatMap fun w =>
    [⟨w, .LDAR (zr w t) a⟩, ⟨w, .STLR (zr w t) a⟩, ⟨w, .LDAPR (zr w t) a⟩, ⟨w, .LDXR (zr w t) a⟩,
     ⟨w, .LDAXR (zr w t) a⟩]) ++
  ([.LDARB, .LDARH, .STLRB, .STLRH, .LDAPRB, .LDAPRH, .LDXRB, .LDXRH, .LDAXRB, .LDAXRH] :
    List (RegOrZr .W32 → BaseAddrExpr → Operation .W32)).map fun c => ⟨.W32, c (zr .W32 t) a⟩

/-- The store-exclusives of status `st` and registers `t`, `t2` at `a`, and the load pairs. -/
def storeExclusives (st t t2 : Nat) (a : BaseAddrExpr) : List Instr :=
  (ws.flatMap fun w =>
    [⟨w, .STXR (zr .W32 st) (zr w t) a⟩, ⟨w, .STLXR (zr .W32 st) (zr w t) a⟩,
     ⟨w, .STXP (zr .W32 st) (zr w t) (zr w t2) a⟩, ⟨w, .STLXP (zr .W32 st) (zr w t) (zr w t2) a⟩,
     ⟨w, .LDXP (zr w t) (zr w t2) a⟩, ⟨w, .LDAXP (zr w t) (zr w t2) a⟩]) ++
  ([.STXRB, .STXRH, .STLXRB, .STLXRH] :
    List (RegOrZr .W32 → RegOrZr .W32 → BaseAddrExpr → Operation .W32)).map fun c =>
      ⟨.W32, c (zr .W32 st) (zr .W32 t) a⟩

/-- The FEAT_LSE forms of ordering `o`, registers `s` and `t`, at `a`, but `casp`. -/
def lseForms (o : AtomicOrder) (s t : Nat) (a : BaseAddrExpr) : List Instr :=
  (([.ADD, .CLR, .EOR, .SET, .SWP] : List AtomicOp).flatMap fun op =>
    (ws.map fun w => (⟨w, .ATOMIC op o (zr w s) (zr w t) a⟩ : Instr)) ++
    [⟨.W32, .ATOMICB op o (zr .W32 s) (zr .W32 t) a⟩,
     ⟨.W32, .ATOMICH op o (zr .W32 s) (zr .W32 t) a⟩]) ++
  (ws.map fun w => (⟨w, .CAS o (zr w s) (zr w t) a⟩ : Instr)) ++
  [⟨.W32, .CASB o (zr .W32 s) (zr .W32 t) a⟩, ⟨.W32, .CASH o (zr .W32 s) (zr .W32 t) a⟩]

/-- Milestone 20's forms (step 20.5): every barrier option and `clrex`; the single accesses at
every size, register and base; the store-exclusives and pairs over register triples that hit
each refusal (the status register a stored register, the zero registers included, or the base,
which is allowed only for `sp`; a pair load into one register); every atomic operation and
ordering; and `casp` over even pairs, odd ones and pairs that are not consecutive. -/
def genAtomic : List Instr :=
  ([.OSHLD, .OSHST, .OSH, .NSHLD, .NSHST, .NSH, .ISHLD, .ISHST, .ISH, .LD, .ST, .SY] :
    List BarrierOp).map (fun o => ⟨.W64, .DMB o⟩) ++ [⟨.W64, .CLREX⟩] ++
  (rs.flatMap fun t => bases.flatMap fun a => singleAtomics t a) ++
  ((r3 ++ [(0, 0, 1), (17, 1, 17), (2, 2, 2)]).flatMap fun (st, t, t2) =>
    bases.flatMap fun a => storeExclusives st t t2 a) ++
  (orders.flatMap fun o => r3.flatMap fun (s, t, _) => bases.flatMap fun a => lseForms o s t a) ++
  (orders.flatMap fun o => bases.flatMap fun a => ws.flatMap fun w =>
    [(0, 1, 2, 3), (30, 31, 0, 1), (28, 29, 30, 31), (1, 2, 4, 5), (0, 1, 3, 4), (0, 2, 4, 5),
      (0, 1, 4, 6), (30, 0, 2, 3)].map fun (c1, c2, n1, n2) =>
      (⟨w, .CASP o (zr w c1) (zr w c2) (zr w n1) (zr w n2) a⟩ : Instr))

/-- Every class's instances, by name. -/
def classes : List (String × List Instr) :=
  [("add/sub immediate", genAddSubImm), ("add/sub extended", genAddSubExt),
   ("add/sub shifted", genAddSubShift), ("logical shifted", genLogicalShift),
   ("with carry", genCarry), ("logical immediate", genLogicalImm), ("move wide", genMoveWide),
   ("bitfield", genBitfield), ("extract", genExtract), ("1, 2 and 3 source", genDp),
   ("conditional", genCond), ("pc-relative", genPcRel), ("branches", genBranch),
   ("system", genSystem), ("single load/store", genSingle), ("unscaled", genUnscaled),
   ("pair", genPair), ("atomic", genAtomic)]

/-- The round trip's counts per class: `(name, round-tripped, refused, unresolved)`, and every
failure. -/
def classStats : List (String × Nat × Nat × Nat) × List String :=
  classes.foldr (init := ([], [])) fun (n, is) (acc, bad) =>
    let s := stats is
    ((n, s.ok, s.refused, s.unresolved) :: acc, s.bad.map (n ++ ": " ++ ·) ++ bad)

/-- info: [] -/
#guard_msgs in
#eval classStats.2.take 10

/--
info: [("add/sub immediate", 376, 712, 0), ("add/sub extended", 1280, 1280, 0), ("add/sub shifted", 384, 512, 0),
  ("logical shifted", 1024, 768, 0), ("with carry", 32, 0, 0), ("logical immediate", 360, 216, 0),
  ("move wide", 450, 270, 0), ("bitfield", 3504, 351, 0), ("extract", 40, 16, 0), ("1, 2 and 3 source", 132, 0, 0),
  ("conditional", 2304, 768, 0), ("pc-relative", 105, 35, 0), ("branches", 618, 400, 0), ("system", 44, 2, 0),
  ("single load/store", 4861, 13894, 0), ("unscaled", 195, 78, 0), ("pair", 260, 370, 0), ("atomic", 2269, 384, 0)]
-/
#guard_msgs in
#eval classStats.1

/-! ## The decoder's image is the encoder's

Every word `decode` accepts encodes back to itself, with no fixup, and decodes to a normal
form. -/

/-- Whether the word `x` is outside the decoder's set, or decodes to a normal instruction the
encoder gives back as `x`. -/
def exact (x : Nat) : Bool :=
  match decodeNat x with
  | none => true
  | some i =>
    normalise S0 0 i == i &&
    match encode i with
    | .ok f => f.fixups.isEmpty && f.bytes.length == 4 && readLe f.bytes == x
    | .error _ => false

/-- A 64-bit linear congruential generator (Knuth's MMIX constants). -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- `n` pseudo-random 32-bit words from `seed`. -/
def randomWords (n seed : Nat) : List Nat :=
  (List.range n).foldl (init := ([], seed)) (fun (ws, s) _ => let s := lcg s; (s >>> 32 :: ws, s)) |>.1

/-- The dispatch's class selectors `(mask, value)` (`AArch64Asm.Decode.decodeNat`). -/
def selectors : List (Nat × Nat) :=
  [(0x1F000000, 0x10000000), (0x1F800000, 0x11000000), (0x1F800000, 0x12000000),
   (0x1F800000, 0x12800000), (0x1F800000, 0x13000000), (0x1F800000, 0x13800000),
   (0x7C000000, 0x14000000), (0xFF000010, 0x54000000), (0x7E000000, 0x34000000),
   (0x7E000000, 0x36000000), (0xFC000000, 0xD4000000), (0x1F000000, 0x0A000000),
   (0x1F200000, 0x0B000000), (0x1F200000, 0x0B200000), (0x1FE00000, 0x1A000000),
   (0x1FE00000, 0x1A400000), (0x1FE00000, 0x1A800000), (0x5FE00000, 0x1AC00000),
   (0x5FE00000, 0x5AC00000), (0x1F000000, 0x1B000000), (0x3F000000, 0x39000000),
   (0x3F000000, 0x38000000), (0x3E000000, 0x28000000), (0x3F000000, 0x08000000),
   (0xFFFF0000, 0)]

/-- Random words in each class's space: `(words decoded, words not exact)`. -/
def classSweep (n : Nat) : Nat × List Nat :=
  selectors.foldl (init := (0, [])) fun (dec, bad) (m, v) =>
    (randomWords n (m + v)).foldl (init := (dec, bad)) fun (dec, bad) r =>
      let x := r &&& (0xFFFFFFFF ^^^ m) ||| v
      ((decodeNat x).elim dec (fun _ => dec + 1), if exact x then bad else x :: bad)

#guard (classSweep 400).2 == []
#guard (classSweep 400).1 == 4753

/-- Uniformly random words: `(words decoded, words not exact)`. -/
def uniformSweep (n : Nat) : Nat × List Nat :=
  (randomWords n 2026).foldl (init := (0, [])) fun (dec, bad) x =>
    ((decodeNat x).elim dec (fun _ => dec + 1), if exact x then bad else x :: bad)

#guard (uniformSweep 20000).2 == []
#guard (uniformSweep 20000).1 == 4028

/-- Every `N:immr:imms` of `and` at width `sf`: `(words decoded, distinct values, all exact)`. -/
def bitmaskSweep (sf : Nat) : Nat × Nat × Bool :=
  let words := (List.range 8192).map fun f => sf <<< 31 ||| 0x12000000 ||| f <<< 10 ||| 0x20
  let decoded := words.filterMap decodeNat
  (decoded.length, (decoded.map fun i => match i.operation with
      | .AND_i _ _ (.int64 v) => v.toBitVec.toNat
      | _ => 0).eraseDups.length,
    words.all exact)

#guard bitmaskSweep 1 == (5334, 5334, true)
#guard bitmaskSweep 0 == (1302, 1302, true)

/-! ## Words outside the encoder's set -/

def outside : List Nat := [
  -- Other instruction sets and classes: SIMD and floating point, SVE, pointer-authenticated
  -- loads, literal loads (refused by the encoder, decision D6).
  0x4e208400, 0x1e202800, 0x04a00000, 0xf8200400, 0x58000000, 0x18000000, 0x98000000,
  0xffffffff,
  -- The exclusive class: `ldxr` with `Rs` or `Rt2` not `11111`, `stxr w0, w0, [x1]`,
  -- `stxr w1, x0, [x1]`, `stxp w1, w0, w1, [x2]`, `ldxp x0, x0, [x1]`, `ldlar`, `stllr`,
  -- `ldar` with `Rs` not `11111`, `cas` with `Rt2` not `11111`, `casp` with an odd register.
  0xc85e7c00, 0xc85f7800, 0x88007c20, 0xc8017c20, 0x88210440, 0xc87f0020, 0xc8df7c00,
  0xc89f7c00, 0xc8defc00, 0xc8a07800, 0x48217c82, 0x48207c83,
  -- Atomic memory operations Kraken has no constructor for: `ldsmax`, `ldumin`, `swp` with
  -- `opc ≠ 0`, `ldapr` with `Rs ≠ 11111` or without `A`, `ld64b`.
  0xf8204000, 0xf8207000, 0xf8209000, 0xf8bec000, 0xf83fc000, 0xf83fd000,
  -- Add/subtract (immediate, with tags); move wide `opc = 1`, and `hw ≥ 2` at 32 bits.
  0x91800000, 0x32800000, 0x52c00000,
  -- Logical immediates: `N = 1` at 32 bits, an element of all ones, `immr` above the element
  -- size (a second encoding of `0x5555555555555555`).
  0x12400000, 0x9240fc20, 0x9202f020, 0x1200fc20,
  -- Bitfield: `N ≠ sf`, `immr` or `imms` past 31 at 32 bits, `opc = 3`.
  0x93000000, 0x13400000, 0x13200000, 0x13008000, 0x73000000,
  -- Extract: `o0 = 1`, `op21 ≠ 0`, `imms` past 31 at 32 bits, `N ≠ sf`.
  0x13a00000, 0x33800000, 0x13808000, 0x93800000,
  -- Shifted registers: `ror` in arithmetic, amounts past 31 at 32 bits.
  0x8bc20020, 0x0b028020, 0x0a028020,
  -- Extended registers: `imm3` 5 to 7, `opt ≠ 0`.
  0x8b223420, 0x8b223c20, 0x8b620020,
  -- With carry: bits 15:10 set (`rmif`, `setf`).
  0x9a020420, 0xba000400,
  -- Conditional compare: `S = 0`, bit 10, bit 4.
  0xda410004, 0xfa410404, 0xfa410014,
  -- Conditional select: bit 11, `S = 1`.
  0x9a820820, 0xba820020,
  -- 2 source: `opcode` 0, 4, 12, CRC32; `S = 1`.
  0x9ac20020, 0x9ac21020, 0x9ac23020, 0x1ac24020, 0xbac20c20,
  -- 1 source: `rev` with opcode 3 at 32 bits, opcode 6, the PAC instructions (bits 20:16).
  0x5ac00c20, 0xdac01820, 0xdac10020,
  -- 3 source: `smulh` with `Ra ≠ 31` or `o0 = 1`, `smaddl` at 32 bits, `op31 = 3`,
  -- `op54 ≠ 0`.
  0x9b427820, 0x9b42fc20, 0x1b220c20, 0x9b600000, 0xbb020c20,
  -- Load/store register offset: the byte access with `S = 0` (`ldrb w0, [x1, x2]` as GNU `as`
  -- encodes it without `lsl #0`), `option` `uxtb` and `sxth`.
  0x38626820, 0x38624820, 0xf8621820, 0xf862a820,
  -- `prfum`, `prfm` with writeback, unnamed prefetch operations, the unprivileged forms,
  -- `size = 3` with `opc = 3`.
  0xf8800000, 0xf8800c00, 0xf8800400, 0xf9800006, 0xf980001f, 0xf8400800, 0xf9c00000,
  -- Writeback to a transferred register: `ldr x0, [x0, #8]!`, `str w1, [x1], #4`,
  -- `ldrb w2, [x2, #1]!`.
  0xf8408c00, 0xb8004421, 0x38401c42,
  -- Pairs: `ldp x0, x0`, `ldpsw x0, x0`, writeback overlap (`stp x1, x2, [x1, #16]!`,
  -- `ldp x0, x1, [x1], #16`), no-allocate (`ldnp`, `stnp`), `stgp`, `opc = 3`, `stp` with
  -- `opc = 1`.
  0xa9400020, 0x69400020, 0xa9810821, 0xa8c10420, 0xa8400000, 0xa8000000, 0x69000000,
  0xe9400000, 0x68800000,
  -- Branches: `bc.cond` (bit 4).
  0x54000010,
  -- Branch register: `braa` and nonzero `op4`, `eret`, `drps`.
  0xd71f0800, 0xd61f0001, 0xd69f03e0, 0xd6bf03e0,
  -- Hints and system: `yield`, `wfe`, `bti` with no targets, `hint #1`, `xpaclri`,
  -- `mrs x0, tpidrro_el0`, `msr tpidr_el0, x0`, `isb`, `dsb ish`, `dmb #0`, `dmb #4`,
  -- `clrex #5`.
  0xd503203f, 0xd503205f, 0xd503241f, 0xd503207f, 0xd50320ff, 0xd53bd060, 0xd51bd040,
  0xd5033fdf, 0xd5033b9f, 0xd50330bf, 0xd50334bf, 0xd503355f,
  -- Exception generation: `svc`, `hvc`, `hlt`, `brk` with low bits.
  0xd4000001, 0xd4000002, 0xd4400000, 0xd4200001,
  -- Reserved, above `udf`.
  0x00010000, 0x00200000]

#guard outside.length == 114
#guard outside.all fun x => decodeNat x == none

/-- The table-driven checks again, for `lake test` (`tests/Tests.lean`), with larger sweeps. -/
def failures : List String :=
  knownFailures ++ classStats.2 ++
    ((classSweep 4000).2.map fun x => s!"class sweep: word {x} is not exact") ++
    ((uniformSweep 200000).2.map fun x => s!"uniform sweep: word {x} is not exact") ++
    (if bitmaskSweep 1 == (5334, 5334, true) && bitmaskSweep 0 == (1302, 1302, true) then []
     else ["logical immediates"]) ++
    ((outside.filter fun x => decodeNat x != none).map fun x => s!"word {x} decodes")

/-! ## The inverse's toolkit (step 19.17)

The full inverse statement on representative forms (not every field kind), proved with
`word_fields`, the `decodeNat_*` dispatch and the resolution lemmas, so that a change that breaks
the technique shows here, before the class proofs; the `b`, `udf` and `nop` ones are now the
class proof's (`AArch64Asm.Decode.Inverse.Branch.inverse`). Private theorems, not `example`s,
so that the dependency audit (`lake exe audit A64DecodeTests`) checks their proofs. -/

section Inverse

open VerifiedAsm

/-- `clz`: registers and fixed fields, at either width. -/
private theorem inv_clz {w : RegWidth} {d s : RegOrZr w} {f : Fragment RelocKind}
    {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .CLZ d s⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .CLZ d s⟩) := by
  rw [normalise_of_ok h hr]
  replace h : Except.ok (AArch64Asm.Encode.dp1 w 4 (zrNum d) (zrNum s)) = .ok f := h
  cases h
  rw [AArch64Asm.Encode.dp1, resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s
  rw [decodeBytes_le (by word_lt), decodeNat_dp1 (by word_fields) (by word_fields)]
  simp only [AArch64Asm.Decode.dp1, normaliseCore, normaliseBranch, normaliseMem, normaliseData]
  word_fields
  simp [byWidth_sf, zr_zrNum, guard]

/-- `b`: a literal displacement (the encoder's `require`s), and a symbol (`JUMP26`, a signed
field scaled by 4), by the class proof. -/
private theorem inv_b {t : ConstExpr} {f : Fragment RelocKind} {S : SymMap}
    {pc : Int} {bs : List UInt8} (h : encode ⟨.W64, .B t⟩ = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W64, .B t⟩) :=
  AArch64Asm.Decode.Inverse.Branch.inverse (.B _) h hr

/-- `adr`: a literal displacement (split by the encoder into `x / 4` and `x % 4`), and a symbol
(`ADR_PREL_LO21`). -/
private theorem inv_adr {d : RegOrZr .W64} {t : ConstExpr} {f : Fragment RelocKind}
    {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨.W64, .ADR d t⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W64, .ADR d t⟩) := by
  rw [normalise_of_ok h hr]
  replace h : adr (zrNum d) t = .ok f := h
  have hd := zrNum_lt d
  simp only [adr, bind_eq_ok] at h
  obtain ⟨r, hrt, h⟩ := h
  rcases r with v | ⟨l, a⟩
  · simp only [↓require_bind_ok, decide_eq_true_eq, pure_eq_ok] at h
    obtain ⟨⟨h1, h2⟩, rfl⟩ := h
    rw [resolveWith_word] at hr; cases hr
    rw [decodeBytes_le (by word_lt), decodeNat_pcRel (by word_fields)]
    simp only [AArch64Asm.Decode.pcRel, normaliseCore, normaliseBranch, target_of_lit hrt]
    word_fields
    rw [adr_lit h1 h2, zr_zrNum]
  · simp only [pure_eq_ok] at h
    subst h
    obtain ⟨x, hx, -, -, hap⟩ := resolveWith_wordFix hr
    obtain ⟨rfl, h1, h2⟩ := apply_adr (by word_lt) (by word_fields) (by word_fields) hap
    rw [decodeBytes_le (by word_lt), decodeNat_pcRel (by word_fields)]
    simp only [AArch64Asm.Decode.pcRel, normaliseCore, normaliseBranch, target_of_sym hrt hx]
    word_fields
    rw [adr_hilo h1 h2, zr_zrNum]

/-- `adrp` of a modifier's page (`:got:s`, `:gottprel:s`, `:tlsdesc:s`: `ADR_GOT_PAGE`,
`TLSIE_ADR_GOTTPREL_PAGE21`, `TLSDESC_ADR_PAGE21`), each against its own table of `S`:
`immhi:immlo` of the page number. -/
private theorem inv_adrp_mod {d : RegOrZr .W64} {m : SymModifier} {s : Kraken.Label}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨.W64, .ADRP d (.pg_hi21 (.sym m s))⟩ = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W64, .ADRP d (.pg_hi21 (.sym m s))⟩) := by
  rw [normalise_of_ok h hr]
  replace h : adrp (zrNum d) (.pg_hi21 (.sym m s)) = .ok f := h
  have hd := zrNum_lt d
  simp only [adrp] at h
  cases hm : RelocKind.modPage m with
  | none => simp [hm, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | some k =>
  simp only [hm, pure_eq_ok] at h
  subst h
  obtain ⟨x, hx, -, -, hap⟩ := resolveWith_wordFix hr
  simp only [Int.add_zero] at hap
  obtain ⟨rfl, hpm, h1, h2⟩ :=
    apply_page (modPage_page hm) (by word_lt) (by word_fields) (by word_fields) hap
  rw [decodeBytes_le (by word_lt), decodeNat_pcRel (by word_fields)]
  simp only [AArch64Asm.Decode.pcRel, normaliseCore, normaliseBranch, adrpTarget_mod hm hx]
  word_fields
  rw [page_hilo hpm h1 h2, zr_zrNum]

/-- `ldr` of an X register with `:lo12:` (`LDST64_ABS_LO12_NC`): a field scaled by the access
size, whose value does not depend on the place; and under a modifier (`:got_lo12:`,
`:gottprel_lo12:`, `:tlsdesc_lo12:`: `LD64_GOT_LO12_NC`, `TLSIE_LD64_GOTTPREL_LO12_NC`,
`TLSDESC_LD64_LO12`), against the modifier's table. -/
private theorem inv_ldr_lo12 {d : RegOrZr .W64} {b : RegOrSp .W64} {e : ConstExpr}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨.W64, .LDR d (.addr ⟨b, .imm ⟨.lo12 e, none⟩⟩)⟩ = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W64, .LDR d (.addr ⟨b, .imm ⟨.lo12 e, none⟩⟩)⟩) := by
  rw [normalise_of_ok h hr]
  have hd := zrNum_lt d; have hb := spNum_lt b
  replace h : single (sgl "ldr" 3 1 d) ⟨b, .imm ⟨.lo12 e, none⟩⟩ = .ok f := h
  by_cases hg : ∃ m l, e = .sym m l
  · obtain ⟨m, l, rfl⟩ := hg
    simp only [single, sgl] at h
    cases hmk : RelocKind.modLd64 m with
    | none => simp [hmk, throw, throwThe, MonadExceptOf.throw] at h
    | some k =>
    simp only [hmk, ↓require_bind_ok, pure_eq_ok] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨x, hx, -, -, hap⟩ := resolveWith_wordFix hr
    simp only [Int.add_zero] at hap
    have hpc : k.pcrel = false := by
      cases m <;> simp only [RelocKind.modLd64, Option.some.injEq, reduceCtorEq] at hmk <;>
        subst hmk <;> rfl
    obtain ⟨rfl, hm⟩ := apply_modLd64 hmk
      (by simp only [Single.base]; word_lt) (by simp only [Single.base]; word_fields) hap
    rw [decodeBytes_le (by simp only [Single.base]; word_lt),
      decodeNat_singleUnsigned (by simp only [Single.base]; word_fields)]
    simp only [AArch64Asm.Decode.singleUnsigned, Single.base, normaliseCore, normaliseBranch,
      normaliseMem, normaliseData, regSize, normAddrOrLit, normAddr, lo12Field_mod hmk hx]
    word_fields
    simp only [singleOp, zr_zrNum, sp_spNum]
    rw [lo12_mul hm, value_of_not_pcrel hpc _ pc 0]
  · -- `simp`'s discharger reads `hn` to take the encoder's second `:lo12:` arm.
    have hn : ∀ m l, e ≠ .sym m l := fun m l he => hg ⟨m, l, he⟩
    simp only [single, sgl, bind_eq_ok, pure_eq_ok] at h
    obtain ⟨⟨l, k⟩, hs, rfl⟩ := h
    obtain ⟨x, hx, -, -, hap⟩ := resolveWith_wordFix hr
    obtain ⟨rfl, hm⟩ := apply_ldstLo12 (size := 3) (by decide)
      (by simp only [Single.base]; word_lt) (by simp only [Single.base]; word_fields) hap
    rw [decodeBytes_le (by simp only [Single.base]; word_lt),
      decodeNat_singleUnsigned (by simp only [Single.base]; word_fields)]
    simp only [AArch64Asm.Decode.singleUnsigned, Single.base, normaliseCore, normaliseBranch,
      normaliseMem, normaliseData, regSize, normAddrOrLit, normAddr,
      lo12Field_sym (k := RelocKind.ldstLo12 3) hs hx]
    word_fields
    simp only [singleOp, zr_zrNum, sp_spNum]
    rw [lo12_mul hm, value_of_not_pcrel (ldstLo12_pcrel 3) _ pc 0]

/-- `ldr` at a symbolic width with a literal offset: the encoder's `require` on the offset,
`regSize_lt` for its `size` field, and `toNat_div_mul` for the scaled unsigned offset. -/
private theorem inv_ldr_imm {w : RegWidth} {d : RegOrZr w} {b : RegOrSp .W64} {k : Int64}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .LDR d (.addr ⟨b, .imm ⟨.int64 k, none⟩⟩)⟩ = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .LDR d (.addr ⟨b, .imm ⟨.int64 k, none⟩⟩)⟩) := by
  rw [normalise_of_ok h hr]
  have hd := zrNum_lt d; have hb := spNum_lt b; have hs := regSize_lt w
  replace h : single (sgl "ldr" (regSize w) 1 d) ⟨b, .imm ⟨.int64 k, none⟩⟩ = .ok f := h
  unfold sgl at h
  simp only [single, ↓require_bind_ok, bind_eq_ok, decide_eq_true_eq, pure_eq_ok] at h
  obtain ⟨v, hv, ⟨h0, hm, hlt⟩, rfl⟩ := h
  rw [resolveWith_word] at hr; cases hr
  simp only [Int.natCast_pow, Int.reduceNatCast'] at hm hlt ⊢
  have hq : (v / 2 ^ regSize w).toNat < 4096 := by omega
  rw [decodeBytes_le (by simp only [Single.base]; word_lt),
    decodeNat_singleUnsigned (by simp only [Single.base]; word_fields)]
  simp only [AArch64Asm.Decode.singleUnsigned, Single.base, normaliseCore, normaliseBranch,
    normaliseMem, normAddrOrLit, normAddr, lo12Field_of_constOf hv]
  word_fields
  rw [toNat_div_mul h0 hm, sp_spNum]
  cases w <;> simp [singleOp, regSize, zr_zrNum, normaliseData]

/-- `ldrsb` at a symbolic width with `:lo12:`: `signedOpc_lt` for its `opc` field,
`LDST8_ABS_LO12_NC` through `apply_ldstLo12` and `ldstLo12_pcrel`, and every modifier refused
(only a 64-bit `ldr` takes one). -/
private theorem inv_ldrsb_lo12 {w : RegWidth} {d : RegOrZr w} {b : RegOrSp .W64} {e : ConstExpr}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .LDRSB d ⟨b, .imm ⟨.lo12 e, none⟩⟩⟩ = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .LDRSB d ⟨b, .imm ⟨.lo12 e, none⟩⟩⟩) := by
  rw [normalise_of_ok h hr]
  have hd := zrNum_lt d; have hb := spNum_lt b; have ho := signedOpc_lt w
  replace h : single (sgl "ldrsb" 0 (signedOpc w) d) ⟨b, .imm ⟨.lo12 e, none⟩⟩ = .ok f := h
  by_cases hg : ∃ m l, e = .sym m l
  · obtain ⟨m, l, rfl⟩ := hg
    cases m <;> simp [single, sgl, RelocKind.modLd64, require, Functor.map, Except.map, throw,
      throwThe, MonadExceptOf.throw] at h
  · have hn : ∀ m l, e ≠ .sym m l := fun m l he => hg ⟨m, l, he⟩
    simp only [single, sgl, bind_eq_ok, pure_eq_ok] at h
    obtain ⟨⟨l, k⟩, hs, rfl⟩ := h
    obtain ⟨x, hx, -, -, hap⟩ := resolveWith_wordFix hr
    obtain ⟨rfl, hm⟩ := apply_ldstLo12 (size := 0) (by decide)
      (by simp only [Single.base]; word_lt) (by simp only [Single.base]; word_fields) hap
    rw [decodeBytes_le (by simp only [Single.base]; word_lt),
      decodeNat_singleUnsigned (by simp only [Single.base]; word_fields)]
    simp only [AArch64Asm.Decode.singleUnsigned, Single.base, normaliseCore, normaliseBranch,
      normaliseMem, normAddr, lo12Field_sym (k := RelocKind.ldstLo12 0) hs hx]
    word_fields
    rw [lo12_mul hm, value_of_not_pcrel (ldstLo12_pcrel 0) _ pc 0, sp_spNum]
    cases w <;> simp [singleOp, signedOpc, zr_zrNum, normaliseData]

/-- `extr` at a symbolic width: the encoder's `inRange` bound on `lsb` against `widthBits w`,
read by `word_fields` and `word_lt` with `widthBits_le` in the context. -/
private theorem inv_extr {w : RegWidth} {d s1 s2 : RegOrZr w} {lsb : Nat}
    {f : Fragment RelocKind} {S : SymMap} {pc : Int} {bs : List UInt8}
    (h : encode ⟨w, .EXTR d s1 s2 lsb⟩ = .ok f) (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .EXTR d s1 s2 lsb⟩) := by
  rw [normalise_of_ok h hr]
  replace h : AArch64Asm.Encode.extract w (zrNum d) (zrNum s1) (zrNum s2) lsb = .ok f := h
  simp only [AArch64Asm.Encode.extract, ↓inRange_bind_ok, pure_eq_ok] at h
  obtain ⟨⟨-, hl⟩, rfl⟩ := h
  rw [resolveWith_word] at hr; cases hr
  have := sf_lt w; have := zrNum_lt d; have := zrNum_lt s1; have := zrNum_lt s2
  have := widthBits_le w
  rw [decodeBytes_le (by word_lt), decodeNat_extract (by word_fields)]
  simp only [AArch64Asm.Decode.extract, normaliseCore, normaliseBranch, normaliseMem,
    normaliseData]
  word_fields
  have hl : lsb < widthBits w := by omega
  simp [widthBits_width_sf, byWidth_sf, zr_zrNum, guard, hl]

/-- `udf`: a word that is a bare operand (the encoder's `inRange`, and `word_lt` with no shifted
field), by the class proof. -/
private theorem inv_udf {i : Nat} {f : Fragment RelocKind} {S : SymMap}
    {pc : Int} {bs : List UInt8} (h : encode ⟨.W64, .UDF i⟩ = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨.W64, .UDF i⟩) :=
  AArch64Asm.Decode.Inverse.Branch.inverse (.UDF _) h hr

/-- A fixed word (`nop`, at either width: the normal form is 64-bit), by the class proof. -/
private theorem inv_nop {w : RegWidth} {f : Fragment RelocKind} {S : SymMap}
    {pc : Int} {bs : List UInt8} (h : encode ⟨w, .NOP⟩ = .ok f)
    (hr : f.resolveWith S pc = .ok bs) :
    decodeBytes bs = some (normalise S pc ⟨w, .NOP⟩) :=
  AArch64Asm.Decode.Inverse.Branch.inverse (.NOP _) h hr

/-- The data-processing register class's inverse (step 19.19), instantiated on known words, so
that a vacuous statement shows: `smulh x0, x1, x2` (`Ra = 31`) and `add x0, sp, w1, uxtw #2`. -/
example : decodeBytes (Elf.le 4 0x9b427c20) = some (normalise S0 0 ⟨.W64, .SMULH .X0 .X1 .X2⟩) :=
  Inverse.DataReg.inverse (.SMULH _ _ _) rfl rfl

example : decodeBytes (Elf.le 4 0x8b214be0) =
    some (normalise S0 0 ⟨.W64, .ADD_e .X0 .SP (.ext ⟨⟨.W32, .W1⟩, ⟨.UXTW, .E2⟩⟩)⟩) :=
  Inverse.DataReg.inverse (.ADD_e _ _ _) rfl rfl

end Inverse

end A64DecodeTests
