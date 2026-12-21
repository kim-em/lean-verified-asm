/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.Roster
public import AArch64Asm.Check

/-!
# Atomics on AArch64: the independent shape table

The AArch64 mapping of the C11 atomics as data (milestone 20, step 20.20a): for every roster key
(`AArch64Asm.Atomic.Roster`), the **shape** of its code, a list of whole-instruction templates
over role variables, transcribed from PLAN.md's AArch64 mapping (*Verified building blocks*,
"Atomics"), `atomicsabi64`'s 128-bit baseline and FEAT_LSE rows, and the derivations recorded in
`m20-plan.md`. The table (`armShape`, `armShape16`) is written without `Code.lean`'s selection
(`acq`, `rel`, `lseOrder`, `LseOp.of?`, `InlineSpec.prog`); its order halves (`loadHalf`,
`storeHalf`) are its own. `render` prints a shape with Kraken's constructors, sharing with
`Code.lean` only the operand builders (`reg`, `zr`, `baseOf`, `at0`, `sh`).

* **Selection** (`shape_eq`, `shape16_eq`, both as `prog_eq` with `shapeOf`): every request
  whose orders C11 allows has the code of its key's shape, for all registers and labels. So
  every instruction, its operand preparation, the base each access uses (a compare-exchange's
  mismatch write-back goes through `E`) and every branch with its target is the table's. The
  proof is one `rfl` per operation, order, width and path.
* **Corollaries** stated from the table alone: `sc_load_ldar` (a seq_cst load is `ldar` on
  every path, `rcpc` included), `nand_loop`, `fence_domain`, `acq_rel_bits` (every atomic access
  to the object has the order's halves as its bits, a compare-exchange's from its success
  order, the accesses carrying each asked bit are present, a 16-byte load's have no release
  half, and the only plain pair access to the object is a `casp` loop's initial `ldp` guess;
  `halves_eq` ties the table's halves to `Code.lean`'s) and `lse_dst_real`.
* **Feature requirements** from the table, not from the path (`Line.features`,
  `Shape.features`, `Shape.firstFeatureByte`): every printed instruction encodes under its
  line's register conditions (`encode_renderLine`), which a valid request meets
  (`regsOk_of_valid`); so the checker accepts a valid block exactly when it allows the
  shape's features (`checks_iff`), always with the block's own path (`accepted_checks`), and
  the byte offset of the first instruction that needs a feature is the shape's
  (`firstFeatureByte_eq`).
* **Roles and clobbers** (`Shape.roles`, `Shape.writes`, `Shape.setsFlags`,
  `Shape.exclusive`): `roles_eq` and `clobbers_eq` give a block's role registers and
  clobbered registers as the shape's, as sets (the lists' order is `Code.lean`'s), and its
  flags and monitor clobbers exactly. The monitor is Kraken's sequential `MachineData.excl`: a
  block that leaves it out of its clobbers keeps the model's monitor, which on the hardware
  gives only the relation of the section Linux EL0 platform of docs/ASM-aarch64.md (#178), not a
  reservation that survives (an LSE `cas` or `casp` may clear the hardware monitor even when
  the compare fails). `Shape.backEdge` is whether a branch targets an earlier label; it is a
  fact about the control flow, apart from a contract's proof kind.
-/

@[expose] public section

open Kraken.AArch64
open VerifiedAsm
open VerifiedAsm.Atomic

namespace AArch64Asm.Atomic.Mapping

open Emit (ins)

/-! ## Templates -/

/-- The role variables: the object's base `A`, the expected slot's base `E`, the value `V`, the
desired value `D`, the result `Res`, and the scratch registers `Tmp`, `St` (a store-exclusive's
status), `Exp`, `Obs`, `New` and `Cpy`. At 16 bytes most of them are pairs. -/
inductive Role where
  | A | E | V | D | Res | Tmp | St | Exp | Obs | New | Cpy
  deriving DecidableEq, Repr

/-- The label variables: the retry label `R`, the failure label `F` and the exit `Z`. -/
inductive Lbl where
  | R | F | Z
  deriving DecidableEq, Repr

/-- A register operand: a role's register, or a pair role's low or high half. -/
inductive Reg where
  | x (v : Role)
  | lo (v : Role)
  | hi (v : Role)
  deriving DecidableEq, Repr

/-- The data-processing operations the shapes use, between registers. -/
inductive Alu where
  | add | sub | and | orr | eor | adds | adc | subs | sbc
  deriving DecidableEq, Repr

/-- **A template line**: one instruction or label, over role and label variables. The narrow
accesses carry their width (`b`/`h` suffixes and `w` or `x` registers); the data operations
their register width. `acq` and `rel` are an access's acquire and release bits. -/
inductive Line where
  | label (l : Lbl)
  /-- `ldr{b,h} t, [b]` -/
  | ldr (w : Width) (t b : Reg)
  /-- `str{b,h} t, [b]` -/
  | str (w : Width) (t b : Reg)
  /-- `ldar{b,h} t, [b]` -/
  | ldar (w : Width) (t b : Reg)
  /-- `ldapr{b,h} t, [b]` (FEAT_LRCPC) -/
  | ldapr (w : Width) (t b : Reg)
  /-- `stlr{b,h} t, [b]` -/
  | stlr (w : Width) (t b : Reg)
  /-- `ld{a}xr{b,h} t, [b]` -/
  | ldx (w : Width) (acq : Bool) (t b : Reg)
  /-- `st{l}xr{b,h} st, t, [b]` -/
  | stx (w : Width) (rel : Bool) (st t b : Reg)
  /-- `<op>{a}{l}{b,h} s, t, [b]` (FEAT_LSE): `t` gets the old value. -/
  | amo (w : Width) (op : AtomicOp) (acq rel : Bool) (s t b : Reg)
  /-- `cas{a}{l}{b,h} c, n, [b]` (FEAT_LSE) -/
  | cas (w : Width) (acq rel : Bool) (c n b : Reg)
  /-- `ld{a}xp lo, hi, [b]`, `lo` absent for `xzr` -/
  | ldxp (acq : Bool) (lo : Option Reg) (hi b : Reg)
  /-- `st{l}xp st, p.lo, p.hi, [b]` -/
  | stxp (rel : Bool) (st : Reg) (p : Role) (b : Reg)
  /-- `casp{a}{l} c, n, [b]` (FEAT_LSE), on pairs -/
  | casp (acq rel : Bool) (c n : Role) (b : Reg)
  /-- `ldp p.lo, p.hi, [b]` -/
  | ldp (p : Role) (b : Reg)
  /-- `stp p.lo, p.hi, [b]` -/
  | stp (p : Role) (b : Reg)
  /-- `dmb ishld` (`ld`) or `dmb ish` -/
  | dmb (ld : Bool)
  /-- `mov d, s` -/
  | mov (rw : RegWidth) (d s : Reg)
  /-- `mvn d, s` -/
  | mvn (rw : RegWidth) (d s : Reg)
  /-- `neg d, s` -/
  | neg (rw : RegWidth) (d s : Reg)
  /-- `<op> d, n, m` -/
  | alu (op : Alu) (rw : RegWidth) (d n m : Reg)
  /-- `cmp x, y`, zero-extending `y` below 4 bytes -/
  | cmp (w : Width) (x y : Reg)
  /-- `ccmp x, y, #0, eq` -/
  | ccmp (x y : Reg)
  /-- `csel d, n, m, eq` -/
  | csel (d n m : Reg)
  /-- `cset wd, eq` -/
  | cset (d : Reg)
  /-- `mov wd, #1` (`one`) or `mov wd, #0` -/
  | movFlag (d : Reg) (one : Bool)
  /-- `b l` -/
  | b (l : Lbl)
  /-- `b.cond l` -/
  | bcond (c : CondCode) (l : Lbl)
  /-- `cbnz wst, l` -/
  | cbnz (st : Reg) (l : Lbl)
  deriving DecidableEq, Repr

/-- A shape: the template lines of a block's code. -/
abbrev Shape := List Line

/-! ## The table -/

/-- The load half of an order (C11 5.1.2.4): consume, acquire, acq_rel and seq_cst. -/
def loadHalf : Order → Bool
  | .consume | .acquire | .acqRel | .seqCst => true
  | .relaxed | .release => false

/-- The store half of an order: release, acq_rel and seq_cst. -/
def storeHalf : Order → Bool
  | .release | .acqRel | .seqCst => true
  | .relaxed | .consume | .acquire => false

/-- The register width of a narrow value: `w` registers below 8 bytes. -/
def rw : Width → RegWidth
  | .b8 => .W64
  | .b1 | .b2 | .b4 => .W32

/-- The exclusive read-modify-write's update `Tmp := Res op V` at a narrow width. -/
def rmwOps (w : Width) : RmwOp → Shape
  | .add => [.alu .add (rw w) (.x .Tmp) (.x .Res) (.x .V)]
  | .sub => [.alu .sub (rw w) (.x .Tmp) (.x .Res) (.x .V)]
  | .and => [.alu .and (rw w) (.x .Tmp) (.x .Res) (.x .V)]
  | .or => [.alu .orr (rw w) (.x .Tmp) (.x .Res) (.x .V)]
  | .xor => [.alu .eor (rw w) (.x .Tmp) (.x .Res) (.x .V)]
  | .nand => [.alu .and (rw w) (.x .Tmp) (.x .Res) (.x .V), .mvn (rw w) (.x .Tmp) (.x .Tmp)]

/-- **The narrow table.** -/
def armShape (k : Key) : Shape :=
  let a := loadHalf k.order
  let r := storeHalf k.order
  match k.op, k.width with
  | .fence, _ =>
    match k.order with
    | .relaxed => []
    | .consume | .acquire => [.dmb true]
    | .release | .acqRel | .seqCst => [.dmb false]
  | _, none => []
  | .load, some w =>
    match k.order with
    | .relaxed => [.ldr w (.x .Res) (.x .A)]
    | .consume | .acquire =>
      if k.path.rcpc then [.ldapr w (.x .Res) (.x .A)] else [.ldar w (.x .Res) (.x .A)]
    -- seq_cst (release and acq_rel are not load orders)
    | _ => [.ldar w (.x .Res) (.x .A)]
  | .store, some w =>
    match k.order with
    | .relaxed => [.str w (.x .V) (.x .A)]
    -- release and seq_cst (consume, acquire and acq_rel are not store orders)
    | _ => [.stlr w (.x .V) (.x .A)]
  | .exchange, some w =>
    if k.path.lse then [.amo w .SWP a r (.x .V) (.x .Res) (.x .A)]
    else
      [.label .R, .ldx w a (.x .Res) (.x .A), .stx w r (.x .St) (.x .V) (.x .A), .cbnz (.x .St) .R]
  | .fetch op, some w =>
    let loop := [.label .R, .ldx w a (.x .Res) (.x .A)] ++ rmwOps w op ++
      [.stx w r (.x .St) (.x .Tmp) (.x .A), .cbnz (.x .St) .R]
    if k.path.lse then
      match op with
      | .add => [.amo w .ADD a r (.x .V) (.x .Res) (.x .A)]
      | .sub => [.neg (rw w) (.x .Tmp) (.x .V), .amo w .ADD a r (.x .Tmp) (.x .Res) (.x .A)]
      | .and => [.mvn (rw w) (.x .Tmp) (.x .V), .amo w .CLR a r (.x .Tmp) (.x .Res) (.x .A)]
      | .or => [.amo w .SET a r (.x .V) (.x .Res) (.x .A)]
      | .xor => [.amo w .EOR a r (.x .V) (.x .Res) (.x .A)]
      | .nand => loop
    else loop
  | .casStrong, some w | .casWeak, some w =>
    if k.path.lse then
      [.ldr w (.x .Exp) (.x .E), .mov (rw w) (.x .Obs) (.x .Exp),
        .cas w a r (.x .Obs) (.x .D) (.x .A), .cmp w (.x .Obs) (.x .Exp), .cset (.x .Res),
        .bcond .EQ .Z, .str w (.x .Obs) (.x .E), .label .Z]
    else
      [.ldr w (.x .Exp) (.x .E), .label .R, .ldx w a (.x .Obs) (.x .A), .cmp w (.x .Obs) (.x .Exp),
        .bcond .NE .F, .stx w r (.x .St) (.x .D) (.x .A),
        .cbnz (.x .St) (if k.op = .casWeak then .F else .R), .movFlag (.x .Res) true, .b .Z,
        .label .F, .str w (.x .Obs) (.x .E), .movFlag (.x .Res) false, .label .Z]

/-- The 16-byte update `Tmp := Res op V`. -/
def rmwOps16 : RmwOp → Shape
  | .add => halves .adds .adc
  | .sub => halves .subs .sbc
  | .and => halves .and .and
  | .or => halves .orr .orr
  | .xor => halves .eor .eor
  | .nand => halves .and .and ++ [.mvn .W64 (.lo .Tmp) (.lo .Tmp), .mvn .W64 (.hi .Tmp) (.hi .Tmp)]
where
  /-- `Tmp.lo := Res.lo opLo V.lo; Tmp.hi := Res.hi opHi V.hi`. -/
  halves (opLo opHi : Alu) : Shape :=
    [.alu opLo .W64 (.lo .Tmp) (.lo .Res) (.lo .V), .alu opHi .W64 (.hi .Tmp) (.hi .Res) (.hi .V)]

/-- `mov d, s` on both halves. -/
def movPair (d s : Role) : Shape := [.mov .W64 (.lo d) (.lo s), .mov .W64 (.hi d) (.hi s)]

/-- `cmp x.lo, y.lo; ccmp x.hi, y.hi, #0, eq`. -/
def cmpPair (x y : Role) : Shape := [.cmp .b8 (.lo x) (.lo y), .ccmp (.hi x) (.hi y)]

/-- atomicsabi64's `casp` loop on an `ldp` guess in `P`, with `Cpy` the guess and `N` the pair
to store (`upd` computing it from `P`). -/
def caspLoop (a r : Bool) (P N : Role) (upd : Shape) : Shape :=
  [.ldp P (.x .A), .label .R] ++ movPair .Cpy P ++ upd ++ [.casp a r P N (.x .A)] ++
    cmpPair P .Cpy ++ [.bcond .NE .R]

/-- **The 16-byte table.** A load has no release half: its store-exclusive is `stxp`, its `casp`
at most `caspa`. -/
def armShape16 (k : Key16) : Shape :=
  let a := loadHalf k.order
  let r := storeHalf k.order
  match k.op with
  | .load =>
    if k.path.lse then [.casp a false .Res .Res (.x .A)]
    else
      [.label .R, .ldxp a (some (.lo .Res)) (.hi .Res) (.x .A),
        .stxp false (.x .St) .Res (.x .A), .cbnz (.x .St) .R]
  | .store =>
    if k.path.lse then caspLoop a r .Obs .V []
    else
      [.label .R, .ldxp a none (.hi .Obs) (.x .A), .stxp r (.x .St) .V (.x .A), .cbnz (.x .St) .R]
  | .exchange =>
    if k.path.lse then caspLoop a r .Res .V []
    else [.label .R, .ldxp a (some (.lo .Res)) (.hi .Res) (.x .A), .stxp r (.x .St) .V (.x .A),
      .cbnz (.x .St) .R]
  | .fetch op =>
    if k.path.lse then caspLoop a r .Res .Tmp (rmwOps16 op)
    else [.label .R, .ldxp a (some (.lo .Res)) (.hi .Res) (.x .A)] ++ rmwOps16 op ++
      [.stxp r (.x .St) .Tmp (.x .A), .cbnz (.x .St) .R]
  | .casStrong | .casWeak =>
    if k.path.lse then
      [.ldp .Exp (.x .E)] ++ movPair .Obs .Exp ++ [.casp a r .Obs .D (.x .A)] ++
        cmpPair .Obs .Exp ++ [.cset (.x .Res), .bcond .EQ .Z, .stp .Obs (.x .E), .label .Z]
    else
      [.ldp .Exp (.x .E), .label .R, .ldxp a (some (.lo .Obs)) (.hi .Obs) (.x .A)] ++
        cmpPair .Obs .Exp ++
        [.csel (.lo .New) (.lo .D) (.lo .Obs), .csel (.hi .New) (.hi .D) (.hi .Obs),
          .stxp r (.x .St) .New (.x .A), .cbnz (.x .St) .R, .cset (.x .Res), .bcond .EQ .Z,
          .stp .Obs (.x .E), .label .Z]

/-! ## Rendering -/

/-- The registers a request gives its role variables. -/
structure RoleRegs where
  x : Role → XReg
  pair : Role → Pair

/-- The register of an operand. -/
def RoleRegs.get (ρ : RoleRegs) : Reg → XReg
  | .x v => ρ.x v
  | .lo v => (ρ.pair v).lo
  | .hi v => (ρ.pair v).hi

/-- The labels a request gives its label variables. -/
abbrev Labels := Lbl → Kraken.Label

/-- The LSE ordering suffix with these bits. -/
def sfx : Bool → Bool → AtomicOrder
  | false, false => .plain
  | true, false => .acquire
  | false, true => .release
  | true, true => .acquireRelease

/-- **Print one line** with Kraken's constructors. -/
def renderLine (ρ : RoleRegs) (L : Labels) : Line → Directive
  | .label l => .label (L l)
  | .ldr w t b =>
    match w with
    | .b1 => ins (.LDRB (reg .W32 (ρ.get t)) (at0 (ρ.get b)))
    | .b2 => ins (.LDRH (reg .W32 (ρ.get t)) (at0 (ρ.get b)))
    | .b4 => ins (.LDR (reg .W32 (ρ.get t)) (.addr (at0 (ρ.get b))))
    | .b8 => ins (.LDR (reg .W64 (ρ.get t)) (.addr (at0 (ρ.get b))))
  | .str w t b =>
    match w with
    | .b1 => ins (.STRB (reg .W32 (ρ.get t)) (at0 (ρ.get b)))
    | .b2 => ins (.STRH (reg .W32 (ρ.get t)) (at0 (ρ.get b)))
    | .b4 => ins (.STR (reg .W32 (ρ.get t)) (at0 (ρ.get b)))
    | .b8 => ins (.STR (reg .W64 (ρ.get t)) (at0 (ρ.get b)))
  | .ldar w t b =>
    match w with
    | .b1 => ins (.LDARB (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b2 => ins (.LDARH (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b4 => ins (.LDAR (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b8 => ins (.LDAR (reg .W64 (ρ.get t)) (baseOf (ρ.get b)))
  | .ldapr w t b =>
    match w with
    | .b1 => ins (.LDAPRB (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b2 => ins (.LDAPRH (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b4 => ins (.LDAPR (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b8 => ins (.LDAPR (reg .W64 (ρ.get t)) (baseOf (ρ.get b)))
  | .stlr w t b =>
    match w with
    | .b1 => ins (.STLRB (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b2 => ins (.STLRH (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b4 => ins (.STLR (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b8 => ins (.STLR (reg .W64 (ρ.get t)) (baseOf (ρ.get b)))
  | .ldx w acq t b =>
    match w, acq with
    | .b1, false => ins (.LDXRB (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b1, true => ins (.LDAXRB (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b2, false => ins (.LDXRH (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b2, true => ins (.LDAXRH (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b4, false => ins (.LDXR (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b4, true => ins (.LDAXR (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b8, false => ins (.LDXR (reg .W64 (ρ.get t)) (baseOf (ρ.get b)))
    | .b8, true => ins (.LDAXR (reg .W64 (ρ.get t)) (baseOf (ρ.get b)))
  | .stx w rel st t b =>
    match w, rel with
    | .b1, false => ins (.STXRB (reg .W32 (ρ.get st)) (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b1, true => ins (.STLXRB (reg .W32 (ρ.get st)) (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b2, false => ins (.STXRH (reg .W32 (ρ.get st)) (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b2, true => ins (.STLXRH (reg .W32 (ρ.get st)) (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b4, false => ins (.STXR (reg .W32 (ρ.get st)) (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b4, true => ins (.STLXR (reg .W32 (ρ.get st)) (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b8, false => ins (.STXR (reg .W32 (ρ.get st)) (reg .W64 (ρ.get t)) (baseOf (ρ.get b)))
    | .b8, true => ins (.STLXR (reg .W32 (ρ.get st)) (reg .W64 (ρ.get t)) (baseOf (ρ.get b)))
  | .amo w op a r s t b =>
    match w with
    | .b1 =>
      ins (.ATOMICB op (sfx a r) (reg .W32 (ρ.get s)) (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b2 =>
      ins (.ATOMICH op (sfx a r) (reg .W32 (ρ.get s)) (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b4 => ins (.ATOMIC op (sfx a r) (reg .W32 (ρ.get s)) (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b8 => ins (.ATOMIC op (sfx a r) (reg .W64 (ρ.get s)) (reg .W64 (ρ.get t)) (baseOf (ρ.get b)))
  | .cas w a r c n b =>
    match w with
    | .b1 => ins (.CASB (sfx a r) (reg .W32 (ρ.get c)) (reg .W32 (ρ.get n)) (baseOf (ρ.get b)))
    | .b2 => ins (.CASH (sfx a r) (reg .W32 (ρ.get c)) (reg .W32 (ρ.get n)) (baseOf (ρ.get b)))
    | .b4 => ins (.CAS (sfx a r) (reg .W32 (ρ.get c)) (reg .W32 (ρ.get n)) (baseOf (ρ.get b)))
    | .b8 => ins (.CAS (sfx a r) (reg .W64 (ρ.get c)) (reg .W64 (ρ.get n)) (baseOf (ρ.get b)))
  | .ldxp acq lo hi b =>
    let l := match lo with | some lo => reg .W64 (ρ.get lo) | none => zr .W64
    if acq then ins (.LDAXP l (reg .W64 (ρ.get hi)) (baseOf (ρ.get b)))
    else ins (.LDXP l (reg .W64 (ρ.get hi)) (baseOf (ρ.get b)))
  | .stxp rel st p b =>
    if rel then
      ins (.STLXP (reg .W32 (ρ.get st)) (reg .W64 (ρ.pair p).lo) (reg .W64 (ρ.pair p).hi)
        (baseOf (ρ.get b)))
    else
      ins (.STXP (reg .W32 (ρ.get st)) (reg .W64 (ρ.pair p).lo) (reg .W64 (ρ.pair p).hi)
        (baseOf (ρ.get b)))
  | .casp a r c n b =>
    ins (.CASP (sfx a r) (reg .W64 (ρ.pair c).lo) (reg .W64 (ρ.pair c).hi) (reg .W64 (ρ.pair n).lo)
      (reg .W64 (ρ.pair n).hi) (baseOf (ρ.get b)))
  | .ldp p b => ins (.LDP (reg .W64 (ρ.pair p).lo) (reg .W64 (ρ.pair p).hi) (at0 (ρ.get b)))
  | .stp p b => ins (.STP (reg .W64 (ρ.pair p).lo) (reg .W64 (ρ.pair p).hi) (at0 (ρ.get b)))
  | .dmb ld => ins (.DMB (if ld then .ISHLD else .ISH))
  | .mov w d s => ins (.ORR_s (reg w (ρ.get d)) (zr w) (sh (w := w) (ρ.get s)))
  | .mvn w d s => ins (.ORN_s (reg w (ρ.get d)) (zr w) (sh (w := w) (ρ.get s)))
  | .neg w d s => ins (.SUB_s (reg w (ρ.get d)) (zr w) (sh (w := w) (ρ.get s)))
  | .alu op w d n m =>
    let d := reg w (ρ.get d)
    let n := reg w (ρ.get n)
    match op with
    | .add => ins (.ADD_s d n (sh (ρ.get m)))
    | .sub => ins (.SUB_s d n (sh (ρ.get m)))
    | .and => ins (.AND_s d n (sh (ρ.get m)))
    | .orr => ins (.ORR_s d n (sh (ρ.get m)))
    | .eor => ins (.EOR_s d n (sh (ρ.get m)))
    | .adds => ins (.ADDS_s d n (sh (ρ.get m)))
    | .subs => ins (.SUBS_s d n (sh (ρ.get m)))
    | .adc => ins (.ADC d n (reg w (ρ.get m)))
    | .sbc => ins (.SBC d n (reg w (ρ.get m)))
  | .cmp w x y =>
    match w with
    | .b1 => ins (.SUBS_e (zr .W32) (.low (.reg (ρ.get x)) .W32)
        (.ext { reg := ⟨.W32, reg .W32 (ρ.get y)⟩, ext := { type := .UXTB, amount := .E0 } }))
    | .b2 => ins (.SUBS_e (zr .W32) (.low (.reg (ρ.get x)) .W32)
        (.ext { reg := ⟨.W32, reg .W32 (ρ.get y)⟩, ext := { type := .UXTH, amount := .E0 } }))
    | .b4 => ins (.SUBS_s (zr .W32) (reg .W32 (ρ.get x)) (sh (ρ.get y)))
    | .b8 => ins (.SUBS_s (zr .W64) (reg .W64 (ρ.get x)) (sh (ρ.get y)))
  | .ccmp x y => ins (.CCMP_reg (reg .W64 (ρ.get x)) (reg .W64 (ρ.get y)) 0 .EQ)
  | .csel d n m => ins (.CSEL (reg .W64 (ρ.get d)) (reg .W64 (ρ.get n)) (reg .W64 (ρ.get m)) .EQ)
  | .cset d => ins (.CSINC (reg .W32 (ρ.get d)) (zr .W32) (zr .W32) .NE)
  | .movFlag d one =>
    ins (.MOVZ (reg .W32 (ρ.get d)) (.int64 (.ofNat (if one then 1 else 0))) .LSL0)
  | .b l => ins (.B (.label (L l)))
  | .bcond c l => ins (.B_cond c (.label (L l)))
  | .cbnz st l => ins (.CBNZ (reg .W32 (ρ.get st)) (.label (L l)))

/-- **Print a shape.** -/
def render (s : Shape) (ρ : RoleRegs) (L : Labels) : Code := s.map (renderLine ρ L)

/-- The registers a request names, by role. -/
def rolesOf : InlineSpec → RoleRegs
  | .load _ _ a dst => ⟨fun | .A => a | .Res => dst | _ => .X0, fun _ => default⟩
  | .store _ _ a src => ⟨fun | .A => a | .V => src | _ => .X0, fun _ => default⟩
  | .exchange _ _ a src res st _ =>
    ⟨fun | .A => a | .V => src | .Res => res | .St => st | _ => .X0, fun _ => default⟩
  | .fetchOp _ _ _ a src res tmp st _ =>
    ⟨fun | .A => a | .V => src | .Res => res | .Tmp => tmp | .St => st | _ => .X0,
      fun _ => default⟩
  | .compareExchange _ _ _ _ a e des exp obs st res .. =>
    ⟨fun | .A => a | .E => e | .D => des | .Exp => exp | .Obs => obs | .St => st | .Res => res
         | _ => .X0, fun _ => default⟩
  | .fence _ => ⟨fun _ => .X0, fun _ => default⟩
  | .load16 _ a dst st _ => ⟨fun | .A => a | .St => st | _ => .X0, fun | .Res => dst | _ => default⟩
  | .store16 _ a src obs cpy st _ =>
    ⟨fun | .A => a | .St => st | _ => .X0,
      fun | .V => src | .Obs => obs | .Cpy => cpy | _ => default⟩
  | .exchange16 _ a src res cpy st _ =>
    ⟨fun | .A => a | .St => st | _ => .X0,
      fun | .V => src | .Res => res | .Cpy => cpy | _ => default⟩
  | .fetchOp16 _ _ a src res tmp cpy st _ =>
    ⟨fun | .A => a | .St => st | _ => .X0,
      fun | .V => src | .Res => res | .Tmp => tmp | .Cpy => cpy | _ => default⟩
  | .compareExchange16 _ _ _ a e des exp obs new st res .. =>
    ⟨fun | .A => a | .E => e | .St => st | .Res => res | _ => .X0,
      fun | .D => des | .Exp => exp | .Obs => obs | .New => new | _ => default⟩

/-- The labels a request names. -/
def labelsOf : InlineSpec → Labels
  | .exchange _ _ _ _ _ _ retry | .fetchOp _ _ _ _ _ _ _ _ retry
  | .load16 _ _ _ _ retry | .store16 _ _ _ _ _ _ retry | .exchange16 _ _ _ _ _ _ retry
  | .fetchOp16 _ _ _ _ _ _ _ _ retry => fun _ => retry
  | .compareExchange _ _ _ _ _ _ _ _ _ _ _ retry fail done =>
    fun | .R => retry | .F => fail | .Z => done
  | .compareExchange16 _ _ _ _ _ _ _ _ _ _ _ retry done =>
    fun | .R => retry | .F => done | .Z => done
  | _ => fun _ => ""

/-! ## Selection -/

/-- **Selection, narrow**: a request whose orders C11 allows has the code of its key's shape, on
every path. -/
theorem shape_eq {p : Path} {s : InlineSpec} (hn : s.narrow = true) (h : s.ordersOk = true) :
    s.prog p = render (armShape (keyOf p s)) (rolesOf s) (labelsOf s) := by
  obtain ⟨l, r⟩ := p
  cases s <;> simp only [InlineSpec.narrow, reduceCtorEq] at hn
  case load w o _ _ =>
    cases l <;> cases r <;> cases w <;> cases o <;>
      first | rfl | simp [InlineSpec.ordersOk, Order.loadOk] at h
  case store w o _ _ =>
    cases l <;> cases r <;> cases w <;> cases o <;>
      first | rfl | simp [InlineSpec.ordersOk, Order.storeOk] at h
  case exchange w o _ _ _ _ _ => cases l <;> cases r <;> cases w <;> cases o <;> rfl
  case fetchOp w op o _ _ _ _ _ _ =>
    cases l <;> cases r <;> cases w <;> cases op <;> cases o <;> rfl
  case compareExchange w weak o _ _ _ _ _ _ _ _ _ _ _ =>
    cases l <;> cases r <;> cases w <;> cases weak <;> cases o <;> rfl
  case fence o => cases l <;> cases r <;> cases o <;> rfl

/-- **Selection, 16 bytes.** -/
theorem shape16_eq {p : Path} {s : InlineSpec} (hn : s.narrow = false) :
    s.prog p = render (armShape16 (key16Of p s)) (rolesOf s) (labelsOf s) := by
  obtain ⟨l, r⟩ := p
  cases s <;> simp only [InlineSpec.narrow, reduceCtorEq] at hn
  case fetchOp16 op o _ _ _ _ _ _ _ => cases l <;> cases r <;> cases op <;> cases o <;> rfl
  case load16 o _ _ _ _ => cases l <;> cases r <;> cases o <;> rfl
  case store16 o _ _ _ _ _ _ => cases l <;> cases r <;> cases o <;> rfl
  case exchange16 o _ _ _ _ _ _ => cases l <;> cases r <;> cases o <;> rfl
  case compareExchange16 weak o _ _ _ _ _ _ _ _ _ _ _ =>
    cases l <;> cases r <;> cases weak <;> cases o <;> rfl

/-! ## Corollaries of the table -/

/-- **A seq_cst load is `ldar`** on every path, `rcpc` included. -/
theorem sc_load_ldar (w : Width) (f : Option Order) (p : Path) :
    armShape ⟨.load, some w, .seqCst, f, p⟩ = [.ldar w (.x .Res) (.x .A)] := rfl

/-- The narrow exclusive `fetch_nand` loop. -/
def nandLoop (w : Width) (o : Order) : Shape :=
  [.label .R, .ldx w (loadHalf o) (.x .Res) (.x .A), .alu .and (rw w) (.x .Tmp) (.x .Res) (.x .V),
    .mvn (rw w) (.x .Tmp) (.x .Tmp), .stx w (storeHalf o) (.x .St) (.x .Tmp) (.x .A),
    .cbnz (.x .St) .R]

/-- **Narrow `fetch_nand` is an exclusive loop** on every path (LSE has no nand). -/
theorem nand_loop (w : Width) (o : Order) (f : Option Order) (p : Path) :
    armShape ⟨.fetch .nand, some w, o, f, p⟩ = nandLoop w o := by
  cases h : p.lse <;> simp [armShape, h, rmwOps, nandLoop]

/-- **The fence domains**: relaxed is nothing, consume and acquire are `dmb ishld`, release,
acq_rel and seq_cst are `dmb ish`. -/
theorem fence_domain (o : Order) (f : Option Order) (p : Path) :
    armShape ⟨.fence, none, o, f, p⟩ =
      match o with
      | .relaxed => []
      | .consume | .acquire => [.dmb true]
      | .release | .acqRel | .seqCst => [.dmb false] := by
  cases o <;> rfl

/-- The base register of an access line, if it is one. -/
def Line.base? : Line → Option Reg
  | .ldr _ _ r | .str _ _ r | .ldar _ _ r | .ldapr _ _ r | .stlr _ _ r | .ldx _ _ _ r
  | .stx _ _ _ _ r | .amo _ _ _ _ _ _ r | .cas _ _ _ _ _ r | .ldxp _ _ _ r | .stxp _ _ _ r
  | .casp _ _ _ _ r | .ldp _ r | .stp _ r => some r
  | _ => none

/-- The acquire bit of an access that reads the object (`none` for one that does not). -/
def Line.acqBit : Line → Option Bool
  | .ldr .. => some false
  | .ldar .. | .ldapr .. => some true
  | .ldx _ a .. | .ldxp a .. | .amo _ _ a .. | .cas _ a .. | .casp a .. => some a
  | _ => none

/-- The release bit of an access that writes the object (`none` for one that does not). -/
def Line.relBit : Line → Option Bool
  | .str .. => some false
  | .stlr .. => some true
  | .stx _ r .. | .stxp r .. | .amo _ _ _ r .. | .cas _ _ r .. | .casp _ r .. => some r
  | _ => none

/-- The shape is a `casp` loop seeded with a guess (`caspLoop`): it starts with a plain `ldp`
of a pair `P` from the object and the loop label `R`, holds a `casp` on `P` through `A`, and ends
with the back edge `b.ne R`. -/
def Shape.caspGuess : Shape → Bool
  | .ldp P (.x .A) :: .label .R :: rest =>
    rest.any (fun | .casp _ _ P' _ (.x .A) => P' == P | _ => false) &&
      rest.getLast? == some (.bcond .NE .R)
  | _ => false

/-- The lines whose accesses to the object are checked: all of them, except the initial guess of
an actual `casp` loop. -/
def Shape.accesses (sh : Shape) : Shape := if sh.caspGuess then sh.tail else sh

/-- The line accesses the object, through `A`. -/
def Line.atomicAccess (l : Line) : Bool := l.base? == some (.x .A)

/-- The line is a plain pair access (`ldp`, `stp`), which is not single-copy atomic and carries
no order. -/
def Line.isPlainPair : Line → Bool
  | .ldp .. | .stp .. => true
  | _ => false

/-- The acquire bit C11 asks of a narrow key's atomic accesses (`none`: none of them reads the
object, a store's), and the release bit (`none`: none of them writes it, a load's). -/
def expAcq (k : Key) : Option Bool := if k.op = .store then none else some (loadHalf k.order)

def expRel (k : Key) : Option Bool := if k.op = .load then none else some (storeHalf k.order)

/-- The bits asked of a 16-byte key's atomic accesses: a load's release bit is clear (its
store-exclusive or `casp` writes back what it read). -/
def expAcq16 (k : Key16) : Option Bool := some (loadHalf k.order)

def expRel16 (k : Key16) : Option Bool := some (k.op != .load && storeHalf k.order)

/-- Every access to the object except a `casp` loop's initial guess (`Shape.accesses`) is an
atomic one, not a plain pair access, and carries the expected bits, where it has them; one
carries the expected acquire bit and one the expected release bit, when they are asked. -/
def bitsOk (ea er : Option Bool) (sh : Shape) : Bool :=
  sh.accesses.all (fun l => !l.atomicAccess || (!l.isPlainPair &&
      (l.acqBit == none || l.acqBit == ea) && (l.relBit == none || l.relBit == er))) &&
    (ea.isNone || sh.accesses.any (fun l => l.atomicAccess && l.acqBit == ea)) &&
    (er.isNone || sh.accesses.any (fun l => l.atomicAccess && l.relBit == er))

/-- **The ordering bits.** In every narrow and 16-byte roster key's shape, every access to the
object other than the initial `ldp` guess of a `casp` loop (`Shape.caspGuess`) is atomic, never
a plain `ldp` or `stp`, with the order's load and store halves (`loadHalf`, `storeHalf`), a
compare-exchange's from its success order; the accesses asked to carry each bit are present;
and a 16-byte load's have no release half. -/
theorem acq_rel_bits :
    (∀ k ∈ roster, k.op ≠ .fence → bitsOk (expAcq k) (expRel k) (armShape k) = true) ∧
    (∀ k ∈ roster16, bitsOk (expAcq16 k) (expRel16 k) (armShape16 k) = true) := by
  decide +kernel

/-- The table's order halves are those `Code.lean` reads (`acq`, `rel`). -/
theorem halves_eq : loadHalf = acq ∧ storeHalf = rel :=
  ⟨funext fun o => by cases o <;> rfl, funext fun o => by cases o <;> rfl⟩

/-- Every register operand of an LSE operation, `cas` or `casp` that `render` prints is a real
register, never `wzr` or `xzr`. -/
def realOperands : Directive → Bool
  | .instr ⟨_, .ATOMIC _ _ (.low (.reg _) _) (.low (.reg _) _) _⟩
  | .instr ⟨_, .ATOMICB _ _ (.low (.reg _) _) (.low (.reg _) _) _⟩
  | .instr ⟨_, .ATOMICH _ _ (.low (.reg _) _) (.low (.reg _) _) _⟩
  | .instr ⟨_, .CAS _ (.low (.reg _) _) (.low (.reg _) _) _⟩
  | .instr ⟨_, .CASB _ (.low (.reg _) _) (.low (.reg _) _) _⟩
  | .instr ⟨_, .CASH _ (.low (.reg _) _) (.low (.reg _) _) _⟩
  | .instr ⟨_, .CASP _ (.low (.reg _) _) (.low (.reg _) _) (.low (.reg _) _) (.low (.reg _) _) _⟩ =>
    true
  | .instr ⟨_, .ATOMIC ..⟩ | .instr ⟨_, .ATOMICB ..⟩ | .instr ⟨_, .ATOMICH ..⟩
  | .instr ⟨_, .CAS ..⟩ | .instr ⟨_, .CASB ..⟩ | .instr ⟨_, .CASH ..⟩
  | .instr ⟨_, .CASP ..⟩ => false
  | _ => true

theorem render_realOperands (sh : Shape) (ρ : RoleRegs) (L : Labels) :
    ∀ d ∈ render sh ρ L, realOperands d = true := by
  intro d hd
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hd
  cases l <;> simp only [renderLine] <;> (try split) <;> (try split) <;> rfl

/-- **No LSE or `cas` destination is the zero register** (with `wzr`/`xzr` some forms lose
their acquire semantics), in every block whose orders C11 allows. -/
theorem lse_dst_real {p : Path} {s : InlineSpec} (h : s.ordersOk = true) :
    ∀ d ∈ s.prog p, realOperands d = true := by
  cases hn : s.narrow
  · rw [shape16_eq hn]; exact render_realOperands _ _ _
  · rw [shape_eq hn h]; exact render_realOperands _ _ _

/-! ## Encodability -/

/-- The register of an encoder number (`xregNum`'s inverse). -/
def ofNum (n : Nat) : XReg :=
  match n with
  | 0 => .X0 | 1 => .X1 | 2 => .X2 | 3 => .X3 | 4 => .X4 | 5 => .X5 | 6 => .X6 | 7 => .X7
  | 8 => .X8 | 9 => .X9 | 10 => .X10 | 11 => .X11 | 12 => .X12 | 13 => .X13 | 14 => .X14
  | 15 => .X15 | 16 => .X16 | 17 => .X17 | 18 => .X18 | 19 => .X19 | 20 => .X20 | 21 => .X21
  | 22 => .X22 | 23 => .X23 | 24 => .X24 | 25 => .X25 | 26 => .X26 | 27 => .X27 | 28 => .X28
  | 29 => .X29 | _ => .X30

theorem ofNum_xregNum (r : XReg) : ofNum (Encode.xregNum r) = r := by cases r <;> rfl

theorem xregNum_eq_iff {r r' : XReg} : Encode.xregNum r = Encode.xregNum r' ↔ r = r' :=
  ⟨fun h => by rw [← ofNum_xregNum r, h, ofNum_xregNum], fun h => h ▸ rfl⟩

theorem xregNum_ne_31 (r : XReg) : (31 = Encode.xregNum r) = False :=
  eq_false (Nat.ne_of_gt (Encode.xregNum_lt r))

theorem one_le_widthBits (w : RegWidth) : (1 : Int) ≤ (Encode.widthBits w : Int) := by
  cases w <;> decide

theorem lsl_bne_ror : (ShiftType.LSL != ShiftType.ROR) = true := rfl

/-- What a line's encoding needs of its registers: a store-exclusive's status register is
neither its data nor its base, a pair load's halves differ, and `casp`'s pairs are even
registers and the next ones. -/
def Line.regsOk (ρ : RoleRegs) : Line → Prop
  | .stx _ _ st t bs => ρ.get st ≠ ρ.get t ∧ ρ.get st ≠ ρ.get bs
  | .ldxp _ (some lo) hi _ => ρ.get lo ≠ ρ.get hi
  | .stxp _ st p bs => ρ.get st ≠ (ρ.pair p).lo ∧ ρ.get st ≠ (ρ.pair p).hi ∧ ρ.get st ≠ ρ.get bs
  | .casp _ _ c n _ => (ρ.pair c).even = true ∧ (ρ.pair n).even = true
  | .ldp p _ => (ρ.pair p).lo ≠ (ρ.pair p).hi
  | _ => True

set_option maxRecDepth 10000 in
open Encode in
/-- **Every printed instruction encodes** when its line's register conditions hold. -/
theorem encode_renderLine {ρ : RoleRegs} {L : Labels} {l : Line} (h : l.regsOk ρ) {i : Instr}
    (hi : renderLine ρ L l = .instr i) : ∃ f, encode i = .ok f := by
  cases l <;> simp only [renderLine] at hi <;> (try split at hi) <;> (try split at hi) <;>
    cases hi <;>
    simp_all [lsl_bne_ror, xregNum_ne_31, one_le_widthBits, lin, bind, Except.bind, pure,
      Except.pure, regSize, encode, encodeOp, storeExcl, storeExclPair, loadExclPair, Encode.casp,
      pair, single, sgl, logicalShift, addSubShift, addSubExt, shiftAmount, moveWide, condCompare,
      branchRel, relTarget, Value.ofConstExpr, constOf, inRange, require, reg, zr, baseOf, at0, sh,
      zrNum, spNum, zrReg?, Line.regsOk, xregNum_eq_iff, Pair.even]

/-! ## Feature requirements -/

/-- The optional features a line needs: `ldapr` FEAT_LRCPC; the LSE operations, `cas` and
`casp` FEAT_LSE. -/
def Line.features : Line → List Feature
  | .ldapr .. => [.rcpc]
  | .amo .. | .cas .. | .casp .. => [.lse]
  | _ => []

/-- The line is a label (no bytes). -/
def Line.isLabel : Line → Bool
  | .label _ => true
  | _ => false

/-- **The features a shape needs.** -/
def Shape.features (sh : Shape) : List Feature := sh.flatMap Line.features

/-- **The byte offset of the first line that needs a feature**: 4 for each instruction line
before it, 0 for a label. -/
def Shape.firstFeatureByte : Shape → Option Nat
  | [] => none
  | l :: t =>
    if l.isLabel then firstFeatureByte t
    else if l.features.isEmpty then (firstFeatureByte t).map (· + 4) else some 0

/-- The instructions of a block's code. -/
def instrs (c : Code) : List Instr := c.filterMap fun | .instr i => some i | _ => none

/-- The instruction needs an optional feature. -/
def needsFeature (i : Instr) : Bool := !(features i).isEmpty

/-- The byte offset of the first instruction satisfying `P` in code of instructions and labels
(4 bytes an instruction, none a label). -/
def byteOffsetOfFirst (P : Instr → Bool) : Code → Option Nat
  | [] => none
  | .instr i :: t => if P i then some 0 else (byteOffsetOfFirst P t).map (· + 4)
  | _ :: t => byteOffsetOfFirst P t

/-- A printed line is its label, or one instruction with the line's features. -/
theorem renderLine_cases (ρ : RoleRegs) (L : Labels) (l : Line) :
    (l.isLabel = true ∧ ∃ x, renderLine ρ L l = .label x) ∨
      (l.isLabel = false ∧ ∃ i, renderLine ρ L l = .instr i ∧ features i = l.features) := by
  cases l <;> simp only [renderLine] <;> (try split) <;> (try split) <;>
    first
    | exact Or.inl ⟨rfl, _, rfl⟩
    | exact Or.inr ⟨rfl, _, rfl, rfl⟩

/-- **The checker accepts a printed shape** exactly when it allows the shape's features, given
the lines' register conditions. -/
theorem render_checks {sh : Shape} {ρ : RoleRegs} (L : Labels) (fs : FeatureSet)
    (h : ∀ l ∈ sh, l.regsOk ρ) :
    (∀ i ∈ instrs (render sh ρ L), ∃ f, checkInstr fs i = .ok f) ↔ ∀ f ∈ sh.features, f ∈ fs := by
  induction sh with
  | nil => simp [instrs, render, Shape.features]
  | cons l t ih =>
    have ht := ih (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
    rcases renderLine_cases ρ L l with ⟨hl, x, hx⟩ | ⟨hl, i, hi, hf⟩
    · have : l.features = [] := by cases l <;> simp_all [Line.isLabel, Line.features]
      simpa [instrs, render, hx, Shape.features, this] using ht
    · have he := encode_renderLine (h l (List.mem_cons_self ..)) hi
      simp only [instrs, render, List.map_cons, hi, List.filterMap_cons, List.mem_cons,
        forall_eq_or_imp, Shape.features, List.flatMap_cons, List.mem_append] at ht ⊢
      rw [← hf]
      constructor
      · rintro ⟨⟨f, hc⟩, hrest⟩ g hg
        rcases hg with hg | hg
        · exact ((checkInstr_ok_iff fs i f).mp hc).2 g hg
        · exact ht.mp hrest g hg
      · intro hall
        obtain ⟨f, hf'⟩ := he
        exact ⟨⟨f, (checkInstr_ok_iff fs i f).mpr ⟨hf', fun g hg => hall g (.inl hg)⟩⟩,
          ht.mpr fun g hg => hall g (.inr hg)⟩

/-- **The first feature byte of a printed shape** is the shape's. -/
theorem render_firstFeatureByte (sh : Shape) (ρ : RoleRegs) (L : Labels) :
    byteOffsetOfFirst needsFeature (render sh ρ L) = sh.firstFeatureByte := by
  induction sh with
  | nil => rfl
  | cons l t ih =>
    rcases renderLine_cases ρ L l with ⟨hl, x, hx⟩ | ⟨hl, i, hi, hf⟩
    · simp only [render, List.map_cons, hx, byteOffsetOfFirst, Shape.firstFeatureByte, hl,
        ite_true]
      exact ih
    · simp only [render, List.map_cons, hi, byteOffsetOfFirst, Shape.firstFeatureByte, hl,
        needsFeature, hf, Bool.false_eq_true, ite_false]
      simp only [render] at ih
      rw [ih]
      cases l.features.isEmpty <;> rfl

/-! ## Requests and their shapes -/

/-- **The shape of a request** on a path: its key's. -/
def shapeOf (p : Path) (s : InlineSpec) : Shape :=
  if s.narrow then armShape (keyOf p s) else armShape16 (key16Of p s)

/-- **Selection**, both sizes. -/
theorem prog_eq {p : Path} {s : InlineSpec} (h : s.ordersOk = true) :
    s.prog p = render (shapeOf p s) (rolesOf s) (labelsOf s) := by
  unfold shapeOf
  cases hn : s.narrow
  · exact shape16_eq hn
  · exact shape_eq hn h

/-- The line puts no condition on its registers. -/
def Line.free : Line → Bool
  | .stx .. | .ldxp _ (some _) .. | .stxp .. | .casp .. | .ldp .. => false
  | _ => true

theorem Line.regsOk_of_free {ρ : RoleRegs} {l : Line} (h : l.free = true) : l.regsOk ρ := by
  cases l with
  | ldxp _ lo _ _ => cases lo <;> simp_all [Line.free, Line.regsOk]
  | _ => simp_all [Line.free, Line.regsOk]

/-- Loads, stores and fences put no condition on their registers. -/
theorem free_of_access :
    ∀ k ∈ roster, (k.op = .load ∨ k.op = .store ∨ k.op = .fence) → ∀ l ∈ armShape k, l.free := by
  decide +kernel

/-- The simplification set of `regsOk_of_valid`: the shape's register conditions, then the
role registers' distinctness and the `casp` pairs' evenness. -/
local macro "regs_simp" : tactic =>
  `(tactic| (simp only [shapeOf, InlineSpec.narrow, keyOf, key16Of, rosterPath, Path.project,
      Path.meet, Path.reads, armShape, armShape16, rmwOps, rmwOps16, rmwOps16.halves, caspLoop,
      movPair, cmpPair,
      Line.regsOk, RoleRegs.get, rolesOf, List.mem_cons, List.mem_append, List.cons_append,
      List.nil_append, forall_eq_or_imp, List.not_mem_nil, false_imp_iff, imp_self, implies_true,
      and_true, true_and, Bool.and_true, Bool.true_and, Bool.not_true, Bool.not_false,
      Bool.and_false, Bool.false_and, ite_true, ite_false, Bool.false_eq_true, reduceIte,
      reduceCtorEq] <;>
    simp [List.nodup_cons, Pair.regs, LseOp.of?, LseOp.prep] at * <;> grind))

/-- A valid request's registers meet its shape's register conditions. -/
theorem regsOk_of_valid {p : Path} {s : InlineSpec} (h : s.Valid p) :
    ∀ l ∈ shapeOf p s, l.regsOk (rolesOf s) := by
  have hfree : s.narrow = true → (keyOf p s).op = .load ∨ (keyOf p s).op = .store ∨
      (keyOf p s).op = .fence → ∀ l ∈ shapeOf p s, l.regsOk (rolesOf s) := fun hn ho l hl => by
    simp only [shapeOf, hn, ite_true] at hl
    exact Line.regsOk_of_free
      (free_of_access _ ((mem_roster _).mpr ((legal_keyOf p hn).trans h.1)) ho l hl)
  obtain ⟨-, hr, -, hc⟩ := h
  obtain ⟨lse, rcpc⟩ := p
  simp only [InlineSpec.atomicRegs, InlineSpec.roles] at hr
  cases s <;> simp only [InlineSpec.inputs, InlineSpec.outputs, InlineSpec.caspPairs] at hr hc
  case load | store | fence => exact hfree rfl (by simp [keyOf])
  case fetchOp w op o _ _ _ _ _ _ => cases lse <;> cases rcpc <;> cases op <;> regs_simp
  case fetchOp16 op o _ _ _ _ _ _ _ => cases lse <;> cases rcpc <;> cases op <;> regs_simp
  case compareExchange _ weak _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases lse <;> cases rcpc <;> cases weak <;> regs_simp
  case compareExchange16 weak _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases lse <;> cases rcpc <;> cases weak <;> regs_simp
  all_goals cases lse <;> cases rcpc <;> regs_simp

/-! ## The checker -/

/-- **The checker accepts a valid block's code** exactly when it allows the features of the
block's shape. -/
theorem checks_iff {p : Path} {s : InlineSpec} (h : s.Valid p) (fs : FeatureSet) :
    (∀ i ∈ instrs (s.prog p), ∃ f, checkInstr fs i = .ok f) ↔
      ∀ f ∈ (shapeOf p s).features, f ∈ fs := by
  rw [prog_eq h.1]
  exact render_checks _ fs (regsOk_of_valid h)

/-- A roster key's shape needs only features of the key's path. -/
theorem features_sub_path :
    (∀ k ∈ roster, ∀ f ∈ (armShape k).features, f ∈ k.path.features) ∧
      ∀ k ∈ roster16, ∀ f ∈ (armShape16 k).features, f ∈ k.path.features := by
  decide +kernel

/-- A request's key path has only features of its path. -/
theorem rosterPath_features (p : Path) (s : InlineSpec) :
    ∀ f ∈ (rosterPath p s).features, f ∈ p.features := by
  obtain ⟨l, r⟩ := p
  cases s <;> cases l <;> cases r <;>
    simp [rosterPath, Path.project, Path.meet, Path.reads, InlineSpec.narrow, Path.features] <;>
    split <;> simp

/-- **Checker acceptance**: a valid block's code passes the instruction checker with its path's
features enabled. -/
theorem accepted_checks {p : Path} {s : InlineSpec} (h : s.Valid p) :
    ∀ i ∈ instrs (s.prog p), ∃ f, checkInstr p.features i = .ok f := by
  refine (checks_iff h p.features).mpr fun f hf => ?_
  unfold shapeOf at hf
  cases hn : s.narrow <;> simp only [hn, ite_true, Bool.false_eq_true, ite_false] at hf
  · have hk : key16Of p s ∈ roster16 := (mem_roster16 _).mpr ((legal16_key16Of p hn).trans h.1)
    have hpath : (key16Of p s).path = rosterPath p s := by cases s <;> rfl
    exact rosterPath_features p s f (hpath ▸ features_sub_path.2 _ hk f hf)
  · have hk : keyOf p s ∈ roster := (mem_roster _).mpr ((legal_keyOf p hn).trans h.1)
    have hpath : (keyOf p s).path = rosterPath p s := by cases s <;> rfl
    exact rosterPath_features p s f (hpath ▸ features_sub_path.1 _ hk f hf)

/-- **The first feature instruction's byte offset** in a block's code is its shape's. -/
theorem firstFeatureByte_eq {p : Path} {s : InlineSpec} (h : s.ordersOk = true) :
    byteOffsetOfFirst needsFeature (s.prog p) = (shapeOf p s).firstFeatureByte := by
  rw [prog_eq h]
  exact render_firstFeatureByte _ _ _

/-! ## Roles, clobbers and control flow -/

/-- The register operands a line names. -/
def Line.regs : Line → List Reg
  | .label _ | .dmb _ | .b _ | .bcond .. => []
  | .ldr _ t r | .str _ t r | .ldar _ t r | .ldapr _ t r | .stlr _ t r | .ldx _ _ t r => [t, r]
  | .stx _ _ st t r => [st, t, r]
  | .amo _ _ _ _ x t r => [x, t, r]
  | .cas _ _ _ c n r => [c, n, r]
  | .ldxp _ lo hi r => lo.toList ++ [hi, r]
  | .stxp _ st p r => [st, .lo p, .hi p, r]
  | .casp _ _ c n r => [.lo c, .hi c, .lo n, .hi n, r]
  | .ldp p r | .stp p r => [.lo p, .hi p, r]
  | .mov _ d x | .mvn _ d x | .neg _ d x => [d, x]
  | .alu _ _ d n m => [d, n, m]
  | .cmp _ x y | .ccmp x y => [x, y]
  | .csel d n m => [d, n, m]
  | .cset d | .movFlag d _ | .cbnz d _ => [d]

/-- The register operands a line writes. -/
def Line.writes : Line → List Reg
  | .ldr _ t _ | .ldar _ t _ | .ldapr _ t _ | .ldx _ _ t _ | .amo _ _ _ _ _ t _ | .cas _ _ _ t _ _
  | .stx _ _ t _ _ | .stxp _ t _ _ => [t]
  | .ldxp _ lo hi _ => lo.toList ++ [hi]
  | .casp _ _ c _ _ | .ldp c _ => [.lo c, .hi c]
  | .mov _ d _ | .mvn _ d _ | .neg _ d _ | .alu _ _ d _ _ | .csel d _ _ | .cset d
  | .movFlag d _ => [d]
  | _ => []

/-- The line sets the condition flags. -/
def Line.setsFlags : Line → Bool
  | .cmp .. | .ccmp .. | .alu .adds .. | .alu .subs .. => true
  | _ => false

/-- The line uses the exclusive monitor. -/
def Line.exclusive : Line → Bool
  | .ldx .. | .stx .. | .ldxp .. | .stxp .. => true
  | _ => false

/-- **The role registers** a shape names. -/
def Shape.roles (sh : Shape) : List Reg := sh.flatMap Line.regs

/-- The registers a shape writes. -/
def Shape.writes (sh : Shape) : List Reg := sh.flatMap Line.writes

def Shape.setsFlags (sh : Shape) : Bool := sh.any Line.setsFlags

def Shape.exclusive (sh : Shape) : Bool := sh.any Line.exclusive

/-- The label a branch line targets. -/
def Line.target? : Line → Option Lbl
  | .b l | .bcond _ l | .cbnz _ l => some l
  | _ => none

/-- A branch targets a label defined earlier, given the labels `seen` so far. -/
def backEdgeFrom (seen : List Lbl) : Shape → Bool
  | [] => false
  | .label l :: t => backEdgeFrom (l :: seen) t
  | l :: t =>
    match l.target? with
    | some x => seen.contains x || backEdgeFrom seen t
    | none => backEdgeFrom seen t

/-- **The shape has a back edge**: a branch to a label defined before it. -/
def Shape.backEdge (sh : Shape) : Bool := backEdgeFrom [] sh

/-- The narrow load, store and fence shapes: one access to `A` (or a barrier), naming no other
register. -/
theorem access_shape (w : Width) (o : Order) (f : Option Order) (p : Path) :
    (∃ l, armShape ⟨.load, some w, o, f, p⟩ = [l] ∧ l.regs = [.x .Res, .x .A] ∧
      l.writes = [.x .Res] ∧ l.setsFlags = false ∧ l.exclusive = false) ∧
    (∃ l, armShape ⟨.store, some w, o, f, p⟩ = [l] ∧ l.regs = [.x .V, .x .A] ∧
      l.writes = [] ∧ l.setsFlags = false ∧ l.exclusive = false) ∧
    (armShape ⟨.fence, none, o, f, p⟩).roles = [] ∧
      (armShape ⟨.fence, none, o, f, p⟩).setsFlags = false ∧
      (armShape ⟨.fence, none, o, f, p⟩).exclusive = false := by
  cases o <;> cases h : p.rcpc <;>
    simp [armShape, h, Line.regs, Line.writes, Line.setsFlags, Line.exclusive, Shape.roles,
      Shape.setsFlags, Shape.exclusive]

/-- The simplification set of `roles_clobbers`. -/
local macro "mem_simp" : tactic =>
  `(tactic| (simp only [shapeOf, InlineSpec.narrow, keyOf, key16Of, rosterPath, Path.project,
      Path.meet, Path.reads, armShape, armShape16, rmwOps, rmwOps16, rmwOps16.halves, caspLoop,
      movPair, cmpPair,
      Shape.roles, Shape.writes, Shape.setsFlags, Shape.exclusive, Line.regs, Line.writes,
      Line.setsFlags, Line.exclusive, Option.toList, RoleRegs.get, rolesOf, InlineSpec.roles,
      InlineSpec.inputs, InlineSpec.outputs, InlineSpec.clobbers, InlineSpec.setsFlags,
      InlineSpec.exclusive, Pair.regs, LseOp.of?, LseOp.prep, List.flatMap_cons,
      List.flatMap_nil, List.flatMap_append, List.map_cons, List.map_nil, List.map_append,
      List.cons_append, List.nil_append, List.append_nil, List.any_cons, List.any_nil,
      List.any_append, List.mem_cons, List.mem_append, List.not_mem_nil, ite_true, ite_false,
      Bool.false_eq_true, Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, Bool.and_true,
      Bool.and_false, Bool.not_true, Bool.not_false, Option.isSome, beq_self_eq_true,
      reduceCtorEq, reduceIte, or_false, true_and, and_true] <;> grind))

/-- **The role registers and the clobbers are the shape's**: the registers the block names are
those its shape names, and it writes exactly the registers its shape writes, sets the flags and
uses the exclusive monitor exactly when its shape does (and never clobbers `sp` or the UNKNOWN
bytes).

The monitor here is Kraken's sequential model of it (`MachineData.excl`), not the hardware's. A
block without `excl` in its clobbers keeps the model's monitor; on the hardware that gives only
the relation the section Linux EL0 platform of docs/ASM-aarch64.md states (#178): the model may
hold a reservation the hardware has dropped, and no block promises that a hardware reservation
survives it (the read of an LSE `cas` or `casp` may clear the monitor even when the compare
fails). -/
theorem roles_clobbers (p : Path) (s : InlineSpec) :
    (∀ x, x ∈ s.roles p ↔ x ∈ (shapeOf p s).roles.map (rolesOf s).get) ∧
    (∀ x, x ∈ (s.clobbers p).xregs ↔ x ∈ (shapeOf p s).writes.map (rolesOf s).get) ∧
    (s.clobbers p).nzcv = (shapeOf p s).setsFlags ∧ (s.clobbers p).excl = (shapeOf p s).exclusive ∧
    (s.clobbers p).sp = false ∧ (s.clobbers p).unknown = false := by
  obtain ⟨lse, rcpc⟩ := p
  cases s
  case load w o a d =>
    obtain ⟨⟨l, hl, hr, hw, hf, he⟩, -⟩ :=
      access_shape w o none (rosterPath ⟨lse, rcpc⟩ (.load w o a d))
    simp only [shapeOf, InlineSpec.narrow, keyOf, ite_true, hl, Shape.roles, Shape.writes,
      Shape.setsFlags, Shape.exclusive, List.flatMap_cons, List.flatMap_nil, List.append_nil, hr,
      hw, List.any_cons, List.any_nil, hf, he]
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩ <;>
      simp [RoleRegs.get, rolesOf, InlineSpec.roles, InlineSpec.inputs, InlineSpec.outputs,
        InlineSpec.clobbers] <;> grind
  case store w o a v =>
    obtain ⟨-, ⟨l, hl, hr, hw, hf, he⟩, -⟩ :=
      access_shape w o none (rosterPath ⟨lse, rcpc⟩ (.store w o a v))
    simp only [shapeOf, InlineSpec.narrow, keyOf, ite_true, hl, Shape.roles, Shape.writes,
      Shape.setsFlags, Shape.exclusive, List.flatMap_cons, List.flatMap_nil, List.append_nil, hr,
      hw, List.any_cons, List.any_nil, hf, he]
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩ <;>
      simp [RoleRegs.get, rolesOf, InlineSpec.roles, InlineSpec.inputs, InlineSpec.outputs,
        InlineSpec.clobbers] <;> grind
  case fence o =>
    obtain ⟨-, -, hr, hf, he⟩ := access_shape .b8 o none (rosterPath ⟨lse, rcpc⟩ (.fence o))
    have hw :
        (armShape ⟨.fence, none, o, none, rosterPath ⟨lse, rcpc⟩ (.fence o)⟩).writes = [] := by
      cases o <;> rfl
    simp only [shapeOf, InlineSpec.narrow, keyOf, ite_true, hr, hw, hf, he]
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩ <;> simp [InlineSpec.roles, InlineSpec.inputs,
      InlineSpec.outputs, InlineSpec.clobbers]
  case fetchOp w op o _ _ _ _ _ _ => cases lse <;> cases rcpc <;> cases op <;> mem_simp
  case fetchOp16 op o _ _ _ _ _ _ _ => cases lse <;> cases rcpc <;> cases op <;> mem_simp
  case compareExchange _ weak _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases lse <;> cases rcpc <;> cases weak <;> mem_simp
  case compareExchange16 weak _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases lse <;> cases rcpc <;> cases weak <;> mem_simp
  all_goals cases lse <;> cases rcpc <;> mem_simp

theorem roles_eq (p : Path) (s : InlineSpec) :
    ∀ x, x ∈ s.roles p ↔ x ∈ (shapeOf p s).roles.map (rolesOf s).get :=
  (roles_clobbers p s).1

/-- The clobbers as the shape's; the monitor is Kraken's model of it (see `roles_clobbers`). -/
theorem clobbers_eq (p : Path) (s : InlineSpec) :
    (∀ x, x ∈ (s.clobbers p).xregs ↔ x ∈ (shapeOf p s).writes.map (rolesOf s).get) ∧
    (s.clobbers p).nzcv = (shapeOf p s).setsFlags ∧ (s.clobbers p).excl = (shapeOf p s).exclusive ∧
    (s.clobbers p).sp = false ∧ (s.clobbers p).unknown = false :=
  (roles_clobbers p s).2

end AArch64Asm.Atomic.Mapping
