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

* **Selection** (`shape_eq`, `shape16_eq`): every request whose orders C11 allows has the code
  of its key's shape, for all registers and labels. So every instruction, its operand
  preparation, the base each access uses and every branch with its target is the table's.
* **Corollaries** stated from the table alone: `sc_load_ldar`, `nand_loop`, `lse_dst_real`,
  `fence_domain`, `acq_rel_bits`.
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
  /-- `mov wd, #k` -/
  | movk (d : Reg) (k : Nat)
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
    | _ => [.ldar w (.x .Res) (.x .A)]
  | .store, some w =>
    match k.order with
    | .relaxed => [.str w (.x .V) (.x .A)]
    | _ => [.stlr w (.x .V) (.x .A)]
  | .exchange, some w =>
    if k.path.lse then [.amo w .SWP a r (.x .V) (.x .Res) (.x .A)]
    else [.label .R, .ldx w a (.x .Res) (.x .A), .stx w r (.x .St) (.x .V) (.x .A), .cbnz (.x .St) .R]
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
      [.ldr w (.x .Exp) (.x .E), .mov (rw w) (.x .Obs) (.x .Exp), .cas w a r (.x .Obs) (.x .D) (.x .A),
        .cmp w (.x .Obs) (.x .Exp), .cset (.x .Res), .bcond .EQ .Z, .str w (.x .Obs) (.x .E),
        .label .Z]
    else
      [.ldr w (.x .Exp) (.x .E), .label .R, .ldx w a (.x .Obs) (.x .A), .cmp w (.x .Obs) (.x .Exp),
        .bcond .NE .F, .stx w r (.x .St) (.x .D) (.x .A),
        .cbnz (.x .St) (if k.op = .casWeak then .F else .R), .movk (.x .Res) 1, .b .Z,
        .label .F, .str w (.x .Obs) (.x .E), .movk (.x .Res) 0, .label .Z]

/-- The 16-byte update `Tmp := Res op V`. -/
def rmwOps16 : RmwOp → Shape
  | .add => [.alu .adds .W64 (.lo .Tmp) (.lo .Res) (.lo .V), .alu .adc .W64 (.hi .Tmp) (.hi .Res) (.hi .V)]
  | .sub => [.alu .subs .W64 (.lo .Tmp) (.lo .Res) (.lo .V), .alu .sbc .W64 (.hi .Tmp) (.hi .Res) (.hi .V)]
  | .and => [.alu .and .W64 (.lo .Tmp) (.lo .Res) (.lo .V), .alu .and .W64 (.hi .Tmp) (.hi .Res) (.hi .V)]
  | .or => [.alu .orr .W64 (.lo .Tmp) (.lo .Res) (.lo .V), .alu .orr .W64 (.hi .Tmp) (.hi .Res) (.hi .V)]
  | .xor => [.alu .eor .W64 (.lo .Tmp) (.lo .Res) (.lo .V), .alu .eor .W64 (.hi .Tmp) (.hi .Res) (.hi .V)]
  | .nand =>
    [.alu .and .W64 (.lo .Tmp) (.lo .Res) (.lo .V), .alu .and .W64 (.hi .Tmp) (.hi .Res) (.hi .V),
      .mvn .W64 (.lo .Tmp) (.lo .Tmp), .mvn .W64 (.hi .Tmp) (.hi .Tmp)]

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
    else [.label .R, .ldxp a (some (.lo .Res)) (.hi .Res) (.x .A), .stxp false (.x .St) .Res (.x .A),
      .cbnz (.x .St) .R]
  | .store =>
    if k.path.lse then caspLoop a r .Obs .V []
    else [.label .R, .ldxp a none (.hi .Obs) (.x .A), .stxp r (.x .St) .V (.x .A), .cbnz (.x .St) .R]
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
      [.ldp .Exp (.x .E)] ++ movPair .Obs .Exp ++ [.casp a r .Obs .D (.x .A)] ++ cmpPair .Obs .Exp ++
        [.cset (.x .Res), .bcond .EQ .Z, .stp .Obs (.x .E), .label .Z]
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
    | .b1 => ins (.ATOMICB op (sfx a r) (reg .W32 (ρ.get s)) (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
    | .b2 => ins (.ATOMICH op (sfx a r) (reg .W32 (ρ.get s)) (reg .W32 (ρ.get t)) (baseOf (ρ.get b)))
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
  | .movk d k => ins (.MOVZ (reg .W32 (ρ.get d)) (.int64 (.ofNat k)) .LSL0)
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
  | .compareExchange16 _ _ _ _ _ _ _ _ _ _ _ retry done => fun | .R => retry | .F => done | .Z => done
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

/-- **The ordering bits** of every access to the object (`A`) are the order's load and store
halves as `Code.lean` reads them (`acq`, `rel`), a compare-exchange's from its success order; a
16-byte load's accesses have no release half. -/
theorem acq_rel_bits :
    (∀ k ∈ roster, ∀ l ∈ armShape k, l.base? = some (.x .A) →
      (l.acqBit = none ∨ l.acqBit = some (acq k.order)) ∧
        (l.relBit = none ∨ l.relBit = some (rel k.order))) ∧
    (∀ k ∈ roster16, ∀ l ∈ armShape16 k, l.base? = some (.x .A) →
      (l.acqBit = none ∨ l.acqBit = some (acq k.order)) ∧
        (l.relBit = none ∨ l.relBit = some (rel k.order && k.op != .load))) := by
  decide +kernel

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
  | .instr ⟨_, .CAS ..⟩ | .instr ⟨_, .CASB ..⟩ | .instr ⟨_, .CASH ..⟩ | .instr ⟨_, .CASP ..⟩ => false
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

end AArch64Asm.Atomic.Mapping
