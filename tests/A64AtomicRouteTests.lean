/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Mapping
import AArch64Asm.Atomic.Route

/-!
# Selection fixtures of the AArch64 atomics

Theorems, checked at build time (`lake build A64AtomicRouteTests`), that keep the review findings
of the first 20.20a harness that were about instruction selection (milestone 20, step 20.20a),
stated on the shape table (`AArch64Asm.Atomic.Mapping`) and, through `prog_eq`, on the code:

* a seq_cst load on `rcpc` is `ldar` and needs no feature;
* `fetch_and` on `lse` is `mvn` then `ldclr`, its first feature instruction at byte 4;
* `fetch_nand` on `lse` needs no feature;
* an acquire `ldadd` whose result is unused still writes a real register;
* a compare-exchange's mismatch write-back is a `str` (`stp` at 16 bytes) through `E`, never
  through `A`, reached by a mismatch and skipped by a success;
* a failed store-exclusive of a compare-exchange retries (strong) or fails (weak), pinned by
  the `cbnz St` target;
* a mistagged access fails `rolesOk`, and a branch in a `casp` loop's update fails
  `feedsRetry`;
* a mutated row fails its independent specification: an extra plain `ldp` or `stp` through
  `A` (even inside a `casp` loop, before its back edge), the retry `b.ne R` as `b.eq R`, an LSE
  `ldset` as `ldeor`, or an access at another width;
* the weak exclusive compare-exchange has no back edge (the strong one has);
* the 16-byte LSE exchange (`swap16Casp`) has a back edge;
* a request on `lse+rcpc` is keyed at `lse` for an exchange and at `rcpc` for a load;
* the route (`AArch64Asm.Atomic.Route`): the weak exclusive compare-exchange's contract is
  `Verified`, `fetch_nand`'s on `lse` and the strong exclusive compare-exchange's are
  `Progressing`, an exchange on `lse+rcpc` is `Verified`, the 16-byte LSE exchange is `Verified`
  though its shape has a back edge, the weak 16-byte compare-exchange without `lse` is
  `Progressing`, and each contract's own precondition
  holds of the canonical state, through `hpre` (so the premises the route's contracts take are
  satisfiable on concrete blocks, not only by `pre_sat`).

Every one quantifies over the registers, labels, widths and orders it does not fix.
-/

open VerifiedAsm VerifiedAsm.Atomic AArch64Asm AArch64Asm.Atomic AArch64Asm.Atomic.Mapping
open Kraken.AArch64

namespace A64AtomicRouteTests

/-- A seq_cst load on `rcpc` is `ldar`, so it needs no feature. -/
theorem seqCst_rcpc_ldar (w : Width) (a d : XReg) :
    shapeOf { rcpc := true } (.load w .seqCst a d) = [.ldar w (.x .Res) (.x .A)] ∧
      (shapeOf { rcpc := true } (.load w .seqCst a d)).features = [] :=
  ⟨rfl, rfl⟩

/-- `fetch_and` on `lse` is `mvn` into `tmp`, then `ldclr`, whose byte offset is 4. -/
theorem fetchAnd_lse (w : Width) (o : Order) (a src res tmp st : XReg) (r : Kraken.Label) :
    shapeOf { lse := true } (.fetchOp w .and o a src res tmp st r) =
      [.mvn (rw w) (.x .Tmp) (.x .V),
        .amo w .CLR (loadHalf o) (storeHalf o) (.x .Tmp) (.x .Res) (.x .A)] ∧
      byteOffsetOfFirst needsFeature ((InlineSpec.fetchOp w .and o a src res tmp st r).prog
        { lse := true }) = some 4 :=
  ⟨rfl, by rw [firstFeatureByte_eq rfl]; rfl⟩

/-- `fetch_nand` on `lse` is the exclusive loop, which needs no feature. -/
theorem fetchNand_lse (w : Width) (o : Order) (a src res tmp st : XReg) (r : Kraken.Label) :
    (shapeOf { lse := true } (.fetchOp w .nand o a src res tmp st r)).features = [] ∧
      byteOffsetOfFirst needsFeature ((InlineSpec.fetchOp w .nand o a src res tmp st r).prog
        { lse := true }) = none :=
  ⟨rfl, by rw [firstFeatureByte_eq rfl]; rfl⟩

/-- An acquire `ldadd` writes the request's `res`, a real register, even when the caller
discards the result. -/
theorem acquire_ldadd_real (a src res tmp st : XReg) (r : Kraken.Label) :
    (InlineSpec.fetchOp .b8 .add .acquire a src res tmp st r).prog { lse := true } =
      [Emit.ins (.ATOMIC .ADD .acquire (reg .W64 src) (reg .W64 res) (baseOf a))] :=
  rfl

/-- `pat` occurs in `sh` as consecutive lines. -/
def occurs (pat : Shape) : Shape → Bool
  | [] => pat.isEmpty
  | l :: t => pat.isPrefixOf (l :: t) || occurs pat t

/-- **Every compare-exchange stores the observed value back through `E` on a mismatch, and only
then**: the write-back is a `str` through `E` (never through `A`) that a mismatch reaches and a
success skips. On `lse`, the compare is followed by `cset`, `b.eq` past the write-back, the
write-back and the exit label. On the baseline, a mismatch takes `b.ne` to the failure label,
which the write-back follows, and the success path branches to the exit before it; a failed
store-exclusive (`cbnz St`) retries from the loop head `R` (strong) or takes the failure label
`F` (weak). A `b.eq` → `b.ne` mutant of either fails, and so does retargeting `cbnz St`. -/
theorem cas_writeback_E : ∀ k ∈ roster, k.op.isCas = true →
    (armShape k).all (fun | .str _ _ b => b == .x .E | _ => true) = true ∧
    let w := k.width.getD .b8
    if k.path.lse then
      occurs [.cmp w (.x .Obs) (.x .Exp), .cset (.x .Res), .bcond .EQ .Z,
        .str w (.x .Obs) (.x .E), .label .Z] (armShape k) = true
    else
      occurs [.ldr w (.x .Exp) (.x .E), .label .R] (armShape k) = true ∧
      occurs [.cmp w (.x .Obs) (.x .Exp), .bcond .NE .F] (armShape k) = true ∧
      occurs [.cbnz (.x .St) (if k.op = .casWeak then .F else .R), .movFlag (.x .Res) true,
        .b .Z, .label .F, .str w (.x .Obs) (.x .E), .movFlag (.x .Res) false, .label .Z]
        (armShape k) = true := by
  decide +kernel

/-- The same at 16 bytes: the observed pair is stored back through `E` (`stp`) after `b.eq`
past it, the flags those of the pair compare (`cbnz` sets none). On the baseline a failed
`stxp` (`cbnz St`) retries from the loop head `R`, so retargeting it fails. -/
theorem cas16_writeback_E : ∀ k ∈ roster16, k.op = .casStrong ∨ k.op = .casWeak →
    (armShape16 k).all (fun | .stp _ b => b == .x .E | _ => true) = true ∧
    occurs (cmpPair .Obs .Exp) (armShape16 k) = true ∧
    occurs [.cset (.x .Res), .bcond .EQ .Z, .stp .Obs (.x .E), .label .Z] (armShape16 k) = true ∧
    (armShape16 k).all (fun l => l.setsFlags == false ||
      (cmpPair .Obs .Exp).contains l) = true ∧
    (k.path.lse = false →
      occurs [.ldp .Exp (.x .E), .label .R] (armShape16 k) = true ∧
      occurs [.cbnz (.x .St) .R, .cset (.x .Res), .bcond .EQ .Z, .stp .Obs (.x .E), .label .Z]
        (armShape16 k) = true) := by
  decide +kernel

/-- The weak exclusive compare-exchange has no back edge: a failed store-exclusive exits. The
strong one retries. -/
theorem weak_no_backEdge : ∀ k ∈ roster, k.op.isCas = true → k.path.lse = false →
    (armShape k).backEdge = (k.op == .casStrong) := by
  decide +kernel

/-- The 16-byte LSE exchange retries its `casp` until the guess was current. -/
theorem swap16Casp_backEdge :
    ∀ k ∈ roster16, k.op = .exchange → k.path.lse = true → (armShape16 k).backEdge = true := by
  decide +kernel

/-- **Mutated rows fail the specification** (`spec_eq`): each mutation of a row makes it differ
from the row's independent specification, while the unmutated rows equal it. The mutations: an
`ldp` from the object appended to the 16-byte LSE acquire load; an `stp` to the object inserted
before the back edge of the 16-byte LSE seq_cst store's `casp` loop; an `ldp` guess prepended to
a row with no loop; that loop's retry `b.ne R` turned into `b.eq R`; a 4-byte LSE `fetch_or`'s
`ldset` turned into `ldeor`; and the same `ldset` at 8 bytes. -/
theorem mutants_fail_spec :
    let ld : Key16 := ⟨.load, .acquire, none, { lse := true }⟩
    let st : Key16 := ⟨.store, .seqCst, none, { lse := true }⟩
    let fo : Key := ⟨.fetch .or, some .b4, .acqRel, none, { lse := true }⟩
    let a := loadHalf .acqRel
    let r := storeHalf .acqRel
    armShape16 ld = (spec16 ld).map (·.1) ∧
    armShape16 ld ++ [Line.ldp .Res (.x .A)] ≠ (spec16 ld).map (·.1) ∧
    Line.ldp .Res (.x .A) :: armShape16 ld ≠ (spec16 ld).map (·.1) ∧
    armShape16 st = (spec16 st).map (·.1) ∧
    (armShape16 st).dropLast ++ [Line.stp .V (.x .A), Line.bcond .NE .R] ≠
      (spec16 st).map (·.1) ∧
    (armShape16 st).dropLast ++ [Line.bcond .EQ .R] ≠ (spec16 st).map (·.1) ∧
    armShape fo = [Line.amo .b4 .SET a r (.x .V) (.x .Res) (.x .A)] ∧
    armShape fo = (spec fo).map (·.1) ∧
    [Line.amo .b4 .EOR a r (.x .V) (.x .Res) (.x .A)] ≠ (spec fo).map (·.1) ∧
    [Line.amo .b8 .SET a r (.x .V) (.x .Res) (.x .A)] ≠ (spec fo).map (·.1) := by
  decide +kernel

/-- **The corollaries' predicates reject mistagged and branching rows**: tagging the sole `swp`
of a relaxed LSE exchange as a slot read fails `rolesOk` (`tagOk`: a slot read is an `ldr` or
`ldp` through `E`), and a `b R` inserted before the seq_cst store's `casp` fails `feedsRetry`
(the update must be straight-line arithmetic), while the unmutated rows pass. -/
theorem predicate_mutants :
    let ex : Key := ⟨.exchange, some .b8, .relaxed, none, { lse := true }⟩
    let st : Key16 := ⟨.store, .seqCst, none, { lse := true }⟩
    let sh := (spec16 st).map (·.1)
    rolesOk false (spec ex) = true ∧
    rolesOk false ((spec ex).map fun x => (x.1, some .slot)) = false ∧
    feedsRetry sh = true ∧
    feedsRetry (sh.take (sh.length - 4) ++ [Line.b .R] ++ sh.drop (sh.length - 4)) = false := by
  decide +kernel

/-- On `lse+rcpc`, an exchange is keyed at `lse` and a load at `rcpc`. -/
theorem lseRcpc_keys (w : Width) (o : Order) (a src res st : XReg) (r : Kraken.Label) :
    (keyOf { lse := true, rcpc := true } (.exchange w o a src res st r)).path = { lse := true } ∧
      (keyOf { lse := true, rcpc := true } (.load w o a res)).path = { rcpc := true } :=
  ⟨rfl, rfl⟩

/-! ## The route -/

/-- The block of a request on a path, when it is valid. -/
def nb (p : Path) (s : InlineSpec) (hv : s.Valid p) : InlineBlock := ⟨p, s, hv⟩

def casWeakB := nb {} (.compareExchange .b4 true .seqCst .acquire .X0 .X1 .X2 .X3 .X4 .X5 .X6
  ".Lr" ".Lf" ".Ld") (by decide +kernel)
def casStrongB := nb {} (.compareExchange .b4 false .seqCst .acquire .X0 .X1 .X2 .X3 .X4 .X5 .X6
  ".Lr" ".Lf" ".Ld") (by decide +kernel)
def nandB := nb { lse := true } (.fetchOp .b1 .nand .relaxed .X0 .X1 .X2 .X3 .X4 ".Lr")
  (by decide +kernel)
def exchangeB := nb { lse := true, rcpc := true } (.exchange .b8 .acqRel .X0 .X1 .X2 .X3 ".Lr")
  (by decide +kernel)
def exchange16B := nb { lse := true } (.exchange16 .seqCst .X1 ⟨.X2, .X3⟩ ⟨.X4, .X5⟩ ⟨.X6, .X7⟩
  .X8 ".Lr") (by decide +kernel)
def cas16B := nb {} (.compareExchange16 true .seqCst .acquire .X0 .X1 ⟨.X2, .X3⟩ ⟨.X4, .X5⟩
  ⟨.X6, .X7⟩ ⟨.X8, .X9⟩ .X10 .X11 ".Lr" ".Ld") (by decide +kernel)

section

variable [PACFunction]

-- The proof kinds.
example : casWeakB.contract.isProgressing = false := rfl
example : casStrongB.contract.isProgressing = true := rfl
example : nandB.contract.isProgressing = true := rfl
example : exchangeB.contract.isProgressing = false := rfl
-- The 16-byte LSE exchange is a guess row: `Verified`, though its `casp` loop branches back.
example : exchange16B.contract.isProgressing = false ∧
    (shapeOf exchange16B.path exchange16B.spec).backEdge = true := ⟨rfl, by decide +kernel⟩
-- The weak 16-byte compare-exchange without `lse` is the exclusive pair loop: `Progressing`.
example : cas16B.contract.isProgressing = true := rfl

/-- The weak compare-exchange's contract's own precondition holds of the canonical state. -/
theorem casWeak_pre :
    match casWeakB.contract with
    | .verified V .. => ∀ l, V.pre l ⟨0, 0, Std.ExtHashMap.emp⟩ (casState .W32 .X0 .X1 0 0)
    | .progressing .. => False :=
  fun _ => casHolds_sat .W32 (by decide) 0 0

/-- The strong exclusive compare-exchange's `Progressing` contract's own precondition holds of
the canonical state. -/
theorem casStrong_pre :
    match casStrongB.contract with
    | .verified .. => False
    | .progressing P .. => ∀ l, P.pre l ⟨0, 0, Std.ExtHashMap.emp⟩ (casState .W32 .X0 .X1 0 0) :=
  fun _ => casHolds_sat .W32 (by decide) 0 0

/-- `fetch_nand`'s `Progressing` contract's own precondition holds of the canonical state. -/
theorem nand_pre :
    match nandB.contract with
    | .verified .. => False
    | .progressing P .. => ∀ l, P.pre l ⟨0, Std.ExtHashMap.emp⟩ (cellState .W8 .X0 0) :=
  fun _ => holdsX_sat .W8 .X0 0

/-- The 16-byte LSE exchange's `Verified` contract's own precondition holds of the canonical
state. -/
theorem exchange16_pre :
    match exchange16B.contract with
    | .verified V .. => ∀ l, V.pre l ⟨0, Std.ExtHashMap.emp⟩ (cellState .W128 .X1 0)
    | .progressing .. => False :=
  fun _ => holdsX_sat .W128 .X1 0

/-- The weak 16-byte compare-exchange's `Progressing` contract's own precondition holds of the
canonical state. -/
theorem cas16_pre :
    match cas16B.contract with
    | .verified .. => False
    | .progressing P .. =>
      ∀ l, P.pre l ⟨0, 0, Std.ExtHashMap.emp⟩ (casState .W128 .X0 .X1 0 0) :=
  fun _ => casHolds_sat .W128 (by decide) 0 0

end

end A64AtomicRouteTests
