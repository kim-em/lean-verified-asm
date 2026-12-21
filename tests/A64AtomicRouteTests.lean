/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Mapping

/-!
# Selection fixtures of the AArch64 atomics

Theorems, checked at build time (`lake build A64AtomicRouteTests`), that keep the review findings
of the first 20.20a harness that were about instruction selection (milestone 20, step 20.20a),
stated on the shape table (`AArch64Asm.Atomic.Mapping`) and, through `prog_eq`, on the code:

* a seq_cst load on `rcpc` is `ldar` and needs no feature;
* `fetch_and` on `lse` is `mvn` then `ldclr`, its first feature instruction at byte 4;
* `fetch_nand` on `lse` needs no feature;
* an acquire `ldadd` whose result is unused still writes a real register;
* a compare-exchange's mismatch write-back is a `str` through `E`, never through `A`;
* the weak exclusive compare-exchange has no back edge (the strong one has);
* the 16-byte LSE exchange (`swap16Casp`) has a back edge;
* a request on `lse+rcpc` is keyed at `lse` for an exchange and at `rcpc` for a load.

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

/-- Every compare-exchange stores the observed value back through `E`, and stores nothing
through `A` with a plain `str`. -/
theorem cas_writeback_E : ∀ k ∈ roster, k.op.isCas = true →
    (armShape k).contains (.str (k.width.getD .b8) (.x .Obs) (.x .E)) = true ∧
      (armShape k).all (fun | .str _ _ b => b == .x .E | _ => true) = true := by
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

/-- On `lse+rcpc`, an exchange is keyed at `lse` and a load at `rcpc`. -/
theorem lseRcpc_keys (w : Width) (o : Order) (a src res st : XReg) (r : Kraken.Label) :
    (keyOf { lse := true, rcpc := true } (.exchange w o a src res st r)).path = { lse := true } ∧
      (keyOf { lse := true, rcpc := true } (.load w o a res)).path = { rcpc := true } :=
  ⟨rfl, rfl⟩

end A64AtomicRouteTests
