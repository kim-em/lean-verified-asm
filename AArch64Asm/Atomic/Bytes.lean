/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.CodeStep
public import AArch64Asm.Link.Tls
public import AArch64Asm.Interface

/-!
# Atomics on AArch64: the block's bytes
-/

@[expose] public section

open Kraken (WellFormedLayout Layout Labels)
open Kraken.AArch64
open AArch64Asm.Link (normDir pcOf imageWord)
open AArch64Asm.Decode (SymMap normaliseCore)

namespace AArch64Asm.Atomic.Bytes

/-- The label a local branch of a block targets (`b`, `b.cond`, `cbnz` to a label). -/
def branchLabel? : Directive → Option Kraken.Label
  | .instr ⟨_, .B (.label l)⟩ | .instr ⟨_, .B_cond _ (.label l)⟩
  | .instr ⟨_, .CBNZ _ (.label l)⟩ => some l
  | _ => none

section Fixed
variable {S : SymMap} {pc : Int} {w : Width} {d a x y st : XReg} {q : Bool} {op : AtomicOp}
  {o : AtomicOrder} {rw : RegWidth}

@[simp] theorem normDir_label (l : Kraken.Label) : normDir S pc (.label l) = .label l := rfl
@[simp] theorem normDir_ldrW : normDir S pc (ldrW w d a) = ldrW w d a := by cases w <;> rfl
@[simp] theorem normDir_strW : normDir S pc (strW w d a) = strW w d a := by cases w <;> rfl
@[simp] theorem normDir_ldarW : normDir S pc (ldarW w d a) = ldarW w d a := by cases w <;> rfl
@[simp] theorem normDir_ldaprW : normDir S pc (ldaprW w d a) = ldaprW w d a := by cases w <;> rfl
@[simp] theorem normDir_stlrW : normDir S pc (stlrW w d a) = stlrW w d a := by cases w <;> rfl
@[simp] theorem normDir_ldxW : normDir S pc (ldxW w q d a) = ldxW w q d a := by
  cases w <;> cases q <;> rfl
@[simp] theorem normDir_stxW : normDir S pc (stxW w q st d a) = stxW w q st d a := by
  cases w <;> cases q <;> rfl
@[simp] theorem normDir_lseW : normDir S pc (lseW w op o x d a) = lseW w op o x d a := by
  cases w <;> rfl
@[simp] theorem normDir_casW : normDir S pc (casW w o x y a) = casW w o x y a := by cases w <;> rfl
@[simp] theorem normDir_cmpW : normDir S pc (cmpW w x y) = cmpW w x y := by cases w <;> rfl
@[simp] theorem normDir_movR : normDir S pc (movR rw x y) = movR rw x y := rfl
@[simp] theorem normDir_mvnR : normDir S pc (mvnR rw x y) = mvnR rw x y := rfl
@[simp] theorem normDir_negR : normDir S pc (negR rw x y) = negR rw x y := rfl
@[simp] theorem normDir_movImm0 : normDir S pc (movImm x 0) = movImm x 0 := rfl
@[simp] theorem normDir_movImm1 : normDir S pc (movImm x 1) = movImm x 1 := rfl
@[simp] theorem normDir_csetEq : normDir S pc (csetEq x) = csetEq x := rfl
@[simp] theorem normDir_ldxp {lo : RegOrZr .W64} : normDir S pc (ldxp q lo d a) = ldxp q lo d a := by
  cases q <;> rfl
@[simp] theorem normDir_stxp {p : Pair} : normDir S pc (stxp q st p a) = stxp q st p a := by
  cases q <;> rfl
@[simp] theorem normDir_caspIns {c n : Pair} : normDir S pc (caspIns o c n a) = caspIns o c n a := rfl
@[simp] theorem normDir_ldpP {p : Pair} : normDir S pc (ldpP p a) = ldpP p a := rfl
@[simp] theorem normDir_stpP {p : Pair} : normDir S pc (stpP p a) = stpP p a := rfl
@[simp] theorem normDir_csel {rd rs rt : XReg} :
    normDir S pc (Emit.ins (.CSEL (reg .W64 rd) (reg .W64 rs) (reg .W64 rt) .EQ)) =
      Emit.ins (.CSEL (reg .W64 rd) (reg .W64 rs) (reg .W64 rt) .EQ) := rfl

theorem normDir_fenceProg (o' : Order) : ∀ d ∈ fenceProg o', normDir S pc d = d := by
  cases o' <;> simp [fenceProg] <;> (try and_intros) <;> rfl
theorem normDir_opIns (op' : RmwOp) : ∀ d ∈ opIns w op' x y a, normDir S pc d = d := by
  cases op' <;> cases w <;> simp [opIns] <;> (try and_intros) <;> rfl
theorem normDir_op16 (op' : RmwOp) (t r u : Pair) : ∀ d ∈ op16 op' t r u, normDir S pc d = d := by
  cases op' <;> simp [op16] <;> (try and_intros) <;> rfl
theorem normDir_lseRmw (l : LseOp) (o' : Order) :
    ∀ d ∈ lseRmw w l o' a x y st, normDir S pc d = d := by
  cases l <;> simp [lseRmw]
theorem normDir_cmpP (u v : Pair) : ∀ d ∈ cmpP u v, normDir S pc d = d := by
  simp [cmpP] <;> (try and_intros) <;> rfl
theorem normDir_movP (u v : Pair) : ∀ d ∈ movP u v, normDir S pc d = d := by
  simp [movP]

/-- **The decoder's normal form leaves a block's code alone, but for its branches**: every
directive of every block that is not a branch to a label is its own normal form, at every place
and under every symbol map. -/
theorem normDir_prog (p : Path) (sp : InlineSpec) :
    ∀ d ∈ sp.prog p, branchLabel? d = none → normDir S pc d = d := by
  cases sp <;> simp only [InlineSpec.prog] <;> (repeat' split) <;>
    (try simp only [loadProg, storeProg, swpProg, swapLoop, rmwLoop, casLoop, casLse, load16Loop,
      load16Casp, store16Loop, swap16Loop, swap16Casp, rmw16Loop, rmw16Casp, cas16Loop, cas16Casp,
      List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]) <;>
    (repeat' apply And.intro) <;>
    first
    | (intro _; simp; done)
    | (intro _; (repeat' split) <;> simp; done)
    | (intro h; exfalso; revert h; simp [branchLabel?, cbnzW, bcond, bAlways, Emit.ins]; done)
    | exact fun d hd _ => normDir_fenceProg _ d hd
    | exact fun d hd _ => normDir_opIns _ d hd
    | exact fun d hd _ => normDir_op16 _ _ _ _ d hd
    | exact fun d hd _ => normDir_lseRmw _ _ d hd
    | exact fun d hd _ => normDir_cmpP _ _ d hd
    | exact fun d hd _ => normDir_movP _ _ d hd

end Fixed

/-! ## Branches -/

/-- The directive with its branch target replaced by `t` (`b`, `b.cond`, `cbnz`); any other
directive unchanged. -/
def withTarget : Directive → ConstExpr → Directive
  | .instr ⟨_, .B _⟩, t => .instr ⟨.W64, .B t⟩
  | .instr ⟨_, .B_cond c _⟩, t => .instr ⟨.W64, .B_cond c t⟩
  | .instr ⟨w, .CBNZ r _⟩, t => .instr ⟨w, .CBNZ r t⟩
  | d, _ => d

/-- The PC-relative displacement from `a` to `b`, as the decoded branch holds it. -/
def disp (a b : Int) : ConstExpr := .int64 (Int64.ofInt b - Int64.ofInt a)

theorem ofInt_bmod (v : Int) : Int64.ofInt (Int.bmod v (2 ^ 64)) = Int64.ofInt v := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_ofInt]
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_ofInt]

/-- **A local branch, decoded**: the normal form of a branch to `l`, at `pc`, under a symbol map
that puts `l` at `x` for the branch's kind, is the branch by the displacement `x - pc`. -/
theorem normDir_branch {S : SymMap} {pc x : Int} {d : Directive} {l : Kraken.Label}
    (h : branchLabel? d = some l) (hS : ∀ k, S k l = some x) :
    normDir S pc d = withTarget d (disp pc x) := by
  unfold branchLabel? at h
  split at h <;> cases h <;>
    simp [normDir, normaliseCore, Decode.normaliseBranch, Decode.target, Encode.relTarget,
      Encode.Value.ofConstExpr, Encode.lin, hS, Encode.RelocKind.value, Encode.RelocKind.pcrel,
      Decode.imm, withTarget, disp] <;>
    rw [ofInt_bmod] <;> simp

/-- A branch by `disp` from `a` reaches `b`. -/
theorem add_disp (a b : Int64) : a + (Int64.ofInt b.toInt - Int64.ofInt a.toInt) = b := by
  simp only [Int64.ofInt_toInt]
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_add, Int64.toBitVec_sub]
  bv_omega

/-- **A branch by a displacement behaves as the branch to its label** when the displacement
reaches the label's address from the branch's own address. -/
theorem interp_withTarget {L : Labels} {R : SymbolResolver} {d : Directive} {l : Kraken.Label}
    (h : branchLabel? d = some l) {v : Int64} {q : Std.Rco Int64}
    (ha : q.lower + v = @Kraken.Labels.label! L l) (s : MachineData)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Directive.interp L R (withTarget d (.int64 v)) s q next jmp =
      @Directive.interp L R d s q next jmp := by
  unfold branchLabel? at h
  split at h <;> cases h <;>
    simp only [withTarget, Directive.interp, Instr.interp, Operation.interp,
      ConstExpr.evalBranchTarget, ha] <;> rfl

/-! ## Runs transfer between programs with the same layout -/

section Transfer

variable {p q : Kraken.AArch64.Program}

/-- Two programs of the same length laid out with the same directive sizes and start have the
same directive addresses. -/
theorem addrOf_eq [lp : Layout p] [lq : Layout q] (hlen : q.length = p.length)
    (hsize : ∀ k, lq.size k = lp.size k) (hstart : lq.start = lp.start) (k : Nat) :
    q.toExecutable.addrOf k = p.toExecutable.addrOf k := by
  have hm : q.toExecutable.program.map (·.size) = p.toExecutable.program.map (·.size) := by
    apply List.ext_getElem? ; intro i
    simp [Kraken.Layout.apply, List.getElem?_mapIdx]
    rcases Nat.lt_or_ge i p.length with h | h
    · simp [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (hlen ▸ h), hsize]
    · simp [List.getElem?_eq_none h, List.getElem?_eq_none (hlen ▸ h : q.length ≤ i)]
  simp only [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore]
  rw [show q.toExecutable.startAddr = p.toExecutable.startAddr from hstart]
  congr 3
  rw [List.map_take, List.map_take, hm]

/-- **Runs transfer** from `p` to `q`, of the same length and laid out alike, when each
directive of `q` behaves at its place as the directive of `p` there (`hI`, each under its own
program's labels): every run of `p` linked against `R` is one of `q`. -/
theorem eventually_transfer (R : SymbolResolver) [lp : WellFormedLayout p]
    [lq : WellFormedLayout q] (hlen : q.length = p.length) (hsize : ∀ k, lq.size k = lp.size k)
    (hstart : lq.start = lp.start)
    (hI : ∀ k (hk : k < p.length) (s : MachineData) (next : MachineData → Effects)
      (jmp : Int64 → MachineData → Effects),
      @Directive.interp q.toExecutable.labels R (q[k]'(hlen ▸ hk)) s
          ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf k + .ofNat (lp.size k)⟩ next jmp =
        @Directive.interp p.toExecutable.labels R p[k] s
          ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf k + .ofNat (lp.size k)⟩ next jmp)
    {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (step1 (Executable.withResolver p.toExecutable R)) post init) :
    Eventually (step1 (Executable.withResolver q.toExecutable R)) post init := by
  have hA := addrOf_eq (lp := lp.toLayout) (lq := lq.toLayout) hlen hsize hstart
  induction h with
  | done s hp => exact .done s hp
  | step s mid hstep _ ih =>
    refine .step s mid ?_ ih
    dsimp only [step1, Executable.step] at hstep ⊢
    rw [Executable.labels_withResolver, Executable.directivesAtAddress_withResolver,
      Executable.resolver_withResolver] at hstep ⊢
    by_cases hpos : ∃ k, ∃ hk : k < p.length, p.toExecutable.addrOf k = s.pc ∧ 0 < lp.size k
    · obtain ⟨k, hk, ha, hz⟩ := hpos
      have hkq : k < q.length := hlen ▸ hk
      have hzq : 0 < lq.size k := (hsize k).symm ▸ hz
      have hp : Kraken.ZeroSizePrefix
          ((List.toExecutable p).directivesAtAddress ((List.toExecutable p).addrOf k))
          [{ directive := p[k], size := lp.size k }] :=
        Kraken.Program.directivesAtAddress_addrOf p (List.getElem?_eq_getElem hk) hz
      have hq : Kraken.ZeroSizePrefix
          ((List.toExecutable q).directivesAtAddress ((List.toExecutable q).addrOf k))
          [{ directive := q[k], size := lq.size k }] :=
        Kraken.Program.directivesAtAddress_addrOf q (List.getElem?_eq_getElem hkq) hzq
      rw [hA k] at hq
      rw [← ha] at hstep ⊢
      letI := p.toExecutable.labels
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hp] at hstep
      letI := q.toExecutable.labels
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hq]
      simp only [Directives.interp] at hstep ⊢
      rw [hsize k, hI k hk]
      exact hstep
    · have hzp : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress s.pc) [] :=
        ⟨p.toExecutable.directivesAtAddress s.pc, (List.append_nil _).symm, fun c hc => by
          obtain ⟨i, rfl, hi⟩ := Kraken.Program.mem_directivesAtAddress p hc
          exact Nat.eq_zero_of_not_pos fun h => hpos ⟨i, i.isLt, hi, h⟩⟩
      have hzq : Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress s.pc) [] :=
        ⟨q.toExecutable.directivesAtAddress s.pc, (List.append_nil _).symm, fun c hc => by
          obtain ⟨i, rfl, hi⟩ := Kraken.Program.mem_directivesAtAddress q hc
          have hi' : i.val < p.length := hlen ▸ i.isLt
          show lq.size i = 0
          rw [hsize]
          exact Nat.eq_zero_of_not_pos fun h => hpos ⟨i, hi', (hA i).symm.trans hi, h⟩⟩
      letI := p.toExecutable.labels
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hzp] at hstep
      letI := q.toExecutable.labels
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hzq]
      exact hstep

end Transfer

end AArch64Asm.Atomic.Bytes
