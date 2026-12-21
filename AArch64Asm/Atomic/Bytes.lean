/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.CodeStep
public import AArch64Asm.Link.Tls
public import VerifiedAsm.Progressing

/-!
# Atomics on AArch64: the block's bytes

The contracts of the atomic blocks (`AArch64Asm.Atomic.CodeStep` and the specs built on it) are
about Kraken's program `b.prog`, with label operands, run at an arbitrary well-formed layout.
This file relates that program to the bytes a link image holds for it, on the pattern of
`Link/Tls.lean` (step 20.12): the block sits at index `i` of an arbitrary link unit `W`, the
image's bytes are an arbitrary `img`, and the premise is that they match.

* `ImageMatchL S img W i c`: `Link.ImageMatch` extended to code with labels. Each label of `c`
  is the label `W` holds at its place; each instruction encodes, its fragment resolves under the
  symbol map `S` at its place `pcOf W (i + j)` to the image's 4-byte word there
  (`imageWord img`), and `W` holds that word's decode.
* `LabelsAt S W i c`, the resolution premise: `S` resolves each label the block defines to its
  place in `W`, under the branch relocation kinds `.jump26` and `.condbr19`
  (`BranchResolves`). The block is resolver-free and closed, so these are its only references;
  nothing is assumed of any other kind or symbol.
* `Link.A64Layout W`: every instruction of the unit 4 bytes, at a multiple of 4, as for the TLS
  image theorem. `ImageMatchL` reads 4 bytes at each instruction; this makes the layout the
  contract runs under step by 4 too.
* `block_resolved`: `W` holds the block decoded, `normDir` of each directive at its place.
  `normDir_prog` proves every non-branch directive of every block its own normal form.
* `block_labels`: each label of the block has its place in `W` as its address under `W`'s
  labels.
* `block_branch`: each branch of the block holds in `W` with the displacement from its place to
  its target's (`normDir_branch`).
* `block_runs`, the execution bridge, and `block_runs_verified` for a `Verified` contract:
  a terminating specification (`Kraken.FragmentSpec`) the block meets at every layout, and so a
  `Verified` contract with its clobbers, holds of `W`'s decoded instructions, in the unit
  `before ++ (code ++ rest)`, linked against any resolver (`Link.RunsAt`), at the layout
  `code`'s place induces on the block. That layout gives the block's directive `k` the address
  the unit has at its directive `before.length + k` (a directive index, not a byte address:
  after a one-instruction prefix, block directive 0 is unit directive 1, at PC 4), and is
  AArch64's (`Link.A64Layout`).

* `block_runs_progressing`, the bridge for raw runs: a `Progressing` contract (the retrying
  blocks' kind: `exchangeP`, `fetchOpP`, `compareExchangeP`) whose code is the block's holds of
  `W`'s decoded instructions, at the same layout: from the block's place, the raw runs linked
  against every resolver meeting the contract's requirement are safe (no rejection, the
  invariant, and at the first stop the postcondition and the clobbers) and live under its
  finite-failure rely (`ProgressingAt`). The effect trees of `p` and `q` are equal at each
  address (`eff_transfer`), so a guarantee of `p`'s raw runs is one of `q`'s
  (`guarantee_normal`, by `Guarantee.transfer`), and `Guarantee.lift` places it in the unit
  (`progressing_unit`).

`AArch64Asm.Atomic.Checked` discharges the three premises for a block in a checked program.

The bridge goes through `IsNormal S p q` (`q` is `p` decoded, directive by directive): the
layout `q` induces on `p` is well formed (`inducedWF`), gives `p` `q`'s labels
(`labels_induced`), and each directive of `q` behaves at its address as `p`'s does
(`interp_normal`). `eventually_transfer` then carries a run of `p` to one of `q`
(`runs_normal`), and `Link.RunsAt.of_fragment` places it in the unit (`runs_unit`). `runs_at`
and `progressing_at` state both bridges at an index of any unit (`split_unit`).

The statements are about the modelled bytes: the encoder's fragments, resolved. AArch64 has no
direct object writer until milestone 22; that GNU `as` produces the same bytes from the printed
text is the encoding oracle's empirical claim (step 20.6).
-/

@[expose] public section

open Kraken (WellFormedLayout Layout Labels)
open Kraken.AArch64
open AArch64Asm.Link (normDir pcOf imageWord)
open AArch64Asm.Decode (SymMap normaliseCore)
open VerifiedAsm (Guarantee ProgressingAt Progressing Embeds Sub)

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
@[simp] theorem normDir_ldxp {lo : RegOrZr .W64} :
    normDir S pc (ldxp q lo d a) = ldxp q lo d a := by
  cases q <;> rfl
@[simp] theorem normDir_stxp {p : Pair} : normDir S pc (stxp q st p a) = stxp q st p a := by
  cases q <;> rfl
@[simp] theorem normDir_caspIns {c n : Pair} :
    normDir S pc (caspIns o c n a) = caspIns o c n a := rfl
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

/-- `S` resolves `l` to `x` under the relocation kinds of a block's branches: `.jump26` (`b`)
and `.condbr19` (`b.cond`, `cbnz`). Other kinds (a GOT slot, say) are unconstrained. -/
def BranchResolves (S : SymMap) (l : Kraken.Label) (x : Int) : Prop :=
  S .jump26 l = some x ∧ S .condbr19 l = some x

/-- **A local branch, decoded**: the normal form of a branch to `l`, at `pc`, under a symbol map
that puts `l` at `x` for the branch's kind, is the branch by the displacement `x - pc`. -/
theorem normDir_branch {S : SymMap} {pc x : Int} {d : Directive} {l : Kraken.Label}
    (h : branchLabel? d = some l) (hS : BranchResolves S l x) :
    normDir S pc d = withTarget d (disp pc x) := by
  unfold branchLabel? at h
  split at h <;> cases h <;>
    simp [normDir, normaliseCore, Decode.normaliseBranch, Decode.target, Encode.relTarget,
      Encode.Value.ofConstExpr, Encode.lin, hS.1, hS.2, Encode.RelocKind.value,
      Encode.RelocKind.pcrel,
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

/-- **The steps transfer** from `p` to `q`, of the same length and laid out alike, when each
directive of `q` behaves at its place as the directive of `p` there (`hI`, each under its own
program's labels): linked against `R`, the two executables have the same effect tree at every
state (`effOf`, the AArch64 effect machine's step). -/
theorem eff_transfer (R : SymbolResolver) [lp : WellFormedLayout p]
    [lq : WellFormedLayout q] (hlen : q.length = p.length) (hsize : ∀ k, lq.size k = lp.size k)
    (hstart : lq.start = lp.start)
    (hI : ∀ k (hk : k < p.length) (s : MachineData) (next : MachineData → Effects)
      (jmp : Int64 → MachineData → Effects),
      @Directive.interp q.toExecutable.labels R (q[k]'(hlen ▸ hk)) s
          ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf k + .ofNat (lp.size k)⟩ next jmp =
        @Directive.interp p.toExecutable.labels R p[k] s
          ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf k + .ofNat (lp.size k)⟩ next jmp)
    (st : MachineState) :
    effOf (Executable.withResolver q.toExecutable R) st =
      effOf (Executable.withResolver p.toExecutable R) st := by
  have hA := addrOf_eq (lp := lp.toLayout) (lq := lq.toLayout) hlen hsize hstart
  rw [effOf_withResolver, effOf_withResolver]
  by_cases hpos : ∃ k, ∃ hk : k < p.length, p.toExecutable.addrOf k = st.pc ∧ 0 < lp.size k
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
    rw [← ha]
    have e₁ : @Directives.interp p.toExecutable.labels R
        (p.toExecutable.directivesAtAddress (p.toExecutable.addrOf k)) st.data
          (p.toExecutable.addrOf k) (fun pc s => .done ⟨s, pc⟩) =
        @Directives.interp p.toExecutable.labels R [{ directive := p[k], size := lp.size k }]
          st.data (p.toExecutable.addrOf k) (fun pc s => .done ⟨s, pc⟩) := by
      letI := p.toExecutable.labels
      exact Directives.interp_directivesAtAddress_of_zeroSizePrefix hp _ _
    have e₂ : @Directives.interp q.toExecutable.labels R
        (q.toExecutable.directivesAtAddress (p.toExecutable.addrOf k)) st.data
          (p.toExecutable.addrOf k) (fun pc s => .done ⟨s, pc⟩) =
        @Directives.interp q.toExecutable.labels R [{ directive := q[k], size := lq.size k }]
          st.data (p.toExecutable.addrOf k) (fun pc s => .done ⟨s, pc⟩) := by
      letI := q.toExecutable.labels
      exact Directives.interp_directivesAtAddress_of_zeroSizePrefix hq _ _
    rw [e₁, e₂]
    simp only [Directives.interp]
    rw [hsize k, hI k hk]
  · have hzp : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress st.pc) [] :=
      ⟨p.toExecutable.directivesAtAddress st.pc, (List.append_nil _).symm, fun c hc => by
        obtain ⟨i, rfl, hi⟩ := Kraken.Program.mem_directivesAtAddress p hc
        exact Nat.eq_zero_of_not_pos fun h => hpos ⟨i, i.isLt, hi, h⟩⟩
    have hzq : Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress st.pc) [] :=
      ⟨q.toExecutable.directivesAtAddress st.pc, (List.append_nil _).symm, fun c hc => by
        obtain ⟨i, rfl, hi⟩ := Kraken.Program.mem_directivesAtAddress q hc
        have hi' : i.val < p.length := hlen ▸ i.isLt
        show lq.size i = 0
        rw [hsize]
        exact Nat.eq_zero_of_not_pos fun h => hpos ⟨i, hi', (hA i).symm.trans hi, h⟩⟩
    have e₁ : @Directives.interp p.toExecutable.labels R
        (p.toExecutable.directivesAtAddress st.pc) st.data st.pc (fun pc s => .done ⟨s, pc⟩) =
        @Directives.interp p.toExecutable.labels R [] st.data st.pc
          (fun pc s => .done ⟨s, pc⟩) := by
      letI := p.toExecutable.labels
      exact Directives.interp_directivesAtAddress_of_zeroSizePrefix hzp _ _
    have e₂ : @Directives.interp q.toExecutable.labels R
        (q.toExecutable.directivesAtAddress st.pc) st.data st.pc (fun pc s => .done ⟨s, pc⟩) =
        @Directives.interp q.toExecutable.labels R [] st.data st.pc
          (fun pc s => .done ⟨s, pc⟩) := by
      letI := q.toExecutable.labels
      exact Directives.interp_directivesAtAddress_of_zeroSizePrefix hzq _ _
    rw [e₁, e₂]
    rfl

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
  induction h with
  | done s hp => exact .done s hp
  | step s mid hstep _ ih =>
    refine .step s mid ?_ ih
    show (effOf (Executable.withResolver q.toExecutable R) s).All mid
    rw [eff_transfer R hlen hsize hstart hI s]
    exact hstep

end Transfer

/-! ## A program and its decoded image -/

section Normal

variable {S : SymMap} {p q : Kraken.AArch64.Program}

/-- **`q` is `p` decoded**: as long as `p`, each directive of `q` is the decoder's normal form
(`normDir`) of `p`'s, at `q`'s own address there. -/
def IsNormal (S : SymMap) (p q : Kraken.AArch64.Program) [Layout q] : Prop :=
  q.length = p.length ∧ ∀ k (hk : k < p.length), q[k]? = some (normDir S (pcOf q k) p[k])

theorem isLabel_normDir (pc : Int) (d : Directive) (l : Kraken.Label) :
    (normDir S pc d).isLabel l = d.isLabel l := by
  cases d <;> rfl

theorem filterMap_of_pointwise {α β : Type} (g : α → Option β) :
    ∀ (p q : List α) (f : Nat → α → α), q.length = p.length →
      (∀ k (hk : k < p.length), q[k]? = some (f k p[k])) → (∀ k d, g (f k d) = g d) →
      q.filterMap g = p.filterMap g
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | a :: p, b :: q, f, h, hk, hg => by
    have h0 := hk 0 (by simp)
    simp only [List.getElem?_cons_zero, List.getElem_cons_zero, Option.some.injEq] at h0
    subst h0
    simp only [List.filterMap_cons, hg]
    rw [filterMap_of_pointwise g p q (fun k => f (k + 1)) (by simpa using h)
      (fun k hk' => by
        have h1 := hk (k + 1) (by simp; omega)
        rw [List.getElem?_cons_succ, List.getElem_cons_succ] at h1
        exact h1) (fun k d => hg _ d)]

/-- The layout of `p` with `q`'s start and instruction sizes. -/
@[instance_reducible]
def induced (p q : Kraken.AArch64.Program) [lq : Layout q] : Layout p where
  start := lq.start
  instrSize := lq.instrSize
  instrSize_pos := lq.instrSize_pos

theorem size_induced [lq : Layout q] (hN : IsNormal S p q) (k : Nat) :
    (induced p q).size k = lq.size k := by
  unfold Kraken.Layout.size
  rcases Nat.lt_or_ge k p.length with h | h
  · rw [hN.2 k h, List.getElem?_eq_getElem h]
    cases p[k] <;> rfl
  · rw [List.getElem?_eq_none h, List.getElem?_eq_none (hN.1 ▸ h)]

theorem labels_normal [Layout q] (hN : IsNormal S p q) :
    Kraken.Program.labels q = Kraken.Program.labels p :=
  filterMap_of_pointwise _ p q (fun k => normDir S (pcOf q k)) hN.1 hN.2
    (fun k d => by cases d <;> rfl)

theorem size_normal [lq : Layout q] (hN : IsNormal S p q) :
    @Kraken.Program.size _ _ p (induced p q) = @Kraken.Program.size _ _ q lq := by
  simp only [Kraken.Program.size]
  congr 1
  apply List.ext_getElem? ; intro k
  simp only [List.getElem?_mapIdx]
  rcases Nat.lt_or_ge k p.length with h | h
  · simp [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (hN.1 ▸ h), size_induced hN]
  · simp [List.getElem?_eq_none h, List.getElem?_eq_none (hN.1 ▸ h : q.length ≤ k)]

/-- **The layout `q`'s induces on `p`**: `q`'s start and instruction sizes, well formed because
`p` has `q`'s labels and size. -/
@[instance_reducible]
def inducedWF (p q : Kraken.AArch64.Program) [lq : WellFormedLayout q] (hN : IsNormal S p q) :
    WellFormedLayout p where
  toLayout := induced p q
  no_overflow := (size_normal hN).symm ▸ lq.no_overflow
  unique_labels := (labels_normal hN) ▸ lq.unique_labels

theorem findSome?_congr {α β : Type} {f : α → Option β} :
    ∀ {xs ys : List α}, xs.map f = ys.map f → xs.findSome? f = ys.findSome? f
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: xs, b :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.findSome?_cons, h.1, findSome?_congr h.2]

theorem addrOf_induced [lq : Layout q] (hN : IsNormal S p q) (k : Nat) :
    q.toExecutable.addrOf k = ((induced p q).apply p).addrOf k :=
  addrOf_eq (lp := induced p q) (lq := lq) hN.1 (fun k => (size_induced hN k).symm) rfl k

/-- **`p` has `q`'s labels**: at the induced layout each label of `p` has the address it has
in `q`, since `normDir` keeps labels where they are. -/
theorem labels_induced [lq : Layout q] (hN : IsNormal S p q) :
    ((induced p q).apply p).labels = q.toExecutable.labels := by
  letI := induced p q
  unfold Kraken.Executable.labels
  congr 1; funext l
  apply findSome?_congr
  show List.map _ p.toExecutable.withAddresses = List.map _ q.toExecutable.withAddresses
  rw [Kraken.Program.withAddresses_toExecutable, Kraken.Program.withAddresses_toExecutable]
  apply List.ext_getElem? ; intro k
  simp only [List.getElem?_map, List.getElem?_mapIdx]
  rcases Nat.lt_or_ge k p.length with h | h
  · rw [List.getElem?_eq_getElem h, hN.2 k h]
    simp only [Option.map_some, isLabel_normDir, addrOf_induced hN]; rfl
  · rw [List.getElem?_eq_none h, List.getElem?_eq_none (hN.1 ▸ h : q.length ≤ k)]; rfl

/-- **The decoded image behaves as the program**, directive by directive: at the address of
directive `k`, `q`'s directive under `q`'s labels does what `p`'s does under the labels of the
layout `q` induces on `p`. A non-branch directive is its own normal form (`hfix`); a branch to
`l` carries the displacement from its place to `l`, when `S` resolves `l` to `l`'s address in
`q` (`hS`). -/
theorem interp_normal [lq : Layout q] (R : SymbolResolver) (hN : IsNormal S p q)
    (hfix : ∀ k (hk : k < p.length) pc, branchLabel? p[k] = none → normDir S pc p[k] = p[k])
    (hS : ∀ k (hk : k < p.length) l, branchLabel? p[k] = some l →
      BranchResolves S l (@Kraken.Labels.label! q.toExecutable.labels l).toInt)
    (k : Nat) (hk : k < p.length) (e : Std.Rco Int64) (he : e.lower = q.toExecutable.addrOf k)
    (s : MachineData) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Directive.interp q.toExecutable.labels R (q[k]'(hN.1 ▸ hk)) s e next jmp =
      @Directive.interp ((induced p q).apply p).labels R p[k] s e next jmp := by
  have hq : q[k]'(hN.1 ▸ hk) = normDir S (pcOf q k) p[k] :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (hN.2 k hk))
  rw [hq, labels_induced hN]
  cases hb : branchLabel? p[k] with
  | none => rw [hfix k hk _ hb]
  | some l =>
    rw [normDir_branch hb (hS k hk l hb), disp]
    exact interp_withTarget hb (by rw [he]; exact add_disp _ _) s next jmp

/-- **The run of the decoded image**: a run of a resolver-free `p` from its start to its end,
at the layout `q` induces on it, is one of `q`, `p`'s decoded image (`IsNormal`), linked
against any `R`: the same states at the same addresses. -/
theorem runs_normal [lq : WellFormedLayout q] (R : SymbolResolver) (hN : IsNormal S p q)
    (hfree : ∀ d ∈ p, ∀ (L : Labels) (R₁ R₂ : SymbolResolver),
      @Directive.interp L R₁ d = @Directive.interp L R₂ d)
    (hfix : ∀ k (hk : k < p.length) pc, branchLabel? p[k] = none → normDir S pc p[k] = p[k])
    (hS : ∀ k (hk : k < p.length) l, branchLabel? p[k] = some l →
      BranchResolves S l (@Kraken.Labels.label! q.toExecutable.labels l).toInt)
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : @Kraken.FragmentSpec _ _ _ step1 p (inducedWF p q hN) P Q) (s : MachineData)
    (hs : P s) :
    Eventually (step1 (Executable.withResolver q.toExecutable R))
      (fun st => st.pc = q.toExecutable.addrOf q.length ∧ Q s st.data)
      ⟨s, q.toExecutable.startAddr⟩ := by
  letI lp : WellFormedLayout p := inducedWF p q hN
  have h1 := h s hs
  rw [← step1_withResolver_of_free R hfree] at h1
  have h2 := eventually_transfer (p := p) (q := q) R hN.1 (fun k => (size_induced hN k).symm) rfl
    (fun k hk s next jmp => interp_normal R hN hfix hS k hk _ (addrOf_induced hN k).symm s next
      jmp) h1
  refine eventually_weaken _ _ _ _ (fun st ⟨hpc, hq⟩ => ⟨?_, hq⟩) h2
  rw [hpc, addrOf_induced hN, hN.1]; rfl

/-- **The decoded image steps as the program**: linked against any `R`, `q` (`p` decoded) and `p`,
at the layout `q` induces on it, have the same effect tree at every state. Unlike `runs_normal`,
`p` need not be resolver-free: both are linked against the same `R`. -/
theorem eff_normal [lq : WellFormedLayout q] (R : SymbolResolver) (hN : IsNormal S p q)
    (hfix : ∀ k (hk : k < p.length) pc, branchLabel? p[k] = none → normDir S pc p[k] = p[k])
    (hS : ∀ k (hk : k < p.length) l, branchLabel? p[k] = some l →
      BranchResolves S l (@Kraken.Labels.label! q.toExecutable.labels l).toInt)
    (st : MachineState) :
    letI := inducedWF p q hN
    effOf (Executable.withResolver q.toExecutable R) st =
      effOf (Executable.withResolver p.toExecutable R) st := by
  letI lp : WellFormedLayout p := inducedWF p q hN
  exact eff_transfer (p := p) (q := q) R hN.1 (fun k => (size_induced hN k).symm) rfl
    (fun k hk s next jmp => interp_normal R hN hfix hS k hk _ (addrOf_induced hN k).symm s next
      jmp) st

/-- **The raw guarantees of the decoded image** (`VerifiedAsm.Guarantee`: safety and liveness
under the rely, the `Progressing` contracts' form): a guarantee of `p`'s raw runs linked against
`R`, at the layout `q` induces on it, from any state, is one of `q`'s, `p`'s decoded image
(`IsNormal`). The runs are the same, because the effect trees are (`eff_normal`). -/
theorem guarantee_normal [lq : WellFormedLayout q] (R : SymbolResolver) (hN : IsNormal S p q)
    (hfix : ∀ k (hk : k < p.length) pc, branchLabel? p[k] = none → normDir S pc p[k] = p[k])
    (hS : ∀ k (hk : k < p.length) l, branchLabel? p[k] = some l →
      BranchResolves S l (@Kraken.Labels.label! q.toExecutable.labels l).toInt)
    {stop inv post : MachineState → Prop} {x : MachineState}
    (h : letI := inducedWF p q hN
      Guarantee machine (Executable.withResolver p.toExecutable R) stop inv post x) :
    Guarantee machine (Executable.withResolver q.toExecutable R) stop inv post x :=
  letI := inducedWF p q hN
  h.transfer (inside := fun _ => True) (fun st _ => eff_normal R hN hfix hS st)
    (fun _ _ _ _ => trivial)

end Normal

/-! ## The block in its link unit -/

section Unit

variable {S : SymMap} {img : Int → UInt8} {W c : Kraken.AArch64.Program} {i : Nat}

/-- **The image-byte match for code with labels**, `Link/Tls.lean`'s `ImageMatch` extended to
label directives, which take no bytes. Each label of `c` is the label `W` holds there; each
instruction encodes, and its fragment resolves under `S`, at its place `pcOf W (i + j)`, to the
image's 4-byte word there, whose decode `W` holds. -/
def ImageMatchL (S : SymMap) (img : Int → UInt8) (W : Kraken.AArch64.Program) [Layout W]
    (i : Nat) (c : Kraken.AArch64.Program) : Prop :=
  ∀ j (hj : j < c.length),
    (∃ l, c[j] = .label l ∧ W[i + j]? = some (.label l)) ∨
    ∃ d frag, c[j] = .instr d ∧ Encode.encode d = .ok frag ∧
      frag.resolveWith S (pcOf W (i + j)) = .ok (imageWord img (pcOf W (i + j))) ∧
      ∃ d', Decode.decodeBytes (imageWord img (pcOf W (i + j))) = some d' ∧
        W[i + j]? = some (.instr d')

/-- **The resolution premise on the block's own labels**: `S` resolves each label `c` defines,
under the branch relocation kinds (`BranchResolves`: `.jump26` and `.condbr19`), to its place in
`W`. Nothing is assumed of any other kind or symbol, so a map that gives a local label no GOT
slot (`Encode.withLink`) qualifies. -/
def LabelsAt (S : SymMap) (W : Kraken.AArch64.Program) [Layout W] (i : Nat)
    (c : Kraken.AArch64.Program) : Prop :=
  ∀ j l, c[j]? = some (.label l) → BranchResolves S l (pcOf W (i + j))

/-- **`W` holds `c` decoded** (`Resolved.get`, with labels): its directive at `i + j` is the
normal form of `c`'s directive `j` at its place. -/
theorem ImageMatchL.get [Layout W] (h : ImageMatchL S img W i c) {j : Nat} (hj : j < c.length) :
    W[i + j]? = some (normDir S (pcOf W (i + j)) c[j]) := by
  rcases h j hj with ⟨l, hc, hw⟩ | ⟨d, f, hc, he, hr, d', hd, hw⟩
  · rw [hw, hc]; rfl
  · rw [hw, hc]
    rw [Decode.Inverse.encode_resolveWith_decode he hr, Option.some.injEq] at hd
    subst hd
    simp only [normDir, Decode.normalise, he, hr]

/-- **A label of the block has its place in `W`** as its address, under `W`'s labels. -/
theorem ImageMatchL.label! [WellFormedLayout W] (h : ImageMatchL S img W i c) {j : Nat}
    {l : Kraken.Label} (hj : c[j]? = some (.label l)) :
    @Kraken.Labels.label! W.toExecutable.labels l = W.toExecutable.addrOf (i + j) := by
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hj
  have hw := h.get hjl
  rw [hcj] at hw
  exact label!_eq_addrOf hw

theorem mem_usedLabels {d : Directive} {l : Kraken.Label} (h : branchLabel? d = some l) :
    l ∈ Directive.usedLabels d := by
  unfold branchLabel? at h
  split at h <;> cases h <;>
    simp [Directive.usedLabels, Instr.usedLabels, Operation.usedLabels, ConstExpr.usedLabels]

theorem usedLabels_withTarget {d : Directive} {l : Kraken.Label} (h : branchLabel? d = some l)
    (v : Int64) : Directive.usedLabels (withTarget d (.int64 v)) = [] := by
  unfold branchLabel? at h
  split at h <;> cases h <;>
    simp [withTarget, Directive.usedLabels, Instr.usedLabels, Operation.usedLabels,
      ConstExpr.usedLabels]

/-- A branch of closed code targets one of its labels. -/
theorem branch_target (hclosed : Program.usedLabels c ⊆ Kraken.Program.labels c) {j : Nat}
    (hj : j < c.length) {l : Kraken.Label} (hb : branchLabel? c[j] = some l) :
    ∃ j' : Nat, c[j']? = some (Kraken.Directive.label l) := by
  have hl : l ∈ Program.usedLabels c :=
    List.mem_flatMap.mpr ⟨c[j], List.getElem_mem hj, mem_usedLabels hb⟩
  exact List.mem_iff_getElem?.mp (mem_labels.mp (hclosed hl))

/-- **A branch of the block, in `W`, carries the displacement from its place to its target's**:
the branch to `l`, with the label operand replaced by `pcOf W (i + j') - pcOf W (i + j)`, where
`j'` is `l`'s index in the block. -/
theorem ImageMatchL.branch [Layout W] (h : ImageMatchL S img W i c) (hL : LabelsAt S W i c)
    (hclosed : Program.usedLabels c ⊆ Kraken.Program.labels c) {j : Nat} (hj : j < c.length)
    {l : Kraken.Label} (hb : branchLabel? c[j] = some l) :
    ∃ j', c[j']? = some (.label l) ∧
      W[i + j]? = some (withTarget c[j] (disp (pcOf W (i + j)) (pcOf W (i + j')))) := by
  obtain ⟨j', hj'⟩ := branch_target hclosed hj hb
  refine ⟨j', hj', ?_⟩
  rw [h.get hj, normDir_branch hb (hL j' l hj')]

end Unit

/-! ## The execution bridge -/

section Bridge

variable {S : SymMap} {img : Int → UInt8} {c : Kraken.AArch64.Program}
  (before code rest : Kraken.AArch64.Program)

theorem getElem?_unit {k : Nat} (hk : k < code.length) :
    (before ++ (code ++ rest))[before.length + k]? = code[k]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

/-- `code`'s addresses, at the layout its link unit induces on it, are its places in the unit. -/
theorem addrOf_unit [l : WellFormedLayout (before ++ (code ++ rest))] {k : Nat}
    (hk : k ≤ code.length) :
    letI : WellFormedLayout code :=
      @WellFormedLayout.take _ _ code rest (WellFormedLayout.drop before)
    code.toExecutable.addrOf k =
      (before ++ (code ++ rest)).toExecutable.addrOf (before.length + k) := by
  have h1 := VerifiedAsm.Layout.addrOf_take code rest (l := (WellFormedLayout.drop before
    (p₂ := code ++ rest)).toLayout) hk
  have h2 := VerifiedAsm.Layout.addrOf_drop before (code ++ rest) (l := l.toLayout) k
  exact h1.trans h2

variable {before code rest}

/-- **`code` is `c` decoded**, at the layout its link unit induces on it, when the unit's image
matches `c` at `code`'s place. -/
theorem normal_unit [WellFormedLayout (before ++ (code ++ rest))]
    (himg : ImageMatchL S img (before ++ (code ++ rest)) before.length c)
    (hlen : code.length = c.length) :
    letI : WellFormedLayout code :=
      @WellFormedLayout.take _ _ code rest (WellFormedLayout.drop before)
    IsNormal S c code := by
  refine ⟨hlen, fun k hk => ?_⟩
  have h := himg.get hk
  rw [getElem?_unit before code rest (hlen ▸ hk)] at h
  rw [h, pcOf, pcOf, addrOf_unit before code rest (by omega)]

/-- **What the bridge needs of the unit**, for closed code `c` whose non-branch directives are their
own normal forms, when the link unit's image matches `c` at `code`'s place (`ImageMatchL`) and
`S` resolves `c`'s labels to their places there (`LabelsAt`): `code` is `c` decoded
(`IsNormal`), `S` resolves each of `c`'s branch targets to its address in `code`, `code` is
closed too, and the layout `code` induces on `c` is AArch64's (as the unit's is, `h4`), with
directive `k` of `c` at the unit's directive `before.length + k`. -/
theorem unit_normal [WellFormedLayout (before ++ (code ++ rest))]
    (hfix : ∀ d ∈ c, branchLabel? d = none → ∀ pc, normDir S pc d = d)
    (hclosed : Program.usedLabels c ⊆ Kraken.Program.labels c) (hlen : code.length = c.length)
    (himg : ImageMatchL S img (before ++ (code ++ rest)) before.length c)
    (hL : LabelsAt S (before ++ (code ++ rest)) before.length c)
    (h4 : Link.A64Layout (before ++ (code ++ rest))) :
    letI : WellFormedLayout code :=
      @WellFormedLayout.take _ _ code rest (WellFormedLayout.drop before)
    ∃ hN : IsNormal S c code,
      (∀ k (hk : k < c.length) l, branchLabel? c[k] = some l →
        BranchResolves S l (@Kraken.Labels.label! code.toExecutable.labels l).toInt) ∧
      Program.usedLabels code ⊆ Kraken.Program.labels code ∧
      @Link.A64Layout c (inducedWF c code hN).toLayout ∧
      ∀ k ≤ c.length, ((inducedWF c code hN).toLayout.apply c).addrOf k =
        (before ++ (code ++ rest)).toExecutable.addrOf (before.length + k) := by
  letI lq : WellFormedLayout code :=
    @WellFormedLayout.take _ _ code rest (WellFormedLayout.drop before)
  have hN : IsNormal S c code := normal_unit himg hlen
  -- `S` resolves each branch target to its address in `code`.
  have hS : ∀ k (hk : k < c.length) l, branchLabel? c[k] = some l →
      BranchResolves S l (@Kraken.Labels.label! code.toExecutable.labels l).toInt := by
    intro k hk l hb
    obtain ⟨j', hj'⟩ := branch_target hclosed hk hb
    have hj'l : j' < c.length := (List.getElem?_eq_some_iff.mp hj').1
    have hc : code[j']? = some (.label l) := by
      rw [hN.2 j' hj'l, (List.getElem?_eq_some_iff.mp hj').2]; rfl
    rw [label!_eq_addrOf hc, addrOf_unit before code rest (by omega)]
    exact hL j' l hj'
  have hfix' : ∀ k (hk : k < c.length) pc, branchLabel? c[k] = none →
      normDir S pc c[k] = c[k] := fun k hk pc hb => hfix _ (List.getElem_mem hk) hb pc
  have hbound : Program.usedLabels code ⊆ Kraken.Program.labels code := by
    intro x hx
    rw [labels_normal hN]
    obtain ⟨d, hd, hxd⟩ := List.mem_flatMap.mp hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
    have hkc : k < c.length := hlen ▸ hk
    have hq : code[k] = normDir S (pcOf code k) c[k] :=
      Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (hN.2 k hkc))
    rw [hq] at hxd
    cases hb : branchLabel? c[k] with
    | none =>
      rw [hfix' k hkc _ hb] at hxd
      exact hclosed (List.mem_flatMap.mpr ⟨_, List.getElem_mem hkc, hxd⟩)
    | some l =>
      rw [normDir_branch hb (hS k hkc l hb), disp, usedLabels_withTarget hb] at hxd
      cases hxd
  have hA : ∀ k ≤ c.length, ((inducedWF c code hN).toLayout.apply c).addrOf k =
      (before ++ (code ++ rest)).toExecutable.addrOf (before.length + k) := fun k hk =>
    (addrOf_induced hN k).symm.trans (addrOf_unit before code rest (by omega))
  -- An instruction of `c` is one of the unit's.
  have hW : ∀ k ins, c[k]? = some (.instr ins) →
      ∃ ins', (before ++ (code ++ rest))[before.length + k]? = some (.instr ins') := by
    intro k ins hk
    obtain ⟨hkl, hck⟩ := List.getElem?_eq_some_iff.mp hk
    have h := himg.get hkl
    rw [hck] at h
    exact ⟨_, h⟩
  refine ⟨hN, hS, hbound, ⟨fun k ins hk => ?_, fun k ins hk => ?_⟩, hA⟩
  · obtain ⟨_, h'⟩ := hW k ins hk
    have := h4.1 _ _ h'
    rw [Nat.add_comm] at this
    exact this
  · obtain ⟨_, h'⟩ := hW k ins hk
    have hkl := (List.getElem?_eq_some_iff.mp hk).1
    have := h4.2 _ _ h'
    rw [← hA k (by omega)] at this
    exact this

/-- **The execution bridge** for closed, resolver-free code `c` whose non-branch directives are
their own normal forms: when the link unit `before ++ (code ++ rest)`'s image matches `c` at
`code`'s place (`ImageMatchL`) and `S` resolves `c`'s labels to their places there
(`LabelsAt`), every terminating specification (`Kraken.FragmentSpec`) `c` meets at every
layout, for every ghost `g`, holds of the decoded `code` in its unit, linked against any `R`
(`RunsAt`). It holds at the layout `code`'s place induces on `c`, which gives directive `k` of
`c` the address of the unit's directive `before.length + k` (an index into the unit, not a byte
address). As the unit's layout is AArch64's (`h4`), so is that one: every instruction 4 bytes,
at a multiple of 4. Without `h4`, a layout with 8-byte instructions would carry the contract to
a run that falls through by 8.
-/
theorem runs_unit (R : SymbolResolver) [WellFormedLayout (before ++ (code ++ rest))]
    (hfree : ∀ d ∈ c, ∀ (L : Labels) (R₁ R₂ : SymbolResolver),
      @Directive.interp L R₁ d = @Directive.interp L R₂ d)
    (hfix : ∀ d ∈ c, branchLabel? d = none → ∀ pc, normDir S pc d = d)
    (hclosed : Program.usedLabels c ⊆ Kraken.Program.labels c) (hlen : code.length = c.length)
    (himg : ImageMatchL S img (before ++ (code ++ rest)) before.length c)
    (hL : LabelsAt S (before ++ (code ++ rest)) before.length c)
    (h4 : Link.A64Layout (before ++ (code ++ rest)))
    {ι : Type} {P : WellFormedLayout c → ι → MachineData → Prop}
    {Q : WellFormedLayout c → ι → MachineData → MachineData → Prop}
    (hspec : ∀ (lc : WellFormedLayout c) (g : ι),
      @Kraken.FragmentSpec _ _ _ step1 c lc (P lc g) (Q lc g)) :
    ∃ lc : WellFormedLayout c, Link.A64Layout c ∧
      (∀ k ≤ c.length, c.toExecutable.addrOf k =
        (before ++ (code ++ rest)).toExecutable.addrOf (before.length + k)) ∧
      ∀ g, Link.RunsAt R before code rest (P lc g) (Q lc g) := by
  letI lq : WellFormedLayout code :=
    @WellFormedLayout.take _ _ code rest (WellFormedLayout.drop before)
  obtain ⟨hN, hS, hbound, h4c, hA⟩ := unit_normal hfix hclosed hlen himg hL h4
  have hfix' : ∀ k (hk : k < c.length) pc, branchLabel? c[k] = none →
      normDir S pc c[k] = c[k] := fun k hk pc hb => hfix _ (List.getElem_mem hk) hb pc
  exact ⟨inducedWF c code hN, h4c, hA, fun g => Link.RunsAt.of_fragment R before code rest hbound
    (fun s hs => runs_normal R hN hfree hfix' hS (hspec _ g) s hs)⟩

/-- **The bridge for raw runs** (`ProgressingAt`, the `Progressing` contracts' form: safety, and
liveness under the rely) for closed code `c` whose non-branch directives are their own normal
forms, with `runs_unit`'s premises on the unit: guarantees `c` meets at every layout, from its
first directive, linked against every resolver satisfying `req`, hold of the decoded `code` in its
unit, from `code`'s first directive, at the AArch64 layout `code`'s place induces on `c`. `c`
need not be resolver-free: the unit is linked against the same resolver. -/
theorem progressing_unit [WellFormedLayout (before ++ (code ++ rest))]
    (hfix : ∀ d ∈ c, branchLabel? d = none → ∀ pc, normDir S pc d = d)
    (hclosed : Program.usedLabels c ⊆ Kraken.Program.labels c) (hlen : code.length = c.length)
    (himg : ImageMatchL S img (before ++ (code ++ rest)) before.length c)
    (hL : LabelsAt S (before ++ (code ++ rest)) before.length c)
    (h4 : Link.A64Layout (before ++ (code ++ rest)))
    {ι : Type} {req : SymbolResolver → Prop} {P : WellFormedLayout c → ι → MachineData → Prop}
    {I Q : WellFormedLayout c → ι → MachineData → MachineState → Prop}
    {stop : WellFormedLayout c → ι → MachineState → Prop}
    (hspec : ∀ R, req R → ∀ (lc : WellFormedLayout c) (g : ι),
      @ProgressingAt machine _ _ R c lc 0 (P lc g) (I lc g) (stop lc g) (Q lc g)) :
    ∃ lc : WellFormedLayout c, Link.A64Layout c ∧
      (∀ k ≤ c.length, c.toExecutable.addrOf k =
        (before ++ (code ++ rest)).toExecutable.addrOf (before.length + k)) ∧
      ∀ R, req R → ∀ g, ProgressingAt machine R (before ++ (code ++ rest)) before.length
        (P lc g) (I lc g) (stop lc g) (Q lc g) := by
  letI lq : WellFormedLayout code :=
    @WellFormedLayout.take _ _ code rest (WellFormedLayout.drop before)
  obtain ⟨hN, hS, hbound, h4c, hA⟩ := unit_normal hfix hclosed hlen himg hL h4
  have hfix' : ∀ k (hk : k < c.length) pc, branchLabel? c[k] = none →
      normDir S pc c[k] = c[k] := fun k hk pc hb => hfix _ (List.getElem_mem hk) hb pc
  refine ⟨inducedWF c code hN, h4c, hA, fun R hR g s₀ hs => ?_⟩
  have h₁ := hspec R hR (inducedWF c code hN) g s₀ hs
  have h₂ := guarantee_normal R hN hfix' hS h₁
  have h₃ := Guarantee.lift (Embeds.of_sub (M := machine) (Sub.middle before code rest) hbound) R h₂
  have e : ((inducedWF c code hN).toLayout.apply c).addrOf 0 =
      (before ++ (code ++ rest)).toExecutable.addrOf before.length := by
    rw [hA 0 (Nat.zero_le _), Nat.add_zero]
  rw [e] at h₃
  exact h₃

/-- The unit `W`, cut at `i` and `n` directives on: `W` is `before ++ (code ++ rest)` with
`before` of length `i` and `code` of length `n`. -/
theorem split_unit (W : Kraken.AArch64.Program) {i n : Nat} (h : i + n ≤ W.length) :
    ∃ before code rest : Kraken.AArch64.Program, W = before ++ (code ++ rest) ∧
      before.length = i ∧ code.length = n :=
  ⟨W.take i, (W.drop i).take n, W.drop (i + n), by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop],
    by simp; omega, by simp; omega⟩

/-- **`runs_unit` at an index** of any unit `W`: the decoded code is `W`'s directives from `i`,
and the run is from its first directive's address to its end's. -/
theorem runs_at (R : SymbolResolver) {W : Kraken.AArch64.Program} [WellFormedLayout W] {i : Nat}
    (hfree : ∀ d ∈ c, ∀ (L : Labels) (R₁ R₂ : SymbolResolver),
      @Directive.interp L R₁ d = @Directive.interp L R₂ d)
    (hfix : ∀ d ∈ c, branchLabel? d = none → ∀ pc, normDir S pc d = d)
    (hclosed : Program.usedLabels c ⊆ Kraken.Program.labels c) (hle : i + c.length ≤ W.length)
    (himg : ImageMatchL S img W i c) (hL : LabelsAt S W i c) (h4 : Link.A64Layout W)
    {ι : Type} {P : WellFormedLayout c → ι → MachineData → Prop}
    {Q : WellFormedLayout c → ι → MachineData → MachineData → Prop}
    (hspec : ∀ (lc : WellFormedLayout c) (g : ι),
      @Kraken.FragmentSpec _ _ _ step1 c lc (P lc g) (Q lc g)) :
    ∃ lc : WellFormedLayout c, Link.A64Layout c ∧
      (∀ k ≤ c.length, c.toExecutable.addrOf k = W.toExecutable.addrOf (i + k)) ∧
      ∀ g s, P lc g s → Step.Run R W
        (fun st => st.pc = W.toExecutable.addrOf (i + c.length) ∧ Q lc g s st.data)
        ⟨s, W.toExecutable.addrOf i⟩ := by
  obtain ⟨before, code, rest, rfl, rfl, hlen⟩ := split_unit W hle
  obtain ⟨lc, h4c, hA, h⟩ := runs_unit R hfree hfix hclosed hlen himg hL h4 hspec
  refine ⟨lc, h4c, hA, fun g s hs => ?_⟩
  have := h g s hs
  rw [hlen] at this
  exact this

/-- **`progressing_unit` at an index** of any unit `W`. -/
theorem progressing_at {W : Kraken.AArch64.Program} [WellFormedLayout W] {i : Nat}
    (hfix : ∀ d ∈ c, branchLabel? d = none → ∀ pc, normDir S pc d = d)
    (hclosed : Program.usedLabels c ⊆ Kraken.Program.labels c) (hle : i + c.length ≤ W.length)
    (himg : ImageMatchL S img W i c) (hL : LabelsAt S W i c) (h4 : Link.A64Layout W)
    {ι : Type} {req : SymbolResolver → Prop} {P : WellFormedLayout c → ι → MachineData → Prop}
    {I Q : WellFormedLayout c → ι → MachineData → MachineState → Prop}
    {stop : WellFormedLayout c → ι → MachineState → Prop}
    (hspec : ∀ R, req R → ∀ (lc : WellFormedLayout c) (g : ι),
      @ProgressingAt machine _ _ R c lc 0 (P lc g) (I lc g) (stop lc g) (Q lc g)) :
    ∃ lc : WellFormedLayout c, Link.A64Layout c ∧
      (∀ k ≤ c.length, c.toExecutable.addrOf k = W.toExecutable.addrOf (i + k)) ∧
      ∀ R, req R → ∀ g, ProgressingAt machine R W i (P lc g) (I lc g) (stop lc g) (Q lc g) := by
  obtain ⟨before, code, rest, rfl, rfl, hlen⟩ := split_unit W hle
  exact progressing_unit hfix hclosed hlen himg hL h4 hspec

end Bridge

/-! ## The atomic block in its link unit -/

section Block

variable {S : SymMap} {img : Int → UInt8} (b : InlineBlock)

/-- The block's code names only its own labels (`InlineSpec.closed`). -/
theorem closed_prog : Program.usedLabels b.prog ⊆ Kraken.Program.labels b.prog :=
  InlineSpec.closed b.path b.spec

/-- The block reads no relocation (`resolverFreeB_prog`). -/
theorem free_prog : ∀ d ∈ b.prog, ∀ (L : Labels) (R₁ R₂ : SymbolResolver),
    @Directive.interp L R₁ d = @Directive.interp L R₂ d :=
  resolverFree_of_resolverFreeB (InlineSpec.resolverFreeB_prog b.path b.spec)

/-- The block's non-branch directives are their own normal forms (`normDir_prog`). -/
theorem fix_prog : ∀ d ∈ b.prog, branchLabel? d = none → ∀ pc, normDir S pc d = d :=
  fun d hd hb _ => normDir_prog b.path b.spec d hd hb

variable {b} {W : Kraken.AArch64.Program} {i : Nat}

/-- **`W` holds the block decoded** at `i`: directive `i + j` of `W` is the normal form of the
block's directive `j` at its place. -/
theorem block_resolved [Layout W] (himg : ImageMatchL S img W i b.prog) {j : Nat}
    (hj : j < b.prog.length) : W[i + j]? = some (normDir S (pcOf W (i + j)) b.prog[j]) :=
  himg.get hj

/-- **The block's labels resolve to their places** in `W`, under `W`'s labels. -/
theorem block_labels [WellFormedLayout W] (himg : ImageMatchL S img W i b.prog) {j : Nat}
    {l : Kraken.Label} (hj : b.prog[j]? = some (.label l)) :
    @Kraken.Labels.label! W.toExecutable.labels l = W.toExecutable.addrOf (i + j) :=
  himg.label! hj

/-- **The block's branches carry their displacements** in `W`: a branch to `l` at `j` holds
there with target `pcOf W (i + j') - pcOf W (i + j)`, for `l`'s index `j'` in the block. -/
theorem block_branch [Layout W] (himg : ImageMatchL S img W i b.prog)
    (hL : LabelsAt S W i b.prog) {j : Nat} (hj : j < b.prog.length) {l : Kraken.Label}
    (hb : branchLabel? b.prog[j] = some l) :
    ∃ j', b.prog[j']? = some (.label l) ∧
      W[i + j]? = some (withTarget b.prog[j] (disp (pcOf W (i + j)) (pcOf W (i + j')))) :=
  himg.branch hL (closed_prog b) hj hb

variable {before code rest : Kraken.AArch64.Program}

/-- **The execution bridge for an atomic block** (`runs_unit`): a terminating specification
(`Kraken.FragmentSpec`) the block's code meets at every layout holds of the decoded image in its
link unit, at the AArch64 layout the image's place induces on the block. Not for `Progressing`
contracts. -/
theorem block_runs (R : SymbolResolver) [WellFormedLayout (before ++ (code ++ rest))]
    (hlen : code.length = b.prog.length)
    (himg : ImageMatchL S img (before ++ (code ++ rest)) before.length b.prog)
    (hL : LabelsAt S (before ++ (code ++ rest)) before.length b.prog)
    (h4 : Link.A64Layout (before ++ (code ++ rest))) {ι : Type}
    {P : WellFormedLayout b.prog → ι → MachineData → Prop}
    {Q : WellFormedLayout b.prog → ι → MachineData → MachineData → Prop}
    (hspec : ∀ (lb : WellFormedLayout b.prog) (g : ι),
      @Kraken.FragmentSpec _ _ _ step1 b.prog lb (P lb g) (Q lb g)) :
    ∃ lb : WellFormedLayout b.prog, Link.A64Layout b.prog ∧
      (∀ k ≤ b.prog.length, b.prog.toExecutable.addrOf k =
        (before ++ (code ++ rest)).toExecutable.addrOf (before.length + k)) ∧
      ∀ g, Link.RunsAt R before code rest (P lb g) (Q lb g) :=
  runs_unit R (free_prog b) (fix_prog b) (closed_prog b) hlen himg hL h4 hspec

/-- **A block contract holds of the decoded image**: a `Verified` contract whose code is the
block's (`hV`), at the layout the image's place induces on it, for every ghost. -/
theorem block_runs_verified {G : Type} (V : Verified G) (hV : V.prog = b.prog)
    (R : SymbolResolver) [WellFormedLayout (before ++ (code ++ rest))]
    (hlen : code.length = V.prog.length)
    (himg : ImageMatchL S img (before ++ (code ++ rest)) before.length V.prog)
    (hL : LabelsAt S (before ++ (code ++ rest)) before.length V.prog)
    (h4 : Link.A64Layout (before ++ (code ++ rest))) :
    ∃ lv : WellFormedLayout V.prog, Link.A64Layout V.prog ∧
      (∀ k ≤ V.prog.length, V.prog.toExecutable.addrOf k =
        (before ++ (code ++ rest)).toExecutable.addrOf (before.length + k)) ∧
      ∀ g, Link.RunsAt R before code rest (V.pre lv g)
        (fun s s' => V.post lv g s s' ∧ Clobbers.Agree V.clobbers s s') :=
  runs_unit R (hV ▸ free_prog b) (hV ▸ fix_prog b) (hV ▸ closed_prog b) hlen himg hL h4
    V.spec

/-- **A retrying block's contract holds of the decoded image**: a `Progressing` contract whose
code is the block's (`hV`; `exchangeP`, `fetchOpP`, `compareExchangeP` and the closed `Verified`
contracts through `Verified.toProgressing`), at the layout the image's place induces on it, for
every ghost and every resolver satisfying the contract's requirement: safety (no rejection, the
invariant, and at the first stop the postcondition and the clobbers) and liveness under the
rely (`Run.FinFail`), of the raw runs of the unit from the block's place
(`progressing_unit`). -/
theorem block_runs_progressing {G : Type} (V : Progressing machine G) (hV : V.prog = b.prog)
    [WellFormedLayout (before ++ (code ++ rest))] (hlen : code.length = V.prog.length)
    (himg : ImageMatchL S img (before ++ (code ++ rest)) before.length V.prog)
    (hL : LabelsAt S (before ++ (code ++ rest)) before.length V.prog)
    (h4 : Link.A64Layout (before ++ (code ++ rest))) :
    ∃ lv : WellFormedLayout V.prog, Link.A64Layout V.prog ∧
      (∀ k ≤ V.prog.length, V.prog.toExecutable.addrOf k =
        (before ++ (code ++ rest)).toExecutable.addrOf (before.length + k)) ∧
      ∀ R, V.req R → ∀ g, ProgressingAt machine R (before ++ (code ++ rest)) before.length
        (V.pre lv g) (V.inv lv g) (V.stop lv g)
        (fun s st => V.post lv g s st ∧ Clobbers.Agree V.clobbers s st.data) :=
  progressing_unit (hV ▸ fix_prog b) (hV ▸ closed_prog b) hlen himg hL h4 V.spec

end Block

end AArch64Asm.Atomic.Bytes
