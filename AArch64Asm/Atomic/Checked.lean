/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.Bytes
public import AArch64Asm.Link.Checked
public import Kraken.AArch64.Monotonicity

/-!
# Atomics on AArch64: the block in a checked program

`AArch64Asm.Atomic.Bytes` carries an atomic block's contracts to the decoded image of a link
unit holding the block's directives, labels included, consecutively. This file carries them to
a block among the items of a section entry of a checked program, by address: the unit need hold
only the block's instructions, each at its address, and the remaining premises are the
program's.

* **The encoder on block code.** Every directive of every block is an instruction or a label
  (`IsCode`); every non-branch instruction encodes to a fragment with no fixup (`NoFix`) and
  names no label (`BlockDir.noLabel`), and a branch to a label (`b`, `b.cond`, `cbnz`) encodes to
  one word with one fixup, of kind `.jump26` or `.condbr19`, against the label
  (`encode_branch`). `blockDir_prog` proves these for every path of every request; `length_prog`
  bounds a block's code by 32 directives, and `labels_prog` makes its labels the request's
  (distinct, by `InlineSpec.Valid`). `BlockCode` collects what the bridge needs of a block's code
  (`BlockCode.of_block`).
* **The bridge by address.** For block code `p` placed at `A` with 4-byte instructions
  (`blockPc A p j`), `normAt S A p` is its normal form at those addresses, `p`'s decoded image
  (`normal_at`), so `runs_normal` and `guarantee_normal` carry `p`'s contracts to it.
  `embeds_byAddr` lifts its steps into any unit `W` holding each of its instructions at its
  address: there both step alike, as a decoded instruction names no label, and between them
  neither has a directive. `W` may order the instructions as it likes, interleave them with
  anything that emits no bytes, and hold none of the block's labels, which enter only through
  the symbol map. `runs_byAddr` and `progressing_byAddr` are the two bridges, at the AArch64 layout of `p`
  from `A`. `runs_byAddr`'s run is from `A` to the block's end `blockPc A p p.length`, an empty
  block's included; `progressing_byAddr` keeps the contract's own stop predicate, which for the
  retry loops' contracts is that end.
* **The checked program's symbol map.** `CheckedProgram.labelAddr c B`: each label at its
  section name's base `B ls` plus its offset at the final layout (`Layout.finalLayout`, unique
  by `CheckedProgram.label_at`); `CheckedProgram.symMap c B G T I D` is `Encode.withLink` with
  those addresses and any tables (`LinkModel.symMap M (c.labelAddr B) G` is one of them,
  `CheckedProgram.linkModel_symMap`).
* **The location.** `BlockAt c si sec off blk`: directive `j` of the block is an item of the
  entry at offset `off + sizeTo blk j`, as `Link.AccessAt` locates a TLS access. Byte-free
  metadata (comments, `.loc`, `.cfi`, `.comm`: `isMeta`) may lie among the block's items;
  `BlockAt.of_items` locates a block whose items, without the metadata, are `InlineBlock.items`.
  The block's address is `B sec.name.name + off`.
* **The premises, discharged.** Each label of the block resolves to its address
  (`labelAddr_block`); each instruction is in the entry's code (`Link.packUnit`, the entry's
  directives that emit bytes) at its address and resolves there (`word_block`,
  `resolve_block`). The branch range comes from the block's own size: a branch and its target
  are within `4 * 32` bytes of each other, and the relocation's value is taken modulo `2 ^ 64`
  (`RelocKind.value`, as the linker's), so it is their offset difference at every base, a block
  placed across the signed boundary included (`bmod_sub_addr`). `hbase` (the section name's
  base a multiple of 4, the link's placement) gives the AArch64 layout.
* **The theorems.** `block_runs_checked` (a terminating specification),
  `block_runs_verified_checked` (a `Verified` contract) and `block_runs_progressing_checked` (a
  `Progressing` contract: safety, and liveness under the rely, of the raw runs) on the entry's
  code decoded under the checked program's symbol map,
  `decoded (c.symMap B G T I D) (Link.packUnit c.program si sec)`, from the block's address.
  Their premises are the block's location and `hbase`.
* **The ELF-facing forms** (`block_runs_agree`, `block_runs_verified_agree`,
  `block_runs_progressing_agree`): the same contracts on any unit `W` with AArch64's layout run
  from a linked image `img`, holding the decode of `img`'s word at each of the block's
  instructions at its address (`hW`), labels or not. The one premise tying `img` to the model is
  **linked-word agreement** (`hagree`): `img`'s words at the block's instructions are the
  modelled image's (`agree_words`).

**Scope.** As in `Link/Checked.lean`: the `_checked` theorems are about the modelled link
(`image`, `decoded`: each fragment resolved in place), not GNU `ld`'s output; the `_agree`
forms take the agreement with that output as their premise. A block's only references are its
branches to its own labels, which `as` resolves itself, so `hagree` is not expected to fail for
a block as it can for a TLS sequence that `ld` relaxes; no theorem says so, and no test checks
it directly (the encoding oracle, step 20.6, compares `as`'s bytes, not `ld`'s). All the
conclusions are Kraken runs over the image's words, not runs on hardware: using them for a
process still needs #178's platform assumptions, the image's segments mapped with execute and
data permissions among them (a `PT_LOAD` mapped without execute permission runs nothing), and a
`Progressing` contract's liveness keeps its rely, `Run.FinFail`, as a premise of each
invocation: no theorem here discharges it.
-/

@[expose] public section

open Kraken (WellFormedLayout Layout Labels)
open Kraken.AArch64
open VerifiedAsm (Guarantee ProgressingAt Progressing Verified Embeds)
open AArch64Asm.Link (normDir pcOf imageWord sectionUnit sectionLayout sectionWF entryOffset
  sizeTo size4 image decoded decodedWF decodedLayout)
open AArch64Asm.Decode (SymMap)
open AArch64Asm.Encode (RelocKind)

namespace AArch64Asm.Atomic.Bytes

/-! ## The encoder on block code -/

section Encoder

/-- `d`, if an instruction, encodes to a fragment with no fixup. -/
def NoFix (d : Directive) : Prop :=
  ∀ i, d = .instr i → ∀ f, Encode.encode i = .ok f → f.fixups = []

/-- An instruction or a label: what a block's code consists of. -/
def IsCode : Directive → Prop
  | .instr _ | .label _ => True
  | _ => False

/-- **A directive of block code**: an instruction or a label, and, unless it is a branch to a
label, with no fixup. -/
structure BlockDir (d : Directive) : Prop where
  code : IsCode d
  noFix : branchLabel? d = none → NoFix d
  noLabel : branchLabel? d = none → d.usedLabels = []

/-- The proof of `NoFix` for one instruction: unfold the encoder's arm, and every `require` and
`match` in it, down to a `word`, which has no fixup. -/
local macro "nofix_tac" : tactic => `(tactic| (
  intro i hi f hf; cases hi
  simp only [Encode.encode, Encode.encodeOp, Encode.single, Encode.sgl, at0,
    Encode.pair, Encode.storeExcl, Encode.loadExclPair, Encode.storeExclPair, Encode.casp,
    Encode.addSubShift, Encode.addSubExt, Encode.logicalShift, Encode.shiftAmount,
    Encode.moveWide, Encode.condCompare, Encode.constOf, Encode.inRange, Encode.require, bind,
    Except.bind, pure, Except.pure] at hf
  repeat' split at hf
  all_goals (cases hf <;> rfl)))

variable {w : Width} {d a x y st : XReg} {q : Bool} {op : AtomicOp} {o : AtomicOrder}
  {rw : RegWidth}

theorem blockDir_label (l : Kraken.Label) : BlockDir (.label l) :=
  ⟨trivial, fun _ _ h => (nomatch h), fun _ => rfl⟩
theorem blockDir_ldrW : BlockDir (ldrW w d a) := by
  cases w <;> exact ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_strW : BlockDir (strW w d a) := by
  cases w <;> exact ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_ldarW : BlockDir (ldarW w d a) := by
  cases w <;> exact ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_ldaprW : BlockDir (ldaprW w d a) := by
  cases w <;> exact ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_stlrW : BlockDir (stlrW w d a) := by
  cases w <;> exact ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_ldxW : BlockDir (ldxW w q d a) := by
  cases w <;> cases q <;> exact ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_stxW : BlockDir (stxW w q st d a) := by
  cases w <;> cases q <;> exact ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_lseW : BlockDir (lseW w op o x d a) := by
  cases w <;> exact ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_casW : BlockDir (casW w o x y a) := by
  cases w <;> exact ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_cmpW : BlockDir (cmpW w x y) := by
  cases w <;> exact ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_movR : BlockDir (movR rw x y) := ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_mvnR : BlockDir (mvnR rw x y) := ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_negR : BlockDir (negR rw x y) := ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_movImm (k : Nat) : BlockDir (movImm x k) := ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_csetEq : BlockDir (csetEq x) := ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_ldxp {lo : RegOrZr .W64} : BlockDir (ldxp q lo d a) := by
  cases q <;> exact ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_stxp {p : Pair} : BlockDir (stxp q st p a) := by
  cases q <;> exact ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_caspIns {c n : Pair} : BlockDir (caspIns o c n a) :=
  ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_ldpP {p : Pair} : BlockDir (ldpP p a) := ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_stpP {p : Pair} : BlockDir (stpP p a) := ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_csel {rd rs rt : XReg} :
    BlockDir (Emit.ins (.CSEL (reg .W64 rd) (reg .W64 rs) (reg .W64 rt) .EQ)) :=
  ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_cbnzW (l : Kraken.Label) : BlockDir (cbnzW st l) :=
  ⟨trivial, fun h => by simp [branchLabel?, cbnzW, Emit.ins] at h,
    fun h => by simp [branchLabel?, cbnzW, Emit.ins] at h⟩
theorem blockDir_bcond (cc : CondCode) (l : Kraken.Label) : BlockDir (bcond cc l) :=
  ⟨trivial, fun h => by simp [branchLabel?, bcond, Emit.ins] at h,
    fun h => by simp [branchLabel?, bcond, Emit.ins] at h⟩
theorem blockDir_bAlways (l : Kraken.Label) : BlockDir (bAlways l) :=
  ⟨trivial, fun h => by simp [branchLabel?, bAlways, Emit.ins] at h,
    fun h => by simp [branchLabel?, bAlways, Emit.ins] at h⟩

theorem blockDir_fenceProg (o' : Order) : ∀ d ∈ fenceProg o', BlockDir d := by
  cases o' <;> simp only [fenceProg, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] <;> exact ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_opIns (op' : RmwOp) : ∀ d ∈ opIns w op' x y a, BlockDir d := by
  cases op' <;> simp only [opIns, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] <;> (try apply And.intro) <;>
    first | exact blockDir_mvnR | exact ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_op16 (op' : RmwOp) (t r u : Pair) : ∀ d ∈ op16 op' t r u, BlockDir d := by
  cases op' <;> simp only [op16, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil,
    false_imp_iff, implies_true, and_true] <;> (repeat' apply And.intro) <;>
    first | exact blockDir_mvnR | exact ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩
theorem blockDir_lseRmw (l : LseOp) (o' : Order) :
    ∀ d ∈ lseRmw w l o' a x y st, BlockDir d := by
  cases l <;> simp only [lseRmw, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] <;> (try apply And.intro) <;>
    first | exact blockDir_lseW | exact blockDir_negR | exact blockDir_mvnR
theorem blockDir_cmpP (u v : Pair) : ∀ d ∈ cmpP u v, BlockDir d := by
  simp only [cmpP, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  exact ⟨⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩,
    ⟨trivial, fun _ => by nofix_tac, fun _ => rfl⟩⟩
theorem blockDir_movP (u v : Pair) : ∀ d ∈ movP u v, BlockDir d := by
  simp only [movP, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  exact ⟨blockDir_movR, blockDir_movR⟩

/-- **Every block's code is block code**: on every path, each directive of every request's code
is an instruction or a label, and each that is not a branch to a label encodes with no fixup. -/
theorem blockDir_prog (p : Path) (sp : InlineSpec) : ∀ d ∈ sp.prog p, BlockDir d := by
  cases sp <;> simp only [InlineSpec.prog] <;> (repeat' split) <;>
    (try simp only [loadProg, storeProg, swpProg, swapLoop, rmwLoop, casLoop, casLse, load16Loop,
      load16Casp, store16Loop, swap16Loop, swap16Casp, rmw16Loop, rmw16Casp, cas16Loop, cas16Casp,
      List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]) <;>
    (repeat' apply And.intro) <;> (repeat' split) <;>
    first
    | exact blockDir_label _
    | exact blockDir_ldrW | exact blockDir_strW | exact blockDir_ldarW | exact blockDir_ldaprW
    | exact blockDir_stlrW | exact blockDir_ldxW | exact blockDir_stxW | exact blockDir_lseW
    | exact blockDir_casW | exact blockDir_cmpW | exact blockDir_movR | exact blockDir_mvnR
    | exact blockDir_negR | exact blockDir_movImm _ | exact blockDir_csetEq
    | exact blockDir_ldxp | exact blockDir_stxp | exact blockDir_caspIns | exact blockDir_ldpP
    | exact blockDir_stpP | exact blockDir_csel | exact blockDir_cbnzW _ | exact blockDir_bcond _ _
    | exact blockDir_bAlways _
    | exact blockDir_fenceProg _
    | exact blockDir_opIns _
    | exact blockDir_op16 _ _ _ _
    | exact blockDir_lseRmw _ _
    | exact blockDir_cmpP _ _
    | exact blockDir_movP _ _

/-- A block's code has at most 32 directives. -/
theorem length_prog (p : Path) (sp : InlineSpec) : (sp.prog p).length ≤ 32 := by
  cases sp <;> simp only [InlineSpec.prog] <;> (repeat' split) <;>
    simp [loadProg, storeProg, swpProg, swapLoop, rmwLoop, casLoop, casLse, load16Loop,
      load16Casp, store16Loop, swap16Loop, swap16Casp, rmw16Loop, rmw16Casp, cas16Loop, cas16Casp,
      opIns, op16, lseRmw, fenceProg, cmpP, movP] <;> (repeat' split) <;> simp

/-- **A branch to a label encodes to one word with one fixup** against the label, of kind
`.jump26` (`b`) or `.condbr19` (`b.cond`, `cbnz`), with addend 0. -/
theorem encode_branch {d : Directive} {l : Kraken.Label} (hb : branchLabel? d = some l)
    {i : Instr} (hi : d = .instr i) {f : VerifiedAsm.Encode.Fragment RelocKind}
    (he : Encode.encode i = .ok f) :
    ∃ w k, f = Encode.wordFix w k l 0 ∧ (k = .jump26 ∨ k = .condbr19) := by
  subst hi
  unfold branchLabel? at hb
  split at hb <;> rename_i heq <;> cases hb <;>
    (simp only [Kraken.Directive.instr.injEq] at heq) <;> subst heq <;>
    simp [Encode.encode, Encode.encodeOp, Encode.branchRel, Encode.relTarget,
      Encode.Value.ofConstExpr, Encode.lin, bind, Except.bind, pure, Except.pure] at he <;>
    exact ⟨_, _, he.symm, by simp⟩

/-- A fragment with no fixup resolves to its bytes. -/
theorem resolveWith_nil {S : SymMap} {pc : Int} {f : VerifiedAsm.Encode.Fragment RelocKind}
    (h : f.fixups = []) : f.resolveWith S pc = .ok f.bytes := by
  cases f; cases h; rfl

theorem packField_ok {word : List UInt8} {v : Int} {shift lo width : Nat}
    (h0 : 0 < width) (hw : lo + width ≤ 8 * word.length) (hm : v % 2 ^ shift = 0)
    (h1 : -2 ^ (width - 1) ≤ v / 2 ^ shift) (h2 : v / 2 ^ shift < 2 ^ (width - 1)) :
    VerifiedAsm.Encode.packField word v shift lo width .signed =
      .ok (VerifiedAsm.Elf.le word.length
        (VerifiedAsm.Encode.setBits (VerifiedAsm.Encode.readLe word) lo width
          (v / 2 ^ shift))) := by
  simp [VerifiedAsm.Encode.packField, pure, Except.pure, h0, hw, hm, h1, h2]

/-- A branch relocation patches its word with a displacement that is a multiple of 4 within
`2 ^ 20` bytes (well within either field's range). -/
theorem apply_branch_ok {k : RelocKind} (hk : k = .jump26 ∨ k = .condbr19) {v : Int}
    (hm : v % 4 = 0) (h1 : -2 ^ 20 ≤ v) (h2 : v < 2 ^ 20) (w : Nat) :
    ∃ bs, k.apply v (VerifiedAsm.Elf.le 4 w) = .ok bs ∧ bs.length = 4 := by
  rcases hk with rfl | rfl
  · exact ⟨_, packField_ok (by decide) (by simp [AArch64Asm.le_length]) (by simpa using hm)
      (by simp; omega) (by simp; omega), by simp [AArch64Asm.le_length]⟩
  · exact ⟨_, packField_ok (by decide) (by simp [AArch64Asm.le_length]) (by simpa using hm)
      (by simp; omega) (by simp; omega), by simp [AArch64Asm.le_length]⟩

/-- **The relocation's value between two addresses of a unit**: the difference of `A + a` and
`A + b`, taken modulo `2 ^ 64` as `RelocKind.value` takes it, is `a - b`, wherever `A` is (a
unit placed across the signed boundary included). -/
theorem bmod_sub_addr (A : Int64) {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    Int.bmod ((A + Int64.ofNat a).toInt - (A + Int64.ofNat b).toInt) (2 ^ 64) = (a : Int) - b := by
  simp only [Int64.toInt_add, Int64.toInt_ofNat']
  generalize A.toInt = x
  rw [Int.bmod_def, Int.bmod_def, Int.bmod_def, Int.bmod_def, Int.bmod_def]
  simp only [Int64.size]
  split <;> split <;> split <;> split <;> split <;> omega

end Encoder

/-! ## Block code -/

section Labels

variable {w : Width} {d a x y st : XReg} {q : Bool} {op : AtomicOp} {o : AtomicOrder}
  {lo : RegOrZr .W64} {pr : Pair}

theorem labels_instr (i : Instr) (l : Code) :
    Kraken.Program.labels (.instr i :: l) = Kraken.Program.labels l := rfl
theorem labels_label (l' : Kraken.Label) (l : Code) :
    Kraken.Program.labels (.label l' :: l) = l' :: Kraken.Program.labels l := rfl
theorem labels_append (l₁ l₂ : Code) :
    Kraken.Program.labels (l₁ ++ l₂) = Kraken.Program.labels l₁ ++ Kraken.Program.labels l₂ :=
  List.filterMap_append
theorem labels_nil : Kraken.Program.labels ([] : Code) = [] := rfl
theorem labels_ldrW (l : Code) : Kraken.Program.labels (ldrW w d a :: l) = Kraken.Program.labels l := by
  cases w <;> rfl
theorem labels_strW (l : Code) : Kraken.Program.labels (strW w d a :: l) = Kraken.Program.labels l := by
  cases w <;> rfl
theorem labels_ldarW (l : Code) : Kraken.Program.labels (ldarW w d a :: l) = Kraken.Program.labels l := by
  cases w <;> rfl
theorem labels_ldaprW (l : Code) : Kraken.Program.labels (ldaprW w d a :: l) = Kraken.Program.labels l := by
  cases w <;> rfl
theorem labels_stlrW (l : Code) : Kraken.Program.labels (stlrW w d a :: l) = Kraken.Program.labels l := by
  cases w <;> rfl
theorem labels_ldxW (l : Code) : Kraken.Program.labels (ldxW w q d a :: l) = Kraken.Program.labels l := by
  cases w <;> cases q <;> rfl
theorem labels_stxW (l : Code) : Kraken.Program.labels (stxW w q st d a :: l) = Kraken.Program.labels l := by
  cases w <;> cases q <;> rfl
theorem labels_lseW (l : Code) : Kraken.Program.labels (lseW w op o x d a :: l) = Kraken.Program.labels l := by
  cases w <;> rfl
theorem labels_casW (l : Code) : Kraken.Program.labels (casW w o x y a :: l) = Kraken.Program.labels l := by
  cases w <;> rfl
theorem labels_cmpW (l : Code) : Kraken.Program.labels (cmpW w x y :: l) = Kraken.Program.labels l := by
  cases w <;> rfl
theorem labels_ldxp (l : Code) : Kraken.Program.labels (ldxp q lo d a :: l) = Kraken.Program.labels l := by
  cases q <;> rfl
theorem labels_stxp (l : Code) : Kraken.Program.labels (stxp q st pr a :: l) = Kraken.Program.labels l := by
  cases q <;> rfl

/-- A block's code defines the request's labels (`InlineSpec.labels`). -/
theorem labels_prog (p : Path) (sp : InlineSpec) :
    Kraken.Program.labels (sp.prog p) = sp.labels p := by
  cases sp <;> simp only [InlineSpec.prog, InlineSpec.labels] <;> (repeat' split) <;>
    simp [loadProg, storeProg, swpProg, swapLoop, rmwLoop, casLoop, casLse, load16Loop,
      load16Casp, store16Loop, swap16Loop, swap16Casp, rmw16Loop, rmw16Casp, cas16Loop,
      cas16Casp, opIns, op16, lseRmw, fenceProg, cmpP, movP, movR, mvnR, negR, movImm, csetEq,
      caspIns, ldpP, stpP, cbnzW, bcond, bAlways, Emit.ins, labels_instr, labels_label,
      labels_append, labels_nil, labels_ldrW, labels_strW, labels_ldxW, labels_stxW, labels_lseW,
      labels_casW, labels_cmpW, labels_ldxp, labels_stxp] <;> (repeat' split) <;>
    (try simp [labels_instr, labels_nil, labels_ldrW, labels_strW, labels_ldarW, labels_ldaprW,
      labels_stlrW, labels_lseW])

end Labels

/-- **What the bridge needs of a block's code**, as facts about the code alone: it reads no
relocation, its non-branch directives are their own normal forms, it is label-closed, its
directives are block code (`BlockDir`), it has at most 32 directives, and its labels are
distinct. -/
structure BlockCode (c : Code) : Prop where
  free : ∀ d ∈ c, ∀ (L : Labels) (R₁ R₂ : SymbolResolver),
    @Directive.interp L R₁ d = @Directive.interp L R₂ d
  fix : ∀ (S : SymMap), ∀ d ∈ c, branchLabel? d = none → ∀ pc, normDir S pc d = d
  closed : Program.usedLabels c ⊆ Kraken.Program.labels c
  dirs : ∀ d ∈ c, BlockDir d
  short : c.length ≤ 32
  nodup : (Kraken.Program.labels c).Nodup

/-- Every block's code is block code. -/
theorem BlockCode.of_block (b : InlineBlock) : BlockCode b.prog :=
  ⟨free_prog b, fun S => fix_prog (S := S) b, closed_prog b, blockDir_prog b.path b.spec,
    length_prog b.path b.spec, (labels_prog b.path b.spec) ▸ b.valid.2.2.1.1⟩

theorem size4_of_isCode {d : Directive} (h : IsCode d) : size4 d = 0 ∨ size4 d = 4 := by
  cases d <;> simp_all [IsCode, size4]

theorem sum_size4 : ∀ (l : Code), (∀ d ∈ l, IsCode d) →
    (l.map size4).sum % 4 = 0 ∧ (l.map size4).sum ≤ 4 * l.length
  | [], _ => by simp
  | d :: l, h => by
    have ih := sum_size4 l fun d hd => h d (List.mem_cons_of_mem _ hd)
    rcases size4_of_isCode (h d (List.mem_cons_self ..)) with e | e <;>
      simp only [List.map_cons, List.sum_cons, List.length_cons, e] <;> omega

/-- The block's own offsets are multiples of 4, at most 4 bytes a directive. -/
theorem BlockCode.sizeTo {c : Code} (hb : BlockCode c) (j : Nat) :
    sizeTo c j % 4 = 0 ∧ sizeTo c j ≤ 4 * 32 := by
  have h := sum_size4 (c.take j) fun d hd => (hb.dirs d (List.mem_of_mem_take hd)).code
  have := hb.short
  have : (c.take j).length ≤ c.length := by simp only [List.length_take]; omega
  exact ⟨h.1, by unfold Link.sizeTo; omega⟩

/-! ## The bridge by address

The A4 bridge (`AArch64Asm.Atomic.Bytes`) relates the block to a unit holding its directives,
labels included, consecutively. Here the unit `W` need only hold the block's instructions,
decoded, at their addresses: in any order of `W`'s directives, with anything that emits no
bytes (labels, comments, other code's labels) between them, and with no label of the block at
all. The block's labels enter only through the symbol map, which must resolve each to its
address (`hL`). The proof runs the contract at the block's own layout from its address `A`
(`blockPc`), on the block's normal form `normAt` (each directive decoded at its address), and
lifts that program's steps into `W` (`embeds_byAddr`): at an instruction's address both step
alike, its decoded instruction naming no label (`BlockDir.noLabel`), and inside one neither
has a directive. -/

section ByAddress

/-- A cut point: `f 0 ≤ x < f n` crosses some step `f k ≤ x < f (k + 1)` with `k < n`. -/
theorem exists_cover (f : Nat → Nat) (x : Nat) :
    ∀ n, f 0 ≤ x → x < f n → ∃ k < n, f k ≤ x ∧ x < f (k + 1)
  | 0, h0, h1 => absurd h1 (by omega)
  | n + 1, h0, h1 => by
    by_cases h : x < f n
    · obtain ⟨k, hk, h2⟩ := exists_cover f x n h0 h
      exact ⟨k, by omega, h2⟩
    · exact ⟨n, by omega, by omega, h1⟩

/-- **Nothing starts inside a directive**: in a well-formed layout, no directive of positive
size is at an address strictly inside directive `k`'s bytes. -/
theorem inside_inert {P : Code} [l : WellFormedLayout P] {k : Nat} (hk : k < P.length)
    {m : Nat} (hm0 : 0 < m) (hm : m < l.size k) :
    Kraken.ZeroSizePrefix (P.toExecutable.directivesAtAddress
      (P.toExecutable.addrOf k + Int64.ofNat m)) [] := by
  have hc : P.toExecutable.program[k]? = some {directive := P[k], size := l.size k} := by
    simp [Kraken.Layout.apply_getElem?, List.getElem?_eq_getElem hk]
  have hsucc := P.toExecutable.sizeBefore_succ hc
  simp only at hsucc
  have hlt : P.toExecutable.sizeBefore (k + 1) < 2 ^ 64 := Kraken.Program.sizeBefore_lt P (k + 1)
  refine ⟨_, (List.append_nil _).symm, fun c hc' => ?_⟩
  obtain ⟨i, rfl, hi⟩ := Kraken.Program.mem_directivesAtAddress P hc'
  show l.size i = 0
  have hli : P.toExecutable.sizeBefore i < 2 ^ 64 := Kraken.Program.sizeBefore_lt P i
  have hci : P.toExecutable.program[i.val]? = some {directive := P[i], size := l.size i} := by
    simp [Kraken.Layout.apply_getElem?]
  have hsi := P.toExecutable.sizeBefore_succ hci
  simp only at hsi
  have hli1 : P.toExecutable.sizeBefore (i.val + 1) < 2 ^ 64 :=
    Kraken.Program.sizeBefore_lt P (i.val + 1)
  have he : P.toExecutable.sizeBefore i = P.toExecutable.sizeBefore k + m := by
    unfold Kraken.Executable.addrOf at hi
    rw [Int64.add_assoc, ← Int64.ofNat_add] at hi
    have h2 := congrArg (fun x : Int64 => x.toBitVec.toNat) ((Int64.add_right_inj _).mp hi)
    simp at h2
    have hr : (Kraken.Program.toExecutable P).sizeBefore i = P.toExecutable.sizeBefore i := rfl
    omega
  apply Nat.eq_zero_of_not_pos
  intro hpos
  rcases Nat.lt_trichotomy i.val k with h | h | h
  · have := P.toExecutable.sizeBefore_mono (show i.val + 1 ≤ k by omega); omega
  · subst h; omega
  · have := P.toExecutable.sizeBefore_mono (show k + 1 ≤ i.val by omega); omega

/-- Directives naming no label behave alike under any two label maps. -/
theorem interp_labels {L₁ L₂ : Labels} {ds : List (Kraken.Sized Directive)}
    (h : ∀ c ∈ ds, c.directive.usedLabels = []) (R : SymbolResolver) (s : MachineData)
    (pc : Int64) (ret : Int64 → MachineData → Effects) :
    @Directives.interp L₁ R ds s pc ret = @Directives.interp L₂ R ds s pc ret := by
  let L₀ : Labels := ⟨fun _ => none⟩
  letI := R
  have e (L : Labels) : @Directives.interp L₀ R ds s pc ret = @Directives.interp L R ds s pc ret :=
    Directives.interp_mono (L₁ := L₀) (L₂ := L) (fun _ _ h => by cases h) ds
      (fun c hc l hl => by rw [h c hc] at hl; cases hl) s pc ret
  exact (e L₁).symm.trans (e L₂)

/-- **A program embeds in a unit holding its instructions at their addresses**: `q`, of
instructions (4 bytes each) and zero-size directives, each instruction naming no label, steps
as `W` does wherever `q` has bytes, when `W` (4-byte instructions too) holds each of `q`'s
instructions at its address. `W` may order and interleave them with anything. -/
theorem embeds_byAddr {q W : Code} [lq : WellFormedLayout q] [lW : WellFormedLayout W]
    (hcode : ∀ d ∈ q, IsCode d) (h4q : Link.A64Sized q) (h4W : Link.A64Sized W)
    (hW : ∀ (k : Nat) (ins : Instr), q[k]? = some (.instr ins) →
      ∃ k', W[k']? = some (.instr ins) ∧ W.toExecutable.addrOf k' = q.toExecutable.addrOf k)
    (hlab : ∀ (k : Nat) (ins : Instr), q[k]? = some (.instr ins) →
      Directive.usedLabels (Kraken.Directive.instr ins) = []) :
    Embeds machine q W := by
  intro R st ⟨off, hoff, hpc⟩
  show effOf (Executable.withResolver W.toExecutable R) st =
    effOf (Executable.withResolver q.toExecutable R) st
  have hsz : Kraken.Program.size q = q.toExecutable.sizeBefore q.length := by
    rw [← Kraken.Program.map_size_toExecutable_eq, Kraken.Executable.sizeBefore,
      List.take_of_length_le (by simp [Kraken.Layout.apply])]
  obtain ⟨k, hk, h1, h2⟩ := exists_cover q.toExecutable.sizeBefore off q.length
    (by unfold Kraken.Executable.sizeBefore; simp) (hsz ▸ hoff)
  have hc : q.toExecutable.program[k]? = some {directive := q[k], size := lq.size k} := by
    simp [Kraken.Layout.apply_getElem?, List.getElem?_eq_getElem hk]
  have hs := q.toExecutable.sizeBefore_succ hc
  have hqk : q[k]? = some q[k] := List.getElem?_eq_getElem hk
  obtain ⟨ins, hins⟩ : ∃ ins, q[k] = .instr ins := by
    have hcd := hcode _ (List.getElem_mem hk)
    have hpos : 0 < lq.size k := by simp only at hs; omega
    revert hpos hcd
    unfold Kraken.Layout.size
    rw [hqk]
    cases q[k] <;> simp [IsCode]
  have hqi : q[k]? = some (.instr ins) := by rw [hqk, hins]
  have hq4 : lq.size k = 4 := by
    unfold Kraken.Layout.size; rw [hqi]; exact h4q k ins hqi
  obtain ⟨k', hk', ha'⟩ := hW k ins hqi
  have hk'l : k' < W.length := (List.getElem?_eq_some_iff.mp hk').1
  have hW4 : lW.size k' = 4 := by
    unfold Kraken.Layout.size; rw [hk']; exact h4W k' ins hk'
  simp only [hq4] at hs
  have hpc' : st.pc = q.toExecutable.addrOf k +
      Int64.ofNat (off - q.toExecutable.sizeBefore k) := by
    rw [hpc, Kraken.Executable.addrOf, Int64.add_assoc, ← Int64.ofNat_add]
    congr 2; omega
  obtain ⟨s, pc⟩ := st
  simp only at hpc'
  subst hpc'
  by_cases hm : off = q.toExecutable.sizeBefore k
  · rw [hm, Nat.sub_self, show Int64.ofNat 0 = 0 from rfl, Int64.add_zero]
    have hpq := Kraken.Program.directivesAtAddress_addrOf q hqi (by omega)
    have hpw := Kraken.Program.directivesAtAddress_addrOf W hk' (by omega)
    rw [ha'] at hpw
    rw [effOf_withResolver, effOf_withResolver]
    dsimp only
    letI := R
    rw [@Directives.interp_directivesAtAddress_of_zeroSizePrefix W.toExecutable.labels R W _ _ _ hpw,
      @Directives.interp_directivesAtAddress_of_zeroSizePrefix q.toExecutable.labels R q _ _ _ hpq]
    rw [hq4, hW4]
    exact interp_labels (fun c hc => by
      simp only [List.mem_singleton] at hc; subst hc; exact hlab k ins hqi) R _ _ _
  · have hm0 : 0 < off - q.toExecutable.sizeBefore k := by omega
    rw [effOf_inert R ⟨s, _⟩ (inside_inert hk hm0 (by omega))]
    rw [show (List.toExecutable q).addrOf k = (List.toExecutable W).addrOf k' from ha'.symm]
    rw [effOf_inert R ⟨s, _⟩ (inside_inert hk'l hm0 (by omega))]

/-- **A run of an embedded program is one of the unit**: its steps at its own addresses are the
unit's (`Embeds`), and elsewhere it stutters, which a run erases. -/
theorem run_of_embeds {q W : Code} [Layout q] [Layout W] (hemb : Embeds machine q W)
    (R : SymbolResolver) {Q : MachineState → Prop} {x : MachineState}
    (h : Step.Run R q Q x) : Step.Run R W Q x := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hs _ ih =>
    by_cases hpc : Kraken.Program.ContainsAddr q s.pc
    · refine .step s mid ?_ ih
      show (effOf _ s).All mid
      rw [show effOf (Executable.withResolver W.toExecutable R) s =
        effOf (Executable.withResolver q.toExecutable R) s from hemb R s hpc]
      exact hs
    · have h' : (effOf (Executable.withResolver q.toExecutable R) s).All mid := hs
      rw [effOf_inert R s (VerifiedAsm.zeroSizePrefix_nil_of_not_containsAddr hpc)] at h'
      exact ih s h'

variable (S : SymMap) (A : Int64) (p : Code)

/-- The address of directive `j` of `p` placed at `A`, with 4-byte instructions. -/
def blockPc (j : Nat) : Int64 := A + Int64.ofNat (sizeTo p j)

/-- **`p` decoded at `A`**: each directive's normal form (`normDir`) at its address. -/
def normAt : Code := p.mapIdx fun k d => normDir S (blockPc A p k).toInt d

/-- The layout from `A`, with 4-byte instructions. -/
@[instance_reducible]
def atLayout (P : Code) (A : Int64) : Layout P where
  start := A
  instrSize _ := 4
  instrSize_pos _ := by decide

theorem addrOf_at (P : Code) (k : Nat) :
    (@List.toExecutable _ _ P (atLayout P A)).addrOf k = A + Int64.ofNat (sizeTo P k) := by
  rw [Kraken.Executable.addrOf, Link.sizeBefore_of_four _ (l := atLayout P A) (fun _ => rfl)]
  rfl

theorem length_normAt : (normAt S A p).length = p.length := by simp [normAt]

theorem getElem?_normAt (k : Nat) :
    (normAt S A p)[k]? = p[k]?.map (normDir S (blockPc A p k).toInt) := by
  simp [normAt, List.getElem?_mapIdx]

theorem map_size4_normAt : (normAt S A p).map size4 = p.map size4 := by
  apply List.ext_getElem?; intro k
  rw [List.getElem?_map, List.getElem?_map, getElem?_normAt]
  cases p[k]? with
  | none => rfl
  | some d => cases d <;> rfl

theorem sizeTo_normAt (j : Nat) : sizeTo (normAt S A p) j = sizeTo p j := by
  simp only [Link.sizeTo, List.map_take, map_size4_normAt]

theorem labels_normAt : Kraken.Program.labels (normAt S A p) = Kraken.Program.labels p :=
  filterMap_of_pointwise _ p (normAt S A p) (fun k => normDir S (blockPc A p k).toInt)
    (length_normAt S A p)
    (fun k hk => by rw [getElem?_normAt, List.getElem?_eq_getElem hk]; rfl)
    (fun k d => by cases d <;> rfl)

variable {p}

theorem isCode_normAt (hb : BlockCode p) : ∀ d ∈ normAt S A p, IsCode d := by
  intro d hd
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
  have hk' : k < p.length := length_normAt S A p ▸ hk
  have h := getElem?_normAt S A p k
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', Option.map_some,
    Option.some.injEq] at h
  rw [h]
  have := (hb.dirs _ (List.getElem_mem hk')).code
  revert this; cases p[k] <;> simp [IsCode, normDir]

/-- The normal form, laid out from `A`, is well formed. -/
@[instance_reducible]
def atWF (hb : BlockCode p) : WellFormedLayout (normAt S A p) where
  toLayout := atLayout _ A
  no_overflow := by
    rw [Link.programSize_of_four _ (l := atLayout _ A) (fun _ => rfl)]
    have := (sum_size4 _ (isCode_normAt S A hb)).2
    have := hb.short
    rw [length_normAt] at *
    omega
  unique_labels := (labels_normAt S A p) ▸ hb.nodup

theorem normal_at (hb : BlockCode p) :
    @IsNormal S p (normAt S A p) (atWF S A hb).toLayout := by
  refine ⟨length_normAt S A p, fun k hk => ?_⟩
  rw [getElem?_normAt, List.getElem?_eq_getElem hk, Option.map_some]
  congr 2
  show (blockPc A p k).toInt = ((@List.toExecutable _ _ _ (atLayout (normAt S A p) A)).addrOf k).toInt
  rw [addrOf_at, sizeTo_normAt]; rfl

/-- **What the bridge by address gives**, for block code `p` at `A` whose labels `S` resolves to
their addresses (`hL`): the normal form's layout well formed and AArch64's sizes, `p` its
decoded image (`IsNormal`), each branch target resolved to its address there, and each of its
instructions the normal form of `p`'s at its address, naming no label. -/
theorem at_facts (hb : BlockCode p)
    (hL : ∀ j l, p[j]? = some (.label l) → BranchResolves S l (blockPc A p j).toInt) :
    letI := atWF S A hb
    (∀ k (hk : k < p.length) l, branchLabel? p[k] = some l →
        BranchResolves S l (@Kraken.Labels.label! (normAt S A p).toExecutable.labels l).toInt) ∧
      ∀ k ins, (normAt S A p)[k]? = some (.instr ins) →
        Directive.usedLabels (Kraken.Directive.instr ins) = [] ∧
        ∃ ins₀, p[k]? = some (.instr ins₀) ∧ Kraken.Directive.instr ins = normDir S (blockPc A p k).toInt
          (.instr ins₀) := by
  letI := atWF S A hb
  have hS : ∀ k (hk : k < p.length) l, branchLabel? p[k] = some l →
      BranchResolves S l (@Kraken.Labels.label! (normAt S A p).toExecutable.labels l).toInt := by
    intro k hk l hbr
    obtain ⟨j', hj'⟩ := branch_target hb.closed hk hbr
    have hq : (normAt S A p)[j']? = some (.label l) := by rw [getElem?_normAt, hj']; rfl
    rw [label!_eq_addrOf hq, addrOf_at, sizeTo_normAt]
    exact hL j' l hj'
  refine ⟨hS, fun k ins hk => ?_⟩
  rw [getElem?_normAt] at hk
  obtain ⟨d, hd, hnd⟩ := Option.map_eq_some_iff.mp hk
  have hkl : k < p.length := (List.getElem?_eq_some_iff.mp hd).1
  have hpk : p[k] = d := (List.getElem?_eq_some_iff.mp hd).2
  have hbd := hb.dirs _ (List.getElem_mem hkl)
  rw [hpk] at hbd
  cases d with
  | instr ins₀ =>
    refine ⟨?_, ins₀, hd, hnd.symm⟩
    cases hbr : branchLabel? (Kraken.Directive.instr ins₀) with
    | none =>
      have := hb.fix S _ (hpk ▸ List.getElem_mem hkl) hbr (blockPc A p k).toInt
      rw [this] at hnd
      rw [← hnd]; exact hbd.noLabel hbr
    | some l =>
      have hS' := hS k hkl l (by rw [hpk]; exact hbr)
      rw [normDir_branch hbr hS'] at hnd
      rw [← hnd, disp, usedLabels_withTarget hbr]
  | label _ => cases hnd
  | byteArray _ => cases hbd.code
  | word _ _ => cases hbd.code

end ByAddress

/-! ## The contracts by address -/

section ByAddressRuns

variable {S : SymMap} {A : Int64} {p : Code}

theorem blockPc_zero : blockPc A p 0 = A := by
  simp [blockPc, Link.sizeTo]

/-- **The bridge by address, its premises**: for block code `p` at `A`, a unit `W` with
AArch64's layout (`h4W`) holding each of `p`'s instructions decoded at its address (`hW`), and
`S` resolving `p`'s labels to their addresses (`hL`): the normal form embeds in `W`, and the
layout it induces on `p` is AArch64's, with directive `j` at `blockPc A p j`. -/
theorem byAddr_facts {W : Code} [WellFormedLayout W] (h4W : Link.A64Layout W) (hb : BlockCode p)
    (hL : ∀ j l, p[j]? = some (.label l) → BranchResolves S l (blockPc A p j).toInt)
    (hW : ∀ j ins, p[j]? = some (.instr ins) → ∃ k',
      W[k']? = some (normDir S (blockPc A p j).toInt (.instr ins)) ∧
      W.toExecutable.addrOf k' = blockPc A p j) :
    letI := atWF S A hb
    Embeds machine (normAt S A p) W ∧
      @Link.A64Layout p (inducedWF p _ (normal_at S A hb)).toLayout ∧
      ∀ j, (@Kraken.Program.toExecutable _ _ p (inducedWF p _ (normal_at S A hb)).toLayout).addrOf j =
        blockPc A p j := by
  letI := atWF S A hb
  obtain ⟨-, hq⟩ := at_facts S A hb hL
  have hqA : ∀ k, (normAt S A p).toExecutable.addrOf k = blockPc A p k := fun k => by
    rw [show (normAt S A p).toExecutable.addrOf k =
      (@List.toExecutable _ _ _ (atLayout (normAt S A p) A)).addrOf k from rfl, addrOf_at,
      sizeTo_normAt]; rfl
  have hA : ∀ j, (@Kraken.Program.toExecutable _ _ p (inducedWF p _ (normal_at S A hb)).toLayout).addrOf j =
      blockPc A p j := fun j => (addrOf_induced (normal_at S A hb) j).symm.trans (hqA j)
  refine ⟨embeds_byAddr (isCode_normAt S A hb) (fun _ _ _ => rfl) h4W.1 (fun k ins hk => ?_)
    (fun k ins hk => (hq k ins hk).1), ⟨fun _ _ _ => rfl, fun j ins hj => ?_⟩, hA⟩
  · obtain ⟨-, ins₀, hp, he⟩ := hq k ins hk
    obtain ⟨k', hk', ha⟩ := hW k ins₀ hp
    exact ⟨k', he ▸ hk', ha.trans (hqA k).symm⟩
  · obtain ⟨k', hk', ha⟩ := hW j ins hj
    have := h4W.2 k' _ hk'
    rw [hA j, ← ha]; exact this

/-- **A terminating specification, by address**: every terminating specification block code `p`
meets at every layout holds of any unit `W` holding `p`'s instructions decoded at their
addresses from `A` (`byAddr_facts`'s premises), linked against any `R`: the run of `W` from `A`
reaches the block's end `blockPc A p p.length`, at the AArch64 layout of `p` from `A`. -/
theorem runs_byAddr (R : SymbolResolver) {W : Code} [WellFormedLayout W]
    (h4W : Link.A64Layout W) (hb : BlockCode p)
    (hL : ∀ j l, p[j]? = some (.label l) → BranchResolves S l (blockPc A p j).toInt)
    (hW : ∀ j ins, p[j]? = some (.instr ins) → ∃ k',
      W[k']? = some (normDir S (blockPc A p j).toInt (.instr ins)) ∧
      W.toExecutable.addrOf k' = blockPc A p j)
    {ι : Type} {P : WellFormedLayout p → ι → MachineData → Prop}
    {Q : WellFormedLayout p → ι → MachineData → MachineData → Prop}
    (hspec : ∀ (lc : WellFormedLayout p) (g : ι),
      @Kraken.FragmentSpec _ _ _ step1 p lc (P lc g) (Q lc g)) :
    ∃ lc : WellFormedLayout p, Link.A64Layout p ∧
      (∀ j ≤ p.length, p.toExecutable.addrOf j = blockPc A p j) ∧
      ∀ g s, P lc g s → Step.Run R W
        (fun st => st.pc = blockPc A p p.length ∧ Q lc g s st.data) ⟨s, A⟩ := by
  letI := atWF S A hb
  obtain ⟨hemb, h4, hA⟩ := byAddr_facts h4W hb hL hW
  obtain ⟨hS, -⟩ := at_facts S A hb hL
  refine ⟨inducedWF p _ (normal_at S A hb), h4, fun j _ => hA j, fun g s hs => ?_⟩
  have h := runs_normal R (normal_at S A hb) hb.free
    (fun k hk pc hbr => hb.fix S _ (List.getElem_mem hk) hbr pc) hS (hspec _ g) s hs
  have e : (normAt S A p).toExecutable.addrOf (normAt S A p).length = blockPc A p p.length := by
    rw [show (normAt S A p).toExecutable.addrOf (normAt S A p).length =
      (@List.toExecutable _ _ _ (atLayout (normAt S A p) A)).addrOf (normAt S A p).length from rfl,
      addrOf_at, sizeTo_normAt, length_normAt]; rfl
  rw [e] at h
  exact run_of_embeds hemb R h

/-- **A raw guarantee, by address** (`ProgressingAt`, the `Progressing` contracts' form):
guarantees block code `p` meets at every layout from its first directive, linked against every
resolver satisfying `req`, hold of `W`'s raw runs from `A`, with `runs_byAddr`'s premises. -/
theorem progressing_byAddr {W : Code} [WellFormedLayout W]
    (h4W : Link.A64Layout W) (hb : BlockCode p)
    (hL : ∀ j l, p[j]? = some (.label l) → BranchResolves S l (blockPc A p j).toInt)
    (hW : ∀ j ins, p[j]? = some (.instr ins) → ∃ k',
      W[k']? = some (normDir S (blockPc A p j).toInt (.instr ins)) ∧
      W.toExecutable.addrOf k' = blockPc A p j)
    {ι : Type} {req : SymbolResolver → Prop} {P : WellFormedLayout p → ι → MachineData → Prop}
    {I Q : WellFormedLayout p → ι → MachineData → MachineState → Prop}
    {stop : WellFormedLayout p → ι → MachineState → Prop}
    (hspec : ∀ R, req R → ∀ (lc : WellFormedLayout p) (g : ι),
      @ProgressingAt machine _ _ R p lc 0 (P lc g) (I lc g) (stop lc g) (Q lc g)) :
    ∃ lc : WellFormedLayout p, Link.A64Layout p ∧
      (∀ j ≤ p.length, p.toExecutable.addrOf j = blockPc A p j) ∧
      ∀ R, req R → ∀ g s₀, P lc g s₀ →
        Guarantee machine (Executable.withResolver W.toExecutable R) (stop lc g) (I lc g s₀)
          (Q lc g s₀) ⟨s₀, A⟩ := by
  letI := atWF S A hb
  obtain ⟨hemb, h4, hA⟩ := byAddr_facts h4W hb hL hW
  obtain ⟨hS, -⟩ := at_facts S A hb hL
  refine ⟨inducedWF p _ (normal_at S A hb), h4, fun j _ => hA j, fun R hR g s₀ hs => ?_⟩
  have h₁ := hspec R hR (inducedWF p _ (normal_at S A hb)) g s₀ hs
  have h₂ := guarantee_normal R (normal_at S A hb)
    (fun k hk pc hbr => hb.fix S _ (List.getElem_mem hk) hbr pc) hS h₁
  have h₃ := Guarantee.lift hemb R h₂
  rw [hA 0, blockPc_zero] at h₃
  exact h₃

end ByAddressRuns

/-! ## The block in a checked section entry -/

section CheckedBlock

/-- The address of label `l` of a checked program, in a link that places each section name `ls`
at `B ls`: its section name's base plus its offset at the final layout. -/
def _root_.AArch64Asm.CheckedProgram.labelAddr (c : CheckedProgram) (B : String → Int64)
    (l : Kraken.Label) : Option Int :=
  (Layout.finalLayout c.program).labels[l]?.map fun x => (B x.1 + Int64.ofNat x.2).toInt

/-- **The checked program's symbol map**: `Encode.withLink`, with the program's labels at
`labelAddr` and the link's tables `G` (GOT slots), `T` (thread-pointer offsets), `I` (their GOT
slots) and `D` (TLS descriptors). `LinkModel.symMap M (c.labelAddr B) G` is one of them. -/
def _root_.AArch64Asm.CheckedProgram.symMap (c : CheckedProgram) (B : String → Int64)
    (G T I D : Kraken.Label → Option Int) : SymMap :=
  VerifiedAsm.Encode.withLink (c.labelAddr B) G T I D

/-- A link model's symbol map, with the checked program's labels, is the checked program's, with
the model's thread-local tables. -/
theorem _root_.AArch64Asm.CheckedProgram.linkModel_symMap (c : CheckedProgram)
    (B : String → Int64) (M : Link.LinkModel) (G : Kraken.Label → Option Int) :
    M.symMap (c.labelAddr B) G = c.symMap B G (fun l => (M.tprel l).map Int64.toInt)
      (fun l => (M.gottprel l).map Int64.toInt) (fun l => (M.tlsdesc l).map Int64.toInt) := rfl

/-- **An item that emits no bytes and means nothing to the code**: `.loc`, `.cfi`, a comment or
`.comm`. Each is an empty byte array in the entry's unit (`sectionUnit`). -/
def isMeta : Item → Bool
  | .loc .. | .cfi _ | .comment _ | .comm _ => true
  | _ => false

theorem size4_meta {L : Layout.Layout} {si : Nat} {it : Item} (h : isMeta it = true) (k : Nat) :
    size4 (Link.unitDirective L si (it, k)) = 0 := by
  cases it <;> simp_all [isMeta, Link.unitDirective, size4, Link.size_zeroBytes]

/-- **The block's location, by address**: each directive `j` of `blk` is an item of `sec` at
offset `off + sizeTo blk j` of its section name. As for `Link.AccessAt`, the items need not be
consecutive: whatever emits no bytes may lie between them, and a label of the block is located
like an instruction. The block's address is `B sec.name.name + off`. -/
def BlockAt (c : CheckedProgram) (si : Nat) (sec : Section) (off : Nat) (blk : Code) : Prop :=
  ∀ j (hj : j < blk.length), ∃ k, sec.items[k]? = some (.kraken blk[j]) ∧
    (Layout.finalLayout c.program).offset (si, k) = off + sizeTo blk j

theorem sizeTo_succ {P : Code} {k : Nat} {d : Directive} (h : P[k]? = some d) :
    sizeTo P (k + 1) = sizeTo P k + size4 d := by
  simp [Link.sizeTo, List.take_add_one, h]

theorem sizeTo_cons (d : Directive) (P : Code) (j : Nat) :
    sizeTo (d :: P) (j + 1) = size4 d + sizeTo P j := by
  simp [Link.sizeTo]

variable {c : CheckedProgram} {si : Nat} {sec : Section} (hsec : c.program.sections[si]? = some sec)

include hsec in
theorem blockAt_items : ∀ (mid pre post : List Item) (ks : Code),
    sec.items = pre ++ mid ++ post → mid.filter (fun it => !isMeta it) = Emit.items ks →
    ∀ j (hj : j < ks.length), ∃ k, sec.items[k]? = some (.kraken ks[j]) ∧
      (Layout.finalLayout c.program).offset (si, k) =
        entryOffset c.program si sec + sizeTo (sectionUnit c.program si sec) pre.length +
          sizeTo ks j
  | [], _, _, ks, _, hf, j, hj => by
    have : ks = [] := by simpa [Emit.items] using hf.symm
    subst this; simp at hj
  | a :: mid, pre, post, ks, hi, hf, j, hj => by
    have hk : sec.items[pre.length]? = some a := by rw [hi]; simp
    have hlt : pre.length < sec.items.length := (List.getElem?_eq_some_iff.mp hk).1
    have hi' : sec.items = (pre ++ [a]) ++ mid ++ post := by rw [hi]; simp
    have hU : (sectionUnit c.program si sec)[pre.length]? =
        some (Link.unitDirective (Layout.finalLayout c.program) si (a, pre.length)) := by
      rw [Link.getElem?_sectionUnit, hk]; rfl
    have hs := sizeTo_succ hU
    have hlen : (pre ++ [a]).length = pre.length + 1 := by simp
    by_cases hm : isMeta a = true
    · have hf' : mid.filter (fun it => !isMeta it) = Emit.items ks := by
        simpa [List.filter_cons, hm] using hf
      obtain ⟨k, h1, h2⟩ := blockAt_items mid (pre ++ [a]) post ks hi' hf' j hj
      refine ⟨k, h1, ?_⟩
      rw [h2, hlen, hs, size4_meta hm]; omega
    · have hf' : a :: mid.filter (fun it => !isMeta it) = Emit.items ks := by
        simpa [List.filter_cons, hm] using hf
      unfold Emit.items at hf'
      obtain ⟨d, ks', rfl, had, hf''⟩ := List.map_eq_cons_iff.mp hf'.symm
      subst had
      cases j with
      | zero =>
        refine ⟨pre.length, hk, ?_⟩
        rw [← Link.sizeTo_unit c si sec hsec 0 hlt]
        simp [Link.sizeTo]
      | succ j =>
        obtain ⟨k, h1, h2⟩ := blockAt_items mid (pre ++ [.kraken d]) post ks' hi' hf''.symm j
          (by simp at hj; omega)
        refine ⟨k, by simpa using h1, ?_⟩
        rw [h2, hlen, hs, sizeTo_cons]
        simp only [Link.unitDirective]
        omega

include hsec in
/-- **A block among a section's items is located**: when the items of `sec` are `pre`, then
`mid`, then `post`, and `mid` without its byte-free metadata (`isMeta`: comments, `.loc`, `.cfi`,
`.comm`) is the block's items (`InlineBlock.items`), the block is at the offset of `mid`'s start:
the entry's start plus the unit's size before it. -/
theorem BlockAt.of_items {pre mid post : List Item} (b : InlineBlock)
    (h : sec.items = pre ++ mid ++ post) (hm : mid.filter (fun it => !isMeta it) = b.items) :
    BlockAt c si sec
      (entryOffset c.program si sec + sizeTo (sectionUnit c.program si sec) pre.length) b.prog :=
  blockAt_items hsec mid pre post b.prog h hm

variable (B : String → Int64) {off : Nat} {blk : Code}

include hsec in
/-- **A label of the block is at its place**: `labelAddr` gives label `l` of the block, at
directive `j`, the block's address plus its offset. -/
theorem labelAddr_block (hblk : BlockAt c si sec off blk) {j : Nat} {l : Kraken.Label}
    (hj : blk[j]? = some (.label l)) :
    c.labelAddr B l = some (blockPc (B sec.name.name + Int64.ofNat off) blk j).toInt := by
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨k, hit, ho⟩ := hblk j hjl
  rw [hcj] at hit
  simp only [CheckedProgram.labelAddr, c.label_at hsec hit, Option.map_some, ho, blockPc,
    Int64.ofNat_add, Int64.add_assoc]

include hsec in
/-- **Each instruction of the block resolves at its address** under the checked program's
symbol map: it encodes (the checker's `encode_ok`); a non-branch has no fixup; a branch's target
is a label of the block (it is closed), within `4 * 32` bytes, a multiple of 4 away. -/
theorem resolve_block (G T I D : Kraken.Label → Option Int) (hb : BlockCode blk)
    (hblk : BlockAt c si sec off blk) {j : Nat} {i : Instr} (hj : blk[j]? = some (.instr i)) :
    ∃ f bs, Encode.encode i = .ok f ∧
      f.resolveWith (c.symMap B G T I D)
        (blockPc (B sec.name.name + Int64.ofNat off) blk j).toInt = .ok bs := by
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨k, hit, -⟩ := hblk j hjl
  rw [hcj] at hit
  obtain ⟨f, he⟩ := c.encode_ok (List.mem_of_getElem? hsec) (List.mem_of_getElem? hit)
  refine ⟨f, ?_⟩
  have hd := hb.dirs _ (List.getElem_mem hjl)
  cases hbr : branchLabel? blk[j] with
  | none => exact ⟨_, he, resolveWith_nil (hd.noFix hbr i hcj f he)⟩
  | some l =>
    obtain ⟨w, kd, rfl, hkd⟩ := encode_branch hbr hcj he
    obtain ⟨j', hj'⟩ := branch_target hb.closed hjl hbr
    have hx := labelAddr_block hsec B hblk hj'
    have h1 := hb.sizeTo j
    have h2 := hb.sizeTo j'
    let A := B sec.name.name + Int64.ofNat off
    have hv : kd.value ((blockPc A blk j').toInt + 0) ((blockPc A blk j).toInt) =
        (sizeTo blk j' : Int) - sizeTo blk j := by
      rw [Int.add_zero, blockPc, blockPc, ← bmod_sub_addr _ (by omega) (by omega)]
      rcases hkd with rfl | rfl <;> rfl
    obtain ⟨bs, hap, hl⟩ := apply_branch_ok hkd (v := (sizeTo blk j' : Int) - sizeTo blk j)
      (by omega) (by omega) (by omega) w
    refine ⟨bs, he, Link.resolveWith_wordFix_ok (x := (blockPc A blk j').toInt) ?_
      (fun _ => rfl) ?_ (by rw [hv]; exact hap) hl⟩
    · rcases hkd with rfl | rfl <;> exact hx
    · rcases hkd with rfl | rfl <;> rfl

include hsec in
/-- **Each instruction of the block is in the entry's code at its address** (`packUnit`, the
entry's directives that emit bytes, from a section name placed at `B`), and resolves there. -/
theorem word_block (G T I D : Kraken.Label → Option Int) (hb : BlockCode blk)
    (hblk : BlockAt c si sec off blk) {j : Nat} {i : Instr} (hj : blk[j]? = some (.instr i)) :
    ∃ n, (Link.packUnit c.program si sec)[n]? = some (.instr i) ∧
      (@List.toExecutable _ _ _ (Link.packLayout c si sec (B sec.name.name))).addrOf n =
        blockPc (B sec.name.name + Int64.ofNat off) blk j ∧
      ∃ f bs, Encode.encode i = .ok f ∧
        f.resolveWith (c.symMap B G T I D)
          (blockPc (B sec.name.name + Int64.ofNat off) blk j).toInt = .ok bs := by
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨k, hit, ho⟩ := hblk j hjl
  rw [hcj] at hit
  have hU := Link.sectionUnit_kraken (p := c.program) (si := si) hit
  have hk := (List.getElem?_eq_some_iff.mp hit).1
  refine ⟨_, Link.pack_get hU (by simp [size4]), ?_, resolve_block hsec B G T I D hb hblk hj⟩
  rw [Link.addrOf_pack, Link.packUnit, Link.sizeTo_pack hU (by simp [size4]), Int64.add_assoc,
    ← Int64.ofNat_add, Link.sizeTo_unit c si sec hsec 0 hk, ho, blockPc, Int64.ofNat_add,
    Int64.add_assoc]

include hsec in
/-- **The bridge's instruction premise, from linked-word agreement**: a unit `W` holding the
decode of an image `img`'s word at each of the block's instructions, at its address (`hW`),
where `img`'s words are the modelled image's (`hagree`), holds each instruction decoded at its
address (the premise of `runs_byAddr`). -/
theorem agree_words (G T I D : Kraken.Label → Option Int) (hb : BlockCode blk)
    (hblk : BlockAt c si sec off blk) (W : Code) [Layout W] (img : Int → UInt8)
    (hagree : ∀ j ins, blk[j]? = some (.instr ins) →
      imageWord img (blockPc (B sec.name.name + Int64.ofNat off) blk j).toInt =
        imageWord (@image (c.symMap B G T I D) (Link.packUnit c.program si sec)
          (Link.packLayout c si sec (B sec.name.name)))
          (blockPc (B sec.name.name + Int64.ofNat off) blk j).toInt)
    (hW : ∀ j ins, blk[j]? = some (.instr ins) → ∀ d',
      Decode.decodeBytes (imageWord img (blockPc (B sec.name.name + Int64.ofNat off) blk j).toInt) =
        some d' → ∃ k', W[k']? = some (.instr d') ∧
          W.toExecutable.addrOf k' = blockPc (B sec.name.name + Int64.ofNat off) blk j)
    (j : Nat) (ins : Instr) (hj : blk[j]? = some (.instr ins)) :
    ∃ k', W[k']? = some (normDir (c.symMap B G T I D)
        (blockPc (B sec.name.name + Int64.ofNat off) blk j).toInt (.instr ins)) ∧
      W.toExecutable.addrOf k' = blockPc (B sec.name.name + Int64.ofNat off) blk j := by
  letI := Link.packLayout c si sec (B sec.name.name)
  obtain ⟨n, hn, ha, f, bs, he, hr⟩ := word_block hsec B G T I D hb hblk hj
  have hpc : pcOf (Link.packUnit c.program si sec) n =
      (blockPc (B sec.name.name + Int64.ofNat off) blk j).toInt := congrArg Int64.toInt ha
  have hw := Link.image_word (c.symMap B G T I D) (Link.packUnit c.program si sec)
    (Link.size_pack_lt c si sec hsec _) hn rfl he (hpc ▸ hr)
  rw [hpc] at hw
  have hd := Decode.Inverse.encode_resolveWith_decode he hr
  obtain ⟨k', hk', hak⟩ := hW j ins hj _ (by rw [hagree j ins hj, hw]; exact hd)
  refine ⟨k', ?_, hak⟩
  rw [hk']
  simp only [normDir, Decode.normalise, he, hr]

include hsec in
/-- **The `_agree` forms' word premise on the modelled link**: the entry's code decoded under the
checked program's symbol map holds the decode of the modelled image's word at each of the
block's instructions, at its address. -/
theorem decoded_words (G T I D : Kraken.Label → Option Int) (hb : BlockCode blk)
    (hblk : BlockAt c si sec off blk) (j : Nat) (ins : Instr) (hj : blk[j]? = some (.instr ins))
    (d' : Instr) :
    letI := Link.packWF c si sec hsec (B sec.name.name)
    letI := decodedWF (c.symMap B G T I D) (Link.packUnit c.program si sec)
    Decode.decodeBytes (imageWord (image (c.symMap B G T I D) (Link.packUnit c.program si sec))
        (blockPc (B sec.name.name + Int64.ofNat off) blk j).toInt) = some d' →
      ∃ k', (decoded (c.symMap B G T I D) (Link.packUnit c.program si sec))[k']? =
          some (.instr d') ∧
        (decoded (c.symMap B G T I D) (Link.packUnit c.program si sec)).toExecutable.addrOf k' =
          blockPc (B sec.name.name + Int64.ofNat off) blk j := by
  letI : Layout (Link.packUnit c.program si sec) := Link.packLayout c si sec (B sec.name.name)
  intro hd
  obtain ⟨n, hn, ha, f, bs, he, hr⟩ := word_block hsec B G T I D hb hblk hj
  have hpc : pcOf (Link.packUnit c.program si sec) n =
      (blockPc (B sec.name.name + Int64.ofNat off) blk j).toInt := congrArg Int64.toInt ha
  have hw := Link.image_word (c.symMap B G T I D) (Link.packUnit c.program si sec)
    (Link.size_pack_lt c si sec hsec _) hn rfl he (hpc ▸ hr)
  obtain ⟨d'', hd'', hdec⟩ := Link.decoded_get (c.symMap B G T I D) (Link.packUnit c.program si sec)
    hn rfl he (hpc ▸ hr)
  rw [hpc] at hw
  rw [hw, hd''] at hd
  cases hd
  exact ⟨n, hdec, (Link.addrOf_decoded _ _ n).trans ha⟩

include hsec in
/-- **The bridge's instruction premise on the modelled link**: the entry's code decoded under
the checked program's symbol map holds each of the block's instructions decoded at its
address. -/
theorem checked_words (G T I D : Kraken.Label → Option Int) (hb : BlockCode blk)
    (hblk : BlockAt c si sec off blk) (j : Nat) (ins : Instr) (hj : blk[j]? = some (.instr ins)) :
    letI := Link.packWF c si sec hsec (B sec.name.name)
    letI := decodedWF (c.symMap B G T I D) (Link.packUnit c.program si sec)
    ∃ k', (decoded (c.symMap B G T I D) (Link.packUnit c.program si sec))[k']? =
        some (normDir (c.symMap B G T I D)
          (blockPc (B sec.name.name + Int64.ofNat off) blk j).toInt (.instr ins)) ∧
      (decoded (c.symMap B G T I D) (Link.packUnit c.program si sec)).toExecutable.addrOf k' =
        blockPc (B sec.name.name + Int64.ofNat off) blk j := by
  letI := Link.packWF c si sec hsec (B sec.name.name)
  letI := decodedWF (c.symMap B G T I D) (Link.packUnit c.program si sec)
  exact agree_words hsec B G T I D hb hblk _ _ (fun _ _ _ => rfl)
    (decoded_words hsec B G T I D hb hblk) j ins hj

end CheckedBlock

/-! ## The theorems on a checked entry -/

section CheckedTheorems

variable {c : CheckedProgram} {si : Nat} {sec : Section} (hsec : c.program.sections[si]? = some sec)
  (B : String → Int64) (hbase : (B sec.name.name).toBitVec.toNat % 4 = 0)
  (G T I D : Kraken.Label → Option Int) {off : Nat}

include hsec in
theorem labels_resolve {blk : Code} (hblk : BlockAt c si sec off blk) (j : Nat) (l : Kraken.Label)
    (hj : blk[j]? = some (.label l)) :
    BranchResolves (c.symMap B G T I D) l (blockPc (B sec.name.name + Int64.ofNat off) blk j).toInt :=
  have hx := labelAddr_block hsec B hblk hj
  ⟨hx, hx⟩

include hsec hbase in
/-- **A block's terminating specification on a checked entry, in the modelled link**: for an
atomic block located by address at offset `off` of entry `si` (`BlockAt`; comments and other
byte-free metadata may lie among its items), every terminating specification the block meets at
every layout holds of the entry's code (`packUnit`) decoded under the checked program's symbol
map, from the block's address `A = B sec.name.name + off` to its end, linked against any
resolver, at the AArch64 layout that gives the block's directive `j` the address
`blockPc A b.prog j`. The premises left are the location and the section name's base being a
multiple of 4 (`hbase`; `LinkModel.Placed` gives it for a section holding an instruction): the
image, the label resolution, the branch range and the layout are the program's. -/
theorem block_runs_checked (b : InlineBlock) (hblk : BlockAt c si sec off b.prog)
    (R : SymbolResolver) {ι : Type} {P : WellFormedLayout b.prog → ι → MachineData → Prop}
    {Q : WellFormedLayout b.prog → ι → MachineData → MachineData → Prop}
    (hspec : ∀ (lb : WellFormedLayout b.prog) (g : ι),
      @Kraken.FragmentSpec _ _ _ step1 b.prog lb (P lb g) (Q lb g)) :
    let S := c.symMap B G T I D
    let A := B sec.name.name + Int64.ofNat off
    letI := Link.packWF c si sec hsec (B sec.name.name)
    letI := decodedWF S (Link.packUnit c.program si sec)
    ∃ lb : WellFormedLayout b.prog, Link.A64Layout b.prog ∧
      (∀ j ≤ b.prog.length, b.prog.toExecutable.addrOf j = blockPc A b.prog j) ∧
      ∀ g s, P lb g s → Step.Run R (decoded S (Link.packUnit c.program si sec))
        (fun st => st.pc = blockPc A b.prog b.prog.length ∧ Q lb g s st.data) ⟨s, A⟩ := by
  intro S A
  letI := Link.packWF c si sec hsec (B sec.name.name)
  letI := decodedWF S (Link.packUnit c.program si sec)
  have hb := BlockCode.of_block b
  exact runs_byAddr R (Link.a64_decoded S _ (Link.a64_pack c si sec hsec _ hbase)) hb
    (labels_resolve hsec B G T I D hblk) (checked_words hsec B G T I D hb hblk) hspec

include hsec hbase in
/-- **A block's `Verified` contract on a checked entry, in the modelled link**: as
`block_runs_checked`, for a contract whose code is the block's (`hV`), with its clobbers. -/
theorem block_runs_verified_checked (b : InlineBlock) {Gh : Type} (V : Verified Gh)
    (hV : V.prog = b.prog) (hblk : BlockAt c si sec off V.prog) (R : SymbolResolver) :
    let S := c.symMap B G T I D
    let A := B sec.name.name + Int64.ofNat off
    letI := Link.packWF c si sec hsec (B sec.name.name)
    letI := decodedWF S (Link.packUnit c.program si sec)
    ∃ lv : WellFormedLayout V.prog, Link.A64Layout V.prog ∧
      (∀ j ≤ V.prog.length, V.prog.toExecutable.addrOf j = blockPc A V.prog j) ∧
      ∀ g s, V.pre lv g s → Step.Run R (decoded S (Link.packUnit c.program si sec))
        (fun st => st.pc = blockPc A V.prog V.prog.length ∧
          V.post lv g s st.data ∧ Clobbers.Agree V.clobbers s st.data) ⟨s, A⟩ := by
  intro S A
  letI := Link.packWF c si sec hsec (B sec.name.name)
  letI := decodedWF S (Link.packUnit c.program si sec)
  have hb : BlockCode V.prog := hV ▸ BlockCode.of_block b
  exact runs_byAddr R (Link.a64_decoded S _ (Link.a64_pack c si sec hsec _ hbase)) hb
    (labels_resolve hsec B G T I D hblk) (checked_words hsec B G T I D hb hblk) V.spec

include hsec hbase in
/-- **A retrying block's `Progressing` contract on a checked entry, in the modelled link**: for a
contract whose code is the block's (`hV`; `exchangeP`, `fetchOpP`, `compareExchangeP`), at the
AArch64 layout that gives the block's directive `j` the address `blockPc A V.prog j`, the raw
runs of the entry's decoded code from `A`, linked against every resolver satisfying the
contract's requirement, are safe (no rejection, the invariant, and at the first stop the
postcondition and the clobbers) and live under the rely (`Run.FinFail`, a premise of each
invocation). The premises are `block_runs_checked`'s. -/
theorem block_runs_progressing_checked (b : InlineBlock) {Gh : Type} (V : Progressing machine Gh)
    (hV : V.prog = b.prog) (hblk : BlockAt c si sec off V.prog) :
    let S := c.symMap B G T I D
    let A := B sec.name.name + Int64.ofNat off
    letI := Link.packWF c si sec hsec (B sec.name.name)
    letI := decodedWF S (Link.packUnit c.program si sec)
    ∃ lv : WellFormedLayout V.prog, Link.A64Layout V.prog ∧
      (∀ j ≤ V.prog.length, V.prog.toExecutable.addrOf j = blockPc A V.prog j) ∧
      ∀ R, V.req R → ∀ g s₀, V.pre lv g s₀ →
        Guarantee machine (Executable.withResolver
            (decoded S (Link.packUnit c.program si sec)).toExecutable R) (V.stop lv g)
          (V.inv lv g s₀) (fun st => V.post lv g s₀ st ∧ Clobbers.Agree V.clobbers s₀ st.data)
          ⟨s₀, A⟩ := by
  intro S A
  letI := Link.packWF c si sec hsec (B sec.name.name)
  letI := decodedWF S (Link.packUnit c.program si sec)
  have hb : BlockCode V.prog := hV ▸ BlockCode.of_block b
  exact progressing_byAddr (Link.a64_decoded S _ (Link.a64_pack c si sec hsec _ hbase)) hb
    (labels_resolve hsec B G T I D hblk) (checked_words hsec B G T I D hb hblk) V.spec

/-! ## The ELF-facing forms -/

include hsec in
/-- **A block's terminating specification in the linked output, from linked-word agreement**:
the ELF-facing form of `block_runs_checked`. `W` is any unit the processor runs from a linked
image `img`, with AArch64's layout (`h4W`), holding the decode of `img`'s word at each of the
block's instructions at that instruction's address (`hW`), in any order and among anything
else; it need hold none of the block's labels. The one premise tying `img` to the model is
linked-word agreement (`hagree`): `img`'s words at the block's instructions are the modelled
image's (`image` of the entry's code). -/
theorem block_runs_agree (b : InlineBlock) (hblk : BlockAt c si sec off b.prog)
    (W : Code) [WellFormedLayout W] (h4W : Link.A64Layout W) (img : Int → UInt8)
    (hagree : ∀ j ins, b.prog[j]? = some (.instr ins) →
      imageWord img (blockPc (B sec.name.name + Int64.ofNat off) b.prog j).toInt =
        imageWord (@image (c.symMap B G T I D) (Link.packUnit c.program si sec)
          (Link.packLayout c si sec (B sec.name.name)))
          (blockPc (B sec.name.name + Int64.ofNat off) b.prog j).toInt)
    (hW : ∀ j ins, b.prog[j]? = some (.instr ins) → ∀ d',
      Decode.decodeBytes
          (imageWord img (blockPc (B sec.name.name + Int64.ofNat off) b.prog j).toInt) =
        some d' → ∃ k', W[k']? = some (.instr d') ∧
          W.toExecutable.addrOf k' = blockPc (B sec.name.name + Int64.ofNat off) b.prog j)
    (R : SymbolResolver) {ι : Type} {P : WellFormedLayout b.prog → ι → MachineData → Prop}
    {Q : WellFormedLayout b.prog → ι → MachineData → MachineData → Prop}
    (hspec : ∀ (lb : WellFormedLayout b.prog) (g : ι),
      @Kraken.FragmentSpec _ _ _ step1 b.prog lb (P lb g) (Q lb g)) :
    let A := B sec.name.name + Int64.ofNat off
    ∃ lb : WellFormedLayout b.prog, Link.A64Layout b.prog ∧
      (∀ j ≤ b.prog.length, b.prog.toExecutable.addrOf j = blockPc A b.prog j) ∧
      ∀ g s, P lb g s → Step.Run R W
        (fun st => st.pc = blockPc A b.prog b.prog.length ∧ Q lb g s st.data) ⟨s, A⟩ := by
  have hb := BlockCode.of_block b
  exact runs_byAddr R h4W hb (labels_resolve hsec B G T I D hblk)
    (agree_words hsec B G T I D hb hblk W img hagree hW) hspec

include hsec in
/-- **A block's `Verified` contract in the linked output, from linked-word agreement**: the
ELF-facing form of `block_runs_verified_checked`, with `block_runs_agree`'s premises. -/
theorem block_runs_verified_agree (b : InlineBlock) {Gh : Type} (V : Verified Gh)
    (hV : V.prog = b.prog) (hblk : BlockAt c si sec off V.prog)
    (W : Code) [WellFormedLayout W] (h4W : Link.A64Layout W) (img : Int → UInt8)
    (hagree : ∀ j ins, V.prog[j]? = some (.instr ins) →
      imageWord img (blockPc (B sec.name.name + Int64.ofNat off) V.prog j).toInt =
        imageWord (@image (c.symMap B G T I D) (Link.packUnit c.program si sec)
          (Link.packLayout c si sec (B sec.name.name)))
          (blockPc (B sec.name.name + Int64.ofNat off) V.prog j).toInt)
    (hW : ∀ j ins, V.prog[j]? = some (.instr ins) → ∀ d',
      Decode.decodeBytes
          (imageWord img (blockPc (B sec.name.name + Int64.ofNat off) V.prog j).toInt) =
        some d' → ∃ k', W[k']? = some (.instr d') ∧
          W.toExecutable.addrOf k' = blockPc (B sec.name.name + Int64.ofNat off) V.prog j)
    (R : SymbolResolver) :
    let A := B sec.name.name + Int64.ofNat off
    ∃ lv : WellFormedLayout V.prog, Link.A64Layout V.prog ∧
      (∀ j ≤ V.prog.length, V.prog.toExecutable.addrOf j = blockPc A V.prog j) ∧
      ∀ g s, V.pre lv g s → Step.Run R W
        (fun st => st.pc = blockPc A V.prog V.prog.length ∧
          V.post lv g s st.data ∧ Clobbers.Agree V.clobbers s st.data) ⟨s, A⟩ := by
  have hb : BlockCode V.prog := hV ▸ BlockCode.of_block b
  exact runs_byAddr R h4W hb (labels_resolve hsec B G T I D hblk)
    (agree_words hsec B G T I D hb hblk W img hagree hW) V.spec

include hsec in
/-- **A retrying block's `Progressing` contract in the linked output, from linked-word
agreement**: the ELF-facing form of `block_runs_progressing_checked`, with `block_runs_agree`'s
premises: the raw runs of `W` from the block's address are safe and live under the rely. -/
theorem block_runs_progressing_agree (b : InlineBlock) {Gh : Type} (V : Progressing machine Gh)
    (hV : V.prog = b.prog) (hblk : BlockAt c si sec off V.prog)
    (W : Code) [WellFormedLayout W] (h4W : Link.A64Layout W) (img : Int → UInt8)
    (hagree : ∀ j ins, V.prog[j]? = some (.instr ins) →
      imageWord img (blockPc (B sec.name.name + Int64.ofNat off) V.prog j).toInt =
        imageWord (@image (c.symMap B G T I D) (Link.packUnit c.program si sec)
          (Link.packLayout c si sec (B sec.name.name)))
          (blockPc (B sec.name.name + Int64.ofNat off) V.prog j).toInt)
    (hW : ∀ j ins, V.prog[j]? = some (.instr ins) → ∀ d',
      Decode.decodeBytes
          (imageWord img (blockPc (B sec.name.name + Int64.ofNat off) V.prog j).toInt) =
        some d' → ∃ k', W[k']? = some (.instr d') ∧
          W.toExecutable.addrOf k' = blockPc (B sec.name.name + Int64.ofNat off) V.prog j) :
    let A := B sec.name.name + Int64.ofNat off
    ∃ lv : WellFormedLayout V.prog, Link.A64Layout V.prog ∧
      (∀ j ≤ V.prog.length, V.prog.toExecutable.addrOf j = blockPc A V.prog j) ∧
      ∀ R, V.req R → ∀ g s₀, V.pre lv g s₀ →
        Guarantee machine (Executable.withResolver W.toExecutable R) (V.stop lv g)
          (V.inv lv g s₀) (fun st => V.post lv g s₀ st ∧ Clobbers.Agree V.clobbers s₀ st.data)
          ⟨s₀, A⟩ := by
  have hb : BlockCode V.prog := hV ▸ BlockCode.of_block b
  exact progressing_byAddr h4W hb (labels_resolve hsec B G T I D hblk)
    (agree_words hsec B G T I D hb hblk W img hagree hW) V.spec

end CheckedTheorems

end AArch64Asm.Atomic.Bytes
