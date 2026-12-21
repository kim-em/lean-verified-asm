/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.Bytes
public import AArch64Asm.Link.Checked

/-!
# Atomics on AArch64: the block in a checked program

`AArch64Asm.Atomic.Bytes` carries an atomic block's contracts to the decoded image of an
arbitrary link unit `W`, from three premises on `W`: the image-byte match (`ImageMatchL`), the
resolution of the block's labels (`LabelsAt`) and the AArch64 layout (`Link.A64Layout`). This
file proves them for a block among the items of a section entry of a checked program, in the
unit `Link/Checked.lean` builds from the entry (`sectionUnit`), decoded under the checked
program's symbol map (`CheckedProgram.symMap`), so that only genuine premises remain.

* **The encoder on block code.** Every directive of every block is an instruction or a label
  (`IsCode`); every non-branch instruction encodes to a fragment with no fixup (`NoFix`), and a
  branch to a label (`b`, `b.cond`, `cbnz`) to one word with one fixup, of kind `.jump26` or
  `.condbr19`, against the label (`encode_branch`). `blockDir_prog` proves both for every path
  of every request; `length_prog` bounds a block's code by 32 directives. `BlockCode` collects
  what the bridge needs of a block's code (`BlockCode.of_block`).
* **The checked program's symbol map.** `CheckedProgram.labelAddr c B`: each label at its
  section name's base `B ls` plus its offset at the final layout (`Layout.finalLayout`, unique
  by `CheckedProgram.label_at`); `CheckedProgram.symMap c B G T I D` is `Encode.withLink` with
  those addresses and any tables (`LinkModel.symMap M (c.labelAddr B) G` is one of them,
  `CheckedProgram.linkModel_symMap`).
* **The location.** `BlockAt sec k blk`: the block's directives are the entry's items from `k`,
  consecutively. Its labels have no bytes of their own, so the block is located by its first
  item, and its addresses are computed: directive `j` is at `itemAddr … k` plus the block's own
  4-byte-instruction offset `sizeTo blk j` (`addrOf_block`).
* **The premises, discharged** (`checked_unit`). The branch range comes from the block's own
  size: a block's branch and its target are within `4 * 32` bytes of each other, and the
  relocation's value is taken modulo `2 ^ 64` (`RelocKind.value`, as the linker's), so it is
  their offset difference at every base, a block placed across the signed boundary included
  (`bmod_sub_addr`). `hbase` (the section name's base a multiple of 4, the link's placement) gives
  the AArch64 layout.
* **The theorems.** `block_runs_checked` (a terminating specification),
  `block_runs_verified_checked` (a `Verified` contract) and `block_runs_progressing_checked` (a
  `Progressing` contract: safety, and liveness under the rely, of the raw runs) on the decoded
  unit of the entry, `decoded (c.symMap B G T I D) (sectionUnit c.program si sec)`, from the
  block's address. Their premises are the block's location, `hbase` and the run-time ones.
* **The ELF-facing forms** (`block_runs_agree`, `block_runs_verified_agree`,
  `block_runs_progressing_agree`): the same contracts on any unit `W` run from a linked image
  `img`, which holds the block from its own index `w` at the block's addresses (`hpc`), with its
  labels (`hlab`) and the decode of `img`'s words at its instructions (`hW`), and has at least
  `w` directives (`hwl`, which the others imply unless the block is empty, as a relaxed fence
  is). The one premise
  tying `img` to the model is **linked-word agreement** (`hagree`): `img`'s words at the block's
  instructions are the modelled image's (`ImageMatchL.of_agree`).

**Scope.** As in `Link/Checked.lean`: the `_checked` theorems are about the modelled link
(`image`, `decoded`: each fragment resolved in place), not GNU `ld`'s output; the `_agree`
forms take the agreement with that output as their premise. A block's only references are its
branches to its own labels, which `as` resolves itself, so `hagree` is not expected to fail for
a block as it can for a TLS sequence that `ld` relaxes; no theorem says so, and no test checks
it directly (the encoding oracle, step 20.6, compares `as`'s bytes, not `ld`'s).
-/

@[expose] public section

open Kraken (WellFormedLayout Layout Labels)
open Kraken.AArch64
open VerifiedAsm (Guarantee ProgressingAt Progressing Verified)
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
  ⟨trivial, fun _ _ h => by cases h⟩
theorem blockDir_ldrW : BlockDir (ldrW w d a) := by
  cases w <;> exact ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_strW : BlockDir (strW w d a) := by
  cases w <;> exact ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_ldarW : BlockDir (ldarW w d a) := by
  cases w <;> exact ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_ldaprW : BlockDir (ldaprW w d a) := by
  cases w <;> exact ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_stlrW : BlockDir (stlrW w d a) := by
  cases w <;> exact ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_ldxW : BlockDir (ldxW w q d a) := by
  cases w <;> cases q <;> exact ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_stxW : BlockDir (stxW w q st d a) := by
  cases w <;> cases q <;> exact ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_lseW : BlockDir (lseW w op o x d a) := by
  cases w <;> exact ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_casW : BlockDir (casW w o x y a) := by
  cases w <;> exact ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_cmpW : BlockDir (cmpW w x y) := by
  cases w <;> exact ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_movR : BlockDir (movR rw x y) := ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_mvnR : BlockDir (mvnR rw x y) := ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_negR : BlockDir (negR rw x y) := ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_movImm (k : Nat) : BlockDir (movImm x k) := ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_csetEq : BlockDir (csetEq x) := ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_ldxp {lo : RegOrZr .W64} : BlockDir (ldxp q lo d a) := by
  cases q <;> exact ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_stxp {p : Pair} : BlockDir (stxp q st p a) := by
  cases q <;> exact ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_caspIns {c n : Pair} : BlockDir (caspIns o c n a) :=
  ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_ldpP {p : Pair} : BlockDir (ldpP p a) := ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_stpP {p : Pair} : BlockDir (stpP p a) := ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_csel {rd rs rt : XReg} :
    BlockDir (Emit.ins (.CSEL (reg .W64 rd) (reg .W64 rs) (reg .W64 rt) .EQ)) :=
  ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_cbnzW (l : Kraken.Label) : BlockDir (cbnzW st l) :=
  ⟨trivial, fun h => by simp [branchLabel?, cbnzW, Emit.ins] at h⟩
theorem blockDir_bcond (cc : CondCode) (l : Kraken.Label) : BlockDir (bcond cc l) :=
  ⟨trivial, fun h => by simp [branchLabel?, bcond, Emit.ins] at h⟩
theorem blockDir_bAlways (l : Kraken.Label) : BlockDir (bAlways l) :=
  ⟨trivial, fun h => by simp [branchLabel?, bAlways, Emit.ins] at h⟩

theorem blockDir_fenceProg (o' : Order) : ∀ d ∈ fenceProg o', BlockDir d := by
  cases o' <;> simp only [fenceProg, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] <;> exact ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_opIns (op' : RmwOp) : ∀ d ∈ opIns w op' x y a, BlockDir d := by
  cases op' <;> simp only [opIns, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] <;> (try apply And.intro) <;>
    first | exact blockDir_mvnR | exact ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_op16 (op' : RmwOp) (t r u : Pair) : ∀ d ∈ op16 op' t r u, BlockDir d := by
  cases op' <;> simp only [op16, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil,
    false_imp_iff, implies_true, and_true] <;> (repeat' apply And.intro) <;>
    first | exact blockDir_mvnR | exact ⟨trivial, fun _ => by nofix_tac⟩
theorem blockDir_lseRmw (l : LseOp) (o' : Order) :
    ∀ d ∈ lseRmw w l o' a x y st, BlockDir d := by
  cases l <;> simp only [lseRmw, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] <;> (try apply And.intro) <;>
    first | exact blockDir_lseW | exact blockDir_negR | exact blockDir_mvnR
theorem blockDir_cmpP (u v : Pair) : ∀ d ∈ cmpP u v, BlockDir d := by
  simp only [cmpP, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  exact ⟨⟨trivial, fun _ => by nofix_tac⟩, ⟨trivial, fun _ => by nofix_tac⟩⟩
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

/-- **What the bridge needs of a block's code**, as facts about the code alone: it reads no
relocation, its non-branch directives are their own normal forms, it is label-closed, its
directives are block code (`BlockDir`), and it has at most 32 directives. -/
structure BlockCode (c : Code) : Prop where
  free : ∀ d ∈ c, ∀ (L : Labels) (R₁ R₂ : SymbolResolver),
    @Directive.interp L R₁ d = @Directive.interp L R₂ d
  fix : ∀ (S : SymMap), ∀ d ∈ c, branchLabel? d = none → ∀ pc, normDir S pc d = d
  closed : Program.usedLabels c ⊆ Kraken.Program.labels c
  dirs : ∀ d ∈ c, BlockDir d
  short : c.length ≤ 32

/-- Every block's code is block code. -/
theorem BlockCode.of_block (b : InlineBlock) : BlockCode b.prog :=
  ⟨free_prog b, fun S => fix_prog (S := S) b, closed_prog b, blockDir_prog b.path b.spec,
    length_prog b.path b.spec⟩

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

/-! ## The block in a checked section entry -/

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

/-- **The block's location**: its directives are the items of `sec` from `k`, consecutively. -/
def BlockAt (sec : Section) (k : Nat) (blk : Code) : Prop :=
  k + blk.length ≤ sec.items.length ∧
    ∀ j (hj : j < blk.length), sec.items[k + j]? = some (.kraken blk[j])

/-- A section whose items are `pre`, then the block's items (`InlineBlock.items`), holds the
block from `pre.length`. -/
theorem BlockAt.of_append {sec : Section} {pre post : List Item} {b : InlineBlock}
    (h : sec.items = pre ++ b.items ++ post) : BlockAt sec pre.length b.prog := by
  have hl : b.items.length = b.prog.length := by simp [InlineBlock.items, Emit.items]
  refine ⟨by rw [h]; simp only [List.length_append]; omega, fun j hj => ?_⟩
  rw [h, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by omega)]
  simp [InlineBlock.items, Emit.items, hj]

/-- The address of item `k` of entry `si` (its end, for `k` the entry's length), in a section
name placed at `base`. -/
def itemAddr (p : Program) (si : Nat) (s : Section) (base : Int64) (k : Nat) : Int64 :=
  base + Int64.ofNat (entryOffset p si s + sizeTo (sectionUnit p si s) k)

/-- Item `k` of an entry is at its offset at the final layout. -/
theorem itemAddr_eq {c : CheckedProgram} {si : Nat} {s : Section}
    (hs : c.program.sections[si]? = some s) (base : Int64) {k : Nat} (hk : k < s.items.length) :
    itemAddr c.program si s base k = base + Int64.ofNat ((Layout.finalLayout c.program).offset (si, k)) := by
  rw [itemAddr, Link.sizeTo_unit c si s hs base hk]

theorem sizeTo_block {U blk : Code} {k : Nat}
    (hblk : ∀ j (hj : j < blk.length), U[k + j]? = some blk[j]) {j : Nat} (hj : j ≤ blk.length) :
    sizeTo U (k + j) = sizeTo U k + sizeTo blk j := by
  unfold Link.sizeTo
  rw [List.take_add, List.map_append, List.sum_append]
  congr 3
  apply List.ext_getElem?; intro m
  rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop]
  by_cases hm : m < j
  · simp only [hm, ite_true]
    rw [hblk m (by omega), List.getElem?_eq_getElem (by omega)]
  · simp [hm]

variable {c : CheckedProgram} {si : Nat} {sec : Section} (hsec : c.program.sections[si]? = some sec)
  (B : String → Int64) {k : Nat} {blk : Code}

/-- Directive `n` of an entry's unit (its end, for `n` the unit's length) is at `itemAddr`. -/
theorem addrOf_sectionUnit (n : Nat) :
    (@List.toExecutable _ _ (sectionUnit c.program si sec)
        (sectionLayout c si sec (B sec.name.name))).addrOf n =
      itemAddr c.program si sec (B sec.name.name) n := by
  rw [Kraken.Executable.addrOf, Link.sizeBefore_of_four _ (l := sectionLayout c si sec _)
    (fun _ => rfl), itemAddr, Int64.ofNat_add, ← Int64.add_assoc]
  rfl

/-- **Directive `j` of the block is at the block's address plus its own offset** in the entry's
unit. -/
theorem addrOf_block (hblk : BlockAt sec k blk) {j : Nat} (hj : j ≤ blk.length) :
    (@List.toExecutable _ _ (sectionUnit c.program si sec)
        (sectionLayout c si sec (B sec.name.name))).addrOf (k + j) =
      itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo blk j) := by
  rw [addrOf_sectionUnit, itemAddr, itemAddr,
    sizeTo_block (fun j hj => Link.sectionUnit_kraken (hblk.2 j hj)) hj]
  simp only [Int64.ofNat_add, Int64.add_assoc]

include hsec in
/-- **A label of the block is at its place**: `labelAddr` gives label `l` of the block, at
directive `j`, the block's address plus its offset. -/
theorem labelAddr_block (hblk : BlockAt sec k blk) {j : Nat} {l : Kraken.Label}
    (hj : blk[j]? = some (.label l)) :
    c.labelAddr B l =
      some (itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo blk j)).toInt := by
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hj
  have hit := hblk.2 j hjl
  rw [hcj] at hit
  have hk : k + j < sec.items.length := by have := hblk.1; omega
  simp only [CheckedProgram.labelAddr, c.label_at hsec hit, Option.map_some]
  rw [← itemAddr_eq hsec _ hk, ← addrOf_sectionUnit, addrOf_block B hblk (Nat.le_of_lt hjl)]

include hsec in
/-- **Each instruction of the block resolves at its address** under the checked program's
symbol map: it encodes (the checker's `encode_ok`); a non-branch has no fixup; a branch's target
is a label of the block (it is closed), within `4 * 32` bytes, a multiple of 4 away. -/
theorem resolve_block (G T I D : Kraken.Label → Option Int) (hb : BlockCode blk)
    (hblk : BlockAt sec k blk) {j : Nat} {i : Instr} (hj : blk[j]? = some (.instr i)) :
    ∃ f bs, Encode.encode i = .ok f ∧
      f.resolveWith (c.symMap B G T I D)
        (itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo blk j)).toInt =
          .ok bs := by
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hj
  have hit := hblk.2 j hjl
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
    have hv : kd.value ((itemAddr c.program si sec (B sec.name.name) k +
          Int64.ofNat (sizeTo blk j')).toInt + 0)
        ((itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo blk j)).toInt) =
        (sizeTo blk j' : Int) - sizeTo blk j := by
      rw [Int.add_zero, ← bmod_sub_addr _ (by omega) (by omega)]
      rcases hkd with rfl | rfl <;> rfl
    obtain ⟨bs, hap, hl⟩ := apply_branch_ok hkd (v := (sizeTo blk j' : Int) - sizeTo blk j)
      (by omega) (by omega) (by omega) w
    refine ⟨bs, he, Link.resolveWith_wordFix_ok (x := (itemAddr c.program si sec (B sec.name.name) k +
        Int64.ofNat (sizeTo blk j')).toInt) ?_ (fun _ => rfl) ?_ (by rw [hv]; exact hap) hl⟩
    · rcases hkd with rfl | rfl <;> exact hx
    · rcases hkd with rfl | rfl <;> rfl

include hsec in
/-- **The image and label premises, on a checked entry**: for block code `blk` located at item
`k` of entry `si` (`BlockAt`), the entry's unit decoded under the checked program's symbol map
holds `blk` from `k`, matched by the modelled image (`ImageMatchL`), with its labels resolved
(`LabelsAt`), with directive `j` at the block's address plus its offset, at any base. -/
theorem checked_match (G T I D : Kraken.Label → Option Int) (hb : BlockCode blk)
    (hblk : BlockAt sec k blk) :
    let U := sectionUnit c.program si sec
    let S := c.symMap B G T I D
    letI := sectionWF c si sec hsec (B sec.name.name)
    letI := decodedWF S U
    k + blk.length ≤ (decoded S U).length ∧ ImageMatchL S (image S U) (decoded S U) k blk ∧
      LabelsAt S (decoded S U) k blk ∧
      ∀ j ≤ blk.length, (decoded S U).toExecutable.addrOf (k + j) =
        itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo blk j) := by
  intro U S
  letI := sectionWF c si sec hsec (B sec.name.name)
  letI := decodedWF S U
  have hA : ∀ j ≤ blk.length, (decoded S U).toExecutable.addrOf (k + j) =
      itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo blk j) := fun j hj =>
    (Link.addrOf_decoded S U _).trans (addrOf_block B hblk hj)
  have hpc : ∀ j ≤ blk.length, pcOf (decoded S U) (k + j) =
      (itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo blk j)).toInt :=
    fun j hj => congrArg Int64.toInt (hA j hj)
  have hU : ∀ j (hj : j < blk.length), U[k + j]? = some blk[j] :=
    fun j hj => Link.sectionUnit_kraken (hblk.2 j hj)
  refine ⟨?_, fun j hj => ?_, fun j l hj => ?_, hA⟩
  · rw [Link.length_decoded, Link.length_sectionUnit]; exact hblk.1
  · cases hcj : blk[j] with
    | label l =>
      refine .inl ⟨l, rfl, ?_⟩
      rw [Link.getElem?_decoded, hU j hj, hcj]; rfl
    | instr i =>
      obtain ⟨f, bs, he, hr⟩ := resolve_block hsec B G T I D hb hblk
        (j := j) (by rw [List.getElem?_eq_getElem hj, hcj])
      have hk : U[k + j]? = some (.instr i) := by rw [hU j hj, hcj]
      have e : pcOf (decoded S U) (k + j) = pcOf U (k + j) := Link.pcOf_decoded S U _
      rw [← hpc j (Nat.le_of_lt hj), e] at hr
      have himg := Link.image_word S U (Link.size_unit_lt c si sec hsec _) hk rfl he hr
      obtain ⟨d', hd, hw⟩ := Link.decoded_get S U hk rfl he hr
      refine .inr ⟨i, f, rfl, he, ?_, d', ?_, hw⟩
      · rw [e]; exact hr.trans (congrArg Except.ok himg.symm)
      · rw [e]; exact (congrArg Decode.decodeBytes himg).trans hd
    | byteArray _ =>
      have := (hb.dirs _ (List.getElem_mem hj)).code; rw [hcj] at this; cases this
    | word _ _ =>
      have := (hb.dirs _ (List.getElem_mem hj)).code; rw [hcj] at this; cases this
  · have hjl : j < blk.length := (List.getElem?_eq_some_iff.mp hj).1
    have hx := labelAddr_block hsec B hblk hj
    rw [hpc j (Nat.le_of_lt hjl)]
    exact ⟨hx, hx⟩

include hsec in
/-- **The bridge's premises, on a checked entry**: `checked_match`, and the AArch64 layout of the
decoded unit when the section name's base is a multiple of 4 (`hbase`). -/
theorem checked_unit (hbase : (B sec.name.name).toBitVec.toNat % 4 = 0)
    (G T I D : Kraken.Label → Option Int) (hb : BlockCode blk) (hblk : BlockAt sec k blk) :
    let U := sectionUnit c.program si sec
    let S := c.symMap B G T I D
    letI := sectionWF c si sec hsec (B sec.name.name)
    letI := decodedWF S U
    k + blk.length ≤ (decoded S U).length ∧ ImageMatchL S (image S U) (decoded S U) k blk ∧
      LabelsAt S (decoded S U) k blk ∧ Link.A64Layout (decoded S U) ∧
      ∀ j ≤ blk.length, (decoded S U).toExecutable.addrOf (k + j) =
        itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo blk j) := by
  intro U S
  letI := sectionWF c si sec hsec (B sec.name.name)
  obtain ⟨hle, hm, hL, hA⟩ := checked_match hsec B G T I D hb hblk
  exact ⟨hle, hm, hL, Link.a64_decoded S U (Link.a64_unit c si sec hsec _ hbase), hA⟩

/-! ## The theorems on a checked entry -/

variable (hbase : (B sec.name.name).toBitVec.toNat % 4 = 0) (G T I D : Kraken.Label → Option Int)

include hsec hbase in
/-- **A block's terminating specification on a checked entry, in the modelled link**: for an
atomic block whose code is the entry's items from `k` (`BlockAt`), every terminating
specification the block meets at every layout holds of the entry's unit decoded under the
checked program's symbol map, from the block's address `A` to its end, linked against any
resolver, at the AArch64 layout that gives the block's directive `j` the address `A` plus its
offset. The premises left are the location, the section name's base being a multiple of 4
(`hbase`; `LinkModel.Placed` gives it for a section holding an instruction) and the run-time
ones: the image, the label resolution, the branch range and the layout are the program's. -/
theorem block_runs_checked (b : InlineBlock) (hblk : BlockAt sec k b.prog) (R : SymbolResolver)
    {ι : Type} {P : WellFormedLayout b.prog → ι → MachineData → Prop}
    {Q : WellFormedLayout b.prog → ι → MachineData → MachineData → Prop}
    (hspec : ∀ (lb : WellFormedLayout b.prog) (g : ι),
      @Kraken.FragmentSpec _ _ _ step1 b.prog lb (P lb g) (Q lb g)) :
    let U := sectionUnit c.program si sec
    let S := c.symMap B G T I D
    let A := itemAddr c.program si sec (B sec.name.name) k
    letI := sectionWF c si sec hsec (B sec.name.name)
    letI := decodedWF S U
    ∃ lb : WellFormedLayout b.prog, Link.A64Layout b.prog ∧
      (∀ j ≤ b.prog.length, b.prog.toExecutable.addrOf j = A + Int64.ofNat (sizeTo b.prog j)) ∧
      ∀ g s, P lb g s → Step.Run R (decoded S U)
        (fun st => st.pc = A + Int64.ofNat (sizeTo b.prog b.prog.length) ∧ Q lb g s st.data)
        ⟨s, A⟩ := by
  intro U S A
  letI := sectionWF c si sec hsec (B sec.name.name)
  letI := decodedWF S U
  have hb := BlockCode.of_block b
  obtain ⟨hle, himg, hL, h4, hA⟩ := checked_unit hsec B hbase G T I D hb hblk
  obtain ⟨lb, h4b, hlb, h⟩ := runs_at R hb.free (hb.fix S) hb.closed hle himg hL h4 hspec
  have h0 : (decoded S U).toExecutable.addrOf k = A := by
    have := hA 0 (Nat.zero_le _); simpa [Link.sizeTo] using this
  refine ⟨lb, h4b, fun j hj => (hlb j hj).trans (hA j hj), fun g s hs => ?_⟩
  have := h g s hs
  rw [hA _ (Nat.le_refl _), h0] at this
  exact this

include hsec hbase in
/-- **A block's `Verified` contract on a checked entry, in the modelled link**: as
`block_runs_checked`, for a contract whose code is the block's (`hV`), with its clobbers. -/
theorem block_runs_verified_checked (b : InlineBlock) {Gh : Type} (V : Verified Gh)
    (hV : V.prog = b.prog) (hblk : BlockAt sec k V.prog) (R : SymbolResolver) :
    let U := sectionUnit c.program si sec
    let S := c.symMap B G T I D
    let A := itemAddr c.program si sec (B sec.name.name) k
    letI := sectionWF c si sec hsec (B sec.name.name)
    letI := decodedWF S U
    ∃ lv : WellFormedLayout V.prog, Link.A64Layout V.prog ∧
      (∀ j ≤ V.prog.length, V.prog.toExecutable.addrOf j = A + Int64.ofNat (sizeTo V.prog j)) ∧
      ∀ g s, V.pre lv g s → Step.Run R (decoded S U)
        (fun st => st.pc = A + Int64.ofNat (sizeTo V.prog V.prog.length) ∧
          V.post lv g s st.data ∧ Clobbers.Agree V.clobbers s st.data)
        ⟨s, A⟩ := by
  intro U S A
  letI := sectionWF c si sec hsec (B sec.name.name)
  letI := decodedWF S U
  have hb : BlockCode V.prog := hV ▸ BlockCode.of_block b
  obtain ⟨hle, himg, hL, h4, hA⟩ := checked_unit hsec B hbase G T I D hb hblk
  obtain ⟨lv, h4v, hlv, h⟩ := runs_at R hb.free (hb.fix S) hb.closed hle himg hL h4 V.spec
  have h0 : (decoded S U).toExecutable.addrOf k = A := by
    have := hA 0 (Nat.zero_le _); simpa [Link.sizeTo] using this
  refine ⟨lv, h4v, fun j hj => (hlv j hj).trans (hA j hj), fun g s hs => ?_⟩
  have := h g s hs
  rw [hA _ (Nat.le_refl _), h0] at this
  exact this

include hsec hbase in
/-- **A retrying block's `Progressing` contract on a checked entry, in the modelled link**: for a
contract whose code is the block's (`hV`; `exchangeP`, `fetchOpP`, `compareExchangeP`), at the
AArch64 layout that gives the block's directive `j` the address `A` plus its offset, the raw
runs of the entry's decoded unit from `A`, linked against every resolver satisfying the
contract's requirement, are safe (no rejection, the invariant, and at the first stop the
postcondition and the clobbers) and live under the rely (`Run.FinFail`): `ProgressingAt` from
the block's item, by address. The premises are `block_runs_checked`'s. -/
theorem block_runs_progressing_checked (b : InlineBlock) {Gh : Type} (V : Progressing machine Gh)
    (hV : V.prog = b.prog) (hblk : BlockAt sec k V.prog) :
    let U := sectionUnit c.program si sec
    let S := c.symMap B G T I D
    let A := itemAddr c.program si sec (B sec.name.name) k
    letI := sectionWF c si sec hsec (B sec.name.name)
    letI := decodedWF S U
    ∃ lv : WellFormedLayout V.prog, Link.A64Layout V.prog ∧
      (∀ j ≤ V.prog.length, V.prog.toExecutable.addrOf j = A + Int64.ofNat (sizeTo V.prog j)) ∧
      ∀ R, V.req R → ∀ g s₀, V.pre lv g s₀ →
        Guarantee machine (Executable.withResolver (decoded S U).toExecutable R) (V.stop lv g)
          (V.inv lv g s₀) (fun st => V.post lv g s₀ st ∧ Clobbers.Agree V.clobbers s₀ st.data)
          ⟨s₀, A⟩ := by
  intro U S A
  letI := sectionWF c si sec hsec (B sec.name.name)
  letI := decodedWF S U
  have hb : BlockCode V.prog := hV ▸ BlockCode.of_block b
  obtain ⟨hle, himg, hL, h4, hA⟩ := checked_unit hsec B hbase G T I D hb hblk
  obtain ⟨lv, h4v, hlv, h⟩ := progressing_at (hb.fix S) hb.closed hle himg hL h4 V.spec
  have h0 : (decoded S U).toExecutable.addrOf k = A := by
    have := hA 0 (Nat.zero_le _); simpa [Link.sizeTo] using this
  refine ⟨lv, h4v, fun j hj => (hlv j hj).trans (hA j hj), fun R hR g s₀ hs => ?_⟩
  have := h R hR g s₀ hs
  rw [h0] at this
  exact this

/-! ## The ELF-facing forms -/

/-- **The image-byte match on another unit, by linked-word agreement**: a unit `W` that holds
`c` from its own index `w` at the addresses where `W₀` holds it from `i` (`hpc`), with its
labels (`hlab`), and the decode of an image `img`'s words at its instructions (`hW`), where
`img` agrees with `img₀` (`hagree`), has `W₀`'s match. Only the instructions' words are
compared: a label's address may be past the block's end. -/
theorem ImageMatchL.of_agree {S : SymMap} {img₀ img : Int → UInt8} {W₀ W : Code}
    {l₀ : Layout W₀} [Layout W] {i w : Nat} {c : Code} (h : ImageMatchL S img₀ W₀ i c)
    (hpc : ∀ j < c.length, pcOf W (w + j) = pcOf W₀ (i + j))
    (hlab : ∀ j l, c[j]? = some (.label l) → W[w + j]? = some (.label l))
    (hagree : ∀ j ins, c[j]? = some (.instr ins) →
      imageWord img (pcOf W (w + j)) = imageWord img₀ (pcOf W (w + j)))
    (hW : ∀ j ins, c[j]? = some (.instr ins) → ∀ d',
      Decode.decodeBytes (imageWord img (pcOf W (w + j))) = some d' →
      W[w + j]? = some (.instr d')) :
    ImageMatchL S img W w c := by
  intro j hj
  rcases h j hj with ⟨l, hc, -⟩ | ⟨d, frag, hc, he, hr, d', hd, -⟩
  · exact .inl ⟨l, hc, hlab j l (by rw [List.getElem?_eq_getElem hj, hc])⟩
  · have hcj : c[j]? = some (.instr d) := by rw [List.getElem?_eq_getElem hj, hc]
    rw [← hpc j hj, ← hagree j d hcj] at hr hd
    exact .inr ⟨d, frag, hc, he, hr, d', hd, hW j d hcj d' hd⟩

include hsec in
/-- **The bridge's premises on a linked unit**, from linked-word agreement: `checked_unit`'s
match moved to `W` (`ImageMatchL.of_agree`), and its label resolution, at `W`'s addresses. -/
theorem agree_unit (hb : BlockCode blk) (hblk : BlockAt sec k blk) (W : Code) [Layout W] (w : Nat)
    (hwl : w ≤ W.length)
    (hpc : ∀ j ≤ blk.length, W.toExecutable.addrOf (w + j) =
      itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo blk j))
    (hlab : ∀ j l, blk[j]? = some (.label l) → W[w + j]? = some (.label l)) (img : Int → UInt8)
    (hagree : ∀ j ins, blk[j]? = some (.instr ins) →
      imageWord img (itemAddr c.program si sec (B sec.name.name) k +
          Int64.ofNat (sizeTo blk j)).toInt =
        imageWord (@image (c.symMap B G T I D) (sectionUnit c.program si sec)
          (sectionLayout c si sec (B sec.name.name)))
          (itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo blk j)).toInt)
    (hW : ∀ j ins, blk[j]? = some (.instr ins) → ∀ d',
      Decode.decodeBytes (imageWord img (itemAddr c.program si sec (B sec.name.name) k +
        Int64.ofNat (sizeTo blk j)).toInt) = some d' → W[w + j]? = some (.instr d')) :
    w + blk.length ≤ W.length ∧ ImageMatchL (c.symMap B G T I D) img W w blk ∧
      LabelsAt (c.symMap B G T I D) W w blk := by
  letI := sectionWF c si sec hsec (B sec.name.name)
  let U := sectionUnit c.program si sec
  let S := c.symMap B G T I D
  letI := decodedWF S U
  have hpcW : ∀ j ≤ blk.length, pcOf W (w + j) =
      (itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo blk j)).toInt :=
    fun j hj => congrArg Int64.toInt (hpc j hj)
  obtain ⟨-, hm, -, hA'⟩ := checked_match hsec B G T I D hb hblk
  have hA : ∀ j ≤ blk.length, pcOf (decoded S U) (k + j) =
      (itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo blk j)).toInt :=
    fun j hj => congrArg Int64.toInt (hA' j hj)
  have hmW : ImageMatchL S img W w blk := ImageMatchL.of_agree hm
    (fun j hj => (hpcW j (Nat.le_of_lt hj)).trans (hA j (Nat.le_of_lt hj)).symm) hlab
    (fun j ins hj => by
      rw [hpcW j (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hj).1)]; exact hagree j ins hj)
    (fun j ins hj d' hd => by
      rw [hpcW j (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hj).1)] at hd
      exact hW j ins hj d' hd)
  refine ⟨?_, hmW, fun j l hj => ?_⟩
  · rcases Nat.eq_zero_or_pos blk.length with h0 | hpos
    · omega
    · have hj : blk.length - 1 < blk.length := by omega
      rcases hmW _ hj with ⟨_, -, hw⟩ | ⟨_, _, -, -, -, _, -, hw⟩ <;>
        have := (List.getElem?_eq_some_iff.mp hw).1 <;> omega
  · have hjl : j < blk.length := (List.getElem?_eq_some_iff.mp hj).1
    have hx := labelAddr_block hsec B hblk hj
    rw [hpcW j (Nat.le_of_lt hjl)]
    exact ⟨hx, hx⟩

include hsec in
/-- **A block's terminating specification in the linked output, from linked-word agreement**:
the ELF-facing form of `block_runs_checked`. `W` is the unit the processor runs from a linked
image `img`, with its own directives: it holds the block from its own index `w` (`hwl`), at the
block's addresses through its end (`hpc`, related by address), with the block's labels (`hlab`)
and the decode of `img`'s words at the block's instructions (`hW`); its layout is AArch64's
(`h4W`). The one premise tying `img` to the model is linked-word agreement (`hagree`): `img`'s
words at the block's instructions are the modelled image's. -/
theorem block_runs_agree (b : InlineBlock) (hblk : BlockAt sec k b.prog)
    (W : Code) [WellFormedLayout W] (h4W : Link.A64Layout W) (w : Nat)
    (hwl : w ≤ W.length)
    (hpc : ∀ j ≤ b.prog.length, W.toExecutable.addrOf (w + j) =
      itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo b.prog j))
    (hlab : ∀ j l, b.prog[j]? = some (.label l) → W[w + j]? = some (.label l)) (img : Int → UInt8)
    (hagree : ∀ j ins, b.prog[j]? = some (.instr ins) →
      imageWord img (itemAddr c.program si sec (B sec.name.name) k +
          Int64.ofNat (sizeTo b.prog j)).toInt =
        imageWord (@image (c.symMap B G T I D) (sectionUnit c.program si sec)
          (sectionLayout c si sec (B sec.name.name)))
          (itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo b.prog j)).toInt)
    (hW : ∀ j ins, b.prog[j]? = some (.instr ins) → ∀ d',
      Decode.decodeBytes (imageWord img (itemAddr c.program si sec (B sec.name.name) k +
        Int64.ofNat (sizeTo b.prog j)).toInt) = some d' → W[w + j]? = some (.instr d'))
    (R : SymbolResolver) {ι : Type} {P : WellFormedLayout b.prog → ι → MachineData → Prop}
    {Q : WellFormedLayout b.prog → ι → MachineData → MachineData → Prop}
    (hspec : ∀ (lb : WellFormedLayout b.prog) (g : ι),
      @Kraken.FragmentSpec _ _ _ step1 b.prog lb (P lb g) (Q lb g)) :
    let A := itemAddr c.program si sec (B sec.name.name) k
    ∃ lb : WellFormedLayout b.prog, Link.A64Layout b.prog ∧
      (∀ j ≤ b.prog.length, b.prog.toExecutable.addrOf j = A + Int64.ofNat (sizeTo b.prog j)) ∧
      ∀ g s, P lb g s → Step.Run R W
        (fun st => st.pc = A + Int64.ofNat (sizeTo b.prog b.prog.length) ∧ Q lb g s st.data)
        ⟨s, A⟩ := by
  intro A
  have hb := BlockCode.of_block b
  obtain ⟨hle, himg, hL⟩ := agree_unit hsec B G T I D hb hblk W w hwl hpc hlab img hagree hW
  obtain ⟨lb, h4b, hlb, h⟩ :=
    runs_at R hb.free (hb.fix (c.symMap B G T I D)) hb.closed hle himg hL h4W hspec
  have h0 : W.toExecutable.addrOf w = A := by
    have := hpc 0 (Nat.zero_le _); simpa [Link.sizeTo] using this
  refine ⟨lb, h4b, fun j hj => (hlb j hj).trans (hpc j hj), fun g s hs => ?_⟩
  have := h g s hs
  rw [hpc _ (Nat.le_refl _), h0] at this
  exact this

include hsec in
/-- **A block's `Verified` contract in the linked output, from linked-word agreement**: the
ELF-facing form of `block_runs_verified_checked`, with `block_runs_agree`'s premises. -/
theorem block_runs_verified_agree (b : InlineBlock) {Gh : Type} (V : Verified Gh)
    (hV : V.prog = b.prog) (hblk : BlockAt sec k V.prog)
    (W : Code) [WellFormedLayout W] (h4W : Link.A64Layout W) (w : Nat)
    (hwl : w ≤ W.length)
    (hpc : ∀ j ≤ V.prog.length, W.toExecutable.addrOf (w + j) =
      itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo V.prog j))
    (hlab : ∀ j l, V.prog[j]? = some (.label l) → W[w + j]? = some (.label l)) (img : Int → UInt8)
    (hagree : ∀ j ins, V.prog[j]? = some (.instr ins) →
      imageWord img (itemAddr c.program si sec (B sec.name.name) k +
          Int64.ofNat (sizeTo V.prog j)).toInt =
        imageWord (@image (c.symMap B G T I D) (sectionUnit c.program si sec)
          (sectionLayout c si sec (B sec.name.name)))
          (itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo V.prog j)).toInt)
    (hW : ∀ j ins, V.prog[j]? = some (.instr ins) → ∀ d',
      Decode.decodeBytes (imageWord img (itemAddr c.program si sec (B sec.name.name) k +
        Int64.ofNat (sizeTo V.prog j)).toInt) = some d' → W[w + j]? = some (.instr d'))
    (R : SymbolResolver) :
    let A := itemAddr c.program si sec (B sec.name.name) k
    ∃ lv : WellFormedLayout V.prog, Link.A64Layout V.prog ∧
      (∀ j ≤ V.prog.length, V.prog.toExecutable.addrOf j = A + Int64.ofNat (sizeTo V.prog j)) ∧
      ∀ g s, V.pre lv g s → Step.Run R W
        (fun st => st.pc = A + Int64.ofNat (sizeTo V.prog V.prog.length) ∧
          V.post lv g s st.data ∧ Clobbers.Agree V.clobbers s st.data)
        ⟨s, A⟩ := by
  intro A
  have hb : BlockCode V.prog := hV ▸ BlockCode.of_block b
  obtain ⟨hle, himg, hL⟩ := agree_unit hsec B G T I D hb hblk W w hwl hpc hlab img hagree hW
  obtain ⟨lv, h4v, hlv, h⟩ :=
    runs_at R hb.free (hb.fix (c.symMap B G T I D)) hb.closed hle himg hL h4W V.spec
  have h0 : W.toExecutable.addrOf w = A := by
    have := hpc 0 (Nat.zero_le _); simpa [Link.sizeTo] using this
  refine ⟨lv, h4v, fun j hj => (hlv j hj).trans (hpc j hj), fun g s hs => ?_⟩
  have := h g s hs
  rw [hpc _ (Nat.le_refl _), h0] at this
  exact this

include hsec in
/-- **A retrying block's `Progressing` contract in the linked output, from linked-word
agreement**: the ELF-facing form of `block_runs_progressing_checked`, with `block_runs_agree`'s
premises: the raw runs of `W` from the block's address are safe and live under the rely. -/
theorem block_runs_progressing_agree (b : InlineBlock) {Gh : Type} (V : Progressing machine Gh)
    (hV : V.prog = b.prog) (hblk : BlockAt sec k V.prog)
    (W : Code) [WellFormedLayout W] (h4W : Link.A64Layout W) (w : Nat)
    (hwl : w ≤ W.length)
    (hpc : ∀ j ≤ V.prog.length, W.toExecutable.addrOf (w + j) =
      itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo V.prog j))
    (hlab : ∀ j l, V.prog[j]? = some (.label l) → W[w + j]? = some (.label l)) (img : Int → UInt8)
    (hagree : ∀ j ins, V.prog[j]? = some (.instr ins) →
      imageWord img (itemAddr c.program si sec (B sec.name.name) k +
          Int64.ofNat (sizeTo V.prog j)).toInt =
        imageWord (@image (c.symMap B G T I D) (sectionUnit c.program si sec)
          (sectionLayout c si sec (B sec.name.name)))
          (itemAddr c.program si sec (B sec.name.name) k + Int64.ofNat (sizeTo V.prog j)).toInt)
    (hW : ∀ j ins, V.prog[j]? = some (.instr ins) → ∀ d',
      Decode.decodeBytes (imageWord img (itemAddr c.program si sec (B sec.name.name) k +
        Int64.ofNat (sizeTo V.prog j)).toInt) = some d' → W[w + j]? = some (.instr d')) :
    let A := itemAddr c.program si sec (B sec.name.name) k
    ∃ lv : WellFormedLayout V.prog, Link.A64Layout V.prog ∧
      (∀ j ≤ V.prog.length, V.prog.toExecutable.addrOf j = A + Int64.ofNat (sizeTo V.prog j)) ∧
      ∀ R, V.req R → ∀ g s₀, V.pre lv g s₀ →
        Guarantee machine (Executable.withResolver W.toExecutable R) (V.stop lv g)
          (V.inv lv g s₀) (fun st => V.post lv g s₀ st ∧ Clobbers.Agree V.clobbers s₀ st.data)
          ⟨s₀, A⟩ := by
  intro A
  have hb : BlockCode V.prog := hV ▸ BlockCode.of_block b
  obtain ⟨hle, himg, hL⟩ := agree_unit hsec B G T I D hb hblk W w hwl hpc hlab img hagree hW
  obtain ⟨lv, h4v, hlv, h⟩ :=
    progressing_at (hb.fix (c.symMap B G T I D)) hb.closed hle himg hL h4W V.spec
  have h0 : W.toExecutable.addrOf w = A := by
    have := hpc 0 (Nat.zero_le _); simpa [Link.sizeTo] using this
  refine ⟨lv, h4v, fun j hj => (hlv j hj).trans (hpc j hj), fun R hR g s₀ hs => ?_⟩
  have := h R hR g s₀ hs
  rw [h0] at this
  exact this

end AArch64Asm.Atomic.Bytes
