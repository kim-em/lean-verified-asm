/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Checked
import AArch64Asm.Atomic.Loop
import AArch64Asm.Atomic.Spec
import AArch64Asm.Interface

/-!
# Atomic blocks in a checked program (milestone 20, step 20.20a, A4b part 2)

The theorems of `AArch64Asm.Atomic.Checked` applied to concrete checked programs, so that a
premise no checked program can meet would fail to build here. The program `prog` is one `.text`
section: a function `f` holding the baseline 64-bit exchange (an exclusive retry loop, its
`cbnz` a branch back to its own label) and then the LSE exchange (`swpal`), and a `ret`.
`prog2` is the same with a comment between the loop's `ldxr` and `stxr`.

The kernel cannot run the checker, so two facts about its result are hypotheses, each evaluated
by a guard: `check` accepts the program, and relaxation rewrites no branch. From them the
checked program's sections are the program's (`sections_eq`). Every other premise is proved:
the blocks' locations (`BlockAt.of_items`, past the comment in `prog2`) and the base's
alignment. The conclusions are `block_runs_progressing_checked` for the retry loop's
`Progressing` contract (`exchangeP`), in both programs, and `block_runs_verified_checked` for the
LSE block's `Verified` contract (`exchangeV`), at every 4-aligned base. The ELF-facing
`block_runs_progressing_agree` is applied twice, each concluding the guarantee: with the decoded
section code as the linked unit and the modelled image as the linked image (`xchg_agree`), and
with the five linked words decoded on their own, no label among them, as the linked unit
(`xchg_linked`), whose two extra hypotheses (the loop's offset, and linked-word agreement) the
guards evaluate.

The guards evaluate the modelled image at two bases: `0x400000`, and `0x7ffffffffffffff8`, where
the loop's `cbnz` is at the signed boundary's other side from its label. At both, in both
programs, the words are those `as` assembles (`ldxr x2, [x0]`, `stxr w3, x1, [x0]`,
`cbnz w3, .-8`, `swpal x5, x6, [x4]`, `ret`): the branch's displacement is −8 either way, and the
comment takes no bytes.
-/

open VerifiedAsm AArch64Asm AArch64Asm.AArch64 Kraken.AArch64
open AArch64Asm.Atomic AArch64Asm.Atomic.Bytes
open AArch64Asm.Link (sectionUnit packUnit packLayout packWF entryOffset image imageWord decoded
  decodedWF sizeTo)

namespace A64AtomicCheckedTests

/-- `.Lretry: ldxr x2, [x0]; stxr w3, x1, [x0]; cbnz w3, .Lretry`. -/
def xchg : InlineBlock :=
  ⟨.baseline, .exchange .b8 .relaxed .X0 .X1 .X2 .X3 ".Lretry", by decide +kernel⟩
/-- `swpal x5, x6, [x4]`. -/
def swpB : InlineBlock :=
  ⟨{ lse := true }, .exchange .b8 .seqCst .X4 .X5 .X6 .X7 ".Lunused", by decide +kernel⟩

/-- The function's tail: `ret`, and its end label. -/
def tailItems : List Item := [Item.kraken (Emit.ins (.RET .X30)), Item.kraken (.label ".Lf_end")]

def text : AArch64Asm.Section :=
  { name := .text, items := [Item.kraken (.label "f")] ++ xchg.items ++ swpB.items ++ tailItems }
/-- The retry loop's items with a comment between `ldxr` and `stxr`. -/
def xchgMid : List Item := xchg.items.take 2 ++ [Item.comment "monitor open"] ++ xchg.items.drop 2
/-- `text` with the comment inside the retry loop. -/
def text2 : AArch64Asm.Section :=
  { name := .text, items := [Item.kraken (.label "f")] ++ xchgMid ++ swpB.items ++ tailItems }
def fSym : Symbol :=
  { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lf_end")) }
def prog : AArch64Asm.Program := { sections := [text], symbols := [fSym] }
def prog2 : AArch64Asm.Program := { sections := [text2], symbols := [fSym] }
def tgt : Target := { features := [.lse] }

/-- No GOT slot or thread-local table. -/
def noTab : Kraken.Label → Option Int := fun _ => none

-- The two hypotheses on the checker's result, for both programs.
#guard match check tgt prog with | .ok _ => true | .error _ => false
#guard (Layout.relaxFlags prog).all (!·.2)
#guard match check tgt prog2 with | .ok _ => true | .error _ => false
#guard (Layout.relaxFlags prog2).all (!·.2)

/-- The modelled image's five words from `.text`'s start, with `.text` at `base`: the image of
the section's code (`packUnit`), whose layout starts at the section's base. -/
def words (c : CheckedProgram) (base : Int64) : List (List UInt8) :=
  match c.program.sections with
  | [s] =>
    (List.range 5).map fun j =>
      imageWord (@image (c.symMap (fun _ => base) noTab noTab noTab noTab)
        (packUnit c.program 0 s) (packLayout c 0 s base)) (base + Int64.ofNat (4 * j)).toInt
  | _ => []

/-- The words `as` assembles. -/
def asWords : List (List UInt8) :=
  [[0x02, 0x7c, 0x5f, 0xc8], [0x01, 0x7c, 0x03, 0xc8], [0xc3, 0xff, 0xff, 0x35],
    [0x86, 0x80, 0xe5, 0xf8], [0xc0, 0x03, 0x5f, 0xd6]]

-- Both programs, the comment included, have those words at both bases.
#guard match check tgt prog with
  | .ok c => words c 0x400000 == asWords && words c 0x7ffffffffffffff8 == asWords
  | .error _ => false
#guard match check tgt prog2 with
  | .ok c => words c 0x400000 == asWords && words c 0x7ffffffffffffff8 == asWords
  | .error _ => false

/-- The offset `BlockAt.of_items` gives a block after `n` items of the only section. -/
def offAt (c : CheckedProgram) (n : Nat) : Nat :=
  match c.program.sections with
  | [s] => entryOffset c.program 0 s + sizeTo (sectionUnit c.program 0 s) n
  | _ => 0

-- The retry loop is at offset 0 and the LSE block at 12, the comment taking no bytes; the loop's
-- label at the base; the `cbnz`, 8 bytes on, past the signed boundary at the second base.
#guard match check tgt prog with
  | .ok c => offAt c 1 == 0 && offAt c 5 == 12 &&
      c.labelAddr (fun _ => 0x400000) ".Lretry" == some 0x400000 &&
      c.labelAddr (fun _ => 0x7ffffffffffffff8) ".Lretry" == some 0x7ffffffffffffff8 &&
      (blockPc (0x7ffffffffffffff8 + Int64.ofNat (offAt c 1)) xchg.prog 3).toInt == -2 ^ 63
  | .error _ => false
#guard match check tgt prog2 with
  | .ok c => offAt c 1 == 0 && offAt c 6 == 12
  | .error _ => false

/-! ## The checked programs' sections -/

theorem flatMap_fst {α β : Type} (l : List (α × β)) (f : α × β → List α)
    (hf : ∀ x, f x = [x.1]) : l.flatMap f = l.map Prod.fst := by
  induction l <;> simp_all

/-- Relaxation at no item keeps every section. -/
theorem expand_sections_none (p : AArch64Asm.Program) :
    (Layout.expand p (fun _ => false)).sections = p.sections := by
  simp only [Layout.expand]
  conv => rhs; rw [← List.zipIdx_map_fst 0 p.sections]
  refine List.map_congr_left fun x _ => ?_
  rw [flatMap_fst _ _ (fun y => ?_), List.zipIdx_map_fst]
  split <;> simp

theorem sections_eq {p : AArch64Asm.Program} {c : CheckedProgram} (hc : check tgt p = .ok c)
    (hrel : (Layout.relaxFlags p).all (!·.2) = true) : c.program.sections = p.sections := by
  rw [(check_ok hc).2, Layout.relax, Layout.relaxedAt_none _ hrel, expand_sections_none]

theorem hsec {c : CheckedProgram} (hc : check tgt prog = .ok c)
    (hrel : (Layout.relaxFlags prog).all (!·.2) = true) : c.program.sections[0]? = some text := by
  rw [sections_eq hc hrel]; rfl

theorem hsec2 {c : CheckedProgram} (hc : check tgt prog2 = .ok c)
    (hrel : (Layout.relaxFlags prog2).all (!·.2) = true) : c.program.sections[0]? = some text2 := by
  rw [sections_eq hc hrel]; rfl

/-! ## The blocks' locations -/

theorem noMeta_items (b : InlineBlock) : ∀ it ∈ b.items, isMeta it = false := by
  intro it h
  simp only [InlineBlock.items, Emit.items, List.mem_map] at h
  obtain ⟨_, -, rfl⟩ := h
  rfl

theorem filter_noMeta {l : List Item} (h : ∀ it ∈ l, isMeta it = false) :
    l.filter (fun it => !isMeta it) = l :=
  List.filter_eq_self.mpr fun it hit => by simp [h it hit]

/-- Without the comment, the loop's items are the block's. -/
theorem filter_xchgMid : xchgMid.filter (fun it => !isMeta it) = xchg.items := by
  rw [xchgMid, List.filter_append, List.filter_append,
    filter_noMeta fun it h => noMeta_items xchg it (List.mem_of_mem_take h),
    filter_noMeta fun it h => noMeta_items xchg it (List.mem_of_mem_drop h)]
  simp [isMeta]

variable {c : CheckedProgram}

theorem xchg_at (hc : check tgt prog = .ok c) (hrel : (Layout.relaxFlags prog).all (!·.2) = true) :
    BlockAt c 0 text (entryOffset c.program 0 text + sizeTo (sectionUnit c.program 0 text) 1)
      xchg.prog :=
  BlockAt.of_items (hsec hc hrel) (pre := [Item.kraken (.label "f")])
    (post := swpB.items ++ tailItems) xchg (by simp [text, List.append_assoc])
    (filter_noMeta (noMeta_items xchg))

theorem swp_at (hc : check tgt prog = .ok c) (hrel : (Layout.relaxFlags prog).all (!·.2) = true) :
    BlockAt c 0 text (entryOffset c.program 0 text + sizeTo (sectionUnit c.program 0 text) 5)
      swpB.prog := by
  have h := BlockAt.of_items (hsec hc hrel) (pre := [Item.kraken (.label "f")] ++ xchg.items)
    (post := tailItems) swpB (by simp [text, List.append_assoc])
    (filter_noMeta (noMeta_items swpB))
  have e : xchg.items.length = 4 := by decide +kernel
  simpa [e] using h

/-- **The loop, a comment between its `ldxr` and `stxr`, is located**: the comment emits no
bytes. -/
theorem xchg2_at (hc : check tgt prog2 = .ok c)
    (hrel : (Layout.relaxFlags prog2).all (!·.2) = true) :
    BlockAt c 0 text2 (entryOffset c.program 0 text2 + sizeTo (sectionUnit c.program 0 text2) 1)
      xchg.prog :=
  BlockAt.of_items (hsec2 hc hrel) (pre := [Item.kraken (.label "f")])
    (post := swpB.items ++ tailItems) xchg (by simp [text2, List.append_assoc]) filter_xchgMid

/-! ## The contracts, on the checked programs -/

/-- The retry loop's contract: safe, and live under the rely. -/
def xchgP : Progressing machine (CellG Width.b8.mem) :=
  exchangeP .baseline rfl .b8 .relaxed .X0 .X1 .X2 .X3 ".Lretry" xchg.valid
/-- The LSE block's contract. -/
def swpV : Verified (CellG Width.b8.mem) :=
  exchangeV { lse := true } rfl .b8 .seqCst .X4 .X5 .X6 .X7 ".Lunused" swpB.valid

/-- **The retry loop's `Progressing` contract on the checked program**, with `.text` at any
4-aligned base: the raw runs of the decoded section code from the loop's address are safe and
live under the rely, for every resolver meeting the contract's requirement. -/
theorem xchg_progressing (hc : check tgt prog = .ok c)
    (hrel : (Layout.relaxFlags prog).all (!·.2) = true) (base : Int64)
    (hb : base.toBitVec.toNat % 4 = 0) :
    let S := c.symMap (fun _ => base) noTab noTab noTab noTab
    let A := base + Int64.ofNat (entryOffset c.program 0 text +
      sizeTo (sectionUnit c.program 0 text) 1)
    letI := packWF c 0 text (hsec hc hrel) base
    letI := decodedWF S (packUnit c.program 0 text)
    ∃ lv : Kraken.WellFormedLayout xchgP.prog, Link.A64Layout xchgP.prog ∧
      (∀ j ≤ xchgP.prog.length, xchgP.prog.toExecutable.addrOf j = blockPc A xchgP.prog j) ∧
      ∀ R, xchgP.req R → ∀ g s₀, xchgP.pre lv g s₀ →
        Guarantee machine (Executable.withResolver (decoded S (packUnit c.program 0 text)).toExecutable R)
          (xchgP.stop lv g) (xchgP.inv lv g s₀)
          (fun st => xchgP.post lv g s₀ st ∧ Clobbers.Agree xchgP.clobbers s₀ st.data) ⟨s₀, A⟩ :=
  block_runs_progressing_checked (hsec hc hrel) (fun _ => base) hb noTab noTab noTab noTab xchg
    xchgP rfl (xchg_at hc hrel)

/-- **The same, with a comment between the loop's `ldxr` and `stxr`.** -/
theorem xchg2_progressing (hc : check tgt prog2 = .ok c)
    (hrel : (Layout.relaxFlags prog2).all (!·.2) = true) (base : Int64)
    (hb : base.toBitVec.toNat % 4 = 0) :
    let S := c.symMap (fun _ => base) noTab noTab noTab noTab
    let A := base + Int64.ofNat (entryOffset c.program 0 text2 +
      sizeTo (sectionUnit c.program 0 text2) 1)
    letI := packWF c 0 text2 (hsec2 hc hrel) base
    letI := decodedWF S (packUnit c.program 0 text2)
    ∃ lv : Kraken.WellFormedLayout xchgP.prog, Link.A64Layout xchgP.prog ∧
      (∀ j ≤ xchgP.prog.length, xchgP.prog.toExecutable.addrOf j = blockPc A xchgP.prog j) ∧
      ∀ R, xchgP.req R → ∀ g s₀, xchgP.pre lv g s₀ →
        Guarantee machine
          (Executable.withResolver (decoded S (packUnit c.program 0 text2)).toExecutable R)
          (xchgP.stop lv g) (xchgP.inv lv g s₀)
          (fun st => xchgP.post lv g s₀ st ∧ Clobbers.Agree xchgP.clobbers s₀ st.data) ⟨s₀, A⟩ :=
  block_runs_progressing_checked (hsec2 hc hrel) (fun _ => base) hb noTab noTab noTab noTab xchg
    xchgP rfl (xchg2_at hc hrel)

/-- **The LSE block's `Verified` contract on the checked program**, with `.text` at any 4-aligned
base, linked against any resolver. -/
theorem swp_verified (hc : check tgt prog = .ok c)
    (hrel : (Layout.relaxFlags prog).all (!·.2) = true) (base : Int64)
    (hb : base.toBitVec.toNat % 4 = 0) (R : SymbolResolver) :
    let S := c.symMap (fun _ => base) noTab noTab noTab noTab
    let A := base + Int64.ofNat (entryOffset c.program 0 text +
      sizeTo (sectionUnit c.program 0 text) 5)
    letI := packWF c 0 text (hsec hc hrel) base
    letI := decodedWF S (packUnit c.program 0 text)
    ∃ lv : Kraken.WellFormedLayout swpV.prog, Link.A64Layout swpV.prog ∧
      (∀ j ≤ swpV.prog.length, swpV.prog.toExecutable.addrOf j = blockPc A swpV.prog j) ∧
      ∀ g s, swpV.pre lv g s → Step.Run R (decoded S (packUnit c.program 0 text))
        (fun st => st.pc = blockPc A swpV.prog swpV.prog.length ∧
          swpV.post lv g s st.data ∧ Clobbers.Agree swpV.clobbers s st.data) ⟨s, A⟩ :=
  block_runs_verified_checked (hsec hc hrel) (fun _ => base) hb noTab noTab noTab noTab swpB
    swpV rfl (swp_at hc hrel) R

/-! ## The ELF-facing form

`block_runs_progressing_agree` twice: with the decoded section code as the linked unit and the
modelled image as the linked image (`xchg_agree`, its premises by `decoded_words` and `rfl`),
and with the five linked words decoded on their own, no label among them, as the linked unit
(`xchg_linked`). -/

/-- **The `_agree` form at the modelled link**: its premises hold, and so its guarantee. -/
theorem xchg_agree (hc : check tgt prog = .ok c)
    (hrel : (Layout.relaxFlags prog).all (!·.2) = true) (base : Int64)
    (hb : base.toBitVec.toNat % 4 = 0) :
    let S := c.symMap (fun _ => base) noTab noTab noTab noTab
    let A := base + Int64.ofNat (entryOffset c.program 0 text +
      sizeTo (sectionUnit c.program 0 text) 1)
    letI := packWF c 0 text (hsec hc hrel) base
    letI := decodedWF S (packUnit c.program 0 text)
    ∃ lv : Kraken.WellFormedLayout xchgP.prog, Link.A64Layout xchgP.prog ∧
      (∀ j ≤ xchgP.prog.length, xchgP.prog.toExecutable.addrOf j = blockPc A xchgP.prog j) ∧
      ∀ R, xchgP.req R → ∀ g s₀, xchgP.pre lv g s₀ →
        Guarantee machine (Executable.withResolver (decoded S (packUnit c.program 0 text)).toExecutable R)
          (xchgP.stop lv g) (xchgP.inv lv g s₀)
          (fun st => xchgP.post lv g s₀ st ∧ Clobbers.Agree xchgP.clobbers s₀ st.data) ⟨s₀, A⟩ := by
  intro S A
  letI := packWF c 0 text (hsec hc hrel) base
  letI := decodedWF S (packUnit c.program 0 text)
  exact block_runs_progressing_agree (hsec hc hrel) (fun _ => base) noTab noTab noTab noTab xchg
    xchgP rfl (xchg_at hc hrel) (decoded S (packUnit c.program 0 text))
    (Link.a64_decoded S _ (Link.a64_pack c 0 text (hsec hc hrel) base hb))
    (@image S (packUnit c.program 0 text) (packLayout c 0 text base)) (fun _ _ _ => rfl)
    (decoded_words (hsec hc hrel) (fun _ => base) noTab noTab noTab noTab (BlockCode.of_block xchg)
      (xchg_at hc hrel))

/-- The five linked words decoded on their own: what a disassembler of the stripped output
sees, with no `.Lretry`. -/
def linked : Code := asWords.filterMap fun w => (Decode.decodeBytes w).map .instr

/-- The linked image: the five words from `0x400000`. -/
def linkedImg (x : Int) : UInt8 := asWords.flatten[(x - 0x400000).toNat]?.getD 0

instance linkedWF : Kraken.WellFormedLayout linked where
  toLayout := atLayout linked 0x400000
  no_overflow := by
    rw [Link.programSize_of_four _ (l := atLayout linked 0x400000) (fun _ => rfl)]
    decide +kernel
  unique_labels := by decide +kernel

theorem addrOf_linked (k : Nat) :
    linked.toExecutable.addrOf k = 0x400000 + Int64.ofNat (sizeTo linked k) :=
  addrOf_at 0x400000 linked k

theorem a64_linked : Link.A64Layout linked := by
  refine ⟨fun _ _ _ => rfl, fun j ins hj => ?_⟩
  have hj5 : j < 5 := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    have e : linked.length = 5 := by decide +kernel
    omega
  rw [addrOf_linked]
  rcases j with _ | _ | _ | _ | _ | j
  all_goals first | decide +kernel | omega

/-- **The linked words, decoded on their own, hold the loop**: each of its instructions' words
decodes to an instruction of `linked` at its address, the loop at `0x400000`. -/
theorem linked_words : ∀ j ins, xchg.prog[j]? = some (.instr ins) → ∀ d',
    Decode.decodeBytes (imageWord linkedImg (blockPc (0x400000 + Int64.ofNat 0) xchg.prog j).toInt) =
      some d' → ∃ k', linked[k']? = some (.instr d') ∧
        linked.toExecutable.addrOf k' = blockPc (0x400000 + Int64.ofNat 0) xchg.prog j := by
  intro j ins hj d' hd
  have hj4 : j < 4 := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    have e : xchg.prog.length = 4 := by decide +kernel
    omega
  have hat : ∀ k, linked[k]? = (Decode.decodeBytes (imageWord linkedImg
      (blockPc (0x400000 + Int64.ofNat 0) xchg.prog j).toInt)).map .instr →
      linked.toExecutable.addrOf k = blockPc (0x400000 + Int64.ofNat 0) xchg.prog j →
      ∃ k', linked[k']? = some (.instr d') ∧
        linked.toExecutable.addrOf k' = blockPc (0x400000 + Int64.ofNat 0) xchg.prog j :=
    fun k h1 h2 => ⟨k, by rw [h1, hd]; rfl, h2⟩
  rcases j with _ | _ | _ | _ | j
  · have : xchg.prog[0]? = some (.label ".Lretry") := by decide +kernel
    rw [this] at hj; cases hj
  · exact hat 0 (by decide +kernel) (by rw [addrOf_linked]; decide +kernel)
  · exact hat 1 (by decide +kernel) (by rw [addrOf_linked]; decide +kernel)
  · exact hat 2 (by decide +kernel) (by rw [addrOf_linked]; decide +kernel)
  · omega

/-- **The loop's guarantee on the linked words alone**: with `.text` at `0x400000`, the loop at
offset 0 (`hoff`, guarded above) and the linked words the modelled image's at the loop's
instructions (`hagree`, guarded above), the raw runs of `linked`, which holds no label, are safe
and live under the rely from `0x400000`. -/
theorem xchg_linked (hc : check tgt prog = .ok c)
    (hrel : (Layout.relaxFlags prog).all (!·.2) = true)
    (hoff : entryOffset c.program 0 text + sizeTo (sectionUnit c.program 0 text) 1 = 0)
    (hagree : ∀ j ins, xchg.prog[j]? = some (.instr ins) →
      imageWord linkedImg (blockPc (0x400000 + Int64.ofNat 0) xchg.prog j).toInt =
        imageWord (@image (c.symMap (fun _ => 0x400000) noTab noTab noTab noTab)
          (packUnit c.program 0 text) (packLayout c 0 text 0x400000))
          (blockPc (0x400000 + Int64.ofNat 0) xchg.prog j).toInt) :
    ∃ lv : Kraken.WellFormedLayout xchgP.prog, Link.A64Layout xchgP.prog ∧
      (∀ j ≤ xchgP.prog.length, xchgP.prog.toExecutable.addrOf j =
        blockPc (0x400000 + Int64.ofNat 0) xchgP.prog j) ∧
      ∀ R, xchgP.req R → ∀ g s₀, xchgP.pre lv g s₀ →
        Guarantee machine (Executable.withResolver linked.toExecutable R)
          (xchgP.stop lv g) (xchgP.inv lv g s₀)
          (fun st => xchgP.post lv g s₀ st ∧ Clobbers.Agree xchgP.clobbers s₀ st.data)
          ⟨s₀, 0x400000 + Int64.ofNat 0⟩ := by
  have hblk := xchg_at hc hrel
  rw [hoff] at hblk
  exact block_runs_progressing_agree (hsec hc hrel) (fun _ => 0x400000) noTab noTab noTab noTab
    xchg xchgP rfl hblk linked a64_linked linkedImg hagree linked_words

/-- Both bases of the guards are 4-aligned. -/
example : (0x400000 : Int64).toBitVec.toNat % 4 = 0 ∧
    (0x7ffffffffffffff8 : Int64).toBitVec.toNat % 4 = 0 := by decide

end A64AtomicCheckedTests
