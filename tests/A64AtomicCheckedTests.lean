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

The theorems of `AArch64Asm.Atomic.Checked` applied to a concrete checked program, so that a
premise no checked program can meet would fail to build here. The program is one `.text`
section: a function `f` holding the baseline 64-bit exchange (an exclusive retry loop, its
`cbnz` a branch back to its own label) and then the LSE exchange (`swpal`), and a `ret`.

The kernel cannot run the checker, so two facts about its result are hypotheses, each evaluated
by a guard: `check` accepts the program, and relaxation rewrites no branch. From them the
checked program's sections are the program's (`text_sections`). Every other premise is proved:
the block's location (`BlockAt.of_append`) and the base's alignment. The conclusions are
`block_runs_progressing_checked` for the retry loop's `Progressing` contract (`exchangeP`) and
`block_runs_verified_checked` for the LSE block's `Verified` contract (`exchangeV`), at every
4-aligned base; and `block_runs_progressing_agree` applied with the decoded section as the
linked unit and the modelled image as the linked image (`xchg_agree`), its premises proved from
`checked_match` and linked-word agreement by `rfl`.

The guards evaluate the modelled image at two bases: `0x400000`, and `0x7ffffffffffffff8`, where
the loop's `cbnz` is at the signed boundary's other side from its label. At both the words are
those `as` assembles (`ldxr x2, [x0]`, `stxr w3, x1, [x0]`, `cbnz w3, .-8`,
`swpal x5, x6, [x4]`, `ret`): the branch's displacement is −8 either way.
-/

open VerifiedAsm AArch64Asm AArch64Asm.AArch64 Kraken.AArch64
open AArch64Asm.Atomic AArch64Asm.Atomic.Bytes
open AArch64Asm.Link (sectionUnit sectionLayout sectionWF image imageWord decoded decodedWF
  sizeTo)

namespace A64AtomicCheckedTests

/-- `.Lretry: ldxr x2, [x0]; stxr w3, x1, [x0]; cbnz w3, .Lretry`. -/
def xchg : InlineBlock :=
  ⟨.baseline, .exchange .b8 .relaxed .X0 .X1 .X2 .X3 ".Lretry", by decide +kernel⟩
/-- `swpal x5, x6, [x4]`. -/
def swpB : InlineBlock :=
  ⟨{ lse := true }, .exchange .b8 .seqCst .X4 .X5 .X6 .X7 ".Lunused", by decide +kernel⟩

def text : AArch64Asm.Section :=
  { name := .text, items := [Item.kraken (.label "f")] ++ xchg.items ++ swpB.items ++
      [Item.kraken (Emit.ins (.RET .X30)), Item.kraken (.label ".Lf_end")] }
def fSym : Symbol :=
  { name := "f", type := .function, definition := some (.atLabel (.untilLabel ".Lf_end")) }
def prog : AArch64Asm.Program := { sections := [text], symbols := [fSym] }
def tgt : Target := { features := [.lse] }

/-- No GOT slot or thread-local table. -/
def noTab : Kraken.Label → Option Int := fun _ => none

-- The two hypotheses on the checker's result.
#guard match check tgt prog with | .ok _ => true | .error _ => false
#guard (Layout.relaxFlags prog).all (!·.2)

/-- The modelled image's words at the blocks' instructions and the `ret` (items 2 to 6), with
`.text` at `base`. -/
def words (c : CheckedProgram) (base : Int64) : List (List UInt8) :=
  match c.program.sections with
  | [s] =>
    (List.range 5).map fun j =>
      imageWord (@image (c.symMap (fun _ => base) noTab noTab noTab noTab)
        (sectionUnit c.program 0 s) (sectionLayout c 0 s base))
        (itemAddr c.program 0 s base (2 + j)).toInt
  | _ => []

/-- The words `as` assembles. -/
def asWords : List (List UInt8) :=
  [[0x02, 0x7c, 0x5f, 0xc8], [0x01, 0x7c, 0x03, 0xc8], [0xc3, 0xff, 0xff, 0x35],
    [0x86, 0x80, 0xe5, 0xf8], [0xc0, 0x03, 0x5f, 0xd6]]

#guard match check tgt prog with
  | .ok c => words c 0x400000 == asWords && words c 0x7ffffffffffffff8 == asWords
  | .error _ => false

-- The loop's label, and so its first instruction, at the base; the `cbnz` 12 bytes on, past the
-- signed boundary at the second base.
#guard match check tgt prog with
  | .ok c => c.labelAddr (fun _ => 0x400000) ".Lretry" == some 0x400000 &&
      c.labelAddr (fun _ => 0x7ffffffffffffff8) ".Lretry" == some 0x7ffffffffffffff8 &&
      (match c.program.sections with
        | [s] => (itemAddr c.program 0 s 0x7ffffffffffffff8 4).toInt == -2 ^ 63
        | _ => false)
  | .error _ => false

/-! ## The checked program's sections -/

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

theorem text_sections {c : CheckedProgram} (hc : check tgt prog = .ok c)
    (hrel : (Layout.relaxFlags prog).all (!·.2) = true) : c.program.sections = [text] := by
  rw [(check_ok hc).2, Layout.relax, Layout.relaxedAt_none _ hrel, expand_sections_none]
  rfl

theorem hsec {c : CheckedProgram} (hc : check tgt prog = .ok c)
    (hrel : (Layout.relaxFlags prog).all (!·.2) = true) : c.program.sections[0]? = some text := by
  rw [text_sections hc hrel]; rfl

theorem xchg_at : BlockAt text 1 xchg.prog :=
  BlockAt.of_append (pre := [Item.kraken (.label "f")])
    (post := swpB.items ++ [Item.kraken (Emit.ins (.RET .X30)), Item.kraken (.label ".Lf_end")])
    (by simp [text, List.append_assoc])

theorem swp_at : BlockAt text 5 swpB.prog :=
  BlockAt.of_append (pre := [Item.kraken (.label "f")] ++ xchg.items)
    (post := [Item.kraken (Emit.ins (.RET .X30)), Item.kraken (.label ".Lf_end")])
    (by simp [text, List.append_assoc])

/-! ## The contracts, on the checked program -/

/-- The retry loop's contract: safe, and live under the rely. -/
def xchgP : Progressing machine (CellG Width.b8.mem) :=
  exchangeP .baseline rfl .b8 .relaxed .X0 .X1 .X2 .X3 ".Lretry" xchg.valid
/-- The LSE block's contract. -/
def swpV : Verified (CellG Width.b8.mem) :=
  exchangeV { lse := true } rfl .b8 .seqCst .X4 .X5 .X6 .X7 ".Lunused" swpB.valid

/-- **The retry loop's `Progressing` contract on the checked program**, with `.text` at any
4-aligned base: the raw runs of the decoded section from the loop's address are safe and live
under the rely, for every resolver meeting the contract's requirement. -/
theorem xchg_progressing {c : CheckedProgram} (hc : check tgt prog = .ok c)
    (hrel : (Layout.relaxFlags prog).all (!·.2) = true) (base : Int64)
    (hb : base.toBitVec.toNat % 4 = 0) :
    let S := c.symMap (fun _ => base) noTab noTab noTab noTab
    let U := sectionUnit c.program 0 text
    let A := itemAddr c.program 0 text base 1
    letI := sectionWF c 0 text (hsec hc hrel) base
    letI := decodedWF S U
    ∃ lv : Kraken.WellFormedLayout xchgP.prog, Link.A64Layout xchgP.prog ∧
      (∀ j ≤ xchgP.prog.length, xchgP.prog.toExecutable.addrOf j = A + Int64.ofNat (sizeTo xchgP.prog j)) ∧
      ∀ R, xchgP.req R → ∀ g s₀, xchgP.pre lv g s₀ →
        Guarantee machine (Executable.withResolver (decoded S U).toExecutable R)
          (xchgP.stop lv g) (xchgP.inv lv g s₀)
          (fun st => xchgP.post lv g s₀ st ∧ Clobbers.Agree xchgP.clobbers s₀ st.data) ⟨s₀, A⟩ :=
  block_runs_progressing_checked (hsec hc hrel) (fun _ => base) hb noTab noTab noTab noTab xchg
    xchgP rfl xchg_at

/-- **The LSE block's `Verified` contract on the checked program**, with `.text` at any 4-aligned
base, linked against any resolver. -/
theorem swp_verified {c : CheckedProgram} (hc : check tgt prog = .ok c)
    (hrel : (Layout.relaxFlags prog).all (!·.2) = true) (base : Int64)
    (hb : base.toBitVec.toNat % 4 = 0) (R : SymbolResolver) :
    let S := c.symMap (fun _ => base) noTab noTab noTab noTab
    let U := sectionUnit c.program 0 text
    let A := itemAddr c.program 0 text base 5
    letI := sectionWF c 0 text (hsec hc hrel) base
    letI := decodedWF S U
    ∃ lv : Kraken.WellFormedLayout swpV.prog, Link.A64Layout swpV.prog ∧
      (∀ j ≤ swpV.prog.length, swpV.prog.toExecutable.addrOf j = A + Int64.ofNat (sizeTo swpV.prog j)) ∧
      ∀ g s, swpV.pre lv g s → Step.Run R (decoded S U)
        (fun st => st.pc = A + Int64.ofNat (sizeTo swpV.prog swpV.prog.length) ∧
          swpV.post lv g s st.data ∧ Clobbers.Agree swpV.clobbers s st.data) ⟨s, A⟩ :=
  block_runs_verified_checked (hsec hc hrel) (fun _ => base) hb noTab noTab noTab noTab swpB
    swpV rfl swp_at R

/-! ## The ELF-facing form, at the modelled image

`block_runs_progressing_agree` with the decoded section as the linked unit and the modelled image
as the linked image: its premises hold (`checked_match`), linked-word agreement by `rfl`. -/

/-- **The `_agree` form's premises hold at the modelled link**, and the theorem applies. -/
theorem xchg_agree {c : CheckedProgram} (hc : check tgt prog = .ok c)
    (hrel : (Layout.relaxFlags prog).all (!·.2) = true) (base : Int64)
    (hb : base.toBitVec.toNat % 4 = 0) : True := by
  let S := c.symMap (fun _ => base) noTab noTab noTab noTab
  let U := sectionUnit c.program 0 text
  letI := sectionWF c 0 text (hsec hc hrel) base
  letI := decodedWF S U
  obtain ⟨hle, hm, -, hA⟩ := checked_match (hsec hc hrel) (fun _ => base) noTab noTab noTab noTab
    (BlockCode.of_block xchg) xchg_at
  have hlab : ∀ j l, xchg.prog[j]? = some (.label l) → (decoded S U)[1 + j]? = some (.label l) := by
    intro j l h
    obtain ⟨hj, hcj⟩ := List.getElem?_eq_some_iff.mp h
    rcases hm j hj with ⟨l', hc', hw⟩ | ⟨d, _, hc', -⟩
    · rw [hcj] at hc'; cases hc'; exact hw
    · rw [hcj] at hc'; cases hc'
  have hW : ∀ j ins, xchg.prog[j]? = some (.instr ins) → ∀ d',
      Decode.decodeBytes (imageWord (@image S U (sectionLayout c 0 text base))
        (itemAddr c.program 0 text base 1 + Int64.ofNat (sizeTo xchg.prog j)).toInt) = some d' →
      (decoded S U)[1 + j]? = some (.instr d') := by
    intro j ins h d' hd
    obtain ⟨hj, hcj⟩ := List.getElem?_eq_some_iff.mp h
    rcases hm j hj with ⟨l', hc', -⟩ | ⟨d, _, hc', -, -, d'', hd'', hw⟩
    · rw [hcj] at hc'; cases hc'
    · have e : Link.pcOf (decoded S U) (1 + j) =
          (itemAddr c.program 0 text base 1 + Int64.ofNat (sizeTo xchg.prog j)).toInt :=
        congrArg Int64.toInt (hA j (Nat.le_of_lt hj))
      rw [e] at hd''
      have : d'' = d' := Option.some.inj (hd''.symm.trans hd)
      subst this; exact hw
  have := block_runs_progressing_agree (hsec hc hrel) (fun _ => base) noTab noTab noTab noTab xchg
    xchgP rfl xchg_at (decoded S U) (Link.a64_decoded S U (Link.a64_unit c 0 text (hsec hc hrel) base hb))
    1 (Nat.le_trans (Nat.le_add_right 1 _) hle) hA hlab (@image S U (sectionLayout c 0 text base)) (fun _ _ _ => rfl) hW
  trivial

/-- Both bases of the guards are 4-aligned. -/
example : (0x400000 : Int64).toBitVec.toNat % 4 = 0 ∧
    (0x7ffffffffffffff8 : Int64).toBitVec.toNat % 4 = 0 := by decide

end A64AtomicCheckedTests
