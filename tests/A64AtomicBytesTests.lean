/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Bytes

/-!
# The atomic blocks' bytes: witnesses for the premises (milestone 20, step 20.20a, A4)

The theorems of `AArch64Asm.Atomic.Bytes` take the image-byte match (`ImageMatchL`), the
resolution premise (`LabelsAt`) and the AArch64 layout (`Link.A64Layout`) as premises. These
fixtures discharge them on concrete units, so a change that makes a premise unsatisfiable (slice
indexing, label lookup, the relocation kinds) fails here while the proofs still compile:

* **the baseline 64-bit exchange** after a 4-byte prefix: its retry label at PC 4, `ldxr` at 4,
  `stxr` at 8 and `cbnz` at 12, against the bytes `as` assembles. `block_resolved`,
  `block_labels` and `block_branch` give the decoded `cbnz` displacement −8. The symbol map
  is the standard `Encode.withLink` one, with no GOT slot for the label;
* **a fence's contract run on its bytes** (`block_runs_verified`), at the 4-byte layout;
* **the 8-byte layout is refused**: under it a `dmb` at PC 0 falls through to PC 8, and the
  AArch64 layout premise does not hold (`not_a64_8`);
* **a misaligned layout is refused**: a `dmb` at PC 2 meets the image and label premises, but
  not the AArch64 layout premise (`not_a64_misaligned`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.AArch64
open AArch64Asm AArch64Asm.Atomic AArch64Asm.Atomic.Bytes
open AArch64Asm.Link (pcOf imageWord)

namespace A64AtomicBytesTests

/-! ## The baseline 64-bit exchange -/

/-- `.Lretry: ldxr x2, [x0]; stxr w3, x1, [x0]; cbnz w3, .Lretry`. -/
def xchg : InlineBlock :=
  ⟨.baseline, .exchange .b8 .relaxed .X0 .X1 .X2 .X3 ".Lretry", by decide +kernel⟩

theorem xchg_prog : xchg.prog =
    [.label ".Lretry", ldxW .b8 false .X2 .X0, stxW .b8 false .X3 .X1 .X0,
      cbnzW .X3 ".Lretry"] := rfl

def pfx : Kraken.AArch64.Program := [Emit.ins (w := .W64) .NOP]
def sfx : Kraken.AArch64.Program := [Emit.ins (w := .W64) .NOP]

/-- The unit's decoded block: the `cbnz` by displacement −8. -/
def decoded : Kraken.AArch64.Program :=
  [.label ".Lretry", ldxW .b8 false .X2 .X0, stxW .b8 false .X3 .X1 .X0,
    withTarget (cbnzW .X3 ".Lretry") (.int64 (-8))]

abbrev U : Kraken.AArch64.Program := pfx ++ (decoded ++ sfx)

/-- Every directive 4 bytes (the label none), from 0. -/
@[instance_reducible]
def wf4 : WellFormedLayout U where
  start := 0
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

/-- The symbol map of a static link with no GOT, PLT or TLS: `.Lretry` at 4. -/
def syms : Decode.SymMap :=
  VerifiedAsm.Encode.withLink (K := Encode.RelocKind)
    (fun l => if l = ".Lretry" then some 4 else none)
    (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)

/-- The image: the prefix's `nop`, then `ldxr x2, [x0]`, `stxr w3, x1, [x0]`,
`cbnz w3, .-8`, as `as` assembles them. -/
def img : Int → UInt8 := fun pos =>
  ([0x1f, 0x20, 0x03, 0xd5, 0x02, 0x7c, 0x5f, 0xc8, 0x01, 0x7c, 0x03, 0xc8,
    0xc3, 0xff, 0xff, 0x35] : List UInt8)[pos.toNat]!

theorem image : @ImageMatchL syms img U wf4.toLayout 1 xchg.prog := by
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by change j < 4 at hj; omega
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨".Lretry", rfl, rfl⟩
  all_goals refine Or.inr ⟨_, _, rfl, rfl, ?_, _, ?_, rfl⟩ <;> rfl

/-- The label has no GOT slot: `LabelsAt` asks only for the branch kinds. -/
example : syms .adrGotPage ".Lretry" = none := rfl

theorem labels : @LabelsAt syms U wf4.toLayout 1 xchg.prog := by
  intro j l hj
  have hjl : j < 4 := (List.getElem?_eq_some_iff.mp hj).1
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> cases hj
  exact ⟨rfl, rfl⟩

theorem a64_4 : @Link.A64Layout U wf4.toLayout := by
  refine ⟨fun _ _ _ => rfl, fun j ins h => ?_⟩
  have hj : j < 6 := (List.getElem?_eq_some_iff.mp h).1
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The `cbnz` (block directive 3, at PC 12) decodes to the branch by −8. -/
example : U[1 + 3]? = some (withTarget (cbnzW .X3 ".Lretry") (.int64 (-8))) := by
  letI := wf4
  exact block_resolved (b := xchg) image (j := 3) (by decide)

/-- The retry label's address is 4. -/
example : @Kraken.Labels.label! (@Kraken.Program.toExecutable _ _ U wf4.toLayout).labels
    ".Lretry" = (4 : Int64) := by
  letI := wf4
  exact block_labels (b := xchg) image (j := 0) rfl

/-- The branch targets the label at block index 0, by `pcOf 1 - pcOf 4`. -/
example : letI := wf4
    ∃ j', xchg.prog[j']? = some (.label ".Lretry") ∧
      U[1 + 3]? = some (withTarget (cbnzW .X3 ".Lretry")
        (disp (pcOf U (1 + 3)) (pcOf U (1 + j')))) := by
  letI := wf4
  exact block_branch (b := xchg) image labels (j := 3) (by decide) rfl

example : letI := wf4; pcOf U 1 = 4 ∧ pcOf U 4 = 12 := by
  letI := wf4
  exact ⟨rfl, rfl⟩

/-! ## A fence's contract on its bytes -/

/-- `dmb ish`. -/
def fence : InlineBlock := ⟨.baseline, .fence .seqCst, by decide⟩

/-- A contract for the fence: it changes nothing. -/
def fenceV : Verified Unit where
  toFragment := fence.toFragment
  pre := fun _ _ _ => True
  post := fun _ _ s s' => s' = s
  closed := closed_prog fence
  spec := by
    intro l g s _hs
    letI : WellFormedLayout fence.prog := l
    have h := Step.dmb (R := Executable.resolver fence.prog.toExecutable) (s := s) (k := 0)
      (p := fence.prog)
      (post := fun st => st.pc = fence.prog.toExecutable.addrOf fence.prog.length ∧
        st.data = s ∧ fence.clobbers.Agree s st.data)
      rfl (.done _ ⟨rfl, rfl, Clobbers.Agree.refl _ _⟩)
    rw [Kraken.Executable.addrOf_zero] at h
    unfold Step.Run at h
    rw [step1_withResolver_resolver] at h
    exact h

abbrev empty : Kraken.AArch64.Program := []
abbrev F : Kraken.AArch64.Program := empty ++ (fence.prog ++ empty)

/-- The fence's unit with every directive `sz` bytes. -/
@[instance_reducible]
def wfF (sz : Nat) (hsz : 0 < sz) (hno : sz < 2 ^ 64) : WellFormedLayout F where
  start := 0
  instrSize _ := sz
  instrSize_pos _ := hsz
  no_overflow := by
    change sz + 0 < 2 ^ 64
    simpa using hno
  unique_labels := by decide

def noSyms : Decode.SymMap := fun _ _ => none
def dmbImg : Int → UInt8 := fun k => ([0xbf, 0x3b, 0x03, 0xd5] : List UInt8)[k.toNat]!

theorem fenceImage (sz : Nat) (hsz : 0 < sz) (hno : sz < 2 ^ 64) :
    @ImageMatchL noSyms dmbImg F (wfF sz hsz hno).toLayout empty.length fenceV.prog := by
  intro j hj
  have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  subst j
  refine Or.inr ⟨_, _, rfl, rfl, rfl, _, ?_, rfl⟩
  exact Decode.Inverse.encode_resolveWith_decode (S := noSyms) (pc := 0)
    (i := ⟨.W64, .DMB .ISH⟩) rfl rfl

theorem fenceLabels (sz : Nat) (hsz : 0 < sz) (hno : sz < 2 ^ 64) :
    @LabelsAt noSyms F (wfF sz hsz hno).toLayout empty.length fenceV.prog := by
  intro j l hj
  rcases j with _ | j <;> cases hj

/-- **The contract runs on the bytes** at the 4-byte layout: from PC 0 to PC 4, with nothing
changed. -/
theorem fence_runs (R : SymbolResolver) :
    letI := wfF 4 (by decide) (by decide)
    Link.RunsAt R empty fence.prog empty (fun _ => True)
      (fun s s' => s' = s ∧ Clobbers.Agree fence.clobbers s s') := by
  letI := wfF 4 (by decide) (by decide)
  have h4 : Link.A64Layout F := ⟨fun _ _ _ => rfl, fun j ins h => by
    rcases j with _ | j
    · rfl
    · cases h⟩
  obtain ⟨_, _, _, h⟩ := block_runs_verified (b := fence) fenceV rfl R
    (before := empty) (code := fence.prog) (rest := empty) rfl (fenceImage 4 _ _)
    (fenceLabels 4 _ _) h4
  exact h ()

example : letI := wfF 4 (by decide) (by decide); F.toExecutable.addrOf 1 = 4 := rfl

/-- **The 8-byte layout is refused**: the image and label premises hold under it (and there a
`dmb` at PC 0 would fall through to PC 8), but the AArch64 layout premise does not. -/
theorem not_a64_8 : ¬ @Link.A64Layout F (wfF 8 (by decide) (by decide)).toLayout := by
  intro h
  have := h.1 0 ⟨.W64, .DMB .ISH⟩ rfl
  cases this

example : letI := wfF 8 (by decide) (by decide); F.toExecutable.addrOf 1 = 8 := rfl

/-! ## A misaligned layout is refused -/

/-- The fence's unit with 4-byte directives, from PC 2. -/
@[instance_reducible]
def wfF2 : WellFormedLayout F where
  start := 2
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

/-- `dmb ish`'s bytes from PC 2. -/
def dmbImg2 : Int → UInt8 := fun k => ([0xbf, 0x3b, 0x03, 0xd5] : List UInt8)[(k - 2).toNat]!

theorem fenceImage2 : @ImageMatchL noSyms dmbImg2 F wfF2.toLayout empty.length fenceV.prog := by
  intro j hj
  have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  subst j
  refine Or.inr ⟨_, _, rfl, rfl, rfl, _, ?_, rfl⟩
  exact Decode.Inverse.encode_resolveWith_decode (S := noSyms) (pc := 2)
    (i := ⟨.W64, .DMB .ISH⟩) rfl rfl

theorem fenceLabels2 : @LabelsAt noSyms F wfF2.toLayout empty.length fenceV.prog := by
  intro j l hj
  rcases j with _ | j <;> cases hj

/-- **The misaligned layout is refused**: with the `dmb` at PC 2, 4 bytes wide, the image and
label premises hold (`fenceImage2`, `fenceLabels2`), but the AArch64 layout premise does not:
the instruction is not at a multiple of 4. -/
theorem not_a64_misaligned : ¬ @Link.A64Layout F wfF2.toLayout := by
  intro h
  have := h.2 0 ⟨.W64, .DMB .ISH⟩ rfl
  revert this
  decide

example : letI := wfF2; F.toExecutable.addrOf 0 = 2 := rfl

end A64AtomicBytesTests
