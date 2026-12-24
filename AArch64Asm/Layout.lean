/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Program.AArch64
public import Kraken.AArch64.Semantics
public import Std.Data.HashSet.Lemmas

/-!
# AArch64 section layout and branch relaxation

**Layout.** `layout p relaxed` gives every item of `p` its offset in its section, and every
label its section and offset. GNU `as` concatenates the entries of a program with the same
section name, so offsets are per section *name*: an entry starts where the previous entry of
its name ended. An instruction is 4 bytes (8, or 4 for `b.al`/`b.nv`, once relaxed, below);
bytes, data words and zero fill are their size; an alignment to `2 ^ k` pads from the section
offset to its next multiple of `2 ^ k` (whatever the fill: both fills pad by the same amount);
labels, `.loc`, CFI, comments, `.comm` (`Item.comm`) and TLS-descriptor call markers take no
space where they are; a local common symbol is allocated at the end of `.bss`, as `as` does.
Offsets are exact only for a program whose instructions are all at word offsets (GNU `as` pads
before an instruction otherwise), which the checker requires (`AArch64Asm.Interface`).

**Branch relaxation.** A conditional branch (`b.cond`, `cbz`, `cbnz`) reaches
`[-2^20, 2^20 - 4]` bytes from itself, a test branch (`tbz`, `tbnz`) `[-2^15, 2^15 - 4]`, and GNU
`as` does not relax them: it rejects one out of range. `relax` rewrites each conditional
branch to a local label of its own section name (a `Candidate`) that does not reach its target
as a branch over an unconditional `b`, which reaches ±128 MiB, and needs no fresh label:

* `b.cc L` becomes `b.!cc #8; b L`, and `b.al L` and `b.nv L` (both always taken: Kraken's
  `CondCode.interp`) become `b L` (never inverted: `CondCode.invert AL = NV`);
* `cbz r, L` becomes `cbnz r, #8; b L`, and `cbnz` becomes `cbz`;
* `tbz r, #n, L` becomes `tbnz r, #n, #8; b L`, and `tbnz` becomes `tbz`.

`#8` is a literal displacement, relative to the instruction in Kraken and in `as`.

The candidates are found once. Each has a flag, "relaxed"; all start unset. Each round lays
the program out with the relaxed candidates at their new size and sets the flag of every
unrelaxed candidate that does not reach its target; the rounds stop when one sets nothing. A
flag is never cleared (`step_keeps`), so there are at most as many rounds as candidates plus
one, which is the fuel of the structural recursion `fixFlags`, and the fuel always suffices:
`relaxFlags_fixpoint` says that when it stops, every unrelaxed candidate reaches its target at
the final layout (`Candidate.reaches`: a resolved distance, a multiple of 4, in range; a
candidate whose distance is not a multiple of 4 is relaxed, and the checker refuses it). That holds even though alignment padding can shrink when a branch before it
grows, so that a branch relaxed in an early round might have reached in the final layout: it is
kept relaxed, which is correct, only not minimal.
-/

@[expose] public section
open VerifiedAsm

namespace AArch64Asm.Layout

open Kraken.AArch64

/-- An item's position: its section entry and index in `Program.sections` and `Section.items`. -/
abbrev ItemPos := Nat × Nat

/-! ## The rewrite -/

/-- The reach of a conditional (`b.cond`, `cbz`, `cbnz`: 19-bit) or test (`tbz`, `tbnz`:
14-bit) branch, in bytes from the branch, and its target; `none` for other instructions. -/
def condBranch? (i : Instr) : Option (ConstExpr × Int × Int) :=
  match i with
  | ⟨_, .B_cond _ t⟩ | ⟨_, .CBZ _ t⟩ | ⟨_, .CBNZ _ t⟩ => some (t, -2 ^ 20, 2 ^ 20 - 4)
  | ⟨_, .TBZ _ _ t⟩ | ⟨_, .TBNZ _ _ t⟩ => some (t, -2 ^ 15, 2 ^ 15 - 4)
  | _ => none

/-- The relaxed form of a conditional branch (see the module documentation); any other
instruction is unchanged. -/
def relaxInstr (i : Instr) : List Instr :=
  match i with
  | ⟨_, .B_cond .AL t⟩ | ⟨_, .B_cond .NV t⟩ => [⟨.W64, .B t⟩]
  | ⟨_, .B_cond c t⟩ => [⟨.W64, .B_cond c.invert (.int64 8)⟩, ⟨.W64, .B t⟩]
  | ⟨w, .CBZ r t⟩ => [⟨w, .CBNZ r (.int64 8)⟩, ⟨.W64, .B t⟩]
  | ⟨w, .CBNZ r t⟩ => [⟨w, .CBZ r (.int64 8)⟩, ⟨.W64, .B t⟩]
  | ⟨w, .TBZ r n t⟩ => [⟨w, .TBNZ r n (.int64 8)⟩, ⟨.W64, .B t⟩]
  | ⟨w, .TBNZ r n t⟩ => [⟨w, .TBZ r n (.int64 8)⟩, ⟨.W64, .B t⟩]
  | i => [i]

/-- The inverted condition holds exactly when the condition does not, except for `AL` and
`NV`, which always hold (so `b.!cc #8; b L` branches to `L` exactly when `b.cc L` does). -/
theorem invert_interp (c : CondCode) (h : c ≠ .AL ∧ c ≠ .NV) (s : StatusFlags) :
    c.invert.interp s = !c.interp s := by
  cases c <;> simp_all [CondCode.invert, CondCode.interp] <;> cases s.n <;> cases s.v <;> simp

/-- `b.al` and `b.nv` always branch, as `b` does. -/
theorem al_nv_interp (s : StatusFlags) : CondCode.AL.interp s = true ∧ CondCode.NV.interp s = true :=
  ⟨rfl, rfl⟩

/-! ## Layout -/

/-- `2 ^ k` for an alignment item, capped at `2 ^ maxLog2Align` (a larger alignment is refused
by the structural checker; the cap keeps the layout from computing a huge power). -/
def alignBytes (k : Nat) : Nat := 2 ^ min k maxLog2Align

/-- The padding of an alignment to `a` bytes at offset `off`. -/
def padding (a off : Nat) : Nat := (a - off % a) % a

/-- The size of an item at section offset `off`; `relaxed` for a relaxed branch. -/
def itemSize (relaxed : Bool) (off : Nat) : Item → Nat
  | .kraken (.instr i) => if relaxed then 4 * (relaxInstr i).length else 4
  | .kraken (.label _) | .loc .. | .cfi _ | .comment _ | .comm _ | .tlsdescCall _ => 0
  | .kraken (.byteArray b) => b.size
  | .kraken (.word n _) => n
  | .zero n => n
  | .align k _ => padding (alignBytes k) off

/-- A program's layout: each item's offset in its section (`offsets[si][ii]`), each section
name's size, and each label's section name and offset (its first definition). -/
structure Layout where
  offsets : Array (Array Nat)
  sizes : Std.HashMap String Nat
  labels : Std.HashMap Kraken.Label (String × Nat)
  /-- The offset in `.bss` of each local common symbol. -/
  commons : Std.HashMap Kraken.Label Nat := {}

/-- The offset of the item at `pos`. -/
def Layout.offset (L : Layout) (pos : ItemPos) : Nat :=
  (L.offsets[pos.1]?.bind (·[pos.2]?)).getD 0

/-- The layout of `p`, with the instructions `relaxed` says at their relaxed size (see the
module documentation). -/
def layout (p : Program) (relaxed : ItemPos → Bool) : Layout :=
  let (offsets, sizes, labels) := p.sections.zipIdx.foldl
    (init := ((#[] : Array (Array Nat)), ({} : Std.HashMap String Nat),
      ({} : Std.HashMap Kraken.Label (String × Nat))))
    fun (offsets, sizes, labels) (s, si) =>
      let n := s.name.name
      let (o, off, labels) := s.items.zipIdx.foldl
        (init := ((#[] : Array Nat), sizes.getD n 0, labels))
        fun (o, off, labels) (it, ii) =>
          let labels := match it with
            | .kraken (.label l) => if labels.contains l then labels else labels.insert l (n, off)
            | _ => labels
          (o.push off, off + itemSize (relaxed (si, ii)) off it, labels)
      (offsets.push o, sizes.insert n off, labels)
  -- `as` allocates the local common symbols at the end of `.bss`, each at its alignment, in
  -- `Program.commOrder` (black-box `as` 2.45.1 and 2.46), wherever their `.comm` is.
  let locals := p.commOrder.filterMap fun s => match s.binding, s.definition with
    | .«local», some (.common size align) => some (s.name, size, align)
    | _, _ => none
  let (bssEnd, commons) := locals.foldl (init := (sizes.getD ".bss" 0, ({} : Std.HashMap _ _)))
    fun (off, cs) (name, size, align) =>
      let start := off + padding (max align 1) off
      (start + size, if cs.contains name then cs else cs.insert name start)
  let sizes := if locals.isEmpty then sizes else sizes.insert ".bss" bssEnd
  { offsets, sizes, labels, commons }

/-! ## Candidates -/

/-- Every label's section name (its first definition). -/
def labelSections (p : Program) : Std.HashMap Kraken.Label String :=
  p.sections.foldl (init := {}) fun m s =>
    s.items.foldl (init := m) fun m it => match it with
      | .kraken (.label l) => if m.contains l then m else m.insert l s.name.name
      | _ => m

/-- The names of the program's global and weak symbols: a label is *local* when it is not one
(GNU `as` resolves a branch to a local label of the branch's section itself, and keeps a
relocation against any other symbol). -/
def exported (p : Program) : Std.HashSet Kraken.Label :=
  p.symbols.foldl (init := {}) fun m s => if s.binding == .local then m else m.insert s.name

/-- A label is local and defined in a section named `sec`. -/
def localIn (secs : Std.HashMap Kraken.Label String) (ex : Std.HashSet Kraken.Label)
    (sec : String) (l : Kraken.Label) : Bool :=
  secs[l]? == some sec && !ex.contains l

/-- A conditional branch that relaxation may rewrite: to `target + addend`, a local label of the
branch's own section name, reaching `[lo, hi]` from the branch. -/
structure Candidate where
  pos : ItemPos
  instr : Instr
  target : Kraken.Label
  addend : Int
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- The candidates of a program, in program order. -/
def candidates (p : Program) : List Candidate :=
  let secs := labelSections p
  let ex := exported p
  p.sections.zipIdx.flatMap fun (s, si) =>
    s.items.zipIdx.filterMap fun (it, ii) => match it with
      | .kraken (.instr i) => do
        let (t, lo, hi) ← condBranch? i
        let (l, a) ← AArch64.labelAddend t
        let c : Candidate := ⟨(si, ii), i, l, a, lo, hi⟩
        if localIn secs ex s.name.name l then some c else none
      | _ => none

/-- The distance from a candidate to its target at a layout (`none` if the label has none). -/
def Candidate.distance (L : Layout) (c : Candidate) : Option Int :=
  L.labels[c.target]?.map fun (_, o) => (o : Int) + c.addend - L.offset c.pos

/-- The candidate reaches its target at the layout: the distance is resolved, a multiple of 4
(so the branch can encode it) and in `[lo, hi]`. -/
def Candidate.reaches (L : Layout) (c : Candidate) : Bool :=
  match c.distance L with
  | some d => decide (c.lo ≤ d ∧ d ≤ c.hi ∧ d % 4 = 0)
  | none => false

/-! ## The fixpoint -/

/-- Candidates with their "relaxed" flags. -/
abbrev Flags := List (Candidate × Bool)

/-- The positions of the relaxed candidates. -/
def relaxedSet (F : Flags) : Std.HashSet ItemPos :=
  Std.HashSet.ofList ((F.filter (·.2)).map (·.1.pos))

/-- Whether the item at a position is a relaxed candidate. -/
def relaxedAt (F : Flags) : ItemPos → Bool :=
  let s := relaxedSet F
  fun pos => s.contains pos

/-- The layout of `p` with the relaxed candidates of `F` at their relaxed size. -/
def layoutWith (p : Program) (F : Flags) : Layout := layout p (relaxedAt F)

/-- One round: lay out, and relax every unrelaxed candidate that does not reach. -/
def step (L : Layout) (F : Flags) : Flags :=
  F.map fun (c, r) => (c, r || !c.reaches L)

/-- Some unrelaxed candidate does not reach at the layout. -/
def unreached (L : Layout) (F : Flags) : Bool :=
  F.any fun (c, r) => !r && !c.reaches L

/-- The rounds, with fuel. -/
def fixFlags (p : Program) : Nat → Flags → Flags
  | 0, F => F
  | n + 1, F =>
    let L := layoutWith p F
    if unreached L F then fixFlags p n (step L F) else F

/-- The flags at the fixpoint, starting with nothing relaxed and with one round per candidate,
plus one, as fuel (which suffices: `relaxFlags_fixpoint`). -/
def relaxFlags (p : Program) : Flags :=
  let C := candidates p
  fixFlags p (C.length + 1) (C.map (·, false))

/-- The final layout of `p`, after relaxation. -/
def finalLayout (p : Program) : Layout := layoutWith p (relaxFlags p)

/-- The section names where relaxation inserts code: those holding a relaxed instruction that
grows (`b.al`/`b.nv` relaxed stay 4 bytes). -/
def growingSections (p : Program) (relaxed : ItemPos → Bool) : Std.HashSet String :=
  p.sections.zipIdx.foldl (init := {}) fun m (s, si) =>
    if s.items.zipIdx.any fun
      | (.kraken (.instr i), ii) => relaxed (si, ii) && (relaxInstr i).length > 1
      | _ => false
    then m.insert s.name.name else m

/-- Where each item that takes space ends, in the program as given (`(section name, end)`) and
at the layout `L` with the instructions `relaxed` says relaxed. Within a section name such
items do not overlap, so an end names one item. -/
def itemEnds (p : Program) (relaxed : ItemPos → Bool) (L : Layout) :
    Std.HashMap (String × Nat) Nat :=
  let L0 := layout p fun _ => false
  p.sections.zipIdx.foldl (init := {}) fun m (s, si) =>
    s.items.zipIdx.foldl (init := m) fun m (it, ii) =>
      let o0 := L0.offset (si, ii)
      let n0 := itemSize false o0 it
      if n0 == 0 then m else
      let o := L.offset (si, ii)
      m.insert (s.name.name, o0 + n0) (o + itemSize (relaxed (si, ii)) o it)

/-- The size, after relaxation, of a symbol at `l` given `n` bytes in the program as given: from
`l` to the end of the item that ended `n` bytes after `l` (`ends`, `itemEnds`), at the new
layout `L`; `none` if no item ended there (the extent ends inside an item, or past the
section). A size of 0 stays 0. -/
def newExtent (p : Program) (ends : Std.HashMap (String × Nat) Nat) (L : Layout)
    (l : Kraken.Label) (n : Nat) : Option Nat :=
  if n == 0 then some 0 else
  match (layout p fun _ => false).labels[l]?, L.labels[l]? with
  | some (ls, o0), some (_, o) => ends[(ls, o0 + n)]?.map (· - o)
  | _, _ => none

/-- Expand the instructions at the positions `relaxed` says (`relaxInstr`), and give every
symbol of a literal size in a section name that grows the size of the same extent after
relaxation (`newExtent`; the checker refuses one whose extent does not map). -/
def expand (p : Program) (relaxed : ItemPos → Bool) : Program :=
  let G := growingSections p relaxed
  let L := layout p relaxed
  let ends := if G.isEmpty then {} else itemEnds p relaxed L
  let secs := labelSections p
  { p with
    sections := p.sections.zipIdx.map fun (s, si) =>
      { s with items := s.items.zipIdx.flatMap fun (it, ii) => match it with
          | .kraken (.instr i) =>
            if relaxed (si, ii) then (relaxInstr i).map fun j => .kraken (.instr j) else [it]
          | it => [it] }
    symbols := p.symbols.map fun sym => match sym.definition with
      | some (.atLabel (.bytes n) k) =>
        if !(secs[sym.name]?.map G.contains).getD false then sym else
        match newExtent p ends L sym.name n with
        | some n' => { sym with definition := some (.atLabel (.bytes n') k) }
        | none => sym
      | _ => sym }

/-- **Branch relaxation** (see the module documentation): the program with every candidate
relaxed at the fixpoint rewritten. -/
def relax (p : Program) : Program := expand p (relaxedAt (relaxFlags p))

/-! ## Correctness of the fixpoint -/

/-- The number of unrelaxed candidates. -/
def unrelaxed : Flags → Nat
  | [] => 0
  | (_, r) :: F => (if r then 0 else 1) + unrelaxed F

theorem step_fst (L : Layout) (F : Flags) : (step L F).map (·.1) = F.map (·.1) := by
  induction F with
  | nil => rfl
  | cons x F ih => simp_all [step]

/-- A relaxed candidate stays relaxed: the set of relaxed candidates only grows. -/
theorem step_keeps (L : Layout) (F : Flags) (c : Candidate) (h : (c, true) ∈ F) :
    (c, true) ∈ step L F := by
  simp only [step, List.mem_map]
  exact ⟨(c, true), h, by simp⟩

theorem unrelaxed_step_le (L : Layout) (F : Flags) : unrelaxed (step L F) ≤ unrelaxed F := by
  induction F with
  | nil => simp [step, unrelaxed]
  | cons x F ih =>
    obtain ⟨c, r⟩ := x
    simp only [step, List.map_cons, unrelaxed] at ih ⊢
    cases r <;> cases c.reaches L <;> simp <;> omega

/-- A round that relaxes something lowers the number of unrelaxed candidates. -/
theorem unrelaxed_step_lt (L : Layout) (F : Flags) (h : unreached L F = true) :
    unrelaxed (step L F) < unrelaxed F := by
  induction F with
  | nil => simp [unreached] at h
  | cons x F ih =>
    obtain ⟨c, r⟩ := x
    have hle := unrelaxed_step_le L F
    simp only [unreached, List.any_cons, Bool.or_eq_true] at h
    simp only [step, List.map_cons, unrelaxed] at ih hle ⊢
    rcases h with h | h
    · cases r <;> cases hc : c.reaches L <;> simp_all <;> omega
    · have := ih h
      cases r <;> cases c.reaches L <;> simp <;> omega

theorem unrelaxed_le_length : ∀ F : Flags, unrelaxed F ≤ F.length
  | [] => Nat.le_refl _
  | (_, r) :: F => by
    have := unrelaxed_le_length F
    simp only [unrelaxed, List.length_cons]; split <;> omega

/-- With more fuel than unrelaxed candidates, the rounds stop at a fixpoint: no unrelaxed
candidate is unreached at its layout. -/
theorem fixFlags_fixpoint (p : Program) :
    ∀ (n : Nat) (F : Flags), unrelaxed F < n →
      unreached (layoutWith p (fixFlags p n F)) (fixFlags p n F) = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, F, h => by
    simp only [fixFlags]
    split
    · rename_i hu
      exact fixFlags_fixpoint p n _ (Nat.lt_of_lt_of_le (unrelaxed_step_lt _ F hu) (by omega))
    · rename_i hu; simpa using hu

/-- **The fixpoint.** After relaxation, every candidate that is not relaxed reaches its target
at the final layout. -/
theorem relaxFlags_fixpoint (p : Program) :
    ∀ x ∈ relaxFlags p, x.2 = false → x.1.reaches (finalLayout p) = true := by
  have h := fixFlags_fixpoint p ((candidates p).length + 1) ((candidates p).map (·, false))
    (by have := unrelaxed_le_length ((candidates p).map (·, false)); simp at this; omega)
  intro x hx hr
  simp only [unreached, List.any_eq_false] at h
  have := h x hx
  simp only [hr, Bool.not_false, Bool.true_and, Bool.not_eq_true'] at this
  simpa [finalLayout, relaxFlags] using this

/-- The rounds keep the candidates: the flags are those of `candidates p`, in order. -/
theorem fixFlags_fst (p : Program) :
    ∀ (n : Nat) (F : Flags), (fixFlags p n F).map (·.1) = F.map (·.1)
  | 0, _ => rfl
  | n + 1, F => by
    simp only [fixFlags]
    split
    · rw [fixFlags_fst p n, step_fst]
    · rfl

theorem relaxFlags_fst (p : Program) : (relaxFlags p).map (·.1) = candidates p := by
  simp only [relaxFlags, fixFlags_fst, List.map_map]
  exact List.map_id'' (fun _ => rfl) _

/-- When no candidate is relaxed, no position is. -/
theorem relaxedAt_none (F : Flags) (h : F.all (!·.2) = true) : relaxedAt F = fun _ => false := by
  funext pos
  have : F.filter (·.2) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; simp only [List.all_eq_true] at h; simpa using h x hx
  simp [relaxedAt, relaxedSet, this]

/-- **A program that needs no relaxation.** When relaxation relaxes nothing in `p`, every
conditional branch of `p` to a local label of its own section name reaches its target at
`p`'s own layout, with every instruction 4 bytes. -/
theorem reaches_of_unrelaxed (p : Program) (h : (relaxFlags p).all (!·.2) = true) :
    ∀ c ∈ candidates p, c.reaches (layout p fun _ => false) = true := by
  intro c hc
  rw [← relaxFlags_fst] at hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  have hr : x.2 = false := by simp only [List.all_eq_true] at h; simpa using h x hx
  have := relaxFlags_fixpoint p x hx hr
  rwa [finalLayout, layoutWith, relaxedAt_none _ h] at this

end AArch64Asm.Layout
