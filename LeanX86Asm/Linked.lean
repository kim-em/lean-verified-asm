/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import Kraken.X64.OmniSemantics
public import Kraken.X64.Sep
public import LeanX86Asm.Verified
public import LeanX86Asm.Guarded

/-!
# Linked fragments: blocks that refer to labels outside themselves

A `Verified` fragment is label-closed: it uses only its own labels, because Kraken's lemmas that
run a part inside a larger program need that (`docs/KRAKEN.md`, feasibility gap 4). Some
building blocks cannot be closed: a jump-table dispatch reads a table in `.rodata` and jumps to
case labels in the function's body; a constant load reads a pool entry in `.rodata.cst8`.
A `Linked G` fragment is such a block:

* the `Fragment` (directives, CFI, clobbers) that goes in the code section;
* `data`: out-of-line data blocks for other sections (`DataBlock`: a section, an alignment, a
  label and Kraken data directives), such as a jump table. Data shared between blocks (a
  deduplicated constant pool) is emitted once by its owner instead and is not listed here;
* `externs`: the labels it refers to that are defined elsewhere;
* the contract, in the style of `LeanX86Asm.Link.Runs`: the fragment is run inside a link unit
  `W = pfx ++ (prog ++ rest)`, where `pfx` and `rest` are arbitrary (`pfx = []` is
  `Link.Runs`'s "at the start of `code ++ rest`"), from its first directive
  (`W.addrOf pfx.length`). The external labels' addresses are given by a function `A`, with
  the hypothesis that the unit resolves them so (`Resolves`). The precondition and
  postcondition see `A` (not a layout), and the memory image (a table's or a pool entry's
  bytes at their labels, `DataImage`) is an explicit separation-logic conjunct of the
  precondition. As in `Verified`, everything outside memory that `clobbers` does not name is
  unchanged (`Clobbers.Agree`).
* the postcondition `post A g e s st` relates the initial machine data `s` to the final
  machine *state* `st`, pc included, given the address `e` of the fragment's end: a fragment
  that falls through says `st.pc = e` (`FallsThrough`); a jump-table dispatch says that
  `st.pc` is the address of the indexed case label instead.

The unit is run with Kraken's plain `toExecutable` (no symbol resolver: linked fragments use
no relocation modifiers); this is `Link.Runs` at the default resolver, by Kraken's
`step1_withResolver_resolver`.

**Running in the middle of a unit.** Kraken's lifting lemmas need label-closed parts, and
`kstep` steps only literal indices of a concrete program (`docs/KRAKEN.md`, feasibility gaps
4 and 6), so Kraken itself has no way to run a non-closed fragment at an arbitrary position.
The linked blocks here are proved by stepping each instruction by hand (Kraken's `step_at` at
index `pfx.length + k` of `W`, with the instruction semantics unfolded), which works at any
position; that is why the contract quantifies over `pfx`. A linked fragment proved with
`kstep` could only take `pfx = []`.

**Composition.** `Verified.toLinked` views a closed fragment as a linked one (it is lifted
into the unit with `Sub` from `LeanX86Asm.Guarded`), and `Linked.seq` runs a falling-through
linked fragment and then another one, so verified and linked fragments compose in either
order (`Linked.thenVerified`, `Verified.thenLinked`).
-/
open Kraken (Layout WellFormedLayout Labels label! label?)
open Kraken.X64
open Std.ExtHashMap

@[expose] public section

namespace LeanX86Asm

/-! ## Label addresses and memory images of data -/

/-- Label addresses as a `Labels` instance: `l` resolves to `A l`. -/
@[reducible] def labelsOf (A : Kraken.Label → Int64) : Labels := ⟨fun l => some (A l)⟩

@[simp] theorem label!_labelsOf (A : Kraken.Label → Int64) (l : Kraken.Label) :
    @label! (labelsOf A) l = A l := rfl

/-- The value of a data word's expression `e` stored at `a` (`n` bytes), with labels at `A`: `.`
is `a`. No symbol modifiers are resolved. -/
def wordValue (A : Kraken.Label → Int64) (n : Nat) (e : ConstExpr) (a : Int64) : Int64 :=
  @ConstExpr.interp! (labelsOf A) inferInstance e ⟨a, a + .ofNat n⟩

/-- The memory image of data directives `ds` placed from address `a`, labels at `A`: a byte
array holds its bytes, a word of `n` bytes the little-endian bytes of its value
(`wordValue`), labels occupy nothing, and instructions are not data (`False`). -/
def DataImage (A : Kraken.Label → Int64) : _root_.Program → Int64 → Mem 64 → Prop
  | [], _ => emp
  | .label _ :: ds, a => DataImage A ds a
  | .byteArray b :: ds, a => Eq (b.data.toList.At a.toBitVec) ⋆ DataImage A ds (a + .ofNat b.size)
  | .word n e :: ds, a =>
    Eq ((Int.toBytes n (wordValue A n e a).toInt).At a.toBitVec) ⋆ DataImage A ds (a + .ofNat n)
  | .instr _ :: _, _ => fun _ => False

/-- An out-of-line data block: a label and Kraken data directives (words, byte arrays) in a
section, at an alignment of `2 ^ log2Align`. -/
structure DataBlock where
  sec : SectionName
  log2Align : Nat := 0
  label : Kraken.Label
  body : _root_.Program

/-- The block as program items: the alignment, the label, the data. -/
def DataBlock.items (b : DataBlock) : List (Item x86_64) :=
  [.align b.log2Align, .label b.label] ++ b.body.map (Item.kraken (A := x86_64))

/-- The block's bytes are in memory at its label (and `R` holds of the rest). -/
def DataBlock.Image (b : DataBlock) (A : Kraken.Label → Int64) : Mem 64 → Prop :=
  DataImage A b.body (A b.label)

/-! ## Runs inside a link unit -/

/-- The link unit `W` resolves each of `ls` to its address under `A`. -/
def Resolves (W : _root_.Program) [Layout W] (ls : List Kraken.Label) (A : Kraken.Label → Int64) :
    Prop :=
  ∀ l ∈ ls, W.toExecutable.labels.label? l = some (A l)

theorem Resolves.left {W : _root_.Program} [Layout W] {ls ms : List Kraken.Label}
    {A : Kraken.Label → Int64} (h : Resolves W (ls ++ ms) A) : Resolves W ls A :=
  fun l hl => h l (List.mem_append_left _ hl)

theorem Resolves.right {W : _root_.Program} [Layout W] {ls ms : List Kraken.Label}
    {A : Kraken.Label → Int64} (h : Resolves W (ls ++ ms) A) : Resolves W ms A :=
  fun l hl => h l (List.mem_append_right _ hl)

/-- `code`, at index `pfx.length` of the link unit `pfx ++ (code ++ rest)`, runs from every
state `s` satisfying `P` to a state `st` with `Q (end of code) s st`. -/
def LRuns (pfx code rest : _root_.Program) [WellFormedLayout (pfx ++ (code ++ rest))]
    (P : MachineData → Prop) (Q : Int64 → MachineData → MachineState → Prop) : Prop :=
  ∀ s, P s → Eventually (step1 (pfx ++ (code ++ rest)).toExecutable)
    (Q ((pfx ++ (code ++ rest)).toExecutable.addrOf (pfx.length + code.length)) s)
    ⟨s, (pfx ++ (code ++ rest)).toExecutable.addrOf pfx.length⟩

/-- A fragment that refers to labels outside itself, with a proved contract at every position
of every link unit (see the module documentation). -/
structure Linked (G : Type) extends Fragment where
  /-- Out-of-line data blocks for other sections (emitted with the fragment). -/
  data : List DataBlock := []
  /-- The labels defined outside the fragment that it refers to. -/
  externs : List Kraken.Label
  pre : (Kraken.Label → Int64) → G → MachineData → Prop
  /-- `post A g e s st`: from `s`, the run ended in `st`; `e` is the address of the end of the
  fragment. -/
  post : (Kraken.Label → Int64) → G → Int64 → MachineData → MachineState → Prop
  spec : ∀ (pfx rest : _root_.Program) [WellFormedLayout (pfx ++ (prog ++ rest))]
    (A : Kraken.Label → Int64) (g : G), Resolves (pfx ++ (prog ++ rest)) externs A →
    LRuns pfx prog rest (pre A g) (fun e s st => post A g e s st ∧ clobbers.Agree s st.data)

namespace Linked

variable {G G' : Type}

/-- Every run ends at the end of the fragment. -/
def FallsThrough (a : Linked G) : Prop :=
  ∀ A g e s st, a.post A g e s st → st.pc = e

/-- The contract in any unit `W` equal to `pfx ++ (prog ++ rest)`. -/
theorem spec' (a : Linked G) {W pfx rest : _root_.Program} [WellFormedLayout W]
    (hW : W = pfx ++ (a.prog ++ rest)) (A : Kraken.Label → Int64) (g : G)
    (hres : Resolves W a.externs A) (s : MachineData) (hs : a.pre A g s) :
    Eventually (step1 W.toExecutable)
      (fun st => a.post A g (W.toExecutable.addrOf (pfx.length + a.prog.length)) s st ∧
        a.clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf pfx.length⟩ := by
  subst hW; exact a.spec pfx rest A g hres s hs

/-- The contract at the start of a unit `prog ++ rest` (`Link.Runs`'s setting). -/
theorem spec_start (a : Linked G) (rest : _root_.Program) [WellFormedLayout (a.prog ++ rest)]
    (A : Kraken.Label → Int64) (g : G) (hres : Resolves (a.prog ++ rest) a.externs A)
    (s : MachineData) (hs : a.pre A g s) :
    Eventually (step1 (a.prog ++ rest).toExecutable)
      (fun st => a.post A g ((a.prog ++ rest).toExecutable.addrOf a.prog.length) s st ∧
        a.clobbers.Agree s st.data)
      ⟨s, (a.prog ++ rest).toExecutable.startAddr⟩ := by
  have := a.spec' (W := a.prog ++ rest) (pfx := []) (rest := rest) rfl A g hres s hs
  simpa using this

/-- The code items (CFI interleaved), for the code section. -/
def items (a : Linked G) : List (Item x86_64) := a.toFragment.items

/-- The data blocks as sections. -/
def dataSections (a : Linked G) : List (Section x86_64) :=
  a.data.map fun b => ⟨b.sec, b.items⟩

/-- Change the ghost type along `f`. -/
def comap (a : Linked G) (f : G' → G) : Linked G' where
  toFragment := a.toFragment
  data := a.data
  externs := a.externs
  pre A g := a.pre A (f g)
  post A g := a.post A (f g)
  spec pfx rest _ A g := a.spec pfx rest A (f g)

/-- Strengthen the precondition, weaken the postcondition, enlarge the clobbers. -/
def weaken (a : Linked G) (pre : (Kraken.Label → Int64) → G → MachineData → Prop)
    (post : (Kraken.Label → Int64) → G → Int64 → MachineData → MachineState → Prop)
    (c : Clobbers) (hpre : ∀ A g s, pre A g s → a.pre A g s)
    (hpost : ∀ A g e s st, pre A g s → a.post A g e s st → post A g e s st)
    (hc : a.clobbers.Sub c) : Linked G where
  prog := a.prog
  cfi := a.cfi
  clobbers := c
  data := a.data
  externs := a.externs
  pre := pre
  post := post
  spec pfx rest _ A g h s hs :=
    eventually_weaken _ _ _ _ (fun _ ⟨hp, ha⟩ => ⟨hpost A g _ s _ hs hp, ha.mono hc⟩)
      (a.spec pfx rest A g h s (hpre A g s hs))

/-- `b`'s precondition follows from `a`'s postcondition (`a` falling through). -/
def Chains (a b : Linked G) : Prop :=
  ∀ A g e s s', a.pre A g s → a.post A g e s ⟨s', e⟩ → a.clobbers.Agree s s' → b.pre A g s'

/-- **Sequential composition** of linked fragments; the first must fall through. -/
def seq (a b : Linked G) (hft : a.FallsThrough) (h : a.Chains b) : Linked G where
  prog := a.prog ++ b.prog
  cfi := (a.toFragment ++ b.toFragment).cfi
  clobbers := a.clobbers ∪ b.clobbers
  data := a.data ++ b.data
  externs := a.externs ++ b.externs
  pre := a.pre
  post A g e s st := ∃ e' s', a.post A g e' s ⟨s', e'⟩ ∧ a.clobbers.Agree s s' ∧
    b.post A g e s' st
  spec pfx rest l A g hres s hs := by
    revert l hres
    generalize hW : pfx ++ ((a.prog ++ b.prog) ++ rest) = W
    intro l hres
    have h₁ := a.spec' (pfx := pfx) (rest := b.prog ++ rest) (by rw [← hW, List.append_assoc])
      A g hres.left s hs
    refine eventually_trans _ _ _ _ h₁ ?_
    rintro ⟨s', pc⟩ ⟨hp, hag⟩
    have hpc := hft _ _ _ _ _ hp
    dsimp only at hpc hp hag
    subst hpc
    have h₂ := b.spec' (pfx := pfx ++ a.prog) (rest := rest)
      (by rw [← hW]; simp only [List.append_assoc]) A g hres.right s'
      (h A g _ s s' hs hp hag)
    rw [List.length_append] at h₂
    refine eventually_weaken _ _ _ _ ?_ h₂
    rintro st ⟨hq, hb⟩
    refine ⟨⟨_, s', hp, hag, ?_⟩, hag.trans hb⟩
    rw [List.length_append, ← Nat.add_assoc]
    exact hq

end Linked

/-! ## Closed fragments as linked ones -/

/-- A run of a label-closed `p`, in a program `W` it is part of (`Sub`). -/
theorem Eventually.of_sub {p W : _root_.Program} {_ : Layout p} {_ : Layout W} {i : Nat}
    (hsub : Sub p W i) (hcl : p.usedLabels ⊆ Kraken.Program.labels p)
    {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (step1 p.toExecutable) post init) :
    Eventually (step1 W.toExecutable) post init := by
  rw [← step1_withResolver_resolver] at h ⊢
  rw [toExecutable_resolver] at h ⊢
  exact Eventually.mono_of_zeroSizePrefix _ hsub.labels hcl hsub.dirs h

/-- The middle part `b` of `a ++ (b ++ rest)`, at the layout the unit induces on it. -/
theorem Sub.middle (a b rest : _root_.Program) [l : WellFormedLayout (a ++ (b ++ rest))] :
    @Sub b (layoutLeft (p₂ := rest) (layoutRight (p₁ := a) l)).toLayout (a ++ (b ++ rest))
      l.toLayout a.length :=
  (Sub.trans (Sub.left b rest (l := layoutRight (p₁ := a) l)) (Sub.right a (b ++ rest))).congr
    (Nat.add_zero _)

namespace Verified

variable {G : Type}

/-- A closed fragment, as a linked one without external labels. Its precondition must hold at
every layout (linked contracts do not see a layout), and it falls through. -/
def toLinked (v : Verified G) : Linked G where
  toFragment := v.toFragment
  externs := []
  pre _ g s := ∀ lv, v.pre lv g s
  post _ g e s st := st.pc = e ∧ ∃ lv, v.post lv g s st.data
  spec pfx rest l A g _ s hs := by
    letI lv := layoutLeft (p₂ := rest) (layoutRight (p₁ := pfx) l)
    have hsub := Sub.middle pfx v.prog rest (l := l)
    have h₂ := v.spec lv g s (hs lv)
    have h0 := hsub.addr 0 (Nat.zero_le _)
    rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at h0
    have hend := hsub.addr v.prog.length (Nat.le_refl _)
    change Eventually _ _ (⟨s, v.prog.toExecutable.startAddr⟩ : MachineState) at h₂
    rw [h0] at h₂
    refine eventually_weaken _ _ _ _ ?_ (Eventually.of_sub hsub v.closed h₂)
    rintro st ⟨hpc, hq, hb⟩
    exact ⟨⟨hpc.trans hend, lv, hq⟩, hb⟩

theorem toLinked_fallsThrough (v : Verified G) : v.toLinked.FallsThrough :=
  fun _ _ _ _ _ h => h.1

end Verified

namespace Linked

variable {G : Type}

/-- **A linked fragment, then a closed one.** `a` must fall through. -/
def thenVerified (a : Linked G) (hft : a.FallsThrough) (b : Verified G)
    (h : ∀ A g e s s', a.pre A g s → a.post A g e s ⟨s', e⟩ → a.clobbers.Agree s s' →
      ∀ lb, b.pre lb g s') : Linked G :=
  a.seq b.toLinked hft h

end Linked

/-- **A closed fragment, then a linked one.** -/
def Verified.thenLinked {G : Type} (v : Verified G) (a : Linked G)
    (h : ∀ (A : Kraken.Label → Int64) g s s', (∀ lv, v.pre lv g s) →
      (∃ lv, v.post lv g s s') → v.clobbers.Agree s s' → a.pre A g s') : Linked G :=
  v.toLinked.seq a v.toLinked_fallsThrough fun A g _ s s' hs hp ha => h A g s s' hs hp.2 ha

end LeanX86Asm
