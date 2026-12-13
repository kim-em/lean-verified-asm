/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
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
* `landingPads`: the labels it may reach by an indirect branch that CET tracks, each of which
  must start with `endbr64` (`Program.checkLandingPads`, in `LeanX86Asm.Program.LandingPads`);
* the contract. The fragment runs inside a link unit `W`, at index `i`, where it sits at the
  layout `lv` the unit induces on it (`Sub prog W i`: its directives are `W`'s from `i`, at the
  same addresses), linked against any symbol resolver `R` (`LRuns R W i`: Kraken's
  `step1 (W.toExecutable.withResolver R)`, as in `Link.Runs`). The external labels' addresses
  are given by a function `A`, with the hypothesis that the unit resolves them so (`Resolves`).
  The precondition and postcondition see the induced layout `lv` and `A`; the memory image (a
  table's or a pool entry's bytes at their labels, `DataImage`) is an explicit separation-logic
  conjunct of the precondition. As in `Verified`, everything outside memory that `clobbers` does
  not name is unchanged (`Clobbers.Agree`).
* the postcondition `post lv A g s st` relates the initial machine data `s` to the final
  machine *state* `st`, pc included: a fragment that falls through says that `st.pc` is the
  address of its end at `lv` (`FallsThrough`); a jump-table dispatch says that `st.pc` is the
  address of the indexed case label instead.

**Encodability.** The semantics computes a displacement such as `l - .` in 64 bits, but the
instruction encodes it in 32. The linked blocks' preconditions therefore require that every
encoded reference fits *at the fragment's actual addresses* (`lv`'s, which are the unit's):
`RipFits target next` for a `%rip`-relative displacement (`target - next`, `next` the address of
the instruction's end, is a signed 32-bit value: the linker's `R_X86_64_PC32` range check), and
`AbsFits a` for an absolute address in a sign-extended 32-bit displacement (`R_X86_64_32S`).
The semantic proofs do not use these conditions. They check field ranges at the addresses `lv`
supplies; they do not establish that `lv` matches the emitted instruction sizes or that an
assembler can realise it (a `WellFormedLayout` may give one `endbr64` `0x7fffffff` bytes, as in
`tests/ChainTests.lean`). So the range guarantee is conditional: when `lv` is the layout of the
actually encoded unit, every reference the contract covers fits its relocation field.

**Resolvers.** The contract holds linked against every resolver `R`, so a linked block runs in
the same execution as code proved with `Link.Runs R` (a GOT load in a PIC body,
`LeanX86Asm.Link.Chain`). The linked blocks here use no relocation modifiers, and their proofs
step each instruction under an arbitrary `R`. A closed `Verified` fragment is proved under the
default resolver only; it runs the same under every resolver when its directives' semantics do
not depend on the resolver (`ResolverFree`, which holds of every directive without a `.sym`
modifier, and is proved by `rfl` for concrete instruction shapes), which `Verified.toLinked`
asks for.

**Running in the middle of a unit.** Kraken's lifting lemmas need label-closed parts, and
`kstep` steps only literal indices of a concrete program (`docs/KRAKEN.md`, feasibility gaps
4 and 6), so Kraken itself has no way to run a non-closed fragment at an arbitrary position.
The linked blocks here are proved by stepping each instruction by hand (Kraken's
`step_at_withResolver` at index `i + k` of `W`, with the instruction semantics unfolded), which
works at any position; that is why the contract quantifies over `W` and `i`. `spec_mid` is the
contract in a unit `pfx ++ (prog ++ rest)` and `spec_start` at the start of `prog ++ rest`
(`Link.Runs`'s setting).

**Composition.** `Verified.toLinked` views a closed fragment as a linked one, with the same
precondition and postcondition at the induced layout (it is lifted into the unit with `Sub`
from `LeanX86Asm.Guarded`), and `Linked.seqWith` runs a falling-through linked fragment and
then another one, each at the layout the unit induces on it, from a precondition of the whole
that gives the first part's precondition and, with its postcondition, the second's (it may
state the second part's encodability, which no postcondition can give); `Linked.seq` takes the
first part's precondition. Verified and linked fragments compose in either order
(`Linked.thenVerified`, `Verified.thenLinked`).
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

/-! ## Encodable references -/

/-- `v` is a signed 32-bit value. -/
def Fits32 (v : Int64) : Prop := -2 ^ 31 ≤ v.toInt ∧ v.toInt < 2 ^ 31

/-- A `%rip`-relative 32-bit displacement to `target`, in an instruction ending at `next`, fits:
`target - next` is a signed 32-bit value. This is the linker's `R_X86_64_PC32` range check
(`RelocKind.range`, `Fixup.value` in `LeanX86Asm.Encode.Resolve`) for a displacement that is the
last field of its instruction (its addend is the distance from the field to the end, so
`S + A - P = target - next`). -/
def RipFits (target next : Int64) : Prop := Fits32 (target - next)

/-- An absolute address fits a sign-extended 32-bit displacement (`R_X86_64_32S`), as in
`jmp *table(,%idx,8)`. -/
def AbsFits (a : Int64) : Prop := Fits32 a

/-- The address of directive `k` of `p` at the layout `lv`. -/
abbrev addrIn (p : _root_.Program) (lv : WellFormedLayout p) (k : Nat) : Int64 :=
  (@Kraken.Program.toExecutable _ _ p lv.toLayout).addrOf k

/-! ## Resolver-independent code -/

/-- The directives' semantics do not depend on the symbol resolver. It holds of every directive
without a `.sym` modifier; for a concrete instruction shape (registers may be variables), each
directive's case is `fun _ _ _ => rfl`. -/
def ResolverFree (p : _root_.Program) : Prop :=
  ∀ d ∈ p, ∀ (L : Labels) (R₁ R₂ : SymbolResolver),
    @Directive.interp L R₁ d = @Directive.interp L R₂ d

theorem ResolverFree.append {p q : _root_.Program} (hp : ResolverFree p) (hq : ResolverFree q) :
    ResolverFree (p ++ q) := fun d hd => (List.mem_append.mp hd).elim (hp d) (hq d)

theorem Directives.interp_resolver {L : Labels} (R₁ R₂ : SymbolResolver) :
    ∀ (ds : List (Kraken.Sized _root_.Directive)),
      (∀ c ∈ ds, ∀ (L : Labels) (R₁ R₂ : SymbolResolver),
        @Directive.interp L R₁ c.directive = @Directive.interp L R₂ c.directive) →
      ∀ s pc ret, @Directives.interp L R₁ ds s pc ret = @Directives.interp L R₂ ds s pc ret
  | [], _, _, _, _ => rfl
  | c :: ds, h, s, pc, ret => by
    simp only [Directives.interp]
    rw [h c List.mem_cons_self L R₁ R₂]
    congr 1
    funext s'
    exact Directives.interp_resolver R₁ R₂ ds (fun c hc => h c (List.mem_cons_of_mem _ hc)) s' _ ret

/-- **Resolver independence.** A resolver-free program steps the same linked against every
resolver. -/
theorem step1_withResolver_of_free (R : SymbolResolver) {p : _root_.Program} [Layout p]
    (h : ResolverFree p) : step1 (p.toExecutable.withResolver R) = step1 p.toExecutable := by
  funext st post
  unfold step1 Executable.step
  dsimp only
  rw [Kraken.Executable.labels_withResolver, Kraken.Executable.directivesAtAddress_withResolver,
    Kraken.Executable.resolver_withResolver]
  rw [Directives.interp_resolver R p.toExecutable.resolver]
  intro c hc
  obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
  exact h _ (List.getElem_mem _)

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

/-- The unit `W`, linked against `R`, runs from directive `i` and every state `s` satisfying
`P` to a state `st` with `Q s st`. -/
def LRuns (R : SymbolResolver) (W : _root_.Program) [WellFormedLayout W] (i : Nat)
    (P : MachineData → Prop) (Q : MachineData → MachineState → Prop) : Prop :=
  ∀ s, P s → Eventually (step1 (W.toExecutable.withResolver R)) (Q s)
    ⟨s, W.toExecutable.addrOf i⟩

/-- The middle part `b` of `a ++ (b ++ rest)`, at the layout the unit induces on it. -/
theorem Sub.middle (a b rest : _root_.Program) [l : WellFormedLayout (a ++ (b ++ rest))] :
    @Sub b (layoutLeft (p₂ := rest) (layoutRight (p₁ := a) l)).toLayout (a ++ (b ++ rest))
      l.toLayout a.length :=
  (Sub.trans (Sub.left b rest (l := layoutRight (p₁ := a) l)) (Sub.right a (b ++ rest))).congr
    (Nat.add_zero _)

/-- The layout the unit `a ++ (b ++ rest)` induces on `b`. -/
abbrev midLayout (a b rest : _root_.Program) [l : WellFormedLayout (a ++ (b ++ rest))] :
    WellFormedLayout b :=
  layoutLeft (p₂ := rest) (layoutRight (p₁ := a) l)

/-- A fragment that refers to labels outside itself, with a proved contract at every position
of every link unit, linked against every resolver (see the module documentation). -/
structure Linked (G : Type) extends Fragment where
  /-- Out-of-line data blocks for other sections (emitted with the fragment). -/
  data : List DataBlock := []
  /-- The labels defined outside the fragment that it refers to. -/
  externs : List Kraken.Label
  /-- The labels the fragment may reach by a CET-tracked indirect branch: each must start with
  `endbr64` (`Program.checkLandingPads`). -/
  landingPads : List Kraken.Label := []
  /-- `pre lv A g s`: at the induced layout `lv`, with the external labels at `A`. -/
  pre : WellFormedLayout prog → (Kraken.Label → Int64) → G → MachineData → Prop
  /-- `post lv A g s st`: from `s`, the run ended in `st`. -/
  post : WellFormedLayout prog → (Kraken.Label → Int64) → G → MachineData → MachineState → Prop
  spec : ∀ (R : SymbolResolver) (W : _root_.Program) [WellFormedLayout W] (i : Nat)
    (lv : WellFormedLayout prog), @Sub prog lv.toLayout W _ i →
    ∀ (A : Kraken.Label → Int64) (g : G), Resolves W externs A →
    LRuns R W i (pre lv A g) (fun s st => post lv A g s st ∧ clobbers.Agree s st.data)

namespace Linked

variable {G G' : Type}

/-- Every run ends at the end of the fragment. -/
def FallsThrough (a : Linked G) : Prop :=
  ∀ lv A g s st, a.post lv A g s st → st.pc = addrIn a.prog lv a.prog.length

/-- The contract in a unit `pfx ++ (prog ++ rest)`, at the layout it induces. -/
theorem spec_mid (a : Linked G) (R : SymbolResolver) (pfx rest : _root_.Program)
    [WellFormedLayout (pfx ++ (a.prog ++ rest))] (A : Kraken.Label → Int64) (g : G)
    (hres : Resolves (pfx ++ (a.prog ++ rest)) a.externs A) (s : MachineData)
    (hs : a.pre (midLayout pfx a.prog rest) A g s) :
    Eventually (step1 ((pfx ++ (a.prog ++ rest)).toExecutable.withResolver R))
      (fun st => a.post (midLayout pfx a.prog rest) A g s st ∧ a.clobbers.Agree s st.data)
      ⟨s, (pfx ++ (a.prog ++ rest)).toExecutable.addrOf pfx.length⟩ :=
  a.spec R _ pfx.length _ (Sub.middle pfx a.prog rest) A g hres s hs

/-- The contract at the start of a unit `prog ++ rest` (`Link.Runs`'s setting). -/
theorem spec_start (a : Linked G) (R : SymbolResolver) (rest : _root_.Program)
    [l : WellFormedLayout (a.prog ++ rest)] (A : Kraken.Label → Int64) (g : G)
    (hres : Resolves (a.prog ++ rest) a.externs A) (s : MachineData)
    (hs : a.pre (layoutLeft l) A g s) :
    Eventually (step1 ((a.prog ++ rest).toExecutable.withResolver R))
      (fun st => a.post (layoutLeft l) A g s st ∧ a.clobbers.Agree s st.data)
      ⟨s, (a.prog ++ rest).toExecutable.startAddr⟩ := by
  have := a.spec R _ 0 _ (Sub.left a.prog rest) A g hres s hs
  rwa [Kraken.Executable.addrOf_zero] at this

/-- The contract under the unit's own (default) resolver: Kraken's plain `step1`. -/
theorem spec_default (a : Linked G) (W : _root_.Program) [WellFormedLayout W] (i : Nat)
    (lv : WellFormedLayout a.prog) (hsub : @Sub a.prog lv.toLayout W _ i)
    (A : Kraken.Label → Int64) (g : G) (hres : Resolves W a.externs A) (s : MachineData)
    (hs : a.pre lv A g s) :
    Eventually (step1 W.toExecutable)
      (fun st => a.post lv A g s st ∧ a.clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  have := a.spec W.toExecutable.resolver W i lv hsub A g hres s hs
  rwa [step1_withResolver_resolver] at this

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
  landingPads := a.landingPads
  pre lv A g := a.pre lv A (f g)
  post lv A g := a.post lv A (f g)
  spec R W _ i lv hsub A g := a.spec R W i lv hsub A (f g)

/-- Strengthen the precondition, weaken the postcondition, enlarge the clobbers. -/
def weaken (a : Linked G)
    (pre : WellFormedLayout a.prog → (Kraken.Label → Int64) → G → MachineData → Prop)
    (post : WellFormedLayout a.prog → (Kraken.Label → Int64) → G → MachineData → MachineState →
      Prop)
    (c : Clobbers) (hpre : ∀ lv A g s, pre lv A g s → a.pre lv A g s)
    (hpost : ∀ lv A g s st, pre lv A g s → a.post lv A g s st → post lv A g s st)
    (hc : a.clobbers.Sub c) : Linked G where
  prog := a.prog
  cfi := a.cfi
  clobbers := c
  data := a.data
  externs := a.externs
  landingPads := a.landingPads
  pre := pre
  post := post
  spec R W _ i lv hsub A g h s hs :=
    eventually_weaken _ _ _ _ (fun _ ⟨hp, ha⟩ => ⟨hpost lv A g s _ hs hp, ha.mono hc⟩)
      (a.spec R W i lv hsub A g h s (hpre lv A g s hs))

/-- `b`'s precondition (at the layout a layout `lv` of both induces on `b`) follows from `a`'s
postcondition (at the layout `lv` induces on `a`, `a` falling through). -/
def Chains (a b : Linked G) : Prop :=
  ∀ (lv : WellFormedLayout (a.prog ++ b.prog)) A g s s', a.pre (layoutLeft lv) A g s →
    a.post (layoutLeft lv) A g s ⟨s', addrIn a.prog (layoutLeft lv) a.prog.length⟩ →
    a.clobbers.Agree s s' → b.pre (layoutRight lv) A g s'

/-- **Sequential composition** of linked fragments, with precondition `P` (at the whole
fragment's layout): `P` must give `a`'s precondition, and, with `a`'s postcondition (`a` falling
through), `b`'s. `P` may say more than `a.pre`: in particular it may state `b`'s encodability
conditions, which are about the layout, not the state, so `a`'s postcondition cannot give them.
Each part's assertions are at the layout the whole one's induces on it. -/
def seqWith (a b : Linked G)
    (P : WellFormedLayout (a.prog ++ b.prog) → (Kraken.Label → Int64) → G → MachineData → Prop)
    (hP : ∀ lv A g s, P lv A g s → a.pre (layoutLeft lv) A g s) (hft : a.FallsThrough)
    (h : ∀ (lv : WellFormedLayout (a.prog ++ b.prog)) A g s s', P lv A g s →
      a.post (layoutLeft lv) A g s ⟨s', addrIn a.prog (layoutLeft lv) a.prog.length⟩ →
      a.clobbers.Agree s s' → b.pre (layoutRight lv) A g s') : Linked G where
  prog := a.prog ++ b.prog
  cfi := (a.toFragment ++ b.toFragment).cfi
  clobbers := a.clobbers ∪ b.clobbers
  data := a.data ++ b.data
  externs := a.externs ++ b.externs
  landingPads := a.landingPads ++ b.landingPads
  pre := P
  post lv A g s st := ∃ s', a.post (layoutLeft lv) A g s
      ⟨s', addrIn a.prog (layoutLeft lv) a.prog.length⟩ ∧
    a.clobbers.Agree s s' ∧ b.post (layoutRight lv) A g s' st
  spec R W _ i lv hsub A g hres s hs := by
    have hsa := ((Sub.left a.prog b.prog (l := lv)).trans hsub).congr (Nat.add_zero i)
    have hsb := (Sub.right a.prog b.prog (l := lv)).trans hsub
    have h₁ := a.spec R W i (layoutLeft lv) hsa A g hres.left s (hP lv A g s hs)
    refine eventually_trans _ _ _ _ h₁ ?_
    rintro ⟨s', pc⟩ ⟨hp, hag⟩
    have hpc := hft _ _ _ _ _ hp
    dsimp only at hpc hp hag
    subst hpc
    have h₂ := b.spec R W (i + a.prog.length) (layoutRight lv) hsb A g hres.right s'
      (h lv A g s s' hs hp hag)
    have he := @Sub.addr _ (layoutLeft lv).toLayout _ _ _ hsa a.prog.length (Nat.le_refl _)
    rw [← he] at h₂
    refine eventually_weaken _ _ _ _ ?_ h₂
    rintro st ⟨hq, hb⟩
    exact ⟨⟨s', hp, hag, hq⟩, hag.trans hb⟩

/-- **Sequential composition** of linked fragments, with `a`'s precondition; the first must fall
through. -/
def seq (a b : Linked G) (hft : a.FallsThrough) (h : a.Chains b) : Linked G :=
  a.seqWith b (fun lv => a.pre (layoutLeft lv)) (fun _ _ _ _ h => h) hft h

theorem seqWith_post {a b : Linked G} {P} {hP} {hft} {h} (lv : WellFormedLayout (a.prog ++ b.prog))
    (A : Kraken.Label → Int64) (g : G) (s : MachineData) (st : MachineState) :
    (a.seqWith b P hP hft h).post lv A g s st = ∃ s', a.post (layoutLeft lv) A g s
      ⟨s', addrIn a.prog (layoutLeft lv) a.prog.length⟩ ∧
    a.clobbers.Agree s s' ∧ b.post (layoutRight lv) A g s' st := rfl

/-- The address of directive `k` of the second part, at the layout the whole induces on it, is
that of directive `p₁.length + k` of the whole. -/
theorem addrIn_right (p₁ p₂ : _root_.Program) (lv : WellFormedLayout (p₁ ++ p₂)) (k : Nat)
    (hk : k ≤ p₂.length) : addrIn p₂ (layoutRight lv) k = addrIn (p₁ ++ p₂) lv (p₁.length + k) :=
  @Sub.addr _ (layoutRight lv).toLayout _ lv.toLayout _ (Sub.right p₁ p₂ (l := lv)) k hk

/-- The address of directive `k` of the first part, at the layout the whole induces on it, is
that of directive `k` of the whole. -/
theorem addrIn_left (p₁ p₂ : _root_.Program) (lv : WellFormedLayout (p₁ ++ p₂)) (k : Nat)
    (hk : k ≤ p₁.length) : addrIn p₁ (layoutLeft lv) k = addrIn (p₁ ++ p₂) lv k := by
  have := @Sub.addr _ (layoutLeft lv).toLayout _ lv.toLayout _ (Sub.left p₁ p₂ (l := lv)) k hk
  rwa [Nat.zero_add] at this

/-- The sequence falls through when the second part does. -/
theorem seqWith_fallsThrough (a b : Linked G) {P} {hP} (hft : a.FallsThrough) {h}
    (hb : b.FallsThrough) : (a.seqWith b P hP hft h).FallsThrough := by
  intro lv A g s st hp
  change WellFormedLayout (a.prog ++ b.prog) at lv
  obtain ⟨s', -, -, hq⟩ := hp
  rw [hb _ _ _ _ _ hq]
  show _ = addrIn (a.prog ++ b.prog) lv (a.prog ++ b.prog).length
  rw [List.length_append]
  exact addrIn_right a.prog b.prog lv b.prog.length (Nat.le_refl _)

theorem seq_fallsThrough (a b : Linked G) (hft : a.FallsThrough) (h : a.Chains b)
    (hb : b.FallsThrough) : (a.seq b hft h).FallsThrough :=
  seqWith_fallsThrough a b hft hb

end Linked

/-! ## Closed fragments as linked ones -/

/-- A run of a label-closed, resolver-free `p`, in a program `W` it is part of (`Sub`), linked
against any resolver. -/
theorem Eventually.of_sub {p W : _root_.Program} {_ : Layout p} {_ : Layout W} {i : Nat}
    (R : SymbolResolver) (hsub : Sub p W i) (hcl : p.usedLabels ⊆ Kraken.Program.labels p)
    (hrf : ResolverFree p) {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (step1 p.toExecutable) post init) :
    Eventually (step1 (W.toExecutable.withResolver R)) post init := by
  rw [← step1_withResolver_of_free R hrf] at h
  exact Eventually.mono_of_zeroSizePrefix R hsub.labels hcl hsub.dirs h

namespace Verified

variable {G : Type}

/-- A closed fragment whose directives do not depend on the resolver, as a linked one without
external labels: its precondition and postcondition are the fragment's own, at the layout the
unit induces on it, and it falls through. -/
def toLinked (v : Verified G) (hrf : ResolverFree v.prog) : Linked G where
  toFragment := v.toFragment
  externs := []
  pre lv _ g s := v.pre lv g s
  post lv _ g s st := st.pc = addrIn v.prog lv v.prog.length ∧ v.post lv g s st.data
  spec R W _ i lv hsub A g _ s hs := by
    have h₂ := v.spec lv g s hs
    have h0 := hsub.addr 0 (Nat.zero_le _)
    rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at h0
    change Eventually _ _
      (⟨s, (@Kraken.Program.toExecutable _ _ v.prog lv.toLayout).startAddr⟩ : MachineState)
      at h₂
    rw [h0] at h₂
    refine eventually_weaken _ _ _ _ ?_ (Eventually.of_sub R hsub v.closed hrf h₂)
    rintro st ⟨hpc, hq, hb⟩
    exact ⟨⟨hpc, hq⟩, hb⟩

theorem toLinked_fallsThrough (v : Verified G) (hrf : ResolverFree v.prog) :
    (v.toLinked hrf).FallsThrough :=
  fun _ _ _ _ _ h => h.1

end Verified

namespace Linked

variable {G : Type}

/-- **A linked fragment, then a closed one.** `a` must fall through; `P` (at the whole
fragment's layout) must give `a`'s precondition, and with `a`'s postcondition `b`'s
precondition, at the layout the whole induces on `b`. -/
def thenVerified (a : Linked G) (hft : a.FallsThrough) (b : Verified G)
    (hrf : ResolverFree b.prog)
    (P : WellFormedLayout (a.prog ++ b.prog) → (Kraken.Label → Int64) → G → MachineData → Prop)
    (hP : ∀ lv A g s, P lv A g s → a.pre (layoutLeft lv) A g s)
    (h : ∀ (lv : WellFormedLayout (a.prog ++ b.prog)) A g s s', P lv A g s →
      a.post (layoutLeft lv) A g s ⟨s', addrIn a.prog (layoutLeft lv) a.prog.length⟩ →
      a.clobbers.Agree s s' → b.pre (layoutRight lv) g s') : Linked G :=
  a.seqWith (b.toLinked hrf) P hP hft h

end Linked

/-- **A closed fragment, then a linked one.** `P` (at the whole fragment's layout) must give
`v`'s precondition at the layout the whole induces on `v`, and with `v`'s postcondition `a`'s
precondition at the layout it induces on `a` (which typically includes `a`'s encodability
conditions: `P` states them). -/
def Verified.thenLinked {G : Type} (v : Verified G) (hrf : ResolverFree v.prog) (a : Linked G)
    (P : WellFormedLayout (v.prog ++ a.prog) → (Kraken.Label → Int64) → G → MachineData → Prop)
    (hP : ∀ lv A g s, P lv A g s → v.pre (layoutLeft lv) g s)
    (h : ∀ (lv : WellFormedLayout (v.prog ++ a.prog)) (A : Kraken.Label → Int64) g s s',
      P lv A g s → v.post (layoutLeft lv) g s s' → v.clobbers.Agree s s' →
      a.pre (layoutRight lv) A g s') : Linked G :=
  (v.toLinked hrf).seqWith a P hP (v.toLinked_fallsThrough hrf)
    fun lv A g s s' hs hp ha => h lv A g s s' hs hp.2 ha

end LeanX86Asm
