/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.OmniSemantics
public import VerifiedAsm.Verified
public import VerifiedAsm.Guarded

/-!
# Linked fragments, over a machine with symbol resolvers

A `Verified` fragment is label-closed and unlinked: it uses only its own labels, because the
lemmas that run a part inside a larger program need that (`docs/KRAKEN.md`, feasibility gap 4),
and it runs with the executable's own symbol resolver, which resolves nothing. Some building
blocks cannot be closed: a jump-table dispatch reads a table in `.rodata` and jumps to case
labels in the function's body; a constant load reads a pool entry in `.rodata.cst8`. A
`Linked M G` fragment is such a block:

* the `Fragment` (directives, CFI, clobbers) that goes in the code section;
* `data`: out-of-line data blocks for other sections (`DataBlock`: a section, an alignment, a
  label and Kraken data directives), such as a jump table. Data shared between blocks (a
  deduplicated constant pool) is emitted once by its owner instead and is not listed here;
* `externs`: the labels it refers to that are defined elsewhere;
* `landingPads`: the labels it may reach by an indirect branch that the architecture's branch
  protection tracks, each of which must start with the landing-pad instruction
  (`Program.checkLandingPads`);
* the contract. The fragment runs inside a link unit `W`, at index `i`, where it sits at the
  layout `lv` the unit induces on it (`Sub prog W i`: its directives are `W`'s from `i`, at the
  same addresses), linked against any symbol resolver `R` (`LRuns M R W i`: the machine's step
  `stepWith R W.toExecutable`). The external labels' addresses are given by a function
  `A`, with the hypothesis that the unit resolves them so (`Resolves`). The precondition and
  postcondition see the induced layout `lv` and `A`; the memory image (a table's or a pool
  entry's bytes at their labels) is an explicit separation-logic conjunct of the precondition.
  As in `Verified`, everything outside memory that `clobbers` does not name is unchanged
  (`M.Agree`).
* the postcondition `post lv A g s st` relates the initial machine data `s` to the final
  machine *state* `st`, pc included: a fragment that falls through says that `st.pc` is the
  address of its end at `lv` (`FallsThrough`); a jump-table dispatch says that `st.pc` is the
  address of the indexed case label instead.

**Resolvers.** `ResolverMachine M` is what linked fragments need of the machine `M`: a type of
symbol resolvers, the step of an executable linked against one (`stepWith`, with `resolver`, the
resolver an unlinked executable runs with), the directives' semantics under a resolver
(`interp`), and Kraken's lemmas about them as laws (`stepWith_resolver`, `stepWith_at`,
`stepWith_mono`, from which `stepWith_append_left`/`stepWith_append_right` follow).
The contract holds linked against every resolver `R` that satisfies the fragment's
requirement `req` (`True` unless the fragment says otherwise), so a linked block runs in the same
execution as code proved under a resolver (a GOT load in a PIC body). A fragment whose values come
from the link model, such as a static thread-local access, requires the resolver to agree with
the model on its own references (`AgreesOn R R₀ (progRefs prog)`), through the machine's lookup
interface (`Key`, `lookup`, `refs`). Agreement asks every lookup to be **present** in `R₀`: two
resolvers that both lack a value do not agree on it, so equal resolvers alone do not give
`AgreesOn` (`AgreesOn.of_eq` also asks for presence). A closed `Verified`
fragment is proved under the default resolver only; it runs the same under every resolver when
its directives' semantics do not depend on the resolver (`ResolverFree`, stated through
`interp`), by the machine's **resolver-independence law** `stepWith_of_free`, which
`Verified.toLinked` uses. `stepWith_resolver` is not enough for that: it is about the resolver an
unlinked executable runs with only.

**Running in the middle of a unit.** The lifting lemmas need label-closed parts, so a
non-closed fragment at an arbitrary position is proved by stepping each instruction
(`stepWith_at` at index `i + k` of `W`), which works at any position; that is why the
contract quantifies over `W` and `i`. `spec_mid` is the contract in a unit
`pfx ++ (prog ++ rest)` and `spec_start` at the start of `prog ++ rest`.

**Composition.** `Verified.toLinked` views a closed, resolver-free fragment as a linked one,
with the same precondition and postcondition at the induced layout (lifted into the unit with
`Sub`) and no requirement on the resolver, and `Linked.seqWith` runs a falling-through linked fragment and then another one, each
at the layout the unit induces on it, from a precondition of the whole that gives the first
part's precondition and, with its postcondition, the second's (it may state the second part's
encodability, which no postcondition can give); `Linked.seq` takes the first part's
precondition. Sequencing conjoins the parts' requirements. Verified and linked fragments compose
in either order (`Linked.thenVerified`, `Verified.thenLinked`), with the linked part's
requirement; `Linked.strengthenReq` replaces a requirement by a stronger one.

The instances are `X86Asm.resolverMachine` and `AArch64Asm.resolverMachine`.
-/

open Kraken (Layout WellFormedLayout Labels)

@[expose] public section

namespace VerifiedAsm

/-- What linked fragments need of a machine: symbol resolvers, the directives' semantics
under one, and Kraken's resolver lemmas as laws (see the module docstring). -/
class ResolverMachine (M : Machine) where
  /-- The values a linker supplies for relocation modifiers (Kraken's `SymbolResolver`). -/
  Resolver : Type
  /-- What a resolver is asked for: on both instances Kraken's semantic `(SymModifier, Label)`,
  a relocation modifier and a symbol. A low-12 and a page relocation of the same symbol and
  modifier ask for the same key. -/
  Key : Type
  /-- The value a resolver gives for a key (Kraken's `SymbolResolver.symbol?`). -/
  lookup : Resolver → Key → Option Int64
  /-- The keys a directive refers to: every `ConstExpr.sym` in its operands. This is the
  fragment's own view of its references, for `AgreesOn`; nothing proves it complete for the
  semantics, and nothing needs to: a fragment whose proof needs a lookup the list misses cannot
  use its requirement for it. -/
  refs : Kraken.Directive M.A.Instr M.A.Const → List Key
  /-- The resolver an unlinked executable runs with: `M.step e` is the step of `e` linked
  against it (`stepWith_resolver`). `Program.toExecutable`'s resolves nothing. -/
  resolver : Kraken.Executable M.A.Instr M.A.Const → Resolver
  /-- One step of `e` linked against `R`: on x86-64 the step of Kraken's
  `Executable.withResolver e R`, on AArch64 Kraken's `step1 e` with `R` as its `SymbolResolver`
  instance. -/
  stepWith : Resolver → Kraken.Executable M.A.Instr M.A.Const → Kraken.MachineState M.Data →
    @Post (Kraken.MachineState M.Data) → Prop
  /-- A directive's semantics with labels `L` and resolver `R` (Kraken's `Directive.interp`):
  from the data, the directive's address range, and the continuations for falling through and
  for a jump. -/
  interp : Labels → Resolver → Kraken.Directive M.A.Instr M.A.Const → M.Data → Std.Rco Int64 →
    (M.Data → Kraken.Effects M.Data) → (Int64 → M.Data → Kraken.Effects M.Data) →
    Kraken.Effects M.Data
  /-- Linked against the resolver it runs with unlinked, an executable steps as unlinked. -/
  stepWith_resolver : ∀ e, stepWith (resolver e) e = M.step e
  /-- **Resolver independence.** A program whose directives' semantics do not depend on the
  resolver (`ResolverFree`) steps the same linked against every resolver. -/
  stepWith_of_free : ∀ (R : Resolver) (p : M.Prog) [Layout p],
    (∀ d ∈ p, ∀ (L : Labels) (R₁ R₂ : Resolver), interp L R₁ d = interp L R₂ d) →
    stepWith R p.toExecutable = M.step p.toExecutable
  /-- One step at index `k` of a program linked against `R`, by the directive's semantics
  (Kraken's `step_at`: on x86-64 `step_at_withResolver`). -/
  stepWith_at : ∀ (R : Resolver) {p : M.Prog} [WellFormedLayout p] {k : Nat}
    {d : Kraken.Directive M.A.Instr M.A.Const}, p[k]? = some d →
    ∀ {post : Kraken.MachineState M.Data → Prop} {s : M.Data},
      (interp p.toExecutable.labels R d s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All
          (Eventually (stepWith R p.toExecutable) post) →
      Eventually (stepWith R p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩
  /-- A run of a label-closed `p` linked against `R` is one of a program `q` that resolves
  `p`'s labels the same and has `p`'s directives, after zero-size ones, at `p`'s addresses
  (Kraken's `Eventually.mono_of_zeroSizePrefix`). -/
  stepWith_mono : ∀ (R : Resolver) {p q : M.Prog} [Layout p] [Layout q],
    p.toExecutable.labels ⊆ q.toExecutable.labels → M.Closed p →
    (∀ pc, Kraken.Program.ContainsAddr p pc →
      Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress pc)
        (p.toExecutable.directivesAtAddress pc)) →
    ∀ {post : Kraken.MachineState M.Data → Prop} {init : Kraken.MachineState M.Data},
      Eventually (stepWith R p.toExecutable) post init →
      Eventually (stepWith R q.toExecutable) post init

namespace ResolverMachine

variable {M : Machine} [ResolverMachine M]

/-- Kraken's `Eventually.append_left`, linked: a run of a label-closed `p₁` (at the induced
layout) linked against `R` is one of `p₁ ++ p₂`. -/
theorem stepWith_append_left (R : Resolver M) (p₁ p₂ : M.Prog)
    [layout : WellFormedLayout (p₁ ++ p₂)] (hbound : M.Closed p₁)
    (post : Kraken.MachineState M.Data → Prop) (init : Kraken.MachineState M.Data)
    (h : letI := layout.take p₁
      Eventually (stepWith R p₁.toExecutable) post init) :
    Eventually (stepWith R (p₁ ++ p₂).toExecutable) post init :=
  letI := layout.take p₁
  stepWith_mono R (Kraken.labels_append_left_subset p₁ p₂) hbound
    (fun pc hpc => ⟨[], by rw [Kraken.Program.directivesAtAddress_append_left p₁ p₂ pc hpc]; rfl,
      by simp⟩) h

/-- Kraken's `Eventually.append_right`, linked: a run of a label-closed `p₂` (at the
induced layout) linked against `R` is one of `p₁ ++ p₂`. -/
theorem stepWith_append_right (R : Resolver M) (p₁ p₂ : M.Prog)
    [layout : WellFormedLayout (p₁ ++ p₂)] (hbound : M.Closed p₂)
    (post : Kraken.MachineState M.Data → Prop) (init : Kraken.MachineState M.Data)
    (h : letI := layout.drop p₁
      Eventually (stepWith R p₂.toExecutable) post init) :
    Eventually (stepWith R (p₁ ++ p₂).toExecutable) post init :=
  letI := layout.drop p₁
  stepWith_mono R (Kraken.labels_append_right_subset p₁ p₂) hbound
    (Kraken.Program.directivesAtAddress_append_right p₁ p₂) h

end ResolverMachine

open ResolverMachine

/-! ## Label addresses and data blocks -/

/-- The address of directive `k` of `p` at the layout `lv`. -/
abbrev addrIn {Instr Const : Type} (p : Kraken.Program Instr Const) (lv : WellFormedLayout p)
    (k : Nat) : Int64 :=
  (@Kraken.Program.toExecutable _ _ p lv.toLayout).addrOf k

/-- An out-of-line data block: a label and Kraken data directives (words, byte arrays) in a
section, at an alignment of `2 ^ log2Align`. -/
structure DataBlock (A : Arch) where
  sec : SectionName
  log2Align : Nat := 0
  label : Kraken.Label
  body : Kraken.Program A.Instr A.Const

/-- The block as program items: the alignment, the label, the data. -/
def DataBlock.items {A : Arch} (b : DataBlock A) : List (Item A) :=
  [.align b.log2Align .explicit, .label b.label] ++ b.body.map Item.kraken

/-! ## Resolver-independent code -/

/-- The directives' semantics (the machine's `interp`) do not depend on the symbol resolver. -/
def ResolverFree (M : Machine) [ResolverMachine M] (p : M.Prog) : Prop :=
  ∀ d ∈ p, ∀ (L : Labels) (R₁ R₂ : Resolver M), interp L R₁ d = interp L R₂ d

variable {M : Machine} [ResolverMachine M]

theorem ResolverFree.append {p q : M.Prog} (hp : ResolverFree M p) (hq : ResolverFree M q) :
    ResolverFree M (p ++ q) := fun d hd => (List.mem_append.mp hd).elim (hp d) (hq d)

/-! ## Agreement of resolvers on a fragment's references -/

/-- The keys a program refers to (the machine's `refs`, directive by directive). -/
def progRefs (p : M.Prog) : List (Key M) := p.flatMap refs

theorem progRefs_append (p q : M.Prog) : progRefs (p ++ q) = progRefs p ++ progRefs q :=
  List.flatMap_append

/-- `R` agrees with `R₀` on the keys `ks`, and `R₀` has a value for each of them: two resolvers
that both lack a value do not count as agreeing. -/
def AgreesOn (R R₀ : Resolver M) (ks : List (Key M)) : Prop :=
  ∀ k ∈ ks, (lookup R₀ k).isSome ∧ lookup R k = lookup R₀ k

namespace AgreesOn

variable {R R₀ : Resolver M} {ks ks' : List (Key M)}

/-- **Discharging agreement at the model's own resolver**: a resolver agrees with `R₀` on `ks`
when it is `R₀` and every lookup of `ks` is present in it. -/
theorem of_eq (h : R = R₀) (hp : ∀ k ∈ ks, (lookup R₀ k).isSome) : AgreesOn R R₀ ks :=
  fun k hk => ⟨hp k hk, by rw [h]⟩

theorem mono (h : AgreesOn R R₀ ks) (hs : ∀ k ∈ ks', k ∈ ks) : AgreesOn R R₀ ks' :=
  fun k hk => h k (hs k hk)

theorem append (h : AgreesOn R R₀ ks) (h' : AgreesOn R R₀ ks') : AgreesOn R R₀ (ks ++ ks') :=
  fun k hk => (List.mem_append.mp hk).elim (h k) (h' k)

theorem left (h : AgreesOn R R₀ (ks ++ ks')) : AgreesOn R R₀ ks :=
  h.mono fun _ hk => List.mem_append_left _ hk

theorem right (h : AgreesOn R R₀ (ks ++ ks')) : AgreesOn R R₀ ks' :=
  h.mono fun _ hk => List.mem_append_right _ hk

/-- An agreeing resolver gives each key of `ks` the value `R₀` gives it, which is present. -/
theorem lookup_eq (h : AgreesOn R R₀ ks) {k : Key M} (hk : k ∈ ks) {v : Int64}
    (hv : lookup R₀ k = some v) : lookup R k = some v := by
  rw [(h k hk).2, hv]

/-- A resolver that agrees with `R₀` agrees with every resolver that agrees with `R₀` on the
same keys. -/
theorem trans_symm {R₁ : Resolver M} (h : AgreesOn R R₀ ks) (h₁ : AgreesOn R₁ R₀ ks) :
    AgreesOn R R₁ ks :=
  fun k hk => ⟨by rw [(h₁ k hk).2]; exact (h k hk).1, by rw [(h k hk).2, (h₁ k hk).2]⟩

end AgreesOn

/-! ## Runs inside a link unit -/

/-- The link unit `W` resolves each of `ls` to its address under `A`. -/
def Resolves {Instr Const : Type} (W : Kraken.Program Instr Const) [Layout W]
    (ls : List Kraken.Label) (A : Kraken.Label → Int64) : Prop :=
  ∀ l ∈ ls, W.toExecutable.labels.label? l = some (A l)

theorem Resolves.left {Instr Const : Type} {W : Kraken.Program Instr Const} [Layout W]
    {ls ms : List Kraken.Label} {A : Kraken.Label → Int64} (h : Resolves W (ls ++ ms) A) :
    Resolves W ls A :=
  fun l hl => h l (List.mem_append_left _ hl)

theorem Resolves.right {Instr Const : Type} {W : Kraken.Program Instr Const} [Layout W]
    {ls ms : List Kraken.Label} {A : Kraken.Label → Int64} (h : Resolves W (ls ++ ms) A) :
    Resolves W ms A :=
  fun l hl => h l (List.mem_append_right _ hl)

/-- The unit `W`, linked against `R`, runs from directive `i` and every state `s` satisfying
`P` to a state `st` with `Q s st`. -/
def LRuns (M : Machine) [ResolverMachine M] (R : Resolver M) (W : M.Prog) [WellFormedLayout W]
    (i : Nat) (P : M.Data → Prop) (Q : M.Data → Kraken.MachineState M.Data → Prop) : Prop :=
  ∀ s, P s → Eventually (stepWith R W.toExecutable) (Q s)
    ⟨s, W.toExecutable.addrOf i⟩

/-- The middle part `b` of `a ++ (b ++ rest)`, at the layout the unit induces on it. -/
theorem Sub.middle {Instr Const : Type} (a b rest : Kraken.Program Instr Const)
    [l : WellFormedLayout (a ++ (b ++ rest))] :
    @Sub _ _ b (layoutLeft (p₂ := rest) (layoutRight (p₁ := a) l)).toLayout (a ++ (b ++ rest))
      l.toLayout a.length :=
  (Sub.trans (Sub.left b rest (l := layoutRight (p₁ := a) l)) (Sub.right a (b ++ rest))).congr
    (Nat.add_zero _)

/-- The layout the unit `a ++ (b ++ rest)` induces on `b`. -/
abbrev midLayout {Instr Const : Type} (a b rest : Kraken.Program Instr Const)
    [l : WellFormedLayout (a ++ (b ++ rest))] : WellFormedLayout b :=
  layoutLeft (p₂ := rest) (layoutRight (p₁ := a) l)

/-- A fragment that refers to labels outside itself, with a proved contract at every position
of every link unit, linked against every resolver that satisfies its requirement `req` (see the
module documentation). -/
structure Linked (M : Machine) [ResolverMachine M] (G : Type) extends Fragment M.A M.Clob where
  /-- Out-of-line data blocks for other sections (emitted with the fragment). -/
  data : List (DataBlock M.A) := []
  /-- The labels defined outside the fragment that it refers to. -/
  externs : List Kraken.Label
  /-- The labels the fragment may reach by an indirect branch that branch protection tracks:
  each must start with the architecture's landing-pad instruction
  (`Program.checkLandingPads`). -/
  landingPads : List Kraken.Label := []
  /-- `pre lv A g s`: at the induced layout `lv`, with the external labels at `A`. -/
  pre : WellFormedLayout prog → (Kraken.Label → Int64) → G → M.Data → Prop
  /-- `post lv A g s st`: from `s`, the run ended in `st`. -/
  post : WellFormedLayout prog → (Kraken.Label → Int64) → G → M.Data →
    Kraken.MachineState M.Data → Prop
  /-- What the contract needs of the resolver: nothing by default; a fragment whose values come
  from the link model asks for agreement with it on its own references (`AgreesOn`). -/
  req : Resolver M → Prop := fun _ => True
  spec : ∀ (R : Resolver M), req R → ∀ (W : M.Prog) [WellFormedLayout W] (i : Nat)
    (lv : WellFormedLayout prog), @Sub _ _ prog lv.toLayout W _ i →
    ∀ (A : Kraken.Label → Int64) (g : G), Resolves W externs A →
    LRuns M R W i (pre lv A g) (fun s st => post lv A g s st ∧ M.Agree clobbers s st.data)

namespace Linked

variable {G G' : Type}

/-- Every run ends at the end of the fragment. -/
def FallsThrough (a : Linked M G) : Prop :=
  ∀ lv A g s st, a.post lv A g s st → st.pc = addrIn a.prog lv a.prog.length

/-- The contract in a unit `pfx ++ (prog ++ rest)`, at the layout it induces. -/
theorem spec_mid (a : Linked M G) (R : Resolver M) (hreq : a.req R) (pfx rest : M.Prog)
    [WellFormedLayout (pfx ++ (a.prog ++ rest))] (A : Kraken.Label → Int64) (g : G)
    (hres : Resolves (pfx ++ (a.prog ++ rest)) a.externs A) (s : M.Data)
    (hs : a.pre (midLayout pfx a.prog rest) A g s) :
    Eventually (stepWith R (pfx ++ (a.prog ++ rest)).toExecutable)
      (fun st => a.post (midLayout pfx a.prog rest) A g s st ∧ M.Agree a.clobbers s st.data)
      ⟨s, (pfx ++ (a.prog ++ rest)).toExecutable.addrOf pfx.length⟩ :=
  a.spec R hreq _ pfx.length _ (Sub.middle pfx a.prog rest) A g hres s hs

/-- The contract at the start of a unit `prog ++ rest`. -/
theorem spec_start (a : Linked M G) (R : Resolver M) (hreq : a.req R) (rest : M.Prog)
    [l : WellFormedLayout (a.prog ++ rest)] (A : Kraken.Label → Int64) (g : G)
    (hres : Resolves (a.prog ++ rest) a.externs A) (s : M.Data)
    (hs : a.pre (layoutLeft l) A g s) :
    Eventually (stepWith R (a.prog ++ rest).toExecutable)
      (fun st => a.post (layoutLeft l) A g s st ∧ M.Agree a.clobbers s st.data)
      ⟨s, (a.prog ++ rest).toExecutable.startAddr⟩ := by
  have := a.spec R hreq _ 0 _ (Sub.left a.prog rest) A g hres s hs
  rwa [Kraken.Executable.addrOf_zero] at this

/-- The contract under the unit's own (default) resolver: the machine's plain `step`, given
that resolver meets the fragment's requirement. -/
theorem spec_default (a : Linked M G) (W : M.Prog) [WellFormedLayout W]
    (hreq : a.req (resolver W.toExecutable)) (i : Nat)
    (lv : WellFormedLayout a.prog) (hsub : @Sub _ _ a.prog lv.toLayout W _ i)
    (A : Kraken.Label → Int64) (g : G) (hres : Resolves W a.externs A) (s : M.Data)
    (hs : a.pre lv A g s) :
    Eventually (M.step W.toExecutable)
      (fun st => a.post lv A g s st ∧ M.Agree a.clobbers s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  have := a.spec (resolver W.toExecutable) hreq W i lv hsub A g hres s hs
  rwa [stepWith_resolver] at this

/-- The code items (CFI interleaved), for the code section. -/
def items (a : Linked M G) : List (Item M.A) := a.toFragment.items

/-- The data blocks as sections. -/
def dataSections (a : Linked M G) : List (Section M.A) :=
  a.data.map fun b => ⟨b.sec, b.items⟩

/-- Change the ghost type along `f`. -/
def comap (a : Linked M G) (f : G' → G) : Linked M G' where
  toFragment := a.toFragment
  data := a.data
  externs := a.externs
  landingPads := a.landingPads
  pre lv A g := a.pre lv A (f g)
  post lv A g := a.post lv A (f g)
  req := a.req
  spec R hreq W _ i lv hsub A g := a.spec R hreq W i lv hsub A (f g)

/-- Strengthen the precondition, weaken the postcondition, enlarge the clobbers. -/
def weaken (a : Linked M G)
    (pre : WellFormedLayout a.prog → (Kraken.Label → Int64) → G → M.Data → Prop)
    (post : WellFormedLayout a.prog → (Kraken.Label → Int64) → G → M.Data →
      Kraken.MachineState M.Data → Prop)
    (c : M.Clob) (hpre : ∀ lv A g s, pre lv A g s → a.pre lv A g s)
    (hpost : ∀ lv A g s st, pre lv A g s → a.post lv A g s st → post lv A g s st)
    (hc : M.Sub a.clobbers c) : Linked M G where
  prog := a.prog
  cfi := a.cfi
  cfi_le := a.cfi_le
  tlsdescCalls := a.tlsdescCalls
  tlsdescCalls_lt := a.tlsdescCalls_lt
  clobbers := c
  data := a.data
  externs := a.externs
  landingPads := a.landingPads
  pre := pre
  post := post
  req := a.req
  spec R hreq W _ i lv hsub A g h s hs :=
    eventually_weaken _ _ _ _ (fun _ ⟨hp, ha⟩ => ⟨hpost lv A g s _ hs hp, M.agree_mono hc ha⟩)
      (a.spec R hreq W i lv hsub A g h s (hpre lv A g s hs))

/-- Replace the requirement on the resolver by a stronger one. -/
def strengthenReq (a : Linked M G) (req : Resolver M → Prop) (h : ∀ R, req R → a.req R) :
    Linked M G where
  toFragment := a.toFragment
  data := a.data
  externs := a.externs
  landingPads := a.landingPads
  pre := a.pre
  post := a.post
  req := req
  spec R hreq := a.spec R (h R hreq)

/-- `b`'s precondition (at the layout a layout `lv` of both induces on `b`) follows from `a`'s
postcondition (at the layout `lv` induces on `a`, `a` falling through). -/
def Chains (a b : Linked M G) : Prop :=
  ∀ (lv : WellFormedLayout (a.prog ++ b.prog)) A g s s', a.pre (layoutLeft lv) A g s →
    a.post (layoutLeft lv) A g s ⟨s', addrIn a.prog (layoutLeft lv) a.prog.length⟩ →
    M.Agree a.clobbers s s' → b.pre (layoutRight lv) A g s'

/-- **Sequential composition** of linked fragments, with precondition `P` (at the whole
fragment's layout): `P` must give `a`'s precondition, and, with `a`'s postcondition (`a` falling
through), `b`'s. `P` may say more than `a.pre`: in particular it may state `b`'s encodability
conditions, which are about the layout, not the state, so `a`'s postcondition cannot give them.
Each part's assertions are at the layout the whole one's induces on it. The requirement on the
resolver is both parts'. -/
def seqWith (a b : Linked M G)
    (P : WellFormedLayout (a.prog ++ b.prog) → (Kraken.Label → Int64) → G → M.Data → Prop)
    (hP : ∀ lv A g s, P lv A g s → a.pre (layoutLeft lv) A g s) (hft : a.FallsThrough)
    (h : ∀ (lv : WellFormedLayout (a.prog ++ b.prog)) A g s s', P lv A g s →
      a.post (layoutLeft lv) A g s ⟨s', addrIn a.prog (layoutLeft lv) a.prog.length⟩ →
      M.Agree a.clobbers s s' → b.pre (layoutRight lv) A g s') : Linked M G where
  prog := a.prog ++ b.prog
  cfi := (a.toFragment ++ b.toFragment).cfi
  cfi_le := (a.toFragment ++ b.toFragment).cfi_le
  tlsdescCalls := (a.toFragment ++ b.toFragment).tlsdescCalls
  tlsdescCalls_lt := (a.toFragment ++ b.toFragment).tlsdescCalls_lt
  clobbers := a.clobbers ∪ b.clobbers
  data := a.data ++ b.data
  externs := a.externs ++ b.externs
  landingPads := a.landingPads ++ b.landingPads
  pre := P
  post lv A g s st := ∃ s', a.post (layoutLeft lv) A g s
      ⟨s', addrIn a.prog (layoutLeft lv) a.prog.length⟩ ∧
    M.Agree a.clobbers s s' ∧ b.post (layoutRight lv) A g s' st
  req R := a.req R ∧ b.req R
  spec R hreq W _ i lv hsub A g hres s hs := by
    have hsa := ((Sub.left a.prog b.prog (l := lv)).trans hsub).congr (Nat.add_zero i)
    have hsb := (Sub.right a.prog b.prog (l := lv)).trans hsub
    have h₁ := a.spec R hreq.1 W i (layoutLeft lv) hsa A g hres.left s (hP lv A g s hs)
    refine eventually_trans _ _ _ _ h₁ ?_
    rintro ⟨s', pc⟩ ⟨hp, hag⟩
    have hpc := hft _ _ _ _ _ hp
    dsimp only at hpc hp hag
    subst hpc
    have h₂ := b.spec R hreq.2 W (i + a.prog.length) (layoutRight lv) hsb A g hres.right s'
      (h lv A g s s' hs hp hag)
    have he := @Sub.addr _ _ _ (layoutLeft lv).toLayout _ _ _ hsa a.prog.length (Nat.le_refl _)
    rw [← he] at h₂
    refine eventually_weaken _ _ _ _ ?_ h₂
    rintro st ⟨hq, hb⟩
    exact ⟨⟨s', hp, hag, hq⟩, M.agree_trans hag hb⟩

/-- **Sequential composition** of linked fragments, with `a`'s precondition; the first must fall
through. -/
def seq (a b : Linked M G) (hft : a.FallsThrough) (h : a.Chains b) : Linked M G :=
  a.seqWith b (fun lv => a.pre (layoutLeft lv)) (fun _ _ _ _ h => h) hft h

theorem seqWith_post {a b : Linked M G} {P} {hP} {hft} {h}
    (lv : WellFormedLayout (a.prog ++ b.prog)) (A : Kraken.Label → Int64) (g : G) (s : M.Data)
    (st : Kraken.MachineState M.Data) :
    (a.seqWith b P hP hft h).post lv A g s st = ∃ s', a.post (layoutLeft lv) A g s
      ⟨s', addrIn a.prog (layoutLeft lv) a.prog.length⟩ ∧
    M.Agree a.clobbers s s' ∧ b.post (layoutRight lv) A g s' st := rfl

/-- The address of directive `k` of the second part, at the layout the whole induces on it, is
that of directive `p₁.length + k` of the whole. -/
theorem addrIn_right {Instr Const : Type} (p₁ p₂ : Kraken.Program Instr Const)
    (lv : WellFormedLayout (p₁ ++ p₂)) (k : Nat) (hk : k ≤ p₂.length) :
    addrIn p₂ (layoutRight lv) k = addrIn (p₁ ++ p₂) lv (p₁.length + k) :=
  @Sub.addr _ _ _ (layoutRight lv).toLayout _ lv.toLayout _ (Sub.right p₁ p₂ (l := lv)) k hk

/-- The address of directive `k` of the first part, at the layout the whole induces on it, is
that of directive `k` of the whole. -/
theorem addrIn_left {Instr Const : Type} (p₁ p₂ : Kraken.Program Instr Const)
    (lv : WellFormedLayout (p₁ ++ p₂)) (k : Nat) (hk : k ≤ p₁.length) :
    addrIn p₁ (layoutLeft lv) k = addrIn (p₁ ++ p₂) lv k := by
  have := @Sub.addr _ _ _ (layoutLeft lv).toLayout _ lv.toLayout _ (Sub.left p₁ p₂ (l := lv)) k hk
  rwa [Nat.zero_add] at this

/-- The sequence falls through when the second part does. -/
theorem seqWith_fallsThrough (a b : Linked M G) {P} {hP} (hft : a.FallsThrough) {h}
    (hb : b.FallsThrough) : (a.seqWith b P hP hft h).FallsThrough := by
  intro lv A g s st hp
  change WellFormedLayout (a.prog ++ b.prog) at lv
  obtain ⟨s', -, -, hq⟩ := hp
  rw [hb _ _ _ _ _ hq]
  show _ = addrIn (a.prog ++ b.prog) lv (a.prog ++ b.prog).length
  rw [List.length_append]
  exact addrIn_right a.prog b.prog lv b.prog.length (Nat.le_refl _)

theorem seq_fallsThrough (a b : Linked M G) (hft : a.FallsThrough) (h : a.Chains b)
    (hb : b.FallsThrough) : (a.seq b hft h).FallsThrough :=
  seqWith_fallsThrough a b hft hb

end Linked

/-! ## Closed fragments as linked ones -/

/-- A run of a label-closed, resolver-free `p`, in a program `W` it is part of (`Sub`), linked
against any resolver. -/
theorem Eventually.of_sub {p W : M.Prog} {_ : Layout p} {_ : Layout W} {i : Nat}
    (R : Resolver M) (hsub : Sub p W i) (hcl : M.Closed p) (hrf : ResolverFree M p)
    {post : Kraken.MachineState M.Data → Prop} {init : Kraken.MachineState M.Data}
    (h : Eventually (M.step p.toExecutable) post init) :
    Eventually (stepWith R W.toExecutable) post init := by
  rw [← stepWith_of_free R p hrf] at h
  exact stepWith_mono R hsub.labels hcl hsub.dirs h

namespace Verified

variable {G : Type}

/-- A closed fragment whose directives do not depend on the resolver, as a linked one without
external labels and no requirement on the resolver: its precondition and postcondition are the
fragment's own, at the layout the unit induces on it, and it falls through. -/
def toLinked (v : Verified M G) (hrf : ResolverFree M v.prog) : Linked M G where
  toFragment := v.toFragment
  externs := []
  pre lv _ g s := v.pre lv g s
  post lv _ g s st := st.pc = addrIn v.prog lv v.prog.length ∧ v.post lv g s st.data
  spec R _ W _ i lv hsub A g _ s hs := by
    have h₂ := v.spec lv g s hs
    have h0 := hsub.addr 0 (Nat.zero_le _)
    rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at h0
    change Eventually _ _
      (⟨s, (@Kraken.Program.toExecutable _ _ v.prog lv.toLayout).startAddr⟩ :
        Kraken.MachineState M.Data) at h₂
    rw [h0] at h₂
    refine eventually_weaken _ _ _ _ ?_ (Eventually.of_sub R hsub v.closed hrf h₂)
    rintro st ⟨hpc, hq, hb⟩
    exact ⟨⟨hpc, hq⟩, hb⟩

theorem toLinked_fallsThrough (v : Verified M G) (hrf : ResolverFree M v.prog) :
    (v.toLinked hrf).FallsThrough :=
  fun _ _ _ _ _ h => h.1

end Verified

namespace Linked

variable {G : Type}

/-- **A linked fragment, then a closed one.** `a` must fall through; `P` (at the whole
fragment's layout) must give `a`'s precondition, and with `a`'s postcondition `b`'s
precondition, at the layout the whole induces on `b`. The requirement on the resolver is
`a`'s. -/
def thenVerified (a : Linked M G) (hft : a.FallsThrough) (b : Verified M G)
    (hrf : ResolverFree M b.prog)
    (P : WellFormedLayout (a.prog ++ b.prog) → (Kraken.Label → Int64) → G → M.Data → Prop)
    (hP : ∀ lv A g s, P lv A g s → a.pre (layoutLeft lv) A g s)
    (h : ∀ (lv : WellFormedLayout (a.prog ++ b.prog)) A g s s', P lv A g s →
      a.post (layoutLeft lv) A g s ⟨s', addrIn a.prog (layoutLeft lv) a.prog.length⟩ →
      M.Agree a.clobbers s s' → b.pre (layoutRight lv) g s') : Linked M G :=
  (a.seqWith (b.toLinked hrf) P hP hft h).strengthenReq a.req fun _ h => ⟨h, trivial⟩

end Linked

/-- **A closed fragment, then a linked one.** `P` (at the whole fragment's layout) must give
`v`'s precondition at the layout the whole induces on `v`, and with `v`'s postcondition `a`'s
precondition at the layout it induces on `a` (which typically includes `a`'s encodability
conditions: `P` states them). The requirement on the resolver is `a`'s. -/
def Verified.thenLinked {G : Type} (v : Verified M G) (hrf : ResolverFree M v.prog)
    (a : Linked M G)
    (P : WellFormedLayout (v.prog ++ a.prog) → (Kraken.Label → Int64) → G → M.Data → Prop)
    (hP : ∀ lv A g s, P lv A g s → v.pre (layoutLeft lv) g s)
    (h : ∀ (lv : WellFormedLayout (v.prog ++ a.prog)) (A : Kraken.Label → Int64) g s s',
      P lv A g s → v.post (layoutLeft lv) g s s' → M.Agree v.clobbers s s' →
      a.pre (layoutRight lv) A g s') : Linked M G :=
  ((v.toLinked hrf).seqWith a P hP (v.toLinked_fallsThrough hrf)
    fun lv A g s s' hs hp ha => h lv A g s s' hs hp.2 ha).strengthenReq a.req
      fun _ h => ⟨trivial, h⟩

end VerifiedAsm
