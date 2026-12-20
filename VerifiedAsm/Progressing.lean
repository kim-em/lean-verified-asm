/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Budget

/-!
# `Progressing` fragments: contracts on raw runs

A block whose emitted code retries a store-exclusive is a `Progressing` fragment (PLAN.md,
*Verified building blocks*). Its contract is not a Hoare triple but a guarantee about the raw
runs of its effect tree (`VerifiedAsm.Effect`), for every resolver satisfying its requirement
`req` and every layout:

* **`safe`**, with no premise: from every state satisfying `pre`, no prefix of the run up to its
  first `stop` rejects, every state of it satisfies `inv`, and the first stop satisfies `post`
  and the clobber guarantee;
* **`live`**, under the rely: every run whose first-stop segment passes finitely many failed
  store-exclusives (`Run.FinFail`) reaches a stop.

**Confinement**, that the run stays in the fragment's code before its first stop, is part of
every value's guarantee: it is the theorem `Progressing.confined`, a consequence of `live` in
the fragment's own executable, where every address outside the code stutters (L2).

`ProgressingAt M R W i pre inv stop post` is the same guarantee for a whole unit `W`, linked
against `R`, from directive `i`, indexed as `LRuns` is: what composition with `Linked` values,
or inside a function body, is stated over. A `Progressing` value's `spec` is `ProgressingAt` of
its own program, from directive 0.

* **Constructors.** `Progressing.ofBudget`, from a guarded budgeted `Always` for every resolver
  satisfying `req`, layout, ghost, entry state and initial budget (`VerifiedAsm.Budget`);
  `Verified.toProgressing`, a closed, resolver-free `Verified` fragment with `inv := True` (its
  confinement and first stop come from L2, so it needs no other evidence);
  `ProgressingAt.ofAlways` and `ProgressingAt.ofBudget` for code in a unit.
* **The lift** `Progressing.at`: an isolated value is a `ProgressingAt` of a unit it is placed
  in, under `req R`, from the value's label closure (L1 then gives `Embeds`).
* **Sequencing** at first-stop boundaries: `Progressing.seq` (with evidence that each part
  `Embeds` in the combined program, which `Embeds.left`/`Embeds.right` give for closed parts,
  chaining, `a.stop` at `a`'s end, and the phase premise, which `phase_default` discharges for
  the default stop), `seqEmpty` (a left part of total size 0), and `ProgressingAt.seq` in a unit.
  The general rules, with the continuation chosen from the actual exit state, are
  `Guarantee.seq` and `Guarantee.always_then` (`VerifiedAsm.Effect`).
* **Linked fragments** (`Linked.toProgressing`): a linked fragment's raw guarantees in a unit,
  with `Linked.spec`'s premises, from first-stop evidence (`Linked.FirstStop`: the contract with
  no step from a stop), which `Linked.firstStop_of_closed` gives for a label-closed, falling-through
  fragment with no external labels, such as every static thread-local block.
-/

open Kraken (Layout WellFormedLayout)

@[expose] public section

namespace VerifiedAsm

open ResolverMachine

variable {M : Machine} [ResolverMachine M] [EffectMachine M] {G : Type}

/-! ## Layout facts -/

/-- **The end of a program is not one of its addresses**: at a well-formed layout, its size is
below `2 ^ 64`. -/
theorem end_not_containsAddr {Instr Const : Type} (p : Kraken.Program Instr Const)
    [l : WellFormedLayout p] : ¬ Kraken.Program.ContainsAddr p (p.toExecutable.addrOf p.length) := by
  rintro ⟨off, hoff, h⟩
  have hs : p.toExecutable.sizeBefore p.length = Kraken.Program.size p := by
    rw [← Kraken.Program.map_size_toExecutable_eq p]
    simp only [Kraken.Executable.sizeBefore]
    rw [List.take_of_length_le (by simp [Kraken.Program.toExecutable, Kraken.Layout.apply])]
  have hno := l.no_overflow
  have hstart : p.toExecutable.startAddr = l.start := rfl
  simp only [Kraken.Executable.addrOf, hs, hstart] at h
  have : (Int64.ofNat (Kraken.Program.size p)) = Int64.ofNat off := by
    have := congrArg (· - l.start) h
    simpa using this
  have h1 := congrArg Int64.toBitVec this
  simp only [Int64.toBitVec_ofNat'] at h1
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h2
  rw [Nat.mod_eq_of_lt hno, Nat.mod_eq_of_lt (by omega)] at h2
  omega

/-- The end of the program, as a stop: the default `Progressing.stop`. -/
abbrev atEnd (p : M.Prog) (l : WellFormedLayout p) (st : Kraken.MachineState M.Data) : Prop :=
  st.pc = addrIn p l p.length

/-- A program's own executable stutters at its end. -/
theorem eff_atEnd (R : Resolver M) (p : M.Prog) [l : WellFormedLayout p]
    {st : Kraken.MachineState M.Data} (h : atEnd p l st) :
    eff (withResolver p.toExecutable R) st = .done st :=
  eff_outside R (h ▸ end_not_containsAddr p)

/-- The end of the left part of `a ++ b` is the start of the right part. -/
theorem addrIn_left_end {Instr Const : Type} (a b : Kraken.Program Instr Const)
    (l : WellFormedLayout (a ++ b)) :
    addrIn a (layoutLeft l) a.length = addrIn b (layoutRight l) 0 := by
  have h1 := @Sub.addr _ _ _ (layoutLeft l).toLayout _ _ _ (Sub.left a b (l := l)) a.length
    (Nat.le_refl _)
  have h2 := @Sub.addr _ _ _ (layoutRight l).toLayout _ _ _ (Sub.right a b (l := l)) 0
    (Nat.zero_le _)
  rw [Nat.zero_add] at h1
  rw [Nat.add_zero] at h2
  exact h1.trans h2.symm

/-- The end of the right part of `a ++ b` is the end of `a ++ b`. -/
theorem addrIn_right_end {Instr Const : Type} (a b : Kraken.Program Instr Const)
    (l : WellFormedLayout (a ++ b)) :
    addrIn b (layoutRight l) b.length = addrIn (a ++ b) l (a ++ b).length := by
  have h := @Sub.addr _ _ _ (layoutRight l).toLayout _ _ _ (Sub.right a b (l := l)) b.length
    (Nat.le_refl _)
  rw [List.length_append]
  exact h

/-- **The end cut** of a total derivation over a program's own executable: no step is taken
from its end, where it stutters (L2), so the derivation is one guarded by the end. -/
theorem Always.guardEnd (R : Resolver M) (p : M.Prog) [l : WellFormedLayout p]
    {I Q : Kraken.MachineState M.Data → Prop} {x : Kraken.MachineState M.Data}
    (h : Always I (M.step (withResolver p.toExecutable R)) (fun st => atEnd p l st ∧ Q st) x) :
    Always I (fun st P => ¬ atEnd p l st ∧ M.step (withResolver p.toExecutable R) st P)
      (fun st => atEnd p l st ∧ Q st) x :=
  Eventually.mono_trans (fun _ _ ⟨hn, hi, hs⟩ => ⟨hi, hn, hs⟩)
    (Eventually.guard (stop := atEnd p l) (fun st P hst ⟨_, hs⟩ => by
      have := (EffectMachine.step_eq _ st P).mp hs
      rwa [eff_atEnd R p hst] at this) h)

/-- The left part of `a ++ b` embeds in it, when it is label-closed. -/
theorem Embeds.left {a b : M.Prog} [l : WellFormedLayout (a ++ b)] (h : M.Closed a) :
    @Embeds M _ _ a (layoutLeft l).toLayout (a ++ b) l.toLayout :=
  Embeds.of_sub (Sub.left a b) h

/-- The right part of `a ++ b` embeds in it, when it is label-closed. -/
theorem Embeds.right {a b : M.Prog} [l : WellFormedLayout (a ++ b)] (h : M.Closed b) :
    @Embeds M _ _ b (layoutRight l).toLayout (a ++ b) l.toLayout :=
  Embeds.of_sub (Sub.right a b) h

/-! ## Guarantees in a unit -/

variable (M) in
/-- **The raw guarantees of a unit** `W`, linked against `R`, from directive `i`, from every
state satisfying `pre`. `post` should include the clobber agreement; ghosts are quantified
outside. -/
def ProgressingAt (R : Resolver M) (W : M.Prog) [WellFormedLayout W] (i : Nat)
    (pre : M.Data → Prop) (inv : M.Data → Kraken.MachineState M.Data → Prop)
    (stop : Kraken.MachineState M.Data → Prop)
    (post : M.Data → Kraken.MachineState M.Data → Prop) : Prop :=
  ∀ s₀, pre s₀ → Guarantee M (withResolver W.toExecutable R) stop (inv s₀) (post s₀)
    ⟨s₀, W.toExecutable.addrOf i⟩

namespace ProgressingAt

variable {R : Resolver M} {W : M.Prog} [WellFormedLayout W] {i : Nat} {P : M.Data → Prop}
  {I : M.Data → Kraken.MachineState M.Data → Prop} {S : Kraken.MachineState M.Data → Prop}
  {Q : M.Data → Kraken.MachineState M.Data → Prop}

/-- From a guarded total derivation of the unit. -/
theorem ofAlways
    (h : ∀ s₀, P s₀ → Always (I s₀)
      (fun st Q' => ¬ S st ∧ M.step (withResolver W.toExecutable R) st Q')
      (fun st => S st ∧ Q s₀ st) ⟨s₀, W.toExecutable.addrOf i⟩) :
    ProgressingAt M R W i P I S Q :=
  fun s₀ hs => Guarantee.ofAlways (fun _ _ h => h) (h s₀ hs)

/-- From a guarded budgeted derivation of the unit, for every initial budget. -/
theorem ofBudget
    (h : ∀ s₀ n, P s₀ → Always (fun y : Kraken.MachineState M.Data × Nat => I s₀ y.1)
      (fun y Q' => ¬ S y.1 ∧ budget M (withResolver W.toExecutable R) y Q')
      (fun y => S y.1 ∧ Q s₀ y.1) (⟨s₀, W.toExecutable.addrOf i⟩, n)) :
    ProgressingAt M R W i P I S Q :=
  fun s₀ hs => Guarantee.ofBudget fun n => h s₀ n hs

/-- Strengthen the precondition, weaken the invariant and the postcondition. -/
theorem weaken {P' : M.Data → Prop} {I' Q' : M.Data → Kraken.MachineState M.Data → Prop}
    (h : ProgressingAt M R W i P I S Q) (hP : ∀ s, P' s → P s)
    (hI : ∀ s st, P' s → I s st → I' s st) (hQ : ∀ s st, P' s → I s st → Q s st → Q' s st) :
    ProgressingAt M R W i P' I' S Q' := fun s hs =>
  (h s (hP s hs)).weaken (hI s · hs) (hQ s · hs)

/-- **Sequencing in a unit**, at the first stop of the first part, which is at directive `j`:
`Guarantee.seq` with the second part's guarantee from `j`. -/
theorem seq {j : Nat} {S₂ : Kraken.MachineState M.Data → Prop}
    {P₂ : M.Data → M.Data → Prop} {I₂ Q₂ : M.Data → M.Data → Kraken.MachineState M.Data → Prop}
    (h₁ : ProgressingAt M R W i P I S Q)
    (h₂ : ∀ s₀, P s₀ → ProgressingAt M R W j (P₂ s₀) (I₂ s₀) S₂ (Q₂ s₀))
    (hend : ∀ st, S st → st.pc = W.toExecutable.addrOf j)
    (hchain : ∀ s₀ m, P s₀ → Q s₀ m → P₂ s₀ m.data)
    (hphase : ∀ s₀ st, P s₀ → I s₀ st → ¬ S st → ¬ S₂ st) :
    ProgressingAt M R W i P (fun s₀ st => I s₀ st ∨ ∃ m, S m ∧ Q s₀ m ∧ I₂ s₀ m.data st) S₂
      (fun s₀ st => ∃ m, S m ∧ Q s₀ m ∧ Q₂ s₀ m.data st) := fun s₀ hs =>
  Guarantee.seq (h₁ s₀ hs) (fun m hm _ hq => by
      have := h₂ s₀ hs m.data (hchain s₀ m hs hq)
      rwa [← hend m hm] at this)
    (fun st hi hn => hphase s₀ st hs hi hn)

end ProgressingAt

/-! ## `Progressing` fragments -/

/-- A fragment whose contract is a guarantee about raw runs (see the module docstring). -/
structure Progressing (M : Machine) [ResolverMachine M] [EffectMachine M] (G : Type)
    extends Fragment M.A M.Clob where
  pre : WellFormedLayout prog → G → M.Data → Prop
  inv : WellFormedLayout prog → G → M.Data → Kraken.MachineState M.Data → Prop
  post : WellFormedLayout prog → G → M.Data → Kraken.MachineState M.Data → Prop
  /-- The first stop: by default, the fragment's end. -/
  stop : WellFormedLayout prog → G → Kraken.MachineState M.Data → Prop :=
    fun l _ => atEnd prog l
  /-- What the guarantees need of the resolver: nothing by default. -/
  req : Resolver M → Prop := fun _ => True
  /-- `safe` and `live`, under every resolver satisfying `req`, at every layout: the fragment's
  own program as the unit, from its first directive. -/
  spec : ∀ R, req R → ∀ (l : WellFormedLayout prog) (g : G),
    @ProgressingAt M _ _ R prog l 0 (pre l g) (inv l g) (stop l g)
      (fun s st => post l g s st ∧ M.Agree clobbers s st.data)

namespace Progressing

/-- The fragment's own executable, at layout `l`, linked against `R`. -/
abbrev exe (a : Progressing M G) (l : WellFormedLayout a.prog) (R : Resolver M) :
    Kraken.Executable M.A.Instr M.A.Const :=
  withResolver (@Kraken.Program.toExecutable _ _ a.prog l.toLayout) R

/-- **Safety**, with no premise. -/
theorem safe (a : Progressing M G) {R : Resolver M} (hreq : a.req R) (l : WellFormedLayout a.prog)
    (g : G) {s₀ : M.Data} (hs : a.pre l g s₀) :
    Safe M (a.exe l R) (a.stop l g) (a.inv l g s₀)
      (fun st => a.post l g s₀ st ∧ M.Agree a.clobbers s₀ st.data) ⟨s₀, addrIn a.prog l 0⟩ :=
  (a.spec R hreq l g s₀ hs).safe

/-- **Liveness**, under the rely `FinFail`. -/
theorem live (a : Progressing M G) {R : Resolver M} (hreq : a.req R) (l : WellFormedLayout a.prog)
    (g : G) {s₀ : M.Data} (hs : a.pre l g s₀) :
    Live M (a.exe l R) (a.stop l g) ⟨s₀, addrIn a.prog l 0⟩ :=
  (a.spec R hreq l g s₀ hs).live

/-- **Confinement**: before its first stop, the run stays in the fragment's code. -/
theorem confined (a : Progressing M G) {R : Resolver M} (hreq : a.req R)
    (l : WellFormedLayout a.prog) (g : G) {s₀ : M.Data} (hs : a.pre l g s₀) :
    Confined M (a.exe l R) (a.stop l g) (@Kraken.Program.ContainsAddr _ _ a.prog l.toLayout)
      ⟨s₀, addrIn a.prog l 0⟩ :=
  letI := l.toLayout
  (a.spec R hreq l g s₀ hs).confined

/-- **The budgeted constructor**: from a guarded budgeted `Always` over the fragment's own
executable linked against `R`, for every `R` satisfying `req`, every layout, ghost, entry state
`s₀` and initial budget, with final predicate `stop ∧ post s₀ ∧ Agree clobbers s₀`. -/
def ofBudget (f : Fragment M.A M.Clob)
    (pre : WellFormedLayout f.prog → G → M.Data → Prop)
    (inv : WellFormedLayout f.prog → G → M.Data → Kraken.MachineState M.Data → Prop)
    (post : WellFormedLayout f.prog → G → M.Data → Kraken.MachineState M.Data → Prop)
    (stop : WellFormedLayout f.prog → G → Kraken.MachineState M.Data → Prop :=
      fun l _ => atEnd f.prog l)
    (req : Resolver M → Prop := fun _ => True)
    (h : ∀ R, req R → ∀ (l : WellFormedLayout f.prog) (g : G) (s₀ : M.Data) (n : Nat),
      pre l g s₀ →
      Always (fun y : Kraken.MachineState M.Data × Nat => inv l g s₀ y.1)
        (fun y P => ¬ stop l g y.1 ∧
          budget M (withResolver (@Kraken.Program.toExecutable _ _ f.prog l.toLayout) R) y P)
        (fun y => stop l g y.1 ∧ post l g s₀ y.1 ∧ M.Agree f.clobbers s₀ y.1.data)
        (⟨s₀, addrIn f.prog l 0⟩, n)) :
    Progressing M G where
  toFragment := f
  pre := pre
  inv := inv
  post := post
  stop := stop
  req := req
  spec R hreq l g := ProgressingAt.ofBudget fun s₀ n hs => h R hreq l g s₀ n hs

/-- **The lift into a unit**: an isolated value, label-closed, placed in `W` at index `i`, under
a resolver satisfying its requirement. -/
theorem «at» (a : Progressing M G) (hcl : M.Closed a.prog) {R : Resolver M} (hreq : a.req R)
    {W : M.Prog} [WellFormedLayout W] {i : Nat} {lv : WellFormedLayout a.prog}
    (hsub : @Sub _ _ a.prog lv.toLayout W _ i) (g : G) :
    ProgressingAt M R W i (a.pre lv g) (a.inv lv g) (a.stop lv g)
      (fun s st => a.post lv g s st ∧ M.Agree a.clobbers s st.data) := fun s₀ hs => by
  have h0 := hsub.addr 0 (Nat.zero_le _)
  rw [Nat.add_zero] at h0
  rw [← h0]
  exact @Guarantee.lift M _ _ a.prog W lv.toLayout _ (Embeds.of_sub hsub hcl) R _ _ _ _
    (a.spec R hreq lv g s₀ hs)

/-- **The lift, with confinement**: as `at`, with the invariant also saying that, before the
first stop, the run is at one of the value's own addresses. -/
theorem atConfined (a : Progressing M G) (hcl : M.Closed a.prog) {R : Resolver M}
    (hreq : a.req R) {W : M.Prog} [WellFormedLayout W] {i : Nat} {lv : WellFormedLayout a.prog}
    (hsub : @Sub _ _ a.prog lv.toLayout W _ i) (g : G) :
    ProgressingAt M R W i (a.pre lv g)
      (fun s st => a.inv lv g s st ∧
        (¬ a.stop lv g st → @Kraken.Program.ContainsAddr _ _ a.prog lv.toLayout st.pc))
      (a.stop lv g) (fun s st => a.post lv g s st ∧ M.Agree a.clobbers s st.data) :=
  fun s₀ hs => by
  letI := lv.toLayout
  have h := a.spec R hreq lv g s₀ hs
  have h0 := hsub.addr 0 (Nat.zero_le _)
  rw [Nat.add_zero] at h0
  rw [← h0]
  exact Guarantee.lift (Embeds.of_sub hsub hcl) R (h.withConfined h.confined)

/-- The sequence's invariant, by phase. -/
abbrev seqInv (a b : Progressing M G) (l : WellFormedLayout (a.prog ++ b.prog)) (g : G)
    (s₀ : M.Data) (st : Kraken.MachineState M.Data) : Prop :=
  a.inv (layoutLeft l) g s₀ st ∨
    ∃ m, a.post (layoutLeft l) g s₀ m ∧ M.Agree a.clobbers s₀ m.data ∧
      b.inv (layoutRight l) g m.data st

/-- **Sequencing at the first stop.** Premises: each part embeds in the combined program
(`Embeds.left`/`Embeds.right` for closed parts), `a` stops only at its end, `a`'s postcondition
gives `b`'s precondition, and, before `a`'s first stop, `b`'s stop does not hold (`phase_default`
for `b`'s default stop). The composite conjoins the requirements. -/
def seq (a b : Progressing M G)
    (hea : ∀ l : WellFormedLayout (a.prog ++ b.prog),
      @Embeds M _ _ a.prog (layoutLeft l).toLayout (a.prog ++ b.prog) l.toLayout)
    (heb : ∀ l : WellFormedLayout (a.prog ++ b.prog),
      @Embeds M _ _ b.prog (layoutRight l).toLayout (a.prog ++ b.prog) l.toLayout)
    (hend : ∀ l g st, a.stop l g st → st.pc = addrIn a.prog l a.prog.length)
    (hchain : ∀ (l : WellFormedLayout (a.prog ++ b.prog)) g s₀ m,
      a.pre (layoutLeft l) g s₀ → a.post (layoutLeft l) g s₀ m →
      M.Agree a.clobbers s₀ m.data → b.pre (layoutRight l) g m.data)
    (hphase : ∀ (l : WellFormedLayout (a.prog ++ b.prog)) g s₀ st,
      a.pre (layoutLeft l) g s₀ → a.inv (layoutLeft l) g s₀ st →
      @Kraken.Program.ContainsAddr _ _ a.prog (layoutLeft l).toLayout st.pc →
        ¬ b.stop (layoutRight l) g st) :
    Progressing M G where
  prog := a.prog ++ b.prog
  cfi := (a.toFragment ++ b.toFragment).cfi
  clobbers := a.clobbers ∪ b.clobbers
  pre l g := a.pre (layoutLeft l) g
  inv l g := seqInv a b l g
  post l g s₀ st := ∃ m, a.post (layoutLeft l) g s₀ m ∧ M.Agree a.clobbers s₀ m.data ∧
    b.post (layoutRight l) g m.data st
  stop l g := b.stop (layoutRight l) g
  req R := a.req R ∧ b.req R
  spec R hreq l g s₀ hs := by
    have hsl := Sub.left a.prog b.prog (l := l)
    -- `a`, in the combined program, with its confinement in the invariant.
    have ha' : Guarantee M (withResolver (a.prog ++ b.prog).toExecutable R) (a.stop (layoutLeft l) g)
        (fun st => a.inv (layoutLeft l) g s₀ st ∧ (¬ a.stop (layoutLeft l) g st →
          @Kraken.Program.ContainsAddr _ _ a.prog (layoutLeft l).toLayout st.pc))
        (fun st => a.post (layoutLeft l) g s₀ st ∧ M.Agree a.clobbers s₀ st.data)
        ⟨s₀, (a.prog ++ b.prog).toExecutable.addrOf 0⟩ := by
      letI := (layoutLeft l).toLayout
      have ha := a.spec R hreq.1 (layoutLeft l) g s₀ hs
      have h0 := hsl.addr 0 (Nat.zero_le _)
      rw [Nat.zero_add] at h0
      rw [← h0]
      exact Guarantee.lift (hea l) R (ha.withConfined ha.confined)
    have hseq := Guarantee.seq ha' (S₂ := b.stop (layoutRight l) g)
      (J := fun m st => b.inv (layoutRight l) g m.data st)
      (Q₂ := fun m st => b.post (layoutRight l) g m.data st ∧ M.Agree b.clobbers m.data st.data)
      (fun m hm _ ⟨hq, hag⟩ => by
        letI := (layoutRight l).toLayout
        have hb := b.spec R hreq.2 (layoutRight l) g m.data (hchain l g s₀ m hs hq hag)
        have hpc : m.pc = b.prog.toExecutable.addrOf 0 := by
          rw [hend _ g m hm, addrIn_left_end]
        have : m = ⟨m.data, b.prog.toExecutable.addrOf 0⟩ := by rw [← hpc]
        rw [this]
        exact Guarantee.lift (heb l) R hb)
      (fun st ⟨hi, hc⟩ hn => hphase l g s₀ st hs hi (hc hn))
    refine hseq.weaken (fun st h => h.elim (fun h => .inl h.1)
      fun ⟨m, _, ⟨hq, hag⟩, hj⟩ => .inr ⟨m, hq, hag, hj⟩)
      (fun st _ ⟨m, _, ⟨hq, hag⟩, hb, hag'⟩ => ⟨⟨m, hq, hag, hb⟩, M.agree_trans hag hag'⟩)

/-- **The phase premise for `b`'s default stop**: `b`'s end, the combined end, is not one of
`a`'s addresses. -/
theorem phase_default (a b : Progressing M G)
    (hb : ∀ l g st, b.stop l g st ↔ st.pc = addrIn b.prog l b.prog.length)
    (l : WellFormedLayout (a.prog ++ b.prog)) (g : G) (st : Kraken.MachineState M.Data)
    (hc : @Kraken.Program.ContainsAddr _ _ a.prog (layoutLeft l).toLayout st.pc) :
    ¬ b.stop (layoutRight l) g st := by
  rw [hb]
  intro hpc
  rw [addrIn_right_end] at hpc
  have := @Sub.contains _ _ _ (layoutLeft l).toLayout _ _ _ (Sub.left a.prog b.prog (l := l)) _ hc
  rw [hpc] at this
  exact end_not_containsAddr (a.prog ++ b.prog) this

/-- **The zero-size case**: a left part with no code (labels and empty data only, such as the
relaxed fence) has no address, so the phase premise holds vacuously. The program keeps `a`'s
directives (its labels) and `a.req`. -/
def seqEmpty (a b : Progressing M G)
    (hsize : ∀ l : WellFormedLayout a.prog, @Kraken.Program.size _ _ a.prog l.toLayout = 0)
    (hea : ∀ l : WellFormedLayout (a.prog ++ b.prog),
      @Embeds M _ _ a.prog (layoutLeft l).toLayout (a.prog ++ b.prog) l.toLayout)
    (heb : ∀ l : WellFormedLayout (a.prog ++ b.prog),
      @Embeds M _ _ b.prog (layoutRight l).toLayout (a.prog ++ b.prog) l.toLayout)
    (hend : ∀ l g st, a.stop l g st → st.pc = addrIn a.prog l a.prog.length)
    (hchain : ∀ (l : WellFormedLayout (a.prog ++ b.prog)) g s₀ m,
      a.pre (layoutLeft l) g s₀ → a.post (layoutLeft l) g s₀ m →
      M.Agree a.clobbers s₀ m.data → b.pre (layoutRight l) g m.data) :
    Progressing M G :=
  a.seq b hea heb hend hchain fun l _ _ _ _ _ ⟨_, hoff, _⟩ => by
    rw [hsize (layoutLeft l)] at hoff
    exact absurd hoff (Nat.not_lt_zero _)

/-- Strengthen the precondition, weaken the invariant and the postcondition, enlarge the
clobbers. -/
def weaken (a : Progressing M G) (pre : WellFormedLayout a.prog → G → M.Data → Prop)
    (inv : WellFormedLayout a.prog → G → M.Data → Kraken.MachineState M.Data → Prop)
    (post : WellFormedLayout a.prog → G → M.Data → Kraken.MachineState M.Data → Prop)
    (c : M.Clob) (hpre : ∀ l g s, pre l g s → a.pre l g s)
    (hinv : ∀ l g s st, pre l g s → a.inv l g s st → inv l g s st)
    (hpost : ∀ l g s st, pre l g s → a.post l g s st → post l g s st)
    (hc : M.Sub a.clobbers c) : Progressing M G where
  prog := a.prog
  cfi := a.cfi
  clobbers := c
  pre := pre
  inv := inv
  post := post
  stop := a.stop
  req := a.req
  spec R hreq l g s hs := (a.spec R hreq l g s (hpre l g s hs)).weaken (hinv l g s · hs)
    fun st _ ⟨hp, hag⟩ => ⟨hpost l g s st hs hp, M.agree_mono hc hag⟩

/-- Change the ghost type along `f`. -/
def comap {G' : Type} (a : Progressing M G) (f : G' → G) : Progressing M G' where
  toFragment := a.toFragment
  pre l g := a.pre l (f g)
  inv l g := a.inv l (f g)
  post l g := a.post l (f g)
  stop l g := a.stop l (f g)
  req := a.req
  spec R hreq l g := a.spec R hreq l (f g)

end Progressing

/-! ## Total fragments -/

/-- **A closed, resolver-free `Verified` fragment** as a `Progressing` one: `inv := True`, the
default stop, `req := True`. Its first stop and confinement come from L2: its own executable
stutters at its end, so its total derivation can be cut there. -/
def Verified.toProgressing (v : Verified M G) (hrf : ResolverFree M v.prog) : Progressing M G where
  toFragment := v.toFragment
  pre := v.pre
  inv _ _ _ _ := True
  post l g s st := st.pc = addrIn v.prog l v.prog.length ∧ v.post l g s st.data
  spec R _ l g := by
    letI := l
    refine ProgressingAt.ofAlways fun s₀ hs => ?_
    have hstep : M.step (withResolver v.prog.toExecutable R) = M.step v.prog.toExecutable := by
      funext st P
      apply propext
      rw [EffectMachine.step_eq, EffectMachine.step_eq,
        EffectMachine.eff_withResolver_of_free R v.prog hrf]
    have h := v.spec l g s₀ hs
    rw [← hstep] at h
    have hg := Eventually.guard (stop := atEnd v.prog l) (fun st P hst hs => by
        have := (EffectMachine.step_eq _ st P).mp hs
        rwa [eff_atEnd R v.prog hst] at this) h
    have h0 : (⟨s₀, l.start⟩ : Kraken.MachineState M.Data) =
        ⟨s₀, v.prog.toExecutable.addrOf 0⟩ := by
      rw [Kraken.Executable.addrOf_zero]; rfl
    rw [h0] at hg
    exact Eventually.mono_trans (fun _ _ h => ⟨trivial, h⟩)
      (eventually_weaken _ _ _ _ (fun st ⟨hpc, hq, hag⟩ => ⟨trivial, hpc, ⟨hpc, hq⟩, hag⟩) hg)

/-! ## Linked fragments -/

namespace Linked

/-- **First-stop evidence**: the linked contract, with no step taken from a `stop` state. -/
def FirstStop (a : Linked M G)
    (stop : WellFormedLayout a.prog → (Kraken.Label → Int64) → G →
      Kraken.MachineState M.Data → Prop) : Prop :=
  ∀ R, a.req R → ∀ (W : M.Prog) [WellFormedLayout W] (i : Nat) (lv : WellFormedLayout a.prog),
    @Sub _ _ a.prog lv.toLayout W _ i → ∀ A g, Resolves W a.externs A → ∀ s, a.pre lv A g s →
      Eventually (fun st P => ¬ stop lv A g st ∧ M.step (withResolver W.toExecutable R) st P)
        (fun st => a.post lv A g s st ∧ M.Agree a.clobbers s st.data) ⟨s, W.toExecutable.addrOf i⟩

/-- A guarded run of `p`'s own executable is one of a unit it embeds in: steps at `p`'s
addresses have the same effects, and steps elsewhere stutter and are erased. -/
theorem guarded_lift {p W : M.Prog} [Layout p] [Layout W] (hemb : Embeds M p W)
    (R : Resolver M) {stop Q : Kraken.MachineState M.Data → Prop}
    {x : Kraken.MachineState M.Data}
    (h : Eventually (fun st P => ¬ stop st ∧ M.step (withResolver p.toExecutable R) st P) Q x) :
    Eventually (fun st P => ¬ stop st ∧ M.step (withResolver W.toExecutable R) st P) Q x := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hs _ ih =>
    by_cases hpc : Kraken.Program.ContainsAddr p s.pc
    · refine .step s mid ⟨hs.1, ?_⟩ ih
      rw [EffectMachine.step_eq, hemb R s hpc, ← EffectMachine.step_eq]
      exact hs.2
    · have := (EffectMachine.step_eq _ s mid).mp hs.2
      rw [eff_outside R hpc] at this
      exact ih s this

/-- **The generic discharge of first-stop evidence**: a label-closed, falling-through linked
fragment with no external labels (every static thread-local block). Its contract is used at its
own program as the unit, where its end stutters; that guarded derivation lifts into every unit. -/
theorem firstStop_of_closed (a : Linked M G) (hcl : M.Closed a.prog) (hext : a.externs = [])
    (_hft : a.FallsThrough) :
    a.FirstStop (fun lv _ _ st => st.pc = addrIn a.prog lv a.prog.length) := by
  intro R hreq W _ i lv hsub A g _ s hs
  letI := lv
  have hres : Resolves a.prog a.externs A := by rw [hext]; intro _ h; cases h
  have h := a.spec R hreq a.prog 0 lv (Sub.refl a.prog) A g hres s hs
  have hg := Eventually.guard (stop := atEnd a.prog lv) (fun st P hst hs => by
      have := (EffectMachine.step_eq _ st P).mp hs
      rwa [eff_atEnd R a.prog hst] at this) h
  have h0 := hsub.addr 0 (Nat.zero_le _)
  rw [Nat.add_zero] at h0
  rw [← h0]
  exact guarded_lift (Embeds.of_sub hsub hcl) R hg

/-- **A linked fragment's raw guarantees in a unit**, with `Linked.spec`'s premises and `req`
kept, `inv := True`, from first-stop evidence for a stop its postcondition implies. -/
theorem toProgressing (a : Linked M G)
    (stop : WellFormedLayout a.prog → (Kraken.Label → Int64) → G →
      Kraken.MachineState M.Data → Prop)
    (hstop : ∀ lv A g s st, a.post lv A g s st → stop lv A g st) (hfirst : a.FirstStop stop)
    (R : Resolver M) (hreq : a.req R) (W : M.Prog) [WellFormedLayout W] (i : Nat)
    (lv : WellFormedLayout a.prog) (hsub : @Sub _ _ a.prog lv.toLayout W _ i)
    (A : Kraken.Label → Int64) (g : G) (hres : Resolves W a.externs A) :
    ProgressingAt M R W i (a.pre lv A g) (fun _ _ => True) (stop lv A g)
      (fun s st => a.post lv A g s st ∧ M.Agree a.clobbers s st.data) :=
  ProgressingAt.ofAlways fun s hs => Eventually.mono_trans (fun _ _ h => ⟨trivial, h⟩)
    (eventually_weaken _ _ _ _ (fun st hq => ⟨trivial, hstop lv A g s st hq.1, hq⟩)
      (hfirst R hreq W i lv hsub A g hres s hs))

end Linked

end VerifiedAsm
