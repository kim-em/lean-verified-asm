/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Enter

/-!
# The function's contract

Milestone 19, step 19.16: `function_correct : ∀ c parts, FunctionContract c parts`, the
contract of a whole function as `Frame.function` emits it (`AArch64Asm.Frame.Spec`), for every
checked configuration, every body and every unit the function is linked in. `FunctionContract`'s
statement is proved as it stands.

The run, from the entry state `t` at the function's first instruction:
* **the linked code** (`fnProg_linked`): the frame code (the prologue, every epilogue, the `ret`s)
  holds no `bl`, so linking leaves it unchanged (`LinkedAs.eq_of_safeIn`), and `fl` is the prologue,
  a linked body `bfl` (`LinkedAs (bodyProg c parts) bfl`) and the final epilogue. Each early
  epilogue of the body is in `bfl` at its own index (`exit_split`, from `exitsFrom_mem`).
* **the prologue**, `enter_correct` (`EnterContract`), on the prologue as the part of the unit it
  is (`sub_of_eq`, a `VerifiedAsm.Sub` at the layout the unit induces on it);
* **the body**, the body premise: its `Always` run under `gstepUntil` is an aligned run
  (`Always.toAligned`), which stops at an epilogue's entry with `sp` at `B`, in `FrameInv`;
* **the epilogue** at that entry, final or early, `leave_correct` (`LeaveContract`) on the
  epilogue at that index, then its `ret` (`ret_step`), to `pc = x30 = ra`. `AfterLeave` is
  `AAPCS64.Ret` with `x30 = ra`; `Q` survives because the epilogue changes only `leaveClobbers`,
  disjoint from `d`, and no memory.

**Resolver independence.** The unit runs linked against `Rs`, the frame contracts against the
frame code's own resolver. The frame code has no relocation modifier (`enter_resolverFree`,
`leave_resolverFree`), so a step at one of its addresses is the same under every resolver, and a
run of a part is one of the linked unit (`alignedRun_of_sub`).

**What the proof uses, and what the user supplies.** Three kinds of hypothesis:
* **Used:** the link (`LinkedAs`), the room on the stack, `AAPCS64.Call`, the body premise's
  run and its postcondition at the epilogue's entry (`atExit`, `FrameInv … R'`, `Q`), and `Q`'s
  preservation premise with `d`'s disjointness from `leaveClobbers`, which carry `Q` through
  the epilogue.
* **Separate premises, unused here:** `Frame.function` accepting `parts`, and `ValidEntry`
  excluding the function's own code past its entry. The user supplies them directly; proving
  the body premise does not establish them.
* **Obligations inside the body premise, discarded here:** `BodyInv` at every state of the run
  (`I`). The body premise's prover must establish it, but `Always.toAligned` drops it, and this
  proof reads none of it.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

/-! ## Linked frame code -/

/-- A split of `p ++ q` as linked is a split of the linked code. -/
theorem LinkedAs.split : ∀ {p q r : Code}, LinkedAs (p ++ q) r →
    ∃ r₁ r₂, r = r₁ ++ r₂ ∧ LinkedAs p r₁ ∧ LinkedAs q r₂
  | [], _, r, h => ⟨[], r, rfl, trivial, h⟩
  | _ :: _, _, [], h => h.elim
  | _ :: _, _, d' :: _, ⟨hd, h⟩ => by
    obtain ⟨r₁, r₂, he, h₁, h₂⟩ := LinkedAs.split h
    exact ⟨d' :: r₁, r₂, by rw [he]; rfl, ⟨hd, h₁⟩, h₂⟩

/-- **Code without calls is unchanged by linking**: only a `bl sym` may be linked to another
directive, and frame-safe code holds none (the prologue's, branching to its probe loop's label
`lbl`, too). -/
theorem LinkedAs.eq_of_safeIn {lbl : Kraken.Label} :
    ∀ {p q : Code}, LinkedAs p q → p.all (frameSafeIn lbl) = true → q = p
  | [], [], _, _ => rfl
  | d :: _, d' :: _, ⟨hd, h⟩, hs => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    rw [LinkedAs.eq_of_safeIn h hs.2]
    rcases hd with hd | ⟨sym, off, hbl, -⟩
    · rw [hd]
    · simp only [Link.Seq.bl, List.cons.injEq, and_true] at hbl
      subst hbl
      simp [frameSafeIn, isCall] at hs

theorem LinkedAs.eq_of_safe {p q : Code} (h : LinkedAs p q) (hs : p.all frameSafe = true) :
    q = p :=
  LinkedAs.eq_of_safeIn (lbl := defaultProbeLabel) h (all_safeIn_of_safe hs)

/-- The linked code of a function is the prologue, a linked body and the final epilogue. -/
theorem fnProg_linked {c : CheckedFrameConfig} {name : String} {parts : List FnPart}
    {fl : Code} (h : LinkedAs (fnProg c name parts) fl) :
    ∃ bfl, fl = (enter c (probeLabel name)).prog ++ (bfl ++ (epilogue c).prog) ∧
      LinkedAs (bodyProg c parts) bfl := by
  obtain ⟨r₁, r₂, rfl, h₁, h₂⟩ := LinkedAs.split h
  obtain ⟨b, e, rfl, hb, he⟩ := LinkedAs.split h₂
  rw [LinkedAs.eq_of_safeIn h₁ ((geometry c.cfg).enterProg_safeIn (probeLabel name)),
    LinkedAs.eq_of_safe he ((geometry c.cfg).epilogueFrag_safe (geometry_epilogue_noLoop c) true)]
  exact ⟨b, rfl, hb⟩

/-- **Where the epilogues are**: an index of `exitsFrom c k parts` is the end of the body, or the
start of an early epilogue in it. -/
theorem exitsFrom_mem (c : CheckedFrameConfig) (parts : List FnPart) : ∀ {k j : Nat},
    j ∈ exitsFrom c k parts →
    j = k + (bodyProg c parts).length ∨
      ∃ pre post, bodyProg c parts = pre ++ ((epilogue c false).prog ++ post) ∧ j = k + pre.length := by
  induction parts with
  | nil =>
    intro k j h
    simp only [exitsFrom, List.mem_singleton] at h
    exact .inl (by simp [bodyProg, h])
  | cons p ps ih =>
    intro k j h
    have step : ∀ (f : Code), bodyProg c (p :: ps) = f ++ bodyProg c ps →
        j ∈ exitsFrom c (k + f.length) ps →
        j = k + (bodyProg c (p :: ps)).length ∨
          ∃ pre post, bodyProg c (p :: ps) = pre ++ ((epilogue c false).prog ++ post) ∧
            j = k + pre.length := fun f hf h => by
      rw [hf]
      rcases ih h with h | ⟨pre, post, he, hj⟩
      · exact .inl (by simp [h, Nat.add_assoc])
      · exact .inr ⟨f ++ pre, post, by simp [he], by simp [hj, Nat.add_assoc]⟩
    cases p with
    | code f | dispatch f _ | dynAlloc _ _ _ _ f | alloca _ _ _ _ f | mark _ f | release _ _ f =>
      exact step f.prog rfl h
    | earlyReturn =>
      simp only [exitsFrom, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr ⟨[], bodyProg c ps, rfl, by simp⟩
      · exact step _ rfl h

/-- **An epilogue in the linked function**: at each exit `j`, the linked function `fl`, in its
unit, holds the epilogue (`leave` and `ret`) from index `before.length + |enter| + j`. -/
theorem exit_split {c : CheckedFrameConfig} {parts : List FnPart} {before after bfl : Code}
    {lbl : Kraken.Label} (hb : LinkedAs (bodyProg c parts) bfl) {j : Nat}
    (hj : j ∈ exits c parts) :
    ∃ A C, before ++ (((enter c lbl).prog ++ (bfl ++ (epilogue c).prog)) ++ after) =
        A ++ ((leave c).prog ++ ([retInstr] ++ C)) ∧
      A.length = before.length + (enter c).prog.length + j := by
  have hlen : (enter c lbl).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length lbl defaultProbeLabel
  rcases exitsFrom_mem c parts hj with h | ⟨pre, post, he, hj⟩
  · refine ⟨before ++ ((enter c lbl).prog ++ bfl), after, ?_, ?_⟩
    · simp [epilogue_prog]
    · simp [h, ← LinkedAs.length_eq hb, Nat.add_assoc, hlen]
  · rw [he] at hb
    obtain ⟨b₁, b₂, rfl, h₁, h₂⟩ := LinkedAs.split hb
    obtain ⟨b₃, b₄, rfl, h₃, -⟩ := LinkedAs.split h₂
    rw [LinkedAs.eq_of_safe h₃
      ((geometry c.cfg).epilogueFrag_safe (geometry_epilogue_noLoop c) false)]
    refine ⟨before ++ ((enter c lbl).prog ++ b₁), b₄ ++ ((epilogue c).prog ++ after), ?_, ?_⟩
    · simp [epilogue_prog]
    · simp [hj, ← LinkedAs.length_eq h₁, Nat.add_assoc, hlen]

/-! ## Runs of a part of the unit, linked -/

/-- A part of a list, at the layout the whole one induces on it. -/
theorem sub_of_eq {W A p C : Code} [l : WellFormedLayout W] (h : W = A ++ (p ++ C)) :
    ∃ lp : WellFormedLayout p, @Sub _ _ p lp.toLayout W l.toLayout A.length := by
  subst h
  exact ⟨_, Sub.middle A p C⟩

section Lift

variable {p W : Code} {lp : Layout p} {lW : Layout W} {i : Nat}

/-- **A step of a resolver-free part, linked**: an aligned step at an address of a label-closed,
resolver-free part `p` of `W` is an aligned step of `W` linked against any resolver. -/
theorem alignedStep_of_sub (hsub : Sub p W i) (hcl : alignedMachine.Closed p)
    (hfree : resolverFreeB p = true) (R : SymbolResolver) {st : MachineState}
    {P : MachineState → Prop} (hpc : Kraken.Program.ContainsAddr p st.pc)
    (h : alignedStep p.toExecutable st P) :
    alignedStep (Executable.withResolver W.toExecutable R) st P := by
  refine ⟨h.1, ?_⟩
  have hW : step1 W.toExecutable st P :=
    GuardedMachine.step_mono (M := machine) hsub.labels hcl st P (hsub.dirs st.pc hpc) h.2
  unfold step1 Executable.step at hW ⊢
  dsimp only at hW ⊢
  rw [Executable.labels_withResolver, Executable.directivesAtAddress_withResolver,
    Executable.resolver_withResolver]
  rw [@Directives.interp_directivesAtAddress_of_zeroSizePrefix _ (Executable.resolver W.toExecutable)
    W _ _ _ (hsub.dirs st.pc hpc)] at hW
  rw [@Directives.interp_directivesAtAddress_of_zeroSizePrefix _ R W _ _ _ (hsub.dirs st.pc hpc)]
  rw [Directives.interp_resolver R (Executable.resolver W.toExecutable) _ ?_]
  · exact hW
  · intro c hc
    obtain ⟨k, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
    exact resolverFree_of_resolverFreeB hfree _ (List.getElem_mem _)

/-- **A run of a resolver-free part, linked**: an aligned run of a label-closed, resolver-free
part `p` of `W` is an aligned run of `W` linked against any resolver. -/
theorem alignedRun_of_sub (hsub : Sub p W i) (hcl : alignedMachine.Closed p)
    (hfree : resolverFreeB p = true) (R : SymbolResolver) {post : MachineState → Prop}
    {init : MachineState} (h : Eventually (alignedStep p.toExecutable) post init) :
    Eventually (alignedStep (Executable.withResolver W.toExecutable R)) post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid hstep _ ih =>
    by_cases hpc : Kraken.Program.ContainsAddr p s.pc
    · exact .step s mid (alignedStep_of_sub hsub hcl hfree R hpc hstep) ih
    · exact ih s (GuardedMachine.step_inert (M := machine) s mid
        (zeroSizePrefix_nil_of_not_containsAddr hpc) hstep.2)

end Lift

/-- **A fragment's contract, at its place in the unit, linked**: a `FragmentSpec` of a
label-closed, resolver-free part `p` of `W` at index `i` is a run of `W` linked against any
resolver, from `p`'s first address to its end. -/
theorem run_of_fragmentSpec {p W : Code} {lp : WellFormedLayout p} {lW : Layout W} {i : Nat}
    (hsub : Sub p W i) (hcl : alignedMachine.Closed p) (hfree : resolverFreeB p = true)
    (R : SymbolResolver) {pre : MachineData → Prop} {post : MachineData → MachineData → Prop}
    (h : Kraken.FragmentSpec alignedStep p pre post) {s : MachineData} (hs : pre s) :
    Eventually (alignedStep (Executable.withResolver W.toExecutable R))
      (fun st => st.pc = W.toExecutable.addrOf (i + p.length) ∧ post s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  have h0 := hsub.addr 0 (Nat.zero_le _)
  rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at h0
  rw [← hsub.addr _ (Nat.le_refl _)]
  have := alignedRun_of_sub hsub hcl hfree R (h s hs)
  rw [show lp.start = W.toExecutable.addrOf i from h0] at this
  exact this

/-! ## `ret` -/

/-- `ret` branches to `x30`. -/
theorem interp_ret {L : Kraken.Labels} {R : SymbolResolver} {s : MachineData} {q : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    {P : MachineState → Prop} :
    (@Directive.interp L R (.instr ⟨.W64, .RET (xz .X30)⟩) s q next jmp).All P =
      (jmp (Int64.ofBitVec (s.regs.getRegOrZr (xz .X30))) s).All P := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All, ofInt_signed]

/-- **The `ret` at index `k`** of a unit linked against any resolver: an aligned step to
`x30`, changing nothing else. -/
theorem ret_step (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    (hk : W[k]? = some retInstr) {s : MachineData} (ha : SpAligned s) {post : MachineState → Prop}
    (h : post ⟨s, Int64.ofBitVec (s.regs.getRegOrZr (xz .X30))⟩) :
    Eventually (alignedStep (Executable.withResolver W.toExecutable R)) post
      ⟨s, W.toExecutable.addrOf k⟩ :=
  .step _ (· = ⟨s, Int64.ofBitVec (s.regs.getRegOrZr (xz .X30))⟩)
    ⟨ha, by rw [Step.step1_at R hk]; exact (interp_ret (P := (· = _))).symm ▸ rfl⟩
    (fun _ h' => h' ▸ .done _ h)

/-! ## The body -/

/-- An `Always` run under `gstepUntil` over the aligned machine is an aligned run. -/
theorem Always.toAligned {I : MachineState → Prop} {A : MachineData → Prop} {X : Executable}
    {stop post : MachineState → Prop} {init : MachineState}
    (h : Always I (gstepUntil alignedMachine A X stop) post init) :
    Eventually (alignedStep X) post init :=
  eventually_weaken _ _ _ _ (fun _ h => h.2)
    (Eventually.mono_trans (fun _ _ h => h.2.2.2) h)

/-! ## `FunctionContract` -/

/-- **The function meets its contract** (`FunctionContract`, stated in `AArch64Asm.Frame.Spec`),
for every checked configuration and every body. -/
theorem function_correct (c : CheckedFrameConfig) (parts : List FnPart) :
    FunctionContract c parts := by
  intro before fl after _ Rs e R R' ra Q d t name ValidEntry W X base B atExit inBody own targets I
    _hsp _hok hlink _hvalid hd hQ hroom hbody hcall
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  -- The prologue, at `before.length`.
  obtain ⟨le, hle⟩ := sub_of_eq (W := W) (A := before) (p := (enter c (probeLabel name)).prog)
    (C := bfl ++ (epilogue c).prog ++ after) (by simp [W])
  have hpro := run_of_fragmentSpec hle (enter_closed c _) (enter_resolverFree c _) Rs
    (enter_correct c (probeLabel name) e R ra t hroom hcall) (rfl : t = t)
  rw [show (enter c (probeLabel name)).prog.length = (enter c).prog.length from
    (geometry c.cfg).enterProg_length _ _] at hpro
  refine eventually_trans _ _ _ _ hpro ?_
  rintro ⟨s, pc⟩ ⟨hpc, hinv, hargs, -, -⟩
  dsimp only at hpc hinv hargs
  subst hpc
  -- The body, to an epilogue's entry.
  refine eventually_trans _ _ _ _ (Always.toAligned (hbody s hinv hargs)) ?_
  rintro ⟨s', pc⟩ ⟨⟨⟨j, hj, hpc⟩, hsp⟩, hinv', hq, -⟩
  dsimp only at hpc hsp hinv' hq
  subst hpc
  -- The epilogue there, final or early.
  obtain ⟨A, C, hW, hA⟩ := exit_split (before := before) (after := after) hb hj
  obtain ⟨ll, hll⟩ := sub_of_eq (W := W) (A := A) (p := (leave c).prog) (C := [retInstr] ++ C) hW
  have hepi := run_of_fragmentSpec hll (leave_closed c) (leave_resolverFree c) Rs
    (leave_correct c e R' ra t) hinv'
  rw [hA] at hepi
  refine eventually_trans _ _ _ _ hepi ?_
  rintro ⟨u, pc⟩ ⟨hpc, ⟨hsp', hsaved, h30, hm⟩, hal, hag, hdm⟩
  dsimp only at hpc hsp' hsaved h30 hm hal hag hdm
  subst hpc
  -- Its `ret`, to `x30 = ra`.
  have hk : W[before.length + (enter c).prog.length + j + (leave c).prog.length]? =
      some retInstr := by
    show (before ++ (((enter c (probeLabel name)).prog ++ (bfl ++ (epilogue c).prog)) ++
      after))[_]? = _
    rw [hW, ← hA, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    simp
  refine ret_step Rs hk hal ⟨?_, hal, ⟨hsp', hsaved, hm⟩,
    hQ _ _ (Clobbers.agreeOn_of_agree hd hag) hdm hq⟩
  show Int64.ofBitVec (u.regs.getRegOrZr (xz .X30)) = ra
  have : u.regs.getRegOrZr (xz .X30) = ra.toBitVec := by
    simp only [xz, getRegOrZr_low_reg, RegWidth.bits, BitVec.setWidth_eq]
    exact h30
  rw [this]
  rfl

end AArch64Asm.Frame
