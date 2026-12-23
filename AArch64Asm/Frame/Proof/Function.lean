/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Pac

/-!
# The function's contract

Milestone 19, step 19.16: `function_correct : ∀ c parts, FunctionContract c parts`, the
contract of a whole function as `Frame.function` emits it (`AArch64Asm.Frame.Spec`), for every
checked configuration, every body and every unit the function is linked in. `FunctionContract`'s
statement is proved as it stands.

The run, from the entry state `t` at the function's first instruction:
* **the linked code** (`fnProg_linked`): the frame code (the signing, the prologue, every
  epilogue and its return) holds no `bl`, so linking leaves it unchanged
  (`LinkedAs.eq_of_safeIn`), and `fl` is the signing, the prologue, a linked body `bfl`
  (`LinkedAs (bodyProg c parts) bfl`) and the final epilogue. Each early epilogue of the body is
  in `bfl` at its own index (`exit_split`, from `exitsFrom_mem`).
* **the signing** (`Pac.sign_run`): with `pacRet`, `paciasp` leaves `x30 = lr` (`Pac.signState`);
* **the prologue**, `enter_correct` (`EnterContract`) for `lr` from the signed state, on the
  prologue as the part of the unit it is (`sub_of_eq`, a `VerifiedAsm.Sub` at the layout the unit
  induces on it); `FrameInv` does not read the entry's `x30` (`Pac.frameInv_signState`), and the
  prologue keeps the PAuth state (`Clobbers.Agree`);
* **the body**, the body premise: its `Always` run under `gstepUntil` is an aligned run
  (`Always.toAligned`), which stops at an epilogue's entry with `sp` at `B`, in `FrameInv`, with
  the entry's PAuth state;
* **the epilogue** at that entry, final or early, `leave_correct` (`LeaveContract`) for `lr` on
  the epilogue at that index, then its return (`Pac.ret_run`: `ret`, `autiasp; ret` or `retaa`)
  to `pc = ra`: authentication with the entry's PAuth state gives `ra` back (`Pac.auth_lr`).
  `AfterLeave` is `AAPCS64.Ret` with `x30 = lr`; `Q` survives because the epilogue and the return
  change only `exitClobbers`, disjoint from `d`, and no memory.

**Resolver independence.** The unit runs linked against `Rs`, the frame contracts unlinked
(`SymbolResolver.empty`). The frame code has no relocation modifier (`enter_resolverFree`,
`leave_resolverFree`), so a step at one of its addresses is the same under every resolver, and a
run of a part is one of the linked unit (`alignedRun_of_sub`).

**What the proof uses, and what the user supplies.** Three kinds of hypothesis:
* **Used:** the link (`LinkedAs`), the room on the stack, `AAPCS64.Call`, the body premise's
  run and its postcondition at the epilogue's entry (`atExit`, `FrameInv … R'`, `Q`,
  `KeysKept`), `PacReady`, and `Q`'s preservation premise with `d`'s disjointness from
  `exitClobbers`, which carry `Q` through the epilogue and the return.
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

/-- The linked code of a function is the signing, the prologue, a linked body and the final
epilogue. -/
theorem fnProg_linked {c : CheckedFrameConfig} {name : String} {parts : List FnPart}
    {fl : Code} (h : LinkedAs (fnProg c name parts) fl) :
    ∃ bfl, fl = (sign c).prog ++ ((enter c (probeLabel name)).prog ++ (bfl ++ (epilogue c).prog)) ∧
      LinkedAs (bodyProg c parts) bfl := by
  obtain ⟨r₀, r₁', rfl, h₀, h₁'⟩ := LinkedAs.split h
  obtain ⟨r₁, r₂, rfl, h₁, h₂⟩ := LinkedAs.split h₁'
  obtain ⟨b, e, rfl, hb, he⟩ := LinkedAs.split h₂
  rw [LinkedAs.eq_of_safe h₀ (sign_safe c),
    LinkedAs.eq_of_safeIn h₁ ((geometry c.cfg).enterProg_safeIn (probeLabel name)),
    LinkedAs.eq_of_safe he ((geometry c.cfg).epilogueFrag_safe (geometry_epilogue_noLoop c) true)]
  exact ⟨b, rfl, hb⟩

/-- **A signing function signs first**: with `pacRet`, the first instruction of every function,
the empty frame's included (Q6 a), is `paciasp`. -/
theorem fnProg_head_signed {c : CheckedFrameConfig} (name : String) (parts : List FnPart)
    (h : c.cfg.pacRet.isSome) : (fnProg c name parts).head? = some paciaspInstr := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
  simp [fnProg, sign, signFrag, hp, signProg]

/-- **Every epilogue ends in the return**: `ret` without `pacRet`, `autiasp; ret` or `retaa`
with it, after `leave`. -/
theorem epilogue_ends (c : CheckedFrameConfig) (last : Bool) :
    ∃ pre, (epilogue c last).prog = pre ++ retProg c.cfg.pacRet :=
  ⟨(leave c).prog, epilogue_prog c last⟩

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
unit, holds the epilogue (`leave` and the return, `retProg`) from index
`before.length + headLen c + j`. -/
theorem exit_split {c : CheckedFrameConfig} {parts : List FnPart} {before after bfl : Code}
    {lbl : Kraken.Label} (hb : LinkedAs (bodyProg c parts) bfl) {j : Nat}
    (hj : j ∈ exits c parts) :
    ∃ A C, before ++ (((sign c).prog ++ ((enter c lbl).prog ++ (bfl ++ (epilogue c).prog))) ++
        after) = A ++ ((leave c).prog ++ (retProg c.cfg.pacRet ++ C)) ∧
      A.length = before.length + headLen c + j := by
  have hlen : (enter c lbl).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length lbl defaultProbeLabel
  rcases exitsFrom_mem c parts hj with h | ⟨pre, post, he, hj⟩
  · refine ⟨before ++ ((sign c).prog ++ ((enter c lbl).prog ++ bfl)), after, ?_, ?_⟩
    · simp [epilogue_prog]
    · simp [h, ← LinkedAs.length_eq hb, Nat.add_assoc, hlen, headLen]
  · rw [he] at hb
    obtain ⟨b₁, b₂, rfl, h₁, h₂⟩ := LinkedAs.split hb
    obtain ⟨b₃, b₄, rfl, h₃, -⟩ := LinkedAs.split h₂
    rw [LinkedAs.eq_of_safe h₃
      ((geometry c.cfg).epilogueFrag_safe (geometry_epilogue_noLoop c) false)]
    refine ⟨before ++ ((sign c).prog ++ ((enter c lbl).prog ++ b₁)),
      b₄ ++ ((epilogue c).prog ++ after), ?_, ?_⟩
    · simp [epilogue_prog]
    · simp [hj, ← LinkedAs.length_eq h₁, Nat.add_assoc, hlen, headLen]

/-! ## Runs of a part of the unit, linked -/

/-- A part of a list, at the layout the whole one induces on it. -/
theorem sub_of_eq {W A p C : Code} [l : WellFormedLayout W] (h : W = A ++ (p ++ C)) :
    ∃ lp : WellFormedLayout p, @Sub _ _ p lp.toLayout W l.toLayout A.length := by
  subst h
  exact ⟨_, Sub.middle A p C⟩

section Lift

variable [PACFunction] {p W : Code} {lp : Layout p} {lW : Layout W} {i : Nat}

/-- **A step of a resolver-free part, linked**: an unlinked aligned step at an address of a
label-closed, resolver-free part `p` of `W` is an aligned step of `W` linked against any
resolver. -/
theorem alignedStep_of_sub (hsub : Sub p W i)
    (hcl : (alignedMachine SymbolResolver.empty).Closed p) (hfree : resolverFreeB p = true)
    (R : SymbolResolver) {st : MachineState} {P : MachineState → Prop}
    (hpc : Kraken.Program.ContainsAddr p st.pc)
    (h : alignedStep SymbolResolver.empty p.toExecutable st P) :
    alignedStep R W.toExecutable st P := by
  refine ⟨h.1, step1_mono R hsub.labels hcl st P (hsub.dirs st.pc hpc) ?_⟩
  rw [step1_of_free R (resolverFree_of_resolverFreeB hfree)]
  exact h.2

/-- **A run of a resolver-free part, linked**: an unlinked aligned run of a label-closed,
resolver-free part `p` of `W` is an aligned run of `W` linked against any resolver. -/
theorem alignedRun_of_sub (hsub : Sub p W i)
    (hcl : (alignedMachine SymbolResolver.empty).Closed p) (hfree : resolverFreeB p = true)
    (R : SymbolResolver) {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (alignedStep SymbolResolver.empty p.toExecutable) post init) :
    Eventually (alignedStep R W.toExecutable) post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid hstep _ ih =>
    by_cases hpc : Kraken.Program.ContainsAddr p s.pc
    · exact .step s mid (alignedStep_of_sub hsub hcl hfree R hpc hstep) ih
    · exact ih s (GuardedMachine.step_inert (M := machine) s mid
        (zeroSizePrefix_nil_of_not_containsAddr hpc) hstep.2)

end Lift

/-- **A fragment's contract, at its place in the unit, linked**: an unlinked `FragmentSpec` of a
label-closed, resolver-free part `p` of `W` at index `i` is a run of `W` linked against any
resolver, from `p`'s first address to its end. -/
theorem run_of_fragmentSpec [PACFunction] {p W : Code} {lp : WellFormedLayout p} {lW : Layout W}
    {i : Nat} (hsub : Sub p W i) (hcl : (alignedMachine SymbolResolver.empty).Closed p)
    (hfree : resolverFreeB p = true) (R : SymbolResolver) {pre : MachineData → Prop}
    {post : MachineData → MachineData → Prop}
    (h : Kraken.FragmentSpec (alignedStep SymbolResolver.empty) p pre post) {s : MachineData}
    (hs : pre s) :
    Eventually (alignedStep R W.toExecutable)
      (fun st => st.pc = W.toExecutable.addrOf (i + p.length) ∧ post s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  have h0 := hsub.addr 0 (Nat.zero_le _)
  rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at h0
  rw [← hsub.addr _ (Nat.le_refl _)]
  have := alignedRun_of_sub hsub hcl hfree R (h s hs)
  rw [show lp.start = W.toExecutable.addrOf i from h0] at this
  exact this

/-! ## The body -/

/-- An `Always` run under `gstepUntil` over the aligned machine is an aligned run. -/
theorem Always.toAligned [PACFunction] {R : SymbolResolver} {I : MachineState → Prop}
    {A : MachineData → Prop} {X : Executable} {stop post : MachineState → Prop}
    {init : MachineState} (h : Always I (gstepUntil (alignedMachine R) A X stop) post init) :
    Eventually (alignedStep R X) post init :=
  eventually_weaken _ _ _ _ (fun _ h => h.2)
    (Eventually.mono_trans (fun _ _ h => h.2.2.2) h)

/-! ## `FunctionContract` -/

/-- **The function meets its contract** (`FunctionContract`, stated in `AArch64Asm.Frame.Spec`),
for every checked configuration and every body. With `pacRet`, a signed recursive function is
not yet covered (step 21.8b): its recursive call's `EntersValidCallee` cannot be discharged
under `OwnState` (`FunctionContract`'s docstring). -/
theorem function_correct [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) :
    FunctionContract c parts := by
  intro before fl after _ Rs e R R' ra Q d t name ValidEntry W X lr base B atExit inBody own
    targets I _hsp _hok hlink _hvalid hd hQ hroom hready hbody hcall
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  -- The signing, at `before.length`.
  have hsc : CodeAt W before.length (signProg c.cfg.pacRet) := by
    show CodeAt (before ++ (((sign c).prog ++ _) ++ after)) _ _
    rw [List.append_assoc]
    exact CodeAt.mid before (sign c).prog _
  refine Pac.sign_run hsc hcall.1 hcall.2.1 ?_
  -- The prologue, after it, entered in the signed state `t₁`.
  obtain ⟨le, hle⟩ := sub_of_eq (W := W) (A := before ++ (sign c).prog)
    (p := (enter c (probeLabel name)).prog) (C := bfl ++ (epilogue c).prog ++ after) (by simp [W])
  have hpro := run_of_fragmentSpec hle (enter_closed c _) (enter_resolverFree c _) Rs
    (enter_correct c (probeLabel name) e R lr (Pac.signState c.cfg ra t)
      (by rw [Pac.signState_sp]; exact hroom)
      (by rw [Pac.stackNeed_signState]; exact Pac.call_signState hcall))
    (rfl : Pac.signState c.cfg ra t = _)
  rw [show (enter c (probeLabel name)).prog.length = (enter c).prog.length from
    (geometry c.cfg).enterProg_length _ _,
    show (before ++ (sign c).prog).length = before.length + (signProg c.cfg.pacRet).length by
      simp [sign, signFrag]] at hpro
  refine eventually_trans _ _ _ _ hpro ?_
  rintro ⟨s, pc⟩ ⟨hpc, hinv, hargs, -, hag⟩
  dsimp only at hpc hinv hargs hag
  subst hpc
  have hkeys : KeysKept c.cfg t s := fun _ => hag.2.2.2.2.2.1
  -- The body, to an epilogue's entry.
  have hbase : before.length + (signProg c.cfg.pacRet).length + (enter c).prog.length = base := by
    simp [base, headLen, sign, signFrag, Nat.add_assoc]
  rw [hbase]
  refine eventually_trans _ _ _ _
    (Always.toAligned (hbody s (Pac.frameInv_signState.1 hinv) hargs hkeys)) ?_
  rintro ⟨s', pc⟩ ⟨⟨⟨j, hj, hpc⟩, hsp⟩, hinv', hq, -, hkeys'⟩
  dsimp only at hpc hsp hinv' hq hkeys'
  subst hpc
  -- The epilogue there, final or early.
  obtain ⟨A, C, hW, hA⟩ := exit_split (before := before) (after := after) hb hj
  obtain ⟨ll, hll⟩ := sub_of_eq (W := W) (A := A) (p := (leave c).prog)
    (C := retProg c.cfg.pacRet ++ C) hW
  have hepi := run_of_fragmentSpec hll (leave_closed c) (leave_resolverFree c) Rs
    (leave_correct c e R' lr t) hinv'
  rw [hA] at hepi
  refine eventually_trans _ _ _ _ hepi ?_
  rintro ⟨u, pc⟩ ⟨hpc, ⟨hsp', hsaved, h30, hm⟩, hal, hag', hdm⟩
  dsimp only at hpc hsp' hsaved h30 hm hal hag' hdm
  subst hpc
  -- The return, to `pc = ra`.
  have hku : KeysKept c.cfg t u := fun h => hag'.2.2.2.2.2.1.trans (hkeys' h)
  have hspu : u.regs.SP = t.regs.SP := UInt64.toBitVec_inj.1 hsp'
  have hcr : CodeAt W (before.length + headLen c + j + (leave c).prog.length)
      (retProg c.cfg.pacRet) := by
    show CodeAt (before ++ (((sign c).prog ++ ((enter c (probeLabel name)).prog ++
      (bfl ++ (epilogue c).prog))) ++ after)) _ _
    rw [hW, ← hA, ← List.length_append, ← List.append_assoc]
    exact CodeAt.mid _ _ _
  refine Pac.ret_run Rs hcr hal (by rw [Pac.lr_congr hku hspu]; exact h30)
    (Pac.PacReady.congr hready hku) ⟨rfl, ?_, ⟨?_, Pac.savedRegs_retState hsaved, ?_⟩, ?_, ?_⟩
  · show (Pac.retState c.cfg ra u).regs.SP.toBitVec.toNat % 16 = 0
    rw [Pac.retState_sp]; exact hal
  · rw [Pac.retState_sp]; exact hsp'
  · rw [Pac.retState_dmem]; exact hm
  · refine hQ _ _ (Clobbers.agreeOn_of_agree hd (hag'.trans Pac.retState_agree)) ?_ hq
    rw [Pac.retState_memory]; exact hdm
  · intro h; rw [Pac.retState_pauth]; exact hku h

end AArch64Asm.Frame
