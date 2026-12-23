/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Function
public import AArch64Asm.Effect
public import VerifiedAsm.Progressing

/-!
# The frame code as `Progressing` fragments

A function body with a retry loop is a `Progressing` fragment over the raw AArch64 machine
(`AArch64Asm.machine`, `AArch64Asm.effectMachine`), so the prologue and the epilogue it is
sequenced with are stated there too. Their `Verified` contracts (`enterVerified`,
`leaveVerified`) are over the aligned machine, whose step asks for `sp` aligned; over the raw
machine, the alignment is the invariant instead:

* `ofAligned`: a resolver-free `Verified (alignedMachine SymbolResolver.empty)` fragment whose
  postcondition gives `SpAligned` is a `Progressing machine` fragment with `inv := SpAligned`
  (by `aligned_run_all`, resolver independence and the end cut `Always.guardEnd`);
* `enterProgressing`, `leaveProgressing`: the prologue and the epilogue (without `ret`);
* `leaveRet`: the epilogue and its `ret`, in a unit, from `FrameInv` to `pc = ra` with
  `AfterLeave`, for every outer stop that holds there and not before. It is the epilogue lifted
  with its confinement (`Progressing.atConfined`), then the in-unit `ret` step, sequenced at the
  epilogue's end (`ProgressingAt.seq`).

The signing and the return of a signed frame (milestone 21, step 21.8a), as raw steps
(`step1`), from the `Pac.interp_*` lemmas: `sign_step1` (`paciasp`, to `Pac.signState`) and
`ret_chain` (`retProg`'s instructions, each a determined step between consecutive states of
`retChain`, under `PacReady` with `x30` the link-register value: `autiasp` to `x30 = ra`, then
`ret`; or `retaa`; or `ret`).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

variable [PACFunction] {G : Type}

/-- **An aligned fragment over the raw machine**: a resolver-free unlinked `Verified` fragment
over the aligned machine, whose postcondition gives `sp` aligned, with `inv := SpAligned`, the
default stop and no resolver requirement. The postcondition adds the end's pc. -/
def ofAligned (v : VerifiedAsm.Verified (alignedMachine SymbolResolver.empty) G)
    (hrf : ResolverFree machine v.prog)
    (hpost : ∀ l g s s', v.post l g s s' → SpAligned s') : Progressing machine G where
  toFragment := v.toFragment
  pre := v.pre
  inv _ _ _ st := SpAligned st.data
  post l g s st := st.pc = addrIn v.prog l v.prog.length ∧ v.post l g s st.data
  spec R _ l g := by
    letI := l
    refine ProgressingAt.ofAlways fun s₀ hs => ?_
    have h := aligned_run_all (v.spec l g s₀ hs) fun _ ⟨_, hp, _⟩ => hpost l g s₀ _ hp
    rw [← step1_of_free R hrf] at h
    have h0 : (⟨s₀, l.start⟩ : MachineState) = ⟨s₀, v.prog.toExecutable.addrOf 0⟩ := by
      rw [Kraken.Executable.addrOf_zero]; rfl
    rw [h0] at h
    exact Always.guardEnd (M := machine) R v.prog (Always.mono (fun _ h => h) (fun _ _ _ h => h)
      (fun _ _ ⟨hpc, hp, hag⟩ => ⟨hpc, ⟨hpc, hp⟩, hag⟩) h)

/-- **The prologue over the raw machine** (`lbl` its probe loop's label): `enterVerified`, with
`sp` aligned in every state. -/
def enterProgressing (c : CheckedFrameConfig) (lbl : Kraken.Label := defaultProbeLabel) :
    Progressing machine FrameGhost :=
  ofAligned (enterVerified c lbl) (resolverFree_of_resolverFreeB (enter_resolverFree c lbl))
    fun _ _ _ _ h => h.2.2

/-- **The epilogue over the raw machine** (without `ret`): `leaveVerified`, with `sp` aligned in
every state. -/
def leaveProgressing (c : CheckedFrameConfig) : Progressing machine FrameGhost :=
  ofAligned (leaveVerified c) (resolverFree_of_resolverFreeB (leave_resolverFree c))
    fun _ _ _ _ h => h.2.1

/-- The `ret`'s step, over the raw machine. -/
theorem ret_step1 (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    (hk : W[k]? = some retInstr) (s : MachineData) :
    @step1 _ R W.toExecutable ⟨s, W.toExecutable.addrOf k⟩
      (· = ⟨s, Int64.ofBitVec (s.regs.getRegOrZr (xz .X30))⟩) := by
  rw [Step.step1_at R hk]
  exact (interp_ret (P := (· = _))).symm ▸ rfl

/-- **An instruction's step to the next one**, over the raw machine, from its `Effects.All`
equation (`Pac.interp_*`): the instruction at `k` taking `s` to `s'`. -/
theorem step1_next (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat} {i : Instr}
    (hk : W[k]? = some (.instr i)) {s s' : MachineData}
    (hd : ∀ (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (P : MachineState → Prop),
      (@Directive.interp W.toExecutable.labels _ R (.instr i) s (Step.range W k) next jmp).All P =
        (next s').All P) :
    @step1 _ R W.toExecutable ⟨s, W.toExecutable.addrOf k⟩
      (· = ⟨s', W.toExecutable.addrOf (k + 1)⟩) := by
  rw [Step.step1_at R hk, hd]
  rfl

/-- **The signing's step** (`paciasp`, with `pacRet`), over the raw machine: from `x30 = ra`, to
the next instruction in `Pac.signState`. -/
theorem sign_step1 (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    {cfg : FrameConfig} (hc : CodeAt W k (signProg cfg.pacRet)) (hp : cfg.pacRet.isSome)
    {s : MachineData} {ra : Int64} (h30 : s.regs.X30.toBitVec = ra.toBitVec) :
    @step1 _ R W.toExecutable ⟨s, W.toExecutable.addrOf k⟩
      (· = ⟨Pac.signState cfg ra s, W.toExecutable.addrOf (k + 1)⟩) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hp
  rw [hx] at hc
  have hk : W[k]? = some paciaspInstr := (CodeAt.cons.1 hc).1
  obtain hpa | ⟨pa, hpa⟩ : s.pauth = none ∨ ∃ pa, s.pauth = some pa := by
    cases s.pauth <;> simp
  · have e : Pac.signState cfg ra s = s := by
      unfold Pac.signState
      rw [show cfg.lr s.pauth ra s.regs.SP.toBitVec = ra by rw [hpa, Pac.lr_none],
        Pac.setXReg_x30_self h30]
    rw [e]
    exact step1_next R hk fun _ _ _ => Pac.interp_paciasp_none hpa
  · have e : Pac.signState cfg ra s = { s with
        regs := s.regs.setXReg .X30 (pa.sign .A s.regs.X30.toBitVec s.regs.SP.toBitVec) } := by
      simp [Pac.signState, FrameConfig.lr, Pac.lr, h30, hx, hpa]
    rw [e]
    exact step1_next R hk fun _ _ _ => Pac.interp_paciasp hpa

/-- **Without `pacRet`, the signing changes nothing** at an entry with `x30 = ra`. -/
theorem signState_none {cfg : FrameConfig} (hp : cfg.pacRet = none) {s : MachineData}
    {ra : Int64} (h30 : s.regs.X30.toBitVec = ra.toBitVec) : Pac.signState cfg ra s = s := by
  unfold Pac.signState
  rw [Pac.lr_noPac hp, Pac.setXReg_x30_self h30]

/-- **The states of the return's run** (`retProg`), from `u` at index `k`: the `n`-th, for `n` up
to its length, is `u` at `k`; then, after each of its instructions, `Pac.retState` (`x30 = ra`
after `autiasp`) at the next one, or at `ra` after the last. -/
def retChain (cfg : FrameConfig) (ra : Int64) (X : Executable) (k : Nat) (u : MachineData)
    (n : Nat) : MachineState :=
  if n = 0 then ⟨u, X.addrOf k⟩ else
    ⟨Pac.retState cfg ra u, if n < (retProg cfg.pacRet).length then X.addrOf (k + n) else ra⟩

omit [PACFunction] in
theorem retChain_zero {cfg : FrameConfig} {ra : Int64} {X : Executable} {k : Nat}
    {u : MachineData} : retChain cfg ra X k u 0 = ⟨u, X.addrOf k⟩ := rfl

omit [PACFunction] in
/-- The return's run ends at `ra`. -/
theorem retChain_end {cfg : FrameConfig} {ra : Int64} {X : Executable} {k : Nat}
    {u : MachineData} :
    retChain cfg ra X k u (retProg cfg.pacRet).length = ⟨Pac.retState cfg ra u, ra⟩ := by
  have h : (retProg cfg.pacRet).length ≠ 0 := by
    cases cfg.pacRet with
    | none => decide
    | some x => cases x <;> decide
  simp [retChain, h]

/-- **The return's steps** (`retProg`) at index `k`, over the raw machine, from `u` with `x30`
the link-register value of `ra` for `u`'s `sp` and PAuth state, under `PacReady`: each of its
instructions steps exactly from one state of its run (`retChain`) to the next. Authentication
succeeds (`Pac.auth_lr`), and `retaa`'s target is `ra` (`Pac.branchAddr_signable`). -/
theorem ret_chain (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    {cfg : FrameConfig} {u : MachineData} {ra : Int64} (hc : CodeAt W k (retProg cfg.pacRet))
    (h30 : u.regs.X30.toBitVec = (cfg.lr u.pauth ra u.regs.SP.toBitVec).toBitVec)
    (hr : PacReady cfg u ra) {n : Nat} (hn : n < (retProg cfg.pacRet).length) :
    @step1 _ R W.toExecutable (retChain cfg ra W.toExecutable k u n)
      (· = retChain cfg ra W.toExecutable k u (n + 1)) := by
  cases hp : cfg.pacRet with
  | none =>
    rw [hp] at hc hn
    rw [Pac.lr_noPac hp] at h30
    obtain rfl : n = 0 := by simp [retProg] at hn; omega
    have hk : W[k]? = some retInstr := (CodeAt.cons.1 hc).1
    have he : Int64.ofBitVec (u.regs.getRegOrZr (xz .X30)) = ra := by
      rw [Pac.x30_bits, h30]; rfl
    have h1 : retChain cfg ra W.toExecutable k u (0 + 1) = ⟨u, ra⟩ := by
      simp [retChain, Pac.retState, hp, retProg]
    rw [retChain_zero, h1, ← he]
    exact ret_step1 R hk u
  | some x =>
    obtain ⟨hv, hs, hcomb⟩ := hr (by simp [hp])
    cases x with
    | adjacent =>
      rw [hp] at hc hn
      have hk₁ : W[k]? = some autiaspInstr := (CodeAt.cons.1 hc).1
      have hk₂ : W[k + 1]? = some retInstr := (CodeAt.cons.1 (CodeAt.cons.1 hc).2).1
      have hrs : Pac.retState cfg ra u = { u with regs := u.regs.setXReg .X30 ra.toBitVec } := by
        simp [Pac.retState, hp]
      have hlen : (retProg cfg.pacRet).length = 2 := by simp [hp, retProg]
      simp only [retProg, List.length_cons, List.length_nil] at hn
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · have h1 : retChain cfg ra W.toExecutable k u (0 + 1) = ⟨{ u with
            regs := u.regs.setXReg .X30 ra.toBitVec }, W.toExecutable.addrOf (k + 1)⟩ := by
          simp [retChain, hrs, hlen]
        rw [retChain_zero, h1]
        obtain hpa | ⟨pa, hpa⟩ : u.pauth = none ∨ ∃ pa, u.pauth = some pa := by
          cases u.pauth <;> simp
        · rw [hpa, Pac.lr_none] at h30
          rw [Pac.setXReg_x30_self h30]
          exact step1_next R hk₁ fun _ _ _ => Pac.interp_autiasp_none hpa
        · rw [hpa] at h30 hv hs
          have hauth : pa.auth .A false u.regs.X30.toBitVec u.regs.SP.toBitVec =
              some ra.toBitVec := by
            rw [h30]
            simpa [FrameConfig.lr, hp] using Pac.auth_lr hv hs .A false u.regs.SP.toBitVec
          exact step1_next R hk₁ fun _ _ _ => Pac.interp_autiasp hpa hauth
      · have h1 : retChain cfg ra W.toExecutable k u 1 = ⟨{ u with
            regs := u.regs.setXReg .X30 ra.toBitVec }, W.toExecutable.addrOf (k + 1)⟩ := by
          simp [retChain, hrs, hlen]
        have h2 : retChain cfg ra W.toExecutable k u (1 + 1) =
            ⟨{ u with regs := u.regs.setXReg .X30 ra.toBitVec }, ra⟩ := by
          simp [retChain, hrs, hlen]
        have he : Int64.ofBitVec ((u.regs.setXReg .X30 ra.toBitVec).getRegOrZr (xz .X30)) = ra := by
          rw [Pac.x30_bits]; simp only [Reg64s.setXReg, UInt64.toBitVec_ofBitVec]; rfl
        rw [h1, h2]
        have := ret_step1 R hk₂ { u with regs := u.regs.setXReg .X30 ra.toBitVec }
        rw [he] at this
        exact this
    | combined =>
      rw [hp] at hc hn
      obtain rfl : n = 0 := by simp [retProg] at hn; omega
      have hk : W[k]? = some retaaInstr := (CodeAt.cons.1 hc).1
      obtain ⟨pa, hpa⟩ := Option.isSome_iff_exists.1 (hcomb hp)
      rw [hpa] at h30 hv hs
      have hauth : pa.auth .A true u.regs.X30.toBitVec u.regs.SP.toBitVec = some ra.toBitVec := by
        rw [h30]
        simpa [FrameConfig.lr, hp] using Pac.auth_lr hv hs .A true u.regs.SP.toBitVec
      have h1 : retChain cfg ra W.toExecutable k u (0 + 1) = ⟨u, ra⟩ := by
        simp [retChain, Pac.retState, hp, retProg]
      rw [retChain_zero, h1, Step.step1_at R hk]
      refine Eq.mpr (Pac.interp_retaa (L := W.toExecutable.labels) (R := R) (q := Step.range W k)
        (next := fun s' => .done ⟨s', W.toExecutable.addrOf (k + 1)⟩)
        (jmp := fun a s' => .done ⟨s', a⟩) (P := (· = ⟨u, ra⟩)) hpa hauth) ?_
      rw [Pac.branchAddr_signable hs]
      rfl

omit [PACFunction] in
/-- `AfterLeave`'s `x30 = ra` is the `ret`'s target. -/
theorem ret_target {cfg : FrameConfig} {e : Nat} {R : Mem 64 → Prop} {ra : Int64}
    {t s : MachineData} (h : AfterLeave cfg e R ra t s) :
    Int64.ofBitVec (s.regs.getRegOrZr (xz .X30)) = ra := by
  have : s.regs.getRegOrZr (xz .X30) = ra.toBitVec := by
    simp only [xz, getRegOrZr_low_reg, RegWidth.bits, BitVec.setWidth_eq]
    exact h.2.2.1
  rw [this]
  rfl

/-- **The epilogue and its `ret` in a unit**, over the raw machine: the epilogue at index `i` of
`W` (at the layout `lv` it induces), its `ret` right after, linked against any resolver. From
`FrameInv`, every raw run, aligned in every state, stops first at `pc = ra` in `AfterLeave`,
with memory unchanged and only the epilogue's clobbers changed, for an outer stop `stop` that
holds there (`hstop`) and not at the epilogue's addresses (`hin`) or at the `ret` (`hret`). -/
theorem leaveRet (c : CheckedFrameConfig) (R : SymbolResolver) {W : Code} [WellFormedLayout W]
    {i : Nat} {lv : WellFormedLayout (leave c).prog}
    (hsub : @Sub _ _ (leave c).prog lv.toLayout W _ i)
    (hk : W[i + (leave c).prog.length]? = some retInstr) (g : FrameGhost)
    (stop : MachineState → Prop)
    (hin : ∀ st, @Kraken.Program.ContainsAddr _ _ (leave c).prog lv.toLayout st.pc → ¬ stop st)
    (hret : ∀ s, AfterLeave c.cfg g.e g.R g.ra g.entry s →
      ¬ stop ⟨s, W.toExecutable.addrOf (i + (leave c).prog.length)⟩)
    (hstop : ∀ s, AfterLeave c.cfg g.e g.R g.ra g.entry s → stop ⟨s, g.ra⟩) :
    ProgressingAt machine R W i (FrameInv c.cfg g.e g.R g.ra g.entry)
      (fun _ st => SpAligned st.data) stop
      (fun s st => st.pc = g.ra ∧ AfterLeave c.cfg g.e g.R g.ra g.entry st.data ∧
        SpAligned st.data ∧ memory st.data = memory s ∧
        (leave c).clobbers.Agree s st.data) := by
  have h₁ := (leaveProgressing c).atConfined (by exact leave_closed (R := R) c) (R := R) trivial
    hsub g
  have hend : ∀ st, (leaveProgressing c).stop lv g st →
      st.pc = W.toExecutable.addrOf (i + (leave c).prog.length) := fun st h => by
    letI := lv.toLayout
    exact h.trans (hsub.addr _ (Nat.le_refl _))
  refine (ProgressingAt.seq h₁ (j := i + (leave c).prog.length) (S₂ := stop)
      (P₂ := fun s₀ s => AfterLeave c.cfg g.e g.R g.ra g.entry s ∧ SpAligned s ∧
        memory s = memory s₀ ∧ (leave c).clobbers.Agree s₀ s)
      (I₂ := fun _ _ st => SpAligned st.data)
      (Q₂ := fun _ s st => st = ⟨s, g.ra⟩)
      (fun s₀ _ s ⟨hal, hsp, _⟩ => Guarantee.ofAlways (fun _ _ h => h) ?_)
      hend (fun _ _ _ ⟨⟨_, hal, hsp, hm⟩, hag⟩ => ⟨hal, hsp, hm, hag⟩)
      (fun _ st _ ⟨_, hc⟩ hn => hin st (hc hn))).weaken (fun _ h => h)
    (fun _ st _ h => h.elim (·.1) fun ⟨_, _, _, h⟩ => h)
    (fun _ st _ _ ⟨m, _, ⟨⟨_, hal, hsp, hm⟩, hag⟩, h⟩ => by
      subst h
      exact ⟨rfl, hal, hsp, hm, hag⟩)
  refine .step _ (· = ⟨s, Int64.ofBitVec (s.regs.getRegOrZr (xz .X30))⟩)
    ⟨hsp, hret s hal, ret_step1 R hk s⟩ fun _ h => ?_
  subst h
  rw [ret_target hal]
  exact .done _ ⟨hsp, hstop s hal, rfl⟩

end AArch64Asm.Frame
