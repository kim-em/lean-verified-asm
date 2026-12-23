/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.CallP
public import AArch64Asm.Frame.Proof.Progressing
public import AArch64Asm.Frame.Proof.Falls
public import AArch64Asm.Frame.Proof.FnStates

/-!
# The function's contract, at trace level

Milestone 20, step 20.14b: `functionP_correct : ∀ c parts, FunctionContractP c parts`, the
function's contract over raw runs, for every checked configuration and every body whose run is
a guarantee (so a body may retry), and `ReturnsOnce.of_frame`, which discharges its premise
`ReturnsOnce` from the code's addresses. Step 20.14c proves it as the case of
`functionPK_correct : ∀ c parts, FunctionContractPK c parts`, whose body premise is asked only
from body starts that keep the entry's thread pointer and UNKNOWN bytes (`EnterKeeps`, at every
prologue state by `enter_states`). Milestone 21, step 21.8a: for signed frames (`pacRet`), with
the frame predicates over the link-register value `lr`, `PacReady`, and the entry's PAuth state
kept (`KeysKept`) through the body.

The run, from the entry, in three phases sequenced at their first stops (`Guarantee.seq`):
* **the signing and the prologue** (`headAt`): with `pacRet`, `paciasp`, a determined step
  (`sign_step1`) to the signed entry (`Pac.signState`, `x30 = lr`), then `enterProgressing` lifted
  into the unit, to its end, in `FrameInv` with `lr` and the arguments; every state of it is the
  entry or at one of the prologue's addresses (`head_at`, from its run's states, `enter_states`:
  a looping prologue does not fall through) and, by `ReturnsOnce`, not the return;
* **the body**, the body premise, to its first exit;
* **the epilogue** at that exit and its return (`exitRetAt`): `leaveProgressing` lifted, to its
  end, at its addresses and, by `ReturnsOnce`, not the return, then the return's instructions
  (`retProg`: `ret`; `autiasp; ret`; `retaa`), a chain of determined steps (`ret_chain`: the
  authentication succeeds under `PacReady` with the entry's PAuth state), to `Returned ra E`.

The trace decomposition (`FnSegments`) is the same two splits on traces, at first stops
(`Reach.splitFirst`), with each phase's guarantee giving the invariant on its part, and the
prologue's step count, the signing's and `enterSteps`, from its run's states (`head_at`, by
`enter_count`: before them, the run is at an instruction of the prologue). A state at the
prologue's end is a prologue stop, so its invariant is the body's first (`withPost` and the body's
guarantee at its empty prefix).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open VerifiedAsm
open AArch64Asm.Link

@[expose] public section

namespace AArch64Asm.Frame

/-- A fragment lifted into a unit ends at its end's address in the unit. -/
theorem atEnd_sub [PACFunction] {p W : Code} {lv : WellFormedLayout p} [WellFormedLayout W]
    {i : Nat} (hsub : @Sub _ _ p lv.toLayout W _ i) (st : MachineState) :
    atEnd (M := machine) p lv st ↔ st.pc = W.toExecutable.addrOf (i + p.length) := by
  letI := lv.toLayout
  exact Iff.of_eq (congrArg (st.pc = ·) (hsub.addr _ (Nat.le_refl _)))

/-- **The prologue in a unit** (`lbl` its probe loop's label), over the raw machine: from the
entry `t`, with room and `AAPCS64.Call`, every raw run is aligned at every state and stops first
at the prologue's end, in `FrameInv` with the arguments. -/
theorem enterAt [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} {lv : WellFormedLayout (enter c lbl).prog}
    (hsub : @Sub _ _ (enter c lbl).prog lv.toLayout W _ i) {e : Nat} {R : Mem 64 → Prop}
    {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) :
    Guarantee machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c).prog.length))
      (fun st => SpAligned st.data)
      (fun st => FrameInv c.cfg e R ra t st.data ∧ SameArgs t st.data)
      ⟨t, W.toExecutable.addrOf i⟩ :=
  ((Progressing.«at» (enterProgressing c lbl) (by exact enter_closed c lbl) (R := Rs)
    trivial hsub ⟨e, R, ra, t⟩ t ⟨rfl, hroom, hcall⟩).congrStop fun st =>
      (atEnd_sub hsub st).trans (by rw [enter_length])).weaken (fun _ h => h)
    (fun _ _ h => ⟨h.1.2.1, h.1.2.2.1⟩)

/-- **An epilogue and its `ret` in a unit, from its run**: the epilogue at index `i` of `W`, its
`ret` right after, from `s`, given the epilogue's raw-run guarantee to its end (`hL`: aligned,
in `AfterLeave`, memory unchanged, only its clobbers changed), when no state of the epilogue's
run up to and including its `ret` is the return (`hno`): every raw run is aligned, at one of
the epilogue's addresses or its `ret`'s until the return, and stops first at the return.
`exitAt` (from `FrameInv`) is its instance; an epilogue that ends in `retProg`, as a signed
frame's does, is `exitRetAt_of`'s. -/
theorem exitAt_of [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {i : Nat} {lv : WellFormedLayout (leave c).prog}
    (hsub : @Sub _ _ (leave c).prog lv.toLayout W _ i)
    (hk : W[i + (leave c).prog.length]? = some retInstr) {e : Nat} {R' : Mem 64 → Prop}
    {ra : Int64} {t s : MachineData}
    (hL : Guarantee machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      (fun st => SpAligned st.data)
      (fun st => AfterLeave c.cfg e R' ra t st.data ∧ SpAligned st.data ∧
        memory st.data = memory s ∧ (leave c).clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩)
    (hno : ∀ tr u, VerifiedAsm.Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      ⟨s, W.toExecutable.addrOf i⟩ tr u → ¬Returned ra t.regs.SP.toBitVec u) :
    Guarantee machine Rs W.toExecutable (Returned ra t.regs.SP.toBitVec)
      (fun st => SpAligned st.data ∧
        ((∃ n ≤ (leave c).prog.length, st.pc = W.toExecutable.addrOf (i + n)) ∨
          Returned ra t.regs.SP.toBitVec st))
      (fun st => Returned ra t.regs.SP.toBitVec st ∧ SpAligned st.data ∧
        AfterLeave c.cfg e R' ra t st.data ∧ memory st.data = memory s ∧
        (leave c).clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  have hL := hL.strengthen
    (P := fun st => ¬Returned ra t.regs.SP.toBitVec st ∧
      ∃ n ≤ (leave c).prog.length, st.pc = W.toExecutable.addrOf (i + n))
    fun tr st hr => ⟨hno tr st hr, tr.length,
      Reach.falls Rs (leave_falls c) hsub.get (fun _ h => h) rfl hr⟩
  refine (Guarantee.seq hL (S₂ := Returned ra t.regs.SP.toBitVec)
    (J := fun _ st => SpAligned st.data ∧
      (st.pc = W.toExecutable.addrOf (i + (leave c).prog.length) ∨
        Returned ra t.regs.SP.toBitVec st))
    (Q₂ := fun m st => st = ⟨m.data, ra⟩) ?_ fun _ h _ => h.2.1).weaken ?_ ?_
  · rintro ⟨md, pc⟩ hm ⟨hsa, hnr, -⟩ ⟨hal, -, -, -⟩
    simp only at hm
    subst hm
    refine Guarantee.ofAlways (T := fun st P => ¬Returned ra t.regs.SP.toBitVec st ∧
      @step1 _ Rs W.toExecutable st P) (fun _ _ h => h) ?_
    refine .step _ (· = ⟨md, Int64.ofBitVec (md.regs.getRegOrZr (xz .X30))⟩)
      ⟨⟨hsa, .inl rfl⟩, hnr, ret_step1 Rs hk md⟩ fun _ h => ?_
    subst h
    rw [ret_target hal]
    exact .done _ ⟨⟨hsa, .inr ⟨rfl, hal.1⟩⟩, ⟨rfl, hal.1⟩, rfl⟩
  · intro st h
    rcases h with ⟨hsa, -, hpc⟩ | ⟨m, -, -, hsa, h⟩
    · exact ⟨hsa, .inl hpc⟩
    · exact ⟨hsa, h.imp_left fun h => ⟨_, Nat.le_refl _, h⟩⟩
  · intro st _ h
    obtain ⟨m, -, ⟨hal, hsa, hmem, hag⟩, rfl⟩ := h
    exact ⟨⟨rfl, hal.1⟩, hsa, hal, hmem, hag⟩

/-- **An epilogue and its `ret` in a unit**, over the raw machine: the epilogue at index `i` of
`W`, its `ret` right after, from `s` in `FrameInv`, when no state of the epilogue's run up to and
including its `ret` is the return (`hno`, `ReturnsOnce`'s epilogue clause): every raw run is
aligned, at one of the epilogue's addresses or its `ret`'s until the return, and stops first at
the return, in `AfterLeave`, with memory unchanged and only the epilogue's clobbers changed. -/
theorem exitAt [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {i : Nat} {lv : WellFormedLayout (leave c).prog}
    (hsub : @Sub _ _ (leave c).prog lv.toLayout W _ i)
    (hk : W[i + (leave c).prog.length]? = some retInstr) {e : Nat} {R' : Mem 64 → Prop}
    {ra : Int64} {t s : MachineData} (hs : FrameInv c.cfg e R' ra t s)
    (hno : ∀ tr u, VerifiedAsm.Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      ⟨s, W.toExecutable.addrOf i⟩ tr u → ¬Returned ra t.regs.SP.toBitVec u) :
    Guarantee machine Rs W.toExecutable (Returned ra t.regs.SP.toBitVec)
      (fun st => SpAligned st.data ∧
        ((∃ n ≤ (leave c).prog.length, st.pc = W.toExecutable.addrOf (i + n)) ∨
          Returned ra t.regs.SP.toBitVec st))
      (fun st => Returned ra t.regs.SP.toBitVec st ∧ SpAligned st.data ∧
        AfterLeave c.cfg e R' ra t st.data ∧ memory st.data = memory s ∧
        (leave c).clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩ :=
  exitAt_of c Rs hsub hk
    (((Progressing.«at» (leaveProgressing c) (by exact leave_closed c)
    (R := Rs) trivial hsub ⟨e, R', ra, t⟩ s hs).congrStop (atEnd_sub hsub)).weaken
      (fun _ h => h) fun _ _ ⟨⟨_, hal, hsa, hm⟩, hag⟩ => ⟨hal, hsa, hm, hag⟩) hno

/-- **Every state of the activation is aligned**, whatever its phase. -/
theorem FnSegInv.spAligned [PACFunction] {c : CheckedFrameConfig} {parts : List FnPart} {W : Code}
    {_ : Layout W}
    {start e : Nat} {R R' : Mem 64 → Prop} {ra : Int64} {Q : MachineData → MachineData → Prop}
    {t : MachineData} {I : MachineState → Prop} {Jb : MachineData → MachineState → Prop}
    {u : MachineState} (h : FnSegInv c parts W start e R R' ra Q t I Jb u) : SpAligned u.data := by
  rcases h with h | ⟨_, -, -, -, h, -⟩ | ⟨_, -, _, -, -, -, h⟩
  · exact h.1
  · exact h
  · exact h.1

/-- **A raw run of fall-through code at its end has run all of it**: with code `p` at index `i`
of `W`, whose every instruction falls through, a prefix from `i`'s address that ends at the
address past `p` took `p.length` steps (each instruction's address differs from the end's). -/
theorem Reach.falls_count [PACFunction] {W : Code} [WellFormedLayout W] (R : SymbolResolver)
    {p : Code}
    (hp : p.all fallsB = true) {i : Nat} (hW : ∀ k < p.length, W[i + k]? = p[k]?)
    {stop : MachineState → Prop}
    (hstop : ∀ st : MachineState, st.pc = W.toExecutable.addrOf (i + p.length) → stop st)
    {x : MachineState} (hx : x.pc = W.toExecutable.addrOf i) {tr u}
    (h : Reach machine R W.toExecutable stop x tr u)
    (hu : u.pc = W.toExecutable.addrOf (i + p.length)) : tr.length = p.length := by
  obtain ⟨hle, hpc⟩ := Reach.falls R hp hW hstop hx h
  refine Classical.byContradiction fun hne => ?_
  have hlt : tr.length < p.length := Nat.lt_of_le_of_ne hle hne
  have hd : p[tr.length]? = some p[tr.length] := List.getElem?_eq_getElem hlt
  have hWd : W[i + tr.length]? = some p[tr.length] := (hW _ hlt).trans hd
  have hf : fallsB p[tr.length] = true := List.all_eq_true.mp hp _ (List.getElem_mem hlt)
  refine addrOf_ne_of_pos hWd (size_pos_of_fallsB hWd hf) (n := p.length - tr.length)
    (by omega) ?_
  rw [show i + tr.length + (p.length - tr.length) = i + p.length by omega, ← hu, hpc]

/-- **A prologue state at the prologue's end has run all of it**: with the prologue at index `i`
of `W` (`lbl` its loop's label), a raw prefix from the entry, with room and `AAPCS64.Call`, that
ends at the address past the prologue took its run's steps (`enterSteps`): before them, the run
is at an instruction of the prologue (`enter_states`, `proPc_instr`), whose address is not the
end's. -/
theorem enter_count [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W]
    {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog) {e : Nat}
    {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) {tr : List (MachineState × List Bool)}
    {u : MachineState}
    (hr : Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ tr u)
    (hu : u.pc = W.toExecutable.addrOf (i + (enter c).prog.length)) : tr.length = enterSteps c := by
  obtain ⟨hle, hpc, -⟩ := enter_states c Rs hW hroom hcall
    (fun _ h => by rw [enter_length] at h; exact h) hr
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨hk, ins, hins⟩ := (geometry c.cfg).proPc_instr lbl (Nat.lt_of_le_of_ne hle hne)
  change proPc c tr.length < (enter c lbl).prog.length at hk
  change (enter c lbl).prog[proPc c tr.length]? = _ at hins
  have hWd : W[i + proPc c tr.length]? = some (.instr ins) :=
    (hW _ hk).trans (by rw [← List.getElem?_eq_getElem hk]; exact hins)
  have hlen : (enter c lbl).prog.length = (enter c).prog.length := enter_length c lbl
  refine addrOf_ne_of_pos hWd (size_pos_of_instr hWd)
    (n := (enter c).prog.length - proPc c tr.length) (by omega) ?_
  rw [show i + proPc c tr.length + ((enter c).prog.length - proPc c tr.length) =
    i + (enter c).prog.length by omega, ← hu, hpc]

/-- **A prologue state before the prologue's end is at one of its instructions**. -/
theorem enter_at [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W]
    {lbl : Kraken.Label} {i : Nat} (hW : CodeAt W i (enter c lbl).prog) {e : Nat}
    {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) {tr : List (MachineState × List Bool)}
    {u : MachineState}
    (hr : Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (enter c).prog.length))
      ⟨t, W.toExecutable.addrOf i⟩ tr u)
    (hne : ¬u.pc = W.toExecutable.addrOf (i + (enter c).prog.length)) :
    ∃ n < (enter c).prog.length, u.pc = W.toExecutable.addrOf (i + n) := by
  obtain ⟨n, hn, hpc, -⟩ := pro_stateAt c Rs hW hroom hcall hr hne
  exact ⟨_, ((geometry c.cfg).proPc_instr defaultProbeLabel hn).1, hpc⟩

/-! ## The signing and the prologue -/

/-- **A raw prefix appended to another**, from the first one's end. -/
theorem Reach.append [PACFunction] {R : SymbolResolver} {X : Executable}
    {stop : MachineState → Prop} {x m : MachineState} {tr₁ tr₂ : List (MachineState × List Bool)}
    {u : MachineState} (h₁ : Reach machine R X stop x tr₁ m) (h₂ : Reach machine R X stop m tr₂ u) :
    Reach machine R X stop x (tr₁ ++ tr₂) u :=
  match h₂ with
  | .refl => by simpa using h₁
  | .step h hns hres => by
    rw [← List.append_assoc]
    exact (Reach.append h₁ h).step hns hres

/-- **The signing and the prologue in a unit** (`lbl` the prologue's probe loop's label), over the
raw machine: from the entry `t`, with room and `AAPCS64.Call`, every raw run is aligned at every
state and stops first at the prologue's end (`headLen` past the entry), in `FrameInv` with the
link-register value `lr` and the arguments. The signing is a determined step (`sign_step1`) to
the signed entry (`Pac.signState`), from which the prologue runs (`enterAt`). -/
theorem headAt [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} {lv : WellFormedLayout (enter c lbl).prog}
    (hsc : CodeAt W i (sign c).prog)
    (hsub : @Sub _ _ (enter c lbl).prog lv.toLayout W _ (i + (sign c).prog.length)) {e : Nat}
    {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) :
    Guarantee machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + headLen c))
      (fun st => SpAligned st.data)
      (fun st => FrameInv c.cfg e R (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) t st.data ∧
        SameArgs t st.data)
      ⟨t, W.toExecutable.addrOf i⟩ := by
  have hi : i + headLen c = i + (sign c).prog.length + (enter c).prog.length := by
    simp [headLen, Nat.add_assoc]
  rw [hi]
  have hE : Guarantee machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (sign c).prog.length + (enter c).prog.length))
      (fun st => SpAligned st.data)
      (fun st => FrameInv c.cfg e R (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) t st.data ∧
        SameArgs t st.data)
      ⟨Pac.signState c.cfg ra t, W.toExecutable.addrOf (i + (sign c).prog.length)⟩ :=
    (enterAt c Rs hsub (t := Pac.signState c.cfg ra t)
    (by rw [Pac.signState_sp]; exact hroom)
    (by rw [Pac.stackNeed_signState]; exact Pac.call_signState hcall)).weaken (fun _ h => h)
    fun _ _ h => ⟨Pac.frameInv_signState.1 h.1, Pac.sameArgs_signState.1 h.2⟩
  cases hp : c.cfg.pacRet with
  | none =>
    have hsl : (sign c).prog.length = 0 := by simp [sign, signFrag, signProg, hp]
    rw [signState_none hp hcall.2.1, hsl] at hE
    rw [hsl]
    simpa using hE
  | some x =>
    have hsl : (sign c).prog.length = 1 := by simp [sign, signFrag, signProg, hp]
    have hsc' : CodeAt W i (signProg c.cfg.pacRet) := hsc
    rw [hp] at hsc'
    have hk : W[i]? = some paciaspInstr := (CodeAt.cons.1 hsc').1
    rw [hsl] at hE ⊢
    let ch : Nat → MachineState := fun n =>
      if n = 0 then ⟨t, W.toExecutable.addrOf i⟩
      else ⟨Pac.signState c.cfg ra t, W.toExecutable.addrOf (i + 1)⟩
    have hch : ∀ n < 1, ¬(ch n).pc = W.toExecutable.addrOf (i + 1 + (enter c).prog.length) ∧
        @step1 _ Rs W.toExecutable (ch n) (· = ch (n + 1)) := by
      intro n hn
      obtain rfl : n = 0 := by omega
      refine ⟨fun h => addrOf_ne_of_pos hk (size_pos_of_instr hk)
        (n := 1 + (enter c).prog.length) (by omega) ?_, ?_⟩
      · rw [← Nat.add_assoc]; exact h.symm
      · have := sign_step1 Rs (cfg := c.cfg) (by rw [hp]; exact hsc') (by simp [hp]) hcall.2.1
        simpa [ch] using this
    refine (Guarantee.chain_then (M := machine) (c := ch) (n := 1) hch hE).weaken (fun st h => ?_)
      fun _ _ h => h
    rcases h with ⟨n, hn, he⟩ | h
    · obtain rfl : n = 0 := by omega
      subst he
      exact hcall.1
    · exact h

/-- **The states of the signing and the prologue**, the ends of raw prefixes from the entry `t` to
the prologue's end: one not there is at one of their addresses (the entry's, before the signing;
or a prologue instruction's, `enter_at`); one there took the signing's and the prologue's run's
steps (`enter_count`); and every one keeps the entry's thread pointer, UNKNOWN bytes and PAuth
state (`enter_states`). -/
theorem head_at [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {lbl : Kraken.Label} {i : Nat} (hsc : CodeAt W i (sign c).prog)
    (hW : CodeAt W (i + (sign c).prog.length) (enter c lbl).prog) {e : Nat}
    {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t) {tr : List (MachineState × List Bool)}
    {u : MachineState}
    (hr : Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + headLen c))
      ⟨t, W.toExecutable.addrOf i⟩ tr u) :
    (¬u.pc = W.toExecutable.addrOf (i + headLen c) →
        ∃ n < headLen c, u.pc = W.toExecutable.addrOf (i + n)) ∧
      (u.pc = W.toExecutable.addrOf (i + headLen c) →
        tr.length = (sign c).prog.length + enterSteps c) ∧
      EnterKeeps t u.data ∧ u.data.pauth = t.pauth := by
  have hi : i + headLen c = i + (sign c).prog.length + (enter c).prog.length := by
    simp [headLen, Nat.add_assoc]
  rcases sign_split Rs hsc hcall.2.1 hr with ⟨hpos, rfl, rfl⟩ | ⟨trS, trV, rfl, hlen, -, hV⟩
  · have hsome : c.cfg.pacRet.isSome := by
      cases hp : c.cfg.pacRet with
      | none => simp [hp, signProg] at hpos
      | some x => rfl
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
    have hsc' : CodeAt W i (signProg c.cfg.pacRet) := hsc
    rw [hx] at hsc'
    have hk : W[i]? = some paciaspInstr := (CodeAt.cons.1 hsc').1
    have hl : 0 < headLen c := by
      simp only [headLen]
      exact Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _)
    refine ⟨fun _ => ⟨0, hl, by simp⟩, fun h => absurd h.symm ?_, ⟨rfl, rfl⟩, rfl⟩
    exact addrOf_ne_of_pos hk (size_pos_of_instr hk) hl
  · rw [hi] at hV
    have hroom' : (geometry c.cfg).N + c.cfg.realignMax + e ≤
        (Pac.signState c.cfg ra t).regs.SP.toBitVec.toNat := by
      rw [Pac.signState_sp]; exact hroom
    have hcall' : AAPCS64.Call (stackNeed c.cfg e (Pac.signState c.cfg ra t)) R
        (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) (Pac.signState c.cfg ra t) := by
      rw [Pac.stackNeed_signState]; exact Pac.call_signState hcall
    obtain ⟨-, -, -, hat⟩ := enter_states c Rs hW hroom' hcall'
      (fun _ h => by rw [enter_length] at h; exact h) hV
    refine ⟨fun hne => ?_, fun he => ?_, ⟨hat.2.2.1, hat.2.2.2.2.1⟩, hat.2.1⟩
    · rw [hi] at hne
      obtain ⟨n, hn, hpc⟩ := enter_at c Rs hW hroom' hcall' hV hne
      exact ⟨(sign c).prog.length + n, by simp only [headLen]; omega,
        by rw [hpc, Nat.add_assoc]⟩
    · rw [hi] at he
      rw [List.length_append, hlen, enter_count c Rs hW hroom' hcall' hV he]
      rfl

/-! ## The epilogue and its return -/

/-- A state of the return's run (`retChain`) before its end is at the return's `n`-th index. -/
theorem retChain_pc {cfg : FrameConfig} {ra : Int64} {X : Executable} {k : Nat}
    {u : MachineData} {n : Nat} (hn : n < (retProg cfg.pacRet).length) :
    (retChain cfg ra X k u n).pc = X.addrOf (k + n) := by
  unfold retChain
  split
  · rename_i h; subst h; rfl
  · rfl

/-- Every instruction of the return (`retProg`) is an instruction. -/
theorem retProg_instr (p : Option PacRet) {k : Nat} (hk : k < (retProg p).length) :
    ∃ ins, (retProg p)[k] = .instr ins := by
  cases p with
  | none =>
    obtain rfl : k = 0 := by simp [retProg] at hk; omega
    exact ⟨_, rfl⟩
  | some x =>
    cases x with
    | adjacent =>
      simp only [retProg, List.length_cons, List.length_nil] at hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> exact ⟨_, rfl⟩
    | combined =>
      obtain rfl : k = 0 := by simp [retProg] at hk; omega
      exact ⟨_, rfl⟩

/-- **An epilogue and its return in a unit, from its run**: the epilogue at index `i` of `W`
(`hsub`), its return (`retProg`) right after, from `s` with the entry's PAuth state (`KeysKept`),
under `PacReady`, given the epilogue's raw-run guarantee to its end (`hL`: aligned, in
`AfterLeave` with the link-register value `lr`, memory unchanged, only its clobbers changed), a
property `P n` of the epilogue's run's states after `n` steps (`hP`), a property `Pd` of the data
after the authentication of its end state (`hPd`; without `pacRet`, of that data itself), and
that no state of the
epilogue's run up to and including its final return instruction (`epiRet`) is the return (`hno`,
`ReturnsOnce`'s epilogue clause): every raw run is aligned, at one of the epilogue's addresses up
to that instruction's until the return (with `P n` at the epilogue's `n`-th, memory as at `s`
past its end, and `Pd` at the return), and stops first at the return, in the data after the
authentication
(`Pac.retState`) of a state `v` in `AfterLeave` with `lr`, memory unchanged and only the
epilogue's clobbers changed. The return is a chain of determined steps (`ret_chain`). `exitRetAt`
(from `FrameInv`) and `exitRetAtD` (from `FrameInvD`) are its instances. -/
theorem exitRetAt_of [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {i : Nat} {lv : WellFormedLayout (leave c).prog}
    (hsub : @Sub _ _ (leave c).prog lv.toLayout W _ i)
    (hk : CodeAt W (i + (leave c).prog.length) (retProg c.cfg.pacRet)) {e : Nat}
    {R' : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (hL0 : Guarantee machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      (fun st => SpAligned st.data)
      (fun st => AfterLeave c.cfg e R' (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) t st.data ∧
        SpAligned st.data ∧ memory st.data = memory s ∧ (leave c).clobbers.Agree s st.data)
      ⟨s, W.toExecutable.addrOf i⟩)
    {P : Nat → MachineState → Prop}
    (hP : ∀ tr u, VerifiedAsm.Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + (leave c).prog.length))
      ⟨s, W.toExecutable.addrOf i⟩ tr u → P tr.length u)
    {Pd : MachineData → Prop}
    (hPd : ∀ m, P (leave c).prog.length m → Pd (Pac.retState c.cfg ra m.data))
    (hkeys : KeysKept c.cfg t s) (hready : PacReady c.cfg t ra)
    (hno : ∀ tr u, VerifiedAsm.Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + epiRet c))
      ⟨s, W.toExecutable.addrOf i⟩ tr u → ¬Returned ra t.regs.SP.toBitVec u) :
    Guarantee machine Rs W.toExecutable (Returned ra t.regs.SP.toBitVec)
      (fun st => SpAligned st.data ∧
        ((∃ n ≤ epiRet c, st.pc = W.toExecutable.addrOf (i + n) ∧
            (n ≤ (leave c).prog.length → P n st) ∧
            ((leave c).prog.length < n → memory st.data = memory s)) ∨
          (Returned ra t.regs.SP.toBitVec st ∧ memory st.data = memory s ∧ Pd st.data)))
      (fun st => Returned ra t.regs.SP.toBitVec st ∧ SpAligned st.data ∧
        ∃ v, AfterLeave c.cfg e R' (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) t v ∧
          memory v = memory s ∧ (leave c).clobbers.Agree s v ∧ st.data = Pac.retState c.cfg ra v)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  generalize hlr : c.cfg.lr t.pauth ra t.regs.SP.toBitVec = lr at hL0 ⊢
  let E := t.regs.SP.toBitVec
  let L := (leave c).prog.length
  let r := (retProg c.cfg.pacRet).length
  let S' : MachineState → Prop := fun st => st.pc = W.toExecutable.addrOf (i + epiRet c)
  have hr1 : 1 ≤ r := by
    show 1 ≤ (retProg c.cfg.pacRet).length
    cases c.cfg.pacRet with
    | none => decide
    | some x => cases x <;> decide
  have hepi : epiRet c = L + (r - 1) := rfl
  have hWl : ∀ k < L, W[i + k]? = (leave c).prog[k]? := fun k hk => by
    rw [hsub.get k hk]
  -- Its prefixes are prefixes up to the final return instruction.
  have hrestop : ∀ tr u, VerifiedAsm.Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + L)) ⟨s, W.toExecutable.addrOf i⟩ tr u →
      VerifiedAsm.Reach machine Rs W.toExecutable S' ⟨s, W.toExecutable.addrOf i⟩ tr u := by
    intro tr u h
    refine h.restop fun p hp => ?_
    obtain ⟨tr', hr', hns⟩ := h.mem_src p hp
    obtain ⟨hle, hpc⟩ := Reach.falls Rs (leave_falls c) hWl (fun _ h => h) rfl hr'
    have hlt : tr'.length < L := by
      rcases Nat.lt_or_eq_of_le hle with h | h
      · exact h
      · exact absurd (by rw [hpc, h]) hns
    obtain ⟨d, hd⟩ : ∃ d, (leave c).prog[tr'.length]? = some d :=
      ⟨_, List.getElem?_eq_getElem hlt⟩
    have hWd : W[i + tr'.length]? = some d := (hWl _ hlt).trans hd
    have hf : fallsB d = true := List.all_eq_true.mp (leave_falls c) d (List.mem_of_getElem? hd)
    intro hS
    refine addrOf_ne_of_pos hWd (size_pos_of_fallsB hWd hf) (n := epiRet c - tr'.length)
      (by omega) ?_
    rw [show i + tr'.length + (epiRet c - tr'.length) = i + epiRet c by omega, ← hpc]
    exact hS.symm
  have hL := hL0.strengthen
    (P := fun st => (∃ n ≤ L, st.pc = W.toExecutable.addrOf (i + n) ∧ P n st ∧
        (st.pc = W.toExecutable.addrOf (i + L) → n = L)) ∧
      ∀ tr' u', VerifiedAsm.Reach machine Rs W.toExecutable S' st tr' u' → ¬Returned ra E u')
    fun tr st hr => ⟨⟨tr.length, (Reach.falls Rs (leave_falls c) hWl (fun _ h => h) rfl hr).1,
        (Reach.falls Rs (leave_falls c) hWl (fun _ h => h) rfl hr).2, hP tr st hr,
        Reach.falls_count Rs (leave_falls c) hWl (fun _ h => h) rfl hr⟩,
      fun tr' u' hr' => hno _ _ (Reach.append (hrestop tr st hr) hr')⟩
  refine (Guarantee.seq hL (S₂ := Returned ra E)
    (J := fun _ st => SpAligned st.data ∧
      ((∃ n ≤ epiRet c, st.pc = W.toExecutable.addrOf (i + n) ∧ (n ≤ L → P n st) ∧
          (L < n → memory st.data = memory s)) ∨
        (Returned ra E st ∧ memory st.data = memory s ∧ Pd st.data)))
    (Q₂ := fun m st => Returned ra E st ∧ SpAligned st.data ∧
      st.data = Pac.retState c.cfg ra m.data)
    ?_ fun st h _ => h.2.2 [] st .refl).weaken ?_ ?_
  · -- The return, from the epilogue's end.
    rintro ⟨v, pc⟩ hm ⟨hsa, ⟨n0, -, -, hPn, hn0⟩, hP⟩ ⟨hal, -, hmem, hag⟩
    simp only at hm
    subst hm
    obtain rfl := hn0 rfl
    have hkv : KeysKept c.cfg t v := fun h => hag.2.2.2.2.2.1.trans (hkeys h)
    have hsp : v.regs.SP = t.regs.SP := UInt64.toBitVec_inj.1 hal.1
    have h30 : v.regs.X30.toBitVec = (c.cfg.lr v.pauth ra v.regs.SP.toBitVec).toBitVec := by
      rw [Pac.lr_congr hkv hsp, hlr]; exact hal.2.2.1
    have hstep := fun n (hn : n < r) => ret_chain Rs hk h30 (Pac.PacReady.congr hready hkv) hn
    let ch := retChain c.cfg ra W.toExecutable (i + L) v
    -- A state of the return before its final instruction is not that instruction's.
    have hnS : ∀ n, n + 1 < r → ¬S' (ch n) := fun n hn hS => by
      have hnr : n < (retProg c.cfg.pacRet).length := by omega
      obtain ⟨ins, hins⟩ := retProg_instr c.cfg.pacRet hnr
      have hWd : W[i + L + n]? = some (.instr ins) := (hk n hnr).trans (by rw [hins])
      refine addrOf_ne_of_pos hWd (size_pos_of_instr hWd) (n := r - 1 - n) (by omega) ?_
      have hpc : (ch n).pc = W.toExecutable.addrOf (i + L + n) := retChain_pc hnr
      rw [show i + L + n + (r - 1 - n) = i + epiRet c by omega, ← hpc]
      exact hS.symm
    have hc : ∀ n < r,
        ¬Returned ra E (ch n) ∧ @step1 _ Rs W.toExecutable (ch n) (· = ch (n + 1)) := by
      intro n hn
      refine ⟨?_, hstep n hn⟩
      obtain ⟨tr', -, hR, -⟩ := VerifiedAsm.Reach.chain_exists (M := machine) (R := Rs)
        (e := W.toExecutable) (stop := S') (c := ch) (n := n)
        fun k hk => ⟨hnS k (by omega), hstep k (by omega)⟩
      exact hP tr' _ hR
    have hend : ch r = ⟨Pac.retState c.cfg ra v, ra⟩ := retChain_end
    have hret : Returned ra E (ch r) := by
      rw [hend]; exact ⟨rfl, by rw [Pac.retState_sp]; exact hal.1⟩
    have hmr : memory (Pac.retState c.cfg ra v) = memory s := by
      rw [Pac.retState_memory]; exact hmem
    have hfin : Guarantee machine Rs W.toExecutable (Returned ra E) (fun st => st = ch r)
        (fun st => st = ch r) (ch r) := Guarantee.at_stop hret rfl rfl
    refine (Guarantee.chain_then (M := machine) (c := ch) (n := r) hc hfin).weaken ?_ ?_
    · rintro st (⟨n, hn, rfl⟩ | rfl)
      · by_cases h0 : n = 0
        · subst h0
          exact ⟨hsa, .inl ⟨L, by omega, rfl, fun _ => hPn, fun h => absurd h (Nat.lt_irrefl _)⟩⟩
        · have hd : (ch n).data = Pac.retState c.cfg ra v := by
            simp only [ch, retChain, h0, ↓reduceIte]
          refine ⟨?_, .inl ⟨L + n, by omega, ?_, fun h => absurd h (by omega), fun _ => ?_⟩⟩
          · show (ch n).data.regs.SP.toBitVec.toNat % 16 = 0
            rw [hd, Pac.retState_sp]; exact hsa
          · rw [retChain_pc hn, Nat.add_assoc]
          · rw [hd]; exact hmr
      · refine ⟨?_, .inr ⟨hret, by rw [hend]; exact hmr, by rw [hend]; exact hPd _ hPn⟩⟩
        rw [hend]
        show (Pac.retState c.cfg ra v).regs.SP.toBitVec.toNat % 16 = 0
        rw [Pac.retState_sp]; exact hsa
    · rintro st - rfl
      refine ⟨hret, ?_, by rw [hend]⟩
      rw [hend]
      show (Pac.retState c.cfg ra v).regs.SP.toBitVec.toNat % 16 = 0
      rw [Pac.retState_sp]; exact hsa
  · intro st h
    rcases h with ⟨hsa, ⟨n, hn, hpc, hPn, -⟩, -⟩ | ⟨m, -, -, h⟩
    · exact ⟨hsa, .inl ⟨n, by omega, hpc, fun _ => hPn, fun h => absurd h (by omega)⟩⟩
    · exact h
  · intro st _ h
    obtain ⟨m, -, ⟨hal, hsa, hmem, hag⟩, hr, hsa', hd⟩ := h
    exact ⟨hr, hsa', m.data, hal, hmem, hag, hd⟩

/-- **An epilogue and its return in a unit**, over the raw machine: `exitRetAt_of`, from `s` in
`FrameInv` with the link-register value `lr` (the epilogue's run: `leaveProgressing`, lifted):
every raw run is aligned, at one of the epilogue's addresses up to its final return
instruction's (`epiRet`) until the return, and stops first at the return, in the data after the
authentication (`Pac.retState`) of a state `v` in `AfterLeave` with `lr`, memory unchanged and
only the epilogue's clobbers changed. -/
theorem exitRetAt [PACFunction] (c : CheckedFrameConfig) (Rs : SymbolResolver) {W : Code}
    [WellFormedLayout W] {i : Nat} {lv : WellFormedLayout (leave c).prog}
    (hsub : @Sub _ _ (leave c).prog lv.toLayout W _ i)
    (hk : CodeAt W (i + (leave c).prog.length) (retProg c.cfg.pacRet)) {e : Nat}
    {R' : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (hs : FrameInv c.cfg e R' (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) t s)
    (hkeys : KeysKept c.cfg t s) (hready : PacReady c.cfg t ra)
    (hno : ∀ tr u, VerifiedAsm.Reach machine Rs W.toExecutable
      (fun st => st.pc = W.toExecutable.addrOf (i + epiRet c))
      ⟨s, W.toExecutable.addrOf i⟩ tr u → ¬Returned ra t.regs.SP.toBitVec u) :
    Guarantee machine Rs W.toExecutable (Returned ra t.regs.SP.toBitVec)
      (fun st => SpAligned st.data ∧
        ((∃ n ≤ epiRet c, st.pc = W.toExecutable.addrOf (i + n)) ∨
          Returned ra t.regs.SP.toBitVec st))
      (fun st => Returned ra t.regs.SP.toBitVec st ∧ SpAligned st.data ∧
        ∃ v, AfterLeave c.cfg e R' (c.cfg.lr t.pauth ra t.regs.SP.toBitVec) t v ∧
          memory v = memory s ∧ (leave c).clobbers.Agree s v ∧ st.data = Pac.retState c.cfg ra v)
      ⟨s, W.toExecutable.addrOf i⟩ :=
  (exitRetAt_of c Rs hsub hk
    (((Progressing.«at» (leaveProgressing c) (by exact leave_closed c)
    (R := Rs) trivial hsub ⟨e, R', _, t⟩ s hs).congrStop (atEnd_sub hsub)).weaken
      (fun _ h => h) fun _ _ ⟨⟨_, hal, hsa, hm⟩, hag⟩ => ⟨hal, hsa, hm, hag⟩)
    (P := fun _ _ => True) (fun _ _ _ => trivial) (Pd := fun _ => True) (fun _ _ => trivial)
    hkeys hready hno).weaken
    (fun _ ⟨hsa, h⟩ => ⟨hsa, h.imp (fun ⟨n, hn, hpc, _⟩ => ⟨n, hn, hpc⟩) And.left⟩)
    fun _ _ h => h

/-! ## `FunctionContractPK` -/

/-- **The function meets its trace-level contract, with what the prologue keeps**
(`FunctionContractPK`, stated in `AArch64Asm.Frame.Trace`), for every checked configuration and
every body. The signing's and the prologue's states keep the entry's thread pointer, UNKNOWN bytes
and PAuth state (`head_at`), so the body premise is asked only from body starts in `EnterKeeps`
and `KeysKept`. As in `function_correct`, `Frame.function` accepting `parts` and `ValidEntry` are
separate premises, unused here, and the body premise's `BodyInvP` and `Jb` pass to the
conclusion's invariant. -/
theorem functionPK_correct [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) :
    FunctionContractPK c parts := by
  intro before fl after _ Rs e R R' ra Q d t name ValidEntry Jb W X E lr base B atExit inBody own
    targets I bodyStop _hsp _hok hlink _hvalid hd hQ hroom hready hro hbody hcall
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  obtain ⟨hpro, hepi⟩ := hro
  have hhead : CodeAt W before.length ((sign c).prog ++ (enter c (probeLabel name)).prog) := by
    have := CodeAt.mid before ((sign c).prog ++ (enter c (probeLabel name)).prog)
      ((bfl ++ (epilogue c).prog) ++ after)
    simpa [W] using this
  obtain ⟨le, hle⟩ := sub_of_eq (W := W) (A := before ++ (sign c).prog)
    (p := (enter c (probeLabel name)).prog) (C := bfl ++ (epilogue c).prog ++ after)
    (by simp [W])
  rw [List.length_append] at hle
  let Inv := FnSegInv c parts W before.length e R R' ra Q t I Jb
  let Post : MachineState → Prop := fun st => Returned ra E st ∧ SpAligned st.data ∧
    AAPCS64.Ret (stackNeed c.cfg e t) R' ra t st.data ∧ Q t st.data ∧ KeysKept c.cfg t st.data
  -- The signing and the prologue, with their states before the end at their addresses and not
  -- the return, and every state keeping the entry's thread pointer, UNKNOWN bytes and PAuth
  -- state (`head_at`).
  have hP := ((headAt c Rs hhead.left hle hroom hcall).strengthen
    (P := fun st => (st.pc ≠ W.toExecutable.addrOf base → ¬Returned ra E st) ∧
      (st.pc ≠ W.toExecutable.addrOf base →
        ∃ n < headLen c, st.pc = W.toExecutable.addrOf (before.length + n)) ∧
      EnterKeeps t st.data ∧ KeysKept c.cfg t st.data)
    fun tr st hr => by
      obtain ⟨h1, -, h3, h4⟩ := head_at c Rs hhead.left hhead.right hroom hcall hr
      exact ⟨hpro tr st hr, h1, h3, fun _ => h4⟩).withPost
  -- The epilogue and its return at each exit.
  have hX : ∀ j ∈ exits c parts, ∀ s, FrameInv c.cfg e R' lr t s → Q t s → KeysKept c.cfg t s →
      Guarantee machine Rs X (Returned ra E) (EpiState c W before.length j ra E) Post
        ⟨s, W.toExecutable.addrOf (base + j)⟩ := by
    intro j hj s hs hq hkk
    obtain ⟨A, C, hW, hA⟩ := exit_split (before := before) (after := after)
      (lbl := probeLabel name) hb hj
    obtain ⟨ll, hll⟩ := sub_of_eq (W := W) (A := A) (p := (leave c).prog)
      (C := retProg c.cfg.pacRet ++ C) hW
    have hk : CodeAt W (A.length + (leave c).prog.length) (retProg c.cfg.pacRet) := by
      have := CodeAt.mid (A ++ (leave c).prog) (retProg c.cfg.pacRet) C
      rw [List.length_append] at this
      show CodeAt (before ++ (((sign c).prog ++ ((enter c (probeLabel name)).prog ++
        (bfl ++ (epilogue c).prog))) ++ after)) _ _
      rw [hW]
      simpa using this
    rw [hA] at hll hk
    refine (exitRetAt c Rs hll hk hs hkk hready (hepi j hj s hs)).weaken (fun st h => h) ?_
    rintro st _ ⟨hr, hsa, v, ⟨hsp, hsaved, -, hm⟩, hmem, hag, hdat⟩
    refine ⟨hr, hsa, ⟨?_, ?_, ?_⟩, ?_, fun h => ?_⟩
    · rw [hdat, Pac.retState_sp]; exact hsp
    · rw [hdat]; exact Pac.savedRegs_retState hsaved
    · rw [hdat, Pac.retState_dmem]; exact hm
    · rw [hdat]
      refine hQ _ _ (Clobbers.agreeOn_of_agree hd (hag.trans Pac.retState_agree)) ?_ hq
      rw [Pac.retState_memory]; exact hmem
    · rw [hdat, Pac.retState_pauth]; exact hag.2.2.2.2.2.1.trans (hkk h)
  -- The body, then the epilogue at its first exit.
  have hBE : ∀ s, FrameInv c.cfg e R lr t s → SameArgs t s → EnterKeeps t s →
      KeysKept c.cfg t s →
      Guarantee machine Rs X (Returned ra E) Inv Post ⟨s, W.toExecutable.addrOf base⟩ := by
    intro s hs ha hk hkk
    refine (Guarantee.seq (hbody s hs ha hk hkk) (S₂ := Returned ra E) (J := fun _ u => Inv u)
      (Q₂ := fun _ u => Post u) ?_ fun _ _ h hr => h (.inr hr)).weaken ?_ ?_
    · rintro ⟨md, pc⟩ - - ⟨⟨⟨j, hj, hpc⟩, -⟩, hs', hq, hkk'⟩
      simp only at hpc
      subst hpc
      exact (hX j hj md hs' hq hkk').weaken
        (fun _ h => .inr (.inr ⟨j, hj, md, hs', hq, hkk', h⟩)) fun _ _ h => h
    · intro u h
      rcases h with ⟨hsa, hI, hJ⟩ | ⟨_, -, -, h⟩
      · exact .inr (.inl ⟨s, hs, ha, hkk, hsa, hI, hJ⟩)
      · exact h
    · intro _ _ h
      obtain ⟨_, -, -, h⟩ := h
      exact h
  refine ⟨?_, ?_⟩
  · refine (Guarantee.seq hP (S₂ := Returned ra E) (J := fun _ u => Inv u)
      (Q₂ := fun _ u => Post u) ?_ fun _ h hn => h.1.2.1 hn).weaken ?_ ?_
    · rintro ⟨md, pc⟩ hpc ⟨⟨-, -, -, hk, hkk⟩, -⟩ ⟨hs, ha⟩
      simp only at hpc
      subst hpc
      exact hBE md hs ha hk hkk
    · intro u h
      rcases h with ⟨⟨hsa, -, hn, hk, hkk⟩, hpost⟩ | ⟨_, -, -, h⟩
      · -- A state at the prologue's end is the body's first.
        by_cases hpc : u.pc = W.toExecutable.addrOf base
        · obtain ⟨hs, ha⟩ := hpost hpc
          obtain ⟨md, pc⟩ := u
          simp only at hpc
          subst hpc
          exact (hBE md hs ha hk hkk).safe.inv [] _ .refl
        · exact .inl ⟨hsa, hn hpc⟩
      · exact h
    · intro _ _ h
      obtain ⟨_, -, -, h⟩ := h
      exact h
  · -- The trace decomposition, with each phase's invariant on its part.
    intro tr u hr
    have hpro : ∀ tr' u',
        VerifiedAsm.Reach machine Rs X (fun st => st.pc = W.toExecutable.addrOf base)
        ⟨t, W.toExecutable.addrOf before.length⟩ tr' u' →
        u'.pc ≠ W.toExecutable.addrOf base → ProState c W before.length u' :=
      fun tr' u' h hne => by
        obtain ⟨⟨hsa, -, hn, -⟩, -⟩ := hP.safe.inv _ _ h
        exact ⟨hsa, hn hne⟩
    have hprosrc : ∀ tr' u', VerifiedAsm.Reach machine Rs X
        (fun st => st.pc = W.toExecutable.addrOf base)
        ⟨t, W.toExecutable.addrOf before.length⟩ tr' u' →
        ∀ p ∈ tr', ProState c W before.length p.1 := fun tr' u' h p hp => by
      obtain ⟨_, hr', hn⟩ := h.mem_src p hp
      exact hpro _ _ hr' hn
    rcases hr.splitFirst (S₁ := fun st => st.pc = W.toExecutable.addrOf base) with
      ⟨h, hne⟩ | ⟨tr₁, ⟨md, pc⟩, tr₂, rfl, h₁, hm, h₂⟩
    · exact .inl ⟨h, hprosrc _ _ h, hpro _ _ h hne, hne⟩
    · simp only at hm
      subst hm
      obtain ⟨hs, ha⟩ := hP.safe.post _ _ h₁ rfl
      obtain ⟨⟨-, -, -, hk, hkk⟩, -⟩ := hP.safe.inv _ _ h₁
      have hB := hbody md hs ha hk hkk
      have hbsrc : ∀ tr' u',
          VerifiedAsm.Reach machine Rs X bodyStop ⟨md, W.toExecutable.addrOf base⟩
          tr' u' → ∀ p ∈ tr', SpAligned p.1.data ∧ I p.1 ∧ Jb md p.1 := fun tr' u' h p hp => by
        obtain ⟨_, hr', -⟩ := h.mem_src p hp
        exact hB.safe.inv _ _ hr'
      refine .inr ⟨tr₁, _, tr₂, rfl, h₁,
        (head_at c Rs hhead.left hhead.right hroom hcall h₁).2.1 rfl,
        hprosrc _ _ h₁, rfl, hs, ha, hkk, ?_⟩
      rcases h₂.splitFirst (S₁ := bodyStop) with ⟨h, hne⟩ | ⟨tr₂', m', tr₃, rfl, h₂', hm', h₃⟩
      · exact .inl ⟨h, hbsrc _ _ h, hB.safe.inv _ _ h, hne⟩
      · obtain ⟨⟨⟨j, hj, hpc⟩, hsp⟩, hs', hq, hkk'⟩ := hB.safe.post _ _ h₂' hm'
        obtain ⟨md', pc'⟩ := m'
        simp only at hpc
        subst hpc
        have hE := hX j hj md' hs' hq hkk'
        refine .inr ⟨tr₂', _, tr₃, rfl, h₂', hbsrc _ _ h₂', hB.safe.inv _ _ h₂', hs', hq, hkk',
          j, hj, rfl, hsp, h₃, fun p hp => ?_, hE.safe.inv _ _ h₃⟩
        obtain ⟨_, hr', -⟩ := h₃.mem_src p hp
        exact hE.safe.inv _ _ hr'

/-- **The function's trace-level contract** (`FunctionContractP`): `functionPK_correct` with a
body premise that does not use what the prologue keeps. -/
theorem functionP_correct [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart) :
    FunctionContractP c parts := by
  intro before fl after _ Rs e R R' ra Q d t name ValidEntry Jb W X E lr base B atExit inBody own
    targets I bodyStop hsp hok hlink hvalid hd hQ hroom hready hro hbody hcall
  exact functionPK_correct c parts before fl after Rs e R R' ra Q d t name ValidEntry Jb
    hsp hok hlink hvalid hd hQ hroom hready hro (fun s hs ha _ hk => hbody s hs ha hk) hcall

/-! ## Returning once -/

/-- **A frame with a positive size moves `sp`**: the body's `sp` is not the entry's. -/
theorem bodySp_ne {cfg : FrameConfig} {E : BitVec 64} (hN : 0 < (geometry cfg).N)
    (hroom : (geometry cfg).N ≤ E.toNat) : (geometry cfg).bodySp E ≠ E := fun h => by
  have h1 := congrArg BitVec.toNat h
  have h2 := cfg.bodyFromE_add (E := E.toNat) (by simpa using hroom)
  have h3 : (geometry cfg).bodySp E = .ofNat 64 (cfg.bodyFromE E.toNat) := rfl
  rw [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := E.isLt; omega)] at h1
  simp only [geometry_N] at hN
  omega

/-- **`autiasp` continues only through `next`**: a failed authentication traps (`pac_fail`),
whatever the state. -/
theorem Nexts.interp_autiasp [PACFunction] [Kraken.Labels] [SymbolResolver]
    {P : MachineState → Prop} {s : MachineData} {q : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (h : ∀ s', Nexts P (next s')) : Nexts P (Directive.interp autiaspInstr s q next jmp) := by
  simp only [autiaspInstr, Emit.ins, Directive.interp, Instr.interp]
  refine Nexts.exec ?_
  simp only [Operation.interp, MachineData.setRegOrZr]
  split
  · exact h _
  · split
    · exact h _
    · exact fun _ _ hr => by cases hr

/-- **`Reach.falls`, for code that falls through or authenticates** (`autiasp`, which continues
only to the next instruction, `Nexts.interp_autiasp`): a raw prefix from the code's first
address, for a stop that holds at its end, is at its `n`-th address after `n` transitions. -/
theorem Reach.fallsA [PACFunction] {W : Code} [WellFormedLayout W] (R : SymbolResolver)
    {p : Code} (hp : ∀ d ∈ p, fallsB d = true ∨ d = autiaspInstr) {i : Nat}
    (hW : ∀ k < p.length, W[i + k]? = p[k]?) {stop : MachineState → Prop}
    (hstop : ∀ st : MachineState, st.pc = W.toExecutable.addrOf (i + p.length) → stop st)
    {x : MachineState} (hx : x.pc = W.toExecutable.addrOf i) {tr u}
    (h : Reach machine R W.toExecutable stop x tr u) :
    tr.length ≤ p.length ∧ u.pc = W.toExecutable.addrOf (i + tr.length) := by
  induction h with
  | refl => exact ⟨Nat.zero_le _, hx⟩
  | @step tr st st' ls _ hns hres ih =>
    obtain ⟨hle, hpc⟩ := ih
    have hlt : tr.length < p.length := by
      rcases Nat.lt_or_eq_of_le hle with h | h
      · exact h
      · exact absurd (hstop st (h ▸ hpc)) hns
    obtain ⟨d, hd⟩ : ∃ d, p[tr.length]? = some d :=
      ⟨_, List.getElem?_eq_getElem hlt⟩
    have hf := hp d (List.mem_of_getElem? hd)
    have hWd : W[i + tr.length]? = some d := (hW _ hlt).trans hd
    have hpos : 0 < (inferInstance : WellFormedLayout W).size (i + tr.length) := by
      rcases hf with hf | rfl
      · exact size_pos_of_fallsB hWd hf
      · exact size_pos_of_instr hWd
    have hst : st = ⟨st.data, W.toExecutable.addrOf (i + tr.length)⟩ := by
      rw [← hpc]
    rw [hst] at hres
    have he := effOf_at R hWd hpos st.data
    change ResolvesTo (effOf _ _ _) ls _ at hres
    rw [he] at hres
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    have hn : ∀ s', Nexts (fun st => st.pc = W.toExecutable.addrOf (i + tr.length + 1))
        ((fun s' => Kraken.Effects.done
          (⟨s', W.toExecutable.addrOf (i + tr.length + 1)⟩ : MachineState)) s') :=
      fun _ => Nexts.done rfl
    have : st'.pc = W.toExecutable.addrOf (i + tr.length + 1) := by
      rcases hf with hf | rfl
      · exact @Nexts.interp_of_fallsB _ W.toExecutable.labels R _ d hf st.data _ _ _ hn ls st' hres
      · exact @Nexts.interp_autiasp _ W.toExecutable.labels R _ st.data _ _ _ hn ls st' hres
    simpa [Nat.add_assoc] using this

/-- **An epilogue's raw runs, up to its final return instruction**: from exit `j` of a function
linked at index `before.length` of `W`, a raw prefix that stops first at the epilogue's final
return instruction (`epiRet`) took at most `epiRet` steps, and is at the address of its step
count. The epilogue, and `autiasp` after it, fall through (`Reach.fallsA`). -/
theorem Reach.epi [PACFunction] (c : CheckedFrameConfig) {parts : List FnPart}
    {before bfl after : Code} {lbl : Kraken.Label}
    [WellFormedLayout (before ++ (((sign c).prog ++ ((enter c lbl).prog ++
      (bfl ++ (epilogue c).prog))) ++ after))] (Rs : SymbolResolver)
    (hb : LinkedAs (bodyProg c parts) bfl) {j : Nat} (hj : j ∈ exits c parts) {s : MachineData}
    {tr : List (MachineState × List Bool)} {u : MachineState}
    (hr : Reach machine Rs (before ++ (((sign c).prog ++ ((enter c lbl).prog ++
        (bfl ++ (epilogue c).prog))) ++ after)).toExecutable
      (fun st => st.pc = (before ++ (((sign c).prog ++ ((enter c lbl).prog ++
        (bfl ++ (epilogue c).prog))) ++ after)).toExecutable.addrOf
          (before.length + headLen c + j + epiRet c))
      ⟨s, (before ++ (((sign c).prog ++ ((enter c lbl).prog ++
        (bfl ++ (epilogue c).prog))) ++ after)).toExecutable.addrOf
          (before.length + headLen c + j)⟩ tr u) :
    tr.length ≤ epiRet c ∧ u.pc = (before ++ (((sign c).prog ++ ((enter c lbl).prog ++
        (bfl ++ (epilogue c).prog))) ++ after)).toExecutable.addrOf
          (before.length + headLen c + j + tr.length) := by
  obtain ⟨A, C, hW, hA⟩ := exit_split (before := before) (after := after) (lbl := lbl) hb hj
    -- The epilogue up to its final return instruction: `leave`, and `autiasp` when adjacent.
  have hcp : CodeAt (before ++ (((sign c).prog ++ ((enter c lbl).prog ++
      (bfl ++ (epilogue c).prog))) ++ after)) A.length
      ((leave c).prog ++ (retProg c.cfg.pacRet).dropLast) := by
    have h1 : CodeAt (before ++ (((sign c).prog ++ ((enter c lbl).prog ++
        (bfl ++ (epilogue c).prog))) ++ after)) A.length
        ((leave c).prog ++ retProg c.cfg.pacRet) := by
      rw [hW, ← List.append_assoc (leave c).prog]
      exact CodeAt.mid A _ C
    have h2 : (leave c).prog ++ retProg c.cfg.pacRet =
        ((leave c).prog ++ (retProg c.cfg.pacRet).dropLast) ++
          (retProg c.cfg.pacRet).drop ((retProg c.cfg.pacRet).length - 1) := by
      rw [List.append_assoc, List.dropLast_eq_take, List.take_append_drop]
    rw [h2] at h1
    exact h1.left
  rw [hA] at hcp
  have hfalls : ∀ d ∈ (leave c).prog ++ (retProg c.cfg.pacRet).dropLast,
      fallsB d = true ∨ d = autiaspInstr := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact .inl (List.all_eq_true.mp (leave_falls c) d hd)
    · cases hp : c.cfg.pacRet with
      | none => rw [hp] at hd; simp [retProg] at hd
      | some x =>
        cases x with
        | adjacent => rw [hp] at hd; simp [retProg] at hd; exact .inr hd
        | combined => rw [hp] at hd; simp [retProg] at hd
  have hplen : ((leave c).prog ++ (retProg c.cfg.pacRet).dropLast).length = epiRet c := by
    simp [epiRet]
  obtain ⟨hlen, hpc⟩ := Reach.fallsA Rs hfalls
    (fun k hk => (hcp k hk).trans (List.getElem?_eq_getElem hk).symm)
    (fun _ h => by rw [hplen] at h; exact h) rfl hr
  rw [hplen] at hlen
  exact ⟨hlen, hpc⟩

/-- **The activation returns once, from the code's addresses** (`ReturnsOnce`, a premise of
`FunctionContractP`), for a frame with a positive size (`N`, so the body's `sp` is not the
entry's) when the return address `ra` is none of the signing's and the prologue's addresses
(`headLen`) and none of an epilogue's past its first, up to its final return instruction's
(`epiRet`). The two phases are covered separately. The prologue's states come from its run
(`head_at`, from the entry `t` with room and `AAPCS64.Call`): each is the entry or at one of the
prologue's instructions, the probe loop's repeatedly, one per iteration (a prologue whose body
area `A_b` is 64 KiB or more loops, so it does not fall through; the cutoff is on `A_b`, not on
the whole descent). The epilogue, and `autiasp` after it, fall through (`Reach.fallsA`), so each
of its states is at one of its addresses, the next after each transition; its first state, at
an exit with `sp` at the body's, is not the return whatever its address. So `ra` may be an exit's
address: a recursive call `bl f` right before an epilogue. -/
theorem ReturnsOnce.of_frame [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart)
    {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))] (Rs : SymbolResolver)
    (e : Nat) (R' : Mem 64 → Prop) (ra : Int64) (t : MachineData) {name : String}
    {R : Mem 64 → Prop}
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t)
    (hlink : LinkedAs (fnProg c name parts) fl) (hN : 0 < (geometry c.cfg).N)
    (hpro : ∀ n < headLen c,
      ra ≠ (before ++ (fl ++ after)).toExecutable.addrOf (before.length + n))
    (hepi : ∀ j ∈ exits c parts, ∀ n, 0 < n → n ≤ epiRet c →
      ra ≠ (before ++ (fl ++ after)).toExecutable.addrOf (before.length + headLen c + j + n)) :
    ReturnsOnce c parts (before ++ (fl ++ after)) before.length Rs
      (before ++ (fl ++ after)).toExecutable e R' ra t := by
  obtain ⟨bfl, rfl, hb⟩ := fnProg_linked hlink
  have hhead : CodeAt (before ++ (((sign c).prog ++ ((enter c (probeLabel name)).prog ++
      (bfl ++ (epilogue c).prog))) ++ after)) before.length
      ((sign c).prog ++ (enter c (probeLabel name)).prog) := by
    have := CodeAt.mid before ((sign c).prog ++ (enter c (probeLabel name)).prog)
      ((bfl ++ (epilogue c).prog) ++ after)
    simpa using this
  refine ⟨fun tr u hr hne hret => ?_, fun j hj s hs tr u hr hret => ?_⟩
  · obtain ⟨n, hn, hpc⟩ := (head_at c Rs hhead.left hhead.right hroom hcall hr).1 hne
    exact hpro _ hn (hret.1.symm.trans hpc)
  · obtain ⟨hlen, hpc⟩ := Reach.epi c Rs hb hj hr
    rcases Nat.eq_zero_or_pos tr.length with h0 | hpos
    · -- The epilogue's first state is at the body's `sp`.
      obtain rfl := List.length_eq_zero_iff.mp h0
      obtain rfl := hr.nil_eq
      exact bodySp_ne hN (Nat.le_trans (by omega) hs.2.1) (hs.2.2.1.symm.trans hret.2)
    · exact hepi j hj _ hpos hlen (hret.1.symm.trans hpc)

/-! ## Callees -/

/-- **A callee's contract from a guarantee to its return**: a raw-run guarantee from each entry
to the first `Returned ret B` state, under which no state before it is an enclosing `Stop` state
(`hStop`), is the callee's `CalleeContractP` for that `Stop` (`Guarantee.stopOr`). A function's
`FunctionContractP` is such a guarantee, with `ra := ret`, `E := B`. Like `CalleeContractP`, it is
total over `Called` entries: a function's guarantee holds from every entry in `AAPCS64.Call`. -/
theorem CalleeContractP.of_guarantee [PACFunction] {Rs : SymbolResolver} {X : Executable}
    {a ret : Int64} {B : BitVec 64} {e : Nat}
    {args : List UInt8} {Rc Rc' : Mem 64 → Prop} {Stop Keep Own : MachineState → Prop}
    {Reach : MachineData → MachineData → Prop} {Pre : MachineData → Prop}
    {Mres : MachineData → MachineData → Prop}
    (h : ∀ s, Pre s → ∀ t', Called a ret s ⟨t', a⟩ → Reach s t' →
      AAPCS64.Call e (Eq (args.At t'.regs.SP.toBitVec) ⋆ Rc) ret t' →
      Guarantee machine Rs X (Returned ret B)
        (fun u => Keep u ∧ StaysOut Own ret B u ∧ SpAligned u.data)
        (fun st => Returned ret B st ∧ SpAligned st.data ∧
          AAPCS64.Ret e (Owned args.length t'.regs.SP.toBitVec ⋆ Rc') ret t' st.data ∧
          Mres t' st.data)
        ⟨t', a⟩)
    (hStop : ∀ s, Pre s → ∀ t', Called a ret s ⟨t', a⟩ → Reach s t' →
      AAPCS64.Call e (Eq (args.At t'.regs.SP.toBitVec) ⋆ Rc) ret t' →
      ∀ tr u, VerifiedAsm.Reach machine Rs X (Returned ret B) ⟨t', a⟩ tr u →
        ¬Returned ret B u → ¬Stop u) :
    CalleeContractP Rs X a ret B e args Rc Rc' Stop Keep Own Reach Pre Mres :=
  fun s hs t' hc hr ha => (h s hs t' hc hr ha).stopOr (hStop s hs t' hc hr ha)

end AArch64Asm.Frame
