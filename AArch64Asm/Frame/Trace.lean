/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Spec
public import AArch64Asm.Effect
public import VerifiedAsm.Segments

/-!
# The trace-level frame contracts

Milestone 20, step 20.14b: the frame contracts of `AArch64Asm.Frame.Spec` (decision 29's
`CalleeContract`, `EntersValidCallee`, `BodyInv`, `CallRule`, `FunctionContract`) restated over
raw runs (`VerifiedAsm.Guarantee`, 20.14a), so that a body, a callee or a veneer may retry
(`Progressing`): its contract is safety at every finite prefix and liveness under the rely
`FinFail` of the invocation's whole run, not a total derivation. `#148`'s statements are
unchanged; these sit beside them, and the `toP` adapters (`AArch64Asm.Frame.Proof.CallP`) turn
each total contract into its trace-level form.

Every contract is a `Guarantee machine X stop inv post x` over the raw AArch64 machine, with
`SpAligned` in its invariant, which replaces `alignedStep`'s guard (an aligned run checks `sp`
at every step's source).

* **Callees.** `CalleeContractP`: from every entry a call reaches, every raw prefix up to the
  first return or enclosing stop (`Returned ret B ∨ Stop`) keeps `Keep`, stays out of the
  caller's own states and is aligned at every state; the first stop is a return with
  `AAPCS64.RetArgs`; every run whose segment passes finitely many failures returns. `Keep` is a
  state predicate (#148's is on data), so a caller can pass an obligation of its own caller on.
  `EntersValidCalleeP` and `BodyInvP`: `EntersValidCallee` and `BodyInv` with the callee's run a
  guarantee.
* **Calls.** `CallRuleP`: the call rule from the call site to the enclosing run's `Stop`, with
  the routing (the call sequence and its veneer: `CallSegInv`), the callee (`CalleeSegInv`) and a
  **continuation premise** from every state the call returns to, taken or skipped (`CallBack`).
  Its conclusion is a guarantee whose invariant says which phase a state is in, and the call's
  trace decomposition (`CallTrace`): every prefix is a routing prefix, or splits at the routing's
  **first** end (the callee's entry or the skipped call's continuation), and a taken call's part
  splits again at the callee's **first** `Halt`, if any; unfinished calls are prefixes of the
  callee with no `Halt` state.
* **Functions.** `ReturnsOnce`: no prologue state before its end, and no epilogue state up to and
  including its `ret`, is the activation's return; with the body's stop that is "no state before
  the activation's own `ret` is at `ra` with the entry `sp`". `FunctionContractP`: the function
  from its entry to the first `Returned ra E`, with the activation's segment invariant
  (`FnSegInv`) and its trace decomposition (`FnSegments`: every prefix splits at the prologue's
  first end and at the body's first exit, with each phase's invariant on its part), so a
  stronger invariant proved of one phase later applies to that phase's part of every trace
  without a change of statement.

Every part of a trace is fixed by the indices of first boundary events, never by a state predicate
that a neighbouring part's states also meet.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open VerifiedAsm
open AArch64Asm.Link

@[expose] public section

namespace AArch64Asm.Frame

/-! ## Callees -/

/-- **The callee's trace-level contract at a call**: `CalleeContract`, with its unconditional
`Always` replaced by a raw-run guarantee. From every call-site state `s` in `Pre` and every
entry `t'` the call reaches at `a` (`Called`, narrowed by `Reach`) in `AAPCS64.CallArgs`, every
raw prefix up to the first return or enclosing stop (`Returned ret B ∨ Stop`) has no rejection
and keeps `Keep`, stays out of the caller's own states `Own` at `B` (`StaysOut`) and has `sp`
aligned **at every state**; its first stop is a return, aligned, with `AAPCS64.RetArgs` and the
result facts `Mres t'`; and every run from `t'` whose segment passes finitely many `false`
labels reaches it. `Keep` is a predicate of the whole state. -/
def CalleeContractP (X : Executable) (a ret : Int64) (B : BitVec 64) (e : Nat) (args : List UInt8)
    (Rc Rc' : Mem 64 → Prop) (Stop Keep Own : MachineState → Prop)
    (Reach : MachineData → MachineData → Prop) (Pre : MachineData → Prop)
    (Mres : MachineData → MachineData → Prop) : Prop :=
  ∀ s, Pre s → ∀ t', Called a ret s ⟨t', a⟩ → Reach s t' → AAPCS64.CallArgs e args Rc ret t' →
    Guarantee machine X (fun st => Returned ret B st ∨ Stop st)
      (fun u => Keep u ∧ StaysOut Own ret B u ∧ SpAligned u.data)
      (fun st => Returned ret B st ∧ SpAligned st.data ∧
        AAPCS64.RetArgs e args Rc' ret t' st.data ∧ Mres t' st.data)
      ⟨t', a⟩

/-- **The call at `st` enters a valid callee, at trace level**: `EntersValidCallee`, with the run
from the entry `t'` a raw-run guarantee to the first return to `x30` at `B`, keeping `Cells`,
staying out of the caller's own states and aligned at every state, with `ReturnsFrom` there.
The call's own step stays `alignedStep`: a `bl` or `blr` makes no labelled choice. -/
def EntersValidCalleeP (X : Executable) (B : BitVec 64) (ValidEntry : Int64 → Prop)
    (Cells : MachineData → Prop) (Own : Int64 → MachineState → Prop) (st : MachineState) : Prop :=
  alignedStep X st fun t' =>
    ValidEntry t'.pc ∧ t'.pc ≠ t'.data.regs.X30.toInt64 ∧
      Guarantee machine X (Returned t'.data.regs.X30.toInt64 B)
        (fun u => Cells u.data ∧
          StaysOut (Own t'.data.regs.X30.toInt64) t'.data.regs.X30.toInt64 B u ∧
          SpAligned u.data)
        (ReturnsFrom t' B) t'

/-- **The body's invariant at a state of this activation, at trace level**: `BodyInv`, with
`EntersValidCalleeP` for a call there. -/
def BodyInvP (cfg : FrameConfig) (ra : Int64) (t : MachineData) (X : Executable)
    (InBody : Int64 → Prop) (Own : MachineData → Int64 → MachineState → Prop)
    (ValidEntry : Int64 → Prop) (Targets : Int64 → Int64 → Prop) (st : MachineState) : Prop :=
  let B := (geometry cfg).bodySp t.regs.SP.toBitVec
  InBody st.pc → st.data.regs.SP.toBitVec = B →
    UnwindOk cfg ra t st.data ∧
      (CallAt X st → EntersValidCalleeP X B ValidEntry (UnwindCells cfg ra t) (Own st.data) st) ∧
      (BrAt X st → alignedStep X st fun t' => Targets st.pc t'.pc)

/-! ## Calls -/

/-- **A state of a call's routing** (the call sequence and its veneer, up to the callee's entry or
the skipped call's continuation), from the call-site state `s`: aligned, the caller's unwind
cells, the inherited obligation `K`, and in none of the caller's own states at `B` but the
return and the call sequence's own (`CallStaysOut`). -/
def CallSegInv (cfg : FrameConfig) (ra : Int64) (t : MachineData) (K Own : MachineState → Prop)
    (cm : CodeModel) (nullable : Bool) (P a slot ret : Int64) (B : BitVec 64) (s : MachineData)
    (u : MachineState) : Prop :=
  SpAligned u.data ∧ UnwindCells cfg ra t u.data ∧ K u ∧
    CallStaysOut Own cm nullable P a slot ret B s u

/-- **A state of a callee's run** for a call to `ret`: aligned, the caller's unwind cells, the
inherited obligation `K`, and in none of the caller's own states at `B` but the return
(`StaysOut`: stronger than `CallStaysOut`). -/
def CalleeSegInv (cfg : FrameConfig) (ra : Int64) (t : MachineData) (K Own : MachineState → Prop)
    (ret : Int64) (B : BitVec 64) (u : MachineState) : Prop :=
  SpAligned u.data ∧ UnwindCells cfg ra t u.data ∧ K u ∧ StaysOut Own ret B u

/-- **The state a skipped call continues in**: the call site's, with `x16` cleared, at `ret`. -/
abbrev skipState (s : MachineData) (ret : Int64) : MachineState :=
  ⟨{ s with regs := s.regs.setXReg .X16 0 }, ret⟩

/-- **Where the routing ends**: the skipped call's continuation, or the callee's entry the call
reaches (`Called`, with `Reach`). -/
def CallEntry (skipped : Prop) (a ret : Int64) (Reach : MachineData → MachineData → Prop)
    (s : MachineData) (m : MachineState) : Prop :=
  (skipped → m = skipState s ret) ∧ (¬skipped → Called a ret s m ∧ Reach s m.data)

/-- **A state the call returns to**: with the inherited obligation `K`, the skipped call's
continuation, or a taken call's first return to `ret` at `B`, aligned, back in `FrameInvS`
with the body area's contents `Owned out base ⋆ L'` and the rest `R'`, with the result facts
`Mres` of the entry the call reached. -/
def CallBack (skipped : Prop) (K : MachineState → Prop) (a ret : Int64) (B : BitVec 64)
    (Reach : MachineData → MachineData → Prop) (Mres : MachineData → MachineData → Prop)
    (F : MachineData → Prop) (s : MachineData) (m : MachineState) : Prop :=
  K m ∧ (skipped → m = skipState s ret) ∧
    (¬skipped → Returned ret B m ∧ SpAligned m.data ∧ F m.data ∧
      ∃ t', Called a ret s t' ∧ Reach s t'.data ∧ Mres t'.data m.data)

/-- **A call's trace**, from the call-site state `s` at `P`, under the enclosing run's stop
`Stop`, with `Halt = Returned ret B ∨ Stop` the callee's boundary. Each part is fixed by the trace,
at the **first** state of its boundary, not by a state predicate a neighbouring part's states also
meet (a callee's states are `CallSegInv` too). Every raw prefix is
* a **routing** prefix strictly before the routing's end: every state in `CallSegInv`, none an
  `Entry` (the callee's entry or the skipped call's continuation) or a `Halt` state; or
* a routing prefix to its **first** `Entry` state `m`, then
  * a skipped call's continuation from `m`, or
  * an **unfinished call**: a prefix of the callee's run from its entry `m`, every state in
    `CalleeSegInv` and none a `Halt` state; or
  * the callee's run to its **first** `Halt` state `m'`, a return (`CallBack`), then the
    continuation from `m'`. -/
def CallTrace (X : Executable) (Stop : MachineState → Prop) (skipped : Prop)
    (Seg Callee Entry Back : MachineState → Prop) (Halt : MachineState → Prop)
    (x : MachineState) : Prop :=
  ∀ tr u, VerifiedAsm.Reach machine X Stop x tr u →
    ((∀ p ∈ tr, Seg p.1 ∧ ¬Halt p.1 ∧ ¬Entry p.1) ∧ Seg u ∧ ¬Halt u ∧ ¬Entry u) ∨
    ∃ tr₁ m tr₂, tr = tr₁ ++ tr₂ ∧ VerifiedAsm.Reach machine X Stop x tr₁ m ∧
      (∀ p ∈ tr₁, Seg p.1 ∧ ¬Halt p.1 ∧ ¬Entry p.1) ∧ Seg m ∧ Entry m ∧
      ((skipped ∧ VerifiedAsm.Reach machine X Stop m tr₂ u) ∨
       (¬skipped ∧ VerifiedAsm.Reach machine X Halt m tr₂ u ∧
          (∀ p ∈ tr₂, Callee p.1 ∧ ¬Halt p.1) ∧ Callee u ∧ ¬Halt u) ∨
       (¬skipped ∧ ∃ tr₂' m' tr₃, tr₂ = tr₂' ++ tr₃ ∧ VerifiedAsm.Reach machine X Halt m tr₂' m' ∧
          (∀ p ∈ tr₂', Callee p.1 ∧ ¬Halt p.1) ∧ Callee m' ∧ Halt m' ∧ Back m' ∧
          VerifiedAsm.Reach machine X Stop m' tr₃ u))

/-- **The call rule, at trace level** (proved for every frame with a record: `callRuleP_correct`,
in `AArch64Asm.Frame.Proof.CallP`): `CallRule`'s call, from a frame of configuration `cfg`
entered in `t`, as a raw-run guarantee from the call site to the enclosing run's stop `Stop`.
The premises are `CallRule`'s, with:
* **the inherited obligation `K`** (a state predicate: say, an outer caller's `StaysOut`), which
  holds at the call sequence's own states and the skipped call's continuation, and which the
  callee keeps with the caller's unwind cells (its `Keep`) and the veneer avoids breaking;
* **the boundary on the states routing reaches**: `Stop` holds at none of the call sequence's
  own states (`CallSeqState`), and the veneer and the callee avoid the whole `Halt`;
* **the callee's trace-level contract** (`CalleeContractP`), unless the call is skipped;
* **the continuation**: from every state the call returns to (`CallBack`: the skipped call's
  continuation, or a taken call's first return, with `K`, `FrameInvS` back and the entry's
  result facts), a raw-run guarantee to `Stop`, with invariant `Jk s m` and postcondition
  `Qk s m`.

The conclusion, from every call-site state `s` in `Pre`: a raw-run guarantee to `Stop` whose
states are the routing's (`CallSegInv`, not `Halt`), the callee's (`CalleeSegInv`, not `Halt`)
or the continuation's (`Jk` from a return `m`), whose first stop satisfies `Qk` from a return;
and the call's trace decomposition (`CallTrace`). -/
def CallRuleP (cfg : FrameConfig) : Prop :=
  ∀ (cm : CodeModel) (nullable : Bool) (sym skip : Kraken.Label) (off : Int64)
    (before rest : Code) [WellFormedLayout (callUnit before cm nullable sym skip off rest)]
    (M : LinkModel) (null : Kraken.Label → Bool) (a slot : Int64)
    (T : Kraken.Label → Int → Int → Option Int)
    (e : Nat) (args : List UInt8) (L L' R₀ R₀' : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (Stop Own K : MachineState → Prop) (Pre : MachineData → Prop)
    (Mres : MachineData → MachineData → Prop)
    (Jk Qk : MachineData → MachineState → MachineState → Prop),
    let U := callUnit before cm nullable sym skip off rest
    let X := Executable.withResolver U.toExecutable M.resolver
    let P := U.toExecutable.addrOf before.length
    let ret := P + callBytes cm nullable
    let acc := CodeModel.callAccess cm nullable
    let g := geometry cfg
    let E := t.regs.SP.toBitVec
    let B := g.bodySp E
    let base := g.bodyAddr E
    let outRest := Owned (g.out - args.length) (base + .ofNat 64 args.length)
    let R := LinkModel.CallReady acc slot a R₀
    let R' := LinkModel.CallReady acc slot a R₀'
    let Fr := FrameParts cfg ra t
    let S := Args args base ⋆ outRest ⋆ L
    let skipped := nullable = true ∧ a = 0
    let Halt : MachineState → Prop := fun st => Returned ret B st ∨ Stop st
    let Reach : MachineData → MachineData → Prop := fun s t' =>
      acc = .gotCall → t'.regs.X16 = a.toUInt64 ∧ t'.regs.X17 = s.regs.X17 ∧ t'.status = s.status
    let Keep : MachineState → Prop := fun u => UnwindCells cfg ra t u.data ∧ K u
    let Back := CallBack skipped K a ret B Reach Mres
      (FrameInvS cfg e (Owned g.out base ⋆ L') R' ra t)
    cfg.record = true → args.length ≤ g.out →
    (∀ s, Pre s → FrameInvS cfg e S R ra t s) →
    (∀ s, Pre s → ∀ u, CallSeqState cm nullable P a slot s u → K u) →
    (skipped → ∀ s, Pre s → K (skipState s ret)) →
    A64Layout U → null sym = nullable → M.addrValue null sym = some a →
    (¬skipped → a.toBitVec.toNat % 4 = 0) →
    (¬skipped → a ≠ ret) →
    (∀ s, Pre s → ∀ u, CallSeqState cm nullable P a slot s u → ¬Stop u) →
    (acc = .branch → M.Call26At null T P sym off ∧
      AlignedVeneerAvoiding X (P + off) a (fun st => Halt st ∨ ¬Keep st ∨
          (st.data.regs.SP.toBitVec = B ∧ Own st))
        (fun s' => ∃ s, Pre s ∧ s' = { s with regs := s.regs.setXReg .X30 ret.toUInt64 })) →
    (acc = .gotCall → M.got sym = some slot) →
    (¬skipped →
      CalleeContractP X a ret B e args (Fr ⋆ g.LocalArea E L ⋆ outRest ⋆ R)
        (Fr ⋆ g.LocalArea E L' ⋆ outRest ⋆ R') Stop Keep Own Reach Pre Mres) →
    (∀ s, Pre s → ∀ m, Back s m → Guarantee machine X Stop (Jk s m) (Qk s m) m) →
    ∀ s, Pre s →
      Guarantee machine X Stop
        (fun u => (CallSegInv cfg ra t K Own cm nullable P a slot ret B s u ∧ ¬Halt u) ∨
          (¬skipped ∧ CalleeSegInv cfg ra t K Own ret B u ∧ ¬Halt u) ∨
          ∃ m, Back s m ∧ Jk s m u)
        (fun st => ∃ m, Back s m ∧ Qk s m st)
        ⟨s, P⟩ ∧
      CallTrace X Stop skipped (CallSegInv cfg ra t K Own cm nullable P a slot ret B s)
        (CalleeSegInv cfg ra t K Own ret B) (CallEntry skipped a ret Reach s) (Back s) Halt
        ⟨s, P⟩

/-! ## Functions -/

/-- **The activation returns once** (a premise of `FunctionContractP`), for a function at index
`start` of `W`, entered in `t` with return address `ra`: with `E` the entry `sp`, no state of the
prologue's run from the entry before its end is `Returned ra E`; and from every state in
`FrameInv … R'` at an exit `j`, no state of the epilogue's run up to and including its `ret` is.
Each clause is about one phase's raw prefixes alone.
`ReturnsOnce.of_frame` discharges it for a frame with a positive frame size when `ra` is
neither a prologue address nor an epilogue address past the epilogue's first (so
`bl f; <epilogue>` is covered). -/
def ReturnsOnce (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Layout W]
    (start : Nat) (X : Executable) (e : Nat) (R' : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) : Prop :=
  let base := start + (enter c).prog.length
  let E := t.regs.SP.toBitVec
  (∀ tr u, VerifiedAsm.Reach machine X (fun st => st.pc = W.toExecutable.addrOf base)
      ⟨t, W.toExecutable.addrOf start⟩ tr u →
    u.pc ≠ W.toExecutable.addrOf base → ¬Returned ra E u) ∧
  (∀ j ∈ exits c parts, ∀ s, FrameInv c.cfg e R' ra t s →
    ∀ tr u, VerifiedAsm.Reach machine X
        (fun st => st.pc = W.toExecutable.addrOf (base + j + (leave c).prog.length))
        ⟨s, W.toExecutable.addrOf (base + j)⟩ tr u → ¬Returned ra E u)

/-- **A state of the prologue**, strictly before its end: aligned, at one of its addresses. -/
def ProState (c : CheckedFrameConfig) (W : Code) [Layout W] (start : Nat) (u : MachineState) :
    Prop :=
  SpAligned u.data ∧ ∃ n < (enter c).prog.length, u.pc = W.toExecutable.addrOf (start + n)

/-- **A state of the epilogue at exit `j`**, up to the return: aligned, at one of its addresses or
its `ret`'s, or the return. -/
def EpiState (c : CheckedFrameConfig) (W : Code) [Layout W] (start j : Nat) (ra : Int64)
    (E : BitVec 64) (u : MachineState) : Prop :=
  SpAligned u.data ∧
    ((∃ n ≤ (leave c).prog.length,
        u.pc = W.toExecutable.addrOf (start + (enter c).prog.length + j + n)) ∨
      Returned ra E u)

/-- **The activation's invariant, by phase**, for a function at index `start` of `W` entered in
`t`: one of
* **the prologue**, strictly before its end (`ProState`);
* **the body**, from a start `s` in `FrameInv` with the arguments: aligned, `BodyInvP` (`I`) and
  the body prover's own `Jb s`;
* **an epilogue** `j`, from a first exit `s` in `FrameInv … R'` with `Q` (`EpiState`).

A state at the prologue's end is not a prologue state, so it is the body's (or an epilogue's).
This is the pointwise form; `FnSegments` says which part of a trace each phase covers. -/
def FnSegInv (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Layout W] (start : Nat)
    (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64) (Q : MachineData → MachineData → Prop)
    (t : MachineData) (I : MachineState → Prop) (Jb : MachineData → MachineState → Prop)
    (u : MachineState) : Prop :=
  ProState c W start u ∨
    (∃ s, FrameInv c.cfg e R ra t s ∧ SameArgs t s ∧ SpAligned u.data ∧ I u ∧ Jb s u) ∨
    (∃ j ∈ exits c parts, ∃ s, FrameInv c.cfg e R' ra t s ∧ Q t s ∧
      EpiState c W start j ra t.regs.SP.toBitVec u)

/-- **The activation's trace decomposition**, for a function at index `start` of `W` entered in
`t`, with each phase's invariant on its own part of the trace. Every raw prefix from the entry up
to the return `Returned ra E` is
* a **prologue** prefix strictly before the prologue's end, every state a `ProState`; or
* a prologue prefix to its **first** end `m` (in `FrameInv` with the arguments), then
  * an **unfinished body** prefix from `m`, before the body's first stop, every state aligned,
    in `I` and in `Jb m`; or
  * the body's prefix to its **first** stop `m'`, an exit `j` (`atExit`, in `FrameInv … R'` with
    `Q`), every state aligned, in `I` and in `Jb m`, then an **epilogue** prefix from `m'`, every
    state an `EpiState` of `j`.

The split points are first stops, so the trace fixes them, not the pc: a body state at the
prologue's end (a loop back to the body's first address) is in the body's part. -/
def FnSegments (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Layout W]
    (start : Nat) (X : Executable) (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (t : MachineData) (I : MachineState → Prop)
    (Jb : MachineData → MachineState → Prop) : Prop :=
  let base := start + (enter c).prog.length
  let E := t.regs.SP.toBitVec
  let atExit : MachineState → Prop := fun st =>
    (∃ j ∈ exits c parts, st.pc = W.toExecutable.addrOf (base + j)) ∧
      st.data.regs.SP.toBitVec = (geometry c.cfg).bodySp E
  let proEnd : MachineState → Prop := fun st => st.pc = W.toExecutable.addrOf base
  let bodyStop : MachineState → Prop := fun st => atExit st ∨ Returned ra E st
  let Body : MachineData → MachineState → Prop := fun s u => SpAligned u.data ∧ I u ∧ Jb s u
  ∀ tr u, VerifiedAsm.Reach machine X (Returned ra E) ⟨t, W.toExecutable.addrOf start⟩ tr u →
    (VerifiedAsm.Reach machine X proEnd ⟨t, W.toExecutable.addrOf start⟩ tr u ∧
      (∀ p ∈ tr, ProState c W start p.1) ∧ ProState c W start u ∧ ¬proEnd u) ∨
    ∃ tr₁ m tr₂, tr = tr₁ ++ tr₂ ∧
      VerifiedAsm.Reach machine X proEnd ⟨t, W.toExecutable.addrOf start⟩ tr₁ m ∧
      (∀ p ∈ tr₁, ProState c W start p.1) ∧ proEnd m ∧
      FrameInv c.cfg e R ra t m.data ∧ SameArgs t m.data ∧
      ((VerifiedAsm.Reach machine X bodyStop m tr₂ u ∧ (∀ p ∈ tr₂, Body m.data p.1) ∧
          Body m.data u ∧ ¬bodyStop u) ∨
        ∃ tr₂' m' tr₃, tr₂ = tr₂' ++ tr₃ ∧ VerifiedAsm.Reach machine X bodyStop m tr₂' m' ∧
          (∀ p ∈ tr₂', Body m.data p.1) ∧ Body m.data m' ∧
          FrameInv c.cfg e R' ra t m'.data ∧ Q t m'.data ∧
          ∃ j ∈ exits c parts, m'.pc = W.toExecutable.addrOf (base + j) ∧
            m'.data.regs.SP.toBitVec = (geometry c.cfg).bodySp E ∧
            VerifiedAsm.Reach machine X (Returned ra E) m' tr₃ u ∧
            (∀ p ∈ tr₃, EpiState c W start j ra E p.1) ∧ EpiState c W start j ra E u)

/-- **The function's trace-level contract** (proved for every frame and body:
`functionP_correct`, in `AArch64Asm.Frame.Proof.FunctionP`): `FunctionContract`, over raw runs.
The premises are `FunctionContract`'s, with
* **`ReturnsOnce`** (`ReturnsOnce.of_frame` discharges it from the code's addresses);
* **the body premise** a raw-run guarantee from every body start in `FrameInv` with the
  arguments, to its first exit with `sp = B` (`atExit`) **or the activation's return**
  (`bodyStop`; its postcondition says the first is an exit, so a body's calls are proved with
  `CallRuleP`'s `Stop` at least `bodyStop`), in `FrameInv … R'` with `Q`, aligned, `BodyInvP`
  and the prover's own `Jb s` at every state.

The conclusion, from `AAPCS64.Call`: from the entry, a raw-run guarantee to the activation's
first return (`Returned ra E`), aligned with `AAPCS64.Ret` and `Q` there, with the activation's
invariant by phase (`FnSegInv`) at every state, every run with finitely many failures in the
whole invocation reaching it; and the trace decomposition (`FnSegments`). -/
def FunctionContractP (c : CheckedFrameConfig) (parts : List FnPart) : Prop :=
  ∀ (before fl after : Code) [WellFormedLayout (before ++ (fl ++ after))]
    (Rs : SymbolResolver) (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData) (name : String)
    (ValidEntry : Int64 → Prop) (Jb : MachineData → MachineState → Prop),
    let W := before ++ (fl ++ after)
    let X := Executable.withResolver W.toExecutable Rs
    let base := before.length + (enter c).prog.length
    let E := t.regs.SP.toBitVec
    let B := (geometry c.cfg).bodySp E
    let atExit : MachineState → Prop := fun st =>
      (∃ j ∈ exits c parts, st.pc = W.toExecutable.addrOf (base + j)) ∧
        st.data.regs.SP.toBitVec = B
    let inBody : Int64 → Prop := bodyCode c parts W before.length
    let own : MachineData → Int64 → MachineState → Prop :=
      OwnState (fnCode c parts W before.length) (cieCode c parts W before.length)
    let targets : Int64 → Int64 → Prop := fun brPc pc =>
      ∃ b ∈ dispatchBrs c parts, brPc = W.toExecutable.addrOf (base + b.1) ∧
        ∃ l ∈ b.2, W.toExecutable.labels.label? l = some pc
    let I := BodyInvP c.cfg ra t X inBody own ValidEntry targets
    let bodyStop : MachineState → Prop := fun st => atExit st ∨ Returned ra E st
    (∃ items, Frame.function c.cfg name parts = .ok items) →
    LinkedAs (fnProg c parts) fl →
    (∀ pc, ValidEntry pc → ∀ j, 0 < j → j < fl.length →
      pc ≠ W.toExecutable.addrOf (before.length + j)) →
    d.disjoint (geometry c.cfg).leaveClobbers = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ E.toNat →
    ReturnsOnce c parts W before.length X e R' ra t →
    (∀ s, FrameInv c.cfg e R ra t s → SameArgs t s →
      Guarantee machine X bodyStop (fun u => SpAligned u.data ∧ I u ∧ Jb s u)
        (fun st => atExit st ∧ FrameInv c.cfg e R' ra t st.data ∧ Q t st.data)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) R ra t →
    Guarantee machine X (Returned ra E)
        (FnSegInv c parts W before.length e R R' ra Q t I Jb)
        (fun st => Returned ra E st ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed c.cfg e t) R' ra t st.data ∧ Q t st.data)
        ⟨t, W.toExecutable.addrOf before.length⟩ ∧
      FnSegments c parts W before.length X e R R' ra Q t I Jb

end AArch64Asm.Frame
