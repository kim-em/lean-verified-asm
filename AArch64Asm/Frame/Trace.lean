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
raw runs (`VerifiedAsm.Guarantee`, 20.14a), so that a body or a callee may retry
(`Progressing`): its contract is safety at every finite prefix and liveness under the rely
`FinFail` of the invocation's whole run, not a total derivation. The veneer phase of a call
stays total (`AlignedVeneerAvoiding`): veneers are linker-generated stubs that never retry, so
only the callee may rely on `FinFail` there. `#148`'s statements are
unchanged; these sit beside them, and the `toP` adapters (`AArch64Asm.Frame.Proof.CallP`) turn
each total contract into its trace-level form.

Milestone 21, step 21.8a: the function contracts for signed frames (`FrameConfig.pacRet`), as
`FunctionContract`: the frame predicates over the link-register value `lr`, `PacReady`,
`exitClobbers`, and the entry's PAuth state kept (`KeysKept`) through the body and on return.

Every contract is a `Guarantee machine Rs X stop inv post x` over the raw AArch64 machine, with
`SpAligned` in its invariant, which replaces `alignedStep`'s guard (an aligned run checks `sp`
at every step's source).

* **Callees.** `CalleeAt`: from one entry, every raw prefix up to the first return or enclosing
  stop (`Returned ret B ∨ Stop`) keeps `Keep`, stays out of the caller's own states and is
  aligned at every state; the first stop is a return with `AAPCS64.Ret`; every run whose
  segment passes finitely many failures returns. `CalleeContractP` is `CalleeAt` at every entry a
  call reaches; `CallRuleP` asks it only at the entries the routing reaches. `Keep` is a
  state predicate (#148's is on data), so a caller can pass an obligation of its own caller on.
  `EntersValidCalleeP` and `BodyInvP`: `EntersValidCallee` and `BodyInv` with the callee's run a
  guarantee.
* **Calls.** `CallRuleP`: the call rule from the call site to the enclosing run's `Stop`, with
  the routing (the call sequence and its veneer: `CallSegInv`), the callee (`CalleeSegInv`) and a
  **continuation premise** from every state the call returns to, taken or skipped (`CallBack`).
  Its conclusion is a guarantee whose invariant says which phase a state is in, and the call's
  trace decomposition (`CallTrace`): every prefix is inside the call sequence (fewer than its
  `callSeqLen` steps), or splits after them (at `callChain`'s end) and at the routing's **first**
  end after that (the callee's entry or the skipped call's continuation, `CallRoute`), and a taken
  call's part splits again at the callee's **first** `Halt`, if any; unfinished calls are prefixes
  of the callee with no `Halt` state. The continuation premise is indexed by the entry the
  routing actually reached (`CallRouted`) and the state the call returns to from it.
* **Functions.** `ReturnsOnce`: no prologue state before its end (the signing's, `paciasp` with
  `pacRet`, included), and no epilogue state up to and including its final return instruction
  (`epiRet`: the `ret`, after `autiasp`; or `retaa`), is the activation's return; with the body's
  stop that is "no state before the activation's own final return instruction is at `ra` with the
  entry `sp`". `FunctionContractP`: the function from its entry to the first `Returned ra E`,
  with the activation's segment invariant (`FnSegInv`) and its trace decomposition (`FnSegments`:
  every prefix splits at the prologue's end, after its instructions' steps, and at the body's
  first exit, with each phase's invariant on its part), so a stronger invariant proved of one
  phase later applies to that phase's part of every trace without a change of statement. The
  frame predicates are over the link-register value `lr` (`FrameConfig.lr`: the return address,
  signed with `pacRet`), the return is to `ra`.

Every part of a trace is fixed by the indices of boundary events (an instruction executed, a
phase completed: a step count, or a first boundary state after the steps that must precede it),
never by a state predicate that may already hold before the event; and every fact carried across
a boundary is indexed by the actual boundary state.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open VerifiedAsm
open AArch64Asm.Link

@[expose] public section

namespace AArch64Asm.Frame

variable [PACFunction]

/-! ## Callees -/

/-- **The callee's run from one entry `en`**, in `AAPCS64.Call`: every raw prefix up to the
first return or enclosing stop (`Returned ret B ∨ Stop`) has no rejection and keeps `Keep`, stays
out of the caller's own states `Own` at `B` and has `sp` aligned at every state; its first stop
is a return, aligned, with `AAPCS64.Ret` and the result facts `Mres` of `en`; and every run
from `en` whose segment passes finitely many `false` labels reaches it. -/
def CalleeAt (Rs : SymbolResolver) (X : Executable) (ret : Int64) (B : BitVec 64) (e : Nat)
    (args : List UInt8) (Rc Rc' : Mem 64 → Prop) (Stop Keep Own : MachineState → Prop)
    (Mres : MachineData → MachineData → Prop) (en : MachineState) : Prop :=
  AAPCS64.Call e (Eq (args.At en.data.regs.SP.toBitVec) ⋆ Rc) ret en.data →
    Guarantee machine Rs X (fun st => Returned ret B st ∨ Stop st)
      (fun u => Keep u ∧ StaysOut Own ret B u ∧ SpAligned u.data)
      (fun st => Returned ret B st ∧ SpAligned st.data ∧
        AAPCS64.Ret e (Owned args.length en.data.regs.SP.toBitVec ⋆ Rc') ret en.data st.data ∧
        Mres en.data st.data)
      en

/-- **The callee's trace-level contract at a call**: `CalleeContract`, with its unconditional
`Always` replaced by a raw-run guarantee. From every call-site state `s` in `Pre` and every
entry `t'` the call reaches at `a` (`Called`, narrowed by `Reach`) in `AAPCS64.Call`, every
raw prefix up to the first return or enclosing stop (`Returned ret B ∨ Stop`) has no rejection
and keeps `Keep`, stays out of the caller's own states `Own` at `B` (`StaysOut`) and has `sp`
aligned **at every state**; its first stop is a return, aligned, with `AAPCS64.Ret` and the
result facts `Mres t'`; and every run from `t'` whose segment passes finitely many `false`
labels reaches it. `Keep` is a predicate of the whole state.

It is total over `Called` entries on purpose: it is the callee's own contract, which does not
know the caller's routing (a function's contract holds at every entry). The call rules ask the
callee only at the entries the routing actually reaches (`CallRuleP`'s `CallRouted`,
`EntersValidCalleeP.of_bl`'s `EntryFrom`), and `CalleeContractP.routed` narrows it to them. -/
def CalleeContractP (Rs : SymbolResolver) (X : Executable) (a ret : Int64) (B : BitVec 64) (e : Nat)
    (args : List UInt8) (Rc Rc' : Mem 64 → Prop) (Stop Keep Own : MachineState → Prop)
    (Reach : MachineData → MachineData → Prop) (Pre : MachineData → Prop)
    (Mres : MachineData → MachineData → Prop) : Prop :=
  ∀ s, Pre s → ∀ t', Called a ret s ⟨t', a⟩ → Reach s t' →
    CalleeAt Rs X ret B e args Rc Rc' Stop Keep Own Mres ⟨t', a⟩

/-- **The call at `st` enters a valid callee, at trace level**: `EntersValidCallee`, with the run
from the entry `t'` a raw-run guarantee to the first return to `x30` at `B`, keeping `Cells`,
staying out of the caller's own states and aligned at every state, with `ReturnsFrom` there.
The call's own step stays `alignedStep`: a `bl` or `blr` makes no labelled choice. -/
def EntersValidCalleeP (Rs : SymbolResolver) (X : Executable) (cfg : FrameConfig) (B : BitVec 64)
    (ValidEntry : Int64 → Prop)
    (Cells : MachineData → Prop) (Own : Int64 → MachineState → Prop) (st : MachineState) : Prop :=
  alignedStep Rs X st fun t' =>
    ValidEntry t'.pc ∧ t'.pc ≠ t'.data.regs.X30.toInt64 ∧
      Guarantee machine Rs X (Returned t'.data.regs.X30.toInt64 B)
        (fun u => Cells u.data ∧
          StaysOut (Own t'.data.regs.X30.toInt64) t'.data.regs.X30.toInt64 B u ∧
          SpAligned u.data)
        (ReturnsFrom cfg t' B) t'

/-- **The body's invariant at a state of this activation, at trace level**: `BodyInv`, with
`EntersValidCalleeP` for a call there. -/
def BodyInvP (cfg : FrameConfig) (ra : Int64) (t : MachineData) (Rs : SymbolResolver)
    (X : Executable) (InBody : Int64 → Prop) (Own : MachineData → Int64 → MachineState → Prop)
    (ValidEntry : Int64 → Prop) (Targets : Int64 → Int64 → Prop) (st : MachineState) : Prop :=
  let B := (geometry cfg).bodySp t.regs.SP.toBitVec
  InBody st.pc → st.data.regs.SP.toBitVec = B →
    UnwindOk cfg ra t st.data ∧
      (CallAt X st → EntersValidCalleeP Rs X cfg B ValidEntry (UnwindCells cfg ra t)
        (Own st.data) st) ∧
      (BrAt X st → alignedStep Rs X st fun t' => Targets st.pc t'.pc)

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

/-- **The number of the call sequence's steps**: the `bl`; or the GOT path's `adrp`, `ldr` and
`cbz`, then its `blr` unless the slot holds 0. -/
def callSeqLen (nullable : Bool) (a : Int64) : Nat :=
  if nullable then (if a = 0 then 3 else 4) else 1

/-- **The call sequence's states, in order**, from the call-site state `s` at `P`, each the
previous one's step (`callSeq_chain`), with the state after its last step at `callSeqLen`: after
the `bl`, the veneer's start at `P + off` with `x30 = ret`; after the GOT path's `cbz` (slot 0),
the continuation; after its `blr`, the callee's entry, with `x16 = a` and `x30 = ret`. -/
def callChain (nullable : Bool) (P a slot ret off : Int64) (s : MachineData) : Nat → MachineState
  | 0 => ⟨s, P⟩
  | i + 1 =>
    if nullable then
      match i with
      | 0 => ⟨{ s with regs := s.regs.setXReg .X16 (gotPage slot) }, P + 4⟩
      | 1 => ⟨{ s with regs := s.regs.setXReg .X16 a.toBitVec }, P + 8⟩
      | 2 => if a = 0 then ⟨{ s with regs := s.regs.setXReg .X16 a.toBitVec }, ret⟩
          else ⟨{ s with regs := s.regs.setXReg .X16 a.toBitVec }, P + 12⟩
      | _ => ⟨{ s with regs := (s.regs.setXReg .X16 a.toBitVec).setXReg .X30 ret.toBitVec }, a⟩
    else ⟨{ s with regs := s.regs.setXReg .X30 ret.toBitVec }, P + off⟩

/-- **A routing to the entry `en` it reaches**, from the call-site state at `x`, on the traces
`trS` and `trV`: the call sequence's `n` steps (every source a `Seq` state), to the state after
them `seqEnd`, then a prefix none of whose states is an `Entry` state, to the first, `en`. The
boundary is an event, the sequence's last instruction executed and the first entry after it: a
call-sequence state may meet `Entry` (a callee at the call's own address), and is not cut at. -/
def CallRoute (Rs : SymbolResolver) (X : Executable) (Stop Seq : MachineState → Prop) (n : Nat)
    (seqEnd : MachineState)
    (Entry : MachineState → Prop) (x : MachineState) (trS trV : List (MachineState × List Bool))
    (en : MachineState) : Prop :=
  trS.length = n ∧ VerifiedAsm.Reach machine Rs X Stop x trS seqEnd ∧ (∀ p ∈ trS, Seq p.1) ∧
    VerifiedAsm.Reach machine Rs X Stop seqEnd trV en ∧ (∀ p ∈ trV, ¬Entry p.1) ∧ Entry en

/-- **The first `Entry` state from `x`**, on some prefix up to `Stop`: the arrival a run from `x`
actually produces, every state before it not an `Entry` state. -/
def EntryFrom (Rs : SymbolResolver) (X : Executable) (Stop Entry : MachineState → Prop)
    (x en : MachineState) : Prop :=
  ∃ tr, VerifiedAsm.Reach machine Rs X Stop x tr en ∧ (∀ p ∈ tr, ¬Entry p.1) ∧ Entry en

/-- **An entry the routing actually reaches** (`CallRoute`, on some traces). -/
def CallRouted (Rs : SymbolResolver) (X : Executable) (Stop Seq : MachineState → Prop) (n : Nat)
    (seqEnd : MachineState) (Entry : MachineState → Prop) (x en : MachineState) : Prop :=
  ∃ trS trV, CallRoute Rs X Stop Seq n seqEnd Entry x trS trV en

/-- **A state the call returns to, from the entry `en` the routing reached**: with the inherited
obligation `K`, the skipped call's continuation (`en` itself), or a taken call's first return to
`ret` at `B`, aligned, back in `FrameInvS` with the body area's contents `Owned out base ⋆ L'`
and the rest `R'`, with the result facts `Mres` of `en`. -/
def CallBack (skipped : Prop) (K : MachineState → Prop) (ret : Int64) (B : BitVec 64)
    (Mres : MachineData → MachineData → Prop) (F : MachineData → Prop) (en m : MachineState) :
    Prop :=
  K m ∧ (skipped → m = en) ∧
    (¬skipped → Returned ret B m ∧ SpAligned m.data ∧ F m.data ∧ Mres en.data m.data)

/-- **A call's trace**, from the call-site state at `x`, under the enclosing run's stop `Stop`,
with `Halt = Returned ret B ∨ Stop` the callee's boundary. Each part is fixed by the trace, at an
event: the call sequence's `n` steps by count, the routing's end at the first `Entry` state after
them, the callee's at its first `Halt` state; the facts carried across each boundary are indexed
by the actual boundary states. Every raw prefix is
* strictly inside the **call sequence**: fewer than `n` steps, every state a `Seq` state, in
  `Seg` and not a `Halt` state; or
* the call sequence's `n` steps to `seqEnd`, then a **routing** prefix strictly before its end:
  every state in `Seg`, none a `Halt` state, and none after the sequence an `Entry` state; or
* the routing (`CallRoute`) to the entry `en` it reaches, every state in `Seg` and none a `Halt`
  state, nor `en` for a taken call (so a taken call's callee runs at least one step before its
  first `Halt`), then
  * a skipped call's continuation from `en` (`Back en en`), every state in `Cont en en`; or
  * an **unfinished call**: a prefix of the callee's run from `en`, every state in `Callee` and
    none a `Halt` state; or
  * the callee's run to its **first** `Halt` state `m`, a return (`Back en m`), then the
    continuation from `m`, every state in `Cont en m`. -/
def CallTrace (Rs : SymbolResolver) (X : Executable) (Stop : MachineState → Prop) (skipped : Prop)
    (Seq : MachineState → Prop) (n : Nat) (seqEnd : MachineState)
    (Seg Callee Entry : MachineState → Prop) (Back : MachineState → MachineState → Prop)
    (Cont : MachineState → MachineState → MachineState → Prop) (Halt : MachineState → Prop)
    (x : MachineState) : Prop :=
  ∀ tr u, VerifiedAsm.Reach machine Rs X Stop x tr u →
    (tr.length < n ∧ (∀ p ∈ tr, Seq p.1 ∧ Seg p.1 ∧ ¬Halt p.1) ∧ Seq u ∧ Seg u ∧ ¬Halt u) ∨
    (∃ trS trV, tr = trS ++ trV ∧ trS.length = n ∧
      VerifiedAsm.Reach machine Rs X Stop x trS seqEnd ∧ (∀ p ∈ trS, Seq p.1) ∧
      VerifiedAsm.Reach machine Rs X Stop seqEnd trV u ∧ (∀ p ∈ tr, Seg p.1 ∧ ¬Halt p.1) ∧
      (∀ p ∈ trV, ¬Entry p.1) ∧ Seg u ∧ ¬Halt u ∧ ¬Entry u) ∨
    ∃ trS trV en tr₂, tr = trS ++ trV ++ tr₂ ∧ CallRoute Rs X Stop Seq n seqEnd Entry x trS trV en ∧
      (∀ p ∈ trS ++ trV, Seg p.1 ∧ ¬Halt p.1) ∧ Seg en ∧ (¬skipped → ¬Halt en) ∧
      ((skipped ∧ Back en en ∧ VerifiedAsm.Reach machine Rs X Stop en tr₂ u ∧
          (∀ p ∈ tr₂, Cont en en p.1) ∧ Cont en en u) ∨
       (¬skipped ∧ VerifiedAsm.Reach machine Rs X Halt en tr₂ u ∧
          (∀ p ∈ tr₂, Callee p.1 ∧ ¬Halt p.1) ∧ Callee u ∧ ¬Halt u) ∨
       (¬skipped ∧ ∃ tr₂' m tr₃, tr₂ = tr₂' ++ tr₃ ∧ VerifiedAsm.Reach machine Rs X Halt en tr₂' m ∧
          (∀ p ∈ tr₂', Callee p.1 ∧ ¬Halt p.1) ∧ Callee m ∧ Halt m ∧ Back en m ∧
          VerifiedAsm.Reach machine Rs X Stop m tr₃ u ∧ (∀ p ∈ tr₃, Cont en m p.1) ∧ Cont en m u))

/-- **The call rule, at trace level** (proved for every frame with a record: `callRuleP_correct`,
in `AArch64Asm.Frame.Proof.CallP`): `CallRule`'s call, from a frame of configuration `cfg`
entered in `t`, as a raw-run guarantee from the call site to the enclosing run's stop `Stop`.
The premises are `CallRule`'s, with:
* **the inherited obligation `K`** (a state predicate: say, an outer caller's `StaysOut`), which
  holds at the call sequence's own states and the skipped call's continuation, and which the
  callee keeps with the caller's unwind cells (its `Keep`) and the veneer avoids breaking;
* **the boundary on the states routing reaches**: `Stop` holds at none of the call sequence's
  own states (`CallSeqState`), and the veneer and the callee avoid the whole `Halt`;
* **a callee that is not the continuation** (`a ≠ ret`), so a taken call's entry is not its
  return and its callee runs at least one step (a direct `bl` to its own continuation is not a
  call);
* **a total veneer** on the direct path (`AlignedVeneerAvoiding`, `CallRule`'s): a linker stub
  that reaches the callee on every run. Only the callee and the continuation are raw-run
  guarantees that may rely on the invocation's `FinFail`; a veneer that retries is not covered;
* **the callee's run** (`CalleeAt`), unless the call is skipped, from every entry the routing
  actually reaches (`CallRouted`), as the continuation's; `CalleeContractP.routed` gives it from
  the callee's contract;
* **the continuation**: from every entry `en` the routing actually reaches (`CallRouted`) and
  every state `m` the call returns to from it (`CallBack`: the skipped call's continuation, or a
  taken call's first return, with `K`, `FrameInvS` back and `en`'s result facts), a raw-run
  guarantee to `Stop`, with invariant `Jk s en m` and postcondition `Qk s en m`.

The conclusion, from every call-site state `s` in `Pre`: a raw-run guarantee to `Stop` whose
states are the routing's (`CallSegInv`, not `Halt`), the callee's (`CalleeSegInv`, not `Halt`)
or the continuation's (`Jk` from a routed entry and its return), whose first stop satisfies `Qk`
from them; and the call's trace decomposition (`CallTrace`), at the call sequence's `n` steps
(`callSeqLen`, `callChain`), the routing's first entry after them and the callee's first `Halt`. -/
def CallRuleP (cfg : FrameConfig) : Prop :=
  ∀ (cm : CodeModel) (nullable : Bool) (sym skip : Kraken.Label) (off : Int64)
    (before rest : Code) [WellFormedLayout (callUnit before cm nullable sym skip off rest)]
    (M : LinkModel) (null : Kraken.Label → Bool) (a slot : Int64)
    (T : Kraken.Label → Int → Int → Option Int)
    (e : Nat) (args : List UInt8) (L L' R₀ R₀' : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (Stop Own K : MachineState → Prop) (Pre : MachineData → Prop)
    (Mres : MachineData → MachineData → Prop)
    (Jk Qk : MachineData → MachineState → MachineState → MachineState → Prop),
    let U := callUnit before cm nullable sym skip off rest
    let X := U.toExecutable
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
    let Back := CallBack skipped K ret B Mres (FrameInvS cfg e (Owned g.out base ⋆ L') R' ra t)
    let Seq := CallSeqState cm nullable P a slot
    let n := callSeqLen nullable a
    let seqEnd := fun s => callChain nullable P a slot ret off s n
    let Routed := fun s =>
      CallRouted M.resolver X Stop (Seq s) n (seqEnd s) (CallEntry skipped a ret Reach s) ⟨s, P⟩
    cfg.record = true → args.length ≤ g.out →
    (∀ s, Pre s → FrameInvS cfg e S R ra t s) →
    (∀ s, Pre s → ∀ u, CallSeqState cm nullable P a slot s u → K u) →
    (skipped → ∀ s, Pre s → K (skipState s ret)) →
    A64Layout U → null sym = nullable → M.addrValue null sym = some a →
    (¬skipped → a.toBitVec.toNat % 4 = 0) →
    (¬skipped → a ≠ ret) →
    (∀ s, Pre s → ∀ u, CallSeqState cm nullable P a slot s u → ¬Stop u) →
    (acc = .branch → M.Call26At null T P sym off ∧
      AlignedVeneerAvoiding M.resolver X (P + off) a (fun st => Halt st ∨ ¬Keep st ∨
          (st.data.regs.SP.toBitVec = B ∧ Own st))
        (fun s' => ∃ s, Pre s ∧ s' = { s with regs := s.regs.setXReg .X30 ret.toUInt64 })) →
    (acc = .gotCall → M.got sym = some slot) →
    (¬skipped → ∀ s, Pre s → ∀ en, Routed s en →
      CalleeAt M.resolver X ret B e args (Fr ⋆ g.LocalArea E L ⋆ outRest ⋆ R)
        (Fr ⋆ g.LocalArea E L' ⋆ outRest ⋆ R') Stop Keep Own Mres en) →
    (∀ s, Pre s → ∀ en, Routed s en → ∀ m, Back en m →
      Guarantee machine M.resolver X Stop (Jk s en m) (Qk s en m) m) →
    ∀ s, Pre s →
      Guarantee machine M.resolver X Stop
        (fun u => (CallSegInv cfg ra t K Own cm nullable P a slot ret B s u ∧ ¬Halt u) ∨
          (¬skipped ∧ CalleeSegInv cfg ra t K Own ret B u ∧ ¬Halt u) ∨
          ∃ en m, Routed s en ∧ Back en m ∧ Jk s en m u)
        (fun st => ∃ en m, Routed s en ∧ Back en m ∧ Qk s en m st)
        ⟨s, P⟩ ∧
      CallTrace M.resolver X Stop skipped (Seq s) n (seqEnd s)
        (CallSegInv cfg ra t K Own cm nullable P a slot ret B s)
        (CalleeSegInv cfg ra t K Own ret B) (CallEntry skipped a ret Reach s) Back (Jk s) Halt
        ⟨s, P⟩

/-! ## Functions -/

/-- **The index of an epilogue's final return instruction**, from the epilogue's start: past
`leave`, the last of `retProg` (the `ret`, after `autiasp` with `pacRet = some .adjacent`; or
`retaa`). Without `pacRet`, `leave`'s length, the `ret`'s index. -/
def epiRet (c : CheckedFrameConfig) : Nat :=
  (leave c).prog.length + ((retProg c.cfg.pacRet).length - 1)

/-- **The activation returns once** (a premise of `FunctionContractP`), for a function at index
`start` of `W`, entered in `t` with return address `ra`: with `E` the entry `sp`, no state of the
prologue's run from the entry (the signing, then the prologue) before its end is `Returned ra E`;
and from every state in `FrameInv … R'` (with the link-register value `lr`) at an exit `j`, no
state of the epilogue's run up to and including its final return instruction (`epiRet`) is.
Each clause is about one phase's raw prefixes alone.
`ReturnsOnce.of_frame` discharges it for a frame with a positive frame size when `ra` is
neither a prologue address nor an epilogue address past the epilogue's first (so
`bl f; <epilogue>` is covered). -/
def ReturnsOnce (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Layout W]
    (start : Nat) (Rs : SymbolResolver) (X : Executable) (e : Nat) (R' : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) : Prop :=
  let base := start + headLen c
  let E := t.regs.SP.toBitVec
  let lr := c.cfg.lr t.pauth ra E
  (∀ tr u, VerifiedAsm.Reach machine Rs X (fun st => st.pc = W.toExecutable.addrOf base)
      ⟨t, W.toExecutable.addrOf start⟩ tr u →
    u.pc ≠ W.toExecutable.addrOf base → ¬Returned ra E u) ∧
  (∀ j ∈ exits c parts, ∀ s, FrameInv c.cfg e R' lr t s →
    ∀ tr u, VerifiedAsm.Reach machine Rs X
        (fun st => st.pc = W.toExecutable.addrOf (base + j + epiRet c))
        ⟨s, W.toExecutable.addrOf (base + j)⟩ tr u → ¬Returned ra E u)

/-- **A state of the prologue**, strictly before its end: aligned, at one of its addresses (the
signing's, `sign`, or the prologue's proper, `enter`: `headLen`). -/
def ProState (c : CheckedFrameConfig) (W : Code) [Layout W] (start : Nat) (u : MachineState) :
    Prop :=
  SpAligned u.data ∧ ∃ n < headLen c, u.pc = W.toExecutable.addrOf (start + n)

/-- **A state of the epilogue at exit `j`**, up to the return: aligned, at one of its addresses up
to its final return instruction's (`epiRet`), or the return. -/
def EpiState (c : CheckedFrameConfig) (W : Code) [Layout W] (start j : Nat) (ra : Int64)
    (E : BitVec 64) (u : MachineState) : Prop :=
  SpAligned u.data ∧
    ((∃ n ≤ epiRet c, u.pc = W.toExecutable.addrOf (start + headLen c + j + n)) ∨
      Returned ra E u)

/-- **The activation's invariant, by phase**, for a function at index `start` of `W` entered in
`t`: one of
* **the prologue**, strictly before its end (`ProState`);
* **the body**, from a start `s` in `FrameInv` (with the link-register value `lr`) with the
  arguments and the entry's PAuth state (`KeysKept`): aligned, `BodyInvP` (`I`) and the body
  prover's own `Jb s`;
* **an epilogue** `j`, from a first exit `s` in `FrameInv … R'` with `Q` and `KeysKept`
  (`EpiState`).

A state at the prologue's end is not a prologue state, so it is the body's (or an epilogue's).
This is the pointwise form; `FnSegments` says which part of a trace each phase covers. -/
def FnSegInv (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Layout W] (start : Nat)
    (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64) (Q : MachineData → MachineData → Prop)
    (t : MachineData) (I : MachineState → Prop) (Jb : MachineData → MachineState → Prop)
    (u : MachineState) : Prop :=
  let lr := c.cfg.lr t.pauth ra t.regs.SP.toBitVec
  ProState c W start u ∨
    (∃ s, FrameInv c.cfg e R lr t s ∧ SameArgs t s ∧ KeysKept c.cfg t s ∧ SpAligned u.data ∧
      I u ∧ Jb s u) ∨
    (∃ j ∈ exits c parts, ∃ s, FrameInv c.cfg e R' lr t s ∧ Q t s ∧ KeysKept c.cfg t s ∧
      EpiState c W start j ra t.regs.SP.toBitVec u)

/-- **The activation's trace decomposition, by phase predicates**: `FnSegments`, with the
prologue's per-state predicate `Pro` and the epilogue's `Epi j s` (at exit `j`, entered in `s`)
as parameters. `FnSegments` is it at `ProState` and `EpiState`; step 20.14d's `FnStates` at their
strengthenings with each state's description. -/
def FnSegmentsBy (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Layout W]
    (start : Nat) (Rs : SymbolResolver) (X : Executable) (e : Nat) (R R' : Mem 64 → Prop)
    (ra : Int64) (Q : MachineData → MachineData → Prop) (t : MachineData) (I : MachineState → Prop)
    (Jb : MachineData → MachineState → Prop) (Pro : MachineState → Prop)
    (Epi : Nat → MachineData → MachineState → Prop) : Prop :=
  let base := start + headLen c
  let E := t.regs.SP.toBitVec
  let lr := c.cfg.lr t.pauth ra E
  let atExit : MachineState → Prop := fun st =>
    (∃ j ∈ exits c parts, st.pc = W.toExecutable.addrOf (base + j)) ∧
      st.data.regs.SP.toBitVec = (geometry c.cfg).bodySp E
  let proEnd : MachineState → Prop := fun st => st.pc = W.toExecutable.addrOf base
  let bodyStop : MachineState → Prop := fun st => atExit st ∨ Returned ra E st
  let Body : MachineData → MachineState → Prop := fun s u => SpAligned u.data ∧ I u ∧ Jb s u
  ∀ tr u, VerifiedAsm.Reach machine Rs X (Returned ra E) ⟨t, W.toExecutable.addrOf start⟩ tr u →
    (VerifiedAsm.Reach machine Rs X proEnd ⟨t, W.toExecutable.addrOf start⟩ tr u ∧
      (∀ p ∈ tr, Pro p.1) ∧ Pro u ∧ ¬proEnd u) ∨
    ∃ tr₁ m tr₂, tr = tr₁ ++ tr₂ ∧
      VerifiedAsm.Reach machine Rs X proEnd ⟨t, W.toExecutable.addrOf start⟩ tr₁ m ∧
      tr₁.length = (sign c).prog.length + enterSteps c ∧ (∀ p ∈ tr₁, Pro p.1) ∧ proEnd m ∧
      FrameInv c.cfg e R lr t m.data ∧ SameArgs t m.data ∧ KeysKept c.cfg t m.data ∧
      ((VerifiedAsm.Reach machine Rs X bodyStop m tr₂ u ∧ (∀ p ∈ tr₂, Body m.data p.1) ∧
          Body m.data u ∧ ¬bodyStop u) ∨
        ∃ tr₂' m' tr₃, tr₂ = tr₂' ++ tr₃ ∧ VerifiedAsm.Reach machine Rs X bodyStop m tr₂' m' ∧
          (∀ p ∈ tr₂', Body m.data p.1) ∧ Body m.data m' ∧
          FrameInv c.cfg e R' lr t m'.data ∧ Q t m'.data ∧ KeysKept c.cfg t m'.data ∧
          ∃ j ∈ exits c parts, m'.pc = W.toExecutable.addrOf (base + j) ∧
            m'.data.regs.SP.toBitVec = (geometry c.cfg).bodySp E ∧
            VerifiedAsm.Reach machine Rs X (Returned ra E) m' tr₃ u ∧
            (∀ p ∈ tr₃, Epi j m'.data p.1) ∧ Epi j m'.data u)

/-- **The activation's trace decomposition**, for a function at index `start` of `W` entered in
`t`, with each phase's invariant on its own part of the trace. Every raw prefix from the entry up
to the return `Returned ra E` is
* a **prologue** prefix strictly before the prologue's end, every state a `ProState`; or
* a prologue prefix to its **first** end `m`, after its run's steps (the signing's, then
  `enterSteps`: every prologue instruction executed, the probe loop's once per iteration, so the
  end is an event), in `FrameInv` (with the link-register value `lr`) with the arguments and the
  entry's PAuth state (`KeysKept`), then
  * an **unfinished body** prefix from `m`, before the body's first stop, every state aligned,
    in `I` and in `Jb m`; or
  * the body's prefix to its **first** stop `m'`, an exit `j` (`atExit`, in `FrameInv … R'` with
    `Q` and `KeysKept`), every state aligned, in `I` and in `Jb m`, then an **epilogue** prefix
    from `m'`, every state an `EpiState` of `j`.

The split points are first stops, so the trace fixes them, not the pc: a body state at the
prologue's end (a loop back to the body's first address) is in the body's part. -/
def FnSegments (c : CheckedFrameConfig) (parts : List FnPart) (W : Code) [Layout W]
    (start : Nat) (Rs : SymbolResolver) (X : Executable) (e : Nat) (R R' : Mem 64 → Prop)
    (ra : Int64) (Q : MachineData → MachineData → Prop) (t : MachineData) (I : MachineState → Prop)
    (Jb : MachineData → MachineState → Prop) : Prop :=
  FnSegmentsBy c parts W start Rs X e R R' ra Q t I Jb (ProState c W start)
    (fun j _ => EpiState c W start j ra t.regs.SP.toBitVec)

/-- **The function's trace-level contract** (proved for every frame and body:
`functionP_correct`, in `AArch64Asm.Frame.Proof.FunctionP`): `FunctionContract`, over raw runs.
The premises are `FunctionContract`'s (an unprotected frame among them, `exitClobbers`,
`PacReady`, the frame predicates over the link-register value `lr`), with
* **`ReturnsOnce`** (`ReturnsOnce.of_frame` discharges it from the code's addresses);
* **the body premise** a raw-run guarantee from every body start in `FrameInv` with the
  arguments and the entry's PAuth state (`KeysKept`), to its first exit with `sp = B`
  (`atExit`) **or the activation's return** (`bodyStop`; its postcondition says the first is an
  exit, so a body's calls are proved with `CallRuleP`'s `Stop` at least `bodyStop`), in
  `FrameInv … R'` with `Q` and `KeysKept`, aligned, `BodyInvP` and the prover's own `Jb s` at
  every state.

The conclusion, from `AAPCS64.Call`: from the entry, a raw-run guarantee to the activation's
first return (`Returned ra E`), aligned with `AAPCS64.Ret`, `Q` and `KeysKept` there, with the
activation's invariant by phase (`FnSegInv`) at every state, every run with finitely many
failures in the whole invocation reaching it; and the trace decomposition (`FnSegments`).
The contract does not by itself discharge a recursive call's `StaysOut`, as `Jb` is arbitrary:
`FnStates.staysOut` discharges the `StaysOut` part of `EntersValidCalleeP`, signed (`pacRet`) or
not, from the callee's trace decomposition given a body invariant `Jb` that excludes states at
the callee's entry `sp` (its `hJb`; `tests/A64PacRecursionTests.lean`'s `pr_calleeAt` supplies
it). -/
def FunctionContractP (c : CheckedFrameConfig) (parts : List FnPart) : Prop :=
  ∀ (before fl after : Code) [WellFormedLayout (before ++ (fl ++ after))]
    (Rs : SymbolResolver) (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData) (name : String)
    (ValidEntry : Int64 → Prop) (Jb : MachineData → MachineState → Prop),
    let W := before ++ (fl ++ after)
    let X := W.toExecutable
    let E := t.regs.SP.toBitVec
    let lr := c.cfg.lr t.pauth ra E
    let base := before.length + headLen c
    let B := (geometry c.cfg).bodySp E
    let atExit : MachineState → Prop := fun st =>
      (∃ j ∈ exits c parts, st.pc = W.toExecutable.addrOf (base + j)) ∧
        st.data.regs.SP.toBitVec = B
    let inBody : Int64 → Prop := bodyCode c parts W before.length
    let own : MachineData → Int64 → MachineState → Prop :=
      OwnState (fnCode c parts W before.length) (cieCode c parts W before.length)
        (signedCode c parts W before.length)
    let targets : Int64 → Int64 → Prop := fun brPc pc =>
      ∃ b ∈ dispatchBrs c parts, brPc = W.toExecutable.addrOf (base + b.1) ∧
        ∃ l ∈ b.2, W.toExecutable.labels.label? l = some pc
    let I := BodyInvP c.cfg lr t Rs X inBody own ValidEntry targets
    let bodyStop : MachineState → Prop := fun st => atExit st ∨ Returned ra E st
    c.cfg.stackProtector = false →
    (∃ items, Frame.function c.cfg name parts = .ok items) →
    LinkedAs (fnProg c name parts) fl →
    (∀ pc, ValidEntry pc → ∀ j, 0 < j → j < fl.length →
      pc ≠ W.toExecutable.addrOf (before.length + j)) →
    d.disjoint (exitClobbers c) = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ E.toNat →
    PacReady c.cfg t ra →
    ReturnsOnce c parts W before.length Rs X e R' ra t →
    (∀ s, FrameInv c.cfg e R lr t s → SameArgs t s → KeysKept c.cfg t s →
      Guarantee machine Rs X bodyStop (fun u => SpAligned u.data ∧ I u ∧ Jb s u)
        (fun st => atExit st ∧ FrameInv c.cfg e R' lr t st.data ∧ Q t st.data ∧
          KeysKept c.cfg t st.data)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) R ra t →
    Guarantee machine Rs X (Returned ra E)
        (FnSegInv c parts W before.length e R R' ra Q t I Jb)
        (fun st => Returned ra E st ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed c.cfg e t) R' ra t st.data ∧ Q t st.data ∧
          KeysKept c.cfg t st.data)
        ⟨t, W.toExecutable.addrOf before.length⟩ ∧
      FnSegments c parts W before.length Rs X e R R' ra Q t I Jb

/-- **What the prologue keeps from the entry** `t`, at every state of it (`ProDesc`), so at the
body's start: the thread pointer and the UNKNOWN bytes. A body that reads thread-local storage
needs both, and `FrameInv` and `SameArgs` say neither. -/
def EnterKeeps (t s : MachineData) : Prop := s.tpidrEL0 = t.tpidrEL0 ∧ s.unknownMem = t.unknownMem

/-- **The function's trace-level contract, with what the prologue keeps** (proved for every
frame and body: `functionPK_correct`, in `AArch64Asm.Frame.Proof.FunctionP`):
`FunctionContractP`, with the body premise asked only from body starts that also keep the entry's
thread pointer and UNKNOWN bytes (`EnterKeeps`), as the signing and the prologue do.
`FunctionContractP` is the case of a body premise that does not use them (`functionP_correct`).
As for `FunctionContractP`, `FnStates.staysOut` discharges a recursive call's `StaysOut`, signed
or not, given a body invariant `Jb` that excludes states at the callee's entry `sp`. -/
def FunctionContractPK (c : CheckedFrameConfig) (parts : List FnPart) : Prop :=
  ∀ (before fl after : Code) [WellFormedLayout (before ++ (fl ++ after))]
    (Rs : SymbolResolver) (e : Nat) (R R' : Mem 64 → Prop) (ra : Int64)
    (Q : MachineData → MachineData → Prop) (d : Clobbers) (t : MachineData) (name : String)
    (ValidEntry : Int64 → Prop) (Jb : MachineData → MachineState → Prop),
    let W := before ++ (fl ++ after)
    let X := W.toExecutable
    let E := t.regs.SP.toBitVec
    let lr := c.cfg.lr t.pauth ra E
    let base := before.length + headLen c
    let B := (geometry c.cfg).bodySp E
    let atExit : MachineState → Prop := fun st =>
      (∃ j ∈ exits c parts, st.pc = W.toExecutable.addrOf (base + j)) ∧
        st.data.regs.SP.toBitVec = B
    let inBody : Int64 → Prop := bodyCode c parts W before.length
    let own : MachineData → Int64 → MachineState → Prop :=
      OwnState (fnCode c parts W before.length) (cieCode c parts W before.length)
        (signedCode c parts W before.length)
    let targets : Int64 → Int64 → Prop := fun brPc pc =>
      ∃ b ∈ dispatchBrs c parts, brPc = W.toExecutable.addrOf (base + b.1) ∧
        ∃ l ∈ b.2, W.toExecutable.labels.label? l = some pc
    let I := BodyInvP c.cfg lr t Rs X inBody own ValidEntry targets
    let bodyStop : MachineState → Prop := fun st => atExit st ∨ Returned ra E st
    c.cfg.stackProtector = false →
    (∃ items, Frame.function c.cfg name parts = .ok items) →
    LinkedAs (fnProg c name parts) fl →
    (∀ pc, ValidEntry pc → ∀ j, 0 < j → j < fl.length →
      pc ≠ W.toExecutable.addrOf (before.length + j)) →
    d.disjoint (exitClobbers c) = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ E.toNat →
    PacReady c.cfg t ra →
    ReturnsOnce c parts W before.length Rs X e R' ra t →
    (∀ s, FrameInv c.cfg e R lr t s → SameArgs t s → EnterKeeps t s → KeysKept c.cfg t s →
      Guarantee machine Rs X bodyStop (fun u => SpAligned u.data ∧ I u ∧ Jb s u)
        (fun st => atExit st ∧ FrameInv c.cfg e R' lr t st.data ∧ Q t st.data ∧
          KeysKept c.cfg t st.data)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) R ra t →
    Guarantee machine Rs X (Returned ra E)
        (FnSegInv c parts W before.length e R R' ra Q t I Jb)
        (fun st => Returned ra E st ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed c.cfg e t) R' ra t st.data ∧ Q t st.data ∧
          KeysKept c.cfg t st.data)
        ⟨t, W.toExecutable.addrOf before.length⟩ ∧
      FnSegments c parts W before.length Rs X e R R' ra Q t I Jb

end AArch64Asm.Frame
