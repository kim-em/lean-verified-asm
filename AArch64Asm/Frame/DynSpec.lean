/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Trace

/-!
# The contracts of a dynamic frame's body

Milestone 21, step 21.5a: the frame invariant of a body with a dynamic area, and the call rules
and body invariants that go with it, x86-64's `FrameInvD` (`X86Asm.Frame.Dynamic`) with the
ownership split of the live blocks. The proofs are in `AArch64Asm.Frame.Proof.DynFrame` and
`AArch64Asm.Frame.Proof.DynCall`.

A dynamic frame is `twoStep` with a frame pointer (`FrameConfig.dynamic_shape`,
`dynamic_fp`): its record is at `F = E − P`, which `x29` holds from the prologue's end
(`dynFp`), its body area is the `A_b` bytes below it, from the body's `B = E − N`, with the
outgoing area at its bottom `[B, B + out)` and the locals above. The body's parts
(`AArch64Asm.Frame.Function`) move `sp` below `B`:

* **`FrameInvD c e L Out R ra gh t s`**: the frame invariant at the current `sp` `C`, which the
  ghost `gh` (`DynGhost`) fixes: `C` is the `sp` of the most recent live block
  (`dynSp B gh.blocks`), or `B` with none. Memory is split into
  * the **static frame**: the frame's own parts (`FrameParts`: the record, the saves, the
    padding) and the locals' part of the body area (`LocalArea`, its footprint fixed), holding
    the **live marks** (`MarkCells`: each `(i, v)` of `gh.marks` the value `v` in mark slot `i`)
    and the rest of the locals `L`;
  * the **live blocks** (`Blocks`): each block `b` of `gh.blocks`, most recent first, owns the
    extent from its allocation's `sp` above the outgoing area, `b.sp + out`, to the previous
    `sp`'s, with contents `b.P` (its footprint fixed: `Extent`). The first block's extent
    includes the static outgoing area `[B, B + out)`, inactive while any block is live; each
    extent holds the block (`dynBlock`), its padding to the alignment and to `outPad`, and the
    previous outgoing area;
  * the **active outgoing area** `[C, C + out)`, with contents `Out` (its footprint fixed);
  * the **remaining callee budget** `Reserve (e − used) C`, `used = B − C` the dynamic area's
    size so far, at most `e` (the no-wrap condition); and the rest `R`.

  The marks are **live** (`MarksOk`): each holds `B` or a live block's `sp` (`dynBounds`), and
  a younger mark holds no more than an older one. A release to a mark retires it and every
  younger mark, by its position in the list (`DynGhost.release`), whatever address it saved;
  their cells go back to the locals, so a later mark of the same slot takes its cell afresh.
  The blocks' `sp`s are 16-aligned and do not increase towards `B` (`BlocksOk`).
* **The call rules** (`CallRuleD`, `CallRulePD`) are `CallRule` and `CallRuleP` at the call
  site's `sp` `C`: the callee gets `Reserve (e − used) C`, the arguments at `C` from the active
  outgoing area, and the static frame, the live blocks, the rest of the outgoing area and the
  rest of memory as its untouched rest; it returns the locals, the blocks (their contents
  changed, say by a callee writing through a pointer to a block, but not their extents) and the
  rest, and stops at the first return to the continuation with `sp` back at `C`
  (`Returned ret C`). The call site's `C` is threaded through the routing (`CallStaysOutD`) and
  the return.
* **Activation identity by `x29`.** A dynamic frame's `sp` moves, so it no longer tells this
  activation's states from a recursive activation's at the same code; its record's address does:
  every state of this activation's body has `x29 = F`, and every recursive activation's body has
  its own, lower, `x29`. So a callee must not be at the caller's own states with `x29 = F` before
  it returns (`StaysOutD`); the body invariants (`BodyInvD`, `BodyInvPD`) are asked at the body's
  states with `x29 = F`; and an exit is an epilogue's entry with `x29 = F` (`atExitD`), which
  `atExit_dyn` justifies: every epilogue of a dynamic frame begins `add sp, x29, #0`. For a
  function, the own states are its body-row code (`bodyCode`): a recursive activation has its
  own `x29` there, and outside it (its prologue before `add x29, sp, #0`, its epilogue after
  `add sp, x29, #0`) its row is not the body's.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open Std.ExtHashMap
open VerifiedAsm
open AArch64Asm.Link

@[expose] public section

namespace AArch64Asm.Frame

/-! ## The dynamic area -/

/-- **A live block** of the dynamic area: the `sp` its allocation left (`T`, the bottom of the
outgoing area below it), and the contents of its extent (`Blocks`). -/
structure DynBlock where
  sp : BitVec 64
  P : Mem 64 → Prop

/-- The current `sp` of a body with the live blocks `bs` (most recent first) below `B`. -/
def dynSp (B : BitVec 64) : List DynBlock → BitVec 64
  | [] => B
  | b :: _ => b.sp

/-- The `n` bytes from `lo` with contents `P`: exactly those bytes, owned, and satisfying `P`
(the footprint fixed, as `BodyArea`'s). -/
def Extent (n : Nat) (lo : BitVec 64) (P : Mem 64 → Prop) : Mem 64 → Prop :=
  fun m => Owned n lo m ∧ P m

/-- **The live blocks' extents** (most recent first) below `B`, with outgoing areas of `out`
bytes: each block's from its `sp` above its outgoing area, `b.sp + out`, to the previous `sp`'s
(`B`'s for the first block). -/
def Blocks (out : Nat) (B : BitVec 64) : List DynBlock → Mem 64 → Prop
  | [] => emp
  | b :: bs => Extent ((dynSp B bs).toNat - b.sp.toNat) (b.sp + .ofNat 64 out) b.P ⋆ Blocks out B bs

/-- The blocks' `sp`s are 16-aligned and do not increase towards `B`. -/
def BlocksOk (B : BitVec 64) : List DynBlock → Prop
  | [] => True
  | b :: bs => b.sp.toNat % 16 = 0 ∧ b.sp.toNat ≤ (dynSp B bs).toNat ∧ BlocksOk B bs

/-- The values a live mark may hold: a live block's `sp`, or `B`. -/
def dynBounds (B : BitVec 64) (bs : List DynBlock) : List (BitVec 64) := bs.map (·.sp) ++ [B]

/-- **The live marks `ms`** (most recent first) with the live blocks `bs` below `B`: each holds
one of `dynBounds B bs`, and none holds more than an older one. -/
def MarksOk (B : BitVec 64) (bs : List DynBlock) (ms : List (Nat × UInt64)) : Prop :=
  (∀ mk ∈ ms, mk.2.toBitVec ∈ dynBounds B bs) ∧
  ms.Pairwise fun young old => young.2.toBitVec.toNat ≤ old.2.toBitVec.toNat

/-- **The dynamic area's ghost state**: the live blocks, most recent first, and the live marks,
each a mark slot and the `sp` saved there. -/
structure DynGhost where
  blocks : List DynBlock := []
  marks : List (Nat × UInt64) := []

namespace DynGhost

/-- A block's ghost step: the block `b` is the most recent. -/
def alloc (gh : DynGhost) (b : DynBlock) : DynGhost := { gh with blocks := b :: gh.blocks }

/-- An allocation's ghost step from `sp = C`: the new block `b` is the most recent, unless the
allocation moved `sp` by nothing (`b.sp = C`), which leaves the ghost as it was. An empty block
is never live, so a release to a mark of `C` frees all the blocks since, and a scope whose
allocation is of no bytes restores its ghost. -/
def allocFrom (gh : DynGhost) (C : BitVec 64) (b : DynBlock) : DynGhost :=
  if b.sp = C then gh else gh.alloc b

/-- A mark's ghost step: slot `i` holds the live mark `v`. -/
def mark (gh : DynGhost) (i : Nat) (v : UInt64) : DynGhost :=
  { gh with marks := (i, v) :: gh.marks }

/-- A release's ghost step, to the `k`-th most recent mark, which holds `v`: the blocks below `v`
are freed, and the released mark and the `k` younger ones are no longer live (by position, so
also those that saved `v` itself). The marks are a stack, like the scopes they come from: a
release closes the released mark's scope, and the next scope marks afresh (`DynGhost.mark`, its
cell taken back from the locals), so `mark; …; release` cycles compose. -/
def release (gh : DynGhost) (k : Nat) (v : BitVec 64) : DynGhost where
  blocks := gh.blocks.dropWhile fun b => decide (b.sp.toNat < v.toNat)
  marks := gh.marks.drop (k + 1)

/-- The marks a release to the `k`-th most recent mark retires, the `k` younger ones and the
released mark itself: their cells return to the locals. -/
def freed (gh : DynGhost) (k : Nat) : List (Nat × UInt64) := gh.marks.take (k + 1)

end DynGhost

namespace Geometry

variable (g : Geometry)

/-- Mark slot `i`'s address, for the entry `sp` `E`: slot `i` of the body area. -/
def markAddr (E : BitVec 64) (i : Nat) : BitVec 64 := g.bodyAddr E + .ofNat 64 (g.slotOff i)

/-- **The live marks** `ms`: each `(i, v)` the value `v` at mark slot `i`. -/
def MarkCells (E : BitVec 64) (ms : List (Nat × UInt64)) : Mem 64 → Prop :=
  sepAll (ms.map fun mk => Cell mk.2 (g.markAddr E mk.1))

end Geometry

/-- The frame pointer of a dynamic frame entered at `E`: its record's address, `E − P`. -/
def dynFp (cfg : FrameConfig) (E : BitVec 64) : BitVec 64 := below E (geometry cfg).P

/-! ## The frame invariant -/

/-- **The frame invariant of a dynamic frame's body** (see the module docstring), for a function
entered in `t` with `AAPCS64.Call (stackNeed cfg e t) R ra t`: `sp` at `C = dynSp B gh.blocks`,
the dynamic area `[C, B)` within the reservation, `x29` the frame pointer, the callee-saved
registers the frame does not save as on entry, and memory the static frame (with the locals'
contents `MarkCells gh.marks ⋆ L`), the live blocks, the active outgoing area at `C` (contents
`Out`), the remaining callee budget below `C` and the rest `R`. -/
def FrameInvD (cfg : FrameConfig) (e : Nat) (L Out R : Mem 64 → Prop) (ra : Int64)
    (gh : DynGhost) (t s : MachineData) : Prop :=
  let g := geometry cfg
  let E := t.regs.SP.toBitVec
  let B := g.bodySp E
  let C := dynSp B gh.blocks
  cfg.dynamic = true ∧
  SpAligned t ∧
  g.N + cfg.realignMax + e ≤ E.toNat ∧
  s.regs.SP.toBitVec = C ∧
  BlocksOk B gh.blocks ∧
  B.toNat - e ≤ C.toNat ∧
  MarksOk B gh.blocks gh.marks ∧
  (∀ f, g.fpToCfa = some f → s.regs.X29.toBitVec = below E f) ∧
  (∀ r : CalleeSaved, r ∉ g.saved → s.regs.getXReg r.xreg = t.regs.getXReg r.xreg) ∧
  (s.dmem =⋆ FrameParts cfg ra t ⋆ g.LocalArea E (g.MarkCells E gh.marks ⋆ L) ⋆
    Blocks g.out B gh.blocks ⋆ Extent g.out C Out ⋆ Reserve (e - (B.toNat - C.toNat)) C ⋆ R)

/-! ## Activation identity -/

/-- **Out of the caller's code, by `x29`**: a state with the caller's frame pointer `F` that is
one of the caller's own (`Own`) is the return to `ret` with `sp` back at the call site's `C`.
`StaysOut` with the activation told by its record's address rather than by `sp`. -/
def StaysOutD (F : BitVec 64) (Own : MachineState → Prop) (ret : Int64) (C : BitVec 64)
    (st : MachineState) : Prop :=
  st.data.regs.X29.toBitVec = F → Own st → Returned ret C st

/-- **A call stays out of the caller's code, by `x29`**: `CallStaysOut` with the activation told
by `x29 = F`. -/
def CallStaysOutD (F : BitVec 64) (Own : MachineState → Prop) (cm : CodeModel) (nullable : Bool)
    (P a slot ret : Int64) (C : BitVec 64) (s : MachineData) (u : MachineState) : Prop :=
  u.data.regs.X29.toBitVec = F → Own u →
    Returned ret C u ∨ CallSeqState cm nullable P a slot s u

/-- **The callee's contract at a call from a dynamic frame**: `CalleeContract` at the call
site's `sp` `C`, staying out of the caller's own states with its frame pointer `F`
(`StaysOutD`). -/
def CalleeContractD [PACFunction] (R : SymbolResolver) (X : Executable) (a ret : Int64)
    (C F : BitVec 64) (e : Nat) (args : List UInt8) (Rc Rc' : Mem 64 → Prop)
    (Stop : MachineState → Prop) (Keep : MachineData → Prop) (Own : MachineState → Prop)
    (Reach : MachineData → MachineData → Prop) (Pre : MachineData → Prop)
    (Mres : MachineData → MachineData → Prop) : Prop :=
  ∀ s, Pre s → ∀ t', Called a ret s ⟨t', a⟩ → Reach s t' →
    AAPCS64.Call e (Eq (args.At t'.regs.SP.toBitVec) ⋆ Rc) ret t' →
    Always (fun u => Keep u.data ∧ StaysOutD F Own ret C u)
      (gstepUntil (alignedMachine R) SpAligned X (fun st => Returned ret C st ∨ Stop st))
      (fun st => Returned ret C st ∧ SpAligned st.data ∧
        AAPCS64.Ret e (Owned args.length t'.regs.SP.toBitVec ⋆ Rc') ret t' st.data ∧
        Mres t' st.data)
      ⟨t', a⟩

/-- **The callee's run from one entry, at trace level, from a dynamic frame**: `CalleeAt` at
the call site's `C`, with `StaysOutD`. -/
def CalleeAtD [PACFunction] (Rs : SymbolResolver) (X : Executable) (ret : Int64) (C F : BitVec 64)
    (e : Nat) (args : List UInt8) (Rc Rc' : Mem 64 → Prop) (Stop Keep Own : MachineState → Prop)
    (Mres : MachineData → MachineData → Prop) (en : MachineState) : Prop :=
  AAPCS64.Call e (Eq (args.At en.data.regs.SP.toBitVec) ⋆ Rc) ret en.data →
    Guarantee machine Rs X (fun st => Returned ret C st ∨ Stop st)
      (fun u => Keep u ∧ StaysOutD F Own ret C u ∧ SpAligned u.data)
      (fun st => Returned ret C st ∧ SpAligned st.data ∧
        AAPCS64.Ret e (Owned args.length en.data.regs.SP.toBitVec ⋆ Rc') ret en.data st.data ∧
        Mres en.data st.data)
      en

/-- A state of a call's routing from a dynamic frame: `CallSegInv` with `CallStaysOutD`. -/
def CallSegInvD (cfg : FrameConfig) (ra : Int64) (t : MachineData) (K Own : MachineState → Prop)
    (cm : CodeModel) (nullable : Bool) (P a slot ret : Int64) (C F : BitVec 64) (s : MachineData)
    (u : MachineState) : Prop :=
  SpAligned u.data ∧ UnwindCells cfg ra t u.data ∧ K u ∧
    CallStaysOutD F Own cm nullable P a slot ret C s u

/-- A state of a callee's run from a dynamic frame: `CalleeSegInv` with `StaysOutD`. -/
def CalleeSegInvD (cfg : FrameConfig) (ra : Int64) (t : MachineData) (K Own : MachineState → Prop)
    (ret : Int64) (C F : BitVec 64) (u : MachineState) : Prop :=
  SpAligned u.data ∧ UnwindCells cfg ra t u.data ∧ K u ∧ StaysOutD F Own ret C u

/-- **The call at `st` enters a valid callee, from a dynamic frame**: `EntersValidCallee` at
`st`'s own `sp` (the call site's `C`), with `StaysOutD`. -/
def EntersValidCalleeD [PACFunction] (R : SymbolResolver) (X : Executable) (cfg : FrameConfig)
    (F : BitVec 64)
    (ValidEntry : Int64 → Prop) (Cells : MachineData → Prop) (Own : Int64 → MachineState → Prop)
    (st : MachineState) : Prop :=
  let C := st.data.regs.SP.toBitVec
  alignedStep R X st fun t' =>
    ValidEntry t'.pc ∧ t'.pc ≠ t'.data.regs.X30.toInt64 ∧
      Always (fun u => Cells u.data ∧
          StaysOutD F (Own t'.data.regs.X30.toInt64) t'.data.regs.X30.toInt64 C u)
        (gstepUntil (alignedMachine R) SpAligned X (Returned t'.data.regs.X30.toInt64 C))
        (ReturnsFrom cfg t' C)
        t'

/-- `EntersValidCalleeD` at trace level. -/
def EntersValidCalleePD [PACFunction] (Rs : SymbolResolver) (X : Executable) (cfg : FrameConfig)
    (F : BitVec 64)
    (ValidEntry : Int64 → Prop) (Cells : MachineData → Prop) (Own : Int64 → MachineState → Prop)
    (st : MachineState) : Prop :=
  let C := st.data.regs.SP.toBitVec
  alignedStep Rs X st fun t' =>
    ValidEntry t'.pc ∧ t'.pc ≠ t'.data.regs.X30.toInt64 ∧
      Guarantee machine Rs X (Returned t'.data.regs.X30.toInt64 C)
        (fun u => Cells u.data ∧
          StaysOutD F (Own t'.data.regs.X30.toInt64) t'.data.regs.X30.toInt64 C u ∧
          SpAligned u.data)
        (ReturnsFrom cfg t' C) t'

/-- **`sp` within the reservation**: from the body's `B` down to `B − e`, the most the caller
grants (`FrameInvD`'s `B − e ≤ C` at every live block's bottom `C`). Every state of a dynamic
body's own code has it, the descents' intermediate states among them (`BodyInvD`). -/
def InReserve (cfg : FrameConfig) (e : Nat) (t s : MachineData) : Prop :=
  let B := (geometry cfg).bodySp t.regs.SP.toBitVec
  B.toNat - e ≤ s.regs.SP.toBitVec.toNat ∧ s.regs.SP.toBitVec.toNat ≤ B.toNat

/-- **The body's invariant at a state of a dynamic frame's activation**: `BodyInv`, asked at
the body-row code's states with `x29` this activation's frame pointer (`dynFp`), with `sp`
within the reservation `e` (`InReserve`: wherever the dynamic area left it, and at every step
of an allocation's descent), and with a call there entering a valid callee at its own `sp`. -/
def BodyInvD [PACFunction] (cfg : FrameConfig) (e : Nat) (ra : Int64) (t : MachineData)
    (R : SymbolResolver) (X : Executable) (InBody : Int64 → Prop)
    (Own : MachineData → Int64 → MachineState → Prop)
    (ValidEntry : Int64 → Prop) (Targets : Int64 → Int64 → Prop) (st : MachineState) : Prop :=
  let F := dynFp cfg t.regs.SP.toBitVec
  InBody st.pc → st.data.regs.X29.toBitVec = F →
    UnwindOk cfg ra t st.data ∧ InReserve cfg e t st.data ∧
      (CallAt X st →
        EntersValidCalleeD R X cfg F ValidEntry (UnwindCells cfg ra t) (Own st.data) st) ∧
      (BrAt X st → alignedStep R X st fun t' => Targets st.pc t'.pc)

/-- `BodyInvD` at trace level. -/
def BodyInvPD [PACFunction] (cfg : FrameConfig) (e : Nat) (ra : Int64) (t : MachineData)
    (Rs : SymbolResolver) (X : Executable) (InBody : Int64 → Prop)
    (Own : MachineData → Int64 → MachineState → Prop)
    (ValidEntry : Int64 → Prop) (Targets : Int64 → Int64 → Prop) (st : MachineState) : Prop :=
  let F := dynFp cfg t.regs.SP.toBitVec
  InBody st.pc → st.data.regs.X29.toBitVec = F →
    UnwindOk cfg ra t st.data ∧ InReserve cfg e t st.data ∧
      (CallAt X st →
        EntersValidCalleePD Rs X cfg F ValidEntry (UnwindCells cfg ra t) (Own st.data) st) ∧
      (BrAt X st → alignedStep Rs X st fun t' => Targets st.pc t'.pc)

/-- **An exit of a dynamic frame's activation**: an epilogue's entry (`isExit`, an address of
the function's exits) with `x29` the activation's frame pointer, whatever `sp` is: every
epilogue of a dynamic frame begins `add sp, x29, #0` (`atExit_dyn`). -/
def atExitD (cfg : FrameConfig) (t : MachineData) (isExit : Int64 → Prop) (st : MachineState) :
    Prop :=
  isExit st.pc ∧ st.data.regs.X29.toBitVec = dynFp cfg t.regs.SP.toBitVec

/-! ## The call rules -/

/-- **The call rule of a dynamic frame** (proved for every dynamic frame: `callRule_dyn_correct`,
in `AArch64Asm.Frame.Proof.DynCall`): `CallRule` at the call site's `sp` `C = dynSp B
gh.blocks`, for a frame of configuration `cfg` entered in `t`, in `FrameInvD` with the active
outgoing area holding the call's stack arguments `args` at `C` and the rest of it owned
(`outRest`). With `F = dynFp cfg E` the frame pointer and `used = B − C`:

* **the callee** gets `Reserve (e − used) C` (the call's `CalleeContractD` with `e − used`), the
  arguments at `C`, and as its untouched rest the frame's own parts, the locals (with the live
  marks), the live blocks, the rest of the outgoing area and the rest of memory; it returns them
  with the locals' contents `L'` and blocks `bs'` with the same `sp`s (`hbs`: their contents may
  change, their extents may not), staying out of the caller's own states `Own` with `x29 = F`
  (`StaysOutD`) until it returns to the continuation with `sp` back at `C`;
* **the veneer** avoids `Halt`, the states without the unwind cells and the own states with
  `x29 = F`;
* **the conclusion** is `CallRule`'s at `C`: the call stays out of the own states with `x29 = F`
  but for its own (`CallStaysOutD`), and the return is back in `FrameInvD` with the locals `L'`,
  the blocks `bs'`, the outgoing area owned and the rest `R'`.

The other premises are `CallRule`'s. -/
def CallRuleD [PACFunction] (cfg : FrameConfig) : Prop :=
  ∀ (cm : CodeModel) (nullable : Bool) (sym skip : Kraken.Label) (off : Int64)
    (before rest : Code) [WellFormedLayout (callUnit before cm nullable sym skip off rest)]
    (M : LinkModel) (null : Kraken.Label → Bool) (a slot : Int64)
    (T : Kraken.Label → Int → Int → Option Int)
    (e : Nat) (args : List UInt8) (L L' R₀ R₀' : Mem 64 → Prop) (ra : Int64) (gh : DynGhost)
    (bs' : List DynBlock) (t : MachineData)
    (Stop : MachineState → Prop) (Own : MachineState → Prop) (Pre : MachineData → Prop)
    (Mres : MachineData → MachineData → Prop),
    let U := callUnit before cm nullable sym skip off rest
    let X := U.toExecutable
    let P := U.toExecutable.addrOf before.length
    let ret := P + callBytes cm nullable
    let acc := CodeModel.callAccess cm nullable
    let g := geometry cfg
    let E := t.regs.SP.toBitVec
    let B := g.bodySp E
    let C := dynSp B gh.blocks
    let F := dynFp cfg E
    let used := B.toNat - C.toNat
    let outRest := Owned (g.out - args.length) (C + .ofNat 64 args.length)
    let R := LinkModel.CallReady acc slot a R₀
    let R' := LinkModel.CallReady acc slot a R₀'
    let Fr := FrameParts cfg ra t
    let Lm := g.MarkCells E gh.marks ⋆ L
    let Lm' := g.MarkCells E gh.marks ⋆ L'
    let skipped := nullable = true ∧ a = 0
    let Halt : MachineState → Prop := fun st => Returned ret C st ∨ Stop st
    let Reach : MachineData → MachineData → Prop := fun s t' =>
      acc = .gotCall → t'.regs.X16 = a.toUInt64 ∧ t'.regs.X17 = s.regs.X17 ∧ t'.status = s.status
    args.length ≤ g.out → bs'.map (·.sp) = gh.blocks.map (·.sp) →
    (∀ s, Pre s → FrameInvD cfg e L (Args args C ⋆ outRest) R ra gh t s) →
    A64Layout U → null sym = nullable → M.addrValue null sym = some a →
    (¬skipped → a.toBitVec.toNat % 4 = 0) →
    (¬skipped → a ≠ ret) →
    (∀ st, Stop st → st.pc ∉ callAddrs cm nullable P) →
    (acc = .branch → M.Call26At null T P sym off ∧
      AlignedVeneerAvoiding M.resolver X (P + off) a
        (fun st => Halt st ∨ ¬UnwindCells cfg ra t st.data ∨
          (st.data.regs.X29.toBitVec = F ∧ Own st))
        (fun s' => ∃ s, Pre s ∧ s' = { s with regs := s.regs.setXReg .X30 ret.toUInt64 })) →
    (acc = .gotCall → M.got sym = some slot) →
    (¬skipped →
      CalleeContractD M.resolver X a ret C F (e - used) args
        (Fr ⋆ g.LocalArea E Lm ⋆ Blocks g.out B gh.blocks ⋆ outRest ⋆ R)
        (Fr ⋆ g.LocalArea E Lm' ⋆ Blocks g.out B bs' ⋆ outRest ⋆ R') Stop (UnwindCells cfg ra t)
        Own Reach Pre Mres) →
    ∀ s, Pre s →
      Always (fun u => UnwindCells cfg ra t u.data ∧
          CallStaysOutD F Own cm nullable P a slot ret C s u)
        (gstepUntil (alignedMachine M.resolver) SpAligned X Halt)
        (fun st => if skipped then
            Returned ret C st ∧ SpAligned st.data ∧
              st.data = { s with regs := s.regs.setXReg .X16 0 }
          else Called a ret s st ∧ Reach s st.data ∧ SpAligned st.data ∧
            Always (fun u => UnwindCells cfg ra t u.data ∧ StaysOutD F Own ret C u)
              (gstepUntil (alignedMachine M.resolver) SpAligned X Halt)
              (fun st' => Returned ret C st' ∧ SpAligned st'.data ∧
                FrameInvD cfg e L' (Owned g.out C) R' ra { gh with blocks := bs' } t st'.data ∧
                Mres st.data st'.data)
              st)
        ⟨s, P⟩

/-- **The call rule of a dynamic frame, at trace level** (`callRuleP_dyn_correct`): `CallRuleP`
at the call site's `sp` `C`, with `CallRuleD`'s frame (`FrameInvD`, the callee's budget
`e − used` and rest, the blocks `bs'` it returns) and activation identity (`StaysOutD`,
`CallStaysOutD`, the veneer avoiding the own states with `x29 = F`). -/
def CallRulePD [PACFunction] (cfg : FrameConfig) : Prop :=
  ∀ (cm : CodeModel) (nullable : Bool) (sym skip : Kraken.Label) (off : Int64)
    (before rest : Code) [WellFormedLayout (callUnit before cm nullable sym skip off rest)]
    (M : LinkModel) (null : Kraken.Label → Bool) (a slot : Int64)
    (T : Kraken.Label → Int → Int → Option Int)
    (e : Nat) (args : List UInt8) (L L' R₀ R₀' : Mem 64 → Prop) (ra : Int64) (gh : DynGhost)
    (bs' : List DynBlock) (t : MachineData)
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
    let C := dynSp B gh.blocks
    let F := dynFp cfg E
    let used := B.toNat - C.toNat
    let outRest := Owned (g.out - args.length) (C + .ofNat 64 args.length)
    let R := LinkModel.CallReady acc slot a R₀
    let R' := LinkModel.CallReady acc slot a R₀'
    let Fr := FrameParts cfg ra t
    let Lm := g.MarkCells E gh.marks ⋆ L
    let Lm' := g.MarkCells E gh.marks ⋆ L'
    let skipped := nullable = true ∧ a = 0
    let Halt : MachineState → Prop := fun st => Returned ret C st ∨ Stop st
    let Reach : MachineData → MachineData → Prop := fun s t' =>
      acc = .gotCall → t'.regs.X16 = a.toUInt64 ∧ t'.regs.X17 = s.regs.X17 ∧ t'.status = s.status
    let Keep : MachineState → Prop := fun u => UnwindCells cfg ra t u.data ∧ K u
    let Back := CallBack skipped K ret C Mres
      (FrameInvD cfg e L' (Owned g.out C) R' ra { gh with blocks := bs' } t)
    let Seq := CallSeqState cm nullable P a slot
    let n := callSeqLen nullable a
    let seqEnd := fun s => callChain nullable P a slot ret off s n
    let Routed := fun s => CallRouted M.resolver X Stop (Seq s) n (seqEnd s)
      (CallEntry skipped a ret Reach s)
      ⟨s, P⟩
    args.length ≤ g.out → bs'.map (·.sp) = gh.blocks.map (·.sp) →
    (∀ s, Pre s → FrameInvD cfg e L (Args args C ⋆ outRest) R ra gh t s) →
    (∀ s, Pre s → ∀ u, CallSeqState cm nullable P a slot s u → K u) →
    (skipped → ∀ s, Pre s → K (skipState s ret)) →
    A64Layout U → null sym = nullable → M.addrValue null sym = some a →
    (¬skipped → a.toBitVec.toNat % 4 = 0) →
    (¬skipped → a ≠ ret) →
    (∀ s, Pre s → ∀ u, CallSeqState cm nullable P a slot s u → ¬Stop u) →
    (acc = .branch → M.Call26At null T P sym off ∧
      AlignedVeneerAvoiding M.resolver X (P + off) a (fun st => Halt st ∨ ¬Keep st ∨
          (st.data.regs.X29.toBitVec = F ∧ Own st))
        (fun s' => ∃ s, Pre s ∧ s' = { s with regs := s.regs.setXReg .X30 ret.toUInt64 })) →
    (acc = .gotCall → M.got sym = some slot) →
    (¬skipped → ∀ s, Pre s → ∀ en, Routed s en →
      CalleeAtD M.resolver X ret C F (e - used) args
        (Fr ⋆ g.LocalArea E Lm ⋆ Blocks g.out B gh.blocks ⋆ outRest ⋆ R)
        (Fr ⋆ g.LocalArea E Lm' ⋆ Blocks g.out B bs' ⋆ outRest ⋆ R') Stop Keep Own Mres en) →
    (∀ s, Pre s → ∀ en, Routed s en → ∀ m, Back en m →
      Guarantee machine M.resolver X Stop (Jk s en m) (Qk s en m) m) →
    ∀ s, Pre s →
      Guarantee machine M.resolver X Stop
        (fun u => (CallSegInvD cfg ra t K Own cm nullable P a slot ret C F s u ∧ ¬Halt u) ∨
          (¬skipped ∧ CalleeSegInvD cfg ra t K Own ret C F u ∧ ¬Halt u) ∨
          ∃ en m, Routed s en ∧ Back en m ∧ Jk s en m u)
        (fun st => ∃ en m, Routed s en ∧ Back en m ∧ Qk s en m st)
        ⟨s, P⟩ ∧
      CallTrace M.resolver X Stop skipped (Seq s) n (seqEnd s)
        (CallSegInvD cfg ra t K Own cm nullable P a slot ret C F s)
        (CalleeSegInvD cfg ra t K Own ret C F) (CallEntry skipped a ret Reach s) Back (Jk s) Halt
        ⟨s, P⟩

end AArch64Asm.Frame
