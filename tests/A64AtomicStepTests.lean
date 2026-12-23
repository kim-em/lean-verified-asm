/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Retry
import AArch64Asm.Atomic.Cell
import AArch64Asm.Effect
import VerifiedAsm.Progressing
import A64AtomicTests

/-!
# The atomic step lemmas and the retry rule (milestone 20, step 20.14)

The proof infrastructure of the atomic blocks, with every premise discharged here, so that a
premise no block can meet, or a conclusion that says nothing, does not build:

* **an end-to-end retry loop** (`loop_progressing`): `retry: ldxr w1, [x0]; add w1, w1, w2;
  stxr w3, w1, [x0]; cbnz w3, retry` is `ProgressingAt` from its first directive, under every
  resolver, with the postcondition that the cell at `x0` holds its old value plus `w2`. The
  proof steps each instruction with the `SegStep` lemmas, the store-exclusive's two branches by
  `SegStep.stxr` (the reservation from `ldxr_reserved` and `store_sees_reservation`), and closes
  the loop with `retry_eventually` and `ProgressingAt.ofBudget`;
* **the contract is inhabited** (`loop_pre_seed`, `loop_seed`): a concrete state meets the
  precondition, so the theorem is not vacuous;
* **statement shapes** (`shape_OP`): the `Interp` lemmas at every opcode 20.15's builders emit,
  checked by a guard over the opcodes the builders emit (`emitted`), each with
  its right-hand side stated in full (both outcomes of a compare-and-swap, both successors of a
  reserved store-exclusive).
-/

namespace A64AtomicStepTests

open Kraken.AArch64 AArch64Asm AArch64Asm.Atomic VerifiedAsm

/-! ## An end-to-end retry loop -/

/-- The base, `x0`. -/
abbrev base : BaseAddrExpr := ⟨.X0⟩

/-- `w1`, `w2`, `w3`. -/
abbrev w1 : RegOrZr .W32 := .low (.reg .X1) .W32
abbrev w2 : RegOrZr .W32 := .low (.reg .X2) .W32
abbrev w3 : RegOrZr .W32 := .low (.reg .X3) .W32

/-- `retry: ldxr w1, [x0]; add w1, w1, w2; stxr w3, w1, [x0]; cbnz w3, retry`. -/
def loop : Kraken.AArch64.Program :=
  [.label "retry",
   .instr ⟨.W32, .LDXR w1 base⟩,
   .instr ⟨.W32, .ADD_s w1 w1 (w2 : ShiftRegExpr .W32)⟩,
   .instr ⟨.W32, .STXR w3 w1 base⟩,
   .instr ⟨.W32, .CBNZ w3 (.label "retry")⟩]

/-- A layout of `loop` at `0x1000`. -/
@[instance_reducible]
def loopLayout : Kraken.WellFormedLayout loop where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

attribute [local instance] loopLayout

/-- The state a run starts from and returns to: `x0` holds `A`, `w2` holds `d`, the cell at `A`
holds `v`, framed by `F`, and its bytes are not UNKNOWN. -/
def Pre (A : BitVec 64) (v d : BitVec 32) (F : DataMem → Prop) (s : MachineData) : Prop :=
  s.regs.getRegOrSp base.base = A ∧ s.regs.getRegOrZr w2 = d ∧
    (s.dmem =⋆ Cell .W32 A v ⋆ F) ∧ Known s A 4

/-- The loop head: the label, at `Pre`. -/
def Head (A : BitVec 64) (v d : BitVec 32) (F : DataMem → Prop) (x : MachineState) : Prop :=
  x.pc = loop.toExecutable.addrOf 0 ∧ Pre A v d F x.data

/-- The end of the loop. -/
def Stop (st : MachineState) : Prop := st.pc = loop.toExecutable.addrOf 5

/-- A state before the end is not a stop. -/
theorem not_stop {k : Nat} (hk : loop.toExecutable.addrOf k ≠ loop.toExecutable.addrOf 5)
    (s : MachineData) : ¬ Stop ⟨s, loop.toExecutable.addrOf k⟩ := hk

/-- The `cbnz`'s target is the head. -/
theorem retry_addr (R : SymbolResolver) :
    @ConstExpr.evalBranchTarget loop.toExecutable.labels R (.label "retry") (Step.range loop 4) =
      loop.toExecutable.addrOf 0 := by
  rw [evalBranchTarget_label]
  exact Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (p := loop)
    (lbl := "retry") rfl)

@[local simp] theorem getXReg_setXReg' (rs : Reg64s) (r r' : XReg) (v : BitVec 64) :
    (rs.setXReg r v).getXReg r' = if r' = r then UInt64.ofBitVec v else rs.getXReg r' := by
  split
  · subst_vars; exact getXReg_setXReg_self rs _ v
  · exact getXReg_setXReg_ne rs v ‹_›

/-- The cell holds `v + d`. -/
def Post (A : BitVec 64) (v d : BitVec 32) (F : DataMem → Prop) (st : MachineState) : Prop :=
  st.data.dmem =⋆ Cell .W32 A (v + d) ⋆ F

/-- **One iteration**: from the head with budget `n`, the run reaches the end with the cell
updated (the store-exclusive passed), or the head again with less budget (it failed). -/
theorem body [PACFunction] (R : SymbolResolver) {A : BitVec 64} {v d : BitVec 32}
    {F : DataMem → Prop} (hal : Aligned A 4) (htag : tagged A = false) (n : Nat)
    (x : MachineState)
    (hx : Head A v d F x) :
    Seg R loop Stop (fun _ => True)
      (fun y => (Stop y.1 ∧ Post A v d F y.1) ∨ (Head A v d F y.1 ∧ y.2 < n)) (x, n) := by
  rcases x with ⟨s, pc⟩
  obtain ⟨hpc, hA, hd, hm, hkn⟩ := hx
  dsimp only at hpc
  subst hpc
  have hΦ : DownClosed (fun y : MachineState × Nat =>
      (Stop y.1 ∧ Post A v d F y.1) ∨ (Head A v d F y.1 ∧ y.2 < n)) :=
    (DownClosed.of_state fun st => Stop st ∧ Post A v d F st).or
      ((DownClosed.of_state (Head A v d F)).and (DownClosed.lt n))
  have hsp : base.base = .low .SP .W64 → SpAligned s := fun h => absurd h (by decide)
  refine SegStep.label (k := 0) rfl ?_
  refine SegStep.next (k := 1) rfl hΦ
    (fun _ _ _ => Interp.ldxr (w := .W32) w1 hA hsp htag hal hm (cell_len .W32 v)) trivial
    (not_stop (by decide) _) ?_
  refine SegStep.next (k := 2) rfl hΦ (fun _ _ _ => Interp.add_reg _ _ _) trivial
    (not_stop (by decide) _) ?_
  have hb2 : w1.isBase base.base = false := by decide
  have hb3 : w3.isBase base.base = false := by decide
  refine SegStep.stxr (k := 3) rfl (A := A) ?_ (fun h => absurd h (by decide)) htag hal hm
    (cell_len .W32 v) hkn ?_ (by decide) hb3 trivial (not_stop (by decide) _) ?_ ?_
  · simp only [BaseAddrExpr.eval, getRegOrSp_setRegOrZr_of_not_isBase _ _ _ _ hb2, hA]
  · exact store_sees_reservation (ldxr_reserved hA hb2) rfl
      (getRegOrSp_setRegOrZr_of_not_isBase _ _ _ _ hb2)
  · -- The store-exclusive passed: `w3 = 0`, so the `cbnz` falls through to the end.
    refine SegStep.cond (k := 4) rfl hΦ (fun _ _ _ => Interp.cbnz _ _) trivial
      (not_stop (by decide) _)
      (fun h => absurd ?_ h) (fun _ => ?_)
    · simp
    · refine .done _ ⟨trivial, Or.inl ⟨rfl, ?_⟩⟩
      have key : ∀ x : BitVec 32, x = v + d →
          Mem.storeInt s.dmem A 4 x.toInt =⋆ Cell .W32 A (v + d) ⋆ F :=
        fun x hx => hx ▸ cell_store hm x
      refine key _ ?_
      simp [ShiftRegExpr.interp, ← hd]
  · -- It failed, with budget `k' + 1`: `w3 = 1`, so the `cbnz` jumps back to the head at `k'`.
    intro k' hk'
    refine SegStep.cond (k := 4) rfl hΦ (fun _ _ _ => Interp.cbnz _ _) trivial
      (not_stop (by decide) _)
      (fun _ => ?_) (fun h => absurd ?_ h)
    · refine .done _ ⟨trivial, Or.inr ⟨⟨retry_addr R, ?_, ?_, hm, hkn⟩, by omega⟩⟩
      · simp only [getRegOrSp_setRegOrZr_of_not_isBase _ _ _ _ hb3,
          getRegOrSp_setRegOrZr_of_not_isBase _ _ _ _ hb2, hA]
      · simp [← hd]
    · simp

/-- **The retry loop is `Progressing`** from its first directive, under every resolver: from
`Pre`, every run reaches the end, with the cell holding its old value plus `w2`, provided the
invocation's store-exclusives fail only finitely often. -/
theorem loop_progressing [PACFunction] (R : SymbolResolver) {A : BitVec 64} {v d : BitVec 32}
    {F : DataMem → Prop} (hal : Aligned A 4) (htag : tagged A = false) :
    ProgressingAt machine R loop 0 (Pre A v d F) (fun _ _ => True) Stop
      (fun _ st => Post A v d F st) :=
  ProgressingAt.ofBudget fun _ n hs =>
    retry_eventually (I := fun _ => True) (Head := Head A v d F)
      (post := fun st => Stop st ∧ Post A v d F st)
      (fun n x hx => body R hal htag n x hx) n _ ⟨rfl, hs⟩

/-! ### The contract is inhabited -/

/-- A seed: `x0 = 0x1000`, `w2 = 5`, and the cell at `0x1000` holding 7. -/
def seed : MachineData :=
  { regs := (({} : Reg64s).setXReg .X0 0x1000#64).setXReg .X2 5#64
    dmem := (Int.toBytes 4 (7#32).toInt).At 0x1000 }

/-- The seed meets the precondition with the empty frame. -/
theorem loop_pre_seed : Pre 0x1000#64 7#32 5#32 Std.ExtHashMap.emp seed := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [Std.ExtHashMap.sep_emp]; rfl
  · intro i _; simp [seed]

/-- **A guarantee from the seed**: the theorem's precondition holds there, so its conclusion is
a real guarantee about a run. -/
theorem loop_seed [PACFunction] (R : SymbolResolver) :
    Guarantee machine R loop.toExecutable Stop
      (fun _ => True) (fun st => Post 0x1000#64 7#32 5#32 Std.ExtHashMap.emp st)
      ⟨seed, loop.toExecutable.addrOf 0⟩ :=
  loop_progressing (F := Std.ExtHashMap.emp) R (by decide) (by decide) seed loop_pre_seed

/-! ## Statement shapes

Each `Interp` lemma applies at the directives 20.15's builders emit (`AArch64Asm.Atomic.Code`
on its branch: `reg w r` is `.low (.reg r) w`, `zr w` is `.low .XZR w`, `baseOf a` is
`⟨.low (.reg a) .W64⟩`, `sh r` is `⟨reg w r, 0, .LSL⟩`), retyped here as literals, and gives the
successor states the blocks' proofs use, stated here in full: both outcomes of a
compare-and-swap, both successors of a reserved store-exclusive. A wrong width index or operand
wrapper, or a lemma that loses a successor, fails to build. -/

section Shapes

/-- 20.15's `reg w r`. -/
abbrev r (w : RegWidth) (x : XReg) : RegOrZr w := .low (.reg x) w
/-- 20.15's `zr w`. -/
abbrev zr (w : RegWidth) : RegOrZr w := .low .XZR w
/-- 20.15's `baseOf a`. -/
abbrev b (a : XReg) : BaseAddrExpr := ⟨.low (.reg a) .W64⟩
/-- 20.15's `sh r`. -/
abbrev sh {w : RegWidth} (x : XReg) : ShiftRegExpr w := ⟨r w x, 0, .LSL⟩

variable [PACFunction] {L : Kraken.Labels} {R : SymbolResolver} {s : MachineData}
  {q : Std.Rco Int64}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
  {P : MachineState → Prop} {A : BitVec 64} {bs : List UInt8} {Rest : DataMem → Prop}

/-- `ldxW .b1 false`: `ldxrb w1, [x0]`. -/
theorem shape_LDXRB (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) :
    (@Directive.interp L _ R (.instr ⟨.W32, .LDXRB (r .W32 .X1) (b .X0)⟩) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨A, 1, false, true⟩
        regs := s.regs.setRegOrZr (r .W32 .X1)
          ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32) }).All P :=
  Interp.ldxrb _ hA nofun htag hal hm hl

/-- `ldxW .b2 true`: `ldaxrh w1, [x0]`. -/
theorem shape_LDAXRH (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) :
    (@Directive.interp L _ R (.instr ⟨.W32, .LDAXRH (r .W32 .X1) (b .X0)⟩) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨A, 2, false, true⟩
        regs := s.regs.setRegOrZr (r .W32 .X1)
          ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32) }).All P :=
  Interp.ldaxrh _ hA nofun htag hal hm hl

/-- `ldxW .b8 false`: `ldxr x1, [x0]`. -/
theorem shape_LDXR (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 8)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 8) :
    (@Directive.interp L _ R (.instr ⟨.W64, .LDXR (r .W64 .X1) (b .X0)⟩) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨A, 8, false, true⟩
        regs := s.regs.setRegOrZr (r .W64 .X1) (BitVec.ofInt 64 (Int.ofBytes bs)) }).All P :=
  Interp.ldxr _ hA nofun htag hal hm hl

/-- `stxW .b1 true`: `stlxrb w3, w1, [x0]`, reserved: the pass and the failure. -/
theorem shape_STLXRB (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) (hkn : Known s A 1)
    (hres : Reserved (b .X0) 1 false s) :
    (@Directive.interp L _ R (.instr ⟨.W32, .STLXRB (r .W32 .X3) (r .W32 .X1) (b .X0)⟩) s q next
        jmp).All P =
      ((next { s with
          excl := .openAccess
          dmem := Mem.storeInt s.dmem A 1 ((s.regs.getRegOrZr (r .W32 .X1)).take 8).toInt
          regs := s.regs.setRegOrZr (r .W32 .X3) 0#32 }).All P ∧
        (next { s with
          excl := .openAccess
          regs := s.regs.setRegOrZr (r .W32 .X3) 1#32 }).All P) :=
  Interp.stlxrb _ _ hA nofun htag hal hm hl hkn hres rfl rfl

/-- `stxW .b8 false`: `stxr w3, x1, [x0]`, reserved: a W status with an X source. -/
theorem shape_STXR (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 8)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 8) (hkn : Known s A 8)
    (hres : Reserved (b .X0) 8 false s) :
    (@Directive.interp L _ R (.instr ⟨.W64, .STXR (r .W32 .X3) (r .W64 .X1) (b .X0)⟩) s q next
        jmp).All P =
      ((next { s with
          excl := .openAccess
          dmem := Mem.storeInt s.dmem A 8 (s.regs.getRegOrZr (r .W64 .X1)).toInt
          regs := s.regs.setRegOrZr (r .W32 .X3) 0#32 }).All P ∧
        (next { s with
          excl := .openAccess
          regs := s.regs.setRegOrZr (r .W32 .X3) 1#32 }).All P) :=
  Interp.stxr _ _ hA nofun htag hal hm hl hkn hres rfl rfl

/-- `stxW .b4 true`: `stlxr w3, w1, [x0]`, with the monitor open: the failure alone. -/
theorem shape_STLXR_open (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 4)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 4) (hexcl : s.excl = .openAccess) :
    (@Directive.interp L _ R (.instr ⟨.W32, .STLXR (r .W32 .X3) (r .W32 .X1) (b .X0)⟩) s q next
        jmp).All P =
      (next { s with
        excl := .openAccess
        regs := s.regs.setRegOrZr (r .W32 .X3) 1#32 }).All P :=
  Interp.stlxr_open _ _ hA nofun htag hal hm hl hexcl rfl rfl

/-- `casW .b2`: `cash w1, w2, [x0]`: the match stores, the mismatch does not. -/
theorem shape_CASH (o : AtomicOrder) (hA : (b .X0).eval s = A) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) :
    (@Directive.interp L _ R (.instr ⟨.W32, .CASH o (r .W32 .X1) (r .W32 .X2) (b .X0)⟩) s q next
        jmp).All P =
      if BitVec.ofInt 16 (Int.ofBytes bs) = (s.regs.getRegOrZr (r .W32 .X1)).take 16 then
        (next { s with
          dmem := Mem.storeInt s.dmem A 2 ((s.regs.getRegOrZr (r .W32 .X2)).take 16).toInt
          regs := s.regs.setRegOrZr (r .W32 .X1)
            ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32) }).All P
      else (next { s with
          regs := s.regs.setRegOrZr (r .W32 .X1)
            ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32) }).All P :=
  Interp.cash _ _ _ hA nofun hal hm hl

/-- `casW .b8`: `cas x1, x2, [x0]`. -/
theorem shape_CAS (o : AtomicOrder) (hA : (b .X0).eval s = A) (hal : Aligned A 8)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 8) :
    (@Directive.interp L _ R (.instr ⟨.W64, .CAS o (r .W64 .X1) (r .W64 .X2) (b .X0)⟩) s q next
        jmp).All P =
      if BitVec.ofInt 64 (Int.ofBytes bs) = s.regs.getRegOrZr (r .W64 .X1) then
        (next { s with
          dmem := Mem.storeInt s.dmem A 8 (s.regs.getRegOrZr (r .W64 .X2)).toInt
          regs := s.regs.setRegOrZr (r .W64 .X1) (BitVec.ofInt 64 (Int.ofBytes bs)) }).All P
      else (next { s with
          regs := s.regs.setRegOrZr (r .W64 .X1) (BitVec.ofInt 64 (Int.ofBytes bs)) }).All P :=
  Interp.cas _ _ _ hA nofun hal hm hl

/-- `lseW .b1`: `ldaddb w2, w1, [x0]` (any operation). -/
theorem shape_ATOMICB
    (op : AtomicOp) (o : AtomicOrder) (hA : (b .X0).eval s = A) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) :
    (@Directive.interp L _ R (.instr ⟨.W32, .ATOMICB op o (r .W32 .X2) (r .W32 .X1) (b .X0)⟩) s q
        next jmp).All P =
      (next { s with
        dmem := Mem.storeInt s.dmem A 1 (op.apply (BitVec.ofInt 8 (Int.ofBytes bs))
          ((s.regs.getRegOrZr (r .W32 .X2)).take 8)).toInt
        regs := s.regs.setRegOrZr (r .W32 .X1)
          ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32) }).All P :=
  Interp.atomicb _ _ _ _ hA nofun hal hm hl

/-- `lseW .b8`: `ldadd x2, x1, [x0]`. -/
theorem shape_ATOMIC (op : AtomicOp) (o : AtomicOrder) (hA : (b .X0).eval s = A) (hal : Aligned A 8)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 8) :
    (@Directive.interp L _ R (.instr ⟨.W64, .ATOMIC op o (r .W64 .X2) (r .W64 .X1) (b .X0)⟩) s q
        next jmp).All P =
      (next { s with
        dmem := Mem.storeInt s.dmem A 8 (op.apply (BitVec.ofInt 64 (Int.ofBytes bs))
          (s.regs.getRegOrZr (r .W64 .X2))).toInt
        regs := s.regs.setRegOrZr (r .W64 .X1) (BitVec.ofInt 64 (Int.ofBytes bs)) }).All P :=
  Interp.atomic _ _ _ _ hA nofun hal hm hl

/-- `ldarW .b2`: `ldarh w1, [x0]`. -/
theorem shape_LDARH
    (hA : (b .X0).eval s = A) (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = 2) :
    (@Directive.interp L _ R (.instr ⟨.W32, .LDARH (r .W32 .X1) (b .X0)⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr (r .W32 .X1)
        ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32)) }).All P :=
  Interp.ldarh _ hA nofun hal hm hl

/-- `ldaprW .b1`: `ldaprb w1, [x0]`. -/
theorem shape_LDAPRB
    (hA : (b .X0).eval s = A) (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = 1) :
    (@Directive.interp L _ R (.instr ⟨.W32, .LDAPRB (r .W32 .X1) (b .X0)⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr (r .W32 .X1)
        ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32)) }).All P :=
  Interp.ldaprb _ hA nofun hal hm hl

/-- `stlrW .b8`: `stlr x1, [x0]`. -/
theorem shape_STLR
    (hA : (b .X0).eval s = A) (hal : Aligned A 8) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = 8) :
    (@Directive.interp L _ R (.instr ⟨.W64, .STLR (r .W64 .X1) (b .X0)⟩) s q next jmp).All P =
      (next { s with
        dmem := Mem.storeInt s.dmem A 8 (s.regs.getRegOrZr (r .W64 .X1)).toInt }).All P :=
  Interp.stlr _ hA nofun hal hm hl

/-- `store16Loop`'s `ldaxp xzr, x2, [x0]`: the halves, the low one discarded. -/
theorem shape_LDAXP (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 16)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 16) :
    (@Directive.interp L _ R (.instr ⟨.W64, .LDAXP (zr .W64) (r .W64 .X2) (b .X0)⟩) s q next
        jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨A, 16, true, true⟩
        regs := (s.regs.setRegOrZr (zr .W64)
            ((BitVec.ofInt 128 (Int.ofBytes bs)).extractLsb' 0 64)).setRegOrZr (r .W64 .X2)
          ((BitVec.ofInt 128 (Int.ofBytes bs)).extractLsb' 64 64) }).All P :=
  Interp.ldaxp _ _ hA nofun htag rfl hal hm hl

/-- `stxp w3, x4, x5, [x0]`, reserved: the pass stores `x5 ++ x4` (`x4` at the lower
address), and the failure. -/
theorem shape_STXP (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 16)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 16) (hkn : Known s A 16)
    (hres : Reserved (b .X0) 16 true s) :
    (@Directive.interp L _ R (.instr ⟨.W64, .STXP (r .W32 .X3) (r .W64 .X4) (r .W64 .X5) (b .X0)⟩)
        s q next jmp).All P =
      ((next { s with
          excl := .openAccess
          dmem := Mem.storeInt s.dmem A 16
            (s.regs.getRegOrZr (r .W64 .X5) ++ s.regs.getRegOrZr (r .W64 .X4)).toInt
          regs := s.regs.setRegOrZr (r .W32 .X3) 0#32 }).All P ∧
        (next { s with
          excl := .openAccess
          regs := s.regs.setRegOrZr (r .W32 .X3) 1#32 }).All P) :=
  Interp.stxp _ _ _ hA nofun htag hal hm hl hkn hres rfl rfl

/-- `casp x2, x3, x4, x5, [x0]`: the match stores `x5 ++ x4`, the mismatch does not; both
load the halves into `x2`, `x3`. -/
theorem shape_CASP (o : AtomicOrder) (hA : (b .X0).eval s = A) (hal : Aligned A 16)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 16) :
    (@Directive.interp L _ R (.instr ⟨.W64, .CASP o (r .W64 .X2) (r .W64 .X3) (r .W64 .X4)
        (r .W64 .X5) (b .X0)⟩) s q next jmp).All P =
      if (BitVec.ofInt 128 (Int.ofBytes bs)).extractLsb' 0 64 = s.regs.getRegOrZr (r .W64 .X2) ∧
          (BitVec.ofInt 128 (Int.ofBytes bs)).extractLsb' 64 64 =
            s.regs.getRegOrZr (r .W64 .X3) then
        (next { s with
          dmem := Mem.storeInt s.dmem A 16 ((s.regs.getRegOrZr (r .W64 .X5) ++
            s.regs.getRegOrZr (r .W64 .X4)).setWidth 128).toInt
          regs := (s.regs.setRegOrZr (r .W64 .X2)
              ((BitVec.ofInt 128 (Int.ofBytes bs)).extractLsb' 0 64)).setRegOrZr (r .W64 .X3)
            ((BitVec.ofInt 128 (Int.ofBytes bs)).extractLsb' 64 64) }).All P
      else (next { s with
          regs := (s.regs.setRegOrZr (r .W64 .X2)
              ((BitVec.ofInt 128 (Int.ofBytes bs)).extractLsb' 0 64)).setRegOrZr (r .W64 .X3)
            ((BitVec.ofInt 128 (Int.ofBytes bs)).extractLsb' 64 64) }).All P :=
  Interp.casp _ _ _ _ _ hA nofun hal hm hl

/-! The data processing and the fences. These lemmas hold by `rfl`, so the stated right-hand
side is itself the equation the blocks' proofs use. -/

/-- `cmpW .b1`: `cmp w1, w2, uxtb`. -/
theorem shape_SUBS_e
    : (@Directive.interp L _ R (.instr ⟨.W32, .SUBS_e (zr .W32) (.low (.reg .X1) .W32)
    (.ext { reg := ⟨.W32, r .W32 .X2⟩, ext := { type := .UXTB, amount := .E0 } })⟩) s q next
      jmp).All P =
    (next { s with
      status := StatusFlags.subs (s.regs.getRegOrSp (.low (.reg .X1) .W32) -
          BitVec.ofInt 32 ((s.regs.getRegOrZr64 (r .W32 .X2).base).apply_extend
            { type := .UXTB, amount := .E0 }))
        (s.regs.getRegOrSp (.low (.reg .X1) .W32))
        (BitVec.ofInt 32 ((s.regs.getRegOrZr64 (r .W32 .X2).base).apply_extend
          { type := .UXTB, amount := .E0 })) }).All P :=
  Interp.cmp_ext _ _

/-- `cmpW .b8`: `cmp x1, x2`. -/
theorem shape_SUBS_s
    : (@Directive.interp L _ R (.instr ⟨.W64, .SUBS_s (zr .W64) (r .W64 .X1) (sh .X2)⟩) s q
    next jmp).All P =
    (next { s with
      status := StatusFlags.subs (s.regs.getRegOrZr (r .W64 .X1) - (sh .X2).interp s.regs q)
        (s.regs.getRegOrZr (r .W64 .X1)) ((sh .X2).interp s.regs q) }).All P :=
  Interp.cmp_reg _ _

/-- `cmpP`'s `ccmp x1, x2, #0, eq`. -/
theorem shape_CCMP_reg
    : (@Directive.interp L _ R (.instr ⟨.W64, .CCMP_reg (r .W64 .X1) (r .W64 .X2) 0 .EQ⟩) s q
    next jmp).All P =
    (next { s with status := (if CondCode.EQ.interp s.status then
      StatusFlags.subs (s.regs.getRegOrZr (r .W64 .X1) - s.regs.getRegOrZr (r .W64 .X2))
        (s.regs.getRegOrZr (r .W64 .X1)) (s.regs.getRegOrZr (r .W64 .X2))
      else StatusFlags.ofNat 0) }).All P :=
  Interp.ccmp_reg _ _ _ _

/-- `op16 .add`'s `adds x1, x2, x3`. -/
theorem shape_ADDS_s
    : (@Directive.interp L _ R (.instr ⟨.W64, .ADDS_s (r .W64 .X1) (r .W64 .X2) (sh .X3)⟩) s q
    next jmp).All P =
    (next { s with
      regs := s.regs.setRegOrZr (r .W64 .X1)
        (s.regs.getRegOrZr (r .W64 .X2) + (sh .X3).interp s.regs q)
      status := StatusFlags.adds (s.regs.getRegOrZr (r .W64 .X2) + (sh .X3).interp s.regs q)
        (s.regs.getRegOrZr (r .W64 .X2)) ((sh .X3).interp s.regs q) }).All P :=
  Interp.adds_reg _ _ _

/-- `op16 .add`'s `adc x1, x2, x3`. -/
theorem shape_ADC
    : (@Directive.interp L _ R (.instr ⟨.W64, .ADC (r .W64 .X1) (r .W64 .X2) (r .W64 .X3)⟩) s q
    next jmp).All P =
    (next { s with regs := s.regs.setRegOrZr (r .W64 .X1) (s.regs.getRegOrZr (r .W64 .X2) +
      s.regs.getRegOrZr (r .W64 .X3) + BitVec.ofNat 64 s.status.c.toNat) }).All P :=
  Interp.adc _ _ _

/-- `op16 .sub`'s `sbc x1, x2, x3`. -/
theorem shape_SBC
    : (@Directive.interp L _ R (.instr ⟨.W64, .SBC (r .W64 .X1) (r .W64 .X2) (r .W64 .X3)⟩) s q
    next jmp).All P =
    (next { s with regs := s.regs.setRegOrZr (r .W64 .X1) (s.regs.getRegOrZr (r .W64 .X2) -
      s.regs.getRegOrZr (r .W64 .X3) - BitVec.ofNat 64 (!s.status.c).toNat) }).All P :=
  Interp.sbc _ _ _

/-- `mvnR .W32`: `orn w1, wzr, w2`. -/
theorem shape_ORN_s
    : (@Directive.interp L _ R (.instr ⟨.W32, .ORN_s (r .W32 .X1) (zr .W32) (sh .X2)⟩) s q
    next jmp).All P =
    (next { s with regs := (s.regs.setRegOrZr (r .W32 .X1)
      (s.regs.getRegOrZr (zr .W32) ||| ~~~((sh .X2).interp s.regs q))) }).All P :=
  Interp.orn_reg _ _ _

/-- `.xor`: `eor w1, w2, w3`. -/
theorem shape_EOR_s
    : (@Directive.interp L _ R (.instr ⟨.W32, .EOR_s (r .W32 .X1) (r .W32 .X2) (sh .X3)⟩) s q
    next jmp).All P =
    (next { s with regs := (s.regs.setRegOrZr (r .W32 .X1)
      (s.regs.getRegOrZr (r .W32 .X2) ^^^ (sh .X3).interp s.regs q)) }).All P :=
  Interp.eor_reg _ _ _

/-- `csetEq`: `csinc w1, wzr, wzr, ne`. -/
theorem shape_CSINC
    : (@Directive.interp L _ R (.instr ⟨.W32, .CSINC (r .W32 .X1) (zr .W32) (zr .W32) .NE⟩) s
    q next jmp).All P =
    (next { s with regs := (s.regs.setRegOrZr (r .W32 .X1) (if CondCode.NE.interp s.status then
      s.regs.getRegOrZr (zr .W32) else s.regs.getRegOrZr (zr .W32) + 1#32)) }).All P :=
  Interp.csinc _ _ _ _

/-- The fence `dmb ishld`. -/
theorem shape_DMB : (@Directive.interp L _ R (.instr ⟨.W64, .DMB .ISHLD⟩) s q next jmp).All P =
    (next s).All P :=
  Interp.dmb _

/-- `clrex`. -/
theorem shape_CLREX : (@Directive.interp L _ R (.instr ⟨.W64, .CLREX⟩) s q next jmp).All P =
    (next { s with excl := .openAccess }).All P :=
  Interp.clrex

/-! The remaining forms the builders emit. -/

/-- 20.15's `at0 a`, `[a]` for the plain loads and stores. -/
abbrev at0 (a : XReg) : AddrExpr :=
  { base := .low (.reg a) .W64, off := .imm { imm := .int64 0, index := none } }

/-- `ldxW .b2 false`: `ldxrh w1, [x0]`. -/
theorem shape_LDXRH (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) :
    (@Directive.interp L _ R (.instr ⟨.W32, .LDXRH (r .W32 .X1) (b .X0)⟩) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨A, 2, false, true⟩
        regs := s.regs.setRegOrZr (r .W32 .X1)
          ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32) }).All P :=
  Interp.ldxrh _ hA nofun htag hal hm hl

/-- `ldxW .b1 true`: `ldaxrb w1, [x0]`. -/
theorem shape_LDAXRB (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) :
    (@Directive.interp L _ R (.instr ⟨.W32, .LDAXRB (r .W32 .X1) (b .X0)⟩) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨A, 1, false, true⟩
        regs := s.regs.setRegOrZr (r .W32 .X1)
          ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32) }).All P :=
  Interp.ldaxrb _ hA nofun htag hal hm hl

/-- `ldxW .b4 true`: `ldaxr w1, [x0]`. -/
theorem shape_LDAXR (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 4)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 4) :
    (@Directive.interp L _ R (.instr ⟨.W32, .LDAXR (r .W32 .X1) (b .X0)⟩) s q next jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨A, 4, false, true⟩
        regs := s.regs.setRegOrZr (r .W32 .X1) (BitVec.ofInt 32 (Int.ofBytes bs)) }).All P :=
  Interp.ldaxr _ hA nofun htag hal hm hl

/-- `ldxp false`: `ldxp x1, x2, [x0]`. -/
theorem shape_LDXP (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 16)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 16) :
    (@Directive.interp L _ R (.instr ⟨.W64, .LDXP (r .W64 .X1) (r .W64 .X2) (b .X0)⟩) s q next
        jmp).All P =
      (next { s with
        excl := .exclusiveAccess ⟨A, 16, true, true⟩
        regs := (s.regs.setRegOrZr (r .W64 .X1)
            ((BitVec.ofInt 128 (Int.ofBytes bs)).extractLsb' 0 64)).setRegOrZr (r .W64 .X2)
          ((BitVec.ofInt 128 (Int.ofBytes bs)).extractLsb' 64 64) }).All P :=
  Interp.ldxp _ _ hA nofun htag rfl hal hm hl

/-- The pass of a store-exclusive of `n` bytes of `v` with status `w3`. -/
abbrev pass (s : MachineData) (A : BitVec 64) (n : Nat) {k : Nat} (v : BitVec k) :
    MachineData :=
  { s with
    excl := .openAccess
    dmem := Mem.storeInt s.dmem A n v.toInt
    regs := s.regs.setRegOrZr (r .W32 .X3) 0#32 }

/-- The failure of a store-exclusive with status `w3`. -/
abbrev fail (s : MachineData) : MachineData :=
  { s with
    excl := .openAccess
    regs := s.regs.setRegOrZr (r .W32 .X3) 1#32 }

/-- `stxW .b1 false`: `stxrb w3, w1, [x0]`, reserved. -/
theorem shape_STXRB (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) (hkn : Known s A 1)
    (hres : Reserved (b .X0) 1 false s) :
    (@Directive.interp L _ R (.instr ⟨.W32, .STXRB (r .W32 .X3) (r .W32 .X1) (b .X0)⟩) s q next
        jmp).All P =
      ((next (pass s A 1 ((s.regs.getRegOrZr (r .W32 .X1)).take 8))).All P ∧
        (next (fail s)).All P) :=
  Interp.stxrb _ _ hA nofun htag hal hm hl hkn hres rfl rfl

/-- `stxW .b2 false`: `stxrh w3, w1, [x0]`, reserved. -/
theorem shape_STXRH (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) (hkn : Known s A 2)
    (hres : Reserved (b .X0) 2 false s) :
    (@Directive.interp L _ R (.instr ⟨.W32, .STXRH (r .W32 .X3) (r .W32 .X1) (b .X0)⟩) s q next
        jmp).All P =
      ((next (pass s A 2 ((s.regs.getRegOrZr (r .W32 .X1)).take 16))).All P ∧
        (next (fail s)).All P) :=
  Interp.stxrh _ _ hA nofun htag hal hm hl hkn hres rfl rfl

/-- `stxW .b2 true`: `stlxrh w3, w1, [x0]`, reserved. -/
theorem shape_STLXRH (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) (hkn : Known s A 2)
    (hres : Reserved (b .X0) 2 false s) :
    (@Directive.interp L _ R (.instr ⟨.W32, .STLXRH (r .W32 .X3) (r .W32 .X1) (b .X0)⟩) s q next
        jmp).All P =
      ((next (pass s A 2 ((s.regs.getRegOrZr (r .W32 .X1)).take 16))).All P ∧
        (next (fail s)).All P) :=
  Interp.stlxrh _ _ hA nofun htag hal hm hl hkn hres rfl rfl

/-- `stxW .b8 true`: `stlxr w3, x1, [x0]`, reserved. -/
theorem shape_STLXR (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 8)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 8) (hkn : Known s A 8)
    (hres : Reserved (b .X0) 8 false s) :
    (@Directive.interp L _ R (.instr ⟨.W64, .STLXR (r .W32 .X3) (r .W64 .X1) (b .X0)⟩) s q next
        jmp).All P =
      ((next (pass s A 8 (s.regs.getRegOrZr (r .W64 .X1)))).All P ∧ (next (fail s)).All P) :=
  Interp.stlxr _ _ hA nofun htag hal hm hl hkn hres rfl rfl

/-- `stxp true`: `stlxp w3, x4, x5, [x0]`, reserved. -/
theorem shape_STLXP (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 16)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 16) (hkn : Known s A 16)
    (hres : Reserved (b .X0) 16 true s) :
    (@Directive.interp L _ R
        (.instr ⟨.W64, .STLXP (r .W32 .X3) (r .W64 .X4) (r .W64 .X5) (b .X0)⟩) s q next jmp).All P =
      ((next (pass s A 16
          (s.regs.getRegOrZr (r .W64 .X5) ++ s.regs.getRegOrZr (r .W64 .X4)))).All P ∧
        (next (fail s)).All P) :=
  Interp.stlxp _ _ _ hA nofun htag hal hm hl hkn hres rfl rfl

/-- `casW .b1`: `casb w1, w2, [x0]`. -/
theorem shape_CASB (o : AtomicOrder) (hA : (b .X0).eval s = A) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) :
    (@Directive.interp L _ R (.instr ⟨.W32, .CASB o (r .W32 .X1) (r .W32 .X2) (b .X0)⟩) s q next
        jmp).All P =
      if BitVec.ofInt 8 (Int.ofBytes bs) = (s.regs.getRegOrZr (r .W32 .X1)).take 8 then
        (next { s with
          dmem := Mem.storeInt s.dmem A 1 ((s.regs.getRegOrZr (r .W32 .X2)).take 8).toInt
          regs := s.regs.setRegOrZr (r .W32 .X1)
            ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32) }).All P
      else (next { s with
          regs := s.regs.setRegOrZr (r .W32 .X1)
            ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32) }).All P :=
  Interp.casb _ _ _ hA nofun hal hm hl

/-- `lseW .b2`: `ldaddh w2, w1, [x0]` (any operation). -/
theorem shape_ATOMICH (op : AtomicOp) (o : AtomicOrder) (hA : (b .X0).eval s = A)
    (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) :
    (@Directive.interp L _ R (.instr ⟨.W32, .ATOMICH op o (r .W32 .X2) (r .W32 .X1) (b .X0)⟩) s q
        next jmp).All P =
      (next { s with
        dmem := Mem.storeInt s.dmem A 2 (op.apply (BitVec.ofInt 16 (Int.ofBytes bs))
          ((s.regs.getRegOrZr (r .W32 .X2)).take 16)).toInt
        regs := s.regs.setRegOrZr (r .W32 .X1)
          ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32) }).All P :=
  Interp.atomich _ _ _ _ hA nofun hal hm hl

/-- `ldarW .b4`: `ldar w1, [x0]`. -/
theorem shape_LDAR (hA : (b .X0).eval s = A) (hal : Aligned A 4)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 4) :
    (@Directive.interp L _ R (.instr ⟨.W32, .LDAR (r .W32 .X1) (b .X0)⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr (r .W32 .X1)
        (BitVec.ofInt 32 (Int.ofBytes bs))) }).All P :=
  Interp.ldar _ hA nofun hal hm hl

/-- `ldarW .b1`: `ldarb w1, [x0]`. -/
theorem shape_LDARB (hA : (b .X0).eval s = A) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) :
    (@Directive.interp L _ R (.instr ⟨.W32, .LDARB (r .W32 .X1) (b .X0)⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr (r .W32 .X1)
        ((BitVec.ofInt 8 (Int.ofBytes bs)).zeroExtend 32)) }).All P :=
  Interp.ldarb _ hA nofun hal hm hl

/-- `ldaprW .b8`: `ldapr x1, [x0]`. -/
theorem shape_LDAPR (hA : (b .X0).eval s = A) (hal : Aligned A 8)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 8) :
    (@Directive.interp L _ R (.instr ⟨.W64, .LDAPR (r .W64 .X1) (b .X0)⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr (r .W64 .X1)
        (BitVec.ofInt 64 (Int.ofBytes bs))) }).All P :=
  Interp.ldapr _ hA nofun hal hm hl

/-- `ldaprW .b2`: `ldaprh w1, [x0]`. -/
theorem shape_LDAPRH (hA : (b .X0).eval s = A) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) :
    (@Directive.interp L _ R (.instr ⟨.W32, .LDAPRH (r .W32 .X1) (b .X0)⟩) s q next jmp).All P =
      (next { s with regs := (s.regs.setRegOrZr (r .W32 .X1)
        ((BitVec.ofInt 16 (Int.ofBytes bs)).zeroExtend 32)) }).All P :=
  Interp.ldaprh _ hA nofun hal hm hl

/-- `stlrW .b1`: `stlrb w1, [x0]`. -/
theorem shape_STLRB (hA : (b .X0).eval s = A) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) :
    (@Directive.interp L _ R (.instr ⟨.W32, .STLRB (r .W32 .X1) (b .X0)⟩) s q next jmp).All P =
      (next { s with dmem := (Mem.storeInt s.dmem A 1
        ((s.regs.getRegOrZr (r .W32 .X1)).take 8).toInt) }).All P :=
  Interp.stlrb _ hA nofun hal hm hl

/-- `stlrW .b2`: `stlrh w1, [x0]`. -/
theorem shape_STLRH (hA : (b .X0).eval s = A) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) :
    (@Directive.interp L _ R (.instr ⟨.W32, .STLRH (r .W32 .X1) (b .X0)⟩) s q next jmp).All P =
      (next { s with dmem := (Mem.storeInt s.dmem A 2
        ((s.regs.getRegOrZr (r .W32 .X1)).take 16).toInt) }).All P :=
  Interp.stlrh _ hA nofun hal hm hl

/-- `ldrW .b4`: `ldr w1, [x0]`. -/
theorem shape_LDR (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs (.reg .X0) 0 none)) ⋆ Rest)
    (hl : bs.length = 4) :
    (@Directive.interp L _ R (.instr ⟨.W32, .LDR (r .W32 .X1) (.addr (at0 .X0))⟩) s q next
        jmp).All P =
      (next { s with regs := ((immWb s.regs (.reg .X0) 0 none).setRegOrZr (r .W32 .X1)
        (BitVec.ofInt 32 (Int.ofBytes bs))) }).All P :=
  Interp.ldr _ _ nofun hm hl

/-- `ldrW .b1`: `ldrb w1, [x0]`. -/
theorem shape_LDRB (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs (.reg .X0) 0 none)) ⋆ Rest)
    (hl : bs.length = 1) :
    (@Directive.interp L _ R (.instr ⟨.W32, .LDRB (r .W32 .X1) (at0 .X0)⟩) s q next jmp).All P =
      (next { s with regs := ((immWb s.regs (.reg .X0) 0 none).setRegOrZr (r .W32 .X1)
        ((BitVec.ofInt 8 (Int.ofBytes bs)).setWidth 32)) }).All P :=
  Interp.ldrb _ _ nofun hm hl

/-- `ldrW .b2`: `ldrh w1, [x0]`. -/
theorem shape_LDRH (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs (.reg .X0) 0 none)) ⋆ Rest)
    (hl : bs.length = 2) :
    (@Directive.interp L _ R (.instr ⟨.W32, .LDRH (r .W32 .X1) (at0 .X0)⟩) s q next jmp).All P =
      (next { s with regs := ((immWb s.regs (.reg .X0) 0 none).setRegOrZr (r .W32 .X1)
        ((BitVec.ofInt 16 (Int.ofBytes bs)).setWidth 32)) }).All P :=
  Interp.ldrh _ _ nofun hm hl

/-- `strW .b8`: `str x1, [x0]`. -/
theorem shape_STR (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs (.reg .X0) 0 none)) ⋆ Rest)
    (hl : bs.length = 8) :
    (@Directive.interp L _ R (.instr ⟨.W64, .STR (r .W64 .X1) (at0 .X0)⟩) s q next jmp).All P =
      (next { s with
        regs := immWb s.regs (.reg .X0) 0 none
        dmem := Mem.storeInt s.dmem (immAddr s.regs (.reg .X0) 0 none) 8
          (s.regs.getRegOrZr (r .W64 .X1)).toInt }).All P :=
  Interp.str _ _ nofun hm hl

/-- `strW .b1`: `strb w1, [x0]`. -/
theorem shape_STRB (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs (.reg .X0) 0 none)) ⋆ Rest)
    (hl : bs.length = 1) :
    (@Directive.interp L _ R (.instr ⟨.W32, .STRB (r .W32 .X1) (at0 .X0)⟩) s q next jmp).All P =
      (next { s with
        regs := immWb s.regs (.reg .X0) 0 none
        dmem := Mem.storeInt s.dmem (immAddr s.regs (.reg .X0) 0 none) 1
          ((s.regs.getRegOrZr (r .W32 .X1)).setWidth 8).toInt }).All P :=
  Interp.strb _ _ nofun hm hl

/-- `strW .b2`: `strh w1, [x0]`. -/
theorem shape_STRH (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs (.reg .X0) 0 none)) ⋆ Rest)
    (hl : bs.length = 2) :
    (@Directive.interp L _ R (.instr ⟨.W32, .STRH (r .W32 .X1) (at0 .X0)⟩) s q next jmp).All P =
      (next { s with
        regs := immWb s.regs (.reg .X0) 0 none
        dmem := Mem.storeInt s.dmem (immAddr s.regs (.reg .X0) 0 none) 2
          ((s.regs.getRegOrZr (r .W32 .X1)).setWidth 16).toInt }).All P :=
  Interp.strh _ _ nofun hm hl

/-- `ldpP`: `ldp x2, x3, [x0]`. -/
theorem shape_LDP {bs₂ : List UInt8}
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs (.reg .X0) 0 none)) ⋆
      Eq (bs₂.At (immAddr s.regs (.reg .X0) 0 none + BitVec.ofNat 64 8)) ⋆ Rest)
    (hl : bs.length = 8) (hl₂ : bs₂.length = 8) :
    (@Directive.interp L _ R (.instr ⟨.W64, .LDP (r .W64 .X2) (r .W64 .X3) (at0 .X0)⟩) s q next
        jmp).All P =
      (next { s with regs := (((immWb s.regs (.reg .X0) 0 none).setRegOrZr (r .W64 .X2)
        (BitVec.ofInt 64 (Int.ofBytes bs))).setRegOrZr (r .W64 .X3)
        (BitVec.ofInt 64 (Int.ofBytes bs₂))) }).All P :=
  Interp.ldp _ _ _ nofun hm hl hl₂

/-- `stpP`: `stp x2, x3, [x0]`. -/
theorem shape_STP {bs₂ : List UInt8}
    (hm : s.dmem =⋆ Eq (bs.At (immAddr s.regs (.reg .X0) 0 none)) ⋆
      Eq (bs₂.At (immAddr s.regs (.reg .X0) 0 none + BitVec.ofNat 64 8)) ⋆ Rest)
    (hl : bs.length = 8) (hl₂ : bs₂.length = 8) :
    (@Directive.interp L _ R (.instr ⟨.W64, .STP (r .W64 .X2) (r .W64 .X3) (at0 .X0)⟩) s q next
        jmp).All P =
      (next { s with
        regs := immWb s.regs (.reg .X0) 0 none
        dmem := Mem.storeInt (Mem.storeInt s.dmem (immAddr s.regs (.reg .X0) 0 none) 8
            (s.regs.getRegOrZr (r .W64 .X2)).toInt)
          (immAddr s.regs (.reg .X0) 0 none + BitVec.ofNat 64 8) 8
          (s.regs.getRegOrZr (r .W64 .X3)).toInt }).All P :=
  Interp.stp _ _ _ nofun hm hl hl₂

/-- `opIns .add`: `add w1, w2, w3`. -/
theorem shape_ADD_s : (@Directive.interp L _ R
    (.instr ⟨.W32, .ADD_s (r .W32 .X1) (r .W32 .X2) (sh .X3)⟩) s q next jmp).All P =
    (next { s with regs := (s.regs.setRegOrZr (r .W32 .X1)
      (s.regs.getRegOrZr (r .W32 .X2) + (sh .X3).interp s.regs q)) }).All P :=
  Interp.add_reg _ _ _

/-- `negR`: `sub w1, wzr, w2`. -/
theorem shape_SUB_s : (@Directive.interp L _ R
    (.instr ⟨.W32, .SUB_s (r .W32 .X1) (zr .W32) (sh .X2)⟩) s q next jmp).All P =
    (next { s with regs := (s.regs.setRegOrZr (r .W32 .X1)
      (s.regs.getRegOrZr (zr .W32) - (sh .X2).interp s.regs q)) }).All P :=
  Interp.sub_reg _ _ _

/-- `op16 .sub`'s `subs x1, x2, x3`, which writes its destination. -/
theorem shape_SUBS_s_dst : (@Directive.interp L _ R
    (.instr ⟨.W64, .SUBS_s (r .W64 .X1) (r .W64 .X2) (sh .X3)⟩) s q next jmp).All P =
    (next { s with
      regs := s.regs.setRegOrZr (r .W64 .X1)
        (s.regs.getRegOrZr (r .W64 .X2) - (sh .X3).interp s.regs q)
      status := StatusFlags.subs (s.regs.getRegOrZr (r .W64 .X2) - (sh .X3).interp s.regs q)
        (s.regs.getRegOrZr (r .W64 .X2)) ((sh .X3).interp s.regs q) }).All P :=
  Interp.subs_reg _ _ _

/-- `opIns .and`: `and w1, w2, w3`. -/
theorem shape_AND_s : (@Directive.interp L _ R
    (.instr ⟨.W32, .AND_s (r .W32 .X1) (r .W32 .X2) (sh .X3)⟩) s q next jmp).All P =
    (next { s with regs := (s.regs.setRegOrZr (r .W32 .X1)
      (s.regs.getRegOrZr (r .W32 .X2) &&& (sh .X3).interp s.regs q)) }).All P :=
  Interp.and_reg _ _ _

/-- `movR`: `orr w1, wzr, w2`. -/
theorem shape_ORR_s : (@Directive.interp L _ R
    (.instr ⟨.W32, .ORR_s (r .W32 .X1) (zr .W32) (sh .X2)⟩) s q next jmp).All P =
    (next { s with regs := (s.regs.setRegOrZr (r .W32 .X1)
      (s.regs.getRegOrZr (zr .W32) ||| (sh .X2).interp s.regs q)) }).All P :=
  Interp.orr_reg _ _ _

/-- The 16-byte compare-exchange's `csel x1, x2, x3, eq`. -/
theorem shape_CSEL : (@Directive.interp L _ R
    (.instr ⟨.W64, .CSEL (r .W64 .X1) (r .W64 .X2) (r .W64 .X3) .EQ⟩) s q next jmp).All P =
    (next { s with regs := (s.regs.setRegOrZr (r .W64 .X1) (if CondCode.EQ.interp s.status then
      s.regs.getRegOrZr (r .W64 .X2) else s.regs.getRegOrZr (r .W64 .X3))) }).All P :=
  Interp.csel _ _ _ _

/-- `movImm`: `mov w1, #1` (`movz`). -/
theorem shape_MOVZ : (@Directive.interp L _ R
    (.instr ⟨.W32, .MOVZ (r .W32 .X1) (.int64 (.ofNat 1)) .LSL0⟩) s q next jmp).All P =
    (next { s with regs := (s.regs.setRegOrZr (r .W32 .X1)
      ((BitVec.ofInt 32 (Int64.ofNat 1).toInt &&& 0xFFFF#32) <<<
        (MovShift.LSL0 : MovShift .W32).toNat)) }).All P :=
  Interp.movz _ _ _

/-- `bAlways`: `b done`. -/
theorem shape_B : (@Directive.interp L _ R (.instr ⟨.W64, .B (.label "done")⟩) s q next jmp).All P =
    (jmp (@ConstExpr.evalBranchTarget L R (.label "done") q) s).All P :=
  Interp.b _

/-- `bcond`: `b.ne fail`. -/
theorem shape_B_cond :
    (@Directive.interp L _ R (.instr ⟨.W64, .B_cond .NE (.label "fail")⟩) s q next jmp).All P =
      if CondCode.NE.interp s.status then
        (jmp (@ConstExpr.evalBranchTarget L R (.label "fail") q) s).All P
      else (next s).All P :=
  Interp.b_cond _ _

/-- `cbnzW`: `cbnz w3, retry`. -/
theorem shape_CBNZ :
    (@Directive.interp L _ R (.instr ⟨.W32, .CBNZ (r .W32 .X3) (.label "retry")⟩) s q next
        jmp).All P =
      if s.regs.getRegOrZr (r .W32 .X3) ≠ 0 then
        (jmp (@ConstExpr.evalBranchTarget L R (.label "retry") q) s).All P
      else (next s).All P :=
  Interp.cbnz _ _

/-! ### Every emitted opcode has a shape test

`emitted` is every opcode 20.15's builders emit: the operations of the instructions of every
block of its matrix on every path (`A64AtomicTests.blocks`), each named by the constructor of
Kraken's `Operation` it is (the head constant of its `toExpr`). The guard below fails unless
each such `Operation.OP` has a theorem `shape_OP` here whose statement names it, so that a test
stated for one opcode (such as `ldxr`) cannot stand for another with the same semantics
(`ldaxr`), and an opcode the builders start to emit fails the build until it has one. -/

open Lean in
/-- The opcodes 20.15's builders emit, as constructors of `Kraken.AArch64.Operation`. -/
def emitted : List Name :=
  (A64AtomicTests.blocks.flatMap fun b => b.prog.filterMap fun
    | .instr i => some (toExpr i.operation).getAppFn.constName!
    | _ => none).eraseDups

open Lean in
/-- The opcodes of `ops` with no theorem `shape_OP` in `A64AtomicStepTests` whose statement
names `Kraken.AArch64.Operation.OP`. -/
def missingShapes (env : Environment) (ops : List Name) : List Name :=
  ops.filter fun op =>
    match env.find? (`A64AtomicStepTests ++ Name.mkSimple ("shape_" ++ op.getString!)) with
    | some ci => !ci.type.getUsedConstants.contains op
    | none => true

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  -- The list is the builders' own: it has the forms of each family.
  for op in [``Operation.LDAXR, ``Operation.CASP, ``Operation.STLXP, ``Operation.LDRB] do
    unless emitted.contains op do throwError "the builders emit no {op}"
  let missing := missingShapes env emitted
  unless missing.isEmpty do throwError "no shape test for {missing}"
  -- The guard itself: an opcode with no test, and a test whose statement names another opcode
  -- (`shape_LDXRB` read as `LDXR`'s), are both reported.
  unless missingShapes env [``Operation.BRK] == [``Operation.BRK] do
    throwError "guard missed a gap"
  unless missingShapes env [``Operation.LDXRB] == [] do throwError "guard missed a present test"
  let renamed := env.find? `A64AtomicStepTests.shape_LDXRB |>.map fun ci =>
    ci.type.getUsedConstants.contains ``Operation.LDXR
  unless renamed == some false do throwError "guard would accept a confused opcode"

end Shapes

end A64AtomicStepTests
