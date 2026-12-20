/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Retry
import AArch64Asm.Atomic.Cell
import AArch64Asm.Effect
import VerifiedAsm.Progressing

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
* **statement shapes**: the `Interp` lemmas at the directives 20.15's builders emit.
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
theorem body (R : SymbolResolver) {A : BitVec 64} {v d : BitVec 32} {F : DataMem → Prop}
    (hal : Aligned A 4) (htag : tagged A = false) (n : Nat) (x : MachineState)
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
theorem loop_progressing (R : SymbolResolver) {A : BitVec 64} {v d : BitVec 32}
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
theorem loop_seed (R : SymbolResolver) :
    Guarantee machine (ResolverMachine.withResolver (M := machine) loop.toExecutable R) Stop
      (fun _ => True) (fun st => Post 0x1000#64 7#32 5#32 Std.ExtHashMap.emp st)
      ⟨seed, loop.toExecutable.addrOf 0⟩ :=
  loop_progressing (F := Std.ExtHashMap.emp) R (by decide) (by decide) seed loop_pre_seed

/-! ## Statement shapes

Each `Interp` lemma applies at the directives 20.15's builders emit (`AArch64Asm.Atomic.Code`
on its branch: `reg w r` is `.low (.reg r) w`, `zr w` is `.low .XZR w`, `baseOf a` is
`⟨.low (.reg a) .W64⟩`, `sh r` is `⟨reg w r, 0, .LSL⟩`), retyped here as literals, so that a
wrong width index or operand wrapper fails to build. -/

section Shapes

/-- 20.15's `reg w r`. -/
abbrev r (w : RegWidth) (x : XReg) : RegOrZr w := .low (.reg x) w
/-- 20.15's `zr w`. -/
abbrev zr (w : RegWidth) : RegOrZr w := .low .XZR w
/-- 20.15's `baseOf a`. -/
abbrev b (a : XReg) : BaseAddrExpr := ⟨.low (.reg a) .W64⟩
/-- 20.15's `sh r`. -/
abbrev sh {w : RegWidth} (x : XReg) : ShiftRegExpr w := ⟨r w x, 0, .LSL⟩

variable {L : Kraken.Labels} {R : SymbolResolver} {s : MachineData} {q : Std.Rco Int64}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
  {P : MachineState → Prop} {A : BitVec 64} {bs : List UInt8} {Rest : DataMem → Prop}

/-- The directive's `Effects.All` has an equation. -/
abbrev HasEq (L : Kraken.Labels) (R : SymbolResolver) (d : Directive) (s : MachineData)
    (q : Std.Rco Int64) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (P : MachineState → Prop) : Prop :=
  ∃ E : Prop, (@Directive.interp L R d s q next jmp).All P = E

/-- `ldxW .b1 false`: `ldxrb w1, [x0]`. -/
example (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) :
    HasEq L R (.instr ⟨.W32, .LDXRB (r .W32 .X1) (b .X0)⟩) s q next jmp P :=
  ⟨_, Interp.ldxrb _ hA nofun htag hal hm hl⟩

/-- `ldxW .b2 true`: `ldaxrh w1, [x0]`. -/
example (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) :
    HasEq L R (.instr ⟨.W32, .LDAXRH (r .W32 .X1) (b .X0)⟩) s q next jmp P :=
  ⟨_, Interp.ldaxrh _ hA nofun htag hal hm hl⟩

/-- `ldxW .b8 false`: `ldxr x1, [x0]`. -/
example (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 8)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 8) :
    HasEq L R (.instr ⟨.W64, .LDXR (r .W64 .X1) (b .X0)⟩) s q next jmp P :=
  ⟨_, Interp.ldxr _ hA nofun htag hal hm hl⟩

/-- `stxW .b1 true`: `stlxrb w3, w1, [x0]`, reserved. -/
example (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) (hkn : Known s A 1)
    (hres : Reserved (b .X0) 1 false s) :
    HasEq L R (.instr ⟨.W32, .STLXRB (r .W32 .X3) (r .W32 .X1) (b .X0)⟩) s q next jmp P :=
  ⟨_, Interp.stlxrb _ _ hA nofun htag hal hm hl hkn hres rfl rfl⟩

/-- `stxW .b8 false`: `stxr w3, x1, [x0]`, reserved: a W status with an X source. -/
example (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 8)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 8) (hkn : Known s A 8)
    (hres : Reserved (b .X0) 8 false s) :
    HasEq L R (.instr ⟨.W64, .STXR (r .W32 .X3) (r .W64 .X1) (b .X0)⟩) s q next jmp P :=
  ⟨_, Interp.stxr _ _ hA nofun htag hal hm hl hkn hres rfl rfl⟩

/-- `stxW .b4 true`: `stlxr w3, w1, [x0]`, with the monitor open. -/
example (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 4)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 4) (hexcl : s.excl = .openAccess) :
    HasEq L R (.instr ⟨.W32, .STLXR (r .W32 .X3) (r .W32 .X1) (b .X0)⟩) s q next jmp P :=
  ⟨_, Interp.stlxr_open _ _ hA nofun htag hal hm hl hexcl rfl rfl⟩

/-- `casW .b2`: `cash w1, w2, [x0]`. -/
example (o : AtomicOrder) (hA : (b .X0).eval s = A) (hal : Aligned A 2)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 2) :
    HasEq L R (.instr ⟨.W32, .CASH o (r .W32 .X1) (r .W32 .X2) (b .X0)⟩) s q next jmp P :=
  ⟨_, Interp.cash _ _ _ hA nofun hal hm hl⟩

/-- `casW .b8`: `cas x1, x2, [x0]`. -/
example (o : AtomicOrder) (hA : (b .X0).eval s = A) (hal : Aligned A 8)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 8) :
    HasEq L R (.instr ⟨.W64, .CAS o (r .W64 .X1) (r .W64 .X2) (b .X0)⟩) s q next jmp P :=
  ⟨_, Interp.cas _ _ _ hA nofun hal hm hl⟩

/-- `lseW .b1`: `ldaddb w2, w1, [x0]`. -/
example (op : AtomicOp) (o : AtomicOrder) (hA : (b .X0).eval s = A) (hal : Aligned A 1)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 1) :
    HasEq L R (.instr ⟨.W32, .ATOMICB op o (r .W32 .X2) (r .W32 .X1) (b .X0)⟩) s q next jmp P :=
  ⟨_, Interp.atomicb _ _ _ _ hA nofun hal hm hl⟩

/-- `lseW .b8`: `ldadd x2, x1, [x0]`. -/
example (op : AtomicOp) (o : AtomicOrder) (hA : (b .X0).eval s = A) (hal : Aligned A 8)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 8) :
    HasEq L R (.instr ⟨.W64, .ATOMIC op o (r .W64 .X2) (r .W64 .X1) (b .X0)⟩) s q next jmp P :=
  ⟨_, Interp.atomic _ _ _ _ hA nofun hal hm hl⟩

/-- `ldarW .b2`, `ldaprW .b1`, `stlrW .b8`. -/
example (hA : (b .X0).eval s = A) (hal : Aligned A 2) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = 2) :
    HasEq L R (.instr ⟨.W32, .LDARH (r .W32 .X1) (b .X0)⟩) s q next jmp P :=
  ⟨_, Interp.ldarh _ hA nofun hal hm hl⟩
example (hA : (b .X0).eval s = A) (hal : Aligned A 1) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = 1) :
    HasEq L R (.instr ⟨.W32, .LDAPRB (r .W32 .X1) (b .X0)⟩) s q next jmp P :=
  ⟨_, Interp.ldaprb _ hA nofun hal hm hl⟩
example (hA : (b .X0).eval s = A) (hal : Aligned A 8) (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest)
    (hl : bs.length = 8) :
    HasEq L R (.instr ⟨.W64, .STLR (r .W64 .X1) (b .X0)⟩) s q next jmp P :=
  ⟨_, Interp.stlr _ hA nofun hal hm hl⟩

/-- The pair forms: `ldaxp xzr, x2, [x0]` (`store16Loop`'s), `stxp w3, x4, x5, [x0]` and
`casp x2, x3, x4, x5, [x0]`. -/
example (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 16)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 16) :
    HasEq L R (.instr ⟨.W64, .LDAXP (zr .W64) (r .W64 .X2) (b .X0)⟩) s q next jmp P :=
  ⟨_, Interp.ldaxp _ _ hA nofun htag rfl hal hm hl⟩
example (hA : (b .X0).eval s = A) (htag : tagged A = false) (hal : Aligned A 16)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 16) (hkn : Known s A 16)
    (hres : Reserved (b .X0) 16 true s) :
    HasEq L R (.instr ⟨.W64, .STXP (r .W32 .X3) (r .W64 .X4) (r .W64 .X5) (b .X0)⟩) s q next
      jmp P :=
  ⟨_, Interp.stxp _ _ _ hA nofun htag hal hm hl hkn hres rfl rfl⟩
example (o : AtomicOrder) (hA : (b .X0).eval s = A) (hal : Aligned A 16)
    (hm : s.dmem =⋆ Eq (bs.At A) ⋆ Rest) (hl : bs.length = 16) :
    HasEq L R (.instr ⟨.W64, .CASP o (r .W64 .X2) (r .W64 .X3) (r .W64 .X4) (r .W64 .X5)
      (b .X0)⟩) s q next jmp P :=
  ⟨_, Interp.casp _ _ _ _ _ hA nofun hal hm hl⟩

/-- `cmpW .b1` (`cmp w1, w2, uxtb`), `cmpW .b8` (`cmp x1, x2`), `cmpP`'s `ccmp`, `op16`'s
`adds`/`adc`/`sbc`, `mvnR` (`orn`), `.xor` (`eor`), `csetEq` (`csinc`), and the fences. -/
example : HasEq L R (.instr ⟨.W32, .SUBS_e (zr .W32) (.low (.reg .X1) .W32)
    (.ext { reg := ⟨.W32, r .W32 .X2⟩, ext := { type := .UXTB, amount := .E0 } })⟩) s q next
      jmp P :=
  ⟨_, Interp.cmp_ext _ _⟩
example : HasEq L R (.instr ⟨.W64, .SUBS_s (zr .W64) (r .W64 .X1) (sh .X2)⟩) s q next jmp P :=
  ⟨_, Interp.cmp_reg _ _⟩
example : HasEq L R (.instr ⟨.W64, .CCMP_reg (r .W64 .X1) (r .W64 .X2) 0 .EQ⟩) s q next jmp P :=
  ⟨_, Interp.ccmp_reg _ _ _ _⟩
example : HasEq L R (.instr ⟨.W64, .ADDS_s (r .W64 .X1) (r .W64 .X2) (sh .X3)⟩) s q next jmp P :=
  ⟨_, Interp.adds_reg _ _ _⟩
example : HasEq L R (.instr ⟨.W64, .ADC (r .W64 .X1) (r .W64 .X2) (r .W64 .X3)⟩) s q next jmp P :=
  ⟨_, Interp.adc _ _ _⟩
example : HasEq L R (.instr ⟨.W64, .SBC (r .W64 .X1) (r .W64 .X2) (r .W64 .X3)⟩) s q next jmp P :=
  ⟨_, Interp.sbc _ _ _⟩
example : HasEq L R (.instr ⟨.W32, .ORN_s (r .W32 .X1) (zr .W32) (sh .X2)⟩) s q next jmp P :=
  ⟨_, Interp.orn_reg _ _ _⟩
example : HasEq L R (.instr ⟨.W32, .EOR_s (r .W32 .X1) (r .W32 .X2) (sh .X3)⟩) s q next jmp P :=
  ⟨_, Interp.eor_reg _ _ _⟩
example : HasEq L R (.instr ⟨.W32, .CSINC (r .W32 .X1) (zr .W32) (zr .W32) .NE⟩) s q next jmp P :=
  ⟨_, Interp.csinc _ _ _ _⟩
example : HasEq L R (.instr ⟨.W64, .DMB .ISHLD⟩) s q next jmp P := ⟨_, Interp.dmb _⟩
example : HasEq L R (.instr ⟨.W64, .CLREX⟩) s q next jmp P := ⟨_, Interp.clrex⟩

end Shapes

end A64AtomicStepTests
