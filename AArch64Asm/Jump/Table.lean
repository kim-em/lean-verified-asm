/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Step
public import AArch64Asm.Result
public import AArch64Asm.Aligned
public import AArch64Asm.Link.Lowering
public import AArch64Asm.Frame.Code
public import AArch64Asm.Program.LandingPads
public import AArch64Asm.Jump.Code
public import AArch64Asm.Feasibility.JumpTable

/-!
# Jump tables (AArch64)

`Jump.table` is an indexed jump through a table of case labels, x86-64's relative
`X86Asm.Jump.table` with the AArch64 dispatch of PLAN's *Jump tables*:

    adrp xT, .LJT
    add  xT, xT, :lo12:.LJT
    ldrsw xI, [xT, xI, lsl #2]
    add  xT, xT, xI
    br   xT

with the index in `xI` (its whole 64-bit value is the index, so a 32-bit index must have been
zero-extended, as every W write does) and a scratch register `xT`. The table is a `DataBlock` in
`.rodata`, 4-aligned, at the label `.LJT`: one 4-byte word per case, entry `k` the PC-relative
word `.Lcase_k + 4k - .` (`relTable`), which is `.Lcase_k - .LJT` at its own address
`.LJT + 4k` (`wordValue_pcRel_entry`). GNU `as` assembles it to the same `R_AARCH64_PREL32`
relocation (against `.text`, with the same addend) as GCC's `.Lcase_k - .LJT`, and `ld` checks its
signed 32-bit range exactly (milestone 19's probe). The checker refuses `.Lcase - .LJT` as written,
a difference of labels in two sections; it accepts the PC-relative word under every code model
(`wordShape`'s `.pcRel`), and prints it as `.4byte .Lcase+4-.`. Its addend rule bounds a
4-byte PC-relative word's label, not the label plus the addend (`addendIssue`): `.Lcase_k + 4k` is
past the end of `.text` when a late case is near it, while the word's value is
`.Lcase_k - .LJT`. The caller declares each table to the checker (`decl` or `checkedDecl`, in
`Target.jumpTables`); `check` finds every dispatch of `code`'s shape the program emits and binds
it by base to its declaration, refusing a dispatch with none, a declaration with no dispatch, other
registers, and a bounds check that is not exactly `checkCode` for the declared cases and default
(or one before a declaration without a default). It then requires slot `k` to be exactly `.Lcase_k + 4k - .` at
`.LJT + 4k` (so its linked value is `case_k - .LJT`, what the dispatch adds to the base it
loads), keeps those slots when a branch in `.text` grows (`relaxationErrors`: `4k` is the word's
offset in the table), requires the base to be a non-replaceable label in a non-executable section,
the cases and default to be non-replaceable labels followed by instructions
(`branchTargetErrors`, whatever BTI says), and the bounds check not to be relaxed (`tableErrors`;
`AArch64Asm.CheckedProgram.tables_ok` lists what this gives the theorems' premises and what it
does not). `table?`, `tableChecked?` and
the frame parts refuse a base that is not a `.L` label (`problem?`). `Resolves` and `table_jumps`
give only the address the dispatch reaches; `table_jumps_placed` adds the placement the checker
establishes: an aligned instruction. The table is position-independent,
so the block is the same under every code model. There is no absolute form and no narrow
(`ldrb`/`ldrh`) entry.

**The entries' range is the block's to state.** Kraken computes the word in 64 bits; it holds
`case - .LJT` only when that fits in a signed 32-bit word (`Prel32Fits`), which `ldrsw` then
reads back exactly (`Prel32Fits.ldrsw`). The table being in `.rodata` and the cases in `.text`,
each entry is a `PREL32` relocation that `ld` checks, and the range theorem's premise for that
relocation is the fit (`Prel32Fits.of_wordFixup`). The precondition takes it for the selected
entry, and `AdrpFits` for the base, which the proof does not use (like x86-64's `RipFits`).

**BTI** (`Bti`): under `Bti.on` every case label must be followed by `bti j` (`caseEntry`), and
the fragment's `landingPads` are the cases, checked by `Program.checkLandingPads`
(`AArch64Asm.Program.LandingPads`). `--bti`, its whole-object check and enforced runs are
milestone 21's; Kraken checks no landing pad.

**The bounds-checked variant** `Jump.tableChecked` prepends

    cmp  xI, #n          (n < 4096)
    b.hs dflt

or, for a larger table, `movz`/`movk xT, #n` (`Frame.movInto`) and `cmp xI, xT`: `xT` is the
dispatch's scratch, overwritten by its `adrp`, so no third register is needed. An index `≥ n`
(unsigned) goes to `dflt`; NZCV is clobbered. `checked_runs` is about this sequence as written:
a `b.hs` that does not reach `dflt` (more than 1 MiB away) would be relaxed by `check` to
`b.lo #8; b dflt`, which no theorem here covers, so `check` refuses the relaxation for a declared
table (`Interface.tableErrors`) rather than accept a sequence the proof does not describe.

**The theorems.** One lemma per step (`adrpBase_runs`, from `Link.pageAddr_at`; `loadEntry_runs`;
`addBase_runs`; `br_runs`), with `prel32_entry`, the entry's value read through `ldrsw`;
`table_runs` and `checked_runs`, the `LRuns` of the two fragments at any index of any unit
linked against any resolver; `table_jumps`, the contract at `pfx ++ prog ++ rest` (`spec_mid`);
`table_jumps_aligned`, the same under `alignedStep` for a frame body (`Linked.toAligned`: the
dispatch never writes `sp`); `toBr_runs` and `br_lands`, the dispatch split at its `br`, for a
frame body's `BodyInv`; and `checked_traps`, an out-of-range index into a trapping arm
(`Terminal.run_in_withResolver`). `Resolves` holds for a label anywhere, so `table_jumps` gives
only the address; `case_aligned` derives the alignment of a label followed by an instruction from
the AArch64 layout, and `table_jumps_placed` combines the two.

**In a frame body.** The dispatch ends in `br`, which `Frame.FnPart.ok` refuses in a code part;
`tablePart` wraps it as a `FnPart.dispatch` whose declared targets are the cases, each of which
must be a `.L` label of the body (see `AArch64Asm.Frame.Code`), and `FunctionContract`'s
`BodyInv` requires that a `br` of this activation lands on a target its own part declares, which
`br_lands` proves for the dispatch.
-/

open Kraken (WellFormedLayout Labels label!)
open Kraken.AArch64
open Std.ExtHashMap

@[expose] public section

open VerifiedAsm

namespace AArch64Asm.Jump

open Emit (ins)
open Frame (xs xz)

/-- The registers the dispatch changes: `idx` and `tmp`. NZCV is not changed. -/
def clobbers (r : Regs) : Clobbers := { xregs := [r.idx, r.tmp] }

/-! ## Register-file lemmas -/

theorem _root_.AArch64Asm.Clobbers.Agree.setXReg {c : Clobbers} {s s' : MachineData} {r : XReg}
    (h : c.Agree s s') (hr : r ∈ c.xregs) (v : BitVec 64) :
    c.Agree s { s' with regs := s'.regs.setXReg r v } := by
  obtain ⟨g, p, f, a, t⟩ := h
  refine ⟨fun r' hr' => ?_, fun h => (SP_setXReg ..).trans (p h), f, a, t⟩
  show (s'.regs.setXReg r v).getXReg r' = _
  rw [getXReg_setXReg_ne _ _ (fun h => hr' (by rw [h]; exact hr))]
  exact g r' hr'

theorem _root_.AArch64Asm.Clobbers.Agree.status {c : Clobbers} {s s' : MachineData}
    (h : c.Agree s s') (hc : c.nzcv = true) (f : StatusFlags) :
    c.Agree s { s' with status := f } := by
  obtain ⟨g, p, _, a, t⟩ := h
  exact ⟨g, p, fun h => absurd hc (by simp [h]), a, t⟩

/-! ## The entry -/

/-- The address `ldrsw` reads entry `i` at: the base plus the index times 4. -/
theorem entry_addr (base x : BitVec 64) :
    base + BitVec.ofInt 64 ((x.apply_mem_extend ⟨.UXTX, .E2⟩)) =
      (Int64.ofBitVec base + Int64.ofNat (4 * x.toNat)).toBitVec := by
  rw [apply_mem_extend_uxtx, Int64.toBitVec_add, Int64.toBitVec_ofBitVec]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have h4 : (Int64.ofNat (4 * x.toNat)).toBitVec = BitVec.ofNat 64 (4 * x.toNat) := rfl
  rw [BitVec.toNat_ofInt, h4, BitVec.toNat_ofNat]
  simp only [Nat.reducePow]
  omega

/-- **The selected entry, read by `ldrsw`** (`prel32_entry`): entry `i` of the table at `t`
holds the 4 bytes of `case - t`, which `ldrsw` sign-extends back to `case - t` when it fits. -/
theorem prel32_entry (A : Kraken.Label → Int64) {cs : List Kraken.Label} {t : Int64}
    {i : Nat} (hi : i < cs.length) (hfit : Prel32Fits (A cs[i]) t) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (A cs[i] - t).toInt))) =
      (A cs[i] - t).toBitVec :=
  Prel32Fits.ldrsw hfit

/-! ## One instruction at a time -/

section Steps

variable {R : SymbolResolver} {W : Code} [WellFormedLayout W] {k : Nat}
  {post : MachineState → Prop} {s : MachineData}

/-- **The table's address**: `adrp` and `add :lo12:` at `k` leave the address `a` of `jt` in
`tmp` (`Link.pageAddr_at`). -/
theorem adrpBase_runs (jt : Kraken.Label) (tmp : XReg)
    (hk : ∀ j < 2, W[k + j]? = (Link.Seq.pageAddr jt tmp)[j]?) {a : Int64}
    (ha : W.toExecutable.labels.label? jt = some a)
    (h : Step.Run R W post ⟨{ s with regs := s.regs.setXReg tmp a.toBitVec },
      W.toExecutable.addrOf (k + 2)⟩) :
    Step.Run R W post ⟨s, W.toExecutable.addrOf k⟩ := by
  refine eventually_trans _ _ _ _ (Link.pageAddr_at R jt tmp W k (hk 0 (by decide))
    (hk 1 (by decide)) a ha s) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hd⟩
  dsimp only at hpc hd
  subst hpc hd
  exact h

/-- **The entry's load** `ldrsw xI, [xT, xI, lsl #2]`, with `xT` at the table `t` and `xI` the
index `i`: `xI` gets the entry's value `case - t`, for an entry that fits. -/
theorem loadEntry_runs (A : Kraken.Label → Int64) {cs : List Kraken.Label} {t : Int64}
    {idx tmp : XReg} (hk : W[k]? = some (loadEntry idx tmp)) {i : Nat} (hi : i < cs.length)
    (hidx : (s.regs.getXReg idx).toNat = i) (htmp : s.regs.getXReg tmp = UInt64.ofBitVec t.toBitVec)
    (hfit : Prel32Fits (A cs[i]) t) {Rm : Mem 64 → Prop}
    (hm : s.dmem =⋆ DataImage A (entries cs) t ⋆ Rm)
    (h : Step.Run R W post ⟨{ s with regs := s.regs.setXReg idx (A cs[i] - t).toBitVec },
      W.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R W post ⟨s, W.toExecutable.addrOf k⟩ := by
  obtain ⟨R', hent⟩ := DataImage.relTable_entry A hi hm
  refine Step.ldrsw_reg (b := .reg tmp) (bs := Int.toBytes 4 (A cs[i] - t).toInt) (Rest := R') hk
    (fun h => nomatch h) ?_ (Int.toBytes_length ..) ?_
  · have ha : s.regs.getRegOrSp64 (.reg tmp) + BitVec.ofInt 64
        ((s.regs.getRegOrZr64 (.reg idx)).apply_mem_extend ⟨.UXTX, .E2⟩) =
        (t + .ofNat (4 * i)).toBitVec := by
      rw [getRegOrSp64_reg, getRegOrZr64_reg, entry_addr, htmp]
      simp only [Int64.ofBitVec_toBitVec]
      rw [← hidx]; rfl
    exact ha ▸ hent
  · simp only [prel32_entry A hi hfit]
    exact h

/-- **`add xT, xT, xI`**. -/
theorem addBase_runs {idx tmp : XReg} (hk : W[k]? = some (addBase idx tmp))
    (h : Step.Run R W post ⟨{ s with regs := (s.regs.setXReg tmp
      ((s.regs.getXReg tmp).toBitVec + (s.regs.getXReg idx).toBitVec)) },
      W.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R W post ⟨s, W.toExecutable.addrOf k⟩ := by
  refine Step.add_reg hk ?_
  simpa [Frame.xz, ShiftRegExpr.interp] using h

/-- **`br xT`** jumps to the address in `xT`. -/
theorem br_runs {tmp : XReg} (hk : W[k]? = some (brDir tmp))
    (h : Step.Run R W post ⟨s, (s.regs.getXReg tmp).toInt64⟩) :
    Step.Run R W post ⟨s, W.toExecutable.addrOf k⟩ :=
  Step.br hk (by simpa [Frame.xz] using h)

end Steps

/-! ## The dispatch -/

/-- The dispatch's precondition, with `R` the rest of memory: the index is in bounds, the selected
entry fits, and the table's bytes are at `jt` (`DataImage` of the entries). -/
def Pre (jt : Kraken.Label) (cases : List Kraken.Label) (r : Regs) (A : Kraken.Label → Int64)
    (R : Mem 64 → Prop) (s : MachineData) : Prop :=
  (s.regs.getXReg r.idx).toNat < cases.length ∧
    Prel32Fits (A (cases.getD (s.regs.getXReg r.idx).toNat "")) (A jt) ∧
    s.dmem =⋆ DataImage A (entries cases) (A jt) ⋆ R

/-- The dispatch's postcondition: control is at the indexed case label, and memory is unchanged
(registers: `Clobbers.Agree` with `clobbers r`). -/
def Post (cases : List Kraken.Label) (r : Regs) (A : Kraken.Label → Int64) (s : MachineData)
    (st : MachineState) : Prop :=
  st.pc = A (cases.getD (s.regs.getXReg r.idx).toNat "") ∧ memory st.data = memory s

theorem getD_eq {cs : List Kraken.Label} {i : Nat} (hi : i < cs.length) :
    cs.getD i "" = cs[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- **The dispatch up to its `br`** (`toBr_runs`): from an in-bounds index, the first four
instructions at `k` reach the `br` (index `k + 4`) with `tmp` holding the indexed case's address,
memory unchanged and only `idx` and `tmp` changed. With `br_runs` (or `br_lands`, aligned) it is
the whole dispatch. -/
theorem toBr_runs (R : SymbolResolver) (jt : Kraken.Label) (cases : List Kraken.Label) (r : Regs)
    (W : Code) [WellFormedLayout W] (k : Nat)
    (hget : ∀ j < (code jt r).length, W[k + j]? = (code jt r)[j]?) (A : Kraken.Label → Int64)
    (hres : Resolves W (jt :: cases) A) (Rm : Mem 64 → Prop) (s : MachineData)
    (hs : Pre jt cases r A Rm s) :
    Step.Run R W (fun st => st.pc = W.toExecutable.addrOf (k + 4) ∧
      st.data.regs.getXReg r.tmp = UInt64.ofBitVec (A (cases.getD (s.regs.getXReg r.idx).toNat "")).toBitVec ∧
      memory st.data = memory s ∧ (clobbers r).Agree s st.data)
      ⟨s, W.toExecutable.addrOf k⟩ := by
  obtain ⟨hi, hfit, hm⟩ := hs
  generalize hi' : (s.regs.getXReg r.idx).toNat = i at hi hfit ⊢
  rw [getD_eq hi] at hfit ⊢
  have hne := r.tmp_ne_idx
  refine adrpBase_runs jt r.tmp (fun j hj => by
      rw [hget j (by simp [code, Link.Seq.pageAddr]; omega), code,
        List.getElem?_append_left (by simp [Link.Seq.pageAddr]; omega)])
    (hres jt List.mem_cons_self) ?_
  refine loadEntry_runs (cs := cases) A (idx := r.idx) (tmp := r.tmp)
    (by rw [hget 2 (by simp [code, Link.Seq.pageAddr])]; rfl) hi
    (by rw [getXReg_setXReg_ne _ _ hne.symm]; exact hi') (getXReg_setXReg_self ..) hfit hm ?_
  refine addBase_runs (by rw [hget 3 (by simp [code, Link.Seq.pageAddr])]; rfl) ?_
  refine .done _ ⟨rfl, ?_, rfl, ?_⟩
  · simp only [getXReg_setXReg_self, getXReg_setXReg_ne _ _ hne]
    apply UInt64.toBitVec_inj.mp
    rw [show (A cases[i] - A jt).toBitVec = (A cases[i]).toBitVec - (A jt).toBitVec from
      Int64.toBitVec_sub .., BitVec.add_comm, BitVec.sub_add_cancel]
  · exact (((Clobbers.Agree.refl _ s).setXReg (by simp [clobbers]) _).setXReg
      (by simp [clobbers]) _).setXReg (by simp [clobbers]) _

/-- **The dispatch reaches the indexed case** (`table_runs`), at index `k` of any unit `W` linked
against any resolver. -/
theorem table_runs (R : SymbolResolver) (jt : Kraken.Label) (cases : List Kraken.Label) (r : Regs)
    (W : Code) [WellFormedLayout W] (k : Nat)
    (hget : ∀ j < (code jt r).length, W[k + j]? = (code jt r)[j]?) (A : Kraken.Label → Int64)
    (hres : Resolves W (jt :: cases) A) (Rm : Mem 64 → Prop) :
    LRuns machine R W k (Pre jt cases r A Rm)
      (fun s st => Post cases r A s st ∧ (clobbers r).Agree s st.data) := by
  intro s hs
  refine eventually_trans _ _ _ _ (toBr_runs R jt cases r W k hget A hres Rm s hs) ?_
  rintro ⟨d, pc⟩ ⟨hpc, htmp, hm, ha⟩
  dsimp only at hpc htmp hm ha
  subst hpc
  refine br_runs (tmp := r.tmp) (by rw [hget 4 (by simp [code, Link.Seq.pageAddr])]; rfl) ?_
  rw [htmp, show (UInt64.ofBitVec (A (cases.getD (s.regs.getXReg r.idx).toNat "")).toBitVec).toInt64
    = Int64.ofBitVec (A (cases.getD (s.regs.getXReg r.idx).toNat "")).toBitVec from rfl,
    Int64.ofBitVec_toBitVec]
  exact .done _ ⟨⟨rfl, hm⟩, ha⟩

/-! ## The building block -/

/-- How the dispatch's `br` meets BTI: `on` requires every case label to start with `bti j`
(`caseEntry`); the cases are then the fragment's landing pads. -/
inductive Bti where
  | off
  | on
  deriving DecidableEq, Repr, Inhabited

/-- What a case label's code must start with: `bti j` under `Bti.on`, nothing otherwise. -/
def caseEntry : Bti → Code
  | .on => [ins (.BTI .J)]
  | .off => []

/-- The labels the dispatch reaches by `br` that BTI tracks: the cases under `Bti.on`. -/
def Bti.landingPads (bti : Bti) (cases : List Kraken.Label) : List Kraken.Label :=
  match bti with
  | .on => cases
  | .off => []

/-- **`Jump.table`**: an indexed jump through a table of case labels (see the module
documentation). The ghost is the rest of memory. The precondition includes the encodability of
the `adrp` at its actual address (`AdrpFits`, unused by the proof). Under `Bti.on` the cases are
landing pads (`Program.checkLandingPads`). -/
def table (bti : Bti) (jt : Kraken.Label) (cases : List Kraken.Label) (r : Regs) :
    Linked (Mem 64 → Prop) where
  prog := code jt r
  clobbers := clobbers r
  data := [tableBlock jt cases]
  externs := jt :: cases
  landingPads := bti.landingPads cases
  pre lv A R s := Pre jt cases r A R s ∧ AdrpFits (A jt) (addrIn _ lv 0)
  post _ A _ s st := Post cases r A s st
  spec Rs _ W _ i _ hsub A R hres s hs := table_runs Rs jt cases r W i hsub.get A hres R s hs.1

/-- **`Jump.table` jumps to the indexed label**, for every pair of registers, every table length,
every position in every link unit and every resolver: from an in-bounds index `i` with the
selected entry fitting (`Prel32Fits`) and the table's bytes at `jt`, the run reaches a state
whose `pc` is the address of `cases[i]`, with memory unchanged and every register and flag but
`idx` and `tmp` unchanged. That an instruction is there (and, under `Bti.on`, a `bti j`) is not
part of the theorem; `case_aligned` gives the alignment from the AArch64 layout. -/
theorem table_jumps (Rs : SymbolResolver) (bti : Bti) (jt : Kraken.Label)
    (cases : List Kraken.Label) (r : Regs) (pfx rest : Code)
    [WellFormedLayout (pfx ++ ((table bti jt cases r).prog ++ rest))] (A : Kraken.Label → Int64)
    (hres : Resolves (pfx ++ ((table bti jt cases r).prog ++ rest)) (jt :: cases) A)
    (Rm : Mem 64 → Prop) (s : MachineData) (i : Nat) (hidx : (s.regs.getXReg r.idx).toNat = i)
    (hi : i < cases.length) (hfit : Prel32Fits (A cases[i]) (A jt))
    (hadrp : AdrpFits (A jt)
      ((pfx ++ ((table bti jt cases r).prog ++ rest)).toExecutable.addrOf pfx.length))
    (hmem : s.dmem =⋆ DataImage A (entries cases) (A jt) ⋆ Rm) :
    Eventually (step1 (Executable.withResolver
        (pfx ++ ((table bti jt cases r).prog ++ rest)).toExecutable Rs))
      (fun st => st.pc = A cases[i] ∧ memory st.data = memory s ∧ (clobbers r).Agree s st.data)
      ⟨s, (pfx ++ ((table bti jt cases r).prog ++ rest)).toExecutable.addrOf pfx.length⟩ := by
  have hsub := Sub.middle pfx (table bti jt cases r).prog rest
  have hadrp' : AdrpFits (A jt) (addrIn _ (midLayout pfx (table bti jt cases r).prog rest) 0) := by
    rw [show addrIn _ _ 0 = _ from @Sub.addr _ _ _ (midLayout pfx _ rest).toLayout _ _ _ hsub 0
      (Nat.zero_le _), Nat.add_zero]
    exact hadrp
  have hpre : Pre jt cases r A Rm s := ⟨hidx ▸ hi, by rw [hidx, getD_eq hi]; exact hfit, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    ((table bti jt cases r).spec_mid Rs trivial pfx rest A Rm hres s ⟨hpre, hadrp'⟩)
  rintro st ⟨⟨hpc, hm⟩, ha⟩
  refine ⟨?_, hm, ha⟩
  rw [hpc, hidx, getD_eq hi]

/-- The dispatch never writes `sp`. -/
theorem keepsSp_code (jt : Kraken.Label) (r : Regs) : keepsSpB (code jt r) = true := rfl

/-- **`Jump.table` in an aligned run** (a frame body's): `table_jumps` under `alignedStep`, from
an aligned state, with `sp` unchanged (`Linked.toAligned`). -/
theorem table_jumps_aligned (Rs : SymbolResolver) (bti : Bti) (jt : Kraken.Label)
    (cases : List Kraken.Label) (r : Regs) (pfx rest : Code)
    [WellFormedLayout (pfx ++ ((table bti jt cases r).prog ++ rest))] (A : Kraken.Label → Int64)
    (hres : Resolves (pfx ++ ((table bti jt cases r).prog ++ rest)) (jt :: cases) A)
    (Rm : Mem 64 → Prop) (s : MachineData) (i : Nat) (hidx : (s.regs.getXReg r.idx).toNat = i)
    (hi : i < cases.length) (hfit : Prel32Fits (A cases[i]) (A jt))
    (hadrp : AdrpFits (A jt)
      ((pfx ++ ((table bti jt cases r).prog ++ rest)).toExecutable.addrOf pfx.length))
    (hmem : s.dmem =⋆ DataImage A (entries cases) (A jt) ⋆ Rm) (ha : SpAligned s) :
    Eventually (alignedStep (Executable.withResolver
        (pfx ++ ((table bti jt cases r).prog ++ rest)).toExecutable Rs))
      (fun st => st.pc = A cases[i] ∧ memory st.data = memory s ∧ (clobbers r).Agree s st.data ∧
        st.data.regs.SP = s.regs.SP)
      ⟨s, (pfx ++ ((table bti jt cases r).prog ++ rest)).toExecutable.addrOf pfx.length⟩ := by
  have hsub := Sub.middle pfx (table bti jt cases r).prog rest
  have hadrp' : AdrpFits (A jt) (addrIn _ (midLayout pfx (table bti jt cases r).prog rest) 0) := by
    rw [show addrIn _ _ 0 = _ from @Sub.addr _ _ _ (midLayout pfx _ rest).toLayout _ _ _ hsub 0
      (Nat.zero_le _), Nat.add_zero]
    exact hadrp
  have hpre : Pre jt cases r A Rm s := ⟨hidx ▸ hi, by rw [hidx, getD_eq hi]; exact hfit, hmem⟩
  refine eventually_weaken _ _ _ _ ?_ (Linked.toAligned (table bti jt cases r) (keepsSp_code jt r)
    Rs trivial _ pfx.length _ hsub A Rm (fun l hl => hres l hl) s ⟨hpre, hadrp'⟩ ha)
  rintro st ⟨⟨⟨hpc, hm⟩, hag⟩, hsp⟩
  refine ⟨?_, hm, hag, hsp⟩
  rw [hpc, hidx, getD_eq hi]

/-- **The `br` lands at the address in `tmp`**, one aligned step (the step a frame body's
`BodyInv` constrains at a `br`, `Frame.BrAt`): with `toBr_runs`, which puts the indexed case's
address there, the dispatch's `br` lands on a case. -/
theorem br_lands (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat} {tmp : XReg}
    (hk : W[k]? = some (brDir tmp)) (s : MachineData) (ha : SpAligned s) :
    alignedStep (Executable.withResolver W.toExecutable R) ⟨s, W.toExecutable.addrOf k⟩
      (fun st => st.pc = (s.regs.getXReg tmp).toInt64 ∧ st.data = s) := by
  refine ⟨ha, ?_⟩
  rw [Step.step1_at R hk, Interp.br]
  exact ⟨by simp [Frame.xz], rfl⟩

/-- **A case label followed by an instruction is 4-aligned** under the AArch64 layout: past
zero-size directives, its address is the instruction's (`Feasibility.JumpTable.startsWithInstr`). -/
theorem case_aligned {W : Code} [Kraken.Layout W] (hl : Link.A64Layout W) {k : Nat}
    {c : Kraken.Label} (hk : W[k]? = some (.label c))
    (hz : Feasibility.JumpTable.startsWithInstr (W.drop (k + 1)) = true) :
    (W.toExecutable.addrOf k).toBitVec.toNat % 4 = 0 := by
  obtain ⟨n, ins, hn, hzs⟩ := Feasibility.JumpTable.startsWithInstr_spec hz
  rw [List.getElem?_drop] at hn
  have he := Feasibility.JumpTable.addrOf_eq_of_zeroSize W (a := k) (b := k + 1 + n) (by omega)
    fun j h1 h2 => by
      rcases Nat.lt_or_eq_of_le h1 with h1 | h1
      · obtain ⟨d, hd, hdz⟩ := hzs (j - (k + 1)) (by omega)
        rw [List.getElem?_drop, show k + 1 + (j - (k + 1)) = j by omega] at hd
        exact ⟨d, hd, hdz⟩
      · exact ⟨_, h1 ▸ hk, rfl⟩
  rw [← he]
  exact hl.2 _ ins hn

/-- **`Jump.table` reaches an aligned instruction**: `table_jumps` for a unit under the AArch64
layout (`Link.A64Layout`, which `AArch64Asm.check`'s layout gives) whose first definition of the
selected case label is followed, past zero-size directives, by an instruction (what
`Interface.branchTargetErrors` checks for a declared table's cases): the run reaches that label's
address, a multiple of 4, where the instruction is. -/
theorem table_jumps_placed (Rs : SymbolResolver) (bti : Bti) (jt : Kraken.Label)
    (cases : List Kraken.Label) (r : Regs) (pfx rest : Code)
    [WellFormedLayout (pfx ++ ((table bti jt cases r).prog ++ rest))] (A : Kraken.Label → Int64)
    (hres : Resolves (pfx ++ ((table bti jt cases r).prog ++ rest)) (jt :: cases) A)
    (Rm : Mem 64 → Prop) (s : MachineData) (i : Nat) (hidx : (s.regs.getXReg r.idx).toNat = i)
    (hi : i < cases.length) (hfit : Prel32Fits (A cases[i]) (A jt))
    (hadrp : AdrpFits (A jt)
      ((pfx ++ ((table bti jt cases r).prog ++ rest)).toExecutable.addrOf pfx.length))
    (hmem : s.dmem =⋆ DataImage A (entries cases) (A jt) ⋆ Rm)
    (hl : Link.A64Layout (pfx ++ ((table bti jt cases r).prog ++ rest))) {kc : Nat}
    (hfirst : (pfx ++ ((table bti jt cases r).prog ++ rest)).findIdx? (·.isLabel cases[i]) = some kc)
    (hstart : Feasibility.JumpTable.startsWithInstr
      ((pfx ++ ((table bti jt cases r).prog ++ rest)).drop (kc + 1)) = true) :
    Eventually (step1 (Executable.withResolver
        (pfx ++ ((table bti jt cases r).prog ++ rest)).toExecutable Rs))
      (fun st => st.pc = (pfx ++ ((table bti jt cases r).prog ++ rest)).toExecutable.addrOf kc ∧
        st.pc.toBitVec.toNat % 4 = 0 ∧ memory st.data = memory s ∧ (clobbers r).Agree s st.data)
      ⟨s, (pfx ++ ((table bti jt cases r).prog ++ rest)).toExecutable.addrOf pfx.length⟩ := by
  have hA : A cases[i] = (pfx ++ ((table bti jt cases r).prog ++ rest)).toExecutable.addrOf kc := by
    have h1 := hres cases[i] (List.mem_cons_of_mem _ (List.getElem_mem hi))
    rw [Kraken.label?_eq_some_addrOf hfirst] at h1
    exact (Option.some.inj h1).symm
  have hk : (pfx ++ ((table bti jt cases r).prog ++ rest))[kc]? = some (.label cases[i]) := by
    obtain ⟨h, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfirst
    rw [List.getElem?_eq_getElem h]
    simpa using hp
  refine eventually_weaken _ _ _ _ ?_
    (table_jumps Rs bti jt cases r pfx rest A hres Rm s i hidx hi hfit hadrp hmem)
  rintro st ⟨hpc, hm, ha⟩
  rw [hA] at hpc
  exact ⟨hpc, hpc ▸ case_aligned hl hk hstart, hm, ha⟩

/-! ## The bounds-checked variant -/

/-- `movInto` below `2 ^ 32`: a `movz` of the low halfword, and a `movk` of the high one unless it
is zero. -/
theorem movInto_lt (tmp : XReg) {n : Nat} (hn : n < 2 ^ 32) :
    Frame.movInto tmp n = ins (.MOVZ (xz tmp) (.int64 (.ofNat (n % 65536))) .LSL0) ::
      (if n / 65536 = 0 then [] else [ins (.MOVK (xz tmp) (.int64 (.ofNat (n / 65536))) .LSL16)]) := by
  have h32 : n / 2 ^ 32 % 2 ^ 16 = 0 := by rw [Nat.div_eq_of_lt hn]
  have h48 : n / 2 ^ 48 % 2 ^ 16 = 0 := by
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hn (by decide))]
  have h16 : n / 2 ^ 16 % 2 ^ 16 = n / 65536 := Nat.mod_eq_of_lt (by omega)
  simp only [Frame.movInto, Frame.Adjust.movParts, Frame.Adjust.movPart, h32, h48, h16,
    ite_true, List.append_nil]
  by_cases h : n / 65536 = 0
  · simp [h, Frame.movShift]
  · simp [h, Frame.movShift]

theorem movz_val (lo : Nat) (h : lo < 65536) :
    (BitVec.ofInt 64 (Int64.ofNat lo).toInt &&& 0xFFFF#64) <<<
      (MovShift.LSL0 : MovShift .W64).toNat = BitVec.ofNat 64 lo := by
  have h1 : BitVec.ofInt 64 (Int64.ofNat lo).toInt = BitVec.ofNat 64 lo := by
    rw [ofInt_int64_toInt]; rfl
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp [MovShift.toNat, BitVec.toNat_and]
  rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem testBit_small {lo i : Nat} (hl : lo < 65536) (hi : 16 ≤ i) : lo.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (n := 2) (by decide) hi))

theorem movk_val (lo hi : Nat) (hl : lo < 65536) (hh : hi < 65536) :
    (BitVec.ofNat 64 lo &&& ~~~(0xFFFF#64 <<< (MovShift.LSL16 : MovShift .W64).toNat)) |||
      ((BitVec.ofInt 64 (Int64.ofNat hi).toInt &&& 0xFFFF#64) <<<
        (MovShift.LSL16 : MovShift .W64).toNat) = BitVec.ofNat 64 (lo + hi * 65536) := by
  have h1 : BitVec.ofInt 64 (Int64.ofNat hi).toInt = BitVec.ofNat 64 hi := by
    rw [ofInt_int64_toInt]; rfl
  rw [h1]
  have hm : (BitVec.ofNat 64 hi &&& 0xFFFF#64) = BitVec.ofNat 64 hi := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (65535 : Nat) % 2 ^ 64 = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hz : BitVec.ofNat 64 lo &&& ~~~(0xFFFF#64 <<< 16) = BitVec.ofNat 64 lo := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi'
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, hi', decide_true, Bool.true_and]
    by_cases h16 : i < 16
    · simp [h16]
    · simp [testBit_small hl (by omega : 16 ≤ i)]
  simp only [MovShift.toNat, hm, hz]
  rw [← BitVec.add_eq_or_of_and_eq_zero]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi'
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi',
      decide_true, Bool.true_and]
    by_cases h16 : i < 16
    · simp [h16]
    · simp [testBit_small hl (by omega : 16 ≤ i)]

/-- The flags of the comparison with `n` and what else it changes: only `tmp` and NZCV. -/
abbrev boundClobbers (r : Regs) : Clobbers := { xregs := [r.tmp], nzcv := true }

theorem immValue_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    (immValue .W64 (.ofNat n) .S0).toNat = n := by
  simp only [immValue_S0, ofInt_int64_toInt]
  show (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat]; omega

section Steps

variable {R : SymbolResolver} {W : Code} [WellFormedLayout W] {k : Nat}
  {post : MachineState → Prop} {s : MachineData}

/-- **The comparison with the table's length `n`** (`n < 2 ^ 32`) at `k`: it leaves the carry
flag meaning `n ≤ idx` (what `b.hs` tests), `idx` and memory unchanged, and changes only `tmp`
and NZCV. -/
theorem bound_runs (r : Regs) {n : Nat} (hn : n < 2 ^ 32)
    (hk : ∀ j < (bound r n).length, W[k + j]? = (bound r n)[j]?)
    (h : ∀ s', CondCode.CS.interp s'.status = decide (n ≤ (s.regs.getXReg r.idx).toNat) →
      s'.regs.getXReg r.idx = s.regs.getXReg r.idx → memory s' = memory s →
      (boundClobbers r).Agree s s' →
      Step.Run R W post ⟨s', W.toExecutable.addrOf (k + (bound r n).length)⟩) :
    Step.Run R W post ⟨s, W.toExecutable.addrOf k⟩ := by
  have hne := r.tmp_ne_idx
  by_cases hsmall : n < 4096
  · have hb : bound r n = [cmpImm r.idx n] := by simp [bound, hsmall]
    rw [hb] at hk h
    refine Step.cmp_imm (by rw [← Nat.add_zero k, hk 0 (by simp)]; rfl) ?_
    refine h _ ?_ rfl rfl ((Clobbers.Agree.refl _ s).status rfl _)
    simp only [cs_subs, Frame.xs, getRegOrSp_low_reg, immValue_ofNat hn, BitVec.setWidth_eq,
      UInt64.toNat_toBitVec]
  · have hb : bound r n = Frame.movInto r.tmp n ++ [cmpReg r.idx r.tmp] := by simp [bound, hsmall]
    rw [hb, movInto_lt r.tmp hn] at hk h
    have hlo : n % 65536 < 65536 := Nat.mod_lt _ (by decide)
    by_cases hhi : n / 65536 = 0
    · simp only [hhi, ite_true, List.cons_append, List.nil_append, List.length_cons,
        List.length_nil] at hk h
      refine Step.movz (hk 0 (by decide)) ?_
      refine Step.cmp_reg (by rw [hk 1 (by decide)]; rfl) ?_
      refine h _ ?_ ?_ rfl ?_
      · simp only [cs_subs, Frame.xz, getRegOrZr_low_reg, setRegOrZr_low_reg, BitVec.setWidth_eq,
          ShiftRegExpr.interp, getXReg_setXReg_self, getXReg_setXReg_ne _ _ hne.symm, movz_val _ hlo,
          BitVec.toNat_ofNat, UInt64.toNat_toBitVec, Int64.toInt_zero, Int.toNat_zero,
          BitVec.shiftLeft_zero]
        congr 2; simp only [MemWidth.bits]; omega
      · simp [Frame.xz, getXReg_setXReg_ne _ _ hne.symm]
      · exact (((Clobbers.Agree.refl _ s).setXReg (by simp) _)).status rfl _
    · simp only [hhi, ite_false, List.cons_append, List.nil_append, List.length_cons,
        List.length_nil] at hk h
      have hhi' : n / 65536 < 65536 := by omega
      refine Step.movz (hk 0 (by decide)) ?_
      refine Step.movk (hk 1 (by decide)) ?_
      refine Step.cmp_reg (by rw [hk 2 (by decide)]; rfl) ?_
      refine h _ ?_ ?_ rfl ?_
      · simp only [cs_subs, Frame.xz, getRegOrZr_low_reg, setRegOrZr_low_reg, BitVec.setWidth_eq,
          ShiftRegExpr.interp, getXReg_setXReg_self, getXReg_setXReg_ne _ _ hne.symm, movz_val _ hlo,
          UInt64.toBitVec_ofBitVec, movk_val _ _ hlo hhi', BitVec.toNat_ofNat,
          UInt64.toNat_toBitVec, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero]
        congr 2; simp only [MemWidth.bits]; omega
      · simp [Frame.xz, getXReg_setXReg_ne _ _ hne.symm]
      · exact (((Clobbers.Agree.refl _ s).setXReg (by simp) _).setXReg (by simp) _).status rfl _

end Steps

/-- The bounds-checked dispatch's precondition: the selected entry fits when the index is in
bounds, and the table's bytes are at `jt`. Any index is allowed. -/
def CheckedPre (jt : Kraken.Label) (cases : List Kraken.Label) (r : Regs)
    (A : Kraken.Label → Int64) (R : Mem 64 → Prop) (s : MachineData) : Prop :=
  ((s.regs.getXReg r.idx).toNat < cases.length →
    Prel32Fits (A (cases.getD (s.regs.getXReg r.idx).toNat "")) (A jt)) ∧
    s.dmem =⋆ DataImage A (entries cases) (A jt) ⋆ R

/-- The bounds-checked dispatch's postcondition: control is at the indexed case label when the
index is below the table's length, and at `dflt` otherwise; memory is unchanged. -/
def CheckedPost (cases : List Kraken.Label) (dflt : Kraken.Label) (r : Regs)
    (A : Kraken.Label → Int64) (s : MachineData) (st : MachineState) : Prop :=
  st.pc = (if (s.regs.getXReg r.idx).toNat < cases.length
    then A (cases.getD (s.regs.getXReg r.idx).toNat "") else A dflt) ∧ memory st.data = memory s

/-- The bounds-checked dispatch's clobbers: the dispatch's, and NZCV. -/
def checkedClobbers (r : Regs) : Clobbers := { xregs := [r.idx, r.tmp], nzcv := true }

/-- **The bounds-checked dispatch's run**, from the first instruction of `checkCode` (`W`'s index
`k`): an index below the table's length reaches its case, any other `dflt`. The run starts at
the bounds check; a path entering past it (at the `b.hs`'s successor or inside `code`) is not
covered, and would read past the table with an out-of-range index. Every entry other than at the
first instruction, direct or computed, is the caller's obligation to rule out. `AArch64Asm.check`
discharges part of it for a declared dispatch: no label inside it (`Interface.dispatchContiguous`)
and no direct branch or `adr` of the program past its first instruction (`Interface.tableErrors`);
computed branches, returns and other modules' code remain the caller's. -/
theorem checked_runs (R : SymbolResolver) (jt dflt : Kraken.Label) (cases : List Kraken.Label)
    (r : Regs) (hn : cases.length < 2 ^ 32) (W : Code) [WellFormedLayout W] (k : Nat)
    (hget : ∀ j < (checkCode r cases.length dflt ++ code jt r).length,
      W[k + j]? = (checkCode r cases.length dflt ++ code jt r)[j]?)
    (A : Kraken.Label → Int64) (hres : Resolves W (dflt :: jt :: cases) A) (Rm : Mem 64 → Prop) :
    LRuns machine R W k (CheckedPre jt cases r A Rm)
      (fun s st => CheckedPost cases dflt r A s st ∧ (checkedClobbers r).Agree s st.data) := by
  intro s ⟨hfit, hmem⟩
  have hdflt : @label! W.toExecutable.labels dflt = A dflt :=
    Labels.label!_of_label? (hres dflt List.mem_cons_self)
  have hlen : (checkCode r cases.length dflt).length = (bound r cases.length).length + 1 := by
    simp [checkCode]
  refine bound_runs r hn (fun j hj => by
    rw [hget j (by simp [checkCode]; omega), checkCode, List.append_assoc,
      List.getElem?_append_left hj]) ?_
  intro s' hcs hidx hm hag
  have hagree : (boundClobbers r).Sub (checkedClobbers r) :=
    ⟨by simp [checkedClobbers], fun h => by simp at h, fun _ => rfl, fun h => by simp at h,
      fun h => by simp at h⟩
  have hkb : W[k + (bound r cases.length).length]? = some (bhs dflt) := by
    rw [hget _ (by simp [checkCode]), checkCode, List.append_assoc,
      List.getElem?_append_right (by omega)]
    simp
  refine Step.b_cond hkb ?_ ?_
  · -- Out of bounds: to `dflt`.
    intro hc
    rw [hcs] at hc
    have hout : ¬ (s.regs.getXReg r.idx).toNat < cases.length := by simpa using hc
    refine .done _ ⟨⟨?_, hm⟩, hag.mono hagree⟩
    simp only [hout, ite_false, Step.target, evalBranchTarget_label, hdflt]
  · -- In bounds: on to the dispatch.
    intro hc
    rw [hcs] at hc
    have hin : (s.regs.getXReg r.idx).toNat < cases.length := by simpa using hc
    have hd := table_runs R jt cases r W (k + (bound r cases.length).length + 1) (fun j hj => by
        rw [Nat.add_assoc, Nat.add_assoc, hget _ (by simp [checkCode] at hj ⊢; omega),
          List.getElem?_append_right (by simp [checkCode])]
        congr 1; simp [checkCode]; omega)
      A (fun x hx => hres x (List.mem_cons_of_mem _ hx)) Rm s'
      ⟨by rw [hidx]; exact hin, by rw [hidx]; exact hfit hin, dmem_of_memory hm ▸ hmem⟩
    refine eventually_weaken _ _ _ _ ?_ hd
    rintro st ⟨⟨hpc, hm'⟩, ha⟩
    refine ⟨⟨?_, hm'.trans hm⟩, ?_⟩
    · rw [hpc, hidx]; simp [hin]
    · exact (hag.trans ha).mono ⟨by simp [checkedClobbers, clobbers],
        fun h => by simp [clobbers] at h, fun _ => rfl, fun h => by simp [clobbers] at h,
        fun h => by simp [clobbers] at h⟩

/-- **`Jump.tableChecked`**: `Jump.table` behind a bounds check (`checkCode`): any index is
allowed, and an index `≥ n` (unsigned) goes to `dflt`. NZCV is clobbered as well. The length
must be below `2 ^ 32`; the `adrp`'s page displacement to the table must fit (`AdrpFits`, at the
dispatch's first instruction), unused by the proof; `b.hs dflt` must reach `dflt` unrelaxed
(within 1 MiB), which `AArch64Asm.check` requires of a declared table (`checkedDecl`). The
specification is for entry at the bounds check's first instruction (`checked_runs`): the
caller must not branch past it. -/
def tableChecked (bti : Bti) (jt dflt : Kraken.Label) (cases : List Kraken.Label) (r : Regs) :
    Linked (Mem 64 → Prop) where
  prog := checkCode r cases.length dflt ++ code jt r
  clobbers := checkedClobbers r
  data := [tableBlock jt cases]
  externs := dflt :: jt :: cases
  landingPads := bti.landingPads cases
  pre lv A R s := cases.length < 2 ^ 32 ∧
    AdrpFits (A jt) (addrIn _ lv (checkCode r cases.length dflt).length) ∧
    CheckedPre jt cases r A R s
  post _ A _ s st := CheckedPost cases dflt r A s st
  spec Rs _ W _ i _ hsub A R hres s hs :=
    checked_runs Rs jt dflt cases r hs.1 W i hsub.get A hres R s hs.2.2

/-- **A trapping default**: when `dflt` is the start of a terminal fragment `t` of the unit
(`Sub t.prog W j`, say `Builtin.trap`), an out-of-range index runs the bounds-checked dispatch
into `t`'s `brk` (`Terminal.run_in_withResolver`), given `t`'s precondition in every state the
check can leave (only `idx`, `tmp` and NZCV changed, memory unchanged). -/
theorem checked_traps {G : Type} (R : SymbolResolver) (jt dflt : Kraken.Label)
    (cases : List Kraken.Label) (r : Regs) (hn : cases.length < 2 ^ 32) (W : Code)
    [WellFormedLayout W] (k : Nat)
    (hget : ∀ j < (checkCode r cases.length dflt ++ code jt r).length,
      W[k + j]? = (checkCode r cases.length dflt ++ code jt r)[j]?)
    (A : Kraken.Label → Int64) (hres : Resolves W (dflt :: jt :: cases) A) (Rm : Mem 64 → Prop)
    (t : Terminal G) (hrf : ResolverFree machine t.prog) {lt : WellFormedLayout t.prog} {j : Nat}
    (hsub : Sub t.prog W j) (hd : A dflt = W.toExecutable.addrOf j) (g : G) (s : MachineData)
    (hs : CheckedPre jt cases r A Rm s) (hout : cases.length ≤ (s.regs.getXReg r.idx).toNat)
    (ht : ∀ s', (checkedClobbers r).Agree s s' → memory s' = memory s → t.pre lt g s') :
    Step.Run R W (fun st => @AtBrk t.prog lt.toLayout st ∧ AtBrk W st ∧
      ∃ s', (checkedClobbers r).Agree s s' ∧ t.post lt g s' st.data ∧ t.clobbers.Agree s' st.data)
      ⟨s, W.toExecutable.addrOf k⟩ := by
  refine eventually_trans _ _ _ _ (checked_runs R jt dflt cases r hn W k hget A hres Rm s hs) ?_
  rintro ⟨d, pc⟩ ⟨⟨hpc, hm⟩, ha⟩
  dsimp only at hpc hm ha
  simp only [Nat.not_lt.mpr hout, ite_false, hd] at hpc
  subst hpc
  refine eventually_weaken _ _ _ _ ?_
    (Terminal.run_in_withResolver t R hrf hsub g d (ht d ha hm))
  rintro st ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, d, ha, h3, h4⟩

/-! ## The checked constructors -/

/-- **`Jump.table`'s declaration** for the checker (`Target.jumpTables`): its base, ordered cases
and dispatch registers. `AArch64Asm.check` finds the dispatch the program emits for that base
(`Interface.dispatchSites`), requires it to use these registers and not to follow a bounds check
of its index (that is `checkedDecl`'s; a guard of another shape, such as `cmp xI, xLimit` with
another register, is not recognized, and the index's bounds are the caller's), the emitted slots to be exactly the entries, the base to
be a non-replaceable label in a non-executable section, and the cases to be non-replaceable
labels followed by instructions (`Interface.tableErrors`, `Interface.branchTargetErrors`). -/
def decl (jt : Kraken.Label) (cases : List Kraken.Label) (r : Regs) : JumpTableDecl :=
  { base := jt, cases, regs := r }

/-- **`Jump.tableChecked`'s declaration**: `decl` with the default, which `check` requires the
dispatch to be preceded by exactly `checkCode r cases.length dflt`, with its `b.hs` unrelaxed, and
to be a code target like the cases. -/
def checkedDecl (jt dflt : Kraken.Label) (cases : List Kraken.Label) (r : Regs) : JumpTableDecl :=
  { base := jt, cases, regs := r, dflt := some dflt }

/-- The code `check` matches for `decl` is `table`'s. -/
theorem decl_dispatch (bti : Bti) (jt : Kraken.Label) (cases : List Kraken.Label) (r : Regs) :
    (decl jt cases r).dispatch = (table bti jt cases r).prog := by
  simp [decl, JumpTableDecl.dispatch, table]

/-- The code `check` matches for `checkedDecl` is `tableChecked`'s. -/
theorem checkedDecl_dispatch (bti : Bti) (jt dflt : Kraken.Label) (cases : List Kraken.Label)
    (r : Regs) : (checkedDecl jt dflt cases r).dispatch = (tableChecked bti jt dflt cases r).prog :=
  rfl

/-- Why `jt` and `cases` cannot make a table: no cases, or a base that is not a `.L` label. A
global or weak base could be replaced by another definition, and the dispatch would load the
replacement's address while the entries stay relative to this table (`.L` names are never
symbols: `as` keeps none in the symbol table, and the checker refuses one among the program's
symbols). -/
def problem? (jt : Kraken.Label) (cases : List Kraken.Label) : Option String :=
  if cases.isEmpty then some "a jump table needs at least one case"
  else if !Names.isLocalLabel jt then
    some s!"the jump table's base {jt} is not a .L local label (a global or weak base could be \
      replaced by another definition)"
  else none

/-- **`Jump.table`, checked**: refused when `problem?` says so. -/
def table? (bti : Bti) (jt : Kraken.Label) (cases : List Kraken.Label) (r : Regs) :
    Except String (Linked (Mem 64 → Prop)) :=
  match problem? jt cases with
  | some e => .error e
  | none => .ok (table bti jt cases r)

/-- **`Jump.tableChecked`, checked**: refused when `problem?` says so. -/
def tableChecked? (bti : Bti) (jt dflt : Kraken.Label) (cases : List Kraken.Label) (r : Regs) :
    Except String (Linked (Mem 64 → Prop)) :=
  match problem? jt cases with
  | some e => .error e
  | none => .ok (tableChecked bti jt dflt cases r)

/-! ## In a frame body -/

/-- **`Jump.table` as a frame body part**: its code as a `Frame.FnPart.dispatch` whose declared
`br` targets are the cases, which `Frame.function` requires to be `.L` labels of the body; refused
as `table?` refuses. The table itself is data, emitted outside the function
(`Linked.dataSections`). -/
def tablePart (bti : Bti) (jt : Kraken.Label) (cases : List Kraken.Label) (r : Regs) :
    Except String Frame.FnPart :=
  (table? bti jt cases r).map fun t => .dispatch t.toFragment cases

/-- **`Jump.tableChecked` as a frame body part** (see `tablePart`); `dflt`, reached by `b.hs`,
must be a `.L` label of the body too, as every direct branch's target. -/
def tableCheckedPart (bti : Bti) (jt dflt : Kraken.Label) (cases : List Kraken.Label) (r : Regs) :
    Except String Frame.FnPart :=
  (tableChecked? bti jt dflt cases r).map fun t => .dispatch t.toFragment cases

end AArch64Asm.Jump
