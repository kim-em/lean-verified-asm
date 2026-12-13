/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import LeanX86Asm.Link.Chain
import LeanX86Asm.Encode.Lower

/-!
# Proof-level tests of chaining link code with linked fragments

These are not in `tests/LinkTests.lean`: they need `LeanX86Asm.Link.Chain`, and so
`LeanX86Asm.Link.Lowering`, whose `rfl` and correctness proofs pin the emitted sequences, so
`LinkTests` must not depend on them. With that dependency, a mutation of an emitter
(`tests/link-mutations.py`) fails to compile before any `#guard` of `LinkTests` runs. They run at
build time (`lake build ChainTests`).
-/

open LeanX86Asm

/-! ## A GOT load, then a pool load, on a concrete layout

`Link.gotLoad_then_loadFloat` at `0x10000` with instruction sizes 7, 3 and 8: the first `movq`
ends at `0x10007` (`addrOf 1`), the second at `0x1000a` (`addrOf 2`), the pool load at `0x10012`
(`addrOf 3`). A filler instruction of `2 ^ 31 - 1` bytes follows, so the pool label is at
`0x80010011`, exactly `2 ^ 31 - 1` past the end of the pool load: it fits from `addrOf 3` but
not from `addrOf 2`, so the pool premise must be measured from the end of the load. The theorem
is invoked at both ends of the GOT slot's range from the end of the first `movq`:
`0x10007 + (2 ^ 31 - 1)` (out of range from its start, `addrOf 0`) and `0x10007 - 2 ^ 31` (out
of range from `addrOf 2`), so the GOT premise must be measured from `addrOf 1`; one byte beyond
either end is out of range. `chain_runs` also takes both fits as explicitly typed hypotheses.
The run falls through to `0x10012` with `v` in `%rax`, `1.0` in the low lane of `%xmm0`, bits
127:64 clear, bits 511:128 as they began and memory unchanged. -/

section Chain

open LeanX86Asm.Link LeanX86Asm.Link.LinkModel
open Kraken (WellFormedLayout)
set_option warn.classDefReducibility false

/-- `1.0` as a `double`. -/
abbrev one : Const.FloatConst := .f64 0x3ff0000000000000

abbrev chainP : _root_.Program :=
  Seq.gotLoad "sym" .rax ++ ((Const.loadFloatAt "l" one ⟨.mm0, rfl⟩).prog ++
    [.instr (Instr.regular .W64 .W64 .endbr64 false), .label "l"])

def chainLay : WellFormedLayout chainP where
  start := 0x10000
  instrSize i := [7, 3, 8, 0x7fffffff].getD i 1
  instrSize_pos i := by
    simp only [List.getD_eq_getElem?_getD]
    rcases i with _ | _ | _ | _ | i <;> simp
  no_overflow := by decide
  unique_labels := by decide

theorem chain_addrs : addrIn chainP chainLay 1 = 0x10007 ∧ addrIn chainP chainLay 2 = 0x1000a ∧
    addrIn chainP chainLay 3 = 0x10012 ∧ addrIn chainP chainLay 4 = 0x80010011 := by decide

theorem chain_l : @Kraken.Labels.label?
    (@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).labels "l" = some 0x80010011 := by
  rw [@Kraken.label?_eq_some_addrOf _ _ _ chainLay.toLayout "l" 4 (by decide)]
  decide

/-- What the chained run ends with, from `s`. -/
def ChainEnd (v : UInt64) (s : MachineData) (st : MachineState) : Prop :=
  st.pc = 0x10012 ∧ regVal st.data.regs .rax = v ∧
    (st.data.zmms.get512 .mm0).extractLsb' 0 64 = 0x3ff0000000000000 ∧
    (st.data.zmms.get512 .mm0).extractLsb' 64 64 = 0 ∧
    (st.data.zmms.get512 .mm0).extractLsb' 128 384 = (s.zmms.get512 .mm0).extractLsb' 128 384 ∧
    st.data.dmem = s.dmem

/-- The pool image at the pool label. -/
abbrev chainPool : Kraken.Label → Int64 := fun _ => 0x80010011

/-- The theorem at a GOT slot `slot` whose fit from the end of the first `movq` is `hgot`, with
the pool fit from the end of the pool load `hpool`. -/
theorem chain_runs (R : SymbolResolver) (v : UInt64) (slot : Int64)
    (hslot : R.symbol? .got "sym" = some slot)
    (hgot : RipFits slot
      ((@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).addrOf 1))
    (hpool : RipFits (chainPool "l")
      ((@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).addrOf 3))
    (a : Int64) (Rest : DataMem → Prop) (s : MachineData)
    (hmem : s.dmem =⋆ GotFilled slot a ⋆ Eq (v.At a.toBitVec) ⋆
      (DataImage chainPool [one.dir] 0x80010011 ⋆ Rest)) :
    Eventually (step1 ((@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).withResolver R))
      (ChainEnd v s) ⟨s, (@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).startAddr⟩ :=
  eventually_weaken _ _ _ _
    (fun _ ⟨hpc, hv, hld, hm⟩ =>
      ⟨hpc.trans chain_addrs.2.2.1, hv, hld.1, hld.2.1, hld.2.2, hm⟩)
    (@gotLoad_then_loadFloat R "sym" _ .rax "l" one ⟨.mm0, rfl⟩ chainLay slot a hslot
      hgot v chainPool chain_l hpool Rest s hmem)

/-- The pool fit premise holds at the positive limit (from the end of the load). -/
theorem chain_pool_fits : RipFits (chainPool "l")
    ((@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).addrOf 3) := by
  unfold RipFits Fits32; decide

/-- The upper end: the slot `2 ^ 31 - 1` past the end of the first `movq`. -/
example (R : SymbolResolver) (v : UInt64)
    (hslot : R.symbol? .got "sym" = some (0x80010006 : Int64)) (a : Int64)
    (Rest : DataMem → Prop) (s : MachineData)
    (hmem : s.dmem =⋆ GotFilled (0x80010006 : Int64) a ⋆ Eq (v.At a.toBitVec) ⋆
      (DataImage chainPool [one.dir] 0x80010011 ⋆ Rest)) :
    Eventually (step1 ((@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).withResolver R))
      (ChainEnd v s) ⟨s, (@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).startAddr⟩ :=
  @gotLoad_then_loadFloat R "sym" _ .rax "l" one ⟨.mm0, rfl⟩ chainLay _ a hslot
    (by unfold RipFits Fits32; decide) v chainPool chain_l
    (by unfold RipFits Fits32; decide) Rest s hmem |>
  eventually_weaken _ _ _ _
    (fun _ ⟨hpc, hv, hld, hm⟩ =>
      ⟨hpc.trans chain_addrs.2.2.1, hv, hld.1, hld.2.1, hld.2.2, hm⟩)

/-- The lower end: the slot `2 ^ 31` before the end of the first `movq` (`0x10007 - 2 ^ 31`). -/
example (R : SymbolResolver) (v : UInt64)
    (hslot : R.symbol? .got "sym" = some (0x10007 - 0x80000000 : Int64)) (a : Int64)
    (Rest : DataMem → Prop) (s : MachineData)
    (hmem : s.dmem =⋆ GotFilled (0x10007 - 0x80000000 : Int64) a ⋆ Eq (v.At a.toBitVec) ⋆
      (DataImage chainPool [one.dir] 0x80010011 ⋆ Rest)) :
    Eventually (step1 ((@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).withResolver R))
      (ChainEnd v s) ⟨s, (@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).startAddr⟩ :=
  chain_runs R v _ hslot (by unfold RipFits Fits32; decide) chain_pool_fits a Rest s hmem

/-- The fixture's own pool load (directive 2 of `chainP`), encoded and resolved at its address
in `chainLay` with the pool label at its `chainLay` address plus `bump`; `none` if it is not an
instruction, does not encode, or its encoding is not the layout's size. -/
def chainPoolLoad (bump : Int) : Option (Except Encode.ResolveError (List UInt8)) := do
  let .instr i ← chainP[2]? | none
  let f ← (Encode.encode i).toOption
  let pool ← (@Kraken.Program.toExecutable _ _ chainP chainLay.toLayout).labels.label? "l"
  if f.bytes.length != chainLay.instrSize 2 then none
  some (f.resolve (fun l => if l == "l" then some (pool.toInt + bump) else none)
    (addrIn chainP chainLay 2).toInt)

-- With the label where the layout puts it, `0x7fffffff` past the end of the load, the fixup
-- resolves to displacement bytes `ff ff ff 7f`; one byte further it is rejected, the signed
-- 32-bit limit of `Encode.RelocKind.range`.
#guard (match chainPoolLoad 0 with
  | some (.ok bs) => bs == [0xf2, 0x0f, 0x10, 0x05, 0xff, 0xff, 0xff, 0x7f]
  | _ => false)
#guard (match chainPoolLoad 1 with
  | some (.error (.overflow ..)) => true
  | _ => false)

/-- One byte beyond either end of the GOT range is out of range, and the pool label is out of
range from the start of the pool load: the premises cannot be met from the wrong anchors. -/
example : ¬ RipFits (0x80010007 : Int64) (addrIn chainP chainLay 1) ∧
    ¬ RipFits (0x10007 - 0x80000001 : Int64) (addrIn chainP chainLay 1) ∧
    ¬ RipFits (0x80010011 : Int64) (addrIn chainP chainLay 2) := by
  unfold RipFits Fits32; decide

end Chain
