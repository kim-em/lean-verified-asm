/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Json.AArch64

/-!
# Round trip of the AArch64 instruction encoding

`decInstr (encInstr i) = .ok i` for every Kraken AArch64 instruction (`decInstr_encInstr`), and
`decConst (encConst c) = .ok c` for every constant expression (`decConst_enc`), built from the
same property of each part: registers, enumerations, constants, operands, addresses and
operations.
-/

@[expose] public section

open Lean
open VerifiedAsm VerifiedAsm.JsonFmt
open Kraken.AArch64

namespace AArch64Asm.JsonFmt.A64

attribute [local simp] bind Except.bind pure Except.pure Functor.map Except.map withCtx List.lookup
  field_eq fieldAs

/-! ## Registers -/

theorem xOf_xName (r : XReg) : xOf (xName r) = some r := by cases r <;> rfl

theorem wOf_wName (r : XReg) : wOf (wName r) = some r := by cases r <;> rfl

theorem spOf_spName {w : RegWidth} (r : RegOrSp w) : spOf w (spName r) = some r := by
  obtain ⟨r, w⟩ := r
  cases w <;> cases r <;> simp [spOf, spName, xOf_xName, wOf_wName] <;> rfl

theorem zrOf_zrName {w : RegWidth} (r : RegOrZr w) : zrOf w (zrName r) = some r := by
  obtain ⟨r, w⟩ := r
  cases w <;> cases r <;> simp [zrOf, zrName, xOf_xName, wOf_wName] <;> rfl

theorem zrwOf_name (r : RegOrZrW) : zrwOf (zrName r.reg) = some r := by
  obtain ⟨w, ⟨r, w⟩⟩ := r
  cases w
  · cases r with
    | reg x => cases x <;> rfl
    | XZR => rfl
  · simp [zrwOf, zrOf_zrName]

theorem decSp_enc {w : RegWidth} (r : RegOrSp w) : decSp w (encSp r) = .ok r := by
  simp [decSp, encSp, getStr, spOf_spName]

theorem decZr_enc {w : RegWidth} (r : RegOrZr w) : decZr w (encZr r) = .ok r := by
  simp [decZr, encZr, getStr, zrOf_zrName]

theorem decZrW_enc (r : RegOrZrW) : decZrW (encZrW r) = .ok r := by
  simp [decZrW, encZrW, encZr, getStr, zrwOf_name]

theorem decWidth_enc (w : RegWidth) : decWidth (encWidth w) = .ok w := by
  cases w <;> rfl

/-! ## Enumerations -/

theorem cond_enc (c : CondCode) :
    getEnum condTable "condition code" (.str (condName c)) = .ok c := by cases c <;> rfl

theorem entry_enc (e : GotEntry) :
    getEnum entryTable "GOT entry" (.str (entryName e)) = .ok e := by cases e <;> rfl

theorem shift_enc (s : ShiftType) : getEnum shiftTable "shift" (.str (shiftName s)) = .ok s := by
  cases s <;> rfl

theorem extend_enc (e : ExtendType) :
    getEnum extendTable "extend" (.str (extendName e)) = .ok e := by cases e <;> rfl

theorem memExtend_enc (e : MemExtendType) :
    getEnum memExtendTable "index extend" (.str (memExtendName e)) = .ok e := by cases e <;> rfl

theorem index_enc (i : Index) : getEnum indexTable "index mode" (.str (indexName i)) = .ok i := by
  cases i <;> rfl

theorem prefetch_enc (p : PrefetchOp) :
    getEnum prefetchTable "prefetch operation" (.str (prefetchName p)) = .ok p := by
  cases p <;> rfl

theorem bti_enc (t : BTITargets) : getEnum btiTable "BTI target" (.str (btiName t)) = .ok t := by
  cases t <;> rfl

theorem key_enc (k : PACKey) : getEnum keyTable "key" (.str (keyName k)) = .ok k := by
  cases k <;> rfl

theorem sysReg_enc (s : SysReg) :
    getEnum sysRegTable "system register" (.str (sysRegName s)) = .ok s := by cases s <;> rfl

theorem barrier_enc (o : BarrierOp) :
    getEnum barrierTable "barrier option" (.str (barrierName o)) = .ok o := by cases o <;> rfl

theorem atomicOp_enc (o : AtomicOp) :
    getEnum atomicOpTable "atomic operation" (.str (atomicOpName o)) = .ok o := by cases o <;> rfl

theorem atomicOrder_enc (o : AtomicOrder) :
    getEnum atomicOrderTable "ordering" (.str (atomicOrderName o)) = .ok o := by cases o <;> rfl

theorem extendAmount_enc (a : ExtendAmount) :
    getNatEnum extendAmountTable "extend amount" (nat (extendAmountNat a)) = .ok a := by
  cases a <;> rfl

theorem memExtendAmount_enc (a : MemExtendAmount) :
    getNatEnum memExtendAmountTable "index shift" (nat (memExtendAmountNat a)) = .ok a := by
  cases a <;> rfl

theorem immShift_enc (s : ImmShift) :
    getNatEnum immShiftTable "immediate shift" (nat (immShiftNat s)) = .ok s := by
  cases s <;> rfl

theorem decMovShift_enc {w : RegWidth} (s : MovShift w) : decMovShift w (encMovShift s) = .ok s := by
  cases s <;> (try cases w) <;> rfl

theorem decInt64_enc (i : Int64) : decInt64 (int i.toInt) = .ok i := by
  have h1 := Int64.le_toInt i
  have h2 := Int64.toInt_lt i
  simp at h1 h2
  simp [decInt64, getIntIn, getInt_int, h1, h2]

/-! ## Constants -/

/-- Field lookup in an encoded object, by evaluation. -/
theorem lookup_obj {l : List (String × Json)} (hd : (l.map (·.1)).Nodup) (k : String) :
    lookup? (obj l) k = l.lookup k := obj_lookup hd k

theorem decConst_enc (c : ConstExpr) : decConst (encConst c) = .ok c := by
  induction c with
  | label l =>
    rw [encConst, obj, decConst]; rw [← obj]
    simp [decConstObj, lookup_obj, checkKeys_obj, getStr]
  | got_entry e l =>
    rw [encConst, obj, decConst]; rw [← obj]
    simp [decConstObj, decEntry, lookup_obj, checkKeys_obj, fieldAs, getStr, entry_enc]
  | got_entry_lo12 e l =>
    rw [encConst, obj, decConst]; rw [← obj]
    simp [decConstObj, decEntry, lookup_obj, checkKeys_obj, fieldAs, getStr, entry_enc]
  | tprel_hi12 l a =>
    rw [encConst, obj, decConst]; rw [← obj]
    simp [decConstObj, decTprel, lookup_obj, checkKeys_obj, fieldAs, fieldD, getStr,
      decInt64_enc]
  | tprel_lo12_nc l a =>
    rw [encConst, obj, decConst]; rw [← obj]
    simp [decConstObj, decTprel, lookup_obj, checkKeys_obj, fieldAs, fieldD, getStr,
      decInt64_enc]
  | int64 i =>
    have h := decInt64_enc i
    simp only [int] at h
    simp [encConst, decConst, int, h]
  | before_current_instruction => simp [encConst, decConst]
  | after_current_instruction => simp [encConst, decConst]
  | add a b iha ihb => simp [encConst, decConst, iha, ihb]
  | sub a b iha ihb => simp [encConst, decConst, iha, ihb]
  | pg_hi21 a ih => simp [encConst, decConst, ih]
  | lo12 a ih => simp [encConst, decConst, ih]

attribute [local simp] fieldOpt fieldD lookup_obj checkKeys_obj getStr getNat_nat decSp_enc decZr_enc
  decZrW_enc decWidth_enc cond_enc entry_enc shift_enc extend_enc memExtend_enc index_enc
  prefetch_enc bti_enc key_enc sysReg_enc barrier_enc atomicOp_enc atomicOrder_enc extendAmount_enc
  memExtendAmount_enc immShift_enc decMovShift_enc
  decInt64_enc decConst_enc

/-! ## Operands and addresses -/

@[simp] theorem isStr_encShiftReg {w : RegWidth} (s : ShiftRegExpr w) :
    isStr (encShiftReg s) = false := rfl

theorem decShiftReg_enc {w : RegWidth} (s : ShiftRegExpr w) :
    decShiftReg w (encShiftReg s) = .ok s := by
  obtain ⟨r, a, t⟩ := s
  simp [decShiftReg, encShiftReg]

theorem decExtOrImm_enc (x : ExtOrImmReg) : decExtOrImm (encExtOrImm x) = .ok x := by
  rcases x with ⟨r, ⟨t, a⟩⟩ | ⟨i, s⟩ <;> simp [decExtOrImm, encExtOrImm]

@[simp] theorem isNull_str' (s : String) : isNull (.str s) = false := rfl

theorem decAddr_enc (a : AddrExpr) : decAddr (encAddr a) = .ok a := by
  obtain ⟨b, off⟩ := a
  rcases off with ⟨i, (_ | x)⟩ | ⟨r, ⟨t, n⟩⟩ <;> simp [decAddr, encAddr, opt]

theorem decBase_enc (a : BaseAddrExpr) : decBase (encBase a) = .ok a := by
  obtain ⟨b⟩ := a
  simp [decBase, encBase]

theorem decUnscaled_enc (a : UnscaledAddrExpr) : decUnscaled (encUnscaled a) = .ok a := by
  obtain ⟨b, i⟩ := a
  simp [decUnscaled, encUnscaled]

theorem decAddrOrLit_enc (a : AddrOrLit) : decAddrOrLit (encAddrOrLit a) = .ok a := by
  rcases a with ⟨b, ⟨i, (_ | x)⟩ | ⟨r, ⟨t, n⟩⟩⟩ | (⟨l⟩ | ⟨e⟩ | ⟨e, l⟩) <;>
    simp [decAddrOrLit, encAddrOrLit, encAddr, decAddr, decEntry, opt]

attribute [local simp] decShiftReg_enc decExtOrImm_enc decAddr_enc decBase_enc decUnscaled_enc
  decAddrOrLit_enc

/-! ## Instructions -/

/-- The immediate of `brk` and `udf`. -/
theorem decImm16_enc (i : BitVec 16) : decImm16 (nat i.toNat) = .ok i := by
  simp [decImm16, getNat_nat, i.isLt]

/-- **Round trip** of the instruction encoding. -/
theorem decInstr_encInstr (i : Instr) : decInstr (encInstr i) = .ok i := by
  obtain ⟨w, op⟩ := i
  cases op
  case BTI t => cases t <;> simp [encInstr, encOperation, decInstr, decOperation, opt]
  all_goals simp [encInstr, encOperation, decInstr, decOperation, decImm16_enc]

end AArch64Asm.JsonFmt.A64
