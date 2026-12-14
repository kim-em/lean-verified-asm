/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Json.X86

/-!
# Round trip of the instruction encoding

`decInstr (encInstr i) = .ok i` for every Kraken instruction (`decInstr_encInstr`), built from
the same property of each part: registers, constants, addresses, operands and operations.
-/

@[expose] public section

open Lean
open VerifiedAsm

open VerifiedAsm VerifiedAsm.JsonFmt
namespace X86Asm.JsonFmt.X64

attribute [local simp] bind Except.bind pure Except.pure Functor.map Except.map withCtx List.lookup
  field_eq fieldAs

theorem regOf_regName {w : Width} (r : Reg w) : regOf w (regName r) = some r := by
  cases r with
  | low r w => cases w <;> cases r <;> rfl
  | _ => rfl

theorem lowOfW64_name (r : Reg64) : lowOfW64 (reg64Name r) = some r := by
  cases r <;> rfl

theorem avxRegOf_name {w : AvxWidth} (r : AvxReg w) : avxRegOf w (avxRegName r) = some r := by
  cases r with
  | xmm r => cases r <;> rfl
  | ymm r => cases r <;> rfl
  | zmm r => cases r <;> rfl

theorem decReg_enc {w : Width} (r : Reg w) : decReg w (encReg r) = .ok r := by
  simp [decReg, encReg, getStr, regOf_regName]

theorem decReg64_enc (r : Reg64) : decReg64 (.str (reg64Name r)) = .ok r := by
  simp [decReg64, getStr, lowOfW64_name]

theorem decAvxReg_enc {w : AvxWidth} (r : AvxReg w) : decAvxReg w (encAvxReg r) = .ok r := by
  simp [decAvxReg, encAvxReg, getStr, avxRegOf_name]

theorem decWidth_enc (w : Width) : decWidth (encWidth w) = .ok w := by
  cases w <;> rfl

theorem decAvxWidth_enc (w : AvxWidth) : decAvxWidth (encAvxWidth w) = .ok w := by
  cases w <;> rfl

theorem cond_enc (cc : CondCode) : getEnum condTable "condition code" (.str (condName cc)) = .ok cc := by
  cases cc <;> rfl

theorem mod_enc (m : SymModifier) :
    getEnum modTable "relocation modifier" (.str (toString m)) = .ok m := by
  cases m <;> rfl

theorem seg_enc (s : Segment) : getEnum segTable "segment" (.str (segName s)) = .ok s := by
  cases s <;> rfl

theorem hint_enc (h : PrefetchLevel) : getEnum hintTable "prefetch hint" (.str (hintName h)) = .ok h := by
  cases h <;> rfl

theorem decInt64_enc (i : Int64) : decInt64 (int i.toInt) = .ok i := by
  have h1 := Int64.le_toInt i
  have h2 := Int64.toInt_lt i
  simp at h1 h2
  simp [decInt64, getIntIn, getInt_int, h1, h2]

/-- Field lookup in an encoded object, by evaluation. -/
theorem lookup_obj {l : List (String × Json)} (hd : (l.map (·.1)).Nodup) (k : String) :
    lookup? (obj l) k = l.lookup k := obj_lookup hd k

theorem decConst_enc (c : ConstExpr) : decConst (encConst c) = .ok c := by
  induction c with
  | label l =>
    rw [encConst, obj, decConst]; rw [← obj]
    simp [decConstObj, lookup_obj, checkKeys_obj, getStr]
  | sym m l =>
    rw [encConst, obj, decConst]; rw [← obj]
    simp [decConstObj, lookup_obj, checkKeys_obj, fieldAs, getStr, mod_enc]
  | int64 i =>
    have h := decInt64_enc i
    simp only [int] at h
    simp [encConst, decConst, int, h]
  | before_current_instruction => simp [encConst, decConst]
  | after_current_instruction => simp [encConst, decConst]
  | add a b iha ihb => simp [encConst, decConst, iha, ihb]
  | sub a b iha ihb => simp [encConst, decConst, iha, ihb]

attribute [local simp] fieldOpt fieldD lookup_obj checkKeys_obj getStr getBool getNat_nat
  decReg_enc decReg64_enc decAvxReg_enc decWidth_enc decAvxWidth_enc cond_enc mod_enc seg_enc
  hint_enc decConst_enc

theorem decBase_enc (b : RegOrRip) :
    decBase (encBase b) = .ok b := by
  cases b with
  | rip => rfl
  | reg r => cases r <;> rfl

attribute [local simp] decBase_enc

@[simp] theorem isNull_encBase (b : RegOrRip) : isNull (encBase b) = false := by
  cases b <;> rfl

theorem decIndex_enc (i : AddrIndex) : decIndex (encIndex i) = .ok i := by
  obtain ⟨r, sc⟩ := i
  cases sc <;> simp [decIndex, encIndex, decScale, nat, int, getNat, getInt]

@[simp] theorem isNull_encIndex (i : AddrIndex) : isNull (encIndex i) = false := rfl

theorem decAddr_enc (a : AddrExpr) : decAddr (encAddr a) = .ok a := by
  obtain ⟨base, idx, disp, seg⟩ := a
  cases base <;> cases idx <;> cases seg <;> simp [decAddr, encAddr, opt, decIndex_enc]

attribute [local simp] decAddr_enc

theorem decMem_enc (a : AddrExpr) : decMem (obj [("mem", encAddr a)]) = .ok a := by
  simp [decMem]

attribute [local simp] decMem_enc

@[simp] theorem isStr_encReg {w} (r : Reg w) : isStr (encReg r) = true := rfl
@[simp] theorem isStr_encAvxReg {w} (r : AvxReg w) : isStr (encAvxReg r) = true := rfl
@[simp] theorem isNull_encReg {w} (r : Reg w) : isNull (encReg r) = false := rfl
@[simp] theorem isNull_encAvxReg {w} (r : AvxReg w) : isNull (encAvxReg r) = false := rfl

theorem decRm_enc {w} (x : RegOrMem w) : decRm w (encRm x) = .ok x := by
  cases x <;> simp [decRm, encRm]

theorem decAvxRm_enc {w} (x : AvxRegOrMem w) : decAvxRm w (encAvxRm x) = .ok x := by
  cases x <;> simp [decAvxRm, encAvxRm]

theorem decOperand_enc {w} (x : Operand w) : decOperand w (encOperand x) = .ok x := by
  rcases x with (_ | _) | _ <;> simp [decOperand, encOperand, encRm, decImm]

theorem decCount_enc (x : ShiftCountExpr) : decCount (encCount x) = .ok x := by
  cases x <;> simp [decCount, encCount, decImm]

theorem decTarget_enc (x : RelRegOrMem) : decTarget (encTarget x) = .ok x := by
  cases x <;> simp [decTarget, encTarget]

@[simp] theorem isNull_encRm {w} (x : RegOrMem w) : isNull (encRm x) = false := by
  cases x <;> rfl

@[simp] theorem isNull_nat (n : Nat) : isNull (nat n) = false := rfl

attribute [local simp] decRm_enc decAvxRm_enc decOperand_enc decCount_enc decTarget_enc

theorem decOperation_enc {aw w : Width} {lock : Bool} (op : Operation w) :
    decOperation (obj (("op", .str (encOperation op).1) :: ("size", encWidth w) ::
      ("addrSize", encWidth aw) :: ("lock", .bool lock) :: (encOperation op).2)) w
      (encOperation op).1 = .ok op := by
  cases op
  case imul d _ _ => cases d <;> simp [encOperation, decOperation, instrKeys, opt]
  case nopalign _ p => cases p <;> simp [encOperation, decOperation, instrKeys, opt]
  all_goals simp [encOperation, decOperation, instrKeys]

theorem decAvxOperation_enc {aw : Width} {w : AvxWidth} (op : AvxOperation w) :
    decAvxOperation (obj (("op", .str (encAvxOperation op).1) :: ("vsize", encAvxWidth w) ::
      ("addrSize", encWidth aw) :: (encAvxOperation op).2)) w
      (encAvxOperation op).1 = .ok op := by
  cases op <;> simp [encAvxOperation, decAvxOperation, avxInstrKeys]

theorem encOperation_keys {w} (op : Operation w) :
    ((encOperation op).2.map (·.1)).Nodup ∧
      ∀ k ∈ (encOperation op).2.map (·.1), k ∉ ["op", "size", "addrSize", "lock", "vsize"] := by
  cases op <;> simp [encOperation]

theorem encAvxOperation_keys {w} (op : AvxOperation w) :
    ((encAvxOperation op).2.map (·.1)).Nodup ∧
      ∀ k ∈ (encAvxOperation op).2.map (·.1), k ∉ ["op", "vsize", "addrSize"] := by
  cases op <;> simp [encAvxOperation]

theorem lookup_cons_ne {k k' : String} {v : Json} {l : List (String × Json)} (h : k ≠ k') :
    ((k', v) :: l).lookup k = l.lookup k := by
  have : (k == k') = false := by simpa using h
  simp [List.lookup, this]

theorem lookup_not_mem {k : String} {l : List (String × Json)} (h : k ∉ l.map (·.1)) :
    l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k', v⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [lookup_cons_ne h.1]; exact ih h.2

/-- **Round trip** of the instruction encoding. -/
theorem decInstr_encInstr (i : Instr) : decInstr (encInstr i) = .ok i := by
  cases i with
  | regular aw w op lock =>
    have := decOperation_enc (aw := aw) (lock := lock) op
    obtain ⟨hnd, hk⟩ := encOperation_keys op
    have hv : "vsize" ∉ (encOperation op).2.map (·.1) := fun h => hk _ h (by simp)
    have hnd' : ((("op", Json.str (encOperation op).1) :: ("size", encWidth w) ::
        ("addrSize", encWidth aw) :: ("lock", Json.bool lock) :: (encOperation op).2).map
        (·.1)).Nodup := by
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, hnd⟩ <;>
        first | decide | exact fun h => hk _ h (by simp)
    simp [encInstr, decInstr, lookup_obj hnd', lookup_not_mem hv, this]
  | avx aw w op =>
    have := decAvxOperation_enc (aw := aw) op
    obtain ⟨hnd, hk⟩ := encAvxOperation_keys op
    have hnd' : ((("op", Json.str (encAvxOperation op).1) :: ("vsize", encAvxWidth w) ::
        ("addrSize", encWidth aw) :: (encAvxOperation op).2).map (·.1)).Nodup := by
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, hnd⟩ <;>
        first | decide | exact fun h => hk _ h (by simp)
    simp [encInstr, decInstr, lookup_obj hnd', this]

end X86Asm.JsonFmt.X64
