/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Json.Program
public import LeanX86Asm.Json.RoundTripX86

/-!
# Round trip of the program encoding

**`fromJson_toJson`**: `Program.fromJson (Program.toJson p) = .ok p` for every program `p`.

This is the round trip at the level of `Lean.Json` values. The text layer (Lean core's JSON
printer and parser, `Program.toJsonString` and `Program.fromJsonString`) is not proved; the
tests check it on generated programs (`tests/JsonTests.lean`).
-/

@[expose] public section

open Lean

namespace LeanX86Asm.JsonFmt

open X64

attribute [local simp] bind Except.bind pure Except.pure Functor.map Except.map withCtx List.lookup
  field_eq fieldAs fieldOpt fieldD lookup_obj checkKeys_obj getStr getBool getNat_nat getInt_int
  decConst_enc decInstr_encInstr

theorem decFlags_enc (f : SectionFlags) : decFlags (encFlags f) = .ok f := by
  simp [decFlags, encFlags]

theorem decSectionName_enc (s : SectionName) : decSectionName (encSectionName s) = .ok s := by
  cases s <;> simp [decSectionName, encSectionName, SectionName.name, sectionTable, getEnum,
    decFlags_enc]

theorem decCfi_enc (c : CfiDirective) : decCfi (encCfi c) = .ok c := by
  cases c <;> simp [decCfi, encCfi]

theorem decByte_enc (x : UInt8) : decByte (nat x.toNat) = .ok x := by
  have h : (x.toNat : Int) < 256 := by have := UInt8.toNat_lt x; omega
  simp [decByte, getIntIn, nat, h]

theorem decBytes_enc (b : ByteArray) : decBytes (encBytes b) = .ok b := by
  simp only [decBytes, encBytes]
  rw [getList_arr (fun a _ => decByte_enc a)]
  simp

attribute [local simp] decFlags_enc decSectionName_enc decCfi_enc decBytes_enc

theorem decItem_enc (it : Item x86_64) : decItem (encItem it) = .ok it := by
  cases it with
  | kraken d =>
    cases d with
    | instr i =>
      have := decInstr_encInstr i
      simp [decItem, encItem, itemKind, itemKinds, this]
    | word n e =>
      have := decConst_enc e
      simp [decItem, encItem, itemKind, itemKinds, decSized, this]
    | _ => simp [decItem, encItem, itemKind, itemKinds]
  | _ => simp [decItem, encItem, itemKind, itemKinds]

theorem decSection_enc (s : Section x86_64) : decSection (encSection s) = .ok s := by
  have := getList_arr (f := encItem) (fun it _ => decItem_enc it) (l := s.items)
  simp [decSection, encSection, this]

theorem decSymSize_enc (s : SymSize) : decSymSize (encSymSize s) = .ok s := by
  cases s <;> simp [decSymSize, encSymSize]

@[simp] theorem isNull_encDefinition (d : Definition) : isNull (encDefinition d) = false := by
  cases d <;> rfl

theorem decDefinition_enc (d : Definition) : decDefinition (encDefinition d) = .ok d := by
  cases d <;> simp [decDefinition, encDefinition, decSymSize_enc]

theorem decSymbol_enc (s : Symbol) : decSymbol (encSymbol s) = .ok s := by
  obtain ⟨name, b, v, t, d⟩ := s
  cases b <;> cases v <;> cases t <;> cases d <;>
    simp [decSymbol, encSymbol, opt, getEnum, bindingTable, bindingName, visibilityTable,
      visibilityName, symTypeTable, symTypeName, decDefinition_enc]

/-- **Round trip** of the program encoding, at the level of `Lean.Json` values. -/
theorem fromJson_toJson (p : Program x86_64) : Program.fromJson p.toJson = .ok p := by
  obtain ⟨secs, syms, files⟩ := p
  have hs := getList_arr (f := encSection) (fun s _ => decSection_enc s) (l := secs)
  have hy := getList_arr (f := encSymbol) (fun s _ => decSymbol_enc s) (l := syms)
  have hf := getList_arr (f := Json.str) (dec := getStr) (fun _ _ => rfl) (l := files)
  simp [Program.fromJson, Program.fromJsonRaw, Except.mapError, Program.toJson, checkVersion, formatName, formatVersion, hs, hy, hf,
    nat, getInt_int]

end LeanX86Asm.JsonFmt
