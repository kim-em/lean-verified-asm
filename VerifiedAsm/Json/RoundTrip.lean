/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Json.Program

/-!
# Round trip of the program encoding

**`Program.decodeJson_encodeJson`**: `Program.decodeJson A (Program.encodeJson p) = .ok p` for
every program `p` over an architecture `A` whose codec decodes what it encodes (`LawfulCodec A`). For x86-64,
`X86Asm.JsonFmt.fromJson_toJson` (in `X86Asm.Json.RoundTrip`) is this theorem for its codec.

This is the round trip at the level of `Lean.Json` values. The text layer (Lean core's JSON
printer and parser, `Program.encodeJsonString` and `Program.decodeJsonString`) is not proved; the
tests check it on generated programs (`tests/JsonTests.lean`).
-/

@[expose] public section

open Lean

namespace VerifiedAsm.JsonFmt

attribute [local simp] bind Except.bind pure Except.pure Functor.map Except.map withCtx List.lookup
  field_eq fieldAs fieldOpt fieldD obj_lookup checkKeys_obj getStr getBool getNat_nat getInt_int
  LawfulCodec.decInstr_encInstr LawfulCodec.decConst_encConst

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

section
variable {A : Arch} [Codec A] [LawfulCodec A]

theorem decItem_enc (it : Item A) : decItem (encItem it) = .ok it := by
  cases it with
  | kraken d =>
    cases d with
    | instr i =>
      have := LawfulCodec.decInstr_encInstr i
      simp [decItem, encItem, itemKind, itemKinds, this]
    | word n e =>
      have := LawfulCodec.decConst_encConst e
      simp [decItem, encItem, itemKind, itemKinds, decSized, this]
    | _ => simp [decItem, encItem, itemKind, itemKinds]
  | align k f => cases f <;> simp [decItem, encItem, itemKind, itemKinds]
  | _ => simp [decItem, encItem, itemKind, itemKinds]

theorem decSection_enc (s : Section A) : decSection (encSection s) = .ok s := by
  have := getList_arr (f := encItem) (fun it _ => decItem_enc it) (l := s.items)
  simp [decSection, encSection, this]

end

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

/-- **Round trip** of the program encoding, at the level of `Lean.Json` values, for every
architecture whose codec decodes what it encodes. -/
theorem _root_.VerifiedAsm.Program.decodeJson_encodeJson {A : Arch} [Codec A] [LawfulCodec A]
    (p : Program A) : Program.decodeJson A p.encodeJson = .ok p := by
  obtain ⟨secs, syms, files⟩ := p
  have hs := getList_arr (f := encSection) (fun s _ => decSection_enc s) (l := secs)
  have hy := getList_arr (f := encSymbol) (fun s _ => decSymbol_enc s) (l := syms)
  have hf := getList_arr (f := Json.str) (dec := getStr) (fun _ _ => rfl) (l := files)
  simp [Program.decodeJson, Program.decodeJsonRaw, Except.mapError, Program.encodeJson,
    checkVersion, formatName, formatNameV1, formatVersion, hs, hy, hf, nat, getInt_int]

end VerifiedAsm.JsonFmt
