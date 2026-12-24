/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Link.Range
public import X86Asm.Encode.Lower

/-!
# Relocations: the checked program's emitted relocations are representable

`Program.checkCodeModel` works on references as the program spells them. Representability is a
property of the relocations actually emitted, so this file connects the two:

* `itemFixups`: the relocations an item leaves for the linker: an instruction's fixups as the
  encoder emits them (`Encode.encode`), and a data word's relocation (`X86.wordFixup`, by
  `wordShape`, the kind `as` emits for it);
* `Fixup.resolvedByAs`: the fixups `as` resolves itself (a PC-relative one, without modifier, to
  a direct label of its own section, which for an instruction must not be a global or weak
  symbol), which leave no relocation;
* `Program.relocErrors`: every other fixup must have a kind the code model allows for its symbol
  (`CodeModel.kindOk`), or it is reported (`ErrorKind.relocKind`);
* `Program.checkLink`: `checkCodeModel` and `relocErrors` (the latter only at positions the former
  does not already report). `relocErrors` also rejects an instruction with a symbolic operand
  that the encoder cannot encode (`unencodedReference`), whose relocations would be unknown, so
  `itemFixups` is complete for a checked program (`Program.encode_ok_of_checkLink`);
* `Program.relocs_ok`: if `checkLink` finds nothing, then under the small model (with a link model
  that agrees with the symbol table on which names are indirect, and in which a copyable name
  the fixup refers to directly is bound to a definition in the final executable, `inUnit`)
  every fixup of every item of the program that `as` does not resolve resolves without overflow
  to `S + A - P` (or `S + A`), and
  `Program.instr_relocs_ok` restates it for an instruction's encoded fragment.

**Copy relocations.** Under `nonPic` with `assumeCopy` (opt-in) the checker allows the `direct` kinds against a copyable
name (`SymInfo.copy`, `Symbol.copyable`), although it is indirect, when the program also refers
to it from a read-only section and never through a branch or `@PLT` (`Program.checkCodeModel`).
The range theorem then needs the binding near the code. It is, because `ld` resolves the name to
a definition in the executable: one from another object or archive member, or the copy it makes
of a shared library's object (`R_X86_64_COPY`), which a non-GOT, non-PLT reference from a
read-only section forces (GNU `ld` 2.41 and 2.46, as black boxes). The hypothesis `hunit` of
`Program.relocs_ok` says that, for the fixup at hand, a `direct` relocation against a copyable
name is bound to such a definition (`LinkCore.inUnit`): the whole-link contract of
`assumeCopyRelocs` (`docs/ASM-x86_64.md`), which the checker cannot discharge, and which holds
trivially without `assumeCopy`. Then the name is not remote and
`SmallModel.bind` puts its binding in the window. The theorem was stated before for `kindOk` of
`M.pre`; it is now stated for `kindOk` of `M.remote` (indirect and not `inUnit`), which is the
same for every model without `inUnit` names.

**Canonical PLT entries.** Under `nonPic` with `assumePlt` (opt-in) the checker allows the
`direct` kinds against an extern function (`SymInfo.cplt`, `Symbol.canonicalPlt`) when the
program also refers to it absolutely from a read-only section (`Check.forcesCanonicalPlt`),
which makes `ld` give it a PLT entry in the executable and make that entry the function's
address for every module (psABI, *Function Addresses*). The function's binding is then that
entry, in the executable: hypothesis `hplt` of `Program.relocs_ok` (`LinkCore.inUnit` of the
name, for a `direct` fixup against it), the whole-link contract of `assumeCanonicalPlt`
(`docs/ASM-x86_64.md`), which holds trivially without `assumePlt`.
-/

@[expose] public section

open VerifiedAsm
namespace X86Asm

open Encode

/-- The relocation of a data word of `n` bytes, if it has one: `sym + a` absolute, `sym + a - .`
PC-relative, or `sym@m + a` of the kind `Ref.kind?` gives. A label difference has none. -/
def X86.wordFixup (n : Nat) (e : ConstExpr) : Option Fixup :=
  match X86.wordShape n e with
  | some (.abs l a) => some { offset := 0, kind := RelocKind.ofField n false false, symbol := l,
                              addend := a }
  | some (.pcRel l a) => some { offset := 0, kind := RelocKind.ofField n true false, symbol := l,
                                addend := a }
  | some (.modified _ _ l a) =>
    (X86.wordRef n e).bind fun r => r.kind?.map fun k =>
      { offset := 0, kind := k, symbol := l, addend := a }
  | _ => none

/-- Whether an item is an instruction. -/
def Item.isInstr : Item → Bool
  | .kraken (.instr _) => true
  | _ => false

/-- The relocations an item leaves (see the module documentation). -/
def itemFixups : Item → List Fixup
  | .kraken (.instr i) => match Encode.encode i with
    | .ok frag => frag.fixups
    | .error _ => []
  | .kraken (.word n e) => (X86.wordFixup n e).toList
  | _ => []

/-- `as` resolves the fixup itself: a PC-relative one, without modifier, to a direct label of the
fixup's own section, other than a global or weak symbol in an instruction. -/
def Encode.Fixup.resolvedByAs (f : Fixup) (inCode : Bool) (si : SymInfo) : Bool :=
  f.kind.pcrel && f.kind.modifier?.isNone && si.here && !si.pre && !si.weak &&
    !(inCode && si.global)

/-- A fixup the code model allows: `as` resolves it, or its kind is allowed for its symbol (with
`assumeCopy`, a copyable symbol's, and with `assumePlt`, a function's that may have a canonical
PLT entry, as for a symbol that is not remote). -/
def Encode.Fixup.allowed (cm : CodeModel) (assumeCopy : Bool) (inCode : Bool) (si : SymInfo)
    (f : Fixup) (assumePlt : Bool := false) : Bool :=
  f.resolvedByAs inCode si ||
    CodeModel.kindOk cm (si.pre && !(assumeCopy && si.copy) && !(assumePlt && si.cplt)) f.kind

/-- An instruction with a symbolic operand that the encoder does not encode: its relocations
are unknown (`itemFixups` has none for it), so the link checker rejects it. -/
def unencoded (it : Item) : List ErrorKind :=
  match it with
  | .kraken (.instr i) => match Encode.encode i with
    | .ok _ => []
    | .error _ => ((X86.instrRefList i).head?.map fun r => .unencodedReference r.sym).toList
  | _ => []

/-- The emitted relocations `cm` does not allow, and the instructions with symbolic operands
whose relocations are unknown, as errors at their items. -/
def Program.relocErrors (p : Program) (cm : CodeModel) (assumeCopy : Bool := false)
    (assumePlt : Bool := false) : List CheckError :=
  let defs := (Check.labelDefs p).1
  let idx := symIndex p.symbols
  p.sections.zipIdx.flatMap fun (s, si) =>
    s.items.zipIdx.flatMap fun (it, ii) =>
      (unencoded it).map (⟨.item si ii, ·⟩) ++
      (itemFixups it).filterMap fun f =>
        if f.allowed cm assumeCopy (Item.isInstr it)
            (SymInfo.ofEntry defs cm s.name f.symbol idx[f.symbol]?) assumePlt then
          none
        else some ⟨.item si ii, .relocKind f.symbol f.kind.elfName⟩

/-- The link checker: the code-model errors and, at other positions, the emitted relocations the
code model does not allow. -/
def Program.checkLink (p : Program) (cm : CodeModel) (iePic : Bool := false)
    (assumeCopy : Bool := false) (assumePlt : Bool := false) : List CheckError :=
  let e := p.checkCodeModel cm iePic assumeCopy assumePlt
  e ++ (p.relocErrors cm assumeCopy assumePlt).filter fun r => !e.any (·.pos == r.pos)

theorem List.zipIdx_flatMap_eq_nil {α β} {l : List α} {g : α × Nat → List β}
    (h : l.zipIdx.flatMap g = []) {x : α} (hx : x ∈ l) : ∃ i, g (x, i) = [] := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine ⟨i, ?_⟩
  have hm : (l[i], i) ∈ l.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
  exact List.flatMap_eq_nil_iff.mp h _ hm

theorem Program.relocErrors_of_checkLink {p : Program} {cm : CodeModel}
    {iePic assumeCopy assumePlt : Bool} (h : p.checkLink cm iePic assumeCopy assumePlt = []) :
    p.relocErrors cm assumeCopy assumePlt = [] := by
  simp only [Program.checkLink, List.append_eq_nil_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  rw [List.filter_eq_nil_iff] at h2
  exact List.eq_nil_iff_forall_not_mem.mpr fun x hx => by simpa using h2 x hx

/-- **No linker-created entry from a non-allocated section.** If the link checker finds
nothing, every reference of the program that needs a GOT slot or TLS entry under its code model
(`Ref.needsEntry`, given whether its symbol is global or weak, `globalName`: `@GOTPCREL`,
`@tlsld`, and `@gottpoff` and `@tlsgd` but in an executable to a symbol of local binding) is in
an allocated section (`SectionName.makesEntries`). -/
theorem Program.makesEntries_of_checkLink {p : Program} {cm : CodeModel}
    {iePic assumeCopy assumePlt : Bool} (h : p.checkLink cm iePic assumeCopy assumePlt = [])
    {s : Section} (hs : s ∈ p.sections) {it : Item} (hit : it ∈ s.items) {r : Ref}
    (hr : r ∈ itemRefs it) (hn : r.needsEntry cm (globalName p.symbols r.sym) = true) :
    s.name.makesEntries = true := by
  simp only [Program.checkLink, List.append_eq_nil_iff] at h
  replace h := h.1
  unfold Program.checkCodeModel at h
  obtain ⟨_, h⟩ := List.zipIdx_flatMap_eq_nil h hs
  obtain ⟨_, h⟩ := List.zipIdx_flatMap_eq_nil h hit
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  have := (h.1.1.1.1 r hr).1
  simp only [Check.refErrors, List.map_eq_nil_iff, Option.toList_eq_nil_iff] at this
  refine Check.makesEntries_of_refError? this ?_
  have hg : (SymInfo.ofEntry (Check.labelDefs p).1 cm s.name r.sym
      (symIndex p.symbols)[r.sym]?).global = globalName p.symbols r.sym := by
    rw [← SymInfo.of_eq_index]; rfl
  simpa [hg] using hn

/-- A fixup of a program that passes `relocErrors` is allowed. -/
theorem Program.allowed_of_relocErrors {p : Program} {cm : CodeModel} {assumeCopy assumePlt : Bool}
    (h : p.relocErrors cm assumeCopy assumePlt = []) {s : Section} (hs : s ∈ p.sections)
    {it : Item} (hit : it ∈ s.items) {f : Fixup} (hf : f ∈ itemFixups it) :
    f.allowed cm assumeCopy it.isInstr (p.symInfo cm s.name f.symbol) assumePlt = true := by
  unfold Program.relocErrors at h
  simp only at h
  obtain ⟨_, h⟩ := List.zipIdx_flatMap_eq_nil h hs
  obtain ⟨_, h⟩ := List.zipIdx_flatMap_eq_nil h hit
  have := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2 f hf
  simp only [ite_eq_left_iff, reduceCtorEq, imp_false, Bool.not_eq_true] at this
  simpa [Program.symInfo, SymInfo.of_eq_index] using this

/-- If the link checker finds nothing, every instruction of the program with a symbolic operand
is encoded, so `itemFixups` has all its relocations. -/
theorem Program.encode_ok_of_checkLink {p : Program} {cm : CodeModel}
    {iePic assumeCopy assumePlt : Bool} (h : p.checkLink cm iePic assumeCopy assumePlt = [])
    {s : Section} (hs : s ∈ p.sections) {i : Instr}
    (hit : Item.kraken (.instr i) ∈ s.items) (hr : X86.instrRefList i ≠ []) :
    ∃ frag, Encode.encode i = .ok frag := by
  have h := Program.relocErrors_of_checkLink h
  unfold Program.relocErrors at h
  simp only at h
  obtain ⟨_, h⟩ := List.zipIdx_flatMap_eq_nil h hs
  obtain ⟨_, h⟩ := List.zipIdx_flatMap_eq_nil h hit
  have h := (List.append_eq_nil_iff.mp h).1
  simp only [unencoded, List.map_eq_nil_iff] at h
  revert h
  cases Encode.encode i with
  | ok frag => intro _; exact ⟨frag, rfl⟩
  | error _ =>
    cases e : X86.instrRefList i with
    | nil => exact absurd e hr
    | cons r rs => simp

/-- **Range, for the emitted relocations.** If the link checker finds nothing, every fixup of the
program that `as` does not resolve (an encoder fixup of an instruction, or a data word's
relocation) resolves without overflow under the small model, for a link model that agrees with
the symbol table on which names are indirect and, when the fixup is a `direct` relocation
against a copyable name, binds that name to a definition in the final executable (`hunit`: a
static definition, or the copy `ld` makes for such a relocation in a non-PIC executable), and
against a function that may have a canonical PLT entry, binds it to a definition in the
executable (`hplt`: a static definition, or its canonical PLT entry; see the module
documentation). -/
theorem Program.relocs_ok {p : Program} {cm : CodeModel} {iePic assumeCopy assumePlt : Bool}
    (h : p.checkLink cm iePic assumeCopy assumePlt = []) {s : Section} (hs : s ∈ p.sections)
    {it : Item} (hit : it ∈ s.items) {f : Fixup} (hf : f ∈ itemFixups it)
    (hres : f.resolvedByAs it.isInstr (p.symInfo cm s.name f.symbol) = false)
    {M : Link.LinkModel} (hag : M.Agrees cm p.symbols)
    (hunit : assumeCopy = true → f.kind.direct = true →
      CodeModel.copyName cm p.symbols f.symbol = true → M.inUnit f.symbol = true)
    (hplt : assumePlt = true → f.kind.direct = true →
      CodeModel.canonicalPltName cm p.symbols f.symbol = true → M.inUnit f.symbol = true)
    {lo : Int} {a : Nat} (hsm : LinkModel.SmallModel M cm lo a)
    (pc : Int) (hP : f.kind.pcrel = true → InWindow lo a (pc + f.offset))
    (hA : f.addend.natAbs ≤ a) {S : Int} (hS : f.target M.symValue M.modValue = some S) :
    f.value M.symValue pc M.modValue =
      .ok (S + f.addend - (if f.kind.pcrel then pc + f.offset else 0)) := by
  have hal := Program.allowed_of_relocErrors (Program.relocErrors_of_checkLink h) hs hit hf
  simp only [Fixup.allowed, hres, Bool.false_or] at hal
  have hk : CodeModel.kindOk cm (M.remote f.symbol) f.kind = true := by
    cases hd : f.kind.direct
    · exact CodeModel.kindOk_of_not_direct cm _ hd
    have hinfo : (p.symInfo cm s.name f.symbol).pre = M.pre f.symbol ∧
        (p.symInfo cm s.name f.symbol).copy = CodeModel.copyName cm p.symbols f.symbol ∧
        (p.symInfo cm s.name f.symbol).cplt = CodeModel.canonicalPltName cm p.symbols f.symbol :=
      ⟨(hag f.symbol).symm, rfl, rfl⟩
    rw [hinfo.1, hinfo.2.1, hinfo.2.2] at hal
    cases hc : (assumeCopy && CodeModel.copyName cm p.symbols f.symbol)
    · cases hq : (assumePlt && CodeModel.canonicalPltName cm p.symbols f.symbol)
      · cases hp : M.pre f.symbol
        · simp only [Link.LinkCore.remote, hp, Bool.false_and]
          simpa [hp, hc, hq] using hal
        · simp [hp, hc, hq, CodeModel.kindOk_true, hd] at hal
      · simp only [Bool.and_eq_true] at hq
        have hm := hplt hq.1 hd hq.2
        simp only [Link.LinkCore.remote, hm, Bool.not_true, Bool.and_false]
        simpa [hq] using hal
    · simp only [Bool.and_eq_true] at hc
      have hm := hunit hc.1 hd hc.2
      simp only [Link.LinkCore.remote, hm, Bool.not_true, Bool.and_false]
      simpa [hc] using hal
  exact Fixup.value_ok hsm f hk pc hP hA hS

/-- The same, for an instruction of the program and a fixup of its encoded fragment. -/
theorem Program.instr_relocs_ok {p : Program} {cm : CodeModel} {iePic assumeCopy assumePlt : Bool}
    (h : p.checkLink cm iePic assumeCopy assumePlt = []) {s : Section} (hs : s ∈ p.sections)
    {i : Instr} (hit : Item.kraken (.instr i) ∈ s.items) {frag : Fragment}
    (he : Encode.encode i = .ok frag) {f : Fixup} (hf : f ∈ frag.fixups)
    (hres : f.resolvedByAs true (p.symInfo cm s.name f.symbol) = false)
    {M : Link.LinkModel} (hag : M.Agrees cm p.symbols)
    (hunit : assumeCopy = true → f.kind.direct = true →
      CodeModel.copyName cm p.symbols f.symbol = true → M.inUnit f.symbol = true)
    (hplt : assumePlt = true → f.kind.direct = true →
      CodeModel.canonicalPltName cm p.symbols f.symbol = true → M.inUnit f.symbol = true)
    {lo : Int} {a : Nat} (hsm : LinkModel.SmallModel M cm lo a)
    (pc : Int) (hP : f.kind.pcrel = true → InWindow lo a (pc + f.offset))
    (hA : f.addend.natAbs ≤ a) {S : Int} (hS : f.target M.symValue M.modValue = some S) :
    f.value M.symValue pc M.modValue =
      .ok (S + f.addend - (if f.kind.pcrel then pc + f.offset else 0)) :=
  Program.relocs_ok h hs hit (by simp [itemFixups, he, hf]) hres hag hunit hplt hsm pc hP hA hS

end X86Asm
