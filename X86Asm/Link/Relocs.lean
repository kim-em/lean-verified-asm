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
  a direct label of its own section that is not weak, and for an instruction not a global,
  unless the instruction is a `jmp`/`jcc` `as` relaxes, `Item.relaxesTo`), which leave no
  relocation;
* `Program.relocErrors`: every other fixup must have a kind the code model allows for its symbol
  (`CodeModel.kindOk`), or it is reported (`ErrorKind.relocKind`), and an addend in its kind's
  range (`RelocKind.addendRange`; any addend in a 64-bit field) for the layout bounds
  `Check.layout` under the code model and the fixup's gap (`itemGap`: how far past the field
  its instruction ends), or it is reported (`ErrorKind.addendRange`);
* `Program.checkLink`: `checkCodeModel` and `relocErrors` (the latter only at positions the former
  does not already report). `relocErrors` also rejects an instruction with a symbolic operand
  that the encoder cannot encode (`unencodedReference`), whose relocations would be unknown, so
  `itemFixups` is complete for a checked program (`Program.encode_ok_of_checkLink`);
* `Program.relocs_ok`: if `checkLink` finds nothing, then under the small model (with a link model
  that agrees with the symbol table on which names are indirect, and in which a copyable name
  the fixup refers to directly is bound to a definition in the final executable, `inUnit`)
  every fixup of every item of the program that `as` does not resolve resolves without overflow
  to `S + A - P` (or `S + A`; modulo `2 ^ 64` in a 64-bit field, `RelocKind.linked`), for the
  layout bounds `Check.layout`, at a site the model allows (`LinkModel.SiteOk`: under `nonPic`
  the field in the image, otherwise the fixup's target near its instruction's end, or the data
  word's field): the checker's addend rule discharges the range
  theorem's addend premise, so the theorem has none, and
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
`SmallModel.image` puts its binding in the image (it is `Reached`). The theorem was stated before for `kindOk` of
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

/-- How far past a fixup's field of item `it` its anchor is, the point its PC-relative value is
measured from where the psABI states its distance limit: the end of the instruction (as the
encoder lays it out), so that `S + A - P` is `S - E` plus the fixup's addend plus this gap; 0 for
a data word, anchored at its field. -/
def itemGap (it : Item) (f : Fixup) : Nat :=
  match it with
  | .kraken (.instr i) => match Encode.encode i with
    | .ok frag => frag.size - f.offset
    | .error _ => 0
  | _ => 0

namespace Elf

/-- The target of a branch the layout may relax (see `X86Asm.Elf.Object`), before the
same-section condition: a `jcc`'s label, or a `jmp`'s `label + k` without a modifier. -/
def relaxCandidate : Instr → Option (Kraken.Label × Int)
  | .regular _ _ (.jcc _ l) _ => some (l, 0)
  | .regular _ _ (.jmp (.rel (.sub t .after_current_instruction)) _) _ => X86.labelAddend t
  | _ => none

end Elf

/-- Whether `it` is a branch `as` may relax to `l` (`Elf.relaxCandidate`: a `jcc l`, or a
`jmp l+k`). `as` resolves such a branch to a label of its own section that is not weak itself,
a global one included, choosing its short or near form, and leaves no relocation (GNU `as`, and
the direct object writer, which matches it byte for byte). A `call`, or another instruction's
PC-relative field, to a global keeps its relocation. -/
def Item.relaxesTo (it : Item) (l : Kraken.Label) : Bool :=
  match it with
  | .kraken (.instr i) => (Elf.relaxCandidate i).any (·.1 == l)
  | _ => false

/-- `as` resolves the fixup of item `it` itself: a PC-relative one, without modifier, to a
direct label of the fixup's own section that is not weak, other than a global in an instruction
that `as` does not relax (`Item.relaxesTo`). -/
def Encode.Fixup.resolvedByAs (f : Fixup) (it : Item) (si : SymInfo) : Bool :=
  f.kind.pcrel && f.kind.modifier?.isNone && si.here && !si.pre && !si.weak &&
    !(it.isInstr && si.global && !it.relaxesTo f.symbol)

/-- A fixup the code model allows: `as` resolves it, or its kind is allowed for its symbol (with
`assumeCopy`, a copyable symbol's, and with `assumePlt`, a function's that may have a canonical
PLT entry, as for a symbol that is not remote). -/
def Encode.Fixup.allowed (cm : CodeModel) (assumeCopy : Bool) (it : Item) (si : SymInfo)
    (f : Fixup) (assumePlt : Bool := false) : Bool :=
  f.resolvedByAs it si ||
    CodeModel.kindOk cm (si.pre && !(assumeCopy && si.copy) && !(assumePlt && si.cplt)) f.kind

/-- An instruction with a symbolic operand that the encoder does not encode: its relocations
are unknown (`itemFixups` has none for it), so the link checker rejects it. -/
def unencoded (it : Item) : List ErrorKind :=
  match it with
  | .kraken (.instr i) => match Encode.encode i with
    | .ok _ => []
    | .error _ => ((X86.instrRefList i).head?.map fun r => .unencodedReference r.sym).toList
  | _ => []

namespace Check

/-- The layout bounds of the range theorem (`LinkModel.SmallModel`, `LinkModel.SiteOk`,
`X86Asm.Link.Range`) that the link checker takes, one for each premise, each from the ABI or
`ld` (see `docs/ASM-x86_64.md`, *Addend bounds*):

* `nonPic`: the loaded image lies in `[2 ^ 22, 2 ^ 31 - 2 ^ 24)`. The top is the psABI's small
  code model, every symbol below `2 ^ 31 - 2 ^ 24` (x86-64 psABI, *Code Models*); the floor is
  GNU `ld`'s default base, `0x400000 = 2 ^ 22` (observed with GNU `ld` 2.41 and 2.46,
  `-no-pie`). It is a premise about the allocated sections at the default layout: a
  non-allocated section (`ld` places it at address 0) or another linker script needs its own;
* `pie`, `pic`: every symbol is within `2 ^ 31 - 2 ^ 24 - 1` of the end of every instruction
  referring to it (the psABI's small PIC model), and of every PC-relative data word's field
  (this project's extension: the psABI speaks only of instructions);
* TLS, two link contracts (neither the psABI nor `ld` bounds the TLS segment), each about the
  output's `PT_TLS` segment, a whole-link property: other objects' TLS sections add to its size
  and alignment, so the checker cannot see either.
  * Static offsets (`tlsStatic`): `ld` computes `x@tpoff` as `x`'s module offset less the static
    TLS size it subtracts, `align_up(p_vaddr + p_memsz, p_align) - p_vaddr` (`elf_x86_64_tpoff`: `tls_size`, which
    `bfd_elf_final_link` computes as the TLS end rounded up to the alignment of the first TLS
    section, less its start, and `bfd_elf_tls_setup` makes that the largest TLS section
    alignment; x86-64 GNU/Linux has no further static TLS alignment). That is variant II: the
    block lies just below the thread pointer, the TCB, which is aligned to `p_align`. The
    contract: that size is at most `2 ^ 31 - 2 ^ 22`, so a static offset is in
    `[-(2 ^ 31 - 2 ^ 22), 0]`. It is `align_up(p_memsz, p_align)` when the segment starts
    aligned, as in `ld`'s default scripts. When another layout places the start misaligned it
    can be larger or smaller than that, though never below `p_memsz`: `p_memsz = 0x48`,
    `p_align = 0x40` at `p_vaddr = 0x800008` gives `0x78`, not `0x80`. Neither the size nor the
    alignment alone bounds it: `p_memsz = 0x7fc00000` with `p_align = 0x800000` gives `2 ^ 31`,
    and with `p_align = 0x400000` at `p_vaddr = 0x800008` gives `0x7ffffff8`.
  * Module offsets (`tlsBlock`): `x@dtpoff` is `x`'s offset in the segment, which the alignment
    does not change. The contract: `p_memsz` is at most `2 ^ 31 - 2 ^ 22`, so a module offset
    is in `[0, 2 ^ 31 - 2 ^ 22]`.

The addend ranges follow (`RelocKind.addendRange`): `[-2 ^ 22, 2 ^ 31 + 2 ^ 24]` for
`R_X86_64_32`, `[-2 ^ 31 - 2 ^ 22, 2 ^ 24]` for `R_X86_64_32S`, for the 32-bit PC-relative kinds
`[-(2 ^ 24 + 2 ^ 22) - 1, 2 ^ 24 + 2 ^ 22]` under `nonPic` and `[-2 ^ 24 - 1, 2 ^ 24]` (on the
fixup's addend plus its gap, `itemGap`: the addend as written) under `pie` and `pic`,
`[-2 ^ 22, 2 ^ 31 - 1]` for `R_X86_64_TPOFF32` and `[-2 ^ 31, 2 ^ 22 - 1]` for `_DTPOFF32`.
A bound on the addend alone does not do: `S + A` must fit, so `movq $puts+2147483647` does not
link (`ld`: "relocation truncated to fit"). -/
def layout : Layout := ⟨2 ^ 22, 2 ^ 24, 2 ^ 24, 2 ^ 22, 2 ^ 22⟩

end Check

/-- The addend rule of a fixup of item `it` under `cm`: `as` resolves it, or its addend is in
its kind's range for the checker's layout bounds and the fixup's gap (`RelocKind.addendRange`,
`Check.layout`, `itemGap`): every 32-bit field,
whatever its symbol (a label of the program, a copy, a canonical PLT entry, a GOT slot, a TLS
offset); no bound in a 64-bit field. The addend is the fixup's, relative to the symbol written:
the object writer may rebase a local label's relocation onto its section symbol, adding the
label's offset to the ELF addend, which leaves the linked value unchanged. -/
def Encode.Fixup.addendAllowed (cm : CodeModel) (it : Item) (si : SymInfo) (f : Fixup) : Bool :=
  f.resolvedByAs it si || f.kind.addendOk Check.layout cm (itemGap it f) f.addend

/-- The emitted relocations `cm` does not allow (`relocKind`), those whose addend is outside its
kind's range (`addendRange`, `Fixup.addendAllowed`), and the instructions with symbolic operands
whose relocations are unknown, as errors at their items. -/
def Program.relocErrors (p : Program) (cm : CodeModel) (assumeCopy : Bool := false)
    (assumePlt : Bool := false) : List CheckError :=
  let defs := (Check.labelDefs p).1
  let idx := symIndex p.symbols
  p.sections.zipIdx.flatMap fun (s, si) =>
    s.items.zipIdx.flatMap fun (it, ii) =>
      (unencoded it).map (⟨.item si ii, ·⟩) ++
      (itemFixups it).filterMap fun f =>
        let i := SymInfo.ofEntry defs cm s.name f.symbol idx[f.symbol]?
        if !f.allowed cm assumeCopy it i assumePlt then
          some ⟨.item si ii, .relocKind f.symbol f.kind.elfName⟩
        else if !f.addendAllowed cm it i then
          some ⟨.item si ii, .addendRange f.symbol⟩
        else none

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

/-- **No GOT, PLT or TLS reference from a non-allocated section.** If the link checker finds
nothing, every GOT, PLT or TLS reference of the program (`Ref.gotPltTls`, given what the
checker knows of its symbol, `Program.symInfo`: a modified symbol, or a direct branch to a global
one that `as` does not resolve) is in an allocated section (`SectionName.makesEntries`). -/
theorem Program.makesEntries_of_checkLink {p : Program} {cm : CodeModel}
    {iePic assumeCopy assumePlt : Bool} (h : p.checkLink cm iePic assumeCopy assumePlt = [])
    {s : Section} (hs : s ∈ p.sections) {it : Item} (hit : it ∈ s.items) {r : Ref}
    (hr : r ∈ itemRefs it) (hn : r.gotPltTls (p.symInfo cm s.name r.sym) = true) :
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
  have hg : SymInfo.ofEntry (Check.labelDefs p).1 cm s.name r.sym (symIndex p.symbols)[r.sym]? =
      p.symInfo cm s.name r.sym := by
    rw [← SymInfo.of_eq_index]; rfl
  simpa [Ref.gotPltTls, hg] using hn

/-- A fixup of a program that passes `relocErrors` is allowed, and its addend too. -/
theorem Program.allowed_of_relocErrors {p : Program} {cm : CodeModel} {assumeCopy assumePlt : Bool}
    (h : p.relocErrors cm assumeCopy assumePlt = []) {s : Section} (hs : s ∈ p.sections)
    {it : Item} (hit : it ∈ s.items) {f : Fixup} (hf : f ∈ itemFixups it) :
    f.allowed cm assumeCopy it (p.symInfo cm s.name f.symbol) assumePlt = true ∧
      f.addendAllowed cm it (p.symInfo cm s.name f.symbol) = true := by
  unfold Program.relocErrors at h
  simp only at h
  obtain ⟨_, h⟩ := List.zipIdx_flatMap_eq_nil h hs
  obtain ⟨_, h⟩ := List.zipIdx_flatMap_eq_nil h hit
  have := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2 f hf
  simp only [Program.symInfo, SymInfo.of_eq_index]
  split at this
  · simp at this
  · split at this
    · simp at this
    · rename_i h1 h2; simp_all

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
relocation) resolves without overflow under the small model of layout bounds `Check.layout`
(at a site it allows, `LinkModel.SiteOk`, for the fixup's gap `itemGap`), to its
exact value in a field of at most 32 bits (`RelocKind.linked`), with no premise on its addend (the
checker's addend rule), for a link model that agrees with
the symbol table on which names are indirect and, when the fixup is a `direct` relocation
against a copyable name, binds that name to a definition in the final executable (`hunit`: a
static definition, or the copy `ld` makes for such a relocation in a non-PIC executable), and
against a function that may have a canonical PLT entry, binds it to a definition in the
executable (`hplt`: a static definition, or its canonical PLT entry; see the module
documentation). -/
theorem Program.relocs_ok {p : Program} {cm : CodeModel} {iePic assumeCopy assumePlt : Bool}
    (h : p.checkLink cm iePic assumeCopy assumePlt = []) {s : Section} (hs : s ∈ p.sections)
    {it : Item} (hit : it ∈ s.items) {f : Fixup} (hf : f ∈ itemFixups it)
    (hres : f.resolvedByAs it (p.symInfo cm s.name f.symbol) = false)
    {M : Link.LinkModel} (hag : M.Agrees cm p.symbols)
    (hunit : assumeCopy = true → f.kind.direct = true →
      CodeModel.copyName cm p.symbols f.symbol = true → M.inUnit f.symbol = true)
    (hplt : assumePlt = true → f.kind.direct = true →
      CodeModel.canonicalPltName cm p.symbols f.symbol = true → M.inUnit f.symbol = true)
    (hsm : LinkModel.SmallModel M cm Check.layout) (pc : Int)
    {S : Int} (hS : f.target M.symValue M.modValue = some S)
    (hP : f.kind.pcrel = true → LinkModel.SiteOk cm Check.layout (pc + f.offset) (itemGap it f) S) :
    f.value M.symValue pc M.modValue =
      .ok (f.kind.linked (S + f.addend - (if f.kind.pcrel then pc + f.offset else 0))) := by
  obtain ⟨hal, hA⟩ :=
    Program.allowed_of_relocErrors (Program.relocErrors_of_checkLink h) hs hit hf
  simp only [Fixup.allowed, hres, Bool.false_or] at hal
  simp only [Fixup.addendAllowed, hres, Bool.false_or] at hA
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
  exact Fixup.value_ok hsm f hk pc _ hA hS hP

/-- The same, for an instruction of the program and a fixup of its encoded fragment. -/
theorem Program.instr_relocs_ok {p : Program} {cm : CodeModel} {iePic assumeCopy assumePlt : Bool}
    (h : p.checkLink cm iePic assumeCopy assumePlt = []) {s : Section} (hs : s ∈ p.sections)
    {i : Instr} (hit : Item.kraken (.instr i) ∈ s.items) {frag : Fragment}
    (he : Encode.encode i = .ok frag) {f : Fixup} (hf : f ∈ frag.fixups)
    (hres : f.resolvedByAs (.kraken (.instr i)) (p.symInfo cm s.name f.symbol) = false)
    {M : Link.LinkModel} (hag : M.Agrees cm p.symbols)
    (hunit : assumeCopy = true → f.kind.direct = true →
      CodeModel.copyName cm p.symbols f.symbol = true → M.inUnit f.symbol = true)
    (hplt : assumePlt = true → f.kind.direct = true →
      CodeModel.canonicalPltName cm p.symbols f.symbol = true → M.inUnit f.symbol = true)
    (hsm : LinkModel.SmallModel M cm Check.layout) (pc : Int)
    {S : Int} (hS : f.target M.symValue M.modValue = some S)
    (hP : f.kind.pcrel = true →
      LinkModel.SiteOk cm Check.layout (pc + f.offset) (frag.size - f.offset) S) :
    f.value M.symValue pc M.modValue =
      .ok (f.kind.linked (S + f.addend - (if f.kind.pcrel then pc + f.offset else 0))) :=
  Program.relocs_ok h hs hit (by simp [itemFixups, he, hf]) hres hag hunit hplt hsm pc hS
    (by simpa [itemGap, he] using hP)

end X86Asm
