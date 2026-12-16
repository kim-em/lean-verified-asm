/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Program.CodeModel
public import AArch64Asm.Encode.Encode
public import AArch64Asm.Layout

/-!
# Relocations: the kinds the code model allows

The code-model checker (`AArch64Asm.Interface.checkCodeModel`) works on references as the
program spells them (`Ref`). Representability is a property of the relocations actually
emitted, so this file connects the two, as `X86Asm.Link.Relocs` does on x86-64:

* `itemFixups`: the relocations an item leaves for the linker: an instruction's fixups as the
  encoder emits them (`Encode.encode`), and a data word's (`AArch64.wordFixup`: `ABS32`,
  `ABS64`, `PREL32`, `PREL64`, by `wordShape`);
* `fixupResolvedByAs`: the fixups `as` resolves itself (a branch, `adr` or word relative to
  itself to a label of its own section name, not indirect, not weak and, in an instruction, not a
  global symbol), which leave no relocation;
* `CodeModel.kindOk cm remote k`: the kinds the code model allows for a name that is remote
  (indirect, and not resolved into the executable by a copy relocation or a canonical PLT
  entry the user opted into and the program forces, `Program.forced`, the code-model checker's
  evidence) or not. `ABS32` only under `nonPic` and for a name that is not remote; the other
  `direct` kinds (`ADR_PREL_PG_HI21`, the `:lo12:` kinds, `PREL32`/`PREL64`, and the local-only
  branch kinds) only for a name that is not remote; the GOT kinds, `ABS64`, `CALL26` and
  `JUMP26` always;
* `Program.relocErrors`: every other fixup must be `kindOk` for its symbol (`RelocIssue.kind`),
  and an instruction that the encoder cannot encode, or a data word outside the modelled shapes
  (`AArch64.wordUnmodelled`: `.2byte g`, `.4byte .`), is reported (`RelocIssue.unencoded`),
  whatever it names, since its relocations are unknown (`Program.encode_ok_of_relocErrors`,
  `Program.word_modelled_of_relocErrors`);
* `Program.allowed_of_relocErrors`: then every fixup of the program is allowed, its kind
  `kindOk` for its symbol, given the forcing evidence. It says nothing of the rules on
  references as written (no `b`/`bl` to a nullable name, the words of `functionWord`, the
  addends): those are the code-model checker's.

The link checker that combines it with the code-model checker is `Interface.checkLink`, stage 7
of `Interface.check`. These are statements about `itemFixups`, the relocations of the
instructions and data words. They are not about the relocations GNU `as` generates for
metadata (`.eh_frame`'s `R_AARCH64_PREL32` to the code, from the CFI directives), which
`itemFixups` does not model: a known gap. And they model all of an item's relocations only for
a program that passes the earlier stages (every name declared
or defined, word and operand shapes, label differences within one section). The guarantee for
the program as linked is therefore stated on a checked program,
`CheckedProgram.fixups_allowed`. The range theorem that uses it is milestone 16's step 16.6.
-/

@[expose] public section
open VerifiedAsm

namespace AArch64Asm

open Kraken.AArch64
open Encode (RelocKind)
open VerifiedAsm.Encode (Fixup)

/-- The relocation of a data word of `n` bytes, if it has one: `sym + a` absolute, `sym + a - .`
relative to the word (`Ref.kind?` of `AArch64.wordRef`). A label difference has none. -/
def AArch64.wordFixup (n : Nat) (e : ConstExpr) : Option (Fixup RelocKind) :=
  (AArch64.wordRef n e).bind fun r => r.kind?.map fun k =>
    { offset := 0, kind := k, symbol := r.sym, addend := r.addend }

/-- A data word outside the modelled shapes (`AArch64.wordShape`: a constant, a difference of
labels, `l + a` and `l + a - .`), whose relocations `itemFixups` does not know: GNU `as` emits
some anyway (`.2byte g`: `R_AARCH64_ABS16`; `.4byte .`: `R_AARCH64_ABS32` against the section
symbol). Exactly the words the structural checker refuses (`Arch.wordShape`). -/
def AArch64.wordUnmodelled (n : Nat) (e : ConstExpr) : Bool :=
  (AArch64.wordShape n e).isNone

/-- Whether an item is an instruction. -/
def Item.isInstr : Item → Bool
  | .kraken (.instr _) => true
  | _ => false

/-- The relocations an item leaves (see the module documentation). -/
def itemFixups : Item → List (Fixup RelocKind)
  | .kraken (.instr i) => match Encode.encode i with
    | .ok frag => frag.fixups
    | .error _ => []
  | .kraken (.word n e) => (AArch64.wordFixup n e).toList
  | _ => []

/-- The kinds that need the symbol's address fixed at link time and near the code: the
`adrp` page, the `:lo12:` kinds (whose page the `adrp` fixes), `ABS32`, `PREL32`/`PREL64` and
the branches that reach only within a section (`CONDBR19`, `TSTBR14`, `ADR_PREL_LO21`). -/
def Encode.RelocKind.direct : RelocKind → Bool
  | .adrPrelPgHi21 | .addAbsLo12Nc | .ldst8AbsLo12Nc | .ldst16AbsLo12Nc | .ldst32AbsLo12Nc
  | .ldst64AbsLo12Nc | .abs32 | .prel32 | .prel64 | .condbr19 | .tstbr14 | .adrPrelLo21 => true
  | _ => false

/-- The kinds the code model allows under `cm` for a name that is remote (`remote`) or not (see
the module documentation). -/
def CodeModel.kindOk (cm : CodeModel) (remote : Bool) : RelocKind → Bool
  | .abs32 => cm == .nonPic && !remote
  | k => !k.direct || !remote

/-- For a remote name, exactly the kinds that are not `direct` are allowed. -/
theorem CodeModel.kindOk_true (cm : CodeModel) (k : RelocKind) :
    CodeModel.kindOk cm true k = !k.direct := by
  cases k <;> simp [CodeModel.kindOk, Encode.RelocKind.direct]

/-- A kind that is not `direct` is allowed for every name. -/
theorem CodeModel.kindOk_of_not_direct (cm : CodeModel) (remote : Bool) {k : RelocKind}
    (h : k.direct = false) : CodeModel.kindOk cm remote k = true := by
  cases k <;> simp_all [CodeModel.kindOk, Encode.RelocKind.direct]

/-- The fields `as` can resolve within a section (`RefField.foldable`): not `adrp`. -/
def Encode.RelocKind.foldable : RelocKind → Bool
  | .call26 | .jump26 | .condbr19 | .tstbr14 | .adrPrelLo21 | .prel32 | .prel64 => true
  | _ => false

/-- `as` resolves the fixup itself (as `Ref.resolvedByAs`). -/
def fixupResolvedByAs (f : Fixup RelocKind) (inCode : Bool) (si : SymInfo) : Bool :=
  f.kind.foldable && si.here && !si.pre && !si.weak && !(inCode && si.global)

/-- A fixup the code model allows: `as` resolves it, or its kind is allowed for its symbol, which
is remote when it is indirect and relies on no copy relocation or canonical PLT entry
(`SymInfo.copyForced`, `cpltForced`: the evidence `withForced` sets). -/
def fixupAllowed (cm : CodeModel) (inCode : Bool) (si : SymInfo) (f : Fixup RelocKind) : Bool :=
  fixupResolvedByAs f inCode si ||
    CodeModel.kindOk cm (si.pre && !si.copyForced && !si.cpltForced) f.kind

/-- The references of an item (`AArch64.instrRefList`, `AArch64.wordRef`). -/
def itemRefs : Item → List Ref
  | .kraken (.instr i) => AArch64.instrRefList i
  | .kraken (.word n e) => (AArch64.wordRef n e).toList
  | _ => []

/-- The names the program forces a copy relocation of (`Check.forcesCopy`) and a canonical PLT
entry for (`Check.forcesCanonicalPlt`), when that is evidence: under `nonPic`, with
`assumeCopy` for the first and `assumePlt` for the second (empty otherwise). The code-model
checker and `Program.relocErrors` share it. -/
def Program.forced (p : Program) (cm : CodeModel) (assumeCopy assumePlt : Bool) :
    Std.HashSet Kraken.Label × Std.HashSet Kraken.Label :=
  let empty : Std.HashSet Kraken.Label := {}
  if cm != .nonPic || !(assumeCopy || assumePlt) then (empty, empty)
  else p.sections.foldl (init := (empty, empty)) fun acc s => s.items.foldl (init := acc)
    fun acc it => (itemRefs it).foldl (init := acc) fun (f, c) r =>
      (if assumeCopy && Check.forcesCopy s.name r then f.insert r.sym else f,
       if assumePlt && Check.forcesCanonicalPlt s.name r then c.insert r.sym else c)

/-- `si`, the facts of `l`, with the evidence fields set from the forced names `F`
(`Program.forced`): a copyable name the program forces a copy of, and a function it forces a
canonical PLT entry for. -/
def withForced (F : Std.HashSet Kraken.Label × Std.HashSet Kraken.Label) (l : Kraken.Label)
    (si : SymInfo) : SymInfo :=
  { si with copyForced := si.copy && F.1.contains l, cpltForced := si.cplt && F.2.contains l }

/-- What the code-model rules know of `l` under `cm`, for a reference from a section named
`sec`: `secs` gives each label's section name, `syms` each name's first symbol-table entry. -/
def symInfo (cm : CodeModel) (secs : Std.HashMap Kraken.Label String)
    (syms : Std.HashMap Kraken.Label Symbol) (sec : String) (l : Kraken.Label) : SymInfo :=
  let o := syms[l]?
  { pre := o.any (·.preemptible cm) || o.any Symbol.nullable,
    nullable := o.any Symbol.nullable,
    here := secs[l]? == some sec, global := o.any (·.binding != .local),
    weak := o.any (·.binding == .weak), copy := o.any (·.copyable cm),
    cplt := o.any (·.canonicalPlt cm) }

/-- Why `relocErrors` reports an item. -/
inductive RelocIssue where
  /-- A relocation of kind `kind` (its ELF name) against `sym`, which the code model does not
  allow. -/
  | kind (sym : Kraken.Label) (kind : String)
  /-- An instruction that the encoder cannot encode, or a data word outside the modelled shapes
  (`AArch64.wordUnmodelled`); `sym` is the first name it refers to (`""` if none). -/
  | unencoded (sym : Kraken.Label)
  deriving DecidableEq, Repr, Inhabited

/-- An instruction that the encoder does not encode, or a data word outside the modelled shapes
(`AArch64.wordUnmodelled`): its relocations are unknown (`itemFixups` has none for it), so the
item is reported whatever it names, with the first name it refers to (`AArch64.instrRefs`,
`AArch64.constRefs`; `""` if none). -/
def unencoded (it : Item) : List RelocIssue :=
  match it with
  | .kraken (.instr i) => match Encode.encode i with
    | .ok _ => []
    | .error _ => [.unencoded ((AArch64.instrRefs i).headD "")]
  | .kraken (.word n e) =>
    if AArch64.wordUnmodelled n e then [.unencoded ((AArch64.constRefs e).headD "")] else []
  | _ => []

/-- The facts `Program.relocErrors` uses for a reference to `l` from a section named `sec`:
`symInfo`, with the forcing evidence of `Program.forced`. -/
def Program.relocInfo (p : Program) (cm : CodeModel) (assumeCopy assumePlt : Bool) (sec : String)
    (l : Kraken.Label) : SymInfo :=
  withForced (p.forced cm assumeCopy assumePlt) l
    (symInfo cm (Layout.labelSections p) (symIndex p.symbols) sec l)

/-- The emitted relocations `cm` does not allow, and the instructions with symbolic operands
whose relocations are unknown, at their items. A name relies on a copy relocation or a
canonical PLT entry only on the evidence the code-model checker uses (`Program.forced`). -/
def Program.relocErrors (p : Program) (cm : CodeModel) (assumeCopy assumePlt : Bool) :
    List (Pos × RelocIssue) :=
  let secs := Layout.labelSections p
  let idx := symIndex p.symbols
  let F := p.forced cm assumeCopy assumePlt
  p.sections.zipIdx.flatMap fun (s, si) =>
    s.items.zipIdx.flatMap fun (it, ii) =>
      (unencoded it).map (Pos.item si ii, ·) ++
      (itemFixups it).filterMap fun f =>
        if fixupAllowed cm (Item.isInstr it)
            (withForced F f.symbol (symInfo cm secs idx s.name.name f.symbol)) f then none
        else some (Pos.item si ii, .kind f.symbol (RelocKind.elfName f.kind))

theorem List.zipIdx_flatMap_eq_nil {α β} {l : List α} {g : α × Nat → List β}
    (h : l.zipIdx.flatMap g = []) {x : α} (hx : x ∈ l) : ∃ i, g (x, i) = [] := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine ⟨i, ?_⟩
  have hm : (l[i], i) ∈ l.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
  exact List.flatMap_eq_nil_iff.mp h _ hm

/-- A fixup of a program that passes `relocErrors` is allowed. -/
theorem Program.allowed_of_relocErrors {p : Program} {cm : CodeModel} {assumeCopy assumePlt : Bool}
    (h : p.relocErrors cm assumeCopy assumePlt = []) {s : Section} (hs : s ∈ p.sections)
    {it : Item} (hit : it ∈ s.items) {f : Fixup RelocKind} (hf : f ∈ itemFixups it) :
    fixupAllowed cm it.isInstr (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol) f =
      true := by
  unfold Program.relocErrors at h
  simp only at h
  obtain ⟨_, h⟩ := List.zipIdx_flatMap_eq_nil h hs
  obtain ⟨_, h⟩ := List.zipIdx_flatMap_eq_nil h hit
  have := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2 f hf
  simp only [ite_eq_left_iff, reduceCtorEq, imp_false, Bool.not_eq_true] at this
  simpa [Program.relocInfo] using this

/-- If `relocErrors` finds nothing, every instruction of the program is encoded, so `itemFixups`
has all its modelled relocations. -/
theorem Program.encode_ok_of_relocErrors {p : Program} {cm : CodeModel}
    {assumeCopy assumePlt : Bool} (h : p.relocErrors cm assumeCopy assumePlt = [])
    {s : Section} (hs : s ∈ p.sections) {i : Instr}
    (hit : Item.kraken (.instr i) ∈ s.items) :
    ∃ frag, Encode.encode i = .ok frag := by
  unfold Program.relocErrors at h
  simp only at h
  obtain ⟨_, h⟩ := List.zipIdx_flatMap_eq_nil h hs
  obtain ⟨_, h⟩ := List.zipIdx_flatMap_eq_nil h hit
  have h := (List.append_eq_nil_iff.mp h).1
  simp only [unencoded, List.map_eq_nil_iff] at h
  revert h
  cases Encode.encode i with
  | ok frag => intro _; exact ⟨frag, rfl⟩
  | error _ => simp

/-- If `relocErrors` finds nothing, every data word of the program has a modelled shape
(`AArch64.wordShape`), so `itemFixups` has all its modelled relocations: none for a constant or
a difference of labels. That `as` folds a difference without a relocation needs both labels in
the same section (and not weak or in a mergeable one), which this theorem does not show: for
`.2byte a - b` across sections `as` emits `R_AARCH64_PREL16` (black box). The structural checker
refuses a difference across sections (`diffSections`) and the code-model checker one of a weak
or mergeable label (`foldIssue`), so a checked program (`CheckedProgram.word_modelled`) has the
prerequisite; this theorem alone does not give it. -/
theorem Program.word_modelled_of_relocErrors {p : Program} {cm : CodeModel}
    {assumeCopy assumePlt : Bool} (h : p.relocErrors cm assumeCopy assumePlt = [])
    {s : Section} (hs : s ∈ p.sections) {n : Nat} {e : ConstExpr}
    (hit : Item.kraken (.word n e) ∈ s.items) : AArch64.wordUnmodelled n e = false := by
  unfold Program.relocErrors at h
  simp only at h
  obtain ⟨_, h⟩ := List.zipIdx_flatMap_eq_nil h hs
  obtain ⟨_, h⟩ := List.zipIdx_flatMap_eq_nil h hit
  have h := (List.append_eq_nil_iff.mp h).1
  simp only [unencoded, List.map_eq_nil_iff] at h
  revert h
  cases AArch64.wordUnmodelled n e with
  | false => intro _; rfl
  | true => simp

end AArch64Asm
