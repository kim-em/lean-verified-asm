/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Program.CodeModel
public import AArch64Asm.Link.Range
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
* `CodeModel.kindOk cm iePic remote k`: the kinds the code model allows for a name that is remote
  (indirect, and not resolved into the executable by a copy relocation or a canonical PLT
  entry the user opted into and the program forces, `Program.forced`, the code-model checker's
  evidence) or not, with the initial-exec opt-in `iePic` (`Target.iePic`). `ABS32` only under
  `nonPic` and for a name that is not remote; the other `direct` kinds (`ADR_PREL_PG_HI21`, the
  `:lo12:` kinds, `PREL32`/`PREL64`, and the local-only branch kinds) only for a name that is
  not remote; the GOT kinds, `ABS64`, `CALL26` and `JUMP26` always; the local-exec kinds in an
  executable for a name that is not remote, the initial-exec kinds in an executable and under
  `pic` with `iePic`, the descriptor kinds under `pic` (`AArch64Asm.Link.Range`). The checker's
  TLS rules (`Check.tlsError?`), which agree with these, refuse a TLS reference before this
  stage;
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
or defined, word and operand shapes, label differences within one section). The statement for
the program as linked is therefore made on a checked program,
`CheckedProgram.fixups_allowed`.

**Range** (`Program.relocs_ok`; for a checked program, `AArch64Asm.CheckedProgram.relocs_ok`, the
statement on a checked program; like `fixups_allowed` it is about `itemFixups`, not `.eh_frame`'s
relocations): if `relocErrors` finds nothing, then under the small model (`LinkModel.SmallModel`,
`AArch64Asm.Link.Range`), with a link model that agrees with the symbol table on which names are
indirect, every fixup of every item that `as` does not resolve has a kind the code model allows for
its name and resolves to the linker's value (in 64-bit arithmetic), which its field takes and holds
(`Fixup.value_ok`), for the place and branch targets the caller supplies: arithmetic relative to the
model, only as good as those inputs, and not a guarantee about the linked image's values. Its
hypotheses, beyond the model's, are the per-fixup premises of `Fixup.value_ok` (the lookup succeeds;
for a kind that takes no addend, addend 0, which `Program.relocs_ok` derives from
`itemFixups_addendZero`; the kind's range `RelocKind.InRange` of the target with its addend; and the
scaled `:lo12:` alignment, which `AArch64Asm.CheckedProgram.relocs_ok` discharges for the program's
own labels and common symbols given their placement), and the decidable link facts at the fixup,
`LinkModel.Faithful`: the winning definition's mergeability (`Link.ImageFacts`) and the opt-ins'
contracts. There is no other addend premise: the checker's addend policy (which addends it accepts
for which names) is the checker's, not a premise of `Program.relocs_ok`.

* **copy relocations** (`Faithful.copy`): under `nonPic` with `--assume-copy-relocs`, a copyable
  name the program forces a copy of (`SymInfo.copyForced`, by any of its references: a read-only
  `ABS64` word too) is bound to a definition in the executable (`LinkCore.inUnit`): another
  object's, or the copy `ld` makes (`R_AARCH64_COPY`), for every relocation against it, whatever
  its kind. The user's contract (`docs/ASM-aarch64.md`), which the checker cannot discharge; it
  holds trivially without the opt-in;
* **canonical PLT entries** (`Faithful.cplt`): likewise with `--assume-canonical-plt`, for a
  function the program forces a canonical PLT entry for (`SymInfo.cpltForced`, a writable
  `.8byte` word to it too, which `ld` resolves to the entry): bound to a definition in the
  executable, or that entry.

**The image assumption (not formalised).** That the theorems describe the linked program rests
on a separate assumption, which no premise states, since the linked image is not in Lean: the
model's values (`M.bind`, `M.got`, `M.defAddr`, for the definition that wins the link) and the
place `pc` are the linked image's run-time addresses, and for each PC-relative fixup the
displacement `ld` writes statically is the one at run time (both ends move by the same load
bias). A necessary condition of the last, under `pie`/`pic`, is that a PC-relative target that
is not a GOT slot is not an absolute (`SHN_ABS`) symbol, nor defined in a non-allocated section.
For a fixup in `.tdata`, `pc` is the address of the mapped TLS template (its initialization
image), not of a thread's copy: `ld` computes the displacement from the template, and each thread
gets the same bytes at another address, so the theorem does not decode a thread-relative pointer.
The binding of an untyped import under `--assume-canonical-plt` is part of the assumption too:
`ld` gives an `ABS64` word to it the canonical PLT entry's address (in the executable) when the
providing library exports the name as a function, and leaves a dynamic `R_AARCH64_ABS64` (remote)
when it exports it untyped, and the provider's type is not known here. So are the checker's
whole-link requirements (`docs/ASM-aarch64.md`, "Code models on AArch64"), on which a model
of the link relies: forcing references survive the link wherever references accepted on their
evidence do (else `Faithful.copy`/`cplt`'s binding, and `Fixup.nonPicDynamic`'s static
resolution, fail); no two branches to one symbol across the link's inputs carry different addends
where either may need a veneer (else `T` is no one branch's target); and the link keeps each
input section's alignment (no lowering `SUBALIGN`; else `LinkModel.Placed` and `Fixup.Loaded`'s
alignment fail).
`LinkModel.Faithful` does not imply the assumption: a model can meet it and give a name the wrong
address. Tests against GNU `ld` as a black box give evidence for selected behaviours it relies on,
not a direct test of it: `tests/aarch64/veneer.sh` checks where a branch lands (a veneer, and
where it goes, or a PLT entry, but not where the entry goes), and the AArch64 link oracle
(`tests/aarch64/link-oracle.sh`) runs linked code-model samples, compares each result with C's and
inspects selected ELF fields. Neither builds a `LinkModel` or compares one with a linked image.

The addend of a kind that takes none (`RelocKind.addendZero`: the GOT kinds, and the TLS kinds
but the local-exec ones) is 0 (`Encode.encode_addendZero`, `itemFixups_addendZero`: the encoder
emits them only for a bare `:got:s`, `:got_lo12:s`, `:gottprel:s`, `:gottprel_lo12:s`,
`:tlsdesc:s`, `:tlsdesc_lo12:s` and `.tlsdesccall s`), so a GOT kind's target is the slot itself,
`G(GDAT(S))`, and `LD64_GOT_LO12_NC`'s alignment follows from `SmallModel.gotAlign`.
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
def fixupAllowed (cm : CodeModel) (iePic : Bool) (inCode : Bool) (si : SymInfo)
    (f : Fixup RelocKind) : Bool :=
  fixupResolvedByAs f inCode si ||
    CodeModel.kindOk cm iePic (si.pre && !si.copyForced && !si.cpltForced) f.kind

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
def Program.relocErrors (p : Program) (cm : CodeModel) (iePic assumeCopy assumePlt : Bool) :
    List (Pos × RelocIssue) :=
  let secs := Layout.labelSections p
  let idx := symIndex p.symbols
  let F := p.forced cm assumeCopy assumePlt
  p.sections.zipIdx.flatMap fun (s, si) =>
    s.items.zipIdx.flatMap fun (it, ii) =>
      (unencoded it).map (Pos.item si ii, ·) ++
      (itemFixups it).filterMap fun f =>
        if fixupAllowed cm iePic (Item.isInstr it)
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
theorem Program.allowed_of_relocErrors {p : Program} {cm : CodeModel} {iePic assumeCopy assumePlt : Bool}
    (h : p.relocErrors cm iePic assumeCopy assumePlt = []) {s : Section} (hs : s ∈ p.sections)
    {it : Item} (hit : it ∈ s.items) {f : Fixup RelocKind} (hf : f ∈ itemFixups it) :
    fixupAllowed cm iePic it.isInstr (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol) f =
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
    {iePic assumeCopy assumePlt : Bool} (h : p.relocErrors cm iePic assumeCopy assumePlt = [])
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
    {iePic assumeCopy assumePlt : Bool} (h : p.relocErrors cm iePic assumeCopy assumePlt = [])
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

/-! ## Range for the emitted relocations -/

namespace Encode

open VerifiedAsm.Encode (Fragment)

/-! ### The encoder's fixups that take no addend have addend 0 -/

/-- Every fixup of the fragment of a kind that takes no addend (`RelocKind.addendZero`) has
addend 0. -/
def AddendZero (f : Fragment RelocKind) : Prop :=
  ∀ x ∈ f.fixups, x.kind.addendZero = true → x.addend = 0

theorem ldstLo12_addendZero (n : Nat) : (RelocKind.ldstLo12 n).addendZero = false := by
  unfold RelocKind.ldstLo12; split <;> rfl

/-- A modifier's page and 64-bit load kinds (`RelocKind.modPage`, `modLd64`) take no addend. -/
theorem modPage_addendZero {m : SymModifier} {k : RelocKind} (h : RelocKind.modPage m = some k) :
    k.addendZero = true := by
  cases m <;> simp [RelocKind.modPage] at h <;> subst h <;> rfl

theorem modLd64_addendZero {m : SymModifier} {k : RelocKind} (h : RelocKind.modLd64 m = some k) :
    k.addendZero = true := by
  cases m <;> simp [RelocKind.modLd64] at h <;> subst h <;> rfl

/-- Close `AddendZero f` from `h : e = .ok f`, `e` an unfolded encoder `do` block whose
fragments are `word`s and `wordFix`es. -/
syntax "addend_tac " ident : tactic
macro_rules
  | `(tactic| addend_tac $h) => `(tactic| (
      simp only [bind, Except.bind, pure, Except.pure] at $h:ident
      repeat' split at $h:ident
      all_goals first
        | (cases $h:ident; done)
        | (injection $h:ident with hh; subst hh; intro x hx hg
           simp only [wordFix, word, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
             subst hx <;> first
               | rfl
               | (simp [ldstLo12_addendZero] at hg; done)
               | (simp [RelocKind.addendZero] at hg; done))
        | simp_all [AddendZero, wordFix, word, RelocKind.addendZero, ldstLo12_addendZero]))

/-- `addLo12`'s kinds: `TLSDESC_ADD_LO12` with addend 0, or a kind that takes an addend. -/
theorem addLo12_addendZero {o e : ConstExpr} {k : RelocKind} {l : Kraken.Label} {a : Int}
    (h : addLo12 o e = .ok (k, l, a)) : k.addendZero = true → a = 0 := by
  unfold addLo12 at h
  split at h
  · cases h; intro; rfl
  · split at h
    · cases h; intro hk; cases hk
    · simp only [bind, Except.bind] at h
      split at h
      · cases h
      · cases h; intro hk; cases hk

theorem single_addendZero {s a wb f} (h : single s a wb = .ok f) :
    AddendZero f := by
  unfold single at h; addend_tac h

theorem unscaled_addendZero {s a f} (h : unscaled s a = .ok f) :
    AddendZero f := by
  unfold unscaled at h; addend_tac h

theorem pair_addendZero {mn opc l scale rt rt2 r1 r2 a f} (h : pair mn opc l scale rt rt2 r1 r2 a = .ok f) :
    AddendZero f := by
  unfold pair at h; addend_tac h

theorem adrp_addendZero {rd t f} (h : adrp rd t = .ok f) :
    AddendZero f := by
  unfold adrp at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (injection h with hh; subst hh; intro x hx hg
       simp only [wordFix, word, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
         subst hx <;> first
           | rfl
           | (simp [RelocKind.addendZero] at hg; done))
    | simp_all [AddendZero, wordFix, word, RelocKind.addendZero]

theorem adr_addendZero {rd t f} (h : adr rd t = .ok f) :
    AddendZero f := by
  unfold adr at h; addend_tac h

theorem addSubImm_addendZero {mn w op s rd rn i lo f} (h : addSubImm mn w op s rd rn i lo = .ok f) :
    AddendZero f := by
  unfold addSubImm at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (injection h with hh; subst hh; intro x hx hg
       simp only [wordFix, word, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
         subst hx <;> first
           | rfl
           | (simp [RelocKind.addendZero] at hg; done)
           | exact addLo12_addendZero ‹_› hg)
    | simp_all [AddendZero, wordFix, word, RelocKind.addendZero]

theorem addSubExt_addendZero {mn w op s rd rn e f} (h : addSubExt mn w op s rd rn e = .ok f) :
    AddendZero f := by
  unfold addSubExt at h; addend_tac h

theorem addSubShift_addendZero {mn w op s rd rn r f} (h : addSubShift mn w op s rd rn r = .ok f) :
    AddendZero f := by
  unfold addSubShift at h; addend_tac h

theorem logicalImm_addendZero {mn w opc rd rn imm f} (h : logicalImm mn w opc rd rn imm = .ok f) :
    AddendZero f := by
  unfold logicalImm at h; addend_tac h

theorem logicalShift_addendZero {mn w opc n rd rn r f} (h : logicalShift mn w opc n rd rn r = .ok f) :
    AddendZero f := by
  unfold logicalShift at h; addend_tac h

theorem moveWide_addendZero {mn w opc rd imm sh f} (h : moveWide mn w opc rd imm sh = .ok f) :
    AddendZero f := by
  unfold moveWide at h; addend_tac h

theorem bitfield_addendZero {mn w opc rd rn immr imms f} (h : bitfield mn w opc rd rn immr imms = .ok f) :
    AddendZero f := by
  unfold bitfield at h; addend_tac h

theorem extract_addendZero {w rd rn rm lsb f} (h : extract w rd rn rm lsb = .ok f) :
    AddendZero f := by
  unfold extract at h; addend_tac h

theorem condCompare_addendZero {mn w op rn r imm nzcv c f} (h : condCompare mn w op rn r imm nzcv c = .ok f) :
    AddendZero f := by
  unfold condCompare at h; addend_tac h

theorem branchRel_addendZero {mn base k lo bits t f} (hk : k.addendZero = false)
    (h : branchRel mn base k lo bits t = .ok f) : AddendZero f := by
  unfold branchRel at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (injection h with hh; subst hh; intro x hx hg
       simp only [wordFix, word, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
         subst hx <;> simp_all)

theorem testBranch_addendZero {mn w op rt bit t f} (h : testBranch mn w op rt bit t = .ok f) :
    AddendZero f := by
  unfold testBranch at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · exact branchRel_addendZero rfl h

/-- The atomic forms' fragments are words, with no fixup (`AArch64Asm.Encode.Atomic`). -/
theorem storeExcl_addendZero {mn size o0 rs rt a f} (h : storeExcl mn size o0 rs rt a = .ok f) :
    AddendZero f := by
  unfold storeExcl at h; addend_tac h

theorem loadExclPair_addendZero {mn size o0 rt rt2 a f}
    (h : loadExclPair mn size o0 rt rt2 a = .ok f) : AddendZero f := by
  unfold loadExclPair at h; addend_tac h

theorem storeExclPair_addendZero {mn size o0 rs rt rt2 a f}
    (h : storeExclPair mn size o0 rs rt rt2 a = .ok f) : AddendZero f := by
  unfold storeExclPair at h; addend_tac h

theorem casp_addendZero {mn sz o rs rs2 rt rt2 a f}
    (h : casp mn sz o rs rs2 rt rt2 a = .ok f) : AddendZero f := by
  unfold casp at h; addend_tac h

set_option maxHeartbeats 20000000 in
/-- **The encoder's fixups that take no addend have addend 0**: it emits `ADR_GOT_PAGE`,
`LD64_GOT_LO12_NC` and the initial-exec and descriptor kinds only for a bare symbol (`:got:s`,
`:got_lo12:s`, `:gottprel:s`, `:gottprel_lo12:s`, `:tlsdesc:s`, `:tlsdesc_lo12:s`,
`.tlsdesccall s`: `adrp`, `single`, `addSubImm`, `BLR_tlsdesc`), as AAELF64 defines them. (The
`split` over every operation is slow, hence the heartbeats.) -/
theorem encode_addendZero {i : Instr} {frag : Fragment RelocKind} (h : encode i = .ok frag) :
    ∀ x ∈ frag.fixups, x.kind.addendZero = true → x.addend = 0 := by
  show AddendZero frag
  obtain ⟨w, op⟩ := i
  simp only [encode] at h
  unfold encodeOp at h
  split at h
  all_goals first
    | exact single_addendZero h
    | exact unscaled_addendZero h
    | exact pair_addendZero h
    | exact adrp_addendZero h
    | exact adr_addendZero h
    | exact addSubImm_addendZero h
    | exact addSubExt_addendZero h
    | exact addSubShift_addendZero h
    | exact logicalImm_addendZero h
    | exact logicalShift_addendZero h
    | exact moveWide_addendZero h
    | exact bitfield_addendZero h
    | exact extract_addendZero h
    | exact condCompare_addendZero h
    | exact branchRel_addendZero rfl h
    | exact testBranch_addendZero h
    | (injection h with hh; subst hh
       simp [AddendZero, word, wordFix, addSubCarry, dp1, dp2, dp3, condSelect, ordered, ldapr,
         loadExcl, cas, lse]; done)
    | exact storeExcl_addendZero h
    | exact loadExclPair_addendZero h
    | exact storeExclPair_addendZero h
    | exact casp_addendZero h
    | (simp [literal] at h; done)
    | addend_tac h

end Encode


/-- A data word's relocation takes an addend. -/
theorem AArch64.wordFixup_addendZero {n : Nat} {e : ConstExpr} {f : Fixup RelocKind}
    (h : AArch64.wordFixup n e = some f) : f.kind.addendZero = false := by
  unfold AArch64.wordFixup AArch64.wordRef at h
  split at h <;> simp only [Option.bind_some, Option.bind_none, reduceCtorEq,
    Option.map_eq_some_iff] at h <;> obtain ⟨k, hk, rfl⟩ := h <;> simp only [Ref.kind?] at hk <;>
    split at hk <;> (try simp at hk) <;> (try subst hk) <;> simp_all [RelocKind.addendZero]

/-- A data word's relocation is of a `plain` target. -/
theorem AArch64.wordFixup_targetClass {n : Nat} {e : ConstExpr} {f : Fixup RelocKind}
    (h : AArch64.wordFixup n e = some f) : f.kind.targetClass = .plain := by
  unfold AArch64.wordFixup AArch64.wordRef at h
  split at h <;> simp only [Option.bind_some, Option.bind_none, reduceCtorEq,
    Option.map_eq_some_iff] at h <;> obtain ⟨k, hk, rfl⟩ := h <;> simp only [Ref.kind?] at hk <;>
    split at hk <;> (try simp at hk) <;> (try subst hk) <;> simp_all [RelocKind.targetClass]

/-- A data word's relocation is not a scaled `:lo12:` kind. -/
theorem AArch64.wordFixup_ldstScaled {n : Nat} {e : ConstExpr} {f : Fixup RelocKind}
    (h : AArch64.wordFixup n e = some f) : f.kind.ldstScaled = false := by
  unfold AArch64.wordFixup AArch64.wordRef at h
  split at h <;> simp only [Option.bind_some, Option.bind_none, reduceCtorEq,
    Option.map_eq_some_iff] at h <;> obtain ⟨k, hk, rfl⟩ := h <;> simp only [Ref.kind?] at hk <;>
    split at hk <;> (try simp at hk) <;> (try subst hk) <;> simp_all [RelocKind.ldstScaled]

/-- The fixups of an item of a kind that takes no addend have addend 0: the encoder emits those
kinds only for a bare symbol (`Encode.encode_addendZero`), and a data word has none. -/
theorem itemFixups_addendZero {it : Item} {f : Fixup RelocKind} (hf : f ∈ itemFixups it)
    (hg : f.kind.addendZero = true) : f.addend = 0 := by
  unfold itemFixups at hf
  split at hf
  · split at hf
    · exact Encode.encode_addendZero ‹_› f hf hg
    · cases hf
  · rename_i n e
    cases hw : AArch64.wordFixup n e with
    | none => simp [hw] at hf
    | some g =>
      simp only [hw, Option.toList, List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf
      rw [AArch64.wordFixup_addendZero hw] at hg; cases hg
  · cases hf

/-- The link checker's view of whether a name is indirect agrees with the symbol table's
(`CodeModel.indirectName`, what `LinkCore.Agrees` ties `pre` to). -/
theorem Program.relocInfo_pre (p : Program) (cm : CodeModel) (assumeCopy assumePlt : Bool)
    (sec : String) (l : Kraken.Label) :
    (p.relocInfo cm assumeCopy assumePlt sec l).pre = CodeModel.indirectName cm p.symbols l := by
  simp only [Program.relocInfo, withForced, symInfo, symIndex_get, CodeModel.indirectName,
    CodeModel.preemptibleName, nullableName]
  cases p.symbols.find? (·.name == l) <;> rfl

/-- If `relocErrors` finds nothing, every fixup of the program that `as` does not resolve has a
kind the code model allows for its symbol in the link model (`CodeModel.kindOk` of
`LinkCore.remote`), for a model that agrees with the symbol table and meets the opt-ins'
contracts (`hunit`, `hplt`; see the module documentation). -/
theorem Program.kindOk_of_relocErrors {p : Program} {cm : CodeModel} {iePic assumeCopy assumePlt : Bool}
    (h : p.relocErrors cm iePic assumeCopy assumePlt = []) {s : Section} (hs : s ∈ p.sections)
    {it : Item} (hit : it ∈ s.items) {f : Fixup RelocKind} (hf : f ∈ itemFixups it)
    (hres : fixupResolvedByAs f it.isInstr
      (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol) = false)
    {M : Link.LinkModel} (hag : M.Agrees cm p.symbols)
    (hunit :
      (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol).copyForced = true →
      M.inUnit f.symbol = true)
    (hplt :
      (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol).cpltForced = true →
      M.inUnit f.symbol = true) :
    CodeModel.kindOk cm iePic (M.remote f.symbol) f.kind = true := by
  have hal := Program.allowed_of_relocErrors h hs hit hf
  simp only [fixupAllowed, hres, Bool.false_or] at hal
  have hpre := Program.relocInfo_pre p cm assumeCopy assumePlt s.name.name f.symbol
  rw [← hag f.symbol] at hpre
  cases hd : f.kind.remoteDep
  · rw [CodeModel.kindOk_indep cm iePic hd _ (p.relocInfo cm assumeCopy assumePlt s.name.name
      f.symbol).pre]
    rw [CodeModel.kindOk_indep cm iePic hd _ _] at hal
    exact hal
  rw [hpre] at hal
  cases hc : (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol).copyForced
  · cases hq : (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol).cpltForced
    · cases hp : M.pre f.symbol
      · simpa [Link.LinkCore.remote, hp, hc, hq] using hal
      · simp [hp, hc, hq, CodeModel.kindOk_true_of_dep cm iePic hd] at hal
    · simp only [Link.LinkCore.remote, hplt hq, Bool.not_true, Bool.and_false]
      simpa [hc, hq] using hal
  · simp only [Link.LinkCore.remote, hunit hc, Bool.not_true, Bool.and_false]
    simpa [hc] using hal

/-- Under `nonPic`, whether `ld` may leave an `ABS64` word to a name to the loader, given whether
the name is preemptible (`preempt`: `Symbol.preemptible`, not local, of default visibility, and
undefined or common) and its facts `si` (`Program.relocInfo`): it is preemptible, and nullable or
the program forces neither a copy relocation nor a canonical PLT entry for it
(`SymInfo.copyForced`, `cpltForced`). It is the one place `Fixup.mayRelocate`'s `nonPic`
criterion is stated, the checker's (`Interface.dynWord`). A forced name `ld` resolves statically, to the copy or
the entry in the executable (black box, 2.42, 2.45.1 and 2.46: a word to a copy-forced object or
to a function import gets no dynamic relocation; without the forcing reference, a `.data` word to
the object gets `R_AARCH64_ABS64`), which is the binding `LinkModel.Faithful`'s `copy` and `cplt`
ask of the model (forced implies `inUnit`). A preemptible nullable name stays dynamic: a shared
library may define it (below). It is never forced (`Symbol.copyable` and `Symbol.canonicalPlt`
exclude it), and the criterion says so on its own too, as the checker's does. A hidden undefined
weak name is not preemptible, and `ld` resolves it statically (black box, 2.42, 2.45.1 and 2.46:
the word holds 0, or the definition in the link, with no dynamic relocation), so nullable alone
does not count (`SymInfo.pre`, which includes it, is not the criterion). -/
def Fixup.nonPicDynamic (preempt : Bool) (si : SymInfo) : Bool :=
  preempt && (si.nullable || !(si.copyForced || si.cpltForced))

/-- Whether the loader might relocate an `ABS64` fixup, for the symbol table `syms` and the
name's facts `si` (`Program.relocInfo`, for the fixup's section), conservatively: under `pie` or
`pic` every one (`R_AARCH64_RELATIVE`, or `R_AARCH64_ABS64` to a preemptible name), and under
`nonPic` one that `Fixup.nonPicDynamic` allows, in any allocated section. Any other (a label of
the program, a definition that is not preemptible, a hidden undefined name, weak or not, a forced
name that is not nullable) `ld` resolves statically under `nonPic`. That is the criterion of the
checker's `ABS64` alignment check (`Interface.dynWord`), so the premise is one the checker can guarantee.
Over-approximating `ld`'s choice is sound: the premise it guards (`Fixup.Loaded`) only gets
stronger. An undefined weak name of default visibility is not resolved to 0 at link time under
`nonPic` when a shared library of the link defines it: GNU `ld` then leaves the word to the
loader (black box, 2.45.1: `.8byte w` in `.data`, `w` an undefined weak object that a shared
library linked with a plain `ld` defines, links to an `R_AARCH64_ABS64` against `w`, at an odd
offset too, with no diagnostic), so such a name needs the alignment whatever the section and
whatever is forced. -/
def Fixup.mayRelocate (cm : CodeModel) (syms : List Symbol) (si : SymInfo)
    (f : Fixup RelocKind) : Bool :=
  f.kind == .abs64 &&
    (cm != .nonPic || Fixup.nonPicDynamic (CodeModel.preemptibleName cm syms f.symbol) si)

/-- Where the range theorem's run-time reading applies to a fixup at `pc` in section `sec`, for
the symbol table `syms` and the name's facts `si` (the theorems take it as a premise that scopes them; their arithmetic does not
use it):

* the section is allocated: the link model's values are run-time addresses, and `ld` resolves a
  non-allocated section's relocations, which the loader never sees, against link-time ones,
  which differ by a PIE's or shared object's load bias;
* an `ABS64` word the loader might relocate (`Fixup.mayRelocate`) is at an 8-aligned place, as
  AAELF64 requires of a dynamic relocation's place. `ld` does not check it (black box, 2.45.1: it
  writes `R_AARCH64_ABS64` and `R_AARCH64_RELATIVE` at an odd offset without a diagnostic); the
  checker does (`Interface.dynWord`, `Interface.dynWordAlignIssue`, the same criterion). A word
  `ld` surely resolves statically needs no alignment.

Both are facts about the program and the place, which the checker checks, not about the rest of
the link: those are `LinkModel.Faithful`'s and the image assumption's. -/
def Fixup.Loaded (cm : CodeModel) (syms : List Symbol) (si : SymInfo) (sec : SectionName)
    (pc : Int) (f : Fixup RelocKind) : Prop :=
  sec.flags.alloc = true ∧ (Fixup.mayRelocate cm syms si f = true → (pc + f.offset) % 8 = 0)

instance (cm : CodeModel) (syms : List Symbol) (si : SymInfo) (sec : SectionName)
    (pc : Int) (f : Fixup RelocKind) : Decidable (Fixup.Loaded cm syms si sec pc f) := by
  unfold Fixup.Loaded; infer_instance

/-- **The link facts the model must honour at a fixup** `f` of a section named `sec`: the
decidable facts about the model, the program and the image facts `F` that the range theorems take
for that fixup. They are not the image assumption (the module documentation), which is not
formalised: a model can meet them and still give a name the wrong address. They are the facts a
model has to meet before it can be the image's at all:

* `copy`, `cplt`: the opt-ins' contracts. A name the program forces a copy relocation or a
  canonical PLT entry for (`SymInfo.copyForced`, `cpltForced`) is bound in the executable
  (`inUnit`), to the copy or the entry. `kindOk` is derived from them;
* `merge`: with a nonzero addend, the name's winning definition is not in a mergeable section
  (`ImageFacts.merged`). The model adds the addend to the name's address, but `ld` may merge the
  entry the addend reaches (`.Lx+8`, the next entry of `.rodata.cst8`) independently of the
  name's (gABI, `SHF_MERGE`). It is about the definition that wins the link, which may be another
  object's (a weak label of the program in `.rodata` that a strong definition in `.rodata.cst8`
  replaces).

Each is about this fixup only, so a fixup outside the one being proved (in a non-allocated
section, say) cannot make it unsatisfiable. -/
def _root_.AArch64Asm.Link.LinkModel.Faithful (M : Link.LinkModel) (cm : CodeModel)
    (assumeCopy assumePlt : Bool) (p : Program) (F : Link.ImageFacts) (sec : String)
    (f : Fixup RelocKind) : Prop :=
  ((p.relocInfo cm assumeCopy assumePlt sec f.symbol).copyForced = true →
      M.inUnit f.symbol = true) ∧
    ((p.relocInfo cm assumeCopy assumePlt sec f.symbol).cpltForced = true →
      M.inUnit f.symbol = true) ∧
    (f.addend ≠ 0 → F.merged f.symbol = false)

instance (M : Link.LinkModel) (cm : CodeModel) (assumeCopy assumePlt : Bool) (p : Program)
    (F : Link.ImageFacts) (sec : String) (f : Fixup RelocKind) :
    Decidable (M.Faithful cm assumeCopy assumePlt p F sec f) := by
  unfold Link.LinkModel.Faithful; infer_instance

theorem _root_.AArch64Asm.Link.LinkModel.Faithful.copy {M : Link.LinkModel} {cm : CodeModel}
    {assumeCopy assumePlt : Bool} {p : Program} {F : Link.ImageFacts} {sec : String}
    {f : Fixup RelocKind} (h : M.Faithful cm assumeCopy assumePlt p F sec f) :
    (p.relocInfo cm assumeCopy assumePlt sec f.symbol).copyForced = true →
      M.inUnit f.symbol = true := h.1

theorem _root_.AArch64Asm.Link.LinkModel.Faithful.cplt {M : Link.LinkModel} {cm : CodeModel}
    {assumeCopy assumePlt : Bool} {p : Program} {F : Link.ImageFacts} {sec : String}
    {f : Fixup RelocKind} (h : M.Faithful cm assumeCopy assumePlt p F sec f) :
    (p.relocInfo cm assumeCopy assumePlt sec f.symbol).cpltForced = true →
      M.inUnit f.symbol = true := h.2.1

/-- **Range, for the emitted relocations.** If `relocErrors` finds nothing, every fixup of the
program that `as` does not resolve (an encoder fixup of an instruction, or a data word's relocation)
has a kind the code model allows for its name (`CodeModel.kindOk`), and resolves to the linker's
value (in 64-bit arithmetic), which its field takes and holds (`RelocKind.Writes`), under the small
model, for a link model that agrees with the symbol table on which names are indirect, given the
per-fixup premises of `Fixup.value_ok`: the lookup succeeds (`hS`), the kind's range (`hR`), and the
scaled `:lo12:` alignment of the `plain` kinds (`hAl`). The addend of a kind that takes none is 0
(`itemFixups_addendZero`), and the GOT kinds' alignment is the model's.

**Arithmetic relative to the model.** The conclusion is about the model, at the caller's place
`pc` and branch targets `T`; it is not a guarantee about the linked image's values. That `M` and
`pc` are the image's is the image assumption (the module documentation), which is not formalised
and is tested empirically. `hfaith` (`LinkModel.Faithful`) gives the decidable link facts at this
fixup (from the opt-ins' contracts `kindOk` is derived), and `_hload` (`Fixup.Loaded`: an
allocated section, and an 8-aligned place for an `ABS64` the loader might relocate) scopes the
run-time reading; the arithmetic uses neither, but the contracts give `kindOk`. -/
theorem Program.relocs_ok {p : Program} {cm : CodeModel} {iePic assumeCopy assumePlt : Bool}
    (h : p.relocErrors cm iePic assumeCopy assumePlt = []) {s : Section} (hs : s ∈ p.sections)
    {it : Item} (hit : it ∈ s.items) {f : Fixup RelocKind} (hf : f ∈ itemFixups it)
    (hres : fixupResolvedByAs f it.isInstr
      (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol) = false)
    {M : Link.LinkModel} (hag : M.Agrees cm p.symbols)
    {F : Link.ImageFacts} (hfaith : M.Faithful cm assumeCopy assumePlt p F s.name.name f)
    (hsm : LinkModel.SmallModel M) (T : Kraken.Label → Int → Int → Option Int)
    (pc : Int) {S : Int}
    (hS : M.relocSym (nullableName p.symbols) T f.addend (pc + f.offset) f.kind f.symbol = some S)
    (_hload : Fixup.Loaded cm p.symbols
      (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol) s.name pc f)
    (hR : f.kind.InRange (S + f.addend) (pc + f.offset))
    (hAl : f.kind.targetClass = .plain → (S + f.addend) % f.kind.lo12Scale = 0) :
    CodeModel.kindOk cm iePic (M.remote f.symbol) f.kind = true ∧
      f.valueWith (M.relocSym (nullableName p.symbols) T f.addend (pc + f.offset))
          pc =
        .ok (f.kind.value (S + f.addend) (pc + f.offset)) ∧
      ∀ w : List UInt8, w.length = f.kind.bytes →
        ∃ w', f.kind.apply (f.kind.value (S + f.addend) (pc + f.offset)) w = .ok w' ∧
          w'.length = w.length ∧ f.kind.Writes (f.kind.value (S + f.addend) (pc + f.offset)) w' :=
  ⟨Program.kindOk_of_relocErrors h hs hit hf hres hag hfaith.copy hfaith.cplt,
    Fixup.value_ok hsm _ T f pc hS (itemFixups_addendZero hf) hR hAl⟩

/-- The same, for an instruction of the program and a fixup of its encoded fragment. -/
theorem Program.instr_relocs_ok {p : Program} {cm : CodeModel} {iePic assumeCopy assumePlt : Bool}
    (h : p.relocErrors cm iePic assumeCopy assumePlt = []) {s : Section} (hs : s ∈ p.sections)
    {i : Instr} (hit : Item.kraken (.instr i) ∈ s.items) {frag : VerifiedAsm.Encode.Fragment RelocKind}
    (he : Encode.encode i = .ok frag) {f : Fixup RelocKind} (hf : f ∈ frag.fixups)
    (hres : fixupResolvedByAs f true
      (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol) = false)
    {M : Link.LinkModel} (hag : M.Agrees cm p.symbols)
    {F : Link.ImageFacts} (hfaith : M.Faithful cm assumeCopy assumePlt p F s.name.name f)
    (hsm : LinkModel.SmallModel M) (T : Kraken.Label → Int → Int → Option Int)
    (pc : Int) {S : Int}
    (hS : M.relocSym (nullableName p.symbols) T f.addend (pc + f.offset) f.kind f.symbol = some S)
    (hload : Fixup.Loaded cm p.symbols
      (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol) s.name pc f)
    (hR : f.kind.InRange (S + f.addend) (pc + f.offset))
    (hAl : f.kind.targetClass = .plain → (S + f.addend) % f.kind.lo12Scale = 0) :
    CodeModel.kindOk cm iePic (M.remote f.symbol) f.kind = true ∧
      f.valueWith (M.relocSym (nullableName p.symbols) T f.addend (pc + f.offset))
          pc =
        .ok (f.kind.value (S + f.addend) (pc + f.offset)) ∧
      ∀ w : List UInt8, w.length = f.kind.bytes →
        ∃ w', f.kind.apply (f.kind.value (S + f.addend) (pc + f.offset)) w = .ok w' ∧
          w'.length = w.length ∧ f.kind.Writes (f.kind.value (S + f.addend) (pc + f.offset)) w' :=
  Program.relocs_ok h hs hit (by simp [itemFixups, he, hf]) hres hag hfaith hsm T pc hS hload hR
    hAl

end AArch64Asm
