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
`CheckedProgram.fixups_allowed`.

**Range** (`Program.relocs_ok`; for a checked program, `AArch64Asm.CheckedProgram.relocs_ok`, which
is the guarantee for the program as linked; like `fixups_allowed` it is about `itemFixups`, not
`.eh_frame`'s relocations): if `relocErrors` finds nothing, then under the small model
(`LinkModel.SmallModel`, `AArch64Asm.Link.Range`), with a link model that agrees with the symbol
table on which names are indirect, every fixup of every item that `as` does not resolve has a kind
the code model allows for its name and resolves to the linker's value (in 64-bit arithmetic), which
its field takes and holds (`Fixup.value_ok`), for the place and branch targets the caller supplies:
a model-relative guarantee, only as good as those inputs. Its hypotheses, beyond the model's, are
the per-fixup premises of `Fixup.value_ok` (the lookup succeeds, the addend bound, the kind's range
`RelocKind.InRange`, and the scaled `:lo12:` alignment, which `AArch64Asm.CheckedProgram.relocs_ok`
discharges for the program's own labels and common symbols given their placement), and the
whole-link contracts of the opt-ins:

* **copy relocations** (`hunit`): under `nonPic` with `--assume-copy-relocs`, a copyable name
  the program forces a copy of (`SymInfo.copyForced`, by any of its references: a read-only
  `ABS64` word too) is bound to a definition in the executable (`LinkCore.inUnit`): another
  object's, or the copy `ld` makes (`R_AARCH64_COPY`), for every relocation against it, whatever
  its kind. The user's contract (`docs/ASM-aarch64.md`), which the checker cannot discharge; it
  holds trivially without the opt-in;
* **canonical PLT entries** (`hplt`): likewise with `--assume-canonical-plt`, for a function the
  program forces a canonical PLT entry for (`SymInfo.cpltForced`, a writable `.8byte` word to it
  too, which `ld` resolves to the entry): bound to a definition in the executable, or that
  entry.

The GOT kinds' addend is 0 (`Encode.encode_got_addend`, `itemFixups_got_addend`: the encoder
emits them only for a bare `:got:s` and `:got_lo12:s`), so their target is the slot itself,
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

/-! ## Range for the emitted relocations -/

namespace Encode

open VerifiedAsm.Encode (Fragment)

/-! ### The encoder's GOT fixups have addend 0 -/

/-- Every fixup of the fragment against a GOT slot has addend 0. -/
def GotAddendZero (f : Fragment RelocKind) : Prop :=
  ∀ x ∈ f.fixups, x.kind.viaGot = true → x.addend = 0

theorem ldstLo12_viaGot (n : Nat) : (RelocKind.ldstLo12 n).viaGot = false := by
  unfold RelocKind.ldstLo12; split <;> rfl

/-- Close `GotAddendZero f` from `h : e = .ok f`, `e` an unfolded encoder `do` block whose
fragments are `word`s and `wordFix`es. -/
syntax "got_tac " ident : tactic
macro_rules
  | `(tactic| got_tac $h) => `(tactic| (
      simp only [bind, Except.bind, pure, Except.pure] at $h:ident
      repeat' split at $h:ident
      all_goals first
        | (cases $h:ident; done)
        | (injection $h:ident with hh; subst hh; intro x hx hg
           simp only [wordFix, word, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
             subst hx <;> first
               | rfl
               | (simp [ldstLo12_viaGot] at hg; done)
               | (simp [RelocKind.viaGot] at hg; done))
        | simp_all [GotAddendZero, wordFix, word, RelocKind.viaGot, ldstLo12_viaGot]))

theorem single_gotAddendZero {s a wb f} (h : single s a wb = .ok f) :
    GotAddendZero f := by
  unfold single at h; got_tac h

theorem unscaled_gotAddendZero {s a f} (h : unscaled s a = .ok f) :
    GotAddendZero f := by
  unfold unscaled at h; got_tac h

theorem pair_gotAddendZero {mn opc l scale rt rt2 r1 r2 a f} (h : pair mn opc l scale rt rt2 r1 r2 a = .ok f) :
    GotAddendZero f := by
  unfold pair at h; got_tac h

theorem adrp_gotAddendZero {rd t f} (h : adrp rd t = .ok f) :
    GotAddendZero f := by
  unfold adrp at h; got_tac h

theorem adr_gotAddendZero {rd t f} (h : adr rd t = .ok f) :
    GotAddendZero f := by
  unfold adr at h; got_tac h

theorem addSubImm_gotAddendZero {mn w op s rd rn i lo f} (h : addSubImm mn w op s rd rn i lo = .ok f) :
    GotAddendZero f := by
  unfold addSubImm at h; got_tac h

theorem addSubExt_gotAddendZero {mn w op s rd rn e f} (h : addSubExt mn w op s rd rn e = .ok f) :
    GotAddendZero f := by
  unfold addSubExt at h; got_tac h

theorem addSubShift_gotAddendZero {mn w op s rd rn r f} (h : addSubShift mn w op s rd rn r = .ok f) :
    GotAddendZero f := by
  unfold addSubShift at h; got_tac h

theorem logicalImm_gotAddendZero {mn w opc rd rn imm f} (h : logicalImm mn w opc rd rn imm = .ok f) :
    GotAddendZero f := by
  unfold logicalImm at h; got_tac h

theorem logicalShift_gotAddendZero {mn w opc n rd rn r f} (h : logicalShift mn w opc n rd rn r = .ok f) :
    GotAddendZero f := by
  unfold logicalShift at h; got_tac h

theorem moveWide_gotAddendZero {mn w opc rd imm sh f} (h : moveWide mn w opc rd imm sh = .ok f) :
    GotAddendZero f := by
  unfold moveWide at h; got_tac h

theorem bitfield_gotAddendZero {mn w opc rd rn immr imms f} (h : bitfield mn w opc rd rn immr imms = .ok f) :
    GotAddendZero f := by
  unfold bitfield at h; got_tac h

theorem extract_gotAddendZero {w rd rn rm lsb f} (h : extract w rd rn rm lsb = .ok f) :
    GotAddendZero f := by
  unfold extract at h; got_tac h

theorem condCompare_gotAddendZero {mn w op rn r imm nzcv c f} (h : condCompare mn w op rn r imm nzcv c = .ok f) :
    GotAddendZero f := by
  unfold condCompare at h; got_tac h

theorem branchRel_gotAddendZero {mn base k lo bits t f} (hk : k.viaGot = false)
    (h : branchRel mn base k lo bits t = .ok f) : GotAddendZero f := by
  unfold branchRel at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (injection h with hh; subst hh; intro x hx hg
       simp only [wordFix, word, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
         subst hx <;> simp_all)

theorem testBranch_gotAddendZero {mn w op rt bit t f} (h : testBranch mn w op rt bit t = .ok f) :
    GotAddendZero f := by
  unfold testBranch at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · exact branchRel_gotAddendZero rfl h

set_option maxHeartbeats 20000000 in
/-- **The encoder's GOT fixups have addend 0**: it emits `ADR_GOT_PAGE` and `LD64_GOT_LO12_NC`
only for a bare `:got:s` and `:got_lo12:s` (`adrp`, `single`), as AAELF64 defines them. (The
`split` over every operation is slow, hence the heartbeats.) -/
theorem encode_got_addend {i : Instr} {frag : Fragment RelocKind} (h : encode i = .ok frag) :
    ∀ x ∈ frag.fixups, x.kind.viaGot = true → x.addend = 0 := by
  show GotAddendZero frag
  obtain ⟨w, op⟩ := i
  simp only [encode] at h
  unfold encodeOp at h
  split at h
  all_goals first
    | exact single_gotAddendZero h
    | exact unscaled_gotAddendZero h
    | exact pair_gotAddendZero h
    | exact adrp_gotAddendZero h
    | exact adr_gotAddendZero h
    | exact addSubImm_gotAddendZero h
    | exact addSubExt_gotAddendZero h
    | exact addSubShift_gotAddendZero h
    | exact logicalImm_gotAddendZero h
    | exact logicalShift_gotAddendZero h
    | exact moveWide_gotAddendZero h
    | exact bitfield_gotAddendZero h
    | exact extract_gotAddendZero h
    | exact condCompare_gotAddendZero h
    | exact branchRel_gotAddendZero rfl h
    | exact testBranch_gotAddendZero h
    | (injection h with hh; subst hh
       simp [GotAddendZero, word, addSubCarry, dp1, dp2, dp3, condSelect]; done)
    | (simp [literal] at h; done)
    | got_tac h

end Encode


/-- A data word's relocation is not against a GOT slot. -/
theorem AArch64.wordFixup_viaGot {n : Nat} {e : ConstExpr} {f : Fixup RelocKind}
    (h : AArch64.wordFixup n e = some f) : f.kind.viaGot = false := by
  unfold AArch64.wordFixup AArch64.wordRef at h
  split at h <;> simp only [Option.bind_some, Option.bind_none, reduceCtorEq,
    Option.map_eq_some_iff] at h <;> obtain ⟨k, hk, rfl⟩ := h <;> simp only [Ref.kind?] at hk <;>
    split at hk <;> (try simp at hk) <;> (try subst hk) <;> simp_all [RelocKind.viaGot]

/-- A data word's relocation is not a scaled `:lo12:` kind. -/
theorem AArch64.wordFixup_ldstScaled {n : Nat} {e : ConstExpr} {f : Fixup RelocKind}
    (h : AArch64.wordFixup n e = some f) : f.kind.ldstScaled = false := by
  unfold AArch64.wordFixup AArch64.wordRef at h
  split at h <;> simp only [Option.bind_some, Option.bind_none, reduceCtorEq,
    Option.map_eq_some_iff] at h <;> obtain ⟨k, hk, rfl⟩ := h <;> simp only [Ref.kind?] at hk <;>
    split at hk <;> (try simp at hk) <;> (try subst hk) <;> simp_all [RelocKind.ldstScaled]

/-- The fixups of an item against a GOT slot have addend 0: the encoder emits the GOT kinds
only for a bare `:got:s` and `:got_lo12:s` (`Encode.encode_got_addend`), and a data word has
none. -/
theorem itemFixups_got_addend {it : Item} {f : Fixup RelocKind} (hf : f ∈ itemFixups it)
    (hg : f.kind.viaGot = true) : f.addend = 0 := by
  unfold itemFixups at hf
  split at hf
  · split at hf
    · exact Encode.encode_got_addend ‹_› f hf hg
    · cases hf
  · rename_i n e
    cases hw : AArch64.wordFixup n e with
    | none => simp [hw] at hf
    | some g =>
      simp only [hw, Option.toList, List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf
      rw [AArch64.wordFixup_viaGot hw] at hg; cases hg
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
theorem Program.kindOk_of_relocErrors {p : Program} {cm : CodeModel} {assumeCopy assumePlt : Bool}
    (h : p.relocErrors cm assumeCopy assumePlt = []) {s : Section} (hs : s ∈ p.sections)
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
    CodeModel.kindOk cm (M.remote f.symbol) f.kind = true := by
  have hal := Program.allowed_of_relocErrors h hs hit hf
  simp only [fixupAllowed, hres, Bool.false_or] at hal
  have hpre := Program.relocInfo_pre p cm assumeCopy assumePlt s.name.name f.symbol
  rw [← hag f.symbol] at hpre
  cases hd : f.kind.direct
  · exact CodeModel.kindOk_of_not_direct cm _ hd
  rw [hpre] at hal
  cases hc : (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol).copyForced
  · cases hq : (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol).cpltForced
    · cases hp : M.pre f.symbol
      · simpa [Link.LinkCore.remote, hp, hc, hq] using hal
      · simp [hp, hc, hq, CodeModel.kindOk_true, hd] at hal
    · simp only [Link.LinkCore.remote, hplt hq, Bool.not_true, Bool.and_false]
      simpa [hc, hq] using hal
  · simp only [Link.LinkCore.remote, hunit hc, Bool.not_true, Bool.and_false]
    simpa [hc] using hal

/-- Whether the loader might relocate an `ABS64` fixup, conservatively: under `pie` or `pic`
every one (`R_AARCH64_RELATIVE`, or `R_AARCH64_ABS64` to a preemptible name), and under `nonPic`
one to a name that is nullable, preemptible, or not bound in the link unit (`inUnit`), in any
section. Over-approximating `ld`'s choice is sound: the premise it guards (`Fixup.Loaded`) only
gets stronger. An undefined weak name is not resolved to 0 at link time under `nonPic` when a
shared library of the link defines it: GNU `ld` then leaves the word to the loader (black box,
2.45.1: `.8byte w` in `.data`, `w` an undefined weak object that a shared library linked with a
plain `ld` defines, links to an `R_AARCH64_ABS64` against `w`, at an odd offset too, with no
diagnostic). The checker's own classification (`Check.dynRelocOk`, `nullableName`,
`CodeModel.preemptibleName`) cannot see the other objects of the link, so it is not used. -/
def Fixup.mayRelocate (cm : CodeModel) (syms : List Symbol) (M : Link.LinkModel)
    (f : Fixup RelocKind) : Bool :=
  f.kind == .abs64 && (cm != .nonPic || nullableName syms f.symbol ||
    CodeModel.preemptibleName cm syms f.symbol || !M.inUnit f.symbol)

/-- Where the range theorem's run-time guarantee applies to a fixup at `pc` in section `sec`
(the theorems take it as a premise that scopes them; their arithmetic does not use it):

* the section is allocated: the link model's values are run-time addresses, and `ld` resolves a
  non-allocated section's relocations, which the loader never sees, against link-time ones,
  which differ by a PIE's or shared object's load bias;
* an `ABS64` word the loader might relocate (`Fixup.mayRelocate`) is at an 8-aligned place, as
  AAELF64 requires of a dynamic relocation's place. Neither `ld` (black box, 2.45.1: it writes
  `R_AARCH64_ABS64` and `R_AARCH64_RELATIVE` at an odd offset without a diagnostic) nor the
  checker checks it. A word `ld` surely resolves statically needs no alignment.

A static PC-relative fixup is also only right if its target moves with the image: `ld` writes
`S - P` at link-time addresses, and the loader moves both by the load bias only when the target
is in the image too (not an `SHN_ABS` symbol, under `pie` or `pic`). That is the user's
contract, which the link model, with one address per name, does not state. -/
def Fixup.Loaded (cm : CodeModel) (syms : List Symbol) (M : Link.LinkModel) (sec : SectionName)
    (pc : Int) (f : Fixup RelocKind) : Prop :=
  sec.flags.alloc = true ∧ (Fixup.mayRelocate cm syms M f = true → (pc + f.offset) % 8 = 0)

instance (cm : CodeModel) (syms : List Symbol) (M : Link.LinkModel) (sec : SectionName)
    (pc : Int) (f : Fixup RelocKind) : Decidable (Fixup.Loaded cm syms M sec pc f) := by
  unfold Fixup.Loaded; infer_instance

/-- Whether `l` is a label of a mergeable section of the program (`SectionFlags.merge`:
`.rodata.cst8`, `.rodata.str1.1`, ...), whose entries `ld` may deduplicate and move. -/
def Program.mergeLabel (p : Program) (l : Kraken.Label) : Bool :=
  match (Layout.labelSections p)[l]? with
  | some ls => p.sections.any fun s => s.name.name == ls && s.name.flags.merge
  | none => false

/-- **Range, for the emitted relocations.** If `relocErrors` finds nothing, every fixup of the
program that `as` does not resolve (an encoder fixup of an instruction, or a data word's relocation)
has a kind the code model allows for its name (`CodeModel.kindOk`), and resolves to the linker's
value (in 64-bit arithmetic), which its field takes and holds (`RelocKind.Writes`), under the small
model, for a link model that
agrees with the symbol table on which names are indirect and that meets the whole-link contracts of
the opt-ins (`hunit`, `hplt`; see the module documentation), given the per-fixup premises of
`Fixup.value_ok`: the lookup succeeds (`hS`), the kind's range (`hR`), and the scaled `:lo12:`
alignment but for the GOT kinds (`hAl`). The GOT kinds' addend is 0 (`itemFixups_got_addend`), and
their alignment is the model's. **Model-relative**: the place `pc` and the branch targets `T` are
the caller's, and the guarantee is only as good as they are (that they are the linked image's is
steps 16.7 and 16.9's). **Only where the run-time guarantee applies** (`_hload`, `Fixup.Loaded`,
which scopes the statement and which the arithmetic does not use): an allocated section, and an
8-aligned place for an `ABS64` the loader might relocate (`Fixup.mayRelocate`). **No addend to a
label of a mergeable section** (`_hmerge`, `Program.mergeLabel`, a scoping premise too): the model
binds the label to one address, its entry's after merging, and `S + A` adds the addend to it,
but `ld` may merge the entry the addend reaches (`.Lx+8`, the next 8-byte entry of
`.rodata.cst8`) independently of the label's, to an address that is not the label's plus 8; with
a nonzero addend `as` keeps the label in the relocation. That is not modelled, so it is
excluded. -/
theorem Program.relocs_ok {p : Program} {cm : CodeModel} {assumeCopy assumePlt : Bool}
    (h : p.relocErrors cm assumeCopy assumePlt = []) {s : Section} (hs : s ∈ p.sections)
    {it : Item} (hit : it ∈ s.items) {f : Fixup RelocKind} (hf : f ∈ itemFixups it)
    (hres : fixupResolvedByAs f it.isInstr
      (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol) = false)
    {M : Link.LinkModel} (hag : M.Agrees cm p.symbols)
    (hunit :
      (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol).copyForced = true →
      M.inUnit f.symbol = true)
    (hplt :
      (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol).cpltForced = true →
      M.inUnit f.symbol = true)
    (hsm : LinkModel.SmallModel M) (T : Kraken.Label → Int → Int → Option Int)
    (pc : Int) {S : Int}
    (hS : M.relocSym (nullableName p.symbols) T f.addend (pc + f.offset) f.kind f.symbol = some S)
    (_hload : Fixup.Loaded cm p.symbols M s.name pc f)
    (_hmerge : p.mergeLabel f.symbol = true → f.addend = 0)
    (hR : f.kind.InRange (S + f.addend) (pc + f.offset))
    (hAl : f.kind.viaGot = false → (S + f.addend) % f.kind.lo12Scale = 0) :
    CodeModel.kindOk cm (M.remote f.symbol) f.kind = true ∧
      f.valueWith (M.relocSym (nullableName p.symbols) T f.addend (pc + f.offset))
          pc =
        .ok (f.kind.value (S + f.addend) (pc + f.offset)) ∧
      ∀ w : List UInt8, w.length = f.kind.bytes →
        ∃ w', f.kind.apply (f.kind.value (S + f.addend) (pc + f.offset)) w = .ok w' ∧
          w'.length = w.length ∧ f.kind.Writes (f.kind.value (S + f.addend) (pc + f.offset)) w' :=
  ⟨Program.kindOk_of_relocErrors h hs hit hf hres hag hunit hplt,
    Fixup.value_ok hsm _ T f pc hS (itemFixups_got_addend hf) hR hAl⟩

/-- The same, for an instruction of the program and a fixup of its encoded fragment. -/
theorem Program.instr_relocs_ok {p : Program} {cm : CodeModel} {assumeCopy assumePlt : Bool}
    (h : p.relocErrors cm assumeCopy assumePlt = []) {s : Section} (hs : s ∈ p.sections)
    {i : Instr} (hit : Item.kraken (.instr i) ∈ s.items) {frag : VerifiedAsm.Encode.Fragment RelocKind}
    (he : Encode.encode i = .ok frag) {f : Fixup RelocKind} (hf : f ∈ frag.fixups)
    (hres : fixupResolvedByAs f true
      (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol) = false)
    {M : Link.LinkModel} (hag : M.Agrees cm p.symbols)
    (hunit :
      (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol).copyForced = true →
      M.inUnit f.symbol = true)
    (hplt :
      (p.relocInfo cm assumeCopy assumePlt s.name.name f.symbol).cpltForced = true →
      M.inUnit f.symbol = true)
    (hsm : LinkModel.SmallModel M) (T : Kraken.Label → Int → Int → Option Int)
    (pc : Int) {S : Int}
    (hS : M.relocSym (nullableName p.symbols) T f.addend (pc + f.offset) f.kind f.symbol = some S)
    (hload : Fixup.Loaded cm p.symbols M s.name pc f)
    (hmerge : p.mergeLabel f.symbol = true → f.addend = 0)
    (hR : f.kind.InRange (S + f.addend) (pc + f.offset))
    (hAl : f.kind.viaGot = false → (S + f.addend) % f.kind.lo12Scale = 0) :
    CodeModel.kindOk cm (M.remote f.symbol) f.kind = true ∧
      f.valueWith (M.relocSym (nullableName p.symbols) T f.addend (pc + f.offset))
          pc =
        .ok (f.kind.value (S + f.addend) (pc + f.offset)) ∧
      ∀ w : List UInt8, w.length = f.kind.bytes →
        ∃ w', f.kind.apply (f.kind.value (S + f.addend) (pc + f.offset)) w = .ok w' ∧
          w'.length = w.length ∧ f.kind.Writes (f.kind.value (S + f.addend) (pc + f.offset)) w' :=
  Program.relocs_ok h hs hit (by simp [itemFixups, he, hf]) hres hag hunit hplt hsm T pc hS hload
    hmerge hR hAl

end AArch64Asm
