/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Program.Check
public import Std.Data.HashMap.Lemmas

/-!
# Code models: what the checker knows of a symbol

The architecture-neutral part of the code-model rules: which symbols are *preemptible* (a
definition elsewhere may take its place at link or load time) or *nullable* (an undefined weak
symbol, which may resolve to 0), whose references the backend's code-model rules restrict; the
kinds of reference a backend emits (`RefKind`) and the thread-local access models
(`TlsModel`); the relocated fields a reference is stored in (`Field`); `SymInfo`, what the code-model checker
knows of a reference's symbol; and the rule, shared by the checkers, that only allocated sections'
references get linker-created entries (`SectionName.makesEntries`, `SectionName.entryIssue`).
How each architecture reaches a symbol under each `CodeModel`,
and its checker rules, are in the architecture's library (for x86-64,
`X86Asm.Program.CodeModel`).
-/

@[expose] public section

namespace VerifiedAsm

/-- What a reference to a symbol does. -/
inductive RefKind where
  /-- Put the address of a data symbol in a register. -/
  | dataAddr
  /-- Load 64 bits from a data symbol into a register. -/
  | dataLoad
  /-- Call a function. -/
  | call
  /-- Put the address of a function in a register. -/
  | funcAddr
  deriving DecidableEq, Repr, Inhabited

/-- The thread-local storage access models of the ELF TLS ABI. -/
inductive TlsModel where
  | localExec | initialExec | localDynamic | generalDynamic
  deriving DecidableEq, Repr, Inhabited

/-- Whether `l` is preemptible under `cm` given the symbol table: a symbol by
`Symbol.preemptible`; a name not in the table (a local label) is not. -/
def CodeModel.preemptibleName (cm : CodeModel) (syms : List Symbol) (l : Kraken.Label) : Bool :=
  match syms.find? (·.name == l) with
  | some s => s.preemptible cm
  | none => false

/-- A symbol that may stay undefined at run time, with address zero: an undefined weak symbol.
(With default visibility it is also preemptible.) -/
def Symbol.nullable (s : Symbol) : Bool := s.binding == .weak && !s.definedHere

/-- Whether `l` is nullable (`Symbol.nullable`) given the symbol table. -/
def nullableName (syms : List Symbol) (l : Kraken.Label) : Bool :=
  match syms.find? (·.name == l) with
  | some s => Symbol.nullable s
  | none => false

/-- Whether `l` is preemptible or nullable (`CodeModel.preemptibleName`, `nullableName`): a
reference to it may not be resolved to its local definition, and a direct PC-relative or
absolute reference to an absent symbol does not link. How such a reference is emitted and
which forms are allowed (a GOT slot, a dynamic relocation in writable data, ...) is the
backend's policy. -/
def CodeModel.indirectName (cm : CodeModel) (syms : List Symbol) (l : Kraken.Label) : Bool :=
  CodeModel.preemptibleName cm syms l || nullableName syms l

/-- Whether a direct (PC-relative or absolute) reference to `s` under `cm` may be resolved into
the executable: under `nonPic`, a preemptible data object (type `object`: undefined, or common)
that is not an undefined weak symbol. `ld` resolves it statically to another object's
definition, to the executable's own allocation of a common symbol, or, for a shared library's
definition, by giving the executable a copy (`R_X86_64_COPY`, psABI), after which every
reference that looks the symbol up, the shared libraries' GOT entries included, resolves to the
copy. Which references make `ld` copy (from read-only sections, and not with a PLT reference
to the same symbol) is the backend's rule. Functions
(which need a canonical PLT entry instead, `Symbol.canonicalPlt`), thread-local objects, untyped symbols (whose kind is
unknown) and possibly absent weak symbols are not copyable, and neither is anything in a
position-independent executable or a shared library. A shared library's *protected* data
cannot be copied either (its own references would miss the copy); GNU `ld` refuses such a link
("copy relocation against non-copyable protected symbol"). Whether a backend accepts such direct
references is its policy (x86-64: `X86Asm.Program.CodeModel`). -/
def Symbol.copyable (cm : CodeModel) (s : Symbol) : Bool :=
  cm == .nonPic && s.preemptible cm && s.type == .object && !Symbol.nullable s

/-- Whether `l` is copyable (`Symbol.copyable`) given the symbol table. -/
def CodeModel.copyName (cm : CodeModel) (syms : List Symbol) (l : Kraken.Label) : Bool :=
  match syms.find? (·.name == l) with
  | some s => s.copyable cm
  | none => false

/-- Whether a direct (PC-relative or absolute) reference to `s` under `cm` may be resolved into
the executable through a *canonical PLT entry*: under `nonPic`, a preemptible function (type
`function`: undefined here) that is not an undefined weak symbol. The SysV psABI (x86-64,
*Function Addresses*, in *Dynamic Linking*) lets a position-dependent executable take a shared
library's function's address directly: `ld` gives the function a PLT entry in the executable
and records that entry's address as the value of the executable's undefined dynamic symbol
(`st_value` nonzero, `st_shndx` `SHN_UNDEF`). The loader then resolves every reference to the
function's address, the shared libraries' GOT entries and absolute data words included, to that
entry (only the PLT's own jump slot, `R_X86_64_JUMP_SLOT`, reaches the real function), so the
address is the same in every module, as C requires of function pointers, and a call through it
reaches the function. Which references make `ld` give the entry that canonical address is the
backend's rule (on x86-64, an absolute reference from read-only code or data:
`X86Asm.Program.CodeModel`). Data objects are copied instead (`Symbol.copyable`); untyped
symbols (whose kind is unknown), thread-local ones and possibly absent weak ones are neither,
and neither is anything in a position-independent executable or a shared library. A shared
library's *protected* function cannot have a canonical entry either (its own references would
reach the function itself); GNU `ld` refuses such a link ("non-canonical reference to canonical
protected function"). Whether a backend accepts such direct references is its policy. -/
def Symbol.canonicalPlt (cm : CodeModel) (s : Symbol) : Bool :=
  cm == .nonPic && s.preemptible cm && s.type == .function && !Symbol.nullable s

/-- Whether `l` may have a canonical PLT entry (`Symbol.canonicalPlt`) given the symbol table. -/
def CodeModel.canonicalPltName (cm : CodeModel) (syms : List Symbol) (l : Kraken.Label) : Bool :=
  match syms.find? (·.name == l) with
  | some s => s.canonicalPlt cm
  | none => false

/-- Whether `l` is a global or weak symbol of the table. -/
def globalName (syms : List Symbol) (l : Kraken.Label) : Bool :=
  match syms.find? (·.name == l) with
  | some s => s.binding != .local
  | none => false

/-- Whether `l` is a weak symbol of the table. -/
def weakName (syms : List Symbol) (l : Kraken.Label) : Bool :=
  match syms.find? (·.name == l) with
  | some s => s.binding == .weak
  | none => false

/-! ## Relocated fields -/

/-- The field a reference is stored in: an absolute field of `bytes` bytes, sign-extended to 64
bits or not, or a PC-relative one. -/
inductive Field where
  | abs (bytes : Nat) (signed : Bool)
  | pcrel (bytes : Nat)
  deriving DecidableEq, Repr, Inhabited

def Field.bytes : Field → Nat
  | .abs n _ | .pcrel n => n

def Field.isAbs : Field → Bool
  | .abs .. => true
  | .pcrel _ => false

/-- Whether a value in `[lo, hi]` fits field `f` as `as` checks a whole-byte integer field: a
signed field of `n` bytes holds `[-2 ^ (8n-1), 2 ^ (8n-1))`, an unsigned one also up to
`2 ^ (8n) - 1` (`as` accepts both signs there); a PC-relative one is signed. Only whole-byte
fields holding the value itself: an instruction immediate that is scaled, narrower than its
bytes or split across them (AArch64's `bl` holds a 26-bit word offset in 4 bytes) is the
backend's to check. -/
def Field.fits (f : Field) (lo hi : Int) : Bool :=
  let (n, signed) := match f with
    | .abs n s => (n, s)
    | .pcrel n => (n, true)
  let h : Int := if signed then 2 ^ (8 * n - 1) - 1 else 2 ^ (8 * n) - 1
  let l : Int := -(2 ^ (8 * n - 1) : Int)
  decide (l ≤ lo) && decide (hi ≤ h)

/-! ## What the checker knows of a symbol -/

/-- What the checker knows of a reference's symbol: it needs indirect access (preemptible or
nullable), it is nullable, it is defined in the reference's section, it is a global or weak
symbol, a direct reference to it is resolved by a copy relocation or by a canonical PLT entry. -/
structure SymInfo where
  pre : Bool
  nullable : Bool
  here : Bool
  global : Bool
  /-- A weak symbol: a definition here may be replaced at static link time by a strong one. -/
  weak : Bool := false
  /-- A copyable symbol (`Symbol.copyable`; implies `pre`): a direct reference to it resolves to
  the executable's copy. -/
  copy : Bool := false
  /-- A function that may have a canonical PLT entry (`Symbol.canonicalPlt`; implies `pre`): a
  direct reference to it resolves to the executable's PLT entry, its address in every module. -/
  cplt : Bool := false
  /-- Evidence, not eligibility: the user opted in to copy relocations and the program forces
  the copy (set only by the backend's whole-program checker, never by `SymInfo.of`), so a
  direct reference may rely on it. `copy` alone says only that the symbol is copyable. -/
  copyForced : Bool := false
  /-- Likewise for a canonical PLT entry: opted in, and forced by the program (`cplt` alone
  says only that the symbol is eligible). -/
  cpltForced : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- What the checker knows of `l` for a reference in section `sec`, given the label definitions
and the symbol table. -/
def SymInfo.of (defs : Std.HashMap String Check.LabelDef) (syms : List Symbol) (cm : CodeModel)
    (sec : SectionName) (l : Kraken.Label) : SymInfo :=
  { pre := CodeModel.indirectName cm syms l, nullable := nullableName syms l,
    here := defs[l]?.any (·.sec == sec), global := globalName syms l, weak := weakName syms l,
    copy := CodeModel.copyName cm syms l, cplt := CodeModel.canonicalPltName cm syms l }

/-- What the checker knows of `l` given its symbol-table entry `o` (the first symbol named `l`,
if any): the same as `SymInfo.of`, without searching the table (`SymInfo.of_eq_ofEntry`). -/
def SymInfo.ofEntry (defs : Std.HashMap String Check.LabelDef) (cm : CodeModel)
    (sec : SectionName) (l : Kraken.Label) (o : Option Symbol) : SymInfo :=
  { pre := (o.any (·.preemptible cm)) || o.any (Symbol.nullable ·),
    nullable := o.any (Symbol.nullable ·),
    here := defs[l]?.any (·.sec == sec), global := o.any (·.binding != .local),
    weak := o.any (·.binding == .weak), copy := o.any (·.copyable cm),
    cplt := o.any (·.canonicalPlt cm) }

theorem SymInfo.of_eq_ofEntry (defs : Std.HashMap String Check.LabelDef) (syms : List Symbol)
    (cm : CodeModel) (sec : SectionName) (l : Kraken.Label) :
    SymInfo.of defs syms cm sec l = SymInfo.ofEntry defs cm sec l (syms.find? (·.name == l)) := by
  simp only [SymInfo.of, SymInfo.ofEntry, CodeModel.indirectName, CodeModel.preemptibleName,
    nullableName, globalName, weakName, CodeModel.copyName, CodeModel.canonicalPltName]
  cases syms.find? (·.name == l) <;> rfl

/-- The symbol table indexed by name, built once: each name maps to its first entry. -/
def symIndex (syms : List Symbol) : Std.HashMap String Symbol :=
  syms.foldr (fun s m => m.insert s.name s) {}

theorem symIndex_get (syms : List Symbol) (l : String) :
    (symIndex syms)[l]? = syms.find? (·.name == l) := by
  induction syms with
  | nil => simp [symIndex]
  | cons s ss ih =>
    simp only [symIndex, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getElem?_insert, ih, List.find?_cons]
    by_cases h : s.name = l
    · simp [h]
    · have h' : (s.name == l) = false := by simpa using h
      simp [h']

/-- `SymInfo.of` through the index. -/
theorem SymInfo.of_eq_index (defs : Std.HashMap String Check.LabelDef) (syms : List Symbol)
    (cm : CodeModel) (sec : SectionName) (l : Kraken.Label) :
    SymInfo.of defs syms cm sec l = SymInfo.ofEntry defs cm sec l (symIndex syms)[l]? := by
  rw [symIndex_get, SymInfo.of_eq_ofEntry]

/-- What the checker knows of `l` for a reference in section `sec` of `p` under `cm`. -/
def Program.symInfo {A : Arch} (p : Program A) (cm : CodeModel) (sec : SectionName)
    (l : Kraken.Label) : SymInfo :=
  SymInfo.of (Check.labelDefs p).1 p.symbols cm sec l

/-! ## Linker-created entries -/

/-- **Linker-created entries come from allocated sections only.** GNU `ld` makes the GOT slots,
the initial-exec slots, the general- and local-dynamic GOT pairs and the TLS descriptors of a
link from the relocations of its allocated sections only (bfd's `_bfd_elf_link_check_relocs`
skips the others: "we don't allow them to create GOT or PLT entries"), so a reference from a
non-allocated section that needs one has none unless an allocated reference of the link creates
it. Black box, 2.46, with no such allocated reference: on x86-64 a `@GOTPCREL` load fails `ld`
under `-shared`, `-pie` and `-no-pie` with an internal error (`elf64-x86-64.c:3727`), and so do
an `@gottpoff` load and a general-dynamic sequence (`:4714`); on AArch64 a GOT load
fails an assertion under every code model, and the initial-exec and descriptor loads fail
`ld -shared` (`relocation truncated to fit`, also 2.42). Both checkers refuse every such
reference (x86-64: `ErrorKind.nonAllocEntry`, from `Check.entryError?`; AArch64:
`SectionName.entryIssue`'s message, from its `Interface`'s reference and TLS rules). What each
refuses is the architecture's, as `ld` is. x86-64's `ld` from 2.46-3ubuntu2.2 on (Ubuntu's 2.46
with PR ld/34444) refuses every GOT, PLT and TLS relocation from a non-allocated,
non-debugging section, local-exec and `@dtpoff` included, and the x86-64 checker refuses all of
them (`X86Asm.Ref.gotPltTls`). AArch64's `ld` rewrites initial-exec in an executable to
local-exec, with no entry, for every name that resolves within it, of which the checker exempts
the ones not preemptible there (`AArch64Asm.Interface.ieExeExempt`); local-exec and direct
references stay allowed there. A non-allocated section is never loaded, so its code never runs,
and the theorems cover allocated sections only (AArch64's `Fixup.Loaded`); the refusal is
conservative when another reference would create the entry. -/
def SectionName.makesEntries (sec : SectionName) : Bool := sec.flags.alloc

/-- The reason a reference from section `sec` that needs a linker-created entry is refused
(`SectionName.makesEntries`), if it is: `what` names the reference. -/
def SectionName.entryIssue (sec : SectionName) (what : String) : Option String :=
  if sec.makesEntries then none else
  some s!"{what} from the non-allocated section {sec.name}: GNU ld creates GOT slots and TLS \
    descriptors only for allocated sections' relocations, so it links only if an allocated \
    reference creates the same entry (code there is never loaded, so it never runs; keep the \
    access in an allocated section)"

theorem SectionName.entryIssue_eq_none {sec : SectionName} {what : String} :
    sec.entryIssue what = none ↔ sec.makesEntries = true := by
  unfold entryIssue; split <;> simp_all

end VerifiedAsm
