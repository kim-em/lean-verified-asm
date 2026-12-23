/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Bti
public import AArch64Asm.Interface

/-!
# The BTI check: `BtiSpec` and `btiIssues`

Milestone 21, step 21.9. Under `--bti` the object's `GNU_PROPERTY_AARCH64_FEATURE_1_AND` note
declares BTI. The note alone does not guard anything: the linker keeps the property only if
every link input declares it, and the code runs on guarded pages (`PROT_BTI`) only when the
hardware implements FEAT_BTI and the loader maps them so. On guarded pages, every indirect
branch must land on an instruction compatible with the `BTYPE` it sets
(`AArch64Asm.Bti.compat`), or the process gets a Branch Target exception; the compatibility
established here is a claim about this object's code when it does run on guarded pages. PLAN.md's *ELF hygiene*
lets the bit be set only when the checker establishes this for the whole object. `BtiSpec` is
what it establishes, stated about the program's items; `btiIssues` decides it
(`btiIssues_eq_nil_iff`: it reports nothing exactly when `BtiSpec` holds, so `btiIssues_sound`
and its converse). Step 21.12 sets the bit from it.

**What escapes.** A code address *escapes* when the program makes it a value something else can
branch to (`EscRef`): the address of a symbol defined here that is global, weak or of type
`@function` (`symEsc`), and every reference to a label other than as the target of a direct
branch or call (`b`, `bl`, `b.cond`, `cbz`, `cbnz`, `tbz`, `tbnz`; `isDirect`) or as a verified
table slot (`IsTableSlot`): by `adr`, `adrp`, `add :lo12:`, a load or store offset, a GOT
form (`:got:`, `:got_lo12:`), a literal, or a data word (`instrEsc`, `wordEsc`). Each reference
records whether it is the label itself (addend 0); a label plus a nonzero addend, a difference
of labels' parts or any other compound form records `false`. One compound form records `true`:
a data word `a - b` names both labels with addend 0 (`wordEsc`), so it passes when both are
padded entries. The exemption is positional: a
verified table slot is slot `k` of a declared bounds-checked table (`Jump.checkedDecl`) that
`check`'s table check verifies (`Interface.slotOk`: the word `c + 4k - .` at base `+ 4k`, `c`
the `k`-th case), whose linked value is the offset `c - base`. The check verifies the slot's position and
expression, not who reads it: only the table's recognized dispatch is exempt, and any other
code that reads the slot and branches through an address formed from it relies on BT1 like
any other indirect transfer. A word of the same spelling anywhere else escapes. Every declared
indirect branch target (`Target.branchTargets`) escapes too, with addend 0: the caller declares
that indirect branches reach it.

**`BtiSpec t p`**, in every code section entry (`SectionName.isCode`) of `p`:
1. *entries* (`BtiSpec.entries`): every label definition that escapes lands
   (`landsOn`) on an entry pad (`isEntryPad`: `bti c`, `bti jc`, `paciasp`, `pacibsp`), and
   escapes only with addend 0: a nonzero addend into code is refused;
2. *cases* (`casesDefined`, `casePads`): every case of a declared bounds-checked table is defined
   in code, and every definition lands on a jump pad (`isJumpPad`: `bti j`, `bti jc`);
3. *`br`* (`brs`): every `br` ends an **exact checked dispatch**: the items up to it end with a
   declared bounds-checked table's whole dispatch (`JumpTableDecl.dispatch`, `Jump.checkCode`
   then `Jump.code`), item for item, so no label, comment or other item inside (`DispatchEnd`);
   or it goes through `x16`/`x17` and is no jump-table dispatch's `br` as `check` recognizes one
   (`IsSiteBr`, by `Interface.dispatchSites`, so a comment inside changes nothing): a table
   dispatch through `x16` needs its bounds check too. An unchecked `Jump.decl` dispatch is
   refused;
4. *no data* (`noData`): no raw bytes, data word or nonzero zero fill in code (`execData`), so a
   landing item is never data.

`landsOn P rest` is `P i` for the first item of `rest` that occupies bytes, when that is an
instruction `i`; it skips only items that never occupy bytes (`marker`: labels, CFI, comments,
`.loc`, `.comm`, the TLS-descriptor call marker), and is `false` past the end of the entry or at
any other item (an alignment, which may emit padding, included). So it never looks into the next
entry of the section name (where GNU `as` would continue): such a label is refused, which is
sound, as is a label before an alignment.

**What it gives, and what it does not.** With the bit set, a branch into the object's guarded
code is compatible when it is one of:
* a return (`BTYPE = 00`, `compat_b00`) or a direct branch (no `BTYPE`);
* a `blr` (`10`) or `br x16`/`br x17` (`01`) to an escaping address: an entry pad
  (`isEntryPad_compat`), by clause 1;
* a `br` of the object's own code through another register: only an exact checked dispatch
  (clause 3), which reaches a case of its table or its default by `b.hs` (`Jump.checked_runs`),
  each case a jump pad (clause 2, `isJumpPad_compat`), given the table facts `check` establishes
  (`CheckedProgram.tables_ok`: the slots are the entries, in a read-only section, and no direct
  branch of this program past the dispatch's first instruction). `Jump.checked_runs`' own
  premises remain: the linked code is the program's items, resolution, and the runtime image
  (the table read-only as loaded, since `Jump.CheckedPre` reads the entries at the dispatch).

The rest is the assumptions (`docs/ASM-aarch64.md`, *BTI*), each a premise, none discharged here:
* **BT1**: every other indirect transfer, of this object's code or another's, targets an
  escaping address, and other code reaches it only by `blr` or `br x16`/`br x17` (GCC's
  convention); so a computed address such as `add x16, x0, #4; br x16` breaks BT1, not the spec;
* **BT2**: `ld`'s own stubs: the PLT header's pad, a `bti c` veneer for a far branch to a
  padless target in the same link unit (not an `SHN_ABS` symbol, the ABI's exception), and the
  per-symbol PLT entries, which are reached only by direct branches except a canonical PLT
  entry (`Target.assumeCanonicalPlt`), whose address is the function's: such an entry is reached
  indirectly and needs a compatible pad, `ld`'s BTI PLT (`-z force-bti`);
* **BT3**, return-address integrity: every return goes to the instruction after a call (`bl`,
  `blr`), for signed functions too (step 21.8b's `pacEpilogue_failed_outside` gives that a failed
  authentication returns to no address of a unit whose code is canonical, but a replayed genuine
  signature is not excluded). A checked
  dispatch holds no call (`dispatch_noCall`), so under BT3 no return enters it past its first
  instruction, the entry `Jump.checked_runs` covers;
* **BT4**, no interior entry from the rest of the link: no other link input branches into a
  checked dispatch past its first instruction (`check` refuses this program's own such direct
  branches and `adr`s, `tables_ok`, and BT1 and BT3 rule out the indirect ones and returns).

Kraken checks no landing pad (gap L4), so none of this is a statement about Kraken runs; enforced
runs are the hardening harness's (step 21.14, local QEMU gate only).
-/

@[expose] public section

open VerifiedAsm

namespace AArch64Asm.Bti

open Kraken.AArch64

/-- `bti j` or `bti jc` is a jump pad: the landing-pad check for `br` targets
(`Program.checkLandingPads`, `AArch64.isBtiJ`) is `isJumpPad`. -/
theorem isBtiJ_eq_isJumpPad (i : Instr) : AArch64.isBtiJ i = isJumpPad i := by
  rcases i with ⟨w, op⟩
  cases op <;> try rfl
  rename_i t; rcases t with _ | _ | _ | _ <;> rfl

/-! ## Where a label lands -/

/-- An item that never occupies bytes: a label, CFI, a comment, `.loc`, `.comm` or a
TLS-descriptor call marker. -/
def marker : Item → Bool
  | .kraken (.label _) | .cfi _ | .comment _ | .loc .. | .tlsdescCall _ | .comm _ => true
  | _ => false

/-- The first item of `rest` that is not a `marker`, if any: what a label just before `rest`
names. -/
def landing : List Item → Option Item
  | [] => none
  | it :: rest => if marker it then landing rest else some it

/-- **A label before `rest` lands on an instruction satisfying `P`**: the first item of `rest`
that is not a `marker` is an instruction `i` with `P i`. -/
def landsOn (P : Instr → Bool) (rest : List Item) : Bool :=
  match landing rest with
  | some (.kraken (.instr i)) => P i
  | _ => false

/-- Whether the item a label names (`landing`) is an instruction satisfying `P`. -/
def padAt (P : Instr → Bool) : Option Item → Bool
  | some (.kraken (.instr i)) => P i
  | _ => false

theorem landsOn_eq (P : Instr → Bool) (rest : List Item) :
    landsOn P rest = padAt P (landing rest) := by
  simp only [landsOn, padAt]

/-- **Every suffix's landing, in one pass**: entry `j` is `landing (l.drop j)`, for `j` up to
`l.length` (`getElem?_landings`). The check reads a label's landing here, so labels that share a
pad do not each scan the markers before it. -/
def landings (l : List Item) : List (Option Item) :=
  l.foldr (fun it r => (if marker it then r.headD none else some it) :: r) [none]

theorem getElem?_landings : ∀ (l : List Item) (j : Nat), j ≤ l.length →
    (landings l)[j]? = some (landing (l.drop j))
  | [], j, hj => by
    obtain rfl : j = 0 := by simpa using hj
    rfl
  | it :: rest, j, hj => by
    have ih := getElem?_landings rest
    have hhd : (landings rest).headD none = landing rest := by
      have h0 := ih 0 (Nat.zero_le _)
      cases hr : landings rest with
      | nil => rw [hr] at h0; cases h0
      | cons x xs => rw [hr] at h0; simpa using h0
    have hc : landings (it :: rest) =
        (if marker it then (landings rest).headD none else some it) :: landings rest := rfl
    rw [hc]
    cases j with
    | zero => simp only [List.getElem?_cons_zero, List.drop_zero, landing, hhd]
    | succ j =>
      simp only [List.getElem?_cons_succ, List.drop_succ_cons]
      exact ih j (by simpa using hj)

/-! ## What escapes -/

/-- A direct branch or call: `b`, `bl`, `b.cond`, `cbz`, `cbnz`, `tbz`, `tbnz`. Its target does not
escape. (`adr` is not one: it forms an address.) -/
def isDirect : Instr → Bool
  | ⟨_, .B _⟩ | ⟨_, .BL _⟩ | ⟨_, .B_cond _ _⟩ | ⟨_, .CBZ _ _⟩ | ⟨_, .CBNZ _ _⟩
  | ⟨_, .TBZ _ _ _⟩ | ⟨_, .TBNZ _ _ _⟩ => true
  | _ => false

/-- The labels a constant makes values of, each with whether it is the label itself (addend 0):
`l`, `:got:l`, `:got_lo12:l`, `:lo12:l` and `:pg_hi21:l` are `l` itself; `l ± k` has addend `k`;
any other form names its labels with `false`. -/
def constEsc : ConstExpr → List (Kraken.Label × Bool)
  | .label l => [(l, true)]
  | .got_entry _ l | .got_entry_lo12 _ l => [(l, true)]
  | .pg_hi21 e | .lo12 e => constEsc e
  | e => match AArch64.labelAddend e with
    | some (l, a) => [(l, a == 0)]
    | none => (AArch64.constRefs e).map (·, false)

/-- The labels an instruction makes values of: none for a direct branch or call; otherwise
every constant's (`constEsc`), and a literal load's label or GOT symbol. -/
def instrEsc (i : Instr) : List (Kraken.Label × Bool) :=
  if isDirect i then [] else
    (AArch64.instrConsts i).flatMap (constEsc ·.2) ++
      (AArch64.litLabels i ++ (AArch64.litEntries i).map (·.1)).map (·, true)

/-- The cases of the declared bounds-checked tables (`Jump.checkedDecl`), which their dispatches
reach by `br`. -/
def checkedCases (t : Target) : List Kraken.Label :=
  t.jumpTables.flatMap fun d => if d.dflt.isSome then d.cases else []

/-- **A verified table slot**: the position of slot `k` of a declared bounds-checked table
(`Jump.checkedDecl`) that `check`'s table check verifies (`Interface.slotOk`, at the layout
`check` uses): the `k`-th occupying item after the base in its assembled section, at base `+ 4k`,
the word `case_k + 4k - .`. Its linked value is `case_k - base`, an offset that only the table's
own dispatch adds to an address. A word of the same spelling anywhere else is not one. -/
def IsTableSlot (t : Target) (p : Program) (pos : Layout.ItemPos) : Prop :=
  ∃ d ∈ t.jumpTables, d.dflt.isSome = true ∧ ∃ o slots,
    Interface.tableSlots (Interface.tableIndex p (Layout.finalLayout p)
      (Layout.relaxedAt (Layout.relaxFlags p))) (Layout.finalLayout p) d = some (o, slots) ∧
    ∃ k pl c, slots[k]? = some pl ∧ d.cases[k]? = some c ∧
      Interface.slotOk (Layout.finalLayout p) o k c pl = true ∧ pl.2.1 = pos

/-- The verified slots of the tables `ds` at the layout `L` and table index `ix`. -/
def slotsAt (ds : List JumpTableDecl) (L : Layout.Layout) (ix : Interface.TableIndex) :
    List Layout.ItemPos :=
  ds.flatMap fun d => match Interface.tableSlots ix L d with
    | some (o, slots) => (slots.zip d.cases).zipIdx.filterMap fun ((pl, c), k) =>
        if Interface.slotOk L o k c pl then some pl.2.1 else none
    | none => []

/-- The verified table slots (`IsTableSlot`, `mem_tableSlotList`), read off the declared slots
only: no layout is computed for a program without a declared bounds-checked table. -/
def tableSlotList (t : Target) (p : Program) : List Layout.ItemPos :=
  let ds := t.jumpTables.filter (·.dflt.isSome)
  if ds.isEmpty then [] else
    let L := Layout.finalLayout p
    slotsAt ds L (Interface.tableIndex p L (Layout.relaxedAt (Layout.relaxFlags p)))

theorem mem_tableSlotList {t : Target} {p : Program} {pos : Layout.ItemPos} :
    pos ∈ tableSlotList t p ↔ IsTableSlot t p pos := by
  unfold tableSlotList IsTableSlot slotsAt
  dsimp only
  split
  · rename_i he
    simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro d hd hs
    have : d ∈ t.jumpTables.filter (·.dflt.isSome) := List.mem_filter.mpr ⟨hd, hs⟩
    rw [List.isEmpty_iff] at he
    rw [he] at this
    cases this
  · simp only [List.mem_flatMap, List.mem_filter]
    refine exists_congr fun d => ?_
    constructor
    · rintro ⟨⟨hd, hs⟩, hm⟩
      refine ⟨hd, hs, ?_⟩
      split at hm
      · rename_i o slots hts
        obtain ⟨⟨⟨pl, c⟩, k⟩, hk, hm⟩ := List.mem_filterMap.mp hm
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some] at hk
        split at hm
        · rename_i hok
          exact ⟨o, slots, hts, k, pl, c, hk.1, hk.2, hok, Option.some.inj hm⟩
        · cases hm
      · cases hm
    · rintro ⟨hd, hs, o, slots, hts, k, pl, c, h1, h2, hok, rfl⟩
      refine ⟨⟨hd, hs⟩, ?_⟩
      rw [hts]
      refine List.mem_filterMap.mpr ⟨((pl, c), k), ?_, by simp only [hok, ↓reduceIte]⟩
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some]
      exact ⟨h1, h2⟩

/-- The labels a data word makes values of: `l + a` and `l + a - .` name `l` with addend `a`;
`a - b` names both labels; a constant none; any other word its labels with `false`. -/
def wordEsc (n : Nat) (e : ConstExpr) : List (Kraken.Label × Bool) :=
  match AArch64.wordShape n e with
  | some (.abs l a) | some (.pcRel l a) | some (.modified _ _ l a) => [(l, a == 0)]
  | some (.diff a b) => [(a, true), (b, true)]
  | some (.constant _) => []
  | none => (AArch64.constRefs e).map (·, false)

/-- The labels an item makes values of: an instruction's (`instrEsc`), and a data word's
(`wordEsc`) unless it is at a verified table slot (`slot`). -/
def itemEsc (slot : Bool) : Item → List (Kraken.Label × Bool)
  | .kraken (.instr i) => instrEsc i
  | .kraken (.word n e) => if slot then [] else wordEsc n e
  | _ => []

/-- A symbol defined here at a label escapes when it is global, weak or a function: its
address is then other code's to take. -/
def symEsc (s : Symbol) : List (Kraken.Label × Bool) :=
  match s.definition with
  | some (.atLabel ..) =>
    if s.binding != .local || s.type == .function then [(s.name, true)] else []
  | _ => []

/-- **An escaping reference** to `l`, `z` whether it is `l` itself (addend 0): an instruction's
(`instrEsc`) in any section, a data word's (`wordEsc`) at any position that is not a verified
table slot (`IsTableSlot`), a symbol's (`symEsc`), or a declared indirect branch target
(`Target.branchTargets`, which the caller declares that indirect branches reach). -/
def EscRef (t : Target) (p : Program) (l : Kraken.Label) (z : Bool) : Prop :=
  (∃ s ∈ p.sections, ∃ i, Item.kraken (.instr i) ∈ s.items ∧ (l, z) ∈ instrEsc i) ∨
  (∃ si s, p.sections[si]? = some s ∧ ∃ ii n e, s.items[ii]? = some (.kraken (.word n e)) ∧
    ¬ IsTableSlot t p (si, ii) ∧ (l, z) ∈ wordEsc n e) ∨
  (∃ sym ∈ p.symbols, (l, z) ∈ symEsc sym) ∨
  (l ∈ t.branchTargets ∧ z = true)

/-- The escaping references of the program, `S` the verified table slots (`mem_escList`). -/
def escList (t : Target) (S : Std.HashSet Layout.ItemPos) (p : Program) :
    List (Kraken.Label × Bool) :=
  (p.sections.zipIdx.flatMap fun (s, si) =>
    s.items.zipIdx.flatMap fun (it, ii) => itemEsc (S.contains (si, ii)) it) ++
  p.symbols.flatMap symEsc ++ t.branchTargets.map (·, true)

theorem mem_escList {t : Target} {p : Program} {S : Std.HashSet Layout.ItemPos}
    (hS : ∀ pos, S.contains pos = true ↔ IsTableSlot t p pos) {l : Kraken.Label} {z : Bool} :
    (l, z) ∈ escList t S p ↔ EscRef t p l z := by
  simp only [escList, EscRef, List.mem_append, List.mem_flatMap, Prod.exists,
    List.mem_zipIdx_iff_getElem?, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ((⟨s, si, hs, it, ii, hit, hm⟩ | h) | ⟨x, hx, rfl, rfl⟩)
    · rcases it with (i | _ | _ | ⟨n, e⟩) | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [itemEsc, List.not_mem_nil] at hm
      · exact .inl ⟨s, List.mem_of_getElem? hs, i, List.mem_of_getElem? hit, hm⟩
      · split at hm
        · cases hm
        · rename_i hn
          exact .inr (.inl ⟨si, s, hs, ii, n, e, hit, fun h => hn ((hS _).mpr h), hm⟩)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨hx, rfl⟩))
  · rintro (⟨s, hs, i, hi, hm⟩ | ⟨si, s, hs, ii, n, e, hit, hn, hm⟩ | h | ⟨hl, rfl⟩)
    · obtain ⟨si, hsi⟩ := List.mem_iff_getElem?.mp hs
      obtain ⟨ii, hii⟩ := List.mem_iff_getElem?.mp hi
      exact .inl (.inl ⟨s, si, hsi, _, ii, hii, hm⟩)
    · refine .inl (.inl ⟨s, si, hs, _, ii, hit, ?_⟩)
      have : S.contains (si, ii) = false := by
        cases h : S.contains (si, ii)
        · rfl
        · exact absurd ((hS _).mp h) hn
      simp only [itemEsc, this]
      exact hm
    · exact .inl (.inr h)
    · exact .inr ⟨l, hl, rfl, rfl⟩

/-- Data in a code section: raw bytes, a data word or nonzero zero fill. -/
def execData : Item → Bool
  | .kraken (.byteArray _) | .kraken (.word ..) => true
  | .zero n => n != 0
  | _ => false

/-- **The items up to a `br` end with an exact checked dispatch**: a declared bounds-checked
table's whole dispatch (`JumpTableDecl.dispatch`), item for item. -/
def DispatchEnd (t : Target) (L : List Item) : Prop :=
  ∃ d ∈ t.jumpTables, d.dflt.isSome = true ∧ d.dispatch.map some <:+ L.map Interface.itemDirective

/-- **A jump-table dispatch's `br`**, as `check` recognizes it (`Interface.dispatchSites`, at the
layout `check` uses): the `br` at `pos` and its four occupying predecessors in the assembled
section are `Jump.code` of some base and registers, declared or not. Items of no bytes, such as
comments, between them change nothing. -/
def IsSiteBr (p : Program) (pos : Layout.ItemPos) : Prop :=
  ∃ st ∈ Interface.dispatchSites (Interface.tableIndex p (Layout.finalLayout p)
    (Layout.relaxedAt (Layout.relaxFlags p))).occ, st.brPos = pos

/-- A `br x16` or `br x17`. -/
def veneerItem : Item → Bool
  | .kraken (.instr i) => isVeneerBr i
  | _ => false

/-- Whether the program has a `br x16` or `br x17`, the only `br`s whose dispatch sites matter. -/
def hasVeneerBr (p : Program) : Bool := p.sections.any fun s => s.items.any veneerItem

/-- The dispatch sites' `br` positions in the table index `ix`. -/
def sitesAt (ix : Interface.TableIndex) : List Layout.ItemPos :=
  (Interface.dispatchSites ix.occ).map (·.brPos)

/-- The dispatch sites' `br` positions (`IsSiteBr`, `mem_siteBrList`), computed only for a
program with a `br x16` or `br x17`. -/
def siteBrList (p : Program) : List Layout.ItemPos :=
  if hasVeneerBr p then
    sitesAt (Interface.tableIndex p (Layout.finalLayout p) (Layout.relaxedAt (Layout.relaxFlags p)))
  else []

theorem mem_siteBrList {p : Program} {si ii : Nat} {s : Section} {i : Instr}
    (hs : p.sections[si]? = some s) (hi : s.items[ii]? = some (.kraken (.instr i)))
    (hv : isVeneerBr i = true) : (si, ii) ∈ siteBrList p ↔ IsSiteBr p (si, ii) := by
  have hh : hasVeneerBr p = true := by
    simp only [hasVeneerBr, List.any_eq_true]
    exact ⟨s, List.mem_of_getElem? hs, _, List.mem_of_getElem? hi, hv⟩
  simp only [siteBrList, sitesAt, hh, ↓reduceIte, List.mem_map, IsSiteBr]

/-- A call: `bl` or `blr`, whose return address is the instruction after it. -/
def isCall : Instr → Bool
  | ⟨_, .BL _⟩ | ⟨_, .BLR _⟩ => true
  | _ => false

/-- **A declared dispatch holds no call** (`isCall`), so a return to the instruction after a
call never lands past its first instruction: with the dispatch's items exactly
`JumpTableDecl.dispatch` (`DispatchEnd`, `Interface.dispatchContiguous`), a call just before it
returns to its first instruction, where `Jump.checked_runs` starts. -/
theorem dispatch_noCall (d : JumpTableDecl) :
    ∀ i, Kraken.Directive.instr i ∈ d.dispatch → isCall i = false := by
  intro i hi
  simp only [JumpTableDecl.dispatch, List.mem_append] at hi
  rcases hi with hi | hi
  · split at hi
    · simp only [Jump.checkCode, Jump.bound, List.mem_append] at hi
      rcases hi with hi | hi
      · split at hi
        · simp only [Jump.cmpImm, Emit.ins, List.mem_singleton, Kraken.Directive.instr.injEq] at hi
          subst hi; rfl
        · simp only [List.mem_append, Frame.movInto, Jump.cmpReg, Emit.ins] at hi
          rcases hi with hi | hi
          · split at hi
            · cases hi
            · simp only [List.mem_cons, Kraken.Directive.instr.injEq, List.mem_map] at hi
              rcases hi with rfl | ⟨_, _, he⟩
              · rfl
              · cases he; rfl
          · simp only [List.mem_singleton, Kraken.Directive.instr.injEq] at hi
            subst hi; rfl
      · simp only [Jump.bhs, Emit.ins, List.mem_singleton, Kraken.Directive.instr.injEq] at hi
        subst hi; rfl
    · cases hi
  · simp only [Jump.code, Link.Seq.pageAddr, Jump.loadEntry, Jump.addBase, Jump.brDir, Emit.ins,
      List.mem_append, List.mem_cons, Kraken.Directive.instr.injEq, List.not_mem_nil,
      or_false] at hi
    rcases hi with (rfl | rfl) | rfl | rfl | rfl <;> rfl

/-! ## The specification -/

/-- **What `--bti` needs of a program** (see the module documentation), about its items. -/
structure BtiSpec (t : Target) (p : Program) : Prop where
  /-- Clause 1: every escaping code label has addend 0 and lands on an entry pad. -/
  entries : ∀ s ∈ p.sections, s.name.isCode = true → ∀ (ii : Nat) (l : Kraken.Label),
    s.items[ii]? = some (.kraken (.label l)) → ∀ z, EscRef t p l z →
      z = true ∧ landsOn isEntryPad (s.items.drop (ii + 1)) = true
  /-- Clause 2: every case of a declared bounds-checked table is defined in code, ... -/
  casesDefined : ∀ c ∈ checkedCases t,
    ∃ s ∈ p.sections, s.name.isCode = true ∧ Item.kraken (.label c) ∈ s.items
  /-- ... and every definition of it in code lands on a jump pad. -/
  casePads : ∀ s ∈ p.sections, s.name.isCode = true → ∀ (ii : Nat) (c : Kraken.Label),
    s.items[ii]? = some (.kraken (.label c)) → c ∈ checkedCases t →
      landsOn isJumpPad (s.items.drop (ii + 1)) = true
  /-- Clause 3: every `br` ends an exact checked dispatch, or goes through `x16`/`x17` and is no
  jump-table dispatch's `br` that `check` recognizes (`IsSiteBr`). -/
  brs : ∀ (si : Nat) (s : Section), p.sections[si]? = some s → s.name.isCode = true →
    ∀ (ii : Nat) (i : Instr), s.items[ii]? = some (.kraken (.instr i)) → isBr i = true →
      DispatchEnd t (s.items.take (ii + 1)) ∨ (isVeneerBr i = true ∧ ¬ IsSiteBr p (si, ii))
  /-- Clause 4: no data in code. -/
  noData : ∀ s ∈ p.sections, s.name.isCode = true → ∀ it ∈ s.items, execData it = false

/-! ## The check -/

/-- What the check looks up, built once: the escaping labels, those escaping with a nonzero
addend, the declared bounds-checked tables' cases, and their dispatches. -/
structure Ctx where
  esc : Std.HashSet Kraken.Label
  bad : Std.HashSet Kraken.Label
  cases : Std.HashSet Kraken.Label
  windows : List (List (Option Directive))
  sites : Std.HashSet Layout.ItemPos

/-- The declared bounds-checked tables' dispatches, as items' directives. -/
def dispatchWindows (t : Target) : List (List (Option Directive)) :=
  (t.jumpTables.filter (·.dflt.isSome)).map (·.dispatch.map some)

/-- **The verified slots and the dispatch sites, from one layout**: `tableSlotList` and
`siteBrList` (`scanLists_eq`), with the relaxation flags, the layout and the table index
computed once when either is needed, and not at all when neither is. -/
def scanLists (t : Target) (p : Program) : List Layout.ItemPos × List Layout.ItemPos :=
  let ds := t.jumpTables.filter (·.dflt.isSome)
  let v := hasVeneerBr p
  if ds.isEmpty && !v then ([], []) else
    let F := Layout.relaxFlags p
    let L := Layout.layoutWith p F
    let ix := Interface.tableIndex p L (Layout.relaxedAt F)
    (if ds.isEmpty then [] else slotsAt ds L ix, if v then sitesAt ix else [])

theorem scanLists_eq (t : Target) (p : Program) :
    scanLists t p = (tableSlotList t p, siteBrList p) := by
  unfold scanLists tableSlotList siteBrList
  cases he : (t.jumpTables.filter (·.dflt.isSome)).isEmpty
  · simp only [he, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Layout.finalLayout]
  · cases hv : hasVeneerBr p
    · simp only [he, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    · simp only [he, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Layout.finalLayout]

def Ctx.of (t : Target) (p : Program) : Ctx :=
  let sc := scanLists t p
  let S : Std.HashSet Layout.ItemPos := .ofList sc.1
  let e := escList t S p
  { esc := .ofList (e.map (·.1)), bad := .ofList ((e.filter (!·.2)).map (·.1)),
    cases := .ofList (checkedCases t), windows := dispatchWindows t,
    sites := .ofList sc.2 }

/-- Whether index `ii` of `a` ends one of the dispatches `ws`. -/
def windowEnds (ws : List (List (Option Directive))) (a : Array Item) (ii : Nat) : Bool :=
  ws.any fun w => decide (w.length ≤ ii + 1) &&
    decide ((a.extract (ii + 1 - w.length) (ii + 1)).toList.map Interface.itemDirective = w)

/-- The issues of the item `it` at index `ii` of the `si`-th section entry's items `a`, `nx` what
a label there lands on (`landing`). -/
def itemIssues (cx : Ctx) (a : Array Item) (nx : Option Item) (si ii : Nat) (it : Item) :
    List String :=
  match it with
  | .kraken (.label l) =>
    (if cx.esc.contains l && !padAt isEntryPad nx then
      [s!"the escaping code label {l} does not land on bti c, bti jc, paciasp or pacibsp \
        (its address is a value, which a blr or br x16/x17 may reach)"] else []) ++
    (if cx.bad.contains l then
      [s!"the code label {l} is referenced with a nonzero addend or in a compound expression \
        other than as a direct branch target: an address inside code is never a landing pad"]
     else []) ++
    (if cx.cases.contains l && !padAt isJumpPad nx then
      [s!"the jump-table case {l} does not land on bti j or bti jc"] else [])
  | .kraken (.instr i) =>
    if isBr i && !windowEnds cx.windows a ii then
      if !isVeneerBr i then
        ["a br through a register other than x16 or x17 that does not end an exact bounds-checked \
          dispatch of a declared table (Jump.checkedDecl): its target would need bti j"]
      else if cx.sites.contains (si, ii) then
        ["a br x16 or x17 that ends a jump-table dispatch without its bounds check \
          (declare it with Jump.checkedDecl): an out-of-range index would reach no case"]
      else []
    else []
  | it =>
    if execData it then ["data in a code section, which a branch could land on"] else []

/-- The issues of a section entry `s`, the `si`-th: none unless it is code. -/
def sectionIssues (cx : Ctx) (si : Nat) (s : Section) : List (Pos × String) :=
  if !s.name.isCode then [] else
    let a := s.items.toArray
    let nx := (landings s.items).toArray
    s.items.zipIdx.flatMap fun (it, ii) =>
      (itemIssues cx a (nx.getD (ii + 1) none) si ii it).map (Pos.item si ii, ·)

/-- The labels defined in code. -/
def codeLabels (p : Program) : List Kraken.Label :=
  (p.sections.filter (·.name.isCode)).flatMap fun s => s.items.filterMap fun
    | .kraken (.label l) => some l
    | _ => none

/-- **The BTI check** (`BtiSpec`): the issues of every code section entry (`sectionIssues`),
and every declared bounds-checked table's case not defined in code. Given the program's layout,
linear in the program but for the dispatch windows (each `br` is compared with each declared
dispatch): each entry's landings are computed once (`landings`), and the verified slots and
dispatch sites read once (`scanLists`). The layout itself is not counted: when a bounds-checked
table is declared or the program has a `br x16`/`br x17`, `scanLists` computes the final layout
once, whose relaxation fixpoint (`Layout.fixFlags`) may lay the program out again in each
round. -/
def btiIssues (t : Target) (p : Program) : List (Pos × String) :=
  let cx := Ctx.of t p
  let defined : Std.HashSet Kraken.Label := .ofList (codeLabels p)
  (p.sections.zipIdx.flatMap fun (s, si) => sectionIssues cx si s) ++
    (checkedCases t).filterMap fun c =>
      if defined.contains c then none
      else some (.section 0, s!"the jump-table case {c} is not defined in a code section")

/-! ## The check decides the specification -/

theorem contains_ofList_iff {l : List Kraken.Label} {x : Kraken.Label} :
    (Std.HashSet.ofList l).contains x = true ↔ x ∈ l := by
  rw [Std.HashSet.contains_ofList, List.contains_iff_mem]

theorem mem_codeLabels {p : Program} {l : Kraken.Label} :
    l ∈ codeLabels p ↔
      ∃ s ∈ p.sections, s.name.isCode = true ∧ Item.kraken (.label l) ∈ s.items := by
  simp only [codeLabels, List.mem_flatMap, List.mem_filter, List.mem_filterMap]
  constructor
  · rintro ⟨s, ⟨hs, hc⟩, it, hit, he⟩
    refine ⟨s, hs, hc, ?_⟩
    rcases it with (_ | l' | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> simp at he
    exact he ▸ hit
  · rintro ⟨s, hs, hc, hit⟩
    exact ⟨s, ⟨hs, hc⟩, _, hit, rfl⟩

/-- **The window check is the suffix relation**, at an index of the array. -/
theorem windowEnds_iff (ws : List (List (Option Directive))) (l : List Item) {ii : Nat}
    (hii : ii < l.length) :
    windowEnds ws l.toArray ii = true ↔
      ∃ w ∈ ws, w <:+ (l.take (ii + 1)).map Interface.itemDirective := by
  simp only [windowEnds, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  have hlen : ((l.take (ii + 1)).map Interface.itemDirective).length = ii + 1 := by
    simp; omega
  rw [List.suffix_iff_eq_drop, hlen, Array.toList_extract, ← List.map_drop, List.drop_take,
    List.toList_toArray]
  constructor
  · rintro ⟨_, h⟩
    exact h.symm
  · intro h
    have hl : w.length ≤ ii + 1 := by
      have := congrArg List.length h
      simp at this; omega
    exact ⟨hl, h.symm⟩

theorem mem_dispatchWindows {t : Target} {w : List (Option Directive)} :
    w ∈ dispatchWindows t ↔ ∃ d ∈ t.jumpTables, d.dflt.isSome = true ∧ d.dispatch.map some = w := by
  simp [dispatchWindows, List.mem_map, List.mem_filter, and_assoc]

theorem mem_checkedCases {t : Target} {c : Kraken.Label} :
    c ∈ checkedCases t ↔ ∃ d ∈ t.jumpTables, d.dflt.isSome = true ∧ c ∈ d.cases := by
  simp only [checkedCases, List.mem_flatMap]
  refine exists_congr fun d => and_congr_right fun _ => ?_
  split <;> simp_all

theorem slots_contains (t : Target) (p : Program) (pos : Layout.ItemPos) :
    (Std.HashSet.ofList (tableSlotList t p)).contains pos = true ↔ IsTableSlot t p pos := by
  rw [Std.HashSet.contains_ofList, List.contains_iff_mem, mem_tableSlotList]

theorem esc_contains {t : Target} {p : Program} {l : Kraken.Label} :
    (Ctx.of t p).esc.contains l = true ↔ ∃ z, EscRef t p l z := by
  simp only [Ctx.of, scanLists_eq, contains_ofList_iff, List.mem_map]
  constructor
  · rintro ⟨⟨l', z⟩, h, rfl⟩; exact ⟨z, (mem_escList (slots_contains t p)).mp h⟩
  · rintro ⟨z, h⟩; exact ⟨_, (mem_escList (slots_contains t p)).mpr h, rfl⟩

theorem bad_contains {t : Target} {p : Program} {l : Kraken.Label} :
    (Ctx.of t p).bad.contains l = true ↔ EscRef t p l false := by
  simp only [Ctx.of, scanLists_eq, contains_ofList_iff, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨l', z⟩, ⟨h, hz⟩, rfl⟩
    cases z
    · exact (mem_escList (slots_contains t p)).mp h
    · simp at hz
  · intro h; exact ⟨_, ⟨(mem_escList (slots_contains t p)).mpr h, rfl⟩, rfl⟩

theorem cases_contains {t : Target} {p : Program} {l : Kraken.Label} :
    (Ctx.of t p).cases.contains l = true ↔ l ∈ checkedCases t := by
  simp only [Ctx.of, contains_ofList_iff]

/-- **What the check asks of one item** of a code entry's items `items`, at index `ii`: clauses
1–4 of `BtiSpec` for it. -/
def ItemOk (t : Target) (p : Program) (si : Nat) (items : List Item) (ii : Nat) (it : Item) :
    Prop :=
  (∀ l, it = .kraken (.label l) →
    (∀ z, EscRef t p l z → z = true ∧ landsOn isEntryPad (items.drop (ii + 1)) = true) ∧
    (l ∈ checkedCases t → landsOn isJumpPad (items.drop (ii + 1)) = true)) ∧
  (∀ i, it = .kraken (.instr i) → isBr i = true →
    DispatchEnd t (items.take (ii + 1)) ∨ (isVeneerBr i = true ∧ ¬ IsSiteBr p (si, ii))) ∧
  execData it = false

theorem sites_contains {t : Target} {p : Program} {pos : Layout.ItemPos} :
    (Ctx.of t p).sites.contains pos = true ↔ pos ∈ siteBrList p := by
  simp only [Ctx.of, scanLists_eq]
  rw [Std.HashSet.contains_ofList, List.contains_iff_mem]

theorem itemIssues_eq_nil_iff (t : Target) (p : Program) (si : Nat) (items : List Item)
    {ii : Nat} {it : Item} (hit : items[ii]? = some it)
    (hsite : ∀ i, it = .kraken (.instr i) → isVeneerBr i = true →
      ((Ctx.of t p).sites.contains (si, ii) = true ↔ IsSiteBr p (si, ii))) :
    itemIssues (Ctx.of t p) items.toArray (landing (items.drop (ii + 1))) si ii it = [] ↔
      ItemOk t p si items ii it := by
  have hii : ii < items.length := (List.getElem?_eq_some_iff.mp hit).1
  have hW : windowEnds (Ctx.of t p).windows items.toArray ii = true ↔
      DispatchEnd t (items.take (ii + 1)) := by
    rw [windowEnds_iff _ _ hii]
    constructor
    · rintro ⟨w, hw, hsuf⟩
      obtain ⟨d, hd, hdf, rfl⟩ := mem_dispatchWindows.mp hw
      exact ⟨d, hd, hdf, hsuf⟩
    · rintro ⟨d, hd, hdf, hsuf⟩
      exact ⟨_, mem_dispatchWindows.mpr ⟨d, hd, hdf, rfl⟩, hsuf⟩
  rcases it with (i | l | b | ⟨n, e⟩) | n | _ | _ | _ | _ | _ | _
  · simp only [itemIssues, ItemOk, reduceCtorEq, false_implies, implies_true, Item.kraken.injEq,
      Kraken.Directive.instr.injEq, forall_eq', execData, true_and, and_true]
    rw [← hW]
    by_cases hv : isVeneerBr i = true
    · rw [← hsite i rfl hv]
      cases isBr i <;> cases windowEnds (Ctx.of t p).windows items.toArray ii <;>
        cases (Ctx.of t p).sites.contains (si, ii) <;> simp [hv]
    · simp only [Bool.not_eq_true] at hv
      cases isBr i <;> cases windowEnds (Ctx.of t p).windows items.toArray ii <;> simp [hv]
  · simp only [itemIssues, ItemOk, reduceCtorEq, false_implies, implies_true, Item.kraken.injEq,
      Kraken.Directive.label.injEq, forall_eq', execData, and_true, List.append_eq_nil_iff,
      landsOn_eq]
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false, Bool.and_eq_true, Bool.not_eq_true',
      not_and, Bool.not_eq_false, esc_contains, bad_contains, cases_contains]
    constructor
    · rintro ⟨⟨he, hb⟩, hc⟩
      refine ⟨fun z hz => ⟨?_, he ⟨z, hz⟩⟩, hc⟩
      cases z
      · exact absurd hz hb
      · rfl
    · rintro ⟨he, hc⟩
      refine ⟨⟨fun ⟨z, hz⟩ => (he z hz).2, fun hz => ?_⟩, hc⟩
      simpa using (he false hz).1
  all_goals simp [itemIssues, ItemOk, execData]

/-- The issues of one code entry vanish exactly when every item is `ItemOk`. -/
theorem sectionIssues_eq_nil_iff (t : Target) (p : Program) (si : Nat) (s : Section)
    (hsi : p.sections[si]? = some s) (hc : s.name.isCode = true) :
    sectionIssues (Ctx.of t p) si s = [] ↔
      ∀ (ii : Nat) (it : Item), s.items[ii]? = some it → ItemOk t p si s.items ii it := by
  simp only [sectionIssues, hc, Bool.not_true, Bool.false_eq_true, ite_false,
    List.flatMap_eq_nil_iff, List.map_eq_nil_iff, Prod.forall, List.mem_zipIdx_iff_getElem?]
  have hnx : ∀ {ii it}, s.items[ii]? = some it →
      (landings s.items).toArray.getD (ii + 1) none = landing (s.items.drop (ii + 1)) := by
    intro ii it hit
    have hii : ii < s.items.length := (List.getElem?_eq_some_iff.mp hit).1
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      getElem?_landings _ _ (by omega)]
    rfl
  have hsite : ∀ {ii it}, s.items[ii]? = some it → ∀ i, it = .kraken (.instr i) →
      isVeneerBr i = true →
      ((Ctx.of t p).sites.contains (si, ii) = true ↔ IsSiteBr p (si, ii)) := by
    intro ii it hit i hi hv
    subst hi
    rw [sites_contains]
    exact mem_siteBrList hsi hit hv
  constructor
  · intro h ii it hit
    exact (itemIssues_eq_nil_iff t p si s.items hit (hsite hit)).mp (hnx hit ▸ h it ii hit)
  · intro h it ii hit
    exact hnx hit ▸ (itemIssues_eq_nil_iff t p si s.items hit (hsite hit)).mpr (h ii it hit)

/-- `BtiSpec`'s clauses 1, 2 (the pads), 3 and 4 for one code entry are `ItemOk` at each item. -/
theorem itemOk_iff (t : Target) (p : Program) (si : Nat) (s : Section) :
    (∀ (ii : Nat) (it : Item), s.items[ii]? = some it → ItemOk t p si s.items ii it) ↔
      (∀ (ii : Nat) (l : Kraken.Label), s.items[ii]? = some (.kraken (.label l)) →
        ∀ z, EscRef t p l z → z = true ∧ landsOn isEntryPad (s.items.drop (ii + 1)) = true) ∧
      (∀ (ii : Nat) (c : Kraken.Label), s.items[ii]? = some (.kraken (.label c)) →
        c ∈ checkedCases t → landsOn isJumpPad (s.items.drop (ii + 1)) = true) ∧
      (∀ (ii : Nat) (i : Instr), s.items[ii]? = some (.kraken (.instr i)) → isBr i = true →
        DispatchEnd t (s.items.take (ii + 1)) ∨ (isVeneerBr i = true ∧ ¬ IsSiteBr p (si, ii))) ∧
      (∀ it ∈ s.items, execData it = false) := by
  constructor
  · intro h
    refine ⟨fun ii l hl => ((h ii _ hl).1 l rfl).1, fun ii c hl => ((h ii _ hl).1 c rfl).2,
      fun ii i hi => (h ii _ hi).2.1 i rfl, fun it hit => ?_⟩
    obtain ⟨ii, hii⟩ := List.mem_iff_getElem?.mp hit
    exact (h ii it hii).2.2
  · rintro ⟨he, hc, hb, hd⟩ ii it hit
    refine ⟨fun l hl => ?_, fun i hi => ?_, hd it (List.mem_of_getElem? hit)⟩
    · subst hl; exact ⟨he ii l hit, hc ii l hit⟩
    · subst hi; exact hb ii i hit

/-- **`btiIssues` decides `BtiSpec`**: it reports nothing exactly when the program satisfies the
specification. -/
theorem btiIssues_eq_nil_iff (t : Target) (p : Program) : btiIssues t p = [] ↔ BtiSpec t p := by
  simp only [btiIssues, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, Prod.forall,
    List.filterMap_eq_nil_iff, List.mem_zipIdx_iff_getElem?]
  have hdef : ∀ c, (if (Std.HashSet.ofList (codeLabels p)).contains c = true then
      (none : Option (Pos × String)) else some (.section 0, s!"the jump-table case {c} is not \
        defined in a code section")) = none ↔
      ∃ s ∈ p.sections, s.name.isCode = true ∧ Item.kraken (.label c) ∈ s.items := by
    intro c
    rw [← mem_codeLabels, ← contains_ofList_iff]
    split <;> simp_all
  constructor
  · rintro ⟨hs, hd⟩
    have hk := fun (si : Nat) (s : Section) (hsi : p.sections[si]? = some s)
      (hc : s.name.isCode = true) => (itemOk_iff t p si s).mp
        ((sectionIssues_eq_nil_iff t p si s hsi hc).mp (hs s si hsi))
    refine ⟨fun s hs' hc => ?_, fun c hc => (hdef c).mp (hd c hc), fun s hs' hc => ?_,
      fun si s hsi hc => (hk si s hsi hc).2.2.1, fun s hs' hc => ?_⟩ <;>
    obtain ⟨si, hsi⟩ := List.mem_iff_getElem?.mp hs'
    · exact (hk si s hsi hc).1
    · exact (hk si s hsi hc).2.1
    · exact (hk si s hsi hc).2.2.2
  · intro h
    refine ⟨fun s si hsi => ?_, fun c hc => (hdef c).mpr (h.casesDefined c hc)⟩
    have hs' : s ∈ p.sections := List.mem_of_getElem? hsi
    by_cases hc : s.name.isCode = true
    · exact (sectionIssues_eq_nil_iff t p si s hsi hc).mpr ((itemOk_iff t p si s).mpr
        ⟨h.entries s hs' hc, h.casePads s hs' hc, h.brs si s hsi hc, h.noData s hs' hc⟩)
    · simp [sectionIssues, hc]

/-- **The BTI check is sound**: a program it reports nothing for satisfies `BtiSpec`. -/
theorem btiIssues_sound {t : Target} {p : Program} (h : btiIssues t p = []) : BtiSpec t p :=
  (btiIssues_eq_nil_iff t p).mp h

/-! ## What `check` establishes of the cases -/

theorem mem_dedupLabels_foldl : ∀ (ls : List Kraken.Label) (seen : Std.HashSet Kraken.Label)
    (out : List Kraken.Label), (∀ x, seen.contains x = true → x ∈ out) → ∀ x, x ∈ out ∨ x ∈ ls →
    x ∈ (ls.foldl (fun (st : Std.HashSet Kraken.Label × List Kraken.Label) l =>
      if st.1.contains l then st else (st.1.insert l, l :: st.2)) (seen, out)).2
  | [], _, _, _, x, hx => by simpa using hx
  | l :: ls, seen, out, hinv, x, hx => by
    rw [List.foldl_cons]
    by_cases hl : seen.contains l = true
    · simp only [hl, ↓reduceIte]
      refine mem_dedupLabels_foldl ls seen out hinv x ?_
      rcases hx with hx | hx
      · exact .inl hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl (hinv _ hl)
        · exact .inr hx
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]
      refine mem_dedupLabels_foldl ls (seen.insert l) (l :: out) (fun y hy => ?_) x ?_
      · rw [Std.HashSet.contains_insert] at hy
        rcases Bool.or_eq_true_iff.mp hy with hy | hy
        · exact List.mem_cons.mpr (.inl (beq_iff_eq.mp hy).symm)
        · exact List.mem_cons_of_mem _ (hinv y hy)
      · rcases hx with hx | hx
        · exact .inl (List.mem_cons_of_mem _ hx)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact .inl List.mem_cons_self
          · exact .inr hx

theorem mem_dedupLabels {ls : List Kraken.Label} {x : Kraken.Label} (h : x ∈ ls) :
    x ∈ dedupLabels ls := by
  unfold dedupLabels
  rw [List.mem_reverse]
  exact mem_dedupLabels_foldl ls {} [] (fun y hy => by simp at hy) x (.inr h)

theorem labelNext_foldl {α : Type} (N : Std.HashMap Layout.ItemPos (Option α))
    {l : Kraken.Label} {pos : Layout.ItemPos} {it : α} :
    ∀ (L : List (Kraken.Label × Bool × Layout.ItemPos))
      (m : Std.HashMap Kraken.Label (Layout.ItemPos × Option α)),
    (L.foldl (fun m (e : Kraken.Label × Bool × Layout.ItemPos) =>
      if m.contains e.1 = true then m else
        m.insert e.1 (e.2.2, if e.2.1 = true then N.getD e.2.2 none else none)) m)[l]? =
      some (pos, some it) →
    m[l]? = some (pos, some it) ∨ ∃ pos', (l, true, pos') ∈ L
  | [], m, h => .inl h
  | (l', code, p') :: L, m, h => by
    rw [List.foldl_cons] at h
    rcases labelNext_foldl N L _ h with h | ⟨q, hq⟩
    · by_cases hc : m.contains l' = true
      · rw [ite_eq_left hc] at h
        exact .inl h
      · rw [ite_eq_right hc, Std.HashMap.getElem?_insert] at h
        by_cases he : l' = l
        · subst he
          cases code
          · simp at h
          · exact .inr ⟨p', List.mem_cons_self⟩
        · rw [ite_eq_right (by simpa using he)] at h
          exact .inl h
    · exact .inr ⟨q, List.mem_cons_of_mem _ hq⟩

/-- **A label whose next item `labelNext` records is defined in code**: in a section entry that is
allocated code. -/
theorem labelNext_code {p : Program} {l : Kraken.Label} {pos : Layout.ItemPos} {it : Item}
    (h : p.labelNext[l]? = some (pos, some it)) :
    ∃ s ∈ p.sections, s.name.isCode = true ∧ Item.kraken (.label l) ∈ s.items := by
  unfold Program.labelNext at h
  rcases labelNext_foldl _ _ {} h with h | ⟨q, hq⟩
  · simp at h
  · simp only [List.mem_flatMap, List.mem_filterMap] at hq
    obtain ⟨⟨s, si⟩, hs, ⟨it', ii⟩, hit, he⟩ := hq
    rcases it' with (_ | l' | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> simp at he
    obtain ⟨rfl, hc, -⟩ := he
    exact ⟨s, List.fst_mem_of_mem_zipIdx hs, hc.1,
      List.fst_mem_of_mem_zipIdx hit⟩

/-- **`check`'s branch-target check gives the cases what the BTI proofs ask**: every case of a
declared bounds-checked table is defined in code, and has no prefix the frame code reserves
(`Interface.branchTargetErrors`; a `CheckedProgram` has none, `CheckedProgram.tables_ok`). -/
theorem cases_of_branchTargetErrors {t : Target} {p : Program} {N : Interface.Names}
    (h : Interface.branchTargetErrors t p N = []) :
    ∀ c ∈ checkedCases t, (∃ s ∈ p.sections, s.name.isCode = true ∧
      Item.kraken (.label c) ∈ s.items) ∧ Frame.isProbeName c = false ∧ Frame.isOkName c = false := by
  intro c hc
  obtain ⟨d, hd, -, hcd⟩ := mem_checkedCases.mp hc
  have hts : c ∈ dedupLabels (t.branchTargets ++
      t.jumpTables.flatMap fun d => d.cases ++ d.dflt.toList) :=
    mem_dedupLabels (List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, hd, by simp [hcd]⟩))
  unfold Interface.branchTargetErrors at h
  simp only at h
  split at h
  · rename_i he
    rw [List.isEmpty_iff] at he
    rw [he] at hts
    cases hts
  · have hn := List.filterMap_eq_nil_iff.mp h c hts
    split at hn
    · cases hn
    · rename_i hr
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hr
      refine ⟨?_, hr⟩
      split at hn
      · cases hn
      · rename_i si ii nx hidx
        cases nx with
        | none => simp at hn
        | some it => exact labelNext_code hidx

end AArch64Asm.Bti
