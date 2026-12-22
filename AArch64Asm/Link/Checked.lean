/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Interface
public import AArch64Asm.Layout.Facts
public import AArch64Asm.Link.Image

/-!
# The link unit of a checked section entry

`Link/Image.lean` proves the TLS theorems on the decoded unit of any symbolic unit `P` with a
well-formed AArch64 layout. This file builds `P` from a checked program, so those premises are
proved too:

* `sectionUnit p si s`: entry `si` of the program (`s`) as Kraken directives, one per item, so
  item indices are directive indices. Kraken items stay; `.zero n` becomes `n` zero bytes and an
  `.align` its padding at the final layout's offset (as zero bytes, whatever its fill: only the
  size matters to the theorems, which run instructions); the items that occupy no bytes
  (`.loc`, `.cfi`, `.comment`, `.comm`) become empty byte arrays.
* `sectionWF c si s hs base`: its layout, from where the entry starts in a section name placed
  at `base` (`entryOffset`, the size its section name has after the entries before it, so an
  empty entry starts where it is too), with 4-byte instructions. Each directive has its item's
  size (`size_unit`), so directive `k` is at the entry's offset `k` (`addrOf_unit`). It is well
  formed: its size is at most its section name's, which the checker bounds below `2 ^ 64`
  (`sizeErrors`), and its labels are distinct (`Program.label_unique`, from the checker's
  `duplicateLabel`).
* `CheckedProgram.label_at`: a label of a checked program is at its defining item's section
  name and offset (the checker makes it the only definition).
* `a64_unit`: the layout is AArch64's (`A64Layout`) when `base` is a multiple of 4: the checker
  puts every instruction at a word offset (`layoutErrors`).
* `packUnit`, `packWF`, `a64_pack`: **the entry's code**, its unit without the directives that
  emit no bytes (labels and the empty byte arrays), at the same addresses. `pack_access`: an
  access located by address (`AccessAt`: word `j` is an item at offset `off + 4 * j`) is at
  consecutive indices of it, whatever items that emit no bytes (a `.comment`, a label, …) lie
  between its instructions.
* `address_linked_correct_checked` and `generalDynamic_linked_runs_checked`: the TLS theorems
  on `decoded S (packUnit c.program si s)`, for an access located by address among the entry's
  items. What remains a premise is the range of each fixup at its address (`SitesOk`: `ld`'s
  check, as in `CheckedProgram.relocs_ok`), the multiple-of-4 base (the link's placement, which
  `LinkModel.Placed` gives for a section holding an instruction), and the run-time premises.
  `tls_imageMatch_checked`: the modelled image matches the decoded unit (`ImageMatch`) at every
  base.
* `address_linked_correct_agree` and `generalDynamic_linked_runs_agree`: the ELF-facing forms,
  on any unit `W` run from a linked image `img` (with its own directives, related to the access
  by address), with the premise that `img`'s words at the
  access are the modelled image's (**linked-word agreement**, `hagree`; `imageMatch_agree`).

**Scope.** The `_checked` theorems are about the modelled link (`LinkModel`), unrelaxed; they
do not say that GNU `ld`'s output holds the sequence. `ld` can rewrite it (docs/ASM-aarch64.md,
"Thread-local access"; for example, `ld -shared` turns a descriptor's `add` and `blr` into `nop`s
beside another input's initial-exec access to the same name, even with `--no-relax`). Agreement
of the model with `ld`'s output is the separate boundary that `Link/Image.lean` describes
("Scope"), and the `_agree` theorems take it as their premise.
-/

@[expose] public section

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Link

namespace AArch64Asm.Link

/-- `n` zero bytes. -/
def zeroBytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

theorem size_zeroBytes (n : Nat) : (zeroBytes n).size = n := by
  simp [zeroBytes, ByteArray.size]

/-- Item `ii` of entry `si` as a Kraken directive at the layout `L`, of the item's size there. -/
def unitDirective (L : Layout.Layout) (si : Nat) : Item × Nat → Directive
  | (.kraken d, _) => d
  | (.zero n, _) => .byteArray (zeroBytes n)
  | (.align k _, ii) =>
    .byteArray (zeroBytes (Layout.padding (Layout.alignBytes k) (L.offset (si, ii))))
  | _ => .byteArray (zeroBytes 0)

/-- Entry `si` of `p`, which is `s`, as a link unit: one directive per item. -/
def sectionUnit (p : Program) (si : Nat) (s : Section) : Code :=
  s.items.zipIdx.map (unitDirective (Layout.finalLayout p) si)

theorem length_sectionUnit (p : Program) (si : Nat) (s : Section) :
    (sectionUnit p si s).length = s.items.length := by
  simp [sectionUnit]

theorem getElem?_sectionUnit (p : Program) (si : Nat) (s : Section) (k : Nat) :
    (sectionUnit p si s)[k]? =
      s.items[k]?.map fun it => unitDirective (Layout.finalLayout p) si (it, k) := by
  simp [sectionUnit, List.getElem?_zipIdx, Function.comp_def]

/-- Where the entry has a Kraken item, the unit has it. -/
theorem sectionUnit_kraken {p : Program} {si : Nat} {s : Section} {k : Nat} {d : Directive}
    (h : s.items[k]? = some (.kraken d)) : (sectionUnit p si s)[k]? = some d := by
  rw [getElem?_sectionUnit, h]; rfl

/-- A label of the unit is a label item of the entry. -/
theorem unitDirective_label {L : Layout.Layout} {si : Nat} {it : Item} {k : Nat}
    {l : Kraken.Label} (h : unitDirective L si (it, k) = .label l) : it = .kraken (.label l) := by
  cases it <;> simp_all [unitDirective]

/-- An instruction of the unit is an instruction item of the entry. -/
theorem unitDirective_instr {L : Layout.Layout} {si : Nat} {it : Item} {k : Nat} {i : Instr}
    (h : unitDirective L si (it, k) = .instr i) : it = .kraken (.instr i) := by
  cases it <;> simp_all [unitDirective]

/-- **A checked program's label is where it is defined**: label `lb`, defined by item `ii` of
entry `si`, is at that entry's section name and that item's offset in the layout `check` used.
`Layout.labels_of_fresh`, with its freshness premise from the checker (`Program.label_unique`). -/
theorem _root_.AArch64Asm.CheckedProgram.label_at (c : CheckedProgram) {si ii : Nat}
    {s : Section} {lb : Kraken.Label} (hs : c.program.sections[si]? = some s)
    (hii : s.items[ii]? = some (.kraken (.label lb))) :
    (Layout.finalLayout c.program).labels[lb]? =
      some (s.name.name, (Layout.finalLayout c.program).offset (si, ii)) := by
  rw [c.finalLayout_eq]
  exact Layout.labels_of_fresh c.program _ hs hii
    fun _ _ _ hs' hii' => Program.label_unique c.wellFormed hs hii hs' hii'

/-- **Where entry `si` (which is `s`) starts** in its section name, in the final layout: the
size its section name has after the entries before it (`Layout.entryStart`). Its first item is
there (`offset_zero_unit`), and an empty entry is there too, occupying no bytes. -/
def entryOffset (p : Program) (si : Nat) (s : Section) : Nat :=
  Layout.entryStart p (Layout.relaxedAt (Layout.relaxFlags p)) si s.name.name

/-- A nonempty entry's first item is at its start. -/
theorem offset_zero_unit {p : Program} {si : Nat} {s : Section} {it : Item}
    (hs : p.sections[si]? = some s) (h0 : s.items[0]? = some it) :
    (Layout.finalLayout p).offset (si, 0) = entryOffset p si s :=
  Layout.offset_zero p _ hs h0

/-! ## Packing: the directives that emit bytes -/

section Pack

/-- A directive's size when instructions are 4 bytes. -/
def size4 : Directive → Nat
  | .instr _ => 4
  | .label _ => 0
  | .byteArray a => a.size
  | .word n _ => n

/-- The size of the first `k` directives of `P`, with 4-byte instructions. -/
def sizeTo (P : Code) (k : Nat) : Nat := ((P.take k).map size4).sum

/-- `P` without the directives that emit no bytes (labels and empty byte arrays). -/
def pack (P : Code) : Code := P.filter fun d => size4 d != 0

theorem size_of_four (P : Code) [l : Layout P] (h4 : ∀ k, l.instrSize k = 4) (k : Nat) :
    l.size k = (P[k]?.map size4).getD 0 := by
  unfold Kraken.Layout.size
  split <;> rename_i h <;> simp [h, size4, h4]

theorem map_size_of_four (P : Code) [l : Layout P] (h4 : ∀ k, l.instrSize k = 4) :
    P.toExecutable.program.map (·.size) = P.map size4 := by
  apply List.ext_getElem?; intro i
  simp only [Kraken.Layout.apply, List.getElem?_map, List.getElem?_mapIdx]
  cases h : P[i]? with
  | none => simp
  | some d => simp [size_of_four P h4, h]

/-- With 4-byte instructions, the layout's offsets are `sizeTo`'s. -/
theorem sizeBefore_of_four (P : Code) [l : Layout P] (h4 : ∀ k, l.instrSize k = 4) (k : Nat) :
    P.toExecutable.sizeBefore k = sizeTo P k := by
  rw [Kraken.Executable.sizeBefore, List.map_take, map_size_of_four P h4, ← List.map_take]
  rfl

theorem programSize_of_four (P : Code) [l : Layout P] (h4 : ∀ k, l.instrSize k = 4) :
    Kraken.Program.size P = (P.map size4).sum := by
  rw [← Kraken.Program.map_size_toExecutable_eq, map_size_of_four P h4]

theorem sum_pack (l : Code) : ((pack l).map size4).sum = (l.map size4).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [pack] at ih ⊢
    rw [List.filter_cons]
    by_cases h : size4 a = 0 <;> simp [h, ih]

theorem pack_append (a b : Code) : pack (a ++ b) = pack a ++ pack b := List.filter_append ..

theorem pack_eq_nil : ∀ {l : Code}, (l.map size4).sum = 0 → pack l = []
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons] at h
    have h1 : size4 a = 0 := by omega
    have h2 := pack_eq_nil (l := l) (by omega)
    simp only [pack] at h2
    simp [pack, h1, h2]

theorem sizeTo_mono (P : Code) {j k : Nat} (h : j ≤ k) : sizeTo P j ≤ sizeTo P k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [sizeTo, List.take_add]

/-- `P` around a directive that emits bytes. -/
theorem pack_split {P : Code} {k : Nat} {d : Directive} (hk : P[k]? = some d)
    (hd : size4 d ≠ 0) : pack P = pack (P.take k) ++ d :: pack (P.drop (k + 1)) := by
  have hlt : k < P.length := (List.getElem?_eq_some_iff.mp hk).1
  have hget : P[k] = d := (List.getElem?_eq_some_iff.mp hk).2
  conv => lhs; rw [← List.take_append_drop k P, List.drop_eq_getElem_cons hlt, hget]
  simp [pack, List.filter_append, hd]

/-- A directive that emits bytes is in the packed unit, after the packed directives before
it. -/
theorem pack_get {P : Code} {k : Nat} {d : Directive} (hk : P[k]? = some d)
    (hd : size4 d ≠ 0) : (pack P)[(pack (P.take k)).length]? = some d := by
  rw [pack_split hk hd]; simp

/-- It is at the same offset there. -/
theorem sizeTo_pack {P : Code} {k : Nat} {d : Directive} (hk : P[k]? = some d)
    (hd : size4 d ≠ 0) : sizeTo (pack P) (pack (P.take k)).length = sizeTo P k := by
  rw [sizeTo, pack_split hk hd, List.take_left' rfl, sum_pack]; rfl

/-- **Consecutive words stay consecutive**: a 4-byte directive at `k`, and one at `k'` 4 bytes
further, are consecutive in the packed unit (whatever emits no bytes between them is dropped). -/
theorem pack_succ {P : Code} {k k' : Nat} {d : Directive} (hk : P[k]? = some d)
    (hd : size4 d = 4) (hs : sizeTo P k' = sizeTo P k + 4) :
    (pack (P.take k')).length = (pack (P.take k)).length + 1 := by
  have hkk : k + 1 ≤ k' := by
    rcases Nat.lt_or_ge k k' with h | h
    · exact h
    · have := sizeTo_mono P h; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkk
  have hsplit : P.take (k + 1 + m) = P.take k ++ [d] ++ (P.drop (k + 1)).take m := by
    rw [List.take_add, List.take_add_one, hk]; rfl
  have hs' : sizeTo P (k + 1 + m) =
      sizeTo P k + 4 + (((P.drop (k + 1)).take m).map size4).sum := by
    simp only [sizeTo]; rw [hsplit]; simp [hd]; omega
  have hz : pack ((P.drop (k + 1)).take m) = [] := pack_eq_nil (by omega)
  rw [hsplit, pack_append, pack_append, hz]
  simp [pack, hd]

/-- **Every packed directive comes from one of `P`'s**, after the packed directives before
it. -/
theorem pack_index : ∀ (P : Code) (c : Nat) (d : Directive), (pack P)[c]? = some d →
    ∃ k, P[k]? = some d ∧ size4 d ≠ 0 ∧ (pack (P.take k)).length = c
  | [], _, _, h => by simp [pack] at h
  | a :: l, c, d, h => by
    by_cases ha : size4 a = 0
    · have h' : (pack l)[c]? = some d := by simpa [pack, List.filter_cons, ha] using h
      obtain ⟨k, hk, hd, hl⟩ := pack_index l c d h'
      exact ⟨k + 1, by simpa using hk, hd, by simpa [pack, List.filter_cons, ha] using hl⟩
    · cases c with
      | zero =>
        have : a = d := by simpa [pack, List.filter_cons, ha] using h
        subst this
        exact ⟨0, rfl, ha, by simp [pack]⟩
      | succ c =>
        have h' : (pack l)[c]? = some d := by simpa [pack, List.filter_cons, ha] using h
        obtain ⟨k, hk, hd, hl⟩ := pack_index l c d h'
        exact ⟨k + 1, by simpa using hk, hd, by simpa [pack, List.filter_cons, ha] using hl⟩

/-- **An access located by address is consecutive in the packed unit**: code `cd` of
instructions, each at some directive of `P` at offset `n0 + 4 * j`, is at consecutive indices of
`pack P`, at the same offsets. -/
theorem pack_consec (P cd : Code) (n0 : Nat)
    (hins : ∀ j (hj : j < cd.length), size4 cd[j] = 4)
    (hc : ∀ j (hj : j < cd.length), ∃ k, P[k]? = some cd[j] ∧ sizeTo P k = n0 + 4 * j) :
    ∃ q, ∀ j (hj : j < cd.length),
      (pack P)[q + j]? = some cd[j] ∧ sizeTo (pack P) (q + j) = n0 + 4 * j := by
  by_cases hpos : 0 < cd.length
  · let ix : Nat → Nat := fun j => if h : j < cd.length then Classical.choose (hc j h) else 0
    have hix : ∀ j (hj : j < cd.length), P[ix j]? = some cd[j] ∧ sizeTo P (ix j) = n0 + 4 * j :=
      fun j hj => by simp only [ix, hj, dite_true]; exact Classical.choose_spec (hc j hj)
    refine ⟨(pack (P.take (ix 0))).length, ?_⟩
    have hlen : ∀ j (hj : j < cd.length),
        (pack (P.take (ix j))).length = (pack (P.take (ix 0))).length + j := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        rw [pack_succ (hix j (by omega)).1 (hins j (by omega))
          (by rw [(hix _ hj).2, (hix j (by omega)).2]; omega), ih (by omega)]
        omega
    intro j hj
    have hd : size4 cd[j] ≠ 0 := by rw [hins j hj]; decide
    rw [← hlen j hj]
    exact ⟨pack_get (hix j hj).1 hd, by rw [sizeTo_pack (hix j hj).1 hd, (hix j hj).2]⟩
  · exact ⟨0, fun j hj => absurd hj (by omega)⟩

end Pack

section Checked

variable (c : CheckedProgram) (si : Nat) (s : Section) (hs : c.program.sections[si]? = some s)

/-- The layout of the unit of entry `si`, in a section name placed at `base`: from where the
entry starts in its section name (`entryOffset`, also for an empty entry), with 4-byte
instructions. -/
@[instance_reducible]
def sectionLayout (base : Int64) : Layout (sectionUnit c.program si s) where
  start := base + Int64.ofNat (entryOffset c.program si s)
  instrSize _ := 4
  instrSize_pos _ := by decide

/-- Each directive of the unit has its item's size at the layout `check` used. -/
theorem size_unit (base : Int64) {k : Nat} {it : Item} (hk : s.items[k]? = some it) :
    (sectionLayout c si s base).size k =
      Layout.itemSize false ((Layout.finalLayout c.program).offset (si, k)) it := by
  simp only [Layout.size, getElem?_sectionUnit, hk, Option.map_some]
  cases it with
  | kraken d => cases d <;> simp [unitDirective, Layout.itemSize] <;> rfl
  | zero n => simp [unitDirective, Layout.itemSize, size_zeroBytes]
  | align k f => simp [unitDirective, Layout.itemSize, size_zeroBytes]
  | _ => simp [unitDirective, Layout.itemSize, size_zeroBytes]

include hs in
/-- Directive `k` of the unit is item `k`'s offset past the entry's start. -/
theorem sizeBefore_unit (base : Int64) :
    ∀ k < s.items.length,
      entryOffset c.program si s +
          (@List.toExecutable _ _ (sectionUnit c.program si s) (sectionLayout c si s base)
            ).sizeBefore k =
        (Layout.finalLayout c.program).offset (si, k)
  | 0, hk => by
    rw [offset_zero_unit hs (List.getElem?_eq_getElem hk)]
    simp [Kraken.Executable.sizeBefore]
  | k + 1, hk => by
    obtain ⟨it, hit⟩ : ∃ it, s.items[k]? = some it :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hP : (sectionUnit c.program si s)[k]? =
        some (unitDirective (Layout.finalLayout c.program) si (it, k)) := by
      rw [getElem?_sectionUnit, hit]; rfl
    rw [Kraken.Executable.sizeBefore_succ _
      (c := ⟨unitDirective (Layout.finalLayout c.program) si (it, k),
        (sectionLayout c si s base).size k⟩)
      (by simp [Kraken.Layout.apply, List.getElem?_mapIdx, hP]),
      ← Nat.add_assoc, sizeBefore_unit base k (by omega), size_unit c si s base hit,
      c.finalLayout_eq, Layout.offset_succ c.program _ hs hit hk]

include hs in
/-- Directive `k` of the unit is at the section name's base plus its item's offset. -/
theorem addrOf_unit (base : Int64) {k : Nat} (hk : k < s.items.length) :
    (@List.toExecutable _ _ (sectionUnit c.program si s) (sectionLayout c si s base)).addrOf k =
      base + Int64.ofNat ((Layout.finalLayout c.program).offset (si, k)) := by
  rw [Kraken.Executable.addrOf, ← sizeBefore_unit c si s hs base k hk, Int64.ofNat_add,
    ← Int64.add_assoc]
  rfl

include hs in
/-- The unit ends within its section name. -/
theorem size_unit_lt (base : Int64) :
    @Kraken.Program.size _ _ (sectionUnit c.program si s) (sectionLayout c si s base) < 2 ^ 64 := by
  have hsize : (Layout.finalLayout c.program).sizes.getD s.name.name 0 < 2 ^ 64 := by
    have h := c.parts.2.2.2.2.2.2.2
    simp only [Interface.sizeErrors, List.filterMap_eq_nil_iff] at h
    have := h s.name.name (List.mem_eraseDups.mpr (List.mem_append_left _
      (List.mem_map.mpr ⟨s, List.mem_of_getElem? hs, rfl⟩)))
    rcases Nat.lt_or_ge ((Layout.finalLayout c.program).sizes.getD s.name.name 0) (2 ^ 64)
      with hn | hn
    · exact hn
    · simp [hn] at this
  rw [← Kraken.Program.map_size_toExecutable_eq]
  have hall : ((@List.toExecutable _ _ (sectionUnit c.program si s)
      (sectionLayout c si s base)).program.map (·.size)).sum =
      (@List.toExecutable _ _ (sectionUnit c.program si s)
        (sectionLayout c si s base)).sizeBefore s.items.length := by
    simp only [Kraken.Executable.sizeBefore, Kraken.Layout.apply]
    rw [List.take_of_length_le (by simp [length_sectionUnit])]
  rw [hall]
  rcases (show s.items.length = 0 ∨ ∃ m, s.items.length = m + 1 by
    cases s.items.length <;> simp) with hn | ⟨m, hn⟩
  · simp [hn, Kraken.Executable.sizeBefore]
  · rw [hn]
    obtain ⟨it, hit⟩ : ∃ it, s.items[m]? = some it :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hP : (sectionUnit c.program si s)[m]? =
        some (unitDirective (Layout.finalLayout c.program) si (it, m)) := by
      rw [getElem?_sectionUnit, hit]; rfl
    rw [Kraken.Executable.sizeBefore_succ _
      (c := ⟨unitDirective (Layout.finalLayout c.program) si (it, m),
        (sectionLayout c si s base).size m⟩)
      (by simp [Kraken.Layout.apply, List.getElem?_mapIdx, hP])]
    have h1 := sizeBefore_unit c si s hs base m (by omega)
    have h2 := Layout.end_le_size c.program (fun _ => false) hs hit
    rw [← c.finalLayout_eq] at h2
    dsimp only
    rw [size_unit c si s base hit]
    omega

include hs in
/-- The unit's labels are distinct: the checker refuses a second definition. -/
theorem labels_unit_nodup : (Kraken.Program.labels (sectionUnit c.program si s)).Nodup := by
  simp only [Kraken.Program.labels, sectionUnit, List.filterMap_map]
  refine List.pairwise_filterMap.mpr (List.pairwise_iff_getElem.mpr ?_)
  intro i j hi hj hij b hb b' hb' hbb
  subst hbb
  simp only [List.length_zipIdx] at hi hj
  simp only [List.getElem_zipIdx, Function.comp] at hb hb'
  generalize hd : unitDirective (Layout.finalLayout c.program) si (s.items[i], 0 + i) = d at hb
  generalize hd' : unitDirective (Layout.finalLayout c.program) si (s.items[j], 0 + j) = d' at hb'
  cases d <;> simp at hb
  cases d' <;> simp at hb'
  subst hb hb'
  have e := unitDirective_label hd
  have e' := unitDirective_label hd'
  have := (Program.label_unique c.wellFormed hs (by rw [List.getElem?_eq_getElem hi, e]) hs
    (by rw [List.getElem?_eq_getElem hj, e'])).2
  omega

/-- The unit's layout is well formed. -/
@[instance_reducible]
def sectionWF (base : Int64) : WellFormedLayout (sectionUnit c.program si s) where
  toLayout := sectionLayout c si s base
  no_overflow := size_unit_lt c si s hs base
  unique_labels := labels_unit_nodup c si s hs

include hs in
/-- The unit's layout is AArch64's when its section name's base is a multiple of 4: the checker
puts every instruction at a word offset. -/
theorem a64_unit (base : Int64) (hbase : base.toBitVec.toNat % 4 = 0) :
    @A64Layout (sectionUnit c.program si s) (sectionLayout c si s base) := by
  refine ⟨fun _ _ _ => rfl, fun j ins hj => ?_⟩
  rw [getElem?_sectionUnit] at hj
  obtain ⟨it, hit, he⟩ := Option.map_eq_some_iff.mp hj
  have hit' := unitDirective_instr he
  subst hit'
  have hk : j < s.items.length := (List.getElem?_eq_some_iff.mp hit).1
  have hoff : (Layout.finalLayout c.program).offset (si, j) % 4 = 0 := by
    have h := c.parts.2.2.2.1
    simp only [Interface.layoutErrors, List.filterMap_eq_nil_iff] at h
    have := h (s, (si, j), .kraken (.instr ins), (Layout.finalLayout c.program).offset (si, j))
      (by
        simp only [Interface.placed, List.mem_flatMap, List.mem_map]
        exact ⟨(s, si), List.mem_zipIdx_iff_getElem?.mpr hs, (.kraken (.instr ins), j),
          List.mem_zipIdx_iff_getElem?.mpr hit, rfl⟩)
    by_cases hn : (Layout.finalLayout c.program).offset (si, j) % 4 = 0
    · exact hn
    · simp [hn] at this
  rw [addrOf_unit c si s hs base hk, Int64.toBitVec_add, Int64.toBitVec_ofNat',
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have h64 : (4 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 62, rfl⟩
  rw [Nat.mod_mod_of_dvd _ h64, Nat.add_mod, Nat.mod_mod_of_dvd _ h64, hbase, hoff]

/-! ### The entry's code -/

/-- **The entry's code**: its unit without the directives that emit no bytes (`pack`): labels,
and the empty byte arrays of `.loc`, `.cfi`, `.comment`, `.comm` and of zero padding. It is the
unit the TLS theorems run: its bytes are the modelled unit's (`sectionUnit`), at the same
addresses (`pack_access`), and an instruction sequence at consecutive word addresses is
consecutive in it, whatever emits no bytes between its instructions. The modelled unit's bytes
need not be the linked entry's: alignment padding, for one, is modelled as zeros where `as`
fills code with `nop`s. Only the access's words are tied to the linked image, by `hagree` in the
`_agree` forms. -/
def packUnit (p : Program) (si : Nat) (s : Section) : Code := pack (sectionUnit p si s)

/-- The layout of the entry's code: from the entry's start, with 4-byte instructions. -/
@[instance_reducible]
def packLayout (base : Int64) : Layout (packUnit c.program si s) where
  start := base + Int64.ofNat (entryOffset c.program si s)
  instrSize _ := 4
  instrSize_pos _ := by decide

include hs in
/-- An item's offset is the entry's start plus `sizeTo` of the unit before it. -/
theorem sizeTo_unit (base : Int64) {k : Nat} (hk : k < s.items.length) :
    entryOffset c.program si s + sizeTo (sectionUnit c.program si s) k =
      (Layout.finalLayout c.program).offset (si, k) := by
  rw [← sizeBefore_of_four (sectionUnit c.program si s) (l := sectionLayout c si s base)
    (fun _ => rfl)]
  exact sizeBefore_unit c si s hs base k hk

theorem addrOf_pack (base : Int64) (k : Nat) :
    (@List.toExecutable _ _ (packUnit c.program si s) (packLayout c si s base)).addrOf k =
      base + Int64.ofNat (entryOffset c.program si s) +
        Int64.ofNat (sizeTo (packUnit c.program si s) k) := by
  rw [Kraken.Executable.addrOf, sizeBefore_of_four _ (l := packLayout c si s base) (fun _ => rfl)]
  rfl

include hs in
theorem size_pack_lt (base : Int64) :
    @Kraken.Program.size _ _ (packUnit c.program si s) (packLayout c si s base) < 2 ^ 64 := by
  rw [programSize_of_four _ (l := packLayout c si s base) (fun _ => rfl), packUnit, sum_pack,
    ← programSize_of_four _ (l := sectionLayout c si s base) (fun _ => rfl)]
  exact size_unit_lt c si s hs base

/-- The entry's code has no labels. -/
theorem labels_pack : Kraken.Program.labels (packUnit c.program si s) = [] := by
  rw [Kraken.Program.labels, List.filterMap_eq_nil_iff]
  intro d hd
  have h := (List.mem_filter.mp hd).2
  cases d <;> simp_all [size4]

/-- The entry's code is well formed. -/
@[instance_reducible]
def packWF (base : Int64) : WellFormedLayout (packUnit c.program si s) where
  toLayout := packLayout c si s base
  no_overflow := size_pack_lt c si s hs base
  unique_labels := by rw [labels_pack]; exact List.nodup_nil

include hs in
/-- The entry's code is laid out as AArch64 wants when the base is a multiple of 4. -/
theorem a64_pack (base : Int64) (hbase : base.toBitVec.toNat % 4 = 0) :
    @A64Layout (packUnit c.program si s) (packLayout c si s base) := by
  refine ⟨fun _ _ _ => rfl, fun j ins hj => ?_⟩
  obtain ⟨k, hk, hd, hl⟩ := pack_index _ j _ hj
  have h := (a64_unit c si s hs base hbase).2 k ins hk
  have e : (@List.toExecutable _ _ (packUnit c.program si s) (packLayout c si s base)).addrOf j =
      (@List.toExecutable _ _ (sectionUnit c.program si s)
        (sectionLayout c si s base)).addrOf k := by
    rw [addrOf_pack, Kraken.Executable.addrOf,
      sizeBefore_of_four _ (l := sectionLayout c si s base) (fun _ => rfl), ← hl,
      packUnit, sizeTo_pack hk hd]
    rfl
  rw [e]; exact h

/-- The address of word `j` of an access at offset `off` in a section name placed at `base`. -/
abbrev wordAddr (base : Int64) (off j : Nat) : Int64 := base + Int64.ofNat (off + 4 * j)

include hs in
/-- **An access located by address is in the entry's code**: instructions `cd`, word `j` of
which is an item of the entry at offset `off + 4 * j`, are at consecutive indices of the entry's
code, at those addresses. Items that emit no bytes (comments, labels, …) may lie between them. -/
theorem pack_access (base : Int64) (off : Nat) (cd : Code)
    (hins : ∀ j (hj : j < cd.length), ∃ d, cd[j] = .instr d)
    (hc : ∀ j (hj : j < cd.length), ∃ k, s.items[k]? = some (.kraken cd[j]) ∧
      (Layout.finalLayout c.program).offset (si, k) = off + 4 * j) :
    ∃ q, ∀ j (hj : j < cd.length), (packUnit c.program si s)[q + j]? = some cd[j] ∧
      (@List.toExecutable _ _ (packUnit c.program si s) (packLayout c si s base)).addrOf (q + j) =
        wordAddr base off j := by
  by_cases hpos : 0 < cd.length
  · have hE : entryOffset c.program si s ≤ off := by
      obtain ⟨k, hk, ho⟩ := hc 0 hpos
      have := sizeTo_unit c si s hs base (List.getElem?_eq_some_iff.mp hk).1
      omega
    obtain ⟨q, hq⟩ := pack_consec (sectionUnit c.program si s) cd (off - entryOffset c.program si s)
      (fun j hj => by obtain ⟨d, hd⟩ := hins j hj; rw [hd]; rfl)
      (fun j hj => by
        obtain ⟨k, hk, ho⟩ := hc j hj
        have := sizeTo_unit c si s hs base (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, sectionUnit_kraken hk, by omega⟩)
    refine ⟨q, fun j hj => ⟨(hq j hj).1, ?_⟩⟩
    rw [addrOf_pack, packUnit, (hq j hj).2, Int64.add_assoc, ← Int64.ofNat_add]
    congr 2; omega
  · exact ⟨0, fun j hj => absurd hj (by omega)⟩

end Checked

/-! ## The TLS theorems on a checked section entry -/

section TlsChecked

/-- The premise locating an access by address: word `j` of `cd` is an item of `sec` at offset
`off + 4 * j` of its section name. The items need not be consecutive: items that emit no bytes
(comments, labels, …) may lie between the access's instructions. This is what the packing
supports; the checked TLS theorems also need the program to pass `check`, whose TLS sequence
check (`instrRun`) skips only comments, so a label inside a TLS access is still refused. -/
def AccessAt (c : CheckedProgram) (si : Nat) (sec : Section) (off : Nat) (cd : Code) : Prop :=
  ∀ j (hj : j < cd.length), ∃ k, sec.items[k]? = some (.kraken cd[j]) ∧
    (Layout.finalLayout c.program).offset (si, k) = off + 4 * j

/-- The per-fixup premise of the range theorem (`ld`'s check, as in `CheckedProgram.relocs_ok`)
for code `cd` at offset `off` of a section name placed at `base`. -/
def SitesOk (M : LinkModel) (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int)
    (base : Int64) (off : Nat) (cd : Code) : Prop :=
  ∀ j (hj : j < cd.length) d frag, cd[j] = .instr d → Encode.encode d = .ok frag →
    ∀ f ∈ frag.fixups, ∃ x,
      M.relocSym null T f.addend ((wordAddr base off j).toInt + f.offset) f.kind
        f.symbol = some x ∧
      f.kind.InRange (x + f.addend) ((wordAddr base off j).toInt + f.offset) ∧
      (x + f.addend) % f.kind.lo12Scale = 0

theorem tls_instrs {cd : Code} (hshape : ∀ j (hj : j < cd.length), TlsWordAt cd[j]) :
    ∀ j (hj : j < cd.length), ∃ d, cd[j] = .instr d := fun j hj => by
  obtain ⟨d, -, hd, -⟩ := hshape j hj; exact ⟨d, hd⟩

/-- **The TLS image-byte match on a checked section entry, at every base**: code `cd` of TLS
words located among the items of entry `si` by address (`AccessAt`), each fixup meeting the
range theorem's premises at its address (`SitesOk`), is at consecutive indices `q` of the
entry's code (`packUnit`), at its addresses, and is matched there by the code's modelled image
in its decoded unit (`ImageMatch`), wherever the section name is placed: the image indexes by
the address's offset modulo `2 ^ 64` (`image`), so a unit placed across the signed boundary is
matched too. -/
theorem tls_imageMatch_checked (M : LinkModel) (L G : Kraken.Label → Option Int)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (c : CheckedProgram)
    (si : Nat) (sec : Section) (hsec : c.program.sections[si]? = some sec) (base : Int64)
    (off : Nat) (cd : Code) (hshape : ∀ j (hj : j < cd.length), TlsWordAt cd[j])
    (hc : AccessAt c si sec off cd) (hsite : SitesOk M null T base off cd) :
    let Q := packUnit c.program si sec
    letI := packWF c si sec hsec base
    ∃ q, (∀ j < cd.length, Q.toExecutable.addrOf (q + j) = wordAddr base off j) ∧
      @ImageMatch (M.symMap L G) (image (M.symMap L G) Q) (decoded (M.symMap L G) Q)
        (decodedLayout (M.symMap L G) Q) q cd := by
  intro Q
  letI := packWF c si sec hsec base
  obtain ⟨q, hq⟩ := pack_access c si sec hsec base off cd (tls_instrs hshape) hc
  refine ⟨q, fun j hj => (hq j hj).2, ?_⟩
  exact tls_imageMatch_decoded M L G null T Q (fun _ _ _ => rfl) q cd hshape
    (fun j hj => (hq j hj).1)
    (fun j hj d frag hcj he f hf => by
      have e : pcOf Q (q + j) = (wordAddr base off j).toInt := congrArg Int64.toInt (hq j hj).2
      rw [e]; exact hsite j hj d frag hcj he f hf)

variable [PACFunction]

/-- **A TLS address in a checked section entry, in the modelled link**:
`address_linked_correct_decoded` on the code of entry `si` of a checked program (`packUnit`, the
entry's directives that emit bytes), for the access sequence located by address at offset `off`
(`AccessAt`: comments and other items that emit no bytes may lie between its instructions). The
unit, its layout, its well-formedness, its AArch64 layout and its image are the program's, so
the premises left are the range of each fixup at its address (`SitesOk`, `ld`'s check), the
section name's base being a multiple of 4 (`hbase`) and the run-time ones. The run is of the
unit as `LinkModel` links it, unrelaxed, not of `ld`'s output: for that,
`address_linked_correct_agree`. -/
theorem address_linked_correct_checked (M : LinkModel) (cm : CodeModel) (syms : List Symbol)
    (sym : Kraken.Label) (dst tmp : XReg) (iePic : Bool)
    (hm : (Tls.access cm syms sym dst tmp iePic).model = .localExec ∨
      (Tls.access cm syms sym dst tmp iePic).model = .initialExec)
    (L G : Kraken.Label → Option Int) (null : Kraken.Label → Bool)
    (T : Kraken.Label → Int → Int → Option Int) (c : CheckedProgram) (si : Nat) (sec : Section)
    (hsec : c.program.sections[si]? = some sec) (base : Int64)
    (hbase : base.toBitVec.toNat % 4 = 0) (off : Nat)
    (hc : AccessAt c si sec off (Tls.access cm syms sym dst tmp iePic).seq.prog)
    (hsite : SitesOk M null T base off (Tls.access cm syms sym dst tmp iePic).seq.prog)
    (R : SymbolResolver) (lv : WellFormedLayout (staticAccess M cm syms sym dst tmp iePic).prog)
    (A : Kraken.Label → Int64) (th : ThreadTls) (s : MachineData)
    (hs : (staticAccess M cm syms sym dst tmp iePic).pre lv A th s)
    (hg : (Tls.access cm syms sym dst tmp iePic).model = .initialExec → (M.gottprel sym).isSome) :
    let a := Tls.access cm syms sym dst tmp iePic
    let Q := packUnit c.program si sec
    letI := packWF c si sec hsec base
    letI := decodedWF (M.symMap L G) Q
    Step.Run R (decoded (M.symMap L G) Q) (fun st =>
        StaticPost M th sym a.result 0
          (wordAddr base off 0 + Int64.ofNat (4 * a.seq.prog.length)) s st ∧
          a.clobbers.Agree s st.data)
      ⟨s, wordAddr base off 0⟩ := by
  intro a Q
  letI := packWF c si sec hsec base
  have hpos : 0 < a.seq.prog.length := by
    simp only [a, Tls.access]
    cases Tls.model cm syms sym iePic <;>
      simp [Emit.tlsAddrSeq, Emit.localExecSeq, Emit.initialExecSeq, Emit.descriptorSeq]
  obtain ⟨q, hq⟩ := pack_access c si sec hsec base off a.seq.prog
    (tls_instrs (tlsAddrSeq_tlsWord _ sym dst tmp)) hc
  have h := address_linked_correct_decoded M cm syms sym dst tmp iePic hm L G null T Q
    (a64_pack c si sec hsec base hbase) q (fun j hj => (hq j hj).1)
    (fun j hj d frag hcj he f hf => by
      have e : pcOf Q (q + j) = (wordAddr base off j).toInt := congrArg Int64.toInt (hq j hj).2
      rw [e]; exact hsite j hj d frag hcj he f hf)
    R lv A th s hs hg
  have e : Q.toExecutable.addrOf q = wordAddr base off 0 := by
    have e := (hq 0 hpos).2
    rw [Nat.add_zero] at e
    exact e
  rw [e] at h
  exact h

/-- **A descriptor call in a checked section entry, in the modelled link**:
`generalDynamic_linked_runs_decoded` on the code of entry `si`, as in
`address_linked_correct_checked`. The unit still holds the `blr` where `ld` might have relaxed
it; for `ld`'s output, `generalDynamic_linked_runs_agree`. -/
theorem generalDynamic_linked_runs_checked (M : LinkModel) (L G : Kraken.Label → Option Int)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int)
    (sym : Kraken.Label) (dst : XReg) (c : CheckedProgram) (si : Nat) (sec : Section)
    (hsec : c.program.sections[si]? = some sec) (base : Int64)
    (hbase : base.toBitVec.toNat % 4 = 0) (off : Nat)
    (hc : AccessAt c si sec off (Emit.descriptorSeq sym dst).prog)
    (hsite : SitesOk M null T base off (Emit.descriptorSeq sym dst).prog)
    (R : SymbolResolver) (th : ThreadTls) (fn arg : Int64) (n : Nat) (R' : DataMem → Prop)
    (Lp : BitVec 64 → Prop) (s : MachineData) (hd : (M.tlsdesc sym).isSome)
    (hs : M.TlsDescReady th sym fn arg n R' Lp s) :
    let Q := packUnit c.program si sec
    let ret := wordAddr base off 0 + 16
    letI := packWF c si sec hsec base
    letI := decodedWF (M.symMap L G) Q
    Step.Run R (decoded (M.symMap L G) Q) (fun st => M.TlsDescEntry th sym fn arg ret n R' Lp st ∧
        st.data.regs.X1 = fn.toUInt64 ∧
        ({ xregs := [.X0, .X1, .X30] } : Clobbers).Agree s st.data ∧ memory st.data = memory s ∧
        ∀ th' t', M.TlsDescRet th th' sym fn arg ret n R' Lp st t' →
          Step.Run R (decoded (M.symMap L G) Q) (fun st' =>
              st'.pc = wordAddr base off 0 + 24 ∧
              (∃ a, M.tlsAddr th' sym = some a ∧ st'.data.regs.getXReg dst = a.toUInt64) ∧
              (descClobbers dst).Agree s st'.data ∧ memory st'.data = memory t'.data) t')
      ⟨s, wordAddr base off 0⟩ := by
  intro Q
  letI := packWF c si sec hsec base
  have hpos : 0 < (Emit.descriptorSeq sym dst).prog.length := by simp [Emit.descriptorSeq]
  obtain ⟨q, hq⟩ := pack_access c si sec hsec base off _
    (tls_instrs (descriptorSeq_tlsWord sym dst)) hc
  have h := generalDynamic_linked_runs_decoded M L G null T sym dst Q
    (a64_pack c si sec hsec base hbase) q (fun j hj => (hq j hj).1)
    (fun j hj d frag hcj he f hf => by
      have e : pcOf Q (q + j) = (wordAddr base off j).toInt := congrArg Int64.toInt (hq j hj).2
      rw [e]; exact hsite j hj d frag hcj he f hf)
    R th fn arg n R' Lp s hd hs
  have e : Q.toExecutable.addrOf q = wordAddr base off 0 := by
    have e := (hq 0 hpos).2
    rw [Nat.add_zero] at e
    exact e
  rw [e] at h
  exact h

omit [PACFunction] in
/-- The image-byte match of a checked entry's modelled image, moved to a linked image `img`
that agrees with it at the code's words (`ImageMatch.of_agree`), on a unit `W` that holds the
code, from its own index `w`, at the access's addresses and holds the decode of `img`'s words
there. -/
theorem imageMatch_agree (M : LinkModel) (L G : Kraken.Label → Option Int)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (c : CheckedProgram)
    (si : Nat) (sec : Section) (hsec : c.program.sections[si]? = some sec) (base : Int64)
    (off : Nat) (cd : Code) (hshape : ∀ j (hj : j < cd.length), TlsWordAt cd[j])
    (hc : AccessAt c si sec off cd) (hsite : SitesOk M null T base off cd)
    (W : Code) [Layout W] (w : Nat)
    (hpc : ∀ j < cd.length, W.toExecutable.addrOf (w + j) = wordAddr base off j)
    (img : Int → UInt8)
    (hagree : ∀ j < cd.length, imageWord img (wordAddr base off j).toInt =
      imageWord (@image (M.symMap L G) (packUnit c.program si sec) (packLayout c si sec base))
        (wordAddr base off j).toInt)
    (hW : ∀ j < cd.length, ∀ d',
      Decode.decodeBytes (imageWord img (wordAddr base off j).toInt) = some d' →
      W[w + j]? = some (.instr d')) :
    ImageMatch (M.symMap L G) img W w cd := by
  letI := packWF c si sec hsec base
  obtain ⟨q, hq, hm⟩ := tls_imageMatch_checked M L G null T c si sec hsec base off cd hshape hc
    hsite
  have hW' : ∀ j (hj : j < cd.length), pcOf W (w + j) = (wordAddr base off j).toInt :=
    fun j hj => congrArg Int64.toInt (hpc j hj)
  refine ImageMatch.of_agree hm (fun j hj => ?_) (fun j hj => ?_) (fun j hj d' hd => ?_)
  · rw [hW' j hj, pcOf_decoded]
    exact (congrArg Int64.toInt (hq j hj)).symm
  · rw [hW' j hj]; exact hagree j hj
  · rw [hW' j hj] at hd; exact hW j hj d' hd

/-- **A TLS address in the linked output, from linked-word agreement**: the ELF-facing form of
`address_linked_correct_checked`. `W` is the unit the processor runs from a linked image `img`
(GNU `ld`'s output, say), with its own directives: it holds the access from its own index `w`
at the access's addresses (`hpc`, related by address, so `W` may have, say, one directive per
word), and holds the decode of `img`'s words there (`hW`). The premise that ties the two links
together is **linked-word agreement** (`hagree`): `img`'s words at the access are the modelled
image's. That is not a theorem: `ld` may rewrite the sequence (docs/ASM-aarch64.md,
"Thread-local access": initial-exec past `2 ^ 32` in an executable, a descriptor beside an
initial-exec access in a shared library), and the checker sees one unit only. No test checks
`hagree` itself: the TLS harness (`tests/aarch64/tls/check_tls.py link`) is an independent
oracle, which compares `ld`'s words with expectations it computes itself from the Arm ARM and
the TLS ABI. In an executable it expects the relaxations of its fixture matrix (step 20.0's:
initial-exec and the descriptor to local-exec for a symbol the executable defines, the
descriptor to initial-exec for a shared library's), which fail `hagree`. In a shared library it
expects the sequences kept, and its fixtures have no initial-exec access beside a descriptor, so
the shared-library rewrite above is not among its cases (an image with it fails the harness). -/
theorem address_linked_correct_agree (M : LinkModel) (cm : CodeModel) (syms : List Symbol)
    (sym : Kraken.Label) (dst tmp : XReg) (iePic : Bool)
    (hm : (Tls.access cm syms sym dst tmp iePic).model = .localExec ∨
      (Tls.access cm syms sym dst tmp iePic).model = .initialExec)
    (L G : Kraken.Label → Option Int) (null : Kraken.Label → Bool)
    (T : Kraken.Label → Int → Int → Option Int) (c : CheckedProgram) (si : Nat) (sec : Section)
    (hsec : c.program.sections[si]? = some sec) (base : Int64) (off : Nat)
    (hc : AccessAt c si sec off (Tls.access cm syms sym dst tmp iePic).seq.prog)
    (hsite : SitesOk M null T base off (Tls.access cm syms sym dst tmp iePic).seq.prog)
    (W : Code) [WellFormedLayout W] (h4W : A64Layout W) (w : Nat)
    (hpc : ∀ j < (Tls.access cm syms sym dst tmp iePic).seq.prog.length,
      W.toExecutable.addrOf (w + j) = wordAddr base off j)
    (img : Int → UInt8)
    (hagree : ∀ j < (Tls.access cm syms sym dst tmp iePic).seq.prog.length,
      imageWord img (wordAddr base off j).toInt =
        imageWord (@image (M.symMap L G) (packUnit c.program si sec)
          (packLayout c si sec base)) (wordAddr base off j).toInt)
    (hW : ∀ j < (Tls.access cm syms sym dst tmp iePic).seq.prog.length, ∀ d',
      Decode.decodeBytes (imageWord img (wordAddr base off j).toInt) = some d' →
      W[w + j]? = some (.instr d'))
    (R : SymbolResolver) (lv : WellFormedLayout (staticAccess M cm syms sym dst tmp iePic).prog)
    (A : Kraken.Label → Int64) (th : ThreadTls) (s : MachineData)
    (hs : (staticAccess M cm syms sym dst tmp iePic).pre lv A th s)
    (hg : (Tls.access cm syms sym dst tmp iePic).model = .initialExec → (M.gottprel sym).isSome) :
    let a := Tls.access cm syms sym dst tmp iePic
    Step.Run R W (fun st =>
        StaticPost M th sym a.result 0
          (wordAddr base off 0 + Int64.ofNat (4 * a.seq.prog.length)) s st ∧
          a.clobbers.Agree s st.data)
      ⟨s, wordAddr base off 0⟩ := by
  intro a
  have hpos : 0 < a.seq.prog.length := by
    simp only [a, Tls.access]
    cases Tls.model cm syms sym iePic <;>
      simp [Emit.tlsAddrSeq, Emit.localExecSeq, Emit.initialExecSeq, Emit.descriptorSeq]
  have h := address_linked_correct_of_image M cm syms sym dst tmp iePic hm L G W h4W w img
    (imageMatch_agree M L G null T c si sec hsec base off _ (tlsAddrSeq_tlsWord _ sym dst tmp) hc
      hsite W w hpc img hagree hW) R lv A th s hs hg
  have e := hpc 0 hpos
  rw [Nat.add_zero] at e
  rw [e] at h
  exact h

/-- **A descriptor call in the linked output, from linked-word agreement**: the ELF-facing form
of `generalDynamic_linked_runs_checked`, with the premises of `address_linked_correct_agree`.
`ld -shared` turns the descriptor's `add` and `blr` into `nop`s beside another input's
initial-exec access to the same name, even with `--no-relax`; such an image does not meet
`hagree`. -/
theorem generalDynamic_linked_runs_agree (M : LinkModel) (L G : Kraken.Label → Option Int)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int)
    (sym : Kraken.Label) (dst : XReg) (c : CheckedProgram) (si : Nat) (sec : Section)
    (hsec : c.program.sections[si]? = some sec) (base : Int64) (off : Nat)
    (hc : AccessAt c si sec off (Emit.descriptorSeq sym dst).prog)
    (hsite : SitesOk M null T base off (Emit.descriptorSeq sym dst).prog)
    (W : Code) [WellFormedLayout W] (h4W : A64Layout W) (w : Nat)
    (hpc : ∀ j < (Emit.descriptorSeq sym dst).prog.length,
      W.toExecutable.addrOf (w + j) = wordAddr base off j)
    (img : Int → UInt8)
    (hagree : ∀ j < (Emit.descriptorSeq sym dst).prog.length,
      imageWord img (wordAddr base off j).toInt =
        imageWord (@image (M.symMap L G) (packUnit c.program si sec)
          (packLayout c si sec base)) (wordAddr base off j).toInt)
    (hW : ∀ j < (Emit.descriptorSeq sym dst).prog.length, ∀ d',
      Decode.decodeBytes (imageWord img (wordAddr base off j).toInt) = some d' →
      W[w + j]? = some (.instr d'))
    (R : SymbolResolver) (th : ThreadTls) (fn arg : Int64) (n : Nat) (R' : DataMem → Prop)
    (Lp : BitVec 64 → Prop) (s : MachineData) (hd : (M.tlsdesc sym).isSome)
    (hs : M.TlsDescReady th sym fn arg n R' Lp s) :
    let ret := wordAddr base off 0 + 16
    Step.Run R W (fun st => M.TlsDescEntry th sym fn arg ret n R' Lp st ∧
        st.data.regs.X1 = fn.toUInt64 ∧
        ({ xregs := [.X0, .X1, .X30] } : Clobbers).Agree s st.data ∧ memory st.data = memory s ∧
        ∀ th' t', M.TlsDescRet th th' sym fn arg ret n R' Lp st t' →
          Step.Run R W (fun st' =>
              st'.pc = wordAddr base off 0 + 24 ∧
              (∃ a, M.tlsAddr th' sym = some a ∧ st'.data.regs.getXReg dst = a.toUInt64) ∧
              (descClobbers dst).Agree s st'.data ∧ memory st'.data = memory t'.data) t')
      ⟨s, wordAddr base off 0⟩ := by
  intro ret
  have hpos : 0 < (Emit.descriptorSeq sym dst).prog.length := by simp [Emit.descriptorSeq]
  have h := generalDynamic_linked_runs_of_image M L G sym dst W h4W w img
    (imageMatch_agree M L G null T c si sec hsec base off _ (descriptorSeq_tlsWord sym dst) hc
      hsite W w hpc img hagree hW) R th fn arg n R' Lp s hd hs
  have e := hpc 0 hpos
  rw [Nat.add_zero] at e
  rw [e] at h
  exact h

end TlsChecked

end AArch64Asm.Link
