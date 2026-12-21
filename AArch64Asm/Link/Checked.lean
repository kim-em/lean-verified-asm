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
* `sectionWF c si s hs base`: its layout, from the entry's address in a section name placed at
  `base`, with 4-byte instructions. Each directive has its item's size (`size_unit`), so
  directive `k` is at the entry's offset `k` (`addrOf_unit`). It is well formed: its size is at
  most its section name's, which the checker bounds below `2 ^ 64` (`sizeErrors`), and its
  labels are distinct (`Program.label_unique`, from the checker's `duplicateLabel`).
* `CheckedProgram.label_at`: a label of a checked program is at its defining item's section
  name and offset (the checker makes it the only definition).
* `a64_unit`: the layout is AArch64's (`A64Layout`) when `base` is a multiple of 4: the checker
  puts every instruction at a word offset (`layoutErrors`).
* `address_linked_correct_checked` and `generalDynamic_linked_runs_checked`: the TLS theorems
  on `decoded S (sectionUnit c.program si s)`, for an access sequence among the entry's items.
  What remains a premise is the range of each fixup at its address (`hsite`: `ld`'s check, as
  in `CheckedProgram.relocs_ok`), the multiple-of-4 base (the link's placement, which
  `LinkModel.Placed` gives for a section holding an instruction), and the run-time premises.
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

section Checked

variable (c : CheckedProgram) (si : Nat) (s : Section) (hs : c.program.sections[si]? = some s)

/-- The layout of the unit of entry `si`, in a section name placed at `base`: from the entry's
offset, with 4-byte instructions. -/
@[instance_reducible]
def sectionLayout (base : Int64) : Layout (sectionUnit c.program si s) where
  start := base + Int64.ofNat ((Layout.finalLayout c.program).offset (si, 0))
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
/-- Directive `k` of the unit is the entry's offset `k` past its first item. -/
theorem sizeBefore_unit (base : Int64) :
    ∀ k < s.items.length,
      (Layout.finalLayout c.program).offset (si, 0) +
          (@List.toExecutable _ _ (sectionUnit c.program si s) (sectionLayout c si s base)
            ).sizeBefore k =
        (Layout.finalLayout c.program).offset (si, k)
  | 0, _ => by simp [Kraken.Executable.sizeBefore]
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

end Checked

/-! ## The TLS theorems on a checked section entry -/

section TlsChecked

/-- The address of item `k` of entry `si` in a section name placed at `base`. -/
abbrev itemAddr (c : CheckedProgram) (si : Nat) (base : Int64) (k : Nat) : Int64 :=
  base + Int64.ofNat ((Layout.finalLayout c.program).offset (si, k))

/-- **A TLS address in a checked section entry**: `address_linked_correct_decoded` on the unit
of entry `si` of a checked program (`sectionUnit`), for the access sequence at item `i`. The
unit, its layout, its well-formedness, its AArch64 layout and its image are the program's, so
the premises left are the range of each fixup at its item's address (`hsite`, `ld`'s check),
the section name's base being a multiple of 4 (`hbase`) and the run-time ones. -/
theorem address_linked_correct_checked (M : LinkModel) (cm : CodeModel) (syms : List Symbol)
    (sym : Kraken.Label) (dst tmp : XReg) (iePic : Bool)
    (hm : (Tls.access cm syms sym dst tmp iePic).model = .localExec ∨
      (Tls.access cm syms sym dst tmp iePic).model = .initialExec)
    (L G : Kraken.Label → Option Int) (null : Kraken.Label → Bool)
    (T : Kraken.Label → Int → Int → Option Int) (c : CheckedProgram) (si : Nat) (sec : Section)
    (hsec : c.program.sections[si]? = some sec) (base : Int64)
    (hbase : base.toBitVec.toNat % 4 = 0) (i : Nat)
    (hc : ∀ j (hj : j < (Tls.access cm syms sym dst tmp iePic).code.length),
      sec.items[i + j]? = some (.kraken (Tls.access cm syms sym dst tmp iePic).code[j]))
    (hsite : ∀ j (hj : j < (Tls.access cm syms sym dst tmp iePic).code.length) d frag,
      (Tls.access cm syms sym dst tmp iePic).code[j] = .instr d → Encode.encode d = .ok frag →
      ∀ f ∈ frag.fixups, ∃ x,
        M.relocSym null T f.addend ((itemAddr c si base (i + j)).toInt + f.offset) f.kind
          f.symbol = some x ∧
        f.kind.InRange (x + f.addend) ((itemAddr c si base (i + j)).toInt + f.offset) ∧
        (x + f.addend) % f.kind.lo12Scale = 0)
    (R : SymbolResolver) (lv : WellFormedLayout (staticAccess M cm syms sym dst tmp iePic).prog)
    (A : Kraken.Label → Int64) (th : ThreadTls) (s : MachineData)
    (hs : (staticAccess M cm syms sym dst tmp iePic).pre lv A th s)
    (hg : (Tls.access cm syms sym dst tmp iePic).model = .initialExec → (M.gottprel sym).isSome) :
    let a := Tls.access cm syms sym dst tmp iePic
    let P := sectionUnit c.program si sec
    letI := sectionWF c si sec hsec base
    letI := decodedWF (M.symMap L G) P
    Step.Run R (decoded (M.symMap L G) P) (fun st =>
        StaticPost M th sym a.result 0
          (itemAddr c si base i + Int64.ofNat (4 * a.code.length)) s st ∧
          a.clobbers.Agree s st.data)
      ⟨s, itemAddr c si base i⟩ := by
  intro a P
  letI := sectionWF c si sec hsec base
  have hlen : ∀ j (hj : j < a.code.length), i + j < sec.items.length := fun j hj =>
    (List.getElem?_eq_some_iff.mp (hc j hj)).1
  have hpos : 0 < a.code.length := by
    simp only [a, Tls.access]
    cases Tls.model cm syms sym iePic <;>
      simp [Emit.tlsAddrSeq, Emit.localExecSeq, Emit.initialExecSeq, Emit.descriptorSeq]
  have h := address_linked_correct_decoded M cm syms sym dst tmp iePic hm L G null T P
    (a64_unit c si sec hsec base hbase) i
    (fun j hj => sectionUnit_kraken (hc j hj))
    (fun j hj d frag hcj he f hf => by
      have e : pcOf P (i + j) = (itemAddr c si base (i + j)).toInt :=
        congrArg Int64.toInt (addrOf_unit c si sec hsec base (hlen j hj))
      rw [e]; exact hsite j hj d frag hcj he f hf)
    R lv A th s hs hg
  have e : P.toExecutable.addrOf i = itemAddr c si base i := by
    have e := addrOf_unit c si sec hsec base (hlen 0 hpos)
    rw [Nat.add_zero] at e
    exact e
  rw [e] at h
  exact h

/-- **A descriptor call in a checked section entry**: `generalDynamic_linked_runs_decoded` on
the unit of entry `si`, as in `address_linked_correct_checked`. -/
theorem generalDynamic_linked_runs_checked (M : LinkModel) (L G : Kraken.Label → Option Int)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int)
    (sym : Kraken.Label) (dst : XReg) (c : CheckedProgram) (si : Nat) (sec : Section)
    (hsec : c.program.sections[si]? = some sec) (base : Int64)
    (hbase : base.toBitVec.toNat % 4 = 0) (i : Nat)
    (hc : ∀ j (hj : j < (Emit.descriptorSeq sym dst).length),
      sec.items[i + j]? = some (.kraken (Emit.descriptorSeq sym dst)[j]))
    (hsite : ∀ j (hj : j < (Emit.descriptorSeq sym dst).length) d frag,
      (Emit.descriptorSeq sym dst)[j] = .instr d → Encode.encode d = .ok frag →
      ∀ f ∈ frag.fixups, ∃ x,
        M.relocSym null T f.addend ((itemAddr c si base (i + j)).toInt + f.offset) f.kind
          f.symbol = some x ∧
        f.kind.InRange (x + f.addend) ((itemAddr c si base (i + j)).toInt + f.offset) ∧
        (x + f.addend) % f.kind.lo12Scale = 0)
    (R : SymbolResolver) (th : ThreadTls) (fn arg : Int64) (n : Nat) (R' : DataMem → Prop)
    (Lp : BitVec 64 → Prop) (s : MachineData) (hd : (M.tlsdesc sym).isSome)
    (hs : M.TlsDescReady th sym fn arg n R' Lp s) :
    let P := sectionUnit c.program si sec
    let ret := itemAddr c si base i + 16
    letI := sectionWF c si sec hsec base
    letI := decodedWF (M.symMap L G) P
    Step.Run R (decoded (M.symMap L G) P) (fun st => M.TlsDescEntry th sym fn arg ret n R' Lp st ∧
        st.data.regs.X1 = fn.toUInt64 ∧
        ({ xregs := [.X0, .X1, .X30] } : Clobbers).Agree s st.data ∧ memory st.data = memory s ∧
        ∀ th' t', M.TlsDescRet th th' sym fn arg ret n R' Lp st t' →
          Step.Run R (decoded (M.symMap L G) P) (fun st' =>
              st'.pc = itemAddr c si base i + 24 ∧
              (∃ a, M.tlsAddr th' sym = some a ∧ st'.data.regs.getXReg dst = a.toUInt64) ∧
              (descClobbers dst).Agree s st'.data ∧ memory st'.data = memory t'.data) t')
      ⟨s, itemAddr c si base i⟩ := by
  intro P
  letI := sectionWF c si sec hsec base
  have hlen : ∀ j (hj : j < (Emit.descriptorSeq sym dst).length), i + j < sec.items.length :=
    fun j hj => (List.getElem?_eq_some_iff.mp (hc j hj)).1
  have hpos : 0 < (Emit.descriptorSeq sym dst).length := by simp [Emit.descriptorSeq]
  have h := generalDynamic_linked_runs_decoded M L G null T sym dst P
    (a64_unit c si sec hsec base hbase) i
    (fun j hj => sectionUnit_kraken (hc j hj))
    (fun j hj d frag hcj he f hf => by
      have e : pcOf P (i + j) = (itemAddr c si base (i + j)).toInt :=
        congrArg Int64.toInt (addrOf_unit c si sec hsec base (hlen j hj))
      rw [e]; exact hsite j hj d frag hcj he f hf)
    R th fn arg n R' Lp s hd hs
  have e : P.toExecutable.addrOf i = itemAddr c si base i := by
    have e := addrOf_unit c si sec hsec base (hlen 0 hpos)
    rw [Nat.add_zero] at e
    exact e
  rw [e] at h
  exact h

end TlsChecked

end AArch64Asm.Link
