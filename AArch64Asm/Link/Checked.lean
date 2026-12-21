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
* `address_linked_correct_checked` and `generalDynamic_linked_runs_checked`: the TLS theorems
  on `decoded S (sectionUnit c.program si s)`, for an access sequence among the entry's items.
  What remains a premise is the range of each fixup at its address (`hsite`: `ld`'s check, as
  in `CheckedProgram.relocs_ok`), the multiple-of-4 base (the link's placement, which
  `LinkModel.Placed` gives for a section holding an instruction), and the run-time premises.
  `tls_imageMatch_checked`: the modelled image matches the decoded unit (`ImageMatch`) at every
  base.
* `address_linked_correct_agree` and `generalDynamic_linked_runs_agree`: the ELF-facing forms,
  on any unit `W` run from a linked image `img`, with the premise that `img`'s words at the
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

end Checked

/-! ## The TLS theorems on a checked section entry -/

section TlsChecked

/-- The address of item `k` of entry `si` in a section name placed at `base`. -/
abbrev itemAddr (c : CheckedProgram) (si : Nat) (base : Int64) (k : Nat) : Int64 :=
  base + Int64.ofNat ((Layout.finalLayout c.program).offset (si, k))

/-- **A TLS address in a checked section entry, in the modelled link**:
`address_linked_correct_decoded` on the unit of entry `si` of a checked program
(`sectionUnit`), for the access sequence at item `i`. The unit, its layout, its
well-formedness, its AArch64 layout and its image are the program's, so the premises left are
the range of each fixup at its item's address (`hsite`, `ld`'s check), the section name's base
being a multiple of 4 (`hbase`) and the run-time ones. The run is of the unit as `LinkModel`
links it, unrelaxed, not of `ld`'s output: for that, `address_linked_correct_agree`. -/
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

/-- **A descriptor call in a checked section entry, in the modelled link**:
`generalDynamic_linked_runs_decoded` on the unit of entry `si`, as in
`address_linked_correct_checked`. The unit still holds the `blr` where `ld` might have relaxed
it; for `ld`'s output, `generalDynamic_linked_runs_agree`. -/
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

/-- **The TLS image-byte match on a checked section entry, at every base**: code `cd` of TLS
words among the items of entry `si`, each fixup meeting the range theorem's premises at its
item's address (`hsite`), is matched by the modelled image of the entry's unit in its decoded
unit (`ImageMatch`), wherever the section name is placed: the image indexes by the address's
offset modulo `2 ^ 64` (`image`), so a unit placed across the signed boundary is matched too. -/
theorem tls_imageMatch_checked (M : LinkModel) (L G : Kraken.Label → Option Int)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (c : CheckedProgram)
    (si : Nat) (sec : Section) (hsec : c.program.sections[si]? = some sec) (base : Int64)
    (i : Nat) (cd : Code) (hshape : ∀ j (hj : j < cd.length), TlsWordAt cd[j])
    (hc : ∀ j (hj : j < cd.length), sec.items[i + j]? = some (.kraken cd[j]))
    (hsite : ∀ j (hj : j < cd.length) d frag, cd[j] = .instr d → Encode.encode d = .ok frag →
      ∀ f ∈ frag.fixups, ∃ x,
        M.relocSym null T f.addend ((itemAddr c si base (i + j)).toInt + f.offset) f.kind
          f.symbol = some x ∧
        f.kind.InRange (x + f.addend) ((itemAddr c si base (i + j)).toInt + f.offset) ∧
        (x + f.addend) % f.kind.lo12Scale = 0) :
    let P := sectionUnit c.program si sec
    letI := sectionWF c si sec hsec base
    @ImageMatch (M.symMap L G) (image (M.symMap L G) P) (decoded (M.symMap L G) P)
      (decodedLayout (M.symMap L G) P) i cd := by
  intro P
  letI := sectionWF c si sec hsec base
  have hlen : ∀ j (hj : j < cd.length), i + j < sec.items.length := fun j hj =>
    (List.getElem?_eq_some_iff.mp (hc j hj)).1
  exact tls_imageMatch_decoded M L G null T P (fun _ _ _ => rfl) i cd hshape
    (fun j hj => sectionUnit_kraken (hc j hj))
    (fun j hj d frag hcj he f hf => by
      have e : pcOf P (i + j) = (itemAddr c si base (i + j)).toInt :=
        congrArg Int64.toInt (addrOf_unit c si sec hsec base (hlen j hj))
      rw [e]; exact hsite j hj d frag hcj he f hf)

/-- The image-byte match of a checked entry's modelled image, moved to a linked image `img`
that agrees with it at the code's words (`ImageMatch.of_agree`), on a unit `W` that places the
code, from its own index `w`, at its items' addresses and holds the decode of `img`'s words
there. -/
theorem imageMatch_agree (M : LinkModel) (L G : Kraken.Label → Option Int)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int) (c : CheckedProgram)
    (si : Nat) (sec : Section) (hsec : c.program.sections[si]? = some sec) (base : Int64)
    (i : Nat) (cd : Code) (hshape : ∀ j (hj : j < cd.length), TlsWordAt cd[j])
    (hc : ∀ j (hj : j < cd.length), sec.items[i + j]? = some (.kraken cd[j]))
    (hsite : ∀ j (hj : j < cd.length) d frag, cd[j] = .instr d → Encode.encode d = .ok frag →
      ∀ f ∈ frag.fixups, ∃ x,
        M.relocSym null T f.addend ((itemAddr c si base (i + j)).toInt + f.offset) f.kind
          f.symbol = some x ∧
        f.kind.InRange (x + f.addend) ((itemAddr c si base (i + j)).toInt + f.offset) ∧
        (x + f.addend) % f.kind.lo12Scale = 0)
    (W : Code) [Layout W] (w : Nat)
    (hpc : ∀ j < cd.length, W.toExecutable.addrOf (w + j) = itemAddr c si base (i + j))
    (img : Int → UInt8)
    (hagree : ∀ j < cd.length, imageWord img (itemAddr c si base (i + j)).toInt =
      imageWord (@image (M.symMap L G) (sectionUnit c.program si sec) (sectionLayout c si sec base))
        (itemAddr c si base (i + j)).toInt)
    (hW : ∀ j < cd.length, ∀ d',
      Decode.decodeBytes (imageWord img (itemAddr c si base (i + j)).toInt) = some d' →
      W[w + j]? = some (.instr d')) :
    ImageMatch (M.symMap L G) img W w cd := by
  letI := sectionWF c si sec hsec base
  have hlen : ∀ j (hj : j < cd.length), i + j < sec.items.length := fun j hj =>
    (List.getElem?_eq_some_iff.mp (hc j hj)).1
  have hW' : ∀ j (hj : j < cd.length), pcOf W (w + j) = (itemAddr c si base (i + j)).toInt :=
    fun j hj => congrArg Int64.toInt (hpc j hj)
  refine ImageMatch.of_agree (tls_imageMatch_checked M L G null T c si sec hsec base i cd hshape
    hc hsite) (fun j hj => ?_) (fun j hj => ?_) (fun j hj d' hd => ?_)
  · rw [hW' j hj, pcOf_decoded]
    exact (congrArg Int64.toInt (addrOf_unit c si sec hsec base (hlen j hj))).symm
  · rw [hW' j hj]; exact hagree j hj
  · rw [hW' j hj] at hd; exact hW j hj d' hd

/-- **A TLS address in the linked output, from linked-word agreement**: the ELF-facing form of
`address_linked_correct_checked`. `W` is the unit the processor runs from a linked image `img`
(GNU `ld`'s output, say), with its own directives: it holds the access from its own index `w`
at the addresses of the source items from `i` (`hpc`, related by address, so `W` may have, say,
one directive per word), and holds the decode of `img`'s words there (`hW`). The premise that
ties the two links together is **linked-word agreement** (`hagree`): `img`'s words at the access
are the modelled image's. That is not a theorem: `ld` may rewrite the sequence
(docs/ASM-aarch64.md, "Thread-local access": initial-exec past `2 ^ 32` in an executable, a
descriptor beside an initial-exec access in a shared library), and the checker sees one unit
only. No test checks `hagree` itself: the TLS harness (`tests/aarch64/tls/check_tls.py link`) is
an independent oracle, which compares `ld`'s words with expectations it computes itself from the
Arm ARM and the TLS ABI, and it also accepts the relaxed forms, which fail `hagree`. -/
theorem address_linked_correct_agree (M : LinkModel) (cm : CodeModel) (syms : List Symbol)
    (sym : Kraken.Label) (dst tmp : XReg) (iePic : Bool)
    (hm : (Tls.access cm syms sym dst tmp iePic).model = .localExec ∨
      (Tls.access cm syms sym dst tmp iePic).model = .initialExec)
    (L G : Kraken.Label → Option Int) (null : Kraken.Label → Bool)
    (T : Kraken.Label → Int → Int → Option Int) (c : CheckedProgram) (si : Nat) (sec : Section)
    (hsec : c.program.sections[si]? = some sec) (base : Int64) (i : Nat)
    (hc : ∀ j (hj : j < (Tls.access cm syms sym dst tmp iePic).code.length),
      sec.items[i + j]? = some (.kraken (Tls.access cm syms sym dst tmp iePic).code[j]))
    (hsite : ∀ j (hj : j < (Tls.access cm syms sym dst tmp iePic).code.length) d frag,
      (Tls.access cm syms sym dst tmp iePic).code[j] = .instr d → Encode.encode d = .ok frag →
      ∀ f ∈ frag.fixups, ∃ x,
        M.relocSym null T f.addend ((itemAddr c si base (i + j)).toInt + f.offset) f.kind
          f.symbol = some x ∧
        f.kind.InRange (x + f.addend) ((itemAddr c si base (i + j)).toInt + f.offset) ∧
        (x + f.addend) % f.kind.lo12Scale = 0)
    (W : Code) [WellFormedLayout W] (h4W : A64Layout W) (w : Nat)
    (hpc : ∀ j < (Tls.access cm syms sym dst tmp iePic).code.length,
      W.toExecutable.addrOf (w + j) = itemAddr c si base (i + j))
    (img : Int → UInt8)
    (hagree : ∀ j < (Tls.access cm syms sym dst tmp iePic).code.length,
      imageWord img (itemAddr c si base (i + j)).toInt =
        imageWord (@image (M.symMap L G) (sectionUnit c.program si sec)
          (sectionLayout c si sec base)) (itemAddr c si base (i + j)).toInt)
    (hW : ∀ j < (Tls.access cm syms sym dst tmp iePic).code.length, ∀ d',
      Decode.decodeBytes (imageWord img (itemAddr c si base (i + j)).toInt) = some d' →
      W[w + j]? = some (.instr d'))
    (R : SymbolResolver) (lv : WellFormedLayout (staticAccess M cm syms sym dst tmp iePic).prog)
    (A : Kraken.Label → Int64) (th : ThreadTls) (s : MachineData)
    (hs : (staticAccess M cm syms sym dst tmp iePic).pre lv A th s)
    (hg : (Tls.access cm syms sym dst tmp iePic).model = .initialExec → (M.gottprel sym).isSome) :
    let a := Tls.access cm syms sym dst tmp iePic
    Step.Run R W (fun st =>
        StaticPost M th sym a.result 0
          (itemAddr c si base i + Int64.ofNat (4 * a.code.length)) s st ∧
          a.clobbers.Agree s st.data)
      ⟨s, itemAddr c si base i⟩ := by
  intro a
  have hpos : 0 < a.code.length := by
    simp only [a, Tls.access]
    cases Tls.model cm syms sym iePic <;>
      simp [Emit.tlsAddrSeq, Emit.localExecSeq, Emit.initialExecSeq, Emit.descriptorSeq]
  have h := address_linked_correct_of_image M cm syms sym dst tmp iePic hm L G W h4W w img
    (imageMatch_agree M L G null T c si sec hsec base i _ (tlsAddrSeq_tlsWord _ sym dst tmp) hc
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
    (hsec : c.program.sections[si]? = some sec) (base : Int64) (i : Nat)
    (hc : ∀ j (hj : j < (Emit.descriptorSeq sym dst).length),
      sec.items[i + j]? = some (.kraken (Emit.descriptorSeq sym dst)[j]))
    (hsite : ∀ j (hj : j < (Emit.descriptorSeq sym dst).length) d frag,
      (Emit.descriptorSeq sym dst)[j] = .instr d → Encode.encode d = .ok frag →
      ∀ f ∈ frag.fixups, ∃ x,
        M.relocSym null T f.addend ((itemAddr c si base (i + j)).toInt + f.offset) f.kind
          f.symbol = some x ∧
        f.kind.InRange (x + f.addend) ((itemAddr c si base (i + j)).toInt + f.offset) ∧
        (x + f.addend) % f.kind.lo12Scale = 0)
    (W : Code) [WellFormedLayout W] (h4W : A64Layout W) (w : Nat)
    (hpc : ∀ j < (Emit.descriptorSeq sym dst).length,
      W.toExecutable.addrOf (w + j) = itemAddr c si base (i + j))
    (img : Int → UInt8)
    (hagree : ∀ j < (Emit.descriptorSeq sym dst).length,
      imageWord img (itemAddr c si base (i + j)).toInt =
        imageWord (@image (M.symMap L G) (sectionUnit c.program si sec)
          (sectionLayout c si sec base)) (itemAddr c si base (i + j)).toInt)
    (hW : ∀ j < (Emit.descriptorSeq sym dst).length, ∀ d',
      Decode.decodeBytes (imageWord img (itemAddr c si base (i + j)).toInt) = some d' →
      W[w + j]? = some (.instr d'))
    (R : SymbolResolver) (th : ThreadTls) (fn arg : Int64) (n : Nat) (R' : DataMem → Prop)
    (Lp : BitVec 64 → Prop) (s : MachineData) (hd : (M.tlsdesc sym).isSome)
    (hs : M.TlsDescReady th sym fn arg n R' Lp s) :
    let ret := itemAddr c si base i + 16
    Step.Run R W (fun st => M.TlsDescEntry th sym fn arg ret n R' Lp st ∧
        st.data.regs.X1 = fn.toUInt64 ∧
        ({ xregs := [.X0, .X1, .X30] } : Clobbers).Agree s st.data ∧ memory st.data = memory s ∧
        ∀ th' t', M.TlsDescRet th th' sym fn arg ret n R' Lp st t' →
          Step.Run R W (fun st' =>
              st'.pc = itemAddr c si base i + 24 ∧
              (∃ a, M.tlsAddr th' sym = some a ∧ st'.data.regs.getXReg dst = a.toUInt64) ∧
              (descClobbers dst).Agree s st'.data ∧ memory st'.data = memory t'.data) t')
      ⟨s, itemAddr c si base i⟩ := by
  intro ret
  have hpos : 0 < (Emit.descriptorSeq sym dst).length := by simp [Emit.descriptorSeq]
  have h := generalDynamic_linked_runs_of_image M L G sym dst W h4W w img
    (imageMatch_agree M L G null T c si sec hsec base i _ (descriptorSeq_tlsWord sym dst) hc
      hsite W w hpc img hagree hW) R th fn arg n R' Lp s hd hs
  have e := hpc 0 hpos
  rw [Nat.add_zero] at e
  rw [e] at h
  exact h

end TlsChecked

end AArch64Asm.Link
