/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Program.X86

/-!
# The constant pool

A program-wide pool of floating-point constants, deduplicated by width and bit pattern.
`Pool.intern` hands back the label of a constant, adding it if it is new; `Pool.sections`
emits the pool: `float`s in `.rodata.cst4` and `double`s in `.rodata.cst8`, mergeable
sections of 4- and 8-byte entries (`SectionFlags.merge` with `entsize`), so the linker may
also merge equal constants across objects. Each entry is its label followed by the constant's
little-endian bytes (`FloatConst.dir`), and the section is aligned to the entry size.

The labels are `pfx ++ toString i` for the `i`-th constant interned (`pfx` defaults to
`.LCP`); the caller chooses a prefix no other label of the program uses.

Proved here: interning a constant already in the pool returns its label and leaves the pool
alone (`intern_of_labelOf?`), so interning the same constant again, at any later point,
returns the same label (`intern_intern`, `labelOf?_intern`); and the emitted pool contains
every interned constant's label directly followed by its bytes, in the section for its width
(`labelOf?_mem_sections`).
-/

@[expose] public section

namespace LeanX86Asm.Const

/-- A `float` or `double`, by its IEEE bit pattern. -/
inductive FloatConst where
  | f32 (bits : UInt32)
  | f64 (bits : UInt64)
  deriving DecidableEq, Repr, Inhabited

namespace FloatConst

/-- The size in bytes: 4 or 8. -/
def size : FloatConst → Nat
  | .f32 _ => 4
  | .f64 _ => 8

/-- The little-endian bytes. -/
def bytes : FloatConst → List UInt8
  | .f32 b => Int.toBytes 4 b.toBitVec.toInt
  | .f64 b => Int.toBytes 8 b.toBitVec.toInt

/-- The pool entry's data directive: the bytes. -/
def dir (c : FloatConst) : _root_.Directive := .byteArray ⟨c.bytes.toArray⟩

/-- `.rodata.cst4`: mergeable 4-byte constants (a custom section: the program layer has no
standard one; its family flags are `.rodata`'s plus merge flags, which the checker allows). -/
def rodataCst4 : SectionName := .custom ".rodata.cst4" { merge := true, entsize := 4 }

/-- The pool section for constants of `size` bytes. -/
def sectionFor (size : Nat) : SectionName :=
  if size = 4 then rodataCst4 else .rodataCst8

/-- The log2 of the alignment for constants of `size` bytes. -/
def log2AlignFor (size : Nat) : Nat := if size = 4 then 2 else 3

end FloatConst

/-- The position of the first `c` in a list. -/
def find (c : FloatConst) : List FloatConst → Option Nat
  | [] => none
  | d :: ds => if d = c then some 0 else (find c ds).map (· + 1)

theorem find_append_of_some {c : FloatConst} :
    ∀ {l : List FloatConst} {i : Nat} (m : List FloatConst), find c l = some i →
      find c (l ++ m) = some i
  | d :: ds, i, m, h => by
    simp only [find, List.cons_append] at h ⊢
    split
    · simp_all
    · simp only [‹¬d = c›, ↓reduceIte] at h
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [find_append_of_some m hj]; rfl

theorem find_append_self {c : FloatConst} :
    ∀ {l : List FloatConst}, find c l = none → find c (l ++ [c]) = some l.length
  | [], _ => by simp [find]
  | d :: ds, h => by
    simp only [find, List.cons_append, List.length_cons] at h ⊢
    split
    · simp_all
    · simp only [‹¬d = c›, ↓reduceIte, Option.map_eq_none_iff] at h
      rw [find_append_self h]; rfl

theorem getElem?_of_find {c : FloatConst} :
    ∀ {l : List FloatConst} {i : Nat}, find c l = some i → l[i]? = some c
  | d :: ds, i, h => by
    simp only [find] at h
    split at h
    · cases h; simp_all
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      simpa using getElem?_of_find hj

/-- The pool: the constants interned so far, in order, and the label prefix. -/
structure Pool where
  pfx : String := ".LCP"
  consts : List FloatConst := []
  deriving Repr, Inhabited

namespace Pool

/-- The label of the `i`-th constant. -/
def label (p : Pool) (i : Nat) : Kraken.Label := p.pfx ++ toString i

/-- The label of `c`, if interned. -/
def labelOf? (p : Pool) (c : FloatConst) : Option Kraken.Label := (find c p.consts).map p.label

/-- **Interning.** The label of `c`, and the pool with `c` added if it was new. -/
def intern (p : Pool) (c : FloatConst) : Kraken.Label × Pool :=
  match find c p.consts with
  | some i => (p.label i, p)
  | none => (p.label p.consts.length, { p with consts := p.consts ++ [c] })

/-- Interning a constant already in the pool returns its label, and changes nothing. -/
theorem intern_of_labelOf? {p : Pool} {c : FloatConst} {l : Kraken.Label}
    (h : p.labelOf? c = some l) : p.intern c = (l, p) := by
  simp only [labelOf?, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  simp [intern, hi]

/-- After interning, the constant is in the pool, at the label returned. -/
theorem labelOf?_intern_self (p : Pool) (c : FloatConst) :
    (p.intern c).2.labelOf? c = some (p.intern c).1 := by
  unfold intern
  split
  · simp [labelOf?, *]
  · simp [labelOf?, label, find_append_self ‹_›]

/-- Interning never moves a constant already there. -/
theorem labelOf?_intern {p : Pool} {c : FloatConst} {l : Kraken.Label} (c' : FloatConst)
    (h : p.labelOf? c = some l) : (p.intern c').2.labelOf? c = some l := by
  unfold intern
  split
  · exact h
  · simp only [labelOf?, Option.map_eq_some_iff] at h ⊢
    obtain ⟨i, hi, rfl⟩ := h
    exact ⟨i, find_append_of_some _ hi, rfl⟩

/-- **Deduplication.** Interning the same constant again returns the same label and leaves the
pool unchanged. -/
theorem intern_intern (p : Pool) (c : FloatConst) :
    (p.intern c).2.intern c = ((p.intern c).1, (p.intern c).2) :=
  intern_of_labelOf? (labelOf?_intern_self p c)

/-- Interning a list of constants in turn. -/
def internAll (p : Pool) : List FloatConst → List Kraken.Label × Pool
  | [] => ([], p)
  | c :: cs =>
    let (l, p') := p.intern c
    let (ls, p'') := p'.internAll cs
    (l :: ls, p'')

/-- The entries of the constants `cs` (the first of index `i`) of size `n`: each label, then
the bytes. -/
def entriesFrom (p : Pool) (n : Nat) : List FloatConst → Nat → List (Item x86_64)
  | [], _ => []
  | c :: cs, i =>
    (if c.size = n then [Item.label (p.label i), Item.kraken (A := x86_64) c.dir] else []) ++
      p.entriesFrom n cs (i + 1)

/-- The pool section for constants of `n` bytes: the alignment, then the entries. -/
def sectionItems (p : Pool) (n : Nat) : List (Item x86_64) :=
  .align (FloatConst.log2AlignFor n) :: p.entriesFrom n p.consts 0

/-- **The emitted pool**: `.rodata.cst4` with the `float`s and `.rodata.cst8` with the
`double`s (a section is omitted when it has no constants). -/
def sections (p : Pool) : List (Section x86_64) :=
  [4, 8].filterMap fun n =>
    if p.consts.any (·.size == n) then
      some ⟨FloatConst.sectionFor n, p.sectionItems n⟩
    else none

theorem infix_entriesFrom (p : Pool) (n : Nat) {c : FloatConst} (hc : c.size = n) :
    ∀ {cs : List FloatConst} {i j : Nat}, cs[j]? = some c →
      [Item.label (p.label (i + j)), Item.kraken (A := x86_64) c.dir] <:+: p.entriesFrom n cs i
  | d :: ds, i, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [entriesFrom, hc, ↓reduceIte, Nat.add_zero]
    exact (List.prefix_append _ _).isInfix
  | d :: ds, i, j + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    have := infix_entriesFrom p n hc (i := i + 1) h
    rw [show i + 1 + j = i + (j + 1) by omega] at this
    exact this.trans (by simp only [entriesFrom]; exact (List.suffix_append _ _).isInfix)

/-- **Every interned constant is in the emitted pool at its label**: in the items of the
section for its size, its label is directly followed by its bytes. -/
theorem labelOf?_mem_sections {p : Pool} {c : FloatConst} {l : Kraken.Label}
    (h : p.labelOf? c = some l) :
    [Item.label l, Item.kraken (A := x86_64) c.dir] <:+: p.sectionItems c.size := by
  simp only [labelOf?, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  have := infix_entriesFrom p c.size rfl (i := 0) (getElem?_of_find hi)
  rw [Nat.zero_add] at this
  exact this.trans (List.suffix_cons _ _).isInfix

end Pool

end LeanX86Asm.Const
