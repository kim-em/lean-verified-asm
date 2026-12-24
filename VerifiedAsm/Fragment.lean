/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import VerifiedAsm.Program.Basic

/-!
# Fragments

The code part of a building block, over an architecture `A` and its type of clobber sets `C`:
the Kraken directives (`prog`), the CFI directives and TLS-descriptor call markers to emit
between them (`cfi`, `tlsdescCalls`), and the parts of the machine state the code may change
(`clobbers`). `VerifiedAsm.Verified` adds a proved
contract.
-/

@[expose] public section

namespace VerifiedAsm

/-- The code part of a fragment: directives, CFI, TLS-descriptor call markers, clobbers. -/
structure Fragment (A : Arch) (C : Type) where
  prog : Kraken.Program A.Instr A.Const
  /-- `(k, c)`: emit `c` just before directive `k` (after the last one if `k = prog.length`).
  Entries with the same `k` are emitted in list order. -/
  cfi : List (Nat × CfiDirective) := []
  /-- Every CFI entry is at one of the fragment's own positions: before one of its directives
  or at its end. An entry past the end would not be emitted with the fragment alone, and `++`
  would put it before one of the next fragment's directives, so such a fragment cannot be
  built. -/
  cfi_le : ∀ e ∈ cfi, e.1 ≤ prog.length := by simp
  /-- `(k, sym)`: emit the TLS-descriptor call marker of `sym` (`Item.tlsdescCall`) just before
  directive `k`, after its CFI directives, as for `cfi`. It occupies no bytes and has no
  semantics: it marks directive `k`, the descriptor call's `blr`, for the linker. -/
  tlsdescCalls : List (Nat × Kraken.Label) := []
  /-- Every marker marks one of the fragment's own directives. A marker at or past the end
  would mark whatever directive comes next, and `++` would make it mark one of the next
  fragment's directives, so such a fragment cannot be built. -/
  tlsdescCalls_lt : ∀ m ∈ tlsdescCalls, m.1 < prog.length := by simp
  /-- What the code may change. Omitting it is a convenience for clobber types that are
  records whose fields all default to "nothing" (`X86Asm.Clobbers`, `AArch64Asm.Clobbers`):
  it is then `{}` (`by exact {}`, elaborated where the fragment is built, at the concrete
  `C`), the empty clobber set. The `Machine` interface has no empty clobber set: a clobber
  type of another shape must give `clobbers` explicitly, and a record type whose defaults
  name something would get a nonempty set. -/
  clobbers : C := by exact {}

namespace Fragment

variable {A : Arch} {C : Type}

/-- Fragments with the same directives, CFI, markers and clobbers are equal. -/
theorem ext {a b : Fragment A C} (hp : a.prog = b.prog) (hc : a.cfi = b.cfi)
    (ht : a.tlsdescCalls = b.tlsdescCalls) (hk : a.clobbers = b.clobbers) : a = b := by
  cases a; cases b; subst hp hc ht hk; rfl

/-- A fragment's CFI entries are at positions of any longer program, such as one that extends
it. -/
theorem cfi_le_of_le (f : Fragment A C) {n : Nat} (h : f.prog.length ≤ n) :
    ∀ e ∈ f.cfi, e.1 ≤ n :=
  fun e he => Nat.le_trans (f.cfi_le e he) h

/-- A fragment's markers mark directives of any longer program, such as one that extends it. -/
theorem tlsdescCalls_lt_of_le (f : Fragment A C) {n : Nat} (h : f.prog.length ≤ n) :
    ∀ m ∈ f.tlsdescCalls, m.1 < n :=
  fun m hm => Nat.lt_of_lt_of_le (f.tlsdescCalls_lt m hm) h

/-- The fragment with each directive replaced by its image under `g`, its CFI and markers at
the same positions. -/
def mapProg (g : Kraken.Directive A.Instr A.Const → Kraken.Directive A.Instr A.Const)
    (f : Fragment A C) : Fragment A C :=
  { f with prog := f.prog.map g, cfi_le := by simpa using f.cfi_le,
           tlsdescCalls_lt := by simpa using f.tlsdescCalls_lt }

/-- The fragment with `.cfi_remember_state` before it and `.cfi_restore_state` after it, for
an epilogue in the middle of a function. The code after it then unwinds as the code before it
does only if the fragment's own remember and restore directives are balanced: an unmatched
`.cfi_remember_state` in it would be what the final `.cfi_restore_state` pops, and an unmatched
`.cfi_restore_state` would pop the bracket's own save. The epilogues have none. -/
def bracketState (f : Fragment A C) : Fragment A C :=
  { f with
    cfi := (0, .rememberState) :: f.cfi ++ [(f.prog.length, .restoreState)]
    cfi_le e he := by
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | he | rfl
      · exact Nat.zero_le _
      · exact f.cfi_le e he
      · exact Nat.le_refl _ }

@[simp] theorem bracketState_prog (f : Fragment A C) : f.bracketState.prog = f.prog := rfl
@[simp] theorem bracketState_cfi (f : Fragment A C) :
    f.bracketState.cfi = (0, .rememberState) :: f.cfi ++ [(f.prog.length, .restoreState)] := rfl
@[simp] theorem bracketState_tlsdescCalls (f : Fragment A C) :
    f.bracketState.tlsdescCalls = f.tlsdescCalls := rfl
@[simp] theorem bracketState_clobbers (f : Fragment A C) :
    f.bracketState.clobbers = f.clobbers := rfl

/-- One fragment after another. -/
def append [Union C] (a b : Fragment A C) : Fragment A C :=
  -- `a`'s length once, for both shifts, not once per entry of `b`.
  let n := a.prog.length
  { prog := a.prog ++ b.prog
    cfi := a.cfi ++ b.cfi.map fun (k, c) => (k + n, c)
    cfi_le e he := by
      simp only [n, List.mem_append, List.mem_map, List.length_append] at he ⊢
      rcases he with he | ⟨⟨k, c⟩, hk, rfl⟩
      · exact Nat.le_add_right_of_le (a.cfi_le e he)
      · have := b.cfi_le _ hk
        simp only at this ⊢
        omega
    tlsdescCalls := a.tlsdescCalls ++ b.tlsdescCalls.map fun (k, l) => (k + n, l)
    tlsdescCalls_lt m hm := by
      simp only [n, List.mem_append, List.mem_map, List.length_append] at hm ⊢
      rcases hm with hm | ⟨⟨k, l⟩, hk, rfl⟩
      · exact Nat.lt_add_right _ (a.tlsdescCalls_lt m hm)
      · have := b.tlsdescCalls_lt _ hk
        simp only at this ⊢
        omega
    clobbers := a.clobbers ∪ b.clobbers }

instance [Union C] : Append (Fragment A C) := ⟨append⟩

/-- Each TLS-descriptor call marker's symbol with the directive it marks (`tlsdescCalls_lt`: it
has one). -/
def marks (f : Fragment A C) : List (Kraken.Directive A.Instr A.Const × Kraken.Label) :=
  f.tlsdescCalls.attach.map fun ⟨(k, l), h⟩ => (f.prog[k]'(f.tlsdescCalls_lt _ h), l)

/-- **`++` does not move a marker**: each marker of `a ++ b` marks the directive it marked in
`a` or in `b`, so a check of each part's markers is a check of the whole's. -/
theorem marks_append [Union C] (a b : Fragment A C) : (a ++ b).marks = a.marks ++ b.marks := by
  show (append a b).marks = _
  simp only [marks, append]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_attach, List.getElem_append]
    split
    · rename_i hi
      have := a.tlsdescCalls_lt _ (List.getElem_mem hi)
      simp [hi, this]
    · rename_i hi
      have : ∀ k, ¬k + a.prog.length < a.prog.length := fun k => by omega
      simp [hi, this]

/-- The CFI directives to emit before directive `k`. -/
def cfiAt (f : Fragment A C) (k : Nat) : List CfiDirective :=
  (f.cfi.filter (·.1 == k)).map (·.2)

/-- There are no CFI directives past a fragment's end (`cfi_le`). -/
theorem cfiAt_eq_nil (f : Fragment A C) {k : Nat} (hk : f.prog.length < k) : f.cfiAt k = [] := by
  simp only [cfiAt, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
  intro e he h
  have := f.cfi_le e he
  omega

/-- **`++` does not move a CFI entry**: before each position of `a ++ b` come the CFI
directives `a` put there, then the ones `b` put there. The two fragments share one position,
`a`'s end, which is also `b`'s start: there `a`'s end entries come first, then `b`'s entries at
`0`, all before `b`'s first directive (if any). `a` has nothing past its end (`cfiAt_eq_nil`),
so none of its entries reaches a position after `b`'s first directive. -/
theorem cfiAt_append [Union C] (a b : Fragment A C) (k : Nat) :
    (a ++ b).cfiAt k =
      a.cfiAt k ++ if a.prog.length ≤ k then b.cfiAt (k - a.prog.length) else [] := by
  show (append a b).cfiAt k = _
  simp only [cfiAt, append, List.filter_append, List.map_append]
  congr 1
  split
  · rename_i h
    induction b.cfi with
    | nil => rfl
    | cons e l ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases he : e.1 + a.prog.length = k
      · have : e.1 = k - a.prog.length := by omega
        rw [ite_eq_left (by simpa using he), ite_eq_left (by simpa using this)]
        simp [ih]
      · have : ¬e.1 = k - a.prog.length := by omega
        rw [ite_eq_right (by simpa using he), ite_eq_right (by simpa using this)]
        exact ih
  · rename_i h
    simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_map, beq_iff_eq]
    rintro _ ⟨e, -, rfl⟩
    simp only
    omega

/-- The CFI entries bucketed by position: entry `k` holds `cfiAt f k`, for `k ≤ prog.length`.
Every entry has a bucket (`cfi_le`). One pass over the CFI list. -/
def cfiBuckets (f : Fragment A C) : Array (List CfiDirective) :=
  let b := f.cfi.foldl (init := Array.replicate (f.prog.length + 1) ([] : List CfiDirective))
    fun b (k, c) => b.modify k (c :: ·)
  b.map List.reverse

/-- The TLS-descriptor call markers bucketed by position, as `cfiBuckets`. Every marker has a
bucket (`tlsdescCalls_lt`). -/
def tlsdescCallBuckets (f : Fragment A C) : Array (List Kraken.Label) :=
  let b := f.tlsdescCalls.foldl (init := Array.replicate (f.prog.length + 1) ([] : List Kraken.Label))
    fun b (k, l) => b.modify k (l :: ·)
  b.map List.reverse

/-- The fragment as program items, CFI and TLS-descriptor call markers interleaved (at each
position the CFI entries, then the markers, each in list order). Every entry is at one of the
fragment's positions (`cfi_le`, `tlsdescCalls_lt`), so all of them are emitted. Linear in the
sizes of the program and the two lists. -/
def items (f : Fragment A C) : List (Item A) :=
  let b := f.cfiBuckets
  let t := f.tlsdescCallBuckets
  let at_ (k : Nat) : List (Item A) :=
    (b[k]?.getD []).map .cfi ++ (t[k]?.getD []).map .tlsdescCall
  (f.prog.zipIdx.flatMap fun (d, k) => at_ k ++ [Item.kraken d]) ++
    at_ f.prog.length

end Fragment

end VerifiedAsm
