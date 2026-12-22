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
  /-- `(k, sym)`: emit the TLS-descriptor call marker of `sym` (`Item.tlsdescCall`) just before
  directive `k`, after its CFI directives, as for `cfi`. It occupies no bytes and has no
  semantics: it marks directive `k`, the descriptor call's `blr`, for the linker. -/
  tlsdescCalls : List (Nat × Kraken.Label) := []
  /-- What the code may change. Omitting it is a convenience for clobber types that are
  records whose fields all default to "nothing" (`X86Asm.Clobbers`, `AArch64Asm.Clobbers`):
  it is then `{}` (`by exact {}`, elaborated where the fragment is built, at the concrete
  `C`), the empty clobber set. The `Machine` interface has no empty clobber set: a clobber
  type of another shape must give `clobbers` explicitly, and a record type whose defaults
  name something would get a nonempty set. -/
  clobbers : C := by exact {}

namespace Fragment

variable {A : Arch} {C : Type}

/-- One fragment after another. -/
def append [Union C] (a b : Fragment A C) : Fragment A C where
  prog := a.prog ++ b.prog
  cfi := a.cfi ++ b.cfi.map fun (k, c) => (k + a.prog.length, c)
  tlsdescCalls := a.tlsdescCalls ++ b.tlsdescCalls.map fun (k, l) => (k + a.prog.length, l)
  clobbers := a.clobbers ∪ b.clobbers

instance [Union C] : Append (Fragment A C) := ⟨append⟩

/-- The CFI directives to emit before directive `k`. -/
def cfiAt (f : Fragment A C) (k : Nat) : List CfiDirective :=
  (f.cfi.filter (·.1 == k)).map (·.2)

/-- The CFI entries bucketed by position: entry `k` holds `cfiAt f k`, for `k ≤ prog.length`.
One pass over the CFI list. -/
def cfiBuckets (f : Fragment A C) : Array (List CfiDirective) :=
  let n := f.prog.length + 1
  let b := f.cfi.foldl (init := Array.replicate n ([] : List CfiDirective)) fun b (k, c) =>
    if k < n then b.modify k (c :: ·) else b
  b.map List.reverse

/-- The TLS-descriptor call markers bucketed by position, as `cfiBuckets`. -/
def tlsdescCallBuckets (f : Fragment A C) : Array (List Kraken.Label) :=
  let n := f.prog.length + 1
  let b := f.tlsdescCalls.foldl (init := Array.replicate n ([] : List Kraken.Label))
    fun b (k, l) => if k < n then b.modify k (l :: ·) else b
  b.map List.reverse

/-- The fragment as program items, CFI and TLS-descriptor call markers interleaved (at each
position the CFI entries, then the markers, each in list order). Entries beyond the end are
dropped. Linear in the sizes of the program and the two lists. -/
def items (f : Fragment A C) : List (Item A) :=
  let b := f.cfiBuckets
  let t := f.tlsdescCallBuckets
  let at_ (k : Nat) : List (Item A) :=
    (b[k]?.getD []).map .cfi ++ (t[k]?.getD []).map .tlsdescCall
  (f.prog.zipIdx.flatMap fun (d, k) => at_ k ++ [Item.kraken d]) ++
    at_ f.prog.length

end Fragment

end VerifiedAsm
