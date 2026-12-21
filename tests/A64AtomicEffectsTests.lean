/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Effects
import AArch64Asm.Link.Effects

/-!
# The atomic blocks' writes (milestone 20, step 20.22)

The claims are proved (`AArch64Asm.Atomic.Effects`, `AArch64Asm.Link.Effects`), so these tests
check only that the check they rest on is not vacuous, at compile time:

* **The analyzer rejects mutants.** Each `#guard` changes one roster row's matrix or shape and
  checks that `check` then fails: a store's monitor at exit, the write-back exit of an `lse`
  compare-exchange, a weak compare-exchange's spurious failure, a store-exclusive without its
  load-exclusive, a 16-byte compare-exchange's slot write, a slot store in a row with no slot, and
  a `casp` loop whose retry label is gone. The unmutated rows pass (`rosterOk_eq`,
  `roster16Ok_eq`).
* **The register side conditions reject mutants**: a row whose roles repeat, and one whose shape
  writes the object's base.
* **An empty span overlaps nothing**, so it hides no earlier write from `performed`.
* **The equality-frame projection applies** to a libatomic load's return.
* **The block theorems apply** to every valid request, with the matrix of its key.
-/

namespace A64AtomicEffectsTests

open Kraken.AArch64 AArch64Asm AArch64Asm.Atomic AArch64Asm.Atomic.Mapping VerifiedAsm
  VerifiedAsm.Atomic

/-- The first narrow roster key with operation `op` on a path with `lse` as given. -/
def key? (op : Op) (lse : Bool) (weak : Bool := false) : Option Key :=
  roster.find? fun k => k.op == op && k.path.lse == lse && k.path.rcpc == false &&
    (k.op != .casWeak || weak)

/-- The first 16-byte roster key with operation `op` on a path with `lse` as given. -/
def key16? (op : Op16) (lse : Bool) : Option Key16 :=
  roster16.find? fun k => k.op == op && k.path.lse == lse

/-- The narrow check of `k`'s row, with its matrix and shape changed by `fm` and `fs`. -/
def mutant (k? : Option Key) (fm : List AExit → List AExit) (fs : Shape → Shape := id) : Bool :=
  match k? with
  | some k => check (cfgOf k) (fs (armShape k)) (fm (matrix k))
  | none => true

/-- The 16-byte check of `k`'s row, mutated. -/
def mutant16 (k? : Option Key16) (fm : List AExit → List AExit) (fs : Shape → Shape := id) :
    Bool :=
  match k? with
  | some k => check (cfg16Of k) (fs (armShape16 k)) (fm (matrix16 k))
  | none => true

-- The rows exist, and pass unmutated.
#guard (key? .store false).isSome && (key? .casStrong true).isSome &&
  (key? .casWeak false true).isSome
#guard (key? .exchange false).isSome && (key16? .casStrong false).isSome
#guard mutant (key? .store false) id && mutant (key? .casStrong true) id &&
  mutant16 (key16? .casStrong false) id

-- A store that opened the monitor.
#guard !mutant (key? .store false) (·.map fun x => { x with mon := .opened })

-- An `lse` compare-exchange without its write-back exit (`[obj, slot]`).
#guard !mutant (key? .casStrong true) (·.filter fun x => x.log != [.obj, .slot])

-- A weak baseline compare-exchange without its spurious failure.
#guard !mutant (key? .casWeak false true)
  (·.filter fun x => !(x.mon == .opened && x.res == some false))

-- A store-exclusive without its load-exclusive: unsupported.
#guard !mutant (key? .exchange false) id (·.filter fun l => !(l matches .ldx ..))

-- A 16-byte compare-exchange whose mismatch does not store the slot.
#guard !mutant16 (key16? .casStrong false) id (·.filter fun l => !(l matches .stp ..))

-- A slot store in a row with no slot: unsupported.
#guard !mutant (key? .store false) id (· ++ [.str .b8 (.x .V) (.x .E)])

-- A `casp` loop whose retry label is gone: no longer the macro, and its back edge has no
-- target.
#guard !mutant16 (key16? .store true) id fun sh =>
  sh.map fun l => if l matches .label .R then .label .F else l

-- The register side conditions: a repeated role, and a write to the object's base.
#guard match key? .store false with
  | some k => !rowOk (cfgOf k) (armShape k) (keyRoles k ++ [.x .A])
  | none => true
#guard match key? .exchange false with
  | some k => !rowOk (cfgOf k) (armShape k ++ [.mov .W64 (.x .A) (.x .V)]) (keyRoles k)
  | none => true

-- An empty span overlaps nothing, so a later empty write requirement does not hide an earlier
-- write from `performed`.
#guard !Writes.Span.overlaps ⟨4, 4⟩ ⟨0, 8⟩ && !Writes.Span.overlaps ⟨0, 8⟩ ⟨4, 4⟩ &&
  Writes.Span.overlaps ⟨0, 8⟩ ⟨4, 5⟩
#guard (Writes.performed [.write ⟨0, 8⟩, .write ⟨4, 4⟩]).length == 2

/-! The block theorems, for every valid request and layout. -/

example {p : Path} {s : InlineSpec} (hv : s.Valid p) [Kraken.WellFormedLayout (s.prog p)]
    {R : SymbolResolver} {F : DataMem → Prop} {s₀ : MachineData} (hpre : Effects.RowPre p s F s₀)
    {log st}
    (hr : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length)
      ⟨s₀, (s.prog p).toExecutable.addrOf 0⟩ log st)
    (hend : st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length) :
    (∀ sp ∈ log, (Effects.ctxOf p s F s₀).Allowed sp) ∧
      ∃ x ∈ Effects.rowMatrix p s, x.Holds (Effects.ctxOf p s F s₀) log st :=
  ⟨(Effects.block_prefix hv hpre hr).1, Effects.block_exits hv hpre hr hend⟩

/-! The equality-frame projection applies to `load_through`'s return, with `F = Eq m ⋆ F'`. -/

example {A n : Nat} {bs : List UInt8} {o r : BitVec 64} {pd m : Mem 64} {S F' : Mem 64 → Prop}
    {e : Int64} {s : MachineData} {t' : MachineState}
    (hb : s.dmem =⋆ (Kraken.Stack.Reserve A s.regs.SP.toBitVec ⋆
      (Eq (bs.At o) ⋆ Kraken.Stack.Owned n r ⋆ (Eq pd ⋆ (S ⋆ (Eq m ⋆ F'))))))
    (h : Link.LibBack A (Eq (bs.At o) ⋆ Eq (bs.At r) ⋆ (Eq pd ⋆ (S ⋆ (Eq m ⋆ F')))) e s t') :
    ∀ k ∈ m, t'.data.dmem[k]? = s.dmem[k]? :=
  fun _ hk => Link.LibBack.eq_frame hb h hk

end A64AtomicEffectsTests
