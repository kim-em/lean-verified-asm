/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Atomic.Branches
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
* **The branch checks reject mutants** (`AArch64Asm.Atomic.Branches`): an `lse`
  compare-exchange or a weak baseline one without its slot store, with a dead copy of its
  compare-and-swap or store-exclusive branched over before the real one (which the matrix
  check accepts), with its only copy branched over (abstract reachability), or with an outcome
  that can only loop (no abstract exit); and a 16-byte `lse` store as a single `casp`. The
  unmutated rows pass (`rosterLseCasOk_eq`, `rosterWeakOk_eq`, `roster16LoadOk_eq`), and so do
  suffixes that loop concretely but exit abstractly: the claims are for a run that reaches the
  end.
* **The branch corollaries apply**: an `lse` compare-exchange's mismatch, a narrow weak baseline
  one's failed store-exclusive (with the slot unchanged when the object equals the expected value),
  and the single-`casp` load's empty log, both ways, with its exact node list; and the prefix
  corollaries, with no step past the branching instruction.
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

/-! The branch checks, unmutated and mutated: without the slot store, a mismatch outcome no
longer reaches its exit. -/

/-- No slot store. -/
def noSlotStore (sh : Shape) : Shape := sh.filter fun l => !(l matches .str _ _ (.x .E))

#guard match key? .casStrong true with
  | some k => lseCasOk (cfgOf k) (armShape k) && !lseCasOk (cfgOf k) (noSlotStore (armShape k))
  | none => false
#guard match key16? .casStrong true with
  | some k => lseCasOk (cfg16Of k) (armShape16 k) &&
      !lseCasOk (cfg16Of k) ((armShape16 k).filter fun l => !(l matches .stp ..))
  | none => false
#guard match key? .casWeak false true with
  | some k => weakSpuriousOk (cfgOf k) (armShape k) &&
      !weakSpuriousOk (cfgOf k) (noSlotStore (armShape k))
  | none => false
/-- A dead copy of the first line satisfying `p`, skipped by a branch, before the shape. -/
def deadFirst (p : Line → Bool) (sh : Shape) : Shape :=
  match sh.find? p with
  | some l => [.b .R, l, .label .R] ++ sh
  | none => sh

-- A dead compare-and-swap or store-exclusive before the real one: the matrix check still
-- passes, but the branch checks reject it, so they cannot select an unreachable instruction.
#guard match key? .casStrong true with
  | some k => check (cfgOf k) (deadFirst Line.isCas (armShape k)) (matrix k) &&
      !lseCasOk (cfgOf k) (deadFirst Line.isCas (armShape k))
  | none => false
#guard match key16? .casStrong true with
  | some k => !lseCasOk (cfg16Of k) (deadFirst Line.isCas (armShape16 k))
  | none => false
#guard match key? .casWeak false true with
  | some k => check (cfgOf k) (deadFirst Line.isStx (armShape k)) (matrix k) &&
      !weakSpuriousOk (cfgOf k) (deadFirst Line.isStx (armShape k))
  | none => false

-- The instruction's only copy, skipped by a branch to the end: this isolates the (abstract)
-- reachability condition, since nothing is duplicated. The reachability is the analyzer's,
-- not a concrete one: a `cmp A, A; b.eq` self-loop before the instruction leaves an infeasible
-- fall-through in the certificate, and the checks accept that.
#guard match key? .casStrong true with
  | some k => !lseCasOk (cfgOf k) (.b .Z :: armShape k)
  | none => false
#guard match key16? .casStrong true with
  | some k => !lseCasOk (cfg16Of k) (.b .Z :: armShape16 k)
  | none => false
#guard match key? .casWeak false true with
  | some k => !weakSpuriousOk (cfgOf k) (.b .Z :: armShape k)
  | none => false

-- An outcome whose every continuation loops has no abstract exit, so it is rejected: the `lse`
-- compare-exchange's mismatches through a self-loop before the end, and the weak baseline one's
-- failed store-exclusive, which reaches the failure tail with Z set, through `b.eq F` there.
#guard match key? .casStrong true with
  | some k => !lseCasOk (cfgOf k) ((armShape k).dropLast ++ [.label .R, .b .R, .label .Z])
  | none => false
#guard match key? .casWeak false true with
  | some k => !weakSpuriousOk (cfgOf k) ((armShape k).flatMap fun l =>
      if l matches .label .F then [l, .bcond .EQ .F] else [l])
  | none => false

-- Accepted, and fine: the end witness is abstract. A `R:; cmp A, A; b.eq R` self-loop after the
-- `lse` compare-exchange's `b.eq Z` makes every concrete mismatch run loop before the slot
-- store, but the analyzer forgets the `cmp` result, so it keeps the fall-through and both the
-- matrix check and `lseCasOk` accept the mutant. The corollaries stay sound on it: they assume a
-- run that reaches the end (`tail_exit`), and no concrete mismatch run does.
#guard match key? .casStrong true with
  | some k =>
    let sh := (armShape k).flatMap fun l =>
      if l matches .bcond .EQ .Z then [l, .label .R, .cmp .b8 (.x .A) (.x .A), .bcond .EQ .R]
      else [l]
    check (cfgOf k) sh (matrix k) && lseCasOk (cfgOf k) sh
  | none => false

-- Likewise accepted for the narrow weak baseline compare-exchange: a `cmp A, E; b.ne F` after
-- `F:` makes the failure tail loop whenever the object's and the slot's addresses differ, so a
-- failed store-exclusive's concrete run never reaches the end; the analyzer forgets the `cmp`
-- and keeps the fall-through to the spurious exit. `weakCas_spurious` is about a run that
-- reaches the end, so it says nothing of these runs.
#guard match key? .casWeak false true with
  | some k => weakSpuriousOk (cfgOf k) ((armShape k).flatMap fun l =>
      if l matches .label .F then [l, .cmp .b8 (.x .A) (.x .E), .bcond .NE .F] else [l])
  | none => false

#guard match key16? .load true, key16? .store true with
  | some k, some k' => load16LseShape (armShape16 k) && !load16LseShape (armShape16 k')
  | _, _ => false

/-! The branch corollaries. -/

section Branches

open Effects

variable {p : Path} {s : InlineSpec} [Kraken.WellFormedLayout (s.prog p)] {R : SymbolResolver}
  {F : DataMem → Prop} {s₀ : MachineData} {log : List Writes.Span} {st : MachineState}

/-- A logged prefix ending at an `lse` compare-exchange's compare-and-swap, with no step from
there and no run to the end, has written nothing. -/
example (hv : s.Valid p) (hpre : RowPre p s F s₀) (hk : keyLseCas p s = true)
    (hr : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length)
      ⟨s₀, (s.prog p).toExecutable.addrOf 0⟩ log st)
    (hpc : st.pc = (s.prog p).toExecutable.addrOf ((shapeOf p s).findIdx Line.isCas)) :
    log = [] :=
  lseCas_prefix hv hpre hk hr hpc

/-- Likewise at a narrow weak baseline compare-exchange's store-exclusive. -/
example {w : Width} {sOrd fOrd : Order} {a e des exp obs sr res : XReg}
    {retry fail done : Kraken.Label}
    (hs : s = .compareExchange w true sOrd fOrd a e des exp obs sr res retry fail done)
    (hl : p.lse = false) (hv : s.Valid p) (hpre : RowPre p s F s₀)
    (hr : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length)
      ⟨s₀, (s.prog p).toExecutable.addrOf 0⟩ log st)
    (hpc : st.pc = (s.prog p).toExecutable.addrOf ((shapeOf p s).findIdx Line.isStx)) :
    log = [] :=
  weakCas_prefix hs hl hv hpre hr hpc

/-- On a mismatch, the rest of an `lse` compare-exchange's run writes exactly the slot. -/
example (hv : s.Valid p) (hpre : RowPre p s F s₀) (hk : keyLseCas p s = true)
    (hr : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length)
      ⟨s₀, (s.prog p).toExecutable.addrOf 0⟩ log st)
    (hpc : st.pc = (s.prog p).toExecutable.addrOf ((shapeOf p s).findIdx Line.isCas))
    {ns st₁} (hp : Writes.Path (EffectMachine.eff (M := machine)
      (Executable.withResolver (s.prog p).toExecutable R) st) ns (.next st₁))
    (hch : Writes.Node.choice ∈ ns) {log' st₂}
    (hr' : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length) st₁ log' st₂)
    (hend : st₂.pc = (s.prog p).toExecutable.addrOf (s.prog p).length) :
    log' = (slotWrs (cfgOfSpec p s)).map (ctxOf p s F s₀).span :=
  (lseCas_mismatch hv hpre hk hr hpc hp hch hr' hend).2.1

/-- A weak baseline compare-exchange's failed store-exclusive, when the object holds the
expected value: the end memory is the entry's own assertion, and the slot's bytes are its entry
bytes. -/
example {w : Width} {sOrd fOrd : Order} {a e des exp obs sr res : XReg}
    {retry fail done : Kraken.Label}
    (hs : s = .compareExchange w true sOrd fOrd a e des exp obs sr res retry fail done)
    (hl : p.lse = false) (hv : s.Valid p) {g : CasG w.mem}
    (hg : g.Holds (xval s₀ a) (xval s₀ e) s₀) (hce : g.exp = g.cur)
    (hr : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length)
      ⟨s₀, (s.prog p).toExecutable.addrOf 0⟩ log st)
    (hpc : st.pc = (s.prog p).toExecutable.addrOf ((shapeOf p s).findIdx Line.isStx))
    {ns st₁} (hp : Writes.Path (EffectMachine.eff (M := machine)
      (Executable.withResolver (s.prog p).toExecutable R) st) ns (.next st₁))
    (hf : Writes.Node.pass false ∈ ns) {log' st₂}
    (hr' : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length) st₁ log' st₂)
    (hend : st₂.pc = (s.prog p).toExecutable.addrOf (s.prog p).length) :
    Writes.performed ns = [] ∧
      (st₂.data.dmem =⋆ Cell w.mem (xval s₀ a) g.cur ⋆ Cell w.mem (xval s₀ e) g.exp ⋆ g.F) ∧
      ∀ k, InBytes (xval s₀ e) w.mem.bytes k → st₂.data.dmem[k]? = s₀.dmem[k]? := by
  obtain ⟨-, h0, -, -, hm, hb⟩ := weakCas_spurious hs hl hv hg hr hpc hp hf hr' hend
  exact ⟨h0, hce ▸ hm, hb hce⟩

/-- The single-`casp` load writes nothing exactly on the mismatch without write-back, both
ways, with its raw node list; the other two paths write the object. -/
example (hv : s.Valid p) (hpre : RowPre p s F s₀) (hn : s.narrow = false)
    (hop : (key16Of p s).op = .load) (hlse : (key16Of p s).path.lse = true)
    (hr : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length)
      ⟨s₀, (s.prog p).toExecutable.addrOf 0⟩ log st)
    (hend : st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length) :
    let sp := (ctxOf p s F s₀).span .obj
    ∃ ns, log = Writes.performed ns ∧
      (log = [] → ns = [.exec, .read sp, .write sp, .read sp, .choice]) ∧
      (ns = [.exec, .read sp, .write sp, .read sp, .choice] → log = []) := by
  intro sp
  obtain ⟨ns, -, hl, hiff, -⟩ := load16Lse_nil_iff hv hpre hn hop hlse hr hend
  exact ⟨ns, hl, hiff.mp, hiff.mpr⟩

-- The node lists: the mismatch without write-back performs nothing; with write-back, and the
-- match, perform the object's write.
#guard Writes.performed [.exec, .read ⟨0, 16⟩, .write ⟨0, 16⟩, .read ⟨0, 16⟩, .choice] == [] &&
  Writes.performed [.exec, .read ⟨0, 16⟩, .write ⟨0, 16⟩, .read ⟨0, 16⟩, .choice, .write ⟨0, 16⟩]
    == [⟨0, 16⟩] &&
  Writes.performed [.exec, .read ⟨0, 16⟩, .write ⟨0, 16⟩, .read ⟨0, 16⟩, .write ⟨0, 16⟩]
    == [⟨0, 16⟩]

end Branches

end A64AtomicEffectsTests
