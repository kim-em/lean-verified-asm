/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.Effects
public import AArch64Asm.Atomic.Spec
public import AArch64Asm.Link.Effects

/-!
# Which choice leads to which exit (milestone 20, step 20.22, D-5)

`block_exits` (`AArch64Asm.Atomic.Effects`) gives every exit of a block as one of its row's
matrix exits, but not which choice of the run led to it. These corollaries say so, for the
three rows whose exits differ by a choice the hardware makes: a compare-and-swap's comparison
and write-back on `lse`, a narrow weak baseline compare-exchange's failed store-exclusive, and the
single-`casp` 16-byte load. Each composes a raw path of the branching step (`RawStep`) with
the run from that step's successor to the end.

* **The suffix traversal** (`analyze_from`, `tail_exit`): from a state abstracted by a step-closed
  set (`StepClosed`) the analyzer's invariant holds along the rest of the run, so when every end
  state of the set reachable from the step's abstract outcome is one exit (`EndsAt`), a run that
  reaches the end ends there. The kernel checks of `EffectsCheck` (`rosterLseCasOk_eq`,
  `roster16LseCasOk_eq`, `rosterWeakOk_eq`, `roster16LoadOk_eq`) supply those sets and shapes, row
  by row.
* **`lseCas_prefix`** and **`lseCas_outcome`** (narrow and 16-byte `lse` compare-exchanges): a
  logged prefix that ends at the shape's one compare-and-swap has written nothing; and for a run
  that goes on to reach the end, that step's raw path decides the rest (`CasOutcome`). With no
  `choice` (a match) it performs the object's write and the run writes nothing more; with a `choice`
  (a mismatch) it performs the object's write under write-back and nothing without, and the rest of
  the run writes exactly the slot, once (16-byte: its two halves). Each case's whole log, `Res` and
  Z are its matrix exit's, and so is the monitor in Kraken's model, which keeps the entry's. That is
  a model fact only: on hardware a mismatching `cas` or `casp` read may clear a reservation the
  block entered with, and the hardware claim is #178's over-approximation relation (the model may
  hold a reservation the hardware has dropped, never the reverse). **`lseCas_mismatch`** is its
  mismatch half.
* **`weakCas_spurious`** (the narrow weak compare-exchange without `lse`; the 16-byte one selects
  with `csel` before its `stxp` and retries a failed one): for a run that reaches the shape's one
  store-exclusive (a mismatch's `cmp; b.ne` bypasses it), it had written nothing before it
  (`weakCas_prefix`); and when that step fails, for a run that goes on to reach the end, the failed
  store-exclusive, under either `Access` choice, performs nothing, and the rest of the run writes
  exactly the slot: the spurious exit, `Res` 0 and Z set. By the block's contract (`casWeakV`), with
  `Res` 0, the object and the slot both end holding the object's entry value, so when that is the
  expected value every byte of the slot is as at entry. That two-cell result is Kraken's
  sequential model's: on hardware another PE may store to the object between the `ldxr` and the
  `stxr`.
* **`load16Lse_nil_iff`**: a run of the single-`casp` load that reaches the end is its one step, and
  it logs nothing exactly when that step is the mismatch without write-back; otherwise it logs the
  object once.

The Boolean checks `lseCasOk` and `weakSpuriousOk` also require that a certificate state reaches
the branching instruction (abstract reachability), and that it is the shape's only one of its
kind; `lseCas_unique` and `weakCas_unique` export the uniqueness, so no dead copy before it is
selected. Every exit and tail claim here is for a run that reaches the end: the checks' end
witnesses are abstract, and a checked suffix whose concrete runs all loop says nothing.

Existence of a run for each case is per instruction (`RawStep.casW_paths`,
`RawStep.caspIns_paths`, `RawStep.stxW_paths`); block-level existence is not claimed. The counts
are Kraken's sequential model's (docs/ASM-aarch64.md, "Note for step 20.22 (the write matrix,
proved)").
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Writes VerifiedAsm.Atomic
open Std.ExtHashMap

@[expose] public section

namespace AArch64Asm.Atomic.Effects

open Mapping RawStep AArch64Asm.Interp Ctx

/-! ## The checks, unpacked -/

theorem certificate_closed {cfg : Cfg} {sh : Shape} {S : List AState}
    (h : certificate cfg sh = some S) : Closed cfg sh S = true := by
  unfold certificate at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem endsAt_spec {cfg : Cfg} {sh : Shape} {b : AState} {x : AExit}
    (h : EndsAt cfg sh b x = true) :
    ∃ S, suffixFrom cfg sh b = some S ∧ StepClosed cfg sh S = true ∧ b ∈ S ∧
      (∃ e ∈ S, e.pc = sh.length) ∧
      ∀ e ∈ S, e.pc = sh.length → toExit e = x := by
  unfold EndsAt at h
  split at h
  · rename_i S hS
    have hsuf := hS
    unfold suffixFrom at hS
    split at hS
    · split at hS
      · rename_i hc
        cases hS
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', beq_iff_eq] at h
        refine ⟨S, hsuf, hc.2, hc.1, ?_, fun e he hpc => ?_⟩
        · obtain ⟨e, he, hend⟩ := h.1
          exact ⟨e, he, by simpa [Mapping.atEnd] using hend⟩
        rcases h.2 e he with h | h
        · simp [Mapping.atEnd, hpc] at h
        · exact h
      · cases hS
    · cases hS
  · cases h

/-- **The first line satisfying `p` is the only one**, when none after it does. -/
theorem findIdx_unique {α : Type} {p : α → Bool} {l : List α}
    (h : (l.drop (l.findIdx p + 1)).all (fun x => !p x) = true) {j : Nat} {x : α}
    (hj : l[j]? = some x) (hp : p x = true) : j = l.findIdx p := by
  obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  rcases Nat.lt_trichotomy j (l.findIdx p) with hlt | heq | hgt
  · have := List.not_of_lt_findIdx hlt
    simp_all
  · exact heq
  · have hm : l[j] ∈ l.drop (l.findIdx p + 1) := by
      rw [List.mem_iff_getElem?]
      exact ⟨j - (l.findIdx p + 1), by rw [List.getElem?_drop]; simp [Nat.add_sub_cancel' hgt]⟩
    have := List.all_eq_true.mp h _ hm
    simp_all

theorem lseCasOk_spec {cfg : Cfg} {sh : Shape} (h : lseCasOk cfg sh = true) :
    (∃ l, sh[sh.findIdx Line.isCas]? = some l ∧ l.isCas = true) ∧
      (∀ j l, sh[j]? = some l → l.isCas = true → j = sh.findIdx Line.isCas) ∧
      ∃ S, certificate cfg sh = some S ∧ ∀ a ∈ S, a.pc ≠ sh.findIdx Line.isCas ∧
        ∀ m, macroAt cfg sh a.pc = some m → (m = .casHead ∨ m = .caspHead16) ∧ a.log = [] ∧
          a.mon = .entry ∧ ∀ b ∈ m.post a, EndsAt cfg sh b (headExit cfg b) = true := by
  unfold lseCasOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hi, hu⟩, h⟩ := h
  refine ⟨?_, fun j l hj hl => findIdx_unique hu hj hl, ?_⟩
  · cases hl : sh[sh.findIdx Line.isCas]? with
    | none => rw [hl] at hi; cases hi
    | some l => rw [hl] at hi; exact ⟨l, rfl, hi⟩
  · split at h
    · rename_i S hS
      simp only [Bool.and_eq_true] at h
      refine ⟨S, hS, fun a ha => ?_⟩
      have := List.all_eq_true.mp h.2 a ha
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
      refine ⟨this.1, fun m hm => ?_⟩
      have h2 := this.2
      rw [hm] at h2
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h2
      exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
    · cases h

theorem weakSpuriousOk_spec {cfg : Cfg} {sh : Shape} (h : weakSpuriousOk cfg sh = true) :
    (∃ l, sh[sh.findIdx Line.isStx]? = some l ∧ l.isStx = true) ∧
      (∀ j l, sh[j]? = some l → l.isStx = true → j = sh.findIdx Line.isStx) ∧
      ∃ S, certificate cfg sh = some S ∧ ∀ a ∈ S, macroAt cfg sh a.pc = none ∧
        (a.pc = sh.findIdx Line.isStx → ∃ b₁ b₂, Mapping.step cfg sh a = some [b₁, b₂] ∧
          a.log = [] ∧ b₁.log = [.obj] ∧ b₂.log = [] ∧
          EndsAt cfg sh b₂ spuriousExit = true) := by
  unfold weakSpuriousOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hi, hu⟩, h⟩ := h
  refine ⟨?_, fun j l hj hl => findIdx_unique hu hj hl, ?_⟩
  · cases hl : sh[sh.findIdx Line.isStx]? with
    | none => rw [hl] at hi; cases hi
    | some l => rw [hl] at hi; exact ⟨l, rfl, hi⟩
  · split at h
    · rename_i S hS
      simp only [Bool.and_eq_true] at h
      refine ⟨S, hS, fun a ha => ?_⟩
      have := List.all_eq_true.mp h.2 a ha
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
      refine ⟨this.1, fun hpc => ?_⟩
      rcases this.2 with h' | h'
      · exact absurd hpc h'
      · split at h'
        · rename_i b₁ b₂ hs
          simp only [Bool.and_eq_true, beq_iff_eq] at h'
          exact ⟨b₁, b₂, hs, h'.1.1.1, h'.1.1.2, h'.1.2, h'.2⟩
        · cases h'
    · cases h

/-- The abstract state's exit holds of the states it abstracts. -/
theorem Ctx.Gamma.holds {X : Ctx} {addr : Nat → Int64} {a : AState} {log : List Span}
    {st : MachineState} (hγ : X.Gamma addr a log st) : (toExit a).Holds X log st :=
  ⟨hγ.log, hγ.mon, hγ.res, hγ.z⟩

/-! ## The suffix traversal -/

section Suffix

variable {X : Ctx} {L' : Mapping.Labels} [lay : WellFormedLayout (render X.sh X.ρ L')]
  {R : SymbolResolver}

/-- **The rest of the run from an abstracted outcome**: if every end reachable from `b` is the
exit `x`, a run from a state `b` abstracts, with its writes so far allowed, that reaches the end
(`hend`) ends at `x`. It assumes the run reaches the end: `EndsAt`'s end witness is abstract, and
says nothing of whether a concrete run from `b` terminates. -/
theorem tail_exit (H : X.Hyp) {b : AState} {x : AExit} (hb : EndsAt X.cfg X.sh b x = true)
    {log₀ : List Span} {x₁ : MachineState} (hal : ∀ sp ∈ log₀, X.Allowed sp)
    (hγ : X.Gamma (X.addr L') b log₀ x₁) {log : List Span} {st : MachineState}
    (hr : ReachW machine (X.exe L' R) (X.atEnd L') x₁ log st) (hend : X.atEnd L' st) :
    x.Holds X (log₀ ++ log) st := by
  obtain ⟨S, -, hS, hbS, -, hex⟩ := endsAt_spec hb
  obtain ⟨e, he, hpc, hγe⟩ := Inv.exit hS (analyze_from H hS ⟨hal, b, hbS, .inl hγ⟩ hr) hend
  rw [← hex e he hpc]
  exact hγe.holds

theorem cancel_log {log₀ log : List Span} {l₀ l : List Wr} (h₀ : log₀ = l₀.map X.span)
    (h : log₀ ++ log = (l₀ ++ l).map X.span) : log = l.map X.span := by
  rw [List.map_append, ← h₀] at h
  exact List.append_cancel_left h

end Suffix

/-! ## The `lse` compare-exchange -/

/-- **The outcomes of an `lse` compare-and-swap step** `ns`, with the rest of the run's writes
`log'` and the whole run's `full`, for a run that reaches the end at `st`: a match (no `choice`)
writes the object and nothing more; a mismatch writes the object under write-back and nothing
without, then the slot (16-byte: its halves). Each is its matrix exit. -/
def CasOutcome (X : Ctx) (ns : List Node) (log' full : List Span) (st : MachineState) : Prop :=
  (Node.choice ∉ ns ∧ performed ns = [X.span .obj] ∧ log' = [] ∧
      AExit.Holds { log := [.obj], mon := .entry, res := some true, z := some true } X full st) ∨
    (Node.choice ∈ ns ∧ performed ns = [X.span .obj] ∧ log' = (slotWrs X.cfg).map X.span ∧
      AExit.Holds
        { log := .obj :: slotWrs X.cfg, mon := .entry, res := some false, z := some false } X
        full st) ∨
    (Node.choice ∈ ns ∧ performed ns = [] ∧ log' = (slotWrs X.cfg).map X.span ∧
      AExit.Holds { log := slotWrs X.cfg, mon := .entry, res := some false, z := some false } X
        full st)

section LseCas

variable {X : Ctx} {L' : Mapping.Labels} [lay : WellFormedLayout (render X.sh X.ρ L')]
  {R : SymbolResolver}

/-- **A compare-exchange head's outcome decides the rest**: from the head's abstract outcome
`b` (the match, or a mismatch with or without write-back), reached with `log₀` after the
compare-and-swap's `performed ns`, a run that reaches the end ends at `b`'s exit. -/
theorem head_outcome (H : X.Hyp) {a : AState} {m : Macro} (hm : m = .casHead ∨ m = .caspHead16)
    (hlog : a.log = []) (hposts : ∀ b ∈ m.post a, EndsAt X.cfg X.sh b (headExit X.cfg b) = true)
    {b : AState} (hb : b ∈ m.post a) {ns : List Node} {log₀ : List Span} {x₁ : MachineState}
    (hal : ∀ sp ∈ log₀, X.Allowed sp) (hγ : X.Gamma (X.addr L') b log₀ x₁)
    (hns : log₀ = performed ns) (hch : Node.choice ∈ ns ↔ b.z ≠ some true)
    {log : List Span} {st : MachineState}
    (hr : ReachW machine (X.exe L' R) (X.atEnd L') x₁ log st) (hend : X.atEnd L' st) :
    CasOutcome X ns log (log₀ ++ log) st := by
  have hx := tail_exit H (hposts b hb) hal hγ hr hend
  have hl := cancel_log hγ.log hx.1
  have hpost : Macro.post a m =
      [{ a with pc := a.pc + m.len, log := a.log ++ [.obj], z := some true },
        { a with pc := a.pc + m.len, log := a.log ++ [.obj], z := some false },
        { a with pc := a.pc + m.len, z := some false }] := by
    rcases hm with rfl | rfl <;> rfl
  rw [hpost] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
    simp only [headExit, hlog, List.nil_append, beq_self_eq_true, ite_true,
      List.append_nil] at hx hl hch ⊢
  · refine .inl ⟨by simpa using hch, ?_, hl, hx⟩
    rw [← hns, hγ.log, hlog]; rfl
  · refine .inr (.inl ⟨by simpa using hch, ?_, hl, hx⟩)
    rw [← hns, hγ.log, hlog]; rfl
  · refine .inr (.inr ⟨by simpa using hch, ?_, hl, hx⟩)
    rw [← hns, hγ.log, hlog]; rfl

/-- **A run's first step** from a state short of the end. -/
theorem peel {x st : MachineState} {log : List Span}
    (hr : ReachW machine (X.exe L' R) (X.atEnd L') x log st) (hend : X.atEnd L' st)
    (hx : ¬ X.atEnd L' x) :
    ∃ ns x₁ log', Writes.Path (EffectMachine.eff (M := machine) (X.exe L' R) x) ns (.next x₁) ∧
      ReachW machine (X.exe L' R) (X.atEnd L') x₁ log' st ∧ log = performed ns ++ log' := by
  rcases hr.first with ⟨-, rfl⟩ | ⟨ns, x₁, log', -, hp, hr₁, rfl⟩
  · exact absurd hend hx
  · exact ⟨ns, x₁, log', hp, hr₁, rfl⟩

/-- **The `lse` compare-exchange, for any context**: a run from the block's entry that reaches
its compare-and-swap has written nothing, and for a run that goes on to reach the end, that
step's path `ns` decides the rest of the run (`CasOutcome`). -/
theorem lseCas_ctx (H : X.Hyp) (hok : lseCasOk X.cfg X.sh = true) (hc : X.Cells X.s₀.dmem)
    {log : List Span} {st : MachineState}
    (hr : ReachW machine (X.exe L' R) (X.atEnd L') ⟨X.s₀, X.addr L' 0⟩ log st)
    (hpc : st.pc = X.addr L' (X.sh.findIdx Line.isCas)) {ns : List Node} {st₁ : MachineState}
    (hp : Writes.Path (EffectMachine.eff (M := machine) (X.exe L' R) st) ns (.next st₁))
    {log' : List Span} {st₂ : MachineState}
    (hr' : ReachW machine (X.exe L' R) (X.atEnd L') st₁ log' st₂) (hend : X.atEnd L' st₂) :
    log = [] ∧ CasOutcome X ns log' (log ++ performed ns ++ log') st₂ := by
  obtain ⟨⟨l, hl, hcas⟩, -, S, hcert, hS⟩ := lseCasOk_spec hok
  have hcl := certificate_closed hcert
  have hnl : l.isLabel = false := by cases l <;> simp_all [Line.isCas, Line.isLabel]
  rcases Inv.locate (closed_steps hcl) (analyze_sound H hcl hc hr) hl hnl hpc with
    ⟨a, ha, hai, -⟩ | ⟨a, ha, m, j, hm, haj, hIn⟩
  · exact absurd hai (hS a ha).1
  obtain ⟨hmk, hlog, -, hposts⟩ := (hS a ha).2 m hm
  rw [← haj] at hl hpc
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = X.addr L' (a.pc + j) := hpc
  rcases hmk with rfl | rfl
  · obtain ⟨w, ac, rl, hobj, -, hz, h0, h1, h2, h3⟩ := macroAt_casHead hm
    obtain ⟨w', hz', hI⟩ := hIn
    obtain rfl : w' = w := by rw [hz] at hz'; cases hz'; rfl
    have hj : j = 1 ∨ j = 2 ∨ j = 3 := by
      match j, hI with
      | 1, _ => exact .inl rfl
      | 2, _ => exact .inr (.inl rfl)
      | 3, _ => exact .inr (.inr rfl)
    obtain rfl : j = 2 := by
      rcases hj with rfl | rfl | rfl
      · rw [h1] at hl; cases hl; cases hcas
      · rfl
      · rw [h3] at hl; cases hl; cases hcas
    have hne : X.ρ.x .Exp ≠ X.ρ.x .Obs :=
      H.ne (r := .x .Exp) (r' := .x .Obs) (roles_of (j := 0) h0 (by simp [Line.regs]))
        (roles_of (j := 1) h1 (by simp [Line.regs])) (by decide)
    obtain rfl : log = [] := by rw [hI.1.log]; simp [hlog]
    rw [eff_line h2 rfl] at hp
    obtain ⟨hreq, hnext⟩ := casHead_cas H hz hobj hne hI h2 hp
    obtain ⟨hI3, hch⟩ := hnext st₁ rfl
    obtain ⟨d₁, pc₁⟩ := st₁
    obtain rfl : pc₁ = X.addr L' (a.pc + 3) := by
      obtain ⟨_, _, hγ3, _⟩ := hI3; exact hγ3.pc
    obtain ⟨ns₂, x₂, log'', hp₂, hr'', rfl⟩ := peel hr' hend (addr_ne_end h3 rfl)
    rw [eff_line h3 rfl] at hp₂
    obtain ⟨-, h⟩ := casHead_cmp H hI3 h3 hp₂
    obtain ⟨b, hb, hγb, rfl, hbz⟩ := h x₂ rfl
    rw [performed_exec, List.append_nil, List.nil_append] at hγb
    have := head_outcome H (.inl rfl) hlog hposts hb
      (fun sp h => hreq sp (performed_sub_required ns sp h)) hγb rfl
      (by rw [hbz, hch]; simp) hr'' hend
    simpa [performed_exec] using this
  · obtain ⟨ac, rl, hobj, -, hz, -, h1, h2, h3, h4, h5⟩ := macroAt_caspHead16 hm
    have hap : PairsApart (X.ρ.pair .Obs) (X.ρ.pair .Exp) := by
      have m1 := roles_of (j := 1) h1 (r := .lo .Obs) (by simp [Line.regs])
      have m2 := roles_of (j := 2) h2 (r := .hi .Obs) (by simp [Line.regs])
      have m3 := roles_of (j := 1) h1 (r := .lo .Exp) (by simp [Line.regs])
      have m4 := roles_of (j := 2) h2 (r := .hi .Exp) (by simp [Line.regs])
      exact ⟨H.ne m1 m2 (by decide), H.ne m3 m4 (by decide), H.ne m1 m3 (by decide),
        H.ne m1 m4 (by decide), H.ne m2 m3 (by decide), H.ne m2 m4 (by decide)⟩
    have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
      match j, hIn with
      | 1, _ => exact .inl rfl
      | 2, _ => exact .inr (.inl rfl)
      | 3, _ => exact .inr (.inr (.inl rfl))
      | 4, _ => exact .inr (.inr (.inr (.inl rfl)))
      | 5, _ => exact .inr (.inr (.inr (.inr rfl)))
    obtain rfl : j = 3 := by
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · rw [h1] at hl; cases hl; cases hcas
      · rw [h2] at hl; cases hl; cases hcas
      · rfl
      · rw [h4] at hl; cases hl; cases hcas
      · rw [h5] at hl; cases hl; cases hcas
    have hI : X.CaspHeadInv (X.addr L') a 3 log ⟨d, X.addr L' (a.pc + 3)⟩ := hIn
    obtain rfl : log = [] := by rw [hI.1.log]; simp [hlog]
    rw [eff_line h3 rfl] at hp
    obtain ⟨hreq, hnext⟩ := caspHead_casp H hz hobj hap hI h3 hp
    obtain ⟨hI4, hch⟩ := hnext st₁ rfl
    obtain ⟨d₁, pc₁⟩ := st₁
    obtain rfl : pc₁ = X.addr L' (a.pc + 4) := by
      obtain ⟨_, _, hγ4, _⟩ := hI4; exact hγ4.pc
    obtain ⟨ns₂, x₂, log₂, hp₂, hr₂, rfl⟩ := peel hr' hend (addr_ne_end h4 rfl)
    rw [eff_line h4 rfl] at hp₂
    obtain ⟨-, h⟩ := caspHead_cmp H hI4 h4 hp₂
    obtain ⟨hI5, rfl, hregs⟩ := h x₂ rfl
    obtain ⟨d₂, pc₂⟩ := x₂
    obtain rfl : pc₂ = X.addr L' (a.pc + 5) := by
      obtain ⟨_, _, hγ5, _⟩ := hI5; exact hγ5.pc
    obtain ⟨ns₃, x₃, log₃, hp₃, hr₃, rfl⟩ := peel hr₂ hend (addr_ne_end h5 rfl)
    rw [eff_line h5 rfl] at hp₃
    obtain ⟨-, h⟩ := caspHead_ccmp H hI5 h5 hp₃
    obtain ⟨b, hb, hγb, rfl, hbz⟩ := h x₃ rfl
    rw [performed_exec, List.append_nil, List.append_nil, List.nil_append] at hγb
    have hpv : ∀ r, pval d₂ (X.ρ.pair r) = pval d₁ (X.ρ.pair r) := by
      intro r; simp only [pval, xval, show d₂.regs = d₁.regs from hregs]
    have := head_outcome H (.inr rfl) hlog hposts hb
      (fun sp h => hreq sp (performed_sub_required ns sp h)) hγb rfl
      (by rw [hbz, hch, hpv, hpv]; simp) hr₃ hend
    simpa [performed_exec] using this

/-- **Before the compare-and-swap, nothing is written**, for any context: a logged prefix of a
run from the block's entry that ends at its compare-and-swap has an empty log. -/
theorem lseCas_prefix_ctx (H : X.Hyp) (hok : lseCasOk X.cfg X.sh = true)
    (hc : X.Cells X.s₀.dmem) {log : List Span} {st : MachineState}
    (hr : ReachW machine (X.exe L' R) (X.atEnd L') ⟨X.s₀, X.addr L' 0⟩ log st)
    (hpc : st.pc = X.addr L' (X.sh.findIdx Line.isCas)) : log = [] := by
  obtain ⟨⟨l, hl, hcas⟩, -, S, hcert, hS⟩ := lseCasOk_spec hok
  have hcl := certificate_closed hcert
  have hnl : l.isLabel = false := by cases l <;> simp_all [Line.isCas, Line.isLabel]
  rcases Inv.locate (closed_steps hcl) (analyze_sound H hcl hc hr) hl hnl hpc with
    ⟨a, ha, hai, -⟩ | ⟨a, ha, m, j, hm, haj, hIn⟩
  · exact absurd hai (hS a ha).1
  obtain ⟨hmk, hlog, -, -⟩ := (hS a ha).2 m hm
  rw [← haj] at hl
  rcases hmk with rfl | rfl
  · obtain ⟨w, ac, rl, -, -, -, -, h1, h2, h3⟩ := macroAt_casHead hm
    obtain ⟨w', -, hI⟩ := hIn
    match j, hI, hl with
    | 1, _, hl => rw [h1] at hl; cases hl; cases hcas
    | 2, hI, _ => rw [hI.1.log]; simp [hlog]
    | 3, _, hl => rw [h3] at hl; cases hl; cases hcas
  · obtain ⟨ac, rl, -, -, -, -, h1, h2, h3, h4, h5⟩ := macroAt_caspHead16 hm
    match j, hIn, hl with
    | 1, _, hl => rw [h1] at hl; cases hl; cases hcas
    | 2, _, hl => rw [h2] at hl; cases hl; cases hcas
    | 3, hI, _ => rw [hI.1.log]; simp [hlog]
    | 4, _, hl => rw [h4] at hl; cases hl; cases hcas
    | 5, _, hl => rw [h5] at hl; cases hl; cases hcas

end LseCas

/-- **A prefix claim, rendered**: a claim about every logged prefix ending at line `i` of the
context's rendering transfers to a code equal to it. -/
theorem prefix_render_nil {X : Ctx} {L' : Mapping.Labels} {q : Code} [WellFormedLayout q]
    {R : SymbolResolver} (hq : q = render X.sh X.ρ L') {i : Nat}
    (h : ∀ [WellFormedLayout (render X.sh X.ρ L')] {log : List Span} {st : MachineState},
      ReachW machine (X.exe L' R) (X.atEnd L') ⟨X.s₀, X.addr L' 0⟩ log st →
        st.pc = X.addr L' i → log = [])
    {log : List Span} {st : MachineState}
    (hr : ReachW machine (Executable.withResolver q.toExecutable R)
      (fun st => st.pc = q.toExecutable.addrOf q.length) ⟨X.s₀, q.toExecutable.addrOf 0⟩ log st)
    (hpc : st.pc = q.toExecutable.addrOf i) : log = [] := by
  subst hq
  have hlen : (render X.sh X.ρ L').length = X.sh.length := List.length_map _
  rw [hlen] at hr
  exact h hr hpc

/-- A rendered `lseCas_ctx`, for a code equal to the context's rendering. -/
theorem lseCas_render {X : Ctx} {L' : Mapping.Labels} {q : Code} [WellFormedLayout q]
    {R : SymbolResolver} (hq : q = render X.sh X.ρ L') (H : X.Hyp)
    (hok : lseCasOk X.cfg X.sh = true)
    (hc : X.Cells X.s₀.dmem) {log : List Span} {st : MachineState}
    (hr : ReachW machine (Executable.withResolver q.toExecutable R)
      (fun st => st.pc = q.toExecutable.addrOf q.length) ⟨X.s₀, q.toExecutable.addrOf 0⟩ log st)
    (hpc : st.pc = q.toExecutable.addrOf (X.sh.findIdx Line.isCas)) {ns : List Node}
    {st₁ : MachineState}
    (hp : Writes.Path (EffectMachine.eff (M := machine) (Executable.withResolver q.toExecutable R)
      st) ns (.next st₁))
    {log' : List Span} {st₂ : MachineState}
    (hr' : ReachW machine (Executable.withResolver q.toExecutable R)
      (fun st => st.pc = q.toExecutable.addrOf q.length) st₁ log' st₂)
    (hend : st₂.pc = q.toExecutable.addrOf q.length) :
    log = [] ∧ CasOutcome X ns log' (log ++ performed ns ++ log') st₂ := by
  subst hq
  have hlen : (render X.sh X.ρ L').length = X.sh.length := List.length_map _
  rw [hlen] at hr hr' hend
  exact lseCas_ctx H hok hc hr hpc hp hr' hend

/-! ## The narrow weak baseline compare-exchange -/

section Weak

variable {X : Ctx} {L' : Mapping.Labels} [lay : WellFormedLayout (render X.sh X.ρ L')]
  {R : SymbolResolver}

/-- **A failed store-exclusive, for any context**: a run from the block's entry that reaches
its store-exclusive has written nothing; a raw path `ns` of that step that fails
(`pass false`), under either `Access` choice, performs nothing; and for a run that goes on to
reach the end (`hr'`, `hend`), the rest of the run writes exactly the slot and it ends at the
spurious exit: the monitor open (in Kraken's model), `Res` clear and Z set. A checked failure
tail may loop concretely; this says nothing of such a run. -/
theorem weakCas_ctx (H : X.Hyp) (hok : weakSpuriousOk X.cfg X.sh = true)
    (hc : X.Cells X.s₀.dmem) {log : List Span} {st : MachineState}
    (hr : ReachW machine (X.exe L' R) (X.atEnd L') ⟨X.s₀, X.addr L' 0⟩ log st)
    (hpc : st.pc = X.addr L' (X.sh.findIdx Line.isStx)) {ns : List Node} {st₁ : MachineState}
    (hp : Writes.Path (EffectMachine.eff (M := machine) (X.exe L' R) st) ns (.next st₁))
    (hf : Node.pass false ∈ ns) {log' : List Span} {st₂ : MachineState}
    (hr' : ReachW machine (X.exe L' R) (X.atEnd L') st₁ log' st₂) (hend : X.atEnd L' st₂) :
    log = [] ∧ performed ns = [] ∧ log' = [X.span .slot] ∧
      spuriousExit.Holds X (log ++ performed ns ++ log') st₂ := by
  obtain ⟨⟨l, hl, hstx⟩, -, S, hcert, hS⟩ := weakSpuriousOk_spec hok
  have hcl := certificate_closed hcert
  have hnl : l.isLabel = false := by cases l <;> simp_all [Line.isStx, Line.isLabel]
  obtain ⟨a, ha, hai, hγ⟩ :=
    (Inv.locate (closed_steps hcl) (analyze_sound H hcl hc hr) hl hnl hpc).resolve_right
      (by rintro ⟨a, ha, m, j, hm, -, -⟩; rw [(hS a ha).1] at hm; cases hm)
  obtain ⟨b₁, b₂, hs, hlog, hb1, hb2, hb⟩ := (hS a ha).2 hai
  obtain rfl : log = [] := by rw [hγ.log, hlog]; rfl
  rw [← hai] at hl hpc
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = X.addr L' a.pc := hpc
  rw [eff_line hl hnl] at hp
  simp only [Mapping.step, (hS a ha).1, hl] at hs
  obtain ⟨-, hnext⟩ := ok_line H (labels_ok (X := X) (L' := L')) hγ hl hnl hs hp
  obtain ⟨b, hbm, hγb⟩ := hnext st₁ rfl
  have hpf := performed_of_pass_false hf
  rw [hpf] at hγb
  obtain rfl : b = b₂ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm
    rcases hbm with rfl | rfl
    · have := hγb.log; rw [hb1] at this; cases this
    · rfl
  have hx := tail_exit H hb (fun _ h => by cases h) hγb hr' hend
  refine ⟨rfl, hpf, ?_, by simpa [hpf] using hx⟩
  have := cancel_log (l₀ := []) (by rw [hγb.log, hb2]) hx.1
  simpa [spuriousExit] using this

/-- **Before the store-exclusive, nothing is written**, for any context. -/
theorem weakCas_prefix_ctx (H : X.Hyp) (hok : weakSpuriousOk X.cfg X.sh = true)
    (hc : X.Cells X.s₀.dmem) {log : List Span} {st : MachineState}
    (hr : ReachW machine (X.exe L' R) (X.atEnd L') ⟨X.s₀, X.addr L' 0⟩ log st)
    (hpc : st.pc = X.addr L' (X.sh.findIdx Line.isStx)) : log = [] := by
  obtain ⟨⟨l, hl, hstx⟩, -, S, hcert, hS⟩ := weakSpuriousOk_spec hok
  have hcl := certificate_closed hcert
  have hnl : l.isLabel = false := by cases l <;> simp_all [Line.isStx, Line.isLabel]
  obtain ⟨a, ha, hai, hγ⟩ :=
    (Inv.locate (closed_steps hcl) (analyze_sound H hcl hc hr) hl hnl hpc).resolve_right
      (by rintro ⟨a, ha, m, j, hm, -, -⟩; rw [(hS a ha).1] at hm; cases hm)
  obtain ⟨b₁, b₂, -, hlog, -⟩ := (hS a ha).2 hai
  rw [hγ.log, hlog]; rfl

end Weak

/-! ## The single-`casp` 16-byte load -/

section Load16

variable {X : Ctx} {L' : Mapping.Labels} [lay : WellFormedLayout (render X.sh X.ρ L')]
  {R : SymbolResolver}

/-- **The single-`casp` load, for any context**: a run from the entry to the end is the `casp`'s
one step, along a raw path `ns`; its writes are `ns`'s, and they are none exactly when `ns` is
the mismatch with the write-back skipped. -/
theorem load16_ctx (H : X.Hyp) {ac rl : Bool} (hsh : X.sh = [.casp ac rl .Res .Res (.x .A)])
    (hz : X.cfg.sz = .wide) (hobj : X.cfg.obj = true) (hc : X.Cells X.s₀.dmem)
    {log : List Span} {st : MachineState}
    (hr : ReachW machine (X.exe L' R) (X.atEnd L') ⟨X.s₀, X.addr L' 0⟩ log st)
    (hend : X.atEnd L' st) :
    ∃ ns, Writes.Path (EffectMachine.eff (M := machine) (X.exe L' R) ⟨X.s₀, X.addr L' 0⟩) ns
        (.next st) ∧ log = performed ns ∧
      (log = [] ↔ ns = [.exec, .read (X.span .obj), .write (X.span .obj), .read (X.span .obj),
        .choice]) ∧ (log = [] ∨ log = [X.span .obj]) := by
  have hl0 : X.sh[0]? = some (.casp ac rl .Res .Res (.x .A)) := by rw [hsh]; rfl
  obtain ⟨ns, x₁, log', hp₀, hr₁, rfl⟩ := peel hr hend (addr_ne_end hl0 rfl)
  have hp := hp₀
  rw [eff_line hl0 rfl] at hp
  have hγ := gamma_entry (L' := L') hc
  have hs : lineStep X.cfg X.sh (.casp ac rl .Res .Res (.x .A)) entry =
      some [{ entry with pc := 1, log := [.obj] }, { entry with pc := 1 }] := by
    simp [lineStep, hz, hobj, AState.clob, Line.writes, Line.setsFlags, entry]
  obtain ⟨-, hnext⟩ := ok_casp H hγ hl0 hs hp
  obtain ⟨b, hb, hγb⟩ := hnext x₁ rfl
  have hx₁ : X.atEnd L' x₁ := by
    show x₁.pc = X.addr L' X.sh.length
    have hlen : X.sh.length = 1 := by rw [hsh]; rfl
    rw [hγb.pc, hlen]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> rfl
  obtain ⟨rfl, rfl⟩ := ReachW.of_stop hx₁ hr₁
  refine ⟨ns, hp₀, by simp, ?_⟩
  obtain ⟨hA, ⟨v, Rest, hm⟩, hnw, hal, -⟩ := hγ.objW H hz hobj
  simp only [Tl, render_casp, get_x] at hp
  have hsp : spanOf (xval X.s₀ (X.ρ.x .A)) 16 = X.span .obj := by
    simp only [hA, Ctx.span, Wr.span, Ctx.z, hz]; rfl
  have hns := nodes_caspIns hal hm hnw hp
  simp only [hsp] at hns
  rw [List.append_nil]
  rcases hns with h | h | h <;> rw [h]
  · rw [performed_rmw (by rw [← hsp]; exact spanOf_overlaps_self hnw (by decide))]; simp
  · rw [performed_wb]; simp
  · rw [performed_nowb]; simp

end Load16

section Requests

variable {p : Path} {s : InlineSpec} {F : DataMem → Prop} {s₀ : MachineData} {R : SymbolResolver}
  {log : List Span} {st : MachineState}

/-- A request is an `lse` compare-exchange, narrow or 16-byte: its key's. -/
def keyLseCas (p : Path) (s : InlineSpec) : Bool :=
  if s.narrow then (keyOf p s).lseCas else (key16Of p s).lseCas

theorem lseCas_obj (hk : keyLseCas p s = true) : (cfgOfSpec p s).obj = true := by
  unfold keyLseCas at hk
  unfold cfgOfSpec
  cases hn : s.narrow <;> simp only [hn, Bool.false_eq_true, ite_false, ite_true] at hk ⊢
  · rfl
  · simp only [Key.lseCas, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hk
    simp only [cfgOf, bne_iff_ne, ne_eq]
    rcases hk.1 with h | h <;> rw [h] <;> decide

theorem lseCasOk_of (hv : s.Valid p) (hk : keyLseCas p s = true) :
    lseCasOk (cfgOfSpec p s) (shapeOf p s) = true := by
  unfold keyLseCas at hk
  unfold cfgOfSpec shapeOf
  cases hn : s.narrow <;> simp only [hn, Bool.false_eq_true, ite_false, ite_true] at hk ⊢
  · have hm := (mem_roster16 _).mpr ((legal16_key16Of p hn).trans hv.1)
    simpa [hk] using List.all_eq_true.mp roster16LseCasOk_eq _ hm
  · have hm := (mem_roster _).mpr ((legal_keyOf p hn).trans hv.1)
    simpa [hk] using List.all_eq_true.mp rosterLseCasOk_eq _ hm

/-- **An `lse` compare-exchange's compare-and-swap is its shape's only one**, so
`lseCas_outcome`'s premise at the first one covers every run through a compare-and-swap. -/
theorem lseCas_unique (hv : s.Valid p) (hk : keyLseCas p s = true) {j : Nat} {l : Line}
    (hj : (shapeOf p s)[j]? = some l) (hcas : l.isCas = true) :
    j = (shapeOf p s).findIdx Line.isCas :=
  (lseCasOk_spec (lseCasOk_of hv hk)).2.1 j l hj hcas

/-- **An `lse` compare-exchange writes nothing before its compare-and-swap** (20.22, D-5): every
logged prefix of a valid request's run from its entry, under its precondition, that ends at the
compare-and-swap has an empty log. It needs no step from there, nor a run to the end. -/
theorem lseCas_prefix (hv : s.Valid p) [WellFormedLayout (s.prog p)]
    (hpre : RowPre p s F s₀) (hk : keyLseCas p s = true)
    (hr : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length)
      ⟨s₀, (s.prog p).toExecutable.addrOf 0⟩ log st)
    (hpc : st.pc = (s.prog p).toExecutable.addrOf ((shapeOf p s).findIdx Line.isCas)) :
    log = [] := by
  have hok := lseCasOk_of hv hk
  exact prefix_render_nil (X := ctxOf p s F s₀) (L' := Mapping.labelsOf s) (prog_eq hv.1)
    (fun hr hpc => lseCas_prefix_ctx (hyp_of hv hpre) hok ((hpre (lseCas_obj hk)).2.2.2.2) hr hpc)
    hr hpc

/-- **An `lse` compare-exchange's compare-and-swap decides its exit** (20.22, D-5): a valid
`lse` compare-exchange request (narrow or 16-byte), run from its entry under its precondition,
has written nothing when it reaches its compare-and-swap; and for any raw path `ns` of that step
to a successor `st₁`, and any run from `st₁` to the end, the outcome is `CasOutcome`'s: no
`choice` in `ns` (a match) is the object's write and nothing more, `Res` and Z set; a `choice`
(a mismatch) is the object's write under write-back and none without, then exactly the slot
(16-byte: its two halves), `Res` and Z clear. Nothing is said of a run that does not reach the
end. In Kraken's model the monitor at exit is the
entry's (`CasOutcome`'s `mon := .entry`). That is not a hardware guarantee: Arm permits a
mismatching `cas` or `casp` read to clear a reservation held at entry, even when it skips the
write-back, and the hardware claim is #178's over-approximation relation only. -/
theorem lseCas_outcome (hv : s.Valid p) [WellFormedLayout (s.prog p)] (hpre : RowPre p s F s₀)
    (hk : keyLseCas p s = true)
    (hr : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length)
      ⟨s₀, (s.prog p).toExecutable.addrOf 0⟩ log st)
    (hpc : st.pc = (s.prog p).toExecutable.addrOf ((shapeOf p s).findIdx Line.isCas))
    {ns : List Node} {st₁ : MachineState}
    (hp : Writes.Path (EffectMachine.eff (M := machine)
      (Executable.withResolver (s.prog p).toExecutable R) st) ns (.next st₁))
    {log' : List Span} {st₂ : MachineState}
    (hr' : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length) st₁ log' st₂)
    (hend : st₂.pc = (s.prog p).toExecutable.addrOf (s.prog p).length) :
    log = [] ∧ CasOutcome (ctxOf p s F s₀) ns log' (log ++ performed ns ++ log') st₂ := by
  have hok := lseCasOk_of hv hk
  have hsl : (cfgOfSpec p s).obj = true := lseCas_obj hk
  exact lseCas_render (X := ctxOf p s F s₀) (L' := Mapping.labelsOf s) (prog_eq hv.1)
    (hyp_of hv hpre) hok ((hpre hsl).2.2.2.2) hr hpc hp hr' hend

/-- **An `lse` compare-exchange's mismatch** (20.22, D-5): under `lseCas_outcome`'s premises, so for
a run that reaches the end, a compare-and-swap path with a `choice` (the comparison failed) performs
the object's write under write-back and nothing without; either way the rest of the run writes
exactly the slot (16-byte: its two halves), and the exit is the matrix's mismatch exit, `Res` and Z
clear and, in Kraken's model only (see `lseCas_outcome`), the monitor the entry's. -/
theorem lseCas_mismatch (hv : s.Valid p) [WellFormedLayout (s.prog p)] (hpre : RowPre p s F s₀)
    (hk : keyLseCas p s = true)
    (hr : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length)
      ⟨s₀, (s.prog p).toExecutable.addrOf 0⟩ log st)
    (hpc : st.pc = (s.prog p).toExecutable.addrOf ((shapeOf p s).findIdx Line.isCas))
    {ns : List Node} {st₁ : MachineState}
    (hp : Writes.Path (EffectMachine.eff (M := machine)
      (Executable.withResolver (s.prog p).toExecutable R) st) ns (.next st₁))
    (hch : Node.choice ∈ ns) {log' : List Span} {st₂ : MachineState}
    (hr' : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length) st₁ log' st₂)
    (hend : st₂.pc = (s.prog p).toExecutable.addrOf (s.prog p).length) :
    log = [] ∧ log' = (slotWrs (cfgOfSpec p s)).map (ctxOf p s F s₀).span ∧
      ((performed ns = [(ctxOf p s F s₀).span .obj] ∧
          AExit.Holds
            { log := .obj :: slotWrs (cfgOfSpec p s), mon := .entry, res := some false,
              z := some false } (ctxOf p s F s₀) (performed ns ++ log') st₂) ∨
        (performed ns = [] ∧
          AExit.Holds
            { log := slotWrs (cfgOfSpec p s), mon := .entry, res := some false,
              z := some false } (ctxOf p s F s₀) (performed ns ++ log') st₂)) := by
  obtain ⟨rfl, h⟩ := lseCas_outcome (F := F) hv hpre hk hr hpc hp hr' hend
  rcases h with ⟨hn, -⟩ | ⟨-, h1, h2, h3⟩ | ⟨-, h1, h2, h3⟩
  · exact absurd hch hn
  · exact ⟨rfl, h2, .inl ⟨h1, by simpa using h3⟩⟩
  · exact ⟨rfl, h2, .inr ⟨h1, by simpa using h3⟩⟩

/-- An instruction line's address, in a code equal to the context's rendering, is not the end. -/
theorem render_addr_ne_end {X : Ctx} {L' : Mapping.Labels} {q : Code} [WellFormedLayout q]
    (hq : q = render X.sh X.ρ L') {i : Nat} {l : Line} (hl : X.sh[i]? = some l)
    (hnl : l.isLabel = false) : q.toExecutable.addrOf i ≠ q.toExecutable.addrOf q.length := by
  subst hq
  have hlen : (render X.sh X.ρ L').length = X.sh.length := List.length_map _
  rw [hlen]
  exact addr_ne_end hl hnl

/-- A rendered `weakCas_ctx`, for a code equal to the context's rendering. -/
theorem weakCas_render {X : Ctx} {L' : Mapping.Labels} {q : Code} [WellFormedLayout q]
    (hq : q = render X.sh X.ρ L') (H : X.Hyp) (hok : weakSpuriousOk X.cfg X.sh = true)
    (hc : X.Cells X.s₀.dmem) {log : List Span} {st : MachineState}
    (hr : ReachW machine (Executable.withResolver q.toExecutable R)
      (fun st => st.pc = q.toExecutable.addrOf q.length) ⟨X.s₀, q.toExecutable.addrOf 0⟩ log st)
    (hpc : st.pc = q.toExecutable.addrOf (X.sh.findIdx Line.isStx)) {ns : List Node}
    {st₁ : MachineState}
    (hp : Writes.Path (EffectMachine.eff (M := machine) (Executable.withResolver q.toExecutable R)
      st) ns (.next st₁))
    (hf : Node.pass false ∈ ns) {log' : List Span} {st₂ : MachineState}
    (hr' : ReachW machine (Executable.withResolver q.toExecutable R)
      (fun st => st.pc = q.toExecutable.addrOf q.length) st₁ log' st₂)
    (hend : st₂.pc = q.toExecutable.addrOf q.length) :
    log = [] ∧ performed ns = [] ∧ log' = [X.span .slot] ∧
      spuriousExit.Holds X (log ++ performed ns ++ log') st₂ := by
  subst hq
  have hlen : (render X.sh X.ρ L').length = X.sh.length := List.length_map _
  rw [hlen] at hr hr' hend
  exact weakCas_ctx H hok hc hr hpc hp hf hr' hend

theorem weakSpuriousOk_of {w : Width} {sOrd fOrd : Order} {a e des exp obs sr res : XReg}
    {retry fail done : Kraken.Label}
    (hs : s = .compareExchange w true sOrd fOrd a e des exp obs sr res retry fail done)
    (hl : p.lse = false) (hv : s.Valid p) :
    weakSpuriousOk (cfgOfSpec p s) (shapeOf p s) = true := by
  subst hs
  have hk := (mem_roster _).mpr ((legal_keyOf p rfl).trans hv.1)
  have := List.all_eq_true.mp rosterWeakOk_eq _ hk
  simpa [keyOf, rosterPath, InlineSpec.narrow, hl, cfgOfSpec, shapeOf] using this

/-- **The narrow weak baseline compare-exchange's store-exclusive is its shape's only one**, so
`weakCas_spurious`'s premise at the first one covers every run through a store-exclusive. -/
theorem weakCas_unique {w : Width} {sOrd fOrd : Order} {a e des exp obs sr res : XReg}
    {retry fail done : Kraken.Label}
    (hs : s = .compareExchange w true sOrd fOrd a e des exp obs sr res retry fail done)
    (hl : p.lse = false) (hv : s.Valid p) {j : Nat} {l : Line}
    (hj : (shapeOf p s)[j]? = some l) (hstx : l.isStx = true) :
    j = (shapeOf p s).findIdx Line.isStx :=
  (weakSpuriousOk_spec (weakSpuriousOk_of hs hl hv)).2.1 j l hj hstx

/-- **A narrow weak baseline compare-exchange writes nothing before its store-exclusive**
(20.22, D-5): every logged prefix of its run from the entry, under its precondition, that ends
at the store-exclusive has an empty log. It needs no step from there, nor a run to the end. -/
theorem weakCas_prefix {w : Width} {sOrd fOrd : Order} {a e des exp obs sr res : XReg}
    {retry fail done : Kraken.Label}
    (hs : s = .compareExchange w true sOrd fOrd a e des exp obs sr res retry fail done)
    (hl : p.lse = false) (hv : s.Valid p) [WellFormedLayout (s.prog p)]
    (hpre : RowPre p s F s₀)
    (hr : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length)
      ⟨s₀, (s.prog p).toExecutable.addrOf 0⟩ log st)
    (hpc : st.pc = (s.prog p).toExecutable.addrOf ((shapeOf p s).findIdx Line.isStx)) :
    log = [] := by
  have hok := weakSpuriousOk_of hs hl hv
  have hobj : (cfgOfSpec p s).obj = true := by subst hs; rfl
  exact prefix_render_nil (X := ctxOf p s F s₀) (L' := Mapping.labelsOf s) (prog_eq hv.1)
    (fun hr hpc => weakCas_prefix_ctx (hyp_of hv hpre) hok ((hpre hobj).2.2.2.2) hr hpc) hr hpc

/-- **A narrow weak baseline compare-exchange's failed store-exclusive** (20.22, D-5): for the weak
`atomic_compare_exchange` on a path without `lse`, run from its entry under the contract's
precondition (`CasG.Holds`, with the object `g.cur`, the expected slot `g.exp` and the frame `g.F`):
if the run reaches the store-exclusive (a mismatch's `cmp; b.ne` bypasses it) and its raw path `ns`
there fails (`pass false`), then the run had written nothing before it; `ns`, under either `Access`
choice, performs nothing; and for a run that goes on to reach the end, the rest of the run writes
exactly the slot and it ends at the spurious exit (the monitor open in Kraken's model, `Res` 0, Z
set); at the end the object and the slot both hold `g.cur`, framed off from `g.F`; so when the
object held the expected value (`g.exp = g.cur`), every byte of the slot is as at entry. The memory
claims are Kraken's sequential model's, not guarantees under interference: on hardware another PE
may store to the object between the `ldxr` and the failed `stxr`. -/
theorem weakCas_spurious {w : Width} {sOrd fOrd : Order} {a e des exp obs sr res : XReg}
    {retry fail done : Kraken.Label}
    (hs : s = .compareExchange w true sOrd fOrd a e des exp obs sr res retry fail done)
    (hl : p.lse = false) (hv : s.Valid p) [lw : WellFormedLayout (s.prog p)] {g : CasG w.mem}
    (hg : g.Holds (xval s₀ a) (xval s₀ e) s₀)
    (hr : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length)
      ⟨s₀, (s.prog p).toExecutable.addrOf 0⟩ log st)
    (hpc : st.pc = (s.prog p).toExecutable.addrOf ((shapeOf p s).findIdx Line.isStx))
    {ns : List Node} {st₁ : MachineState}
    (hp : Writes.Path (EffectMachine.eff (M := machine)
      (Executable.withResolver (s.prog p).toExecutable R) st) ns (.next st₁))
    (hf : Node.pass false ∈ ns) {log' : List Span} {st₂ : MachineState}
    (hr' : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length) st₁ log' st₂)
    (hend : st₂.pc = (s.prog p).toExecutable.addrOf (s.prog p).length) :
    log = [] ∧ performed ns = [] ∧ log' = [(ctxOf p s g.F s₀).span .slot] ∧
      spuriousExit.Holds (ctxOf p s g.F s₀) (log ++ performed ns ++ log') st₂ ∧
      (st₂.data.dmem =⋆ Cell w.mem (xval s₀ a) g.cur ⋆ Cell w.mem (xval s₀ e) g.cur ⋆ g.F) ∧
      (g.exp = g.cur → ∀ k, InBytes (xval s₀ e) w.mem.bytes k →
        st₂.data.dmem[k]? = s₀.dmem[k]?) := by
  subst hs
  obtain ⟨⟨htag, hal, hkn⟩, hsu, hm⟩ := hg
  have hpre : RowPre p (.compareExchange w true sOrd fOrd a e des exp obs sr res retry fail done)
      g.F s₀ := fun _ => ⟨htag, hal, fun _ => hkn, fun _ => hsu, fun _ =>
        ⟨g.cur, g.exp, by simp only [Ctx.Slot]; exact (by sep_ac hm)⟩⟩
  have hok := weakSpuriousOk_of rfl hl hv
  have hx := weakCas_render (X := ctxOf p _ g.F s₀) (L' := Mapping.labelsOf _) (prog_eq hv.1)
    (hyp_of hv hpre) hok ((hpre rfl).2.2.2.2) hr hpc hp hf hr' hend
  suffices hend' : st₂.data.dmem =⋆ Cell w.mem (xval s₀ a) g.cur ⋆ Cell w.mem (xval s₀ e) g.cur ⋆
      g.F by
    refine ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hend', fun hce k hk => ?_⟩
    have hk' : k ∈ (Int.toBytes w.mem.bytes g.cur.toInt).At (xval s₀ e) := by
      rw [mem_At_iff, Int.toBytes_length]; exact hk
    have h₂ : st₂.data.dmem =⋆ Cell w.mem (xval s₀ e) g.cur ⋆
        (Cell w.mem (xval s₀ a) g.cur ⋆ g.F) := by sep_ac hend'
    have h₀ : s₀.dmem =⋆ Cell w.mem (xval s₀ e) g.cur ⋆ (Cell w.mem (xval s₀ a) g.cur ⋆ g.F) := by
      rw [hce] at hm; sep_ac hm
    rw [Link.getElem?_of_eq_sep h₂ hk', Link.getElem?_of_eq_sep h₀ hk']
  -- the contract, on the whole run
  have hne : ¬ st.pc = (InlineSpec.prog p (.compareExchange w true sOrd fOrd a e des exp obs sr
      res retry fail done)).toExecutable.addrOf (InlineSpec.prog p (.compareExchange w true sOrd
      fOrd a e des exp obs sr res retry fail done)).length := by
    obtain ⟨⟨l, hl', hstx⟩, -⟩ := weakSpuriousOk_spec hok
    have hnl : l.isLabel = false := by cases l <;> simp_all [Line.isStx, Line.isLabel]
    rw [hpc]
    exact render_addr_ne_end (X := ctxOf p _ g.F s₀) (prog_eq hv.1) hl' hnl
  obtain ⟨tr, htr⟩ := ((hr.step hne hp).trans hr').reach
  have hrf := resolverFree_of_resolverFreeB (InlineSpec.resolverFreeB_prog p
    (.compareExchange w true sOrd fOrd a e des exp obs sr res retry fail done))
  have hsafe := ((casWeakV p w sOrd fOrd a e des exp obs sr res retry fail done hv).toProgressing
    hrf).safe (R := R) trivial lw g
    ⟨⟨htag, hal, hkn⟩, hsu, hm⟩
  obtain ⟨⟨-, ok, hres, hresv, -⟩, -⟩ := hsafe.post tr st₂ htr hend
  have h0 : xval st₂.data res = 0 := (hx.2.2.2.2.2.1 false rfl).2
  obtain rfl : ok = false := by
    cases ok
    · rfl
    · rw [h0] at hresv; cases hresv
  rcases hres with h | ⟨-, -, h⟩
  · unfold CasResult at h
    split at h
    · cases h.1
    · exact h.2
  · exact h

theorem load16LseShape_spec {sh : Shape} (h : load16LseShape sh = true) :
    ∃ ac rl, sh = [.casp ac rl .Res .Res (.x .A)] := by
  unfold load16LseShape at h
  split at h
  · exact ⟨_, _, rfl⟩
  · cases h

/-- A rendered `load16_ctx`, for a code equal to the context's rendering. -/
theorem load16_render {X : Ctx} {L' : Mapping.Labels} {q : Code} [WellFormedLayout q]
    (hq : q = render X.sh X.ρ L') (H : X.Hyp) {ac rl : Bool}
    (hsh : X.sh = [.casp ac rl .Res .Res (.x .A)]) (hz : X.cfg.sz = .wide)
    (hobj : X.cfg.obj = true) (hc : X.Cells X.s₀.dmem) {log : List Span} {st : MachineState}
    (hr : ReachW machine (Executable.withResolver q.toExecutable R)
      (fun st => st.pc = q.toExecutable.addrOf q.length) ⟨X.s₀, q.toExecutable.addrOf 0⟩ log st)
    (hend : st.pc = q.toExecutable.addrOf q.length) :
    ∃ ns, Writes.Path (EffectMachine.eff (M := machine) (Executable.withResolver q.toExecutable R)
        ⟨X.s₀, q.toExecutable.addrOf 0⟩) ns (.next st) ∧ log = performed ns ∧
      (log = [] ↔ ns = [.exec, .read (X.span .obj), .write (X.span .obj), .read (X.span .obj),
        .choice]) ∧ (log = [] ∨ log = [X.span .obj]) := by
  subst hq
  have hlen : (render X.sh X.ρ L').length = X.sh.length := List.length_map _
  rw [hlen] at hr hend
  exact load16_ctx H hsh hz hobj hc hr hend

/-- **The single-`casp` 16-byte load** (20.22, D-5): a valid 16-byte `lse` load, run from its
entry to its end under its precondition, is its `casp`'s one step, along a raw path `ns`; its
writes are `ns`'s; and it writes nothing exactly when `ns` is the mismatch with the write-back
skipped, `[exec, read, write, read, choice]` on the object; otherwise (the match, or the
mismatch with write-back) it writes the object exactly once, `[obj]`. -/
theorem load16Lse_nil_iff (hv : s.Valid p) [WellFormedLayout (s.prog p)]
    (hpre : RowPre p s F s₀) (hn : s.narrow = false) (hop : (key16Of p s).op = .load)
    (hlse : (key16Of p s).path.lse = true)
    (hr : ReachW machine (Executable.withResolver (s.prog p).toExecutable R)
      (fun st => st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length)
      ⟨s₀, (s.prog p).toExecutable.addrOf 0⟩ log st)
    (hend : st.pc = (s.prog p).toExecutable.addrOf (s.prog p).length) :
    ∃ ns, Writes.Path (EffectMachine.eff (M := machine)
        (Executable.withResolver (s.prog p).toExecutable R)
        ⟨s₀, (s.prog p).toExecutable.addrOf 0⟩) ns (.next st) ∧ log = performed ns ∧
      (log = [] ↔ ns = [.exec, .read ((ctxOf p s F s₀).span .obj),
        .write ((ctxOf p s F s₀).span .obj), .read ((ctxOf p s F s₀).span .obj), .choice]) ∧
      (log = [] ∨ log = [(ctxOf p s F s₀).span .obj]) := by
  have hk := (mem_roster16 _).mpr ((legal16_key16Of p hn).trans hv.1)
  have h := List.all_eq_true.mp roster16LoadOk_eq _ hk
  simp only [hop, hlse, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at h
  obtain ⟨ac, rl, hsh⟩ := load16LseShape_spec h
  have hsh' : shapeOf p s = [.casp ac rl .Res .Res (.x .A)] := by
    simp only [shapeOf, hn, Bool.false_eq_true, ite_false, hsh]
  have hc : (cfgOfSpec p s) = cfg16Of (key16Of p s) := by
    simp only [cfgOfSpec, hn, Bool.false_eq_true, ite_false]
  have hobj : (cfgOfSpec p s).obj = true := by rw [hc]; rfl
  exact load16_render (X := ctxOf p s F s₀) (L' := Mapping.labelsOf s) (prog_eq hv.1)
    (hyp_of hv hpre) hsh' (show (cfgOfSpec p s).sz = _ by rw [hc]; rfl) hobj
    ((hpre hobj).2.2.2.2) hr hend

end Requests

end AArch64Asm.Atomic.Effects
