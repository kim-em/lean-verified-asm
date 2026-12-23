/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.Lines

/-!
# The analyzer's macros, over raw effects (milestone 20, step 20.22)

`Analysis.lean`'s three value-correlated sequences (`Macro`) are one abstract edge each. Each
is sound here by a local invariant (`InMacro`): the line-by-line invariant `γ`
(`Ctx.Gamma`) of the abstract state so far, with the register facts that correlate the lines.

* **`casHead`** (`ldr Exp, [E]; mov Obs, Exp; cas Obs, D, [A]; cmp Obs, Exp`): `Exp` is a
  zero-extended value; `Obs` matches it at the width; after the `cas`, `Obs` holds the object's
  old value, and if that is `Exp`'s the `cas` took its write path, so the object is logged. The
  `cmp` sets Z exactly then.
* **`caspHead16`** (`ldp Exp, [E]; mov Obs, Exp` (twice)`; casp Obs, D, [A]; cmp; ccmp`): the
  same, with the pairs' values (`pval`).
* **`caspLoop`** (`ldp P, [A]; R:; mov Cpy, P` (twice)`; upd; casp P, N, [A]; cmp; ccmp;
  b.ne R`): `P` and `Cpy` hold the object's value from the `ldp` on, since `upd` writes only
  `Tmp`; so the `casp` matches, takes its write path, leaves `P` as it was, the compare sets Z,
  and the back edge is not taken.
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Writes
open Std.ExtHashMap

@[expose] public section

namespace AArch64Asm.Atomic.Effects

open Mapping RawStep AArch64Asm.Interp Ctx

/-! ## Shapes -/

theorem drop_get {sh : Shape} {pc : Nat} {l : Line} {rest : Shape} (i : Nat)
    (h : sh.drop pc = rest) (hi : rest[i]? = some l) : sh[pc + i]? = some l := by
  rw [← List.getElem?_drop, h, hi]

/-- **The narrow compare-exchange head's lines.** -/
theorem macroAt_casHead {cfg : Cfg} {sh : Shape} {pc : Nat}
    (h : macroAt cfg sh pc = some .casHead) :
    ∃ w ac rl, cfg.obj = true ∧ cfg.slot = true ∧ cfg.sz = .narrow w ∧
      sh[pc]? = some (.ldr w (.x .Exp) (.x .E)) ∧
      sh[pc + 1]? = some (.mov (rw w) (.x .Obs) (.x .Exp)) ∧
      sh[pc + 2]? = some (.cas w ac rl (.x .Obs) (.x .D) (.x .A)) ∧
      sh[pc + 3]? = some (.cmp w (.x .Obs) (.x .Exp)) := by
  unfold macroAt at h
  split at h
  · rename_i w rw' w' ac rl w'' rest heq
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨ho, hsl⟩, hz⟩, rfl⟩, rfl⟩, hrw⟩ := hc
      obtain rfl : rw' = rw w'' := by revert hrw; cases rw' <;> cases w'' <;> decide
      exact ⟨w'', ac, rl, ho, hsl, hz, drop_get 0 heq rfl, drop_get 1 heq rfl, drop_get 2 heq rfl,
        drop_get 3 heq rfl⟩
    · cases h
  · split at h <;> cases h
  · dsimp only at h
    repeat' split at h
    all_goals cases h
  · cases h

/-- **The 16-byte compare-exchange head's lines.** -/
theorem macroAt_caspHead16 {cfg : Cfg} {sh : Shape} {pc : Nat}
    (h : macroAt cfg sh pc = some .caspHead16) :
    ∃ ac rl, cfg.obj = true ∧ cfg.slot = true ∧ cfg.sz = .wide ∧
      sh[pc]? = some (.ldp .Exp (.x .E)) ∧
      sh[pc + 1]? = some (.mov .W64 (.lo .Obs) (.lo .Exp)) ∧
      sh[pc + 2]? = some (.mov .W64 (.hi .Obs) (.hi .Exp)) ∧
      sh[pc + 3]? = some (.casp ac rl .Obs .D (.x .A)) ∧
      sh[pc + 4]? = some (.cmp .b8 (.lo .Obs) (.lo .Exp)) ∧
      sh[pc + 5]? = some (.ccmp (.hi .Obs) (.hi .Exp)) := by
  unfold macroAt at h
  split at h
  · split at h <;> cases h
  · rename_i ac rl rest heq
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨ho, hsl⟩, hz⟩ := hc
      exact ⟨ac, rl, ho, hsl, hz, drop_get 0 heq rfl, drop_get 1 heq rfl, drop_get 2 heq rfl,
        drop_get 3 heq rfl, drop_get 4 heq rfl, drop_get 5 heq rfl⟩
    · cases h
  · dsimp only at h
    repeat' split at h
    all_goals cases h
  · cases h

/-- **The `casp` loop's lines.** -/
theorem macroAt_caspLoop {cfg : Cfg} {sh : Shape} {pc n : Nat}
    (h : macroAt cfg sh pc = some (.caspLoop n)) :
    ∃ P N ac rl u, n = 4 + u + 4 ∧ cfg.obj = true ∧ cfg.sz = .wide ∧ (P = .Res ∨ P = .Obs) ∧
      (N = .V ∨ N = .Tmp) ∧
      sh[pc]? = some (.ldp P (.x .A)) ∧ sh[pc + 1]? = some (.label .R) ∧
      sh[pc + 2]? = some (.mov .W64 (.lo .Cpy) (.lo P)) ∧
      sh[pc + 3]? = some (.mov .W64 (.hi .Cpy) (.hi P)) ∧
      (∀ i < u, ∃ l, sh[pc + 4 + i]? = some l ∧ updLine l = true) ∧
      sh[pc + 4 + u]? = some (.casp ac rl P N (.x .A)) ∧
      sh[pc + 4 + u + 1]? = some (.cmp .b8 (.lo P) (.lo .Cpy)) ∧
      sh[pc + 4 + u + 2]? = some (.ccmp (.hi P) (.hi .Cpy)) ∧
      sh[pc + 4 + u + 3]? = some (.bcond .NE .R) := by
  unfold macroAt at h
  split at h
  · split at h <;> cases h
  · split at h <;> cases h
  · rename_i P P₁ P₂ rest heq
    dsimp only at h
    obtain ⟨tl₀, htl⟩ := List.takeWhile_prefix updLine (l := rest)
    have hdrop : rest.drop (rest.takeWhile updLine).length = tl₀ := by
      have := List.drop_left (l₁ := rest.takeWhile updLine) (l₂ := tl₀)
      rwa [htl] at this
    have hupd : ∀ i < (rest.takeWhile updLine).length, ∃ l, sh[pc + 4 + i]? = some l ∧
        updLine l = true := by
      intro i hi
      refine ⟨(rest.takeWhile updLine)[i], ?_, ?_⟩
      · have := drop_get (4 + i) heq (l := (rest.takeWhile updLine)[i]) (by
          rw [show 4 + i = i + 1 + 1 + 1 + 1 by omega]
          simp only [List.getElem?_cons_succ]
          conv => lhs; arg 1; rw [← htl]
          rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi])
        simpa [Nat.add_assoc] using this
      · have := List.all_takeWhile (l := rest) (p := updLine)
        rw [List.all_eq_true] at this
        exact this _ (List.getElem_mem hi)
    rw [hdrop] at h
    rcases tl₀ with _ | ⟨c, _ | ⟨k, _ | ⟨k', _ | ⟨b, tl⟩⟩⟩⟩
    all_goals try (simp at h; done)
    cases c
    all_goals try (simp at h; done)
    rename_i ac rl P' N b'
    simp only at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨ho, hw⟩, rfl⟩, rfl⟩, hP⟩, hN⟩, ht⟩, -⟩ := hc
      unfold Mapping.caspTail at ht
      split at ht
      · rename_i P'' N'' P₁' P₂' heqt
        simp only [Bool.and_eq_true, beq_iff_eq] at ht
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := ht
        simp only [Line.casp.injEq] at heqt
        obtain ⟨-, -, rfl, -, rfl⟩ := heqt
        have hidx : ∀ j, sh[pc + 4 + (rest.takeWhile updLine).length + j]? =
            (rest.drop (rest.takeWhile updLine).length)[j]? := by
          intro j
          rw [show pc + 4 + (rest.takeWhile updLine).length + j =
            pc + ((rest.takeWhile updLine).length + j + 1 + 1 + 1 + 1) by omega,
            ← List.getElem?_drop, heq]
          simp only [List.getElem?_cons_succ, List.getElem?_drop]
        rw [hdrop] at hidx
        exact ⟨_, _, ac, rl, _, rfl, ho, hw, hP, hN, drop_get 0 heq rfl, drop_get 1 heq rfl,
          drop_get 2 heq rfl, drop_get 3 heq rfl, hupd, by simpa using hidx 0, hidx 1, hidx 2,
          hidx 3⟩
      · simp at ht
    · cases h
  · cases h

/-! ## Values -/

theorem low_rw (w : Width) (u : BitVec w.mem.bits) :
    low w (((u.setWidth 64).setWidth (rw w).bits).setWidth 64) = u := by
  revert u
  cases w <;> dsimp only [Width.mem, MemWidth.bits] <;> intro u <;>
  · apply BitVec.eq_of_toNat_eq
    have := u.isLt
    simp [low, rw, Width.mem, MemWidth.bits]

theorem low_setWidth64 (w : Width) (u : BitVec w.mem.bits) : low w (u.setWidth 64) = u := by
  revert u
  cases w <;> dsimp only [Width.mem, MemWidth.bits] <;> intro u <;>
  · apply BitVec.eq_of_toNat_eq
    have := u.isLt
    simp [low, Width.mem, MemWidth.bits]

theorem setWidth64_inj (w : Width) {u v : BitVec w.mem.bits} :
    v.setWidth 64 = u.setWidth 64 ↔ v = u :=
  ⟨fun h => by rw [← low_setWidth64 w v, h, low_setWidth64], fun h => h ▸ rfl⟩

theorem render_mov {ρ : RoleRegs} {L' : Labels} {r : RegWidth} {t s : Reg} :
    renderLine ρ L' (.mov r t s) = movR r (ρ.get t) (ρ.get s) := rfl

theorem render_cmp {ρ : RoleRegs} {L' : Labels} {w : Width} {x y : Reg} :
    renderLine ρ L' (.cmp w x y) = cmpW w (ρ.get x) (ρ.get y) := by
  cases w <;> rfl

/-- The abstract state `j` lines into a macro, with log `lg`. -/
abbrev _root_.AArch64Asm.Atomic.Mapping.AState.off (a : AState) (j : Nat) (lg : List Wr) : AState :=
  { a with pc := a.pc + j, log := lg }

namespace Ctx

variable (X : Ctx)

/-- Two distinct roles of the shape have distinct registers. -/
theorem Hyp.ne {X : Ctx} (H : X.Hyp) {r r' : Reg} (hr : r ∈ X.sh.roles) (hr' : r' ∈ X.sh.roles)
    (hne : r ≠ r') : X.ρ.get r ≠ X.ρ.get r' := fun h => hne (H.inj r hr r' hr' h)

/-- A known Z. -/
theorem Gamma.setZ {X : Ctx} {addr : Nat → Int64} {a : AState} {log : List Span}
    {t : MachineState} (hγ : X.Gamma addr a log t) {b : Bool} (hz : t.data.status.z = b) :
    X.Gamma addr { a with z := some b } log t :=
  ⟨hγ.pc_le, hγ.pc, hγ.log, hγ.agree, hγ.cells, hγ.framed, hγ.mon, hγ.st, hγ.res,
    fun _ h => by cases h; exact hz⟩

/-- **The narrow compare-exchange head's invariant**, `j` lines in. -/
def CasHeadInv (addr : Nat → Int64) (a : AState) (w : Width) :
    Nat → List Span → MachineState → Prop
  | 1, log, t => X.Gamma addr (a.off 1 a.log) log t ∧
      ∃ u : BitVec w.mem.bits, xval t.data (X.ρ.x .Exp) = u.setWidth 64
  | 2, log, t => X.Gamma addr (a.off 2 a.log) log t ∧
      ∃ u : BitVec w.mem.bits, xval t.data (X.ρ.x .Exp) = u.setWidth 64 ∧
        low w (xval t.data (X.ρ.x .Obs)) = u
  | 3, log, t => ∃ lg, (lg = a.log ++ [.obj] ∨ lg = a.log) ∧ X.Gamma addr (a.off 3 lg) log t ∧
      ∃ u v : BitVec w.mem.bits, xval t.data (X.ρ.x .Exp) = u.setWidth 64 ∧
        xval t.data (X.ρ.x .Obs) = v.setWidth 64 ∧ (v = u → lg = a.log ++ [.obj])
  | _, _, _ => False

/-- Two pairs' four registers are distinct. -/
def PairsApart (x y : Pair) : Prop :=
  x.lo ≠ x.hi ∧ y.lo ≠ y.hi ∧ x.lo ≠ y.lo ∧ x.lo ≠ y.hi ∧ x.hi ≠ y.lo ∧ x.hi ≠ y.hi

/-- **The 16-byte compare-exchange head's invariant**, `j` lines in. -/
def CaspHeadInv (addr : Nat → Int64) (a : AState) : Nat → List Span → MachineState → Prop
  | 1, log, t => X.Gamma addr (a.off 1 a.log) log t
  | 2, log, t => X.Gamma addr (a.off 2 a.log) log t ∧
      xval t.data (X.ρ.pair .Obs).lo = xval t.data (X.ρ.pair .Exp).lo
  | 3, log, t => X.Gamma addr (a.off 3 a.log) log t ∧
      pval t.data (X.ρ.pair .Obs) = pval t.data (X.ρ.pair .Exp)
  | 4, log, t => ∃ lg, (lg = a.log ++ [.obj] ∨ lg = a.log) ∧ X.Gamma addr (a.off 4 lg) log t ∧
      (pval t.data (X.ρ.pair .Obs) = pval t.data (X.ρ.pair .Exp) → lg = a.log ++ [.obj])
  | 5, log, t => ∃ lg, (lg = a.log ++ [.obj] ∨ lg = a.log) ∧
      X.Gamma addr { a.off 5 lg with z := none } log t ∧
      t.data.status = StatusFlags.subs
        (xval t.data (X.ρ.pair .Obs).lo - xval t.data (X.ρ.pair .Exp).lo)
        (xval t.data (X.ρ.pair .Obs).lo) (xval t.data (X.ρ.pair .Exp).lo) ∧
      (pval t.data (X.ρ.pair .Obs) = pval t.data (X.ρ.pair .Exp) → lg = a.log ++ [.obj])
  | _, _, _ => False

/-- **A weaker abstract state**: the same writes and monitor, a flag forgotten. -/
theorem Gamma.relax {X : Ctx} {addr : Nat → Int64} {a a' : AState} {log : List Span}
    {t : MachineState} (hγ : X.Gamma addr a log t) (hle : a'.pc ≤ X.sh.length)
    (hpc : t.pc = addr a'.pc) (hlog : a'.log = a.log) (hmon : a'.mon = a.mon)
    (hst : a'.st = a.st ∨ a'.st = none) (hres : a'.res = a.res ∨ a'.res = none)
    (hz : ∀ b, a'.z = some b → t.data.status.z = b) : X.Gamma addr a' log t := by
  refine ⟨hle, hpc, hlog ▸ hγ.log, hγ.agree, hγ.cells, hγ.framed, hmon ▸ hγ.mon, ?_, ?_, hz⟩
  · rcases hst with h | h <;> rw [h]
    · exact hγ.st
    · intro _ h; cases h
  · rcases hres with h | h <;> rw [h]
    · exact hγ.res
    · intro _ h; cases h

/-- The `casp` loop's abstract state `j` lines in: Z and `Res` forgotten. -/
abbrev _root_.AArch64Asm.Atomic.Mapping.AState.loop (a : AState) (j : Nat) (lg : List Wr) :
    AState :=
  { a with pc := a.pc + j, log := lg, z := none, res := none }

/-- **The `casp` loop's invariant**, `j` lines in (`u` update lines, the guess in `P`): up to
the `casp`, memory has the object's cell, whose value is `P`'s, and `Cpy` copies `P`; after it,
the object is logged and `Cpy` is `P`; after the compare, Z is set. -/
def LoopInv (addr : Nat → Int64) (a : AState) (P : Role) (u : Nat) (j : Nat) (log : List Span)
    (t : MachineState) : Prop :=
  (2 ≤ j ∧ j ≤ 4 + u ∧ X.Gamma addr (a.loop j a.log) log t ∧
    ∃ v : BitVec 128, ∃ Rest, (t.data.dmem =⋆ Cell .W128 X.A v ⋆ Rest) ∧
      pval t.data (X.ρ.pair P) = v ∧
      (3 ≤ j → xval t.data (X.ρ.pair .Cpy).lo = xval t.data (X.ρ.pair P).lo) ∧
      (4 ≤ j → xval t.data (X.ρ.pair .Cpy).hi = xval t.data (X.ρ.pair P).hi)) ∨
  (j = 4 + u + 1 ∧ X.Gamma addr (a.loop j (a.log ++ [.obj])) log t ∧
    xval t.data (X.ρ.pair .Cpy).lo = xval t.data (X.ρ.pair P).lo ∧
    xval t.data (X.ρ.pair .Cpy).hi = xval t.data (X.ρ.pair P).hi) ∨
  (j = 4 + u + 2 ∧ X.Gamma addr (a.loop j (a.log ++ [.obj])) log t ∧
    xval t.data (X.ρ.pair .Cpy).hi = xval t.data (X.ρ.pair P).hi ∧ t.data.status.z = true) ∨
  (j = 4 + u + 3 ∧ X.Gamma addr (a.loop j (a.log ++ [.obj])) log t ∧ t.data.status.z = true)

end Ctx

section CasHead

variable [PACFunction] {X : Ctx} {L : Kraken.Labels} {R : SymbolResolver} {L' : Mapping.Labels}
  {addr : Nat → Int64} {q : Std.Rco Int64} {a : AState} {log : List Span} {d : MachineData}
  {ns : List Node} {o : Outcome MachineData} {w : Width}

theorem casHead_ldr (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hz : X.cfg.sz = .narrow w) (hsl : X.cfg.slot = true)
    (hl : X.sh[a.pc]? = some (.ldr w (.x .Exp) (.x .E)))
    (hp : Writes.Path (Tl X L R L' addr (.ldr w (.x .Exp) (.x .E)) d q a.pc) ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' → X.CasHeadInv addr a w 1 (log ++ performed ns) t' := by
  have hs : lineStep X.cfg X.sh (.ldr w (.x .Exp) (.x .E)) a = some [a.off 1 a.log] := by
    simp [lineStep, narrowOk, baseOk, hz, hsl, AState.clob, Line.writes, Line.setsFlags]
  obtain ⟨hreq, hnext⟩ := ok_ldr H hγ hl hs hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  rw [List.mem_singleton] at ha'
  subst ha'
  refine ⟨hγ', ?_⟩
  obtain ⟨B, hB, hr⟩ := hγ.base H (b := .x .E) (r := .slot) (.inr ⟨rfl, hsl, rfl⟩)
  obtain ⟨u, Rest, hm⟩ := hγ.cellAt hr H (mw := w.mem) (by simp only [Ctx.z, hz]; rfl)
  dsimp only at hB hm
  rw [← hB] at hm
  simp only [Tl, render_ldr] at hp
  rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.ldrW_eq hm]; rfl)] at ht'
  cases ht'
  exact ⟨u, by simp [xval, get_x, getXReg_setXReg_self]⟩

theorem casHead_mov (H : X.Hyp) (hI : X.CasHeadInv addr a w 1 log ⟨d, addr (a.pc + 1)⟩)
    (hl : X.sh[a.pc + 1]? = some (.mov (rw w) (.x .Obs) (.x .Exp)))
    (hp : Writes.Path (Tl X L R L' addr (.mov (rw w) (.x .Obs) (.x .Exp)) d q (a.pc + 1)) ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' → X.CasHeadInv addr a w 2 (log ++ performed ns) t' := by
  obtain ⟨hγ, u, hu⟩ := hI
  have hmem : Line.mov (rw w) (.x .Obs) (.x .Exp) ∈ X.sh := List.mem_of_getElem? hl
  obtain ⟨hreq, hnext⟩ := ok_plain (a := a.off 1 a.log) H hγ hl rfl rfl rfl hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  rw [List.mem_singleton] at ha'
  subst ha'
  simp only [Tl, render_mov] at hp
  rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.movR_eq]; rfl)] at ht'
  cases ht'
  have hne : X.ρ.x .Exp ≠ X.ρ.x .Obs :=
    H.ne (r := .x .Exp) (r' := .x .Obs) (Hyp.mem_roles hmem (by simp [Line.regs]))
      (Hyp.mem_roles hmem (by simp [Line.regs])) (by decide)
  refine ⟨?_, u, ?_, ?_⟩
  · have e : ({ (a.off 1 a.log).clob (.mov (rw w) (.x .Obs) (.x .Exp)) with
        pc := (a.off 1 a.log).pc + 1 } : AState) = a.off 2 a.log := by
      simp [AState.clob, Line.writes, Line.setsFlags, Nat.add_assoc]
    rw [← e]; exact hγ'
  · simp only [xval, get_x] at hu ⊢
    rw [getXReg_setXReg_ne _ _ hne]; exact hu
  · simp only [xval, get_x, getXReg_setXReg_self] at hu ⊢
    rw [hu]; exact low_rw w u

theorem casHead_cas {ac rl : Bool} (H : X.Hyp) (hz : X.cfg.sz = .narrow w)
    (hobj : X.cfg.obj = true) (hne : X.ρ.x .Exp ≠ X.ρ.x .Obs)
    (hI : X.CasHeadInv addr a w 2 log ⟨d, addr (a.pc + 2)⟩)
    (hl : X.sh[a.pc + 2]? = some (.cas w ac rl (.x .Obs) (.x .D) (.x .A)))
    (hp : Writes.Path (Tl X L R L' addr (.cas w ac rl (.x .Obs) (.x .D) (.x .A)) d q (a.pc + 2))
      ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' → X.CasHeadInv addr a w 3 (log ++ performed ns) t' ∧
        (Node.choice ∈ ns ↔ xval t'.data (X.ρ.x .Obs) ≠ xval t'.data (X.ρ.x .Exp)) := by
  obtain ⟨hγ, u, hu, hou⟩ := hI
  have hmem : Line.cas w ac rl (.x .Obs) (.x .D) (.x .A) ∈ X.sh := List.mem_of_getElem? hl
  have hs : lineStep X.cfg X.sh (.cas w ac rl (.x .Obs) (.x .D) (.x .A)) (a.off 2 a.log) =
      some [a.off 3 (a.log ++ [.obj]), a.off 3 a.log] := by
    simp [lineStep, narrowOk, hz, hobj, AState.clob, Line.writes, Line.setsFlags, Nat.add_assoc]
  obtain ⟨hreq, hnext⟩ := ok_cas H hγ hl hs hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  obtain ⟨hA, ⟨v, Rest, hm⟩, hnw, hal, -⟩ := hγ.objN H hz hobj
  dsimp only at hA hm hnw hal
  simp only [Tl, render_cas, get_x] at hp
  -- the successor's registers
  have hsucc : ∃ m : DataMem, t' =
      ⟨{ d with dmem := m, regs := d.regs.setXReg (X.ρ.x .Obs) (v.setWidth 64) },
        addr (a.pc + 2 + 1)⟩ := by
    by_cases hv : v = low w (xval d (X.ρ.x .Obs))
    · rw [next_of_eq hp (fun P => by
        rw [T, Atomic.Interp.casW_eq hal hm, ite_eq_left hv]; rfl)] at ht'
      cases ht'; exact ⟨_, rfl⟩
    · rw [next_of_eq hp (fun P => by
        rw [T, Atomic.Interp.casW_eq hal hm, ite_eq_right hv]; rfl)] at ht'
      cases ht'; exact ⟨_, rfl⟩
  obtain ⟨m, rfl⟩ := hsucc
  have hExp : xval { d with dmem := m, regs := d.regs.setXReg (X.ρ.x .Obs) (v.setWidth 64) }
      (X.ρ.x .Exp) = u.setWidth 64 := by
    simp only [xval] at hu ⊢
    rw [getXReg_setXReg_ne _ _ hne]; exact hu
  have hObs : xval { d with dmem := m, regs := d.regs.setXReg (X.ρ.x .Obs) (v.setWidth 64) }
      (X.ρ.x .Obs) = v.setWidth 64 := by simp [xval, getXReg_setXReg_self]
  refine ⟨⟨a'.log, ?_, ?_, u, v, hExp, hObs, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl <;> exact hγ'
  rotate_left
  · rw [hObs, hExp, Ne, setWidth64_inj]
    by_cases hvu : v = u
    · have hv : v = low w (xval d (X.ρ.x .Obs)) := by rw [hvu]; exact hou.symm
      rw [nodes_casW_match hal hm hnw hp hv]
      simp [hvu]
    · have hv : v ≠ low w (xval d (X.ρ.x .Obs)) := by rw [hou]; exact hvu
      rcases nodes_casW_mismatch hal hm hnw hp hv with h | h <;> rw [h] <;> simp [hvu]
  · intro hvu
    have hv : v = low w (xval d (X.ρ.x .Obs)) := by rw [hvu]; exact hou.symm
    have hns := nodes_casW_match hal hm hnw hp hv
    have hlog := hγ'.log
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl
    · rfl
    · exfalso
      rw [hns, performed_rmw (spanOf_overlaps_self hnw (Width.mem_bytes_pos w)), hγ.log] at hlog
      have := congrArg List.length hlog
      simp at this

theorem casHead_cmp (H : X.Hyp) (hI : X.CasHeadInv addr a w 3 log ⟨d, addr (a.pc + 3)⟩)
    (hl : X.sh[a.pc + 3]? = some (.cmp w (.x .Obs) (.x .Exp)))
    (hp : Writes.Path (Tl X L R L' addr (.cmp w (.x .Obs) (.x .Exp)) d q (a.pc + 3)) ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' →
        ∃ a' ∈ Macro.post a .casHead, X.Gamma addr a' (log ++ performed ns) t' ∧
          ns = [.exec] ∧ a'.z = some (decide (xval d (X.ρ.x .Obs) = xval d (X.ρ.x .Exp))) := by
  obtain ⟨lg, hlg, hγ, u, v, hu, hv, hvu⟩ := hI
  have hns := (regOnly_step (l := .cmp w (.x .Obs) (.x .Exp)) rfl hp).1
  have hzd : decide (v = u) = decide (xval d (X.ρ.x .Obs) = xval d (X.ρ.x .Exp)) := by
    rw [hu, hv]; simp only [setWidth64_inj]
  obtain ⟨hreq, hnext⟩ := ok_plain (a := a.off 3 lg) H hγ hl rfl rfl rfl hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  rw [List.mem_singleton] at ha'
  subst ha'
  simp only [Tl, render_cmp, get_x] at hp
  rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.cmpW_eq]; rfl)] at ht'
  cases ht'
  have hzv : (cmpFlags w d (X.ρ.x .Obs) (X.ρ.x .Exp)).z = decide (v = u) := cmpFlags_z_eq hv hu
  have hγz := hγ'.setZ (b := decide (v = u)) hzv
  have e : ∀ b, ({ { (a.off 3 lg).clob (.cmp w (.x .Obs) (.x .Exp)) with pc := (a.off 3 lg).pc + 1 }
      with z := some b } : AState) =
        { a with pc := a.pc + Macro.len .casHead, log := lg, z := some b } := by
    intro b; simp [AState.clob, Line.writes, Line.setsFlags, Macro.len, Nat.add_assoc]
  rw [e] at hγz
  refine ⟨_, ?_, hγz, hns, by rw [hzd]⟩
  simp only [Macro.post, List.mem_cons, List.not_mem_nil, or_false]
  by_cases h : v = u
  · simp only [h, decide_true]
    exact .inl (by rw [hvu h])
  · simp only [h, decide_false]
    rcases hlg with rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

end CasHead

section CaspHead

variable {X : Ctx} {L : Kraken.Labels} {R : SymbolResolver} {L' : Mapping.Labels}
  {addr : Nat → Int64} {q : Std.Rco Int64} {a : AState} {log : List Span} {d : MachineData}
  {ns : List Node} {o : Outcome MachineData}

theorem render_cmpLo {ρ : RoleRegs} {L' : Labels} {x y : Role} :
    renderLine ρ L' (.cmp .b8 (.lo x) (.lo y)) = Interp.cmpLo (ρ.pair x) (ρ.pair y) := rfl

theorem render_ccmp {ρ : RoleRegs} {L' : Labels} {x y : Role} :
    renderLine ρ L' (.ccmp (.hi x) (.hi y)) = Interp.ccmpHi (ρ.pair x) (ρ.pair y) := rfl

variable [PACFunction]

theorem caspHead_ldp (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hz : X.cfg.sz = .wide) (hsl : X.cfg.slot = true)
    (hl : X.sh[a.pc]? = some (.ldp .Exp (.x .E)))
    (hp : Writes.Path (Tl X L R L' addr (.ldp .Exp (.x .E)) d q a.pc) ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' → X.CaspHeadInv addr a 1 (log ++ performed ns) t' := by
  have hs : lineStep X.cfg X.sh (.ldp .Exp (.x .E)) a = some [a.off 1 a.log] := by
    simp [lineStep, hz, hsl, AState.clob, Line.writes, Line.setsFlags]
  obtain ⟨hreq, hnext⟩ := ok_ldp H hγ hl hs hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  rw [List.mem_singleton] at ha'
  subst ha'
  exact hγ'

theorem caspHead_movLo (H : X.Hyp) (hap : PairsApart (X.ρ.pair .Obs) (X.ρ.pair .Exp))
    (hI : X.CaspHeadInv addr a 1 log ⟨d, addr (a.pc + 1)⟩)
    (hl : X.sh[a.pc + 1]? = some (.mov .W64 (.lo .Obs) (.lo .Exp)))
    (hp : Writes.Path (Tl X L R L' addr (.mov .W64 (.lo .Obs) (.lo .Exp)) d q (a.pc + 1)) ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' → X.CaspHeadInv addr a 2 (log ++ performed ns) t' := by
  obtain ⟨hreq, hnext⟩ := ok_plain (a := a.off 1 a.log) H hI hl rfl rfl rfl hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  rw [List.mem_singleton] at ha'
  subst ha'
  simp only [Tl, render_mov] at hp
  rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.movR64_eq]; rfl)] at ht'
  cases ht'
  refine ⟨?_, ?_⟩
  · have e : ({ (a.off 1 a.log).clob (.mov .W64 (.lo .Obs) (.lo .Exp)) with
        pc := (a.off 1 a.log).pc + 1 } : AState) = a.off 2 a.log := by
      simp [AState.clob, Line.writes, Line.setsFlags, Nat.add_assoc]
    rw [← e]; exact hγ'
  · simp [xval, RoleRegs.get, getXReg_setXReg_self, getXReg_setXReg_ne _ _ (Ne.symm hap.2.2.1)]

theorem caspHead_movHi (H : X.Hyp) (hap : PairsApart (X.ρ.pair .Obs) (X.ρ.pair .Exp))
    (hI : X.CaspHeadInv addr a 2 log ⟨d, addr (a.pc + 2)⟩)
    (hl : X.sh[a.pc + 2]? = some (.mov .W64 (.hi .Obs) (.hi .Exp)))
    (hp : Writes.Path (Tl X L R L' addr (.mov .W64 (.hi .Obs) (.hi .Exp)) d q (a.pc + 2)) ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' → X.CaspHeadInv addr a 3 (log ++ performed ns) t' := by
  obtain ⟨hγ, hlo⟩ := hI
  obtain ⟨hreq, hnext⟩ := ok_plain (a := a.off 2 a.log) H hγ hl rfl rfl rfl hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  rw [List.mem_singleton] at ha'
  subst ha'
  simp only [Tl, render_mov] at hp
  rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.movR64_eq]; rfl)] at ht'
  cases ht'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hap
  refine ⟨?_, ?_⟩
  · have e : ({ (a.off 2 a.log).clob (.mov .W64 (.hi .Obs) (.hi .Exp)) with
        pc := (a.off 2 a.log).pc + 1 } : AState) = a.off 3 a.log := by
      simp [AState.clob, Line.writes, Line.setsFlags, Nat.add_assoc]
    rw [← e]; exact hγ'
  · dsimp only [xval] at hlo
    simp only [pval, xval, RoleRegs.get, getXReg_setXReg_self, getXReg_setXReg_ne _ _ h1,
      getXReg_setXReg_ne _ _ (Ne.symm h5), getXReg_setXReg_ne _ _ (Ne.symm h6), hlo]

theorem caspHead_casp {ac rl : Bool} (H : X.Hyp) (hz : X.cfg.sz = .wide)
    (hobj : X.cfg.obj = true) (hap : PairsApart (X.ρ.pair .Obs) (X.ρ.pair .Exp))
    (hI : X.CaspHeadInv addr a 3 log ⟨d, addr (a.pc + 3)⟩)
    (hl : X.sh[a.pc + 3]? = some (.casp ac rl .Obs .D (.x .A)))
    (hp : Writes.Path (Tl X L R L' addr (.casp ac rl .Obs .D (.x .A)) d q (a.pc + 3)) ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' → X.CaspHeadInv addr a 4 (log ++ performed ns) t' ∧
        (Node.choice ∈ ns ↔ pval t'.data (X.ρ.pair .Obs) ≠ pval t'.data (X.ρ.pair .Exp)) := by
  obtain ⟨hγ, hpv⟩ := hI
  have hs : lineStep X.cfg X.sh (.casp ac rl .Obs .D (.x .A)) (a.off 3 a.log) =
      some [a.off 4 (a.log ++ [.obj]), a.off 4 a.log] := by
    simp [lineStep, hz, hobj, AState.clob, Line.writes, Line.setsFlags, Nat.add_assoc]
  obtain ⟨hreq, hnext⟩ := ok_casp H hγ hl hs hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  obtain ⟨hA, ⟨v, Rest, hm⟩, hnw, hal, -⟩ := hγ.objW H hz hobj
  dsimp only at hA hm hnw hal
  simp only [Tl, render_casp, get_x] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hap
  have hsucc : ∃ m : DataMem, t' = ⟨{ d with dmem := m, regs := (d.regs.setXReg
      (X.ρ.pair .Obs).lo (Atomic.lo v)).setXReg (X.ρ.pair .Obs).hi (Atomic.hi v) },
        addr (a.pc + 3 + 1)⟩ := by
    by_cases hv : v = pval d (X.ρ.pair .Obs)
    · rw [next_of_eq hp (fun P => by
        rw [T, Atomic.Interp.caspIns_eq hal hm, ite_eq_left hv]; rfl)] at ht'
      cases ht'; exact ⟨_, rfl⟩
    · rw [next_of_eq hp (fun P => by
        rw [T, Atomic.Interp.caspIns_eq hal hm, ite_eq_right hv]; rfl)] at ht'
      cases ht'; exact ⟨_, rfl⟩
  obtain ⟨m, rfl⟩ := hsucc
  have hobs : pval { d with dmem := m, regs := (d.regs.setXReg (X.ρ.pair .Obs).lo
      (Atomic.lo v)).setXReg (X.ρ.pair .Obs).hi (Atomic.hi v) } (X.ρ.pair .Obs) = v := by
    simp only [pval, xval, getXReg_setXReg_self, getXReg_setXReg_ne _ _ h1]
    simp
  have hexp : pval { d with dmem := m, regs := (d.regs.setXReg (X.ρ.pair .Obs).lo
      (Atomic.lo v)).setXReg (X.ρ.pair .Obs).hi (Atomic.hi v) } (X.ρ.pair .Exp) =
      pval d (X.ρ.pair .Exp) := by
    simp only [pval, xval, getXReg_setXReg_ne _ _ (Ne.symm h6), getXReg_setXReg_ne _ _ (Ne.symm h4),
      getXReg_setXReg_ne _ _ (Ne.symm h5), getXReg_setXReg_ne _ _ (Ne.symm h3)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
  refine ⟨⟨a'.log, ?_, ?_, ?_⟩, ?_⟩
  · rcases ha' with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · rcases ha' with rfl | rfl <;> exact hγ'
  rotate_left
  · rw [hobs, hexp]
    by_cases hvu : v = pval d (X.ρ.pair .Obs)
    · rw [nodes_caspIns_match hal hm hnw hp hvu]
      simp [hvu, hpv]
    · rcases nodes_caspIns_mismatch hal hm hnw hp hvu with h | h <;> rw [h] <;>
        simp [← hpv, hvu]
  · intro he
    rw [hobs, hexp] at he
    have hv : v = pval d (X.ρ.pair .Obs) := by rw [he]; exact hpv.symm
    have hns := nodes_caspIns_match hal hm hnw hp hv
    have hlog := hγ'.log
    rcases ha' with rfl | rfl
    · rfl
    · exfalso
      rw [hns, performed_rmw (spanOf_overlaps_self hnw (by decide)), hγ.log] at hlog
      have := congrArg List.length hlog
      simp at this

theorem caspHead_cmp (H : X.Hyp) (hI : X.CaspHeadInv addr a 4 log ⟨d, addr (a.pc + 4)⟩)
    (hl : X.sh[a.pc + 4]? = some (.cmp .b8 (.lo .Obs) (.lo .Exp)))
    (hp : Writes.Path (Tl X L R L' addr (.cmp .b8 (.lo .Obs) (.lo .Exp)) d q (a.pc + 4)) ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' → X.CaspHeadInv addr a 5 (log ++ performed ns) t' ∧
        ns = [.exec] ∧ t'.data.regs = d.regs := by
  obtain ⟨lg, hlg, hγ, hvu⟩ := hI
  have hns := (regOnly_step (l := .cmp .b8 (.lo .Obs) (.lo .Exp)) rfl hp).1
  obtain ⟨hreq, hnext⟩ := ok_plain (a := a.off 4 lg) H hγ hl rfl rfl rfl hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  rw [List.mem_singleton] at ha'
  subst ha'
  simp only [Tl, render_cmpLo] at hp
  rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.cmpLo_eq]; rfl)] at ht'
  cases ht'
  refine ⟨⟨lg, hlg, ?_, rfl, hvu⟩, hns, rfl⟩
  have e : ({ (a.off 4 lg).clob (.cmp .b8 (.lo .Obs) (.lo .Exp)) with
      pc := (a.off 4 lg).pc + 1 } : AState) = { a.off 5 lg with z := none } := by
    simp [AState.clob, Line.writes, Line.setsFlags, Nat.add_assoc]
  rw [← e]; exact hγ'

theorem caspHead_ccmp (H : X.Hyp) (hI : X.CaspHeadInv addr a 5 log ⟨d, addr (a.pc + 5)⟩)
    (hl : X.sh[a.pc + 5]? = some (.ccmp (.hi .Obs) (.hi .Exp)))
    (hp : Writes.Path (Tl X L R L' addr (.ccmp (.hi .Obs) (.hi .Exp)) d q (a.pc + 5)) ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' →
        ∃ a' ∈ Macro.post a .caspHead16, X.Gamma addr a' (log ++ performed ns) t' ∧
          ns = [.exec] ∧
          a'.z = some (decide (pval d (X.ρ.pair .Obs) = pval d (X.ρ.pair .Exp))) := by
  obtain ⟨lg, hlg, hγ, hst, hvu⟩ := hI
  have hns := (regOnly_step (l := .ccmp (.hi .Obs) (.hi .Exp)) rfl hp).1
  obtain ⟨hreq, hnext⟩ := ok_plain (a := { a.off 5 lg with z := none }) H hγ hl rfl rfl rfl hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  rw [List.mem_singleton] at ha'
  subst ha'
  simp only [Tl, render_ccmp] at hp
  rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.ccmpHi_eq]; rfl)] at ht'
  cases ht'
  have hzv : (if d.status.z then
      StatusFlags.subs (xval d (X.ρ.pair .Obs).hi - xval d (X.ρ.pair .Exp).hi)
        (xval d (X.ρ.pair .Obs).hi) (xval d (X.ρ.pair .Exp).hi)
      else StatusFlags.ofNat 0).z = decide (pval d (X.ρ.pair .Obs) = pval d (X.ρ.pair .Exp)) := by
    rw [hst, Atomic.Interp.cmpP_status, cmpPFlags_z]
  have hγz := hγ'.setZ hzv
  have e : ∀ b, ({ { { a.off 5 lg with z := none }.clob (.ccmp (.hi .Obs) (.hi .Exp)) with
      pc := ({ a.off 5 lg with z := none } : AState).pc + 1 } with z := some b } : AState) =
      { a with pc := a.pc + Macro.len .caspHead16, log := lg, z := some b } := by
    intro b; simp [AState.clob, Line.writes, Line.setsFlags, Macro.len, Nat.add_assoc]
  rw [e] at hγz
  refine ⟨_, ?_, hγz, hns, rfl⟩
  simp only [Macro.post, List.mem_cons, List.not_mem_nil, or_false]
  by_cases h : pval d (X.ρ.pair .Obs) = pval d (X.ρ.pair .Exp)
  · simp only [h, decide_true]
    exact .inl (by rw [hvu h])
  · simp only [h, decide_false]
    rcases hlg with rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

end CaspHead

section Loop

variable {X : Ctx} {L : Kraken.Labels} {R : SymbolResolver} {L' : Mapping.Labels}
  {addr : Nat → Int64} {q : Std.Rco Int64} {a : AState} {log : List Span} {d : MachineData}
  {ns : List Node} {o : Outcome MachineData} {P N : Role} {u : Nat}

theorem updLine_writes {l : Line} (h : updLine l = true) :
    l.writes = [.lo .Tmp] ∨ l.writes = [.hi .Tmp] := by
  unfold updLine at h
  split at h <;> simp_all [Line.writes]

theorem updLine_regOnly {l : Line} (h : updLine l = true) :
    regOnly l = true ∧ l.target? = none ∧ l.isLabel = false := by
  unfold updLine at h
  split at h <;> simp_all [regOnly, Line.target?, Line.isLabel]

theorem loop_clob {l : Line} (h : updLine l = true ∨ l.writes = [.lo .Cpy] ∨
    l.writes = [.hi .Cpy] ∨ l.writes = [] ∨ l.writes = [.lo P, .hi P]) (j : Nat) (lg : List Wr) :
    ({ (a.loop j lg).clob l with pc := (a.loop j lg).pc + 1 } : AState) = a.loop (j + 1) lg := by
  have hw : l.writes = [.lo .Tmp] ∨ l.writes = [.hi .Tmp] ∨ l.writes = [.lo .Cpy] ∨
      l.writes = [.hi .Cpy] ∨ l.writes = [] ∨ l.writes = [.lo P, .hi P] := by
    rcases h with h | h
    · rcases updLine_writes h with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr h)
  simp only [AState.clob, Nat.add_assoc]
  rcases hw with h | h | h | h | h | h <;> simp [h]

variable [PACFunction]

theorem loop_ldp (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hz : X.cfg.sz = .wide) (hobj : X.cfg.obj = true) (hPP : (X.ρ.pair P).lo ≠ (X.ρ.pair P).hi)
    (hR : addr (a.pc + 1) = addr (a.pc + 2)) (hle : a.pc + 2 ≤ X.sh.length)
    (hl : X.sh[a.pc]? = some (.ldp P (.x .A)))
    (hp : Writes.Path (Tl X L R L' addr (.ldp P (.x .A)) d q a.pc) ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' → X.LoopInv addr a P u 2 (log ++ performed ns) t' := by
  have hs : lineStep X.cfg X.sh (.ldp P (.x .A)) a = some [a.off 1 a.log] := by
    simp [lineStep, hz, hobj, AState.clob, Line.writes, Line.setsFlags]
  obtain ⟨hreq, hnext⟩ := ok_ldp H hγ hl hs hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  rw [List.mem_singleton] at ha'
  subst ha'
  obtain ⟨hA, ⟨v, Rest, hm⟩, -, -, -⟩ := hγ.objW H hz hobj
  dsimp only at hA hm
  simp only [Tl, render_ldp, get_x] at hp
  rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.ldpP_eq hm]; rfl)] at ht'
  cases ht'
  refine .inl ⟨by omega, by omega, hγ'.relax hle (by simpa using hR) rfl rfl (.inl rfl) (.inr rfl)
    (fun _ h => by cases h), v, Rest, by rw [← hA]; exact hm, ?_, by omega, by omega⟩
  simp only [pval, xval, getXReg_setXReg_self, getXReg_setXReg_ne _ _ hPP]
  exact pair_hi_lo v

theorem loop_movLo (H : X.Hyp) (hap : PairsApart (X.ρ.pair P) (X.ρ.pair .Cpy))
    (hI : X.LoopInv addr a P u 2 log ⟨d, addr (a.pc + 2)⟩)
    (hl : X.sh[a.pc + 2]? = some (.mov .W64 (.lo .Cpy) (.lo P)))
    (hp : Writes.Path (Tl X L R L' addr (.mov .W64 (.lo .Cpy) (.lo P)) d q (a.pc + 2)) ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' → X.LoopInv addr a P u 3 (log ++ performed ns) t' := by
  rcases hI with ⟨-, -, hγ, v, Rest, hm, hv, -, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
  obtain ⟨hreq, hnext⟩ := ok_plain (a := a.loop 2 a.log) H hγ hl rfl rfl rfl hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  rw [List.mem_singleton] at ha'
  subst ha'
  rw [loop_clob (P := P) (.inr (.inl rfl))] at hγ'
  simp only [Tl, render_mov] at hp
  rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.movR64_eq]; rfl)] at ht'
  cases ht'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hap
  refine .inl ⟨by omega, by omega, hγ', v, Rest, hm, ?_, fun _ => ?_, by omega⟩
  · rw [← hv]
    simp only [pval, xval, RoleRegs.get, getXReg_setXReg_ne _ _ h3, getXReg_setXReg_ne _ _ h5]
  · simp [xval, RoleRegs.get, getXReg_setXReg_self, getXReg_setXReg_ne _ _ h3]

theorem loop_movHi (H : X.Hyp) (hap : PairsApart (X.ρ.pair P) (X.ρ.pair .Cpy))
    (hI : X.LoopInv addr a P u 3 log ⟨d, addr (a.pc + 3)⟩)
    (hl : X.sh[a.pc + 3]? = some (.mov .W64 (.hi .Cpy) (.hi P)))
    (hp : Writes.Path (Tl X L R L' addr (.mov .W64 (.hi .Cpy) (.hi P)) d q (a.pc + 3)) ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' → X.LoopInv addr a P u 4 (log ++ performed ns) t' := by
  rcases hI with ⟨-, hj, hγ, v, Rest, hm, hv, hlo, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
  obtain ⟨hreq, hnext⟩ := ok_plain (a := a.loop 3 a.log) H hγ hl rfl rfl rfl hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  rw [List.mem_singleton] at ha'
  subst ha'
  rw [loop_clob (P := P) (.inr (.inr (.inl rfl)))] at hγ'
  simp only [Tl, render_mov] at hp
  rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.movR64_eq]; rfl)] at ht'
  cases ht'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hap
  have hlo := hlo (by omega)
  dsimp only [xval] at hlo
  refine .inl ⟨by omega, by omega, hγ', v, Rest, hm, ?_, fun _ => ?_, fun _ => ?_⟩
  · rw [← hv]
    simp only [pval, xval, RoleRegs.get, getXReg_setXReg_ne _ _ h4, getXReg_setXReg_ne _ _ h6]
  · simp only [xval, RoleRegs.get, getXReg_setXReg_ne _ _ h2, getXReg_setXReg_ne _ _ h4, hlo]
  · simp [xval, RoleRegs.get, getXReg_setXReg_self, getXReg_setXReg_ne _ _ h6]

theorem loop_upd {l : Line} {j : Nat} (H : X.Hyp) (hu : updLine l = true)
    (hT : ∀ x ∈ l.writes, ∀ r ∈ [(X.ρ.pair P).lo, (X.ρ.pair P).hi, (X.ρ.pair .Cpy).lo,
      (X.ρ.pair .Cpy).hi], X.ρ.get x ≠ r)
    (hj : 4 ≤ j) (hju : j < 4 + u) (hI : X.LoopInv addr a P u j log ⟨d, addr (a.pc + j)⟩)
    (hl : X.sh[a.pc + j]? = some l)
    (hp : Writes.Path (Tl X L R L' addr l d q (a.pc + j)) ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' → X.LoopInv addr a P u (j + 1) (log ++ performed ns) t' := by
  rcases hI with ⟨-, -, hγ, v, Rest, hm, hv, hlo, hhi⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
  obtain ⟨hro, htg, -⟩ := updLine_regOnly hu
  obtain ⟨hreq, hnext⟩ := ok_plain (a := a.loop j a.log) H hγ hl hro htg rfl hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  rw [List.mem_singleton] at ha'
  subst ha'
  rw [loop_clob (P := P) (.inl hu)] at hγ'
  obtain ⟨-, d', pc'', rfl, hf, hdm, -, hpc⟩ := regOnly_step hro hp
  cases ht'
  have hk : ∀ r ∈ [(X.ρ.pair P).lo, (X.ρ.pair P).hi, (X.ρ.pair .Cpy).lo, (X.ρ.pair .Cpy).hi],
      xval d' r = xval d r := fun r hr => by
    simp only [xval]; rw [hf.regs r (fun x hx => hT x hx r hr)]
  refine .inl ⟨by omega, by omega, hγ', v, Rest, hdm ▸ hm, ?_, fun h => ?_, fun h => ?_⟩
  · simp only [pval]; rw [hk _ (by simp), hk _ (by simp)]; exact hv
  · rw [hk _ (by simp), hk _ (by simp)]; exact hlo (by omega)
  · rw [hk _ (by simp), hk _ (by simp)]; exact hhi (by omega)

theorem loop_casp {ac rl : Bool} (H : X.Hyp) (hz : X.cfg.sz = .wide) (hobj : X.cfg.obj = true)
    (hap : PairsApart (X.ρ.pair P) (X.ρ.pair .Cpy))
    (hI : X.LoopInv addr a P u (4 + u) log ⟨d, addr (a.pc + (4 + u))⟩)
    (hl : X.sh[a.pc + (4 + u)]? = some (.casp ac rl P N (.x .A)))
    (hp : Writes.Path (Tl X L R L' addr (.casp ac rl P N (.x .A)) d q (a.pc + (4 + u))) ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' → X.LoopInv addr a P u (4 + u + 1) (log ++ performed ns) t' := by
  rcases hI with ⟨-, -, hγ, v, Rest, hmv, hv, hlo, hhi⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
  have hs : lineStep X.cfg X.sh (.casp ac rl P N (.x .A)) (a.loop (4 + u) a.log) =
      some [a.loop (4 + u + 1) (a.log ++ [.obj]), a.loop (4 + u + 1) a.log] := by
    simp only [lineStep, hz, hobj, beq_self_eq_true, Bool.and_self, ite_true]
    rw [loop_clob (P := P) (.inr (.inr (.inr (.inr rfl))))]
    simp [AState.clob, Line.writes, Line.setsFlags, Nat.add_assoc]
  obtain ⟨hreq, hnext⟩ := ok_casp H hγ hl hs hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  obtain ⟨hA, -, hnw, hal, -⟩ := hγ.objW H hz hobj
  dsimp only at hA hnw hal
  rw [← hA] at hmv
  simp only [Tl, render_casp, get_x] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hap
  have hvm : v = pval d (X.ρ.pair P) := hv.symm
  rw [next_of_eq hp (fun P => by
    rw [T, Atomic.Interp.caspIns_eq hal hmv, ite_eq_left hvm]; rfl)] at ht'
  cases ht'
  have hns := nodes_caspIns_match hal hmv hnw hp hvm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
  have hlo := hlo (by omega)
  have hhi := hhi (by omega)
  dsimp only [xval] at hlo hhi
  refine .inr (.inl ⟨rfl, ?_, ?_, ?_⟩)
  · rcases ha' with rfl | rfl
    · exact hγ'
    · exfalso
      have hlog := hγ'.log
      rw [hns, performed_rmw (spanOf_overlaps_self hnw (by decide)), hγ.log] at hlog
      have := congrArg List.length hlog
      simp at this
  · simp only [xval, getXReg_setXReg_ne _ _ (Ne.symm h5), getXReg_setXReg_ne _ _ (Ne.symm h3),
      getXReg_setXReg_ne _ _ h1, getXReg_setXReg_self, hlo]
    rw [hvm]; simp only [pval, xval, lo_pair]
  · simp only [xval, getXReg_setXReg_ne _ _ (Ne.symm h6), getXReg_setXReg_ne _ _ (Ne.symm h4),
      getXReg_setXReg_self, hhi]
    rw [hvm]; simp only [pval, xval, hi_pair]

theorem loop_cmp (H : X.Hyp)
    (hI : X.LoopInv addr a P u (4 + u + 1) log ⟨d, addr (a.pc + (4 + u + 1))⟩)
    (hl : X.sh[a.pc + (4 + u + 1)]? = some (.cmp .b8 (.lo P) (.lo .Cpy)))
    (hp : Writes.Path (Tl X L R L' addr (.cmp .b8 (.lo P) (.lo .Cpy)) d q (a.pc + (4 + u + 1)))
      ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' → X.LoopInv addr a P u (4 + u + 2) (log ++ performed ns) t' := by
  rcases hI with ⟨-, h, -⟩ | ⟨-, hγ, hlo, hhi⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try omega
  obtain ⟨hreq, hnext⟩ :=
    ok_plain (a := a.loop (4 + u + 1) (a.log ++ [.obj])) H hγ hl rfl rfl rfl hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  rw [List.mem_singleton] at ha'
  subst ha'
  rw [loop_clob (P := P) (.inr (.inr (.inr (.inl rfl))))] at hγ'
  simp only [Tl, render_cmpLo] at hp
  rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.cmpLo_eq]; rfl)] at ht'
  cases ht'
  refine .inr (.inr (.inl ⟨rfl, hγ', hhi, ?_⟩))
  dsimp only
  rw [subs_z, hlo]; simp

theorem loop_ccmp (H : X.Hyp)
    (hI : X.LoopInv addr a P u (4 + u + 2) log ⟨d, addr (a.pc + (4 + u + 2))⟩)
    (hl : X.sh[a.pc + (4 + u + 2)]? = some (.ccmp (.hi P) (.hi .Cpy)))
    (hp : Writes.Path (Tl X L R L' addr (.ccmp (.hi P) (.hi .Cpy)) d q (a.pc + (4 + u + 2)))
      ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' → X.LoopInv addr a P u (4 + u + 3) (log ++ performed ns) t' := by
  rcases hI with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, hγ, hhi, hz⟩ | ⟨h, -⟩ <;> try omega
  obtain ⟨hreq, hnext⟩ :=
    ok_plain (a := a.loop (4 + u + 2) (a.log ++ [.obj])) H hγ hl rfl rfl rfl hp
  refine ⟨hreq, fun t' ht' => ?_⟩
  obtain ⟨a', ha', hγ'⟩ := hnext t' ht'
  rw [List.mem_singleton] at ha'
  subst ha'
  rw [loop_clob (P := P) (.inr (.inr (.inr (.inl rfl))))] at hγ'
  simp only [Tl, render_ccmp] at hp
  rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.ccmpHi_eq]; rfl)] at ht'
  cases ht'
  refine .inr (.inr (.inr ⟨rfl, hγ', ?_⟩))
  dsimp only at hz ⊢
  rw [hz, ite_eq_left rfl, subs_z, hhi]; simp

theorem loop_bne (hI : X.LoopInv addr a P u (4 + u + 3) log ⟨d, addr (a.pc + (4 + u + 3))⟩)
    (hl : X.sh[a.pc + (4 + u + 3)]? = some (.bcond .NE .R))
    (hp : Writes.Path (Tl X L R L' addr (.bcond .NE .R) d q (a.pc + (4 + u + 3))) ns o) :
    (∀ sp ∈ required ns, X.Allowed sp) ∧
      ∀ t', o = .next t' →
        ∃ a' ∈ Macro.post a (.caspLoop (4 + u + 4)), X.Gamma addr a' (log ++ performed ns) t' := by
  rcases hI with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hγ, hz⟩ <;> try omega
  dsimp only at hz
  have hns := (regOnly_step rfl hp).1
  subst hns
  refine ⟨by simp [required], fun t' ht' => ?_⟩
  simp only [Tl, render_bcond] at hp
  rw [next_of_eq hp (x := ⟨d, addr (a.pc + (4 + u + 3) + 1)⟩) (fun P => by
    rw [T, Atomic.Interp.bcond_eq]
    simp [CondCode.interp, hz, Kraken.Effects.All])] at ht'
  cases ht'
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  rw [performed_exec, List.append_nil]
  have hle : a.pc + (4 + u + 3) + 1 ≤ X.sh.length := (List.getElem?_eq_some_iff.mp hl).1
  refine hγ.goto hle (by simp [Nat.add_assoc]) rfl rfl rfl rfl ?_
  intro b hb; cases hb; exact hz

end Loop

/-! ## The macros together -/

namespace Ctx

variable (X : Ctx)

/-- **Inside a macro**: `j` lines into the macro `m` that the abstract state `a` starts. -/
def InMacro (addr : Nat → Int64) (a : AState) : Macro → Nat → List Span → MachineState → Prop
  | .casHead, j, log, t => ∃ w, X.cfg.sz = .narrow w ∧ X.CasHeadInv addr a w j log t
  | .caspHead16, j, log, t => X.CaspHeadInv addr a j log t
  | .caspLoop n, j, log, t => ∃ P u, n = 4 + u + 4 ∧ X.sh[a.pc]? = some (.ldp P (.x .A)) ∧
      X.LoopInv addr a P u j log t

/-- A step's soundness inside a macro: its write requirements are allowed, and its next state
is inside the macro still, or at one of its outcomes. -/
def MacroOk (addr : Nat → Int64) (a : AState) (m : Macro) (log : List Span) (ns : List Node)
    (o : Outcome MachineData) : Prop :=
  (∀ sp ∈ required ns, X.Allowed sp) ∧ ∀ t', o = .next t' →
    (∃ j, X.InMacro addr a m j (log ++ performed ns) t') ∨
      ∃ a' ∈ m.post a, X.Gamma addr a' (log ++ performed ns) t'

end Ctx

section Dispatch

variable {X : Ctx} {L : Kraken.Labels} {R : SymbolResolver} {L' : Mapping.Labels}
  {addr : Nat → Int64} {q : Std.Rco Int64} {a : AState} {log : List Span} {d : MachineData}
  {ns : List Node} {o : Outcome MachineData} {m : Macro} {j : Nat} {t : MachineState}

/-- **Inside a macro, `γ` holds** of some abstract state at the line. -/
theorem InMacro.gamma (h : X.InMacro addr a m j log t) :
    ∃ a', a'.pc = a.pc + j ∧ X.Gamma addr a' log t := by
  cases m with
  | casHead =>
    obtain ⟨w, -, h⟩ := h
    match j, h with
    | 1, ⟨hγ, _⟩ => exact ⟨_, rfl, hγ⟩
    | 2, ⟨hγ, _⟩ => exact ⟨_, rfl, hγ⟩
    | 3, ⟨_, _, hγ, _⟩ => exact ⟨_, rfl, hγ⟩
  | caspHead16 =>
    match j, h with
    | 1, hγ => exact ⟨_, rfl, hγ⟩
    | 2, ⟨hγ, _⟩ => exact ⟨_, rfl, hγ⟩
    | 3, ⟨hγ, _⟩ => exact ⟨_, rfl, hγ⟩
    | 4, ⟨_, _, hγ, _⟩ => exact ⟨_, rfl, hγ⟩
    | 5, ⟨_, _, hγ, _⟩ => exact ⟨_, rfl, hγ⟩
  | caspLoop n =>
    obtain ⟨P, u, -, -, h⟩ := h
    rcases h with ⟨-, -, hγ, -⟩ | ⟨-, hγ, -⟩ | ⟨-, hγ, -⟩ | ⟨-, hγ, -⟩ <;> exact ⟨_, rfl, hγ⟩

theorem roles_of {l : Line} (hl : X.sh[a.pc + j]? = some l) {r : Reg} (hr : r ∈ l.regs) :
    r ∈ X.sh.roles :=
  Hyp.mem_roles (List.mem_of_getElem? hl) hr

/-- **Inside a macro, the line is an instruction**, not a label. -/
theorem InMacro.line (hm : macroAt X.cfg X.sh a.pc = some m) (h : X.InMacro addr a m j log t) :
    ∃ l, X.sh[a.pc + j]? = some l ∧ l.isLabel = false := by
  cases m with
  | casHead =>
    obtain ⟨w, ac, rl, -, -, -, -, h1, h2, h3⟩ := macroAt_casHead hm
    obtain ⟨w', -, h⟩ := h
    match j, h with
    | 1, _ => exact ⟨_, h1, rfl⟩
    | 2, _ => exact ⟨_, h2, rfl⟩
    | 3, _ => exact ⟨_, h3, rfl⟩
  | caspHead16 =>
    obtain ⟨ac, rl, -, -, -, -, h1, h2, h3, h4, h5⟩ := macroAt_caspHead16 hm
    match j, h with
    | 1, _ => exact ⟨_, h1, rfl⟩
    | 2, _ => exact ⟨_, h2, rfl⟩
    | 3, _ => exact ⟨_, h3, rfl⟩
    | 4, _ => exact ⟨_, h4, rfl⟩
    | 5, _ => exact ⟨_, h5, rfl⟩
  | caspLoop n =>
    obtain ⟨P, N, ac, rl, u, rfl, -, -, -, -, -, -, h2, h3, hu, h4, h5, h6, h7⟩ :=
      macroAt_caspLoop hm
    obtain ⟨P', u', hn, -, h⟩ := h
    have hu' : u' = u := by omega
    subst u'
    have hr : (2 ≤ j ∧ j ≤ 4 + u) ∨ j = 4 + u + 1 ∨ j = 4 + u + 2 ∨ j = 4 + u + 3 := by
      rcases h with ⟨h2, h3, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    obtain h' | h' | h' | h' | h' | h' | h' : j = 2 ∨ j = 3 ∨ (4 ≤ j ∧ j < 4 + u) ∨ j = 4 + u ∨
        j = 4 + u + 1 ∨ j = 4 + u + 2 ∨ j = 4 + u + 3 := by omega
    · subst h'; exact ⟨_, h2, rfl⟩
    · subst h'; exact ⟨_, h3, rfl⟩
    · obtain ⟨l, hl, hul⟩ := hu (j - 4) (by omega)
      refine ⟨l, ?_, (updLine_regOnly hul).2.2⟩
      rw [show a.pc + j = a.pc + 4 + (j - 4) by omega]; exact hl
    · subst h'; exact ⟨_, by rw [← Nat.add_assoc]; exact h4, rfl⟩
    · subst h'
      exact ⟨_, by rw [show a.pc + (4 + u + 1) = a.pc + 4 + u + 1 by omega]; exact h5, rfl⟩
    · subst h'
      exact ⟨_, by rw [show a.pc + (4 + u + 2) = a.pc + 4 + u + 2 by omega]; exact h6, rfl⟩
    · subst h'
      exact ⟨_, by rw [show a.pc + (4 + u + 3) = a.pc + 4 + u + 3 by omega]; exact h7, rfl⟩

variable [PACFunction]

/-- **A macro's first step.** -/
theorem macro_enter {l : Line} (H : X.Hyp)
    (hR : X.sh[a.pc + 1]? = some (.label .R) → addr (a.pc + 1) = addr (a.pc + 2))
    (hm : macroAt X.cfg X.sh a.pc = some m) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some l) (hp : Writes.Path (Tl X L R L' addr l d q a.pc) ns o) :
    X.MacroOk addr a m log ns o := by
  cases m with
  | casHead =>
    obtain ⟨w, ac, rl, -, hsl, hz, h0, -⟩ := macroAt_casHead hm
    rw [h0] at hl; cases hl
    obtain ⟨hreq, h⟩ := casHead_ldr H hγ hz hsl h0 hp
    exact ⟨hreq, fun t' ht' => .inl ⟨1, w, hz, h t' ht'⟩⟩
  | caspHead16 =>
    obtain ⟨ac, rl, -, hsl, hz, h0, -⟩ := macroAt_caspHead16 hm
    rw [h0] at hl; cases hl
    obtain ⟨hreq, h⟩ := caspHead_ldp H hγ hz hsl h0 hp
    exact ⟨hreq, fun t' ht' => .inl ⟨1, h t' ht'⟩⟩
  | caspLoop n =>
    obtain ⟨P, N, ac, rl, u, rfl, hobj, hz, hP, -, h0, h1, h2, -⟩ := macroAt_caspLoop hm
    rw [h0] at hl; cases hl
    have hPP : (X.ρ.pair P).lo ≠ (X.ρ.pair P).hi :=
      H.ne (r := .lo P) (r' := .hi P) (roles_of (j := 2) h2 (by simp [Line.regs]))
        (roles_of (j := 0) h0 (by simp [Line.regs])) (by simp)
    have hle : a.pc + 2 ≤ X.sh.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp h2).1
    obtain ⟨hreq, h⟩ := loop_ldp (u := u) H hγ hz hobj hPP (hR h1) hle h0 hp
    exact ⟨hreq, fun t' ht' => .inl ⟨2, P, u, rfl, h0, h t' ht'⟩⟩

/-- **A step inside a macro.** -/
theorem macro_step {l : Line} (H : X.Hyp) (hm : macroAt X.cfg X.sh a.pc = some m)
    (hI : X.InMacro addr a m j log ⟨d, addr (a.pc + j)⟩) (hl : X.sh[a.pc + j]? = some l)
    (hp : Writes.Path (Tl X L R L' addr l d q (a.pc + j)) ns o) :
    X.MacroOk addr a m log ns o := by
  cases m with
  | casHead =>
    obtain ⟨w, ac, rl, hobj, hsl, hz, h0, h1, h2, h3⟩ := macroAt_casHead hm
    obtain ⟨w', hz', hI⟩ := hI
    have hw' : w' = w := by rw [hz] at hz'; cases hz'; rfl
    subst w'
    have hne : X.ρ.x .Exp ≠ X.ρ.x .Obs :=
      H.ne (r := .x .Exp) (r' := .x .Obs) (roles_of (j := 0) h0 (by simp [Line.regs]))
        (roles_of (j := 1) h1 (by simp [Line.regs])) (by decide)
    match j, hI, hl, hp with
    | 1, hI, hl, hp =>
      rw [h1] at hl; cases hl
      obtain ⟨hreq, h⟩ := casHead_mov H hI h1 hp
      exact ⟨hreq, fun t' ht' => .inl ⟨2, w, hz, h t' ht'⟩⟩
    | 2, hI, hl, hp =>
      rw [h2] at hl; cases hl
      obtain ⟨hreq, h⟩ := casHead_cas H hz hobj hne hI h2 hp
      exact ⟨hreq, fun t' ht' => .inl ⟨3, w, hz, (h t' ht').1⟩⟩
    | 3, hI, hl, hp =>
      rw [h3] at hl; cases hl
      obtain ⟨hreq, h⟩ := casHead_cmp H hI h3 hp
      exact ⟨hreq, fun t' ht' => .inr (by
        obtain ⟨a', ha', hγ, -⟩ := h t' ht'; exact ⟨a', ha', hγ⟩)⟩
  | caspHead16 =>
    obtain ⟨ac, rl, hobj, hsl, hz, h0, h1, h2, h3, h4, h5⟩ := macroAt_caspHead16 hm
    have hap : PairsApart (X.ρ.pair .Obs) (X.ρ.pair .Exp) := by
      have m1 := roles_of (j := 1) h1 (r := .lo .Obs) (by simp [Line.regs])
      have m2 := roles_of (j := 2) h2 (r := .hi .Obs) (by simp [Line.regs])
      have m3 := roles_of (j := 1) h1 (r := .lo .Exp) (by simp [Line.regs])
      have m4 := roles_of (j := 2) h2 (r := .hi .Exp) (by simp [Line.regs])
      exact ⟨H.ne m1 m2 (by decide), H.ne m3 m4 (by decide), H.ne m1 m3 (by decide),
        H.ne m1 m4 (by decide), H.ne m2 m3 (by decide), H.ne m2 m4 (by decide)⟩
    match j, hI, hl, hp with
    | 1, hI, hl, hp =>
      rw [h1] at hl; cases hl
      obtain ⟨hreq, h⟩ := caspHead_movLo H hap hI h1 hp
      exact ⟨hreq, fun t' ht' => .inl ⟨2, h t' ht'⟩⟩
    | 2, hI, hl, hp =>
      rw [h2] at hl; cases hl
      obtain ⟨hreq, h⟩ := caspHead_movHi H hap hI h2 hp
      exact ⟨hreq, fun t' ht' => .inl ⟨3, h t' ht'⟩⟩
    | 3, hI, hl, hp =>
      rw [h3] at hl; cases hl
      obtain ⟨hreq, h⟩ := caspHead_casp H hz hobj hap hI h3 hp
      exact ⟨hreq, fun t' ht' => .inl ⟨4, (h t' ht').1⟩⟩
    | 4, hI, hl, hp =>
      rw [h4] at hl; cases hl
      obtain ⟨hreq, h⟩ := caspHead_cmp H hI h4 hp
      exact ⟨hreq, fun t' ht' => .inl ⟨5, (h t' ht').1⟩⟩
    | 5, hI, hl, hp =>
      rw [h5] at hl; cases hl
      obtain ⟨hreq, h⟩ := caspHead_ccmp H hI h5 hp
      exact ⟨hreq, fun t' ht' => .inr (by
        obtain ⟨a', ha', hγ, -⟩ := h t' ht'; exact ⟨a', ha', hγ⟩)⟩
  | caspLoop n =>
    obtain ⟨P, N, ac, rl, u, rfl, hobj, hz, hP, -, h0, -, h2, h3, hu, h4, h5, h6, h7⟩ :=
      macroAt_caspLoop hm
    obtain ⟨P', u', hn, h0', hI⟩ := hI
    have hu' : u' = u := by omega
    subst u'
    have hP' : P' = P := by rw [h0] at h0'; cases h0'; rfl
    subst P'
    have mP1 := roles_of (j := 2) h2 (r := .lo P) (by simp [Line.regs])
    have mP2 := roles_of (j := 3) h3 (r := .hi P) (by simp [Line.regs])
    have mC1 := roles_of (j := 2) h2 (r := .lo .Cpy) (by simp [Line.regs])
    have mC2 := roles_of (j := 3) h3 (r := .hi .Cpy) (by simp [Line.regs])
    have hPC : P ≠ .Cpy := by rcases hP with rfl | rfl <;> decide
    have hap : PairsApart (X.ρ.pair P) (X.ρ.pair .Cpy) :=
      ⟨H.ne mP1 mP2 (by simp), H.ne mC1 mC2 (by simp), H.ne mP1 mC1 (by simp [hPC]),
        H.ne mP1 mC2 (by simp), H.ne mP2 mC1 (by simp), H.ne mP2 mC2 (by simp [hPC])⟩
    have hr : (2 ≤ j ∧ j ≤ 4 + u) ∨ j = 4 + u + 1 ∨ j = 4 + u + 2 ∨ j = 4 + u + 3 := by
      rcases hI with ⟨h2, h3, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    have wrap : ∀ {j'}, (∀ t', o = .next t' → X.LoopInv addr a P u j' (log ++ performed ns) t') →
        ∀ t', o = .next t' → (∃ j, X.InMacro addr a (.caspLoop (4 + u + 4)) j
          (log ++ performed ns) t') ∨ ∃ a' ∈ Macro.post a (.caspLoop (4 + u + 4)),
            X.Gamma addr a' (log ++ performed ns) t' :=
      fun h t' ht' => .inl ⟨_, P, u, rfl, h0, h t' ht'⟩
    obtain h' | h' | h' | h' | h' | h' | h' : j = 2 ∨ j = 3 ∨ (4 ≤ j ∧ j < 4 + u) ∨ j = 4 + u ∨
        j = 4 + u + 1 ∨ j = 4 + u + 2 ∨ j = 4 + u + 3 := by omega
    · subst h'
      rw [h2] at hl; cases hl
      obtain ⟨hreq, h⟩ := loop_movLo H hap hI h2 hp
      exact ⟨hreq, wrap h⟩
    · subst h'
      rw [h3] at hl; cases hl
      obtain ⟨hreq, h⟩ := loop_movHi H hap hI h3 hp
      exact ⟨hreq, wrap h⟩
    · obtain ⟨l', hl', hul⟩ := hu (j - 4) (by omega)
      rw [show a.pc + 4 + (j - 4) = a.pc + j by omega, hl] at hl'
      cases hl'
      have hT : ∀ x ∈ l.writes, ∀ r ∈ [(X.ρ.pair P).lo, (X.ρ.pair P).hi, (X.ρ.pair .Cpy).lo,
          (X.ρ.pair .Cpy).hi], X.ρ.get x ≠ r := by
        intro x hx r hr
        have mx := roles_of hl (Line.writes_sub_regs _ x hx)
        have hPT : P ≠ .Tmp := by rcases hP with rfl | rfl <;> decide
        rcases updLine_writes hul with hw | hw <;> rw [hw] at hx <;>
          simp only [List.mem_singleton] at hx <;> subst hx <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
          rcases hr with rfl | rfl | rfl | rfl <;>
          first
          | exact H.ne mx mP1 (by simp [hPT.symm])
          | exact H.ne mx mP2 (by simp [hPT.symm])
          | exact H.ne mx mC1 (by simp)
          | exact H.ne mx mC2 (by simp)
      obtain ⟨hreq, h⟩ := loop_upd H hul hT h'.1 h'.2 hI hl hp
      exact ⟨hreq, wrap h⟩
    · subst h'
      rw [← Nat.add_assoc, h4] at hl; cases hl
      obtain ⟨hreq, h⟩ := loop_casp (N := N) H hz hobj hap hI (by rwa [Nat.add_assoc] at h4) hp
      exact ⟨hreq, wrap h⟩
    · subst h'
      rw [show a.pc + (4 + u + 1) = a.pc + 4 + u + 1 by omega, h5] at hl; cases hl
      obtain ⟨hreq, h⟩ := loop_cmp H hI
        (by rw [show a.pc + (4 + u + 1) = a.pc + 4 + u + 1 by omega]; exact h5) hp
      exact ⟨hreq, wrap h⟩
    · subst h'
      rw [show a.pc + (4 + u + 2) = a.pc + 4 + u + 2 by omega, h6] at hl; cases hl
      obtain ⟨hreq, h⟩ := loop_ccmp H hI
        (by rw [show a.pc + (4 + u + 2) = a.pc + 4 + u + 2 by omega]; exact h6) hp
      exact ⟨hreq, wrap h⟩
    · subst h'
      rw [show a.pc + (4 + u + 3) = a.pc + 4 + u + 3 by omega, h7] at hl; cases hl
      obtain ⟨hreq, h⟩ := loop_bne hI
        (by rw [show a.pc + (4 + u + 3) = a.pc + 4 + u + 3 by omega]; exact h7) hp
      exact ⟨hreq, fun t' ht' => .inr (h t' ht')⟩

end Dispatch

end AArch64Asm.Atomic.Effects
