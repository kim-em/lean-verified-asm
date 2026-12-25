/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Program.Hardening

/-!
# The shadow-stack check keeps stores off the return-address slot

What the slot rules of `X86Asm.Program.Hardening` (`slotIssues`) prove about an accepted program.
The check interprets `%rsp` abstractly (`St`): the CFA minus `%rsp`, the frame pointer, and the
frame addresses it follows in registers and frame cells. `St.Concrete st cfa r` says those facts
hold of concrete registers `r` when the CFA is `cfa`.

* `slotIssues_nil_slotSafe`: an instruction with no slot issue, and no unmodelled store, has
  every store of its footprint (`Footprint.effects`) `SlotSafe` at the state the scan reached it
  with.
* `St.storeMisses_sound`, `St.pushMisses_sound`, `St.locMisses_sound`: under the facts, a
  `SlotSafe` store writes no byte of the slot `[CFA - 8, CFA)` (`InSlot`), unless it goes
  through a pointer the check does not follow (`View.other`).
* `shstkIssues_nil_slotSafe`: in a program `shstkIssues` accepts, every instruction the scan
  reaches with known facts, in every code section, satisfies the above at the scan's state.

The premise, as for the rest of the check, is that the tracked facts hold of the run (they are
the abstract interpretation's invariant, not proved here against the semantics), and that stores
through pointers the check does not follow (arguments, loads from untracked memory, runtime
offsets and string counts) stay inside the objects they address.
-/

open Kraken.X64

@[expose] public section

namespace X86Asm.Hardening
/-- The byte at `x` is in the return-address slot `[cfa - 8, cfa)`. -/
def InSlot (cfa x : BitVec 64) : Prop := (x - (cfa - 8)).toNat < 8

/-- The address a location denotes, with the CFA `cfa` and `%rsp` = `rsp`. -/
def Loc.eval (cfa rsp : BitVec 64) : Loc → BitVec 64
  | .cfa c => cfa + BitVec.ofInt 64 c
  | .sp o => rsp + BitVec.ofInt 64 o

/-- The value a `Val` denotes. -/
def Val.eval (cfa rsp : BitVec 64) : Val → BitVec 64
  | .frame l => l.eval cfa rsp
  | .const k => BitVec.ofNat 64 k

/-- **The facts `st` hold of concrete registers `r` with the CFA `cfa`**: `%rsp` is `d` below the
CFA (and at least `lo` below it), without wrapping around; the frame pointer is `CFA - 16`; every
register in `vals` holds its value. The CFA is in the lower half of the address space, as every
user-space stack on x86-64 Linux is. -/
structure St.Concrete (st : St) (cfa : BitVec 64) (r : Reg64s) : Prop where
  cfa_lt : cfa.toNat < 2 ^ 63
  depth : ∀ k, st.d = some k → (r.get64 .rsp).toNat + k = cfa.toNat
  lower : ∀ l, st.lo = some l → (r.get64 .rsp).toNat + l ≤ cfa.toNat
  fp : st.fp = true → r.get64 .rbp = cfa - 16
  vals : ∀ x v, st.vals.lookup x = some v → r.get64 x = v.eval cfa (r.get64 .rsp)

theorem Loc.eval_add (cfa rsp : BitVec 64) (l : Loc) (k : Int) :
    (l.add k).eval cfa rsp = l.eval cfa rsp + BitVec.ofInt 64 k := by
  cases l <;> simp [Loc.add, Loc.eval, BitVec.ofInt_add, BitVec.add_assoc]

theorem St.regVal_eval {st : St} {cfa : BitVec 64} {r : Reg64s} (h : st.Concrete cfa r)
    {x : Reg64} {v : Val} (hv : st.regVal x = some v) : r.get64 x = v.eval cfa (r.get64 .rsp) := by
  have hc := cfa.isLt
  unfold St.regVal at hv
  cases x
  case rsp =>
    simp (config := { decide := true }) only [↓reduceIte, Option.some.injEq] at hv
    subst hv
    simp only [Val.eval, St.spLoc]
    cases hd : st.d with
    | some k =>
      have := h.depth k hd
      simp only [Loc.eval]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofInt]
      simp only [Width.bits, Nat.reducePow] at *
      omega
    | none => simp [Loc.eval]
  case rbp =>
    cases hfp : st.fp
    · simp (config := { decide := true }) only [hfp, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte] at hv
      exact h.vals _ v hv
    · simp (config := { decide := true }) only [hfp, ↓reduceIte,
        Option.some.injEq] at hv
      subst hv
      simp only [Val.eval, Loc.eval, h.fp hfp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_sub]
      have h16 : (16 : BitVec 64).toNat = 16 := rfl
      rw [h16]
      simp only [Nat.reducePow] at *
      omega
  all_goals
    simp (config := { decide := true }) only [↓reduceIte] at hv
    exact h.vals _ v hv

theorem St.regFrame_eval {st : St} {cfa : BitVec 64} {r : Reg64s} (h : st.Concrete cfa r)
    {x : Reg64} {l : Loc} (hl : st.regFrame x = some l) : r.get64 x = l.eval cfa (r.get64 .rsp) := by
  unfold St.regFrame at hl
  split at hl
  · rename_i l' hv
    cases hl
    exact St.regVal_eval h hv
  · cases hl

theorem inSlot_add_ofInt (cfa : BitVec 64) (δ : Int) :
    InSlot cfa (cfa + BitVec.ofInt 64 δ) ↔ ((δ + 8) % 2 ^ 64).toNat < 8 := by
  unfold InSlot
  have h8 : BitVec.ofInt 64 8 = 8 := rfl
  have : cfa + BitVec.ofInt 64 δ - (cfa - 8) = BitVec.ofInt 64 (δ + 8) := by
    rw [BitVec.ofInt_add, h8]
    generalize BitVec.ofInt 64 δ = x
    bv_omega
  rw [this, BitVec.toNat_ofInt]
  simp

/-- Every 64-bit value is `y` plus the difference of the two, as integers. -/
theorem eq_add_ofInt_sub (x y : BitVec 64) :
    x = y + BitVec.ofInt 64 ((x.toNat : Int) - y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  have := x.isLt
  have := y.isLt
  simp only [Nat.reducePow] at *
  omega

theorem Loc.eval_eq (cfa rsp : BitVec 64) (l : Loc) (t : Nat) :
    l.eval cfa rsp + BitVec.ofNat 64 t = cfa + BitVec.ofInt 64 (match l with
      | .cfa c => c + t
      | .sp o => ((rsp.toNat : Int) - cfa.toNat) + o + t) := by
  have ht : BitVec.ofNat 64 t = BitVec.ofInt 64 (t : Int) := by simp
  cases l with
  | cfa c => simp only [Loc.eval, ht, BitVec.ofInt_add, BitVec.add_assoc]
  | sp o =>
    simp only [Loc.eval, ht, BitVec.ofInt_add]
    conv => lhs; rw [eq_add_ofInt_sub rsp cfa]
    simp only [BitVec.add_assoc]

/-- **`locMisses` is sound**: under the facts, none of the `n` bytes at a location the check finds
missing the slot is in it. -/
theorem St.locMisses_sound {st : St} {cfa : BitVec 64} {r : Reg64s} (h : st.Concrete cfa r)
    {l : Loc} {n : Nat} (hm : st.locMisses l n = true) :
    ∀ t < n, ¬ InSlot cfa (l.eval cfa (r.get64 .rsp) + BitVec.ofNat 64 t) := by
  intro t ht
  rw [Loc.eval_eq, inSlot_add_ofInt]
  have hc := cfa.isLt
  have hr := (r.get64 .rsp).isLt
  have hcl := h.cfa_lt
  cases l with
  | cfa c =>
    simp only [St.locMisses, offBound, overlaps8, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hm
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hm
    have h1 := of_decide_eq_true h1
    have h2 := of_decide_eq_true h2
    have h3 := of_decide_eq_true h3
    simp only [Nat.reducePow, Int.reducePow, Width.bits] at *
    omega
  | sp o =>
    simp only [St.locMisses] at hm
    cases hd : st.d with
    | some k =>
      have := h.depth k hd
      simp only [hd] at hm
      simp only [offBound, overlaps8, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hm
      obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hm
      have h1 := of_decide_eq_true h1
      have h2 := of_decide_eq_true h2
      have h3 := of_decide_eq_true h3
      simp only [Nat.reducePow, Int.reducePow, Width.bits] at *
      omega
    | none =>
    cases hlo : st.lo with
    | some lo =>
      have := h.lower lo hlo
      simp only [hd, hlo] at hm
      simp only [offBound, Bool.and_eq_true] at hm
      obtain ⟨h1, h2, h3⟩ := hm
      have h1 := of_decide_eq_true h1
      have h2 := of_decide_eq_true h2
      have h3 := of_decide_eq_true h3
      simp only [Nat.reducePow, Int.reducePow, Width.bits] at *
      omega
    | none => simp [hd, hlo] at hm

theorem constValue_interp [Kraken.Labels] [SymbolResolver] {e : ConstExpr} {v : _root_.Int64}
    (h : X86.constValue e = some v) (p : Std.Rco _root_.Int64) : e.interp! p = v := by
  induction e generalizing v with
  | int64 i =>
    simp only [X86.constValue, Option.some.injEq] at h
    simp [ConstExpr.interp!, h]
  | add a b iha ihb =>
    simp only [X86.constValue, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp [ConstExpr.interp!, iha hx, ihb hy]
  | sub a b iha ihb =>
    simp only [X86.constValue, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp [ConstExpr.interp!, iha hx, ihb hy]
  | _ => simp [X86.constValue] at h

theorem constNat_interp [Kraken.Labels] [SymbolResolver] {e : ConstExpr} {k : Int}
    (h : constNat e = some k) (p : Std.Rco _root_.Int64) : (e.interp! p).toInt = k := by
  simp only [constNat, Option.map_eq_some_iff] at h
  obtain ⟨v, hv, rfl⟩ := h
  rw [constValue_interp hv]

/-- **An address the check locates is the address Kraken computes** (at the 64-bit address
size). -/
theorem St.addrView_interp [Kraken.Labels] [SymbolResolver] {st : St} {cfa : BitVec 64}
    {r : Reg64s} (h : st.Concrete cfa r) {a : AddrExpr} {l : Loc} (hv : st.addrView a = .loc l)
    (p : Std.Rco _root_.Int64) :
    @AddrExpr.interp _ _ ⟨.W64⟩ a r p = l.eval cfa (r.get64 .rsp) := by
  obtain ⟨base, idx, disp, seg⟩ := a
  cases base with
  | none => simp [St.addrView] at hv
  | some br =>
    cases br with
    | rip => simp [St.addrView] at hv
    | reg b =>
      cases hf : st.regFrame b with
      | none => simp [St.addrView, hf] at hv
      | some lb =>
        cases hk : constNat disp with
        | none =>
          simp only [St.addrView, hf, hk] at hv
          split at hv <;> cases hv
        | some k =>
          cases idx with
          | some _ =>
            simp only [St.addrView, hf, hk, Option.isNone_some, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte] at hv
            split at hv <;> cases hv
          | none =>
            cases seg with
            | some _ =>
              simp only [St.addrView, hf, hk, Option.isNone_some, Option.isNone_none,
                Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hv
              split at hv <;> cases hv
            | none =>
              simp only [St.addrView, hf, hk, Option.isNone_none, Bool.and_self, ↓reduceIte,
                View.loc.injEq] at hv
              subst hv
              simp only [AddrExpr.interp]
              rw [Loc.eval_add, ← St.regFrame_eval h hf, constNat_interp hk]
              simp [BitVec.toAddressSize, BitVec.take, BitVec.ofInt_add, BitVec.signed]

/-- A string store (`stos`, `movs`). -/
def isStringStore : Instr → Bool
  | .regular _ _ (.stos _) _ | .regular _ _ (.movs _) _ => true
  | _ => false

open X86Asm.Footprint (MemWrite) in
theorem mems_append (a b : X86Asm.Footprint.Effects) : (a ++ b).mems = a.mems ++ b.mems := rfl

open X86Asm.Footprint (MemWrite Effects) in
theorem not_implicit_dst {w : Width} (aw : Width) (d : RegOrMem w) (s : String) :
    MemWrite.implicit s ∉ (Effects.dst aw d).mems := by
  cases d <;> simp [Effects.dst, Effects.reg, Effects.gpr, Effects.mem]

open X86Asm.Footprint (MemWrite Effects) in
theorem not_implicit_bitDst {w : Width} (aw : Width) (d : RegOrMem w) (x : Operand w) (s : String) :
    MemWrite.implicit s ∉ (Effects.bitDst aw d x).mems := by
  unfold Effects.bitDst
  split
  · simp
  · exact not_implicit_dst aw _ s

open X86Asm.Footprint (MemWrite Effects) in
theorem not_implicit_popDst {w : Width} (aw : Width) (d : RegOrMem w) (s : String) :
    MemWrite.implicit s ∉ (Effects.popDst aw d).mems := by
  unfold Effects.popDst
  split
  · split <;> simp [Effects.mem]
  · exact not_implicit_dst aw _ s

open X86Asm.Footprint (MemWrite Effects) in
theorem not_implicit_avxDst {w : AvxWidth} (aw : Width) (n : Nat) (d : AvxRegOrMem w) (s : String) :
    MemWrite.implicit s ∉ (Effects.avxDst aw n d).mems := by
  cases d <;> simp [Effects.avxDst, Effects.mem]

/-- **Only `push`, `call` and the string stores store implicitly** (the footprint's
`MemWrite.implicit`). -/
theorem mem_implicit {i : Instr} {s : String}
    (h : Footprint.MemWrite.implicit s ∈ (Footprint.effects i).mems) :
    pushes i = true ∨ isStringStore i = true := by
  cases i with
  | regular aw w op lk =>
    cases op
    case imul d _ _ => cases d <;> simp_all [Footprint.effects, Footprint.opEffects, mems_append,
        not_implicit_dst, Footprint.Effects.fl]
    all_goals first
      | (simp_all [Footprint.effects, Footprint.opEffects, mems_append,
          not_implicit_dst, not_implicit_bitDst, not_implicit_popDst,
          Footprint.Effects.reg, Footprint.Effects.gpr, Footprint.Effects.fl, Footprint.Effects.br,
          Footprint.Effects.stack, Footprint.Effects.mem, pushes, isStringStore]; done)
      | (simp only [Footprint.effects, Footprint.opEffects] at h
         split at h <;> simp_all [mems_append, Footprint.Effects.gpr, Footprint.Effects.fl])
  | avx aw w op =>
    cases op <;>
      simp_all [Footprint.effects, Footprint.avxEffects,
        not_implicit_dst, not_implicit_avxDst, Footprint.Effects.reg,
        Footprint.Effects.gpr, Footprint.Effects.fl, Footprint.Effects.vec]

/-- **What the check establishes of one store of the footprint** of `i` at the state `st`: an
explicit store misses the return-address slot (`St.storeMisses`: located exactly and missing it,
or not through `%rsp`, the frame pointer or a frame address the check knows, the pointers it does
not follow); there is no dynamically addressed store; the 8 bytes a `push` or `call` writes below
`%rsp` miss it; and a string store through a known frame address misses it over the bytes it is
checked over (`St.stringRange`), or `%rdi` holds no frame address the check knows. -/
def St.SlotSafe (st : St) (i : Instr) : Footprint.MemWrite → Prop
  | .addr _ a n => st.storeMisses a n = true
  | .dynamic .. => False
  | .implicit _ =>
    match i with
    | .regular _ _ (.push _) _ | .regular _ _ (.call ..) _ =>
      st.locMisses (st.spLoc.add (-8)) 8 = true
    | .regular .W64 _ (.stos _) _ | .regular .W64 _ (.movs _) _ =>
      match st.stringRange i with
      | some (l, n) => st.locMisses l n = true
      | none => st.regFrame .rdi = none
    | _ => False

theorem stringRange_none {st : St} {i : Instr} (hs : isStringStore i = true)
    (h : st.stringRange i = none) : st.regFrame .rdi = none := by
  cases i with
  | regular aw w op lk =>
    cases op <;> simp [isStringStore] at hs <;>
    · cases hf : st.regFrame .rdi with
      | none => rfl
      | some l =>
        revert h
        simp only [St.stringRange, hf]
        split <;> (try split) <;> (try split) <;> simp
  | avx => simp [isStringStore] at hs

/-- **The check refuses every store of the footprint that may write the return-address slot**:
with no slot issue (`slotIssues`) and no unmodelled store (`unmodelledStore`, refused
syntactically), every store the footprint of `i` reports (`Footprint.effects`) is `SlotSafe` at
`st`. -/
theorem slotIssues_nil_slotSafe {st : St} {i : Instr} (h : slotIssues st i = [])
    (hu : unmodelledStore i = none) : ∀ m ∈ (Footprint.effects i).mems, st.SlotSafe i m := by
  simp only [slotIssues, List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨hpush, hstore⟩, hstr⟩, -⟩, -⟩, -⟩ := h
  intro m hm
  cases m with
  | addr aw a n =>
    have hw := mem_memWrites hm
    simp only [St.SlotSafe]
    split at hstore
    · rename_i hany
      cases hstore
    · rename_i hany
      simp only [List.any_eq_true, Bool.not_eq_true', not_exists, not_and,
        Bool.not_eq_false] at hany
      exact hany _ hw
  | dynamic aw a w =>
    have := unmodelledStore_of_dynamic hm
    simp [hu] at this
  | implicit w =>
    rcases mem_implicit hm with hp | hs
    · simp only [hp, Bool.true_and] at hpush
      split at hpush
      · cases hpush
      · rename_i hmiss
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hmiss
        cases i with
        | regular aw wd op lk =>
          cases op <;> simp [pushes] at hp <;> simp [St.SlotSafe, hmiss]
        | avx => simp [pushes] at hp
    · cases i with
      | regular aw wd op lk =>
        cases op <;> simp [isStringStore] at hs
        all_goals
          -- (A string store at a narrow address size is unmodelled.)
          cases aw <;> simp (config := { decide := true }) [unmodelledStore, Footprint.effects,
            Footprint.opEffects] at hu
          simp only [St.SlotSafe]
          split
          · rename_i l n hr
            simp only [hr] at hstr
            split at hstr
            · rename_i hl
              exact hl
            · cases hstr
          · rename_i hr
            exact stringRange_none (by simp [isStringStore]) hr
      | avx => simp [isStringStore] at hs

/-! ### What `SlotSafe` means for the bytes written -/

/-- An explicit store that is `SlotSafe` (at the 64-bit address size) writes none of the slot's
bytes, under the facts, unless the check does not follow its address (`View.other`: neither
`%rsp`, nor the frame pointer, nor a frame address the check knows at an exact offset). -/
theorem St.storeMisses_sound [Kraken.Labels] [SymbolResolver] {st : St} {cfa : BitVec 64}
    {r : Reg64s} (h : st.Concrete cfa r) {a : AddrExpr} {n : Nat}
    (hs : st.storeMisses a n = true) (p : Std.Rco _root_.Int64) :
    (∀ t < n, ¬ InSlot cfa (@AddrExpr.interp _ _ ⟨.W64⟩ a r p + BitVec.ofNat 64 t)) ∨
      st.addrView a = .other := by
  unfold St.storeMisses at hs
  split at hs
  · rename_i l hl
    left
    rw [St.addrView_interp h hl]
    exact St.locMisses_sound h hs
  · cases hs
  · rename_i hl
    exact .inr hl

/-- The 8 bytes a `push` or `call` writes below `%rsp`, when `SlotSafe`, are not in the slot. -/
theorem St.pushMisses_sound {st : St} {cfa : BitVec 64} {r : Reg64s} (h : st.Concrete cfa r)
    (hs : st.locMisses (st.spLoc.add (-8)) 8 = true) :
    ∀ t < 8, ¬ InSlot cfa (r.get64 .rsp - 8 + BitVec.ofNat 64 t) := by
  have hsp : r.get64 .rsp = st.spLoc.eval cfa (r.get64 .rsp) :=
    St.regVal_eval (v := .frame st.spLoc) h (by simp (config := {decide := true}) [St.regVal])
  have := St.locMisses_sound h hs
  rw [Loc.eval_add, ← hsp] at this
  have h8 : BitVec.ofInt 64 (-8) = -8 := rfl
  rw [h8, ← BitVec.sub_eq_add_neg] at this
  exact this

/-! ### In an accepted program -/

/-- The scan state before item `k` of a pass over `items` with the label states `labelIn`. -/
def passBefore (cx : Ctx) (items : Array (VerifiedAsm.Pos × Item)) (labelIn : Std.HashMap Kraken.Label In)
    (k : Nat) : Scan :=
  ((items.zipIdx.toList.take k).foldl
    (scanPass.pairStep cx (itemDefs items) (failLabels cx.localFail items) labelIn
      (items.map (·.2))) ({}, #[])).1

theorem foldl_pair_acc {σ α β : Type} (f : σ → α → σ) (g : σ → α → List β) :
    ∀ (xs : List α) (s : σ) (acc : Array β) (b : β), b ∈ acc →
      b ∈ (xs.foldl (fun p x => (f p.1 x, p.2 ++ (g p.1 x).toArray)) (s, acc)).2
  | [], _, _, _, hb => hb
  | x :: xs, s, acc, b, hb => foldl_pair_acc f g xs _ _ b (by simp [hb])

/-- Everything a step of a pair fold appends is in its result. -/
theorem foldl_pair_mem {σ α β : Type} (f : σ → α → σ) (g : σ → α → List β) :
    ∀ (xs : List α) (s : σ) (acc : Array β) (k : Nat) (hk : k < xs.length) (b : β),
      b ∈ g ((xs.take k).foldl (fun p x => (f p.1 x, p.2 ++ (g p.1 x).toArray)) (s, acc)).1 xs[k] →
      b ∈ (xs.foldl (fun p x => (f p.1 x, p.2 ++ (g p.1 x).toArray)) (s, acc)).2
  | [], _, _, _, hk, _, _ => absurd hk (by simp)
  | x :: xs, s, acc, 0, _, b, hb =>
    foldl_pair_acc f g xs _ _ b (by simp at hb; simp [hb])
  | x :: xs, s, acc, k + 1, hk, b, hb =>
    foldl_pair_mem f g xs _ _ k (by simpa using hk) b (by simpa using hb)

theorem pairStep_eq (cx : Ctx) (defs fails : Std.HashSet Kraken.Label)
    (labelIn : Std.HashMap Kraken.Label In) (plain : Array Item) :
    scanPass.pairStep cx defs fails labelIn plain =
      fun p x => (scanPass.step cx defs fails labelIn plain p.1 x.1.1 x.1.2 x.2,
        p.2 ++ (slotIssuesAt p.1 x.1.1 x.1.2).toArray) := by
  funext p x
  obtain ⟨sc, slot⟩ := p
  obtain ⟨⟨pos, it⟩, ii⟩ := x
  rfl

/-- In a pass with no issue, no instruction has a slot issue at the state before it. -/
theorem scanPass_slot {cx : Ctx} {items : Array (VerifiedAsm.Pos × Item)}
    {labelIn : Std.HashMap Kraken.Label In}
    (h : (scanPass cx items (itemDefs items) (failLabels cx.localFail items) labelIn).issues = #[])
    {k : Nat} (hk : k < items.size) {i : Instr} {st : St}
    (hi : items[k].2 = .kraken (.instr i)) (hst : (passBefore cx items labelIn k).cur = some st) :
    slotIssues st i = [] := by
  rcases hsl : slotIssues st i with _ | ⟨w, ws⟩
  · rfl
  · exfalso
    have hk' : k < items.zipIdx.toList.length := by simpa using hk
    have hmem := foldl_pair_mem
      (fun sc x => scanPass.step cx (itemDefs items) (failLabels cx.localFail items) labelIn
        (items.map (·.2)) sc x.1.1 x.1.2 x.2)
      (fun sc x => slotIssuesAt sc x.1.1 x.1.2) items.zipIdx.toList {} #[] k hk'
      (items[k].1, w) (by
        rw [← pairStep_eq]
        have hx : items.zipIdx.toList[k] = (items[k], k) := by
          rw [Array.getElem_toList, Array.getElem_zipIdx]; simp
        simp only [hx, slotIssuesAt, hi]
        unfold passBefore at hst
        rw [hst]
        simp [hsl])
    rw [← pairStep_eq, Array.foldl_toList] at hmem
    unfold scanPass at h
    revert h hmem
    generalize Array.foldl _ _ _ = res
    obtain ⟨sc, slot⟩ := res
    intro h hmem
    simp only at h
    have := congrArg Array.size h
    simp only [Array.size_append, Array.size_empty] at this
    have : slot.size = 0 := by omega
    simp [Array.eq_empty_of_size_eq_zero this] at hmem

theorem sectionScan_go_nil {cx : Ctx} {items : Array (VerifiedAsm.Pos × Item)}
    {defs fails : Std.HashSet Kraken.Label} {first : VerifiedAsm.Pos} :
    ∀ (fuel : Nat) (labelIn : Std.HashMap Kraken.Label In),
      (sectionScan.go cx items defs fails first fuel labelIn).issues = #[] →
      ∃ L, (scanPass cx items defs fails L).issues = #[]
  | 0, labelIn, h => by
    simp only [sectionScan.go] at h
    have := congrArg Array.size h
    simp at this
  | fuel + 1, labelIn, h => by
    simp only [sectionScan.go] at h
    split at h
    · exact ⟨labelIn, h⟩
    · exact sectionScan_go_nil fuel _ h

theorem syntaxIssue_none {cx : Ctx} {i : Instr} (h : syntaxIssue cx i = none) :
    unmodelledStore i = none := by
  unfold syntaxIssue at h
  split at h
  · simp [unmodelledStore, Footprint.effects, Footprint.opEffects, Footprint.Effects.br, memWrites]
  · simp [unmodelledStore, Footprint.effects, Footprint.opEffects, Footprint.Effects.br, memWrites]
  · simp [unmodelledStore, Footprint.effects, Footprint.opEffects, Footprint.Effects.br,
      Footprint.Effects.stack, memWrites, mems_append]
  · exact h

/-- **In a program the shadow-stack check accepts, no store the footprint reports can write the
return-address slot**: for every code section (`codeGroups`) there are label states (the ones the
scan converged to) such that, at every instruction the scan reaches with known stack facts, every
store of the instruction's footprint is `SlotSafe` there (`St.storeMisses_sound`,
`St.pushMisses_sound`, `St.locMisses_sound`: under the facts, none of its bytes is in the slot,
except through a pointer the check does not follow). -/
theorem shstkIssues_nil_slotSafe {p : Program} {cm : VerifiedAsm.CodeModel} (h : shstkIssues p cm = []) :
    ∀ items ∈ codeGroups p, ∃ labelIn : Std.HashMap Kraken.Label In,
      ∀ (k : Nat) (hk : k < items.size) (i : Instr) (st : St),
        items[k].2 = .kraken (.instr i) →
        (passBefore (Ctx.of p false) items labelIn k).cur = some st →
        ∀ m ∈ (Footprint.effects i).mems, st.SlotSafe i m := by
  intro items hitems
  simp only [shstkIssues, List.append_eq_nil_iff] at h
  obtain ⟨⟨hsyn, hscan⟩, -⟩ := h
  have hsec : (sectionScan (Ctx.of p false) items).issues = #[] := by
    have hmem : sectionScan (Ctx.of p false) items ∈ scans p false :=
      List.mem_map.mpr ⟨items, hitems, rfl⟩
    have := List.flatMap_eq_nil_iff.mp hscan _ hmem
    exact Array.toList_eq_nil_iff.mp this
  obtain ⟨L, hL⟩ := sectionScan_go_nil _ _ hsec
  refine ⟨L, fun k hk i st hi hst => ?_⟩
  have hslot := scanPass_slot hL hk hi hst
  have hgroup := List.flatMap_eq_nil_iff.mp hsyn items hitems
  have hu : syntaxIssue (Ctx.of p false) i = none := by
    simp only [groupSyntaxIssues, List.filterMap_eq_nil_iff] at hgroup
    have := hgroup items[k] (by simp)
    rw [hi] at this
    simpa using this
  exact slotIssues_nil_slotSafe hslot (syntaxIssue_none hu)

end X86Asm.Hardening
