/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.DynTouches
public import AArch64Asm.Frame.Proof.DynBody

/-!
# What one instruction keeps, for the caller's guard

Milestone 21, step 21.6: the per-instruction facts the caller's guard
(`AArch64Asm.Frame.Proof.DynGuard`) needs at every step of a checked dynamic body, for every
operation, not a list of the ones the dynamic-area parts use.

* `RegsFrame w a b`: from registers `a` to `b`, `x29` is kept unless `w` (a `Writes`, the
  emitter's account of what an instruction writes, `AArch64Asm.Frame.Code`) lists it, and `sp`
  is kept unless `w` writes it.
* `Nexts.op_frame`: **every operation** continues, through its fall-through or a branch, only
  to states whose registers are a `RegsFrame` of its `Writes.ofOp` from the start's, and a
  direct branch only to its target (`JmpOk`). So the checks the emitter makes of a code part
  (`directiveProblem`: no write to `sp`, none to `x29` in a dynamic frame) are the facts the
  guard uses: `nop`, a load, a store through `x29` without writeback (`str x0, [x29, #16]`), an
  atomic, a call by `bl` or `blr`, each keeps `x29` and `sp`.
* The memory primitives keep the registers (`Nexts.store_regs`, `Nexts.unknownAt_regs`,
  `Nexts.storeExclusiveAt_regs`, ...): a store, an UNKNOWN write, a store-exclusive changes
  memory, the monitor and its status register only.
* At an instruction of a unit: `path_frame` (every raw path of its step to a next state, read
  from `Nexts.op_frame`), `path_call` (a call, `bl`, `blr` or `blr` of a TLS descriptor, sets
  `x30` to its next address and keeps `x29`), `callAt_of_instr`, `brAt_of_instr`.
* `ProbeAt`, `probeAt_of`: a probe's state, whose every step touches exactly `sp`.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Writes

@[expose] public section

namespace AArch64Asm.Frame

/-! ## The registers an instruction keeps -/

/-- **`b` keeps what `w` does not write of `a`**: `x29`, unless `w` lists it, and `sp`, unless
`w` writes it. -/
def RegsFrame (w : Writes) (a b : Reg64s) : Prop :=
  (XReg.X29 ∉ w.xregs → b.X29 = a.X29) ∧ (w.sp = false → b.SP = a.SP)

namespace RegsFrame

variable {w w' : Writes} {a b c : Reg64s}

theorem of_eq (h : b = a) : RegsFrame w a b := ⟨fun _ => by rw [h], fun _ => by rw [h]⟩

theorem trans (h₁ : RegsFrame w a b) (h₂ : RegsFrame w b c) : RegsFrame w a c :=
  ⟨fun h => (h₂.1 h).trans (h₁.1 h), fun h => (h₂.2 h).trans (h₁.2 h)⟩

/-- A frame of fewer writes is one of more. -/
theorem mono (h : RegsFrame w a b) (hx : XReg.X29 ∈ w.xregs → XReg.X29 ∈ w'.xregs)
    (hs : w.sp = true → w'.sp = true) : RegsFrame w' a b :=
  ⟨fun h' => h.1 fun h'' => h' (hx h''), fun h' => h.2 (by
    cases hw : w.sp
    · rfl
    · rw [hs hw] at h'; cases h')⟩

@[simp] theorem ofZr_sp {w : RegWidth} (d : RegOrZr w) : (Writes.ofZr d).sp = false := by
  rcases d with ⟨_ | _, _⟩ <;> rfl

@[simp] theorem append_xregs (w w' : Writes) : (w ++ w').xregs = w.xregs ++ w'.xregs := rfl

@[simp] theorem append_sp (w w' : Writes) : (w ++ w').sp = (w.sp || w'.sp) := rfl

/-- Two frames in sequence are one of both writes. -/
theorem seq (h₁ : RegsFrame w a b) (h₂ : RegsFrame w' b c) : RegsFrame (w ++ w') a c :=
  trans (h₁.mono (by simp; exact .inl) (by simp; exact .inl))
    (h₂.mono (by simp; exact .inr) (by simp; exact .inr))

/-- Two frames in sequence, the second's writes first. -/
theorem seq' (h₁ : RegsFrame w' a b) (h₂ : RegsFrame w b c) : RegsFrame (w ++ w') a c :=
  trans (h₁.mono (by simp; exact .inr) (by simp; exact .inr))
    (h₂.mono (by simp; exact .inl) (by simp; exact .inl))

/-- A write to `Xn|XZR`. -/
theorem zr {w : RegWidth} (d : RegOrZr w) (v : w.type) (a : Reg64s) :
    RegsFrame (Writes.ofZr d) a (a.setRegOrZr d v) := by
  refine ⟨fun h => ?_, fun _ => SP_setRegOrZr a d v⟩
  rcases d with ⟨r | _, w⟩
  · refine X29_setRegOrZr a _ ?_ v
    cases r <;> first | rfl | simp [Writes.ofZr] at h
  · cases w <;> rfl

/-- A write to `Xn|SP`. -/
theorem sp {w : RegWidth} (d : RegOrSp w) (v : w.type) (a : Reg64s) :
    RegsFrame (Writes.ofSp d) a (a.setRegOrSp d v) := by
  rcases d with ⟨r | _, w⟩
  · refine ⟨fun h => X29_setRegOrSp a _ ?_ v, fun _ => by simp⟩
    cases r <;> first | rfl | simp [Writes.ofSp] at h
  · exact ⟨fun _ => X29_setRegOrSp a _ rfl v, fun h => by simp [Writes.ofSp] at h⟩

/-- An address's writeback (a pre- or post-indexed access writes its base). -/
theorem addr [Kraken.Labels] [SymbolResolver] (m : AddrExpr) (s : MachineData)
    (q : Std.Rco Int64) : RegsFrame (Writes.ofAddr m) s.regs (m.eval s q).2.regs := by
  rcases m with ⟨b, ⟨⟨_, _ | _⟩⟩ | _⟩
  · exact of_eq rfl
  · exact sp _ _ _
  · exact of_eq rfl

/-- A literal's or an address's writeback. -/
theorem addrOrLit [Kraken.Labels] [SymbolResolver] (m : AddrExpr) (s : MachineData)
    (q : Std.Rco Int64) : RegsFrame (Writes.ofAddrOrLit (.addr m)) s.regs (m.eval s q).2.regs :=
  addr m s q

end RegsFrame

/-! ## Memory keeps the registers -/

namespace Nexts

variable {P : MachineState → Prop}

theorem pass {k : Bool → Effects} (h : ∀ b, Nexts P (k b)) : Nexts P (.exclusive_pass k) :=
  fun ls st hr => by
    cases hr with
    | pass b hr => exact h b _ st hr

/-- **A store keeps the registers**: it changes memory only. -/
theorem store_regs {s : MachineData} {addr : BitVec 64} {w : MemWidth} {v : w.type}
    {ret : MachineData → Effects} (h : ∀ s', s'.regs = s.regs → Nexts P (ret s')) :
    Nexts P (s.store addr v ret) := by
  unfold MachineData.store
  refine access (fun _ _ h => write h) ?_
  split
  · exact h _ rfl
  · split
    · exact h _ rfl
    · exact deviceView fun _ => reject (by simp [IsReject])

theorem baseCheckSPAlignment {m : BaseAddrExpr} {s : MachineData} {ok : Unit → Effects}
    (h : Nexts P (ok ())) : Nexts P (m.checkSPAlignment s ok) := by
  unfold BaseAddrExpr.checkSPAlignment
  split
  · split
    · exact reject (by simp [IsReject])
    · exact h
  · exact h

theorem checkAlignment {a : BitVec 64} {n : Nat} {ok : Unit → Effects} (h : Nexts P (ok ())) :
    Nexts P (Kraken.AArch64.checkAlignment a n ok) := by
  unfold Kraken.AArch64.checkAlignment
  split
  · exact reject (by simp [IsReject])
  · exact h

theorem baseLoad {m : BaseAddrExpr} {s : MachineData} {w : MemWidth}
    {ret : w.type → MachineData → Effects} (h : ∀ v, Nexts P (ret v s)) :
    Nexts P (m.interpLoad s ret) :=
  baseCheckSPAlignment (checkAlignment (load_self h))

theorem baseStore {m : BaseAddrExpr} {s : MachineData} {w : MemWidth} {x : w.type}
    {ret : MachineData → Effects} (h : ∀ s', s'.regs = s.regs → Nexts P (ret s')) :
    Nexts P (m.interpStore s x ret) :=
  baseCheckSPAlignment (checkAlignment (store_regs h))

theorem atomic {m : BaseAddrExpr} {s : MachineData} {n : Nat} {body : BitVec 64 → Effects}
    (h : ∀ a, Nexts P (body a)) : Nexts P (m.interpAtomic s n body) :=
  baseCheckSPAlignment (checkAlignment (access (fun _ _ h => read h)
    (access (fun _ _ h => write h) (h _))))

theorem atomicOp {m : BaseAddrExpr} {s : MachineData} {w : MemWidth} {op : AtomicOp}
    {x : w.type} {ret : w.type → MachineData → Effects}
    (h : ∀ x s', s'.regs = s.regs → Nexts P (ret x s')) :
    Nexts P (m.interpAtomicOp s op x ret) :=
  atomic fun _ => load_self fun _ => store_regs fun _ h₂ => h _ _ h₂

theorem writeFailedCAS {s : MachineData} {wr : (MachineData → Effects) → Effects}
    {ret : MachineData → Effects} (hw : Nexts P (wr ret)) (h : Nexts P (ret s)) :
    Nexts P (Kraken.AArch64.writeFailedCAS s wr ret) :=
  undefined fun b => by cases b <;> simpa [Kraken.AArch64.writeFailedCAS] using ‹_›

theorem cas {m : BaseAddrExpr} {s : MachineData} {w : MemWidth} {c x : w.type}
    {ret : w.type → MachineData → Effects}
    (h : ∀ x s', s'.regs = s.regs → Nexts P (ret x s')) : Nexts P (m.interpCAS s c x ret) := by
  refine atomic fun _ => load_self fun o => ?_
  split
  · exact store_regs fun _ h₂ => h _ _ h₂
  · exact writeFailedCAS (store_regs fun _ h₂ => h _ _ h₂) (h _ _ rfl)

theorem casp {m : BaseAddrExpr} {s : MachineData} {w : RegWidth} {c₁ c₂ x₁ x₂ : w.type}
    {ret : w.type → w.type → MachineData → Effects}
    (h : ∀ x y s', s'.regs = s.regs → Nexts P (ret x y s')) :
    Nexts P (m.interpCASP s c₁ c₂ x₁ x₂ ret) := by
  refine atomic fun _ => load_self fun o => ?_
  dsimp only
  split
  · exact store_regs fun _ h₂ => h _ _ _ h₂
  · exact writeFailedCAS (store_regs fun _ h₂ => h _ _ _ h₂) (h _ _ _ rfl)

theorem loadExclusive {m : BaseAddrExpr} {s : MachineData} {n : Nat} {pair : Bool}
    {ld : BitVec 64 → MachineData → Effects}
    (h : ∀ a s', s'.regs = s.regs → Nexts P (ld a s')) :
    Nexts P (m.interpLoadExclusive s n pair ld) := by
  refine baseCheckSPAlignment ?_
  dsimp only
  split
  · exact reject (by simp [IsReject, Kraken.AArch64.exclusiveTagged])
  · split
    · exact checkAlignment (h _ _ rfl)
    · exact reject (by simp [IsReject, Kraken.AArch64.exclusiveOutsideMemory])

/-- Making bytes UNKNOWN keeps the registers. -/
theorem unknownAt_regs {s : MachineData} {a : BitVec 64} {n : Nat} {k : MachineData → Effects}
    (h : ∀ s', s'.regs = s.regs → Nexts P (k s')) : Nexts P (s.unknownAt a n k) := by
  induction n generalizing s a with
  | zero => exact h _ rfl
  | succ n ih =>
    simp only [MachineData.unknownAt]
    split
    · exact undefined fun _ => ih fun s' hs => h s' hs
    · exact ih h

/-- **A store-exclusive keeps the registers but its status**: whatever the monitor, it changes
memory, the monitor and the status register only. -/
theorem storeExclusiveAt_regs {s : MachineData} {a : BitVec 64} {st : RegOrZr .W32} {n : Nat}
    {pair tc : Bool} {m : Nat} {x : Option (BitVec m)} {ret : MachineData → Effects}
    (h : ∀ (s' : MachineData) (v : BitVec 32), s'.regs = s.regs →
      Nexts P (s'.setRegOrZr st v ret)) :
    Nexts P (s.storeExclusiveAt a st n pair tc x ret) := by
  have unk : ∀ {s' : MachineData}, s'.regs = s.regs → ∀ (b : BitVec 64) (k : Nat)
      (k₁ : MachineData → Effects), (∀ s'', s''.regs = s.regs → Nexts P (k₁ s'')) →
      Nexts P (s'.unknownAt b k k₁) :=
    fun hs _ _ _ hk => unknownAt_regs fun _ h' => hk _ (h'.trans hs)
  unfold MachineData.storeExclusiveAt
  dsimp only
  repeat' first
    | exact h _ _ rfl
    | (refine undefined fun _ => ?_)
    | (refine Nexts.pass fun _ => ?_)
    | (refine access (fun _ _ h => write h) ?_)
    | (refine unk (by rfl) _ _ _ fun _ hs => ?_)
    | exact h _ _ (by exact hs)
    | exact h _ _ (by simp [MachineData.write])
    | (refine unk (by exact hs) _ _ _ fun _ hs => ?_)
    | (refine reject ?_; simp [IsReject, Kraken.AArch64.exclusiveTagged,
        Kraken.AArch64.exclusiveOutsideMemory]; done)
    | split

theorem storeExclusive {m : BaseAddrExpr} {s : MachineData} {st : RegOrZr .W32} {n : Nat}
    {pair : Bool} {k : Nat} {x : BitVec k} {ret : MachineData → Effects}
    (h : ∀ (s' : MachineData) (v : BitVec 32), s'.regs = s.regs →
      Nexts P (s'.setRegOrZr st v ret)) :
    Nexts P (m.interpStoreExclusive s st n pair x ret) :=
  baseCheckSPAlignment (storeExclusiveAt_regs h)

/-- A register overlap: UNDEFINED, a `nop`, or the instruction. -/
theorem overlap {s : MachineData} {ret : MachineData → Effects} {o : Effects}
    (h : Nexts P (ret s)) (ho : Nexts P o) : Nexts P (s.overlap ret o) := by
  unfold MachineData.overlap
  refine undefined fun u => ?_
  split
  · exact reject (by simp [IsReject])
  · refine undefined fun b => ?_
    split
    · exact h
    · exact ho

theorem storeExclusiveOverlaps {m : BaseAddrExpr} {s : MachineData} {st : RegOrZr .W32}
    {d : Bool} {n : Nat} {pair : Bool} {k : Nat} {x : BitVec k} {ret : MachineData → Effects}
    (h₀ : Nexts P (ret s))
    (h : ∀ (s' : MachineData) (v : BitVec 32), s'.regs = s.regs →
      Nexts P (s'.setRegOrZr st v ret)) :
    Nexts P (m.interpStoreExclusiveOverlaps s st d n pair x ret) := by
  unfold BaseAddrExpr.interpStoreExclusiveOverlaps
  dsimp only
  have hst : ∀ y : Option (BitVec k), Nexts P (if st.isBase m.base then
      s.overlap ret (.undefined fun a : BitVec 64 =>
        s.storeExclusiveAt a st n pair m.tagChecked y ret)
    else match y with
      | some y => m.interpStoreExclusive s st n pair y ret
      | none => m.checkSPAlignment s (fun _unit =>
          s.storeExclusiveAt (m.eval s) st n pair m.tagChecked (n := k) none ret)) := by
    intro y
    split
    · exact overlap h₀ (undefined fun _ => storeExclusiveAt_regs h)
    · rcases y with _ | y
      · exact baseCheckSPAlignment (storeExclusiveAt_regs h)
      · exact storeExclusive h
  split
  · exact overlap h₀ (hst none)
  · exact hst (some x)

variable [Kraken.Labels] [SymbolResolver]

/-- A load from an address continues from its writeback's state. -/
theorem interpLoad_eval {w : MemWidth} {m : AddrExpr} {s : MachineData} {q : Std.Rco Int64}
    {ret : w.type → MachineData → Effects} (h : ∀ v, Nexts P (ret v (m.eval s q).2)) :
    Nexts P (m.interpLoad s q ret) := by
  unfold AddrExpr.interpLoad
  refine checkSPAlignment ?_
  generalize he : m.eval s q = e at h
  obtain ⟨addr, s'⟩ := e
  exact load_self h

/-- A store to an address continues from its writeback's registers. -/
theorem interpStore_eval {w : MemWidth} {m : AddrExpr} {s : MachineData} {q : Std.Rco Int64}
    {v : w.type} {ret : MachineData → Effects}
    (h : ∀ s', s'.regs = (m.eval s q).2.regs → Nexts P (ret s')) :
    Nexts P (m.interpStore s q v ret) := by
  unfold AddrExpr.interpStore
  refine checkSPAlignment ?_
  generalize he : m.eval s q = e at h
  obtain ⟨addr, s'⟩ := e
  exact store_regs h

theorem addrOrLitLoad {w : MemWidth} {m : AddrOrLit} {s : MachineData} {q : Std.Rco Int64}
    {ret : w.type → MachineData → Effects}
    (h : ∀ v s', RegsFrame (Writes.ofAddrOrLit m) s.regs s'.regs → Nexts P (ret v s')) :
    Nexts P (m.interpLoad s q ret) := by
  rcases m with m | (_ | _)
  · exact interpLoad_eval fun v => h v _ (RegsFrame.addr m s q)
  · exact load_self fun v => h v _ (RegsFrame.of_eq rfl)
  · exact h _ _ (RegsFrame.of_eq rfl)

theorem unscaledStore_regs {w : MemWidth} {m : UnscaledAddrExpr} {s : MachineData}
    {q : Std.Rco Int64} {v : w.type} {ret : MachineData → Effects}
    (h : ∀ s', s'.regs = s.regs → Nexts P (ret s')) : Nexts P (m.interpStore s q v ret) :=
  unscaledCheckSPAlignment (store_regs h)

end Nexts

/-! ## Every operation -/

/-- **Where an operation may jump**: a `b`, `b.cond`, `bl`, `cbz`, `cbnz`, `tbz` or `tbnz` to its
target; a register branch or return (`br`, `blr`, `ret`, `retaa`) anywhere; any other
operation nowhere. -/
def JmpOk [Kraken.Labels] [SymbolResolver] {w : RegWidth} (op : Operation w)
    (p : Std.Rco Int64) (a : Int64) : Prop :=
  match op with
  | .B t | .B_cond _ t | .BL t | .CBZ _ t | .CBNZ _ t | .TBZ _ _ t | .TBNZ _ _ t =>
    a = t.evalBranchTarget p
  | .BLR _ | .BLR_tlsdesc _ _ | .BR _ | .RET _ | .RETA _ => True
  | _ => False

/-- **Every operation keeps what it does not write** (`Writes.ofOp`): each of its continuations,
the fall-through `next` and a branch `jmp`, is reached only from registers that are a
`RegsFrame` of the start's, and a direct branch only at its target (`JmpOk`). -/
theorem Nexts.op_frame [Kraken.Labels] [SymbolResolver] {P : MachineState → Prop}
    {w : RegWidth} (op : Operation w) (p : Std.Rco Int64) (s : MachineData)
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (hn : ∀ s', RegsFrame (Writes.ofOp op) s.regs s'.regs → Nexts P (next s'))
    (hj : ∀ a s', RegsFrame (Writes.ofOp op) s.regs s'.regs → JmpOk op p a →
      Nexts P (jmp a s')) :
    Nexts P (op.interp p s next jmp) := by
  have e0 : ∀ {w : Writes}, RegsFrame w s.regs s.regs := RegsFrame.of_eq rfl
  cases op
  case LDP src d₁ d₂ | LDPSW d₁ d₂ src =>
    simp only [Operation.interp, MachineData.setRegOrZr]
    simp only [Writes.ofOp] at hn
    refine Nexts.checkSPAlignment ?_
    have hA := RegsFrame.addr src s p
    generalize src.eval s p = e at hA ⊢
    obtain ⟨addr, s'⟩ := e
    exact Nexts.load_self fun _ => Nexts.load_self fun _ =>
      hn _ (RegsFrame.seq' hA (RegsFrame.seq (RegsFrame.zr d₁ _ _) (RegsFrame.zr d₂ _ _)))
  case STP dst _ _ =>
    simp only [Operation.interp]
    simp only [Writes.ofOp] at hn
    refine Nexts.checkSPAlignment ?_
    have hA := RegsFrame.addr dst s p
    generalize dst.eval s p = e at hA ⊢
    obtain ⟨addr, s'⟩ := e
    exact Nexts.store_regs fun _ h₁ => Nexts.store_regs fun _ h₂ =>
      hn _ (hA.trans (RegsFrame.of_eq (h₂.trans h₁)))
  case CASP _ _ c₁ c₂ _ _ =>
    simp only [Operation.interp, MachineData.setRegOrZr]
    simp only [Writes.ofOp] at hn
    exact Nexts.casp fun _ _ _ h =>
      hn _ (RegsFrame.seq ((RegsFrame.of_eq h).trans (RegsFrame.zr c₁ _ _)) (RegsFrame.zr c₂ _ _))
  case LDXP src d₁ d₂ | LDAXP src d₁ d₂ =>
    simp only [Operation.interp, MachineData.setRegOrZr]
    simp only [Writes.ofOp] at hn
    have hl : ∀ {k : w.type → w.type → MachineData → Effects},
        (∀ x y t, t.regs = s.regs → Nexts P (k x y t)) →
        Nexts P (src.interpLoadExclusive s w.pair.bytes true fun addr s' =>
          if w = .W64 then
            s'.load addr w fun v1 s'' => s''.load (addr + w.bytesv) w fun v2 => k v1 v2
          else
            s'.load addr w.pair fun x =>
              k (x.extractLsb' 0 w.bits) (x.extractLsb' w.bits w.bits)) :=
      fun hk => Nexts.loadExclusive fun _ _ h₁ => by
        split
        · exact Nexts.load_self fun _ => Nexts.load_self fun _ => hk _ _ _ h₁
        · exact Nexts.load_self fun _ => hk _ _ _ h₁
    split
    · refine Nexts.overlap (hn _ e0) (hl fun _ _ t ht => ?_)
      rcases d₁ with ⟨r, _⟩
      refine Nexts.undefined fun _ => hn _ (((RegsFrame.of_eq ht).trans
        (RegsFrame.zr (.low r .W64) _ _)).mono ?_ (by simp [RegsFrame.ofZr_sp]))
      rcases r with _ | r <;> simp [Writes.ofZr] <;> exact fun h => .inl h
    · exact hl fun _ _ t ht =>
        hn _ (RegsFrame.seq ((RegsFrame.of_eq ht).trans (RegsFrame.zr d₁ _ _))
          (RegsFrame.zr d₂ _ _))
  case STXR st _ _ | STLXR st _ _ | STXRB st _ _ | STLXRB st _ _ | STXRH st _ _
    | STLXRH st _ _ | STXP st _ _ _ | STLXP st _ _ _ =>
    simp only [Operation.interp]
    simp only [Writes.ofOp] at hn
    exact Nexts.storeExclusiveOverlaps (hn _ e0) fun _ _ h => by
      simp only [MachineData.setRegOrZr]
      exact hn _ ((RegsFrame.of_eq h).trans (RegsFrame.zr st _ _))
  case BLR_tlsdesc =>
    simp only [Operation.interp, MachineData.setRegOrZr]
    simp only [Writes.ofOp] at hn
    simp only [JmpOk] at hj
    exact hj _ _ ((RegsFrame.zr _ _ _).mono (by simp [Writes.ofZr]) (by simp [Writes.ofZr]))
      trivial
  all_goals simp only [Operation.interp, MachineData.setRegOrZr, MachineData.setRegOrSp]
  all_goals try simp only [Writes.ofOp] at hn
  all_goals try simp only [JmpOk] at hj
  all_goals try (exact hn _ e0)
  all_goals try (exact hn _ (RegsFrame.zr _ _ _))
  all_goals try (exact hn _ (RegsFrame.sp _ _ _))
  all_goals try (exact hj _ _ e0 rfl)
  all_goals try (exact hj _ _ e0 trivial)
  all_goals try (exact hj _ _ (RegsFrame.zr _ _ _) rfl)
  all_goals try
    exact Nexts.addrOrLitLoad fun _ _ hs => hn _ (RegsFrame.seq' hs (RegsFrame.zr _ _ _))
  all_goals try
    exact Nexts.interpLoad_eval fun _ =>
      hn _ (RegsFrame.seq' (RegsFrame.addr _ s p) (RegsFrame.zr _ _ _))
  all_goals try (exact Nexts.unscaledLoad_mem fun _ => hn _ (RegsFrame.zr _ _ _))
  all_goals try
    exact Nexts.interpStore_eval fun _ hs =>
      hn _ ((RegsFrame.addr _ s p).trans (RegsFrame.of_eq hs))
  all_goals try (exact Nexts.unscaledStore_regs fun _ hs => hn _ (RegsFrame.of_eq hs))
  case ATOMIC | ATOMICB | ATOMICH =>
    exact Nexts.atomicOp fun _ _ h => hn _ ((RegsFrame.of_eq h).trans (RegsFrame.zr _ _ _))
  case CAS | CASB | CASH =>
    exact Nexts.cas fun _ _ h => hn _ ((RegsFrame.of_eq h).trans (RegsFrame.zr _ _ _))
  case LDAR | LDARB | LDARH | LDAPR | LDAPRB | LDAPRH =>
    exact Nexts.baseLoad fun _ => hn _ (RegsFrame.zr _ _ _)
  case STLR | STLRB | STLRH => exact Nexts.baseStore fun _ hs => hn _ (RegsFrame.of_eq hs)
  case LDXR | LDXRB | LDXRH | LDAXR | LDAXRB | LDAXRH =>
    exact Nexts.loadExclusive fun _ _ h₁ => Nexts.load_self fun _ =>
      hn _ ((RegsFrame.of_eq h₁).trans (RegsFrame.zr _ _ _))
  case B_cond | CBZ | CBNZ | TBZ | TBNZ =>
    split
    · exact hj _ _ e0 rfl
    · exact hn _ e0
  case BRK | UDF => exact Nexts.reject trivial
  case PACISP | AUTISP =>
    repeat' split
    all_goals first
      | exact hn _ e0
      | exact hn _ (RegsFrame.zr _ _ _)
      | exact hn _ (RegsFrame.zr RegOrZr.X30 _ _)
      | exact Nexts.undefined fun _ => hn _ (RegsFrame.zr RegOrZr.X30 _ _)
      | exact Nexts.reject trivial
  case RETA =>
    repeat' split
    all_goals first
      | exact hj _ _ e0 trivial
      | exact Nexts.reject trivial

/-! ## At an instruction of a unit -/

section At

variable {W : Code} [l : WellFormedLayout W] {R : SymbolResolver} {k : Nat}

/-- **A step at an instruction keeps what it does not write**: every raw path to a next state
ends with registers that are a `RegsFrame` of the start's, at the next address or where the
operation may jump (`JmpOk`). -/
theorem path_frame {i : Instr} (hk : W[k]? = some (.instr i)) {s : MachineData}
    {ns : List Node} {st' : MachineState}
    (hp : Path (effA (Executable.withResolver W.toExecutable R) ⟨s, W.toExecutable.addrOf k⟩) ns
      (.next st')) :
    RegsFrame (Writes.ofInstr i) s.regs st'.data.regs ∧
      (st'.pc = W.toExecutable.addrOf (k + 1) ∨
        @JmpOk W.toExecutable.labels R _ i.operation
          ⟨W.toExecutable.addrOf k, W.toExecutable.addrOf (k + 1)⟩ st'.pc) := by
  have h := path_at hk (size_pos_of_instr hk) hp
  obtain ⟨w, op⟩ := i
  have hn : Nexts (fun st' => RegsFrame (Writes.ofOp op) s.regs st'.data.regs ∧
      (st'.pc = W.toExecutable.addrOf (k + 1) ∨
        @JmpOk W.toExecutable.labels R _ op
          ⟨W.toExecutable.addrOf k, W.toExecutable.addrOf (k + 1)⟩ st'.pc))
      (AArch64Asm.Atomic.RawStep.T W.toExecutable.labels R (.instr ⟨w, op⟩) s
        ⟨W.toExecutable.addrOf k, W.toExecutable.addrOf (k + 1)⟩
        (W.toExecutable.addrOf (k + 1))) := by
    simp only [AArch64Asm.Atomic.RawStep.T, Directive.interp, Instr.interp]
    exact Nexts.exec (@Nexts.op_frame W.toExecutable.labels R _ _ op _ s _ _
      (fun _ h => Nexts.done ⟨h, .inl rfl⟩) fun _ _ h hj => Nexts.done ⟨h, .inr hj⟩)
  exact hn _ _ h.resolvesTo

/-- **A call sets `x30` to its next address**, and keeps `x29`. -/
theorem path_call {i : Instr} (hk : W[k]? = some (.instr i)) (hc : isCall (.instr i) = true)
    {s : MachineData} {ns : List Node} {st' : MachineState}
    (hp : Path (effA (Executable.withResolver W.toExecutable R) ⟨s, W.toExecutable.addrOf k⟩) ns
      (.next st')) :
    st'.data.regs.X30.toInt64 = W.toExecutable.addrOf (k + 1) ∧
      st'.data.regs.X29 = s.regs.X29 := by
  have h := path_at hk (size_pos_of_instr hk) hp
  obtain ⟨w, op⟩ := i
  have h30 : ∀ v : Int64, ((s.regs.setRegOrZr RegOrZr.X30
      (BitVec.ofInt 64 (Int64.toInt v))).X30).toInt64 = v ∧
      (s.regs.setRegOrZr RegOrZr.X30 (BitVec.ofInt 64 (Int64.toInt v))).X29 = s.regs.X29 := by
    intro v
    refine ⟨?_, X29_setRegOrZr _ _ rfl _⟩
    show ((s.regs.setRegOrZr (.low (.reg .X30) .W64) _).getXReg .X30).toInt64 = v
    rw [setRegOrZr_low_reg, getXReg_setXReg_self]
    exact Int64.toBitVec_inj.mp (by simp)
  cases op <;> simp [isCall] at hc <;>
    simp only [AArch64Asm.Atomic.RawStep.T, Directive.interp, Instr.interp, Operation.interp,
      MachineData.setRegOrZr] at h <;>
    exact (Nexts.exec (P := fun st' : MachineState =>
      st'.data.regs.X30.toInt64 = W.toExecutable.addrOf (k + 1) ∧
        st'.data.regs.X29 = s.regs.X29) (Nexts.done (h30 _))) _ _ h.resolvesTo

/-- **A call is a call state** (`CallAt`). -/
theorem callAt_of_instr {i : Instr} (hk : W[k]? = some (.instr i))
    (h : isCall (.instr i) = true) (u : MachineData) :
    CallAt (Executable.withResolver W.toExecutable R) ⟨u, W.toExecutable.addrOf k⟩ := by
  obtain ⟨pre, he, -⟩ := Kraken.Program.directivesAtAddress_addrOf W hk (size_pos_of_instr hk)
  refine ⟨{ directive := .instr i, size := l.size k }, ?_, h⟩
  rw [Executable.directivesAtAddress_withResolver, he]
  simp

/-- **A register branch is a `br` state** (`BrAt`). -/
theorem brAt_of_instr {i : Instr} (hk : W[k]? = some (.instr i))
    (h : isBrDir (.instr i) = true) (u : MachineData) :
    BrAt (Executable.withResolver W.toExecutable R) ⟨u, W.toExecutable.addrOf k⟩ := by
  obtain ⟨pre, he, -⟩ := Kraken.Program.directivesAtAddress_addrOf W hk (size_pos_of_instr hk)
  refine ⟨{ directive := .instr i, size := l.size k }, ?_, h⟩
  rw [Executable.directivesAtAddress_withResolver, he]
  simp

end At

/-! ## Probes -/

/-- **A probe's state**: not a call, and every step from it to a next state touches exactly
`sp`. -/
def ProbeAt (X : Executable) (st : MachineState) : Prop :=
  ¬CallAt X st ∧ ∀ ns st', Path (effA X st) ns (.next st') → touched ns = [spN st.data]

/-- **The probe's state is a probe's** (`ProbeAt`). -/
theorem probeAt_of {W : Code} [WellFormedLayout W] {R : SymbolResolver} {k : Nat}
    (hk : W[k]? = some probeInstr) (u : MachineData) :
    ProbeAt (Executable.withResolver W.toExecutable R) ⟨u, W.toExecutable.addrOf k⟩ :=
  ⟨not_callAt_of_instr hk rfl u, fun _ _ hp => (touched_probe hk hp).1⟩

end AArch64Asm.Frame
