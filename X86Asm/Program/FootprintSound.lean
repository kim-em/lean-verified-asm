/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Program.Footprint

/-!
# The general-purpose registers of the footprint, against Kraken's semantics

`effects_gprs`: for every instruction `i` (every `Operation` and `AvxOperation` constructor),
every state `Instr.interp` passes to its continuations, the next instruction's (`next`) and a
jump target's (`jmp`), agrees with the state before it on every general-purpose register
outside `(effects i).gprs` (`Agree`). The statement is in continuation-passing form, as Kraken's
semantics is: whatever `post` the continuations meet on every agreeing state (`Every`, partial
correctness: a fault or an unimplemented form passes nothing on), the instruction meets.
`effects_gprs_done` is the instance whose continuations stop: every outcome agrees.

The proof follows each case's loads, stores, choices, operands and destinations into their
continuations (`every_load`, `every_set`, ...), a `rep` loop by induction on its count
(`every_repString`), and closes each agreement with `Reg64s.get64_set`: writing a register
operand changes only its 64-bit register, Kraken's `Reg.base` (`%ah`–`%dh` are in
`%rax`–`%rdx`).
-/

@[expose] public section

namespace X86Asm.Footprint

open Kraken.X64

/-- Every outcome of `e` that completes satisfies `post` (partial correctness): a fault, an
unimplemented form and a halt satisfy it vacuously, and every resolution of a choice, every
value of a load from outside memory and every memory after a store outside it is followed. -/
def Every (post : _root_.MachineState → Prop) : _root_.Effects → Prop
  | .done a => post a
  | .nonmem_load _ _ _ ret => ∀ v dm, Every post (ret v dm)
  | .nonmem_store _ _ _ ret => ∀ dm, Every post (ret dm)
  | @Kraken.Effects.undefined _ α _ ret => ∀ v : α, Every post (ret v)
  | .exclusive_pass ret => ∀ b, Every post (ret b)
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    Every post (ok ())
  | .unimplemented _ | .gp_unaligned .. | .divide_error | .invalid_opcode | .halt
  | .unaligned_sp _ | .alignment_fault .. | .data_abort .. | .breakpoint _ | .pac_fail => True

/-- `r` agrees with `r₀` on every general-purpose register outside `W`. -/
def Agree (W : List Reg64) (r₀ r : Reg64s) : Prop := ∀ x, x ∉ W → r.get64 x = r₀.get64 x

theorem Reg64s.get64_set64_of_ne (r : Reg64s) {x y : Reg64} (v : BitVec 64) (h : x ≠ y) :
    (r.set64 y v).get64 x = r.get64 x := by
  cases x <;> cases y <;> first | exact absurd rfl h | rfl

@[simp] theorem Reg.base_low (r : Reg64) (w : Width) : (Reg.low r w).base = r := rfl

/-- Writing a register operand changes only the 64-bit register it belongs to, Kraken's
`Reg.base` (for `%ah`–`%dh`, `%rax`–`%rdx`). -/
theorem Reg64s.get64_set_of_ne (r : Reg64s) {w : Width} (q : Reg w) (v : w.type) {x : Reg64}
    (h : x ≠ q.base) : (r.set q v).get64 x = r.get64 x := by
  cases q with
  | low q w => cases w <;> exact Reg64s.get64_set64_of_ne r _ h
  | ah | bh | ch | dh => exact Reg64s.get64_set64_of_ne r _ h

section
variable {post : _root_.MachineState → Prop}

theorem every_require_access {access} (a : BitVec 64) (n : UInt64) (ok : Unit → _root_.Effects)
    (hacc : ∀ sp (k : Unit → _root_.Effects), Every post (k ()) → Every post (access sp k))
    (h : Every post (ok ())) : Every post (Kraken.require_access access a n ok) := by
  dsimp only [Kraken.require_access]
  split
  · exact hacc _ _ h
  · exact hacc _ _ (hacc _ _ h)

theorem every_load (s : MachineData) (a : BitVec 64) (w : Width)
    (ret : w.type → MachineData → _root_.Effects)
    (h : ∀ v dm, Every post (ret v { s with dmem := dm })) : Every post (s.load a w ret) := by
  unfold MachineData.load
  refine every_require_access _ _ _ (fun _ _ h => h) ?_
  split
  · exact h _ s.dmem
  · simp only [Every]; exact fun v dm => h v dm

theorem every_store (s : MachineData) (a : BitVec 64) {w : Width} (v : w.type)
    (ret : MachineData → _root_.Effects) (h : ∀ dm, Every post (ret { s with dmem := dm })) :
    Every post (s.store a v ret) := by
  unfold MachineData.store
  refine every_require_access _ _ _ (fun _ _ h => h) ?_
  split
  · exact h _
  · simp only [Every]; exact fun dm => h dm

theorem every_loadAvx (s : MachineData) (a : BitVec 64) (w : AvxWidth)
    (ret : w.type → MachineData → _root_.Effects) (c : Bool) (h : ∀ v, Every post (ret v s)) :
    Every post (s.loadAvx a w ret c) := by
  unfold MachineData.loadAvx
  split
  · simp only [Every]
  · refine every_require_access _ _ _ (fun _ _ h => h) ?_
    split
    · exact h _
    · simp only [Every]

theorem every_storeAvx (s : MachineData) (a : BitVec 64) {w : AvxWidth} (v : w.type)
    (ret : MachineData → _root_.Effects) (c : Bool)
    (h : ∀ dm, Every post (ret { s with dmem := dm })) :
    Every post (s.storeAvx a v ret c) := by
  unfold MachineData.storeAvx
  split
  · simp only [Every]
  · refine every_require_access _ _ _ (fun _ _ h => h) ?_
    split
    · exact h _
    · simp only [Every]

theorem every_undefined {α : Type} {_ : Kraken.NondetSupportingType α} (ret : α → _root_.Effects)
    (h : ∀ v, Every post (ret v)) : Every post (Kraken.Effects.undefined ret) := h

theorem every_exec (p : Std.Rco Int64) (ok : Unit → _root_.Effects) (h : Every post (ok ())) :
    Every post (Kraken.Effects.require_exec_access p ok) := h

end

/-- The value a register write leaves in its 64-bit register. -/
def newVal (r : Reg64s) {w : Width} (q : Reg w) (v : w.type) : BitVec 64 :=
  (r.set q v).get64 q.base

theorem Reg64s.get64_set (r : Reg64s) {w : Width} (q : Reg w) (v : w.type) (x : Reg64) :
    (r.set q v).get64 x = if x = q.base then newVal r q v else r.get64 x := by
  split
  · subst_vars; rfl
  · exact Reg64s.get64_set_of_ne r q v ‹_›

theorem Reg64s.get64_set64 (r : Reg64s) (y : Reg64) (v : BitVec 64) (x : Reg64) :
    (r.set64 y v).get64 x = if x = y then v else r.get64 x := by
  split
  · subst_vars; cases x <;> simp [Reg64s.set64, Reg64s.get64]
  · exact Reg64s.get64_set64_of_ne r v ‹_›

/-- The registers after writing `v` to the destination `d`. -/
def dstRegs {w : Width} : RegOrMem w → Reg64s → w.type → Reg64s
  | .reg q, r, v => r.set q v
  | .mem _, r, _ => r

/-- The general-purpose register a destination names, if any. -/
def dstGprs {w : Width} : RegOrMem w → List Reg64
  | .reg q => [q.base]
  | .mem _ => []

theorem dstGprs_reg {w : Width} (q : Reg w) : dstGprs (.reg q) = [q.base] := rfl
theorem dstGprs_mem {w : Width} (a : AddrExpr) : dstGprs (.mem a : RegOrMem w) = [] := rfl

theorem gprs_dst {w : Width} (aw : Width) (d : RegOrMem w) :
    (Effects.dst aw d).gprs = dstGprs d := by
  cases d <;> rfl

theorem gprs_popDst {w : Width} (aw : Width) (d : RegOrMem w) :
    (Effects.popDst aw d).gprs = dstGprs d := by
  cases d
  · rfl
  · simp only [Effects.popDst]; split <;> rfl

theorem gprs_bitDst {w : Width} (aw : Width) (d : RegOrMem w) (x : Operand w) :
    (Effects.bitDst aw d x).gprs = dstGprs d := by
  unfold Effects.bitDst; split
  · rfl
  · exact gprs_dst aw _

theorem gprs_append (a b : Effects) : (a ++ b).gprs = a.gprs ++ b.gprs := rfl

theorem gprs_ite (c : Prop) [Decidable c] (a b : Effects) :
    (if c then a else b).gprs = if c then a.gprs else b.gprs := by
  split <;> rfl

theorem dstRegs_reg {w : Width} (q : Reg w) (r : Reg64s) (v : w.type) :
    dstRegs (.reg q) r v = r.set q v := rfl
theorem dstRegs_mem {w : Width} (a : AddrExpr) (r : Reg64s) (v : w.type) :
    dstRegs (.mem a : RegOrMem w) r v = r := rfl

theorem get64_dstRegs {w : Width} (d : RegOrMem w) (r : Reg64s) (v : w.type)
    {x : Reg64} (h : x ∉ dstGprs d) : (dstRegs d r v).get64 x = r.get64 x := by
  cases d with
  | reg q => exact Reg64s.get64_set_of_ne r q v (by simpa [dstGprs] using h)
  | mem _ => rfl

section
variable {_ : Kraken.Labels} {_ : SymbolResolver} {_ : AddressSize}
  {post : _root_.MachineState → Prop}

theorem every_regOrMem {w : Width} (o : RegOrMem w) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → _root_.Effects)
    (h : ∀ v dm, Every post (ret v { s with dmem := dm })) : Every post (o.interp s p ret) := by
  cases o with
  | reg _ => exact h _ s.dmem
  | mem _ => exact every_load _ _ _ _ h

theorem every_operand {w : Width} (o : Operand w) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → _root_.Effects)
    (h : ∀ v dm, Every post (ret v { s with dmem := dm })) : Every post (o.interp s p ret) := by
  cases o with
  | regOrMem o => exact every_regOrMem o s p ret h
  | imm _ => exact h _ s.dmem

theorem every_relRegOrMem (o : RelRegOrMem) (s : MachineData) (p : Std.Rco Int64)
    (ret : BitVec 64 → MachineData → _root_.Effects)
    (h : ∀ v dm, Every post (ret v { s with dmem := dm })) : Every post (o.interp s p ret) := by
  cases o with
  | rel _ | reg _ => exact h _ s.dmem
  | mem _ => exact every_load _ _ _ _ h

theorem every_set {w : Width} (s : MachineData) (d : RegOrMem w) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → _root_.Effects)
    (h : ∀ dm, Every post (ret { s with regs := dstRegs d s.regs v, dmem := dm })) :
    Every post (s.set d v p ret) := by
  cases d with
  | reg _ => exact h s.dmem
  | mem _ => exact every_store _ _ _ _ h

theorem every_avxRegOrMem {w : AvxWidth} (o : AvxRegOrMem w) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → _root_.Effects) (c : Bool)
    (h : ∀ v, Every post (ret v s)) : Every post (o.interp s p ret c) := by
  cases o with
  | avx _ => exact h _
  | mem _ => exact every_loadAvx _ _ _ _ _ h

theorem every_setAvx {w : AvxWidth} (s : MachineData) (d : AvxRegOrMem w) (v : w.type)
    (p : Std.Rco Int64) (ret : MachineData → _root_.Effects) (c : Bool)
    (h : ∀ z dm, Every post (ret { s with zmms := z, dmem := dm })) :
    Every post (s.setAvx d v p ret c) := by
  cases d with
  | avx _ => exact h _ s.dmem
  | mem _ => exact every_storeAvx _ _ _ _ _ (fun dm => h s.zmms dm)

theorem every_setAvxLegacy {w : AvxWidth} (s : MachineData) (d : AvxRegOrMem w) (v : w.type)
    (p : Std.Rco Int64) (ret : MachineData → _root_.Effects) (c : Bool)
    (h : ∀ z dm, Every post (ret { s with zmms := z, dmem := dm })) :
    Every post (s.setAvxLegacy d v p ret c) := by
  cases d with
  | avx _ => exact h _ s.dmem
  | mem _ => exact every_storeAvx _ _ _ _ _ (fun dm => h s.zmms dm)

end

section
variable {_ : AddressSize} {post : _root_.MachineState → Prop}

theorem agree_stepString {W : List Reg64} {r₀ : Reg64s} {s : MachineData} {r : Reg64} (n : Int)
    (hr : r ∈ W) (hs : Agree W r₀ s.regs) : Agree W r₀ (s.stepString r n).regs := by
  intro x hx
  have : x ≠ r := fun h => hx (h ▸ hr)
  simp only [MachineData.stepString]
  rw [Reg64s.get64_set_of_ne _ _ _ (by simpa using this)]
  exact hs x hx

theorem agree_foldl_stepString {W : List Reg64} {r₀ : Reg64s} (n : Int) :
    ∀ (rs : List Reg64) (s : MachineData), (∀ r ∈ rs, r ∈ W) → Agree W r₀ s.regs →
      Agree W r₀ (rs.foldl (fun s r => s.stepString r n) s).regs
  | [], _, _, hs => hs
  | r :: rs, _, h, hs =>
    agree_foldl_stepString n rs _ (fun q hq => h q (List.mem_cons_of_mem _ hq))
      (agree_stepString n (h r List.mem_cons_self) hs)

/-- A `rep` loop keeps the registers outside `W` when each iteration does and `W` holds the
count. -/
theorem every_repeatString {W : List Reg64} {r₀ : Reg64s}
    (step : MachineData → (MachineData → _root_.Effects) → _root_.Effects)
    (hstep : ∀ s k, Agree W r₀ s.regs → (∀ s', Agree W r₀ s'.regs → Every post (k s')) →
      Every post (step s k))
    (hrcx : Reg64.rcx ∈ W) (next : MachineData → _root_.Effects)
    (hn : ∀ s', Agree W r₀ s'.regs → Every post (next s')) :
    ∀ (n : Nat) (s : MachineData), Agree W r₀ s.regs →
      Every post (MachineData.repeatString step n s next)
  | 0, _, hs => hn _ hs
  | n + 1, s, hs =>
    hstep s _ hs fun _ hs' =>
      every_repeatString step hstep hrcx next hn n _ (agree_stepString (-1) hrcx hs')

theorem every_repString {W : List Reg64} {r₀ : Reg64s}
    (step : MachineData → (MachineData → _root_.Effects) → _root_.Effects) (rs : List Reg64)
    (hstep : ∀ s k, Agree W r₀ s.regs → (∀ s', Agree W r₀ s'.regs → Every post (k s')) →
      Every post (step s k))
    (hrcx : Reg64.rcx ∈ W) (hrs : ∀ r ∈ rs, r ∈ W) (s : MachineData) (hs : Agree W r₀ s.regs)
    (next : MachineData → _root_.Effects)
    (hn : ∀ s', Agree W r₀ s'.regs → Every post (next s')) :
    Every post (MachineData.repString step rs s next) := by
  simp only [MachineData.repString]
  split
  · intro clear
    dsimp only
    split
    · exact hn _ (agree_foldl_stepString 0 _ _
        (fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hr
          · exact hrcx
          · exact hrs r hr) hs)
    · exact hn _ hs
  · exact every_repeatString step hstep hrcx next hn _ _ hs

end

/-! ## The theorem -/

set_option hygiene false in
/-- One step of the proof search: follow a load, a store, a choice, an operand or a destination
into its continuation, pass a state on to the instruction's continuation (`next` or `jmp`, whose
hypotheses the theorems below name `hn` and `hj`), or split a case. -/
local macro "footprint_step" : tactic => `(tactic| first
  | (intro _; try dsimp only)
  | with_reducible apply every_exec
  | with_reducible apply every_regOrMem
  | with_reducible apply every_operand
  | with_reducible apply every_relRegOrMem
  | with_reducible apply every_set
  | with_reducible apply every_load
  | refine every_loadAvx _ _ _ _ _ ?_
  | refine every_storeAvx _ _ _ _ _ ?_
  | with_reducible apply every_store
  | with_reducible apply every_undefined
  | with_reducible apply every_avxRegOrMem
  | with_reducible apply every_setAvx
  | with_reducible apply every_setAvxLegacy
  | (apply (‹∀ s' : MachineData, Agree _ _ s'.regs → Every _ (next s')›))
  | (apply (‹∀ (a : Int64) (s' : MachineData), Agree _ _ s'.regs → Every _ (jmp a s')›))
  | split
  | (simp only [Every]; done))

set_option hygiene false in
/-- Close the agreement goals the search leaves: the registers written are those of the
footprint. -/
local macro "footprint_close" : tactic => `(tactic| (
  all_goals (try clear hn)
  all_goals (try clear hj)
  all_goals (try simp only [Agree, opEffects, avxEffects, gprs_append, gprs_ite, dstGprs_reg,
    dstGprs_mem, gprs_dst, gprs_popDst, gprs_bitDst, Effects.gpr, Effects.fl, Effects.br,
    Effects.stack, Effects.reg, Effects.mem, Effects.vec, Effects.avxDst, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, not_or] at *)
  all_goals (try simp_all (config := {decide := true}) [dstRegs_reg, dstRegs_mem,
    MachineData.setReg, Reg64s.get64_set, Reg64s.get64_set64, get64_dstRegs,
    MachineData.stepString, MachineData.setAvxReg, MachineData.setAvxLegacyReg])))

set_option hygiene false in
local macro "footprint_op" : tactic => `(tactic| (
  simp only [Operation.interp, Reg.interp, MachineData.bitTest]
  all_goals repeat' footprint_step
  footprint_close))

set_option maxHeartbeats 40000000 in
/-- The general-purpose registers of `opEffects` are sound: every state Kraken's semantics of
`op` passes on, to the next instruction (`next`) or to a jump target (`jmp`), agrees with the
state before it on every general-purpose register outside `(opEffects aw op).gprs`, on every
path (each resolution of a choice, each value an MMIO load returns; a fault passes nothing on). -/
theorem opEffects_gprs [Kraken.Labels] [SymbolResolver] (aw : Width) {w : Width} (op : Operation w)
    (p : Std.Rco Int64) (s : MachineData) (next : MachineData → _root_.Effects)
    (jmp : Int64 → MachineData → _root_.Effects) (post : _root_.MachineState → Prop)
    (hn : ∀ s', Agree (opEffects aw op).gprs s.regs s'.regs → Every post (next s'))
    (hj : ∀ a s', Agree (opEffects aw op).gprs s.regs s'.regs → Every post (jmp a s')) :
    Every post (Operation.interp (address_size := .mk aw) op p s next jmp) := by
  cases op
  case movs rep | stos rep =>
    cases rep
    · footprint_op
    · simp only [Operation.interp]
      refine every_repString (W := (opEffects aw (w := w) _).gprs) (r₀ := s.regs) _ _ ?_
        (by simp [opEffects]) (by simp [opEffects]) s (fun _ _ => rfl) next hn
      intro s next hs hn
      all_goals repeat' footprint_step
      footprint_close
  case imul d _ _ => cases d <;> footprint_op
  case mul | imul1 | div | idiv => cases w <;> footprint_op
  case xchg d _ | xadd d _ | cmpxchg d _ => cases d <;> footprint_op
  all_goals footprint_op

set_option maxHeartbeats 40000000 in
/-- The general-purpose registers of `avxEffects` are sound, as `opEffects_gprs`. -/
theorem avxEffects_gprs [Kraken.Labels] [SymbolResolver] (aw : Width) {w : AvxWidth}
    (op : AvxOperation w) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → _root_.Effects) (post : _root_.MachineState → Prop)
    (hn : ∀ s', Agree (avxEffects aw op).gprs s.regs s'.regs → Every post (next s')) :
    Every post (AvxOperation.interp (address_size := .mk aw) op p s next) := by
  cases op
  all_goals (
    unfold AvxOperation.interp
    dsimp only [MachineData.movScalar, AvxRegOrMem.interpScalar, MachineData.sseScalar,
      MachineData.vexFmaScalar]
    all_goals repeat' footprint_step
    footprint_close)

/-- **The general-purpose registers of the footprint are sound.** Every state Kraken's semantics
of `i` passes on, to the next instruction or to a jump target, agrees with the state before it
on every general-purpose register outside `(effects i).gprs`, on every path. -/
theorem effects_gprs [Kraken.Labels] [SymbolResolver] (i : Instr) (s : MachineData)
    (p : Std.Rco Int64) (next : MachineData → _root_.Effects)
    (jmp : Int64 → MachineData → _root_.Effects) (post : _root_.MachineState → Prop)
    (hn : ∀ s', Agree (effects i).gprs s.regs s'.regs → Every post (next s'))
    (hj : ∀ a s', Agree (effects i).gprs s.regs s'.regs → Every post (jmp a s')) :
    Every post (i.interp s p next jmp) := by
  cases i with
  | regular aw _ op _ => exact opEffects_gprs aw op p s next jmp post hn hj
  | avx aw _ op => exact avxEffects_gprs aw op p s next post hn

/-- The instance at a resolved program: every outcome of `i` run to completion
(`next` and `jmp` stop with the state they get) agrees with the state before it outside
`(effects i).gprs`. -/
theorem effects_gprs_done [Kraken.Labels] [SymbolResolver] (i : Instr) (s : MachineData)
    (p : Std.Rco Int64) (pc : Int64) :
    Every (fun st => Agree (effects i).gprs s.regs st.data.regs)
      (i.interp s p (fun s' => .done ⟨s', pc⟩) (fun a s' => .done ⟨s', a⟩)) :=
  effects_gprs i s p _ _ _ (fun _ h => h) (fun _ _ h => h)

end X86Asm.Footprint
