/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.RawStep
public import AArch64Asm.Atomic.Analysis
public import AArch64Asm.Atomic.Wide
import all Kraken.Mem

/-!
# The atomic blocks' lines, over raw effects (milestone 20, step 20.22)

The context of a block's run (`Ctx`), the line-by-line invariant `γ` (`Ctx.Gamma`) that relates
a concrete state to an abstract one of `Analysis.lean`'s analyzer, and its soundness for every
line the analyzer supports (`ok_line`): every write a raw path of the line's step requires is in
the object or the slot (`Allowed`), and the next state is abstracted by one of `lineStep`'s
successors, with the path's performed writes logged.
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Writes
open Std.ExtHashMap

@[expose] public section

namespace AArch64Asm.Atomic.Effects

open Mapping RawStep AArch64Asm.Interp

/-! ## Sizes and spans -/

/-- A size's bytes. -/
def _root_.AArch64Asm.Atomic.Mapping.Size.bytes : Size → Nat
  | .narrow w => w.mem.bytes
  | .wide => 16

/-- A size's memory width. -/
def _root_.AArch64Asm.Atomic.Mapping.Size.mem : Size → MemWidth
  | .narrow w => w.mem
  | .wide => .W128

theorem Size.mem_bytes (z : Size) : z.mem.bytes = z.bytes := by cases z <;> rfl

/-- The span a role write covers: the object or the slot, or a 16-byte slot's halves. -/
def _root_.AArch64Asm.Atomic.Mapping.Wr.span (z : Size) (A E : BitVec 64) : Wr → Span
  | .obj => spanOf A z.bytes
  | .slot => spanOf E z.bytes
  | .slotLo => spanOf E 8
  | .slotHi => spanOf (E + BitVec.ofNat 64 8) 8

/-- The `n` bytes from `A`. -/
def InBytes (A : BitVec 64) (n : Nat) (k : BitVec 64) : Prop := ∃ i < n, k = A + BitVec.ofNat 64 i

theorem storeInt_getElem?_of_not {m : DataMem} {A : BitVec 64} {n : Nat} {v : Int} {k : BitVec 64}
    (h : ¬ InBytes A n k) : (Mem.storeInt m A n v)[k]? = m[k]? := by
  have hk : k ∉ (Int.toBytes n v).At A := by
    rw [mem_At_iff, Int.toBytes_length]; exact h
  simp only [Mem.storeInt, Mem.storeBytes, union_eq]
  rw [getElem?_union_of_not_mem_right hk]

/-! ## The context and the invariant -/

/-- **The context of a block's run**: the role registers, the shape and its configuration, the
labels, the caller's frame `F`, the entry state and the clobbers. -/
structure Ctx where
  ρ : RoleRegs
  cfg : Cfg
  sh : Shape
  F : DataMem → Prop
  s₀ : MachineData
  c : Clobbers

namespace Ctx

variable (X : Ctx)

/-- The object's address at entry. -/
abbrev A : BitVec 64 := xval X.s₀ (X.ρ.x .A)
/-- The slot's address at entry. -/
abbrev E : BitVec 64 := xval X.s₀ (X.ρ.x .E)
/-- The object's size. -/
abbrev z : Size := X.cfg.sz

/-- A role write's span. -/
abbrev span (r : Wr) : Span := r.span X.z X.A X.E

/-- The slot cell, when there is one. -/
def Slot (u : BitVec X.z.mem.bits) : DataMem → Prop :=
  if X.cfg.slot then Cell X.z.mem X.E u else Std.ExtHashMap.emp

/-- **Memory holds the cells**: the object (and the slot), framed off from `F`. -/
def Cells (m : DataMem) : Prop :=
  X.cfg.obj = true → ∃ v u : BitVec X.z.mem.bits, m =⋆ Cell X.z.mem X.A v ⋆ (X.Slot u ⋆ X.F)

/-- A byte the block may write: the object's, or the slot's. -/
def InSpan (k : BitVec 64) : Prop :=
  (X.cfg.obj = true ∧ InBytes X.A X.z.bytes k) ∨ (X.cfg.slot = true ∧ InBytes X.E X.z.bytes k)

/-- Known bytes the block may not write are as at entry. -/
def Framed (m : DataMem) : Prop := ∀ k, ¬ X.InSpan k → m[k]? = X.s₀.dmem[k]?

/-- The monitor, as the abstract one says. -/
def MonOk : AMon → MachineData → Prop
  | .entry, d => d.excl = X.s₀.excl
  | .resv, d => d.excl = .exclusiveAccess ⟨X.A, X.z.bytes, X.z == .wide, true⟩
  | .opened, d => d.excl = .openAccess

/-- A register flag, as the abstract one says. -/
def FlagOk (r : Reg) (b : Option Bool) (d : MachineData) : Prop :=
  ∀ x, b = some x → r ∈ X.sh.roles ∧ xval d (X.ρ.get r) = if x then 1 else 0

/-- **The invariant** `γ`: the concrete state `st`, reached with performed writes `log`, is
abstracted by `a`. -/
structure Gamma (addr : Nat → Int64) (a : AState) (log : List Span) (t : MachineState) : Prop where
  pc_le : a.pc ≤ X.sh.length
  pc : t.pc = addr a.pc
  log : log = a.log.map X.span
  agree : X.c.Agree X.s₀ t.data
  cells : X.Cells t.data.dmem
  framed : X.Framed t.data.dmem
  mon : X.MonOk a.mon t.data
  st : X.FlagOk (.x .St) a.st t.data
  res : X.FlagOk (.x .Res) a.res t.data
  z : ∀ b, a.z = some b → t.data.status.z = b

/-- **The premises** of a block's run: the role registers distinct, the clobbers the shape's,
the bases kept, and the memory the configuration's. -/
structure Hyp : Prop where
  inj : ∀ r ∈ X.sh.roles, ∀ r' ∈ X.sh.roles, X.ρ.get r = X.ρ.get r' → r = r'
  writes : ∀ r ∈ X.sh.writes, X.ρ.get r ∈ X.c.xregs
  nzcv : X.sh.setsFlags = true → X.c.nzcv = true
  excl : X.sh.exclusive = true → X.c.excl = true
  sp : X.c.sp = false
  unknown : X.c.unknown = false
  baseA : X.cfg.obj = true → X.ρ.x .A ∉ X.c.xregs
  baseE : X.cfg.slot = true → X.ρ.x .E ∉ X.c.xregs
  regsOk : ∀ l ∈ X.sh, l.regsOk X.ρ
  tag : X.cfg.obj = true → tagged X.A = false
  aligned : X.cfg.obj = true → Aligned X.A X.z.bytes
  nwA : X.cfg.obj = true → X.A.toNat + X.z.bytes < 2 ^ 64
  nwE : X.cfg.slot = true → X.E.toNat + X.z.bytes < 2 ^ 64
  known : X.cfg.obj = true → X.sh.exclusive = true → Known X.s₀ X.A X.z.bytes
  slot : X.cfg.slot = true → X.cfg.obj = true

end Ctx

/-! ## Frames -/

/-- **A line's frame**: the registers it does not write, the stack pointer, the flags unless it
sets them, the monitor unless it is exclusive, and the UNKNOWN bytes, are kept. -/
structure Frame (ρ : RoleRegs) (l : Line) (d d' : MachineData) : Prop where
  regs : ∀ r, (∀ x ∈ l.writes, ρ.get x ≠ r) → d'.regs.getXReg r = d.regs.getXReg r
  sp : d'.regs.SP = d.regs.SP
  status : l.setsFlags = false → d'.status = d.status
  excl : l.exclusive = false → d'.excl = d.excl
  unknown : d'.unknownMem = d.unknownMem
  pauth : d'.pauth = d.pauth
  tpidr : d'.tpidrEL0 = d.tpidrEL0

theorem Frame.agree {ρ : RoleRegs} {l : Line} {c : Clobbers} {s₀ d d' : MachineData}
    (hf : Frame ρ l d d') (ha : c.Agree s₀ d) (hw : ∀ x ∈ l.writes, ρ.get x ∈ c.xregs)
    (hn : l.setsFlags = true → c.nzcv = true) (he : l.exclusive = true → c.excl = true) :
    c.Agree s₀ d' := by
  obtain ⟨g, p, f, e, u, a, t⟩ := ha
  refine ⟨fun r hr => ?_, fun h => hf.sp.trans (p h), fun h => ?_, fun h => ?_,
    fun h => hf.unknown.trans (u h), hf.pauth.trans a, hf.tpidr.trans t⟩
  · rw [hf.regs r (fun x hx hxr => hr (hxr ▸ hw x hx))]; exact g r hr
  · cases hs : l.setsFlags
    · rw [hf.status hs]; exact f h
    · exact absurd (hn hs) (by simp [h])
  · cases hx : l.exclusive
    · rw [hf.excl hx]; exact e h
    · exact absurd (he hx) (by simp [h])

theorem get_x (ρ : RoleRegs) (v : Role) : ρ.get (.x v) = ρ.x v := rfl

theorem Line.writes_sub_regs (l : Line) : ∀ x ∈ l.writes, x ∈ l.regs := by
  cases l <;> simp [Line.writes, Line.regs] <;> grind

namespace Ctx

variable {X : Ctx}

theorem Hyp.mem_roles {l : Line} (hl : l ∈ X.sh) {x : Reg} (hx : x ∈ l.regs) : x ∈ X.sh.roles :=
  List.mem_flatMap.mpr ⟨l, hl, hx⟩

theorem Hyp.mem_writes {l : Line} (hl : l ∈ X.sh) {x : Reg} (hx : x ∈ l.writes) : x ∈ X.sh.writes :=
  List.mem_flatMap.mpr ⟨l, hl, hx⟩

theorem Hyp.lineAgree (H : X.Hyp) {l : Line} (hl : l ∈ X.sh) {d d' : MachineData}
    (hf : Frame X.ρ l d d') (ha : X.c.Agree X.s₀ d) : X.c.Agree X.s₀ d' :=
  hf.agree ha (fun _ hx => H.writes _ (Hyp.mem_writes hl hx))
    (fun h => H.nzcv (List.any_eq_true.mpr ⟨l, hl, h⟩))
    (fun h => H.excl (List.any_eq_true.mpr ⟨l, hl, h⟩))

/-- A flag a line does not overwrite is kept. -/
theorem Hyp.flagOk (H : X.Hyp) {l : Line} (hl : l ∈ X.sh) {d d' : MachineData}
    (hf : Frame X.ρ l d d') {r : Reg} {b : Option Bool} (h : X.FlagOk r b d) :
    X.FlagOk r (if l.writes.contains r then none else b) d' := by
  intro x hx
  split at hx
  · cases hx
  · rename_i hc
    obtain ⟨hr, hv⟩ := h x hx
    refine ⟨hr, ?_⟩
    rw [← hv]
    show (d'.regs.getXReg _).toBitVec = (d.regs.getXReg _).toBitVec
    rw [hf.regs]
    intro y hy hyr
    have := H.inj y (Hyp.mem_roles hl (Line.writes_sub_regs l y hy)) r hr hyr
    subst this
    simp [hy] at hc

/-- Z is kept by a line that does not set the flags. -/
theorem zOk_clob {l : Line} {d d' : MachineData} (hf : Frame X.ρ l d d') {b : Option Bool}
    (h : ∀ x, b = some x → d.status.z = x) :
    ∀ x, (if l.setsFlags then none else b) = some x → d'.status.z = x := by
  intro x hx
  split at hx
  · cases hx
  · rename_i hs
    rw [hf.status (by simpa using hs)]; exact h x hx

theorem monOk_of_excl {m : AMon} {d d' : MachineData} (he : d'.excl = d.excl) (h : X.MonOk m d) :
    X.MonOk m d' := by
  cases m <;> simp only [MonOk] at h ⊢ <;> rw [he] <;> exact h

/-- **The plain step**: a line that keeps memory and the monitor, in its frame, moves the
abstract state to the next line, forgetting what it overwrites. -/
theorem Gamma.nx (H : X.Hyp) {addr : Nat → Int64} {a : AState} {log : List Span}
    {d d' : MachineData} {l : Line} (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some l) (hf : Frame X.ρ l d d') (hm : d'.dmem = d.dmem)
    (he : d'.excl = d.excl) :
    X.Gamma addr { a.clob l with pc := a.pc + 1 } log ⟨d', addr (a.pc + 1)⟩ := by
  have hlt := (List.getElem?_eq_some_iff.mp hl).1
  have hmem : l ∈ X.sh := List.mem_of_getElem? hl
  exact ⟨by simp; omega, rfl, hγ.log, H.lineAgree hmem hf hγ.agree, hm ▸ hγ.cells,
    hm ▸ hγ.framed, monOk_of_excl he hγ.mon, H.flagOk hmem hf hγ.st, H.flagOk hmem hf hγ.res,
    zOk_clob hf hγ.z⟩

/-- A spanned byte the block may write. -/
theorem inSpan_of {B : BitVec 64} {r : Wr}
    (hr : (r = .obj ∧ X.cfg.obj = true ∧ B = X.A) ∨ (r = .slot ∧ X.cfg.slot = true ∧ B = X.E))
    {k : BitVec 64} (hk : InBytes B X.z.bytes k) : X.InSpan k := by
  rcases hr with ⟨-, h, rfl⟩ | ⟨-, h, rfl⟩
  · exact .inl ⟨h, hk⟩
  · exact .inr ⟨h, hk⟩

/-- The object's or the slot's cell, at a base the block may write. -/
theorem Gamma.cellAt {addr : Nat → Int64} {a : AState} {log : List Span} {t : MachineState}
    (hγ : X.Gamma addr a log t) {B : BitVec 64} {r : Wr}
    (hr : (r = .obj ∧ X.cfg.obj = true ∧ B = X.A) ∨ (r = .slot ∧ X.cfg.slot = true ∧ B = X.E))
    (H : X.Hyp) {mw : MemWidth} (hz : X.z.mem = mw) :
    ∃ v : BitVec mw.bits, ∃ Rest : DataMem → Prop, t.data.dmem =⋆ Cell mw B v ⋆ Rest := by
  subst hz
  have hobj : X.cfg.obj = true := by rcases hr with ⟨-, h, -⟩ | ⟨-, h, -⟩; exact h; exact H.slot h
  obtain ⟨v, u, hc⟩ := hγ.cells hobj
  rcases hr with ⟨-, -, rfl⟩ | ⟨-, hs, rfl⟩
  · exact ⟨v, _, hc⟩
  · simp only [Slot, hs, ite_true] at hc
    rw [sep_comm_l] at hc
    exact ⟨u, _, hc⟩

/-- **A step's invariant**, field by field. -/
theorem Gamma.make (H : X.Hyp) {addr : Nat → Int64} {a a' : AState} {log log' : List Span}
    {d d' : MachineData} {l : Line} (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some l) (hf : Frame X.ρ l d d') {pc' : Nat} (hpc : a'.pc = pc')
    (hle : pc' ≤ X.sh.length) (hlog : log' = a'.log.map X.span) (hc : X.Cells d'.dmem)
    (hfr : X.Framed d'.dmem) (hmon : X.MonOk a'.mon d') (hst : X.FlagOk (.x .St) a'.st d')
    (hres : X.FlagOk (.x .Res) a'.res d') (hz : ∀ b, a'.z = some b → d'.status.z = b) :
    X.Gamma addr a' log' ⟨d', addr pc'⟩ :=
  ⟨hpc ▸ hle, hpc ▸ rfl, hlog, H.lineAgree (List.mem_of_getElem? hl) hf hγ.agree, hc, hfr, hmon,
    hst, hres, hz⟩

theorem Gamma.succ_le {a : AState} {l : Line} (hl : X.sh[a.pc]? = some l) :
    a.pc + 1 ≤ X.sh.length :=
  (List.getElem?_eq_some_iff.mp hl).1

/-- A store to the object or the slot keeps the cells. -/
theorem cells_store (H : X.Hyp) {m : DataMem} (hc : X.Cells m) {B : BitVec 64} {r : Wr}
    (hr : (r = .obj ∧ X.cfg.obj = true ∧ B = X.A) ∨ (r = .slot ∧ X.cfg.slot = true ∧ B = X.E))
    {mw : MemWidth} (hz : X.z.mem = mw) (x : BitVec mw.bits) :
    X.Cells (Mem.storeInt m B mw.bytes x.toInt) := by
  subst hz
  have hobj : X.cfg.obj = true := by rcases hr with ⟨-, h, -⟩ | ⟨-, h, -⟩; exact h; exact H.slot h
  intro _
  obtain ⟨v, u, hc⟩ := hc hobj
  rcases hr with ⟨-, -, rfl⟩ | ⟨-, hs, rfl⟩
  · exact ⟨x, u, cell_store hc x⟩
  · simp only [Slot, hs, ite_true] at hc ⊢
    rw [sep_comm_l] at hc
    have := cell_store hc x
    rw [sep_comm_l] at this
    exact ⟨v, x, this⟩

/-- A store to the object or the slot keeps the other bytes. -/
theorem framed_store {m : DataMem} (hf : X.Framed m) {B : BitVec 64} {r : Wr}
    (hr : (r = .obj ∧ X.cfg.obj = true ∧ B = X.A) ∨ (r = .slot ∧ X.cfg.slot = true ∧ B = X.E))
    (v : Int) : X.Framed (Mem.storeInt m B X.z.bytes v) := by
  intro k hk
  rw [storeInt_getElem?_of_not, hf k hk]
  exact fun hb => hk (inSpan_of hr hb)

/-- **The store step**: a line that stores to the object or the slot, keeping the monitor, in
its frame, logs the write and moves to the next line. -/
theorem Gamma.store (H : X.Hyp) {addr : Nat → Int64} {a : AState} {log : List Span}
    {d d' : MachineData} {l : Line} (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some l) (hf : Frame X.ρ l d d') (he : d'.excl = d.excl) {B : BitVec 64}
    {r : Wr}
    (hr : (r = .obj ∧ X.cfg.obj = true ∧ B = X.A) ∨ (r = .slot ∧ X.cfg.slot = true ∧ B = X.E))
    {mw : MemWidth} (hz : X.z.mem = mw) (x : BitVec mw.bits)
    (hm : d'.dmem = Mem.storeInt d.dmem B mw.bytes x.toInt) {a' : AState}
    (ha : a' = { { a.clob l with pc := a.pc + 1 } with log := a.log ++ [r] }) :
    X.Gamma addr a' (log ++ [X.span r]) ⟨d', addr (a.pc + 1)⟩ := by
  subst ha
  have hmem : l ∈ X.sh := List.mem_of_getElem? hl
  refine hγ.make H hl hf rfl (Gamma.succ_le hl) (by simp [hγ.log])
    (hm ▸ cells_store H hγ.cells hr hz x) ?_ (monOk_of_excl he hγ.mon) (H.flagOk hmem hf hγ.st)
    (H.flagOk hmem hf hγ.res) (zOk_clob hf hγ.z)
  rw [hm]
  have := framed_store hγ.framed hr x.toInt
  subst hz
  rwa [Size.mem_bytes]

/-- A span the block may write: inside the object or the slot. -/
def Allowed (X : Ctx) (sp : Span) : Prop :=
  (X.cfg.obj = true ∧ X.A.toNat ≤ sp.lower.val ∧ sp.upper.val ≤ X.A.toNat + X.z.bytes) ∨
    (X.cfg.slot = true ∧ X.E.toNat ≤ sp.lower.val ∧ sp.upper.val ≤ X.E.toNat + X.z.bytes)

theorem allowed_of {B : BitVec 64} {r : Wr}
    (hr : (r = .obj ∧ X.cfg.obj = true ∧ B = X.A) ∨ (r = .slot ∧ X.cfg.slot = true ∧ B = X.E))
    (hnw : B.toNat + X.z.bytes < 2 ^ 64) : X.Allowed (spanOf B X.z.bytes) := by
  rcases hr with ⟨-, h, rfl⟩ | ⟨-, h, rfl⟩
  · exact .inl ⟨h, Nat.le_of_eq (spanOf_lower _ _).symm, Nat.le_of_eq (spanOf_upper hnw)⟩
  · exact .inr ⟨h, Nat.le_of_eq (spanOf_lower _ _).symm, Nat.le_of_eq (spanOf_upper hnw)⟩

/-- **One abstract step is sound** for one concrete step's path `ns` to `o`: every write it
requires is allowed, and its next state is abstracted by one of the successors `succs`, with the
writes it performs logged. -/
def StepOk (X : Ctx) (addr : Nat → Int64) (succs : List AState) (log : List Span)
    (ns : List Node) (o : Outcome MachineData) : Prop :=
  (∀ sp ∈ required ns, X.Allowed sp) ∧
    ∀ t', o = .next t' → ∃ a' ∈ succs, X.Gamma addr a' (log ++ performed ns) t'

/-- The base register of an access, from `baseOk`. -/
theorem baseOk_some {cfg : Cfg} {b : Reg} {r : Wr} (h : baseOk cfg b = some r) :
    (r = .obj ∧ cfg.obj = true ∧ b = .x .A) ∨ (r = .slot ∧ cfg.slot = true ∧ b = .x .E) := by
  unfold baseOk at h
  split at h <;> (try split at h) <;> simp_all

/-- An access's base register holds its entry address. -/
theorem Gamma.base (H : X.Hyp) {addr : Nat → Int64} {a : AState} {log : List Span}
    {t : MachineState} (hγ : X.Gamma addr a log t) {b : Reg} {r : Wr}
    (h : (r = .obj ∧ X.cfg.obj = true ∧ b = .x .A) ∨ (r = .slot ∧ X.cfg.slot = true ∧ b = .x .E)) :
    ∃ B, xval t.data (X.ρ.get b) = B ∧
      ((r = .obj ∧ X.cfg.obj = true ∧ B = X.A) ∨ (r = .slot ∧ X.cfg.slot = true ∧ B = X.E)) := by
  rcases h with ⟨hr, ho, rfl⟩ | ⟨hr, hs, rfl⟩
  · exact ⟨X.A, by simp only [RoleRegs.get, xval, hγ.agree.1 _ (H.baseA ho)], .inl ⟨hr, ho, rfl⟩⟩
  · exact ⟨X.E, by simp only [RoleRegs.get, xval, hγ.agree.1 _ (H.baseE hs)], .inr ⟨hr, hs, rfl⟩⟩

theorem span_of {B : BitVec 64} {r : Wr}
    (hr : (r = .obj ∧ X.cfg.obj = true ∧ B = X.A) ∨ (r = .slot ∧ X.cfg.slot = true ∧ B = X.E)) :
    X.span r = spanOf B X.z.bytes := by
  rcases hr with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> rfl

/-- **A narrow object access**: the base register holds the object's address, which is aligned,
untagged and does not wrap, and memory has its cell. -/
theorem Gamma.objN (H : X.Hyp) {addr : Nat → Int64} {a : AState} {log : List Span}
    {t : MachineState} (hγ : X.Gamma addr a log t) {w : Width} (hz : X.cfg.sz = .narrow w)
    (hobj : X.cfg.obj = true) :
    xval t.data (X.ρ.x .A) = X.A ∧
      (∃ v : BitVec w.mem.bits, ∃ Rest,
        t.data.dmem =⋆ Cell w.mem (xval t.data (X.ρ.x .A)) v ⋆ Rest) ∧
      (xval t.data (X.ρ.x .A)).toNat + w.mem.bytes < 2 ^ 64 ∧
      Aligned (xval t.data (X.ρ.x .A)) w.mem.bytes ∧ tagged (xval t.data (X.ρ.x .A)) = false := by
  have hA : xval t.data (X.ρ.x .A) = X.A := by
    simp only [xval, hγ.agree.1 _ (H.baseA hobj)]
  have hz' : X.z.bytes = w.mem.bytes := by simp only [Ctx.z, hz]; rfl
  obtain ⟨v, Rest, hm⟩ := hγ.cellAt (.inl ⟨rfl, hobj, rfl⟩) H (mw := w.mem)
    (by simp only [Ctx.z, hz]; rfl)
  refine ⟨hA, ⟨v, Rest, hA ▸ hm⟩, ?_, ?_, ?_⟩ <;> rw [hA]
  · rw [← hz']; exact H.nwA hobj
  · rw [← hz']; exact H.aligned hobj
  · exact H.tag hobj

/-- **A wide object access**: as `Gamma.objN`, with the object's 16-byte cell. -/
theorem Gamma.objW (H : X.Hyp) {addr : Nat → Int64} {a : AState} {log : List Span}
    {t : MachineState} (hγ : X.Gamma addr a log t) (hz : X.cfg.sz = .wide)
    (hobj : X.cfg.obj = true) :
    xval t.data (X.ρ.x .A) = X.A ∧
      (∃ v : BitVec 128, ∃ Rest, t.data.dmem =⋆ Cell .W128 (xval t.data (X.ρ.x .A)) v ⋆ Rest) ∧
      (xval t.data (X.ρ.x .A)).toNat + 16 < 2 ^ 64 ∧
      Aligned (xval t.data (X.ρ.x .A)) 16 ∧ tagged (xval t.data (X.ρ.x .A)) = false := by
  have hA : xval t.data (X.ρ.x .A) = X.A := by
    simp only [xval, hγ.agree.1 _ (H.baseA hobj)]
  have hz' : X.z.bytes = 16 := by simp only [Ctx.z, hz]; rfl
  obtain ⟨v, Rest, hm⟩ := hγ.cellAt (.inl ⟨rfl, hobj, rfl⟩) H (mw := .W128)
    (by simp only [Ctx.z, hz]; rfl)
  refine ⟨hA, ⟨v, Rest, hA ▸ hm⟩, ?_, ?_, ?_⟩ <;> rw [hA]
  · rw [← hz']; exact H.nwA hobj
  · rw [← hz']; exact H.aligned hobj
  · exact H.tag hobj

theorem Hyp.nw (H : X.Hyp) {B : BitVec 64} {r : Wr}
    (hr : (r = .obj ∧ X.cfg.obj = true ∧ B = X.A) ∨ (r = .slot ∧ X.cfg.slot = true ∧ B = X.E)) :
    B.toNat + X.z.bytes < 2 ^ 64 := by
  rcases hr with ⟨-, h, rfl⟩ | ⟨-, h, rfl⟩
  · exact H.nwA h
  · exact H.nwE h

end Ctx

/-! ## Register-only lines -/

section RegOnly

variable [PACFunction] {L : Kraken.Labels} {R : SymbolResolver} {q : Std.Rco Int64}
  {d : MachineData} {pc' : Int64} {ns : List Node} {o : Outcome MachineData} {ρ : RoleRegs}
  {L' : Mapping.Labels}

/-- **A register-only line's step**: the execute check, then one next state, in the line's
frame, with memory and the monitor kept. -/
theorem regOnly_step {l : Line} (hl : regOnly l = true)
    (h : Writes.Path (T L R (renderLine ρ L' l) d q pc') ns o) :
    ns = [.exec] ∧ ∃ d' pc'', o = .next ⟨d', pc''⟩ ∧ Frame ρ l d d' ∧ d'.dmem = d.dmem ∧
      d'.excl = d.excl ∧ (l.target? = none → pc'' = pc') := by
  refine ⟨nodes_regOnly hl h, ?_⟩
  cases l <;> simp only [regOnly, Bool.false_eq_true] at hl
  case' alu op _ _ _ _ => cases op
  case' cmp w _ _ => cases w
  all_goals
    simp only [Mapping.renderLine, Emit.ins, T, Directive.interp, Instr.interp,
      Operation.interp, MachineData.setRegOrZr, path_exec_iff] at h
    obtain ⟨_, rfl, h⟩ := h
    (try split at h) <;> simp only [path_done_iff] at h <;> obtain ⟨-, rfl⟩ := h <;>
      refine ⟨_, _, rfl, ⟨fun r hr => ?_, ?_, fun _ => ?_, fun _ => rfl, rfl, rfl, rfl⟩, rfl, rfl,
        fun _ => ?_⟩ <;>
      simp_all [Line.writes, Line.setsFlags, getXReg_setXReg_ne, SP_setXReg, setRegOrZr_low_reg,
        zr, reg, setRegOrZr_low_xzr, eq_comm (a := ρ.get _), Line.target?]

end RegOnly

/-! ## The printed lines as the builders -/

section Bridge

variable {ρ : RoleRegs} {L' : Mapping.Labels} {w : Width}

theorem render_ldr {t b : Reg} : renderLine ρ L' (.ldr w t b) = ldrW w (ρ.get t) (ρ.get b) := by
  cases w <;> rfl
theorem render_str {t b : Reg} : renderLine ρ L' (.str w t b) = strW w (ρ.get t) (ρ.get b) := by
  cases w <;> rfl
theorem render_ldar {t b : Reg} : renderLine ρ L' (.ldar w t b) = ldarW w (ρ.get t) (ρ.get b) := by
  cases w <;> rfl
theorem render_ldapr {t b : Reg} :
    renderLine ρ L' (.ldapr w t b) = ldaprW w (ρ.get t) (ρ.get b) := by
  cases w <;> rfl
theorem render_stlr {t b : Reg} : renderLine ρ L' (.stlr w t b) = stlrW w (ρ.get t) (ρ.get b) := by
  cases w <;> rfl
theorem render_ldx {acq : Bool} {t b : Reg} :
    renderLine ρ L' (.ldx w acq t b) = ldxW w acq (ρ.get t) (ρ.get b) := by
  cases w <;> cases acq <;> rfl
theorem render_stx {rel : Bool} {st t b : Reg} :
    renderLine ρ L' (.stx w rel st t b) = stxW w rel (ρ.get st) (ρ.get t) (ρ.get b) := by
  cases w <;> cases rel <;> rfl
theorem render_amo {op : AtomicOp} {ac rl : Bool} {x t b : Reg} :
    renderLine ρ L' (.amo w op ac rl x t b) =
      lseW w op (sfx ac rl) (ρ.get x) (ρ.get t) (ρ.get b) := by
  cases w <;> rfl
theorem render_cas {ac rl : Bool} {c n b : Reg} :
    renderLine ρ L' (.cas w ac rl c n b) = casW w (sfx ac rl) (ρ.get c) (ρ.get n) (ρ.get b) := by
  cases w <;> rfl
theorem render_ldxp {acq : Bool} {lo : Option Reg} {hi b : Reg} :
    renderLine ρ L' (.ldxp acq lo hi b) =
      ldxp acq (match lo with | some lo => reg .W64 (ρ.get lo) | none => zr .W64) (ρ.get hi)
        (ρ.get b) := by
  cases acq <;> rfl
theorem render_stxp {rel : Bool} {st : Reg} {p : Role} {b : Reg} :
    renderLine ρ L' (.stxp rel st p b) = stxp rel (ρ.get st) (ρ.pair p) (ρ.get b) := by
  cases rel <;> rfl
theorem render_casp {ac rl : Bool} {c n : Role} {b : Reg} :
    renderLine ρ L' (.casp ac rl c n b) = caspIns (sfx ac rl) (ρ.pair c) (ρ.pair n) (ρ.get b) := rfl
theorem render_ldp {p : Role} {b : Reg} : renderLine ρ L' (.ldp p b) = ldpP (ρ.pair p) (ρ.get b) :=
  rfl
theorem render_stp {p : Role} {b : Reg} : renderLine ρ L' (.stp p b) = stpP (ρ.pair p) (ρ.get b) :=
  rfl
theorem render_csel {t n m : Reg} :
    renderLine ρ L' (.csel t n m) = Atomic.Interp.cselEq (ρ.get t) (ρ.get n) (ρ.get m) := rfl
theorem render_cset {t : Reg} : renderLine ρ L' (.cset t) = csetEq (ρ.get t) := rfl
theorem render_movFlag {t : Reg} {one : Bool} :
    renderLine ρ L' (.movFlag t one) = movImm (ρ.get t) (if one then 1 else 0) := by
  cases one <;> rfl
theorem render_b {l : Lbl} : renderLine ρ L' (.b l) = bAlways (L' l) := rfl
theorem render_bcond {c : CondCode} {l : Lbl} :
    renderLine ρ L' (.bcond c l) = bcond c (L' l) := rfl
theorem render_cbnz {t : Reg} {l : Lbl} : renderLine ρ L' (.cbnz t l) = cbnzW (ρ.get t) (L' l) :=
  rfl

end Bridge

/-- The next state of a step whose tree's `All` names it. -/
theorem next_of_eq {t : Effects} {ns : List Node} {o : Outcome MachineData} {x : MachineState}
    (h : Writes.Path t ns o) (hall : ∀ P, t.All P = P x) : o = .next x := by
  obtain ⟨st, rfl, hst⟩ := h.sound (P := (· = x)) (by rw [hall])
  rw [hst]

theorem Frame.setX {ρ : RoleRegs} {l : Line} {t : Reg} (ht : t ∈ l.writes) (d : MachineData)
    (v : BitVec 64) : Frame ρ l d { d with regs := d.regs.setXReg (ρ.get t) v } :=
  ⟨fun _ hr => getXReg_setXReg_ne _ _ (fun h => hr t ht h.symm), SP_setXReg .., fun _ => rfl,
    fun _ => rfl, rfl, rfl, rfl⟩

theorem Frame.withMem {ρ : RoleRegs} {l : Line} {d d' : MachineData} (h : Frame ρ l d d')
    (m : DataMem) : Frame ρ l d { d' with dmem := m } := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩

theorem Frame.withExcl {ρ : RoleRegs} {l : Line} {d d' : MachineData} (h : Frame ρ l d d')
    (hx : l.exclusive = true) (m : Monitor) : Frame ρ l d { d' with excl := m } :=
  ⟨h.1, h.2, h.3, fun h' => by simp [hx] at h', h.5, h.6, h.7⟩

theorem Frame.mem {ρ : RoleRegs} {l : Line} (d : MachineData) (m : DataMem) :
    Frame ρ l d { d with dmem := m } :=
  ⟨fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

theorem Frame.setX2 {ρ : RoleRegs} {l : Line} {t t' : Reg} (ht : t ∈ l.writes)
    (ht' : t' ∈ l.writes) (d : MachineData) (v v' : BitVec 64) :
    Frame ρ l d { d with regs := (d.regs.setXReg (ρ.get t) v).setXReg (ρ.get t') v' } :=
  ⟨fun _ hr => by
      rw [getXReg_setXReg_ne _ _ (fun h => hr t' ht' h.symm),
        getXReg_setXReg_ne _ _ (fun h => hr t ht h.symm)],
    (SP_setXReg ..).trans (SP_setXReg ..), fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

theorem performed_exec : performed [.exec] = [] := rfl
theorem performed_read {sp : Span} : performed [.exec, .read sp] = [] := rfl
theorem performed_write {sp : Span} : performed [.exec, .write sp] = [sp] := by
  simp [performed, performedFrom, lastWrite]
theorem performed_rmw {sp : Span} (h : sp.overlaps sp = true) :
    performed [.exec, .read sp, .write sp, .read sp, .write sp] = [sp] := by
  simp [performed, performedFrom, lastWrite, Node.isBranch, h]
theorem performed_wb {sp : Span} :
    performed [.exec, .read sp, .write sp, .read sp, .choice, .write sp] = [sp] := by
  simp [performed, performedFrom, lastWrite, Node.isBranch]
theorem performed_nowb {sp : Span} :
    performed [.exec, .read sp, .write sp, .read sp, .choice] = [] := by
  simp [performed, performedFrom, lastWrite, Node.isBranch]
theorem performed_pass {sp : Span} : performed [.exec, .pass true, .write sp] = [sp] := by
  simp [performed, performedFrom, lastWrite]
theorem performed_check {sp : Span} : performed [.exec, .pass false, .choice, .write sp] = [] := by
  simp [performed, performedFrom]
theorem performed_skip : performed [.exec, .pass false, .choice] = [] := by
  simp [performed, performedFrom]

/-! ## Each line -/

section Lines

open Ctx

variable {X : Ctx} {L : Kraken.Labels} {R : SymbolResolver} {L' : Mapping.Labels}
  {addr : Nat → Int64} {q : Std.Rco Int64} {a : AState} {log : List Span} {d : MachineData}
  {ns : List Node} {o : Outcome MachineData} {succs : List AState} {w : Width}

section

variable [PACFunction]

/-- The step of line `l` at the abstract state's line. -/
abbrev Tl (X : Ctx) (L : Kraken.Labels) (R : SymbolResolver) (L' : Mapping.Labels)
    (addr : Nat → Int64) (l : Line) (d : MachineData) (q : Std.Rco Int64) (k : Nat) : Effects :=
  T L R (renderLine X.ρ L' l) d q (addr (k + 1))

theorem ok_ldr {t b : Reg} (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some (.ldr w t b)) (hs : lineStep X.cfg X.sh (.ldr w t b) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.ldr w t b) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  split at hs
  · rename_i hc
    simp only [Bool.and_eq_true, narrowOk, beq_iff_eq, Option.isSome_iff_exists] at hc
    obtain ⟨hz, r, hr⟩ := hc
    cases hs
    obtain ⟨B, hB, hr'⟩ := hγ.base H (baseOk_some hr)
    obtain ⟨v, Rest, hm⟩ := hγ.cellAt hr' H (mw := w.mem) (by simp only [Ctx.z, hz]; rfl)
    have hnw := H.nw hr'
    simp only [Ctx.z, hz] at hnw
    simp only [Tl, render_ldr] at hp
    rw [← hB] at hm hnw
    have hns := nodes_ldrW hm hnw hp
    subst hns
    refine ⟨by simp [required], fun t' ht' => ⟨_, List.mem_singleton_self _, ?_⟩⟩
    rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.ldrW_eq hm]; rfl)] at ht'
    cases ht'
    simpa [performed, performedFrom] using
      hγ.nx H hl (Frame.setX (by simp [Line.writes]) d _) rfl rfl
  · cases hs

theorem ok_ldar {t b : Reg} (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some (.ldar w t b)) (hs : lineStep X.cfg X.sh (.ldar w t b) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.ldar w t b) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  split at hs
  · rename_i hc
    simp only [Bool.and_eq_true, narrowOk, beq_iff_eq] at hc
    obtain ⟨⟨hz, rfl⟩, hobj⟩ := hc
    cases hs
    obtain ⟨-, ⟨v, Rest, hm⟩, hnw, hal, -⟩ := hγ.objN H hz hobj
    simp only [Tl, render_ldar, get_x] at hp
    have hns := nodes_ldarW hal hm hnw hp
    subst hns
    refine ⟨by simp [required], fun t' ht' => ⟨_, List.mem_singleton_self _, ?_⟩⟩
    rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.ldarW_eq hal hm]; rfl)] at ht'
    cases ht'
    simpa [performed_read] using hγ.nx H hl (Frame.setX (by simp [Line.writes]) d _) rfl rfl
  · cases hs

theorem ok_ldapr {t b : Reg} (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some (.ldapr w t b))
    (hs : lineStep X.cfg X.sh (.ldapr w t b) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.ldapr w t b) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  split at hs
  · rename_i hc
    simp only [Bool.and_eq_true, narrowOk, beq_iff_eq] at hc
    obtain ⟨⟨hz, rfl⟩, hobj⟩ := hc
    cases hs
    obtain ⟨-, ⟨v, Rest, hm⟩, hnw, hal, -⟩ := hγ.objN H hz hobj
    simp only [Tl, render_ldapr, get_x] at hp
    have hns := nodes_ldaprW hal hm hnw hp
    subst hns
    refine ⟨by simp [required], fun t' ht' => ⟨_, List.mem_singleton_self _, ?_⟩⟩
    rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.ldaprW_eq hal hm]; rfl)] at ht'
    cases ht'
    simpa [performed_read] using hγ.nx H hl (Frame.setX (by simp [Line.writes]) d _) rfl rfl
  · cases hs

theorem ok_str {t b : Reg} (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some (.str w t b)) (hs : lineStep X.cfg X.sh (.str w t b) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.str w t b) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  split at hs
  · rename_i hc
    simp only [narrowOk, beq_iff_eq] at hc
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨B, hB, hr'⟩ := hγ.base H (baseOk_some hr)
    have hz' : X.z.mem = w.mem := by simp only [Ctx.z, hc]; rfl
    have hzb : X.z.bytes = w.mem.bytes := by simp only [Ctx.z, hc]; rfl
    obtain ⟨v, Rest, hm⟩ := hγ.cellAt hr' H hz'
    have hnw := H.nw hr'
    dsimp only at hB hm
    simp only [Tl, render_str] at hp
    rw [← hB] at hm
    rw [hzb, ← hB] at hnw
    have hns := nodes_strW hm hnw hp
    subst hns
    refine ⟨?_, fun t' ht' => ⟨_, List.mem_singleton_self _, ?_⟩⟩
    · simp only [required, List.mem_singleton, forall_eq, hB, ← hzb]
      exact allowed_of hr' (hzb ▸ hB ▸ hnw)
    rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.strW_eq hm]; rfl)] at ht'
    cases ht'
    have e : log ++ performed [.exec, .write (spanOf (xval d (X.ρ.get b)) w.mem.bytes)] =
        log ++ [X.span r] := by rw [performed_write, span_of hr', hB, hzb]
    rw [e]
    exact hγ.store H hl (Frame.mem d (Mem.storeInt d.dmem (xval d (X.ρ.get b)) w.mem.bytes
      (low w (xval d (X.ρ.get t))).toInt)) rfl hr' hz' (low w (xval d (X.ρ.get t)))
      (by rw [hB]) rfl
  · cases hs

end

theorem Width.mem_bytes_pos (w : Width) : 0 < w.mem.bytes := by cases w <;> decide

/-- `Known` of the object, at every state: the UNKNOWN bytes are the entry's. -/
theorem Ctx.Gamma.known (H : X.Hyp) {addr : Nat → Int64} {log : List Span} {t : MachineState}
    (hγ : X.Gamma addr a log t) (hobj : X.cfg.obj = true) (hex : X.sh.exclusive = true) :
    Known t.data X.A X.z.bytes := by
  have hu : t.data.unknownMem = X.s₀.unknownMem := hγ.agree.2.2.2.2.1 H.unknown
  intro i hi
  rw [hu]
  exact H.known hobj hex i hi

section

variable [PACFunction]

theorem ok_stlr {t b : Reg} (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some (.stlr w t b)) (hs : lineStep X.cfg X.sh (.stlr w t b) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.stlr w t b) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  split at hs
  · rename_i hc
    simp only [Bool.and_eq_true, narrowOk, beq_iff_eq] at hc
    obtain ⟨⟨hz, rfl⟩, hobj⟩ := hc
    cases hs
    obtain ⟨hA, ⟨v, Rest, hm⟩, hnw, hal, -⟩ := hγ.objN H hz hobj
    dsimp only at hA hm hnw hal
    have hr' : (Wr.obj = .obj ∧ X.cfg.obj = true ∧ X.A = X.A) ∨
        (Wr.obj = .slot ∧ X.cfg.slot = true ∧ X.A = X.E) := .inl ⟨rfl, hobj, rfl⟩
    have hz' : X.z.mem = w.mem := by simp only [Ctx.z, hz]; rfl
    have hzb : X.z.bytes = w.mem.bytes := by simp only [Ctx.z, hz]; rfl
    simp only [Tl, render_stlr, get_x] at hp
    have hns := nodes_stlrW hal hm hnw hp
    subst hns
    refine ⟨?_, fun t' ht' => ⟨_, List.mem_singleton_self _, ?_⟩⟩
    · simp only [required, List.mem_singleton, forall_eq, hA, ← hzb]
      exact allowed_of hr' (hzb ▸ hA ▸ hnw)
    rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.stlrW_eq hal hm]; rfl)] at ht'
    cases ht'
    have e : log ++ performed [.exec, .write (spanOf (xval d (X.ρ.x .A)) w.mem.bytes)] =
        log ++ [X.span .obj] := by rw [performed_write, span_of hr', hA, hzb]
    rw [e]
    exact hγ.store H hl (Frame.mem d (Mem.storeInt d.dmem (xval d (X.ρ.x .A)) w.mem.bytes
      (low w (xval d (X.ρ.get t))).toInt)) rfl hr' hz' (low w (xval d (X.ρ.get t)))
      (by rw [hA]) rfl
  · cases hs

theorem ok_ldx {acq : Bool} {t b : Reg} (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some (.ldx w acq t b))
    (hs : lineStep X.cfg X.sh (.ldx w acq t b) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.ldx w acq t b) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  split at hs
  · rename_i hc
    simp only [Bool.and_eq_true, narrowOk, beq_iff_eq] at hc
    obtain ⟨⟨hz, rfl⟩, hobj⟩ := hc
    cases hs
    obtain ⟨hA, ⟨v, Rest, hm⟩, hnw, hal, htag⟩ := hγ.objN H hz hobj
    dsimp only at hA hm hnw hal htag
    simp only [Tl, render_ldx, get_x] at hp
    have hns := nodes_ldxW htag hal hm hnw hp
    subst hns
    refine ⟨by simp [required], fun t' ht' => ⟨_, List.mem_singleton_self _, ?_⟩⟩
    rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.ldxW_eq htag hal hm]; rfl)] at ht'
    cases ht'
    have hmem : Line.ldx w acq t (.x .A) ∈ X.sh := List.mem_of_getElem? hl
    have hf : Frame X.ρ (.ldx w acq t (.x .A)) d { d with
        excl := .exclusiveAccess ⟨xval d (X.ρ.x .A), w.mem.bytes, false, true⟩
        regs := d.regs.setXReg (X.ρ.get t) (v.setWidth 64) } :=
      (Frame.setX (by simp [Line.writes]) d _).withExcl rfl _
    refine hγ.make H hl hf rfl (Gamma.succ_le hl)
      (by simpa [performed_read, AState.clob] using hγ.log)
      hγ.cells hγ.framed ?_ (H.flagOk hmem hf hγ.st) (H.flagOk hmem hf hγ.res) (zOk_clob hf hγ.z)
    simp only [MonOk, hA, Ctx.z, hz, Size.bytes]
    rfl
  · cases hs

theorem ok_amo {op : AtomicOp} {ac rl : Bool} {x t b : Reg} (H : X.Hyp)
    (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩) (hl : X.sh[a.pc]? = some (.amo w op ac rl x t b))
    (hs : lineStep X.cfg X.sh (.amo w op ac rl x t b) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.amo w op ac rl x t b) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  split at hs
  · rename_i hc
    simp only [Bool.and_eq_true, narrowOk, beq_iff_eq] at hc
    obtain ⟨⟨hz, rfl⟩, hobj⟩ := hc
    cases hs
    obtain ⟨hA, ⟨v, Rest, hm⟩, hnw, hal, -⟩ := hγ.objN H hz hobj
    dsimp only at hA hm hnw hal
    have hr' : (Wr.obj = .obj ∧ X.cfg.obj = true ∧ X.A = X.A) ∨
        (Wr.obj = .slot ∧ X.cfg.slot = true ∧ X.A = X.E) := .inl ⟨rfl, hobj, rfl⟩
    have hz' : X.z.mem = w.mem := by simp only [Ctx.z, hz]; rfl
    have hzb : X.z.bytes = w.mem.bytes := by simp only [Ctx.z, hz]; rfl
    simp only [Tl, render_amo, get_x] at hp
    have hns := nodes_lseW hal hm hnw hp
    subst hns
    refine ⟨?_, fun t' ht' => ⟨_, List.mem_singleton_self _, ?_⟩⟩
    · simp only [required, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, hA, ← hzb, and_self]
      exact allowed_of hr' (hzb ▸ hA ▸ hnw)
    rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.lseW_eq hal hm]; rfl)] at ht'
    cases ht'
    have e : log ++ performed (let sp := spanOf (xval d (X.ρ.x .A)) w.mem.bytes;
        [.exec, .read sp, .write sp, .read sp, .write sp]) = log ++ [X.span .obj] := by
      rw [performed_rmw (spanOf_overlaps_self hnw (Width.mem_bytes_pos w)), span_of hr', hA,
        hzb]
    rw [e]
    exact hγ.store H hl ((Frame.setX (t := t) (by simp [Line.writes]) d (v.setWidth 64)).withMem
      (Mem.storeInt d.dmem (xval d (X.ρ.x .A)) w.mem.bytes
        (op.apply v (low w (xval d (X.ρ.get x)))).toInt))
      rfl hr' hz' _ (by rw [hA]) rfl
  · cases hs

theorem ok_cas {ac rl : Bool} {c n b : Reg} (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some (.cas w ac rl c n b))
    (hs : lineStep X.cfg X.sh (.cas w ac rl c n b) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.cas w ac rl c n b) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  split at hs
  · rename_i hc
    simp only [Bool.and_eq_true, narrowOk, beq_iff_eq] at hc
    obtain ⟨⟨hz, rfl⟩, hobj⟩ := hc
    cases hs
    obtain ⟨hA, ⟨v, Rest, hm⟩, hnw, hal, -⟩ := hγ.objN H hz hobj
    dsimp only at hA hm hnw hal
    have hr' : (Wr.obj = .obj ∧ X.cfg.obj = true ∧ X.A = X.A) ∨
        (Wr.obj = .slot ∧ X.cfg.slot = true ∧ X.A = X.E) := .inl ⟨rfl, hobj, rfl⟩
    have hz' : X.z.mem = w.mem := by simp only [Ctx.z, hz]; rfl
    have hzb : X.z.bytes = w.mem.bytes := by simp only [Ctx.z, hz]; rfl
    have hmem : Line.cas w ac rl c n (.x .A) ∈ X.sh := List.mem_of_getElem? hl
    simp only [Tl, render_cas, get_x] at hp
    have hsp : X.Allowed (spanOf (xval d (X.ρ.x .A)) w.mem.bytes) := by
      rw [hA, ← hzb]; exact allowed_of hr' (hzb ▸ hA ▸ hnw)
    -- the next state: memory as a store to the object would leave it, or as it was
    have hnext : ∀ t', o = .next t' → ∃ d', t' = ⟨d', addr (a.pc + 1)⟩ ∧
        Frame X.ρ (.cas w ac rl c n (.x .A)) d d' ∧ d'.excl = d.excl ∧ X.Cells d'.dmem ∧
          X.Framed d'.dmem := by
      intro t' ht'
      have hf : Frame X.ρ (.cas w ac rl c n (.x .A)) d
          { d with regs := d.regs.setXReg (X.ρ.get c) (v.setWidth 64) } :=
        Frame.setX (by simp [Line.writes]) d _
      by_cases hv : v = low w (xval d (X.ρ.get c))
      · rw [next_of_eq hp (fun P => by
          rw [T, Atomic.Interp.casW_eq hal hm, ite_eq_left hv]; rfl)] at ht'
        cases ht'
        refine ⟨_, rfl, hf.withMem _, rfl, ?_, ?_⟩
        · have := cells_store H hγ.cells hr' hz' (low w (xval d (X.ρ.get n)))
          rwa [hA]
        · have := framed_store hγ.framed hr' (low w (xval d (X.ρ.get n))).toInt
          rw [hzb] at this
          rw [hA]; exact this
      · rw [next_of_eq hp (fun P => by
          rw [T, Atomic.Interp.casW_eq hal hm, ite_eq_right hv]; rfl)] at ht'
        cases ht'
        exact ⟨_, rfl, hf, rfl, hγ.cells, hγ.framed⟩
    have hns := nodes_casW hal hm hnw hp
    refine ⟨?_, fun t' ht' => ?_⟩
    · rcases hns with rfl | rfl | rfl <;>
        simp only [required, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, and_self, hsp]
    obtain ⟨d', rfl, hf, he, hc', hfr'⟩ := hnext t' ht'
    have hobjlog : log ++ [spanOf (xval d (X.ρ.x .A)) w.mem.bytes] =
        (a.log ++ [Wr.obj]).map X.span := by
      rw [List.map_append, ← hγ.log, List.map_singleton, span_of hr', hA, hzb]
    rcases hns with rfl | rfl | rfl
    · refine ⟨_, List.mem_cons_self, hγ.make H hl hf rfl (Gamma.succ_le hl) ?_ hc' hfr'
        (monOk_of_excl he hγ.mon) (H.flagOk hmem hf hγ.st) (H.flagOk hmem hf hγ.res)
        (zOk_clob hf hγ.z)⟩
      rw [performed_rmw (spanOf_overlaps_self hnw (Width.mem_bytes_pos w)), hobjlog]
    · refine ⟨_, List.mem_cons_self, hγ.make H hl hf rfl (Gamma.succ_le hl) ?_ hc' hfr'
        (monOk_of_excl he hγ.mon) (H.flagOk hmem hf hγ.st) (H.flagOk hmem hf hγ.res)
        (zOk_clob hf hγ.z)⟩
      rw [performed_wb, hobjlog]
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hγ.make H hl hf rfl (Gamma.succ_le hl)
        ?_ hc' hfr' (monOk_of_excl he hγ.mon) (H.flagOk hmem hf hγ.st) (H.flagOk hmem hf hγ.res)
        (zOk_clob hf hγ.z)⟩
      rw [performed_nowb, List.append_nil, hγ.log]; rfl
  · cases hs

end

/-- A store-exclusive's status register after it: 0 on a pass, 1 on a failure. -/
theorem xval_setW32 (d : MachineData) (r : XReg) (v : BitVec 32) :
    xval { d with regs := d.regs.setRegOrZr (reg .W32 r) v } r = v.setWidth 64 := by
  simp [xval, reg, setRegOrZr_low_reg, getXReg_setXReg_self]

theorem Frame.setW32 {ρ : RoleRegs} {l : Line} {t : Reg} (ht : t ∈ l.writes)
    (hx : l.exclusive = true)
    (d : MachineData) (v : BitVec 32) (m : Monitor) (mem : DataMem) :
    Frame ρ l d
      { d with excl := m, dmem := mem, regs := d.regs.setRegOrZr (reg .W32 (ρ.get t)) v } :=
  (((Frame.setX ht d (v.setWidth 64)).withExcl hx m).withMem mem : _) |> fun h => by
    simpa [reg, setRegOrZr_low_reg] using h

section

variable [PACFunction]

theorem ok_stx {rel : Bool} {t b : Reg} (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some (.stx w rel (.x .St) t b))
    (hs : lineStep X.cfg X.sh (.stx w rel (.x .St) t b) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.stx w rel (.x .St) t b) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  split at hs
  · rename_i hc
    simp only [Bool.and_eq_true, narrowOk, beq_iff_eq] at hc
    obtain ⟨⟨⟨hz, rfl⟩, hobj⟩, hmon⟩ := hc
    cases hs
    obtain ⟨hA, ⟨v, Rest, hm⟩, hnw, hal, htag⟩ := hγ.objN H hz hobj
    dsimp only at hA hm hnw hal htag
    have hr' : (Wr.obj = .obj ∧ X.cfg.obj = true ∧ X.A = X.A) ∨
        (Wr.obj = .slot ∧ X.cfg.slot = true ∧ X.A = X.E) := .inl ⟨rfl, hobj, rfl⟩
    have hz' : X.z.mem = w.mem := by simp only [Ctx.z, hz]; rfl
    have hzb : X.z.bytes = w.mem.bytes := by simp only [Ctx.z, hz]; rfl
    have hmem : Line.stx w rel (.x .St) t (.x .A) ∈ X.sh := List.mem_of_getElem? hl
    have hex : X.sh.exclusive = true := List.any_eq_true.mpr ⟨_, hmem, rfl⟩
    have hkn : Known d (xval d (X.ρ.x .A)) w.mem.bytes := by
      have := hγ.known H hobj hex; rw [hzb] at this; rw [hA]; exact this
    have hres : Reserved (baseOf (X.ρ.x .A)) w.mem.bytes false d := by
      have := hγ.mon
      rw [show a.mon = .resv from by simpa using hmon] at this
      simp only [MonOk, Ctx.z, hz, Size.bytes] at this
      simp only [Reserved, eval_baseOf, tagChecked_baseOf, hA, this]
      rfl
    obtain ⟨hsx, hsa⟩ := H.regsOk _ hmem
    simp only [Tl, render_stx, get_x] at hp
    have hsp : X.Allowed (spanOf (xval d (X.ρ.x .A)) w.mem.bytes) := by
      rw [hA, ← hzb]; exact allowed_of hr' (hzb ▸ hA ▸ hnw)
    have hroles : Reg.x .St ∈ X.sh.roles := Hyp.mem_roles hmem (by simp [Line.regs])
    rcases paths_stxW htag hal hm hkn hres hsx hsa hnw hp with ⟨rfl, rfl⟩ | ⟨hns, rfl⟩
    · refine ⟨by simp [required, hsp], fun t' ht' => ⟨_, List.mem_cons_self, ?_⟩⟩
      cases ht'
      have hf := Frame.setW32 (ρ := X.ρ) (l := .stx w rel (.x .St) t (.x .A)) (t := .x .St)
        (by simp [Line.writes]) rfl d 0#32 .openAccess
        (Mem.storeInt d.dmem (xval d (X.ρ.x .A)) w.mem.bytes (low w (xval d (X.ρ.get t))).toInt)
      refine hγ.make H hl hf rfl (Gamma.succ_le hl) ?_ ?_ ?_ rfl ?_ (H.flagOk hmem hf hγ.res)
        (zOk_clob hf hγ.z)
      · rw [performed_pass, List.map_append, ← hγ.log, List.map_singleton, span_of hr', hA, hzb]
      · have := cells_store H hγ.cells hr' hz' (low w (xval d (X.ρ.get t)))
        rw [hA]; exact this
      · have := framed_store hγ.framed hr' (low w (xval d (X.ρ.get t))).toInt
        rw [hzb] at this
        rw [hA]; exact this
      · intro x hx
        cases hx
        exact ⟨hroles, by rw [get_x, xval_setW32]; rfl⟩
    · refine ⟨?_, fun t' ht' => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩⟩
      · rcases hns with rfl | rfl <;> simp [required, hsp]
      cases ht'
      have hf := Frame.setW32 (ρ := X.ρ) (l := .stx w rel (.x .St) t (.x .A)) (t := .x .St)
        (by simp [Line.writes]) rfl d 1#32 .openAccess d.dmem
      refine hγ.make H hl hf rfl (Gamma.succ_le hl) ?_ hγ.cells hγ.framed rfl ?_
        (H.flagOk hmem hf hγ.res) (zOk_clob hf hγ.z)
      · rcases hns with rfl | rfl
        · rw [performed_check, List.append_nil, hγ.log]; rfl
        · rw [performed_skip, List.append_nil, hγ.log]; rfl
      · intro x hx
        cases hx
        exact ⟨hroles, by rw [get_x, xval_setW32]; rfl⟩
  · cases hs

end

theorem mem_zs {a : AState} {z : Bool} (h : ∀ x, a.z = some x → z = x) : z ∈ zs a := by
  unfold zs
  split
  · rename_i b hb; simp [h b hb]
  · cases z <;> simp

section

variable [PACFunction]

/-- **A register-only line** that falls through: one execute check, then the next line. -/
theorem ok_plain {l : Line} (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some l) (hro : regOnly l = true) (htg : l.target? = none)
    (hs : succs = [{ a.clob l with pc := a.pc + 1 }])
    (hp : Writes.Path (Tl X L R L' addr l d q a.pc) ns o) : X.StepOk addr succs log ns o := by
  subst hs
  obtain ⟨rfl, d', pc'', rfl, hf, hm, he, hpc⟩ := regOnly_step hro hp
  refine ⟨by simp [required], fun t' ht' => ⟨_, List.mem_singleton_self _, ?_⟩⟩
  cases ht'
  rw [hpc htg, performed_exec, List.append_nil]
  exact hγ.nx H hl hf hm he

theorem ok_csel {dst n m : Reg} (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some (.csel dst n m))
    (hs : lineStep X.cfg X.sh (.csel dst n m) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.csel dst n m) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  cases hs
  obtain ⟨rfl, d', pc'', rfl, hf, hm, he, hpc⟩ := regOnly_step rfl hp
  refine ⟨by simp [required], fun t' ht' => ?_⟩
  cases ht'
  rw [hpc rfl]
  have hmem : Line.csel dst n m ∈ X.sh := List.mem_of_getElem? hl
  have hzd : d'.status.z = d.status.z := by rw [hf.status rfl]
  refine ⟨_, List.mem_map.mpr ⟨d.status.z, mem_zs fun x hx => (hγ.z x hx), rfl⟩, ?_⟩
  refine hγ.make H hl hf rfl (Gamma.succ_le hl)
    (by simpa [performed_exec, AState.clob] using hγ.log)
    (hm ▸ hγ.cells) (hm ▸ hγ.framed) (monOk_of_excl he hγ.mon) (H.flagOk hmem hf hγ.st)
    (H.flagOk hmem hf hγ.res) ?_
  intro x hx; cases hx; exact hzd

theorem ok_cset {dst : Reg} (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some (.cset dst))
    (hs : lineStep X.cfg X.sh (.cset dst) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.cset dst) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  cases hs
  have hns := (regOnly_step rfl hp).1
  subst hns
  refine ⟨by simp [required], fun t' ht' => ?_⟩
  simp only [Tl, render_cset] at hp
  rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.csetEq_eq]; rfl)] at ht'
  cases ht'
  have hmem : Line.cset dst ∈ X.sh := List.mem_of_getElem? hl
  have hf : Frame X.ρ (.cset dst) d _ := Frame.setX (t := dst) (by simp [Line.writes]) d
    (BitVec.ofNat 64 d.status.z.toNat)
  refine ⟨_, List.mem_map.mpr ⟨d.status.z, mem_zs fun x hx => (hγ.z x hx), rfl⟩, ?_⟩
  refine hγ.make H hl hf rfl (Gamma.succ_le hl)
    (by simpa [performed_exec, AState.clob] using hγ.log)
    hγ.cells hγ.framed (monOk_of_excl (d := d) rfl hγ.mon) ?_ ?_ ?_
  · exact H.flagOk hmem hf hγ.st
  · dsimp only
    split
    · rename_i hd
      simp only [beq_iff_eq] at hd
      subst hd
      intro x hx
      cases hx
      refine ⟨Hyp.mem_roles hmem (by simp [Line.regs]), ?_⟩
      simp only [xval, getXReg_setXReg_self]
      cases d.status.z <;> rfl
    · exact H.flagOk hmem hf hγ.res
  · intro x hx; cases hx; rfl

theorem ok_movFlag {dst : Reg} {one : Bool} (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some (.movFlag dst one))
    (hs : lineStep X.cfg X.sh (.movFlag dst one) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.movFlag dst one) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  cases hs
  have hns := (regOnly_step rfl hp).1
  subst hns
  refine ⟨by simp [required], fun t' ht' => ⟨_, List.mem_singleton_self _, ?_⟩⟩
  simp only [Tl, render_movFlag] at hp
  rw [next_of_eq hp (fun P => by
    rw [T, Atomic.Interp.movImm_eq_of_lt (by split <;> decide)]; rfl)] at ht'
  cases ht'
  have hmem : Line.movFlag dst one ∈ X.sh := List.mem_of_getElem? hl
  have hf : Frame X.ρ (.movFlag dst one) d _ := Frame.setX (t := dst) (by simp [Line.writes]) d
    (BitVec.ofNat 64 (if one then 1 else 0))
  refine hγ.make H hl hf rfl (Gamma.succ_le hl)
    (by simpa [performed_exec, AState.clob] using hγ.log)
    hγ.cells hγ.framed (monOk_of_excl (d := d) rfl hγ.mon) ?_ ?_ (zOk_clob hf hγ.z)
  · exact H.flagOk hmem hf hγ.st
  dsimp only
  split
  · rename_i hd
    simp only [beq_iff_eq] at hd
    subst hd
    intro x hx
    cases hx
    refine ⟨Hyp.mem_roles hmem (by simp [Line.regs]), ?_⟩
    simp only [xval, getXReg_setXReg_self]
    cases one <;> rfl
  · exact H.flagOk hmem hf hγ.res

end

theorem labelAt_lt {sh : Shape} {t : Lbl} {i : Nat} (h : labelAt sh t = some i) :
    i < sh.length := by
  unfold labelAt at h
  exact (List.findIdx?_eq_some_iff_getElem.mp h).1

/-- **A jump** keeps the machine data and moves the abstract state to `a'`, which agrees with
`a` but for the line and, if it learns it, Z. -/
theorem Ctx.Gamma.goto {a a' : AState} (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩) {i : Nat}
    (hi : i ≤ X.sh.length) (hpc : a'.pc = i) (hlog : a'.log = a.log) (hmon : a'.mon = a.mon)
    (hst : a'.st = a.st) (hres : a'.res = a.res) (hz : ∀ b, a'.z = some b → d.status.z = b) :
    X.Gamma addr a' log ⟨d, addr i⟩ :=
  ⟨hpc ▸ hi, hpc ▸ rfl, hlog ▸ hγ.log, hγ.agree, hγ.cells, hγ.framed, hmon ▸ hγ.mon,
    hst ▸ hγ.st, hres ▸ hγ.res, hz⟩

theorem lineStep_cbnz {cfg : Cfg} {sh : Shape} {r : Reg} {tg : Lbl} {a : AState}
    {succs : List AState} (h : lineStep cfg sh (.cbnz r tg) a = some succs) :
    r = .x .St ∧ ∃ i b, labelAt sh tg = some i ∧ a.st = some b ∧
      succs = [{ a with pc := if b then i else a.pc + 1 }] := by
  simp only [lineStep] at h
  split at h <;> first | (simp at h; done) | (rename_i heq; cases heq; done) | skip
  rename_i heq
  cases heq
  split at h <;> (try (simp at h; done))
  exact ⟨rfl, _, _, ‹_›, ‹_›, (Option.some.inj h).symm⟩

variable (hlab : ∀ t i, labelAt X.sh t = some i → @Kraken.Labels.label! L (L' t) = addr i)
include hlab

section

variable [PACFunction]

theorem ok_b {tg : Lbl} (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hs : lineStep X.cfg X.sh (.b tg) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.b tg) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  cases hi : labelAt X.sh tg with
  | none => simp [hi] at hs
  | some i =>
    simp only [hi, Option.map_some, Option.some.injEq] at hs
    subst hs
    have hns := (regOnly_step rfl hp).1
    subst hns
    refine ⟨by simp [required], fun t' ht' => ⟨_, List.mem_singleton_self _, ?_⟩⟩
    simp only [Tl, render_b] at hp
    rw [next_of_eq hp (x := ⟨d, addr i⟩)
      (fun P => by rw [T, Atomic.Interp.bAlways_eq, hlab _ _ hi]; rfl)] at ht'
    cases ht'
    rw [performed_exec, List.append_nil]
    exact hγ.goto (Nat.le_of_lt (labelAt_lt hi)) rfl rfl rfl rfl rfl hγ.z

theorem ok_bcond {c : CondCode} {tg : Lbl} (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some (.bcond c tg))
    (hs : lineStep X.cfg X.sh (.bcond c tg) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.bcond c tg) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  have hns := (regOnly_step rfl hp).1
  subst hns
  refine ⟨by simp [required], fun t' ht' => ?_⟩
  simp only [Tl, render_bcond] at hp
  have hz := mem_zs fun x hx => (hγ.z x hx : d.status.z = x)
  have hle := Gamma.succ_le hl
  simp only [lineStep] at hs
  cases hi : labelAt X.sh tg with
  | none => simp [hi] at hs
  | some i =>
    have hil := Nat.le_of_lt (labelAt_lt hi)
    cases c <;> simp only [hi, Option.some.injEq, reduceCtorEq] at hs <;> subst hs
    · rw [next_of_eq hp (x := if d.status.z then ⟨d, addr i⟩ else ⟨d, addr (a.pc + 1)⟩)
        (fun P => by
          rw [T, Atomic.Interp.bcond_eq, hlab _ _ hi]
          by_cases hz' : d.status.z = true <;>
            simp [hz', CondCode.interp, Kraken.Effects.All])] at ht'
      cases ht'
      refine ⟨_, List.mem_map.mpr ⟨d.status.z, hz, rfl⟩, ?_⟩
      rw [performed_exec, List.append_nil]
      cases e : d.status.z
      · exact hγ.goto hle (by simp) rfl rfl rfl rfl (by simp [e])
      · exact hγ.goto hil (by simp) rfl rfl rfl rfl (by simp [e])
    · rw [next_of_eq hp (x := if d.status.z then ⟨d, addr (a.pc + 1)⟩ else ⟨d, addr i⟩)
        (fun P => by
          rw [T, Atomic.Interp.bcond_eq, hlab _ _ hi]
          by_cases hz' : d.status.z = true <;>
            simp [hz', CondCode.interp, Kraken.Effects.All])] at ht'
      cases ht'
      refine ⟨_, List.mem_map.mpr ⟨d.status.z, hz, rfl⟩, ?_⟩
      rw [performed_exec, List.append_nil]
      cases e : d.status.z
      · exact hγ.goto hil (by simp) rfl rfl rfl rfl (by simp [e])
      · exact hγ.goto hle (by simp) rfl rfl rfl rfl (by simp [e])

theorem ok_cbnz {r : Reg} {tg : Lbl} (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some (.cbnz r tg))
    (hs : lineStep X.cfg X.sh (.cbnz r tg) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.cbnz r tg) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  have hns := (regOnly_step rfl hp).1
  subst hns
  refine ⟨by simp [required], fun t' ht' => ?_⟩
  obtain ⟨rfl, i, b, hi, hb, rfl⟩ := lineStep_cbnz hs
  obtain ⟨-, hv⟩ := hγ.st b hb
  simp only [Tl, render_cbnz] at hp
  rw [next_of_eq hp (x := if b then ⟨d, addr i⟩ else ⟨d, addr (a.pc + 1)⟩)
    (fun P => by
      rw [T, Atomic.Interp.cbnzW_eq, hlab _ _ hi, hv]
      cases b <;> rfl)] at ht'
  cases ht'
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  rw [performed_exec, List.append_nil]
  cases b
  · exact hγ.goto (Gamma.succ_le hl) (by simp) rfl rfl rfl rfl hγ.z
  · exact hγ.goto (Nat.le_of_lt (labelAt_lt hi)) (by simp) rfl rfl rfl rfl hγ.z

end

omit hlab

section

variable [PACFunction]

theorem ok_ldxp {acq : Bool} {lo : Option Reg} {hi b : Reg} (H : X.Hyp)
    (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩) (hl : X.sh[a.pc]? = some (.ldxp acq lo hi b))
    (hs : lineStep X.cfg X.sh (.ldxp acq lo hi b) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.ldxp acq lo hi b) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  split at hs
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hz, rfl⟩, hobj⟩ := hc
    cases hs
    obtain ⟨hA, ⟨v, Rest, hm⟩, hnw, hal, htag⟩ := hγ.objW H hz hobj
    dsimp only at hA hm hnw hal htag
    have hmem : Line.ldxp acq lo hi (.x .A) ∈ X.sh := List.mem_of_getElem? hl
    have hreg := H.regsOk _ hmem
    simp only [Tl, render_ldxp, get_x] at hp
    have hmon : X.MonOk .resv
        { d with excl := .exclusiveAccess ⟨xval d (X.ρ.x .A), 16, true, true⟩ } := by
      simp only [MonOk, hA, Ctx.z, hz, Size.bytes]
      rfl
    cases lo with
    | none =>
      have hne : (zr .W64).same (reg .W64 (X.ρ.get hi)) = false := rfl
      have hreq := nodes_ldxp htag hal hm hne hnw hp
      refine ⟨by simp [hreq], fun t' ht' => ⟨_, List.mem_singleton_self _, ?_⟩⟩
      rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.ldxpZ_eq htag hal hm]; rfl)] at ht'
      cases ht'
      have hf : Frame X.ρ (.ldxp acq none hi (.x .A)) d { d with
          excl := .exclusiveAccess ⟨xval d (X.ρ.x .A), 16, true, true⟩
          regs := d.regs.setXReg (X.ρ.get hi) (Atomic.hi v) } :=
        (Frame.setX (by simp [Line.writes]) d _).withExcl rfl _
      refine hγ.make H hl hf rfl (Gamma.succ_le hl)
        (by rw [performed_eq_nil_of_required hreq, List.append_nil]
            simpa [AState.clob] using hγ.log)
        hγ.cells hγ.framed hmon (H.flagOk hmem hf hγ.st) (H.flagOk hmem hf hγ.res)
        (zOk_clob hf hγ.z)
    | some lo =>
      have hne : (reg .W64 (X.ρ.get lo)).same (reg .W64 (X.ρ.get hi)) = false := same_reg hreg
      have hreq := nodes_ldxp htag hal hm hne hnw hp
      refine ⟨by simp [hreq], fun t' ht' => ⟨_, List.mem_singleton_self _, ?_⟩⟩
      rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.ldxp_eq htag hal hm hreg]; rfl)] at ht'
      cases ht'
      have hf : Frame X.ρ (.ldxp acq (some lo) hi (.x .A)) d { d with
          excl := .exclusiveAccess ⟨xval d (X.ρ.x .A), 16, true, true⟩
          regs :=
            (d.regs.setXReg (X.ρ.get lo) (Atomic.lo v)).setXReg (X.ρ.get hi) (Atomic.hi v) } :=
        (Frame.setX2 (by simp [Line.writes]) (by simp [Line.writes]) d _ _).withExcl rfl _
      refine hγ.make H hl hf rfl (Gamma.succ_le hl)
        (by rw [performed_eq_nil_of_required hreq, List.append_nil]
            simpa [AState.clob] using hγ.log)
        hγ.cells hγ.framed hmon (H.flagOk hmem hf hγ.st) (H.flagOk hmem hf hγ.res)
        (zOk_clob hf hγ.z)
  · cases hs

theorem ok_ldp {p : Role} {b : Reg} (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some (.ldp p b)) (hs : lineStep X.cfg X.sh (.ldp p b) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.ldp p b) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  split at hs
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    obtain ⟨hz, hb⟩ := hc
    cases hs
    have hzb : X.z.bytes = 16 := by simp only [Ctx.z, hz]; rfl
    obtain ⟨r, hr⟩ : ∃ r : Wr, (r = .obj ∧ X.cfg.obj = true ∧ b = .x .A) ∨
        (r = .slot ∧ X.cfg.slot = true ∧ b = .x .E) := by
      rcases hb with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact ⟨_, .inl ⟨rfl, h, rfl⟩⟩
      · exact ⟨_, .inr ⟨rfl, h, rfl⟩⟩
    obtain ⟨B, hB, hr'⟩ := hγ.base H hr
    dsimp only at hB
    obtain ⟨v, Rest, hm⟩ := hγ.cellAt hr' H (mw := .W128) (by simp only [Ctx.z, hz]; rfl)
    have hnw := H.nw hr'
    rw [hzb] at hnw
    dsimp only at hm
    rw [← hB] at hm hnw
    have hmem : Line.ldp p b ∈ X.sh := List.mem_of_getElem? hl
    simp only [Tl, render_ldp] at hp
    have hreq := nodes_ldpP hm hnw hp
    refine ⟨by simp [hreq], fun t' ht' => ⟨_, List.mem_singleton_self _, ?_⟩⟩
    rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.ldpP_eq hm]; rfl)] at ht'
    cases ht'
    have hf : Frame X.ρ (.ldp p b) d { d with
        regs := (d.regs.setXReg (X.ρ.get (.lo p)) (Atomic.lo v)).setXReg (X.ρ.get (.hi p))
          (Atomic.hi v) } :=
      Frame.setX2 (by simp [Line.writes]) (by simp [Line.writes]) d _ _
    rw [performed_eq_nil_of_required hreq, List.append_nil]
    exact hγ.nx H hl hf rfl rfl
  · cases hs

theorem ok_casp {ac rl : Bool} {c n : Role} {b : Reg} (H : X.Hyp)
    (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩) (hl : X.sh[a.pc]? = some (.casp ac rl c n b))
    (hs : lineStep X.cfg X.sh (.casp ac rl c n b) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.casp ac rl c n b) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  split at hs
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hz, rfl⟩, hobj⟩ := hc
    cases hs
    obtain ⟨hA, ⟨v, Rest, hm⟩, hnw, hal, -⟩ := hγ.objW H hz hobj
    dsimp only at hA hm hnw hal
    have hr' : (Wr.obj = .obj ∧ X.cfg.obj = true ∧ X.A = X.A) ∨
        (Wr.obj = .slot ∧ X.cfg.slot = true ∧ X.A = X.E) := .inl ⟨rfl, hobj, rfl⟩
    have hz' : X.z.mem = .W128 := by simp only [Ctx.z, hz]; rfl
    have hzb : X.z.bytes = 16 := by simp only [Ctx.z, hz]; rfl
    have hmem : Line.casp ac rl c n (.x .A) ∈ X.sh := List.mem_of_getElem? hl
    simp only [Tl, render_casp, get_x] at hp
    have hsp : X.Allowed (spanOf (xval d (X.ρ.x .A)) 16) := by
      rw [hA, ← hzb]; exact allowed_of hr' (hzb ▸ hA ▸ hnw)
    have hnext : ∀ t', o = .next t' → ∃ d', t' = ⟨d', addr (a.pc + 1)⟩ ∧
        Frame X.ρ (.casp ac rl c n (.x .A)) d d' ∧ d'.excl = d.excl ∧ X.Cells d'.dmem ∧
          X.Framed d'.dmem := by
      intro t' ht'
      have hf : Frame X.ρ (.casp ac rl c n (.x .A)) d { d with
          regs := (d.regs.setXReg (X.ρ.get (.lo c)) (Atomic.lo v)).setXReg (X.ρ.get (.hi c))
            (Atomic.hi v) } :=
        Frame.setX2 (by simp [Line.writes]) (by simp [Line.writes]) d _ _
      by_cases hv : v = pval d (X.ρ.pair c)
      · rw [next_of_eq hp (fun P => by
          rw [T, Atomic.Interp.caspIns_eq hal hm, ite_eq_left hv]; rfl)] at ht'
        cases ht'
        refine ⟨_, rfl, hf.withMem _, rfl, ?_, ?_⟩
        · have := cells_store H hγ.cells hr' hz' (pval d (X.ρ.pair n))
          rwa [hA]
        · have := framed_store hγ.framed hr' (pval d (X.ρ.pair n)).toInt
          rw [hzb] at this
          rw [hA]; exact this
      · rw [next_of_eq hp (fun P => by
          rw [T, Atomic.Interp.caspIns_eq hal hm, ite_eq_right hv]; rfl)] at ht'
        cases ht'
        exact ⟨_, rfl, hf, rfl, hγ.cells, hγ.framed⟩
    have hns := nodes_caspIns hal hm hnw hp
    refine ⟨?_, fun t' ht' => ?_⟩
    · rcases hns with rfl | rfl | rfl <;>
        simp only [required, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, and_self, hsp]
    obtain ⟨d', rfl, hf, he, hc', hfr'⟩ := hnext t' ht'
    have hobjlog : log ++ [spanOf (xval d (X.ρ.x .A)) 16] = (a.log ++ [Wr.obj]).map X.span := by
      rw [List.map_append, ← hγ.log, List.map_singleton, span_of hr', hA, hzb]
    rcases hns with rfl | rfl | rfl
    · refine ⟨_, List.mem_cons_self, hγ.make H hl hf rfl (Gamma.succ_le hl) ?_ hc' hfr'
        (monOk_of_excl he hγ.mon) (H.flagOk hmem hf hγ.st) (H.flagOk hmem hf hγ.res)
        (zOk_clob hf hγ.z)⟩
      rw [performed_rmw (spanOf_overlaps_self hnw (by decide)), hobjlog]
    · refine ⟨_, List.mem_cons_self, hγ.make H hl hf rfl (Gamma.succ_le hl) ?_ hc' hfr'
        (monOk_of_excl he hγ.mon) (H.flagOk hmem hf hγ.st) (H.flagOk hmem hf hγ.res)
        (zOk_clob hf hγ.z)⟩
      rw [performed_wb, hobjlog]
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hγ.make H hl hf rfl (Gamma.succ_le hl)
        ?_ hc' hfr' (monOk_of_excl he hγ.mon) (H.flagOk hmem hf hγ.st) (H.flagOk hmem hf hγ.res)
        (zOk_clob hf hγ.z)⟩
      rw [performed_nowb, List.append_nil, hγ.log]; rfl
  · cases hs

theorem ok_stxp {rel : Bool} {p : Role} {b : Reg} (H : X.Hyp)
    (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩) (hl : X.sh[a.pc]? = some (.stxp rel (.x .St) p b))
    (hs : lineStep X.cfg X.sh (.stxp rel (.x .St) p b) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.stxp rel (.x .St) p b) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  split at hs
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨hz, rfl⟩, hobj⟩, hmon⟩ := hc
    cases hs
    obtain ⟨hA, ⟨v, Rest, hm⟩, hnw, hal, htag⟩ := hγ.objW H hz hobj
    dsimp only at hA hm hnw hal htag
    have hr' : (Wr.obj = .obj ∧ X.cfg.obj = true ∧ X.A = X.A) ∨
        (Wr.obj = .slot ∧ X.cfg.slot = true ∧ X.A = X.E) := .inl ⟨rfl, hobj, rfl⟩
    have hz' : X.z.mem = .W128 := by simp only [Ctx.z, hz]; rfl
    have hzb : X.z.bytes = 16 := by simp only [Ctx.z, hz]; rfl
    have hmem : Line.stxp rel (.x .St) p (.x .A) ∈ X.sh := List.mem_of_getElem? hl
    have hex : X.sh.exclusive = true := List.any_eq_true.mpr ⟨_, hmem, rfl⟩
    have hkn : Known d (xval d (X.ρ.x .A)) 16 := by
      have := hγ.known H hobj hex; rw [hzb] at this; rw [hA]; exact this
    have hres : Reserved (baseOf (X.ρ.x .A)) 16 true d := by
      have := hγ.mon
      rw [show a.mon = .resv from by simpa using hmon] at this
      simp only [MonOk, Ctx.z, hz, Size.bytes] at this
      simp only [Reserved, eval_baseOf, tagChecked_baseOf, hA, this]
      rfl
    obtain ⟨hsl, hsh, hsa⟩ := H.regsOk _ hmem
    simp only [Tl, render_stxp, get_x] at hp
    have hsp : X.Allowed (spanOf (xval d (X.ρ.x .A)) 16) := by
      rw [hA, ← hzb]; exact allowed_of hr' (hzb ▸ hA ▸ hnw)
    have hroles : Reg.x .St ∈ X.sh.roles := Hyp.mem_roles hmem (by simp [Line.regs])
    rcases paths_stxp htag hal hm hkn hres hsl hsh hsa hnw hp with ⟨rfl, rfl⟩ | ⟨hns, rfl⟩
    · refine ⟨by simp [required, hsp], fun t' ht' => ⟨_, List.mem_cons_self, ?_⟩⟩
      cases ht'
      have hf := Frame.setW32 (ρ := X.ρ) (l := .stxp rel (.x .St) p (.x .A)) (t := .x .St)
        (by simp [Line.writes]) rfl d 0#32 .openAccess
        (Mem.storeInt d.dmem (xval d (X.ρ.x .A)) 16 (pval d (X.ρ.pair p)).toInt)
      refine hγ.make H hl hf rfl (Gamma.succ_le hl) ?_ ?_ ?_ rfl ?_ (H.flagOk hmem hf hγ.res)
        (zOk_clob hf hγ.z)
      · rw [performed_pass, List.map_append, ← hγ.log, List.map_singleton, span_of hr', hA, hzb]
      · have := cells_store H hγ.cells hr' hz' (pval d (X.ρ.pair p))
        rw [hA]; exact this
      · have := framed_store hγ.framed hr' (pval d (X.ρ.pair p)).toInt
        rw [hzb] at this
        rw [hA]; exact this
      · intro x hx
        cases hx
        exact ⟨hroles, by rw [get_x, xval_setW32]; rfl⟩
    · refine ⟨?_, fun t' ht' => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩⟩
      · rcases hns with rfl | rfl <;> simp [required, hsp]
      cases ht'
      have hf := Frame.setW32 (ρ := X.ρ) (l := .stxp rel (.x .St) p (.x .A)) (t := .x .St)
        (by simp [Line.writes]) rfl d 1#32 .openAccess d.dmem
      refine hγ.make H hl hf rfl (Gamma.succ_le hl) ?_ hγ.cells hγ.framed rfl ?_
        (H.flagOk hmem hf hγ.res) (zOk_clob hf hγ.z)
      · rcases hns with rfl | rfl
        · rw [performed_check, List.append_nil, hγ.log]; rfl
        · rw [performed_skip, List.append_nil, hγ.log]; rfl
      · intro x hx
        cases hx
        exact ⟨hroles, by rw [get_x, xval_setW32]; rfl⟩
  · cases hs

end

/-- Two 8-byte stores to a 16-byte cell's halves leave the cell, with the pair. -/
theorem cell_halves_store {m : DataMem} {E : BitVec 64} {u : BitVec 128} {G : DataMem → Prop}
    (hm : m =⋆ Cell .W128 E u ⋆ G) (x y : BitVec 64) :
    Mem.storeInt (Mem.storeInt m E 8 x.toInt) (E + BitVec.ofNat 64 8) 8 y.toInt =⋆
      Cell .W128 E (pair y x) ⋆ G := by
  rw [cell128_split, sep_assoc] at hm
  have h1 := cell_store hm (w := .W64) x
  rw [sep_comm_l] at h1
  have h2 := cell_store h1 (w := .W64) y
  rw [sep_comm_l] at h2
  rw [cell128_split, lo_pair, hi_pair, sep_assoc]
  exact h2

theorem inBytes_lo {E k : BitVec 64} (h : InBytes E 8 k) : InBytes E 16 k := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, by omega, rfl⟩

theorem inBytes_hi {E k : BitVec 64} (h : InBytes (E + BitVec.ofNat 64 8) 8 k) :
    InBytes E 16 k := by
  obtain ⟨i, hi, rfl⟩ := h
  refine ⟨8 + i, by omega, ?_⟩
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- **The pair store to the slot** keeps the cells. -/
theorem cells_stp {m : DataMem} (hc : X.Cells m) (hz : X.cfg.sz = .wide)
    (hsl : X.cfg.slot = true) (x y : BitVec 64) :
    X.Cells (Mem.storeInt (Mem.storeInt m X.E 8 x.toInt) (X.E + BitVec.ofNat 64 8) 8 y.toInt) := by
  intro hobj
  have hz' : X.z.mem = .W128 := by simp only [Ctx.z, hz]; rfl
  obtain ⟨v, u, hc⟩ := hc hobj
  simp only [Slot, hsl, ite_true] at hc ⊢
  revert v u hc
  generalize X.z.mem = mw at hz' ⊢
  subst hz'
  intro v u hc
  rw [sep_comm_l] at hc
  have := cell_halves_store hc x y
  rw [sep_comm_l] at this
  exact ⟨v, _, this⟩

theorem framed_stp {m : DataMem} (hf : X.Framed m) (hz : X.cfg.sz = .wide)
    (hsl : X.cfg.slot = true) (x y : Int) :
    X.Framed (Mem.storeInt (Mem.storeInt m X.E 8 x) (X.E + BitVec.ofNat 64 8) 8 y) := by
  have hzb : X.z.bytes = 16 := by simp only [Ctx.z, hz]; rfl
  intro k hk
  rw [storeInt_getElem?_of_not, storeInt_getElem?_of_not, hf k hk]
  · exact fun hb => hk (.inr ⟨hsl, hzb ▸ inBytes_lo hb⟩)
  · exact fun hb => hk (.inr ⟨hsl, hzb ▸ inBytes_hi hb⟩)

theorem performed_halves {s₁ s₂ : Span} (h : s₁.overlaps s₂ = false) :
    performed [.exec, .write s₁, .write s₂] = [s₁, s₂] := by
  simp [performed, performedFrom, lastWrite, Node.isBranch, h]

section

variable [PACFunction]

theorem ok_stp {p : Role} {b : Reg} (H : X.Hyp) (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩)
    (hl : X.sh[a.pc]? = some (.stp p b)) (hs : lineStep X.cfg X.sh (.stp p b) a = some succs)
    (hp : Writes.Path (Tl X L R L' addr (.stp p b) d q a.pc) ns o) :
    X.StepOk addr succs log ns o := by
  simp only [lineStep] at hs
  split at hs
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hz, rfl⟩, hsl⟩ := hc
    cases hs
    have hzb : X.z.bytes = 16 := by simp only [Ctx.z, hz]; rfl
    have hr' : (Wr.slot = .obj ∧ X.cfg.obj = true ∧ X.E = X.A) ∨
        (Wr.slot = .slot ∧ X.cfg.slot = true ∧ X.E = X.E) := .inr ⟨rfl, hsl, rfl⟩
    have hE : xval d (X.ρ.x .E) = X.E := by simp only [xval, hγ.agree.1 _ (H.baseE hsl)]
    obtain ⟨v, Rest, hm⟩ := hγ.cellAt hr' H (mw := .W128) (by simp only [Ctx.z, hz]; rfl)
    dsimp only at hm
    have hnw := H.nwE hsl
    rw [hzb] at hnw
    rw [← hE] at hm hnw
    have hmem : Line.stp p (.x .E) ∈ X.sh := List.mem_of_getElem? hl
    simp only [Tl, render_stp, get_x] at hp
    have hns := nodes_stpP hm hnw hp
    subst hns
    have h8 := toNat_add8 hnw
    have hs1 : X.Allowed (spanOf (xval d (X.ρ.x .E)) 8) := by
      refine .inr ⟨hsl, ?_, ?_⟩ <;> rw [← hE]
      · rw [spanOf_lower]; exact Nat.le_refl _
      · rw [hzb, spanOf_upper (by omega)]; omega
    have hs2 : X.Allowed (spanOf (xval d (X.ρ.x .E) + BitVec.ofNat 64 8) 8) := by
      refine .inr ⟨hsl, ?_, ?_⟩ <;> rw [← hE]
      · rw [spanOf_lower]; omega
      · rw [hzb, spanOf_upper (by omega)]; omega
    refine ⟨by simp [required, hs1, hs2], fun t' ht' => ⟨_, List.mem_singleton_self _, ?_⟩⟩
    rw [next_of_eq hp (fun P => by rw [T, Atomic.Interp.stpP_eq hm]; rfl)] at ht'
    cases ht'
    have hf := Frame.mem (ρ := X.ρ) (l := .stp p (.x .E)) d
      (Mem.storeInt (Mem.storeInt d.dmem (xval d (X.ρ.x .E)) 8 (xval d (X.ρ.pair p).lo).toInt)
        (xval d (X.ρ.x .E) + BitVec.ofNat 64 8) 8 (xval d (X.ρ.pair p).hi).toInt)
    refine hγ.make H hl hf rfl (Gamma.succ_le hl) ?_ ?_ ?_ (monOk_of_excl (d := d) rfl hγ.mon)
      (H.flagOk hmem hf hγ.st) (H.flagOk hmem hf hγ.res) (zOk_clob hf hγ.z)
    · rw [performed_halves (spanOf_halves hnw), List.map_append, ← hγ.log, hE]
      rfl
    · rw [hE]; exact cells_stp hγ.cells hz hsl _ _
    · rw [hE]; exact framed_stp hγ.framed hz hsl _ _
  · cases hs

end

theorem lineStep_stx {cfg : Cfg} {sh : Shape} {w : Width} {rel : Bool} {st t b : Reg}
    {a : AState} {succs : List AState} (h : lineStep cfg sh (.stx w rel st t b) a = some succs) :
    st = .x .St := by
  simp only [lineStep] at h
  split at h <;> first | (simp at h; done) | (rename_i heq; cases heq; done) | skip
  rename_i heq
  cases heq
  rfl

theorem lineStep_stxp {cfg : Cfg} {sh : Shape} {rel : Bool} {st : Reg} {p : Role} {b : Reg}
    {a : AState} {succs : List AState} (h : lineStep cfg sh (.stxp rel st p b) a = some succs) :
    st = .x .St := by
  simp only [lineStep] at h
  split at h <;> first | (simp at h; done) | (rename_i heq; cases heq; done) | skip
  rename_i heq
  cases heq
  rfl

section

variable [PACFunction]

/-- **Every supported line's step is sound** (a label is not a step: it has no bytes). -/
theorem ok_line {l : Line} (H : X.Hyp)
    (hlab : ∀ t i, labelAt X.sh t = some i → @Kraken.Labels.label! L (L' t) = addr i)
    (hγ : X.Gamma addr a log ⟨d, addr a.pc⟩) (hl : X.sh[a.pc]? = some l) (hnl : l.isLabel = false)
    (hs : lineStep X.cfg X.sh l a = some succs)
    (hp : Writes.Path (Tl X L R L' addr l d q a.pc) ns o) : X.StepOk addr succs log ns o := by
  cases l with
  | label => cases hnl
  | ldr => exact ok_ldr H hγ hl hs hp
  | str => exact ok_str H hγ hl hs hp
  | ldar => exact ok_ldar H hγ hl hs hp
  | ldapr => exact ok_ldapr H hγ hl hs hp
  | stlr => exact ok_stlr H hγ hl hs hp
  | ldx => exact ok_ldx H hγ hl hs hp
  | stx w rel st t b =>
    obtain rfl := lineStep_stx hs
    exact ok_stx H hγ hl hs hp
  | amo => exact ok_amo H hγ hl hs hp
  | cas => exact ok_cas H hγ hl hs hp
  | ldxp => exact ok_ldxp H hγ hl hs hp
  | stxp rel st p b =>
    obtain rfl := lineStep_stxp hs
    exact ok_stxp H hγ hl hs hp
  | casp => exact ok_casp H hγ hl hs hp
  | ldp => exact ok_ldp H hγ hl hs hp
  | stp => exact ok_stp H hγ hl hs hp
  | csel => exact ok_csel H hγ hl hs hp
  | cset => exact ok_cset H hγ hl hs hp
  | movFlag => exact ok_movFlag H hγ hl hs hp
  | b => exact ok_b hlab hγ hs hp
  | bcond => exact ok_bcond hlab hγ hl hs hp
  | cbnz => exact ok_cbnz hlab hγ hl hs hp
  | dmb | mov | mvn | neg | alu | cmp | ccmp =>
    simp only [lineStep, Option.some.injEq] at hs
    exact ok_plain H hγ hl rfl rfl hs.symm hp

end

end Lines


end AArch64Asm.Atomic.Effects
