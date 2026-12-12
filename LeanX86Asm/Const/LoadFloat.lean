/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Const.Pool
public import LeanX86Asm.Linked
public import LeanX86Asm.Feasibility.ConstPool
public import LeanX86Asm.Const.Zero
import LeanX86Asm.Jump.Table

/-!
# `Const.loadFloat`

`Const.loadFloat pool c dst` loads the `float` or `double` bit pattern `c` into `%xmm{dst}`
(`%xmm0`–`%xmm15`). For +0.0 (`isPosZero c`) it emits `xorps %xmm{dst}, %xmm{dst}`
(`Const.zero`; `zeroAt`) and leaves the pool alone. Otherwise it interns `c` (`Pool.intern`)
and emits `movss .LCPn(%rip), %xmm{dst}` (a `float`) or `movsd .LCPn(%rip), %xmm{dst}` (a
`double`) (`loadFloatAt`). The load is PC-relative, so it is the same in every code model; the
label is local, so no relocation modifier is needed. The pool's bytes being at the label is an
explicit memory-image condition (`DataImage A [c.dir] (A l)`). -0.0 is loaded from the pool.

**Contract** (`loadFloatAt_loads`, `loadFloat_post`, `loadFloat_pre`), linked against every
resolver: for every legacy `%xmm` register and every constant, bits 31:0 (`float`) or 63:0
(`double`) of `%xmm{dst}` hold the pattern and the rest of bits 127:0 are cleared; bits 511:128
of `%zmm{dst}` are unchanged (legacy SSE encoding); every other vector register, every
general-purpose register, the flags, DF, the segment bases and memory are unchanged. The pool
load needs the entry's bytes at its label, within `± 2 GiB` of the end of the load (`RipFits`);
the `xorps` form needs nothing (its precondition is `True`).
-/

open Kraken (Layout WellFormedLayout Labels label! label?)
open Kraken.X64
open Std.ExtHashMap
open LeanX86Asm.Feasibility.ConstPool (LegacyXmm get512_set512_ne get512_set512_self
  replaceLow_512)

@[expose] public section

namespace LeanX86Asm.Const

/-- `movss l(%rip), %xmm{r}` for a `float`, `movsd l(%rip), %xmm{r}` for a `double`. -/
def loadDir (c : FloatConst) (l : Kraken.Label) (r : RegMm) : _root_.Directive :=
  let a : AddrExpr := ⟨some .rip, none, .sub (.label l) .after_current_instruction, none⟩
  match c with
  | .f32 _ => .instr (.avx .W64 .W128 (.movss (.avx (.xmm r)) (.mem a)))
  | .f64 _ => .instr (.avx .W64 .W128 (.movsd (.avx (.xmm r)) (.mem a)))

/-- The pattern's bits as a 128-bit value (zero-extended). -/
def FloatConst.bits128 : FloatConst → BitVec 128
  | .f32 b => b.toBitVec.zeroExtend 128
  | .f64 b => b.toBitVec.zeroExtend 128

/-- `new` is `old` after loading `c` (as `movss`/`movsd` from memory do): the low 32 or 64 bits
hold the pattern, the rest of bits 127:0 are zero, and bits 511:128 are `old`'s. -/
def FloatConst.Loaded (c : FloatConst) (old new : BitVec 512) : Prop :=
  match c with
  | .f32 b => new.extractLsb' 0 32 = b.toBitVec ∧ new.extractLsb' 32 96 = 0 ∧
      new.extractLsb' 128 384 = old.extractLsb' 128 384
  | .f64 b => new.extractLsb' 0 64 = b.toBitVec ∧ new.extractLsb' 64 64 = 0 ∧
      new.extractLsb' 128 384 = old.extractLsb' 128 384

theorem rl_lo {n} (o : BitVec 512) (v : BitVec n) (hn : n ≤ 128) :
    (o.replaceLow (v.zeroExtend 128)).extractLsb' 0 n = v := by
  rw [replaceLow_512 _ _ rfl]
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth, Nat.zero_add]
  rw [BitVec.getLsbD_append]
  simp [hi, show i < 128 by omega, show i < 512 by omega]

theorem rl_mid {n} (o : BitVec 512) (v : BitVec n) :
    (o.replaceLow (v.zeroExtend 128)).extractLsb' n (128 - n) = 0 := by
  rw [replaceLow_512 _ _ rfl]
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth]
  rw [BitVec.getLsbD_append]
  simp [show n + i < 128 by omega]

theorem loaded_replaceLow (c : FloatConst) (o : BitVec 512) :
    c.Loaded o (o.replaceLow c.bits128) := by
  cases c with
  | f32 b =>
    exact ⟨rl_lo o _ (by decide), rl_mid o b.toBitVec,
      Feasibility.ConstPool.replaceLow_hi o _⟩
  | f64 b =>
    exact ⟨rl_lo o _ (by decide), rl_mid o b.toBitVec,
      Feasibility.ConstPool.replaceLow_hi o _⟩

section Interp

variable {_L : Labels} {_R : SymbolResolver} {s : MachineData} {p : Std.Rco Int64}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} {post : MachineState → Prop}

theorem loadDir_all (c : FloatConst) (l : Kraken.Label) (r : RegMm) (F : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq (c.bytes.At (label! l).toBitVec) ⋆ F) :
    ((loadDir c l r).interp s p next jmp).All post =
      (next (s.setAvxLegacyReg (.xmm r) c.bits128)).All post := by
  cases c with
  | f32 b =>
    simp only [loadDir, Directive.interp, Instr.interp, AvxOperation.interp,
      MachineData.movScalar, Kraken.Effects.All, RegOrMem.interp, AddrExpr.interp,
      ConstExpr.interp!, MachineData.linear]
    rw [Jump.rip_value, load_sep _ _ .W32 _ _ F hm (Int.toBytes_length _ _),
      Kraken.Effects.All_require_read_access]
    simp only [FloatConst.bytes]
    rw [BitVec.ofInt_ofBytes_toBytes 32 4 rfl]
    rfl
  | f64 b =>
    simp only [loadDir, Directive.interp, Instr.interp, AvxOperation.interp,
      MachineData.movScalar, Kraken.Effects.All, RegOrMem.interp, AddrExpr.interp,
      ConstExpr.interp!, MachineData.linear]
    rw [Jump.rip_value, load_sep _ _ .W64 _ _ F hm (Int.toBytes_length _ _),
      Kraken.Effects.All_require_read_access]
    simp only [FloatConst.bytes]
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    rfl

end Interp

/-- The pool entry's image is its bytes. -/
theorem dataImage_dir (A : Kraken.Label → Int64) (c : FloatConst) (a : Int64) (R : Mem 64 → Prop)
    (m : Mem 64) (h : m =⋆ DataImage A [c.dir] a ⋆ R) :
    m =⋆ Eq (c.bytes.At a.toBitVec) ⋆ (emp ⋆ R) := by
  rw [FloatConst.dir, DataImage, DataImage, sep_assoc] at h
  simpa using h

/-- The load's postcondition: it falls through; `%zmm{r}` is as `FloatConst.Loaded` says; memory
is unchanged (other registers: `Clobbers.Agree` with `{ vecs := [r] }`). -/
def Post (c : FloatConst) (r : RegMm) (e : Int64) (s : MachineData) (st : MachineState) : Prop :=
  st.pc = e ∧ c.Loaded (s.zmms.get512 r) (st.data.zmms.get512 r) ∧ st.data.dmem = s.dmem

theorem loadDir_runs (Rs : SymbolResolver) (c : FloatConst) (l : Kraken.Label) (r : RegMm)
    (W : _root_.Program) [WellFormedLayout W] (i : Nat) (hget : W[i]? = some (loadDir c l r))
    (A : Kraken.Label → Int64) (hres : Resolves W [l] A) (R : Mem 64 → Prop) :
    LRuns Rs W i (fun s => s.dmem =⋆ DataImage A [c.dir] (A l) ⋆ R)
      (fun s st => Post c r (W.toExecutable.addrOf (i + 1)) s st ∧
        ({ vecs := [r] } : Clobbers).Agree s st.data) := by
  intro s hmem
  have hl : @label! W.toExecutable.labels l = A l :=
    Labels.label!_of_label? (hres l List.mem_cons_self)
  have hm := dataImage_dir A c (A l) R _ hmem
  rw [← hl] at hm
  refine step_at_withResolver Rs (k := i) (d := loadDir c l r) hget ?_
  rw [loadDir_all c l r _ hm]
  simp only [Kraken.Effects.All]
  refine .done _ ⟨⟨rfl, ?_, rfl⟩, fun _ _ => rfl, fun v hv => ?_, fun _ => rfl, fun _ => rfl,
    rfl, rfl⟩
  · simp only [MachineData.setAvxLegacyReg, RegZmms.setLegacy, get512_set512_self]
    exact loaded_replaceLow c _
  · simp only [MachineData.setAvxLegacyReg, RegZmms.setLegacy]
    exact get512_set512_ne _ _ (by simpa using hv)

/-- Load `c` into `%xmm{dst}` from the pool entry at the label `l` (see the module
documentation). The ghost is the rest of memory. The precondition includes the encodability of
the `%rip`-relative displacement to `l` from the end of the load, at its actual address
(`RipFits`, unused by the proof). -/
def loadFloatAt (l : Kraken.Label) (c : FloatConst) (dst : LegacyXmm) :
    Linked (Mem 64 → Prop) where
  prog := [loadDir c l dst.1]
  clobbers := { vecs := [dst.1] }
  externs := [l]
  pre lv A R s := RipFits (A l) (addrIn [loadDir c l dst.1] lv 1) ∧
    s.dmem =⋆ DataImage A [c.dir] (A l) ⋆ R
  post lv _ _ s st := Post c dst.1 (addrIn [loadDir c l dst.1] lv 1) s st
  spec Rs W _ i lv hsub A R hres s hs := by
    have he : addrIn [loadDir c l dst.1] lv 1 = _ :=
      @Sub.addr _ lv.toLayout _ _ _ hsub 1 (Nat.le_refl _)
    rw [he]
    exact loadDir_runs Rs c l dst.1 W i (hsub.get 0 (Nat.zero_lt_one)) A hres R s hs.2

theorem loadFloatAt_fallsThrough (l : Kraken.Label) (c : FloatConst) (dst : LegacyXmm) :
    (loadFloatAt l c dst).FallsThrough := fun _ _ _ _ _ h => h.1

/-- `Const.zero`'s result is what loading +0.0 from the pool gives, at either width. -/
theorem zero_loaded (c : FloatConst) (hc : isPosZero c = true) (old : BitVec 512) :
    c.Loaded old (zeroed old) := by
  cases c with
  | f32 b =>
    have hb : b = 0 := by simpa [isPosZero] using hc
    subst hb
    exact loaded_replaceLow (.f32 0) old
  | f64 b =>
    have hb : b = 0 := by simpa [isPosZero] using hc
    subst hb
    exact loaded_replaceLow (.f64 0) old

/-- Load +0.0 (`isPosZero c`) into `%xmm{dst}` by `xorps`, with `loadFloatAt`'s postcondition
(`Post`) and clobbers, and the precondition `True`: no externals, no memory. -/
def zeroAt (c : FloatConst) (dst : LegacyXmm) (hc : isPosZero c = true) :
    Linked (Mem 64 → Prop) :=
  ((zeroLinked dst).comap (fun _ => ())).weaken (fun _ _ _ _ => True)
    (fun lv _ _ s st => Post c dst.1 (addrIn (zeroProg dst.1) lv 1) s st) { vecs := [dst.1] }
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ s _ _ ⟨hpc, hz, hm⟩ => ⟨hpc, by rw [hz]; exact zero_loaded c hc _, hm⟩)
    ⟨fun _ h => h, fun _ h => h, fun h => h, fun h => h⟩

theorem zeroAt_fallsThrough (c : FloatConst) (dst : LegacyXmm) (hc : isPosZero c = true) :
    (zeroAt c dst hc).FallsThrough := fun _ _ _ _ _ h => h.1

/-- **`Const.loadFloat`**: load `c` into `%xmm{dst}`: by `xorps` for +0.0 (the pool unchanged),
else from the pool entry of `c` (interned). Returns the fragment and the new pool; emit
`Pool.sections` of the final pool once per program. -/
def loadFloat (pool : Pool) (c : FloatConst) (dst : LegacyXmm) :
    Linked (Mem 64 → Prop) × Pool :=
  if hc : isPosZero c = true then (zeroAt c dst hc, pool)
  else
    let (l, pool') := pool.intern c
    (loadFloatAt l c dst, pool')

/-- +0.0 is `xorps`, and the pool is unchanged. -/
theorem loadFloat_zero (pool : Pool) (c : FloatConst) (dst : LegacyXmm)
    (hc : isPosZero c = true) :
    loadFloat pool c dst = (zeroAt c dst hc, pool) :=
  dite_eq_left hc

/-- Any other constant is the pool load of its interned label. -/
theorem loadFloat_pool (pool : Pool) (c : FloatConst) (dst : LegacyXmm)
    (hc : isPosZero c = false) :
    loadFloat pool c dst = (loadFloatAt (pool.intern c).1 c dst, (pool.intern c).2) :=
  dite_eq_right (by simp [hc])

theorem loadFloat_cases (pool : Pool) (c : FloatConst) (dst : LegacyXmm) :
    (∃ hc, loadFloat pool c dst = (zeroAt c dst hc, pool)) ∨
      (isPosZero c = false ∧
        loadFloat pool c dst = (loadFloatAt (pool.intern c).1 c dst, (pool.intern c).2)) := by
  by_cases hc : isPosZero c = true
  · exact .inl ⟨hc, loadFloat_zero pool c dst hc⟩
  · have hf : isPosZero c = false := by simpa using hc
    exact .inr ⟨hf, loadFloat_pool pool c dst hf⟩

/-- **The postcondition of `Const.loadFloat`**, in either form: it falls through to the end of
the one-instruction fragment with `%zmm{dst}` as `FloatConst.Loaded` says and memory unchanged
(everything else outside `{ vecs := [dst] }`: the clobbers, which are the same in both
forms). -/
theorem loadFloat_post (pool : Pool) (c : FloatConst) (dst : LegacyXmm)
    (lv : WellFormedLayout (loadFloat pool c dst).1.prog) (A : Kraken.Label → Int64)
    (R : Mem 64 → Prop) (s : MachineData) (st : MachineState)
    (h : (loadFloat pool c dst).1.post lv A R s st) :
    st.pc = addrIn _ lv 1 ∧ c.Loaded (s.zmms.get512 dst.1) (st.data.zmms.get512 dst.1) ∧
      st.data.dmem = s.dmem := by
  revert lv h
  rcases loadFloat_cases pool c dst with ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he] <;> exact fun _ h => h

theorem loadFloat_clobbers (pool : Pool) (c : FloatConst) (dst : LegacyXmm) :
    (loadFloat pool c dst).1.clobbers = { vecs := [dst.1] } := by
  rcases loadFloat_cases pool c dst with ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he] <;> rfl

theorem loadFloat_fallsThrough (pool : Pool) (c : FloatConst) (dst : LegacyXmm) :
    (loadFloat pool c dst).1.FallsThrough := by
  rcases loadFloat_cases pool c dst with ⟨hc, he⟩ | ⟨_, he⟩ <;> rw [he]
  · exact zeroAt_fallsThrough c dst hc
  · exact loadFloatAt_fallsThrough _ c dst

/-- **The precondition of `Const.loadFloat`**: nothing for +0.0; for any other constant, the
pool load's (the entry's bytes at its label `l`, within `± 2 GiB` of the end of the load). -/
theorem loadFloat_pre (pool : Pool) (c : FloatConst) (dst : LegacyXmm)
    (lv : WellFormedLayout (loadFloat pool c dst).1.prog) (A : Kraken.Label → Int64)
    (R : Mem 64 → Prop) (s : MachineData)
    (h : isPosZero c = true ∨ (RipFits (A (pool.intern c).1) (addrIn _ lv 1) ∧
      s.dmem =⋆ DataImage A [c.dir] (A (pool.intern c).1) ⋆ R)) :
    (loadFloat pool c dst).1.pre lv A R s := by
  revert lv h
  rcases loadFloat_cases pool c dst with ⟨_, he⟩ | ⟨hc, he⟩ <;> rw [he]
  · exact fun _ _ => trivial
  · exact fun _ h => h.resolve_left (by simp [hc])

/-- **`Const.loadFloat` loads the specified bits**, for every legacy `%xmm` register, every
constant, every position in every link unit, and linked against every resolver: with the pool
entry's bytes at the label, and the label within `± 2 GiB` of the end of the load
(`RipFits`), the load falls through with `%zmm{dst}` as `FloatConst.Loaded` says and everything
else (other vector registers, general-purpose registers, flags, DF, segment bases, memory)
unchanged. -/
theorem loadFloatAt_loads (Rs : SymbolResolver) (l : Kraken.Label) (c : FloatConst)
    (dst : LegacyXmm) (pfx rest : _root_.Program)
    [WellFormedLayout (pfx ++ ((loadFloatAt l c dst).prog ++ rest))] (A : Kraken.Label → Int64)
    (hl : (pfx ++ ((loadFloatAt l c dst).prog ++ rest)).toExecutable.labels.label? l = some (A l))
    (hfit : RipFits (A l)
      ((pfx ++ ((loadFloatAt l c dst).prog ++ rest)).toExecutable.addrOf (pfx.length + 1)))
    (R : Mem 64 → Prop) (s : MachineData) (hmem : s.dmem =⋆ DataImage A [c.dir] (A l) ⋆ R) :
    Eventually (step1 ((pfx ++ ((loadFloatAt l c dst).prog ++ rest)).toExecutable.withResolver Rs))
      (fun st => st.pc = (pfx ++ ((loadFloatAt l c dst).prog ++ rest)).toExecutable.addrOf
          (pfx.length + 1) ∧
        c.Loaded (s.zmms.get512 dst.1) (st.data.zmms.get512 dst.1) ∧ st.data.dmem = s.dmem ∧
        (∀ v, v ≠ dst.1 → st.data.zmms.get512 v = s.zmms.get512 v) ∧
        (∀ r, st.data.regs.get64 r = s.regs.get64 r) ∧ st.data.status = s.status ∧
        st.data.df = s.df ∧ st.data.fsBase = s.fsBase ∧ st.data.gsBase = s.gsBase)
      ⟨s, (pfx ++ ((loadFloatAt l c dst).prog ++ rest)).toExecutable.addrOf pfx.length⟩ := by
  have hsub := Sub.middle pfx (loadFloatAt l c dst).prog rest
  have he : addrIn [loadDir c l dst.1] (midLayout pfx (loadFloatAt l c dst).prog rest) 1 = _ :=
    @Sub.addr _ (midLayout pfx (loadFloatAt l c dst).prog rest).toLayout _ _ _ hsub 1
      (Nat.le_refl _)
  refine eventually_weaken _ _ _ _ ?_ ((loadFloatAt l c dst).spec_mid Rs pfx rest A R
    (fun x hx => by simp only [loadFloatAt, List.mem_singleton] at hx; subst hx; exact hl) s
    ⟨by rw [he]; exact hfit, hmem⟩)
  rintro st ⟨⟨hpc, hld, hm⟩, hg, hv, hf, hd, hfs, hgs⟩
  exact ⟨hpc.trans he, hld, hm, fun v h => hv v (by simpa [loadFloatAt] using h),
    fun r => hg r (by simp [loadFloatAt]), hf rfl, hd rfl, hfs, hgs⟩

end LeanX86Asm.Const
