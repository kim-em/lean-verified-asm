/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Const.Pool
public import LeanX86Asm.Linked
public import LeanX86Asm.Feasibility.ConstPool
import LeanX86Asm.Jump.Table

/-!
# `Const.loadFloat`

`Const.loadFloat pool c dst` loads the `float` or `double` bit pattern `c` into `%xmm{dst}`
(`%xmm0`–`%xmm15`) from the constant pool: it interns `c` (`Pool.intern`) and emits
`movss .LCPn(%rip), %xmm{dst}` (a `float`) or `movsd .LCPn(%rip), %xmm{dst}` (a `double`).
The load is PC-relative, so it is the same in every code model; the label is local, so no
relocation modifier is needed. The pool's bytes being at the label is an explicit
memory-image condition (`DataImage A [c.dir] (A l)`).

**+0.0.** `PLAN.md` asks for `xorps` for +0.0. Kraken (pinned `b20d11486`) has no legacy
`xorps`, `xorpd` or `pxor` (nor `vpxor`/`vxorps`) in `AvxOperation`, so +0.0 is loaded from the
pool like every other constant (`docs/KRAKEN.md`, milestone 6 gaps). The alternative,
`xorl %eax, %eax; movd %eax, %xmm0`, would need a scratch register and clobber the flags.

**Contract** (`loadFloatAt_loads`), linked against every resolver, with the pool entry within
`± 2 GiB` of the end of the load (`RipFits`, a precondition): for every legacy `%xmm` register
and every constant, bits 31:0 (`float`) or 63:0 (`double`) of `%xmm{dst}` hold the pattern and the rest of bits 127:0 are
cleared; bits 511:128 of `%zmm{dst}` are unchanged (legacy SSE encoding); every other vector
register, every general-purpose register, the flags, DF, the segment bases and memory are
unchanged.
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

/-- **`Const.loadFloat`**: intern `c` in the pool and load it into `%xmm{dst}`. Returns the
fragment and the new pool; emit `Pool.sections` of the final pool once per program. -/
def loadFloat (pool : Pool) (c : FloatConst) (dst : LegacyXmm) :
    Linked (Mem 64 → Prop) × Pool :=
  let (l, pool') := pool.intern c
  (loadFloatAt l c dst, pool')

theorem loadFloatAt_fallsThrough (l : Kraken.Label) (c : FloatConst) (dst : LegacyXmm) :
    (loadFloatAt l c dst).FallsThrough := fun _ _ _ _ _ h => h.1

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
        (∀ r, st.data.regs.get64 r = s.regs.get64 r) ∧ st.data.status = s.status ∧ st.data.df = s.df ∧
        st.data.fsBase = s.fsBase ∧ st.data.gsBase = s.gsBase)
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
