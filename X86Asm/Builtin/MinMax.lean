/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Builtin.Float
public import X86Asm.Builtin.SseStep
public import X86Float.Consumer.MinMax

/-!
# `fmin` and `fmax`

C11 `fmin`/`fmax` (F.10.9.2–3) on the `float` (`f32`) or `double` (`f64`) in the low lanes of
`%xmm{d}` (the first argument `a`) and `%xmm{s}` (the second, `b`), result in `%xmm{d}`. Raw
`minss`/`minsd` (and `max`) return their second operand whenever either operand is a NaN or
both are zeros, so they are not `fmin`. The block branches on `ucomis`'s parity flag (set
exactly for an unordered comparison, that is when an operand is a NaN) and only runs `mins`/
`maxs` on two non-NaN operands (`fmin` with `mins`, `fmax` with `maxs`, `ors` with `ands`):

        ucomis   %s, %d        ; PF = isnan(a) || isnan(b)
        jp       nan
        movaps   %s, %t        ; t = b
        mins     %d, %t        ; t = mins(b, a)
        mins     %s, %d        ; d = mins(a, b)
        orps     %d, %t        ; t = mins(b, a) | mins(a, b)     (fmax: andps)
        movs     %t, %d        ; the low lane of d := that of t
        jmp      done
    nan:
        ucomis   %d, %d        ; PF = isnan(a)
        jnp      done          ; a is not a NaN, so b is: the result is a (already in d)
        adds     %s, %d        ; a is a NaN: d = a quieted (x86 NaN propagation: the first NaN)
        ucomis   %s, %s        ; PF = isnan(b)
        jp       done          ; both NaNs: a quieted
        movs     %s, %d        ; only a is a NaN: b
    done:

`ss` forms for `float`, `sd` for `double`; the bitwise operations are the `ps` forms for both
(they act on all 128 bits, and `movs` then copies only the low lane).

**Contract** (`minmax_spec`): for all registers with `t`, `s`, `d` distinct and `nan ≠ done`,
the low lane of `%xmm{d}` becomes `C.Single.fmin a b` / `C.Double.fmin a b` (or `fmax`),
lean-hardware-float's C view (`IEEEFloat.C.fmin`), and bits 511:32 (`float`) or 511:64 (`double`)
of `%zmm{d}` are unchanged. That policy, for the cases C leaves open: a NaN argument loses to
a number; two NaNs give the first, quieted; `fmin(±0, ∓0) = −0` and `fmax(±0, ∓0) = +0` (the OR
and the AND of the two `mins`/`maxs` results, which for two zeros are `b` and `a`); signalling
NaNs are treated as quiet ones. Only `t`, `d` and the status flags change; memory does not.

**Exceptions** (MXCSR is not modelled; the theorems assume the default environment): `mins`/
`maxs` never see a NaN, so a quiet NaN raises nothing; `ucomis` and `adds` raise invalid only
for a signalling NaN; and a subnormal operand may raise the denormal-operand flag (not a C
exception).
-/

open Kraken (WellFormedLayout)
open X86Asm.Feasibility.ConstPool (LegacyXmm)
open X86Asm.Feasibility.Float (legacyLow getLsbD_legacyLow legacyLow_lo)

@[expose] public section

namespace X86Asm.Builtin

open Regs

namespace FloatWidth

/-! The lane functions below are on the register contents (`BitVec`); each reads its operands
with `F32.ofBits`/`F64.ofBits` and writes its result back with `toBits` (or `toBitVec` for an
RFLAGS value), as Kraken's semantics does. -/

/-- `ucomiss`/`ucomisd`'s RFLAGS value. -/
def cmpRflags : (fw : FloatWidth) → BitVec fw.bits → BitVec fw.bits → BitVec 64
  | .f32 => fun a b => (X86Float.F32.cmpRflags (.ofBits a) (.ofBits b)).toBitVec
  | .f64 => fun a b => (X86Float.F64.cmpRflags (.ofBits a) (.ofBits b)).toBitVec

/-- `minss`/`minsd`. -/
def min : (fw : FloatWidth) → BitVec fw.bits → BitVec fw.bits → BitVec fw.bits
  | .f32 => fun a b => (X86Float.F32.min (.ofBits a) (.ofBits b)).toBits
  | .f64 => fun a b => (X86Float.F64.min (.ofBits a) (.ofBits b)).toBits

/-- `maxss`/`maxsd`. -/
def max : (fw : FloatWidth) → BitVec fw.bits → BitVec fw.bits → BitVec fw.bits
  | .f32 => fun a b => (X86Float.F32.max (.ofBits a) (.ofBits b)).toBits
  | .f64 => fun a b => (X86Float.F64.max (.ofBits a) (.ofBits b)).toBits

/-- `addss`/`addsd`. -/
def add : (fw : FloatWidth) → BitVec fw.bits → BitVec fw.bits → BitVec fw.bits
  | .f32 => fun a b => (X86Float.F32.add (.ofBits a) (.ofBits b)).toBits
  | .f64 => fun a b => (X86Float.F64.add (.ofBits a) (.ofBits b)).toBits

/-- `isnan`. -/
def isNaN : (fw : FloatWidth) → BitVec fw.bits → Bool
  | .f32 => fun a => (IEEEFloat.F32.ofBits a).isNaN
  | .f64 => fun a => (IEEEFloat.F64.ofBits a).isNaN

/-- C's `fmin` (lean-hardware-float's C view, `IEEEFloat.C.fmin`). -/
def fmin : (fw : FloatWidth) → BitVec fw.bits → BitVec fw.bits → BitVec fw.bits
  | .f32 => fun a b => (X86Float.C.Single.fmin (.ofBits a) (.ofBits b)).toBits
  | .f64 => fun a b => (X86Float.C.Double.fmin (.ofBits a) (.ofBits b)).toBits

/-- C's `fmax`. -/
def fmax : (fw : FloatWidth) → BitVec fw.bits → BitVec fw.bits → BitVec fw.bits
  | .f32 => fun a b => (X86Float.C.Single.fmax (.ofBits a) (.ofBits b)).toBits
  | .f64 => fun a b => (X86Float.C.Double.fmax (.ofBits a) (.ofBits b)).toBits

/-- The scalar width as Kraken's `Width`. -/
abbrev width : FloatWidth → Width
  | .f32 => .W32
  | .f64 => .W64

theorem width_bits (fw : FloatWidth) : fw.width.bits = fw.bits := by cases fw <;> rfl

theorem bits_le (fw : FloatWidth) : fw.bits ≤ 128 := by cases fw <;> decide

end FloatWidth

/-! ## The code -/

/-- `ucomis %b, %a`. -/
def ucomis (fw : FloatWidth) (a b : RegMm) : _root_.Directive :=
  match fw with
  | .f32 => sse (.ucomiss (.xmm a) (.avx (.xmm b)))
  | .f64 => sse (.ucomisd (.xmm a) (.avx (.xmm b)))

/-- `mins %x, %d` (`isMax = false`) or `maxs %x, %d`. -/
def minmaxI (fw : FloatWidth) (isMax : Bool) (d x : RegMm) : _root_.Directive :=
  match fw, isMax with
  | .f32, false => sse (.minss (.xmm d) (.avx (.xmm x)))
  | .f32, true => sse (.maxss (.xmm d) (.avx (.xmm x)))
  | .f64, false => sse (.minsd (.xmm d) (.avx (.xmm x)))
  | .f64, true => sse (.maxsd (.xmm d) (.avx (.xmm x)))

/-- `adds %x, %d`. -/
def addsI (fw : FloatWidth) (d x : RegMm) : _root_.Directive :=
  match fw with
  | .f32 => sse (.addss (.xmm d) (.avx (.xmm x)))
  | .f64 => sse (.addsd (.xmm d) (.avx (.xmm x)))

/-- `movss`/`movsd %x, %d` between registers. -/
def movsI (fw : FloatWidth) (d x : RegMm) : _root_.Directive :=
  match fw with
  | .f32 => sse (.movss (.avx (.xmm d)) (.avx (.xmm x)))
  | .f64 => sse (.movsd (.avx (.xmm d)) (.avx (.xmm x)))

/-- `j<cc> l`. -/
def jccI (cc : CondCode) (l : Kraken.Label) : _root_.Directive := op .W64 (.jcc cc l)

/-- `jmp l`. -/
def jmpI (l : Kraken.Label) : _root_.Directive :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction)) false) false)

/-- The `fmin` (`isMax = false`) or `fmax` block (see the module documentation). -/
def minmaxProg (fw : FloatWidth) (isMax : Bool) (d s t : RegMm) (nan done : Kraken.Label) :
    _root_.Program :=
  [ucomis fw d s,
   jccI .p nan,
   sse (.movaps (.avx (.xmm t)) (.avx (.xmm s))),
   minmaxI fw isMax t d,
   minmaxI fw isMax d s,
   if isMax then sse (.andps (.avx (.xmm t)) (.avx (.xmm d)))
   else sse (.orps (.avx (.xmm t)) (.avx (.xmm d))),
   movsI fw d t,
   jmpI done,
   .label nan,
   ucomis fw d d,
   jccI .np done,
   addsI fw d s,
   ucomis fw s s,
   jccI .p done,
   movsI fw d s,
   .label done]

/-- What `fmin`/`fmax` change: `t`, `d` and the status flags. -/
def minmaxClobbers (d t : RegMm) : Clobbers := { vecs := [t, d], flags := true }

/-- The C result: `fmin a b` or `fmax a b`. -/
def minmaxValue (fw : FloatWidth) (isMax : Bool) (a b : BitVec fw.bits) : BitVec fw.bits :=
  if isMax then fw.fmax a b else fw.fmin a b

/-! ## Steps, for both widths -/

namespace Step

variable {p : _root_.Program} [WellFormedLayout p] {k : Nat} {post : MachineState → Prop}
  {s : MachineData}

theorem ucomis {fw : FloatWidth} {a b : RegMm} (hk : p[k]? = some (Builtin.ucomis fw a b))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with status := .ofRflags (fw.cmpRflags (lane s.zmms a fw.bits) (lane s.zmms b fw.bits)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases fw
  · exact X86Asm.Step.ucomiss hk h
  · exact X86Asm.Step.ucomisd hk h

theorem minmax {fw : FloatWidth} {isMax : Bool} {d x : RegMm}
    (hk : p[k]? = some (minmaxI fw isMax d x))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            ((if isMax then fw.max else fw.min) (lane s.zmms d fw.bits) (lane s.zmms x fw.bits))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases fw <;> cases isMax
  · exact X86Asm.Step.scalar (n := .W32) (d := d) (x := x)
      (fun a b => (X86Float.F32.min (.ofBits a) (.ofBits b)).toBits) hk
      (fun _ _ _ => rfl) h
  · exact X86Asm.Step.scalar (n := .W32) (d := d) (x := x)
      (fun a b => (X86Float.F32.max (.ofBits a) (.ofBits b)).toBits) hk
      (fun _ _ _ => rfl) h
  · exact X86Asm.Step.scalar (n := .W64) (d := d) (x := x)
      (fun a b => (X86Float.F64.min (.ofBits a) (.ofBits b)).toBits) hk
      (fun _ _ _ => rfl) h
  · exact X86Asm.Step.scalar (n := .W64) (d := d) (x := x)
      (fun a b => (X86Float.F64.max (.ofBits a) (.ofBits b)).toBits) hk
      (fun _ _ _ => rfl) h

theorem adds {fw : FloatWidth} {d x : RegMm} (hk : p[k]? = some (addsI fw d x))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d)
            (fw.add (lane s.zmms d fw.bits) (lane s.zmms x fw.bits))) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases fw
  · exact X86Asm.Step.scalar (n := .W32) (d := d) (x := x)
      (fun a b => (X86Float.F32.add (.ofBits a) (.ofBits b)).toBits) hk
      (fun _ _ _ => rfl) h
  · exact X86Asm.Step.scalar (n := .W64) (d := d) (x := x)
      (fun a b => (X86Float.F64.add (.ofBits a) (.ofBits b)).toBits) hk
      (fun _ _ _ => rfl) h

theorem movs {fw : FloatWidth} {d x : RegMm} (hk : p[k]? = some (movsI fw d x))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with zmms := s.zmms.set512 d (legacyLow (s.zmms.get512 d) (lane s.zmms x fw.bits)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases fw
  · exact X86Asm.Step.movScalar (n := .W32) (d := d) (x := x) hk (fun _ _ _ => rfl) h
  · exact X86Asm.Step.movScalar (n := .W64) (d := d) (x := x) hk (fun _ _ _ => rfl) h

end Step

/-! ## Bits and the floating-point facts -/

theorem legacyLow_legacyLow (o : BitVec 512) {m : Nat} (v v' : BitVec m) (hm : m ≤ 128) :
    legacyLow (legacyLow o v) v' = legacyLow o v' := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, getLsbD_legacyLow _ _ hm,
    getLsbD_legacyLow _ _ hm, getLsbD_legacyLow _ _ hm]
  split <;> rfl

theorem lane_legacyLow (o : BitVec 512) {m : Nat} (v : BitVec m) (hm : m ≤ 128) :
    (legacyLow o v).extractLsb' 0 m = v := legacyLow_lo o v hm

/-- The lane of a 128-bit bitwise operation, written back with legacy semantics. -/
theorem lane_bitwise (o a b : BitVec 512) (n : Nat) (hn : n ≤ 128)
    (f : Bool → Bool → Bool) (g : BitVec 128 → BitVec 128 → BitVec 128)
    (hg : ∀ x y i, (g x y).getLsbD i = f (x.getLsbD i) (y.getLsbD i))
    (gn : BitVec n → BitVec n → BitVec n)
    (hgn : ∀ x y i, (gn x y).getLsbD i = f (x.getLsbD i) (y.getLsbD i)) :
    (o.replaceLow (g (a.setWidth 128) (b.setWidth 128))).extractLsb' 0 n =
      gn (a.extractLsb' 0 n) (b.extractLsb' 0 n) := by
  rw [extract_replaceLow _ _ _ hn]
  ext i hi
  simp only [Nat.zero_add, ← BitVec.getLsbD_eq_getElem, hg, hgn, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  simp [hi, show i < 128 by omega]

theorem lane_movaps (o a : BitVec 512) (n : Nat) (hn : n ≤ 128) :
    (o.replaceLow (a.setWidth 128)).extractLsb' 0 n = a.extractLsb' 0 n := by
  rw [extract_replaceLow _ _ _ hn]
  ext i hi
  simp [show i < 128 by omega]

section Generic

variable {f : IEEEFloat.Format}

theorem pf_cmp (a b : IEEEFloat.Bits f) :
    (StatusFlags.ofRflags (BitVec.ofNat 64 (X86Float.SSE.rflags (IEEEFloat.Spec.cmp f a b)))).pf =
      (a.isNaN || b.isNaN) := by
  have hu := IEEEFloat.Spec.cmp_unordered_iff a b
  cases hc : IEEEFloat.Spec.cmp f a b <;> rw [hc] at hu <;>
    cases ha : IEEEFloat.Bits.isNaN a <;> cases hb : IEEEFloat.Bits.isNaN b <;>
    simp_all <;> decide

theorem fmin_num (hf : f.WF) (a b : IEEEFloat.Bits f) (ha : a.isNaN = false)
    (hb : b.isNaN = false) :
    IEEEFloat.C.fmin a b = (X86Float.SSE.min f b a).1 ||| (X86Float.SSE.min f a b).1 := by
  rw [← X86Float.Consumer.fminSeq_eq hf, X86Float.Consumer.fminSeq_cases]
  simp only [ha, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact BitVec.or_comm ..

theorem fmax_num (hf : f.WF) (a b : IEEEFloat.Bits f) (ha : a.isNaN = false)
    (hb : b.isNaN = false) :
    IEEEFloat.C.fmax a b = (X86Float.SSE.max f b a).1 &&& (X86Float.SSE.max f a b).1 := by
  rw [← X86Float.Consumer.fmaxSeq_eq hf, X86Float.Consumer.fmaxSeq_cases]
  simp only [ha, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact BitVec.and_comm ..

/-- Adding to a NaN gives it quieted (x86 NaN propagation: the first NaN operand). -/
theorem add_nan (a b : IEEEFloat.Bits f) (ha : a.isNaN = true) :
    (IEEEFloat.Spec.add X86Float.x86Policy f .nearestEven a b).1 = IEEEFloat.Bits.quiet a := by
  rw [X86Float.SSE.add_eq_cases]
  simp [X86Float.NaN.propagate, List.find?, ha, X86Float.NaN.quiet]

theorem minmax_nan (isMax : Bool) (a b : IEEEFloat.Bits f) :
    (a.isNaN = false → b.isNaN = true →
      (if isMax then IEEEFloat.C.fmax a b else IEEEFloat.C.fmin a b) = a) ∧
    (a.isNaN = true → b.isNaN = false →
      (if isMax then IEEEFloat.C.fmax a b else IEEEFloat.C.fmin a b) = b) ∧
    (a.isNaN = true → b.isNaN = true →
      (if isMax then IEEEFloat.C.fmax a b else IEEEFloat.C.fmin a b) =
        (IEEEFloat.Spec.add X86Float.x86Policy f .nearestEven a b).1) := by
  refine ⟨fun ha hb => ?_, fun ha hb => ?_, fun ha hb => ?_⟩ <;> cases isMax <;>
    simp [IEEEFloat.C.fmin, IEEEFloat.C.fmax, ha, hb]
  all_goals exact (add_nan a b ha).symm

end Generic

/-- `ucomis`'s parity flag: set exactly when an operand is a NaN. -/
theorem pf_cmpRflags (fw : FloatWidth) (a b : BitVec fw.bits) :
    (StatusFlags.ofRflags (fw.cmpRflags a b)).pf = (fw.isNaN a || fw.isNaN b) := by
  cases fw
  · exact pf_cmp (f := IEEEFloat.Format.binary32) a b
  · exact pf_cmp (f := IEEEFloat.Format.binary64) a b

/-- On two numbers, `C.fmin` is the OR of the two `mins` results and `C.fmax` the AND of the
two `maxs` results. -/
theorem minmaxValue_num (fw : FloatWidth) (isMax : Bool) (a b : BitVec fw.bits)
    (ha : fw.isNaN a = false) (hb : fw.isNaN b = false) :
    minmaxValue fw isMax a b =
      if isMax then fw.max b a &&& fw.max a b else fw.min b a ||| fw.min a b := by
  cases fw <;> cases isMax
  · exact fmin_num (f := IEEEFloat.Format.binary32) IEEEFloat.Format.binary32_wf a b ha hb
  · exact fmax_num (f := IEEEFloat.Format.binary32) IEEEFloat.Format.binary32_wf a b ha hb
  · exact fmin_num (f := IEEEFloat.Format.binary64) IEEEFloat.Format.binary64_wf a b ha hb
  · exact fmax_num (f := IEEEFloat.Format.binary64) IEEEFloat.Format.binary64_wf a b ha hb

/-- When some argument is a NaN: the first if only the second is, the second if only the first
is, and the first quieted if both are, which is what `adds` gives on a NaN first operand. -/
theorem minmaxValue_nan (fw : FloatWidth) (isMax : Bool) (a b : BitVec fw.bits) :
    (fw.isNaN a = false → fw.isNaN b = true → minmaxValue fw isMax a b = a) ∧
    (fw.isNaN a = true → fw.isNaN b = false → minmaxValue fw isMax a b = b) ∧
    (fw.isNaN a = true → fw.isNaN b = true → minmaxValue fw isMax a b = fw.add a b) := by
  cases fw <;> cases isMax
  · exact minmax_nan (f := IEEEFloat.Format.binary32) false a b
  · exact minmax_nan (f := IEEEFloat.Format.binary32) true a b
  · exact minmax_nan (f := IEEEFloat.Format.binary64) false a b
  · exact minmax_nan (f := IEEEFloat.Format.binary64) true a b

theorem legacyLow_self (o : BitVec 512) (m : Nat) (hm : m ≤ 128) :
    legacyLow o (o.extractLsb' 0 m) = o := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, getLsbD_legacyLow _ _ hm]
  split
  · simp [*]
  · rfl

/-- `andps`/`orps %d, %t` as one step (`isMax` chooses). -/
theorem Step.bitop {p : _root_.Program} [WellFormedLayout p] {k : Nat}
    {post : MachineState → Prop} {s : MachineData} {isMax : Bool} {t d : RegMm}
    (hk : p[k]? = some (if isMax then sse (.andps (.avx (.xmm t)) (.avx (.xmm d)))
      else sse (.orps (.avx (.xmm t)) (.avx (.xmm d)))))
    (h : Eventually (step1 p.toExecutable) post
      ⟨{ s with
          zmms := s.zmms.set512 t ((s.zmms.get512 t).replaceLow
            (if isMax then (s.zmms.get512 t).setWidth 128 &&& (s.zmms.get512 d).setWidth 128
             else (s.zmms.get512 t).setWidth 128 ||| (s.zmms.get512 d).setWidth 128)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  cases isMax
  · exact X86Asm.Step.orps hk h
  · exact X86Asm.Step.andps hk h

theorem lane_bitop (isMax : Bool) (o a b : BitVec 512) (n : Nat) (hn : n ≤ 128) :
    (o.replaceLow (if isMax then a.setWidth 128 &&& b.setWidth 128
      else a.setWidth 128 ||| b.setWidth 128)).extractLsb' 0 n =
      if isMax then a.extractLsb' 0 n &&& b.extractLsb' 0 n
      else a.extractLsb' 0 n ||| b.extractLsb' 0 n := by
  cases isMax
  · exact lane_bitwise o a b n hn (· || ·) (· ||| ·) (fun _ _ _ => BitVec.getLsbD_or ..) (· ||| ·)
      (fun _ _ _ => BitVec.getLsbD_or ..)
  · exact lane_bitwise o a b n hn (· && ·) (· &&& ·) (fun _ _ _ => BitVec.getLsbD_and ..)
      (· &&& ·) (fun _ _ _ => BitVec.getLsbD_and ..)

/-! ## The contract -/

theorem minmax_spec (fw : FloatWidth) (isMax : Bool) (d x t : RegMm) (nan done : Kraken.Label)
    (htx : t ≠ x) (htd : t ≠ d) (hxd : x ≠ d) (hl : nan ≠ done)
    [WellFormedLayout (minmaxProg fw isMax d x t nan done)] :
    FragmentSpec (minmaxProg fw isMax d x t nan done) (fun _ => True)
      (fun s s' =>
        (s'.zmms.get512 d = legacyLow (s.zmms.get512 d)
            (minmaxValue fw isMax (lane s.zmms d fw.bits) (lane s.zmms x fw.bits)) ∧
          s'.dmem = s.dmem) ∧
        (minmaxClobbers d t).Agree s s') := by
  intro s _
  change Eventually (step1 (minmaxProg fw isMax d x t nan done).toExecutable) _
    ⟨s, (minmaxProg fw isMax d x t nan done).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  have hnan : @Kraken.Labels.label! (minmaxProg fw isMax d x t nan done).toExecutable.labels nan =
      (minmaxProg fw isMax d x t nan done).toExecutable.addrOf 8 :=
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf
      (by cases fw <;> cases isMax <;> simp [minmaxProg, ucomis, jccI, jmpI, minmaxI, movsI,
        addsI, sse, op, List.findIdx?_cons, Kraken.Directive.isLabel]))
  have hdone : @Kraken.Labels.label! (minmaxProg fw isMax d x t nan done).toExecutable.labels
      done = (minmaxProg fw isMax d x t nan done).toExecutable.addrOf 15 :=
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf
      (by cases fw <;> cases isMax <;> simp [minmaxProg, ucomis, jccI, jmpI, minmaxI, movsI,
        addsI, sse, op, List.findIdx?_cons, Kraken.Directive.isLabel, hl]))
  have hdt := htd.symm
  have hxt := htx.symm
  have hdx := hxd.symm
  have hb := fw.bits_le
  -- The end: the value in `%zmm{d}` and the agreement outside `t`, `d` and the flags.
  have fin (st : MachineData) (hv : st.zmms.get512 d = legacyLow (s.zmms.get512 d)
        (minmaxValue fw isMax (lane s.zmms d fw.bits) (lane s.zmms x fw.bits)))
      (hz : ∀ v, v ≠ t → v ≠ d → st.zmms.get512 v = s.zmms.get512 v) (hr : st.regs = s.regs)
      (hm : st.dmem = s.dmem) (hdf : st.df = s.df) (hfs : st.fsBase = s.fsBase)
      (hgs : st.gsBase = s.gsBase) :
      Eventually (step1 (minmaxProg fw isMax d x t nan done).toExecutable)
        (fun st' => st'.pc = (minmaxProg fw isMax d x t nan done).toExecutable.addrOf
            (minmaxProg fw isMax d x t nan done).length ∧
          (((st'.data.zmms.get512 d = legacyLow (s.zmms.get512 d)
            (minmaxValue fw isMax (lane s.zmms d fw.bits) (lane s.zmms x fw.bits))) ∧
            st'.data.dmem = s.dmem) ∧ (minmaxClobbers d t).Agree s st'.data))
        ⟨st, (minmaxProg fw isMax d x t nan done).toExecutable.addrOf 15⟩ := by
    refine Step.label rfl (.done _ ⟨rfl, ⟨hv, hm⟩, fun r _ => by rw [hr], fun v hv => ?_,
      fun h => Bool.noConfusion h, fun _ => hdf, hfs, hgs⟩)
    obtain ⟨h1, h2⟩ := not_mem_pairMm (by simpa [minmaxClobbers] using hv)
    exact hz v h1 h2
  refine Step.ucomis rfl ?_
  refine Step.jcc rfl (fun hp => ?_) (fun hp => ?_)
  · -- Unordered: an argument is a NaN.
    simp only [CondCode.interp, pf_cmpRflags] at hp
    rw [hnan]
    refine Step.label rfl (Step.ucomis rfl ?_)
    refine Step.jcc rfl (fun hq => ?_) (fun hq => ?_)
    · -- `a` is not a NaN, so `b` is: the result is `a`.
      simp only [CondCode.interp, pf_cmpRflags, Bool.or_self, Bool.not_eq_true'] at hq
      have hbn : fw.isNaN (lane s.zmms x fw.bits) = true := by simpa [hq] using hp
      rw [hdone]
      refine fin _ ?_ (fun _ _ _ => rfl) rfl rfl rfl rfl rfl
      rw [(minmaxValue_nan fw isMax _ _).1 hq hbn, legacyLow_self _ _ hb]
    · simp only [CondCode.interp, pf_cmpRflags, Bool.or_self, Bool.not_eq_false'] at hq
      refine Step.adds rfl (Step.ucomis rfl ?_)
      simp only [lane, get512_set512_ne _ _ hxd] 
      refine Step.jcc rfl (fun hr => ?_) (fun hr => ?_)
      · -- Both are NaNs: `a` quieted.
        simp only [CondCode.interp, pf_cmpRflags, Bool.or_self] at hr
        rw [hdone]
        refine fin _ ?_ (fun v _ h => get512_set512_ne _ _ h) rfl rfl rfl rfl rfl
        rw [get512_set512_self, (minmaxValue_nan fw isMax _ _).2.2 hq hr]
      · -- Only `a` is a NaN: `b`.
        simp only [CondCode.interp, pf_cmpRflags, Bool.or_self] at hr
        refine Step.movs rfl ?_
        refine fin _ ?_ (fun v _ h => by simp only [get512_set512_ne _ _ h]) rfl rfl rfl rfl rfl
        simp only [lane, get512_set512_self, get512_set512_ne _ _ hxd]
        rw [legacyLow_legacyLow _ _ _ hb, (minmaxValue_nan fw isMax _ _).2.1 hq hr]
  · -- Ordered: two numbers.
    simp only [CondCode.interp, pf_cmpRflags, Bool.or_eq_false_iff] at hp
    refine Step.movaps rfl (Step.minmax rfl (Step.minmax rfl (Step.bitop rfl (Step.movs rfl
      (Step.jmp rfl ?_)))))
    rw [hdone]
    refine fin _ ?_ (fun v h1 h2 => by simp only [get512_set512_ne _ _ h1, get512_set512_ne _ _ h2])
      rfl rfl rfl rfl rfl
    simp only [lane, get512_set512_self, get512_set512_ne _ _ hdt, get512_set512_ne _ _ htd,
      get512_set512_ne _ _ hxt]
    rw [lane_bitop _ _ _ _ _ hb, lane_legacyLow _ _ hb, lane_legacyLow _ _ hb,
      lane_movaps _ _ _ hb, legacyLow_legacyLow _ _ _ hb, minmaxValue_num fw isMax _ _ hp.1 hp.2]
    cases isMax <;> rfl

/-- **`fmin`/`fmax`** (`isMax`) of the `float` or `double` lanes of `%xmm{d}` and `%xmm{x}`
into `%xmm{d}`, with the vector scratch register `t` and the fresh local labels `nan`, `done`. -/
def minmaxVerified (fw : FloatWidth) (isMax : Bool) (d x t : LegacyXmm) (nan done : Kraken.Label)
    (htx : t.1 ≠ x.1) (htd : t.1 ≠ d.1) (hxd : x.1 ≠ d.1) (hl : nan ≠ done) : Verified Unit where
  prog := minmaxProg fw isMax d.1 x.1 t.1 nan done
  clobbers := minmaxClobbers d.1 t.1
  pre _ _ _ := True
  post _ _ s s' := s'.zmms.get512 d.1 = legacyLow (s.zmms.get512 d.1)
      (minmaxValue fw isMax (lane s.zmms d.1 fw.bits) (lane s.zmms x.1 fw.bits)) ∧
    s'.dmem = s.dmem
  closed := by
    show _root_.Program.usedLabels _ ⊆ _
    have hu : (minmaxProg fw isMax d.1 x.1 t.1 nan done).usedLabels = [nan, done, done, done] := by
      cases fw <;> cases isMax <;> rfl
    have hl : Kraken.Program.labels (minmaxProg fw isMax d.1 x.1 t.1 nan done) = [nan, done] := by
      cases fw <;> cases isMax <;> rfl
    rw [hu, hl]
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
    rcases hy with h | h | h | h <;> simp [h]
  spec l _ := @minmax_spec fw isMax d.1 x.1 t.1 nan done htx htd hxd hl l

/-- `minmaxVerified`, checking its side conditions: `t`, `x` and `d` distinct, and
`nan ≠ done`. -/
def minmax (name : String) (fw : FloatWidth) (isMax : Bool) (d x t : LegacyXmm)
    (nan done : Kraken.Label) : Except String (Verified Unit) :=
  if htx : t.1 ≠ x.1 then
    if htd : t.1 ≠ d.1 then
      if hxd : x.1 ≠ d.1 then
        if hl : nan ≠ done then .ok (minmaxVerified fw isMax d x t nan done htx htd hxd hl)
        else .error s!"{name}: the two labels are the same"
      else .error s!"{name}: the operands are the same register"
    else .error s!"{name}: the vector scratch register is the destination"
  else .error s!"{name}: the vector scratch register is the source"

/-- C's `fmin`/`fminf`: `%xmm{d} := fmin(%xmm{d}, %xmm{x})` (see `minmaxVerified`). -/
def fmin (fw : FloatWidth) (d x t : LegacyXmm) (nan done : Kraken.Label) :
    Except String (Verified Unit) :=
  minmax "fmin" fw false d x t nan done

/-- C's `fmax`/`fmaxf`: `%xmm{d} := fmax(%xmm{d}, %xmm{x})` (see `minmaxVerified`). -/
def fmax (fw : FloatWidth) (d x t : LegacyXmm) (nan done : Kraken.Label) :
    Except String (Verified Unit) :=
  minmax "fmax" fw true d x t nan done

end X86Asm.Builtin
