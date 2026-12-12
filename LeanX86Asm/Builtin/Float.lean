/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Builtin.Spec
public import LeanX86Asm.Feasibility.ConstPool

/-!
# `fabs` and `fneg`

The sign-bit builtins on the `float` (`f32`) or `double` (`f64`) in the low lane of
`%xmm{dst}`, by a bitwise operation with a mask. The mask is built in a general-purpose scratch
register `tmp` and moved to a vector scratch register `scr`, so the fragment needs no memory
and no labels (it is a closed `Verified` fragment), and changes no flags:

    fabs f32:  movl $0x7fffffff, %tmp32;           movd %tmp32, %scr; andps %scr, %dst
    fneg f32:  movl $-0x80000000, %tmp32;          movd %tmp32, %scr; xorps %scr, %dst
    fabs f64:  movq $-129, %tmp;  bswapq %tmp;     movq %tmp, %scr;   andpd %scr, %dst
    fneg f64:  movl $0x80, %tmp32; bswapq %tmp;    movq %tmp, %scr;   xorpd %scr, %dst

The 64-bit masks are the byte swaps of sign-extended 32-bit immediates (`-129` is
`0xffffffffffffff7f`, whose byte swap is `0x7fffffffffffffff`; `0x80` swaps to
`0x8000000000000000`), so no 10-byte `movabs` is needed and the immediates are in every
assembler's range. `movd`/`movq` into `%scr` clear bits 127:32 or 127:64 of `%scr`, so the
128-bit mask is the scalar mask zero-extended.

**Contracts** (`fabs_spec`, `fneg_spec`), for both widths and all registers with `scr ≠ dst`:

* `fabs`: bits 127:0 of `%xmm{dst}` become `x &&& absMask` (`0x7fffffff` or
  `0x7fffffffffffffff`, zero-extended): the low lane loses its sign bit and the rest of bits
  127:0 is cleared, as with GCC's `andps`/`andpd` of a 16-byte pool mask;
* `fneg`: bits 127:0 become `x ^^^ signMask` (`0x80000000` or `0x8000000000000000`): the low
  lane's sign bit flips and the rest of bits 127:0 is unchanged;
* bits 511:128 of `%zmm{dst}` are unchanged (legacy SSE encodings);
* only `tmp`, `scr` and `dst` change (`floatClobbers`); the flags, DF, the segment bases and
  memory do not.

These are bit operations, so they are exact on every input, NaNs included: `fabs` of a NaN is
the NaN with its sign cleared, `fneg` flips the sign of a NaN, of an infinity and of a zero.

`fabs`/`fneg` (the `Except` constructors) check that `tmp` is not `%rsp` and `scr ≠ dst`;
`dst`/`scr` are `%xmm0`–`%xmm15` (`LegacyXmm`).
-/

open Kraken (WellFormedLayout)
open LeanX86Asm.Feasibility.ConstPool (LegacyXmm)

@[expose] public section

namespace LeanX86Asm.Builtin

open Regs

/-- The precision of a scalar: `float` or `double`. -/
inductive FloatWidth where
  | f32 | f64
  deriving DecidableEq, Repr, Inhabited

namespace FloatWidth

/-- The sign bit of the low lane, as a 128-bit mask. -/
def signMask : FloatWidth → BitVec 128
  | .f32 => 0x80000000
  | .f64 => 0x8000000000000000

/-- Every bit of the low lane but the sign, as a 128-bit mask. -/
def absMask : FloatWidth → BitVec 128
  | .f32 => 0x7fffffff
  | .f64 => 0x7fffffffffffffff

def all : List FloatWidth := [.f32, .f64]

end FloatWidth

/-- `%xmm{r}` as a legacy SSE operand. -/
abbrev xmmOp (r : RegMm) : AvxRegOrMem .W128 := .avx (.xmm r)

/-- A legacy SSE instruction at 64-bit address size. -/
def sse (o : AvxOperation .W128) : _root_.Directive := .instr (.avx .W64 .W128 o)

/-- The mask into `%tmp`, then into `%xmm{scr}` (see the module documentation). -/
def maskProg (fw : FloatWidth) (neg : Bool) (tmp : Reg64) (scr : RegMm) : _root_.Program :=
  match fw, neg with
  | .f32, false =>
    [op .W32 (.mov (.reg (.low tmp .W32)) (.imm (.int64 0x7fffffff))),
     sse (.movIn .W32 (.xmm scr) (.reg (.low tmp .W32)))]
  | .f32, true =>
    [op .W32 (.mov (.reg (.low tmp .W32)) (.imm (.int64 (-0x80000000)))),
     sse (.movIn .W32 (.xmm scr) (.reg (.low tmp .W32)))]
  | .f64, false =>
    [op .W64 (.mov (.reg (.low tmp .W64)) (.imm (.int64 (-129)))),
     op .W64 (.bswap (.low tmp .W64)),
     sse (.movIn .W64 (.xmm scr) (.reg (.low tmp .W64)))]
  | .f64, true =>
    [op .W32 (.mov (.reg (.low tmp .W32)) (.imm (.int64 0x80))),
     op .W64 (.bswap (.low tmp .W64)),
     sse (.movIn .W64 (.xmm scr) (.reg (.low tmp .W64)))]

/-- `fabs`: the mask, then `andps`/`andpd %scr, %dst`. -/
def fabsProg (fw : FloatWidth) (dst : RegMm) (tmp : Reg64) (scr : RegMm) : _root_.Program :=
  maskProg fw false tmp scr ++
    [match fw with
     | .f32 => sse (.andps (.avx (.xmm dst)) (xmmOp scr))
     | .f64 => sse (.andpd (.avx (.xmm dst)) (xmmOp scr))]

/-- `fneg`: the mask, then `xorps`/`xorpd %scr, %dst`. -/
def fnegProg (fw : FloatWidth) (dst : RegMm) (tmp : Reg64) (scr : RegMm) : _root_.Program :=
  maskProg fw true tmp scr ++
    [match fw with
     | .f32 => sse (.xorps (.avx (.xmm dst)) (xmmOp scr))
     | .f64 => sse (.xorpd (.avx (.xmm dst)) (xmmOp scr))]

/-- What `fabs`/`fneg` change: `tmp`, `scr` and `dst`. -/
def floatClobbers (dst : RegMm) (tmp : Reg64) (scr : RegMm) : Clobbers :=
  { gprs := [tmp], vecs := [scr, dst] }

/-- The 512-bit value `fabs` leaves in `%zmm{dst}`. -/
def absValue (fw : FloatWidth) (old : BitVec 512) : BitVec 512 :=
  old.replaceLow (old.setWidth 128 &&& fw.absMask)

/-- The 512-bit value `fneg` leaves in `%zmm{dst}`. -/
def negValue (fw : FloatWidth) (old : BitVec 512) : BitVec 512 :=
  old.replaceLow (old.setWidth 128 ^^^ fw.signMask)

theorem setWidth_replaceLow (o : BitVec 512) (v : BitVec 128) :
    (o.replaceLow v).setWidth 128 = v := by
  rw [Feasibility.ConstPool.replaceLow_512 _ _ rfl]
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  rw [BitVec.getLsbD_append]
  simp [hi, show i < 512 by omega]

theorem not_mem_pairMm {r a b : RegMm} (h : r ∉ [a, b]) : r ≠ a ∧ r ≠ b := by
  simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using h

/-- The end of a run of `fabs`/`fneg`: from the state the steps reach, with the mask's 128 bits
`m` in `scr` and the final operation `f` done on `dst`, the postcondition holds. -/
theorem float_spec_of {p : _root_.Program} [WellFormedLayout p] (dst scr : RegMm) (tmp : Reg64)
    (f : BitVec 128 → BitVec 128 → BitVec 128) (m : BitVec 128)
    (s : MachineData) (k : Nat) (t : Reg64s → Reg64s)
    (ht : ∀ r, r ≠ tmp → (t s.regs).get64 r = s.regs.get64 r)
    (hrun : ∀ post, Eventually (step1 p.toExecutable) post
      ⟨{ s with
          regs := t s.regs
          zmms := (s.zmms.set512 scr ((s.zmms.get512 scr).replaceLow m)).set512 dst
            ((s.zmms.get512 dst).replaceLow (f ((s.zmms.get512 dst).setWidth 128) m)) },
        p.toExecutable.addrOf k⟩ →
      Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf 0⟩) :
    Eventually (step1 p.toExecutable)
      (fun st => st.pc = p.toExecutable.addrOf k ∧
        ((st.data.zmms.get512 dst = (s.zmms.get512 dst).replaceLow
            (f ((s.zmms.get512 dst).setWidth 128) m) ∧ st.data.dmem = s.dmem) ∧
          (floatClobbers dst tmp scr).Agree s st.data))
      ⟨s, p.toExecutable.addrOf 0⟩ := by
  refine hrun _ (.done _ ⟨rfl, ⟨get512_set512_self .., rfl⟩, fun r hr => ?_, fun v hv => ?_,
    fun _ => rfl, fun _ => rfl, rfl, rfl⟩)
  · exact ht r (by simpa [floatClobbers] using hr)
  · obtain ⟨h1, h2⟩ := not_mem_pairMm (by simpa [floatClobbers] using hv)
    simp only [get512_set512_ne _ _ h2, get512_set512_ne _ _ h1]

/-! ## The contracts -/

theorem fabs_spec (fw : FloatWidth) (dst : RegMm) (tmp : Reg64) (scr : RegMm) (h : scr ≠ dst)
    [WellFormedLayout (fabsProg fw dst tmp scr)] :
    FragmentSpec (fabsProg fw dst tmp scr) (fun _ => True)
      (fun s s' => (s'.zmms.get512 dst = absValue fw (s.zmms.get512 dst) ∧ s'.dmem = s.dmem) ∧
        (floatClobbers dst tmp scr).Agree s s') := by
  intro s _
  change Eventually (step1 (fabsProg fw dst tmp scr).toExecutable) _
    ⟨s, (fabsProg fw dst tmp scr).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  cases fw with
  | f32 =>
    refine float_spec_of (p := fabsProg _ dst tmp scr) dst scr tmp (· &&& ·)
      (FloatWidth.absMask .f32) s 3
      (fun g => g.set64 tmp (((0x7fffffff : Int64).toBitVec.setWidth 32).zeroExtend 64))
      (fun r hr => get64_set64_ne _ _ hr) (fun post hp => ?_)
    refine Step.movImm32 rfl ?_
    refine Step.movIn rfl ?_
    refine Step.andps rfl ?_
    simp only [get64_set64_self, get512_set512_self, get512_set512_ne _ _ h.symm,
      setWidth_replaceLow]
    exact hp
  | f64 =>
    refine float_spec_of (p := fabsProg _ dst tmp scr) dst scr tmp (· &&& ·)
      (FloatWidth.absMask .f64) s 4
      (fun g => (g.set64 tmp (-129 : Int64).toBitVec).set64 tmp
        (byteSwap .w64 (-129 : Int64).toBitVec))
      (fun r hr => by simp only [get64_set64_ne _ _ hr]) (fun post hp => ?_)
    refine Step.movImm64 rfl ?_
    refine Step.bswap64 rfl ?_
    refine Step.movIn rfl ?_
    refine Step.andpd rfl ?_
    simp only [get64_set64_self, get512_set512_self, get512_set512_ne _ _ h.symm,
      setWidth_replaceLow]
    exact hp

theorem fneg_spec (fw : FloatWidth) (dst : RegMm) (tmp : Reg64) (scr : RegMm) (h : scr ≠ dst)
    [WellFormedLayout (fnegProg fw dst tmp scr)] :
    FragmentSpec (fnegProg fw dst tmp scr) (fun _ => True)
      (fun s s' => (s'.zmms.get512 dst = negValue fw (s.zmms.get512 dst) ∧ s'.dmem = s.dmem) ∧
        (floatClobbers dst tmp scr).Agree s s') := by
  intro s _
  change Eventually (step1 (fnegProg fw dst tmp scr).toExecutable) _
    ⟨s, (fnegProg fw dst tmp scr).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  cases fw with
  | f32 =>
    refine float_spec_of (p := fnegProg _ dst tmp scr) dst scr tmp (· ^^^ ·)
      (FloatWidth.signMask .f32) s 3
      (fun g => g.set64 tmp (((-0x80000000 : Int64).toBitVec.setWidth 32).zeroExtend 64))
      (fun r hr => get64_set64_ne _ _ hr) (fun post hp => ?_)
    refine Step.movImm32 rfl ?_
    refine Step.movIn rfl ?_
    refine Step.xorps rfl ?_
    simp only [get64_set64_self, get512_set512_self, get512_set512_ne _ _ h.symm,
      setWidth_replaceLow]
    exact hp
  | f64 =>
    refine float_spec_of (p := fnegProg _ dst tmp scr) dst scr tmp (· ^^^ ·)
      (FloatWidth.signMask .f64) s 4
      (fun g => (g.set64 tmp (((0x80 : Int64).toBitVec.setWidth 32).zeroExtend 64)).set64 tmp
        (byteSwap .w64 (((0x80 : Int64).toBitVec.setWidth 32).zeroExtend 64)))
      (fun r hr => by simp only [get64_set64_ne _ _ hr]) (fun post hp => ?_)
    refine Step.movImm32 rfl ?_
    refine Step.bswap64 rfl ?_
    refine Step.movIn rfl ?_
    refine Step.xorpd rfl ?_
    simp only [get64_set64_self, get512_set512_self, get512_set512_ne _ _ h.symm,
      setWidth_replaceLow]
    exact hp

/-! ## The low lane

What the results mean for the scalar: the low 32 (`f32`) or 64 (`f64`) bits. -/

/-- The number of bits of the low lane. -/
abbrev FloatWidth.bits : FloatWidth → Nat
  | .f32 => 32
  | .f64 => 64

theorem extract_replaceLow (o : BitVec 512) (v : BitVec 128) (n : Nat) (hn : n ≤ 128) :
    (o.replaceLow v).extractLsb' 0 n = v.extractLsb' 0 n := by
  rw [Feasibility.ConstPool.replaceLow_512 _ _ rfl]
  ext i hi
  simp only [BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_setWidth]
  rw [BitVec.getLsbD_append]
  simp [show i < 128 by omega, show i < 512 by omega]

/-- The sign bit of the lane. -/
def FloatWidth.laneSign : (fw : FloatWidth) → BitVec fw.bits
  | .f32 => 0x80000000
  | .f64 => 0x8000000000000000

theorem lane_of (o : BitVec 512) (v : BitVec 128) (n : Nat) (m : BitVec n) (hn : n ≤ 128)
    (f : Bool → Bool → Bool) (g : BitVec 128 → BitVec 128 → BitVec 128)
    (hg : ∀ a b i, (g a b).getLsbD i = f (a.getLsbD i) (b.getLsbD i))
    (hm : v = m.zeroExtend 128) (gn : BitVec n → BitVec n → BitVec n)
    (hgn : ∀ a b i, (gn a b).getLsbD i = f (a.getLsbD i) (b.getLsbD i)) :
    (o.replaceLow (g (o.setWidth 128) v)).extractLsb' 0 n = gn (o.extractLsb' 0 n) m := by
  rw [extract_replaceLow _ _ _ hn, hm]
  ext i hi
  simp only [Nat.zero_add, ← BitVec.getLsbD_eq_getElem, hg, hgn, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  simp [hi, show i < 128 by omega, show i < 512 by omega]

/-- **`fabs` clears the sign bit of the low lane** and keeps its other bits (C's `fabs`/`fabsf`
on the bit pattern). -/
theorem absValue_lane (fw : FloatWidth) (o : BitVec 512) :
    (absValue fw o).extractLsb' 0 fw.bits = o.extractLsb' 0 fw.bits &&& ~~~fw.laneSign := by
  cases fw <;>
    exact lane_of o _ _ _ (by decide) (· && ·) (· &&& ·) (fun _ _ _ => BitVec.getLsbD_and ..)
      (by decide) (· &&& ·) (fun _ _ _ => BitVec.getLsbD_and ..)

/-- **`fneg` flips the sign bit of the low lane** and keeps its other bits (C's unary `-`). -/
theorem negValue_lane (fw : FloatWidth) (o : BitVec 512) :
    (negValue fw o).extractLsb' 0 fw.bits = o.extractLsb' 0 fw.bits ^^^ fw.laneSign := by
  cases fw <;>
    exact lane_of o _ _ _ (by decide) (xor · ·) (· ^^^ ·) (fun _ _ _ => BitVec.getLsbD_xor ..)
      (by decide) (· ^^^ ·) (fun _ _ _ => BitVec.getLsbD_xor ..)

/-- Both keep bits 511:128 of `%zmm{dst}`. -/
theorem absValue_hi (fw : FloatWidth) (o : BitVec 512) :
    (absValue fw o).extractLsb' 128 384 = o.extractLsb' 128 384 :=
  Feasibility.ConstPool.replaceLow_hi o _

theorem negValue_hi (fw : FloatWidth) (o : BitVec 512) :
    (negValue fw o).extractLsb' 128 384 = o.extractLsb' 128 384 :=
  Feasibility.ConstPool.replaceLow_hi o _

/-- **`fabs`** of the `float` or `double` in `%xmm{dst}`, with scratch registers `tmp` and
`scr ≠ dst`. -/
def fabsVerified (fw : FloatWidth) (dst : LegacyXmm) (tmp : Reg64) (scr : LegacyXmm)
    (h : scr.1 ≠ dst.1) : Verified Unit where
  prog := fabsProg fw dst.1 tmp scr.1
  clobbers := floatClobbers dst.1 tmp scr.1
  pre _ _ _ := True
  post _ _ s s' := s'.zmms.get512 dst.1 = absValue fw (s.zmms.get512 dst.1) ∧ s'.dmem = s.dmem
  closed := closed_of_nil (by cases fw <;> rfl)
  spec l _ := @fabs_spec fw dst.1 tmp scr.1 h l

/-- **`fneg`** of the `float` or `double` in `%xmm{dst}`, with scratch registers `tmp` and
`scr ≠ dst`. -/
def fnegVerified (fw : FloatWidth) (dst : LegacyXmm) (tmp : Reg64) (scr : LegacyXmm)
    (h : scr.1 ≠ dst.1) : Verified Unit where
  prog := fnegProg fw dst.1 tmp scr.1
  clobbers := floatClobbers dst.1 tmp scr.1
  pre _ _ _ := True
  post _ _ s s' := s'.zmms.get512 dst.1 = negValue fw (s.zmms.get512 dst.1) ∧ s'.dmem = s.dmem
  closed := closed_of_nil (by cases fw <;> rfl)
  spec l _ := @fneg_spec fw dst.1 tmp scr.1 h l

/-- `fabs`, checking the scratch registers: `tmp` must not be `%rsp`, `scr` must differ from
`dst`. -/
def fabs (fw : FloatWidth) (dst : LegacyXmm) (tmp : Reg64) (scr : LegacyXmm) :
    Except String (Verified Unit) :=
  if tmp = .rsp then .error "fabs: the scratch register is %rsp"
  else if h : scr.1 ≠ dst.1 then .ok (fabsVerified fw dst tmp scr h)
  else .error "fabs: the vector scratch register is the destination"

/-- `fneg`, checking the scratch registers as `fabs` does. -/
def fneg (fw : FloatWidth) (dst : LegacyXmm) (tmp : Reg64) (scr : LegacyXmm) :
    Except String (Verified Unit) :=
  if tmp = .rsp then .error "fneg: the scratch register is %rsp"
  else if h : scr.1 ≠ dst.1 then .ok (fnegVerified fw dst tmp scr h)
  else .error "fneg: the vector scratch register is the destination"

end LeanX86Asm.Builtin
