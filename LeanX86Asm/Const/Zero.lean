/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Const.LoadFloat
public import LeanX86Asm.Builtin.Float

/-!
# `Const.zero`: +0.0 by `xorps`

`xorps %xmm{dst}, %xmm{dst}` clears bits 127:0 of `%xmm{dst}`, which loads +0.0 as a `float`
and as a `double`, without the constant pool, a scratch register or memory. Bits 511:128 of
`%zmm{dst}` are unchanged (legacy SSE), and so are the flags (`xorps` does not affect them,
unlike `xorl %eax, %eax`).

**Contract** (`zero_spec`): for every legacy `%xmm` register, `%zmm{dst}` becomes `zeroed old`
(bits 127:0 cleared); that is `FloatConst.Loaded` for `f32 0` and for `f64 0` (`zero_loaded`),
the contract `Const.loadFloat` has for a pool load of the same constant. Only `dst` changes. The
fragment is closed and does not depend on the symbol resolver, so a `Linked` view is the
`Verified.toLinked` of `zero`.

`isPosZero c`: whether `c` is +0.0 (all bits clear), the case to load with `zero` rather than
from the pool. -0.0 (`0x80000000`, `0x8000000000000000`) is not.
-/

open Kraken (WellFormedLayout)
open LeanX86Asm.Feasibility.ConstPool (LegacyXmm get512_set512_ne get512_set512_self)

@[expose] public section

namespace LeanX86Asm.Const

/-- `xorps %xmm{r}, %xmm{r}`. -/
def zeroProg (r : RegMm) : _root_.Program :=
  [Builtin.sse (.xorps (.avx (.xmm r)) (.avx (.xmm r)))]

/-- `old` with bits 127:0 cleared. -/
def zeroed (old : BitVec 512) : BitVec 512 := old.replaceLow (0 : BitVec 128)

/-- Whether `c` is +0.0. -/
def isPosZero : FloatConst → Bool
  | .f32 b => b == 0
  | .f64 b => b == 0

theorem zero_spec (r : RegMm) [WellFormedLayout (zeroProg r)] :
    FragmentSpec (zeroProg r) (fun _ => True)
      (fun s s' => (s'.zmms.get512 r = zeroed (s.zmms.get512 r) ∧ s'.dmem = s.dmem) ∧
        ({ vecs := [r] } : Clobbers).Agree s s') := by
  intro s _
  change Eventually (step1 (zeroProg r).toExecutable) _ ⟨s, (zeroProg r).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine Step.xorps rfl (.done _ ⟨rfl, ⟨?_, rfl⟩, fun _ _ => rfl, fun v hv => ?_,
    fun _ => rfl, fun _ => rfl, rfl, rfl⟩)
  · simp only [get512_set512_self, BitVec.xor_self]
    rfl
  · exact get512_set512_ne _ _ (by simpa using hv)

/-- **+0.0 by `xorps`**: `%xmm{dst}` holds +0.0 as a `float` and as a `double`. -/
def zero (dst : LegacyXmm) : Verified Unit where
  prog := zeroProg dst.1
  clobbers := { vecs := [dst.1] }
  pre _ _ _ := True
  post _ _ s s' := s'.zmms.get512 dst.1 = zeroed (s.zmms.get512 dst.1) ∧ s'.dmem = s.dmem
  closed := Builtin.closed_of_nil rfl
  spec l _ := @zero_spec dst.1 l

/-- `zero`'s result is what loading +0.0 from the pool gives, at either width. -/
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

end LeanX86Asm.Const
