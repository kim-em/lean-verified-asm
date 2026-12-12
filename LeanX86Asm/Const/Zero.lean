/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Const.Pool
public import LeanX86Asm.Linked
public import LeanX86Asm.Builtin.Float

/-!
# `Const.zero`: +0.0 by `xorps`

`xorps %xmm{dst}, %xmm{dst}` clears bits 127:0 of `%xmm{dst}`, which loads +0.0 as a `float`
and as a `double`, without the constant pool, a scratch register or memory. Bits 511:128 of
`%zmm{dst}` are unchanged (legacy SSE), and so are the flags (`xorps` does not affect them,
unlike `xorl %eax, %eax`).

**Contract** (`zero_spec`): for every legacy `%xmm` register, `%zmm{dst}` becomes `zeroed old`
(bits 127:0 cleared). Only `dst` changes. The fragment is closed and does not depend on the
symbol resolver (`zeroProg_resolverFree`), so it runs linked against every resolver at every
position of every unit (`zeroLinked`, `Verified.toLinked`). `Const.loadFloat`
(`LeanX86Asm.Const.LoadFloat`) emits it for +0.0, where `zeroed` is `FloatConst.Loaded`
(`zero_loaded`).

`isPosZero c`: whether `c` is +0.0 (all bits clear). -0.0 (`0x80000000`, `0x8000000000000000`)
is not, and is loaded from the pool.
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

/-- `xorps` does not depend on the symbol resolver. -/
theorem zeroProg_resolverFree (r : RegMm) : ResolverFree (zeroProg r) := by
  intro d hd L R₁ R₂
  simp only [zeroProg, List.mem_cons, List.mem_nil_iff, or_false] at hd
  subst hd
  rfl

/-- `zero` as a linked fragment: no externals, the same contract at the layout the unit induces,
linked against every resolver. -/
def zeroLinked (dst : LegacyXmm) : Linked Unit :=
  (zero dst).toLinked (zeroProg_resolverFree dst.1)

end LeanX86Asm.Const
