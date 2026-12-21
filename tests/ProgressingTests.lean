/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Effect
import X86Asm.Const.Zero
import VerifiedAsm.Progressing

/-!
# `Progressing` fragments on x86-64 (milestone 20, step 20.14a)

The raw-trace API (`VerifiedAsm.Effect`, `VerifiedAsm.Progressing`) over x86-64's effect machine
(`X86Asm.effectMachine`), with every premise discharged here, so that a premise no fragment can
meet does not build: `Const.zero` as a `Progressing` fragment (`Verified.toProgressing`), lifted
into every unit it is part of (`Progressing.at`), and two of them sequenced at the first stop
(`Progressing.seq`, with `Embeds.left`/`Embeds.right` and `phase_default`). The AArch64 tests are
in `tests/A64ProgressingTests.lean`.
-/
open VerifiedAsm

/-! ## x86-64 -/

namespace ProgressingTests.X86

open X86Asm X86Asm.Const X86Asm.Feasibility.ConstPool

/-- `xorps` as a `Progressing` fragment: the default stop, `inv := True`. -/
def zeroP (dst : LegacyXmm) : Progressing machine Unit :=
  (zero dst).toProgressing (zeroProg_resolverFree dst.1)

/-- Its stop is its end. -/
theorem zeroP_stop (dst : LegacyXmm) (l g st) :
    (zeroP dst).stop l g st ↔ st.pc = addrIn (zeroP dst).prog l (zeroP dst).prog.length :=
  Iff.rfl

/-- **The lift**: `zeroP` in any unit it is part of, under any resolver. -/
theorem zeroP_at (dst : LegacyXmm) (R : ResolverMachine.Resolver machine)
    {W : machine.Prog} [Kraken.WellFormedLayout W] {i : Nat}
    {lv : Kraken.WellFormedLayout (zeroP dst).prog}
    (hsub : @Sub _ _ (zeroP dst).prog lv.toLayout W _ i) :
    ProgressingAt machine R W i ((zeroP dst).pre lv ()) ((zeroP dst).inv lv ())
      ((zeroP dst).stop lv ())
      (fun s st => (zeroP dst).post lv () s st ∧ machine.Agree (zeroP dst).clobbers s st.data) :=
  (zeroP dst).at (zero dst).closed trivial hsub ()

/-- **Sequencing at the first stop**: two `xorps`, both label-closed, the second's stop its end. -/
def zeroTwice (a b : LegacyXmm) : Progressing machine Unit :=
  (zeroP a).seq (zeroP b) (fun _ => Embeds.left (zero a).closed)
    (fun _ => Embeds.right (zero b).closed) (fun _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)
    (fun l g _ st _ _ hc => Progressing.phase_default (zeroP a) (zeroP b) (zeroP_stop b) l g st hc)

/-- The sequence's first stop is the combined end, and it gives both postconditions. -/
example (a b : LegacyXmm) (l g st) :
    (zeroTwice a b).stop l g st ↔
      st.pc = addrIn (zeroP b).prog (layoutRight l) (zeroP b).prog.length :=
  Iff.rfl

end ProgressingTests.X86
