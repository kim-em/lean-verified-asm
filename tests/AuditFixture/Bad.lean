/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/

/-!
Negative fixture for `lake exe audit`: every declaration below must be reported.
This module is never imported by the library; CI asserts that auditing it fails.
-/

namespace AuditFixture

theorem usesSorry : 1 = 2 := sorry

axiom myAxiom : False

theorem usesAxiom : 1 = 2 := myAxiom.elim

def slowImpl (n : Nat) : Nat := n
@[implemented_by slowImpl] def overridden (n : Nat) : Nat := n

theorem usesOverride : overridden 0 = 0 := rfl

theorem usesNativeDecide : 10 < 20 := by native_decide

end AuditFixture
