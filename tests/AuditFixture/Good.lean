/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/

/-! Positive fixture for `lake exe audit`: must pass. Uses core `@[extern]` functions. -/

namespace AuditFixture

theorem addComm' (a b : Nat) : a + b = b + a := Nat.add_comm a b

theorem classical (p : Prop) : p ∨ ¬p := Classical.em p

end AuditFixture
