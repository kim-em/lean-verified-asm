/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Linked
public import VerifiedAsm.Effect

/-!
# The AArch64 effect machine

`VerifiedAsm.EffectMachine` for `AArch64Asm.machine`: a step's effect tree is Kraken's
`Executable.step e st .done`, so `step1 e st P` is its `All P` by definition. The laws are the
effect-level forms of the resolver machine's:

* **L1** (`eff_mono`): Kraken's `Directives.interp_directivesAtAddress_of_zeroSizePrefix` and
  `Directives.interp_mono`, as in `Eventually.mono_of_zeroSizePrefix`;
* **L2** (`eff_inert`): the same zero-size-prefix lemma, down to `[]`, whose interpretation is
  `.done`;
* **L3** (`eff_at_withResolver`): `Program.directivesAtAddress_addrOf` and `addrOf_succ`, as in
  `eventually_of_interp`;
* **L4** (`eff_withResolver_of_free`): `Directives.interp_resolver`, as in
  `step1_withResolver_of_free`.
-/

open Kraken (Layout WellFormedLayout Labels)
open Kraken.AArch64

@[expose] public section

namespace AArch64Asm

open VerifiedAsm

/-- The effect tree of one step. -/
abbrev effOf (e : Executable) (st : MachineState) : Effects := Executable.step e st .done

/-- The step of `e` linked against `R`, unfolded. -/
theorem effOf_withResolver (e : Executable) (R : SymbolResolver) (st : MachineState) :
    effOf (Executable.withResolver e R) st =
      @Directives.interp e.labels R (e.directivesAtAddress st.pc) st.data st.pc
        (fun pc s => .done ⟨s, pc⟩) := by
  unfold effOf Executable.step
  dsimp only
  rw [Executable.labels_withResolver, Executable.directivesAtAddress_withResolver,
    Executable.resolver_withResolver]

theorem effOf_mono (R : SymbolResolver) {p q : Kraken.AArch64.Program} [Layout p] [Layout q]
    (hlabels : p.toExecutable.labels ⊆ q.toExecutable.labels)
    (hbound : p.flatMap Directive.usedLabels ⊆ Kraken.Program.labels p) (st : MachineState)
    (hd : Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress st.pc)
      (p.toExecutable.directivesAtAddress st.pc)) :
    effOf (Executable.withResolver q.toExecutable R) st =
      effOf (Executable.withResolver p.toExecutable R) st := by
  rw [effOf_withResolver, effOf_withResolver, Directives.interp_directivesAtAddress_of_zeroSizePrefix hd]
  refine (Directives.interp_mono hlabels _ (fun c hc l hl => ?_) _ _ _).symm
  obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
  exact Kraken.label?_isSome_of_mem (hbound (List.mem_flatMap.mpr ⟨p[i], List.getElem_mem _, hl⟩))

theorem effOf_inert (R : SymbolResolver) {p : Kraken.AArch64.Program} [Layout p] (st : MachineState)
    (h : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress st.pc) []) :
    effOf (Executable.withResolver p.toExecutable R) st = .done st := by
  rw [effOf_withResolver]
  letI := p.toExecutable.labels
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix h, Directives.interp]

theorem effOf_at_withResolver (R : SymbolResolver) {p : Kraken.AArch64.Program} [l : WellFormedLayout p] {k : Nat}
    {d : Directive} (hd : p[k]? = some d) (hpos : 0 < l.size k) (s : MachineData) :
    effOf (Executable.withResolver p.toExecutable R) ⟨s, p.toExecutable.addrOf k⟩ =
      @Directive.interp p.toExecutable.labels R d s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩) := by
  have hc : p.toExecutable.program[k]? = some {directive := d, size := l.size k} := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  rw [effOf_withResolver]
  letI := p.toExecutable.labels
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Program.directivesAtAddress_addrOf p hd hpos)]
  simp [Directives.interp, hsucc]

theorem effOf_withResolver_of_free (R : SymbolResolver) (p : Kraken.AArch64.Program) [Layout p]
    (h : ResolverFree machine p) :
    effOf (Executable.withResolver p.toExecutable R) = effOf p.toExecutable := by
  funext st
  rw [effOf_withResolver]
  unfold effOf Executable.step
  dsimp only
  rw [Directives.interp_resolver R (Executable.resolver p.toExecutable)]
  intro c hc
  obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
  exact h _ (List.getElem_mem _)

/-- The AArch64 effect machine: Kraken's `Executable.step` with `.done` as the continuation. -/
instance effectMachine : EffectMachine machine where
  eff := effOf
  step_eq _ _ _ := Iff.rfl
  eff_mono R _ _ _ _ hl hc st hd := effOf_mono R hl hc st hd
  eff_inert R _ _ st h := effOf_inert R st h
  eff_at_withResolver R _ _ _ _ hd hpos s := effOf_at_withResolver R hd hpos s
  eff_withResolver_of_free R p _ h := effOf_withResolver_of_free R p h

end AArch64Asm
