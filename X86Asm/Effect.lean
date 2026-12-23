/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Linked
public import VerifiedAsm.Effect

/-!
# The x86-64 effect machine

`VerifiedAsm.EffectMachine` for `X86Asm.machine`: the effect tree of a step linked against `R`
is Kraken's `Executable.step (e.withResolver R) st .done`, so the linked step
`step1 (e.withResolver R) st P` is its `All P` by definition. The laws are the
effect-level forms of the resolver machine's:

* **L1** (`eff_mono`): Kraken's `Directives.interp_directivesAtAddress_of_zeroSizePrefix` and
  `Directives.interp_mono`, as in `Eventually.mono_of_zeroSizePrefix`;
* **L2** (`eff_inert`): the same zero-size-prefix lemma, down to `[]`, whose interpretation is
  `.done`;
* **L3** (`eff_at`): `Program.directivesAtAddress_addrOf` and `addrOf_succ`, as in
  `eventually_of_interp`;
* **L4** (`eff_of_free`): `Directives.interp_resolver`, as in
  `step1_withResolver_of_free`.
-/

open Kraken (Layout WellFormedLayout Labels)
open Kraken.X64

@[expose] public section

namespace X86Asm

open VerifiedAsm

/-- The effect tree of one step. -/
abbrev effOf (e : Executable) (st : MachineState) : Effects := Executable.step e st .done

/-- The step of `e` linked against `R`, unfolded. -/
theorem effOf_withResolver (e : Executable) (R : SymbolResolver) (st : MachineState) :
    effOf (e.withResolver R) st =
      @Directives.interp e.labels R (e.directivesAtAddress st.pc) st.data st.pc
        (fun pc s => .done ⟨s, pc⟩) := by
  unfold effOf Executable.step
  dsimp only
  rw [Kraken.Executable.labels_withResolver, Kraken.Executable.directivesAtAddress_withResolver,
    Kraken.Executable.resolver_withResolver]

theorem effOf_mono (R : SymbolResolver) {p q : _root_.Program} [Layout p] [Layout q]
    (hlabels : p.toExecutable.labels ⊆ q.toExecutable.labels)
    (hbound : p.flatMap _root_.Directive.usedLabels ⊆ Kraken.Program.labels p) (st : MachineState)
    (hd : Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress st.pc)
      (p.toExecutable.directivesAtAddress st.pc)) :
    effOf (q.toExecutable.withResolver R) st =
      effOf (p.toExecutable.withResolver R) st := by
  rw [effOf_withResolver, effOf_withResolver, Directives.interp_directivesAtAddress_of_zeroSizePrefix hd]
  refine (Directives.interp_mono hlabels _ (fun c hc l hl => ?_) _ _ _).symm
  obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
  exact Kraken.label?_isSome_of_mem (hbound (List.mem_flatMap.mpr ⟨p[i], List.getElem_mem _, hl⟩))

theorem effOf_inert (R : SymbolResolver) {p : _root_.Program} [Layout p] (st : MachineState)
    (h : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress st.pc) []) :
    effOf (p.toExecutable.withResolver R) st = .done st := by
  rw [effOf_withResolver]
  letI := p.toExecutable.labels
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix h, Directives.interp]

theorem effOf_at_withResolver (R : SymbolResolver) {p : _root_.Program} [l : WellFormedLayout p] {k : Nat}
    {d : _root_.Directive} (hd : p[k]? = some d) (hpos : 0 < l.size k) (s : MachineData) :
    effOf (p.toExecutable.withResolver R) ⟨s, p.toExecutable.addrOf k⟩ =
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

theorem effOf_withResolver_of_free (R : SymbolResolver) (p : _root_.Program) [Layout p]
    (h : ResolverFree machine p) :
    effOf (p.toExecutable.withResolver R) = effOf p.toExecutable := by
  funext st
  rw [effOf_withResolver]
  unfold effOf Executable.step
  dsimp only
  rw [Directives.interp_resolver R p.toExecutable.resolver]
  intro c hc
  obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
  exact h _ (List.getElem_mem _)

/-- The x86-64 effect machine: Kraken's `Executable.step` with `.done` as the continuation. -/
instance effectMachine : EffectMachine machine where
  eff R e := effOf (e.withResolver R)
  step_eq _ _ _ _ := Iff.rfl
  eff_mono R _ _ _ _ hl hc st hd := effOf_mono R hl hc st hd
  eff_inert R _ _ st h := effOf_inert R st h
  eff_at R _ _ _ _ hd hpos s := effOf_at_withResolver R hd hpos s
  eff_of_free R p _ h :=
    (effOf_withResolver_of_free R p h).trans (effOf_withResolver_of_free _ p h).symm

end X86Asm
