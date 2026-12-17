/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.X64.OmniSemantics
public import X86Asm.Verified
public import VerifiedAsm.Guarded

/-!
# Guarded runs (x86-64)

The x86-64 instance of the core's guarded runs (`VerifiedAsm.Guarded`, whose module
documentation describes them): `isCall` (a `call` instruction, direct or indirect) and
`guardedMachine`, the `VerifiedAsm.GuardedMachine` instance at `X86Asm.machine`, whose step laws
are the step case of Kraken's `Eventually.mono_of_zeroSizePrefix`. The x86-64 proofs use the
core's `gstep`, `GSpec`, `GRun`, `Sub` and their lemmas at `X86Asm.machine`.

`geventually_of_interp` and `geventuallyUntil_of_interp` step one x86-64 directive of a guarded
run by its semantics (Kraken's `eventually_of_interp`, plus the guard).
-/

open Kraken (Layout WellFormedLayout Labels label?_isSome_of_mem)

@[expose] public section

open VerifiedAsm
namespace X86Asm

/-- `Program.toExecutable` resolves no symbols: its resolver is Kraken's default one, which the
lemmas stated without a resolver (`Directives.interp_mono`, …) use. -/
theorem toExecutable_resolver (p : _root_.Program) [Layout p] :
    p.toExecutable.resolver = (inferInstance : SymbolResolver) := rfl

/-- The directive is a `call` instruction (direct or indirect). -/
def isCall : Kraken.Directive Instr ConstExpr → Bool
  | .instr (.regular _ _ (.call _ _) _) => true
  | _ => false

/-- The x86-64 guarded machine: calls are `call` instructions, and the step laws are the step
case of Kraken's `Eventually.mono_of_zeroSizePrefix`. -/
instance guardedMachine : GuardedMachine machine where
  isCall := isCall
  isCall_instr d h := by
    cases d with
    | instr i => exact ⟨i, rfl⟩
    | _ => simp [isCall] at h
  step_mono {p q} _ _ hlabels hbound st P hz hstep := by
    change step1 _ _ _ at hstep ⊢
    dsimp only [step1, Executable.step] at hstep ⊢
    rw [toExecutable_resolver] at hstep ⊢
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hz,
      ← Directives.interp_mono hlabels _ fun c hc l hl => ?_]
    · exact hstep
    · obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
      exact label?_isSome_of_mem (hbound (List.mem_flatMap.mpr ⟨p[i], List.getElem_mem _, hl⟩))
  step_inert {p} _ st P hz hstep := by
    change step1 _ _ _ at hstep
    dsimp only [step1, Executable.step] at hstep
    rw [toExecutable_resolver] at hstep
    letI := p.toExecutable.labels
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hz,
        Directives.interp, Kraken.Effects.All] at hstep
    exact hstep

@[simp] theorem guardedMachine_isCall (d : Kraken.Directive Instr ConstExpr) :
    GuardedMachine.isCall (M := machine) d = isCall d := rfl

/-- **A guarded step** at index `k` of `p`: Kraken's `eventually_of_interp`, plus the guard. -/
theorem geventually_of_interp {p : _root_.Program} [l : WellFormedLayout p]
    {k : Nat} {d : _root_.Directive} (hd : p[k]? = some d) {A : MachineData → Prop}
    {post : @Post MachineState} {s : MachineData} (hA : isCall d = true → A s)
    (h : letI := p.toExecutable.labels
      (d.interp s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All post) :
    Eventually (gstep machine A p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hc : p.toExecutable.program[k]? = some {directive := d, size := l.size k} := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  letI : Labels := p.toExecutable.labels
  match hsize : l.size k with
  | 0 =>
    apply Eventually.done
    simpa [hsucc, hsize, inert_of_size_zero hd hsize, Kraken.Effects.All] using h
  | n + 1 =>
    have hz := Kraken.Program.directivesAtAddress_addrOf p hd (by omega)
    refine .step _ post ⟨fun c hc' hcall => ?_, ?_⟩ fun _ => .done _
    · have hc0 := hc'
      obtain ⟨pre, hpre, hz0⟩ := hz
      rw [hpre] at hc'
      rcases List.mem_append.mp hc' with hc' | hc'
      · exact absurd hcall (by rw [isCall_eq_false_of_size_zero p hc0 (hz0 c hc')]; decide)
      · rw [List.mem_singleton] at hc'
        subst hc'
        exact hA hcall
    · show step1 _ _ _
      unfold step1 Executable.step
      dsimp only
      rw [toExecutable_resolver]
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hz]
      simpa [Directives.interp, hsucc, hsize] using h

/-- A guarded step at index `k` of `p`, from a state where `stop` does not hold. -/
theorem geventuallyUntil_of_interp {p : _root_.Program} [l : WellFormedLayout p]
    {k : Nat} {d : _root_.Directive} (hd : p[k]? = some d) {A : MachineData → Prop}
    {stop : MachineState → Prop} {post : @Post MachineState} {s : MachineData}
    (hs : ¬ stop ⟨s, p.toExecutable.addrOf k⟩) (hA : isCall d = true → A s)
    (h : letI := p.toExecutable.labels
      (d.interp s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All post) :
    Eventually (gstepUntil machine A p.toExecutable stop) post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hc : p.toExecutable.program[k]? = some {directive := d, size := l.size k} := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  letI : Labels := p.toExecutable.labels
  match hsize : l.size k with
  | 0 =>
    apply Eventually.done
    simpa [hsucc, hsize, inert_of_size_zero hd hsize, Kraken.Effects.All] using h
  | n + 1 =>
    have hz := Kraken.Program.directivesAtAddress_addrOf p hd (by omega)
    refine .step _ post ⟨hs, fun c hc' hcall => ?_, ?_⟩ fun _ => .done _
    · have hc0 := hc'
      obtain ⟨pre, hpre, hz0⟩ := hz
      rw [hpre] at hc'
      rcases List.mem_append.mp hc' with hc' | hc'
      · exact absurd hcall (by rw [isCall_eq_false_of_size_zero p hc0 (hz0 c hc')]; decide)
      · rw [List.mem_singleton] at hc'
        subst hc'
        exact hA hcall
    · show step1 _ _ _
      unfold step1 Executable.step
      dsimp only
      rw [toExecutable_resolver]
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hz]
      simpa [Directives.interp, hsucc, hsize] using h

end X86Asm
