/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.X64.OmniSemantics
public import Kraken.X64.Sep
public import X86Asm.Verified
public import X86Asm.Guarded
public import VerifiedAsm.Linked

/-!
# Linked fragments (x86-64)

The x86-64 instance of the core's linked fragments (`VerifiedAsm.Linked`, whose module
documentation describes them): `resolverMachine`, the `VerifiedAsm.ResolverMachine` instance at
`X86Asm.machine`, over Kraken's x86-64 `SymbolResolver`, `Executable.withResolver` and
`Directive.interp`, with Kraken's `step1_withResolver_resolver`, `step_at_withResolver` and
`Eventually.mono_of_zeroSizePrefix` as its laws, and its **resolver-independence law**
`step1_withResolver_of_free`, proved here (`Directives.interp_resolver`): a program whose
directives' semantics do not depend on the resolver steps the same linked against every
resolver. `ResolverFree machine p` holds of every directive without a `.sym` modifier; for a
concrete instruction shape (registers may be variables), each directive's case is
`fun _ _ _ => rfl`. `Linked G` is the core's `Linked` at `machine`, and `DataBlock` its data
blocks over x86-64 directives.

The x86-64 linked blocks state their memory image as `DataImage` (a data block's bytes at its
label, with the labels at `A`) and their encodability as `RipFits`/`AbsFits`.

**Encodability.** The semantics computes a displacement such as `l - .` in 64 bits, but the
instruction encodes it in 32. The linked blocks' preconditions therefore require that every
encoded reference fits *at the fragment's actual addresses* (`lv`'s, which are the unit's):
`RipFits target next` for a `%rip`-relative displacement (`target - next`, `next` the address of
the instruction's end, is a signed 32-bit value: the linker's `R_X86_64_PC32` range check), and
`AbsFits a` for an absolute address in a sign-extended 32-bit displacement (`R_X86_64_32S`).
The semantic proofs do not use these conditions. They check field ranges at the addresses `lv`
supplies; they do not establish that `lv` matches the emitted instruction sizes or that an
assembler can realise it (a `WellFormedLayout` may give one `endbr64` `0x7fffffff` bytes, as in
`tests/ChainTests.lean`). So the range guarantee is conditional: when `lv` is the layout of the
actually encoded unit, every reference the contract covers fits its relocation field.

The linked blocks here use no relocation modifiers, and their proofs step each instruction under
an arbitrary resolver (`step_at_withResolver` at index `i + k` of the unit), which works at any
position; Kraken's `kstep` steps only literal indices of a concrete program (`docs/KRAKEN.md`,
feasibility gaps 4 and 6).
-/
open Kraken (Layout WellFormedLayout Labels label! label?)
open Kraken.X64
open Std.ExtHashMap

@[expose] public section

open VerifiedAsm
namespace X86Asm

/-! ## Label addresses and memory images of data -/

/-- Label addresses as a `Labels` instance: `l` resolves to `A l`. -/
@[reducible] def labelsOf (A : Kraken.Label → Int64) : Labels := ⟨fun l => some (A l)⟩

@[simp] theorem label!_labelsOf (A : Kraken.Label → Int64) (l : Kraken.Label) :
    @label! (labelsOf A) l = A l := rfl

/-- The value of a data word's expression `e` stored at `a` (`n` bytes), with labels at `A`: `.`
is `a`. No symbol modifiers are resolved. -/
def wordValue (A : Kraken.Label → Int64) (n : Nat) (e : ConstExpr) (a : Int64) : Int64 :=
  @ConstExpr.interp! (labelsOf A) inferInstance e ⟨a, a + .ofNat n⟩

/-- The memory image of data directives `ds` placed from address `a`, labels at `A`: a byte
array holds its bytes, a word of `n` bytes the little-endian bytes of its value
(`wordValue`), labels occupy nothing, and instructions are not data (`False`). -/
def DataImage (A : Kraken.Label → Int64) : _root_.Program → Int64 → Mem 64 → Prop
  | [], _ => emp
  | .label _ :: ds, a => DataImage A ds a
  | .byteArray b :: ds, a => Eq (b.data.toList.At a.toBitVec) ⋆ DataImage A ds (a + .ofNat b.size)
  | .word n e :: ds, a =>
    Eq ((Int.toBytes n (wordValue A n e a).toInt).At a.toBitVec) ⋆ DataImage A ds (a + .ofNat n)
  | .instr _ :: _, _ => fun _ => False

/-! ## Resolver-independent code, and the x86-64 resolver machine -/

theorem Directives.interp_resolver {L : Labels} (R₁ R₂ : SymbolResolver) :
    ∀ (ds : List (Kraken.Sized _root_.Directive)),
      (∀ c ∈ ds, ∀ (L : Labels) (R₁ R₂ : SymbolResolver),
        @Directive.interp L R₁ c.directive = @Directive.interp L R₂ c.directive) →
      ∀ s pc ret, @Directives.interp L R₁ ds s pc ret = @Directives.interp L R₂ ds s pc ret
  | [], _, _, _, _ => rfl
  | c :: ds, h, s, pc, ret => by
    simp only [Directives.interp]
    rw [h c List.mem_cons_self L R₁ R₂]
    congr 1
    funext s'
    exact Directives.interp_resolver R₁ R₂ ds (fun c hc => h c (List.mem_cons_of_mem _ hc)) s' _ ret

/-- **Resolver independence.** A resolver-free program steps the same linked against every
resolver. -/
theorem step1_withResolver_of_free (R : SymbolResolver) {p : _root_.Program} [Layout p]
    (h : ∀ d ∈ p, ∀ (L : Labels) (R₁ R₂ : SymbolResolver),
      @Directive.interp L R₁ d = @Directive.interp L R₂ d) :
    step1 (p.toExecutable.withResolver R) = step1 p.toExecutable := by
  funext st post
  unfold step1 Executable.step
  dsimp only
  rw [Kraken.Executable.labels_withResolver, Kraken.Executable.directivesAtAddress_withResolver,
    Kraken.Executable.resolver_withResolver]
  rw [Directives.interp_resolver R p.toExecutable.resolver]
  intro c hc
  obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
  exact h _ (List.getElem_mem _)

/-- The keys a directive refers to, for `VerifiedAsm.AgreesOn`: the modifier and symbol of each
`sym@m` in an instruction's operands or a data word (`X86.constMods`). -/
def directiveRefs : Directive → List (SymModifier × Kraken.Label)
  | .instr i => (X86.instrConsts i).flatMap (X86.constMods ·.2)
  | .word _ e => X86.constMods e
  | _ => []

/-- The x86-64 resolver machine: Kraken's x86-64 symbol resolvers, looked up by modifier and
symbol; a linked step is the step of Kraken's `Executable.withResolver`, with Kraken's resolver
lemmas and `step1_withResolver_of_free` as its laws. -/
instance resolverMachine : ResolverMachine machine where
  Resolver := SymbolResolver
  Key := SymModifier × Kraken.Label
  lookup R k := R.symbol? k.1 k.2
  refs := directiveRefs
  resolver e := e.resolver
  stepWith R e := step1 (e.withResolver R)
  interp L R d := @Directive.interp L R d
  stepWith_resolver := step1_withResolver_resolver
  stepWith_of_free R _ _ h := step1_withResolver_of_free R h
  stepWith_at R _ _ _ _ hd _ _ h := step_at_withResolver R hd h
  stepWith_mono R _ _ _ _ hl hc hd _ _ h := Eventually.mono_of_zeroSizePrefix R hl hc hd h

/-! ## Linked fragments -/

/-- An out-of-line x86-64 data block (`VerifiedAsm.DataBlock`). -/
abbrev DataBlock := VerifiedAsm.DataBlock x86_64

/-- The block's bytes are in memory at its label (and `R` holds of the rest). -/
def DataBlock.Image (b : DataBlock) (A : Kraken.Label → Int64) : Mem 64 → Prop :=
  DataImage A b.body (A b.label)

/-- An x86-64 linked fragment (`VerifiedAsm.Linked`). Its operations (`seqWith`, `seq`,
`thenVerified`, `comap`, `weaken`, …) are the core's. -/
abbrev Linked (G : Type) := VerifiedAsm.Linked machine G

/-! ## Encodable references -/

/-- `v` is a signed 32-bit value. -/
def Fits32 (v : Int64) : Prop := -2 ^ 31 ≤ v.toInt ∧ v.toInt < 2 ^ 31

/-- A `%rip`-relative 32-bit displacement to `target`, in an instruction ending at `next`, fits:
`target - next` is a signed 32-bit value. This is the linker's `R_X86_64_PC32` range check
(`RelocKind.range`, `Fixup.value` in `X86Asm.Encode.Resolve`) for a displacement that is the
last field of its instruction (its addend is the distance from the field to the end, so
`S + A - P = target - next`). -/
def RipFits (target next : Int64) : Prop := Fits32 (target - next)

/-- An absolute address fits a sign-extended 32-bit displacement (`R_X86_64_32S`), as in
`jmp *table(,%idx,8)`. -/
def AbsFits (a : Int64) : Prop := Fits32 a

end X86Asm
