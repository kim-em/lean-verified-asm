/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.AArch64.OmniSemantics
public import AArch64Asm.Clobbers
public import VerifiedAsm.Linked

/-!
# Linked fragments (AArch64)

The AArch64 instance of the core's linked fragments (`VerifiedAsm.Linked`, whose module
documentation describes them): `resolverMachine`, the `VerifiedAsm.ResolverMachine` instance at
`AArch64Asm.machine`, over Kraken's AArch64 `SymbolResolver`, `Executable.withResolver` and
`Directive.interp`, with Kraken's `step1_withResolver_resolver`, `step_at_withResolver` and
`Eventually.mono_of_zeroSizePrefix` as its laws.

**Resolver independence**, proved here with no change to Kraken, as x86-64's is
(`X86Asm.step1_withResolver_of_free`):

1. `ResolverFree machine p`, the directive-level property: every directive of `p` has the same
   semantics under every two resolvers;
2. `Directives.interp_resolver`: then so do the sized directives a step runs, by induction;
3. `step1_withResolver_of_free`: so `p` steps the same linked against every resolver, by
   unfolding `step1`/`Executable.step` and rewriting with Kraken's `withResolver` lemmas (the
   labels, `directivesAtAddress` and the resolver of `Executable.withResolver e R`), then 2.

Kraken's `step1_withResolver_resolver` is not enough for this: it only reinstalls an
executable's own resolver.

**A decidable check.** `resolverFreeB p` is the syntactic check that no directive of `p` has a
relocation modifier (`ConstExpr.sym`, `:got:` and the TLS operators) in any operand, and
`resolverFree_of_resolverFreeB` proves that it implies `ResolverFree machine p`: the semantics
reads the resolver only through `ConstExpr.interp!` of a `.sym` (`symbol!`), so every operand
evaluation of a directive without one is the same under every resolver
(`Operation.interp_resolver`, which follows Kraken's `Operation.interp_mono`).
-/

open Kraken (Layout WellFormedLayout Labels)
open Kraken.AArch64

@[expose] public section

namespace AArch64Asm

open VerifiedAsm

/-! ## The syntactic check -/

/-- The expression has no relocation modifier (`ConstExpr.sym`). -/
def ConstExpr.symFree : ConstExpr → Bool
  | .sym _ _ => false
  | .label _ | .int64 _ | .before_current_instruction | .after_current_instruction => true
  | .add a b | .sub a b => ConstExpr.symFree a && ConstExpr.symFree b
  | .pg_hi21 e | .lo12 e | .hi12 e => ConstExpr.symFree e

def ExtOrImmReg.symFree : ExtOrImmReg → Bool
  | .ext _ => true
  | .imm i => ConstExpr.symFree i.imm

def AddrOff.symFree : AddrOff → Bool
  | .imm i => ConstExpr.symFree i.imm
  | .reg _ => true

def AddrExpr.symFree (a : AddrExpr) : Bool := AddrOff.symFree a.off

def UnscaledAddrExpr.symFree (a : UnscaledAddrExpr) : Bool := ConstExpr.symFree a.imm

def Literal.symFree : Literal → Bool
  | .addr _ => true
  | .pool p => ConstExpr.symFree p.expr

def AddrOrLit.symFree : AddrOrLit → Bool
  | .addr a => AddrExpr.symFree a
  | .lit l => Literal.symFree l

/-- No operand of the operation has a relocation modifier (the operands are those of Kraken's
`Operation.usedLabels`). -/
def Operation.symFree {w} : Operation w → Bool
  | .LDR _ src | .LDRSW _ src => AddrOrLit.symFree src
  | .STR _ a | .LDP _ _ a | .STP _ _ a | .LDRB _ a | .STRB _ a
  | .LDRSB _ a | .LDRH _ a | .STRH _ a | .LDRSH _ a | .LDPSW _ _ a | .PRFM _ a => AddrExpr.symFree a
  | .LDUR _ a | .STUR _ a | .LDURB _ a | .STURB _ a | .LDURSB _ a
  | .LDURH _ a | .STURH _ a | .LDURSH _ a | .LDURSW _ a => UnscaledAddrExpr.symFree a
  | .ADD_e _ _ s | .ADDS_e _ _ s | .SUB_e _ _ s | .SUBS_e _ _ s => ExtOrImmReg.symFree s
  | .AND_i _ _ imm | .ANDS_i _ _ imm | .ORR_i _ _ imm | .EOR_i _ _ imm => ConstExpr.symFree imm
  | .MOVZ _ imm _ | .MOVK _ imm _ | .MOVN _ imm _ => ConstExpr.symFree imm
  | .ADR _ t | .ADRP _ t | .B t | .B_cond _ t | .BL t
  | .CBZ _ t | .CBNZ _ t | .TBZ _ _ t | .TBNZ _ _ t => ConstExpr.symFree t
  | .ADD_s _ _ _ | .ADDS_s _ _ _ | .SUB_s _ _ _ | .SUBS_s _ _ _
  | .ADC _ _ _ | .ADCS _ _ _ | .SBC _ _ _ | .SBCS _ _ _
  | .SDIV _ _ _ | .UDIV _ _ _
  | .MADD _ _ _ _ | .MSUB _ _ _ _ | .SMULH _ _ _ | .UMULH _ _ _
  | .SMADDL _ _ _ _ | .UMADDL _ _ _ _ | .SMSUBL _ _ _ _ | .UMSUBL _ _ _ _
  | .AND_s _ _ _ | .ANDS_s _ _ _ | .ORR_s _ _ _ | .ORN_s _ _ _
  | .EOR_s _ _ _ | .EON_s _ _ _ | .BIC_s _ _ _ | .BICS_s _ _ _
  | .BFM _ _ _ _ | .SBFM _ _ _ _ | .UBFM _ _ _ _
  | .CLZ _ _ | .CLS _ _ | .RBIT _ _ | .REV _ _ | .REV16 _ _ | .REV32 _ _ | .EXTR _ _ _ _
  | .LSLV _ _ _ | .LSRV _ _ _ | .ASRV _ _ _ | .RORV _ _ _
  | .CSEL _ _ _ _ | .CSINC _ _ _ _ | .CSINV _ _ _ _ | .CSNEG _ _ _ _
  | .CCMP_reg _ _ _ _ | .CCMP_imm _ _ _ _ | .CCMN_reg _ _ _ _ | .CCMN_imm _ _ _ _
  | .BLR _ | .BLR_tlsdesc _ _ | .BR _ | .RET _ | .RETA _ | .NOP | .BTI _ | .PACISP _ | .AUTISP _
  | .MRS _ _ | .BRK _ | .UDF _ => true

/-- No operand of the directive has a relocation modifier (a data word's expression
included). -/
def Directive.symFree : Directive → Bool
  | .instr i => Operation.symFree i.operation
  | .word _ e => ConstExpr.symFree e
  | .label _ | .byteArray _ => true

/-- **The syntactic resolver check**: no directive of `p` has a relocation modifier
(`ConstExpr.sym`) in any operand. It implies `ResolverFree machine p`
(`resolverFree_of_resolverFreeB`). -/
def resolverFreeB (p : Kraken.AArch64.Program) : Bool := p.all Directive.symFree

/-! ## Operands without relocation modifiers do not read the resolver -/

section

variable {L : Labels} {R₁ R₂ : SymbolResolver}

theorem ConstExpr.interp!_resolver (e : ConstExpr) (h : ConstExpr.symFree e = true)
    (p : Std.Rco Int64) : @ConstExpr.interp! L R₁ e p = @ConstExpr.interp! L R₂ e p := by
  induction e with
  | sym => simp [ConstExpr.symFree] at h
  | add e1 e2 ih1 ih2 | sub e1 e2 ih1 ih2 =>
    simp only [ConstExpr.symFree, Bool.and_eq_true] at h
    simp only [ConstExpr.interp!, ih1 h.1, ih2 h.2]
  | pg_hi21 e ih | lo12 e ih | hi12 e ih =>
    simp only [ConstExpr.interp!, ih h]
  | _ => rfl

theorem ConstExpr.evalBranchTarget_resolver (e : ConstExpr) (h : ConstExpr.symFree e = true)
    (p : Std.Rco Int64) :
    @ConstExpr.evalBranchTarget L R₁ e p = @ConstExpr.evalBranchTarget L R₂ e p := by
  cases e with
  | int64 => rfl
  | _ => simp only [ConstExpr.evalBranchTarget, ConstExpr.interp!_resolver (R₂ := R₂) _ h]

theorem ExtOrImmReg.interp_resolver {w : RegWidth} (expr : ExtOrImmReg)
    (h : ExtOrImmReg.symFree expr = true) (s : Reg64s) (p : Std.Rco Int64) :
    @ExtOrImmReg.interp L R₁ w expr s p = @ExtOrImmReg.interp L R₂ w expr s p := by
  cases expr with
  | ext => rfl
  | imm i => simp only [ExtOrImmReg.interp, ConstExpr.interp!_resolver (R₂ := R₂) i.imm h]

theorem AddrExpr.eval_resolver (mem : AddrExpr) (h : AddrExpr.symFree mem = true)
    (s : MachineData) (p : Std.Rco Int64) :
    @AddrExpr.eval L R₁ mem s p = @AddrExpr.eval L R₂ mem s p := by
  rcases mem with ⟨base, off⟩
  cases off with
  | reg => rfl
  | imm i => simp only [AddrExpr.eval, ConstExpr.interp!_resolver (R₂ := R₂) i.imm h]

theorem AddrExpr.interpLoad_resolver {w : MemWidth} (mem : AddrExpr)
    (h : AddrExpr.symFree mem = true) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @AddrExpr.interpLoad L R₁ w mem s p ret = @AddrExpr.interpLoad L R₂ w mem s p ret := by
  simp only [AddrExpr.interpLoad, AddrExpr.eval_resolver (R₂ := R₂) mem h]

theorem AddrExpr.interpStore_resolver {w : MemWidth} (mem : AddrExpr)
    (h : AddrExpr.symFree mem = true) (s : MachineData) (p : Std.Rco Int64) (val : w.type)
    (next : MachineData → Effects) :
    @AddrExpr.interpStore L R₁ w mem s p val next =
      @AddrExpr.interpStore L R₂ w mem s p val next := by
  simp only [AddrExpr.interpStore, AddrExpr.eval_resolver (R₂ := R₂) mem h]

theorem UnscaledAddrExpr.eval_resolver (mem : UnscaledAddrExpr)
    (h : UnscaledAddrExpr.symFree mem = true) (s : MachineData) (p : Std.Rco Int64) :
    @UnscaledAddrExpr.eval L R₁ mem s p = @UnscaledAddrExpr.eval L R₂ mem s p := by
  simp only [UnscaledAddrExpr.eval, ConstExpr.interp!_resolver (R₂ := R₂) mem.imm h]

theorem UnscaledAddrExpr.interpLoad_resolver {w : MemWidth} (mem : UnscaledAddrExpr)
    (h : UnscaledAddrExpr.symFree mem = true) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @UnscaledAddrExpr.interpLoad L R₁ w mem s p ret =
      @UnscaledAddrExpr.interpLoad L R₂ w mem s p ret := by
  simp only [UnscaledAddrExpr.interpLoad, UnscaledAddrExpr.eval_resolver (R₂ := R₂) mem h]

theorem UnscaledAddrExpr.interpStore_resolver {w : MemWidth} (mem : UnscaledAddrExpr)
    (h : UnscaledAddrExpr.symFree mem = true) (s : MachineData) (p : Std.Rco Int64)
    (val : w.type) (next : MachineData → Effects) :
    @UnscaledAddrExpr.interpStore L R₁ w mem s p val next =
      @UnscaledAddrExpr.interpStore L R₂ w mem s p val next := by
  simp only [UnscaledAddrExpr.interpStore, UnscaledAddrExpr.eval_resolver (R₂ := R₂) mem h]

theorem Literal.interpLoad_resolver {w : MemWidth} (expr : Literal)
    (h : Literal.symFree expr = true) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @Literal.interpLoad L R₁ w expr s p ret = @Literal.interpLoad L R₂ w expr s p ret := by
  cases expr with
  | addr a => rfl
  | pool e => simp only [Literal.interpLoad, ConstExpr.interp!_resolver (R₂ := R₂) e.expr h]

theorem AddrOrLit.interpLoad_resolver {w : MemWidth} (expr : AddrOrLit)
    (h : AddrOrLit.symFree expr = true) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @AddrOrLit.interpLoad L R₁ w expr s p ret = @AddrOrLit.interpLoad L R₂ w expr s p ret := by
  cases expr with
  | addr a => exact AddrExpr.interpLoad_resolver a h s p ret
  | lit l => exact Literal.interpLoad_resolver l h s p ret

theorem Operation.interp_resolver {w : RegWidth} (i : Operation w)
    (h : Operation.symFree i = true) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L R₁ w i p s next jmp = @Operation.interp L R₂ w i p s next jmp := by
  cases i with
  | ADR _ target | ADRP _ target =>
    cases target <;>
      simp (disch := (revert h; simp only [Operation.symFree]; exact id)) only
        [Operation.interp, ConstExpr.interp!_resolver (R₂ := R₂)]
  | _ =>
    first
    | rfl
    | simp (disch := (revert h; simp only [Operation.symFree]; exact id)) only
        [Operation.interp, ConstExpr.interp!_resolver (R₂ := R₂),
        ConstExpr.evalBranchTarget_resolver (R₂ := R₂), ExtOrImmReg.interp_resolver (R₂ := R₂),
        AddrExpr.eval_resolver (R₂ := R₂), AddrExpr.interpLoad_resolver (R₂ := R₂),
        AddrExpr.interpStore_resolver (R₂ := R₂), UnscaledAddrExpr.interpLoad_resolver (R₂ := R₂),
        UnscaledAddrExpr.interpStore_resolver (R₂ := R₂), AddrOrLit.interpLoad_resolver (R₂ := R₂)]

theorem Directive.interp_resolver (d : Directive) (h : Directive.symFree d = true)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Directive.interp L R₁ d s p next jmp = @Directive.interp L R₂ d s p next jmp := by
  cases d with
  | instr i =>
    simp only [Directive.interp, Instr.interp,
      Operation.interp_resolver (R₂ := R₂) i.operation h]
  | word n _ => cases n <;> rfl
  | _ => rfl

end

/-! ## Resolver independence -/

/-- Directives with the same semantics under every two resolvers run the same under two
resolvers. -/
theorem Directives.interp_resolver {L : Labels} (R₁ R₂ : SymbolResolver) :
    ∀ (ds : List (Kraken.Sized Directive)),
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

/-- **Resolver independence.** A program whose directives have the same semantics under every
two resolvers steps the same linked against every resolver. -/
theorem step1_withResolver_of_free (R : SymbolResolver) {p : Kraken.AArch64.Program} [Layout p]
    (h : ∀ d ∈ p, ∀ (L : Labels) (R₁ R₂ : SymbolResolver),
      @Directive.interp L R₁ d = @Directive.interp L R₂ d) :
    step1 (Executable.withResolver p.toExecutable R) = step1 p.toExecutable := by
  funext st post
  unfold step1 Executable.step
  dsimp only
  rw [Executable.labels_withResolver, Executable.directivesAtAddress_withResolver,
    Executable.resolver_withResolver]
  rw [Directives.interp_resolver R (Executable.resolver p.toExecutable)]
  intro c hc
  obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
  exact h _ (List.getElem_mem _)

/-- The AArch64 resolver machine: Kraken's AArch64 symbol resolvers, with Kraken's resolver
lemmas and `step1_withResolver_of_free` as its laws. -/
instance resolverMachine : ResolverMachine machine where
  Resolver := SymbolResolver
  resolver e := Executable.resolver e
  withResolver e R := Executable.withResolver e R
  interp L R d := @Directive.interp L R d
  step_withResolver_resolver := step1_withResolver_resolver
  step_withResolver_of_free R _ _ h := step1_withResolver_of_free R h
  step_at_withResolver R _ _ _ _ hd _ _ h := step_at_withResolver R hd h
  mono_withResolver R _ _ _ _ hl hc hd _ _ h := Eventually.mono_of_zeroSizePrefix R hl hc hd h

/-- **The syntactic check is sound**: a program without relocation modifiers is
resolver-free. -/
theorem resolverFree_of_resolverFreeB {p : Kraken.AArch64.Program} (h : resolverFreeB p = true) :
    ResolverFree machine p := by
  intro d hd L R₁ R₂
  funext s q next jmp
  exact Directive.interp_resolver d (List.all_eq_true.mp h d hd) s q next jmp

/-- An AArch64 linked fragment (`VerifiedAsm.Linked`). -/
abbrev Linked (G : Type) := VerifiedAsm.Linked machine G

end AArch64Asm
