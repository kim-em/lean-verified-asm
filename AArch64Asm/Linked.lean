/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.AArch64.OmniSemantics
public import AArch64Asm.Clobbers
public import AArch64Asm.Link.Range
public import AArch64Asm.Link.Relocs
public import Kraken.AArch64.Sep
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

**Linked data.** A linked block states the memory image of its data as `DataImage` (a data
block's bytes at its label, `DataBlock.Image`, with the labels at `A`): a byte array holds its
bytes, a `.word n e` the `n` little-endian bytes of `wordValue A n e a`, the value of `e` with
`.` at the word's address `a`. A relative jump table at `t` is emitted with PC-relative entries
(the checker refuses `c - t` across sections): entry `i`, at `t + 4 i`, is `.word 4 (c + 4 i - .)`
(`pcRelWord`, which `wordShape` reads as `.pcRel`), whose value there is `A c - t`
(`wordValue_pcRel_entry`); `relTable` is such a table and `DataImage.relTable_entry` reads entry
`i` of its image. The word's relocation is `PREL32` to `c` with addend `4 i`
(`wordFixup_pcRelWord`), and `Prel32Fits.of_wordFixup` turns that fixup's range premise into
`Prel32Fits (A c) t`. A same-section difference `c - t` is `wordValue_sub`.

**Encodability.** Kraken computes an `adrp` page and a `PREL32` word in 64 bits, with no reach
check, but the instruction and the word encode them in 33 and 32 signed bits. A linked block's
precondition therefore requires that each reference it makes fits *at the fragment's actual
addresses*: `AdrpFits target place`, the page displacement of an `adrp` at `place`
(`R_AARCH64_ADR_PREL_PG_HI21`, ±4 GiB), and `Prel32Fits target place`, the 32-bit word
`target - place` (`R_AARCH64_PREL32`). Both are stated on the 64-bit (wrapped) differences, as the
linker computes them and as the range theorem bounds them: `RelocKind.InRange` is exactly each
condition (`adrpFits_iff_inRange`, `prel32Fits_iff_inRange`), for the `Int` addresses the
`Int64`s are (`Int64.ofInt`). The range is a *premise* of the range theorem
(`CheckedProgram.relocs_ok`'s `hR`), not something checking guarantees at a placement: these
equivalences transfer a range fact proved for the actual addresses, such as one from the
feasibility bounds below. For entry `i` of a relative table the premise is at target
`case + 4 i` and place `table + 4 i`, and `Prel32Fits.of_entry` cancels the addend
(`prel32_inRange_entry`).
For `PREL32`, the unbounded difference of the addresses' `toNat`s, which the feasibility theorem
(`AArch64Asm.Feasibility.JumpTable`) bounds, implies the fit (`Prel32Fits.of_toNat`). No such
byte-distance bound gives `AdrpFits`: two addresses less than 4 GiB apart can have pages exactly
2^32 apart (a place at 4 and a target at 2^32). For `adrp`, use the page-aligned window
condition of `RelocKind.inRange_page_of_window` and then `adrpFits_iff_inRange`. The semantic use
of `Prel32Fits` is `Prel32Fits.ldrsw`: `ldrsw` reads the word back as `target - place`.

**A decidable check.** `resolverFreeB p` is the syntactic check that no directive of `p` has a
relocation modifier (`ConstExpr.sym`, `:got:` and the TLS operators) in any operand, and
`resolverFree_of_resolverFreeB` proves that it implies `ResolverFree machine p`: the semantics
reads the resolver only through `ConstExpr.interp!` of a `.sym` (`symbol!`), so every operand
evaluation of a directive without one is the same under every resolver
(`Operation.interp_resolver`, which follows Kraken's `Operation.interp_mono`).
-/

open Kraken (Layout WellFormedLayout Labels)
open Kraken.AArch64
open Std.ExtHashMap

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
  | .MRS _ _ | .BRK _ | .UDF _
  -- Milestone 20's atomic forms: no constant operand (the address is a base register alone).
  | .DMB _ | .CLREX | .LDAR .. | .LDARB .. | .LDARH .. | .LDAPR .. | .LDAPRB .. | .LDAPRH ..
  | .STLR .. | .STLRB .. | .STLRH .. | .LDXR .. | .LDXRB .. | .LDXRH .. | .LDAXR .. | .LDAXRB ..
  | .LDAXRH .. | .LDXP .. | .LDAXP .. | .STXR .. | .STXRB .. | .STXRH .. | .STLXR .. | .STLXRB ..
  | .STLXRH .. | .STXP .. | .STLXP .. | .ATOMIC .. | .ATOMICB .. | .ATOMICH .. | .CAS .. | .CASB ..
  | .CASH .. | .CASP .. => true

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

/-- The modifiers and symbols of a constant's `ConstExpr.sym`s. -/
def ConstExpr.syms : ConstExpr → List (SymModifier × Kraken.Label)
  | .sym m l => [(m, l)]
  | .add a b | .sub a b => ConstExpr.syms a ++ ConstExpr.syms b
  | .pg_hi21 e | .lo12 e | .hi12 e => ConstExpr.syms e
  | .label _ | .int64 _ | .before_current_instruction | .after_current_instruction => []

/-- The descriptor a `BLR_tlsdesc` marker names (`R_AARCH64_TLSDESC_CALL`): its symbol is not a
constant expression, but the call is through that symbol's descriptor. -/
def markerRefs : Kraken.AArch64.Instr → List (SymModifier × Kraken.Label)
  | ⟨_, .BLR_tlsdesc l _⟩ => [(.tlsdesc, l)]
  | _ => []

/-- The keys a directive refers to, for `VerifiedAsm.AgreesOn`: the modifier and symbol of each
`ConstExpr.sym` in an instruction's constants (`AArch64.instrConsts`) or a data word, and the
descriptor of a `BLR_tlsdesc` marker (`markerRefs`). A page and a low-12 relocation of one
symbol (`:gottprel:` and `:gottprel_lo12:`) give the same key, and so do a descriptor sequence's
`:tlsdesc:` operands and its marker. -/
def directiveRefs : Kraken.AArch64.Directive → List (SymModifier × Kraken.Label)
  | .instr i => (AArch64.instrConsts i).flatMap (ConstExpr.syms ·.2) ++ markerRefs i
  | .word _ e => ConstExpr.syms e
  | _ => []

/-- The AArch64 resolver machine: Kraken's AArch64 symbol resolvers, looked up by modifier and
symbol, with Kraken's resolver lemmas and `step1_withResolver_of_free` as its laws. -/
instance resolverMachine : ResolverMachine machine where
  Resolver := SymbolResolver
  Key := SymModifier × Kraken.Label
  lookup R k := R.symbol? k.1 k.2
  refs := directiveRefs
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

/-- An out-of-line AArch64 data block (`VerifiedAsm.DataBlock`). -/
abbrev DataBlock := VerifiedAsm.DataBlock aarch64

/-! ## Label addresses and memory images of data -/

/-- Label addresses as a `Labels` instance: `l` resolves to `A l`. -/
@[reducible] def labelsOf (A : Kraken.Label → Int64) : Labels := ⟨fun l => some (A l)⟩

@[simp] theorem label!_labelsOf (A : Kraken.Label → Int64) (l : Kraken.Label) :
    @Kraken.label! (labelsOf A) l = A l := rfl

/-- The value of a data word's expression `e` stored at `a` (`n` bytes), with labels at `A`: `.`
is `a`. No relocation modifier is resolved (the default resolver). -/
def wordValue (A : Kraken.Label → Int64) (n : Nat) (e : ConstExpr) (a : Int64) : Int64 :=
  @ConstExpr.interp! (labelsOf A) inferInstance e ⟨a, a + .ofNat n⟩

/-- A label difference `c - t` (a relative jump-table entry) is the difference of the
addresses. -/
@[simp] theorem wordValue_sub (A : Kraken.Label → Int64) (n : Nat) (c t : Kraken.Label)
    (a : Int64) : wordValue A n (.sub (.label c) (.label t)) a = A c - A t := rfl

@[simp] theorem wordValue_label (A : Kraken.Label → Int64) (n : Nat) (c : Kraken.Label)
    (a : Int64) : wordValue A n (.label c) a = A c := rfl

@[simp] theorem wordValue_int64 (A : Kraken.Label → Int64) (n : Nat) (v a : Int64) :
    wordValue A n (.int64 v) a = v := rfl

/-- A PC-relative word `c + k - .`: what `wordShape` reads as `.pcRel c k`. -/
abbrev pcRelWord (c : Kraken.Label) (k : Int64) : ConstExpr :=
  .sub (.add (.label c) (.int64 k)) .before_current_instruction

@[simp] theorem wordValue_pcRel (A : Kraken.Label → Int64) (n : Nat) (c : Kraken.Label)
    (k a : Int64) : wordValue A n (pcRelWord c k) a = A c + k - a := rfl

/-- **A PC-relative table entry** `c + k - .`, at `t + k`, holds `A c - t`: the addend cancels
the entry's offset in the table. -/
theorem wordValue_pcRel_entry (A : Kraken.Label → Int64) (n : Nat) (c : Kraken.Label)
    (t k : Int64) : wordValue A n (pcRelWord c k) (t + k) = A c - t := by
  rw [wordValue_pcRel]; grind

/-- A relative jump table's entries: entry `i` is `cs[i] + 4 i - .`. -/
def relTable (cs : List Kraken.Label) : List ConstExpr :=
  cs.mapIdx fun i c => pcRelWord c (.ofNat (4 * i))

/-- The memory image of data directives `ds` placed from address `a`, labels at `A`: a byte
array holds its bytes, a word of `n` bytes the little-endian bytes of its value
(`wordValue`), labels occupy nothing, and instructions are not data (`False`). -/
def DataImage (A : Kraken.Label → Int64) : Kraken.AArch64.Program → Int64 → Mem 64 → Prop
  | [], _ => emp
  | .label _ :: ds, a => DataImage A ds a
  | .byteArray b :: ds, a => Eq (b.data.toList.At a.toBitVec) ⋆ DataImage A ds (a + .ofNat b.size)
  | .word n e :: ds, a =>
    Eq ((Int.toBytes n (wordValue A n e a).toInt).At a.toBitVec) ⋆ DataImage A ds (a + .ofNat n)
  | .instr _ :: _, _ => fun _ => False

/-- The block's bytes are in memory at its label. -/
def DataBlock.Image (b : DataBlock) (A : Kraken.Label → Int64) : Mem 64 → Prop :=
  DataImage A b.body (A b.label)

/-- The image of `n`-byte words `es` from `a`: entry `i` is at `a + n i`. -/
theorem DataImage.word_entry (A : Kraken.Label → Int64) (n : Nat) :
    ∀ {es : List ConstExpr} {a : Int64} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat}
      (hi : i < es.length), (m =⋆ DataImage A (es.map (.word n ·)) a ⋆ R) →
      ∃ R', m =⋆ Eq ((Int.toBytes n (wordValue A n es[i] (a + .ofNat (n * i))).toInt).At
        (a + .ofNat (n * i)).toBitVec) ⋆ R'
  | e :: es, a, R, m, 0, _, h => ⟨_, by
      simp only [List.map_cons, DataImage, sep_assoc] at h; simpa using h⟩
  | e :: es, a, R, m, i + 1, hi, h => by
    simp only [List.map_cons, DataImage] at h
    rw [sep_assoc, sep_comm_l] at h
    obtain ⟨R', h'⟩ := DataImage.word_entry A n (i := i) (by simpa using hi) h
    refine ⟨R', ?_⟩
    have ha : a + Int64.ofNat n + Int64.ofNat (n * i) = a + Int64.ofNat (n * (i + 1)) := by
      rw [Int64.add_assoc, ← Int64.ofNat_add, Nat.mul_succ, Nat.add_comm (n * i)]
    rw [ha] at h'
    exact h'

/-! ## Encodable references -/

/-- The 4 KiB page of a 64-bit address (`adrp` clears bits 11:0). -/
def page64 (a : Int64) : BitVec 64 := a.toBitVec &&& ~~~4095#64

/-- **An `adrp` at `place` reaches `target`'s page**: the page displacement, in 64-bit
arithmetic as the linker computes it, is a signed 33-bit value (`R_AARCH64_ADR_PREL_PG_HI21`,
±4 GiB). -/
def AdrpFits (target place : Int64) : Prop :=
  -2 ^ 32 ≤ (page64 target - page64 place).toInt ∧ (page64 target - page64 place).toInt < 2 ^ 32

/-- **A 32-bit relative word at `place` holds `target - place`**: the difference, in 64-bit
arithmetic as the linker computes it, is a signed 32-bit value (`R_AARCH64_PREL32`). -/
def Prel32Fits (target place : Int64) : Prop :=
  -2 ^ 31 ≤ (target - place).toInt ∧ (target - place).toInt < 2 ^ 31

instance (target place : Int64) : Decidable (AdrpFits target place) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (target place : Int64) : Decidable (Prel32Fits target place) :=
  inferInstanceAs (Decidable (_ ∧ _))

open AArch64Asm.Encode in
/-- `Prel32Fits` is the range theorem's `PREL32` range. -/
theorem prel32Fits_iff_inRange (t p : Int) :
    Prel32Fits (Int64.ofInt t) (Int64.ofInt p) ↔ RelocKind.prel32.InRange t p := by
  have h : (Int64.ofInt t - Int64.ofInt p).toInt = Int.bmod (t - p) (2 ^ 64) := by
    rw [← Int64.ofInt_sub, Int64.toInt_ofInt]
  simp only [Prel32Fits, RelocKind.InRange, RelocKind.Fits, RelocKind.value, RelocKind.pcrel, h,
    ite_true]

open AArch64Asm.Encode in
/-- **The `PREL32` fixup of a relative jump-table entry.** Entry `i`'s word `case + 4 i - .` sits
at `table + 4 i`, so its relocation's range premise is at target `case + 4 i` and place
`table + 4 i`; the addend cancels against the place (the relocation side of
`wordValue_pcRel_entry`). -/
theorem prel32_inRange_entry (c t k : Int) :
    RelocKind.prel32.InRange (c + k) (t + k) ↔ RelocKind.prel32.InRange c t := by
  simp only [RelocKind.InRange, RelocKind.Fits, RelocKind.value, RelocKind.pcrel, ite_true,
    show c + k - (t + k) = c - t by omega]

open AArch64Asm.Encode in
/-- The range premise of entry `i`'s fixup gives the `Prel32Fits case table` that
`DataImage.relTable_entry` and `Prel32Fits.ldrsw` use. -/
theorem Prel32Fits.of_entry {c t k : Int} (h : RelocKind.prel32.InRange (c + k) (t + k)) :
    Prel32Fits (Int64.ofInt c) (Int64.ofInt t) :=
  (prel32Fits_iff_inRange c t).2 ((prel32_inRange_entry c t k).1 h)

/-- **The relocation a relative table entry leaves**: the 4-byte word `c + k - .` has the `PREL32`
fixup to `c` with addend `k`, at offset 0 (`AArch64.wordFixup`, `itemFixups` of the word). -/
theorem wordFixup_pcRelWord (c : Kraken.Label) (k : Int64) (hk : k ≠ Int64.minValue) :
    AArch64.wordFixup 4 (pcRelWord c k) =
      some { offset := 0, kind := .prel32, symbol := c, addend := k.toInt } := by
  simp [AArch64.wordFixup, AArch64.wordRef, AArch64.wordShape, VerifiedAsm.validWidth,
    AArch64.constValue, AArch64.labelAddend, Ref.kind?, hk]

open AArch64Asm.Encode in
/-- **The range premise of a relative table entry's own fixup** gives `Prel32Fits`: whatever
fixup `f` the word `c + k - .` at `place` leaves, `relocs_ok`'s premise
`f.kind.InRange (S + f.addend) (place + f.offset)`, for `c` at `S` and the entry at
`place = t + k`, is `Prel32Fits S t`. -/
theorem Prel32Fits.of_wordFixup {c : Kraken.Label} {k : Int64}
    {f : VerifiedAsm.Encode.Fixup RelocKind}
    (hf : AArch64.wordFixup 4 (pcRelWord c k) = some f) {S t place : Int}
    (hplace : place = t + k.toInt) (hR : f.kind.InRange (S + f.addend) (place + f.offset)) :
    Prel32Fits (Int64.ofInt S) (Int64.ofInt t) := by
  have hk : k ≠ Int64.minValue := by
    rintro rfl
    simp [AArch64.wordFixup, AArch64.wordRef, AArch64.wordShape, VerifiedAsm.validWidth,
      AArch64.constValue, AArch64.labelAddend] at hf
  rw [wordFixup_pcRelWord c k hk, Option.some.injEq] at hf
  subst hf hplace
  exact Prel32Fits.of_entry (k := k.toInt) (by simpa using hR)

/-- Clearing the low 12 bits of a 64-bit number rounds it down to a multiple of 4096. -/
theorem and_page_mask (x : Nat) (hx : x < 2 ^ 64) :
    x &&& ((2 ^ 52 - 1) <<< 12) = x / 4096 * 4096 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    show x / 4096 * 4096 = (x >>> 12) <<< 12 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow],
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h1 : 12 ≤ i
  · rw [Nat.add_sub_cancel' h1]
    by_cases h2 : i - 12 < 52
    · simp [h1, h2]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, h2, this]
  · simp [h1]

/-- `adrp`'s page of an address given as an `Int` (`Int64.ofInt`) is the linker's `page` of it,
modulo `2^64`. -/
theorem page64_ofInt (t : Int) : page64 (Int64.ofInt t) = BitVec.ofInt 64 (Encode.page t) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (~~~4095#64 : BitVec 64).toNat = (2 ^ 52 - 1) <<< 12 := by decide
  rw [page64, Int64.toBitVec_ofInt, BitVec.toNat_and, hm, and_page_mask _ (BitVec.isLt _),
    BitVec.toNat_ofInt, BitVec.toNat_ofInt, Encode.page]
  omega

open AArch64Asm.Encode in
/-- `AdrpFits` is the range theorem's `ADR_PREL_PG_HI21` range. -/
theorem adrpFits_iff_inRange (t p : Int) :
    AdrpFits (Int64.ofInt t) (Int64.ofInt p) ↔ RelocKind.adrPrelPgHi21.InRange t p := by
  have h : (page64 (Int64.ofInt t) - page64 (Int64.ofInt p)).toInt =
      Int.bmod (page t - page p) (2 ^ 64) := by
    rw [page64_ofInt, page64_ofInt]
    simp [BitVec.toInt_sub, BitVec.toInt_ofInt]
  simp only [AdrpFits, RelocKind.InRange, RelocKind.Fits, RelocKind.value, h]

/-- The unbounded difference of the addresses (as the feasibility theorem bounds it) in the
signed 32-bit range implies `Prel32Fits`. -/
theorem Prel32Fits.of_toNat {target place : Int64}
    (hlo : -2 ^ 31 ≤ (target.toBitVec.toNat : Int) - place.toBitVec.toNat)
    (hhi : (target.toBitVec.toNat : Int) - place.toBitVec.toNat < 2 ^ 31) :
    Prel32Fits target place := by
  have hd : (target - place).toInt = (target.toBitVec.toNat : Int) - place.toBitVec.toNat := by
    rw [show (target - place).toInt = (target - place).toBitVec.toInt from rfl, Int64.toBitVec_sub,
      BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
    have := target.toBitVec.isLt
    have := place.toBitVec.isLt
    split <;> omega
  exact ⟨hd ▸ hlo, hd ▸ hhi⟩

/-- **`ldrsw` of a `PREL32` word**: the 4 bytes of `target - place`, sign-extended, are
`target - place` when it fits. -/
theorem Prel32Fits.ldrsw {target place : Int64} (h : Prel32Fits target place) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (target - place).toInt))) =
      (target - place).toBitVec := by
  have h32 : (target - place).toInt = (BitVec.ofInt 32 (target - place).toInt).toInt := by
    rw [BitVec.toInt_ofInt]; exact (Int.bmod_eq_of_le h.1 h.2).symm
  rw [h32, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), ← h32]
  rfl

/-- **Entry `i` of a relative jump table** at `t` (4-byte words `relTable cs`) holds
`cs[i] - t`, at `t + 4 i`. -/
theorem DataImage.relTable_entry (A : Kraken.Label → Int64) {cs : List Kraken.Label} {t : Int64}
    {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < cs.length)
    (h : m =⋆ DataImage A ((relTable cs).map (.word 4 ·)) t ⋆ R) :
    ∃ R', m =⋆ Eq ((Int.toBytes 4 (A cs[i] - t).toInt).At (t + .ofNat (4 * i)).toBitVec) ⋆ R' := by
  have hi' : i < (relTable cs).length := by simpa [relTable] using hi
  obtain ⟨R', h'⟩ := DataImage.word_entry A 4 hi' h
  refine ⟨R', ?_⟩
  simp only [relTable, List.getElem_mapIdx, wordValue_pcRel_entry] at h'
  exact h'

end AArch64Asm
