/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Spec
public import AArch64Asm.StepLemmas
public import AArch64Asm.Linked

/-!
# Fragments that leave `sp` alone run aligned

`FunctionContract`'s frame bodies run under `alignedStep` (`AArch64Asm.Frame.Spec`): every state a
run leaves has `sp % 16 = 0`. A block proved over `AArch64Asm.machine` that never writes `sp`
runs the same under `alignedStep` from an aligned state, because `sp` keeps its initial value in
every state of the run. This file proves that once, for every program, so the blocks are proved
over the plain machine and used in frame bodies, provided the frame checker accepts them. This
file does not change what the checker accepts: a jump-table dispatch ending in `br` is
classified as a return (`Frame.FnPart.isReturn`) and rejected in a checked frame body, so jump
tables in frame bodies are not covered yet (step 19.7's design work):

* `Operation.writesSp`: the instruction may write `sp`, decided on its syntax: an `add`, `sub`,
  `and`, `orr` or `eor` whose destination is `sp`, or a load or store addressing through `sp` with
  writeback (pre- or post-index). `Directive.keepsSp` and `keepsSpB` lift it to directives and
  programs.
* `KeepsSp v e`: every final state of the effect `e` the run admits has `sp = v`.
  `Operation.interp_keepsSp` proves it for every instruction that does not write `sp`, given its
  continuations' states keep `sp`, and `step1_keepsSp` for one step of a program all of whose
  directives keep `sp` (at every `pc`: off the program's directives a step changes nothing).
* `eventually_aligned`: a run of `step1` of such a program, from a state whose `sp` is aligned, is
  an aligned run (`alignedStep`) that ends with `sp` unchanged.
* the local lifts, in a unit that writes `sp` elsewhere (a prologue): `alignedStep_of_keepsSp_at`
  (one step at directives that keep `sp`), `eventually_aligned_guarded` (a run whose steps are
  from states satisfying a guard or invariant `G` that implies it, `G` kept in the aligned run)
  and `gstepUntil_aligned` (the guarded runs until a stop, for the call sequences, given a
  run-local invariant `I`, separate from the stop, that puts the pc at such directives).
* `Verified.toAligned`: a `Verified` fragment over `machine` whose program keeps `sp` is one over
  `alignedMachine`, with `SpAligned` added to its precondition and `sp` unchanged added to its
  postcondition.
* `Linked.toAligned`: the same for a `Linked` fragment, whose runs are over every link unit `W`
  that contains it, and so may execute `W`'s other instructions (a callee's prologue, say): the
  run is in the unit with every instruction that writes `sp` replaced by `udf` (`spFree`), which
  contains the fragment unchanged; the fragment's spec applies there, and a run of the replaced
  unit is one of `W`, because the replaced instructions never execute. There is no
  `ResolverMachine alignedMachine` (its step law has no alignment premise), so the result is the
  aligned run itself (`Linked.toAligned`), not a `Linked alignedMachine`.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm

@[expose] public section

namespace AArch64Asm

/-! ## Instructions that may write `sp` -/

/-- The register is `sp`. -/
def RegOrSp.isSp {w : RegWidth} : RegOrSp w → Bool
  | .low .SP _ => true
  | .low (.reg _) _ => false

/-- The address writes `sp` back: its base is `sp` and it is pre- or post-indexed. -/
def AddrExpr.writesSp (m : AddrExpr) : Bool :=
  match m.off with
  | .imm i => RegOrSp.isSp m.base && i.index.isSome
  | .reg _ => false

/-- The address writes `sp` back (a literal never does). -/
def AddrOrLit.writesSp : AddrOrLit → Bool
  | .addr m => AddrExpr.writesSp m
  | .lit _ => false

/-- **The instruction may write `sp`**: an `add`, `sub`, `and`, `orr` or `eor` (immediate or
extended form) to `sp`, or a load or store addressing through `sp` with writeback. -/
def Operation.writesSp {w : RegWidth} : Operation w → Bool
  | .LDR _ m | .LDRSW _ m => AddrOrLit.writesSp m
  | .STR _ m | .LDP _ _ m | .STP _ _ m | .LDRB _ m | .STRB _ m | .LDRSB _ m | .LDRH _ m
  | .STRH _ m | .LDRSH _ m | .LDPSW _ _ m => AddrExpr.writesSp m
  | .ADD_e d _ _ | .SUB_e d _ _ | .AND_i d _ _ | .ORR_i d _ _ | .EOR_i d _ _ => RegOrSp.isSp d
  | _ => false

/-- The directive keeps `sp`: it is not an instruction that may write it. -/
def Directive.keepsSp : Directive → Bool
  | .instr i => !Operation.writesSp i.operation
  | _ => true

/-- Every directive of the program keeps `sp`. -/
def keepsSpB (p : Kraken.AArch64.Program) : Bool := List.all p Directive.keepsSp

/-! ## Effects that keep `sp` -/

/-- **Every postcondition `e` establishes, `e'` establishes with `sp = v` added**: for every
`P`, `e.All P` implies `e'.All (P ∧ sp = v)`. This transfers postconditions from `e` to `e'`
only; it does not say that `e'` keeps every outcome of `e`, or the converse (`KeepsSp.fail`
holds for any `e'` when `e` establishes no postcondition). The uses take `e = e'` (a fragment's
own runs) or `e'` as `e` with some continuations replaced. -/
def KeepsSp (v : UInt64) (e e' : Effects) : Prop :=
  ∀ P, e.All P → e'.All (fun st => P st ∧ st.data.regs.SP = v)

namespace KeepsSp

variable {v : UInt64}

theorem done {st : MachineState} (h : st.data.regs.SP = v) : KeepsSp v (.done st) (.done st) :=
  fun _ hp => ⟨hp, h⟩

theorem fail {e e' : Effects} (h : ∀ P, ¬ e.All P) : KeepsSp v e e' :=
  fun P hP => (h P hP).elim

theorem undefined {α : Type} [Kraken.NondetSupportingType α] {k k' : α → Effects}
    (h : ∀ x, KeepsSp v (k x) (k' x)) : KeepsSp v (.undefined k) (.undefined k') :=
  fun P hP x => h x P (hP x)

/-- A load keeps `sp` if its continuation does: a load changes only memory. -/
theorem load {s : MachineData} {a : BitVec 64} {w : MemWidth}
    {ret ret' : w.type → MachineData → Effects}
    (h : ∀ x s', s'.regs.SP = s.regs.SP → KeepsSp v (ret x s') (ret' x s')) :
    KeepsSp v (s.load a w ret) (s.load a w ret') := by
  intro P hP
  simp only [MachineData.load, Kraken.Effects.All_require_read_access] at hP ⊢
  split
  · rename_i heq; simp only [heq] at hP; exact h _ _ rfl P hP
  · rename_i heq; simp only [heq, Kraken.Effects.All] at hP

/-- A store keeps `sp` if its continuation does. -/
theorem store {s : MachineData} {a : BitVec 64} {w : MemWidth} {x : w.type}
    {ret ret' : MachineData → Effects}
    (h : ∀ s', s'.regs.SP = s.regs.SP → KeepsSp v (ret s') (ret' s')) :
    KeepsSp v (s.store a x ret) (s.store a x ret') := by
  intro P hP
  simp only [MachineData.store, Kraken.Effects.All_require_write_access] at hP ⊢
  split
  · rename_i heq; simp only [heq] at hP; exact h _ (by rfl) P hP
  · rename_i heq; simp only [heq, Kraken.Effects.All] at hP

theorem eval_SP [Kraken.Labels] [SymbolResolver] {m : AddrExpr}
    (hm : AddrExpr.writesSp m = false) (s : MachineData) (p : Std.Rco Int64) :
    (m.eval s p).2.regs.SP = s.regs.SP := by
  rcases m with ⟨⟨_ | _, _⟩, ⟨⟨_, _ | _⟩⟩ | _⟩ <;>
    simp_all [AddrExpr.eval, AddrExpr.writesSp, RegOrSp.isSp, SP_setXReg]

theorem checkSPAlignment {m : AddrExpr} {s : MachineData} {ok ok' : Unit → Effects}
    (h : KeepsSp v (ok ()) (ok' ())) :
    KeepsSp v (m.checkSPAlignment s ok) (m.checkSPAlignment s ok') := by
  intro P hP
  rcases m with ⟨⟨_ | _, _⟩, _⟩ <;> simp only [AddrExpr.checkSPAlignment] at hP ⊢
  · exact h P hP
  · split at hP
    · exact hP.elim
    · rename_i hc; simp only [hc]; exact h P hP

theorem unscaledCheckSPAlignment {m : UnscaledAddrExpr} {s : MachineData}
    {ok ok' : Unit → Effects} (h : KeepsSp v (ok ()) (ok' ())) :
    KeepsSp v (m.checkSPAlignment s ok) (m.checkSPAlignment s ok') := by
  intro P hP
  rcases m with ⟨⟨_ | _, _⟩, _⟩ <;> simp only [UnscaledAddrExpr.checkSPAlignment] at hP ⊢
  · exact h P hP
  · split at hP
    · exact hP.elim
    · rename_i hc; simp only [hc]; exact h P hP

variable [Kraken.Labels] [SymbolResolver]

theorem interpLoad {m : AddrExpr} (hm : AddrExpr.writesSp m = false) {s : MachineData}
    {p : Std.Rco Int64} {w : MemWidth} {ret ret' : w.type → MachineData → Effects}
    (h : ∀ x s', s'.regs.SP = s.regs.SP → KeepsSp v (ret x s') (ret' x s')) :
    KeepsSp v (m.interpLoad s p ret) (m.interpLoad s p ret') :=
  checkSPAlignment (load fun x s' hs => h x s' (hs.trans (eval_SP hm s p)))

theorem interpStore {m : AddrExpr} (hm : AddrExpr.writesSp m = false) {s : MachineData}
    {p : Std.Rco Int64} {w : MemWidth} {x : w.type} {ret ret' : MachineData → Effects}
    (h : ∀ s', s'.regs.SP = s.regs.SP → KeepsSp v (ret s') (ret' s')) :
    KeepsSp v (m.interpStore s p x ret) (m.interpStore s p x ret') :=
  checkSPAlignment (store fun s' hs => h s' (hs.trans (eval_SP hm s p)))

theorem unscaledLoad {m : UnscaledAddrExpr} {s : MachineData}
    {p : Std.Rco Int64} {w : MemWidth} {ret ret' : w.type → MachineData → Effects}
    (h : ∀ x s', s'.regs.SP = s.regs.SP → KeepsSp v (ret x s') (ret' x s')) :
    KeepsSp v (m.interpLoad s p ret) (m.interpLoad s p ret') :=
  unscaledCheckSPAlignment (load h)

theorem unscaledStore {m : UnscaledAddrExpr} {s : MachineData}
    {p : Std.Rco Int64} {w : MemWidth} {x : w.type} {ret ret' : MachineData → Effects}
    (h : ∀ s', s'.regs.SP = s.regs.SP → KeepsSp v (ret s') (ret' s')) :
    KeepsSp v (m.interpStore s p x ret) (m.interpStore s p x ret') :=
  unscaledCheckSPAlignment (store h)

theorem addrOrLitLoad {m : AddrOrLit} (hm : AddrOrLit.writesSp m = false) {s : MachineData}
    {p : Std.Rco Int64} {w : MemWidth} {ret ret' : w.type → MachineData → Effects}
    (h : ∀ x s', s'.regs.SP = s.regs.SP → KeepsSp v (ret x s') (ret' x s')) :
    KeepsSp v (m.interpLoad s p ret) (m.interpLoad s p ret') := by
  rcases m with m | (_ | _)
  · exact interpLoad hm h
  · exact load h
  · exact h _ _ rfl

end KeepsSp

/-- **An instruction that does not write `sp` keeps it**, given its continuations keep it from
every state with `s`'s `sp`. -/
theorem Operation.interp_keepsSp [Kraken.Labels] [SymbolResolver] {w : RegWidth}
    (op : Operation w) (hop : Operation.writesSp op = false) (p : Std.Rco Int64)
    (s : MachineData) {next next' : MachineData → Effects}
    {jmp jmp' : Int64 → MachineData → Effects} {v : UInt64}
    (hn : ∀ s', s'.regs.SP = s.regs.SP → KeepsSp v (next s') (next' s'))
    (hj : ∀ a s', s'.regs.SP = s.regs.SP → KeepsSp v (jmp a s') (jmp' a s')) :
    KeepsSp v (op.interp p s next jmp) (op.interp p s next' jmp') := by
  have hz : ∀ {w} (r : RegOrZr w) (x : w.type) {t : MachineData}, t.regs.SP = s.regs.SP →
      KeepsSp v (next { t with regs := t.regs.setRegOrZr r x })
        (next' { t with regs := t.regs.setRegOrZr r x }) :=
    by intro _ r x t ht; exact hn _ ((SP_setRegOrZr t.regs r x).trans ht)
  have hsp : ∀ {w} (r : RegOrSp w) (x : w.type), RegOrSp.isSp r = false →
      KeepsSp v (next { s with regs := s.regs.setRegOrSp r x })
        (next' { s with regs := s.regs.setRegOrSp r x }) := by
    intro w r x hr
    rcases r with ⟨_ | _, _⟩
    · exact hn _ (by simp [SP_setXReg])
    · simp [RegOrSp.isSp] at hr
  cases op <;> simp only [Operation.interp, MachineData.setRegOrZr, MachineData.setRegOrSp] <;>
    simp only [Operation.writesSp] at hop
  all_goals first
    | exact hz _ _ rfl
    | exact hn _ rfl
    | exact hj _ _ rfl
    | exact hsp _ _ hop
    | exact hj _ _ (SP_setRegOrZr _ _ _)
    | exact KeepsSp.addrOrLitLoad hop fun _ _ hs => hz _ _ hs
    | exact KeepsSp.interpLoad hop fun _ _ hs => hz _ _ hs
    | exact KeepsSp.unscaledLoad fun _ _ hs => hz _ _ hs
    | exact KeepsSp.interpStore hop hn
    | exact KeepsSp.unscaledStore hn
    | exact KeepsSp.fail fun _ h => h
    | exact hn _ (SP_setRegOrZr _ _ _)
    | exact KeepsSp.checkSPAlignment (KeepsSp.load fun _ _ h1 => KeepsSp.load fun _ _ h2 =>
        hn _ (by simp only [SP_setRegOrZr]; exact h2.trans (h1.trans (KeepsSp.eval_SP hop s p))))
    | exact KeepsSp.checkSPAlignment (KeepsSp.store fun _ h1 => KeepsSp.store fun _ h2 =>
        hn _ (h2.trans (h1.trans (KeepsSp.eval_SP hop s p))))
    | (repeat' split) <;> first
        | exact hn _ rfl
        | exact hj _ _ rfl
        | exact hz _ _ rfl
        | exact KeepsSp.fail fun _ h => h
        | exact KeepsSp.undefined fun _ => hz _ _ rfl

/-- A directive that keeps `sp` keeps it, given its continuations do. -/
theorem Directive.interp_keepsSp [Kraken.Labels] [SymbolResolver] (d : Directive)
    (hd : Directive.keepsSp d = true) (s : MachineData) (p : Std.Rco Int64)
    {next next' : MachineData → Effects} {jmp jmp' : Int64 → MachineData → Effects}
    {v : UInt64}
    (hn : ∀ s', s'.regs.SP = s.regs.SP → KeepsSp v (next s') (next' s'))
    (hj : ∀ a s', s'.regs.SP = s.regs.SP → KeepsSp v (jmp a s') (jmp' a s')) :
    KeepsSp v (d.interp s p next jmp) (d.interp s p next' jmp') := by
  cases d with
  | instr i =>
    simp only [Directive.keepsSp, Bool.not_eq_eq_eq_not, Bool.not_true] at hd
    exact fun P hP => Operation.interp_keepsSp i.operation hd p s hn hj P hP
  | label _ => exact hn _ rfl
  | byteArray bs =>
    simp only [Directive.interp]
    split
    · exact hn _ rfl
    · exact KeepsSp.fail fun _ h => h
  | word n e =>
    cases n
    · exact hn _ rfl
    · exact KeepsSp.fail fun _ h => h

/-- `d`, with an instruction that may write `sp` replaced by `udf #0`: the same kind of directive
(so the same size at every layout), which keeps `sp` and never completes a step. -/
def spFree (d : Directive) : Directive :=
  if Directive.keepsSp d then d else .instr ⟨.W64, .UDF 0⟩

/-- `spFree` on a sized directive. -/
def spFreeSized (c : Kraken.Sized Directive) : Kraken.Sized Directive :=
  { c with directive := spFree c.directive }

theorem spFree_of_keepsSp {d : Directive} (h : Directive.keepsSp d = true) : spFree d = d := by
  simp [spFree, h]

/-- Directives keep `sp` with every instruction that may write it replaced (`spFree`): a run of
the replaced directives is one of the originals. -/
theorem Directives.interp_spFree [Kraken.Labels] [SymbolResolver]
    (ds : List (Kraken.Sized Directive)) (s : MachineData) (pc : Int64)
    {ret : Int64 → MachineData → Effects} {v : UInt64}
    (hret : ∀ a s', s'.regs.SP = s.regs.SP → KeepsSp v (ret a s') (ret a s')) :
    KeepsSp v (Directives.interp (ds.map spFreeSized) s pc ret) (Directives.interp ds s pc ret) := by
  induction ds generalizing s pc with
  | nil => exact hret pc s rfl
  | cons c ds ih =>
    simp only [List.map_cons, Directives.interp, spFreeSized]
    by_cases hc : Directive.keepsSp c.directive = true
    · rw [spFree_of_keepsSp hc]
      exact Directive.interp_keepsSp c.directive hc s _
        (fun s' hs => ih s' _ fun a s'' hs' => hret a s'' (hs'.trans hs)) hret
    · simp only [spFree, hc]
      exact KeepsSp.fail fun _ h => h

/-- Directives that keep `sp` keep it, given the final continuation does. -/
theorem Directives.interp_keepsSp [Kraken.Labels] [SymbolResolver]
    (ds : List (Kraken.Sized Directive)) (hds : ∀ c ∈ ds, Directive.keepsSp c.directive = true)
    (s : MachineData) (pc : Int64) {ret : Int64 → MachineData → Effects} {v : UInt64}
    (hret : ∀ a s', s'.regs.SP = s.regs.SP → KeepsSp v (ret a s') (ret a s')) :
    KeepsSp v (Directives.interp ds s pc ret) (Directives.interp ds s pc ret) := by
  have : ds.map spFreeSized = ds := (List.map_congr_left fun c hc => by
    simp only [spFreeSized, spFree_of_keepsSp (hds c hc), id]).trans (List.map_id ds)
  have h := Directives.interp_spFree ds s pc hret
  rwa [this] at h

/-! ## Steps that keep `sp` -/

/-- `e` with every instruction that may write `sp` replaced (`spFree`). -/
def spFreeExec (e : Executable) : Executable :=
  { e with program := e.program.map spFreeSized }

theorem addrOf_spFreeExec (e : Executable) (n : Nat) : (spFreeExec e).addrOf n = e.addrOf n := by
  simp only [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore, spFreeExec, ← List.map_take,
    List.map_map]
  rfl

theorem withAddresses_spFreeExec (e : Executable) :
    (spFreeExec e).withAddresses =
      e.withAddresses.map fun x => { x with directive := spFree x.directive } := by
  have hp : (spFreeExec e).program = e.program.map spFreeSized := rfl
  rw [Kraken.Executable.withAddresses_eq_mapIdx, Kraken.Executable.withAddresses_eq_mapIdx, hp]
  refine List.ext_getElem? fun k => ?_
  simp only [List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
  cases e.program[k]? <;> simp [addrOf_spFreeExec, spFreeSized]

theorem directivesAtAddress_spFreeExec (e : Executable) (a : Int64) :
    (spFreeExec e).directivesAtAddress a = (e.directivesAtAddress a).map spFreeSized := by
  simp only [Kraken.Executable.directivesAtAddress, withAddresses_spFreeExec, List.dropWhile_map,
    List.takeWhile_map, List.map_map]
  rfl

theorem isLabel_spFree (d : Directive) (l : Kraken.Label) :
    (spFree d).isLabel l = d.isLabel l := by
  unfold spFree
  split
  · rfl
  · rename_i h
    cases d <;> simp_all [Directive.keepsSp, Kraken.Directive.isLabel]

theorem labels_spFreeExec (e : Executable) : (spFreeExec e).labels = e.labels := by
  simp only [Kraken.Executable.labels, withAddresses_spFreeExec, List.findSome?_map]
  congr
  funext l
  congr
  funext x
  simp only [Function.comp_def, isLabel_spFree]

theorem withResolver_spFreeExec (e : Executable) (R : SymbolResolver) :
    Executable.withResolver (spFreeExec e) R = spFreeExec (Executable.withResolver e R) := rfl

/-- **One step keeps `sp`** at a state whose directives (those at its `pc`) keep `sp`: the
local form, for a unit that writes `sp` elsewhere. -/
theorem step1_keepsSp_at {e : Executable} {st : MachineState}
    (he : ∀ c ∈ e.directivesAtAddress st.pc, Directive.keepsSp c.directive = true)
    {P : MachineState → Prop} (h : step1 e st P) :
    step1 e st (fun st' => P st' ∧ st'.data.regs.SP = st.data.regs.SP) :=
  @Directives.interp_keepsSp e.labels e.resolver (e.directivesAtAddress st.pc) he
    st.data st.pc (fun pc s => .done ⟨s, pc⟩) st.data.regs.SP (fun _ _ hs => KeepsSp.done hs) P h

/-- **One step keeps `sp`** at every state, if every directive at every address does (off the
program's directives the step changes nothing). -/
theorem step1_keepsSp {e : Executable}
    (he : ∀ pc, ∀ c ∈ e.directivesAtAddress pc, Directive.keepsSp c.directive = true)
    (st : MachineState) {P : MachineState → Prop} (h : step1 e st P) :
    step1 e st (fun st' => P st' ∧ st'.data.regs.SP = st.data.regs.SP) :=
  step1_keepsSp_at (he st.pc) h

/-- **A step at directives that keep `sp`, from an aligned state, is an aligned step** that
keeps `sp`. -/
theorem alignedStep_of_keepsSp_at {e : Executable} {st : MachineState}
    (he : ∀ c ∈ e.directivesAtAddress st.pc, Directive.keepsSp c.directive = true)
    (ha : SpAligned st.data) {P : MachineState → Prop} (h : step1 e st P) :
    alignedStep e st (fun st' => P st' ∧ st'.data.regs.SP = st.data.regs.SP) :=
  ⟨ha, step1_keepsSp_at he h⟩

/-- **A step of `spFreeExec e` is one of `e` that keeps `sp`**, at every state. -/
theorem step1_spFree {e : Executable} (st : MachineState) {P : MachineState → Prop}
    (h : step1 (spFreeExec e) st P) :
    step1 e st (fun st' => P st' ∧ st'.data.regs.SP = st.data.regs.SP) := by
  simp only [step1, Executable.step, directivesAtAddress_spFreeExec] at h ⊢
  rw [labels_spFreeExec] at h
  exact @Directives.interp_spFree e.labels e.resolver (e.directivesAtAddress st.pc)
    st.data st.pc (fun pc s => .done ⟨s, pc⟩) st.data.regs.SP (fun _ _ hs => KeepsSp.done hs) P h

/-- The directives at every address of a program that keeps `sp` keep `sp`. -/
theorem keepsSp_directivesAtAddress {p : Kraken.AArch64.Program} [Layout p]
    (hp : keepsSpB p = true) (pc : Int64) :
    ∀ c ∈ p.toExecutable.directivesAtAddress pc, Directive.keepsSp c.directive = true := by
  intro c hc
  obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
  exact List.all_eq_true.mp hp _ (List.getElem_mem _)

/-! ## Aligned runs -/

/-- **A run whose steps keep `sp` is aligned**: a run of `step1 e'`, each of whose steps is one of
`e` that keeps `sp` (`e' = e` for a program that keeps `sp`; `e' = spFreeExec e` in general), from
a state whose `sp` is aligned, is an aligned run of `e`, ending with `sp` unchanged. -/
theorem eventually_aligned {e e' : Executable}
    (he : ∀ st (P : MachineState → Prop), step1 e' st P →
      step1 e st (fun st' => P st' ∧ st'.data.regs.SP = st.data.regs.SP))
    {post : MachineState → Prop} {init : MachineState} (h : Eventually (step1 e') post init)
    (ha : SpAligned init.data) :
    Eventually (alignedStep e) (fun st => post st ∧ st.data.regs.SP = init.data.regs.SP) init := by
  suffices ∀ v, v.toBitVec.toNat % 16 = 0 → init.data.regs.SP = v →
      Eventually (alignedStep e) (fun st => post st ∧ st.data.regs.SP = v) init from
    this _ ha rfl
  intro v hv
  clear ha
  induction h with
  | done s hp => exact fun hs => .done s ⟨hp, hs⟩
  | step s mid hstep _ ih =>
    intro hs
    exact .step s _ ⟨by simpa only [SpAligned, hs] using hv, he s mid hstep⟩
      fun st ⟨hm, hsp⟩ => ih st hm (hsp.trans hs)

/-- **A guarded run is aligned where its code keeps `sp`** (the local lift, in the unit itself):
a run of `step1 e` each of whose steps is taken from a state satisfying `G` (a call guard, the
avoidance of a stop, an `Always` invariant), where `G` implies that the directives at the state's
`pc` keep `sp`, from an aligned state, is an aligned run of the same `e` whose steps still satisfy
`G`, ending with `sp` unchanged. `e` may write `sp` at other addresses (a prologue). -/
theorem eventually_aligned_guarded {e : Executable} (G : MachineState → Prop)
    (hloc : ∀ st, G st → ∀ c ∈ e.directivesAtAddress st.pc, Directive.keepsSp c.directive = true)
    {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (fun st P => G st ∧ step1 e st P) post init) (ha : SpAligned init.data) :
    Eventually (fun st P => G st ∧ alignedStep e st P)
      (fun st => post st ∧ st.data.regs.SP = init.data.regs.SP) init := by
  suffices ∀ v, v.toBitVec.toNat % 16 = 0 → init.data.regs.SP = v →
      Eventually (fun st P => G st ∧ alignedStep e st P)
        (fun st => post st ∧ st.data.regs.SP = v) init from
    this _ ha rfl
  intro v hv
  clear ha
  induction h with
  | done s hp => exact fun hs => .done s ⟨hp, hs⟩
  | step s mid hstep _ ih =>
    intro hs
    exact .step s _ ⟨hstep.1, alignedStep_of_keepsSp_at (hloc s hstep.1)
      (by simpa only [SpAligned, hs] using hv) hstep.2⟩
      fun st ⟨hm, hsp⟩ => ih st hm (hsp.trans hs)

/-- **The guarded runs until `stop`** (`gstepUntil`) of `machine` are those of `alignedMachine`,
from an aligned state, given a run-local invariant `I` that every step's state satisfies and that
puts the pc at directives that keep `sp` (say, the call sequence's instructions). `I` is separate
from `stop`, so the unit may write `sp` elsewhere (a prologue the run never reaches); `stop`, the
call guard and `I` are kept in the aligned run. -/
theorem gstepUntil_aligned {e : Executable} {A : MachineData → Prop}
    {stop : MachineState → Prop} (I : MachineState → Prop)
    (hloc : ∀ st, I st → ∀ c ∈ e.directivesAtAddress st.pc,
      Directive.keepsSp c.directive = true)
    {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (fun st P => I st ∧ gstepUntil machine A e stop st P) post init)
    (ha : SpAligned init.data) :
    Eventually (fun st P => I st ∧ gstepUntil alignedMachine A e stop st P)
      (fun st => post st ∧ st.data.regs.SP = init.data.regs.SP) init :=
  Eventually.mono_trans (fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
    (eventually_aligned_guarded (fun st => I st ∧ ¬ stop st ∧ CallGuard machine A e st)
      (fun st h => hloc st h.1)
      (Eventually.mono_trans (fun _ _ h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩) h) ha)

/-- **A verified fragment that keeps `sp` runs aligned**: from an aligned state (`SpAligned` is
added to the precondition) its runs are aligned runs, ending with `sp` unchanged (added to the
postcondition). -/
def Verified.toAligned {G : Type} (f : Verified G) (h : keepsSpB f.prog = true) :
    VerifiedAsm.Verified alignedMachine G where
  toFragment := f.toFragment
  pre l g s := f.pre l g s ∧ SpAligned s
  post l g s s' := f.post l g s s' ∧ s'.regs.SP = s.regs.SP
  closed := f.closed
  spec l g s hs :=
    eventually_weaken _ _ _ _ (fun _ ⟨⟨hpc, hp, hc⟩, hsp⟩ => ⟨hpc, ⟨hp, hsp⟩, hc⟩)
      (eventually_aligned (fun st _ => step1_keepsSp (keepsSp_directivesAtAddress h) st)
        (f.spec l g s hs.1) hs.2)

/-! ## Linked fragments

A linked fragment's runs are over every unit `W` that contains it, so they may run `W`'s other
instructions. The unit `W.map spFree`, with the same layout, contains the fragment unchanged
(`Sub.spFree`), so the fragment's spec applies to it, and its runs are runs of `W` that keep
`sp` (`step1_spFree`). -/

section Linked

variable (W : Kraken.AArch64.Program)

/-- The layout of `W` on `W.map spFree`. -/
@[instance_reducible]
def spFreeLayout [l : Layout W] : Layout (W.map spFree) where
  start := l.start
  instrSize := l.instrSize
  instrSize_pos := l.instrSize_pos

theorem size_spFreeLayout [l : Layout W] (i : Nat) :
    (spFreeLayout W).size i = l.size i := by
  unfold Kraken.Layout.size
  rw [List.getElem?_map]
  cases W[i]? with
  | none => rfl
  | some d =>
    cases d with
    | instr x =>
      simp only [Option.map_some, spFree, Directive.keepsSp]
      by_cases hw : (!Operation.writesSp x.operation) = true <;> simp only [hw, ↓reduceIte] <;> rfl
    | _ => rfl

theorem toExecutable_spFree [l : Layout W] :
    @Kraken.Program.toExecutable _ _ (W.map spFree) (spFreeLayout W) =
      spFreeExec W.toExecutable := by
  simp only [Kraken.Program.toExecutable, Kraken.Layout.apply, spFreeExec]
  congr 1
  refine List.ext_getElem? fun k => ?_
  simp only [List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
  cases W[k]? <;> simp [spFreeSized, size_spFreeLayout]

theorem programSize_spFree [l : Layout W] :
    @Kraken.Program.size _ _ (W.map spFree) (spFreeLayout W) = Kraken.Program.size W := by
  simp only [Kraken.Program.size]
  congr 1
  refine List.ext_getElem? fun k => ?_
  simp only [List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
  cases W[k]? with
  | none => rfl
  | some _ => exact congrArg some (size_spFreeLayout W k)

theorem labels_spFree : Kraken.Program.labels (W.map spFree) = Kraken.Program.labels W := by
  simp only [Kraken.Program.labels, List.filterMap_map]
  congr 1
  funext d
  cases d with
  | instr x =>
    simp only [Function.comp_def, spFree, Directive.keepsSp]
    by_cases hw : (!Operation.writesSp x.operation) = true <;> simp only [hw, ↓reduceIte] <;> rfl
  | _ => rfl

/-- The well-formed layout of `W` on `W.map spFree`. -/
@[instance_reducible]
def spFreeWF [l : WellFormedLayout W] : WellFormedLayout (W.map spFree) where
  toLayout := spFreeLayout W
  no_overflow := by rw [programSize_spFree]; exact l.no_overflow
  unique_labels := by rw [labels_spFree]; exact l.unique_labels

variable {W}

/-- `W.map spFree` contains a fragment that keeps `sp` wherever `W` does. -/
theorem Sub.spFree {p : Kraken.AArch64.Program} [Layout p] [Layout W] {i : Nat}
    (hp : keepsSpB p = true) (h : Sub p W i) :
    @Sub _ _ p _ (W.map AArch64Asm.spFree) (spFreeLayout W) i := by
  letI := spFreeLayout W
  have hkeep : ∀ pc, ∀ c ∈ p.toExecutable.directivesAtAddress pc, spFreeSized c = id c :=
    fun _ c hc => by
      simp only [spFreeSized, spFree_of_keepsSp (keepsSp_directivesAtAddress hp _ c hc), id]
  refine ⟨by simpa using h.bound, fun k hk => ?_, ?_, fun pc hpc => ?_, fun pc hpc => ?_,
    fun k hk => ?_⟩
  · rw [List.getElem?_map, h.get k hk, List.getElem?_eq_getElem hk, Option.map_some,
      spFree_of_keepsSp (List.all_eq_true.mp hp _ (List.getElem_mem _))]
  · rw [toExecutable_spFree, labels_spFreeExec]; exact h.labels
  · obtain ⟨off, hoff, rfl⟩ := h.contains pc hpc
    exact ⟨off, by rw [programSize_spFree]; exact hoff, rfl⟩
  · obtain ⟨pre, heq, hz⟩ := h.dirs pc hpc
    refine ⟨pre.map spFreeSized, ?_, fun c hc => ?_⟩
    · rw [toExecutable_spFree, directivesAtAddress_spFreeExec, heq, List.map_append,
        List.map_congr_left (hkeep pc), List.map_id]
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact hz c' hc'
  · rw [toExecutable_spFree, addrOf_spFreeExec]; exact h.addr k hk

end Linked

/-- **A linked fragment that keeps `sp` runs aligned**: in every unit `W` that contains it, linked
against every resolver, from an aligned state its runs are aligned runs of `W`, ending with `sp`
unchanged. (There is no `ResolverMachine alignedMachine`, so this is the aligned form of
`Linked.spec`, not a `Linked alignedMachine`.) -/
theorem Linked.toAligned {G : Type} (f : Linked G) (h : keepsSpB f.prog = true)
    (R : SymbolResolver) (W : Kraken.AArch64.Program) [WellFormedLayout W] (i : Nat)
    (lv : WellFormedLayout f.prog) (hsub : @Sub _ _ f.prog lv.toLayout W _ i)
    (A : Kraken.Label → Int64) (g : G) (hres : Resolves W f.externs A) (s : MachineData)
    (hpre : f.pre lv A g s) (ha : SpAligned s) :
    Eventually (alignedStep (Executable.withResolver W.toExecutable R))
      (fun st => (f.post lv A g s st ∧ Clobbers.Agree f.clobbers s st.data) ∧
        st.data.regs.SP = s.regs.SP)
      ⟨s, W.toExecutable.addrOf i⟩ := by
  letI := lv
  letI := spFreeWF W
  have hres' : Resolves (W.map spFree) f.externs A := fun l hl => by
    rw [toExecutable_spFree, labels_spFreeExec]; exact hres l hl
  have hrun := f.spec R (W.map spFree) i lv (Sub.spFree h hsub) A g hres' s hpre
  change Eventually (step1 (Executable.withResolver
    (@Kraken.Program.toExecutable _ _ (W.map spFree) (spFreeLayout W)) R)) _
    ⟨s, (@Kraken.Program.toExecutable _ _ (W.map spFree) (spFreeLayout W)).addrOf i⟩ at hrun
  rw [toExecutable_spFree, addrOf_spFreeExec, withResolver_spFreeExec] at hrun
  exact eventually_aligned (fun st _ => step1_spFree st) hrun ha

end AArch64Asm
