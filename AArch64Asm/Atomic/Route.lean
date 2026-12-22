/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.Spec
public import AArch64Asm.Atomic.Loop
public import AArch64Asm.Atomic.Wide
public import AArch64Asm.Atomic.Mapping
public import AArch64Asm.Link.LibAtomic
import all Kraken.Separation

/-!
# Atomics on AArch64: one route from an accepted request to its named contract

Every request the checked constructors accept reaches its contract by one route (milestone 20,
step 20.20a, "A3"), for every inline block (1 to 8 bytes, the fences, and 16 bytes) and for the
libatomic calls.

* **The named specifications** (`InlineSpec.named`): for each operation, its ghost type,
  precondition and postcondition, as `CodeStep`'s and `Wide`'s named predicates. They depend on
  neither the path nor the layout:

  | operation | ghost | precondition | postcondition |
  |---|---|---|---|
  | load | `CellG w.mem` | `CellG.Holds` | `LoadPost` |
  | store | `CellG w.mem` | `CellG.Holds` | `StorePost` |
  | exchange | `CellG w.mem` | `CellG.HoldsX` | `ExchangePost` |
  | fetch-op | `CellG w.mem` | `CellG.HoldsX` | `FetchOpPost` |
  | strong compare-exchange | `CasG w.mem` | `CasG.Holds` | `CasPost` |
  | weak compare-exchange | `CasG w.mem` | `CasG.Holds` | `CasWeakPost` |
  | fence | `Unit` | `True` | `s' = s` |
  | 16-byte load | `CellG .W128` | `CellG.HoldsX` | `Load16Post` |
  | 16-byte store | `CellG .W128` | `CellG.HoldsX` | `Store16Post` |
  | 16-byte exchange | `CellG .W128` | `CellG.HoldsX` | `Exchange16Post` |
  | 16-byte fetch-op | `CellG .W128` | `CellG.HoldsX` | `FetchOp16Post` |
  | 16-byte compare-exchange, strong and weak | `CasG .W128` | `CasG.Holds` | `Cas16Post` |

  Every 16-byte row needs `HoldsX` (the object not UNKNOWN), the loads and stores included,
  since every 16-byte code may write the object; the weak 16-byte compare-exchange emits the
  strong sequence, so it has the strong postcondition.
* **The route** (`InlineBlock.contract`): every block has a `BlockContract`, either a
  `Verified` contract or a `Progressing` one with the rely `FinFail`. Either way its fragment is
  the block's (`hf`), and its precondition and postcondition are the named ones, at every layout
  (`hpre`, `hpost`; a `Progressing` postcondition is the named one of the final state's data). A
  `Progressing` contract also has the default first stop, the end of the code (`hstop`), and
  requires nothing of the resolver (`hreq`), so its guarantee is not conditional on either. A
  contract with any other precondition does not fit the type, so no vacuous precondition can be
  substituted. The contracts are `Atomic.Spec`'s, `Atomic.Loop`'s and `Atomic.Wide`'s, built
  from the block's own validity.
* **The proof kind** (`kindTable`, `kindTable16`, `kindOf`, `contract_kind`) is a table over
  the roster's keys, stated on its own: narrow, `Progressing` exactly for the exclusive retry
  loops (exchange and the strong compare-exchange without `lse`, fetch-op without `lse` or for
  nand); 16 bytes, `Progressing` exactly without `lse`. It is not the shape table's back edge.
  On the narrow roster the two agree on every row (`kind_backEdge`): the weak exclusive
  compare-exchange has neither. On the 16-byte roster they differ exactly on the guess rows
  (`kind16_backEdge`, `Key16.guess`): an LSE store, exchange or fetch-op is a `casp` loop, with
  a back edge, and `Verified`. So a block's contract is `Progressing` exactly when its shape has
  a back edge, except on the guess rows (`contract_backEdge`).
* **The program, roles and clobbers** are the shape table's (`contract_prog`, `contract_roles`,
  `contract_clobbers`), from `Mapping.prog_eq`, `roles_eq` and `clobbers_eq`. Each contract's
  `Clobbers.Agree` relates the entry and exit states in the model: the registers outside the
  clobbers, and `sp`, NZCV, the monitor and the UNKNOWN bytes where not clobbered, are as at
  entry, and so are `pauth` and `tpidr_el0`. It says nothing about the known data memory, which
  the named postcondition's frame describes, or about the program counter. The monitor it keeps
  is Kraken's sequential model: under the monitor relation of the section Linux EL0 platform of
  docs/ASM-aarch64.md (#178), the hardware may drop a reservation the model keeps.
* **Non-vacuity** (`pre_sat`): every block's named precondition holds of some ghost and
  state. The lemmas are stronger: at every width (16 bytes included) and for every value of the
  object (and of the expected slot), a canonical state meets it (`holdsX_sat`, `holds_sat`, `casHolds_sat`): the object (and the slot)
  as cells in an otherwise empty memory, at aligned untagged addresses held by the base
  registers. A compare-exchange's needs its two base registers distinct, which every accepted
  request has (`InlineSpec.Valid`).
* **libatomic** (`libRoute`): for every libatomic call (`LibCall`, which is exactly what
  `libCall` accepts, `libCall_eq_ok_iff`) whose link premises (`Call26At`, `Veneer`) and caller
  premises (`BuffersOk`, `Ready`, `MemApart`, the operands' lengths) hold, the setup (`setupV`)
  and the linked `bl` reach the entry point (`Link.libCall_through`), where its named callee
  contract (`LibSpec.Callee`: `LoadRet`, `StoreRet`, `ExchangeRet` or `CasRet`) can be met (the
  `*Ret_exists` theorems), and every return meeting it is back in the caller with the named
  outcome (`LibSpec.After`). Those premises are not implied by acceptance: `BuffersOk` can be
  unsatisfiable for an accepted call (`Atomic.Lib`, "Soundness of the per-base span rule"), so
  the callee witness shows non-vacuity only once they hold. The
  callee contract is a premise of the inner implication only, as in `Link.load_through` and the
  others: that GCC's libatomic meets it is a platform assumption, tested by step 20.20b.
* **Not here.** The byte bridge of a `Progressing` contract to the decoded instructions of a
  link image, which needs the bytes module's directive-by-directive equality (step 20.20a,
  "A4"), lifted to raw runs.
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Stack
open VerifiedAsm
open VerifiedAsm.Atomic

@[expose] public section

namespace AArch64Asm.Atomic

/-! ## The named specifications -/

/-- **A named specification**: a ghost type, a precondition and a postcondition, independent of
the path and the layout. -/
structure NamedSpec where
  G : Type
  pre : G → MachineData → Prop
  post : G → MachineData → MachineData → Prop

/-- **The named specification of a request** (the table in the module documentation).
It is written from `CodeStep`'s predicates, not from the contracts. -/
def InlineSpec.named : InlineSpec → NamedSpec
  | .load w _ a dst =>
    ⟨CellG w.mem, fun g s => g.Holds (xval s a) s, fun g s s' => LoadPost w g dst s s'⟩
  | .store w _ a src =>
    ⟨CellG w.mem, fun g s => g.Holds (xval s a) s, fun g s s' => StorePost w g a src s s'⟩
  | .exchange w _ a src res _ _ =>
    ⟨CellG w.mem, fun g s => g.HoldsX (xval s a) s,
      fun g s s' => ExchangePost w g a src res s s'⟩
  | .fetchOp w op _ a src res _ _ _ =>
    ⟨CellG w.mem, fun g s => g.HoldsX (xval s a) s,
      fun g s s' => FetchOpPost w op g a src res s s'⟩
  | .compareExchange w false _ _ a e des _ obs _ res _ _ _ =>
    ⟨CasG w.mem, fun g s => g.Holds (xval s a) (xval s e) s,
      fun g s s' => CasPost w g a e des obs res s s'⟩
  | .compareExchange w true _ _ a e des _ obs _ res _ _ _ =>
    ⟨CasG w.mem, fun g s => g.Holds (xval s a) (xval s e) s,
      fun g s s' => CasWeakPost w g a e des obs res s s'⟩
  | .fence _ => ⟨Unit, fun _ _ => True, fun _ s s' => s' = s⟩
  | .load16 _ a dst _ _ =>
    ⟨CellG .W128, fun g s => g.HoldsX (xval s a) s, fun g s s' => Load16Post g dst s s'⟩
  | .store16 _ a src _ _ _ _ =>
    ⟨CellG .W128, fun g s => g.HoldsX (xval s a) s, fun g s s' => Store16Post g a src s s'⟩
  | .exchange16 _ a src res _ _ _ =>
    ⟨CellG .W128, fun g s => g.HoldsX (xval s a) s,
      fun g s s' => Exchange16Post g a src res s s'⟩
  | .fetchOp16 op _ a src res _ _ _ _ =>
    ⟨CellG .W128, fun g s => g.HoldsX (xval s a) s,
      fun g s s' => FetchOp16Post op g a src res s s'⟩
  | .compareExchange16 _ _ _ a e des _ obs _ _ res _ _ =>
    ⟨CasG .W128, fun g s => g.Holds (xval s a) (xval s e) s,
      fun g s s' => Cas16Post g a e des obs res s s'⟩

/-- The block's named specification. -/
abbrev InlineBlock.named (b : InlineBlock) : NamedSpec := b.spec.named

/-! ## The route -/

section

variable [PACFunction]

/-- **A block's contract**: `Verified`, or `Progressing` with the rely `FinFail`, on the
block's fragment (`hf`), with the named precondition and postcondition at every layout. A
`Progressing` contract's postcondition is the named one of the final state's data, its first
stop is the end of its code, and it requires nothing of the resolver. -/
inductive BlockContract (b : InlineBlock) : Type where
  | verified (V : Verified b.named.G) (hf : V.toFragment = b.toFragment)
      (hpre : ∀ l g s, V.pre l g s ↔ b.named.pre g s)
      (hpost : ∀ l g s s', V.post l g s s' ↔ b.named.post g s s')
  | progressing (P : Progressing machine b.named.G) (hf : P.toFragment = b.toFragment)
      (hpre : ∀ l g s, P.pre l g s ↔ b.named.pre g s)
      (hpost : ∀ l g s (t : MachineState), P.post l g s t ↔ b.named.post g s t.data)
      (hstop : ∀ l g, P.stop l g = atEnd (M := machine) P.prog l)
      (hreq : ∀ R, P.req R)

end

namespace BlockContract

variable [PACFunction] {b : InlineBlock}

/-- The contract is `Progressing`. -/
def isProgressing : BlockContract b → Bool
  | .verified .. => false
  | .progressing .. => true

/-- The contract's fragment. -/
def toFragment : BlockContract b → VerifiedAsm.Fragment aarch64 Clobbers
  | .verified V .. => V.toFragment
  | .progressing P .. => P.toFragment

/-- The contract's fragment is the block's. -/
theorem toFragment_eq (C : BlockContract b) : C.toFragment = b.toFragment := by
  cases C with
  | verified _ hf => exact hf
  | progressing _ hf => exact hf

end BlockContract

/-- A fetch-op that is not an LSE `ld<op>` is the exclusive loop (`fetchOpP`'s premise). -/
theorem not_lse_nand {p : Path} {op : RmwOp} (h : ¬(p.lse = true ∧ op ≠ .nand)) :
    p.lse = false ∨ op = .nand := by
  cases hl : p.lse
  · exact .inl rfl
  · exact .inr (Classical.not_not.mp fun hn => h ⟨hl, hn⟩)

section

variable [PACFunction]

/-- **The route**: every block's contract, built from the block's own validity: the contracts
of `Atomic.Spec` (`loadV`, `storeV`, `fenceV`, `exchangeV`, `fetchOpV`, `casV`, `casWeakV`),
`Atomic.Loop` (`exchangeP`, `fetchOpP`, `compareExchangeP`) and `Atomic.Wide` (`load16V` …
`compareExchange16V` on `lse`, `load16P` … `compareExchange16P` otherwise). Each `hpre` and
`hpost` is `Iff.rfl`: the contracts' predicates are the named ones. -/
def InlineBlock.contract : (b : InlineBlock) → BlockContract b
  | ⟨p, .load w o a dst, hv⟩ =>
    .verified (loadV p w o a dst hv) rfl (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl)
  | ⟨p, .store w o a src, hv⟩ =>
    .verified (storeV p w o a src hv) rfl (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl)
  | ⟨p, .fence o, hv⟩ =>
    .verified (fenceV p o hv) rfl (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl)
  | ⟨p, .exchange w o a src res st retry, hv⟩ =>
    if hp : p.lse = true then
      .verified (exchangeV p hp w o a src res st retry hv) rfl (fun _ _ _ => .rfl)
        (fun _ _ _ _ => .rfl)
    else
      .progressing (exchangeP p (Bool.of_not_eq_true hp) w o a src res st retry hv) rfl
        (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl) (fun _ _ => rfl) (fun _ => trivial)
  | ⟨p, .fetchOp w op o a src res tmp st retry, hv⟩ =>
    if hp : p.lse = true ∧ op ≠ .nand then
      .verified (fetchOpV p hp.1 w op hp.2 o a src res tmp st retry hv) rfl
        (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl)
    else
      .progressing (fetchOpP p w op (not_lse_nand hp) o a src res tmp st retry hv) rfl
        (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl) (fun _ _ => rfl) (fun _ => trivial)
  | ⟨p, .compareExchange w true sOrd fOrd a e des exp obs st res retry fail done, hv⟩ =>
    .verified (casWeakV p w sOrd fOrd a e des exp obs st res retry fail done hv) rfl
      (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl)
  | ⟨p, .compareExchange w false sOrd fOrd a e des exp obs st res retry fail done, hv⟩ =>
    if hp : p.lse = true then
      .verified (casV p hp w sOrd fOrd a e des exp obs st res retry fail done hv) rfl
        (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl)
    else
      .progressing
        (compareExchangeP p (Bool.of_not_eq_true hp) w sOrd fOrd a e des exp obs st res retry
          fail done hv) rfl
        (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl) (fun _ _ => rfl) (fun _ => trivial)
  | ⟨p, .load16 o a dst st retry, hv⟩ =>
    if hp : p.lse = true then
      .verified (load16V p hp o a dst st retry hv) rfl (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl)
    else
      .progressing (load16P p (Bool.of_not_eq_true hp) o a dst st retry hv) rfl
        (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl) (fun _ _ => rfl) (fun _ => trivial)
  | ⟨p, .store16 o a src obs cpy st retry, hv⟩ =>
    if hp : p.lse = true then
      .verified (store16V p hp o a src obs cpy st retry hv) rfl (fun _ _ _ => .rfl)
        (fun _ _ _ _ => .rfl)
    else
      .progressing (store16P p (Bool.of_not_eq_true hp) o a src obs cpy st retry hv) rfl
        (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl) (fun _ _ => rfl) (fun _ => trivial)
  | ⟨p, .exchange16 o a src res cpy st retry, hv⟩ =>
    if hp : p.lse = true then
      .verified (exchange16V p hp o a src res cpy st retry hv) rfl (fun _ _ _ => .rfl)
        (fun _ _ _ _ => .rfl)
    else
      .progressing (exchange16P p (Bool.of_not_eq_true hp) o a src res cpy st retry hv) rfl
        (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl) (fun _ _ => rfl) (fun _ => trivial)
  | ⟨p, .fetchOp16 op o a src res tmp cpy st retry, hv⟩ =>
    if hp : p.lse = true then
      .verified (fetchOp16V p hp op o a src res tmp cpy st retry hv) rfl (fun _ _ _ => .rfl)
        (fun _ _ _ _ => .rfl)
    else
      .progressing (fetchOp16P p (Bool.of_not_eq_true hp) op o a src res tmp cpy st retry hv)
        rfl (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl) (fun _ _ => rfl) (fun _ => trivial)
  | ⟨p, .compareExchange16 weak sOrd fOrd a e des exp obs new st res retry done, hv⟩ =>
    if hp : p.lse = true then
      .verified
        (compareExchange16V p hp weak sOrd fOrd a e des exp obs new st res retry done hv) rfl
        (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl)
    else
      .progressing
        (compareExchange16P p (Bool.of_not_eq_true hp) weak sOrd fOrd a e des exp obs new st res
          retry done hv) rfl
        (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl) (fun _ _ => rfl) (fun _ => trivial)

/-! ## The proof kind -/

/-- **The proof kind of a narrow key**: `Progressing` (`true`) exactly for the exclusive retry
loops: exchange and the strong compare-exchange without `lse`, and fetch-op without `lse` or for
nand (which has no LSE form). Written from the Arm mapping, not from the contracts. -/
def kindTable (k : Key) : Bool :=
  match k.op with
  | .exchange | .casStrong => !k.path.lse
  | .fetch op => !k.path.lse || op == .nand
  | .load | .store | .casWeak | .fence => false

/-- **The proof kind of a 16-byte key**: `Progressing` exactly without `lse`, where every
operation is an exclusive pair loop (`ld{a}xp`/`st{l}xp`). On `lse` every 16-byte block is a
`casp`, alone or in a loop on an `ldp` guess, which the sequential model proves `Verified`. -/
def kindTable16 (k : Key16) : Bool := !k.path.lse

/-- The proof kind of a request on a path, at its key: narrow or 16-byte (as `Mapping.shapeOf`
picks the shape table). -/
def kindOf (p : Path) (s : InlineSpec) : Bool :=
  if s.narrow then kindTable (keyOf p s) else kindTable16 (key16Of p s)

/-- **The contract's kind is the table's**, at the block's key. -/
theorem contract_kind (b : InlineBlock) :
    b.contract.isProgressing = kindOf b.path b.spec := by
  obtain ⟨⟨lse, rcpc⟩, s, hv⟩ := b
  cases s with
  | fetchOp w op =>
    cases lse <;> cases rcpc <;> cases op <;> rfl
  | compareExchange w weak =>
    cases lse <;> cases rcpc <;> cases weak <;> rfl
  | fetchOp16 op =>
    cases lse <;> cases rcpc <;> cases op <;> rfl
  | _ => cases lse <;> cases rcpc <;> rfl

end

/-- **The kind agrees with the shape table's back edges on every narrow roster row**: a narrow
block retries exactly when its code branches back. The weak exclusive compare-exchange has
neither: its failed store-exclusive exits through `fail`. -/
theorem kind_backEdge : ∀ k ∈ roster, kindTable k = (Mapping.armShape k).backEdge := by
  decide +kernel

/-- **A 16-byte key with a guess**: an LSE store, exchange or fetch-op, whose code is a `casp`
loop on an `ldp` guess (`Mapping.caspLoop`; `Mapping.guess_loops` proves these are exactly the
rows with a guess). -/
def Key16.guess (k : Key16) : Bool :=
  k.path.lse && k.op != .load && k.op != .casStrong && k.op != .casWeak

/-- **The 16-byte kind and back edge differ exactly on the guess rows**: on every 16-byte roster
row, the kind is the back edge, except on an LSE store, exchange or fetch-op, whose `casp` loop
branches back but is `Verified` (in the sequential model the guess is the object's value, so the
`casp` matches at once). The other LSE rows, the load's lone `casp` and the compare-exchange's
`casp`, have no back edge; every exclusive pair loop has one. -/
theorem kind16_backEdge :
    ∀ k ∈ roster16, kindTable16 k = ((Mapping.armShape16 k).backEdge ^^ k.guess) := by
  decide +kernel

/-- A request with a guess: a 16-byte request whose key has one (`Key16.guess`). -/
def guessOf (p : Path) (s : InlineSpec) : Bool := !s.narrow && (key16Of p s).guess

section

variable [PACFunction]

/-- **A block's contract is `Progressing` exactly when its shape has a back edge, except on the
guess rows**, where it is `Verified` and the shape has one. So a narrow block's contract is
`Progressing` exactly when its shape branches back (`guessOf` is `false` for it). -/
theorem contract_backEdge (b : InlineBlock) :
    b.contract.isProgressing =
      ((Mapping.shapeOf b.path b.spec).backEdge ^^ guessOf b.path b.spec) := by
  have hb : inlineBlock b.path b.spec = .ok b := inlineBlock_eq_ok_iff.mpr ⟨rfl, rfl⟩
  rw [contract_kind]
  cases hn : b.spec.narrow
  · rw [kindOf, hn, Mapping.shapeOf, hn, guessOf, hn]
    simpa using kind16_backEdge _ (accepted_mem16 hb hn).1
  · rw [kindOf, hn, Mapping.shapeOf, hn, guessOf, hn]
    simpa using kind_backEdge _ (accepted_mem hb hn).1

/-! ## The program, the roles and the clobbers -/

/-- The contract's code is the shape table's, rendered with the request's registers and
labels. -/
theorem contract_prog (b : InlineBlock) :
    b.contract.toFragment.prog =
      Mapping.render (Mapping.shapeOf b.path b.spec) (Mapping.rolesOf b.spec)
        (Mapping.labelsOf b.spec) := by
  rw [b.contract.toFragment_eq]
  exact Mapping.prog_eq b.ordersOk

end

/-- The block's role registers are the shape's (`Mapping.roles_eq`). -/
theorem contract_roles (b : InlineBlock) :
    ∀ x : XReg, x ∈ b.roles ↔
      x ∈ (Mapping.shapeOf b.path b.spec).roles.map (Mapping.rolesOf b.spec).get :=
  Mapping.roles_eq _ _

section

variable [PACFunction]

/-- **The contract's clobbers are the shape's** (`Mapping.clobbers_eq`): the registers it
writes, the flags and the exclusive monitor exactly when the shape sets them, never `sp` or the
UNKNOWN bytes. -/
theorem contract_clobbers (b : InlineBlock) :
    (∀ x : XReg, x ∈ b.contract.toFragment.clobbers.xregs ↔
        x ∈ (Mapping.shapeOf b.path b.spec).writes.map (Mapping.rolesOf b.spec).get) ∧
      b.contract.toFragment.clobbers.nzcv = (Mapping.shapeOf b.path b.spec).setsFlags ∧
      b.contract.toFragment.clobbers.excl = (Mapping.shapeOf b.path b.spec).exclusive ∧
      b.contract.toFragment.clobbers.sp = false ∧
      b.contract.toFragment.clobbers.unknown = false := by
  rw [b.contract.toFragment_eq]
  exact Mapping.clobbers_eq _ _

/-! ## Non-vacuity

A canonical state: the object at `0x1000`, the expected slot at `0x1010`, both aligned for every
width (16 bytes included), untagged and apart, held by the base registers; memory is exactly the
cells. -/

/-- The canonical object address. -/
def objAddr : BitVec 64 := BitVec.ofNat 64 0x1000

/-- The canonical expected slot's address. -/
def slotAddr : BitVec 64 := BitVec.ofNat 64 0x1010

/-- The cell of a `w`-sized value `v` at `A`, as memory. -/
def cellMem (w : MemWidth) (A : BitVec 64) (v : BitVec w.bits) : DataMem :=
  (Int.toBytes w.bytes v.toInt).At A

/-- The canonical one-object state. -/
def cellState (w : MemWidth) (a : XReg) (v : BitVec w.bits) : MachineData :=
  { regs := ({} : Reg64s).setXReg a objAddr, dmem := cellMem w objAddr v }

/-- The canonical compare-exchange state. -/
def casState (w : MemWidth) (a e : XReg) (cur exp : BitVec w.bits) : MachineData :=
  { regs := (({} : Reg64s).setXReg a objAddr).setXReg e slotAddr,
    dmem := (cellMem w objAddr cur).union (cellMem w slotAddr exp) }

end

theorem objOk_obj (w : MemWidth) (s : MachineData) (hu : s.unknownMem = ∅) :
    ObjOk w objAddr s :=
  ⟨by decide, by cases w <;> decide, fun i _ => by simp [hu]⟩

/-- **An exchange's or fetch-op's precondition is met** (and a 16-byte load's or store's), at
every width and for every value of the object. -/
theorem holdsX_sat (w : MemWidth) (a : XReg) (v : BitVec w.bits) :
    (⟨v, Std.ExtHashMap.emp⟩ : CellG w).HoldsX (xval (cellState w a v) a) (cellState w a v) := by
  have hx : xval (cellState w a v) a = objAddr := by simp [cellState, xval]
  rw [hx]
  refine ⟨objOk_obj w _ rfl, ?_⟩
  show (Cell w objAddr v ⋆ Std.ExtHashMap.emp) _
  rw [Std.ExtHashMap.sep_emp]
  rfl

/-- **`CellG.Holds`, a narrow load's or store's precondition, is met**, at every width and for
every value of the object. -/
theorem holds_sat (w : MemWidth) (a : XReg) (v : BitVec w.bits) :
    (⟨v, Std.ExtHashMap.emp⟩ : CellG w).Holds (xval (cellState w a v) a) (cellState w a v) :=
  have h := holdsX_sat w a v
  ⟨h.1.1, h.1.2.1, h.2⟩

theorem cells_apart (w : MemWidth) (cur exp : BitVec w.bits) :
    (cellMem w objAddr cur).inter (cellMem w slotAddr exp) = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).1 hk.1
  obtain ⟨j, hj, h⟩ := (mem_At_iff _ _ _).1 hk.2
  simp only [Int.toBytes_length] at hi hj
  have hb : w.bytes ≤ 16 := by cases w <;> decide
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, objAddr, slotAddr] at this
  omega

/-- **A compare-exchange's precondition is met**, at every width and for every value of the
object and of the expected slot, when the two base registers are distinct. -/
theorem casHolds_sat (w : MemWidth) {a e : XReg} (hae : a ≠ e) (cur exp : BitVec w.bits) :
    (⟨cur, exp, Std.ExtHashMap.emp⟩ : CasG w).Holds (xval (casState w a e cur exp) a)
      (xval (casState w a e cur exp) e) (casState w a e cur exp) := by
  have ha : xval (casState w a e cur exp) a = objAddr := by
    simp [casState, xval, xval_setXReg_ne _ _ hae]
  have he : xval (casState w a e cur exp) e = slotAddr := by simp [casState, xval]
  rw [ha, he]
  refine ⟨objOk_obj w _ rfl, by cases w <;> decide, ?_⟩
  show (Cell w objAddr cur ⋆ Cell w slotAddr exp ⋆ Std.ExtHashMap.emp) _
  rw [Std.ExtHashMap.sep_emp]
  exact ⟨_, _, rfl, cells_apart w cur exp, rfl, rfl⟩

/-- A compare-exchange request's two base registers are distinct (`InlineSpec.atomicRegs`). -/
theorem base_ne {a e : XReg} {l : List XReg} (h : (a :: e :: l).Nodup) : a ≠ e := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  exact h.1.1

/-- **Every block's named precondition is satisfiable.** -/
theorem pre_sat (b : InlineBlock) : ∃ g s, b.named.pre g s := by
  obtain ⟨p, s, hv⟩ := b
  cases s with
  | load w o a dst => exact ⟨_, _, holds_sat w.mem a 0⟩
  | store w o a src => exact ⟨_, _, holds_sat w.mem a 0⟩
  | exchange w o a => exact ⟨_, _, holdsX_sat w.mem a 0⟩
  | fetchOp w op o a => exact ⟨_, _, holdsX_sat w.mem a 0⟩
  | compareExchange w weak sOrd fOrd a e =>
    have hae : a ≠ e := base_ne hv.2.1
    cases weak
    · exact ⟨_, _, casHolds_sat w.mem hae 0 0⟩
    · exact ⟨_, _, casHolds_sat w.mem hae 0 0⟩
  | fence o => exact ⟨(), cellState .W64 .X0 0, trivial⟩
  | load16 o a => exact ⟨_, _, holdsX_sat .W128 a 0⟩
  | store16 o a => exact ⟨_, _, holdsX_sat .W128 a 0⟩
  | exchange16 o a => exact ⟨_, _, holdsX_sat .W128 a 0⟩
  | fetchOp16 op o a => exact ⟨_, _, holdsX_sat .W128 a 0⟩
  | compareExchange16 weak sOrd fOrd a e =>
    exact ⟨_, _, casHolds_sat .W128 (base_ne hv.2.1) 0 0⟩

/-! ## The libatomic route

A libatomic call's named specification, by its operation: the ghost (the operands' bytes and
the caller's frame `F`), the operands' lengths, the memory beside the stack reservation before
the setup, the runtime's readiness, the callee contract, and the outcome back in the caller. -/

open AArch64Asm.Link
open Block (Addr)

namespace LibSpec

/-- The ghost: the object's bytes (for a store, the value's), the other inputs' bytes, and the
caller's frame. -/
def Ghost : LibSpec → Type
  | .load .. | .store .. => List UInt8 × (Mem 64 → Prop)
  | .exchange .. => List UInt8 × List UInt8 × (Mem 64 → Prop)
  | .compareExchange .. => List UInt8 × List UInt8 × List UInt8 × (Mem 64 → Prop)

/-- Every operand's bytes are `n` long. -/
def Lengths : (sp : LibSpec) → sp.Ghost → Prop
  | .load n .., g | .store n .., g => g.1.length = n
  | .exchange n .., g => g.1.length = n ∧ g.2.1.length = n
  | .compareExchange n .., g => g.1.length = n ∧ g.2.1.length = n ∧ g.2.2.1.length = n

/-- **The memory beside the reservation** before the setup, in the state `s`: the operands, the
padding `pd`, the runtime's state and the caller's frame (`Link.load_through` and the others). -/
def Before (rt : LibRuntime) (pd : Mem 64) : (sp : LibSpec) → sp.Ghost → MachineData →
    Mem 64 → Prop
  | .load n obj ret _, g, s =>
    Eq (g.1.At (obj.val s)) ⋆ Owned n (ret.val s) ⋆ (Eq pd ⋆ (rt.state ⋆ g.2))
  | .store n obj val _, g, s =>
    Owned n (obj.val s) ⋆ Eq (g.1.At (val.val s)) ⋆ (Eq pd ⋆ (rt.state ⋆ g.2))
  | .exchange n obj val ret _, g, s =>
    Eq (g.1.At (obj.val s)) ⋆ Eq (g.2.1.At (val.val s)) ⋆ Owned n (ret.val s) ⋆
      (Eq pd ⋆ (rt.state ⋆ g.2.2))
  | .compareExchange _ obj exp des _ _, g, s =>
    Eq (g.1.At (obj.val s)) ⋆ Eq (g.2.1.At (exp.val s)) ⋆ Eq (g.2.2.1.At (des.val s)) ⋆
      (Eq pd ⋆ (rt.state ⋆ g.2.2.2))

/-- **The runtime is ready** for the call in the state `s` (`LibReady`). -/
def Ready (rt : LibRuntime) (A : Nat) (pd : Mem 64) : LibSpec → MachineData → Prop
  | .load n obj ret _, s => LibReady rt .load A (obj.val s) [ret.val s] n pd s
  | .store n obj val _, s => LibReady rt .store A (obj.val s) [val.val s] n pd s
  | .exchange n obj val ret _, s =>
    LibReady rt .exchange A (obj.val s) [val.val s, ret.val s] n pd s
  | .compareExchange n obj exp des _ _, s =>
    LibReady rt .compareExchange A (obj.val s) [exp.val s, des.val s] n pd s

/-- **The callee contract**, from the entry `t` to the return `t'`. -/
def Callee (rt : LibRuntime) (pd : Mem 64) (A : Nat) : (sp : LibSpec) → sp.Ghost → Int64 →
    MachineState → MachineState → Prop
  | .load .., g, ra => LoadRet rt pd A g.1 g.2 ra
  | .store .., g, ra => StoreRet rt pd A g.1 g.2 ra
  | .exchange .., g, ra => ExchangeRet rt pd A g.1 g.2.1 g.2.2 ra
  | .compareExchange .., g, ra => CasRet rt pd A g.1 g.2.1 g.2.2.1 g.2.2.2 ra

/-- **The outcome back in the caller** at `e`, from the state `s` before the setup: the result
bytes (`LibBack`), and for a compare-exchange the flag in the low byte of `w0`. -/
def After (rt : LibRuntime) (pd : Mem 64) (A : Nat) : (sp : LibSpec) → sp.Ghost → MachineData →
    Int64 → MachineState → Prop
  | .load _ obj ret _, g, s, e =>
    LibBack A (Eq (g.1.At (obj.val s)) ⋆ Eq (g.1.At (ret.val s)) ⋆ (Eq pd ⋆ (rt.state ⋆ g.2))) e s
  | .store _ obj val _, g, s, e =>
    LibBack A (Eq (g.1.At (obj.val s)) ⋆ Eq (g.1.At (val.val s)) ⋆ (Eq pd ⋆ (rt.state ⋆ g.2))) e s
  | .exchange _ obj val ret _, g, s, e =>
    LibBack A (Eq (g.2.1.At (obj.val s)) ⋆ Eq (g.2.1.At (val.val s)) ⋆ Eq (g.1.At (ret.val s)) ⋆
      (Eq pd ⋆ (rt.state ⋆ g.2.2))) e s
  | .compareExchange _ obj exp des _ _, g, s, e => fun t' =>
    ∃ ok, RetFlag t'.data ok ∧
      LibBack A (CasBytes (obj.val s) (exp.val s) (des.val s) g.1 g.2.1 g.2.2.1
        (Eq pd ⋆ (rt.state ⋆ g.2.2.2)) ok) e s t'

end LibSpec

section

variable [PACFunction]

/-- **The libatomic route.** In the unit `c.unit pre off rest`, linked against `M`, with the
call's site resolved (`hsite`) and routed (`hV`) to `sym`'s binding `a`, from the state `s`
before the setup whose buffers, stack and memory are the named ones (`BuffersOk` of `Before`),
with the operands `n` bytes long, the runtime ready and no byte both known and UNKNOWN: the setup
and the `bl` reach the entry point in a state `LibEntry`, where the named callee contract can be
met, and every return meeting it is back in the caller at the block's end with the named outcome.
Every `LibCall` is what `libCall` returns for its request (`libCall_eq_ok_iff`). -/
theorem libRoute (c : LibCall) (pre rest : Code) (off : Int64)
    [l : WellFormedLayout (c.unit pre off rest)] (h4 : A64Layout (c.unit pre off rest))
    {M : LinkModel} (null : Kraken.Label → Bool) (hnull : null c.op.symbol = false)
    {a : Int64} (hf : M.bind c.op.symbol = some a) (halign : a.toBitVec.toNat % 4 = 0)
    (T : Kraken.Label → Int → Int → Option Int)
    (hsite : M.Call26At null T
      ((c.unit pre off rest).toExecutable.addrOf (pre ++ setupProg c.args).length) c.op.symbol off)
    (rt : LibRuntime) (pd : Mem 64) {lim A : Nat} (g : c.spec.Ghost) (hlen : c.spec.Lengths g)
    (s : MachineData) (hb : c.spec.BuffersOk s lim A (c.spec.Before rt pd g s))
    (hrd : c.spec.Ready rt A pd s) (hap : MemApart s)
    (hV : Veneer M.resolver (c.unit pre off rest).toExecutable
      ((c.unit pre off rest).toExecutable.addrOf (pre ++ setupProg c.args).length + off) a
      (Reserve A s.regs.SP.toBitVec ⋆ c.spec.Before rt pd g s)) :
    let U := c.unit pre off rest
    let ra := U.toExecutable.addrOf (pre ++ setupProg c.args).length + 4
    Eventually (@step1 _ M.resolver U.toExecutable)
      (fun st => LibEntry c A (c.spec.Before rt pd g s) a ra s st ∧
        (∃ t', c.spec.Callee rt pd A g ra st t') ∧
        ∀ t', c.spec.Callee rt pd A g ra st t' →
          c.spec.After rt pd A g s
            (U.toExecutable.addrOf ((pre ++ setupProg c.args).length + 1)) t')
      ⟨s, U.toExecutable.addrOf pre.length⟩ := by
  intro U ra
  obtain ⟨sp, ok, ho, hs⟩ := c
  cases sp with
  | load n obj ret o =>
    refine eventually_weaken _ _ _ _ ?_
      (load_through _ pre rest off h4 null hnull hf halign T hsite rt pd n obj ret o rfl g.1 hlen
        g.2 s hb hrd hap hV)
    rintro st ⟨he, -, hrd', hback⟩
    exact ⟨he, loadRet_exists rfl hlen he hrd', hback⟩
  | store n obj val o =>
    refine eventually_weaken _ _ _ _ ?_
      (store_through _ pre rest off h4 null hnull hf halign T hsite rt pd n obj val o rfl g.1 hlen
        g.2 s hb hrd hap hV)
    rintro st ⟨he, -, hrd', hback⟩
    exact ⟨he, storeRet_exists rfl hlen he hrd', hback⟩
  | exchange n obj val ret o =>
    refine eventually_weaken _ _ _ _ ?_
      (exchange_through _ pre rest off h4 null hnull hf halign T hsite rt pd n obj val ret o rfl
        g.1 g.2.1 hlen.1 hlen.2 g.2.2 s hb hrd hap hV)
    rintro st ⟨he, -, hrd', hback⟩
    exact ⟨he, exchangeRet_exists rfl hlen.1 hlen.2 he hrd', hback⟩
  | compareExchange n obj exp des o fo =>
    refine eventually_weaken _ _ _ _ ?_
      (cas_through _ pre rest off h4 null hnull hf halign T hsite rt pd n obj exp des o fo rfl
        g.1 g.2.1 g.2.2.1 hlen.1 hlen.2.1 hlen.2.2 g.2.2.2 s hb hrd hap hV)
    rintro st ⟨he, -, hrd', hback⟩
    exact ⟨he, casRet_exists rfl hlen.1 hlen.2.1 hlen.2.2 he hrd', hback⟩

end

end AArch64Asm.Atomic
