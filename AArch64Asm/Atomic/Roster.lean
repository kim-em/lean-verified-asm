/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.Code

/-!
# Atomics on AArch64: the roster of requests

The requests the checked constructor `inlineBlock` accepts, as a finite roster of keys, with
its bridge to the constructor (milestone 20, step 20.20a). A **key** (`Key`, `Key16`) is what
selects a block's code: the operation, its width, its memory orders and its path; the registers
and labels a request also names do not select anything.

* **Legality** (`C11.legal`, `C11.legal16`) is written from C11 7.17.7 here, independently of
  `Order.loadOk`, `storeOk` and `casOk`: a load is not release or acq_rel; a store is relaxed,
  release or seq_cst; a compare-exchange's failure order is not release or acq_rel and no
  stronger than its success order (the table `C11.casFailures`); the read-modify-writes and
  fences take every order. `legal_keyOf` and `legal16_key16Of` tie it to the constructor's own
  check.
* **The roster** (`roster`, `roster16`) is the legal keys: 942 narrow ones (314 on each of the
  three roster paths, `baseline`, `rcpc` and `lse`) and 154 16-byte ones (77 on each of
  `baseline` and `lse`). `mem_roster` and `mem_roster16` characterise membership.
* **Path projection** (`Path.reads`, `Path.project`, `prog_project`): each operation's code
  reads at most one feature of its path, so the path with every other feature dropped selects the
  same code, clobbers and role registers. A narrow load reads `rcpc`; a narrow exchange, the
  fetch operations with an LSE form and compare-exchange read `lse`; narrow stores, fences and
  `fetch_nand` read nothing; every 16-byte operation reads `lse`, its loads and stores included.
  This is about selection only: what the code then *needs* from the checker is the shape table's
  (`AArch64Asm.Atomic.Mapping`), and can be less (a seq_cst load on `rcpc` is `ldar`).
* **The key of a request** (`keyOf`, `key16Of`): its operation, width and orders, at
  `rosterPath p s`. A narrow request on one of the three roster paths keeps its path, and one on
  `lse+rcpc` takes its projection, which is always a roster path. A 16-byte request takes its
  projection: `rcpc` alone is `baseline`, `lse+rcpc` is `lse`.
* **The bridge.** Every roster key is accepted by a request with that very key
  (`roster_accepted`, `roster16_accepted`: `witness k` is a request of `k`'s size, narrow or
  16-byte, with key `k`, so no single request witnesses every row and no request of the other
  size witnesses any), and every accepted request's key is in the roster, with the same code at
  the key's path (`accepted_mem`, `accepted_mem16`).

The roster-wide facts are checked by kernel reduction (`decide +kernel`), none by
`native_decide`. `String.startsWith` does not reduce in the kernel, so the witnesses' three labels
are checked once (`witnessLabels_ok`) and the roster-wide check asks only that each witness's
labels are among them (`ValidAt`).
-/

@[expose] public section

open Kraken.AArch64
open VerifiedAsm
open VerifiedAsm.Atomic

namespace AArch64Asm.Atomic

/-! ## Legality, from C11 7.17.7 -/

namespace C11

/-- The orders a load may take (7.17.7.2): not release, not acq_rel. -/
def loadOrder : Order → Bool
  | .relaxed | .consume | .acquire | .seqCst => true
  | .release | .acqRel => false

/-- The orders a store may take (7.17.7.1): relaxed, release, seq_cst. -/
def storeOrder : Order → Bool
  | .relaxed | .release | .seqCst => true
  | .consume | .acquire | .acqRel => false

/-- The failure orders a compare-exchange may take with each success order (7.17.7.4): a load
order (not release, not acq_rel) no stronger than the success order. -/
def casFailures : Order → List Order
  | .relaxed => [.relaxed]
  | .consume => [.relaxed, .consume]
  | .acquire => [.relaxed, .consume, .acquire]
  | .release => [.relaxed]
  | .acqRel => [.relaxed, .consume, .acquire]
  | .seqCst => [.relaxed, .consume, .acquire, .seqCst]

end C11

/-! ## Keys -/

/-- A narrow operation, as it selects code: a compare-exchange's strong and weak forms are two. -/
inductive Op where
  | load | store | exchange | fetch (op : RmwOp) | casStrong | casWeak | fence
  deriving DecidableEq, Repr

namespace Op

def all : List Op :=
  [.load, .store, .exchange] ++ RmwOp.all.map .fetch ++ [.casStrong, .casWeak, .fence]

theorem mem_all (o : Op) : o ∈ all := by
  cases o with
  | fetch op => cases op <;> decide
  | _ => decide

/-- The operation takes a failure order. -/
def isCas : Op → Bool
  | .casStrong | .casWeak => true
  | _ => false

end Op

/-- The three paths the narrow roster uses. `lse+rcpc` is not one: each narrow operation reads at
most one feature, and a request on `lse+rcpc` is keyed by its projection. -/
def narrowPaths : List Path := [{}, { rcpc := true }, { lse := true }]

/-- The two paths the 16-byte roster uses: the 16-byte code reads `lse` only. -/
def widePaths : List Path := [{}, { lse := true }]

/-- **A narrow key**: the operation; the width (`none` for a fence, which has none); the order
(a compare-exchange's success order); the failure order (`none` but for a compare-exchange); the
path. -/
structure Key where
  op : Op
  width : Option Width
  order : Order
  failure : Option Order
  path : Path
  deriving DecidableEq, Repr

/-- **Legal narrow keys** (C11 7.17.7, with this file's conventions). -/
def C11.legal (k : Key) : Bool :=
  decide (k.path ∈ narrowPaths) &&
  match k.op, k.width, k.failure with
  | .fence, none, none => true
  | .load, some _, none => C11.loadOrder k.order
  | .store, some _, none => C11.storeOrder k.order
  | .exchange, some _, none | .fetch _, some _, none => true
  | .casStrong, some _, some f | .casWeak, some _, some f => decide (f ∈ C11.casFailures k.order)
  | _, _, _ => false

/-- A 16-byte operation. -/
inductive Op16 where
  | load | store | exchange | fetch (op : RmwOp) | casStrong | casWeak
  deriving DecidableEq, Repr

namespace Op16

def all : List Op16 := [.load, .store, .exchange] ++ RmwOp.all.map .fetch ++ [.casStrong, .casWeak]

theorem mem_all (o : Op16) : o ∈ all := by
  cases o with
  | fetch op => cases op <;> decide
  | _ => decide

def isCas : Op16 → Bool
  | .casStrong | .casWeak => true
  | _ => false

end Op16

/-- **A 16-byte key.** -/
structure Key16 where
  op : Op16
  order : Order
  failure : Option Order
  path : Path
  deriving DecidableEq, Repr

/-- **Legal 16-byte keys.** -/
def C11.legal16 (k : Key16) : Bool :=
  decide (k.path ∈ widePaths) &&
  match k.op, k.failure with
  | .load, none => C11.loadOrder k.order
  | .store, none => C11.storeOrder k.order
  | .exchange, none | .fetch _, none => true
  | .casStrong, some f | .casWeak, some f => decide (f ∈ C11.casFailures k.order)
  | _, _ => false

/-! ## The roster -/

/-- The failure orders an operation's keys range over. -/
def failuresOf (cas : Bool) : List (Option Order) :=
  if cas then Order.all.map some else [none]

/-- Every well-formed narrow key on the roster paths: each operation at each width (a fence at
none), each order, and each failure order for a compare-exchange. -/
def narrowKeys : List Key :=
  narrowPaths.flatMap fun p =>
    (Op.all.flatMap fun op =>
      (if op = .fence then [none] else Width.all.map some).flatMap fun w =>
        Order.all.flatMap fun o => (failuresOf op.isCas).map fun f => ⟨op, w, o, f, p⟩)

/-- **The narrow roster**: the legal narrow keys. -/
def roster : List Key := narrowKeys.filter C11.legal

/-- Every well-formed 16-byte key on the roster paths. -/
def wideKeys : List Key16 :=
  widePaths.flatMap fun p =>
    Op16.all.flatMap fun op =>
      Order.all.flatMap fun o => (failuresOf op.isCas).map fun f => ⟨op, o, f, p⟩

/-- **The 16-byte roster**: the legal 16-byte keys. -/
def roster16 : List Key16 := wideKeys.filter C11.legal16

theorem order_mem_all (o : Order) : o ∈ Order.all := by cases o <;> decide

theorem width_mem_all (w : Width) : w ∈ Width.all := by cases w <;> decide

theorem mem_failuresOf_none : none ∈ failuresOf false := by decide

theorem mem_failuresOf_some (f : Order) : some f ∈ failuresOf true := by
  simp only [failuresOf, ite_true, List.mem_map]
  exact ⟨f, order_mem_all f, rfl⟩

/-- **Membership is legality.** -/
theorem mem_roster (k : Key) : k ∈ roster ↔ C11.legal k = true := by
  constructor
  · intro h
    exact (List.mem_filter.mp h).2
  · intro h
    refine List.mem_filter.mpr ⟨?_, h⟩
    obtain ⟨op, w, o, f, p⟩ := k
    have hp : p ∈ narrowPaths := by
      simp only [C11.legal, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    simp only [narrowKeys, List.mem_flatMap, List.mem_map]
    refine ⟨p, hp, op, Op.mem_all op, ?_⟩
    cases op <;> cases w <;> cases f <;>
      simp_all [C11.legal, failuresOf, Op.isCas, width_mem_all, order_mem_all] <;>
      exact ⟨_, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, rfl, rfl, rfl⟩

theorem mem_roster16 (k : Key16) : k ∈ roster16 ↔ C11.legal16 k = true := by
  constructor
  · intro h
    exact (List.mem_filter.mp h).2
  · intro h
    refine List.mem_filter.mpr ⟨?_, h⟩
    obtain ⟨op, o, f, p⟩ := k
    have hp : p ∈ widePaths := by
      simp only [C11.legal16, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    simp only [wideKeys, List.mem_flatMap, List.mem_map]
    refine ⟨p, hp, op, Op16.mem_all op, o, order_mem_all o, ?_⟩
    cases op <;> cases f <;> simp_all [C11.legal16, failuresOf, Op16.isCas, order_mem_all]


/-! ### Distinctness

The roster is listed in increasing order of a numbering of keys, which the kernel checks in one
pass; a quadratic `Nodup` check would take a minute. -/

namespace Ix

def order : Order → Nat
  | .relaxed => 0 | .consume => 1 | .acquire => 2 | .release => 3 | .acqRel => 4 | .seqCst => 5

def rmw : RmwOp → Nat
  | .add => 0 | .sub => 1 | .and => 2 | .or => 3 | .xor => 4 | .nand => 5

def path (p : Path) : Nat := (if p.lse then 2 else 0) + (if p.rcpc then 1 else 0)

def op : Op → Nat
  | .load => 0 | .store => 1 | .exchange => 2 | .fetch r => 3 + rmw r
  | .casStrong => 9 | .casWeak => 10 | .fence => 11

def op16 : Op16 → Nat
  | .load => 0 | .store => 1 | .exchange => 2 | .fetch r => 3 + rmw r
  | .casStrong => 9 | .casWeak => 10

def width : Option Width → Nat
  | none => 0 | some .b1 => 1 | some .b2 => 2 | some .b4 => 3 | some .b8 => 4

def failure : Option Order → Nat
  | none => 0 | some o => 1 + order o

def key (k : Key) : Nat :=
  (((path k.path * 12 + op k.op) * 5 + width k.width) * 6 + order k.order) * 7 + failure k.failure

def key16 (k : Key16) : Nat :=
  ((path k.path * 11 + op16 k.op) * 6 + order k.order) * 7 + failure k.failure

end Ix

/-- The list is strictly increasing. -/
def increasing : List Nat → Bool
  | a :: b :: t => decide (a < b) && increasing (b :: t)
  | _ => true

theorem increasing_lt : ∀ {a : Nat} {l : List Nat}, increasing (a :: l) = true → ∀ y ∈ l, a < y
  | _, [], _, _, h => nomatch h
  | a, b :: t, h, y, hy => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact Nat.lt_trans h.1 (increasing_lt h.2 y hy)

theorem increasing_nodup : ∀ {l : List Nat}, increasing l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    refine List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl a (increasing_lt h a hm), ?_⟩
    cases t with
    | nil => exact List.nodup_nil
    | cons b t =>
      simp only [increasing, Bool.and_eq_true] at h
      exact increasing_nodup h.2

theorem nodup_of_map {α β : Type} (f : α → β) {l : List α} (h : (l.map f).Nodup) : l.Nodup :=
  (List.pairwise_map.mp h).imp fun hne he => hne (congrArg f he)

theorem roster_nodup : roster.Nodup :=
  nodup_of_map Ix.key (increasing_nodup (by decide +kernel))

theorem roster16_nodup : roster16.Nodup :=
  nodup_of_map Ix.key16 (increasing_nodup (by decide +kernel))

theorem roster_length : roster.length = 942 := by decide +kernel


theorem roster16_length : roster16.length = 154 := by decide +kernel

/-! ## Path projection -/

namespace Path

/-- The features both paths have. -/
def meet (p q : Path) : Path := { lse := p.lse && q.lse, rcpc := p.rcpc && q.rcpc }

/-- **The feature an operation's code selection reads.** Written from the mapping (PLAN.md,
*Verified building blocks*, "Atomics"), not from `InlineSpec.prog`: `prog_project` checks it. -/
def reads : InlineSpec → Path
  | .load .. => { rcpc := true }
  | .store .. | .fence _ => {}
  | .exchange .. | .compareExchange .. => { lse := true }
  | .fetchOp _ op .. => if op = .nand then {} else { lse := true }
  | .load16 .. | .store16 .. | .exchange16 .. | .fetchOp16 .. | .compareExchange16 .. =>
    { lse := true }

/-- The path with every feature the operation does not read dropped. -/
def project (p : Path) (s : InlineSpec) : Path := p.meet (reads s)

end Path

/-- **Projection**: the operation's code, clobbers and role registers on a path are those on its
projection. -/
theorem prog_project (p : Path) (s : InlineSpec) :
    s.prog p = s.prog (p.project s) ∧ s.clobbers p = s.clobbers (p.project s) ∧
      s.roles p = s.roles (p.project s) := by
  obtain ⟨l, r⟩ := p
  cases s with
  | fetchOp w op =>
    cases op <;> cases l <;> cases r <;> exact ⟨rfl, rfl, rfl⟩
  | _ => cases l <;> cases r <;> exact ⟨rfl, rfl, rfl⟩

/-! ## The key of a request -/

namespace InlineSpec

/-- The request is for 1 to 8 bytes or a fence (not a 16-byte operation). -/
def narrow : InlineSpec → Bool
  | .load .. | .store .. | .exchange .. | .fetchOp .. | .compareExchange .. | .fence _ => true
  | _ => false

end InlineSpec

/-- The path a request is keyed at: a narrow request on a roster path keeps it, and one on
`lse+rcpc` takes its projection; a 16-byte request takes its projection. -/
def rosterPath (p : Path) (s : InlineSpec) : Path :=
  if s.narrow && !(p.lse && p.rcpc) then p else p.project s

/-- **The key of a narrow request** on path `p`. -/
def keyOf (p : Path) : InlineSpec → Key
  | s@(.load w o ..) => ⟨.load, some w, o, none, rosterPath p s⟩
  | s@(.store w o ..) => ⟨.store, some w, o, none, rosterPath p s⟩
  | s@(.exchange w o ..) => ⟨.exchange, some w, o, none, rosterPath p s⟩
  | s@(.fetchOp w op o ..) => ⟨.fetch op, some w, o, none, rosterPath p s⟩
  | s@(.compareExchange w weak sOrd fOrd ..) =>
    ⟨if weak then .casWeak else .casStrong, some w, sOrd, some fOrd, rosterPath p s⟩
  | s@(.fence o) => ⟨.fence, none, o, none, rosterPath p s⟩
  | s => ⟨.fence, none, .relaxed, none, rosterPath p s⟩

/-- **The key of a 16-byte request** on path `p`. -/
def key16Of (p : Path) : InlineSpec → Key16
  | s@(.load16 o ..) => ⟨.load, o, none, rosterPath p s⟩
  | s@(.store16 o ..) => ⟨.store, o, none, rosterPath p s⟩
  | s@(.exchange16 o ..) => ⟨.exchange, o, none, rosterPath p s⟩
  | s@(.fetchOp16 op o ..) => ⟨.fetch op, o, none, rosterPath p s⟩
  | s@(.compareExchange16 weak sOrd fOrd ..) =>
    ⟨if weak then .casWeak else .casStrong, sOrd, some fOrd, rosterPath p s⟩
  | s => ⟨.load, .relaxed, none, rosterPath p s⟩

/-- The code at a request's key path is its code. -/
theorem prog_rosterPath (p : Path) (s : InlineSpec) : s.prog (rosterPath p s) = s.prog p := by
  unfold rosterPath
  split
  · rfl
  · exact (prog_project p s).1.symm

/-! ## The bridge to the constructor -/

/-- The labels every witness uses. -/
def witnessLabels : List Kraken.Label := [".Lr", ".Lf", ".Ld"]

/-- **A request with key `k`**: the operation, width and orders of `k`, on fixed pairwise
distinct registers `x0`–`x6` and the labels `.Lr`, `.Lf` and `.Ld`. -/
def witness (k : Key) : InlineSpec :=
  match k.op, k.width.getD .b8, k.failure.getD .relaxed with
  | .load, w, _ => .load w k.order .X0 .X1
  | .store, w, _ => .store w k.order .X0 .X1
  | .exchange, w, _ => .exchange w k.order .X0 .X1 .X2 .X3 ".Lr"
  | .fetch op, w, _ => .fetchOp w op k.order .X0 .X1 .X2 .X3 .X4 ".Lr"
  | .casStrong, w, f =>
    .compareExchange w false k.order f .X0 .X1 .X2 .X3 .X4 .X5 .X6 ".Lr" ".Lf" ".Ld"
  | .casWeak, w, f =>
    .compareExchange w true k.order f .X0 .X1 .X2 .X3 .X4 .X5 .X6 ".Lr" ".Lf" ".Ld"
  | .fence, _, _ => .fence k.order

/-- **A 16-byte request with key `k`**, on fixed registers (the `casp` pairs even). -/
def witness16 (k : Key16) : InlineSpec :=
  let f := k.failure.getD .relaxed
  match k.op with
  | .load => .load16 k.order .X1 ⟨.X2, .X3⟩ .X4 ".Lr"
  | .store => .store16 k.order .X1 ⟨.X2, .X3⟩ ⟨.X4, .X5⟩ ⟨.X6, .X7⟩ .X8 ".Lr"
  | .exchange => .exchange16 k.order .X1 ⟨.X2, .X3⟩ ⟨.X4, .X5⟩ ⟨.X6, .X7⟩ .X8 ".Lr"
  | .fetch op =>
    .fetchOp16 op k.order .X1 ⟨.X2, .X3⟩ ⟨.X4, .X5⟩ ⟨.X6, .X7⟩ ⟨.X8, .X9⟩ .X10 ".Lr"
  | .casStrong =>
    .compareExchange16 false k.order f .X0 .X1 ⟨.X2, .X3⟩ ⟨.X4, .X5⟩ ⟨.X6, .X7⟩ ⟨.X8, .X9⟩
      .X10 .X11 ".Lr" ".Ld"
  | .casWeak =>
    .compareExchange16 true k.order f .X0 .X1 ⟨.X2, .X3⟩ ⟨.X4, .X5⟩ ⟨.X6, .X7⟩ ⟨.X8, .X9⟩
      .X10 .X11 ".Lr" ".Ld"

/-- A narrow request's key path is a narrow roster path. -/
theorem rosterPath_mem (p : Path) {s : InlineSpec} (hn : s.narrow = true) :
    rosterPath p s ∈ narrowPaths := by
  obtain ⟨l, r⟩ := p
  cases s <;> simp only [InlineSpec.narrow, reduceCtorEq] at hn
  case fetchOp op _ _ _ _ _ _ _ =>
    cases op <;> cases l <;> cases r <;>
      simp [rosterPath, Path.project, Path.meet, Path.reads, InlineSpec.narrow, narrowPaths]
  all_goals cases l <;> cases r <;>
    simp [rosterPath, Path.project, Path.meet, Path.reads, InlineSpec.narrow, narrowPaths]

/-- A 16-byte request's key path is a 16-byte roster path. -/
theorem rosterPath_mem16 (p : Path) {s : InlineSpec} (hn : s.narrow = false) :
    rosterPath p s ∈ widePaths := by
  obtain ⟨l, r⟩ := p
  cases s <;> simp only [InlineSpec.narrow, reduceCtorEq] at hn <;> cases l <;> cases r <;>
    simp [rosterPath, Path.project, Path.meet, Path.reads, InlineSpec.narrow, widePaths]

section
attribute [local simp] InlineSpec.ordersOk Order.casOk Order.loadOk Order.storeOk Order.loadRank
  C11.casFailures C11.loadOrder C11.storeOrder

/-- **The constructor's order check is C11's**, for every narrow request on every path. -/
theorem legal_keyOf (p : Path) {s : InlineSpec} (hn : s.narrow = true) :
    C11.legal (keyOf p s) = s.ordersOk := by
  have hp := rosterPath_mem p hn
  cases s <;> simp only [InlineSpec.narrow, reduceCtorEq] at hn
  case compareExchange _ weak sOrd fOrd _ _ _ _ _ _ _ _ _ _ =>
    cases weak <;> cases sOrd <;> cases fOrd <;>
      simp [keyOf, C11.legal, hp]
  case load _ o _ _ => cases o <;> simp [keyOf, C11.legal, hp]
  case store _ o _ _ => cases o <;> simp [keyOf, C11.legal, hp]
  all_goals simp [keyOf, C11.legal, hp]

/-- **The 16-byte order check is C11's.** -/
theorem legal16_key16Of (p : Path) {s : InlineSpec} (hn : s.narrow = false) :
    C11.legal16 (key16Of p s) = s.ordersOk := by
  have hp := rosterPath_mem16 p hn
  cases s <;> simp only [InlineSpec.narrow, reduceCtorEq] at hn
  case compareExchange16 weak sOrd fOrd _ _ _ _ _ _ _ _ _ _ =>
    cases weak <;> cases sOrd <;> cases fOrd <;>
      simp [key16Of, C11.legal16, hp]
  case load16 o _ _ _ _ => cases o <;> simp [key16Of, C11.legal16, hp]
  case store16 o _ _ _ _ _ _ => cases o <;> simp [key16Of, C11.legal16, hp]
  all_goals simp [key16Of, C11.legal16, hp]

end

/-- The witnesses' labels are plain `.L` labels. (`String.startsWith` does not reduce in the
kernel here, so this is the one fact the roster-wide checks below take as a premise.) -/
theorem witnessLabels_ok :
    witnessLabels.all (fun l => Names.isLocalLabel l && Names.isPlain l) = true := by
  simp [witnessLabels, Names.isLocalLabel] <;> decide +kernel

/-- `Valid`, with its labels condition as the labels being distinct witness labels. -/
def ValidAt (p : Path) (s : InlineSpec) : Prop :=
  s.ordersOk = true ∧ s.atomicRegs p ∧
    ((s.labels p).Nodup ∧ ∀ l ∈ s.labels p, l ∈ witnessLabels) ∧
    (s.caspPairs p).all Pair.even = true

instance (p : Path) (s : InlineSpec) : Decidable (ValidAt p s) := by
  unfold ValidAt; infer_instance

theorem ValidAt.valid {p : Path} {s : InlineSpec} (h : ValidAt p s) : s.Valid p := by
  refine ⟨h.1, h.2.1, ⟨h.2.2.1.1, ?_⟩, h.2.2.2⟩
  have hw := List.all_eq_true.mp witnessLabels_ok
  exact List.all_eq_true.mpr fun l hl => hw l (h.2.2.1.2 l hl)

set_option maxRecDepth 100000 in
theorem roster_validAt : ∀ k ∈ roster,
    (witness k).narrow = true ∧ keyOf k.path (witness k) = k ∧ ValidAt k.path (witness k) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem roster16_validAt :
    ∀ k ∈ roster16, (witness16 k).narrow = false ∧ key16Of k.path (witness16 k) = k ∧
      ValidAt k.path (witness16 k) := by
  decide +kernel

/-- Every narrow roster key's witness is a narrow request with that key, and valid. -/
theorem roster_valid : ∀ k ∈ roster,
    (witness k).narrow = true ∧ keyOf k.path (witness k) = k ∧ (witness k).Valid k.path :=
  fun k hk => have h := roster_validAt k hk; ⟨h.1, h.2.1, h.2.2.valid⟩

/-- Every 16-byte roster key's witness is a 16-byte request with that key, and valid. -/
theorem roster16_valid : ∀ k ∈ roster16,
    (witness16 k).narrow = false ∧ key16Of k.path (witness16 k) = k ∧
      (witness16 k).Valid k.path :=
  fun k hk => have h := roster16_validAt k hk; ⟨h.1, h.2.1, h.2.2.valid⟩

/-- **Every narrow roster key is accepted**, by a narrow request with that key. -/
theorem roster_accepted : ∀ k ∈ roster,
    (witness k).narrow = true ∧ keyOf k.path (witness k) = k ∧
      ∃ b, inlineBlock k.path (witness k) = .ok b :=
  fun k hk => have h := roster_valid k hk; ⟨h.1, h.2.1, (inlineBlock_isOk_iff _ _).mpr h.2.2⟩

/-- **Every 16-byte roster key is accepted**, by a 16-byte request with that key. -/
theorem roster16_accepted : ∀ k ∈ roster16,
    (witness16 k).narrow = false ∧ key16Of k.path (witness16 k) = k ∧
      ∃ b, inlineBlock k.path (witness16 k) = .ok b :=
  fun k hk => have h := roster16_valid k hk; ⟨h.1, h.2.1, (inlineBlock_isOk_iff _ _).mpr h.2.2⟩

/-- **Every accepted narrow request's key is in the roster**, and its code is the code at the
key's path. -/
theorem accepted_mem {p : Path} {s : InlineSpec} {b : InlineBlock}
    (h : inlineBlock p s = .ok b) (hn : s.narrow = true) :
    keyOf p s ∈ roster ∧ s.prog (keyOf p s).path = s.prog p := by
  have hv : s.Valid p := (inlineBlock_isOk_iff p s).mp ⟨b, h⟩
  refine ⟨(mem_roster _).mpr ((legal_keyOf p hn).trans hv.1), ?_⟩
  have : (keyOf p s).path = rosterPath p s := by cases s <;> rfl
  rw [this]
  exact prog_rosterPath p s

/-- **Every accepted 16-byte request's key is in the 16-byte roster**, and its code is the code
at the key's path. -/
theorem accepted_mem16 {p : Path} {s : InlineSpec} {b : InlineBlock}
    (h : inlineBlock p s = .ok b) (hn : s.narrow = false) :
    key16Of p s ∈ roster16 ∧ s.prog (key16Of p s).path = s.prog p := by
  have hv : s.Valid p := (inlineBlock_isOk_iff p s).mp ⟨b, h⟩
  refine ⟨(mem_roster16 _).mpr ((legal16_key16Of p hn).trans hv.1), ?_⟩
  have : (key16Of p s).path = rosterPath p s := by cases s <;> rfl
  rw [this]
  exact prog_rosterPath p s

end AArch64Asm.Atomic
