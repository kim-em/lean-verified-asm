/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Code
public import Kraken.AArch64.LabelSet

/-!
# The stack-protector check: `ProtectorSpec` and `protectorIssues`

Milestone 21, step 21.11. Under `--stack-protector` (step 21.12) `check` requires the canary
check before every return. `ProtectorSpec` is what it requires, stated about the program's items;
`protectorIssues` decides it (`protectorIssues_eq_nil_iff`: it reports nothing exactly when
`ProtectorSpec` holds, so `protectorIssues_sound` and its converse). The forms are the ones
`Frame.function` emits with `FrameConfig.stackProtector` (`AArch64Asm.Frame.Code`, "The stack
protector"), whose meaning is step 21.7's contract (`function_correct_sp`); this check is the
syntactic side only, and `protectorIssues_function` (`AArch64Asm.Frame.Proof.ProtectorCheck`)
says that the generated functions pass it.

**`ProtectorSpec p`**:
1. *returns* (`rets`): in every code section entry, every return instruction (`ret`, `retaa`,
   `retab`, through any register; `isRet`) is `Guarded` by the items before it:
   * they end with the canary check of some slot `co` (`checkItems co ok`, the exact code of
     `canaryCheckProg co ok`: the canary at `sp + co` into `x17`, the guard through its GOT slot
     into `x16`, `cmp x17, x16`, both registers cleared, `b.eq ok; bl __stack_chk_fail; ok:`)
     followed only by the epilogue (`epiItem`: `add` (immediate or extended), `ldr`, `ldp`,
     `movz`, `movk`, `autiasp`/`autibsp`, and items that occupy no bytes: CFI other than
     `.cfi_startproc`/`.cfi_endproc`, comments, `.loc` and TLS-descriptor call markers). So no
     label, store or branch is between the check and the return; `ok` has the reserved prefix
     `.Lssp_ok` (`isOkName`);
   * the return is in a procedure (after a `.cfi_startproc` with no `.cfi_startproc` or
     `.cfi_endproc` since) that stored the guard into the same slot before it (`StoredIn`:
     `storeItems co`, the exact code of `canaryStoreProg co`), with `co < 2 ^ 64`;
2. *references* (`refs`): in every section, every item that names a reserved skip label `ok`
   (`mentions`: an instruction's or a data word's labels and relocation symbols) is
   a `b.eq ok` directly followed by `bl __stack_chk_fail` and the definition `ok:`. So the only
   way to the epilogue of a check, by name, is its own `b.eq`, taken when the canary is intact.

**What it gives, and what it does not.** With the bit set, every return of the object's code is
preceded, on its only named path, by a comparison of the slot that its procedure's store wrote
with the guard, and the failure call when they differ. What the comparison means (the slot is
the canary above every local, at the `sp` the store used, so a sequential overflow from below
changes it before it reaches the record) is step 21.7's: `function_correct_sp` for generated
frames, not for arbitrary code that happens to have this shape. Not checked here:
* that the store runs before the check on every path (it is somewhere earlier in the procedure):
  a path that skips it fails the check, and calls the handler, unless the slot holds the guard
  already;
* that `sp` is the same at the store and at the check (a generated body does not move it);
* branches by literal displacement, which name no label (`Frame.function` refuses them in a
  body), and jumps out of the function: a `br` (a tail call or a table dispatch) or a `b` to
  another function is not a return here;
* that `__stack_chk_fail` does not return, and that the guard keeps its value (assumption A7).
  Local labels are not symbols (`check` refuses one, `localLabelSymbol`), so no other object
  names `ok`, and `check` refuses a label defined twice.

**The check.** Each code section entry is scanned once, in order, with the items before the
current one in reverse (`rev`: a return's window is read from its head, and the reversed list
shares its cells), the procedure's stores (`stores`: the slots whose store has ended since the
last `.cfi_startproc`, `none` outside a procedure, updated item by item by `stepStores`). A
store or a check is recognised from its last item: its slot is decoded from the access
(`slotCo`: `[sp, #co]`, or `[x16]` after `movz`/`movk x16, #co` and `add x16, sp, x16, uxtx`)
and the items are then compared with the code `Frame` emits for that slot (`matchAt`), so the
decoding needs no proof for soundness. Each return costs its epilogue and window (a few dozen
items), each store its window, so the check is linear in the program. The references are a
second pass over every section, each item looking at the two after it.
-/

@[expose] public section

open VerifiedAsm Kraken.AArch64

namespace AArch64Asm.Protector

open AArch64Asm.Frame

/-! ## The forms -/

/-- The canary store of the slot `co` bytes above `sp`, as items. -/
def storeItems (co : Nat) : List Item := Emit.items (canaryStoreProg co)

/-- The canary check of the slot `co` bytes above `sp`, skipping its failure call to `ok`, as
items: `canaryCheckProg co ok`, ending with `b.eq ok; bl __stack_chk_fail; ok:`. -/
def checkItems (co : Nat) (ok : Kraken.Label) : List Item := Emit.items (canaryCheckProg co ok)

/-- A return instruction: `ret`, `retaa` or `retab`, through any register. -/
def isRet : Instr → Bool
  | ⟨_, .RET _⟩ | ⟨_, .RETA _⟩ => true
  | _ => false

/-- A procedure's bound: `.cfi_startproc` or `.cfi_endproc`. -/
def procItem : Item → Bool
  | .cfi .startproc | .cfi .endproc => true
  | _ => false

/-- An operation of an epilogue: `add` (immediate or extended register), `ldr`, `ldp`, `movz`,
`movk` and `autiasp`/`autibsp`. None of them stores or branches. -/
def epiOp {w : RegWidth} : Operation w → Bool
  | .ADD_e .. | .LDR .. | .LDP .. | .MOVZ .. | .MOVK .. | .AUTISP _ => true
  | _ => false

/-- **An item of an epilogue**: an instruction of an epilogue's kind (`epiOp`), or an item that
occupies no bytes and is not a label: CFI other than a procedure's bounds, a comment, `.loc` or
a TLS-descriptor call marker. -/
def epiItem : Item → Bool
  | .kraken (.instr ⟨_, op⟩) => epiOp op
  | .cfi .startproc | .cfi .endproc => false
  | .cfi _ | .comment _ | .loc .. | .tlsdescCall _ => true
  | _ => false

/-- **The labels an item names**: a directive's labels (`Directive.usedLabels`: an instruction's
operands and a literal load's label, a data word's expression) and the symbols under its
relocation operators (`Directive.usedSymbols`: `:got:`, `:got_lo12:`, the TLS ones). A
TLS-descriptor call marker or a `.comm` names a symbol, not code. -/
def mentions : Item → List Kraken.Label
  | .kraken d => Directive.usedLabels d ++ (Directive.usedSymbols d).map (·.2)
  | _ => []

/-! ## The specification -/

/-- **The procedure of `pre` stored the guard into the slot `co`**: `pre` ends inside a procedure
(a `.cfi_startproc`, and no procedure bound since) in which the canary store of `co`
(`storeItems co`) is complete, and `co < 2 ^ 64`. -/
def StoredIn (pre : List Item) (co : Nat) : Prop :=
  co < 2 ^ 64 ∧ ∃ a b c, pre = a ++ .cfi .startproc :: (b ++ storeItems co ++ c) ∧
    ∀ x ∈ b ++ c, procItem x = false

/-- **`pre` ends with the canary check of the slot `co` and an epilogue**: the check, skipping to
a reserved label `ok`, then only epilogue items (`epiItem`). -/
def Window (pre : List Item) (co : Nat) : Prop :=
  ∃ q ok E, pre = q ++ checkItems co ok ++ E ∧ isOkName ok = true ∧ ∀ x ∈ E, epiItem x = true

/-- **A return after the items `pre` is guarded**: they end with the check of a slot that their
procedure stored. -/
def Guarded (pre : List Item) : Prop := ∃ co, Window pre co ∧ StoredIn pre co

/-- **An item `it`, followed by `post`, names reserved skip labels only as their check does**:
every reserved label `l` it names (`isOkName`), it is `b.eq l`, followed by
`bl __stack_chk_fail` and `l:`. -/
def FailRef (it : Item) (post : List Item) : Prop :=
  ∀ l ∈ mentions it, isOkName l = true →
    it = .kraken (beqOk l) ∧ ∃ post', post = .kraken failCall :: .kraken (.label l) :: post'

/-- **The stack-protector specification** (see the module documentation). -/
structure ProtectorSpec (p : Program) : Prop where
  /-- Clause 1: every return in code is guarded. -/
  rets : ∀ s ∈ p.sections, s.name.isCode = true → ∀ pre i post,
    s.items = pre ++ .kraken (.instr i) :: post → isRet i = true → Guarded pre
  /-- Clause 2: reserved skip labels are named only by their checks' `b.eq`. -/
  refs : ∀ s ∈ p.sections, ∀ pre it post, s.items = pre ++ it :: post → FailRef it post

/-! ## Recognising a store and a check

On the items before a point, in reverse (`r`, the most recent first). -/

/-- The directive of an item, if it is one. -/
def dirOf : Item → Option Directive
  | .kraken d => some d
  | _ => none

/-- `r` (reversed items) starts with the code `c`, reversed. -/
def endsWith (r : List Item) (c : Code) : Bool :=
  decide ((r.take c.length).map dirOf = c.reverse.map some)

/-- The shift of a `movz`/`movk`. -/
def shiftOf {w : RegWidth} : MovShift w → Nat
  | .LSL0 => 0
  | .LSL16 => 16
  | .LSL32 => 32
  | .LSL48 => 48

/-- The value a `movz` and the `movk`s after it put in their register, read in reverse from
the last `movk`: each halfword at its shift, added up. -/
def movRev : List Item → Option Nat
  | .kraken (.instr ⟨_, .MOVK _ (.int64 v) sh⟩) :: r =>
    (movRev r).map (· + v.toBitVec.toNat * 2 ^ shiftOf sh)
  | .kraken (.instr ⟨_, .MOVZ _ (.int64 v) sh⟩) :: _ => some (v.toBitVec.toNat * 2 ^ shiftOf sh)
  | _ => none

/-- **The slot an access `m` names**, `r` the reversed items before the access: `[sp, #co]`, or
`[x16]` after `movz`/`movk x16, #co` and `add x16, sp, x16, uxtx` (`canaryAddrProg`). A
candidate only: the caller compares the items with the code of the slot it gives. -/
def slotCo (m : AddrExpr) (r : List Item) : Option Nat :=
  match m with
  | { base := .low .SP _, off := .imm { imm := .int64 v, index := none } } => some v.toBitVec.toNat
  | _ => match r with
    | _ :: r' => movRev r'
    | [] => none

/-- A candidate slot `co`, kept if `co < 2 ^ 64` and `r` starts with `code co`, reversed. -/
def matchAt (cand : Option Nat) (code : Nat → Code) (r : List Item) : Option Nat :=
  match cand with
  | some co => if co < 2 ^ 64 ∧ endsWith r (code co) = true then some co else none
  | none => none

/-- The address of a `str`, if the item is one. -/
def strAddr : Item → Option AddrExpr
  | .kraken (.instr ⟨_, .STR _ m⟩) => some m
  | _ => none

/-- The address of an `ldr` from memory, if the item is one. -/
def ldrAddr : Item → Option AddrExpr
  | .kraken (.instr ⟨_, .LDR _ (.addr m)⟩) => some m
  | _ => none

/-- **The slot whose canary store `r` (reversed) starts with**, if any: the store ends with
`str x17, m; mov x17, #0`. -/
def storeEnd (r : List Item) : Option Nat :=
  matchAt (match r with
    | _ :: s :: r' => (strAddr s).bind (slotCo · r')
    | _ => none) canaryStoreProg r

/-- **The slot whose canary check `w` (reversed) starts with**, if any: the check ends with
`ok:` (a reserved label), after `b.eq ok` and `bl __stack_chk_fail`, and the comparison's
`ldr x17, m` is 6 instructions before them. -/
def checkEnd (w : List Item) : Option Nat :=
  match w with
  | .kraken (.label ok) :: _ :: _ :: r' =>
    if isOkName ok then
      matchAt (match r'.drop 6 with
        | s :: r'' => (ldrAddr s).bind (slotCo · r'')
        | [] => none) (canaryCheckProg · ok) w
    else none
  | _ => none

/-- **The slot of the check before a return**, `r` the reversed items before it: after the
epilogue items, the check. -/
def retWindow (r : List Item) : Option Nat := checkEnd (r.dropWhile epiItem)

/-! ## The procedure's stores -/

/-- One item of the procedure's stores, `r` the reversed items up to it (it first): a new
procedure at `.cfi_startproc`, none after `.cfi_endproc`, otherwise the slot of a store ending
there added (inside a procedure). -/
def stepStores (st : Option (List Nat)) (r : List Item) : Option (List Nat) :=
  match r with
  | .cfi .startproc :: _ => some []
  | .cfi .endproc :: _ => none
  | _ => match st, storeEnd r with
    | some cs, some co => some (co :: cs)
    | st, _ => st

/-- **The stores of the procedure the reversed items `r` end in**: the slots of the canary
stores since its `.cfi_startproc`; `none` outside a procedure. -/
def stores : List Item → Option (List Nat)
  | [] => none
  | x :: r => stepStores (stores r) (x :: r)

/-- Why the return after the reversed items `r` is not guarded, `st` their procedure's stores. -/
def retIssue (r : List Item) (st : Option (List Nat)) : Option String :=
  match retWindow r, st with
  | none, _ =>
    some "a return without the stack protector's canary check right before it (the canary \
      compared with __stack_chk_guard, b.eq to a .Lssp_ok label after bl __stack_chk_fail, then \
      only the epilogue)"
  | some _, none => some "a return outside a procedure (no .cfi_startproc before it)"
  | some co, some cs =>
    if co ∈ cs then none
    else some s!"a canary check of the slot sp + {co} that the procedure does not store the \
      guard into"

/-! ## The check -/

/-- Why the item `x` is an unguarded return, `rev` the reversed items before it and `st` their
procedure's stores. -/
def itemRetIssue (x : Item) (rev : List Item) (st : Option (List Nat)) : Option String :=
  match x with
  | .kraken (.instr i) => if isRet i then retIssue rev st else none
  | _ => none

/-- The returns' issues of the `si`-th section entry, from the item at index `ii`: `rev` the
items before it, reversed, `st` their procedure's stores, `acc` the issues so far, reversed. -/
def retScan (si : Nat) : List (Pos × String) → Nat → List Item → Option (List Nat) → List Item →
    List (Pos × String)
  | acc, _, _, _, [] => acc.reverse
  | acc, ii, rev, st, x :: xs =>
    let acc := match itemRetIssue x rev st with
      | some e => (Pos.item si ii, e) :: acc
      | none => acc
    retScan si acc (ii + 1) (x :: rev) (stepStores st (x :: rev)) xs

/-- The item `it`, followed by `post`, names the reserved label `l` as its check does. -/
def refOk (l : Kraken.Label) (it : Item) (post : List Item) : Bool :=
  decide (dirOf it = some (beqOk l)) && match post with
    | a :: b :: _ => decide (dirOf a = some failCall) && decide (dirOf b = some (.label l))
    | _ => false

/-- A reserved label the item `it`, followed by `post`, names other than as its check does. -/
def itemRefIssue (it : Item) (post : List Item) : Option Kraken.Label :=
  (mentions it).find? fun l => isOkName l && !refOk l it post

/-- The references' issues of the `si`-th section entry, from the item at index `ii`. -/
def refScan (si : Nat) : List (Pos × String) → Nat → List Item → List (Pos × String)
  | acc, _, [] => acc.reverse
  | acc, ii, it :: post =>
    let acc := match itemRefIssue it post with
      | some l => (Pos.item si ii, s!"a reference to {l}, a stack protector check's skip label, \
          other than its check's b.eq (directly before bl __stack_chk_fail and {l}:)") :: acc
      | none => acc
    refScan si acc (ii + 1) post

/-- The issues of a section entry, the `si`-th: its returns' if it is code, and its
references'. -/
def sectionIssues (si : Nat) (s : Section) : List (Pos × String) :=
  (if s.name.isCode then retScan si [] 0 [] none s.items else []) ++ refScan si [] 0 s.items

/-- **The stack-protector check** (`ProtectorSpec`): every section entry's issues
(`sectionIssues`). Linear in the program. -/
def protectorIssues (p : Program) : List (Pos × String) :=
  p.sections.zipIdx.flatMap fun (s, si) => sectionIssues si s

/-! ## The check decides the specification

The recognisers first: `endsWith` is a prefix (`endsWith_iff`), `slotCo` decodes the slots
`Frame` emits (`slotCo_canary`, through `movRev_movInto`), so `storeEnd`, `checkEnd` and
`retWindow` recognise exactly the reversed store, check and check-and-epilogue
(`storeEnd_eq_some`, `checkEnd_eq_some`, `retWindow_eq_some`). Then `stores` is the procedure's
stores (`stores_spec`), so `retIssue` decides `Guarded` (`retIssue_eq_none`, `guarded_iff`), and
the scans decide the two clauses (`retScan_eq_nil`, `refScan_eq_nil`). -/

theorem dirOf_eq_some {it : Item} {d : Directive} : dirOf it = some d ↔ it = .kraken d := by
  cases it <;> simp [dirOf]

theorem take_map_dirOf_iff : ∀ (d : List Directive) (r : List Item),
    (r.take d.length).map dirOf = d.map some ↔ ∃ t, r = d.map (Item.kraken (A := aarch64)) ++ t
  | [], r => by simp
  | x :: d, [] => by simp
  | x :: d, y :: r => by
    simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.cons.injEq,
      take_map_dirOf_iff d r, dirOf_eq_some, List.cons_append]
    constructor
    · rintro ⟨rfl, t, rfl⟩; exact ⟨t, rfl, rfl⟩
    · rintro ⟨t, h1, h2⟩; exact ⟨h1, t, h2⟩

theorem endsWith_iff {r : List Item} {c : Code} :
    endsWith r c = true ↔ ∃ t, r = (Emit.items c).reverse ++ t := by
  rw [endsWith, decide_eq_true_iff, ← List.length_reverse, take_map_dirOf_iff]
  simp [Emit.items, List.map_reverse]

theorem matchAt_eq_some {cand : Option Nat} {code : Nat → Code} {r : List Item} {co : Nat} :
    matchAt cand code r = some co ↔ cand = some co ∧ co < 2 ^ 64 ∧ endsWith r (code co) = true := by
  unfold matchAt
  cases cand with
  | none => simp
  | some c =>
    by_cases h : c < 2 ^ 64 ∧ endsWith r (code c) = true
    · simp only [h, and_self, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, h⟩
      · rintro ⟨rfl, -⟩; rfl
    · simp only [h, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_iff, not_and]
      rintro rfl h1 h2; exact h ⟨h1, h2⟩


theorem shiftOf_movShift {s : Nat} (h : s ∈ [0, 16, 32, 48]) : shiftOf (movShift s) = s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem toNat_ofNat_half {v : Nat} (h : v < 2 ^ 16) : (Int64.ofNat v).toBitVec.toNat = v := by
  simp; omega

/-- A `movk x16` of `(v, s)`, as an item. -/
abbrev movkItem (q : Nat × Nat) : Item :=
  .kraken (Emit.ins (.MOVK (xz .X16) (.int64 (.ofNat q.1)) (movShift q.2)))

theorem movRev_run {v0 s0 : Nat} (hv0 : v0 < 2 ^ 16) (hs0 : s0 ∈ [0, 16, 32, 48]) (t : List Item) :
    ∀ qs : List (Nat × Nat), (∀ q ∈ qs, q.1 < 2 ^ 16 ∧ q.2 ∈ [0, 16, 32, 48]) →
    movRev (qs.map movkItem ++
        .kraken (Emit.ins (.MOVZ (xz .X16) (.int64 (.ofNat v0)) (movShift s0))) :: t) =
      some (v0 * 2 ^ s0 + (qs.map fun q => q.1 * 2 ^ q.2).sum)
  | [], _ => by
    simp only [List.map_nil, List.nil_append, Emit.ins, movRev, List.sum_nil, Nat.add_zero]
    rw [toNat_ofNat_half hv0, shiftOf_movShift hs0]
  | q :: qs, h => by
    have hq := h q List.mem_cons_self
    have ih := movRev_run hv0 hs0 t qs fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.cons_append, movkItem, Emit.ins, movRev] at ih ⊢
    rw [ih]
    simp only [Option.map_some, List.sum_cons, toNat_ofNat_half hq.1,
      shiftOf_movShift hq.2, Option.some.injEq]
    omega

theorem movValue_eq_sum : ∀ ps : List (Nat × Nat),
    Adjust.movValue ps = (ps.map fun q => q.1 * 2 ^ q.2).sum
  | [] => rfl
  | p :: ps => by simp [Adjust.movValue, ← movValue_eq_sum ps]

theorem movPart_ok (n s : Nat) (hs : s ∈ [0, 16, 32, 48]) :
    ∀ q ∈ Adjust.movPart n s, q.1 < 2 ^ 16 ∧ q.2 ∈ [0, 16, 32, 48] := by
  unfold Adjust.movPart
  split
  · simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q rfl
    exact ⟨Nat.mod_lt _ (by decide), by simpa using hs⟩

theorem movRev_movInto {co : Nat} (h : co < 2 ^ 64) (t : List Item) :
    movRev ((Emit.items (movInto .X16 co)).reverse ++ t) = some co := by
  have hrest : ∀ q ∈ Adjust.movPart co 16 ++ Adjust.movPart co 32 ++ Adjust.movPart co 48,
      q.1 < 2 ^ 16 ∧ q.2 ∈ [0, 16, 32, 48] := by
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact movPart_ok co 16 (by decide) q hq
    · exact movPart_ok co 32 (by decide) q hq
    · exact movPart_ok co 48 (by decide) q hq
  have e := movRev_run (v0 := co % 2 ^ 16) (s0 := 0) (Nat.mod_lt _ (by decide)) (by decide) t
    (Adjust.movPart co 16 ++ Adjust.movPart co 32 ++ Adjust.movPart co 48).reverse
    (fun q hq => hrest q (List.mem_reverse.mp hq))
  have hv := Adjust.movValue_movParts h
  rw [movValue_eq_sum] at hv
  simp only [Adjust.movParts, List.map_cons, List.sum_cons] at hv
  simp only [movInto, Adjust.movParts, Emit.items, List.map_cons, List.reverse_cons,
    List.append_assoc, List.singleton_append, List.map_map]
  simp only [List.map_reverse, List.sum_reverse, List.append_assoc] at e hv
  rw [hv] at e
  exact e


theorem toNat_ofInt_small {k : Nat} (h : k ≤ scaledMax) : (Int64.ofInt k).toBitVec.toNat = k := by
  simp [Int64.toBitVec_ofInt]
  simp [scaledMax] at h
  omega

theorem slotCo_canary {co : Nat} (h : co < 2 ^ 64) (t : List Item) :
    slotCo (canaryMem co) ((Emit.items (canaryAddrProg co)).reverse ++ t) = some co := by
  unfold canaryMem canaryAddrProg
  by_cases hs : co ≤ scaledMax
  · simp only [hs, ↓reduceIte, spAddr, spReg, slotCo]
    rw [toNat_ofInt_small hs]
  · simp only [hs, ↓reduceIte, Emit.items, List.map_append, List.reverse_append, List.map_cons,
      List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      slotCo, xs]
    have := movRev_movInto h t
    simp only [Emit.items] at this
    exact this

theorem storeItems_rev (co : Nat) : (storeItems co).reverse =
    [.kraken (movZero .X17), .kraken (Emit.ins (.STR (xz .X17) (canaryMem co)))] ++
      (Emit.items (canaryAddrProg co)).reverse ++
      (Emit.items (guardAddrProg ++ [Emit.ldr .X17 .X16 (.int64 0)])).reverse := by
  simp [storeItems, canaryStoreProg, Emit.items, List.reverse_append]

theorem storeEnd_eq_some {r : List Item} {co : Nat} :
    storeEnd r = some co ↔ co < 2 ^ 64 ∧ ∃ t, r = (storeItems co).reverse ++ t := by
  constructor
  · intro h
    obtain ⟨-, h1, h2⟩ := matchAt_eq_some.mp h
    exact ⟨h1, endsWith_iff.mp h2⟩
  · rintro ⟨h1, t, rfl⟩
    refine matchAt_eq_some.mpr ⟨?_, h1, endsWith_iff.mpr ⟨t, rfl⟩⟩
    rw [storeItems_rev]
    simp only [List.cons_append, List.append_assoc, strAddr, Emit.ins,
      Option.bind_some]
    exact slotCo_canary h1 _

theorem checkItems_rev (co : Nat) (ok : Kraken.Label) : (checkItems co ok).reverse =
    [.kraken (.label ok), .kraken failCall, .kraken (beqOk ok), .kraken (movZero .X17),
      .kraken (movZero .X16),
      .kraken (Emit.ins (.SUBS_s (.low .XZR .W64) (xz .X17) ⟨xz .X16, 0, .LSL⟩)),
      .kraken (Emit.ldr .X16 .X16 (.int64 0))] ++ (Emit.items guardAddrProg).reverse ++
      [.kraken (Emit.ins (.LDR (xz .X17) (.addr (canaryMem co))))] ++
      (Emit.items (canaryAddrProg co)).reverse := by
  simp [checkItems, canaryCheckProg, canaryCmpProg, Emit.items, List.reverse_append]

theorem checkEnd_eq_some {w : List Item} {co : Nat} :
    checkEnd w = some co ↔
      co < 2 ^ 64 ∧ ∃ ok t, w = (checkItems co ok).reverse ++ t ∧ isOkName ok = true := by
  constructor
  · intro h
    unfold checkEnd at h
    split at h
    · rename_i ok _ _ r'
      by_cases hok : isOkName ok = true
      · simp only [hok, ↓reduceIte] at h
        obtain ⟨-, h1, h2⟩ := matchAt_eq_some.mp h
        obtain ⟨t, ht⟩ := endsWith_iff.mp h2
        exact ⟨h1, ok, t, ht, hok⟩
      · simp [hok] at h
    · cases h
  · rintro ⟨h1, ok, t, rfl, hok⟩
    rw [checkItems_rev]
    simp only [List.cons_append, List.append_assoc, checkEnd, hok,
      ↓reduceIte]
    refine matchAt_eq_some.mpr ⟨?_, h1, endsWith_iff.mpr ⟨t, ?_⟩⟩
    · simp [guardAddrProg, Emit.gotLoad, Emit.items, ldrAddr, Emit.ins]
      exact slotCo_canary h1 _
    · have := checkItems_rev co ok
      simp only [checkItems] at this
      rw [this]; simp

theorem dropWhile_append_of_neg {p : Item → Bool} {y : Item} (hy : p y = false) :
    ∀ (E t : List Item), (∀ x ∈ E, p x = true) → (E ++ y :: t).dropWhile p = y :: t
  | [], t, _ => by simp [hy]
  | x :: E, t, h => by
    rw [List.cons_append, List.dropWhile_cons, h x List.mem_cons_self]
    exact dropWhile_append_of_neg hy E t fun z hz => h z (List.mem_cons_of_mem _ hz)

theorem mem_takeWhile {p : Item → Bool} {x : Item} :
    ∀ {l : List Item}, x ∈ l.takeWhile p → p x = true
  | [], h => by simp at h
  | y :: l, h => by
    rw [List.takeWhile_cons] at h
    cases hy : p y
    · simp [hy] at h
    · simp only [hy, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h
      · exact hy
      · exact mem_takeWhile h

theorem retWindow_eq_some {r : List Item} {co : Nat} :
    retWindow r = some co ↔ co < 2 ^ 64 ∧ ∃ ok E t,
      r = E ++ (checkItems co ok).reverse ++ t ∧ isOkName ok = true ∧ ∀ x ∈ E, epiItem x = true := by
  unfold retWindow
  rw [checkEnd_eq_some]
  constructor
  · rintro ⟨h1, ok, t, ht, hok⟩
    refine ⟨h1, ok, r.takeWhile epiItem, t, ?_, hok, fun x hx => mem_takeWhile hx⟩
    rw [List.append_assoc, ← ht, List.takeWhile_append_dropWhile]
  · rintro ⟨h1, ok, E, t, rfl, hok, hE⟩
    refine ⟨h1, ok, t, ?_, hok⟩
    rw [checkItems_rev]
    simp only [List.cons_append, List.append_assoc]
    exact dropWhile_append_of_neg rfl E _ hE


/-! ## The procedure's stores, characterised -/

/-- The reversed items `r` end inside a procedure. -/
def InProcR (r : List Item) : Prop :=
  ∃ b a, r = b ++ .cfi .startproc :: a ∧ ∀ x ∈ b, procItem x = false

/-- `StoredIn`, on the reversed items. -/
def StoredInR (r : List Item) (co : Nat) : Prop :=
  co < 2 ^ 64 ∧ ∃ c b a, r = c ++ (storeItems co).reverse ++ b ++ .cfi .startproc :: a ∧
    ∀ x ∈ c ++ b, procItem x = false

theorem inProcR_cons {x : Item} {r : List Item} (hx : procItem x = false) :
    InProcR (x :: r) ↔ InProcR r := by
  constructor
  · rintro ⟨b, a, h, hb⟩
    cases b with
    | nil => cases h; cases hx
    | cons y b =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact ⟨b, a, h.2, fun z hz => hb z (List.mem_cons_of_mem _ hz)⟩
  · rintro ⟨b, a, rfl, hb⟩
    refine ⟨x :: b, a, rfl, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact hb z hz

theorem inProcR_append {r : List Item} :
    ∀ {W : List Item}, (∀ y ∈ W, procItem y = false) → (InProcR (W ++ r) ↔ InProcR r)
  | [], _ => Iff.rfl
  | y :: W, h => by
    rw [List.cons_append, inProcR_cons (h y List.mem_cons_self)]
    exact inProcR_append fun z hz => h z (List.mem_cons_of_mem _ hz)

theorem storeItems_noProc (co : Nat) : ∀ y ∈ storeItems co, procItem y = false := by
  intro y hy
  simp only [storeItems, Emit.items, List.mem_map] at hy
  obtain ⟨_, _, rfl⟩ := hy
  rfl

theorem storeItems_rev_ne_nil (co : Nat) : (storeItems co).reverse ≠ [] := by
  rw [storeItems_rev]; simp

theorem tail_of_cons_eq {x : Item} {r W t : List Item} (hW : W ≠ []) (h : x :: r = W ++ t) :
    r = W.tail ++ t := by
  have := congrArg List.tail h
  rw [List.tail_cons, List.tail_append_of_ne_nil hW] at this
  exact this

theorem storedInR_cons {x : Item} {r : List Item} {co : Nat} (hx : procItem x = false) :
    StoredInR (x :: r) co ↔ (storeEnd (x :: r) = some co ∧ InProcR r) ∨ StoredInR r co := by
  have hS : ∀ y ∈ (storeItems co).reverse.tail, procItem y = false := fun y hy =>
    storeItems_noProc co y (List.mem_reverse.mp (List.mem_of_mem_tail hy))
  constructor
  · rintro ⟨h64, c, b, a, h, hcb⟩
    cases c with
    | nil =>
      simp only [List.nil_append, List.append_assoc] at h
      refine .inl ⟨storeEnd_eq_some.mpr ⟨h64, _, h⟩, ?_⟩
      rw [tail_of_cons_eq (storeItems_rev_ne_nil co) h, inProcR_append hS]
      exact ⟨b, a, rfl, fun z hz => hcb z (by simp [hz])⟩
    | cons y c =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact .inr ⟨h64, c, b, a, h.2, fun z hz => hcb z (List.mem_cons_of_mem _ hz)⟩
  · rintro (⟨he, hp⟩ | ⟨h64, c, b, a, h, hcb⟩)
    · obtain ⟨h64, t, ht⟩ := storeEnd_eq_some.mp he
      rw [tail_of_cons_eq (storeItems_rev_ne_nil co) ht, inProcR_append hS] at hp
      obtain ⟨b, a, rfl, hb⟩ := hp
      exact ⟨h64, [], b, a, by simpa using ht, by simpa using hb⟩
    · refine ⟨h64, x :: c, b, a, by simp [h], fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact hcb z hz

theorem stepStores_noProc {x : Item} {r : List Item} (st : Option (List Nat))
    (hx : procItem x = false) :
    stepStores st (x :: r) = match st, storeEnd (x :: r) with
      | some cs, some co => some (co :: cs)
      | st, _ => st := by
  cases x with
  | cfi c => cases c <;> first | rfl | cases hx
  | _ => rfl

theorem not_inProcR_endproc (r : List Item) : ¬ InProcR (.cfi .endproc :: r) := by
  rintro ⟨b, a, h, hb⟩
  cases b with
  | nil => cases h
  | cons y b =>
    simp only [List.cons_append, List.cons.injEq] at h
    have := hb y List.mem_cons_self
    rw [← h.1] at this; cases this

theorem not_storedInR_proc {x : Item} (hx : procItem x = true) (r : List Item) (co : Nat) :
    ¬ StoredInR (x :: r) co := by
  rintro ⟨-, c, b, a, h, hcb⟩
  cases c with
  | nil =>
    rw [List.nil_append, storeItems_rev] at h
    simp only [List.cons_append, List.cons.injEq] at h
    rw [h.1] at hx; cases hx
  | cons y c =>
    simp only [List.cons_append, List.cons.injEq] at h
    have := hcb y List.mem_cons_self
    rw [← h.1, hx] at this; cases this

/-- **`stores` is the procedure's stores**: defined exactly inside a procedure (`InProcR`), and
then the slots `StoredInR` names. -/
theorem stores_spec : ∀ r : List Item, ((stores r).isSome = true ↔ InProcR r) ∧
    ∀ cs, stores r = some cs → ∀ co, co ∈ cs ↔ StoredInR r co
  | [] => by
    refine ⟨?_, fun cs h => by cases h⟩
    simp only [stores, Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨b, a, h, -⟩
    cases b <;> cases h
  | x :: r => by
    obtain ⟨ih1, ih2⟩ := stores_spec r
    by_cases hsp : x = .cfi .startproc
    · subst hsp
      refine ⟨by simpa [stores, stepStores] using ⟨[], r, rfl, by simp⟩, fun cs h co => ?_⟩
      simp only [stores, stepStores, Option.some.injEq] at h
      subst h
      simpa using not_storedInR_proc rfl r co
    by_cases hep : x = .cfi .endproc
    · subst hep
      refine ⟨by simpa [stores, stepStores] using not_inProcR_endproc r, fun cs h => ?_⟩
      simp [stores, stepStores] at h
    have hx : procItem x = false := by
      cases x with
      | cfi c => cases c <;> first | rfl | simp_all
      | _ => rfl
    have hst : stores (x :: r) = stepStores (stores r) (x :: r) := rfl
    rw [hst, stepStores_noProc _ hx, inProcR_cons hx]
    cases hr : stores r with
    | none =>
      have hn : ¬ InProcR r := by rw [← ih1, hr]; simp
      refine ⟨by simpa using hn, fun cs h => ?_⟩
      cases h
    | some cs₀ =>
      have hp : InProcR r := ih1.mp (by rw [hr]; rfl)
      refine ⟨by cases storeEnd (x :: r) <;> simpa using hp, fun cs h co => ?_⟩
      rw [storedInR_cons hx]
      cases he : storeEnd (x :: r) with
      | none =>
        simp only [he, Option.some.injEq] at h
        subst h
        rw [ih2 cs₀ hr co]
        simp
      | some co₀ =>
        simp only [he, Option.some.injEq] at h
        subst h
        rw [List.mem_cons, ih2 cs₀ hr co]
        constructor
        · rintro (rfl | h)
          · exact .inl ⟨rfl, hp⟩
          · exact .inr h
        · rintro (⟨h, -⟩ | h)
          · exact .inl (Option.some.inj h).symm
          · exact .inr h

/-- `Window`, on the reversed items. -/
def WindowR (r : List Item) (co : Nat) : Prop :=
  ∃ ok E t, r = E ++ (checkItems co ok).reverse ++ t ∧ isOkName ok = true ∧
    ∀ x ∈ E, epiItem x = true

/-- `Guarded`, on the reversed items. -/
def GuardedR (r : List Item) : Prop := ∃ co, WindowR r co ∧ StoredInR r co

theorem retIssue_eq_none {r : List Item} : retIssue r (stores r) = none ↔ GuardedR r := by
  constructor
  · intro h
    unfold retIssue at h
    cases hw : retWindow r with
    | none => simp [hw] at h
    | some co =>
      cases hs : stores r with
      | none => simp [hw, hs] at h
      | some cs =>
        simp only [hw, hs] at h
        by_cases hc : co ∈ cs
        · obtain ⟨-, ok, E, t, ht, hok, hE⟩ := retWindow_eq_some.mp hw
          exact ⟨co, ⟨ok, E, t, ht, hok, hE⟩, ((stores_spec r).2 cs hs co).mp hc⟩
        · simp [hc] at h
  · rintro ⟨co, ⟨ok, E, t, ht, hok, hE⟩, hS⟩
    have hw : retWindow r = some co := retWindow_eq_some.mpr ⟨hS.1, ok, E, t, ht, hok, hE⟩
    have hp : InProcR r := by
      obtain ⟨-, c, b, a, h, hcb⟩ := hS
      refine ⟨c ++ (storeItems co).reverse ++ b, a, by simp [h], fun z hz => ?_⟩
      simp only [List.mem_append] at hz
      rcases hz with (hz | hz) | hz
      · exact hcb z (by simp [hz])
      · exact storeItems_noProc co z (List.mem_reverse.mp hz)
      · exact hcb z (by simp [hz])
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp ((stores_spec r).1.mpr hp)
    have hc : co ∈ cs := ((stores_spec r).2 cs hcs co).mpr hS
    simp [retIssue, hw, hcs, hc]

theorem guarded_iff (pre : List Item) : Guarded pre ↔ GuardedR pre.reverse := by
  constructor
  · rintro ⟨co, ⟨q, ok, E, rfl, hok, hE⟩, h64, a, b, c, h, hbc⟩
    refine ⟨co, ⟨ok, E.reverse, q.reverse, by simp [checkItems], hok,
      fun x hx => hE x (List.mem_reverse.mp hx)⟩, h64, c.reverse, b.reverse, a.reverse, ?_,
      fun x hx => hbc x (by simp at hx ⊢; exact hx.symm)⟩
    rw [h]; simp
  · rintro ⟨co, ⟨ok, E, t, ht, hok, hE⟩, h64, c, b, a, h, hcb⟩
    have ht' := congrArg List.reverse ht
    have h' := congrArg List.reverse h
    simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
      List.append_assoc] at ht' h'
    refine ⟨co, ⟨t.reverse, ok, E.reverse, by simp [ht', checkItems], hok,
      fun x hx => hE x (List.mem_reverse.mp hx)⟩, h64, a.reverse, b.reverse, c.reverse,
      by simp [h'], fun x hx => hcb x (by simp at hx ⊢; exact hx.symm)⟩


/-! ### The scans -/

theorem split_cons {x y : Item} {xs pre post : List Item} :
    x :: xs = pre ++ y :: post ↔ (pre = [] ∧ x = y ∧ xs = post) ∨
      ∃ pre', pre = x :: pre' ∧ xs = pre' ++ y :: post := by
  cases pre with
  | nil => simp [eq_comm]
  | cons z pre =>
    simp only [List.cons_append, List.cons.injEq, reduceCtorEq, false_and, false_or]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨pre, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨pre', ⟨rfl, rfl⟩, h⟩; exact ⟨rfl, h⟩

theorem itemRetIssue_eq_none {x : Item} {rev : List Item} :
    itemRetIssue x rev (stores rev) = none ↔
      ∀ i, x = .kraken (.instr i) → isRet i = true → GuardedR rev := by
  unfold itemRetIssue
  split
  · rename_i i
    cases hr : isRet i
    · simp [hr]
    · simp [hr, retIssue_eq_none]
  · rename_i h
    simp only [true_iff]
    rintro i rfl
    exact absurd rfl (h i)

theorem retScan_eq_nil (si : Nat) : ∀ (xs : List Item) (acc : List (Pos × String)) (ii : Nat)
    (rev : List Item), retScan si acc ii rev (stores rev) xs = [] ↔ acc = [] ∧
      ∀ pre i post, xs = pre ++ .kraken (.instr i) :: post → isRet i = true →
        GuardedR (pre.reverse ++ rev)
  | [], acc, ii, rev => by simp [retScan]
  | x :: xs, acc, ii, rev => by
    have e : stores (x :: rev) = stepStores (stores rev) (x :: rev) := rfl
    simp only [retScan, ← e]
    rw [retScan_eq_nil si xs]
    have hacc : (match itemRetIssue x rev (stores rev) with
        | some e => (Pos.item si ii, e) :: acc
        | none => acc) = [] ↔ acc = [] ∧ itemRetIssue x rev (stores rev) = none := by
      cases itemRetIssue x rev (stores rev) <;> simp
    rw [hacc, itemRetIssue_eq_none, and_assoc]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h0, h1⟩ pre i post hs hr
      rcases split_cons.mp hs with ⟨rfl, rfl, rfl⟩ | ⟨pre', rfl, rfl⟩
      · simpa using h0 i rfl hr
      · simpa using h1 pre' i post rfl hr
    · intro h
      refine ⟨fun i hx hr => by simpa using h [] i xs (by simp [hx]) hr,
        fun pre i post hs hr => by simpa using h (x :: pre) i post (by simp [hs]) hr⟩

theorem refOk_iff {l : Kraken.Label} {it : Item} {post : List Item} :
    refOk l it post = true ↔
      it = .kraken (beqOk l) ∧ ∃ post', post = .kraken failCall :: .kraken (.label l) :: post' := by
  unfold refOk
  rw [Bool.and_eq_true, decide_eq_true_iff, dirOf_eq_some]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    split at h
    · rename_i a b post'
      simp only [Bool.and_eq_true, decide_eq_true_iff, dirOf_eq_some] at h
      exact ⟨post', by rw [h.1, h.2]⟩
    · cases h
  · rintro ⟨post', rfl⟩
    simp [dirOf]

theorem itemRefIssue_eq_none {it : Item} {post : List Item} :
    itemRefIssue it post = none ↔ FailRef it post := by
  unfold itemRefIssue FailRef
  rw [List.find?_eq_none]
  refine forall_congr' fun l => forall_congr' fun _ => ?_
  rw [← refOk_iff]
  cases isOkName l <;> cases refOk l it post <;> simp

theorem refScan_eq_nil (si : Nat) : ∀ (L : List Item) (acc : List (Pos × String)) (ii : Nat),
    refScan si acc ii L = [] ↔ acc = [] ∧ ∀ pre it post, L = pre ++ it :: post → FailRef it post
  | [], acc, ii => by simp [refScan]
  | it :: L, acc, ii => by
    simp only [refScan]
    rw [refScan_eq_nil si L]
    have hacc : (match itemRefIssue it L with
        | some l => (Pos.item si ii, s!"a reference to {l}, a stack protector check's skip \
            label, other than its check's b.eq (directly before bl __stack_chk_fail and \
            {l}:)") :: acc
        | none => acc) = [] ↔ acc = [] ∧ itemRefIssue it L = none := by
      cases itemRefIssue it L <;> simp
    rw [hacc, itemRefIssue_eq_none, and_assoc]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h0, h1⟩ pre y post hs
      rcases split_cons.mp hs with ⟨rfl, rfl, rfl⟩ | ⟨pre', rfl, rfl⟩
      · exact h0
      · exact h1 pre' y post rfl
    · intro h
      exact ⟨h [] it L rfl, fun pre y post hs => h (it :: pre) y post (by simp [hs])⟩

/-! ### The program -/

theorem sectionIssues_eq_nil (si : Nat) (s : Section) : sectionIssues si s = [] ↔
    (s.name.isCode = true → ∀ pre i post, s.items = pre ++ .kraken (.instr i) :: post →
      isRet i = true → Guarded pre) ∧
    ∀ pre it post, s.items = pre ++ it :: post → FailRef it post := by
  unfold sectionIssues
  rw [List.append_eq_nil_iff, refScan_eq_nil]
  simp only [true_and]
  refine and_congr_left fun _ => ?_
  cases hc : s.name.isCode
  · simp
  · have := retScan_eq_nil si s.items [] 0 []
    simp only [stores, true_and, List.append_nil] at this
    simp only [↓reduceIte, this, forall_const, guarded_iff]

/-- **The check decides the specification**: `protectorIssues p` is empty exactly when
`ProtectorSpec p` holds. -/
theorem protectorIssues_eq_nil_iff (p : Program) :
    protectorIssues p = [] ↔ ProtectorSpec p := by
  unfold protectorIssues
  rw [List.flatMap_eq_nil_iff]
  constructor
  · intro h
    have h' : ∀ s ∈ p.sections, ∃ si, sectionIssues si s = [] := by
      intro s hs
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hs
      exact ⟨i, h (s, i) (List.mem_zipIdx_iff_getElem?.mpr hi)⟩
    refine ⟨fun s hs hc pre i post he hr => ?_, fun s hs pre it post he => ?_⟩
    · obtain ⟨si, h1⟩ := h' s hs
      exact ((sectionIssues_eq_nil si s).mp h1).1 hc pre i post he hr
    · obtain ⟨si, h1⟩ := h' s hs
      exact ((sectionIssues_eq_nil si s).mp h1).2 pre it post he
  · rintro ⟨hr, hf⟩ ⟨s, si⟩ hm
    have hs : s ∈ p.sections := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hm)
    exact (sectionIssues_eq_nil si s).mpr ⟨hr s hs, hf s hs⟩

/-- **Soundness**: a program the check passes meets `ProtectorSpec`. -/
theorem protectorIssues_sound {p : Program} (h : protectorIssues p = []) : ProtectorSpec p :=
  (protectorIssues_eq_nil_iff p).mp h

end AArch64Asm.Protector
