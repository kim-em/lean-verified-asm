/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Program.Protector
public import AArch64Asm.Frame.Proof.Protector
public import AArch64Asm.Frame.Proof.Boundary

/-!
# Generated functions pass the stack-protector check: `protectorIssues_function`

Milestone 21, step 21.11. A program each of whose sections is a sequence of functions
`Frame.function` emits with `FrameConfig.stackProtector`, and of items with no return that name
no reserved skip label (`ProtPiece`), has no `Protector.protectorIssues`, so it meets
`Protector.ProtectorSpec`. The one premise is what `Frame.function` does not check: that no
body code part names a skip label (`PartOkFree`; a body may not define one or branch to one,
but may call one, take its address or load from it).

The proof follows `Frame.function`'s items (`function_eq`): `name:`, `.cfi_startproc`, the
signing and the prologue, the canary store of the slot `co = bodyBase + canaryOff`, the body
(`bodyItems`) and the final exit, then `.cfi_endproc`.
* The signing and the prologue have no return, no procedure bound and no skip label
  (`sign_plain`, `enter_plain`, from `stepProg_noRet`, `NoProc` and `frameSafeIn`).
* After the store, the code is `TailOk co`: no procedure bound, and every return preceded by the
  check of `co` and an epilogue (`Window`). `TailOk` is closed under `++` (`TailOk.append`).
  A code part has no return (`directiveProblem_noRet`) and no CFI (`markProblem_cfi`). A
  protected frame has no dynamic-area part (`dyn_problem`). An exit's items are the check, the
  epilogue's directives (`leaveProg_epi`, `retProg_eq`) and notes, and the return
  (`items_split`, `exit_ok`). So the body (`body_ok`) is `TailOk co`, and so are the final exit
  and the whole function (`retsOk_proc`).
* Each check names its skip label only in its `b.eq` (`checkItems_refsOk`), and nothing else
  of the frame code names one (`mentions_of_safe`, `isOkName_probeLabel`, `okFree_of`).

Guarded returns stay guarded with anything before them (`Guarded.append_left`), and right
references stay right with anything after them (`FailRef.append_right`), so the clauses hold for
a section's sequence of pieces (`RetsOk.append`, `RefsOk.append`). `NoProc` mirrors `NoNegate`
(`AArch64Asm.Frame.Proof.Boundary`) for `.cfi_startproc` and `.cfi_endproc`.
-/

@[expose] public section

open VerifiedAsm Kraken.AArch64 AArch64Asm.Protector

namespace AArch64Asm.Frame

namespace ProtGen

/-! ## A fragment's items -/

/-- The notes `Fragment.items` puts before the directive at `k`. -/
def atItems (f : Fragment) (k : Nat) : List Item :=
  (f.cfiBuckets[k]?.getD []).map .cfi ++ (f.tlsdescCallBuckets[k]?.getD []).map .tlsdescCall

theorem items_eq (f : Fragment) : f.items =
    (f.prog.zipIdx.flatMap fun (d, k) => atItems f k ++ [Item.kraken d]) ++
      atItems f f.prog.length := rfl

theorem mem_buckets {α : Type} (l : List (Nat × α)) (n : Nat) {k : Nat} {c : α}
    (h : c ∈ ((l.foldl (init := Array.replicate n ([] : List α)) fun b (k, c) =>
      if k < n then b.modify k (c :: ·) else b).map List.reverse)[k]?.getD []) : (k, c) ∈ l := by
  suffices H : ∀ (l₀ : List (Nat × α)) (b : Array (List α)),
      (∀ j c, c ∈ b[j]?.getD [] → (j, c) ∈ l) → (∀ e ∈ l₀, e ∈ l) →
      ∀ j c, c ∈ (l₀.foldl (init := b) fun b (k, c) =>
        if k < n then b.modify k (c :: ·) else b)[j]?.getD [] → (j, c) ∈ l by
    have h0 : ∀ j (c : α), c ∈ (Array.replicate n ([] : List α))[j]?.getD [] → (j, c) ∈ l := by
      intro j c hc
      rw [Array.getElem?_replicate] at hc
      split at hc <;> simp at hc
    refine H l (Array.replicate n []) h0 (fun e he => he) k c ?_
    rw [Array.getElem?_map] at h
    revert h
    cases (l.foldl (init := Array.replicate n ([] : List α)) fun b (k, c) =>
      if k < n then b.modify k (c :: ·) else b)[k]? <;> simp
  intro l₀
  induction l₀ with
  | nil => intro b hb _; exact hb
  | cons e l₀ ih =>
    intro b hb hl
    rw [List.foldl_cons]
    refine ih _ ?_ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    intro j c hc
    obtain ⟨k', c'⟩ := e
    dsimp only at hc
    split at hc
    · rw [Array.getElem?_modify] at hc
      split at hc
      · rename_i hkj
        subst hkj
        cases hbk : b[k']? with
        | none => simp [hbk] at hc
        | some x =>
          simp only [hbk, Option.map_some, Option.getD_some, List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact hl _ List.mem_cons_self
          · exact hb k' c (by simp [hbk, hc])
      · exact hb j c hc
    · exact hb j c hc

theorem mem_cfiBuckets {f : Fragment} {k : Nat} {c : CfiDirective}
    (h : c ∈ f.cfiBuckets[k]?.getD []) : (k, c) ∈ f.cfi :=
  mem_buckets f.cfi _ h

theorem mem_tlsBuckets {f : Fragment} {k : Nat} {l : Kraken.Label}
    (h : l ∈ f.tlsdescCallBuckets[k]?.getD []) : (k, l) ∈ f.tlsdescCalls :=
  mem_buckets f.tlsdescCalls _ h

/-- Every note before a directive is a CFI directive of the fragment or a TLS-descriptor call
marker. -/
theorem mem_atItems {f : Fragment} {k : Nat} {it : Item} (h : it ∈ atItems f k) :
    (∃ c, (k, c) ∈ f.cfi ∧ it = .cfi c) ∨ ∃ l, it = .tlsdescCall l := by
  simp only [atItems, List.mem_append, List.mem_map] at h
  rcases h with ⟨c, hc, rfl⟩ | ⟨l, -, rfl⟩
  · exact .inl ⟨c, mem_cfiBuckets hc, rfl⟩
  · exact .inr ⟨l, rfl⟩

theorem atItems_nil {f : Fragment} {k : Nat} (hc : ∀ e ∈ f.cfi, e.1 ≠ k)
    (ht : ∀ e ∈ f.tlsdescCalls, e.1 ≠ k) : atItems f k = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro it h
  simp only [atItems, List.mem_append, List.mem_map] at h
  rcases h with ⟨c, hm, -⟩ | ⟨l, hm, -⟩
  · exact hc _ (mem_cfiBuckets hm) rfl
  · exact ht _ (mem_tlsBuckets hm) rfl


/-- An item's directive is a `Fragment`'s, or the item is one of its notes: a CFI directive of the
fragment, or a TLS-descriptor call marker. -/
def NoteOf (f : Fragment) (it : Item) : Prop :=
  (∃ c, c ∈ f.cfi.map (·.2) ∧ it = .cfi c) ∨ ∃ l, it = .tlsdescCall l

theorem noteOf_of_mem_atItems {f : Fragment} {k : Nat} {it : Item} (h : it ∈ atItems f k) :
    NoteOf f it := by
  rcases mem_atItems h with ⟨c, hc, rfl⟩ | ⟨l, rfl⟩
  · exact .inl ⟨c, List.mem_map.mpr ⟨_, hc, rfl⟩, rfl⟩
  · exact .inr ⟨l, rfl⟩

/-- **A fragment's items** are its directives and its notes. -/
theorem mem_items {f : Fragment} {it : Item} (h : it ∈ f.items) :
    (∃ d ∈ f.prog, it = .kraken d) ∨ NoteOf f it := by
  rw [items_eq] at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨⟨d, k⟩, hk, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h
    · exact .inr (noteOf_of_mem_atItems h)
    · rw [List.mem_singleton] at h
      exact .inl ⟨d, List.fst_mem_of_mem_zipIdx hk, h⟩
  · exact .inr (noteOf_of_mem_atItems h)

/-- The items of directives at indices below `n`, when the fragment has no notes there. -/
theorem flatMap_atItems {f : Fragment} {n : Nat} (hc : ∀ e ∈ f.cfi, n ≤ e.1)
    (ht : ∀ e ∈ f.tlsdescCalls, n ≤ e.1) :
    ∀ (C : Code) (m : Nat), m + C.length ≤ n →
      ((C.zipIdx m).flatMap fun (d, k) => atItems f k ++ [Item.kraken d]) = Emit.items C
  | [], _, _ => rfl
  | d :: C, m, hn => by
    simp only [List.length_cons] at hn
    rw [List.zipIdx_cons, List.flatMap_cons, flatMap_atItems hc ht C (m + 1) (by omega)]
    dsimp only
    rw [atItems_nil (fun e he h => by have := hc e he; omega)
        (fun e he h => by have := ht e he; omega)]
    rfl

/-- **The items of an exit**: of a fragment whose code is `C`, then `P`, then the directive `r`,
with no notes before `C`'s end: `C`'s directives, then `P`'s directives and notes (`E`), `r`, and
notes (`R`). -/
theorem items_split {f : Fragment} {C P : Code} {r : Directive} (hp : f.prog = C ++ (P ++ [r]))
    (hc : ∀ e ∈ f.cfi, C.length ≤ e.1) (ht : ∀ e ∈ f.tlsdescCalls, C.length ≤ e.1) :
    ∃ E R, f.items = Emit.items C ++ E ++ Item.kraken r :: R ∧
      (∀ x ∈ E, (∃ d ∈ P, x = .kraken d) ∨ NoteOf f x) ∧ ∀ x ∈ R, NoteOf f x := by
  refine ⟨(P.zipIdx C.length).flatMap (fun (d, k) => atItems f k ++ [Item.kraken d]) ++
    atItems f (C.length + P.length), atItems f f.prog.length, ?_, ?_, ?_⟩
  · rw [items_eq]
    conv => lhs; rw [hp]
    rw [List.zipIdx_append, List.zipIdx_append, List.flatMap_append, List.flatMap_append,
      flatMap_atItems hc ht C 0 (by omega)]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Nat.zero_add, List.append_assoc, List.cons_append, List.nil_append]
    rw [hp]
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨⟨d, k⟩, hk, hx⟩ := List.mem_flatMap.mp hx
      rcases List.mem_append.mp hx with hx | hx
      · exact .inr (noteOf_of_mem_atItems hx)
      · rw [List.mem_singleton] at hx
        exact .inl ⟨d, List.fst_mem_of_mem_zipIdx hk, hx⟩
    · exact .inr (noteOf_of_mem_atItems hx)
  · exact fun x hx => noteOf_of_mem_atItems hx

/-- The items of a fragment with no notes: its directives. -/
theorem items_of_nil {f : Fragment} (hc : f.cfi = []) (ht : f.tlsdescCalls = []) :
    f.items = Emit.items f.prog := by
  rw [items_eq, flatMap_atItems (n := f.prog.length) (by simp [hc]) (by simp [ht]) _ 0 (by omega),
    atItems_nil (by simp [hc]) (by simp [ht]), List.append_nil]

/-! ## Lists whose returns are guarded -/

/-- A return instruction, as an item. -/
def retItem : Item → Bool
  | .kraken (.instr i) => isRet i
  | _ => false

/-- **Every return of `L` is guarded** (`ProtectorSpec.rets`, for one list of items). -/
def RetsOk (L : List Item) : Prop :=
  ∀ pre i post, L = pre ++ .kraken (.instr i) :: post → isRet i = true → Guarded pre

/-- **Every item of `L` names the reserved labels only as their check does**
(`ProtectorSpec.refs`, for one list of items). -/
def RefsOk (L : List Item) : Prop := ∀ pre it post, L = pre ++ it :: post → FailRef it post

/-- No item of `L` is a return. -/
def RetFree (L : List Item) : Prop := ∀ x ∈ L, retItem x = false

/-- No item of `L` names a reserved label. -/
def OkFree (L : List Item) : Prop := ∀ x ∈ L, ∀ l ∈ mentions x, isOkName l = false

/-- **A protected procedure's code after its canary store of `co`**: no procedure bound, and
before every return the check of `co` and an epilogue (`Window`). -/
def TailOk (co : Nat) (L : List Item) : Prop :=
  (∀ x ∈ L, procItem x = false) ∧
    ∀ pre i post, L = pre ++ .kraken (.instr i) :: post → isRet i = true → Window pre co

/-- Where an item of `A ++ B` is: in `B`, after all of `A`, or in `A`. -/
theorem split_append {α : Type} {A B pre post : List α} {x : α}
    (h : A ++ B = pre ++ x :: post) :
    (∃ pre', pre = A ++ pre' ∧ B = pre' ++ x :: post) ∨
      ∃ post', A = pre ++ x :: post' ∧ post = post' ++ B := by
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · exact .inl ⟨a', h1, h2⟩
  · cases c' with
    | nil => exact .inl ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
    | cons y c' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact .inr ⟨c', h1, rfl⟩

theorem Window.append_left {pre : List Item} {co : Nat} (A : List Item) (h : Window pre co) :
    Window (A ++ pre) co := by
  obtain ⟨q, ok, E, rfl, hok, hE⟩ := h
  exact ⟨A ++ q, ok, E, by simp, hok, hE⟩

theorem StoredIn.append_left {pre : List Item} {co : Nat} (A : List Item) (h : StoredIn pre co) :
    StoredIn (A ++ pre) co := by
  obtain ⟨hco, a, b, c, rfl, hbc⟩ := h
  exact ⟨hco, A ++ a, b, c, by simp, hbc⟩

/-- **A guarded return stays guarded with anything before it.** -/
theorem Guarded.append_left {pre : List Item} (A : List Item) (h : Guarded pre) :
    Guarded (A ++ pre) := by
  obtain ⟨co, hw, hs⟩ := h
  exact ⟨co, Window.append_left A hw, StoredIn.append_left A hs⟩

/-- **And a reference to a reserved label stays right with anything after it.** -/
theorem FailRef.append_right {it : Item} {post : List Item} (B : List Item) (h : FailRef it post) :
    FailRef it (post ++ B) := by
  intro l hl hok
  obtain ⟨h1, post', rfl⟩ := h l hl hok
  exact ⟨h1, post' ++ B, rfl⟩

theorem RetsOk.append {A B : List Item} (ha : RetsOk A) (hb : RetsOk B) : RetsOk (A ++ B) := by
  intro pre i post h hr
  rcases split_append h with ⟨pre', rfl, h'⟩ | ⟨post', h', -⟩
  · exact Guarded.append_left A (hb pre' i post h' hr)
  · exact ha pre i post' h' hr

theorem RefsOk.append {A B : List Item} (ha : RefsOk A) (hb : RefsOk B) : RefsOk (A ++ B) := by
  intro pre it post h
  rcases split_append h with ⟨pre', -, h'⟩ | ⟨post', h', rfl⟩
  · exact hb pre' it post h'
  · exact FailRef.append_right B (ha pre it post' h')

theorem TailOk.append {co : Nat} {A B : List Item} (ha : TailOk co A) (hb : TailOk co B) :
    TailOk co (A ++ B) := by
  refine ⟨fun x hx => ?_, fun pre i post h hr => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact ha.1 x hx
    · exact hb.1 x hx
  · rcases split_append h with ⟨pre', rfl, h'⟩ | ⟨post', h', -⟩
    · exact Window.append_left A (hb.2 pre' i post h' hr)
    · exact ha.2 pre i post' h' hr

theorem RetFree.append {A B : List Item} (ha : RetFree A) (hb : RetFree B) :
    RetFree (A ++ B) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx

theorem OkFree.append {A B : List Item} (ha : OkFree A) (hb : OkFree B) : OkFree (A ++ B) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx

/-- A list with no return has no unguarded one. -/
theorem RetFree.retsOk {L : List Item} (h : RetFree L) : RetsOk L := by
  intro pre i post hL hr
  have := h (.kraken (.instr i)) (by rw [hL]; simp)
  simp [retItem, hr] at this

theorem OkFree.refsOk {L : List Item} (h : OkFree L) : RefsOk L := by
  intro pre it post hL l hl hok
  have := h it (by rw [hL]; simp) l hl
  rw [hok] at this
  cases this

/-- With no return and no procedure bound, a list is a protected procedure's code. -/
theorem tailOk_of_plain {co : Nat} {L : List Item} (hr : RetFree L)
    (hp : ∀ x ∈ L, procItem x = false) : TailOk co L := by
  refine ⟨hp, fun pre i post hL hi => ?_⟩
  have := hr (.kraken (.instr i)) (by rw [hL]; simp)
  simp [retItem, hi] at this

/-- Code with no return instruction. -/
def NoRet (C : Code) : Prop := ∀ d ∈ C, retItem (.kraken d) = false

theorem NoRet.items {C : Code} (h : NoRet C) : RetFree (Emit.items C) := by
  intro x hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  exact h d hd

theorem NoRet.append {A B : Code} (ha : NoRet A) (hb : NoRet B) : NoRet (A ++ B) := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact ha d hd
  · exact hb d hd

theorem movInto_noRet (r : XReg) (n : Nat) : NoRet (movInto r n) := by
  intro d hd
  unfold movInto at hd
  split at hd
  · cases hd
  · simp only [List.mem_cons, List.mem_map] at hd
    rcases hd with rfl | ⟨_, -, rfl⟩ <;> rfl

theorem canaryAddrProg_noRet (co : Nat) : NoRet (canaryAddrProg co) := by
  unfold canaryAddrProg
  split
  · nofun
  · exact (movInto_noRet _ _).append (by intro d hd; simp at hd; subst hd; rfl)

theorem canaryStoreProg_noRet (co : Nat) : NoRet (canaryStoreProg co) := by
  unfold canaryStoreProg
  refine ((NoRet.append ?_ ?_).append (canaryAddrProg_noRet co)).append ?_ <;>
    intro d hd <;> simp [guardAddrProg, Emit.gotLoad] at hd <;> rcases hd with rfl | rfl <;> rfl

theorem canaryCheckProg_noRet (co : Nat) (ok : Kraken.Label) : NoRet (canaryCheckProg co ok) := by
  unfold canaryCheckProg canaryCmpProg
  refine ((((canaryAddrProg_noRet co).append ?_).append ?_).append ?_).append ?_ <;>
    intro d hd <;> simp [guardAddrProg, Emit.gotLoad] at hd <;>
    (repeat' rcases hd with rfl | hd) <;> first | rfl | (subst hd; rfl)

/-- **A protected procedure**: its returns are guarded when it is entered at `.cfi_startproc`, then
code with no return and no procedure bound (`b`), the canary store of `co`, the code `T` after
the store (`TailOk co T`), and code with no return. -/
theorem retsOk_proc {co : Nat} (hco : co < 2 ^ 64) {a b T Z : List Item} (ha : RetFree a)
    (hb : RetFree b) (hbp : ∀ x ∈ b, procItem x = false) (hT : TailOk co T) (hZ : RetFree Z) :
    RetsOk (a ++ .cfi .startproc :: (b ++ storeItems co) ++ (T ++ Z)) := by
  have hH : RetFree (a ++ .cfi .startproc :: (b ++ storeItems co)) := by
    refine ha.append fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · rcases List.mem_append.mp hx with hx | hx
      · exact hb x hx
      · exact (canaryStoreProg_noRet co).items x hx
  intro pre i post h hr
  rcases split_append h with ⟨pre', rfl, h'⟩ | ⟨post', h', -⟩
  · rcases split_append h' with ⟨pre'', rfl, h''⟩ | ⟨post'', h'', -⟩
    · have := hZ (.kraken (.instr i)) (by rw [h'']; simp)
      simp [retItem, hr] at this
    · refine ⟨co, Window.append_left _ (hT.2 pre' i post'' h'' hr), hco, a, b, pre', ?_, ?_⟩
      · simp
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hbp x hx
        · exact hT.1 x (by rw [h'']; simp [hx])
  · exact hH.retsOk pre i post' h' hr

/-! ## The frame code's CFI has no procedure bound

As `NoNegate` (`AArch64Asm.Frame.Proof.Boundary`), for `.cfi_startproc` and `.cfi_endproc`: the
frame code's CFI is CFA changes, the saves' and the record's rules and restores, the signing
state's toggles and the remember and restore of an early epilogue. -/

/-- A procedure's bound, as a CFI directive. -/
def isProc : CfiDirective → Bool
  | .startproc | .endproc => true
  | _ => false

/-- **A fragment's CFI has no procedure bound.** -/
def NoProc (f : Fragment) : Prop := ∀ p ∈ f.cfi, isProc p.2 = false

theorem noProc_append {a b : Fragment} (ha : NoProc a) (hb : NoProc b) : NoProc (a ++ b) := by
  intro p hp
  have hp' : p ∈ a.cfi ++ b.cfi.map (fun x => (x.fst + a.prog.length, x.snd)) := hp
  rw [List.mem_append, List.mem_map] at hp'
  rcases hp' with hp | ⟨q, hq, rfl⟩
  · exact ha p hp
  · exact hb q hq

theorem concat_noProc_aux : ∀ (l : List Fragment) (a : Array Directive)
    (b : Array (Nat × VerifiedAsm.CfiDirective)) (t : Array (Nat × Kraken.Label))
    (c : Array XReg) (d : Clobbers),
    (∀ p ∈ b.toList, isProc p.2 = false) → (∀ f ∈ l, NoProc f) →
    let r := List.foldl
      (fun b a =>
        (List.foldl Array.push b.fst a.prog,
          List.foldl (fun a x => a.push (x.fst + b.fst.size, x.snd)) b.snd.fst a.cfi,
          List.foldl (fun a x => a.push (x.fst + b.fst.size, x.snd)) b.snd.snd.fst
            a.tlsdescCalls,
          List.foldl Array.push b.snd.snd.snd.fst a.clobbers.xregs,
          b.snd.snd.snd.snd ∪ { a.clobbers with xregs := [] }))
      (a, b, t, c, d) l
    ∀ p ∈ r.2.1.toList, isProc p.2 = false
  | [], _, _, _, _, _, hb, _ => hb
  | f :: l, a, b, t, c, d, hb, hl => by
    simp only [List.foldl_cons]
    refine concat_noProc_aux l _ _ _ _ _ ?_ fun g hg => hl g (List.mem_cons_of_mem _ hg)
    intro p hp
    rw [foldl_push_map_toList (fun x : Nat × CfiDirective => (x.1 + a.size, x.2)), List.mem_append,
      List.mem_map] at hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · exact hb p hp
    · exact hl f (List.mem_cons_self ..) q hq

theorem noProc_concat {l : List Fragment} (h : ∀ f ∈ l, NoProc f) : NoProc (concat l) := by
  unfold NoProc concat concatArrays
  simp only [Id.run, List.forIn_pure_yield_eq_foldl]
  exact concat_noProc_aux l #[] #[] #[] #[] {} (by simp) h

theorem noProc_piece {c : Code} {w : Clobbers} {ds : List CfiDirective}
    (h : ∀ d ∈ ds, isProc d = false) : NoProc (piece c w ds) := by
  intro p hp
  simp only [piece, List.mem_map] at hp
  obtain ⟨d, hd, rfl⟩ := hp
  exact h d hd

theorem cfaChange_noProc {a b : Cfa} : ∀ d ∈ cfaChange a b, isProc d = false := by
  intro d hd
  unfold cfaChange at hd
  repeat' split at hd
  all_goals simp at hd
  all_goals subst hd; rfl

theorem pairs_noProc {regs : List (XReg × Nat × List CfiDirective)}
    (h : ∀ x ∈ regs, ∀ d ∈ x.2.2, isProc d = false) {x : _} (hx : x ∈ pairs regs) :
    ∀ d ∈ x.1.2.2 ++ (x.2.map (·.2.2)).getD [], isProc d = false := by
  obtain ⟨ha, hb⟩ := mem_pairs hx
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h _ ha d hd
  · cases hx2 : x.2 with
    | none => simp [hx2] at hd
    | some y =>
      simp only [hx2, Option.map_some, Option.getD_some] at hd
      exact h y (hb y (by simp [hx2])) d hd

theorem noProc_storesProg {depth : Nat} {regs : List (XReg × Nat × List CfiDirective)}
    (h : ∀ x ∈ regs, ∀ d ∈ x.2.2, isProc d = false) : NoProc (storesProg depth regs) := by
  refine noProc_concat fun f hf => ?_
  obtain ⟨⟨⟨a, ka, ca⟩, b⟩, hp, rfl⟩ := List.mem_map.mp hf
  have := pairs_noProc h hp
  cases b with
  | none => exact noProc_piece (by simpa using this)
  | some b =>
    obtain ⟨b, kb, cb⟩ := b
    exact noProc_piece (by simpa using this)

theorem noProc_reloadsProg {depth : Nat} {regs : List (XReg × Nat × List CfiDirective)}
    (h : ∀ x ∈ regs, ∀ d ∈ x.2.2, isProc d = false) : NoProc (reloadsProg depth regs) := by
  refine noProc_concat fun f hf => ?_
  obtain ⟨⟨⟨a, ka, ca⟩, b⟩, hp, rfl⟩ := List.mem_map.mp hf
  have := pairs_noProc h (List.mem_reverse.mp hp)
  cases b with
  | none => exact noProc_piece (by simpa using this)
  | some b =>
    obtain ⟨b, kb, cb⟩ := b
    exact noProc_piece (by simpa using this)

theorem noProc_saveProg (g : Geometry) : NoProc g.saveProg :=
  noProc_storesProg fun x hx d hd => by
    obtain ⟨⟨r, k⟩, -, rfl⟩ := List.mem_map.mp hx
    simp at hd; subst hd; rfl

theorem noProc_gpSaveProg (g : Geometry) : NoProc g.gpSaveProg :=
  noProc_storesProg fun x hx d hd => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp at hd

theorem noProc_reloadProg (g : Geometry) : NoProc g.reloadProg :=
  noProc_reloadsProg fun x hx d hd => by
    obtain ⟨⟨r, k⟩, -, rfl⟩ := List.mem_map.mp hx
    simp at hd; subst hd; rfl

/-- The prologue's CFI: CFA changes and the record's and saves' rules. -/
theorem noProc_enterFrag (g : Geometry) (lbl : Kraken.Label) : NoProc (g.enterFrag lbl) := by
  have hst : ∀ f ∈ g.prologue.zipIdx.map (fun (s, k) => g.enterStep lbl k s), NoProc f := by
    intro f hf
    obtain ⟨⟨s, k⟩, -, rfl⟩ := List.mem_map.mp hf
    refine noProc_piece fun d hd => ?_
    rcases List.mem_append.mp hd with hd | hd
    · exact cfaChange_noProc d hd
    · revert hd
      split <;> simp <;> rintro (rfl | rfl) <;> rfl
  unfold Geometry.enterFrag
  dsimp only
  split
  · exact noProc_append (noProc_saveProg g) (noProc_gpSaveProg g)
  · rename_i first rest heq
    rw [heq] at hst
    refine noProc_concat fun f hf => ?_
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | rfl | hf
    · exact hst _ (List.mem_cons_self ..)
    · exact noProc_saveProg g
    · exact noProc_gpSaveProg g
    · exact hst _ (List.mem_cons_of_mem _ hf)

/-- The epilogue's CFI, without the return: CFA changes and restores. -/
theorem noProc_leaveFrag (g : Geometry) : NoProc g.leaveFrag := by
  have hst : ∀ f ∈ (g.epilogue.zipIdx.map (fun (s, k) => g.leaveStep k s)).reverse,
      NoProc f := by
    intro f hf
    obtain ⟨⟨s, k⟩, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hf)
    refine noProc_piece fun d hd => ?_
    rcases List.mem_append.mp hd with hd | hd
    · revert hd
      split <;> simp <;> rintro (rfl | rfl) <;> rfl
    · exact cfaChange_noProc d hd
  unfold Geometry.leaveFrag
  dsimp only
  split
  · exact noProc_reloadProg g
  · rename_i last init heq
    rw [heq] at hst
    refine noProc_concat fun f hf => ?_
    simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with hf | rfl | rfl
    · exact hst _ (List.mem_cons_of_mem _ hf)
    · exact noProc_reloadProg g
    · exact hst _ (List.mem_cons_self ..)

theorem noProc_signFrag (p : Option PacRet) : NoProc (signFrag p) := by
  intro q hq
  simp only [signFrag] at hq
  split at hq <;> simp at hq; subst hq; rfl

/-- An exit's CFI: the epilogue's, the return's toggle, and an early exit's remember and
restore. -/
theorem noProc_exitFrag (g : Geometry) (ok : Kraken.Label) (last : Bool) :
    NoProc (g.exitFrag ok last) := by
  have hc : NoProc (g.canaryCheck ok) := by
    intro q hq
    simp only [Geometry.canaryCheck] at hq
    split at hq <;> simp at hq
  have hr : NoProc (retFrag g.pacRet) := by
    intro q hq
    simp only [retFrag] at hq
    split at hq <;> simp at hq; subst hq; rfl
  have hf : NoProc (g.leave ++ retFrag g.pacRet) := noProc_append (noProc_leaveFrag g) hr
  refine noProc_append hc ?_
  unfold Geometry.epilogueFrag
  dsimp only
  split
  · exact hf
  · intro p hp
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | hp) | rfl
    · rfl
    · exact hf p hp
    · rfl

/-! ## The epilogue's directives -/

/-- Code of the epilogue's kinds (`epiItem`: `add`, `ldr`, `ldp`, `movz`, `movk`, `autiasp`). -/
def EpiCode (C : Code) : Prop := ∀ d ∈ C, epiItem (.kraken d) = true

theorem EpiCode.append {A B : Code} (ha : EpiCode A) (hb : EpiCode B) : EpiCode (A ++ B) := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact ha d hd
  · exact hb d hd

theorem movInto_epi (r : XReg) (n : Nat) : EpiCode (movInto r n) := by
  intro d hd
  unfold movInto at hd
  split at hd
  · cases hd
  · simp only [List.mem_cons, List.mem_map] at hd
    rcases hd with rfl | ⟨_, -, rfl⟩ <;> rfl

/-- An epilogue's step: `add sp, …`, `add sp, x29, #0` or the record's reload. -/
def isEpiStep : Step → Bool
  | .up _ | .fromFp | .popRecord _ => true
  | _ => false

theorem epilogue_epiStep (cfg : FrameConfig) : ∀ s ∈ cfg.epilogue, isEpiStep s = true := by
  suffices h : cfg.epilogue.all isEpiStep = true from fun s hs => List.all_eq_true.mp h s hs
  unfold FrameConfig.epilogue epilogueOf
  split <;> (repeat' split) <;>
    simp [isEpiStep, List.all_map, List.all_append, List.all_reverse, Function.comp_def]

theorem stepProg_epi {s : Step} (h : isEpiStep s = true) (lbl : Kraken.Label) :
    EpiCode (stepProg lbl s) := by
  cases s with
  | fromFp => intro d hd; simp [stepProg] at hd; subst hd; rfl
  | popRecord n => intro d hd; simp [stepProg, popProg] at hd; subst hd; rfl
  | up n =>
    rw [stepProg, deallocProg]
    generalize Adjust.of n = a
    intro d hd
    cases a <;> simp only [addSp] at hd
    · cases hd
    · simp only [List.mem_singleton] at hd; subst hd; rfl
    · rename_i hi lo
      rcases List.mem_append.mp hd with hd | hd
      · split at hd
        · cases hd
        · simp only [List.mem_singleton] at hd; subst hd; rfl
      · simp only [List.mem_singleton] at hd; subst hd; rfl
    · rcases List.mem_append.mp hd with hd | hd
      · exact movInto_epi _ _ d hd
      · simp only [List.mem_singleton] at hd; subst hd; rfl
  | pushRecord _ | down _ | setFp | realign _ _ | probe | probeLoop _ => simp [isEpiStep] at h

theorem reloadsProg_epi (depth : Nat) (regs : List (XReg × Nat × List CfiDirective)) :
    EpiCode (reloadsProg depth regs).prog := by
  intro d hd
  simp only [reloadsProg, concat_prog, List.mem_flatMap, List.mem_map] at hd
  obtain ⟨f, ⟨⟨⟨a, ka, ca⟩, b⟩, -, rfl⟩, hd⟩ := hd
  cases b with
  | none => simp [piece] at hd; subst hd; rfl
  | some b => obtain ⟨b, kb, cb⟩ := b; simp [piece] at hd; subst hd; rfl

/-- **The epilogue's code is of the epilogue's kinds.** -/
theorem leaveProg_epi (cfg : FrameConfig) : EpiCode (geometry cfg).leaveProg := by
  have hs := epilogue_epiStep cfg
  rcases List.eq_nil_or_concat (geometry cfg).epilogue with h | ⟨init, last, h⟩
  · rw [Geometry.leaveProg_eq_nil _ h]; exact reloadsProg_epi _ _
  · rw [List.concat_eq_append] at h
    rw [Geometry.leaveProg_eq_snoc _ h]
    rw [geometry_epilogue] at h
    rw [h] at hs
    refine EpiCode.append ?_ ((reloadsProg_epi _ _).append (stepProg_epi (hs last (by simp)) _))
    intro d hd
    obtain ⟨s, hs', hd⟩ := List.mem_flatMap.mp hd
    exact stepProg_epi (hs s (List.mem_append_left _ hs')) _ d hd

/-- The return's code: before its last instruction, `autiasp` or nothing; its last, a return. -/
theorem retProg_eq (p : Option PacRet) :
    ∃ P r, retProg p = P ++ [.instr r] ∧ EpiCode P ∧ isRet r = true := by
  rcases p with _ | _ | _
  · refine ⟨[], _, rfl, nofun, ?_⟩; rfl
  · refine ⟨[autiaspInstr], _, rfl, by intro d hd; simp at hd; subst hd; rfl, ?_⟩; rfl
  · refine ⟨[], _, rfl, nofun, ?_⟩; rfl

/-! ## The labels the frame code names -/

theorem mentions_of_safe {d : Directive} (h : frameSafe d = true) : mentions (.kraken d) = [] := by
  simp only [frameSafe, Directive.symFree, Bool.and_eq_true, List.isEmpty_iff] at h
  simp [mentions, h.1.1, h.1.2]

theorem mentions_of_safeIn {lbl : Kraken.Label} {d : Directive} (h : frameSafeIn lbl d = true) :
    ∀ l ∈ mentions (.kraken d), l = lbl := by
  simp only [frameSafeIn, Directive.symFree, Bool.and_eq_true, List.isEmpty_iff,
    List.all_eq_true, beq_iff_eq] at h
  intro l hl
  simp only [mentions, h.1.2, List.map_nil, List.append_nil] at hl
  exact h.1.1 l hl

theorem okFree_of_safe {C : Code} (h : C.all frameSafe = true) : OkFree (Emit.items C) := by
  intro x hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  rw [mentions_of_safe (List.all_eq_true.mp h d hd)]
  nofun

/-- A frame code label starts with its prefix. -/
theorem frameLabel_toList (pre name : String) : ∃ t, (frameLabel pre name).toList = pre.toList ++ t := by
  unfold frameLabel
  dsimp only
  split
  · exact ⟨_, by simp [String.toList_append]; rfl⟩
  · exact ⟨_, by simp [String.toList_append]; rfl⟩

/-- The skip labels are reserved. -/
theorem isOkName_okLabel (name : String) (k : Nat) : isOkName (okLabel name k) = true := by
  obtain ⟨t, ht⟩ := frameLabel_toList (okPrefix ++ toString k) name
  unfold isOkName okLabel
  rw [ht, List.isPrefixOf_iff_prefix, String.toList_append, List.append_assoc]
  exact List.prefix_append _ _

/-- The probe loop's label is not a skip label. -/
theorem isOkName_probeLabel (name : String) : isOkName (probeLabel name) = false := by
  obtain ⟨t, ht⟩ := frameLabel_toList probePrefix name
  unfold isOkName probeLabel
  rw [ht]
  simp [okPrefix, probePrefix, List.isPrefixOf]

/-- A directive that names no reserved skip label. -/
def okFreeDir (d : Directive) : Bool := (mentions (.kraken d)).all fun l => !isOkName l

theorem okFree_of {C : Code} (h : C.all okFreeDir = true) : OkFree (Emit.items C) := by
  intro x hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  have := List.all_eq_true.mp h d hd
  simp only [okFreeDir, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
  exact this

theorem okFreeDir_of_safe {d : Directive} (h : frameSafe d = true) : okFreeDir d = true := by
  simp [okFreeDir, mentions_of_safe h]

theorem all_okFreeDir_of_safe {C : Code} (h : C.all frameSafe = true) : C.all okFreeDir = true :=
  List.all_eq_true.mpr fun d hd => okFreeDir_of_safe (List.all_eq_true.mp h d hd)

theorem canaryAddrProg_safe (co : Nat) : (canaryAddrProg co).all frameSafe = true := by
  unfold canaryAddrProg
  split
  · rfl
  · rw [List.all_append, movInto_safe]; rfl

theorem canaryMem_safe (co : Nat) :
    frameSafe (Emit.ins (.LDR (xz .X17) (.addr (canaryMem co)))) = true ∧
    frameSafe (Emit.ins (.STR (xz .X17) (canaryMem co))) = true := by
  unfold canaryMem; split <;> exact ⟨rfl, rfl⟩

theorem guard_okFree : guardAddrProg.all okFreeDir = true := by decide

theorem canaryStoreProg_okFree (co : Nat) : (canaryStoreProg co).all okFreeDir = true := by
  simp only [canaryStoreProg, List.all_append, guard_okFree,
    all_okFreeDir_of_safe (canaryAddrProg_safe co),
    List.all_cons, List.all_nil, okFreeDir_of_safe (canaryMem_safe co).2]
  decide


theorem canaryCmpProg_okFree (co : Nat) : (canaryCmpProg co).all okFreeDir = true := by
  simp only [canaryCmpProg, List.all_append, guard_okFree,
    all_okFreeDir_of_safe (canaryAddrProg_safe co), List.all_cons, List.all_nil,
    okFreeDir_of_safe (canaryMem_safe co).1]
  decide

theorem mentions_beqOk (ok : Kraken.Label) : mentions (.kraken (beqOk ok)) = [ok] := rfl

theorem mentions_label (l : Kraken.Label) : mentions (.kraken (.label l)) = [] := rfl

/-- The check's tail names its skip label only in its `b.eq`, before the failure call and the
label. -/
theorem skip_refsOk {ok : Kraken.Label} :
    RefsOk (Emit.items [beqOk ok, failCall, .label ok]) := by
  intro pre it post h l hl hl'
  match pre, h with
  | [], h =>
    simp only [Emit.items, List.map_cons, List.map_nil, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [mentions_beqOk, List.mem_singleton] at hl
    subst hl
    exact ⟨rfl, [], rfl⟩
  | [_], h =>
    simp only [Emit.items, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.cons.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    have : mentions (.kraken failCall) = [stackChkFail] := rfl
    rw [this, List.mem_singleton] at hl
    subst hl
    cases hl'
  | [_, _], h =>
    simp only [Emit.items, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.cons.injEq] at h
    obtain ⟨-, -, rfl, -⟩ := h
    rw [mentions_label] at hl
    cases hl
  | _ :: _ :: _ :: _, h =>
    simp [Emit.items] at h

/-- **The check names its skip label only in its `b.eq`.** -/
theorem checkItems_refsOk (co : Nat) (ok : Kraken.Label) : RefsOk (checkItems co ok) := by
  have : checkItems co ok = Emit.items (canaryCmpProg co) ++
      Emit.items [beqOk ok, failCall, .label ok] := by
    simp [checkItems, canaryCheckProg, Emit.items]
  rw [this]
  exact (okFree_of (canaryCmpProg_okFree co)).refsOk.append skip_refsOk

/-! ## An exit -/

/-- A note of a fragment with no procedure bound in its CFI is an epilogue item, not a
procedure bound, not a return, and names nothing. -/
theorem NoteOf.props {f : Fragment} {x : Item} (hf : NoProc f) (h : NoteOf f x) :
    epiItem x = true ∧ procItem x = false ∧ retItem x = false ∧ mentions x = [] := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨l, rfl⟩
  · obtain ⟨⟨k, c⟩, hk, rfl⟩ := List.mem_map.mp hc
    have := hf _ hk
    cases c <;> simp [isProc] at this <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem retItem_of_epi {x : Item} (h : epiItem x = true) : retItem x = false := by
  cases x with
  | kraken d =>
    cases d with
    | instr i => obtain ⟨_, op⟩ := i; cases op <;> first | rfl | cases h
    | _ => rfl
  | _ => rfl

/-- The only return of an exit is its last instruction. -/
theorem tailOk_last {co : Nat} {A R : List Item} {r : Instr} (hw : Window A co)
    (hA : RetFree A) (hR : RetFree R) (hAp : ∀ x ∈ A, procItem x = false)
    (hRp : ∀ x ∈ R, procItem x = false) : TailOk co (A ++ .kraken (.instr r) :: R) := by
  refine ⟨fun x hx => ?_, fun pre i post h hi => ?_⟩
  · simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact hAp x hx
    · rfl
    · exact hRp x hx
  · rcases split_append h with ⟨pre', rfl, h'⟩ | ⟨post', h', -⟩
    · cases pre' with
      | nil => simpa using hw
      | cons y pre' =>
        simp only [List.cons_append, List.cons.injEq] at h'
        have := hR (.kraken (.instr i)) (by rw [h'.2]; simp)
        simp [retItem, hi] at this
    · have := hA (.kraken (.instr i)) (by rw [h']; simp)
      simp [retItem, hi] at this

/-- **A protected exit**: before its return, the check of the frame's canary and the epilogue;
it names its skip label only in its check's `b.eq`. -/
theorem exit_ok {cfg : FrameConfig} (hp : cfg.stackProtector = true) {ok : Kraken.Label}
    (hok : isOkName ok = true) (last : Bool) :
    TailOk (cfg.bodyBase + cfg.canaryOff) ((geometry cfg).exitFrag ok last).items ∧
      RefsOk ((geometry cfg).exitFrag ok last).items := by
  let g := geometry cfg
  let co := cfg.bodyBase + cfg.canaryOff
  obtain ⟨P, r, hret, hP, hr⟩ := retProg_eq g.pacRet
  have hcc : (g.canaryCheck ok).prog = canaryCheckProg co ok ∧ (g.canaryCheck ok).cfi = [] ∧
      (g.canaryCheck ok).tlsdescCalls = [] := by
    simp [g, co, Geometry.canaryCheck, hp]
  have hprog : (g.exitFrag ok last).prog = canaryCheckProg co ok ++ ((g.leaveProg ++ P) ++
      [.instr r]) := by
    show (g.canaryCheck ok).prog ++ (g.epilogueFrag last).prog = _
    rw [Geometry.epilogueFrag_prog, hret, hcc.1]
    simp
  have hcfi : ∀ e ∈ (g.exitFrag ok last).cfi, (canaryCheckProg co ok).length ≤ e.1 := by
    intro e he
    have he' : e ∈ (g.canaryCheck ok).cfi ++ (g.epilogueFrag last).cfi.map
        (fun x => (x.1 + (g.canaryCheck ok).prog.length, x.2)) := he
    rw [hcc.2.1, hcc.1, List.nil_append, List.mem_map] at he'
    obtain ⟨x, -, rfl⟩ := he'
    simp
  have htls : ∀ e ∈ (g.exitFrag ok last).tlsdescCalls, (canaryCheckProg co ok).length ≤ e.1 := by
    intro e he
    have he' : e ∈ (g.canaryCheck ok).tlsdescCalls ++ (g.epilogueFrag last).tlsdescCalls.map
        (fun x => (x.1 + (g.canaryCheck ok).prog.length, x.2)) := he
    rw [hcc.2.2, hcc.1, List.nil_append, List.mem_map] at he'
    obtain ⟨x, -, rfl⟩ := he'
    simp
  obtain ⟨E, R, hI, hE, hR⟩ := items_split hprog hcfi htls
  have hnp := noProc_exitFrag g ok last
  have hsafe : (g.leaveProg ++ P ++ [(Kraken.Directive.instr r : Directive)]).all frameSafe =
      true := by
    rw [List.append_assoc, ← hret, List.all_append,
      g.leaveProg_safe (by rw [geometry_epilogue]; exact cfg.epilogue_noLoop), retProg_safe]
    rfl
  have hEepi : ∀ x ∈ E, epiItem x = true := by
    intro x hx
    rcases hE x hx with ⟨d, hd, rfl⟩ | hn
    · exact (leaveProg_epi cfg).append hP d hd
    · exact (hn.props hnp).1
  have hEok : OkFree (E ++ .kraken (.instr r) :: R) := by
    intro x hx l hl
    have hx' : x ∈ E ∨ x = .kraken (.instr r) ∨ x ∈ R := by simpa using hx
    rcases hx' with hx | rfl | hx
    · rcases hE x hx with ⟨d, hd, rfl⟩ | hn
      · rw [mentions_of_safe (List.all_eq_true.mp hsafe d (List.mem_append_left _ hd))] at hl
        cases hl
      · rw [(hn.props hnp).2.2.2] at hl
        cases hl
    · rw [mentions_of_safe (List.all_eq_true.mp hsafe _ (by simp))] at hl
      cases hl
    · rw [((hR x hx).props hnp).2.2.2] at hl
      cases hl
  rw [hI]
  refine ⟨?_, ?_⟩
  · refine tailOk_last (A := Emit.items (canaryCheckProg co ok) ++ E) (co := co)
      ⟨[], ok, E, by simp [checkItems], hok, hEepi⟩ ?_ ?_ ?_ ?_
    · exact ((canaryCheckProg_noRet co ok).items).append fun x hx => retItem_of_epi (hEepi x hx)
    · exact fun x hx => ((hR x hx).props hnp).2.2.1
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨d, -, rfl⟩ := List.mem_map.mp hx
        rfl
      · exact (hE x hx).elim (fun ⟨d, _, h⟩ => h ▸ rfl) fun hn => (hn.props hnp).2.1
    · exact fun x hx => ((hR x hx).props hnp).2.1
  · rw [List.append_assoc]
    exact (checkItems_refsOk co ok).append hEok.refsOk

/-! ## The head: the signing and the prologue -/

theorem nil_noRet : NoRet [] := nofun

theorem one_noRet {d : Directive} (h : retItem (.kraken d) = false) : NoRet [d] := by
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  exact h

theorem subSp_noRet (a : Adjust) : NoRet (subSp a) := by
  cases a with
  | none => simp only [subSp]; exact nil_noRet
  | imm n => exact one_noRet rfl
  | shifted hi lo =>
    intro d hd
    simp only [subSp, List.mem_cons] at hd
    rcases hd with rfl | hd
    · rfl
    · split at hd
      · cases hd
      · simp only [List.mem_singleton] at hd; subst hd; rfl
  | reg n => exact (movInto_noRet _ _).append (one_noRet rfl)

theorem addSp_noRet (a : Adjust) : NoRet (addSp a) := by
  cases a with
  | none => simp only [addSp]; exact nil_noRet
  | imm n => exact one_noRet rfl
  | shifted hi lo =>
    refine NoRet.append ?_ (one_noRet rfl)
    split
    · exact nil_noRet
    · exact one_noRet rfl
  | reg n => exact (movInto_noRet _ _).append (one_noRet rfl)

theorem realignProg_noRet (a : Adjust) (k : Nat) : NoRet (realignProg a k) := by
  refine NoRet.append ?_ (one_noRet rfl)
  cases a with
  | none => exact one_noRet rfl
  | imm n => exact one_noRet rfl
  | shifted hi lo =>
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · rfl
    · split at hd
      · cases hd
      · simp only [List.mem_singleton] at hd; subst hd; rfl
  | reg n => exact (movInto_noRet _ _).append (one_noRet rfl)

/-- **No step of a frame returns.** -/
theorem stepProg_noRet (lbl : Kraken.Label) (s : Step) : NoRet (stepProg lbl s) := by
  cases s with
  | pushRecord n => exact one_noRet rfl
  | down n => exact subSp_noRet _
  | setFp => exact one_noRet rfl
  | realign a k => exact realignProg_noRet a k
  | probe => exact one_noRet rfl
  | probeLoop q =>
    refine (movInto_noRet _ _).append ?_
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rfl
  | fromFp => exact one_noRet rfl
  | up n => exact addSp_noRet _
  | popRecord n => exact one_noRet rfl

theorem storesProg_noRet (depth : Nat) (regs : List (XReg × Nat × List CfiDirective)) :
    NoRet (storesProg depth regs).prog := by
  intro d hd
  simp only [storesProg, concat_prog, List.mem_flatMap, List.mem_map] at hd
  obtain ⟨f, ⟨⟨⟨a, ka, ca⟩, b⟩, -, rfl⟩, hd⟩ := hd
  cases b with
  | none => simp [piece] at hd; subst hd; rfl
  | some b => obtain ⟨b, kb, cb⟩ := b; simp [piece] at hd; subst hd; rfl

/-- **The prologue does not return.** -/
theorem enterProg_noRet (g : Geometry) (lbl : Kraken.Label) : NoRet (g.enterProg lbl) := by
  rw [Geometry.enterProg_eq]
  have hs : NoRet g.saveProg.prog := storesProg_noRet _ _
  have hg : NoRet g.gpSaveProg.prog := storesProg_noRet _ _
  split
  · exact hs.append hg
  · refine (stepProg_noRet lbl _).append (hs.append (hg.append ?_))
    intro d hd
    obtain ⟨s, -, hd⟩ := List.mem_flatMap.mp hd
    exact stepProg_noRet lbl s d hd

/-- A fragment with no return, no procedure bound in its CFI and naming no reserved skip label
has items with none of them. -/
theorem plain_items {f : Fragment} (hr : NoRet f.prog) (hp : NoProc f)
    (hm : ∀ d ∈ f.prog, ∀ l ∈ mentions (.kraken d), isOkName l = false) :
    RetFree f.items ∧ (∀ x ∈ f.items, procItem x = false) ∧ OkFree f.items := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases mem_items hx with ⟨d, hd, rfl⟩ | hn
    · exact hr d hd
    · exact (hn.props hp).2.2.1
  · rcases mem_items hx with ⟨d, hd, rfl⟩ | hn
    · rfl
    · exact (hn.props hp).2.1
  · rcases mem_items hx with ⟨d, hd, rfl⟩ | hn
    · exact hm d hd
    · rw [(hn.props hp).2.2.2]; nofun

/-- **The signing**: no return, no procedure bound, no reserved label. -/
theorem sign_plain (p : Option PacRet) :
    RetFree (signFrag p).items ∧ (∀ x ∈ (signFrag p).items, procItem x = false) ∧
      OkFree (signFrag p).items := by
  refine plain_items ?_ (noProc_signFrag p) ?_
  · rcases p with _ | _ | _ <;> simp only [signFrag, signProg] <;>
      first | exact nil_noRet | exact one_noRet rfl
  · intro d hd l hl
    rw [mentions_of_safe (List.all_eq_true.mp (signProg_safe p) d hd)] at hl
    cases hl

/-- **The prologue**: no return, no procedure bound, and of the labels only its probe loop's. -/
theorem enter_plain (g : Geometry) (name : String) :
    RetFree (g.enter (probeLabel name)).items ∧
      (∀ x ∈ (g.enter (probeLabel name)).items, procItem x = false) ∧
      OkFree (g.enter (probeLabel name)).items := by
  refine plain_items (enterProg_noRet g _) (noProc_enterFrag g _) ?_
  intro d hd l hl
  rw [mentions_of_safeIn (List.all_eq_true.mp (g.enterProg_safeIn _) d hd) l hl]
  exact isOkName_probeLabel name

/-! ## What `Frame.function` emits -/

/-- A loop each of whose steps fails or continues, and continues only at elements satisfying
`P`, succeeds only when every element satisfies `P`. -/
theorem forIn_ok {α ε : Type} {P : α → Prop} {g : α → PUnit → Except ε (ForInStep PUnit)}
    (hg : ∀ a s, (g a s = .ok (.yield s) ∧ P a) ∨ ∃ e, g a s = .error e) :
    ∀ (xs : List α) {u : PUnit}, forIn xs PUnit.unit g = .ok u → ∀ a ∈ xs, P a
  | [], _, _, a, ha => by cases ha
  | x :: xs, u, h, a, ha => by
    rw [List.forIn_cons] at h
    rcases hg x PUnit.unit with ⟨hx, hp⟩ | ⟨e, he⟩
    · rw [hx] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hp
      · exact forIn_ok hg xs h a ha
    · rw [he] at h; cases h

/-- One part of `Frame.function`'s body fold: the items so far and the number of early exits. -/
def bodyStep (g : Geometry) (name : String) : Array Item × Nat → FnPart → Array Item × Nat :=
  fun (acc, n) p => match p with
    | .code f | .dispatch f _ | .dynAlloc _ _ _ _ f | .alloca _ _ _ _ f | .mark _ f
    | .release _ _ f => (f.items.foldl Array.push acc, n)
    | .earlyReturn =>
      ((g.exitFrag (okLabel name n) (last := false)).items.foldl Array.push acc, n + 1)

/-- `Frame.function`'s body items and its number of early exits. -/
def bodyItems (g : Geometry) (name : String) (parts : List FnPart) : Array Item × Nat :=
  parts.foldl (bodyStep g name) (#[], 0)

theorem checked_cfg_eq {cfg : FrameConfig} {c : CheckedFrameConfig} (h : cfg.checked = .ok c) :
    c.cfg = cfg := by
  unfold FrameConfig.checked at h
  split at h
  · cases h; rfl
  · cases h

/-- **What `Frame.function` emits**: the checks passed (the configuration, every part's
`problem?` in the body's context), and the items: `name:`, `.cfi_startproc`, the signing, the
prologue, the canary store, the body (`bodyItems`: each part's items, `exitFrag` for an
`earlyReturn`), the final exit and `.cfi_endproc`. -/
theorem function_eq {cfg : FrameConfig} {name : String} {parts : List FnPart} {items : List Item}
    (hf : Frame.function cfg name parts = .ok items) :
    ∃ c : CheckedFrameConfig, cfg.checked = .ok c ∧
      (∀ p ∈ parts, p.problem? (FnPart.Ctx.of cfg name parts) = none) ∧
      items = [Item.kraken (A := aarch64) (.label name), .cfi .startproc] ++
        (signFrag cfg.pacRet).items ++ ((geometry cfg).enter (probeLabel name)).items ++
        (geometry cfg).canaryStore.items ++ (bodyItems (geometry cfg) name parts).1.toList ++
        ((geometry cfg).exitFrag (okLabel name (bodyItems (geometry cfg) name parts).2)).items ++
          [.cfi .endproc] := by
  unfold Frame.function at hf
  cases hc : cfg.checked with
  | error e => simp [hc, bind, Except.bind] at hf
  | ok c =>
    refine ⟨c, rfl, ?_⟩
    simp only [hc, bind, Except.bind] at hf
    generalize hL : (forIn parts PUnit.unit _ : Except String PUnit) = L at hf
    rcases L with e | u
    · cases hf
    refine ⟨forIn_ok (fun p s => ?_) parts hL, ?_⟩
    · cases h : FnPart.problem? (FnPart.Ctx.of cfg name parts) p
      · exact .inl ⟨by simp [pure, Except.pure], rfl⟩
      · exact .inr ⟨_, rfl⟩
    cases hp : isProbeName name <;> cases ho : isOkName name <;>
      cases hg : guardCheck c name parts <;>
      simp only [hp, ho, hg, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hf
    split at hf
    · cases hf
    · injection hf with hf
      exact hf.symm

/-! ## The body -/

/-- **A body part names no reserved skip label**: what `Frame.function` does not check of a code
part (it refuses a definition of a skip label, and a branch to one, since the body defines none,
but not a call to one, its address or a literal load from it). A dynamic-area part is never in
a protected function's body. -/
def PartOkFree : FnPart → Prop
  | .code f | .dispatch f _ => ∀ d ∈ f.prog, ∀ l ∈ mentions (.kraken d), isOkName l = false
  | _ => True

/-- A directive of a code part is not a return. -/
theorem directiveProblem_noRet {cx : FnPart.Ctx} {br : Bool} {d : Directive}
    (h : FnPart.directiveProblem cx br d = none) : retItem (.kraken d) = false := by
  cases d with
  | instr i =>
    cases hr : isRet i
    · exact hr
    · exfalso
      obtain ⟨w, op⟩ := i
      have h1 : FnPart.isReturn ⟨w, op⟩ = true ∧ FnPart.isBr ⟨w, op⟩ = false := by
        cases op <;> simp_all [isRet, FnPart.isReturn, FnPart.isBr]
      simp only [FnPart.directiveProblem, h1.1, h1.2, Bool.and_false, Bool.not_false,
        Bool.and_true, ↓reduceIte] at h
      split at h <;> simp at h
  | _ => rfl

/-- A code part has no CFI. -/
theorem markProblem_cfi {f : Fragment} (h : FnPart.markProblem f = none) : f.cfi = [] := by
  unfold FnPart.markProblem at h
  split at h
  · cases h
  · rename_i hc
    cases hf : f.cfi with
    | nil => rfl
    | cons e _ => exact absurd hf (hc e.1 e.2 _)

/-- **A code part**: no return, no procedure bound, and no reserved label by `PartOkFree`. -/
theorem code_ok {cx : FnPart.Ctx} {br : Bool} {f : Fragment} {co : Nat}
    (h : (f.prog.findSome? (FnPart.directiveProblem cx br)).or (FnPart.markProblem f) = none)
    (hm : ∀ d ∈ f.prog, ∀ l ∈ mentions (.kraken d), isOkName l = false) :
    TailOk co f.items ∧ RefsOk f.items := by
  rw [Option.or_eq_none_iff, List.findSome?_eq_none_iff] at h
  have hc := markProblem_cfi h.2
  obtain ⟨hr, hp, ho⟩ := plain_items (fun d hd => directiveProblem_noRet (h.1 d hd))
    (by intro q hq; rw [hc] at hq; cases hq) hm
  exact ⟨tailOk_of_plain hr hp, ho.refsOk⟩

theorem checkDynamic_error {d : DynCtx} (h : d.cfg.dynamic = false) (what : String) :
    ∃ e, checkDynamic d what = .error e := by
  simp [checkDynamic, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- **A protected frame has no dynamic-area part**: their builders refuse a frame without a
dynamic area. -/
theorem dyn_problem {cfg : FrameConfig} (hd : cfg.dynamic = false) {name : String}
    {parts : List FnPart} {p : FnPart}
    (h : p.problem? (FnPart.Ctx.of cfg name parts) = none) :
    (∃ f, p = .code f) ∨ (∃ f ts, p = .dispatch f ts) ∨ p = .earlyReturn := by
  have hc : (FnPart.Ctx.of cfg name parts).dyn.cfg.dynamic = false := hd
  obtain ⟨e, he⟩ := checkDynamic_error hc "Frame.dynAlloc"
  obtain ⟨e', he'⟩ := checkDynamic_error hc "Frame.mark/release"
  cases p with
  | code f => exact .inl ⟨f, rfl⟩
  | dispatch f ts => exact .inr (.inl ⟨f, ts, rfl⟩)
  | earlyReturn => exact .inr (.inr rfl)
  | dynAlloc size dst lbl la f =>
    simp [FnPart.problem?, FnPart.dynProblem, dynAllocIn, he, bind, Except.bind] at h
  | alloca size dst lbl la f =>
    simp [FnPart.problem?, FnPart.dynProblem, allocaIn, dynAllocIn, he, bind, Except.bind] at h
    split at h
    · simp at h
    · cases h' : (FnPart.Ctx.of cfg name parts).dyn.cfg.alloca <;>
        simp [h', throw, throwThe, MonadExceptOf.throw] at *
  | mark i f =>
    simp [FnPart.problem?, FnPart.dynProblem, markIn, checkMarkSlotIn, he', bind, Except.bind] at h
  | release i lbl f =>
    simp [FnPart.problem?, FnPart.dynProblem, releaseIn, checkMarkSlotIn, he', bind,
      Except.bind] at h

theorem nil_ok (co : Nat) : TailOk co (#[] : Array Item).toList ∧ RefsOk (#[] : Array Item).toList :=
  ⟨tailOk_of_plain (fun _ h => by cases h) (fun _ h => by cases h),
    OkFree.refsOk fun _ h => by cases h⟩

/-- **The body's items**, each part's and each early exit's, are a protected procedure's code
after its canary store, and name the skip labels only in their checks. -/
theorem body_ok {cfg : FrameConfig} (hp : cfg.stackProtector = true) (hd : cfg.dynamic = false)
    {name : String} {parts : List FnPart}
    (hprob : ∀ p ∈ parts, p.problem? (FnPart.Ctx.of cfg name parts) = none)
    (hm : ∀ p ∈ parts, PartOkFree p) :
    TailOk (cfg.bodyBase + cfg.canaryOff) (bodyItems (geometry cfg) name parts).1.toList ∧
      RefsOk (bodyItems (geometry cfg) name parts).1.toList := by
  suffices H : ∀ ps : List FnPart, (∀ p ∈ ps, p ∈ parts) → ∀ (acc : Array Item) (n : Nat),
      TailOk (cfg.bodyBase + cfg.canaryOff) acc.toList ∧ RefsOk acc.toList →
      TailOk (cfg.bodyBase + cfg.canaryOff) (ps.foldl (bodyStep (geometry cfg) name) (acc, n)).1.toList ∧
        RefsOk (ps.foldl (bodyStep (geometry cfg) name) (acc, n)).1.toList from
    H parts (fun _ h => h) #[] 0 (nil_ok _)
  intro ps
  induction ps with
  | nil => intro _ acc n h; exact h
  | cons p ps ih =>
    intro hps acc n h
    rw [List.foldl_cons]
    have hpp := hps p List.mem_cons_self
    refine ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) _ _ ?_
    rcases dyn_problem hd (hprob p hpp) with ⟨f, rfl⟩ | ⟨f, ts, rfl⟩ | rfl
    · have := code_ok (co := cfg.bodyBase + cfg.canaryOff) (hprob _ hpp) (hm _ hpp)
      simp only [foldl_push_toList]
      exact ⟨h.1.append this.1, h.2.append this.2⟩
    · have hq := hprob _ hpp
      simp only [FnPart.problem?] at hq
      split at hq
      · cases hq
      have := code_ok (co := cfg.bodyBase + cfg.canaryOff) (Option.or_eq_none_iff.mp hq).2
        (hm _ hpp)
      simp only [foldl_push_toList]
      exact ⟨h.1.append this.1, h.2.append this.2⟩
    · have := exit_ok hp (isOkName_okLabel name n) false
      simp only [foldl_push_toList]
      exact ⟨h.1.append this.1, h.2.append this.2⟩

/-! ## The function -/

theorem okFree_of_items {L : List Item} (h : ∀ x ∈ L, mentions x = []) : OkFree L := by
  intro x hx l hl
  rw [h x hx] at hl
  cases hl

/-- **A protected function `Frame.function` emits meets the specification**: every return is
guarded, and the skip labels are named only by their checks' `b.eq`, given that no body part
names one (`PartOkFree`). -/
theorem function_ok {cfg : FrameConfig} {name : String} {parts : List FnPart} {items : List Item}
    (hf : Frame.function cfg name parts = .ok items) (hp : cfg.stackProtector = true)
    (hm : ∀ p ∈ parts, PartOkFree p) : RetsOk items ∧ RefsOk items := by
  obtain ⟨c, hc, hprob, rfl⟩ := function_eq hf
  have hv : cfg.valid = true := checked_cfg_eq hc ▸ c.valid
  have hd : cfg.dynamic = false := by
    have := (cfg.check_spec.1 hv).1
    cases h : cfg.dynamic
    · rfl
    · simp_all
  have hco : cfg.bodyBase + cfg.canaryOff < 2 ^ 64 := by
    rw [cfg.noOnePush_bodyBase (by simp [FrameConfig.noOnePush, hp])]
    have := cfg.valid_N hv
    have := cfg.canary_top hp
    have : cfg.N = cfg.P + cfg.A_b := rfl
    omega
  have hst : (geometry cfg).canaryStore.items = storeItems (cfg.bodyBase + cfg.canaryOff) := by
    have : (geometry cfg).canaryStore =
        { prog := canaryStoreProg (cfg.bodyBase + cfg.canaryOff), clobbers := storeClobbers } := by
      simp [Geometry.canaryStore, hp]
    rw [this, items_of_nil rfl rfl]
    rfl
  obtain ⟨hsr, hsp, hso⟩ := sign_plain cfg.pacRet
  obtain ⟨her, hep, heo⟩ := enter_plain (geometry cfg) name
  obtain ⟨hbt, hbr⟩ := body_ok hp hd hprob hm
  obtain ⟨hxt, hxr⟩ := exit_ok hp (isOkName_okLabel name (bodyItems (geometry cfg) name parts).2)
    true
  rw [hst]
  refine ⟨?_, ?_⟩
  · have e : [Item.kraken (A := aarch64) (.label name), .cfi .startproc] ++
        (signFrag cfg.pacRet).items ++ ((geometry cfg).enter (probeLabel name)).items ++
        storeItems (cfg.bodyBase + cfg.canaryOff) ++ (bodyItems (geometry cfg) name parts).1.toList ++
        ((geometry cfg).exitFrag (okLabel name (bodyItems (geometry cfg) name parts).2)).items ++
          [.cfi .endproc] =
        [Item.kraken (.label name)] ++ .cfi .startproc :: ((signFrag cfg.pacRet).items ++
          ((geometry cfg).enter (probeLabel name)).items ++
          storeItems (cfg.bodyBase + cfg.canaryOff)) ++
        (((bodyItems (geometry cfg) name parts).1.toList ++
          ((geometry cfg).exitFrag (okLabel name (bodyItems (geometry cfg) name parts).2)).items) ++
          [.cfi .endproc]) := by simp
    rw [e]
    refine retsOk_proc hco (fun x hx => ?_) (hsr.append her) (fun x hx => ?_) (hbt.append hxt)
      (fun x hx => ?_)
    · simp only [List.mem_singleton] at hx; subst hx; rfl
    · rcases List.mem_append.mp hx with hx | hx
      · exact hsp x hx
      · exact hep x hx
    · simp only [List.mem_singleton] at hx; subst hx; rfl
  · refine ((((((okFree_of_items ?_).refsOk.append hso.refsOk).append heo.refsOk).append
      (okFree_of (canaryStoreProg_okFree _)).refsOk).append hbr).append hxr).append
      (okFree_of_items ?_).refsOk
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    · intro x hx
      simp only [List.mem_singleton] at hx; subst hx; rfl

end ProtGen

end AArch64Asm.Frame

namespace AArch64Asm.Protector

open AArch64Asm.Frame AArch64Asm.Frame.ProtGen

/-- **A piece of a section the stack-protector check accepts**: a function `Frame.function`
emits with `FrameConfig.stackProtector` whose body parts name no reserved skip label
(`PartOkFree`), or items with no return that name no skip label (data, or code that does not
return, such as a function without a frame's epilogue). -/
def ProtPiece (L : List Item) : Prop :=
  (∃ cfg name parts, Frame.function cfg name parts = .ok L ∧ cfg.stackProtector = true ∧
    ∀ p ∈ parts, PartOkFree p) ∨ (RetFree L ∧ OkFree L)

theorem flatten_ok : ∀ {ls : List (List Item)}, (∀ L ∈ ls, ProtPiece L) →
    RetsOk ls.flatten ∧ RefsOk ls.flatten
  | [], _ => ⟨fun pre i post h => by simp at h, fun pre it post h => by simp at h⟩
  | L :: ls, h => by
    have ih := flatten_ok fun L' hL' => h L' (List.mem_cons_of_mem _ hL')
    have hL : RetsOk L ∧ RefsOk L := by
      rcases h L List.mem_cons_self with ⟨cfg, name, parts, hf, hp, hm⟩ | ⟨hr, ho⟩
      · exact function_ok hf hp hm
      · exact ⟨hr.retsOk, ho.refsOk⟩
    rw [List.flatten_cons]
    exact ⟨hL.1.append ih.1, hL.2.append ih.2⟩

/-- **Generated protected functions pass the stack-protector check** (milestone 21, step 21.11):
a program each of whose sections is a sequence of pieces the check accepts (`ProtPiece`: in
particular, functions `Frame.function` emits with `FrameConfig.stackProtector`) has no
`protectorIssues`, so it meets `ProtectorSpec` (`protectorIssues_eq_nil_iff`). -/
theorem protectorIssues_function {p : Program}
    (h : ∀ s ∈ p.sections, ∃ ls : List (List Item), s.items = ls.flatten ∧ ∀ L ∈ ls, ProtPiece L) :
    protectorIssues p = [] := by
  refine (protectorIssues_eq_nil_iff p).mpr ⟨fun s hs _ pre i post hi hr => ?_,
    fun s hs pre it post hi => ?_⟩
  · obtain ⟨ls, he, hl⟩ := h s hs
    exact (flatten_ok hl).1 pre i post (he ▸ hi) hr
  · obtain ⟨ls, he, hl⟩ := h s hs
    exact (flatten_ok hl).2 pre it post (he ▸ hi)

end AArch64Asm.Protector
