/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Program.Protector
public import AArch64Asm.Frame.Proof.Protector
public import AArch64Asm.Frame.Proof.Boundary
public import AArch64Asm.Frame.Bti

/-!
# Generated functions pass the stack-protector check: `protectorIssues_function`

Milestone 21, step 21.11. A program whose `__stack_chk_fail` is an imported global function
(`FailImport`; `Frame.functionWith` declares no symbols) and each of whose sections is a
sequence of functions `Frame.functionWith` emits with `FrameConfig.stackProtector`, under any
options (with or without 21.9's BTI entry pad), and of items with no return that name no
reserved skip label (`ProtPiece`), has no `Protector.protectorIssues`, so it meets
`Protector.ProtectorSpec`. There is no premise on the body: `Frame.functionWith` refuses a body
directive that names a reserved label (`FnPart.reservedMention`, `directiveProblem_okFree`), as
well as one that defines one, and a TLS-descriptor call marker of one (`FnPart.markProblem`,
`markProblem_tls`). The frame code's fragments carry no such marker (`NoBound`'s `TlsOk`).

The proof follows `Frame.functionWith`'s items (`functionWith_eq`, `AArch64Asm.Frame.Bti`):
`name:`, `.cfi_startproc`, the entry pad, the signing and the prologue, the canary store of the
slot `sl = FrameConfig.canarySlot` (`sp + canaryOff`, or `x29 − 8` in a dynamic frame), the body
(`bodyItems`) and the final exit, then `.cfi_endproc`.
* The entry pad (`bti c` or nothing, `pad_props`), the signing and the prologue are prologue
  items (`head_pro`: `stepProg_pro`, `storesProg_pro` and their CFI, which has no bound,
  `NoBound`) with no return (`sign_plain`, `enter_plain`).
* After the store, the code is `TailOk sl`: no procedure bound, and every return an exit checking
  `sl` (`Wins`, `Window`). `TailOk` is closed under `++` (`TailOk.append`). A code part has no
  return (`directiveProblem_noRet`), no CFI (`markProblem_cfi`) and no reserved label
  (`directiveProblem_okFree`). A dynamic-area part is the frame's own code, with no return
  (`dynAllocProg_noRet`, `markProg_noRet`, `releaseProg_noRet`), and `FnPart.dynProblem`
  refuses its CFI, its markers and a mention of a reserved label (`dynPart_ok`). An exit's items
  are the check, the notes at its end (an early exit's `.cfi_remember_state` first,
  `exitFrag_cfi`, `atItems_eq`), the epilogue's directives (`leaveProg_epi`, `retProg_eq`) and
  notes, the return and the notes after it (an early exit's `.cfi_restore_state` last)
  (`items_split`, `exit_ok`); the last exit is followed by `.cfi_endproc`. So the body
  (`body_ok`) is `TailOk sl`, and with the final exit and `.cfi_endproc` the whole function's
  returns are guarded (`retsOk_proc`).
* Each check names its skip label only in its `b.eq` (`checkItems_refsOk`), and nothing else
  of the frame code names one (`mentions_of_safe`, `isOkName_probeLabel`, `okFree_of`).

Guarded returns stay guarded with anything before and after them (`Guarded.append_left`,
`Guarded.append_right`), and right references stay right with anything after them
(`FailRef.append_right`), so the clauses hold for a section's sequence of pieces
(`RetsOk.append`, `RefsOk.append`). `NoBound` mirrors `NoNegate`
(`AArch64Asm.Frame.Proof.Boundary`) for the procedures' and the early exits' bounds.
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
    (∃ c, (k, c) ∈ f.cfi ∧ it = .cfi c) ∨ ∃ l, (k, l) ∈ f.tlsdescCalls ∧ it = .tlsdescCall l := by
  simp only [atItems, List.mem_append, List.mem_map] at h
  rcases h with ⟨c, hc, rfl⟩ | ⟨l, hl, rfl⟩
  · exact .inl ⟨c, mem_cfiBuckets hc, rfl⟩
  · exact .inr ⟨l, mem_tlsBuckets hl, rfl⟩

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
  (∃ c, c ∈ f.cfi.map (·.2) ∧ it = .cfi c) ∨ ∃ l, l ∈ f.tlsdescCalls.map (·.2) ∧
    it = .tlsdescCall l

theorem noteOf_of_mem_atItems {f : Fragment} {k : Nat} {it : Item} (h : it ∈ atItems f k) :
    NoteOf f it := by
  rcases mem_atItems h with ⟨c, hc, rfl⟩ | ⟨l, hl, rfl⟩
  · exact .inl ⟨c, List.mem_map.mpr ⟨_, hc, rfl⟩, rfl⟩
  · exact .inr ⟨l, List.mem_map.mpr ⟨_, hl, rfl⟩, rfl⟩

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
with no notes before `C`'s end: `C`'s directives, the notes at `C`'s end, then `P`'s directives
and the notes after its first (`E`), `r`, and the notes at the end. -/
theorem items_split {f : Fragment} {C P : Code} {r : Directive} (hp : f.prog = C ++ (P ++ [r]))
    (hc : ∀ e ∈ f.cfi, C.length ≤ e.1) (ht : ∀ e ∈ f.tlsdescCalls, C.length ≤ e.1) :
    ∃ E, f.items = Emit.items C ++ atItems f C.length ++ E ++
        Item.kraken r :: atItems f f.prog.length ∧
      ∀ x ∈ E, (∃ d ∈ P, x = .kraken d) ∨
        (∃ k c, C.length < k ∧ k ≤ C.length + P.length ∧ (k, c) ∈ f.cfi ∧ x = .cfi c) ∨
        ∃ l, l ∈ f.tlsdescCalls.map (·.2) ∧ x = .tlsdescCall l := by
  have hI : f.items = Emit.items C ++ ((P.zipIdx C.length).flatMap
      (fun (d, k) => atItems f k ++ [Item.kraken d]) ++ atItems f (C.length + P.length)) ++
      Item.kraken r :: atItems f f.prog.length := by
    rw [items_eq]
    conv => lhs; rw [hp]
    rw [List.zipIdx_append, List.zipIdx_append, List.flatMap_append, List.flatMap_append,
      flatMap_atItems hc ht C 0 (by omega)]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Nat.zero_add, List.append_assoc, List.cons_append, List.nil_append]
    rw [hp]
  have hat : ∀ {k x}, x ∈ atItems f k → C.length < k → k ≤ C.length + P.length →
      (∃ k c, C.length < k ∧ k ≤ C.length + P.length ∧ (k, c) ∈ f.cfi ∧ x = .cfi c) ∨
        ∃ l, l ∈ f.tlsdescCalls.map (·.2) ∧ x = .tlsdescCall l := by
    intro k x hx h1 h2
    rcases mem_atItems hx with ⟨c, hc, rfl⟩ | ⟨l, hl, rfl⟩
    · exact .inl ⟨k, c, h1, h2, hc, rfl⟩
    · exact .inr ⟨l, List.mem_map.mpr ⟨_, hl, rfl⟩, rfl⟩
  cases P with
  | nil => exact ⟨[], by simpa using hI, by simp⟩
  | cons d0 P' =>
    refine ⟨[Item.kraken d0] ++ (P'.zipIdx (C.length + 1)).flatMap
      (fun (d, k) => atItems f k ++ [Item.kraken d]) ++ atItems f (C.length + (P'.length + 1)),
      ?_, ?_⟩
    · rw [hI]
      simp [List.zipIdx_cons, List.flatMap_cons, List.append_assoc]
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (rfl | hx) | hx
      · exact .inl ⟨d0, List.mem_cons_self, rfl⟩
      · obtain ⟨⟨d, k⟩, hk, hx⟩ := List.mem_flatMap.mp hx
        have h1 := List.le_snd_of_mem_zipIdx hk
        have h2 := List.snd_lt_add_of_mem_zipIdx hk
        rcases List.mem_append.mp hx with hx | hx
        · exact .inr (hat hx (by omega) (by simp; omega))
        · rw [List.mem_singleton] at hx
          exact .inl ⟨d, List.mem_cons_of_mem _ (List.fst_mem_of_mem_zipIdx hk), hx⟩
      · exact .inr (hat hx (by omega) (by simp))

/-- **A bucket of notes**: the CFI directives at `k`, in order. -/
theorem buckets_get {α : Type} (l : List (Nat × α)) (n k : Nat) (hk : k < n) :
    ((l.foldl (init := Array.replicate n ([] : List α)) fun b (k, c) =>
      if k < n then b.modify k (c :: ·) else b).map List.reverse)[k]?.getD [] =
      (l.filter (·.1 == k)).map (·.2) := by
  suffices H : ∀ (l₀ : List (Nat × α)) (b : Array (List α)), b.size = n →
      (l₀.foldl (init := b) fun b (k, c) => if k < n then b.modify k (c :: ·) else b).size = n ∧
      (l₀.foldl (init := b) fun b (k, c) =>
        if k < n then b.modify k (c :: ·) else b)[k]?.getD [] =
        ((l₀.filter (·.1 == k)).map (·.2)).reverse ++ b[k]?.getD [] by
    obtain ⟨h1, h2⟩ := H l (Array.replicate n []) (by simp)
    revert h1 h2
    generalize (l.foldl (init := Array.replicate n ([] : List α)) fun b (k, c) =>
      if k < n then b.modify k (c :: ·) else b) = B
    intro h1 h2
    have h0 : (Array.replicate n ([] : List α))[k]?.getD [] = [] := by
      simp [hk]
    rw [h0, List.append_nil] at h2
    have hkB : k < B.size := by omega
    rw [Array.getElem?_map, Array.getElem?_eq_getElem hkB]
    rw [Array.getElem?_eq_getElem hkB] at h2
    simp only [Option.map_some, Option.getD_some] at h2 ⊢
    rw [h2, List.reverse_reverse]
  intro l₀
  induction l₀ with
  | nil => intro b hb; simp [hb]
  | cons e l₀ ih =>
    intro b hb
    obtain ⟨k', c⟩ := e
    rw [List.foldl_cons]
    have hb' : (if k' < n then b.modify k' (c :: ·) else b).size = n := by
      split <;> simp [hb]
    obtain ⟨h1, h2⟩ := ih _ hb'
    refine ⟨h1, ?_⟩
    rw [h2]
    have hk' : (if k' < n then b.modify k' (c :: ·) else b)[k]?.getD [] =
        if k' = k then c :: b[k]?.getD [] else b[k]?.getD [] := by
      split
      · rw [Array.getElem?_modify]
        split
        · rename_i he; subst he
          rw [Array.getElem?_eq_getElem (by omega)]
          simp
        · simp
      · rename_i hn
        have : k' ≠ k := by omega
        simp [this]
    rw [hk']
    by_cases e : k' = k
    · subst e; simp
    · simp [e]

theorem cfiBucket_eq (f : Fragment) {k : Nat} (hk : k ≤ f.prog.length) :
    f.cfiBuckets[k]?.getD [] = (f.cfi.filter (·.1 == k)).map (·.2) :=
  buckets_get f.cfi _ k (by omega)

theorem atItems_eq (f : Fragment) {k : Nat} (hk : k ≤ f.prog.length) :
    atItems f k = ((f.cfi.filter (·.1 == k)).map (·.2)).map .cfi ++
      (f.tlsdescCallBuckets[k]?.getD []).map .tlsdescCall := by
  rw [atItems, cfiBucket_eq f hk]

theorem snd_filter_shift {α : Type} (n k : Nat) : ∀ l : List (Nat × α),
    ((l.map fun x => (x.1 + n, x.2)).filter (·.1 == k + n)).map (·.2) =
      (l.filter (·.1 == k)).map (·.2)
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, List.filter_cons]
    by_cases h : x.1 = k
    · simp [h, snd_filter_shift n k l]
    · simp [h, snd_filter_shift n k l]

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
  ∀ pre i post, L = pre ++ .kraken (.instr i) :: post → isRet i = true → Guarded pre post

/-- **Every item of `L` names the reserved labels only as their check does**
(`ProtectorSpec.refs`, for one list of items). -/
def RefsOk (L : List Item) : Prop := ∀ pre it post, L = pre ++ it :: post → FailRef it post

/-- No item of `L` is a return. -/
def RetFree (L : List Item) : Prop := ∀ x ∈ L, retItem x = false

/-- No item of `L` names a reserved label. -/
def OkFree (L : List Item) : Prop := ∀ x ∈ L, ∀ l ∈ mentions x, isOkName l = false

/-- **Every return of `L` is an exit checking `sl`** (`Window`, within `L`). -/
def Wins (sl : CanarySlot) (L : List Item) : Prop :=
  ∀ pre i post, L = pre ++ .kraken (.instr i) :: post → isRet i = true → Window pre post sl

/-- **A protected procedure's code after its canary store of `sl`**: no procedure bound, and
every return an exit checking `sl`. -/
def TailOk (sl : CanarySlot) (L : List Item) : Prop := (∀ x ∈ L, procItem x = false) ∧ Wins sl L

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

theorem Window.append_left {pre post : List Item} {sl : CanarySlot} (A : List Item)
    (h : Window pre post sl) : Window (A ++ pre) post sl := by
  obtain ⟨q, ok, early, E, rfl, hok, hE, hp⟩ := h
  exact ⟨A ++ q, ok, early, E, by simp, hok, hE, hp⟩

theorem Window.append_right {pre post : List Item} {sl : CanarySlot} (B : List Item)
    (h : Window pre post sl) : Window pre (post ++ B) sl := by
  obtain ⟨q, ok, early, E, hpre, hok, hE, R, post', rfl, hR⟩ := h
  exact ⟨q, ok, early, E, hpre, hok, hE, R, post' ++ B, by simp, hR⟩

theorem StoredIn.append_left {pre : List Item} {sl : CanarySlot} (A : List Item)
    (h : StoredIn pre sl) : StoredIn (A ++ pre) sl := by
  obtain ⟨hco, a, b, c, rfl, hb, hc⟩ := h
  exact ⟨hco, A ++ a, b, c, by simp, hb, hc⟩

/-- **A guarded return stays guarded with anything before it**, -/
theorem Guarded.append_left {pre post : List Item} (A : List Item) (h : Guarded pre post) :
    Guarded (A ++ pre) post := by
  obtain ⟨sl, hw, hs⟩ := h
  exact ⟨sl, Window.append_left A hw, StoredIn.append_left A hs⟩

/-- **and with anything after it.** -/
theorem Guarded.append_right {pre post : List Item} (B : List Item) (h : Guarded pre post) :
    Guarded pre (post ++ B) := by
  obtain ⟨sl, hw, hs⟩ := h
  exact ⟨sl, Window.append_right B hw, hs⟩

/-- **And a reference to a reserved label stays right with anything after it.** -/
theorem FailRef.append_right {it : Item} {post : List Item} (B : List Item) (h : FailRef it post) :
    FailRef it (post ++ B) := by
  intro l hl hok
  obtain ⟨h1, post', rfl⟩ := h l hl hok
  exact ⟨h1, post' ++ B, rfl⟩

theorem RetsOk.append {A B : List Item} (ha : RetsOk A) (hb : RetsOk B) : RetsOk (A ++ B) := by
  intro pre i post h hr
  rcases split_append h with ⟨pre', rfl, h'⟩ | ⟨post', h', rfl⟩
  · exact Guarded.append_left A (hb pre' i post h' hr)
  · exact Guarded.append_right B (ha pre i post' h' hr)

theorem RefsOk.append {A B : List Item} (ha : RefsOk A) (hb : RefsOk B) : RefsOk (A ++ B) := by
  intro pre it post h
  rcases split_append h with ⟨pre', -, h'⟩ | ⟨post', h', rfl⟩
  · exact hb pre' it post h'
  · exact FailRef.append_right B (ha pre it post' h')

theorem Wins.append {sl : CanarySlot} {A B : List Item} (ha : Wins sl A) (hb : Wins sl B) :
    Wins sl (A ++ B) := by
  intro pre i post h hr
  rcases split_append h with ⟨pre', rfl, h'⟩ | ⟨post', h', rfl⟩
  · exact Window.append_left A (hb pre' i post h' hr)
  · exact Window.append_right B (ha pre i post' h' hr)

theorem TailOk.append {sl : CanarySlot} {A B : List Item} (ha : TailOk sl A) (hb : TailOk sl B) :
    TailOk sl (A ++ B) := by
  refine ⟨fun x hx => ?_, ha.2.append hb.2⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact ha.1 x hx
  · exact hb.1 x hx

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
theorem tailOk_of_plain {sl : CanarySlot} {L : List Item} (hr : RetFree L)
    (hp : ∀ x ∈ L, procItem x = false) : TailOk sl L := by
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

theorem slotAddrProg_noRet (sl : CanarySlot) : NoRet (slotAddrProg sl) := by
  cases sl
  · exact canaryAddrProg_noRet _
  · intro d hd; cases hd

theorem canaryStr_noRet (sl : CanarySlot) : retItem (.kraken (canaryStr sl)) = false := by
  cases sl <;> rfl

theorem canaryLdr_noRet (sl : CanarySlot) : retItem (.kraken (canaryLdr sl)) = false := by
  cases sl <;> rfl

theorem canaryStoreProg_noRet (sl : CanarySlot) : NoRet (canaryStoreProg sl) := by
  unfold canaryStoreProg
  refine ((NoRet.append ?_ ?_).append (slotAddrProg_noRet sl)).append ?_ <;>
    intro d hd <;> simp [guardAddrProg, Emit.gotLoad] at hd
  · rcases hd with rfl | rfl <;> rfl
  · subst hd; rfl
  · rcases hd with rfl | rfl
    · exact canaryStr_noRet sl
    · rfl

theorem canaryCheckProg_noRet (sl : CanarySlot) (ok : Kraken.Label) :
    NoRet (canaryCheckProg sl ok) := by
  unfold canaryCheckProg canaryCmpProg
  refine ((((slotAddrProg_noRet sl).append ?_).append ?_).append ?_).append ?_ <;>
    intro d hd <;> simp [guardAddrProg, Emit.gotLoad] at hd
  · subst hd; exact canaryLdr_noRet sl
  all_goals (repeat' rcases hd with rfl | hd) <;> first | rfl | (subst hd; rfl)

/-- **A protected procedure**: its returns are guarded when it is entered at `.cfi_startproc`, then
prologue items with no return (`b`), the canary store of `sl`, and code `M` with no procedure
bound, `.cfi_endproc` after it, whose returns are exits checking `sl`. -/
theorem retsOk_proc {sl : CanarySlot} (hco : sl.Fits) {a b M : List Item} (ha : RetFree a)
    (hb : RetFree b) (hbp : ∀ x ∈ b, proItem x = true) (hM : ∀ x ∈ M, procItem x = false)
    (hW : Wins sl (M ++ [.cfi .endproc])) :
    RetsOk (a ++ .cfi .startproc :: (b ++ storeItems sl) ++ (M ++ [.cfi .endproc])) := by
  have hH : RetFree (a ++ .cfi .startproc :: (b ++ storeItems sl)) := by
    refine ha.append fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · rcases List.mem_append.mp hx with hx | hx
      · exact hb x hx
      · exact (canaryStoreProg_noRet sl).items x hx
  intro pre i post h hr
  rcases split_append h with ⟨pre', rfl, h'⟩ | ⟨post', h', rfl⟩
  · refine ⟨sl, Window.append_left _ (hW pre' i post h' hr), hco, a, b, pre', by simp, hbp, ?_⟩
    rcases split_append h' with ⟨pre'', rfl, h''⟩ | ⟨post'', h'', -⟩
    · cases pre'' with
      | nil => cases h''
      | cons y pre'' => simp at h''
    · intro x hx
      exact hM x (by rw [h'']; simp [hx])
  · exact Guarded.append_right _ (hH.retsOk pre i post' h' hr)

/-! ## The frame code's CFI has no bound

As `NoNegate` (`AArch64Asm.Frame.Proof.Boundary`), for `.cfi_startproc`, `.cfi_endproc`,
`.cfi_remember_state` and `.cfi_restore_state`: the CFI of the prologue, of the epilogue and of
the return is CFA changes, the saves' and the record's rules and restores and the signing
state's toggles. An early exit adds its remember and restore (`exitCfi_mem`). -/

/-- A procedure's or an early exit's bound, as a CFI directive. -/
def isBound : CfiDirective → Bool
  | .startproc | .endproc | .rememberState | .restoreState => true
  | _ => false

/-- **A fragment's TLS-descriptor call markers name no reserved skip label.** -/
def TlsOk (f : Fragment) : Prop := ∀ p ∈ f.tlsdescCalls, isOkName p.2 = false

/-- **A fragment's CFI has no bound**, and its markers name no reserved skip label (`TlsOk`). -/
def NoBound (f : Fragment) : Prop := (∀ p ∈ f.cfi, isBound p.2 = false) ∧ TlsOk f

theorem noBound_append {a b : Fragment} (ha : NoBound a) (hb : NoBound b) : NoBound (a ++ b) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · have hp' : p ∈ a.cfi ++ b.cfi.map (fun x => (x.fst + a.prog.length, x.snd)) := hp
    rw [List.mem_append, List.mem_map] at hp'
    rcases hp' with hp | ⟨q, hq, rfl⟩
    · exact ha.1 p hp
    · exact hb.1 q hq
  · have hp' : p ∈ a.tlsdescCalls ++
        b.tlsdescCalls.map (fun x => (x.fst + a.prog.length, x.snd)) := hp
    rw [List.mem_append, List.mem_map] at hp'
    rcases hp' with hp | ⟨q, hq, rfl⟩
    · exact ha.2 p hp
    · exact hb.2 q hq

theorem concat_noBound_aux : ∀ (l : List Fragment) (a : Array Directive)
    (b : Array (Nat × VerifiedAsm.CfiDirective)) (t : Array (Nat × Kraken.Label))
    (c : Array XReg) (d : Clobbers),
    (∀ p ∈ b.toList, isBound p.2 = false) → (∀ p ∈ t.toList, isOkName p.2 = false) →
    (∀ f ∈ l, NoBound f) →
    let r := List.foldl
      (fun b a =>
        (List.foldl Array.push b.fst a.prog,
          List.foldl (fun a x => a.push (x.fst + b.fst.size, x.snd)) b.snd.fst a.cfi,
          List.foldl (fun a x => a.push (x.fst + b.fst.size, x.snd)) b.snd.snd.fst
            a.tlsdescCalls,
          List.foldl Array.push b.snd.snd.snd.fst a.clobbers.xregs,
          b.snd.snd.snd.snd ∪ { a.clobbers with xregs := [] }))
      (a, b, t, c, d) l
    (∀ p ∈ r.2.1.toList, isBound p.2 = false) ∧ ∀ p ∈ r.2.2.1.toList, isOkName p.2 = false
  | [], _, _, _, _, _, hb, ht, _ => ⟨hb, ht⟩
  | f :: l, a, b, t, c, d, hb, ht, hl => by
    simp only [List.foldl_cons]
    refine concat_noBound_aux l _ _ _ _ _ ?_ ?_ fun g hg => hl g (List.mem_cons_of_mem _ hg)
    · intro p hp
      rw [foldl_push_map_toList (fun x : Nat × CfiDirective => (x.1 + a.size, x.2)),
        List.mem_append, List.mem_map] at hp
      rcases hp with hp | ⟨q, hq, rfl⟩
      · exact hb p hp
      · exact (hl f (List.mem_cons_self ..)).1 q hq
    · intro p hp
      rw [foldl_push_map_toList (fun x : Nat × Kraken.Label => (x.1 + a.size, x.2)),
        List.mem_append, List.mem_map] at hp
      rcases hp with hp | ⟨q, hq, rfl⟩
      · exact ht p hp
      · exact (hl f (List.mem_cons_self ..)).2 q hq

theorem noBound_concat {l : List Fragment} (h : ∀ f ∈ l, NoBound f) : NoBound (concat l) := by
  unfold NoBound TlsOk concat concatArrays
  simp only [Id.run, List.forIn_pure_yield_eq_foldl]
  exact concat_noBound_aux l #[] #[] #[] #[] {} (by simp) (by simp) h

theorem noBound_piece {c : Code} {w : Clobbers} {ds : List CfiDirective}
    (h : ∀ d ∈ ds, isBound d = false) : NoBound (piece c w ds) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · simp only [piece, List.mem_map] at hp
    obtain ⟨d, hd, rfl⟩ := hp
    exact h d hd
  · simp [piece] at hp

theorem cfaChange_noProc {a b : Cfa} : ∀ d ∈ cfaChange a b, isBound d = false := by
  intro d hd
  unfold cfaChange at hd
  repeat' split at hd
  all_goals simp at hd
  all_goals subst hd; rfl

theorem pairs_noProc {regs : List (XReg × Nat × List CfiDirective)}
    (h : ∀ x ∈ regs, ∀ d ∈ x.2.2, isBound d = false) {x : _} (hx : x ∈ pairs regs) :
    ∀ d ∈ x.1.2.2 ++ (x.2.map (·.2.2)).getD [], isBound d = false := by
  obtain ⟨ha, hb⟩ := mem_pairs hx
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h _ ha d hd
  · cases hx2 : x.2 with
    | none => simp [hx2] at hd
    | some y =>
      simp only [hx2, Option.map_some, Option.getD_some] at hd
      exact h y (hb y (by simp [hx2])) d hd

theorem noBound_storesProg {depth : Nat} {regs : List (XReg × Nat × List CfiDirective)}
    (h : ∀ x ∈ regs, ∀ d ∈ x.2.2, isBound d = false) : NoBound (storesProg depth regs) := by
  refine noBound_concat fun f hf => ?_
  obtain ⟨⟨⟨a, ka, ca⟩, b⟩, hp, rfl⟩ := List.mem_map.mp hf
  have := pairs_noProc h hp
  cases b with
  | none => exact noBound_piece (by simpa using this)
  | some b =>
    obtain ⟨b, kb, cb⟩ := b
    exact noBound_piece (by simpa using this)

theorem noBound_reloadsProg {depth : Nat} {regs : List (XReg × Nat × List CfiDirective)}
    (h : ∀ x ∈ regs, ∀ d ∈ x.2.2, isBound d = false) : NoBound (reloadsProg depth regs) := by
  refine noBound_concat fun f hf => ?_
  obtain ⟨⟨⟨a, ka, ca⟩, b⟩, hp, rfl⟩ := List.mem_map.mp hf
  have := pairs_noProc h (List.mem_reverse.mp hp)
  cases b with
  | none => exact noBound_piece (by simpa using this)
  | some b =>
    obtain ⟨b, kb, cb⟩ := b
    exact noBound_piece (by simpa using this)

theorem noBound_saveProg (g : Geometry) : NoBound g.saveProg :=
  noBound_storesProg fun x hx d hd => by
    obtain ⟨⟨r, k⟩, -, rfl⟩ := List.mem_map.mp hx
    simp at hd; subst hd; rfl

theorem noBound_gpSaveProg (g : Geometry) : NoBound g.gpSaveProg :=
  noBound_storesProg fun x hx d hd => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp at hd

theorem noBound_reloadProg (g : Geometry) : NoBound g.reloadProg :=
  noBound_reloadsProg fun x hx d hd => by
    obtain ⟨⟨r, k⟩, -, rfl⟩ := List.mem_map.mp hx
    simp at hd; subst hd; rfl

/-- The prologue's CFI: CFA changes and the record's and saves' rules. -/
theorem noBound_enterFrag (g : Geometry) (lbl : Kraken.Label) : NoBound (g.enterFrag lbl) := by
  have hst : ∀ f ∈ g.prologue.zipIdx.map (fun (s, k) => g.enterStep lbl k s), NoBound f := by
    intro f hf
    obtain ⟨⟨s, k⟩, -, rfl⟩ := List.mem_map.mp hf
    refine noBound_piece fun d hd => ?_
    rcases List.mem_append.mp hd with hd | hd
    · exact cfaChange_noProc d hd
    · revert hd
      split <;> simp <;> rintro (rfl | rfl) <;> rfl
  unfold Geometry.enterFrag
  dsimp only
  split
  · exact noBound_append (noBound_saveProg g) (noBound_gpSaveProg g)
  · rename_i first rest heq
    rw [heq] at hst
    refine noBound_concat fun f hf => ?_
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | rfl | hf
    · exact hst _ (List.mem_cons_self ..)
    · exact noBound_saveProg g
    · exact noBound_gpSaveProg g
    · exact hst _ (List.mem_cons_of_mem _ hf)

/-- The prologue fragment `enter`: its CFI is `enterFrag`'s, and it has no markers. -/
theorem noBound_enter (g : Geometry) (lbl : Kraken.Label) : NoBound (g.enter lbl) :=
  ⟨fun p hp => (noBound_enterFrag g lbl).1 p hp, fun p hp => by simp [Geometry.enter] at hp⟩

/-- The epilogue's CFI, without the return: CFA changes and restores. -/
theorem noBound_leaveFrag (g : Geometry) : NoBound g.leaveFrag := by
  have hst : ∀ f ∈ (g.epilogue.zipIdx.map (fun (s, k) => g.leaveStep k s)).reverse,
      NoBound f := by
    intro f hf
    obtain ⟨⟨s, k⟩, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hf)
    refine noBound_piece fun d hd => ?_
    rcases List.mem_append.mp hd with hd | hd
    · revert hd
      split <;> simp <;> rintro (rfl | rfl) <;> rfl
    · exact cfaChange_noProc d hd
  unfold Geometry.leaveFrag
  dsimp only
  split
  · exact noBound_reloadProg g
  · rename_i last init heq
    rw [heq] at hst
    refine noBound_concat fun f hf => ?_
    simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with hf | rfl | rfl
    · exact hst _ (List.mem_cons_of_mem _ hf)
    · exact noBound_reloadProg g
    · exact hst _ (List.mem_cons_self ..)

theorem noBound_signFrag (p : Option PacRet) : NoBound (signFrag p) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · simp only [signFrag] at hq
    split at hq <;> simp at hq; subst hq; rfl
  · simp [signFrag] at hq

theorem noBound_retFrag (p : Option PacRet) : NoBound (retFrag p) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · simp only [retFrag] at hq
    split at hq <;> simp at hq; subst hq; rfl
  · simp [retFrag] at hq

theorem noBound_epi (g : Geometry) : NoBound (g.leave ++ retFrag g.pacRet) :=
  noBound_append ⟨fun p hp => (noBound_leaveFrag g).1 p hp, fun p hp => by
    simp [Geometry.leave] at hp⟩ (noBound_retFrag g.pacRet)

theorem canaryCheck_eq {cfg : FrameConfig} (hp : cfg.stackProtector = true) (ok : Kraken.Label) :
    (geometry cfg).canaryCheck ok =
      { prog := canaryCheckProg cfg.canarySlot ok,
        clobbers := { checkClobbers with xregs := [.X16, .X17, .X30] } } := by
  simp [Geometry.canaryCheck, hp, geometry_canarySlot hp]

/-- An exit's CFI: the epilogue's and the return's, after the check, and an early exit's
remember after the check and restore after the return. -/
theorem exitFrag_cfi {cfg : FrameConfig} (hp : cfg.stackProtector = true) (ok : Kraken.Label)
    (last : Bool) : ((geometry cfg).exitFrag ok last).cfi =
      ((if last then (geometry cfg).leave ++ retFrag (geometry cfg).pacRet |>.cfi
        else (0, .rememberState) :: ((geometry cfg).leave ++ retFrag (geometry cfg).pacRet).cfi ++
          [(((geometry cfg).leave ++ retFrag (geometry cfg).pacRet).prog.length,
            .restoreState)])).map
        fun x => (x.1 + (canaryCheckProg (cfg.canarySlot) ok).length, x.2) := by
  show ((geometry cfg).canaryCheck ok).cfi ++ ((geometry cfg).epilogueFrag last).cfi.map
    (fun x => (x.1 + ((geometry cfg).canaryCheck ok).prog.length, x.2)) = _
  rw [canaryCheck_eq hp]
  simp only [List.nil_append]
  unfold Geometry.epilogueFrag
  cases last <;> rfl

/-! ## The epilogue's directives -/

/-- Code of the epilogue's kinds (`epiOp`). -/
def EpiCode (C : Code) : Prop := ∀ d ∈ C, epiItem (.kraken d) = true

theorem EpiCode.append {A B : Code} (ha : EpiCode A) (hb : EpiCode B) : EpiCode (A ++ B) := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact ha d hd
  · exact hb d hd

theorem movInto_epi (n : Nat) : EpiCode (movInto .X16 n) := by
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
      · exact movInto_epi _ d hd
      · simp only [List.mem_singleton] at hd; subst hd; rfl
  | pushRecord _ | down _ | setFp | realign _ _ | probe | probeLoop _ => simp [isEpiStep] at h

theorem reloadsProg_epi (depth : Nat) (regs : List (XReg × Nat × List CfiDirective))
    (hr : ∀ x ∈ regs, isSavedX x.1 = true) : EpiCode (reloadsProg depth regs).prog := by
  intro d hd
  simp only [reloadsProg, concat_prog, List.mem_flatMap, List.mem_map] at hd
  obtain ⟨f, ⟨⟨⟨a, ka, ca⟩, b⟩, hab, rfl⟩, hd⟩ := hd
  have hm := mem_pairs (List.mem_reverse.mp hab)
  have ha : isSavedX a = true := hr _ hm.1
  cases b with
  | none =>
    simp [piece] at hd; subst hd
    change (isSavedX a && true) = true
    rw [ha]; rfl
  | some b =>
    obtain ⟨b, kb, cb⟩ := b
    have hb : isSavedX b = true := hr _ (hm.2 _ rfl)
    simp [piece] at hd; subst hd
    change ((isSavedX a && isSavedX b && true) || (isRegZr .X29 (xz a) && isRegZr .X30 (xz b) &&
      spPost (spAddr ((depth - ka : Nat) : Int)))) = true
    rw [ha, hb]; rfl

/-- The reloads of the saved registers are of the epilogue's kinds: each is `x19`–`x28`. -/
theorem reloadProg_epi (g : Geometry) : EpiCode g.reloadProg.prog := by
  refine reloadsProg_epi _ _ ?_
  simp only [List.mem_map]
  rintro _ ⟨⟨r, k⟩, -, rfl⟩
  cases r <;> rfl

/-- **The epilogue's code is of the epilogue's kinds.** -/
theorem leaveProg_epi (cfg : FrameConfig) : EpiCode (geometry cfg).leaveProg := by
  have hs := epilogue_epiStep cfg
  rcases List.eq_nil_or_concat (geometry cfg).epilogue with h | ⟨init, last, h⟩
  · rw [Geometry.leaveProg_eq_nil _ h]; exact reloadProg_epi _
  · rw [List.concat_eq_append] at h
    rw [Geometry.leaveProg_eq_snoc _ h]
    rw [geometry_epilogue] at h
    rw [h] at hs
    refine EpiCode.append ?_ ((reloadProg_epi _).append (stepProg_epi (hs last (by simp)) _))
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

theorem slotAddrProg_safe (sl : CanarySlot) : (slotAddrProg sl).all frameSafe = true := by
  cases sl
  · exact canaryAddrProg_safe _
  · rfl

theorem canaryAccess_safe (sl : CanarySlot) :
    frameSafe (canaryLdr sl) = true ∧ frameSafe (canaryStr sl) = true := by
  cases sl
  · exact canaryMem_safe _
  · exact ⟨rfl, rfl⟩

theorem canaryStoreProg_okFree (sl : CanarySlot) : (canaryStoreProg sl).all okFreeDir = true := by
  simp only [canaryStoreProg, List.all_append, guard_okFree,
    all_okFreeDir_of_safe (slotAddrProg_safe sl),
    List.all_cons, List.all_nil, okFreeDir_of_safe (canaryAccess_safe sl).2]
  decide

theorem canaryCmpProg_okFree (sl : CanarySlot) : (canaryCmpProg sl).all okFreeDir = true := by
  simp only [canaryCmpProg, List.all_append, guard_okFree,
    all_okFreeDir_of_safe (slotAddrProg_safe sl), List.all_cons, List.all_nil,
    okFreeDir_of_safe (canaryAccess_safe sl).1]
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
theorem checkItems_refsOk (sl : CanarySlot) (ok : Kraken.Label) : RefsOk (checkItems sl ok) := by
  have : checkItems sl ok = Emit.items (canaryCmpProg sl) ++
      Emit.items [beqOk ok, failCall, .label ok] := by
    simp [checkItems, canaryCheckProg, Emit.items]
  rw [this]
  exact (okFree_of (canaryCmpProg_okFree sl)).refsOk.append skip_refsOk

/-! ## An exit -/

/-- What a note is: a note, so an epilogue and a prologue item, not a procedure bound, not a
return, and naming nothing. -/
structure NoteProps (x : Item) : Prop where
  note : noteItem x = true
  epi : epiItem x = true
  pro : proItem x = true
  proc : procItem x = false
  ret : retItem x = false
  men : ∀ l ∈ mentions x, isOkName l = false

theorem cfi_props {c : CfiDirective} (h : isBound c = false) : NoteProps (.cfi c) := by
  cases c <;> simp [isBound] at h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩

theorem tls_props {l : Kraken.Label} (h : isOkName l = false) : NoteProps (.tlsdescCall l) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun l' hl => by
    simp only [mentions, List.mem_singleton] at hl; subst hl; exact h⟩

/-- A note of a fragment with no bound in its CFI. -/
theorem NoteOf.props {f : Fragment} {x : Item} (hf : NoBound f) (h : NoteOf f x) :
    NoteProps x := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨l, hl, rfl⟩
  · obtain ⟨⟨k, c⟩, hk, rfl⟩ := List.mem_map.mp hc
    exact cfi_props (hf.1 _ hk)
  · obtain ⟨⟨k, l⟩, hk, rfl⟩ := List.mem_map.mp hl
    exact tls_props (hf.2 _ hk)

theorem retItem_of_epi {x : Item} (h : epiItem x = true) : retItem x = false := by
  cases x with
  | kraken d =>
    cases d with
    | instr i => obtain ⟨_, op⟩ := i; cases op <;> first | rfl | cases h
    | _ => rfl
  | _ => rfl

/-- The only return of an exit is its last instruction. -/
theorem wins_last {sl : CanarySlot} {A B : List Item} {r : Instr} (hw : Window A B sl)
    (hA : RetFree A) (hB : RetFree B) : Wins sl (A ++ .kraken (.instr r) :: B) := by
  intro pre i post h hi
  rcases split_append h with ⟨pre', rfl, h'⟩ | ⟨post', h', -⟩
  · cases pre' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h'
      obtain ⟨-, rfl⟩ := h'
      simpa using hw
    | cons y pre' =>
      simp only [List.cons_append, List.cons.injEq] at h'
      have := hB (.kraken (.instr i)) (by rw [h'.2]; simp)
      simp [retItem, hi] at this
  · have := hA (.kraken (.instr i)) (by rw [h']; simp)
    simp [retItem, hi] at this

/-- What follows an exit in `Frame.function`: `.cfi_endproc` after the last, the body's next
part after an early one. -/
def exitTail : Bool → List Item
  | true => [.cfi .endproc]
  | false => []

/-- The CFI directives at `k` of a list shifted by `n`, at `k + n`. -/
theorem notes_at {n : Nat} (L : List (Nat × CfiDirective)) (k : Nat) :
    ((L.map fun x => (x.1 + n, x.2)).filter (·.1 == k + n)).map (·.2) =
      (L.filter (·.1 == k)).map (·.2) := snd_filter_shift n k L

/-- The directives of a bound-free fragment's CFI at `k` have no bound. -/
theorem notes_noBound {F : Fragment} (hF : NoBound F) (k : Nat) :
    ∀ c ∈ (F.cfi.filter (·.1 == k)).map (·.2), isBound c = false := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  exact hF.1 e (List.mem_filter.mp he).1

/-- **A protected exit**: its return is an exit checking the frame's canary (`Window`); it has no
procedure bound and names its skip label only in its check's `b.eq`. -/
theorem exit_ok {cfg : FrameConfig} (hp : cfg.stackProtector = true) {ok : Kraken.Label}
    (hok : isOkName ok = true) (last : Bool) :
    Wins (cfg.canarySlot)
        (((geometry cfg).exitFrag ok last).items ++ exitTail last) ∧
      (∀ x ∈ ((geometry cfg).exitFrag ok last).items, procItem x = false) ∧
      RefsOk ((geometry cfg).exitFrag ok last).items := by
  let g := geometry cfg
  let sl := cfg.canarySlot
  let C := canaryCheckProg sl ok
  let F := g.leave ++ retFrag g.pacRet
  let X := g.exitFrag ok last
  obtain ⟨P, r, hret, hP, hr⟩ := retProg_eq g.pacRet
  have hcc := canaryCheck_eq hp ok
  have hprog : X.prog = C ++ ((g.leaveProg ++ P) ++ [.instr r]) := by
    show (g.canaryCheck ok).prog ++ (g.epilogueFrag last).prog = _
    rw [Geometry.epilogueFrag_prog, hret, hcc]
    simp only [List.append_assoc]; rfl
  have hFlen : F.prog.length = (g.leaveProg ++ P).length + 1 := by
    show (g.leaveProg ++ retProg g.pacRet).length = _
    rw [hret]; simp only [List.length_append, List.length_singleton]; omega
  have hXlen : X.prog.length = C.length + F.prog.length := by
    rw [hprog, hFlen]; simp only [List.length_append, List.length_singleton]
  let L : List (Nat × CfiDirective) := if last then F.cfi
    else (0, .rememberState) :: F.cfi ++ [(F.prog.length, .restoreState)]
  have hcfi : X.cfi = L.map fun x => (x.1 + C.length, x.2) := exitFrag_cfi hp ok last
  have hF : NoBound F := noBound_epi g
  have hmem : ∀ e ∈ X.cfi, C.length ≤ e.1 ∧
      (isBound e.2 = false ∨ (last = false ∧ ((e.1 = C.length ∧ e.2 = .rememberState) ∨
        (e.1 = C.length + F.prog.length ∧ e.2 = .restoreState)))) := by
    intro e he
    rw [hcfi] at he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    refine ⟨by simp, ?_⟩
    cases last
    · simp only [L, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append,
        List.cons_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact .inr ⟨rfl, .inl ⟨by simp, rfl⟩⟩
      · exact .inl (hF.1 x hx)
      · exact .inr ⟨rfl, .inr ⟨by simp; omega, rfl⟩⟩
    · simp only [L, ↓reduceIte] at hx
      exact .inl (hF.1 x hx)
  have hproc : ∀ c, (∃ k, (k, c) ∈ X.cfi) → procItem (.cfi c) = false := by
    rintro c ⟨k, hk⟩
    rcases (hmem _ hk).2 with h | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact (cfi_props h).proc
    · simp only at h; subst h; rfl
    · simp only at h; subst h; rfl
  have htls : ∀ e ∈ X.tlsdescCalls, C.length ≤ e.1 := by
    intro e he
    have he' : e ∈ (g.canaryCheck ok).tlsdescCalls ++ (g.epilogueFrag last).tlsdescCalls.map
        (fun x => (x.1 + (g.canaryCheck ok).prog.length, x.2)) := he
    rw [hcc, List.nil_append, List.mem_map] at he'
    obtain ⟨x, -, rfl⟩ := he'
    exact Nat.le_add_left _ _
  have hXt : TlsOk X := by
    intro e he
    have he' : e ∈ (g.canaryCheck ok).tlsdescCalls ++ (g.epilogueFrag last).tlsdescCalls.map
        (fun x => (x.1 + (g.canaryCheck ok).prog.length, x.2)) := he
    rw [hcc, List.nil_append, List.mem_map] at he'
    obtain ⟨x, hx, rfl⟩ := he'
    have hx' : x ∈ F.tlsdescCalls := by
      unfold Geometry.epilogueFrag at hx
      split at hx <;> exact hx
    exact hF.2 x hx'
  obtain ⟨E, hI, hE⟩ := items_split hprog (fun e he => (hmem e he).1) htls
  -- The notes after the check and after the return.
  have hA0 : atItems X C.length = exitOpen (!last) ++
      (((F.cfi.filter (·.1 == 0)).map (·.2)).map .cfi ++
        (X.tlsdescCallBuckets[C.length]?.getD []).map .tlsdescCall) := by
    rw [atItems_eq X (by rw [hXlen]; omega), hcfi]
    have := notes_at (n := C.length) L 0
    rw [Nat.zero_add] at this
    rw [this]
    cases last
    · have h0 : F.prog.length ≠ 0 := by omega
      simp [L, exitOpen, h0]
    · simp [L, exitOpen]
  have hR : atItems X X.prog.length = ((F.cfi.filter (·.1 == F.prog.length)).map (·.2)).map .cfi ++
      (if last then [] else [.cfi .restoreState]) ++
      (X.tlsdescCallBuckets[X.prog.length]?.getD []).map .tlsdescCall := by
    rw [atItems_eq X (by omega), hcfi, hXlen, Nat.add_comm C.length]
    rw [notes_at L F.prog.length]
    cases last
    · have h0 : (0 == F.prog.length) = false := by simp; omega
      simp [L, h0]
    · simp [L]
  have hEepi : ∀ x ∈ E, epiItem x = true ∧ retItem x = false ∧
      (∀ l ∈ mentions x, isOkName l = false) ∧ procItem x = false := by
    intro x hx
    rcases hE x hx with ⟨d, hd, rfl⟩ | ⟨k, c, h1, h2, hk, rfl⟩ | ⟨l, hl, rfl⟩
    · have he := (leaveProg_epi cfg).append hP d hd
      have hsafe : (g.leaveProg ++ P).all frameSafe = true := by
        have h1 := g.leaveProg_safe (by rw [geometry_epilogue]; exact cfg.epilogue_noLoop)
        have h2 := retProg_safe g.pacRet
        rw [hret, List.all_append] at h2
        rw [List.all_append, h1]
        simp only [Bool.true_and]
        exact (Bool.and_eq_true _ _).mp h2 |>.1
      refine ⟨he, retItem_of_epi he, fun l hl => ?_, rfl⟩
      rw [mentions_of_safe (List.all_eq_true.mp hsafe d hd)] at hl
      cases hl
    · rcases (hmem _ hk).2 with h | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
      · have := cfi_props h
        exact ⟨this.epi, this.ret, this.men, this.proc⟩
      · simp only at h; omega
      · simp only at h; omega
    · obtain ⟨⟨k, l⟩, hk, rfl⟩ := List.mem_map.mp hl
      have := tls_props (hXt _ hk)
      exact ⟨this.epi, this.ret, this.men, this.proc⟩
  have hrsafe : mentions (.kraken (.instr r)) = [] := by
    refine mentions_of_safe (List.all_eq_true.mp (retProg_safe g.pacRet) _ ?_)
    rw [hret]; simp
  have hN : ∀ k, ∀ x ∈ ((F.cfi.filter (·.1 == k)).map (·.2)).map Item.cfi, NoteProps x := by
    intro k x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact cfi_props (notes_noBound hF k c hc)
  have hT : ∀ k : Nat, ∀ x ∈ (X.tlsdescCallBuckets[k]?.getD []).map Item.tlsdescCall,
      NoteProps x := by
    intro k x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    exact tls_props (hXt _ (mem_tlsBuckets hl))
  refine ⟨?_, ?_, ?_⟩
  · -- the window
    have hw : Window (Emit.items C ++ atItems X C.length ++ E)
        (atItems X X.prog.length ++ exitTail last) sl := by
      rw [hA0, hR]
      refine ⟨[], ok, !last, ((F.cfi.filter (·.1 == 0)).map (·.2)).map .cfi ++
        (X.tlsdescCallBuckets[C.length]?.getD []).map .tlsdescCall ++ E, by simp [checkItems, C],
        hok, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact (hN 0 x hx).epi
        · exact (hT _ x hx).epi
        · exact (hEepi x hx).1
      · cases last
        · refine ⟨((F.cfi.filter (·.1 == F.prog.length)).map (·.2)).map .cfi,
            (X.tlsdescCallBuckets[X.prog.length]?.getD []).map .tlsdescCall, by simp [exitTail,
            exitClose], fun x hx => (hN _ x hx).note⟩
        · refine ⟨((F.cfi.filter (·.1 == F.prog.length)).map (·.2)).map .cfi ++
            (X.tlsdescCallBuckets[X.prog.length]?.getD []).map .tlsdescCall, [],
            by simp [exitTail, exitClose], fun x hx => ?_⟩
          rcases List.mem_append.mp hx with hx | hx
          · exact (hN _ x hx).note
          · exact (hT _ x hx).note
    rw [hI, List.append_assoc _ _ (exitTail last), List.cons_append]
    refine wins_last hw ?_ ?_
    · refine (((canaryCheckProg_noRet sl ok).items).append fun x hx => ?_).append
        fun x hx => (hEepi x hx).2.1
      rcases mem_atItems hx with ⟨c, -, rfl⟩ | ⟨l, -, rfl⟩ <;> rfl
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases mem_atItems hx with ⟨c, -, rfl⟩ | ⟨l, -, rfl⟩ <;> rfl
      · cases last <;> simp [exitTail] at hx <;> subst hx <;> rfl
  · intro x hx
    rcases mem_items hx with ⟨d, -, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨l, -, rfl⟩
    · rfl
    · obtain ⟨⟨k, c⟩, hk, rfl⟩ := List.mem_map.mp hc
      exact hproc _ ⟨k, hk⟩
    · rfl
  · rw [hI, List.append_assoc, List.append_assoc]
    refine (checkItems_refsOk sl ok).append (OkFree.refsOk fun x hx l hl => ?_)
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | hx | rfl | hx
    · rcases mem_atItems hx with ⟨c, -, rfl⟩ | ⟨l', hl', rfl⟩
      · cases hl
      · exact (tls_props (hXt _ hl')).men l hl
    · exact (hEepi x hx).2.2.1 l hl
    · rw [hrsafe] at hl; cases hl
    · rcases mem_atItems hx with ⟨c, -, rfl⟩ | ⟨l', hl', rfl⟩
      · cases hl
      · exact (tls_props (hXt _ hl')).men l hl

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
theorem plain_items {f : Fragment} (hr : NoRet f.prog) (hp : NoBound f)
    (hm : ∀ d ∈ f.prog, ∀ l ∈ mentions (.kraken d), isOkName l = false) :
    RetFree f.items ∧ (∀ x ∈ f.items, procItem x = false) ∧ OkFree f.items := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases mem_items hx with ⟨d, hd, rfl⟩ | hn
    · exact hr d hd
    · exact (hn.props hp).ret
  · rcases mem_items hx with ⟨d, hd, rfl⟩ | hn
    · rfl
    · exact (hn.props hp).proc
  · rcases mem_items hx with ⟨d, hd, rfl⟩ | hn
    · exact hm d hd
    · exact (hn.props hp).men

/-- **The signing**: no return, no procedure bound, no reserved label. -/
theorem sign_plain (p : Option PacRet) :
    RetFree (signFrag p).items ∧ (∀ x ∈ (signFrag p).items, procItem x = false) ∧
      OkFree (signFrag p).items := by
  refine plain_items ?_ (noBound_signFrag p) ?_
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
  refine plain_items (enterProg_noRet g _) (noBound_enter g _) ?_
  intro d hd l hl
  rw [mentions_of_safeIn (List.all_eq_true.mp (g.enterProg_safeIn _) d hd) l hl]
  exact isOkName_probeLabel name

/-! ### The prologue's items -/

/-- Code of the prologue's kinds (`proItem`). -/
def ProCode (C : Code) : Prop := ∀ d ∈ C, proItem (.kraken d) = true

theorem ProCode.append {A B : Code} (ha : ProCode A) (hb : ProCode B) : ProCode (A ++ B) := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact ha d hd
  · exact hb d hd

theorem one_pro {d : Directive} (h : proItem (.kraken d) = true) : ProCode [d] := by
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  exact h

theorem nil_pro : ProCode [] := nofun

theorem movInto_pro (n : Nat) : ProCode (movInto .X16 n) := by
  intro d hd
  unfold movInto at hd
  split at hd
  · cases hd
  · simp only [List.mem_cons, List.mem_map] at hd
    rcases hd with rfl | ⟨_, -, rfl⟩ <;> rfl

theorem subSp_pro (a : Adjust) : ProCode (subSp a) := by
  cases a with
  | none => simp only [subSp]; exact nil_pro
  | imm n => exact one_pro rfl
  | shifted hi lo =>
    intro d hd
    simp only [subSp, List.mem_cons] at hd
    rcases hd with rfl | hd
    · rfl
    · split at hd
      · cases hd
      · simp only [List.mem_singleton] at hd; subst hd; rfl
  | reg n => exact (movInto_pro _).append (one_pro rfl)

theorem realignProg_pro (a : Adjust) (k : Nat) : ProCode (realignProg a k) := by
  refine ProCode.append ?_ (one_pro rfl)
  cases a with
  | none => exact one_pro rfl
  | imm n => exact one_pro rfl
  | shifted hi lo =>
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · rfl
    · split at hd
      · cases hd
      · simp only [List.mem_singleton] at hd; subst hd; rfl
  | reg n => exact (movInto_pro _).append (one_pro rfl)

/-- **A prologue step's code is of the prologue's kinds**, with a probe loop label. -/
theorem stepProg_pro {lbl : Kraken.Label} (hl : isProbeName lbl = true) {s : Step}
    (hs : s.IsPro) : ProCode (stepProg lbl s) := by
  cases s with
  | pushRecord n => exact one_pro rfl
  | down n => exact subSp_pro _
  | setFp => exact one_pro rfl
  | realign a k => exact realignProg_pro a k
  | probe => exact one_pro rfl
  | probeLoop q =>
    refine (movInto_pro _).append ?_
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact hl
    · rfl
    · rfl
    · rfl
    · show isRegZr .X16 (xz .X16) && isProbeName lbl = true
      rw [hl]; rfl
  | fromFp | up _ | popRecord _ => exact absurd hs id

theorem storesProg_pro (depth : Nat) (regs : List (XReg × Nat × List CfiDirective)) :
    ProCode (storesProg depth regs).prog := by
  intro d hd
  simp only [storesProg, concat_prog, List.mem_flatMap, List.mem_map] at hd
  obtain ⟨f, ⟨⟨⟨a, ka, ca⟩, b⟩, -, rfl⟩, hd⟩ := hd
  cases b with
  | none => simp [piece] at hd; subst hd; rfl
  | some b => obtain ⟨b, kb, cb⟩ := b; simp [piece] at hd; subst hd; rfl

theorem isProbeName_probeLabel (name : String) : isProbeName (probeLabel name) = true := by
  obtain ⟨t, ht⟩ := frameLabel_toList probePrefix name
  unfold isProbeName probeLabel
  rw [ht, List.isPrefixOf_iff_prefix]
  exact List.prefix_append _ _

/-- **The prologue's code is of the prologue's kinds.** -/
theorem enterProg_pro (cfg : FrameConfig) {lbl : Kraken.Label} (hl : isProbeName lbl = true) :
    ProCode ((geometry cfg).enterProg lbl) := by
  have hpro := cfg.prologue_isPro
  rw [Geometry.enterProg_eq]
  have hs : ProCode (geometry cfg).saveProg.prog := storesProg_pro _ _
  have hg : ProCode (geometry cfg).gpSaveProg.prog := storesProg_pro _ _
  rw [geometry_prologue]
  split
  · exact hs.append hg
  · rename_i s rest heq
    rw [heq] at hpro
    refine (stepProg_pro hl (hpro s List.mem_cons_self)).append (hs.append (hg.append ?_))
    intro d hd
    obtain ⟨s', hs', hd⟩ := List.mem_flatMap.mp hd
    exact stepProg_pro hl (hpro s' (List.mem_cons_of_mem _ hs')) d hd

theorem pro_items {f : Fragment} (hpro : ProCode f.prog) (hp : NoBound f) :
    ∀ x ∈ f.items, proItem x = true := by
  intro x hx
  rcases mem_items hx with ⟨d, hd, rfl⟩ | hn
  · exact hpro d hd
  · exact (hn.props hp).pro

/-- **The signing's and the prologue's items are prologue items.** -/
theorem head_pro (cfg : FrameConfig) (name : String) :
    ∀ x ∈ (signFrag cfg.pacRet).items ++ ((geometry cfg).enter (probeLabel name)).items,
      proItem x = true := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · refine pro_items ?_ (noBound_signFrag cfg.pacRet) x hx
    rcases cfg.pacRet with _ | _ | _ <;> simp only [signFrag, signProg] <;>
      first | exact nil_pro | exact one_pro rfl
  · exact pro_items (f := (geometry cfg).enter (probeLabel name))
      (enterProg_pro cfg (isProbeName_probeLabel name))
      (noBound_enter (geometry cfg) _) x hx

/-! ## What `Frame.functionWith` emits (`functionWith_eq`, `AArch64Asm.Frame.Bti`) -/

theorem checked_cfg_eq {cfg : FrameConfig} {c : CheckedFrameConfig} (h : cfg.checked = .ok c) :
    c.cfg = cfg := by
  unfold FrameConfig.checked at h
  split at h
  · cases h; rfl
  · cases h

/-! ## The body -/

/-- **A directive of a code part names no reserved skip label**: `directiveProblem` refuses a
mention of a reserved prefix (`reservedMention`), and a definition of one; a code part has no
data words. -/
theorem directiveProblem_okFree {cx : FnPart.Ctx} {br : Bool} {d : Directive}
    (h : FnPart.directiveProblem cx br d = none) :
    ∀ l ∈ mentions (.kraken d), isOkName l = false := by
  cases d with
  | instr i =>
    cases hr : FnPart.reservedMention (.instr i) with
    | none =>
      intro l hl
      have := List.find?_eq_none.mp hr l hl
      simp only [FnPart.isReservedName, Bool.or_eq_true, not_or, Bool.not_eq_true] at this
      exact this.2
    | some l =>
      exfalso
      simp only [FnPart.directiveProblem, hr] at h
      repeat' split at h
      all_goals simp at h
  | label l => intro _ hl; simp [mentions, Directive.usedLabels, Directive.usedSymbols] at hl
  | byteArray _ => simp [FnPart.directiveProblem] at h
  | word _ _ => simp [FnPart.directiveProblem] at h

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

/-- A code part's TLS-descriptor call markers name no reserved label. -/
theorem markProblem_tls {f : Fragment} (h : FnPart.markProblem f = none) : TlsOk f := by
  intro e he
  cases hr : FnPart.isReservedName e.2 with
  | false =>
    simp only [FnPart.isReservedName, Bool.or_eq_false_iff] at hr
    exact hr.2
  | true =>
    exfalso
    obtain ⟨e', he'⟩ : ∃ e', f.tlsdescCalls.find? (FnPart.isReservedName ·.2) = some e' := by
      cases hfd : f.tlsdescCalls.find? (FnPart.isReservedName ·.2) with
      | none => exact absurd hr (by simpa using List.find?_eq_none.mp hfd e he)
      | some e' => exact ⟨e', rfl⟩
    unfold FnPart.markProblem at h
    split at h
    · cases h
    · rw [he'] at h
      simp at h

/-- A code part has no CFI. -/
theorem markProblem_cfi {f : Fragment} (h : FnPart.markProblem f = none) : f.cfi = [] := by
  unfold FnPart.markProblem at h
  split at h
  · cases h
  · rename_i hc
    cases hf : f.cfi with
    | nil => rfl
    | cons e _ => exact absurd hf (hc e.1 e.2 _)

/-- **A code part**: no return, no procedure bound, and no reserved label. -/
theorem code_ok {cx : FnPart.Ctx} {br : Bool} {f : Fragment} {sl : CanarySlot}
    (h : (f.prog.findSome? (FnPart.directiveProblem cx br)).or (FnPart.markProblem f) = none) :
    TailOk sl f.items ∧ RefsOk f.items := by
  rw [Option.or_eq_none_iff, List.findSome?_eq_none_iff] at h
  have hc := markProblem_cfi h.2
  obtain ⟨hr, hp, ho⟩ := plain_items (fun d hd => directiveProblem_noRet (h.1 d hd))
    ⟨fun q hq => (by rw [hc] at hq; cases hq), markProblem_tls h.2⟩
    (fun d hd => directiveProblem_okFree (h.1 d hd))
  exact ⟨tailOk_of_plain hr hp, ho.refsOk⟩

/-! ### The dynamic area's parts -/

/-- Code whose every directive is no return, by evaluation. -/
theorem NoRet.of_all {C : Code} (h : C.all (fun d => !retItem (.kraken d)) = true) : NoRet C :=
  fun d hd => by simpa using List.all_eq_true.mp h d hd

theorem prep_noRet (size : DynSize) : NoRet size.prep := by
  cases size
  · exact .of_all rfl
  · exact movInto_noRet _ _

theorem subsOut_noRet (O : Nat) : NoRet (subsOut O) := by
  unfold subsOut
  split
  · exact .of_all rfl
  · exact (movInto_noRet _ _).append (.of_all rfl)

theorem dynResult_noRet (O : Nat) (dst : XReg) : NoRet (dynResult O dst) := by
  unfold dynResult
  split
  · exact .of_all rfl
  · exact (movInto_noRet _ _).append (.of_all rfl)

theorem dynAllocProg_noRet (size : DynSize) (k O : Nat) (lbl : String) (dst : XReg) :
    NoRet (dynAllocProg size k O lbl ++ dynResult O dst) := by
  unfold dynAllocProg dynCheck dynDescent
  exact (((((prep_noRet size).append (.of_all rfl)).append (subsOut_noRet O)).append
    (.of_all rfl)).append (.of_all rfl)).append (dynResult_noRet O dst)

theorem fpBelowX17_noRet (m : Nat) : NoRet (fpBelowX17 m) :=
  (movInto_noRet _ _).append (.of_all rfl)

theorem markProg_noRet (m : Nat) : NoRet (markProg m) := by
  have : markProg m = [addImm (xs .X16) spReg 0] ++ storeMark m := rfl
  rw [this]
  refine NoRet.append (.of_all rfl) ?_
  unfold storeMark
  split
  · exact .of_all rfl
  · exact (fpBelowX17_noRet m).append (.of_all rfl)

theorem releaseProg_noRet (m : Nat) (lbl : String) : NoRet (releaseProg m lbl) := by
  unfold releaseProg
  refine NoRet.append ?_ (.of_all rfl)
  unfold loadMark
  split
  · exact .of_all rfl
  · exact (fpBelowX17_noRet m).append (.of_all rfl)

/-- **What `dynProblem` passing gives**: the builder's code, and a fragment with no CFI, no
TLS-descriptor call marker and no mention of a reserved label. -/
theorem dynProblem_props {cx : FnPart.Ctx} {what : String} {lbl : Option String}
    {built : Except String Fragment} {f : Fragment}
    (h : FnPart.dynProblem cx what lbl built f = none) :
    (∃ f', built = .ok f' ∧ f'.prog = f.prog) ∧ f.cfi = [] ∧ f.tlsdescCalls = [] ∧
      ∀ d ∈ f.prog, FnPart.reservedMention d = none := by
  cases built with
  | error e => simp [FnPart.dynProblem] at h
  | ok f' =>
    simp only [FnPart.dynProblem] at h
    have hp : f'.prog = f.prog := by
      by_cases hp : f'.prog = f.prog
      · exact hp
      · simp [hp] at h
    have hcl : f'.clobbers = f.clobbers := by
      by_cases hcl : f'.clobbers = f.clobbers
      · exact hcl
      · simp [hp, hcl] at h
    refine ⟨⟨f', rfl, hp⟩, ?_, ?_, ?_⟩
    · cases hc : f.cfi with
      | nil => rfl
      | cons e t => simp [hp, hcl, hc] at h
    · cases ht : f.tlsdescCalls with
      | nil => rfl
      | cons e t => cases hc : f.cfi <;> simp [hp, hcl, hc, ht] at h
    · intro d hd
      cases hr : f.prog.findSome? FnPart.reservedMention with
      | none => exact List.findSome?_eq_none_iff.mp hr d hd
      | some l =>
        cases h1 : Option.filter (fun l => !Names.isLocalLabel l) lbl <;>
          cases h2 : Option.filter (fun l => isProbeName l || isOkName l) lbl <;>
          cases hc : f.cfi <;> cases ht : f.tlsdescCalls <;> simp [hp, hcl, hc, ht, hr, h1, h2] at h

/-- A dynamic-area part's fragment. -/
def dynFrag? : FnPart → Option Fragment
  | .dynAlloc _ _ _ _ f | .alloca _ _ _ _ f | .mark _ f | .release _ _ f => some f
  | _ => none

/-- **A dynamic-area part** (protected or not): no return, no procedure bound, and no reserved
label. Its code is the frame's own (`dynAllocProg`, `markProg`, `releaseProg`), with no return,
and `dynProblem` refuses CFI, markers and a mention of a reserved label. -/
theorem dynPart_ok {cfg : FrameConfig} {name : String} {parts : List FnPart} {p : FnPart}
    {f : Fragment} (hn : p.problem? (FnPart.Ctx.of cfg name parts) = none)
    (hf : dynFrag? p = some f) {sl : CanarySlot} :
    TailOk sl f.items ∧ RefsOk f.items := by
  have H : ∃ what lbl built, FnPart.dynProblem (FnPart.Ctx.of cfg name parts) what lbl built f =
      none ∧ ∀ f', built = .ok f' → NoRet f'.prog := by
    cases p with
    | code _ | dispatch _ _ | earlyReturn => cases hf
    | dynAlloc size dst lbl la f₀ =>
      cases hf
      refine ⟨_, _, _, hn, fun f' hb => ?_⟩
      rw [(dynAlloc_ok (cfg := cfg) hb).1]
      exact dynAllocProg_noRet _ _ _ _ _
    | alloca size dst lbl la f₀ =>
      cases hf
      refine ⟨_, _, _, hn, fun f' hb => ?_⟩
      rw [(dynAlloc_ok (alloca_ok (cfg := cfg) hb).2).1]
      exact dynAllocProg_noRet _ _ _ _ _
    | mark i f₀ =>
      cases hf
      unfold FnPart.problem? at hn
      refine ⟨_, _, _, hn, fun f' hb => ?_⟩
      rw [(mark_ok (cfg := cfg) hb).1]
      exact markProg_noRet _
    | release i lbl f₀ =>
      cases hf
      unfold FnPart.problem? at hn
      refine ⟨_, _, _, hn, fun f' hb => ?_⟩
      rw [(release_ok (cfg := cfg) hb).1]
      exact releaseProg_noRet _ _
  obtain ⟨_, _, _, hd, hnr⟩ := H
  obtain ⟨⟨f', hb, he⟩, hc, ht, hm⟩ := dynProblem_props hd
  obtain ⟨hr, hp, ho⟩ := plain_items (he ▸ hnr f' hb)
    ⟨fun q hq => (by rw [hc] at hq; cases hq), fun q hq => (by rw [ht] at hq; cases hq)⟩
    (fun d hd l hl => by
      have := List.find?_eq_none.mp (hm d hd) l hl
      simp only [FnPart.isReservedName, Bool.or_eq_true, not_or, Bool.not_eq_true] at this
      exact this.2)
  exact ⟨tailOk_of_plain hr hp, ho.refsOk⟩

theorem nil_ok (sl : CanarySlot) :
    TailOk sl (#[] : Array Item).toList ∧ RefsOk (#[] : Array Item).toList :=
  ⟨tailOk_of_plain (fun _ h => by cases h) (fun _ h => by cases h),
    OkFree.refsOk fun _ h => by cases h⟩

/-- **The body's items**, each part's and each early exit's, are a protected procedure's code
after its canary store, and name the skip labels only in their checks. -/
theorem body_ok {cfg : FrameConfig} (hp : cfg.stackProtector = true)
    {name : String} {parts : List FnPart}
    (hprob : ∀ p ∈ parts, p.problem? (FnPart.Ctx.of cfg name parts) = none) :
    TailOk (cfg.canarySlot) (bodyItems (geometry cfg) name parts).1.toList ∧
      RefsOk (bodyItems (geometry cfg) name parts).1.toList := by
  suffices H : ∀ ps : List FnPart, (∀ p ∈ ps, p ∈ parts) → ∀ (acc : Array Item) (n : Nat),
      TailOk (cfg.canarySlot) acc.toList ∧ RefsOk acc.toList →
      TailOk (cfg.canarySlot) (ps.foldl (bodyStep (geometry cfg) name) (acc, n)).1.toList ∧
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
    cases p with
    | code f =>
      have := code_ok (sl := cfg.canarySlot) (hprob _ hpp)
      simp only [foldl_push_toList]
      exact ⟨h.1.append this.1, h.2.append this.2⟩
    | dynAlloc _ _ _ _ f | alloca _ _ _ _ f | mark _ f | release _ _ f =>
      have := dynPart_ok (sl := cfg.canarySlot) (hprob _ hpp) rfl
      simp only [foldl_push_toList]
      exact ⟨h.1.append this.1, h.2.append this.2⟩
    | dispatch f ts =>
      have hq := hprob _ hpp
      simp only [FnPart.problem?] at hq
      split at hq
      · cases hq
      have := code_ok (sl := cfg.canarySlot) (Option.or_eq_none_iff.mp hq).2
      simp only [foldl_push_toList]
      exact ⟨h.1.append this.1, h.2.append this.2⟩
    | earlyReturn =>
      obtain ⟨hw, hpr, hrf⟩ := exit_ok hp (isOkName_okLabel name n) false
      have ht : TailOk (cfg.canarySlot)
          ((geometry cfg).exitFrag (okLabel name n) false).items :=
        ⟨hpr, by simpa [exitTail] using hw⟩
      simp only [foldl_push_toList]
      exact ⟨h.1.append ht, h.2.append hrf⟩

/-! ## The function -/

theorem okFree_of_items {L : List Item} (h : ∀ x ∈ L, mentions x = []) : OkFree L := by
  intro x hx l hl
  rw [h x hx] at hl
  cases hl

/-- **The entry pad** (`entryPad`: `bti c` or nothing): no return, no procedure bound, no
reserved label, and prologue items. -/
theorem pad_props (opts : FnOptions) (p : Option PacRet) :
    RetFree (entryPad opts p) ∧ (∀ x ∈ entryPad opts p, procItem x = false) ∧
      OkFree (entryPad opts p) ∧ ∀ x ∈ entryPad opts p, proItem x = true := by
  unfold entryPad
  split
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x hx <;> simp only [List.mem_singleton] at hx <;> subst hx
    · rfl
    · rfl
    · intro l hl; simp [mentions, Bti.btiC, Directive.usedLabels, Directive.usedSymbols,
        Instr.usedLabels, Operation.usedLabels, Operation.usedSymbols] at hl
    · rfl
  · exact ⟨nofun, nofun, nofun, nofun⟩

/-- **A protected function `Frame.functionWith` emits meets the specification's item clauses**,
with any options: every return is guarded, and the skip labels are named only by their checks'
`b.eq`. -/
theorem function_ok {cfg : FrameConfig} {name : String} {parts : List FnPart} {opts : FnOptions}
    {items : List Item} (hf : functionWith cfg name parts opts = .ok items)
    (hp : cfg.stackProtector = true) : RetsOk items ∧ RefsOk items := by
  obtain ⟨c, hc, hprob, rfl⟩ := functionWith_eq hf
  simp only [FnPart.Ctx.of, DynCtx.of_g]
  have hv : cfg.valid = true := checked_cfg_eq hc ▸ c.valid
  have hco : cfg.canarySlot.Fits := by
    unfold FrameConfig.canarySlot
    split
    · trivial
    · show cfg.canaryOff < 2 ^ 64
      have := cfg.valid_N hv
      have := cfg.canary_top hp
      have : cfg.N = cfg.P + cfg.A_b := rfl
      omega
  have hst : (geometry cfg).canaryStore.items = storeItems (cfg.canarySlot) := by
    have : (geometry cfg).canaryStore =
        { prog := canaryStoreProg (cfg.canarySlot), clobbers := storeClobbers } := by
      simp [Geometry.canaryStore, hp, geometry_canarySlot hp]
    rw [this, items_of_nil rfl rfl]
    rfl
  obtain ⟨hpr, -, hpo, hpp⟩ := pad_props opts cfg.pacRet
  obtain ⟨hsr, -, hso⟩ := sign_plain cfg.pacRet
  obtain ⟨her, -, heo⟩ := enter_plain (geometry cfg) name
  obtain ⟨hbt, hbr⟩ := body_ok hp hprob
  obtain ⟨hxw, hxp, hxr⟩ := exit_ok hp (isOkName_okLabel name (bodyItems (geometry cfg) name parts).2)
    true
  rw [hst]
  refine ⟨?_, ?_⟩
  · have e : [Item.kraken (A := aarch64) (.label name), .cfi .startproc] ++ entryPad opts cfg.pacRet ++
        (signFrag cfg.pacRet).items ++ ((geometry cfg).enter (probeLabel name)).items ++
        storeItems (cfg.canarySlot) ++ (bodyItems (geometry cfg) name parts).1.toList ++
        ((geometry cfg).exitFrag (okLabel name (bodyItems (geometry cfg) name parts).2)).items ++
          [.cfi .endproc] =
        [Item.kraken (.label name)] ++ .cfi .startproc :: ((entryPad opts cfg.pacRet ++
          ((signFrag cfg.pacRet).items ++ ((geometry cfg).enter (probeLabel name)).items)) ++
          storeItems (cfg.canarySlot)) ++
        (((bodyItems (geometry cfg) name parts).1.toList ++
          ((geometry cfg).exitFrag (okLabel name (bodyItems (geometry cfg) name parts).2)).items) ++
          [.cfi .endproc]) := by simp
    rw [e]
    refine retsOk_proc hco (fun x hx => ?_) (hpr.append (hsr.append her))
      (fun x hx => ?_) (fun x hx => ?_) ?_
    · simp only [List.mem_singleton] at hx; subst hx; rfl
    · rcases List.mem_append.mp hx with hx | hx
      · exact hpp x hx
      · exact head_pro cfg name x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hbt.1 x hx
      · exact hxp x hx
    · rw [List.append_assoc]
      exact hbt.2.append hxw
  · refine (((((((okFree_of_items ?_).refsOk.append hpo.refsOk).append hso.refsOk).append
      heo.refsOk).append (okFree_of (canaryStoreProg_okFree _)).refsOk).append hbr).append
      hxr).append (okFree_of_items ?_).refsOk
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    · intro x hx
      simp only [List.mem_singleton] at hx; subst hx; rfl

end ProtGen

end AArch64Asm.Frame

namespace AArch64Asm.Protector

open AArch64Asm.Frame AArch64Asm.Frame.ProtGen

/-- **A piece of a section the stack-protector check accepts**: a function `Frame.functionWith`
emits with `FrameConfig.stackProtector`, under any options, or items with no return that name no
skip label (data, or code that does not return, such as a function without a frame's
epilogue). -/
def ProtPiece (L : List Item) : Prop :=
  (∃ cfg name parts opts, functionWith cfg name parts opts = .ok L ∧
    cfg.stackProtector = true) ∨ (RetFree L ∧ OkFree L)

theorem flatten_ok : ∀ {ls : List (List Item)}, (∀ L ∈ ls, ProtPiece L) →
    RetsOk ls.flatten ∧ RefsOk ls.flatten
  | [], _ => ⟨fun pre i post h => by simp at h, fun pre it post h => by simp at h⟩
  | L :: ls, h => by
    have ih := flatten_ok fun L' hL' => h L' (List.mem_cons_of_mem _ hL')
    have hL : RetsOk L ∧ RefsOk L := by
      rcases h L List.mem_cons_self with ⟨cfg, name, parts, opts, hf, hp⟩ | ⟨hr, ho⟩
      · exact function_ok hf hp
      · exact ⟨hr.retsOk, ho.refsOk⟩
    rw [List.flatten_cons]
    exact ⟨hL.1.append ih.1, hL.2.append ih.2⟩

/-- **Generated protected functions pass the stack-protector check** (milestone 21, step 21.11):
a program each of whose sections is a sequence of pieces the check accepts (`ProtPiece`: in
particular, functions `Frame.functionWith` emits with `FrameConfig.stackProtector`, with or
without the BTI entry pad), and whose `__stack_chk_fail` is an imported global function
(`FailImport`), has no `protectorIssues`, so it meets `ProtectorSpec`
(`protectorIssues_eq_nil_iff`). -/
theorem protectorIssues_function {p : Program}
    (h : ∀ s ∈ p.sections, ∃ ls : List (List Item), s.items = ls.flatten ∧ ∀ L ∈ ls, ProtPiece L)
    (hn : FailImport p.symbols) :
    protectorIssues p = [] := by
  refine (protectorIssues_eq_nil_iff p).mpr ⟨fun s hs _ pre i post hi hr => ?_,
    fun s hs pre it post hi => ?_, fun _ => hn⟩
  · obtain ⟨ls, he, hl⟩ := h s hs
    exact (flatten_ok hl).1 pre i post (he ▸ hi) hr
  · obtain ⟨ls, he, hl⟩ := h s hs
    exact (flatten_ok hl).2 pre it post (he ▸ hi)

end AArch64Asm.Protector
