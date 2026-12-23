/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.PacGen

/-!
# The PAC check passes generated code

Milestone 21, step 21.10b: **`pacIssues_functionWith`**, that `Pac.pacIssues` is empty for a
program of functions `Frame.functionWith` emits with `pacRet` (`.adjacent` or `.combined`, under
any options, `bti` included), whose bodies meet the body predicate (`GeneratedPac`, `PacBody`).
The premises (`PacProgram`) are the program's: each code section a run of chunks
(`PacChunk`): generated functions whose emitted frame labels are no callable entry (the probe
loop's, if any, and the canary checks', if any, which also name no symbol without a callable
binding: `GenFn`), and single labels `l` with `Ctx.entry l = false` anywhere among them (a size
label, `.Lend` of `.size f, .Lend - f`, is one); no writable code section; labels defined once;
and the other sections' items, except at verified table slots, of the operand forms. The check
is unchanged: its fixpoint (decision 30) is not replaced by the proof's typing, and
`pacIssues_sound` gives `PacSpec` from the result.

The proof:
* **items** (`gen_items`): a function's items are directives and notes (`fnItems_dn`), so no
  alignment pads it (`codePads_nil`); its directives are the frame's own (`frB`) or a user
  part's (`fnDirs_cls`), so none is data (`frB_data`, and `Frame.function`'s refusal of data in a
  code part, `userPart_data`) and each has the operand forms (`frB_refs`, `PacBody.refs`);
* **a section entry** (`entryIssues_gen`): its functions' chains (`fnChain_exists`) and its
  size labels' (`deadSeg_ok`, a label no state reaches) make one chain (`SecChain`,
  `secChain_of`), whose typing `Gen.chain_valid` gives
  `PacFix.entryIssues_nil`'s premises, the label typing the segments' (`labOf`, one segment per
  label since the program defines each once);
* **the program**: no label defined twice (`dupLabels_nil`), no operand-form issue, no writable
  code section.

Tail calls are not among the shapes: `Frame.function` refuses a branch out of the body
(`FnPart.targetProblem`), so a generated function leaves only through its exits. With `bti`,
`paciasp` is the entry pad (`Frame.entryPad` adds nothing).
-/

@[expose] public section

open VerifiedAsm
open Kraken.AArch64

namespace AArch64Asm.Pac.Gen

open Frame BtiGen

/-! ## A function's items -/

/-- An item a generated function emits: a directive, or a note (`.cfi`, a TLS descriptor
call's marker) that occupies no bytes. -/
def DirOrNote (it : Item) : Prop := (∃ d, it = .kraken d) ∨ note it = true

theorem itemsFrom_dn (f : Fragment) :
    ∀ (ds : List Directive) (k : Nat), ∀ it ∈ itemsFrom f ds k, DirOrNote it
  | [], k => fun it h => .inr (atItems_notes f k it h)
  | d :: ds, k => fun it h => by
    simp only [itemsFrom, List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    · exact .inr (atItems_notes f k it h)
    · exact .inl ⟨d, rfl⟩
    · exact itemsFrom_dn f ds (k + 1) it h

theorem frag_dn (f : Fragment) : ∀ it ∈ f.items, DirOrNote it := by
  rw [items_eq]; exact itemsFrom_dn f f.prog 0

theorem bodyItems_dn (g : Geometry) (name : String) :
    ∀ (ps : List FnPart) (acc : Array Item) (n : Nat), (∀ it ∈ acc.toList, DirOrNote it) →
      ∀ it ∈ (ps.foldl (bodyStep g name) (acc, n)).1.toList, DirOrNote it
  | [], _, _, h => h
  | p :: ps, acc, n, h => by
    rw [List.foldl_cons]
    cases p <;> simp only [bodyStep] <;> refine bodyItems_dn g name ps _ _ ?_ <;>
      rw [foldl_push_toList] <;> intro it hit <;> rcases List.mem_append.mp hit with hit | hit <;>
      first | exact h it hit | exact frag_dn _ it hit

/-- **A generated function's items** are directives and notes. -/
theorem fnItems_dn {cfg : FrameConfig} {name : String} {parts : List FnPart} {opts : FnOptions}
    {items : List Item} (hp : cfg.pacRet.isSome = true)
    (hf : functionWith cfg name parts opts = .ok items) : ∀ it ∈ items, DirOrNote it := by
  obtain ⟨-, -, -, rfl⟩ := functionWith_eq hf
  have hpad : entryPad opts cfg.pacRet = [] := by
    simp [entryPad, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.mp hp]
  rw [hpad]
  have hb := bodyItems_dn (FnPart.Ctx.of cfg name parts).dyn.g name parts #[] 0 (by simp)
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
  intro it hit
  repeat' rcases hit with hit | hit
  all_goals first
    | exact .inl ⟨_, rfl⟩
    | exact .inr rfl
    | exact frag_dn _ _ hit
    | exact hb _ hit

theorem dn_data {it : Item} (h : DirOrNote it) (hd : ∀ d, it = .kraken d → execData it = false) :
    execData it = false := by
  rcases h with ⟨d, rfl⟩ | h
  · exact hd d rfl
  · cases it <;> simp_all [note, execData]

theorem codePads_go_nil : ∀ (n : Nat) (L : List (Item × Nat)), (∀ x ∈ L, DirOrNote x.1) →
    codePads.go n L = []
  | _, [], _ => rfl
  | n, (it, k) :: L, h => by
    rcases h (it, k) List.mem_cons_self with ⟨d, rfl⟩ | hn
    · exact codePads_go_nil (n + 1) L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    · cases it <;> simp only [note, Bool.false_eq_true] at hn <;>
        exact codePads_go_nil n L (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem codePads_nil {items : List Item} (h : ∀ it ∈ items, DirOrNote it) :
    codePads items = [] :=
  codePads_go_nil 0 _ (fun x hx => h x.1 (List.fst_mem_of_mem_zipIdx hx))

theorem itemLabels_eq : ∀ items : List Item, itemLabels items = labelsOf (dirsOf items)
  | [] => rfl
  | it :: items => by
    have := itemLabels_eq items
    cases it with
    | kraken d =>
      cases d <;> simp_all [itemLabels, labelsOf, dirsOf, codeDirs]
    | _ => simp_all [itemLabels, labelsOf, dirsOf, codeDirs]

theorem mem_dirsOf {items : List Item} {d : Directive} (h : Item.kraken d ∈ items) :
    d ∈ dirsOf items := by
  simp only [dirsOf, codeDirs, List.toList_toArray, List.mem_filterMap]
  exact ⟨_, h, rfl⟩

theorem of_mem_dirsOf {items : List Item} {d : Directive} (h : d ∈ dirsOf items) :
    Item.kraken d ∈ items := by
  simp only [dirsOf, codeDirs, List.toList_toArray, List.mem_filterMap] at h
  obtain ⟨it, hit, he⟩ := h
  cases it <;> simp_all

/-! ## A function's directives -/

/-- A user part's directives meet the part's checks. -/
theorem userPart_dir {cfg : FrameConfig} {name : String} {parts : List FnPart} {q : FnPart}
    {f : Fragment} (hn : q.problem? (FnPart.Ctx.of cfg name parts) = none) (hu : UserPart q f) :
    ∀ d ∈ f.prog, ∃ br, FnPart.directiveProblem (FnPart.Ctx.of cfg name parts) br d = none := by
  intro d hd
  rcases hu with rfl | ⟨ts, rfl⟩
  · simp only [FnPart.problem?, Option.or_eq_none_iff, List.findSome?_eq_none_iff] at hn
    exact ⟨_, hn.1 _ hd⟩
  · simp only [FnPart.problem?] at hn
    split at hn
    · cases hn
    simp only [Option.or_eq_none_iff, List.findSome?_eq_none_iff] at hn
    exact ⟨_, hn.2.1 _ hd⟩

/-- A user part holds no data. -/
theorem userPart_data {cfg : FrameConfig} {name : String} {parts : List FnPart} {q : FnPart}
    {f : Fragment} (hn : q.problem? (FnPart.Ctx.of cfg name parts) = none) (hu : UserPart q f)
    {d : Directive} (hd : d ∈ f.prog) : execData (.kraken d) = false := by
  obtain ⟨br, h⟩ := userPart_dir hn hu d hd
  cases d <;> simp_all [execData, FnPart.directiveProblem]

/-- The directive of a part that is not the user's: the frame's own. -/
theorem dynPart_frB {cfg : FrameConfig} {name : String} {parts : List FnPart} {p : FnPart}
    (hn : p.problem? (FnPart.Ctx.of cfg name parts) = none) {f : Fragment}
    (hf : partFrag? p = some f) (hnc : ∀ f', p ≠ .code f') (hnd : ∀ f' ts, p ≠ .dispatch f' ts) :
    ∀ d ∈ f.prog, frB d = true := by
  rcases dynPart_prog hn hf hnc hnd with ⟨size, k, O, lbl, dst, he⟩ | ⟨m, he⟩ | ⟨m, lbl, he⟩ <;>
    rw [he] <;> apply List.all_eq_true.mp
  · exact dynAllocProg_frB size k O lbl dst
  · exact markProg_frB m
  · exact releaseProg_frB m lbl

/-- **The body's directives**: the frame's own, or a user part's. -/
theorem bodyDirs_cls {cfg : FrameConfig} {name : String} {parts : List FnPart}
    (hok : ∀ p ∈ parts, p.problem? (FnPart.Ctx.of cfg name parts) = none) :
    ∀ (ps A₀ : List FnPart) (n : Nat), parts = A₀ ++ ps →
      ∀ d ∈ bodyDirs (geometry cfg) name n ps, frB d = true ∨
        ∃ A q B f, parts = A ++ q :: B ∧ UserPart q f ∧ d ∈ f.prog
  | [], _, _, _ => fun d h => by simp [bodyDirs] at h
  | p :: ps, A₀, n, he => by
    have he' : parts = (A₀ ++ [p]) ++ ps := by rw [he]; simp
    have hn := hok p (by rw [he]; simp)
    intro d hd
    cases p with
    | code f =>
      rcases List.mem_append.mp hd with hd | hd
      · exact .inr ⟨A₀, _, ps, f, he, .inl rfl, hd⟩
      · exact bodyDirs_cls hok ps _ n he' d hd
    | dispatch f ts =>
      rcases List.mem_append.mp hd with hd | hd
      · exact .inr ⟨A₀, _, ps, f, he, .inr ⟨ts, rfl⟩, hd⟩
      · exact bodyDirs_cls hok ps _ n he' d hd
    | earlyReturn =>
      rcases List.mem_append.mp hd with hd | hd
      · exact .inl (List.all_eq_true.mp (Geometry.exitFrag_frB _ _ _) d hd)
      · exact bodyDirs_cls hok ps _ (n + 1) he' d hd
    | dynAlloc size dst lbl la f =>
      rcases List.mem_append.mp hd with hd | hd
      · exact .inl (dynPart_frB hn rfl (fun _ h => by cases h) (fun _ _ h => by cases h) d hd)
      · exact bodyDirs_cls hok ps _ n he' d hd
    | alloca size dst lbl la f =>
      rcases List.mem_append.mp hd with hd | hd
      · exact .inl (dynPart_frB hn rfl (fun _ h => by cases h) (fun _ _ h => by cases h) d hd)
      · exact bodyDirs_cls hok ps _ n he' d hd
    | mark i f =>
      rcases List.mem_append.mp hd with hd | hd
      · exact .inl (dynPart_frB hn rfl (fun _ h => by cases h) (fun _ _ h => by cases h) d hd)
      · exact bodyDirs_cls hok ps _ n he' d hd
    | release i lbl f =>
      rcases List.mem_append.mp hd with hd | hd
      · exact .inl (dynPart_frB hn rfl (fun _ h => by cases h) (fun _ _ h => by cases h) d hd)
      · exact bodyDirs_cls hok ps _ n he' d hd

/-- **A function's directives**: the frame's own, or a user part's. -/
theorem fnDirs_cls {cfg : FrameConfig} {name : String} {parts : List FnPart}
    (hok : ∀ p ∈ parts, p.problem? (FnPart.Ctx.of cfg name parts) = none) :
    ∀ d ∈ fnDirs cfg name parts, frB d = true ∨
      ∃ A q B f, parts = A ++ q :: B ∧ UserPart q f ∧ d ∈ f.prog := by
  intro d hd
  simp only [fnDirs, headDirs, List.mem_append, List.mem_cons] at hd
  rcases hd with (rfl | hd | hd | hd) | hd | hd
  · exact .inl rfl
  · exact .inl (List.all_eq_true.mp (signProg_frB _) d hd)
  · exact .inl (List.all_eq_true.mp (Geometry.enterProg_frB _ _) d hd)
  · exact .inl (List.all_eq_true.mp (Geometry.canaryStore_frB _) d hd)
  · exact bodyDirs_cls hok parts [] 0 rfl d hd
  · exact .inl (List.all_eq_true.mp (Geometry.exitFrag_frB _ _ _) d hd)

/-- **A generated function's items** hold no data and no alignment, and have the operand
forms. -/
theorem gen_items {cx : Ctx} {items : List Item} (h : GeneratedPac cx items) :
    (∀ it ∈ items, execData it = false) ∧ codePads items = [] ∧
      ∀ it ∈ items, itemRefsOk cx.code it = true := by
  obtain ⟨cfg, name, parts, opts, hp, hf, hpac⟩ := h
  obtain ⟨-, -, hok, -⟩ := functionWith_eq hf
  have hdn := fnItems_dn hp hf
  have hd := dirsOf_functionWith hp hf
  have hcls : ∀ d, Item.kraken d ∈ items → frB d = true ∨
      ∃ A q B f, parts = A ++ q :: B ∧ UserPart q f ∧ d ∈ f.prog := fun d h =>
    fnDirs_cls hok d (hd ▸ mem_dirsOf h)
  refine ⟨fun it hit => dn_data (hdn it hit) (fun d he => ?_), codePads_nil hdn,
    fun it hit => ?_⟩
  · subst he
    rcases hcls d hit with h | ⟨A, q, B, f, he, hu, hm⟩
    · exact frB_data h
    · exact userPart_data (hok q (by rw [he]; simp)) hu hm
  · rcases hdn it hit with ⟨d, rfl⟩ | hn
    · rcases hcls d hit with h | ⟨A, q, B, f, he, hu, hm⟩
      · cases d with
        | instr x => exact frB_refs h _
        | label l => rfl
        | _ => simp [frB] at h
      · cases d with
        | instr x =>
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
          exact hpac.refs A q B f he hu i x hi
        | label l => rfl
        | byteArray _ => rfl
        | word _ _ =>
          have := userPart_data (hok q (by rw [he]; simp)) hu hm; simp [execData] at this
    · cases it <;> simp_all [note, itemRefsOk]

/-! ## A section's chain -/

/-- **Segments of code `D`**: `FnChain`'s facts, for directives `D` that are a run of
functions and size labels. -/
structure SecChain (cx : Ctx) (D : List Directive) (gs : List GSeg) : Prop where
  dirs : gDirs gs = D
  link : LinkedFrom (fun _ => False) gs
  out : ∀ σ, outOf (fun _ => False) gs σ → False
  pass : ∀ g ∈ gs, g.Pass
  join : ∀ g ∈ gs, ∀ l, Kraken.Directive.label l ∈ g.seg.D → ∀ a b, Ok (g.lab l) a →
    Ok (g.lab l) b → Ok (g.lab l) (join a b)
  lf : ∀ g ∈ gs, LoopFree g.seg.D
  seam : ∀ b, SeamFrom b gs
  good : ∀ (ds : Array Directive) (fo : Nat) (L : Kraken.Label → St → Prop),
    Placed ds fo D → (∀ l, Kraken.Directive.label l ∈ D → cx.code l = true) →
    (∀ g ∈ gs, ∀ l, Kraken.Directive.label l ∈ g.seg.D → ∀ σ, L l σ ↔ g.lab l σ) →
    AllAt (fun off g => Placed ds off g.seg.D → SegGood cx ds L off g) fo gs

theorem secChain_nil (cx : Ctx) : SecChain cx [] [] :=
  ⟨rfl, trivial, fun _ h => h, by simp, by simp, by simp, fun _ => trivial,
    fun _ _ _ _ _ _ => trivial⟩

/-- **A generated function** (`GeneratedPac`) whose frame labels it emits are no callable entry:
its probe loop's label, if it has a probe loop, and its canary checks' labels (`ok`), if it has a
stack protector, which the checks branch to, also naming no symbol without a callable
binding. -/
def GenFn (cx : Ctx) (items : List Item) : Prop :=
  ∃ cfg name parts opts, cfg.pacRet.isSome = true ∧
    functionWith cfg name parts opts = .ok items ∧ PacBody cfg name parts cx ∧
    (Item.kraken (.label (probeLabel name)) ∈ items → cx.entry (probeLabel name) = false) ∧
    ∀ n, Item.kraken (.label (okLabel name n)) ∈ items →
      cx.entry (okLabel name n) = false ∧ cx.uncallable (okLabel name n) = false

theorem GenFn.gen {cx : Ctx} {items : List Item} (h : GenFn cx items) : GeneratedPac cx items := by
  obtain ⟨cfg, name, parts, opts, hp, hf, hpac, -⟩ := h
  exact ⟨cfg, name, parts, opts, hp, hf, hpac⟩

/-- **A piece of a code section of generated code**: a generated function, or a label that is no
callable entry (a function's size label, `.size f, .Lend - f`, between or after them). -/
def PacChunk (cx : Ctx) (items : List Item) : Prop :=
  GenFn cx items ∨ ∃ l, items = [.kraken (.label l)] ∧ cx.entry l = false

/-- A label nothing reaches. -/
def deadSeg (l : Kraken.Label) : GSeg :=
  ⟨⟨[.label l], fun _ _ => False⟩, fun _ _ => False, fun _ => False, fun _ => False⟩

/-- **A label no state reaches** as a segment: no callable entry and no edge to it (its typing
empty), the state after it is none. -/
theorem deadSeg_ok {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    {off : Nat} {l : Kraken.Label} {Tn : St → Prop} (hent : cx.entry l = false)
    (hL : ∀ σ, L l σ → False) :
    SegOk cx ds L off (deadSeg l).seg Tn := by
  refine ⟨fun i hi σ hσ => ?_, fun i hi C hC f hf => ?_, fun i hi Hf C hH hC _ => ?_⟩ <;>
    simp only [deadSeg, List.length_singleton, Nat.lt_one_iff] at hi <;> subst hi
  · rcases σ with _ | σ
    · simp only [deadSeg, List.getElem_singleton, RealOk]; split <;> rfl
    · exact hσ.elim
  · rcases hc : C (off + 0) with _ | x
    · simp only [deadSeg, List.getElem_singleton, edgeFlows, hc] at hf
      split at hf
      · cases hf
      · simp only [List.mem_singleton] at hf; subst hf; trivial
    · rw [hc] at hC; exact hC.elim
  · simp only [deadSeg, List.getElem_singleton, flowAtF, Seg.after, List.length_singleton,
      Nat.lt_irrefl, ite_false, hent, Bool.false_eq_true]
    have := hH l
    revert this
    cases Hf l with
    | none => intro; trivial
    | some x => exact fun h => (hL x h).elim

theorem secChain_dead {cx : Ctx} {l : Kraken.Label} (hent : cx.entry l = false) :
    SecChain cx [.label l] [deadSeg l] := by
  refine ⟨rfl, ⟨fun _ h => h, trivial⟩, fun _ h => h, ?_, ?_, ?_, fun b => ?_, ?_⟩
  · simp only [List.mem_singleton]; rintro g rfl
    exact ⟨fun _ _ h => h.elim, fun h => by simp [deadSeg] at h⟩
  · simp only [List.mem_singleton]; rintro g rfl _ _ a b ha hb
    cases a <;> cases b <;> simp_all [Ok, join, deadSeg]
  · simp only [List.mem_singleton]; rintro g rfl
    exact loopFree_of (by simp [deadSeg, subsp1, Frame.subImm, Emit.ins])
  · exact ⟨fun _ => by simp [deadSeg, subsp1, Frame.subImm, Emit.ins], trivial⟩
  · intro ds fo L _ _ hL
    exact ⟨fun _ Tn _ => deadSeg_ok hent (fun σ h =>
      (hL _ List.mem_cons_self l (by simp [deadSeg]) σ).mp h), trivial⟩

theorem secChain_fn {cfg : FrameConfig} {name : String} {parts : List FnPart} {cx : Ctx}
    {gs : List GSeg} (h : FnChain cfg name parts cx gs)
    (hp : Kraken.Directive.label (probeLabel name) ∈ fnDirs cfg name parts →
      cx.entry (probeLabel name) = false)
    (hok : ∀ n, Kraken.Directive.label (okLabel name n) ∈ fnDirs cfg name parts →
      cx.entry (okLabel name n) = false ∧ cx.uncallable (okLabel name n) = false) :
    SecChain cx (fnDirs cfg name parts) gs :=
  ⟨h.dirs, h.link, h.out, h.pass, h.join, h.lf, h.seam, fun ds fo L hpl hc hL =>
    h.good ds fo L hpl hc hok hp hL⟩

theorem secChain_append {cx : Ctx} {D₁ D₂ : List Directive} {gs₁ gs₂ : List GSeg}
    (h₁ : SecChain cx D₁ gs₁) (h₂ : SecChain cx D₂ gs₂) : SecChain cx (D₁ ++ D₂) (gs₁ ++ gs₂) := by
  refine ⟨by rw [gDirs_append, h₁.dirs, h₂.dirs], (linkedFrom_append _ _ _).mpr
      ⟨h₁.link, linkedFrom_mono (fun σ h => (h₁.out σ h).elim) h₂.link⟩,
    fun σ h => h₂.out σ (outOf_mono (fun σ h => (h₁.out σ h).elim) _ σ
      (by rw [outOf_append] at h; exact h)), ?_, ?_, ?_,
    fun b => (seamFrom_append _ _ _).mpr ⟨h₁.seam b, h₂.seam _⟩, ?_⟩
  · intro g hg; rcases List.mem_append.mp hg with hg | hg
    · exact h₁.pass g hg
    · exact h₂.pass g hg
  · intro g hg; rcases List.mem_append.mp hg with hg | hg
    · exact h₁.join g hg
    · exact h₂.join g hg
  · intro g hg; rcases List.mem_append.mp hg with hg | hg
    · exact h₁.lf g hg
    · exact h₂.lf g hg
  · intro ds fo L hpl hc hL
    obtain ⟨hp₁, hp₂⟩ := placed_append hpl
    refine (allAt_append _ _ _ _).mpr ⟨h₁.good ds fo L hp₁ (fun l hl => hc l (by simp [hl]))
      (fun g hg => hL g (by simp [hg])), ?_⟩
    rw [h₁.dirs]
    exact h₂.good ds _ L hp₂ (fun l hl => hc l (by simp [hl])) (fun g hg => hL g (by simp [hg]))

/-- **A run of generated functions and size labels has its chain of segments.** -/
theorem secChain_of {cx : Ctx} :
    ∀ fns : List (List Item), (∀ items ∈ fns, PacChunk cx items) →
      ∃ gs, SecChain cx (dirsOf fns.flatten) gs
  | [], _ => ⟨[], secChain_nil cx⟩
  | items :: fns, h => by
    obtain ⟨gs₂, h₂⟩ := secChain_of fns (fun it hit => h it (List.mem_cons_of_mem _ hit))
    rw [List.flatten_cons, dirsOf_append]
    rcases h items List.mem_cons_self with
      ⟨cfg, name, parts, opts, hp, hf, hpac, hpr, hokl⟩ | ⟨l, rfl, hent⟩
    · obtain ⟨c, hc, hok, -⟩ := functionWith_eq hf
      have hv : cfg.valid = true := by
        unfold FrameConfig.checked at hc
        split at hc
        · rename_i h; simp [FrameConfig.valid, h]
        · cases hc
      obtain ⟨pr, hpr'⟩ := Option.isSome_iff_exists.mp hp
      obtain ⟨gs₁, h₁⟩ := fnChain_exists hpr' hv hok hpac
      refine ⟨gs₁ ++ gs₂, ?_⟩
      rw [dirsOf_functionWith hp hf]
      have hd := dirsOf_functionWith hp hf
      exact secChain_append (secChain_fn h₁ (fun h => hpr (of_mem_dirsOf (hd ▸ h)))
        (fun n h => hokl n (of_mem_dirsOf (hd ▸ h)))) h₂
    · exact ⟨deadSeg l :: gs₂, secChain_append (secChain_dead hent) h₂⟩

/-! ## The program -/

theorem gen_dn {cx : Ctx} {items : List Item} (h : GeneratedPac cx items) :
    ∀ it ∈ items, DirOrNote it := by
  obtain ⟨cfg, name, parts, opts, hp, hf, -⟩ := h
  exact fnItems_dn hp hf

/-- **A chunk's items** hold no data and no alignment, and have the operand forms. -/
theorem chunk_items {cx : Ctx} {items : List Item} (h : PacChunk cx items) :
    ∀ it ∈ items, DirOrNote it ∧ execData it = false ∧ itemRefsOk cx.code it = true := by
  rcases h with h | ⟨l, rfl, -⟩
  · have hg := h.gen
    obtain ⟨h1, -, h3⟩ := gen_items hg
    exact fun it hit => ⟨gen_dn hg it hit, h1 it hit, h3 it hit⟩
  · intro it hit
    simp only [List.mem_singleton] at hit; subst hit
    exact ⟨.inl ⟨_, rfl⟩, rfl, rfl⟩

theorem dupLabels_nil : ∀ {seen : Std.HashSet Kraken.Label} {L : List Kraken.Label}, L.Nodup →
    (∀ x ∈ L, seen.contains x = false) → dupLabels seen L = []
  | _, [], _, _ => rfl
  | seen, l :: ls, hn, hs => by
    obtain ⟨hl, hn⟩ := List.nodup_cons.mp hn
    unfold dupLabels
    rw [hs l List.mem_cons_self]
    refine dupLabels_nil hn (fun x hx => ?_)
    have hx' : (l == x) = false := by
      simp only [beq_eq_false_iff_ne]; rintro rfl; exact hl hx
    simp [Std.HashSet.contains_insert, hx', hs x (List.mem_cons_of_mem _ hx)]

/-- **A code section of generated code has no issues**: its items a run of chunks (`PacChunk`),
its labels defined once and code labels. -/
theorem entryIssues_gen {cx : Ctx} {si : Nat} {s : Section} {fns : List (List Item)}
    (hs : s.items = fns.flatten) (hg : ∀ items ∈ fns, PacChunk cx items)
    (hnd : (itemLabels s.items).Nodup) (hcode : ∀ l ∈ itemLabels s.items, cx.code l = true) :
    entryIssues cx si s = [] := by
  obtain ⟨gs, hc⟩ := secChain_of fns hg
  have hD : dirsOf s.items = gDirs gs := by rw [hs, hc.dirs]
  have hcd : codeDirs s.items = (gDirs gs).toArray := by rw [← hD]; simp [dirsOf]
  have hnd' : (labelsOf (gDirs gs)).Nodup := by rw [← hD, ← itemLabels_eq]; exact hnd
  have hmem : ∀ it ∈ s.items, DirOrNote it ∧ execData it = false := fun it hit => by
    rw [hs] at hit
    obtain ⟨items, hi, hit⟩ := List.mem_flatten.mp hit
    exact ⟨(chunk_items (hg items hi) it hit).1, (chunk_items (hg items hi) it hit).2.1⟩
  rw [← hs] at hc
  have hgood := hc.good (gDirs gs).toArray 0 (labOf gs) (by rw [hD]; exact placed_self _)
    (fun l hl => hcode l (by rw [itemLabels_eq, hD]; exact mem_labelsOf.mpr (hD ▸ hl)))
    (fun g hg l hl σ => labOf_iff hnd' hg hl σ)
  obtain ⟨hv, hreal, hend⟩ := chain_valid cx gs hnd' hc.link hc.out hc.pass hc.join hc.lf
    (hc.seam false) (allAt_imp (fun off g h hp _ => h hp) hgood)
  rw [← hcd] at hv hreal hend
  refine entryIssues_nil cx si s _ hv hreal hend (fun it hit => (hmem it hit).2) ?_
  rw [codePads_nil (fun it hit => (hmem it hit).1)]
  simp

/-- **A program of generated code** (see the module documentation): each code section a run of
functions `Frame.functionWith` emits with `pacRet` whose bodies meet the body predicate in the
program's context, with their frame labels no callable entry (`GenFn`), and labels that are no
callable entry (size labels) between or after them (`PacChunk`); no writable code section;
labels defined once; and the other sections' items, the verified table slots aside, of the
operand forms. -/
structure PacProgram (t : Target) (p : Program) : Prop where
  code : ∀ s ∈ p.sections, s.name.isCode = true → ∃ fns : List (List Item),
    s.items = fns.flatten ∧ ∀ items ∈ fns, PacChunk (Ctx.of t p) items
  noWx : ∀ s ∈ p.sections, s.name.isCode = true → s.name.flags.write = false
  once : (allLabels p).Nodup
  refs : ∀ si s, p.sections[si]? = some s → s.name.isCode = false → ∀ ii it,
    s.items[ii]? = some it → (Ctx.of t p).slot (si, ii) = false →
      itemRefsOk (Ctx.of t p).code it = true

theorem itemLabels_sub {p : Program} {s : Section} (hs : s ∈ p.sections) :
    List.Sublist (itemLabels s.items) (allLabels p) := by
  unfold allLabels
  rw [List.flatMap_def]
  exact List.sublist_flatten_of_mem (List.mem_map_of_mem hs)

theorem code_of_mem {t : Target} {p : Program} {s : Section} (hs : s ∈ p.sections)
    (hc : s.name.isCode = true) {l : Kraken.Label} (hl : l ∈ itemLabels s.items) :
    (Ctx.of t p).code l = true := by
  simp only [Ctx.of, Std.HashSet.contains_ofList, List.contains_iff_mem]
  simp only [codeLabels, List.mem_flatMap]
  exact ⟨s, hs, by simp [hc, hl]⟩

/-- **The PAC check passes every program of generated code** (milestone 21, step 21.10b):
`pacIssues` is empty, so the program has `PacSpec` (`pacIssues_sound`). -/
theorem pacIssues_functionWith {t : Target} {p : Program} (h : PacProgram t p) :
    pacIssues t p = [] := by
  unfold pacIssues
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, List.flatMap_eq_nil_iff]
  refine ⟨⟨⟨dupLabels_nil h.once (by simp), ?_⟩, ?_⟩, ?_⟩
  · unfold refIssues
    simp only [List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff]
    rintro ⟨s, si⟩ hs ⟨it, ii⟩ hit
    have hs' : p.sections[si]? = some s := by simpa using List.mem_zipIdx_iff_getElem?.mp hs
    have hit' : s.items[ii]? = some it := by simpa using List.mem_zipIdx_iff_getElem?.mp hit
    cases hcode : s.name.isCode
    · cases hsl : (Ctx.of t p).slot (si, ii)
      · simp [h.refs si s hs' hcode ii it hit' hsl]
      · simp
    · obtain ⟨fns, he, hg⟩ := h.code s (List.mem_of_getElem? hs') hcode
      have hm := List.mem_of_getElem? hit'
      rw [he] at hm
      obtain ⟨items, hi, hm⟩ := List.mem_flatten.mp hm
      simp [(chunk_items (hg items hi) it hm).2.2]
  · rintro ⟨s, si⟩ hs
    have hs₀ : p.sections[si]? = some s := by simpa using List.mem_zipIdx_iff_getElem?.mp hs
    have hs' : s ∈ p.sections := List.mem_of_getElem? hs₀
    split
    · rename_i hc
      obtain ⟨fns, he, hg⟩ := h.code s hs' hc
      exact entryIssues_gen he hg (h.once.sublist (itemLabels_sub hs'))
        (fun l hl => code_of_mem hs' hc hl)
    · rfl
  · unfold wxIssues
    simp only [List.filterMap_eq_nil_iff]
    rintro ⟨s, si⟩ hs
    have hs₀ : p.sections[si]? = some s := by simpa using List.mem_zipIdx_iff_getElem?.mp hs
    have hs' : s ∈ p.sections := List.mem_of_getElem? hs₀
    cases hc : s.name.isCode
    · simp
    · simp [h.noWx s hs' hc]

end AArch64Asm.Pac.Gen
