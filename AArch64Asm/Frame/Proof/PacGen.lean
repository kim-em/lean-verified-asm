/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.PacFn

/-!
# A generated function's segments

Milestone 21, step 21.10b. A function `Frame.functionWith` emits with `pacRet` (`fnDirs`) is a
chain of interfaced segments (`Gen.GSeg`, `Gen.chain_valid`), which `fnChain_exists` builds and
`FnChain` records:
* **the head**: the function's label (from the entry state), the signing (to `σs`), the prologue
  (`ProOk`, by `head_start`'s three forms: empty, straight code, or straight code to the probe
  loop's head state, the loop (`loopSeg`), and straight code from its exit), and the canary store
  (`canarySeg_good`), each from and to the states the frame proofs give, ending in the body's
  start states (`Gen.Start`);
* **the body** (`bodySegs`): each part's code and each exit's canary check as a piece of the
  body's typing (`rpiece`, `Reach`), typed by it, and each exit's epilogue and return.

The body's pieces meet their obligations (`FnIn.bodyGood`) under `FnIn`, what they read of the
section: the function placed where it is, its labels code labels, the canary checks' labels it
emits no callable entry, and the section's label typing the segments' at their labels. A user part's
obligations are the body predicate's (`FnIn.userOk`); a dynamic-area part's and a canary check's
are the frame's code (`FnIn.dynOk`, `FnIn.checkOk`). The whole function's chain adds the probe
label's typing and that it is no callable entry (`FnChain.good`).
-/

@[expose] public section

open VerifiedAsm
open Kraken.AArch64

namespace AArch64Asm.Pac.Gen

open Frame BtiGen

/-! ## A dynamic-area part's code -/

/-- **A dynamic-area part's code** is one of the frame's own programs. -/
theorem dynPart_prog {cfg : FrameConfig} {name : String} {parts : List FnPart} {p : FnPart}
    (hn : p.problem? (FnPart.Ctx.of cfg name parts) = none) {f : Fragment}
    (hf : partFrag? p = some f)
    (hnc : ∀ f', p ≠ .code f') (hnd : ∀ f' ts, p ≠ .dispatch f' ts) :
    (∃ size k O lbl dst, f.prog = dynAllocProg size k O lbl ++ dynResult O dst) ∨
      (∃ m, f.prog = markProg m) ∨ (∃ m lbl, f.prog = releaseProg m lbl) := by
  cases p with
  | code f₀ => exact absurd rfl (hnc f₀)
  | dispatch f₀ ts => exact absurd rfl (hnd f₀ ts)
  | earlyReturn => cases hf
  | dynAlloc size dst lbl la f₀ =>
    cases hf
    obtain ⟨f', hb, he⟩ := prog_of_dynProblem hn
    obtain ⟨h1, -⟩ := dynAlloc_ok (cfg := cfg) hb
    exact .inl ⟨_, _, _, _, _, by rw [← he, h1]⟩
  | alloca size dst lbl la f₀ =>
    cases hf
    obtain ⟨f', hb, he⟩ := prog_of_dynProblem hn
    obtain ⟨h1, -⟩ := dynAlloc_ok (alloca_ok (cfg := cfg) hb).2
    exact .inl ⟨_, _, _, _, _, by rw [← he, h1]⟩
  | mark i f₀ =>
    cases hf
    unfold FnPart.problem? at hn
    obtain ⟨f', hb, he⟩ := prog_of_dynProblem hn
    exact .inr (.inl ⟨_, by rw [← he, (mark_ok (cfg := cfg) hb).1]⟩)
  | release i lbl f₀ =>
    cases hf
    unfold FnPart.problem? at hn
    obtain ⟨f', hb, he⟩ := prog_of_dynProblem hn
    exact .inr (.inr ⟨_, _, by rw [← he, (release_ok (cfg := cfg) hb).1]⟩)

/-- A dynamic-area part's code holds its probe loops and starts with none. -/
theorem dynPart_loop {cfg : FrameConfig} {name : String} {parts : List FnPart} {p : FnPart}
    (hn : p.problem? (FnPart.Ctx.of cfg name parts) = none) {f : Fragment}
    (hf : partFrag? p = some f)
    (hnc : ∀ f', p ≠ .code f') (hnd : ∀ f' ts, p ≠ .dispatch f' ts) :
    LoopFree f.prog ∧ f.prog[0]? ≠ some subsp1 := by
  rcases dynPart_prog hn hf hnc hnd with ⟨size, k, O, lbl, dst, he⟩ | ⟨m, he⟩ | ⟨m, lbl, he⟩ <;>
    rw [he]
  · exact ⟨dynAlloc_loopFree size k O lbl dst, dynAlloc_head size k O lbl dst⟩
  · exact ⟨loopFree_notSub (markProg_notSub m),
      fun h => notSub_mem (markProg_notSub m) (List.mem_of_getElem? h)⟩
  · exact ⟨loopFree_notSub (releaseProg_notSub m lbl),
      fun h => notSub_mem (releaseProg_notSub m lbl) (List.mem_of_getElem? h)⟩

/-- A user part's code holds no probe loop's `sub sp`. -/
theorem userPart_notSub {cfg : FrameConfig} {name : String} {parts : List FnPart} {q : FnPart}
    {f : Fragment} (hn : q.problem? (FnPart.Ctx.of cfg name parts) = none) (hu : UserPart q f) :
    subsp1 ∉ f.prog := fun hx => by
  have hsp : ∀ {br}, FnPart.directiveProblem (FnPart.Ctx.of cfg name parts) br subsp1 ≠ none :=
    fun h => by
      have := (problem_instr h).2.1
      simp [Writes.ofInstr, Frame.spReg, Writes.ofOp, Writes.ofSp] at this
  rcases hu with rfl | ⟨ts, rfl⟩
  · simp only [FnPart.problem?, Option.or_eq_none_iff, List.findSome?_eq_none_iff] at hn
    exact hsp (hn.1 _ hx)
  · simp only [FnPart.problem?] at hn
    split at hn
    · cases hn
    simp only [Option.or_eq_none_iff, List.findSome?_eq_none_iff] at hn
    exact hsp (hn.2.1 _ hx)

/-- Directives without a label are loop-free. -/
theorem loopFree_noLabel {D : List Directive} (h : ∀ l, Kraken.Directive.label l ∉ D) :
    LoopFree D := fun _ l _ h0 => absurd (List.mem_of_getElem? h0) (h l)

/-! ## The function's segments -/

section
variable (cfg : FrameConfig) (name : String) (parts : List FnPart) (cx : Ctx)

/-- **A piece of the body's region**, its directives `D` at `o` in the function's: typed by the
body's typing there, its labels by the typing's. -/
def rpiece (o : Nat) (D : List Directive) : GSeg :=
  ⟨⟨D, fun i => Reach cfg name parts cx (.inl (o + i))⟩, fun l => Reach cfg name parts cx (.inr l),
    Reach cfg name parts cx (.inl o), Reach cfg name parts cx (.inl (o + D.length))⟩

/-- The epilogue, from body states to exit states. -/
def leaveSeg : GSeg :=
  ⟨⟨(geometry cfg).leaveProg, straightT (Body (geometry cfg)) (geometry cfg).leaveProg⟩,
    fun _ _ => True, Body (geometry cfg), ExitOk⟩

/-- The return, from exit states: nothing after it. -/
def retSeg (pr : PacRet) : GSeg :=
  ⟨⟨retProg (some pr), straightT ExitOk (retProg (some pr))⟩, fun _ _ => True, ExitOk,
    fun _ => False⟩

/-- **An exit's segments** at `o`, the `n`-th: its canary check (in the region), the epilogue
and the return. -/
def exitSegs (pr : PacRet) (o n : Nat) : List GSeg :=
  [rpiece cfg name parts cx o (checkProg (geometry cfg) name n), leaveSeg cfg, retSeg pr]

/-- **The segments of parts** `ps` at `o`, their early exits numbered from `n`. -/
def partSegs (pr : PacRet) : Nat → Nat → List FnPart → List GSeg
  | _, _, [] => []
  | o, n, p :: ps => match partFrag? p with
    | some f => rpiece cfg name parts cx o f.prog :: partSegs pr (o + f.prog.length) n ps
    | none => exitSegs cfg name parts cx pr o n ++
        partSegs pr (o + (exitProg (geometry cfg) name n).length) (n + 1) ps

/-- **The body's segments**: the parts' and the final exit's. -/
def bodySegs (pr : PacRet) : List GSeg :=
  partSegs cfg name parts cx pr (bodyStart cfg name) 0 parts ++
    exitSegs cfg name parts cx pr (partStart cfg name parts) (exitsOf 0 parts)

/-- The function's label: nothing before it, the entry state after it. -/
def nameSeg : GSeg :=
  ⟨⟨[.label name], fun _ _ => False⟩, fun _ σ => σ = St.entry, fun _ => False, (· = St.entry)⟩

/-- The signing. -/
def signSeg (pr : PacRet) : GSeg :=
  ⟨⟨signProg (some pr), straightT (· = St.entry) (signProg (some pr))⟩, fun _ _ => True,
    (· = St.entry), (· = σs)⟩

/-- Straight frame code `D` from the states `P` to `Q`. -/
def strSeg (D : List Directive) (P Q : St → Prop) : GSeg :=
  ⟨⟨D, straightT P D⟩, fun _ _ => True, P, Q⟩

/-- The canary store (empty without a stack protector), from and to start states. -/
def canarySeg : GSeg :=
  strSeg (geometry cfg).canaryStore.prog (Start (geometry cfg)) (Start (geometry cfg))

/-- The probe loop, from the head state `σL`. -/
def loopSeg (lbl : Kraken.Label) (σL : St) : GSeg :=
  ⟨⟨loopTail lbl, loopT σL⟩, fun _ σ => σ = σL, (· = σL), (· = counted σL)⟩

end

theorem gDirs_exitSegs {cfg : FrameConfig} {name : String} {parts : List FnPart} {cx : Ctx}
    {pr : PacRet} (hp : cfg.pacRet = some pr) (o n : Nat) :
    gDirs (exitSegs cfg name parts cx pr o n) = exitProg (geometry cfg) name n := by
  simp [exitSegs, rpiece, leaveSeg, retSeg, exitProg_eq, geometry_pacRet, hp]

theorem gDirs_partSegs {cfg : FrameConfig} {name : String} {parts : List FnPart} {cx : Ctx}
    {pr : PacRet} (hp : cfg.pacRet = some pr) :
    ∀ (ps : List FnPart) (o n : Nat),
      gDirs (partSegs cfg name parts cx pr o n ps) = bodyDirs (geometry cfg) name n ps
  | [], _, _ => rfl
  | p :: ps, o, n => by
    cases h : partFrag? p with
    | some f =>
      simp only [partSegs, h, gDirs_cons, bodyDirs_cons_some _ _ h, gDirs_partSegs hp ps]
      rfl
    | none =>
      obtain rfl := partFrag_none h
      simp only [partSegs, h, gDirs_append, gDirs_exitSegs hp, gDirs_partSegs hp ps, bodyDirs]

theorem gDirs_bodySegs {cfg : FrameConfig} {name : String} {parts : List FnPart} {cx : Ctx}
    {pr : PacRet} (hp : cfg.pacRet = some pr) :
    gDirs (bodySegs cfg name parts cx pr) =
      bodyDirs (geometry cfg) name 0 parts ++ exitProg (geometry cfg) name (exitsOf 0 parts) := by
  simp only [bodySegs, gDirs_append, gDirs_partSegs hp, gDirs_exitSegs hp]

/-! ## The body's segments, one by one -/

section
variable {cfg : FrameConfig} {name : String} {parts : List FnPart} {cx : Ctx} {pr : PacRet}

/-- **What a body segment is**: a part's code, an exit's canary check, an epilogue or a return,
for the parts `ps` at `o` with the early exits from `n`. -/
theorem mem_partSegs : ∀ {ps : List FnPart} {o n : Nat} {g : GSeg},
    g ∈ partSegs cfg name parts cx pr o n ps →
      (∃ A q B f, ps = A ++ q :: B ∧ partFrag? q = some f ∧
        g = rpiece cfg name parts cx (o + (bodyDirs (geometry cfg) name n A).length) f.prog) ∨
      (∃ A B, ps = A ++ .earlyReturn :: B ∧
        g = rpiece cfg name parts cx (o + (bodyDirs (geometry cfg) name n A).length)
          (checkProg (geometry cfg) name (exitsOf n A))) ∨
      g = leaveSeg cfg ∨ g = retSeg pr
  | [], _, _, _, h => by cases h
  | p :: ps, o, n, g, h => by
    cases hf : partFrag? p with
    | some f =>
      simp only [partSegs, hf, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inl ⟨[], p, ps, f, rfl, hf, by simp [bodyDirs]⟩
      · rcases mem_partSegs h with ⟨A, q, B, f', rfl, hq, rfl⟩ | ⟨A, B, rfl, rfl⟩ | h | h
        · refine .inl ⟨p :: A, q, B, f', rfl, hq, ?_⟩
          rw [bodyDirs_cons_some _ _ hf, List.length_append, Nat.add_assoc]
        · refine .inr (.inl ⟨p :: A, B, rfl, ?_⟩)
          simp [bodyDirs_cons_some _ _ hf, exitsOf_cons_some hf, Nat.add_assoc]
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
    | none =>
      obtain rfl := partFrag_none hf
      simp only [partSegs, hf, List.mem_append] at h
      rcases h with h | h
      · simp only [exitSegs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact .inr (.inl ⟨[], ps, rfl, by simp [bodyDirs, exitsOf]⟩)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr rfl))
      · rcases mem_partSegs h with ⟨A, q, B, f', rfl, hq, rfl⟩ | ⟨A, B, rfl, rfl⟩ | h | h
        · refine .inl ⟨.earlyReturn :: A, q, B, f', rfl, hq, ?_⟩
          simp [bodyDirs, Nat.add_assoc]
        · refine .inr (.inl ⟨.earlyReturn :: A, B, rfl, ?_⟩)
          simp [bodyDirs, exitsOf, Nat.add_assoc]
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))

/-- **What a segment of the body is** (`mem_partSegs` for the whole body and the final exit). -/
theorem mem_bodySegs {g : GSeg} (h : g ∈ bodySegs cfg name parts cx pr) :
    (∃ A q B f, parts = A ++ q :: B ∧ partFrag? q = some f ∧
      g = rpiece cfg name parts cx (partStart cfg name A) f.prog) ∨
    (∃ A B, parts = A ++ .earlyReturn :: B ∧
      g = rpiece cfg name parts cx (partStart cfg name A)
        (checkProg (geometry cfg) name (exitsOf 0 A))) ∨
    g = rpiece cfg name parts cx (partStart cfg name parts)
      (checkProg (geometry cfg) name (exitsOf 0 parts)) ∨
    g = leaveSeg cfg ∨ g = retSeg pr := by
  simp only [bodySegs, List.mem_append] at h
  rcases h with h | h
  · rcases mem_partSegs h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · simp only [exitSegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr rfl)))

theorem exitSegs_linked (hRB : ∀ k σ, Reach cfg name parts cx k σ → Body (geometry cfg) σ)
    {o n : Nat} {P : St → Prop} (hP : ∀ σ, P σ → Reach cfg name parts cx (.inl o) σ) :
    LinkedFrom P (exitSegs cfg name parts cx pr o n) ∧
      ∀ σ, outOf P (exitSegs cfg name parts cx pr o n) σ → False :=
  ⟨⟨hP, fun σ h => hRB _ σ h, fun _ h => h, trivial⟩, fun _ h => h⟩

/-- **The body's segments are linked**, from states of the body's typing at their start. -/
theorem partSegs_linked (hRB : ∀ k σ, Reach cfg name parts cx k σ → Body (geometry cfg) σ) :
    ∀ (ps : List FnPart) (o n : Nat) (P : St → Prop),
      (∀ σ, P σ → Reach cfg name parts cx (.inl o) σ) →
      LinkedFrom P (partSegs cfg name parts cx pr o n ps) ∧
        ∀ σ, outOf P (partSegs cfg name parts cx pr o n ps) σ →
          Reach cfg name parts cx (.inl (o + (bodyDirs (geometry cfg) name n ps).length)) σ
  | [], o, n, P, hP => ⟨trivial, fun σ h => by simpa [bodyDirs] using hP σ h⟩
  | p :: ps, o, n, P, hP => by
    cases hf : partFrag? p with
    | some f =>
      simp only [partSegs, hf, LinkedFrom, outOf]
      obtain ⟨h1, h2⟩ := partSegs_linked hRB ps (o + f.prog.length) n _ (fun _ h => h)
      refine ⟨⟨fun σ h => by simpa [rpiece] using hP σ h, h1⟩, fun σ h => ?_⟩
      have := h2 σ h
      rwa [bodyDirs_cons_some _ _ hf, List.length_append, ← Nat.add_assoc]
    | none =>
      obtain rfl := partFrag_none hf
      simp only [partSegs, hf]
      obtain ⟨h1, h2⟩ := exitSegs_linked (pr := pr) (n := n) hRB hP
      obtain ⟨h3, h4⟩ := partSegs_linked hRB ps (o + (exitProg (geometry cfg) name n).length)
        (n + 1) (outOf P (exitSegs cfg name parts cx pr o n)) (fun σ h => (h2 σ h).elim)
      refine ⟨(linkedFrom_append _ _ _).mpr ⟨h1, h3⟩, fun σ h => ?_⟩
      rw [outOf_append] at h
      have := h4 σ h
      rwa [bodyDirs, List.length_append, ← Nat.add_assoc]

theorem bodySegs_linked (hRB : ∀ k σ, Reach cfg name parts cx k σ → Body (geometry cfg) σ)
    {P : St → Prop} (hP : ∀ σ, P σ → Reach cfg name parts cx (.inl (bodyStart cfg name)) σ) :
    LinkedFrom P (bodySegs cfg name parts cx pr) ∧
      ∀ σ, outOf P (bodySegs cfg name parts cx pr) σ → False := by
  obtain ⟨h1, h2⟩ := partSegs_linked (pr := pr) hRB parts _ 0 P hP
  obtain ⟨h3, h4⟩ := exitSegs_linked (pr := pr) (n := exitsOf 0 parts) hRB
    (o := partStart cfg name parts) h2
  refine ⟨(linkedFrom_append _ _ _).mpr ⟨h1, h3⟩, fun σ h => ?_⟩
  rw [bodySegs, outOf_append] at h
  exact h4 σ h

theorem rpiece_pass (o : Nat) (D : List Directive) : (rpiece cfg name parts cx o D).Pass :=
  ⟨fun _ σ h => by simpa [rpiece] using h, fun hD σ h => by
    simp only [rpiece] at hD h ⊢; subst hD; simpa using h⟩

theorem straightT_zero {P : St → Prop} {D : List Directive} {σ : St} (h : P σ) :
    straightT P D 0 σ := ⟨σ, h, by simp⟩

theorem strSeg_pass {D : List Directive} {P Q : St → Prop} (h : D = [] → ∀ σ, P σ → Q σ) :
    (strSeg D P Q).Pass :=
  ⟨fun _ _ hσ => straightT_zero hσ, h⟩

/-- **Each body segment passes its entry states.** -/
theorem bodySegs_pass (hv : cfg.valid = true) {g : GSeg} (h : g ∈ bodySegs cfg name parts cx pr) :
    g.Pass := by
  rcases mem_bodySegs h with ⟨-, -, -, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | rfl | rfl | rfl
  · exact rpiece_pass _ _
  · exact rpiece_pass _ _
  · exact rpiece_pass _ _
  · exact ⟨fun _ _ hσ => straightT_zero hσ, fun hD σ hσ => by
      simp only [leaveSeg] at hD hσ ⊢
      have := leave_exit hv hσ; rwa [hD, run_nil] at this⟩
  · exact ⟨fun _ _ hσ => straightT_zero hσ, fun hD => by cases pr <;> cases hD⟩

/-- **The body's segments are loop-free and none starts with a probe loop's `sub sp`.** -/
theorem bodySegs_loop (hok : ∀ p ∈ parts, p.problem? (FnPart.Ctx.of cfg name parts) = none)
    {g : GSeg} (h : g ∈ bodySegs cfg name parts cx pr) :
    LoopFree g.seg.D ∧ g.seg.D[0]? ≠ some subsp1 := by
  have hns : ∀ {D : List Directive}, subsp1 ∉ D → LoopFree D ∧ D[0]? ≠ some subsp1 :=
    fun h => ⟨loopFree_of h, fun h0 => h (List.mem_of_getElem? h0)⟩
  rcases mem_bodySegs h with ⟨A, q, B, f, he, hq, rfl⟩ | ⟨-, -, -, rfl⟩ | rfl | rfl | rfl
  · have hn := hok q (by rw [he]; simp)
    by_cases hu : UserPart q f
    · exact hns (userPart_notSub hn hu)
    · exact dynPart_loop hn hq (fun f' h => hu (by subst h; cases hq; exact .inl rfl))
        (fun f' ts h => hu (by subst h; cases hq; exact .inr ⟨ts, rfl⟩))
  · exact hns check_notSub
  · exact hns check_notSub
  · exact hns (notSub_mem (leaveProg_notSub cfg))
  · exact hns (notSub_mem (retProg_notSub _))

theorem bodySegs_join {g : GSeg} (h : g ∈ bodySegs cfg name parts cx pr) (l : Kraken.Label)
    (a b : Option St) (ha : Ok (g.lab l) a) (hb : Ok (g.lab l) b) : Ok (g.lab l) (join a b) := by
  rcases mem_bodySegs h with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl | rfl | rfl
  · exact reach_join a b ha hb
  · exact reach_join a b ha hb
  · exact reach_join a b ha hb
  · exact true_join a b
  · exact true_join a b

theorem seamFrom_of_noHead : ∀ {b : Bool} {gs : List GSeg},
    (∀ g ∈ gs, g.seg.D[0]? ≠ some subsp1) → SeamFrom b gs
  | _, [], _ => trivial
  | _, g :: _, h => ⟨fun _ => h g List.mem_cons_self,
      seamFrom_of_noHead (fun g' hg => h g' (List.mem_cons_of_mem _ hg))⟩

end

/-! ## Labels, edges and positions -/

theorem foldl_insert_contains {l : Kraken.Label} :
    ∀ (L : List Kraken.Label) (s : Std.HashSet Kraken.Label),
      (L.foldl (·.insert ·) s).contains l = true → s.contains l = true ∨ l ∈ L
  | [], _, h => .inl h
  | a :: L, s, h => by
    rcases foldl_insert_contains L (s.insert a) h with h | h
    · rw [Std.HashSet.contains_insert] at h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact .inr (by simp at h; simp [h])
      · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

/-- **The body's branch targets** are the labels of its code parts. -/
theorem bodyLabels_mem {parts : List FnPart} {l : Kraken.Label}
    (h : (FnPart.bodyLabels parts).contains l = true) : ∃ q ∈ parts, l ∈ q.labels := by
  unfold FnPart.bodyLabels at h
  suffices ∀ (ps : List FnPart) (s : Std.HashSet Kraken.Label),
      (ps.foldl (fun s p => p.labels.foldl (·.insert ·) s) s).contains l = true →
        s.contains l = true ∨ ∃ q ∈ ps, l ∈ q.labels by
    rcases this parts {} h with h | h
    · simp at h
    · exact h
  intro ps
  induction ps with
  | nil => exact fun s h => .inl h
  | cons p ps ih =>
    intro s h
    rcases ih _ h with h | ⟨q, hq, hl⟩
    · rcases foldl_insert_contains _ s h with h | h
      · exact .inl h
      · exact .inr ⟨p, List.mem_cons_self, h⟩
    · exact .inr ⟨q, List.mem_cons_of_mem _ hq, hl⟩

theorem dest_label {cx : Ctx} {h : Kraken.Label → Bool} {c : ConstExpr} {l : Kraken.Label}
    (hd : dest cx h c = .edge l) : c = .label l := by
  cases c with
  | label l' =>
    simp only [dest] at hd
    split at hd
    · cases hd
    split at hd
    · cases hd
    split at hd
    · cases hd; rfl
    split at hd <;> cases hd
  | _ => simp [dest] at hd

theorem kEdges_jump' {cx : Ctx} {h : Kraken.Label → Bool} {t : ConstExpr} {l : Kraken.Label}
    (hm : l ∈ kEdges cx h (.jump (dest cx h t))) : t = .label l := by
  cases hd : dest cx h t with
  | edge l' =>
    rw [hd] at hm; simp only [kEdges, List.mem_singleton] at hm; subst hm; exact dest_label hd
  | _ => rw [hd] at hm; cases hm

theorem kEdges_cond' {cx : Ctx} {h : Kraken.Label → Bool} {t : ConstExpr} {l : Kraken.Label}
    (hm : l ∈ kEdges cx h (.cond (dest cx h t))) : t = .label l := by
  cases hd : dest cx h t with
  | edge l' =>
    rw [hd] at hm; simp only [kEdges, List.mem_singleton] at hm; subst hm; exact dest_label hd
  | _ => rw [hd] at hm; cases hm

/-- **An edge from an instruction other than `br`** goes to its branch target. -/
theorem edge_target {cx : Ctx} {h : Kraken.Label → Bool} {ds : Array Directive} {j : Nat}
    {x : Instr} (hb : FnPart.isBr x = false) {l : Kraken.Label}
    (hm : l ∈ edgeLabels cx h ds j x) : FnPart.branchTarget? x = some (.label l) := by
  rw [edgeLabels_kEdges] at hm
  cases hy : isBranchy x
  · rw [kind_plain hy] at hm; cases hm
  rcases x with ⟨w, op⟩
  cases op <;> simp only [isBranchy, Bool.false_eq_true] at hy
  case BR t => simp [FnPart.isBr] at hb
  case CBNZ r t =>
    cases w
    · simp only [FnPart.branchTarget?, kind] at hm ⊢; rw [kEdges_cond' hm]
    · revert hm
      cases r with
      | label l' =>
        intro hm
        simp only [kind] at hm
        split at hm
        · cases hm
        · simp only [FnPart.branchTarget?]; rw [kEdges_cond' hm]
      | _ => intro hm; simp only [FnPart.branchTarget?, kind] at hm ⊢; rw [kEdges_cond' hm]
  case BL t =>
    simp only [kind] at hm
    split at hm
    · split at hm <;> cases hm
    · cases hm
  all_goals first
    | (simp only [FnPart.branchTarget?, kind] at hm ⊢; rw [kEdges_jump' hm])
    | (simp only [FnPart.branchTarget?, kind] at hm ⊢; rw [kEdges_cond' hm])
    | (simp only [kind, kEdges] at hm; cases hm)

/-- A `br` ending a dispatch is the dispatch. -/
theorem kind_br {cx : Ctx} {h : Kraken.Label → Bool} {ds : Array Directive} {j : Nat}
    {t : RegOrZr .W64} (hne : dispatchCases cx ds j ≠ []) :
    kind cx h ds j ⟨.W64, .BR t⟩ = .dispatch (dispatchCases cx ds j) := by
  rcases hcs : dispatchCases cx ds j with _ | ⟨c, cs⟩
  · exact absurd hcs hne
  · simp [kind, hcs]

/-- An edge of a dispatch's `br` goes to one of its cases. -/
theorem edge_dispatch {cx : Ctx} {h : Kraken.Label → Bool} {ds : Array Directive} {j : Nat}
    {t : RegOrZr .W64} (hne : dispatchCases cx ds j ≠ []) {l : Kraken.Label}
    (hm : l ∈ edgeLabels cx h ds j ⟨.W64, .BR t⟩) : l ∈ dispatchCases cx ds j := by
  rw [edgeLabels_kEdges, kind_br hne] at hm
  simp only [kEdges, List.mem_filterMap] at hm
  obtain ⟨c, hc, he⟩ := hm
  split at he
  · rename_i hd; cases he; rw [← (ConstExpr.label.inj (dest_label hd))]; exact hc
  · cases he

theorem adrpPaired_placed {ds : Array Directive} {fo : Nat} {F : List Directive}
    (hF : Placed ds fo F) {j : Nat} (hj : j + 1 < F.length) (x : Instr) :
    adrpPaired ds (fo + j) x = adrpPaired F.toArray j x := by
  have e : ds[fo + j + 1]? = F.toArray[j + 1]? := by
    rw [Nat.add_assoc, placed_get hF hj, List.getElem?_toArray]
  unfold adrpPaired
  split <;> simp only [e]

theorem hereOf_placed {ds : Array Directive} {fo : Nat} {F : List Directive}
    (hF : Placed ds fo F) {l : Kraken.Label} (hl : Kraken.Directive.label l ∈ F) :
    hereOf ds l = true := by
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hl
  have h1 := hF k hk
  rw [he] at h1
  simp only [hereOf, Std.HashSet.contains_ofList, List.elem_iff, dirLabels, List.mem_filterMap]
  obtain ⟨hlt, he'⟩ := Array.getElem?_eq_some_iff.mp h1
  refine ⟨Kraken.Directive.label l, ?_, rfl⟩
  rw [Array.mem_toList_iff]
  exact he' ▸ Array.getElem_mem hlt

section
variable {cfg : FrameConfig} {name : String} {parts : List FnPart}

/-- **A part's code in the function**: placed at `partStart`, in the region. -/
theorem part_pos {A B : List FnPart} {q : FnPart} {f : Fragment} (he : parts = A ++ q :: B)
    (hq : partFrag? q = some f) {k : Nat} (hk : k < f.prog.length) :
    (fnDirs cfg name parts)[partStart cfg name A + k]? = some f.prog[k] ∧
      Reg cfg name parts (partStart cfg name A + k) := by
  refine ⟨by rw [fnDirs_part he hq hk, List.getElem?_eq_getElem hk], ?_, ?_⟩
  · simp only [partStart]; omega
  · refine .inl ⟨A, q, B, f, he, hq, ?_, ?_⟩ <;> simp only [partStart] <;> omega

/-- **An early exit's canary check in the function**: at the exit's `partStart`, in the region. -/
theorem early_pos {A B : List FnPart} (he : parts = A ++ .earlyReturn :: B) {k : Nat}
    (hk : k < (checkProg (geometry cfg) name (exitsOf 0 A)).length) :
    (fnDirs cfg name parts)[partStart cfg name A + k]? =
        some (checkProg (geometry cfg) name (exitsOf 0 A))[k] ∧
      Reg cfg name parts (partStart cfg name A + k) := by
  have hk' : k < (exitProg (geometry cfg) name (exitsOf 0 A)).length := by
    rw [exitProg_eq, List.length_append]; omega
  have hl : (bodyDirs (geometry cfg) name 0 A).length + k <
      (bodyDirs (geometry cfg) name 0 parts).length := by
    rw [he, bodyDirs_append, bodyDirs]; simp only [List.length_append]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [partStart, Nat.add_assoc, fnDirs_body hl, he, bodyDirs_early hk', exitProg_eq,
      List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  · simp only [partStart]; omega
  · refine .inr (.inl ⟨A, B, he, ?_, ?_⟩) <;> simp only [partStart] <;> omega

/-- **The final exit's canary check in the function**, in the region. -/
theorem final_pos {k : Nat} (hk : k < (checkProg (geometry cfg) name (exitsOf 0 parts)).length) :
    (fnDirs cfg name parts)[partStart cfg name parts + k]? =
        some (checkProg (geometry cfg) name (exitsOf 0 parts))[k] ∧
      Reg cfg name parts (partStart cfg name parts + k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [partStart, fnDirs_exit, exitProg_eq, List.getElem?_append_left hk,
      List.getElem?_eq_getElem hk]
  · simp only [partStart]; omega
  · refine .inr (.inr ⟨?_, ?_⟩) <;> simp only [partStart] <;> omega

theorem labels_of_frag {q : FnPart} {f : Fragment} (hq : partFrag? q = some f) {l : Kraken.Label}
    (hl : Kraken.Directive.label l ∈ f.prog) : l ∈ q.labels ++ q.dynLabels := by
  have : l ∈ FnPart.fragLabels f := List.mem_filterMap.mpr ⟨_, hl, rfl⟩
  cases q <;> simp_all [partFrag?, FnPart.labels, FnPart.dynLabels]

theorem frag_of_labels {q : FnPart} {l : Kraken.Label} (hl : l ∈ q.labels) :
    ∃ f, UserPart q f ∧ partFrag? q = some f ∧ Kraken.Directive.label l ∈ f.prog := by
  have hf : ∀ {f : Fragment}, l ∈ FnPart.fragLabels f → Kraken.Directive.label l ∈ f.prog :=
    fun h => by
      obtain ⟨d, hd, he⟩ := List.mem_filterMap.mp h
      cases d <;> simp_all
  cases q with
  | code f => exact ⟨f, .inl rfl, rfl, hf hl⟩
  | dispatch f ts => exact ⟨f, .inr ⟨ts, rfl⟩, rfl, hf hl⟩
  | _ => simp [FnPart.labels] at hl

/-- A label of a part's code is one the region defines. -/
theorem regDef_part {A B : List FnPart} {q : FnPart} {f : Fragment} (he : parts = A ++ q :: B)
    (hq : partFrag? q = some f) {l : Kraken.Label} (hl : Kraken.Directive.label l ∈ f.prog) :
    RegDef (fnDirs cfg name parts) (Reg cfg name parts) l := by
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hl
  obtain ⟨h1, h2⟩ := part_pos he hq hk
  exact ⟨_, h2, by rw [h1, hke]⟩

/-- **A branch target the body's checks allow** is a label the region defines. -/
theorem regDef_defs {l : Kraken.Label}
    (h : (FnPart.Ctx.of cfg name parts).defs.contains l = true) :
    RegDef (fnDirs cfg name parts) (Reg cfg name parts) l := by
  obtain ⟨q, hq, hl⟩ := bodyLabels_mem h
  obtain ⟨f, -, hf, hlf⟩ := frag_of_labels hl
  obtain ⟨A, B, he⟩ := List.append_of_mem hq
  exact regDef_part he hf hlf

theorem partSegs_mem_part {cx : Ctx} {pr : PacRet} {q : FnPart} {B : List FnPart} {f : Fragment}
    (hq : partFrag? q = some f) :
    ∀ (A : List FnPart) (o n : Nat),
      rpiece cfg name parts cx (o + (bodyDirs (geometry cfg) name n A).length) f.prog ∈
        partSegs cfg name parts cx pr o n (A ++ q :: B)
  | [], o, n => by simp [partSegs, hq, bodyDirs]
  | p :: A, o, n => by
    cases hp : partFrag? p with
    | some f' =>
      have := partSegs_mem_part (cx := cx) (pr := pr) (B := B) hq A (o + f'.prog.length) n
      simp only [List.cons_append, partSegs, hp, List.mem_cons]
      refine .inr ?_
      rwa [bodyDirs_cons_some _ _ hp, List.length_append, ← Nat.add_assoc]
    | none =>
      obtain rfl := partFrag_none hp
      have := partSegs_mem_part (cx := cx) (pr := pr) (B := B) hq A
        (o + (exitProg (geometry cfg) name n).length) (n + 1)
      simp only [List.cons_append, partSegs, hp, List.mem_append]
      refine .inr ?_
      rwa [bodyDirs, List.length_append, ← Nat.add_assoc]

theorem partSegs_mem_early {cx : Ctx} {pr : PacRet} {B : List FnPart} :
    ∀ (A : List FnPart) (o n : Nat),
      rpiece cfg name parts cx (o + (bodyDirs (geometry cfg) name n A).length)
          (checkProg (geometry cfg) name (exitsOf n A)) ∈
        partSegs cfg name parts cx pr o n (A ++ .earlyReturn :: B)
  | [], o, n => by simp [partSegs, partFrag?, exitSegs, bodyDirs, exitsOf]
  | p :: A, o, n => by
    cases hp : partFrag? p with
    | some f' =>
      have := partSegs_mem_early (cx := cx) (pr := pr) (B := B) A (o + f'.prog.length) n
      simp only [List.cons_append, partSegs, hp, List.mem_cons]
      refine .inr ?_
      rwa [bodyDirs_cons_some _ _ hp, exitsOf_cons_some hp, List.length_append, ← Nat.add_assoc]
    | none =>
      obtain rfl := partFrag_none hp
      have := partSegs_mem_early (cx := cx) (pr := pr) (B := B) A
        (o + (exitProg (geometry cfg) name n).length) (n + 1)
      simp only [List.cons_append, partSegs, hp, List.mem_append]
      refine .inr ?_
      rwa [bodyDirs, exitsOf, List.length_append, ← Nat.add_assoc]

/-- **The piece defining a region label**, among the body's segments. -/
theorem regDef_piece {cx : Ctx} {pr : PacRet} {l : Kraken.Label}
    (h : RegDef (fnDirs cfg name parts) (Reg cfg name parts) l) :
    ∃ o D, rpiece cfg name parts cx o D ∈ bodySegs cfg name parts cx pr ∧
      Kraken.Directive.label l ∈ D := by
  obtain ⟨i, ⟨hs, hb⟩, hF⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, i = bodyStart cfg name + j := ⟨i - bodyStart cfg name, by omega⟩
  rw [Nat.add_sub_cancel_left] at hb
  rcases hb with ⟨A, q, B, f, he, hq, h1, h2⟩ | ⟨A, B, he, h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨k, rfl⟩ : ∃ k, j = (bodyDirs (geometry cfg) name 0 A).length + k :=
      ⟨j - (bodyDirs (geometry cfg) name 0 A).length, by omega⟩
    have hk : k < f.prog.length := by omega
    have := (part_pos (cfg := cfg) (name := name) he hq hk).1
    rw [partStart, Nat.add_assoc, hF] at this
    have hm : Kraken.Directive.label l ∈ f.prog := by
      rw [Option.some.inj this]; exact List.getElem_mem hk
    refine ⟨partStart cfg name A, f.prog, ?_, hm⟩
    simp only [bodySegs, List.mem_append]
    refine .inl ?_
    have := partSegs_mem_part (cfg := cfg) (name := name) (parts := parts) (cx := cx) (pr := pr)
      (B := B) hq A (bodyStart cfg name) 0
    rw [← he] at this; exact this
  · obtain ⟨k, rfl⟩ : ∃ k, j = (bodyDirs (geometry cfg) name 0 A).length + k :=
      ⟨j - (bodyDirs (geometry cfg) name 0 A).length, by omega⟩
    have hk : k < (checkProg (geometry cfg) name (exitsOf 0 A)).length := by omega
    have := (early_pos (cfg := cfg) (name := name) he hk).1
    rw [partStart, Nat.add_assoc, hF] at this
    have hm : Kraken.Directive.label l ∈ (checkProg (geometry cfg) name (exitsOf 0 A)) := by
      rw [Option.some.inj this]; exact List.getElem_mem hk
    refine ⟨partStart cfg name A, _, ?_, hm⟩
    simp only [bodySegs, List.mem_append]
    refine .inl ?_
    have := partSegs_mem_early (cfg := cfg) (name := name) (parts := parts) (cx := cx) (pr := pr)
      (B := B) A (bodyStart cfg name) 0
    rw [← he] at this; exact this
  · obtain ⟨k, rfl⟩ : ∃ k, j = (bodyDirs (geometry cfg) name 0 parts).length + k :=
      ⟨j - (bodyDirs (geometry cfg) name 0 parts).length, by omega⟩
    have hk : k < (checkProg (geometry cfg) name (exitsOf 0 parts)).length := by omega
    have := (final_pos (cfg := cfg) (name := name) (parts := parts) hk).1
    rw [partStart, Nat.add_assoc, hF] at this
    have hm : Kraken.Directive.label l ∈ (checkProg (geometry cfg) name (exitsOf 0 parts)) := by
      rw [Option.some.inj this]; exact List.getElem_mem hk
    refine ⟨partStart cfg name parts, _, ?_, hm⟩
    simp [bodySegs, exitSegs]

end

/-! ## The body segments' obligations -/

theorem strB_leave (cfg : FrameConfig) : ∀ d ∈ (geometry cfg).leaveProg, strB d = true := by
  have hnl := epilogue_noLoop cfg
  rcases List.eq_nil_or_concat cfg.epilogue with he | ⟨init, last, he⟩
  · rw [Geometry.leaveProg_eq_nil (geometry cfg) (by simpa using he), Geometry.reloadProg]
    exact strB_reloads _ _
  · rw [List.concat_eq_append] at he
    rw [Geometry.leaveProg_eq_snoc (geometry cfg) (by simpa using he), Geometry.reloadProg]
    rw [he] at hnl
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact strB_flatMap _ (fun s hs => hnl s (List.mem_append_left _ hs)) d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact strB_reloads _ _ d hd
    · exact strB_stepProg _ (hnl last (by simp)) d hd

theorem strB_noLabel {D : List Directive} (h : ∀ d ∈ D, strB d = true) (l : Kraken.Label) :
    Kraken.Directive.label l ∉ D := fun hl => by have := h _ hl; simp [strB] at this

theorem strB_adrp {D : List Directive} (h : ∀ d ∈ D, strB d = true) {ds : Array Directive}
    {off : Nat} : ∀ i x, D[i]? = some (Kraken.Directive.instr x) →
      adrpPaired ds (off + i) x = true := fun i x hx => by
  obtain ⟨y, hy, -, -, -, ha⟩ := strB_spec (h _ (List.mem_of_getElem? hx))
  cases hy; exact adrpPaired_of ha

/-- **What a function's segments read from its section**: the function emitted with `pacRet`
(`pr`) from a valid configuration and parts `Frame.function` accepts, its body meeting the body
predicate, its directives placed at `fo` in the section's `ds`, its labels code labels, the
canary checks' labels no callable entry, and the label typing `L` its segments' at their labels. -/
structure FnIn (cfg : FrameConfig) (name : String) (parts : List FnPart) (cx : Ctx)
    (pr : PacRet) (ds : Array Directive) (fo : Nat) (L : Kraken.Label → St → Prop) : Prop where
  pac : cfg.pacRet = some pr
  valid : cfg.valid = true
  ok : ∀ p ∈ parts, p.problem? (FnPart.Ctx.of cfg name parts) = none
  body : PacBody cfg name parts cx
  placed : Placed ds fo (fnDirs cfg name parts)
  code : ∀ l, Kraken.Directive.label l ∈ fnDirs cfg name parts → cx.code l = true
  okLab : ∀ n, Kraken.Directive.label (okLabel name n) ∈ fnDirs cfg name parts →
    cx.entry (okLabel name n) = false ∧ cx.uncallable (okLabel name n) = false
  lab : ∀ g ∈ bodySegs cfg name parts cx pr, ∀ l, Kraken.Directive.label l ∈ g.seg.D →
    ∀ σ, L l σ ↔ g.lab l σ

section
variable {cfg : FrameConfig} {name : String} {parts : List FnPart} {cx : Ctx} {pr : PacRet}
  {ds : Array Directive} {fo : Nat} {L : Kraken.Label → St → Prop}

theorem fnDirs_zero : (fnDirs cfg name parts)[0]? = some (.label name) := rfl

theorem FnIn.labReg (hc : FnIn cfg name parts cx pr ds fo L) {l : Kraken.Label} (σ : St)
    (h : RegDef (fnDirs cfg name parts) (Reg cfg name parts) l) :
    L l σ ↔ Reach cfg name parts cx (.inr l) σ := by
  obtain ⟨o, D, hm, hl⟩ := regDef_piece (cx := cx) (pr := pr) h
  exact hc.lab _ hm l hl σ

theorem FnIn.inner (hc : FnIn cfg name parts cx pr ds fo L) {l : Kraken.Label}
    (hl : Kraken.Directive.label l ∈ fnDirs cfg name parts)
    (he : cx.entry l = false ∧ cx.uncallable l = false) : Inner cx ds l :=
  ⟨he.1, he.2, hc.code l hl, hereOf_placed hc.placed hl⟩

theorem FnIn.innerPart (hc : FnIn cfg name parts cx pr ds fo L) {A B : List FnPart} {q : FnPart}
    {f : Fragment} (he : parts = A ++ q :: B) (hq : partFrag? q = some f) {l : Kraken.Label}
    (hl : Kraken.Directive.label l ∈ f.prog) : Inner cx ds l := by
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hl
  have h1 := (part_pos (cfg := cfg) (name := name) he hq hk).1
  rw [hke] at h1
  exact hc.inner (List.mem_of_getElem? h1)
    (hc.body.labels q (by rw [he]; simp) l (labels_of_frag hq hl))

theorem FnIn.innerDefs (hc : FnIn cfg name parts cx pr ds fo L) {l : Kraken.Label}
    (h : (FnPart.Ctx.of cfg name parts).defs.contains l = true) : Inner cx ds l := by
  obtain ⟨q, hq, hl⟩ := bodyLabels_mem h
  obtain ⟨f, -, hf, hlf⟩ := frag_of_labels hl
  obtain ⟨A, B, he⟩ := List.append_of_mem hq
  exact hc.innerPart he hf hlf

theorem regDef_pos {o : Nat} {D : List Directive}
    (hpos : ∀ k (h : k < D.length), (fnDirs cfg name parts)[o + k]? = some D[k] ∧
      Reg cfg name parts (o + k)) {l : Kraken.Label} (hl : Kraken.Directive.label l ∈ D) :
    RegDef (fnDirs cfg name parts) (Reg cfg name parts) l := by
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hl
  obtain ⟨h1, h2⟩ := hpos k hk
  exact ⟨_, h2, by rw [h1, hke]⟩

theorem FnIn.place (hc : FnIn cfg name parts cx pr ds fo L) {o : Nat} {D : List Directive}
    (hpos : ∀ k (h : k < D.length), (fnDirs cfg name parts)[o + k]? = some D[k] ∧
      Reg cfg name parts (o + k)) :
    ∀ k (h : k < D.length), ds[fo + o + k]? = some D[k] := fun k hk => by
  have h1 := (hpos k hk).1
  have hlt : o + k < (fnDirs cfg name parts).length :=
    (List.getElem?_eq_some_iff.mp h1).1
  rw [Nat.add_assoc, placed_get hc.placed hlt, h1]

/-- **A piece of the region is closed** under the body's typing, in its section, when its edges
from the typing's states go to the region's labels. -/
theorem FnIn.closed (hc : FnIn cfg name parts cx pr ds fo L) {o : Nat} {D : List Directive}
    (hpos : ∀ k (h : k < D.length), (fnDirs cfg name parts)[o + k]? = some D[k] ∧
      Reg cfg name parts (o + k))
    (hE : ∀ i x l, D[i]? = some (.instr x) →
      l ∈ edgeLabels cx (fun _ => true) (fnDirs cfg name parts).toArray (o + i) x →
      (∃ σ, Reach cfg name parts cx (.inl (o + i)) σ) →
      RegDef (fnDirs cfg name parts) (Reg cfg name parts) l)
    {Tn : St → Prop} (hTn : ∀ σ, (rpiece cfg name parts cx o D).Out σ → Tn σ) :
    Closed D (rpiece cfg name parts cx o D).seg.T L Tn
      (fun i x => kind cx (hereOf ds) ds (fo + o + i) x)
      (fun i x => edgeLabels cx (hereOf ds) ds (fo + o + i) x) :=
  piece_closed hc.placed fnDirs_zero (fun k hk => (hpos k hk).1) (fun k hk => (hpos k hk).2)
    (fun _ σ h => hc.labReg σ h) hE hTn

/-- **Frame code in the region** (a dynamic-area part, a canary check): its instructions the
frame's, branching to its own labels, which are inner. -/
theorem FnIn.frameOk (hc : FnIn cfg name parts cx pr ds fo L) {o : Nat} {D : List Directive}
    (hpos : ∀ k (h : k < D.length), (fnDirs cfg name parts)[o + k]? = some D[k] ∧
      Reg cfg name parts (o + k))
    (hfi : ∀ x, Kraken.Directive.instr x ∈ D → FrameI (geometry cfg) x ∧ ∀ t,
      FnPart.branchTarget? x = some t → ∃ l, t = .label l ∧ Kraken.Directive.label l ∈ D)
    (hseg : ∀ {Tn : St → Prop}, Closed D (rpiece cfg name parts cx o D).seg.T L Tn
        (fun i x => kind cx (hereOf ds) ds (fo + o + i) x)
        (fun i x => edgeLabels cx (hereOf ds) ds (fo + o + i) x) →
      SegOk cx ds L (fo + o) (rpiece cfg name parts cx o D).seg Tn)
    {Tn : St → Prop} (hTn : ∀ σ, (rpiece cfg name parts cx o D).Out σ → Tn σ) :
    SegOk cx ds L (fo + o) (rpiece cfg name parts cx o D).seg Tn := by
  refine hseg (hc.closed hpos (fun i x l hx hl _ => ?_) hTn)
  have hf := hfi x (List.mem_of_getElem? hx)
  obtain ⟨l', he, hl'⟩ := hf.2 _ (edge_target (isBr_false hf.1.ret) hl)
  cases he
  exact regDef_pos hpos hl'

end

section
variable {cfg : FrameConfig} {name : String} {parts : List FnPart} {cx : Ctx} {pr : PacRet}
  {ds : Array Directive} {fo : Nat} {L : Kraken.Label → St → Prop}

theorem segOk_nil {T : Nat → St → Prop} {off : Nat} {Tn : St → Prop} :
    SegOk cx ds L off ⟨[], T⟩ Tn :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- A part's code is followed by more of the function (at least the final return). -/
theorem part_bound (hp : cfg.pacRet = some pr) {A B : List FnPart} {q : FnPart} {f : Fragment}
    (he : parts = A ++ q :: B) (hq : partFrag? q = some f) {i : Nat} (hi : i < f.prog.length) :
    partStart cfg name A + i + 1 < (fnDirs cfg name parts).length := by
  have h1 : (bodyDirs (geometry cfg) name 0 A).length + f.prog.length ≤
      (bodyDirs (geometry cfg) name 0 parts).length := by
    rw [he, bodyDirs_append, bodyDirs_cons_some _ _ hq]; simp
  have h2 : 1 ≤ (exitProg (geometry cfg) name (exitsOf 0 parts)).length := by
    rw [exitProg_eq, geometry_pacRet, hp]; cases pr <;> simp [retProg] <;> omega
  simp only [fnDirs, List.length_append, partStart, bodyStart] at *
  omega

theorem targetProblem_none {c : FnPart.Ctx} {w : String} {l : Kraken.Label}
    (h : FnPart.targetProblem c w l = none) : c.defs.contains l = true := by
  unfold FnPart.targetProblem at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i h'; simpa using h'

theorem FnIn.dynOk (hc : FnIn cfg name parts cx pr ds fo L) {A B : List FnPart} {q : FnPart}
    {f : Fragment} (he : parts = A ++ q :: B) (hq : partFrag? q = some f)
    (hnu : ¬ UserPart q f) {Tn : St → Prop}
    (hTn : ∀ σ, (rpiece cfg name parts cx (partStart cfg name A) f.prog).Out σ → Tn σ) :
    SegOk cx ds L (fo + partStart cfg name A)
      (rpiece cfg name parts cx (partStart cfg name A) f.prog).seg Tn := by
  have hn := hc.ok q (by rw [he]; simp)
  obtain ⟨-, hin⟩ := dynPart_in hn hq (fun f' h => hnu (by subst h; cases hq; exact .inl rfl))
    (fun f' ts h => hnu (by subst h; cases hq; exact .inr ⟨ts, rfl⟩))
  have hpos := fun k hk => part_pos (cfg := cfg) (name := name) he hq (k := k) hk
  exact hc.frameOk hpos (fun x hx => ⟨(hin x hx).1, (hin x hx).2.2⟩)
    (fun hcl => frameCode_ok (hc.place hpos) (fun _ _ _ h => reach_fnBody hc.ok hc.body h) hcl
      (fun l hl => hc.innerPart he hq hl) hin) hTn

theorem check_cases (g : Geometry) (name : String) (n : Nat) :
    checkProg g name n = [] ∨ ∃ co, g.canaryOff.isSome = true ∧
      checkProg g name n = canaryCheckProg co (okLabel name n) := by
  unfold checkProg Geometry.canaryCheck
  split
  · rename_i o ho; exact .inr ⟨_, by rw [ho]; rfl, rfl⟩
  · exact .inl rfl

theorem FnIn.checkOk (hc : FnIn cfg name parts cx pr ds fo L) {o n : Nat}
    (hpos : ∀ k (h : k < (checkProg (geometry cfg) name n).length),
      (fnDirs cfg name parts)[o + k]? = some (checkProg (geometry cfg) name n)[k] ∧
        Reg cfg name parts (o + k)) {Tn : St → Prop}
    (hTn : ∀ σ, (rpiece cfg name parts cx o (checkProg (geometry cfg) name n)).Out σ → Tn σ) :
    SegOk cx ds L (fo + o) (rpiece cfg name parts cx o (checkProg (geometry cfg) name n)).seg
      Tn := by
  rcases check_cases (geometry cfg) name n with hcp | ⟨co, hsome, hcp⟩
  · simp only [rpiece, hcp]; exact segOk_nil
  have hp : cfg.stackProtector = true := by
    rw [geometry_canaryOff] at hsome; split at hsome
    · assumption
    · cases hsome
  have hrec : (geometry cfg).record = true := by
    rw [geometry_record]; exact cfg.protector_record hp
  rw [hcp] at hpos hTn ⊢
  have hok : Kraken.Directive.label (okLabel name n) ∈ canaryCheckProg co (okLabel name n) := by
    rw [canaryCheckProg_eq]; simp
  have hI : Inner cx ds (okLabel name n) := by
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hok
    have h1 := (hpos k hk).1
    rw [hke] at h1
    exact hc.inner (List.mem_of_getElem? h1) (hc.okLab n (List.mem_of_getElem? h1))
  exact hc.frameOk hpos (check_in hrec)
    (fun hcl => canarySeg_ok hrec (hc.place hpos) (fun _ _ _ h => reach_fnBody hc.ok hc.body h)
      hcl hI) hTn

/-- **A user part** (code or dispatch) as a segment of the body's typing. -/
theorem FnIn.userOk (hc : FnIn cfg name parts cx pr ds fo L) {A B : List FnPart} {q : FnPart}
    {f : Fragment} (he : parts = A ++ q :: B) (hq : partFrag? q = some f) (hu : UserPart q f)
    {Tn : St → Prop}
    (hTn : ∀ σ, (rpiece cfg name parts cx (partStart cfg name A) f.prog).Out σ → Tn σ) :
    SegOk cx ds L (fo + partStart cfg name A)
      (rpiece cfg name parts cx (partStart cfg name A) f.prog).seg Tn := by
  have hn := hc.ok q (by rw [he]; simp)
  have hpos := fun k hk => part_pos (cfg := cfg) (name := name) he hq (k := k) hk
  have hlen : ∀ {i d}, f.prog[i]? = some d → partStart cfg name A + i <
      (fnDirs cfg name parts).length := fun {i d} h => by
    have := part_bound (name := name) hc.pac he hq (List.getElem?_eq_some_iff.mp h).1; omega
  -- The checks of the part's directives, with `br` allowed exactly in a dispatch.
  obtain ⟨br, hp, hts⟩ : ∃ br, (∀ d ∈ f.prog,
      FnPart.directiveProblem (FnPart.Ctx.of cfg name parts) br d = none) ∧
      (br = true → ∃ ts, q = .dispatch f ts ∧
        ∀ t ∈ ts, (FnPart.Ctx.of cfg name parts).defs.contains t = true) := by
    rcases hu with rfl | ⟨ts, rfl⟩
    · simp only [FnPart.problem?, Option.or_eq_none_iff, List.findSome?_eq_none_iff] at hn
      exact ⟨false, hn.1, fun h => by cases h⟩
    · simp only [FnPart.problem?] at hn
      split at hn
      · cases hn
      simp only [Option.or_eq_none_iff, List.findSome?_eq_none_iff] at hn
      exact ⟨true, hn.2.1, fun _ => ⟨ts, rfl, fun t ht => targetProblem_none (hn.1 t ht)⟩⟩
  -- An edge from a reached instruction goes to a label the region defines.
  have hE : ∀ i x l, f.prog[i]? = some (.instr x) →
      l ∈ edgeLabels cx (fun _ => true) (fnDirs cfg name parts).toArray
        (partStart cfg name A + i) x →
      (∃ σ, Reach cfg name parts cx (.inl (partStart cfg name A + i)) σ) →
      RegDef (fnDirs cfg name parts) (Reg cfg name parts) l := by
    intro i x l hx hl hex
    have hpi := problem_instr (hp _ (List.mem_of_getElem? hx))
    cases hb : FnPart.isBr x
    · obtain ⟨l', he', hd⟩ := hpi.2.2.2.2.1 _ (edge_target hb hl)
      cases he'; exact regDef_defs hd
    · obtain ⟨ts, rfl, hts'⟩ := hts (hpi.1 (isReturn_of_isBr' hb)).1
      rcases x with ⟨w, op⟩
      cases op <;> simp only [FnPart.isBr, Bool.false_eq_true] at hb
      obtain ⟨hne, hsub⟩ := hc.body.dispatch A f ts B he i _ hx rfl hex
      exact regDef_defs (hts' l (hsub l (edge_dispatch hne hl)))
  refine codeSeg_ok (cx' := FnPart.Ctx.of cfg name parts) (br := br) (hc.place hpos)
    (fun _ _ _ h => reach_fnBody hc.ok hc.body h) (hc.closed hpos hE hTn) hp
    (fun l hl => hc.innerPart he hq hl) (fun l hl => hc.innerDefs hl)
    (fun i x hx hb hex => ?_) (fun i x hx => ⟨?_, fun σ hσ => ?_⟩)
  · have hpi := problem_instr (hp _ (List.mem_of_getElem? hx))
    obtain ⟨ts, rfl, hts'⟩ := hts (hpi.1 (isReturn_of_isBr' hb)).1
    rcases x with ⟨w, op⟩
    cases op <;> simp only [FnPart.isBr, Bool.false_eq_true] at hb
    obtain ⟨hne, hsub⟩ := hc.body.dispatch A f ts B he i _ hx rfl hex
    have hdc := dispatchCases_placed (cx := cx) hc.placed fnDirs_zero (hlen hx)
    rw [← hdc] at hne hsub
    rw [Nat.add_assoc, kind_br hne]
    intro c hcm
    exact ⟨c, dest_inner (hc.innerDefs (hts' c (hsub c hcm))), fun _ _ => trivial⟩
  · rw [Nat.add_assoc, adrpPaired_placed hc.placed
      (part_bound (name := name) hc.pac he hq (List.getElem?_eq_some_iff.mp hx).1)]
    exact hc.body.adrp A q B f he hu i x hx
  · have := hc.body.ins A q B f he hu i x hx σ hσ
    exact ⟨this.sign, this.auth⟩

end

section
variable {cfg : FrameConfig} {name : String} {parts : List FnPart} {cx : Ctx} {pr : PacRet}
  {ds : Array Directive} {fo : Nat} {L : Kraken.Label → St → Prop}

/-- A segment's obligations for every `Tn` its exit states are in. -/
def SegGood (cx : Ctx) (ds : Array Directive) (L : Kraken.Label → St → Prop) (off : Nat)
    (g : GSeg) : Prop :=
  ∀ Tn : St → Prop, (∀ σ, g.Out σ → Tn σ) → SegOk cx ds L off g.seg Tn

theorem leaveSeg_good (hv : cfg.valid = true) (off : Nat) :
    SegGood cx ds L off (leaveSeg cfg) := fun _ hTn =>
  straightSeg_body (strB_leave cfg) (strB_adrp (strB_leave cfg))
    (fun σ hb => ⟨hb.ph, hb.copy, by rcases hb.lr with h | ⟨-, h⟩ <;> rw [h] <;> simp⟩)
    (fun _ σ hb => hTn _ (leave_exit hv hb))

theorem retSeg_good (pr : PacRet) (off : Nat) : SegGood cx ds L off (retSeg pr) :=
  fun _ _ => retSeg_ok

theorem FnIn.exitGood (hc : FnIn cfg name parts cx pr ds fo L) {o n : Nat}
    (hpos : ∀ k (h : k < (checkProg (geometry cfg) name n).length),
      (fnDirs cfg name parts)[o + k]? = some (checkProg (geometry cfg) name n)[k] ∧
        Reg cfg name parts (o + k)) :
    AllAt (SegGood cx ds L) (fo + o) (exitSegs cfg name parts cx pr o n) :=
  ⟨fun _ hTn => hc.checkOk hpos hTn, leaveSeg_good hc.valid _, retSeg_good pr _, trivial⟩

theorem FnIn.partGood (hc : FnIn cfg name parts cx pr ds fo L) :
    ∀ (ps A₀ : List FnPart), parts = A₀ ++ ps →
      AllAt (SegGood cx ds L) (fo + partStart cfg name A₀)
        (partSegs cfg name parts cx pr (partStart cfg name A₀) (exitsOf 0 A₀) ps)
  | [], _, _ => trivial
  | p :: ps, A₀, he => by
    have he' : parts = (A₀ ++ [p]) ++ ps := by rw [he]; simp
    cases hf : partFrag? p with
    | some f =>
      simp only [partSegs, hf]
      refine ⟨fun _ hTn => ?_, ?_⟩
      · by_cases hu : UserPart p f
        · exact hc.userOk he hf hu hTn
        · exact hc.dynOk he hf hu hTn
      · have := hc.partGood ps (A₀ ++ [p]) he'
        have e1 : partStart cfg name (A₀ ++ [p]) = partStart cfg name A₀ + f.prog.length := by
          simp only [partStart, bodyDirs_append, bodyDirs_cons_some _ _ hf, bodyDirs,
            List.append_nil, List.length_append]; omega
        have e2 : exitsOf 0 (A₀ ++ [p]) = exitsOf 0 A₀ := by
          rw [exitsOf_append, exitsOf_cons_some hf]; rfl
        rw [e1, e2] at this
        simpa [rpiece, Nat.add_assoc] using this
    | none =>
      obtain rfl := partFrag_none hf
      simp only [partSegs, hf]
      refine (allAt_append _ _ _ _).mpr ⟨hc.exitGood (fun k hk => early_pos he hk), ?_⟩
      have := hc.partGood ps (A₀ ++ [.earlyReturn]) he'
      have e1 : partStart cfg name (A₀ ++ [.earlyReturn]) =
          partStart cfg name A₀ + (exitProg (geometry cfg) name (exitsOf 0 A₀)).length := by
        simp only [partStart, bodyDirs_append, bodyDirs, List.append_nil, List.length_append]
        omega
      have e2 : exitsOf 0 (A₀ ++ [.earlyReturn]) = exitsOf 0 A₀ + 1 := by
        rw [exitsOf_append]; rfl
      rw [e1, e2] at this
      rw [gDirs_exitSegs hc.pac, Nat.add_assoc]
      exact this

/-- **Every body segment meets its obligations**, at its offset in the section. -/
theorem FnIn.bodyGood (hc : FnIn cfg name parts cx pr ds fo L) :
    AllAt (SegGood cx ds L) (fo + bodyStart cfg name) (bodySegs cfg name parts cx pr) := by
  refine (allAt_append _ _ _ _).mpr ⟨hc.partGood parts [] rfl, ?_⟩
  rw [gDirs_partSegs hc.pac, Nat.add_assoc]
  exact hc.exitGood (fun k hk => final_pos hk)

end

/-! ## The head's segments -/

section
variable {cfg : FrameConfig}

theorem strB_enter_noLoop {first : Step} {r₁ r₂ : List Step} (hf : ProForm cfg first r₁ none r₂)
    (lbl : Kraken.Label) : ∀ d ∈ (geometry cfg).enterProg lbl, strB d = true := by
  obtain ⟨h1, h2, h3⟩ := pf_noLoop hf
  rw [enterProg_noLoop hf]
  intro d hd
  simp only [List.mem_append] at hd
  rcases hd with hd | hd | hd | hd
  · exact strB_stepProg lbl h1 d hd
  · exact strB_stores _ _ d hd
  · exact strB_stores _ _ d hd
  · exact strB_flatMap lbl (fun s hs => by
      rcases List.mem_append.mp hs with hs | hs
      · exact h2 s hs
      · exact h3 s hs) d hd

theorem strB_headPre {first : Step} {r₁ : List Step} {q : Nat} {r₂ : List Step}
    (hf : ProForm cfg first r₁ (some q) r₂) (lbl : Kraken.Label) :
    ∀ d ∈ headPre cfg lbl first r₁ q, strB d = true := by
  obtain ⟨h1, h2, -⟩ := pf_noLoop hf
  intro d hd
  simp only [headPre, List.mem_append] at hd
  rcases hd with hd | hd | hd | hd | hd
  · exact strB_stepProg lbl h1 d hd
  · exact strB_stores _ _ d hd
  · exact strB_stores _ _ d hd
  · exact strB_flatMap lbl h2 d hd
  · exact strB_movInto _ _ d hd

theorem strB_post {first : Step} {r₁ : List Step} {q : Nat} {r₂ : List Step}
    (hf : ProForm cfg first r₁ (some q) r₂) (lbl : Kraken.Label) :
    ∀ d ∈ r₂.flatMap (stepProg lbl), strB d = true :=
  strB_flatMap lbl (pf_noLoop hf).2.2

theorem canaryStoreProg_noLabel (co : Nat) (l : Kraken.Label) :
    Kraken.Directive.label l ∉ canaryStoreProg co := fun hl => by
  simp only [canaryStoreProg, guardAddrProg, Emit.gotLoad, List.mem_append, List.mem_cons,
    List.mem_nil_iff, or_false] at hl
  rcases hl with (((hl | hl) | hl) | hl) | hl | hl
  · simp [Emit.adrp, Emit.ins] at hl
  · simp [Emit.ldr, Emit.ins] at hl
  · simp [Emit.ldr, Emit.ins] at hl
  · exact canaryAddr_label hl
  · simp [Emit.ins] at hl
  · simp [movZero, Emit.ins] at hl

/-- **The canary store as a segment of start states**, placed. -/
theorem canarySeg_good {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop}
    (hv : cfg.valid = true) {off : Nat} (hplace : Placed ds off (canarySeg cfg).seg.D)
    {Tn : St → Prop} (hTn : ∀ σ, (canarySeg cfg).Out σ → Tn σ) :
    SegOk cx ds L off (canarySeg cfg).seg Tn := by
  simp only [canarySeg, strSeg] at hplace hTn ⊢
  have hend : ∀ σ, Start (geometry cfg) σ → Tn (run σ (geometry cfg).canaryStore.prog) :=
    fun σ h => hTn _ (canary_start hv h)
  unfold Geometry.canaryStore at hplace hend ⊢
  split
  · rename_i o ho
    have hp : cfg.stackProtector = true := by
      rw [geometry_canaryOff] at ho; split at ho
      · assumption
      · cases ho
    have ho' : o = cfg.canaryOff := by
      rw [geometry_canaryOff] at ho; simp only [hp, ↓reduceIte] at ho
      exact (Option.some.inj ho).symm
    subst ho'
    simp only [ho] at hplace hend
    have hbb : (geometry cfg).bodyBase = cfg.bodyBase := rfl
    rw [hbb] at hplace hend
    show SegOk cx ds L off ⟨canaryStoreProg (cfg.bodyBase + cfg.canaryOff),
      straightT (Start (geometry cfg)) (canaryStoreProg (cfg.bodyBase + cfg.canaryOff))⟩ Tn
    have hin := store_in hp hv
    have hnl := canaryStoreProg_noLabel (cfg.bodyBase + cfg.canaryOff)
    have hstep : ∀ i (hi : i < (canaryStoreProg (cfg.bodyBase + cfg.canaryOff)).length) (σ : St),
        straightT (Start (geometry cfg)) (canaryStoreProg (cfg.bodyBase + cfg.canaryOff)) i σ →
        Seg.after ⟨canaryStoreProg (cfg.bodyBase + cfg.canaryOff),
          straightT (Start (geometry cfg)) (canaryStoreProg (cfg.bodyBase + cfg.canaryOff))⟩ Tn
          (i + 1) (nextD σ (canaryStoreProg (cfg.bodyBase + cfg.canaryOff))[i]) := by
      rintro i hi _ ⟨σ, hσ, rfl⟩
      simp only [Seg.after]
      split
      · exact ⟨σ, hσ, (run_take_succ hi σ).symm⟩
      · have : i + 1 = (canaryStoreProg (cfg.bodyBase + cfg.canaryOff)).length := by omega
        rw [← run_take_succ hi, this, List.take_length]; exact hend σ hσ
    refine frameSeg_ok hplace (fun i σ hi ⟨σ₀, h₀, he⟩ => ?_)
      ⟨fun i l h => absurd (List.mem_of_getElem? h) (hnl l), fun i x h _ σ hσ => ?_,
        fun i x l h hl => ?_, fun i x h hk => ?_, fun i d h hx hl σ hσ => ?_⟩
      (fun l hl => absurd hl (hnl l)) ?_ (fun x hx => (hin x hx).1)
      (fun x t hx ht => by rw [(hin x hx).2] at ht; cases ht)
    · subst he
      exact run_keep (fun x hx => (hin x (List.mem_of_mem_take hx)).1.keep) h₀.body
    · obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
      have := hstep i hi σ hσ; rwa [he] at this
    · rw [edgeLabels_nil (hin x (List.mem_of_getElem? h)).2
        (isBr_false (hin x (List.mem_of_getElem? h)).1.ret)] at hl
      cases hl
    · obtain ⟨r, l, rfl, -⟩ := kind_loop' hk
      have := (hin _ (List.mem_of_getElem? h)).2; cases this
    · obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
      have := hstep i hi σ hσ
      rw [he] at this
      cases d with
      | instr y => exact absurd rfl (hx y)
      | label l => exact absurd rfl (hl l)
      | _ => exact this
    · rw [canaryStoreProg_eq]
      refine adrp_guard (fun x hx => by cases hx) (fun x hx => ?_)
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with (hx | hx) | hx | hx
      · cases hx; rfl
      · exact (canaryAddr_in (g := geometry cfg) (D := []) hx).2.1
      · cases hx; rfl
      · cases hx; rfl
  · exact segOk_nil

end

/-! ## The prologue's segments -/

theorem endsLab_noLabel {D : List Directive} (h : ∀ l, Kraken.Directive.label l ∉ D) :
    endsLab D = false := by
  unfold endsLab
  split
  · rename_i l hl; exact absurd (List.mem_of_getLast? hl) (h l)
  · rfl

theorem seamFrom_false : ∀ {gs : List GSeg}, (∀ g ∈ gs, endsLab g.seg.D = false) →
    SeamFrom false gs
  | [], _ => trivial
  | g :: gs, h => by
    have : (if g.seg.D = [] then false else endsLab g.seg.D) = false := by
      split
      · rfl
      · exact h g List.mem_cons_self
    simp only [SeamFrom, this]
    exact ⟨fun h' => (nomatch h'), seamFrom_false (fun g' hg => h g' (List.mem_cons_of_mem _ hg))⟩

/-- **The prologue's segments**, from the signed state `σs` to start states: its directives, the
chain's obligations, and each segment's, given the probe label's typing. -/
structure ProOk (cfg : FrameConfig) (cx : Ctx) (lbl : Kraken.Label) (pro : List GSeg) : Prop where
  dirs : gDirs pro = (geometry cfg).enterProg lbl
  link : LinkedFrom (· = σs) pro
  out : ∀ σ, outOf (· = σs) pro σ → Start (geometry cfg) σ
  pass : ∀ g ∈ pro, g.Pass
  join : ∀ g ∈ pro, ∀ l, Kraken.Directive.label l ∈ g.seg.D → ∀ a b, Ok (g.lab l) a →
    Ok (g.lab l) b → Ok (g.lab l) (join a b)
  lf : ∀ g ∈ pro, LoopFree g.seg.D
  ends : ∀ g ∈ pro, endsLab g.seg.D = false
  good : ∀ (ds : Array Directive) (L : Kraken.Label → St → Prop),
    (Kraken.Directive.label lbl ∈ gDirs pro → cx.entry lbl = false) →
    (∀ g ∈ pro, ∀ l, Kraken.Directive.label l ∈ g.seg.D → ∀ σ, L l σ ↔ g.lab l σ) →
    ∀ off, AllAt (fun off g => Placed ds off g.seg.D → SegGood cx ds L off g) off pro

theorem σs_inv : ∀ σ, σ = σs → σ.ph = some .body ∧ σ.copy = none ∧ σ.lr ≠ .authed := by
  rintro _ rfl; exact ⟨rfl, rfl, by simp [σs]⟩

theorem strSeg_good {cx : Ctx} {ds : Array Directive} {L : Kraken.Label → St → Prop} {off : Nat}
    {D : List Directive} {P Q : St → Prop} (hD : ∀ d ∈ D, strB d = true)
    (hP : ∀ σ, P σ → σ.ph = some .body ∧ σ.copy = none ∧ σ.lr ≠ .authed)
    (hQ : ∀ σ, P σ → Q (run σ D)) : SegGood cx ds L off (strSeg D P Q) := fun _ hTn =>
  straightSeg_body hD (strB_adrp hD) hP (fun _ σ h => hTn _ (hQ σ h))

theorem strSeg_facts {D : List Directive} {P Q : St → Prop} (hD : ∀ d ∈ D, strB d = true) :
    (∀ l, Kraken.Directive.label l ∈ (strSeg D P Q).seg.D → ∀ a b, Ok ((strSeg D P Q).lab l) a →
      Ok ((strSeg D P Q).lab l) b → Ok ((strSeg D P Q).lab l) (join a b)) ∧
    LoopFree (strSeg D P Q).seg.D ∧ endsLab (strSeg D P Q).seg.D = false :=
  ⟨fun _ _ a b _ _ => true_join a b, loopFree_noLabel (strB_noLabel hD),
    endsLab_noLabel (strB_noLabel hD)⟩

/-- **The prologue's segments exist**, by the prologue's three forms (`head_start`). -/
theorem proOk_exists {cfg : FrameConfig} (hv : cfg.valid = true) (cx : Ctx) (lbl : Kraken.Label) :
    ∃ pro, ProOk cfg cx lbl pro := by
  rcases head_start hv lbl with ⟨hE, hS⟩ | ⟨first, r₁, r₂, hf, hS⟩ | ⟨first, r₁, q, r₂, hf, hE, hS⟩
  · exact ⟨[], ⟨hE.symm, trivial, fun σ h => by cases h; exact hS, by simp, by simp, by simp,
      by simp, fun _ _ _ _ _ => trivial⟩⟩
  · have hD := strB_enter_noLoop hf lbl
    obtain ⟨hj, hl, he⟩ := strSeg_facts (P := (· = σs)) (Q := Start (geometry cfg)) hD
    refine ⟨[strSeg ((geometry cfg).enterProg lbl) (· = σs) (Start (geometry cfg))],
      ⟨by simp [strSeg], ⟨fun σ h => h, trivial⟩, fun σ h => h, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp only [List.mem_singleton]; rintro g rfl
      exact strSeg_pass (fun h σ hσ => by subst hσ; rw [h] at hS; exact hS)
    · simp only [List.mem_singleton]; rintro g rfl; exact hj
    · simp only [List.mem_singleton]; rintro g rfl; exact hl
    · simp only [List.mem_singleton]; rintro g rfl; exact he
    · intro ds L _ _ off
      exact ⟨fun _ => strSeg_good hD σs_inv (fun σ h => by subst h; exact hS), trivial⟩
  · have hpre := head_pre hv hf lbl
    have h1 := strB_headPre hf lbl
    have h3 := strB_post hf lbl
    have hq := (hf.loop q rfl).1
    have hc := headSt_inv (headSt_counted (cfg := cfg) (t := Step.run r₁ (first.apply .entry)) hq)
    rw [← hpre] at hc
    obtain ⟨hj1, hl1, he1⟩ := strSeg_facts (P := (· = σs))
      (Q := (· = run σs (headPre cfg lbl first r₁ q))) h1
    obtain ⟨hj3, hl3, he3⟩ := strSeg_facts
      (P := (· = counted (run σs (headPre cfg lbl first r₁ q)))) (Q := Start (geometry cfg)) h3
    refine ⟨[strSeg (headPre cfg lbl first r₁ q) (· = σs) (· = run σs (headPre cfg lbl first r₁ q)),
      loopSeg lbl (run σs (headPre cfg lbl first r₁ q)),
      strSeg (r₂.flatMap (stepProg lbl)) (· = counted (run σs (headPre cfg lbl first r₁ q)))
        (Start (geometry cfg))],
      ⟨by simp [strSeg, loopSeg, hE], ⟨fun σ h => h, fun σ h => h, fun σ h => h, trivial⟩,
        fun σ h => h, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro g (rfl | rfl | rfl)
      · exact strSeg_pass (fun h σ hσ => by subst hσ; rw [h]; rfl)
      · exact ⟨fun _ σ h => by simpa [loopSeg, loopT] using h, fun h => by
          simp [loopSeg, loopTail] at h⟩
      · exact strSeg_pass (fun h σ hσ => by subst hσ; rw [h] at hS; exact hS)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro g (rfl | rfl | rfl)
      · exact hj1
      · exact fun _ _ a b ha hb => eq_join a b ha hb
      · exact hj3
    · simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro g (rfl | rfl | rfl)
      · exact hl1
      · exact loopFree_loopTail lbl
      · exact hl3
    · simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro g (rfl | rfl | rfl)
      · exact he1
      · rfl
      · exact he3
    · intro ds L hent hL off
      refine ⟨fun _ => strSeg_good h1 σs_inv (fun σ h => by subst h; rfl),
        fun hpl Tn hTn => loopSeg_ok hpl (hent (by simp [strSeg, loopSeg, loopTail]))
          (fun σ => hL _ (List.mem_cons_of_mem _ List.mem_cons_self) lbl
            (by simp [loopSeg, loopTail]) σ)
          (by rw [hpre]; rfl) (hTn _ rfl),
        fun _ => strSeg_good h3 (fun σ h => by subst h; exact hc) (fun σ h => by subst h; exact hS),
        trivial⟩

/-! ## The function's chain -/

theorem canaryStore_noLabel (cfg : FrameConfig) (l : Kraken.Label) :
    Kraken.Directive.label l ∉ (geometry cfg).canaryStore.prog := by
  unfold Geometry.canaryStore
  split
  · exact canaryStoreProg_noLabel _ l
  · simp

/-- **A function's segments**: its directives, linked from and to nothing, each passing its
entry states, its labels' typings join-closed, loop-free with no seam after a label (whatever
precedes it), and every segment's obligations met where it is placed, for a label typing that is
the segments' at their labels, in a section where the function is placed with code labels and the
probe loop's and canary checks' labels it emits no callable entry. -/
structure FnChain (cfg : FrameConfig) (name : String) (parts : List FnPart) (cx : Ctx)
    (gs : List GSeg) : Prop where
  dirs : gDirs gs = fnDirs cfg name parts
  link : LinkedFrom (fun _ => False) gs
  out : ∀ σ, outOf (fun _ => False) gs σ → False
  pass : ∀ g ∈ gs, g.Pass
  join : ∀ g ∈ gs, ∀ l, Kraken.Directive.label l ∈ g.seg.D → ∀ a b, Ok (g.lab l) a →
    Ok (g.lab l) b → Ok (g.lab l) (join a b)
  lf : ∀ g ∈ gs, LoopFree g.seg.D
  seam : ∀ b, SeamFrom b gs
  good : ∀ (ds : Array Directive) (fo : Nat) (L : Kraken.Label → St → Prop),
    Placed ds fo (fnDirs cfg name parts) →
    (∀ l, Kraken.Directive.label l ∈ fnDirs cfg name parts → cx.code l = true) →
    (∀ n, Kraken.Directive.label (okLabel name n) ∈ fnDirs cfg name parts →
      cx.entry (okLabel name n) = false ∧ cx.uncallable (okLabel name n) = false) →
    (Kraken.Directive.label (probeLabel name) ∈ fnDirs cfg name parts →
      cx.entry (probeLabel name) = false) →
    (∀ g ∈ gs, ∀ l, Kraken.Directive.label l ∈ g.seg.D → ∀ σ, L l σ ↔ g.lab l σ) →
    AllAt (fun off g => Placed ds off g.seg.D → SegGood cx ds L off g) fo gs

/-- **Every function `Frame.functionWith` emits with `pacRet`**, from a valid configuration and
parts it accepts meeting the body predicate, has its chain of segments. -/
theorem fnChain_exists {cfg : FrameConfig} {name : String} {parts : List FnPart} {cx : Ctx}
    {pr : PacRet} (hp : cfg.pacRet = some pr) (hv : cfg.valid = true)
    (hok : ∀ p ∈ parts, p.problem? (FnPart.Ctx.of cfg name parts) = none)
    (hpac : PacBody cfg name parts cx) : ∃ gs, FnChain cfg name parts cx gs := by
  obtain ⟨pro, hpro⟩ := proOk_exists hv cx (probeLabel name)
  have hRB : ∀ k σ, Reach cfg name parts cx k σ → Body (geometry cfg) σ :=
    fun _ _ h => reach_fnBody hok hpac h
  obtain ⟨hbl, hbo⟩ := bodySegs_linked (pr := pr) hRB (P := Start (geometry cfg))
    (fun σ h => .start h)
  have hcn := canaryStore_noLabel cfg
  refine ⟨nameSeg name :: signSeg pr :: (pro ++ canarySeg cfg :: bodySegs cfg name parts cx pr),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [gDirs_cons, gDirs_append, hpro.dirs, gDirs_bodySegs hp, fnDirs, headDirs, hp,
      nameSeg, signSeg, canarySeg, strSeg, List.cons_append, List.nil_append, List.append_assoc]
  · refine ⟨fun _ h => h.elim, fun _ h => h, (linkedFrom_append _ _ _).mpr ⟨hpro.link, ?_⟩⟩
    exact ⟨hpro.out, hbl⟩
  · intro σ h
    simp only [outOf, outOf_append] at h
    exact hbo σ h
  · intro g hg
    simp only [List.mem_cons, List.mem_append] at hg
    rcases hg with rfl | rfl | hg | rfl | hg
    · exact ⟨fun _ σ h => h.elim, fun h => by simp [nameSeg] at h⟩
    · exact ⟨fun _ σ h => straightT_zero h, fun h => by simp [signSeg, signProg] at h⟩
    · exact hpro.pass g hg
    · exact strSeg_pass (fun _ _ h => h)
    · exact bodySegs_pass hv hg
  · intro g hg
    simp only [List.mem_cons, List.mem_append] at hg
    rcases hg with rfl | rfl | hg | rfl | hg
    · exact fun _ _ a b ha hb => eq_join a b ha hb
    · exact fun _ _ a b _ _ => true_join a b
    · exact hpro.join g hg
    · exact fun _ _ a b _ _ => true_join a b
    · exact fun l _ a b ha hb => bodySegs_join hg l a b ha hb
  · intro g hg
    simp only [List.mem_cons, List.mem_append] at hg
    rcases hg with rfl | rfl | hg | rfl | hg
    · exact loopFree_of (by simp [nameSeg, subsp1, Frame.subImm, Emit.ins])
    · exact loopFree_noLabel (by simp [signSeg, signProg, paciaspInstr, Emit.ins])
    · exact hpro.lf g hg
    · exact loopFree_noLabel hcn
    · exact (bodySegs_loop hok hg).1
  · intro b
    refine ⟨fun _ => by simp [nameSeg, subsp1, Frame.subImm, Emit.ins], ?_⟩
    simp only [nameSeg, List.cons_ne_nil, ↓reduceIte, endsLab, List.getLast?_singleton]
    refine ⟨fun _ => by simp [signSeg, signProg, paciaspInstr, subsp1, Emit.ins, Frame.subImm], ?_⟩
    have hend : endsLab (signSeg pr).seg.D = false := rfl
    simp only [hend]
    rw [← List.singleton_append, ← List.append_assoc, seamFrom_append]
    refine ⟨seamFrom_false (fun g hg => ?_),
      seamFrom_of_noHead (fun g hg => (bodySegs_loop hok hg).2)⟩
    rcases List.mem_append.mp hg with hg | hg
    · exact hpro.ends g hg
    · simp only [List.mem_singleton] at hg; subst hg; exact endsLab_noLabel hcn
  · intro ds fo L hpl hcode hokl hent hL
    have hc : FnIn cfg name parts cx pr ds fo L := ⟨hp, hv, hok, hpac, hpl, hcode, hokl,
      fun g hg => hL g (by simp [hg])⟩
    refine ⟨fun _ Tn hTn => labelSeg_ok (fun σ h => hTn σ
        ((hL _ List.mem_cons_self name (by simp [nameSeg]) σ).mp h)) (hTn _ rfl),
      fun _ Tn hTn => signSeg_ok (hTn _ rfl), (allAt_append _ _ _ _).mpr
        ⟨hpro.good ds L (fun h => hent (by
          rw [hpro.dirs] at h; simp [fnDirs, headDirs, h])) (fun g hg => hL g (by simp [hg])) _,
          fun hpl' Tn hTn => canarySeg_good hv hpl' hTn, ?_⟩⟩
    have hoff : fo + (nameSeg name).seg.D.length + (signSeg pr).seg.D.length +
        (gDirs pro).length + (canarySeg cfg).seg.D.length = fo + bodyStart cfg name := by
      simp only [nameSeg, signSeg, canarySeg, strSeg, hpro.dirs, bodyStart, headDirs, hp,
        signProg, List.length_cons, List.length_nil, List.length_append]
      omega
    rw [hoff]
    exact allAt_imp (G := SegGood cx ds L) (fun off g h (_ : Placed ds off g.seg.D) => h)
      hc.bodyGood

end AArch64Asm.Pac.Gen
