/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Peephole.Planner
public import LeanX86Asm.Guarded

/-!
# Peephole: the refinement theorem

The runs the theorem is about are **runs to the next stop**: `Eventually (cstep S e) post init`
is Kraken's `Eventually (step1 e) post init`, except that every step must execute a directive of
positive size that is not a stop (`S` false). So such a run never executes a `call`, `ret`,
memory access, indirect jump or any other stop (`Peephole.isStop`): it ends at one, or at the
end of the program, in a state where `post` holds.

`Peephole.refines` is the theorem: if a plan passes the checker, then for any layouts of the
original program `p` and of the output `p'`, every run of `p` to the next stop from the start of
a block (in particular from any label: `refines_label`) is matched by the run of `p'` from the
corresponding place, with the same initial state: every run of `p'` reaches the corresponding
stop (or the end), in a state that agrees with one that `p` reaches there on everything but the
flags dead at that stop (`stopLive`: none at a `call` of one of `Config.abiCallees` and at a
`ret` under `Config.abiRet`, all at every other stop and at the end).

Code addresses are abstract: the layouts are arbitrary and different, and the theorem relates
states only at the corresponding stops and labels. `Peephole.simulation` (`Peephole.Simulation`)
is the stronger statement: a simulation step from states that may differ in memory, with no
assumption that the original's runs terminate.
-/

@[expose] public section

namespace LeanX86Asm.Peephole

open Kraken (Layout WellFormedLayout Labels label!)

/-! ## Runs to the next stop -/

/-- A step that executes a directive of positive size that is not a stop (`S`). -/
def cstep (S : Directive → Bool) (e : Executable) (st : MachineState)
    (P : MachineState → Prop) : Prop :=
  (∃ c ∈ Kraken.Executable.directivesAtAddress e st.pc, 0 < c.size ∧ S c.directive = false) ∧
    step1 e st P

/-- A run to the next stop is a run. -/
theorem Eventually.of_cstep {S : Directive → Bool} {e : Executable} {post : MachineState → Prop}
    {init : MachineState} (h : Eventually (cstep S e) post init) : Eventually (step1 e) post init :=
  Eventually.mono_trans (fun _ _ h => h.2) h

/-! ## Layouts -/

/-- A directive of size zero in every layout. -/
def zeroSize : Directive → Bool
  | .label _ => true
  | .byteArray a => a.size == 0
  | .word n _ => n == 0
  | .instr _ => false

section Layouts

variable {p : _root_.Program}

theorem size_eq_zero_iff [l : Layout p] {k : Nat} {d : Directive} (hd : p[k]? = some d) :
    l.size k = 0 ↔ zeroSize d = true := by
  unfold Layout.size
  rw [hd]
  cases d <;> simp [zeroSize, Nat.ne_of_gt (l.instrSize_pos k)]

theorem size_of_none [l : Layout p] {k : Nat} (hd : p[k]? = none) : l.size k = 0 := by
  unfold Layout.size
  rw [hd]

theorem sizeBefore_succ' [l : Layout p] (k : Nat) :
    (Kraken.Program.toExecutable p).sizeBefore (k + 1) =
      (Kraken.Program.toExecutable p).sizeBefore k + l.size k := by
  cases hk : p[k]? with
  | some d =>
    exact Kraken.Executable.sizeBefore_succ _ (c := ⟨d, l.size k⟩)
      (by simp [Kraken.Layout.apply_getElem?, hk])
  | none =>
    rw [size_of_none hk]
    have : (Kraken.Program.toExecutable p).program.length ≤ k := by
      simp [Kraken.Layout.apply]
      exact List.getElem?_eq_none_iff.mp hk
    simp [Kraken.Executable.sizeBefore, List.take_of_length_le this,
      List.take_of_length_le (Nat.le_succ_of_le this)]

theorem addrOf_succ' [l : Layout p] (k : Nat) :
    (Kraken.Program.toExecutable p).addrOf (k + 1) =
      (Kraken.Program.toExecutable p).addrOf k + .ofNat (l.size k) := by
  simp only [Kraken.Executable.addrOf, sizeBefore_succ', Int64.ofNat_add, Int64.add_assoc]

theorem addrOf_eq_of_zero [l : Layout p] {k m : Nat} (hkm : k ≤ m)
    (hz : ∀ i, k ≤ i → i < m → l.size i = 0) :
    (Kraken.Program.toExecutable p).addrOf k = (Kraken.Program.toExecutable p).addrOf m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, addrOf_succ', hz (k + j) (by omega) (by omega),
      ih (by omega) (fun i h1 h2 => hz i h1 (by omega))]
    simp

/-- Equal addresses, the second of a directive of positive size or the end: the first index is
at most the second, and everything in between has size zero. -/
theorem addrOf_eq_inv [l : WellFormedLayout p] {k m : Nat} (hk : k ≤ p.length)
    (hm : m = p.length ∨ 0 < l.size m)
    (h : (Kraken.Program.toExecutable p).addrOf k = (Kraken.Program.toExecutable p).addrOf m) :
    k ≤ m ∧ ∀ i, k ≤ i → i < m → l.size i = 0 := by
  have hs := Kraken.Program.sizeBefore_eq_of_addrOf_eq p h
  have hkm : k ≤ m := by
    rcases hm with rfl | hm
    · exact hk
    · refine Nat.le_of_not_lt fun hlt => ?_
      have h1 := (Kraken.Program.toExecutable p).sizeBefore_mono (Nat.succ_le_of_lt hlt)
      rw [sizeBefore_succ'] at h1
      omega
  refine ⟨hkm, fun i h1 h2 => ?_⟩
  have a := (Kraken.Program.toExecutable p).sizeBefore_mono h1
  have b := (Kraken.Program.toExecutable p).sizeBefore_mono (Nat.succ_le_of_lt h2)
  rw [sizeBefore_succ'] at b
  omega

/-- The program's unique labels: a label's first index is any index where it is. -/
theorem findIdx_label (hn : (Kraken.Program.labels p).Nodup) {k : Nat} {lbl : Label}
    (hk : p[k]? = some (.label lbl)) : p.findIdx? (·.isLabel lbl) = some k := by
  induction p generalizing k with
  | nil => simp at hk
  | cons d p ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp [List.findIdx?_cons]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      have hd : d.isLabel lbl = false := by
        cases d with
        | label l' =>
          simp only [Kraken.Directive.isLabel, beq_eq_false_iff_ne]
          rintro rfl
          simp only [Kraken.Program.labels, List.filterMap_cons, List.nodup_cons] at hn
          exact hn.1 (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hk, rfl⟩)
        | _ => rfl
      have hn' : (Kraken.Program.labels p).Nodup := by
        cases d <;> simp_all [Kraken.Program.labels]
      rw [List.findIdx?_cons, hd, ih hn' hk]
      rfl

theorem label_eq_addrOf [l : WellFormedLayout p] {k : Nat} {lbl : Label}
    (hk : p[k]? = some (.label lbl)) :
    @label! (Kraken.Executable.labels (Kraken.Program.toExecutable p)) lbl =
      (Kraken.Program.toExecutable p).addrOf k :=
  Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (findIdx_label l.unique_labels hk))

/-- The effect of a step at the directive `k`. -/
abbrev StepAt (p : _root_.Program) [Layout p] (k : Nat) (d : Directive) (s : MachineData)
    (P : MachineState → Prop) : Prop :=
  letI := Kraken.Executable.labels (Kraken.Program.toExecutable p)
  Kraken.Effects.All P (d.interp s
    ⟨(Kraken.Program.toExecutable p).addrOf k, (Kraken.Program.toExecutable p).addrOf (k + 1)⟩
    (fun s' => .done ⟨s', (Kraken.Program.toExecutable p).addrOf (k + 1)⟩)
    (fun a s' => .done ⟨s', a⟩))

theorem step1_iff [l : WellFormedLayout p] {k : Nat} {d : Directive} (hd : p[k]? = some d)
    (hz : 0 < l.size k) (s : MachineData) (P : MachineState → Prop) :
    step1 (Kraken.Program.toExecutable p) ⟨s, (Kraken.Program.toExecutable p).addrOf k⟩ P ↔
      StepAt p k d s P := by
  have hsucc := addrOf_succ' (p := p) k
  unfold step1 Executable.step
  dsimp only
  have h2 := @Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Executable.labels (Kraken.Program.toExecutable p)) _ p _ _ _
    (Kraken.Program.directivesAtAddress_addrOf p hd hz) s (fun pc s => .done ⟨s, pc⟩)
  dsimp only [List.toExecutable, Kraken.Program.toExecutable] at h2 ⊢
  erw [h2]
  simp only [Directives.interp, ← hsucc]

/-- **Step inversion**: a step to the next stop executes a directive of positive size, at its
address, that is not a stop. -/
theorem cstep_inv [l : WellFormedLayout p] {S : Directive → Bool} {st : MachineState}
    {P : MachineState → Prop} (h : cstep S (Kraken.Program.toExecutable p) st P) :
    ∃ k d, p[k]? = some d ∧ 0 < l.size k ∧ st.pc = (Kraken.Program.toExecutable p).addrOf k ∧
      S d = false ∧ StepAt p k d st.data P := by
  obtain ⟨⟨c, hc, hpos, hS⟩, hstep⟩ := h
  obtain ⟨i, rfl, hi⟩ := Kraken.Program.mem_directivesAtAddress p hc
  have hd : p[(i : Nat)]? = some p[i] := List.getElem?_eq_getElem i.isLt
  refine ⟨i, p[i], hd, hpos, hi.symm, hS, ?_⟩
  obtain ⟨s, pc⟩ := st
  dsimp only at hi
  subst hi
  exact (step1_iff hd hpos s P).mp hstep

theorem cstep_intro [l : WellFormedLayout p] {S : Directive → Bool} {k : Nat} {d : Directive}
    (hd : p[k]? = some d) (hz : 0 < l.size k) (hS : S d = false) {s : MachineData}
    {P : MachineState → Prop} (h : StepAt p k d s P) :
    cstep S (Kraken.Program.toExecutable p) ⟨s, (Kraken.Program.toExecutable p).addrOf k⟩ P := by
  refine ⟨?_, (step1_iff hd hz s P).mpr h⟩
  obtain ⟨pre, hpre, -⟩ := Kraken.Program.directivesAtAddress_addrOf p hd hz
  exact ⟨_, hpre ▸ List.mem_append_right _ List.mem_cons_self, hz, hS⟩

end Layouts

/-! ## The semantics of jumps -/

theorem jcc_interp [Labels] [SymbolResolver] (cc : CondCode) (l : Label) (s : MachineData)
    (r : Std.Rco Int64) (n : MachineData → _root_.Effects) (j : Int64 → MachineData → _root_.Effects)
    (P : MachineState → Prop) :
    Kraken.Effects.All P (Instr.interp (jccInstr cc l) s r n j) ↔
      if cc.interp s.status then Kraken.Effects.All P (j (label! l) s)
      else Kraken.Effects.All P (n s) := by
  simp only [jccInstr, Instr.interp, Operation.interp, Kraken.Effects.All]
  split <;> rfl

theorem jmp_interp [Labels] [SymbolResolver] (l : Label) (s : MachineData)
    (r : Std.Rco Int64) (n : MachineData → _root_.Effects) (j : Int64 → MachineData → _root_.Effects)
    (P : MachineState → Prop) :
    Kraken.Effects.All P (Instr.interp (jmpInstr l) s r n j) ↔
      Kraken.Effects.All P (j (label! l) s) := by
  simp only [jmpInstr, Instr.interp, Operation.interp, RelRegOrMem.interp, ConstExpr.interp!,
    Kraken.Effects.All, Int64.add_sub_cancel_left, Int64.ofBitVec_toBitVec_ksimp]

/-! ## Steps at the kinds -/

section Kinds

variable {p : _root_.Program} [Layout p]

theorem stepAt_run (k : Nat) (i : RInstr) (s : MachineData) (P : MachineState → Prop) :
    StepAt p k (Kind.run i).toDirective s P ↔
      ∀ x, P ⟨i.run s x, (Kraken.Program.toExecutable p).addrOf (k + 1)⟩ := by
  letI := Kraken.Executable.labels (Kraken.Program.toExecutable p)
  exact RInstr.interp_all i s _ _ _ P

theorem stepAt_jcc (k : Nat) (cc : CondCode) (l : Label) (s : MachineData)
    (P : MachineState → Prop) :
    StepAt p k (Kind.jcc cc l).toDirective s P ↔
      if cc.interp s.status then
        P ⟨s, @label! (Kraken.Executable.labels (Kraken.Program.toExecutable p)) l⟩
      else P ⟨s, (Kraken.Program.toExecutable p).addrOf (k + 1)⟩ := by
  letI := Kraken.Executable.labels (Kraken.Program.toExecutable p)
  exact jcc_interp cc l s _ _ _ P

theorem stepAt_jmp (k : Nat) (l : Label) (s : MachineData) (P : MachineState → Prop) :
    StepAt p k (Kind.jmp l).toDirective s P ↔
      P ⟨s, @label! (Kraken.Executable.labels (Kraken.Program.toExecutable p)) l⟩ := by
  letI := Kraken.Executable.labels (Kraken.Program.toExecutable p)
  exact jmp_interp l s _ _ _ P

end Kinds

theorem Kind.zeroSize_toDirective {K : Kind} (h : K.inWindow = true) :
    zeroSize K.toDirective = false := by
  cases K <;> simp_all [Kind.inWindow, Kind.toDirective, zeroSize]

theorem Kind.labels_toDirective {K : Kind} (h : K.inWindow = true) :
    ∀ l, K.toDirective ≠ .label l := by
  cases K <;> simp_all [Kind.inWindow, Kind.toDirective]

/-- **Running a window forward**: from the start of a window of a program, every run reaches
where the window's runs leave it. -/
theorem eventually_window {q : _root_.Program} [lq : WellFormedLayout q]
    {R : MachineState → Prop} :
    ∀ (ws : List Kind) (m : Nat) (u : MachineData),
      (∀ i (h : i < ws.length), q[m + i]? = some ws[i].toDirective) →
      (∀ K ∈ ws, K.inWindow = true ∧ isStop q K.toDirective = false) →
      (∀ e t, Win ws u e t →
        Eventually (cstep (isStop q) (Kraken.Program.toExecutable q)) R
          ⟨t, match e with
            | .fall => (Kraken.Program.toExecutable q).addrOf (m + ws.length)
            | .jump l => @label! (Kraken.Executable.labels (Kraken.Program.toExecutable q)) l⟩) →
      Eventually (cstep (isStop q) (Kraken.Program.toExecutable q)) R
        ⟨u, (Kraken.Program.toExecutable q).addrOf m⟩
  | [], m, u, _, _, h => by simpa using h .fall u (.nil u)
  | K :: ws, m, u, hq, hK, h => by
    have hd : q[m]? = some K.toDirective := hq 0 (by simp)
    have ⟨hw, hS⟩ := hK K List.mem_cons_self
    have hz : 0 < lq.size m := Nat.pos_of_ne_zero fun h0 => by
      have := (size_eq_zero_iff hd).mp h0
      simp [Kind.zeroSize_toDirective hw] at this
    have hq' : ∀ i (h : i < ws.length), q[m + 1 + i]? = some ws[i].toDirective := fun i hi => by
      have := hq (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
    have hK' : ∀ K ∈ ws, K.inWindow = true ∧ isStop q K.toDirective = false :=
      fun K' hK'' => hK K' (List.mem_cons_of_mem _ hK'')
    have hlen : m + 1 + ws.length = m + (K :: ws).length := by simp; omega
    refine .step _ _ (cstep_intro hd hz hS ?_) fun _ h => h
    cases K with
    | run i =>
      rw [stepAt_run]
      intro x
      refine eventually_window ws (m + 1) _ hq' hK' fun e t hw' => ?_
      have := h e t (.run x hw')
      cases e <;> simpa [hlen] using this
    | jcc cc l =>
      rw [stepAt_jcc]
      split <;> rename_i hc
      · exact h _ _ (.jccTaken hc)
      · refine eventually_window ws (m + 1) _ hq' hK' fun e t hw' => ?_
        have := h e t (.jccFall (by simpa using hc) hw')
        cases e <;> simpa [hlen] using this
    | jmp l =>
      rw [stepAt_jmp]
      exact h _ _ .jmp
    | label l => simp [Kind.inWindow] at hw
    | stop => simp [Kind.inWindow] at hw

theorem Win.target {ws : List Kind} {s : MachineData} {l : Label} {t : MachineData}
    (h : Win ws s (.jump l) t) : ∃ K ∈ ws, K.target = some l := by
  generalize he : Exit.jump l = e at h
  induction h with
  | nil => cases he
  | run _ _ ih => obtain ⟨K, hK, h⟩ := ih he; exact ⟨K, List.mem_cons_of_mem _ hK, h⟩
  | jccTaken => cases he; exact ⟨_, List.mem_cons_self, rfl⟩
  | jccFall _ _ ih => obtain ⟨K, hK, h⟩ := ih he; exact ⟨K, List.mem_cons_of_mem _ hK, h⟩
  | jmp => cases he; exact ⟨_, List.mem_cons_self, rfl⟩

/-! ## Blocks -/

section Blocks

/-- The index of block `j`'s first directive in `bs.flatMap f`. -/
def bStart (f : Block → List Directive) (bs : List Block) (j : Nat) : Nat :=
  ((bs.take j).map fun b => (f b).length).sum

theorem oStart_eq (bs : List Block) (j : Nat) : oStart bs j = bStart Block.src bs j := rfl
theorem nStart_eq (bs : List Block) (j : Nat) : nStart bs j = bStart Block.tgt bs j := rfl

variable (f : Block → List Directive)

theorem bStart_succ {bs : List Block} {j : Nat} (hj : j < bs.length) :
    bStart f bs (j + 1) = bStart f bs j + (f bs[j]).length := by
  unfold bStart
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.map_append, List.sum_append]
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero]

theorem bStart_length (bs : List Block) : bStart f bs bs.length = (bs.flatMap f).length := by
  simp [bStart, List.length_flatMap]

theorem bStart_mono (bs : List Block) {j j' : Nat} (h : j ≤ j') :
    bStart f bs j ≤ bStart f bs j' := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [bStart, List.take_add]

theorem getElem_bStart (bs : List Block) {j : Nat} (hj : j < bs.length) {i : Nat}
    (hi : i < (f bs[j]).length) :
    (bs.flatMap f)[bStart f bs j + i]? = (f bs[j])[i]? := by
  have hb : bs.flatMap f = (bs.take j).flatMap f ++ (f bs[j] ++ (bs.drop (j + 1)).flatMap f) := by
    rw [← List.flatMap_cons, ← List.flatMap_append]
    simp
  have hl : ((bs.take j).flatMap f).length = bStart f bs j := by
    simp [bStart, List.length_flatMap]
  rw [hb, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

theorem block_of :
    ∀ (bs : List Block) (k : Nat), k < (bs.flatMap f).length →
      ∃ j, ∃ hj : j < bs.length, ∃ i, i < (f bs[j]).length ∧ k = bStart f bs j + i
  | [], k, h => by simp at h
  | b :: bs, k, h => by
    by_cases hk : k < (f b).length
    · exact ⟨0, by simp, k, by simpa using hk, by simp [bStart]⟩
    · have h' : k - (f b).length < (bs.flatMap f).length := by
        rw [List.flatMap_cons, List.length_append] at h; omega
      obtain ⟨j, hj, i, hi, he⟩ := block_of bs _ h'
      refine ⟨j + 1, by simpa using hj, i, by simpa using hi, ?_⟩
      simp [bStart] at he ⊢
      omega

end Blocks

/-! ## What a valid plan gives -/

section Valid

variable {cfg : Config} {p : _root_.Program} {pl : Plan}

theorem Plan.Valid.src_get (hv : pl.Valid cfg p) {j : Nat} (hj : j < pl.blocks.length) {i : Nat}
    (hi : i < pl.blocks[j].src.length) :
    p[oStart pl.blocks j + i]? = pl.blocks[j].src[i]? := by
  rw [oStart_eq]
  conv => lhs; rw [← hv.src]
  exact getElem_bStart Block.src pl.blocks hj hi

theorem Plan.tgt_get {j : Nat} (hj : j < pl.blocks.length) {i : Nat}
    (hi : i < pl.blocks[j].tgt.length) :
    pl.output[nStart pl.blocks j + i]? = pl.blocks[j].tgt[i]? :=
  getElem_bStart Block.tgt pl.blocks hj hi

theorem Plan.Valid.oStart_length (hv : pl.Valid cfg p) : oStart pl.blocks pl.blocks.length = p.length := by
  rw [oStart_eq, bStart_length, hv.src]

theorem Plan.nStart_length : nStart pl.blocks pl.blocks.length = pl.output.length := by
  rw [nStart_eq, bStart_length]
  rfl

theorem Plan.Valid.src_pos (hv : pl.Valid cfg p) {j : Nat} (hj : j < pl.blocks.length) :
    0 < pl.blocks[j].src.length := by
  cases hb : pl.blocks[j] with
  | keep d => simp [Block.src]
  | rw old new =>
    have := (hv.rw j hj old new hb).ne
    simp [Block.src]
    exact List.length_pos_iff.mpr this

theorem Plan.Valid.oStart_lt (hv : pl.Valid cfg p) {j j' : Nat} (h : j < j')
    (hj' : j' ≤ pl.blocks.length) : oStart pl.blocks j < oStart pl.blocks j' := by
  have h1 := bStart_succ Block.src (bs := pl.blocks) (j := j) (by omega)
  have h2 := bStart_mono Block.src pl.blocks (show j + 1 ≤ j' from h)
  have := hv.src_pos (j := j) (by omega)
  simp only [oStart_eq]
  omega

theorem Plan.Valid.le_of_oStart_le (hv : pl.Valid cfg p) {j j' : Nat}
    (hj : j ≤ pl.blocks.length) (h : oStart pl.blocks j ≤ oStart pl.blocks j') : j ≤ j' :=
  Nat.le_of_not_lt fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hv.oStart_lt h' hj) h)

theorem Plan.oStart_succ {j : Nat} (hj : j < pl.blocks.length) :
    oStart pl.blocks (j + 1) = oStart pl.blocks j + pl.blocks[j].src.length :=
  bStart_succ Block.src hj

theorem Plan.nStart_succ {j : Nat} (hj : j < pl.blocks.length) :
    nStart pl.blocks (j + 1) = nStart pl.blocks j + pl.blocks[j].tgt.length :=
  bStart_succ Block.tgt hj

/-- Every index is in a block. -/
theorem Plan.Valid.block_of (hv : pl.Valid cfg p) {k : Nat} (hk : k < p.length) :
    ∃ j, ∃ hj : j < pl.blocks.length, ∃ i, i < pl.blocks[j].src.length ∧
      k = oStart pl.blocks j + i := by
  rw [← hv.src] at hk
  exact _root_.LeanX86Asm.Peephole.block_of Block.src pl.blocks k hk

theorem Plan.Valid.rw_get (hv : pl.Valid cfg p) {j : Nat} (hj : j < pl.blocks.length)
    {old new : List Kind} (hb : pl.blocks[j] = .rw old new) {i : Nat} (hi : i < old.length) :
    p[oStart pl.blocks j + i]? = some old[i].toDirective := by
  have := hv.src_get hj (i := i) (by simp [hb, Block.src, hi])
  simp [this, hb, Block.src, hi]

theorem Plan.rw_tget {j : Nat} (hj : j < pl.blocks.length)
    {old new : List Kind} (hb : pl.blocks[j] = .rw old new) {i : Nat} (hi : i < new.length) :
    pl.output[nStart pl.blocks j + i]? = some new[i].toDirective := by
  have := Plan.tgt_get hj (pl := pl) (i := i) (by simp [hb, Block.tgt, hi])
  simp [this, hb, Block.tgt, hi]

theorem Plan.Valid.keep_get (hv : pl.Valid cfg p) {j : Nat} (hj : j < pl.blocks.length)
    {d : Directive} (hb : pl.blocks[j] = .keep d) : p[oStart pl.blocks j]? = some d := by
  have := hv.src_get hj (i := 0) (by simp [hb, Block.src])
  simpa [hb, Block.src] using this

theorem Plan.keep_tget {j : Nat} (hj : j < pl.blocks.length)
    {d : Directive} (hb : pl.blocks[j] = .keep d) : pl.output[nStart pl.blocks j]? = some d := by
  have := Plan.tgt_get hj (pl := pl) (i := 0) (by simp [hb, Block.tgt])
  simpa [hb, Block.tgt] using this

/-- A label is a block of its own. -/
theorem Plan.Valid.label_block (hv : pl.Valid cfg p) {k : Nat} {l : Label}
    (hk : p[k]? = some (.label l)) :
    ∃ j, ∃ hj : j < pl.blocks.length, oStart pl.blocks j = k ∧ pl.blocks[j] = .keep (.label l) := by
  obtain ⟨j, hj, i, hi, rfl⟩ := hv.block_of (List.getElem?_eq_some_iff.mp hk).1
  have hs := hv.src_get hj hi
  rw [hk] at hs
  cases hb : pl.blocks[j] with
  | keep d =>
    simp only [hb, Block.src, List.length_singleton, Nat.lt_one_iff] at hi hs
    subst hi
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    exact ⟨j, hj, rfl, hb⟩
  | rw old new =>
    simp only [hb, Block.src, List.length_map, List.getElem?_map] at hi hs
    rw [List.getElem?_eq_getElem hi] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    exact absurd hs.symm (Kind.labels_toDirective
      ((hv.rw j hj old new hb).oldWin _ (List.getElem_mem hi)) l)

private theorem flatMap_congr' {α β : Type} {f g : α → List β} :
    ∀ bs : List α, (∀ b ∈ bs, f b = g b) → bs.flatMap f = bs.flatMap g
  | [], _ => rfl
  | b :: bs, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h b List.mem_cons_self,
      flatMap_congr' bs fun b' hb' => h b' (List.mem_cons_of_mem _ hb')]

theorem labels_window {ks : List Kind} (h : ∀ K ∈ ks, K.inWindow = true) :
    Kraken.Program.labels (ks.map Kind.toDirective) = [] := by
  simp only [Kraken.Program.labels, List.filterMap_map, List.filterMap_eq_nil_iff]
  intro K hK
  have := h K hK
  cases K <;> simp_all [Kind.inWindow, Kind.toDirective]

/-- The output has the same labels. -/
theorem Plan.Valid.labels_output (hv : pl.Valid cfg p) :
    Kraken.Program.labels pl.output = Kraken.Program.labels p := by
  conv => rhs; rw [← hv.src]
  simp only [Plan.output, Kraken.Program.labels, List.filterMap_flatMap]
  apply flatMap_congr'
  intro b hb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  cases hb' : pl.blocks[j] with
  | keep d => rfl
  | rw old new =>
    have hc := hv.rw j hj old new hb'
    have h1 := labels_window hc.oldWin
    have h2 := labels_window hc.newWin
    simp only [Kraken.Program.labels] at h1 h2
    simp only [Block.tgt, Block.src, h1, h2]

theorem Plan.Valid.isStop_output (hv : pl.Valid cfg p) : isStop pl.output = isStop p := by
  funext d
  simp only [isStop, labelSet, hv.labels_output]

end Valid

/-! ## The observation relation -/

/-- `⟪p, k⟫`: the address of the directive `k` of `p` in its layout. -/
local notation "⟪" p ", " k "⟫" => Kraken.Executable.addrOf (Kraken.Program.toExecutable p) k

/-- `lbl⟪p, l⟫`: the address of the label `l` of `p` in its layout. -/
local notation "lbl⟪" p ", " l "⟫" =>
  @label! (Kraken.Executable.labels (Kraken.Program.toExecutable p)) l

/-- **The blocks where runs to the next stop end**: the end of the program (`j` the number of
blocks), and the stops of positive size (stops of size zero are data that execution passes
over). -/
def IsExit (p : _root_.Program) (bs : List Block) (j : Nat) : Prop :=
  j = bs.length ∨ ∃ d, bs[j]? = some (.keep d) ∧ isStop p d = true ∧ zeroSize d = false

/-- **The flags observed at an exit**: `stopLive` at a stop, all at the end. -/
def exitLive (cfg : Config) (bs : List Block) (j : Nat) : Flags :=
  match bs[j]? with
  | some (.keep d) => stopLive cfg d
  | _ => .all

/-- What a run of the original program reaches: an exit `j`, with `Q j` of the state. -/
def PostOld (p : _root_.Program) [Layout p] (bs : List Block) (Q : Nat → MachineData → Prop)
    (st : MachineState) : Prop :=
  ∃ j, IsExit p bs j ∧ st.pc = ⟪p, oStart bs j⟫ ∧ Q j st.data

/-- What a run of the output reaches: the corresponding exit `j`, in a state that agrees with
one satisfying `Q j` on everything but the flags not observed there. -/
def PostNew (cfg : Config) (p q : _root_.Program) [Layout q] (bs : List Block)
    (Q : Nat → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ j, IsExit p bs j ∧ st.pc = ⟪q, nStart bs j⟫ ∧
    ∃ t, Agree (exitLive cfg bs j) t st.data ∧ Q j t

/-- The simulation, at the start of blocks. -/
def Conj1 (cfg : Config) (p : _root_.Program) (pl : Plan) [Layout p] [Layout pl.output]
    (Q : Nat → MachineData → Prop) (c : MachineState) : Prop :=
  ∀ j ≤ pl.blocks.length, c.pc = ⟪p, oStart pl.blocks j⟫ →
    ∀ u, Agree (pl.L p.length (oStart pl.blocks j)) c.data u →
      Eventually (cstep (isStop pl.output) (Kraken.Program.toExecutable pl.output))
        (PostNew cfg p pl.output pl.blocks Q) ⟨u, ⟪pl.output, nStart pl.blocks j⟫⟩

/-- The simulation, inside windows: wherever the rest of the window leads, `Conj1` holds. -/
def Conj2 (cfg : Config) (p : _root_.Program) (pl : Plan) [Layout p] [Layout pl.output]
    (Q : Nat → MachineData → Prop) (c : MachineState) : Prop :=
  ∀ j old new, pl.blocks[j]? = some (.rw old new) → ∀ d < old.length,
    c.pc = ⟪p, oStart pl.blocks j + d⟫ → ∀ e t, Win (old.drop d) c.data e t →
      Conj1 cfg p pl Q ⟨t, ⟪p, exitPos (oStart pl.blocks j) old.length (pl.idx p.length) e⟫⟩

section Simulation

variable {cfg : Config} {p : _root_.Program} {pl : Plan}

theorem addrOf_inj [l : WellFormedLayout p] {k m : Nat} (hk : k ≤ p.length) (hm : m ≤ p.length)
    (hk' : k = p.length ∨ 0 < l.size k) (hm' : m = p.length ∨ 0 < l.size m)
    (h : ⟪p, k⟫ = ⟪p, m⟫) : k = m :=
  Nat.le_antisymm (addrOf_eq_inv hk hm' h).1 (addrOf_eq_inv hm hk' h.symm).1

theorem addrOf_succ_zero [l : Layout p] {k : Nat} (h : l.size k = 0) : ⟪p, k + 1⟫ = ⟪p, k⟫ := by
  rw [addrOf_succ', h]
  simp

theorem live_at (hv : pl.Valid cfg p) {k : Nat} {d : Directive} (hk : p[k]? = some d) :
    LiveCond cfg p (pl.L p.length) (pl.idx p.length) k d := by
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
  exact hv.live k hk'

theorem live_kind {L : Nat → Flags} {idx : Label → Nat} {k : Nat} {d : Directive} {K : Kind}
    (h : LiveCond cfg p L idx k d) (hc : classify (labelSet p).contains d = K)
    (hw : K.inWindow = true) : KindLive K (L k) (L (k + 1)) (fun l => L (idx l)) = true := by
  unfold LiveCond at h
  rw [hc] at h
  cases K with
  | run i => exact h
  | jcc cc l => exact h.2
  | jmp l => exact h.2
  | label l => simp [Kind.inWindow] at hw
  | stop => simp [Kind.inWindow] at hw

theorem live_target {L : Nat → Flags} {idx : Label → Nat} {k : Nat} {d : Directive} {K : Kind}
    {l : Label} (h : LiveCond cfg p L idx k d) (hc : classify (labelSet p).contains d = K)
    (ht : K.target = some l) : p[idx l]? = some (.label l) := by
  unfold LiveCond at h
  rw [hc] at h
  cases K <;> simp only [Kind.target, Option.some.injEq, reduceCtorEq] at ht
  · subst ht; exact h.1
  · subst ht; exact h.1

/-- Across a directive of size zero, the live flags only grow. -/
theorem live_zero (hv : pl.Valid cfg p) {k : Nat} {d : Directive} (hk : p[k]? = some d)
    (hz : zeroSize d = true) :
    (pl.L p.length (k + 1)).sub (pl.L p.length k) = true := by
  have h := live_at hv hk
  unfold LiveCond at h
  cases d with
  | instr i => simp [zeroSize] at hz
  | label l => simpa [classify, KindLive] using h
  | byteArray a =>
    simp only [classify, stopLive] at h
    exact Flags.sub_trans (Flags.sub_all _) h
  | word n c =>
    simp only [classify, stopLive] at h
    exact Flags.sub_trans (Flags.sub_all _) h

theorem exit_lt {bs : List Block} {j : Nat} (h : IsExit p bs j) : j ≤ bs.length := by
  rcases h with rfl | ⟨d, hd, -⟩
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp hd).1

/-- At an exit, the observed flags are live. -/
theorem live_exit (hv : pl.Valid cfg p) {j : Nat} (h : IsExit p pl.blocks j) :
    (exitLive cfg pl.blocks j).sub (pl.L p.length (oStart pl.blocks j)) = true := by
  rcases h with rfl | ⟨d, hd, hs, -⟩
  · rw [hv.oStart_length]
    simp [exitLive, Plan.L, liveAt, Flags.sub_refl]
  · obtain ⟨hj, hb⟩ := List.getElem?_eq_some_iff.mp hd
    have h := live_at hv (hv.keep_get hj hb)
    unfold LiveCond at h
    simp only [isStop, beq_iff_eq] at hs
    rw [hs] at h
    simpa [exitLive, hd] using h

/-- From the start of a block to an exit at the same address: the observed flags are live, and
the output's blocks are at the same address too. -/
theorem zero_chain [lq : WellFormedLayout pl.output] (hv : pl.Valid cfg p) [lp : Layout p] :
    ∀ (r j jx : Nat), jx - j = r → j ≤ jx → IsExit p pl.blocks jx →
      (∀ i, oStart pl.blocks j ≤ i → i < oStart pl.blocks jx → lp.size i = 0) →
      (exitLive cfg pl.blocks jx).sub (pl.L p.length (oStart pl.blocks j)) = true ∧
        ⟪pl.output, nStart pl.blocks j⟫ = ⟪pl.output, nStart pl.blocks jx⟫
  | 0, j, jx, hr, hle, hx, _ => by
    obtain rfl : j = jx := by omega
    exact ⟨live_exit hv hx, rfl⟩
  | r + 1, j, jx, hr, hle, hx, hz => by
    have hj : j < pl.blocks.length := by have := exit_lt hx; omega
    have hlt := hv.oStart_lt (show j < jx by omega) (exit_lt hx)
    have h1 := zero_chain hv r (j + 1) jx (by omega) (by omega) hx (fun i h1 h2 => hz i (by
      have := Plan.oStart_succ (pl := pl) hj; have := hv.src_pos hj; omega) h2)
    cases hb : pl.blocks[j] with
    | rw old new =>
      have hc := hv.rw j hj old new hb
      have hpos : 0 < old.length := List.length_pos_iff.mpr hc.ne
      have hd := hv.rw_get hj hb hpos
      have := hz (oStart pl.blocks j + 0) (Nat.le_refl _) hlt
      rw [size_eq_zero_iff hd, Kind.zeroSize_toDirective (hc.oldWin _ (List.getElem_mem hpos))]
        at this
      exact absurd this (by simp)
    | keep d =>
      have hd := hv.keep_get hj hb
      have hzd : zeroSize d = true := (size_eq_zero_iff hd).mp (hz _ (Nat.le_refl _) hlt)
      have hs1 : oStart pl.blocks (j + 1) = oStart pl.blocks j + 1 := by
        rw [Plan.oStart_succ hj, hb]; rfl
      have hn1 : nStart pl.blocks (j + 1) = nStart pl.blocks j + 1 := by
        rw [Plan.nStart_succ hj, hb]; rfl
      rw [hs1] at h1
      refine ⟨Flags.sub_trans h1.1 (live_zero hv hd hzd), ?_⟩
      rw [← h1.2, hn1, addrOf_succ_zero ((size_eq_zero_iff (Plan.keep_tget hj hb)).mpr hzd)]

end Simulation

section Simulation

variable {cfg : Config} {p : _root_.Program} {pl : Plan} [lp : WellFormedLayout p]
  [lq : WellFormedLayout pl.output] {Q : Nat → MachineData → Prop}

theorem size_window (hv : pl.Valid cfg p) {j : Nat} (hj : j < pl.blocks.length)
    {old new : List Kind} (hb : pl.blocks[j] = .rw old new) {i : Nat} (hi : i < old.length) :
    0 < lp.size (oStart pl.blocks j + i) := by
  have hd := hv.rw_get hj hb hi
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [size_eq_zero_iff hd, Kind.zeroSize_toDirective
    ((hv.rw j hj old new hb).oldWin _ (List.getElem_mem hi))] at h0
  exact absurd h0 (by simp)

theorem exit_sized (hv : pl.Valid cfg p) {j : Nat} (h : IsExit p pl.blocks j) :
    oStart pl.blocks j = p.length ∨ 0 < lp.size (oStart pl.blocks j) := by
  rcases h with rfl | ⟨d, hd, -, hz⟩
  · exact .inl hv.oStart_length
  · obtain ⟨hj, hb⟩ := List.getElem?_eq_some_iff.mp hd
    refine .inr (Nat.pos_of_ne_zero fun h0 => ?_)
    rw [size_eq_zero_iff (hv.keep_get hj hb)] at h0
    simp [h0] at hz

theorem oStart_le (hv : pl.Valid cfg p) {j : Nat} (hj : j ≤ pl.blocks.length) :
    oStart pl.blocks j ≤ p.length := by
  rw [← hv.oStart_length]
  exact bStart_mono Block.src pl.blocks hj

theorem conj2_done (hv : pl.Valid cfg p) {c : MachineState} (h : PostOld p pl.blocks Q c) :
    Conj2 cfg p pl Q c := by
  intro j old new hb dd hdd hpc e t hw
  obtain ⟨jx, hx, hpx, -⟩ := h
  obtain ⟨hj, hb⟩ := List.getElem?_eq_some_iff.mp hb
  have hd := hv.rw_get hj hb hdd
  have hlt : oStart pl.blocks j + dd < p.length := (List.getElem?_eq_some_iff.mp hd).1
  have heq := addrOf_inj (Nat.le_of_lt hlt) (oStart_le hv (exit_lt hx))
    (.inr (size_window hv hj hb hdd)) (exit_sized hv hx) (hpc.symm.trans hpx)
  rcases hx with rfl | ⟨d', hd', hs, -⟩
  · rw [hv.oStart_length] at heq; omega
  · obtain ⟨hj', hb'⟩ := List.getElem?_eq_some_iff.mp hd'
    have := hv.keep_get hj' hb'
    rw [← heq, hd] at this
    cases this
    have hk := (hv.rw j hj old new hb).oldKind _ (List.getElem_mem hdd)
    have hw := (hv.rw j hj old new hb).oldWin _ (List.getElem_mem hdd)
    simp only [isStop, hk, beq_iff_eq] at hs
    rw [hs] at hw
    simp [Kind.inWindow] at hw

theorem conj1_done (hv : pl.Valid cfg p) {c : MachineState} (h : PostOld p pl.blocks Q c) :
    Conj1 cfg p pl Q c := by
  intro j hj hpc u hag
  obtain ⟨jx, hx, hpx, hQ⟩ := h
  obtain ⟨hle, hz⟩ := addrOf_eq_inv (oStart_le hv hj) (exit_sized hv hx) (hpc.symm.trans hpx)
  have hjj := hv.le_of_oStart_le hj hle
  obtain ⟨hl, ha⟩ := zero_chain hv (jx - j) j jx rfl hjj hx hz
  exact .done _ ⟨jx, hx, ha, c.data, hag.mono hl, hQ⟩

/-- Leaving the rest of a window, one directive on. -/
theorem advance (hv : pl.Valid cfg p) {j : Nat} {old new : List Kind}
    (hb : pl.blocks[j]? = some (.rw old new)) {dd : Nat} (hdd : dd < old.length)
    {s' : MachineData}
    (hm : Conj1 cfg p pl Q ⟨s', ⟪p, oStart pl.blocks j + dd + 1⟫⟩ ∧
      Conj2 cfg p pl Q ⟨s', ⟪p, oStart pl.blocks j + dd + 1⟫⟩)
    {e : Exit} {t : MachineData} (hw : Win (old.drop (dd + 1)) s' e t) :
    Conj1 cfg p pl Q ⟨t, ⟪p, exitPos (oStart pl.blocks j) old.length (pl.idx p.length) e⟫⟩ := by
  by_cases h : dd + 1 < old.length
  · exact hm.2 j old new hb (dd + 1) h (by simp [Nat.add_assoc]) e t hw
  · have : old.drop (dd + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [this, win_nil] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have h' : oStart pl.blocks j + old.length = oStart pl.blocks j + dd + 1 := by omega
    simpa [exitPos, h'] using hm.1

theorem conj2_step (hv : pl.Valid cfg p) {c : MachineState} {mid : MachineState → Prop}
    (hstep : cstep (isStop p) (Kraken.Program.toExecutable p) c mid)
    (ih : ∀ m, mid m → Conj1 cfg p pl Q m ∧ Conj2 cfg p pl Q m) :
    Conj2 cfg p pl Q c := by
  intro j old new hb' dd hdd hpc e t hw
  obtain ⟨hj, hb⟩ := List.getElem?_eq_some_iff.mp hb'
  obtain ⟨k, dk, hk, hz, hpck, -, hsa⟩ := cstep_inv hstep
  have hd := hv.rw_get hj hb hdd
  have hlt : oStart pl.blocks j + dd < p.length := (List.getElem?_eq_some_iff.mp hd).1
  have hkl : k < p.length := (List.getElem?_eq_some_iff.mp hk).1
  have heq := addrOf_inj (Nat.le_of_lt hkl) (Nat.le_of_lt hlt) (.inr hz)
    (.inr (size_window hv hj hb hdd)) (hpck.symm.trans hpc)
  subst heq
  rw [hd] at hk
  cases hk
  have hc := hv.rw j hj old new hb
  have hkind := hc.oldKind _ (List.getElem_mem hdd)
  have hlive := live_at hv hd
  rw [List.drop_eq_getElem_cons hdd] at hw
  obtain ⟨sd, pc⟩ := c
  dsimp only at hpc hsa hw ⊢
  subst hpc
  have hwin := hc.oldWin _ (List.getElem_mem hdd)
  generalize old[dd] = K at hsa hw hkind hlive hwin
  cases K with
  | run i =>
    rw [stepAt_run] at hsa
    cases hw with
    | run x hw' => exact advance hv hb' hdd (ih _ (hsa x)) hw'
  | jcc cc l =>
    rw [stepAt_jcc] at hsa
    cases hw with
    | jccTaken hcc =>
      rw [if_pos hcc] at hsa
      have ht := live_target hlive hkind rfl
      have := ih _ hsa
      rw [label_eq_addrOf ht] at this
      exact this.1
    | jccFall hcc hw' =>
      rw [if_neg (by simp [hcc])] at hsa
      exact advance hv hb' hdd (ih _ hsa) hw'
  | jmp l =>
    rw [stepAt_jmp] at hsa
    cases hw with
    | jmp =>
      have ht := live_target hlive hkind rfl
      have := ih _ hsa
      rw [label_eq_addrOf ht] at this
      exact this.1
  | label l => simp [Kind.inWindow] at hwin
  | stop => simp [Kind.inWindow] at hwin

theorem conj1_step (hv : pl.Valid cfg p) {c : MachineState} {mid : MachineState → Prop}
    (hstep : cstep (isStop p) (Kraken.Program.toExecutable p) c mid)
    (ih : ∀ m, mid m → Conj1 cfg p pl Q m ∧ Conj2 cfg p pl Q m) (h2 : Conj2 cfg p pl Q c) :
    Conj1 cfg p pl Q c := by
  obtain ⟨k, dk, hk, hz, hpck, hS, hsa⟩ := cstep_inv hstep
  have hkl : k < p.length := (List.getElem?_eq_some_iff.mp hk).1
  suffices H : ∀ r j, pl.blocks.length - j = r → j ≤ pl.blocks.length →
      c.pc = ⟪p, oStart pl.blocks j⟫ →
      ∀ u, Agree (pl.L p.length (oStart pl.blocks j)) c.data u →
        Eventually (cstep (isStop pl.output) (Kraken.Program.toExecutable pl.output))
          (PostNew cfg p pl.output pl.blocks Q) ⟨u, ⟪pl.output, nStart pl.blocks j⟫⟩ from
    fun j hj => H _ j rfl hj
  intro r
  induction r with
  | zero =>
    intro j hr hj hpc
    obtain rfl : j = pl.blocks.length := by omega
    rw [hv.oStart_length, hpck] at hpc
    have := (addrOf_eq_inv (Nat.le_refl p.length) (.inr hz) hpc.symm).1
    omega
  | succ r ihr =>
    intro j hr hj hpc u hag
    have hj' : j < pl.blocks.length := by omega
    cases hb : pl.blocks[j] with
    | keep d =>
      have hd := hv.keep_get hj' hb
      have hd' := Plan.keep_tget hj' hb (pl := pl)
      have hs1 : oStart pl.blocks (j + 1) = oStart pl.blocks j + 1 := by
        rw [Plan.oStart_succ hj', hb]; rfl
      have hn1 : nStart pl.blocks (j + 1) = nStart pl.blocks j + 1 := by
        rw [Plan.nStart_succ hj', hb]; rfl
      by_cases hzd : zeroSize d = true
      · have := ihr (j + 1) (by omega) (by omega)
          (by rw [hs1, addrOf_succ_zero ((size_eq_zero_iff hd).mpr hzd)]; exact hpc) u
          (by rw [hs1]; exact hag.mono (live_zero hv hd hzd))
        rwa [hn1, addrOf_succ_zero ((size_eq_zero_iff hd').mpr hzd)] at this
      · have hzo : 0 < lp.size (oStart pl.blocks j) :=
          Nat.pos_of_ne_zero fun h0 => hzd ((size_eq_zero_iff hd).mp h0)
        have hzn : 0 < lq.size (nStart pl.blocks j) :=
          Nat.pos_of_ne_zero fun h0 => hzd ((size_eq_zero_iff hd').mp h0)
        have heq := addrOf_inj (Nat.le_of_lt hkl) (oStart_le hv (Nat.le_of_lt hj')) (.inr hz)
          (.inr hzo) (hpck.symm.trans hpc)
        subst heq
        rw [hd] at hk
        cases hk
        have hlive := live_at hv hd
        have hS' : isStop pl.output dk = false := by rw [hv.isStop_output]; exact hS
        obtain ⟨K, hK⟩ : ∃ K, classify (labelSet p).contains dk = K := ⟨_, rfl⟩
        have hKs : K ≠ .stop := by
          rintro rfl
          simp [isStop, hK] at hS
        have hdK := classify_toDirective hK hKs
        subst hdK
        obtain ⟨sd, pc⟩ := c
        dsimp only at hpc hsa hag ⊢
        subst hpc
        cases K with
        | run i =>
          refine .step _ _ (cstep_intro hd' hzn hS' ?_) fun _ h => h
          rw [stepAt_run]
          intro x
          have hm := (ih _ ((stepAt_run _ _ _ _).mp hsa x)).1
          have hl := live_kind hlive hK rfl
          simp only [KindLive] at hl
          have := hm (j + 1) (by omega) (by simp [hs1]) (i.run u x)
            (by rw [hs1]; exact Agree.run hl hag x)
          rwa [hn1] at this
        | jcc cc l =>
          have hl := live_kind hlive hK rfl
          simp only [KindLive, Flags.union_sub] at hl
          have ht := live_target hlive hK rfl
          have hcc : cc.interp sd.status = cc.interp u.status :=
            FlagsAgree.cond (hag.2.mono hl.1.1)
          refine .step _ _ (cstep_intro hd' hzn hS' ?_) fun _ h => h
          rw [stepAt_jcc, ← hcc]
          rw [stepAt_jcc] at hsa
          by_cases hc0 : cc.interp sd.status = true
          · simp only [hc0, ite_true] at hsa ⊢
            obtain ⟨jl, hjl, hol, hbl⟩ := hv.label_block ht
            have := (ih _ hsa).1 jl (Nat.le_of_lt hjl) (by rw [label_eq_addrOf ht, hol]) u
              (by rw [hol]; exact hag.mono hl.2)
            rwa [label_eq_addrOf (Plan.keep_tget hjl hbl)]
          · simp only [hc0, Bool.false_eq_true, ite_false] at hsa ⊢
            have := (ih _ hsa).1 (j + 1) (by omega) (by simp [hs1]) u
              (by rw [hs1]; exact hag.mono hl.1.2)
            rwa [hn1] at this
        | jmp l =>
          have hl := live_kind hlive hK rfl
          simp only [KindLive] at hl
          have ht := live_target hlive hK rfl
          refine .step _ _ (cstep_intro hd' hzn hS' ?_) fun _ h => h
          rw [stepAt_jmp]
          rw [stepAt_jmp] at hsa
          obtain ⟨jl, hjl, hol, hbl⟩ := hv.label_block ht
          have := (ih _ hsa).1 jl (Nat.le_of_lt hjl) (by rw [label_eq_addrOf ht, hol]) u
            (by rw [hol]; exact hag.mono hl)
          rwa [label_eq_addrOf (Plan.keep_tget hjl hbl)]
        | label l => simp [zeroSize, Kind.toDirective] at hzd
        | stop => exact absurd rfl hKs
    | rw old new =>
      have hc := hv.rw j hj' old new hb
      have hws : WinSound old new (oStart pl.blocks j) (pl.L p.length) (pl.idx p.length) :=
        rewrite_sound hc.rule (fun i hi => live_kind (live_at hv (hv.rw_get hj' hb hi))
          (hc.oldKind _ (List.getElem_mem hi)) (hc.oldWin _ (List.getElem_mem hi))) hc.next
      have hpos : 0 < old.length := List.length_pos_iff.mpr hc.ne
      refine eventually_window new (nStart pl.blocks j) u (fun i hi => Plan.rw_tget hj' hb hi)
        (fun K hK => ⟨hc.newWin K hK, ?_⟩) ?_
      · rw [hv.isStop_output]
        simp only [isStop, hc.newKind K hK, beq_eq_false_iff_ne, ne_eq]
        rintro rfl
        simpa [Kind.inWindow] using hc.newWin _ hK
      intro e' t' hw'
      obtain ⟨e, t, hwo, hex, hag'⟩ := hws c.data u hag e' t' hw'
      have hC := h2 j old new (by simp [hb, hj']) 0 hpos (by simpa using hpc) e t
        (by simpa using hwo)
      rw [hex] at hC hag'
      cases e' with
      | fall =>
        have hs1 : oStart pl.blocks (j + 1) = oStart pl.blocks j + old.length := by
          rw [Plan.oStart_succ hj', hb]; simp [Block.src]
        have hn1 : nStart pl.blocks (j + 1) = nStart pl.blocks j + new.length := by
          rw [Plan.nStart_succ hj', hb]; simp [Block.tgt]
        have := hC (j + 1) (by omega) (by simp [exitPos, hs1]) t'
          (by rw [hs1]; simpa [exitPos] using hag')
        rw [hn1] at this
        exact this
      | jump l =>
        obtain ⟨K, hK, hKt⟩ := hw'.target
        have ht := hc.newTarget K hK l hKt
        obtain ⟨jl, hjl, hol, hbl⟩ := hv.label_block ht
        have := hC jl (Nat.le_of_lt hjl) (by simp [exitPos, hol]) t'
          (by rw [hol]; simpa [exitPos] using hag')
        dsimp only
        rw [label_eq_addrOf (Plan.keep_tget hjl hbl)]
        exact this

theorem claim (hv : pl.Valid cfg p) {c : MachineState}
    (h : Eventually (cstep (isStop p) (Kraken.Program.toExecutable p)) (PostOld p pl.blocks Q) c) :
    Conj1 cfg p pl Q c ∧ Conj2 cfg p pl Q c := by
  induction h with
  | done c hpost => exact ⟨conj1_done hv hpost, conj2_done hv hpost⟩
  | step c mid hstep _ ih =>
    have h2 := conj2_step hv hstep ih
    exact ⟨conj1_step hv hstep ih h2, h2⟩

end Simulation

/-! ## The theorem -/

/-- **The peephole pass refines the program.** If the checker accepts a plan for the program
`p`, then for any layouts of `p` and of the output, any predicate `Q j` on the states at the
exits `j` (the stops of positive size, and the end), and any block `j₀`: if every run of `p`
from the start of block `j₀` in a state `s` reaches an exit `j`, without executing a stop on the
way, in a state satisfying `Q j`, then every run of the output from the start of its block `j₀`
in the same state `s` reaches the corresponding exit `j` of the output, without executing a stop
on the way, in a state that agrees with one satisfying `Q j` on everything but the flags
`exitLive cfg pl.blocks j` leaves out (none, except the status flags at a `call` of one of
`Config.abiCallees` and at a `ret` under `Config.abiRet`). -/
theorem refines {cfg : Config} {p : _root_.Program} {pl : Plan} (hok : pl.ok cfg p = true)
    [WellFormedLayout p] [WellFormedLayout pl.output] (Q : Nat → MachineData → Prop)
    {j₀ : Nat} (hj₀ : j₀ ≤ pl.blocks.length) (s : MachineData)
    (h : Eventually (cstep (isStop p) (Kraken.Program.toExecutable p)) (PostOld p pl.blocks Q)
      ⟨s, ⟪p, oStart pl.blocks j₀⟫⟩) :
    Eventually (cstep (isStop pl.output) (Kraken.Program.toExecutable pl.output))
      (PostNew cfg p pl.output pl.blocks Q) ⟨s, ⟪pl.output, nStart pl.blocks j₀⟫⟩ :=
  (claim (Plan.ok_valid hok) h).1 j₀ hj₀ rfl s (Agree.refl _ _)

/-- **`refines`, from a label**: runs from any label of the program. -/
theorem refines_label {cfg : Config} {p : _root_.Program} {pl : Plan} (hok : pl.ok cfg p = true)
    [WellFormedLayout p] [WellFormedLayout pl.output] (Q : Nat → MachineData → Prop)
    {l : Label} (hl : l ∈ Kraken.Program.labels p) (s : MachineData)
    (h : Eventually (cstep (isStop p) (Kraken.Program.toExecutable p)) (PostOld p pl.blocks Q)
      ⟨s, lbl⟪p, l⟫⟩) :
    Eventually (cstep (isStop pl.output) (Kraken.Program.toExecutable pl.output))
      (PostNew cfg p pl.output pl.blocks Q) ⟨s, lbl⟪pl.output, l⟫⟩ := by
  have hv := Plan.ok_valid hok
  obtain ⟨d, hd, hdl⟩ := List.mem_filterMap.mp hl
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
  have hk' : p[k]? = some (.label l) := by
    rw [List.getElem?_eq_getElem hk]
    revert hdl
    cases p[k] <;> simp
  obtain ⟨j, hj, hoj, hbj⟩ := hv.label_block hk'
  rw [label_eq_addrOf hk', ← hoj] at h
  rw [label_eq_addrOf (Plan.keep_tget hj hbj)]
  exact refines hok Q (Nat.le_of_lt hj) s h

/-- **The pass on a Kraken program** returns the program, or the output of a plan the checker
accepted (to which `refines` applies). -/
theorem optimise_spec (cfg : Config) (p : _root_.Program) (noJoin : Nat → Bool) :
    optimise cfg p noJoin = p ∨
      ∃ pl : Plan, pl.ok cfg p = true ∧ optimise cfg p noJoin = pl.output := by
  unfold optimise
  dsimp only
  split
  · exact .inr ⟨_, ‹_›, rfl⟩
  · exact .inl rfl

end LeanX86Asm.Peephole
