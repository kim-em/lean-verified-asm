/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Peephole.Rules

/-!
# Peephole: checking a plan

`Plan.ok cfg p pl` is the checker the pass runs before it uses a plan (computed by the untrusted
`Peephole.plan`). It checks:

* the blocks spell out `p` (`Block.src`);
* **the liveness certificate**, at every index `k` of `p`: the constraint of the directive's kind
  (`KindLive`; for a stop, that the flags live at a stop, `stopLive`, are live), and for a jump to a
  label `l`, that the certificate's index of `l` is where `l` is;
* every rewritten window: it is not empty, its old and new directives are window kinds that
  `classify` gives back, the new jumps' labels have their index where they are, the rule (`rewrite`) produces the new window from the flags live after the
  old one and the directive after it, and a label right after the window has its index there.

`Plan.Valid` states the same facts as propositions, and `Plan.ok_valid` derives them from the
checker. The proofs (`LeanX86Asm.Peephole.Refines`) use only `Plan.Valid`.
-/

@[expose] public section

namespace LeanX86Asm.Peephole

/-- The live flags at every index of a plan's program of `n` directives. -/
def Plan.L (pl : Plan) (n : Nat) : Nat → Flags := liveAt pl.live n

/-- The plan's index of a label (`n` if it has none). -/
def Plan.idx (pl : Plan) (n : Nat) (l : Label) : Nat := pl.index.getD l n

/-- The liveness constraint at index `k`, whose directive is `d`, as a proposition. -/
def LiveCond (cfg : Config) (p : _root_.Program) (L : Nat → Flags) (idx : Label → Nat)
    (k : Nat) (d : Directive) : Prop :=
  match classify (labelSet p).contains d with
  | .stop => (stopLive cfg d).sub (L k) = true
  | .jcc cc l => p[idx l]? = some (.label l) ∧
      KindLive (.jcc cc l) (L k) (L (k + 1)) (fun l => L (idx l)) = true
  | .jmp l => p[idx l]? = some (.label l) ∧
      KindLive (.jmp l) (L k) (L (k + 1)) (fun l => L (idx l)) = true
  | K => KindLive K (L k) (L (k + 1)) (fun l => L (idx l)) = true

/-- The liveness constraint at index `k`, decided (on an array copy of the program). -/
def liveCheck (cfg : Config) (a : Array Directive) (mem : Label → Bool) (L : Nat → Flags)
    (idx : Label → Nat) (k : Nat) (d : Directive) : Bool :=
  match classify mem d with
  | .stop => (stopLive cfg d).sub (L k)
  | .jcc cc l => decide (a[idx l]? = some (.label l)) &&
      KindLive (.jcc cc l) (L k) (L (k + 1)) (fun l => L (idx l))
  | .jmp l => decide (a[idx l]? = some (.label l)) &&
      KindLive (.jmp l) (L k) (L (k + 1)) (fun l => L (idx l))
  | K => KindLive K (L k) (L (k + 1)) (fun l => L (idx l))

/-- What a rewritten window at index `o` must satisfy, as a proposition. -/
structure RwCond (cfg : Config) (p : _root_.Program) (L : Nat → Flags) (idx : Label → Nat)
    (o : Nat) (old new : List Kind) : Prop where
  ne : old ≠ []
  oldWin : ∀ K ∈ old, K.inWindow = true
  newWin : ∀ K ∈ new, K.inWindow = true
  oldKind : ∀ K ∈ old, classify (labelSet p).contains K.toDirective = K
  newKind : ∀ K ∈ new, classify (labelSet p).contains K.toDirective = K
  newTarget : ∀ K ∈ new, ∀ l, K.target = some l → p[idx l]? = some (.label l)
  rule : rewrite cfg old (L (o + old.length)) p[o + old.length]? = some new
  next : ∀ l, p[o + old.length]? = some (.label l) → idx l = o + old.length

/-- `RwCond`, decided. -/
def rwCheck (cfg : Config) (a : Array Directive) (mem : Label → Bool) (L : Nat → Flags)
    (idx : Label → Nat) (o : Nat) (old new : List Kind) : Bool :=
  !old.isEmpty && old.all Kind.inWindow && new.all Kind.inWindow &&
  old.all (fun K => classify mem K.toDirective == K) &&
  new.all (fun K => classify mem K.toDirective == K) &&
  new.all (fun K => match K.target with
    | some l => decide (a[idx l]? = some (.label l))
    | none => true) &&
  rewrite cfg old (L (o + old.length)) a[o + old.length]? == some new &&
  (match a[o + old.length]? with
   | some (.label l) => idx l == o + old.length
   | _ => true)

/-- The rewritten windows, with their indices. -/
def checkBlocks (cfg : Config) (a : Array Directive) (mem : Label → Bool) (L : Nat → Flags)
    (idx : Label → Nat) : Nat → List Block → Bool
  | _, [] => true
  | o, .keep _ :: bs => checkBlocks cfg a mem L idx (o + 1) bs
  | o, .rw old new :: bs =>
    rwCheck cfg a mem L idx o old new && checkBlocks cfg a mem L idx (o + old.length) bs

/-- No label is defined twice (with a set of the labels seen so far). -/
def nodupLabels (ls : List Label) : Bool :=
  (ls.foldl (init := ((∅ : Std.HashSet Label), true)) fun (seen, ok) l =>
    (seen.insert l, ok && !seen.contains l)).2

/-- **The checker.** It refuses a program that defines a label twice: the plan's label indices
(`Plan.idx`) then name one of its definitions, and Kraken's layouts of such a program are not
well formed (so no theorem would be about it). -/
def Plan.ok (cfg : Config) (p : _root_.Program) (pl : Plan) : Bool :=
  let a := p.toArray
  let n := p.length
  let mem := (labelSet p).contains
  let L := pl.L n
  let idx := pl.idx n
  nodupLabels (Kraken.Program.labels p) &&
  decide (pl.blocks.flatMap Block.src = p) &&
  (List.range n).all (fun k => liveCheck cfg a mem L idx k (a.getD k (.label ""))) &&
  checkBlocks cfg a mem L idx 0 pl.blocks

/-- The index of block `j`'s first directive in the original program. -/
def oStart (bs : List Block) (j : Nat) : Nat := ((bs.take j).map fun b => b.src.length).sum

/-- The index of block `j`'s first directive in the new program. -/
def nStart (bs : List Block) (j : Nat) : Nat := ((bs.take j).map fun b => b.tgt.length).sum

/-- What `Plan.ok` establishes. -/
structure Plan.Valid (cfg : Config) (p : _root_.Program) (pl : Plan) : Prop where
  src : pl.blocks.flatMap Block.src = p
  live : ∀ k (hk : k < p.length), LiveCond cfg p (pl.L p.length) (pl.idx p.length) k p[k]
  rw : ∀ j (hj : j < pl.blocks.length) old new, pl.blocks[j] = .rw old new →
    RwCond cfg p (pl.L p.length) (pl.idx p.length) (oStart pl.blocks j) old new

theorem liveCheck_cond {cfg : Config} {p : _root_.Program} {L : Nat → Flags} {idx : Label → Nat}
    {k : Nat} {d : Directive} (h : liveCheck cfg p.toArray (labelSet p).contains L idx k d = true) :
    LiveCond cfg p L idx k d := by
  unfold liveCheck at h
  unfold LiveCond
  split at h <;> rename_i hc <;> (try rw [hc]) <;>
    simp_all [Bool.and_eq_true, decide_eq_true_eq, List.getElem?_toArray]

theorem rwCheck_cond {cfg : Config} {p : _root_.Program} {L : Nat → Flags} {idx : Label → Nat}
    {o : Nat} {old new : List Kind}
    (h : rwCheck cfg p.toArray (labelSet p).contains L idx o old new = true) :
    RwCond cfg p L idx o old new := by
  simp only [rwCheck, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, beq_iff_eq, List.getElem?_toArray] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hne, ho⟩, hn⟩, hok⟩, hnk⟩, ht⟩, hr⟩, hl⟩ := h
  refine ⟨hne, ho, hn, hok, hnk, fun K hK l hKl => ?_, hr, fun l hl' => ?_⟩
  · have := ht K hK
    rw [hKl] at this
    simpa using this
  rw [hl'] at hl
  exact eq_of_beq hl

theorem oStart_cons_succ (b : Block) (bs : List Block) (j : Nat) :
    oStart (b :: bs) (j + 1) = b.src.length + oStart bs j := by
  simp [oStart]

theorem checkBlocks_cond {cfg : Config} {p : _root_.Program} {L : Nat → Flags}
    {idx : Label → Nat} :
    ∀ (bs : List Block) (o : Nat),
      checkBlocks cfg p.toArray (labelSet p).contains L idx o bs = true →
      ∀ j (hj : j < bs.length) old new, bs[j] = .rw old new →
        RwCond cfg p L idx (o + oStart bs j) old new
  | [], _, _, _, hj, _, _, _ => absurd hj (by simp)
  | b :: bs, o, h, 0, _, old, new, hb => by
    simp only [List.getElem_cons_zero] at hb
    subst hb
    simp only [checkBlocks, Bool.and_eq_true] at h
    simpa [oStart] using rwCheck_cond h.1
  | b :: bs, o, h, j + 1, hj, old, new, hb => by
    simp only [List.getElem_cons_succ] at hb
    rw [oStart_cons_succ]
    cases b with
    | keep d =>
      simp only [checkBlocks] at h
      have := checkBlocks_cond bs (o + 1) h j (by simpa using hj) old new hb
      simpa [Block.src, Nat.add_assoc, Nat.add_comm 1] using this
    | rw old' new' =>
      simp only [checkBlocks, Bool.and_eq_true] at h
      have := checkBlocks_cond bs (o + old'.length) h.2 j (by simpa using hj) old new hb
      simpa [Block.src, Nat.add_assoc] using this

/-- **The checker establishes `Plan.Valid`.** -/
theorem Plan.ok_valid {cfg : Config} {p : _root_.Program} {pl : Plan} (h : pl.ok cfg p = true) :
    pl.Valid cfg p := by
  simp only [Plan.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨-, hsrc⟩, hlive⟩, hblocks⟩ := h
  refine ⟨hsrc, fun k hk => ?_, fun j hj old new hb => ?_⟩
  · have := hlive k hk
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hk,
      Option.getD_some] at this
    exact liveCheck_cond this
  · simpa using checkBlocks_cond pl.blocks 0 hblocks j hj old new hb

end LeanX86Asm.Peephole
