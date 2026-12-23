/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.FunctionP
public import AArch64Asm.Frame.Proof.GuardCode

/-!
# The activation's boundary at its entry `sp`

Milestone 21, step 21.8b: the signed entry boundary. A recursive activation entered from a call
of its caller's body is at the caller's `sp` (its own entry `sp` `E`) only at its boundary: its
entry; with `pacRet`, just after `paciasp`; and once its epilogue has restored `sp`, at the
epilogue's return instructions (`autiasp` and `ret`, or `retaa`), up to the return. Each is at a
CIE row (`cieCode`), signed after `paciasp` and before `autiasp` or at `retaa`, unsigned at the
entry and the `ret` (`signedCode`), and unwinds there to the call site (`NestedAt`): `x30` the
continuation, or under a signed row the continuation signed with key A and `E`, and `x19`–`x29`
the entry's.

* `FnStates.boundary`: from the activation's trace decomposition with its frame states
  (`FnStates`), every state of every raw prefix from the entry at the entry `sp` is the return or
  such a boundary state, given the rows `boundaryRows` checks (decided for a concrete function)
  and a body whose own invariant keeps `sp` off `E`;
* `FnStates.staysOut`: so a recursive callee stays out of its caller's own states
  (`StaysOut … OwnState`), the premise `EntersValidCallee` asks at the recursive call.

The rows are read from the function's code (`fnFrag`, at the default probe label), and the
states' addresses from the linked unit: distinct instructions of the function have distinct
addresses (`idx_addr_inj`), the probe loop's label aside (`fnFrag_kinds`).
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

/-! ## Instructions and their addresses -/

/-- Whether a directive is an instruction. -/
def isInstrDir : Directive → Bool
  | .instr _ => true
  | _ => false

/-- **A step's instructions do not depend on the probe loop's label**: only its label and its
branch's target do. -/
theorem stepProg_kinds (lbl lbl' : Kraken.Label) (st : Step) :
    (stepProg lbl st).map isInstrDir = (stepProg lbl' st).map isInstrDir := by
  cases st with
  | probeLoop q => simp only [stepProg, loopProg, List.map_append]; rfl
  | _ => rfl

/-- **Nor do the prologue's.** -/
theorem Geometry.enterProg_kinds (g : Geometry) (lbl lbl' : Kraken.Label) :
    (g.enterProg lbl).map isInstrDir = (g.enterProg lbl').map isInstrDir := by
  rw [g.enterProg_eq, g.enterProg_eq]
  split
  · rfl
  · simp only [List.map_append, List.map_flatMap, stepProg_kinds lbl lbl']

/-- **Nor do the function's**: its directive kinds at the default label are those of
`fnProg c name parts` (`fnFrag_prog`). -/
theorem fnFrag_kinds (c : CheckedFrameConfig) (parts : List FnPart) (lbl : Kraken.Label) :
    (fnFrag c parts lbl).prog.map isInstrDir = (fnFrag c parts).prog.map isInstrDir := by
  simp only [fnFrag, concat_prog, List.flatMap_cons, List.map_append]
  rw [show (enter c lbl).prog = (geometry c.cfg).enterProg lbl from rfl,
    show (enter c).prog = (geometry c.cfg).enterProg defaultProbeLabel from rfl,
    Geometry.enterProg_kinds _ lbl defaultProbeLabel]

/-- An instruction of the function's code at the default label is one of `fnProg`. -/
theorem fnProg_instr {c : CheckedFrameConfig} {parts : List FnPart} (name : String) {j : Nat}
    {ins : Instr} (h : (fnFrag c parts).prog[j]? = some (.instr ins)) :
    ∃ ins', (fnProg c name parts)[j]? = some (.instr ins') := by
  have hk := congrArg (·[j]?) (fnFrag_kinds c parts (probeLabel name))
  simp only [List.getElem?_map, h, fnFrag_prog, Option.map_some] at hk
  cases hq : (fnProg c name parts)[j]? with
  | none => simp [hq] at hk
  | some d =>
    cases d with
    | instr i' => exact ⟨i', rfl⟩
    | _ => simp [hq, isInstrDir] at hk

/-- **An index `idxWhere` selects** is an instruction's, whose row satisfies the condition. -/
theorem mem_idxWhere {c : CheckedFrameConfig} {parts : List FnPart} {ok : UnwindRow → Bool}
    {j : Nat} (h : j ∈ idxWhere c parts ok) :
    (∃ ins, (fnFrag c parts).prog[j]? = some (.instr ins)) ∧
      ok ((fragRows (fnFrag c parts))[j]?.getD cieRow) = true := by
  unfold idxWhere at h
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, List.getElem?_toArray] at h
  obtain ⟨-, hi, hok⟩ := h
  refine ⟨?_, hok⟩
  revert hi
  cases (fnFrag c parts).prog[j]? with
  | none => simp
  | some d =>
    cases d with
    | instr ins => exact fun _ => ⟨ins, rfl⟩
    | _ => simp

/-- A CIE-row instruction is not a body-row one: `cieIdx` excludes the body's row. -/
theorem cieIdx_not_bodyIdx {c : CheckedFrameConfig} {parts : List FnPart} {i : Nat}
    (hi : i ∈ cieIdx c parts) (hb : i ∈ bodyIdx c parts) : False := by
  have h1 := (mem_idxWhere (ok := fun r => r.isCie && r != bodyRow c) hi).2
  have h2 := (mem_idxWhere (ok := (· == bodyRow c)) hb).2
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1 h2
  exact h1.2 h2

section Linked

variable {c : CheckedFrameConfig} {parts : List FnPart} {name : String} {before fl after : Code}
  [WellFormedLayout (before ++ (fl ++ after))]

/-- **Distinct instructions of the function have distinct addresses**, linked at `before`: an
instruction has a positive size. -/
theorem idx_addr_inj (hlink : LinkedAs (fnProg c name parts) fl) {i j : Nat} {a b : Instr}
    (hi : (fnFrag c parts).prog[i]? = some (.instr a))
    (hj : (fnFrag c parts).prog[j]? = some (.instr b))
    (h : (before ++ (fl ++ after)).toExecutable.addrOf (before.length + i) =
      (before ++ (fl ++ after)).toExecutable.addrOf (before.length + j)) : i = j := by
  have hq := linkedAt_of hlink before after
  have pos : ∀ k ins, (fnFrag c parts).prog[k]? = some (.instr ins) →
      ∃ d, (before ++ (fl ++ after))[before.length + k]? = some d ∧
        0 < (inferInstance : WellFormedLayout (before ++ (fl ++ after))).size
          (before.length + k) := by
    intro k ins hk
    obtain ⟨ins', hq'⟩ := fnProg_instr name hk
    obtain ⟨ins'', hW, -⟩ := hq.instr hq'
    exact ⟨_, hW, size_pos_of_instr hW⟩
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · obtain ⟨d, hd, hp⟩ := pos i _ hi
    exact absurd h.symm (addrOf_ne_of_lt hd hp (by omega))
  · rfl
  · obtain ⟨d, hd, hp⟩ := pos j _ hj
    exact absurd h (addrOf_ne_of_lt hd hp (by omega))

/-- **A CIE-row index's address is CIE-row code.** -/
theorem cieCode_of_idx (hlink : LinkedAs (fnProg c name parts) fl) {i : Nat}
    (hi : i ∈ cieIdx c parts) :
    cieCode c parts (before ++ (fl ++ after)) before.length
      ((before ++ (fl ++ after)).toExecutable.addrOf (before.length + i)) := by
  refine ⟨⟨i, hi, rfl⟩, ?_⟩
  rintro ⟨j, hj, hpc⟩
  obtain ⟨⟨a, ha⟩, -⟩ := mem_idxWhere (ok := fun r => r.isCie && r != bodyRow c) hi
  obtain ⟨⟨b, hb⟩, -⟩ := mem_idxWhere (ok := (· == bodyRow c)) hj
  obtain rfl := idx_addr_inj hlink ha hb hpc
  exact cieIdx_not_bodyIdx hi hj

/-- **An instruction's address has its row's signing state.** -/
theorem signedCode_of_idx (hlink : LinkedAs (fnProg c name parts) fl) {i : Nat} {a : Instr}
    (hi : (fnFrag c parts).prog[i]? = some (.instr a)) :
    signedCode c parts (before ++ (fl ++ after)) before.length
      ((before ++ (fl ++ after)).toExecutable.addrOf (before.length + i)) =
      (signedIdx c parts).contains i := by
  unfold signedCode
  by_cases hs : i ∈ signedIdx c parts
  · rw [decide_eq_true ⟨i, hs, rfl⟩]
    exact (List.contains_iff_mem.mpr hs).symm
  · rw [decide_eq_false ?_]
    · exact (Bool.not_eq_true _ ▸ mt List.contains_iff_mem.mp hs).symm
    · rintro ⟨j, hj, hpc⟩
      obtain ⟨⟨b, hb⟩, -⟩ := mem_idxWhere (ok := (·.raSigned)) hj
      obtain rfl := idx_addr_inj hlink hi hb hpc
      exact hs hj

/-- **A boundary index's address**: CIE-row code with the row's signing state `b`. -/
theorem cieRowAt_addr (hlink : LinkedAs (fnProg c name parts) fl) {i : Nat} {b : Bool}
    (h : cieRowAt c parts i b = true) :
    cieCode c parts (before ++ (fl ++ after)) before.length
        ((before ++ (fl ++ after)).toExecutable.addrOf (before.length + i)) ∧
      signedCode c parts (before ++ (fl ++ after)) before.length
        ((before ++ (fl ++ after)).toExecutable.addrOf (before.length + i)) = b := by
  simp only [cieRowAt, Bool.and_eq_true, beq_iff_eq] at h
  have hi := List.contains_iff_mem.mp h.1
  obtain ⟨⟨a, ha⟩, -⟩ := mem_idxWhere (ok := fun r => r.isCie && r != bodyRow c) hi
  exact ⟨cieCode_of_idx hlink hi, (signedCode_of_idx hlink ha).trans h.2⟩

end Linked

/-! ## Where `sp` is -/

/-- **`sp` strictly below the entry's is below it**: by `0 < d ≤ E`, or at the body's `sp` of a
frame with a positive size. -/
theorem SpAt.value_lt {cfg : FrameConfig} {E : BitVec 64} {m : Nat} {sp : SpAt}
    (h : sp.strictlyBelow m = true) (hN : 0 < (geometry cfg).N) (hNE : (geometry cfg).N ≤ E.toNat)
    (hm : m ≤ E.toNat) : (sp.value (geometry cfg) E).toNat < E.toNat := by
  have hE := E.isLt
  cases sp with
  | depth d =>
    simp only [strictlyBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [value, below, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega)]
    omega
  | body =>
    have h2 := cfg.bodyFromE_add (E := E.toNat) (by simpa using hNE)
    have h3 : (geometry cfg).bodySp E = .ofNat 64 (cfg.bodyFromE E.toNat) := rfl
    simp only [value]
    rw [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [geometry_N] at hN
    omega

/-- **`sp` strictly below the entry's is not the entry's** (`SpAt.value_lt`). -/
theorem SpAt.value_ne {cfg : FrameConfig} {E : BitVec 64} {m : Nat} {sp : SpAt}
    (h : sp.strictlyBelow m = true) (hN : 0 < (geometry cfg).N) (hNE : (geometry cfg).N ≤ E.toNat)
    (hm : m ≤ E.toNat) : sp.value (geometry cfg) E ≠ E := fun he =>
  absurd (congrArg BitVec.toNat he) (Nat.ne_of_lt (value_lt h hN hNE hm))

/-! ## The boundary -/

/-- What `boundaryRows` says, unpacked. -/
theorem boundaryRows_spec {c : CheckedFrameConfig} {parts : List FnPart}
    (h : boundaryRows c parts = true) :
    let G := geometry c.cfg
    let S := (sign c).prog.length
    let L := (leave c).prog.length
    let sg := c.cfg.pacRet.isSome
    let m := G.N + c.cfg.realignMax
    0 < G.N ∧ (0 < S → cieRowAt c parts 0 false = true) ∧
      (∀ n < enterSteps c, (G.proGhost n).sp = .depth 0 →
        (G.proGhost n).fp = none ∧ cieRowAt c parts (S + proPc c n) sg = true) ∧
      (∀ n < enterSteps c, (G.proGhost n).sp ≠ .depth 0 →
        (G.proGhost n).sp.strictlyBelow m = true) ∧
      ∀ j ∈ exits c parts, (∀ k < L, (G.epiGhost k).sp.strictlyBelow m = true) ∧
        cieRowAt c parts (headLen c + j + L) sg = true ∧
        (c.cfg.pacRet = some .adjacent →
          cieRowAt c parts (headLen c + j + L + 1) false = true) := by
  simp only [boundaryRows, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hN, hS⟩, hpro⟩, hepi⟩ := h
  refine ⟨hN, fun hpos => hS.resolve_left (by omega), fun n hn h0 => ?_, fun n hn h0 => ?_,
    fun j hj => ?_⟩
  · have := hpro n hn
    simp only [h0, ↓reduceIte, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
    exact this
  · have := hpro n hn
    simpa only [h0, ↓reduceIte] using this
  · obtain ⟨⟨hk, hr⟩, ha⟩ := hepi j hj
    exact ⟨hk, hr, fun hadj => ha.resolve_left fun h => h hadj⟩

/-- A register holding `ra`'s bits is `ra`. -/
theorem toInt64_of_bits {x : UInt64} {ra : Int64} (h : x.toBitVec = ra.toBitVec) :
    x.toInt64 = ra :=
  Int64.toBitVec_inj.mp (by simpa using h)

/-- **The activation's boundary at its entry `sp`** (step 21.8b's signed entry boundary): for a
function linked as `fl` at `before`, entered in `t` with room and `AAPCS64.Call`, whose rows
`boundaryRows` accepts and whose body's own invariant `Jb` keeps `sp` off the entry's `E`, its
trace decomposition with its frame states (`FnStates`) gives: every state of every raw prefix
from the entry at `sp = E` is the return (`Returned ra E`) or at a CIE-row address (`cieCode`)
and unwinds there, under the address's signing state (`signedCode`), to the call site with the
continuation `ra` and `x19`–`x29` as at `t` (`NestedAt`). These states are the entry
(unsigned), the state after `paciasp` (signed, `x30 = Pac.lr pauth .A ra E`), the epilogue's
end with `sp` restored (signed before `autiasp` and at `retaa`, `x30` the link-register value
`lr`; unsigned without `pacRet`), and with `autiasp; ret` the `ret` (unsigned, `x30 = ra`). -/
theorem FnStates.boundary [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart)
    {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))] {name : String}
    {Rs : SymbolResolver} {e : Nat} {R R' : Mem 64 → Prop} {ra : Int64}
    {Q : MachineData → MachineData → Prop} {t : MachineData} {I : MachineState → Prop}
    {Jb : MachineData → MachineState → Prop}
    (hlink : LinkedAs (fnProg c name parts) fl) (hrows : boundaryRows c parts = true)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t)
    (hJb : ∀ s u, Jb s u → u.data.regs.SP.toBitVec ≠ t.regs.SP.toBitVec)
    (h : FnStates c parts (before ++ (fl ++ after)) before.length Rs
      (before ++ (fl ++ after)).toExecutable e R R' ra Q t I Jb) :
    ∀ tr u, Reach machine Rs (before ++ (fl ++ after)).toExecutable
        (Returned ra t.regs.SP.toBitVec)
        ⟨t, (before ++ (fl ++ after)).toExecutable.addrOf before.length⟩ tr u →
      u.data.regs.SP.toBitVec = t.regs.SP.toBitVec →
      Returned ra t.regs.SP.toBitVec u ∨
        (cieCode c parts (before ++ (fl ++ after)) before.length u.pc ∧
          NestedAt (signedCode c parts (before ++ (fl ++ after)) before.length u.pc) t ra u) := by
  intro tr u hr hsp
  obtain ⟨hN, hS0, hpro0, hproB, hepi⟩ := boundaryRows_spec hrows
  have hNE : (geometry c.cfg).N ≤ t.regs.SP.toBitVec.toNat := by omega
  have hm : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat := by omega
  have h30 := toInt64_of_bits hcall.2.1
  -- The link-register value, in the PAuth state `pauth` at `sp = E`, is `NestedLr`'s.
  have hlr : ∀ (u : MachineState), u.data.pauth = t.pauth →
      u.data.regs.SP.toBitVec = t.regs.SP.toBitVec →
      c.cfg.lr t.pauth ra t.regs.SP.toBitVec =
        NestedLr c.cfg.pacRet.isSome u.data.pauth ra u.data.regs.SP.toBitVec := by
    intro u hpa hsp'
    rw [hpa, hsp']
    rfl
  unfold FnStates FnSegmentsBy at h
  rcases h tr u hr with ⟨-, -, ⟨-, hpa⟩, -⟩ |
    ⟨tr₁, m, tr₂, -, -, -, -, -, -, -, -, hrest⟩
  · -- The prologue.
    rcases hpa with ⟨hS, hpc, hdat⟩ | ⟨n, hn, hpc, hat⟩
    · -- The entry, before the signing.
      right
      obtain ⟨hc, hsg⟩ := cieRowAt_addr (before := before) (after := after) hlink (hS0 hS)
      rw [show u.pc = (before ++ (fl ++ after)).toExecutable.addrOf (before.length + 0) from hpc]
      refine ⟨hc, ?_⟩
      rw [hsg]
      unfold NestedAt
      rw [hdat]
      exact ⟨h30, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · -- The entry the prologue's states are described from: `x30 = lr` after the signing.
      have hat' : ProAt c e R (c.cfg.lr t.pauth ra t.regs.SP.toBitVec)
          (if c.cfg.pacRet.isSome then Pac.signState c.cfg ra t else t) n u.data := hat
      have ht' : ∀ t' : MachineData,
          t' = (if c.cfg.pacRet.isSome then Pac.signState c.cfg ra t else t) →
          t'.regs.SP = t.regs.SP ∧ t'.pauth = t.pauth ∧
            (∀ r, r ≠ .X30 → t'.regs.getXReg r = t.regs.getXReg r) ∧
            t'.regs.X30.toInt64 =
              NestedLr c.cfg.pacRet.isSome t.pauth ra t.regs.SP.toBitVec := by
        rintro _ rfl
        split
        · next hps =>
          refine ⟨Pac.signState_sp, rfl, fun r hr => Pac.signState_getXReg hr, ?_⟩
          rw [toInt64_of_bits Pac.signState_x30]
          rfl
        · next hps =>
          simp only [Bool.not_eq_true] at hps
          exact ⟨rfl, rfl, fun _ _ => rfl, by simp only [NestedLr, hps]; exact h30⟩
      generalize ht'e : (if c.cfg.pacRet.isSome then Pac.signState c.cfg ra t else t) = t'
        at hat'
      obtain ⟨hspt, hpat, hregt, h30t⟩ := ht' t' ht'e.symm
      have hsp' := hat'.2.2.2.2.2.1
      rw [hspt] at hsp'
      by_cases h0 : ((geometry c.cfg).proGhost n).sp = .depth 0
      · obtain ⟨hfp, hrow⟩ := hpro0 n hn h0
        obtain ⟨hc, hsg⟩ := cieRowAt_addr (before := before) (after := after) hlink hrow
        right
        rw [hpc, Nat.add_assoc]
        refine ⟨hc, ?_⟩
        rw [hsg]
        have h29 := hat'.2.2.2.2.2.2.1
        have hregs := hat'.2.2.2.2.2.2.2.1
        rw [hfp] at h29
        simp only [Option.elim] at h29
        have hr : ∀ r : XReg, r ≠ .X16 → r ≠ .X29 → r ≠ .X30 →
            u.data.regs.getXReg r = t.regs.getXReg r :=
          fun r h1 h2 h3 => (hregs r h1 h2).trans (hregt r h3)
        refine ⟨?_, ?_⟩
        · show (u.data.regs.getXReg .X30).toInt64 = _
          rw [hregs .X30 (by decide) (by decide), hat'.2.1, hpat, hsp]
          exact h30t
        · exact ⟨hr .X19 (by decide) (by decide) (by decide),
            hr .X20 (by decide) (by decide) (by decide),
            hr .X21 (by decide) (by decide) (by decide),
            hr .X22 (by decide) (by decide) (by decide),
            hr .X23 (by decide) (by decide) (by decide),
            hr .X24 (by decide) (by decide) (by decide),
            hr .X25 (by decide) (by decide) (by decide),
            hr .X26 (by decide) (by decide) (by decide),
            hr .X27 (by decide) (by decide) (by decide),
            hr .X28 (by decide) (by decide) (by decide),
            UInt64.toBitVec_inj.mp (h29.trans
              (congrArg UInt64.toBitVec (hregt .X29 (by decide))))⟩
      · -- Below the entry's `sp`.
        exact absurd (hsp'.symm.trans hsp) (SpAt.value_ne (hproB n hn h0) hN hNE hm)
  · rcases hrest with ⟨-, -, ⟨-, -, hJ⟩, -⟩ |
      ⟨tr₂', m', tr₃, -, -, -, -, hfi', -, hkk', j, hj, -, -, -, -, ⟨-, hepiS⟩⟩
    · exact absurd hsp (hJb _ _ hJ)
    · obtain ⟨hkL, hend, hadj⟩ := hepi j hj
      rcases hepiS with ⟨k, hk, hpc, hat⟩ | ⟨hadj', hpc, v, hv, hdat⟩ | ⟨hret, -⟩
      · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · exact absurd (hat.2.2.2.2.2.1.symm.trans hsp) (SpAt.value_ne (hkL k hlt) hN hNE hm)
        · -- The epilogue's end, `sp` restored: `x30 = lr`.
          right
          obtain ⟨hc, hsg⟩ := cieRowAt_addr (before := before) (after := after) hlink hend
          obtain ⟨⟨-, hsr, hx30, -⟩, -⟩ := hat.atRet hfi'
          rw [hpc, Nat.add_assoc, Nat.add_assoc]
          rw [Nat.add_assoc] at hc hsg
          refine ⟨hc, ?_⟩
          rw [hsg]
          refine ⟨?_, hsr⟩
          rw [toInt64_of_bits hx30]
          cases hps : c.cfg.pacRet.isSome
          · simp [FrameConfig.lr, hps, NestedLr]
          · rw [← hps]
            refine hlr u ?_ hsp
            rw [hat.2.2.1]
            exact hkk' (by rw [hps])
      · -- After `autiasp`, at the `ret`: `x30 = ra`.
        right
        obtain ⟨hc, hsg⟩ :=
          cieRowAt_addr (before := before) (after := after) hlink (hadj hadj')
        obtain ⟨⟨-, hsr, -, -⟩, -⟩ := hv.atRet hfi'
        rw [hpc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
        rw [Nat.add_assoc, Nat.add_assoc] at hc hsg
        refine ⟨hc, ?_⟩
        rw [hsg]
        unfold NestedAt
        rw [hdat]
        refine ⟨?_, hsr⟩
        show (v.regs.setXReg .X30 ra.toBitVec).X30.toInt64 = ra
        exact toInt64_of_bits (by simp [Reg64s.setXReg])
      · exact .inl hret

/-- **A recursive callee stays out of its caller's own states** (`StaysOut … OwnState`), the
premise `EntersValidCallee` asks at a recursive call: for the activation of `FnStates.boundary`
entered from a call at `s` (with `x19`–`x29` as at `s`, as `Called` keeps them) to the
continuation `ra`, every state of every raw prefix from the entry is, at `sp = E`, not one of
the function's own states for that call, or the return. -/
theorem FnStates.staysOut [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart)
    {before fl after : Code} [WellFormedLayout (before ++ (fl ++ after))] {name : String}
    {Rs : SymbolResolver} {e : Nat} {R R' : Mem 64 → Prop} {ra : Int64}
    {Q : MachineData → MachineData → Prop} {t s : MachineData} {I : MachineState → Prop}
    {Jb : MachineData → MachineState → Prop}
    (hlink : LinkedAs (fnProg c name parts) fl) (hrows : boundaryRows c parts = true)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t)
    (hJb : ∀ s u, Jb s u → u.data.regs.SP.toBitVec ≠ t.regs.SP.toBitVec)
    (h : FnStates c parts (before ++ (fl ++ after)) before.length Rs
      (before ++ (fl ++ after)).toExecutable e R R' ra Q t I Jb)
    (hs : AAPCS64.SavedRegs s t) :
    ∀ tr u, Reach machine Rs (before ++ (fl ++ after)).toExecutable
        (Returned ra t.regs.SP.toBitVec)
        ⟨t, (before ++ (fl ++ after)).toExecutable.addrOf before.length⟩ tr u →
      StaysOut (OwnState (fnCode c parts (before ++ (fl ++ after)) before.length)
          (cieCode c parts (before ++ (fl ++ after)) before.length)
          (signedCode c parts (before ++ (fl ++ after)) before.length) s ra)
        ra t.regs.SP.toBitVec u := by
  intro tr u hr hsp hown
  rcases FnStates.boundary c parts hlink hrows hroom hcall hJb h tr u hr hsp with hret | ⟨hc, hn⟩
  · exact hret
  · exact absurd ⟨hc, hn.1, savedRegs_trans hs hn.2⟩ hown.2

/-- **The activation stays at or below its entry `sp` and keeps its memory frame**, what a
recursive caller asks of its callee's states besides `FnStates.staysOut`: for an activation
entered in `t` with room and `AAPCS64.Call`, whose rows `boundaryRows` accepts and whose body's
own invariant `Jb` says the same of its states, every state of every raw prefix from the entry
has `sp` at most the entry's `E`, and memory holding `R` (the entry's frame) or `R'` (the exit's)
beside the rest. -/
theorem FnStates.within [PACFunction] (c : CheckedFrameConfig) (parts : List FnPart)
    {W : Code} [Layout W] {start : Nat} {Rs : SymbolResolver} {X : Executable} {e : Nat}
    {R R' : Mem 64 → Prop} {ra : Int64} {Q : MachineData → MachineData → Prop}
    {t : MachineData} {I : MachineState → Prop} {Jb : MachineData → MachineState → Prop}
    (hrows : boundaryRows c parts = true)
    (hroom : (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat)
    (hcall : AAPCS64.Call (stackNeed c.cfg e t) R ra t)
    (hJb : ∀ s u, Jb s u → u.data.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat ∧
      ((u.data.dmem =⋆ (fun _ => True) ⋆ R) ∨ (u.data.dmem =⋆ (fun _ => True) ⋆ R')))
    (h : FnStates c parts W start Rs X e R R' ra Q t I Jb) :
    ∀ tr u, Reach machine Rs X (Returned ra t.regs.SP.toBitVec)
        ⟨t, W.toExecutable.addrOf start⟩ tr u →
      u.data.regs.SP.toBitVec.toNat ≤ t.regs.SP.toBitVec.toNat ∧
        ((u.data.dmem =⋆ (fun _ => True) ⋆ R) ∨ (u.data.dmem =⋆ (fun _ => True) ⋆ R')) := by
  intro tr u hr
  obtain ⟨hN, -, -, hproB, hepi⟩ := boundaryRows_spec hrows
  have hNE : (geometry c.cfg).N ≤ t.regs.SP.toBitVec.toNat := by omega
  have hm : (geometry c.cfg).N + c.cfg.realignMax ≤ t.regs.SP.toBitVec.toNat := by omega
  have hneed : stackNeed c.cfg e t ≤ t.regs.SP.toBitVec.toNat :=
    c.cfg.stackNeed_le hcall.1 (by simpa using hroom)
  have keep : ∀ {Y P : Mem 64 → Prop} {d : Mem 64}, (d =⋆ Y ⋆ P) → d =⋆ (fun _ => True) ⋆ P :=
    fun h => Std.ExtHashMap.sep_mono (fun _ _ => trivial) (fun _ h => h) h
  -- `sp` at a ghost's value: the entry's, or strictly below it.
  have hval : ∀ sp : SpAt, (sp = .depth 0 ∨ sp.strictlyBelow ((geometry c.cfg).N +
      c.cfg.realignMax) = true) →
      (sp.value (geometry c.cfg) t.regs.SP.toBitVec).toNat ≤ t.regs.SP.toBitVec.toNat := by
    rintro sp (rfl | hb)
    · simp only [SpAt.value, below, BitVec.sub_zero, Nat.le_refl]
    · exact Nat.le_of_lt (SpAt.value_lt hb hN hNE hm)
  unfold FnStates FnSegmentsBy at h
  rcases h tr u hr with ⟨-, -, ⟨-, hpa⟩, -⟩ |
    ⟨tr₁, m, tr₂, -, -, -, -, -, -, -, -, hrest⟩
  · -- The prologue.
    rcases hpa with ⟨-, -, hdat⟩ | ⟨n, hn, -, hat⟩
    · rw [hdat]
      exact ⟨Nat.le_refl _, .inl (keep hcall.2.2)⟩
    · have hat' : ProAt c e R (c.cfg.lr t.pauth ra t.regs.SP.toBitVec)
          (if c.cfg.pacRet.isSome then Pac.signState c.cfg ra t else t) n u.data := hat
      have ht' : ∀ t' : MachineData,
          t' = (if c.cfg.pacRet.isSome then Pac.signState c.cfg ra t else t) →
          t'.regs.SP = t.regs.SP := by
        rintro _ rfl
        split
        · exact Pac.signState_sp
        · rfl
      generalize ht'e : (if c.cfg.pacRet.isSome then Pac.signState c.cfg ra t else t) = t'
        at hat'
      have hspt := ht' t' ht'e.symm
      have hsp' := hat'.2.2.2.2.2.1
      rw [hspt] at hsp'
      have hneed' : stackNeed c.cfg e t' ≤ t'.regs.SP.toBitVec.toNat := by
        simp only [stackNeed, hspt] at hneed ⊢
        exact hneed
      refine ⟨?_, .inl (keep (hat'.reserve hneed'))⟩
      rw [hsp']
      refine hval _ ?_
      by_cases h0 : ((geometry c.cfg).proGhost n).sp = .depth 0
      · exact .inl h0
      · exact .inr (hproB n hn h0)
  · rcases hrest with ⟨-, -, ⟨-, -, hJ⟩, -⟩ |
      ⟨tr₂', m', tr₃, -, -, -, -, hfi', -, -, j, hj, -, -, -, -, ⟨-, hepiS⟩⟩
    · exact hJb _ _ hJ
    · obtain ⟨hkL, -, -⟩ := hepi j hj
      rcases hepiS with ⟨k, hk, -, hat⟩ | ⟨-, -, v, hv, hdat⟩ | ⟨-, v, hv, hdat⟩
      · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · refine ⟨?_, .inr (keep (hat.frameMem hfi'))⟩
          rw [hat.2.2.2.2.2.1]
          exact hval _ (.inr (hkL k hlt))
        · obtain ⟨⟨hsp, -, -, hmem⟩, -⟩ := hat.atRet hfi'
          exact ⟨by rw [hsp]; exact Nat.le_refl _, .inr (keep hmem)⟩
      · obtain ⟨⟨hsp, -, -, hmem⟩, -⟩ := hv.atRet hfi'
        rw [hdat]
        exact ⟨by rw [SP_setXReg']; exact hsp ▸ Nat.le_refl _, .inr (keep hmem)⟩
      · obtain ⟨⟨hsp, -, -, hmem⟩, -⟩ := hv.atRet hfi'
        rw [hdat]
        split
        · exact ⟨by rw [SP_setXReg']; exact hsp ▸ Nat.le_refl _, .inr (keep hmem)⟩
        · exact ⟨hsp ▸ Nat.le_refl _, .inr (keep hmem)⟩

end AArch64Asm.Frame
