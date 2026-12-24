/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Protector
public import AArch64Asm.Frame.Proof.DynFunction
import Kraken.SeparationTactics
import all Kraken.Separation

/-!
# The stack protector, dynamic frames

Milestone 21, step 21.7, the dynamic form: the two-outcome contract of a protected function
with a dynamic area, `function_correct_dyn_sp`, the counterpart of `function_correct_sp`
(`AArch64Asm.Frame.Proof.Protector`) with `function_correct_dyn`'s exits and traps
(`AArch64Asm.Frame.Proof.DynFunction`).

**The code.** A dynamic frame's body moves `sp`, so its canary is addressed from `x29`: the
canary store's `stur x17, [x29, #-8]` and each check's `ldur x17, [x29, #-8]`
(`FrameConfig.canarySlot`, `.fp`; `canary_dyn`: `x29 − 8` is the top 8 bytes of the body area).
Every epilogue starts with the check, before its `add sp, x29, #0`. The code is
`fnProgSP c name parts`, as for a static frame, with the dynamic-area parts among the body's.

**The traps** (`DynTrapAtSP`): the `brk`s of the dynamic-area parts, as `DynTrapAt` counts them,
in the protected body `bodyProgSP` (each early return a protected exit, `protExit`). They are
`brk`s of the linked unit (`DynTrapAtSP.brk_at`), where the run ends.

**The contract** (`function_correct_dyn_sp`): from `AAPCS64.Call` with the guard in the rest of
memory, the head as for a static frame (`protHead_run`: the signing, the prologue and the
canary store, to `FrameInvS` with the canary holding `G`), and a body that runs to a protected
exit in `CanaryExit` (`x29` at the record, the guard's cells and the canary holding some `v` it
establishes `K v` of) and, if `v = G`, in `FrameInvD` with whatever locals, outgoing area and
ghost, with `Q` and the keys kept, or, if `v ≠ G`, in the caller's `Sk`, a predicate the check
keeps (`InReserve`, by `inReserve_check`), or to a trap with the body prover's `Tr t i`. Then
for some such `v`: either `v = G` and the function returns to `ra` with `AAPCS64.Ret`, `Q` and
the keys kept (the epilogue from `FrameInvD`, `leave_dyn_spec`, and `Pac.ret_run`), or `v ≠ G`
and the run reaches that exit's failure call with `x29` at the record, the cells as the check
read them and `Sk`; or the run stopped at a trap. `function_correct_dyn_sp_intact`: a body of a
dynamic frame that keeps the canary (in the locals, `FrameInvD.canaryExit`) and the frame
returns or traps.

As for `function_correct_sp`, the body premise is an aligned run, the guard and the keys are
asked for at body entry and at the chosen exit only, and the trace-level form is not stated.
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.Stack
open VerifiedAsm
open AArch64Asm.Link
open Std.ExtHashMap

@[expose] public section

namespace AArch64Asm.Frame

/-! ## The traps -/

/-- **The traps of a protected body, from index `k`**, its early exits numbered from `n`: `i` is
the index in `bodyProgSP c name n parts` (counted from `k`) of a `brk` of a dynamic-area part,
an allocation's or a release's, as `DynTrapFrom` counts them in `bodyProg`. -/
def DynTrapFromSP (c : CheckedFrameConfig) (name : String) :
    Nat → Nat → List FnPart → Nat → Prop
  | _, _, [], _ => False
  | n, k, .dynAlloc _ _ _ _ f :: ps, i | n, k, .alloca _ _ _ _ f :: ps, i
  | n, k, .release _ _ f :: ps, i =>
    (k ≤ i ∧ f.prog[i - k]? = some trapInstr) ∨ DynTrapFromSP c name n (k + f.prog.length) ps i
  | n, k, .code f :: ps, i | n, k, .dispatch f _ :: ps, i | n, k, .mark _ f :: ps, i =>
    DynTrapFromSP c name n (k + f.prog.length) ps i
  | n, k, .earlyReturn :: ps, i =>
    DynTrapFromSP c name (n + 1) (k + (protExit c (okLabel name n)).length) ps i

/-- **The traps of a protected body**: the indices in `bodyProgSP c name 0 parts` of the
dynamic-area parts' `brk`s. -/
def DynTrapAtSP (c : CheckedFrameConfig) (name : String) (parts : List FnPart) (i : Nat) :
    Prop :=
  DynTrapFromSP c name 0 0 parts i

/-- **A trap is a `brk` of the protected body**: `DynTrapFromSP c name n k parts i` is a `brk`
at index `i − k` of `bodyProgSP c name n parts`. -/
theorem DynTrapFromSP.brk (c : CheckedFrameConfig) (name : String) :
    ∀ {n k : Nat} {parts : List FnPart} {i : Nat}, DynTrapFromSP c name n k parts i →
      k ≤ i ∧ (bodyProgSP c name n parts)[i - k]? = some trapInstr
  | _, _, [], _, h => h.elim
  | n, k, p :: ps, i, h => by
    have step : ∀ (f : Code) (m : Nat), bodyProgSP c name n (p :: ps) =
          f ++ bodyProgSP c name m ps → DynTrapFromSP c name m (k + f.length) ps i →
        k ≤ i ∧ (bodyProgSP c name n (p :: ps))[i - k]? = some trapInstr := fun f m hf h => by
      obtain ⟨hle, hb⟩ := DynTrapFromSP.brk c name h
      refine ⟨by omega, ?_⟩
      rw [hf, List.getElem?_append_right (by omega)]
      rw [show i - k - f.length = i - (k + f.length) by omega]
      exact hb
    have here : ∀ (f : Code) (m : Nat), bodyProgSP c name n (p :: ps) =
          f ++ bodyProgSP c name m ps → k ≤ i → f[i - k]? = some trapInstr →
        k ≤ i ∧ (bodyProgSP c name n (p :: ps))[i - k]? = some trapInstr :=
      fun f m hf hle hb => by
        refine ⟨hle, ?_⟩
        have hlt : i - k < f.length := (List.getElem?_eq_some_iff.mp hb).1
        rw [hf, List.getElem?_append_left hlt]
        exact hb
    cases p with
    | code f | dispatch f _ | mark _ f => exact step f.prog n rfl h
    | earlyReturn => exact step _ (n + 1) rfl h
    | dynAlloc _ _ _ _ f | alloca _ _ _ _ f | release _ _ f =>
      rcases h with ⟨hle, hb⟩ | h
      · exact here f.prog n rfl hle hb
      · exact step f.prog n rfl h

/-- **A trap of the protected function, linked**: at a trap `i` of the body, the linked function
holds the `brk` at index `before.length + headLen c + |canaryStore| + i` of its unit (linking
changes only calls). -/
theorem DynTrapAtSP.brk_at {c : CheckedFrameConfig} (hsp : c.cfg.stackProtector = true)
    {parts : List FnPart} {name : String} {before fl after : Code}
    (hlink : LinkedAs (fnProgSP c name parts) fl) {i : Nat} (hi : DynTrapAtSP c name parts i) :
    (before ++ (fl ++ after))[before.length + headLen c + (canaryStore c).prog.length + i]? =
      some trapInstr := by
  obtain ⟨bfl, i₀, rfl, hb⟩ := fnProgSP_linked hsp hlink
  obtain ⟨-, hbi⟩ := DynTrapFromSP.brk c name hi
  rw [Nat.sub_zero] at hbi
  have hlt : i < (bodyProgSP c name 0 parts).length := (List.getElem?_eq_some_iff.mp hbi).1
  have hlen : (enter c (probeLabel name)).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length _ _
  have hbfl : bfl[i]? = some trapInstr := LinkedAs.trap hb hbi
  have hbl : i < bfl.length := by rw [← LinkedAs.length_eq hb]; exact hlt
  have hW : before ++ ((sign c).prog ++ ((enter c (probeLabel name)).prog ++
        ((canaryStore c).prog ++ (bfl ++ protExitL c (okLabel name (earlyCount parts)) i₀))) ++
        after) =
      (before ++ (sign c).prog ++ (enter c (probeLabel name)).prog ++ (canaryStore c).prog) ++
        (bfl ++ (protExitL c (okLabel name (earlyCount parts)) i₀ ++ after)) := by
    simp
  rw [hW, show before.length + headLen c + (canaryStore c).prog.length + i =
      (before ++ (sign c).prog ++ (enter c (probeLabel name)).prog ++
        (canaryStore c).prog).length + i by
        simp [hlen, headLen, Nat.add_assoc],
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hbl]
  exact hbfl

/-! ## The frame at a protected exit -/

/-- **The dynamic frame invariant after code changing only `x16`, `x17` and the flags**, memory
unchanged: the canary check keeps it. -/
theorem FrameInvD.of_regs {cfg : FrameConfig} {e : Nat} {L Out R : Mem 64 → Prop} {ra : Int64}
    {gh : DynGhost} {t s s' : MachineData} (hF : FrameInvD cfg e L Out R ra gh t s)
    (hx : ∀ r, r ≠ .X16 → r ≠ .X17 → s'.regs.getXReg r = s.regs.getXReg r)
    (hsp : s'.regs.SP = s.regs.SP) (hm : s'.dmem = s.dmem) :
    FrameInvD cfg e L Out R ra gh t s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hF
  have e29 : s'.regs.X29 = s.regs.X29 := hx .X29 (by decide) (by decide)
  refine ⟨h1, h2, h3, by rw [hsp]; exact h4, h5, h6, h7, fun f hf => by rw [e29]; exact h8 f hf,
    fun r hr => ?_, by rw [hm]; exact h10⟩
  rw [hx _ (by cases r <;> decide) (by cases r <;> decide)]
  exact h9 r hr

/-- **What the check reads, from the dynamic frame invariant** with the canary holding `v` in
the locals and the guard in the rest of memory, `sp` aligned. -/
theorem FrameInvD.canaryExit {cfg : FrameConfig} {e : Nat} {L Out R : Mem 64 → Prop}
    {ra : Int64} {gh : DynGhost} {t s : MachineData} {slot g : Int64} {G v : UInt64}
    (hv : cfg.valid = true) (ha : SpAligned s)
    (hF : FrameInvD cfg e (Cell v (canaryAddr cfg t.regs.SP.toBitVec) ⋆ L) Out
      (GuardCells slot g G ⋆ R) ra gh t s) :
    CanaryExit cfg t.regs.SP.toBitVec slot g G v s := by
  obtain ⟨hd, -, -, -, -, -, -, hfp, -, hm⟩ := hF
  refine ⟨ha, ?_, ?_⟩
  · unfold CanaryBase
    simp only [hd, ↓reduceIte]
    have hsh := cfg.dynamic_shape hd hv
    have hP : (geometry cfg).fpToCfa = some (geometry cfg).P := by
      simp [geometry_fpToCfa, FrameConfig.fpToCfa, cfg.dynamic_fp hd, FrameConfig.recordFromE,
        cfg.dynamic_record hd, hsh, FrameConfig.P]
    exact hfp _ hP
  · let E := t.regs.SP.toBitVec
    let B := (geometry cfg).bodySp E
    let C := dynSp B gh.blocks
    refine ⟨FrameParts cfg ra t ⋆ ((geometry cfg).MarkCells E gh.marks ⋆ L) ⋆
      Blocks (geometry cfg).out B gh.blocks ⋆ Extent (geometry cfg).out C Out ⋆
      Reserve (e - (B.toNat - C.toNat)) C ⋆ R, ?_⟩
    have h2 : (FrameParts cfg ra t ⋆
        ((geometry cfg).MarkCells E gh.marks ⋆ (Cell v (canaryAddr cfg E) ⋆ L)) ⋆
        Blocks (geometry cfg).out B gh.blocks ⋆ Extent (geometry cfg).out C Out ⋆
        Reserve (e - (B.toNat - C.toNat)) C ⋆ (GuardCells slot g G ⋆ R)) s.dmem :=
      sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h =>
        sep_mono (fun _ h => h) (fun _ h => h.2) h) (fun _ h => h) h) (fun _ h => h) h)
        (fun _ h => h) h) (fun _ h => h) hm
    refine cast (congrFun ?_ _) h2; ac_rfl

/-! ## The protected dynamic function -/

/-- **The check keeps `sp` within the reservation**: `InReserve` reads only `sp`, which the
canary check (`checkClobbers`) does not write, so it is a predicate `function_correct_dyn_sp`
carries to a failure call. -/
theorem inReserve_check {cfg : FrameConfig} {e : Nat} {t : MachineData} (s s' : MachineData)
    (h : checkClobbers.Agree s s') (_hm : memory s' = memory s)
    (hr : InReserve cfg e t s) : InReserve cfg e t s' := by
  unfold InReserve at *
  rw [h.2.1 rfl]
  exact hr

/-- **A protected function with a dynamic frame: the two outcomes, or a trap.** As
`function_correct_sp`, for a checked configuration with a stack protector, the code `fnProgSP`
linked as `fl` in a unit run under a resolver `Rs` that gives `__stack_chk_guard` a GOT slot
`slot` (`GuardCells slot g G`, part of the rest of memory), with `function_correct_dyn`'s exits
and traps. The body starts as the head leaves it (`FrameInvS` with the canary holding `G`) and
runs to a protected exit with the canary holding some `v` it establishes `K v` of, in
`CanaryExit` (`x29` at the record, the guard's cells and the canary's in memory), and, if
`v = G`, in `FrameInvD` with whatever locals, outgoing area and ghost, with `Q` and the keys
kept, and, if `v ≠ G`, in the caller's `Sk`, a predicate the check keeps (it reads only what
`checkClobbers` and memory leave; `InReserve` is one, `inReserve_check`); or to a trap of the body
(`DynTrapAtSP`) at index `i` with `Tr t i`. Then:
* **intact** (`v = G`): the run returns to `ra`, aligned, with `AAPCS64.Ret`, `Q` and the keys
  kept;
* **overwritten** (`v ≠ G`): the run reaches the exit's failure call `bl __stack_chk_fail`
  (`fl`'s `bl` there, as linked), with `x29` at the record and the memory the check read
  (`CanaryExit`) and `Sk`. Nothing else of the frame need be intact;
* **trapped**: the run stops at a trap of an allocation, `alloca` or release part
  (`DynTrapAtSP`), with `Tr t i`.

Every outcome takes the entry premise that the frame and the reservation fit below the entry
`sp` (no wrap). The body premise is an `Eventually` with an exit postcondition: its `FrameInvD`
bounds the live blocks within the reservation at the chosen intact exit only, not at every state
of the body. As in `function_correct_sp`, whose premises the others are, the guard and the keys
are asked for at body entry; at a protected exit the guard's cells are asked through
`CanaryExit` on both branches, the keys (`KeysKept`) only at an intact one, and a trap asks
neither. -/
theorem function_correct_dyn_sp [PACFunction] (c : CheckedFrameConfig)
    (hsp : c.cfg.stackProtector = true)
    (parts : List FnPart) (before fl after : Code) [WellFormedLayout (before ++ (fl ++ after))]
    (Rs : SymbolResolver) (slot g : Int64) (G : UInt64) (e : Nat) (R R' : Mem 64 → Prop)
    (ra : Int64) (Q : MachineData → MachineData → Prop)
    (Tr : MachineData → Nat → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (name : String) (K : UInt64 → Prop) (Sk : MachineData → Prop) :
    let W := before ++ (fl ++ after)
    let X := W.toExecutable
    let lr := c.cfg.lr t.pauth ra t.regs.SP.toBitVec
    let base := before.length + headLen c + (canaryStore c).prog.length
    let atExit : MachineState → Prop := fun st =>
      ∃ j ∈ exitsSP c name parts, st.pc = W.toExecutable.addrOf (base + j)
    let atFail : MachineState → Prop := fun st =>
      ∃ j ∈ exitsSP c name parts,
        st.pc = W.toExecutable.addrOf (base + j + (canaryCmpProg c.cfg.canarySlot).length + 1)
    let trappedTr : MachineState → Prop := fun st =>
      ∃ i, DynTrapAtSP c name parts i ∧ st.pc = W.toExecutable.addrOf (base + i) ∧
        Tr t i st.data
    @symbol? Rs (.gotEntry .got) stackChkGuard = some slot →
    LinkedAs (fnProgSP c name parts) fl →
    d.disjoint (exitClobbers c) = true →
    d.disjoint checkClobbers = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (∀ s s', checkClobbers.Agree s s' → memory s' = memory s → Sk s → Sk s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat →
    PacReady c.cfg t ra →
    (∀ s, FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec G) (GuardCells slot g G ⋆ R)
        lr t s → SameArgs t s → KeysKept c.cfg t s →
      Eventually (alignedStep Rs X)
        (fun st => (atExit st ∧ ∃ v, K v ∧
            CanaryExit c.cfg t.regs.SP.toBitVec slot g G v st.data ∧
            (v = G → (∃ L Out gh, FrameInvD c.cfg e L Out (GuardCells slot g G ⋆ R') lr gh t
                st.data) ∧ Q t st.data ∧ KeysKept c.cfg t st.data) ∧
            (v ≠ G → Sk st.data)) ∨
          trappedTr st)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R) ra t →
    Eventually (alignedStep Rs X)
      (fun st => (∃ v, K v ∧
          ((v = G ∧ st.pc = ra ∧ SpAligned st.data ∧
              AAPCS64.Ret (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R') ra t st.data ∧
              Q t st.data ∧ KeysKept c.cfg t st.data) ∨
            (v ≠ G ∧ atFail st ∧ CanaryExit c.cfg t.regs.SP.toBitVec slot g G v st.data ∧
              Sk st.data))) ∨
        trappedTr st)
      ⟨t, W.toExecutable.addrOf before.length⟩ := by
  intro W X lr base atExit atFail trappedTr hslot hlink hdl hdc hQ hSk hroom hready hbody hcall
  obtain ⟨bfl, i₀, rfl, hb⟩ := fnProgSP_linked hsp hlink
  have hel : (enter c (probeLabel name)).prog.length = (enter c).prog.length :=
    (geometry c.cfg).enterProg_length _ _
  have hNE : c.cfg.N ≤ t.regs.SP.toBitVec.toNat := by
    have := (geometry_N c.cfg) ▸ hroom; omega
  refine protHead_run c hsp rfl Rs hslot hroom hcall fun s' hF hargs hkeys' => ?_
  -- The body, to a protected exit or a trap.
  refine eventually_trans _ _ _ _ (hbody s' hF hargs hkeys') ?_
  rintro ⟨s3, pc⟩ (⟨⟨j, hj, hpc⟩, v, hK, ⟨ha3, hb3, F, hm3⟩, hint, hsk⟩ | htr)
  · dsimp only at hpc ha3 hb3 hm3 hint hsk
    subst hpc
    obtain ⟨A, C, ok, i, hAC, hAl⟩ := exitSP_split hsp hb _ i₀ [] hj
    have hW : W = (before ++ (sign c).prog ++ (enter c (probeLabel name)).prog ++
        (canaryStore c).prog ++ A) ++
        ((canaryCmpProg c.cfg.canarySlot ++ [beqOk ok, .instr i, .label ok]) ++
          ((leave c).prog ++ (retProg c.cfg.pacRet ++ (C ++ after)))) := by
      show before ++ (((sign c).prog ++ ((enter c (probeLabel name)).prog ++
        ((canaryStore c).prog ++ (bfl ++ protExitL c (okLabel name (earlyCount parts)) i₀)))) ++
        after) = _
      have hAC' := hAC
      rw [List.append_nil] at hAC'
      rw [hAC', protExitL]
      simp
    have hPl : (before ++ (sign c).prog ++ (enter c (probeLabel name)).prog ++
        (canaryStore c).prog ++ A).length = base + j := by
      simp only [List.length_append, hel, hAl, base, headLen]
      omega
    have hcc := CodeAt.of_eq hW hPl
    -- The canary check.
    have hca3 : canaryAddr c.cfg t.regs.SP.toBitVec = slotLoc c.cfg.canarySlot s3.regs :=
      (slotLoc_canary hsp c.valid hNE hb3).symm
    rw [hca3] at hm3
    refine canaryCheck_contract (R := Rs) (p := W) (G := G) (g := g) (v := v) (Rest := F) hslot
      hcc ha3 hm3 (fun s4 hout hv => ?_) (fun s4 hout hv => ?_)
    -- Intact: the epilogue from `FrameInvD` and its return.
    · obtain ⟨⟨L, Out, gh, hF3⟩, hq3, hk3⟩ := hint hv
      have hx4 : ∀ r, r ≠ .X16 → r ≠ .X17 → s4.regs.getXReg r = s3.regs.getXReg r :=
        fun r h16 h17 => hout.1.1 r (by simp [checkClobbers, h16, h17])
      have hF4 := FrameInvD.of_regs hF3 hx4 (hout.1.2.1 rfl) hout.2.2.2.2
      have hmem4 : memory s4 = memory s3 :=
        memory_eq_iff.2 ⟨hout.2.2.2.2, hout.1.2.2.2.2.1 rfl⟩
      have hq4 : Q t s4 := hQ _ _ (Clobbers.agreeOn_of_agree hdc hout.1) hmem4 hq3
      have hk4 : KeysKept c.cfg t s4 := fun h => hout.1.2.2.2.2.2.1.trans (hk3 h)
      have hW' : W = (before ++ (sign c).prog ++ (enter c (probeLabel name)).prog ++
          (canaryStore c).prog ++ A ++
          (canaryCmpProg c.cfg.canarySlot ++ [beqOk ok, .instr i, .label ok])) ++
          ((leave c).prog ++ (retProg c.cfg.pacRet ++ (C ++ after))) := by
        rw [hW]
        simp
      have hPl' : (before ++ (sign c).prog ++ (enter c (probeLabel name)).prog ++
          (canaryStore c).prog ++ A ++
          (canaryCmpProg c.cfg.canarySlot ++ [beqOk ok, .instr i, .label ok])).length =
          base + j + (canaryCmpProg c.cfg.canarySlot).length + 3 := by
        rw [List.length_append, hPl]
        simp
        omega
      obtain ⟨ll, hll⟩ := sub_of_eq hW'
      have hepi := run_of_fragmentSpec hll (leave_closed c) (leave_resolverFree c) Rs
        (leave_dyn_spec c e L Out (GuardCells slot g G ⋆ R') lr gh t) hF4
      rw [hPl'] at hepi
      refine eventually_trans _ _ _ _ hepi ?_
      rintro ⟨u, pc⟩ ⟨hpc, ⟨hsp', hsaved, h30, hmu⟩, hal, hag, hdm⟩
      dsimp only at hpc hsp' hsaved h30 hmu hal hag hdm
      subst hpc
      have hku : KeysKept c.cfg t u := fun h => hag.2.2.2.2.2.1.trans (hk4 h)
      have hspu : u.regs.SP = t.regs.SP := UInt64.toBitVec_inj.1 hsp'
      have hcr : CodeAt W (base + j + (canaryCmpProg c.cfg.canarySlot).length + 3 +
          (leave c).prog.length) (retProg c.cfg.pacRet) :=
        CodeAt.of_eq (A := before ++ (sign c).prog ++ (enter c (probeLabel name)).prog ++
          (canaryStore c).prog ++ A ++
          (canaryCmpProg c.cfg.canarySlot ++ [beqOk ok, .instr i, .label ok]) ++ (leave c).prog)
          (C := C ++ after) (by rw [hW']; simp) (by rw [List.length_append, hPl'])
      refine Pac.ret_run Rs hcr hal (by rw [Pac.lr_congr hku hspu]; exact h30)
        (Pac.PacReady.congr hready hku)
        (.inl ⟨v, hK, .inl ⟨hv, rfl, ?_, ⟨?_, Pac.savedRegs_retState hsaved, ?_⟩, ?_, ?_⟩⟩)
      · show (Pac.retState c.cfg ra u).regs.SP.toBitVec.toNat % 16 = 0
        rw [Pac.retState_sp]; exact hal
      · rw [Pac.retState_sp]; exact hsp'
      · rw [Pac.retState_dmem]; exact hmu
      · refine hQ _ _ (Clobbers.agreeOn_of_agree hdl (hag.trans Pac.retState_agree)) ?_ hq4
        rw [Pac.retState_memory]; exact hdm
      · intro h; rw [Pac.retState_pauth]; exact hku h
    -- Overwritten: at the exit's failure call, in what the check read.
    · have hx4 : ∀ r, r ≠ .X16 → r ≠ .X17 → s4.regs.getXReg r = s3.regs.getXReg r :=
        fun r h16 h17 => hout.1.1 r (by simp [checkClobbers, h16, h17])
      refine .done _ (.inl ⟨v, hK, .inr ⟨hv, ⟨j, hj, rfl⟩,
        ⟨?_, hb3.of_regs hx4 (hout.1.2.1 rfl), F, ?_⟩, ?_⟩⟩)
      · unfold SpAligned; rw [hout.1.2.1 rfl]; exact ha3
      · rw [← hca3] at hm3
        exact hout.2.2.2.2 ▸ hm3
      · exact hSk _ _ hout.1 (memory_eq_iff.2 ⟨hout.2.2.2.2, hout.1.2.2.2.2.1 rfl⟩) (hsk hv)
  -- A trap of the body: the run ends there.
  · exact .done _ (.inr htr)

/-- **A dynamic body that keeps the canary and the frame returns, or traps.**
`function_correct_dyn_sp` with the body leaving the canary holding the guard `G` among the
locals of `FrameInvD`, aligned, with `Q` and the keys kept: the function goes from
`AAPCS64.Call` to `ra` with `AAPCS64.Ret`, `Q` and the keys kept, or stops at a trap of the body
with `Tr t i`. It asks for a dynamic frame: a static one's exits are never in `FrameInvD`, and its
body has no dynamic-area traps. -/
theorem function_correct_dyn_sp_intact [PACFunction] (c : CheckedFrameConfig)
    (hsp : c.cfg.stackProtector = true) (_hdyn : c.cfg.dynamic = true)
    (parts : List FnPart) (before fl after : Code) [WellFormedLayout (before ++ (fl ++ after))]
    (Rs : SymbolResolver) (slot g : Int64) (G : UInt64) (e : Nat) (R R' : Mem 64 → Prop)
    (ra : Int64) (Q : MachineData → MachineData → Prop)
    (Tr : MachineData → Nat → MachineData → Prop) (d : Clobbers) (t : MachineData)
    (name : String) :
    let W := before ++ (fl ++ after)
    let X := W.toExecutable
    let lr := c.cfg.lr t.pauth ra t.regs.SP.toBitVec
    let base := before.length + headLen c + (canaryStore c).prog.length
    let atExit : MachineState → Prop := fun st =>
      ∃ j ∈ exitsSP c name parts, st.pc = W.toExecutable.addrOf (base + j)
    let trappedTr : MachineState → Prop := fun st =>
      ∃ i, DynTrapAtSP c name parts i ∧ st.pc = W.toExecutable.addrOf (base + i) ∧
        Tr t i st.data
    @symbol? Rs (.gotEntry .got) stackChkGuard = some slot →
    LinkedAs (fnProgSP c name parts) fl →
    d.disjoint (exitClobbers c) = true →
    d.disjoint checkClobbers = true →
    (∀ s s', d.AgreeOn s s' → memory s' = memory s → Q t s → Q t s') →
    (geometry c.cfg).N + c.cfg.realignMax + e ≤ t.regs.SP.toBitVec.toNat →
    PacReady c.cfg t ra →
    (∀ s, FrameInvS c.cfg e (CanaryBody c.cfg t.regs.SP.toBitVec G) (GuardCells slot g G ⋆ R)
        lr t s → SameArgs t s → KeysKept c.cfg t s →
      Eventually (alignedStep Rs X)
        (fun st => (atExit st ∧ SpAligned st.data ∧
            (∃ L Out gh, FrameInvD c.cfg e (Cell G (canaryAddr c.cfg t.regs.SP.toBitVec) ⋆ L)
              Out (GuardCells slot g G ⋆ R') lr gh t st.data) ∧
            Q t st.data ∧ KeysKept c.cfg t st.data) ∨
          trappedTr st)
        ⟨s, W.toExecutable.addrOf base⟩) →
    AAPCS64.Call (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R) ra t →
    Eventually (alignedStep Rs X)
      (fun st => (st.pc = ra ∧ SpAligned st.data ∧
          AAPCS64.Ret (stackNeed c.cfg e t) (GuardCells slot g G ⋆ R') ra t st.data ∧
          Q t st.data ∧ KeysKept c.cfg t st.data) ∨
        trappedTr st)
      ⟨t, W.toExecutable.addrOf before.length⟩ := by
  intro W X lr base atExit trappedTr hslot hlink hdl hdc hQ hroom hready hbody hcall
  refine eventually_weaken _ _ _ _ ?_ (function_correct_dyn_sp c hsp parts before fl after Rs
    slot g G e R R' ra Q Tr d t name (· = G) (fun _ => True) hslot hlink hdl hdc hQ
    (fun _ _ _ _ _ => trivial) hroom hready
    (fun s hs ha hk => eventually_weaken _ _ _ _
      (fun _ h => match h with
        | .inl ⟨hx, hal, ⟨L, Out, gh, hF⟩, hq, hk'⟩ =>
          .inl ⟨hx, G, rfl, hF.canaryExit c.valid hal,
            fun _ => ⟨⟨_, Out, gh, hF⟩, hq, hk'⟩, fun _ => trivial⟩
        | .inr htr => .inr htr)
      (hbody s hs ha hk)) hcall)
  rintro st (⟨v, rfl, ⟨-, h⟩ | ⟨hne, -⟩⟩ | htr)
  · exact .inl h
  · exact absurd rfl hne
  · exact .inr htr

end AArch64Asm.Frame
