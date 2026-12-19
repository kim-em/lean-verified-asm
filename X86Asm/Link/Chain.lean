/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Link.Lowering
public import X86Asm.Const.LoadFloat

/-!
# Chaining `Link.Runs` code with linked fragments

`Link.Runs R code rest P Q` runs `code` at the start of a link unit `code ++ rest` linked
against the resolver `R`; a `Linked` fragment's contract holds at every position of every unit,
linked against every resolver. So a linked fragment can follow `Link.Runs` code in the same
execution: `Runs.thenLinked`. For example (`gotLoad_then_loadFloat`), in a PIC body linked
against `R` (the link model's `M.resolver`, say), a load through the GOT
(`CodeModel.dataLoad` of a preemptible symbol, `Seq.gotLoad`) followed by a constant load from
the pool (`Const.loadFloat`).
-/

@[expose] public section

-- The `EquivBEq`/`LawfulBEq (BitVec 64)` instances in the statements (under `⋆`) as elaborated
-- before this file was a `module` (issue #31), so that every statement is unchanged.
attribute [local instance high] Std.LawfulBEqOrd.equivBEq Std.LawfulBEqOrd.lawfulBEq

open VerifiedAsm
namespace X86Asm.Link

open Kraken (WellFormedLayout Labels label! label?)
open LinkModel
open Std.ExtHashMap

/-- **`Link.Runs` code, then a linked fragment**, in one unit `code ++ (a.prog ++ rest)` linked
against `R`, which meets `a`'s requirement: from `P`, the run reaches a state where `a`'s postcondition holds of some state `s'`
`code` ended in (`Q s s'`), at the layout the unit induces on `a`. -/
theorem Runs.thenLinked {G : Type} (R : SymbolResolver) (code rest : Code) (a : Linked G)
    (hreq : a.req R) [WellFormedLayout (code ++ (a.prog ++ rest))]
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hc : Runs R code (a.prog ++ rest) P Q) (A : Kraken.Label → Int64) (g : G)
    (hres : Resolves (code ++ (a.prog ++ rest)) a.externs A)
    (h : ∀ s s', P s → Q s s' → a.pre (midLayout code a.prog rest) A g s')
    (s : MachineData) (hs : P s) :
    Eventually (step1 ((code ++ (a.prog ++ rest)).toExecutable.withResolver R))
      (fun st => ∃ s', Q s s' ∧ a.post (midLayout code a.prog rest) A g s' st ∧
        a.clobbers.Agree s' st.data)
      ⟨s, (code ++ (a.prog ++ rest)).toExecutable.startAddr⟩ := by
  refine eventually_trans _ _ _ _ (hc s hs) ?_
  rintro ⟨s', pc⟩ ⟨hpc, hq⟩
  dsimp only at hpc hq
  subst hpc
  exact eventually_weaken _ _ _ _ (fun st ⟨hp, ha⟩ => ⟨s', hq, hp, ha⟩)
    (a.spec_mid R hreq code rest A g hres s' (h s s' hs hq))

section Example

variable (R : SymbolResolver) (sym : Kraken.Label) (rest : Code)

/-- `gotLoad_runs`, also saying that memory and the vector registers are unchanged (so that a
later block can use them). -/
theorem gotLoad_runs_mem (r : Reg64) [l : WellFormedLayout (Seq.gotLoad sym r ++ rest)]
    (slot a : Int64) (hslot : R.symbol? .got sym = some slot) (v : UInt64)
    (Rest : DataMem → Prop) :
    Runs R (Seq.gotLoad sym r) rest
      (fun s => s.dmem =⋆ GotFilled slot a ⋆ Eq (v.At a.toBitVec) ⋆ Rest)
      (fun s s' => regVal s'.regs r = v ∧ s'.dmem = s.dmem ∧ s'.zmms = s.zmms) := by
  cases r
  all_goals
    intro s h_mem
    simp only [GotFilled] at h_mem
    rw [← Kraken.Executable.addrOf_zero]
    sym =>
    kstep
    case h_mem =>
      tactic =>
        dsimp only
        rw [rip_addr]
        ecancel
    case h_len => exact UInt64.toBytes_length _
    kstep
    case h_mem =>
      tactic =>
        dsimp only
        rw [ptr_addr, show a.toUInt64.toBitVec = a.toBitVec from rfl]
        rw [Std.ExtHashMap.sep_comm (Eq (a.toUInt64.At slot.toBitVec))] at h_mem
        ecancel
    case h_len => exact UInt64.toBytes_length _
    kstep
    tactic =>
    refine .done _ ⟨rfl, ?_, rfl, rfl⟩
    simp [regVal, Reg64s.get64, UInt64.toBytes, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

/-- **A GOT load, then a constant load, in one execution** linked against `R`: the unit
`movq sym@GOTPCREL(%rip), %r; movq (%r), %r; movss/movsd .LCPn(%rip), %xmm{dst}; rest`, with
`sym`'s GOT slot filled with its address `a` and `v` at `a`, the slot within `± 2 GiB` of the
end of the `GOTPCREL` load (directive 0, ending at `addrOf 1`), and the pool entry's bytes at
`.LCPn` (within `± 2 GiB` of the end of the constant load, directive 2, ending at `addrOf 3`),
loads `v` into `%r` and the constant into `%xmm{dst}`: `%zmm{dst}` is `FloatConst.Loaded`
relative to its value in the initial state, so bits 511:128 are the initial ones. Memory is
unchanged. -/
theorem gotLoad_then_loadFloat (r : Reg64) (l : Kraken.Label) (c : Const.FloatConst)
    (dst : Feasibility.ConstPool.LegacyXmm)
    [WellFormedLayout (Seq.gotLoad sym r ++ ((Const.loadFloatAt l c dst).prog ++ rest))]
    (slot a : Int64) (hslot : R.symbol? .got sym = some slot)
    (_hgot : RipFits slot
      ((Seq.gotLoad sym r ++ ((Const.loadFloatAt l c dst).prog ++ rest)).toExecutable.addrOf 1))
    (v : UInt64) (A : Kraken.Label → Int64)
    (hl : (Seq.gotLoad sym r ++ ((Const.loadFloatAt l c dst).prog ++ rest)
      ).toExecutable.labels.label? l = some (A l))
    (hfit : RipFits (A l)
      ((Seq.gotLoad sym r ++ ((Const.loadFloatAt l c dst).prog ++ rest)).toExecutable.addrOf 3))
    (Rest : DataMem → Prop) (s : MachineData)
    (hmem : s.dmem =⋆ GotFilled slot a ⋆ Eq (v.At a.toBitVec) ⋆
      (DataImage A [c.dir] (A l) ⋆ Rest)) :
    Eventually (step1 ((Seq.gotLoad sym r ++ ((Const.loadFloatAt l c dst).prog ++ rest)
        ).toExecutable.withResolver R))
      (fun st => st.pc = (Seq.gotLoad sym r ++ ((Const.loadFloatAt l c dst).prog ++ rest)
          ).toExecutable.addrOf 3 ∧
        regVal st.data.regs r = v ∧ c.Loaded (s.zmms.get512 dst.1) (st.data.zmms.get512 dst.1) ∧
        st.data.dmem = s.dmem)
      ⟨s, (Seq.gotLoad sym r ++ ((Const.loadFloatAt l c dst).prog ++ rest)
        ).toExecutable.startAddr⟩ := by
  have hsub := Sub.middle (Seq.gotLoad sym r) (Const.loadFloatAt l c dst).prog rest
  have he : addrIn [Const.loadDir c l dst.1]
      (midLayout (Seq.gotLoad sym r) (Const.loadFloatAt l c dst).prog rest) 1 = _ :=
    @Sub.addr _ _ _ (midLayout (Seq.gotLoad sym r) (Const.loadFloatAt l c dst).prog rest).toLayout
      _ _ _ hsub 1 (Nat.le_refl _)
  have h := Runs.thenLinked R (Seq.gotLoad sym r) rest (Const.loadFloatAt l c dst) trivial
    (gotLoad_runs_mem R sym _ r slot a hslot v (DataImage A [c.dir] (A l) ⋆ Rest)) A
    (GotFilled slot a ⋆ Eq (v.At a.toBitVec) ⋆ Rest)
    (fun x hx => by simp only [Const.loadFloatAt, List.mem_singleton] at hx; subst hx; exact hl)
    (fun s s' hP ⟨_, hm, _⟩ => ⟨by rw [he]; exact hfit, by
      rw [hm]; rw [sep_comm_l] at hP; exact hP⟩) s hmem
  refine eventually_weaken _ _ _ _ ?_ h
  rintro st ⟨s', ⟨hv, hm, hz⟩, ⟨hpc, hld, hm'⟩, hg, -⟩
  rw [hz] at hld
  refine ⟨hpc.trans he, ?_, hld, hm'.trans hm⟩
  simp only [regVal] at hv ⊢
  rw [hg r (by simp [Const.loadFloatAt]), hv]

end Example

end X86Asm.Link
