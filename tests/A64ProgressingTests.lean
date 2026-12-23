/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Frame.Proof.Progressing
import AArch64Asm.Link.Tls
import AArch64Asm.Step
import VerifiedAsm.Budget

/-!
# `Progressing` fragments on AArch64 (milestone 20, step 20.14a)

The raw-trace API (`VerifiedAsm.Effect`, `VerifiedAsm.Budget`, `VerifiedAsm.Progressing`) over
AArch64's effect machine (`AArch64Asm.effectMachine`), with every premise discharged here, so
that a premise no fragment can meet, or a conclusion that says nothing, does not build:

* the prologue and the epilogue over the raw machine (`enterProgressing`, `leaveProgressing`),
  and the epilogue with its `ret` as a whole unit, for every checked configuration
  (`leaveRet_unit`, from `leaveRet`);
* the static local-exec block, a `Linked` fragment, as a raw guarantee in every unit
  (`localExec_progressing`: `Linked.toProgressing`, its first stop from
  `Linked.firstStop_of_closed`);
* **the budgeted store-exclusive** (`interpStoreExclusive_reserved_AllB`): `AllB` of a reserved,
  aligned, untagged, mapped store-exclusive at budget `n` is the passing branch at `n` and, when
  `n = k + 1`, the failing branch at `k`, the form of 20.14's budgeted step lemma;
* **the clobber guarantee is not vacuous** (`no_movz_without_clobbers`): no `Progressing`
  fragment whose program is `movz x0, #0`, with no clobbers and its end as its stop, has a
  precondition that holds for an admitted resolver, at a layout and an entry state with `x0 = 1`.
-/

open VerifiedAsm

/-! ## AArch64 -/

namespace A64ProgressingTests

open Kraken.AArch64 AArch64Asm AArch64Asm.Frame AArch64Asm.Emit

/-- The prologue over the raw machine keeps `sp` aligned at every state of every run. -/
example [PACFunction] (c : CheckedFrameConfig) (l g s st) :
    (enterProgressing c).inv l g s st = SpAligned st.data :=
  rfl

/-- The epilogue's first stop is its end. -/
example [PACFunction] (c : CheckedFrameConfig) (l g st) :
    (leaveProgressing c).stop l g st ↔ st.pc = addrIn (leave c).prog l (leave c).prog.length :=
  Iff.rfl

/-- **The epilogue and its `ret`** as the whole unit `leave ++ [ret]`, for every checked
configuration: from `FrameInv`, the first stop at `ra` (off the epilogue, and not the `ret`'s
address), with `AfterLeave`. -/
theorem leaveRet_unit [PACFunction] (c : CheckedFrameConfig) (R : SymbolResolver)
    [l : Kraken.WellFormedLayout ((leave c).prog ++ [retInstr])] (g : FrameGhost)
    (hra : ¬ @Kraken.Program.ContainsAddr _ _ (leave c).prog (layoutLeft l).toLayout g.ra)
    (hret : g.ra ≠ ((leave c).prog ++ [retInstr]).toExecutable.addrOf (leave c).prog.length) :
    ProgressingAt machine R ((leave c).prog ++ [retInstr]) 0 (FrameInv c.cfg g.e g.R g.ra g.entry)
      (fun _ st => SpAligned st.data)
      (fun st => st.pc = g.ra ∧
        ¬ @Kraken.Program.ContainsAddr _ _ (leave c).prog (layoutLeft l).toLayout st.pc)
      (fun s st => st.pc = g.ra ∧ AfterLeave c.cfg g.e g.R g.ra g.entry st.data ∧
        SpAligned st.data ∧ memory st.data = memory s ∧ (leave c).clobbers.Agree s st.data) :=
  leaveRet c R (Sub.left _ _) (by simp) g _ (fun _ hc h => h.2 hc)
    (fun _ _ h => hret (by rw [Nat.zero_add] at h; exact h.1.symm))
    (fun _ _ => ⟨rfl, hra⟩)

open AArch64Asm.Link VerifiedAsm.Link

/-- **A static thread-local block in every unit**: `localExec`'s raw guarantees, its first stop
its end, from its `Linked` contract (closed, no external label, falling through). -/
theorem localExec_progressing [PACFunction] (M : LinkModel) (R : SymbolResolver)
    (hreq : (localExec M "tv" .X3 0).req R) (W : Code) [Kraken.WellFormedLayout W] (i : Nat)
    (lv : Kraken.WellFormedLayout (localExec M "tv" .X3 0).prog)
    (hsub : @Sub _ _ (localExec M "tv" .X3 0).prog lv.toLayout W _ i) (A : Kraken.Label → Int64)
    (th : ThreadTls) (hres : VerifiedAsm.Resolves W (localExec M "tv" .X3 0).externs A) :
    ProgressingAt machine R W i ((localExec M "tv" .X3 0).pre lv A th) (fun _ _ => True)
      (fun st => st.pc = addrIn (localExec M "tv" .X3 0).prog lv 3)
      (fun s st => (localExec M "tv" .X3 0).post lv A th s st ∧
        machine.Agree (localExec M "tv" .X3 0).clobbers s st.data) :=
  Linked.toProgressing _ (fun lv _ _ st => st.pc = addrIn (localExec M "tv" .X3 0).prog lv 3)
    (fun _ _ _ _ _ h => h.1)
    (Linked.firstStop_of_closed _
      (show machine.Closed (Emit.localExecSeq "tv" .X3 0) from
        (by decide : (Emit.localExecSeq "tv" .X3 0).flatMap Directive.usedLabels ⊆
          Kraken.Program.labels (Emit.localExecSeq "tv" .X3 0)))
      rfl (localExec_fallsThrough M "tv" .X3 0))
    R hreq W i lv hsub A th hres

/-! ### The budgeted store-exclusive -/

/-- **A reserved store-exclusive, budgeted**: with the full reservation match (address, byte
count, pair, TagChecked), an aligned, untagged, mapped address and `sp` aligned when it is the
base, the step at budget `n` is the passing branch (the label `true` first, then the write
permission, then the store and status 0) at `n`, and, when `n = k + 1`, the failing branch (the
label `false`, then the access choice, then status 1) at `k`. -/
theorem interpStoreExclusive_reserved_AllB (mem : BaseAddrExpr) (s : MachineData)
    (status : RegOrZr .W32) (bytes : Nat) (pair : Bool) {w : Nat} (v : BitVec w)
    (next : MachineData → Effects) (n : Nat) (post : MachineState × Nat → Prop)
    (hsp : mem.base = .SP → s.regs.SP.toBitVec % 16#64 = 0#64)
    (hexcl : s.excl = .exclusiveAccess ⟨mem.eval s, bytes, pair, mem.tagChecked⟩)
    (halign : mem.eval s % BitVec.ofNat 64 bytes = 0#64) (htag : tagged (mem.eval s) = false)
    (hmem : s.mapped (mem.eval s) bytes) :
    AllB (mem.interpStoreExclusive s status bytes pair v next) n post ↔
      AllB (({ s with excl := .openAccess }.write (mem.eval s) (Int.toBytes bytes v.toInt)).setRegOrZr
          status 0#32 next) n post ∧
        ∀ k, n = k + 1 → AllB ({ s with excl := .openAccess }.setRegOrZr status 1#32 next) k post := by
  rw [BaseAddrExpr.interpStoreExclusive, BaseAddrExpr.checkSPAlignment_ok mem s _ hsp,
    MachineData.storeExclusiveAt]
  have hmem' : ({ s with excl := .openAccess } : MachineData).mapped (mem.eval s) bytes := hmem
  simp only [hexcl, halign, htag, hmem', Bool.not_true, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte]
  cases n with
  | zero => simp
  | succ k => simp [Access.forall]

/-! ### The clobber guarantee -/

/-- `movz x0, #0`. -/
def movProg : Code := [ins (.MOVZ (xz .X0) (.int64 0) .LSL0)]

/-- The AArch64 layout of `movProg` at `0x1000`. -/
@[instance_reducible]
def movLayout : Kraken.WellFormedLayout movProg where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

/-- An entry state with `x0 = 1`. -/
def entry : MachineData := { regs := ({} : Reg64s).setXReg .X0 1#64 }

/-- The state `movz x0, #0` leaves. -/
def exit : MachineData :=
  let v : BitVec 64 := (BitVec.ofInt 64 (0 : Int64).toInt &&& 0xFFFF#64) <<<
    (MovShift.LSL0 : MovShift .W64).toNat
  { entry with regs := entry.regs.setRegOrZr (xz .X0) v }

/-- **No fragment hides a register write**: a `Progressing` fragment whose program is
`movz x0, #0`, whose clobbers name no register, and whose stop is its end, cannot have a
precondition that holds at `movLayout` and `entry` (`x0 = 1`) for a resolver satisfying its
requirement: the step from the entry reaches the end, a first stop, with `x0 = 0`, so the
postcondition's clobber agreement fails there. -/
theorem no_movz_without_clobbers [PACFunction] (a : Progressing machine Unit)
    (hp : a.prog = movProg) (hc : a.clobbers = {})
    (hstop : ∀ l g st, a.stop l g st ↔ st.pc = addrIn a.prog l a.prog.length)
    (R : SymbolResolver) (hreq : a.req R) (hpre : a.pre (hp ▸ movLayout) () entry) : False := by
  obtain ⟨⟨prog, cfi, tlsdescCalls, _, clobbers⟩, pre, inv, post, stop, req, spec⟩ := a
  dsimp only at hp hc hstop hreq hpre spec
  subst hp hc
  letI := movLayout
  have h := (spec R hreq movLayout () entry hpre).safe
  have hns : ¬ stop movLayout () ⟨entry, movProg.toExecutable.addrOf 0⟩ := by
    rw [hstop]
    exact of_decide_eq_true rfl
  have hstep : ResolverMachine.stepWith (M := machine) R movProg.toExecutable
      ⟨entry, movProg.toExecutable.addrOf 0⟩ (· = ⟨exit, movProg.toExecutable.addrOf 1⟩) := by
    show @step1 _ R movProg.toExecutable _ _
    rw [Step.step1_at R (p := movProg) (k := 0) rfl, Interp.movz]
    rfl
  have hy : stop movLayout () ⟨exit, movProg.toExecutable.addrOf 1⟩ := (hstop _ _ _).mpr rfl
  have hx0 := (h.post_of_step hns hstep hy).2.1 .X0 (by simp)
  revert hx0
  exact of_decide_eq_true rfl

end A64ProgressingTests
