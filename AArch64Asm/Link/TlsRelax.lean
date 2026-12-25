/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Link.Tls

/-!
# What GNU `ld`'s TLS relaxations leave

The checker's initial-exec and descriptor sequences (`AArch64.initialExecAt`,
`AArch64.descriptorAt`) are exactly the instructions GNU `ld` may rewrite; the `mrs` of the
thread pointer and the code using the offset are ordinary code (issue #156). What the checker
relies on is each rewrite's end state: from the same state, the rewritten initial-exec pair ends
in the state the kept one does, when the GOT slot and the rewrite's immediates supply the same offset, and the rewritten descriptor in a state that meets the register
part of the call's contract. This module proves those end states, symbolically, of the
instructions `ld` writes (`elfNN_aarch64_tls_relax`, the same in binutils 2.42 and 2.46), with
the immediates it computes from the offset `TPREL(S)`; that `ld` writes these words is the black-box assumption the link
oracle and the QEMU runs check (`tests/json/cases.json`, `tests/aarch64/cli.sh`).

**Initial-exec** (`adrp xA, :gottprel:s; ldr xA, [xA, :gottprel_lo12:s]`, with at most one
`mrs xT, tpidr_el0`, `xT` not `xA`, between). Kept, the pair loads the slot's contents `o`
(`TPREL(S)` when the slot holds it, assumed: `ieKept_at`, `ieKeptMrs_at`); relaxed to local-exec in an executable,
`movz xA, #:tprel_g1:s, lsl #16; movk xA, #:tprel_g0_nc:s` (`ieRelaxed_at`, `ieRelaxedMrs_at`)
writes the offset `o` its immediates encode into the same register, for `o` below `2 ^ 32`. For
the same `o`, which two links need not give, the four theorems take the same continuation: from a
state `s` at the pair's first instruction, the run reaches the instruction after the pair with
`o` in `xA`, the thread pointer in `xT` when the `mrs` is between, and
every other register, the flags and memory as in `s`. That is a guarantee at the sequence's end
only. Each theorem is about one program under one resolver: it says nothing about how the code
after the pair behaves in another link, where addresses, layout and relocated values differ by
design. The run from there is a continuation proved for the program it runs in.

**The descriptor** (`adrp x0; ldr x1, [x0]; add x0, x0; blr x1`, the `:tlsdesc:` forms).
Relaxed to local-exec, `movz x0; movk x0; nop; nop` (`descLe_at`); to initial-exec,
`adrp x0, :gottprel:s; ldr x0, [x0, :gottprel_lo12:s]; nop; nop` (`descIe_at`). Both end at the
call's return address with `TPREL(S)` in `x0` and everything else as before. As guarantees at
the call's return boundary (`descLe_runs`, `descIe_runs`), run symbolically (`Frame.CodeAt` over
the rewritten directives, under a given resolver, the GOT slot assumed; no bridge to an image's
bytes) from static premises alone (the rewritten code has no descriptor), they establish a state
meeting the register part of the call's contract (`DescRegRet`: `x0` the offset, `tpidr_el0` the
thread pointer, the rest as `tlsDescClobbers` allows, memory unchanged), and compose with a
continuation from there that the caller proves separately. That is what code after the `blr`
relying only on the call's register convention needs. `descRelaxed_ret` is a fragment-level
fact about the written image: from the entry state its sequence reaches (`descriptorOut_at`,
which needs the filled descriptor), the candidate state `descEnd`, the full offset in `x0`, is a
return `LinkModel.TlsDescRet` allows. That it is the state a rewrite actually ends in is
`descLe_at`'s (the offset below `2 ^ 32`) or `descIe_at`'s (the GOT slot) premises' to give. It does not carry a continuation proved with `generalDynamic_runs`, which runs the
written image, over to the rewritten one: that continuation's memory premises name the
descriptor, which the rewritten image lacks.
-/

@[expose] public section

open Kraken (WellFormedLayout Layout Labels)
open Kraken.AArch64
open VerifiedAsm VerifiedAsm.Link

namespace AArch64Asm.Link

/-! ## The rewritten instructions -/

/-- `:tprel_g1:`'s immediate, bits 31:16 of the offset (`ld`'s `movz` of the high half). -/
def tprelG1 (o : Int64) : Int64 := Int64.ofBitVec ((o.toBitVec >>> 16) &&& 0xFFFF#64)

/-- `:tprel_g0_nc:`'s immediate, bits 15:0 of the offset (`ld`'s `movk` of the low half). -/
def tprelG0 (o : Int64) : Int64 := Int64.ofBitVec (o.toBitVec &&& 0xFFFF#64)

/-- `movz xA, #c, lsl #16`. -/
def movzHi (r : XReg) (c : Int64) : Kraken.AArch64.Directive :=
  Emit.ins (w := .W64) (.MOVZ (.low (.reg r) .W64) (.int64 c) .LSL16)

/-- `movk xA, #c`. -/
def movkLo (r : XReg) (c : Int64) : Kraken.AArch64.Directive :=
  Emit.ins (w := .W64) (.MOVK (.low (.reg r) .W64) (.int64 c) .LSL0)

/-- `nop`. -/
def nopI : Kraken.AArch64.Directive := Emit.ins (w := .W64) .NOP

/-- The written initial-exec pair, with `mid` (nothing or one `mrs`) between. -/
def iePair (sym : Kraken.Label) (r : XReg) (mid : Code) : Code :=
  Emit.adrp r (.pg_hi21 (.sym .gottprel sym)) :: mid ++
    [Emit.ldr r r (.lo12 (.sym .gottprel sym))]

/-- `ld`'s initial-exec to local-exec rewrite of `iePair`: each instruction keeps its register. -/
def ieLe (o : Int64) (r : XReg) (mid : Code) : Code :=
  movzHi r (tprelG1 o) :: mid ++ [movkLo r (tprelG0 o)]

/-- `ld`'s descriptor to local-exec rewrite: always `x0`. -/
def descLe (o : Int64) : Code := [movzHi .X0 (tprelG1 o), movkLo .X0 (tprelG0 o), nopI, nopI]

/-- `ld`'s descriptor to initial-exec rewrite: the `adrp` keeps `x0`, the `ldr` writes `x0`. -/
def descIe (sym : Kraken.Label) : Code := iePair sym .X0 [] ++ [nopI, nopI]

/-- The two halves rebuild an offset below `2 ^ 32`: `movk` of `:tprel_g0_nc:` after `movz` of
`:tprel_g1:`, as Kraken's semantics computes them. -/
theorem movk_movz_tprel (o : Int64) (ho : o.toBitVec.toNat < 2 ^ 32) :
    (((BitVec.ofInt 64 (tprelG1 o).toInt &&& 0xFFFF#64) <<< 16 &&& ~~~(0xFFFF#64 <<< 0)) |||
      ((BitVec.ofInt 64 (tprelG0 o).toInt &&& 0xFFFF#64) <<< 0)) = o.toBitVec := by
  simp only [tprelG1, tprelG0, ofInt_int64_toInt, Int64.toBitVec_ofBitVec]
  generalize o.toBitVec = x at ho
  ext i hi
  have hbit : ∀ j, 32 ≤ j → x.toNat.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ho (Nat.pow_le_pow_right (by decide) hj))
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft,
    BitVec.getElem_not, BitVec.getElem_ushiftRight, BitVec.shiftLeft_zero]
  have hF : ∀ j, (65535#64).toNat.testBit j = decide (j < 16) := fun j => by
    rw [show (65535#64).toNat = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simp only [BitVec.getElem_eq_testBit_toNat, BitVec.getLsbD, hF]
  by_cases h16 : i < 16
  · simp [h16]
  · by_cases h32 : i < 32
    · simp [h16, show 16 + (i - 16) = i by omega, show i - 16 < 16 by omega]
    · simp [h16, hbit i (by omega), show 16 + (i - 16) = i by omega]

/-! ## Steps -/

variable {R : SymbolResolver} {p : Code} [WellFormedLayout p] {k : Nat}
  {post : MachineState → Prop} {s : MachineData}

theorem Step.movz16 {r : XReg} {c : Int64} (hk : p[k]? = some (movzHi r c))
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg r ((BitVec.ofInt 64 c.toInt &&& 0xFFFF#64) <<< 16) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.movz hk (by simpa using h)

theorem Step.movk0 {r : XReg} {c : Int64} (hk : p[k]? = some (movkLo r c))
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg r (((s.regs.getXReg r).toBitVec &&& ~~~(0xFFFF#64 <<< 0)) |||
          ((BitVec.ofInt 64 c.toInt &&& 0xFFFF#64) <<< 0)) },
        p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  AArch64Asm.Step.movk hk (by simpa using h)

theorem Step.nop (hk : p[k]? = some nopI)
    (h : Step.Run R p post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  Step.next hk (fun _ _ _ => rfl) h

/-- `movz` then `movk` of the halves write the offset. -/
theorem Step.movzMovk {r : XReg} {o : Int64} (ho : o.toBitVec.toNat < 2 ^ 32)
    (h0 : p[k]? = some (movzHi r (tprelG1 o))) (h1 : p[k + 1]? = some (movkLo r (tprelG0 o)))
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg r o.toBitVec }, p.toExecutable.addrOf (k + 2)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine Step.movz16 h0 (Step.movk0 h1 ?_)
  rw [getXReg_setXReg_toBitVec, setXReg_overwrite, movk_movz_tprel o ho]
  exact h

/-! ## Initial-exec: kept and relaxed reach the same state -/

/-- The kept pair loads the slot's contents `o` into `xA` (`TPREL(S)`, when the slot holds it). -/
theorem ieKept_at {sym : Kraken.Label} {r : XReg} (hk : Frame.CodeAt p k (iePair sym r []))
    {slot o : Int64} (hs : R.symbol? .gottprel sym = some slot) {Rest : DataMem → Prop}
    (hm : s.dmem =⋆ Eq (o.toUInt64.At slot.toBitVec) ⋆ Rest)
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg r o.toBitVec }, p.toExecutable.addrOf (k + 2)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine Step.adrpSym (codeAt_get hk (i := 0) (by simp [iePair])) hs ?_
  refine Step.ldrLo12Sym (codeAt_get hk (i := 1) (by simp [iePair])) hs
    (getXReg_setXReg_toBitVec _ _ _) hm ?_
  rw [setXReg_overwrite]
  exact h

/-- The kept pair with `mrs xT` between, `xT` not `xA`. -/
theorem ieKeptMrs_at {sym : Kraken.Label} {r t : XReg} (htr : t ≠ r)
    (hk : Frame.CodeAt p k (iePair sym r [Emit.mrsTp t]))
    {slot o : Int64} (hs : R.symbol? .gottprel sym = some slot) {Rest : DataMem → Prop}
    (hm : s.dmem =⋆ Eq (o.toUInt64.At slot.toBitVec) ⋆ Rest)
    (h : Step.Run R p post
      ⟨{ s with regs := (s.regs.setXReg t s.tpidrEL0.toBitVec).setXReg r o.toBitVec },
        p.toExecutable.addrOf (k + 3)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine Step.adrpSym (codeAt_get hk (i := 0) (by simp [iePair])) hs ?_
  refine Step.mrsTp (codeAt_get hk (i := 1) (by simp [iePair])) ?_
  refine Step.ldrLo12Sym (codeAt_get hk (i := 2) (by simp [iePair])) hs
    (by rw [getXReg_setXReg_ne _ _ (Ne.symm htr), getXReg_setXReg_toBitVec]) hm ?_
  dsimp only
  rw [setXReg_comm _ _ _ (Ne.symm htr), setXReg_overwrite]
  exact h

/-- `ld`'s rewrite of the pair writes the same register with the same offset (`ieKept_at`'s
continuation), for an offset below `2 ^ 32`. -/
theorem ieRelaxed_at {r : XReg} {o : Int64} (ho : o.toBitVec.toNat < 2 ^ 32)
    (hk : Frame.CodeAt p k (ieLe o r []))
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg r o.toBitVec }, p.toExecutable.addrOf (k + 2)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  Step.movzMovk ho (codeAt_get hk (i := 0) (by simp [ieLe]))
    (codeAt_get hk (i := 1) (by simp [ieLe])) h

/-- The rewrite with `mrs xT` between (`ieKeptMrs_at`'s continuation). -/
theorem ieRelaxedMrs_at {r t : XReg} (htr : t ≠ r) {o : Int64} (ho : o.toBitVec.toNat < 2 ^ 32)
    (hk : Frame.CodeAt p k (ieLe o r [Emit.mrsTp t]))
    (h : Step.Run R p post
      ⟨{ s with regs := (s.regs.setXReg t s.tpidrEL0.toBitVec).setXReg r o.toBitVec },
        p.toExecutable.addrOf (k + 3)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine Step.movz16 (codeAt_get hk (i := 0) (by simp [ieLe])) ?_
  refine Step.mrsTp (codeAt_get hk (i := 1) (by simp [ieLe])) ?_
  refine Step.movk0 (codeAt_get hk (i := 2) (by simp [ieLe])) ?_
  dsimp only
  rw [getXReg_setXReg_ne _ _ (Ne.symm htr), getXReg_setXReg_toBitVec, setXReg_comm _ _ _ htr,
    setXReg_overwrite, movk_movz_tprel o ho, setXReg_comm _ _ _ (Ne.symm htr)]
  exact h

/-! ## The descriptor: the rewrites end at the return address with the offset in `x0` -/

/-- To local-exec. -/
theorem descLe_at {o : Int64} (ho : o.toBitVec.toNat < 2 ^ 32) (hk : Frame.CodeAt p k (descLe o))
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg .X0 o.toBitVec }, p.toExecutable.addrOf (k + 4)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  Step.movzMovk ho (codeAt_get hk (i := 0) (by simp [descLe]))
    (codeAt_get hk (i := 1) (by simp [descLe]))
    (Step.nop (codeAt_get hk (i := 2) (by simp [descLe]))
      (Step.nop (codeAt_get hk (i := 3) (by simp [descLe])) h))

/-- To initial-exec. -/
theorem descIe_at {sym : Kraken.Label} (hk : Frame.CodeAt p k (descIe sym))
    {slot o : Int64} (hs : R.symbol? .gottprel sym = some slot) {Rest : DataMem → Prop}
    (hm : s.dmem =⋆ Eq (o.toUInt64.At slot.toBitVec) ⋆ Rest)
    (h : Step.Run R p post
      ⟨{ s with regs := s.regs.setXReg .X0 o.toBitVec }, p.toExecutable.addrOf (k + 4)⟩) :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine Step.adrpSym (codeAt_get hk (i := 0) (by simp [descIe, iePair])) hs ?_
  refine Step.ldrLo12Sym (codeAt_get hk (i := 1) (by simp [descIe, iePair])) hs
    (getXReg_setXReg_toBitVec s.regs .X0 _) hm ?_
  refine Step.nop (codeAt_get hk (i := 2) (by simp [descIe, iePair])) ?_
  refine Step.nop (codeAt_get hk (i := 3) (by simp [descIe, iePair])) ?_
  rw [setXReg_overwrite]
  exact h

/-- The descriptor call's entry state from `s` (`descriptorOut_at`): `x1` the resolver function,
`x0` the descriptor, `x30` the return address, at `fn`. -/
def descEntry (s : MachineData) (fn d ret : Int64) : MachineState :=
  ⟨{ s with
      regs := ((s.regs.setXReg .X1 fn.toBitVec).setXReg .X0 d.toBitVec).setXReg .X30 ret.toBitVec },
    fn⟩

/-- The state a rewritten descriptor sequence ends in (`descLe_at`, `descIe_at`): `o` in `x0`, at
the return address. -/
def descEnd (s : MachineData) (o ret : Int64) : MachineState :=
  ⟨{ s with regs := s.regs.setXReg .X0 o.toBitVec }, ret⟩

/-- **A candidate end state the call's contract allows.** From a state ready for the call
(`TlsDescReady`) in the thread `th`, with the symbol at `a` there, the state `descEnd` with the
full offset `a − TP` in `x0`, everything else as before, at the return address, is one
`TlsDescRet` allows. It is the state a rewrite ends in only under `descLe_at`'s premise (the
offset below `2 ^ 32`; above it the local-exec rewrite writes the low 32 bits) or `descIe_at`'s
(the GOT slot holding the offset). It is allowed in the same thread, from the entry state the
written sequence reaches (`descriptorOut_at`: `x1` the resolver function, `x0` the descriptor,
`x30` the return address). -/
theorem descRelaxed_ret {M : LinkModel} {th : ThreadTls} {l : Kraken.Label}
    {fn arg ret d a : Int64} {n : Nat} {R' : DataMem → Prop} {Lp : BitVec 64 → Prop}
    (hr : M.TlsDescReady th l fn arg n R' Lp s) (ha : M.tlsAddr th l = some a) :
    M.TlsDescRet th th l fn arg ret n R' Lp
      (descEntry s fn d ret) (descEnd s (a - th.tp) ret) := by
  obtain ⟨-, -, hcur, -, -, -, -, hmem, hap⟩ := hr
  unfold descEntry descEnd
  refine ⟨rfl, ThreadTls.Extends.refl _ th, hcur, ⟨a, ha, rfl⟩,
    ⟨fun r hr => ?_, fun _ => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩, ?_, hap,
    fun _ _ => ⟨fun _ => rfl, rfl⟩⟩
  · simp only [LinkModel.tlsDescClobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    show (s.regs.setXReg .X0 _).getXReg r =
      (((s.regs.setXReg .X1 _).setXReg .X0 _).setXReg .X30 _).getXReg r
    rw [getXReg_setXReg_ne _ _ hr.1, getXReg_setXReg_ne _ _ hr.2.2, getXReg_setXReg_ne _ _ hr.1,
      getXReg_setXReg_ne _ _ hr.2.1]
  · show (s.regs.setXReg .X0 _).SP = (((s.regs.setXReg .X1 _).setXReg .X0 _).setXReg .X30 _).SP
    rw [SP_setXReg, SP_setXReg, SP_setXReg, SP_setXReg]
  · simp only [SP_setXReg]
    exact hmem

/-- `descRelaxed_ret` for a symbol with a static offset `o` (`M.tprel l = some o`), the offset
the rewrite's immediates or GOT slot hold: the end state with `o` in `x0` is an allowed return. -/
theorem descRelaxed_ret_tprel {M : LinkModel} {th : ThreadTls} {l : Kraken.Label}
    {fn arg ret d o : Int64} {n : Nat} {R' : DataMem → Prop} {Lp : BitVec 64 → Prop}
    (hr : M.TlsDescReady th l fn arg n R' Lp s) (ho : M.tprel l = some o) :
    M.TlsDescRet th th l fn arg ret n R' Lp
      (descEntry s fn d ret)
      (descEnd s o ret) := by
  have h := descRelaxed_ret (ret := ret) (d := d) hr (LinkModel.tlsAddr_of_tprel hr.2.1 ho)
  rwa [Int64.add_comm, Int64.add_sub_cancel] at h

/-! ## The descriptor's rewrites at the return boundary, symbolically

The rewritten image has no descriptor (`ld` drops the `R_AARCH64_TLSDESC` and its slot), so
`TlsDescReady`, which needs the filled descriptor in memory, cannot hold there, and
`descRelaxed_ret` is a statement about the written image's entry state, not a run of the
rewritten code. These theorems run the rewritten instructions themselves, from static premises
only: the symbol's `TPREL` in a well-formed thread whose pointer is in `tpidr_el0`, and for
initial-exec the GOT slot, its lookup under the resolver and its contents assumed. They reach the
return address in a state that meets the register part of the call's contract (`DescRegRet`),
with memory, known and UNKNOWN, unchanged. A continuation that holds at every such state, in the
same program (their hypothesis `h`), runs after either rewrite. They establish the return state only: the run from the return address, a fused
`mrs; ldr` tail included, is the continuation the caller proves separately (with its own premise
owning the TLS object's bytes, which `DescRegRet` does not supply), and they compose with it.
They are symbolic: they take `Frame.CodeAt` over the rewritten directives and run under
a given resolver, and do not relate an ELF image's bytes, layout or relocated values to them, as
`Link.Tls`'s `ImageMatch` theorems do for the written sequences. That bridge is not built. -/

/-- **The register part of the descriptor call's contract**, at the return address `ret`, from
the state `s` before the sequence, in the thread `th`: `x0` the offset of `l`'s address in `th`
from the thread pointer, `tpidr_el0` that thread pointer, every register but `x0`, `x1` and `x30`,
`sp`, `tpidr_el0` and the pointer-authentication state as in `s`, the flags and exclusive monitor
unconstrained (`tlsDescClobbers`), and memory as in `s`, its known and its UNKNOWN bytes. -/
def DescRegRet (M : LinkModel) (th : ThreadTls) (l : Kraken.Label) (ret : Int64) (s : MachineData)
    (t' : MachineState) : Prop :=
  t'.pc = ret ∧ (∃ a, M.tlsAddr th l = some a ∧ t'.data.regs.X0 = (a - th.tp).toUInt64) ∧
    t'.data.tpidrEL0 = th.tp.toUInt64 ∧ LinkModel.tlsDescClobbers.Agree s t'.data ∧
    t'.data.dmem = s.dmem ∧ t'.data.unknownMem = s.unknownMem

theorem descRegRet_descEnd {M : LinkModel} {th : ThreadTls} {l : Kraken.Label} {o ret : Int64}
    (hwf : th.Wf M.toLinkCore) (htp : s.tpidrEL0 = th.tp.toUInt64) (ho : M.tprel l = some o) :
    DescRegRet M th l ret s (descEnd s o ret) := by
  refine ⟨rfl, ⟨th.tp + o, LinkModel.tlsAddr_of_tprel hwf ho, ?_⟩, htp,
    ⟨fun r hr => ?_, fun _ => SP_setXReg _ _ _, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩,
    rfl, rfl⟩
  · rw [Int64.add_comm, Int64.add_sub_cancel]; rfl
  · simp only [LinkModel.tlsDescClobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact getXReg_setXReg_ne _ _ hr.1

/-- **The descriptor rewritten to local-exec**, at the return boundary: for a symbol with a static offset
below `2 ^ 32` in a well-formed thread whose pointer is in `tpidr_el0`, `movz x0; movk x0; nop;
nop` reaches every continuation that holds at each state `DescRegRet` allows at the return
address. -/
theorem descLe_runs {M : LinkModel} {th : ThreadTls} {l : Kraken.Label} {o : Int64}
    (hwf : th.Wf M.toLinkCore) (htp : s.tpidrEL0 = th.tp.toUInt64) (ho : M.tprel l = some o)
    (hlt : o.toBitVec.toNat < 2 ^ 32) (hk : Frame.CodeAt p k (descLe o))
    (h : ∀ t', DescRegRet M th l (p.toExecutable.addrOf (k + 4)) s t' → Step.Run R p post t') :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  descLe_at hlt hk (h _ (descRegRet_descEnd hwf htp ho))

/-- **The descriptor rewritten to initial-exec**, at the return boundary: with the GOT slot, at the address
the resolver gives `:gottprel:`, holding the symbol's static offset, `adrp x0; ldr x0; nop; nop`
reaches every continuation that holds at each state `DescRegRet` allows at the return address. -/
theorem descIe_runs {M : LinkModel} {th : ThreadTls} {l : Kraken.Label} {o slot : Int64}
    (hwf : th.Wf M.toLinkCore) (htp : s.tpidrEL0 = th.tp.toUInt64) (ho : M.tprel l = some o)
    (hk : Frame.CodeAt p k (descIe l))
    (hs : R.symbol? .gottprel l = some slot) {Rest : DataMem → Prop}
    (hm : s.dmem =⋆ Eq (o.toUInt64.At slot.toBitVec) ⋆ Rest)
    (h : ∀ t', DescRegRet M th l (p.toExecutable.addrOf (k + 4)) s t' → Step.Run R p post t') :
    Step.Run R p post ⟨s, p.toExecutable.addrOf k⟩ :=
  descIe_at hk hs hm (h _ (descRegRet_descEnd hwf htp ho))

end AArch64Asm.Link
