/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Frame.Proof.Enter

/-!
# Return-address signing: the authentication and the signing and return code

Milestone 21, step 21.8a. Over Kraken's PAuth model, for every PAC algorithm (`PACFunction`):

* **authentication gives a signable return address back** (`Pac.auth_lr`), at every
  `PAuthLevel`, for a disabled key too, and `retaa`'s `PAuth.branchAddr` keeps it
  (`Pac.branchAddr_signable`). A signable address is canonical (`Pac.Signable.canonical`);
* **a failed authentication's target is not canonical** (`Pac.failedAuth_not_canonical`, the
  value `autiasp` leaves for the `ret`; `Pac.failedTarget_not_canonical`, the target `retaa`
  branches to, after `PAuth.branchAddr`), at every level without a PAC Fail exception
  (`.PAuth`'s error code, `.PAuth2`'s and `.FPAC`'s XORed address of a combined return), with
  valid translation parameters (`Pac.ValidRanges`). So it is never a canonical address, a
  signable return address or a canonical stop `pc` (`Pac.failedTarget_ne`): a contract whose
  successful stops are at canonical addresses counts no failed authentication as a success.
  These rely on neither `pac_fail` nor `.FPACCombine`;
* **the signing and the return** (`sign_run`, `ret_run`): `paciasp` leaves `x30 = lr`; from the
  epilogue's end, with `sp = E`, `x30 = lr` and the entry's PAuth state, the return
  (`ret`, `autiasp; ret` or `retaa`) reaches `pc = ra`, `x30` then `ra` (`autiasp`) or still `lr`
  (`retaa`, which leaves it signed), and nothing else changed (`retState`);
* **the split states** of the return: from `BeforeAuth` (`x30 = lr`, `sp = E`, the entry's PAuth
  state), `autiasp` steps to `AfterAuth` (`x30 = ra`; `autiasp_step`) and `retaa` to `pc = ra`
  with `x30 = lr` (`retaa_step`);
* **the frame invariant does not read the entry's `x30`** (`frameInvS_signState`), so the
  prologue's contract from the signed state is the frame's from the entry.

Nothing here says a run is free of faults: Kraken stutters at an address with no directive, which
`Safe` does not reject (`docs/ASM-aarch64.md`, "Model assumption: a failed authentication").
-/

open Kraken (WellFormedLayout Layout)
open Kraken.AArch64
open VerifiedAsm

@[expose] public section

namespace AArch64Asm.Frame

namespace Pac

/-! ## Bits -/

theorem getLsbD_bitRange (hi lo i : Nat) :
    (PAuth.bitRange hi lo).getLsbD i = (decide (lo ≤ i) && decide (i ≤ hi) && decide (i < 64)) := by
  simp only [PAuth.bitRange, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_shiftLeft]
  rw [Bool.eq_iff_iff]; simp; omega

theorem getLsbD_field (tbi : Bool) (bottom i : Nat) :
    (PAuth.field tbi bottom).getLsbD i =
      ((!tbi && decide (56 ≤ i) && decide (i ≤ 63)) ||
        (decide (bottom ≤ i) && decide (i ≤ 54))) := by
  rw [Bool.eq_iff_iff]; cases tbi <;> simp [PAuth.field, getLsbD_bitRange] <;> omega

theorem getLsbD_copies (b : Bool) (i : Nat) :
    (PAuth.copies b).getLsbD i = (b && decide (i < 64)) := by
  cases b
  · simp [PAuth.copies]
  · simp only [PAuth.copies, ↓reduceIte, BitVec.getLsbD_allOnes, Bool.true_and]

theorem getLsbD_select (m a b : BitVec 64) (i : Nat) :
    (PAuth.select m a b).getLsbD i = if m.getLsbD i then a.getLsbD i else b.getLsbD i := by
  simp only [PAuth.select, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases h : i < 64
  · cases m.getLsbD i <;> simp [h]
  · simp [BitVec.getLsbD_of_ge _ i (by omega : 64 ≤ i)]

theorem getLsbD_extend (tbi : Bool) (bottom : Nat) (b : Bool) (ptr : BitVec 64) (i : Nat) :
    (PAuth.extend tbi bottom b ptr).getLsbD i =
      if bottom ≤ i ∧ i ≤ (if tbi then 55 else 63) then b && decide (i < 64)
      else ptr.getLsbD i := by
  rw [PAuth.extend, getLsbD_select, getLsbD_bitRange, getLsbD_copies]
  by_cases h : i < 64 <;> simp [h] <;> split <;> simp_all <;> omega

/-- **Canonical, bit by bit**: the extension bits of the range bit 55 selects are copies of bit
55. -/
theorem canonical_iff (pa : PAuth) (x : BitVec 64) :
    pa.Canonical x ↔ (pa.range (x.getLsbD 55)).bottomPACBit ≤ 56 ∧
      ∀ i, (pa.range (x.getLsbD 55)).bottomPACBit ≤ i →
        i ≤ (if (pa.range (x.getLsbD 55)).tbi then 55 else 63) → x.getLsbD i = x.getLsbD 55 := by
  unfold PAuth.Canonical
  generalize pa.range (x.getLsbD 55) = r
  constructor
  · rintro ⟨hb, he⟩
    refine ⟨hb, fun i h1 h2 => ?_⟩
    have := congrArg (·.getLsbD i) he
    simp only [getLsbD_extend, h1, h2, and_self, ↓reduceIte] at this
    have : i < 64 := by split at h2 <;> omega
    simp_all
  · rintro ⟨hb, he⟩
    refine ⟨hb, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
    rw [getLsbD_extend]
    by_cases hm : r.bottomPACBit ≤ i ∧ i ≤ (if r.tbi then 55 else 63)
    · rw [ite_eq_left hm, he i hm.1 hm.2]; simp [hi]
    · rw [ite_eq_right hm]

/-! ## Signable return addresses -/

/-- The bits a signable address has clear: bit 55, the top byte, and the lower range's PAC
field. -/
theorem Signable.getLsbD {pa : PAuth} {ra : Int64} (h : Signable (some pa) ra) {i : Nat}
    (hi : 55 ≤ i ∨ (pa.lower.bottomPACBit ≤ i ∧ i ≤ 54) ∨
      (pa.lower.tbi = false ∧ 56 ≤ i)) :
    ra.toBitVec.getLsbD i = false := by
  have := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, getLsbD_field, getLsbD_bitRange] at this
  by_cases h64 : i < 64
  · revert this; cases ra.toBitVec.getLsbD i <;> simp <;> cases pa.lower.tbi <;> simp <;> omega
  · exact BitVec.getLsbD_of_ge _ i (by omega)

/-- **A signable address is canonical**, with valid translation parameters. -/
theorem Signable.canonical {pa : PAuth} {ra : Int64} (hv : ValidRanges (some pa))
    (h : Signable (some pa) ra) : pa.Canonical ra.toBitVec := by
  have h55 : ra.toBitVec.getLsbD 55 = false := h.getLsbD (.inl (Nat.le_refl _))
  rw [canonical_iff, h55]
  simp only [PAuth.range, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by have := hv.1; omega, fun i h1 h2 => ?_⟩
  refine h.getLsbD ?_
  by_cases h54 : i ≤ 54
  · exact .inr (.inl ⟨h1, h54⟩)
  · exact .inl (by omega)

/-- **`retaa`'s `PAuth.branchAddr` keeps a signable address**: it clears the top byte of a
lower-range address under TBI, and a signable address has it clear. -/
theorem branchAddr_signable {pa : PAuth} {ra : Int64} (h : Signable (some pa) ra) :
    pa.branchAddr ra.toBitVec = ra.toBitVec := by
  have h55 : ra.toBitVec.getLsbD 55 = false := h.getLsbD (.inl (Nat.le_refl _))
  unfold PAuth.branchAddr
  rw [h55]
  split
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_select, getLsbD_bitRange, getLsbD_copies, Bool.false_and]
    by_cases h56 : 56 ≤ i
    · have hx := h.getLsbD (i := i) (.inl (by omega))
      simp only [BitVec.getLsbD_eq_getElem hi] at hx
      simp [h56, hi, hx]
    · simp [h56]
  · rfl

/-- `.PAuth`'s error code: bits `lo + 1 : lo` of the result are `!k : k`. -/
theorem errorCode_bits (k : Bool) (lo : Nat) (hlo : lo + 1 < 64) (x : BitVec 64) :
    (PAuth.select (PAuth.bitRange (lo + 1) lo)
        (PAuth.copies k ^^^ PAuth.bitRange (lo + 1) (lo + 1)) x).getLsbD lo = k ∧
      (PAuth.select (PAuth.bitRange (lo + 1) lo)
        (PAuth.copies k ^^^ PAuth.bitRange (lo + 1) (lo + 1)) x).getLsbD (lo + 1) = !k := by
  simp only [getLsbD_select, getLsbD_bitRange, BitVec.getLsbD_xor, getLsbD_copies]
  constructor <;> simp [hlo, show lo < 64 by omega, show ¬lo + 1 ≤ lo by omega]

variable [PACFunction]

/-- `Pac.lr` with FEAT_PAuth is `PAuth.sign`. -/
theorem lr_some (pa : PAuth) (key : PACKey) (ra : Int64) (E : BitVec 64) :
    (lr (some pa) key ra E).toBitVec = pa.sign key ra.toBitVec E := by
  simp [lr]

/-- **Authentication gives the return address back**: authenticating its signature with the
same key and modifier, combined (`retaa`) or not (`autiasp`), at every `PAuthLevel` and for a
disabled key (which signs and authenticates nothing). -/
theorem auth_lr {pa : PAuth} {ra : Int64} (hv : ValidRanges (some pa))
    (h : Signable (some pa) ra) (key : PACKey) (combined : Bool) (E : BitVec 64) :
    pa.auth key combined (lr (some pa) key ra E).toBitVec E = some ra.toBitVec := by
  rw [lr_some]
  exact PAuth.auth_sign pa key combined (h.canonical hv)

/-! ## Failed authentication -/

/-- **The authentication of `ptr` fails** (`Auth` of the Arm ARM, for an enabled key `key` and
`modifier`): with FEAT_PAuth, the PAC field differs from the PAC of the address it restores;
with FEAT_PAuth2 (`.PAuth2`, `.FPAC`, `.FPACCombine`), XORing the PAC out leaves extension bits
that are not copies of bit 55. -/
def AuthFails (pa : PAuth) (key : PACKey) (ptr modifier : BitVec 64) : Prop :=
  let tbi := (pa.range (ptr.getLsbD 55)).tbi
  let bottom := (pa.range (ptr.getLsbD 55)).bottomPACBit
  let original := PAuth.extend tbi bottom (ptr.getLsbD 55) ptr
  let pac := computePAC original modifier (pa.key key)
  pa.enabled key = true ∧
  if pa.level.pauth2 then
    let result := ptr ^^^ (pac &&& PAuth.field tbi bottom)
    PAuth.extend tbi bottom (result.getLsbD 55) result ≠ result
  else pac &&& PAuth.field tbi bottom ≠ ptr &&& PAuth.field tbi bottom

/-- **A failed authentication's result is not canonical**, with valid translation parameters,
whenever it is a value (no PAC Fail exception): `.PAuth`'s error code, two differing bits among
the extension bits, and FEAT_PAuth2's XORed address. This is the value `autiasp` leaves in `x30`
for the `ret` after it. -/
theorem failedAuth_not_canonical {pa : PAuth} {key : PACKey} {combined : Bool}
    {ptr modifier a : BitVec 64} (hv : ValidRanges (some pa)) (hf : AuthFails pa key ptr modifier)
    (ha : pa.auth key combined ptr modifier = some a) : ¬pa.Canonical a := by
  obtain ⟨hen, hf⟩ := hf
  simp only [PAuth.auth, hen, ↓reduceIte, PAuth.authenticate] at ha
  generalize hb : ptr.getLsbD 55 = b at hf ha
  have hbot : (pa.range b).bottomPACBit ≤ 52 := by
    cases b
    · simpa [PAuth.range] using hv.1
    · simpa [PAuth.range] using hv.2
  generalize hr : pa.range b = r at hf ha hbot
  generalize computePAC (PAuth.extend r.tbi r.bottomPACBit b ptr) modifier (pa.key key) = pac
    at hf ha
  rw [canonical_iff]
  rintro ⟨-, hc⟩
  split at hf
  · -- FEAT_PAuth2: the result is the XORed address.
    rename_i h2
    simp only [h2, ↓reduceIte] at ha
    split at ha
    · cases ha
    · injection ha with ha
      subst ha
      have h55 : (ptr ^^^ (pac &&& PAuth.field r.tbi r.bottomPACBit)).getLsbD 55 = b := by
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_field, hb]; simp
      rw [h55, hr] at hc
      apply hf
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [getLsbD_extend, h55]
      by_cases hm : r.bottomPACBit ≤ i ∧ i ≤ (if r.tbi then 55 else 63)
      · rw [ite_eq_left hm, hc i hm.1 hm.2]; simp [hi]
      · rw [ite_eq_right hm]
  · -- FEAT_PAuth: the error code, in bits 54:53 with TBI and 62:61 without.
    rename_i h2
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at ha
    rw [ite_eq_right (by simpa using hf)] at ha
    injection ha with ha
    have h55 : a.getLsbD 55 = b := by
      rw [← ha, getLsbD_select, getLsbD_extend, getLsbD_bitRange]
      cases r.tbi <;> simp <;> intro <;> omega
    rw [h55, hr] at hc
    subst ha
    have e1 := hc (if r.tbi then 53 else 61) (by cases r.tbi <;> simp <;> omega)
      (by cases r.tbi <;> simp)
    have e2 := hc ((if r.tbi then 53 else 61) + 1) (by cases r.tbi <;> simp <;> omega)
      (by cases r.tbi <;> simp)
    rw [(errorCode_bits _ _ (by cases r.tbi <;> simp) _).1] at e1
    rw [(errorCode_bits _ _ (by cases r.tbi <;> simp) _).2, e1] at e2
    simp at e2

/-- **The target of a failed `retaa` is not canonical** (after `PAuth.branchAddr`), with valid
translation parameters, whenever there is one (no PAC Fail exception: `.PAuth`, `.PAuth2` and
`.FPAC`): `branchAddr` rewrites only the top byte, and only under TBI, which is outside the
extension bits then. -/
theorem failedTarget_not_canonical {pa : PAuth} {key : PACKey} {combined : Bool}
    {ptr modifier a : BitVec 64} (hv : ValidRanges (some pa)) (hf : AuthFails pa key ptr modifier)
    (ha : pa.auth key combined ptr modifier = some a) : ¬pa.Canonical (pa.branchAddr a) := by
  have hn := failedAuth_not_canonical hv hf ha
  intro hc
  apply hn
  unfold PAuth.branchAddr at hc
  split at hc
  · rename_i htbi
    have h55 : (PAuth.select (PAuth.bitRange 63 56) (PAuth.copies (a.getLsbD 55)) a).getLsbD 55 =
        a.getLsbD 55 := by
      rw [getLsbD_select, getLsbD_bitRange]; simp
    rw [canonical_iff, h55, htbi] at hc
    rw [canonical_iff, htbi]
    simp only [↓reduceIte] at hc ⊢
    refine ⟨hc.1, fun i h1 h2 => ?_⟩
    have := hc.2 i h1 h2
    rwa [getLsbD_select, getLsbD_bitRange, ite_eq_right (by simp; omega)] at this
  · exact hc

/-- **A failed authentication never reaches a canonical address**: neither the value `autiasp`
leaves (`autiasp; ret`) nor `retaa`'s target equals a canonical `x` (a signable return address,
`Signable.canonical`, or a stop `pc` at a canonical address). -/
theorem failedTarget_ne {pa : PAuth} {key : PACKey} {combined : Bool}
    {ptr modifier a x : BitVec 64} (hv : ValidRanges (some pa)) (hf : AuthFails pa key ptr modifier)
    (ha : pa.auth key combined ptr modifier = some a) (hx : pa.Canonical x) :
    a ≠ x ∧ pa.branchAddr a ≠ x :=
  ⟨fun h => failedAuth_not_canonical hv hf ha (h ▸ hx),
    fun h => failedTarget_not_canonical hv hf ha (h ▸ hx)⟩

/-! ## The signing and the return, step by step -/

section Steps

variable {L : Kraken.Labels} {R : SymbolResolver} {s : MachineData}
  {q : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
  {P : MachineState → Prop}

omit [PACFunction] in
theorem x30_bits (regs : Reg64s) : regs.getRegOrZr (xz .X30) = regs.X30.toBitVec := by
  simp only [xz, getRegOrZr_low_reg, RegWidth.bits, BitVec.setWidth_eq]; rfl

omit [PACFunction] in
theorem x30_bits' (regs : Reg64s) : regs.getRegOrZr RegOrZr.X30 = regs.X30.toBitVec :=
  x30_bits regs

omit [PACFunction] in
theorem sp_bits (regs : Reg64s) : regs.getRegOrSp (.low .SP .W64) = regs.SP.toBitVec := by
  simp only [getRegOrSp_low_sp, RegWidth.bits, BitVec.setWidth_eq]

/-- `paciasp` with FEAT_PAuth: `x30` signed with key A and `sp`. -/
theorem interp_paciasp {pa : PAuth} (hp : s.pauth = some pa) :
    (@Directive.interp L _ R paciaspInstr s q next jmp).All P =
      (next { s with
        regs := (s.regs.setXReg .X30 (pa.sign .A s.regs.X30.toBitVec s.regs.SP.toBitVec)) }).All
          P := by
  simp only [paciaspInstr, Emit.ins, Directive.interp, Instr.interp, Operation.interp,
    Kraken.Effects.All, hp, MachineData.setRegOrZr, setRegOrZr_low_reg, x30_bits', sp_bits,
    BitVec.setWidth_eq]

/-- `paciasp` without FEAT_PAuth: a `nop`. -/
theorem interp_paciasp_none (hp : s.pauth = none) :
    (@Directive.interp L _ R paciaspInstr s q next jmp).All P = (next s).All P := by
  simp only [paciaspInstr, Emit.ins, Directive.interp, Instr.interp, Operation.interp,
    Kraken.Effects.All, hp]

/-- `autiasp` with FEAT_PAuth, authenticating to `v`: `x30 = v`. -/
theorem interp_autiasp {pa : PAuth} {v : BitVec 64} (hp : s.pauth = some pa)
    (ha : pa.auth .A false s.regs.X30.toBitVec s.regs.SP.toBitVec = some v) :
    (@Directive.interp L _ R autiaspInstr s q next jmp).All P =
      (next { s with regs := s.regs.setXReg .X30 v }).All P := by
  simp only [autiaspInstr, Emit.ins, Directive.interp, Instr.interp, Operation.interp,
    Kraken.Effects.All, hp, MachineData.setRegOrZr, setRegOrZr_low_reg, x30_bits', sp_bits,
    BitVec.setWidth_eq, ha]

/-- `autiasp` without FEAT_PAuth: a `nop`. -/
theorem interp_autiasp_none (hp : s.pauth = none) :
    (@Directive.interp L _ R autiaspInstr s q next jmp).All P = (next s).All P := by
  simp only [autiaspInstr, Emit.ins, Directive.interp, Instr.interp, Operation.interp,
    Kraken.Effects.All, hp]

/-- `retaa` with FEAT_PAuth, authenticating to `v`: a branch to `PAuth.branchAddr v`, changing
nothing (`x30` keeps the signed value). -/
theorem interp_retaa {pa : PAuth} {v : BitVec 64} (hp : s.pauth = some pa)
    (ha : pa.auth .A true s.regs.X30.toBitVec s.regs.SP.toBitVec = some v) :
    (@Directive.interp L _ R retaaInstr s q next jmp).All P =
      (jmp (Int64.ofBitVec (pa.branchAddr v)) s).All P := by
  simp only [retaaInstr, Emit.ins, Directive.interp, Instr.interp, Operation.interp,
    Kraken.Effects.All, hp, x30_bits', sp_bits, ha, ofInt_signed]

end Steps

end Pac

/-! ## `ret` -/

/-- `ret` branches to `x30`. -/
theorem interp_ret [PACFunction] {L : Kraken.Labels} {R : SymbolResolver} {s : MachineData}
    {q : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    {P : MachineState → Prop} :
    (@Directive.interp L _ R (.instr ⟨.W64, .RET (xz .X30)⟩) s q next jmp).All P =
      (jmp (Int64.ofBitVec (s.regs.getRegOrZr (xz .X30))) s).All P := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All, ofInt_signed]

/-- **The `ret` at index `k`** of a unit linked against any resolver: an aligned step to
`x30`, changing nothing else. -/
theorem ret_step [PACFunction] (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    (hk : W[k]? = some retInstr) {s : MachineData} (ha : SpAligned s) {post : MachineState → Prop}
    (h : post ⟨s, Int64.ofBitVec (s.regs.getRegOrZr (xz .X30))⟩) :
    Eventually (alignedStep R W.toExecutable) post ⟨s, W.toExecutable.addrOf k⟩ :=
  .step _ (· = ⟨s, Int64.ofBitVec (s.regs.getRegOrZr (xz .X30))⟩)
    ⟨ha, by rw [Step.step1_at R hk]; exact (interp_ret (P := (· = _))).symm ▸ rfl⟩
    (fun _ h' => h' ▸ .done _ h)

/-! ## The signing and the return, run -/

namespace Pac

variable [PACFunction]

omit [PACFunction] in
theorem setXReg_x30_self {regs : Reg64s} {v : BitVec 64} (h : regs.X30.toBitVec = v) :
    regs.setXReg .X30 v = regs := by
  subst h
  simp only [Reg64s.setXReg, UInt64.ofBitVec_toBitVec]

/-- **The state after the signing**, entered in `t` with return address `ra`: `x30` the
link-register value (`FrameConfig.lr`), nothing else changed. -/
def signState (cfg : FrameConfig) (ra : Int64) (t : MachineData) : MachineData :=
  { t with regs := t.regs.setXReg .X30 (cfg.lr t.pauth ra t.regs.SP.toBitVec).toBitVec }

/-- **The state after the return**, from `u` with return address `ra`: `x30 = ra` after
`autiasp`, nothing changed otherwise (`ret`; `retaa`, which leaves `x30` signed). -/
def retState (cfg : FrameConfig) (ra : Int64) (u : MachineData) : MachineData :=
  if cfg.pacRet = some .adjacent then { u with regs := u.regs.setXReg .X30 ra.toBitVec } else u

theorem lr_none (cfg : FrameConfig) (ra : Int64) (E : BitVec 64) :
    cfg.lr none ra E = ra := by
  unfold FrameConfig.lr lr; split <;> rfl

theorem lr_noPac {cfg : FrameConfig} (h : cfg.pacRet = none) (pauth : Option PAuth) (ra : Int64)
    (E : BitVec 64) : cfg.lr pauth ra E = ra := by
  simp [FrameConfig.lr, h]

/-- **The signing** (`signProg`, `paciasp` with `pacRet`) at index `k`, from an aligned state
with `x30 = ra`: an aligned step to its end in `signState`. -/
theorem sign_run {R : SymbolResolver} {p : Kraken.AArch64.Program} [WellFormedLayout p] {k : Nat}
    {cfg : FrameConfig} {s : MachineData} {ra : Int64} {post : MachineState → Prop}
    (hc : CodeAt p k (signProg cfg.pacRet)) (ha : SpAligned s)
    (h30 : s.regs.X30.toBitVec = ra.toBitVec)
    (h : ARun R p post
      ⟨signState cfg ra s, p.toExecutable.addrOf (k + (signProg cfg.pacRet).length)⟩) :
    ARun R p post ⟨s, p.toExecutable.addrOf k⟩ := by
  unfold signState at h
  cases hp : cfg.pacRet with
  | none =>
    rw [lr_noPac hp, setXReg_x30_self h30] at h
    simpa [hp, signProg] using h
  | some x =>
    rw [hp] at hc h
    have hk : p[k]? = some paciaspInstr := (CodeAt.cons.1 hc).1
    cases hpa : s.pauth with
    | none =>
      have e : cfg.lr s.pauth ra s.regs.SP.toBitVec = ra := by rw [hpa, lr_none]
      rw [e, setXReg_x30_self h30] at h
      exact alignedStep_at hk ha (fun _ _ _ => interp_paciasp_none hpa)
        (by simpa [signProg] using h)
    | some pa =>
      refine alignedStep_at hk ha (fun _ _ _ => interp_paciasp hpa) ?_
      simpa [FrameConfig.lr, lr, h30, hp, hpa, signProg] using h

/-- **The return** (`retProg`) at index `k`, from an aligned state `u` with `x30` the
link-register value of `ra` for `u`'s `sp` and PAuth state, under `PacReady`: an aligned run to
`pc = ra` in `retState`. Authentication succeeds (`auth_lr`), and `retaa`'s target is `ra`
(`branchAddr_signable`). -/
theorem ret_run (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    {cfg : FrameConfig} {u : MachineData} {ra : Int64} {post : MachineState → Prop}
    (hc : CodeAt W k (retProg cfg.pacRet)) (ha : SpAligned u)
    (h30 : u.regs.X30.toBitVec = (cfg.lr u.pauth ra u.regs.SP.toBitVec).toBitVec)
    (hr : PacReady cfg u ra) (h : post ⟨retState cfg ra u, ra⟩) :
    Eventually (alignedStep R W.toExecutable) post ⟨u, W.toExecutable.addrOf k⟩ := by
  cases hp : cfg.pacRet with
  | none =>
    rw [hp] at hc
    rw [lr_noPac hp] at h30
    have hk : W[k]? = some retInstr := (CodeAt.cons.1 hc).1
    refine ret_step R hk ha ?_
    have : Int64.ofBitVec (u.regs.getRegOrZr (xz .X30)) = ra := by
      rw [x30_bits, h30]; rfl
    rw [this]
    simpa [retState, hp] using h
  | some x =>
    obtain ⟨hv, hs, hcomb⟩ := hr (by simp [hp])
    cases x with
    | adjacent =>
      rw [hp] at hc
      have hk₁ : W[k]? = some autiaspInstr := (CodeAt.cons.1 hc).1
      have hk₂ : W[k + 1]? = some retInstr := (CodeAt.cons.1 (CodeAt.cons.1 hc).2).1
      simp only [retState, hp, ↓reduceIte] at h
      cases hpa : u.pauth with
      | none =>
        rw [hpa, lr_none] at h30
        rw [setXReg_x30_self h30] at h
        refine alignedStep_at hk₁ ha (fun _ _ _ => interp_autiasp_none hpa) ?_
        refine ret_step R hk₂ ha ?_
        have : Int64.ofBitVec (u.regs.getRegOrZr (xz .X30)) = ra := by
          rw [x30_bits, h30]; rfl
        rw [this]; exact h
      | some pa =>
        rw [hpa] at h30 hv hs
        have hauth :
            pa.auth .A false u.regs.X30.toBitVec u.regs.SP.toBitVec = some ra.toBitVec := by
          rw [h30]
          simpa [FrameConfig.lr, hp] using auth_lr hv hs .A false u.regs.SP.toBitVec
        refine alignedStep_at hk₁ ha (fun _ _ _ => interp_autiasp hpa hauth) ?_
        refine ret_step R hk₂
          (show SpAligned { u with regs := u.regs.setXReg .X30 ra.toBitVec } from ha) ?_
        have : Int64.ofBitVec ((u.regs.setXReg .X30 ra.toBitVec).getRegOrZr (xz .X30)) = ra := by
          rw [x30_bits]; simp only [Reg64s.setXReg, UInt64.toBitVec_ofBitVec]; rfl
        rw [this]; exact h
    | combined =>
      rw [hp] at hc
      have hk : W[k]? = some retaaInstr := (CodeAt.cons.1 hc).1
      simp only [retState, hp] at h
      obtain ⟨pa, hpa⟩ := Option.isSome_iff_exists.1 (hcomb hp)
      rw [hpa] at h30 hv hs
      have hauth : pa.auth .A true u.regs.X30.toBitVec u.regs.SP.toBitVec = some ra.toBitVec := by
        rw [h30]
        simpa [FrameConfig.lr, hp] using auth_lr hv hs .A true u.regs.SP.toBitVec
      refine .step _ (· = ⟨u, ra⟩) ⟨ha, ?_⟩ (fun _ h' => h' ▸ .done _ h)
      rw [Step.step1_at R hk]
      refine Eq.mpr (interp_retaa (L := W.toExecutable.labels) (R := R) (q := Step.range W k)
        (next := fun s' => .done ⟨s', W.toExecutable.addrOf (k + 1)⟩)
        (jmp := fun a s' => .done ⟨s', a⟩) (P := (· = ⟨u, ra⟩)) hpa hauth) ?_
      rw [branchAddr_signable hs]
      rfl

/-! ## The entry state after the signing -/

section SignState

variable {cfg : FrameConfig} {ra : Int64} {t : MachineData}

theorem signState_getXReg {r : XReg} (h : r ≠ .X30) :
    (signState cfg ra t).regs.getXReg r = t.regs.getXReg r :=
  getXReg_setXReg_ne _ _ h

@[simp] theorem signState_sp : (signState cfg ra t).regs.SP = t.regs.SP := SP_setXReg _ _ _

@[simp] theorem signState_pauth : (signState cfg ra t).pauth = t.pauth := rfl

@[simp] theorem signState_dmem : (signState cfg ra t).dmem = t.dmem := rfl

theorem signState_x30 :
    (signState cfg ra t).regs.X30.toBitVec = (cfg.lr t.pauth ra t.regs.SP.toBitVec).toBitVec := by
  simp only [signState, Reg64s.setXReg, UInt64.toBitVec_ofBitVec]

omit [PACFunction] in
theorem argRegs_getD_ne (n : Nat) : Geometry.argRegs.getD n .X7 ≠ .X30 := by
  have hall : ∀ r ∈ Geometry.argRegs, r ≠ .X30 := by decide
  rw [List.getD_eq_getElem?_getD]
  cases h : Geometry.argRegs[n]? with
  | none => decide
  | some r => exact hall r (List.mem_of_getElem? h)

theorem gpArea_signState (g : Geometry) : g.GpArea (signState cfg ra t) = g.GpArea t := by
  unfold Geometry.GpArea
  congr 1
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  simp only [signState_sp]
  rw [signState_getXReg (argRegs_getD_ne _)]

omit [PACFunction] in
theorem calleeSaved_ne_x30 (r : CalleeSaved) : r.xreg ≠ .X30 := by cases r <;> decide

theorem saveArea_signState (g : Geometry) : g.SaveArea (signState cfg ra t) = g.SaveArea t := by
  unfold Geometry.SaveArea
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [signState_sp]
  rw [signState_getXReg (calleeSaved_ne_x30 _)]

/-- **The frame invariant does not read the entry's `x30`**: the same for the entry state and
the state after the signing. -/
theorem frameInvS_signState {cfg' : FrameConfig} {e : Nat} {S Rm : Mem 64 → Prop} {ra' : Int64}
    {s : MachineData} :
    FrameInvS cfg' e S Rm ra' (signState cfg ra t) s ↔ FrameInvS cfg' e S Rm ra' t s := by
  unfold FrameInvS FrameParts
  simp only [signState_sp, gpArea_signState, saveArea_signState,
    signState_getXReg (calleeSaved_ne_x30 _)]
  rfl

theorem frameInv_signState {cfg' : FrameConfig} {e : Nat} {Rm : Mem 64 → Prop} {ra' : Int64}
    {s : MachineData} :
    FrameInv cfg' e Rm ra' (signState cfg ra t) s ↔ FrameInv cfg' e Rm ra' t s := by
  unfold FrameInv
  simp only [signState_sp]
  exact frameInvS_signState

theorem sameArgs_signState {s : MachineData} : SameArgs (signState cfg ra t) s ↔ SameArgs t s :=
  Iff.rfl

theorem stackNeed_signState {cfg' : FrameConfig} {e : Nat} :
    stackNeed cfg' e (signState cfg ra t) = stackNeed cfg' e t := by
  simp [stackNeed]

/-- **The entry, signed**: `AAPCS64.Call` for `ra` at the entry is `AAPCS64.Call` for the
link-register value after the signing. -/
theorem call_signState {d : Nat} {Rm : Mem 64 → Prop} (h : AAPCS64.Call d Rm ra t) :
    AAPCS64.Call d Rm (cfg.lr t.pauth ra t.regs.SP.toBitVec) (signState cfg ra t) := by
  obtain ⟨ha, -, hm⟩ := h
  refine ⟨?_, signState_x30, ?_⟩
  · show (signState cfg ra t).regs.SP.toBitVec.toNat % 16 = 0
    rw [signState_sp]; exact ha
  · rw [signState_dmem, signState_sp]; exact hm

end SignState

/-! ## The state after the return -/

section RetState

variable {cfg : FrameConfig} {ra : Int64} {u : MachineData}

omit [PACFunction] in
/-- The return changes only what `retFrag` clobbers (`x30`, by `autiasp`). -/
theorem retState_agree : (retFrag cfg.pacRet).clobbers.Agree u (retState cfg ra u) := by
  unfold retState retFrag
  split
  · exact (Clobbers.Agree.refl _ u).setXReg (by simp) _
  · exact Clobbers.Agree.refl _ u

omit [PACFunction] in
theorem retState_memory : memory (retState cfg ra u) = memory u := by
  unfold retState; split <;> rfl

omit [PACFunction] in
@[simp] theorem retState_sp : (retState cfg ra u).regs.SP = u.regs.SP := by
  unfold retState; split
  · exact SP_setXReg _ _ _
  · rfl

omit [PACFunction] in
@[simp] theorem retState_pauth : (retState cfg ra u).pauth = u.pauth := by
  unfold retState; split <;> rfl

omit [PACFunction] in
@[simp] theorem retState_dmem : (retState cfg ra u).dmem = u.dmem := by
  unfold retState; split <;> rfl

omit [PACFunction] in
theorem savedRegs_retState {t : MachineData} (h : AAPCS64.SavedRegs t u) :
    AAPCS64.SavedRegs t (retState cfg ra u) := by
  unfold retState; split
  · exact h
  · exact h

end RetState

omit [PACFunction] in
/-- `PacReady` reads only the PAuth state. -/
theorem PacReady.congr {cfg : FrameConfig} {t u : MachineData} {ra : Int64}
    (h : PacReady cfg t ra) (hk : KeysKept cfg t u) : PacReady cfg u ra := fun hs => by
  rw [hk hs]; exact h hs

/-- The link-register value is the same for states with the same `sp` and, with `pacRet`, the
same PAuth state. -/
theorem lr_congr {cfg : FrameConfig} {t u : MachineData} {ra : Int64} (hk : KeysKept cfg t u)
    (hsp : u.regs.SP = t.regs.SP) :
    cfg.lr u.pauth ra u.regs.SP.toBitVec = cfg.lr t.pauth ra t.regs.SP.toBitVec := by
  unfold FrameConfig.lr
  split
  · rename_i hs; rw [hk hs, hsp]
  · rfl

/-! ## The split states of the return -/

section Split

variable {cfg : FrameConfig} {e : Nat} {Rm : Mem 64 → Prop} {ra : Int64} {t u : MachineData}

/-- **`autiasp` from `BeforeAuth`**, at index `k` of a unit linked against any resolver, under
`PacReady`: an aligned step to the next instruction in `AfterAuth`, `x30 = ra` and nothing else
changed. -/
theorem autiasp_step (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    (hk : W[k]? = some autiaspInstr) (hpac : cfg.pacRet.isSome) (h : BeforeAuth cfg e Rm ra t u)
    (hr : PacReady cfg t ra) (ha : SpAligned u) :
    alignedStep R W.toExecutable ⟨u, W.toExecutable.addrOf k⟩ fun st =>
      st.pc = W.toExecutable.addrOf (k + 1) ∧ AfterAuth cfg e Rm ra t st.data ∧
        st.data = { u with regs := u.regs.setXReg .X30 ra.toBitVec } := by
  obtain ⟨⟨hsp, hsaved, h30, hm⟩, hkeys⟩ := h
  obtain ⟨hv, hs, -⟩ := hr hpac
  have hsp' : u.regs.SP = t.regs.SP := UInt64.toBitVec_inj.1 hsp
  have hpa : u.pauth = t.pauth := hkeys hpac
  have hpost : ∀ u', u' = { u with regs := u.regs.setXReg .X30 ra.toBitVec } →
      AfterAuth cfg e Rm ra t u' := by
    rintro _ rfl
    refine ⟨⟨by rw [SP_setXReg]; exact hsp, hsaved, ?_, hm⟩, fun h => hkeys h⟩
    simp only [Reg64s.setXReg, UInt64.toBitVec_ofBitVec]
  refine ⟨ha, ?_⟩
  rw [Step.step1_at R hk]
  cases hpt : t.pauth with
  | none =>
    have e30 : u.regs.X30.toBitVec = ra.toBitVec := by
      rw [h30, hpt]; simp [FrameConfig.lr, lr]
    refine Eq.mpr (interp_autiasp_none (L := W.toExecutable.labels) (R := R) (q := Step.range W k)
      (next := fun s' => .done ⟨s', W.toExecutable.addrOf (k + 1)⟩)
      (jmp := fun a s' => .done ⟨s', a⟩) (P := _) (hpa.trans hpt)) ?_
    refine ⟨rfl, ?_, (congrArg (fun r => { u with regs := r }) (setXReg_x30_self e30)).symm⟩
    exact hpost _ (congrArg (fun r => { u with regs := r }) (setXReg_x30_self e30)).symm
  | some pa =>
    rw [hpt] at hv hs
    have hauth : pa.auth .A false u.regs.X30.toBitVec u.regs.SP.toBitVec = some ra.toBitVec := by
      rw [h30, hsp', hpt]
      simpa [FrameConfig.lr, hpac] using auth_lr hv hs .A false t.regs.SP.toBitVec
    refine Eq.mpr (interp_autiasp (L := W.toExecutable.labels) (R := R) (q := Step.range W k)
      (next := fun s' => .done ⟨s', W.toExecutable.addrOf (k + 1)⟩)
      (jmp := fun a s' => .done ⟨s', a⟩) (P := _) (hpa.trans hpt) hauth) ?_
    exact ⟨rfl, hpost _ rfl, rfl⟩

/-- **`retaa` from `BeforeAuth`**, at index `k`, under `PacReady`: an aligned step to `pc = ra`,
the state unchanged, so `x30` still the signed `lr`. -/
theorem retaa_step (R : SymbolResolver) {W : Code} [WellFormedLayout W] {k : Nat}
    (hk : W[k]? = some retaaInstr) (hc : cfg.pacRet = some .combined)
    (h : BeforeAuth cfg e Rm ra t u) (hr : PacReady cfg t ra) (ha : SpAligned u) :
    alignedStep R W.toExecutable ⟨u, W.toExecutable.addrOf k⟩ fun st =>
      st.pc = ra ∧ st.data = u ∧
        st.data.regs.X30.toBitVec = (cfg.lr t.pauth ra t.regs.SP.toBitVec).toBitVec := by
  obtain ⟨⟨hsp, -, h30, -⟩, hkeys⟩ := h
  have hpac : cfg.pacRet.isSome := by simp [hc]
  obtain ⟨hv, hs, hcomb⟩ := hr hpac
  have hsp' : u.regs.SP = t.regs.SP := UInt64.toBitVec_inj.1 hsp
  obtain ⟨pa, hpt⟩ := Option.isSome_iff_exists.1 (hcomb hc)
  rw [hpt] at hv hs
  have hauth : pa.auth .A true u.regs.X30.toBitVec u.regs.SP.toBitVec = some ra.toBitVec := by
    rw [h30, hsp', hpt]
    simpa [FrameConfig.lr, hpac] using auth_lr hv hs .A true t.regs.SP.toBitVec
  refine ⟨ha, ?_⟩
  rw [Step.step1_at R hk]
  refine Eq.mpr (interp_retaa (L := W.toExecutable.labels) (R := R) (q := Step.range W k)
    (next := fun s' => .done ⟨s', W.toExecutable.addrOf (k + 1)⟩)
    (jmp := fun a s' => .done ⟨s', a⟩) (P := _) ((hkeys hpac).trans hpt) hauth) ?_
  rw [branchAddr_signable hs]
  exact ⟨rfl, rfl, h30⟩

end Split

end Pac

end AArch64Asm.Frame
