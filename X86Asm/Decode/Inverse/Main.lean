/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Decode.Inverse.Mov
public import X86Asm.Decode.Inverse.Mov2
public import X86Asm.Decode.Inverse.Group
public import X86Asm.Decode.Inverse.Branch
public import X86Asm.Decode.Inverse.Bmi2
public import X86Asm.Decode.Inverse.Fma
public import X86Asm.Check

/-!
# The inverse theorem

For every instruction `encode` accepts, and every layout under which its fragment resolves,
decoding the resolved bytes gives back `normalise` of the instruction, and the decoded length is
the length of the bytes: `encode_resolve_decode`. The per-form halves are in the other
`Inverse` files; `encodeBody_inverse` puts them together.
-/

@[expose] public section

namespace X86Asm.Decode

open X86Asm.Encode

theorem mov_rm_r_wide {mv : Bool} {w aw : Width} {lk rp nt : Bool} {dst : Arg Value} {s : RegW}
    (hx : ∀ m, dst = Arg.mem m → False) :
    false = NormInstr.usesMoffs mv ⟨.mov, w, aw, lk, rp, nt, [dst, .reg s]⟩ := by
  cases dst with
  | mem m => exact (hx m rfl).elim
  | _ => rfl

/-- The per-form halves together: everything `encodeBody` accepts (after `encodeChecks`) decodes
back, with its symbolic fields in suitable relocated fields. -/
theorem encodeBody_inverse {bs : BranchSize} {mv : Bool} {n : NormInstr Value} {e : Encoding}
    (hc : Checked n) (h : encodeBody bs n mv = .ok e) : Inverse (n.usesMoffs mv) n e := by
  obtain ⟨mnem, size, addr, lock, rep, nt, args⟩ := n
  have h0 := h
  unfold encodeBody at h
  split at h
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_alu_rm_r _ _ _ _ _ _ _ _ _ _ _ hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_alu_r_m hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_alu_imm hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_test_rm_r hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_test_rm_i hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_mov_r_m hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_mov_m_r hc h0
  next hx heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact mov_rm_r_wide hx ▸ inv_mov_rm_r hc hx h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_mov_r_i hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_mov_m_i hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_movsx hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_movzx hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_lea hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_xchg hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_xadd hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_cmpxchg hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_cmpxchg16b hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_unary hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_inc hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_dec hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_imul2 hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_imul3 hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_shift_cl hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_shift_imm hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_shld hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_shrd hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_bt_r hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_bt_i hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_scan hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_bswap hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_cmov hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_set hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_jcc hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_jmp_rel hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_call_rel hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_jrcxz hc h0
  next hx heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_jmp_ind hc hx h0
  next hx heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_call_ind hc hx h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_ret hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_leave hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_push hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_pop hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_cbw hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_cwd hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_movs hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_stos hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_ud2 hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_hlt hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_endbr64 hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_mfence hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_cld hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_std hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_nop hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_prefetch hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_sseMov hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_sseOp hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_cvtsi2s (Or.inl rfl) hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_cvtsi2s (Or.inr rfl) hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_cvtts2si (Or.inl rfl) hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_cvtts2si (Or.inr rfl) hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_pshufd hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_movdIn hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_movdOut hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_movqXX hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_adx hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_mulx hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_rorx hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_shiftx hc h0
  next heq1 heq2 => simp only at heq1 heq2; subst heq1 heq2; exact inv_fma hc h0
  next => cases h

theorem encodeNorm_inverse {bs : BranchSize} {mv : Bool} {n : NormInstr Value} {e : Encoding}
    (h : encodeNorm bs n mv = .ok e) : Inverse (n.usesMoffs mv) n e := by
  obtain ⟨u, hu, h⟩ := bind_ok' h
  exact encodeBody_inverse (encodeChecks_ok hu) h

theorem Encoding.resolve_length {L R pc} {e : Encoding} {bytes : List UInt8}
    (h : e.serialize.resolve L pc R = .ok bytes) : bytes.length = e.size := by
  obtain ⟨dx, ix, -, -, rfl⟩ := serialize_resolve h
  simp [Encoding.size, leBytes_length]; omega

/-- The inverse at the level of normalised instructions: if `encodeNorm` accepts `n` and its
fragment resolves to `bytes`, then `n` resolves (with the instruction's own extent) and the
decoder reads `bytes` back as the resolved `n`, all of `bytes`. -/
theorem encodeNorm_resolve_decode {bs : BranchSize} {mv : Bool} {n : NormInstr Value}
    {e : Encoding} (h : encodeNorm bs n mv = .ok e) {L R pc bytes}
    (hr : e.serialize.resolve L pc R = .ok bytes) :
    ∃ n', NormInstr.resolve L pc (pc + e.size) n (n.usesMoffs mv) R = .ok n' ∧
      decodeList bytes = .ok (n', bytes.length) := by
  have hi := encodeNorm_inverse h
  rw [Encoding.resolve_length hr]
  exact resolve_decode hi.decodes hi.fields hi.size hr

/-- **The encode–resolve–decode inverse.** For every instruction `i` that `encode` accepts, and
every layout `L`, address `pc` and modifier resolution `R` under which its fragment resolves,
`normalise` succeeds and the decoder reads the resolved bytes back as `normalise L pc i`,
consuming all of them. -/
theorem encode_resolve_decode {i : Instr} {bs : BranchSize} {mv : Bool} {f : Fragment}
    (h : encode i bs mv = .ok f) {L R pc bytes} (hr : f.resolve L pc R = .ok bytes) :
    ∃ n', normalise L pc i bs mv R = .ok n' ∧ decodeList bytes = .ok (n', bytes.length) := by
  obtain ⟨n, hn, h⟩ := bind_ok' h
  obtain ⟨e, he, h⟩ := bind_ok' h
  obtain rfl : e.serialize = f := Except.ok.inj h
  obtain ⟨n', h1, h2⟩ := encodeNorm_resolve_decode he hr
  refine ⟨n', ?_, h2⟩
  simp only [normalise, hn, he, Except.mapError, bind, Except.bind]
  exact h1

/-- The inverse for every instruction the checker accepts. -/
theorem checkInstr_resolve_decode {fs : FeatureSet} {i : Instr} {bs : BranchSize} {mv : Bool}
    {f : Fragment} (h : checkInstr fs i bs mv = .ok f) {L R pc bytes}
    (hr : f.resolve L pc R = .ok bytes) :
    ∃ n', normalise L pc i bs mv R = .ok n' ∧ decodeList bytes = .ok (n', bytes.length) :=
  encode_resolve_decode ((checkInstr_ok_iff fs i bs mv f).mp h).1 hr

end X86Asm.Decode
