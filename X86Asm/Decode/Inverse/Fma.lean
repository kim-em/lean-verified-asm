/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Decode.Inverse.Bmi2

/-!
# The inverse theorem: the FMA3 scalar forms

`vfmadd`/`vfmsub`/`vfnmadd`/`vfnmsub` in the orders `132`, `213`, `231`, `ss` and `sd`
(`VEX.LIG.66.0F38`, `W0`/`W1`): through the VEX frame `inv_vex` of `Bmi2.lean`, with `dst` in
ModRM.reg, `src2` in `VEX.vvvv` and `src3` (an xmm register or memory) in ModRM.rm.
-/

@[expose] public section

namespace X86Asm.Decode

open X86Asm.Encode

theorem fmaOfOpcode_fmaOpcode (op : FmaOp) (ord : FmaOrder) :
    fmaOfOpcode (fmaOpcode op ord).toNat = some (op, ord) := by
  cases op <;> cases ord <;> rfl

theorem vex_dec_fma (c : Ctx) (v : Nat) (op : FmaOp) (ord : FmaOrder) (rest : List UInt8) :
    (decodeVex c 2 v 0 1).run (fmaOpcode op ord :: rest) =
      (do
        let m ← ModRM.read
        let s ← rmXmm c m
        done c { w := true } (.fma op ord c.w) .W64 [regXmm c m, .xmm v, s]).run rest := by
  cases op <;> cases ord <;> rfl

/-- `vfm*{132,213,231}{ss,sd} dst, src2, src3`. -/
theorem inv_fma {bs : BranchSize} {mv : Bool} {op : FmaOp} {ord : FmaOrder} {sd : Bool}
    {w aw : Width} {lk rp nt : Bool} {d s2 : Nat} {s3 : Arg Value} {e : Encoding}
    (hc : Checked ⟨.fma op ord sd, w, aw, lk, rp, nt, [.xmm d, .xmm s2, s3]⟩)
    (h : encodeBody bs ⟨.fma op ord sd, w, aw, lk, rp, nt, [.xmm d, .xmm s2, s3]⟩ mv = .ok e) :
    Inverse false ⟨.fma op ord sd, w, aw, lk, rp, nt, [.xmm d, .xmm s2, s3]⟩ e := by
  have hw := hc.sizeless rfl
  have hrp := hc.rep_false (by simp) (by simp)
  have hlk := sse_lock_false hc rfl
  have hnt := hc.nt_false (by simp) (by simp)
  simp only at hw hrp hlk hnt
  subst hw hrp hlk hnt
  simp only [encodeBody] at h
  have h' : (do
      let d' ← xmmOf (.xmm d)
      let v ← xmmOf (.xmm s2)
      let s ← xmmRmOf s3
      let r ← encodeRm aw s
      pure (withVex (vex_pfx aw) 2 1 sd v (fmaOpcode op ord) { num := d' } r) :
      Except EncodeError Encoding) = .ok e := h
  clear h
  obtain ⟨d', hx, h1⟩ := bind_ok' h'
  obtain ⟨hxe, hxn⟩ := xmmOf_ok hx
  cases hxe
  obtain ⟨v, hv, h2⟩ := bind_ok' h1
  obtain ⟨hve, hvn⟩ := xmmOf_ok hv
  cases hve
  obtain ⟨s', hs', h3⟩ := bind_ok' h2
  obtain ⟨r, hr, he⟩ := bind_ok' h3
  cases he
  obtain ⟨rfl, hshape⟩ := xmmRmOf_ok hs'
  have hrm := encodeRm_ok hr
  have hrmh : r.highByte = false := by
    rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩
    · rw [hrm.xmm x rfl]; rfl
    · exact (hrm.mem m rfl).noRex.2
  refine inv_vex hrm (by decide) hvn (by decide) rfl rfl rfl rfl rfl rfl rfl hrmh ?_ ?_ ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · intro v hv; simp at hv
    rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp_all
  · have := seg_len_le r.seg
    have := vex_pfx_len aw
    simp only [Field.size_none] at *
    omega
  · intro c hctx dx ix hd hi
    rw [vex_dec_fma]
    have hcw : c.w = sd := hctx.w
    rw [hcw]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [vex_pfx])
      (by simp [vex_pfx]) (by simp) _ _ _ rfl _

end X86Asm.Decode
