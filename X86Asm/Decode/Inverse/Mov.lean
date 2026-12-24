/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Decode.Inverse.Alu

/-!
# The inverse theorem: `test` and `mov`

The forms `84`/`85`, `A8`/`A9`, `F6`/`F7 /0` of `test` and `88`–`8B`, `A0`–`A3`, `B0`/`B8`+r,
`C6`/`C7 /0` of `mov`.
-/

@[expose] public section

namespace X86Asm.Decode

open X86Asm.Encode

/-! ## Generic frames -/

/-- An `r/m, reg` form `withModRM pfx rw [opc8 w b] (.ofReg s) rm`. -/
theorem mov_rm_r {mn : Mnem} {b : UInt8} {w aw : Width} {lk : Bool} {dst : Arg Value} {s : RegW}
    {r : RmEnc} {e : Encoding}
    (hc : Checked ⟨mn, w, aw, lk, false, false, [dst, .reg s]⟩)
    (hshape : (∃ x, dst = .reg x ∧ x.w = w) ∨ ∃ m, dst = .mem m) (hsw : s.w = w)
    (hrm : RmOK dst r)
    (he : withModRM { addr32 := decide (aw = .W32), opsize := (sizeBits w).1, lock := lk }
      (sizeBits w).2 [opc8 w b] (.ofReg s) r = .ok e)
    (ho : isPfx (opc8 w b).toNat = false) (hrx : ¬(0x40 ≤ (opc8 w b).toNat ∧ (opc8 w b).toNat < 0x50))
    (hdec : ∀ c N rest, c.pfx.opsize = (sizeBits w).1 → c.w = (sizeBits w).2 →
      (decode1 c N).run (opc8 w b :: rest) =
      (do
        let m ← ModRM.read
        let dst ← rmGpr c w m
        done c sized mn w [dst, regGpr c w m]).run rest) :
    Inverse false ⟨mn, w, aw, lk, false, false, [dst, .reg s]⟩ e := by
  refine inv_modrm he hrm rfl rfl rfl ho hrx ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · intro v hv; simp at hv; rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> cases hv
  · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    simp only [List.nil_append]
    rw [hdec c N _ h1 hctx.w]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

/-- A `reg, r/m` form `withModRM pfx rw [o] (.ofReg d) rm`. -/
theorem mov_r_rm {mn : Mnem} {o : UInt8} {w aw : Width} {lk : Bool} {src : Arg Value} {d : RegW}
    {r : RmEnc} {e : Encoding}
    (hc : Checked ⟨mn, w, aw, lk, false, false, [.reg d, src]⟩)
    (hshape : (∃ x, src = .reg x ∧ x.w = w) ∨ ∃ m, src = .mem m) (hsw : d.w = w)
    (hrm : RmOK src r)
    (he : withModRM { addr32 := decide (aw = .W32), opsize := (sizeBits w).1, lock := lk }
      (sizeBits w).2 [o] (.ofReg d) r = .ok e)
    (ho : isPfx o.toNat = false) (hrx : ¬(0x40 ≤ o.toNat ∧ o.toNat < 0x50))
    (hdec : ∀ c N rest, c.pfx.opsize = (sizeBits w).1 → c.w = (sizeBits w).2 →
      (decode1 c N).run (o :: rest) =
      (do
        let m ← ModRM.read
        let src ← rmGpr c w m
        done c sized mn w [regGpr c w m, src]).run rest) :
    Inverse false ⟨mn, w, aw, lk, false, false, [.reg d, src]⟩ e := by
  refine inv_modrm he hrm rfl rfl rfl ho hrx ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · intro v hv; simp at hv; rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> cases hv
  · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    simp only [List.nil_append]
    rw [hdec c N _ h1 hctx.w]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

theorem mov_size_w8 (c : Ctx) (w : Width) (h1 : c.pfx.opsize = (sizeBits w).1)
    (h2 : c.w = (sizeBits w).2) : c.size (decide (w = Width.W8)) = w := ctx_size c w h1 h2

/-! ## `test` -/

theorem mov_decode1_84 (c : Ctx) (N : Nat) (w : Width) (rest : List UInt8) :
    (decode1 c N).run (opc8 w 0x84 :: rest) =
      (do
        let m ← ModRM.read
        let dst ← rmGpr c (c.size (decide (w = Width.W8))) m
        done c sized .test (c.size (decide (w = Width.W8)))
          [dst, regGpr c (c.size (decide (w = Width.W8))) m]).run rest := by
  cases w <;> rfl

theorem inv_test_rm_r {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {a : Arg Value} {s : RegW} {e : Encoding}
    (hc : Checked ⟨.test, w, aw, lk, rp, nt, [a, .reg s]⟩)
    (h : encodeBody bs ⟨.test, w, aw, lk, rp, nt, [a, .reg s]⟩ mv = .ok e) :
    Inverse false ⟨.test, w, aw, lk, rp, nt, [a, .reg s]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody, bind_eq_ok] at h
  obtain ⟨s', hs, a', ha, r, hr, he⟩ := h
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  obtain ⟨rfl, hshape⟩ := rmOf_ok ha
  exact mov_rm_r hc hshape hsw (encodeRm_ok hr) he (by cases w <;> decide) (by cases w <;> decide)
    (fun c N rest h1 h2 => by rw [mov_decode1_84, ctx_size c w h1 h2])

/-- An `r/m, imm` form with ModRM `reg` 0: `withModRM pfx rw [o] (.digit 0) rm f`. -/
theorem mov_rmi0 {mn : Mnem} {o : UInt8} {w aw : Width} {lk : Bool} {dst : Arg Value} {v : Value}
    {f : Field} {r : RmEnc} {e : Encoding}
    (hc : Checked ⟨mn, w, aw, lk, false, false, [dst, .imm v]⟩) (hk : immKind mn w = .opsize w)
    (hshape : (∃ x, dst = .reg x ∧ x.w = w) ∨ ∃ m, dst = .mem m)
    (hrm : RmOK dst r) (hf : ImmOK (.opsize w) v f (Decode.immZ w))
    (hfs : f.size ≤ (if w = .W16 then 2 else 4))
    (he : withModRM { addr32 := decide (aw = .W32), opsize := (sizeBits w).1, lock := lk }
      (sizeBits w).2 [o] (.digit 0) r f = .ok e)
    (ho : isPfx o.toNat = false) (hrx : ¬(0x40 ≤ o.toNat ∧ o.toNat < 0x50))
    (hdec : ∀ c N md rm rest, md < 4 → rm < 8 → c.pfx.opsize = (sizeBits w).1 →
      c.w = (sizeBits w).2 →
      (decode1 c N).run (o :: ModRM.byte ⟨md, 0, rm⟩ :: rest) =
      (do
        let dst ← rmGpr c w ⟨md, 0, rm⟩
        let v ← Decode.immZ w
        done c sized mn w [dst, .imm v]).run rest) :
    Inverse false ⟨mn, w, aw, lk, false, false, [dst, .imm v]⟩ e := by
  refine inv_modrm he hrm rfl rfl rfl ho hrx ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · intro v' hv' hs
    simp at hv'
    rcases hv' with hv' | hv'
    · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> cases hv'
    · subst hv'; rw [hk]; exact hf.sym hs
  · have := Prefixes.len_std (decide (aw = Width.W32)) (sizeBits w).1 lk
    have := seg_len_le r.seg
    simp only [List.length_cons, List.length_nil] at *
    cases w <;> simp [sizeBits] at hfs this ⊢ <;> split at this <;> split at this <;> omega
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    simp only [List.nil_append, show (RegField.digit 0).num % 8 = 0 from rfl]
    rw [hdec c N _ _ _ hrm.md hrm.rm h1 hctx.w]
    rw [StateT.run_bind, rmGpr_read hrm hshape hctx.rmc _ dx hd _ _ rfl, except_bind_ok]
    dsimp only
    rw [StateT.run_bind, hf.read0 ix hi, except_bind_ok]
    dsimp only
    rw [hk]
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

/-- An accumulator-and-immediate form `plain pfx rw [o] f`. -/
theorem mov_acc_imm {mn : Mnem} {o : UInt8} {w aw : Width} {lk : Bool} {x : RegW} {v : Value}
    {f : Field} (hc : Checked ⟨mn, w, aw, lk, false, false, [.reg x, .imm v]⟩)
    (hk : immKind mn w = .opsize w)
    (hx : isAcc x = true) (hxw : x.w = w)
    (hf : ImmOK (.opsize w) v f (Decode.immZ w)) (hfs : f.size ≤ (if w = .W16 then 2 else 4))
    (ho : isPfx o.toNat = false) (hrx : ¬(0x40 ≤ o.toNat ∧ o.toNat < 0x50))
    (hdec : ∀ c N rest, c.pfx.opsize = (sizeBits w).1 → c.w = (sizeBits w).2 →
      (decode1 c N).run (o :: rest) =
      (do
        let v ← Decode.immZ w
        done c sized mn w [accOf w, .imm v]).run rest) :
    Inverse false ⟨mn, w, aw, lk, false, false, [.reg x, .imm v]⟩
      (plain { addr32 := decide (aw = .W32), opsize := (sizeBits w).1, lock := lk } (sizeBits w).2
        [o] f) := by
  have hx := isAcc_eq hx hxw; subst hx
  refine inv_plain rfl rfl rfl ho hrx (by simp) ?_ ?_ ?_
  · intro v' hv' hs
    simp at hv'; subst hv'; rw [hk]; exact hf.sym hs
  · have := Prefixes.len_std (decide (aw = Width.W32)) (sizeBits w).1 lk
    simp only [List.length_cons, List.length_nil] at *
    cases w <;> simp [sizeBits] at hfs this ⊢ <;> split at this <;> split at this <;> omega
  · intro c hp hr dx ix hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hp]
    have h2 : c.w = (sizeBits w).2 := by simp only [Ctx.w, hr]; cases (sizeBits w).2 <;> rfl
    simp only [List.nil_append]
    rw [hdec c N _ h1 h2, StateT.run_bind, hf.read0 ix hi, except_bind_ok]
    dsimp only
    rw [hk]
    refine done_fill _ hc c sized _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ (by simp [sized]) ?_ (by simp [sized]) []
    all_goals (rw [hp]; try simp)

theorem mov_decode1_a8 (c : Ctx) (N : Nat) (w : Width) (rest : List UInt8) :
    (decode1 c N).run (opc8 w 0xA8 :: rest) =
      (do
        let v ← Decode.immZ (c.size (decide (w = Width.W8)))
        done c sized .test (c.size (decide (w = Width.W8)))
          [accOf (c.size (decide (w = Width.W8))), .imm v]).run rest := by
  cases w <;> rfl

theorem mov_decode1_f6_pre (c : Ctx) (N : Nat) (w : Width) (rest : List UInt8) :
    (decode1 c N).run (opc8 w 0xF6 :: rest) =
      (do
        let m ← ModRM.read
        if m.reg = 0 then
          let dst ← rmGpr c (c.size (decide (w = Width.W8))) m
          done c sized .test (c.size (decide (w = Width.W8)))
            [dst, .imm (← Decode.immZ (c.size (decide (w = Width.W8))))]
        else
          let op ← unaryOf m.reg
          done c sized (.unary op) (c.size (decide (w = Width.W8)))
            [← rmGpr c (c.size (decide (w = Width.W8))) m]).run rest := by
  cases w <;> rfl

theorem mov_decode1_f6 (c : Ctx) (N : Nat) (w : Width) (md rm : Nat) (rest : List UInt8)
    (h1 : md < 4) (h3 : rm < 8) (hp : c.pfx.opsize = (sizeBits w).1) (hw : c.w = (sizeBits w).2) :
    (decode1 c N).run (opc8 w 0xF6 :: ModRM.byte ⟨md, 0, rm⟩ :: rest) =
      (do
        let dst ← rmGpr c w ⟨md, 0, rm⟩
        let v ← Decode.immZ w
        done c sized .test w [dst, .imm v]).run rest := by
  rw [mov_decode1_f6_pre, StateT.run_bind, ModRM.read_byte _ _ _ h1 (by decide) h3, except_bind_ok,
    ctx_size c w hp hw]
  rfl

theorem inv_test_rm_i {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {a : Arg Value} {v : Value} {e : Encoding}
    (hc : Checked ⟨.test, w, aw, lk, rp, nt, [a, .imm v]⟩)
    (h : encodeBody bs ⟨.test, w, aw, lk, rp, nt, [a, .imm v]⟩ mv = .ok e) :
    Inverse false ⟨.test, w, aw, lk, rp, nt, [a, .imm v]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody, bind_eq_ok] at h
  obtain ⟨a', ha, f, hf, h⟩ := h
  obtain ⟨rfl, hshape⟩ := rmOf_ok ha
  obtain ⟨hf, hfs⟩ := immZ_ok hf
  have hfs' : f.size ≤ (if w = .W16 then 2 else 4) := by
    rw [hfs]; cases w <;> simp [immBytes]
  have hrmi := fun r (hr : encodeRm aw a' = .ok r) he =>
    mov_rmi0 (o := opc8 w 0xF6) (e := e) hc rfl hshape (encodeRm_ok hr) hf hfs' he
      (by cases w <;> decide) (by cases w <;> decide)
      (fun c N md rm rest h1 h3 hp hw => mov_decode1_f6 c N w md rm rest h1 h3 hp hw)
  rcases hshape with ⟨x, rfl, hxw⟩ | ⟨m, rfl⟩
  · simp only at h
    split at h
    · rename_i hacc
      obtain rfl : _ = e := Except.ok.inj h
      exact mov_acc_imm hc rfl hacc hxw hf hfs' (by cases w <;> decide) (by cases w <;> decide)
        (fun c N rest h1 h2 => by rw [mov_decode1_a8, ctx_size c w h1 h2])
    · obtain ⟨r, hr, he⟩ := bind_ok' h
      exact hrmi r hr he
  · obtain ⟨r, hr, he⟩ := bind_ok' h
    exact hrmi r hr he

/-! ## `mov` -/

theorem mov_decode1_88 (c : Ctx) (N : Nat) (w : Width) (rest : List UInt8) :
    (decode1 c N).run (opc8 w 0x88 :: rest) =
      (do
        let m ← ModRM.read
        let dst ← rmGpr c (c.size (decide (w = Width.W8))) m
        done c sized .mov (c.size (decide (w = Width.W8)))
          [dst, regGpr c (c.size (decide (w = Width.W8))) m]).run rest := by
  cases w <;> rfl

theorem mov_decode1_8a (c : Ctx) (N : Nat) (w : Width) (rest : List UInt8) :
    (decode1 c N).run (opc8 w 0x8A :: rest) =
      (do
        let m ← ModRM.read
        let src ← rmGpr c (c.size (decide (w = Width.W8))) m
        done c sized .mov (c.size (decide (w = Width.W8)))
          [regGpr c (c.size (decide (w = Width.W8))) m, src]).run rest := by
  cases w <;> rfl

theorem inv_mov_rm_r {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {dst : Arg Value} {s : RegW} {e : Encoding}
    (hc : Checked ⟨.mov, w, aw, lk, rp, nt, [dst, .reg s]⟩)
    (hx : ∀ m, dst = Arg.mem m → False)
    (h : encodeBody bs ⟨.mov, w, aw, lk, rp, nt, [dst, .reg s]⟩ mv = .ok e) :
    Inverse false ⟨.mov, w, aw, lk, rp, nt, [dst, .reg s]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  cases dst with
  | mem m => exact (hx m rfl).elim
  | xmm _ => simp [encodeBody, bind_eq_ok, gprOf, rmOf] at h
  | imm _ => simp [encodeBody, bind_eq_ok, gprOf, rmOf] at h
  | reg d =>
    simp only [encodeBody, bind_eq_ok] at h
    obtain ⟨s', hs, a', ha, r, hr, he⟩ := h
    obtain ⟨hs, hsw⟩ := gprOf_ok hs
    cases hs
    obtain ⟨rfl, hshape⟩ := rmOf_ok ha
    exact mov_rm_r hc hshape hsw (encodeRm_ok hr) he (by cases w <;> decide) (by cases w <;> decide)
      (fun c N rest h1 h2 => by rw [mov_decode1_88, ctx_size c w h1 h2])

theorem mov_decode1_c6 (c : Ctx) (N : Nat) (w : Width) (md rm : Nat) (rest : List UInt8)
    (h1 : md < 4) (h3 : rm < 8) (hp : c.pfx.opsize = (sizeBits w).1) (hw : c.w = (sizeBits w).2) :
    (decode1 c N).run (opc8 w 0xC6 :: ModRM.byte ⟨md, 0, rm⟩ :: rest) =
      (do
        let dst ← rmGpr c w ⟨md, 0, rm⟩
        let v ← Decode.immZ w
        done c sized .mov w [dst, .imm v]).run rest := by
  have e : (decode1 c N).run (opc8 w 0xC6 :: ModRM.byte ⟨md, 0, rm⟩ :: rest) =
      (do
        let m ← ModRM.read
        unless m.reg = 0 do fail "C6/C7 /1-/7"
        let dst ← rmGpr c (c.size (decide (w = Width.W8))) m
        done c sized .mov (c.size (decide (w = Width.W8)))
          [dst, .imm (← Decode.immZ (c.size (decide (w = Width.W8))))]).run
        (ModRM.byte ⟨md, 0, rm⟩ :: rest) := by
    cases w <;> rfl
  rw [e, StateT.run_bind, ModRM.read_byte _ _ _ h1 (by decide) h3, except_bind_ok,
    ctx_size c w hp hw]
  rfl

theorem inv_mov_m_i {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {m : Encode.Mem Value} {v : Value} {e : Encoding}
    (hc : Checked ⟨.mov, w, aw, lk, rp, nt, [.mem m, .imm v]⟩)
    (h : encodeBody bs ⟨.mov, w, aw, lk, rp, nt, [.mem m, .imm v]⟩ mv = .ok e) :
    Inverse false ⟨.mov, w, aw, lk, rp, nt, [.mem m, .imm v]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody, bind_eq_ok] at h
  obtain ⟨r, hr, f, hf, he⟩ := h
  obtain ⟨hf, hfs⟩ := immZ_ok hf
  have hfs' : f.size ≤ (if w = .W16 then 2 else 4) := by
    rw [hfs]; cases w <;> simp [immBytes]
  exact mov_rmi0 hc rfl (Or.inr ⟨m, rfl⟩) (encodeRm_ok hr) hf hfs' he
    (by cases w <;> decide) (by cases w <;> decide)
    (fun c N md rm rest h1 h3 hp hw => mov_decode1_c6 c N w md rm rest h1 h3 hp hw)

theorem mov_moffs_some {aw : Width} {mv acc : Bool} {m : Encode.Mem Value} {v : Value}
    (h : moffs? aw mv acc m = some v) :
    aw = .W64 ∧ m.base = none ∧ m.index = none ∧ m.disp = v ∧ (v.isSym = true → acc = true) := by
  obtain ⟨base, index, disp, seg⟩ := m
  cases aw <;> cases base <;> cases index <;> cases disp <;> simp only [moffs?] at h <;>
    (try cases h) <;> (split at h <;> cases h) <;> simp_all [Value.isSym]

theorem mov_decode1_a0 (c : Ctx) (N : Nat) (w : Width) (load : Bool) (rest : List UInt8) :
    (decode1 c N).run (opc8 w (if load then 0xA0 else 0xA2) :: rest) =
      (do
        let disp ← if c.pfx.addr32 then leInt 4 else leInt 8
        done c sized .mov (c.size (decide (w = Width.W8)))
          (if load then
            [accOf (c.size (decide (w = Width.W8))),
              .mem { base := none, index := none, disp, seg := c.pfx.seg }]
          else
            [.mem { base := none, index := none, disp, seg := c.pfx.seg },
              accOf (c.size (decide (w = Width.W8)))])).run rest := by
  cases w <;> cases load <;> rfl

/-- The width in bytes of a `moffs` field at address size `aw`: 4 for `moffs32`, else 8. -/
def moffsBytes (aw : Width) : Nat := if aw = .W32 then 4 else 8

/-- The `moffs` forms `A0`–`A3`: `moffs64` at a 64-bit address size, `moffs32` (`67 A0`–`A3`)
at a 32-bit one. -/
theorem mov_moffs {w aw : Width} {lk : Bool} {d : RegW} {m : Encode.Mem Value} {disp : Field}
    {load : Bool} {args : List (Arg Value)} (haw : aw = .W64 ∨ aw = .W32)
    (hargs : args = if load then [.reg d, .mem m] else [.mem m, .reg d])
    (hc : Checked ⟨.mov, w, aw, lk, false, false, args⟩)
    (hacc : isAcc d = true) (hdw : d.w = w) (hb : m.base = none) (hi : m.index = none)
    (hconst : ∀ c, m.disp = .const c → disp = .const (moffsBytes aw) c ∧
      -2 ^ (8 * moffsBytes aw - 1) ≤ c ∧ c < 2 ^ (8 * moffsBytes aw - 1))
    (hsym : m.disp.isSym = true → SymIn m.disp disp) (hsize : disp.size = moffsBytes aw) :
    Inverse (decide (aw = .W64)) ⟨.mov, w, aw, lk, false, false, args⟩
      { pfx := { seg := m.seg, addr32 := decide (aw = Width.W32), opsize := (sizeBits w).1,
                 lock := lk },
        rex := if (sizeBits w).2 = true then some { w := true } else none,
        opcode := [opc8 w (if load then 0xA0 else 0xA2)], disp } := by
  have hd := isAcc_eq hacc hdw; subst hd
  obtain ⟨base, index, mdisp, seg⟩ := m
  simp only at hb hi hconst hsym; subst hb hi
  rcases haw with rfl | rfl <;>
    simp only [moffsBytes, reduceCtorEq, ↓reduceIte, decide_true, decide_false] at hconst hsize ⊢ <;>
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  all_goals first
  | (apply decodes_of (opc8 w (if load then 0xA0 else 0xA2)) [] rfl rfl rfl
      (by cases w <;> cases load <;> decide) (by cases w <;> cases load <;> decide)
     intro dx ix hdx _ N
     simp only [Encoding.ctx, Option.map_none, Option.toList_none, List.append_nil,
       Field.size_none, leBytes_zero, List.nil_append, hsize]
     simp only at hdx
     have h1 : ∀ p : Prefixes,
         (⟨p, if (sizeBits w).2 = true then some { w := true } else none⟩ : Ctx).w =
           (sizeBits w).2 := by
       intro p; simp only [Ctx.w]; cases (sizeBits w).2 <;> rfl
     rw [mov_decode1_a0, ctx_size _ w rfl (h1 _)]
     simp only [Bool.false_eq_true, ↓reduceIte]
     rw [StateT.run_bind, ← List.append_nil (leBytes _ dx), leInt_run, except_bind_ok]
     dsimp only
     have hv : dispVal disp dx mdisp = signed (8 * disp.size) dx := by
       cases mdisp with
       | const c =>
         obtain ⟨rfl, h1, h2⟩ := hconst c rfl
         rw [Field.holds_const hdx]
         simp only [dispVal, Field.size]
         rw [signed_of_range _ (by decide) _ (by omega) (by omega)]
       | sym => simp [dispVal]
     rw [hsize] at hv
     subst hargs
     refine done_fill _ hc _ sized _ _ _ ?_ rfl rfl rfl rfl rfl
       (by cases load <;> simp [NormInstr.hasMem])
       (by simp [sized]) (by simp) (by simp [sized]) []
     cases load <;> simp [Arg.fill, Mem.map, hv, accOf])
  | (intro m' hm' hs
     subst hargs
     have : m' = ⟨none, none, mdisp, seg⟩ := by cases load <;> simpa [eq_comm] using hm'
     subst this
     exact ⟨hsym hs, by simp [hsize]⟩)
  | (intro v hv; subst hargs; cases load <;> simp at hv)
  | (simp only [Encoding.size, Encoding.head, List.length_append, Option.map_none,
      Option.toList_none, List.length_nil, Field.size_none, List.length_singleton, hsize,
      Prefixes.bytes_length]
     generalize (sizeBits w).2 = b2
     generalize (sizeBits w).1 = b1
     cases b1 <;> cases b2 <;> cases lk <;> cases seg <;> simp)

/-- A `moffs32` operand's field: the displacement field of `encodeMem` for an absolute address. -/
theorem moffs32_disp {m : Encode.Mem Value} {r : RmEnc} (hb : m.base = none)
    (hi : m.index = none) (h : encodeMem false m = .ok r) :
    (∀ c, m.disp = .const c → r.disp = .const 4 c ∧ -2 ^ 31 ≤ c ∧ c < 2 ^ 31) ∧
      (m.disp.isSym → SymIn m.disp r.disp) ∧ r.disp.size = 4 := by
  obtain ⟨base, index, disp, seg⟩ := m
  simp only at hb hi; subst hb hi
  replace h := encodeMem_body h
  simp only [encodeMemBody, bind_eq_ok, pure_eq_ok] at h
  obtain ⟨f, hf, rfl⟩ := h
  exact disp32_ok hf

theorem moffs32_true {aw : Width} {acc : Bool} {m : Encode.Mem Value}
    (h : moffs32 aw acc m = true) :
    aw = .W32 ∧ acc = true ∧ m.base = none ∧ m.index = none := by
  simp only [moffs32, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem inv_mov_r_m {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {d : RegW} {m : Encode.Mem Value} {e : Encoding}
    (hc : Checked ⟨.mov, w, aw, lk, rp, nt, [.reg d, .mem m]⟩)
    (h : encodeBody bs ⟨.mov, w, aw, lk, rp, nt, [.reg d, .mem m]⟩ mv = .ok e) :
    Inverse (NormInstr.usesMoffs mv ⟨.mov, w, aw, lk, rp, nt, [.reg d, .mem m]⟩)
      ⟨.mov, w, aw, lk, rp, nt, [.reg d, .mem m]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [NormInstr.usesMoffs]
  simp only [encodeBody] at h
  cases hm : moffs? aw mv (isAcc d) m with
  | none =>
    rw [hm] at h
    simp only [Option.isSome_none, List.head?_cons, ↓reduceIte] at h ⊢
    obtain ⟨d', hd', h⟩ := bind_ok' h
    obtain ⟨hd', hdw⟩ := gprOf_ok hd'
    cases hd'
    split at h
    · rename_i h32
      obtain ⟨haw, hacc, hb, hi⟩ := moffs32_true h32
      subst haw
      obtain ⟨r, hr, h⟩ := bind_ok' h
      obtain rfl : _ = e := Except.ok.inj h
      obtain ⟨hk, hs, h4⟩ := moffs32_disp hb hi hr
      exact mov_moffs (Or.inr rfl) (load := true) rfl hc hacc hdw hb hi hk hs h4
    obtain ⟨r, hr, he⟩ := bind_ok' h
    exact mov_r_rm hc (Or.inr ⟨m, rfl⟩) hdw (encodeRm_ok hr) he (by cases w <;> decide)
      (by cases w <;> decide) (fun c N rest h1 h2 => by rw [mov_decode1_8a, ctx_size c w h1 h2])
  | some v =>
    rw [hm] at h
    simp only [Option.isSome_some]
    obtain ⟨haw, hb, hi, hdv, hvs⟩ := mov_moffs_some hm
    subst haw
    obtain ⟨d', hd', h⟩ := bind_ok' h
    obtain ⟨hd', hdw⟩ := gprOf_ok hd'
    cases hd'
    cases v with
    | const c =>
      simp only at h
      split at h
      · rename_i hcond
        obtain ⟨disp, hdisp, h⟩ := bind_ok' h
        obtain rfl : _ = disp := Except.ok.inj hdisp
        obtain rfl : _ = e := Except.ok.inj h
        exact mov_moffs (Or.inl rfl) (load := true) rfl hc hcond.1 hdw hb hi
          (fun c' hc' => by rw [hdv] at hc'; cases hc'; exact ⟨rfl, hcond.2⟩)
          (by rw [hdv]; simp [Value.isSym]) rfl
      · obtain ⟨_, h1, _⟩ := bind_ok' h; cases h1
    | sym s k a md =>
      obtain ⟨disp, hdisp, h⟩ := bind_ok' h
      obtain rfl : _ = e := Except.ok.inj h
      exact mov_moffs (Or.inl rfl) (load := true) rfl hc (hvs rfl) hdw hb hi
        (fun c' hc' => by rw [hdv] at hc'; cases hc')
        (fun _ => by rw [hdv]; exact symIn_symField hdisp) (symField_size hdisp (by decide))

theorem inv_mov_m_r {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {d : RegW} {m : Encode.Mem Value} {e : Encoding}
    (hc : Checked ⟨.mov, w, aw, lk, rp, nt, [.mem m, .reg d]⟩)
    (h : encodeBody bs ⟨.mov, w, aw, lk, rp, nt, [.mem m, .reg d]⟩ mv = .ok e) :
    Inverse (NormInstr.usesMoffs mv ⟨.mov, w, aw, lk, rp, nt, [.mem m, .reg d]⟩)
      ⟨.mov, w, aw, lk, rp, nt, [.mem m, .reg d]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [NormInstr.usesMoffs]
  simp only [encodeBody] at h
  cases hm : moffs? aw mv (isAcc d) m with
  | none =>
    rw [hm] at h
    simp only [Option.isSome_none, List.head?_cons, ↓reduceIte, Bool.false_eq_true] at h ⊢
    obtain ⟨d', hd', h⟩ := bind_ok' h
    obtain ⟨hd', hdw⟩ := gprOf_ok hd'
    cases hd'
    split at h
    · rename_i h32
      obtain ⟨haw, hacc, hb, hi⟩ := moffs32_true h32
      subst haw
      obtain ⟨r, hr, h⟩ := bind_ok' h
      obtain rfl : _ = e := Except.ok.inj h
      obtain ⟨hk, hs, h4⟩ := moffs32_disp hb hi hr
      exact mov_moffs (Or.inr rfl) (load := false) rfl hc hacc hdw hb hi hk hs h4
    obtain ⟨r, hr, he⟩ := bind_ok' h
    exact mov_rm_r hc (Or.inr ⟨m, rfl⟩) hdw (encodeRm_ok hr) he (by cases w <;> decide)
      (by cases w <;> decide) (fun c N rest h1 h2 => by rw [mov_decode1_88, ctx_size c w h1 h2])
  | some v =>
    rw [hm] at h
    simp only [Option.isSome_some]
    obtain ⟨haw, hb, hi, hdv, hvs⟩ := mov_moffs_some hm
    subst haw
    obtain ⟨d', hd', h⟩ := bind_ok' h
    obtain ⟨hd', hdw⟩ := gprOf_ok hd'
    cases hd'
    cases v with
    | const c =>
      simp only at h
      split at h
      · rename_i hcond
        obtain ⟨disp, hdisp, h⟩ := bind_ok' h
        obtain rfl : _ = disp := Except.ok.inj hdisp
        obtain rfl : _ = e := Except.ok.inj h
        exact mov_moffs (Or.inl rfl) (load := false) rfl hc hcond.1 hdw hb hi
          (fun c' hc' => by rw [hdv] at hc'; cases hc'; exact ⟨rfl, hcond.2⟩)
          (by rw [hdv]; simp [Value.isSym]) rfl
      · obtain ⟨_, h1, _⟩ := bind_ok' h; cases h1
    | sym s k a md =>
      obtain ⟨disp, hdisp, h⟩ := bind_ok' h
      obtain rfl : _ = e := Except.ok.inj h
      exact mov_moffs (Or.inl rfl) (load := false) rfl hc (hvs rfl) hdw hb hi
        (fun c' hc' => by rw [hdv] at hc'; cases hc')
        (fun _ => by rw [hdv]; exact symIn_symField hdisp) (symField_size hdisp (by decide))

theorem mov_decode1_b (c : Ctx) (N : Nat) (last : UInt8) (bw : Bool)
    (hl : last = 0xB0 ∧ bw = true ∨ last = 0xB8 ∧ bw = false)
    (j : Nat) (hj : j < 8) (rest : List UInt8) :
    (decode1 c N).run ((last + UInt8.ofNat j) :: rest) =
      (if c.size bw = Width.W64 then
        (do
          let v ← leInt 8
          done c sized .mov (c.size bw) [.reg (regOfNum (c.size bw) (j + c.b) c.hasRex), .imm v])
      else
        (do
          let v ← Decode.immZ (c.size bw)
          done c sized .mov (c.size bw)
            [.reg (regOfNum (c.size bw) (j + c.b) c.hasRex), .imm v])).run rest := by
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem mov_opb_pfx (last : UInt8) (hl : last = 0xB0 ∨ last = 0xB8) (j : Nat) (hj : j < 8) :
    isPfx (last + UInt8.ofNat j).toNat = false ∧
      ¬(0x40 ≤ (last + UInt8.ofNat j).toNat ∧ (last + UInt8.ofNat j).toNat < 0x50) := by
  rcases hl with rfl | rfl <;>
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide

theorem mov_regOfNum {w : Width} (c : Ctx) (x : RegW) (hw : x.w = w)
    (hb : c.b = if 8 ≤ (RegField.ofReg x).num then 8 else 0)
    (h1 : (RegField.ofReg x).needsRex = true → c.hasRex = true)
    (h2 : (RegField.ofReg x).highByte = true → c.hasRex = false) :
    regOfNum w ((RegField.ofReg x).num % 8 + c.b) c.hasRex = x := by
  have hb' : c.b = if 8 ≤ (regInfo x.reg).num then 8 else 0 := hb
  show regOfNum w ((regInfo x.reg).num % 8 + c.b) c.hasRex = x
  rw [hb', num_split _ (regInfo_num_lt _), ← hw, regOfNum_info x c.hasRex h1 h2]

/-- The register-in-opcode forms `B0`+r and `B8`+r. -/
theorem mov_opreg {last : UInt8} {w aw : Width} {lk : Bool} {d : RegW} {v : Value} {f : Field}
    {e : Encoding}
    (hc : Checked ⟨.mov, w, aw, lk, false, false, [.reg d, .imm v]⟩) (hdw : d.w = w)
    (he : withOpReg { addr32 := decide (aw = .W32), opsize := (sizeBits w).1, lock := lk }
      (sizeBits w).2 [] last (.ofReg d) f = .ok e)
    (hl : last = 0xB0 ∧ w = .W8 ∨ last = 0xB8 ∧ w ≠ .W8)
    (hread : ∀ ix, f.Holds ix →
      (if w = .W64 then leInt 8 else Decode.immZ w).run (leBytes f.size ix) =
        .ok (immVal (.opsize w) f ix v, []))
    (hsym : v.isSym = true → SymIn v f ∧ ImmWide (.opsize w) f) (hfs : f.size ≤ 8) :
    Inverse false ⟨.mov, w, aw, lk, false, false, [.reg d, .imm v]⟩ e := by
  have hl' : last = 0xB0 ∨ last = 0xB8 := by rcases hl with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hj := Nat.mod_lt (RegField.ofReg d).num (show 8 > 0 by decide)
  obtain ⟨ho, hrx⟩ := mov_opb_pfx last hl' _ hj
  refine inv_opreg he _ [] rfl rfl rfl ho hrx (by simp) ?_ ?_ ?_
  · intro v' hv' hs
    simp at hv'; subst hv'; exact hsym hs
  · have := Prefixes.len_std (decide (aw = Width.W32)) (sizeBits w).1 lk
    simp only [List.length_nil] at *
    split at this <;> split at this <;> split at this <;> omega
  · intro c hctx dx ix hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    have hl2 : last = 0xB0 ∧ decide (w = .W8) = true ∨ last = 0xB8 ∧ decide (w = .W8) = false := by
      rcases hl with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
    simp only [List.nil_append]
    rw [mov_decode1_b c N last _ hl2 _ hj, ctx_size c w h1 hctx.w]
    have hr := hread ix hi
    by_cases hw64 : w = Width.W64 <;>
      first
        | rw [ite_eq_left_of_eq_true _ _ (eq_true hw64)] at hr ⊢
        | rw [ite_eq_right_of_eq_false _ _ (eq_false hw64)] at hr ⊢
    all_goals
      rw [StateT.run_bind, hr, except_bind_ok]
      dsimp only
      rw [mov_regOfNum c d hdw hctx.b hctx.needs hctx.high]
      refine done_fill _ hc c sized _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ (by simp [sized]) ?_ (by simp [sized]) _
      all_goals (rw [hctx.pfx]; try simp)

theorem mov_read_immZ {w : Width} {v : Value} {f : Field} (hw : w ≠ .W64)
    (hf : ImmOK (.opsize w) v f (Decode.immZ w)) (ix : Int) (hi : f.Holds ix) :
    (if w = .W64 then leInt 8 else Decode.immZ w).run (leBytes f.size ix) =
      .ok (immVal (.opsize w) f ix v, []) := by
  rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
  exact hf.read0 ix hi

theorem inv_mov_r_i {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {d : RegW} {v : Value} {e : Encoding}
    (hc : Checked ⟨.mov, w, aw, lk, rp, nt, [.reg d, .imm v]⟩)
    (h : encodeBody bs ⟨.mov, w, aw, lk, rp, nt, [.reg d, .imm v]⟩ mv = .ok e) :
    Inverse false ⟨.mov, w, aw, lk, rp, nt, [.reg d, .imm v]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody] at h
  obtain ⟨d', hd', h⟩ := bind_ok' h
  obtain ⟨hd', hdw⟩ := gprOf_ok hd'
  cases hd'
  -- `C7 /0` with a sign-extended 32-bit immediate.
  have hc7 : ∀ r f, w = .W64 → encodeRm aw (.reg d) = .ok r → Encode.immZ w v = .ok f →
      withModRM { addr32 := decide (aw = Width.W32), opsize := (sizeBits w).1, lock := lk }
        (sizeBits w).2 [0xC7] (.digit 0) r f = .ok e →
      Inverse false ⟨.mov, w, aw, lk, false, false, [.reg d, .imm v]⟩ e := by
    intro r f hw hr hf he
    subst hw
    obtain ⟨hf, hfs⟩ := immZ_ok hf
    exact mov_rmi0 (o := 0xC7) hc rfl (Or.inl ⟨d, rfl, hdw⟩) (encodeRm_ok hr) hf
      (by rw [hfs]; decide) he (by decide) (by decide)
      (fun c N md rm rest h1 h3 hp hw => mov_decode1_c6 c N .W64 md rm rest h1 h3 hp hw)
  cases w with
  | W8 =>
    obtain ⟨f, hf, he⟩ := bind_ok' h
    obtain ⟨hf, hfs⟩ := immZ_ok hf
    exact mov_opreg hc hdw he (Or.inl ⟨rfl, rfl⟩) (mov_read_immZ (by decide) hf) hf.sym
      (by rw [hfs]; decide)
  | W16 =>
    obtain ⟨f, hf, he⟩ := bind_ok' h
    obtain ⟨hf, hfs⟩ := immZ_ok hf
    exact mov_opreg hc hdw he (Or.inr ⟨rfl, by decide⟩) (mov_read_immZ (by decide) hf) hf.sym
      (by rw [hfs]; decide)
  | W32 =>
    obtain ⟨f, hf, he⟩ := bind_ok' h
    obtain ⟨hf, hfs⟩ := immZ_ok hf
    exact mov_opreg hc hdw he (Or.inr ⟨rfl, by decide⟩) (mov_read_immZ (by decide) hf) hf.sym
      (by rw [hfs]; decide)
  | W64 =>
    cases v with
    | sym s k a md =>
      simp only at h
      split at h
      · obtain ⟨f, hf, he⟩ := bind_ok' h
        have hsz : f.size = 8 := symField_size hf (by simp)
        refine mov_opreg hc hdw he (Or.inr ⟨rfl, by decide⟩) ?_ ?_ (by omega)
        · intro ix _
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hsz, ← List.append_nil (leBytes 8 ix),
            leInt_run]
          simp [immVal, hsz]
        · intro _
          refine ⟨symIn_symField hf, ?_⟩
          obtain ⟨kind, rfl, -⟩ := symField_ok hf
          left
          have : kind.bytes = 8 := hsz
          simp [this, Width.bits]
      · obtain ⟨r, hr, h⟩ := bind_ok' h
        obtain ⟨f, hf, he⟩ := bind_ok' h
        exact hc7 r f rfl hr hf he
    | const c =>
      simp only at h
      split at h
      · obtain ⟨r, hr, h⟩ := bind_ok' h
        obtain ⟨f, hf, he⟩ := bind_ok' h
        exact hc7 r f rfl hr hf he
      · split at h
        · obtain ⟨c', hc', he⟩ := bind_ok' h
          obtain rfl : c = c' := Except.ok.inj hc'
          refine mov_opreg hc hdw he (Or.inr ⟨rfl, by decide⟩) ?_ (by simp [Value.isSym])
            (by simp [Field.size])
          intro ix hi
          rw [Field.holds_const hi]
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
          simp only [Field.size]
          rw [← List.append_nil (leBytes 8 c), leInt_run]
          rfl
        · obtain ⟨_, h1, _⟩ := bind_ok' h; cases h1

end X86Asm.Decode
