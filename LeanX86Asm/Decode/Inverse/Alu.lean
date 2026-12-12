/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Decode.Inverse.Arm

namespace LeanX86Asm.Decode

open LeanX86Asm.Encode

theorem decode1_alu_rm_r (c : Ctx) (N : Nat) (op : AluOp) (w : Width) (rest : List UInt8) :
    (decode1 c N).run (opc8 w (UInt8.ofNat (op.digit * 8)) :: rest) =
      (do
        let m ← ModRM.read
        let dst ← rmGpr c (c.size (decide (w = Width.W8))) m
        done c sized (.alu op) (c.size (decide (w = Width.W8))) [dst, regGpr c (c.size (decide (w = Width.W8))) m]).run rest := by
  cases op <;> cases w <;> rfl

theorem inv_alu_rm_r (bs : BranchSize) (mv : Bool) (op : AluOp) (w aw : Width)
    (lk rp nt : Bool) (dst : Arg Value) (s : RegW) (e : Encoding)
    (hc : Checked ⟨.alu op, w, aw, lk, rp, nt, [dst, .reg s]⟩)
    (h : encodeBody bs ⟨.alu op, w, aw, lk, rp, nt, [dst, .reg s]⟩ mv = .ok e) :
    Inverse false ⟨.alu op, w, aw, lk, rp, nt, [dst, .reg s]⟩ e := by
  simp only [encodeBody, bind_eq_ok] at h
  obtain ⟨s', hs, dst', hdst, r, hr, he⟩ := h
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  obtain ⟨rfl, hshape⟩ := rmOf_ok hdst
  have hrm := encodeRm_ok hr
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  refine inv_modrm he hrm rfl rfl rfl (by cases op <;> cases w <;> decide)
    (by cases op <;> cases w <;> decide) ?_ ?_ ?_ rfl ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · simp
  · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp
  · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
    have : (if r.seg.isSome = true then 1 else 0) ≤ 1 := by split <;> omega
    simp only [Field.size, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd _ N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    have hsz := ctx_size c w h1 hctx.w
    simp only [List.nil_append]
    rw [decode1_alu_rm_r, hsz, StateT.run_bind, ModRM.read_byte _ _ _ hrm.md (Nat.mod_lt _ (by decide)) hrm.rm,
      except_bind_ok]
    dsimp only
    rw [StateT.run_bind, rmGpr_read hrm hshape hctx.rmc _ dx hd _ _ rfl, except_bind_ok]
    dsimp only
    rw [regGpr_ofReg c s hsw _ _ hctx.r hctx.needs hctx.high]
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl []

end LeanX86Asm.Decode

namespace LeanX86Asm.Decode

open LeanX86Asm.Encode

theorem decode1_80 (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x80 :: rest) =
      (do
        let m ← ModRM.read
        let dst ← rmGpr c .W8 m
        let v ← leInt 1
        done c sized (.alu (AluOp.ofDigit m.reg)) .W8 [dst, .imm v]).run rest := rfl

theorem decode1_83 (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x83 :: rest) =
      (do
        let m ← ModRM.read
        let dst ← rmGpr c (c.size false) m
        let v ← leInt 1
        done c sized (.alu (AluOp.ofDigit m.reg)) (c.size false) [dst, .imm v]).run rest := rfl

theorem decode1_81 (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x81 :: rest) =
      (do
        let m ← ModRM.read
        let dst ← rmGpr c (c.size false) m
        let v ← Decode.immZ (c.size false)
        done c sized (.alu (AluOp.ofDigit m.reg)) (c.size false) [dst, .imm v]).run rest := rfl

theorem decode1_alu_acc (c : Ctx) (N : Nat) (op : AluOp) (w : Width) (k : Nat) (hk : k = 4 ∨ k = 5)
    (hw : (k = 4) = (w = .W8)) (rest : List UInt8) :
    (decode1 c N).run (UInt8.ofNat (op.digit * 8 + k) :: rest) =
      (do
        let v ← Decode.immZ (c.size (decide (w = Width.W8)))
        done c sized (.alu op) (c.size (decide (w = Width.W8)))
          [accOf (c.size (decide (w = Width.W8))), .imm v]).run rest := by
  rcases hk with rfl | rfl <;> cases w <;> simp at hw <;> cases op <;> rfl

/-- A generic r/m-and-immediate ALU form (`80`, `81`, `83`). -/
theorem inv_alu_rmi {op : AluOp} {w aw : Width} {lk : Bool} {dst : Arg Value} {v : Value}
    {o : UInt8} {f : Field} {r : RmEnc} {e : Encoding} {rd : D Int}
    (hc : Checked ⟨.alu op, w, aw, lk, false, false, [dst, .imm v]⟩)
    (hshape : (∃ x, dst = .reg x ∧ x.w = w) ∨ ∃ m, dst = .mem m)
    (hrm : RmOK dst r) (hf : ImmOK (.opsize w) v f rd)
    (hfs : f.size ≤ (if w = .W16 then 2 else 4))
    (he : withModRM { addr32 := decide (aw = .W32), opsize := (sizeBits w).1, lock := lk }
      (sizeBits w).2 [o] (.digit op.digit) r f = .ok e)
    (ho : isPfx o.toNat = false) (hrx : ¬(0x40 ≤ o.toNat ∧ o.toNat < 0x50))
    (hdec : ∀ c N rest, c.pfx.opsize = (sizeBits w).1 → c.w = (sizeBits w).2 →
      (decode1 c N).run (o :: rest) =
      (do
        let m ← ModRM.read
        let dst ← rmGpr c w m
        let v ← rd
        done c sized (.alu (AluOp.ofDigit m.reg)) w [dst, .imm v]).run rest) :
    Inverse false ⟨.alu op, w, aw, lk, false, false, [dst, .imm v]⟩ e := by
  refine inv_modrm he hrm rfl rfl rfl ho hrx ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · intro v' hv' hs
    simp at hv'
    rcases hv' with hv' | hv'
    · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> cases hv'
    · subst hv'; exact hf.sym hs
  · have := Prefixes.len_std (decide (aw = Width.W32)) (sizeBits w).1 lk
    have := seg_len_le r.seg
    simp only [List.length_cons, List.length_nil] at *
    cases w <;> simp [sizeBits] at hfs this ⊢ <;> split at this <;> split at this <;> omega
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    have hg := rmGpr_read hrm hshape hctx.rmc ((RegField.digit op.digit).num % 8) dx hd
      (dispVal r.disp dx) (immVal (immKind (.alu op) w) f ix) rfl (leBytes f.size ix)
    have hi' := hf.read ix hi []
    rw [List.append_nil] at hi'
    simp only [List.nil_append]
    rw [hdec c N _ h1 hctx.w, StateT.run_bind,
      ModRM.read_byte _ _ _ hrm.md (Nat.mod_lt _ (by decide)) hrm.rm, except_bind_ok]
    dsimp only
    rw [StateT.run_bind, hg, except_bind_ok]
    dsimp only
    rw [StateT.run_bind, hi', except_bind_ok]
    dsimp only
    rw [show (RegField.digit op.digit).num = op.digit from rfl, ofDigit_digit]
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl []

/-- The accumulator-and-immediate ALU forms (`04`/`05` + 8·op). -/
theorem inv_alu_acc {op : AluOp} {w aw : Width} {lk : Bool} {x : RegW} {v : Value} {k : Nat}
    {f : Field} (hk : k = 4 ∨ k = 5) (hkw : (k = 4) = (w = .W8))
    (hc : Checked ⟨.alu op, w, aw, lk, false, false, [.reg x, .imm v]⟩)
    (hx : isAcc x = true) (hxw : x.w = w)
    (hf : ImmOK (.opsize w) v f (Decode.immZ w)) (hfs : f.size ≤ (if w = .W16 then 2 else 4)) :
    Inverse false ⟨.alu op, w, aw, lk, false, false, [.reg x, .imm v]⟩
      (plain { addr32 := decide (aw = .W32), opsize := (sizeBits w).1, lock := lk } (sizeBits w).2
        [UInt8.ofNat (op.digit * 8 + k)] f) := by
  have hx := isAcc_eq hx hxw; subst hx
  have hko : (UInt8.ofNat (op.digit * 8 + k)).toNat = op.digit * 8 + k := by
    rcases hk with rfl | rfl <;> cases op <;> rfl
  refine inv_plain rfl rfl rfl ?_ ?_ (by simp) ?_ ?_ ?_
  · rcases hk with rfl | rfl <;> cases op <;> decide
  · rcases hk with rfl | rfl <;> cases op <;> decide
  · intro v' hv' hs
    simp at hv'; subst hv'; exact hf.sym hs
  · have := Prefixes.len_std (decide (aw = Width.W32)) (sizeBits w).1 lk
    simp only [List.length_cons, List.length_nil] at *
    cases w <;> simp [sizeBits] at hfs this ⊢ <;> split at this <;> split at this <;> omega
  · intro c hp hr dx ix hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hp]
    have h2 : c.w = (sizeBits w).2 := by simp only [Ctx.w, hr]; cases (sizeBits w).2 <;> rfl
    have hi' := hf.read ix hi []
    rw [List.append_nil] at hi'
    simp only [List.nil_append]
    rw [decode1_alu_acc c N op w k hk hkw, ctx_size c w h1 h2, StateT.run_bind, hi', except_bind_ok]
    dsimp only
    refine done_fill _ hc c sized _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ (by simp [sized]) ?_ (by simp [sized]) []
    all_goals (rw [hp]; try simp)

/-- The ALU forms with an immediate. -/
theorem inv_alu_imm {bs : BranchSize} {mv : Bool} {op : AluOp} {w aw : Width} {lk rp nt : Bool}
    {dst : Arg Value} {v : Value} {e : Encoding}
    (hc : Checked ⟨.alu op, w, aw, lk, rp, nt, [dst, .imm v]⟩)
    (h : encodeBody bs ⟨.alu op, w, aw, lk, rp, nt, [dst, .imm v]⟩ mv = .ok e) :
    Inverse false ⟨.alu op, w, aw, lk, rp, nt, [dst, .imm v]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody, bind_eq_ok] at h
  obtain ⟨dst', hdst, h⟩ := h
  obtain ⟨rfl, hshape⟩ := rmOf_ok hdst
  split at h
  · rename_i hw8; subst hw8
    obtain ⟨f, hf, h⟩ := bind_ok' h
    obtain ⟨hf, hfs⟩ := immZ_ok hf
    have hfs' : f.size ≤ (if Width.W8 = .W16 then 2 else 4) := by simp [hfs, immBytes]
    have hrmi := fun r (hr : encodeRm aw dst' = .ok r) he =>
      inv_alu_rmi (o := 0x80) (e := e) hc hshape (encodeRm_ok hr) hf hfs' he (by decide) (by decide)
        (fun c N rest _ _ => decode1_80 c N rest)
    rcases hshape with ⟨x, rfl, hxw⟩ | ⟨m, rfl⟩
    · simp only at h
      split at h
      · rename_i hacc
        obtain rfl : _ = e := Except.ok.inj h
        exact inv_alu_acc (Or.inl rfl) (by simp) hc hacc hxw hf hfs'
      · obtain ⟨r, hr, he⟩ := bind_ok' h
        exact hrmi r hr he
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨r, hr, he⟩ := bind_ok' h
      exact hrmi r hr he
  · rename_i hw8
    have hs : ∀ c : Ctx, c.pfx.opsize = (sizeBits w).1 → c.w = (sizeBits w).2 → c.size false = w :=
      fun c h1 h2 => by simpa [hw8] using ctx_size c w h1 h2
    split at h
    · rename_i hv
      obtain ⟨r, hr, h⟩ := bind_ok' h
      obtain ⟨f, hf, he⟩ := bind_ok' h
      obtain ⟨hf, hfs⟩ := imm8s_ok (w := w) hv hw8 hf
      refine inv_alu_rmi hc hshape (encodeRm_ok hr) hf (by rw [hfs]; split <;> omega) he (by decide)
        (by decide) (fun c N rest h1 h2 => ?_)
      rw [decode1_83, hs c h1 h2]
    · obtain ⟨f, hf, h⟩ := bind_ok' h
      obtain ⟨hf, hfs⟩ := immZ_ok hf
      have hfs' : f.size ≤ (if w = .W16 then 2 else 4) := by
        rw [hfs]; cases w <;> simp [immBytes] <;> contradiction
      have hrmi := fun r (hr : encodeRm aw dst' = .ok r) he =>
        inv_alu_rmi (o := 0x81) (e := e) hc hshape (encodeRm_ok hr) hf hfs' he (by decide) (by decide)
          (fun c N rest h1 h2 => by rw [decode1_81, hs c h1 h2])
      rcases hshape with ⟨x, rfl, hxw⟩ | ⟨m, rfl⟩
      · simp only at h
        split at h
        · rename_i hacc
          obtain rfl : _ = e := Except.ok.inj h
          exact inv_alu_acc (Or.inr rfl) (by simpa using hw8) hc hacc hxw hf hfs'
        · obtain ⟨r, hr, he⟩ := bind_ok' h
          exact hrmi r hr he
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨r, hr, he⟩ := bind_ok' h
        exact hrmi r hr he

theorem decode1_alu_r_rm (c : Ctx) (N : Nat) (op : AluOp) (w : Width) (rest : List UInt8) :
    (decode1 c N).run (opc8 w (UInt8.ofNat (op.digit * 8 + 2)) :: rest) =
      (do
        let m ← ModRM.read
        let src ← rmGpr c (c.size (decide (w = Width.W8))) m
        done c sized (.alu op) (c.size (decide (w = Width.W8)))
          [regGpr c (c.size (decide (w = Width.W8))) m, src]).run rest := by
  cases op <;> cases w <;> rfl

/-- The ALU form `reg, mem` (`02`/`03` + 8·op). -/
theorem inv_alu_r_m {bs : BranchSize} {mv : Bool} {op : AluOp} {w aw : Width} {lk rp nt : Bool}
    {d : RegW} {m : Encode.Mem Value} {e : Encoding}
    (hc : Checked ⟨.alu op, w, aw, lk, rp, nt, [.reg d, .mem m]⟩)
    (h : encodeBody bs ⟨.alu op, w, aw, lk, rp, nt, [.reg d, .mem m]⟩ mv = .ok e) :
    Inverse false ⟨.alu op, w, aw, lk, rp, nt, [.reg d, .mem m]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody, bind_eq_ok] at h
  obtain ⟨s, hs, r, hr, he⟩ := h
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  have hrm := encodeRm_ok hr
  have hshape : (∃ x, Arg.mem m = .reg x ∧ x.w = w) ∨ ∃ m', Arg.mem m = .mem m' := Or.inr ⟨m, rfl⟩
  refine inv_modrm he hrm rfl rfl rfl (by cases op <;> cases w <;> decide)
    (by cases op <;> cases w <;> decide) ?_ ?_ ?_ rfl ?_ ?_
  · intro m' hm; simp at hm; rw [hm]
  · rfl
  · simp
  · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    simp only [List.nil_append]
    rw [decode1_alu_r_rm, ctx_size c w h1 hctx.w]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

end LeanX86Asm.Decode
