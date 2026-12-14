/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Decode.Inverse.Alu

/-!
# The inverse theorem: the ModRM operation groups

`cmpxchg`, `cmpxchg16b`, group 3 (`unary`), `inc`/`dec`, `imul`, shifts, `shld`/`shrd`, bit
tests, bit scans, `bswap`, `cmov` and `set`.
-/

@[expose] public section

namespace X86Asm.Decode

open X86Asm.Encode

theorem grp_map_ok {ε α β} (f : α → β) (a : α) :
    (f <$> (Except.ok a : Except ε α)) = Except.ok (f a) := rfl

set_option hygiene false in
/-- `mr_tac` without the ModRM step: reads the operands, with the same hypothesis names, and
also an immediate mapped into an operand and a `pure` step. -/
macro "grp_ops" : tactic => `(tactic| (
  repeat (first
    | (rw [StateT.run_bind, rmGpr_read hrm hshape hctx.rmc _ dx hd _ _ rfl, except_bind_ok];
       dsimp only)
    | (rw [StateT.run_bind, rmMem_read hrm hctx.rmc _ dx hd _ _ rfl, except_bind_ok]; dsimp only)
    | (rw [StateT.run_bind, hf.read0 ix hi, except_bind_ok]; dsimp only)
    | (rw [StateT.run_bind, StateT.run_map, hf.read0 ix hi, grp_map_ok, except_bind_ok];
       dsimp only)
    | (rw [StateT.run_bind, StateT.run_pure, except_bind_ok]; dsimp only)
    | (rw [regGpr_ofReg c _ hsw _ _ hctx.r hctx.needs hctx.high]))))

theorem grp_dec_cmpxchg (c : Ctx) (N : Nat) (w : Width) (rest : List UInt8) :
    (decode1 c N).run (0x0F :: opc8 w 0xB0 :: rest) =
      (do
        let m ← ModRM.read
        let dst ← rmGpr c (c.size (decide (w = Width.W8))) m
        done c sized .cmpxchg (c.size (decide (w = Width.W8)))
          [dst, regGpr c (c.size (decide (w = Width.W8))) m]).run rest := by
  cases w <;> rfl

theorem inv_cmpxchg {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {dst : Arg Value} {s : RegW} {e : Encoding}
    (hc : Checked ⟨.cmpxchg, w, aw, lk, rp, nt, [dst, .reg s]⟩)
    (h : encodeBody bs ⟨.cmpxchg, w, aw, lk, rp, nt, [dst, .reg s]⟩ mv = .ok e) :
    Inverse false ⟨.cmpxchg, w, aw, lk, rp, nt, [dst, .reg s]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody, bind_eq_ok] at h
  obtain ⟨s', hs, dst', hdst, r, hr, he⟩ := h
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  obtain ⟨rfl, hshape⟩ := rmOf_ok hdst
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp
  · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    rw [List.singleton_append, grp_dec_cmpxchg, ctx_size c w h1 hctx.w]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

theorem grp_dec_incdec (c : Ctx) (N : Nat) (w : Width) (rest : List UInt8) :
    (decode1 c N).run (opc8 w 0xFE :: rest) =
      (do
        let m ← ModRM.read
        match (opc8 w 0xFE).toNat, m.reg with
        | _, 0 | _, 1 =>
          done c sized (if m.reg = 0 then .inc else .dec) (c.size (decide (w = Width.W8)))
            [← rmGpr c (c.size (decide (w = Width.W8))) m]
        | 0xFF, 2 => done c {} .call .W64 [← rmGpr c .W64 m]
        | 0xFF, 4 => done c {} .jmp .W64 [← rmGpr c .W64 m]
        | 0xFF, 6 => done c { opsize := true } .push c.size64 [← rmGpr c c.size64 m]
        | _, _ => fail "an unsupported FE/FF form").run rest := by
  cases w <;> rfl

theorem inv_inc {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {dst : Arg Value} {e : Encoding}
    (hc : Checked ⟨.inc, w, aw, lk, rp, nt, [dst]⟩)
    (h : encodeBody bs ⟨.inc, w, aw, lk, rp, nt, [dst]⟩ mv = .ok e) :
    Inverse false ⟨.inc, w, aw, lk, rp, nt, [dst]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody, bind_eq_ok] at h
  obtain ⟨dst', hdst, r, hr, he⟩ := h
  obtain ⟨rfl, hshape⟩ := rmOf_ok hdst
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by cases w <;> decide) (by cases w <;> decide) ?_ rfl ?_ rfl
    ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp
  · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    rw [List.nil_append, grp_dec_incdec, ctx_size c w h1 hctx.w]
    rw [StateT.run_bind, ModRM.read_byte _ _ _ hrm.md (Nat.mod_lt _ (by decide)) hrm.rm,
      except_bind_ok]
    simp only [RegField.digit, Nat.zero_mod, ↓reduceIte]
    grp_ops
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

theorem inv_dec {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {dst : Arg Value} {e : Encoding}
    (hc : Checked ⟨.dec, w, aw, lk, rp, nt, [dst]⟩)
    (h : encodeBody bs ⟨.dec, w, aw, lk, rp, nt, [dst]⟩ mv = .ok e) :
    Inverse false ⟨.dec, w, aw, lk, rp, nt, [dst]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody, bind_eq_ok] at h
  obtain ⟨dst', hdst, r, hr, he⟩ := h
  obtain ⟨rfl, hshape⟩ := rmOf_ok hdst
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by cases w <;> decide) (by cases w <;> decide) ?_ rfl ?_ rfl
    ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp
  · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    rw [List.nil_append, grp_dec_incdec, ctx_size c w h1 hctx.w]
    rw [StateT.run_bind, ModRM.read_byte _ _ _ hrm.md (Nat.mod_lt _ (by decide)) hrm.rm,
      except_bind_ok]
    simp only [RegField.digit, Nat.one_mod, show ¬((1 : Nat) = 0) by decide, ↓reduceIte]
    grp_ops
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

theorem grp_dec_unary (c : Ctx) (N : Nat) (w : Width) (rest : List UInt8) :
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

theorem grp_unary_ne (op : UnOp) : (op.digit % 8 = 0) = False := by cases op <;> decide

theorem grp_unaryOf (op : UnOp) : unaryOf (op.digit % 8) = pure op := by cases op <;> rfl

theorem inv_unary {bs : BranchSize} {mv : Bool} {op : UnOp} {w aw : Width} {lk rp nt : Bool}
    {dst : Arg Value} {e : Encoding}
    (hc : Checked ⟨.unary op, w, aw, lk, rp, nt, [dst]⟩)
    (h : encodeBody bs ⟨.unary op, w, aw, lk, rp, nt, [dst]⟩ mv = .ok e) :
    Inverse false ⟨.unary op, w, aw, lk, rp, nt, [dst]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody, bind_eq_ok] at h
  obtain ⟨dst', hdst, r, hr, he⟩ := h
  obtain ⟨rfl, hshape⟩ := rmOf_ok hdst
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by cases w <;> decide) (by cases w <;> decide) ?_ rfl ?_ rfl
    ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp
  · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    rw [List.nil_append, grp_dec_unary, ctx_size c w h1 hctx.w]
    rw [StateT.run_bind, ModRM.read_byte _ _ _ hrm.md (Nat.mod_lt _ (by decide)) hrm.rm,
      except_bind_ok]
    simp only [RegField.digit, grp_unary_ne, ↓reduceIte, grp_unaryOf, pure_bind]
    grp_ops
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

set_option maxRecDepth 8000 in
theorem grp_dec_set (c : Ctx) (N : Nat) (cc : CondCode) (rest : List UInt8) :
    (decode1 c N).run (0x0F :: (0x90 + UInt8.ofNat cc.num) :: rest) =
      (do
        let m ← ModRM.read
        unless m.reg = 0 do fail "setcc with a nonzero ModRM.reg"
        done c {} (.set cc) .W8 [← rmGpr c .W8 m]).run rest := by
  cases cc <;> rfl

theorem inv_set {bs : BranchSize} {mv : Bool} {cc : CondCode} {w aw : Width} {lk rp nt : Bool}
    {dst : Arg Value} {e : Encoding}
    (hc : Checked ⟨.set cc, w, aw, lk, rp, nt, [dst]⟩)
    (h : encodeBody bs ⟨.set cc, w, aw, lk, rp, nt, [dst]⟩ mv = .ok e) :
    Inverse false ⟨.set cc, w, aw, lk, rp, nt, [dst]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  cases w
  case W16 | W32 | W64 => simp only [encodeBody] at h; cases h
  simp only [encodeBody] at h
  obtain ⟨dst', hdst, h⟩ := bind_ok' h
  obtain ⟨r, hr, he⟩ := bind_ok' h
  obtain ⟨rfl, hshape⟩ := rmOf_ok hdst
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp
  · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits Width.W8).1 lk false
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    rw [List.singleton_append, grp_dec_set]
    rw [StateT.run_bind, ModRM.read_byte _ _ _ hrm.md (Nat.mod_lt _ (by decide)) hrm.rm,
      except_bind_ok]
    simp only [RegField.digit, Nat.zero_mod, ↓reduceIte]
    grp_ops
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sizeBits]) (by simp)
      (by simp [sizeBits]) _ _ _ rfl _

theorem grp_need16 {α} {w : Width} {x : EncodeError} {f : Unit → Except EncodeError α} {b : α}
    (h : Except.bind (if w = .W8 then .error x else pure ()) f = .ok b) :
    w ≠ .W8 ∧ f () = .ok b := by
  by_cases hw : w = .W8
  · simp only [hw, ↓reduceIte] at h; cases h
  · simp only [hw, ↓reduceIte] at h; exact ⟨hw, h⟩

theorem grp_size_false {c : Ctx} {w : Width} (hw : w ≠ .W8) (h1 : c.pfx.opsize = (sizeBits w).1)
    (h2 : c.w = (sizeBits w).2) : c.size false = w := by
  simpa [hw] using ctx_size c w h1 h2

theorem grp_dec_imul2 (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x0F :: 0xAF :: rest) =
      (do
        let m ← ModRM.read
        let src ← rmGpr c (c.size false) m
        done c sized .imul2 (c.size false) [regGpr c (c.size false) m, src]).run rest := rfl

theorem inv_imul2 {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {d : RegW} {src : Arg Value} {e : Encoding}
    (hc : Checked ⟨.imul2, w, aw, lk, rp, nt, [.reg d, src]⟩)
    (h : encodeBody bs ⟨.imul2, w, aw, lk, rp, nt, [.reg d, src]⟩ mv = .ok e) :
    Inverse false ⟨.imul2, w, aw, lk, rp, nt, [.reg d, src]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody] at h
  obtain ⟨hw8, h⟩ := grp_need16 h
  obtain ⟨d', hs, h⟩ := bind_ok' h
  obtain ⟨src', hsrc, h⟩ := bind_ok' h
  obtain ⟨r, hr, he⟩ := bind_ok' h
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  obtain ⟨rfl, hshape⟩ := rmOf_ok hsrc
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp
  · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    rw [List.singleton_append, grp_dec_imul2, grp_size_false hw8 h1 hctx.w]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

set_option maxRecDepth 8000 in
theorem grp_dec_cmov (c : Ctx) (N : Nat) (cc : CondCode) (rest : List UInt8) :
    (decode1 c N).run (0x0F :: (0x40 + UInt8.ofNat cc.num) :: rest) =
      (do
        let m ← ModRM.read
        let src ← rmGpr c (c.size false) m
        done c sized (.cmov cc) (c.size false) [regGpr c (c.size false) m, src]).run rest := by
  cases cc <;> rfl

theorem inv_cmov {bs : BranchSize} {mv : Bool} {cc : CondCode} {w aw : Width} {lk rp nt : Bool}
    {d : RegW} {src : Arg Value} {e : Encoding}
    (hc : Checked ⟨.cmov cc, w, aw, lk, rp, nt, [.reg d, src]⟩)
    (h : encodeBody bs ⟨.cmov cc, w, aw, lk, rp, nt, [.reg d, src]⟩ mv = .ok e) :
    Inverse false ⟨.cmov cc, w, aw, lk, rp, nt, [.reg d, src]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody] at h
  obtain ⟨hw8, h⟩ := grp_need16 h
  obtain ⟨d', hs, h⟩ := bind_ok' h
  obtain ⟨src', hsrc, h⟩ := bind_ok' h
  obtain ⟨r, hr, he⟩ := bind_ok' h
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  obtain ⟨rfl, hshape⟩ := rmOf_ok hsrc
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp
  · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    rw [List.singleton_append, grp_dec_cmov, grp_size_false hw8 h1 hctx.w]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

theorem grp_dec_cx16 (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x0F :: 0xC7 :: rest) =
      (do
        let m ← ModRM.read
        unless m.reg = 1 ∧ c.w do fail "cmpxchg8b or another 0F C7 form"
        done c { w := true } .cmpxchg16b .W64 [← rmMem c m]).run rest := rfl

theorem inv_cmpxchg16b {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {m : Encode.Mem Value} {e : Encoding}
    (hc : Checked ⟨.cmpxchg16b, w, aw, lk, rp, nt, [.mem m]⟩)
    (h : encodeBody bs ⟨.cmpxchg16b, w, aw, lk, rp, nt, [.mem m]⟩ mv = .ok e) :
    Inverse false ⟨.cmpxchg16b, w, aw, lk, rp, nt, [.mem m]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  have hw := hc.sizeless rfl
  simp only at hn hrp hw
  subst hn hrp hw
  simp only [encodeBody] at h
  obtain ⟨r, hr, he⟩ := bind_ok' h
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
  · intro m' hm; simp at hm; rw [hm]
  · simp
  · have := Prefixes.len_basic (decide (aw = Width.W32)) false lk false
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    rw [List.singleton_append, grp_dec_cx16]
    rw [StateT.run_bind, ModRM.read_byte _ _ _ hrm.md (Nat.mod_lt _ (by decide)) hrm.rm,
      except_bind_ok]
    simp only [RegField.digit, Nat.one_mod, hctx.w, and_self, ↓reduceIte]
    grp_ops
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp) (by simp) (by simp) _ _ _
      rfl _

set_option maxRecDepth 8000 in
theorem grp_dec_bt_r (c : Ctx) (N : Nat) (op : BtOp) (rest : List UInt8) :
    (decode1 c N).run (0x0F :: (0xA3 + UInt8.ofNat ((op.digit - 4) * 8)) :: rest) =
      (do
        let m ← ModRM.read
        let dst ← rmGpr c (c.size false) m
        done c sized (.bt op) (c.size false) [dst, regGpr c (c.size false) m]).run rest := by
  cases op <;> rfl

theorem inv_bt_r {bs : BranchSize} {mv : Bool} {op : BtOp} {w aw : Width} {lk rp nt : Bool}
    {dst : Arg Value} {s : RegW} {e : Encoding}
    (hc : Checked ⟨.bt op, w, aw, lk, rp, nt, [dst, .reg s]⟩)
    (h : encodeBody bs ⟨.bt op, w, aw, lk, rp, nt, [dst, .reg s]⟩ mv = .ok e) :
    Inverse false ⟨.bt op, w, aw, lk, rp, nt, [dst, .reg s]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody] at h
  obtain ⟨hw8, h⟩ := grp_need16 h
  obtain ⟨s', hs, h⟩ := bind_ok' h
  obtain ⟨dst', hdst, h⟩ := bind_ok' h
  obtain ⟨r, hr, he⟩ := bind_ok' h
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  obtain ⟨rfl, hshape⟩ := rmOf_ok hdst
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp
  · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    rw [List.singleton_append, grp_dec_bt_r, grp_size_false hw8 h1 hctx.w]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

theorem grp_dec_bt_i (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x0F :: 0xBA :: rest) =
      (do
        let m ← ModRM.read
        unless 4 ≤ m.reg do fail "0F BA /0-/3"
        let dst ← rmGpr c (c.size false) m
        done c sized (.bt (BtOp.ofDigit m.reg)) (c.size false) [dst, .imm (← leU 1)]).run rest := rfl

theorem grp_bt_le (op : BtOp) : (4 ≤ op.digit % 8) = True := by cases op <;> decide

theorem grp_bt_of (op : BtOp) : BtOp.ofDigit (op.digit % 8) = op := by cases op <;> rfl

theorem inv_bt_i {bs : BranchSize} {mv : Bool} {op : BtOp} {w aw : Width} {lk rp nt : Bool}
    {dst : Arg Value} {v : Value} {e : Encoding}
    (hc : Checked ⟨.bt op, w, aw, lk, rp, nt, [dst, .imm v]⟩)
    (h : encodeBody bs ⟨.bt op, w, aw, lk, rp, nt, [dst, .imm v]⟩ mv = .ok e) :
    Inverse false ⟨.bt op, w, aw, lk, rp, nt, [dst, .imm v]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody] at h
  obtain ⟨hw8, h⟩ := grp_need16 h
  obtain ⟨dst', hdst, h⟩ := bind_ok' h
  obtain ⟨r, hr, h⟩ := bind_ok' h
  obtain ⟨f, hf, he⟩ := bind_ok' h
  obtain ⟨hf, hfs⟩ := immU8_ok hf
  obtain ⟨rfl, hshape⟩ := rmOf_ok hdst
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · intro v' hv' hs
    simp at hv'
    rcases hv' with hv' | hv'
    · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> cases hv'
    · subst hv'; exact hf.sym hs
  · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
    have := seg_len_le r.seg
    simp only [hfs, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    rw [List.singleton_append, grp_dec_bt_i, grp_size_false hw8 h1 hctx.w]
    rw [StateT.run_bind, ModRM.read_byte _ _ _ hrm.md (Nat.mod_lt _ (by decide)) hrm.rm,
      except_bind_ok]
    simp only [RegField.digit, grp_bt_le, ↓reduceIte, grp_bt_of]
    grp_ops
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

/-- The `F3` prefix and opcode byte of a bit scan, as `encodeBody` picks them. -/
def grp_scanRep : ScanOp → Option RepPfx
  | .bsf | .bsr => none | _ => some .f3

def grp_scanByte : ScanOp → UInt8
  | .bsf => 0xBC | .bsr => 0xBD | .popcnt => 0xB8 | .lzcnt => 0xBD | .tzcnt => 0xBC

def grp_scanPfx (aw w : Width) (lk : Bool) (op : ScanOp) : Prefixes :=
  { addr32 := decide (aw = Width.W32), opsize := (sizeBits w).1, lock := lk, rep := grp_scanRep op }

theorem grp_dec_scan (c : Ctx) (N : Nat) (op : ScanOp) (hrep : c.pfx.rep = grp_scanRep op)
    (rest : List UInt8) :
    (decode1 c N).run (0x0F :: grp_scanByte op :: rest) =
      (do
        let m ← ModRM.read
        done c { sized with rep := true } (.scan op) (c.size false)
          [regGpr c (c.size false) m, ← rmGpr c (c.size false) m]).run rest := by
  obtain ⟨⟨seg, a32, os, lock, rep, cs, e66, ntr⟩, rex⟩ := c
  simp only at hrep
  subst hrep
  cases op <;> rfl

theorem grp_len_rep (a o l : Bool) (rp : Option RepPfx) :
    ({ addr32 := a, opsize := o, lock := l, rep := rp } : Prefixes).bytes.length ≤ 4 := by
  rcases rp with _ | _ | _ <;> cases a <;> cases o <;> cases l <;> decide

theorem inv_scan {bs : BranchSize} {mv : Bool} {op : ScanOp} {w aw : Width} {lk rp nt : Bool}
    {d : RegW} {src : Arg Value} {e : Encoding}
    (hc : Checked ⟨.scan op, w, aw, lk, rp, nt, [.reg d, src]⟩)
    (h : encodeBody bs ⟨.scan op, w, aw, lk, rp, nt, [.reg d, src]⟩ mv = .ok e) :
    Inverse false ⟨.scan op, w, aw, lk, rp, nt, [.reg d, src]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody] at h
  obtain ⟨hw8, h⟩ := grp_need16 h
  obtain ⟨d', hs, h⟩ := bind_ok' h
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  have h' : (do
      let src ← rmOf w src
      let r ← encodeRm aw src
      withModRM (grp_scanPfx aw w lk op) (sizeBits w).2 [0x0F, grp_scanByte op] (.ofReg d) r :
      Except EncodeError Encoding) = .ok e := by
    cases op <;> exact h
  clear h
  obtain ⟨src', hsrc, h⟩ := bind_ok' h'
  obtain ⟨r, hr, he⟩ := bind_ok' h
  obtain ⟨rfl, hshape⟩ := rmOf_ok hsrc
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by cases op <;> decide) (by cases op <;> decide) ?_ rfl ?_
    rfl ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp
  · have : (grp_scanPfx aw w lk op).bytes.length ≤ 4 :=
      grp_len_rep (decide (aw = Width.W32)) (sizeBits w).1 lk (grp_scanRep op)
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]; rfl
    have h2 : c.pfx.rep = grp_scanRep op := by rw [hctx.pfx]; rfl
    rw [List.singleton_append, grp_dec_scan c N op h2, grp_size_false hw8 h1 hctx.w]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

theorem grp_dec_shift_cl (c : Ctx) (N : Nat) (w : Width) (rest : List UInt8) :
    (decode1 c N).run (opc8 w 0xD2 :: rest) =
      (do
        let m ← ModRM.read
        let op ← shiftOf m.reg
        let dst ← rmGpr c (c.size (decide (w = Width.W8))) m
        let cnt ← (pure clReg : D (Arg Int))
        done c sized (.shift op) (c.size (decide (w = Width.W8))) [dst, cnt]).run rest := by
  cases w <;> rfl

theorem grp_dec_shift_1 (c : Ctx) (N : Nat) (w : Width) (rest : List UInt8) :
    (decode1 c N).run (opc8 w 0xD0 :: rest) =
      (do
        let m ← ModRM.read
        let op ← shiftOf m.reg
        let dst ← rmGpr c (c.size (decide (w = Width.W8))) m
        let cnt ← (pure (.imm 1) : D (Arg Int))
        done c sized (.shift op) (c.size (decide (w = Width.W8))) [dst, cnt]).run rest := by
  cases w <;> rfl

theorem grp_dec_shift_i (c : Ctx) (N : Nat) (w : Width) (rest : List UInt8) :
    (decode1 c N).run (opc8 w 0xC0 :: rest) =
      (do
        let m ← ModRM.read
        let op ← shiftOf m.reg
        let dst ← rmGpr c (c.size (decide (w = Width.W8))) m
        let cnt ← Arg.imm <$> leU 1
        done c sized (.shift op) (c.size (decide (w = Width.W8))) [dst, cnt]).run rest := by
  cases w <;> rfl

theorem grp_shiftOf (op : ShiftOp) : shiftOf (op.digit % 8) = pure op := by cases op <;> rfl

theorem inv_shift_cl {bs : BranchSize} {mv : Bool} {op : ShiftOp} {w aw : Width}
    {lk rp nt : Bool} {dst : Arg Value} {cr : RegW} {e : Encoding}
    (hc : Checked ⟨.shift op, w, aw, lk, rp, nt, [dst, .reg cr]⟩)
    (h : encodeBody bs ⟨.shift op, w, aw, lk, rp, nt, [dst, .reg cr]⟩ mv = .ok e) :
    Inverse false ⟨.shift op, w, aw, lk, rp, nt, [dst, .reg cr]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  by_cases hcl : cr = ⟨.W8, .low .rcx .W8⟩
  case neg => simp only [encodeBody, hcl] at h; cases h
  subst hcl
  simp only [encodeBody] at h
  obtain ⟨dst', hdst, h⟩ := bind_ok' h
  obtain ⟨r, hr, he⟩ := bind_ok' h
  obtain ⟨rfl, hshape⟩ := rmOf_ok hdst
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by cases w <;> decide) (by cases w <;> decide) ?_ rfl ?_ rfl
    ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp
  · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    rw [List.nil_append, grp_dec_shift_cl, ctx_size c w h1 hctx.w]
    rw [StateT.run_bind, ModRM.read_byte _ _ _ hrm.md (Nat.mod_lt _ (by decide)) hrm.rm,
      except_bind_ok]
    simp only [RegField.digit, grp_shiftOf, pure_bind]
    grp_ops
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

theorem inv_shift_imm {bs : BranchSize} {mv : Bool} {op : ShiftOp} {w aw : Width}
    {lk rp nt : Bool} {dst : Arg Value} {v : Value} {e : Encoding}
    (hc : Checked ⟨.shift op, w, aw, lk, rp, nt, [dst, .imm v]⟩)
    (h : encodeBody bs ⟨.shift op, w, aw, lk, rp, nt, [dst, .imm v]⟩ mv = .ok e) :
    Inverse false ⟨.shift op, w, aw, lk, rp, nt, [dst, .imm v]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody] at h
  obtain ⟨dst', hdst, h⟩ := bind_ok' h
  obtain ⟨r, hr, h⟩ := bind_ok' h
  obtain ⟨rfl, hshape⟩ := rmOf_ok hdst
  have hrm := encodeRm_ok hr
  split at h
  · rename_i hv1
    subst hv1
    refine inv_modrm h hrm rfl rfl rfl (by cases w <;> decide) (by cases w <;> decide) ?_ rfl ?_ rfl
      ?_ ?_
    · intro m hm; simp at hm; exact hm.symm
    · intro v' hv' hs; simp at hv'
      rcases hv' with hv' | hv'
      · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> cases hv'
      · subst hv'; cases hs
    · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
      have := seg_len_le r.seg
      simp only [Field.size_none, List.length_cons, List.length_nil] at *
      omega
    · intro c hctx dx ix hd hi N
      have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
      rw [List.nil_append, grp_dec_shift_1, ctx_size c w h1 hctx.w]
      rw [StateT.run_bind, ModRM.read_byte _ _ _ hrm.md (Nat.mod_lt _ (by decide)) hrm.rm,
        except_bind_ok]
      simp only [RegField.digit, grp_shiftOf, pure_bind]
      rw [StateT.run_bind, rmGpr_read hrm hshape hctx.rmc _ dx hd (dispVal r.disp dx)
        (immVal (immKind (.shift op) w) .none ix) rfl, except_bind_ok]
      dsimp only
      grp_ops
      exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
        (by simp [sized]) _ _ _ (by simp [immVal, immKind, ImmKind.canon, Arg.fill]) _
  · obtain ⟨f, hf, he⟩ := bind_ok' h
    obtain ⟨hf, hfs⟩ := immU8_ok hf
    refine inv_modrm he hrm rfl rfl rfl (by cases w <;> decide) (by cases w <;> decide) ?_ rfl ?_
      rfl ?_ ?_
    · intro m hm; simp at hm; exact hm.symm
    · intro v' hv' hs
      simp at hv'
      rcases hv' with hv' | hv'
      · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> cases hv'
      · subst hv'; exact hf.sym hs
    · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
      have := seg_len_le r.seg
      simp only [hfs, List.length_cons, List.length_nil] at *
      omega
    · intro c hctx dx ix hd hi N
      have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
      rw [List.nil_append, grp_dec_shift_i, ctx_size c w h1 hctx.w]
      rw [StateT.run_bind, ModRM.read_byte _ _ _ hrm.md (Nat.mod_lt _ (by decide)) hrm.rm,
        except_bind_ok]
      simp only [RegField.digit, grp_shiftOf, pure_bind]
      grp_ops
      exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
        (by simp [sized]) _ _ _ rfl _

theorem grp_dec_shld_i (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x0F :: 0xA4 :: rest) =
      (do
        let m ← ModRM.read
        let dst ← rmGpr c (c.size false) m
        let cnt ← Arg.imm <$> leU 1
        done c sized .shld (c.size false) [dst, regGpr c (c.size false) m, cnt]).run rest := rfl

theorem grp_dec_shld_cl (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x0F :: 0xA5 :: rest) =
      (do
        let m ← ModRM.read
        let dst ← rmGpr c (c.size false) m
        let cnt ← (pure clReg : D (Arg Int))
        done c sized .shld (c.size false) [dst, regGpr c (c.size false) m, cnt]).run rest := rfl

theorem grp_dec_shrd_i (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x0F :: 0xAC :: rest) =
      (do
        let m ← ModRM.read
        let dst ← rmGpr c (c.size false) m
        let cnt ← Arg.imm <$> leU 1
        done c sized .shrd (c.size false) [dst, regGpr c (c.size false) m, cnt]).run rest := rfl

theorem grp_dec_shrd_cl (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x0F :: 0xAD :: rest) =
      (do
        let m ← ModRM.read
        let dst ← rmGpr c (c.size false) m
        let cnt ← (pure clReg : D (Arg Int))
        done c sized .shrd (c.size false) [dst, regGpr c (c.size false) m, cnt]).run rest := rfl

theorem inv_shld {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {dst : Arg Value} {s : RegW} {cnt : Arg Value} {e : Encoding}
    (hc : Checked ⟨.shld, w, aw, lk, rp, nt, [dst, .reg s, cnt]⟩)
    (h : encodeBody bs ⟨.shld, w, aw, lk, rp, nt, [dst, .reg s, cnt]⟩ mv = .ok e) :
    Inverse false ⟨.shld, w, aw, lk, rp, nt, [dst, .reg s, cnt]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody] at h
  obtain ⟨hw8, h⟩ := grp_need16 h
  obtain ⟨s', hs, h⟩ := bind_ok' h
  obtain ⟨dst', hdst, h⟩ := bind_ok' h
  obtain ⟨r, hr, h⟩ := bind_ok' h
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  obtain ⟨rfl, hshape⟩ := rmOf_ok hdst
  have hrm := encodeRm_ok hr
  simp only [↓reduceIte, UInt8.reduceAdd] at h
  cases cnt with
  | reg cr =>
    by_cases hcl : cr = ⟨.W8, .low .rcx .W8⟩
    case neg => simp only [hcl, ↓reduceIte] at h; cases h
    subst hcl
    simp only [↓reduceIte] at h
    refine inv_modrm h hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
    · intro m hm; simp at hm; exact hm.symm
    · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp
    · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
      have := seg_len_le r.seg
      simp only [Field.size_none, List.length_cons, List.length_nil] at *
      omega
    · intro c hctx dx ix hd hi N
      have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
      rw [List.singleton_append, grp_dec_shld_cl, grp_size_false hw8 h1 hctx.w]
      mr_tac
      grp_ops
      exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
        (by simp [sized]) _ _ _ rfl _
  | imm v =>
    obtain ⟨f, hf, he⟩ := bind_ok' h
    obtain ⟨hf, hfs⟩ := immU8_ok hf
    refine inv_modrm he hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
    · intro m hm; simp at hm; exact hm.symm
    · intro v' hv' hs
      simp at hv'
      rcases hv' with hv' | hv'
      · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> cases hv'
      · subst hv'; exact hf.sym hs
    · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
      have := seg_len_le r.seg
      simp only [hfs, List.length_cons, List.length_nil] at *
      omega
    · intro c hctx dx ix hd hi N
      have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
      rw [List.singleton_append, grp_dec_shld_i, grp_size_false hw8 h1 hctx.w]
      mr_tac
      grp_ops
      exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
        (by simp [sized]) _ _ _ rfl _
  | mem _ => cases h
  | xmm _ => cases h

theorem inv_shrd {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {dst : Arg Value} {s : RegW} {cnt : Arg Value} {e : Encoding}
    (hc : Checked ⟨.shrd, w, aw, lk, rp, nt, [dst, .reg s, cnt]⟩)
    (h : encodeBody bs ⟨.shrd, w, aw, lk, rp, nt, [dst, .reg s, cnt]⟩ mv = .ok e) :
    Inverse false ⟨.shrd, w, aw, lk, rp, nt, [dst, .reg s, cnt]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody] at h
  obtain ⟨hw8, h⟩ := grp_need16 h
  obtain ⟨s', hs, h⟩ := bind_ok' h
  obtain ⟨dst', hdst, h⟩ := bind_ok' h
  obtain ⟨r, hr, h⟩ := bind_ok' h
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  obtain ⟨rfl, hshape⟩ := rmOf_ok hdst
  have hrm := encodeRm_ok hr
  simp only [reduceCtorEq, ↓reduceIte, UInt8.reduceAdd] at h
  cases cnt with
  | reg cr =>
    by_cases hcl : cr = ⟨.W8, .low .rcx .W8⟩
    case neg => simp only [hcl, ↓reduceIte] at h; cases h
    subst hcl
    simp only [↓reduceIte] at h
    refine inv_modrm h hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
    · intro m hm; simp at hm; exact hm.symm
    · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp
    · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
      have := seg_len_le r.seg
      simp only [Field.size_none, List.length_cons, List.length_nil] at *
      omega
    · intro c hctx dx ix hd hi N
      have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
      rw [List.singleton_append, grp_dec_shrd_cl, grp_size_false hw8 h1 hctx.w]
      mr_tac
      grp_ops
      exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
        (by simp [sized]) _ _ _ rfl _
  | imm v =>
    obtain ⟨f, hf, he⟩ := bind_ok' h
    obtain ⟨hf, hfs⟩ := immU8_ok hf
    refine inv_modrm he hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
    · intro m hm; simp at hm; exact hm.symm
    · intro v' hv' hs
      simp at hv'
      rcases hv' with hv' | hv'
      · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> cases hv'
      · subst hv'; exact hf.sym hs
    · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
      have := seg_len_le r.seg
      simp only [hfs, List.length_cons, List.length_nil] at *
      omega
    · intro c hctx dx ix hd hi N
      have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
      rw [List.singleton_append, grp_dec_shrd_i, grp_size_false hw8 h1 hctx.w]
      mr_tac
      grp_ops
      exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
        (by simp [sized]) _ _ _ rfl _
  | mem _ => cases h
  | xmm _ => cases h

theorem grp_dec_imul3_8 (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x6B :: rest) =
      (do
        let m ← ModRM.read
        let src ← rmGpr c (c.size false) m
        let v ← leInt 1
        done c sized .imul3 (c.size false) [regGpr c (c.size false) m, src, .imm v]).run rest := rfl

theorem grp_dec_imul3_z (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x69 :: rest) =
      (do
        let m ← ModRM.read
        let src ← rmGpr c (c.size false) m
        let v ← Decode.immZ (c.size false)
        done c sized .imul3 (c.size false) [regGpr c (c.size false) m, src, .imm v]).run rest := rfl

/-- The two `imul` forms with an immediate (`6B`, `69`). -/
theorem grp_inv_imul3 {w aw : Width} {lk : Bool} {d : RegW} {src : Arg Value} {v : Value}
    {o : UInt8} {f : Field} {r : RmEnc} {e : Encoding} {rd : D Int}
    (hc : Checked ⟨.imul3, w, aw, lk, false, false, [.reg d, src, .imm v]⟩)
    (hw8 : w ≠ .W8) (hsw : d.w = w)
    (hshape : (∃ x, src = .reg x ∧ x.w = w) ∨ ∃ m, src = .mem m)
    (hrm : RmOK src r) (hf : ImmOK (.opsize w) v f rd)
    (hfs : f.size ≤ (if w = .W16 then 2 else 4))
    (he : withModRM { addr32 := decide (aw = .W32), opsize := (sizeBits w).1, lock := lk }
      (sizeBits w).2 [o] (.ofReg d) r f = .ok e)
    (ho : isPfx o.toNat = false) (hrx : ¬(0x40 ≤ o.toNat ∧ o.toNat < 0x50))
    (hdec : ∀ c N rest, c.pfx.opsize = (sizeBits w).1 → c.w = (sizeBits w).2 →
      (decode1 c N).run (o :: rest) =
      (do
        let m ← ModRM.read
        let src ← rmGpr c w m
        let v ← rd
        done c sized .imul3 w [regGpr c w m, src, .imm v]).run rest) :
    Inverse false ⟨.imul3, w, aw, lk, false, false, [.reg d, src, .imm v]⟩ e := by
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
    rw [List.nil_append, hdec c N _ h1 hctx.w]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

theorem inv_imul3 {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {d : RegW} {src : Arg Value} {v : Value} {e : Encoding}
    (hc : Checked ⟨.imul3, w, aw, lk, rp, nt, [.reg d, src, .imm v]⟩)
    (h : encodeBody bs ⟨.imul3, w, aw, lk, rp, nt, [.reg d, src, .imm v]⟩ mv = .ok e) :
    Inverse false ⟨.imul3, w, aw, lk, rp, nt, [.reg d, src, .imm v]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody] at h
  obtain ⟨hw8, h⟩ := grp_need16 h
  obtain ⟨d', hs, h⟩ := bind_ok' h
  obtain ⟨src', hsrc, h⟩ := bind_ok' h
  obtain ⟨r, hr, h⟩ := bind_ok' h
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  obtain ⟨rfl, hshape⟩ := rmOf_ok hsrc
  have hrm := encodeRm_ok hr
  split at h
  · rename_i hv
    obtain ⟨f, hf, he⟩ := bind_ok' h
    obtain ⟨hf, hfs⟩ := imm8s_ok (w := w) hv hw8 hf
    exact grp_inv_imul3 hc hw8 hsw hshape hrm hf (by rw [hfs]; split <;> omega) he (by decide)
      (by decide) (fun c N rest h1 h2 => by rw [grp_dec_imul3_8, grp_size_false hw8 h1 h2])
  · obtain ⟨f, hf, he⟩ := bind_ok' h
    obtain ⟨hf, hfs⟩ := immZ_ok hf
    have hfs' : f.size ≤ (if w = .W16 then 2 else 4) := by
      rw [hfs]; cases w <;> simp [immBytes] <;> contradiction
    exact grp_inv_imul3 hc hw8 hsw hshape hrm hf hfs' he (by decide)
      (by decide) (fun c N rest h1 h2 => by rw [grp_dec_imul3_z, grp_size_false hw8 h1 h2])

set_option maxRecDepth 8000 in
theorem grp_dec_bswap (c : Ctx) (N : Nat) (k : Nat) (hk : k < 8) (rest : List UInt8) :
    (decode1 c N).run (0x0F :: (0xC8 + UInt8.ofNat k) :: rest) =
      (do
        let w := c.size false
        if w = Width.W16 then fail "a 16-bit bswap"
        done c sized .bswap w [.reg (regOfNum w (k + c.b) c.hasRex)]).run rest := by
  match k, hk with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl

theorem inv_bswap {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {d : RegW} {e : Encoding}
    (hc : Checked ⟨.bswap, w, aw, lk, rp, nt, [.reg d]⟩)
    (h : encodeBody bs ⟨.bswap, w, aw, lk, rp, nt, [.reg d]⟩ mv = .ok e) :
    Inverse false ⟨.bswap, w, aw, lk, rp, nt, [.reg d]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  have hw : w = .W32 ∨ w = .W64 := by
    cases w
    case W32 | W64 => simp
    all_goals (simp only [encodeBody] at h; cases h)
  simp only [encodeBody] at h
  have h' : (do
      let d' ← gprOf w (.reg d)
      withOpReg { addr32 := decide (aw = Width.W32), opsize := (sizeBits w).1, lock := lk }
        (sizeBits w).2 [0x0F] 0xC8 (.ofReg d') .none : Except EncodeError Encoding) = .ok e := by
    rcases hw with rfl | rfl <;> exact h
  clear h
  obtain ⟨d', hs, he⟩ := bind_ok' h'
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  have hw16 : w ≠ .W16 := by rcases hw with rfl | rfl <;> decide
  have hw8 : w ≠ .W8 := by rcases hw with rfl | rfl <;> decide
  refine inv_opreg he 0x0F [0xC8 + UInt8.ofNat ((RegField.ofReg d).num % 8)] rfl rfl rfl (by decide) (by decide) (by simp) (by simp) ?_ ?_
  · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hi N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    have hs := grp_size_false hw8 h1 hctx.w
    rw [List.singleton_append, grp_dec_bswap c N _ (Nat.mod_lt _ (by decide))]
    simp only [hs, hw16, ↓reduceIte]
    have hreg : regOfNum w (RegField.ofReg d).num c.hasRex = d := by
      rw [← hsw]; exact regOfNum_info d c.hasRex hctx.needs hctx.high
    rw [hctx.b, num_split (RegField.ofReg d).num (regInfo_num_lt d.reg), hreg]
    have hp := hctx.pfx
    refine done_fill _ hc c sized _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ (by simp [sized]) ?_ (by simp [sized]) _
    all_goals (rw [hp]; try simp)

end X86Asm.Decode
