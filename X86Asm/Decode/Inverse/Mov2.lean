/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Decode.Inverse.Alu

/-!
# The inverse theorem: `movsx`, `movzx`, `lea`, `xchg` and `xadd`

The encode–decode inverse for the `encodeBody` arms of these mnemonics, from two generic
ModRM frames (`reg, r/m` and `r/m, reg` operand orders).
-/

@[expose] public section

namespace X86Asm.Decode

open X86Asm.Encode

/-- The standard prefixes of an operand-sized instruction. -/
abbrev mv2Pfx (aw w : Width) (lk : Bool) : Prefixes :=
  { addr32 := decide (aw = .W32), opsize := (sizeBits w).1, lock := lk }

/-- A reader of the r/m operand that reads back `a` encoded as `r`. -/
def Mv2Reads (rd : Ctx → ModRM → D (Arg Int)) (a : Arg Value) (r : RmEnc) : Prop :=
  ∀ c, RmCtx c r → ∀ reg dx, r.disp.Holds dx → ∀ dv iv, dv = dispVal r.disp dx → ∀ rest,
    (rd c ⟨r.md, reg, r.rm⟩).run (r.tail dx ++ rest) = .ok (a.fill dv iv, rest)

theorem mv2_reads_gpr {w} {a : Arg Value} {r : RmEnc} (hr : RmOK a r)
    (ha : (∃ x, a = .reg x ∧ x.w = w) ∨ ∃ m, a = .mem m) : Mv2Reads (rmGpr · w) a r :=
  fun _ hc reg dx hd dv iv hdv rest => rmGpr_read hr ha hc reg dx hd dv iv hdv rest

theorem mv2_reads_mem {m : Encode.Mem Value} {r : RmEnc} (hr : RmOK (.mem m) r) :
    Mv2Reads rmMem (.mem m) r :=
  fun _ hc reg dx hd dv iv hdv rest => rmMem_read hr hc reg dx hd dv iv hdv rest

/-- The size bound of a ModRM instruction with the standard prefixes and no immediate. -/
theorem mv2_size (aw w : Width) (lk : Bool) (seg : Option Segment) (ops : List UInt8)
    (hops : ops.length ≤ 1) :
    (if seg.isSome then 1 else 0) + (mv2Pfx aw w lk).bytes.length + (ops.length + 1) +
      Field.none.size ≤ 8 := by
  have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
  have := seg_len_le seg
  simp only [mv2Pfx, Field.size_none] at *
  omega

/-- A ModRM instruction with operands `reg, r/m` (the register in ModRM `reg`). -/
theorem mv2_inv_reg_rm {mn : Mnem} {wr aw : Width} {lk : Bool} {d : RegW} {a : Arg Value}
    {r : RmEnc} {e : Encoding} {o : UInt8} {ops : List UInt8} {rd : Ctx → ModRM → D (Arg Int)}
    (hc : Checked ⟨mn, wr, aw, lk, false, false, [.reg d, a]⟩)
    (hdw : d.w = wr) (hrm : RmOK a r) (hread : Mv2Reads rd a r)
    (hna : ∀ v, a ≠ .imm v)
    (he : withModRM (mv2Pfx aw wr lk) (sizeBits wr).2 (o :: ops) (.ofReg d) r = .ok e)
    (ho : isPfx o.toNat = false) (hrx : ¬(0x40 ≤ o.toNat ∧ o.toNat < 0x50))
    (hops : ops.length ≤ 1)
    (hdl : ∀ c : Ctx, c.pfx.opsize = (sizeBits wr).1 → c.w = (sizeBits wr).2 → ∀ N rest,
      (decode1 c N).run (o :: (ops ++ rest)) =
        (do
          let m ← ModRM.read
          let x ← rd c m
          done c sized mn wr [regGpr c wr m, x]).run rest) :
    Inverse false ⟨mn, wr, aw, lk, false, false, [.reg d, a]⟩ e := by
  refine inv_modrm he hrm rfl rfl rfl ho hrx ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; rw [hm]
  · intro v hv; simp at hv; exact absurd hv.symm (hna v)
  · have := mv2_size aw wr lk r.seg ops hops
    simpa using this
  · intro c hctx dx ix hd _ N
    have h1 : c.pfx.opsize = (sizeBits wr).1 := by rw [hctx.pfx]
    rw [hdl c h1 hctx.w, StateT.run_bind,
      ModRM.read_byte _ _ _ hrm.md (Nat.mod_lt _ (by decide)) hrm.rm, except_bind_ok]
    dsimp only
    rw [StateT.run_bind, hread c hctx.rmc _ dx hd _ _ rfl, except_bind_ok]
    dsimp only
    rw [regGpr_ofReg c d hdw _ _ hctx.r hctx.needs hctx.high]
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

/-- A ModRM instruction with operands `r/m, reg`. -/
theorem mv2_inv_rm_reg {mn : Mnem} {wr aw : Width} {lk : Bool} {s : RegW} {a : Arg Value}
    {r : RmEnc} {e : Encoding} {o : UInt8} {ops : List UInt8} {rd : Ctx → ModRM → D (Arg Int)}
    (hc : Checked ⟨mn, wr, aw, lk, false, false, [a, .reg s]⟩)
    (hsw : s.w = wr) (hrm : RmOK a r) (hread : Mv2Reads rd a r)
    (hna : ∀ v, a ≠ .imm v)
    (he : withModRM (mv2Pfx aw wr lk) (sizeBits wr).2 (o :: ops) (.ofReg s) r = .ok e)
    (ho : isPfx o.toNat = false) (hrx : ¬(0x40 ≤ o.toNat ∧ o.toNat < 0x50))
    (hops : ops.length ≤ 1)
    (hdl : ∀ c : Ctx, c.pfx.opsize = (sizeBits wr).1 → c.w = (sizeBits wr).2 →
      RmCtx c r → c.r = (if 8 ≤ (RegField.ofReg s).num then 8 else 0) →
      ((RegField.ofReg s).needsRex = true → c.hasRex = true) →
      ((RegField.ofReg s).highByte = true → c.hasRex = false) → ∀ N rest,
      (decode1 c N).run (o :: (ops ++ rest)) =
        (do
          let m ← ModRM.read
          let x ← rd c m
          done c sized mn wr [x, regGpr c wr m]).run rest) :
    Inverse false ⟨mn, wr, aw, lk, false, false, [a, .reg s]⟩ e := by
  refine inv_modrm he hrm rfl rfl rfl ho hrx ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; rw [hm]
  · intro v hv; simp at hv; exact absurd hv.symm (hna v)
  · have := mv2_size aw wr lk r.seg ops hops
    simpa using this
  · intro c hctx dx ix hd _ N
    have h1 : c.pfx.opsize = (sizeBits wr).1 := by rw [hctx.pfx]
    rw [hdl c h1 hctx.w hctx.rmc hctx.r hctx.needs hctx.high, StateT.run_bind,
      ModRM.read_byte _ _ _ hrm.md (Nat.mod_lt _ (by decide)) hrm.rm, except_bind_ok]
    dsimp only
    rw [StateT.run_bind, hread c hctx.rmc _ dx hd _ _ rfl, except_bind_ok]
    dsimp only
    rw [regGpr_ofReg c s hsw _ _ hctx.r hctx.needs hctx.high]
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

theorem mv2_rm_ne_imm {w} {a : Arg Value}
    (ha : (∃ x, a = .reg x ∧ x.w = w) ∨ ∃ m, a = .mem m) (v : Value) : a ≠ .imm v := by
  rcases ha with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp

theorem mv2_size_false (c : Ctx) (w : Width) (hw : w ≠ .W8) (h1 : c.pfx.opsize = (sizeBits w).1)
    (h2 : c.w = (sizeBits w).2) : c.size false = w := by
  simpa [hw] using ctx_size c w h1 h2

/-! ## `xadd` -/

theorem mv2_decode1_xadd (c : Ctx) (N : Nat) (w : Width) (rest : List UInt8) :
    (decode1 c N).run (0x0F :: ([opc8 w 0xC0] ++ rest)) =
      (do
        let m ← ModRM.read
        let x ← rmGpr c (c.size (decide (w = Width.W8))) m
        done c sized .xadd (c.size (decide (w = Width.W8)))
          [x, regGpr c (c.size (decide (w = Width.W8))) m]).run rest := by
  cases w <;> rfl

theorem inv_xadd {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {dst : Arg Value} {s : RegW} {e : Encoding}
    (hc : Checked ⟨.xadd, w, aw, lk, rp, nt, [dst, .reg s]⟩)
    (h : encodeBody bs ⟨.xadd, w, aw, lk, rp, nt, [dst, .reg s]⟩ mv = .ok e) :
    Inverse false ⟨.xadd, w, aw, lk, rp, nt, [dst, .reg s]⟩ e := by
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
  exact mv2_inv_rm_reg hc hsw hrm (mv2_reads_gpr hrm hshape) (mv2_rm_ne_imm hshape) he
    (by decide) (by decide) (by simp)
    (fun c h1 h2 _ _ _ _ N rest => by rw [mv2_decode1_xadd, ctx_size c w h1 h2])

/-! ## `movsx` and `movzx` -/

theorem mv2_decode1_0f_movx (c : Ctx) (N : Nat) (b : UInt8)
    (hb : b = 0xB6 ∨ b = 0xB7 ∨ b = 0xBE ∨ b = 0xBF) (rest : List UInt8) :
    (decode1 c N).run (0x0F :: ([b] ++ rest)) =
      (do
        let m ← ModRM.read
        let x ← rmGpr c (if b.toNat % 2 = 0 then Width.W8 else .W16) m
        done c sized (if b.toNat < 0xB8 then .movzx (if b.toNat % 2 = 0 then Width.W8 else .W16)
            else .movsx (if b.toNat % 2 = 0 then Width.W8 else .W16)) (c.size false)
          [regGpr c (c.size false) m, x]).run rest := by
  rcases hb with rfl | rfl | rfl | rfl <;> rfl

theorem mv2_decode1_63_raw (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x63 :: rest) =
      (do
        unless c.w do fail "movsxd without REX.W"
        let m ← ModRM.read
        done c sized (.movsx .W32) .W64 [regGpr c .W64 m, ← rmGpr c .W32 m]).run rest := rfl

theorem mv2_decode1_63 (c : Ctx) (N : Nat) (hw : c.w = true) (rest : List UInt8) :
    (decode1 c N).run (0x63 :: ([] ++ rest)) =
      (do
        let m ← ModRM.read
        let x ← rmGpr c .W32 m
        done c sized (.movsx .W32) .W64 [regGpr c .W64 m, x]).run rest := by
  rw [List.nil_append, mv2_decode1_63_raw, hw]
  rfl

theorem inv_movsx {bs : BranchSize} {mv : Bool} {sw w aw : Width} {lk rp nt : Bool}
    {d : RegW} {src : Arg Value} {e : Encoding}
    (hc : Checked ⟨.movsx sw, w, aw, lk, rp, nt, [.reg d, src]⟩)
    (h : encodeBody bs ⟨.movsx sw, w, aw, lk, rp, nt, [.reg d, src]⟩ mv = .ok e) :
    Inverse false ⟨.movsx sw, w, aw, lk, rp, nt, [.reg d, src]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody, bind_eq_ok] at h
  obtain ⟨d', hd, h⟩ := h
  obtain ⟨hd, hdw⟩ := gprOf_ok hd
  cases hd
  cases sw <;> cases w <;> simp only [pure_bind] at h <;>
    first
    | (obtain ⟨src', hsrc, h⟩ := bind_ok' h
       obtain ⟨r, hr, he⟩ := bind_ok' h
       obtain ⟨rfl, hshape⟩ := rmOf_ok hsrc
       have hrm := encodeRm_ok hr
       have hread := mv2_reads_gpr hrm hshape
       have hna := mv2_rm_ne_imm hshape
       first
       | exact mv2_inv_reg_rm hc hdw hrm hread hna he (by decide) (by decide) (by simp)
           (fun c h1 h2 N rest => by
             rw [mv2_decode1_0f_movx c N _ (by decide), mv2_size_false c _ (by decide) h1 h2]; rfl)
       | exact mv2_inv_reg_rm hc hdw hrm hread hna he (by decide) (by decide) (by simp)
           (fun c _ h2 N rest => mv2_decode1_63 c N h2 rest))
    | (obtain ⟨_, h', _⟩ := bind_ok' h; cases h')

theorem inv_movzx {bs : BranchSize} {mv : Bool} {sw w aw : Width} {lk rp nt : Bool}
    {d : RegW} {src : Arg Value} {e : Encoding}
    (hc : Checked ⟨.movzx sw, w, aw, lk, rp, nt, [.reg d, src]⟩)
    (h : encodeBody bs ⟨.movzx sw, w, aw, lk, rp, nt, [.reg d, src]⟩ mv = .ok e) :
    Inverse false ⟨.movzx sw, w, aw, lk, rp, nt, [.reg d, src]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody, bind_eq_ok] at h
  obtain ⟨d', hd, h⟩ := h
  obtain ⟨hd, hdw⟩ := gprOf_ok hd
  cases hd
  cases sw <;> cases w <;> simp only [pure_bind] at h <;>
    first
    | (obtain ⟨src', hsrc, h⟩ := bind_ok' h
       obtain ⟨r, hr, he⟩ := bind_ok' h
       obtain ⟨rfl, hshape⟩ := rmOf_ok hsrc
       have hrm := encodeRm_ok hr
       exact mv2_inv_reg_rm hc hdw hrm (mv2_reads_gpr hrm hshape) (mv2_rm_ne_imm hshape) he
         (by decide) (by decide) (by simp)
         (fun c h1 h2 N rest => by
           rw [mv2_decode1_0f_movx c N _ (by decide), mv2_size_false c _ (by decide) h1 h2]; rfl))
    | (obtain ⟨_, h', _⟩ := bind_ok' h; cases h')

/-! ## `lea` -/

theorem mv2_decode1_lea (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x8D :: ([] ++ rest)) =
      (do
        let m ← ModRM.read
        let x ← rmMem c m
        done c sized .lea (c.size false) [regGpr c (c.size false) m, x]).run rest := rfl

theorem inv_lea {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {d : RegW} {m : Encode.Mem Value} {e : Encoding}
    (hc : Checked ⟨.lea, w, aw, lk, rp, nt, [.reg d, .mem m]⟩)
    (h : encodeBody bs ⟨.lea, w, aw, lk, rp, nt, [.reg d, .mem m]⟩ mv = .ok e) :
    Inverse false ⟨.lea, w, aw, lk, rp, nt, [.reg d, .mem m]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody, bind_eq_ok] at h
  obtain ⟨u, hu, h⟩ := h
  have hw8 : w ≠ .W8 := by
    intro hw; subst hw; cases hu
  split at h
  · obtain ⟨_, h', _⟩ := bind_ok' h; cases h'
  obtain ⟨d', hd, h⟩ := bind_ok' h
  obtain ⟨r, hr, he⟩ := bind_ok' h
  obtain ⟨hd, hdw⟩ := gprOf_ok hd
  cases hd
  have hrm := encodeRm_ok hr
  exact mv2_inv_reg_rm hc hdw hrm (mv2_reads_mem hrm) (by simp) he (by decide) (by decide)
    (by simp) (fun c h1 h2 N rest => by rw [mv2_decode1_lea, mv2_size_false c w hw8 h1 h2])

/-! ## `xchg` -/

theorem mv2_decode1_86 (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x86 :: ([] ++ rest)) =
      (do
        let m ← ModRM.read
        let x ← rmGpr c .W8 m
        done c sized .xchg .W8 [x, regGpr c .W8 m]).run rest := rfl

theorem mv2_decode1_87 (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x87 :: ([] ++ rest)) =
      (do
        let m ← ModRM.read
        let x ← rmGpr c (c.size false) m
        if (0x87 : Nat) = 0x87 ∧ x = accOf (c.size false) ∧
            regGpr c (c.size false) m ≠ accOf (c.size false) then
          done c sized .xchg (c.size false) [regGpr c (c.size false) m, x]
        else done c sized .xchg (c.size false) [x, regGpr c (c.size false) m]).run rest := rfl

/-- `xchg r/m, reg` as `87 /r`, when the decoder keeps the operand order. -/
theorem mv2_inv_xchg87 {w aw : Width} {lk : Bool} {s : RegW} {a : Arg Value}
    {r : RmEnc} {e : Encoding}
    (hc : Checked ⟨.xchg, w, aw, lk, false, false, [a, .reg s]⟩) (hw8 : w ≠ .W8)
    (hsw : s.w = w) (hrm : RmOK a r)
    (hshape : (∃ x, a = .reg x ∧ x.w = w) ∨ ∃ m, a = .mem m)
    (hcond : ∀ dv iv, ¬(a.fill dv iv = accOf w ∧ (Arg.reg s : Arg Int) ≠ accOf w))
    (he : withModRM (mv2Pfx aw w lk) (sizeBits w).2 [0x87] (.ofReg s) r = .ok e) :
    Inverse false ⟨.xchg, w, aw, lk, false, false, [a, .reg s]⟩ e := by
  refine inv_modrm he hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; rw [hm]
  · intro v hv; simp at hv; exact absurd hv.symm (mv2_rm_ne_imm hshape v)
  · have := mv2_size aw w lk r.seg [] (by simp)
    simpa using this
  · intro c hctx dx ix hd _ N
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hctx.pfx]
    rw [mv2_decode1_87, mv2_size_false c w hw8 h1 hctx.w, StateT.run_bind,
      ModRM.read_byte _ _ _ hrm.md (Nat.mod_lt _ (by decide)) hrm.rm, except_bind_ok]
    dsimp only
    rw [StateT.run_bind, rmGpr_read hrm hshape hctx.rmc _ dx hd _ _ rfl, except_bind_ok]
    dsimp only
    rw [regGpr_ofReg c s hsw _ _ hctx.r hctx.needs hctx.high,
      ite_eq_right_of_eq_false _ _ (eq_false (fun h => hcond _ _ h.2))]
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sized]) (by simp)
      (by simp [sized]) _ _ _ rfl _

theorem mv2_op90 (k : Nat) (hk : k < 8) : (0x90 + UInt8.ofNat k).toNat = 0x90 + k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mv2_decode1_90 (c : Ctx) (N : Nat) (k : Nat) (hk : k < 8) (hb : k ≠ 0 ∨ c.b = 8)
    (rest : List UInt8) :
    (decode1 c N).run ((0x90 + UInt8.ofNat k) :: rest) =
      (done c sized .xchg (c.size false)
        [.reg (regOfNum (c.size false) (k + c.b) c.hasRex), accOf (c.size false)]).run rest := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [ne_eq, not_true_eq_false, false_or] at hb
    obtain ⟨pfx, rex⟩ := c
    rcases rex with _ | ⟨w', r', x', b'⟩
    · simp [Ctx.b] at hb
    · cases b'
      · simp [Ctx.b] at hb
      · rfl
  all_goals rfl

theorem mv2_num_ne_zero {d : RegW} (h : isAcc d = false) : (regInfo d.reg).num ≠ 0 := by
  obtain ⟨w, reg⟩ := d
  cases reg with
  | low r w => cases r <;> simp_all [isAcc, regInfo, Reg64.num]
  | _ => simp [regInfo]

/-- `xchg reg, acc` as `90`+r. -/
theorem mv2_inv_xchg90 {w aw : Width} {lk : Bool} {d s : RegW} {e : Encoding}
    (hc : Checked ⟨.xchg, w, aw, lk, false, false, [.reg d, .reg s]⟩) (hw8 : w ≠ .W8)
    (hdw : d.w = w) (hsw : s.w = w) (hs : isAcc s = true) (hd : isAcc d = false)
    (he : withOpReg (mv2Pfx aw w lk) (sizeBits w).2 [] 0x90 (.ofReg d) = .ok e) :
    Inverse false ⟨.xchg, w, aw, lk, false, false, [.reg d, .reg s]⟩ e := by
  have hs' := isAcc_eq hs hsw; subst hs'
  have hk : (RegField.ofReg d).num % 8 < 8 := Nat.mod_lt _ (by decide)
  refine inv_opreg he _ [] rfl rfl rfl ?_ ?_ (by simp) (by simp) ?_ ?_
  · rw [mv2_op90 _ hk]; generalize (RegField.ofReg d).num % 8 = k at hk ⊢
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [mv2_op90 _ hk]; omega
  · have := Prefixes.len_basic (decide (aw = Width.W32)) (sizeBits w).1 lk false
    simp only [mv2Pfx, List.length_nil, Field.size_none] at *
    omega
  · intro c hctx dx ix _ N
    have hp := hctx.pfx
    have h1 : c.pfx.opsize = (sizeBits w).1 := by rw [hp]
    have hb : (RegField.ofReg d).num % 8 ≠ 0 ∨ c.b = 8 := by
      by_cases h0 : (RegField.ofReg d).num % 8 = 0
      · right
        have hlt : (RegField.ofReg d).num < 16 := regInfo_num_lt d.reg
        have hne : (RegField.ofReg d).num ≠ 0 := mv2_num_ne_zero hd
        have hge : 8 ≤ (RegField.ofReg d).num := by omega
        rw [hctx.b]; simp [hge]
      · exact Or.inl h0
    rw [List.nil_append, mv2_decode1_90 c N _ hk hb, mv2_size_false c w hw8 h1 hctx.w]
    have hreg : regOfNum w ((RegField.ofReg d).num % 8 + c.b) c.hasRex = d := by
      rw [hctx.b, num_split (RegField.ofReg d).num (regInfo_num_lt d.reg), ← hdw]
      exact regOfNum_info d c.hasRex hctx.needs hctx.high
    rw [hreg]
    refine done_fill _ hc c sized _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ (by simp [sized]) ?_ (by simp [sized]) _
    all_goals (rw [hp]; try simp)

theorem inv_xchg {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {dst : Arg Value} {s : RegW} {e : Encoding}
    (hc : Checked ⟨.xchg, w, aw, lk, rp, nt, [dst, .reg s]⟩)
    (h : encodeBody bs ⟨.xchg, w, aw, lk, rp, nt, [dst, .reg s]⟩ mv = .ok e) :
    Inverse false ⟨.xchg, w, aw, lk, rp, nt, [dst, .reg s]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hrp := hc.rep_false (by simp) (by simp)
  simp only at hn hrp
  subst hn hrp
  simp only [encodeBody, bind_eq_ok] at h
  obtain ⟨s', hs, dst', hdst, h⟩ := h
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  obtain ⟨rfl, hshape⟩ := rmOf_ok hdst
  have hshape' := hshape
  rcases hshape with ⟨x, rfl, hxw⟩ | ⟨m, rfl⟩
  · cases w
    · simp only at h
      obtain ⟨r, hr, he⟩ := bind_ok' h
      have hrm := encodeRm_ok hr
      exact mv2_inv_rm_reg hc hsw hrm (mv2_reads_gpr hrm hshape') (mv2_rm_ne_imm hshape') he
        (by decide) (by decide) (by simp) (fun c _ _ _ _ _ _ N rest => mv2_decode1_86 c N rest)
    all_goals
      simp only at h
      split at h
      · rename_i hsd
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsd
        exact mv2_inv_xchg90 hc (by decide) hxw hsw hsd.1 hsd.2 h
      · rename_i hsd
        split at h
        · cases h
        rename_i hds
        obtain ⟨r, hr, he⟩ := bind_ok' h
        refine mv2_inv_xchg87 hc (by decide) hsw (encodeRm_ok hr) hshape' ?_ he
        intro dv iv ⟨h1, h2⟩
        apply h2
        simp only [Arg.fill, accOf, Arg.reg.injEq] at h1
        subst h1
        have has : isAcc s = true := by
          cases hs' : isAcc s
          · rw [hs'] at hds; exact absurd rfl hds
          · rfl
        rw [isAcc_eq has hsw]; rfl
  · cases w
    · simp only at h
      obtain ⟨r, hr, he⟩ := bind_ok' h
      have hrm := encodeRm_ok hr
      exact mv2_inv_rm_reg hc hsw hrm (mv2_reads_gpr hrm hshape') (mv2_rm_ne_imm hshape') he
        (by decide) (by decide) (by simp) (fun c _ _ _ _ _ _ N rest => mv2_decode1_86 c N rest)
    all_goals
      simp only at h
      obtain ⟨r, hr, he⟩ := bind_ok' h
      refine mv2_inv_xchg87 hc (by decide) hsw (encodeRm_ok hr) hshape' ?_ he
      intro dv iv ⟨h1, _⟩
      simp [Arg.fill, accOf] at h1

end X86Asm.Decode
