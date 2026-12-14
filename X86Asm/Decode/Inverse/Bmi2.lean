/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Decode.Inverse.Sse

/-!
# The inverse theorem: ADX and BMI2

`adcx`/`adox` (legacy `66`/`F3 0F 38 F6`, through `decode0F` and the mandatory prefix), and the
VEX-encoded general-purpose BMI2 forms `mulx`, `rorx`, `shlx`, `sarx`, `shrx`: the frame
`inv_vex` reads the three-byte VEX prefix (`decode1_C4`, `vex_p1`, `vex_p2`) and continues in
`decodeVex` with a context whose REX bits are VEX's, so the operand lemmas of the ModRM forms
(`ModCtx`, `mr_tac`, `done_modrm`) apply unchanged.
-/

@[expose] public section

namespace X86Asm.Decode

open X86Asm.Encode

/-! ## ADX -/

/-- The legacy prefixes of `adcx`/`adox`. -/
def adx_pfx (aw : Width) (op : AdxOp) : Prefixes :=
  { addr32 := decide (aw = .W32), opsize := decide (op = .adcx),
    rep := if op = .adox then some .f3 else none }

theorem adx_dec (c : Ctx) (N : Nat) (op : AdxOp) (rest : List UInt8)
    (hp : c.pfx.opsize = decide (op = .adcx)) (hr : c.pfx.rep = if op = .adox then some .f3 else none) :
    (decode1 c N).run (0x0F :: 0x38 :: 0xF6 :: rest) =
      (do
        let m ← ModRM.read
        let s ← rmGpr c (if c.w then Width.W64 else .W32) m
        done c { sse_mand with w := true } (.adx op) (if c.w then Width.W64 else .W32)
          [regGpr c (if c.w then Width.W64 else .W32) m, s]).run rest := by
  obtain ⟨⟨seg, a, os, l, rp, cs, e66, nt⟩, rex⟩ := c
  simp only at hp hr; subst hp hr
  cases op <;> rfl

theorem w3264_size {c : Ctx} {w : Width} (hw : w = .W32 ∨ w = .W64) (h : c.w = (sizeBits w).2) :
    (if c.w then Width.W64 else .W32) = w := by
  rcases hw with rfl | rfl <;> simp_all [sizeBits]

/-- `adcx`/`adox`. -/
theorem inv_adx {bs : BranchSize} {mv : Bool} {op : AdxOp} {w aw : Width} {lk rp nt : Bool}
    {d : RegW} {src : Arg Value} {e : Encoding}
    (hc : Checked ⟨.adx op, w, aw, lk, rp, nt, [.reg d, src]⟩)
    (h : encodeBody bs ⟨.adx op, w, aw, lk, rp, nt, [.reg d, src]⟩ mv = .ok e) :
    Inverse false ⟨.adx op, w, aw, lk, rp, nt, [.reg d, src]⟩ e := by
  have hrp := hc.rep_false (by simp) (by simp)
  have hlk := sse_lock_false hc rfl
  have hnt := hc.nt_false (by simp) (by simp)
  simp only at hrp hlk hnt
  subst hrp hlk hnt
  have hw : w = .W32 ∨ w = .W64 := by
    cases w
    case W32 | W64 => simp
    all_goals (simp only [encodeBody] at h; cases h)
  simp only [encodeBody] at h
  have h' : (do
      let d' ← gprOf w (.reg d)
      let src ← rmOf w src
      let r ← encodeRm aw src
      withModRM (adx_pfx aw op) (sizeBits w).2 [0x0F, 0x38, 0xF6] (.ofReg d') r :
      Except EncodeError Encoding) = .ok e := by
    rcases hw with rfl | rfl <;> cases op <;> exact h
  clear h
  obtain ⟨d', hs, h⟩ := bind_ok' h'
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  obtain ⟨src', hsrc, h⟩ := bind_ok' h
  obtain ⟨r, hr, he⟩ := bind_ok' h
  obtain ⟨rfl, hshape⟩ := rmOf_ok hsrc
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp
  · have := seg_len_le r.seg
    have : (adx_pfx aw op).bytes.length ≤ 2 := by
      unfold adx_pfx; generalize decide (aw = .W32) = a; cases op <;> cases a <;> decide
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = decide (op = .adcx) := by rw [hctx.pfx]; rfl
    have h2 : c.pfx.rep = if op = .adox then some .f3 else none := by rw [hctx.pfx]; rfl
    simp only [List.cons_append, List.nil_append]
    rw [adx_dec c N op _ h1 h2, w3264_size hw hctx.w]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sse_mand])
      (by simp [sse_mand]) (by simp) _ _ _ rfl _

/-! ## The VEX prefix -/

theorem vex_p1 (r x b : Bool) (map : Nat) (hm : map < 32) :
    decide ((UInt8.ofNat ((if r then 0 else 0x80) + (if x then 0 else 0x40) +
        (if b then 0 else 0x20) + map)).toNat / 128 = 0) = r ∧
      decide ((UInt8.ofNat ((if r then 0 else 0x80) + (if x then 0 else 0x40) +
        (if b then 0 else 0x20) + map)).toNat / 64 % 2 = 0) = x ∧
      decide ((UInt8.ofNat ((if r then 0 else 0x80) + (if x then 0 else 0x40) +
        (if b then 0 else 0x20) + map)).toNat / 32 % 2 = 0) = b ∧
      (UInt8.ofNat ((if r then 0 else 0x80) + (if x then 0 else 0x40) +
        (if b then 0 else 0x20) + map)).toNat % 32 = map := by
  cases r <;> cases x <;> cases b <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, UInt8.toNat_ofNat'] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega

theorem vex_p2 (w : Bool) (v pp : Nat) (hv : v < 16) (hp : pp < 4) :
    decide ((UInt8.ofNat ((if w then 0x80 else 0) + (15 - v) * 8 + pp)).toNat / 128 = 1) = w ∧
      15 - (UInt8.ofNat ((if w then 0x80 else 0) + (15 - v) * 8 + pp)).toNat / 8 % 16 = v ∧
      (UInt8.ofNat ((if w then 0x80 else 0) + (15 - v) * 8 + pp)).toNat / 4 % 2 = 0 ∧
      (UInt8.ofNat ((if w then 0x80 else 0) + (15 - v) * 8 + pp)).toNat % 4 = pp := by
  cases w <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, UInt8.toNat_ofNat'] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega

/-- The REX bits a VEX prefix carries, as `decode1` reads them from its two bytes. -/
def vexRex (p1 p2 : Nat) : Rex :=
  { w := decide (p2 / 128 = 1), r := decide (p1 / 128 = 0), x := decide (p1 / 64 % 2 = 0),
    b := decide (p1 / 32 % 2 = 0) }

/-- After a `C4` byte, with no REX, `66`, `F2`, `F3` or `lock` prefix, the decoder reads the
two VEX bytes and continues in `decodeVex`. -/
theorem decode1_C4 (pfx : Prefixes) (N : Nat) (p1 p2 : UInt8) (rest : List UInt8)
    (hp : pfx.opsize = false) (hr : pfx.rep = none) (hl : pfx.lock = false) :
    (decode1 ⟨pfx, none⟩ N).run (0xC4 :: p1 :: p2 :: rest) =
      (decodeVex ⟨pfx, some (vexRex p1.toNat p2.toNat)⟩ (p1.toNat % 32) (15 - p2.toNat / 8 % 16) (p2.toNat / 4 % 2) (p2.toNat % 4)).run rest := by
  obtain ⟨seg, a, os, l, rp, cs, e66, nt⟩ := pfx
  simp only at hp hr hl; subst hp hr hl
  rfl

theorem RegField.ofReg_highByte {w : Width} {x : RegW} (hx : x.w = w) (hw : w = .W32 ∨ w = .W64) :
    (RegField.ofReg x).highByte = false := by
  obtain ⟨xw, reg⟩ := x
  simp only at hx; subst hx
  rcases hw with rfl | rfl <;> cases reg <;> rfl

theorem regOfNum_vvvv {w : Width} {x : RegW} (hx : x.w = w) (hw : w = .W32 ∨ w = .W64) :
    regOfNum w (regInfo x.reg).num true = x := by
  subst hx
  exact regOfNum_info x true (fun _ => rfl) (fun h => by
    have := RegField.ofReg_highByte (x := x) rfl hw
    simp [RegField.ofReg] at this; simp_all)

/-- The inverse for an instruction encoded by `withVex`, from the decoding of its opcode byte (in
`decodeVex`) onwards. -/
theorem inv_vex {n : NormInstr Value} {pfx : Prefixes} {map pp : Nat} {w : Bool} {vvvv : Nat}
    {op : UInt8} {reg : RegField} {rmArg : Arg Value} {rm : RmEnc} {imm : Field}
    (hrm : RmOK rmArg rm) (hmap : map < 32) (hv : vvvv < 16) (hpp : pp < 4)
    (hos : pfx.opsize = false) (hrp : pfx.rep = none) (hlk : pfx.lock = false)
    (hcs : pfx.cs = false) (h66 : pfx.extra66 = 0) (hseg0 : pfx.seg = none)
    (hregh : reg.highByte = false) (hrmh : rm.highByte = false)
    (hmem : ∀ m, Arg.mem m ∈ n.args → rmArg = .mem m)
    (himm : ∀ v, Arg.imm v ∈ n.args → v.isSym → SymIn v imm ∧ ImmWide (immKind n.mnem n.size) imm)
    (hsize : (if rm.seg.isSome then 1 else 0) + pfx.bytes.length + imm.size ≤ 4)
    (hdec : ∀ c, ModCtx c pfx w reg rm → ∀ dx ix, rm.disp.Holds dx → imm.Holds ix →
      (decodeVex c map vvvv 0 pp).run (op :: ModRM.byte ⟨rm.md, reg.num % 8, rm.rm⟩ ::
          (rm.tail dx ++ leBytes imm.size ix)) =
        .ok (n.fill (dispVal rm.disp dx) (immVal (immKind n.mnem n.size) imm ix), [])) :
    Inverse false n (withVex pfx map pp w vvvv op reg rm imm) := by
  obtain ⟨q1, q2, q3, q4⟩ := vex_p1 (8 ≤ reg.num) rm.rexX rm.rexB map hmap
  obtain ⟨s1, s2, s3, s4⟩ := vex_p2 w vvvv pp hv hpp
  have hctx : ModCtx ⟨{ pfx with seg := rm.seg }, some ⟨w, decide (8 ≤ reg.num), rm.rexX, rm.rexB⟩⟩
      pfx w reg rm := by
    refine ⟨rfl, by simp [Ctx.w], by simp [Ctx.r], ⟨by simp [Ctx.b], by simp [Ctx.x], rfl,
      fun _ => rfl, fun h => by simp_all⟩, fun _ => rfl, fun h => by simp_all⟩
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · apply decodes_of 0xC4 _ rfl (by simpa [withVex] using hcs) (by simpa [withVex] using h66)
      (by decide) (by decide)
    intro dx ix hd hi N
    simp only [withVex, vexC4, Encoding.ctx, Option.map_some, Option.toList_some,
      List.append_eq, List.cons_append, List.nil_append]
    rw [decode1_C4 _ N _ _ _ (by simpa using hos) (by simpa using hrp) (by simpa using hlk)]
    simp only [vexRex]
    rw [q1, q2, q3, q4, s1, s2, s3, s4]
    have := hdec _ hctx dx ix hd hi
    simpa [RmEnc.tail, List.append_assoc] using this
  · intro m hm hsym
    have := hrm.disp m (hmem m hm) hsym
    simpa [withVex] using this
  · exact himm
  · have h1 := hrm.dsize
    have h2 := RmEnc.sib_length rm hrm
    simp only [Encoding.size, Encoding.head, withVex, vexC4, List.length_append, Option.map_some,
      Option.map_none, Option.toList_some, Option.toList_none, List.length_cons,
      List.length_nil] at h2 ⊢
    have hp : ({ pfx with seg := rm.seg } : Prefixes).bytes.length =
        pfx.bytes.length + (if rm.seg.isSome then 1 else 0) := by
      rw [Prefixes.bytes_length, Prefixes.bytes_length, hseg0]
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      omega
    omega

/-! ## The BMI2 forms -/

theorem vex_dec_mulx (c : Ctx) (v : Nat) (rest : List UInt8) :
    (decodeVex c 2 v 0 3).run (0xF6 :: rest) =
      (do
        let m ← ModRM.read
        let s ← rmGpr c (if c.w then Width.W64 else .W32) m
        done c { w := true } .mulx (if c.w then Width.W64 else .W32)
          [regGpr c (if c.w then Width.W64 else .W32) m,
           .reg (regOfNum (if c.w then Width.W64 else .W32) v true), s]).run rest := rfl

/-- The `VEX.pp` of a BMI2 shift. -/
def shiftx_pp : ShiftXOp → Nat
  | .shlx => 1 | .sarx => 2 | .shrx => 3

theorem vex_dec_shiftx (c : Ctx) (v : Nat) (op : ShiftXOp) (rest : List UInt8) :
    (decodeVex c 2 v 0 (shiftx_pp op)).run (0xF7 :: rest) =
      (do
        let m ← ModRM.read
        let s ← rmGpr c (if c.w then Width.W64 else .W32) m
        done c { w := true } (.shiftx op) (if c.w then Width.W64 else .W32)
          [regGpr c (if c.w then Width.W64 else .W32) m, s,
           .reg (regOfNum (if c.w then Width.W64 else .W32) v true)]).run rest := by
  cases op <;> rfl

theorem vex_dec_rorx (c : Ctx) (rest : List UInt8) :
    (decodeVex c 3 0 0 3).run (0xF0 :: rest) =
      (do
        let m ← ModRM.read
        let s ← rmGpr c (if c.w then Width.W64 else .W32) m
        let v ← leU 1
        done c { w := true } .rorx (if c.w then Width.W64 else .W32)
          [regGpr c (if c.w then Width.W64 else .W32) m, s, .imm v]).run rest := rfl

/-- The legacy prefixes of a VEX form (only `67`). -/
def vex_pfx (aw : Width) : Prefixes := { addr32 := decide (aw = .W32) }

theorem vex_pfx_len (aw : Width) : (vex_pfx aw).bytes.length ≤ 1 := by
  unfold vex_pfx; cases (decide (aw = .W32)) <;> decide

theorem mulx_lock_false {n : NormInstr Value} (hc : Checked n) (h : n.mnem.lockable = false) :
    n.lock = false := sse_lock_false hc h

/-- `mulx hi, lo, r/m`. -/
theorem inv_mulx {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {hi lo : RegW} {src : Arg Value} {e : Encoding}
    (hc : Checked ⟨.mulx, w, aw, lk, rp, nt, [.reg hi, .reg lo, src]⟩)
    (h : encodeBody bs ⟨.mulx, w, aw, lk, rp, nt, [.reg hi, .reg lo, src]⟩ mv = .ok e) :
    Inverse false ⟨.mulx, w, aw, lk, rp, nt, [.reg hi, .reg lo, src]⟩ e := by
  have hrp := hc.rep_false (by simp) (by simp)
  have hlk := sse_lock_false hc rfl
  have hnt := hc.nt_false (by simp) (by simp)
  simp only at hrp hlk hnt
  subst hrp hlk hnt
  have hw : w = .W32 ∨ w = .W64 := by
    cases w
    case W32 | W64 => simp
    all_goals (simp only [encodeBody] at h; cases h)
  simp only [encodeBody] at h
  have h' : (do
      let hi' ← gprOf w (.reg hi)
      let lo' ← gprOf w (.reg lo)
      let src ← rmOf w src
      let r ← encodeRm aw src
      pure (withVex (vex_pfx aw) 2 3 (sizeBits w).2 (regInfo lo'.reg).num 0xF6 (.ofReg hi') r) :
      Except EncodeError Encoding) = .ok e := by
    rcases hw with rfl | rfl <;> exact h
  clear h
  obtain ⟨hi', hs, h⟩ := bind_ok' h'
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  obtain ⟨lo', hl, h⟩ := bind_ok' h
  obtain ⟨hl, hlw⟩ := gprOf_ok hl
  cases hl
  obtain ⟨src', hsrc, h⟩ := bind_ok' h
  obtain ⟨r, hr, he⟩ := bind_ok' h
  cases he
  obtain ⟨rfl, hshape⟩ := rmOf_ok hsrc
  have hrm := encodeRm_ok hr
  have hrmh : r.highByte = false := by
    rcases hshape with ⟨x, rfl, hxw⟩ | ⟨m, rfl⟩
    · rw [hrm.reg x rfl]; exact RegField.ofReg_highByte hxw hw
    · exact (hrm.mem m rfl).noRex.2
  refine inv_vex hrm (by decide) (regInfo_num_lt _) (by decide) rfl rfl rfl rfl rfl rfl
    (RegField.ofReg_highByte hsw hw) hrmh ?_ ?_ ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · intro v hv; simp at hv
    rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp_all
  · have := seg_len_le r.seg
    have := vex_pfx_len aw
    simp only [Field.size_none] at *
    omega
  · intro c hctx dx ix hd hi
    rw [vex_dec_mulx, w3264_size hw hctx.w, regOfNum_vvvv hlw hw]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [vex_pfx])
      (by simp [vex_pfx]) (by simp) _ _ _ rfl _

/-- `shlx`/`sarx`/`shrx d, r/m, count`. -/
theorem inv_shiftx {bs : BranchSize} {mv : Bool} {op : ShiftXOp} {w aw : Width} {lk rp nt : Bool}
    {d c' : RegW} {src : Arg Value} {e : Encoding}
    (hc : Checked ⟨.shiftx op, w, aw, lk, rp, nt, [.reg d, src, .reg c']⟩)
    (h : encodeBody bs ⟨.shiftx op, w, aw, lk, rp, nt, [.reg d, src, .reg c']⟩ mv = .ok e) :
    Inverse false ⟨.shiftx op, w, aw, lk, rp, nt, [.reg d, src, .reg c']⟩ e := by
  have hrp := hc.rep_false (by simp) (by simp)
  have hlk := sse_lock_false hc rfl
  have hnt := hc.nt_false (by simp) (by simp)
  simp only at hrp hlk hnt
  subst hrp hlk hnt
  have hw : w = .W32 ∨ w = .W64 := by
    cases w
    case W32 | W64 => simp
    all_goals (simp only [encodeBody] at h; cases h)
  simp only [encodeBody] at h
  have h' : (do
      let d' ← gprOf w (.reg d)
      let c'' ← gprOf w (.reg c')
      let src ← rmOf w src
      let r ← encodeRm aw src
      pure (withVex (vex_pfx aw) 2 (shiftx_pp op) (sizeBits w).2 (regInfo c''.reg).num 0xF7
        (.ofReg d') r) : Except EncodeError Encoding) = .ok e := by
    rcases hw with rfl | rfl <;> cases op <;> exact h
  clear h
  obtain ⟨d', hs, h⟩ := bind_ok' h'
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  obtain ⟨c'', hl, h⟩ := bind_ok' h
  obtain ⟨hl, hlw⟩ := gprOf_ok hl
  cases hl
  obtain ⟨src', hsrc, h⟩ := bind_ok' h
  obtain ⟨r, hr, he⟩ := bind_ok' h
  cases he
  obtain ⟨rfl, hshape⟩ := rmOf_ok hsrc
  have hrm := encodeRm_ok hr
  have hrmh : r.highByte = false := by
    rcases hshape with ⟨x, rfl, hxw⟩ | ⟨m, rfl⟩
    · rw [hrm.reg x rfl]; exact RegField.ofReg_highByte hxw hw
    · exact (hrm.mem m rfl).noRex.2
  refine inv_vex hrm (by decide) (regInfo_num_lt _) (by cases op <;> decide) rfl rfl rfl rfl rfl
    rfl (RegField.ofReg_highByte hsw hw) hrmh ?_ ?_ ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · intro v hv; simp at hv
    rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp_all
  · have := seg_len_le r.seg
    have := vex_pfx_len aw
    simp only [Field.size_none] at *
    omega
  · intro c hctx dx ix hd hi
    rw [vex_dec_shiftx, w3264_size hw hctx.w, regOfNum_vvvv hlw hw]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [vex_pfx])
      (by simp [vex_pfx]) (by simp) _ _ _ rfl _

/-- `rorx d, r/m, imm8`. -/
theorem inv_rorx {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {d : RegW} {src : Arg Value} {v : Value} {e : Encoding}
    (hc : Checked ⟨.rorx, w, aw, lk, rp, nt, [.reg d, src, .imm v]⟩)
    (h : encodeBody bs ⟨.rorx, w, aw, lk, rp, nt, [.reg d, src, .imm v]⟩ mv = .ok e) :
    Inverse false ⟨.rorx, w, aw, lk, rp, nt, [.reg d, src, .imm v]⟩ e := by
  have hrp := hc.rep_false (by simp) (by simp)
  have hlk := sse_lock_false hc rfl
  have hnt := hc.nt_false (by simp) (by simp)
  simp only at hrp hlk hnt
  subst hrp hlk hnt
  have hw : w = .W32 ∨ w = .W64 := by
    cases w
    case W32 | W64 => simp
    all_goals (simp only [encodeBody] at h; cases h)
  simp only [encodeBody] at h
  have h' : (do
      let d' ← gprOf w (.reg d)
      let src ← rmOf w src
      let r ← encodeRm aw src
      let f ← immU8 v
      pure (withVex (vex_pfx aw) 3 3 (sizeBits w).2 0 0xF0 (.ofReg d') r f) :
      Except EncodeError Encoding) = .ok e := by
    rcases hw with rfl | rfl <;> exact h
  clear h
  obtain ⟨d', hs, h⟩ := bind_ok' h'
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  obtain ⟨src', hsrc, h⟩ := bind_ok' h
  obtain ⟨r, hr, h⟩ := bind_ok' h
  obtain ⟨f, hf, he⟩ := bind_ok' h
  cases he
  obtain ⟨rfl, hshape⟩ := rmOf_ok hsrc
  have hrm := encodeRm_ok hr
  obtain ⟨hf, hfs⟩ := immU8_ok hf
  have hrmh : r.highByte = false := by
    rcases hshape with ⟨x, rfl, hxw⟩ | ⟨m, rfl⟩
    · rw [hrm.reg x rfl]; exact RegField.ofReg_highByte hxw hw
    · exact (hrm.mem m rfl).noRex.2
  refine inv_vex hrm (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    (RegField.ofReg_highByte hsw hw) hrmh ?_ ?_ ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · intro v' hv' hs
    simp at hv'
    rcases hv' with hv' | hv'
    · rcases hshape with ⟨_, rfl, _⟩ | ⟨_, rfl⟩ <;> cases hv'
    · subst hv'; exact hf.sym hs
  · have := seg_len_le r.seg
    have := vex_pfx_len aw
    rw [hfs]
    omega
  · intro c hctx dx ix hd hi
    rw [vex_dec_rorx, w3264_size hw hctx.w]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [vex_pfx])
      (by simp [vex_pfx]) (by simp) _ _ _ rfl _

end X86Asm.Decode
